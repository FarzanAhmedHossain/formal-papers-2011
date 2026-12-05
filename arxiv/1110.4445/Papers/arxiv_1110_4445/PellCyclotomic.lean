module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kabalan Gaspard, "On the Applications of Cyclotomic Fields in Introductory Number Theory",
arXiv:1110.4445 (v2), https://arxiv.org/abs/1110.4445. Original paper copyright (c) 2011-2012
Kabalan Gaspard, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
Sections 5-6). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1110_4445.GaussDirichletPoly

import Mathlib.NumberTheory.Cyclotomic.Gal
import TauCeti.NumberTheory.Cyclotomic.Adjoin
/-!
# Cyclotomic Pell Solutions ($p \equiv 3 \pmod 4$), Composite $pq$ Identities, and Solution Group
This module formalizes the second part of Section 3 of Kabalan Gaspard, *On the Applications of
Cyclotomic Fields in Introductory Number Theory* (`arXiv:1110.4445v2`, lines 647–655 and 879–1109):
Case 2 cyclotomic Pell solutions for primes $p \equiv 3 \pmod 4$ ($p > 3$), the $p = 3$ boundary
analysis and uniform odd-prime solution, composite $pq$ cyclotomic Gauss identities, square-factor
incorporation, and the Ireland–Rosen Pell group theorem.
## Main declarations
- `ZMod.coeff_dirichletPolyF_sub_eq_neg`, `ZMod.coeff_dirichletPolyG_sub_eq`,
  `ZMod.dirichletPolyF_eq_sum_paired`, `ZMod.dirichletPolyG_eq_sum_paired`: Case 2 reciprocal
  symmetries and paired decompositions of $f(X), g(X)$ ($p \equiv 3 \pmod 4$, $p > 3$).
- `ZMod.pellImagSign`, `ZMod.dirichletGaussY`, `ZMod.dirichletGaussXi`,
  `ZMod.aeval_I_dirichletPolyF`, `ZMod.aeval_I_dirichletPolyG`,
  `ZMod.dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq`: evaluations at $i$ and
  $y_2^2 - p \xi_2^2 = \pm 2$.
- `Pell.cyclotomicSolModFourThree`, `Pell.complexCast_cyclotomicSolModFourThree`,
  `Pell.not_exists_int_pellImagSign_aeval_I_three`, `Pell.cyclotomicOddPrimeSol`: Case 2 and
  uniform odd-prime Pell solutions, $p = 3$ counterexamples, and concrete evaluations at
  $p = 3, 7, 11$.
- `ZMod.cyclotomic_mul_prime_mul`, `ZMod.irreducible_cyclotomic_mul_prime`,
  `ZMod.exists_four_mul_cyclotomic_mul_prime_eq_sq_sub`,
  `ZMod.not_exists_four_mul_cyclotomic_six_eq_sq_pm_six_mul_sq`: composite $pq$ cyclotomic
  identities, $4 \Phi_{pq} = f^2 - (-1)^{(pq - 1)/2} p q g^2$ in $\mathbb{Z}[X]$, and the
  $(p, q) = (2, 3)$ counterexample.
- `Pell.sq_sub_mul_sq_eq_one_iff`, `Pell.infinite_and_zpow_structure_of_squarefree`,
  `Pell.infinite_and_zpow_structure_two`: square-factor incorporation and the Ireland–Rosen theorem.
## Source correspondence
- Square-factor incorporation (lines 652–654): `Pell.sq_sub_mul_sq_eq_one_iff`.
- Case 2 symmetries and paired decompositions (lines 879–956, 993–1019):
  `ZMod.twentyFour_dvd_sq_sub_one`, `ZMod.coeff_zero_dirichletPolyF_of_mod_four_eq_three`,
  `ZMod.coeff_dirichletPolyG_half`, `ZMod.coeff_dirichletPolyF_sub_eq_neg`,
  `ZMod.coeff_dirichletPolyG_sub_eq`, `ZMod.aeval_dirichletPolyF_eq_neg_pow_mul_aeval_inv`,
  `ZMod.sum_coeff_dirichletPolyF_pow_eq`, `ZMod.aeval_dirichletPolyG_eq_pow_mul_aeval_inv`,
  `ZMod.dirichletPolyF_eq_sum_paired`, `ZMod.dirichletPolyG_eq_sum_paired`.
- Case 2 evaluations at $i$, $p = 3$ boundary, and Pell solutions (lines 958–991, 1020–1064):
  `ZMod.pellImagSign`, `ZMod.I_pow_mul_I_pow_sub_one_of_mod_eight_eq_three`,
  `ZMod.I_pow_mul_I_pow_sub_one_of_mod_eight_eq_seven`, `ZMod.dirichletGaussY`,
  `ZMod.dirichletGaussXi`, `ZMod.aeval_I_dirichletPolyF`, `ZMod.aeval_I_dirichletPolyG`,
  `ZMod.four_mul_aeval_I_cyclotomic_of_mod_four_eq_three`,
  `ZMod.dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq`,
  `ZMod.dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq_sq`, `ZMod.odd_dirichletGaussY`,
  `ZMod.odd_dirichletGaussXi`, `ZMod.two_dvd_dirichletGaussY_sq_add_prime_mul_dirichletGaussXi_sq`,
  `Pell.cyclotomicSolModFourThree`, `Pell.one_lt_x_cyclotomicSolModFourThree`,
  `Pell.odd_y_cyclotomicSolModFourThree`, `Pell.y_cyclotomicSolModFourThree_ne_zero`,
  `Pell.complexCast_cyclotomicSolModFourThree`, `ZMod.dirichletPolyF_seven`,
  `ZMod.dirichletPolyG_seven`, `ZMod.dirichletPolyF_eleven`, `ZMod.dirichletPolyG_eleven`,
  `Pell.x_cyclotomicSolModFourThree_seven`, `Pell.y_cyclotomicSolModFourThree_seven`,
  `Pell.x_cyclotomicSolModFourThree_eleven`, `Pell.y_cyclotomicSolModFourThree_eleven`,
  `ZMod.not_twentyFour_dvd_three_sq_sub_one`, `ZMod.coeff_zero_dirichletPolyF_three_ne_neg_two`,
  `ZMod.not_exists_int_aeval_I_dirichletPolyF_three`,
  `Pell.not_exists_int_pellImagSign_aeval_I_three`, `Pell.cyclotomicOddPrimeSol`,
  `Pell.one_lt_x_cyclotomicOddPrimeSol`, `Pell.y_cyclotomicOddPrimeSol_ne_zero`.
- Composite $pq$ remarks (lines 1068–1094): `ZMod.cyclotomic_mul_prime_mul`,
  `ZMod.irreducible_cyclotomic_mul_prime`, `ZMod.exists_four_mul_cyclotomic_mul_prime_eq_sq_sub`,
  `ZMod.not_exists_four_mul_cyclotomic_six_eq_sq_pm_six_mul_sq`.
- Ireland–Rosen structure theorem (lines 1098–1108):
  `Pell.infinite_and_zpow_structure_of_squarefree`, `Pell.fundamentalSolTwo`,
  `Pell.isFundamental_fundamentalSolTwo`, `Pell.infinite_and_zpow_structure_two`.
-/
public section
open scoped Polynomial Finset
open Polynomial TauCeti.Multiquadratic ZMod Pell
namespace Papers.arxiv_1110_4445
namespace ZMod
section CaseModFourThreePolys
private noncomputable abbrev cycRootC (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
private lemma isPrimitiveRoot_cycRootC (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (cycRootC p) p :=
  Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero
private lemma algQuadGaussSum_cycRootC_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    algQuadGaussSum p (cycRootC p) ≠ 0 := fun h0 ↦ by
  have hp : p.Prime := Fact.out
  have hsq := algQuadGaussSum_sq_eq_oddPrimeDiscriminant hp2 (isPrimitiveRoot_cycRootC p)
  rw [h0, zero_pow (by decide), eq_comm, Int.cast_eq_zero] at hsq
  exact (oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero) hsq
/-- For every prime $p > 3$, $24$ divides $p^2 - 1$ in $\mathbb{N}$. -/
theorem twentyFour_dvd_sq_sub_one {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : 24 ∣ p ^ 2 - 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : ¬ 2 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 2 h; omega
  have hp3' : ¬ 3 ∣ p := fun h ↦ by have := hp.eq_one_or_self_of_dvd 3 h; omega
  set q := p / 24; set r := p % 24
  have hp_eq : p = 24 * q + r := (Nat.div_add_mod p 24).symm
  rcases (by omega : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23) with
    h | h | h | h | h | h | h | h
  all_goals
    have hsq : p ^ 2 = 24 * (24 * q ^ 2 + 2 * r * q + (r ^ 2 - 1) / 24) + 1 := by
      rw [hp_eq, h]; norm_num; ring
    rw [hsq, Nat.add_sub_cancel]; exact dvd_mul_right 24 _
/-- For any prime $p \equiv 3 \pmod 4$ with $p > 3$, `(dirichletPolyF p).coeff 0 = -2`. -/
theorem coeff_zero_dirichletPolyF_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : (dirichletPolyF p).coeff 0 = -2 := by
  have hodd : Odd ((p - 1) / 2) := ⟨(p - 3) / 4, by omega⟩
  rw [coeff_zero_dirichletPolyF hp3, hodd.neg_one_pow]; norm_num
/-- For any odd prime $p \ne 2$, `(dirichletPolyG p).coeff ((p - 1) / 2) = 0`. -/
theorem coeff_dirichletPolyG_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (dirichletPolyG p).coeff ((p - 1) / 2) = 0 := coeff_dirichletPolyG_eq_zero_of_ge hp2 le_rfl
private lemma coeff_sub_halfCyclotomic_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (halfCyclotomicRes p (cycRootC p)).coeff ((p - 1) / 2 - k) =
        -(halfCyclotomicNonres p (cycRootC p)).coeff k ∧
      (halfCyclotomicNonres p (cycRootC p)).coeff ((p - 1) / 2 - k) =
        -(halfCyclotomicRes p (cycRootC p)).coeff k := by
  have hp2 : p ≠ 2 := by omega
  have hz : (cycRootC p) ^ p = 1 := (isPrimitiveRoot_cycRootC p).pow_eq_one
  have hR := congrArg (fun P : ℂ[X] ↦ P.coeff k)
    (reverse_halfCyclotomicRes_of_mod_four_eq_three hp4 hp3 hz)
  have hN := congrArg (fun P : ℂ[X] ↦ P.coeff k)
    (reverse_halfCyclotomicNonres_of_mod_four_eq_three hp4 hp3 hz)
  rw [coeff_reverse, natDegree_halfCyclotomicRes hp2, revAt_le hk, coeff_neg] at hR
  rw [coeff_reverse, natDegree_halfCyclotomicNonres hp2, revAt_le hk, coeff_neg] at hN
  exact ⟨hR, hN⟩
/-- **Coefficient anti-symmetry of $f(X)$** ($p \equiv 3 \pmod 4$, $p > 3$): for any prime
$p \equiv 3 \pmod 4$ with $p > 3$ and $k \le (p - 1)/2$, $a_{(p - 1)/2 - k} = -a_k$. -/
theorem coeff_dirichletPolyF_sub_eq_neg {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p)
    {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (dirichletPolyF p).coeff ((p - 1) / 2 - k) = -(dirichletPolyF p).coeff k := by
  have hp2 : p ≠ 2 := by omega
  have hζ := isPrimitiveRoot_cycRootC p
  obtain ⟨hR, hN⟩ := coeff_sub_halfCyclotomic_of_mod_four_eq_three hp4 hp3 hk
  have hm1 := congrArg (·.coeff ((p - 1) / 2 - k))
    (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ)
  have hm2 := congrArg (·.coeff k) (map_dirichletPolyF_eq_halfCyclotomicRes_add hp2 hζ)
  simp only [coeff_map, eq_intCast, coeff_add] at hm1 hm2
  apply Int.cast_injective (α := ℂ); rw [Int.cast_neg, hm1, hm2, hR, hN]; ring
/-- **Coefficient symmetry of $g(X)$** ($p \equiv 3 \pmod 4$, $p > 3$): for any prime
$p \equiv 3 \pmod 4$ with $p > 3$ and $k \le (p - 1)/2$, $g_{(p - 1)/2 - k} = g_k$. -/
theorem coeff_dirichletPolyG_sub_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p)
    {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    (dirichletPolyG p).coeff ((p - 1) / 2 - k) = (dirichletPolyG p).coeff k := by
  have hp2 : p ≠ 2 := by omega
  have hζ := isPrimitiveRoot_cycRootC p
  obtain ⟨hR, hN⟩ := coeff_sub_halfCyclotomic_of_mod_four_eq_three hp4 hp3 hk
  have hm1 := congrArg (·.coeff ((p - 1) / 2 - k))
    (algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2 hζ)
  have hm2 := congrArg (·.coeff k)
    (algQuadGaussSum_mul_map_dirichletPolyG_eq_halfCyclotomicRes_sub hp2 hζ)
  simp only [coeff_C_mul, coeff_map, eq_intCast, coeff_sub] at hm1 hm2
  have heq : algQuadGaussSum p (cycRootC p) * (((dirichletPolyG p).coeff ((p - 1) / 2 - k) : ℂ) -
      ((dirichletPolyG p).coeff k : ℂ)) = 0 := by rw [mul_sub, hm1, hm2, hR, hN]; ring
  exact Int.cast_injective (α := ℂ) (sub_eq_zero.mp
    ((mul_eq_zero.mp heq).resolve_left (algQuadGaussSum_cycRootC_ne_zero hp2)))
private lemma aeval_eq_sign_mul_pow_mul_aeval_inv {K : Type*} [Field K] (P : ℤ[X]) {l : ℕ}
    (hdeg : P.natDegree ≤ l) (ε : ℤ) (hsym : ∀ k ≤ l, P.coeff (l - k) = ε * P.coeff k) {ζ : K}
    (hζ0 : ζ ≠ 0) : Polynomial.aeval ζ P = (ε : K) * ζ ^ l * Polynomial.aeval ζ⁻¹ P := by
  have hsum (z : K) : Polynomial.aeval z P =
      ∑ k ∈ Finset.range (l + 1), (P.coeff k : K) * z ^ k := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ K)
      (Nat.lt_succ_of_le hdeg) z]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum ζ, hsum ζ⁻¹, ← Finset.sum_range_reflect (fun k ↦ (P.coeff k : K) * ζ ^ k) (l + 1),
    Nat.add_sub_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : ζ ^ l * (ζ⁻¹) ^ k = ζ ^ (l - k) := mul_right_cancel₀ (pow_ne_zero k hζ0) (by
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hζ0), mul_one, ← pow_add,
      Nat.sub_add_cancel hkl])
  rw [hsym k hkl, Int.cast_mul, ← hpow]; ring
/-- **Reciprocal evaluation identity for $f$** ($p \equiv 3 \pmod 4$, $p > 3$, primitive $p$-th root
$\zeta \in K$): $f(\zeta) = -\zeta^{(p - 1)/2} f(\zeta^{-1})$. -/
theorem aeval_dirichletPolyF_eq_neg_pow_mul_aeval_inv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Polynomial.aeval ζ (dirichletPolyF p) =
      -ζ ^ ((p - 1) / 2) * Polynomial.aeval ζ⁻¹ (dirichletPolyF p) := by
  simpa using aeval_eq_sign_mul_pow_mul_aeval_inv (dirichletPolyF p)
    (natDegree_dirichletPolyF (by omega)).le (-1)
    (fun k hk ↦ by simpa using coeff_dirichletPolyF_sub_eq_neg hp4 hp3 hk)
    (hζ.ne_zero (Fact.out : p.Prime).ne_zero)
/-- Coefficient-sum form of $f(z)$ for any prime $p \equiv 3 \pmod 4$ with $p > 3$:
$\sum_{k = 0}^{(p - 1)/2} a_k z^k = \sum_{k = 0}^{(p - 1)/2} (-a_k) z^{(p - 1)/2 - k}$. -/
theorem sum_coeff_dirichletPolyF_pow_eq {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) (z : R) :
    ∑ k ∈ Finset.range ((p - 1) / 2 + 1), ((dirichletPolyF p).coeff k : R) * z ^ k =
      ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (-(dirichletPolyF p).coeff k : R) * z ^ ((p - 1) / 2 - k) := by
  rw [← Finset.sum_range_reflect (fun k ↦ ((dirichletPolyF p).coeff k : R) * z ^ k)
    ((p - 1) / 2 + 1), Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [coeff_dirichletPolyF_sub_eq_neg hp4 hp3 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Int.cast_neg]
/-- **Reciprocal evaluation identity for $g$** ($p \equiv 3 \pmod 4$, $p > 3$, primitive $p$-th root
$\zeta \in K$): $g(\zeta) = \zeta^{(p - 1)/2} g(\zeta^{-1})$. -/
theorem aeval_dirichletPolyG_eq_pow_mul_aeval_inv {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Polynomial.aeval ζ (dirichletPolyG p) =
      ζ ^ ((p - 1) / 2) * Polynomial.aeval ζ⁻¹ (dirichletPolyG p) := by
  simpa using aeval_eq_sign_mul_pow_mul_aeval_inv (dirichletPolyG p)
    (by rw [natDegree_dirichletPolyG (by omega)]; omega) 1
    (fun k hk ↦ by simpa using coeff_dirichletPolyG_sub_eq hp4 hp3 hk)
    (hζ.ne_zero (Fact.out : p.Prime).ne_zero)
private lemma poly_eq_sum_paired_odd (P : ℤ[X]) {l m : ℕ} (hl : l = 2 * m + 1)
    (hgt : ∀ j, l < j → P.coeff j = 0) : P = ∑ k ∈ Finset.range (m + 1),
      (C (P.coeff (l - k)) * X ^ (l - k) + C (P.coeff k) * X ^ k) := by
  ext j; rw [finsetSum_coeff]
  have hterm (k : ℕ) (_ : k ∈ Finset.range (m + 1)) :
      (C (P.coeff (l - k)) * X ^ (l - k) + C (P.coeff k) * X ^ k).coeff j =
        (if j = l - k then P.coeff (l - k) else 0) + (if j = k then P.coeff k else 0) := by
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  by_cases hjm : j ≤ m
  · have h1 : ∑ k ∈ Finset.range (m + 1), (if j = l - k then P.coeff (l - k) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [ite_eq_right (by omega)]
    rw [h1, zero_add, Finset.sum_ite_eq _ j _, ite_eq_left (Finset.mem_range.mpr (by omega))]
  · by_cases hjl : j ≤ l
    · have h2 : ∑ k ∈ Finset.range (m + 1), (if j = k then P.coeff k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); rw [ite_eq_right (by omega)]
      have hrew (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
          (if j = l - k then P.coeff (l - k) else 0) = if k = l - j then P.coeff j else 0 := by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkj : k = l - j
        · subst hkj; rw [ite_eq_left (by omega), ite_eq_left rfl, show l - (l - j) = j by omega]
        · rw [ite_eq_right (by omega), ite_eq_right hkj]
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' _ (l - j) _,
        ite_eq_left (Finset.mem_range.mpr (by omega)), h2, add_zero]
    · rw [hgt j (by omega), Finset.sum_eq_zero (fun _ _ ↦ ite_eq_right (by omega)),
        Finset.sum_eq_zero (fun k hk ↦ by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); exact ite_eq_right (by omega)),
        add_zero]
/-- **Paired polynomial decomposition of $f(X)$**: for a prime $p \equiv 3 \pmod 4$ with $p > 3$
and $l = (p - 1)/2$, $f(X) = \sum_{k = 0}^{(l - 1)/2} a_{l - k} X^k (X^{l - 2k} - 1)$. -/
theorem dirichletPolyF_eq_sum_paired {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    dirichletPolyF p = ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
      C ((dirichletPolyF p).coeff ((p - 1) / 2 - k)) * X ^ k * (X ^ ((p - 1) / 2 - 2 * k) - 1) := by
  conv_lhs => rw [poly_eq_sum_paired_odd (dirichletPolyF p) (m := ((p - 1) / 2 - 1) / 2) (by omega)
    (fun _ hj ↦ coeff_dirichletPolyF_eq_zero_of_gt (by omega) hj)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ ((p - 1) / 2 - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_sub, mul_one, mul_assoc, ← pow_add,
    show k + ((p - 1) / 2 - 2 * k) = (p - 1) / 2 - k by omega,
    coeff_dirichletPolyF_sub_eq_neg hp4 hp3 (k := k) (by omega), C_neg]; ring
/-- **Paired polynomial decomposition of $g(X)$**: for a prime $p \equiv 3 \pmod 4$ with $p > 3$
and $l = (p - 1)/2$, $g(X) = \sum_{k = 0}^{(l - 1)/2} g_k X^k (X^{l - 2k} + 1)$. -/
theorem dirichletPolyG_eq_sum_paired {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    dirichletPolyG p = ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
      C ((dirichletPolyG p).coeff k) * X ^ k * (X ^ ((p - 1) / 2 - 2 * k) + 1) := by
  conv_lhs => rw [poly_eq_sum_paired_odd (dirichletPolyG p) (m := ((p - 1) / 2 - 1) / 2) (by omega)
    (fun _ hj ↦ coeff_dirichletPolyG_eq_zero_of_ge (by omega) hj.le)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ ((p - 1) / 2 - 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_dirichletPolyG_sub_eq hp4 hp3 (by omega), mul_add, mul_one, mul_assoc, ← pow_add,
    show k + ((p - 1) / 2 - 2 * k) = (p - 1) / 2 - k by omega]
end CaseModFourThreePolys
section CaseModFourThreeEvalI
/-- The octic imaginary sign $i^* \in \{\pm i\} \subseteq \mathbb{C}$ attached to $p$:
$i^* = -i$ if $p \equiv 3 \pmod 8$, and $i^* = i$ otherwise ($p \equiv 7 \pmod 8$). -/
noncomputable def pellImagSign (p : ℕ) : ℂ := if p % 8 = 3 then -Complex.I else Complex.I
theorem pellImagSign_def (p : ℕ) :
    pellImagSign p = if p % 8 = 3 then -Complex.I else Complex.I := by rfl
/-- When $p \equiv 3 \pmod 8$, `pellImagSign p = -Complex.I`. -/
theorem pellImagSign_of_mod_eight_eq_three {p : ℕ} (hp8 : p % 8 = 3) :
    pellImagSign p = -Complex.I := ite_eq_left hp8
/-- When $p \not\equiv 3 \pmod 8$, `pellImagSign p = Complex.I`. -/
theorem pellImagSign_of_mod_eight_ne_three {p : ℕ} (hp8 : p % 8 ≠ 3) :
    pellImagSign p = Complex.I := ite_eq_right hp8
/-- For every $p \in \mathbb{N}$, $(i^*)^2 = -1$. -/
@[simp, grind =] theorem pellImagSign_sq (p : ℕ) : pellImagSign p ^ 2 = -1 := by
  rw [pellImagSign_def]; split_ifs <;> simp
private lemma I_pow_mod_four (n : ℕ) : Complex.I ^ n = Complex.I ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
/-- Modulo-$4$ evaluation of $i^k (i^{(p - 1)/2 - 2k} - 1)$ when $p \equiv 3 \pmod 8$ and
$2k \le (p - 1)/2$. -/
theorem I_pow_mul_I_pow_sub_one_of_mod_eight_eq_three {p k : ℕ} (hp8 : p % 8 = 3)
    (hk : 2 * k ≤ (p - 1) / 2) :
    Complex.I ^ k * (Complex.I ^ ((p - 1) / 2 - 2 * k) - 1) =
      if k % 4 = 1 ∨ k % 4 = 2 then 1 - Complex.I else -(1 - Complex.I) := by
  rw [mul_sub, mul_one, ← pow_add, show k + ((p - 1) / 2 - 2 * k) = (p - 1) / 2 - k by omega,
    I_pow_mod_four ((p - 1) / 2 - k), I_pow_mod_four k]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · rw [show ((p - 1) / 2 - k) % 4 = 1 by omega, h, pow_one, pow_zero, ite_eq_right (by decide)]
    ring
  · rw [show ((p - 1) / 2 - k) % 4 = 0 by omega, h, pow_zero, pow_one, ite_eq_left (by decide)]
  · rw [show ((p - 1) / 2 - k) % 4 = 3 by omega, h, Complex.I_pow_three, Complex.I_sq,
      ite_eq_left (by decide)]; ring
  · rw [show ((p - 1) / 2 - k) % 4 = 2 by omega, h, Complex.I_sq, Complex.I_pow_three,
      ite_eq_right (by decide)]; ring
/-- Modulo-$4$ evaluation of $i^k (i^{(p - 1)/2 - 2k} - 1)$ when $p \equiv 7 \pmod 8$ and
$2k \le (p - 1)/2$. -/
theorem I_pow_mul_I_pow_sub_one_of_mod_eight_eq_seven {p k : ℕ} (hp8 : p % 8 = 7)
    (hk : 2 * k ≤ (p - 1) / 2) :
    Complex.I ^ k * (Complex.I ^ ((p - 1) / 2 - 2 * k) - 1) =
      if k % 4 = 2 ∨ k % 4 = 3 then 1 + Complex.I else -(1 + Complex.I) := by
  rw [mul_sub, mul_one, ← pow_add, show k + ((p - 1) / 2 - 2 * k) = (p - 1) / 2 - k by omega,
    I_pow_mod_four ((p - 1) / 2 - k), I_pow_mod_four k]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
  · rw [show ((p - 1) / 2 - k) % 4 = 3 by omega, h, Complex.I_pow_three, pow_zero,
      ite_eq_right (by decide)]; ring
  · rw [show ((p - 1) / 2 - k) % 4 = 2 by omega, h, Complex.I_sq, pow_one,
      ite_eq_right (by decide)]; ring
  · rw [show ((p - 1) / 2 - k) % 4 = 1 by omega, h, pow_one, Complex.I_sq,
      ite_eq_left (by decide)]; ring
  · rw [show ((p - 1) / 2 - k) % 4 = 0 by omega, h, pow_zero, Complex.I_pow_three,
      ite_eq_left (by decide)]; ring
private lemma I_pow_mul_I_pow_add_one_of_mod_four_eq_three {p k : ℕ} (hp4 : p % 4 = 3)
    (hk : 2 * k ≤ (p - 1) / 2) :
    Complex.I ^ k * (Complex.I ^ ((p - 1) / 2 - 2 * k) + 1) =
      ((if p % 8 = 3 then if k % 4 = 0 ∨ k % 4 = 1 then (1 : ℤ) else -1
        else if k % 4 = 0 ∨ k % 4 = 3 then (1 : ℤ) else -1) : ℂ) * (1 - pellImagSign p) := by
  rw [mul_add, mul_one, ← pow_add, show k + ((p - 1) / 2 - 2 * k) = (p - 1) / 2 - k by omega,
    I_pow_mod_four ((p - 1) / 2 - k), I_pow_mod_four k, pellImagSign_def]
  rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with h8 | h8
  · rw [ite_eq_left h8, ite_eq_left h8]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · rw [show ((p - 1) / 2 - k) % 4 = 1 by omega, h, pow_one, pow_zero, ite_eq_left (by decide),
        Int.cast_one]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 0 by omega, h, pow_zero, pow_one, ite_eq_left (by decide),
        Int.cast_one]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 3 by omega, h, Complex.I_pow_three, Complex.I_sq,
        ite_eq_right (by decide)]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 2 by omega, h, Complex.I_sq, Complex.I_pow_three,
        ite_eq_right (by decide)]; ring
  · have hne3 : p % 8 ≠ 3 := by omega
    rw [ite_eq_right hne3, ite_eq_right hne3]
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h
    · rw [show ((p - 1) / 2 - k) % 4 = 3 by omega, h, Complex.I_pow_three, pow_zero,
        ite_eq_left (by decide), Int.cast_one]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 2 by omega, h, Complex.I_sq, pow_one,
        ite_eq_right (by decide)]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 1 by omega, h, pow_one, Complex.I_sq,
        ite_eq_right (by decide)]; ring
    · rw [show ((p - 1) / 2 - k) % 4 = 0 by omega, h, pow_zero, Complex.I_pow_three,
        ite_eq_left (by decide), Int.cast_one]; ring
/-- The integer coordinate $y_2 \in \mathbb{Z}$ defined by $f(i) = y_2 (1 + i^*)$ for primes
$p \equiv 3 \pmod 4$, $p > 3$. -/
noncomputable def dirichletGaussY (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
    (if p % 8 = 3 then if k % 4 = 1 ∨ k % 4 = 2 then (1 : ℤ) else -1
      else if k % 4 = 2 ∨ k % 4 = 3 then (1 : ℤ) else -1) *
      (dirichletPolyF p).coeff ((p - 1) / 2 - k)
/-- The integer coordinate $\xi_2 \in \mathbb{Z}$ defined by $g(i) = \xi_2 (1 - i^*)$ for primes
$p \equiv 3 \pmod 4$, $p > 3$. -/
noncomputable def dirichletGaussXi (p : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
    (if p % 8 = 3 then if k % 4 = 0 ∨ k % 4 = 1 then (1 : ℤ) else -1
      else if k % 4 = 0 ∨ k % 4 = 3 then (1 : ℤ) else -1) * (dirichletPolyG p).coeff k
theorem dirichletGaussY_def (p : ℕ) : dirichletGaussY p =
    ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
      (if p % 8 = 3 then if k % 4 = 1 ∨ k % 4 = 2 then (1 : ℤ) else -1
        else if k % 4 = 2 ∨ k % 4 = 3 then (1 : ℤ) else -1) *
        (dirichletPolyF p).coeff ((p - 1) / 2 - k) := by rfl
theorem dirichletGaussXi_def (p : ℕ) : dirichletGaussXi p =
    ∑ k ∈ Finset.range (((p - 1) / 2 - 1) / 2 + 1),
      (if p % 8 = 3 then if k % 4 = 0 ∨ k % 4 = 1 then (1 : ℤ) else -1
        else if k % 4 = 0 ∨ k % 4 = 3 then (1 : ℤ) else -1) * (dirichletPolyG p).coeff k := by rfl
/-- **Evaluation of $f(X)$ at $i$** ($p \equiv 3 \pmod 4$, $p > 3$):
$f(i) = y_2 (1 + i^*)$. -/
theorem aeval_I_dirichletPolyF {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Polynomial.aeval Complex.I (dirichletPolyF p) =
      (dirichletGaussY p : ℂ) * (1 + pellImagSign p) := by
  conv_lhs => rw [dirichletPolyF_eq_sum_paired hp4 hp3]
  rw [map_sum, dirichletGaussY_def, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : 2 * k ≤ (p - 1) / 2 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
  simp only [map_mul, map_pow, map_sub, map_one, aeval_X, eq_intCast, map_intCast, mul_assoc]
  rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with h8 | h8
  · rw [I_pow_mul_I_pow_sub_one_of_mod_eight_eq_three h8 hkm,
      pellImagSign_of_mod_eight_eq_three h8, ite_eq_left h8]; split_ifs <;> push_cast <;> ring
  · have hne3 : p % 8 ≠ 3 := by omega
    rw [I_pow_mul_I_pow_sub_one_of_mod_eight_eq_seven h8 hkm,
      pellImagSign_of_mod_eight_ne_three hne3, ite_eq_right hne3]; split_ifs <;> push_cast <;> ring
/-- **Evaluation of $g(X)$ at $i$** ($p \equiv 3 \pmod 4$, $p > 3$):
$g(i) = \xi_2 (1 - i^*)$. -/
theorem aeval_I_dirichletPolyG {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Polynomial.aeval Complex.I (dirichletPolyG p) =
      (dirichletGaussXi p : ℂ) * (1 - pellImagSign p) := by
  conv_lhs => rw [dirichletPolyG_eq_sum_paired hp4 hp3]
  rw [map_sum, dirichletGaussXi_def, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : 2 * k ≤ (p - 1) / 2 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
  simp only [map_mul, map_pow, map_add, map_one, aeval_X, eq_intCast, map_intCast, mul_assoc]
  rw [I_pow_mul_I_pow_add_one_of_mod_four_eq_three hp4 hkm]; push_cast; ring
/-- For every prime $p \equiv 3 \pmod 4$ (including $p = 3$), $4 \Phi_p(i) = 4i$ in $\mathbb{C}$. -/
theorem four_mul_aeval_I_cyclotomic_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    4 * Polynomial.aeval Complex.I (Polynomial.cyclotomic p ℤ) = 4 * Complex.I := by
  have hm := congrArg (Polynomial.aeval Complex.I) (cyclotomic_prime_mul_X_sub_one ℤ p)
  simp only [map_mul, map_sub, map_pow, map_one, aeval_X] at hm
  rw [I_pow_mod_four p, hp4, Complex.I_pow_three] at hm
  have hne : (Complex.I - 1 : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im (sub_eq_zero.mp h); norm_num at this
  rw [mul_right_cancel₀ hne (hm.trans (by rw [mul_sub, mul_one, Complex.I_mul_I]; ring))]
/-- **Auxiliary norm equation at $i$**: $y_2^2 - p \xi_2^2 = \mp 2$ for primes
$p \equiv 3, 7 \pmod 8$ with $p > 3$. -/
theorem dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    dirichletGaussY p ^ 2 - (p : ℤ) * dirichletGaussXi p ^ 2 = if p % 8 = 3 then -2 else 2 := by
  have hnorm := congrArg (Polynomial.aeval Complex.I)
    (four_mul_cyclotomic_eq_dirichletPolyF_sq_sub (p := p) (by omega))
  simp only [map_mul, map_ofNat, map_sub, map_pow, eq_intCast, map_intCast] at hnorm
  rw [four_mul_aeval_I_cyclotomic_of_mod_four_eq_three hp4,
    oddPrimeDiscriminant_of_mod_four_eq_three hp4, Int.cast_neg, Int.cast_natCast,
    aeval_I_dirichletPolyF hp4 hp3, aeval_I_dirichletPolyG hp4 hp3] at hnorm
  have hs : pellImagSign p ^ 2 = -1 := pellImagSign_sq p
  have hcomb : 2 * pellImagSign p *
      ((dirichletGaussY p : ℂ) ^ 2 - (p : ℂ) * (dirichletGaussXi p : ℂ) ^ 2) = 4 * Complex.I := by
    linear_combination -hnorm -
      ((dirichletGaussY p : ℂ) ^ 2 + (p : ℂ) * (dirichletGaussXi p : ℂ) ^ 2) * hs
  have hval : ((dirichletGaussY p ^ 2 - (p : ℤ) * dirichletGaussXi p ^ 2 : ℤ) : ℂ) =
      -2 * pellImagSign p * Complex.I := by
    push_cast; linear_combination -(1 / 2 : ℂ) * pellImagSign p * hcomb +
      ((dirichletGaussY p : ℂ) ^ 2 - (p : ℂ) * (dirichletGaussXi p : ℂ) ^ 2) * hs
  apply Int.cast_injective (α := ℂ); rw [hval]; split_ifs with hp8
  · rw [pellImagSign_of_mod_eight_eq_three hp8]
    calc -2 * -Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
      _ = ((-2 : ℤ) : ℂ) := by rw [Complex.I_mul_I]; norm_num
  · rw [pellImagSign_of_mod_eight_ne_three hp8, mul_assoc, Complex.I_mul_I]; norm_num
/-- Squared form of the auxiliary norm equation for primes $p \equiv 3 \pmod 4$ with $p > 3$:
$(y_2^2 - p \xi_2^2)^2 = 4$. -/
theorem dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq_sq {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    (dirichletGaussY p ^ 2 - (p : ℤ) * dirichletGaussXi p ^ 2) ^ 2 = 4 := by
  rw [dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq hp4 hp3]; split_ifs <;> norm_num
private lemma odd_dirichletGaussY_and_Xi {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Odd (dirichletGaussY p) ∧ Odd (dirichletGaussXi p) := by
  have hd := dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq hp4 hp3
  have hmod : (dirichletGaussY p : ZMod 4) ^ 2 -
      (3 : ZMod 4) * (dirichletGaussXi p : ZMod 4) ^ 2 = 2 := by
    have hp_mod : (p : ZMod 4) = 3 := by rw [← ZMod.natCast_mod p 4, hp4]; rfl
    have hcast : ((dirichletGaussY p ^ 2 - (p : ℤ) * dirichletGaussXi p ^ 2 : ℤ) : ZMod 4) = 2 := by
      rw [hd]; split_ifs <;> decide
    push_cast at hcast; rwa [hp_mod] at hcast
  have hdec : ∀ Y X : ZMod 4, Y ^ 2 - 3 * X ^ 2 = 2 →
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) Y = 1 ∧
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) X = 1 := by decide
  obtain ⟨hY, hX⟩ := hdec (dirichletGaussY p : ZMod 4) (dirichletGaussXi p : ZMod 4) hmod
  simp only [map_intCast] at hY hX
  have hndvdY : ¬ (2 : ℤ) ∣ dirichletGaussY p := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h).symm.trans hY)
  have hndvdX : ¬ (2 : ℤ) ∣ dirichletGaussXi p := fun h ↦
    (by decide : (0 : ZMod 2) ≠ 1) (((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h).symm.trans hX)
  exact ⟨Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hndvdY),
    Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hndvdX)⟩
/-- For any prime $p \equiv 3 \pmod 4$ with $p > 3$, `dirichletGaussY p` is odd. -/
theorem odd_dirichletGaussY {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Odd (dirichletGaussY p) := (odd_dirichletGaussY_and_Xi hp4 hp3).1
/-- For any prime $p \equiv 3 \pmod 4$ with $p > 3$, `dirichletGaussXi p` is odd. -/
theorem odd_dirichletGaussXi {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Odd (dirichletGaussXi p) := (odd_dirichletGaussY_and_Xi hp4 hp3).2
/-- For any prime $p \equiv 3 \pmod 4$ with $p > 3$, $2$ divides $y_2^2 + p \xi_2^2$. -/
theorem two_dvd_dirichletGaussY_sq_add_prime_mul_dirichletGaussXi_sq {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    (2 : ℤ) ∣ dirichletGaussY p ^ 2 + (p : ℤ) * dirichletGaussXi p ^ 2 :=
  even_iff_two_dvd.mp <| ((odd_dirichletGaussY hp4 hp3).pow).add_odd
    ((Int.odd_iff.mpr (by omega)).mul (odd_dirichletGaussXi hp4 hp3).pow)
section ConcretePrimesAndThreeCounterexample
local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
/-- Explicit evaluation at $p = 7$: `dirichletPolyF 7 = 2 * X ^ 3 + X ^ 2 - X - 2`. -/
@[simp, grind =] theorem dirichletPolyF_seven : dirichletPolyF 7 = 2 * X ^ 3 + X ^ 2 - X - 2 := by
  have h3 := coeff_dirichletPolyF_half (p := 7) (by decide)
  have h2 := coeff_dirichletPolyF_sub_one (p := 7) (by decide)
  have h1 : (dirichletPolyF 7).coeff 1 = -1 := by
    simpa [h2] using coeff_dirichletPolyF_sub_eq_neg (p := 7) rfl (by decide) (k := 2) (by decide)
  have h0 := coeff_zero_dirichletPolyF_of_mod_four_eq_three (p := 7) rfl (by decide)
  ext (_ | _ | _ | _ | i) <;> [simp [h0]; simp [h1, coeff_X];
    simp [h2, coeff_X]; simp [h3, coeff_X]; skip]
  rw [coeff_dirichletPolyF_eq_zero_of_gt (p := 7) (by decide) (by omega)]
  simp [coeff_X_pow, coeff_X]
/-- Explicit evaluation at $p = 7$: `dirichletPolyG 7 = -X ^ 2 - X`. -/
@[simp, grind =] theorem dirichletPolyG_seven : dirichletPolyG 7 = -X ^ 2 - X := by
  have h2 := coeff_dirichletPolyG_sub_one (p := 7) (by decide)
  have h1 : (dirichletPolyG 7).coeff 1 = -1 := by
    simpa [h2] using coeff_dirichletPolyG_sub_eq (p := 7) rfl (by decide) (k := 2) (by decide)
  have h0 := coeff_zero_dirichletPolyG (p := 7) (by decide)
  ext (_ | _ | _ | i) <;> [simp [h0]; simp [h1, coeff_X]; simp [h2, coeff_X]; skip]
  rw [coeff_dirichletPolyG_eq_zero_of_ge (p := 7) (by decide) (by omega)]
  simp [coeff_X_pow, coeff_X]
@[simp, grind =] theorem dirichletGaussY_seven : dirichletGaussY 7 = -3 := by
  rw [dirichletGaussY_def, show ((7 - 1) / 2 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
    Finset.sum_range_one, dirichletPolyF_seven]; norm_num [coeff_X_pow, coeff_X]
@[simp, grind =] theorem dirichletGaussXi_seven : dirichletGaussXi 7 = 1 := by
  rw [dirichletGaussXi_def, show ((7 - 1) / 2 - 1) / 2 + 1 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_one, dirichletPolyG_seven]; norm_num [coeff_X]
private lemma coeff_sq_eq_sum_range (P : ℤ[X]) (n : ℕ) :
    (P ^ 2).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * P.coeff (n - i) := by
  rw [sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * P.coeff j) n]
private lemma coeff_three_and_two_eleven :
    (dirichletPolyF 11).coeff 3 = -2 ∧ (dirichletPolyG 11).coeff 2 = 0 := by
  have hf5 := coeff_dirichletPolyF_half (p := 11) (by decide)
  have hf4 := coeff_dirichletPolyF_sub_one (p := 11) (by decide)
  have hf2 := coeff_dirichletPolyF_sub_eq_neg (p := 11) rfl (by decide) (k := 3) (by decide)
  have hf1 : (dirichletPolyF 11).coeff 1 = -1 := by
    simpa [hf4] using coeff_dirichletPolyF_sub_eq_neg (p := 11) rfl (by decide) (k := 4) (by decide)
  have hf0 := coeff_zero_dirichletPolyF_of_mod_four_eq_three (p := 11) rfl (by decide)
  have hf_gt (k : ℕ) (hk : 5 < k) := coeff_dirichletPolyF_eq_zero_of_gt (p := 11) (by decide) hk
  have hg4 := coeff_dirichletPolyG_sub_one (p := 11) (by decide)
  have hg3 := coeff_dirichletPolyG_sub_eq (p := 11) rfl (by decide) (k := 2) (by decide)
  have hg1 : (dirichletPolyG 11).coeff 1 = -1 := by
    simpa [hg4] using coeff_dirichletPolyG_sub_eq (p := 11) rfl (by decide) (k := 4) (by decide)
  have hg0 := coeff_zero_dirichletPolyG (p := 11) (by decide)
  have hg_ge (k : ℕ) (hk : 5 ≤ k) := coeff_dirichletPolyG_eq_zero_of_ge (p := 11) (by decide) hk
  have hcyc (m : ℕ) (hm : m < 11) : (4 * Polynomial.cyclotomic 11 ℤ).coeff m = 4 := by
    rw [← C_ofNat, coeff_C_mul, cyclotomic_prime ℤ 11, finsetSum_coeff]
    simp [coeff_X_pow, Finset.mem_range.mpr hm]
  have hnorm := four_mul_cyclotomic_eq_dirichletPolyF_sq_sub (p := 11) (by decide)
  rw [oddPrimeDiscriminant_of_mod_four_eq_three (by decide : 11 % 4 = 3)] at hnorm
  have hc8 := congrArg (fun P : ℤ[X] ↦ P.coeff 8) hnorm
  have hc7 := congrArg (fun P : ℤ[X] ↦ P.coeff 7) hnorm
  rw [hcyc 8 (by decide), coeff_sub, coeff_C_mul, coeff_sq_eq_sum_range _ 8,
    coeff_sq_eq_sum_range _ 8] at hc8
  rw [hcyc 7 (by decide), coeff_sub, coeff_C_mul, coeff_sq_eq_sum_range _ 7,
    coeff_sq_eq_sum_range _ 7] at hc7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, zero_add] at hc8 hc7
  rw [hf0, hf1, hf2, hf4, hf5, hf_gt 6 (by decide), hf_gt 7 (by decide), hf_gt 8 (by decide),
    hg0, hg1, hg3, hg4, hg_ge 5 (by decide), hg_ge 6 (by decide), hg_ge 7 (by decide),
    hg_ge 8 (by decide)] at hc8
  rw [hf0, hf1, hf2, hf4, hf5, hf_gt 6 (by decide), hf_gt 7 (by decide), hg0, hg1, hg3, hg4,
    hg_ge 5 (by decide), hg_ge 6 (by decide), hg_ge 7 (by decide)] at hc7
  exact ⟨by omega, by omega⟩
/-- Explicit evaluation at $p = 11$:
`dirichletPolyF 11 = 2 * X ^ 5 + X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - X - 2`. -/
@[simp, grind =] theorem dirichletPolyF_eleven :
    dirichletPolyF 11 = 2 * X ^ 5 + X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - X - 2 := by
  obtain ⟨hc, -⟩ := coeff_three_and_two_eleven
  have hf5 := coeff_dirichletPolyF_half (p := 11) (by decide)
  have hf4 := coeff_dirichletPolyF_sub_one (p := 11) (by decide)
  have hf2 : (dirichletPolyF 11).coeff 2 = 2 := by
    simpa [hc] using coeff_dirichletPolyF_sub_eq_neg (p := 11) rfl (by decide) (k := 3) (by decide)
  have hf1 : (dirichletPolyF 11).coeff 1 = -1 := by
    simpa [hf4] using coeff_dirichletPolyF_sub_eq_neg (p := 11) rfl (by decide) (k := 4) (by decide)
  have hf0 := coeff_zero_dirichletPolyF_of_mod_four_eq_three (p := 11) rfl (by decide)
  ext (_ | _ | _ | _ | _ | _ | i) <;> [simp [hf0];
    simp [hf1, coeff_X]; simp [hf2, coeff_X];
    simp [hc, coeff_X]; simp [hf4, coeff_X];
    simp [hf5, coeff_X]; skip]
  rw [coeff_dirichletPolyF_eq_zero_of_gt (p := 11) (by decide) (by omega)]
  simp [coeff_X_pow, coeff_X]
/-- Explicit evaluation at $p = 11$: `dirichletPolyG 11 = -X ^ 4 - X`. -/
@[simp, grind =] theorem dirichletPolyG_eleven : dirichletPolyG 11 = -X ^ 4 - X := by
  obtain ⟨-, hd⟩ := coeff_three_and_two_eleven
  have hg4 := coeff_dirichletPolyG_sub_one (p := 11) (by decide)
  have hg3 : (dirichletPolyG 11).coeff 3 = 0 := by
    simpa [hd] using coeff_dirichletPolyG_sub_eq (p := 11) rfl (by decide) (k := 2) (by decide)
  have hg1 : (dirichletPolyG 11).coeff 1 = -1 := by
    simpa [hg4] using coeff_dirichletPolyG_sub_eq (p := 11) rfl (by decide) (k := 4) (by decide)
  have hg0 := coeff_zero_dirichletPolyG (p := 11) (by decide)
  ext (_ | _ | _ | _ | _ | i) <;> [simp [hg0]; simp [hg1, coeff_X]; simp [hd, coeff_X];
    simp [hg3, coeff_X]; simp [hg4, coeff_X]; skip]
  rw [coeff_dirichletPolyG_eq_zero_of_ge (p := 11) (by decide) (by omega)]
  simp [coeff_X_pow, coeff_X]
@[simp, grind =] theorem dirichletGaussY_eleven : dirichletGaussY 11 = -3 := by
  rw [dirichletGaussY_def, show ((11 - 1) / 2 - 1) / 2 + 1 = 3 by decide, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, dirichletPolyF_eleven]
  norm_num [coeff_X_pow, coeff_X]
@[simp, grind =] theorem dirichletGaussXi_eleven : dirichletGaussXi 11 = -1 := by
  rw [dirichletGaussXi_def, show ((11 - 1) / 2 - 1) / 2 + 1 = 3 by decide, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, dirichletPolyG_eleven]; norm_num [coeff_X]
/-- At the boundary prime $p = 3$, $24$ does not divide $3^2 - 1 = 8$. -/
theorem not_twentyFour_dvd_three_sq_sub_one : ¬ (24 ∣ 3 ^ 2 - 1) := by decide
/-- At the boundary prime $p = 3$, `(dirichletPolyF 3).coeff 0 = 1 ≠ -2`. -/
theorem coeff_zero_dirichletPolyF_three_ne_neg_two :
    (dirichletPolyF 3).coeff 0 = 1 ∧ (dirichletPolyF 3).coeff 0 ≠ -2 := by
  rw [dirichletPolyF_three]; simp
/-- At $p = 3$, $f(i) = 1 + 2i \notin \mathbb{Z}(1 + i^*) = \mathbb{Z}(1 - i)$. -/
theorem not_exists_int_aeval_I_dirichletPolyF_three :
    ¬ ∃ y₂ : ℤ,
      Polynomial.aeval Complex.I (dirichletPolyF 3) = (y₂ : ℂ) * (1 + pellImagSign 3) := by
  rintro ⟨y₂, hy⟩
  rw [dirichletPolyF_three, pellImagSign_of_mod_eight_eq_three (by decide : 3 % 8 = 3)] at hy
  simp only [map_add, map_mul, map_ofNat, map_one, aeval_X] at hy
  have hre := congrArg Complex.re hy; have him := congrArg Complex.im hy; simp at hre him; linarith
end ConcretePrimesAndThreeCounterexample
end CaseModFourThreeEvalI
end ZMod
namespace Pell
section CaseModFourThreeAndOddPrimeSolutions
/-- Pell equation proof obligation for `Pell.cyclotomicSolModFourThree`. -/
theorem cyclotomicSolModFourThree_prop {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    ((ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) / 2) ^ 2 -
      (p : ℤ) * (ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p) ^ 2 = 1 := by
  have hmul := Int.mul_ediv_cancel'
    (ZMod.two_dvd_dirichletGaussY_sq_add_prime_mul_dirichletGaussXi_sq hp4 hp3)
  have hsq4 := ZMod.dirichletGaussY_sq_sub_prime_mul_dirichletGaussXi_sq_sq hp4 hp3
  set a := (ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) / 2
  have h4 : 4 * (a ^ 2 - (p : ℤ) * (ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p) ^ 2) = 4 :=
    calc 4 * (a ^ 2 - (p : ℤ) * (ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p) ^ 2)
        = (2 * a) ^ 2 - 4 * (p : ℤ) * ZMod.dirichletGaussY p ^ 2 *
            ZMod.dirichletGaussXi p ^ 2 := by ring
      _ = (ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) ^ 2 -
            4 * (p : ℤ) * ZMod.dirichletGaussY p ^ 2 * ZMod.dirichletGaussXi p ^ 2 := by rw [hmul]
      _ = (ZMod.dirichletGaussY p ^ 2 - (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) ^ 2 := by ring
      _ = 4 := hsq4
  omega
/-- Explicit cyclotomic solution to Pell's equation $x^2 - p y^2 = 1$ for any prime
$p \equiv 3 \pmod 4$ with $p > 3$. -/
noncomputable def cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : Pell.Solution₁ p :=
  Pell.Solution₁.mk ((ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) / 2)
    (ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p) (cyclotomicSolModFourThree_prop hp4 hp3)
theorem cyclotomicSolModFourThree_def (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    cyclotomicSolModFourThree p hp4 hp3 =
      Pell.Solution₁.mk ((ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) / 2)
        (ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p)
        (cyclotomicSolModFourThree_prop hp4 hp3) := by rfl
@[simp, grind =] theorem x_cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : (cyclotomicSolModFourThree p hp4 hp3).x =
      (ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2) / 2 := by rfl
@[simp, grind =] theorem y_cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : (cyclotomicSolModFourThree p hp4 hp3).y =
      ZMod.dirichletGaussY p * ZMod.dirichletGaussXi p := by rfl
/-- For prime $p \equiv 3 \pmod 4$ ($p > 3$), `(cyclotomicSolModFourThree p hp4 hp3).x > 1`. -/
theorem one_lt_x_cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : 1 < (cyclotomicSolModFourThree p hp4 hp3).x := by
  rw [x_cyclotomicSolModFourThree]
  have hy0 : ZMod.dirichletGaussY p ≠ 0 := by
    obtain ⟨_, _⟩ := ZMod.odd_dirichletGaussY hp4 hp3; omega
  have hξ0 : ZMod.dirichletGaussXi p ≠ 0 := by
    obtain ⟨_, _⟩ := ZMod.odd_dirichletGaussXi hp4 hp3; omega
  have hy1 := sq_pos_of_ne_zero hy0; have hξ1 := sq_pos_of_ne_zero hξ0
  have hp4_le : (4 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have : 5 ≤ ZMod.dirichletGaussY p ^ 2 + (p : ℤ) * ZMod.dirichletGaussXi p ^ 2 := by nlinarith
  omega
/-- For every prime $p \equiv 3 \pmod 4$ with $p > 3$, `(cyclotomicSolModFourThree p hp4 hp3).y` is
odd. -/
theorem odd_y_cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp3 : 3 < p) :
    Odd (cyclotomicSolModFourThree p hp4 hp3).y :=
  (ZMod.odd_dirichletGaussY hp4 hp3).mul (ZMod.odd_dirichletGaussXi hp4 hp3)
/-- For every prime $p \equiv 3 \pmod 4$ with $p > 3$,
`(cyclotomicSolModFourThree p hp4 hp3).y ≠ 0`. -/
theorem y_cyclotomicSolModFourThree_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : (cyclotomicSolModFourThree p hp4 hp3).y ≠ 0 :=
  Pell.Solution₁.y_ne_zero_of_one_lt_x (one_lt_x_cyclotomicSolModFourThree p hp4 hp3)
/-- **Complex evaluation formula for `Pell.cyclotomicSolModFourThree`** in terms of $f(i)$ and
$g(i)$: $(x, y) = \left(\frac{i^*}{4}(p g(i)^2 - f(i)^2), \frac{1}{2} g(i) f(i)\right)$. -/
theorem complexCast_cyclotomicSolModFourThree (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : (((cyclotomicSolModFourThree p hp4 hp3).x : ℂ),
      ((cyclotomicSolModFourThree p hp4 hp3).y : ℂ)) =
      ((ZMod.pellImagSign p / 4) * ((p : ℂ) * Polynomial.aeval Complex.I (ZMod.dirichletPolyG p) ^ 2
        - Polynomial.aeval Complex.I (ZMod.dirichletPolyF p) ^ 2),
        (1 / 2 : ℂ) * Polynomial.aeval Complex.I (ZMod.dirichletPolyG p) *
          Polynomial.aeval Complex.I (ZMod.dirichletPolyF p)) := by
  have hmul : (2 : ℂ) * ((cyclotomicSolModFourThree p hp4 hp3).x : ℂ) =
      (ZMod.dirichletGaussY p : ℂ) ^ 2 + (p : ℂ) * (ZMod.dirichletGaussXi p : ℂ) ^ 2 := by
    rw [x_cyclotomicSolModFourThree]; exact_mod_cast Int.mul_ediv_cancel'
      (ZMod.two_dvd_dirichletGaussY_sq_add_prime_mul_dirichletGaussXi_sq hp4 hp3)
  rw [y_cyclotomicSolModFourThree, ZMod.aeval_I_dirichletPolyF hp4 hp3,
    ZMod.aeval_I_dirichletPolyG hp4 hp3]
  have hs : ZMod.pellImagSign p ^ 2 = -1 := ZMod.pellImagSign_sq p
  refine Prod.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ?_) ?_
  · rw [hmul]; linear_combination (((ZMod.dirichletGaussY p : ℂ) ^ 2 +
      (p : ℂ) * (ZMod.dirichletGaussXi p : ℂ) ^ 2) - (1 / 2 : ℂ) *
      ((p : ℂ) * (ZMod.dirichletGaussXi p : ℂ) ^ 2 - (ZMod.dirichletGaussY p : ℂ) ^ 2) *
      ZMod.pellImagSign p) * hs
  · push_cast; linear_combination
      (1 / 2 : ℂ) * (ZMod.dirichletGaussXi p : ℂ) * (ZMod.dirichletGaussY p : ℂ) * hs
local instance instFactPrimeThreePell : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeSevenPell : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeElevenPell : Fact (Nat.Prime 11) := ⟨by decide⟩
/-- Concrete evaluation at $p = 7$: `(cyclotomicSolModFourThree 7 rfl (by decide)).x = 8`. -/
theorem x_cyclotomicSolModFourThree_seven :
    (cyclotomicSolModFourThree 7 rfl (by decide)).x = 8 := by simp
/-- Concrete evaluation at $p = 7$: `(cyclotomicSolModFourThree 7 rfl (by decide)).y = -3`. -/
theorem y_cyclotomicSolModFourThree_seven :
    (cyclotomicSolModFourThree 7 rfl (by decide)).y = -3 := by simp
/-- Concrete evaluation at $p = 11$: `(cyclotomicSolModFourThree 11 rfl (by decide)).x = 10`. -/
theorem x_cyclotomicSolModFourThree_eleven :
    (cyclotomicSolModFourThree 11 rfl (by decide)).x = 10 := by simp
/-- Concrete evaluation at $p = 11$: `(cyclotomicSolModFourThree 11 rfl (by decide)).y = 3`. -/
theorem y_cyclotomicSolModFourThree_eleven :
    (cyclotomicSolModFourThree 11 rfl (by decide)).y = 3 := by simp
/-- **Boundary counterexample at $p = 3$**: for both choices $g = \pm \mathrm{dirichletPolyG}(3)$
from the Gauss–Dirichlet decomposition at $p = 3$, the Gaussian-evaluation expression at $i$
yields non-integers. -/
theorem not_exists_int_pellImagSign_aeval_I_three :
    ∀ g : ℤ[X], (g = ZMod.dirichletPolyG 3 ∨ g = -ZMod.dirichletPolyG 3) →
      ¬ ∃ a b : ℤ, ((ZMod.pellImagSign 3 / 4) * ((3 : ℂ) * Polynomial.aeval Complex.I g ^ 2 -
            Polynomial.aeval Complex.I (ZMod.dirichletPolyF 3) ^ 2) = (a : ℂ) ∧
          (1 / 2 : ℂ) * Polynomial.aeval Complex.I g *
            Polynomial.aeval Complex.I (ZMod.dirichletPolyF 3) = (b : ℂ)) := by
  rintro g hg ⟨a, -, ha, -⟩
  have hg2 : Polynomial.aeval Complex.I g ^ 2 = 1 := by
    rcases hg with rfl | rfl <;> simp [ZMod.dirichletPolyG_three]
  have hf2 : Polynomial.aeval Complex.I (ZMod.dirichletPolyF 3) ^ 2 = -3 + 4 * Complex.I := by
    rw [ZMod.dirichletPolyF_three]; simp only [map_add, map_mul, map_ofNat, map_one, aeval_X]
    calc (2 * Complex.I + 1) ^ 2 = 4 * Complex.I ^ 2 + 4 * Complex.I + 1 := by ring
      _ = -3 + 4 * Complex.I := by rw [Complex.I_sq]; ring
  have hlhs : (ZMod.pellImagSign 3 / 4) * ((3 : ℂ) * Polynomial.aeval Complex.I g ^ 2 -
        Polynomial.aeval Complex.I (ZMod.dirichletPolyF 3) ^ 2) = -1 - (3 / 2 : ℂ) * Complex.I := by
    rw [ZMod.pellImagSign_of_mod_eight_eq_three (by decide : 3 % 8 = 3), hg2, hf2]
    calc (-Complex.I / 4) * (3 * 1 - (-3 + 4 * Complex.I))
        = Complex.I ^ 2 - (3 / 2 : ℂ) * Complex.I := by ring
      _ = -1 - (3 / 2 : ℂ) * Complex.I := by rw [Complex.I_sq]
  rw [hlhs] at ha; have him := congrArg Complex.im ha; simp at him
/-- **Uniform nontrivial Pell solution for every odd prime $p \ne 2$**, combining $(2, 1)$ at
$p = 3$, $p \equiv 1, 5 \pmod 8$, and $p \equiv 3 \pmod 4$ ($p > 3$). -/
noncomputable def cyclotomicOddPrimeSol (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : Pell.Solution₁ p :=
  if hp3 : p = 3 then Pell.Solution₁.mk 2 1 (by subst hp3; norm_num)
  else if hp81 : p % 8 = 1 then cyclotomicSolModEightOne p hp81
  else if hp85 : p % 8 = 5 then cyclotomicSolModEightFive p hp85
  else cyclotomicSolModFourThree p
    (by have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2); omega)
    (by have := (Fact.out : p.Prime).two_le; omega)
theorem cyclotomicOddPrimeSol_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    cyclotomicOddPrimeSol p hp2 = if hp3 : p = 3 then Pell.Solution₁.mk 2 1 (by subst hp3; norm_num)
      else if hp81 : p % 8 = 1 then cyclotomicSolModEightOne p hp81
      else if hp85 : p % 8 = 5 then cyclotomicSolModEightFive p hp85
      else cyclotomicSolModFourThree p
        (by have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2); omega)
        (by have := (Fact.out : p.Prime).two_le; omega) := by rfl
@[simp, grind =] theorem x_cyclotomicOddPrimeSol_three :
    (cyclotomicOddPrimeSol 3 (by decide)).x = 2 := by
  rw [cyclotomicOddPrimeSol_def, dite_eq_left rfl, Pell.Solution₁.x_mk]
@[simp, grind =] theorem y_cyclotomicOddPrimeSol_three :
    (cyclotomicOddPrimeSol 3 (by decide)).y = 1 := by
  rw [cyclotomicOddPrimeSol_def, dite_eq_left rfl, Pell.Solution₁.y_mk]
/-- For a prime $p \equiv 1 \pmod 8$, `cyclotomicOddPrimeSol` agrees with
`cyclotomicSolModEightOne`. -/
theorem cyclotomicOddPrimeSol_of_mod_eight_eq_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 1) :
    cyclotomicOddPrimeSol p (by omega) = cyclotomicSolModEightOne p hp8 := by
  rw [cyclotomicOddPrimeSol_def, dite_eq_right (by omega), dite_eq_left hp8]
/-- For a prime $p \equiv 5 \pmod 8$, `cyclotomicOddPrimeSol` agrees with
`cyclotomicSolModEightFive`. -/
theorem cyclotomicOddPrimeSol_of_mod_eight_eq_five {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    cyclotomicOddPrimeSol p (by omega) = cyclotomicSolModEightFive p hp8 := by
  rw [cyclotomicOddPrimeSol_def, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hp8]
/-- For a prime $p \equiv 3 \pmod 4$ with $p > 3$, `cyclotomicOddPrimeSol` agrees with
`cyclotomicSolModFourThree`. -/
theorem cyclotomicOddPrimeSol_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp3 : 3 < p) : cyclotomicOddPrimeSol p (by omega) = cyclotomicSolModFourThree p hp4 hp3 := by
  rw [cyclotomicOddPrimeSol_def, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]
/-- For every odd prime $p \ne 2$, `(Pell.cyclotomicOddPrimeSol p hp2).x > 1`. -/
theorem one_lt_x_cyclotomicOddPrimeSol (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    1 < (cyclotomicOddPrimeSol p hp2).x := by
  rw [cyclotomicOddPrimeSol_def]; split_ifs with hp3 hp81 hp85 <;> [norm_num;
    exact one_lt_x_cyclotomicSolModEightOne p hp81;
    exact one_lt_x_cyclotomicSolModEightFive p hp85;
    exact one_lt_x_cyclotomicSolModFourThree p _ _]
/-- For every odd prime $p \ne 2$, `(Pell.cyclotomicOddPrimeSol p hp2).y ≠ 0`. -/
theorem y_cyclotomicOddPrimeSol_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (cyclotomicOddPrimeSol p hp2).y ≠ 0 :=
  Pell.Solution₁.y_ne_zero_of_one_lt_x (one_lt_x_cyclotomicOddPrimeSol p hp2)
end CaseModFourThreeAndOddPrimeSolutions
end Pell
namespace ZMod
section CompositeTwoPrimeCyclotomic
/-- **Two-prime cyclotomic polynomial identity**: for distinct primes $p \ne q$,
$\Phi_{pq}(X) (X^p - 1) (X^q - 1) = (X^{pq} - 1) (X - 1)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_mul_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Polynomial.cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  have hp1 : p ≠ 1 := hp.ne_one; have hq1 : q ≠ 1 := hq.ne_one
  have hpq_ne_p : p * q ≠ p := fun h ↦ hq1 (by nlinarith [hp.pos])
  have hpq_ne_q : p * q ≠ q := fun h ↦ hp1 (by nlinarith [hq.pos])
  have hpq_ne_1 : p * q ≠ 1 := by nlinarith [hp.two_le, hq.two_le]
  have hdiv : (p * q).divisors = insert (p * q) (insert p (insert q {1})) := by
    ext d; simp only [Nat.mem_divisors, mul_ne_zero hp.ne_zero hq.ne_zero, ne_eq, not_false_eq_true,
      and_true, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · rcases hp.eq_one_or_self_of_dvd (d.gcd p) (Nat.gcd_dvd_right d p) with hg1 | hgp
      · rcases hq.eq_one_or_self_of_dvd d
          ((Nat.coprime_iff_gcd_eq_one.mpr hg1).dvd_of_dvd_mul_left hd) with rfl | rfl <;> tauto
      · obtain ⟨k, rfl⟩ : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
        rcases hq.eq_one_or_self_of_dvd k ((mul_dvd_mul_iff_left hp.ne_zero).mp hd) with
          rfl | rfl <;> simp
    · rcases hd with rfl | rfl | rfl | rfl <;>
        [exact dvd_rfl; exact dvd_mul_right _ _; exact dvd_mul_left _ _; exact one_dvd _]
  have hprod := prod_cyclotomic_eq_X_pow_sub_one (mul_pos hp.pos hq.pos) ℤ
  rw [hdiv, Finset.prod_insert (by simp [hpq_ne_p, hpq_ne_q, hpq_ne_1]),
    Finset.prod_insert (by simp [hpq, hp1]), Finset.prod_insert (by simp [hq1]),
    Finset.prod_singleton, cyclotomic_one] at hprod
  calc Polynomial.cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1)
      = Polynomial.cyclotomic (p * q) ℤ * (Polynomial.cyclotomic p ℤ * (X - 1)) *
          (Polynomial.cyclotomic q ℤ * (X - 1)) := by
        rw [cyclotomic_prime_mul_X_sub_one ℤ p, cyclotomic_prime_mul_X_sub_one ℤ q]
    _ = Polynomial.cyclotomic (p * q) ℤ *
          (Polynomial.cyclotomic p ℤ * (Polynomial.cyclotomic q ℤ * (X - 1))) * (X - 1) := by ring
    _ = (X ^ (p * q) - 1) * (X - 1) := by rw [hprod]
/-- For primes $p$ and $q$, $\Phi_{pq}(X) \in \mathbb{Z}[X]$ is irreducible over $\mathbb{Z}$. -/
theorem irreducible_cyclotomic_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Irreducible (Polynomial.cyclotomic (p * q) ℤ) :=
  Polynomial.cyclotomic.irreducible (mul_pos hp.pos hq.pos)
private lemma isIntegral_coeff_prod_X_sub_C {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (a : ι → K) (ha : ∀ i ∈ s, IsIntegral ℤ (a i)) (j : ℕ) :
    IsIntegral ℤ ((∏ i ∈ s, (X - C (a i))).coeff j) := by
  classical
  have hmem : ∀ P : K[X], (∀ k, IsIntegral ℤ (P.coeff k)) → ∀ c : K, IsIntegral ℤ c →
      ∀ k, IsIntegral ℤ (((X - C c) * P).coeff k) := fun P hP c hc k ↦ by
    rw [sub_mul, X_mul, coeff_sub, coeff_C_mul]
    exact (by cases k with
      | zero => rw [coeff_mul_X_zero]; exact isIntegral_zero
      | succ k => rw [coeff_mul_X]; exact hP k : IsIntegral ℤ ((P * X).coeff k)).sub (hc.mul (hP k))
  revert j; induction s using Finset.induction with
  | empty =>
    intro j; rw [Finset.prod_empty, coeff_one]
    split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  | insert x s hx ih =>
    intro j; rw [Finset.prod_insert hx]
    exact hmem _ (ih fun y hy ↦ ha y (Finset.mem_insert_of_mem hy)) (a x)
      (ha x (Finset.mem_insert_self x s)) j
private lemma neg_one_pow_mul_odd_eq {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    (-1 : ℤ) ^ ((p - 1) / 2) * (-1 : ℤ) ^ ((q - 1) / 2) = (-1 : ℤ) ^ ((p * q - 1) / 2) := by
  rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩
  have hev : Even (2 * (a * b)) := ⟨a * b, by ring⟩
  rw [show (2 * a + 1 - 1) / 2 = a by omega, show (2 * b + 1 - 1) / 2 = b by omega,
    show ((2 * a + 1) * (2 * b + 1) - 1) / 2 = 2 * (a * b) + (a + b) by ring_nf; omega,
    pow_add, hev.neg_one_pow, one_mul, pow_add]
private lemma cyclotomic_eq_prod_jacobiSym_units {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    (∏ u ∈ Finset.univ.filter (fun u : (ZMod n)ˣ ↦ jacobiSym (u : ZMod n).val n = 1),
        (X - C (ζ ^ (u : ZMod n).val))) *
      (∏ u ∈ Finset.univ.filter (fun u : (ZMod n)ˣ ↦ jacobiSym (u : ZMod n).val n = -1),
        (X - C (ζ ^ (u : ZMod n).val))) = Polynomial.cyclotomic n K := by
  have hn_pos : 0 < n := NeZero.pos n
  have hjac (u : (ZMod n)ˣ) : jacobiSym (u : ZMod n).val n = 1 ∨
      jacobiSym (u : ZMod n).val n = -1 :=
    sq_eq_one_iff.mp (jacobiSym.sq_one (Int.gcd_natCast_natCast _ _ ▸ ZMod.val_coe_unit_coprime u))
  set Spos := Finset.univ.filter fun u : (ZMod n)ˣ ↦ jacobiSym (u : ZMod n).val n = 1
  set Sneg := Finset.univ.filter fun u : (ZMod n)ˣ ↦ jacobiSym (u : ZMod n).val n = -1
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext u; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (hjac u) trivial
  rw [← Finset.prod_union hdisj, hunion, cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
  exact Finset.prod_bij (fun u _ ↦ ζ ^ (u : ZMod n).val)
    (fun u _ ↦ (mem_primitiveRoots hn_pos).mpr (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)))
    (fun _ _ _ _ heq ↦ Units.ext (ZMod.val_injective n
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) heq)))
    (fun z hz ↦ by
      have hzp : IsPrimitiveRoot z n := (mem_primitiveRoots hn_pos).mp hz
      obtain ⟨k, hkn, rfl⟩ := hζ.eq_pow_of_pow_eq_one hzp.pow_eq_one
      refine ⟨ZMod.unitOfCoprime k ((hζ.pow_iff_coprime hn_pos k).mp hzp), Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hkn]) (fun _ _ ↦ rfl)
private lemma lifts_int_of_rat_and_sq_integral {E : Type*} [Field E] [Algebra ℚ E]
    {P : E[X]} {θ : E} {n : ℕ} {D : ℤ} (hθ_ne : θ ≠ 0) (hθ_sq : θ ^ 2 = (D : E))
    (hD_abs : D.natAbs = n) (hsqfree : Squarefree n)
    (hrat : ∀ i, ∃ r : ℚ, algebraMap ℚ E r = (C θ⁻¹ * P).coeff i)
    (hint : ∀ i, IsIntegral ℤ (P.coeff i)) : C θ⁻¹ * P ∈ Polynomial.lifts (Int.castRingHom E) := by
  rw [Polynomial.lifts_iff_coeff_lifts]; intro i; obtain ⟨r, hr⟩ := hrat i
  have hmul_eq : algebraMap ℚ E r * θ = P.coeff i := by
    rw [hr, coeff_C_mul]; linear_combination P.coeff i * inv_mul_cancel₀ hθ_ne
  have hint_sq : IsIntegral ℤ (algebraMap ℚ E (r ^ 2 * (D : ℚ))) := by
    rw [show algebraMap ℚ E (r ^ 2 * (D : ℚ)) = (algebraMap ℚ E r * θ) ^ 2 by
      rw [mul_pow, hθ_sq, _root_.map_mul, _root_.map_pow, _root_.map_intCast], hmul_eq]
    exact (hint i).pow 2
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (A := ℚ) (B := E)).mp hint_sq)
  have hm' : (m : ℚ) = r ^ 2 * (D : ℚ) := by simpa using hm
  have hnum : r * (r.den : ℚ) = (r.num : ℚ) :=
    calc r * (r.den : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by rw [r.num_div_den]
      _ = (r.num : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)
  have hm_int : m * (r.den : ℤ) ^ 2 = r.num ^ 2 * D := Int.cast_injective (α := ℚ) (by
    push_cast
    calc (m : ℚ) * (r.den : ℚ) ^ 2 = (r ^ 2 * (D : ℚ)) * (r.den : ℚ) ^ 2 := by rw [hm']
      _ = (r * (r.den : ℚ)) ^ 2 * (D : ℚ) := by ring
      _ = (r.num : ℚ) ^ 2 * (D : ℚ) := by rw [hnum])
  have hnat : m.natAbs * r.den ^ 2 = r.num.natAbs ^ 2 * n := by
    have h1 := congrArg Int.natAbs hm_int
    rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
      hD_abs] at h1
  have hdvd_n : r.den * r.den ∣ n :=
    sq r.den ▸ (r.reduced.symm.pow 2 2).dvd_of_dvd_mul_left ⟨m.natAbs, by linarith⟩
  exact ⟨r.num, by
    rw [← hr, ← Rat.intCast_num_of_den_eq_one (Nat.isUnit_iff.mp (hsqfree r.den hdvd_n))]; simp⟩
/-- **Composite two-prime Gauss–Dirichlet norm identity**: for distinct odd primes $p, q$, there
exist integer polynomials $f, g \in \mathbb{Z}[X]$ such that
$4 \Phi_{pq}(X) = f(X)^2 - (-1)^{(pq - 1)/2} p q \, g(X)^2$. -/
theorem exists_four_mul_cyclotomic_mul_prime_eq_sq_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : p ≠ 2) (hq2 : q ≠ 2) : ∃ f g : ℤ[X], 4 * Polynomial.cyclotomic (p * q) ℤ =
      f ^ 2 - C ((-1 : ℤ) ^ ((p * q - 1) / 2) * (p : ℤ) * (q : ℤ)) * g ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  let n := p * q; have hn_pos : 0 < n := mul_pos hp.pos hq.pos; have : NeZero n := ⟨hn_pos.ne'⟩
  have hζC : IsPrimitiveRoot (cycRootC n) n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {cycRootC n}
  let ζ₀ : E := ⟨cycRootC n, IntermediateField.mem_adjoin_simple_self ℚ (cycRootC n)⟩
  have hζ₀ : IsPrimitiveRoot ζ₀ n := IsPrimitiveRoot.of_map_of_injective hζC E.val.injective
  have : IsCyclotomicExtension {n} ℚ E := hζC.isCyclotomicExtension_adjoin_singleton
  have : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {n} ℚ E
  have : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  have hirr := Polynomial.cyclotomic.irreducible_rat hn_pos
  have hrat_of_gal (x : E) (hx : ∀ σ : Gal(E/ℚ), σ x = x) : ∃ r : ℚ, algebraMap ℚ E r = x :=
    IntermediateField.mem_bot.mp <| by
      rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ E),
        IntermediateField.mem_fixedField_iff]; exact fun σ _ ↦ hx σ
  have hjac_dichot (u : (ZMod n)ˣ) : jacobiSym (u : ZMod n).val n = 1 ∨
      jacobiSym (u : ZMod n).val n = -1 :=
    sq_eq_one_iff.mp (jacobiSym.sq_one (Int.gcd_natCast_natCast _ _ ▸ ZMod.val_coe_unit_coprime u))
  let Spos : Finset (ZMod n)ˣ := Finset.univ.filter fun u ↦ jacobiSym (u : ZMod n).val n = 1
  let Sneg : Finset (ZMod n)ˣ := Finset.univ.filter fun u ↦ jacobiSym (u : ZMod n).val n = -1
  let Φpos : E[X] := ∏ u ∈ Spos, (X - C (ζ₀ ^ (u : ZMod n).val))
  let Φneg : E[X] := ∏ u ∈ Sneg, (X - C (ζ₀ ^ (u : ZMod n).val))
  have hprod_cyc : Φpos * Φneg = Polynomial.cyclotomic n E :=
    cyclotomic_eq_prod_jacobiSym_units hζ₀
  let ζp : E := ζ₀ ^ q; let ζq : E := ζ₀ ^ p
  have hζp := IsPrimitiveRoot.pow hn_pos hζ₀ (mul_comm p q); have hζq := hζ₀.pow hn_pos rfl
  let θ : E := algQuadGaussSum p ζp * algQuadGaussSum q ζq
  let D : ℤ := (-1 : ℤ) ^ ((p * q - 1) / 2) * (p : ℤ) * (q : ℤ)
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide))
    (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hq.ne_zero)
  have hθ_sq : θ ^ 2 = (D : E) := by
    dsimp only [θ, D]; rw [mul_pow, algQuadGaussSum_sq_eq_pow hp2 hζp,
      algQuadGaussSum_sq_eq_pow hq2 hζq]
    have hsignE : (-1 : E) ^ ((p - 1) / 2) * (-1 : E) ^ ((q - 1) / 2) =
        ((-1 : ℤ) ^ ((p * q - 1) / 2) : E) := by
      exact_mod_cast neg_one_pow_mul_odd_eq (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2)
    push_cast; linear_combination (p : E) * (q : E) * hsignE
  have hθ_ne : θ ≠ 0 := fun h0 ↦
    hD_ne (Int.cast_eq_zero.mp (by rw [h0, zero_pow (by decide)] at hθ_sq; exact hθ_sq.symm))
  have hjac_unit_mul (v u : (ZMod n)ˣ) : jacobiSym ((v * u : (ZMod n)ˣ) : ZMod n).val n =
      jacobiSym (v : ZMod n).val n * jacobiSym (u : ZMod n).val n := by
    rw [Units.val_mul, ZMod.val_mul, Int.natCast_emod, ← jacobiSym.mod_left, Nat.cast_mul,
      jacobiSym.mul_left]
  have hσ_action (σ : Gal(E/ℚ)) :
      (Φpos.map σ.toRingHom = Φpos ∧ Φneg.map σ.toRingHom = Φneg ∧ σ θ = θ) ∨
      (Φpos.map σ.toRingHom = Φneg ∧ Φneg.map σ.toRingHom = Φpos ∧ σ θ = -θ) := by
    let v : (ZMod n)ˣ := IsCyclotomicExtension.autEquivPow E hirr σ
    have hσ_pow (x : E) (hx : x ^ n = 1) : σ x = x ^ (v : ZMod n).val :=
      IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one E hirr σ hx
    have hσθ : σ θ = (jacobiSym (v : ZMod n).val n : E) * θ := by
      have hm1 : σ (algQuadGaussSum p ζp) = algQuadGaussSum p (σ ζp) :=
        map_algQuadGaussSum σ.toRingHom p ζp
      have hm2 : σ (algQuadGaussSum q ζq) = algQuadGaussSum q (σ ζq) :=
        map_algQuadGaussSum σ.toRingHom q ζq
      have hjac_mul : legendreSym p (v : ZMod n).val * legendreSym q (v : ZMod n).val =
          jacobiSym (v : ZMod n).val n := by
        rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym,
          ← jacobiSym.mul_right' _ hp.ne_zero hq.ne_zero]
      dsimp only [θ]
      rw [_root_.map_mul, hm1, hm2,
        hσ_pow ζp (by dsimp only [ζp]; rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]),
        hσ_pow ζq (by dsimp only [ζq]; rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]),
        algQuadGaussSum_pow hp2 hζp, algQuadGaussSum_pow hq2 hζq, ← hjac_mul, Int.cast_mul]; ring
    have hmap_S (S T : Finset (ZMod n)ˣ) (hST : ∀ u ∈ S, v * u ∈ T) (hTS : ∀ w ∈ T, v⁻¹ * w ∈ S) :
        (∏ u ∈ S, (X - C (ζ₀ ^ (u : ZMod n).val))).map σ.toRingHom =
          ∏ w ∈ T, (X - C (ζ₀ ^ (w : ZMod n).val)) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_bij (fun u _ ↦ v * u) hST (fun _ _ _ _ h ↦ mul_left_cancel h)
        (fun w hw ↦ ⟨v⁻¹ * w, hTS w hw, mul_inv_cancel_left v w⟩) fun u _ ↦ ?_
      rw [Polynomial.map_sub, map_X, map_C]; change X - C (σ (ζ₀ ^ (u : ZMod n).val)) = _
      rw [hσ_pow _ (by rw [← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]),
        ← pow_mul, ← pow_val_natCast_eq_pow hζ₀.pow_eq_one]
      congr 2; rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.val_mul,
        mul_comm]
    have hv_inv_mul : jacobiSym (v : ZMod n).val n *
        jacobiSym ((v⁻¹ : (ZMod n)ˣ) : ZMod n).val n = 1 := by
      have h1 := (hjac_unit_mul v v⁻¹).symm
      rwa [mul_inv_cancel, Units.val_one, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by dsimp only [n]; nlinarith [hp.two_le, hq.two_le]),
        Nat.cast_one, jacobiSym.one_left] at h1
    rcases hjac_dichot v with hv1 | hvm1
    · left; have hv_inv : jacobiSym ((v⁻¹ : (ZMod n)ˣ) : ZMod n).val n = 1 := by
        rw [hv1, one_mul] at hv_inv_mul; exact hv_inv_mul
      exact ⟨hmap_S Spos Spos (fun u hu ↦ by simp_all [Spos]) (fun w hw ↦ by simp_all [Spos]),
        hmap_S Sneg Sneg (fun u hu ↦ by simp_all [Sneg]) (fun w hw ↦ by simp_all [Sneg]),
        by rw [hσθ, hv1, Int.cast_one, one_mul]⟩
    · right; have hv_inv : jacobiSym ((v⁻¹ : (ZMod n)ˣ) : ZMod n).val n = -1 := by
        rw [hvm1] at hv_inv_mul; omega
      exact ⟨hmap_S Spos Sneg (fun _ _ ↦ by simp_all [Spos, Sneg])
          (fun _ _ ↦ by simp_all [Spos, Sneg]),
        hmap_S Sneg Spos (fun _ _ ↦ by simp_all [Spos, Sneg]) (fun _ _ ↦ by simp_all [Spos, Sneg]),
        by rw [hσθ, hvm1, Int.cast_neg, Int.cast_one, neg_one_mul]⟩
  have hint_pos : ∀ i, IsIntegral ℤ (Φpos.coeff i) :=
    isIntegral_coeff_prod_X_sub_C Spos _ (fun _ _ ↦ (hζ₀.isIntegral hn_pos).pow _)
  have hint_neg : ∀ i, IsIntegral ℤ (Φneg.coeff i) :=
    isIntegral_coeff_prod_X_sub_C Sneg _ (fun _ _ ↦ (hζ₀.isIntegral hn_pos).pow _)
  have hFK_lifts : Φpos + Φneg ∈ Polynomial.lifts (Int.castRingHom E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    obtain ⟨r, hr⟩ := hrat_of_gal ((Φpos + Φneg).coeff i) fun σ ↦ by
      have hmap : (Φpos + Φneg).map σ.toRingHom = Φpos + Φneg := by
        rw [Polynomial.map_add]
        rcases hσ_action σ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
      simpa using congrArg (fun P ↦ P.coeff i) hmap
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff (A := ℚ)
      (B := E)).mp (hr ▸ (coeff_add Φpos Φneg i ▸ (hint_pos i).add (hint_neg i))))
    exact ⟨z, by rw [← hr, ← hz]; simp⟩
  have hrel : IsRelPrime p q := fun d hdp hdq ↦ Nat.isUnit_iff.mpr <|
    (hp.eq_one_or_self_of_dvd d hdp).resolve_right fun h ↦ by
      subst h; exact hpq ((hq.eq_one_or_self_of_dvd d hdq).resolve_left hp.ne_one)
  have hGK_lifts : C θ⁻¹ * (Φpos - Φneg) ∈ Polynomial.lifts (Int.castRingHom E) :=
    lifts_int_of_rat_and_sq_integral hθ_ne hθ_sq
      (by dsimp only [D, n]; rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
          show (-1 : ℤ).natAbs = 1 by decide, one_pow, one_mul, Int.natAbs_natCast,
          Int.natAbs_natCast])
      (squarefree_mul_iff.mpr ⟨hrel, hp.squarefree, hq.squarefree⟩)
      (fun i ↦ hrat_of_gal _ fun σ ↦ by
        have hmap : (C θ⁻¹ * (Φpos - Φneg)).map σ.toRingHom = C θ⁻¹ * (Φpos - Φneg) := by
          rw [Polynomial.map_mul, map_C, Polynomial.map_sub]
          change C (σ θ⁻¹) * (Φpos.map σ.toRingHom - Φneg.map σ.toRingHom) = _; rw [map_inv₀]
          rcases hσ_action σ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · rw [h1, h2, h3]
          · rw [h1, h2, h3, inv_neg, C_neg]; ring
        simpa using congrArg (fun P ↦ P.coeff i) hmap)
      (fun i ↦ coeff_sub Φpos Φneg i ▸ (hint_pos i).sub (hint_neg i))
  obtain ⟨f, hfE⟩ := hFK_lifts; obtain ⟨g, hgE⟩ := hGK_lifts; rw [coe_mapRingHom] at hfE hgE
  have hgE' : C θ * g.map (Int.castRingHom E) = Φpos - Φneg := by
    rw [hgE, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hθ_ne, C_1, one_mul]
  refine ⟨f, g, Polynomial.map_injective (Int.castRingHom E) Int.cast_injective ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_ofNat, map_cyclotomic, ← hprod_cyc,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_C, eq_intCast, ← hθ_sq,
    Polynomial.map_pow, C_pow, hfE, ← mul_pow, hgE']; ring
/-- At $(p, q) = (2, 3)$, there are no polynomials $f, g \in \mathbb{Z}[X]$ and sign
$\varepsilon \in \{1, -1\}$ satisfying $4 \Phi_{2 \cdot 3}(X) = f(X)^2 - \varepsilon \cdot 6
g(X)^2$, showing that the odd-prime hypotheses $p \ne 2$ and $q \ne 2$ are required for the
quadratic Gauss decomposition of $4 \Phi_{pq}(X)$. -/
theorem not_exists_four_mul_cyclotomic_six_eq_sq_pm_six_mul_sq :
    ¬ ∃ (f g : ℤ[X]) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      4 * Polynomial.cyclotomic (2 * 3) ℤ = f ^ 2 - C (ε * (2 : ℤ) * (3 : ℤ)) * g ^ 2 := by
  rintro ⟨f, g, ε, hε, hfg⟩
  have hcyc := cyclotomic_mul_prime_mul Nat.prime_two Nat.prime_three (by decide)
  rcases hε with rfl | rfl
  · have h3 := congrArg (Polynomial.eval (3 : ℤ)) hcyc
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h3
    have hval3 : (Polynomial.cyclotomic (2 * 3) ℤ).eval 3 = 7 := by omega
    have hev := congrArg (Polynomial.eval (3 : ℤ)) hfg
    simp only [eval_mul, eval_ofNat, eval_sub, eval_pow, eval_C] at hev
    rw [hval3] at hev
    set a := f.eval 3; set b := g.eval 3
    have hmod7 : (a : ZMod 7) ^ 2 - 6 * (b : ZMod 7) ^ 2 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod 7) hev
      have h0 : ((4 * 7 : ℤ) : ZMod 7) = 0 := by decide
      rw [h0] at hcast; push_cast at hcast; simpa using hcast.symm
    have hdec : ∀ x y : ZMod 7, x ^ 2 - 6 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    obtain ⟨ha0, hb0⟩ := hdec (a : ZMod 7) (b : ZMod 7) hmod7
    obtain ⟨a', ha'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha0
    obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb0
    have h49 : 4 * 7 = 49 * (a' ^ 2 - 6 * b' ^ 2) := by
      rw [ha', hb'] at hev; push_cast at hev; linear_combination hev
    omega
  · have h2 := congrArg (Polynomial.eval (2 : ℤ)) hcyc
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
    have hval2 : (Polynomial.cyclotomic (2 * 3) ℤ).eval 2 = 3 := by omega
    have hev := congrArg (Polynomial.eval (2 : ℤ)) hfg
    simp only [eval_mul, eval_ofNat, eval_sub, eval_pow, eval_C] at hev
    rw [hval2] at hev
    set a := f.eval 2; set b := g.eval 2
    have hab : a ^ 2 + 6 * b ^ 2 = 12 := by linarith
    have hb_bd : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have ha_bd : -3 ≤ a ∧ a ≤ 3 := ⟨by nlinarith, by nlinarith⟩
    rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with hb | hb | hb <;>
      rcases (by omega : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with
        ha | ha | ha | ha | ha | ha | ha <;> (rw [hb, ha] at hab; norm_num at hab)
end CompositeTwoPrimeCyclotomic
end ZMod
namespace Pell
section SquareFactorAndIrelandRosenStructure
/-- **Incorporating a square factor into $y$**: $x^2 - m^2 d y^2 = 1 \iff x^2 - d (m y)^2 = 1$. -/
theorem sq_sub_mul_sq_eq_one_iff {d m x y : ℤ} :
    x ^ 2 - m ^ 2 * d * y ^ 2 = 1 ↔ x ^ 2 - d * (m * y) ^ 2 = 1 := by
  rw [show m ^ 2 * d * y ^ 2 = d * (m * y) ^ 2 by ring]
/-- **Ireland–Rosen group structure and infinitude for squarefree $d > 1$**: for every squarefree
integer $d > 1$, Pell's equation $x^2 - d y^2 = 1$ has infinitely many integer solutions, and there
exists a nontrivial solution $s_1$ ($s_1.y \ne 0$) such that every solution has the form
$\pm s_1^n$ ($n \in \mathbb{Z}$). -/
theorem infinite_and_zpow_structure_of_squarefree {d : ℤ} (hd1 : 1 < d) (hsq : Squarefree d) :
    Infinite (Pell.Solution₁ d) ∧ ∃ s₁ : Pell.Solution₁ d, s₁.y ≠ 0 ∧
      ∀ s : Pell.Solution₁ d, ∃ n : ℤ, s = s₁ ^ n ∨ s = -(s₁ ^ n) := by
  have hnot_sq : ¬ IsSquare d := by
    rintro ⟨r, rfl⟩; rcases Int.isUnit_iff.mp (hsq r dvd_rfl) with rfl | rfl <;> omega
  obtain ⟨s₁, hs₁⟩ := Pell.IsFundamental.exists_of_not_isSquare (by omega) hnot_sq
  exact ⟨Infinite.of_injective (fun n : ℤ ↦ s₁ ^ n)
      (fun _ _ h ↦ hs₁.y_strictMono.injective (congrArg Pell.Solution₁.y h)),
    s₁, hs₁.2.1.ne', hs₁.eq_zpow_or_neg_zpow⟩
/-- The fundamental solution $(3, 2)$ to Pell's equation $x^2 - 2 y^2 = 1$ at $d = 2$. -/
def fundamentalSolTwo : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)
theorem fundamentalSolTwo_def : fundamentalSolTwo = Pell.Solution₁.mk 3 2 (by norm_num) := by rfl
@[simp, grind =] theorem x_fundamentalSolTwo : fundamentalSolTwo.x = 3 := by rfl
@[simp, grind =] theorem y_fundamentalSolTwo : fundamentalSolTwo.y = 2 := by rfl
/-- `(3, 2)` is the fundamental solution of $x^2 - 2 y^2 = 1$. -/
theorem isFundamental_fundamentalSolTwo : Pell.IsFundamental fundamentalSolTwo := by
  refine ⟨by decide, by decide, fun {b} hb ↦ ?_⟩; rw [x_fundamentalSolTwo]
  have hy1 : 1 ≤ b.y ^ 2 := sq_pos_of_ne_zero (Pell.Solution₁.y_ne_zero_of_one_lt_x hb)
  have hprop := b.prop; by_contra! hlt; have hbx : b.x = 2 := by omega
  rw [hbx] at hprop; omega
/-- Infinitude and cyclic group structure of Pell solutions at $d = 2$: $x^2 - 2 y^2 = 1$ has
infinitely many solutions, each of the form $\pm (3 + 2\sqrt{2})^n$ ($n \in \mathbb{Z}$). -/
theorem infinite_and_zpow_structure_two : Infinite (Pell.Solution₁ 2) ∧
    ∀ s : Pell.Solution₁ 2, ∃ n : ℤ, s = fundamentalSolTwo ^ n ∨ s = -(fundamentalSolTwo ^ n) :=
  ⟨(infinite_and_zpow_structure_of_squarefree (by decide : (1 : ℤ) < 2)
      Int.prime_two.squarefree).1, isFundamental_fundamentalSolTwo.eq_zpow_or_neg_zpow⟩
end SquareFactorAndIrelandRosenStructure
end Pell
end Papers.arxiv_1110_4445
