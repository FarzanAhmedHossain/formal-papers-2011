module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Liu, Quan-Hui Yang, "An identity on
   the $2m$-th power mean value of the generalized Gauss sums", arXiv:1107.2470 (v1),
   https://arxiv.org/abs/1107.2470. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import PaperLib.NumberTheory.LegendreSymbol.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.Units

/-!
# Classical and Generalized Quadratic Gauss Sums, CRT Factorization, and Prime-Power Unit Sums

This module formalizes the classical quadratic Gauss sum $G(n; q)$, the generalized quadratic
Gauss sum $G(n, \chi; q)$, and the prime-power unit exponential sums of Liu and Yang
(*An identity on the $2m$-th power mean value of the generalized Gauss sums*, `arXiv:1107.2470v1`),
together with the evaluation of $G(1; p)^2$ at odd primes, Chinese Remainder Theorem factorization
of $G(u, \chi; mn)$, and the three-case evaluation of the prime-power unit exponential sum.

## Main declarations

- `Papers.arxiv_1107_2470.classicalGaussSum`: classical quadratic Gauss sum $G(n; q)$, with
  defining formula and bridges to `ZMod.quadGaussSum` and `ZMod.stdAddChar`.
- `Papers.arxiv_1107_2470.genGaussSum`: generalized quadratic Gauss sum $G(n, \chi; q)$, with
  defining formula and `ZMod` / unit-group sum representations.
- `Papers.arxiv_1107_2470.classicalGaussSum_one_sq`: $G(1; p)^2 = \left(\frac{-1}{p}\right) p$
  for every odd prime $p$.
- `Papers.arxiv_1107_2470.genGaussSum_chineseRemainderProd`,
  `Papers.arxiv_1107_2470.genGaussSum_changeLevel_mul`: Chinese Remainder factorization
  $G(u, \chi_1 \chi_2; mn) = \chi_1(n)\,\chi_2(m)\,G(un, \chi_1; m)\,G(um, \chi_2; n)$.
- `Papers.arxiv_1107_2470.unitQuadExpSum`, `Papers.arxiv_1107_2470.primePowUnitExpSum`,
  `Papers.arxiv_1107_2470.existsUnique_decomp_of_exact_pow_dvd`,
  `Papers.arxiv_1107_2470.primePowUnitExpSum_eq`,
  `Papers.arxiv_1107_2470.primePowUnitExpSum_eq_ite`: prime-power unit exponential sum
  $\sum_{b=1}^{p^\alpha}{}' e(n b^2 (a^2 - 1) / p^\alpha)$, unique decomposition
  $a = r p^{\alpha - 1} + \varepsilon$ when $p^{\alpha - 1} \parallel a^2 - 1$, and exact
  three-case evaluation.

## Source correspondence (`main.tex`, `arXiv:1107.2470v1`)

- Section 1, classical quadratic Gauss sum $G(n; q)$:
  `classicalGaussSum`, `classicalGaussSum_def`, `classicalGaussSum_zero_right`,
  `classicalGaussSum_one_right`, `classicalGaussSum_zero_left`,
  `classicalGaussSum_eq_quadGaussSum`, `classicalGaussSum_eq_sum_zmod`.
- Section 1, generalized quadratic Gauss sum $G(n, \chi; q)$:
  `genGaussSum`, `genGaussSum_def`, `genGaussSum_zero_right`, `genGaussSum_one_right`,
  `genGaussSum_eq_sum_zmod`, `genGaussSum_eq_sum_units`.
- Section 2, Lemma 5:
  `unitQuadExpSum`, `unitQuadExpSum_def`, `primePowUnitExpSum`, `primePowUnitExpSum_def`,
  `unitQuadExpSum_eq_sum_units`, `sum_units_stdAddChar_sq_mul_sub_one`,
  `existsUnique_decomp_of_exact_pow_dvd`, `primePowUnitExpSum_eq_zero_of_not_dvd`,
  `primePowUnitExpSum_eq_of_exact_pow_dvd`, `primePowUnitExpSum_eq_totient_of_dvd`,
  `primePowUnitExpSum_eq`, `primePowUnitExpSum_eq_ite`.
- Section 2, Lemma 7: `classicalGaussSum_one_sq`.
- Section 2, Lemma 8: `genGaussSum_chineseRemainderProd` (generalizes Lemma 8 to all
  $m, n \ge 1$ and $u \in \mathbb{Z}$), `genGaussSum_changeLevel_mul`.
-/

public section

namespace Papers.arxiv_1107_2470

open Complex Finset
open scoped Real

/-! ### Classical and generalized quadratic Gauss sums -/

section Definitions

/-- The classical quadratic Gauss sum $G(n; q) = \sum_{a=1}^{q} e(n a^2 / q)$. -/
@[expose] noncomputable def classicalGaussSum (n : ℤ) (q : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 q,
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / q)

/-- Defining finite sum formula for `classicalGaussSum`. -/
theorem classicalGaussSum_def (n : ℤ) (q : ℕ) :
    classicalGaussSum n q =
      ∑ a ∈ Finset.Icc 1 q,
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / q) :=
  rfl

/-- At modulus $q = 0$, `classicalGaussSum n 0 = 0`. -/
@[simp, grind =]
theorem classicalGaussSum_zero_right (n : ℤ) : classicalGaussSum n 0 = 0 := by
  simp [classicalGaussSum_def]

/-- At modulus $q = 1$, `classicalGaussSum n 1 = 1`. -/
@[simp, grind =]
theorem classicalGaussSum_one_right (n : ℤ) : classicalGaussSum n 1 = 1 := by
  simp [classicalGaussSum_def, show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]

/-- At numerator $n = 0$, `classicalGaussSum 0 q = q`. -/
@[simp, grind =]
theorem classicalGaussSum_zero_left (q : ℕ) : classicalGaussSum 0 q = q := by
  simp [classicalGaussSum_def]

/-- `classicalGaussSum n q` equals `ZMod.quadGaussSum n q`. -/
theorem classicalGaussSum_eq_quadGaussSum (n : ℤ) (q : ℕ) :
    classicalGaussSum n q = ZMod.quadGaussSum n q := by
  rcases q with _ | k
  · simp
  · have hrange : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hicc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [classicalGaussSum_def, ZMod.quadGaussSum_def, hicc, hrange,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hq0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hzero : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((0 : ℕ) : ℂ) ^ 2 /
        ((k + 1 : ℕ) : ℂ)) = 1 := by simp
    have htop : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 /
        ((k + 1 : ℕ) : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * (n : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 /
          ((k + 1 : ℕ) : ℂ) =
        ((n * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hzero, htop]

/-- For nonzero $q$, `classicalGaussSum n q` equals the sum over `ZMod q` of
`ZMod.stdAddChar ((n : ZMod q) * x ^ 2)`. -/
theorem classicalGaussSum_eq_sum_zmod (n : ℤ) (q : ℕ) [NeZero q] :
    classicalGaussSum n q = ∑ x : ZMod q, ZMod.stdAddChar ((n : ZMod q) * x ^ 2) := by
  rw [classicalGaussSum_eq_quadGaussSum, ZMod.quadGaussSum_eq_sum_stdAddChar]

/-- The generalized quadratic Gauss sum
$G(n, \chi; q) = \sum_{a=1}^{q} \chi(a)\,e(n a^2 / q)$. -/
@[expose] noncomputable def genGaussSum (n : ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ Finset.Icc 1 q,
    χ a * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / q)

/-- Defining finite sum formula for `genGaussSum`. -/
theorem genGaussSum_def (n : ℤ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    genGaussSum n χ =
      ∑ a ∈ Finset.Icc 1 q,
        χ a * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / q) :=
  rfl

/-- At modulus $q = 0$, `genGaussSum n χ = 0`. -/
@[simp, grind =]
theorem genGaussSum_zero_right (n : ℤ) (χ : DirichletCharacter ℂ 0) : genGaussSum n χ = 0 := by
  simp [genGaussSum_def]

/-- At modulus $q = 1$, `genGaussSum n χ = 1`. -/
@[simp, grind =]
theorem genGaussSum_one_right (n : ℤ) (χ : DirichletCharacter ℂ 1) : genGaussSum n χ = 1 := by
  have hχ : χ = 1 := DirichletCharacter.level_one χ
  subst hχ
  rw [genGaussSum_def, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.cast_one, MulChar.one_apply isUnit_one, one_mul, one_pow, mul_one, div_one]
  rw [show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- For nonzero $q$, `genGaussSum n χ` equals the sum over `ZMod q` of
`χ x * ZMod.stdAddChar ((n : ZMod q) * x ^ 2)`. -/
theorem genGaussSum_eq_sum_zmod (n : ℤ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    genGaussSum n χ = ∑ x : ZMod q, χ x * ZMod.stdAddChar ((n : ZMod q) * x ^ 2) := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne q) with ⟨k, rfl⟩
  have hrange :
      ∑ a ∈ Finset.Icc 1 (k + 1),
          χ a * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / (k + 1 : ℕ)) =
        ∑ a ∈ Finset.range (k + 1),
          χ a * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (a : ℂ) ^ 2 / (k + 1 : ℕ)) := by
    have hrg : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hicc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hicc, hrg, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hqC : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hcast : (((k + 1 : ℕ) : ZMod (k + 1))) = ((0 : ℕ) : ZMod (k + 1)) := by
      simp only [ZMod.natCast_self, Nat.cast_zero]
    have hexp0 : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((0 : ℕ) : ℂ) ^ 2 /
        ((k + 1 : ℕ) : ℂ)) = 1 := by simp
    have hexptop : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 /
        ((k + 1 : ℕ) : ℂ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * (n : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 /
          ((k + 1 : ℕ) : ℂ) =
        ((n * ((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hcast, hexp0, hexptop]
  rw [genGaussSum_def, hrange, ← ZMod.sum_val_eq_sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ZMod.natCast_zmod_val, show (n : ZMod (k + 1)) * x ^ 2 =
    ((n * (x.val : ℤ) ^ 2 : ℤ) : ZMod (k + 1)) by simp, ZMod.stdAddChar_coe]
  congr 2; push_cast; ring

/-- For nonzero $q$, `genGaussSum n χ` equals the sum over the unit group `(ZMod q)ˣ`. -/
theorem genGaussSum_eq_sum_units (n : ℤ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    genGaussSum n χ =
      ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q) ^ 2) := by
  classical
  rw [genGaussSum_eq_sum_zmod,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod q ↦ IsUnit x)]
  have hnon :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod q ↦ ¬ IsUnit x),
          χ x * ZMod.stdAddChar ((n : ZMod q) * x ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [χ.map_nonunit (Finset.mem_filter.mp hx).2, zero_mul]
  rw [hnon, add_zero]
  symm
  refine Finset.sum_bij (fun (u : (ZMod q)ˣ) _ ↦ (u : ZMod q))
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun u₁ _ u₂ _ h ↦ Units.ext h)
    (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end Definitions

/-! ### Square of the classical Gauss sum and CRT factorization -/

section GaussSumIdentities

/-- For every odd prime $p$, $G(1; p)^2 = \left(\frac{-1}{p}\right) p$. -/
theorem classicalGaussSum_one_sq {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    classicalGaussSum 1 p ^ 2 = (legendreSym p (-1) : ℂ) * (p : ℂ) := by
  have hp2 : p ≠ 2 := by obtain ⟨r, hr⟩ := hp_odd; omega
  rw [classicalGaussSum_eq_quadGaussSum, ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd, mul_pow,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast,
    legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hp_odd)]
  obtain ⟨r, rfl⟩ := hp_odd
  have hr1 : (2 * r + 1 - 1) / 2 = r := by omega
  have hr2 : (2 * r + 1) / 2 = r := by omega
  rw [hr1, hr2]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · rw [h, pow_zero, one_pow]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    rw [hk, pow_mul, neg_one_sq, one_pow, Int.cast_one]
  · rw [h, pow_one, Complex.I_sq]
    have hodd_r : Odd r := Nat.odd_iff.mpr h
    rw [hodd_r.neg_one_pow, Int.cast_neg, Int.cast_one]

/-- Chinese Remainder Theorem factorization of the generalized quadratic Gauss sum:
for coprime nonzero moduli $m, n$, Dirichlet characters $\chi_1 \bmod m$ and $\chi_2 \bmod n$,
and any $u \in \mathbb{Z}$,
$G(u, \chi_1 \boxtimes \chi_2; mn) = \chi_1(n)\,\chi_2(m)\,G(un, \chi_1; m)\,G(um, \chi_2; n)$. -/
theorem genGaussSum_chineseRemainderProd {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (u : ℤ) :
    genGaussSum u (DirichletCharacter.chineseRemainderProd hcop χ₁ χ₂) =
      χ₁ n * χ₂ m * genGaussSum (u * n) χ₁ * genGaussSum (u * m) χ₂ := by
  have : NeZero (m * n) := inferInstance
  rw [genGaussSum_eq_sum_zmod, genGaussSum_eq_sum_zmod, genGaussSum_eq_sum_zmod,
    ← (Equiv.ofBijective (ZMod.crtCrossMap m n) (ZMod.bijective_crtCrossMap hcop)).sum_comp,
    Fintype.sum_prod_type]
  have hcrt1 (x : ZMod (m * n)) :
      (ZMod.chineseRemainder hcop x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x :=
    congrArg (· x) (RingHom.ext_zmod
      ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (ZMod.castHom (dvd_mul_right m n) (ZMod m)))
  have hcrt2 (x : ZMod (m * n)) :
      (ZMod.chineseRemainder hcop x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x :=
    congrArg (· x) (RingHom.ext_zmod
      ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hcop).toRingHom)
      (ZMod.castHom (dvd_mul_left n m) (ZMod n)))
  have hterm (p : ZMod m × ZMod n) :
      DirichletCharacter.chineseRemainderProd hcop χ₁ χ₂ (ZMod.crtCrossMap m n p) *
          ZMod.stdAddChar ((u : ZMod (m * n)) * ZMod.crtCrossMap m n p ^ 2) =
        (χ₁ n * χ₂ m) *
          (χ₁ p.1 * ZMod.stdAddChar (((u * n : ℤ) : ZMod m) * p.1 ^ 2)) *
          (χ₂ p.2 * ZMod.stdAddChar (((u * m : ℤ) : ZMod n) * p.2 ^ 2)) := by
    have hpre : ZMod.crtCrossMap m n p =
        (ZMod.chineseRemainder hcop).symm ((n : ZMod m) * p.1, (m : ZMod n) * p.2) := by
      apply (ZMod.chineseRemainder hcop).injective
      rw [RingEquiv.apply_symm_apply]
      exact Prod.ext
        ((hcrt1 _).trans (ZMod.castHom_fst_crtCrossMap m n p))
        ((hcrt2 _).trans (ZMod.castHom_snd_crtCrossMap m n p))
    have hχ : DirichletCharacter.chineseRemainderProd hcop χ₁ χ₂ (ZMod.crtCrossMap m n p) =
        χ₁ n * χ₁ p.1 * (χ₂ m * χ₂ p.2) := by
      conv_lhs => rw [hpre]
      rw [DirichletCharacter.chineseRemainderProd_chineseRemainder_symm, map_mul, map_mul]
    obtain ⟨q, hq⟩ := (ZMod.bijective_crtCrossMap hcop).2
      ((u : ZMod (m * n)) * ZMod.crtCrossMap m n p ^ 2)
    have hq_eq : q = (((u * n : ℤ) : ZMod m) * p.1 ^ 2, ((u * m : ℤ) : ZMod n) * p.2 ^ 2) :=
      Prod.ext
        (((ZMod.isUnit_iff_coprime n m).mpr hcop.symm).mul_left_cancel <| by
          have h1 := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) hq
          rw [ZMod.castHom_fst_crtCrossMap, map_mul, map_pow, map_intCast,
            ZMod.castHom_fst_crtCrossMap] at h1
          exact h1.trans (by push_cast; ring))
        (((ZMod.isUnit_iff_coprime m n).mpr hcop).mul_left_cancel <| by
          have h2 := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) hq
          rw [ZMod.castHom_snd_crtCrossMap, map_mul, map_pow, map_intCast,
            ZMod.castHom_snd_crtCrossMap] at h2
          exact h2.trans (by push_cast; ring))
    have hchar : ZMod.stdAddChar ((u : ZMod (m * n)) * ZMod.crtCrossMap m n p ^ 2) =
        ZMod.stdAddChar (((u * n : ℤ) : ZMod m) * p.1 ^ 2) *
          ZMod.stdAddChar (((u * m : ℤ) : ZMod n) * p.2 ^ 2) := by
      rw [← hq, hq_eq, ZMod.stdAddChar_crtCrossMap]
    rw [hχ, hchar]
    ring
  simp_rw [Equiv.ofBijective_apply, hterm]
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- Chinese Remainder factorization for the product of level-raised Dirichlet characters
`changeLevel (Nat.dvd_mul_right m n) χ₁ * changeLevel (Nat.dvd_mul_left n m) χ₂`. -/
theorem genGaussSum_changeLevel_mul {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (u : ℤ) :
    genGaussSum u
        (DirichletCharacter.changeLevel (Nat.dvd_mul_right m n) χ₁ *
          DirichletCharacter.changeLevel (Nat.dvd_mul_left n m) χ₂) =
      χ₁ n * χ₂ m * genGaussSum (u * n) χ₁ * genGaussSum (u * m) χ₂ := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [← DirichletCharacter.chineseRemainderProd_def hcop χ₁ χ₂]
  exact genGaussSum_chineseRemainderProd hcop χ₁ χ₂ u

end GaussSumIdentities

/-! ### Prime-power unit exponential sums -/

section PrimePowUnitExpSum

/-- The coprime exponential sum
$\sum_{b=1, (b, p)=1}^{p^\alpha} e(n b^2 c / p^\alpha)$. -/
@[expose] noncomputable def unitQuadExpSum (p α : ℕ) (n c : ℤ) : ℂ :=
  ∑ b ∈ (Finset.Icc 1 (p ^ α)).filter (fun b ↦ Nat.Coprime b p),
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) ^ 2 * (c : ℂ) / (p ^ α : ℕ))

/-- Defining finite sum formula for `unitQuadExpSum`. -/
theorem unitQuadExpSum_def (p α : ℕ) (n c : ℤ) :
    unitQuadExpSum p α n c =
      ∑ b ∈ (Finset.Icc 1 (p ^ α)).filter (fun b ↦ Nat.Coprime b p),
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) ^ 2 * (c : ℂ) / (p ^ α : ℕ)) :=
  rfl

/-- The prime-power unit exponential sum
$\sum_{b=1, (b, p)=1}^{p^\alpha} e(n b^2 (a^2 - 1) / p^\alpha)$. -/
@[expose] noncomputable def primePowUnitExpSum (p α : ℕ) (n a : ℤ) : ℂ :=
  unitQuadExpSum p α n (a ^ 2 - 1)

/-- Defining formula for `primePowUnitExpSum`. -/
theorem primePowUnitExpSum_def (p α : ℕ) (n a : ℤ) :
    primePowUnitExpSum p α n a = unitQuadExpSum p α n (a ^ 2 - 1) :=
  rfl

/-- For $p \ge 2$ and $\alpha \ge 1$, `unitQuadExpSum p α n c` equals the sum over `(ZMod (p ^ α))ˣ`
of `ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2)`. -/
theorem unitQuadExpSum_eq_sum_units {p α : ℕ} [NeZero (p ^ α)] (hp : 2 ≤ p) (hα : 1 ≤ α)
    (n c : ℤ) :
    unitQuadExpSum p α n c =
      ∑ u : (ZMod (p ^ α))ˣ,
        ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2) := by
  have hq2 : 2 ≤ p ^ α := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ α := Nat.pow_le_pow_right (by omega) hα
  have : Nontrivial (ZMod (p ^ α)) := ZMod.nontrivial_iff.mpr (by omega)
  rw [unitQuadExpSum_def]
  symm
  refine Finset.sum_bij (fun (u : (ZMod (p ^ α))ˣ) _ ↦ (u : ZMod (p ^ α)).val)
    (fun u _ ↦ ?_) (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective (p ^ α) h))
    (fun b hb ↦ ?_) (fun u _ ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (ZMod.val_lt _).le⟩, ?_⟩
    · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      have hz : (u : ZMod (p ^ α)) = 0 := (ZMod.val_eq_zero _).mp h0
      exact not_isUnit_zero (hz ▸ u.isUnit)
    · exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self p (by omega))
  · obtain ⟨hb_icc, hb_cop⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb1, hb_le⟩ := Finset.mem_Icc.mp hb_icc
    have hb_lt : b < p ^ α := lt_of_le_of_ne hb_le fun heq ↦ by
      have hp_dvd : p ∣ p ^ α := dvd_pow_self p (by omega)
      have h1 : p ∣ Nat.gcd b p := Nat.dvd_gcd (heq ▸ hp_dvd) dvd_rfl
      rw [hb_cop] at h1
      have : p ≤ 1 := Nat.le_of_dvd zero_lt_one h1
      omega
    refine ⟨ZMod.unitOfCoprime b (hb_cop.pow_right α), Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hb_lt]
  · rw [show ((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 =
        ((n * c * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod (p ^ α)) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
    congr 1; push_cast; ring

/-- Bridge from a unit-group exponential sum over `(ZMod (p ^ α))ˣ` to `primePowUnitExpSum`. -/
theorem sum_units_stdAddChar_sq_mul_sub_one {p α : ℕ} [NeZero (p ^ α)] (hp : 2 ≤ p)
    (hα : 1 ≤ α) (n a : ℤ) :
    (∑ u : (ZMod (p ^ α))ˣ,
      ZMod.stdAddChar
        ((n : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 * ((a : ZMod (p ^ α)) ^ 2 - 1))) =
      primePowUnitExpSum p α n a := by
  rw [primePowUnitExpSum_def, unitQuadExpSum_eq_sum_units hp hα]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1; push_cast; ring

/-- When $p \ge 3$ is prime, $\alpha \ge 2$, $1 \le a \le p^\alpha - 1$, and
$p^{\alpha - 1} \parallel a^2 - 1$, there exists a unique pair $(r, \varepsilon)$ with
$1 \le r \le p - 1$, $\varepsilon \in \{1, -1\}$, and $a = r p^{\alpha - 1} + \varepsilon$. -/
theorem existsUnique_decomp_of_exact_pow_dvd {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) {a : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ (p ^ α : ℤ) - 1)
    (hdvd : (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1) (hndvd : ¬ (p ^ α : ℤ) ∣ a ^ 2 - 1) :
    ∃! pair : ℕ × ℤ,
      (1 ≤ pair.1 ∧ pair.1 ≤ p - 1) ∧ (pair.2 = 1 ∨ pair.2 = -1) ∧
        a = (pair.1 : ℤ) * (p ^ (α - 1) : ℤ) + pair.2 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpow_pos : (0 : ℤ) < (p ^ (α - 1) : ℤ) := by positivity
  have hpow_ge : (3 : ℤ) ≤ (p ^ (α - 1) : ℤ) := by
    have : 3 ≤ p ^ (α - 1) :=
      le_trans hp3 (Nat.le_self_pow (by omega : α - 1 ≠ 0) p)
    exact_mod_cast this
  have hnot_both : ¬ (p : ℤ) ∣ a - 1 ∨ ¬ (p : ℤ) ∣ a + 1 := by
    by_contra! hboth
    have h2 : (p : ℤ) ∣ 2 := by
      simpa [show (a + 1) - (a - 1) = 2 by ring] using dvd_sub hboth.2 hboth.1
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd zero_lt_two h2
    omega
  have hpow_eq : (p ^ α : ℤ) = (p : ℤ) * (p ^ (α - 1) : ℤ) := by
    have hpow_nat : p ^ α = p * p ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    exact_mod_cast hpow_nat
  have hprod : (p ^ (α - 1) : ℤ) ∣ (a - 1) * (a + 1) := by
    simpa [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring] using hdvd
  have hcases : (p ^ (α - 1) : ℤ) ∣ a - 1 ∨ (p ^ (α - 1) : ℤ) ∣ a + 1 := by
    rcases hnot_both with h | h
    · right
      have hcop : IsCoprime ((p : ℤ) ^ (α - 1)) (a - 1) :=
        (hpZ.coprime_iff_not_dvd.mpr h).pow_left
      exact_mod_cast hcop.dvd_of_dvd_mul_left (by simpa using hprod)
    · left
      have hcop : IsCoprime ((p : ℤ) ^ (α - 1)) (a + 1) :=
        (hpZ.coprime_iff_not_dvd.mpr h).pow_left
      exact_mod_cast hcop.dvd_of_dvd_mul_right (by simpa using hprod)
  have hexists : ∃ pair : ℕ × ℤ,
      (1 ≤ pair.1 ∧ pair.1 ≤ p - 1) ∧ (pair.2 = 1 ∨ pair.2 = -1) ∧
        a = (pair.1 : ℤ) * (p ^ (α - 1) : ℤ) + pair.2 := by
    rcases hcases with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hr0 : 0 ≤ r := by nlinarith
      have hr_ne : r ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hr
        have ha_eq : a = 1 := by linarith
        exact hndvd (by rw [ha_eq]; norm_num)
      have hr_lt : r < (p : ℤ) := by
        by_contra! hge
        have : (p ^ α : ℤ) ≤ r * (p ^ (α - 1) : ℤ) := by
          rw [hpow_eq]; nlinarith
        linarith
      refine ⟨(r.toNat, 1), ⟨?_, ?_⟩, Or.inl rfl, ?_⟩
      · omega
      · omega
      · rw [Int.toNat_of_nonneg hr0]; linarith
    · have hr0 : 0 ≤ r := by nlinarith
      have hr_pos : 1 ≤ r := by nlinarith
      have hr_le : r ≤ (p : ℤ) := by
        by_contra! hgt
        have : (p ^ α : ℤ) + (p ^ (α - 1) : ℤ) ≤ r * (p ^ (α - 1) : ℤ) := by
          rw [hpow_eq]; nlinarith
        linarith
      have hr_ne : r ≠ (p : ℤ) := fun heq ↦ by
        have ha1' : a + 1 = (p ^ α : ℤ) := by
          rw [hr, heq, mul_comm, hpow_eq]
        exact hndvd ⟨a - 1, by rw [show a ^ 2 - 1 = (a + 1) * (a - 1) by ring, ha1']⟩
      refine ⟨(r.toNat, -1), ⟨?_, ?_⟩, Or.inr rfl, ?_⟩
      · omega
      · omega
      · rw [Int.toNat_of_nonneg hr0]; linarith
  obtain ⟨pair, hpair⟩ := hexists
  refine ⟨pair, hpair, fun pair' hpair' ↦ ?_⟩
  rcases pair with ⟨r₁, ε₁⟩
  rcases pair' with ⟨r₂, ε₂⟩
  rcases hpair with ⟨⟨hr₁1, hr₁2⟩, hε₁, ha_eq₁⟩
  rcases hpair' with ⟨⟨hr₂1, hr₂2⟩, hε₂, ha_eq₂⟩
  have hdiff : ((r₁ : ℤ) - (r₂ : ℤ)) * (p ^ (α - 1) : ℤ) = ε₂ - ε₁ := by linarith
  have hε_eq : ε₂ = ε₁ := by
    rcases lt_trichotomy (r₁ : ℤ) (r₂ : ℤ) with hlt | heq | hgt
    · have hle : ((r₁ : ℤ) - (r₂ : ℤ)) * (p ^ (α - 1) : ℤ) ≤ -(p ^ (α - 1) : ℤ) := by
        nlinarith
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> linarith
    · rw [heq, sub_self, zero_mul] at hdiff
      linarith
    · have hge : (p ^ (α - 1) : ℤ) ≤ ((r₁ : ℤ) - (r₂ : ℤ)) * (p ^ (α - 1) : ℤ) := by
        nlinarith
      rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> linarith
  have hr_eq : r₁ = r₂ := by
    have : ((r₁ : ℤ) - (r₂ : ℤ)) * (p ^ (α - 1) : ℤ) = 0 := by linarith
    have : (r₁ : ℤ) - (r₂ : ℤ) = 0 := (mul_eq_zero.mp this).resolve_right hpow_pos.ne'
    omega
  exact Prod.ext hr_eq.symm hε_eq

/-- When $p \ge 3$ is prime, $\alpha \ge 2$, $(n, p) = 1$, and $p^{\alpha - 1} \nmid a^2 - 1$,
the prime-power unit exponential sum vanishes. -/
theorem primePowUnitExpSum_eq_zero_of_not_dvd {p α : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) {n a : ℤ} (hn : Int.gcd n p = 1)
    (hndvd : ¬ (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1) :
    primePowUnitExpSum p α n a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ α) := inferInstance
  set c : ℤ := a ^ 2 - 1
  have hc0 : c ≠ 0 := fun h0 ↦ hndvd ⟨0, by simp [c, h0]⟩
  set k : ℕ := c.natAbs.factorization p
  have hpk_nat : p ^ k ∣ c.natAbs := Nat.ordProj_dvd c.natAbs p
  have hpk_dvd : (p ^ k : ℤ) ∣ c := by
    exact_mod_cast Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpk_nat)
  set c₀ : ℤ := c / (p ^ k : ℤ)
  have hc_eq : c = (p ^ k : ℤ) * c₀ := (Int.mul_ediv_cancel' hpk_dvd).symm
  have hpc₀ : ¬ (p : ℤ) ∣ c₀ := fun ⟨m, hm⟩ ↦ by
    have hpk1_c : ((p ^ (k + 1) : ℕ) : ℤ) ∣ c :=
      ⟨m, by rw [hc_eq, hm]; push_cast; rw [pow_succ]; ring⟩
    have hpk1 : p ^ (k + 1) ∣ c.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpk1_c)
    have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc0)).mp hpk1
    omega
  have hk_lt : k < α - 1 := by
    by_contra! hge
    exact hndvd (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hge)) hpk_dvd)
  set β : ℕ := α - k
  have hβ2 : 2 ≤ β := by omega
  have hkβ : k + β = α := by omega
  rw [primePowUnitExpSum_def, unitQuadExpSum_eq_sum_units (by omega) (by omega)]
  set S : ℂ :=
    ∑ u : (ZMod (p ^ α))ˣ,
      ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2)
  have ht_cop (y : ZMod p) : Nat.Coprime (1 + y.val * p ^ (β - 1)) (p ^ α) := by
    have hp_dvd : p ∣ y.val * p ^ (β - 1) :=
      dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦
      hp.not_dvd_one ((Nat.dvd_add_left hp_dvd).mp h)).symm.pow_right α
  let t (y : ZMod p) : (ZMod (p ^ α))ˣ := ZMod.unitOfCoprime (1 + y.val * p ^ (β - 1)) (ht_cop y)
  have hshift (y : ZMod p) :
      S = ∑ u : (ZMod (p ^ α))ˣ,
        ZMod.stdAddChar
          (((n * c : ℤ) : ZMod (p ^ α)) * ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2) :=
    (Equiv.sum_comp (Equiv.mulRight (t y)) _).symm
  have hstd_shift (z : ℤ) :
      ZMod.stdAddChar (((z * (p ^ (α - 1) : ℤ) : ℤ) : ZMod (p ^ α))) =
        ZMod.stdAddChar (z : ZMod p) := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpowC : ((p ^ (α - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hpow_eq : (p ^ α : ℕ) = p * p ^ (α - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1; rw [hpow_eq]; push_cast; field_simp
  have hterm (u : (ZMod (p ^ α))ˣ) (y : ZMod p) :
      ZMod.stdAddChar
          (((n * c : ℤ) : ZMod (p ^ α)) * ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2) =
        ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2) *
          ZMod.stdAddChar
            (y * ((2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod p)) := by
    have hkill : ((c : ℤ) : ZMod (p ^ α)) * ((p ^ (β - 1) : ℕ) : ZMod (p ^ α)) ^ 2 = 0 := by
      have hexp : α ≤ k + 2 * (β - 1) := by omega
      have hdvd_pow : p ^ α ∣ p ^ (k + 2 * (β - 1)) := Nat.pow_dvd_pow p hexp
      have hpow_nat :
          ((p ^ k : ℕ) : ZMod (p ^ α)) * ((p ^ (β - 1) : ℕ) : ZMod (p ^ α)) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ← pow_mul, mul_comm (β - 1) 2, ← pow_add,
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_pow]
      rw [hc_eq, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_assoc,
        mul_comm (c₀ : ZMod (p ^ α)), ← mul_assoc]
      convert mul_eq_zero_of_left hpow_nat (c₀ : ZMod (p ^ α)) using 2
      push_cast; rfl
    have hpow_mid : (p ^ k : ℤ) * (p ^ (β - 1) : ℤ) = (p ^ (α - 1) : ℤ) := by
      rw [← pow_add]; congr 1; omega
    have harg :
        ((n * c : ℤ) : ZMod (p ^ α)) * ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2 =
          ((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 +
            ((((y.val : ℤ) * (2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2) : ℤ) *
              (p ^ (α - 1) : ℤ) : ℤ) : ZMod (p ^ α)) := by
      have hty : (t y : ZMod (p ^ α)) = 1 + (y.val : ZMod (p ^ α)) * (p ^ (β - 1) : ℕ) := by
        simp [t, ZMod.coe_unitOfCoprime]
      calc
        ((n * c : ℤ) : ZMod (p ^ α)) * ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2
            = ((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 * (t y : ZMod (p ^ α)) ^ 2 := by
          rw [Units.val_mul]; ring
        _ = ((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 +
              (n : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 * 2 * (y.val : ZMod (p ^ α)) *
                ((c : ZMod (p ^ α)) * (p ^ (β - 1) : ℕ)) +
              (n : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 * (y.val : ZMod (p ^ α)) ^ 2 *
                ((c : ZMod (p ^ α)) * ((p ^ (β - 1) : ℕ) : ZMod (p ^ α)) ^ 2) := by
          rw [hty]; push_cast; ring
        _ = ((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2 +
              ((((y.val : ℤ) * (2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2) : ℤ) *
                (p ^ (α - 1) : ℤ) : ℤ) : ZMod (p ^ α)) := by
          rw [hkill, mul_zero, add_zero]
          congr 1
          rw [← hpow_mid, hc_eq]
          push_cast
          rw [ZMod.natCast_zmod_val]
          ring
    rw [harg, AddChar.map_add_eq_mul, hstd_shift]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hpS : (p : ℂ) * S =
      ∑ u : (ZMod (p ^ α))ˣ,
        ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2) *
          ∑ y : ZMod p,
            ZMod.stdAddChar
              (y * ((2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod p)) := by
    calc
      (p : ℂ) * S = ∑ _y : ZMod p, S := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ = ∑ y : ZMod p, ∑ u : (ZMod (p ^ α))ˣ,
            ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) *
              ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2) :=
        Finset.sum_congr rfl fun y _ ↦ hshift y
      _ = ∑ u : (ZMod (p ^ α))ˣ, ∑ y : ZMod p,
            ZMod.stdAddChar (((n * c : ℤ) : ZMod (p ^ α)) *
              ((u * t y : (ZMod (p ^ α))ˣ) : ZMod (p ^ α)) ^ 2) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ hterm u y
  have hw_ne (u : (ZMod (p ^ α))ˣ) :
      ((2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd zero_lt_two hd
      omega
    have hn_ne : (n : ZMod p) ≠ 0 := fun h ↦ by
      have hd : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
      have hdp : p ∣ n.natAbs := Int.natCast_dvd.mp hd
      have hg : p ∣ Int.gcd n p := Nat.dvd_gcd hdp dvd_rfl
      rw [hn] at hg
      exact hp.not_dvd_one hg
    have hc₀_ne : (c₀ : ZMod p) ≠ 0 := fun h ↦
      hpc₀ ((ZMod.intCast_zmod_eq_zero_iff_dvd c₀ p).mp h)
    have hu_ne : ((u : ZMod (p ^ α)).val : ZMod p) ≠ 0 := fun h ↦ by
      have hd : p ∣ (u : ZMod (p ^ α)).val := (ZMod.natCast_eq_zero_iff _ p).mp h
      have hg : p ∣ Nat.gcd (u : ZMod (p ^ α)).val (p ^ α) :=
        Nat.dvd_gcd hd (dvd_pow_self p (by omega))
      rw [ZMod.val_coe_unit_coprime u] at hg
      exact hp.not_dvd_one hg
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hn_ne) hc₀_ne) (pow_ne_zero 2 hu_ne)
  have hzero : (p : ℂ) * S = 0 := by
    rw [hpS, Finset.sum_eq_zero]
    intro u _
    have hsum_y :
        ∑ y : ZMod p,
            ZMod.stdAddChar
              (y * ((2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod p)) = 0 := by
      have hprim := AddChar.sum_mulShift
        ((2 * n * c₀ * ((u : ZMod (p ^ α)).val : ℤ) ^ 2 : ℤ) : ZMod p)
        (ZMod.isPrimitive_stdAddChar p)
      rw [ite_eq_right (hw_ne u)] at hprim
      simpa only [AddChar.mulShift_apply, Nat.cast_zero] using hprim
    rw [hsum_y, mul_zero]
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- When $p \ge 3$ is prime, $\alpha \ge 2$, $(n, p) = 1$, and $a = r p^{\alpha - 1} + \varepsilon$
with $1 \le r \le p - 1$ and $\varepsilon = \pm 1$, the prime-power unit exponential sum equals
$p^{\alpha - 1} \big[\big(\frac{2\varepsilon r n}{p}\big) G(1; p) - 1\big]$. -/
theorem primePowUnitExpSum_eq_of_exact_pow_dvd {p α : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (hα : 2 ≤ α) {n a : ℤ} (hn : Int.gcd n p = 1) {r : ℕ} {ε : ℤ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ p - 1) (hε : ε = 1 ∨ ε = -1) (ha : a = (r : ℤ) * (p ^ (α - 1) : ℤ) + ε) :
    primePowUnitExpSum p α n a =
      ((p ^ (α - 1) : ℕ) : ℂ) *
        ((legendreSym p (2 * ε * (r : ℤ) * n) : ℂ) * classicalGaussSum 1 p - 1) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hε_sq : ε ^ 2 - 1 = 0 := by rcases hε with rfl | rfl <;> norm_num
  have hpow_alpha : (p ^ α : ℕ) = p * p ^ (α - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow_2 : 2 * (α - 1) = α + (α - 2) := by omega
  have ha_sub : a ^ 2 - 1 =
      (p ^ (α - 1) : ℤ) * (2 * ε * (r : ℤ)) + (p ^ α : ℤ) * ((r : ℤ) ^ 2 * (p ^ (α - 2) : ℤ)) := by
    rw [ha]
    have hpow_sq : (p ^ (α - 1) : ℤ) ^ 2 = (p ^ α : ℤ) * (p ^ (α - 2) : ℤ) := by
      rw [← pow_mul, mul_comm (α - 1) 2, hpow_2, pow_add]
    calc
      ((r : ℤ) * (p ^ (α - 1) : ℤ) + ε) ^ 2 - 1
          = (r : ℤ) ^ 2 * (p ^ (α - 1) : ℤ) ^ 2 + 2 * ε * (r : ℤ) * (p ^ (α - 1) : ℤ) +
              (ε ^ 2 - 1) := by ring
      _ = (p ^ (α - 1) : ℤ) * (2 * ε * (r : ℤ)) +
            (p ^ α : ℤ) * ((r : ℤ) ^ 2 * (p ^ (α - 2) : ℤ)) := by
          rw [hε_sq, hpow_sq]; ring
  have hterm (b : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (b : ℂ) ^ 2 * ((a ^ 2 - 1 : ℤ) : ℂ) /
          ((p ^ α : ℕ) : ℂ)) =
        ZMod.stdAddChar (((2 * ε * (r : ℤ) * n : ℤ) : ZMod p) * (b : ZMod p) ^ 2) := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hpowC : ((p ^ (α - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hpowC' : ((p ^ α : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have hpowC_eq : ((p ^ α : ℕ) : ℂ) = (p : ℂ) * ((p ^ (α - 1) : ℕ) : ℂ) := by
      rw [hpow_alpha, Nat.cast_mul]
    rw [show ((2 * ε * (r : ℤ) * n : ℤ) : ZMod p) * (b : ZMod p) ^ 2 =
          ((2 * ε * (r : ℤ) * n * (b : ℤ) ^ 2 : ℤ) : ZMod p) by push_cast; ring,
      ZMod.stdAddChar_coe,
      ← mul_one (Complex.exp (2 * Real.pi * Complex.I *
        ((2 * ε * (r : ℤ) * n * (b : ℤ) ^ 2 : ℤ) : ℂ) / (p : ℂ))),
      ← Complex.exp_int_mul_two_pi_mul_I (n * (b : ℤ) ^ 2 * ((r : ℤ) ^ 2 * (p ^ (α - 2) : ℤ))),
      ← Complex.exp_add]
    congr 1
    rw [ha_sub, hpowC_eq]
    push_cast
    rw [show ((p : ℂ) ^ α) = (p : ℂ) * ((p : ℂ) ^ (α - 1)) by
      exact_mod_cast hpow_alpha]
    field_simp
  have hfilt_eq :
      (Finset.Icc 1 (p ^ α)).filter (fun b ↦ Nat.Coprime b p) =
        (Finset.range (p ^ α)).filter (fun b ↦ Nat.Coprime b p) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨fun ⟨⟨hb1, hb_le⟩, hb_cop⟩ ↦ ⟨lt_of_le_of_ne hb_le fun heq ↦ ?_, hb_cop⟩,
      fun ⟨hb_lt, hb_cop⟩ ↦ ⟨⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, hb_lt.le⟩, hb_cop⟩⟩
    · have hp_dvd : p ∣ Nat.gcd (p ^ α) p :=
        Nat.dvd_gcd (dvd_pow_self p (by omega)) dvd_rfl
      rw [← heq, hb_cop] at hp_dvd
      exact hp.not_dvd_one hp_dvd
    · rw [h0, Nat.coprime_zero_left] at hb_cop
      omega
  let f (y : ZMod p) : ℂ := ZMod.stdAddChar (((2 * ε * (r : ℤ) * n : ℤ) : ZMod p) * y ^ 2)
  let g (y : ZMod p) : ℂ := if y = 0 then 0 else f y
  have hsum_eq :
      primePowUnitExpSum p α n a = ∑ x : ZMod (p ^ α), g (x.val : ZMod p) := by
    rw [primePowUnitExpSum_def, unitQuadExpSum_def, hfilt_eq, Finset.sum_filter,
      ← ZMod.sum_val_eq_sum_range]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcop_iff : Nat.Coprime x.val p ↔ (x.val : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    by_cases hcop : Nat.Coprime x.val p
    · rw [ite_eq_left hcop, hterm]
      dsimp only [g]
      rw [ite_eq_right (hcop_iff.mp hcop)]
    · rw [ite_eq_right hcop]
      dsimp only [g]
      rw [ite_eq_left (not_not.mp (mt hcop_iff.mpr hcop))]
  have hfiber := ZMod.sum_comp_natCast_val (m := p) (n := p ^ α) (dvd_pow_self p (by omega)) g
  have hdiv_pow : p ^ α / p = p ^ (α - 1) := by
    rw [hpow_alpha, Nat.mul_div_cancel_left _ hp.pos]
  have hsum_g : ∑ y : ZMod p, g y = ZMod.quadGaussSum (2 * ε * (r : ℤ) * n) p - 1 := by
    rw [ZMod.quadGaussSum_eq_sum_stdAddChar,
      ← Finset.sum_erase_add Finset.univ g (Finset.mem_univ (0 : ZMod p)),
      ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : ZMod p))]
    have hg0 : g 0 = 0 := ite_eq_left rfl
    have hf0 : f 0 = 1 := by simp [f]
    have hcongr : ∑ y ∈ Finset.univ.erase (0 : ZMod p), g y =
        ∑ y ∈ Finset.univ.erase (0 : ZMod p), f y :=
      Finset.sum_congr rfl fun y hy ↦ ite_eq_right (Finset.mem_erase.mp hy).1
    rw [hg0, hf0, hcongr]
    ring
  have hcoeff_ne : ((2 * ε * (r : ℤ) * n : ℤ) : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd zero_lt_two hd
      omega
    have hε_ne : (ε : ZMod p) ≠ 0 := by
      rcases hε with rfl | rfl
      · simp
      · simp
    have hr_ne : (r : ZMod p) ≠ 0 := fun h ↦ by
      have hd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hn_ne : (n : ZMod p) ≠ 0 := fun h ↦ by
      have hd : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h
      have hdp : p ∣ n.natAbs := Int.natCast_dvd.mp hd
      have hg : p ∣ Int.gcd n p := Nat.dvd_gcd hdp dvd_rfl
      rw [hn] at hg
      exact hp.not_dvd_one hg
    push_cast
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hε_ne) hr_ne) hn_ne
  rw [hsum_eq, hfiber, hdiv_pow, nsmul_eq_mul, hsum_g, ZMod.quadGaussSum_prime hp2 hcoeff_ne,
    mul_assoc, ← ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd, ← classicalGaussSum_eq_quadGaussSum]

/-- When $p$ is prime, $\alpha \ge 1$, and $p^\alpha \mid a^2 - 1$, the prime-power unit
exponential sum equals $\varphi(p^\alpha)$. -/
theorem primePowUnitExpSum_eq_totient_of_dvd {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (n : ℤ)
    {a : ℤ} (hdvd : (p ^ α : ℤ) ∣ a ^ 2 - 1) :
    primePowUnitExpSum p α n a = ((p ^ α).totient : ℂ) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  obtain ⟨k, hk⟩ := hdvd
  rw [primePowUnitExpSum_def, unitQuadExpSum_eq_sum_units hp.two_le hα]
  have hterm (u : (ZMod (p ^ α))ˣ) :
      ZMod.stdAddChar (((n * (a ^ 2 - 1) : ℤ) : ZMod (p ^ α)) * (u : ZMod (p ^ α)) ^ 2) = 1 := by
    rw [hk, show n * ((p ^ α : ℤ) * k) = ((p ^ α : ℕ) : ℤ) * (n * k) by push_cast; ring,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_mul,
      AddChar.map_zero_eq_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient]

/-- Complete three-case evaluation of the prime-power unit exponential sum. -/
theorem primePowUnitExpSum_eq {p α : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hα : 2 ≤ α)
    {n a : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ (p ^ α : ℤ) - 1) (hn : Int.gcd n p = 1) :
    (¬ (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1 → primePowUnitExpSum p α n a = 0) ∧
    ((p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1 → ¬ (p ^ α : ℤ) ∣ a ^ 2 - 1 →
      ∃! pair : ℕ × ℤ, (1 ≤ pair.1 ∧ pair.1 ≤ p - 1) ∧ (pair.2 = 1 ∨ pair.2 = -1) ∧
        a = (pair.1 : ℤ) * (p ^ (α - 1) : ℤ) + pair.2 ∧
        primePowUnitExpSum p α n a =
          ((p ^ (α - 1) : ℕ) : ℂ) *
            ((legendreSym p (2 * pair.2 * (pair.1 : ℤ) * n) : ℂ) *
              classicalGaussSum 1 p - 1)) ∧
    ((p ^ α : ℤ) ∣ a ^ 2 - 1 → primePowUnitExpSum p α n a = ((p ^ α).totient : ℂ)) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hndvd ↦ primePowUnitExpSum_eq_zero_of_not_dvd hp hp3 hα hn hndvd,
    fun hdvd hndvd ↦ ?_,
    fun hdvd ↦ primePowUnitExpSum_eq_totient_of_dvd hp (by omega) n hdvd⟩
  obtain ⟨pair, ⟨hr, hε, ha_eq⟩, huniq⟩ :=
    existsUnique_decomp_of_exact_pow_dvd hp hp3 hα ha1 ha2 hdvd hndvd
  refine ⟨pair, ⟨hr, hε, ha_eq, ?_⟩, fun pair' hpair' ↦
    huniq pair' ⟨hpair'.1, hpair'.2.1, hpair'.2.2.1⟩⟩
  exact primePowUnitExpSum_eq_of_exact_pow_dvd hp3 hα hn hr.1 hr.2 hε ha_eq

/-- Closed-form conditional evaluation of the prime-power unit exponential sum. -/
theorem primePowUnitExpSum_eq_ite {p α : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hα : 2 ≤ α)
    {n a : ℤ} (ha1 : 1 ≤ a) (ha2 : a ≤ (p ^ α : ℤ) - 1) (hn : Int.gcd n p = 1) :
    primePowUnitExpSum p α n a =
      if ¬ (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1 then 0
      else if ¬ (p ^ α : ℤ) ∣ a ^ 2 - 1 then
        let ε : ℤ := if (p ^ (α - 1) : ℤ) ∣ a - 1 then 1 else -1
        let r : ℤ := (a - ε) / (p ^ (α - 1) : ℤ)
        ((p ^ (α - 1) : ℕ) : ℂ) *
          ((legendreSym p (2 * ε * r * n) : ℂ) * classicalGaussSum 1 p - 1)
      else ((p ^ α).totient : ℂ) := by
  have hp : p.Prime := Fact.out
  by_cases h1 : ¬ (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1
  · rw [ite_eq_left h1]
    exact primePowUnitExpSum_eq_zero_of_not_dvd hp hp3 hα hn h1
  · rw [ite_eq_right h1]
    have h1' : (p ^ (α - 1) : ℤ) ∣ a ^ 2 - 1 := not_not.mp h1
    by_cases h2 : ¬ (p ^ α : ℤ) ∣ a ^ 2 - 1
    · rw [ite_eq_left h2]
      obtain ⟨⟨r, ε⟩, ⟨hr, hε, ha_eq⟩, _⟩ :=
        existsUnique_decomp_of_exact_pow_dvd hp hp3 hα ha1 ha2 h1' h2
      have hpow_ge : (3 : ℤ) ≤ (p ^ (α - 1) : ℤ) := by
        have : 3 ≤ p ^ (α - 1) :=
          le_trans hp3 (Nat.le_self_pow (by omega : α - 1 ≠ 0) p)
        exact_mod_cast this
      have hpow_ne : (p ^ (α - 1) : ℤ) ≠ 0 := by omega
      have hε_eq : (if (p ^ (α - 1) : ℤ) ∣ a - 1 then (1 : ℤ) else -1) = ε := by
        by_cases hd1 : (p ^ (α - 1) : ℤ) ∣ a - 1
        · rw [ite_eq_left hd1]
          rcases hε with rfl | rfl
          · rfl
          · have hdvd2 : (p ^ (α - 1) : ℤ) ∣ 2 := by
              rw [← dvd_neg, show -(2 : ℤ) = (a - 1) - (r : ℤ) * (p ^ (α - 1) : ℤ) by linarith]
              exact dvd_sub hd1 (dvd_mul_left (p ^ (α - 1) : ℤ) (r : ℤ))
            have := Int.le_of_dvd zero_lt_two hdvd2
            omega
        · rw [ite_eq_right hd1]
          rcases hε with rfl | rfl
          · exfalso; exact hd1 ⟨r, by linarith⟩
          · rfl
      have hr_eq : (a - ε) / (p ^ (α - 1) : ℤ) = (r : ℤ) := by
        rw [show a - ε = (r : ℤ) * (p ^ (α - 1) : ℤ) by linarith]
        exact Int.mul_ediv_cancel _ hpow_ne
      dsimp only
      rw [hε_eq, hr_eq]
      exact primePowUnitExpSum_eq_of_exact_pow_dvd hp3 hα hn hr.1 hr.2 hε ha_eq
    · rw [ite_eq_right h2]
      exact primePowUnitExpSum_eq_totient_of_dvd hp (by omega) n (not_not.mp h2)

end PrimePowUnitExpSum

end Papers.arxiv_1107_2470
