module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Açikgöz, Feng Qi,
   Hassan Jolany, "A note on the modified q-Genocchi numbers and polynomials with weight
   (\alpha,\beta) and their interpolation function at negative integers", arXiv:1112.5902,
   https://arxiv.org/abs/1112.5902. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5902.ZetaContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modified $q$-Genocchi Zeta Functions: Hurwitz--Euler Bridge and $q \to 1$ Limits

Formalizes the Hurwitz--Euler zeta limit ($q \to 1$) and negative-integer interpolation links from
Section 3 of Serkan Araci, Mehmet Açikgöz, Feng Qi, and Hassan Jolany, *"A note on the modified
$q$-Genocchi numbers and polynomials with weight $(\alpha, \beta)$ and their interpolation function
at negative integers"* (`arXiv:1112.5902`), under standard Lean axioms.

## Main declarations

- Hurwitz--Euler zeta bridge: `hurwitzEulerZeta`, `differentiable_hurwitzEulerZeta`,
  `hasSum_hurwitzEulerZeta_of_one_lt_re`, `hurwitzEulerZeta_neg_nat`,
  `hurwitzEulerZeta_one_zero`.
- $q \to 1$ limit theorems: `tendsto_qGenocchiZetaCont_one`,
  `tendsto_realModifiedQGenocchiPoly_one`, `tendsto_qGenocchiZetaCont_neg_nat_one_euler`,
  `tendsto_qGenocchiZetaCont_neg_nat_one`, `tendsto_qGenocchiZetaCont_zero_one`,
  `tendsto_qGenocchiZetaSub_neg_nat_one_euler`, `tendsto_qGenocchiZetaSub_neg_nat_one`,
  `tendsto_qGenocchiZetaSub_zero_one`.
- Non-vacuity witnesses: `qGenocchiZetaCont_two_one_one_one_neg_one`,
  `qGenocchiZetaSub_half_one_one_one_neg_one`, `hurwitzEulerZeta_one_neg_one`.

## Source correspondence

Section 3 (Hurwitz--Euler zeta specialization as $q \to 1$, negative-integer Euler-polynomial
limits, and Theorem 6 non-vacuity checks).

## Formalization Notes

None (see `Papers.arxiv_1112_5902.ZetaContinuation` for the meromorphic pole witness at
$q > 1$ and the divergence of the unregularized eq. (112) series).
-/

@[expose] public section

open Filter Topology Finset Set Complex
open scoped Nat

namespace Papers.arxiv_1112_5902

section Helpers

private lemma qInt_two_eq_one_add_complex (z : ℂ) : QAnalogue.qInt z 2 = 1 + z := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma neg_one_pow_mul_self {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_sub_eq {R : Type*} [Ring R] {l n : ℕ} (hln : l ≤ n) :
    (-1 : R) ^ (n - l) = (-1 : R) ^ n * (-1 : R) ^ l := by
  calc (-1 : R) ^ (n - l) = (-1 : R) ^ (n - l) * ((-1 : R) ^ l * (-1 : R) ^ l) := by
          rw [neg_one_pow_mul_self, mul_one]
    _ = (-1 : R) ^ n * (-1 : R) ^ l := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hln]


private lemma qBracket_pos_of_one_lt {u : ℝ} (hu : 1 < u) {y : ℝ} (hy : 0 < y) :
    0 < Real.qBracket u y := by
  rw [Real.qBracket_def, ite_eq_right hu.ne']
  exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow hu hy)) (sub_neg.mpr hu)


private lemma aeval_euler_ofReal (n : ℕ) (x : ℝ) :
    ((Polynomial.aeval x (Polynomial.euler n) : ℝ) : ℂ) =
      Polynomial.aeval (x : ℂ) (Polynomial.euler n) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]; change Complex.ofRealHom _ = _
  rw [Polynomial.hom_eval₂ (Polynomial.euler n) (algebraMap ℚ ℝ) Complex.ofRealHom x,
    Subsingleton.elim (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)]; rfl


end Helpers

/-! ### 3. Hurwitz–Euler Zeta Bridge and $q \to 1$ Limits -/

section HurwitzEulerBridge

/-- The entire Hurwitz--Euler zeta function $\zeta_E(s, x)$ analytically continuing
$2 \sum_{m=0}^\infty (-1)^m (m + x)^{-s}$ for $x > 0$. -/
noncomputable def hurwitzEulerZeta (x : ℝ) (s : ℂ) : ℂ :=
  let n : ℕ := Nat.ceil x - 1; let r : ℝ := x - (n : ℝ)
  (-1 : ℂ) ^ n * (2 * (2 : ℂ) ^ (-s) *
    (HurwitzZeta.hurwitzZeta ((r / 2 : ℝ) : UnitAddCircle) s -
      HurwitzZeta.hurwitzZeta (((r + 1) / 2 : ℝ) : UnitAddCircle) s) -
    2 * ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * ((j + r : ℝ) : ℂ) ^ (-s))

/-- Definitional unfolding of `hurwitzEulerZeta`. -/
theorem hurwitzEulerZeta_def (x : ℝ) (s : ℂ) :
    hurwitzEulerZeta x s =
      let n : ℕ := Nat.ceil x - 1; let r : ℝ := x - (n : ℝ)
      (-1 : ℂ) ^ n * (2 * (2 : ℂ) ^ (-s) *
        (HurwitzZeta.hurwitzZeta ((r / 2 : ℝ) : UnitAddCircle) s -
          HurwitzZeta.hurwitzZeta (((r + 1) / 2 : ℝ) : UnitAddCircle) s) -
        2 * ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * ((j + r : ℝ) : ℂ) ^ (-s)) := rfl

private lemma ceil_sub_one_add_mem_Ioc {x : ℝ} (hx : 0 < x) :
    x - ((Nat.ceil x - 1 : ℕ) : ℝ) ∈ Set.Ioc 0 1 := by
  rw [Nat.cast_sub (Nat.ceil_pos.mpr hx), Nat.cast_one]
  exact ⟨by linarith [Nat.ceil_lt_add_one hx.le], by linarith [Nat.le_ceil x]⟩

/-- **Entireness of `hurwitzEulerZeta`**: for every $x > 0$, `hurwitzEulerZeta x` is entire. -/
theorem differentiable_hurwitzEulerZeta {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (hurwitzEulerZeta x) := by
  have hr : 0 < x - ((Nat.ceil x - 1 : ℕ) : ℝ) := (ceil_sub_one_add_mem_Ioc hx).1
  have hdiff := HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta
    (((x - ((Nat.ceil x - 1 : ℕ) : ℝ)) / 2 : ℝ) : UnitAddCircle)
    ((((x - ((Nat.ceil x - 1 : ℕ) : ℝ)) + 1) / 2 : ℝ) : UnitAddCircle)
  have h2 : Differentiable ℂ (fun s : ℂ ↦ (2 : ℂ) ^ (-s)) :=
    differentiable_id.neg.const_cpow (Or.inl two_ne_zero)
  have hsum : Differentiable ℂ (fun s : ℂ ↦ ∑ j ∈ Finset.range (Nat.ceil x - 1),
      (-1 : ℂ) ^ j * (((j : ℝ) + (x - ((Nat.ceil x - 1 : ℕ) : ℝ)) : ℝ) : ℂ) ^ (-s)) :=
    Differentiable.fun_sum fun j _ ↦ (differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))).const_mul _
  exact (((h2.const_mul 2).mul hdiff).sub (hsum.const_mul 2)).const_mul _

private lemma hasSum_euler_shifted (r : ℝ) (hr : r ∈ Set.Ioc 0 1) {s : ℂ} (n : ℕ)
    (Z1 Z2 : ℂ) (hz1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + ((r / 2 : ℝ) : ℂ)) ^ s) Z1)
    (hz2 : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + (((r + 1) / 2 : ℝ) : ℂ)) ^ s) Z2) :
    HasSum (fun m : ℕ ↦ 2 * (-1 : ℂ) ^ m / ((m + ((n : ℝ) + r) : ℝ) : ℂ) ^ s)
      ((-1 : ℂ) ^ n * (2 * (2 : ℂ) ^ (-s) * (Z1 - Z2) -
        2 * ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * ((j + r : ℝ) : ℂ) ^ (-s))) := by
  have heven : HasSum (fun m : ℕ ↦ 2 * (-1 : ℂ) ^ (2 * m) / (((2 * m : ℕ) + r : ℝ) : ℂ) ^ s)
      (2 * (2 : ℂ) ^ (-s) * Z1) := by
    refine (hz1.mul_left (2 * (2 : ℂ) ^ (-s))).congr_fun fun m ↦ ?_
    have hm_pos : 0 < (m : ℝ) + r / 2 := by linarith [hr.1, Nat.cast_nonneg (α := ℝ) m]
    have h2 : (((2 * m : ℕ) + r : ℝ) : ℂ) ^ s = (2 : ℂ) ^ s * ((m : ℂ) + (r / 2 : ℝ)) ^ s := by
      rw [show (((2 * m : ℕ) + r : ℝ) : ℂ) = ((2 : ℝ) * ((m : ℝ) + r / 2) : ℝ) by push_cast; ring,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two hm_pos.le]; push_cast; rfl
    rw [show (-1 : ℂ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, mul_one, h2, Complex.cpow_neg,
      mul_one_div, div_eq_mul_inv, mul_inv, mul_comm (2 : ℂ)]; ring
  have hodd : HasSum
      (fun m : ℕ ↦ 2 * (-1 : ℂ) ^ (2 * m + 1) / (((2 * m + 1 : ℕ) + r : ℝ) : ℂ) ^ s)
      (-(2 * (2 : ℂ) ^ (-s) * Z2)) := by
    refine (hz2.mul_left (2 * (2 : ℂ) ^ (-s))).neg.congr_fun fun m ↦ ?_
    have hm_pos : 0 < (m : ℝ) + (r + 1) / 2 := by linarith [hr.1, Nat.cast_nonneg (α := ℝ) m]
    have h2 : (((2 * m + 1 : ℕ) + r : ℝ) : ℂ) ^ s =
        (2 : ℂ) ^ s * ((m : ℂ) + ((r + 1) / 2 : ℝ)) ^ s := by
      rw [show (((2 * m + 1 : ℕ) + r : ℝ) : ℂ) =
          ((2 : ℝ) * ((m : ℝ) + (r + 1) / 2) : ℝ) by push_cast; ring,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg zero_le_two hm_pos.le]; push_cast; rfl
    rw [show (-1 : ℂ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; norm_num, h2, Complex.cpow_neg,
      mul_one_div, div_eq_mul_inv, mul_inv, mul_comm (2 : ℂ)]; ring
  have hsum_eo : HasSum (fun m : ℕ ↦ 2 * (-1 : ℂ) ^ m / ((m + r : ℝ) : ℂ) ^ s)
      (2 * (2 : ℂ) ^ (-s) * Z1 + -(2 * (2 : ℂ) ^ (-s) * Z2)) := heven.even_add_odd hodd
  rw [show 2 * (2 : ℂ) ^ (-s) * Z1 + -(2 * (2 : ℂ) ^ (-s) * Z2) =
      2 * (2 : ℂ) ^ (-s) * (Z1 - Z2) by ring] at hsum_eo
  have hshift := ((hasSum_nat_add_iff' n).mpr hsum_eo).mul_left ((-1 : ℂ) ^ n)
  have heq_main : (fun m : ℕ ↦ (-1 : ℂ) ^ n * (2 * (-1 : ℂ) ^ (m + n) /
      (((m + n : ℕ) + r : ℝ) : ℂ) ^ s)) =
      fun m : ℕ ↦ 2 * (-1 : ℂ) ^ m / ((m + ((n : ℝ) + r) : ℝ) : ℂ) ^ s := by
    ext m; rw [pow_add, show ((m + n : ℕ) + r : ℝ) = (m : ℝ) + ((n : ℝ) + r) by push_cast; ring]
    have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := neg_one_pow_mul_self (R := ℂ) n
    linear_combination (2 * (-1 : ℂ) ^ m / (((m : ℝ) + ((n : ℝ) + r) : ℝ) : ℂ) ^ s) * hneg
  have hfin : (∑ j ∈ Finset.range n, 2 * (-1 : ℂ) ^ j / ((j + r : ℝ) : ℂ) ^ s) =
      2 * ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * ((j + r : ℝ) : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.cpow_neg, div_eq_mul_inv]; ring
  rw [heq_main, hfin] at hshift; exact hshift

/-- **Dirichlet series representation of `hurwitzEulerZeta`**: for $x > 0$ and $\mathrm{Re}(s) > 1$.
-/
theorem hasSum_hurwitzEulerZeta_of_one_lt_re {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ 2 * (-1 : ℂ) ^ m / ((m + x : ℝ) : ℂ) ^ s) (hurwitzEulerZeta x s) := by
  rw [hurwitzEulerZeta_def]; set n : ℕ := Nat.ceil x - 1; set r : ℝ := x - (n : ℝ)
  have hr_mem : r ∈ Set.Ioc 0 1 := ceil_sub_one_add_mem_Ioc hx
  have hz1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := r / 2)
    ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩ hs
  have hz2 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (r + 1) / 2)
    ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩ hs
  refine (hasSum_euler_shifted r hr_mem n _ _ hz1 hz2).congr_fun fun m ↦ ?_
  have hmx : (m : ℝ) + ((n : ℝ) + r) = (m : ℝ) + x := by dsimp only [r]; ring
  rw [hmx]

/-- **Negative-integer evaluation of `hurwitzEulerZeta`**: for all $x > 0$ and $n \ge 1$,
$\zeta_E(-n, x) = E_n(x)$. -/
theorem hurwitzEulerZeta_neg_nat {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    hurwitzEulerZeta x (-n : ℂ) = Polynomial.aeval (x : ℂ) (Polynomial.euler n) := by
  set m : ℕ := Nat.ceil x - 1; set r : ℝ := x - (m : ℝ)
  have hr_mem : r ∈ Set.Ioc 0 1 := ceil_sub_one_add_mem_Ioc hx; have hn_ne : n ≠ 0 := by omega
  have hz1 := HurwitzZeta.hurwitzZeta_neg_nat (x := r / 2) hn_ne
    ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  have hz2 := HurwitzZeta.hurwitzZeta_neg_nat (x := (r + 1) / 2) hn_ne
    ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  have heval_b : ∀ y : ℝ, ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)).eval (y : ℂ) =
      (bernoulliFun (n + 1) y : ℂ) := fun y ↦ by
    rw [Polynomial.eval_map_algebraMap, ofReal_bernoulliFun_eq_aeval]
  rw [heval_b] at hz1 hz2
  have hr_euler : 2 * (2 : ℂ) ^ (-(-n : ℂ)) *
      (HurwitzZeta.hurwitzZeta ((r / 2 : ℝ) : UnitAddCircle) (-n : ℂ) -
        HurwitzZeta.hurwitzZeta (((r + 1) / 2 : ℝ) : UnitAddCircle) (-n : ℂ)) =
      (eulerFun n r : ℂ) := by
    rw [hz1, hz2, neg_neg, Complex.cpow_natCast, eulerFun_eq_bernoulliFun]
    have hdup := congr_arg Complex.ofReal (bernoulliFun_duplication (n + 1) r)
    push_cast at hdup ⊢; field_simp [(by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
    linear_combination (1 / 2 : ℂ) * hdup
  have hind : ∀ k : ℕ, (-1 : ℂ) ^ k * ((eulerFun n r : ℂ) - 2 * ∑ j ∈ Finset.range k,
        (-1 : ℂ) ^ j * ((j + r : ℝ) : ℂ) ^ (-(-n : ℂ))) =
      Polynomial.aeval (((k : ℝ) + r : ℝ) : ℂ) (Polynomial.euler n) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero,
        Nat.cast_zero, zero_add, eulerFun_def]; exact aeval_euler_ofReal n r
    | succ k ih =>
      have hsub := eq_sub_of_add_eq
        (Polynomial.aeval_euler_add_one_add (R := ℂ) n (((k : ℝ) + r : ℝ) : ℂ))
      rw [show ((((k + 1 : ℕ) : ℝ) + r : ℝ) : ℂ) = (((k : ℝ) + r : ℝ) : ℂ) + 1 by push_cast; ring,
        hsub, ← ih, Finset.sum_range_succ, pow_succ]
      have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := neg_one_pow_mul_self (R := ℂ) k
      simp only [neg_neg, Complex.cpow_natCast]; push_cast
      have hrw : (-1 : ℂ) ^ k * -1 * ((eulerFun n r : ℂ) - 2 * ((∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * ((j : ℂ) + r) ^ n) + (-1 : ℂ) ^ k * ((k : ℂ) + r) ^ n)) =
          -(((-1 : ℂ) ^ k * ((eulerFun n r : ℂ) - 2 * ∑ j ∈ Finset.range k,
            (-1 : ℂ) ^ j * ((j : ℂ) + r) ^ n))) +
            2 * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k : ℂ) + r) ^ n := by ring
      rw [hrw, hk2, mul_one]; ring
  rw [hurwitzEulerZeta_def]; dsimp only; rw [hr_euler]
  have hx_eq : ((m : ℝ) + r : ℝ) = x := by simp [r]
  simpa only [hx_eq] using hind m

/-- At $x = 1$ and $n = 0$, $\zeta_E(0, 1) = 1 = E_0(1)$. -/
@[simp, grind =]
theorem hurwitzEulerZeta_one_zero : hurwitzEulerZeta 1 0 = 1 := by
  have hceil : Nat.ceil (1 : ℝ) - 1 = 0 := by norm_num
  have hhalf_ne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := fun h ↦ by
    rw [QuotientAddGroup.eq_zero_iff] at h; obtain ⟨m, hm⟩ := h
    simp only [zsmul_eq_mul, mul_one] at hm
    have : (2 : ℤ) * m = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * m : ℤ) : ℝ) = 1)
    omega
  have hhalf_neg : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_neg, QuotientAddGroup.eq]
    exact ⟨1, by simp only [zsmul_eq_mul, mul_one]; norm_num⟩
  have hone_zero : ((1 : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]; exact ⟨1, by simp⟩
  have hodd1 : HurwitzZeta.hurwitzZetaOdd ((1 / 2 : ℝ) : UnitAddCircle) 0 = 0 := by
    have h := HurwitzZeta.hurwitzZetaOdd_neg ((1 / 2 : ℝ) : UnitAddCircle) 0; rw [hhalf_neg] at h
    exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left
      two_ne_zero
  have hodd0 : HurwitzZeta.hurwitzZetaOdd ((1 : ℝ) : UnitAddCircle) 0 = 0 := by
    rw [hone_zero]; have h := HurwitzZeta.hurwitzZetaOdd_neg (0 : UnitAddCircle) 0
    rw [neg_zero] at h
    exact (mul_eq_zero.mp (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h)).resolve_left
      two_ne_zero
  rw [hurwitzEulerZeta_def]; dsimp only
  simp only [hceil, Nat.cast_zero, sub_zero, pow_zero, one_mul, neg_zero, Complex.cpow_zero,
    mul_one, Finset.range_zero, Finset.sum_empty, mul_zero,
    show ((1 + 1 : ℝ) / 2 : ℝ) = 1 by norm_num]
  rw [HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZeta, HurwitzZeta.hurwitzZetaEven_apply_zero,
    HurwitzZeta.hurwitzZetaEven_apply_zero, ite_eq_right hhalf_ne, ite_eq_left hone_zero,
    hodd1, hodd0]; norm_num

private lemma qBracket_ge_half_of_one_lt_le_two {u : ℝ} (hu1 : 1 < u) (hu2 : u ≤ 2)
    {y : ℝ} (hy : 0 ≤ y) : y / 2 ≤ Real.qBracket u y := by
  have hu0 : 0 < u := zero_lt_one.trans hu1; have hu_sub : 0 < u - 1 := sub_pos.mpr hu1
  have h1 : y * Real.log u ≤ u ^ y - 1 := by
    rw [Real.rpow_def_of_pos hu0]; linarith [Real.add_one_le_exp (Real.log u * y)]
  have h2 : (u - 1) / u ≤ Real.log u := by
    have hle := Real.add_one_le_exp (-Real.log u); rw [Real.exp_neg, Real.exp_log hu0] at hle
    calc (u - 1) / u = 1 - u⁻¹ := by field_simp [hu0.ne']
      _ ≤ Real.log u := by linarith
  have h4 : y / u ≤ (u ^ y - 1) / (u - 1) := by
    calc y / u = (y * ((u - 1) / u)) / (u - 1) := by field_simp [hu0.ne', hu_sub.ne']
      _ ≤ (u ^ y - 1) / (u - 1) :=
          div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 hy).trans h1) hu_sub.le
  rw [Real.qBracket_def, ite_eq_right hu1.ne', show (1 - u ^ y) / (1 - u) = (u ^ y - 1) / (u - 1) by
      rw [← neg_sub (u ^ y) 1, ← neg_sub u 1, neg_div_neg_eq]]
  exact (div_le_div_of_nonneg_left hy hu0 hu2).trans h4

private lemma tendsto_qBracket_one {y : ℝ} :
    Tendsto (fun u : ℝ ↦ Real.qBracket u y) (𝓝[≠] 1) (𝓝 y) := by
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ y) (y * (1 : ℝ) ^ (y - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow, mul_one] at hd; refine hd.tendsto_slope.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  rw [Real.qBracket_def, ite_eq_right (Set.mem_compl_singleton_iff.mp hu), slope_def_field,
    Real.one_rpow, ← neg_sub (u ^ y) 1, ← neg_sub u 1, neg_div_neg_eq]

/-- **$q \to 1^+$ limit in the Dirichlet convergence region**: for $\alpha \ge 1$, $x > 0$,
$\mathrm{Re}(s) > 1$. -/
theorem tendsto_qGenocchiZetaCont_one {α : ℕ} (hα : 1 ≤ α) (β : ℕ) {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaCont q α β x s) (𝓝[>] 1) (𝓝 (hurwitzEulerZeta x s)) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  set f : ℝ → ℕ → ℂ := fun q m ↦ (-1 : ℂ) ^ m / ((Real.qBracket (q ^ α) (m + x) : ℝ) : ℂ) ^ s
  set g : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m / ((m + x : ℝ) : ℂ) ^ s
  set bound : ℕ → ℝ := fun m ↦ 2 ^ s.re * (if m = 0 then x ^ (-s.re) else (m : ℝ) ^ (-s.re))
  have hsum_bd : Summable bound := by
    have hp : Summable fun m : ℕ ↦ (m : ℝ) ^ (-s.re) := by
      simpa only [Real.rpow_neg (Nat.cast_nonneg _), ← one_div] using
        Real.summable_one_div_nat_rpow.mpr hs
    have hp_if : Summable fun m : ℕ ↦ if m = 0 then x ^ (-s.re) else (m : ℝ) ^ (-s.re) := by
      rw [← summable_nat_add_iff 1] at hp ⊢; exact hp.congr fun m ↦ by simp
    exact hp_if.mul_left _
  have hpow_lim : Tendsto (fun q : ℝ ↦ q ^ α) (𝓝[>] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun q hq ↦ (one_lt_pow₀ hq (by omega)).ne'⟩
    simpa using (show ContinuousAt (fun q : ℝ ↦ q ^ α) 1 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_m : ∀ m : ℕ, Tendsto (fun q : ℝ ↦ f q m) (𝓝[>] 1) (𝓝 (g m)) := fun m ↦ by
    have hqb_lim := (@tendsto_qBracket_one ((m : ℝ) + x)).comp hpow_lim
    have hc_cpow : ContinuousAt (fun y : ℝ ↦ ((y : ℂ) ^ s)⁻¹) (m + x) :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by positivity))).inv₀
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity))))
    exact ((hc_cpow.tendsto.comp hqb_lim).const_mul ((-1 : ℂ) ^ m)).congr
      fun q ↦ by simp [f, div_eq_mul_inv]
  have hbound : ∀ᶠ q : ℝ in 𝓝[>] 1, ∀ m : ℕ, ‖f q m‖ ≤ bound m := by
    have hev_lt : ∀ᶠ q : ℝ in 𝓝[>] 1, q ^ α < 2 :=
      ((show ContinuousAt (fun q : ℝ ↦ q ^ α) 1 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : (1 : ℝ) ^ α < 2))
    filter_upwards [eventually_mem_nhdsWithin, hev_lt] with q hq1 hq2 m
    have hu1 : 1 < q ^ α := one_lt_pow₀ hq1 (by omega)
    have hqb_pos : 0 < Real.qBracket (q ^ α) (m + x) := qBracket_pos_of_one_lt hu1 (by positivity)
    simp only [f, bound, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hqb_pos, ← Real.rpow_neg hqb_pos.le]
    have hle1 : (Real.qBracket (q ^ α) (m + x)) ^ (-s.re) ≤ (((m : ℝ) + x) / 2) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (qBracket_ge_half_of_one_lt_le_two hu1 hq2.le (by positivity)) (by linarith)
    have h2eq : (((m : ℝ) + x) / 2) ^ (-s.re) = 2 ^ s.re * ((m : ℝ) + x) ^ (-s.re) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg, mul_comm]
    refine hle1.trans (h2eq ▸ mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _))
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hqint_lim : Tendsto (fun q : ℝ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2) (𝓝[>] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun q : ℝ ↦ QAnalogue.qInt ((q : ℂ) ^ β) 2) 1 := by
      simp_rw [qInt_two_eq_one_add_complex]; fun_prop
    simpa [qInt_two_eq_one_add_complex] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hqint_lim.mul (tendsto_tsum_of_dominated_convergence hsum_bd hlim_m hbound)
  rw [show (2 : ℂ) * ∑' m : ℕ, g m = hurwitzEulerZeta x s by
    rw [← tsum_mul_left, ← (hasSum_hurwitzEulerZeta_of_one_lt_re hx hs).tsum_eq]
    exact tsum_congr fun m ↦ by simp only [g]; ring] at hprod
  refine hprod.congr' ?_; filter_upwards [eventually_mem_nhdsWithin] with q hq1
  rw [← (hasSum_qGenocchiZetaCont_of_re_pos hq1 hα β hx hs0).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by simp only [f]; ring

private lemma sum_neg_one_pow_mul_choose_pow_eq (n k : ℕ) (hk : k ≤ n) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (l : ℝ) ^ k =
      if k = n then (n.factorial : ℝ) else 0 := by
  have hfwd := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun t : ℝ ↦ t ^ k) n 0
  have hsum_eq : (∑ l ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (n - l) * (n.choose l : ℤ)) • ((0 + l • (1 : ℝ)) ^ k)) =
      ∑ l ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - l) * (n.choose l : ℝ) * (l : ℝ) ^ k :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add]; push_cast; ring
  rw [hsum_eq] at hfwd; rw [← hfwd]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [ite_eq_left rfl, fwdDiff_iter_eq_factorial]; simp
  · rw [ite_eq_right hlt.ne, fwdDiff_iter_pow_eq_zero_of_lt hlt]; simp

private lemma exp_sub_poly_isBigO (n : ℕ) (x : ℝ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z : ℝ, |z| ≤ δ →
      |Real.exp (x * z) / (1 + Real.exp z) -
        ∑ k ∈ Finset.range (n + 1),
          (Polynomial.aeval x (Polynomial.euler k) / (2 * (k.factorial : ℝ))) * z ^ k| ≤
        C * |z| ^ (n + 1) := by
  set c : ℕ → ℝ := fun k ↦ Polynomial.aeval x (Polynomial.euler k) / (2 * (k.factorial : ℝ))
  set P : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range (n + 1), c k * z ^ k
  set S₁ : ℝ → ℝ := fun z ↦ ∑ j ∈ Finset.range (n + 1), z ^ j / (j.factorial : ℝ)
  set Sx : ℝ → ℝ := fun z ↦ ∑ m ∈ Finset.range (n + 1), (x * z) ^ m / (m.factorial : ℝ)
  set δ : ℝ := min 1 ((max |x| 1)⁻¹)
  set C₁ : ℝ := (((n + 1).succ : ℝ) / (((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ)))
  set Cx : ℝ := |x| ^ (n + 1) * C₁; set MP : ℝ := ∑ k ∈ Finset.range (n + 1), |c k|
  set Chigh : ℝ := ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p : ℕ × ℕ ↦ n < p.1 + p.2), |c p.2 / (p.1.factorial : ℝ)|
  refine ⟨δ, lt_min zero_lt_one (inv_pos.mpr (lt_max_of_lt_right zero_lt_one)),
    Cx + C₁ * MP + Chigh, by positivity, fun z hz ↦ ?_⟩
  have hz1 : |z| ≤ 1 := hz.trans (min_le_left _ _)
  have hxz1 : |x * z| ≤ 1 := by
    rw [abs_mul]
    calc |x| * |z| ≤ (max |x| 1) * (max |x| 1)⁻¹ :=
          mul_le_mul (le_max_left _ _) (hz.trans (min_le_right _ _)) (abs_nonneg z) (by positivity)
      _ = 1 := mul_inv_cancel₀ (lt_max_of_lt_right zero_lt_one).ne'
  have hEx : |Real.exp (x * z) - Sx z| ≤ Cx * |z| ^ (n + 1) := by
    have hb : |Real.exp (x * z) - Sx z| ≤ |x * z| ^ (n + 1) * C₁ := by
      simpa only [Sx, C₁, Nat.succ_eq_add_one] using Real.exp_bound hxz1 (Nat.succ_pos n)
    calc |Real.exp (x * z) - Sx z| ≤ (|x| * |z|) ^ (n + 1) * C₁ := by rwa [← abs_mul]
      _ = Cx * |z| ^ (n + 1) := by rw [mul_pow]; dsimp only [Cx]; ring
  have hE1 : |Real.exp z - S₁ z| ≤ C₁ * |z| ^ (n + 1) := by
    have hb : |Real.exp z - S₁ z| ≤ |z| ^ (n + 1) * C₁ := by
      simpa only [S₁, C₁, Nat.succ_eq_add_one] using Real.exp_bound hz1 (Nat.succ_pos n)
    rwa [mul_comm] at hb
  have hP_bd : |P z| ≤ MP := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg z) hz1))
  set T : ℝ := ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p : ℕ × ℕ ↦ n < p.1 + p.2), (c p.2 / (p.1.factorial : ℝ)) * z ^ (p.1 + p.2)
  have hprod : (1 + S₁ z) * P z = Sx z + T := by
    have hmul : S₁ z * P z = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        (c p.2 / (p.1.factorial : ℝ)) * z ^ (p.1 + p.2) := by
      simp only [S₁, P]; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ ↦ by rw [pow_add]; ring
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ n)
      (fun p ↦ (c p.2 / (p.1.factorial : ℝ)) * z ^ (p.1 + p.2))).symm
    simp only [not_le] at hsplit; rw [add_mul, one_mul, hmul, hsplit, ← add_assoc]; congr 1
    have hbij : (∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
          (c k / ((m - k).factorial : ℝ)) * z ^ m) =
        ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p : ℕ × ℕ ↦ p.1 + p.2 ≤ n), (c p.2 / (p.1.factorial : ℝ)) * z ^ (p.1 + p.2) := by
      rw [Finset.sum_sigma']; refine Finset.sum_bij (fun p _ ↦ (p.1 - p.2, p.2))
        (fun ⟨m, k⟩ hmk ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hmk
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
        (fun ⟨m₁, k₁⟩ h₁ ⟨m₂, k₂⟩ h₂ h ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
          have heq1 : m₁ - k₁ = m₂ - k₂ := congrArg Prod.fst h
          have heq2 : k₁ = k₂ := congrArg Prod.snd h; subst heq2
          have hm1 : k₁ ≤ m₁ := Nat.lt_succ_iff.mp h₁.2
          have hm2 : k₁ ≤ m₂ := Nat.lt_succ_iff.mp h₂.2
          have : m₁ = m₂ := by omega
          subst this; rfl)
        (fun ⟨j, k⟩ hjk ↦ by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
          exact ⟨⟨j + k, k⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by simp⟩)
        (fun ⟨m, k⟩ hmk ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hmk
          rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp hmk.2)])
    rw [← hbij, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul, ← add_mul, mul_pow, div_eq_mul_inv (x ^ m * z ^ m), mul_assoc (x ^ m),
      mul_comm (z ^ m), ← mul_assoc (x ^ m), ← div_eq_mul_inv (x ^ m)]; congr 1
    have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hcoeff : c m + ∑ k ∈ Finset.range (m + 1), c k / ((m - k).factorial : ℝ) =
        (1 / (2 * (m.factorial : ℝ))) * (Polynomial.aeval x (Polynomial.euler m) +
          ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Polynomial.aeval x (Polynomial.euler k) *
            1 ^ (m - k)) := by
      rw [mul_add, Finset.mul_sum]; congr 1
      · dsimp only [c]; ring
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
            (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        dsimp only [c]; rw [one_pow, mul_one]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k)), hm_fac]; rw [← hch]; ring
    rw [hcoeff, ← Polynomial.aeval_euler_add m x 1, add_comm, Polynomial.aeval_euler_add_one_add]
    field_simp [hm_fac]
  have hhigh_bd : |T| ≤ Chigh * |z| ^ (n + 1) := by
    calc |T| ≤ ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p : ℕ × ℕ ↦ n < p.1 + p.2), |c p.2 / (p.1.factorial : ℝ)| * |z| ^ (n + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ by
            rw [abs_mul, abs_pow]; exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (abs_nonneg z) hz1 (Finset.mem_filter.mp hp).2) (abs_nonneg _))
      _ = Chigh * |z| ^ (n + 1) := (Finset.sum_mul _ _ _).symm
  have hden1 : 1 ≤ 1 + Real.exp z := by linarith [Real.exp_pos z]
  have htri1 : |(Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z - T| ≤
      |(Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z| + |T| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le (Real.exp (x * z) - Sx z - (Real.exp z - S₁ z) * P z) T
  have htri2 : |(Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z| ≤
      |Real.exp (x * z) - Sx z| + |(Real.exp z - S₁ z) * P z| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le (Real.exp (x * z) - Sx z) ((Real.exp z - S₁ z) * P z)
  have hnum_bd : |Real.exp (x * z) - (1 + Real.exp z) * P z| ≤
      (Cx + C₁ * MP + Chigh) * |z| ^ (n + 1) := by
    rw [show Real.exp (x * z) - (1 + Real.exp z) * P z =
        (Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z - T by
      rw [show (1 + Real.exp z) * P z = (1 + S₁ z) * P z + (Real.exp z - S₁ z) * P z by ring,
        hprod]; ring]
    calc |(Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z - T|
        ≤ |(Real.exp (x * z) - Sx z) - (Real.exp z - S₁ z) * P z| + |T| := htri1
      _ ≤ |Real.exp (x * z) - Sx z| + |(Real.exp z - S₁ z) * P z| + |T| := by gcongr
      _ ≤ Cx * |z| ^ (n + 1) + (C₁ * |z| ^ (n + 1)) * MP + Chigh * |z| ^ (n + 1) := by
          gcongr; rw [abs_mul]; exact mul_le_mul hE1 hP_bd (abs_nonneg _) (by positivity)
      _ = (Cx + C₁ * MP + Chigh) * |z| ^ (n + 1) := by ring
  rw [show Real.exp (x * z) / (1 + Real.exp z) - P z =
      (Real.exp (x * z) - (1 + Real.exp z) * P z) / (1 + Real.exp z) by field_simp [hden1],
    abs_div, abs_of_nonneg (zero_le_one.trans hden1)]
  exact (div_le_self (abs_nonneg _) hden1).trans hnum_bd

/-- **$q \to 1$ limit of real modified $q$-Genocchi polynomials**: for ALL $\alpha, \beta, n \in
\mathbb{N}$ and ALL $x \in \mathbb{R}$,
$\lim_{q \to 1} g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1) = E_n(x)$. -/
theorem tendsto_realModifiedQGenocchiPoly_one (α β n : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ realModifiedQGenocchiPoly q α β (n + 1) x / (n + 1 : ℝ))
      (𝓝 1) (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · have heq : ∀ q : ℝ, realModifiedQGenocchiPoly q 0 β (n + 1) x / (n + 1 : ℝ) =
        ((1 + q ^ β) / 2) * Polynomial.aeval x (Polynomial.euler n) := fun q ↦ by
      rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one (pow_zero q) β n x]
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
    simp_rw [heq]
    have hc : ContinuousAt
        (fun q : ℝ ↦ ((1 + q ^ β) / 2) * Polynomial.aeval x (Polynomial.euler n)) 1 := by
      fun_prop
    have ht := hc.tendsto
    rwa [show ((1 + (1 : ℝ) ^ β) / 2) * Polynomial.aeval x (Polynomial.euler n) =
      Polynomial.aeval x (Polynomial.euler n) by norm_num] at ht
  · have h_at_one : realModifiedQGenocchiPoly 1 α β (n + 1) x / (n + 1 : ℝ) =
        Polynomial.aeval x (Polynomial.euler n) := by
      rw [realModifiedQGenocchiPoly_succ_of_pow_eq_one (one_pow α) β n x]
      field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]; norm_num
    rw [← h_at_one]; refine continuousWithinAt_compl_self.mp ?_; rw [ContinuousWithinAt, h_at_one]
    have hy_lim : Tendsto (fun q : ℝ ↦ (α : ℝ) * Real.log q) (𝓝[≠] 1) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun q : ℝ ↦ (α : ℝ) * Real.log q) 1 :=
          continuousAt_const.mul (Real.continuousAt_log one_ne_zero)
        simpa only [Real.log_one, mul_zero] using
          hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
      · filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds zero_lt_one)] with q ⟨hq1, hq0⟩
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hα.ne') (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1)
    set c : ℕ → ℝ := fun k ↦ Polynomial.aeval x (Polynomial.euler k) / (2 * (k.factorial : ℝ))
    set P : ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range (n + 1), c k * z ^ k
    set g : ℝ → ℝ := fun z ↦ Real.exp (x * z) / (1 + Real.exp z)
    have hpoly_val : ∀ y : ℝ, y ≠ 0 → (2 * (-1 : ℝ) ^ n / y ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * P (l * y) =
        Polynomial.aeval x (Polynomial.euler n) := fun y hy ↦ by
      have hswap : (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * P (l * y)) =
          ∑ k ∈ Finset.range (n + 1), c k * y ^ k *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k := by
        simp only [P, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow]; ring
      have hsingle : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ n * (c k * y ^ k *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k)) =
          c n * y ^ n * (n.factorial : ℝ) := by
        have : ∀ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ n * (c k * y ^ k *
              ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k) =
            if k = n then c n * y ^ n * (n.factorial : ℝ) else 0 := fun k hk ↦ by
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hdiff : (-1 : ℝ) ^ n *
              ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k =
              if k = n then (n.factorial : ℝ) else 0 := by
            rw [Finset.mul_sum, ← sum_neg_one_pow_mul_choose_pow_eq n k hk_le]
            exact Finset.sum_congr rfl fun l hl ↦ by
              rw [neg_one_pow_sub_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]; ring
          rw [show (-1 : ℝ) ^ n * (c k * y ^ k * ∑ l ∈ Finset.range (n + 1),
                (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k) = c k * y ^ k * ((-1 : ℝ) ^ n *
                ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k) by ring,
            hdiff]
          split_ifs with hkn <;> simp [hkn]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']; simp
      have hlhs : (2 * (-1 : ℝ) ^ n / y ^ n) * ∑ k ∈ Finset.range (n + 1), c k * y ^ k *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k =
          (2 / y ^ n) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ n * (c k * y ^ k *
            ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (l : ℝ) ^ k) := by
        rw [Finset.mul_sum]; simp only [div_eq_mul_inv]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hswap, hlhs, hsingle]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), pow_ne_zero n hy]
      dsimp only [c]; ring_nf; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    obtain ⟨δ, hδ_pos, C, hC, hO⟩ := exp_sub_poly_isBigO n x
    have hy_main : Tendsto (fun y : ℝ ↦ (2 * (-1 : ℝ) ^ n / y ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * g (l * y))
        (𝓝[≠] 0) (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
      have hrem : Tendsto (fun y : ℝ ↦ (2 * (-1 : ℝ) ^ n / y ^ n) *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l * (g (l * y) - P (l * y)))
          (𝓝[≠] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        set M : ℝ := 2 * C * ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (l : ℝ) ^ (n + 1)
        have hM0 : 0 ≤ M := by positivity
        set η : ℝ := min (δ / (n + 1 : ℝ)) (ε / (M + 1))
        have hη : 0 < η := lt_min (div_pos hδ_pos (by positivity)) (div_pos hε (by linarith))
        rw [eventually_nhdsWithin_iff]; filter_upwards [Metric.ball_mem_nhds 0 hη] with y hy hy0
        have hy_abs : |y| < η := by simpa [Real.dist_eq] using hy
        have hle_bd : ∀ l ∈ Finset.range (n + 1), |g (l * y) - P (l * y)| ≤
            C * |(l : ℝ) * y| ^ (n + 1) := fun l hl ↦ hO (l * y) <| by
          have hl_le : (l : ℝ) ≤ (n + 1 : ℝ) := by
            exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans (Nat.le_succ n)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
          calc (l : ℝ) * |y| ≤ (n + 1 : ℝ) * (δ / (n + 1 : ℝ)) := mul_le_mul hl_le
                (hy_abs.le.trans (min_le_left _ _)) (abs_nonneg y) (by positivity)
            _ = δ := mul_div_cancel₀ _ (by positivity)
        have hnorm_sum : |(2 * (-1 : ℝ) ^ n / y ^ n) * ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * (-1 : ℝ) ^ l * (g (l * y) - P (l * y))| ≤ M * |y| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg zero_le_two, abs_pow, abs_neg, abs_one,
            one_pow, mul_one, abs_pow]
          have hsum_abs : |∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * (-1 : ℝ) ^ l * (g (l * y) - P (l * y))| ≤
              ∑ l ∈ Finset.range (n + 1),
                (n.choose l : ℝ) * (C * ((l : ℝ) ^ (n + 1) * |y| ^ (n + 1))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one,
                one_pow, mul_one]
              refine mul_le_mul_of_nonneg_left ((hle_bd l hl).trans_eq ?_) (Nat.cast_nonneg _)
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l), mul_pow])
          have hyn_pos : 0 < |y| ^ n := pow_pos (abs_pos.mpr hy0) n
          calc (2 / |y| ^ n) * |∑ l ∈ Finset.range (n + 1),
                (n.choose l : ℝ) * (-1 : ℝ) ^ l * (g (l * y) - P (l * y))|
              ≤ (2 / |y| ^ n) * ∑ l ∈ Finset.range (n + 1),
                  (n.choose l : ℝ) * (C * ((l : ℝ) ^ (n + 1) * |y| ^ (n + 1))) :=
                mul_le_mul_of_nonneg_left hsum_abs (by positivity)
            _ = M * |y| := by
                simp only [M, pow_succ]
                rw [show (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (C *
                      ((l : ℝ) ^ n * (l : ℝ) * (|y| ^ n * |y|)))) = (C * (|y| ^ n * |y|)) *
                    ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * ((l : ℝ) ^ n * (l : ℝ)) by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
                field_simp [hyn_pos.ne']
        rw [Real.dist_eq, sub_zero]
        calc |(2 * (-1 : ℝ) ^ n / y ^ n) * ∑ l ∈ Finset.range (n + 1),
              (n.choose l : ℝ) * (-1 : ℝ) ^ l * (g (l * y) - P (l * y))|
            ≤ (M + 1) * |y| :=
              hnorm_sum.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y))
          _ < (M + 1) * (ε / (M + 1)) :=
              mul_lt_mul_of_pos_left (hy_abs.trans_le (min_le_right _ _)) (by linarith)
          _ = ε := mul_div_cancel₀ _ (by linarith)
      have htot := hrem.add_const (Polynomial.aeval x (Polynomial.euler n)); rw [zero_add] at htot
      refine htot.congr' ?_; filter_upwards [eventually_mem_nhdsWithin] with y hy0
      rw [← hpoly_val y hy0, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hq_exp : Tendsto (fun q : ℝ ↦ (QAnalogue.qInt (q ^ β) 2 / 2) *
          (((α : ℝ) * Real.log q) / (Real.exp ((α : ℝ) * Real.log q) - 1)) ^ n)
        (𝓝[≠] 1) (𝓝 1) := by
      have hqint : Tendsto (fun q : ℝ ↦ QAnalogue.qInt (q ^ β) 2 / 2) (𝓝[≠] 1) (𝓝 1) := by
        have hc : ContinuousAt (fun q : ℝ ↦ ((1 + q ^ β) / 2 : ℝ)) 1 := by fun_prop
        simpa [QAnalogue.qInt_succ', QAnalogue.qInt_one_right] using
          hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
      have hsl_exp : Tendsto (fun y : ℝ ↦ y / (Real.exp y - 1)) (𝓝[≠] 0) (𝓝 1) := by
        have hd : Tendsto (slope Real.exp 0) (𝓝[≠] 0) (𝓝 1) := by
          simpa only [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope
        simpa only [inv_one] using (hd.inv₀ one_ne_zero).congr fun y ↦ by
          simp only [slope_def_field, Real.exp_zero, inv_div]; ring
      have hpow_exp : Tendsto (fun q : ℝ ↦
          (((α : ℝ) * Real.log q) / (Real.exp ((α : ℝ) * Real.log q) - 1)) ^ n)
          (𝓝[≠] 1) (𝓝 1) := by
        simpa only [Function.comp_def, one_pow] using (hsl_exp.comp hy_lim).pow n
      simpa only [mul_one] using hqint.mul hpow_exp
    have hprod := hq_exp.mul (hy_main.comp hy_lim); rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (Ioi_mem_nhds zero_lt_one)] with q ⟨hq1, hq0⟩
    have hlog_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
    have hy0 : (α : ℝ) * Real.log q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hα.ne') hlog_ne
    have hqα_ne : q ^ α ≠ 1 := fun h ↦ hy0 <| by
      simpa [Real.log_pow, Real.log_one] using congrArg Real.log h
    have hexp_ne : Real.exp ((α : ℝ) * Real.log q) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hy0 <| by
      simpa [Real.log_exp, Real.log_one] using congrArg Real.log h
    have hqα_exp : q ^ α = Real.exp ((α : ℝ) * Real.log q) := by
      rw [← Real.rpow_natCast q α, Real.rpow_def_of_pos hq0, mul_comm]
    dsimp only [Function.comp_def]
    set S : ℝ := ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (-1 : ℝ) ^ l *
      q ^ (((α * l : ℕ) : ℝ) * x) / (1 + q ^ (α * l))
    have hsum_q : (∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (-1 : ℝ) ^ l * g ((l : ℝ) * ((α : ℝ) * Real.log q))) = S := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 : Real.exp (x * ((l : ℝ) * ((α : ℝ) * Real.log q))) =
          q ^ (((α * l : ℕ) : ℝ) * x) := by
        rw [Real.rpow_def_of_pos hq0]; congr 1; push_cast; ring
      have h2 : Real.exp ((l : ℝ) * ((α : ℝ) * Real.log q)) = q ^ (α * l) := by
        rw [← Real.rpow_natCast q (α * l), Real.rpow_def_of_pos hq0]; congr 1; push_cast; ring
      simp only [g, h1, h2]; ring
    have h1q_pow : (1 - q ^ α) ^ n = (-1 : ℝ) ^ n * (Real.exp ((α : ℝ) * Real.log q) - 1) ^ n := by
      rw [hqα_exp,
        show 1 - Real.exp ((α : ℝ) * Real.log q) = -(Real.exp ((α : ℝ) * Real.log q) - 1) by ring,
        neg_eq_neg_one_mul, mul_pow]
    have hneg : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one hqα_ne β n x, hsum_q, h1q_pow]
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    have hy0_pow : ((α : ℝ) * Real.log q) ^ n ≠ 0 := pow_ne_zero n hy0
    change (QAnalogue.qInt (q ^ β) 2 / 2) *
          (((α : ℝ) * Real.log q) / (Real.exp ((α : ℝ) * Real.log q) - 1)) ^ n *
          (2 * (-1 : ℝ) ^ n / ((α : ℝ) * Real.log q) ^ n * S) =
        ((n + 1 : ℝ) * QAnalogue.qInt (q ^ β) 2 /
          ((-1 : ℝ) ^ n * (Real.exp ((α : ℝ) * Real.log q) - 1) ^ n) * S) / (n + 1 : ℝ)
    rw [div_pow]; field_simp [hn1_ne, hy0_pow, hexp_ne]; rw [hneg, mul_one]

/-- **$q \to 1^+$ negative-integer limit (Euler polynomial target)**. -/
theorem tendsto_qGenocchiZetaCont_neg_nat_one_euler {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    (x : ℝ) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaCont q α β x (-n : ℂ)) (𝓝[>] 1)
      (𝓝 (Polynomial.aeval (x : ℂ) (Polynomial.euler n))) := by
  have hreal := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_realModifiedQGenocchiPoly_one α β n x)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  rw [Function.comp_def, aeval_euler_ofReal] at hreal
  exact hreal.congr' (eventually_nhdsWithin_of_forall fun q hq ↦ by
    dsimp only; rw [qGenocchiZetaCont_neg_nat hq hα β x n]; push_cast; rfl)

/-- **$q \to 1^+$ negative-integer limit to Hurwitz--Euler zeta ($n \ge 1$)**. -/
theorem tendsto_qGenocchiZetaCont_neg_nat_one {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaCont q α β x (-n : ℂ)) (𝓝[>] 1)
      (𝓝 (hurwitzEulerZeta x (-n : ℂ))) := by
  rw [hurwitzEulerZeta_neg_nat hx hn]; exact tendsto_qGenocchiZetaCont_neg_nat_one_euler hα β x n

/-- **$q \to 1^+$ limit at $s = 0$**: $\xi^{(\alpha,\beta)}(0, x \mid q) \to 1$ as $q \to 1^+$. -/
theorem tendsto_qGenocchiZetaCont_zero_one {α : ℕ} (hα : 1 ≤ α) (β : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaCont q α β x 0) (𝓝[>] 1) (𝓝 1) := by
  simpa using tendsto_qGenocchiZetaCont_neg_nat_one_euler hα β x 0

/-- **$q \to 1^-$ negative-integer limit (Euler polynomial target)**. -/
theorem tendsto_qGenocchiZetaSub_neg_nat_one_euler {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    (x : ℝ) (n : ℕ) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaSub q α β x (-n : ℂ)) (𝓝[<] 1)
      (𝓝 (Polynomial.aeval (x : ℂ) (Polynomial.euler n))) := by
  have hreal := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_realModifiedQGenocchiPoly_one α β n x)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  rw [Function.comp_def, aeval_euler_ofReal] at hreal
  refine hreal.congr' ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  rw [qGenocchiZetaSub_neg_nat hq.1 hq.2 hα β x n]; push_cast; rfl

/-- **$q \to 1^-$ negative-integer limit to Hurwitz--Euler zeta ($n \ge 1$)**. -/
theorem tendsto_qGenocchiZetaSub_neg_nat_one {α : ℕ} (hα : 1 ≤ α) (β : ℕ)
    {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaSub q α β x (-n : ℂ)) (𝓝[<] 1)
      (𝓝 (hurwitzEulerZeta x (-n : ℂ))) := by
  rw [hurwitzEulerZeta_neg_nat hx hn]; exact tendsto_qGenocchiZetaSub_neg_nat_one_euler hα β x n

/-- **$q \to 1^-$ limit at $s = 0$**: $\xi^{(\alpha,\beta)}(0, x \mid q) \to 1$ as $q \to 1^-$. -/
theorem tendsto_qGenocchiZetaSub_zero_one {α : ℕ} (hα : 1 ≤ α) (β : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ qGenocchiZetaSub q α β x 0) (𝓝[<] 1) (𝓝 1) := by
  simpa using tendsto_qGenocchiZetaSub_neg_nat_one_euler hα β x 0

end HurwitzEulerBridge

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness in Regime A: $\xi^{(1,1)}(-1, 1 \mid 2) = 1 / 2 \neq 0$. -/
theorem qGenocchiZetaCont_two_one_one_one_neg_one :
    qGenocchiZetaCont 2 1 1 1 (-1 : ℂ) = 1 / 2 ∧ qGenocchiZetaCont 2 1 1 1 (-1 : ℂ) ≠ 0 := by
  have h := qGenocchiZetaCont_neg_nat one_lt_two (le_refl 1) 1 1 1
  rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one (by norm_num) 1 1 1, Finset.sum_range_succ,
    Finset.sum_range_one, QAnalogue.qInt_succ', QAnalogue.qInt_one_right] at h
  norm_num at h; exact ⟨h, by rw [h]; norm_num⟩

/-- Non-vacuity witness in Regime B: $\xi^{(1,1)}(-1, 1 \mid 1 / 2) = 1 / 2 \neq 0$. -/
theorem qGenocchiZetaSub_half_one_one_one_neg_one :
    qGenocchiZetaSub (1 / 2) 1 1 1 (-1 : ℂ) = 1 / 2 ∧
      qGenocchiZetaSub (1 / 2) 1 1 1 (-1 : ℂ) ≠ 0 := by
  have h := qGenocchiZetaSub_neg_nat (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 1) 1 1 1
  rw [realModifiedQGenocchiPoly_succ_of_pow_ne_one (by norm_num) 1 1 1, Finset.sum_range_succ,
    Finset.sum_range_one, QAnalogue.qInt_succ', QAnalogue.qInt_one_right] at h
  norm_num at h; exact ⟨h, by rw [h]; norm_num⟩

/-- Non-vacuity witness for `hurwitzEulerZeta`: $\zeta_E(-1, 1) = E_1(1) = 1 / 2 \neq 0$. -/
theorem hurwitzEulerZeta_one_neg_one :
    hurwitzEulerZeta 1 (-1 : ℂ) = 1 / 2 ∧ hurwitzEulerZeta 1 (-1 : ℂ) ≠ 0 := by
  have h := hurwitzEulerZeta_neg_nat zero_lt_one (le_refl 1)
  simp only [Polynomial.euler_one, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at h
  norm_num at h; exact ⟨h, by rw [h]; norm_num⟩

end Witnesses

end Papers.arxiv_1112_5902
