module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo, Xuecheng Pang, "A Non explicit
   counterexample to a problem of quasi-normality", arXiv:1111.0841 (v1),
   https://arxiv.org/abs/1111.0841. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_0841.HermiteConstruction

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Statement Discrepancies and Sharp Repairs for `arXiv:1111.0841`

This module formalizes the two compiled-source statement discrepancies in Section 3 of `main.tex`
(`arXiv:1111.0841v1`, 2011-11-03) and proves their sharp repairs on genuine `Polynomial ℂ` and
`Complex.exp` objects under standard Lean axioms:

1. **Positivity of `c_n = max_{z ∈ closedBall 0 2} |h_n''(z) / h_n(z)^3|` (`main.tex` line 462)**:
   the paper asserts `c_n > 0` for all `n ≥ 1`. At `n = 1`, `g_1(z) = z - 1` has only the single
   simple root `1` with `g_1''(1) = g_1'''(1) = g_1''''(1) = 0`, so the interpolation conditions
   force `p_1'(1) = p_1''(1) = p_1'''(1) = 0`. For any polynomial `p_1` of degree `≤ 4 * 1 - 1 = 3`
   satisfying those conditions (and in particular for `nevoPangP 1 = 0`), `p_1` is constant,
   `h_1(z) = (z - 1) * c` is affine, `h_1'' ≡ 0`, and `c_1 = 0`. Conversely, for every `n ≥ 2` and
   every polynomial `p_n` whose `h_n` has vanishing second, third, and fourth derivatives at all
   `n`-th roots of unity (in particular `nevoPangP n`), `h_n'' / h_n^3` extends holomorphically
   across the roots of unity to `nevoPangEntireQuot n p_n` and is bounded above on
   `closedBall 0 2`, while `h_n` vanishes at the two distinct points `1` and
   `exp (2 * π * I / n)` with `h_n(0) ≠ 0`, so `h_n` is not affine, `h_n''` is not identically
   zero, and `0 < c_n`.
2. **Coefficient of `g_n p_n' p_n^{(3)}` in the displayed formula for `h_n^{(4)}` (`main.tex`
   lines 437–442)**:
   the displayed formula prints `+ 2 g_n p_n' p_n^{(3)}` instead of `+ 4 g_n p_n' p_n^{(3)}`.
   On the canonical `n = 2` Hermite interpolant `nevoPangP 2` (explicitly identified with the
   degree-`6` polynomial `nevoPangPTwoExplicit`), we refute the printed identity both at `z = 2`
   and inside `ball 0 2` at `z = 3 / 2`, and prove that every polynomial `p_2` matching the `n = 2`
   first- and third-order jet values at `1` violates the printed `h_2^{(4)}` formula at some point
   of `ball 0 2`. Equation `(9)` (`main.tex` lines 444–448) evaluates at roots of `g_n`, where
   `g_n = 0`, so the misprinted term drops out there.

## Main declarations

* `Papers.arxiv_1111_0841.nevoPangConst_one_eq_zero_of_natDegree_le`,
  `Papers.arxiv_1111_0841.nevoPangConst_one_eq_zero`,
  `Papers.arxiv_1111_0841.nevoPangConst_pos_of_two_le`,
  `Papers.arxiv_1111_0841.nevoPangConst_nevoPangP_pos_of_two_le`: disproof of `0 < c_1` at
  `n = 1` and sharp repair `0 < c_n` for all `n ≥ 2`.
* `Papers.arxiv_1111_0841.nevoPangPTwoExplicit`,
  `Papers.arxiv_1111_0841.nevoPangP_two_eq`,
  `Papers.arxiv_1111_0841.nevoPangH_two_iteratedDeriv_four_ne_displayed`,
  `Papers.arxiv_1111_0841.nevoPangH_two_iteratedDeriv_four_ne_displayed_in_ball`,
  `Papers.arxiv_1111_0841.exists_nevoPangH_two_iteratedDeriv_four_ne_displayed`: explicit `n = 2`
  Hermite interpolant, concrete counterexamples at `z = 2` and `z = 3 / 2 ∈ Δ(0, 2)`, and general
  disproof on `Δ(0, 2)` for any qualifying `p_2`.

## Source correspondence

* `main.tex` (`arXiv:1111.0841v1`): Section 3, lines 437–462.
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Metric Polynomial
open scoped Topology Nat

section Erratum1

/-- At `n = 1`, for every polynomial `p : ℂ[X]` of degree `≤ 3` whose `h_1 = (z - 1) e^{p(z)}`
satisfies `h_1''(1) = h_1'''(1) = h_1''''(1) = 0`, `p` is constant (`derivative p = 0`),
`h_1''(z) = 0` for all `z : ℂ`, and `nevoPangConst 1 p = 0`. -/
theorem nevoPangConst_one_eq_zero_of_natDegree_le {p : ℂ[X]} (hdeg : p.natDegree ≤ 3)
    (hh2 : iteratedDeriv 2 (nevoPangH 1 p) 1 = 0)
    (hh3 : iteratedDeriv 3 (nevoPangH 1 p) 1 = 0)
    (hh4 : iteratedDeriv 4 (nevoPangH 1 p) 1 = 0) :
    derivative p = 0 ∧
      (∀ z : ℂ, iteratedDeriv 2 (nevoPangH 1 p) z = 0) ∧
      nevoPangConst 1 p = 0 := by
  have hg : Differentiable ℂ (fun z ↦ (nevoPangGPoly 1).eval z) := (nevoPangGPoly 1).differentiable
  have hp : Differentiable ℂ (fun z ↦ p.eval z) := p.differentiable
  have hg0 : (nevoPangGPoly 1).eval 1 = 0 := by simp [nevoPangGPoly_def]
  have hg1 : (derivative (nevoPangGPoly 1)).eval 1 = 1 := by simp [nevoPangGPoly_def]
  have hg2 : (derivative^[2] (nevoPangGPoly 1)).eval 1 = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hg3 : (derivative^[3] (nevoPangGPoly 1)).eval 1 = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hg4 : (derivative^[4] (nevoPangGPoly 1)).eval 1 = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hd1 : deriv (fun z ↦ (nevoPangGPoly 1).eval z) 1 = 1 := by
    rw [(nevoPangGPoly 1).deriv, hg1]
  have hd2 : iteratedDeriv 2 (fun z ↦ (nevoPangGPoly 1).eval z) 1 = 0 := by
    rw [congrFun ((nevoPangGPoly 1).iteratedDeriv 2) 1, hg2]
  have hd3 : iteratedDeriv 3 (fun z ↦ (nevoPangGPoly 1).eval z) 1 = 0 := by
    rw [congrFun ((nevoPangGPoly 1).iteratedDeriv 3) 1, hg3]
  have hd4 : iteratedDeriv 4 (fun z ↦ (nevoPangGPoly 1).eval z) 1 = 0 := by
    rw [congrFun ((nevoPangGPoly 1).iteratedDeriv 4) 1, hg4]
  have hexp : Complex.exp (p.eval 1) ≠ 0 := Complex.exp_ne_zero _
  rw [nevoPangH_eq_eval_mul_exp] at hh2 hh3 hh4
  have hp1 : deriv (fun z ↦ p.eval z) 1 = 0 := by
    rw [iteratedDeriv_two_mul_exp hg hp 1, hg0, hd1, hd2] at hh2
    have hmul : Complex.exp (p.eval 1) * (2 * deriv (fun z ↦ p.eval z) 1) = 0 := by
      simpa [mul_comm, mul_assoc] using hh2
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact (hexp h0).elim
    · exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
  have hp2 : iteratedDeriv 2 (fun z ↦ p.eval z) 1 = 0 := by
    rw [iteratedDeriv_three_mul_exp hg hp 1, hg0, hd1, hd2, hd3, hp1] at hh3
    have hmul : Complex.exp (p.eval 1) * (3 * iteratedDeriv 2 (fun z ↦ p.eval z) 1) = 0 := by
      simpa [mul_comm, mul_assoc] using hh3
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact (hexp h0).elim
    · exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hp3 : iteratedDeriv 3 (fun z ↦ p.eval z) 1 = 0 := by
    rw [iteratedDeriv_four_mul_exp hg hp 1, nevoPangRepairedDeriv4_def, hg0, hd1, hd2, hd3, hd4,
      hp1, hp2] at hh4
    have hmul : Complex.exp (p.eval 1) * (4 * iteratedDeriv 3 (fun z ↦ p.eval z) 1) = 0 := by
      simpa [mul_comm, mul_assoc] using hh4
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact (hexp h0).elim
    · exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hdp : derivative p = 0 := by
    by_contra hdp_ne
    have hm0 : (derivative p).IsRoot 1 := by
      simpa [IsRoot.def, Polynomial.deriv] using hp1
    have hm1 : (derivative (derivative p)).IsRoot 1 := by
      have h := hp2
      rw [congrFun (p.iteratedDeriv 2) 1] at h
      simpa [IsRoot.def, Function.iterate_succ_apply] using h
    have hm2 : (derivative^[2] (derivative p)).IsRoot 1 := by
      have h := hp3
      rw [congrFun (p.iteratedDeriv 3) 1] at h
      simpa [IsRoot.def, Function.iterate_succ_apply] using h
    have h3 : 2 < (derivative p).rootMultiplicity 1 := by
      refine lt_rootMultiplicity_of_isRoot_iterate_derivative hdp_ne fun m hm ↦ ?_
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · simpa using hm0
      · simpa using hm1
      · exact hm2
    have hpow : (derivative p).rootMultiplicity 1 ≤ (derivative p).natDegree := by
      have hle := Polynomial.card_roots' (derivative p)
      have hcnt : (derivative p).rootMultiplicity 1 ≤ Multiset.card (derivative p).roots := by
        rw [← count_roots]
        exact Multiset.count_le_card _ _
      exact hcnt.trans hle
    have hdeg_dp : (derivative p).natDegree ≤ 2 := (natDegree_derivative_le p).trans (by omega)
    omega
  have hconst_p : ∀ z : ℂ, p.eval z = p.eval 0 := by
    intro z
    have hdz : ∀ w : ℂ, deriv (fun u ↦ p.eval u) w = 0 := fun w ↦ by
      rw [p.deriv, hdp, eval_zero]
    exact is_const_of_deriv_eq_zero p.differentiable hdz z 0
  have hh2_all : ∀ z : ℂ, iteratedDeriv 2 (nevoPangH 1 p) z = 0 := by
    intro z
    have hfun : nevoPangH 1 p = fun w ↦ (w - 1) * Complex.exp (p.eval 0) := by
      ext w
      simp [nevoPangH_def, hconst_p w]
    rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv1 : deriv (fun w : ℂ ↦ (w - 1) * Complex.exp (p.eval 0)) =
        fun _ ↦ Complex.exp (p.eval 0) := by
      ext w
      rw [deriv_mul_const_field, deriv_sub_const, deriv_id'']
      ring
    rw [hderiv1, deriv_const]
  refine ⟨hdp, hh2_all, ?_⟩
  rw [nevoPangConst_def]
  have him : ((fun z ↦ ‖iteratedDeriv 2 (nevoPangH 1 p) z / nevoPangH 1 p z ^ 3‖) ''
      Metric.closedBall 0 2) = {0} := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, _, rfl⟩
      simp [hh2_all z]
    · rintro rfl
      exact ⟨0, by norm_num, by simp [hh2_all 0]⟩
  rw [him, csSup_singleton]

/-- At `n = 1`, `nevoPangConst 1 (nevoPangP 1) = 0`, showing that strict positivity
`0 < nevoPangConst n (nevoPangP n)` fails when `n = 1`. -/
theorem nevoPangConst_one_eq_zero : nevoPangConst 1 (nevoPangP 1) = 0 := by
  have hroots := nevoPangH_iteratedDeriv_roots_of_unity (n := 1) le_rfl (ζ := 1) (one_pow 1)
  have hdeg : (nevoPangP 1).natDegree ≤ 3 := by
    have := nevoPangP_natDegree_lt (n := 1) le_rfl
    omega
  exact (nevoPangConst_one_eq_zero_of_natDegree_le hdeg hroots.1 hroots.2.1 hroots.2.2).2.2

private lemma nevoPangH_iteratedDeriv_two_eq_poly (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    iteratedDeriv 2 (nevoPangH n p) z =
      (nevoPangDeriv2Poly n p).eval z * Complex.exp (p.eval z) := by
  have hg : Differentiable ℂ (fun w ↦ (nevoPangGPoly n).eval w) := (nevoPangGPoly n).differentiable
  have hp : Differentiable ℂ (fun w ↦ p.eval w) := p.differentiable
  rw [nevoPangH_eq_eval_mul_exp, iteratedDeriv_two_mul_exp hg hp z, nevoPangDeriv2Poly_def]
  have hd1 : deriv (fun w ↦ (nevoPangGPoly n).eval w) z =
      (derivative (nevoPangGPoly n)).eval z := (nevoPangGPoly n).deriv
  have hd2 : iteratedDeriv 2 (fun w ↦ (nevoPangGPoly n).eval w) z =
      (derivative^[2] (nevoPangGPoly n)).eval z :=
    congrFun ((nevoPangGPoly n).iteratedDeriv 2) z
  have hp1 : deriv (fun w ↦ p.eval w) z = (derivative p).eval z := p.deriv
  have hp2 : iteratedDeriv 2 (fun w ↦ p.eval w) z = (derivative^[2] p).eval z :=
    congrFun (p.iteratedDeriv 2) z
  rw [hd1, hd2, hp1, hp2]
  simp [eval_add, eval_mul, eval_pow, eval_ofNat]
  ring

private lemma nevoPangGPoly_pow_three_dvd_deriv2Poly {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hvan : ∀ ζ : ℂ, ζ ^ n = 1 →
      iteratedDeriv 2 (nevoPangH n p) ζ = 0 ∧
        iteratedDeriv 3 (nevoPangH n p) ζ = 0 ∧
        iteratedDeriv 4 (nevoPangH n p) ζ = 0) :
    (nevoPangGPoly n) ^ 3 ∣ nevoPangDeriv2Poly n p := by
  classical
  let P2 : ℂ[X] := nevoPangDeriv2Poly n p
  have hP2_fun :
      (fun z ↦ P2.eval z * Complex.exp (p.eval z)) = iteratedDeriv 2 (nevoPangH n p) := by
    ext z
    exact (nevoPangH_iteratedDeriv_two_eq_poly n p z).symm
  have hP2_van : ∀ ζ : ℂ, ζ ^ n = 1 →
      P2.eval ζ = 0 ∧ (derivative P2).eval ζ = 0 ∧ (derivative^[2] P2).eval ζ = 0 := by
    intro ζ hζ
    obtain ⟨h2, h3, h4⟩ := hvan ζ hζ
    have hP2d : Differentiable ℂ (fun z ↦ P2.eval z) := P2.differentiable
    have hpd : Differentiable ℂ (fun z ↦ p.eval z) := p.differentiable
    have hexp : Complex.exp (p.eval ζ) ≠ 0 := Complex.exp_ne_zero _
    have hp0 : P2.eval ζ = 0 := by
      rw [← hP2_fun] at h2
      exact (mul_eq_zero.mp h2).resolve_right hexp
    have hp1 : (derivative P2).eval ζ = 0 := by
      have hd1 : iteratedDeriv 1 (iteratedDeriv 2 (nevoPangH n p)) ζ = 0 := by
        rwa [iteratedDeriv_one, ← iteratedDeriv_succ]
      rw [← hP2_fun, iteratedDeriv_one_mul_exp hP2d hpd ζ, hp0, zero_mul, add_zero,
        P2.deriv] at hd1
      exact (mul_eq_zero.mp hd1).resolve_left hexp
    have hp2 : (derivative^[2] P2).eval ζ = 0 := by
      have hd2 : iteratedDeriv 2 (fun z ↦ P2.eval z * Complex.exp (p.eval z)) ζ = 0 := by
        have h34 : iteratedDeriv 4 (nevoPangH n p) ζ =
            deriv (deriv (iteratedDeriv 2 (nevoPangH n p))) ζ := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
            show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
        rw [hP2_fun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, ← h34]
        exact h4
      rw [iteratedDeriv_two_mul_exp hP2d hpd ζ, hp0, P2.deriv, hp1,
        congrFun (P2.iteratedDeriv 2) ζ] at hd2
      have hmul : Complex.exp (p.eval ζ) * (derivative^[2] P2).eval ζ = 0 := by
        simpa using hd2
      exact (mul_eq_zero.mp hmul).resolve_left hexp
    exact ⟨hp0, hp1, hp2⟩
  have hg_splits : (nevoPangGPoly n).Splits := IsAlgClosed.splits _
  have hg_monic : (nevoPangGPoly n).Monic := nevoPangGPoly_monic hn
  have hprod : ∏ μ ∈ (nevoPangGPoly n).roots.toFinset, (X - C μ) = nevoPangGPoly n := by
    conv_rhs => rw [hg_splits.eq_prod_roots_of_monic hg_monic]
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun μ hμ ↦ ?_
    have hrt : μ ^ n = 1 := by
      have hmem := (mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ)
      simpa [IsRoot.def, nevoPangGPoly_def, sub_eq_zero] using hmem
    rw [count_roots, nevoPangGPoly_rootMultiplicity_of_root hn hrt, pow_one]
  rw [← hprod, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow) fun μ hμ ↦ ?_
  have hrt : μ ^ n = 1 := by
    have hmem := (mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ)
    simpa [IsRoot.def, nevoPangGPoly_def, sub_eq_zero] using hmem
  obtain ⟨h0, h1, h2⟩ := hP2_van μ hrt
  rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
  intro i hi
  have hi_ne : (i ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfac := congrArg (fun r : ℂ[X] ↦ r.eval μ)
    (congrFun (factorial_smul_hasseDeriv (R := ℂ) i) P2)
  rw [LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast] at hfac
  have hdi : (derivative^[i] P2).eval μ = 0 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · exact h2
  rw [hdi] at hfac
  have hzero : (i ! : ℂ) * (hasseDeriv i (nevoPangDeriv2Poly n p)).eval μ = 0 := by
    simpa [P2] using hfac.symm
  exact (mul_eq_zero.mp hzero).resolve_left hi_ne

/-- Strict positivity `0 < nevoPangConst n p` for every `n ≥ 2` and every polynomial `p : ℂ[X]`
whose associated function `nevoPangH n p` has vanishing second, third, and fourth derivatives at
every `n`-th root of unity. -/
theorem nevoPangConst_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]}
    (hvan : ∀ ζ : ℂ, ζ ^ n = 1 →
      iteratedDeriv 2 (nevoPangH n p) ζ = 0 ∧
        iteratedDeriv 3 (nevoPangH n p) ζ = 0 ∧
        iteratedDeriv 4 (nevoPangH n p) ζ = 0) :
    0 < nevoPangConst n p := by
  have hn1 : 1 ≤ n := by omega
  have hg : Differentiable ℂ (fun z : ℂ ↦ z ^ n - 1) :=
    (differentiable_pow n).sub (differentiable_const 1)
  have hh : Differentiable ℂ (nevoPangH n p) := nevoPangH_differentiable n p
  have hh1 : Differentiable ℂ (deriv (nevoPangH n p)) := by
    simpa [iteratedDeriv_one] using hh.iteratedDeriv 1
  have hh2 : Differentiable ℂ (iteratedDeriv 2 (nevoPangH n p)) := hh.iteratedDeriv 2
  have h_not_zero : ∃ z₀ ∈ Metric.ball (0 : ℂ) 2, iteratedDeriv 2 (nevoPangH n p) z₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hev : iteratedDeriv 2 (nevoPangH n p) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) two_pos] with z hz
      exact hzero z hz
    have hh2_an : AnalyticOnNhd ℂ (iteratedDeriv 2 (nevoPangH n p)) Set.univ :=
      fun w _ ↦ hh2.analyticAt w
    have hall : ∀ z : ℂ, iteratedDeriv 2 (nevoPangH n p) z = 0 := fun z ↦
      hh2_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ 0) hev (Set.mem_univ z)
    have hderiv1_const : ∀ z : ℂ, deriv (nevoPangH n p) z = deriv (nevoPangH n p) 0 := by
      intro z
      have hdz : ∀ w : ℂ, deriv (deriv (nevoPangH n p)) w = 0 := fun w ↦ by
        simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using hall w
      exact is_const_of_deriv_eq_zero hh1 hdz z 0
    have haff : ∀ z : ℂ,
        nevoPangH n p z = nevoPangH n p 0 + z * deriv (nevoPangH n p) 0 := by
      intro z
      let f : ℂ → ℂ := fun w ↦ nevoPangH n p w - w * deriv (nevoPangH n p) 0
      have hf : Differentiable ℂ f := hh.sub (differentiable_id.mul_const _)
      have hfd : ∀ w : ℂ, deriv f w = 0 := by
        intro w
        have hs := ((hh w).hasDerivAt.sub
          ((hasDerivAt_id w).mul_const (deriv (nevoPangH n p) 0))).deriv
        dsimp only [f]
        have heq : (fun w ↦ nevoPangH n p w - w * deriv (nevoPangH n p) 0) =
            nevoPangH n p - fun y ↦ id y * deriv (nevoPangH n p) 0 := rfl
        rw [heq, hs, hderiv1_const w]
        ring
      have h0 := is_const_of_deriv_eq_zero hf hfd z 0
      simp only [f, zero_mul, sub_zero] at h0
      linear_combination h0
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hω_pow : ω ^ n = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * Real.pi * Complex.I / n) = 2 * Real.pi * Complex.I := by
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnk : (1 : ℂ) = k * n := by
        have hdiv : (2 * Real.pi * Complex.I / (n : ℂ)) / (2 * Real.pi * Complex.I) =
            ((k : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) :=
          congrArg (· / (2 * Real.pi * Complex.I)) hk
        have hinv : (n : ℂ)⁻¹ = k := by
          calc (n : ℂ)⁻¹ = (2 * Real.pi * Complex.I / (n : ℂ)) / (2 * Real.pi * Complex.I) := by
                field_simp [h2piI, hn0]
            _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi * Complex.I) := hdiv
            _ = k := by field_simp [h2piI]
        have hmul : (n : ℂ)⁻¹ * n = k * n := congrArg (· * (n : ℂ)) hinv
        simpa [hn0] using hmul
      have hnkZ : (1 : ℤ) = k * n := by exact_mod_cast hnk
      have hk_pos : 0 < k := by nlinarith
      have hge2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hH1 : nevoPangH n p 1 = 0 := by simp [nevoPangH_def]
    have hHω : nevoPangH n p ω = 0 := by simp [nevoPangH_def, hω_pow]
    have h0_ne : nevoPangH n p 0 ≠ 0 := by
      simp [nevoPangH_def, show n ≠ 0 by omega, Complex.exp_ne_zero]
    have hA1 := haff 1
    have hAω := haff ω
    rw [hH1, one_mul] at hA1
    rw [hHω] at hAω
    have hdiff : (1 - ω) * deriv (nevoPangH n p) 0 = 0 := by
      linear_combination hAω - hA1
    have hderiv0 : deriv (nevoPangH n p) 0 = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hω_ne_one.symm)
    rw [hderiv0, add_zero] at hA1
    exact h0_ne hA1.symm
  obtain ⟨z₀, hz₀_ball, hz₀_ne⟩ := h_not_zero
  have hev_ne : ∀ᶠ z in 𝓝 z₀, iteratedDeriv 2 (nevoPangH n p) z ≠ 0 :=
    hh2.continuous.continuousAt.eventually_ne hz₀_ne
  have hball_nhds : Metric.ball (0 : ℂ) 2 ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds hz₀_ball
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ n - 1) Set.univ := fun w _ ↦ hg.analyticAt w
  have hg_ne0 : (fun z : ℂ ↦ z ^ n - 1) 0 ≠ 0 := by simp [show n ≠ 0 by omega]
  have hpunc : ∀ᶠ z in 𝓝[≠] z₀, z ^ n - 1 ≠ 0 := by
    rcases (hg.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with hloc | hloc
    · have hall0 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ z₀) hloc
      exact (hg_ne0 (hall0 (Set.mem_univ 0))).elim
    · exact hloc
  have hboth : ∀ᶠ z in 𝓝[≠] z₀,
      iteratedDeriv 2 (nevoPangH n p) z ≠ 0 ∧ z ^ n - 1 ≠ 0 ∧
        z ∈ Metric.ball (0 : ℂ) 2 :=
    (hev_ne.filter_mono nhdsWithin_le_nhds).and
      (hpunc.and (nhdsWithin_le_nhds hball_nhds))
  obtain ⟨z₁, hz₁_ne2, hz₁_g, hz₁_ball⟩ := hboth.exists
  have hz₁_H : nevoPangH n p z₁ ≠ 0 := by
    rw [nevoPangH_def]
    exact mul_ne_zero hz₁_g (Complex.exp_ne_zero _)
  have hterm_pos : 0 < ‖iteratedDeriv 2 (nevoPangH n p) z₁ / nevoPangH n p z₁ ^ 3‖ :=
    norm_pos_iff.mpr (div_ne_zero hz₁_ne2 (pow_ne_zero 3 hz₁_H))
  have hdvd : (nevoPangGPoly n) ^ 3 ∣ nevoPangDeriv2Poly n p :=
    nevoPangGPoly_pow_three_dvd_deriv2Poly hn1 hvan
  have hmod : nevoPangDeriv2Poly n p =
      (nevoPangGPoly n ^ 3) * (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)) := by
    have hdiv := modByMonic_add_div (nevoPangDeriv2Poly n p) (nevoPangGPoly n ^ 3)
    have hm0 : nevoPangDeriv2Poly n p %ₘ (nevoPangGPoly n ^ 3) = 0 :=
      (modByMonic_eq_zero_iff_dvd ((nevoPangGPoly_monic hn1).pow 3)).mpr hdvd
    rw [hm0, zero_add] at hdiv
    exact hdiv.symm
  have hbound : ∀ z : ℂ,
      ‖iteratedDeriv 2 (nevoPangH n p) z / nevoPangH n p z ^ 3‖ ≤ ‖nevoPangEntireQuot n p z‖ := by
    intro z
    by_cases hz : z ^ n - 1 = 0
    · simp [nevoPangH_def, hz]
    · have hpow_ne : (z ^ n - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hz
      have hexp_ne : Complex.exp (p.eval z) ^ 3 ≠ 0 := pow_ne_zero 3 (Complex.exp_ne_zero _)
      have heq : iteratedDeriv 2 (nevoPangH n p) z / nevoPangH n p z ^ 3 =
          nevoPangEntireQuot n p z := by
        rw [nevoPangH_iteratedDeriv_two_eq_poly, hmod, eval_mul, eval_pow, nevoPangH_def, mul_pow,
          nevoPangEntireQuot_def, ← nevoPangG_eq_eval, nevoPangG_def]
        have hexp_eq : Complex.exp (p.eval z) / Complex.exp (p.eval z) ^ 3 =
            Complex.exp (-2 * p.eval z) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_sub]
          congr 1
          ring
        calc ((z ^ n - 1) ^ 3 *
                (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).eval z *
                Complex.exp (p.eval z)) /
              ((z ^ n - 1) ^ 3 * Complex.exp (p.eval z) ^ 3)
            = (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).eval z *
                (Complex.exp (p.eval z) / Complex.exp (p.eval z) ^ 3) := by
              field_simp [hpow_ne, hexp_ne]
          _ = (nevoPangDeriv2Poly n p /ₘ (nevoPangGPoly n ^ 3)).eval z *
                Complex.exp (-2 * p.eval z) := by rw [hexp_eq]
      rw [heq]
  have hcont_entire : Continuous (fun z : ℂ ↦ ‖nevoPangEntireQuot n p z‖) :=
    (nevoPangEntireQuot_differentiable n p).continuous.norm
  have hbdd_entire : BddAbove ((fun z ↦ ‖nevoPangEntireQuot n p z‖) '' Metric.closedBall 0 2) :=
    (isCompact_closedBall (0 : ℂ) 2).bddAbove_image hcont_entire.continuousOn
  have hbdd : BddAbove ((fun z ↦ ‖iteratedDeriv 2 (nevoPangH n p) z / nevoPangH n p z ^ 3‖) ''
      Metric.closedBall 0 2) := by
    obtain ⟨M, hM⟩ := hbdd_entire
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hbound z).trans (hM ⟨z, hz, rfl⟩)
  have hle : ‖iteratedDeriv 2 (nevoPangH n p) z₁ / nevoPangH n p z₁ ^ 3‖ ≤ nevoPangConst n p := by
    rw [nevoPangConst_def]
    exact le_csSup hbdd ⟨z₁, Metric.ball_subset_closedBall hz₁_ball, rfl⟩
  exact hterm_pos.trans_le hle

/-- Specialization of `nevoPangConst_pos_of_two_le` to the canonical Hermite interpolant
`nevoPangP n` for every `n ≥ 2`. -/
theorem nevoPangConst_nevoPangP_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < nevoPangConst n (nevoPangP n) :=
  nevoPangConst_pos_of_two_le hn fun _ hζ ↦
    nevoPangH_iteratedDeriv_roots_of_unity (by omega) hζ

end Erratum1

section Erratum2

/-- Explicit degree-`6` polynomial coinciding with `nevoPangP 2`:
$-\frac{1}{4}(X^2 - 1) + \frac{3}{32}(X^2 - 1)^2 - \frac{5}{96}(X^2 - 1)^3$. -/
noncomputable def nevoPangPTwoExplicit : ℂ[X] :=
  C (-1 / 4 : ℂ) * (X ^ 2 - 1) + C (3 / 32 : ℂ) * (X ^ 2 - 1) ^ 2 -
    C (5 / 96 : ℂ) * (X ^ 2 - 1) ^ 3

/-- Definitional unfolding of `nevoPangPTwoExplicit`. -/
theorem nevoPangPTwoExplicit_def :
    nevoPangPTwoExplicit =
      C (-1 / 4 : ℂ) * (X ^ 2 - 1) + C (3 / 32 : ℂ) * (X ^ 2 - 1) ^ 2 -
        C (5 / 96 : ℂ) * (X ^ 2 - 1) ^ 3 := by rfl

private lemma nevoPangPTwoExplicit_expanded :
    nevoPangPTwoExplicit =
      C (-5 / 96 : ℂ) * X ^ 6 + C (1 / 4 : ℂ) * X ^ 4 +
        C (-19 / 32 : ℂ) * X ^ 2 + C (19 / 48 : ℂ) := by
  rw [nevoPangPTwoExplicit_def]
  apply Polynomial.funext
  intro z
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
  ring

private lemma nevoPangPTwoExplicit_deriv1 :
    derivative nevoPangPTwoExplicit =
      C (-5 / 16 : ℂ) * X ^ 5 + X ^ 3 + C (-19 / 16 : ℂ) * X := by
  rw [nevoPangPTwoExplicit_expanded]
  apply Polynomial.funext
  intro z
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
  ring

private lemma nevoPangPTwoExplicit_deriv2 :
    derivative^[2] nevoPangPTwoExplicit =
      C (-25 / 16 : ℂ) * X ^ 4 + C 3 * X ^ 2 + C (-19 / 16 : ℂ) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, nevoPangPTwoExplicit_deriv1]
  apply Polynomial.funext
  intro z
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, derivative_X, mul_one, Nat.cast_ofNat, eval_add, eval_mul, eval_C,
    eval_pow, eval_X]
  ring

private lemma nevoPangPTwoExplicit_deriv3 :
    derivative^[3] nevoPangPTwoExplicit = C (-25 / 4 : ℂ) * X ^ 3 + C 6 * X := by
  rw [Function.iterate_succ_apply', nevoPangPTwoExplicit_deriv2]
  apply Polynomial.funext
  intro z
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X_pow, Nat.cast_ofNat, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
  ring

private lemma nevoPangJet_two_at_pm_one {ζ : ℂ} (hζ : ζ = 1 ∨ ζ = -1) :
    nevoPangJet 2 ζ 1 = -ζ / 2 ∧
      nevoPangJet 2 ζ 2 = 1 / 4 ∧
      nevoPangJet 2 ζ 3 = -ζ / 4 := by
  have hg1 : (derivative (nevoPangGPoly 2)).eval ζ = 2 * ζ := by
    rw [nevoPangGPoly_def, derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    norm_num
  have hg2 : (derivative^[2] (nevoPangGPoly 2)).eval ζ = 2 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, nevoPangGPoly_def, derivative_sub,
      derivative_one, sub_zero, derivative_X_pow, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_pow]
    simp
  have hg3 : (derivative^[3] (nevoPangGPoly 2)).eval ζ = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  have hg4 : (derivative^[4] (nevoPangGPoly 2)).eval ζ = 0 := by
    simp [nevoPangGPoly_def, Function.iterate_succ_apply]
  rcases hζ with rfl | rfl
  · have h1 : nevoPangJet 2 1 1 = -1 / 2 := by rw [nevoPangJet_one, hg1, hg2]; norm_num
    have h2 : nevoPangJet 2 1 2 = 1 / 4 := by rw [nevoPangJet_two, hg1, hg2, hg3, h1]; norm_num
    have h3 : nevoPangJet 2 1 3 = -1 / 4 := by
      rw [nevoPangJet_three, hg1, hg2, hg3, hg4, h1, h2]; norm_num
    exact ⟨by simpa using h1, h2, by simpa using h3⟩
  · have h1 : nevoPangJet 2 (-1) 1 = 1 / 2 := by rw [nevoPangJet_one, hg1, hg2]; norm_num
    have h2 : nevoPangJet 2 (-1) 2 = 1 / 4 := by rw [nevoPangJet_two, hg1, hg2, hg3, h1]; norm_num
    have h3 : nevoPangJet 2 (-1) 3 = 1 / 4 := by
      rw [nevoPangJet_three, hg1, hg2, hg3, hg4, h1, h2]; norm_num
    exact ⟨by norm_num [h1], h2, by norm_num [h3]⟩

/-- Identification of the `n = 2` Hermite interpolant `nevoPangP 2` with the explicit degree-`6`
polynomial `nevoPangPTwoExplicit`. -/
theorem nevoPangP_two_eq : nevoPangP 2 = nevoPangPTwoExplicit := by
  rw [nevoPangP_def]
  refine (PaperLib.Polynomial.eq_hermiteInterpolant_of_degree_lt
    (nevoPangGPoly_pow_four_monic (by omega)) (IsAlgClosed.splits _) ?_ ?_).symm
  · have hdeg6 : nevoPangPTwoExplicit.natDegree ≤ 6 := by
      rw [nevoPangPTwoExplicit_expanded]
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · exact (natDegree_C_mul_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    have hne : nevoPangPTwoExplicit ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : ℂ[X] ↦ (derivative q).eval 1) h0
      rw [nevoPangPTwoExplicit_deriv1, map_zero, eval_zero] at h1
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h1
      norm_num at h1
    rw [degree_eq_natDegree hne,
      degree_eq_natDegree (nevoPangGPoly_pow_four_monic (by omega)).ne_zero,
      nevoPangGPoly_pow_four_natDegree 2, Nat.cast_lt]
    omega
  · intro μ j hj
    have hrt : ((nevoPangGPoly 2) ^ 4).IsRoot μ :=
      (rootMultiplicity_pos (nevoPangGPoly_pow_four_monic (by omega)).ne_zero).mp
        ((Nat.zero_le j).trans_lt hj)
    have hμ2 : μ ^ 2 = 1 := by
      simpa [IsRoot.def, nevoPangGPoly_def, sub_eq_zero] using hrt
    have hμ : μ = 1 ∨ μ = -1 := sq_eq_one_iff.mp hμ2
    rw [nevoPangGPoly_pow_four_rootMultiplicity (by omega) hμ2] at hj
    have hjet := nevoPangJet_two_at_pm_one hμ
    rcases hμ with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [Function.iterate_zero_apply, nevoPangPTwoExplicit_expanded]; norm_num
    · rw [Function.iterate_one, nevoPangPTwoExplicit_deriv1]; norm_num [hjet.1]
    · rw [nevoPangPTwoExplicit_deriv2]; norm_num [hjet.2.1]
    · rw [nevoPangPTwoExplicit_deriv3]; norm_num [hjet.2.2]
    · rw [Function.iterate_zero_apply, nevoPangPTwoExplicit_expanded]; norm_num
    · rw [Function.iterate_one, nevoPangPTwoExplicit_deriv1]; norm_num [hjet.1]
    · rw [nevoPangPTwoExplicit_deriv2]; norm_num [hjet.2.1]
    · rw [nevoPangPTwoExplicit_deriv3]; norm_num [hjet.2.2]

/-- Concrete `n = 2` witness at `z = 2`: the true fourth derivative
`iteratedDeriv 4 (nevoPangH 2 (nevoPangP 2)) 2` differs from `nevoPangDisplayedDeriv4` at `z = 2`
by `1995 / 2 * exp ((nevoPangP 2).eval 2) ≠ 0`. -/
theorem nevoPangH_two_iteratedDeriv_four_ne_displayed :
    iteratedDeriv 4 (nevoPangH 2 (nevoPangP 2)) 2 ≠
      nevoPangDisplayedDeriv4 (nevoPangG 2) (fun w ↦ (nevoPangP 2).eval w) 2 := by
  have hg : Differentiable ℂ (nevoPangG 2) := nevoPangG_differentiable 2
  have hp : Differentiable ℂ (fun w ↦ (nevoPangP 2).eval w) := (nevoPangP 2).differentiable
  have heq : nevoPangH 2 (nevoPangP 2) =
      fun w ↦ nevoPangG 2 w * Complex.exp ((nevoPangP 2).eval w) :=
    nevoPangH_eq_nevoPangG_mul_exp 2 (nevoPangP 2)
  intro hcontra
  have hsub := iteratedDeriv_four_mul_exp_sub_displayed hg hp 2
  rw [← heq, hcontra, sub_self] at hsub
  have hg2 : nevoPangG 2 2 = 3 := by rw [nevoPangG_def]; norm_num
  have hp1 : deriv (fun w ↦ (nevoPangP 2).eval w) 2 = -35 / 8 := by
    rw [(nevoPangP 2).deriv, nevoPangP_two_eq, nevoPangPTwoExplicit_deriv1]; norm_num
  have hp3 : iteratedDeriv 3 (fun w ↦ (nevoPangP 2).eval w) 2 = -38 := by
    rw [congrFun ((nevoPangP 2).iteratedDeriv 3) 2, nevoPangP_two_eq, nevoPangPTwoExplicit_deriv3]
    norm_num
  rw [hg2, hp1, hp3] at hsub
  have hnz : (2 * Complex.exp ((nevoPangP 2).eval 2) * 3 * (-35 / 8) * (-38) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
      (by norm_num)) (by norm_num)) (by norm_num)
  exact hnz hsub.symm

/-- Concrete `n = 2` witness inside `Metric.ball (0 : ℂ) 2`: at `z = 3 / 2`, the true fourth
derivative of `nevoPangH 2 (nevoPangP 2)` differs from `nevoPangDisplayedDeriv4` by
`772065 / 32768 * exp ((nevoPangP 2).eval (3 / 2)) ≠ 0`. -/
theorem nevoPangH_two_iteratedDeriv_four_ne_displayed_in_ball :
    (3 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 2 ∧
      iteratedDeriv 4 (nevoPangH 2 (nevoPangP 2)) (3 / 2) ≠
        nevoPangDisplayedDeriv4 (nevoPangG 2) (fun w ↦ (nevoPangP 2).eval w) (3 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    norm_num
  · have hg : Differentiable ℂ (nevoPangG 2) := nevoPangG_differentiable 2
    have hp : Differentiable ℂ (fun w ↦ (nevoPangP 2).eval w) := (nevoPangP 2).differentiable
    have heq : nevoPangH 2 (nevoPangP 2) =
        fun w ↦ nevoPangG 2 w * Complex.exp ((nevoPangP 2).eval w) :=
      nevoPangH_eq_nevoPangG_mul_exp 2 (nevoPangP 2)
    intro hcontra
    have hsub := iteratedDeriv_four_mul_exp_sub_displayed hg hp (3 / 2)
    rw [← heq, hcontra, sub_self] at hsub
    have hg2 : nevoPangG 2 (3 / 2) = 5 / 4 := by rw [nevoPangG_def]; norm_num
    have hp1 : deriv (fun w ↦ (nevoPangP 2).eval w) (3 / 2) = -399 / 512 := by
      rw [(nevoPangP 2).deriv, nevoPangP_two_eq, nevoPangPTwoExplicit_deriv1]; norm_num
    have hp3 : iteratedDeriv 3 (fun w ↦ (nevoPangP 2).eval w) (3 / 2) = -387 / 32 := by
      rw [congrFun ((nevoPangP 2).iteratedDeriv 3) (3 / 2), nevoPangP_two_eq,
        nevoPangPTwoExplicit_deriv3]
      norm_num
    rw [hg2, hp1, hp3] at hsub
    have hnz : (2 * Complex.exp ((nevoPangP 2).eval (3 / 2)) * (5 / 4) * (-399 / 512) *
        (-387 / 32) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
        (by norm_num)) (by norm_num)) (by norm_num)
    exact hnz hsub.symm

/-- General disproof at `n = 2`: for every polynomial `p : ℂ[X]` whose first and third derivatives
at `1` match `nevoPangJet 2 1 1` and `nevoPangJet 2 1 3`, there exists `z ∈ Metric.ball (0 : ℂ) 2`
where `iteratedDeriv 4 (nevoPangH 2 p) z` differs from
`nevoPangDisplayedDeriv4 (nevoPangG 2) (fun w ↦ p.eval w) z`. -/
theorem exists_nevoPangH_two_iteratedDeriv_four_ne_displayed {p : ℂ[X]}
    (hp1 : deriv (fun w ↦ p.eval w) 1 = nevoPangJet 2 1 1)
    (hp3 : iteratedDeriv 3 (fun w ↦ p.eval w) 1 = nevoPangJet 2 1 3) :
    ∃ z ∈ Metric.ball (0 : ℂ) 2,
      iteratedDeriv 4 (nevoPangH 2 p) z ≠
        nevoPangDisplayedDeriv4 (nevoPangG 2) (fun w ↦ p.eval w) z := by
  have hjet := nevoPangJet_two_at_pm_one (ζ := 1) (Or.inl rfl)
  have hdp1_ne : derivative p ≠ 0 := by
    intro h0
    have h1 := hp1
    rw [p.deriv, h0, eval_zero, hjet.1] at h1
    norm_num at h1
  have hdp3_ne : derivative^[3] p ≠ 0 := by
    intro h0
    have h3 := hp3
    rw [congrFun (p.iteratedDeriv 3) 1, h0, eval_zero, hjet.2.2] at h3
    norm_num at h3
  have hg_ne : nevoPangGPoly 2 ≠ 0 := (nevoPangGPoly_monic (by omega)).ne_zero
  let Q : ℂ[X] := nevoPangGPoly 2 * derivative p * derivative^[3] p
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero hg_ne hdp1_ne) hdp3_ne
  let u : ℕ → ℂ := fun k ↦ 1 / ((k : ℂ) + 1)
  have hu_inj : Function.Injective u := by
    intro a b hab
    have hinv := congrArg (· ⁻¹) hab
    simp only [u, one_div, inv_inv] at hinv
    have hnat : (a : ℂ) = b := by linear_combination hinv
    exact_mod_cast hnat
  have hnot_all : ¬ ∀ k : ℕ, u k ∈ Q.roots.toFinset := by
    intro hall
    let t : Finset ℂ := Q.roots.toFinset
    let f : Fin (t.card + 1) → t := fun k ↦ ⟨u k.1, hall k.1⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (hu_inj (congrArg Subtype.val hab))
    have hle := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  have h_ex : ∃ k : ℕ, u k ∉ Q.roots.toFinset := by
    by_contra hnone
    push Not at hnone
    exact hnot_all hnone
  obtain ⟨k, hk⟩ := h_ex
  have hk_ball : u k ∈ Metric.ball (0 : ℂ) 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnorm : ‖u k‖ = ((k : ℝ) + 1)⁻¹ := by
      simp only [u, one_div, norm_inv]
      congr 1
      norm_cast
    rw [hnorm]
    exact (inv_le_one_of_one_le₀ hk_ge).trans_lt one_lt_two
  have hQ_eval : Q.eval (u k) ≠ 0 := by
    intro h0
    exact hk (Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr h0))
  refine ⟨u k, hk_ball, ?_⟩
  have hg_diff : Differentiable ℂ (nevoPangG 2) := nevoPangG_differentiable 2
  have hp_diff : Differentiable ℂ (fun w ↦ p.eval w) := p.differentiable
  have heq : nevoPangH 2 p = fun w ↦ nevoPangG 2 w * Complex.exp (p.eval w) :=
    nevoPangH_eq_nevoPangG_mul_exp 2 p
  intro hcontra
  have hsub := iteratedDeriv_four_mul_exp_sub_displayed hg_diff hp_diff (u k)
  rw [← heq, hcontra, sub_self] at hsub
  have hprod :
      2 * Complex.exp (p.eval (u k)) * nevoPangG 2 (u k) *
          deriv (fun w ↦ p.eval w) (u k) * iteratedDeriv 3 (fun w ↦ p.eval w) (u k) =
        2 * Complex.exp (p.eval (u k)) * Q.eval (u k) := by
    rw [nevoPangG_eq_eval, p.deriv, congrFun (p.iteratedDeriv 3) (u k)]
    simp only [Q, eval_mul]
    ring
  rw [hprod] at hsub
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hQ_eval hsub.symm

end Erratum2

end Papers.arxiv_1111_0841
