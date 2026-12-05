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

public import PaperLib.Analysis.Complex.MeromorphicNormal.QuasiNormal
public import Papers.arxiv_1111_0841.HermiteConstruction

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Entire Quotient Bounds and Exhaustion Scaling (`arXiv:1111.0841`)

This module establishes the removable-singularity quotient bounds, compact exhaustion sets,
scaling constants, and uniform second-derivative inequality from Section 3 of `main.tex`
(`arXiv:1111.0841v1`, 2011-11-03) under standard Lean axioms:

1. For every $n \ge 1$, the quotient $h_n''(z) / h_n(z)^3$ for $h_n = \mathrm{nevoPangH}\,n\,p_n$
   agrees away from the $n$-th roots of unity with the entire function
   `nevoPangEntireQuot n (nevoPangP n)` and attains a finite supremum
   $c_n = \mathrm{nevoPangConst}\,n\,(\mathrm{nevoPangP}\,n) \ge 0$ on $\overline{\Delta}(0, 2)$
   coinciding with `nevoPangEntireConst n (nevoPangP n)`.
2. Using the compact exhaustion sets
   $L_n = \{z \in \mathbb{C} : \|z\| \le n + 2,\ (n + 2)^{-1} \le |\|z\| - 1|\}$
   (`nevoPangExhaustionSet n`) of $\mathbb{C} \setminus \partial\Delta$ and the positive minimum
   modulus `nevoPangMinModulus n` of $h_n$ on $L_n$, we define explicit positive scaling constants
   $a_n$ (`nevoPangScale n`), rescaled entire functions $f_n = a_n h_n$ (`nevoPangF n`), and the
   sphere-valued family `nevoPangFamily`.
3. For every $n \ge 1$ and every $z \in \overline{\Delta}(0, 2)$ (in particular $z \in \Delta(0,
   2)$), both $|f_n''(z) / f_n(z)^3| \le 1$ and $|f_n''(z)| / (1 + |f_n(z)|^3) \le 1$.

## Main declarations

* `Papers.arxiv_1111_0841.iteratedDeriv_two_nevoPangH_div_pow_three_eq`,
  `Papers.arxiv_1111_0841.norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_entireQuot`,
  `Papers.arxiv_1111_0841.norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_const`,
  `Papers.arxiv_1111_0841.norm_nevoPangEntireQuot_le_const`,
  `Papers.arxiv_1111_0841.nevoPangConst_eq_nevoPangEntireConst`: removable-singularity quotient
  identity across roots of unity and supremum comparison on $\overline{\Delta}(0, 2)$.
* `Papers.arxiv_1111_0841.nevoPangExhaustionSet`,
  `Papers.arxiv_1111_0841.nevoPangMinModulus`, `Papers.arxiv_1111_0841.nevoPangScale`,
  `Papers.arxiv_1111_0841.nevoPangF`, `Papers.arxiv_1111_0841.nevoPangFamily`: exhaustion sets
  $L_n$, minimum moduli, scaling constants $a_n$, entire functions $f_n = a_n h_n$, and associated
  family in `Set (ℂ → OnePoint ℂ)`.
* `Papers.arxiv_1111_0841.norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one`,
  `Papers.arxiv_1111_0841.norm_iteratedDeriv_two_nevoPangF_div_one_add_pow_three_le_one`: uniform
  bounds $|f_n''(z) / f_n(z)^3| \le 1$ and $|f_n''(z)| / (1 + |f_n(z)|^3) \le 1$ on
  $\overline{\Delta}(0, 2)$ for all $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:1111.0841v1`): Section 3, lines 458–476.

## Formalization notes

* At `n = 1`, `nevoPangConst 1 (nevoPangP 1) = 0` rather than `> 0` (`main.tex` line 462; see
  `Papers.arxiv_1111_0841.Errata`). Because $0 / a_1^2 \le 1$ still holds for every $a_1 \ge 1$,
  the `1`-indexed sequence $\{f_n\}_{n=1}^\infty$ satisfies $|f_n''(z)| / (1 + |f_n(z)|^3) \le 1$
  on $\Delta(0, 2)$ for every $n \ge 1$ without requiring an index shift to $n \ge 2$.
-/

public section

namespace Papers.arxiv_1111_0841

open Complex Filter Function Metric OnePoint Polynomial Set
open scoped Manifold Topology

section EntireQuotientBounds

/-- Zero locus of `nevoPangH n p`: `h_n(z) = 0` if and only if `z ^ n = 1`. -/
@[simp, grind =]
theorem nevoPangH_eq_zero_iff {n : ℕ} {p : ℂ[X]} {z : ℂ} :
    nevoPangH n p z = 0 ↔ z ^ n = 1 := by
  rw [nevoPangH_def, mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (Complex.exp_ne_zero _), Or.inl⟩

private lemma iteratedDeriv_two_nevoPangH_eq_eval_mul_exp (n : ℕ) (p : ℂ[X]) (z : ℂ) :
    iteratedDeriv 2 (nevoPangH n p) z =
      (nevoPangDeriv2Poly n p).eval z * Complex.exp (p.eval z) := by
  have hg : Differentiable ℂ (fun w ↦ (nevoPangGPoly n).eval w) :=
    (nevoPangGPoly n).differentiable
  have hp : Differentiable ℂ (fun w ↦ p.eval w) := p.differentiable
  rw [nevoPangH_eq_eval_mul_exp, iteratedDeriv_two_mul_exp hg hp z, nevoPangDeriv2Poly_def,
    (nevoPangGPoly n).deriv, congrFun ((nevoPangGPoly n).iteratedDeriv 2) z, p.deriv,
    congrFun (p.iteratedDeriv 2) z]
  simp only [eval_add, eval_mul, eval_pow, eval_ofNat]
  ring

private lemma nevoPangGPoly_pow_three_dvd_nevoPangDeriv2Poly {n : ℕ} (hn : 1 ≤ n) :
    (nevoPangGPoly n) ^ 3 ∣ nevoPangDeriv2Poly n (nevoPangP n) := by
  classical
  let p : ℂ[X] := nevoPangP n
  let P₂ : ℂ[X] := nevoPangDeriv2Poly n p
  rcases eq_or_ne P₂ 0 with hP0 | hP_ne
  · dsimp only [P₂, p] at hP0
    rw [hP0]
    exact dvd_zero _
  have hP₂_fun : iteratedDeriv 2 (nevoPangH n p) =
      fun z ↦ P₂.eval z * Complex.exp (p.eval z) :=
    funext fun z ↦ iteratedDeriv_two_nevoPangH_eq_eval_mul_exp n p z
  have hg_monic : (nevoPangGPoly n).Monic := nevoPangGPoly_monic hn
  have hprod : ∏ μ ∈ (nevoPangGPoly n).roots.toFinset, (X - C μ) = nevoPangGPoly n := by
    conv_rhs => rw [(IsAlgClosed.splits (nevoPangGPoly n)).eq_prod_roots_of_monic hg_monic]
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
  obtain ⟨h2, h3, h4⟩ := nevoPangH_iteratedDeriv_roots_of_unity hn hrt
  have hexp : Complex.exp (p.eval μ) ≠ 0 := Complex.exp_ne_zero _
  have hp0 : P₂.eval μ = 0 := by
    have h2' := h2; rw [hP₂_fun] at h2'
    exact (mul_eq_zero.mp h2').resolve_right hexp
  have hp1 : (derivative P₂).eval μ = 0 := by
    have h3' : iteratedDeriv 1 (iteratedDeriv 2 (nevoPangH n p)) μ = 0 := by
      rwa [iteratedDeriv_one, ← iteratedDeriv_succ]
    rw [hP₂_fun, iteratedDeriv_one_mul_exp P₂.differentiable p.differentiable μ, hp0, zero_mul,
      add_zero, P₂.deriv] at h3'
    exact (mul_eq_zero.mp h3').resolve_left hexp
  have hp2 : (derivative^[2] P₂).eval μ = 0 := by
    have h4' : iteratedDeriv 2 (iteratedDeriv 2 (nevoPangH n p)) μ = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have h34 : iteratedDeriv 4 (nevoPangH n p) μ =
          deriv (deriv (iteratedDeriv 2 (nevoPangH n p))) μ := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
          show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      exact h34.symm.trans h4
    rw [hP₂_fun, iteratedDeriv_two_mul_exp P₂.differentiable p.differentiable μ, hp0, P₂.deriv,
      hp1, congrFun (P₂.iteratedDeriv 2) μ] at h4'
    have hmul : Complex.exp (p.eval μ) * (derivative^[2] P₂).eval μ = 0 := by simpa using h4'
    exact (mul_eq_zero.mp hmul).resolve_left hexp
  refine (le_rootMultiplicity_iff hP_ne).mp ?_
  refine lt_rootMultiplicity_of_isRoot_iterate_derivative hP_ne fun m hm ↦ ?_
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simpa [IsRoot.def] using hp0
  · simpa [IsRoot.def] using hp1
  · simpa [IsRoot.def] using hp2

/-- Away from the `n`-th roots of unity (`z ^ n ≠ 1`), `h_n''(z) / h_n(z)^3` coincides with the
entire function `nevoPangEntireQuot n (nevoPangP n) z` for every `n ≥ 1`. -/
theorem iteratedDeriv_two_nevoPangH_div_pow_three_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ^ n ≠ 1) :
    iteratedDeriv 2 (nevoPangH n (nevoPangP n)) z / nevoPangH n (nevoPangP n) z ^ 3 =
      nevoPangEntireQuot n (nevoPangP n) z := by
  have hdvd := nevoPangGPoly_pow_three_dvd_nevoPangDeriv2Poly hn
  have hmod : nevoPangDeriv2Poly n (nevoPangP n) =
      (nevoPangGPoly n ^ 3) * (nevoPangDeriv2Poly n (nevoPangP n) /ₘ (nevoPangGPoly n ^ 3)) := by
    have hdiv := modByMonic_add_div (nevoPangDeriv2Poly n (nevoPangP n)) (nevoPangGPoly n ^ 3)
    have hm0 : nevoPangDeriv2Poly n (nevoPangP n) %ₘ (nevoPangGPoly n ^ 3) = 0 :=
      (modByMonic_eq_zero_iff_dvd ((nevoPangGPoly_monic hn).pow 3)).mpr hdvd
    rw [hm0, zero_add] at hdiv
    exact hdiv.symm
  have hsub_ne : z ^ n - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hpow_ne : (z ^ n - 1) ^ 3 ≠ 0 := pow_ne_zero 3 hsub_ne
  have hexp_ne : Complex.exp ((nevoPangP n).eval z) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Complex.exp_ne_zero _)
  rw [iteratedDeriv_two_nevoPangH_eq_eval_mul_exp, hmod, eval_mul, eval_pow, nevoPangH_def,
    mul_pow, nevoPangEntireQuot_def, ← nevoPangG_eq_eval, nevoPangG_def]
  have hexp_eq : Complex.exp ((nevoPangP n).eval z) / Complex.exp ((nevoPangP n).eval z) ^ 3 =
      Complex.exp (-2 * (nevoPangP n).eval z) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_sub]; congr 1; ring
  calc
    ((z ^ n - 1) ^ 3 * (nevoPangDeriv2Poly n (nevoPangP n) /ₘ (nevoPangGPoly n ^ 3)).eval z *
          Complex.exp ((nevoPangP n).eval z)) /
        ((z ^ n - 1) ^ 3 * Complex.exp ((nevoPangP n).eval z) ^ 3)
      = (nevoPangDeriv2Poly n (nevoPangP n) /ₘ (nevoPangGPoly n ^ 3)).eval z *
          (Complex.exp ((nevoPangP n).eval z) / Complex.exp ((nevoPangP n).eval z) ^ 3) := by
        field_simp [hpow_ne, hexp_ne]
    _ = (nevoPangDeriv2Poly n (nevoPangP n) /ₘ (nevoPangGPoly n ^ 3)).eval z *
          Complex.exp (-2 * (nevoPangP n).eval z) := by rw [hexp_eq]

/-- Pointwise norm bound `‖h_n''(z) / h_n(z)^3‖ ≤ ‖nevoPangEntireQuot n (nevoPangP n) z‖` on all of
`ℂ` for `n ≥ 1`. -/
theorem norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_entireQuot {n : ℕ} (hn : 1 ≤ n)
    (z : ℂ) :
    ‖iteratedDeriv 2 (nevoPangH n (nevoPangP n)) z / nevoPangH n (nevoPangP n) z ^ 3‖ ≤
      ‖nevoPangEntireQuot n (nevoPangP n) z‖ := by
  by_cases hz : z ^ n = 1
  · simp [nevoPangH_def, hz]
  · rw [iteratedDeriv_two_nevoPangH_div_pow_three_eq hn hz]

/-- Nonnegativity of `nevoPangConst n p` for every `n : ℕ` and `p : ℂ[X]`. -/
theorem nevoPangConst_nonneg (n : ℕ) (p : ℂ[X]) : 0 ≤ nevoPangConst n p := by
  rw [nevoPangConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg _

/-- For every `n ≥ 1` and `z ∈ closedBall 0 2`, `‖h_n''(z) / h_n(z)^3‖` is bounded above by
`nevoPangConst n (nevoPangP n)`. -/
theorem norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_const {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖iteratedDeriv 2 (nevoPangH n (nevoPangP n)) z / nevoPangH n (nevoPangP n) z ^ 3‖ ≤
      nevoPangConst n (nevoPangP n) := by
  have hcont : Continuous (fun w : ℂ ↦ ‖nevoPangEntireQuot n (nevoPangP n) w‖) :=
    (nevoPangEntireQuot_differentiable n (nevoPangP n)).continuous.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).bddAbove_image hcont.continuousOn
  have hbdd : BddAbove
      ((fun w ↦ ‖iteratedDeriv 2 (nevoPangH n (nevoPangP n)) w /
        nevoPangH n (nevoPangP n) w ^ 3‖) '' closedBall 0 2) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_entireQuot hn w).trans
      (hM ⟨w, hw, rfl⟩)
  rw [nevoPangConst_def]
  exact le_csSup hbdd ⟨z, hz, rfl⟩

/-- For every `n ≥ 1` and `z ∈ closedBall 0 2`, the holomorphic extension
`nevoPangEntireQuot n (nevoPangP n)` satisfies
`‖nevoPangEntireQuot n (nevoPangP n) z‖ ≤ nevoPangConst n (nevoPangP n)`. -/
theorem norm_nevoPangEntireQuot_le_const {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖nevoPangEntireQuot n (nevoPangP n) z‖ ≤ nevoPangConst n (nevoPangP n) := by
  by_cases hzn : z ^ n = 1
  · have hz_norm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hzn (by omega)
    let u : ℕ → ℂ := fun k ↦ ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * z
    have hreal_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa only [sub_zero] using hsub
    have hu_lim : Tendsto u atTop (𝓝 z) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (continuous_ofReal.tendsto (1 : ℝ)).comp hreal_lim
      simpa only [u, one_mul] using h1.mul_const z
    have hcont : Continuous (fun w : ℂ ↦ ‖nevoPangEntireQuot n (nevoPangP n) w‖) :=
      (nevoPangEntireQuot_differentiable n (nevoPangP n)).continuous.norm
    refine le_of_tendsto ((hcont.tendsto z).comp hu_lim) (Filter.Eventually.of_forall fun k ↦ ?_)
    let r : ℝ := 1 - ((k : ℝ) + 2)⁻¹
    have hr_pos : 0 < r := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      dsimp [r]; linarith
    have hr_lt : r < 1 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      dsimp [r]; linarith [inv_pos.mpr hk_pos]
    have hu_norm : ‖u k‖ = r := by
      change ‖(r : ℂ) * z‖ = r
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr_pos.le, hz_norm, mul_one]
    have hu_cb : u k ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff, hu_norm]; linarith
    have hu_pow : u k ^ n ≠ 1 := by
      intro h1
      have hnorm1 := norm_eq_one_of_pow_eq_one h1 (by omega)
      rw [hu_norm] at hnorm1
      exact hr_lt.ne hnorm1
    dsimp only [Function.comp_apply]
    rw [← iteratedDeriv_two_nevoPangH_div_pow_three_eq hn hu_pow]
    exact norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_const hn hu_cb
  · rw [← iteratedDeriv_two_nevoPangH_div_pow_three_eq hn hzn]
    exact norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_const hn hz

/-- Equality of `nevoPangConst` and `nevoPangEntireConst` at `nevoPangP n` for every `n ≥ 1`. -/
theorem nevoPangConst_eq_nevoPangEntireConst {n : ℕ} (hn : 1 ≤ n) :
    nevoPangConst n (nevoPangP n) = nevoPangEntireConst n (nevoPangP n) := by
  have hcont : Continuous (fun w : ℂ ↦ ‖nevoPangEntireQuot n (nevoPangP n) w‖) :=
    (nevoPangEntireQuot_differentiable n (nevoPangP n)).continuous.norm
  have hbdd_ent : BddAbove
      ((fun w ↦ ‖nevoPangEntireQuot n (nevoPangP n) w‖) '' closedBall 0 2) :=
    (isCompact_closedBall (0 : ℂ) 2).bddAbove_image hcont.continuousOn
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  refine le_antisymm ?_ ?_
  · rw [nevoPangConst_def]
    refine csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [nevoPangEntireConst_def]
    exact (norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_entireQuot hn z).trans
      (le_csSup hbdd_ent ⟨z, hz, rfl⟩)
  · rw [nevoPangEntireConst_def]
    refine csSup_le ⟨_, ⟨0, h0_mem, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact norm_nevoPangEntireQuot_le_const hn hz

end EntireQuotientBounds

section ScalingAndDifferentialBound

/-- Compact exhaustion subset $L_n = \{z \in \mathbb{C} : \|z\| \le n + 2 \text{ and }
(n + 2)^{-1} \le |\|z\| - 1|\}$ of $\mathbb{C} \setminus \partial\Delta$. -/
def nevoPangExhaustionSet (n : ℕ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ (n : ℝ) + 2 ∧ ((n : ℝ) + 2)⁻¹ ≤ |‖z‖ - 1|}

/-- Definitional unfolding of `nevoPangExhaustionSet`. -/
theorem nevoPangExhaustionSet_def (n : ℕ) :
    nevoPangExhaustionSet n =
      {z : ℂ | ‖z‖ ≤ (n : ℝ) + 2 ∧ ((n : ℝ) + 2)⁻¹ ≤ |‖z‖ - 1|} := by rfl

/-- Membership characterization for `nevoPangExhaustionSet n`. -/
@[simp, grind =]
theorem mem_nevoPangExhaustionSet_iff {n : ℕ} {z : ℂ} :
    z ∈ nevoPangExhaustionSet n ↔
      ‖z‖ ≤ (n : ℝ) + 2 ∧ ((n : ℝ) + 2)⁻¹ ≤ |‖z‖ - 1| := by rfl

/-- Minimum modulus of `nevoPangH n (nevoPangP n)` on `nevoPangExhaustionSet n`. -/
noncomputable def nevoPangMinModulus (n : ℕ) : ℝ :=
  sInf ((fun z ↦ ‖nevoPangH n (nevoPangP n) z‖) '' nevoPangExhaustionSet n)

/-- Definitional unfolding of `nevoPangMinModulus`. -/
theorem nevoPangMinModulus_def (n : ℕ) :
    nevoPangMinModulus n =
      sInf ((fun z ↦ ‖nevoPangH n (nevoPangP n) z‖) '' nevoPangExhaustionSet n) := by rfl

/-- Explicit positive real scaling constant $a_n$ satisfying $c_n / a_n^2 \le 1$ and
$a_n \cdot \mathrm{nevoPangMinModulus}(n) \ge n + 1$. -/
noncomputable def nevoPangScale (n : ℕ) : ℝ :=
  max (Real.sqrt (nevoPangConst n (nevoPangP n)) + 1)
    (((n : ℝ) + 1) / nevoPangMinModulus n)

/-- Definitional unfolding of `nevoPangScale`. -/
theorem nevoPangScale_def (n : ℕ) :
    nevoPangScale n =
      max (Real.sqrt (nevoPangConst n (nevoPangP n)) + 1)
        (((n : ℝ) + 1) / nevoPangMinModulus n) := by rfl

/-- Rescaled entire function $f_n(z) = a_n h_n(z)$. -/
noncomputable def nevoPangF (n : ℕ) (z : ℂ) : ℂ :=
  (nevoPangScale n : ℂ) * nevoPangH n (nevoPangP n) z

/-- Definitional unfolding of `nevoPangF`. -/
theorem nevoPangF_def (n : ℕ) (z : ℂ) :
    nevoPangF n z = (nevoPangScale n : ℂ) * nevoPangH n (nevoPangP n) z := by rfl

/-- The family $\mathcal{F} = \{f_{k+1} : k \in \mathbb{N}\}$ viewed as maps `ℂ → OnePoint ℂ`. -/
noncomputable def nevoPangFamily : Set (ℂ → OnePoint ℂ) :=
  Set.range fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ)

/-- Definitional unfolding of `nevoPangFamily`. -/
theorem nevoPangFamily_def :
    nevoPangFamily = Set.range fun k z ↦ (nevoPangF (k + 1) z : OnePoint ℂ) := by rfl

/-- Membership characterization for `nevoPangFamily`. -/
@[simp, grind =]
theorem mem_nevoPangFamily_iff {F : ℂ → OnePoint ℂ} :
    F ∈ nevoPangFamily ↔ ∃ k : ℕ, F = fun z ↦ (nevoPangF (k + 1) z : OnePoint ℂ) := by
  rw [nevoPangFamily_def, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

private lemma zero_mem_nevoPangExhaustionSet (n : ℕ) : (0 : ℂ) ∈ nevoPangExhaustionSet n := by
  rw [mem_nevoPangExhaustionSet_iff, norm_zero, zero_sub, abs_neg, abs_one]
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private lemma isCompact_nevoPangExhaustionSet (n : ℕ) : IsCompact (nevoPangExhaustionSet n) := by
  refine (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 2)).of_isClosed_subset ?_ ?_
  · rw [nevoPangExhaustionSet_def]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_abs.comp (continuous_norm.sub continuous_const)))
  · intro z hz
    exact mem_closedBall_zero_iff.mpr hz.1

/-- Strict positivity of `nevoPangMinModulus n` for all `n ≥ 1`. -/
theorem nevoPangMinModulus_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nevoPangMinModulus n := by
  have hcont : Continuous (fun z : ℂ ↦ ‖nevoPangH n (nevoPangP n) z‖) :=
    (nevoPangH_differentiable n (nevoPangP n)).continuous.norm
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_nevoPangExhaustionSet n).exists_isMinOn
    ⟨0, zero_mem_nevoPangExhaustionSet n⟩ hcont.continuousOn
  have hz₀_ne : nevoPangH n (nevoPangP n) z₀ ≠ 0 := by
    rw [ne_eq, nevoPangH_eq_zero_iff]
    intro hpow
    have hnorm1 := norm_eq_one_of_pow_eq_one hpow (by omega)
    have hge := hz₀.2
    rw [hnorm1, sub_self, abs_zero] at hge
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  rw [nevoPangMinModulus_def]
  refine lt_of_lt_of_le (norm_pos_iff.mpr hz₀_ne)
    (le_csInf ⟨_, ⟨0, zero_mem_nevoPangExhaustionSet n, rfl⟩⟩ ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact hmin hz

/-- Lower bound `nevoPangMinModulus n ≤ ‖nevoPangH n (nevoPangP n) z‖` for every
`z ∈ nevoPangExhaustionSet n`. -/
theorem nevoPangMinModulus_le_norm {n : ℕ} {z : ℂ} (hz : z ∈ nevoPangExhaustionSet n) :
    nevoPangMinModulus n ≤ ‖nevoPangH n (nevoPangP n) z‖ := by
  rw [nevoPangMinModulus_def]
  refine csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact norm_nonneg _

/-- Every scaling constant `nevoPangScale n` satisfies `1 ≤ nevoPangScale n`. -/
theorem one_le_nevoPangScale (n : ℕ) : 1 ≤ nevoPangScale n := by
  rw [nevoPangScale_def]
  exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_max_left _ _)

/-- Strict positivity of `nevoPangScale n` for every `n : ℕ`. -/
theorem nevoPangScale_pos (n : ℕ) : 0 < nevoPangScale n :=
  zero_lt_one.trans_le (one_le_nevoPangScale n)

/-- Nonvanishing of `nevoPangScale n` for every `n : ℕ`. -/
@[simp]
theorem nevoPangScale_ne_zero (n : ℕ) : nevoPangScale n ≠ 0 :=
  (nevoPangScale_pos n).ne'

/-- Ratio bound `nevoPangConst n (nevoPangP n) / nevoPangScale n ^ 2 ≤ 1` for every `n : ℕ`. -/
theorem nevoPangConst_div_scale_sq_le_one (n : ℕ) :
    nevoPangConst n (nevoPangP n) / nevoPangScale n ^ 2 ≤ 1 := by
  have hc_nn : 0 ≤ nevoPangConst n (nevoPangP n) := nevoPangConst_nonneg n (nevoPangP n)
  have hle_scale : Real.sqrt (nevoPangConst n (nevoPangP n)) + 1 ≤ nevoPangScale n := by
    rw [nevoPangScale_def]
    exact le_max_left _ _
  have hsq_pos : 0 < nevoPangScale n ^ 2 := sq_pos_of_pos (nevoPangScale_pos n)
  rw [div_le_one hsq_pos]
  calc
    nevoPangConst n (nevoPangP n)
      = Real.sqrt (nevoPangConst n (nevoPangP n)) ^ 2 := (Real.sq_sqrt hc_nn).symm
    _ ≤ (Real.sqrt (nevoPangConst n (nevoPangP n)) + 1) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (nevoPangConst n (nevoPangP n))]
    _ ≤ nevoPangScale n ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle_scale 2

/-- Entirety of `nevoPangF n` on `ℂ` for every `n : ℕ`. -/
theorem nevoPangF_differentiable (n : ℕ) : Differentiable ℂ (nevoPangF n) := by
  rw [funext (nevoPangF_def n)]
  exact (nevoPangH_differentiable n (nevoPangP n)).const_mul (nevoPangScale n : ℂ)

/-- Holomorphy of `z ↦ (nevoPangF n z : OnePoint ℂ)` on any subset `D ⊆ ℂ`. -/
theorem mdifferentiableOn_coe_nevoPangF (n : ℕ) (D : Set ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (nevoPangF n z : OnePoint ℂ)) D := fun z _ ↦
  (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
    (mdifferentiableAt_iff_differentiableAt.mpr
      (nevoPangF_differentiable n z))).mdifferentiableWithinAt

/-- Zero locus of `nevoPangF n`: `f_n(z) = 0` if and only if `z ^ n = 1`. -/
@[simp, grind =]
theorem nevoPangF_eq_zero_iff {n : ℕ} {z : ℂ} :
    nevoPangF n z = 0 ↔ z ^ n = 1 := by
  rw [nevoPangF_def, mul_eq_zero, Complex.ofReal_eq_zero]
  exact ⟨fun h ↦ nevoPangH_eq_zero_iff.mp (h.resolve_left (nevoPangScale_ne_zero n)),
    fun h ↦ Or.inr (nevoPangH_eq_zero_iff.mpr h)⟩

/-- Second derivative of `nevoPangF n`: `f_n''(z) = a_n h_n''(z)`. -/
theorem iteratedDeriv_two_nevoPangF (n : ℕ) (z : ℂ) :
    iteratedDeriv 2 (nevoPangF n) z =
      (nevoPangScale n : ℂ) * iteratedDeriv 2 (nevoPangH n (nevoPangP n)) z := by
  have hfun : nevoPangF n = fun w ↦ (nevoPangScale n : ℂ) * nevoPangH n (nevoPangP n) w :=
    funext (nevoPangF_def n)
  have hd1 : deriv (fun w ↦ (nevoPangScale n : ℂ) * nevoPangH n (nevoPangP n) w) =
      fun w ↦ (nevoPangScale n : ℂ) * deriv (nevoPangH n (nevoPangP n)) w :=
    funext fun _ ↦ deriv_const_mul_field (nevoPangScale n : ℂ)
  conv_lhs => rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  conv_rhs => rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd1, deriv_const_mul_field]

/-- Vanishing of `f_n''` at every `n`-th root of unity for `n ≥ 1`. -/
theorem iteratedDeriv_two_nevoPangF_eq_zero_of_pow_eq_one {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : ζ ^ n = 1) :
    iteratedDeriv 2 (nevoPangF n) ζ = 0 := by
  rw [iteratedDeriv_two_nevoPangF, (nevoPangH_iteratedDeriv_roots_of_unity hn hζ).1, mul_zero]

/-- Uniform quotient bound `‖f_n''(z) / f_n(z)^3‖ ≤ 1` on `closedBall 0 2` for every `n ≥ 1`. -/
theorem norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖iteratedDeriv 2 (nevoPangF n) z / nevoPangF n z ^ 3‖ ≤ 1 := by
  by_cases hzn : z ^ n = 1
  · rw [nevoPangF_eq_zero_iff.mpr hzn, zero_pow (by norm_num), div_zero, norm_zero]
    exact zero_le_one
  · have ha_pos : 0 < nevoPangScale n := nevoPangScale_pos n
    have ha_ne : (nevoPangScale n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hh_ne : nevoPangH n (nevoPangP n) z ≠ 0 := mt nevoPangH_eq_zero_iff.mp hzn
    have hquot : iteratedDeriv 2 (nevoPangF n) z / nevoPangF n z ^ 3 =
        ((nevoPangScale n : ℂ) ^ 2)⁻¹ *
          (iteratedDeriv 2 (nevoPangH n (nevoPangP n)) z / nevoPangH n (nevoPangP n) z ^ 3) := by
      rw [iteratedDeriv_two_nevoPangF, nevoPangF_def, mul_pow]; field_simp [ha_ne, hh_ne]
    rw [hquot, norm_mul, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg ha_pos.le]
    exact (mul_le_mul_of_nonneg_left
      (norm_iteratedDeriv_two_nevoPangH_div_pow_three_le_const hn hz) (by positivity)).trans
      ((by ring : (nevoPangScale n ^ 2)⁻¹ * nevoPangConst n (nevoPangP n) =
        nevoPangConst n (nevoPangP n) / nevoPangScale n ^ 2).trans_le
        (nevoPangConst_div_scale_sq_le_one n))

/-- Uniform second-derivative inequality: for every `n ≥ 1` and `z ∈ closedBall 0 2` (in
particular every `z ∈ ball 0 2`), `‖f_n''(z)‖ / (1 + ‖f_n(z)‖ ^ 3) ≤ 1`. -/
theorem norm_iteratedDeriv_two_nevoPangF_div_one_add_pow_three_le_one {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    ‖iteratedDeriv 2 (nevoPangF n) z‖ / (1 + ‖nevoPangF n z‖ ^ 3) ≤ 1 := by
  by_cases hzn : z ^ n = 1
  · rw [iteratedDeriv_two_nevoPangF_eq_zero_of_pow_eq_one hn hzn, norm_zero, zero_div]
    exact zero_le_one
  · have hpow_pos : 0 < ‖nevoPangF n z‖ ^ 3 :=
      pow_pos (norm_pos_iff.mpr (mt nevoPangF_eq_zero_iff.mp hzn)) 3
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hpow_pos (by linarith)).trans
      ((by rw [norm_div, norm_pow] :
        ‖iteratedDeriv 2 (nevoPangF n) z‖ / ‖nevoPangF n z‖ ^ 3 =
          ‖iteratedDeriv 2 (nevoPangF n) z / nevoPangF n z ^ 3‖).trans_le
        (norm_iteratedDeriv_two_nevoPangF_div_pow_three_le_one hn hz))

end ScalingAndDifferentialBound

end Papers.arxiv_1111_0841
