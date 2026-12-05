module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_1101_2913.SchreierHeatSemigroup
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell–Wimmer KKL Theorem on Finite Schreier Graphs

This module formalizes Section 3.2 (Theorem 7, `thm:schreier`, `main.tex:395–419`) of
Punyashloka Biswal, *"Hypercontractivity and its applications"* (`arXiv:1101.2913`), together with
a non-Abelian intended-domain non-vacuity witness on the symmetric group `S_3` acting on `Fin 3`.

## Main results

* `schreier_kkl_avg_unconditional`: unconditional averaged Talagrand–KKL inequality on any finite
  Schreier graph `Sch(G, U, X)` with `U` a nonempty union of conjugacy classes and LSI constant
  `α > 0`.
* `schreier_kkl_sum`: **Theorem 7 (`main.tex:395–401`)**,
  `(1 / 4) * α * Var(f) ≤ (∑_{u ∈ U} Inf_u(f)) / log(1 / M)`.
* `schreier_kkl_max_influence`: **Theorem 7 (`main.tex:402–403`)**,
  `∃ u ∈ U, (1 / 12) * α * log(1 / α) * Var(f) ≤ Inf_u(f)`.
* `schreier_kkl_nonvacuous_s3`: intended-domain non-Abelian witness on `Equiv.Perm (Fin 3)` acting
  on `Fin 3` with `U = transpositions`, `α = 1 / 12`, and non-constant `f : Fin 3 → Bool`.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

section SchreierKKLProof

variable {G X : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X]

/-- Elementary 1D integral bound used in the Schreier KKL proof:
for `α > 0`, `a ∈ (0, 1)`, and `T ≥ 0`,
`∫ t in 0..T, exp(-2 α t) * a ^ (2 / (1 + exp(-2 α t))) ≤ a / (α * log(1 / a))`. -/
private theorem integral_exp_rpow_le_div_log {α a T : ℝ} (hα : 0 < α) (ha0 : 0 < a) (ha1 : a < 1)
    (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) ≤
      a / (α * Real.log a⁻¹) := by
  have hlog_pos : 0 < Real.log a⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨ha0, ha1⟩)
  let Φ : ℝ → ℝ := fun t ↦
    -(a / (α * Real.log a⁻¹)) *
      Real.exp (-(1 - Real.exp (-(2 * α * t))) * Real.log a⁻¹ / 2)
  have hΦ_deriv : ∀ t : ℝ,
      HasDerivAt Φ
        (Real.exp (-(2 * α * t)) * a ^ (1 + (1 - Real.exp (-(2 * α * t))) / 2)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * α * s)) (-(2 * α)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * α) * s) (2 * α) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * α)
      exact h1.neg
    have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * α * s)))
        (Real.exp (-(2 * α * t)) * (-(2 * α))) t := hlin.exp
    have harg :
        HasDerivAt (fun s : ℝ ↦ -(1 - Real.exp (-(2 * α * s))) * Real.log a⁻¹ / 2)
          (-(α * Real.log a⁻¹) * Real.exp (-(2 * α * t))) t := by
      have hsub := he1.const_sub 1
      have hneg := hsub.neg
      have hmul := (hneg.mul_const (Real.log a⁻¹)).div_const 2
      convert hmul using 1
      ring
    have hd := (harg.exp).const_mul (-(a / (α * Real.log a⁻¹)))
    convert hd using 1
    have hrpow :
        a ^ (1 + (1 - Real.exp (-(2 * α * t))) / 2) =
          a * Real.exp (-(1 - Real.exp (-(2 * α * t))) * Real.log a⁻¹ / 2) := by
      rw [Real.rpow_add ha0, Real.rpow_one, Real.rpow_def_of_pos ha0]
      congr 1
      rw [Real.log_inv]
      ring
    rw [hrpow]
    have hLne : Real.log a⁻¹ ≠ 0 := hlog_pos.ne'
    have hαne : α ≠ 0 := hα.ne'
    field_simp [hαne, hLne]
    exact (div_self (by simpa [one_div] using hLne)).symm
  have hcont1 : Continuous (fun t : ℝ ↦
      Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) := by
    refine Continuous.mul (by fun_prop) ?_
    refine Continuous.rpow continuous_const ?_ (fun _ ↦ Or.inl ha0.ne')
    refine continuous_const.div (continuous_const.add (by fun_prop)) fun t ↦ by positivity
  have hcont2 : Continuous (fun t : ℝ ↦
      Real.exp (-(2 * α * t)) * a ^ (1 + (1 - Real.exp (-(2 * α * t))) / 2)) := by
    refine Continuous.mul (by fun_prop) ?_
    refine Continuous.rpow continuous_const (by fun_prop) (fun _ ↦ Or.inl ha0.ne')
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t)))) ≤
        Real.exp (-(2 * α * t)) * a ^ (1 + (1 - Real.exp (-(2 * α * t))) / 2) := by
    intro t ⟨ht0, _⟩
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have he_le : Real.exp (-(2 * α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_ge :
        1 + (1 - Real.exp (-(2 * α * t))) / 2 ≤ 2 / (1 + Real.exp (-(2 * α * t))) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - Real.exp (-(2 * α * t)))]
    exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le hexp_ge
  calc (∫ t in (0 : ℝ)..T, Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t)))))
      ≤ ∫ t in (0 : ℝ)..T,
          Real.exp (-(2 * α * t)) * a ^ (1 + (1 - Real.exp (-(2 * α * t))) / 2) :=
        intervalIntegral.integral_mono_on hT (hcont1.intervalIntegrable 0 T)
          (hcont2.intervalIntegrable 0 T) hpt
    _ = Φ T - Φ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ_deriv t)
          (hcont2.intervalIntegrable 0 T)
    _ ≤ a / (α * Real.log a⁻¹) := by
        have hΦ0 : Φ 0 = -(a / (α * Real.log a⁻¹)) := by simp [Φ]
        have hΦT : Φ T ≤ 0 := by
          simp only [Φ]
          have h1 : 0 ≤ a / (α * Real.log a⁻¹) := by positivity
          have h2 : 0 ≤ Real.exp (-(1 - Real.exp (-(2 * α * T))) * Real.log a⁻¹ / 2) :=
            (Real.exp_pos _).le
          nlinarith
        linarith

/-- Elementary 1D integral bound without `a < 1`:
`∫ t in 0..T, exp(-2 α t) * a ^ (2 / (1 + exp(-2 α t))) ≤ a / (2 α)`. -/
private theorem integral_exp_rpow_le_div_two {α a T : ℝ} (hα : 0 < α) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) ≤
      a / (2 * α) := by
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        Real.exp (-(2 * α * t)) * (0 : ℝ) ^ (2 / (1 + Real.exp (-(2 * α * t)))) = 0 := by
      intro t _
      have hexp_ne : 2 / (1 + Real.exp (-(2 * α * t))) ≠ 0 := by positivity
      rw [Real.zero_rpow hexp_ne, mul_zero]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    simp
  · have hcont1 : Continuous (fun t : ℝ ↦
        Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) := by
      refine Continuous.mul (by fun_prop) ?_
      refine Continuous.rpow continuous_const ?_ (fun _ ↦ Or.inl hapos.ne')
      refine continuous_const.div (continuous_const.add (by fun_prop)) fun t ↦ by positivity
    have hcont2 : Continuous (fun t : ℝ ↦ Real.exp (-(2 * α * t)) * a) := by fun_prop
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t)))) ≤
          Real.exp (-(2 * α * t)) * a := by
      intro t ⟨ht0, _⟩
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have he_le : Real.exp (-(2 * α * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_ge : 1 ≤ 2 / (1 + Real.exp (-(2 * α * t))) := by
        rw [one_le_div (by positivity)]
        linarith
      simpa using Real.rpow_le_rpow_of_exponent_ge hapos ha1 hexp_ge
    let Ψ : ℝ → ℝ := fun t ↦ -(a / (2 * α)) * Real.exp (-(2 * α * t))
    have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (Real.exp (-(2 * α * t)) * a) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * α * s)) (-(2 * α)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (2 * α) * s) (2 * α) t := by
          simpa using (hasDerivAt_id' t).const_mul (2 * α)
        exact h1.neg
      convert (hlin.exp).const_mul (-(a / (2 * α))) using 1
      field_simp [hα.ne']
    calc (∫ t in (0 : ℝ)..T, Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t)))))
        ≤ ∫ t in (0 : ℝ)..T, Real.exp (-(2 * α * t)) * a :=
          intervalIntegral.integral_mono_on hT (hcont1.intervalIntegrable 0 T)
            (hcont2.intervalIntegrable 0 T) hpt
      _ = Ψ T - Ψ 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΨ_deriv t)
            (hcont2.intervalIntegrable 0 T)
      _ ≤ a / (2 * α) := by
          have hΨ0 : Ψ 0 = -(a / (2 * α)) := by simp [Ψ]
          have hΨT : Ψ T ≤ 0 := by
            simp only [Ψ]
            have h1 : 0 ≤ a / (2 * α) := by positivity
            have h2 : 0 ≤ Real.exp (-(2 * α * T)) := (Real.exp_pos _).le
            nlinarith
          linarith

private theorem continuous_finset_sum_kkl {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfeq : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j :=
      funext fun t ↦ (Finset.sum_apply t s f).symm
    have hs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      rw [hfeq]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Core variance-to-influence integral inequality on finite Schreier graphs. -/
private theorem schreierVar_le_sum_integral {U : Finset G} (hU : U.Nonempty)
    (hU_conj : IsUnionOfConjugacyClasses U) {α : ℝ}
    (hα : SatisfiesSchreierLSI (X := X) U α) (f : X → Bool) :
    ∀ T : ℝ, 0 ≤ T →
      schreierVar (fun x ↦ signVal (f x)) -
          Real.exp (-(4 * α * T)) * schreierVar (fun x ↦ signVal (f x)) ≤
        4 * 𝔼 u ∈ U, ∫ t in (0 : ℝ)..T,
          Real.exp (-(2 * α * t)) *
            schreierInfluence u (fun x ↦ signVal (f x)) ^ (2 / (1 + Real.exp (-(2 * α * t)))) := by
  intro T hT
  let F : X → ℝ := fun x ↦ signVal (f x)
  let G0 : X → ℝ := fun x ↦ F x - 𝔼 y : X, F y
  have hG0_mean : (𝔼 x : X, G0 x) = 0 := by
    simp only [G0, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, sub_self]
  have hG0_sq : (𝔼 x : X, G0 x ^ 2) = schreierVar F := rfl
  have hHG0_deriv (t : ℝ) (u : G) :
      schreierDeriv u (schreierHeatOp U t G0) = schreierHeatOp U t (schreierDeriv u F) := by
    rw [schreierDeriv_schreierHeatOp hU_conj]
    congr 1
    ext x
    simp only [schreierDeriv_eq_sub_div_two, G0]
    ring
  have hE_deriv (t : ℝ) :
      HasDerivAt (fun s ↦ 𝔼 x : X, schreierHeatOp U s G0 x ^ 2)
        (-2 * schreierDirichlet U (schreierHeatOp U t G0) (schreierHeatOp U t G0)) t :=
    hasDerivAt_expect_schreierHeatOp_sq hU G0 t
  have hcont_dir (u : G) :
      Continuous (fun t : ℝ ↦ 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) := by
    simp_rw [Finset.expect_eq_sum_div_card]
    exact (continuous_finset_sum_kkl Finset.univ fun x _ ↦
      (continuous_schreierHeatOp_apply U _ x).pow 2).div_const _
  have hcont_all : Continuous (fun t : ℝ ↦
      -2 * schreierDirichlet U (schreierHeatOp U t G0) (schreierHeatOp U t G0)) := by
    have hrew : (fun t : ℝ ↦
        -2 * schreierDirichlet U (schreierHeatOp U t G0) (schreierHeatOp U t G0)) =
        fun t ↦ -4 * 𝔼 u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2 := by
      ext t
      rw [schreierDirichlet_self_eq_influence]
      have hinf (u : G) : schreierInfluence u (schreierHeatOp U t G0) =
          𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2 := by
        rw [schreierInfluence_eq_expect_deriv_sq, hHG0_deriv]
      simp_rw [hinf]
      ring
    rw [hrew]
    refine continuous_const.mul ?_
    have hexp_eq :
        (fun t : ℝ ↦ 𝔼 u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) =
          fun t ↦ (∑ u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) / (#U : ℝ) := by
      ext t
      exact Finset.expect_eq_sum_div_card _ _
    rw [hexp_eq]
    exact (continuous_finset_sum_kkl U fun u _ ↦ hcont_dir u).div_const _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t)
    (hcont_all.intervalIntegrable 0 T)
  have hdiff :
      (𝔼 x : X, schreierHeatOp U 0 G0 x ^ 2) - (𝔼 x : X, schreierHeatOp U T G0 x ^ 2) =
        4 * 𝔼 u ∈ U, ∫ t in (0 : ℝ)..T, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2 := by
    have hrew : (fun t : ℝ ↦
        -2 * schreierDirichlet U (schreierHeatOp U t G0) (schreierHeatOp U t G0)) =
        fun t ↦ -(4 * 𝔼 u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) := by
      ext t
      rw [schreierDirichlet_self_eq_influence]
      have hinf (u : G) : schreierInfluence u (schreierHeatOp U t G0) =
          𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2 := by
        rw [schreierInfluence_eq_expect_deriv_sq, hHG0_deriv]
      simp_rw [hinf]
      ring
    rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
    have hsum_int :
        (∫ t in (0 : ℝ)..T, 𝔼 u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) =
          𝔼 u ∈ U, ∫ t in (0 : ℝ)..T, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2 := by
      have h1 :
          (fun t : ℝ ↦ 𝔼 u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) =
            fun t ↦ (∑ u ∈ U, 𝔼 x : X, schreierHeatOp U t (schreierDeriv u F) x ^ 2) /
              (#U : ℝ) := by
        ext t
        exact Finset.expect_eq_sum_div_card _ _
      rw [h1, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div,
        intervalIntegral_finset_sum U fun u _ ↦ (hcont_dir u).intervalIntegrable 0 T]
    rw [hsum_int] at hftc
    linarith
  have hdecay := schreierHeatOp_L2_decay hU hα hG0_mean hT
  have hLHS : schreierVar F - Real.exp (-(4 * α * T)) * schreierVar F ≤
      (𝔼 x : X, schreierHeatOp U 0 G0 x ^ 2) - (𝔼 x : X, schreierHeatOp U T G0 x ^ 2) := by
    rw [schreierHeatOp_zero, hG0_sq]
    rw [hG0_sq] at hdecay
    linarith
  refine hLHS.trans (hdiff.le.trans ?_)
  refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun u _ ↦ ?_) (by norm_num)
  set a := schreierInfluence u F
  have ha0 : 0 ≤ a := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
  have hcont_rhs : Continuous (fun t : ℝ ↦
      Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) := by
    rcases eq_or_lt_of_le ha0 with ha_eq | hapos
    · have h0 : (fun t : ℝ ↦
          Real.exp (-(2 * α * t)) * a ^ (2 / (1 + Real.exp (-(2 * α * t))))) = fun _ ↦ 0 := by
        ext t
        have hexp_ne : 2 / (1 + Real.exp (-(2 * α * t))) ≠ 0 := by positivity
        rw [← ha_eq, Real.zero_rpow hexp_ne, mul_zero]
      rw [h0]
      exact continuous_const
    · refine Continuous.mul (by fun_prop) ?_
      refine Continuous.rpow continuous_const ?_ (fun _ ↦ Or.inl hapos.ne')
      refine continuous_const.div (continuous_const.add (by fun_prop)) fun t ↦ by positivity
  refine intervalIntegral.integral_mono_on hT ((hcont_dir u).intervalIntegrable 0 T)
    (hcont_rhs.intervalIntegrable 0 T) fun t ⟨ht0, _⟩ ↦ ?_
  have hmean_du : (𝔼 x : X, schreierDeriv u F x) = 0 := expect_schreierDeriv u F
  have hmean_half : (𝔼 x : X, schreierHeatOp U (t / 2) (schreierDeriv u F) x) = 0 := by
    rw [expect_schreierHeatOp hU, hmean_du]
  have hsplit_t : schreierHeatOp U t (schreierDeriv u F) =
      schreierHeatOp U (t / 2) (schreierHeatOp U (t / 2) (schreierDeriv u F)) := by
    rw [← schreierHeatOp_add, add_halves]
  rw [hsplit_t]
  have hstep1 := schreierHeatOp_L2_decay hU hα hmean_half (by linarith : 0 ≤ t / 2)
  have hexp_eq : -(4 * α * (t / 2)) = -(2 * α * t) := by ring
  rw [hexp_eq] at hstep1
  set p := 1 + Real.exp (-(2 * α * t))
  have hp1 : 1 < p := by linarith [Real.exp_pos (-(2 * α * t))]
  have hp0 : 0 < p := by linarith
  have hq2 : 1 + (p - 1) * Real.exp (4 * α * (t / 2)) = 2 := by
    simp only [p, add_sub_cancel_left]
    rw [← Real.exp_add, show -(2 * α * t) + 4 * α * (t / 2) = 0 by ring, Real.exp_zero]
    norm_num
  have hhyper := schreierHeatOp_hypercontractive hU hα hp1 (by linarith : 0 ≤ t / 2)
    (schreierDeriv u F)
  rw [hq2] at hhyper
  have hsq_hyper : (𝔼 x : X, schreierHeatOp U (t / 2) (schreierDeriv u F) x ^ 2) ≤
      lpNorm p (schreierDeriv u F) ^ 2 := by
    rw [← lpNorm_two_sq]
    exact pow_le_pow_left₀ (lpNorm_nonneg 2 _) hhyper 2
  have hlp_eq : lpNorm p (schreierDeriv u F) ^ 2 = a ^ (2 / p) := by
    have habs_pow (x : X) : |schreierDeriv u F x| ^ p = schreierDeriv u F x ^ 2 := by
      simp only [schreierDeriv_eq_sub_div_two, F]
      cases f x <;> cases f (u • x) <;>
        simp only [signVal] <;> norm_num [Real.zero_rpow hp0.ne', Real.one_rpow]
    rw [lpNorm]
    simp_rw [habs_pow]
    change (a ^ p⁻¹) ^ 2 = a ^ (2 / p)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]
    congr 1
    push_cast
    ring
  calc (𝔼 x : X, schreierHeatOp U (t / 2) (schreierHeatOp U (t / 2) (schreierDeriv u F)) x ^ 2)
      ≤ Real.exp (-(2 * α * t)) *
          𝔼 x : X, schreierHeatOp U (t / 2) (schreierDeriv u F) x ^ 2 := hstep1
    _ ≤ Real.exp (-(2 * α * t)) * lpNorm p (schreierDeriv u F) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_hyper (Real.exp_pos _).le
    _ = Real.exp (-(2 * α * t)) * a ^ (2 / p) := by rw [hlp_eq]

private theorem schreierInfluence_signVal_le_one (u : G) (f : X → Bool) :
    schreierInfluence u (fun x ↦ signVal (f x)) ≤ 1 := by
  rw [schreierInfluence_eq_expect_deriv_sq]
  have hle (x : X) : schreierDeriv u (fun y ↦ signVal (f y)) x ^ 2 ≤ 1 := by
    simp only [schreierDeriv_eq_sub_div_two]
    cases f x <;> cases f (u • x) <;> norm_num [signVal]
  calc (𝔼 x : X, schreierDeriv u (fun y ↦ signVal (f y)) x ^ 2)
      ≤ 𝔼 _x : X, (1 : ℝ) := Finset.expect_le_expect fun x _ ↦ hle x
    _ = 1 := Finset.expect_const Finset.univ_nonempty 1

private theorem schreierVar_signVal_le_one (f : X → Bool) :
    schreierVar (fun x ↦ signVal (f x)) ≤ 1 := by
  rw [schreierVar_eq_expect_sub_sq]
  have hvar : (𝔼 x : X, (signVal (f x) - 𝔼 y : X, signVal (f y)) ^ 2) =
      (𝔼 x : X, signVal (f x) ^ 2) - (𝔼 x : X, signVal (f x)) ^ 2 := by
    have hpt (x : X) :
        (signVal (f x) - 𝔼 y : X, signVal (f y)) ^ 2 =
          signVal (f x) ^ 2 - 2 * (𝔼 y : X, signVal (f y)) * signVal (f x) +
            (𝔼 y : X, signVal (f y)) ^ 2 := by ring
    simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← mul_expect]
    rw [Finset.expect_const Finset.univ_nonempty]
    ring
  rw [hvar]
  have hsq : (𝔼 x : X, signVal (f x) ^ 2) = 1 := by
    have hpt (x : X) : signVal (f x) ^ 2 = 1 := by cases f x <;> norm_num [signVal]
    simp_rw [hpt, Finset.expect_const Finset.univ_nonempty]
  rw [hsq]
  nlinarith [sq_nonneg (𝔼 x : X, signVal (f x))]

/-- **Theorem 7 (`thm:schreier`, O'Donnell–Wimmer, stronger averaged unconditional form)**:
for any finite Schreier graph `Sch(G, U, X)` with `U` a nonempty union of conjugacy classes and
log-Sobolev constant `α > 0`, and any Boolean function `f : X → Bool`,
`(1 / 6) * α * Var(f) ≤ 𝔼_{u ∈ U} (Inf_u(f) / (1 + log(1 / Inf_u(f))))`. -/
public theorem schreier_kkl_avg_unconditional {U : Finset G} (hU : U.Nonempty)
    (hU_conj : IsUnionOfConjugacyClasses U) {α : ℝ} (hα0 : 0 < α)
    (hα : SatisfiesSchreierLSI (X := X) U α) (f : X → Bool) :
    (1 / 6 : ℝ) * α * schreierVar (fun x ↦ signVal (f x)) ≤
      𝔼 u ∈ U,
        schreierInfluence u (fun x ↦ signVal (f x)) /
          (1 + Real.log (schreierInfluence u (fun x ↦ signVal (f x)))⁻¹) := by
  let F : X → ℝ := fun x ↦ signVal (f x)
  have hbound : ∀ T : ℝ, 0 ≤ T →
      schreierVar F - Real.exp (-(4 * α * T)) * schreierVar F ≤
        (6 / α) * 𝔼 u ∈ U,
          schreierInfluence u F / (1 + Real.log (schreierInfluence u F)⁻¹) := by
    intro T hT
    refine (schreierVar_le_sum_integral hU hU_conj hα f T hT).trans ?_
    have hrew :
        (6 / α) * 𝔼 u ∈ U, schreierInfluence u F / (1 + Real.log (schreierInfluence u F)⁻¹) =
          4 * 𝔼 u ∈ U, (3 / (2 * α)) *
            (schreierInfluence u F / (1 + Real.log (schreierInfluence u F)⁻¹)) := by
      rw [← mul_expect]; ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun u _ ↦ ?_) (by norm_num)
    set a := schreierInfluence u F
    have ha0 : 0 ≤ a := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
    have ha1 : a ≤ 1 := schreierInfluence_signVal_le_one u f
    have hI2 := integral_exp_rpow_le_div_two hα0 ha0 ha1 hT
    rcases eq_or_lt_of_le ha0 with ha_eq | hapos
    · simpa [← ha_eq] using hI2
    · rcases eq_or_lt_of_le ha1 with ha_one | halt1
      · rw [ha_one, inv_one, Real.log_one, add_zero, div_one]
        have : 1 / (2 * α) ≤ 3 / (2 * α) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith [ha_one ▸ hI2]
      · have hIlog := integral_exp_rpow_le_div_log hα0 hapos halt1 hT
        have hL_pos : 0 < Real.log a⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hapos, halt1⟩)
        by_cases hL : Real.log a⁻¹ ≤ 2
        · refine hI2.trans ?_
          rw [show (3 / (2 * α)) * (a / (1 + Real.log a⁻¹)) =
            (a / (2 * α)) * (3 / (1 + Real.log a⁻¹)) by ring]
          have hge1 : 1 ≤ 3 / (1 + Real.log a⁻¹) := by
            rw [one_le_div (by linarith)]; linarith
          nlinarith [div_nonneg ha0 (by positivity : (0 : ℝ) ≤ 2 * α)]
        · refine hIlog.trans ?_
          have hLgt : 2 < Real.log a⁻¹ := lt_of_not_ge hL
          have h1L : 1 + Real.log a⁻¹ ≠ 0 := by linarith
          have hrew' : (3 / (2 * α)) * (a / (1 + Real.log a⁻¹)) =
              (a / α) * (3 / (2 * (1 + Real.log a⁻¹))) := by
            field_simp [hα0.ne', h1L]
          rw [show a / (α * Real.log a⁻¹) = (a / α) * (1 / Real.log a⁻¹) by ring, hrew']
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hL_pos (by linarith)]
          linarith
  have hlim : Filter.Tendsto (fun T : ℝ ↦ schreierVar F - Real.exp (-(4 * α * T)) * schreierVar F)
      Filter.atTop (nhds (schreierVar F)) := by
    have hexp : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(4 * α * T))) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun T : ℝ ↦ -(4 * α * T)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using tendsto_const_nhds.sub (hexp.mul_const (schreierVar F))
  have hvar_le :
      schreierVar F ≤
        (6 / α) * 𝔼 u ∈ U, schreierInfluence u F / (1 + Real.log (schreierInfluence u F)⁻¹) :=
    le_of_tendsto hlim <| by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
      exact hbound T hT
  have hmul := mul_le_mul_of_nonneg_left hvar_le (by positivity : (0 : ℝ) ≤ α / 6)
  have hcancel : (α / 6) * (6 / α) = 1 := by field_simp [hα0.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

/-- **Theorem 7 (`thm:schreier`, O'Donnell–Wimmer, `main.tex:395–401`, first inequality)**:
for any finite Schreier graph `Sch(G, U, X)` with `U` a nonempty union of conjugacy classes and
log-Sobolev constant `α > 0`, and any Boolean function `f : X → Bool` with
`M = max_{u ∈ U} Inf_u(f) < 1`,
`(1 / 4) * α * Var(f) ≤ (∑_{u ∈ U} Inf_u(f)) / log(1 / M)`. -/
public theorem schreier_kkl_sum {U : Finset G} (hU : U.Nonempty)
    (hU_conj : IsUnionOfConjugacyClasses U) {α : ℝ} (hα0 : 0 < α)
    (hα : SatisfiesSchreierLSI (X := X) U α) (f : X → Bool)
    (hM_lt : ∀ u ∈ U, schreierInfluence u (fun x ↦ signVal (f x)) < 1) :
    (1 / 4 : ℝ) * α * schreierVar (fun x ↦ signVal (f x)) ≤
      (∑ u ∈ U, schreierInfluence u (fun x ↦ signVal (f x))) /
        Real.log (U.sup' hU (fun u ↦ schreierInfluence u (fun x ↦ signVal (f x))))⁻¹ := by
  let F : X → ℝ := fun x ↦ signVal (f x)
  set M := U.sup' hU (fun u ↦ schreierInfluence u F)
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨u₀, hu₀⟩ := hU
    exact (Finset.expect_nonneg fun x _ ↦ sq_nonneg _).trans
      (Finset.le_sup' (fun u ↦ schreierInfluence u F) hu₀)
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hall0 : ∀ u ∈ U, schreierInfluence u F = 0 := by
      intro u hu
      have h1 : 0 ≤ schreierInfluence u F := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
      have h2 : schreierInfluence u F ≤ M := Finset.le_sup' (fun u ↦ schreierInfluence u F) hu
      linarith
    have hdir0 : schreierDirichlet U F F = 0 := by
      rw [schreierDirichlet_self_eq_influence]
      have : (𝔼 u ∈ U, schreierInfluence u F) = 0 := by
        rw [Finset.expect_eq_sum_div_card, Finset.sum_eq_zero hall0, zero_div]
      rw [this, mul_zero]
    have hvar0 : schreierVar F = 0 := by
      have hpoin := schreier_lsi_implies_poincare hα F
      have hnonneg : 0 ≤ schreierVar F := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
      nlinarith
    simp [F, hvar0, ← hM0]
  · have hM_lt1 : M < 1 := (Finset.sup'_lt_iff hU).mpr hM_lt
    have hlogM_pos : 0 < Real.log M⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hM_pos, hM_lt1⟩)
    have hbound : ∀ T : ℝ, 0 ≤ T →
        schreierVar F - Real.exp (-(4 * α * T)) * schreierVar F ≤
          (4 / (α * Real.log M⁻¹)) * 𝔼 u ∈ U, schreierInfluence u F := by
      intro T hT
      refine (schreierVar_le_sum_integral hU hU_conj hα f T hT).trans ?_
      rw [show (4 / (α * Real.log M⁻¹)) * 𝔼 u ∈ U, schreierInfluence u F =
        4 * 𝔼 u ∈ U, schreierInfluence u F / (α * Real.log M⁻¹) by
          rw [mul_expect, mul_expect]
          exact Finset.expect_congr rfl fun u _ ↦ by ring]
      refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun u hu ↦ ?_) (by norm_num)
      set a := schreierInfluence u F
      have ha0 : 0 ≤ a := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
      have haM : a ≤ M := Finset.le_sup' (fun v ↦ schreierInfluence v F) hu
      rcases eq_or_lt_of_le ha0 with ha_eq | hapos
      · have hI2 := integral_exp_rpow_le_div_two hα0 ha0 (haM.trans hM_lt1.le) hT
        simpa [← ha_eq] using hI2
      · have ha1 : a < 1 := lt_of_le_of_lt haM hM_lt1
        have hIlog := integral_exp_rpow_le_div_log hα0 hapos ha1 hT
        have hlog_ge : Real.log M⁻¹ ≤ Real.log a⁻¹ :=
          Real.log_le_log (inv_pos.mpr hM_pos) (inv_anti₀ hapos haM)
        exact hIlog.trans (div_le_div_of_nonneg_left hapos.le (by positivity)
          (mul_le_mul_of_nonneg_left hlog_ge hα0.le))
    have hlim : Filter.Tendsto (fun T : ℝ ↦ schreierVar F - Real.exp (-(4 * α * T)) * schreierVar F)
        Filter.atTop (nhds (schreierVar F)) := by
      have hexp : Filter.Tendsto (fun T : ℝ ↦ Real.exp (-(4 * α * T))) Filter.atTop (nhds 0) := by
        have hneg : Filter.Tendsto (fun T : ℝ ↦ -(4 * α * T)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
        exact Real.tendsto_exp_atBot.comp hneg
      simpa using tendsto_const_nhds.sub (hexp.mul_const (schreierVar F))
    have hvar_le : schreierVar F ≤ (4 / (α * Real.log M⁻¹)) * 𝔼 u ∈ U, schreierInfluence u F :=
      le_of_tendsto hlim <| by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
        exact hbound T hT
    have havg_le_sum : (𝔼 u ∈ U, schreierInfluence u F) ≤ ∑ u ∈ U, schreierInfluence u F := by
      rw [Finset.expect_eq_sum_div_card]
      have hcard_ge : (1 : ℝ) ≤ (#U : ℝ) := Nat.one_le_cast.mpr hU.card_pos
      exact div_le_self (Finset.sum_nonneg fun u _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
        hcard_ge
    have hstep : schreierVar F ≤
        (4 / (α * Real.log M⁻¹)) * ∑ u ∈ U, schreierInfluence u F :=
      hvar_le.trans (mul_le_mul_of_nonneg_left havg_le_sum (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ α / 4)
    have hrew : (α / 4) * ((4 / (α * Real.log M⁻¹)) * ∑ u ∈ U, schreierInfluence u F) =
        (∑ u ∈ U, schreierInfluence u F) / Real.log M⁻¹ := by
      field_simp [hα0.ne', hlogM_pos.ne']
    rw [hrew] at hmul
    linarith

/-- **Theorem 7 (`thm:schreier`, O'Donnell–Wimmer, `main.tex:402–403`, max-influence corollary)**:
for any finite Schreier graph `Sch(G, U, X)` with `U` a nonempty union of conjugacy classes and
log-Sobolev constant `α > 0`, and any Boolean function `f : X → Bool`, there exists `u ∈ U` with
`Inf_u(f) ≥ (1 / 12) * α * log(1 / α) * Var(f)`. -/
public theorem schreier_kkl_max_influence {U : Finset G} (hU : U.Nonempty)
    (hU_conj : IsUnionOfConjugacyClasses U) {α : ℝ} (hα0 : 0 < α)
    (hα : SatisfiesSchreierLSI (X := X) U α) (f : X → Bool) :
    ∃ u ∈ U,
      (1 / 12 : ℝ) * α * Real.log α⁻¹ * schreierVar (fun x ↦ signVal (f x)) ≤
        schreierInfluence u (fun x ↦ signVal (f x)) := by
  let F : X → ℝ := fun x ↦ signVal (f x)
  obtain ⟨u, hu, hu_max⟩ := U.exists_max_image (fun v ↦ schreierInfluence v F) hU
  refine ⟨u, hu, ?_⟩
  by_cases hX : Nontrivial X
  · have hα1 : α ≤ 1 := schreier_lsi_const_le_one hα
    have hvar0 : 0 ≤ schreierVar F := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
    have hvar1 : schreierVar F ≤ 1 := schreierVar_signVal_le_one f
    set M := schreierInfluence u F
    have hM0 : 0 ≤ M := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
    have havg := schreier_kkl_avg_unconditional hU hU_conj hα0 hα f
    have hmono : ∀ v ∈ U,
        schreierInfluence v F / (1 + Real.log (schreierInfluence v F)⁻¹) ≤
          M / (1 + Real.log M⁻¹) := by
      intro v hv
      set a := schreierInfluence v F
      have ha0 : 0 ≤ a := Finset.expect_nonneg fun x _ ↦ sq_nonneg _
      have haM : a ≤ M := hu_max v hv
      have hM1 : M ≤ 1 := schreierInfluence_signVal_le_one u f
      have hlogM_nn : 0 ≤ Real.log M⁻¹ := by
        rcases eq_or_lt_of_le hM0 with h0 | hpos
        · simp [← h0]
        · exact Real.log_nonneg (one_le_inv₀ hpos |>.mpr hM1)
      rcases eq_or_lt_of_le ha0 with ha_eq | hapos
      · simp only [← ha_eq, zero_div]
        exact div_nonneg hM0 (by linarith)
      · have hMpos : 0 < M := lt_of_lt_of_le hapos haM
        have hlog_a : 0 ≤ Real.log a⁻¹ :=
          Real.log_nonneg (one_le_inv₀ hapos |>.mpr (haM.trans hM1))
        have hlog_ge : Real.log M⁻¹ ≤ Real.log a⁻¹ :=
          Real.log_le_log (inv_pos.mpr hMpos) (inv_anti₀ hapos haM)
        calc a / (1 + Real.log a⁻¹) ≤ M / (1 + Real.log a⁻¹) :=
              div_le_div_of_nonneg_right haM (by linarith)
          _ ≤ M / (1 + Real.log M⁻¹) :=
              div_le_div_of_nonneg_left hM0 (by linarith) (by linarith)
    have hkey : (1 / 6 : ℝ) * α * schreierVar F ≤ M / (1 + Real.log M⁻¹) := by
      calc (1 / 6 : ℝ) * α * schreierVar F
          ≤ 𝔼 v ∈ U, schreierInfluence v F / (1 + Real.log (schreierInfluence v F)⁻¹) := havg
        _ ≤ 𝔼 _v ∈ U, (M / (1 + Real.log M⁻¹)) := Finset.expect_le_expect hmono
        _ = M / (1 + Real.log M⁻¹) := Finset.expect_const hU _
    by_cases hM_big : √α ≤ M
    · have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα0
      have hlog_sqrt : Real.log α⁻¹ ≤ 2 / √α := by
        have h1 : Real.log (√α)⁻¹ ≤ (√α)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
        have hsq : α⁻¹ = ((√α)⁻¹) ^ (2 : ℕ) := by
          rw [inv_pow, Real.sq_sqrt hα0.le]
        rw [hsq, Real.log_pow, show (2 : ℝ) / √α = 2 * (√α)⁻¹ by ring]
        push_cast
        linarith
      have hal : α * Real.log α⁻¹ ≤ 2 * √α := by
        calc α * Real.log α⁻¹ ≤ α * (2 / √α) := mul_le_mul_of_nonneg_left hlog_sqrt hα0.le
          _ = (√α * √α) * (2 / √α) := by rw [Real.mul_self_sqrt hα0.le]
          _ = 2 * √α := by field_simp [hsqrt_pos.ne']
      have hlog_nn : 0 ≤ Real.log α⁻¹ := Real.log_nonneg (one_le_inv₀ hα0 |>.mpr hα1)
      have hprod_le : α * Real.log α⁻¹ * schreierVar F ≤ 2 * √α := by
        calc α * Real.log α⁻¹ * schreierVar F
            ≤ α * Real.log α⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hvar1 (mul_nonneg hα0.le hlog_nn)
          _ = α * Real.log α⁻¹ := mul_one _
          _ ≤ 2 * √α := hal
      linarith
    · have hM_lt_sqrt : M < √α := lt_of_not_ge hM_big
      rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
      · have hvar0' : schreierVar F = 0 := by
          have : (1 / 6 : ℝ) * α * schreierVar F ≤ 0 := by simpa [← hM_zero] using hkey
          nlinarith
        rw [hvar0', mul_zero]
        exact hM0
      · have hM1 : M ≤ 1 := schreierInfluence_signVal_le_one u f
        have hlogM_nn : 0 ≤ Real.log M⁻¹ := Real.log_nonneg (one_le_inv₀ hM_pos |>.mpr hM1)
        have hlogM_ge : (1 / 2 : ℝ) * Real.log α⁻¹ ≤ Real.log M⁻¹ := by
          have hsqrt_pos : 0 < √α := Real.sqrt_pos.mpr hα0
          have h1 : Real.log (√α)⁻¹ ≤ Real.log M⁻¹ :=
            Real.log_le_log (inv_pos.mpr hsqrt_pos) (inv_anti₀ hM_pos hM_lt_sqrt.le)
          have h2 : Real.log (√α)⁻¹ = (1 / 2 : ℝ) * Real.log α⁻¹ := by
            rw [Real.log_inv, Real.log_inv, Real.log_sqrt hα0.le]
            ring
          linarith
        have hM_ge : (1 / 6 : ℝ) * α * schreierVar F * (1 + Real.log M⁻¹) ≤ M :=
          (le_div_iff₀ (by linarith)).mp hkey
        have hstep : (1 / 12 : ℝ) * α * Real.log α⁻¹ * schreierVar F ≤
            (1 / 6 : ℝ) * α * schreierVar F * (1 + Real.log M⁻¹) := by
          have h1 : (1 / 2 : ℝ) * Real.log α⁻¹ ≤ 1 + Real.log M⁻¹ := by linarith
          have hfac : 0 ≤ (1 / 6 : ℝ) * α * schreierVar F := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 hfac]
        linarith
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    have hvar0 : schreierVar F = 0 := by
      rw [schreierVar_eq_expect_sub_sq]
      have hconst : ∀ x : X, F x = 𝔼 y : X, F y := fun x ↦ by
        have hEq : (fun y : X ↦ F y) = fun _ ↦ F x :=
          funext fun y ↦ congr_arg F (Subsingleton.elim y x)
        rw [hEq, Finset.expect_const Finset.univ_nonempty]
      have hzero (x : X) : (F x - 𝔼 y : X, F y) ^ 2 = 0 := by
        rw [hconst x, sub_self, zero_pow two_ne_zero]
      simp_rw [hzero, Finset.expect_const_zero]
    rw [hvar0, mul_zero]
    exact Finset.expect_nonneg fun x _ ↦ sq_nonneg _

end SchreierKKLProof

/-! ### Non-Abelian Non-Vacuity Witness for Theorem 7 (`S_3` acting on `Fin 3`) -/

section SchreierNonVacuity

private theorem mul_log_sub_add_one_le_sq {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log u - u + 1 ≤ (u - 1) ^ 2 := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · norm_num
  · have h := Real.log_le_sub_one_of_pos hupos
    nlinarith [mul_le_mul_of_nonneg_left h hu]

private def s3Transpositions : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 2, Equiv.swap (1 : Fin 3) 2}

private theorem s3Transpositions_conj : IsUnionOfConjugacyClasses s3Transpositions := by
  intro g u hu
  have hmem : u = Equiv.swap 0 1 ∨ u = Equiv.swap 0 2 ∨ u = Equiv.swap 1 2 := by
    simpa [s3Transpositions] using hu
  have hinv_x (x : Fin 3) : g (g⁻¹ x) = x := by
    change (g * g⁻¹) x = x
    simp
  have hconj_swap (a b : Fin 3) (hab : a ≠ b) :
      g * Equiv.swap a b * g⁻¹ ∈ s3Transpositions := by
    have hEq : g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
      ext x
      simp only [Equiv.Perm.mul_apply]
      by_cases h1 : x = g a
      · subst h1; simp
      · by_cases h2 : x = g b
        · subst h2; simp
        · have h1' : g⁻¹ x ≠ a := fun h ↦ h1 (by rw [← h, hinv_x])
          have h2' : g⁻¹ x ≠ b := fun h ↦ h2 (by rw [← h, hinv_x])
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2, hinv_x]
    rw [hEq]
    have hne : g a ≠ g b := fun h ↦ hab (g.injective h)
    have ha : g a = 0 ∨ g a = 1 ∨ g a = 2 := by omega
    have hb : g b = 0 ∨ g b = 1 ∨ g b = 2 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp_all [s3Transpositions, Equiv.swap_comm]
  rcases hmem with rfl | rfl | rfl
  · exact hconj_swap 0 1 (by decide)
  · exact hconj_swap 0 2 (by decide)
  · exact hconj_swap 1 2 (by decide)

private theorem s3Transpositions_dirichlet (g : Fin 3 → ℝ) :
    schreierDirichlet (X := Fin 3) s3Transpositions g g =
      ((g 0 - g 1) ^ 2 + (g 0 - g 2) ^ 2 + (g 1 - g 2) ^ 2) / 9 := by
  have hpair_ne1 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 := by decide
  have hpair_ne2 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 := by decide
  have hpair_ne3 : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 := by decide
  have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hcardU : (#s3Transpositions : ℝ) = 3 := by
    have : #s3Transpositions = 3 := by decide
    exact_mod_cast this
  rw [schreierDirichlet_eq_expect_sub, Finset.expect_eq_sum_div_card, hcardU]
  have hsumU :
      ∑ u ∈ s3Transpositions, 𝔼 x : Fin 3, (g x - g (u • x)) * (g x - g (u • x)) / 2 =
        (𝔼 x : Fin 3, (g x - g (Equiv.swap (0 : Fin 3) 1 x)) *
            (g x - g (Equiv.swap (0 : Fin 3) 1 x)) / 2) +
        (𝔼 x : Fin 3, (g x - g (Equiv.swap (0 : Fin 3) 2 x)) *
            (g x - g (Equiv.swap (0 : Fin 3) 2 x)) / 2) +
        (𝔼 x : Fin 3, (g x - g (Equiv.swap (1 : Fin 3) 2 x)) *
            (g x - g (Equiv.swap (1 : Fin 3) 2 x)) / 2) := by
    simp only [s3Transpositions, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hpair_ne1, hpair_ne2, hpair_ne3, or_self, not_false_eq_true, Finset.sum_singleton,
      Equiv.Perm.smul_def]
    ring
  rw [hsumU]
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_three, Nat.cast_ofNat, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h01_2, h02_1, h12_0]
  ring

private theorem s3Transpositions_lsi :
    SatisfiesSchreierLSI (X := Fin 3) s3Transpositions (1 / 12) := by
  intro g
  have hD_eq := s3Transpositions_dirichlet g
  set μ := 𝔼 x : Fin 3, g x ^ 2
  have hμ0 : 0 ≤ μ := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hμ0 with hμ_zero | hμ_pos
  · have hg0 : ∀ x : Fin 3, g x = 0 := by
      intro x
      have hsum : (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) / 3 = 0 := by
        simpa [μ, Finset.expect_eq_sum_div_card, Fin.sum_univ_three] using hμ_zero.symm
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx with rfl | rfl | rfl <;>
        nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]
    simp [schreierEnt_eq_expect_mul_log, hD_eq, hg0]
  · have hent_le : schreierEnt (fun x : Fin 3 ↦ g x ^ 2) ≤
        schreierVar (fun x : Fin 3 ↦ g x ^ 2) / μ := by
      have h1 : schreierEnt (fun x : Fin 3 ↦ g x ^ 2) =
          μ * 𝔼 x : Fin 3,
            ((g x ^ 2 / μ) * Real.log (g x ^ 2 / μ) - g x ^ 2 / μ + 1) := by
        have hpt (x : Fin 3) :
            μ * ((g x ^ 2 / μ) * Real.log (g x ^ 2 / μ) - g x ^ 2 / μ + 1) =
              g x ^ 2 * Real.log (g x ^ 2) - g x ^ 2 * Real.log μ - g x ^ 2 + μ := by
          by_cases hgx : g x = 0
          · simp [hgx]
          · rw [Real.log_div (pow_ne_zero 2 hgx) hμ_pos.ne']
            field_simp [hμ_pos.ne']
        rw [mul_expect]
        simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib,
          Finset.expect_const Finset.univ_nonempty, ← expect_mul]
        simp only [schreierEnt_eq_expect_mul_log, μ]
        ring
      have h2 : (𝔼 x : Fin 3, ((g x ^ 2 / μ) * Real.log (g x ^ 2 / μ) - g x ^ 2 / μ + 1)) ≤
          𝔼 x : Fin 3, (g x ^ 2 / μ - 1) ^ 2 :=
        Finset.expect_le_expect fun x _ ↦ mul_log_sub_add_one_le_sq (by positivity)
      have h3 : μ * 𝔼 x : Fin 3, (g x ^ 2 / μ - 1) ^ 2 =
          schreierVar (fun x : Fin 3 ↦ g x ^ 2) / μ := by
        rw [schreierVar_eq_expect_sub_sq, mul_expect, Finset.expect_div]
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        change μ * (g x ^ 2 / μ - 1) ^ 2 = (g x ^ 2 - μ) ^ 2 / μ
        field_simp [hμ_pos.ne']
      rw [h1, ← h3]
      exact mul_le_mul_of_nonneg_left h2 hμ_pos.le
    have hvar_g2 : schreierVar (fun x : Fin 3 ↦ g x ^ 2) =
        ((g 0 ^ 2 - g 1 ^ 2) ^ 2 + (g 0 ^ 2 - g 2 ^ 2) ^ 2 + (g 1 ^ 2 - g 2 ^ 2) ^ 2) / 9 := by
      simp only [schreierVar_eq_expect_sub_sq, Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_fin,
        Fin.sum_univ_three, Nat.cast_ofNat]
      ring
    have h3μ : 3 * μ = g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 := by
      simp only [μ, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
        Fin.sum_univ_three, Nat.cast_ofNat]
      ring
    have hpair (i j : Fin 3) : (g i ^ 2 - g j ^ 2) ^ 2 ≤ 12 * μ * (g i - g j) ^ 2 := by
      have hfac : (g i ^ 2 - g j ^ 2) ^ 2 = (g i + g j) ^ 2 * (g i - g j) ^ 2 := by ring
      have hsum_le : (g i + g j) ^ 2 ≤ 12 * μ := by
        have h1 : (g i + g j) ^ 2 ≤ 2 * (g i ^ 2 + g j ^ 2) := by
          nlinarith [sq_nonneg (g i - g j)]
        have hi : g i ^ 2 ≤ 3 * μ := by
          have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hcase with rfl | rfl | rfl <;>
            nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), h3μ]
        have hj : g j ^ 2 ≤ 3 * μ := by
          have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hcase with rfl | rfl | rfl <;>
            nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), h3μ]
        linarith
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
    have hvar_bound : schreierVar (fun x : Fin 3 ↦ g x ^ 2) ≤
        12 * μ * schreierDirichlet (X := Fin 3) s3Transpositions g g := by
      rw [hvar_g2, hD_eq]
      have h01 := hpair 0 1
      have h02 := hpair 0 2
      have h12 := hpair 1 2
      linarith
    have hdiv_bound : schreierVar (fun x : Fin 3 ↦ g x ^ 2) / μ ≤
        12 * schreierDirichlet (X := Fin 3) s3Transpositions g g := by
      rw [div_le_iff₀ hμ_pos]
      linarith
    linarith

/-- **Intended-domain non-vacuity witness for Theorem 7 (`thm:schreier`)**:
on the non-Abelian symmetric group `Equiv.Perm (Fin 3)` acting on `Fin 3`, the conjugacy class
`U` of transpositions and the indicator `f x = decide (x = 0)` jointly satisfy all hypotheses of
`schreier_kkl_avg_unconditional`, `schreier_kkl_sum`, and `schreier_kkl_max_influence` with
`α = 1 / 12 > 0`, `Var(f) > 0`, and `∀ u ∈ U, Inf_u(f) < 1`. -/
public theorem schreier_kkl_nonvacuous_s3 :
    ∃ (U : Finset (Equiv.Perm (Fin 3))) (f : Fin 3 → Bool),
      U.Nonempty ∧
      IsUnionOfConjugacyClasses U ∧
      SatisfiesSchreierLSI (X := Fin 3) U (1 / 12) ∧
      0 < schreierVar (fun x ↦ signVal (f x)) ∧
      ∀ u ∈ U, schreierInfluence u (fun x ↦ signVal (f x)) < 1 := by
  let f : Fin 3 → Bool := fun x ↦ decide (x = 0)
  have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  refine ⟨s3Transpositions, f, ⟨Equiv.swap 0 1, by simp [s3Transpositions]⟩,
    s3Transpositions_conj, s3Transpositions_lsi, ?_, ?_⟩
  · simp only [schreierVar_eq_expect_sub_sq, Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_fin,
      Fin.sum_univ_three, Nat.cast_ofNat, f, signVal]
    norm_num
  · intro u hu
    have hmem : u = Equiv.swap 0 1 ∨ u = Equiv.swap 0 2 ∨ u = Equiv.swap 1 2 := by
      simpa [s3Transpositions] using hu
    rcases hmem with rfl | rfl | rfl <;>
      simp only [schreierInfluence_eq_expect_deriv_sq, schreierDeriv_eq_sub_div_two,
        Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_fin, Fin.sum_univ_three, Nat.cast_ofNat, Equiv.Perm.smul_def,
        Equiv.swap_apply_left, Equiv.swap_apply_right, h01_2, h02_1, h12_0, f, signVal] <;>
      norm_num

end SchreierNonVacuity

end Papers.arxiv_1101_2913
