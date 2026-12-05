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

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import Mathlib.Logic.Function.DependsOn
public import Papers.arxiv_1101_2913.CubeFoundations
import CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean-Valued Functions: KKL/Talagrand and Friedgut's Junta Theorem

This module formalizes Sections 3.1 and 3.3 of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`):

* **Theorem 6 (KKL / Talagrand, `main.tex:310–316`)**: `talagrand_influence_inequality`,
  `talagrand_influence_inequality_unconditional`, and `kkl_max_influence`, directly referencing
  `CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial`.
* **Theorem 8 (Friedgut's Junta Theorem, `main.tex:421–425`)**: `friedgut_junta_div_n_false`
  refutes the literal `1 / n` factor in the exponent of `main.tex:423` for every constant `C > 0`,
  and `friedgut_junta_repaired` proves the repaired junta theorem without `1 / n` via
  `CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta`.

Section 3.2 (Theorem 7, O'Donnell–Wimmer Schreier Graph KKL) is formalized in
`Papers.arxiv_1101_2913.SchreierHeatSemigroup` and `Papers.arxiv_1101_2913.SchreierKKL`.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Theorem 6: KKL and Talagrand's Influence Inequality (`main.tex:310–316`) -/

section KKLAndTalagrand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 6 (Talagrand's inequality, `main.tex:310–316`, guarded `< 1` form)**:
for any Boolean function `f : (ι → Bool) → Bool` with `Inf_i(f) < 1` for all `i`,
`∑ i, Inf_i(f) / log(1 / Inf_i(f)) ≥ (1 / 6) * Var(f)`. -/
public theorem talagrand_influence_inequality (f : (ι → Bool) → Bool)
    (hf : ∀ i, influence i (fun x ↦ signVal (f x)) < 1) :
    (1 / 6 : ℝ) * cubeVar (fun x ↦ signVal (f x)) ≤
      ∑ i : ι,
        influence i (fun x ↦ signVal (f x)) /
          Real.log (influence i (fun x ↦ signVal (f x)))⁻¹ := by
  have h := expect_sub_expect_sq_le_six_mul_sum_influence_div_log f hf
  rw [cubeVar_eq_expect_sub_sq]
  linarith

/-- **Theorem 6 (Talagrand's inequality, unconditional form)**:
for every Boolean function `f : (ι → Bool) → Bool`,
`∑ i, Inf_i(f) / (1 + log(1 / Inf_i(f))) ≥ (1 / 7) * Var(f)`. -/
public theorem talagrand_influence_inequality_unconditional (f : (ι → Bool) → Bool) :
    (1 / 7 : ℝ) * cubeVar (fun x ↦ signVal (f x)) ≤
      ∑ i : ι,
        influence i (fun x ↦ signVal (f x)) /
          (1 + Real.log (influence i (fun x ↦ signVal (f x)))⁻¹) := by
  have h := expect_sub_expect_sq_le_seven_mul_sum_influence_div_one_add_log f
  rw [cubeVar_eq_expect_sub_sq]
  linarith

/-- **KKL maximum-influence bound (`main.tex:324–325`)**:
on a nonempty cube `ι → Bool`, there is a coordinate `i` with
`Inf_i(f) ≥ (log |ι| / (4 |ι|)) * Var(f)`. -/
public theorem kkl_max_influence [Nonempty ι] (f : (ι → Bool) → Bool) :
    ∃ i : ι,
      cubeVar (fun x ↦ signVal (f x)) * Real.log (Fintype.card ι) / (4 * Fintype.card ι) ≤
        influence i (fun x ↦ signVal (f x)) :=
  exists_expect_sub_expect_sq_mul_log_card_div_le_influence f

end KKLAndTalagrand

/-! ### Theorem 8: Friedgut's Junta Theorem (`main.tex:421–425`) -/

section FriedgutJunta

/-- Expected `L¹` distance between two `±1`-valued Boolean functions equals twice their relative
Hamming distance. -/
private theorem expect_abs_sub_signVal_eq {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    (𝔼 x : Fin n → Bool, |signVal (f x) - signVal (g x)|) =
      2 * ((hammingDist f g : ℝ) / (2 : ℝ) ^ n) := by
  have hpt (x : Fin n → Bool) :
      |signVal (f x) - signVal (g x)| = if f x ≠ g x then (2 : ℝ) else 0 := by
    cases f x <;> cases g x <;> norm_num [signVal]
  simp_rw [hpt, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    hammingDist]
  ring

/-- **Counterexample to the literal `1 / n` denominator in Theorem 8 (`main.tex:423`)**:
for every constant `C > 0`, there exist `n ≥ 2`, `f : (Fin n → Bool) → Bool` (the 2-variable
parity `x ↦ x 0 ^^ x 1`), and `ε = 1 / 2 ∈ (0, 1)` such that no Boolean function `g` depending on
at most `exp (C / (ε * n) * Inf(f))` coordinates satisfies `𝔼 |signVal(f) - signVal(g)| ≤ ε`. -/
public theorem friedgut_junta_div_n_false {C : ℝ} (hC : 0 < C) :
    ∃ (n : ℕ) (_ : 0 < n) (f : (Fin n → Bool) → Bool) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
        ∀ (J : Finset (Fin n)) (g : (Fin n → Bool) → Bool),
          DependsOn g (J : Set (Fin n)) →
          (#J : ℝ) ≤ Real.exp (C / (ε * (n : ℝ)) * totalInfluence (fun x ↦ signVal (f x))) →
          ε < 𝔼 x : Fin n → Bool, |signVal (f x) - signVal (g x)| := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * C / Real.log 2)
  let n : ℕ := max 2 m
  have hn2 : 2 ≤ n := le_max_left 2 m
  have hn0 : 0 < n := by omega
  have hnm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right 2 m)
  let i0 : Fin n := ⟨0, hn0⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h; exact absurd (congr_arg Fin.val h) (by norm_num)
  let f : (Fin n → Bool) → Bool := fun x ↦ xor (x i0) (x i1)
  have hf_chi : (fun x : Fin n → Bool ↦ signVal (f x)) = chi ℝ ({i0, i1} : Finset (Fin n)) := by
    ext x
    rw [chi_eq_prod_signVal, Finset.prod_pair hi01]
    simp [f]
  have hInf : totalInfluence (fun x ↦ signVal (f x)) = 2 := by
    rw [hf_chi, totalInfluence_chi, Finset.card_pair hi01]
    norm_num
  refine ⟨n, hn0, f, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro J g hdep hJ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hexp_lt :
      Real.exp (C / ((1 / 2 : ℝ) * (n : ℝ)) * totalInfluence (fun x ↦ signVal (f x))) < 2 := by
    rw [hInf]
    have harg : C / ((1 / 2 : ℝ) * (n : ℝ)) * 2 < Real.log 2 := by
      have h1 : 4 * C / Real.log 2 < (n : ℝ) := lt_of_lt_of_le hm hnm
      have h2 : 4 * C < (n : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
      have hrew : C / ((1 / 2 : ℝ) * (n : ℝ)) * 2 = 4 * C / (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [hrew, div_lt_iff₀ hn_pos]
      linarith
    calc Real.exp (C / ((1 / 2 : ℝ) * (n : ℝ)) * 2)
        < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr harg
      _ = 2 := Real.exp_log (by norm_num)
  have hJ_lt2 : #J < 2 := by
    have : (#J : ℝ) < (2 : ℕ) := by exact_mod_cast lt_of_le_of_lt hJ hexp_lt
    exact Nat.cast_lt.mp this
  have hmiss : ∃ k : Fin n, (k = i0 ∨ k = i1) ∧ k ∉ J := by
    by_contra hall
    push Not at hall
    have hsub : ({i0, i1} : Finset (Fin n)) ⊆ J := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact hall k hk
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hi01] at hcard
    omega
  obtain ⟨k, hk_mem, hkJ⟩ := hmiss
  have hflip_g (x : Fin n → Bool) : g (Function.update x k (!x k)) = g x := by
    apply hdep
    intro j hj
    have hne : j ≠ k := fun h ↦ hkJ (h ▸ hj)
    exact Function.update_of_ne hne (!x k) x
  have hflip_f (x : Fin n → Bool) :
      signVal (f (Function.update x k (!x k))) = -signVal (f x) := by
    rcases hk_mem with rfl | rfl
    · simp only [f, Function.update_self, Function.update_of_ne hi01.symm]
      cases x i0 <;> cases x i1 <;> norm_num [signVal]
    · simp only [f, Function.update_self, Function.update_of_ne hi01]
      cases x i0 <;> cases x i1 <;> norm_num [signVal]
  have hprod_zero : 𝔼 x : Fin n → Bool, signVal (f x) * signVal (g x) = 0 := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x ↦ Function.update x k (!x k)
        invFun := fun x ↦ Function.update x k (!x k)
        left_inv := fun x ↦ by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        right_inv := fun x ↦ by
          ext j
          by_cases hj : j = k
          · subst hj; simp
          · simp [Function.update_of_ne hj] }
    have hinv := Fintype.expect_equiv e
      (fun x ↦ signVal (f x) * signVal (g x))
      (fun x ↦ signVal (f (e x)) * signVal (g (e x)))
      (fun x ↦ by simp [e])
    have hneg :
        (𝔼 x : Fin n → Bool, signVal (f (e x)) * signVal (g (e x))) =
          -(𝔼 x : Fin n → Bool, signVal (f x) * signVal (g x)) := by
      have hpt (x : Fin n → Bool) :
          signVal (f (e x)) * signVal (g (e x)) = -(signVal (f x) * signVal (g x)) := by
        simp only [e, Equiv.coe_fn_mk, hflip_f, hflip_g, neg_mul]
      simp_rw [hpt, Finset.expect_neg_distrib]
    linarith
  have hdist_one : (𝔼 x : Fin n → Bool, |signVal (f x) - signVal (g x)|) = 1 := by
    have hpt (x : Fin n → Bool) :
        |signVal (f x) - signVal (g x)| = 1 - signVal (f x) * signVal (g x) := by
      cases f x <;> cases g x <;> norm_num [signVal]
    simp_rw [hpt, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    linarith
  linarith

/-- **Theorem 8 (Friedgut's Junta Theorem, repaired without the spurious `1 / n` denominator)**:
for every `f : (Fin n → Bool) → Bool` and `0 < ε < 1`, there exist a set of coordinates `J` with
`|J| ≤ 3 * 2 ^ (16 * Inf(f) / ε)` and a Boolean function `g` depending only on `J` such that
`𝔼_x |signVal(f x) - signVal(g x)| ≤ ε`. -/
public theorem friedgut_junta_repaired {n : ℕ} (f : (Fin n → Bool) → Bool)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (J : Finset (Fin n)) (g : (Fin n → Bool) → Bool),
      (#J : ℝ) ≤ 3 * (2 : ℝ) ^ (16 * totalInfluence (fun x ↦ signVal (f x)) / ε) ∧
      DependsOn g (J : Set (Fin n)) ∧
      (𝔼 x : Fin n → Bool, |signVal (f x) - signVal (g x)|) ≤ ε := by
  obtain ⟨J, g, hJ, hdep, hdist⟩ :=
    exists_card_le_three_mul_two_rpow_dependsOn_hammingDist_div_le f (K := totalInfluence _)
      (ε := ε / 2) (by linarith) (by linarith) le_rfl
  refine ⟨J, g, ?_, hdep, ?_⟩
  · have harg :
        8 * totalInfluence (fun x ↦ signVal (f x)) / (ε / 2) =
          16 * totalInfluence (fun x ↦ signVal (f x)) / ε := by
      field_simp [hε0.ne']
      ring
    rwa [harg] at hJ
  · rw [expect_abs_sub_signVal_eq]
    simp only [Fintype.card_fin] at hdist
    linarith

end FriedgutJunta

end Papers.arxiv_1101_2913
