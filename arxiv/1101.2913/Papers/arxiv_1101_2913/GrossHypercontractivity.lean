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

public import Papers.arxiv_1101_2913.CubeFoundations
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.LpNorm
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensoring, Poincaré/Log-Sobolev Constants, and Gross's Hypercontractivity Theorem

This module formalizes Section 2.1 (Poincaré inequality and `α ≤ λ / 2`), Section 2.2 (Theorem 2,
`thm:gross`: Gross's hypercontractivity equivalence `‖T_ρ‖_{p → q} ≤ 1 ↔ ρ^(-2 α n) ≥ (q-1)/(p-1)`),
and Section 2.4 (Theorem 5, `thm:tensoring`: tensoring property of the cube log-Sobolev constant
and exact constant `α = 1 / n`) of Punyashloka Biswal, *"Hypercontractivity and its applications"*
(`arXiv:1101.2913`).
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

section TensoringAndPoincare

/-- **Poincaré inequality on the discrete cube** (`main.tex:112, 122`):
`𝔻(f, f) ≥ (2 / n) Var(f)` for every `f : (ι → Bool) → ℝ`. -/
public theorem cube_poincare_inequality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    (2 / (Fintype.card ι : ℝ)) * cubeVar f ≤ cubeDirichlet f f := by
  rw [cubeDirichlet_self_eq_totalInfluence, cubeVar_eq_expect_sub_sq]
  exact mul_le_mul_of_nonneg_left (expect_sub_expect_sq_le_totalInfluence f) (by positivity)

/-- Sharpness of the Poincaré constant on `Fin n → Bool` (`n ≥ 1`): no constant `lam > 2 / n`
satisfies the Poincaré inequality. -/
public theorem cube_poincare_const_le {n : ℕ} (hn : 0 < n) {lam : ℝ}
    (hlam : SatisfiesCubePoincare (Fin n) lam) : lam ≤ 2 / (n : ℝ) := by
  let i0 : Fin n := ⟨0, hn⟩
  let f : (Fin n → Bool) → ℝ := chi ℝ {i0}
  have hspec := hlam f
  have hvar : cubeVar f = 1 := by
    rw [cubeVar_eq_expect_sub_sq, expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
    have hcoeff (S : Finset (Fin n)) :
        fourierCoeff f S = if ({i0} : Finset (Fin n)) = S then 1 else 0 :=
      fourierCoeff_chi {i0} S
    simp_rw [hcoeff]
    have hne : ({i0} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty i0
    rw [Finset.sum_eq_single {i0}]
    · simp
    · intro S _ hS
      have hne' : ({i0} : Finset (Fin n)) ≠ S := Ne.symm hS
      simp [hne']
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ({i0} : Finset (Fin n)), hne⟩) h
  have hdir : cubeDirichlet f f = 2 / (n : ℝ) := by
    rw [cubeDirichlet_self_eq_totalInfluence]
    simp [f, totalInfluence_chi]
  rw [hvar, hdir, mul_one] at hspec
  exact hspec

private theorem expect_sumElim {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : (ι ⊕ κ → Bool) → ℝ) :
    𝔼 z : ι ⊕ κ → Bool, F z = 𝔼 x : ι → Bool, 𝔼 y : κ → Bool, F (Sum.elim x y) := by
  let e : (ι → Bool) × (κ → Bool) ≃ (ι ⊕ κ → Bool) := (Equiv.sumArrowEquivProdArrow ι κ Bool).symm
  rw [← Fintype.expect_equiv e (fun p ↦ F (e p)) F (fun _ ↦ rfl)]
  have he (p : (ι → Bool) × (κ → Bool)) : e p = Sum.elim p.1 p.2 := by
    ext k; cases k <;> rfl
  simp_rw [he]
  exact Fintype.expect_prod_type _

private theorem cubeEnt_sumElim {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (h : (ι ⊕ κ → Bool) → ℝ) :
    cubeEnt h =
      cubeEnt (fun x : ι → Bool ↦ 𝔼 y : κ → Bool, h (Sum.elim x y)) +
        𝔼 x : ι → Bool, cubeEnt (fun y : κ → Bool ↦ h (Sum.elim x y)) := by
  simp only [cubeEnt_eq_expect_mul_log, expect_sumElim, Finset.expect_sub_distrib]
  ring

private theorem cubeDirichlet_sqrt_expect_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : (ι ⊕ κ → Bool) → ℝ) :
    cubeDirichlet (fun x ↦ √(𝔼 y : κ → Bool, f (Sum.elim x y) ^ 2))
        (fun x ↦ √(𝔼 y : κ → Bool, f (Sum.elim x y) ^ 2)) ≤
      𝔼 y : κ → Bool,
        cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y)) := by
  simp only [cubeDirichlet_eq_expect_flip]
  rw [Finset.expect_comm (s := (Finset.univ : Finset (κ → Bool))) (t := (Finset.univ : Finset ι))]
  refine Finset.expect_le_expect fun i _ ↦ ?_
  rw [Finset.expect_comm (s := (Finset.univ : Finset (κ → Bool)))
    (t := (Finset.univ : Finset (ι → Bool)))]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  set a : (κ → Bool) → ℝ := fun y ↦ f (Sum.elim x y)
  set b : (κ → Bool) → ℝ := fun y ↦ f (Sum.elim (Function.update x i (!x i)) y)
  have hcs : 𝔼 y : κ → Bool, a y * b y ≤ √(𝔼 y, a y ^ 2) * √(𝔼 y, b y ^ 2) := by
    have hsq : (𝔼 y : κ → Bool, a y * b y) ^ 2 ≤ (𝔼 y, a y ^ 2) * (𝔼 y, b y ^ 2) := by
      simp only [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (κ → Bool)) a b
      rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hsum (sq_nonneg _)
    have ha0 : 0 ≤ 𝔼 y : κ → Bool, a y ^ 2 := Finset.expect_nonneg fun y _ ↦ sq_nonneg _
    have hb0 : 0 ≤ 𝔼 y : κ → Bool, b y ^ 2 := Finset.expect_nonneg fun y _ ↦ sq_nonneg _
    rw [← Real.sqrt_mul ha0]
    exact Real.le_sqrt_of_sq_le hsq
  have ha0 : 0 ≤ 𝔼 y : κ → Bool, a y ^ 2 := Finset.expect_nonneg fun y _ ↦ sq_nonneg _
  have hb0 : 0 ≤ 𝔼 y : κ → Bool, b y ^ 2 := Finset.expect_nonneg fun y _ ↦ sq_nonneg _
  have hlhs :
      (√(𝔼 y, a y ^ 2) - √(𝔼 y, b y ^ 2)) * (√(𝔼 y, a y ^ 2) - √(𝔼 y, b y ^ 2)) / 2 =
        ((𝔼 y, a y ^ 2) + (𝔼 y, b y ^ 2) - 2 * (√(𝔼 y, a y ^ 2) * √(𝔼 y, b y ^ 2))) / 2 := by
    have hsqa : √(𝔼 y, a y ^ 2) * √(𝔼 y, a y ^ 2) = 𝔼 y, a y ^ 2 := Real.mul_self_sqrt ha0
    have hsqb : √(𝔼 y, b y ^ 2) * √(𝔼 y, b y ^ 2) = 𝔼 y, b y ^ 2 := Real.mul_self_sqrt hb0
    nlinarith
  have hrhs :
      𝔼 y : κ → Bool, (a y - b y) * (a y - b y) / 2 =
        ((𝔼 y, a y ^ 2) + (𝔼 y, b y ^ 2) - 2 * (𝔼 y, a y * b y)) / 2 := by
    have hpt (y : κ → Bool) : (a y - b y) * (a y - b y) / 2 =
        (a y ^ 2 + b y ^ 2 - 2 * (a y * b y)) / 2 := by ring
    simp_rw [hpt, ← Finset.expect_div, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      ← mul_expect]
  change (√(𝔼 y, a y ^ 2) - √(𝔼 y, b y ^ 2)) * (√(𝔼 y, a y ^ 2) - √(𝔼 y, b y ^ 2)) / 2 ≤
    𝔼 y : κ → Bool, (a y - b y) * (a y - b y) / 2
  rw [hlhs, hrhs]
  linarith

private theorem card_mul_cubeDirichlet_sumElim {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : (ι ⊕ κ → Bool) → ℝ) :
    ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * cubeDirichlet f f =
      (Fintype.card ι : ℝ) *
          (𝔼 y : κ → Bool,
            cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y))) +
        (Fintype.card κ : ℝ) *
          (𝔼 x : ι → Bool,
            cubeDirichlet (fun y ↦ f (Sum.elim x y)) (fun y ↦ f (Sum.elim x y))) := by
  have hcard_sum : ((Fintype.card (ι ⊕ κ) : ℕ) : ℝ) =
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
    simp [Fintype.card_sum]
  have hL :
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * cubeDirichlet f f =
        ∑ k : ι ⊕ κ, 𝔼 z : ι ⊕ κ → Bool,
          (f z - f (Function.update z k (!z k))) * (f z - f (Function.update z k (!z k))) / 2 := by
    by_cases h0 : Fintype.card ι + Fintype.card κ = 0
    · have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right h0)
      have hκ : IsEmpty κ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_left h0)
      have hsum : IsEmpty (ι ⊕ κ) := instIsEmptySum
      simp [cubeDirichlet_eq_expect_flip]
    · rw [cubeDirichlet_eq_expect_flip, Finset.expect_eq_sum_div_card, Finset.card_univ, hcard_sum]
      have hne : ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hne]
  have hR1 :
      (Fintype.card ι : ℝ) *
          (𝔼 y : κ → Bool,
            cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y))) =
        ∑ i : ι, 𝔼 x : ι → Bool, 𝔼 y : κ → Bool,
          (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) *
            (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) / 2 := by
    by_cases h0 : Fintype.card ι = 0
    · have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      rw [h0, Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
    · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp only [cubeDirichlet_eq_expect_flip]
      rw [Finset.expect_comm (s := (Finset.univ : Finset (κ → Bool)))
        (t := (Finset.univ : Finset ι))]
      have hcomm :
          (𝔼 i : ι, 𝔼 y : κ → Bool, 𝔼 x : ι → Bool,
            (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) *
              (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) / 2) =
          𝔼 i : ι, 𝔼 x : ι → Bool, 𝔼 y : κ → Bool,
            (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) *
              (f (Sum.elim x y) - f (Sum.elim (Function.update x i (!x i)) y)) / 2 :=
        Finset.expect_congr rfl fun _ _ ↦
          Finset.expect_comm (s := (Finset.univ : Finset (κ → Bool)))
            (t := (Finset.univ : Finset (ι → Bool))) _
      rw [hcomm, Finset.expect_eq_sum_div_card, Finset.card_univ, mul_div_cancel₀ _ hne]
  have hR2 :
      (Fintype.card κ : ℝ) *
          (𝔼 x : ι → Bool,
            cubeDirichlet (fun y ↦ f (Sum.elim x y)) (fun y ↦ f (Sum.elim x y))) =
        ∑ j : κ, 𝔼 x : ι → Bool, 𝔼 y : κ → Bool,
          (f (Sum.elim x y) - f (Sum.elim x (Function.update y j (!y j)))) *
            (f (Sum.elim x y) - f (Sum.elim x (Function.update y j (!y j)))) / 2 := by
    by_cases h0 : Fintype.card κ = 0
    · have hκ : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
      rw [h0, Nat.cast_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
    · have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp only [cubeDirichlet_eq_expect_flip]
      rw [Finset.expect_comm (s := (Finset.univ : Finset (ι → Bool)))
        (t := (Finset.univ : Finset κ)), Finset.expect_eq_sum_div_card, Finset.card_univ,
        mul_div_cancel₀ _ hne]
  rw [hL, hR1, hR2, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expect_sumElim]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
    have hupd : Function.update (Sum.elim x y) (Sum.inl i) (!(Sum.elim x y (Sum.inl i))) =
        Sum.elim (Function.update x i (!x i)) y := by
      ext k; cases k with
      | inl i' =>
        by_cases hi : i' = i
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      | inr j => simp
    rw [hupd]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [expect_sumElim]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
    have hupd : Function.update (Sum.elim x y) (Sum.inr j) (!(Sum.elim x y (Sum.inr j))) =
        Sum.elim x (Function.update y j (!y j)) := by
      ext k; cases k with
      | inl i => simp
      | inr j' =>
        by_cases hj : j' = j
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    rw [hupd]

private theorem satisfiesCubeLSI_of_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {α : ℝ} (h : SatisfiesCubeLSI ι α) :
    SatisfiesCubeLSI κ α := by
  intro f
  let f' : (ι → Bool) → ℝ := fun x ↦ f (x ∘ e.symm)
  have hspec := h f'
  let E : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hE_apply (x : ι → Bool) : E x = x ∘ e.symm := rfl
  have hent : cubeEnt (fun x ↦ f' x ^ 2) = cubeEnt (fun y ↦ f y ^ 2) := by
    have hE (F : (κ → Bool) → ℝ) : 𝔼 x : ι → Bool, F (x ∘ e.symm) = 𝔼 y : κ → Bool, F y :=
      Fintype.expect_equiv E _ _ fun _ ↦ rfl
    simp only [cubeEnt_eq_expect_mul_log, f']
    rw [hE (fun y ↦ f y ^ 2 * Real.log (f y ^ 2)), hE (fun y ↦ f y ^ 2)]
  have hdir : cubeDirichlet f' f' = cubeDirichlet f f := by
    rw [cubeDirichlet_eq_expect_flip, cubeDirichlet_eq_expect_flip]
    refine Fintype.expect_equiv e _ _ fun i ↦ ?_
    refine Fintype.expect_equiv E _ _ fun x ↦ ?_
    have hupd : (Function.update x i (!x i)) ∘ e.symm =
        Function.update (x ∘ e.symm) (e i) (!(x ∘ e.symm) (e i)) := by
      ext j
      by_cases hj : j = e i
      · subst hj; simp
      · have hne : e.symm j ≠ i := fun h0 ↦ hj (by rw [← h0, e.apply_symm_apply])
        simp [Function.update_of_ne hj, Function.update_of_ne hne]
    simp only [f', hE_apply, hupd]
  rwa [hent, hdir] at hspec

/-- Tensoring of the log-Sobolev inequality across a sum of coordinate types `ι ⊕ κ`:
if `ι` has LSI constant `α > 0` and `κ` has LSI constant `β > 0`, then
`Ent(f ^ 2) ≤ (1 / α) 𝔼_y 𝔻_ι(f(·, y)) + (1 / β) 𝔼_x 𝔻_κ(f(x, ·))`. -/
public theorem cubeEnt_sumElim_le_dirichlet {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (hα : SatisfiesCubeLSI ι α) (hβ : SatisfiesCubeLSI κ β) (f : (ι ⊕ κ → Bool) → ℝ) :
    cubeEnt (fun z ↦ f z ^ 2) ≤
      (1 / α) * (𝔼 y : κ → Bool,
          cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y))) +
        (1 / β) * (𝔼 x : ι → Bool,
          cubeDirichlet (fun y ↦ f (Sum.elim x y)) (fun y ↦ f (Sum.elim x y))) := by
  let g : (ι → Bool) → ℝ := fun x ↦ √(𝔼 y : κ → Bool, f (Sum.elim x y) ^ 2)
  have hg_sq (x : ι → Bool) : g x ^ 2 = 𝔼 y : κ → Bool, f (Sum.elim x y) ^ 2 :=
    Real.sq_sqrt (Finset.expect_nonneg fun y _ ↦ sq_nonneg _)
  rw [cubeEnt_sumElim (fun z ↦ f z ^ 2)]
  have h1 : cubeEnt (fun x ↦ 𝔼 y : κ → Bool, f (Sum.elim x y) ^ 2) ≤
      (1 / α) * cubeDirichlet g g := by
    have hspec := hα g
    simp_rw [hg_sq] at hspec
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hα0]
    exact hspec
  have h1' : (1 / α) * cubeDirichlet g g ≤
      (1 / α) * 𝔼 y : κ → Bool,
        cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y)) :=
    mul_le_mul_of_nonneg_left (cubeDirichlet_sqrt_expect_le f) (by positivity)
  have h2 : 𝔼 x : ι → Bool, cubeEnt (fun y ↦ f (Sum.elim x y) ^ 2) ≤
      (1 / β) * 𝔼 x : ι → Bool,
        cubeDirichlet (fun y ↦ f (Sum.elim x y)) (fun y ↦ f (Sum.elim x y)) := by
    rw [mul_expect]
    refine Finset.expect_le_expect fun x _ ↦ ?_
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hβ0]
    exact hβ (fun y ↦ f (Sum.elim x y))
  linarith

/-- **Hypercube log-Sobolev inequality for every dimension `n ≥ 1`**:
`(1 / n) Ent(f ^ 2) ≤ 𝔻(f, f)` for all `f : (Fin n → Bool) → ℝ`. -/
public theorem cube_logSobolev_inequality (n : ℕ) (hn : 0 < n) :
    SatisfiesCubeLSI (Fin n) (1 / (n : ℝ)) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simpa using twoPoint_logSobolev
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have hih := ih hk
      have hsum : SatisfiesCubeLSI (Fin (k + 1) ⊕ Fin 1) (1 / ((k + 2 : ℕ) : ℝ)) := by
        intro f
        have h1 : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < 1 := zero_lt_one
        have hten := cubeEnt_sumElim_le_dirichlet h1 h2 hih twoPoint_logSobolev f
        have hcard := card_mul_cubeDirichlet_sumElim f
        simp only [Fintype.card_fin] at hcard
        have hinv1 : (1 : ℝ) / (1 / ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) := by simp
        rw [hinv1, div_one, one_mul] at hten
        have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        rw [one_div, inv_mul_eq_div, div_le_iff₀' hpos]
        have heq : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
        have hcard' : ((k + 2 : ℕ) : ℝ) * cubeDirichlet f f =
            ((k + 1 : ℕ) : ℝ) *
                (𝔼 y : Fin 1 → Bool,
                  cubeDirichlet (fun x ↦ f (Sum.elim x y)) (fun x ↦ f (Sum.elim x y))) +
              (1 : ℝ) *
                (𝔼 x : Fin (k + 1) → Bool,
                  cubeDirichlet (fun y ↦ f (Sum.elim x y)) (fun y ↦ f (Sum.elim x y))) := by
          simpa [heq] using hcard
        linarith
      exact satisfiesCubeLSI_of_equiv finSumFinEquiv hsum

/-- **General bound `α ≤ λ / 2`** (`main.tex:125–132`): any log-Sobolev constant `α` implies
the Poincaré inequality with constant `2 α`: `2 * α * Var(g) ≤ 𝔻(g, g)`. -/
public theorem logSobolev_implies_poincare {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : SatisfiesCubeLSI ι α) (g : (ι → Bool) → ℝ) :
    2 * α * cubeVar g ≤ cubeDirichlet g g := by
  let M : ℝ := ∑ x : ι → Bool, |g x| + 1
  have hM : 0 < M := by positivity
  have hg_bound (x : ι → Bool) : |g x| < M := by
    have hle : |g x| ≤ ∑ y : ι → Bool, |g y| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (g y)) (Finset.mem_univ x)
    linarith
  have hpos_eps : ∀ ε : ℝ, |ε| < M⁻¹ → ∀ x : ι → Bool, 0 < 1 + ε * g x := by
    intro ε hε x
    have hmul : |ε * g x| < 1 := by
      rw [abs_mul]
      calc |ε| * |g x| < M⁻¹ * M := by
            rcases eq_or_lt_of_le (abs_nonneg (g x)) with hg0 | hgpos
            · rw [← hg0, mul_zero]; positivity
            · exact mul_lt_mul'' hε (hg_bound x) (abs_nonneg _) (abs_nonneg _)
        _ = 1 := inv_mul_cancel₀ hM.ne'
    linarith [(abs_lt.mp hmul).1]
  let E : ℝ → ℝ := fun ε ↦ cubeEnt (fun x ↦ (1 + ε * g x) ^ 2)
  have hD (ε : ℝ) : cubeDirichlet (fun x ↦ 1 + ε * g x) (fun x ↦ 1 + ε * g x) =
      ε ^ 2 * cubeDirichlet g g := by
    simp only [cubeDirichlet_eq_expect_flip, mul_expect]
    refine Finset.expect_congr rfl fun i _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
    ring
  have hineq (ε : ℝ) : α * E ε ≤ ε ^ 2 * cubeDirichlet g g := by
    simpa only [hD] using hα (fun x ↦ 1 + ε * g x)
  let E' : ℝ → ℝ := fun ε ↦
    (𝔼 x, 2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) -
      (𝔼 x, 2 * g x * (1 + ε * g x)) * (Real.log (𝔼 x, (1 + ε * g x) ^ 2) + 1)
  have hE_deriv : ∀ ε, |ε| < M⁻¹ → HasDerivAt E (E' ε) ε := by
    intro ε hε
    have h1 (x : ι → Bool) :
        HasDerivAt (fun t ↦ (1 + t * g x) ^ 2) (2 * g x * (1 + ε * g x)) ε := by
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (g x)).const_add 1
      convert hl.pow 2 using 1
      ring
    have h2 (x : ι → Bool) :
        HasDerivAt (fun t ↦ (1 + t * g x) ^ 2 * Real.log ((1 + t * g x) ^ 2))
          (2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) ε := by
      have hp : (1 + ε * g x) ^ 2 ≠ 0 := pow_ne_zero 2 (hpos_eps ε hε x).ne'
      have hlog := (h1 x).log hp
      convert (h1 x).mul hlog using 1
      field_simp [hp]
    have hsum1 : HasDerivAt (fun t ↦ 𝔼 x, (1 + t * g x) ^ 2 * Real.log ((1 + t * g x) ^ 2))
        (𝔼 x, 2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) ε := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ h2 x).div_const _
    have hmean_d : HasDerivAt (fun t ↦ 𝔼 x, (1 + t * g x) ^ 2)
        (𝔼 x, 2 * g x * (1 + ε * g x)) ε := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ h1 x).div_const _
    have hmean_pos : 0 < 𝔼 x : ι → Bool, (1 + ε * g x) ^ 2 :=
      Finset.expect_pos (fun x _ ↦ sq_pos_of_pos (hpos_eps ε hε x)) Finset.univ_nonempty
    have hlog_m := hmean_d.log hmean_pos.ne'
    have hprod :
        HasDerivAt (fun t ↦ (𝔼 x, (1 + t * g x) ^ 2) * Real.log (𝔼 x, (1 + t * g x) ^ 2))
          ((𝔼 x, 2 * g x * (1 + ε * g x)) * (Real.log (𝔼 x, (1 + ε * g x) ^ 2) + 1)) ε := by
      have hm_ne : (𝔼 x : ι → Bool, (1 + ε * g x) ^ 2) ≠ 0 := hmean_pos.ne'
      convert hmean_d.mul hlog_m using 1
      rw [mul_div_cancel₀ _ hm_ne]
      ring
    exact hsum1.sub hprod
  have hE'_deriv0 : HasDerivAt E' (4 * cubeVar g) 0 := by
    have hpt (x : ι → Bool) :
        HasDerivAt (fun t ↦ 2 * g x * (1 + t * g x) * (Real.log ((1 + t * g x) ^ 2) + 1))
          (6 * g x ^ 2) 0 := by
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      have ha : HasDerivAt (fun t ↦ 2 * g x * (1 + t * g x)) (2 * g x ^ 2) 0 := by
        convert hl.const_mul (2 * g x) using 1; ring
      have hsq : HasDerivAt (fun t ↦ (1 + t * g x) ^ 2) (2 * g x) 0 := by
        convert hl.pow 2 using 1
        ring
      have hb : HasDerivAt (fun t ↦ Real.log ((1 + t * g x) ^ 2) + 1) (2 * g x) 0 := by
        have hlog := hsq.log (by norm_num : ((1 + 0 * g x) ^ 2 : ℝ) ≠ 0)
        convert hlog.add_const 1 using 1
        norm_num
      convert ha.mul hb using 1
      norm_num
      ring
    have h1 : HasDerivAt
        (fun t ↦ 𝔼 x, 2 * g x * (1 + t * g x) * (Real.log ((1 + t * g x) ^ 2) + 1))
        (𝔼 x, 6 * g x ^ 2) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ hpt x).div_const _
    have ha2 : HasDerivAt (fun t ↦ 𝔼 x, 2 * g x * (1 + t * g x)) (𝔼 x, 2 * g x ^ 2) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      refine (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const _
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      convert hl.const_mul (2 * g x) using 1; ring
    have hmean0 : HasDerivAt (fun t ↦ 𝔼 x, (1 + t * g x) ^ 2) (𝔼 x, 2 * g x) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      refine (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const _
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      convert hl.pow 2 using 1
      ring
    have hmean_val : (𝔼 x : ι → Bool, (1 + (0 : ℝ) * g x) ^ 2) = 1 := by simp
    have hb2 : HasDerivAt (fun t ↦ Real.log (𝔼 x, (1 + t * g x) ^ 2) + 1)
        (𝔼 x, 2 * g x) 0 := by
      have hlog := hmean0.log (by rw [hmean_val]; norm_num)
      convert hlog.add_const 1 using 1
      rw [hmean_val]
      simp
    have h2 := ha2.mul hb2
    convert h1.sub h2 using 1
    simp only [zero_mul, add_zero, one_pow, mul_one, ← mul_expect,
      Finset.expect_const Finset.univ_nonempty, Real.log_one, zero_add]
    have hvar : cubeVar g = (𝔼 x, g x ^ 2) - (𝔼 x, g x) ^ 2 := by
      rw [cubeVar_eq_expect_sub_sq]
      have hpt' (x : ι → Bool) :
          (g x - 𝔼 y, g y) ^ 2 = g x ^ 2 - 2 * (𝔼 y, g y) * g x + (𝔼 y, g y) ^ 2 := by ring
      simp_rw [hpt', Finset.expect_add_distrib, Finset.expect_sub_distrib, ← mul_expect]
      rw [Finset.expect_const Finset.univ_nonempty]
      ring
    rw [hvar]
    ring
  have hE0 : E 0 = 0 := by simp [E, cubeEnt_eq_expect_mul_log]
  have hE'0 : E' 0 = 0 := by simp [E']
  have hlim_E' : Filter.Tendsto (fun ε : ℝ ↦ E' ε / (2 * ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * cubeVar g)) := by
    have hslope := hE'_deriv0.tendsto_slope_zero_right
    have hrew : (fun ε : ℝ ↦ E' ε / (2 * ε)) =
        fun ε ↦ (1 / 2) * (ε⁻¹ • (E' (0 + ε) - E' 0)) := by
      ext ε; simp only [zero_add, hE'0, sub_zero, smul_eq_mul]; ring
    rw [hrew]
    have hmul := hslope.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (4 * cubeVar g) = 2 * cubeVar g by ring] at hmul
  have hlim_E : Filter.Tendsto (fun ε : ℝ ↦ E ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * cubeVar g)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo (a := 0) (b := M⁻¹) (by positivity)
      (fun ε hε ↦ hE_deriv ε (by rw [abs_of_pos hε.1]; exact hε.2))
      (fun ε _ ↦ by convert hasDerivAt_pow 2 ε using 1; norm_num)
      (fun ε hε ↦ by linarith [hε.1])
      (by
        have h0 : |(0 : ℝ)| < M⁻¹ := by simp only [abs_zero, inv_pos]; exact hM
        have hc :=
          ((hE_deriv 0 h0).continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
        rwa [hE0] at hc)
      (by
        have hc := ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        simpa using hc)
      hlim_E'
  have hle : Filter.Tendsto (fun ε : ℝ ↦ α * (E ε / ε ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (α * (2 * cubeVar g))) := hlim_E.const_mul α
  have hbound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      α * (E ε / ε ^ 2) ≤ cubeDirichlet g g := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [← mul_div_assoc, div_le_iff₀ hε2]
    linarith [hineq ε]
  have hfin := le_of_tendsto hle hbound
  linarith

/-- Sharpness of `α = 1 / n` on `Fin n → Bool` (`n ≥ 1`): every valid log-Sobolev constant
satisfies `α ≤ 1 / n`. -/
public theorem cube_logSobolev_const_le {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : SatisfiesCubeLSI (Fin n) α) : α ≤ 1 / (n : ℝ) := by
  have hpoin : SatisfiesCubePoincare (Fin n) (2 * α) := fun g ↦ logSobolev_implies_poincare hα g
  have hle := cube_poincare_const_le hn hpoin
  have hdiv : (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
  linarith

/-- **Exact log-Sobolev constant of the discrete cube `{-1, 1}^n`** (`main.tex:122, 229`):
for every `n ≥ 1`, `cubeLogSobolevConst n = 1 / n`. -/
public theorem cubeLogSobolevConst_eq {n : ℕ} (hn : 0 < n) :
    cubeLogSobolevConst n = 1 / (n : ℝ) := by
  rw [cubeLogSobolevConst_eq_sSup]
  apply le_antisymm
  · refine csSup_le ⟨1 / (n : ℝ), cube_logSobolev_inequality n hn⟩ ?_
    intro α hα
    exact cube_logSobolev_const_le hn hα
  · refine le_csSup ?_ (cube_logSobolev_inequality n hn)
    exact ⟨1 / (n : ℝ), fun α hα ↦ cube_logSobolev_const_le hn hα⟩

/-- **Theorem 5 (`thm:tensoring`, `main.tex:225–228`)**: if `α` is the log-Sobolev constant of
`{-1, 1}^n` (`n ≥ 1`), then the log-Sobolev constant of `{-1, 1}^{2n}` is `α / 2`. -/
public theorem cubeLogSobolevConst_double {n : ℕ} (hn : 0 < n) :
    cubeLogSobolevConst (2 * n) = cubeLogSobolevConst n / 2 := by
  rw [cubeLogSobolevConst_eq (by omega : 0 < 2 * n), cubeLogSobolevConst_eq hn]
  push_cast
  ring

end TensoringAndPoincare

/-! ### Theorem 2 (`thm:gross`): Gross's Hypercontractivity Equivalence -/

section GrossTheorem

private theorem abs_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    |noiseOp ρ f x| ≤ noiseOp ρ (fun y ↦ |f y|) x := by
  have hρm : -1 ≤ ρ := by linarith
  have hupper : noiseOp ρ f x ≤ noiseOp ρ (fun y ↦ |f y|) x := by
    have h0 := noiseOp_nonneg hρm hρ1 (g := fun y ↦ |f y| - f y)
      (fun y ↦ sub_nonneg.mpr (le_abs_self _)) x
    rw [show (fun y ↦ |f y| - f y) = fun y ↦ |f y| + (-1) * f y by ext y; ring,
      noiseOp_add, noiseOp_const_mul] at h0
    linarith
  have hlower : -noiseOp ρ f x ≤ noiseOp ρ (fun y ↦ |f y|) x := by
    have h0 := noiseOp_nonneg hρm hρ1 (g := fun y ↦ |f y| + f y)
      (fun y ↦ by linarith [neg_le_abs (f y)]) x
    rw [noiseOp_add] at h0
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **Gross's hypercontractivity implication (`thm:gross`, `main.tex:145–177`, `⇐` direction)**:
if `α > 0` satisfies the log-Sobolev inequality on `{-1, 1}^n` (`n ≥ 1`), `1 < p ≤ q`,
`0 < ρ ≤ 1`, and `ρ ^ (-2 α n) ≥ (q - 1) / (p - 1)`, then `‖T_ρ f‖_q ≤ ‖f‖_p` for every `f`. -/
public theorem gross_hypercontractivity_of_logSobolev {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α)
    (hα : SatisfiesCubeLSI (Fin n) α) {p q ρ : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hcond : (q - 1) / (p - 1) ≤ ρ ^ (-(2 * α * (n : ℝ)))) :
    NoiseOpContracts (Fin n) ρ p q := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set q₀ : ℝ := 1 + (p - 1) * ρ ^ (-(2 * α * (n : ℝ)))
  have hq_le_q₀ : q ≤ q₀ := by
    have := (div_le_iff₀ (sub_pos.mpr hp)).mp hcond
    linarith
  have hq_pos : 0 < q := by linarith
  have hpos_case : ∀ f : (Fin n → Bool) → ℝ, (∀ x, 0 < f x) →
      lpNorm q₀ (noiseOp ρ f) ≤ lpNorm p f := by
    intro f hf
    let Q : ℝ → ℝ := fun r ↦ 1 + (p - 1) * r ^ (-(2 * α * (n : ℝ)))
    let G : ℝ → ℝ := fun r ↦ 𝔼 x : Fin n → Bool, noiseOp r f x ^ Q r
    let Φ : ℝ → ℝ := fun r ↦ G r ^ (Q r)⁻¹
    have hQ_gt_one (r : ℝ) (hr0 : 0 < r) : 1 < Q r := by
      have hpow : 0 < r ^ (-(2 * α * (n : ℝ))) := Real.rpow_pos_of_pos hr0 _
      have : 0 < (p - 1) * r ^ (-(2 * α * (n : ℝ))) := mul_pos (sub_pos.mpr hp) hpow
      linarith
    have hQ_deriv (r : ℝ) (hr0 : 0 < r) :
        HasDerivAt Q (-(2 * α * (n : ℝ)) * (Q r - 1) / r) r := by
      have hd := (Real.hasDerivAt_rpow_const (p := -(2 * α * (n : ℝ))) (Or.inl hr0.ne')).const_mul
        (p - 1)
      convert hd.const_add 1 using 1
      have hsub : -(2 * α * (n : ℝ)) - 1 = -(2 * α * (n : ℝ)) + (-1) := by ring
      rw [hsub, Real.rpow_add hr0, Real.rpow_neg_one]
      simp only [Q]
      field_simp [hr0.ne']
      ring
    have hu_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : Fin n → Bool) :
        0 < noiseOp r f x := noiseOp_pos (by linarith) hr1 hf x
    have hG_pos (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < G r :=
      Finset.expect_pos (fun x _ ↦ Real.rpow_pos_of_pos (hu_pos r hr0 hr1 x) _) Finset.univ_nonempty
    have hΦ_deriv : ∀ r ∈ Set.Icc ρ 1, ∃ d : ℝ, HasDerivAt Φ d r ∧ 0 ≤ d := by
      intro r ⟨hrρ, hr1⟩
      have hr0 : 0 < r := lt_of_lt_of_le hρ0 hrρ
      have hQr1 : 1 < Q r := hQ_gt_one r hr0
      have hQr0 : 0 < Q r := by linarith
      set Q' : ℝ := -(2 * α * (n : ℝ)) * (Q r - 1) / r
      have hQd : HasDerivAt Q Q' r := hQ_deriv r hr0
      have hterm_d (x : Fin n → Bool) :
          HasDerivAt (fun t ↦ noiseOp t f x ^ Q t)
            (Q r * noiseOp r f x ^ (Q r - 1) * deriv (fun t ↦ noiseOp t f x) r +
              Q' * (noiseOp r f x ^ Q r * Real.log (noiseOp r f x))) r := by
        have hu_d : HasDerivAt (fun t ↦ noiseOp t f x) (deriv (fun t ↦ noiseOp t f x) r) r :=
          (hasDerivAt_noiseOp f r x).deriv ▸ hasDerivAt_noiseOp f r x
        have hcomp := hu_d.rpow hQd (hu_pos r hr0.le hr1 x)
        convert hcomp using 1
        ring
      set G' : ℝ :=
        Q r * (𝔼 x, noiseOp r f x ^ (Q r - 1) * deriv (fun t ↦ noiseOp t f x) r) +
          Q' * (𝔼 x, noiseOp r f x ^ Q r * Real.log (noiseOp r f x))
      have hGd : HasDerivAt G G' r := by
        have hsum : HasDerivAt (fun t ↦ 𝔼 x, noiseOp t f x ^ Q t)
            (𝔼 x, (Q r * noiseOp r f x ^ (Q r - 1) * deriv (fun t ↦ noiseOp t f x) r +
              Q' * (noiseOp r f x ^ Q r * Real.log (noiseOp r f x)))) r := by
          simp only [Finset.expect_eq_sum_div_card]
          exact (HasDerivAt.fun_sum fun x _ ↦ hterm_d x).div_const _
        convert hsum using 1
        simp only [G', Finset.expect_add_distrib, ← mul_expect, mul_assoc]
      have hinvQ : HasDerivAt (fun t ↦ (Q t)⁻¹) (-Q' / Q r ^ 2) r :=
        hQd.inv hQr0.ne'
      have hΦd := hGd.rpow hinvQ (hG_pos r hr0.le hr1)
      refine ⟨_, hΦd, ?_⟩
      set u : (Fin n → Bool) → ℝ := noiseOp r f
      have hu_nonneg (x : Fin n → Bool) : 0 ≤ u x := (hu_pos r hr0.le hr1 x).le
      have hpref_pos : 0 < G r ^ ((Q r)⁻¹ - 1) / Q r ^ 2 :=
        div_pos (Real.rpow_pos_of_pos (hG_pos r hr0.le hr1) _) (sq_pos_of_pos hQr0)
      have hfact :
          G' * (Q r)⁻¹ * G r ^ ((Q r)⁻¹ - 1) +
              -Q' / Q r ^ 2 * G r ^ (Q r)⁻¹ * Real.log (G r) =
            (G r ^ ((Q r)⁻¹ - 1) / Q r ^ 2) * (Q r * G' - Q' * G r * Real.log (G r)) := by
        have hG_eq : G r ^ (Q r)⁻¹ = G r ^ ((Q r)⁻¹ - 1) * G r := by
          rw [← Real.rpow_add_one (hG_pos r hr0.le hr1).ne']
          ring_nf
        rw [hG_eq]
        field_simp [hQr0.ne']
        ring
      rw [hfact]
      refine mul_nonneg hpref_pos.le ?_
      have hlem3 :
          𝔼 x : Fin n → Bool, u x ^ (Q r - 1) * deriv (fun t ↦ noiseOp t f x) r =
            ((n : ℝ) / (2 * r)) * cubeDirichlet (fun x ↦ u x ^ (Q r - 1)) u := by
        have h := cubeInner_deriv_noiseOp f (fun x ↦ u x ^ (Q r - 1)) hr0.ne'
        simpa only [cubeInner_eq_expect, u, Fintype.card_fin] using h
      have hent_eq :
          Q r * (𝔼 x : Fin n → Bool, u x ^ Q r * Real.log (u x)) - G r * Real.log (G r) =
            cubeEnt (fun x ↦ u x ^ Q r) := by
        have hlog (x : Fin n → Bool) :
            u x ^ Q r * Real.log (u x ^ Q r) = Q r * (u x ^ Q r * Real.log (u x)) := by
          rw [Real.log_rpow (hu_pos r hr0.le hr1 x)]
          ring
        simp only [cubeEnt_eq_expect_mul_log, G]
        change Q r * (𝔼 x : Fin n → Bool, u x ^ Q r * Real.log (u x)) -
            (𝔼 x : Fin n → Bool, u x ^ Q r) * Real.log (𝔼 x : Fin n → Bool, u x ^ Q r) =
          (𝔼 x : Fin n → Bool, u x ^ Q r * Real.log (u x ^ Q r)) -
            (𝔼 x : Fin n → Bool, u x ^ Q r) * Real.log (𝔼 x : Fin n → Bool, u x ^ Q r)
        simp_rw [hlog, ← mul_expect]
      have halg :
          Q r * G' - Q' * G r * Real.log (G r) =
            Q' * cubeEnt (fun x ↦ u x ^ Q r) +
              ((n : ℝ) * Q r ^ 2 / (2 * r)) * cubeDirichlet u (fun x ↦ u x ^ (Q r - 1)) := by
        rw [← hent_eq, cubeDirichlet_comm u (fun x ↦ u x ^ (Q r - 1))]
        dsimp only [G', G, u] at hlem3 ⊢
        rw [hlem3]
        ring
      rw [halg]
      have hlem4 := cubeDirichlet_rpow_ge u hu_nonneg hQr1
      have hlsi := hα (fun x ↦ u x ^ (Q r / 2))
      have hsq_eq : (fun x ↦ (u x ^ (Q r / 2)) ^ 2) = fun x ↦ u x ^ Q r := by
        ext x
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_nonneg x)]
        congr 1; push_cast; ring
      rw [hsq_eq] at hlsi
      have hcoeff :
          ((n : ℝ) * Q r ^ 2 / (2 * r)) * (4 * (Q r - 1) / Q r ^ 2) =
            2 * (n : ℝ) * (Q r - 1) / r := by
        field_simp [hQr0.ne', hr0.ne']
        norm_num
      have hstep1 :
          (2 * (n : ℝ) * (Q r - 1) / r) *
              cubeDirichlet (fun x ↦ u x ^ (Q r / 2)) (fun x ↦ u x ^ (Q r / 2)) ≤
            ((n : ℝ) * Q r ^ 2 / (2 * r)) * cubeDirichlet u (fun x ↦ u x ^ (Q r - 1)) := by
        rw [← hcoeff, mul_assoc]
        exact mul_le_mul_of_nonneg_left hlem4 (by positivity)
      have hstep2 :
          -Q' * cubeEnt (fun x ↦ u x ^ Q r) ≤
            (2 * (n : ℝ) * (Q r - 1) / r) *
              cubeDirichlet (fun x ↦ u x ^ (Q r / 2)) (fun x ↦ u x ^ (Q r / 2)) := by
        have hQ'_eq : -Q' = (2 * (n : ℝ) * (Q r - 1) / r) * α := by
          simp only [Q']; ring
        rw [hQ'_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hlsi (by positivity)
      linarith
    have hΦ_mono : MonotoneOn Φ (Set.Icc ρ 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ρ 1) ?_ ?_ ?_
      · intro r hr
        obtain ⟨d, hd, _⟩ := hΦ_deriv r hr
        exact hd.continuousAt.continuousWithinAt
      · intro r hr
        obtain ⟨d, hd, _⟩ := hΦ_deriv r (interior_subset hr)
        exact hd.differentiableAt.differentiableWithinAt
      · intro r hr
        obtain ⟨d, hd, hd0⟩ := hΦ_deriv r (interior_subset hr)
        rw [hd.deriv]
        exact hd0
    have hle := hΦ_mono ⟨le_rfl, hρ1⟩ ⟨hρ1, le_rfl⟩ hρ1
    have hΦρ : Φ ρ = lpNorm q₀ (noiseOp ρ f) := by
      rw [lpNorm_of_nonneg q₀ (fun x ↦ (hu_pos ρ hρ0.le hρ1 x).le)]
    have hΦ1 : Φ 1 = lpNorm p f := by
      rw [lpNorm_of_nonneg p (fun x ↦ (hf x).le)]
      simp only [Φ, G, Q, Real.one_rpow, mul_one, add_sub_cancel, noiseOp_one]
    rwa [hΦρ, hΦ1] at hle
  intro f
  have h1 : lpNorm q (noiseOp ρ f) ≤ lpNorm q₀ (noiseOp ρ f) :=
    lpNorm_le_lpNorm_of_exponent_le hq_pos hq_le_q₀ (noiseOp ρ f)
  have h2 : lpNorm q₀ (noiseOp ρ f) ≤ lpNorm q₀ (noiseOp ρ (fun y ↦ |f y|)) := by
    have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hq_pos hq_le_q₀
    rw [lpNorm, lpNorm_of_nonneg q₀ (noiseOp_nonneg (by linarith) hρ1 fun y ↦ abs_nonneg _)]
    refine Real.rpow_le_rpow (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
      (inv_nonneg.mpr hq₀_pos.le)
    refine Finset.expect_le_expect fun x _ ↦ ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_noiseOp_le hρ0.le hρ1 f x) hq₀_pos.le
  have h3 : lpNorm q₀ (noiseOp ρ (fun y ↦ |f y|)) ≤ lpNorm p f := by
    have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hq_pos hq_le_q₀
    have hp_pos : 0 < p := by linarith
    have heps : ∀ ε : ℝ, 0 < ε →
        lpNorm q₀ (noiseOp ρ (fun y ↦ |f y| + ε)) ≤ lpNorm p (fun y ↦ |f y| + ε) :=
      fun ε hε ↦ hpos_case (fun y ↦ |f y| + ε) (fun y ↦ by linarith [abs_nonneg (f y)])
    have hlimL : Filter.Tendsto (fun ε : ℝ ↦ lpNorm q₀ (noiseOp ρ (fun y ↦ |f y| + ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpNorm q₀ (noiseOp ρ (fun y ↦ |f y|)))) := by
      have hrew (ε : ℝ) :
          noiseOp ρ (fun y ↦ |f y| + ε) = fun x ↦ noiseOp ρ (fun y ↦ |f y|) x + ε := by
        ext x
        rw [noiseOp_add, noiseOp_const]
      simp_rw [hrew, lpNorm]
      have hc : Continuous (fun ε : ℝ ↦
          (𝔼 x : Fin n → Bool, |noiseOp ρ (fun y ↦ |f y|) x + ε| ^ q₀) ^ q₀⁻¹) := by
        simp_rw [Finset.expect_eq_sum_div_card]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (inv_nonneg.mpr hq₀_pos.le))
        have hsum : Continuous (fun ε : ℝ ↦
            ∑ x : Fin n → Bool, |noiseOp ρ (fun y ↦ |f y|) x + ε| ^ q₀) := by
          refine Finset.induction_on (Finset.univ : Finset (Fin n → Bool)) ?_ ?_
          · simpa using continuous_const
          · intro a s ha ih
            simp_rw [Finset.sum_insert ha]
            exact (((continuous_const.add continuous_id').abs).rpow_const
              fun _ ↦ Or.inr hq₀_pos.le).add ih
        exact hsum.div_const _
      have hc0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      simpa using hc0
    have hlimR : Filter.Tendsto (fun ε : ℝ ↦ lpNorm p (fun y ↦ |f y| + ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpNorm p f)) := by
      have hp_abs : lpNorm p (fun y ↦ |f y|) = lpNorm p f := by simp [lpNorm]
      rw [← hp_abs]
      simp_rw [lpNorm]
      have hc : Continuous (fun ε : ℝ ↦
          (𝔼 x : Fin n → Bool, |(|f x| + ε)| ^ p) ^ p⁻¹) := by
        simp_rw [Finset.expect_eq_sum_div_card]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (inv_nonneg.mpr hp_pos.le))
        have hsum : Continuous (fun ε : ℝ ↦
            ∑ x : Fin n → Bool, |(|f x| + ε)| ^ p) := by
          refine Finset.induction_on (Finset.univ : Finset (Fin n → Bool)) ?_ ?_
          · simpa using continuous_const
          · intro a s ha ih
            simp_rw [Finset.sum_insert ha]
            exact (((continuous_const.add continuous_id').abs).rpow_const
              fun _ ↦ Or.inr hp_pos.le).add ih
        exact hsum.div_const _
      have hc0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      simpa using hc0
    exact le_of_tendsto_of_tendsto hlimL hlimR <| by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact heps ε hε
  linarith

private theorem tendsto_log_twoPoint_lpNorm_div_sq {r : ℝ} (hr : 1 < r) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Real.log (((1 + ε) ^ r + (1 - ε) ^ r) / 2) / (r * ε ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((r - 1) / 2)) := by
  have hr0 : 0 < r := by linarith
  let g : ℝ → ℝ := fun ε ↦ Real.log (((1 + ε) ^ r + (1 - ε) ^ r) / 2) / r
  let g' : ℝ → ℝ := fun ε ↦
    ((1 + ε) ^ (r - 1) - (1 - ε) ^ (r - 1)) / ((1 + ε) ^ r + (1 - ε) ^ r)
  have hg_deriv : ∀ ε ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g' ε) ε := by
    intro ε ⟨hε1, hε2⟩
    have hp1 : 0 < 1 + ε := by linarith
    have hm1 : 0 < 1 - ε := by linarith
    have hsum_pos : 0 < (1 + ε) ^ r + (1 - ε) ^ r := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) (r * (1 + ε) ^ (r - 1)) ε := by
      have hl : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 ε := by simpa using (hasDerivAt_id' ε).const_add 1
      convert hl.rpow_const (Or.inl hp1.ne') using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ r) (-(r * (1 - ε) ^ (r - 1))) ε := by
      have hl : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ε := (hasDerivAt_id' ε).const_sub 1
      convert hl.rpow_const (Or.inl hm1.ne') using 1
      ring
    have havg : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ r + (1 - t) ^ r) / 2)
        ((r * (1 + ε) ^ (r - 1) - r * (1 - ε) ^ (r - 1)) / 2) ε := by
      convert (h1.add h2).div_const 2 using 1
    have hlog := havg.log (div_pos hsum_pos two_pos).ne'
    convert hlog.div_const r using 1
    simp only [g']
    field_simp [hr0.ne', hsum_pos.ne']
  have hg'_deriv0 : HasDerivAt g' (r - 1) 0 := by
    have hl_p : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
    have hl_m : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).const_sub 1
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (r - 1)) (r - 1) 0 := by
      convert hl_p.rpow_const (p := r - 1) (Or.inl (by norm_num)) using 1
      norm_num
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (r - 1)) (-(r - 1)) 0 := by
      convert hl_m.rpow_const (p := r - 1) (Or.inl (by norm_num)) using 1
      norm_num
    have hnum : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (r - 1) - (1 - t) ^ (r - 1)) (2 * (r - 1)) 0 := by
      convert h1.sub h2 using 1; ring
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) r 0 := by
      convert hl_p.rpow_const (p := r) (Or.inl (by norm_num)) using 1
      norm_num
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ r) (-r) 0 := by
      convert hl_m.rpow_const (p := r) (Or.inl (by norm_num)) using 1
      norm_num
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r + (1 - t) ^ r) 0 0 := by
      convert hd1.add hd2 using 1; ring
    have hden0 : ((1 + (0 : ℝ)) ^ r + (1 - 0) ^ r) ≠ 0 := by norm_num
    convert hnum.div hden hden0 using 1
    norm_num
    ring
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hlim_g' : Filter.Tendsto (fun ε : ℝ ↦ g' ε / (2 * ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((r - 1) / 2)) := by
    have hslope := hg'_deriv0.tendsto_slope_zero_right
    have hrew : (fun ε : ℝ ↦ g' ε / (2 * ε)) =
        fun ε ↦ (1 / 2) * (ε⁻¹ • (g' (0 + ε) - g' 0)) := by
      ext ε; simp only [zero_add, hg'0, sub_zero, smul_eq_mul]; ring
    rw [hrew]
    have hmul := hslope.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (r - 1) = (r - 1) / 2 by ring] at hmul
  have hlim_g : Filter.Tendsto (fun ε : ℝ ↦ g ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((r - 1) / 2)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo (a := 0) (b := 1) zero_lt_one
      (fun ε hε ↦ hg_deriv ε ⟨by linarith [hε.1], hε.2⟩)
      (fun ε _ ↦ by convert hasDerivAt_pow 2 ε using 1; norm_num)
      (fun ε hε ↦ by linarith [hε.1])
      (by
        have hc :=
          ((hg_deriv 0 ⟨by norm_num, by norm_num⟩).continuousAt.continuousWithinAt
            (s := Set.Ioi (0 : ℝ))).tendsto
        rwa [hg0] at hc)
      (by
        have hc := ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        simpa using hc)
      hlim_g'
  refine hlim_g.congr fun ε ↦ ?_
  simp only [g, div_div]

private theorem expect_coord_zero {n : ℕ} (hn : 0 < n) (ψ : Bool → ℝ) :
    𝔼 x : Fin n → Bool, ψ (x ⟨0, hn⟩) = (ψ false + ψ true) / 2 := by
  let i0 : Fin n := ⟨0, hn⟩
  let e : (Fin n → Bool) ≃ Bool × ({j : Fin n // j ≠ i0} → Bool) :=
    Equiv.piSplitAt i0 (fun _ : Fin n ↦ Bool)
  rw [show (𝔼 x : Fin n → Bool, ψ (x ⟨0, hn⟩)) = 𝔼 p : Bool × ({j : Fin n // j ≠ i0} → Bool), ψ p.1
    from Fintype.expect_equiv e (fun x ↦ ψ (x ⟨0, hn⟩)) (fun p ↦ ψ p.1) (fun _ ↦ rfl)]
  rw [Fintype.expect_prod_type]
  simp only [Fintype.expect_bool, Finset.expect_const Finset.univ_nonempty]

/-- **Theorem 2 (`thm:gross`, `main.tex:145–147`)**: on the `n`-dimensional hypercube (`n ≥ 1`),
with log-Sobolev constant `α = cubeLogSobolevConst n = 1 / n`, for `1 < p ≤ q` and `0 < ρ ≤ 1`,
`‖T_ρ‖_{p → q} ≤ 1` if and only if `ρ ^ (-2 α n) ≥ (q - 1) / (p - 1)`. -/
public theorem gross_hypercontractivity_iff {n : ℕ} (hn : 0 < n) {p q ρ : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    NoiseOpContracts (Fin n) ρ p q ↔
      (q - 1) / (p - 1) ≤ ρ ^ (-(2 * cubeLogSobolevConst n * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα : cubeLogSobolevConst n = 1 / (n : ℝ) := cubeLogSobolevConst_eq hn
  constructor
  · intro hcon
    have hq : 1 < q := lt_of_lt_of_le hp hpq
    have hq0 : 0 < q := by linarith
    have hp0 : 0 < p := by linarith
    let i0 : Fin n := ⟨0, hn⟩
    have hineq : ∀ ε : ℝ, 0 < ε → ε < 1 →
        Real.log (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) / (q * ε ^ 2) ≤
          Real.log (((1 + ε) ^ p + (1 - ε) ^ p) / 2) / (p * ε ^ 2) := by
      intro ε hε0 hε1
      let f : (Fin n → Bool) → ℝ := fun x ↦ 1 + ε * signVal (x i0)
      have hf_pos (x : Fin n → Bool) : 0 < f x := by
        simp only [f]; cases x i0 <;> simp <;> linarith
      have hTf : noiseOp ρ f = fun x ↦ 1 + (ρ * ε) * signVal (x i0) := by
        have hf_chi : f = fun x ↦ (1 : ℝ) + ε * chi ℝ {i0} x := by
          ext x; simp [f, chi_singleton]
        ext x
        rw [hf_chi, noiseOp_add, noiseOp_const, noiseOp_const_mul, noiseOp_chi]
        simp [chi_singleton]
        ring
      have hTf_pos (x : Fin n → Bool) : 0 < noiseOp ρ f x := by
        rw [hTf]; cases hx : x i0 <;> simp [hx] <;> nlinarith
      have hnorm_f : lpNorm p f = (((1 + ε) ^ p + (1 - ε) ^ p) / 2) ^ p⁻¹ := by
        rw [lpNorm_of_nonneg p (fun x ↦ (hf_pos x).le)]
        congr 1
        have h := expect_coord_zero hn (fun b ↦ (1 + ε * signVal b) ^ p)
        simpa [f, sub_eq_add_neg] using h
      have hnorm_Tf : lpNorm q (noiseOp ρ f) =
          (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) ^ q⁻¹ := by
        rw [lpNorm_of_nonneg q (fun x ↦ (hTf_pos x).le), hTf]
        congr 1
        have h := expect_coord_zero hn (fun b ↦ (1 + ρ * ε * signVal b) ^ q)
        simpa [sub_eq_add_neg] using h
      have hspec := hcon f
      rw [hnorm_Tf, hnorm_f] at hspec
      have hLpos : 0 < (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) ^ q⁻¹ :=
        Real.rpow_pos_of_pos (by
          have : 0 < 1 - ρ * ε := by nlinarith
          have : 0 < 1 + ρ * ε := by nlinarith
          positivity) _
      have hlog := Real.log_le_log hLpos hspec
      rw [Real.log_rpow (by
            have : 0 < 1 - ρ * ε := by nlinarith
            have : 0 < 1 + ρ * ε := by nlinarith
            positivity),
          Real.log_rpow (by
            have : 0 < 1 - ε := by linarith
            have : 0 < 1 + ε := by linarith
            positivity)] at hlog
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have hdiv := div_le_div_of_nonneg_right hlog hε2.le
      have hL_eq : q⁻¹ * Real.log (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) / ε ^ 2 =
          Real.log (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) / (q * ε ^ 2) := by
        field_simp [hq0.ne', hε2.ne']
      have hR_eq : p⁻¹ * Real.log (((1 + ε) ^ p + (1 - ε) ^ p) / 2) / ε ^ 2 =
          Real.log (((1 + ε) ^ p + (1 - ε) ^ p) / 2) / (p * ε ^ 2) := by
        field_simp [hp0.ne', hε2.ne']
      rwa [hL_eq, hR_eq] at hdiv
    have hlimR := tendsto_log_twoPoint_lpNorm_div_sq hp
    have hlimL : Filter.Tendsto
        (fun ε : ℝ ↦ Real.log (((1 + ρ * ε) ^ q + (1 - ρ * ε) ^ q) / 2) / (q * ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ ^ 2 * ((q - 1) / 2))) := by
      have hmap : Filter.Tendsto (fun ε : ℝ ↦ ρ * ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun ε : ℝ ↦ ρ * ε) := by fun_prop
          simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact mul_pos hρ0 hε
      have hcomp := ((tendsto_log_twoPoint_lpNorm_div_sq hq).comp hmap).const_mul (ρ ^ 2)
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Function.comp_apply]
      field_simp [hq0.ne', hρ0.ne', hε.ne']
    have hbound : ρ ^ 2 * ((q - 1) / 2) ≤ (p - 1) / 2 :=
      le_of_tendsto_of_tendsto hlimL hlimR <| by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
        exact hineq ε hε0 hε1
    have hpow_eq : ρ ^ (-(2 * cubeLogSobolevConst n * (n : ℝ))) = (ρ ^ 2)⁻¹ := by
      rw [hα, show -(2 * (1 / (n : ℝ)) * (n : ℝ)) = (-2 : ℝ) by field_simp [hn_pos.ne']]
      rw [Real.rpow_neg hρ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow_eq, div_le_iff₀ (sub_pos.mpr hp), le_inv_mul_iff₀ (sq_pos_of_pos hρ0)]
    linarith
  · intro hcond
    have hα0 : 0 < cubeLogSobolevConst n := by rw [hα]; positivity
    have hlsi : SatisfiesCubeLSI (Fin n) (cubeLogSobolevConst n) := by
      rw [hα]; exact cube_logSobolev_inequality n hn
    exact gross_hypercontractivity_of_logSobolev hn hα0 hlsi hp hpq hρ0 hρ1 hcond

end GrossTheorem

end Papers.arxiv_1101_2913
