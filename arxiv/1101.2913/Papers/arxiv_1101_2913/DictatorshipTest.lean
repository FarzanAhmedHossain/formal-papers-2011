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

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dictatorship Testing with Perfect Completeness (O'Donnell–Wu)

This module formalizes Section 5.1 of Punyashloka Biswal,
*"Hypercontractivity and its applications"* (`arXiv:1101.2913`):

* **Lemma 14 (`main.tex:626–629`)**: `modified_hypercontractivity`,
  `‖T_ρ f‖_q ≤ ‖T_ρ f‖_2^(1 - λ) * ‖f‖_2^λ` for `0 ≤ ρ ≤ 1`, `q ≥ 1`, `0 ≤ λ ≤ 1`, and
  `ρ^λ * √(q - 1) ≤ 1`.
* **Theorem 13 (`thm:perfcomp`, `main.tex:619–623`)**: `owTestAccept_dictator` (perfect
  completeness `c = 1`), `owTestAccept_quasirandom_le` (soundness `≤ 5/8 + (3√2 + 2)√δ` for odd
  `[-1, 1]`-valued `(δ, δ / log(1/δ))`-quasirandom functions), and
  `odonnell_wu_dictatorship_test`.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib Cslib.BitString
open scoped BigOperators

/-! ### Lemma 14: Modified Hypercontractivity (`main.tex:626–629`) -/

section ModifiedHypercontractivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 14 (`main.tex:626–629`)**: if `0 ≤ ρ ≤ 1`, `q ≥ 1`, and `0 ≤ lam ≤ 1` satisfy
`ρ ^ lam * √(q - 1) ≤ 1`, then for all `f : (ι → Bool) → ℝ`,
`‖T_ρ f‖_q ≤ ‖T_ρ f‖_2 ^ (1 - lam) * ‖f‖_2 ^ lam`. -/
public theorem modified_hypercontractivity {ρ q lam : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq : 1 ≤ q) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hcond : ρ ^ lam * √(q - 1) ≤ 1) (f : (ι → Bool) → ℝ) :
    lpNorm q (noiseOp ρ f) ≤ lpNorm 2 (noiseOp ρ f) ^ (1 - lam) * lpNorm 2 f ^ lam := by
  have h2f_nn : 0 ≤ lpNorm 2 f := lpNorm_nonneg 2 f
  have h2T_nn : 0 ≤ lpNorm 2 (noiseOp ρ f) := lpNorm_nonneg 2 _
  rcases eq_or_lt_of_le hρ0 with rfl | hρpos
  · -- Case `ρ = 0`: `T_0 f` is the constant `𝔼 f`, so `‖T_0 f‖_q = |𝔼 f| = ‖T_0 f‖_2 ≤ ‖f‖_2`
    have hconst : noiseOp (0 : ℝ) f = fun _ ↦ 𝔼 x, f x := by
      ext x
      rw [noiseOp_zero]
    have hlp_const (r : ℝ) (hr : 0 < r) : lpNorm r (noiseOp (0 : ℝ) f) = |𝔼 x, f x| := by
      rw [hconst, lpNorm]
      simp_rw [Finset.expect_const Finset.univ_nonempty]
      rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hr.ne', Real.rpow_one]
    rw [hlp_const q (by linarith), hlp_const 2 two_pos]
    have hle2 : |𝔼 x, f x| ≤ lpNorm 2 f := by
      have hsq : |𝔼 x, f x| ^ 2 ≤ lpNorm 2 f ^ 2 := by
        rw [sq_abs, lpNorm_two_sq]
        exact Finset.sq_expect_le_expect_sq Finset.univ f
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) h2f_nn two_ne_zero).mp hsq
    have hsplit : |𝔼 x, f x| = |𝔼 x, f x| ^ (1 - lam) * |𝔼 x, f x| ^ lam := by
      rcases eq_or_lt_of_le (abs_nonneg (𝔼 x, f x)) with h0 | hpos
      · rw [← h0]
        rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
        · simp
        · rw [Real.zero_rpow hlam_pos.ne', mul_zero]
      · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
    conv_lhs => rw [hsplit]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hle2 hlam0)
      (Real.rpow_nonneg (abs_nonneg _) _)
  · -- Case `0 < ρ ≤ 1`: Step 1, `‖T_ρ f‖_q ≤ ‖T_{ρ^(1 - lam)} f‖_2`
    have hstep1 : lpNorm q (noiseOp ρ f) ≤ lpNorm 2 (noiseOp (ρ ^ (1 - lam)) f) := by
      by_cases hq2 : 2 ≤ q
      · have hsplit : noiseOp ρ f = noiseOp (ρ ^ lam) (noiseOp (ρ ^ (1 - lam)) f) := by
          rw [noiseOp_noiseOp, ← Real.rpow_add hρpos, add_sub_cancel, Real.rpow_one]
        rw [hsplit]
        have hsqrt_pos : 0 < √(q - 1) := Real.sqrt_pos.mpr (by linarith)
        have hcond' : ρ ^ lam ≤ (√(q - 1))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hsqrt_pos]
          exact hcond
        exact lpNorm_noiseOp_le_lpNorm_two hq2 (Real.rpow_nonneg hρpos.le lam) hcond' _
      · have hqlt : q ≤ 2 := le_of_not_ge hq2
        have hmono := lpNorm_le_lpNorm_of_exponent_le (by linarith : 0 < q) hqlt (noiseOp ρ f)
        refine hmono.trans ?_
        have hsq : lpNorm 2 (noiseOp ρ f) ^ 2 ≤ lpNorm 2 (noiseOp (ρ ^ (1 - lam)) f) ^ 2 := by
          rw [lpNorm_two_sq, lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq,
            expect_sq_eq_sum_fourierCoeff_sq]
          refine Finset.sum_le_sum fun S _ ↦ ?_
          rw [fourierCoeff_noiseOp, fourierCoeff_noiseOp, mul_pow, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle_base : ρ ≤ ρ ^ (1 - lam) := by
            conv_lhs => rw [← Real.rpow_one ρ]
            exact Real.rpow_le_rpow_of_exponent_ge hρpos hρ1 (by linarith)
          exact pow_le_pow_left₀ (pow_nonneg hρpos.le _)
            (pow_le_pow_left₀ hρpos.le hle_base _) 2
        exact (pow_le_pow_iff_left₀ (lpNorm_nonneg 2 _) (lpNorm_nonneg 2 _) two_ne_zero).mp hsq
    -- Step 2: `‖T_{ρ^(1 - lam)} f‖_2 ≤ ‖T_ρ f‖_2 ^ (1 - lam) * ‖f‖_2 ^ lam` via Parseval + Hölder
    have hstep2 :
        lpNorm 2 (noiseOp (ρ ^ (1 - lam)) f) ≤
          lpNorm 2 (noiseOp ρ f) ^ (1 - lam) * lpNorm 2 f ^ lam := by
      rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
      · simp
      · rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt1
        · simp [noiseOp_one]
        · have h1ml : 0 < 1 - lam := by linarith
          have hconj : Real.HolderConjugate (1 - lam)⁻¹ lam⁻¹ := by
            rw [Real.holderConjugate_iff]
            exact ⟨one_lt_inv_iff₀.mpr ⟨h1ml, by linarith⟩, by simp⟩
          have hholder :=
            Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Finset ι))
              (fun S ↦ ((ρ ^ #S * fourierCoeff f S) ^ 2) ^ (1 - lam))
              (fun S ↦ (fourierCoeff f S ^ 2) ^ lam) hconj
          have hLHS_eq :
              (∑ S : Finset ι,
                  ((ρ ^ #S * fourierCoeff f S) ^ 2) ^ (1 - lam) * (fourierCoeff f S ^ 2) ^ lam) =
                lpNorm 2 (noiseOp (ρ ^ (1 - lam)) f) ^ 2 := by
            rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [fourierCoeff_noiseOp, mul_pow, mul_pow]
            rcases eq_or_ne (fourierCoeff f S) 0 with hfS | hfS
            · simp [hfS, Real.zero_rpow hlam_pos.ne']
            · have hfS2 : 0 < fourierCoeff f S ^ 2 := sq_pos_of_ne_zero hfS
              have hρS2 : 0 < (ρ ^ #S) ^ 2 := pow_pos (pow_pos hρpos _) 2
              rw [Real.mul_rpow hρS2.le hfS2.le, mul_assoc, ← Real.rpow_add hfS2, sub_add_cancel,
                Real.rpow_one]
              congr 1
              have hL : ((ρ ^ #S) ^ 2) ^ (1 - lam) = ρ ^ ((#S : ℝ) * 2 * (1 - lam)) := by
                rw [← Real.rpow_natCast ρ #S, ← Real.rpow_natCast (ρ ^ (#S : ℝ)) 2,
                  ← Real.rpow_mul hρpos.le, ← Real.rpow_mul hρpos.le]
                push_cast
                rfl
              have hR : ((ρ ^ (1 - lam)) ^ #S) ^ 2 = ρ ^ ((1 - lam) * (#S : ℝ) * 2) := by
                rw [← Real.rpow_natCast (ρ ^ (1 - lam)) #S, ← Real.rpow_mul hρpos.le,
                  ← Real.rpow_natCast (ρ ^ ((1 - lam) * (#S : ℝ))) 2, ← Real.rpow_mul hρpos.le]
                push_cast
                rfl
              rw [hL, hR]
              congr 1
              ring
          have hRHS1 :
              (∑ S : Finset ι,
                  |((ρ ^ #S * fourierCoeff f S) ^ 2) ^ (1 - lam)| ^ (1 - lam)⁻¹) ^
                  (1 / (1 - lam)⁻¹) =
                (lpNorm 2 (noiseOp ρ f) ^ 2) ^ (1 - lam) := by
            rw [one_div, inv_inv, lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
            congr 1
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [fourierCoeff_noiseOp, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _),
              ← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ h1ml.ne', Real.rpow_one]
          have hRHS2 :
              (∑ S : Finset ι, |(fourierCoeff f S ^ 2) ^ lam| ^ lam⁻¹) ^ (1 / lam⁻¹) =
                (lpNorm 2 f ^ 2) ^ lam := by
            rw [one_div, inv_inv, lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
            congr 1
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _),
              ← Real.rpow_mul (sq_nonneg _), mul_inv_cancel₀ hlam_pos.ne', Real.rpow_one]
          rw [hLHS_eq, hRHS1, hRHS2] at hholder
          have hsq :
              lpNorm 2 (noiseOp (ρ ^ (1 - lam)) f) ^ 2 ≤
                (lpNorm 2 (noiseOp ρ f) ^ (1 - lam) * lpNorm 2 f ^ lam) ^ 2 := by
            refine hholder.trans (le_of_eq ?_)
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h2T_nn,
              ← Real.rpow_mul h2f_nn, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul h2T_nn, ← Real.rpow_mul h2f_nn]
            congr 1 <;> congr 1 <;> push_cast <;> ring
          exact (pow_le_pow_iff_left₀ (lpNorm_nonneg 2 _) (by positivity) two_ne_zero).mp hsq
    exact hstep1.trans hstep2

end ModifiedHypercontractivity

/-! ### Theorem 13 (`thm:perfcomp`): O'Donnell–Wu Dictatorship Test (`main.tex:619–759`) -/

section ODonnellWuDictatorshipTest

/-- The Not-Two predicate `NTW` (`main.tex:643–651`), expressed in its multilinear Fourier form
`NTW(a, b, c) = -1/4 - (1/4)(a + b + c) - (1/4)(ab + bc + ac) + (3/4)abc`.
On `{-1, 1}^3`, `NTW(a, b, c) = 1` iff exactly two of `a, b, c` equal `-1`, and `-1` otherwise. -/
@[expose] noncomputable def ntw (a b c : ℝ) : ℝ :=
  -(1 / 4 : ℝ) - (1 / 4 : ℝ) * (a + b + c) - (1 / 4 : ℝ) * (a * b + b * c + a * c) +
    (3 / 4 : ℝ) * (a * b * c)

/-- On `{-1, 1}^3`, `ntw` equals `1` iff exactly two inputs are `-1` (`true`), and `-1`
otherwise (`main.tex:643–651`). -/
public theorem ntw_signVal (a b c : Bool) :
    ntw (signVal a) (signVal b) (signVal c) =
      if (a && b && !c) || (a && !b && c) || (!a && b && c) then (1 : ℝ) else -1 := by
  cases a <;> cases b <;> cases c <;> norm_num [ntw, signVal]

/-- Single-coordinate joint probability weight of the O'Donnell–Wu 3-query test
(`main.tex:653–659`): with probability `1 - δ`, `(x_i, y_i)` are uniform and `z_i = -x_i y_i`;
with probability `δ`, `x_i = y_i = z_i` uniformly. -/
@[expose] noncomputable def owTripleWeight (δ : ℝ) (a b c : Bool) : ℝ :=
  (1 - δ) * (if signVal c = -(signVal a * signVal b) then (1 / 4 : ℝ) else 0) +
    δ * (if a = b ∧ b = c then (1 / 2 : ℝ) else 0)

/-- Product distribution weight on `({-1, 1}^n)^3` for the O'Donnell–Wu 3-query test. -/
@[expose] noncomputable def owJointWeight {n : ℕ} (δ : ℝ) (x y z : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, owTripleWeight δ (x i) (y i) (z i)

/-- Acceptance probability of the O'Donnell–Wu 3-query non-adaptive dictatorship test
(`main.tex:660`): accepts when `NTW(f(x), f(y), f(z)) = -1`, whose indicator on `{-1, 1}` is
`(1 - NTW(f(x), f(y), f(z))) / 2`. -/
@[expose] noncomputable def owTestAccept {n : ℕ} (δ : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
    owJointWeight δ x y z * ((1 - ntw (f x) (f y) (f z)) / 2)

/-- `(ε, δ)`-quasirandomness (`main.tex:604–605`): `f̂(S) ≤ ε` whenever `|S| ≤ 1 / δ`. -/
@[expose] def IsQuasirandom {n : ℕ} (ε δ : ℝ) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), (#S : ℝ) ≤ 1 / δ → fourierCoeff f S ≤ ε

/-- Oddness of a function on the Boolean cube (`main.tex:621`): `f(-x) = -f(x)`. -/
@[expose] def IsOddCubeFn {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x : Fin n → Bool, f (fun i ↦ !x i) = -f x

private theorem sum_triple_swap {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → ℝ) :
    (∑ x : α, ∑ y : β, ∑ z : γ, ∑ s : δ, F x y z s) =
      ∑ s : δ, ∑ x : α, ∑ y : β, ∑ z : γ, F x y z s := by
  calc (∑ x, ∑ y, ∑ z, ∑ s, F x y z s)
      = ∑ x, ∑ y, ∑ s, ∑ z, F x y z s :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x, ∑ s, ∑ y, ∑ z, F x y z s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s, ∑ x, ∑ y, ∑ z, F x y z s := Finset.sum_comm

private theorem sum_triple_prod_factor {n : ℕ} (g : Fin n → Bool → Bool → Bool → ℝ) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        ∏ i : Fin n, g i (x i) (y i) (z i)) =
      ∏ i : Fin n, ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, g i a b c := by
  let e : (Fin n → Bool × Bool × Bool) ≃
      ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2.1, fun i ↦ (f i).2.2)
      invFun := fun p i ↦ (p.1 i, p.2.1 i, p.2.2 i)
      left_inv := fun f ↦ by ext i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have h1 :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          ∏ i : Fin n, g i (x i) (y i) (z i)) =
        ∑ f : Fin n → Bool × Bool × Bool,
          ∏ i : Fin n, g i (f i).1 (f i).2.1 (f i).2.2 := by
    simp_rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv e (fun f ↦ ∏ i, g i (f i).1 (f i).2.1 (f i).2.2)
      (fun p ↦ ∏ i, g i (p.1 i) (p.2.1 i) (p.2.2 i)) fun _ ↦ rfl).symm
  rw [h1]
  have h2 := (Fintype.prod_sum (fun i (t : Bool × Bool × Bool) ↦ g i t.1 t.2.1 t.2.2)).symm
  rw [h2]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Fintype.sum_prod_type _

private theorem owTripleWeight_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a b c : Bool) :
    0 ≤ owTripleWeight δ a b c := by
  cases a <;> cases b <;> cases c <;> simp only [owTripleWeight, signVal] <;> norm_num <;> linarith

private theorem owJointWeight_nonneg {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x y z : Fin n → Bool) : 0 ≤ owJointWeight δ x y z :=
  Finset.prod_nonneg fun i _ ↦ owTripleWeight_nonneg hδ0 hδ1 (x i) (y i) (z i)

private theorem sum_owTripleWeight (δ : ℝ) :
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, owTripleWeight δ a b c = 1 := by
  simp only [Fintype.sum_bool, owTripleWeight, signVal]
  norm_num
  ring

private theorem sum_owJointWeight {n : ℕ} (δ : ℝ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool, owJointWeight δ x y z = 1 := by
  simp only [owJointWeight]
  rw [sum_triple_prod_factor (fun _ a b c ↦ owTripleWeight δ a b c)]
  simp_rw [sum_owTripleWeight]
  simp

/-- **Theorem 13 (Perfect completeness on dictators, `main.tex:660–662`)**:
for every `n : ℕ`, coordinate `i : Fin n`, and parameter `δ : ℝ`, the dictator `x ↦ signVal (x i)`
is accepted with probability `1`. -/
public theorem owTestAccept_dictator {n : ℕ} (δ : ℝ) (i : Fin n) :
    owTestAccept δ (fun x : Fin n → Bool ↦ signVal (x i)) = 1 := by
  rw [owTestAccept]
  have hpt (x y z : Fin n → Bool) :
      owJointWeight δ x y z *
          ((1 - ntw (signVal (x i)) (signVal (y i)) (signVal (z i))) / 2) =
        owJointWeight δ x y z := by
    by_cases h0 : owTripleWeight δ (x i) (y i) (z i) = 0
    · have hj : owJointWeight δ x y z = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hj]
    · have hntw : ntw (signVal (x i)) (signVal (y i)) (signVal (z i)) = -1 := by
        cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
          simp only [hx, hy, hz, owTripleWeight, signVal] at h0
        · norm_num [ntw, signVal]
        · norm_num [ntw, signVal]
        · norm_num [ntw, signVal]
        · norm_num at h0
        · norm_num [ntw, signVal]
        · norm_num at h0
        · norm_num at h0
        · norm_num [ntw, signVal]
      rw [hntw]
      ring
  simp_rw [hpt]
  exact sum_owJointWeight δ

/-- For an odd function `f : (Fin n → Bool) → ℝ`, every even-cardinality Fourier coefficient
vanishes (`main.tex:673`). -/
private theorem fourierCoeff_eq_zero_of_even {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hodd : IsOddCubeFn f) {S : Finset (Fin n)} (hS : Even #S) :
    fourierCoeff f S = 0 := by
  have h1 := fourierCoeff_comp_not f S
  have h2 : (fun x : Fin n → Bool ↦ f fun i ↦ !x i) = fun x ↦ (-1 : ℝ) * f x := by
    ext x
    rw [hodd x, neg_one_mul]
  rw [h2, fourierCoeff_const_mul, hS.neg_one_pow, one_mul, neg_one_mul] at h1
  linarith

private theorem ow_chi_triple_expect {n : ℕ} (δ : ℝ) (S T U : Finset (Fin n)) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        owJointWeight δ x y z * (chi ℝ S x * chi ℝ T y * chi ℝ U z)) =
      ∏ i : Fin n,
        if i ∈ S then
          if i ∈ T then (if i ∈ U then -(1 - δ) else δ)
          else (if i ∈ U then δ else 0)
        else
          if i ∈ T then (if i ∈ U then δ else 0)
          else (if i ∈ U then 0 else 1) := by
  have hpt (x y z : Fin n → Bool) :
      owJointWeight δ x y z * (chi ℝ S x * chi ℝ T y * chi ℝ U z) =
        ∏ i : Fin n,
          owTripleWeight δ (x i) (y i) (z i) *
            ((if i ∈ S then signVal (x i) else 1) *
              (if i ∈ T then signVal (y i) else 1) *
              (if i ∈ U then signVal (z i) else 1)) := by
    rw [owJointWeight, chi_eq_prod_signVal, chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hS : (∏ i ∈ S, signVal (x i)) = ∏ i : Fin n, if i ∈ S then signVal (x i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hT : (∏ i ∈ T, signVal (y i)) = ∏ i : Fin n, if i ∈ T then signVal (y i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hU : (∏ i ∈ U, signVal (z i)) = ∏ i : Fin n, if i ∈ U then signVal (z i) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hS, hT, hU, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  rw [sum_triple_prod_factor (fun i a b c ↦
    owTripleWeight δ a b c *
      ((if i ∈ S then signVal a else 1) *
        (if i ∈ T then signVal b else 1) *
        (if i ∈ U then signVal c else 1)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U <;>
    simp only [hiS, hiT, hiU, ↓reduceIte, Fintype.sum_bool, owTripleWeight, signVal] <;>
    norm_num <;> ring

private theorem ow_linear_expect {n : ℕ} (δ : ℝ) {f : (Fin n → Bool) → ℝ}
    (hodd : IsOddCubeFn f) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        owJointWeight δ x y z * (f x + f y + f z)) = 0 := by
  have hsingle (a : Fin 3) :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (match a with | 0 => f x | 1 => f y | 2 => f z)) = 0 := by
    have hexp (u : Fin n → Bool) : f u = ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S u := by
      rw [← sum_fourierCoeff_mul_chi f u]
    fin_cases a
    · simp_rw [hexp, Finset.mul_sum]
      rw [sum_triple_swap]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hterm :
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
              owJointWeight δ x y z * (fourierCoeff f S * chi ℝ S x)) =
            fourierCoeff f S *
              (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (chi ℝ S x * chi ℝ ∅ y * chi ℝ ∅ z)) := by
        simp_rw [chi_empty, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hterm, ow_chi_triple_expect]
      by_cases hS : S = ∅
      · rw [hS, fourierCoeff_eq_zero_of_even hodd (by simp), zero_mul]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have hp0 : (∏ j : Fin n,
            if j ∈ S then
              if j ∈ (∅ : Finset (Fin n)) then
                (if j ∈ (∅ : Finset (Fin n)) then -(1 - δ) else δ)
              else (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
            else
              if j ∈ (∅ : Finset (Fin n)) then
                (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
              else (if j ∈ (∅ : Finset (Fin n)) then 0 else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hp0, mul_zero]
    · simp_rw [hexp, Finset.mul_sum]
      rw [sum_triple_swap]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hterm :
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
              owJointWeight δ x y z * (fourierCoeff f T * chi ℝ T y)) =
            fourierCoeff f T *
              (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (chi ℝ ∅ x * chi ℝ T y * chi ℝ ∅ z)) := by
        simp_rw [chi_empty, one_mul, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hterm, ow_chi_triple_expect]
      by_cases hT : T = ∅
      · rw [hT, fourierCoeff_eq_zero_of_even hodd (by simp), zero_mul]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        have hp0 : (∏ j : Fin n,
            if j ∈ (∅ : Finset (Fin n)) then
              if j ∈ T then (if j ∈ (∅ : Finset (Fin n)) then -(1 - δ) else δ)
              else (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
            else
              if j ∈ T then (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
              else (if j ∈ (∅ : Finset (Fin n)) then 0 else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hp0, mul_zero]
    · simp_rw [hexp, Finset.mul_sum]
      rw [sum_triple_swap]
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      have hterm :
          (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
              owJointWeight δ x y z * (fourierCoeff f U * chi ℝ U z)) =
            fourierCoeff f U *
              (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (chi ℝ ∅ x * chi ℝ ∅ y * chi ℝ U z)) := by
        simp_rw [chi_empty, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          Finset.sum_congr rfl fun z _ ↦ by ring
      rw [hterm, ow_chi_triple_expect]
      by_cases hU : U = ∅
      · rw [hU, fourierCoeff_eq_zero_of_even hodd (by simp), zero_mul]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hU
        have hp0 : (∏ j : Fin n,
            if j ∈ (∅ : Finset (Fin n)) then
              if j ∈ (∅ : Finset (Fin n)) then (if j ∈ U then -(1 - δ) else δ)
              else (if j ∈ U then δ else 0)
            else
              if j ∈ (∅ : Finset (Fin n)) then (if j ∈ U then δ else 0)
              else (if j ∈ U then 0 else 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hp0, mul_zero]
  have hsplit :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x + f y + f z)) =
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * f x) +
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * f y) +
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * f z) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hsingle 0, hsingle 1, hsingle 2]
  ring

private theorem ow_pair_expect_le {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hodd : IsOddCubeFn f) (hf1 : ∀ x, |f x| ≤ 1) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        owJointWeight δ x y z * (f x * f y + f y * f z + f x * f z)) ≤ 3 * δ := by
  have hparseval : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 ≤ 1 :=
    sum_fourierCoeff_sq_le_one_of_abs_le_one hf1 Finset.univ
  have hsum_le : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 * δ ^ #S ≤ δ := by
    calc (∑ S : Finset (Fin n), fourierCoeff f S ^ 2 * δ ^ #S)
        ≤ ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 * δ := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hS : S = ∅
          · rw [hS, fourierCoeff_eq_zero_of_even hodd (by simp)]
            simp
          · have hcard : 1 ≤ #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
            have hpow : δ ^ #S ≤ δ := by
              conv_rhs => rw [← pow_one δ]
              exact pow_le_pow_of_le_one hδ0 hδ1 hcard
            exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = (∑ S : Finset (Fin n), fourierCoeff f S ^ 2) * δ := (Finset.sum_mul ..).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hparseval hδ0
      _ = δ := one_mul δ
  have hpair_xy :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x * f y)) =
        ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 * δ ^ #S := by
    have hexp (u : Fin n → Bool) : f u = ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S u := by
      rw [← sum_fourierCoeff_mul_chi f u]
    have h1 :
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
            owJointWeight δ x y z * (f x * f y)) =
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            fourierCoeff f S * fourierCoeff f T *
              (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (chi ℝ S x * chi ℝ T y * chi ℝ ∅ z)) := by
      have hpt (x y z : Fin n → Bool) :
          owJointWeight δ x y z * (f x * f y) =
            ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
              owJointWeight δ x y z *
                (fourierCoeff f S * fourierCoeff f T * (chi ℝ S x * chi ℝ T y * chi ℝ ∅ z)) := by
        rw [hexp x, hexp y]
        simp_rw [Finset.sum_mul, Finset.mul_sum, chi_empty, mul_one]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ by ring
      simp_rw [hpt]
      rw [sum_triple_swap]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [sum_triple_swap]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
        Finset.sum_congr rfl fun z _ ↦ by ring
    rw [h1]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single S]
    · rw [ow_chi_triple_expect]
      have hp : (∏ i : Fin n,
          if i ∈ S then
            if i ∈ S then (if i ∈ (∅ : Finset (Fin n)) then -(1 - δ) else δ)
            else (if i ∈ (∅ : Finset (Fin n)) then δ else 0)
          else
            if i ∈ S then (if i ∈ (∅ : Finset (Fin n)) then δ else 0)
            else (if i ∈ (∅ : Finset (Fin n)) then 0 else 1)) = δ ^ #S := by
        have hpt (i : Fin n) :
            (if i ∈ S then
              if i ∈ S then (if i ∈ (∅ : Finset (Fin n)) then -(1 - δ) else δ)
              else (if i ∈ (∅ : Finset (Fin n)) then δ else 0)
            else
              if i ∈ S then (if i ∈ (∅ : Finset (Fin n)) then δ else 0)
              else (if i ∈ (∅ : Finset (Fin n)) then 0 else 1)) =
              if i ∈ S then δ else 1 := by
          by_cases hi : i ∈ S <;> simp [hi]
        simp_rw [hpt, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      rw [hp, sq]
    · intro T _ hTS
      rw [ow_chi_triple_expect]
      have hex : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        apply hTS
        ext i
        exact ⟨fun h ↦ by_contra fun h' ↦ (hall i).2 h' h, fun h ↦ (hall i).1 h⟩
      obtain ⟨i, hi⟩ := hex
      have hp0 : (∏ j : Fin n,
          if j ∈ S then
            if j ∈ T then (if j ∈ (∅ : Finset (Fin n)) then -(1 - δ) else δ)
            else (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
          else
            if j ∈ T then (if j ∈ (∅ : Finset (Fin n)) then δ else 0)
            else (if j ∈ (∅ : Finset (Fin n)) then 0 else 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
      rw [hp0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ S) h
  -- Symmetry of `owTripleWeight` in `(a, b, c)` gives `𝔼[f y f z] = 𝔼[f x f z] = 𝔼[f x f y]`
  have hsym_yz :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f y * f z)) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x * f y) := by
    have hw (a b c : Bool) : owTripleWeight δ c a b = owTripleWeight δ a b c := by
      cases a <;> cases b <;> cases c <;> simp only [owTripleWeight, signVal] <;> norm_num
    let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
      { toFun := fun ⟨x, y, z⟩ ↦ (y, z, x)
        invFun := fun ⟨y, z, x⟩ ↦ (x, y, z)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    simp_rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e (fun p ↦ owJointWeight δ p.1 p.2.1 p.2.2 * (f p.2.1 * f p.2.2))
      (fun p ↦ owJointWeight δ p.1 p.2.1 p.2.2 * (f p.1 * f p.2.1)) fun ⟨x, y, z⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, owJointWeight]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ hw (y i) (z i) (x i)
  have hsym_xz :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x * f z)) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x * f y) := by
    have hw (a b c : Bool) : owTripleWeight δ a c b = owTripleWeight δ a b c := by
      cases a <;> cases b <;> cases c <;> simp only [owTripleWeight, signVal] <;> norm_num
    let e : ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) ≃
        ((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)) :=
      { toFun := fun ⟨x, y, z⟩ ↦ (x, z, y)
        invFun := fun ⟨x, z, y⟩ ↦ (x, y, z)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    simp_rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e (fun p ↦ owJointWeight δ p.1 p.2.1 p.2.2 * (f p.1 * f p.2.2))
      (fun p ↦ owJointWeight δ p.1 p.2.1 p.2.2 * (f p.1 * f p.2.1)) fun ⟨x, y, z⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, owJointWeight]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ hw (x i) (z i) (y i)
  have hsplit :
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
          owJointWeight δ x y z * (f x * f y + f y * f z + f x * f z)) =
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f x * f y)) +
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f y * f z)) +
        (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f x * f z)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hsym_yz, hsym_xz, hpair_xy]
  linarith

/-- Helper: expectation of a product of three Walsh characters `χ_{S'} χ_{T'} χ_{U'}` is `1` iff
`symmDiff (symmDiff S' T') U' = ∅`, and `0` otherwise. -/
private theorem expect_chi_mul_chi_mul_chi {n : ℕ} (S' T' U' : Finset (Fin n)) :
    (𝔼 u : Fin n → Bool, chi ℝ S' u * chi ℝ T' u * chi ℝ U' u) =
      if symmDiff (symmDiff S' T') U' = ∅ then (1 : ℝ) else 0 := by
  have hpt (u : Fin n → Bool) :
      chi ℝ S' u * chi ℝ T' u * chi ℝ U' u = chi ℝ (symmDiff (symmDiff S' T') U') u := by
    rw [chi_mul_chi, chi_mul_chi]
  simp_rw [hpt]
  exact expect_chi (symmDiff (symmDiff S' T') U')

/-- Slice function `g_A` (`main.tex:715`): Fourier coefficients `ĝ_A(X) = f̂(A ∪ X)` when
`Disjoint A X`, and `0` otherwise. -/
private noncomputable def owSliceFn {n : ℕ} (f : (Fin n → Bool) → ℝ) (A : Finset (Fin n))
    (u : Fin n → Bool) : ℝ :=
  ∑ X : Finset (Fin n), (if Disjoint A X then fourierCoeff f (A ∪ X) else 0) * chi ℝ X u

private theorem fourierCoeff_owSliceFn {n : ℕ} (f : (Fin n → Bool) → ℝ) (A X : Finset (Fin n)) :
    fourierCoeff (owSliceFn f A) X = if Disjoint A X then fourierCoeff f (A ∪ X) else 0 :=
  fourierCoeff_sum_mul_chi (fun Y ↦ if Disjoint A Y then fourierCoeff f (A ∪ Y) else 0) X

private theorem ow_cubic_expand {n : ℕ} (δ : ℝ) (f : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        owJointWeight δ x y z * (f x * f y * f z)) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
        fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
          (∏ i : Fin n,
            if i ∈ S then
              if i ∈ T then (if i ∈ U then -(1 - δ) else δ)
              else (if i ∈ U then δ else 0)
            else
              if i ∈ T then (if i ∈ U then δ else 0)
              else (if i ∈ U then 0 else 1)) := by
  have hexp (u : Fin n → Bool) : f u = ∑ S : Finset (Fin n), fourierCoeff f S * chi ℝ S u := by
    rw [← sum_fourierCoeff_mul_chi f u]
  have hpt (x y z : Fin n → Bool) :
      owJointWeight δ x y z * (f x * f y * f z) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          owJointWeight δ x y z *
            (fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
              (chi ℝ S x * chi ℝ T y * chi ℝ U z)) := by
    rw [hexp x, hexp y, hexp z, mul_assoc (∑ S, _)]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦
      Finset.sum_congr rfl fun U _ ↦ by ring
  simp_rw [hpt]
  rw [sum_triple_swap]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [sum_triple_swap]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [sum_triple_swap]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [← ow_chi_triple_expect]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ by ring

private theorem card_sdiff_triple_eq {n : ℕ} {S T U : Finset (Fin n)}
    (hcond : symmDiff (symmDiff S T) U = S ∩ T ∩ U) :
    #(S \ (S ∩ T ∩ U)) + #(T \ (S ∩ T ∩ U)) + #(U \ (S ∩ T ∩ U)) =
      2 * #(Finset.univ.filter fun i ↦
        (i ∈ S ∧ i ∈ T ∧ i ∉ U) ∨ (i ∈ S ∧ i ∉ T ∧ i ∈ U) ∨ (i ∉ S ∧ i ∈ T ∧ i ∈ U)) := by
  set A := S ∩ T ∩ U
  set D2 : Finset (Fin n) :=
    Finset.univ.filter fun i ↦
      (i ∈ S ∧ i ∈ T ∧ i ∉ U) ∨ (i ∈ S ∧ i ∉ T ∧ i ∈ U) ∨ (i ∉ S ∧ i ∈ T ∧ i ∈ U)
  have hsum_ind :
      #(S \ A) + #(T \ A) + #(U \ A) =
        ∑ i : Fin n, ((if i ∈ S \ A then 1 else 0) + (if i ∈ T \ A then 1 else 0) +
          (if i ∈ U \ A then 1 else 0)) := by
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Nat.cast_id]
  have hsum_d2 : 2 * #D2 = ∑ i : Fin n, if i ∈ D2 then 2 else 0 := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_ind, hsum_d2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_iff : (i ∈ symmDiff (symmDiff S T) U) ↔ (i ∈ S ∩ T ∩ U) := by rw [hcond]
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, A, D2] at hi_iff ⊢
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U <;>
    simp [hiS, hiT, hiU] at hi_iff ⊢

private theorem ow_triple_prod_eval {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (S T U : Finset (Fin n)) :
    (∏ i : Fin n,
        if i ∈ S then
          if i ∈ T then (if i ∈ U then -(1 - δ) else δ)
          else (if i ∈ U then δ else 0)
        else
          if i ∈ T then (if i ∈ U then δ else 0)
          else (if i ∈ U then 0 else 1)) =
      if symmDiff (symmDiff S T) U = S ∩ T ∩ U then
        (-(1 - δ)) ^ #(S ∩ T ∩ U) *
          (√δ) ^ #(S \ (S ∩ T ∩ U)) * (√δ) ^ #(T \ (S ∩ T ∩ U)) * (√δ) ^ #(U \ (S ∩ T ∩ U))
      else 0 := by
  by_cases hcond : symmDiff (symmDiff S T) U = S ∩ T ∩ U
  · simp only [hcond, ↓reduceIte]
    set A := S ∩ T ∩ U
    set D2 : Finset (Fin n) :=
      Finset.univ.filter fun i ↦
        (i ∈ S ∧ i ∈ T ∧ i ∉ U) ∨ (i ∈ S ∧ i ∉ T ∧ i ∈ U) ∨ (i ∉ S ∧ i ∈ T ∧ i ∈ U)
    have hfactor :
        (∏ i : Fin n,
            if i ∈ S then
              if i ∈ T then (if i ∈ U then -(1 - δ) else δ)
              else (if i ∈ U then δ else 0)
            else
              if i ∈ T then (if i ∈ U then δ else 0)
              else (if i ∈ U then 0 else 1)) =
          (-(1 - δ)) ^ #A * δ ^ #D2 := by
      have hpt (i : Fin n) :
          (if i ∈ S then
            if i ∈ T then (if i ∈ U then -(1 - δ) else δ)
            else (if i ∈ U then δ else 0)
          else
            if i ∈ T then (if i ∈ U then δ else 0)
            else (if i ∈ U then 0 else 1)) =
            (if i ∈ A then -(1 - δ) else 1) * (if i ∈ D2 then δ else 1) := by
        have hi_iff : (i ∈ symmDiff (symmDiff S T) U) ↔ (i ∈ S ∩ T ∩ U) := by rw [hcond]
        simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
          true_and, A, D2] at hi_iff ⊢
        by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U <;>
          simp [hiS, hiT, hiU] at hi_iff ⊢
      simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter,
        Finset.prod_const]
    rw [hfactor]
    have hcard_eq : #(S \ A) + #(T \ A) + #(U \ A) = 2 * #D2 := card_sdiff_triple_eq hcond
    rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← add_assoc, hcard_eq, pow_mul,
      Real.sq_sqrt hδ0]
  · simp only [hcond, ↓reduceIte]
    have hex : ∃ i : Fin n,
        (i ∈ S ∧ i ∉ T ∧ i ∉ U) ∨ (i ∉ S ∧ i ∈ T ∧ i ∉ U) ∨ (i ∉ S ∧ i ∉ T ∧ i ∈ U) := by
      by_contra hall
      push Not at hall
      apply hcond
      ext i
      specialize hall i
      simp only [Finset.mem_symmDiff, Finset.mem_inter]
      by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> by_cases hiU : i ∈ U <;>
        simp [hiS, hiT, hiU] at hall ⊢
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

private theorem ow_slice_cube_expand {n : ℕ} (δ : ℝ) (f : (Fin n → Bool) → ℝ) (A : Finset (Fin n)) :
    (𝔼 u : Fin n → Bool, noiseOp (√δ) (owSliceFn f A) u ^ 3) =
      ∑ S' : Finset (Fin n), ∑ T' : Finset (Fin n), ∑ U' : Finset (Fin n),
        if Disjoint A S' ∧ Disjoint A T' ∧ Disjoint A U' ∧
            symmDiff (symmDiff S' T') U' = ∅ then
          fourierCoeff f (A ∪ S') * fourierCoeff f (A ∪ T') * fourierCoeff f (A ∪ U') *
            ((√δ) ^ #S' * (√δ) ^ #T' * (√δ) ^ #U')
        else 0 := by
  have hT_exp (u : Fin n → Bool) :
      noiseOp (√δ) (owSliceFn f A) u =
        ∑ X : Finset (Fin n),
          ((√δ) ^ #X * (if Disjoint A X then fourierCoeff f (A ∪ X) else 0)) * chi ℝ X u := by
    rw [← sum_fourierCoeff_mul_chi (noiseOp (√δ) (owSliceFn f A)) u]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [fourierCoeff_noiseOp, fourierCoeff_owSliceFn]
  have hcube (u : Fin n → Bool) :
      noiseOp (√δ) (owSliceFn f A) u ^ 3 =
        ∑ S' : Finset (Fin n), ∑ T' : Finset (Fin n), ∑ U' : Finset (Fin n),
          (((√δ) ^ #S' * (if Disjoint A S' then fourierCoeff f (A ∪ S') else 0)) *
           ((√δ) ^ #T' * (if Disjoint A T' then fourierCoeff f (A ∪ T') else 0)) *
           ((√δ) ^ #U' * (if Disjoint A U' then fourierCoeff f (A ∪ U') else 0))) *
            (chi ℝ S' u * chi ℝ T' u * chi ℝ U' u) := by
    rw [pow_succ, pow_two, mul_assoc, hT_exp]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ ↦ Finset.sum_congr rfl fun T' _ ↦
      Finset.sum_congr rfl fun U' _ ↦ by ring
  simp_rw [hcube, Finset.expect_sum_comm, ← mul_expect, expect_chi_mul_chi_mul_chi]
  refine Finset.sum_congr rfl fun S' _ ↦ Finset.sum_congr rfl fun T' _ ↦
    Finset.sum_congr rfl fun U' _ ↦ ?_
  by_cases h1 : Disjoint A S' <;> by_cases h2 : Disjoint A T' <;>
    by_cases h3 : Disjoint A U' <;> by_cases h4 : symmDiff (symmDiff S' T') U' = ∅ <;>
    simp [h1, h2, h3, h4]
  ring

/-- Exact Fourier decomposition of the negated cubic expectation (`main.tex:709–725`):
`- 𝔼_{x,y,z}[f(x) f(y) f(z)] = ∑_{A, #A odd} (1 - δ)^#A * 𝔼_u[(T_{√δ} g_A u)^3]`. -/
private theorem neg_ow_cubic_eq_sum_slice_cube {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    {f : (Fin n → Bool) → ℝ} (hodd : IsOddCubeFn f) :
    -(∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        owJointWeight δ x y z * (f x * f y * f z)) =
      ∑ A : Finset (Fin n),
        if Odd #A then
          (1 - δ) ^ #A * 𝔼 u : Fin n → Bool, noiseOp (√δ) (owSliceFn f A) u ^ 3
        else 0 := by
  rw [ow_cubic_expand]
  simp_rw [ow_triple_prod_eval hδ0, ow_slice_cube_expand]
  have hLHS_rew :
      -(∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
            if symmDiff (symmDiff S T) U = S ∩ T ∩ U then
              (-(1 - δ)) ^ #(S ∩ T ∩ U) *
                (√δ) ^ #(S \ (S ∩ T ∩ U)) * (√δ) ^ #(T \ (S ∩ T ∩ U)) *
                (√δ) ^ #(U \ (S ∩ T ∩ U))
            else 0) =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          if Odd #(S ∩ T ∩ U) ∧ symmDiff (symmDiff S T) U = S ∩ T ∩ U then
            (1 - δ) ^ #(S ∩ T ∩ U) *
              (fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                ((√δ) ^ #(S \ (S ∩ T ∩ U)) * (√δ) ^ #(T \ (S ∩ T ∩ U)) *
                  (√δ) ^ #(U \ (S ∩ T ∩ U))))
          else 0 := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦
      Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hcond : symmDiff (symmDiff S T) U = S ∩ T ∩ U
    · by_cases hAodd : Odd #(S ∩ T ∩ U)
      · simp only [hcond, hAodd, and_self, ↓reduceIte]
        rw [neg_pow, hAodd.neg_one_pow]
        ring
      · simp only [hcond, hAodd, false_and, ↓reduceIte]
        have hAeven : Even #(S ∩ T ∩ U) := Nat.not_odd_iff_even.mp hAodd
        have hsum_even : Even (#S + #T + #U) := by
          have hcS : #(S \ (S ∩ T ∩ U)) + #(S ∩ T ∩ U) = #S :=
            Finset.card_sdiff_add_card_eq_card
              (Finset.inter_subset_left.trans Finset.inter_subset_left)
          have hcT : #(T \ (S ∩ T ∩ U)) + #(S ∩ T ∩ U) = #T :=
            Finset.card_sdiff_add_card_eq_card
              (Finset.inter_subset_left.trans Finset.inter_subset_right)
          have hcU : #(U \ (S ∩ T ∩ U)) + #(S ∩ T ∩ U) = #U :=
            Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
          have hcard_eq := card_sdiff_triple_eq hcond
          obtain ⟨k, hk⟩ := hAeven
          exact ⟨3 * k + #(Finset.univ.filter fun i ↦
            (i ∈ S ∧ i ∈ T ∧ i ∉ U) ∨ (i ∈ S ∧ i ∉ T ∧ i ∈ U) ∨ (i ∉ S ∧ i ∈ T ∧ i ∈ U)),
            by omega⟩
        have hone : Even #S ∨ Even #T ∨ Even #U := by
          rcases Nat.even_or_odd #S with hS | hS
          · exact Or.inl hS
          · rcases Nat.even_or_odd #T with hT | hT
            · exact Or.inr (Or.inl hT)
            · rcases Nat.even_or_odd #U with hU | hU
              · exact Or.inr (Or.inr hU)
              · exfalso
                obtain ⟨a, ha⟩ := hS
                obtain ⟨b, hb⟩ := hT
                obtain ⟨c, hc⟩ := hU
                obtain ⟨d, hd⟩ := hsum_even
                omega
        rcases hone with hS | hT | hU
        · rw [fourierCoeff_eq_zero_of_even hodd hS]; simp
        · rw [fourierCoeff_eq_zero_of_even hodd hT]; simp
        · rw [fourierCoeff_eq_zero_of_even hodd hU]; simp
    · simp only [hcond, ↓reduceIte, mul_zero, neg_zero, and_false]
  rw [hLHS_rew]
  -- Group LHS by `A = S ∩ T ∩ U` and match with RHS term-by-term for each `A`
  have hgroup :
      (∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
          if Odd #(S ∩ T ∩ U) ∧ symmDiff (symmDiff S T) U = S ∩ T ∩ U then
            (1 - δ) ^ #(S ∩ T ∩ U) *
              (fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                ((√δ) ^ #(S \ (S ∩ T ∩ U)) * (√δ) ^ #(T \ (S ∩ T ∩ U)) *
                  (√δ) ^ #(U \ (S ∩ T ∩ U))))
          else 0) =
        ∑ A : Finset (Fin n),
          if Odd #A then
            (1 - δ) ^ #A *
              ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
                if S ∩ T ∩ U = A ∧ symmDiff (symmDiff S T) U = A then
                  fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                    ((√δ) ^ #(S \ A) * (√δ) ^ #(T \ A) * (√δ) ^ #(U \ A))
                else 0
          else 0 := by
    have hinner (S T U : Finset (Fin n)) :
        (if Odd #(S ∩ T ∩ U) ∧ symmDiff (symmDiff S T) U = S ∩ T ∩ U then
            (1 - δ) ^ #(S ∩ T ∩ U) *
              (fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                ((√δ) ^ #(S \ (S ∩ T ∩ U)) * (√δ) ^ #(T \ (S ∩ T ∩ U)) *
                  (√δ) ^ #(U \ (S ∩ T ∩ U))))
          else 0) =
          ∑ A : Finset (Fin n),
            if Odd #A then
              (1 - δ) ^ #A *
                if S ∩ T ∩ U = A ∧ symmDiff (symmDiff S T) U = A then
                  fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                    ((√δ) ^ #(S \ A) * (√δ) ^ #(T \ A) * (√δ) ^ #(U \ A))
                else 0
            else 0 := by
      rw [Finset.sum_eq_single (S ∩ T ∩ U)]
      · by_cases h1 : Odd #(S ∩ T ∩ U) <;>
          by_cases h2 : symmDiff (symmDiff S T) U = S ∩ T ∩ U <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_zero]
      · intro A _ hAne
        by_cases h1 : Odd #A <;>
          simp only [h1, hAne.symm, false_and, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [sum_triple_swap]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : Odd #A
    · simp only [hA, ↓reduceIte, Finset.mul_sum]
    · simp [hA]
  rw [hgroup]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : Odd #A
  · simp only [hA, ↓reduceIte]
    congr 1
    let P1 : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p ↦
        p.1 ∩ p.2.1 ∩ p.2.2 = A ∧ symmDiff (symmDiff p.1 p.2.1) p.2.2 = A
    let P2 : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun p ↦
        Disjoint A p.1 ∧ Disjoint A p.2.1 ∧ Disjoint A p.2.2 ∧
          symmDiff (symmDiff p.1 p.2.1) p.2.2 = ∅
    have hL :
        (∑ S : Finset (Fin n), ∑ T : Finset (Fin n), ∑ U : Finset (Fin n),
            if S ∩ T ∩ U = A ∧ symmDiff (symmDiff S T) U = A then
              fourierCoeff f S * fourierCoeff f T * fourierCoeff f U *
                ((√δ) ^ #(S \ A) * (√δ) ^ #(T \ A) * (√δ) ^ #(U \ A))
            else 0) =
          ∑ p ∈ P1,
            fourierCoeff f p.1 * fourierCoeff f p.2.1 * fourierCoeff f p.2.2 *
              ((√δ) ^ #(p.1 \ A) * (√δ) ^ #(p.2.1 \ A) * (√δ) ^ #(p.2.2 \ A)) := by
      simp_rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rfl
    have hR :
        (∑ S' : Finset (Fin n), ∑ T' : Finset (Fin n), ∑ U' : Finset (Fin n),
            if Disjoint A S' ∧ Disjoint A T' ∧ Disjoint A U' ∧
                symmDiff (symmDiff S' T') U' = ∅ then
              fourierCoeff f (A ∪ S') * fourierCoeff f (A ∪ T') * fourierCoeff f (A ∪ U') *
                ((√δ) ^ #S' * (√δ) ^ #T' * (√δ) ^ #U')
            else 0) =
          ∑ p ∈ P2,
            fourierCoeff f (A ∪ p.1) * fourierCoeff f (A ∪ p.2.1) * fourierCoeff f (A ∪ p.2.2) *
              ((√δ) ^ #p.1 * (√δ) ^ #p.2.1 * (√δ) ^ #p.2.2) := by
      simp_rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      rfl
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ ↦ (p.1 \ A, p.2.1 \ A, p.2.2 \ A)) ?_ ?_ ?_ ?_
    · intro ⟨S, T, U⟩ hp
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff, Finset.disjoint_sdiff, ?_⟩
      ext i
      have h1 : (i ∈ S ∩ T ∩ U) ↔ i ∈ A := by rw [hp.1]
      have h2 : (i ∈ symmDiff (symmDiff S T) U) ↔ i ∈ A := by rw [hp.2]
      simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty,
        iff_false] at h1 h2 ⊢
      by_cases hiA : i ∈ A <;> by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
        by_cases hiU : i ∈ U <;> simp [hiA, hiS, hiT, hiU] at h1 h2 ⊢
    · intro ⟨S₁, T₁, U₁⟩ hp₁ ⟨S₂, T₂, U₂⟩ hp₂ heq
      simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      have hsub (S T U : Finset (Fin n)) (h : S ∩ T ∩ U = A) : A ⊆ S ∧ A ⊆ T ∧ A ⊆ U := by
        rw [← h]
        exact ⟨Finset.inter_subset_left.trans Finset.inter_subset_left,
          Finset.inter_subset_left.trans Finset.inter_subset_right, Finset.inter_subset_right⟩
      obtain ⟨hAS₁, hAT₁, hAU₁⟩ := hsub S₁ T₁ U₁ hp₁.1
      obtain ⟨hAS₂, hAT₂, hAU₂⟩ := hsub S₂ T₂ U₂ hp₂.1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [← Finset.union_sdiff_of_subset hAS₁, heq.1, Finset.union_sdiff_of_subset hAS₂]
      · rw [← Finset.union_sdiff_of_subset hAT₁, heq.2.1, Finset.union_sdiff_of_subset hAT₂]
      · rw [← Finset.union_sdiff_of_subset hAU₁, heq.2.2, Finset.union_sdiff_of_subset hAU₂]
    · intro ⟨S', T', U'⟩ hp
      simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(A ∪ S', A ∪ T', A ∪ U'), ?_, ?_⟩
      · simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdisj1 : Disjoint A S' := hp.1
        have hdisj2 : Disjoint A T' := hp.2.1
        have hdisj3 : Disjoint A U' := hp.2.2.1
        have hsym : symmDiff (symmDiff S' T') U' = ∅ := hp.2.2.2
        constructor
        · ext i
          have hsym_i : i ∉ symmDiff (symmDiff S' T') U' := by rw [hsym]; simp
          simp only [Finset.mem_symmDiff] at hsym_i
          have h1 : ¬(i ∈ A ∧ i ∈ S') := fun h ↦ Finset.disjoint_left.mp hdisj1 h.1 h.2
          have h2 : ¬(i ∈ A ∧ i ∈ T') := fun h ↦ Finset.disjoint_left.mp hdisj2 h.1 h.2
          have h3 : ¬(i ∈ A ∧ i ∈ U') := fun h ↦ Finset.disjoint_left.mp hdisj3 h.1 h.2
          simp only [Finset.mem_inter, Finset.mem_union]
          by_cases hiA : i ∈ A <;> by_cases hiS : i ∈ S' <;> by_cases hiT : i ∈ T' <;>
            by_cases hiU : i ∈ U' <;> simp [hiA, hiS, hiT, hiU] at hsym_i h1 h2 h3 ⊢
        · ext i
          have hsym_i : i ∉ symmDiff (symmDiff S' T') U' := by rw [hsym]; simp
          simp only [Finset.mem_symmDiff] at hsym_i ⊢
          have h1 : ¬(i ∈ A ∧ i ∈ S') := fun h ↦ Finset.disjoint_left.mp hdisj1 h.1 h.2
          have h2 : ¬(i ∈ A ∧ i ∈ T') := fun h ↦ Finset.disjoint_left.mp hdisj2 h.1 h.2
          have h3 : ¬(i ∈ A ∧ i ∈ U') := fun h ↦ Finset.disjoint_left.mp hdisj3 h.1 h.2
          simp only [Finset.mem_union]
          by_cases hiA : i ∈ A <;> by_cases hiS : i ∈ S' <;> by_cases hiT : i ∈ T' <;>
            by_cases hiU : i ∈ U' <;> simp [hiA, hiS, hiT, hiU] at hsym_i h1 h2 h3 ⊢
      · refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact Finset.union_sdiff_cancel_left hp.1
        · exact Finset.union_sdiff_cancel_left hp.2.1
        · exact Finset.union_sdiff_cancel_left hp.2.2.1
    · intro ⟨S, T, U⟩ hp
      simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hAS : A ⊆ S := hp.1 ▸ (Finset.inter_subset_left.trans Finset.inter_subset_left)
      have hAT : A ⊆ T := hp.1 ▸ (Finset.inter_subset_left.trans Finset.inter_subset_right)
      have hAU : A ⊆ U := hp.1 ▸ Finset.inter_subset_right
      rw [Finset.union_sdiff_of_subset hAS, Finset.union_sdiff_of_subset hAT,
        Finset.union_sdiff_of_subset hAU]
  · simp [hA]

/-- Elementary cubic bound for mean-zero perturbation (`main.tex:727–732`):
if `𝔼 u = 0`, then for any real `a` (even negative!),
`𝔼[(a + u)^3] ≤ 4 * (max a 0)^3 + 4 * ‖u‖_3^3`. -/
private theorem expect_add_cube_le {α : Type*} [Fintype α] [Nonempty α] (a : ℝ) {u : α → ℝ}
    (hu0 : 𝔼 x : α, u x = 0) :
    (𝔼 x : α, (a + u x) ^ 3) ≤ 4 * max a 0 ^ 3 + 4 * lpNorm 3 u ^ 3 := by
  have hlp3 : lpNorm 3 u ^ 3 = 𝔼 x : α, |u x| ^ (3 : ℕ) := by
    rw [lpNorm]
    have hnn : 0 ≤ 𝔼 x : α, |u x| ^ (3 : ℝ) :=
      Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
  rw [hlp3]
  by_cases ha : a ≤ 0
  · have hmax : max a 0 = 0 := max_eq_right ha
    rw [hmax, zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add]
    have hexp :
        (𝔼 x : α, (a + u x) ^ 3) =
          a ^ 3 + 3 * a ^ 2 * (𝔼 x : α, u x) + 3 * a * (𝔼 x : α, u x ^ 2) +
            𝔼 x : α, u x ^ 3 := by
      have hpt (x : α) :
          (a + u x) ^ 3 = a ^ 3 + 3 * a ^ 2 * u x + 3 * a * u x ^ 2 + u x ^ 3 := by ring
      simp_rw [hpt, Finset.expect_add_distrib, ← mul_expect,
        Finset.expect_const Finset.univ_nonempty]
    rw [hexp, hu0, mul_zero, add_zero]
    have ha3 : a ^ 3 ≤ 0 := by nlinarith [sq_nonneg a]
    have ha2 : 3 * a * (𝔼 x : α, u x ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    have hu3 : (𝔼 x : α, u x ^ 3) ≤ 𝔼 x : α, |u x| ^ (3 : ℕ) := by
      refine Finset.expect_le_expect fun x _ ↦ ?_
      have h1 : u x ^ 3 ≤ |u x ^ 3| := le_abs_self _
      rwa [abs_pow] at h1
    have hnn : 0 ≤ 𝔼 x : α, |u x| ^ (3 : ℕ) :=
      Finset.expect_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) 3
    linarith
  · have hapos : 0 ≤ a := le_of_not_ge ha
    have hmax : max a 0 = a := max_eq_left hapos
    rw [hmax]
    have hpt (x : α) : (a + u x) ^ 3 ≤ 4 * a ^ 3 + 4 * |u x| ^ (3 : ℕ) := by
      have h1 : (a + u x) ^ 3 ≤ (a + |u x|) ^ 3 := by
        rcases le_or_gt 0 (a + u x) with h0 | h0
        · exact pow_le_pow_left₀ h0 (by linarith [le_abs_self (u x)]) 3
        · have hneg : (a + u x) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (a + u x)]
          have hpos : 0 ≤ (a + |u x|) ^ 3 := pow_nonneg (by linarith [abs_nonneg (u x)]) 3
          linarith
      have h2 : (a + |u x|) ^ 3 ≤ 4 * a ^ 3 + 4 * |u x| ^ (3 : ℕ) := by
        nlinarith [sq_nonneg (a - |u x|), abs_nonneg (u x)]
      linarith
    calc (𝔼 x : α, (a + u x) ^ 3)
        ≤ 𝔼 x : α, (4 * a ^ 3 + 4 * |u x| ^ (3 : ℕ)) := Finset.expect_le_expect fun x _ ↦ hpt x
      _ = 4 * a ^ 3 + 4 * 𝔼 x : α, |u x| ^ (3 : ℕ) := by
          rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← mul_expect]

/-- **Theorem 13 (Soundness of the O'Donnell–Wu test, `main.tex:619–623, 664–759`)**:
for any `n : ℕ`, `0 < δ ≤ 1`, and any odd function `f : (Fin n → Bool) → ℝ` with `|f x| ≤ 1`
that is `(δ, δ / log(1/δ))`-quasirandom,
`owTestAccept δ f ≤ 5 / 8 + (3 * √2 + 2) * √δ`. -/
public theorem owTestAccept_quasirandom_le {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {f : (Fin n → Bool) → ℝ} (hodd : IsOddCubeFn f) (hf1 : ∀ x, |f x| ≤ 1)
    (hqr : IsQuasirandom δ (δ / Real.log δ⁻¹) f) :
    owTestAccept δ f ≤ 5 / 8 + (3 * √2 + 2) * √δ := by
  by_cases hδ_small : δ ≤ 1 / 8
  · have haccept_eq :
        owTestAccept δ f =
          5 / 8 +
            (1 / 8 : ℝ) * (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f x + f y + f z)) +
            (1 / 8 : ℝ) * (∑ x, ∑ y, ∑ z, owJointWeight δ x y z *
              (f x * f y + f y * f z + f x * f z)) -
            (3 / 8 : ℝ) * (∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f x * f y * f z)) := by
      rw [owTestAccept]
      have hpt (x y z : Fin n → Bool) :
          owJointWeight δ x y z * ((1 - ntw (f x) (f y) (f z)) / 2) =
            (5 / 8 : ℝ) * owJointWeight δ x y z +
              (1 / 8 : ℝ) * (owJointWeight δ x y z * (f x + f y + f z)) +
              (1 / 8 : ℝ) * (owJointWeight δ x y z * (f x * f y + f y * f z + f x * f z)) -
              (3 / 8 : ℝ) * (owJointWeight δ x y z * (f x * f y * f z)) := by
        rw [ntw]; ring
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_owJointWeight]
      ring
    rw [haccept_eq, ow_linear_expect δ hodd, mul_zero, add_zero]
    have hpair := ow_pair_expect_le hδ0.le hδ1 hodd hf1
    have hparseval : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 ≤ 1 :=
      sum_fourierCoeff_sq_le_one_of_abs_le_one hf1 Finset.univ
    have hf_abs_le (S : Finset (Fin n)) : |fourierCoeff f S| ≤ 1 :=
      abs_fourierCoeff_le_one_of_abs_le_one hf1 S
    let gTilde (A : Finset (Fin n)) : (Fin n → Bool) → ℝ :=
      fun u ↦ owSliceFn f A u - fourierCoeff f A
    have hgtilde_coeff (A X : Finset (Fin n)) :
        fourierCoeff (gTilde A) X =
          if X ≠ ∅ ∧ Disjoint A X then fourierCoeff f (A ∪ X) else 0 := by
      have hsub : gTilde A = fun u ↦ owSliceFn f A u - fourierCoeff f A := rfl
      rw [hsub, fourierCoeff_sub, fourierCoeff_owSliceFn, fourierCoeff_const]
      by_cases hX : X = ∅ <;> simp [hX]
    have hgtilde_mean (A : Finset (Fin n)) : 𝔼 u : Fin n → Bool, gTilde A u = 0 := by
      have h := fourierCoeff_empty (gTilde A)
      rw [hgtilde_coeff] at h
      simpa using h.symm
    have hnoise_split (A : Finset (Fin n)) (u : Fin n → Bool) :
        noiseOp (√δ) (owSliceFn f A) u = fourierCoeff f A + noiseOp (√δ) (gTilde A) u := by
      have hrew : owSliceFn f A = fun v ↦ fourierCoeff f A + gTilde A v := by
        ext v; simp [gTilde]
      rw [hrew, noiseOp_add, noiseOp_const]
    have hnoise_mean (A : Finset (Fin n)) :
        𝔼 u : Fin n → Bool, noiseOp (√δ) (gTilde A) u = 0 := by
      have h := fourierCoeff_empty (noiseOp (√δ) (gTilde A))
      rw [fourierCoeff_noiseOp] at h
      simp only [Finset.card_empty, pow_zero, one_mul, fourierCoeff_empty] at h
      linarith [hgtilde_mean A]
    have hcubic_split :
        -(∑ x, ∑ y, ∑ z, owJointWeight δ x y z * (f x * f y * f z)) ≤
          4 * (∑ A : Finset (Fin n), (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3) +
            4 * (∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3) := by
      rw [neg_ow_cubic_eq_sum_slice_cube hδ0.le hodd, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun A _ ↦ ?_
      have h1md : 0 ≤ (1 - δ) ^ #A := pow_nonneg (by linarith) _
      by_cases hA : Odd #A
      · simp only [hA, ↓reduceIte]
        have hcube := expect_add_cube_le (fourierCoeff f A) (hnoise_mean A)
        simp_rw [hnoise_split A]
        have hmul := mul_le_mul_of_nonneg_left hcube h1md
        linarith
      · simp only [hA, ↓reduceIte]
        have h1 : 0 ≤ (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3 := by positivity
        have h2 : 0 ≤ (1 - δ) ^ #A * lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3 :=
          mul_nonneg h1md (pow_nonneg (lpNorm_nonneg 3 _) 3)
        linarith
    have hterm1 : ∑ A : Finset (Fin n), (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3 ≤ δ := by
      have hpt (A : Finset (Fin n)) :
          (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3 ≤ δ * fourierCoeff f A ^ 2 := by
        have hmax_sq : max (fourierCoeff f A) 0 ^ 2 ≤ fourierCoeff f A ^ 2 := by
          rcases le_or_gt 0 (fourierCoeff f A) with h0 | h0
          · rw [max_eq_left h0]
          · rw [max_eq_right h0.le, zero_pow two_ne_zero]
            exact sq_nonneg _
        have hmax_le : (1 - δ) ^ #A * max (fourierCoeff f A) 0 ≤ δ := by
          have hlog_pos : 0 < Real.log δ⁻¹ :=
            Real.log_pos (one_lt_inv_iff₀.mpr ⟨hδ0, by linarith⟩)
          by_cases hcard : (#A : ℝ) ≤ 1 / (δ / Real.log δ⁻¹)
          · have hfA : fourierCoeff f A ≤ δ := hqr A hcard
            have hm : max (fourierCoeff f A) 0 ≤ δ := max_le hfA hδ0.le
            have hpow1 : (1 - δ) ^ #A ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            calc (1 - δ) ^ #A * max (fourierCoeff f A) 0
                ≤ 1 * δ := mul_le_mul hpow1 hm (le_max_right _ _) zero_le_one
              _ = δ := one_mul δ
          · have hgt : Real.log δ⁻¹ / δ < (#A : ℝ) := by
              have h1 : 1 / (δ / Real.log δ⁻¹) < (#A : ℝ) := lt_of_not_ge hcard
              rwa [one_div_div] at h1
            have h1md_le : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
            have hpow_le : (1 - δ) ^ #A ≤ δ := by
              calc (1 - δ) ^ #A ≤ (Real.exp (-δ)) ^ #A :=
                    pow_le_pow_left₀ (by linarith) h1md_le _
                _ = Real.exp (-(δ * (#A : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
                _ ≤ Real.exp (-(Real.log δ⁻¹)) := by
                    apply Real.exp_le_exp.mpr
                    have hmul := (div_lt_iff₀ hδ0).mp hgt
                    linarith
                _ = δ := by rw [Real.log_inv, neg_neg, Real.exp_log hδ0]
            have hm1 : max (fourierCoeff f A) 0 ≤ 1 :=
              max_le ((le_abs_self _).trans (hf_abs_le A)) zero_le_one
            calc (1 - δ) ^ #A * max (fourierCoeff f A) 0
                ≤ δ * 1 := mul_le_mul hpow_le hm1 (le_max_right _ _) hδ0.le
              _ = δ := mul_one δ
        calc (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3
            = ((1 - δ) ^ #A * max (fourierCoeff f A) 0) * max (fourierCoeff f A) 0 ^ 2 := by ring
          _ ≤ δ * fourierCoeff f A ^ 2 :=
              mul_le_mul hmax_le hmax_sq (sq_nonneg _) hδ0.le
      calc (∑ A : Finset (Fin n), (1 - δ) ^ #A * max (fourierCoeff f A) 0 ^ 3)
          ≤ ∑ A : Finset (Fin n), δ * fourierCoeff f A ^ 2 := Finset.sum_le_sum fun A _ ↦ hpt A
        _ = δ * ∑ A : Finset (Fin n), fourierCoeff f A ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hparseval hδ0.le
        _ = δ := mul_one δ
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_inv_ge : 3 * Real.log 2 ≤ Real.log δ⁻¹ := by
      have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ δ⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hδ0]
        norm_num
        exact hδ_small
      have h := Real.log_le_log (by positivity) h8
      rw [Real.log_pow] at h
      simpa using h
    have hlog_inv_pos : 0 < Real.log δ⁻¹ := by linarith
    set lam : ℝ := Real.log 2 / Real.log δ⁻¹
    have hlam0 : 0 < lam := div_pos hlog2_pos hlog_inv_pos
    have hlam_le_third : lam ≤ 1 / 3 := by
      rw [div_le_iff₀ hlog_inv_pos]
      linarith
    have hlam1 : lam ≤ 1 := by linarith
    have hsqrtδ_rpow : (√δ) ^ lam = (√2)⁻¹ := by
      have h1 : (√δ) ^ lam = Real.exp (lam * Real.log (√δ)) := by
        rw [Real.rpow_def_of_pos (Real.sqrt_pos.mpr hδ0) lam, mul_comm]
      have h2 : lam * Real.log (√δ) = -(Real.log 2 / 2) := by
        rw [Real.log_sqrt hδ0.le]
        have hli : Real.log δ = -Real.log δ⁻¹ := by rw [Real.log_inv, neg_neg]
        rw [hli]
        simp only [lam]
        calc (Real.log 2 / Real.log δ⁻¹) * (-Real.log δ⁻¹ / 2)
            = -(Real.log 2 * Real.log δ⁻¹ / (Real.log δ⁻¹ * 2)) := by ring
          _ = -(Real.log 2 / 2) := by
              rw [mul_comm (Real.log δ⁻¹) 2, mul_div_mul_right _ _ hlog_inv_pos.ne']
      rw [h1, h2, Real.exp_neg, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.exp_log (Real.sqrt_pos.mpr two_pos)]
    have hterm2 :
        (∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3) ≤
          2 * √2 * √δ := by
      have hpt (A : Finset (Fin n)) :
          lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3 ≤
            2 * √2 * √δ * lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2 := by
        have hmod := modified_hypercontractivity (ρ := √δ) (q := 3) (lam := lam)
          (Real.sqrt_nonneg δ) (Real.sqrt_le_one.mpr hδ1) (by norm_num) hlam0.le hlam1
          (by
            rw [show (3 : ℝ) - 1 = 2 by norm_num, hsqrtδ_rpow,
              inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'])
          (gTilde A)
        have hcube : lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3 ≤
            (lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ (1 - lam) * lpNorm 2 (gTilde A) ^ lam) ^ 3 :=
          pow_le_pow_left₀ (lpNorm_nonneg 3 _) hmod 3
        have hgt_le1 : lpNorm 2 (gTilde A) ≤ 1 := by
          have hsq : lpNorm 2 (gTilde A) ^ 2 ≤ 1 := by
            rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
            have h1 : (∑ X : Finset (Fin n), fourierCoeff (gTilde A) X ^ 2) ≤
                ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
              have hrew :
                  (∑ X : Finset (Fin n), fourierCoeff (gTilde A) X ^ 2) =
                    ∑ X ∈ Finset.univ.filter (fun X ↦ X ≠ ∅ ∧ Disjoint A X),
                      fourierCoeff f (A ∪ X) ^ 2 := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun X _ ↦ ?_
                rw [hgtilde_coeff]
                by_cases h : X ≠ ∅ ∧ Disjoint A X <;> simp [h]
              rw [hrew]
              have hinj :
                  ∑ X ∈ Finset.univ.filter (fun X ↦ X ≠ ∅ ∧ Disjoint A X),
                      fourierCoeff f (A ∪ X) ^ 2 =
                    ∑ S ∈ (Finset.univ.filter (fun X ↦ X ≠ ∅ ∧ Disjoint A X)).image (A ∪ ·),
                      fourierCoeff f S ^ 2 := by
                symm
                refine Finset.sum_image fun X₁ hX₁ X₂ hX₂ heq ↦ ?_
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX₁ hX₂
                have h1 := congr_arg (· \ A) heq
                simpa [Finset.union_sdiff_cancel_left hX₁.2,
                  Finset.union_sdiff_cancel_left hX₂.2] using h1
              rw [hinj]
              exact Finset.sum_le_univ_sum_of_nonneg fun S ↦ sq_nonneg _
            exact h1.trans hparseval
          nlinarith [lpNorm_nonneg 2 (gTilde A)]
        have hgt_pow : lpNorm 2 (gTilde A) ^ lam ≤ 1 :=
          Real.rpow_le_one (lpNorm_nonneg 2 _) hgt_le1 hlam0.le
        have hT2_le : lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2 ≤ δ := by
          rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
          calc (∑ X : Finset (Fin n), fourierCoeff (noiseOp (√δ) (gTilde A)) X ^ 2)
              ≤ ∑ X : Finset (Fin n), δ * fourierCoeff (gTilde A) X ^ 2 := by
                refine Finset.sum_le_sum fun X _ ↦ ?_
                rw [fourierCoeff_noiseOp, mul_pow]
                by_cases hX : X = ∅
                · rw [hX, hgtilde_coeff]; simp
                · have hc1 : 1 ≤ #X := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hX)
                  have hpow : ((√δ) ^ #X) ^ 2 ≤ δ := by
                    rw [← pow_mul, mul_comm #X 2, pow_mul, Real.sq_sqrt hδ0.le]
                    conv_rhs => rw [← pow_one δ]
                    exact pow_le_pow_of_le_one hδ0.le hδ1 hc1
                  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
            _ = δ * ∑ X : Finset (Fin n), fourierCoeff (gTilde A) X ^ 2 := (Finset.mul_sum ..).symm
            _ = δ * lpNorm 2 (gTilde A) ^ 2 := by
                rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
                (by nlinarith [lpNorm_nonneg 2 (gTilde A)]) hδ0.le
            _ = δ := mul_one δ
        set X := lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2
        have hX0 : 0 ≤ X := sq_nonneg _
        have hmid :
            (lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ (1 - lam) * lpNorm 2 (gTilde A) ^ lam) ^ 3 ≤
              X ^ ((3 - 3 * lam) / 2) := by
          have h1 : lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ (1 - lam) * lpNorm 2 (gTilde A) ^ lam ≤
              lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ (1 - lam) :=
            mul_le_of_le_one_right (Real.rpow_nonneg (lpNorm_nonneg 2 _) _) hgt_pow
          have h2 := pow_le_pow_left₀
            (mul_nonneg (Real.rpow_nonneg (lpNorm_nonneg 2 _) _)
              (Real.rpow_nonneg (lpNorm_nonneg 2 _) _)) h1 3
          refine h2.trans (le_of_eq ?_)
          simp only [X]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (lpNorm_nonneg 2 _),
            ← Real.rpow_natCast, ← Real.rpow_mul (lpNorm_nonneg 2 _)]
          congr 1
          push_cast
          ring
        have hsplitX : X ^ ((3 - 3 * lam) / 2) ≤ 2 * √2 * √δ * X := by
          rcases eq_or_lt_of_le hX0 with hX_eq | hX_pos
          · rw [← hX_eq, Real.zero_rpow (by linarith : (3 - 3 * lam) / 2 ≠ 0), mul_zero]
          · have hexp_eq : (3 - 3 * lam) / 2 = 1 + (1 - 3 * lam) / 2 := by ring
            rw [hexp_eq, Real.rpow_add hX_pos, Real.rpow_one]
            have hpow_le : X ^ ((1 - 3 * lam) / 2) ≤ δ ^ ((1 - 3 * lam) / 2) :=
              Real.rpow_le_rpow hX0 hT2_le (by linarith)
            have hδ_val : δ ^ ((1 - 3 * lam) / 2) = 2 * √2 * √δ := by
              rw [Real.rpow_def_of_pos hδ0]
              have hli : Real.log δ = -Real.log δ⁻¹ := by rw [Real.log_inv, neg_neg]
              have harg : Real.log δ * ((1 - 3 * lam) / 2) =
                  Real.log (√δ) + 3 * (Real.log 2 / 2) := by
                rw [Real.log_sqrt hδ0.le, hli]
                simp only [lam]
                have hcancel : Real.log δ⁻¹ * (Real.log 2 / Real.log δ⁻¹) = Real.log 2 :=
                  mul_div_cancel₀ _ hlog_inv_pos.ne'
                calc -Real.log δ⁻¹ * ((1 - 3 * (Real.log 2 / Real.log δ⁻¹)) / 2)
                    = -Real.log δ⁻¹ / 2 + 3 * (Real.log δ⁻¹ * (Real.log 2 / Real.log δ⁻¹) / 2) := by
                      ring
                  _ = -Real.log δ⁻¹ / 2 + 3 * (Real.log 2 / 2) := by rw [hcancel]
              rw [harg, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hδ0),
                show 3 * (Real.log 2 / 2) = (3 : ℕ) * Real.log (√2) by
                  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (Real.sqrt_pos.mpr two_pos), pow_succ, pow_two,
                Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              ring
            rw [hδ_val] at hpow_le
            calc X * X ^ ((1 - 3 * lam) / 2) ≤ X * (2 * √2 * √δ) :=
                  mul_le_mul_of_nonneg_left hpow_le hX0
              _ = 2 * √2 * √δ * X := mul_comm _ _
        exact hcube.trans (hmid.trans hsplitX)
      have hsum_L2 :
          (∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2) ≤ 1 := by
        have h1 :
            (∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2) ≤
              ∑ A : Finset (Fin n), ∑ X : Finset (Fin n),
                if Disjoint A X then (1 - δ) ^ #A * δ ^ #X * fourierCoeff f (A ∪ X) ^ 2 else 0 := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun X _ ↦ ?_
          rw [fourierCoeff_noiseOp, hgtilde_coeff, mul_pow, ← pow_mul, mul_comm #X 2, pow_mul,
            Real.sq_sqrt hδ0.le]
          by_cases hD : Disjoint A X
          · simp only [hD, ↓reduceIte]
            by_cases hX : X = ∅
            · simp only [hX, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
                zero_pow two_ne_zero, mul_zero]
              exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hδ0.le _))
                (sq_nonneg _)
            · simp only [hX, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
              linarith [show (1 - δ) ^ #A * (δ ^ #X * fourierCoeff f (A ∪ X) ^ 2) =
                (1 - δ) ^ #A * δ ^ #X * fourierCoeff f (A ∪ X) ^ 2 by ring]
          · simp [hD]
        have h2 :
            (∑ A : Finset (Fin n), ∑ X : Finset (Fin n),
                if Disjoint A X then (1 - δ) ^ #A * δ ^ #X * fourierCoeff f (A ∪ X) ^ 2 else 0) =
              ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 := by
          have hbin (S : Finset (Fin n)) :
              (∑ A ∈ S.powerset, (1 - δ) ^ #A * δ ^ #(S \ A)) = 1 := by
            have hprod : (∏ _i ∈ S, ((1 - δ) + δ)) = 1 := by simp
            rw [Finset.prod_add] at hprod
            simpa only [Finset.prod_const] using hprod
          have hgroup :
              (∑ A : Finset (Fin n), ∑ X : Finset (Fin n),
                  if Disjoint A X then (1 - δ) ^ #A * δ ^ #X * fourierCoeff f (A ∪ X) ^ 2 else 0) =
                ∑ S : Finset (Fin n),
                  (∑ A ∈ S.powerset, (1 - δ) ^ #A * δ ^ #(S \ A)) * fourierCoeff f S ^ 2 := by
            have hpt (A X : Finset (Fin n)) :
                (if Disjoint A X then (1 - δ) ^ #A * δ ^ #X * fourierCoeff f (A ∪ X) ^ 2 else 0) =
                  ∑ S : Finset (Fin n),
                    if A ⊆ S ∧ X = S \ A then
                      (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2
                    else 0 := by
              by_cases hD : Disjoint A X
              · rw [Finset.sum_eq_single (A ∪ X)]
                · simp [hD, Finset.union_sdiff_cancel_left hD]
                · intro S _ hSne
                  have hnot : ¬(A ⊆ S ∧ X = S \ A) := by
                    rintro ⟨hAS, rfl⟩
                    exact hSne (Finset.union_sdiff_of_subset hAS).symm
                  simp [hnot]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp only [hD, ↓reduceIte]
                symm
                refine Finset.sum_eq_zero fun S _ ↦ ?_
                have hnot : ¬(A ⊆ S ∧ X = S \ A) := by
                  rintro ⟨_, rfl⟩
                  exact hD Finset.disjoint_sdiff
                simp [hnot]
            simp_rw [hpt]
            calc (∑ A : Finset (Fin n), ∑ X : Finset (Fin n), ∑ S : Finset (Fin n),
                    if A ⊆ S ∧ X = S \ A then
                      (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2
                    else 0)
                = ∑ S : Finset (Fin n), ∑ A : Finset (Fin n), ∑ X : Finset (Fin n),
                    if A ⊆ S ∧ X = S \ A then
                      (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2
                    else 0 := by
                    rw [← Fintype.sum_prod_type', Finset.sum_comm]
                    refine Finset.sum_congr rfl fun S _ ↦
                      Fintype.sum_prod_type' (fun A X ↦
                        if A ⊆ S ∧ X = S \ A then
                          (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2
                        else 0)
              _ = _ := by
                    refine Finset.sum_congr rfl fun S _ ↦ ?_
                    rw [Finset.sum_mul]
                    have hpow_eq :
                        (∑ A ∈ S.powerset, (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2) =
                          ∑ A : Finset (Fin n),
                            if A ⊆ S then
                              (1 - δ) ^ #A * δ ^ #(S \ A) * fourierCoeff f S ^ 2
                            else 0 := by
                      rw [← Finset.sum_filter]
                      congr 1
                      ext A
                      simp [Finset.mem_powerset]
                    rw [hpow_eq]
                    refine Finset.sum_congr rfl fun A _ ↦ ?_
                    by_cases hAS : A ⊆ S
                    · simp only [hAS, true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
                    · simp [hAS]
          rw [hgroup]
          refine Finset.sum_congr rfl fun S _ ↦ by rw [hbin S, one_mul]
        exact h1.trans (h2.le.trans hparseval)
      calc (∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 3 (noiseOp (√δ) (gTilde A)) ^ 3)
          ≤ ∑ A : Finset (Fin n),
              (1 - δ) ^ #A * (2 * √2 * √δ * lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2) :=
            Finset.sum_le_sum fun A _ ↦
              mul_le_mul_of_nonneg_left (hpt A) (pow_nonneg (by linarith) _)
        _ = 2 * √2 * √δ *
              ∑ A : Finset (Fin n), (1 - δ) ^ #A * lpNorm 2 (noiseOp (√δ) (gTilde A)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ ↦ by ring
        _ ≤ 2 * √2 * √δ * 1 := mul_le_mul_of_nonneg_left hsum_L2 (by positivity)
        _ = 2 * √2 * √δ := mul_one _
    have hδ_le_sqrt : δ ≤ √δ := by
      have h := Real.sq_sqrt hδ0.le
      nlinarith [Real.sqrt_nonneg δ, Real.sqrt_le_one.mpr hδ1]
    linarith
  · -- Large `δ > 1 / 8`: `owTestAccept δ f ≤ 1 ≤ 5 / 8 + (3 √2 + 2) √δ`
    have hacc_le_one : owTestAccept δ f ≤ 1 := by
      rw [owTestAccept]
      conv_rhs => rw [← sum_owJointWeight (n := n) δ]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
      have hntw_ge : -1 ≤ ntw (f x) (f y) (f z) := by
        have hlin (a b c : ℝ) (ha : -1 ≤ a) (ha1 : a ≤ 1) (hb : -1 ≤ b) (hb1 : b ≤ 1)
            (hc : -1 ≤ c) (hc1 : c ≤ 1) : -1 ≤ ntw a b c := by
          have hconv :
              ntw a b c =
                ((1 - a) / 2) * ((1 - b) / 2) * ((1 - c) / 2) * (-1) +
                ((1 - a) / 2) * ((1 - b) / 2) * ((1 + c) / 2) * 1 +
                ((1 - a) / 2) * ((1 + b) / 2) * ((1 - c) / 2) * 1 +
                ((1 - a) / 2) * ((1 + b) / 2) * ((1 + c) / 2) * (-1) +
                ((1 + a) / 2) * ((1 - b) / 2) * ((1 - c) / 2) * 1 +
                ((1 + a) / 2) * ((1 - b) / 2) * ((1 + c) / 2) * (-1) +
                ((1 + a) / 2) * ((1 + b) / 2) * ((1 - c) / 2) * (-1) +
                ((1 + a) / 2) * ((1 + b) / 2) * ((1 + c) / 2) * (-1) := by
            rw [ntw]; ring
          have hsum1 :
              ((1 - a) / 2) * ((1 - b) / 2) * ((1 - c) / 2) +
              ((1 - a) / 2) * ((1 - b) / 2) * ((1 + c) / 2) +
              ((1 - a) / 2) * ((1 + b) / 2) * ((1 - c) / 2) +
              ((1 - a) / 2) * ((1 + b) / 2) * ((1 + c) / 2) +
              ((1 + a) / 2) * ((1 - b) / 2) * ((1 - c) / 2) +
              ((1 + a) / 2) * ((1 - b) / 2) * ((1 + c) / 2) +
              ((1 + a) / 2) * ((1 + b) / 2) * ((1 - c) / 2) +
              ((1 + a) / 2) * ((1 + b) / 2) * ((1 + c) / 2) = 1 := by ring
          have ha_m : 0 ≤ (1 - a) / 2 := by linarith
          have ha_p : 0 ≤ (1 + a) / 2 := by linarith
          have hb_m : 0 ≤ (1 - b) / 2 := by linarith
          have hb_p : 0 ≤ (1 + b) / 2 := by linarith
          have hc_m : 0 ≤ (1 - c) / 2 := by linarith
          have hc_p : 0 ≤ (1 + c) / 2 := by linarith
          have p1 : 0 ≤ ((1 - a) / 2) * ((1 - b) / 2) * ((1 + c) / 2) := by positivity
          have p2 : 0 ≤ ((1 - a) / 2) * ((1 + b) / 2) * ((1 - c) / 2) := by positivity
          have p3 : 0 ≤ ((1 + a) / 2) * ((1 - b) / 2) * ((1 - c) / 2) := by positivity
          linarith
        exact hlin _ _ _ (abs_le.mp (hf1 x)).1 (abs_le.mp (hf1 x)).2
          (abs_le.mp (hf1 y)).1 (abs_le.mp (hf1 y)).2
          (abs_le.mp (hf1 z)).1 (abs_le.mp (hf1 z)).2
      have hfactor_le : (1 - ntw (f x) (f y) (f z)) / 2 ≤ 1 := by linarith
      exact mul_le_of_le_one_right (owJointWeight_nonneg hδ0.le hδ1 x y z) hfactor_le
    have hgt : (1 / 8 : ℝ) < δ := lt_of_not_ge hδ_small
    have hsqrt_gt : 1 / (2 * √2) < √δ := by
      have hsq : (1 / (2 * √2)) ^ 2 < δ := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        exact hgt
      have h1 : Real.sqrt ((1 / (2 * √2)) ^ 2) < √δ := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hprod : 3 / 2 < (3 * √2 + 2) * √δ := by
      have h1 : (3 * √2 + 2) * (1 / (2 * √2)) < (3 * √2 + 2) * √δ :=
        mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
      have h2 : (3 * √2 + 2) * (1 / (2 * √2)) = 3 / 2 + 1 / √2 := by
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']
      have h3 : 0 < 1 / √2 := by positivity
      linarith
    linarith

/-- **Theorem 13 (`thm:perfcomp`, O'Donnell–Wu, combined completeness and soundness)**:
for every `n : ℕ` and `0 < δ ≤ 1`, the 3-query non-adaptive test `owTestAccept δ` accepts every
dictator with probability `1` and accepts every odd `[-1, 1]`-valued
`(δ, δ / log(1/δ))`-quasirandom function with probability at most `5/8 + (3√2 + 2)√δ`. -/
public theorem odonnell_wu_dictatorship_test {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ i : Fin n, owTestAccept δ (fun x : Fin n → Bool ↦ signVal (x i)) = 1) ∧
    (∀ f : (Fin n → Bool) → ℝ, IsOddCubeFn f → (∀ x, |f x| ≤ 1) →
      IsQuasirandom δ (δ / Real.log δ⁻¹) f →
        owTestAccept δ f ≤ 5 / 8 + (3 * √2 + 2) * √δ) :=
  ⟨fun i ↦ owTestAccept_dictator δ i,
   fun _ hodd hf1 hqr ↦ owTestAccept_quasirandom_le hδ0 hδ1 hodd hf1 hqr⟩

end ODonnellWuDictatorshipTest

end Papers.arxiv_1101_2913
