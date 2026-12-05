module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Krebbers, Bas Spitters, "Type
   classes for efficient exact real arithmetic in Coq", arXiv:1106.3448 (v3),
   https://arxiv.org/abs/1106.3448, DOI: https://doi.org/10.2168/LMCS-9(1:1)2013. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.PseudoOrder
public import PaperLib.NumericalAnalysis.FloatingPoint.DyadicRationals
public import PaperLib.Topology.MetricSpace.BallCompletion
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1106_3448.CompletionReals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square Root via Wolfram's Algorithm and Newton Iteration

Formalization of Section 5.5 of Krebbers and Spitters (*Type classes for efficient exact real
arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS 9(1:1), 2013):

1. **Wolfram's binary digit-by-digit square-root iteration (`aqRootLoop`)**:
   defines the shift-and-subtract iteration `aqRootLoop` on any approximate rationals carrier
   `AQ` equipped with `PaperLib.ConstructiveOrder.ShiftL AQ ℤ` and `ShiftLSpec AQ ℤ`.
2. **Loop invariants and Cauchy convergence on `[1, 4]`**:
   proves the four inductive invariants for `1 ≤ a ≤ 4`:
   - `s_n ^ 2 + 4 * r_n = 4 ^ (n + 1) * a` together with `0 ≤ r_n` and `0 ≤ s_n`,
   - `r_n ≤ 2 * s_n + 4`,
   - `2 ^ m * s_n ≤ s_{n + m} ≤ 2 ^ m * (s_n + 4) - 4`,
   - `r_n ≤ 2 ^ (3 + n)`,
   and deduces the `2 ^ (-n + 1)` error and Cauchy bounds for the dyadic approximant
   `aqRootApprox a n := shiftl (aqRootLoop a n).2 (-(n + 1))`.
3. **Square root on `CReal AQ` and domain scaling**:
   constructs `aqRootMid : CReal AQ` via `PaperLib.Metric.BallCompletion.mk`, proves
   `toReal (aqRootMid a ha₁ ha₄) = Real.sqrt (AppRationals.toQ a)` and
   `aqRootMid a ha₁ ha₄ ^ 2 = ofAQ a`, constructs `aqSqrtPoint` on `AQ` by `4 ^ k` `ShiftL`
   scaling into `[1, 4]` and lifts it via `PaperLib.Metric.BallCompletion.bind` to define
   `crealSqrt : CReal AQ → CReal AQ`, and proves `crealSqrt x ^ 2 = x` for `0 ≤ x` and the scaling
   identity `crealSqrt x = 2 * crealSqrt (x * ofRat (1 / 4))`.
4. **Newton iteration on `ℚ`, `AQ`, and `CReal AQ`**:
   defines the rational Newton step `newtonStepQ a r = r / 2 + a / (2 * r)`, proves the quadratic
   error identity `newtonStepQ a r - s = (r - s) ^ 2 / (2 * r)` when `s ^ 2 = a` and `r ≠ 0`,
   defines the approximate-division Newton step `newtonStepApprox a r ε`, and lifts it on any
   bounded away-from-zero interval `[m, M]` (`0 < m ≤ M`) to a uniformly continuous map
   `AQ → CReal AQ` and via `PaperLib.Metric.BallCompletion.bind` to `CReal AQ → CReal AQ`.

## Main declarations

- `Papers.«arxiv-1106.3448».aqRootLoop`, `Papers.«arxiv-1106.3448».aqRootLoop_zero`,
  `Papers.«arxiv-1106.3448».aqRootLoop_succ`.
- `Papers.«arxiv-1106.3448».wolfram_invariant_eq`,
  `Papers.«arxiv-1106.3448».wolfram_invariant_rem_le`,
  `Papers.«arxiv-1106.3448».wolfram_invariant_monotone_bounds`,
  `Papers.«arxiv-1106.3448».wolfram_invariant_rem_exp_bound`.
- `Papers.«arxiv-1106.3448».aqRootApprox`,
  `Papers.«arxiv-1106.3448».abs_toQ_aqRootApprox_sub_sqrt_le`,
  `Papers.«arxiv-1106.3448».abs_toQ_aqRootApprox_sub_le`,
  `Papers.«arxiv-1106.3448».aqRootMid`, `Papers.«arxiv-1106.3448».toReal_aqRootMid`,
  `Papers.«arxiv-1106.3448».aqRootMid_sq`.
- `Papers.«arxiv-1106.3448».aqSqrtPoint`, `Papers.«arxiv-1106.3448».toReal_aqSqrtPoint`,
  `Papers.«arxiv-1106.3448».uniformContinuousWith_aqSqrtPoint`,
  `Papers.«arxiv-1106.3448».crealSqrt`, `Papers.«arxiv-1106.3448».crealSqrt_def`,
  `Papers.«arxiv-1106.3448».toReal_crealSqrt`, `Papers.«arxiv-1106.3448».crealSqrt_sq`,
  `Papers.«arxiv-1106.3448».crealSqrt_scale_four`,
  `Papers.«arxiv-1106.3448».crealSqrt_ofAQ_mid`.
- `Papers.«arxiv-1106.3448».newtonStepQ`, `Papers.«arxiv-1106.3448».newtonStepQ_sub_sq`,
  `Papers.«arxiv-1106.3448».newtonStepApprox`,
  `Papers.«arxiv-1106.3448».abs_toQ_newtonStepApprox_sub_le`,
  `Papers.«arxiv-1106.3448».newtonStepPoint`,
  `Papers.«arxiv-1106.3448».uniformContinuousWith_newtonStepPoint`,
  `Papers.«arxiv-1106.3448».newtonStepCReal`,
  `Papers.«arxiv-1106.3448».toReal_newtonStepCReal_of_mem`,
  `Papers.«arxiv-1106.3448».toReal_newtonStepCReal_sub_sq`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`), Section 5.5:
- Wolfram loop (`AQroot_loop`): `aqRootLoop`.
- Invariants (Equations `(5.8)`–`(5.11)`): `wolfram_invariant_eq`, `wolfram_invariant_rem_le`,
  `wolfram_invariant_monotone_bounds`, `wolfram_invariant_rem_exp_bound`.
- Mid-interval square root and scaling (`\sqrt{x} = 2 * \sqrt{x / 4}`): `aqRootApprox`,
  `aqRootMid`, `crealSqrt`, `crealSqrt_sq`, `crealSqrt_scale_four`.
- Newton iteration and Kleisli lifting (`\bind f : \AR \to \AR`): `newtonStepQ`,
  `newtonStepQ_sub_sq`, `newtonStepApprox`, `newtonStepPoint`, `newtonStepCReal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder FloatingPoint Metric

universe u

/-! ### Shift-Left and Completion Helpers -/

section Helpers

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

omit [LinearOrder AQ] [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] in
private theorem shiftl_two_eq [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ] (x : AQ) :
    ShiftL.shiftl x (2 : ℤ) = (4 : AQ) * x := by
  have h2 : (2 : ℤ) = 1 + 1 := by norm_num
  rw [h2, ShiftLSpec.shiftl_one_add, ShiftLSpec.shiftl_one]
  ring

private theorem toQ_shiftl [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ] (x : AQ) (k : ℤ) :
    AppRationals.toQ (ShiftL.shiftl x k) = AppRationals.toQ x * (2 : ℚ) ^ k := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  refine Biinduction.biinduction
    (fun z : ℤ ↦ AppRationals.toQ (ShiftL.shiftl x z) = AppRationals.toQ x * (2 : ℚ) ^ z)
    ?_ ?_ k
  · simp [ShiftLSpec.shiftl_zero]
  · intro z
    rw [ShiftLSpec.shiftl_one_add, map_mul, map_ofNat, zpow_add₀ h2, zpow_one]
    have hring : AppRationals.toQ x * ((2 : ℚ) * (2 : ℚ) ^ z) =
        (2 : ℚ) * (AppRationals.toQ x * (2 : ℚ) ^ z) := by ring
    rw [hring]
    exact (mul_right_inj' h2).symm

end Helpers

/-! ### Wolfram's Square-Root Iteration and Loop Invariants -/

section WolframIteration

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ]

/-- Wolfram's binary digit-by-digit square-root iteration: given `a : AQ`, starts at `(a, 0)` and
updates `(r, s)` to `((r - (s + 1)) ≪ 2, (s + 2) ≪ 1)` when `s + 1 ≤ r` and to `(r ≪ 2, s ≪ 1)`
otherwise. -/
@[expose] def aqRootLoop (a : AQ) : ℕ → AQ × AQ
  | 0 => (a, 0)
  | n + 1 =>
    let (r, s) := aqRootLoop a n
    if s + 1 ≤ r then
      (ShiftL.shiftl (r - (s + 1)) (2 : ℤ), ShiftL.shiftl (s + 2) (1 : ℤ))
    else
      (ShiftL.shiftl r (2 : ℤ), ShiftL.shiftl s (1 : ℤ))

omit [IsStrictOrderedRing AQ] [ShiftLSpec AQ ℤ] in
/-- Base step of `aqRootLoop`. -/
@[simp]
theorem aqRootLoop_zero (a : AQ) : aqRootLoop a 0 = (a, 0) := rfl

omit [IsStrictOrderedRing AQ] [ShiftLSpec AQ ℤ] in
/-- Recursive step of `aqRootLoop`. -/
theorem aqRootLoop_succ (a : AQ) (n : ℕ) :
    aqRootLoop a (n + 1) =
      let (r, s) := aqRootLoop a n
      if s + 1 ≤ r then
        (ShiftL.shiftl (r - (s + 1)) (2 : ℤ), ShiftL.shiftl (s + 2) (1 : ℤ))
      else
        (ShiftL.shiftl r (2 : ℤ), ShiftL.shiftl s (1 : ℤ)) := rfl

/-- First Wolfram loop invariant: for `1 ≤ a` and `n : ℕ`, the state `(r_n, s_n) = aqRootLoop a n`
satisfies `s_n ^ 2 + 4 * r_n = 4 ^ (n + 1) * a` as well as `0 ≤ r_n` and `0 ≤ s_n`. -/
theorem wolfram_invariant_eq {a : AQ} (ha₁ : (1 : AQ) ≤ a) (n : ℕ) :
    (aqRootLoop a n).2 ^ 2 + 4 * (aqRootLoop a n).1 = 4 ^ (n + 1) * a ∧
      0 ≤ (aqRootLoop a n).1 ∧ 0 ≤ (aqRootLoop a n).2 := by
  induction n with
  | zero =>
    simp only [aqRootLoop_zero, zero_add, pow_one]
    exact ⟨by ring, le_trans zero_le_one ha₁, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨heq, hr, hs⟩
    rw [aqRootLoop_succ]
    dsimp only
    split_ifs with hsr
    · simp only [shiftl_two_eq, ShiftLSpec.shiftl_one]
      refine ⟨?_, ?_, ?_⟩
      · calc ((2 : AQ) * ((aqRootLoop a k).2 + 2)) ^ 2 +
              4 * (4 * ((aqRootLoop a k).1 - ((aqRootLoop a k).2 + 1)))
            = 4 * ((aqRootLoop a k).2 ^ 2 + 4 * (aqRootLoop a k).1) := by ring
          _ = 4 * (4 ^ (k + 1) * a) := by rw [heq]
          _ = 4 ^ (k + 1 + 1) * a := by rw [pow_succ']; ring
      · nlinarith
      · nlinarith
    · simp only [shiftl_two_eq, ShiftLSpec.shiftl_one]
      refine ⟨?_, ?_, ?_⟩
      · calc ((2 : AQ) * (aqRootLoop a k).2) ^ 2 + 4 * (4 * (aqRootLoop a k).1)
            = 4 * ((aqRootLoop a k).2 ^ 2 + 4 * (aqRootLoop a k).1) := by ring
          _ = 4 * (4 ^ (k + 1) * a) := by rw [heq]
          _ = 4 ^ (k + 1 + 1) * a := by rw [pow_succ']; ring
      · nlinarith
      · nlinarith

/-- Second Wolfram loop invariant: for `a ≤ 4` and `n : ℕ`,
`(aqRootLoop a n).1 ≤ 2 * (aqRootLoop a n).2 + 4`. -/
theorem wolfram_invariant_rem_le {a : AQ} (ha₄ : a ≤ 4) (n : ℕ) :
    (aqRootLoop a n).1 ≤ 2 * (aqRootLoop a n).2 + 4 := by
  induction n with
  | zero =>
    simp only [aqRootLoop_zero, mul_zero, zero_add]
    exact ha₄
  | succ k ih =>
    rw [aqRootLoop_succ]
    dsimp only
    split_ifs with hsr
    · simp only [shiftl_two_eq, ShiftLSpec.shiftl_one]
      linarith
    · push Not at hsr
      simp only [shiftl_two_eq, ShiftLSpec.shiftl_one]
      linarith

/-- Third Wolfram loop invariant: for all `n m : ℕ`, the second component `s` satisfies
`2 ^ m * s_n ≤ s_{n + m} ≤ 2 ^ m * (s_n + 4) - 4`. -/
theorem wolfram_invariant_monotone_bounds (a : AQ) (n m : ℕ) :
    (2 : AQ) ^ m * (aqRootLoop a n).2 ≤ (aqRootLoop a (n + m)).2 ∧
      (aqRootLoop a (n + m)).2 ≤ (2 : AQ) ^ m * ((aqRootLoop a n).2 + 4) - 4 := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul, add_sub_cancel_right]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hlo, hhi⟩
    rw [← Nat.add_assoc, aqRootLoop_succ]
    dsimp only
    split_ifs with hsr
    · simp only [ShiftLSpec.shiftl_one]
      refine ⟨?_, ?_⟩
      · calc (2 : AQ) ^ (k + 1) * (aqRootLoop a n).2
            = 2 * ((2 : AQ) ^ k * (aqRootLoop a n).2) := by rw [pow_succ']; ring
          _ ≤ 2 * (aqRootLoop a (n + k)).2 := by linarith
          _ ≤ 2 * ((aqRootLoop a (n + k)).2 + 2) := by linarith
      · calc (2 : AQ) * ((aqRootLoop a (n + k)).2 + 2)
            ≤ 2 * ((2 : AQ) ^ k * ((aqRootLoop a n).2 + 4) - 4 + 2) := by linarith
          _ = (2 : AQ) ^ (k + 1) * ((aqRootLoop a n).2 + 4) - 4 := by rw [pow_succ']; ring
    · simp only [ShiftLSpec.shiftl_one]
      refine ⟨?_, ?_⟩
      · calc (2 : AQ) ^ (k + 1) * (aqRootLoop a n).2
            = 2 * ((2 : AQ) ^ k * (aqRootLoop a n).2) := by rw [pow_succ']; ring
          _ ≤ 2 * (aqRootLoop a (n + k)).2 := by linarith
      · calc (2 : AQ) * (aqRootLoop a (n + k)).2
            ≤ 2 * ((2 : AQ) ^ k * ((aqRootLoop a n).2 + 4) - 4) := by linarith
          _ ≤ (2 : AQ) ^ (k + 1) * ((aqRootLoop a n).2 + 4) - 4 := by rw [pow_succ']; linarith

/-- Fourth Wolfram loop invariant: for `a ≤ 4` and `n : ℕ`, `(aqRootLoop a n).1 ≤ 2 ^ (3 + n)`. -/
theorem wolfram_invariant_rem_exp_bound {a : AQ} (ha₄ : a ≤ 4) (n : ℕ) :
    (aqRootLoop a n).1 ≤ (2 : AQ) ^ (3 + n) := by
  have hmono := (wolfram_invariant_monotone_bounds a 0 n).2
  simp only [aqRootLoop_zero, zero_add] at hmono
  have hrem := wolfram_invariant_rem_le ha₄ n
  have hpow : (2 : AQ) ^ (3 + n) = 8 * (2 : AQ) ^ n := by
    rw [pow_add]
    norm_num
  linarith

end WolframIteration

/-! ### Dyadic Approximant, Cauchy Property, and `aqRootMid : CReal AQ` -/

section MidSquareRoot

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
  [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ]

/-- Dyadic square-root approximant `s_n ≪ -(n + 1)` produced after `n` steps of Wolfram's
algorithm. -/
@[expose] def aqRootApprox (a : AQ) (n : ℕ) : AQ :=
  ShiftL.shiftl (aqRootLoop a n).2 (-(n + 1 : ℤ))

omit [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] [ShiftLSpec AQ ℤ] in
/-- Unfolding definition of `aqRootApprox`. -/
theorem aqRootApprox_def (a : AQ) (n : ℕ) :
    aqRootApprox a n = ShiftL.shiftl (aqRootLoop a n).2 (-(n + 1 : ℤ)) := rfl

private theorem toQ_aqRootApprox (a : AQ) (n : ℕ) :
    AppRationals.toQ (aqRootApprox a n) =
      AppRationals.toQ (aqRootLoop a n).2 * (2 : ℚ) ^ (-(n + 1 : ℤ)) := by
  rw [aqRootApprox_def, toQ_shiftl]

private theorem aqRootApprox_nonneg {a : AQ} (ha₁ : (1 : AQ) ≤ a) (n : ℕ) :
    (0 : ℝ) ≤ (AppRationals.toQ (aqRootApprox a n) : ℝ) := by
  have hs : (0 : AQ) ≤ (aqRootLoop a n).2 := (wolfram_invariant_eq ha₁ n).2.2
  have hsq : (0 : ℚ) ≤ AppRationals.toQ (aqRootLoop a n).2 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr hs
    simpa using h
  have hsr : (0 : ℝ) ≤ (AppRationals.toQ (aqRootLoop a n).2 : ℝ) := by exact_mod_cast hsq
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) := zpow_nonneg (by norm_num) _
  rw [toQ_aqRootApprox]
  push_cast
  exact mul_nonneg hsr hpow

private theorem aqRootApprox_step_bounds (a : AQ) (n m : ℕ) :
    (AppRationals.toQ (aqRootApprox a n) : ℝ) ≤ (AppRationals.toQ (aqRootApprox a (n + m)) : ℝ) ∧
      (AppRationals.toQ (aqRootApprox a (n + m)) : ℝ) ≤
        (AppRationals.toQ (aqRootApprox a n) : ℝ) + (2 : ℝ) ^ (-(n : ℤ) + 1) := by
  obtain ⟨hlo, hhi⟩ := wolfram_invariant_monotone_bounds a n m
  have hloq : (2 : ℚ) ^ m * AppRationals.toQ (aqRootLoop a n).2 ≤
      AppRationals.toQ (aqRootLoop a (n + m)).2 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr hlo
    simpa [map_pow, map_ofNat] using h
  have hhiq : AppRationals.toQ (aqRootLoop a (n + m)).2 ≤
      (2 : ℚ) ^ m * (AppRationals.toQ (aqRootLoop a n).2 + 4) - 4 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr hhi
    simpa [map_pow, map_ofNat, map_add, map_sub, map_mul] using h
  have hlor : (2 : ℝ) ^ m * (AppRationals.toQ (aqRootLoop a n).2 : ℝ) ≤
      (AppRationals.toQ (aqRootLoop a (n + m)).2 : ℝ) := by exact_mod_cast hloq
  have hhir : (AppRationals.toQ (aqRootLoop a (n + m)).2 : ℝ) ≤
      (2 : ℝ) ^ m * ((AppRationals.toQ (aqRootLoop a n).2 : ℝ) + 4) - 4 := by exact_mod_cast hhiq
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  set p : ℝ := (2 : ℝ) ^ (-((n + m : ℕ) + 1 : ℤ))
  have hp_pos : 0 < p := zpow_pos (by norm_num) _
  have hm_mul : (2 : ℝ) ^ m * p = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    dsimp [p]
    rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ h2]
    congr 1
    ring
  have hfour_mul : (4 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_add₀ h2]
    congr 1
    ring
  rw [toQ_aqRootApprox, toQ_aqRootApprox]
  refine ⟨?_, ?_⟩
  · calc ((AppRationals.toQ (aqRootLoop a n).2 * (2 : ℚ) ^ (-(n + 1 : ℤ)) : ℚ) : ℝ)
        = (AppRationals.toQ (aqRootLoop a n).2 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) := by push_cast; rfl
      _ = ((2 : ℝ) ^ m * (AppRationals.toQ (aqRootLoop a n).2 : ℝ)) * p := by
            rw [← hm_mul]; ring
      _ ≤ (AppRationals.toQ (aqRootLoop a (n + m)).2 : ℝ) * p :=
            mul_le_mul_of_nonneg_right hlor (le_of_lt hp_pos)
      _ = ((AppRationals.toQ (aqRootLoop a (n + m)).2 *
              (2 : ℚ) ^ (-((n + m : ℕ) + 1 : ℤ)) : ℚ) : ℝ) := by
            push_cast; rfl
  · calc ((AppRationals.toQ (aqRootLoop a (n + m)).2 *
            (2 : ℚ) ^ (-((n + m : ℕ) + 1 : ℤ)) : ℚ) : ℝ)
        = (AppRationals.toQ (aqRootLoop a (n + m)).2 : ℝ) * p := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ m * ((AppRationals.toQ (aqRootLoop a n).2 : ℝ) + 4) - 4) * p :=
            mul_le_mul_of_nonneg_right hhir (le_of_lt hp_pos)
      _ ≤ ((2 : ℝ) ^ m * ((AppRationals.toQ (aqRootLoop a n).2 : ℝ) + 4)) * p := by nlinarith
      _ = (AppRationals.toQ (aqRootLoop a n).2 : ℝ) * ((2 : ℝ) ^ m * p) +
            4 * ((2 : ℝ) ^ m * p) := by ring
      _ = (AppRationals.toQ (aqRootLoop a n).2 : ℝ) * (2 : ℝ) ^ (-(n + 1 : ℤ)) +
            (2 : ℝ) ^ (-(n : ℤ) + 1) := by rw [hm_mul, hfour_mul]
      _ = ((AppRationals.toQ (aqRootLoop a n).2 * (2 : ℚ) ^ (-(n + 1 : ℤ)) : ℚ) : ℝ) +
            (2 : ℝ) ^ (-(n : ℤ) + 1) := by push_cast; rfl

/-- Cauchy bound for Wolfram's dyadic square-root approximants:
`|toQ (aqRootApprox a n) - toQ (aqRootApprox a (n + m))| ≤ 2 ^ (-n + 1)`. -/
theorem abs_toQ_aqRootApprox_sub_le (a : AQ) (n m : ℕ) :
    |(AppRationals.toQ (aqRootApprox a n) : ℝ) - (AppRationals.toQ (aqRootApprox a (n + m)) : ℝ)| ≤
      (2 : ℝ) ^ (-(n : ℤ) + 1) := by
  obtain ⟨hlo, hhi⟩ := aqRootApprox_step_bounds a n m
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private theorem aqRootApprox_sq_diff {a : AQ} (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) (k : ℕ) :
    (0 : ℝ) ≤ (AppRationals.toQ a : ℝ) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ^ 2 ∧
      (AppRationals.toQ a : ℝ) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ^ 2 ≤
        (2 : ℝ) ^ (3 - (k : ℤ)) := by
  obtain ⟨heq, hr0, _⟩ := wolfram_invariant_eq ha₁ k
  have hr_up := wolfram_invariant_rem_exp_bound ha₄ k
  have heqq : AppRationals.toQ (aqRootLoop a k).2 ^ 2 +
      4 * AppRationals.toQ (aqRootLoop a k).1 = 4 ^ (k + 1) * AppRationals.toQ a := by
    have h := congrArg AppRationals.toQ heq
    simpa [map_add, map_pow, map_mul, map_ofNat] using h
  have hr0q : (0 : ℚ) ≤ AppRationals.toQ (aqRootLoop a k).1 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr hr0
    simpa using h
  have hrupq : AppRationals.toQ (aqRootLoop a k).1 ≤ (2 : ℚ) ^ (3 + k) := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr hr_up
    simpa [map_pow, map_ofNat] using h
  have heqr : (AppRationals.toQ (aqRootLoop a k).2 : ℝ) ^ 2 +
      4 * (AppRationals.toQ (aqRootLoop a k).1 : ℝ) = 4 ^ (k + 1) * (AppRationals.toQ a : ℝ) := by
    exact_mod_cast heqq
  have hr0r : (0 : ℝ) ≤ (AppRationals.toQ (aqRootLoop a k).1 : ℝ) := by exact_mod_cast hr0q
  have hrupr : (AppRationals.toQ (aqRootLoop a k).1 : ℝ) ≤ (2 : ℝ) ^ (3 + k) := by
    exact_mod_cast hrupq
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  set q : ℝ := (2 : ℝ) ^ (-2 * (k + 1 : ℤ))
  have hsq_scale : ((AppRationals.toQ (aqRootLoop a k).2 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ))) ^ 2 =
      (AppRationals.toQ (aqRootLoop a k).2 : ℝ) ^ 2 * q := by
    dsimp [q]
    rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-(k + 1 : ℤ))) 2, ← zpow_mul]
    congr 2
    ring
  have h4_scale : (4 : ℝ) * (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * q =
      (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * (2 : ℝ) ^ (-2 * (k : ℤ)) := by
    dsimp [q]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    calc (4 : ℝ) * (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * (2 : ℝ) ^ (-2 * (k + 1 : ℤ))
        = (AppRationals.toQ (aqRootLoop a k).1 : ℝ) *
            ((2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-2 * (k + 1 : ℤ))) := by rw [h4]; ring
      _ = (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * (2 : ℝ) ^ (-2 * (k : ℤ)) := by
            rw [← zpow_add₀ h2]; congr 2; ring
  have ha_scale : ((4 : ℝ) ^ (k + 1) * (AppRationals.toQ a : ℝ)) * q =
      (AppRationals.toQ a : ℝ) := by
    dsimp [q]
    have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1 : ℤ)) := by
      have h4base : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4base, ← pow_mul, ← zpow_natCast]
      congr 1
    rw [h4, mul_comm ((2 : ℝ) ^ (2 * (k + 1 : ℤ))), mul_assoc, ← zpow_add₀ h2]
    simp
  have hident : (AppRationals.toQ a : ℝ) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ^ 2 =
      (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * (2 : ℝ) ^ (-2 * (k : ℤ)) := by
    rw [toQ_aqRootApprox]
    push_cast
    rw [hsq_scale, ← ha_scale, ← heqr, add_mul, h4_scale, add_sub_cancel_left]
  rw [hident]
  have hpow2k : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * (k : ℤ)) := zpow_nonneg (by norm_num) _
  refine ⟨mul_nonneg hr0r hpow2k, ?_⟩
  calc (AppRationals.toQ (aqRootLoop a k).1 : ℝ) * (2 : ℝ) ^ (-2 * (k : ℤ))
      ≤ (2 : ℝ) ^ (3 + k) * (2 : ℝ) ^ (-2 * (k : ℤ)) :=
          mul_le_mul_of_nonneg_right hrupr hpow2k
    _ = (2 : ℝ) ^ (3 - (k : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) (3 + k), ← zpow_add₀ h2]
          congr 1
          push_cast
          ring

/-- Approximation error bound for Wolfram's square-root sequence on `1 ≤ a ≤ 4`:
`|toQ (aqRootApprox a n) - Real.sqrt (toQ a)| ≤ 2 ^ (-n + 1)`. -/
theorem abs_toQ_aqRootApprox_sub_sqrt_le {a : AQ} (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) (n : ℕ) :
    |(AppRationals.toQ (aqRootApprox a n) : ℝ) - Real.sqrt (AppRationals.toQ a)| ≤
      (2 : ℝ) ^ (-(n : ℤ) + 1) := by
  have ha1q : (1 : ℚ) ≤ AppRationals.toQ a := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha₁
    simpa using h
  have ha1r : (1 : ℝ) ≤ (AppRationals.toQ a : ℝ) := by exact_mod_cast ha1q
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (AppRationals.toQ a) := by
    simpa using Real.sqrt_le_sqrt ha1r
  have hsqrt_sq : Real.sqrt (AppRationals.toQ a) ^ 2 = (AppRationals.toQ a : ℝ) :=
    Real.sq_sqrt (by linarith)
  have hdiff_k (k : ℕ) :
      (0 : ℝ) ≤ Real.sqrt (AppRationals.toQ a) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ∧
        Real.sqrt (AppRationals.toQ a) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ≤
          (2 : ℝ) ^ (3 - (k : ℤ)) := by
    obtain ⟨h0, hub⟩ := aqRootApprox_sq_diff ha₁ ha₄ k
    have hnonneg : (0 : ℝ) ≤ (AppRationals.toQ (aqRootApprox a k) : ℝ) := aqRootApprox_nonneg ha₁ k
    have hsum_ge : (1 : ℝ) ≤ Real.sqrt (AppRationals.toQ a) +
        (AppRationals.toQ (aqRootApprox a k) : ℝ) := by linarith
    have hfac : (AppRationals.toQ a : ℝ) - (AppRationals.toQ (aqRootApprox a k) : ℝ) ^ 2 =
        (Real.sqrt (AppRationals.toQ a) - (AppRationals.toQ (aqRootApprox a k) : ℝ)) *
          (Real.sqrt (AppRationals.toQ a) + (AppRationals.toQ (aqRootApprox a k) : ℝ)) := by
      conv_lhs => rw [← hsqrt_sq]
      ring
    rw [hfac] at h0 hub
    exact ⟨by nlinarith, by nlinarith⟩
  have hlo : (0 : ℝ) ≤ Real.sqrt (AppRationals.toQ a) - (AppRationals.toQ (aqRootApprox a n) : ℝ) :=
    (hdiff_k n).1
  have hhi : Real.sqrt (AppRationals.toQ a) - (AppRationals.toQ (aqRootApprox a n) : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℤ) + 1) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (8 / δ)
    have hstep := (aqRootApprox_step_bounds a n m).2
    have htail := (hdiff_k (n + m)).2
    have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ (m : ℤ) := by
      rw [zpow_natCast]
      exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hpowm_pos : (0 : ℝ) < (2 : ℝ) ^ (m : ℤ) := zpow_pos (by norm_num) _
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have htail_lt : (2 : ℝ) ^ (3 - ((n + m : ℕ) : ℤ)) ≤ δ := by
      have hsplit : (2 : ℝ) ^ (3 - ((n + m : ℕ) : ℤ)) =
          (8 / (2 : ℝ) ^ (m : ℤ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
        rw [h8, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ h2, ← zpow_add₀ h2]
        congr 1
        push_cast
        ring
      have h8_div : 8 / (2 : ℝ) ^ (m : ℤ) < δ := by
        rw [div_lt_iff₀ hpowm_pos]
        have h8 : 8 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
        nlinarith
      have h2n_le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
        simpa using zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(n : ℤ) ≤ 0)
      have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (by norm_num) _
      rw [hsplit]
      nlinarith
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private def aqRootIndex (ε : ℚ) : ℕ :=
  (1 - qdlog2 ε).toNat

private theorem two_zpow_aqRootIndex_le {ε : ℚ} (hε : 0 < ε) :
    (2 : ℝ) ^ (-(aqRootIndex ε : ℤ) + 1) ≤ (ε : ℝ) := by
  have hle : (1 - qdlog2 ε) ≤ (aqRootIndex ε : ℤ) := Int.self_le_toNat (1 - qdlog2 ε)
  have hexp : -(aqRootIndex ε : ℤ) + 1 ≤ qdlog2 ε := by omega
  have hq : (2 : ℚ) ^ (-(aqRootIndex ε : ℤ) + 1) ≤ ε :=
    le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hexp) (two_zpow_qdlog2_le hε)
  have hr : ((2 : ℚ) ^ (-(aqRootIndex ε : ℤ) + 1) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hq
  simpa using hr

private def aqRootMidRaw (a : AQ) (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) : BallCompletionRaw AQ where
  approx ε := aqRootApprox a (aqRootIndex ε)
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have h1 := le_trans (abs_toQ_aqRootApprox_sub_sqrt_le ha₁ ha₄ (aqRootIndex ε₁))
      (two_zpow_aqRootIndex_le h₁)
    have h2 := le_trans (abs_toQ_aqRootApprox_sub_sqrt_le ha₁ ha₄ (aqRootIndex ε₂))
      (two_zpow_aqRootIndex_le h₂)
    have htri : |(AppRationals.toQ (aqRootApprox a (aqRootIndex ε₁)) : ℝ) -
        (AppRationals.toQ (aqRootApprox a (aqRootIndex ε₂)) : ℝ)| ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
      calc |(AppRationals.toQ (aqRootApprox a (aqRootIndex ε₁)) : ℝ) -
              (AppRationals.toQ (aqRootApprox a (aqRootIndex ε₂)) : ℝ)|
          ≤ |(AppRationals.toQ (aqRootApprox a (aqRootIndex ε₁)) : ℝ) -
                Real.sqrt (AppRationals.toQ a)| +
              |Real.sqrt (AppRationals.toQ a) -
                (AppRationals.toQ (aqRootApprox a (aqRootIndex ε₂)) : ℝ)| := abs_sub_le _ _ _
        _ = |(AppRationals.toQ (aqRootApprox a (aqRootIndex ε₁)) : ℝ) -
                Real.sqrt (AppRationals.toQ a)| +
              |(AppRationals.toQ (aqRootApprox a (aqRootIndex ε₂)) : ℝ) -
                Real.sqrt (AppRationals.toQ a)| := by
              rw [abs_sub_comm (Real.sqrt (AppRationals.toQ a))]
        _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add h1 h2
    exact_mod_cast htri

/-- Square root of an approximate rational `a ∈ [1, 4]` in `CReal AQ`, constructed via Wolfram's
algorithm and `PaperLib.Metric.BallCompletion.mk`. -/
noncomputable def aqRootMid (a : AQ) (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) : CReal AQ :=
  BallCompletion.mk (aqRootMidRaw a ha₁ ha₄)

/-- Real value of `aqRootMid a ha₁ ha₄` equals `Real.sqrt (AppRationals.toQ a)`. -/
theorem toReal_aqRootMid (a : AQ) (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) :
    toReal (aqRootMid a ha₁ ha₄) = Real.sqrt (AppRationals.toQ a) :=
  toReal_mk_eq_of_approx_le (aqRootMidRaw a ha₁ ha₄) (Real.sqrt (AppRationals.toQ a))
    fun hε ↦ le_trans (abs_toQ_aqRootApprox_sub_sqrt_le ha₁ ha₄ (aqRootIndex _))
      (two_zpow_aqRootIndex_le hε)

/-- Defining equation `(aqRootMid a ha₁ ha₄) ^ 2 = ofAQ a` on `CReal AQ`. -/
theorem aqRootMid_sq (a : AQ) (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) :
    (aqRootMid a ha₁ ha₄) ^ 2 = ofAQ a := by
  apply toReal_injective
  rw [sq, toReal_mul, toReal_aqRootMid, toReal_ofAQ, ← sq, Real.sq_sqrt]
  have ha0q : (0 : ℚ) ≤ AppRationals.toQ a := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr (le_trans zero_le_one ha₁)
    simpa using h
  exact_mod_cast ha0q

end MidSquareRoot

/-! ### Domain Extension of Square Root on `CReal AQ` -/

section DomainExtension

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
  [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ]

private lemma aqSqrtScale_mem {a : AQ} (ha : (0 : AQ) < a) :
    (1 : AQ) ≤ ShiftL.shiftl a (-(2 * (Int.log 2 (AppRationals.toQ a) / 2))) ∧
      ShiftL.shiftl a (-(2 * (Int.log 2 (AppRationals.toQ a) / 2))) ≤ 4 := by
  set q : ℚ := AppRationals.toQ a
  have hq_pos : 0 < q := by
    simpa [q] using (AppRationals.toQ_lt_iff (AQ := AQ)).mpr ha
  set e : ℤ := Int.log 2 q
  set k : ℤ := e / 2
  have he_lo : (2 : ℚ) ^ e ≤ q := Int.zpow_log_le_self (by norm_num : 1 < (2 : ℕ)) hq_pos
  have he_hi : q < (2 : ℚ) ^ (e + 1) :=
    Int.lt_zpow_succ_log_self (by norm_num : 1 < (2 : ℕ)) q
  have hk_lo : 2 * k ≤ e := by
    dsimp [k]; omega
  have hk_hi : e + 1 ≤ 2 * k + 2 := by
    dsimp [k]; omega
  have h2_ge : (1 : ℚ) ≤ 2 := by norm_num
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hpow_lo : (2 : ℚ) ^ (2 * k) ≤ q :=
    le_trans (zpow_le_zpow_right₀ h2_ge hk_lo) he_lo
  have hpow_hi : q ≤ (2 : ℚ) ^ (2 * k + 2) :=
    le_of_lt (lt_of_lt_of_le he_hi (zpow_le_zpow_right₀ h2_ge hk_hi))
  have hpos2k : (0 : ℚ) < (2 : ℚ) ^ (-(2 * k)) := zpow_pos (by norm_num) _
  rw [← AppRationals.toQ_le_iff (AQ := AQ), ← AppRationals.toQ_le_iff (AQ := AQ),
    toQ_shiftl, map_one, map_ofNat]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hpow_lo (le_of_lt hpos2k)
    have h1 : (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (-(2 * k)) = 1 := by
      rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero]
    rwa [h1] at hmul
  · have hmul := mul_le_mul_of_nonneg_right hpow_hi (le_of_lt hpos2k)
    have h4 : (2 : ℚ) ^ (2 * k + 2) * (2 : ℚ) ^ (-(2 * k)) = 4 := by
      rw [← zpow_add₀ h2ne, show (2 * k + 2) + -(2 * k) = 2 by ring]
      norm_num
    rwa [h4] at hmul

/-- Constructive square root on embedded approximate rationals `AQ`, using `aqRootMid` on `[1, 4]`
and `4 ^ k` `ShiftL` scaling outside `[1, 4]` (with totalized default `0` for `a ≤ 0`). -/
noncomputable def aqSqrtPoint (a : AQ) : CReal AQ :=
  if hmid : (1 : AQ) ≤ a ∧ a ≤ 4 then
    aqRootMid a hmid.1 hmid.2
  else if ha : (0 : AQ) < a then
    let k : ℤ := Int.log 2 (AppRationals.toQ a) / 2
    let hscale := aqSqrtScale_mem ha
    ofAQ (ShiftL.shiftl (1 : AQ) k) * aqRootMid (ShiftL.shiftl a (-(2 * k))) hscale.1 hscale.2
  else
    0

/-- Real value of `aqSqrtPoint a` equals `Real.sqrt (AppRationals.toQ a)` for every `a : AQ`. -/
theorem toReal_aqSqrtPoint (a : AQ) :
    toReal (aqSqrtPoint a) = Real.sqrt (AppRationals.toQ a) := by
  dsimp [aqSqrtPoint]
  split_ifs with hmid ha
  · exact toReal_aqRootMid a hmid.1 hmid.2
  · set k : ℤ := Int.log 2 (AppRationals.toQ a) / 2
    rw [toReal_mul, toReal_ofAQ, toReal_aqRootMid, toQ_shiftl, toQ_shiftl, map_one, one_mul]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hsq : (2 : ℝ) ^ k = Real.sqrt ((2 : ℝ) ^ (2 * k)) := by
      have hsq_eq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
        rw [← zpow_natCast ((2 : ℝ) ^ k) 2, ← zpow_mul, mul_comm]
        push_cast; rfl
      rw [← hsq_eq, Real.sqrt_sq (le_of_lt h2pos)]
    rw [hsq, ← Real.sqrt_mul (zpow_nonneg (by norm_num) _)]
    congr 1
    calc (2 : ℝ) ^ (2 * k) * ((AppRationals.toQ a : ℝ) * (2 : ℝ) ^ (-(2 * k)))
        = (AppRationals.toQ a : ℝ) * ((2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ (-(2 * k))) := by ring
      _ = (AppRationals.toQ a : ℝ) := by
            rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, mul_one]
  · rw [toReal_zero]
    have ha_le : a ≤ 0 := le_of_not_gt ha
    have hq_le : AppRationals.toQ a ≤ 0 := by
      have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha_le
      simpa using h
    exact (Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast hq_le)).symm

private lemma abs_sqrt_sub_sqrt_le (u v : ℝ) :
    |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
  have hnonneg_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
    have h1 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have h2 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have hdiff_sq : (Real.sqrt b - Real.sqrt a) ^ 2 ≤ b - a := by
      have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
      have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
      have hcross : 0 ≤ 2 * Real.sqrt a * (Real.sqrt b - Real.sqrt a) :=
        mul_nonneg (mul_nonneg (by norm_num) h2) (sub_nonneg.mpr h1)
      nlinarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    have hle : |Real.sqrt b - Real.sqrt a| ≤ Real.sqrt (b - a) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdiff_sq
    rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hle
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  set u' := max u 0
  set v' := max v 0
  have hu_eq : Real.sqrt u = Real.sqrt u' := by
    rcases le_total u 0 with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos h, show u' = 0 by exact max_eq_right h, Real.sqrt_zero]
    · rw [show u' = u by exact max_eq_left h]
  have hv_eq : Real.sqrt v = Real.sqrt v' := by
    rcases le_total v 0 with h | h
    · rw [Real.sqrt_eq_zero_of_nonpos h, show v' = 0 by exact max_eq_right h, Real.sqrt_zero]
    · rw [show v' = v by exact max_eq_left h]
  have huv_le : |u' - v'| ≤ |u - v| := by
    rw [abs_le]
    rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
    · simp [u', v', max_eq_right hu, max_eq_right hv, abs_nonneg]
    · simp only [u', v', max_eq_right hu, max_eq_left hv, zero_sub]
      constructor
      · linarith [le_abs_self (v - u), abs_sub_comm u v]
      · linarith [abs_nonneg (u - v)]
    · simp only [u', v', max_eq_left hu, max_eq_right hv, sub_zero]
      constructor
      · linarith [abs_nonneg (u - v)]
      · linarith [le_abs_self (u - v)]
    · simp only [u', v', max_eq_left hu, max_eq_left hv]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  rw [hu_eq, hv_eq]
  have hle_pos : |Real.sqrt u' - Real.sqrt v'| ≤ Real.sqrt |u' - v'| := by
    rcases le_total u' v' with h | h
    · exact hnonneg_sq u' v' (le_max_right u 0) (le_max_right v 0) h
    · rw [abs_sub_comm (Real.sqrt u'), abs_sub_comm u']
      exact hnonneg_sq v' u' (le_max_right v 0) (le_max_right u 0) h
  exact le_trans hle_pos (Real.sqrt_le_sqrt huv_le)

/-- `aqSqrtPoint : AQ → CReal AQ` is uniformly continuous with modulus `ε ↦ ε ^ 2`. -/
theorem uniformContinuousWith_aqSqrtPoint :
    UniformContinuousWith (fun ε : ℚ ↦ ε ^ 2) (aqSqrtPoint (AQ := AQ)) where
  μ_pos _ hε := sq_pos_of_pos hε
  modulus {ε a₁ a₂} hε ha := by
    rw [ball_appRationals_iff] at ha
    refine ball_of_abs_toReal_sub_le hε ?_
    rw [toReal_aqSqrtPoint, toReal_aqSqrtPoint]
    have har : |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| ≤ (ε : ℝ) ^ 2 := by
      exact_mod_cast ha
    calc |Real.sqrt (AppRationals.toQ a₁) - Real.sqrt (AppRationals.toQ a₂)|
        ≤ Real.sqrt |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| :=
          abs_sqrt_sub_sqrt_le _ _
      _ ≤ Real.sqrt ((ε : ℝ) ^ 2) := Real.sqrt_le_sqrt har
      _ = (ε : ℝ) := Real.sqrt_sq (by exact_mod_cast le_of_lt hε)

/-- Square root on `CReal AQ` extended across `[0, ∞)` by lifting `aqSqrtPoint` (Wolfram's
algorithm on `[1, 4]` extended via `4 ^ k` `ShiftL` scaling) along `BallCompletion.bind`. -/
noncomputable def crealSqrt (x : CReal AQ) : CReal AQ :=
  BallCompletion.bind aqSqrtPoint uniformContinuousWith_aqSqrtPoint x

/-- Unfolding definition of `crealSqrt`. -/
theorem crealSqrt_def (x : CReal AQ) :
    crealSqrt x = BallCompletion.bind aqSqrtPoint uniformContinuousWith_aqSqrtPoint x := by
  unfold crealSqrt
  rfl

/-- `toReal` commutes with `crealSqrt`. -/
@[simp]
theorem toReal_crealSqrt (x : CReal AQ) :
    toReal (crealSqrt x) = Real.sqrt (toReal x) :=
  toReal_bind_of_continuousAt uniformContinuousWith_aqSqrtPoint Real.sqrt x
    Real.continuous_sqrt.continuousAt toReal_aqSqrtPoint

/-- For every `x ≥ 0` in `CReal AQ`, `crealSqrt x ^ 2 = x`. -/
theorem crealSqrt_sq {x : CReal AQ} (hx : 0 ≤ x) :
    crealSqrt x ^ 2 = x := by
  apply toReal_injective
  rw [sq, toReal_mul, toReal_crealSqrt, ← sq, Real.sq_sqrt]
  simpa [le_iff_toReal_le] using hx

/-- Range-reduction scaling identity `√x = 2 * √(x / 4)` on `CReal AQ`. -/
theorem crealSqrt_scale_four (x : CReal AQ) :
    crealSqrt x = 2 * crealSqrt (x * ofRat (1 / 4)) := by
  apply toReal_injective
  have h2 : toReal (2 : CReal AQ) = 2 := by
    rw [show (2 : CReal AQ) = ((2 : ℕ) : CReal AQ) by norm_num, toReal_natCast]
    norm_num
  rw [toReal_crealSqrt, toReal_mul, h2, toReal_crealSqrt, toReal_mul, toReal_ofRat]
  push_cast
  have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rw [Real.sqrt_mul' (toReal x) h14]
  have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  ring

/-- `crealSqrt (ofAQ a)` coincides with `aqRootMid a ha₁ ha₄` on `1 ≤ a ≤ 4`. -/
theorem crealSqrt_ofAQ_mid (a : AQ) (ha₁ : (1 : AQ) ≤ a) (ha₄ : a ≤ 4) :
    crealSqrt (ofAQ a) = aqRootMid a ha₁ ha₄ := by
  rw [crealSqrt_def, ofAQ_def, BallCompletion.bind_pure]
  dsimp only [aqSqrtPoint]
  split_ifs with h
  · rfl
  all_goals exact absurd ⟨ha₁, ha₄⟩ h

end DomainExtension

/-! ### Newton Iteration on `ℚ`, `AQ`, and `CReal AQ` -/

section NewtonIteration

/-- Exact rational Newton step `r ↦ r / 2 + a / (2 * r)` for approximating `√a`. -/
@[expose] def newtonStepQ (a r : ℚ) : ℚ :=
  r / 2 + a / (2 * r)

/-- Unfolding definition of `newtonStepQ`. -/
theorem newtonStepQ_def (a r : ℚ) :
    newtonStepQ a r = r / 2 + a / (2 * r) := rfl

private theorem newtonStepQ_eq_half_add (a r : ℚ) :
    newtonStepQ a r = (r + a / r) / 2 := by
  rw [newtonStepQ_def]
  ring

/-- Quadratic convergence identity for the exact rational Newton step: when `s ^ 2 = a` and
`r ≠ 0`, `newtonStepQ a r - s = (r - s) ^ 2 / (2 * r)`. -/
theorem newtonStepQ_sub_sq {a r s : ℚ} (hs : s ^ 2 = a) (hr : r ≠ 0) :
    newtonStepQ a r - s = (r - s) ^ 2 / (2 * r) := by
  rw [newtonStepQ_def, ← hs]
  field_simp [hr]
  ring

private theorem abs_newtonStepQ_sub_le {a u₁ u₂ m : ℚ}
    (hm : 0 < m) (hu₁ : m ≤ u₁) (hu₂ : m ≤ u₂) :
    |newtonStepQ a u₁ - newtonStepQ a u₂| ≤
      ((1 + |a| / (u₁ * u₂)) / 2) * |u₁ - u₂| := by
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hm hu₁
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hm hu₂
  have hprod_pos : 0 < u₁ * u₂ := mul_pos hu₁_pos hu₂_pos
  have hdiff : newtonStepQ a u₁ - newtonStepQ a u₂ =
      (u₁ - u₂) * ((1 - a / (u₁ * u₂)) / 2) := by
    rw [newtonStepQ_def, newtonStepQ_def]
    field_simp [ne_of_gt hu₁_pos, ne_of_gt hu₂_pos]
    ring
  rw [hdiff, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have habs_div : |1 - a / (u₁ * u₂)| ≤ 1 + |a| / (u₁ * u₂) := by
    calc |1 - a / (u₁ * u₂)|
        ≤ |(1 : ℚ)| + |a / (u₁ * u₂)| := abs_sub _ _
      _ = 1 + |a| / (u₁ * u₂) := by rw [abs_one, abs_div, abs_of_pos hprod_pos]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  exact div_le_div_of_nonneg_right habs_div (by norm_num)

section NewtonApprox

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]
  [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ]

/-- Approximate-division Newton step `(r + appDiv a r (qdlog2 ε)) ≪ (-1)` on `AQ`. -/
@[expose] def newtonStepApprox (a r : AQ) (ε : ℚ) : AQ :=
  ShiftL.shiftl (r + AppDiv.appDiv a r (qdlog2 ε)) (-1 : ℤ)

omit [LinearOrder AQ] [IsStrictOrderedRing AQ] [AppApprox AQ] [AppRationals AQ]
  [ShiftLSpec AQ ℤ] in
/-- Unfolding definition of `newtonStepApprox`. -/
theorem newtonStepApprox_def (a r : AQ) (ε : ℚ) :
    newtonStepApprox a r ε = ShiftL.shiftl (r + AppDiv.appDiv a r (qdlog2 ε)) (-1 : ℤ) := rfl

/-- Accuracy bound for `newtonStepApprox`: for `0 < ε`, `toQ (newtonStepApprox a r ε)` approximates
`(toQ r + toQ a / toQ r) / 2` to within `ε / 2`. -/
theorem abs_toQ_newtonStepApprox_sub_le (a r : AQ) {ε : ℚ} (hε : 0 < ε) :
    |AppRationals.toQ (newtonStepApprox a r ε) -
        (AppRationals.toQ r + AppRationals.toQ a / AppRationals.toQ r) / 2| ≤ ε / 2 := by
  rw [newtonStepApprox_def, toQ_shiftl, map_add]
  have hpow : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  rw [hpow]
  have hdiff : (AppRationals.toQ r + AppRationals.toQ (AppDiv.appDiv a r (qdlog2 ε))) * (1 / 2) -
      (AppRationals.toQ r + AppRationals.toQ a / AppRationals.toQ r) / 2 =
      (AppRationals.toQ (AppDiv.appDiv a r (qdlog2 ε)) -
        AppRationals.toQ a / AppRationals.toQ r) / 2 := by ring
  rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
  have hdiv := le_trans (AppRationals.aq_div a r (qdlog2 ε)) (two_zpow_qdlog2_le hε)
  linarith

end NewtonApprox

section NewtonLifting

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private noncomputable def ofRatApprox (q ε : ℚ) : AQ :=
  if hε : 0 < ε then Classical.choose (AppRationals.aq_dense (AQ := AQ) q ε hε) else (0 : AQ)

private theorem abs_toQ_ofRatApprox_sub_le (q : ℚ) {ε : ℚ} (hε : 0 < ε) :
    |AppRationals.toQ (ofRatApprox (AQ := AQ) q ε) - q| ≤ ε := by
  dsimp [ofRatApprox]
  split_ifs
  exact Classical.choose_spec (AppRationals.aq_dense (AQ := AQ) q ε hε)

private def clampQ (m M q : ℚ) : ℚ :=
  max m (min M q)

private theorem clampQ_mem {m M : ℚ} (hM : m ≤ M) (q : ℚ) :
    m ≤ clampQ m M q ∧ clampQ m M q ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_left _ _)⟩

private theorem clampQ_eq_self {m M q : ℚ} (hm : m ≤ q) (hM : q ≤ M) :
    clampQ m M q = q := by
  dsimp [clampQ]
  rw [min_eq_right hM, max_eq_right hm]

private theorem abs_clampQ_sub_le (m M q₁ q₂ : ℚ) :
    |clampQ m M q₁ - clampQ m M q₂| ≤ |q₁ - q₂| := by
  dsimp [clampQ]
  have hmin : |min M q₁ - min M q₂| ≤ |q₁ - q₂| := by
    rcases le_total M q₁ with h1 | h1 <;> rcases le_total M q₂ with h2 | h2
    · simp [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right h1, min_eq_right h2]
  rcases le_total m (min M q₁) with h1 | h1 <;> rcases le_total m (min M q₂) with h2 | h2
  · simpa [max_eq_right h1, max_eq_right h2] using hmin
  · rw [max_eq_right h1, max_eq_left h2]
    have hdiff : |min M q₁ - m| ≤ |min M q₁ - min M q₂| := by
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]
      linarith
    exact le_trans hdiff hmin
  · rw [max_eq_left h1, max_eq_right h2]
    have hdiff : |m - min M q₂| ≤ |min M q₁ - min M q₂| := by
      rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]
      linarith
    exact le_trans hdiff hmin
  · simp [max_eq_left h1, max_eq_left h2]

private theorem abs_clampQ_sub_self_le {m M q : ℚ} {y d : ℝ}
    (hM : m ≤ M) (hym : (m : ℝ) ≤ y) (hyM : y ≤ (M : ℝ)) (h : |(q : ℝ) - y| ≤ d) :
    |(clampQ m M q : ℝ) - y| ≤ d := by
  dsimp [clampQ]
  rcases le_total M q with hMq | hMq
  · have hq_eq : max m (min M q) = M := by rw [min_eq_left hMq, max_eq_right hM]
    have hr_eq : ((max m (min M q) : ℚ) : ℝ) = (M : ℝ) := by exact_mod_cast hq_eq
    rw [hr_eq, abs_of_nonneg (by linarith)]
    rw [abs_le] at h
    have : (M : ℝ) ≤ (q : ℝ) := by exact_mod_cast hMq
    linarith
  · rcases le_total m q with hmq | hmq
    · have hq_eq : max m (min M q) = q := by rw [min_eq_right hMq, max_eq_right hmq]
      have hr_eq : ((max m (min M q) : ℚ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_eq
      rwa [hr_eq]
    · have hq_eq : max m (min M q) = m := by rw [min_eq_right hMq, max_eq_left hmq]
      have hr_eq : ((max m (min M q) : ℚ) : ℝ) = (m : ℝ) := by exact_mod_cast hq_eq
      rw [hr_eq, abs_of_nonpos (by linarith)]
      rw [abs_le] at h
      have : (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmq
      linarith

private def newtonLipConst (a : AQ) (m : ℚ) : ℚ :=
  1 + |AppRationals.toQ a| / m ^ 2

private theorem newtonLipConst_pos (a : AQ) {m : ℚ} (hm : 0 < m) :
    0 < newtonLipConst a m := by
  dsimp [newtonLipConst]
  have hnonneg : 0 ≤ |AppRationals.toQ a| / m ^ 2 := by positivity
  linarith

variable [ShiftL AQ ℤ] [ShiftLSpec AQ ℤ]

private noncomputable def clampedNewtonApprox (a : AQ) (m M : ℚ) (r : AQ) (ε : ℚ) : AQ :=
  if m ≤ AppRationals.toQ r ∧ AppRationals.toQ r ≤ M then
    newtonStepApprox a r ε
  else
    let q₀ : ℚ := clampQ m M (AppRationals.toQ r)
    let δ : ℚ := min (m / 2) (ε / (4 * newtonLipConst a m))
    newtonStepApprox a (ofRatApprox q₀ δ) (ε / 2)

private theorem abs_toQ_clampedNewtonApprox_sub_le (a : AQ) {m M : ℚ}
    (hm : 0 < m) (hM : m ≤ M) (r : AQ) {ε : ℚ} (hε : 0 < ε) :
    |AppRationals.toQ (clampedNewtonApprox a m M r ε) -
        newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r))| ≤ ε := by
  dsimp [clampedNewtonApprox]
  split_ifs with hmem
  · rw [clampQ_eq_self hmem.1 hmem.2, newtonStepQ_eq_half_add]
    exact le_trans (abs_toQ_newtonStepApprox_sub_le a r hε) (by linarith)
  · set q₀ : ℚ := clampQ m M (AppRationals.toQ r)
    have hL : 0 < newtonLipConst a m := newtonLipConst_pos a hm
    set δ : ℚ := min (m / 2) (ε / (4 * newtonLipConst a m))
    have hδ : 0 < δ := lt_min (half_pos hm) (div_pos hε (mul_pos (by norm_num) hL))
    set r' : AQ := ofRatApprox q₀ δ
    have hr'q : |AppRationals.toQ r' - q₀| ≤ δ := abs_toQ_ofRatApprox_sub_le q₀ hδ
    have hq₀_ge : m ≤ q₀ := (clampQ_mem hM (AppRationals.toQ r)).1
    have hδ1 : δ ≤ m / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε / (4 * newtonLipConst a m) := min_le_right _ _
    have hr'_ge : m / 2 ≤ AppRationals.toQ r' := by
      rw [abs_le] at hr'q
      linarith
    have hq₀_half : m / 2 ≤ q₀ := by linarith
    have hstep1 : |AppRationals.toQ (newtonStepApprox a r' (ε / 2)) -
        newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r')| ≤ (ε / 2) / 2 := by
      rw [newtonStepQ_eq_half_add]
      exact abs_toQ_newtonStepApprox_sub_le a r' (half_pos hε)
    have hstep2 := abs_newtonStepQ_sub_le (a := AppRationals.toQ a)
      (half_pos hm) hr'_ge hq₀_half
    have hprod_ge : m ^ 2 / 4 ≤ AppRationals.toQ r' * q₀ := by nlinarith
    have hm4_pos : 0 < m ^ 2 / 4 := by positivity
    have hdiv_le : |AppRationals.toQ a| / (AppRationals.toQ r' * q₀) ≤
        |AppRationals.toQ a| / (m ^ 2 / 4) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hm4_pos hprod_ge
    have hlip_le : (1 + |AppRationals.toQ a| / (AppRationals.toQ r' * q₀)) / 2 ≤
        2 * newtonLipConst a m := by
      dsimp [newtonLipConst]
      have h4 : |AppRationals.toQ a| / (m ^ 2 / 4) = 4 * (|AppRationals.toQ a| / m ^ 2) := by
        ring
      linarith
    have hstep2' : |newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r') -
        newtonStepQ (AppRationals.toQ a) q₀| ≤ ε / 2 := by
      have hne : newtonLipConst a m ≠ 0 := ne_of_gt hL
      calc |newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r') -
              newtonStepQ (AppRationals.toQ a) q₀|
          ≤ ((1 + |AppRationals.toQ a| / (AppRationals.toQ r' * q₀)) / 2) *
              |AppRationals.toQ r' - q₀| := hstep2
        _ ≤ (2 * newtonLipConst a m) * δ :=
              mul_le_mul hlip_le hr'q (abs_nonneg _) (by positivity)
        _ ≤ (2 * newtonLipConst a m) * (ε / (4 * newtonLipConst a m)) :=
              mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = ε / 2 := by field_simp [hne]; ring
    calc |AppRationals.toQ (newtonStepApprox a r' (ε / 2)) -
            newtonStepQ (AppRationals.toQ a) q₀|
        ≤ |AppRationals.toQ (newtonStepApprox a r' (ε / 2)) -
              newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r')| +
            |newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r') -
              newtonStepQ (AppRationals.toQ a) q₀| := abs_sub_le _ _ _
      _ ≤ (ε / 2) / 2 + ε / 2 := add_le_add hstep1 hstep2'
      _ ≤ ε := by linarith

private noncomputable def newtonStepPointRaw (a : AQ) {m M : ℚ}
    (hm : 0 < m) (hM : m ≤ M) (r : AQ) : BallCompletionRaw AQ where
  approx := clampedNewtonApprox a m M r
  cauchy {ε₁ ε₂} h₁ h₂ := by
    rw [ball_appRationals_iff]
    have ha₁ := abs_toQ_clampedNewtonApprox_sub_le a hm hM r h₁
    have ha₂ := abs_toQ_clampedNewtonApprox_sub_le a hm hM r h₂
    calc |AppRationals.toQ (clampedNewtonApprox a m M r ε₁) -
            AppRationals.toQ (clampedNewtonApprox a m M r ε₂)|
        ≤ |AppRationals.toQ (clampedNewtonApprox a m M r ε₁) -
              newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r))| +
            |newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r)) -
              AppRationals.toQ (clampedNewtonApprox a m M r ε₂)| := abs_sub_le _ _ _
      _ = |AppRationals.toQ (clampedNewtonApprox a m M r ε₁) -
              newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r))| +
            |AppRationals.toQ (clampedNewtonApprox a m M r ε₂) -
              newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r))| := by
            rw [abs_sub_comm (newtonStepQ _ _)]
      _ ≤ ε₁ + ε₂ := add_le_add ha₁ ha₂

/-- Uniformly continuous lifting of the approximate-division Newton step to `AQ → CReal AQ`
on a bounded away-from-zero interval `[m, M]` (`0 < m ≤ M`). -/
noncomputable def newtonStepPoint (a : AQ) (m M : ℚ) (hm : 0 < m) (hM : m ≤ M) (r : AQ) :
    CReal AQ :=
  BallCompletion.mk (newtonStepPointRaw a hm hM r)

private theorem toReal_newtonStepPoint (a : AQ) (m M : ℚ) (hm : 0 < m) (hM : m ≤ M) (r : AQ) :
    toReal (newtonStepPoint a m M hm hM r) =
      (newtonStepQ (AppRationals.toQ a) (clampQ m M (AppRationals.toQ r)) : ℝ) :=
  toReal_mk_eq_of_approx_le (newtonStepPointRaw a hm hM r) _ fun hε ↦ by
    exact_mod_cast abs_toQ_clampedNewtonApprox_sub_le a hm hM r hε

/-- On `m ≤ toQ r ≤ M`, `toReal (newtonStepPoint a m M hm hM r)` agrees with the exact Newton
step `(toQ r + toQ a / toQ r) / 2`. -/
theorem toReal_newtonStepPoint_of_mem {a : AQ} {m M : ℚ} (hm : 0 < m) (hM : m ≤ M)
    {r : AQ} (hrm : m ≤ AppRationals.toQ r) (hrM : AppRationals.toQ r ≤ M) :
    toReal (newtonStepPoint a m M hm hM r) =
      (newtonStepQ (AppRationals.toQ a) (AppRationals.toQ r) : ℝ) := by
  rw [toReal_newtonStepPoint, clampQ_eq_self hrm hrM]

/-- `newtonStepPoint a m M hm hM : AQ → CReal AQ` is uniformly continuous with linear modulus
`ε ↦ ε / (1 + |toQ a| / m ^ 2)`. -/
theorem uniformContinuousWith_newtonStepPoint (a : AQ) (m M : ℚ) (hm : 0 < m) (hM : m ≤ M) :
    UniformContinuousWith (fun ε : ℚ ↦ ε / (1 + |AppRationals.toQ a| / m ^ 2))
      (newtonStepPoint a m M hm hM) where
  μ_pos ε hε := div_pos hε (newtonLipConst_pos a hm)
  modulus {ε r₁ r₂} hε hball := by
    rw [ball_appRationals_iff] at hball
    rw [newtonStepPoint, newtonStepPoint, BallCompletion.ball_mk_iff hε]
    intro δ₁ δ₂ h₁ h₂
    rw [ball_appRationals_iff]
    set u₁ : ℚ := clampQ m M (AppRationals.toQ r₁)
    set u₂ : ℚ := clampQ m M (AppRationals.toQ r₂)
    have hu₁ : m ≤ u₁ := (clampQ_mem hM (AppRationals.toQ r₁)).1
    have hu₂ : m ≤ u₂ := (clampQ_mem hM (AppRationals.toQ r₂)).1
    have hlip := abs_newtonStepQ_sub_le (a := AppRationals.toQ a) hm hu₁ hu₂
    have hprod_ge : m ^ 2 ≤ u₁ * u₂ := by nlinarith
    have hdiv_le : |AppRationals.toQ a| / (u₁ * u₂) ≤ |AppRationals.toQ a| / m ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) hprod_ge
    have hconst_le : (1 + |AppRationals.toQ a| / (u₁ * u₂)) / 2 ≤
        1 + |AppRationals.toQ a| / m ^ 2 := by
      have ha_nonneg : 0 ≤ |AppRationals.toQ a| / m ^ 2 := by positivity
      linarith
    have hclamp : |u₁ - u₂| ≤ |AppRationals.toQ r₁ - AppRationals.toQ r₂| :=
      abs_clampQ_sub_le m M (AppRationals.toQ r₁) (AppRationals.toQ r₂)
    have hL : 0 < 1 + |AppRationals.toQ a| / m ^ 2 := newtonLipConst_pos a hm
    have hq_diff : |newtonStepQ (AppRationals.toQ a) u₁ -
        newtonStepQ (AppRationals.toQ a) u₂| ≤ ε := by
      calc |newtonStepQ (AppRationals.toQ a) u₁ - newtonStepQ (AppRationals.toQ a) u₂|
          ≤ ((1 + |AppRationals.toQ a| / (u₁ * u₂)) / 2) * |u₁ - u₂| := hlip
        _ ≤ (1 + |AppRationals.toQ a| / m ^ 2) *
              |AppRationals.toQ r₁ - AppRationals.toQ r₂| :=
              mul_le_mul hconst_le hclamp (abs_nonneg _) (le_of_lt hL)
        _ ≤ (1 + |AppRationals.toQ a| / m ^ 2) *
              (ε / (1 + |AppRationals.toQ a| / m ^ 2)) :=
              mul_le_mul_of_nonneg_left hball (le_of_lt hL)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
    have ha₁ := abs_toQ_clampedNewtonApprox_sub_le a hm hM r₁ h₁
    have ha₂ := abs_toQ_clampedNewtonApprox_sub_le a hm hM r₂ h₂
    dsimp [newtonStepPointRaw]
    calc |AppRationals.toQ (clampedNewtonApprox a m M r₁ δ₁) -
            AppRationals.toQ (clampedNewtonApprox a m M r₂ δ₂)|
        ≤ |AppRationals.toQ (clampedNewtonApprox a m M r₁ δ₁) -
              newtonStepQ (AppRationals.toQ a) u₁| +
            |newtonStepQ (AppRationals.toQ a) u₁ -
              AppRationals.toQ (clampedNewtonApprox a m M r₂ δ₂)| := abs_sub_le _ _ _
      _ ≤ |AppRationals.toQ (clampedNewtonApprox a m M r₁ δ₁) -
              newtonStepQ (AppRationals.toQ a) u₁| +
            (|newtonStepQ (AppRationals.toQ a) u₁ -
              newtonStepQ (AppRationals.toQ a) u₂| +
            |newtonStepQ (AppRationals.toQ a) u₂ -
              AppRationals.toQ (clampedNewtonApprox a m M r₂ δ₂)|) := by
            gcongr
            exact abs_sub_le _ _ _
      _ = |AppRationals.toQ (clampedNewtonApprox a m M r₁ δ₁) -
              newtonStepQ (AppRationals.toQ a) u₁| +
            |newtonStepQ (AppRationals.toQ a) u₁ - newtonStepQ (AppRationals.toQ a) u₂| +
            |AppRationals.toQ (clampedNewtonApprox a m M r₂ δ₂) -
              newtonStepQ (AppRationals.toQ a) u₂| := by
            rw [abs_sub_comm (newtonStepQ (AppRationals.toQ a) u₂), add_assoc]
      _ ≤ δ₁ + ε + δ₂ := add_le_add (add_le_add ha₁ hq_diff) ha₂
      _ = ε + δ₁ + δ₂ := by ring

/-- Kleisli-lifted Newton iteration operator
`BallCompletion.bind (newtonStepPoint a m M hm hM) ... : CReal AQ → CReal AQ` on any bounded
away-from-zero interval `[m, M]`. -/
noncomputable def newtonStepCReal (a : AQ) (m M : ℚ) (hm : 0 < m) (hM : m ≤ M) :
    CReal AQ → CReal AQ :=
  BallCompletion.bind (newtonStepPoint a m M hm hM)
    (uniformContinuousWith_newtonStepPoint a m M hm hM)

/-- `newtonStepCReal` agrees with `newtonStepPoint` on embedded approximate rationals `ofAQ r`. -/
@[simp]
theorem newtonStepCReal_ofAQ (a : AQ) (m M : ℚ) (hm : 0 < m) (hM : m ≤ M) (r : AQ) :
    newtonStepCReal a m M hm hM (ofAQ r) = newtonStepPoint a m M hm hM r :=
  BallCompletion.bind_pure (uniformContinuousWith_newtonStepPoint a m M hm hM) r

/-- For every `x ∈ [ofRat m, ofRat M]` in `CReal AQ`, `newtonStepCReal a m M hm hM x` realizes
the exact Newton step `(toReal x + toQ a / toReal x) / 2`. -/
theorem toReal_newtonStepCReal_of_mem {a : AQ} {m M : ℚ} (hm : 0 < m) (hM : m ≤ M)
    {x : CReal AQ} (hxm : ofRat m ≤ x) (hxM : x ≤ ofRat M) :
    toReal (newtonStepCReal a m M hm hM x) =
      (toReal x + (AppRationals.toQ a : ℝ) / toReal x) / 2 := by
  have hxm_r : (m : ℝ) ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_ofRat] using hxm
  have hxM_r : toReal x ≤ (M : ℝ) := by
    simpa [le_iff_toReal_le, toReal_ofRat] using hxM
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hx_pos : (0 : ℝ) < toReal x := lt_of_lt_of_le hm_pos_r hxm_r
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
  set L : ℚ := 1 + |AppRationals.toQ a| / m ^ 2
  have hL : 0 < L := newtonLipConst_pos a hm
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 3 by linarith)
  have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
  set γ : ℚ := ε / L
  have hγ : 0 < γ := div_pos hεq hL
  set r : AQ := (BallCompletion.out x).approx γ
  have hx_r : |toReal x - toReal (ofAQ r)| ≤ (γ : ℝ) := by
    rw [toReal_ofAQ]
    exact abs_toReal_sub_toQ_le (BallCompletion.mk_out x) hγ
  have hbind_uc :=
    BallCompletion.uniformContinuousWith_bind (uniformContinuousWith_newtonStepPoint a m M hm hM)
  have hball_fx : BallMetricSpace.ball (2 * ε)
      (newtonStepCReal a m M hm hM x) (newtonStepPoint a m M hm hM r) := by
    have h2ε : 0 < 2 * ε := by linarith
    have hmod : (2 * ε) / 2 / L = γ := by
      dsimp [γ]
      ring
    rw [← newtonStepCReal_ofAQ a m M hm hM r]
    refine hbind_uc.modulus h2ε (ball_of_abs_toReal_sub_le (div_pos (half_pos h2ε) hL) ?_)
    rw [hmod]
    exact hx_r
  have hfx_fr : |toReal (newtonStepCReal a m M hm hM x) -
      toReal (newtonStepPoint a m M hm hM r)| ≤ 2 * (ε : ℝ) := by
    have h := abs_toReal_sub_le_of_ball (show 0 < 2 * ε by linarith) hball_fx
    push_cast at h
    exact h
  set u : ℚ := clampQ m M (AppRationals.toQ r)
  have hur_ge : (m : ℝ) ≤ (u : ℝ) := by exact_mod_cast (clampQ_mem hM (AppRationals.toQ r)).1
  have hur_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le hm_pos_r hur_ge
  have hu_x : |(u : ℝ) - toReal x| ≤ (γ : ℝ) := by
    rw [toReal_ofAQ, abs_sub_comm] at hx_r
    exact abs_clampQ_sub_self_le hM hxm_r hxM_r hx_r
  have hprod_ge : (m : ℝ) ^ 2 ≤ (u : ℝ) * toReal x := by nlinarith
  have hprod_pos : (0 : ℝ) < (u : ℝ) * toReal x := mul_pos hur_pos hx_pos
  have hdiff_exact : (newtonStepQ (AppRationals.toQ a) u : ℝ) -
      (toReal x + (AppRationals.toQ a : ℝ) / toReal x) / 2 =
      ((u : ℝ) - toReal x) * ((1 - (AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)) / 2) := by
    rw [newtonStepQ_def]
    push_cast
    field_simp [ne_of_gt hur_pos, ne_of_gt hx_pos]
    ring
  have hfac_le : |(1 - (AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)) / 2| ≤ (L : ℝ) := by
    have h1 : |1 - (AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)| ≤
        1 + |(AppRationals.toQ a : ℝ)| / ((u : ℝ) * toReal x) := by
      calc |1 - (AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)|
          ≤ |(1 : ℝ)| + |(AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)| := abs_sub _ _
        _ = 1 + |(AppRationals.toQ a : ℝ)| / ((u : ℝ) * toReal x) := by
            rw [abs_one, abs_div, abs_of_pos hprod_pos]
    have h2 : |(AppRationals.toQ a : ℝ)| / ((u : ℝ) * toReal x) ≤
        |(AppRationals.toQ a : ℝ)| / (m : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm_pos_r) hprod_ge
    have hLr_eq : (L : ℝ) = 1 + |(AppRationals.toQ a : ℝ)| / (m : ℝ) ^ 2 := by
      dsimp [L]; push_cast; rfl
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hLr_eq]
    linarith
  have hfr_exact : |toReal (newtonStepPoint a m M hm hM r) -
      (toReal x + (AppRationals.toQ a : ℝ) / toReal x) / 2| ≤ (ε : ℝ) := by
    rw [toReal_newtonStepPoint, hdiff_exact, abs_mul]
    have hγr : (γ : ℝ) = (ε : ℝ) / (L : ℝ) := by dsimp [γ]; push_cast; rfl
    have hγ_nonneg : (0 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast le_of_lt hγ
    calc |(u : ℝ) - toReal x| *
            |(1 - (AppRationals.toQ a : ℝ) / ((u : ℝ) * toReal x)) / 2|
        ≤ (γ : ℝ) * (L : ℝ) := mul_le_mul hu_x hfac_le (abs_nonneg _) hγ_nonneg
      _ = (ε : ℝ) := by rw [hγr]; exact div_mul_cancel₀ _ (ne_of_gt hLr)
  calc |toReal (newtonStepCReal a m M hm hM x) -
          (toReal x + (AppRationals.toQ a : ℝ) / toReal x) / 2|
      ≤ |toReal (newtonStepCReal a m M hm hM x) -
            toReal (newtonStepPoint a m M hm hM r)| +
          |toReal (newtonStepPoint a m M hm hM r) -
            (toReal x + (AppRationals.toQ a : ℝ) / toReal x) / 2| := abs_sub_le _ _ _
    _ ≤ 2 * (ε : ℝ) + (ε : ℝ) := add_le_add hfx_fr hfr_exact
    _ ≤ 0 + δ := by linarith [hεlt]

/-- Quadratic error identity for `newtonStepCReal`: if `x ∈ [ofRat m, ofRat M]` and
`s ^ 2 = ofAQ a`, then `toReal (newtonStepCReal a m M hm hM x - s) = (toReal x - toReal s) ^ 2 /
(2 * toReal x)`. -/
theorem toReal_newtonStepCReal_sub_sq {a : AQ} {m M : ℚ} (hm : 0 < m) (hM : m ≤ M)
    {x s : CReal AQ} (hxm : ofRat m ≤ x) (hxM : x ≤ ofRat M) (hs : s ^ 2 = ofAQ a) :
    toReal (newtonStepCReal a m M hm hM x - s) =
      (toReal x - toReal s) ^ 2 / (2 * toReal x) := by
  have hxm_r : (m : ℝ) ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_ofRat] using hxm
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hx_ne : toReal x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm_pos_r hxm_r)
  have hsq : toReal s ^ 2 = (AppRationals.toQ a : ℝ) := by
    have h := congrArg toReal hs
    simpa [sq, toReal_mul, toReal_ofAQ] using h
  rw [toReal_sub, toReal_newtonStepCReal_of_mem hm hM hxm hxM, ← hsq]
  field_simp [hx_ne]
  ring

end NewtonLifting

end NewtonIteration

end Papers.arxiv_1106_3448
