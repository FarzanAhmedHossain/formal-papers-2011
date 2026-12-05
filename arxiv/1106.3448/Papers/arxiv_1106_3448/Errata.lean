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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_1106_3448.CompletionReals
public import Papers.arxiv_1106_3448.Transcendental

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.4 Counterexamples and Sharp Repairs (`arXiv:1106.3448v3`)

This module formalizes genuine-carrier counterexamples and sharp mathematical repairs for
Notes 1–3 in Section 5.4 of `lmcs.tex`:

1. **Swapped factorial denominators in the `atan` and `sin` power series (`lmcs.tex` lines
   757–758)**:
   the compiled display equations write `atan x = ∑ (-1)^i * x^(2i+1) / (2i+1)!` and
   `sin x = ∑ (-1)^i * x^(2i+1) / (2i+1)` for `x ∈ [-1, 1]`. Both fail at `x = 1 ∈ [-1, 1]`
   because `arctan 1 = π / 4 < 4 / 5 < 5 / 6 < sin 1`.
2. **Shift-direction slip in Equation `(5.2)` (`lmcs.tex` line 762)**:
   the compiled identity writes `exp x = (exp (x ≪ 1))^2`, where `x ≪ 1 = 2 * x` under
   `ShiftLSpec`. At `x = 1`, `(exp (1 ≪ 1))^2 = exp 4 ≠ exp 1`. The sharp repair uses shift
   exponent `-1`: `exp x = (exp (x ≪ (-1)))^2 = (exp (x / 2))^2`.
3. **Sign slip in Equation `(5.7)` (`lmcs.tex` line 767)**:
   the compiled identity writes `atan x = π / 4 - atan ((x - 1) / (x + 1))` for `0 < x`, which
   fails for every `x > 0`, `x ≠ 1` (e.g., at `x = ofRat 2`). The sharp repair replaces `-` with
   `+` (or equivalently replaces `(x - 1) / (x + 1)` with `(1 - x) / (1 + x)`).

## Main declarations

- `Papers.«arxiv-1106.3448».instShiftLCRealInt`,
  `Papers.«arxiv-1106.3448».instShiftLSpecCRealInt`.
- `Papers.«arxiv-1106.3448».atan_series_swapped_false_at_one`,
  `Papers.«arxiv-1106.3448».sin_series_swapped_false_at_one`,
  `Papers.«arxiv-1106.3448».atan_series_repaired`,
  `Papers.«arxiv-1106.3448».sin_series_repaired`.
- `Papers.«arxiv-1106.3448».exp_squaring_eq_false_at_one`,
  `Papers.«arxiv-1106.3448».exp_squaring_repaired`,
  `Papers.«arxiv-1106.3448».exp_half_sq`.
- `Papers.«arxiv-1106.3448».atan_cayley_sub_eq_false_at_two`,
  `Papers.«arxiv-1106.3448».atan_cayley_repaired`,
  `Papers.«arxiv-1106.3448».atan_cayley_sub_neg_repaired`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`), Section 5.4,
lines 756–768 (Equations `(5.2)` and `(5.7)`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-1106.3448/README.md`.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder Filter FloatingPoint

open scoped Topology Nat

universe u

section ErrataInstances

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- Canonical binary left shift `x ≪ k = x * ofRat (2 ^ k)` on `CReal AQ`. -/
noncomputable scoped instance instShiftLCRealInt : ShiftL (CReal AQ) ℤ where
  shiftl x k := x * ofRat ((2 : ℚ) ^ k)

theorem shiftl_creal_apply (x : CReal AQ) (k : ℤ) :
    ShiftL.shiftl x k = x * ofRat ((2 : ℚ) ^ k) := rfl

@[simp]
theorem toReal_shiftl_creal (x : CReal AQ) (k : ℤ) :
    toReal (ShiftL.shiftl x k) = toReal x * (2 : ℝ) ^ k := by
  rw [shiftl_creal_apply, toReal_mul, toReal_ofRat]
  push_cast
  rfl

/-- `CReal AQ` satisfies `ShiftLSpec (CReal AQ) ℤ`. -/
noncomputable scoped instance instShiftLSpecCRealInt : ShiftLSpec (CReal AQ) ℤ where
  shiftl_zero x := by
    apply toReal_injective
    simp
  shiftl_one_add x n := by
    apply toReal_injective
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    simp only [toReal_shiftl_creal, toReal_mul, zpow_add₀ h2, zpow_one]
    rw [show toReal (2 : CReal AQ) = 2 by
      rw [show (2 : CReal AQ) = ((2 : ℕ) : CReal AQ) by norm_num, toReal_natCast]; norm_num]
    ring

end ErrataInstances

section ErrataProofs

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-! ### Note 1: Swapped Factorials in `atan` and `sin` Series (`lmcs.tex` lines 757–758) -/

private theorem pi_div_four_lt_sin_one : Real.pi / 4 < Real.sin 1 := by
  have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsin : (1 : ℝ) - (1 : ℝ) ^ 3 / 6 < Real.sin 1 := Real.sin_gt_sub_cube (by norm_num)
  linarith

/-- Counterexample for compiled `lmcs.tex` line 757: at `x = 1 ∈ [-1, 1]`, `toReal (atan 1)` is
`π / 4`, whereas the power series with factorial denominators `∑' i, (-1)^i * x^(2i+1) / (2i+1)!`
evaluates to `sin 1 ≠ π / 4`. -/
theorem atan_series_swapped_false_at_one :
    (-1 : CReal AQ) ≤ 1 ∧ (1 : CReal AQ) ≤ 1 ∧
      toReal (atan (1 : CReal AQ)) ≠
        ∑' i : ℕ, (-1 : ℝ) ^ i * (toReal (1 : CReal AQ)) ^ (2 * i + 1) /
          (((2 * i + 1)! : ℕ) : ℝ) := by
  refine ⟨?_, (le_iff_toReal_le (1 : CReal AQ) 1).mpr le_rfl, ?_⟩
  · rw [le_iff_toReal_le, toReal_neg, toReal_one]
    norm_num
  · have hsin : ∑' i : ℕ, (-1 : ℝ) ^ i * (toReal (1 : CReal AQ)) ^ (2 * i + 1) /
        (((2 * i + 1)! : ℕ) : ℝ) = Real.sin 1 := by
      simpa [toReal_one] using (toReal_sin_eq_tsum (1 : CReal AQ)).symm
    rw [hsin, toReal_atan, toReal_one, Real.arctan_one]
    exact ne_of_lt pi_div_four_lt_sin_one

/-- Counterexample for compiled `lmcs.tex` line 758: at `x = 1 ∈ [-1, 1]`, `toReal (sin 1)` is
`sin 1`, whereas the partial sums without factorials
`∑_{i < n} (-1)^i * x^(2i+1) / (2i+1)` converge to `π / 4 ≠ sin 1`. -/
theorem sin_series_swapped_false_at_one :
    (-1 : CReal AQ) ≤ 1 ∧ (1 : CReal AQ) ≤ 1 ∧
      ¬ Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
        (-1 : ℝ) ^ i * (toReal (1 : CReal AQ)) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
        atTop (𝓝 (toReal (sin (1 : CReal AQ)))) := by
  refine ⟨?_, (le_iff_toReal_le (1 : CReal AQ) 1).mpr le_rfl, ?_⟩
  · rw [le_iff_toReal_le, toReal_neg, toReal_one]
    norm_num
  · intro htend
    have hatan := toReal_atan_eq_tendsto_sum (AQ := AQ) (x := 1)
      (by rw [le_iff_toReal_le, toReal_neg, toReal_one]; norm_num)
      ((le_iff_toReal_le (1 : CReal AQ) 1).mpr le_rfl)
    have heq := tendsto_nhds_unique htend hatan
    rw [toReal_sin, toReal_atan, toReal_one, Real.arctan_one] at heq
    exact ne_of_gt pi_div_four_lt_sin_one heq

/-- Repaired arctangent series on `[-1, 1]`: partial sums without factorials converge to
`toReal (atan x)`. -/
theorem atan_series_repaired {x : CReal AQ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * (toReal x) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      atTop (𝓝 (toReal (atan x))) :=
  toReal_atan_eq_tendsto_sum hx₁ hx₂

/-- Repaired sine series on `[-1, 1]` (and all of `CReal AQ`): the series with factorial
denominators equals `toReal (sin x)`. -/
theorem sin_series_repaired (x : CReal AQ) :
    toReal (sin x) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * (toReal x) ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ) :=
  toReal_sin_eq_tsum x

/-! ### Note 2: Equation `(5.2)` (`exp x = (exp (x ≪ 1))^2`, `lmcs.tex` line 762) -/

/-- Counterexample for compiled Equation `(5.2)`: under `ShiftLSpec` (`x ≪ 1 = 2 * x`),
`exp (1 : CReal AQ) ≠ (exp (ShiftL.shiftl (1 : CReal AQ) 1)) ^ 2` because the right-hand side
evaluates to `exp 4`. -/
theorem exp_squaring_eq_false_at_one :
    exp (1 : CReal AQ) ≠ (exp (ShiftL.shiftl (1 : CReal AQ) (1 : ℤ))) ^ 2 := by
  intro heq
  have hreal := congrArg toReal heq
  rw [toReal_exp, toReal_one, sq, toReal_mul, toReal_exp, toReal_shiftl_creal,
    toReal_one, zpow_one, one_mul, ← Real.exp_add] at hreal
  have hlt : (1 : ℝ) < 2 + 2 := by norm_num
  exact ne_of_lt (Real.exp_strictMono hlt) hreal

/-- Sharp repair for Equation `(5.2)` using shift exponent `-1` (`x ≪ (-1) = x / 2`):
`exp x = (exp (x ≪ (-1))) ^ 2` for all `x : CReal AQ`. -/
theorem exp_squaring_repaired (x : CReal AQ) :
    exp x = (exp (ShiftL.shiftl x (-1 : ℤ))) ^ 2 := by
  apply toReal_injective
  rw [sq, toReal_mul, toReal_exp, toReal_exp, toReal_shiftl_creal, zpow_neg_one, ← Real.exp_add]
  congr 1
  ring

/-- Equivalent rational-half form of the repaired Equation `(5.2)`:
`exp x = (exp (x * ofRat (1 / 2))) ^ 2`. -/
theorem exp_half_sq (x : CReal AQ) :
    exp x = (exp (x * ofRat (1 / 2))) ^ 2 := by
  simpa [shiftl_creal_apply] using exp_squaring_repaired x

/-! ### Note 3: Equation `(5.7)` (`atan x = π / 4 - atan ((x - 1)/(x + 1))`, line 767) -/

/-- Counterexample for compiled Equation `(5.7)`: at `x = ofRat 2 > 0`,
`atan (ofRat 2) ≠ pi * ofRat (1 / 4) - atan ((ofRat 2 - 1) * recip ...)`. -/
theorem atan_cayley_sub_eq_false_at_two (hx1 : apartType (0 : CReal AQ) (ofRat 2 + 1)) :
    (0 : CReal AQ) < ofRat 2 ∧
      atan (ofRat 2 : CReal AQ) ≠
        pi * ofRat (1 / 4) - atan ((ofRat 2 - 1) * recip (ofRat 2 + 1) hx1) := by
  refine ⟨?_, atan_cayley_sub_ne_at_two hx1⟩
  rw [lt_iff_toReal_lt, toReal_zero, toReal_ofRat]
  norm_num

/-- Sharp repair for Equation `(5.7)` using `+`: for `0 < x`,
`atan x = pi * ofRat (1 / 4) + atan ((x - 1) / (x + 1))`. -/
theorem atan_cayley_repaired {x : CReal AQ} (hxpos : 0 < x) (hx1 : apartType 0 (x + 1)) :
    atan x = pi * ofRat (1 / 4) + atan ((x - 1) * recip (x + 1) hx1) :=
  atan_cayley_of_pos hxpos hx1

/-- Equivalent subtraction repair for Equation `(5.7)` negating the numerator: for `0 < x`,
`atan x = pi * ofRat (1 / 4) - atan ((1 - x) / (x + 1))`. -/
theorem atan_cayley_sub_neg_repaired {x : CReal AQ} (hxpos : 0 < x) (hx1 : apartType 0 (x + 1)) :
    atan x = pi * ofRat (1 / 4) - atan ((1 - x) * recip (x + 1) hx1) := by
  have h1 : (1 - x) * recip (x + 1) hx1 = -((x - 1) * recip (x + 1) hx1) := by ring
  rw [atan_cayley_of_pos hxpos hx1, h1]
  have hneg : atan ((x - 1) * recip (x + 1) hx1) = -atan (-((x - 1) * recip (x + 1) hx1)) :=
    atan_neg ((x - 1) * recip (x + 1) hx1)
  rw [hneg, ← sub_eq_add_neg]

end ErrataProofs

end Papers.arxiv_1106_3448
