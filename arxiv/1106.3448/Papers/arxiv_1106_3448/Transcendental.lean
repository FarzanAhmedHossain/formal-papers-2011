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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1106_3448.CompletionReals
public import Papers.arxiv_1106_3448.PowerSeries

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Constructive Transcendental Functions and Functional Equations

Formalization of the transcendental functions and range reductions in Section 5.4 of Krebbers and
Spitters (*Type classes for efficient exact real arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS
9(1:1), 2013):

1. **Exponential (`exp`)**:
   constructs `expBounded` on `a ∈ [-1, 0]` using `infiniteAlternatingSum (powers (-a)) i!`,
   lifts the clamped restriction via `PaperLib.Metric.BallCompletion.bind` to `expNegUnit`, scales
   arbitrary non-positive inputs into `[-1, 0]` via repeated halving and squaring (`expNonpos`),
   and extends to all `x : CReal AQ` via Equation `(5.3)` (`exp x = recip (exp (-x))`) and
   `(x - 1) + 1`.
2. **Arctangent (`atan`) and Störmer's Machin-like `pi`**:
   constructs `atanBounded` on `a ∈ [-1, 1]` using `ofAQ a * infiniteAlternatingSum (powers (a * a))
   (2 * i + 1)`, lifts the clamped restriction via `BallCompletion.bind` to `atanUnitInterval`,
   defines `pi` via Störmer's 4-term Machin-like formula
   `176 * atan (1 / 57) + 28 * atan (1 / 239) - 48 * atan (1 / 682) + 96 * atan (1 / 12943)`,
   and extends `atan` to all `x : CReal AQ` via odd symmetry `(5.5)` and the repaired Cayley
   reduction `(5.7)`.
3. **Sine (`sin`) and Cosine (`cos`)**:
   constructs `sinBounded` on `a ∈ [-1, 1]` using `ofAQ a * infiniteAlternatingSum (powers (a * a))
   ((2 * i + 1)!)`, lifts the clamped restriction via `BallCompletion.bind` to `sinUnitInterval`,
   extends to all `x : CReal AQ` via iterated triple-angle reduction `(5.4)`, and defines
   `cos x := 1 - 2 * sin (x / 2) ^ 2`.

## Main declarations

- `Papers.«arxiv-1106.3448».expBounded`, `Papers.«arxiv-1106.3448».expNegUnit`,
  `Papers.«arxiv-1106.3448».expNonpos`, `Papers.«arxiv-1106.3448».exp`,
  `Papers.«arxiv-1106.3448».toReal_exp`.
- `Papers.«arxiv-1106.3448».atanBounded`, `Papers.«arxiv-1106.3448».atanUnitInterval`,
  `Papers.«arxiv-1106.3448».pi`, `Papers.«arxiv-1106.3448».pi_def`,
  `Papers.«arxiv-1106.3448».toReal_pi`, `Papers.«arxiv-1106.3448».atan`,
  `Papers.«arxiv-1106.3448».toReal_atan`.
- `Papers.«arxiv-1106.3448».sinBounded`, `Papers.«arxiv-1106.3448».sinUnitInterval`,
  `Papers.«arxiv-1106.3448».sin`, `Papers.«arxiv-1106.3448».toReal_sin`,
  `Papers.«arxiv-1106.3448».cos`, `Papers.«arxiv-1106.3448».toReal_cos`.
- `Papers.«arxiv-1106.3448».toReal_exp_eq_tsum`,
  `Papers.«arxiv-1106.3448».toReal_atan_eq_tsum`,
  `Papers.«arxiv-1106.3448».toReal_atan_eq_tendsto_sum`,
  `Papers.«arxiv-1106.3448».atan_series_antitone_tendsto_zero`,
  `Papers.«arxiv-1106.3448».toReal_sin_eq_tsum`,
  `Papers.«arxiv-1106.3448».sin_series_antitone_tendsto_zero`.
- Functional equations `(5.3)`–`(5.7)` and `cos`:
  `Papers.«arxiv-1106.3448».apart_zero_exp`, `Papers.«arxiv-1106.3448».exp_mul_exp_neg`,
  `Papers.«arxiv-1106.3448».exp_neg_inv`, `Papers.«arxiv-1106.3448».sin_triple_angle`,
  `Papers.«arxiv-1106.3448».atan_neg`, `Papers.«arxiv-1106.3448».atan_add_of_mul_eq_one`,
  `Papers.«arxiv-1106.3448».atan_inv_of_pos`, `Papers.«arxiv-1106.3448».atan_cayley_of_pos`,
  `Papers.«arxiv-1106.3448».atan_cayley_sub_ne_at_two`,
  `Papers.«arxiv-1106.3448».cos_double_angle`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`), Section 5.4
(lines 755–781):
- Series definitions for `exp`, `atan`, `sin`: `expBounded`, `atanBounded`, `sinBounded`.
- Range reductions and functional equations `(5.3)`–`(5.7)`, `pi`, and `cos`:
  `exp`, `atan`, `sin`, `cos`, `pi`, `toReal_pi`, `exp_neg_inv`, `sin_triple_angle`,
  `atan_neg`, `atan_inv_of_pos`, `atan_cayley_of_pos`, `cos_double_angle`.

## Formalization notes

- Compiled `lmcs.tex` lines 757–758 transpose the factorials between the `atan` and `sin` power
  series (`atan` is printed with `(2i + 1)!` and `sin` with `2i + 1`); disproved and repaired in
  `Papers/arxiv-1106.3448/Errata.lean` (`atan_series_swapped_false_at_one`,
  `sin_series_swapped_false_at_one`, `toReal_atan_eq_tendsto_sum`, `toReal_sin_eq_tsum`).
- Equation `(5.2)` writes `exp x = (exp (x ≪ 1))^2`, which is disproved and repaired in
  `Papers/arxiv-1106.3448/Errata.lean` (`exp x = (exp (x ≪ (-1)))^2`).
- Equation `(5.7)` writes `atan x = pi / 4 - atan ((x - 1) / (x + 1))` for `0 < x`. The `-` sign
  is false for every `x > 0`, `x ≠ 1` (e.g., at `x = 2`, `arctan 2 > pi / 4` while
  `pi / 4 - arctan (1 / 3) < pi / 4`; proved in `atan_cayley_sub_ne_at_two`). The true Cayley
  identity has a `+` sign and is proved in `atan_cayley_of_pos`.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder Filter Finset FloatingPoint Metric

open scoped Topology Nat

universe u

section ClampHelpers

private def clampAQ {AQ : Type u} [LinearOrder AQ] (lo hi a : AQ) : AQ :=
  max lo (min hi a)

private lemma clampAQ_mem {AQ : Type u} [LinearOrder AQ] {lo hi : AQ} (hle : lo ≤ hi) (a : AQ) :
    lo ≤ clampAQ lo hi a ∧ clampAQ lo hi a ≤ hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private abbrev clampReal (lo hi r : ℝ) : ℝ :=
  max lo (min hi r)

private lemma clampReal_mem {lo hi : ℝ} (hle : lo ≤ hi) (r : ℝ) :
    lo ≤ clampReal lo hi r ∧ clampReal lo hi r ≤ hi :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

private lemma clampReal_eq_self {lo hi r : ℝ} (hlo : lo ≤ r) (hhi : r ≤ hi) :
    max lo (min hi r) = r := by
  rw [min_eq_right hhi, max_eq_right hlo]

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private lemma toQ_min (x y : AQ) :
    AppRationals.toQ (min x y) = min (AppRationals.toQ x) (AppRationals.toQ y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left ((AppRationals.toQ_le_iff (AQ := AQ)).mpr h)]
  · rw [min_eq_right h, min_eq_right ((AppRationals.toQ_le_iff (AQ := AQ)).mpr h)]

private lemma toQ_max (x y : AQ) :
    AppRationals.toQ (max x y) = max (AppRationals.toQ x) (AppRationals.toQ y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right ((AppRationals.toQ_le_iff (AQ := AQ)).mpr h)]
  · rw [max_eq_left h, max_eq_left ((AppRationals.toQ_le_iff (AQ := AQ)).mpr h)]

private lemma toQ_clampAQ_real (lo hi a : AQ) :
    (AppRationals.toQ (clampAQ lo hi a) : ℝ) =
      clampReal (AppRationals.toQ lo) (AppRationals.toQ hi) (AppRationals.toQ a) := by
  dsimp [clampAQ, clampReal]
  rw [toQ_max, toQ_min]
  rcases le_total (AppRationals.toQ hi) (AppRationals.toQ a) with h1 | h1
  · have h1r : (AppRationals.toQ hi : ℝ) ≤ (AppRationals.toQ a : ℝ) := Rat.cast_le.mpr h1
    rw [min_eq_left h1, min_eq_left h1r]
    rcases le_total (AppRationals.toQ lo) (AppRationals.toQ hi) with h2 | h2
    · have h2r : (AppRationals.toQ lo : ℝ) ≤ (AppRationals.toQ hi : ℝ) := Rat.cast_le.mpr h2
      rw [max_eq_right h2, max_eq_right h2r]
    · have h2r : (AppRationals.toQ hi : ℝ) ≤ (AppRationals.toQ lo : ℝ) := Rat.cast_le.mpr h2
      rw [max_eq_left h2, max_eq_left h2r]
  · have h1r : (AppRationals.toQ a : ℝ) ≤ (AppRationals.toQ hi : ℝ) := Rat.cast_le.mpr h1
    rw [min_eq_right h1, min_eq_right h1r]
    rcases le_total (AppRationals.toQ lo) (AppRationals.toQ a) with h2 | h2
    · have h2r : (AppRationals.toQ lo : ℝ) ≤ (AppRationals.toQ a : ℝ) := Rat.cast_le.mpr h2
      rw [max_eq_right h2, max_eq_right h2r]
    · have h2r : (AppRationals.toQ a : ℝ) ≤ (AppRationals.toQ lo : ℝ) := Rat.cast_le.mpr h2
      rw [max_eq_left h2, max_eq_left h2r]

private lemma abs_min_sub_min_le (c u v : ℝ) :
    |min c u - min c v| ≤ |u - v| := by
  rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right h2, abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [min_eq_right h1, min_eq_left h2, abs_le, abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · simp [min_eq_right h1, min_eq_right h2]

private lemma abs_max_sub_max_le (c u v : ℝ) :
    |max c u - max c v| ≤ |u - v| := by
  rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2, abs_le, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h1, max_eq_right h2, abs_le, abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · simp [max_eq_left h1, max_eq_left h2]

private lemma abs_clampReal_sub_le (lo hi u v : ℝ) :
    |clampReal lo hi u - clampReal lo hi v| ≤ |u - v| :=
  le_trans (abs_max_sub_max_le lo (min hi u) (min hi v)) (abs_min_sub_min_le hi u v)

private lemma continuous_clampReal (lo hi : ℝ) : Continuous (clampReal lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma neg_one_le_toQ_real {a : AQ} (ha₁ : (-1 : AQ) ≤ a) :
    (-1 : ℝ) ≤ (AppRationals.toQ a : ℝ) := by
  have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha₁
  rw [map_neg, map_one] at h
  have hr : ((-1 : ℚ) : ℝ) ≤ (AppRationals.toQ a : ℝ) := Rat.cast_le.mpr h
  simpa using hr

private lemma toQ_real_le_one {a : AQ} (ha₂ : a ≤ 1) :
    (AppRationals.toQ a : ℝ) ≤ 1 := by
  have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha₂
  rw [map_one] at h
  have hr : (AppRationals.toQ a : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa using hr

private lemma toQ_real_sq_le_one {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    (AppRationals.toQ a : ℝ) ^ 2 ≤ 1 := by
  have ha₁r : (-1 : ℝ) ≤ (AppRationals.toQ a : ℝ) := neg_one_le_toQ_real ha₁
  have ha₂r : (AppRationals.toQ a : ℝ) ≤ 1 := toQ_real_le_one ha₂
  nlinarith [abs_le.mpr ⟨ha₁r, ha₂r⟩, abs_nonneg (AppRationals.toQ a : ℝ),
    sq_abs (AppRationals.toQ a : ℝ)]

end ClampHelpers

/-! ### Constructive Exponential Function `exp` -/

section ConstructiveExp

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private lemma expBounded_term_eq (a : AQ) (i : ℕ) :
    (AppRationals.toQ (powers (-a) i) / AppRationals.toQ (((i ! : ℕ) : AQ)) : ℝ) =
      (-AppRationals.toQ a : ℝ) ^ i / (i ! : ℝ) := by
  rw [powers_def, map_pow, map_neg, map_natCast]
  push_cast
  rfl

private lemma expBounded_antitone {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₀ : a ≤ 0) :
    Antitone (fun i : ℕ ↦
      (AppRationals.toQ (powers (-a) i) / AppRationals.toQ (((i ! : ℕ) : AQ)) : ℝ)) := by
  have ha₁r : (-1 : ℝ) ≤ (AppRationals.toQ a : ℝ) := neg_one_le_toQ_real ha₁
  have ha₀r : (AppRationals.toQ a : ℝ) ≤ 0 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha₀
    rw [map_zero] at h
    exact_mod_cast h
  have hy₀ : 0 ≤ -(AppRationals.toQ a : ℝ) := by linarith
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [expBounded_term_eq, expBounded_term_eq, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hfac_pos : (0 : ℝ) < (i ! : ℝ) := by positivity
  have hnum : (-(AppRationals.toQ a : ℝ)) ^ i * -(AppRationals.toQ a : ℝ) ≤
      (-(AppRationals.toQ a : ℝ)) ^ i * (((i + 1 : ℕ) : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy₀ i)
    push_cast
    linarith
  rw [div_le_div_iff₀ (by positivity) hfac_pos]
  calc (-(AppRationals.toQ a : ℝ)) ^ i * -(AppRationals.toQ a : ℝ) * (i ! : ℝ)
      ≤ (-(AppRationals.toQ a : ℝ)) ^ i * (((i + 1 : ℕ) : ℝ)) * (i ! : ℝ) := by gcongr
    _ = (-(AppRationals.toQ a : ℝ)) ^ i * ((((i + 1 : ℕ) : ℝ)) * (i ! : ℝ)) := by ring

private lemma expBounded_nonneg (a : AQ) (ha₀ : a ≤ 0) (i : ℕ) :
    0 ≤ (AppRationals.toQ (powers (-a) i) / AppRationals.toQ (((i ! : ℕ) : AQ)) : ℝ) := by
  have ha₀r : (AppRationals.toQ a : ℝ) ≤ 0 := by
    have h := (AppRationals.toQ_le_iff (AQ := AQ)).mpr ha₀
    rw [map_zero] at h
    exact_mod_cast h
  rw [expBounded_term_eq]
  have hy₀ : 0 ≤ -(AppRationals.toQ a : ℝ) := by linarith
  positivity

private lemma expBounded_tendsto_sum (a : AQ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i *
        (AppRationals.toQ (powers (-a) i) / AppRationals.toQ (((i ! : ℕ) : AQ)) : ℝ))
      atTop (𝓝 (Real.exp (AppRationals.toQ a))) := by
  have hs : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (AppRationals.toQ a : ℝ) ^ i / (i ! : ℝ))
      atTop (𝓝 (Real.exp (AppRationals.toQ a))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (AppRationals.toQ a : ℝ)).tendsto_sum_tsum_nat
  refine hs.congr fun n ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expBounded_term_eq]
  calc (AppRationals.toQ a : ℝ) ^ i / (i ! : ℝ)
      = ((-1 : ℝ) * -(AppRationals.toQ a : ℝ)) ^ i / (i ! : ℝ) := by ring_nf
    _ = (-1 : ℝ) ^ i * ((-(AppRationals.toQ a : ℝ)) ^ i / (i ! : ℝ)) := by rw [mul_pow]; ring

private lemma expBounded_tendsto_zero (a : AQ) :
    Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (powers (-a) i) / AppRationals.toQ (((i ! : ℕ) : AQ)) : ℚ) : ℝ))
      atTop (𝓝 0) := by
  have ht := (Real.summable_pow_div_factorial (-(AppRationals.toQ a : ℝ))).tendsto_atTop_zero
  refine ht.congr fun i ↦ ?_
  simpa using (expBounded_term_eq a i).symm

/-- Constructive exponential on embedded approximate rationals `a ∈ [-1, 0]` via
`infiniteAlternatingSum (powers (-a)) i!`. -/
noncomputable def expBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₀ : a ≤ 0) : CReal AQ :=
  infiniteAlternatingSum (powers (-a)) (fun i : ℕ ↦ ((i ! : ℕ) : AQ))
    (expBounded_antitone ha₁ ha₀) (expBounded_nonneg a ha₀) (expBounded_tendsto_zero a)

/-- Real value of `expBounded a ha₁ ha₀` equals `Real.exp (toQ a)`. -/
theorem toReal_expBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₀ : a ≤ 0) :
    toReal (expBounded a ha₁ ha₀) = Real.exp (AppRationals.toQ a) :=
  toReal_infiniteAlternatingSum_eq _ _ _ _ _ (expBounded_tendsto_sum a)

private lemma abs_exp_sub_exp_le_of_nonpos {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) :
    |Real.exp u - Real.exp v| ≤ |u - v| := by
  have aux {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) : Real.exp b - Real.exp a ≤ b - a := by
    have hdiff : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      have ha : Real.exp a = Real.exp b * Real.exp (a - b) := by
        rw [← Real.exp_add, add_sub_cancel]
      rw [ha]
      ring
    have hab0 : a - b ≤ 0 := sub_nonpos.mpr hab
    have hexp_le1 : Real.exp (a - b) ≤ 1 := Real.exp_le_one_iff.mpr hab0
    have hexpb_le1 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
    have hadd : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
    rw [hdiff]
    nlinarith [Real.exp_pos b]
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
    exact aux huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact aux hvu hu

private noncomputable def expNegUnitPoint (a : AQ) : CReal AQ :=
  let hmem := clampAQ_mem (show (-1 : AQ) ≤ 0 by norm_num) a
  expBounded (clampAQ (-1) 0 a) hmem.1 hmem.2

private theorem toReal_expNegUnitPoint (a : AQ) :
    toReal (expNegUnitPoint a) = Real.exp (clampReal (-1) 0 (AppRationals.toQ a)) := by
  dsimp [expNegUnitPoint]
  rw [toReal_expBounded, toQ_clampAQ_real, map_neg, map_one, map_zero]
  push_cast
  rfl

private theorem uniformContinuousWith_expNegUnitPoint :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (expNegUnitPoint (AQ := AQ)) where
  μ_pos _ hε := hε
  modulus {ε a₁ a₂} hε ha := by
    rw [ball_appRationals_iff] at ha
    refine ball_of_abs_toReal_sub_le hε ?_
    rw [toReal_expNegUnitPoint, toReal_expNegUnitPoint]
    have hm1 : clampReal (-1) 0 (AppRationals.toQ a₁) ≤ 0 :=
      (clampReal_mem (by norm_num : (-1 : ℝ) ≤ 0) _).2
    have hm2 : clampReal (-1) 0 (AppRationals.toQ a₂) ≤ 0 :=
      (clampReal_mem (by norm_num : (-1 : ℝ) ≤ 0) _).2
    have har : |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| ≤ (ε : ℝ) := by
      exact_mod_cast ha
    calc |Real.exp (clampReal (-1) 0 (AppRationals.toQ a₁)) -
            Real.exp (clampReal (-1) 0 (AppRationals.toQ a₂))|
        ≤ |clampReal (-1) 0 (AppRationals.toQ a₁) -
            clampReal (-1) 0 (AppRationals.toQ a₂)| := abs_exp_sub_exp_le_of_nonpos hm1 hm2
      _ ≤ |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| := abs_clampReal_sub_le _ _ _ _
      _ ≤ (ε : ℝ) := har

/-- Constructive exponential on `[-1, 0]` lifted to `CReal AQ` via `BallCompletion.bind`
(clamped outside `[-1, 0]`). -/
noncomputable def expNegUnit (x : CReal AQ) : CReal AQ :=
  BallCompletion.bind expNegUnitPoint uniformContinuousWith_expNegUnitPoint x

/-- Real realization of `expNegUnit x` equals `Real.exp (max (-1) (min 0 (toReal x)))`. -/
theorem toReal_expNegUnit (x : CReal AQ) :
    toReal (expNegUnit x) = Real.exp (max (-1) (min 0 (toReal x))) :=
  toReal_bind_of_continuousAt uniformContinuousWith_expNegUnitPoint
    (fun r ↦ Real.exp (clampReal (-1) 0 r)) x
    (Real.continuous_exp.comp (continuous_clampReal (-1) 0)).continuousAt
    toReal_expNegUnitPoint

/-- Constructive exponential on non-positive reals `x ≤ 0` via repeated halving `(x * 2 ^ (-k))`
into `[-1, 0]` and repeated squaring `((·) ^ (2 ^ k))` (repaired Equation `(5.2)`). -/
noncomputable def expNonpos (x : CReal AQ) : CReal AQ :=
  let a₀ := (BallCompletion.out x).approx (1 / 2)
  let k : ℕ := (Int.log 2 (|AppRationals.toQ a₀| + 1) + 1).toNat
  (expNegUnit (x * ofRat ((2 : ℚ) ^ (-(k : ℤ))))) ^ (2 ^ k)

/-- For `x ≤ 0`, `toReal (expNonpos x) = Real.exp (toReal x)`. -/
theorem toReal_expNonpos {x : CReal AQ} (hx : x ≤ 0) :
    toReal (expNonpos x) = Real.exp (toReal x) := by
  have hxr : toReal x ≤ 0 := by simpa [le_iff_toReal_le, toReal_zero] using hx
  dsimp [expNonpos]
  set a₀ := (BallCompletion.out x).approx (1 / 2)
  set B : ℚ := |AppRationals.toQ a₀| + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (AppRationals.toQ a₀)]
  have hlog_eq : Int.log 2 B = (Nat.log 2 ⌊B⌋₊ : ℤ) := Int.log_of_one_le_right 2 hB1
  set k : ℕ := (Int.log 2 B + 1).toNat
  have hk_eq : (k : ℤ) = Int.log 2 B + 1 := by
    rw [show k = (Int.log 2 B + 1).toNat from rfl]
    exact Int.toNat_of_nonneg (by rw [hlog_eq]; omega)
  have hBlt : B < (2 : ℚ) ^ (k : ℤ) := by
    rw [hk_eq]
    exact Int.lt_zpow_succ_log_self (by norm_num : 1 < (2 : ℕ)) B
  have ha₀ : |toReal x - (AppRationals.toQ a₀ : ℝ)| ≤ ((1 / 2 : ℚ) : ℝ) :=
    abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num)
  have hBr : (B : ℝ) = |(AppRationals.toQ a₀ : ℝ)| + 1 := by
    dsimp [B]; push_cast; rfl
  have hBltr : (B : ℝ) < (2 : ℝ) ^ (k : ℤ) := by exact_mod_cast hBlt
  have hxr_abs : |toReal x| < (2 : ℝ) ^ (k : ℤ) := by
    have h1 : |toReal x| ≤ |toReal x - (AppRationals.toQ a₀ : ℝ)| +
        |(AppRationals.toQ a₀ : ℝ)| := by
      calc |toReal x|
          = |(toReal x - (AppRationals.toQ a₀ : ℝ)) + (AppRationals.toQ a₀ : ℝ)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℤ) := zpow_pos (by norm_num) _
  have hscaled_lo : -1 ≤ toReal x * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
    linarith [(abs_lt.mp hxr_abs).1]
  have hscaled_hi : toReal x * (2 : ℝ) ^ (-(k : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hxr (zpow_nonneg (by norm_num) _)
  rw [toReal_npow_rec, toReal_expNegUnit, toReal_mul, toReal_ofRat]
  push_cast
  rw [clampReal_eq_self hscaled_lo hscaled_hi, ← Real.exp_nat_mul]
  congr 1
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  calc ((2 ^ k : ℕ) : ℝ) * (toReal x * (2 : ℝ) ^ (-(k : ℤ)))
      = toReal x * ((2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-(k : ℤ))) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast]
        ring
    _ = toReal x := by rw [← zpow_add₀ h2ne, add_neg_cancel, zpow_zero, mul_one]

/-- Constructive exponential function `exp : CReal AQ → CReal AQ` built from `expNonpos`
and Equation `(5.3)` (`exp x = recip (exp (-x))` for positive inputs and `(x - 1) + 1` around
`0`). -/
noncomputable def exp (x : CReal AQ) : CReal AQ :=
  let a₀ := (BallCompletion.out x).approx (1 / 2)
  if h1 : AppRationals.toQ a₀ ≤ -1 / 2 then
    expNonpos x
  else if h2 : 1 / 2 ≤ AppRationals.toQ a₀ then
    let y := expNonpos (-x)
    have hxa : (-x) ≤ 0 := by
      have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 2)
      rw [abs_le] at ha
      have ha₀_r : ((1 / 2 : ℚ) : ℝ) ≤ (AppRationals.toQ a₀ : ℝ) := Rat.cast_le.mpr h2
      push_cast at ha₀_r
      rw [le_iff_toReal_le, toReal_neg, toReal_zero]
      linarith [ha.1]
    have hy_apart : Apartness.apart 0 y := by
      rw [PseudoOrder.apart_iff_lt_or_gt]
      left
      rw [lt_iff_toReal_lt, toReal_zero]
      change 0 < toReal (expNonpos (-x))
      rw [toReal_expNonpos hxa]
      exact Real.exp_pos _
    recip y (apartTypeOfApart hy_apart)
  else
    let e₁ := expNonpos (-1)
    have he₁_apart : Apartness.apart 0 e₁ := by
      rw [PseudoOrder.apart_iff_lt_or_gt]
      left
      rw [lt_iff_toReal_lt, toReal_zero]
      change 0 < toReal (expNonpos (-1))
      rw [toReal_expNonpos
        (by rw [le_iff_toReal_le, toReal_neg, toReal_one, toReal_zero]; norm_num)]
      exact Real.exp_pos _
    expNonpos (x - 1) * recip e₁ (apartTypeOfApart he₁_apart)

/-- `toReal` commutes with `exp`. -/
@[simp]
theorem toReal_exp (x : CReal AQ) : toReal (exp x) = Real.exp (toReal x) := by
  dsimp [exp]
  set a₀ := (BallCompletion.out x).approx (1 / 2)
  have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 2)
  rw [abs_le] at ha
  split_ifs with h1 h2
  · have hxr : toReal x ≤ 0 := by
      have h1r : (AppRationals.toQ a₀ : ℝ) ≤ ((-1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr h1
      push_cast at h1r
      linarith [ha.2]
    exact toReal_expNonpos (by simpa [le_iff_toReal_le, toReal_zero] using hxr)
  · have hnx : (-x) ≤ 0 := by
      have h2r : ((1 / 2 : ℚ) : ℝ) ≤ (AppRationals.toQ a₀ : ℝ) := Rat.cast_le.mpr h2
      push_cast at h2r
      rw [le_iff_toReal_le, toReal_neg, toReal_zero]
      linarith [ha.1]
    rw [toReal_recip, toReal_expNonpos hnx, toReal_neg, Real.exp_neg, inv_inv]
  · have h2' : AppRationals.toQ a₀ < 1 / 2 := lt_of_not_ge h2
    have hxm1 : x - 1 ≤ 0 := by
      have h2r : (AppRationals.toQ a₀ : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr h2'
      push_cast at h2r
      rw [le_iff_toReal_le, toReal_sub, toReal_one, toReal_zero]
      linarith [ha.2]
    have hm1 : (-1 : CReal AQ) ≤ 0 := by
      rw [le_iff_toReal_le, toReal_neg, toReal_one, toReal_zero]
      norm_num
    rw [toReal_mul, toReal_expNonpos hxm1, toReal_recip, toReal_expNonpos hm1,
      toReal_sub, toReal_one, toReal_neg, toReal_one, Real.exp_neg, inv_inv, ← Real.exp_add]
    congr 1
    ring

end ConstructiveExp

/-! ### Constructive Arctangent `atan` and Störmer's Machin-Like `pi` -/

private def atanDen (AQ : Type u) [CommRing AQ] : Stream AQ :=
  fun i ↦ ((2 * i + 1 : ℕ) : AQ)

section ConstructiveAtanAndPi

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private lemma neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, pow_mul]
  norm_num

private lemma atanBounded_term_eq (a : AQ) (i : ℕ) :
    (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (atanDen AQ i) : ℝ) =
      ((AppRationals.toQ a : ℝ) ^ 2) ^ i / ((2 * i + 1 : ℕ) : ℝ) := by
  rw [powers_def, show atanDen AQ i = ((2 * i + 1 : ℕ) : AQ) from rfl,
    map_pow, map_mul, map_natCast, ← sq]
  push_cast
  rfl

private lemma atanBounded_antitone {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    Antitone (fun i : ℕ ↦
      (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (atanDen AQ i) : ℝ)) := by
  have hsq_le : (AppRationals.toQ a : ℝ) ^ 2 ≤ 1 := toQ_real_sq_le_one ha₁ ha₂
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [atanBounded_term_eq, atanBounded_term_eq]
  have hpow_le : ((AppRationals.toQ a : ℝ) ^ 2) ^ (i + 1) ≤ ((AppRationals.toQ a : ℝ) ^ 2) ^ i := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) i) hsq_le
  have hden_le : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * (i + 1) + 1)
  have hden_pos : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by positivity
  exact div_le_div₀ (pow_nonneg (sq_nonneg _) _) hpow_le hden_pos hden_le

private lemma atanBounded_nonneg (a : AQ) (i : ℕ) :
    0 ≤ (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (atanDen AQ i) : ℝ) := by
  rw [atanBounded_term_eq]
  positivity

private lemma tendsto_atan_sum_real {r : ℝ} (hr₁ : -1 ≤ r) (hr₂ : r ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * r ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.arctan r)) := by
  rcases eq_or_lt_of_le hr₁ with hneg1 | hgt
  · rw [← hneg1, Real.arctan_neg, Real.arctan_one]
    have hlim : Tendsto (fun k : ℕ ↦ -(∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)))
        atTop (𝓝 (-(Real.pi / 4))) :=
      Real.tendsto_sum_pi_div_four.neg
    refine hlim.congr fun k ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_one_pow_two_mul_add_one i]
    push_cast
    ring
  · rcases eq_or_lt_of_le hr₂ with hpos1 | hlt
    · rw [hpos1, Real.arctan_one]
      refine Real.tendsto_sum_pi_div_four.congr fun k ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [one_pow, mul_one]
      push_cast
      ring
    · have hnorm : ‖r‖ < 1 := by
        rw [Real.norm_eq_abs, abs_lt]
        exact ⟨hgt, hlt⟩
      exact (Real.hasSum_arctan hnorm).tendsto_sum_nat

private lemma atanBounded_tendsto_sum {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i *
        (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (atanDen AQ i) : ℝ))
      atTop (𝓝 (if (AppRationals.toQ a : ℝ) = 0 then 1
        else Real.arctan (AppRationals.toQ a) / (AppRationals.toQ a : ℝ))) := by
  split_ifs with hr0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ', atanBounded_term_eq, hr0]
    have hrest : ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (((0 : ℝ) ^ 2) ^ (x + 1) / ((2 * (x + 1) + 1 : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [zero_pow (by norm_num), zero_pow (Nat.succ_ne_zero x), zero_div, mul_zero]
    have hcongr : ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (AppRationals.toQ (powers (a * a) (x + 1)) /
          AppRationals.toQ (atanDen AQ (x + 1)) : ℝ) =
        ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (((0 : ℝ) ^ 2) ^ (x + 1) / ((2 * (x + 1) + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [atanBounded_term_eq, hr0]
    rw [hcongr, hrest]
    simp
  · have ha₁r : (-1 : ℝ) ≤ (AppRationals.toQ a : ℝ) := neg_one_le_toQ_real ha₁
    have ha₂r : (AppRationals.toQ a : ℝ) ≤ 1 := toQ_real_le_one ha₂
    have ht := (tendsto_atan_sum_real ha₁r ha₂r).div_const (AppRationals.toQ a : ℝ)
    refine ht.congr fun n ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [atanBounded_term_eq]
    have hpow : (AppRationals.toQ a : ℝ) ^ (2 * i + 1) =
        ((AppRationals.toQ a : ℝ) ^ 2) ^ i * (AppRationals.toQ a : ℝ) := by
      rw [pow_add, pow_one, pow_mul]
    rw [hpow]
    field_simp [hr0]

private lemma atanBounded_tendsto_zero {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (atanDen AQ i) : ℚ) : ℝ))
      atTop (𝓝 0) := by
  have hsq_le : (AppRationals.toQ a : ℝ) ^ 2 ≤ 1 := toQ_real_sq_le_one ha₁ ha₂
  have hbound : ∀ i : ℕ, ((AppRationals.toQ a : ℝ) ^ 2) ^ i / ((2 * i + 1 : ℕ) : ℝ) ≤
      1 / ((2 * i + 1 : ℕ) : ℝ) := fun i ↦
    div_le_div_of_nonneg_right (pow_le_one₀ (sq_nonneg _) hsq_le) (by positivity)
  have hzero : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := hdiv.comp (tendsto_id.nsmul_atTop (by decide : 0 < (2 : ℕ)))
    refine hcomp.congr fun i ↦ ?_
    simp [Nat.cast_add, Nat.cast_mul]
  have hnonneg : ∀ i : ℕ,
      0 ≤ ((AppRationals.toQ a : ℝ) ^ 2) ^ i / ((2 * i + 1 : ℕ) : ℝ) := fun _ ↦ by positivity
  have ht := squeeze_zero hnonneg hbound hzero
  refine ht.congr fun i ↦ ?_
  simpa using (atanBounded_term_eq a i).symm

/-- Constructive arctangent on embedded approximate rationals `a ∈ [-1, 1]` via
`ofAQ a * infiniteAlternatingSum (powers (a * a)) (2 * i + 1)`. -/
noncomputable def atanBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) : CReal AQ :=
  ofAQ a * infiniteAlternatingSum (powers (a * a)) (atanDen AQ)
    (atanBounded_antitone ha₁ ha₂) (atanBounded_nonneg a) (atanBounded_tendsto_zero ha₁ ha₂)

/-- Real value of `atanBounded a ha₁ ha₂` equals `Real.arctan (toQ a)`. -/
theorem toReal_atanBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    toReal (atanBounded a ha₁ ha₂) = Real.arctan (AppRationals.toQ a) := by
  dsimp [atanBounded]
  rw [toReal_mul, toReal_ofAQ,
    toReal_infiniteAlternatingSum_eq _ _ _ _ _ (atanBounded_tendsto_sum ha₁ ha₂)]
  split_ifs with hr0
  · rw [hr0, zero_mul, Real.arctan_zero]
  · rw [mul_div_cancel₀ _ hr0]

private lemma abs_arctan_sub_arctan_le (u v : ℝ) :
    |Real.arctan u - Real.arctan v| ≤ |u - v| := by
  have hlip : LipschitzWith 1 Real.arctan :=
    lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ by
      rw [Real.deriv_arctan, Real.nnNorm_of_nonneg (by positivity)]
      exact_mod_cast div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  simpa [Real.dist_eq, edist_dist] using hlip u v

private noncomputable def atanUnitPoint (a : AQ) : CReal AQ :=
  let hmem := clampAQ_mem (show (-1 : AQ) ≤ 1 by norm_num) a
  atanBounded (clampAQ (-1) 1 a) hmem.1 hmem.2

private theorem toReal_atanUnitPoint (a : AQ) :
    toReal (atanUnitPoint a) = Real.arctan (clampReal (-1) 1 (AppRationals.toQ a)) := by
  dsimp [atanUnitPoint]
  rw [toReal_atanBounded, toQ_clampAQ_real, map_neg, map_one]
  push_cast
  rfl

private theorem uniformContinuousWith_atanUnitPoint :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (atanUnitPoint (AQ := AQ)) where
  μ_pos _ hε := hε
  modulus {ε a₁ a₂} hε ha := by
    rw [ball_appRationals_iff] at ha
    refine ball_of_abs_toReal_sub_le hε ?_
    rw [toReal_atanUnitPoint, toReal_atanUnitPoint]
    have har : |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| ≤ (ε : ℝ) := by
      exact_mod_cast ha
    calc |Real.arctan (clampReal (-1) 1 (AppRationals.toQ a₁)) -
            Real.arctan (clampReal (-1) 1 (AppRationals.toQ a₂))|
        ≤ |clampReal (-1) 1 (AppRationals.toQ a₁) -
            clampReal (-1) 1 (AppRationals.toQ a₂)| := abs_arctan_sub_arctan_le _ _
      _ ≤ |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| := abs_clampReal_sub_le _ _ _ _
      _ ≤ (ε : ℝ) := har

/-- Constructive arctangent on `[-1, 1]` lifted to `CReal AQ` via `BallCompletion.bind`
(clamped outside `[-1, 1]`). -/
noncomputable def atanUnitInterval (x : CReal AQ) : CReal AQ :=
  BallCompletion.bind atanUnitPoint uniformContinuousWith_atanUnitPoint x

/-- Real realization of `atanUnitInterval x` equals `Real.arctan (max (-1) (min 1 (toReal x)))`. -/
theorem toReal_atanUnitInterval (x : CReal AQ) :
    toReal (atanUnitInterval x) = Real.arctan (max (-1) (min 1 (toReal x))) :=
  toReal_bind_of_continuousAt uniformContinuousWith_atanUnitPoint
    (fun r ↦ Real.arctan (clampReal (-1) 1 r)) x
    (Real.continuous_arctan.comp (continuous_clampReal (-1) 1)).continuousAt
    toReal_atanUnitPoint

/-- Definition of `π` on `CReal AQ` via Störmer's 4-term Machin-like formula:
`π := 176 * atan (1 / 57) + 28 * atan (1 / 239) - 48 * atan (1 / 682) + 96 * atan (1 / 12943)`. -/
noncomputable def pi : CReal AQ :=
  176 * atanUnitInterval (ofRat (1 / 57)) + 28 * atanUnitInterval (ofRat (1 / 239)) -
    48 * atanUnitInterval (ofRat (1 / 682)) + 96 * atanUnitInterval (ofRat (1 / 12943))

private theorem stormer_machin_identity :
    176 * Real.arctan (1 / 57) + 28 * Real.arctan (1 / 239) -
      48 * Real.arctan (1 / 682) + 96 * Real.arctan (1 / 12943) = Real.pi := by
  have h1 : 2 * Real.arctan (1 / 57) = Real.arctan (57 / 1624) := by
    rw [two_mul, Real.arctan_add (by norm_num)]
    norm_num
  have h2 : 2 * Real.arctan (1 / 12943) = Real.arctan (12943 / 83760624) := by
    rw [two_mul, Real.arctan_add (by norm_num)]
    norm_num
  have h3 : Real.arctan (57 / 1624) - Real.arctan (1 / 682) = Real.arctan (298 / 8861) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by norm_num)]
    norm_num
  have h4 : Real.arctan (298 / 8861) + Real.arctan (12943 / 83760624) =
      Real.arctan (319 / 9442) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h5 : Real.arctan (319 / 9442) + Real.arctan (57 / 1624) = Real.arctan (2 / 29) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h6 : 2 * Real.arctan (2 / 29) = Real.arctan (116 / 837) := by
    rw [two_mul, Real.arctan_add (by norm_num)]
    norm_num
  have h7 : 3 * Real.arctan (2 / 29) = Real.arctan (5038 / 24041) := by
    rw [show (3 : ℝ) * Real.arctan (2 / 29) = 2 * Real.arctan (2 / 29) + Real.arctan (2 / 29) by
      ring, h6, Real.arctan_add (by norm_num)]
    norm_num
  have h8 : Real.arctan (5038 / 24041) - Real.arctan (1 / 57) = Real.arctan (2105 / 11003) := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by norm_num)]
    norm_num
  have h9 : 2 * Real.arctan (1 / 239) = Real.arctan (239 / 28560) := by
    rw [two_mul, Real.arctan_add (by norm_num)]
    norm_num
  have h10 : Real.arctan (2105 / 11003) + Real.arctan (239 / 28560) = Real.arctan (1 / 5) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have hmachin : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  linarith

/-- `toReal` maps Störmer's Machin-like formula `pi : CReal AQ` to `Real.pi`. -/
@[simp]
theorem toReal_pi : toReal (pi (AQ := AQ)) = Real.pi := by
  have hcast : ∀ n : ℕ, toReal (n : CReal AQ) = (n : ℝ) := toReal_natCast
  unfold pi
  simp only [toReal_add, toReal_sub, toReal_mul, toReal_atanUnitInterval, toReal_ofRat]
  rw [show (176 : CReal AQ) = ((176 : ℕ) : CReal AQ) by norm_num,
    show (28 : CReal AQ) = ((28 : ℕ) : CReal AQ) by norm_num,
    show (48 : CReal AQ) = ((48 : ℕ) : CReal AQ) by norm_num,
    show (96 : CReal AQ) = ((96 : ℕ) : CReal AQ) by norm_num]
  simp only [hcast]
  push_cast
  rw [clampReal_eq_self (by norm_num) (by norm_num),
    clampReal_eq_self (by norm_num) (by norm_num),
    clampReal_eq_self (by norm_num) (by norm_num),
    clampReal_eq_self (by norm_num) (by norm_num)]
  exact stormer_machin_identity

/-- Constructive inverse tangent `atan : CReal AQ → CReal AQ` defined from `atanUnitInterval` on
`[-1, 1]` and extended via odd symmetry `(5.5)` and repaired Cayley reduction `(5.7)`. -/
noncomputable def atan (x : CReal AQ) : CReal AQ :=
  let a₀ := (BallCompletion.out x).approx (1 / 4)
  if h1 : |AppRationals.toQ a₀| ≤ 3 / 4 then
    atanUnitInterval x
  else if h2 : 3 / 4 < AppRationals.toQ a₀ then
    have hx1_apart : Apartness.apart 0 (x + 1) := by
      rw [PseudoOrder.apart_iff_lt_or_gt]
      left
      have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 4)
      rw [abs_le] at ha
      have h34 : ((3 / 4 : ℚ) : ℝ) < (AppRationals.toQ a₀ : ℝ) := Rat.cast_lt.mpr h2
      push_cast at h34
      rw [lt_iff_toReal_lt, toReal_zero, toReal_add, toReal_one]
      linarith [ha.1]
    pi * ofRat (1 / 4) + atanUnitInterval ((x - 1) * recip (x + 1) (apartTypeOfApart hx1_apart))
  else
    have hnx1_apart : Apartness.apart 0 (-x + 1) := by
      rw [PseudoOrder.apart_iff_lt_or_gt]
      left
      have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 4)
      rw [abs_le] at ha
      have ha₀_lt : AppRationals.toQ a₀ < -3 / 4 := by
        rcases le_total 0 (AppRationals.toQ a₀) with h0 | h0
        · rw [abs_of_nonneg h0] at h1
          exact False.elim (h2 (lt_of_not_ge h1))
        · rw [abs_of_nonpos h0] at h1
          linarith [lt_of_not_ge h1]
      have ha₀r : (AppRationals.toQ a₀ : ℝ) < ((-3 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr ha₀_lt
      push_cast at ha₀r
      rw [lt_iff_toReal_lt, toReal_zero, toReal_add, toReal_neg, toReal_one]
      linarith [ha.2]
    Neg.neg (pi * ofRat (1 / 4) +
      atanUnitInterval ((-x - 1) * recip (-x + 1) (apartTypeOfApart hnx1_apart)))

private lemma cayley_arctan_real {u : ℝ} (hu : 0 < u) :
    Real.pi / 4 + Real.arctan ((u - 1) / (u + 1)) = Real.arctan u := by
  have hu1 : u + 1 ≠ 0 := by linarith
  have hprod : (1 : ℝ) * ((u - 1) / (u + 1)) < 1 := by
    rw [one_mul, div_lt_one (by linarith)]
    linarith
  have hadd := Real.arctan_add hprod
  have harg : (1 + (u - 1) / (u + 1)) / (1 - 1 * ((u - 1) / (u + 1))) = u := by
    field_simp [hu1]
    ring
  rw [Real.arctan_one, harg] at hadd
  exact hadd

/-- `toReal` commutes with `atan`. -/
@[simp]
theorem toReal_atan (x : CReal AQ) : toReal (atan x) = Real.arctan (toReal x) := by
  dsimp [atan]
  set a₀ := (BallCompletion.out x).approx (1 / 4)
  have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 4)
  rw [abs_le] at ha
  split_ifs with h1 h2
  · have h1r : ((|AppRationals.toQ a₀| : ℚ) : ℝ) ≤ ((3 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr h1
    push_cast at h1r
    rw [abs_le] at h1r
    rw [toReal_atanUnitInterval, clampReal_eq_self (by linarith [ha.1, h1r.1])
      (by linarith [ha.2, h1r.2])]
  · have h2r : ((3 / 4 : ℚ) : ℝ) < (AppRationals.toQ a₀ : ℝ) := Rat.cast_lt.mpr h2
    push_cast at h2r
    have hxpos : 1 / 2 < toReal x := by linarith [ha.1]
    have hx1pos : 0 < toReal x + 1 := by linarith
    have hmem_lo : -1 ≤ (toReal x - 1) / (toReal x + 1) := by
      rw [le_div_iff₀ hx1pos]
      linarith
    have hmem_hi : (toReal x - 1) / (toReal x + 1) ≤ 1 := by
      rw [div_le_iff₀ hx1pos]
      linarith
    rw [toReal_add, toReal_mul, toReal_pi, toReal_ofRat, toReal_atanUnitInterval,
      toReal_mul, toReal_sub, toReal_one, toReal_recip, toReal_add, toReal_one,
      ← div_eq_mul_inv, clampReal_eq_self hmem_lo hmem_hi]
    push_cast
    rw [mul_one_div]
    exact cayley_arctan_real (by linarith)
  · have ha₀_lt : AppRationals.toQ a₀ < -3 / 4 := by
      rcases le_total 0 (AppRationals.toQ a₀) with h0 | h0
      · rw [abs_of_nonneg h0] at h1
        exact False.elim (h2 (lt_of_not_ge h1))
      · rw [abs_of_nonpos h0] at h1
        linarith [lt_of_not_ge h1]
    have ha₀r : (AppRationals.toQ a₀ : ℝ) < ((-3 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr ha₀_lt
    push_cast at ha₀r
    have hnx1pos : 0 < -toReal x + 1 := by linarith
    have hmem_lo : -1 ≤ (-toReal x - 1) / (-toReal x + 1) := by
      rw [le_div_iff₀ hnx1pos]
      linarith
    have hmem_hi : (-toReal x - 1) / (-toReal x + 1) ≤ 1 := by
      rw [div_le_iff₀ hnx1pos]
      linarith
    rw [toReal_neg, toReal_add, toReal_mul, toReal_pi, toReal_ofRat, toReal_atanUnitInterval,
      toReal_mul, toReal_sub, toReal_neg, toReal_one, toReal_recip, toReal_add, toReal_neg,
      toReal_one, ← div_eq_mul_inv, clampReal_eq_self hmem_lo hmem_hi]
    push_cast
    rw [mul_one_div, cayley_arctan_real (by linarith), Real.arctan_neg, neg_neg]

/-- Unfolding identity for Störmer's Machin-like formula `pi` in terms of full `atan`. -/
theorem pi_def :
    pi (AQ := AQ) = 176 * atan (ofRat (1 / 57)) + 28 * atan (ofRat (1 / 239)) -
      48 * atan (ofRat (1 / 682)) + 96 * atan (ofRat (1 / 12943)) := by
  apply toReal_injective
  have hcast : ∀ n : ℕ, toReal (n : CReal AQ) = (n : ℝ) := toReal_natCast
  simp only [toReal_pi, toReal_add, toReal_sub, toReal_mul, toReal_atan, toReal_ofRat]
  rw [show (176 : CReal AQ) = ((176 : ℕ) : CReal AQ) by norm_num,
    show (28 : CReal AQ) = ((28 : ℕ) : CReal AQ) by norm_num,
    show (48 : CReal AQ) = ((48 : ℕ) : CReal AQ) by norm_num,
    show (96 : CReal AQ) = ((96 : ℕ) : CReal AQ) by norm_num]
  simp only [hcast]
  push_cast
  exact stormer_machin_identity.symm

end ConstructiveAtanAndPi

/-! ### Constructive Sine and Cosine (`sin`, `cos`) -/

private def sinDen (AQ : Type u) [CommRing AQ] : Stream AQ :=
  fun i ↦ (((2 * i + 1)! : ℕ) : AQ)

section ConstructiveSinAndCos

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

private lemma sinBounded_term_eq (a : AQ) (i : ℕ) :
    (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (sinDen AQ i) : ℝ) =
      ((AppRationals.toQ a : ℝ) ^ 2) ^ i / (((2 * i + 1)! : ℕ) : ℝ) := by
  rw [powers_def, show sinDen AQ i = (((2 * i + 1)! : ℕ) : AQ) from rfl,
    map_pow, map_mul, map_natCast, ← sq]
  push_cast
  rfl

private lemma sinBounded_antitone {a : AQ} (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    Antitone (fun i : ℕ ↦
      (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (sinDen AQ i) : ℝ)) := by
  have hsq_le : (AppRationals.toQ a : ℝ) ^ 2 ≤ 1 := toQ_real_sq_le_one ha₁ ha₂
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [sinBounded_term_eq, sinBounded_term_eq]
  have hpow_le : ((AppRationals.toQ a : ℝ) ^ 2) ^ (i + 1) ≤ ((AppRationals.toQ a : ℝ) ^ 2) ^ i := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) i) hsq_le
  have hfac_le : (((2 * i + 1)! : ℕ) : ℝ) ≤ (((2 * (i + 1) + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfac_pos : (0 : ℝ) < (((2 * i + 1)! : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * i + 1)
  exact div_le_div₀ (pow_nonneg (sq_nonneg _) _) hpow_le hfac_pos hfac_le

private lemma sinBounded_nonneg (a : AQ) (i : ℕ) :
    0 ≤ (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (sinDen AQ i) : ℝ) := by
  rw [sinBounded_term_eq]
  have hfac_nn : (0 : ℝ) ≤ (((2 * i + 1)! : ℕ) : ℝ) := by positivity
  exact div_nonneg (pow_nonneg (sq_nonneg _) _) hfac_nn

private lemma sinBounded_tendsto_sum (a : AQ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i *
        (AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (sinDen AQ i) : ℝ))
      atTop (𝓝 (if (AppRationals.toQ a : ℝ) = 0 then 1
        else Real.sin (AppRationals.toQ a) / (AppRationals.toQ a : ℝ))) := by
  split_ifs with hr0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ', sinBounded_term_eq, hr0]
    have hrest : ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (((0 : ℝ) ^ 2) ^ (x + 1) / (((2 * (x + 1) + 1)! : ℕ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [zero_pow (by norm_num), zero_pow (Nat.succ_ne_zero x), zero_div, mul_zero]
    have hcongr : ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (AppRationals.toQ (powers (a * a) (x + 1)) /
          AppRationals.toQ (sinDen AQ (x + 1)) : ℝ) =
        ∑ x ∈ Finset.range m,
        (-1 : ℝ) ^ (x + 1) * (((0 : ℝ) ^ 2) ^ (x + 1) / (((2 * (x + 1) + 1)! : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sinBounded_term_eq, hr0]
    rw [hcongr, hrest]
    simp
  · have ht := (Real.hasSum_sin (AppRationals.toQ a : ℝ)).tendsto_sum_nat.div_const
      (AppRationals.toQ a : ℝ)
    refine ht.congr fun n ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sinBounded_term_eq]
    have hpow : (AppRationals.toQ a : ℝ) ^ (2 * i + 1) =
        ((AppRationals.toQ a : ℝ) ^ 2) ^ i * (AppRationals.toQ a : ℝ) := by
      rw [pow_add, pow_one, pow_mul]
    rw [hpow]
    field_simp [hr0]

private lemma sinBounded_tendsto_zero (a : AQ) :
    Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (powers (a * a) i) / AppRationals.toQ (sinDen AQ i) : ℚ) : ℝ))
      atTop (𝓝 0) := by
  have hhas :
      HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * |(AppRationals.toQ a : ℝ)| ^ (2 * i + 1) /
        (((2 * i + 1)! : ℕ) : ℝ))
        (Real.sin |(AppRationals.toQ a : ℝ)|) :=
    Real.hasSum_sin |(AppRationals.toQ a : ℝ)|
  have h0 := hhas.summable.tendsto_atTop_zero
  have hnorm : Tendsto (fun i : ℕ ↦
      |(-1 : ℝ) ^ i * |(AppRationals.toQ a : ℝ)| ^ (2 * i + 1) /
        (((2 * i + 1)! : ℕ) : ℝ)|) atTop (𝓝 0) := by
    simpa using h0.abs
  have hterms : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ a : ℝ) ^ 2) ^ i * |(AppRationals.toQ a : ℝ)| /
        (((2 * i + 1)! : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine hnorm.congr fun i ↦ ?_
    have hfac_nn : (0 : ℝ) ≤ (((2 * i + 1)! : ℕ) : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_of_nonneg hfac_nn,
      pow_add, pow_one, pow_mul, sq_abs]
  by_cases hr0 : (AppRationals.toQ a : ℝ) = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hne : i ≠ 0 := by omega
    push_cast
    rw [sinBounded_term_eq, hr0, zero_pow (by norm_num), zero_pow hne, zero_div]
  · have hdiv := hterms.div_const |(AppRationals.toQ a : ℝ)|
    rw [zero_div] at hdiv
    refine hdiv.congr fun i ↦ ?_
    push_cast
    rw [sinBounded_term_eq]
    have hane : |(AppRationals.toQ a : ℝ)| ≠ 0 := abs_ne_zero.mpr hr0
    field_simp [hane]

/-- Constructive sine on embedded approximate rationals `a ∈ [-1, 1]` via
`ofAQ a * infiniteAlternatingSum (powers (a * a)) ((2 * i + 1)!)`. -/
noncomputable def sinBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) : CReal AQ :=
  ofAQ a * infiniteAlternatingSum (powers (a * a)) (sinDen AQ)
    (sinBounded_antitone ha₁ ha₂) (sinBounded_nonneg a) (sinBounded_tendsto_zero a)

/-- Real value of `sinBounded a ha₁ ha₂` equals `Real.sin (toQ a)`. -/
theorem toReal_sinBounded (a : AQ) (ha₁ : (-1 : AQ) ≤ a) (ha₂ : a ≤ 1) :
    toReal (sinBounded a ha₁ ha₂) = Real.sin (AppRationals.toQ a) := by
  dsimp [sinBounded]
  rw [toReal_mul, toReal_ofAQ,
    toReal_infiniteAlternatingSum_eq _ _ _ _ _ (sinBounded_tendsto_sum a)]
  split_ifs with hr0
  · rw [hr0, zero_mul, Real.sin_zero]
  · rw [mul_div_cancel₀ _ hr0]

private noncomputable def sinUnitPoint (a : AQ) : CReal AQ :=
  let hmem := clampAQ_mem (show (-1 : AQ) ≤ 1 by norm_num) a
  sinBounded (clampAQ (-1) 1 a) hmem.1 hmem.2

private theorem toReal_sinUnitPoint (a : AQ) :
    toReal (sinUnitPoint a) = Real.sin (clampReal (-1) 1 (AppRationals.toQ a)) := by
  dsimp [sinUnitPoint]
  rw [toReal_sinBounded, toQ_clampAQ_real, map_neg, map_one]
  push_cast
  rfl

private theorem uniformContinuousWith_sinUnitPoint :
    UniformContinuousWith (_root_.id : ℚ → ℚ) (sinUnitPoint (AQ := AQ)) where
  μ_pos _ hε := hε
  modulus {ε a₁ a₂} hε ha := by
    rw [ball_appRationals_iff] at ha
    refine ball_of_abs_toReal_sub_le hε ?_
    rw [toReal_sinUnitPoint, toReal_sinUnitPoint]
    have har : |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| ≤ (ε : ℝ) := by
      exact_mod_cast ha
    calc |Real.sin (clampReal (-1) 1 (AppRationals.toQ a₁)) -
            Real.sin (clampReal (-1) 1 (AppRationals.toQ a₂))|
        ≤ |clampReal (-1) 1 (AppRationals.toQ a₁) -
            clampReal (-1) 1 (AppRationals.toQ a₂)| := Real.abs_sin_sub_sin_le _ _
      _ ≤ |(AppRationals.toQ a₁ : ℝ) - (AppRationals.toQ a₂ : ℝ)| := abs_clampReal_sub_le _ _ _ _
      _ ≤ (ε : ℝ) := har

/-- Constructive sine on `[-1, 1]` lifted to `CReal AQ` via `BallCompletion.bind`
(clamped outside `[-1, 1]`). -/
noncomputable def sinUnitInterval (x : CReal AQ) : CReal AQ :=
  BallCompletion.bind sinUnitPoint uniformContinuousWith_sinUnitPoint x

/-- Real realization of `sinUnitInterval x` equals `Real.sin (max (-1) (min 1 (toReal x)))`. -/
theorem toReal_sinUnitInterval (x : CReal AQ) :
    toReal (sinUnitInterval x) = Real.sin (max (-1) (min 1 (toReal x))) :=
  toReal_bind_of_continuousAt uniformContinuousWith_sinUnitPoint
    (fun r ↦ Real.sin (clampReal (-1) 1 r)) x
    (Real.continuous_sin.comp (continuous_clampReal (-1) 1)).continuousAt
    toReal_sinUnitPoint

private noncomputable def tripleAngleStep (y : CReal AQ) : CReal AQ :=
  3 * y - 4 * y ^ 3

private theorem toReal_tripleAngleStep (y : CReal AQ) :
    toReal (tripleAngleStep y) = 3 * toReal y - 4 * toReal y ^ 3 := by
  dsimp [tripleAngleStep]
  have h3 : toReal (3 : CReal AQ) = 3 := by
    rw [show (3 : CReal AQ) = ((3 : ℕ) : CReal AQ) by norm_num, toReal_natCast]; norm_num
  have h4 : toReal (4 : CReal AQ) = 4 := by
    rw [show (4 : CReal AQ) = ((4 : ℕ) : CReal AQ) by norm_num, toReal_natCast]; norm_num
  have hpow : toReal (y ^ 3) = toReal y ^ 3 := toReal_npow_rec y 3
  rw [toReal_sub, toReal_mul, toReal_mul, h3, h4, hpow]

private lemma nat_le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    rw [pow_succ']
    omega

/-- Constructive sine function `sin : CReal AQ → CReal AQ` built from `sinUnitInterval` on
`[-1, 1]` and iterated triple-angle reduction `y ↦ 3 * y - 4 * y ^ 3` (Equation `(5.4)`). -/
noncomputable def sin (x : CReal AQ) : CReal AQ :=
  let a₀ := (BallCompletion.out x).approx (1 / 2)
  let k : ℕ := Nat.ceil (|AppRationals.toQ a₀| + 1)
  tripleAngleStep^[k] (sinUnitInterval (x * ofRat (1 / (3 : ℚ) ^ k)))

/-- `toReal` commutes with `sin`. -/
@[simp]
theorem toReal_sin (x : CReal AQ) : toReal (sin x) = Real.sin (toReal x) := by
  dsimp [sin]
  set a₀ := (BallCompletion.out x).approx (1 / 2)
  set k : ℕ := Nat.ceil (|AppRationals.toQ a₀| + 1)
  have ha := abs_toReal_sub_toQ_le (BallCompletion.mk_out x) (by norm_num : (0 : ℚ) < 1 / 2)
  have hk_ge : |AppRationals.toQ a₀| + 1 ≤ (k : ℚ) := Nat.le_ceil _
  have hk_ger : |(AppRationals.toQ a₀ : ℝ)| + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hk_pow : (k : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast nat_le_three_pow k
  have hxr_abs : |toReal x| ≤ (3 : ℝ) ^ k := by
    have h1 : |toReal x| ≤ |toReal x - (AppRationals.toQ a₀ : ℝ)| +
        |(AppRationals.toQ a₀ : ℝ)| := by
      calc |toReal x|
          = |(toReal x - (AppRationals.toQ a₀ : ℝ)) + (AppRationals.toQ a₀ : ℝ)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hscaled_mem : -1 ≤ toReal x * (1 / (3 : ℝ) ^ k) ∧ toReal x * (1 / (3 : ℝ) ^ k) ≤ 1 := by
    have hdiv_abs : |toReal x * (1 / (3 : ℝ) ^ k)| ≤ 1 := by
      rw [abs_mul, abs_one_div, abs_of_pos h3pow_pos, mul_one_div, div_le_one h3pow_pos]
      exact hxr_abs
    exact abs_le.mp hdiv_abs
  set y₀ : CReal AQ := sinUnitInterval (x * ofRat (1 / (3 : ℚ) ^ k))
  have hy₀ : toReal y₀ = Real.sin (toReal x * (1 / (3 : ℝ) ^ k)) := by
    dsimp [y₀]
    rw [toReal_sinUnitInterval, toReal_mul, toReal_ofRat]
    push_cast
    rw [clampReal_eq_self hscaled_mem.1 hscaled_mem.2]
  have hiter : ∀ m : ℕ,
      toReal (tripleAngleStep^[m] y₀) =
        Real.sin ((3 : ℝ) ^ m * (toReal x * (1 / (3 : ℝ) ^ k))) := by
    intro m
    induction m with
    | zero => simpa using hy₀
    | succ m ih =>
      rw [Function.iterate_succ_apply', toReal_tripleAngleStep, ih]
      have hreal : Real.sin (3 * ((3 : ℝ) ^ m * (toReal x * (1 / (3 : ℝ) ^ k)))) =
          3 * Real.sin ((3 : ℝ) ^ m * (toReal x * (1 / (3 : ℝ) ^ k))) -
            4 * Real.sin ((3 : ℝ) ^ m * (toReal x * (1 / (3 : ℝ) ^ k))) ^ 3 := by
        have hc := Complex.sin_three_mul
          (((3 : ℝ) ^ m * (toReal x * (1 / (3 : ℝ) ^ k)) : ℝ) : ℂ)
        exact_mod_cast hc
      rw [← hreal, pow_succ', mul_assoc]
  rw [hiter k]
  congr 1
  field_simp [ne_of_gt h3pow_pos]

/-- Constructive cosine function `cos : CReal AQ → CReal AQ` defined from `sin` via
`cos x = 1 - 2 * sin (x * ofRat (1 / 2)) ^ 2`. -/
noncomputable def cos (x : CReal AQ) : CReal AQ :=
  1 - 2 * (sin (x * ofRat (1 / 2))) ^ 2

/-- Cosine double-angle reduction `cos x = 1 - 2 * sin (x * ofRat (1 / 2)) ^ 2` on `CReal AQ`. -/
theorem cos_double_angle (x : CReal AQ) :
    cos x = 1 - 2 * (sin (x * ofRat (1 / 2))) ^ 2 := by
  unfold cos
  rfl

/-- `toReal` commutes with `cos`. -/
@[simp]
theorem toReal_cos (x : CReal AQ) : toReal (cos x) = Real.cos (toReal x) := by
  rw [cos_double_angle]
  have h2 : toReal (2 : CReal AQ) = 2 := by
    rw [show (2 : CReal AQ) = ((2 : ℕ) : CReal AQ) by norm_num, toReal_natCast]; norm_num
  have hsq : toReal (sin (x * ofRat (1 / 2)) ^ 2) =
      Real.sin (toReal x * (1 / 2 : ℝ)) ^ 2 := by
    rw [sq, toReal_mul, toReal_sin, toReal_mul, toReal_ofRat, ← sq]
    push_cast
    rfl
  rw [toReal_sub, toReal_one, toReal_mul, h2, hsq]
  have htwo : toReal x = 2 * (toReal x * (1 / 2 : ℝ)) := by ring
  conv_rhs => rw [htwo]
  have hc : Complex.cos (2 * ((toReal x * (1 / 2 : ℝ) : ℝ) : ℂ)) =
      1 - 2 * Complex.sin ((toReal x * (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 :=
    Complex.cos_two_mul_eq_one_sub _
  have hreal : Real.cos (2 * (toReal x * (1 / 2 : ℝ))) =
      1 - 2 * Real.sin (toReal x * (1 / 2 : ℝ)) ^ 2 := by
    exact_mod_cast hc
  exact hreal.symm

end ConstructiveSinAndCos

/-! ### Power Series Expansions on `[-1, 0]` and `[-1, 1]` -/

section PowerSeriesAndFunctionalEquations

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- On `[-1, 0]`, `toReal (exp x)` equals the exponential power series `∑' i, (toReal x) ^ i / i!`
and the alternating series `∑' i, (-1) ^ i * ((-toReal x) ^ i / i!)`, whose unsigned terms are
antitone, non-negative, and tend to `0`. -/
theorem toReal_exp_eq_tsum {x : CReal AQ} (hx₁ : -1 ≤ x) (hx₀ : x ≤ 0) :
    toReal (exp x) = ∑' i : ℕ, (toReal x) ^ i / (i ! : ℝ) ∧
      toReal (exp x) = ∑' i : ℕ, (-1 : ℝ) ^ i * ((-toReal x) ^ i / (i ! : ℝ)) ∧
      Antitone (fun i : ℕ ↦ (-toReal x) ^ i / (i ! : ℝ)) ∧
      (∀ i : ℕ, 0 ≤ (-toReal x) ^ i / (i ! : ℝ)) ∧
      Tendsto (fun i : ℕ ↦ (-toReal x) ^ i / (i ! : ℝ)) atTop (𝓝 0) := by
  have hx₁r : -1 ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_neg, toReal_one] using hx₁
  have hx₀r : toReal x ≤ 0 := by
    simpa [le_iff_toReal_le, toReal_zero] using hx₀
  have hy₀ : 0 ≤ -toReal x := by linarith
  have hexp : toReal (exp x) = ∑' i : ℕ, (toReal x) ^ i / (i ! : ℝ) := by
    rw [toReal_exp, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have halt : toReal (exp x) = ∑' i : ℕ, (-1 : ℝ) ^ i * ((-toReal x) ^ i / (i ! : ℝ)) := by
    rw [hexp]
    refine tsum_congr fun i ↦ ?_
    calc (toReal x) ^ i / (i ! : ℝ)
        = ((-1 : ℝ) * (-toReal x)) ^ i / (i ! : ℝ) := by ring_nf
      _ = (-1 : ℝ) ^ i * ((-toReal x) ^ i / (i ! : ℝ)) := by rw [mul_pow]; ring
  have hanti : Antitone (fun i : ℕ ↦ (-toReal x) ^ i / (i ! : ℝ)) := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hfac_pos : (0 : ℝ) < (i ! : ℝ) := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : (-toReal x) ^ i * (-toReal x) ≤ (-toReal x) ^ i * (((i + 1 : ℕ) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy₀ i)
      push_cast
      linarith
    rw [div_le_div_iff₀ (by positivity) hfac_pos]
    calc (-toReal x) ^ i * (-toReal x) * (i ! : ℝ)
        ≤ (-toReal x) ^ i * (((i + 1 : ℕ) : ℝ)) * (i ! : ℝ) := by gcongr
      _ = (-toReal x) ^ i * ((((i + 1 : ℕ) : ℝ)) * (i ! : ℝ)) := by ring
  have hnonneg : ∀ i : ℕ, 0 ≤ (-toReal x) ^ i / (i ! : ℝ) := fun i ↦ by positivity
  have htend : Tendsto (fun i : ℕ ↦ (-toReal x) ^ i / (i ! : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (-toReal x)).tendsto_atTop_zero
  exact ⟨hexp, halt, hanti, hnonneg, htend⟩

/-- On the open unit interval `(-1, 1)`, `toReal (atan x)` equals the infinite alternating series
`∑' i, (-1) ^ i * (toReal x) ^ (2 * i + 1) / (2 * i + 1)`. -/
theorem toReal_atan_eq_tsum {x : CReal AQ} (hx₁ : -1 < x) (hx₂ : x < 1) :
    toReal (atan x) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * (toReal x) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
  have hx₁r : -1 < toReal x := by
    simpa [lt_iff_toReal_lt, toReal_neg, toReal_one] using hx₁
  have hx₂r : toReal x < 1 := by
    simpa [lt_iff_toReal_lt, toReal_one] using hx₂
  have hnorm : ‖toReal x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨hx₁r, hx₂r⟩
  rw [toReal_atan]
  exact (Real.hasSum_arctan hnorm).tsum_eq.symm

/-- On the closed unit interval `[-1, 1]`, the partial sums of the alternating arctangent series
converge to `toReal (atan x)` (covering both `(-1, 1)` and the endpoints `x = ±1`). -/
theorem toReal_atan_eq_tendsto_sum {x : CReal AQ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * (toReal x) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      atTop (𝓝 (toReal (atan x))) := by
  have hx₁r : -1 ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_neg, toReal_one] using hx₁
  have hx₂r : toReal x ≤ 1 := by
    simpa [le_iff_toReal_le, toReal_one] using hx₂
  rw [toReal_atan]
  exact tendsto_atan_sum_real hx₁r hx₂r

/-- `toReal (sin x)` equals the alternating sine power series
`∑' i, (-1) ^ i * (toReal x) ^ (2 * i + 1) / ((2 * i + 1)!)`. -/
theorem toReal_sin_eq_tsum (x : CReal AQ) :
    toReal (sin x) =
      ∑' i : ℕ, (-1 : ℝ) ^ i * (toReal x) ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ) := by
  rw [toReal_sin]
  exact Real.sin_eq_tsum (toReal x)

/-- On `[-1, 1]`, the unsigned terms of the arctangent power series are antitone, non-negative,
and tend to `0`. -/
theorem atan_series_antitone_tendsto_zero {x : CReal AQ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    Antitone (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ∧
      (∀ i : ℕ, 0 ≤ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hx₁r : -1 ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_neg, toReal_one] using hx₁
  have hx₂r : toReal x ≤ 1 := by
    simpa [le_iff_toReal_le, toReal_one] using hx₂
  have habs_le : |toReal x| ≤ 1 := abs_le.mpr ⟨hx₁r, hx₂r⟩
  have hanti : Antitone (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hpow_le : |toReal x| ^ (2 * (i + 1) + 1) ≤ |toReal x| ^ (2 * i + 1) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, pow_add]
      have hsq : |toReal x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (toReal x)]
      nlinarith [pow_nonneg (abs_nonneg (toReal x)) (2 * i + 1)]
    have hden_le : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * i + 1 ≤ 2 * (i + 1) + 1)
    have hden_pos : (0 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by positivity
    exact div_le_div₀ (pow_nonneg (abs_nonneg _) _) hpow_le hden_pos hden_le
  have hnonneg : ∀ i : ℕ, 0 ≤ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) :=
    fun i ↦ div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity)
  have htend :
      Tendsto (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ i : ℕ, |toReal x| ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) ≤
        1 / ((2 * i + 1 : ℕ) : ℝ) := by
      intro i
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (abs_nonneg _) habs_le) (by positivity)
    have hzero : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((2 * i + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := hdiv.comp (tendsto_id.nsmul_atTop (by decide : 0 < (2 : ℕ)))
      refine hcomp.congr fun i ↦ ?_
      simp [Nat.cast_add, Nat.cast_mul]
    exact squeeze_zero hnonneg hbound hzero
  exact ⟨hanti, hnonneg, htend⟩

/-- On `[-1, 1]`, the unsigned terms of the sine power series are antitone, non-negative, and
tend to `0`. -/
theorem sin_series_antitone_tendsto_zero {x : CReal AQ} (hx₁ : -1 ≤ x) (hx₂ : x ≤ 1) :
    Antitone (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ)) ∧
      (∀ i : ℕ, 0 ≤ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ)) ∧
      Tendsto (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hx₁r : -1 ≤ toReal x := by
    simpa [le_iff_toReal_le, toReal_neg, toReal_one] using hx₁
  have hx₂r : toReal x ≤ 1 := by
    simpa [le_iff_toReal_le, toReal_one] using hx₂
  have habs_le : |toReal x| ≤ 1 := abs_le.mpr ⟨hx₁r, hx₂r⟩
  have hanti : Antitone (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le fun i ↦ ?_
    have hpow_le : |toReal x| ^ (2 * (i + 1) + 1) ≤ |toReal x| ^ (2 * i + 1) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, pow_add]
      have hsq : |toReal x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (toReal x)]
      nlinarith [pow_nonneg (abs_nonneg (toReal x)) (2 * i + 1)]
    have hfac_le : (((2 * i + 1)! : ℕ) : ℝ) ≤ (((2 * (i + 1) + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (((2 * i + 1)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * i + 1)
    exact div_le_div₀ (pow_nonneg (abs_nonneg _) _) hpow_le hfac_pos hfac_le
  have hnonneg : ∀ i : ℕ, 0 ≤ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ) := by
    intro i
    have hfac_pos : (0 : ℝ) ≤ (((2 * i + 1)! : ℕ) : ℝ) := by positivity
    exact div_nonneg (pow_nonneg (abs_nonneg _) _) hfac_pos
  have hhas :
      HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ i * |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ))
        (Real.sin |toReal x|) :=
    Real.hasSum_sin |toReal x|
  have htend : Tendsto (fun i : ℕ ↦ |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ))
      atTop (𝓝 0) := by
    have h0 := hhas.summable.tendsto_atTop_zero
    have hnorm : Tendsto (fun i : ℕ ↦
        |(-1 : ℝ) ^ i * |toReal x| ^ (2 * i + 1) / (((2 * i + 1)! : ℕ) : ℝ)|) atTop (𝓝 0) := by
      simpa using h0.abs
    refine hnorm.congr fun i ↦ ?_
    have hfac_nn : (0 : ℝ) ≤ (((2 * i + 1)! : ℕ) : ℝ) := by positivity
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_of_nonneg hfac_nn]
  exact ⟨hanti, hnonneg, htend⟩

/-- The value `exp x` is constructively apart from `0` for every `x : CReal AQ`. -/
theorem apart_zero_exp (x : CReal AQ) : Apartness.apart 0 (exp x) := by
  rw [PseudoOrder.apart_iff_lt_or_gt]
  left
  rw [lt_iff_toReal_lt, toReal_zero, toReal_exp]
  exact Real.exp_pos (toReal x)

/-- Product form of Equation (5.3): `exp x * exp (-x) = 1` on `CReal AQ`. -/
theorem exp_mul_exp_neg (x : CReal AQ) : exp x * exp (-x) = 1 := by
  apply toReal_injective
  rw [toReal_mul, toReal_exp, toReal_exp, toReal_neg, toReal_one, Real.exp_neg]
  exact mul_inv_cancel₀ (Real.exp_ne_zero _)

/-- Equation (5.3): `exp x = recip (exp (-x)) hx` on `CReal AQ` for any constructive witness
`hx : apartType 0 (exp (-x))`. -/
theorem exp_neg_inv (x : CReal AQ) (hx : apartType 0 (exp (-x))) :
    exp x = recip (exp (-x)) hx := by
  apply toReal_injective
  rw [toReal_exp, toReal_recip, toReal_exp, toReal_neg, Real.exp_neg, inv_inv]

/-- Equation (5.4): triple-angle reduction `sin x = 3 * sin (x / 3) - 4 * sin (x / 3) ^ 3` on
`CReal AQ`. -/
theorem sin_triple_angle (x : CReal AQ) :
    sin x = 3 * sin (x * ofRat (1 / 3)) - 4 * (sin (x * ofRat (1 / 3))) ^ 3 := by
  apply toReal_injective
  have h3 : toReal (3 : CReal AQ) = 3 := by
    rw [show (3 : CReal AQ) = ((3 : ℕ) : CReal AQ) by norm_num, toReal_natCast]
    norm_num
  have h4 : toReal (4 : CReal AQ) = 4 := by
    rw [show (4 : CReal AQ) = ((4 : ℕ) : CReal AQ) by norm_num, toReal_natCast]
    norm_num
  have hpow : toReal (sin (x * ofRat (1 / 3)) ^ 3) =
      (Real.sin (toReal x * (1 / 3 : ℝ))) ^ 3 := by
    rw [pow_succ, pow_succ, pow_one, toReal_mul, toReal_mul, toReal_sin, toReal_mul, toReal_ofRat]
    push_cast
    ring
  rw [toReal_sin, toReal_sub, toReal_mul, toReal_mul, h3, h4, hpow, toReal_sin, toReal_mul,
    toReal_ofRat]
  push_cast
  have htri : toReal x = 3 * (toReal x * (1 / 3 : ℝ)) := by ring
  conv_lhs => rw [htri]
  have hc : Complex.sin (3 * ((toReal x * (1 / 3 : ℝ) : ℝ) : ℂ)) =
      3 * Complex.sin ((toReal x * (1 / 3 : ℝ) : ℝ) : ℂ) -
        4 * Complex.sin ((toReal x * (1 / 3 : ℝ) : ℝ) : ℂ) ^ 3 :=
    Complex.sin_three_mul _
  have hreal : Real.sin (3 * (toReal x * (1 / 3 : ℝ))) =
      3 * Real.sin (toReal x * (1 / 3 : ℝ)) - 4 * Real.sin (toReal x * (1 / 3 : ℝ)) ^ 3 := by
    exact_mod_cast hc
  exact hreal

/-- Equation (5.5): odd symmetry `atan x = -atan (-x)` on `CReal AQ`. -/
theorem atan_neg (x : CReal AQ) : atan x = -atan (-x) := by
  apply toReal_injective
  rw [toReal_atan, toReal_neg, toReal_atan, toReal_neg, Real.arctan_neg, neg_neg]

/-- Product-reciprocal version of Equation (5.6): for any `x, y : CReal AQ` with `0 < toReal x`
and `toReal x * toReal y = 1`, `atan x + atan y = pi * ofRat (1 / 2)`. -/
theorem atan_add_of_mul_eq_one {x y : CReal AQ} (hx : 0 < toReal x)
    (hxy : toReal x * toReal y = 1) :
    atan x + atan y = pi * ofRat (1 / 2) := by
  apply toReal_injective
  have hy : toReal y = (toReal x)⁻¹ := eq_inv_of_mul_eq_one_right hxy
  rw [toReal_add, toReal_atan, toReal_atan, toReal_mul, toReal_pi, toReal_ofRat, hy,
    Real.arctan_inv_of_pos hx]
  push_cast
  ring

/-- Equation (5.6): for `0 < x` and witness `hx : apartType 0 x`,
`atan x = pi * ofRat (1 / 2) - atan (recip x hx)`. -/
theorem atan_inv_of_pos {x : CReal AQ} (hxpos : 0 < x) (hx : apartType 0 x) :
    atan x = pi * ofRat (1 / 2) - atan (recip x hx) := by
  have hx_r : 0 < toReal x := by
    simpa [lt_iff_toReal_lt, toReal_zero] using hxpos
  have hmul : toReal x * toReal (recip x hx) = 1 := by
    rw [← toReal_mul, mul_recip x hx, toReal_one]
  have hsum := atan_add_of_mul_eq_one hx_r hmul
  exact eq_sub_of_add_eq hsum

/-- Corrected Cayley-transform arctangent reduction (Equation (5.7) with `+` sign): for `0 < x`
and `hx1 : apartType 0 (x + 1)`,
`atan x = pi * ofRat (1 / 4) + atan ((x - 1) * recip (x + 1) hx1)`. -/
theorem atan_cayley_of_pos {x : CReal AQ} (hxpos : 0 < x) (hx1 : apartType 0 (x + 1)) :
    atan x = pi * ofRat (1 / 4) + atan ((x - 1) * recip (x + 1) hx1) := by
  apply toReal_injective
  have hx_r : 0 < toReal x := by
    simpa [lt_iff_toReal_lt, toReal_zero] using hxpos
  rw [toReal_atan, toReal_add, toReal_mul, toReal_pi, toReal_ofRat, toReal_atan,
    toReal_mul, toReal_sub, toReal_one, toReal_recip, toReal_add, toReal_one, ← div_eq_mul_inv]
  push_cast
  rw [mul_one_div]
  exact (cayley_arctan_real hx_r).symm

/-- Counterexample showing that the `-` sign written in compiled Equation (5.7) (`lmcs.tex`
line 767) is false at `x = ofRat 2` (which satisfies `0 < x`): `arctan 2 > pi / 4` whereas
`pi / 4 - arctan (1 / 3) < pi / 4`. -/
theorem atan_cayley_sub_ne_at_two (hx1 : apartType (0 : CReal AQ) (ofRat 2 + 1)) :
    atan (ofRat 2 : CReal AQ) ≠
      pi * ofRat (1 / 4) - atan ((ofRat 2 - 1) * recip (ofRat 2 + 1) hx1) := by
  intro heq
  have hplus := atan_cayley_of_pos (x := (ofRat 2 : CReal AQ))
    (by rw [lt_iff_toReal_lt, toReal_zero, toReal_ofRat]; norm_num) hx1
  have hreal := congrArg toReal (heq.symm.trans hplus)
  rw [toReal_sub, toReal_add] at hreal
  have harg : toReal ((ofRat 2 - 1 : CReal AQ) * recip (ofRat 2 + 1) hx1) = (1 / 3 : ℝ) := by
    rw [toReal_mul, toReal_sub, toReal_one, toReal_recip, toReal_add, toReal_one, toReal_ofRat]
    norm_num
  have hzero : Real.arctan (1 / 3 : ℝ) = 0 := by
    rw [toReal_atan, harg] at hreal
    linarith
  have hpos : (0 : ℝ) < Real.arctan (1 / 3 : ℝ) :=
    Real.arctan_pos.mpr (by norm_num)
  linarith

end PowerSeriesAndFunctionalEquations

end Papers.arxiv_1106_3448
