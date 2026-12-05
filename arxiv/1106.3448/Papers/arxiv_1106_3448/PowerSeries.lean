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

public import PaperLib.NumericalAnalysis.FloatingPoint.DyadicRationals
public import PaperLib.Topology.MetricSpace.BallCompletion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Stream.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_1106_3448.CompletionReals

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_1106_3448.Basic

/-!
# Power Series, Lazy Termination Witnesses, and Alternating Series

Formalization of the first half of Section 5.4 of Krebbers and Spitters (*Type classes for
efficient exact real arithmetic in Coq*, `arXiv:1106.3448v3`, LMCS 9(1:1), 2013):

1. **Streams and coinductive/lazy termination witnesses**:
   defines `Stream α := Stream' α`, `Stream.head`, `Stream.tail`, `Stream.nthTail`, and the power
   stream `powers a := fun n ↦ a ^ n`, together with the linear-search termination predicate
   `StreamExists`, the thunked lazy witness `LazyExists`, the padded recursion `lazyExistsInc`
   avoiding eager proof reduction during computation, and `lazyExists_iff_streamExists`.
2. **Alternating series with approximate division (Equation (5.1) and power-of-2 variant)**:
   defines `partialAltApproxSum` using `AppDiv.appDiv`, proves existence of a stopping index `k`
   for both Equation (5.1) (`ε / (2 * (k + 1))` division precision) and the power-of-2 variant
   (`l = qdlog2 ε - (k + 1)`), builds the lazy and stream stopping witnesses
   `lazyExists_stopping_pow2_padded`, `lazyExists_stopping_pow2`, and `streamExists_stopping_pow2`
   wired directly into `infiniteAlternatingSum`, and proves the classical Leibniz alternating series
   remainder bound and total error bound `abs_partialAltApproxSum_sub_tsum_le`.

See `Papers/arxiv-1106.3448/Transcendental.lean` for `exp`, `atan`, `sin`, `cos`, Machin-like
`pi`, power series expansions, and functional equations `(5.3)`–`(5.7)`.

## Main declarations

- `Papers.«arxiv-1106.3448».Stream`, `Papers.«arxiv-1106.3448».Stream.head`,
  `Papers.«arxiv-1106.3448».Stream.tail`, `Papers.«arxiv-1106.3448».Stream.nthTail`,
  `Papers.«arxiv-1106.3448».powers`.
- `Papers.«arxiv-1106.3448».StreamExists`, `Papers.«arxiv-1106.3448».LazyExists`,
  `Papers.«arxiv-1106.3448».lazyExistsInc`,
  `Papers.«arxiv-1106.3448».lazyExists_iff_streamExists`,
  `Papers.«arxiv-1106.3448».lazyExistsInc_sound`.
- `Papers.«arxiv-1106.3448».altTermStream`, `Papers.«arxiv-1106.3448».stopHeadPred`,
  `Papers.«arxiv-1106.3448».partialAltApproxSum`,
  `Papers.«arxiv-1106.3448».exists_stopping_eq51`,
  `Papers.«arxiv-1106.3448».exists_stopping_pow2_ge`,
  `Papers.«arxiv-1106.3448».exists_stopping_pow2`,
  `Papers.«arxiv-1106.3448».lazyExists_stopping_pow2_padded`,
  `Papers.«arxiv-1106.3448».lazyExists_stopping_pow2`,
  `Papers.«arxiv-1106.3448».streamExists_stopping_pow2`,
  `Papers.«arxiv-1106.3448».infiniteAlternatingSum`,
  `Papers.«arxiv-1106.3448».toReal_infiniteAlternatingSum`,
  `Papers.«arxiv-1106.3448».toReal_infiniteAlternatingSum_eq`,
  `Papers.«arxiv-1106.3448».abs_limit_alternating_sub_sum_le`,
  `Papers.«arxiv-1106.3448».abs_tsum_alternating_sub_sum_le`,
  `Papers.«arxiv-1106.3448».abs_partialAltApproxSum_sub_limit_le`,
  `Papers.«arxiv-1106.3448».abs_partialAltApproxSum_sub_tsum_le`,
  `Papers.«arxiv-1106.3448».abs_partialAltApproxSum_sub_tsum_le_pow2`.

## Source correspondence

Corresponds to `lmcs.tex` (`arXiv:1106.3448v3`), Section 5.4:
- Streams, `powers`, `Exists`, `LazyExists`, `LazyExists_inc`:
  `Stream`, `powers`, `StreamExists`, `LazyExists`, `lazyExistsInc`.
- Equation `(5.1)` and power-of-2 stopping criterion:
  `partialAltApproxSum`, `infiniteAlternatingSum`, `exists_stopping_eq51`, `exists_stopping_pow2`,
  `lazyExists_stopping_pow2_padded`, `streamExists_stopping_pow2`,
  `abs_partialAltApproxSum_sub_tsum_le`.

## Formalization notes

See `Papers/arxiv-1106.3448/Transcendental.lean` and `Papers/arxiv-1106.3448/Errata.lean`.
-/

public section

namespace Papers.arxiv_1106_3448

open ConstructiveOrder Filter Finset FloatingPoint Metric

open scoped Topology

universe u

/-! ### Streams and Coinductive/Lazy Termination Witnesses -/

section StreamsAndLazyWitnesses

/-- Infinite stream `ℕ → α` used to represent power series coefficients lazily, aliasing
Mathlib's `Stream'`. -/
abbrev Stream (α : Type*) : Type _ := Stream' α

namespace Stream

variable {α : Type*}

/-- Head element of a stream `s`. -/
@[expose, reducible] def head (s : Stream α) : α := Stream'.head s

/-- Tail stream obtained by dropping the head element of `s`. -/
@[expose, reducible] def tail (s : Stream α) : Stream α := Stream'.tail s

/-- `n`-th tail of a stream `s`, given by shifting indices by `n`. -/
@[expose, reducible] def nthTail (n : ℕ) (s : Stream α) : Stream α := Stream'.drop n s

@[simp]
theorem head_apply (s : Stream α) : s.head = s 0 := rfl

@[simp]
theorem tail_apply (s : Stream α) (i : ℕ) : s.tail i = s (i + 1) := rfl

@[simp]
theorem nthTail_zero (s : Stream α) : nthTail 0 s = s := rfl

@[simp]
theorem nthTail_apply (n : ℕ) (s : Stream α) (i : ℕ) : nthTail n s i = s (i + n) := rfl

@[simp]
theorem nthTail_succ (n : ℕ) (s : Stream α) : nthTail (n + 1) s = nthTail n (tail s) := rfl

theorem nthTail_succ_right (n : ℕ) (s : Stream α) :
    nthTail (n + 1) s = tail (nthTail n s) := by
  refine funext fun i ↦ ?_
  simp only [nthTail_apply, tail_apply]
  congr 1
  omega

end Stream

/-- Stream of powers `1, a, a ^ 2, a ^ 3, ...` in any monoid. -/
@[expose] def powers {α : Type*} [Monoid α] (a : α) : Stream α :=
  fun n ↦ a ^ n

/-- Definitional unfolding of `powers`. -/
theorem powers_def {α : Type*} [Monoid α] (a : α) :
    powers a = fun n ↦ a ^ n := rfl

@[simp]
theorem powers_zero {α : Type*} [Monoid α] (a : α) : powers a 0 = 1 :=
  pow_zero a

@[simp]
theorem powers_succ {α : Type*} [Monoid α] (a : α) (n : ℕ) :
    powers a (n + 1) = powers a n * a :=
  pow_succ a n

@[simp]
theorem powers_tail {α : Type*} [Monoid α] (a : α) :
    Stream.tail (powers a) = fun n ↦ powers a n * a := by
  refine funext fun n ↦ ?_
  simp only [Stream.tail_apply]
  exact powers_succ a n

/-- Inductive linear-search termination predicate on a stream `s` for a stream predicate `P`. -/
inductive StreamExists {α : Type*} (P : Stream α → Prop) : Stream α → Prop
  | here {s : Stream α} : P s → StreamExists P s
  | further {s : Stream α} : StreamExists P (Stream.tail s) → StreamExists P s

/-- Thunked lazy termination predicate (`LazyExists`) preventing premature evaluation of the
witness step during stream unfolding. -/
inductive LazyExists {α : Type*} (P : Stream α → Prop) : Stream α → Prop
  | lazyHere {s : Stream α} : P s → LazyExists P s
  | lazyFurther {s : Stream α} : (Unit → LazyExists P (Stream.tail s)) → LazyExists P s

/-- Structural recursion prepending `n` extra `LazyFurther` constructors to a `LazyExists`
witness on `Stream.nthTail n s`, delaying proof inspection until `n` steps of recursion. -/
theorem lazyExistsInc {α : Type*} {P : Stream α → Prop} :
    (n : ℕ) → (s : Stream α) → LazyExists P (Stream.nthTail n s) → LazyExists P s
  | 0, _, h => h
  | n + 1, s, h =>
      LazyExists.lazyFurther fun _ ↦
        lazyExistsInc n (Stream.tail s) (by simpa [Stream.nthTail_succ] using h)

private theorem streamExists_nthTail {α : Type*} {P : Stream α → Prop} (s : Stream α) :
    StreamExists P s ↔ ∃ n : ℕ, P (Stream.nthTail n s) := by
  constructor
  · intro h
    induction h with
    | here hP => exact ⟨0, by simpa using hP⟩
    | @further s _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, by simpa [Stream.nthTail_succ] using hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing s with
    | zero => exact StreamExists.here (by simpa using hn)
    | succ n ih =>
      exact StreamExists.further (ih (Stream.tail s) (by simpa [Stream.nthTail_succ] using hn))

private theorem lazyExists_nthTail {α : Type*} {P : Stream α → Prop} (s : Stream α) :
    LazyExists P s ↔ ∃ n : ℕ, P (Stream.nthTail n s) := by
  constructor
  · intro h
    induction h with
    | lazyHere hP => exact ⟨0, by simpa using hP⟩
    | lazyFurther _ ih =>
      rcases ih () with ⟨n, hn⟩
      exact ⟨n + 1, by simpa [Stream.nthTail_succ] using hn⟩
  · rintro ⟨n, hn⟩
    exact lazyExistsInc n s (LazyExists.lazyHere hn)

/-- `LazyExists P s` is logically equivalent to `StreamExists P s`. -/
theorem lazyExists_iff_streamExists {α : Type*} (P : Stream α → Prop) (s : Stream α) :
    LazyExists P s ↔ StreamExists P s :=
  (lazyExists_nthTail s).trans (streamExists_nthTail s).symm

/-- Soundness of `lazyExistsInc`: any `LazyExists` witness on `Stream.nthTail n s` yields a
`StreamExists` witness on `s`. -/
theorem lazyExistsInc_sound {α : Type*} {P : Stream α → Prop}
    (n : ℕ) (s : Stream α) (h : LazyExists P (Stream.nthTail n s)) :
    StreamExists P s :=
  (lazyExists_iff_streamExists P s).mp (lazyExistsInc n s h)

end StreamsAndLazyWitnesses

/-! ### Alternating Series with Approximate Division and Error Bounds -/

section AlternatingSeries

section PartialSum

variable {AQ : Type u} [CommRing AQ] [AppDiv AQ]

/-- Partial alternating sum of approximate quotients `(num i) / (den i)` up to index `k`,
evaluated with binary division precision `2 ^ l`. -/
@[expose] noncomputable def partialAltApproxSum (num den : Stream AQ) (k : ℕ) (l : ℤ) : AQ :=
  ∑ i ∈ Finset.range (k + 1), (-1 : AQ) ^ i * AppDiv.appDiv (num i) (den i) l

/-- Definitional unfolding of `partialAltApproxSum`. -/
theorem partialAltApproxSum_def (num den : Stream AQ) (k : ℕ) (l : ℤ) :
    partialAltApproxSum num den k l =
      ∑ i ∈ Finset.range (k + 1), (-1 : AQ) ^ i * AppDiv.appDiv (num i) (den i) l := rfl

end PartialSum

variable {AQ : Type u} [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
  [AppDiv AQ] [AppApprox AQ] [AppRationals AQ]

/-- Exact image of `partialAltApproxSum num den k l` in `ℚ`. -/
theorem toQ_partialAltApproxSum (num den : Stream AQ) (k : ℕ) (l : ℤ) :
    AppRationals.toQ (partialAltApproxSum num den k l) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ i * AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) := by
  rw [partialAltApproxSum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, map_neg, map_one]

private theorem exists_nat_abs_sub_le_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ i ≥ k, |f i| ≤ δ := by
  have h := (Metric.tendsto_atTop.mp hf) δ hδ
  rcases h with ⟨N, hN⟩
  refine ⟨N, fun i hi ↦ ?_⟩
  simpa [Real.dist_eq, sub_zero] using (hN i hi).le

/-- Existence of a stopping index `k : ℕ` for Equation (5.1) when
`q i = toQ (num i) / toQ (den i)` tends to `0`. -/
theorem exists_stopping_eq51 (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) :
    ∃ k : ℕ,
      |AppRationals.toQ (AppDiv.appDiv (num k) (den k)
        (qdlog2 (ε / (2 * (k + 1 : ℚ)))))| + ε / (2 * (k + 1 : ℚ)) ≤ ε / 2 := by
  have hεr : (0 : ℝ) < (ε : ℝ) / 6 := by
    have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_abs_sub_le_of_tendsto_zero htend hεr
  let k : ℕ := max k₁ 2
  have hk_ge1 : k₁ ≤ k := le_max_left _ _
  have hk_ge2 : 2 ≤ k := le_max_right _ _
  have hprec : 0 < ε / (2 * (k + 1 : ℚ)) := div_pos hε (by positivity)
  have hdiv := AppRationals.aq_div (num k) (den k) (qdlog2 (ε / (2 * (k + 1 : ℚ))))
  have hpow := two_zpow_qdlog2_le hprec
  have hqk : |AppRationals.toQ (num k) / AppRationals.toQ (den k)| ≤ ε / 6 := by
    have hr := hk₁ k hk_ge1
    exact_mod_cast hr
  have hk3 : (3 : ℚ) ≤ (k + 1 : ℚ) := by
    have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ge2
    linarith
  have h2k_le : ε / (2 * (k + 1 : ℚ)) ≤ ε / 6 :=
    div_le_div_of_nonneg_left (le_of_lt hε) (by norm_num) (by linarith only [hk3])
  have htri : |AppRationals.toQ (AppDiv.appDiv (num k) (den k)
      (qdlog2 (ε / (2 * (k + 1 : ℚ)))))| ≤
      |AppRationals.toQ (AppDiv.appDiv (num k) (den k)
        (qdlog2 (ε / (2 * (k + 1 : ℚ))))) -
        AppRationals.toQ (num k) / AppRationals.toQ (den k)| +
      |AppRationals.toQ (num k) / AppRationals.toQ (den k)| := by
    calc |AppRationals.toQ (AppDiv.appDiv (num k) (den k)
            (qdlog2 (ε / (2 * (k + 1 : ℚ)))))|
        = |(AppRationals.toQ (AppDiv.appDiv (num k) (den k)
            (qdlog2 (ε / (2 * (k + 1 : ℚ))))) -
            AppRationals.toQ (num k) / AppRationals.toQ (den k)) +
            AppRationals.toQ (num k) / AppRationals.toQ (den k)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  refine ⟨k, ?_⟩
  linarith only [hdiv, hpow, hqk, h2k_le, htri]

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- For every `ε > 0` and `k : ℕ`, setting `l = qdlog2 ε - (k + 1 : ℤ)` ensures that the
accumulated `(k + 1)` division errors `(k + 1) * 2 ^ l` are at most `ε / 2`. -/
theorem mul_two_zpow_stopping_le {ε : ℚ} (hε : 0 < ε) (k : ℕ) :
    (k + 1 : ℚ) * (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2 := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hq : (2 : ℚ) ^ qdlog2 ε ≤ ε := two_zpow_qdlog2_le hε
  have hk_pow : (k + 1 : ℚ) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast nat_succ_le_two_pow k
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1 : ℕ) := by positivity
  have hsplit : (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) =
      (2 : ℚ) ^ qdlog2 ε / (2 : ℚ) ^ (k + 1 : ℕ) := by
    rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg, div_eq_mul_inv]
    norm_cast
  have hfrac : (k + 1 : ℚ) / (2 : ℚ) ^ (k + 1 : ℕ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpow_pos (by norm_num)]
    rw [pow_succ']
    nlinarith [hk_pow]
  calc (k + 1 : ℚ) * (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ))
      = ((k + 1 : ℚ) / (2 : ℚ) ^ (k + 1 : ℕ)) * (2 : ℚ) ^ qdlog2 ε := by
          rw [hsplit]; ring
    _ ≤ (1 / 2 : ℚ) * ε :=
          mul_le_mul hfrac hq (zpow_nonneg (by norm_num) _) (by norm_num)
    _ = ε / 2 := by ring

/-- Generalized power-of-2 stopping criterion: for any lower index bound `pad : ℕ`, there
exists `k ≥ pad` satisfying the power-of-2 variant of Equation (5.1) with
`l = qdlog2 ε - (k + 1 : ℤ)` when `q i = toQ (num i) / toQ (den i)` tends to `0`. -/
theorem exists_stopping_pow2_ge (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) (pad : ℕ) :
    ∃ k : ℕ, pad ≤ k ∧
      |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| +
        (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2 := by
  have hεr : (0 : ℝ) < (ε : ℝ) / 4 := by
    have : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_abs_sub_le_of_tendsto_zero htend hεr
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, (2 : ℚ) ^ (qdlog2 ε - (k₂ + 1 : ℤ)) ≤ ε / 8 := by
    have htend2 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℚ) : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < (ε : ℝ) / (8 * ((2 : ℝ) ^ qdlog2 ε)) :=
      div_pos (by exact_mod_cast hε) (mul_pos (by norm_num) (zpow_pos (by norm_num) _))
    obtain ⟨k₂, hk₂r⟩ := exists_nat_abs_sub_le_of_tendsto_zero htend2 hpos
    refine ⟨k₂, ?_⟩
    have hk_le : ((1 / 2 : ℚ) : ℝ) ^ (k₂ + 1) ≤ (ε : ℝ) / (8 * ((2 : ℝ) ^ qdlog2 ε)) := by
      have h1 : ((1 / 2 : ℚ) : ℝ) ^ (k₂ + 1) ≤ ((1 / 2 : ℚ) : ℝ) ^ k₂ := by
        rw [pow_succ]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℚ) by norm_num) k₂]
      have h2 := hk₂r k₂ le_rfl
      rw [abs_of_nonneg (pow_nonneg (by norm_num) _)] at h2
      exact le_trans h1 h2
    have hq_le : (1 / 2 : ℚ) ^ (k₂ + 1) ≤ ε / (8 * (2 : ℚ) ^ qdlog2 ε) := by
      rw [← Rat.cast_le (K := ℝ)]
      simpa using hk_le
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ qdlog2 ε := zpow_pos (by norm_num) _
    have hrewrite : (2 : ℚ) ^ (qdlog2 ε - (k₂ + 1 : ℤ)) =
        (2 : ℚ) ^ qdlog2 ε * (1 / 2 : ℚ) ^ (k₂ + 1) := by
      rw [sub_eq_add_neg, zpow_add₀ h2ne, zpow_neg, one_div, inv_pow]
      norm_cast
    rw [hrewrite]
    calc (2 : ℚ) ^ qdlog2 ε * (1 / 2 : ℚ) ^ (k₂ + 1)
        ≤ (2 : ℚ) ^ qdlog2 ε * (ε / (8 * (2 : ℚ) ^ qdlog2 ε)) :=
            mul_le_mul_of_nonneg_left hq_le (le_of_lt hpow_pos)
      _ = ε / 8 := by field_simp [ne_of_gt hpow_pos]
  let k : ℕ := max (max k₁ k₂) pad
  have hk_ge1 : k₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_ge2 : k₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_pad : pad ≤ k := le_max_right _ _
  have h2_mono : (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤
      (2 : ℚ) ^ (qdlog2 ε - (k₂ + 1 : ℤ)) := by
    refine zpow_le_zpow_right₀ (by norm_num) ?_
    omega
  have hdiv := AppRationals.aq_div (num k) (den k) (qdlog2 ε - (k + 1 : ℤ))
  have hqk : |AppRationals.toQ (num k) / AppRationals.toQ (den k)| ≤ ε / 4 := by
    exact_mod_cast hk₁ k hk_ge1
  have htri : |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| ≤
      |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ))) -
        AppRationals.toQ (num k) / AppRationals.toQ (den k)| +
      |AppRationals.toQ (num k) / AppRationals.toQ (den k)| := by
    calc |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))|
        = |(AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ))) -
            AppRationals.toQ (num k) / AppRationals.toQ (den k)) +
            AppRationals.toQ (num k) / AppRationals.toQ (den k)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  refine ⟨k, hk_pad, ?_⟩
  linarith only [h2_mono, hk₂, hdiv, hqk, htri]

/-- Existence of a stopping index `k : ℕ` for the power-of-2 variant of Equation (5.1) with
`l = qdlog2 ε - (k + 1 : ℤ)`, when `q i = toQ (num i) / toQ (den i)` tends to `0`. -/
theorem exists_stopping_pow2 (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) :
    ∃ k : ℕ,
      |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| +
        (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2 :=
  let ⟨k, _, hk⟩ := exists_stopping_pow2_ge num den htend hε 0
  ⟨k, hk⟩

private lemma neg_one_pow_two_mul (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

private lemma neg_one_pow_two_mul_add_one (m : ℕ) : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul]
  norm_num

private lemma alternating_tail_bounds_even {a : ℕ → ℝ} (ha : Antitone a)
    (hnonneg : ∀ i : ℕ, 0 ≤ a i) (k m : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a (k + j) ∧
      ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a (k + j) ≤ a k := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, le_refl, true_and]
    exact hnonneg k
  | succ m ih =>
    have hk_ih := ih k
    have hk1_ih := ih (k + 1)
    have hstep : ∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j * a (k + j) =
        ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a (k + j) +
          (a (k + 2 * m) - a (k + (2 * m + 1))) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ,
        neg_one_pow_two_mul, neg_one_pow_two_mul_add_one]
      ring
    have hpair_nonneg : 0 ≤ a (k + 2 * m) - a (k + (2 * m + 1)) :=
      sub_nonneg.mpr (ha (by omega))
    have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j * a (k + j) := by
      rw [hstep]
      linarith [hk_ih.1, hpair_nonneg]
    have hhi : ∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j * a (k + j) ≤ a k := by
      have hsplit : ∑ j ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ j * a (k + j) =
          (-1 : ℝ) ^ 0 * a (k + 0) +
            ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ (j + 1) * a (k + (j + 1)) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ']
        ring
      have hlast : ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ (j + 1) * a (k + (j + 1)) =
          -(∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a ((k + 1) + j)) -
            a (k + (2 * m + 1)) := by
        rw [Finset.sum_range_succ]
        have hsum_eq : ∑ x ∈ Finset.range (2 * m), (-1 : ℝ) ^ (x + 1) * a (k + (x + 1)) =
            -(∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a ((k + 1) + j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ', neg_one_mul, neg_mul, show k + (j + 1) = (k + 1) + j by omega]
        rw [hsum_eq, neg_one_pow_two_mul_add_one]
        ring
      rw [hsplit, hlast, pow_zero, one_mul, add_zero]
      linarith [hk1_ih.1, hnonneg (k + (2 * m + 1))]
    exact ⟨hlo, hhi⟩

private lemma alternating_tail_bounds {a : ℕ → ℝ} (ha : Antitone a)
    (hnonneg : ∀ i : ℕ, 0 ≤ a i) (k N : ℕ) :
    0 ≤ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (k + j) ∧
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a (k + j) ≤ a k := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [← two_mul]
    exact alternating_tail_bounds_even ha hnonneg k m
  · subst hm
    have heven := alternating_tail_bounds_even ha hnonneg k m
    rw [Finset.sum_range_succ, neg_one_pow_two_mul, one_mul]
    refine ⟨by linarith [heven.1, hnonneg (k + 2 * m)], ?_⟩
    have hsplit : ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a (k + j) + a (k + 2 * m) =
        a k - ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a ((k + 1) + j) := by
      have hs0 : ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * a (k + j) =
          ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a (k + j) + a (k + 2 * m) := by
        rw [Finset.sum_range_succ, neg_one_pow_two_mul, one_mul]
      rw [← hs0, Finset.sum_range_succ']
      have hshift : ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ (j + 1) * a (k + (j + 1)) =
          -∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * a ((k + 1) + j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ', neg_one_mul, neg_mul, show k + (j + 1) = (k + 1) + j by omega]
      rw [hshift, pow_zero, one_mul, add_zero]
      ring
    have hinner := alternating_tail_bounds_even ha hnonneg (k + 1) m
    rw [hsplit]
    linarith [hinner.1]

/-- Classical Leibniz alternating series remainder bound for conditionally convergent series:
if `a` is antitone and non-negative and `∑_{i < n} (-1)^i a_i → S`, then for every `k : ℕ`,
`|S - ∑_{i ≤ k} (-1)^i a_i| ≤ a_{k + 1} ≤ a_k`. -/
theorem abs_limit_alternating_sub_sum_le {a : ℕ → ℝ} (ha : Antitone a)
    (hnonneg : ∀ i : ℕ, 0 ≤ a i) {S : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i) atTop (𝓝 S))
    (k : ℕ) :
    |S - ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i| ≤ a (k + 1) := by
  have hshift : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (k + 1 + N), (-1 : ℝ) ^ i * a i)
      atTop (𝓝 S) :=
    htend.comp ((tendsto_add_atTop_nat (k + 1)).congr fun N ↦ Nat.add_comm N (k + 1))
  have htail_tend : Tendsto (fun N : ℕ ↦
      (-1 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a ((k + 1) + j))
      atTop (𝓝 (S - ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i)) := by
    have hsub : Tendsto (fun N : ℕ ↦
        ∑ i ∈ Finset.range (k + 1 + N), (-1 : ℝ) ^ i * a i -
          ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i)
        atTop (𝓝 (S - ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i)) :=
      hshift.sub tendsto_const_nhds
    refine hsub.congr fun N ↦ ?_
    rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]
    ring
  have hbound : ∀ N : ℕ,
      |(-1 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a ((k + 1) + j)| ≤ a (k + 1) := by
    intro N
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb := alternating_tail_bounds ha hnonneg (k + 1) N
    rw [abs_of_nonneg hb.1]
    exact hb.2
  exact le_of_tendsto htail_tend.abs (Eventually.of_forall hbound)

/-- Classical Leibniz alternating series remainder bound for `tsum`: when `a` is antitone,
non-negative, and `fun i ↦ (-1)^i * a i` is summable, for every `k : ℕ`,
`|∑' i, (-1)^i * a i - ∑_{i ≤ k} (-1)^i * a i| ≤ a (k + 1)`. -/
theorem abs_tsum_alternating_sub_sum_le {a : ℕ → ℝ} (ha : Antitone a)
    (hnonneg : ∀ i : ℕ, 0 ≤ a i) (hsumm : Summable (fun i : ℕ ↦ (-1 : ℝ) ^ i * a i))
    (k : ℕ) :
    |(∑' i : ℕ, (-1 : ℝ) ^ i * a i) - ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * a i| ≤
      a (k + 1) :=
  abs_limit_alternating_sub_sum_le ha hnonneg hsumm.tendsto_sum_tsum_nat k

/-- Total approximation error bound for `partialAltApproxSum` against any alternating series
limit `S`: if `q i = toQ (num i) / toQ (den i)` is antitone and non-negative, the partial sums
of `(-1)^i q_i` converge to `S`, `|(appDiv (num k) (den k) l).toQ| + 2^l ≤ ε / 2`, and
`(k + 1) * 2^l ≤ ε / 2`, then `|toQ (partialAltApproxSum num den k l) - S| ≤ ε`. -/
theorem abs_partialAltApproxSum_sub_limit_le (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    {S : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)) atTop (𝓝 S))
    {k : ℕ} {l : ℤ} {ε : ℚ}
    (hstop : |AppRationals.toQ (AppDiv.appDiv (num k) (den k) l)| + (2 : ℚ) ^ l ≤ ε / 2)
    (hdiv_sum : (k + 1 : ℚ) * (2 : ℚ) ^ l ≤ ε / 2) :
    |(AppRationals.toQ (partialAltApproxSum num den k l) : ℝ) - S| ≤ (ε : ℝ) := by
  set q : ℕ → ℝ := fun i ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)
  have hdiv_err : ∀ i : ℕ,
      |(AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) : ℝ) - q i| ≤
        (((2 : ℚ) ^ l : ℚ) : ℝ) := by
    intro i
    have hq := AppRationals.aq_div (num i) (den i) l
    have hqr : ((|AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) -
        AppRationals.toQ (num i) / AppRationals.toQ (den i)| : ℚ) : ℝ) ≤
        (((2 : ℚ) ^ l : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [q] using hqr
  have hsum_err :
      |(AppRationals.toQ (partialAltApproxSum num den k l) : ℝ) -
          ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * q i| ≤
        (((k + 1 : ℚ) * (2 : ℚ) ^ l : ℚ) : ℝ) := by
    rw [toQ_partialAltApproxSum]
    push_cast
    rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ i * (AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) : ℝ) -
              (-1 : ℝ) ^ i * q i)|
        ≤ ∑ i ∈ Finset.range (k + 1),
            |(-1 : ℝ) ^ i * (AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) : ℝ) -
              (-1 : ℝ) ^ i * q i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (k + 1),
            |(AppRationals.toQ (AppDiv.appDiv (num i) (den i) l) : ℝ) - q i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (((2 : ℚ) ^ l : ℚ) : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hdiv_err i
      _ = ((k : ℝ) + 1) * (2 : ℝ) ^ l := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hqk_le : q k ≤ ((ε / 2 : ℚ) : ℝ) := by
    have hdivk := hdiv_err k
    have htri : q k ≤ |(AppRationals.toQ (AppDiv.appDiv (num k) (den k) l) : ℝ)| +
        |(AppRationals.toQ (AppDiv.appDiv (num k) (den k) l) : ℝ) - q k| := by
      calc q k ≤ |q k| := le_abs_self (q k)
        _ = |(AppRationals.toQ (AppDiv.appDiv (num k) (den k) l) : ℝ) -
              ((AppRationals.toQ (AppDiv.appDiv (num k) (den k) l) : ℝ) - q k)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hstopr : |(AppRationals.toQ (AppDiv.appDiv (num k) (den k) l) : ℝ)| +
        (((2 : ℚ) ^ l : ℚ) : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by exact_mod_cast hstop
    linarith [htri, hdivk, hstopr]
  have htail : |∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * q i - S| ≤ q (k + 1) := by
    rw [abs_sub_comm]
    exact abs_limit_alternating_sub_sum_le ha hnonneg htend k
  have hqk1_le : q (k + 1) ≤ q k := ha (Nat.le_succ k)
  have hdiv_sum_r : (((k + 1 : ℚ) * (2 : ℚ) ^ l : ℚ) : ℝ) ≤ ((ε / 2 : ℚ) : ℝ) := by
    exact_mod_cast hdiv_sum
  have hhalf : ((ε / 2 : ℚ) : ℝ) + ((ε / 2 : ℚ) : ℝ) = (ε : ℝ) := by
    push_cast
    ring
  have hadd_le : (((k + 1 : ℚ) * (2 : ℚ) ^ l : ℚ) : ℝ) + q (k + 1) ≤
      ((ε / 2 : ℚ) : ℝ) + ((ε / 2 : ℚ) : ℝ) :=
    add_le_add hdiv_sum_r (le_trans hqk1_le hqk_le)
  calc |(AppRationals.toQ (partialAltApproxSum num den k l) : ℝ) - S|
      ≤ |(AppRationals.toQ (partialAltApproxSum num den k l) : ℝ) -
            ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * q i| +
          |∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * q i - S| := abs_sub_le _ _ _
    _ ≤ (((k + 1 : ℚ) * (2 : ℚ) ^ l : ℚ) : ℝ) + q (k + 1) := add_le_add hsum_err htail
    _ ≤ ((ε / 2 : ℚ) : ℝ) + ((ε / 2 : ℚ) : ℝ) := hadd_le
    _ = (ε : ℝ) := hhalf

/-- Total approximation error bound for `partialAltApproxSum` against an unconditionally summable
infinite alternating sum `∑' i, (-1)^i * (toQ (num i) / toQ (den i))`. -/
theorem abs_partialAltApproxSum_sub_tsum_le (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (hsumm : Summable (fun i : ℕ ↦
      (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    {k : ℕ} {l : ℤ} {ε : ℚ}
    (hstop : |AppRationals.toQ (AppDiv.appDiv (num k) (den k) l)| + (2 : ℚ) ^ l ≤ ε / 2)
    (hdiv_sum : (k + 1 : ℚ) * (2 : ℚ) ^ l ≤ ε / 2) :
    |(AppRationals.toQ (partialAltApproxSum num den k l) : ℝ) -
        ∑' i : ℕ, (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)| ≤
      (ε : ℝ) :=
  abs_partialAltApproxSum_sub_limit_le num den ha hnonneg hsumm.tendsto_sum_tsum_nat hstop hdiv_sum

/-- Power-of-2 specialization of `abs_partialAltApproxSum_sub_tsum_le`: taking
`l = qdlog2 ε - (k + 1 : ℤ)` automatically bounds `(k + 1) * 2 ^ l ≤ ε / 2` via
`mul_two_zpow_stopping_le`. -/
theorem abs_partialAltApproxSum_sub_tsum_le_pow2 (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (hsumm : Summable (fun i : ℕ ↦
      (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    {k : ℕ} {ε : ℚ} (hε : 0 < ε)
    (hstop : |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| +
      (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2) :
    |(AppRationals.toQ (partialAltApproxSum num den k (qdlog2 ε - (k + 1 : ℤ))) : ℝ) -
        ∑' i : ℕ, (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)| ≤
      (ε : ℝ) :=
  abs_partialAltApproxSum_sub_tsum_le num den ha hnonneg hsumm hstop (mul_two_zpow_stopping_le hε k)

/-- Indexed stream `(i, num i, den i)` paired for linear alternating-series termination search. -/
@[expose, reducible] def altTermStream (num den : Stream AQ) : Stream (ℕ × AQ × AQ) :=
  fun i ↦ (i, num i, den i)

/-- Head stopping predicate for power-of-2 approximate-division alternating sums on an indexed
stream `s`: checks whether `(k, n_k, d_k) := s.head` satisfies
`|toQ (appDiv n_k d_k (qdlog2 ε - (k + 1)))| + 2 ^ (qdlog2 ε - (k + 1)) ≤ ε / 2`. -/
@[expose, reducible] def stopHeadPred (ε : ℚ) (s : Stream (ℕ × AQ × AQ)) : Prop :=
  let t := s.head
  |AppRationals.toQ (AppDiv.appDiv t.2.1 t.2.2 (qdlog2 ε - (t.1 + 1 : ℤ)))| +
    (2 : ℚ) ^ (qdlog2 ε - (t.1 + 1 : ℤ)) ≤ ε / 2

private theorem stopHeadPred_nthTail_eq (num den : Stream AQ) (ε : ℚ) (k : ℕ) :
    stopHeadPred ε (Stream.nthTail k (altTermStream num den)) =
      (|AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| +
        (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2) := by
  simp [stopHeadPred, altTermStream]

/-- Lazy termination witness for `altTermStream num den` under `stopHeadPred ε`, padded with
`pad` extra `LazyExists.lazyFurther` thunks via `lazyExistsInc`. -/
theorem lazyExists_stopping_pow2_padded (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) (pad : ℕ) :
    LazyExists (stopHeadPred ε) (altTermStream num den) := by
  obtain ⟨k, hpad, hk⟩ := exists_stopping_pow2_ge num den htend hε pad
  refine lazyExistsInc pad (altTermStream num den) ?_
  refine lazyExistsInc (k - pad) (Stream.nthTail pad (altTermStream num den)) ?_
  refine LazyExists.lazyHere ?_
  have htail : Stream.nthTail (k - pad) (Stream.nthTail pad (altTermStream num den)) =
      Stream.nthTail k (altTermStream num den) := by
    refine funext fun i ↦ ?_
    simp only [Stream.nthTail_apply]
    rw [Nat.add_assoc, Nat.sub_add_cancel hpad]
  rw [htail, stopHeadPred_nthTail_eq]
  exact hk

/-- Lazy termination witness for `altTermStream num den` under `stopHeadPred ε`. -/
theorem lazyExists_stopping_pow2 (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) :
    LazyExists (stopHeadPred ε) (altTermStream num den) :=
  lazyExists_stopping_pow2_padded num den htend hε 0

/-- Stream linear-search termination witness for `altTermStream num den` under `stopHeadPred ε`,
obtained from `lazyExists_stopping_pow2` via `lazyExists_iff_streamExists`. -/
theorem streamExists_stopping_pow2 (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) :
    StreamExists (stopHeadPred ε) (altTermStream num den) :=
  (lazyExists_iff_streamExists (stopHeadPred ε) (altTermStream num den)).mp
    (lazyExists_stopping_pow2 num den htend hε)

private noncomputable def altStopIndex (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) : ℕ :=
  (constructiveIndefiniteDescriptionNat
    (fun k : ℕ ↦ stopHeadPred ε (Stream.nthTail k (altTermStream num den)))
    ((streamExists_nthTail (altTermStream num den)).mp
      (streamExists_stopping_pow2 num den htend hε))).1

private theorem altStopIndex_spec (num den : Stream AQ)
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {ε : ℚ} (hε : 0 < ε) :
    let k := altStopIndex num den htend hε
    |AppRationals.toQ (AppDiv.appDiv (num k) (den k) (qdlog2 ε - (k + 1 : ℤ)))| +
      (2 : ℚ) ^ (qdlog2 ε - (k + 1 : ℤ)) ≤ ε / 2 := by
  have hspec := constructiveIndefiniteDescriptionNat_spec
    (fun k : ℕ ↦ stopHeadPred ε (Stream.nthTail k (altTermStream num den)))
    ((streamExists_nthTail (altTermStream num den)).mp
      (streamExists_stopping_pow2 num den htend hε))
  simpa [altStopIndex, stopHeadPred, altTermStream] using hspec

private theorem alternating_series_converges {a : ℕ → ℝ} (ha : Antitone a)
    (hnonneg : ∀ i : ℕ, 0 ≤ a i) (htend : Tendsto a atTop (𝓝 0)) :
    ∃ S : ℝ, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i) atTop (𝓝 S) := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i
  have hdiff_le : ∀ {p q : ℕ}, p ≤ q → |s q - s p| ≤ a p := by
    intro p q hpq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have hsum : s (p + d) - s p =
        (-1 : ℝ) ^ p * ∑ j ∈ Finset.range d, (-1 : ℝ) ^ j * a (p + j) := by
      dsimp [s]
      rw [Finset.sum_range_add, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_assoc]
    rw [hsum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hb := alternating_tail_bounds ha hnonneg p d
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hcauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_abs_sub_le_of_tendsto_zero htend (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have h1 : |s m - s n| ≤ a m := by
        rw [abs_sub_comm]
        exact hdiff_le hmn
      have h2 : a m ≤ ε / 2 := by
        simpa [abs_of_nonneg (hnonneg m)] using hN m hm
      linarith
    · have h1 : |s m - s n| ≤ a n := hdiff_le hnm
      have h2 : a n ≤ ε / 2 := by
        simpa [abs_of_nonneg (hnonneg n)] using hN n hn
      linarith
  exact cauchySeq_tendsto_of_complete hcauchy

private noncomputable def infiniteAlternatingSumRaw (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0)) :
    BallCompletionRaw AQ where
  approx ε :=
    if hε : 0 < ε then
      let k := altStopIndex num den htend (half_pos hε)
      partialAltApproxSum num den k (qdlog2 (ε / 2) - (k + 1 : ℤ))
    else 0
  cauchy {ε₁ ε₂} h₁ h₂ := by
    have htend' : Tendsto (fun i : ℕ ↦
        (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_div] using htend
    obtain ⟨S, hS⟩ := alternating_series_converges ha hnonneg htend'
    rw [ball_appRationals_iff]
    set k₁ := altStopIndex num den htend (half_pos h₁)
    set k₂ := altStopIndex num den htend (half_pos h₂)
    have hstop₁ := altStopIndex_spec num den htend (half_pos h₁)
    have hstop₂ := altStopIndex_spec num den htend (half_pos h₂)
    have herr₁ := abs_partialAltApproxSum_sub_limit_le num den ha hnonneg hS
      hstop₁ (mul_two_zpow_stopping_le (half_pos h₁) k₁)
    have herr₂ := abs_partialAltApproxSum_sub_limit_le num den ha hnonneg hS
      hstop₂ (mul_two_zpow_stopping_le (half_pos h₂) k₂)
    have hdiff : |(AppRationals.toQ (partialAltApproxSum num den k₁
        (qdlog2 (ε₁ / 2) - (k₁ + 1 : ℤ))) : ℝ) -
        (AppRationals.toQ (partialAltApproxSum num den k₂
          (qdlog2 (ε₂ / 2) - (k₂ + 1 : ℤ))) : ℝ)| ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
      calc _ ≤ |(AppRationals.toQ (partialAltApproxSum num den k₁
                (qdlog2 (ε₁ / 2) - (k₁ + 1 : ℤ))) : ℝ) - S| +
              |S - (AppRationals.toQ (partialAltApproxSum num den k₂
                (qdlog2 (ε₂ / 2) - (k₂ + 1 : ℤ))) : ℝ)| := abs_sub_le _ _ _
        _ = _ + |(AppRationals.toQ (partialAltApproxSum num den k₂
                (qdlog2 (ε₂ / 2) - (k₂ + 1 : ℤ))) : ℝ) - S| := by rw [abs_sub_comm S]
        _ ≤ ((ε₁ / 2 : ℚ) : ℝ) + ((ε₂ / 2 : ℚ) : ℝ) := add_le_add herr₁ herr₂
        _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
            push_cast
            have h1r : (0 : ℝ) < (ε₁ : ℝ) := by exact_mod_cast h₁
            have h2r : (0 : ℝ) < (ε₂ : ℝ) := by exact_mod_cast h₂
            linarith
    have hq : |AppRationals.toQ (partialAltApproxSum num den k₁ (qdlog2 (ε₁ / 2) - (k₁ + 1 : ℤ))) -
        AppRationals.toQ (partialAltApproxSum num den k₂ (qdlog2 (ε₂ / 2) - (k₂ + 1 : ℤ)))| ≤
        ε₁ + ε₂ := by exact_mod_cast hdiff
    simpa [h₁, h₂, k₁, k₂] using hq

/-- Constructive infinite alternating sum `infiniteAlternatingSum num den ... : CReal AQ`,
lifting `partialAltApproxSum` via `StreamExists`/`LazyExists` linear search for the power-of-2
stopping index. -/
noncomputable def infiniteAlternatingSum (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0)) :
    CReal AQ :=
  BallCompletion.mk (infiniteAlternatingSumRaw num den ha hnonneg htend)

/-- Real realization of `infiniteAlternatingSum` is the limit of the alternating partial sums. -/
theorem toReal_infiniteAlternatingSum (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
      atTop (𝓝 (toReal (infiniteAlternatingSum num den ha hnonneg htend))) := by
  have htend' : Tendsto (fun i : ℕ ↦
      (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)) atTop (𝓝 0) := by
    simpa only [Rat.cast_div] using htend
  obtain ⟨S, hS⟩ := alternating_series_converges ha hnonneg htend'
  have hEq : toReal (infiniteAlternatingSum num den ha hnonneg htend) = S := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (abs_nonneg _)
    obtain ⟨ε, hεpos, hεlt⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by linarith)
    have hεq : (0 : ℚ) < ε := by exact_mod_cast hεpos
    let f := infiniteAlternatingSumRaw num den ha hnonneg htend
    have h1 := abs_toReal_sub_toQ_le (x := BallCompletion.mk f) (f := f) rfl hεq
    set k := altStopIndex num den htend (half_pos hεq)
    have hstop := altStopIndex_spec num den htend (half_pos hεq)
    have h2 := abs_partialAltApproxSum_sub_limit_le num den ha hnonneg hS
      hstop (mul_two_zpow_stopping_le (half_pos hεq) k)
    have hf_eq :
        f.approx ε = partialAltApproxSum num den k (qdlog2 (ε / 2) - (k + 1 : ℤ)) := by
      simp [f, infiniteAlternatingSumRaw, hεq, k]
    rw [hf_eq] at h1
    calc |toReal (infiniteAlternatingSum num den ha hnonneg htend) - S|
        ≤ |toReal (BallCompletion.mk f) -
            (AppRationals.toQ (partialAltApproxSum num den k
              (qdlog2 (ε / 2) - (k + 1 : ℤ))) : ℝ)| +
            |(AppRationals.toQ (partialAltApproxSum num den k
              (qdlog2 (ε / 2) - (k + 1 : ℤ))) : ℝ) - S| := abs_sub_le _ _ _
      _ ≤ (ε : ℝ) + ((ε / 2 : ℚ) : ℝ) := add_le_add h1 h2
      _ ≤ 0 + δ := by
          push_cast
          linarith
  rwa [hEq]

/-- Real realization of `infiniteAlternatingSum` equals any given alternating limit `S`. -/
theorem toReal_infiniteAlternatingSum_eq (num den : Stream AQ)
    (ha : Antitone (fun i : ℕ ↦ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)))
    (hnonneg : ∀ i : ℕ, 0 ≤ (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ))
    (htend : Tendsto (fun i : ℕ ↦
      ((AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℚ) : ℝ)) atTop (𝓝 0))
    {S : ℝ}
    (htend_sum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n,
      (-1 : ℝ) ^ i * (AppRationals.toQ (num i) / AppRationals.toQ (den i) : ℝ)) atTop (𝓝 S)) :
    toReal (infiniteAlternatingSum num den ha hnonneg htend) = S :=
  tendsto_nhds_unique (toReal_infiniteAlternatingSum num den ha hnonneg htend) htend_sum

end AlternatingSeries

end Papers.arxiv_1106_3448
