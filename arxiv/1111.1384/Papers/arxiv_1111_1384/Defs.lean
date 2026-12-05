module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for Multiple Rearrangements and Iterated Integrals

Core definitions and API under standard Lean axioms for Grahl and Nevo, *On Riemann's Theorem
About Conditionally Convergent Series* (`arXiv:1111.1384v1`). Because Mathlib's `HasSum`/`Summable`
capture unordered convergence, we formalize ordered partial sums, sequential and extended `EReal`
series convergence, conditional convergence, conditional convergability, rearrangements, `n`-fold
iterated series, permuted iterated improper integrals, compact exhaustions, and `pairedAltHarmonic`.

## Main declarations

* `seqPartialSum`, `HasSeqSum`, `IsSeqSummable`, `IsSeqAbsSummable`, `HasExtendedSeqSum`: ordered
  partial sums and sequential / extended series convergence.
* `IsConditionallyConvergent`, `posTerms`, `negTerms`, `IsConditionallyConvergable`: conditional
  convergence, positive/negative projections, conditional convergability, and `Nat.nth` subseries.
* `IsRearrangement`, `rearrangementSumSet`: index rearrangements and rearrangement sum sets.
* `HasIteratedSeriesSum`, `HasPartialIteratedSeriesSum`, `hasIteratedSeriesSum_of_forall_partial`:
  `n`-fold iterated series, outer finite partial sums, uniqueness, and limit bridge lemma.
* `positiveOrthant`, `unitHalfOpenCube`, `unitClosedCube`, `HasImproperIntegralIci`,
  `HasIteratedImproperIntegralIci`, `HasIteratedImproperIntegral`, `HasImproperIntegralIoc`,
  `HasIteratedImproperIntegralIoc`, `HasIteratedImproperIntegralUnitCube`, `IsCompactExhaustion`,
  `ExistsExtendedImproperIntegralOnOrthant`: Euclidean domains and iterated / extended integrals.
* `pairedAltHarmonic`, `isConditionallyConvergent_pairedAltHarmonic`,
  `isConditionallyConvergable_pairedAltHarmonic`: canonical non-vacuity benchmark witness.

## Source correspondence

* Section 1 (`main.tex`, lines 220–283): `rearrangementSumSet`, `IsRearrangement`,
  `HasIteratedSeriesSum`, and `HasPartialIteratedSeriesSum` (using `0`-based `ℕ` via `m ↦ m + 1`).
* Section 1 (`main.tex`, lines 291–382, Footnote 1): `[0, ∞)^n`, `(0, 1]^n`, `[0, 1]^n`, permuted
  iterated improper integrals, and extended improper integrals via compact exhaustions.
* Section 2 (`main.tex`, lines 386–423, Equation (2.1), Footnote 2): `IsConditionallyConvergent`,
  `IsConditionallyConvergable`, and increasing-index subseries via `Nat.nth`.

## Formalization Notes

None in the definitions formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Sequential series and extended sequential convergence -/

/-- The `k`-th ordered partial sum `∑ i ∈ Finset.range k, a i` of a sequence `a : ℕ → X`. -/
def seqPartialSum {X : Type*} [AddCommMonoid X] (a : ℕ → X) (k : ℕ) : X :=
  ∑ i ∈ Finset.range k, a i
/-- Unfolding lemma for `seqPartialSum`. -/
theorem seqPartialSum_def {X : Type*} [AddCommMonoid X] (a : ℕ → X) (k : ℕ) :
    seqPartialSum a k = ∑ i ∈ Finset.range k, a i := rfl
/-- The zeroth ordered partial sum is zero. -/
@[simp, grind =]
theorem seqPartialSum_zero {X : Type*} [AddCommMonoid X] (a : ℕ → X) : seqPartialSum a 0 = 0 :=
  Finset.sum_range_zero a

/-- Recurrence step for `seqPartialSum` at `k + 1`. -/
theorem seqPartialSum_succ {X : Type*} [AddCommMonoid X] (a : ℕ → X) (k : ℕ) :
    seqPartialSum a (k + 1) = seqPartialSum a k + a k := Finset.sum_range_succ a k

/-- Linearity of `seqPartialSum` under pointwise addition. -/
theorem seqPartialSum_add {X : Type*} [AddCommMonoid X] (a b : ℕ → X) (k : ℕ) :
    seqPartialSum (fun m ↦ a m + b m) k = seqPartialSum a k + seqPartialSum b k :=
  Finset.sum_add_distrib

/-- Linearity of `seqPartialSum` under pointwise subtraction. -/
theorem seqPartialSum_sub {X : Type*} [AddCommGroup X] (a b : ℕ → X) (k : ℕ) :
    seqPartialSum (fun m ↦ a m - b m) k = seqPartialSum a k - seqPartialSum b k :=
  Finset.sum_sub_distrib a b

/-- Linearity of `seqPartialSum` under pointwise negation. -/
theorem seqPartialSum_neg {X : Type*} [AddCommGroup X] (a : ℕ → X) (k : ℕ) :
    seqPartialSum (fun m ↦ -a m) k = -seqPartialSum a k := by simp [seqPartialSum]

/-- Compatibility of `seqPartialSum` with scalar multiplication. -/
theorem seqPartialSum_smul {R X : Type*} [AddCommMonoid X] [DistribSMul R X]
    (c : R) (a : ℕ → X) (k : ℕ) :
    seqPartialSum (fun m ↦ c • a m) k = c • seqPartialSum a k :=
  (Finset.smul_sum (s := Finset.range k) (f := a) (r := c)).symm

/-- If all terms of `a` are nonnegative, then `seqPartialSum a` is monotone. -/
theorem monotone_seqPartialSum_of_nonneg {X : Type*} [AddCommMonoid X] [PartialOrder X]
    [IsOrderedAddMonoid X] {a : ℕ → X} (ha : ∀ m, 0 ≤ a m) : Monotone (seqPartialSum a) :=
  monotone_nat_of_le_succ fun k ↦ by rw [seqPartialSum_succ]; exact le_add_of_nonneg_right (ha k)

/-- Ordered sequential convergence of `∑_{m=0}^∞ a m` to `s : X` via `seqPartialSum a`. -/
def HasSeqSum {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) (s : X) : Prop :=
  Filter.Tendsto (seqPartialSum a) Filter.atTop (nhds s)
/-- Unfolding lemma for `HasSeqSum`. -/
theorem hasSeqSum_def {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) (s : X) :
    HasSeqSum a s = Filter.Tendsto (seqPartialSum a) Filter.atTop (nhds s) := rfl
/-- Characterization of `HasSeqSum` as convergence of `seqPartialSum`. -/
@[simp, grind =]
theorem hasSeqSum_iff {X : Type*} [AddCommMonoid X] [TopologicalSpace X] {a : ℕ → X} {s : X} :
    HasSeqSum a s ↔ Filter.Tendsto (seqPartialSum a) Filter.atTop (nhds s) := Iff.rfl

/-- Uniqueness of sequential series sums in Hausdorff spaces. -/
theorem HasSeqSum.unique {X : Type*} [AddCommMonoid X] [TopologicalSpace X] [T2Space X]
    {a : ℕ → X} {s₁ s₂ : X} (h₁ : HasSeqSum a s₁) (h₂ : HasSeqSum a s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Unordered summability `HasSum a s` implies ordered sequential convergence `HasSeqSum a s`. -/
theorem HasSeqSum.of_hasSum {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a : ℕ → X} {s : X} (h : HasSum a s) : HasSeqSum a s := h.tendsto_sum_nat

/-- Pointwise sum of two sequentially convergent series. -/
theorem HasSeqSum.add {X : Type*} [AddCommMonoid X] [TopologicalSpace X] [ContinuousAdd X]
    {a b : ℕ → X} {sa sb : X} (ha : HasSeqSum a sa) (hb : HasSeqSum b sb) :
    HasSeqSum (fun m ↦ a m + b m) (sa + sb) :=
  (Filter.Tendsto.add ha hb).congr fun k ↦ (seqPartialSum_add a b k).symm

/-- Pointwise difference of two sequentially convergent series. -/
theorem HasSeqSum.sub {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {a b : ℕ → X} {sa sb : X} (ha : HasSeqSum a sa) (hb : HasSeqSum b sb) :
    HasSeqSum (fun m ↦ a m - b m) (sa - sb) :=
  (Filter.Tendsto.sub ha hb).congr fun k ↦ (seqPartialSum_sub a b k).symm

/-- Pointwise negation of a sequentially convergent series. -/
theorem HasSeqSum.neg {X : Type*} [AddCommGroup X] [TopologicalSpace X] [ContinuousNeg X]
    {a : ℕ → X} {s : X} (ha : HasSeqSum a s) : HasSeqSum (fun m ↦ -a m) (-s) :=
  (Filter.Tendsto.neg ha).congr fun k ↦ (seqPartialSum_neg a k).symm

/-- Constant scalar multiple of a sequentially convergent series. -/
theorem HasSeqSum.const_smul {R X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    [DistribSMul R X] [ContinuousConstSMul R X] {a : ℕ → X} {s : X} (c : R) (ha : HasSeqSum a s) :
    HasSeqSum (fun m ↦ c • a m) (c • s) :=
  (Filter.Tendsto.const_smul ha c).congr fun k ↦ (seqPartialSum_smul c a k).symm

/-- The terms of a sequentially convergent series in a topological additive group tend to `0`. -/
theorem HasSeqSum.tendsto_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {a : ℕ → X} {s : X} (ha : HasSeqSum a s) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have h1 := ha.comp (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_apply, seqPartialSum_succ, add_sub_cancel_left, sub_self] using
    Filter.Tendsto.sub h1 ha

/-- A sequence `a : ℕ → X` is sequentially summable if its ordered partial sums converge. -/
def IsSeqSummable {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) : Prop :=
  ∃ s : X, HasSeqSum a s
/-- Unfolding lemma for `IsSeqSummable`. -/
theorem isSeqSummable_def {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) :
    IsSeqSummable a = ∃ s : X, HasSeqSum a s := rfl
/-- Characterization of `IsSeqSummable` via existence of a sequential sum. -/
@[simp, grind =]
theorem isSeqSummable_iff {X : Type*} [AddCommMonoid X] [TopologicalSpace X] {a : ℕ → X} :
    IsSeqSummable a ↔ ∃ s : X, HasSeqSum a s := Iff.rfl

/-- A series with sequential sum `s` is sequentially summable. -/
theorem HasSeqSum.isSeqSummable {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a : ℕ → X} {s : X} (h : HasSeqSum a s) : IsSeqSummable a := ⟨s, h⟩

/-- Unordered summability implies sequential summability. -/
theorem IsSeqSummable.of_summable {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a : ℕ → X} (h : Summable a) : IsSeqSummable a := ⟨_, HasSeqSum.of_hasSum h.hasSum⟩

/-- The terms of a sequentially summable series in a topological additive group tend to `0`. -/
theorem IsSeqSummable.tendsto_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] {a : ℕ → X} (h : IsSeqSummable a) :
    Filter.Tendsto a Filter.atTop (nhds 0) := let ⟨_, hs⟩ := h; hs.tendsto_zero

/-- Absolute sequential summability of `a : ℕ → X`, defined via norms `fun m ↦ ‖a m‖`. -/
def IsSeqAbsSummable {X : Type*} [SeminormedAddCommGroup X] (a : ℕ → X) : Prop :=
  IsSeqSummable fun m ↦ ‖a m‖
/-- Unfolding lemma for `IsSeqAbsSummable`. -/
theorem isSeqAbsSummable_def {X : Type*} [SeminormedAddCommGroup X] (a : ℕ → X) :
    IsSeqAbsSummable a = IsSeqSummable fun m ↦ ‖a m‖ := rfl
/-- Characterization of `IsSeqAbsSummable` via `IsSeqSummable` of norms. -/
@[simp, grind =]
theorem isSeqAbsSummable_iff {X : Type*} [SeminormedAddCommGroup X] {a : ℕ → X} :
    IsSeqAbsSummable a ↔ IsSeqSummable fun m ↦ ‖a m‖ := Iff.rfl

/-- Sequential absolute summability is equivalent to unordered `Summable (fun m ↦ ‖a m‖)`. -/
theorem isSeqAbsSummable_iff_summable_norm {X : Type*} [SeminormedAddCommGroup X] {a : ℕ → X} :
    IsSeqAbsSummable a ↔ Summable fun m ↦ ‖a m‖ :=
  ⟨fun ⟨_, hs⟩ ↦ (summable_iff_not_tendsto_nat_atTop_of_nonneg fun m ↦ norm_nonneg (a m)).mpr
    (not_tendsto_atTop_of_tendsto_nhds hs), fun h ↦ IsSeqSummable.of_summable h⟩

/-- In a complete seminormed group, sequential absolute summability implies `Summable a`. -/
theorem IsSeqAbsSummable.summable {X : Type*} [SeminormedAddCommGroup X] [CompleteSpace X]
    {a : ℕ → X} (h : IsSeqAbsSummable a) : Summable a :=
  (isSeqAbsSummable_iff_summable_norm.mp h).of_norm

/-- In a complete seminormed group, sequential absolute summability implies `IsSeqSummable a`. -/
theorem IsSeqAbsSummable.isSeqSummable {X : Type*} [SeminormedAddCommGroup X] [CompleteSpace X]
    {a : ℕ → X} (h : IsSeqAbsSummable a) : IsSeqSummable a := IsSeqSummable.of_summable h.summable

/-- Extended sequential convergence of `∑_{m=0}^∞ a m` to `s : EReal`, allowing `⊤` and `⊥`. -/
def HasExtendedSeqSum (a : ℕ → ℝ) (s : EReal) : Prop :=
  Filter.Tendsto (fun k : ℕ ↦ (↑(seqPartialSum a k) : EReal)) Filter.atTop (nhds s)
/-- Unfolding lemma for `HasExtendedSeqSum`. -/
theorem hasExtendedSeqSum_def (a : ℕ → ℝ) (s : EReal) : HasExtendedSeqSum a s =
    Filter.Tendsto (fun k : ℕ ↦ (↑(seqPartialSum a k) : EReal)) Filter.atTop (nhds s) := rfl
/-- Characterization of `HasExtendedSeqSum` as convergence in `EReal` of coerced partial sums. -/
@[simp, grind =]
theorem hasExtendedSeqSum_iff {a : ℕ → ℝ} {s : EReal} : HasExtendedSeqSum a s ↔
    Filter.Tendsto (fun k : ℕ ↦ (↑(seqPartialSum a k) : EReal)) Filter.atTop (nhds s) := Iff.rfl

/-- Uniqueness of extended sequential sums in `EReal`. -/
theorem HasExtendedSeqSum.unique {a : ℕ → ℝ} {s₁ s₂ : EReal}
    (h₁ : HasExtendedSeqSum a s₁) (h₂ : HasExtendedSeqSum a s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Extended sequential convergence to `(r : EReal)` is equivalent to `HasSeqSum a r`. -/
@[simp high]
theorem hasExtendedSeqSum_coe_iff {a : ℕ → ℝ} {r : ℝ} :
    HasExtendedSeqSum a (r : EReal) ↔ HasSeqSum a r := by
  rw [hasExtendedSeqSum_iff, hasSeqSum_iff]; exact EReal.tendsto_coe

/-- Extended convergence to `⊤` is equivalent to divergence of partial sums to `Filter.atTop`. -/
@[simp high]
theorem hasExtendedSeqSum_top_iff {a : ℕ → ℝ} :
    HasExtendedSeqSum a ⊤ ↔ Filter.Tendsto (seqPartialSum a) Filter.atTop Filter.atTop := by
  rw [hasExtendedSeqSum_iff]; exact EReal.tendsto_coe_nhds_top_iff

/-- Extended convergence to `⊥` is equivalent to divergence of partial sums to `Filter.atBot`. -/
@[simp high]
theorem hasExtendedSeqSum_bot_iff {a : ℕ → ℝ} :
    HasExtendedSeqSum a ⊥ ↔ Filter.Tendsto (seqPartialSum a) Filter.atTop Filter.atBot := by
  rw [hasExtendedSeqSum_iff]; exact EReal.tendsto_coe_nhds_bot_iff

/-- Negating the terms of a real series negates its extended sequential sum in `EReal`. -/
theorem HasExtendedSeqSum.neg {a : ℕ → ℝ} {s : EReal} (h : HasExtendedSeqSum a s) :
    HasExtendedSeqSum (fun m ↦ -a m) (-s) := by
  rw [hasExtendedSeqSum_iff] at h ⊢
  exact ((continuous_neg.tendsto s).comp h).congr fun k ↦ by simp [seqPartialSum_neg]

/-! ### 2. Conditional convergence and conditional convergability -/

/-- A real series is conditionally convergent if sequentially summable but not absolutely
sequentially summable. -/
def IsConditionallyConvergent (a : ℕ → ℝ) : Prop := IsSeqSummable a ∧ ¬ IsSeqAbsSummable a
/-- Unfolding lemma for `IsConditionallyConvergent`. -/
theorem isConditionallyConvergent_def (a : ℕ → ℝ) :
    IsConditionallyConvergent a = (IsSeqSummable a ∧ ¬ IsSeqAbsSummable a) := rfl
/-- Characterization of `IsConditionallyConvergent`. -/
@[simp, grind =]
theorem isConditionallyConvergent_iff {a : ℕ → ℝ} :
    IsConditionallyConvergent a ↔ IsSeqSummable a ∧ ¬ IsSeqAbsSummable a := Iff.rfl

/-- Projection retaining strictly positive terms of `a : ℕ → ℝ` and zeroing nonpositive terms. -/
def posTerms (a : ℕ → ℝ) (m : ℕ) : ℝ := if 0 < a m then a m else 0
/-- Unfolding lemma for `posTerms`. -/
theorem posTerms_def (a : ℕ → ℝ) (m : ℕ) : posTerms a m = if 0 < a m then a m else 0 := rfl

/-- Projection retaining strictly negative terms of `a : ℕ → ℝ` and zeroing nonnegative terms. -/
def negTerms (a : ℕ → ℝ) (m : ℕ) : ℝ := if a m < 0 then a m else 0
/-- Unfolding lemma for `negTerms`. -/
theorem negTerms_def (a : ℕ → ℝ) (m : ℕ) : negTerms a m = if a m < 0 then a m else 0 := rfl

/-- Every term of `posTerms a` is nonnegative. -/
@[simp]
theorem posTerms_nonneg (a : ℕ → ℝ) (m : ℕ) : 0 ≤ posTerms a m := by
  rw [posTerms_def]; split_ifs with h; exacts [h.le, le_rfl]

/-- Every term of `negTerms a` is nonpositive. -/
@[simp]
theorem negTerms_nonpos (a : ℕ → ℝ) (m : ℕ) : negTerms a m ≤ 0 := by
  rw [negTerms_def]; split_ifs with h; exacts [h.le, le_rfl]

/-- `posTerms a m` agrees with `max (a m) 0`. -/
theorem posTerms_eq_max (a : ℕ → ℝ) (m : ℕ) : posTerms a m = max (a m) 0 := by
  rw [posTerms_def]; split_ifs with h
  exacts [(max_eq_left h.le).symm, (max_eq_right (not_lt.mp h)).symm]

/-- `negTerms a m` agrees with `min (a m) 0`. -/
theorem negTerms_eq_min (a : ℕ → ℝ) (m : ℕ) : negTerms a m = min (a m) 0 := by
  rw [negTerms_def]; split_ifs with h
  exacts [(min_eq_left h.le).symm, (min_eq_right (not_lt.mp h)).symm]

/-- Decomposition `posTerms a m + negTerms a m = a m`. -/
@[simp]
theorem posTerms_add_negTerms (a : ℕ → ℝ) (m : ℕ) : posTerms a m + negTerms a m = a m := by
  rw [posTerms_eq_max, negTerms_eq_min, max_add_min, add_zero]

/-- Decomposition `posTerms a m - negTerms a m = |a m|`. -/
@[simp]
theorem posTerms_sub_negTerms (a : ℕ → ℝ) (m : ℕ) : posTerms a m - negTerms a m = |a m| := by
  rw [posTerms_def, negTerms_def]
  rcases lt_trichotomy (a m) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg]; split_ifs <;> linarith
  · simp [hzero]
  · rw [abs_of_pos hpos]; split_ifs <;> linarith

/-- Positive terms of `-a` equal the negated negative terms of `a`. -/
@[simp]
theorem posTerms_neg (a : ℕ → ℝ) (m : ℕ) : posTerms (fun k ↦ -a k) m = -negTerms a m := by
  rw [posTerms_def, negTerms_def]; split_ifs <;> linarith

/-- Negative terms of `-a` equal the negated positive terms of `a`. -/
@[simp]
theorem negTerms_neg (a : ℕ → ℝ) (m : ℕ) : negTerms (fun k ↦ -a k) m = -posTerms a m := by
  rw [negTerms_def, posTerms_def]; split_ifs <;> linarith

/-- A real series is conditionally convergable if its terms tend to `0`, its positive terms diverge
to `⊤`, and its negative terms diverge to `⊥`. -/
def IsConditionallyConvergable (a : ℕ → ℝ) : Prop :=
  Filter.Tendsto a Filter.atTop (nhds 0) ∧
    HasExtendedSeqSum (posTerms a) ⊤ ∧ HasExtendedSeqSum (negTerms a) ⊥
/-- Unfolding lemma for `IsConditionallyConvergable`. -/
theorem isConditionallyConvergable_def (a : ℕ → ℝ) :
    IsConditionallyConvergable a = (Filter.Tendsto a Filter.atTop (nhds 0) ∧
      HasExtendedSeqSum (posTerms a) ⊤ ∧ HasExtendedSeqSum (negTerms a) ⊥) := rfl
/-- Characterization of `IsConditionallyConvergable`. -/
@[simp, grind =]
theorem isConditionallyConvergable_iff {a : ℕ → ℝ} :
    IsConditionallyConvergable a ↔ Filter.Tendsto a Filter.atTop (nhds 0) ∧
      HasExtendedSeqSum (posTerms a) ⊤ ∧ HasExtendedSeqSum (negTerms a) ⊥ := Iff.rfl

/-- Conditional convergability is preserved under pointwise negation. -/
theorem IsConditionallyConvergable.neg {a : ℕ → ℝ} (h : IsConditionallyConvergable a) :
    IsConditionallyConvergable (fun m ↦ -a m) := by
  rcases h with ⟨htend, hpos, hneg⟩
  exact ⟨by simpa using htend.neg,
    by simpa only [← posTerms_neg, EReal.neg_bot] using hneg.neg,
    by simpa only [← negTerms_neg, EReal.neg_top] using hpos.neg⟩

private theorem seqPartialSum_posTerms_eq_nth_count (a : ℕ → ℝ)
    [DecidablePred (fun m ↦ 0 < a m)] (N : ℕ) :
    seqPartialSum (posTerms a) N = seqPartialSum (fun k ↦ a (Nat.nth (fun m ↦ 0 < a m) k))
      (Nat.count (fun m ↦ 0 < a m) N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [seqPartialSum_succ, ih, Nat.count_succ, posTerms_def]
    split_ifs with hN
    · rw [seqPartialSum_succ, Nat.nth_count hN]
    · simp

/-- Divergence of `posTerms a` to `⊤` is equivalent to infinitude of `{m | 0 < a m}` together with
divergence to `⊤` of the positive subseries enumerated in increasing order via `Nat.nth`. -/
theorem hasExtendedSeqSum_posTerms_top_iff (a : ℕ → ℝ) :
    HasExtendedSeqSum (posTerms a) ⊤ ↔
      {m : ℕ | 0 < a m}.Infinite ∧
        HasExtendedSeqSum (fun k ↦ a (Nat.nth (fun m ↦ 0 < a m) k)) ⊤ := by
  classical
  constructor
  · intro htop
    have hinf : {m : ℕ | 0 < a m}.Infinite := fun hfin ↦ by
      have hsum : HasSum (posTerms a) (∑ m ∈ hfin.toFinset, posTerms a m) :=
        hasSum_sum_of_ne_finset_zero fun m hm ↦ by
          have hnp : ¬ (0 < a m) := fun hp ↦ hm (hfin.mem_toFinset.mpr hp)
          rw [posTerms_def, ite_eq_right hnp]
      exact EReal.coe_ne_top _
        ((hasExtendedSeqSum_coe_iff.mpr (HasSeqSum.of_hasSum hsum)).unique htop)
    refine ⟨hinf, ?_⟩
    rw [hasExtendedSeqSum_top_iff] at htop ⊢
    refine (htop.comp (Nat.nth_strictMono hinf).tendsto_atTop).congr fun k ↦ ?_
    rw [Function.comp_apply, seqPartialSum_posTerms_eq_nth_count a (Nat.nth (fun m ↦ 0 < a m) k),
      Nat.count_nth_of_infinite hinf k]
  · rintro ⟨hinf, hnth⟩
    rw [hasExtendedSeqSum_top_iff] at hnth ⊢
    have hcount_top : Filter.Tendsto (Nat.count (fun m ↦ 0 < a m)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦
        let ⟨N₀, hN₀⟩ := Nat.surjective_count_of_infinite_setOfPred hinf b
        ⟨N₀, fun N hN ↦ hN₀ ▸ Nat.count_monotone (fun m ↦ 0 < a m) hN⟩
    exact (hnth.comp hcount_top).congr fun N ↦ (seqPartialSum_posTerms_eq_nth_count a N).symm

/-- Divergence of `negTerms a` to `⊥` is equivalent to infinitude of `{m | a m < 0}` together with
divergence to `⊥` of the negative subseries enumerated in increasing order via `Nat.nth`. -/
theorem hasExtendedSeqSum_negTerms_bot_iff (a : ℕ → ℝ) :
    HasExtendedSeqSum (negTerms a) ⊥ ↔
      {m : ℕ | a m < 0}.Infinite ∧
        HasExtendedSeqSum (fun k ↦ a (Nat.nth (fun m ↦ a m < 0) k)) ⊥ := by
  have hpred : (fun m : ℕ ↦ a m < 0) = (fun m : ℕ ↦ 0 < -a m) :=
    funext fun m ↦ propext neg_pos.symm
  have hset : {m : ℕ | a m < 0} = {m : ℕ | 0 < -a m} := Set.ext fun m ↦ neg_pos.symm
  have hneg_iff : HasExtendedSeqSum (negTerms a) ⊥ ↔
      HasExtendedSeqSum (posTerms (fun m ↦ -a m)) ⊤ := by
    refine ⟨fun h ↦ by simpa only [← posTerms_neg, EReal.neg_bot] using h.neg, fun h ↦ ?_⟩
    have hfn : (fun m ↦ -posTerms (fun k ↦ -a k) m) = negTerms a := by ext m; simp
    simpa only [hfn, EReal.neg_top] using h.neg
  have hsub_iff : HasExtendedSeqSum (fun k ↦ a (Nat.nth (fun m ↦ a m < 0) k)) ⊥ ↔
      HasExtendedSeqSum (fun k ↦ -a (Nat.nth (fun m ↦ 0 < -a m) k)) ⊤ := by
    rw [hpred]
    exact ⟨fun h ↦ by simpa only [EReal.neg_bot] using h.neg,
      fun h ↦ by simpa only [neg_neg, EReal.neg_top] using h.neg⟩
  rw [hneg_iff, hset, hsub_iff]
  exact hasExtendedSeqSum_posTerms_top_iff (fun m ↦ -a m)

private theorem posTerms_top_of_conditionallyConvergent {a : ℕ → ℝ}
    (h : IsConditionallyConvergent a) : HasExtendedSeqSum (posTerms a) ⊤ := by
  rcases h with ⟨⟨s, hs⟩, hnabs⟩
  rw [hasExtendedSeqSum_top_iff]
  have hmono := monotone_seqPartialSum_of_nonneg (posTerms_nonneg a)
  by_contra hnot
  have hbdd : BddAbove (Set.range (seqPartialSum (posTerms a))) :=
    Classical.byContradiction fun hnb ↦ hnot <| Filter.tendsto_atTop.mpr fun b ↦
      let ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := not_bddAbove_iff.mp hnb b
      Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ hk₀.le.trans (hmono hk)⟩
  have hpos_sum : HasSeqSum (posTerms a) (⨆ k, seqPartialSum (posTerms a) k) :=
    tendsto_atTop_ciSup hmono hbdd
  have hneg_eq : negTerms a = fun m ↦ a m - posTerms a m := by
    ext m; linarith [posTerms_add_negTerms a m]
  have hneg_sum : HasSeqSum (negTerms a) (s - ⨆ k, seqPartialSum (posTerms a) k) := by
    rw [hneg_eq]; exact hs.sub hpos_sum
  have habs_eq : (fun m ↦ ‖a m‖) = fun m ↦ posTerms a m - negTerms a m := by
    ext m; rw [Real.norm_eq_abs, ← posTerms_sub_negTerms]
  exact hnabs (by rw [isSeqAbsSummable_iff, habs_eq]; exact (hpos_sum.sub hneg_sum).isSeqSummable)

/-- Every conditionally convergent real series is conditionally convergable. -/
theorem IsConditionallyConvergent.isConditionallyConvergable {a : ℕ → ℝ}
    (h : IsConditionallyConvergent a) : IsConditionallyConvergable a := by
  have hneg_cc : IsConditionallyConvergent (fun m ↦ -a m) :=
    ⟨let ⟨_, hs⟩ := h.1; hs.neg.isSeqSummable,
      fun habs ↦ h.2 (by simpa only [isSeqAbsSummable_iff, norm_neg] using habs)⟩
  have htop := posTerms_top_of_conditionallyConvergent hneg_cc
  have hfn : (fun m ↦ -posTerms (fun k ↦ -a k) m) = negTerms a := by ext m; simp
  exact ⟨h.1.tendsto_zero, posTerms_top_of_conditionallyConvergent h,
    by simpa only [hfn, EReal.neg_top] using htop.neg⟩

/-! ### 3. Rearrangements and rearrangement sum set -/

/-- A family `b : J → X` is a rearrangement of `a : ℕ → X` if `b j = a (τ j)` for some
`τ : J ≃ ℕ`. -/
def IsRearrangement {J X : Type*} (a : ℕ → X) (b : J → X) : Prop :=
  ∃ τ : J ≃ ℕ, ∀ j : J, b j = a (τ j)
/-- Unfolding lemma for `IsRearrangement`. -/
theorem isRearrangement_def {J X : Type*} (a : ℕ → X) (b : J → X) :
    IsRearrangement a b = ∃ τ : J ≃ ℕ, ∀ j : J, b j = a (τ j) := rfl
/-- Characterization of `IsRearrangement` via an index equivalence `J ≃ ℕ`. -/
@[simp, grind =]
theorem isRearrangement_iff {J X : Type*} {a : ℕ → X} {b : J → X} :
    IsRearrangement a b ↔ ∃ τ : J ≃ ℕ, ∀ j : J, b j = a (τ j) := Iff.rfl

/-- Every sequence `a : ℕ → X` is a rearrangement of itself. -/
theorem IsRearrangement.refl {X : Type*} (a : ℕ → X) : IsRearrangement a a :=
  ⟨Equiv.refl ℕ, fun _ ↦ rfl⟩

/-- Symmetry of `IsRearrangement` for `ℕ`-indexed sequences. -/
theorem IsRearrangement.symm {X : Type*} {a b : ℕ → X} (h : IsRearrangement a b) :
    IsRearrangement b a :=
  let ⟨τ, hτ⟩ := h; ⟨τ.symm, fun m ↦ by rw [hτ (τ.symm m), Equiv.apply_symm_apply]⟩

/-- Transitivity of `IsRearrangement` along `ℕ`-indexed and `J`-indexed rearrangements. -/
theorem IsRearrangement.trans {J X : Type*} {a c : ℕ → X} {b : J → X}
    (hac : IsRearrangement a c) (hcb : IsRearrangement c b) : IsRearrangement a b :=
  let ⟨τ₁, hτ₁⟩ := hac; let ⟨τ₂, hτ₂⟩ := hcb
  ⟨τ₂.trans τ₁, fun j ↦ by rw [hτ₂ j, hτ₁ (τ₂ j), Equiv.trans_apply]⟩

/-- Precomposing `a : ℕ → X` with `τ : J ≃ ℕ` yields a rearrangement of `a`. -/
theorem isRearrangement_comp_equiv {J X : Type*} (a : ℕ → X) (τ : J ≃ ℕ) :
    IsRearrangement a (a ∘ τ) := ⟨τ, fun _ ↦ rfl⟩

/-- The set of all sequential sums in `X` achieved by `ℕ`-indexed rearrangements of `a : ℕ → X`. -/
def rearrangementSumSet {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) : Set X :=
  {s : X | ∃ b : ℕ → X, IsRearrangement a b ∧ HasSeqSum b s}
/-- Unfolding lemma for `rearrangementSumSet`. -/
theorem rearrangementSumSet_def {X : Type*} [AddCommMonoid X] [TopologicalSpace X] (a : ℕ → X) :
    rearrangementSumSet a = {s : X | ∃ b : ℕ → X, IsRearrangement a b ∧ HasSeqSum b s} := rfl
/-- Membership in `rearrangementSumSet a` is equivalent to `HasSeqSum (a ∘ σ) s` for some `σ`. -/
@[simp, grind =]
theorem mem_rearrangementSumSet_iff {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a : ℕ → X} {s : X} :
    s ∈ rearrangementSumSet a ↔ ∃ σ : ℕ ≃ ℕ, HasSeqSum (a ∘ σ) s := by
  refine ⟨fun ⟨b, ⟨σ, hσ⟩, hbs⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ ⟨a ∘ σ, isRearrangement_comp_equiv a σ, hσ⟩⟩
  have hb : b = a ∘ σ := funext hσ; exact ⟨σ, hb ▸ hbs⟩

/-- Rearranging a sequence preserves its `rearrangementSumSet`. -/
theorem rearrangementSumSet_eq_of_isRearrangement {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {a b : ℕ → X} (h : IsRearrangement a b) :
    rearrangementSumSet a = rearrangementSumSet b := by
  ext s
  rw [rearrangementSumSet_def, rearrangementSumSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hac, hcs⟩ ↦ ⟨c, h.symm.trans hac, hcs⟩,
    fun ⟨c, hbc, hcs⟩ ↦ ⟨c, h.trans hbc, hcs⟩⟩

/-! ### 4. Multiple / iterated series -/

/-- Recursive predicate expressing that the `n`-fold iterated series
`∑_{j₀=0}^∞ ⋯ ∑_{j_{n-1}=0}^∞ f (j₀, …, j_{n-1})` exists and equals `s : EReal`, requiring every
inner `(n - 1)`-fold series to converge to a finite `c j₀ : ℝ` with outer extended sum `s`. -/
def HasIteratedSeriesSum : ∀ {n : ℕ}, ((Fin n → ℕ) → ℝ) → EReal → Prop
  | 0, f, s => s = (f Fin.elim0 : EReal)
  | m + 1, f, s => ∃ c : ℕ → ℝ,
      (∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal))
        ∧ HasExtendedSeqSum c s
/-- Base case `n = 0` for `HasIteratedSeriesSum`. -/
@[simp]
theorem hasIteratedSeriesSum_zero_iff {f : (Fin 0 → ℕ) → ℝ} {s : EReal} :
    HasIteratedSeriesSum f s ↔ s = (f Fin.elim0 : EReal) := Iff.rfl
/-- Recursive step `n = m + 1` for `HasIteratedSeriesSum`. -/
theorem hasIteratedSeriesSum_succ_iff {m : ℕ} {f : (Fin (m + 1) → ℕ) → ℝ} {s : EReal} :
    HasIteratedSeriesSum f s ↔ ∃ c : ℕ → ℝ,
      (∀ j₀ : ℕ, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal))
        ∧ HasExtendedSeqSum c s := Iff.rfl

/-- Uniqueness of the `EReal` value of an `n`-fold iterated series. -/
theorem HasIteratedSeriesSum.unique :
    ∀ {n : ℕ} {f : (Fin n → ℕ) → ℝ} {s₁ s₂ : EReal},
      HasIteratedSeriesSum f s₁ → HasIteratedSeriesSum f s₂ → s₁ = s₂
  | 0, _, _, _, h₁, h₂ => h₁.trans h₂.symm
  | _ + 1, _, _, _, ⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩ => by
    have hc : c₁ = c₂ := funext fun j₀ ↦ EReal.coe_eq_coe_iff.mp ((hc₁ j₀).unique (hc₂ j₀))
    subst hc; exact hs₁.unique hs₂

/-- For `n = 1`, `HasIteratedSeriesSum` reduces to `HasExtendedSeqSum`. -/
theorem hasIteratedSeriesSum_one_iff {f : (Fin 1 → ℕ) → ℝ} {s : EReal} :
    HasIteratedSeriesSum f s ↔ HasExtendedSeqSum (fun k ↦ f (fun _ ↦ k)) s := by
  rw [hasIteratedSeriesSum_succ_iff]
  have hcons : ∀ j₀ : ℕ, Fin.cons j₀ Fin.elim0 = (fun _ : Fin 1 ↦ j₀) :=
    fun j₀ ↦ funext fun i ↦ Fin.cases rfl (fun k ↦ k.elim0) i
  refine ⟨fun ⟨c, hc, hs⟩ ↦ ?_, fun hs ↦ ⟨fun k ↦ f (fun _ ↦ k), fun j₀ ↦ ?_, hs⟩⟩
  · have hceq : c = fun k ↦ f (fun _ ↦ k) := funext fun k ↦ by
      have hk := hc k; rwa [hasIteratedSeriesSum_zero_iff, hcons k, EReal.coe_eq_coe_iff] at hk
    rwa [← hceq]
  · rw [hasIteratedSeriesSum_zero_iff, hcons j₀]

/-- The identically zero `n`-fold array has iterated series sum `0`. -/
theorem hasIteratedSeriesSum_zero_const :
    ∀ {n : ℕ}, HasIteratedSeriesSum (fun _ : Fin n → ℕ ↦ (0 : ℝ)) (0 : EReal)
  | 0 => by rw [hasIteratedSeriesSum_zero_iff, EReal.coe_zero]
  | _ + 1 => by
    rw [hasIteratedSeriesSum_succ_iff]
    refine ⟨fun _ ↦ 0, fun _ ↦ hasIteratedSeriesSum_zero_const, hasExtendedSeqSum_coe_iff.mpr ?_⟩
    rw [hasSeqSum_iff]
    have hfn : seqPartialSum (fun _ : ℕ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
      ext k; simp [seqPartialSum_def]
    rw [hfn]; exact tendsto_const_nhds

/-- Pointwise negation of an `n`-fold iterated series negates its `EReal` sum. -/
theorem HasIteratedSeriesSum.neg :
    ∀ {n : ℕ} {f : (Fin n → ℕ) → ℝ} {s : EReal},
      HasIteratedSeriesSum f s → HasIteratedSeriesSum (fun x ↦ -f x) (-s)
  | 0, _, _, h => by rw [hasIteratedSeriesSum_zero_iff] at h ⊢; rw [h, EReal.coe_neg]
  | _ + 1, _, _, ⟨c, hc, hs⟩ =>
    ⟨fun j₀ ↦ -c j₀, fun j₀ ↦ by simpa only [EReal.coe_neg] using (hc j₀).neg, hs.neg⟩

/-- Pointwise sum of two `n`-fold iterated series with finite real sums `a` and `b`. -/
theorem HasIteratedSeriesSum.add_real :
    ∀ {n : ℕ} {f g : (Fin n → ℕ) → ℝ} {a b : ℝ},
      HasIteratedSeriesSum f (a : EReal) → HasIteratedSeriesSum g (b : EReal) →
      HasIteratedSeriesSum (fun x ↦ f x + g x) ((a + b : ℝ) : EReal)
  | 0, _, _, _, _, hf, hg => by
    rw [hasIteratedSeriesSum_zero_iff, EReal.coe_eq_coe_iff] at hf hg ⊢; rw [hf, hg]
  | _ + 1, _, _, _, _, ⟨cf, hcf, hsf⟩, ⟨cg, hcg, hsg⟩ => by
    rw [hasExtendedSeqSum_coe_iff] at hsf hsg
    exact ⟨fun j₀ ↦ cf j₀ + cg j₀, fun j₀ ↦ (hcf j₀).add_real (hcg j₀),
      hasExtendedSeqSum_coe_iff.mpr (hsf.add hsg)⟩

/-- Pointwise difference of two `n`-fold iterated series with finite real sums `a` and `b`. -/
theorem HasIteratedSeriesSum.sub_real {n : ℕ} {f g : (Fin n → ℕ) → ℝ} {a b : ℝ}
    (hf : HasIteratedSeriesSum f (a : EReal)) (hg : HasIteratedSeriesSum g (b : EReal)) :
    HasIteratedSeriesSum (fun x ↦ f x - g x) ((a - b : ℝ) : EReal) := by
  have hneg : HasIteratedSeriesSum (fun x ↦ -g x) ((-b : ℝ) : EReal) := by
    simpa only [EReal.coe_neg] using hg.neg
  simpa only [sub_eq_add_neg] using hf.add_real hneg

/-- Predicate expressing that for `n ≥ 1`, the outer `k`-term partial sum
`∑_{j₀=0}^{k-1} ∑_{j₁=0}^∞ ⋯ ∑_{j_{n-1}=0}^∞ f (j₀, …, j_{n-1})` exists and equals `val : ℝ`. -/
def HasPartialIteratedSeriesSum : ∀ {n : ℕ}, ((Fin n → ℕ) → ℝ) → ℕ → ℝ → Prop
  | 0, _, _, _ => False
  | m + 1, f, k, val => ∃ c : ℕ → ℝ,
      (∀ j₀ < k, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal))
        ∧ ∑ j₀ ∈ Finset.range k, c j₀ = val
/-- For `n = 0`, `HasPartialIteratedSeriesSum` is false. -/
@[simp]
theorem hasPartialIteratedSeriesSum_zero {f : (Fin 0 → ℕ) → ℝ} {k : ℕ} {val : ℝ} :
    ¬ HasPartialIteratedSeriesSum f k val := id
/-- Unfolding characterization of `HasPartialIteratedSeriesSum` for `n = m + 1`. -/
theorem hasPartialIteratedSeriesSum_succ_iff {m : ℕ} {f : (Fin (m + 1) → ℕ) → ℝ}
    {k : ℕ} {val : ℝ} : HasPartialIteratedSeriesSum f k val ↔ ∃ c : ℕ → ℝ,
      (∀ j₀ < k, HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal))
        ∧ ∑ j₀ ∈ Finset.range k, c j₀ = val := Iff.rfl

/-- Uniqueness of the outer `k`-term partial iterated series sum for arbitrary `n`, `f`, and `k`. -/
theorem HasPartialIteratedSeriesSum.unique :
    ∀ {n : ℕ} {f : (Fin n → ℕ) → ℝ} {k : ℕ} {v₁ v₂ : ℝ},
      HasPartialIteratedSeriesSum f k v₁ → HasPartialIteratedSeriesSum f k v₂ → v₁ = v₂
  | 0, _, _, _, _, h₁, _ => False.elim h₁
  | _ + 1, _, k, _, _, ⟨c₁, hc₁, hv₁⟩, ⟨c₂, hc₂, hv₂⟩ => by
    rw [← hv₁, ← hv₂]
    refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    have hlt : j₀ < k := Finset.mem_range.mp hj₀
    exact EReal.coe_eq_coe_iff.mp ((hc₁ j₀ hlt).unique (hc₂ j₀ hlt))

/-- Bridge from outer partial iterated series sums to the full `n`-fold iterated series sum: if
`1 ≤ n`, every outer partial sum of length `k ≥ 1` exists with value `s k`, and `(s k : EReal)`
tends to `L : EReal` as `k → ∞`, then `HasIteratedSeriesSum f L` holds. -/
theorem hasIteratedSeriesSum_of_forall_partial {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ℕ) → ℝ} {s : ℕ → ℝ} {L : EReal}
    (hpart : ∀ k : ℕ, 1 ≤ k → HasPartialIteratedSeriesSum f k (s k))
    (hlim : Filter.Tendsto (fun k : ℕ ↦ (s k : EReal)) Filter.atTop (nhds L)) :
    HasIteratedSeriesSum f L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hex : ∀ j₀ : ℕ, ∃ r : ℝ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (r : EReal) := fun j₀ ↦
    let ⟨c', hc', _⟩ := hpart (j₀ + 1) (Nat.le_add_left 1 j₀)
    ⟨c' j₀, hc' j₀ (Nat.lt_succ_self j₀)⟩
  let c : ℕ → ℝ := fun j₀ ↦ Classical.choose (hex j₀)
  have hc : ∀ j₀ : ℕ,
      HasIteratedSeriesSum (fun tail : Fin m → ℕ ↦ f (Fin.cons j₀ tail)) (c j₀ : EReal) :=
    fun j₀ ↦ Classical.choose_spec (hex j₀)
  refine ⟨c, hc, hasExtendedSeqSum_iff.mpr (hlim.congr' ?_)⟩
  filter_upwards [Filter.Ici_mem_atTop 1] with k hk
  obtain ⟨ck, hck, hsumk⟩ := hpart k hk
  have heq : seqPartialSum c k = s k := by
    rw [seqPartialSum_def, ← hsumk]
    refine Finset.sum_congr rfl fun j₀ hj₀ ↦ ?_
    have hlt : j₀ < k := Finset.mem_range.mp hj₀
    exact EReal.coe_eq_coe_iff.mp ((hc j₀).unique (hck j₀ hlt))
  rw [heq]

/-! ### 5. Smooth domains and iterated improper integrals -/

/-- The closed nonnegative orthant `Q = [0, ∞)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def positiveOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, 0 ≤ x i}
/-- Unfolding lemma for `positiveOrthant`. -/
theorem positiveOrthant_def (n : ℕ) :
    positiveOrthant n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i} := rfl
/-- Membership characterization for `positiveOrthant`. -/
@[simp, grind =]
theorem mem_positiveOrthant_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ positiveOrthant n ↔ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- The half-open unit cube `(0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitHalfOpenCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Ioc 0 1}
/-- Unfolding lemma for `unitHalfOpenCube`. -/
theorem unitHalfOpenCube_def (n : ℕ) :
    unitHalfOpenCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioc 0 1} := rfl
/-- Membership characterization for `unitHalfOpenCube`. -/
@[simp, grind =]
theorem mem_unitHalfOpenCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitHalfOpenCube n ↔ ∀ i : Fin n, x i ∈ Set.Ioc 0 1 := Iff.rfl

/-- The closed unit cube `[0, 1]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitClosedCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc 0 1}
/-- Unfolding lemma for `unitClosedCube`. -/
theorem unitClosedCube_def (n : ℕ) :
    unitClosedCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc 0 1} := rfl
/-- Membership characterization for `unitClosedCube`. -/
@[simp, grind =]
theorem mem_unitClosedCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitClosedCube n ↔ ∀ i : Fin n, x i ∈ Set.Icc 0 1 := Iff.rfl

/-- Improper integral `∫_0^∞ g(t) dt = s` in `EReal` along `T → ∞`. -/
def HasImproperIntegralIci (g : ℝ → ℝ) (s : EReal) : Prop :=
  (∀ T : ℝ, 0 ≤ T → IntervalIntegrable g MeasureTheory.volume 0 T) ∧
    Filter.Tendsto (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, g t) : EReal)) Filter.atTop (nhds s)
/-- Unfolding lemma for `HasImproperIntegralIci`. -/
theorem hasImproperIntegralIci_def (g : ℝ → ℝ) (s : EReal) : HasImproperIntegralIci g s =
    ((∀ T : ℝ, 0 ≤ T → IntervalIntegrable g MeasureTheory.volume 0 T) ∧
      Filter.Tendsto (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, g t) : EReal)) Filter.atTop (nhds s)) := rfl
/-- Uniqueness of the improper integral on `[0, ∞)` in `EReal`. -/
theorem HasImproperIntegralIci.unique {g : ℝ → ℝ} {s₁ s₂ : EReal}
    (h₁ : HasImproperIntegralIci g s₁) (h₂ : HasImproperIntegralIci g s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Recursive predicate expressing that the `m`-fold iterated improper integral
`∫_0^∞ ⋯ (∫_0^∞ g(y_0, …, y_{m-1}) dy_0) ⋯ dy_{m-1}` exists and equals `s : EReal`, integrating
from `y_0` (innermost) to `y_{m-1}` (outermost via `Fin.snoc`). -/
def HasIteratedImproperIntegralIci : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → EReal → Prop
  | 0, g, s => s = (g Fin.elim0 : EReal)
  | m + 1, g, s => ∃ c : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t →
        HasIteratedImproperIntegralIci (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) (c t : EReal)) ∧
      HasImproperIntegralIci c s
/-- Base case `m = 0` for `HasIteratedImproperIntegralIci`. -/
@[simp]
theorem hasIteratedImproperIntegralIci_zero_iff {g : (Fin 0 → ℝ) → ℝ} {s : EReal} :
    HasIteratedImproperIntegralIci g s ↔ s = (g Fin.elim0 : EReal) := Iff.rfl
/-- Recursive step `m + 1` for `HasIteratedImproperIntegralIci`. -/
theorem hasIteratedImproperIntegralIci_succ_iff {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ} {s : EReal} :
    HasIteratedImproperIntegralIci g s ↔ ∃ c : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t →
        HasIteratedImproperIntegralIci (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) (c t : EReal)) ∧
      HasImproperIntegralIci c s := Iff.rfl

/-- Uniqueness of the `m`-fold iterated improper integral on `[0, ∞)^m`. -/
theorem HasIteratedImproperIntegralIci.unique :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s₁ s₂ : EReal},
      HasIteratedImproperIntegralIci g s₁ → HasIteratedImproperIntegralIci g s₂ → s₁ = s₂
  | 0, _, _, _, h₁, h₂ => h₁.trans h₂.symm
  | _ + 1, _, _, _, ⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩ => by
    have hceq : ∀ t : ℝ, 0 ≤ t → c₁ t = c₂ t := fun t ht ↦
      EReal.coe_eq_coe_iff.mp ((hc₁ t ht).unique (hc₂ t ht))
    have hev : (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, c₁ t) : EReal)) =ᶠ[Filter.atTop]
        (fun T : ℝ ↦ (↑(∫ t in (0 : ℝ)..T, c₂ t) : EReal)) := by
      filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with T hT
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht; exact hceq t ht.1
    exact tendsto_nhds_unique (hs₁.2.congr' hev) hs₂.2

/-- Iterated improper integral `∫_0^∞ ⋯ ∫_0^∞ f(x_1, …, x_n) dx_{σ(1)} ⋯ dx_{σ(n)} = s` on
`positiveOrthant n` in the coordinate integration order `σ : Equiv.Perm (Fin n)`. -/
def HasIteratedImproperIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (s : EReal) : Prop :=
  HasIteratedImproperIntegralIci (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) s
/-- Unfolding lemma for `HasIteratedImproperIntegral`. -/
theorem hasIteratedImproperIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (s : EReal) : HasIteratedImproperIntegral f σ s =
    HasIteratedImproperIntegralIci (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) s := rfl
/-- Uniqueness of `HasIteratedImproperIntegral` for a fixed permutation `σ`. -/
theorem HasIteratedImproperIntegral.unique {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : Equiv.Perm (Fin n)} {s₁ s₂ : EReal}
    (h₁ : HasIteratedImproperIntegral f σ s₁) (h₂ : HasIteratedImproperIntegral f σ s₂) : s₁ = s₂ :=
  HasIteratedImproperIntegralIci.unique h₁ h₂

/-- Improper integral `∫_{0+}^1 g(t) dt = s` in `EReal` on `(0, 1]` along `ε → 0⁺`. -/
def HasImproperIntegralIoc (g : ℝ → ℝ) (s : EReal) : Prop :=
  (∀ ε : ℝ, ε ∈ Set.Ioc 0 1 → IntervalIntegrable g MeasureTheory.volume ε 1) ∧
    Filter.Tendsto (fun ε : ℝ ↦ (↑(∫ t in ε..(1 : ℝ), g t) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds s)
/-- Unfolding lemma for `HasImproperIntegralIoc`. -/
theorem hasImproperIntegralIoc_def (g : ℝ → ℝ) (s : EReal) : HasImproperIntegralIoc g s =
    ((∀ ε : ℝ, ε ∈ Set.Ioc 0 1 → IntervalIntegrable g MeasureTheory.volume ε 1) ∧
      Filter.Tendsto (fun ε : ℝ ↦ (↑(∫ t in ε..(1 : ℝ), g t) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds s)) := rfl
/-- Uniqueness of the improper integral on `(0, 1]` in `EReal`. -/
theorem HasImproperIntegralIoc.unique {g : ℝ → ℝ} {s₁ s₂ : EReal}
    (h₁ : HasImproperIntegralIoc g s₁) (h₂ : HasImproperIntegralIoc g s₂) : s₁ = s₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Recursive predicate expressing that the `m`-fold iterated improper integral on `(0, 1]^m`
exists and equals `s : EReal`, integrating from `y_0` (innermost) to `y_{m-1}` (outermost). -/
def HasIteratedImproperIntegralIoc : ∀ {m : ℕ}, ((Fin m → ℝ) → ℝ) → EReal → Prop
  | 0, g, s => s = (g Fin.elim0 : EReal)
  | m + 1, g, s => ∃ c : ℝ → ℝ,
      (∀ t : ℝ, t ∈ Set.Ioc 0 1 →
        HasIteratedImproperIntegralIoc (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) (c t : EReal)) ∧
      HasImproperIntegralIoc c s
/-- Base case `m = 0` for `HasIteratedImproperIntegralIoc`. -/
@[simp]
theorem hasIteratedImproperIntegralIoc_zero_iff {g : (Fin 0 → ℝ) → ℝ} {s : EReal} :
    HasIteratedImproperIntegralIoc g s ↔ s = (g Fin.elim0 : EReal) := Iff.rfl
/-- Recursive step `m + 1` for `HasIteratedImproperIntegralIoc`. -/
theorem hasIteratedImproperIntegralIoc_succ_iff {m : ℕ} {g : (Fin (m + 1) → ℝ) → ℝ} {s : EReal} :
    HasIteratedImproperIntegralIoc g s ↔ ∃ c : ℝ → ℝ,
      (∀ t : ℝ, t ∈ Set.Ioc 0 1 →
        HasIteratedImproperIntegralIoc (fun y : Fin m → ℝ ↦ g (Fin.snoc y t)) (c t : EReal)) ∧
      HasImproperIntegralIoc c s := Iff.rfl

/-- Uniqueness of the `m`-fold iterated improper integral on `(0, 1]^m`. -/
theorem HasIteratedImproperIntegralIoc.unique :
    ∀ {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s₁ s₂ : EReal},
      HasIteratedImproperIntegralIoc g s₁ → HasIteratedImproperIntegralIoc g s₂ → s₁ = s₂
  | 0, _, _, _, h₁, h₂ => h₁.trans h₂.symm
  | _ + 1, _, _, _, ⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩ => by
    have hceq : ∀ t : ℝ, t ∈ Set.Ioc 0 1 → c₁ t = c₂ t := fun t ht ↦
      EReal.coe_eq_coe_iff.mp ((hc₁ t ht).unique (hc₂ t ht))
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
    have hev : (fun ε : ℝ ↦ (↑(∫ t in ε..(1 : ℝ), c₁ t) : EReal)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ ↦ (↑(∫ t in ε..(1 : ℝ), c₂ t) : EReal)) := by
      filter_upwards [hmem] with ε hε
      congr 1
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hε.2.le] at ht; exact hceq t ⟨hε.1.trans_le ht.1, ht.2⟩
    exact tendsto_nhds_unique (hs₁.2.congr' hev) hs₂.2

/-- Iterated improper integral on `unitHalfOpenCube n = (0, 1]^n` in order
`σ : Equiv.Perm (Fin n)`. -/
def HasIteratedImproperIntegralUnitCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (s : EReal) : Prop :=
  HasIteratedImproperIntegralIoc (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) s
/-- Unfolding lemma for `HasIteratedImproperIntegralUnitCube`. -/
theorem hasIteratedImproperIntegralUnitCube_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (s : EReal) : HasIteratedImproperIntegralUnitCube f σ s =
    HasIteratedImproperIntegralIoc (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 (y ∘ σ.symm))) s := rfl
/-- Uniqueness of `HasIteratedImproperIntegralUnitCube` for a fixed permutation `σ`. -/
theorem HasIteratedImproperIntegralUnitCube.unique {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {σ : Equiv.Perm (Fin n)} {s₁ s₂ : EReal}
    (h₁ : HasIteratedImproperIntegralUnitCube f σ s₁)
    (h₂ : HasIteratedImproperIntegralUnitCube f σ s₂) : s₁ = s₂ :=
  HasIteratedImproperIntegralIoc.unique h₁ h₂

/-- A monotone sequence of compact measurable subsets of `positiveOrthant n` absorbing every
compact subset of `positiveOrthant n`. -/
def IsCompactExhaustion {n : ℕ} (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ m, IsCompact (K m)) ∧ (∀ m, MeasurableSet (K m)) ∧ (∀ m, K m ⊆ positiveOrthant n) ∧
    Monotone K ∧
    ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → C ⊆ positiveOrthant n → ∃ m, C ⊆ K m
/-- Unfolding lemma for `IsCompactExhaustion`. -/
theorem isCompactExhaustion_def {n : ℕ} (K : ℕ → Set (EuclideanSpace ℝ (Fin n))) :
    IsCompactExhaustion K = ((∀ m, IsCompact (K m)) ∧ (∀ m, MeasurableSet (K m)) ∧
      (∀ m, K m ⊆ positiveOrthant n) ∧ Monotone K ∧ ∀ C : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact C → C ⊆ positiveOrthant n → ∃ m, C ⊆ K m) := rfl

/-- Existence of the improper integral `∫_Q f(x) dx` in the extended sense along arbitrary compact
exhaustions of `positiveOrthant n`. -/
def ExistsExtendedImproperIntegralOnOrthant {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ L : EReal, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), IsCompactExhaustion K →
    (∀ m, MeasureTheory.IntegrableOn f (K m) MeasureTheory.volume) ∧
      Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K m, f x) : EReal)) Filter.atTop (nhds L)
/-- Unfolding lemma for `ExistsExtendedImproperIntegralOnOrthant`. -/
theorem existsExtendedImproperIntegralOnOrthant_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ExistsExtendedImproperIntegralOnOrthant f =
    ∃ L : EReal, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), IsCompactExhaustion K →
      (∀ m, MeasureTheory.IntegrableOn f (K m) MeasureTheory.volume) ∧
        Filter.Tendsto (fun m : ℕ ↦ (↑(∫ x in K m, f x) : EReal)) Filter.atTop (nhds L) := rfl

/-! ### 6. Canonical non-vacuity benchmark witness -/

/-- The paired alternating harmonic sequence `1, -1, 1/2, -1/2, 1/3, -1/3, …`. -/
def pairedAltHarmonic (n : ℕ) : ℝ :=
  if Even n then (1 : ℝ) / ((n / 2 : ℕ) + 1) else -((1 : ℝ) / ((n / 2 : ℕ) + 1))
/-- Unfolding lemma for `pairedAltHarmonic`. -/
theorem pairedAltHarmonic_def (n : ℕ) : pairedAltHarmonic n =
    if Even n then (1 : ℝ) / ((n / 2 : ℕ) + 1) else -((1 : ℝ) / ((n / 2 : ℕ) + 1)) := rfl

private theorem pairedAltHarmonic_two_mul (k : ℕ) :
    pairedAltHarmonic (2 * k) = (1 : ℝ) / ((k : ℝ) + 1) := by
  rw [pairedAltHarmonic_def, ite_eq_left (even_two_mul k), (by omega : 2 * k / 2 = k)]

private theorem pairedAltHarmonic_two_mul_add_one (k : ℕ) :
    pairedAltHarmonic (2 * k + 1) = -((1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [pairedAltHarmonic_def, ite_eq_right (Nat.not_even_two_mul_add_one k),
    (by omega : (2 * k + 1) / 2 = k)]

private theorem seqPartialSum_pairedAltHarmonic_two_mul (k : ℕ) :
    seqPartialSum pairedAltHarmonic (2 * k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(by omega : 2 * (k + 1) = (2 * k + 1) + 1), seqPartialSum_succ, seqPartialSum_succ, ih,
      zero_add, pairedAltHarmonic_two_mul, pairedAltHarmonic_two_mul_add_one, add_neg_cancel]

private theorem seqPartialSum_pairedAltHarmonic_two_mul_add_one (k : ℕ) :
    seqPartialSum pairedAltHarmonic (2 * k + 1) = (1 : ℝ) / ((k : ℝ) + 1) := by
  rw [seqPartialSum_succ, seqPartialSum_pairedAltHarmonic_two_mul, zero_add,
    pairedAltHarmonic_two_mul]

/-- The paired alternating harmonic series converges sequentially to `0`. -/
theorem hasSeqSum_pairedAltHarmonic : HasSeqSum pairedAltHarmonic 0 := by
  rw [hasSeqSum_iff]
  have hdiv_top : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hupper := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hdiv_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [seqPartialSum_pairedAltHarmonic_two_mul]
    · rw [seqPartialSum_pairedAltHarmonic_two_mul_add_one]; positivity
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [seqPartialSum_pairedAltHarmonic_two_mul, Function.comp_apply]; positivity
    · rw [seqPartialSum_pairedAltHarmonic_two_mul_add_one, Function.comp_apply,
        (by omega : (2 * k + 1) / 2 = k)]

private theorem hasExtendedSeqSum_posTerms_pairedAltHarmonic :
    HasExtendedSeqSum (posTerms pairedAltHarmonic) ⊤ := by
  rw [hasExtendedSeqSum_top_iff]
  have heven : ∀ k : ℕ, seqPartialSum (posTerms pairedAltHarmonic) (2 * k) =
      ∑ i ∈ Finset.range k, ((1 : ℝ) / ((i : ℝ) + 1)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos_even : posTerms pairedAltHarmonic (2 * k) = (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [posTerms_def, pairedAltHarmonic_two_mul, ite_eq_left (by positivity)]
      have hpos_odd : posTerms pairedAltHarmonic (2 * k + 1) = 0 := by
        have hlt : pairedAltHarmonic (2 * k + 1) < 0 := by
          rw [pairedAltHarmonic_two_mul_add_one]; exact neg_neg_of_pos (by positivity)
        rw [posTerms_def, ite_eq_right (not_lt.mpr hlt.le)]
      rw [(by omega : 2 * (k + 1) = (2 * k + 1) + 1), seqPartialSum_succ, seqPartialSum_succ, ih,
        hpos_even, hpos_odd, add_zero, Finset.sum_range_succ]
  have hmono := monotone_seqPartialSum_of_nonneg (posTerms_nonneg pairedAltHarmonic)
  have hdiv_top : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp hdiv_top)
  rw [Function.comp_apply, ← heven (n / 2)]
  exact hmono (by omega : 2 * (n / 2) ≤ n)

/-- The paired alternating harmonic series `pairedAltHarmonic` is conditionally convergent. -/
theorem isConditionallyConvergent_pairedAltHarmonic :
    IsConditionallyConvergent pairedAltHarmonic := by
  refine ⟨hasSeqSum_pairedAltHarmonic.isSeqSummable, fun ⟨s, hs⟩ ↦ ?_⟩
  have hle : ∀ n : ℕ, seqPartialSum (posTerms pairedAltHarmonic) n ≤
      seqPartialSum (fun m ↦ ‖pairedAltHarmonic m‖) n := fun n ↦
    Finset.sum_le_sum fun m _ ↦ by
      rw [Real.norm_eq_abs, ← posTerms_sub_negTerms]
      linarith [negTerms_nonpos pairedAltHarmonic m]
  exact not_tendsto_atTop_of_tendsto_nhds hs
    (Filter.tendsto_atTop_mono hle
      (hasExtendedSeqSum_top_iff.mp hasExtendedSeqSum_posTerms_pairedAltHarmonic))

/-- The paired alternating harmonic series `pairedAltHarmonic` is conditionally convergable. -/
theorem isConditionallyConvergable_pairedAltHarmonic :
    IsConditionallyConvergable pairedAltHarmonic :=
  isConditionallyConvergent_pairedAltHarmonic.isConditionallyConvergable

end Papers.arxiv_1111_1384

end
