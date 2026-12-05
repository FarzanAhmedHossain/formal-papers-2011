module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Yuexiao Xu, "On
   partitions avoiding right crossings", arXiv:1110.0904, https://arxiv.org/abs/1110.0904v1.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Order

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Choose.Basic

/-! # Section 2 Sequences and Their Generating Function

Formalization of the integer sequences $\mathcal{S}(n, k)$ and $\mathcal{S}(n)$, their counts
$S(n, k)$, the block decomposition $0 w_0 1 w_1 \cdots (n - 1) w_{n - 1}$, and the bivariate
generating function identity in `MvPowerSeries (Fin 2) ℤ` proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1110_0904.prefixMax`: prefix maximum $\max(x_0, \ldots, x_i)$ on `Fin n → ℕ`.
- `Papers.arxiv_1110_0904.IsLRMax`, `lrMaxima`, `lrMaxCount`: left-to-right maxima of `x`.
- `Papers.arxiv_1110_0904.IsValidSeq`, `SeqSet`, `SeqMaxSet`, `SCount`: the sequence sets
  $\mathcal{S}(n, k)$ and $\mathcal{S}(n)$, and the cardinality $S(n, k)$.
- `Papers.arxiv_1110_0904.SeqBlock`, `SeqDecomp`, `seqEquivDecomp`, `seqMaxSetEquivDecomp`:
  bijective decomposition of valid sequences into decreasing-segment blocks between left-to-right
  maxima.
- `Papers.arxiv_1110_0904.thm_S_gf`: bivariate generating function formula for $S(n, k)$.

## Source correspondence

Corresponds to Section 2 (`ths`, `S(n,k)`) of Sherry H. F. Yan and Yuexiao Xu,
*On partitions avoiding right crossings*, arXiv:1110.0904. The third sequence condition applies at
indices `1 ≤ i ≤ n - 1`, where the prefix `x_0 ... x_{i - 1}` is nonempty.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1110_0904

section PrefixAndLRMax

/-- Recursive helper for `prefixMax`. -/
def prefixMaxAux {n : ℕ} (x : Fin n → ℕ) : (k : ℕ) → k < n → ℕ
  | 0, hk => x ⟨0, hk⟩
  | k + 1, hk => max (prefixMaxAux x k (Nat.lt_of_succ_lt hk)) (x ⟨k + 1, hk⟩)

/-- The prefix maximum $\max(x_0, x_1, \ldots, x_i)$ of a sequence `x : Fin n → ℕ`. -/
def prefixMax {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : ℕ := prefixMaxAux x i.1 i.2

@[simp] theorem prefixMax_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) :
    prefixMax x ⟨0, hn⟩ = x ⟨0, hn⟩ := rfl

@[simp] theorem prefixMax_zero_fin {n : ℕ} (x : Fin (n + 1) → ℕ) : prefixMax x 0 = x 0 := rfl

@[simp] theorem prefixMax_succ {n : ℕ} (x : Fin n → ℕ) {i : ℕ} (hi : i + 1 < n) :
    prefixMax x ⟨i + 1, hi⟩ =
      max (prefixMax x ⟨i, Nat.lt_of_succ_lt hi⟩) (x ⟨i + 1, hi⟩) := rfl

@[simp] theorem prefixMax_finSucc {n : ℕ} (x : Fin (n + 1) → ℕ) (i : Fin n) :
    prefixMax x i.succ = max (prefixMax x i.castSucc) (x i.succ) := rfl

/-- Every entry `x i` is at most the prefix maximum `prefixMax x i`. -/
theorem self_le_prefixMax {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : x i ≤ prefixMax x i := by
  rcases i with ⟨k, hk⟩; cases k with | zero => simp | succ k => exact le_max_right _ _

/-- Monotonicity of `prefixMax x` with respect to the index. -/
theorem prefixMax_mono {n : ℕ} (x : Fin n → ℕ) {i j : Fin n} (hij : i ≤ j) :
    prefixMax x i ≤ prefixMax x j := by
  rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; change a ≤ b at hij
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hij; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_of_succ_lt hb) (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

/-- For `j ≤ i`, `x j` is at most the prefix maximum `prefixMax x i`. -/
theorem le_prefixMax {n : ℕ} (x : Fin n → ℕ) {j i : Fin n} (hji : j ≤ i) :
    x j ≤ prefixMax x i := (self_le_prefixMax x j).trans (prefixMax_mono x hji)

/-- Some index `j ≤ i` attains the prefix maximum `prefixMax x i`. -/
theorem exists_le_eq_prefixMax {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    ∃ j ≤ i, x j = prefixMax x i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨⟨0, hk⟩, le_rfl, rfl⟩
  | succ k ih =>
    rw [prefixMax_succ]
    rcases le_total (prefixMax x ⟨k, Nat.lt_of_succ_lt hk⟩) (x ⟨k + 1, hk⟩) with h | h
    · exact ⟨⟨k + 1, hk⟩, le_rfl, (max_eq_right h).symm⟩
    · obtain ⟨j, hj, hjx⟩ := ih (Nat.lt_of_succ_lt hk)
      exact ⟨j, hj.trans (Fin.mk_le_mk.mpr (Nat.le_succ k)), by rw [max_eq_left h, hjx]⟩

theorem prefixMax_le_iff {n : ℕ} (x : Fin n → ℕ) (i : Fin n) (m : ℕ) :
    prefixMax x i ≤ m ↔ ∀ j ≤ i, x j ≤ m := by
  refine ⟨fun hm j hji => (le_prefixMax x hji).trans hm, fun h => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := exists_le_eq_prefixMax x i; exact hjeq ▸ h j hj

theorem prefixMax_lt_iff {n : ℕ} (x : Fin n → ℕ) (i : Fin n) (m : ℕ) :
    prefixMax x i < m ↔ ∀ j ≤ i, x j < m := by
  refine ⟨fun hm j hji => (le_prefixMax x hji).trans_lt hm, fun h => ?_⟩
  obtain ⟨j, hj, hjeq⟩ := exists_le_eq_prefixMax x i; exact hjeq ▸ h j hj

/-- Congruence for `prefixMax` on prefixes agreeing up to `i`. -/
theorem prefixMax_congr {n : ℕ} {x y : Fin n → ℕ} {i : Fin n}
    (h : ∀ j ≤ i, x j = y j) : prefixMax x i = prefixMax y i := by
  rcases i with ⟨k, hk⟩; induction k with
  | zero => exact h ⟨0, hk⟩ le_rfl
  | succ k ih =>
    simp only [prefixMax_succ]
    rw [ih (Nat.lt_of_succ_lt hk) fun j hj =>
      h j (hj.trans (Fin.mk_le_mk.mpr (Nat.le_succ k))), h ⟨k + 1, hk⟩ le_rfl]

/-- Predicate expressing that index `i` is a left-to-right maximum of `x : Fin n → ℕ`:
index `0` is always a left-to-right maximum, and any index `i > 0` is a left-to-right maximum
iff `x i` strictly exceeds the prefix maximum strictly before `i`. -/
def IsLRMax {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : Prop :=
  if 0 < i.1 then prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ < x i else True

/-- Decidability instance for the left-to-right maximum predicate `IsLRMax`. -/
instance instDecidablePredIsLRMax {n : ℕ} (x : Fin n → ℕ) : DecidablePred (IsLRMax x) :=
  fun i => inferInstanceAs <| Decidable <|
    if 0 < i.1 then prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ < x i else True

/-- Definitional characterization of `IsLRMax x i`. -/
theorem isLRMax_def {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    IsLRMax x i ↔
      if 0 < i.1 then prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ < x i
      else True := Iff.rfl

@[simp] theorem isLRMax_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) : IsLRMax x ⟨0, hn⟩ := by
  simp [IsLRMax]

@[simp] theorem isLRMax_zero_fin {n : ℕ} (x : Fin (n + 1) → ℕ) : IsLRMax x 0 :=
  isLRMax_zero (Nat.succ_pos n) x

@[simp] theorem isLRMax_succ {n : ℕ} (x : Fin n → ℕ) {i : ℕ} (hi : i + 1 < n) :
    IsLRMax x ⟨i + 1, hi⟩ ↔ prefixMax x ⟨i, Nat.lt_of_succ_lt hi⟩ < x ⟨i + 1, hi⟩ := by
  simp [IsLRMax]

@[simp] theorem isLRMax_finSucc {n : ℕ} (x : Fin (n + 1) → ℕ) (i : Fin n) :
    IsLRMax x i.succ ↔ prefixMax x i.castSucc < x i.succ := by simp [IsLRMax]; rfl

/-- Index `i` is a left-to-right maximum iff `x j < x i` for all earlier `j < i`. -/
theorem isLRMax_iff_forall_lt {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    IsLRMax x i ↔ ∀ j : Fin n, j < i → x j < x i := by
  rcases i with ⟨k, hk⟩; cases k with
  | zero => exact ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j.1), fun _ => isLRMax_zero hk x⟩
  | succ k =>
    rw [isLRMax_succ, prefixMax_lt_iff]
    exact ⟨fun h j hj => h j (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hj)),
      fun h j hj => h j (Fin.mk_lt_mk.mpr (Nat.lt_succ_iff.mpr hj))⟩

/-- At a left-to-right maximum `i`, the prefix maximum equals `x i`. -/
theorem IsLRMax.prefixMax_eq {n : ℕ} {x : Fin n → ℕ} {i : Fin n} (h : IsLRMax x i) :
    prefixMax x i = x i := by
  rcases i with ⟨k, hk⟩; cases k with
  | zero => rfl
  | succ k => rw [isLRMax_succ] at h; exact max_eq_right h.le

theorem not_isLRMax_iff {n : ℕ} (x : Fin n → ℕ) {i : Fin n} (hi : 0 < i.1) :
    ¬ IsLRMax x i ↔
      x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  simp [IsLRMax, hi]

/-- Away from a left-to-right maximum at `i > 0`, `prefixMax x i` equals the prior prefix max. -/
theorem not_isLRMax_prefixMax_eq {n : ℕ} {x : Fin n → ℕ} {i : Fin n}
    (hi : 0 < i.1) (h : ¬ IsLRMax x i) :
    prefixMax x i = prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
  rcases i with ⟨k, hk⟩; cases k with
  | zero => cases hi
  | succ k => rw [not_isLRMax_iff x (Nat.succ_pos k)] at h; exact max_eq_left h

/-- The finset of indices of left-to-right maxima of `x : Fin n → ℕ`. -/
def lrMaxima {n : ℕ} (x : Fin n → ℕ) : Finset (Fin n) := Finset.univ.filter (IsLRMax x)

/-- The number of left-to-right maxima of `x : Fin n → ℕ`. -/
def lrMaxCount {n : ℕ} (x : Fin n → ℕ) : ℕ := (lrMaxima x).card

@[simp] theorem mem_lrMaxima {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    i ∈ lrMaxima x ↔ IsLRMax x i := by simp [lrMaxima]

/-- Definitional characterization of `lrMaxCount x` as `(lrMaxima x).card`. -/
theorem lrMaxCount_def {n : ℕ} (x : Fin n → ℕ) : lrMaxCount x = (lrMaxima x).card := rfl

/-- Index `0` belongs to `lrMaxima x` whenever `0 < n`. -/
theorem zero_mem_lrMaxima {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) : ⟨0, hn⟩ ∈ lrMaxima x := by simp

/-- Every nonempty sequence has at least one left-to-right maximum. -/
theorem lrMaxCount_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) : 0 < lrMaxCount x :=
  Finset.card_pos.mpr ⟨⟨0, hn⟩, zero_mem_lrMaxima hn x⟩

/-- The number of left-to-right maxima of `x : Fin n → ℕ` is at most `n`. -/
theorem lrMaxCount_le {n : ℕ} (x : Fin n → ℕ) : lrMaxCount x ≤ n := by
  simpa [lrMaxCount, lrMaxima] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (IsLRMax x)

end PrefixAndLRMax

section ValidSequences

/-- Predicate characterizing valid sequences of length `n`:
`0 < n`, `x 0 = 0`, `x i ≤ prefixMax x (i - 1) + 1` for `0 < i`, and
`x i < prefixMax x (i - 1) → x i < x (i - 1)` for `0 < i`. -/
def IsValidSeq {n : ℕ} (x : Fin n → ℕ) : Prop :=
  if hn : 0 < n then
    x ⟨0, hn⟩ = 0 ∧
    (∀ i : Fin n, 0 < i.1 →
      x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1) ∧
    (∀ i : Fin n, 0 < i.1 →
      x i < prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ →
      x i < x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
  else False

/-- Decidability instance for the valid-sequence predicate `IsValidSeq`. -/
instance instDecidableIsValidSeq {n : ℕ} (x : Fin n → ℕ) : Decidable (IsValidSeq x) :=
  inferInstanceAs <| Decidable <| if hn : 0 < n then
    x ⟨0, hn⟩ = 0 ∧ (∀ i : Fin n, 0 < i.1 →
      x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1) ∧
    (∀ i : Fin n, 0 < i.1 → x i < prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ →
      x i < x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
  else False

theorem isValidSeq_iff {n : ℕ} (x : Fin n → ℕ) :
    IsValidSeq x ↔
      ∃ hn : 0 < n,
        x ⟨0, hn⟩ = 0 ∧
        (∀ i : Fin n, 0 < i.1 →
          x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1) ∧
        (∀ i : Fin n, 0 < i.1 →
          x i < prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ →
          x i < x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
  by_cases hn : 0 < n <;> simp [IsValidSeq, hn]

/-- Constructor for `IsValidSeq` from positive length, zero start, step bound, and descent. -/
theorem IsValidSeq.mk {n : ℕ} {x : Fin n → ℕ} (hn : 0 < n) (h0 : x ⟨0, hn⟩ = 0)
    (hbound : ∀ i : Fin n, 0 < i.1 →
      x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1)
    (hdec : ∀ i : Fin n, 0 < i.1 →
      x i < prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ →
      x i < x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    IsValidSeq x := (isValidSeq_iff x).mpr ⟨hn, h0, hbound, hdec⟩

/-- Any valid sequence has positive length `0 < n`. -/
theorem IsValidSeq.pos {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) : 0 < n :=
  ((isValidSeq_iff x).mp hx).1

/-- Any valid sequence starts at `x 0 = 0`. -/
theorem IsValidSeq.zero_eq {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) (hn : 0 < n) :
    x ⟨0, hn⟩ = 0 := ((isValidSeq_iff x).mp hx).2.1

/-- For `i > 0`, a valid sequence satisfies `x i ≤ prefixMax x (i - 1) + 1`. -/
theorem IsValidSeq.le_prefixMax_succ {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x)
    (i : Fin n) (hi : 0 < i.1) :
    x i ≤ prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1 :=
  ((isValidSeq_iff x).mp hx).2.2.1 i hi

/-- When `x i < prefixMax x (i - 1)` for `i > 0`, a valid sequence has `x i < x (i - 1)`. -/
theorem IsValidSeq.lt_prev_of_lt_prefixMax {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x)
    (i : Fin n) (hi : 0 < i.1)
    (hlt : x i < prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    x i < x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ :=
  ((isValidSeq_iff x).mp hx).2.2.2 i hi hlt

/-- At a left-to-right maximum `i > 0` of a valid sequence, `x i = prefixMax x (i - 1) + 1`. -/
theorem IsValidSeq.eq_prefixMax_add_one_of_isLRMax {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x)
    {i : Fin n} (hi : 0 < i.1) (hlr : IsLRMax x i) :
    x i = prefixMax x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ + 1 :=
  le_antisymm (hx.le_prefixMax_succ i hi) (by simpa [IsLRMax, hi] using hlr)

/-- In a valid sequence, `prefixMax x i + 1` counts left-to-right maxima up to `i`. -/
theorem IsValidSeq.prefixMax_add_one_eq_card {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x)
    (i : Fin n) : prefixMax x i + 1 = ((lrMaxima x).filter (· ≤ i)).card := by
  rcases i with ⟨k, hk⟩; induction k with
  | zero =>
    have hset : (lrMaxima x).filter (· ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext j; simp only [Finset.mem_filter, mem_lrMaxima, Finset.mem_singleton]
      exact ⟨fun ⟨_, hj⟩ => Fin.ext (Nat.le_zero.mp hj),
        fun h => by subst h; exact ⟨isLRMax_zero hk x, le_rfl⟩⟩
    rw [prefixMax_zero, hx.zero_eq hk, hset, Finset.card_singleton]
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    by_cases hlr : IsLRMax x ⟨k + 1, hk⟩
    · have hmax : prefixMax x ⟨k + 1, hk⟩ = prefixMax x ⟨k, hk'⟩ + 1 := by
        rw [hlr.prefixMax_eq, hx.eq_prefixMax_add_one_of_isLRMax (Nat.succ_pos k) hlr]; rfl
      have hnot : (⟨k + 1, hk⟩ : Fin n) ∉ (lrMaxima x).filter (· ≤ ⟨k, hk'⟩) := by
        simp [Fin.le_def]
      have hset : (lrMaxima x).filter (· ≤ ⟨k + 1, hk⟩) =
          insert ⟨k + 1, hk⟩ ((lrMaxima x).filter (· ≤ ⟨k, hk'⟩)) := by
        ext j; simp only [Finset.mem_filter, mem_lrMaxima, Finset.mem_insert, Fin.le_def]
        refine ⟨fun ⟨hjlr, hjle⟩ => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le hjle with hjeq | hjlt
          · exact Or.inl (Fin.ext hjeq)
          · exact Or.inr ⟨hjlr, Nat.lt_succ_iff.mp hjlt⟩
        · rintro (rfl | ⟨hjlr, hjle⟩)
          · exact ⟨hlr, le_rfl⟩
          · exact ⟨hjlr, hjle.trans (Nat.le_succ k)⟩
      rw [hmax, hset, Finset.card_insert_of_notMem hnot, ih hk']
    · have hmax : prefixMax x ⟨k + 1, hk⟩ = prefixMax x ⟨k, hk'⟩ :=
        not_isLRMax_prefixMax_eq (Nat.succ_pos k) hlr
      have hset : (lrMaxima x).filter (· ≤ ⟨k + 1, hk⟩) =
          (lrMaxima x).filter (· ≤ ⟨k, hk'⟩) := by
        ext j; simp only [Finset.mem_filter, mem_lrMaxima, Fin.le_def]
        refine ⟨fun ⟨hjlr, hjle⟩ => ?_, fun ⟨hjlr, hjle⟩ => ⟨hjlr, hjle.trans (Nat.le_succ k)⟩⟩
        rcases Nat.eq_or_lt_of_le hjle with hjeq | hjlt
        · exact absurd ((Fin.ext hjeq : j = ⟨k + 1, hk⟩) ▸ hjlr) hlr
        · exact ⟨hjlr, Nat.lt_succ_iff.mp hjlt⟩
      rw [hmax, hset, ih hk']

/-- In a valid sequence, `prefixMax x (n - 1) + 1` equals `lrMaxCount x`. -/
theorem IsValidSeq.prefixMax_last_add_one {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) :
    prefixMax x ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩ + 1 = lrMaxCount x := by
  have h := hx.prefixMax_add_one_eq_card ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩
  have hfilt : (lrMaxima x).filter (· ≤ ⟨n - 1, Nat.sub_lt hx.pos Nat.zero_lt_one⟩) =
      lrMaxima x := by
    ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp, Fin.le_def]
    intro _; exact Nat.le_sub_one_of_lt j.2
  rwa [hfilt] at h

/-- In a valid sequence, `prefixMax x i ≤ i`. -/
theorem IsValidSeq.prefixMax_le_idx {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) (i : Fin n) :
    prefixMax x i ≤ i.1 := by
  have h := hx.prefixMax_add_one_eq_card i
  have hsub : (lrMaxima x).filter (· ≤ i) ⊆
      Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1) := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
  have him : (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)).image Fin.val ⊆
      Finset.range (i.1 + 1) := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hcard : ((lrMaxima x).filter (· ≤ i)).card ≤ i.1 + 1 := calc
    ((lrMaxima x).filter (· ≤ i)).card
        ≤ (Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)).card := Finset.card_le_card hsub
    _ = ((Finset.univ.filter (fun j : Fin n => j.1 ≤ i.1)).image Fin.val).card :=
          (Finset.card_image_of_injOn fun _ _ _ _ hab => Fin.ext hab).symm
    _ ≤ (Finset.range (i.1 + 1)).card := Finset.card_le_card him
    _ = i.1 + 1 := Finset.card_range _
  omega

/-- Every entry `x i` of a valid sequence satisfies `x i ≤ i`. -/
theorem IsValidSeq.le_idx {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) (i : Fin n) : x i ≤ i.1 :=
  (self_le_prefixMax x i).trans (hx.prefixMax_le_idx i)

/-- Every entry `x i` of a valid sequence satisfies `x i < n`. -/
theorem IsValidSeq.lt_len {n : ℕ} {x : Fin n → ℕ} (hx : IsValidSeq x) (i : Fin n) : x i < n :=
  Nat.lt_of_le_of_lt (hx.le_idx i) i.2

/-- The set $\mathcal{S}(n, k)$ of valid integer sequences of length `n` having `n - k`
left-to-right maxima. -/
def SeqSet (n k : ℕ) : Set (Fin n → ℕ) := {x | IsValidSeq x ∧ lrMaxCount x = n - k}

@[simp] theorem mem_seqSet_iff {n k : ℕ} {x : Fin n → ℕ} :
    x ∈ SeqSet n k ↔ IsValidSeq x ∧ lrMaxCount x = n - k := Iff.rfl

/-- Any sequence in `SeqSet n k` has positive length `0 < n`. -/
theorem SeqSet.pos {n k : ℕ} {x : Fin n → ℕ} (hx : x ∈ SeqSet n k) : 0 < n := hx.1.pos

/-- Any sequence in `SeqSet n k` satisfies `k < n`. -/
theorem SeqSet.k_lt_n {n k : ℕ} {x : Fin n → ℕ} (hx : x ∈ SeqSet n k) : k < n := by
  have hpos : 0 < lrMaxCount x := lrMaxCount_pos hx.1.pos x
  rw [hx.2] at hpos; exact Nat.sub_pos_iff_lt.mp hpos

/-- For `x ∈ SeqSet n k`, the final prefix maximum equals `n - 1 - k`. -/
theorem SeqSet.prefixMax_last {n k : ℕ} {x : Fin n → ℕ} (hx : x ∈ SeqSet n k) :
    prefixMax x ⟨n - 1, Nat.sub_lt (SeqSet.pos hx) Nat.zero_lt_one⟩ = n - 1 - k := by
  have h := hx.1.prefixMax_last_add_one; have hcnt : lrMaxCount x = n - k := hx.2
  have hk := SeqSet.k_lt_n hx; omega

/-- `Fintype` instance for `SeqSet n k` via embedding into `Fin n → Fin n`. -/
instance instFintypeSeqSet (n k : ℕ) : Fintype (SeqSet n k) :=
  Fintype.ofEquiv
    {f : Fin n → Fin n // IsValidSeq (fun i => (f i).1) ∧ lrMaxCount (fun i => (f i).1) = n - k}
    { toFun := fun f => ⟨fun i => (f.1 i).1, f.2⟩
      invFun := fun x => ⟨fun i => ⟨x.1 i, x.2.1.lt_len i⟩, x.2⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Fin.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

/-- The cardinality $S(n, k) = |\mathcal{S}(n, k)|$. -/
def SCount (n k : ℕ) : ℕ := Fintype.card (SeqSet n k)

/-- Definitional characterization of `SCount n k` as `Fintype.card (SeqSet n k)`. -/
theorem sCount_def (n k : ℕ) : SCount n k = Fintype.card (SeqSet n k) := rfl

@[simp] theorem sCount_zero_left (k : ℕ) : SCount 0 k = 0 := by
  rw [SCount, Fintype.card_eq_zero_iff]; exact ⟨fun x => Nat.lt_irrefl 0 (SeqSet.pos x.2)⟩

/-- When `n ≤ k`, `SeqSet n k` is empty so `SCount n k = 0`. -/
theorem sCount_eq_zero_of_le {n k : ℕ} (hle : n ≤ k) : SCount n k = 0 := by
  rw [SCount, Fintype.card_eq_zero_iff]; exact ⟨fun x => Nat.not_lt.mpr hle (SeqSet.k_lt_n x.2)⟩

/-- The type $\mathcal{S}(m)$ of valid sequences of arbitrary positive length having exactly `m`
left-to-right maxima. -/
def SeqMaxSet (m : ℕ) : Type := Σ n : ℕ, {x : Fin n → ℕ // IsValidSeq x ∧ lrMaxCount x = m}

/-- No valid sequence has `0` left-to-right maxima (`SeqMaxSet 0` is empty). -/
theorem isEmpty_seqMaxSet_zero : IsEmpty (SeqMaxSet 0) :=
  ⟨fun ⟨_, x, hx, hcnt⟩ => Nat.ne_of_gt (lrMaxCount_pos hx.pos x) hcnt⟩

/-- Extensionality for `SeqMaxSet m`. -/
theorem seqMaxSet_ext {m : ℕ} {a b : SeqMaxSet m} (h : a.1 = b.1)
    (hx : ∀ i : Fin a.1, a.2.1 i = b.2.1 (i.cast h)) : a = b := by
  rcases a with ⟨na, xa, hxa⟩; rcases b with ⟨nb, xb, hxb⟩; dsimp at h hx; subst h
  congr 1; exact Subtype.ext (funext hx)

/-- Extensionality for `Σ k : ℕ, SeqSet (m + k) k`. -/
theorem sigmaSeqSet_ext {m : ℕ} {a b : Σ k : ℕ, SeqSet (m + k) k} (h : a.1 = b.1)
    (hx : ∀ i : Fin (m + a.1), a.2.1 i = b.2.1 (i.cast (by rw [h]))) : a = b := by
  rcases a with ⟨ka, xa⟩; rcases b with ⟨kb, xb⟩; dsimp at h hx; subst h
  congr 1; exact Subtype.ext (funext hx)

/-- Transport `IsValidSeq` across a cast of sequence length. -/
theorem isValidSeq_cast {n n' : ℕ} (h : n' = n) {x : Fin n → ℕ} (hx : IsValidSeq x) :
    IsValidSeq (fun i : Fin n' => x (i.cast h)) := by subst h; exact hx

/-- Invariance of `lrMaxCount` under a cast of sequence length. -/
theorem lrMaxCount_cast {n n' : ℕ} (h : n' = n) (x : Fin n → ℕ) :
    lrMaxCount (fun i : Fin n' => x (i.cast h)) = lrMaxCount x := by subst h; rfl

/-- Equivalence between valid sequences with `m` left-to-right maxima and the disjoint union
$\bigsqcup_{k \ge 0} \mathcal{S}(m + k, k)$. -/
def seqMaxSetEquivSigma (m : ℕ) : SeqMaxSet m ≃ Σ k : ℕ, SeqSet (m + k) k where
  toFun := fun ⟨n, x, hx, hcnt⟩ =>
    let k := n - m
    have hmn : m ≤ n := hcnt ▸ lrMaxCount_le x
    have hnk : m + k = n := Nat.add_sub_cancel' hmn
    ⟨k, fun i => x (i.cast hnk),
      ⟨by exact isValidSeq_cast hnk hx, by rw [lrMaxCount_cast hnk x, hcnt, Nat.add_sub_cancel]⟩⟩
  invFun := fun ⟨k, x⟩ => ⟨m + k, x.1, x.2.1, by simpa [Nat.add_sub_cancel] using x.2.2⟩
  left_inv := fun ⟨n, x, hx, hcnt⟩ => by
    exact seqMaxSet_ext (Nat.add_sub_cancel' (hcnt ▸ lrMaxCount_le x)) (fun _ => rfl)
  right_inv := fun ⟨k, x⟩ => by exact sigmaSeqSet_ext (Nat.add_sub_self_left m k) (fun _ => rfl)

end ValidSequences

section BlockDecomposition

/-- A block $w_j$ between left-to-right maximum $j$ and $j + 1$: an initial decreasing list in
$\{0, \ldots, j - 1\}$ followed by zero or more occurrences of $j$ each paired with a decreasing
list in $\{0, \ldots, j - 1\}$. -/
abbrev SeqBlock (j : ℕ) : Type := Finset (Fin j) × List (Finset (Fin j))

/-- Full block decomposition of a sequence with `m + 1` left-to-right maxima `0, 1, ..., m`. -/
abbrev SeqDecomp (m : ℕ) : Type := (j : Fin (m + 1)) → SeqBlock j.1

/-- Total length of a block $w_j$ represented by `b : SeqBlock j`. -/
def blockWeight {j : ℕ} (b : SeqBlock j) : ℕ := b.1.card + (b.2.map (fun s => s.card + 1)).sum

/-- Total number of non-maximum elements across all blocks `0, ..., m`. -/
def decompWeight {m : ℕ} (d : SeqDecomp m) : ℕ := ∑ j : Fin (m + 1), blockWeight (d j)

/-- Strictly descending list of natural numbers corresponding to `s : Finset (Fin j)`. -/
def descList {j : ℕ} (s : Finset (Fin j)) : List ℕ := (s.sort (· ≥ ·)).map Fin.val
private theorem length_descList {j : ℕ} (s : Finset (Fin j)) : (descList s).length = s.card := by
  simp [descList, Finset.length_sort]
private theorem descList_empty {j : ℕ} : descList (∅ : Finset (Fin j)) = [] := by
  simp [descList, Finset.sort_empty]
private theorem descList_insert {j : ℕ} {a : Fin j} {s : Finset (Fin j)}
    (ha : ∀ b ∈ s, b < a) : descList (insert a s) = a.1 :: descList s := by
  have h1 : ∀ b ∈ s, a ≥ b := fun b hb => le_of_lt (ha b hb)
  have h2 : a ∉ s := fun hmem => Nat.lt_irrefl a.1 (ha a hmem)
  simp [descList, Finset.sort_insert (· ≥ ·) h1 h2]
/-- Expands a block `b : SeqBlock j` into the sublist $w_j$. -/
def decodeBlock (j : ℕ) (b : SeqBlock j) : List ℕ :=
  descList b.1 ++ b.2.flatMap (fun s => j :: descList s)
private theorem length_decodeBlock (j : ℕ) (b : SeqBlock j) :
    (decodeBlock j b).length = blockWeight b := by
  simp only [decodeBlock, blockWeight, List.length_append, length_descList, List.length_flatMap]
  congr 1; simp [length_descList]

/-- Encodes a valid block sublist $w_j$ into `SeqBlock j`. -/
def encodeBlock (j : ℕ) : List ℕ → SeqBlock j
  | [] => (∅, [])
  | a :: rest =>
    let res := encodeBlock j rest
    if h : a < j then (insert ⟨a, h⟩ res.1, res.2) else (∅, res.1 :: res.2)

private theorem encodeBlock_nodup_map_append {j : ℕ} (l : List (Fin j)) (hl : l.Nodup)
    (tail : List ℕ) (h0 : (encodeBlock j tail).1 = ∅) :
    encodeBlock j (l.map Fin.val ++ tail) = (l.toFinset, (encodeBlock j tail).2) := by
  induction l with
  | nil => simp only [List.map_nil, List.nil_append, List.toFinset_nil]; exact Prod.ext h0 rfl
  | cons a l' ih =>
    have hrec := ih (List.nodup_cons.mp hl).2
    simp only [List.map_cons, List.cons_append, encodeBlock, hrec, dite_eq_left a.2,
      List.toFinset_cons]

private theorem encodeBlock_flatMap {j : ℕ} (l : List (Finset (Fin j))) :
    encodeBlock j (l.flatMap (fun s => j :: descList s)) = (∅, l) := by
  induction l with
  | nil => simp [encodeBlock]
  | cons s l' ih =>
    simp only [List.flatMap_cons, List.cons_append]
    have hinner : encodeBlock j (descList s ++ l'.flatMap (fun s => j :: descList s)) =
        (s, l') := by
      have ih1 : (encodeBlock j (l'.flatMap (fun s => j :: descList s))).1 = ∅ := by rw [ih]
      have ih2 : (encodeBlock j (l'.flatMap (fun s => j :: descList s))).2 = l' := by rw [ih]
      rw [descList, encodeBlock_nodup_map_append (s.sort (· ≥ ·)) (s.sort_nodup _) _ ih1,
        Finset.sort_toFinset, ih2]
    rw [encodeBlock, hinner, dite_eq_right (not_lt.mpr le_rfl)]

private theorem encodeBlock_decodeBlock (j : ℕ) (b : SeqBlock j) :
    encodeBlock j (decodeBlock j b) = b := by
  rcases b with ⟨s₀, l⟩
  have hl := encodeBlock_flatMap l
  have hl1 : (encodeBlock j (l.flatMap (fun s => j :: descList s))).1 = ∅ := by rw [hl]
  have hl2 : (encodeBlock j (l.flatMap (fun s => j :: descList s))).2 = l := by rw [hl]
  rw [decodeBlock, descList,
    encodeBlock_nodup_map_append (s₀.sort (· ≥ ·)) (s₀.sort_nodup _) _ hl1,
    Finset.sort_toFinset, hl2]

private def ValidBlockList (j : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | prev, a :: rest => a ≤ j ∧ (a < j → a < prev) ∧ ValidBlockList j a rest

private theorem mem_le_of_validBlockList {j prev : ℕ} {w : List ℕ}
    (hw : ValidBlockList j prev w) : ∀ z ∈ w, z ≤ j := by
  induction w generalizing prev with
  | nil => intro z hz; cases hz
  | cons a rest ih =>
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz
    · exact hw.1
    · exact ih hw.2.2 z hz

private theorem decodeBlock_encodeBlock_aux (j : ℕ) :
    ∀ (w : List ℕ) (prev : ℕ), ValidBlockList j prev w →
      decodeBlock j (encodeBlock j w) = w ∧ ∀ y ∈ (encodeBlock j w).1, y.1 < prev
  | [], _, _ => ⟨by simp [encodeBlock, decodeBlock, descList_empty],
      fun _ hy => by simp [encodeBlock] at hy⟩
  | a :: rest, prev, ⟨hle, hlt, hrest⟩ => by
    have ih := decodeBlock_encodeBlock_aux j rest a hrest
    by_cases ha : a < j
    · have hprev : a < prev := hlt ha
      have henc : encodeBlock j (a :: rest) =
          (insert ⟨a, ha⟩ (encodeBlock j rest).1, (encodeBlock j rest).2) := by
        simp [encodeBlock, ha]
      rw [henc]
      refine ⟨?_, fun y hy => ?_⟩
      · have hdesc := descList_insert (a := ⟨a, ha⟩) fun b hb => ih.2 b hb
        simp only [decodeBlock, hdesc, List.cons_append]
        exact congrArg (a :: ·) (by simpa [decodeBlock] using ih.1)
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hprev
        · exact (ih.2 y hy').trans hprev
    · have haj : a = j := Nat.le_antisymm hle (Nat.not_lt.mp ha)
      have henc : encodeBlock j (a :: rest) =
          (∅, (encodeBlock j rest).1 :: (encodeBlock j rest).2) := by
        simp [encodeBlock, ha]
      rw [henc]
      refine ⟨?_, fun _ hy => by simp at hy⟩
      simp only [decodeBlock, descList_empty, List.nil_append, List.flatMap_cons, List.cons_append]
      rw [haj]; exact congrArg (j :: ·) (by simpa [decodeBlock] using ih.1)

private theorem decodeBlock_encodeBlock {j prev : ℕ} {w : List ℕ}
    (hw : ValidBlockList j prev w) : decodeBlock j (encodeBlock j w) = w :=
  (decodeBlock_encodeBlock_aux j w prev hw).1

private theorem pairwise_gt_sort {j : ℕ} (s : Finset (Fin j)) :
    (s.sort (· ≥ ·)).Pairwise (· > ·) :=
  ((s.pairwise_sort (· ≥ ·)).and (s.sort_nodup (· ≥ ·))).imp fun ⟨hge, hne⟩ =>
    lt_of_le_of_ne hge hne.symm

private theorem validBlockList_head_j {j prev : ℕ} {tail : List ℕ}
    (htail : ValidBlockList j j tail) (hs : tail = [] ∨ ∃ t, tail = j :: t) :
    ValidBlockList j prev tail := by
  rcases hs with rfl | ⟨t, rfl⟩
  · trivial
  · exact ⟨le_rfl, fun hj => absurd hj (Nat.lt_irrefl j), htail.2.2⟩

private theorem validBlockList_desc_append {j : ℕ} (l : List (Fin j)) (prev : ℕ) (tail : List ℕ)
    (hpw : l.Pairwise (· > ·)) (hbound : ∀ y ∈ l, y.1 < prev)
    (htail : ValidBlockList j j tail) (hs : tail = [] ∨ ∃ t, tail = j :: t) :
    ValidBlockList j prev (l.map Fin.val ++ tail) := by
  induction l generalizing prev with
  | nil => simpa using validBlockList_head_j htail hs
  | cons a l' ih =>
    rw [List.pairwise_cons] at hpw
    exact ⟨a.2.le, fun _ => hbound a List.mem_cons_self, ih a.1 hpw.2 (fun y hy => hpw.1 y hy)⟩

private theorem validBlockList_flatMap {j : ℕ} (l : List (Finset (Fin j))) :
    ValidBlockList j j (l.flatMap (fun s => j :: descList s)) ∧
      (l.flatMap (fun s => j :: descList s) = [] ∨
        ∃ t, l.flatMap (fun s => j :: descList s) = j :: t) := by
  induction l with
  | nil => exact ⟨trivial, Or.inl rfl⟩
  | cons s l' ih =>
    simp only [List.flatMap_cons, List.cons_append]
    have hdesc := validBlockList_desc_append (s.sort (· ≥ ·)) j _
      (pairwise_gt_sort s) (fun y _ => y.2) ih.1 ih.2
    exact ⟨⟨le_rfl, fun hj => absurd hj (Nat.lt_irrefl j), hdesc⟩, Or.inr ⟨_, rfl⟩⟩

private theorem validBlockList_decodeBlock (j : ℕ) (b : SeqBlock j) :
    ValidBlockList j j (decodeBlock j b) := by
  have hl := validBlockList_flatMap b.2
  exact validBlockList_desc_append (b.1.sort (· ≥ ·)) j _
    (pairwise_gt_sort b.1) (fun y _ => y.2) hl.1 hl.2

private def ValidFrom : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | cur, prev, a :: rest =>
      a ≤ cur + 1 ∧ (a < cur → a < prev) ∧ ValidFrom (max cur a) a rest

private def lrCountFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | cur, a :: rest => (if cur < a then 1 else 0) + lrCountFrom (max cur a) rest

private theorem validFrom_append_of_gt {cur : ℕ} {w t : List ℕ}
    (hw : ∀ z ∈ w, z ≤ cur) (ht : ∀ a t', t = a :: t' → cur < a) :
    ∀ prev : ℕ, ValidFrom cur prev (w ++ t) ↔ ValidBlockList cur prev w ∧ ValidFrom cur cur t := by
  induction w with
  | nil =>
    intro prev; cases t with
    | nil => simp [ValidFrom, ValidBlockList]
    | cons a t' =>
      have hgt : cur < a := ht a t' rfl
      simp only [List.nil_append, ValidFrom, ValidBlockList, true_and]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, fun h => absurd h (not_lt.mpr hgt.le), h3⟩,
        fun ⟨h1, _, h3⟩ => ⟨h1, fun h => absurd h (not_lt.mpr hgt.le), h3⟩⟩
  | cons b w' ih =>
    intro prev
    have hb : b ≤ cur := hw b List.mem_cons_self
    have hmax : max cur b = cur := max_eq_left hb
    simp only [List.cons_append, ValidFrom, ValidBlockList, hmax]
    rw [ih (fun z hz => hw z (List.mem_cons_of_mem b hz)) b]
    have hble : b ≤ cur + 1 := Nat.le_succ_of_le hb; tauto

private theorem lrCountFrom_append {cur : ℕ} {w t : List ℕ} (hw : ∀ z ∈ w, z ≤ cur) :
    lrCountFrom cur (w ++ t) = lrCountFrom cur t := by
  induction w with
  | nil => simp
  | cons b w' ih =>
    have hb : b ≤ cur := hw b List.mem_cons_self
    simp only [List.cons_append, lrCountFrom, max_eq_left hb,
      ih (fun z hz => hw z (List.mem_cons_of_mem b hz))]
    split_ifs with h
    · exact absurd h (not_lt.mpr hb)
    · exact zero_add _
private theorem dropWhile_head_not {p : ℕ → Bool} {l : List ℕ} {a : ℕ} {t : List ℕ}
    (h : l.dropWhile p = a :: t) : p a = false := by
  induction l with
  | nil => simp at h
  | cons b l' ih =>
    simp only [List.dropWhile_cons] at h
    cases hpb : p b
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h; exact h.1 ▸ hpb
    · simp only [hpb, ↓reduceIte] at h; exact ih h
/-- Splits a valid sequence tail after `0` into the blocks $w_0, w_1, \ldots, w_m$. -/
def extractBlocks (cur : ℕ) (rest : List ℕ) : List (List ℕ) :=
  match h : rest.dropWhile (· ≤ cur) with
  | [] => [rest.takeWhile (· ≤ cur)]
  | _ :: tail' => rest.takeWhile (· ≤ cur) :: extractBlocks (cur + 1) tail'
termination_by rest.length
decreasing_by
  have hsuf : (rest.dropWhile (· ≤ cur)).length ≤ rest.length :=
    (List.dropWhile_suffix _).length_le
  rw [h, List.length_cons] at hsuf; omega
private theorem extractBlocks_nil {cur : ℕ} {rest : List ℕ}
    (h : rest.dropWhile (· ≤ cur) = []) :
    extractBlocks cur rest = [rest.takeWhile (· ≤ cur)] := by
  rw [extractBlocks.eq_1]; split <;> simp_all
private theorem extractBlocks_cons {cur : ℕ} {rest : List ℕ} {a : ℕ} {tail' : List ℕ}
    (h : rest.dropWhile (· ≤ cur) = a :: tail') :
    extractBlocks cur rest = rest.takeWhile (· ≤ cur) :: extractBlocks (cur + 1) tail' := by
  rw [extractBlocks.eq_1]; split <;> simp_all
/-- Reconstructs the tail after `0` from the blocks $w_0, w_1, \ldots, w_m$. -/
def concatBlocks : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [w] => w
  | cur, w :: ws => w ++ (cur + 1) :: concatBlocks (cur + 1) ws
private theorem concatBlocks_cons_cons (cur : ℕ) (w u : List ℕ) (us : List (List ℕ)) :
    concatBlocks cur (w :: u :: us) = w ++ (cur + 1) :: concatBlocks (cur + 1) (u :: us) := rfl
private theorem extractBlocks_ne_nil (cur : ℕ) (rest : List ℕ) : extractBlocks cur rest ≠ [] := by
  rw [extractBlocks.eq_1]; split <;> simp

private theorem extractBlocks_props :
    ∀ (n : ℕ) (cur prev : ℕ) (rest : List ℕ), rest.length ≤ n → ValidFrom cur prev rest →
      concatBlocks cur (extractBlocks cur rest) = rest ∧
      (extractBlocks cur rest).length = 1 + lrCountFrom cur rest ∧
      ∀ j : Fin (extractBlocks cur rest).length,
        ValidBlockList (cur + j.1) (if j.1 = 0 then prev else cur + j.1)
          (extractBlocks cur rest)[j] := by
  intro n; induction n with
  | zero =>
    intro cur prev rest hlen _
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    have hnil := extractBlocks_nil (cur := cur) (rest := []) rfl
    simp [hnil, concatBlocks, lrCountFrom, ValidBlockList]
  | succ n ih =>
    intro cur prev rest hlen hvalid
    let w := rest.takeWhile (· ≤ cur)
    have hsplit : w ++ rest.dropWhile (· ≤ cur) = rest := List.takeWhile_append_dropWhile
    have hw_le : ∀ z ∈ w, z ≤ cur := fun z hz => by simpa [w] using List.mem_takeWhile_imp hz
    cases htail : rest.dropWhile (· ≤ cur) with
    | nil =>
      have hrest_eq : rest = w := by simpa [htail] using hsplit.symm
      have hext : extractBlocks cur rest = [w] := extractBlocks_nil htail
      have hvb : ValidBlockList cur prev w :=
        ((validFrom_append_of_gt (t := []) hw_le (fun _ _ h => by cases h) prev).mp
          (by simpa [hrest_eq] using hvalid)).1
      refine ⟨by rw [hext, concatBlocks, hrest_eq], ?_, ?_⟩
      · rw [hext, hrest_eq]
        have hcnt : lrCountFrom cur w = 0 := by
          simpa [lrCountFrom] using lrCountFrom_append (t := []) hw_le
        simp [hcnt]
      · intro j; have hlen1 : (extractBlocks cur rest).length = 1 := by simp [hext]
        have hj0 : j.1 = 0 := by omega
        have hget : (extractBlocks cur rest)[j] = w := by simp [hext]
        simp only [hj0, Nat.add_zero, ↓reduceIte, hget]; exact hvb
    | cons a tail' =>
      have hgt : cur < a := by simpa using dropWhile_head_not htail
      have hrest_eq : rest = w ++ a :: tail' := by simpa [htail] using hsplit.symm
      have happ := (validFrom_append_of_gt (t := a :: tail') hw_le
        (fun _ _ h => by cases h; exact hgt) prev).mp (by simpa [hrest_eq] using hvalid)
      rcases happ with ⟨hvb, _, _, htail'_valid⟩
      have ha_eq : a = cur + 1 := by omega
      subst ha_eq
      have hmax : max cur (cur + 1) = cur + 1 := max_eq_right (Nat.le_succ cur)
      rw [hmax] at htail'_valid
      have hlen' : tail'.length ≤ n := by
        have h1 : (w ++ (cur + 1) :: tail').length = rest.length :=
          congrArg List.length hrest_eq.symm
        simp only [List.length_append, List.length_cons] at h1; omega
      obtain ⟨ih_concat, ih_len, ih_vb⟩ := ih (cur + 1) (cur + 1) tail' hlen' htail'_valid
      have hext : extractBlocks cur rest = w :: extractBlocks (cur + 1) tail' :=
        extractBlocks_cons htail
      refine ⟨?_, ?_, ?_⟩
      · rw [hext]
        cases hx : extractBlocks (cur + 1) tail' with
        | nil => exact absurd hx (extractBlocks_ne_nil (cur + 1) tail')
        | cons u us => rw [concatBlocks_cons_cons, ← hx, ih_concat, hrest_eq]
      · rw [hext, List.length_cons, ih_len, hrest_eq, lrCountFrom_append hw_le]
        simp only [lrCountFrom, hgt, ↓reduceIte, hmax]; omega
      · intro j; rcases j with ⟨k, hk⟩; cases k with
        | zero => simp only [hext, Nat.add_zero, ↓reduceIte]; exact hvb
        | succ k =>
          have hk' : k < (extractBlocks (cur + 1) tail').length := by
            rw [hext, List.length_cons] at hk; exact Nat.lt_of_succ_lt_succ hk
          have hsub := ih_vb ⟨k, hk'⟩
          simp only [hext, Nat.succ_ne_zero, ↓reduceIte]
          have hadd : cur + (k + 1) = cur + 1 + k := by omega
          rw [hadd]; split_ifs at hsub with hk0
          · subst hk0; exact hsub
          · exact hsub

private theorem concatBlocks_props :
    ∀ (ws : List (List ℕ)) (cur prev : ℕ), ws ≠ [] →
      (∀ j : Fin ws.length,
        ValidBlockList (cur + j.1) (if j.1 = 0 then prev else cur + j.1) ws[j]) →
      extractBlocks cur (concatBlocks cur ws) = ws ∧
      ValidFrom cur prev (concatBlocks cur ws) ∧
      lrCountFrom cur (concatBlocks cur ws) + 1 = ws.length := by
  intro ws; induction ws with
  | nil => intro _ _ hne _; exact absurd rfl hne
  | cons w ws' ih =>
    intro cur prev _ hvb
    have hw_vb : ValidBlockList cur prev w := by simpa using hvb ⟨0, by simp⟩
    have hw_le : ∀ z ∈ w, z ≤ cur := mem_le_of_validBlockList hw_vb
    cases ws' with
    | nil =>
      have htw : w.takeWhile (· ≤ cur) = w :=
        List.takeWhile_eq_self_iff.mpr fun z hz => by simp [hw_le z hz]
      have hdw : w.dropWhile (· ≤ cur) = [] :=
        List.dropWhile_eq_nil_iff.mpr fun z hz => by simp [hw_le z hz]
      have hext : extractBlocks cur w = [w] := by rw [extractBlocks_nil hdw, htw]
      have hvf : ValidFrom cur prev w := by
        simpa using (validFrom_append_of_gt (t := []) hw_le (fun _ _ h => by cases h) prev).mpr
          ⟨hw_vb, trivial⟩
      have hlrc : lrCountFrom cur w = 0 := by
        simpa [lrCountFrom] using lrCountFrom_append (t := []) hw_le
      exact ⟨hext, hvf, by simp [concatBlocks, hlrc]⟩
    | cons w' ws'' =>
      have hvb' : ∀ j : Fin (w' :: ws'').length,
          ValidBlockList (cur + 1 + j.1) (if j.1 = 0 then cur + 1 else cur + 1 + j.1)
            (w' :: ws'')[j] := fun j => by
        have hadd : cur + (j.1 + 1) = cur + 1 + j.1 := by omega
        have hif : (if j.1 = 0 then cur + 1 else cur + 1 + j.1) = cur + 1 + j.1 := by
          split_ifs <;> omega
        rw [hif, ← hadd]; simpa using hvb j.succ
      obtain ⟨ih_ext, ih_vf, ih_lrc⟩ := ih (cur + 1) (cur + 1) (by simp) hvb'
      let rest' := concatBlocks (cur + 1) (w' :: ws'')
      have hconcat : concatBlocks cur (w :: w' :: ws'') = w ++ (cur + 1) :: rest' := rfl
      rw [hconcat]
      have htw : (w ++ (cur + 1) :: rest').takeWhile (· ≤ cur) = w := by
        rw [List.takeWhile_append_of_pos (fun z hz => by simp [hw_le z hz])]; simp
      have hdw : (w ++ (cur + 1) :: rest').dropWhile (· ≤ cur) = (cur + 1) :: rest' := by
        rw [List.dropWhile_append_of_pos (fun z hz => by simp [hw_le z hz])]; simp
      have hext : extractBlocks cur (w ++ (cur + 1) :: rest') = w :: w' :: ws'' := by
        rw [extractBlocks_cons hdw, htw, ih_ext]
      have hvf_tail : ValidFrom cur cur ((cur + 1) :: rest') :=
        ⟨le_rfl, fun h => absurd h (by omega),
          by simpa [max_eq_right (Nat.le_succ cur)] using ih_vf⟩
      have hvf : ValidFrom cur prev (w ++ (cur + 1) :: rest') :=
        (validFrom_append_of_gt (t := (cur + 1) :: rest') hw_le (fun a t' h => by
          simp only [List.cons.injEq] at h; omega) prev).mpr ⟨hw_vb, hvf_tail⟩
      have hlrc : lrCountFrom cur (w ++ (cur + 1) :: rest') + 1 = (w :: w' :: ws'').length := by
        have hlrc' : lrCountFrom (cur + 1) rest' + 1 = ws''.length + 1 := by
          simpa [List.length_cons] using ih_lrc
        rw [lrCountFrom_append hw_le, lrCountFrom]
        split_ifs with h
        · rw [max_eq_right (Nat.le_succ cur), Nat.succ_eq_add_one]
          simp only [List.length_cons] at hlrc' ⊢; omega
        · exact absurd (Nat.lt_succ_self cur) h
      exact ⟨hext, hvf, hlrc⟩

private theorem prefixMax_cons_succ {n : ℕ} (init : ℕ) (y : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    prefixMax (Fin.cons (max init (y 0)) (fun k : Fin n => y k.succ)) j =
      prefixMax (Fin.cons init y) j.succ := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    have hj0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
    rw [hj0, prefixMax_finSucc, prefixMax_zero_fin, Fin.cons_zero, Fin.cons_succ]; rfl
  | succ k ih =>
    simp only [prefixMax_succ]; rw [ih (Nat.lt_of_succ_lt hk)]; rfl

private theorem validFrom_ofFn_iff :
    ∀ (n : ℕ) (init prev : ℕ) (y : Fin n → ℕ),
      ValidFrom init prev (List.ofFn y) ↔
        (∀ i : Fin n, y i ≤ prefixMax (Fin.cons init y) i.castSucc + 1) ∧
        (∀ i : Fin n, y i < prefixMax (Fin.cons init y) i.castSucc →
          y i < if _ : 0 < i.1 then
            y ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else prev) := by
  intro n; induction n with
  | zero => intro init prev y; simp [ValidFrom]
  | succ n ih =>
    intro init prev y; rw [List.ofFn_succ, ValidFrom]
    have ih' := ih (max init (y 0)) (y 0) (fun k : Fin n => y k.succ)
    constructor
    · rintro ⟨h0le, h0lt, hrest⟩; obtain ⟨h1, h2⟩ := ih'.mp hrest
      refine ⟨Fin.cases h0le (fun k => ?_), Fin.cases (fun hlt => h0lt (by simpa using hlt))
        (fun k hlt => ?_)⟩
      · have hk := h1 k; rwa [prefixMax_cons_succ, ← Fin.castSucc_succ] at hk
      · have hk := h2 k (by rwa [prefixMax_cons_succ, ← Fin.castSucc_succ])
        rcases k with ⟨m, hm⟩; cases m <;> simpa using hk
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1 0, fun hlt => by simpa using h2 0 hlt, ih'.mpr ⟨?_, ?_⟩⟩
      · intro k; have hk := h1 k.succ; rwa [Fin.castSucc_succ, ← prefixMax_cons_succ] at hk
      · intro k hlt; have hk := h2 k.succ (by rwa [Fin.castSucc_succ, ← prefixMax_cons_succ])
        rcases k with ⟨m, hm⟩; cases m <;> simpa using hk

private theorem lrCountFrom_ofFn :
    ∀ (n : ℕ) (init : ℕ) (y : Fin n → ℕ),
      lrCountFrom init (List.ofFn y) =
        (Finset.univ.filter
          (fun i : Fin n => prefixMax (Fin.cons init y) i.castSucc < y i)).card := by
  intro n; induction n with
  | zero => intro init y; simp [lrCountFrom]
  | succ n ih =>
    intro init y
    rw [List.ofFn_succ, lrCountFrom, ih (max init (y 0)) (fun k : Fin n => y k.succ),
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, prefixMax_zero_fin, Fin.cons_zero, Fin.castSucc_succ]
    congr 1; exact Finset.sum_congr rfl fun k _ => by simp [prefixMax_cons_succ]

private theorem isValidSeq_iff_validFrom {n : ℕ} (x : Fin (n + 1) → ℕ) :
    IsValidSeq x ↔ x 0 = 0 ∧ ValidFrom 0 0 (List.ofFn (fun i : Fin n => x i.succ)) := by
  let y : Fin n → ℕ := fun i => x i.succ
  have hcons : Fin.cons (x 0) y = x := Fin.cons_self_tail x
  have hcs (j : Fin n) :
      (⟨j.succ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.succ.2⟩ : Fin (n + 1)) = j.castSucc :=
    Fin.ext rfl
  constructor
  · intro hx; have hx0 : x 0 = 0 := hx.zero_eq (Nat.succ_pos n)
    have hcons0 : Fin.cons 0 y = x := hx0 ▸ hcons
    refine ⟨hx0, (validFrom_ofFn_iff n 0 0 y).mpr ⟨?_, ?_⟩⟩
    · intro i; have hb := hx.le_prefixMax_succ i.succ (Nat.succ_pos i.1)
      rw [hcs i] at hb; simpa [y, hcons0] using hb
    · intro i hlt
      have hd := hx.lt_prev_of_lt_prefixMax i.succ (Nat.succ_pos i.1)
        (by rw [hcs i]; simpa [y, hcons0] using hlt)
      rw [hcs i] at hd; rcases i with ⟨k, hk⟩
      cases k with
      | zero => simp [hx0] at hd
      | succ _ => simpa [y] using hd
  · rintro ⟨hx0, hvf⟩
    obtain ⟨h1, h2⟩ := (validFrom_ofFn_iff n 0 0 y).mp hvf
    have hcons0 : Fin.cons 0 y = x := hx0 ▸ hcons; rw [hcons0] at h1 h2
    refine IsValidSeq.mk (Nat.succ_pos n) hx0 (fun i hi => ?_) (fun i hi hlt => ?_)
    · rcases i with ⟨k, hk⟩; cases k with
      | zero => cases hi
      | succ k =>
        let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hp : (⟨(⟨k + 1, hk⟩ : Fin (n + 1)).1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin (n + 1)) = j.castSucc := Fin.ext rfl
        rw [hp]; simpa [y, j] using h1 j
    · rcases i with ⟨k, hk⟩; cases k with
      | zero => cases hi
      | succ k =>
        let j : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hp : (⟨(⟨k + 1, hk⟩ : Fin (n + 1)).1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩ : Fin (n + 1)) = j.castSucc := Fin.ext rfl
        rw [hp] at hlt ⊢
        have hj := h2 j (by simpa [y, j] using hlt)
        cases k with
        | zero => simp [y, j] at hj
        | succ k' => simpa [y, j] using hj

private theorem lrMaxCount_eq_one_add {n : ℕ} (x : Fin (n + 1) → ℕ) :
    lrMaxCount x = 1 + lrCountFrom (x 0) (List.ofFn (fun i : Fin n => x i.succ)) := by
  have hcons : Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := Fin.cons_self_tail x
  rw [lrCountFrom_ofFn, hcons, lrMaxCount, lrMaxima, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ]
  simp only [isLRMax_zero_fin, ↓reduceIte, isLRMax_finSucc]

private theorem length_concatBlocks (cur : ℕ) (ws : List (List ℕ)) (hne : ws ≠ []) :
    (concatBlocks cur ws).length + 1 = ws.length + (ws.map List.length).sum := by
  induction ws generalizing cur with
  | nil => exact absurd rfl hne
  | cons w ws' ih =>
    cases ws' with
    | nil => simp [concatBlocks, Nat.add_comm]
    | cons w' ws'' =>
      simp only [concatBlocks, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      have h := ih (cur + 1) (by simp)
      simp only [List.length_cons, List.map_cons, List.sum_cons] at h; omega

/-- Expands a decomposition `d : SeqDecomp m` into a flat `List ℕ`. -/
def decompToList (m : ℕ) (d : SeqDecomp m) : List ℕ :=
  0 :: concatBlocks 0 (List.ofFn (fun j : Fin (m + 1) => decodeBlock j.1 (d j)))

private theorem length_decompToList (m : ℕ) (d : SeqDecomp m) :
    (decompToList m d).length = m + 1 + decompWeight d := by
  let ws := List.ofFn (fun j : Fin (m + 1) => decodeBlock j.1 (d j))
  have hlen := length_concatBlocks 0 ws (by simp [ws])
  have hws_len : ws.length = m + 1 := by simp [ws]
  have hws_sum : (ws.map List.length).sum = decompWeight d := by
    simp only [ws, List.map_ofFn, Function.comp_def, length_decodeBlock,
      List.sum_ofFn, decompWeight]
  dsimp only [ws] at hlen hws_len hws_sum; simp only [decompToList, List.length_cons]; omega

private theorem decomp_ws_vb (m : ℕ) (d : SeqDecomp m) :
    ∀ j : Fin (List.ofFn (fun k : Fin (m + 1) => decodeBlock k.1 (d k))).length,
      ValidBlockList (0 + j.1) (if j.1 = 0 then 0 else 0 + j.1)
        (List.ofFn (fun k : Fin (m + 1) => decodeBlock k.1 (d k)))[j] := by
  intro j; have hj : j.1 < m + 1 := by simpa using j.2
  have h1 : 0 + j.1 = j.1 := Nat.zero_add j.1
  rw [h1]; simp only [Fin.getElem_fin, List.getElem_ofFn]
  have hif : (if j.1 = 0 then 0 else j.1) = j.1 := by split_ifs <;> omega
  rw [hif]; exact validBlockList_decodeBlock j.1 (d ⟨j.1, hj⟩)

/-- Reindexes `Fin (m + k + 1) → ℕ` to `Fin (m + 1 + k) → ℕ`. -/
def shiftSeq {m k : ℕ} (x : Fin (m + 1 + k) → ℕ) : Fin (m + k + 1) → ℕ :=
  fun i => x (i.cast (Nat.add_right_comm m k 1))

private theorem isValidSeq_shiftSeq {m k : ℕ} (x : Fin (m + 1 + k) → ℕ) :
    IsValidSeq (shiftSeq x) ↔ IsValidSeq x :=
  ⟨fun h => isValidSeq_cast (Nat.add_right_comm m 1 k) h,
   fun h => isValidSeq_cast (Nat.add_right_comm m k 1) h⟩

private theorem lrMaxCount_shiftSeq {m k : ℕ} (x : Fin (m + 1 + k) → ℕ) :
    lrMaxCount (shiftSeq x) = lrMaxCount x :=
  lrMaxCount_cast (Nat.add_right_comm m k 1) x

private theorem extractBlocks_seq_props {m k : ℕ} (x : Fin (m + 1 + k) → ℕ)
    (hx : IsValidSeq x) (hcnt : lrMaxCount x = m + 1 + k - k) :
    let rest := List.ofFn (fun i : Fin (m + k) => shiftSeq x i.succ)
    concatBlocks 0 (extractBlocks 0 rest) = rest ∧ (extractBlocks 0 rest).length = m + 1 ∧
    ∀ j : Fin (extractBlocks 0 rest).length, ValidBlockList j.1 j.1 (extractBlocks 0 rest)[j] := by
  intro rest
  have hx' : IsValidSeq (shiftSeq x) := (isValidSeq_shiftSeq x).mpr hx
  have hx0 : shiftSeq x 0 = 0 := hx'.zero_eq (Nat.succ_pos _)
  have hvf : ValidFrom 0 0 rest := ((isValidSeq_iff_validFrom (shiftSeq x)).mp hx').2
  have hprops := extractBlocks_props rest.length 0 0 rest le_rfl hvf
  have hcnt' : 1 + lrCountFrom 0 rest = m + 1 := by
    have h1 := lrMaxCount_eq_one_add (shiftSeq x)
    rw [hx0, lrMaxCount_shiftSeq, hcnt] at h1
    change m + 1 + k - k = 1 + lrCountFrom 0 rest at h1; omega
  refine ⟨hprops.1, by rw [hprops.2.1]; omega, fun j => ?_⟩
  have hvb := hprops.2.2 j; simp only [Nat.zero_add] at hvb
  split_ifs at hvb with hj0
  · convert hvb
  · exact hvb

private theorem decompToList_rest {m k : ℕ} (d : SeqDecomp m) (hd : decompWeight d = k) :
    let x : Fin (m + 1 + k) → ℕ :=
      fun i => (decompToList m d)[i.1]'(by rw [length_decompToList, hd]; exact i.2)
    shiftSeq x 0 = 0 ∧ List.ofFn (fun i : Fin (m + k) => shiftSeq x i.succ) =
      concatBlocks 0 (List.ofFn (fun j : Fin (m + 1) => decodeBlock j.1 (d j))) := by
  intro x
  have hlen : (decompToList m d).length = m + k + 1 := by rw [length_decompToList, hd]; omega
  have hx_ofFn : List.ofFn (shiftSeq x) = decompToList m d :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp only [List.getElem_ofFn]; rfl
  have hsucc : List.ofFn (shiftSeq x) =
      shiftSeq x 0 :: List.ofFn (fun i : Fin (m + k) => shiftSeq x i.succ) := List.ofFn_succ
  rw [hx_ofFn, decompToList, List.cons.injEq] at hsucc
  exact ⟨by simp [shiftSeq, x, decompToList], hsucc.2.symm⟩

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by
  subst h; rfl

/-- Equivalence between $\mathcal{S}(m + 1 + k, k)$ and decompositions `SeqDecomp m` of total
block weight `k`. -/
def seqEquivDecomp (m k : ℕ) :
    SeqSet (m + 1 + k) k ≃ {d : SeqDecomp m // decompWeight d = k} where
  toFun := fun ⟨x, hx, hcnt⟩ =>
    let rest := List.ofFn (fun i : Fin (m + k) => shiftSeq x i.succ)
    ⟨fun j => encodeBlock j.1 ((extractBlocks 0 rest)[j.1]'(by
      rw [(extractBlocks_seq_props x hx hcnt).2.1]; exact j.2)), by
      have hp := extractBlocks_seq_props x hx hcnt
      have hlen_c := length_concatBlocks 0 (extractBlocks 0 rest) (extractBlocks_ne_nil 0 rest)
      rw [hp.1, hp.2.1] at hlen_c
      dsimp only [rest] at hlen_c; simp only [List.length_ofFn] at hlen_c
      have hsum_len : ((extractBlocks 0 rest).map List.length).sum = k := by
        dsimp only [rest]; omega
      have hbl : ∀ j : Fin (m + 1),
          blockWeight (encodeBlock j.1 ((extractBlocks 0 rest)[j.1]'(by rw [hp.2.1]; exact j.2))) =
            ((extractBlocks 0 rest)[j.1]'(by rw [hp.2.1]; exact j.2)).length := fun j => by
        rw [← length_decodeBlock]
        exact congrArg List.length
          (decodeBlock_encodeBlock (hp.2.2 ⟨j.1, by rw [hp.2.1]; exact j.2⟩))
      rw [decompWeight, Finset.sum_congr rfl (fun j _ => hbl j)]
      have hmap_sum : (∑ j : Fin (m + 1),
          ((extractBlocks 0 rest)[j.1]'(by rw [hp.2.1]; exact j.2)).length) =
          ((extractBlocks 0 rest).map List.length).sum := by
        rw [← List.sum_ofFn (f := fun j : Fin (m + 1) =>
          ((extractBlocks 0 rest)[j.1]'(by rw [hp.2.1]; exact j.2)).length)]
        exact congrArg List.sum
          (List.ext_getElem (by rw [List.length_ofFn, List.length_map, hp.2.1])
            fun i _ _ => by simp only [List.getElem_ofFn, List.getElem_map])
      rw [hmap_sum, hsum_len]⟩
  invFun := fun ⟨d, hd⟩ =>
    ⟨fun i => (decompToList m d)[i.1]'(by rw [length_decompToList, hd]; exact i.2), by
      let x : Fin (m + 1 + k) → ℕ :=
        fun i => (decompToList m d)[i.1]'(by rw [length_decompToList, hd]; exact i.2)
      obtain ⟨hx0, hrest⟩ := decompToList_rest d hd
      let ws := List.ofFn (fun j : Fin (m + 1) => decodeBlock j.1 (d j))
      have hc := concatBlocks_props ws 0 0 (by simp [ws]) (decomp_ws_vb m d)
      refine ⟨(isValidSeq_shiftSeq x).mp ((isValidSeq_iff_validFrom (shiftSeq x)).mpr
        ⟨hx0, hrest ▸ hc.2.1⟩), ?_⟩
      rw [← lrMaxCount_shiftSeq x, lrMaxCount_eq_one_add (shiftSeq x), hx0, hrest]
      have hlrc : lrCountFrom 0 (concatBlocks 0 ws) + 1 = ws.length := hc.2.2
      have hws_len : ws.length = m + 1 := by simp [ws]
      dsimp only [ws] at hlrc hws_len; omega⟩
  left_inv := by
    rintro ⟨x, hx, hcnt⟩; ext1; funext i
    let rest := List.ofFn (fun i : Fin (m + k) => shiftSeq x i.succ)
    have hp := extractBlocks_seq_props x hx hcnt
    have hx0 : shiftSeq x 0 = 0 := ((isValidSeq_shiftSeq x).mpr hx).zero_eq (Nat.succ_pos _)
    have hdecode : List.ofFn (fun j : Fin (m + 1) =>
        decodeBlock j.1 (encodeBlock j.1 ((extractBlocks 0 rest)[j.1]'(by
          rw [hp.2.1]; exact j.2)))) = extractBlocks 0 rest :=
      List.ext_getElem (by rw [List.length_ofFn, hp.2.1]) fun j _ hj2 => by
        simp only [List.getElem_ofFn]; exact decodeBlock_encodeBlock (hp.2.2 ⟨j, hj2⟩)
    have hlist : decompToList m
        (fun j : Fin (m + 1) => encodeBlock j.1 ((extractBlocks 0 rest)[j.1]'(by
          rw [hp.2.1]; exact j.2))) = List.ofFn (shiftSeq x) := by
      rw [decompToList, hdecode, hp.1, List.ofFn_succ, hx0]
    dsimp only
    rw [getElem_eq_of_list_eq hlist _
      (by rw [List.length_ofFn]; exact (i.cast (Nat.add_right_comm m 1 k)).2),
      List.getElem_ofFn]; rfl
  right_inv := by
    rintro ⟨d, hd⟩; ext1; funext j
    let ws := List.ofFn (fun j : Fin (m + 1) => decodeBlock j.1 (d j))
    have hc := concatBlocks_props ws 0 0 (by simp [ws]) (decomp_ws_vb m d)
    have hrest := (decompToList_rest d hd).2
    dsimp only
    rw [getElem_eq_of_list_eq (by rw [hrest, hc.1]) _ (by rw [List.length_ofFn]; exact j.2)]
    simp only [ws, List.getElem_ofFn, encodeBlock_decodeBlock]

private theorem seqEquivDecomp_symm_eq {m k k' : ℕ} (hk : k' = k) (d : SeqDecomp m)
    (hd : decompWeight d = k') (hd' : decompWeight d = k) (i : Fin (m + 1 + k')) :
    ((seqEquivDecomp m k').symm ⟨d, hd⟩).1 i =
      ((seqEquivDecomp m k).symm ⟨d, hd'⟩).1 (i.cast (by rw [hk])) := by
  subst hk; rfl

/-- Equivalence between $\mathcal{S}(m + 1)$ and unrestricted block decompositions `SeqDecomp m`. -/
def seqMaxSetEquivDecomp (m : ℕ) : SeqMaxSet (m + 1) ≃ SeqDecomp m :=
  (seqMaxSetEquivSigma (m + 1)).trans
    { toFun := fun ⟨k, x⟩ => (seqEquivDecomp m k x).1
      invFun := fun d => ⟨decompWeight d, (seqEquivDecomp m (decompWeight d)).symm ⟨d, rfl⟩⟩
      left_inv := by
        rintro ⟨k, x⟩
        have hwt : decompWeight (seqEquivDecomp m k x).1 = k := (seqEquivDecomp m k x).2
        refine sigmaSeqSet_ext hwt fun i => ?_
        rw [seqEquivDecomp_symm_eq hwt _ rfl hwt i]
        exact congrArg (fun (y : SeqSet (m + 1 + k) k) => y.1 _) ((seqEquivDecomp m k).left_inv x)
      right_inv := fun d => by
        exact congrArg Subtype.val ((seqEquivDecomp m (decompWeight d)).right_inv ⟨d, rfl⟩) }

end BlockDecomposition

section GeneratingFunction

open scoped MvPowerSeries.WithPiTopology

private abbrev BlockWithLen (j r : ℕ) : Type := Finset (Fin j) × (Fin r → Finset (Fin j))
private def lenWeight {j r : ℕ} (p : BlockWithLen j r) : ℕ :=
  p.1.card + ∑ i : Fin r, ((p.2 i).card + 1)
private theorem r_le_lenWeight {j r : ℕ} (p : BlockWithLen j r) : r ≤ lenWeight p := by
  have hsum : r ≤ ∑ i : Fin r, ((p.2 i).card + 1) := by
    have h1 : ∑ _ : Fin r, 1 ≤ ∑ i : Fin r, ((p.2 i).card + 1) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    simpa using h1
  exact hsum.trans (Nat.le_add_left _ _)
private theorem blockWithLenSigma_ext {j k r₁ r₂ : ℕ} {hr₁ : r₁ < k + 1} {hr₂ : r₂ < k + 1}
    (hr : r₁ = r₂) {p₁ : BlockWithLen j r₁} {p₂ : BlockWithLen j r₂}
    {hp₁ : lenWeight p₁ = k} {hp₂ : lenWeight p₂ = k}
    (h1 : p₁.1 = p₂.1) (h2 : ∀ i : Fin r₁, p₁.2 i = p₂.2 (i.cast hr)) :
    (⟨⟨r₁, hr₁⟩, ⟨p₁, hp₁⟩⟩ :
      Σ r : Fin (k + 1), {p : BlockWithLen j r.1 // lenWeight p = k}) =
      ⟨⟨r₂, hr₂⟩, ⟨p₂, hp₂⟩⟩ := by
  subst hr; congr 1; exact Subtype.ext (Prod.ext h1 (funext h2))
private def blockWithLenEquiv (j k : ℕ) :
    (Σ r : Fin (k + 1), {p : BlockWithLen j r.1 // lenWeight p = k}) ≃
      {b : SeqBlock j // blockWeight b = k} where
  toFun := fun ⟨_, p, hp⟩ =>
    ⟨(p.1, List.ofFn p.2), by
      simpa [blockWeight, lenWeight, List.map_ofFn, Function.comp_def, List.sum_ofFn] using hp⟩
  invFun := fun ⟨b, hb⟩ =>
    have hlen : b.2.length ≤ k := by
      have h1 : b.2.length ≤ (b.2.map (fun s => s.card + 1)).sum := by
        induction b.2 with
        | nil => simp
        | cons s l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact h1.trans (hb ▸ Nat.le_add_left _ _)
    ⟨⟨b.2.length, Nat.lt_succ_of_le hlen⟩, ⟨(b.1, fun i => b.2[i.1]), by
      have hsum : ∑ i : Fin b.2.length, (b.2[i.1].card + 1) =
          (b.2.map (fun s => s.card + 1)).sum := by
        rw [← List.sum_ofFn (f := fun i : Fin b.2.length => b.2[i.1].card + 1)]
        exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
      simpa [lenWeight, hsum, blockWeight] using hb⟩⟩
  left_inv := fun ⟨⟨r, hr⟩, ⟨⟨s₀, f⟩, hp⟩⟩ =>
    blockWithLenSigma_ext List.length_ofFn rfl fun i => by
      simp only [List.getElem_ofFn]; exact congrArg f (Fin.ext rfl)
  right_inv := fun ⟨⟨s₀, l⟩, _⟩ => by
    ext1; ext1
    · rfl
    · exact List.ext_getElem (by simp) fun i _ _ => by simp
private def blockCount (j k : ℕ) : ℕ :=
  Fintype.card (Σ r : Fin (k + 1), {p : BlockWithLen j r.1 // lenWeight p = k})
private noncomputable instance instFintypeBlockWeightEq (j k : ℕ) :
    Fintype {b : SeqBlock j // blockWeight b = k} :=
  Fintype.ofEquiv _ (blockWithLenEquiv j k)
private noncomputable instance instFintypeDecompWeightEq (m k : ℕ) :
    Fintype {d : SeqDecomp m // decompWeight d = k} :=
  Fintype.ofEquiv _ (seqEquivDecomp m k)
private def decompCount : ℕ → ℕ → ℕ
  | 0, k => blockCount 0 k
  | m + 1, k => ∑ k₁ ∈ Finset.range (k + 1), decompCount m k₁ * blockCount (m + 1) (k - k₁)

private theorem sigmaDecompProd_ext {m k : ℕ} {a b : Fin (k + 1)}
    (hab : a.1 = b.1)
    {d₁ : {d' : SeqDecomp m // decompWeight d' = a.1}}
    {d₂ : {d' : SeqDecomp m // decompWeight d' = b.1}}
    {b₁ : {blk : SeqBlock (m + 1) // blockWeight blk = k - a.1}}
    {b₂ : {blk : SeqBlock (m + 1) // blockWeight blk = k - b.1}}
    (hd : ∀ j : Fin (m + 1), d₁.1 j = d₂.1 j) (hb : b₁.1 = b₂.1) :
    (⟨a, d₁, b₁⟩ : Σ k₁ : Fin (k + 1),
      {d' : SeqDecomp m // decompWeight d' = k₁.1} ×
      {blk : SeqBlock (m + 1) // blockWeight blk = k - k₁.1}) = ⟨b, d₂, b₂⟩ := by
  have heq : a = b := Fin.ext hab
  subst heq; congr 1; exact Prod.ext (Subtype.ext (funext hd)) (Subtype.ext hb)

private theorem decompCount_eq_sCount :
    ∀ (m k : ℕ), decompCount m k = SCount (m + 1 + k) k := by
  have heq_rec : ∀ (m k : ℕ), decompCount m k =
      Fintype.card {d : SeqDecomp m // decompWeight d = k} := by
    intro m; induction m with
    | zero =>
      intro k; rw [decompCount, blockCount]
      have hcard : Fintype.card {b : SeqBlock 0 // blockWeight b = k} =
          Fintype.card {d : SeqDecomp 0 // decompWeight d = k} :=
        Fintype.card_congr
          { toFun := fun ⟨b, hb⟩ =>
              ⟨fun j => (Fin.val_eq_zero j).symm ▸ b, by
                have hb' : blockWeight ((Fin.val_eq_zero (0 : Fin 1)).symm ▸ b) = k := by
                  simpa using hb
                simpa [decompWeight] using hb'⟩
            invFun := fun ⟨d, hd⟩ => ⟨d 0, by simpa [decompWeight] using hd⟩
            left_inv := fun ⟨b, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨d, _⟩ => Subtype.ext (funext fun j => by
              obtain rfl : j = 0 := Fin.ext (Fin.val_eq_zero j); simp) }
      rw [← hcard, Fintype.card_congr (blockWithLenEquiv 0 k)]
    | succ m ih =>
      intro k
      have hequiv : {d : SeqDecomp (m + 1) // decompWeight d = k} ≃
          Σ k₁ : Fin (k + 1),
            {d' : SeqDecomp m // decompWeight d' = k₁.1} ×
            {blk : SeqBlock (m + 1) // blockWeight blk = k - k₁.1} :=
        { toFun := fun ⟨d, hd⟩ =>
            let d' : SeqDecomp m := fun j => d j.castSucc
            let blk : SeqBlock (m + 1) := d (Fin.last (m + 1))
            have hsum : decompWeight d' + blockWeight blk = k := by
              have h := Fin.sum_univ_castSucc (fun j : Fin (m + 2) => blockWeight (d j))
              simpa [decompWeight, d', blk] using h.symm.trans hd
            ⟨⟨decompWeight d', Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hsum.le)⟩,
              ⟨d', rfl⟩, ⟨blk, by dsimp; omega⟩⟩
          invFun := fun ⟨k₁, ⟨d', hd'⟩, ⟨blk, hb⟩⟩ =>
            ⟨Fin.snoc (α := fun j : Fin (m + 2) => SeqBlock j.1) d' blk, by
              have hsum : decompWeight
                  (Fin.snoc (α := fun j : Fin (m + 2) => SeqBlock j.1) d' blk) =
                  decompWeight d' + blockWeight blk := by
                simp [decompWeight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
              rw [hsum, hd', hb]; have hk₁ := Nat.lt_succ_iff.mp k₁.2; omega⟩
          left_inv := fun ⟨d, _⟩ => Subtype.ext (funext fun i => by
            induction i using Fin.lastCases <;> simp)
          right_inv := fun ⟨k₁, d', blk⟩ =>
            sigmaDecompProd_ext (by simpa [decompWeight] using d'.2)
              (fun j => by simp) (by simp) }
      classical
      have hcard := Fintype.card_congr hequiv
      rw [Fintype.card_sigma] at hcard; simp only [Fintype.card_prod] at hcard
      rw [Fin.sum_univ_eq_sum_range (fun x =>
        Fintype.card {d' : SeqDecomp m // decompWeight d' = x} *
          Fintype.card {blk : SeqBlock (m + 1) // blockWeight blk = k - x})] at hcard
      rw [hcard, decompCount]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [ih k₁, blockCount, Fintype.card_congr (blockWithLenEquiv (m + 1) (k - k₁))]
  intro m k; rw [heq_rec m k, SCount]; exact Fintype.card_congr (seqEquivDecomp m k).symm

private noncomputable def gfX : MvPowerSeries (Fin 2) ℤ := MvPowerSeries.X 0
private noncomputable def gfY : MvPowerSeries (Fin 2) ℤ := MvPowerSeries.X 1
private noncomputable def gfT : MvPowerSeries (Fin 2) ℤ := gfX * gfY
private theorem gfX_pow_mul_gfY_pow (n k : ℕ) :
    gfX ^ n * gfY ^ k = MvPowerSeries.monomial (Finsupp.single 0 n + Finsupp.single 1 k) 1 := by
  rw [gfX, gfY, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, one_mul]
private theorem coeff_gfX_pow_mul_gfY_pow (d : Fin 2 →₀ ℕ) (n k : ℕ) :
    MvPowerSeries.coeff d (gfX ^ n * gfY ^ k) = if d 0 = n ∧ d 1 = k then 1 else 0 := by
  rw [gfX_pow_mul_gfY_pow, MvPowerSeries.coeff_monomial]
  have heq : (d = Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k) ↔ (d 0 = n ∧ d 1 = k) := by
    refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => by ext i; fin_cases i <;> simp [h0, h1]⟩
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue] at h0 h1
    norm_num at h0 h1; exact ⟨h0, h1⟩
  rw [if_congr heq rfl rfl]
private theorem coeff_smul_gfX_pow_mul_gfY_pow (d : Fin 2 →₀ ℕ) (c : ℤ) (n k : ℕ) :
    MvPowerSeries.coeff d (c • (gfX ^ n * gfY ^ k)) = if d 0 = n ∧ d 1 = k then c else 0 := by
  rw [map_zsmul, coeff_gfX_pow_mul_gfY_pow]; split_ifs <;> simp
private theorem coeff_gfT_pow (d : Fin 2 →₀ ℕ) (k : ℕ) :
    MvPowerSeries.coeff d (gfT ^ k) = if d 0 = k ∧ d 1 = k then 1 else 0 := by
  rw [gfT, mul_pow, coeff_gfX_pow_mul_gfY_pow]
private theorem coeff_tsum {ι : Type*} {f : ι → MvPowerSeries (Fin 2) ℤ}
    (hf : Summable f) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (∑' i, f i) = ∑' i, MvPowerSeries.coeff d (f i) :=
  (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp hf.hasSum d).tsum_eq.symm
private theorem summable_of_finite_coeff_support {ι : Type*} (f : ι → MvPowerSeries (Fin 2) ℤ)
    (hf : ∀ d : Fin 2 →₀ ℕ, Set.Finite {i : ι | MvPowerSeries.coeff d (f i) ≠ 0}) : Summable f :=
  MvPowerSeries.WithPiTopology.summable_iff_summable_coeff.mpr fun d =>
    summable_of_hasFiniteSupport (hf d)
private theorem summable_zsmul_gfT_pow (a : ℕ → ℤ) : Summable (fun k : ℕ => a k • gfT ^ k) := by
  refine summable_of_finite_coeff_support _ fun d =>
    Set.Finite.subset (Set.finite_singleton (d 0)) fun k hk => ?_
  rw [Set.mem_ofPred_eq, map_zsmul, coeff_gfT_pow] at hk
  split_ifs at hk with h
  · exact Set.mem_singleton_iff.mpr h.1.symm
  · simp at hk
private theorem summable_mul_zsmul_gfT_pow (a b : ℕ → ℤ) :
    Summable (fun p : ℕ × ℕ => (a p.1 • gfT ^ p.1) * (b p.2 • gfT ^ p.2)) := by
  refine summable_of_finite_coeff_support _ fun d =>
    Set.Finite.subset (Finset.finite_toSet (Finset.antidiagonal (d 0))) fun p hp => ?_
  have hmul : (a p.1 • gfT ^ p.1) * (b p.2 • gfT ^ p.2) =
      (a p.1 * b p.2) • gfT ^ (p.1 + p.2) := by rw [smul_mul_smul_comm, pow_add]
  rw [Set.mem_ofPred_eq, hmul, map_zsmul, coeff_gfT_pow] at hp
  split_ifs at hp with h
  · exact Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr h.1.symm)
  · simp at hp
private theorem constantCoeff_one_add_pow_mul_gfT (j : ℕ) :
    MvPowerSeries.constantCoeff ((1 + gfT) ^ j * gfT) = 0 := by simp [gfT, gfX, gfY]
private theorem invOfUnit_one_sub_eq_tsum (j : ℕ) :
    MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1 =
      ∑' r : ℕ, ((1 + gfT) ^ j * gfT) ^ r := by
  have h0 := constantCoeff_one_add_pow_mul_gfT j
  have h1 : MvPowerSeries.constantCoeff (1 - (1 + gfT) ^ j * gfT) = ((1 : ℤˣ) : ℤ) := by simp [h0]
  have hgeom := MvPowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
  calc MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1
      = 1 * MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1 := (one_mul _).symm
    _ = ((∑' r : ℕ, ((1 + gfT) ^ j * gfT) ^ r) * (1 - (1 + gfT) ^ j * gfT)) *
          MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1 := by rw [hgeom]
    _ = (∑' r : ℕ, ((1 + gfT) ^ j * gfT) ^ r) *
          ((1 - (1 + gfT) ^ j * gfT) * MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1) :=
          mul_assoc _ _ _
    _ = ∑' r : ℕ, ((1 + gfT) ^ j * gfT) ^ r := by rw [MvPowerSeries.mul_invOfUnit _ 1 h1, mul_one]

private theorem one_add_gfT_pow_eq_sum (j : ℕ) :
    (1 + gfT) ^ j = ∑ s : Finset (Fin j), gfT ^ s.card := by
  simpa [Finset.prod_const] using
    Finset.prod_one_add (s := (Finset.univ : Finset (Fin j))) (f := fun _ : Fin j => gfT)
private theorem pow_sum_eq_sum_pi (j : ℕ) :
    ∀ r : ℕ, (∑ s : Finset (Fin j), gfT ^ (s.card + 1)) ^ r =
      ∑ f : Fin r → Finset (Fin j), gfT ^ ∑ i : Fin r, ((f i).card + 1) := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    let e : (Fin r → Finset (Fin j)) × Finset (Fin j) ≃ (Fin (r + 1) → Finset (Fin j)) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun g => (fun i => g i.castSucc, g (Fin.last r))
        left_inv := fun p => Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun g => funext fun i => by induction i using Fin.lastCases <;> simp }
    refine Fintype.sum_equiv e
      (fun p => gfT ^ (∑ i : Fin r, ((p.1 i).card + 1)) * gfT ^ (p.2.card + 1))
      (fun f => gfT ^ ∑ i : Fin (r + 1), ((f i).card + 1)) fun p => ?_
    simp only [e, Equiv.coe_fn_mk, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, pow_add]
private theorem block_term_eq_sum (j r : ℕ) :
    (1 + gfT) ^ j * ((1 + gfT) ^ j * gfT) ^ r = ∑ p : BlockWithLen j r, gfT ^ lenWeight p := by
  have h1 := one_add_gfT_pow_eq_sum j
  have hmul : (1 + gfT) ^ j * gfT = ∑ s : Finset (Fin j), gfT ^ (s.card + 1) := by
    rw [h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => (pow_succ _ _).symm
  rw [hmul, pow_sum_eq_sum_pi j r, h1, Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ => by simp [lenWeight, pow_add]
private theorem block_series_eq_tsum (j : ℕ) :
    (1 + gfT) ^ j * MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1 =
      ∑' k : ℕ, (blockCount j k : ℤ) • gfT ^ k := by
  have hs_pow := MvPowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    (constantCoeff_one_add_pow_mul_gfT j)
  have hs_lhs := hs_pow.mul_left ((1 + gfT) ^ j)
  have hs_rhs := summable_zsmul_gfT_pow (fun k => (blockCount j k : ℤ))
  rw [invOfUnit_one_sub_eq_tsum, ← hs_pow.tsum_mul_left]
  ext d; rw [coeff_tsum hs_lhs d, coeff_tsum hs_rhs d]
  by_cases hd : d 0 = d 1
  · set k := d 0; have hdk : d 0 = k ∧ d 1 = k := ⟨rfl, hd.symm⟩
    have hrhs : (∑' k' : ℕ, MvPowerSeries.coeff d ((blockCount j k' : ℤ) • gfT ^ k')) =
        (blockCount j k : ℤ) := by
      have hterm : ∀ k' : ℕ, MvPowerSeries.coeff d ((blockCount j k' : ℤ) • gfT ^ k') =
          if k' = k then (blockCount j k : ℤ) else 0 := fun k' => by
        rw [map_zsmul, coeff_gfT_pow]
        split_ifs with h1 h2 h2
        · subst h2; simp
        · exact absurd h1.1.symm h2
        · exact absurd ⟨h2 ▸ hdk.1, h2 ▸ hdk.2⟩ h1
        · rfl
      simp_rw [hterm, tsum_ite_eq]
    have hlhs : (∑' r : ℕ, MvPowerSeries.coeff d ((1 + gfT) ^ j * ((1 + gfT) ^ j * gfT) ^ r)) =
        ∑ r ∈ Finset.range (k + 1),
          MvPowerSeries.coeff d ((1 + gfT) ^ j * ((1 + gfT) ^ j * gfT) ^ r) := by
      refine tsum_eq_sum fun r hr => ?_
      have hgt : k < r := by simpa [Finset.mem_range] using hr
      rw [block_term_eq_sum, map_sum]; refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_gfT_pow, ite_eq_right]; rintro ⟨h0, _⟩; have := r_le_lenWeight p; omega
    rw [hrhs, hlhs]
    have hsum_r : ∀ r ∈ Finset.range (k + 1),
        MvPowerSeries.coeff d ((1 + gfT) ^ j * ((1 + gfT) ^ j * gfT) ^ r) =
          ((Fintype.card {p : BlockWithLen j r // lenWeight p = k} : ℕ) : ℤ) := fun r _ => by
      rw [block_term_eq_sum, map_sum]; simp_rw [coeff_gfT_pow, hdk.1, hdk.2]
      have hiff : ∀ p : BlockWithLen j r,
          (k = lenWeight p ∧ k = lenWeight p) ↔ lenWeight p = k := fun p => by omega
      classical
      simp_rw [hiff, Finset.sum_boole, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hsum_r, ← Nat.cast_sum, blockCount, Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun r => Fintype.card {p : BlockWithLen j r // lenWeight p = k})]
  · have hlhs : ∀ r : ℕ,
        MvPowerSeries.coeff d ((1 + gfT) ^ j * ((1 + gfT) ^ j * gfT) ^ r) = 0 := fun r => by
      rw [block_term_eq_sum, map_sum]; refine Finset.sum_eq_zero fun p _ => ?_
      rw [coeff_gfT_pow, ite_eq_right]; rintro ⟨h0, h1⟩; exact hd (h0.trans h1.symm)
    have hrhs : ∀ k' : ℕ, MvPowerSeries.coeff d ((blockCount j k' : ℤ) • gfT ^ k') = 0 :=
      fun k' => by
        rw [map_zsmul, coeff_gfT_pow, ite_eq_right]
        · simp
        · rintro ⟨h0, h1⟩; exact hd (h0.trans h1.symm)
    simp only [hlhs, hrhs, tsum_zero]
private theorem prod_block_series_eq_tsum :
    ∀ m : ℕ,
      (∏ j ∈ Finset.range (m + 1),
        (1 + gfT) ^ j * MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1) =
      ∑' k : ℕ, (decompCount m k : ℤ) • gfT ^ k := by
  intro m; induction m with
  | zero => simpa [decompCount] using block_series_eq_tsum 0
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, block_series_eq_tsum (m + 1)]
    have h1 := summable_zsmul_gfT_pow (fun k₁ => (decompCount m k₁ : ℤ))
    have h2 := summable_zsmul_gfT_pow (fun k₂ => (blockCount (m + 1) k₂ : ℤ))
    have h12 := summable_mul_zsmul_gfT_pow
      (fun k₁ => (decompCount m k₁ : ℤ)) (fun k₂ => (blockCount (m + 1) k₂ : ℤ))
    rw [h1.tsum_mul_tsum_eq_tsum_sum_range h2 h12]; refine tsum_congr fun k => ?_
    simp only [smul_mul_smul_comm, ← pow_add]
    have hsub : ∀ k₁ ∈ Finset.range (k + 1),
        ((decompCount m k₁ : ℤ) * (blockCount (m + 1) (k - k₁) : ℤ)) • gfT ^ (k₁ + (k - k₁)) =
          ((decompCount m k₁ * blockCount (m + 1) (k - k₁) : ℕ) : ℤ) • gfT ^ k :=
      fun k₁ hk₁ => by
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)), Nat.cast_mul]
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_smul, ← Nat.cast_sum, decompCount]
private theorem rhs_summand_eq_tsum (m : ℕ) :
    gfX ^ (m + 1) * (1 + gfT) ^ ((m + 1).choose 2) *
        (∏ j ∈ Finset.range (m + 1), MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1) =
      ∑' k : ℕ, (SCount (m + 1 + k) k : ℤ) • (gfX ^ (m + 1 + k) * gfY ^ k) := by
  have hchoose : (m + 1).choose 2 = ∑ j ∈ Finset.range (m + 1), j := by
    rw [Nat.choose_two_right, Finset.sum_range_id]
  have hpow : (1 + gfT) ^ ((m + 1).choose 2) = ∏ j ∈ Finset.range (m + 1), (1 + gfT) ^ j := by
    rw [hchoose, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, hpow, ← Finset.prod_mul_distrib, prod_block_series_eq_tsum m]
  have hs := summable_zsmul_gfT_pow (fun k => (decompCount m k : ℤ))
  rw [← hs.tsum_mul_left]; refine tsum_congr fun k => ?_
  rw [decompCount_eq_sCount m k, mul_smul_comm, gfT, mul_pow, ← mul_assoc, ← pow_add]

/-- Generating function formula for the integer sequences $\mathcal{S}(n, k)$ over
`MvPowerSeries (Fin 2) ℤ` (with `X 0` representing $x$ and `X 1` representing $y$). -/
theorem thm_S_gf :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (SCount (n + 1) k : ℤ) •
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (n + 1) *
          MvPowerSeries.X (1 : Fin 2) ^ k)) =
      ∑' m : ℕ, (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (m + 1) *
        (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ ((m + 1).choose 2) *
        ∏ j ∈ Finset.range (m + 1),
          MvPowerSeries.invOfUnit
            (1 - (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ j *
              (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2))) 1 := by
  change (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (SCount (n + 1) k : ℤ) • (gfX ^ (n + 1) * gfY ^ k)) =
    ∑' m : ℕ, gfX ^ (m + 1) * (1 + gfT) ^ ((m + 1).choose 2) *
      ∏ j ∈ Finset.range (m + 1), MvPowerSeries.invOfUnit (1 - (1 + gfT) ^ j * gfT) 1
  simp_rw [rhs_summand_eq_tsum]
  let F : ℕ → ℕ → MvPowerSeries (Fin 2) ℤ :=
    fun n k => (SCount (n + 1) k : ℤ) • (gfX ^ (n + 1) * gfY ^ k)
  have hs_prod : Summable (fun p : ℕ × ℕ => F (p.1 + p.2) p.2) := by
    refine summable_of_finite_coeff_support _ fun d =>
      Set.Finite.subset (Set.finite_singleton (d 0 - 1 - d 1, d 1)) fun p hp => ?_
    rw [Set.mem_ofPred_eq, coeff_smul_gfX_pow_mul_gfY_pow] at hp
    split_ifs at hp with h
    · rw [Set.mem_singleton_iff]; ext <;> dsimp <;> omega
    · simp at hp
  let e : (ℕ × ℕ) ≃ (Σ n : ℕ, Fin (n + 1)) :=
    { toFun := fun p => ⟨p.1 + p.2, ⟨p.2, Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩⟩
      invFun := fun q => (q.1 - q.2.1, q.2.1)
      left_inv := fun p => Prod.ext (Nat.add_sub_cancel p.1 p.2) rfl
      right_inv := fun ⟨n, k⟩ => by
        have hsum : n - k.1 + k.1 = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)
        refine Sigma.ext hsum ?_
        have hsum1 : n - k.1 + k.1 + 1 = n + 1 := congrArg Nat.succ hsum
        exact (Fin.heq_ext_iff hsum1).mpr rfl }
  have hs_sigma : Summable (fun q : Σ n : ℕ, Fin (n + 1) => F q.1 q.2.1) :=
    (e.summable_iff (f := fun q : Σ n : ℕ, Fin (n + 1) => F q.1 q.2.1)).mp hs_prod
  have hrhs_eq : (∑' m : ℕ, ∑' k : ℕ,
      (SCount (m + 1 + k) k : ℤ) • (gfX ^ (m + 1 + k) * gfY ^ k)) =
      ∑' m : ℕ, ∑' k : ℕ, F (m + k) k :=
    tsum_congr fun m => tsum_congr fun k => by simp [F, Nat.add_right_comm]
  calc
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), F n k)
        = ∑' n : ℕ, ∑' k : Fin (n + 1), F n k.1 :=
          tsum_congr fun n => by rw [tsum_fintype, Fin.sum_univ_eq_sum_range]
    _ = ∑' q : (Σ n : ℕ, Fin (n + 1)), F q.1 q.2.1 :=
          (hs_sigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)).symm
    _ = ∑' p : ℕ × ℕ, F (p.1 + p.2) p.2 := by
          rw [← e.tsum_eq]; exact tsum_congr fun p => by simp [e]
    _ = ∑' m : ℕ, ∑' k : ℕ, F (m + k) k := hs_prod.tsum_prod' (fun m => hs_prod.prod_factor m)
    _ = _ := hrhs_eq.symm

end GeneratingFunction

section Examples
/-- The example sequence `01120210` belongs to $\mathcal{S}(8, 5)$. -/
theorem example_seq_in_seqSet : (![0, 1, 1, 2, 0, 2, 1, 0] : Fin 8 → ℕ) ∈ SeqSet 8 5 := by
  rw [mem_seqSet_iff]; decide
/-- Explicit count $S(1, 0) = 1$. -/
theorem sCount_one_zero : SCount 1 0 = 1 := by
  rw [← decompCount_eq_sCount 0 0, decompCount, blockCount]; decide
/-- Explicit count $S(2, 0) = 1$. -/
theorem sCount_two_zero : SCount 2 0 = 1 := by
  rw [← decompCount_eq_sCount 1 0, decompCount, Finset.sum_range_one, decompCount,
    blockCount, blockCount]; decide
/-- Explicit count $S(2, 1) = 1$. -/
theorem sCount_two_one : SCount 2 1 = 1 := by
  rw [← decompCount_eq_sCount 0 1, decompCount, blockCount]; decide
/-- Explicit count $S(3, 1) = 3$. -/
theorem sCount_three_one : SCount 3 1 = 3 := by
  rw [← decompCount_eq_sCount 1 1, decompCount, Finset.sum_range_succ, Finset.sum_range_one,
    decompCount, blockCount, blockCount, blockCount]; decide
end Examples

end Papers.arxiv_1110_0904
