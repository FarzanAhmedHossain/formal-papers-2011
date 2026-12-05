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
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Partition.Finpartition
import TauCeti.Order.Partition.Finpartition

/-!
# Linear Representations, Arc Patterns, and Partition Classes

This module formalizes the foundational definitions and basic structural properties from Section 1
(and the worked example and 2-path terminology from Sections 2 and 3) of Sherry H. F. Yan and
Yuexiao Xu, *On partitions avoiding right crossings* (`arXiv:1110.0904`).

Set partitions of $[n] = \{1, \dots, n\}$ are modeled via
`Finpartition (Finset.univ : Finset (Fin n))` using zero-based indices `Fin n`, which preserves
order, differences, and counts.

## Main declarations

- **Linear representation and arcs**: `IsArc`, `arcs`, `partnerRight`, `partnerLeft`,
  `isArc_iff_part`, `isArc_iff_exists_sort`, `isArc_iff_exists_orderEmbOfFin`, `card_arcs_eq`.
- **Vertex roles**: `HasOutgoing`, `HasIncoming`, `IsOpener`, `IsTransient`, `IsCloser`,
  `IsSingleton`, `openers`, `transients`, `closers`, `singletons`, `card_openers_eq_card_closers`,
  `card_roles_sum`.
- **Arc patterns and avoidance**: `IsNesting`, `IsLeftNesting`, `IsRightNesting`, `IsCrossing`,
  `IsLeftCrossing`, `IsRightCrossing`, `IsNeighborAlignment`, `IsTwoPath`, `neighborAlignments`,
  `twoPaths`, `AvoidingRightCrossings`, `AvoidingLeftCrossings`, `AvoidingRightNestings`,
  `AvoidingLeftNestings`, `card_twoPaths_eq_card_transients`.
- **Partial matchings and target classes**: `IsPartialMatching`, `MatchingSet`, `PSet`, `TSet`,
  `CTSet`, `PCount`, `CTCount`, `not_isCloser_succ_of_avoiding`,
  `isPartialMatching_avoiding_two_right_crossing_and_right_nesting_iff`, and boundary/witness
  verifications including the worked example from Figures 1 and 3.

## Source correspondence

- `main.tex` (`arXiv:1110.0904`):
  - Section 1 (linear representation, openers, transients, closers, partial matchings, nestings,
    crossings, $k$-left/$k$-right variants, neighbor alignments, $\mathcal{M}(n,k)$,
    $\mathcal{P}(n,k)$, $\mathcal{T}(n,k)$, $\mathcal{CT}(n,k)$, $P(n,k)$, $CT(n,k)$).
  - Section 2 (worked example $M \in \mathcal{P}(12,5)$ and Figure 1).
  - Section 3 (2-paths and worked example $P \in \mathcal{CT}(8,5)$ in Figure 3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1110_0904

open Finset

section LinearRepresentation

variable {n : ℕ}

/-- An ordered pair `(i, j)` is an *arc* in the linear representation of a partition `π` of `Fin n`
when `i < j` are consecutive elements of some block `B ∈ π.parts`. -/
def IsArc (π : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) : Prop :=
  ∃ B ∈ π.parts, i < j ∧ i ∈ B ∧ j ∈ B ∧ ∀ x ∈ B, i < x → j ≤ x

/-- Unfolding lemma for `IsArc`. -/
theorem isArc_def {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n} :
    IsArc π i j ↔ ∃ B ∈ π.parts, i < j ∧ i ∈ B ∧ j ∈ B ∧ ∀ x ∈ B, i < x → j ≤ x :=
  Iff.rfl

/-- Decidability of `IsArc`. -/
instance instDecidableIsArc (π : Finpartition (Finset.univ : Finset (Fin n))) (i j : Fin n) :
    Decidable (IsArc π i j) :=
  inferInstanceAs
    (Decidable (∃ B ∈ π.parts, i < j ∧ i ∈ B ∧ j ∈ B ∧ ∀ x ∈ B, i < x → j ≤ x))

/-- Characterization of `IsArc` in terms of `π.part i`: `i < j`, `j ∈ π.part i`, and `j` is the
least element of `π.part i` strictly greater than `i`. -/
theorem isArc_iff_part {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n} :
    IsArc π i j ↔ i < j ∧ j ∈ π.part i ∧ ∀ x : Fin n, x ∈ π.part i → i < x → j ≤ x := by
  refine ⟨fun ⟨B, hB, hij, hiB, hjB, hmin⟩ ↦ ?_, fun h ↦
    ⟨π.part i, π.part_mem.2 (mem_univ i), h.1, π.mem_part (mem_univ i), h.2.1, h.2.2⟩⟩
  have hpart : π.part i = B := π.part_eq_of_mem hB hiB
  exact ⟨hij, hpart ▸ hjB, fun x hx ↦ hmin x (hpart ▸ hx)⟩

/-- Every arc `(i, j)` satisfies `i < j`. -/
theorem IsArc.lt {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : IsArc π i j) : i < j :=
  (isArc_iff_part.1 h).1

/-- The endpoints of an arc are distinct. -/
theorem IsArc.ne {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : IsArc π i j) : i ≠ j :=
  h.lt.ne

/-- The right endpoint of an arc lies in the part of its left endpoint. -/
theorem IsArc.mem_part {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : IsArc π i j) : j ∈ π.part i :=
  (isArc_iff_part.1 h).2.1

/-- The minimality property of an arc `(i, j)` in `π.part i`. -/
theorem IsArc.le_of_lt {π : Finpartition (Finset.univ : Finset (Fin n))} {i j x : Fin n}
    (h : IsArc π i j) (hx : x ∈ π.part i) (hix : i < x) : j ≤ x :=
  (isArc_iff_part.1 h).2.2 x hx hix

/-- Both endpoints of an arc lie in the same part of `π`. -/
theorem IsArc.part_eq {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : IsArc π i j) : π.part i = π.part j :=
  (π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)).1 h.mem_part |>.symm

/-- Each vertex is the left endpoint of at most one arc. -/
theorem isArc_unique_right {π : Finpartition (Finset.univ : Finset (Fin n))} {i j₁ j₂ : Fin n}
    (h₁ : IsArc π i j₁) (h₂ : IsArc π i j₂) : j₁ = j₂ :=
  le_antisymm (h₁.le_of_lt h₂.mem_part h₂.lt) (h₂.le_of_lt h₁.mem_part h₁.lt)

/-- Each vertex is the right endpoint of at most one arc. -/
theorem isArc_unique_left {π : Finpartition (Finset.univ : Finset (Fin n))} {i₁ i₂ j : Fin n}
    (h₁ : IsArc π i₁ j) (h₂ : IsArc π i₂ j) : i₁ = i₂ := by
  have hpart : π.part i₁ = π.part i₂ := h₁.part_eq.trans h₂.part_eq.symm
  have hi₂ : i₂ ∈ π.part i₁ := hpart ▸ π.mem_part (mem_univ i₂)
  have hi₁ : i₁ ∈ π.part i₂ := hpart.symm ▸ π.mem_part (mem_univ i₁)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (h₁.le_of_lt hi₂ hlt) (not_le_of_gt h₂.lt)
  · exact absurd (h₂.le_of_lt hi₁ hgt) (not_le_of_gt h₁.lt)

/-- An arc `(i, j)` in `π` corresponds to two consecutive elements in the increasing enumeration
`B.orderEmbOfFin rfl` of some block `B ∈ π.parts`. -/
theorem isArc_iff_exists_orderEmbOfFin {π : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} :
    IsArc π i j ↔ ∃ B ∈ π.parts, ∃ (r : ℕ) (hr : r + 1 < B.card),
      B.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩ = i ∧
      B.orderEmbOfFin rfl ⟨r + 1, hr⟩ = j := by
  constructor
  · intro h
    refine ⟨π.part i, π.part_mem.2 (mem_univ i), ?_⟩
    set B := π.part i
    let e := B.orderIsoOfFin rfl
    have hiB : i ∈ B := π.mem_part (mem_univ i)
    have hjB : j ∈ B := h.mem_part
    let ri : Fin B.card := e.symm ⟨i, hiB⟩
    let rj : Fin B.card := e.symm ⟨j, hjB⟩
    have hlt_r : ri < rj := by
      rw [e.symm.lt_iff_lt]
      exact h.lt
    have hri : B.orderEmbOfFin rfl ri = i := by
      change (e ri : Fin n) = i
      simp [ri]
    have hrj : B.orderEmbOfFin rfl rj = j := by
      change (e rj : Fin n) = j
      simp [rj]
    have hrs : rj.val = ri.val + 1 := by
      by_contra hne
      have hlt_succ : ri.val + 1 < rj.val := by
        have : ri.val < rj.val := hlt_r
        omega
      have hlt_card : ri.val + 1 < B.card := lt_trans hlt_succ rj.isLt
      let rx : Fin B.card := ⟨ri.val + 1, hlt_card⟩
      let x : Fin n := B.orderEmbOfFin rfl rx
      have hxB : x ∈ B := B.orderEmbOfFin_mem rfl rx
      have hix : i < x := by
        rw [← hri]
        exact (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self ri.val))
      have hxj : x < j := by
        rw [← hrj]
        exact (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hlt_succ)
      exact absurd (h.le_of_lt hxB hix) (not_le_of_gt hxj)
    refine ⟨ri.val, hrs ▸ rj.isLt, hri, ?_⟩
    convert hrj using 2
    exact Fin.ext hrs.symm
  · rintro ⟨B, hB, r, hr, rfl, rfl⟩
    have hij : B.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩ <
        B.orderEmbOfFin rfl ⟨r + 1, hr⟩ :=
      (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self r))
    have hiB : B.orderEmbOfFin rfl ⟨r, Nat.lt_of_succ_lt hr⟩ ∈ B :=
      B.orderEmbOfFin_mem rfl _
    have hjB : B.orderEmbOfFin rfl ⟨r + 1, hr⟩ ∈ B :=
      B.orderEmbOfFin_mem rfl _
    refine ⟨B, hB, hij, hiB, hjB, fun x hx hix ↦ ?_⟩
    let e := B.orderIsoOfFin rfl
    let rx : Fin B.card := e.symm ⟨x, hx⟩
    have hxe : B.orderEmbOfFin rfl rx = x := by
      change (e rx : Fin n) = x
      simp [rx]
    have hr_lt : r < rx.val := by
      have : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin B.card) < rx :=
        (B.orderEmbOfFin rfl).lt_iff_lt.1 (by simpa [hxe] using hix)
      exact this
    rw [← hxe]
    exact (B.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.2 hr_lt)

/-- An arc `(i, j)` in `π` corresponds to two consecutive elements in the sorted list
`B.sort (· ≤ ·)` of some block `B ∈ π.parts`. -/
theorem isArc_iff_exists_sort {π : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} :
    IsArc π i j ↔ ∃ B ∈ π.parts, ∃ (r : ℕ) (hr : r + 1 < (B.sort (· ≤ ·)).length),
      (B.sort (· ≤ ·))[r] = i ∧ (B.sort (· ≤ ·))[r + 1] = j := by
  rw [isArc_iff_exists_orderEmbOfFin]
  constructor <;> rintro ⟨B, hB, r, hr, hi, hj⟩ <;>
    exact ⟨B, hB, r, by simpa [Finset.length_sort] using hr,
      by simpa [Finset.orderEmbOfFin_apply] using hi,
      by simpa [Finset.orderEmbOfFin_apply] using hj⟩

/-- The finset of all arcs `(i, j)` in the linear representation of `π`. -/
def arcs (π : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter fun a ↦ IsArc π a.1 a.2

/-- Unfolding lemma for `arcs`. -/
theorem arcs_def {π : Finpartition (Finset.univ : Finset (Fin n))} :
    arcs π = (Finset.univ : Finset (Fin n × Fin n)).filter fun a ↦ IsArc π a.1 a.2 :=
  rfl

@[simp, grind =]
theorem mem_arcs_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {a : Fin n × Fin n} :
    a ∈ arcs π ↔ IsArc π a.1 a.2 := by simp [arcs]

/-- Membership in `arcs π` via consecutive elements in sorted blocks `B.sort (· ≤ ·)`. -/
theorem mem_arcs_iff_exists_sort {π : Finpartition (Finset.univ : Finset (Fin n))}
    {a : Fin n × Fin n} :
    a ∈ arcs π ↔ ∃ B ∈ π.parts, ∃ (r : ℕ) (hr : r + 1 < (B.sort (· ≤ ·)).length),
      (B.sort (· ≤ ·))[r] = a.1 ∧ (B.sort (· ≤ ·))[r + 1] = a.2 := by
  rw [mem_arcs_iff, isArc_iff_exists_sort]

/-- The discrete partition into singletons has no arcs. -/
@[simp]
theorem arcs_bot (n : ℕ) :
    arcs (⊥ : Finpartition (Finset.univ : Finset (Fin n))) = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_arcs_iff, notMem_empty, iff_false]
  intro h
  have hj := h.mem_part
  rw [Finpartition.part_bot (mem_univ i), mem_singleton] at hj
  exact h.ne hj.symm

/-- The unique right neighbor of `i` in `π` along an outgoing arc, if one exists. -/
def partnerRight (π : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    Option (Fin n) :=
  let s := (Finset.univ : Finset (Fin n)).filter fun j ↦ IsArc π i j
  if h : s.Nonempty then some (s.min' h) else none

@[simp, grind =]
theorem partnerRight_eq_some_iff {π : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} : partnerRight π i = some j ↔ IsArc π i j := by
  dsimp only [partnerRight]
  let s := (Finset.univ : Finset (Fin n)).filter fun k ↦ IsArc π i k
  split_ifs with h
  · constructor
    · intro hj
      have hmem := Finset.min'_mem s h
      rw [Option.some.inj hj] at hmem
      exact (mem_filter.1 hmem).2
    · intro hij
      congr 1
      have hmem := Finset.min'_mem s h
      exact isArc_unique_right (mem_filter.1 hmem).2 hij
  · simp only [false_iff]
    intro hij
    exact h ⟨j, mem_filter.2 ⟨mem_univ j, hij⟩⟩

@[simp, grind =]
theorem partnerRight_eq_none_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {i : Fin n} :
    partnerRight π i = none ↔ ¬ ∃ j : Fin n, IsArc π i j := by
  cases hpr : partnerRight π i with
  | none =>
      refine ⟨fun _ ⟨j, hj⟩ ↦ ?_, fun _ ↦ rfl⟩
      have hsome := partnerRight_eq_some_iff.2 hj
      rw [hpr] at hsome
      cases hsome
  | some j =>
      simp only [reduceCtorEq, false_iff, not_not]
      exact ⟨j, partnerRight_eq_some_iff.1 hpr⟩

/-- The unique left neighbor of `j` in `π` along an incoming arc, if one exists. -/
def partnerLeft (π : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin n) :
    Option (Fin n) :=
  let s := (Finset.univ : Finset (Fin n)).filter fun i ↦ IsArc π i j
  if h : s.Nonempty then some (s.max' h) else none

@[simp, grind =]
theorem partnerLeft_eq_some_iff {π : Finpartition (Finset.univ : Finset (Fin n))}
    {i j : Fin n} : partnerLeft π j = some i ↔ IsArc π i j := by
  dsimp only [partnerLeft]
  let s := (Finset.univ : Finset (Fin n)).filter fun k ↦ IsArc π k j
  split_ifs with h
  · constructor
    · intro hi
      have hmem := Finset.max'_mem s h
      rw [Option.some.inj hi] at hmem
      exact (mem_filter.1 hmem).2
    · intro hij
      congr 1
      have hmem := Finset.max'_mem s h
      exact isArc_unique_left (mem_filter.1 hmem).2 hij
  · simp only [false_iff]
    intro hij
    exact h ⟨i, mem_filter.2 ⟨mem_univ i, hij⟩⟩

@[simp, grind =]
theorem partnerLeft_eq_none_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {j : Fin n} :
    partnerLeft π j = none ↔ ¬ ∃ i : Fin n, IsArc π i j := by
  cases hpl : partnerLeft π j with
  | none =>
      refine ⟨fun _ ⟨i, hi⟩ ↦ ?_, fun _ ↦ rfl⟩
      have hsome := partnerLeft_eq_some_iff.2 hi
      rw [hpl] at hsome
      cases hsome
  | some i =>
      simp only [reduceCtorEq, false_iff, not_not]
      exact ⟨i, partnerLeft_eq_some_iff.1 hpl⟩

/-- `partnerLeft` inverts `partnerRight`. -/
theorem partnerLeft_partnerRight {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : partnerRight π i = some j) : partnerLeft π j = some i :=
  partnerLeft_eq_some_iff.2 (partnerRight_eq_some_iff.1 h)

/-- `partnerRight` inverts `partnerLeft`. -/
theorem partnerRight_partnerLeft {π : Finpartition (Finset.univ : Finset (Fin n))} {i j : Fin n}
    (h : partnerLeft π j = some i) : partnerRight π i = some j :=
  partnerRight_eq_some_iff.2 (partnerLeft_eq_some_iff.1 h)

end LinearRepresentation

section VertexRoles

variable {n : ℕ}

/-- Vertex `v` has an outgoing arc in `π`. -/
def HasOutgoing (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  ∃ j : Fin n, IsArc π v j

/-- Unfolding lemma for `HasOutgoing`. -/
theorem hasOutgoing_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    HasOutgoing π v ↔ ∃ j : Fin n, IsArc π v j :=
  Iff.rfl

/-- Decidability of `HasOutgoing`. -/
instance instDecidableHasOutgoing (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (HasOutgoing π v) :=
  inferInstanceAs (Decidable (∃ j : Fin n, IsArc π v j))

/-- `v` has an outgoing arc iff its part contains an element strictly greater than `v`. -/
theorem hasOutgoing_iff_exists_gt {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    HasOutgoing π v ↔ ∃ j ∈ π.part v, v < j := by
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.mem_part, hj.lt⟩, fun ⟨j, hjv, hlt⟩ ↦ ?_⟩
  let s := (π.part v).filter (fun x ↦ v < x)
  have hs : s.Nonempty := ⟨j, mem_filter.2 ⟨hjv, hlt⟩⟩
  have hm := min'_mem s hs
  rw [mem_filter] at hm
  exact ⟨s.min' hs,
    isArc_iff_part.2 ⟨hm.2, hm.1, fun x hx hvx ↦ min'_le s x (mem_filter.2 ⟨hx, hvx⟩)⟩⟩

/-- `v` has an outgoing arc iff it is not the maximum element of its part. -/
theorem hasOutgoing_iff_not_forall_le {π : Finpartition (Finset.univ : Finset (Fin n))}
    {v : Fin n} : HasOutgoing π v ↔ ¬ ∀ y ∈ π.part v, y ≤ v := by
  rw [hasOutgoing_iff_exists_gt]
  push Not
  rfl

/-- Vertex `v` has an incoming arc in `π`. -/
def HasIncoming (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  ∃ i : Fin n, IsArc π i v

/-- Unfolding lemma for `HasIncoming`. -/
theorem hasIncoming_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    HasIncoming π v ↔ ∃ i : Fin n, IsArc π i v :=
  Iff.rfl

/-- Decidability of `HasIncoming`. -/
instance instDecidableHasIncoming (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (HasIncoming π v) :=
  inferInstanceAs (Decidable (∃ i : Fin n, IsArc π i v))

/-- `v` has an incoming arc iff its part contains an element strictly less than `v`. -/
theorem hasIncoming_iff_exists_lt {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    HasIncoming π v ↔ ∃ i ∈ π.part v, i < v := by
  constructor
  · rintro ⟨i, hi⟩
    have hiv : i ∈ π.part v := hi.part_eq ▸ π.mem_part (mem_univ i)
    exact ⟨i, hiv, hi.lt⟩
  · rintro ⟨i, hiv, hlt⟩
    let s := (π.part v).filter (fun x ↦ x < v)
    have hs : s.Nonempty := ⟨i, mem_filter.2 ⟨hiv, hlt⟩⟩
    have hm := max'_mem s hs
    rw [mem_filter] at hm
    have hpart : π.part (s.max' hs) = π.part v :=
      (π.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)).1 hm.1
    refine ⟨s.max' hs, isArc_iff_part.2 ⟨hm.2, hpart ▸ π.mem_part (mem_univ v), fun x hx hmx ↦ ?_⟩⟩
    by_contra hxv
    have hltv : x < v := lt_of_not_ge hxv
    have hx' : x ∈ s := mem_filter.2 ⟨hpart ▸ hx, hltv⟩
    exact not_lt_of_ge (le_max' s x hx') hmx

/-- `v` has an incoming arc iff it is not the minimum element of its part. -/
theorem hasIncoming_iff_not_forall_ge {π : Finpartition (Finset.univ : Finset (Fin n))}
    {v : Fin n} : HasIncoming π v ↔ ¬ ∀ x ∈ π.part v, v ≤ x := by
  rw [hasIncoming_iff_exists_lt]
  push Not
  rfl

/-- Vertex `v` is an *opener* of `π`: it starts an arc and has no incoming arc (minimal element
of a non-singleton block). -/
def IsOpener (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  HasOutgoing π v ∧ ¬ HasIncoming π v

/-- Unfolding lemma for `IsOpener`. -/
theorem isOpener_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsOpener π v ↔ (∃ j : Fin n, IsArc π v j) ∧ ¬ ∃ i : Fin n, IsArc π i v :=
  Iff.rfl

/-- Decidability of `IsOpener`. -/
instance instDecidableIsOpener (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (IsOpener π v) :=
  inferInstanceAs (Decidable (HasOutgoing π v ∧ ¬ HasIncoming π v))

/-- Vertex `v` is a *transient* of `π`: it has both an incoming arc and an outgoing arc. -/
def IsTransient (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  HasIncoming π v ∧ HasOutgoing π v

/-- Unfolding lemma for `IsTransient`. -/
theorem isTransient_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsTransient π v ↔ (∃ i : Fin n, IsArc π i v) ∧ ∃ k : Fin n, IsArc π v k :=
  Iff.rfl

/-- Decidability of `IsTransient`. -/
instance instDecidableIsTransient (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (IsTransient π v) :=
  inferInstanceAs (Decidable (HasIncoming π v ∧ HasOutgoing π v))

/-- Vertex `v` is a *closer* of `π`: it ends an arc and has no outgoing arc (maximal element of a
non-singleton block). -/
def IsCloser (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  HasIncoming π v ∧ ¬ HasOutgoing π v

/-- Unfolding lemma for `IsCloser`. -/
theorem isCloser_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsCloser π v ↔ (∃ i : Fin n, IsArc π i v) ∧ ¬ ∃ k : Fin n, IsArc π v k :=
  Iff.rfl

/-- Decidability of `IsCloser`. -/
instance instDecidableIsCloser (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (IsCloser π v) :=
  inferInstanceAs (Decidable (HasIncoming π v ∧ ¬ HasOutgoing π v))

/-- Vertex `v` is a *singleton* of `π`: `{v}` is a block of `π`. -/
def IsSingleton (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) : Prop :=
  {v} ∈ π.parts

/-- Unfolding lemma for `IsSingleton`. -/
theorem isSingleton_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsSingleton π v ↔ {v} ∈ π.parts :=
  Iff.rfl

/-- Decidability of `IsSingleton`. -/
instance instDecidableIsSingleton (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    Decidable (IsSingleton π v) :=
  inferInstanceAs (Decidable ({v} ∈ π.parts))

/-- `v` is a singleton of `π` iff its part is `{v}`. -/
theorem isSingleton_iff_part_eq {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsSingleton π v ↔ π.part v = {v} :=
  ⟨fun h ↦ π.part_eq_of_mem h (mem_singleton_self v), fun h ↦ by
    rw [isSingleton_iff, ← h]
    exact π.part_mem.2 (mem_univ v)⟩

/-- `v` is a singleton of `π` iff it has neither an incoming nor an outgoing arc. -/
theorem isSingleton_iff_not_incoming_not_outgoing
    {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    IsSingleton π v ↔ ¬ HasIncoming π v ∧ ¬ HasOutgoing π v := by
  rw [isSingleton_iff_part_eq, hasIncoming_iff_exists_lt, hasOutgoing_iff_exists_gt]
  push Not
  constructor
  · intro h
    rw [h]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [mem_singleton.1 hx]
    · rw [mem_singleton.1 hy]
  · rintro ⟨hge, hle⟩
    ext x
    rw [mem_singleton]
    refine ⟨fun hx ↦ le_antisymm (hle x hx) (hge x hx), fun hxv ↦ ?_⟩
    rw [hxv]
    exact π.mem_part (mem_univ v)

/-- Every vertex of `Fin n` is uniquely an opener, a transient, a closer, or a singleton. -/
theorem isOpener_or_isTransient_or_isCloser_or_isSingleton
    (π : Finpartition (Finset.univ : Finset (Fin n))) (v : Fin n) :
    IsOpener π v ∨ IsTransient π v ∨ IsCloser π v ∨ IsSingleton π v := by
  by_cases hi : HasIncoming π v <;> by_cases ho : HasOutgoing π v
  · exact Or.inr (Or.inl ⟨hi, ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hi, ho⟩))
  · exact Or.inl ⟨ho, hi⟩
  · exact Or.inr (Or.inr (Or.inr (isSingleton_iff_not_incoming_not_outgoing.2 ⟨hi, ho⟩)))

/-- The finset of opener vertices of `π`. -/
def openers (π : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun v ↦ IsOpener π v

/-- The finset of transient vertices of `π`. -/
def transients (π : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun v ↦ IsTransient π v

/-- The finset of closer vertices of `π`. -/
def closers (π : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun v ↦ IsCloser π v

/-- The finset of singleton vertices of `π`. -/
def singletons (π : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun v ↦ IsSingleton π v

@[simp, grind =]
theorem mem_openers_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    v ∈ openers π ↔ IsOpener π v := by simp [openers]

@[simp, grind =]
theorem mem_transients_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    v ∈ transients π ↔ IsTransient π v := by simp [transients]

@[simp, grind =]
theorem mem_closers_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    v ∈ closers π ↔ IsCloser π v := by simp [closers]

@[simp, grind =]
theorem mem_singletons_iff {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n} :
    v ∈ singletons π ↔ IsSingleton π v := by simp [singletons]

/-- The number of vertices with an outgoing arc equals `(arcs π).card`. -/
theorem card_filter_hasOutgoing_eq (π : Finpartition (Finset.univ : Finset (Fin n))) :
    #((Finset.univ : Finset (Fin n)).filter fun v ↦ HasOutgoing π v) = (arcs π).card := by
  symm
  refine Finset.card_bij (fun a _ ↦ a.1) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) ?_
  · rw [mem_arcs_iff] at ha
    exact mem_filter.2 ⟨mem_univ a.1, ⟨a.2, ha⟩⟩
  · rw [mem_arcs_iff] at ha₁ ha₂
    exact Prod.ext heq (isArc_unique_right ha₁ (heq ▸ ha₂))
  · intro v hv
    obtain ⟨j, hj⟩ := (mem_filter.1 hv).2
    exact ⟨(v, j), mem_arcs_iff.2 hj, rfl⟩

/-- The number of vertices with an incoming arc equals `(arcs π).card`. -/
theorem card_filter_hasIncoming_eq (π : Finpartition (Finset.univ : Finset (Fin n))) :
    #((Finset.univ : Finset (Fin n)).filter fun v ↦ HasIncoming π v) = (arcs π).card := by
  symm
  refine Finset.card_bij (fun a _ ↦ a.2) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) ?_
  · rw [mem_arcs_iff] at ha
    exact mem_filter.2 ⟨mem_univ a.2, ⟨a.1, ha⟩⟩
  · rw [mem_arcs_iff] at ha₁ ha₂
    exact Prod.ext (isArc_unique_left ha₁ (heq ▸ ha₂)) heq
  · intro v hv
    obtain ⟨i, hi⟩ := (mem_filter.1 hv).2
    exact ⟨(i, v), mem_arcs_iff.2 hi, rfl⟩

/-- The fundamental arc-block cardinality identity: `|(arcs π)| + |π.parts| = n`. -/
theorem card_arcs_eq (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (arcs π).card + π.parts.card = n := by
  have hnot :
      #((Finset.univ : Finset (Fin n)).filter fun v ↦ ¬ HasOutgoing π v) = π.parts.card := by
    have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v ↦ ¬ HasOutgoing π v) =
        (Finset.univ : Finset (Fin n)).filter fun v ↦ ∀ y ∈ π.part v, y ≤ v := by
      ext v
      simp [hasOutgoing_iff_not_forall_le]
    rw [hfilt]
    convert Finpartition.card_filter_forall_mem_part_le π
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun v ↦ HasOutgoing π v)
  rw [card_filter_hasOutgoing_eq, hnot, Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum

/-- A partition of a nonempty finite set has strictly fewer arcs than vertices. -/
theorem card_arcs_lt (π : Finpartition (Finset.univ : Finset (Fin n))) (hn : 0 < n) :
    (arcs π).card < n := by
  have hparts : 0 < π.parts.card :=
    Finset.card_pos.2 (π.parts_nonempty (by simpa [Finset.univ_eq_empty_iff] using hn.ne'))
  have hsum := card_arcs_eq π
  omega

/-- Any partition of `Fin n` has at most `n - 1` arcs. -/
theorem card_arcs_le_pred (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (arcs π).card ≤ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum := card_arcs_eq π
    omega
  · exact Nat.le_sub_one_of_lt (card_arcs_lt π hn)

/-- `openers π` and `transients π` partition the vertices with outgoing arcs. -/
theorem openers_union_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    openers π ∪ transients π = (Finset.univ : Finset (Fin n)).filter fun v ↦ HasOutgoing π v := by
  ext v
  simp only [mem_union, mem_openers_iff, mem_transients_iff, mem_filter, mem_univ, true_and,
    IsOpener, IsTransient]
  tauto

/-- `openers π` and `transients π` are disjoint. -/
theorem disjoint_openers_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Disjoint (openers π) (transients π) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_openers_iff] at hv₁
  rw [mem_transients_iff] at hv₂
  exact hv₁.2 hv₂.1

/-- `closers π` and `transients π` partition the vertices with incoming arcs. -/
theorem closers_union_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    closers π ∪ transients π = (Finset.univ : Finset (Fin n)).filter fun v ↦ HasIncoming π v := by
  ext v
  simp only [mem_union, mem_closers_iff, mem_transients_iff, mem_filter, mem_univ, true_and,
    IsCloser, IsTransient]
  tauto

/-- `closers π` and `transients π` are disjoint. -/
theorem disjoint_closers_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Disjoint (closers π) (transients π) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_closers_iff] at hv₁
  rw [mem_transients_iff] at hv₂
  exact hv₁.2 hv₂.2

/-- `(openers π ∪ transients π).card = (arcs π).card`. -/
theorem card_openers_union_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (openers π ∪ transients π).card = (arcs π).card := by
  rw [openers_union_transients, card_filter_hasOutgoing_eq]

/-- `(closers π ∪ transients π).card = (arcs π).card`. -/
theorem card_closers_union_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (closers π ∪ transients π).card = (arcs π).card := by
  rw [closers_union_transients, card_filter_hasIncoming_eq]

/-- `(openers π).card + (transients π).card = (arcs π).card`. -/
theorem card_openers_add_card_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (openers π).card + (transients π).card = (arcs π).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_openers_transients π),
    card_openers_union_transients]

/-- `(closers π).card + (transients π).card = (arcs π).card`. -/
theorem card_closers_add_card_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (closers π).card + (transients π).card = (arcs π).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_closers_transients π),
    card_closers_union_transients]

/-- Every partition has the same number of openers and closers. -/
theorem card_openers_eq_card_closers (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (openers π).card = (closers π).card := by
  have h1 := card_openers_add_card_transients π
  have h2 := card_closers_add_card_transients π
  omega

/-- `(openers π).card + (singletons π).card = π.parts.card`. -/
theorem card_openers_add_card_singletons (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (openers π).card + (singletons π).card = π.parts.card := by
  have hunion : openers π ∪ singletons π =
      (Finset.univ : Finset (Fin n)).filter fun v ↦ ¬ HasIncoming π v := by
    ext v
    simp only [mem_union, mem_openers_iff, mem_singletons_iff, mem_filter, mem_univ, true_and,
      IsOpener, isSingleton_iff_not_incoming_not_outgoing]
    tauto
  have hdisj : Disjoint (openers π) (singletons π) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_openers_iff] at hv₁
    rw [mem_singletons_iff, isSingleton_iff_not_incoming_not_outgoing] at hv₂
    exact hv₂.2 hv₁.1
  have hnot :
      #((Finset.univ : Finset (Fin n)).filter fun v ↦ ¬ HasIncoming π v) = π.parts.card := by
    have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v ↦ ¬ HasIncoming π v) =
        (Finset.univ : Finset (Fin n)).filter fun v ↦ ∀ x ∈ π.part v, v ≤ x := by
      ext v
      simp [hasIncoming_iff_not_forall_ge]
    rw [hfilt]
    convert Finpartition.card_filter_forall_mem_part_ge π
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hnot]

/-- `(closers π).card + (singletons π).card = π.parts.card`. -/
theorem card_closers_add_card_singletons (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (closers π).card + (singletons π).card = π.parts.card := by
  rw [← card_openers_eq_card_closers, card_openers_add_card_singletons]

/-- The four vertex role finsets cover `Fin n`. -/
theorem roles_union_eq_univ (π : Finpartition (Finset.univ : Finset (Fin n))) :
    openers π ∪ transients π ∪ closers π ∪ singletons π = Finset.univ := by
  ext v
  simp only [mem_union, mem_openers_iff, mem_transients_iff, mem_closers_iff,
    mem_singletons_iff, mem_univ, iff_true, or_assoc]
  exact isOpener_or_isTransient_or_isCloser_or_isSingleton π v

/-- The four role counts sum to `n`. -/
theorem card_roles_sum (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (openers π).card + (transients π).card + (closers π).card + (singletons π).card = n := by
  have h1 := card_openers_add_card_transients π
  have h2 := card_closers_add_card_singletons π
  have h3 := card_arcs_eq π
  omega

end VertexRoles

section ArcPatterns

variable {n : ℕ}

/-- Two arcs `a = (i₁, j₁)` and `b = (i₂, j₂)` form a *nesting* when `i₁ < i₂ < j₂ < j₁`. -/
def IsNesting (a b : Fin n × Fin n) : Prop :=
  a.1 < b.1 ∧ b.1 < b.2 ∧ b.2 < a.2

/-- A nesting `a, b` is a *$k$-left nesting* when `b.1 - a.1 ≤ k`. -/
def IsLeftNesting (k : ℕ) (a b : Fin n × Fin n) : Prop :=
  IsNesting a b ∧ b.1.val - a.1.val ≤ k

/-- A nesting `a, b` is a *$k$-right nesting* when `a.2 - b.2 ≤ k`. -/
def IsRightNesting (k : ℕ) (a b : Fin n × Fin n) : Prop :=
  IsNesting a b ∧ a.2.val - b.2.val ≤ k

/-- Two arcs `a = (i₁, j₁)` and `b = (i₂, j₂)` form a *crossing* when `i₁ < i₂ < j₁ < j₂`. -/
def IsCrossing (a b : Fin n × Fin n) : Prop :=
  a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2

/-- A crossing `a, b` is a *$k$-left crossing* when `b.1 - a.1 ≤ k`. -/
def IsLeftCrossing (k : ℕ) (a b : Fin n × Fin n) : Prop :=
  IsCrossing a b ∧ b.1.val - a.1.val ≤ k

/-- A crossing `a, b` is a *$k$-right crossing* when `b.2 - a.2 ≤ k`. -/
def IsRightCrossing (k : ℕ) (a b : Fin n × Fin n) : Prop :=
  IsCrossing a b ∧ b.2.val - a.2.val ≤ k

/-- Two arcs `a = (i₁, j₁)` and `b = (i₂, j₂)` form a *neighbor alignment* when `i₂ = j₁ + 1`. -/
def IsNeighborAlignment (a b : Fin n × Fin n) : Prop :=
  a.1 < a.2 ∧ b.1 < b.2 ∧ b.1.val = a.2.val + 1

/-- Two arcs `a = (i, j)` and `b = (j, k)` form a *2-path* when `i < j < k`. -/
def IsTwoPath (a b : Fin n × Fin n) : Prop :=
  a.1 < a.2 ∧ a.2 = b.1 ∧ b.1 < b.2

@[simp, grind =]
theorem isNesting_iff {a b : Fin n × Fin n} :
    IsNesting a b ↔ a.1 < b.1 ∧ b.1 < b.2 ∧ b.2 < a.2 := Iff.rfl

@[simp, grind =]
theorem isLeftNesting_iff {k : ℕ} {a b : Fin n × Fin n} :
    IsLeftNesting k a b ↔ a.1 < b.1 ∧ b.1 < b.2 ∧ b.2 < a.2 ∧ b.1.val ≤ a.1.val + k := by
  refine ⟨fun ⟨h, hle⟩ ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩, fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩⟩
  · have : a.1.val < b.1.val := h.1; omega
  · omega

@[simp, grind =]
theorem isRightNesting_iff {k : ℕ} {a b : Fin n × Fin n} :
    IsRightNesting k a b ↔ a.1 < b.1 ∧ b.1 < b.2 ∧ b.2 < a.2 ∧ a.2.val ≤ b.2.val + k := by
  refine ⟨fun ⟨h, hle⟩ ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩, fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩⟩
  · have : b.2.val < a.2.val := h.2.2; omega
  · omega

@[simp, grind =]
theorem isCrossing_iff {a b : Fin n × Fin n} :
    IsCrossing a b ↔ a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 := Iff.rfl

@[simp, grind =]
theorem isLeftCrossing_iff {k : ℕ} {a b : Fin n × Fin n} :
    IsLeftCrossing k a b ↔ a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 ∧ b.1.val ≤ a.1.val + k := by
  refine ⟨fun ⟨h, hle⟩ ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩, fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩⟩
  · have : a.1.val < b.1.val := h.1; omega
  · omega

@[simp, grind =]
theorem isRightCrossing_iff {k : ℕ} {a b : Fin n × Fin n} :
    IsRightCrossing k a b ↔ a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2 ∧ b.2.val ≤ a.2.val + k := by
  refine ⟨fun ⟨h, hle⟩ ↦ ⟨h.1, h.2.1, h.2.2, ?_⟩, fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩⟩
  · have : a.2.val < b.2.val := h.2.2; omega
  · omega

@[simp, grind =]
theorem isNeighborAlignment_iff {a b : Fin n × Fin n} :
    IsNeighborAlignment a b ↔ a.1 < a.2 ∧ b.1 < b.2 ∧ b.1.val = a.2.val + 1 := Iff.rfl

@[simp, grind =]
theorem isTwoPath_iff {a b : Fin n × Fin n} :
    IsTwoPath a b ↔ a.1 < a.2 ∧ a.2 = b.1 ∧ b.1 < b.2 := Iff.rfl

/-- Decidability of `IsNesting`. -/
instance instDecidableIsNesting (a b : Fin n × Fin n) : Decidable (IsNesting a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∧ b.1 < b.2 ∧ b.2 < a.2))

/-- Decidability of `IsLeftNesting`. -/
instance instDecidableIsLeftNesting (k : ℕ) (a b : Fin n × Fin n) :
    Decidable (IsLeftNesting k a b) :=
  inferInstanceAs (Decidable (IsNesting a b ∧ b.1.val - a.1.val ≤ k))

/-- Decidability of `IsRightNesting`. -/
instance instDecidableIsRightNesting (k : ℕ) (a b : Fin n × Fin n) :
    Decidable (IsRightNesting k a b) :=
  inferInstanceAs (Decidable (IsNesting a b ∧ a.2.val - b.2.val ≤ k))

/-- Decidability of `IsCrossing`. -/
instance instDecidableIsCrossing (a b : Fin n × Fin n) : Decidable (IsCrossing a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2))

/-- Decidability of `IsLeftCrossing`. -/
instance instDecidableIsLeftCrossing (k : ℕ) (a b : Fin n × Fin n) :
    Decidable (IsLeftCrossing k a b) :=
  inferInstanceAs (Decidable (IsCrossing a b ∧ b.1.val - a.1.val ≤ k))

/-- Decidability of `IsRightCrossing`. -/
instance instDecidableIsRightCrossing (k : ℕ) (a b : Fin n × Fin n) :
    Decidable (IsRightCrossing k a b) :=
  inferInstanceAs (Decidable (IsCrossing a b ∧ b.2.val - a.2.val ≤ k))

/-- Decidability of `IsNeighborAlignment`. -/
instance instDecidableIsNeighborAlignment (a b : Fin n × Fin n) :
    Decidable (IsNeighborAlignment a b) :=
  inferInstanceAs (Decidable (a.1 < a.2 ∧ b.1 < b.2 ∧ b.1.val = a.2.val + 1))

/-- Decidability of `IsTwoPath`. -/
instance instDecidableIsTwoPath (a b : Fin n × Fin n) : Decidable (IsTwoPath a b) :=
  inferInstanceAs (Decidable (a.1 < a.2 ∧ a.2 = b.1 ∧ b.1 < b.2))

/-- A 1-left nesting is a nesting with `b.1 = a.1 + 1`. -/
theorem isLeftNesting_one_iff {a b : Fin n × Fin n} :
    IsLeftNesting 1 a b ↔ IsNesting a b ∧ b.1.val = a.1.val + 1 := by
  rw [isLeftNesting_iff, isNesting_iff]
  refine ⟨fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩, fun ⟨⟨h1, h2, h3⟩, heq⟩ ↦
    ⟨h1, h2, h3, by omega⟩⟩
  have : a.1.val < b.1.val := h1; omega

/-- A 1-right nesting is a nesting with `a.2 = b.2 + 1`. -/
theorem isRightNesting_one_iff {a b : Fin n × Fin n} :
    IsRightNesting 1 a b ↔ IsNesting a b ∧ a.2.val = b.2.val + 1 := by
  rw [isRightNesting_iff, isNesting_iff]
  refine ⟨fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩, fun ⟨⟨h1, h2, h3⟩, heq⟩ ↦
    ⟨h1, h2, h3, by omega⟩⟩
  have : b.2.val < a.2.val := h3; omega

/-- A 1-left crossing is a crossing with `b.1 = a.1 + 1`. -/
theorem isLeftCrossing_one_iff {a b : Fin n × Fin n} :
    IsLeftCrossing 1 a b ↔ IsCrossing a b ∧ b.1.val = a.1.val + 1 := by
  rw [isLeftCrossing_iff, isCrossing_iff]
  refine ⟨fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩, fun ⟨⟨h1, h2, h3⟩, heq⟩ ↦
    ⟨h1, h2, h3, by omega⟩⟩
  have : a.1.val < b.1.val := h1; omega

/-- A 1-right crossing is a crossing with `b.2 = a.2 + 1`. -/
theorem isRightCrossing_one_iff {a b : Fin n × Fin n} :
    IsRightCrossing 1 a b ↔ IsCrossing a b ∧ b.2.val = a.2.val + 1 := by
  rw [isRightCrossing_iff, isCrossing_iff]
  refine ⟨fun ⟨h1, h2, h3, hle⟩ ↦ ⟨⟨h1, h2, h3⟩, ?_⟩, fun ⟨⟨h1, h2, h3⟩, heq⟩ ↦
    ⟨h1, h2, h3, by omega⟩⟩
  have : a.2.val < b.2.val := h3; omega

/-- Monotonicity of `k`-right crossings in `k`. -/
theorem IsRightCrossing.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a b : Fin n × Fin n}
    (h : IsRightCrossing k₁ a b) : IsRightCrossing k₂ a b :=
  ⟨h.1, le_trans h.2 hk⟩

/-- Monotonicity of `k`-right nestings in `k`. -/
theorem IsRightNesting.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a b : Fin n × Fin n}
    (h : IsRightNesting k₁ a b) : IsRightNesting k₂ a b :=
  ⟨h.1, le_trans h.2 hk⟩

/-- The finset of neighbor alignments `(a, b)` of arcs in `π`. -/
def neighborAlignments (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (arcs π ×ˢ arcs π).filter fun p ↦ IsNeighborAlignment p.1 p.2

@[simp, grind =]
theorem mem_neighborAlignments_iff {π : Finpartition (Finset.univ : Finset (Fin n))}
    {p : (Fin n × Fin n) × (Fin n × Fin n)} :
    p ∈ neighborAlignments π ↔
      IsArc π p.1.1 p.1.2 ∧ IsArc π p.2.1 p.2.2 ∧ p.2.1.val = p.1.2.val + 1 := by
  simp only [neighborAlignments, mem_filter, mem_product, mem_arcs_iff, isNeighborAlignment_iff]
  exact ⟨fun ⟨⟨h₁, h₂⟩, _, _, heq⟩ ↦ ⟨h₁, h₂, heq⟩,
    fun ⟨h₁, h₂, heq⟩ ↦ ⟨⟨h₁, h₂⟩, h₁.lt, h₂.lt, heq⟩⟩

/-- Every neighbor alignment is uniquely determined by its first arc. -/
theorem card_neighborAlignments_eq_card_filter_arcs
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (neighborAlignments π).card =
      #(arcs π |>.filter fun a ↦ ∃ b ∈ arcs π, b.1.val = a.2.val + 1) := by
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) ?_
  · rw [mem_neighborAlignments_iff] at hp
    exact mem_filter.2 ⟨mem_arcs_iff.2 hp.1, p.2, mem_arcs_iff.2 hp.2.1, hp.2.2⟩
  · rw [mem_neighborAlignments_iff] at hp₁ hp₂
    have h21 : p₁.2.1 = p₂.2.1 := Fin.ext (by rw [hp₁.2.2, hp₂.2.2, heq])
    exact Prod.ext heq (Prod.ext h21 (isArc_unique_right hp₁.2.1 (h21 ▸ hp₂.2.1)))
  · rintro a ha
    obtain ⟨ha_mem, b, hb_mem, hab⟩ := mem_filter.1 ha
    exact ⟨(a, b), mem_neighborAlignments_iff.2
      ⟨mem_arcs_iff.1 ha_mem, mem_arcs_iff.1 hb_mem, hab⟩, rfl⟩

/-- Neighbor alignments are also in bijection with vertices `j` having an incoming arc such that
`j + 1` has an outgoing arc. -/
theorem card_neighborAlignments_eq_card_filter_vertex
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (neighborAlignments π).card =
      #((Finset.univ : Finset (Fin n)).filter fun j ↦
        HasIncoming π j ∧ ∃ (hj : j.val + 1 < n), HasOutgoing π ⟨j.val + 1, hj⟩) := by
  refine Finset.card_bij (fun p _ ↦ p.1.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) ?_
  · rw [mem_neighborAlignments_iff] at hp
    have hj : p.1.2.val + 1 < n := hp.2.2 ▸ p.2.1.isLt
    have h21 : ⟨p.1.2.val + 1, hj⟩ = p.2.1 := Fin.ext hp.2.2.symm
    exact mem_filter.2 ⟨mem_univ _, ⟨p.1.1, hp.1⟩, hj, ⟨p.2.2, h21.symm ▸ hp.2.1⟩⟩
  · rw [mem_neighborAlignments_iff] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := Prod.ext (isArc_unique_left hp₁.1 (heq ▸ hp₂.1)) heq
    have h21 : p₁.2.1 = p₂.2.1 := Fin.ext (by rw [hp₁.2.2, hp₂.2.2, heq])
    exact Prod.ext h1 (Prod.ext h21 (isArc_unique_right hp₁.2.1 (h21 ▸ hp₂.2.1)))
  · intro j hj
    obtain ⟨_, ⟨i, hi⟩, hlt, ⟨k, hk⟩⟩ := mem_filter.1 hj
    exact ⟨((i, j), (⟨j.val + 1, hlt⟩, k)), mem_neighborAlignments_iff.2 ⟨hi, hk, rfl⟩, rfl⟩

/-- The finset of 2-paths `(a, b)` of arcs in `π`. -/
def twoPaths (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (arcs π ×ˢ arcs π).filter fun p ↦ IsTwoPath p.1 p.2

@[simp, grind =]
theorem mem_twoPaths_iff {π : Finpartition (Finset.univ : Finset (Fin n))}
    {p : (Fin n × Fin n) × (Fin n × Fin n)} :
    p ∈ twoPaths π ↔ IsArc π p.1.1 p.1.2 ∧ IsArc π p.2.1 p.2.2 ∧ p.1.2 = p.2.1 := by
  simp only [twoPaths, mem_filter, mem_product, mem_arcs_iff, isTwoPath_iff]
  exact ⟨fun ⟨⟨h₁, h₂⟩, _, heq, _⟩ ↦ ⟨h₁, h₂, heq⟩,
    fun ⟨h₁, h₂, heq⟩ ↦ ⟨⟨h₁, h₂⟩, h₁.lt, heq, h₂.lt⟩⟩

/-- The number of 2-paths of `π` equals the number of transients of `π`. -/
theorem card_twoPaths_eq_card_transients (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (twoPaths π).card = (transients π).card := by
  refine Finset.card_bij (fun p _ ↦ p.1.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) ?_
  · rw [mem_twoPaths_iff] at hp
    rw [mem_transients_iff]
    exact ⟨⟨p.1.1, hp.1⟩, ⟨p.2.2, hp.2.2 ▸ hp.2.1⟩⟩
  · rw [mem_twoPaths_iff] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := Prod.ext (isArc_unique_left hp₁.1 (heq ▸ hp₂.1)) heq
    have h21 : p₁.2.1 = p₂.2.1 := hp₁.2.2.symm.trans (heq.trans hp₂.2.2)
    exact Prod.ext h1 (Prod.ext h21 (isArc_unique_right hp₁.2.1 (h21 ▸ hp₂.2.1)))
  · intro v hv
    rw [mem_transients_iff] at hv
    obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := hv
    exact ⟨((i, v), (v, k)), mem_twoPaths_iff.2 ⟨hi, hk, rfl⟩, rfl⟩

/-- `π` avoids `k`-right crossings when no two arcs of `π` form a `k`-right crossing. -/
def AvoidingRightCrossings (k : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightCrossing k a b

/-- `π` avoids `k`-left crossings when no two arcs of `π` form a `k`-left crossing. -/
def AvoidingLeftCrossings (k : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftCrossing k a b

/-- `π` avoids `k`-right nestings when no two arcs of `π` form a `k`-right nesting. -/
def AvoidingRightNestings (k : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightNesting k a b

/-- `π` avoids `k`-left nestings when no two arcs of `π` form a `k`-left nesting. -/
def AvoidingLeftNestings (k : ℕ) (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftNesting k a b

theorem avoidingRightCrossings_iff {k : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))} :
    AvoidingRightCrossings k π ↔ ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightCrossing k a b := Iff.rfl

theorem avoidingLeftCrossings_iff {k : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))} :
    AvoidingLeftCrossings k π ↔ ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftCrossing k a b := Iff.rfl

theorem avoidingRightNestings_iff {k : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))} :
    AvoidingRightNestings k π ↔ ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightNesting k a b := Iff.rfl

theorem avoidingLeftNestings_iff {k : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))} :
    AvoidingLeftNestings k π ↔ ∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftNesting k a b := Iff.rfl

/-- Decidability of `AvoidingRightCrossings`. -/
instance instDecidableAvoidingRightCrossings (k : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (AvoidingRightCrossings k π) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightCrossing k a b))

/-- Decidability of `AvoidingLeftCrossings`. -/
instance instDecidableAvoidingLeftCrossings (k : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (AvoidingLeftCrossings k π) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftCrossing k a b))

/-- Decidability of `AvoidingRightNestings`. -/
instance instDecidableAvoidingRightNestings (k : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (AvoidingRightNestings k π) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsRightNesting k a b))

/-- Decidability of `AvoidingLeftNestings`. -/
instance instDecidableAvoidingLeftNestings (k : ℕ)
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (AvoidingLeftNestings k π) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs π, ∀ b ∈ arcs π, ¬ IsLeftNesting k a b))

/-- Avoiding `k₂`-right crossings implies avoiding `k₁`-right crossings whenever `k₁ ≤ k₂`. -/
theorem AvoidingRightCrossings.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (h : AvoidingRightCrossings k₂ π) :
    AvoidingRightCrossings k₁ π :=
  fun a ha b hb hrc ↦ h a ha b hb (hrc.mono hk)

/-- Avoiding `k₂`-right nestings implies avoiding `k₁`-right nestings whenever `k₁ ≤ k₂`. -/
theorem AvoidingRightNestings.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (h : AvoidingRightNestings k₂ π) :
    AvoidingRightNestings k₁ π :=
  fun a ha b hb hrn ↦ h a ha b hb (hrn.mono hk)

end ArcPatterns

section PartialMatchingsAndClasses

variable {n : ℕ}

/-- A partition `π` is a *partial matching* if every block has size at most 2. -/
def IsPartialMatching (π : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∀ B ∈ π.parts, B.card ≤ 2

/-- Unfolding lemma for `IsPartialMatching`. -/
theorem isPartialMatching_iff {π : Finpartition (Finset.univ : Finset (Fin n))} :
    IsPartialMatching π ↔ ∀ B ∈ π.parts, B.card ≤ 2 := Iff.rfl

/-- Decidability of `IsPartialMatching`. -/
instance instDecidableIsPartialMatching (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Decidable (IsPartialMatching π) :=
  inferInstanceAs (Decidable (∀ B ∈ π.parts, B.card ≤ 2))

/-- A partial matching has no transient vertices. -/
theorem IsPartialMatching.not_isTransient {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hpm : IsPartialMatching π) (v : Fin n) : ¬ IsTransient π v := by
  rintro ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
  have hle : (π.part v).card ≤ 2 := hpm _ (π.part_mem.2 (mem_univ v))
  have hiv : i ∈ π.part v := hi.part_eq ▸ π.mem_part (mem_univ i)
  have hvv : v ∈ π.part v := π.mem_part (mem_univ v)
  have hkv : k ∈ π.part v := hk.mem_part
  have hsub : {i, v, k} ⊆ π.part v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({i, v, k} : Finset (Fin n)).card = 3 := by
    have hiv_ne : i ≠ v := hi.ne
    have hvk_ne : v ≠ k := hk.ne
    have hik_ne : i ≠ k := (hi.lt.trans hk.lt).ne
    rw [card_insert_of_notMem, card_pair hvk_ne]
    simp [hiv_ne, hik_ne]
  have h3le : 3 ≤ (π.part v).card := hcard3 ▸ card_le_card hsub
  omega

/-- A partition is a partial matching iff it has no transient vertices. -/
theorem isPartialMatching_iff_forall_not_transient
    {π : Finpartition (Finset.univ : Finset (Fin n))} :
    IsPartialMatching π ↔ ∀ v : Fin n, ¬ IsTransient π v := by
  refine ⟨IsPartialMatching.not_isTransient, fun hnot B hB ↦ ?_⟩
  by_contra hgt
  have h3 : 3 ≤ B.card := by omega
  let e := B.orderEmbOfFin rfl
  have h01 : (0 : ℕ) + 1 < B.card := by omega
  have h12 : (1 : ℕ) + 1 < B.card := by omega
  have ha01 : IsArc π (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) :=
    isArc_iff_exists_orderEmbOfFin.2 ⟨B, hB, 0, h01, rfl, rfl⟩
  have ha12 : IsArc π (e ⟨1, by omega⟩) (e ⟨2, by omega⟩) :=
    isArc_iff_exists_orderEmbOfFin.2 ⟨B, hB, 1, h12, rfl, rfl⟩
  exact hnot (e ⟨1, by omega⟩) ⟨⟨_, ha01⟩, ⟨_, ha12⟩⟩

/-- A partition is a partial matching iff `transients π = ∅`. -/
theorem isPartialMatching_iff_transients_eq_empty
    {π : Finpartition (Finset.univ : Finset (Fin n))} :
    IsPartialMatching π ↔ transients π = ∅ := by
  rw [isPartialMatching_iff_forall_not_transient, eq_empty_iff_forall_notMem]
  simp [mem_transients_iff]

/-- In a partial matching, openers coincide with vertices having an outgoing arc. -/
theorem IsPartialMatching.isOpener_iff_hasOutgoing
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) {v : Fin n} :
    IsOpener π v ↔ HasOutgoing π v := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hi ↦ hpm.not_isTransient v ⟨hi, h⟩⟩⟩

/-- In a partial matching, closers coincide with vertices having an incoming arc. -/
theorem IsPartialMatching.isCloser_iff_hasIncoming
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) {v : Fin n} :
    IsCloser π v ↔ HasIncoming π v := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ho ↦ hpm.not_isTransient v ⟨h, ho⟩⟩⟩

/-- In a partial matching, `(i, j)` is an arc iff `i < j` and `{i, j} ∈ π.parts`. -/
theorem IsPartialMatching.isArc_iff_pair_mem_parts
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) {i j : Fin n} :
    IsArc π i j ↔ i < j ∧ {i, j} ∈ π.parts := by
  constructor
  · intro h
    refine ⟨h.lt, ?_⟩
    have hsub : {i, j} ⊆ π.part i := insert_subset_iff.2 ⟨π.mem_part (mem_univ i),
      singleton_subset_iff.2 h.mem_part⟩
    have hcard : ({i, j} : Finset (Fin n)).card = 2 := card_pair h.ne
    have hle : (π.part i).card ≤ 2 := hpm _ (π.part_mem.2 (mem_univ i))
    have heq : {i, j} = π.part i := eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact π.part_mem.2 (mem_univ i)
  · rintro ⟨hij, hmem⟩
    have hpart : π.part i = {i, j} := π.part_eq_of_mem hmem (mem_insert_self i _)
    refine isArc_iff_part.2
      ⟨hij, hpart ▸ mem_insert_of_mem (mem_singleton_self j), fun x hx hix ↦ ?_⟩
    rw [hpart, mem_insert, mem_singleton] at hx
    rcases hx with hxi | hxj
    · rw [hxi] at hix
      exact absurd hix (lt_irrefl i)
    · rw [hxj]

/-- In a partial matching, the block of an arc `(i, j)` is `{i, j}`. -/
theorem IsPartialMatching.part_eq_pair_of_isArc
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) {i j : Fin n}
    (h : IsArc π i j) : π.part i = {i, j} :=
  π.part_eq_of_mem (hpm.isArc_iff_pair_mem_parts.1 h).2 (mem_insert_self i _)

/-- In a partial matching, `(openers π).card = (arcs π).card`. -/
theorem IsPartialMatching.card_openers_eq_card_arcs
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    (openers π).card = (arcs π).card := by
  have ht : transients π = ∅ := isPartialMatching_iff_transients_eq_empty.1 hpm
  have hsum := card_openers_add_card_transients π
  have hzero : (transients π).card = 0 := by simp [ht]
  omega

/-- In a partial matching, `(closers π).card = (arcs π).card`. -/
theorem IsPartialMatching.card_closers_eq_card_arcs
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    (closers π).card = (arcs π).card := by
  rw [← card_openers_eq_card_closers, hpm.card_openers_eq_card_arcs]

/-- In a partial matching of `Fin n`, `2 * (arcs π).card + (singletons π).card = n`. -/
theorem IsPartialMatching.two_mul_card_arcs_add_card_singletons
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    2 * (arcs π).card + (singletons π).card = n := by
  have ht : transients π = ∅ := isPartialMatching_iff_transients_eq_empty.1 hpm
  have ho := hpm.card_openers_eq_card_arcs
  have hc := hpm.card_closers_eq_card_arcs
  have hsum := card_roles_sum π
  simp only [ht, card_empty] at hsum
  omega

/-- A partial matching of `Fin n` satisfies `2 * (arcs π).card ≤ n`. -/
theorem IsPartialMatching.two_mul_card_arcs_le
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    2 * (arcs π).card ≤ n := by
  have hsum := hpm.two_mul_card_arcs_add_card_singletons
  omega

/-- In a partial matching, neighbor alignments correspond to closers immediately followed by an
opener. -/
theorem IsPartialMatching.card_neighborAlignments_eq
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    (neighborAlignments π).card =
      #((Finset.univ : Finset (Fin n)).filter fun j ↦
        IsCloser π j ∧ ∃ (hj : j.val + 1 < n), IsOpener π ⟨j.val + 1, hj⟩) := by
  rw [card_neighborAlignments_eq_card_filter_vertex]
  congr 1
  ext j
  simp [hpm.isCloser_iff_hasIncoming, hpm.isOpener_iff_hasOutgoing]

/-- The set `M(n, k)` of partial matchings of `Fin n` with `k` arcs. -/
abbrev MatchingSet (n k : ℕ) : Type :=
  {π : Finpartition (Finset.univ : Finset (Fin n)) // IsPartialMatching π ∧ (arcs π).card = k}

/-- The set `P(n, k)` of partial matchings of `Fin n` with `k` arcs avoiding 2-right crossings
and 1-right nestings. -/
abbrev PSet (n k : ℕ) : Type :=
  {π : Finpartition (Finset.univ : Finset (Fin n)) //
    IsPartialMatching π ∧ (arcs π).card = k ∧ AvoidingRightCrossings 2 π ∧
      AvoidingRightNestings 1 π}

/-- The set `T(n, k)` of partitions of `Fin n` with `k` arcs. -/
abbrev TSet (n k : ℕ) : Type :=
  {π : Finpartition (Finset.univ : Finset (Fin n)) // (arcs π).card = k}

/-- The set `CT(n, k)` of partitions of `Fin n` with `k` arcs avoiding 1-right crossings. -/
abbrev CTSet (n k : ℕ) : Type :=
  {π : Finpartition (Finset.univ : Finset (Fin n)) //
    (arcs π).card = k ∧ AvoidingRightCrossings 1 π}

/-- The cardinality `P(n, k)` of `PSet n k`. -/
def PCount (n k : ℕ) : ℕ :=
  Fintype.card (PSet n k)

/-- Unfolding lemma for `PCount`. -/
theorem pCount_def {n k : ℕ} : PCount n k = Fintype.card (PSet n k) :=
  rfl

/-- The cardinality `CT(n, k)` of `CTSet n k`. -/
def CTCount (n k : ℕ) : ℕ :=
  Fintype.card (CTSet n k)

/-- Unfolding lemma for `CTCount`. -/
theorem ctCount_def {n k : ℕ} : CTCount n k = Fintype.card (CTSet n k) :=
  rfl

/-- In a partition avoiding 1-right crossings and 1-right nestings, no two consecutive
vertices are both closers. -/
theorem not_isCloser_succ_of_avoiding {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hrc : AvoidingRightCrossings 1 π) (hrn : AvoidingRightNestings 1 π)
    {c : Fin n} (hc : c.val + 1 < n) (hcc : IsCloser π c) :
    ¬ IsCloser π ⟨c.val + 1, hc⟩ := by
  intro hc1
  let c1 : Fin n := ⟨c.val + 1, hc⟩
  obtain ⟨a, ha⟩ := hcc.1
  obtain ⟨b, hb⟩ := hc1.1
  have hab_ne : a ≠ b := fun h ↦ by
    have heq := isArc_unique_right ha (h ▸ hb)
    have : c.val = c.val + 1 := congrArg Fin.val heq
    omega
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hbc_ne : b ≠ c := fun h ↦ hcc.2 ⟨c1, h ▸ hb⟩
    have hbc_lt : b < c := by
      have hbc1 : b < c1 := hb.lt
      have hb_le : b ≤ c := Fin.le_iff_val_le_val.2 (Nat.le_of_lt_succ hbc1)
      exact lt_of_le_of_ne hb_le hbc_ne
    have hcross : IsRightCrossing 1 (a, c) (b, c1) :=
      isRightCrossing_one_iff.2 ⟨⟨hlt, hbc_lt, Nat.lt_succ_self c.val⟩, rfl⟩
    exact hrc (a, c) (mem_arcs_iff.2 ha) (b, c1) (mem_arcs_iff.2 hb) hcross
  · have hnest : IsRightNesting 1 (b, c1) (a, c) :=
      isRightNesting_one_iff.2 ⟨⟨hgt, ha.lt, Nat.lt_succ_self c.val⟩, rfl⟩
    exact hrn (b, c1) (mem_arcs_iff.2 hb) (a, c) (mem_arcs_iff.2 ha) hnest

/-- In any element of `PSet n k`, the successor of a closer is not a closer. -/
theorem PSet.not_isCloser_succ_of_isCloser {n k : ℕ} (M : PSet n k) {c : Fin n}
    (hc : c.val + 1 < n) (hcc : IsCloser M.1 c) : ¬ IsCloser M.1 ⟨c.val + 1, hc⟩ :=
  not_isCloser_succ_of_avoiding (M.2.2.2.1.mono (Nat.le_succ 1)) M.2.2.2.2 hc hcc

/-- In any element of `PSet n k`, the successor of a closer is either an opener or a singleton. -/
theorem PSet.isOpener_or_isSingleton_succ_of_isCloser {n k : ℕ} (M : PSet n k) {c : Fin n}
    (hc : c.val + 1 < n) (hcc : IsCloser M.1 c) :
    IsOpener M.1 ⟨c.val + 1, hc⟩ ∨ IsSingleton M.1 ⟨c.val + 1, hc⟩ := by
  rcases isOpener_or_isTransient_or_isCloser_or_isSingleton M.1 ⟨c.val + 1, hc⟩ with
    ho | ht | hc1 | hs
  · exact Or.inl ho
  · exact absurd ht (M.2.1.not_isTransient _)
  · exact absurd hc1 (M.not_isCloser_succ_of_isCloser hc hcc)
  · exact Or.inr hs

/-- Equivalence characterization for partial matchings avoiding 2-right crossings and 1-right
nestings: no two consecutive vertices are closers, and any two arcs ending at distance 2 with the
second starting before the first's closer must have the second starting before the first. -/
theorem isPartialMatching_avoiding_two_right_crossing_and_right_nesting_iff
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hpm : IsPartialMatching π) :
    (AvoidingRightCrossings 2 π ∧ AvoidingRightNestings 1 π) ↔
      (∀ (c : Fin n) (hc : c.val + 1 < n), ¬ (IsCloser π c ∧ IsCloser π ⟨c.val + 1, hc⟩)) ∧
      (∀ p₁ c₁ p₂ c₂ : Fin n, IsArc π p₁ c₁ → IsArc π p₂ c₂ →
        c₂.val = c₁.val + 2 → p₂ < c₁ → p₂ < p₁) := by
  constructor
  · rintro ⟨hrc, hrn⟩
    refine ⟨fun c hc ⟨hcc, hc1⟩ ↦
      not_isCloser_succ_of_avoiding (hrc.mono (Nat.le_succ 1)) hrn hc hcc hc1, ?_⟩
    intro p₁ c₁ p₂ c₂ h₁ h₂ hdist hp₂c₁
    have hp_ne : p₁ ≠ p₂ := fun h ↦ by
      have heq := isArc_unique_right h₁ (h ▸ h₂)
      omega
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · exfalso
      have hc_lt : c₁ < c₂ := Fin.lt_def.2 (by omega)
      have hcross : IsRightCrossing 2 (p₁, c₁) (p₂, c₂) :=
        isRightCrossing_iff.2 ⟨hlt, hp₂c₁, hc_lt, by dsimp only; omega⟩
      exact hrc (p₁, c₁) (mem_arcs_iff.2 h₁) (p₂, c₂) (mem_arcs_iff.2 h₂) hcross
    · exact hgt
  · rintro ⟨hconsec, hdist2⟩
    refine ⟨fun a ha b hb hrc ↦ ?_, fun a ha b hb hrn ↦ ?_⟩
    · rw [mem_arcs_iff] at ha hb
      rw [isRightCrossing_iff] at hrc
      rcases hrc with ⟨ha1b1, hb1a2, ha2b2, hle⟩
      have ha2_lt : a.2.val < b.2.val := ha2b2
      have hcases : b.2.val = a.2.val + 1 ∨ b.2.val = a.2.val + 2 := by omega
      rcases hcases with h1 | h2
      · have hca2 : IsCloser π a.2 := hpm.isCloser_iff_hasIncoming.2 ⟨a.1, ha⟩
        have hb' : (⟨a.2.val + 1, h1 ▸ b.2.isLt⟩ : Fin n) = b.2 := Fin.ext h1.symm
        have hcb2 : IsCloser π ⟨a.2.val + 1, h1 ▸ b.2.isLt⟩ :=
          hpm.isCloser_iff_hasIncoming.2 ⟨b.1, by rw [hb']; exact hb⟩
        exact hconsec a.2 (h1 ▸ b.2.isLt) ⟨hca2, hcb2⟩
      · have hp2_lt : b.1 < a.1 := hdist2 a.1 a.2 b.1 b.2 ha hb h2 hb1a2
        exact absurd ha1b1 (not_lt_of_gt hp2_lt)
    · rw [mem_arcs_iff] at ha hb
      rw [isRightNesting_one_iff, isNesting_iff] at hrn
      rcases hrn with ⟨⟨ha1b1, hb1b2, hb2a2⟩, h1⟩
      have hcb2 : IsCloser π b.2 := hpm.isCloser_iff_hasIncoming.2 ⟨b.1, hb⟩
      have ha' : (⟨b.2.val + 1, h1 ▸ a.2.isLt⟩ : Fin n) = a.2 := Fin.ext h1.symm
      have hca2 : IsCloser π ⟨b.2.val + 1, h1 ▸ a.2.isLt⟩ :=
        hpm.isCloser_iff_hasIncoming.2 ⟨a.1, by rw [ha']; exact ha⟩
      exact hconsec b.2 (h1 ▸ a.2.isLt) ⟨hcb2, hca2⟩

/-- In an element of `PSet n k`, two arcs whose right endpoints differ by 2 satisfy `p < q`
whenever the later arc starts before the earlier arc's closer. -/
theorem PSet.lt_of_isArc_dist_two {n k : ℕ} (M : PSet n k) {q j₁ p j₂ : Fin n}
    (hq : IsArc M.1 q j₁) (hp : IsArc M.1 p j₂) (hdist : j₂.val = j₁.val + 2) (hpj : p < j₁) :
    p < q :=
  ((isPartialMatching_avoiding_two_right_crossing_and_right_nesting_iff M.2.1).1
    ⟨M.2.2.2.1, M.2.2.2.2⟩).2 q j₁ p j₂ hq hp hdist hpj

end PartialMatchingsAndClasses

section BoundaryAndWitnesses

/-- A partition with zero arcs is the discrete partition `⊥`. -/
theorem eq_bot_of_card_arcs_eq_zero {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (h : (arcs π).card = 0) : π = ⊥ := by
  have hsum := card_arcs_eq π
  have hparts : π.parts.card = n := by omega
  refine (Finpartition.eq_of_le_of_card_parts_le bot_le ?_).symm
  rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  exact hparts.ge

/-- When `n < 2 * k`, no partial matching of `Fin n` has `k` arcs, so `PCount n k = 0`. -/
theorem pCount_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) : PCount n k = 0 := by
  rw [pCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun M ↦ ?_⟩
  have hle := M.2.1.two_mul_card_arcs_le
  rw [M.2.2.1] at hle
  omega

/-- `PCount 1 1 = 0`. -/
theorem pCount_one_one : PCount 1 1 = 0 := pCount_eq_zero_of_lt (by decide)

/-- For every `n`, `PCount n 0 = 1`. -/
theorem pCount_zero_arcs (n : ℕ) : PCount n 0 = 1 := by
  rw [pCount_def, Fintype.card_eq_one_iff]
  have hbot : IsPartialMatching (⊥ : Finpartition (Finset.univ : Finset (Fin n))) := by
    intro B hB; obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB; simp
  refine ⟨⟨⊥, hbot, by simp, fun a ha ↦ by simp at ha, fun a ha ↦ by simp at ha⟩, fun M ↦ ?_⟩
  ext1; exact eq_bot_of_card_arcs_eq_zero M.2.2.1

/-- `PCount 0 0 = 1`. -/
theorem pCount_zero_zero : PCount 0 0 = 1 := pCount_zero_arcs 0

/-- For every `n`, `CTCount n 0 = 1`. -/
theorem ctCount_zero_arcs (n : ℕ) : CTCount n 0 = 1 := by
  rw [ctCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨⊥, by simp, fun a ha ↦ by simp at ha⟩, fun T ↦ ?_⟩
  ext1; exact eq_bot_of_card_arcs_eq_zero T.2.1

/-- `CTCount 1 0 = 1`. -/
theorem ctCount_one_zero : CTCount 1 0 = 1 := ctCount_zero_arcs 1

/-- When `0 < n` and `n ≤ k`, no partition of `Fin n` has `k` arcs, so `CTCount n k = 0`. -/
theorem ctCount_eq_zero_of_le {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) : CTCount n k = 0 := by
  rw [ctCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun T ↦ ?_⟩
  have hlt := card_arcs_lt T.1 hn; rw [T.2.1] at hlt; omega

/-- Construct the partition of `Fin n` into the fibers of a block-identifier function `f`. -/
def ofBlockId {n : ℕ} (f : Fin n → ℕ) : Finpartition (Finset.univ : Finset (Fin n)) :=
  let _ : DecidableRel (Setoid.ker f).r := fun a b ↦ inferInstanceAs (Decidable (f a = f b))
  Finpartition.ofSetoid (Setoid.ker f)

/-- An arc in `ofBlockId f` is a pair `i < j` with `f i = f j` and no `i < x < j` with
`f i = f x`. -/
theorem isArc_ofBlockId_iff {n : ℕ} {f : Fin n → ℕ} {i j : Fin n} :
    IsArc (ofBlockId f) i j ↔
      i < j ∧ f i = f j ∧ ∀ x : Fin n, f i = f x → i < x → j ≤ x := by
  rw [isArc_iff_part]
  simp [ofBlockId, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]

/-- `ofBlockId f` is a partial matching iff every fiber of `f` has size at most 2. -/
theorem isPartialMatching_ofBlockId_iff {n : ℕ} {f : Fin n → ℕ} :
    IsPartialMatching (ofBlockId f) ↔
      ∀ i : Fin n, ((Finset.univ : Finset (Fin n)).filter fun j ↦ f i = f j).card ≤ 2 := by
  simp only [isPartialMatching_iff, ofBlockId, Finpartition.ofSetoid, Finpartition.ofSetSetoid,
    mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  rfl

/-- Characterization of `IsOpener` via membership in `arcs π`. -/
theorem isOpener_iff_mem_arcs {n : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))}
    {v : Fin n} :
    IsOpener π v ↔ (∃ j : Fin n, (v, j) ∈ arcs π) ∧ ¬ ∃ i : Fin n, (i, v) ∈ arcs π := by
  simp [isOpener_iff]

/-- Characterization of `IsCloser` via membership in `arcs π`. -/
theorem isCloser_iff_mem_arcs {n : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))}
    {v : Fin n} :
    IsCloser π v ↔ (∃ i : Fin n, (i, v) ∈ arcs π) ∧ ¬ ∃ k : Fin n, (v, k) ∈ arcs π := by
  simp [isCloser_iff]

/-- Characterization of `IsSingleton` via membership in `arcs π`. -/
theorem isSingleton_iff_mem_arcs {n : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))}
    {v : Fin n} :
    IsSingleton π v ↔ ¬ (∃ i : Fin n, (i, v) ∈ arcs π) ∧ ¬ ∃ j : Fin n, (v, j) ∈ arcs π := by
  simp [isSingleton_iff_not_incoming_not_outgoing, hasIncoming_iff, hasOutgoing_iff]

/-- Witness in `CTSet 4 2`: blocks `{0, 1, 2}` and `{3}`, showing `CTSet 4 2` is nonempty
and admits transient vertices. -/
def witnessCT42 : CTSet 4 2 :=
  ⟨ofBlockId (fun i ↦ [0, 0, 0, 1].getD i.val 0), by decide, by decide⟩

/-- `0 < CTCount 4 2` witnessed by `witnessCT42`. -/
theorem ctCount_four_two_pos : 0 < CTCount 4 2 := by
  rw [ctCount_def, Fintype.card_pos_iff]; exact ⟨witnessCT42⟩

/-- A partial matching of `Fin 4` with 2 crossing arcs `{0, 2}, {1, 3}` that belongs to `TSet 4 2`
but fails `AvoidingRightCrossings 1`. -/
def witnessCrossing42 : TSet 4 2 :=
  ⟨ofBlockId (fun i ↦ [0, 1, 0, 1].getD i.val 0), by decide⟩

/-- `witnessCrossing42` is a partial matching that does not avoid 1-right crossings. -/
theorem witnessCrossing42_not_avoiding :
    IsPartialMatching witnessCrossing42.1 ∧
      ¬ AvoidingRightCrossings 1 witnessCrossing42.1 := by decide

/-- Block identifiers for the worked example partial matching on `Fin 12`. -/
def exampleMBlock (i : Fin 12) : ℕ :=
  [0, 1, 1, 2, 3, 0, 4, 4, 5, 3, 6, 2].getD i.val 0

/-- Exact arcs of `ofBlockId exampleMBlock`. -/
theorem exampleMBlock_arcs :
    arcs (ofBlockId exampleMBlock) = {(0, 5), (1, 2), (3, 11), (4, 9), (6, 7)} := by
  ext ⟨i, j⟩; rw [mem_arcs_iff, isArc_ofBlockId_iff]; revert i j; decide

/-- The paper's worked example partial matching `M ∈ PSet 12 5`:
blocks `{{0, 5}, {1, 2}, {3, 11}, {4, 9}, {6, 7}, {8}, {10}}` (0-indexed). -/
def exampleM : PSet 12 5 :=
  ⟨ofBlockId exampleMBlock,
    by rw [isPartialMatching_ofBlockId_iff]; decide,
    by rw [exampleMBlock_arcs]; decide,
    by
      rw [avoidingRightCrossings_iff, exampleMBlock_arcs]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; decide,
    by
      rw [avoidingRightNestings_iff, exampleMBlock_arcs]
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; decide⟩

/-- The exact set of arcs of `exampleM`. -/
theorem exampleM_arcs :
    arcs exampleM.1 = {(0, 5), (1, 2), (3, 11), (4, 9), (6, 7)} := exampleMBlock_arcs

/-- The exact set of openers of `exampleM`. -/
theorem exampleM_openers : openers exampleM.1 = {0, 1, 3, 4, 6} := by
  ext v; simp only [mem_openers_iff, isOpener_iff_mem_arcs, exampleM_arcs]; revert v; decide

/-- The exact set of closers of `exampleM`. -/
theorem exampleM_closers : closers exampleM.1 = {2, 5, 7, 9, 11} := by
  ext v; simp only [mem_closers_iff, isCloser_iff_mem_arcs, exampleM_arcs]; revert v; decide

/-- The exact set of singletons of `exampleM`. -/
theorem exampleM_singletons : singletons exampleM.1 = {8, 10} := by
  ext v; simp only [mem_singletons_iff, isSingleton_iff_mem_arcs, exampleM_arcs]; revert v; decide

/-- `exampleM` has 2 neighbor alignments, namely `((1, 2), (3, 11))` and `((0, 5), (6, 7))`. -/
theorem exampleM_card_neighborAlignments : (neighborAlignments exampleM.1).card = 2 := by
  rw [neighborAlignments, exampleM_arcs]; decide

/-- The paper's corresponding worked example partition `P ∈ CTSet 8 5`:
blocks `{{0, 4, 5}, {1, 2, 7}, {3, 6}}` (0-indexed). -/
def exampleP : CTSet 8 5 :=
  ⟨ofBlockId (fun i ↦ [0, 1, 1, 2, 0, 0, 2, 1].getD i.val 0), by decide, by decide⟩

/-- The exact set of arcs of `exampleP`. -/
theorem exampleP_arcs :
    arcs exampleP.1 = {(0, 4), (4, 5), (1, 2), (2, 7), (3, 6)} := by decide

/-- The exact set of transients of `exampleP`, matching the 2 neighbor alignments of `exampleM`. -/
theorem exampleP_transients : transients exampleP.1 = {2, 4} := by decide

/-- `exampleP` has 2 transients (and 2 two-paths). -/
theorem exampleP_card_transients : (transients exampleP.1).card = 2 := by decide

end BoundaryAndWitnesses

end Papers.arxiv_1110_0904
