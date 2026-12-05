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

public import Papers.arxiv_1110_0904.Definitions
public import Papers.arxiv_1110_0904.Sequences

/-!
# Bijection Between Restricted Partial Matchings and Valid Sequences

This module constructs the explicit bijection between the class $\mathcal{P}(n + k - 1, k)$ of
partial matchings avoiding 2-right crossings and 1-right nestings and the class
$\mathcal{S}(n, k)$ of valid integer sequences, and deduces the bivariate generating function
identity for $P(n + k - 1, k)$ in `MvPowerSeries (Fin 2) ℤ` proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1110_0904.equivPSeq`: explicit equivalence `PSet (n + k - 1) k ≃ SeqSet n k`
  for `1 ≤ n`.
- `Papers.arxiv_1110_0904.pCount_add_sub_one_eq_sCount`: cardinality identity
  `PCount (n + k - 1) k = SCount n k` for `1 ≤ n`.
- `Papers.arxiv_1110_0904.pCount_add_eq_sCount`: cardinality identity
  `PCount (n + k) k = SCount (n + 1) k`.
- `Papers.arxiv_1110_0904.equivPSeq_exampleM`: verification on the worked example `exampleM`.
- `Papers.arxiv_1110_0904.thm_P_gf`: bivariate generating function for $P(n + k - 1, k)$.

## Source correspondence

- `main.tex` (`arXiv:1110.0904`):
  - Section 1: bivariate generating function for $P(n + k - 1, k)$.
  - Section 2: explicit bijection between $\mathcal{P}(n + k - 1, k)$ and $\mathcal{S}(n, k)$,
    together with the worked example in Figure 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1110_0904

open Finset

section OrderEmbHelpers

private theorem card_filter_lt_fin {m : ℕ} (idx : Fin m) :
    (Finset.univ.filter fun j : Fin m ↦ j < idx).card = idx.1 := by
  rw [← Finset.card_range idx.1]
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ mem_range.2 (mem_filter.1 hj).2)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun a ha ↦ ⟨⟨a, (mem_range.1 ha).trans idx.2⟩,
      mem_filter.2 ⟨mem_univ _, mem_range.1 ha⟩, rfl⟩)

private theorem card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α]
    (s : Finset α) {m : ℕ} (hcard : s.card = m) (idx : Fin m) :
    (s.filter (· < s.orderEmbOfFin hcard idx)).card = idx.1 := by
  let e := s.orderEmbOfFin hcard
  have hfilt : s.filter (· < e idx) = (Finset.univ.filter fun j : Fin m ↦ j < idx).image e := by
    ext y; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hy, hlt⟩
      let j : Fin m := (s.orderIsoOfFin hcard).symm ⟨y, hy⟩
      have hej : e j = y := by change ((s.orderIsoOfFin hcard) j : α) = y; simp [j]
      refine ⟨j, ?_, hej⟩; rw [← e.lt_iff_lt, hej]; exact hlt
    · rintro ⟨j, hj, rfl⟩; exact ⟨s.orderEmbOfFin_mem hcard j, e.strictMono hj⟩
  change (s.filter (· < e idx)).card = idx.1
  rw [hfilt, card_image_of_injective _ e.injective, card_filter_lt_fin]

private theorem orderEmbOfFin_card_filter_lt {α : Type*} [LinearOrder α]
    (s : Finset α) {m : ℕ} (hcard : s.card = m) {x : α} (hx : x ∈ s) :
    ∃ hlt : (s.filter (· < x)).card < m,
      s.orderEmbOfFin hcard ⟨(s.filter (· < x)).card, hlt⟩ = x := by
  let idx : Fin m := (s.orderIsoOfFin hcard).symm ⟨x, hx⟩
  have hidx : s.orderEmbOfFin hcard idx = x := by
    change ((s.orderIsoOfFin hcard) idx : α) = x; simp [idx]
  have hcf : (s.filter (· < x)).card = idx.1 := by
    rw [← hidx]; exact card_filter_lt_orderEmbOfFin s hcard idx
  refine ⟨hcf ▸ idx.2, ?_⟩
  rw [show (⟨(s.filter (· < x)).card, hcf ▸ idx.2⟩ : Fin m) = idx from Fin.ext hcf, hidx]

private theorem orderEmbOfFin_eq_of_strictMono {α : Type*} [LinearOrder α]
    (s : Finset α) {m : ℕ} (hcard : s.card = m) {f : Fin m → α}
    (hf : StrictMono f) (him : Finset.univ.image f = s) (i : Fin m) :
    s.orderEmbOfFin hcard i = f i := by
  have hmem : f i ∈ s := him ▸ mem_image_of_mem f (mem_univ i)
  have hfilt : s.filter (· < f i) = (Finset.univ.filter fun j : Fin m ↦ j < i).image f := by
    ext y; rw [← him]; simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, hf.lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hf hj⟩
  have hcf : (s.filter (· < f i)).card = i.1 := by
    rw [hfilt, card_image_of_injective _ hf.injective, card_filter_lt_fin]
  obtain ⟨_, heq⟩ := orderEmbOfFin_card_filter_lt s hcard hmem
  convert heq using 2; exact Fin.ext hcf.symm

end OrderEmbHelpers

section PartialMatchingStructure

private theorem eq_of_arcs_eq_of_isPartialMatching {N : ℕ}
    {π₁ π₂ : Finpartition (Finset.univ : Finset (Fin N))}
    (h₁ : IsPartialMatching π₁) (h₂ : IsPartialMatching π₂)
    (harcs : arcs π₁ = arcs π₂) : π₁ = π₂ := by
  have hpart : ∀ x : Fin N, π₁.part x = π₂.part x := by
    intro x
    by_cases ho : ∃ j : Fin N, IsArc π₁ x j
    · obtain ⟨j, hj⟩ := ho
      have hj₂ : IsArc π₂ x j :=
        mem_arcs_iff.1 (harcs ▸ (mem_arcs_iff (a := (x, j))).2 hj)
      exact (h₁.part_eq_pair_of_isArc hj).trans (h₂.part_eq_pair_of_isArc hj₂).symm
    · by_cases hi : ∃ i : Fin N, IsArc π₁ i x
      · obtain ⟨i, hi⟩ := hi
        have hi₂ : IsArc π₂ i x :=
          mem_arcs_iff.1 (harcs ▸ (mem_arcs_iff (a := (i, x))).2 hi)
        exact hi.part_eq.symm.trans ((h₁.part_eq_pair_of_isArc hi).trans
          ((h₂.part_eq_pair_of_isArc hi₂).symm.trans hi₂.part_eq))
      · have hs₁ : IsSingleton π₁ x := isSingleton_iff_mem_arcs.2
          ⟨fun ⟨a, ha⟩ ↦ hi ⟨a, mem_arcs_iff.1 ha⟩, fun ⟨b, hb⟩ ↦ ho ⟨b, mem_arcs_iff.1 hb⟩⟩
        have hs₂ : IsSingleton π₂ x := isSingleton_iff_mem_arcs.2
          ⟨fun ⟨a, ha⟩ ↦ hi ⟨a, mem_arcs_iff.1 (harcs ▸ ha)⟩,
            fun ⟨b, hb⟩ ↦ ho ⟨b, mem_arcs_iff.1 (harcs ▸ hb)⟩⟩
        exact (isSingleton_iff_part_eq.1 hs₁).trans (isSingleton_iff_part_eq.1 hs₂).symm
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := π₁.nonempty_of_mem_parts hB
    rw [← π₁.part_eq_of_mem hB hx, hpart x]; exact π₂.part_mem.2 (mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := π₂.nonempty_of_mem_parts hB
    rw [← π₂.part_eq_of_mem hB hx, ← hpart x]; exact π₁.part_mem.2 (mem_univ x)

private theorem pSet_not_isCloser_zero {N k : ℕ} (M : PSet N k) (hN : 0 < N) :
    ¬ IsCloser M.1 ⟨0, hN⟩ := by
  rintro ⟨⟨a, ha⟩, _⟩; exact Nat.not_lt_zero a.1 ha.lt

/-- The finset of non-closer vertices of a partial matching `M : PSet (m + k) k`. -/
def pSetNonClosers {m k : ℕ} (M : PSet (m + k) k) : Finset (Fin (m + k)) :=
  (Finset.univ : Finset (Fin (m + k))).filter fun v ↦ ¬ IsCloser M.1 v

private theorem mem_pSetNonClosers_iff {m k : ℕ} {M : PSet (m + k) k} {v : Fin (m + k)} :
    v ∈ pSetNonClosers M ↔ ¬ IsCloser M.1 v := by
  simp [pSetNonClosers]

private theorem pSet_card_nonClosers {m k : ℕ} (M : PSet (m + k) k) :
    (pSetNonClosers M).card = m := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + k)))) (p := fun v ↦ IsCloser M.1 v)
  have hclos : ((Finset.univ : Finset (Fin (m + k))).filter fun v ↦ IsCloser M.1 v).card = k := by
    change (closers M.1).card = k
    rw [M.2.1.card_closers_eq_card_arcs, M.2.2.1]
  change ((Finset.univ : Finset (Fin (m + k))).filter fun v ↦ IsCloser M.1 v).card +
      (pSetNonClosers M).card = (Finset.univ : Finset (Fin (m + k))).card at hsum
  rw [hclos, card_univ, Fintype.card_fin] at hsum; omega

/-- The `r`-th non-closer vertex of `M : PSet (m + k) k` in increasing order. -/
def nonCloserPos {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) : Fin (m + k) :=
  (pSetNonClosers M).orderEmbOfFin (by exact pSet_card_nonClosers M) r

private theorem nonCloserPos_strictMono {m k : ℕ} (M : PSet (m + k) k) :
    StrictMono (nonCloserPos M) :=
  ((pSetNonClosers M).orderEmbOfFin (pSet_card_nonClosers M)).strictMono

private theorem nonCloserPos_not_isCloser {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    ¬ IsCloser M.1 (nonCloserPos M r) :=
  mem_pSetNonClosers_iff.1 ((pSetNonClosers M).orderEmbOfFin_mem (pSet_card_nonClosers M) r)

private theorem mem_pSetNonClosers_iff_exists {m k : ℕ} (M : PSet (m + k) k) {v : Fin (m + k)} :
    v ∈ pSetNonClosers M ↔ ∃ r : Fin m, nonCloserPos M r = v := by
  constructor
  · intro hv
    let idx : Fin m := ((pSetNonClosers M).orderIsoOfFin (pSet_card_nonClosers M)).symm ⟨v, hv⟩
    refine ⟨idx, ?_⟩
    change (((pSetNonClosers M).orderIsoOfFin (pSet_card_nonClosers M)) idx : Fin (m + k)) = v
    simp [idx]
  · rintro ⟨r, rfl⟩; exact mem_pSetNonClosers_iff.2 (nonCloserPos_not_isCloser M r)

private theorem pSet_isCloser_pred {N k : ℕ} (M : PSet N k) {c : Fin N} (hc : IsCloser M.1 c) :
    0 < c.1 ∧ ¬ IsCloser M.1 ⟨c.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2⟩ := by
  have hpos : 0 < c.1 := by
    by_contra h0
    have hz : c.1 = 0 := Nat.eq_zero_of_not_pos h0
    exact pSet_not_isCloser_zero M (hz ▸ c.2) ((Fin.ext hz : c = ⟨0, hz ▸ c.2⟩) ▸ hc)
  refine ⟨hpos, fun hpred ↦ ?_⟩
  have hlt : c.1 - 1 + 1 < N := by omega
  have heq : (⟨c.1 - 1 + 1, hlt⟩ : Fin N) = c := Fin.ext (Nat.sub_add_cancel hpos)
  have hc' : IsCloser M.1 ⟨c.1 - 1 + 1, hlt⟩ := by rwa [heq]
  exact M.not_isCloser_succ_of_isCloser hlt hpred hc'

/-- Predicate stating that a closer vertex immediately follows the `r`-th non-closer of `M`. -/
def pHasCloserAfter {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) : Prop :=
  if h : (nonCloserPos M r).1 + 1 < m + k then
    IsCloser M.1 ⟨(nonCloserPos M r).1 + 1, h⟩
  else False

/-- Decidability of `pHasCloserAfter`. -/
instance instDecidablePHasCloserAfter {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    Decidable (pHasCloserAfter M r) :=
  inferInstanceAs <| Decidable <|
    if h : (nonCloserPos M r).1 + 1 < m + k then
      IsCloser M.1 ⟨(nonCloserPos M r).1 + 1, h⟩
    else False

private theorem pHasCloserAfter_iff {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    pHasCloserAfter M r ↔
      ∃ h : (nonCloserPos M r).1 + 1 < m + k, IsCloser M.1 ⟨(nonCloserPos M r).1 + 1, h⟩ := by
  dsimp [pHasCloserAfter]; split_ifs with h
  · exact ⟨fun hc ↦ ⟨h, hc⟩, fun ⟨_, hc⟩ ↦ hc⟩
  · simp [h]

private theorem nonCloserPos_zero {m k : ℕ} (M : PSet (m + k) k) (hm : 0 < m) :
    (nonCloserPos M ⟨0, hm⟩).1 = 0 := by
  have hpos : 0 < m + k := Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _)
  obtain ⟨s, hs⟩ := (mem_pSetNonClosers_iff_exists M).1
    (mem_pSetNonClosers_iff.2 (pSet_not_isCloser_zero M hpos))
  have hle : nonCloserPos M ⟨0, hm⟩ ≤ nonCloserPos M s :=
    (nonCloserPos_strictMono M).monotone (Fin.mk_le_mk.2 (Nat.zero_le s.1))
  rw [hs] at hle; exact Nat.eq_zero_of_le_zero hle

private theorem nonCloserPos_succ_of_not_closer {m k : ℕ} (M : PSet (m + k) k)
    {r : Fin m} (hr1 : r.1 + 1 < m) (hno : ¬ pHasCloserAfter M r) :
    (nonCloserPos M ⟨r.1 + 1, hr1⟩).1 = (nonCloserPos M r).1 + 1 := by
  have hlt : nonCloserPos M r < nonCloserPos M ⟨r.1 + 1, hr1⟩ :=
    (nonCloserPos_strictMono M) (Fin.mk_lt_mk.2 (Nat.lt_succ_self r.1))
  have h1lt : (nonCloserPos M r).1 + 1 < m + k :=
    lt_of_le_of_lt hlt (nonCloserPos M ⟨r.1 + 1, hr1⟩).2
  have hnc : ¬ IsCloser M.1 ⟨(nonCloserPos M r).1 + 1, h1lt⟩ := fun hc ↦
    hno ((pHasCloserAfter_iff M r).2 ⟨h1lt, hc⟩)
  obtain ⟨s, hs⟩ := (mem_pSetNonClosers_iff_exists M).1 (mem_pSetNonClosers_iff.2 hnc)
  have hrs : r < s := by
    rw [← (nonCloserPos_strictMono M).lt_iff_lt, hs]; exact Fin.mk_lt_mk.2 (Nat.lt_succ_self _)
  have hsr1 : s ≤ ⟨r.1 + 1, hr1⟩ := by
    rw [← (nonCloserPos_strictMono M).le_iff_le, hs]; exact Fin.mk_le_mk.2 hlt
  rw [← le_antisymm hsr1 hrs, hs]

private theorem nonCloserPos_succ_of_closer {m k : ℕ} (M : PSet (m + k) k)
    {r : Fin m} (hr1 : r.1 + 1 < m) (hcl : pHasCloserAfter M r) :
    (nonCloserPos M ⟨r.1 + 1, hr1⟩).1 = (nonCloserPos M r).1 + 2 := by
  obtain ⟨h1lt, hc1⟩ := (pHasCloserAfter_iff M r).1 hcl
  have hlt : nonCloserPos M r < nonCloserPos M ⟨r.1 + 1, hr1⟩ :=
    (nonCloserPos_strictMono M) (Fin.mk_lt_mk.2 (Nat.lt_succ_self r.1))
  have hne : (nonCloserPos M ⟨r.1 + 1, hr1⟩).1 ≠ (nonCloserPos M r).1 + 1 := fun heq ↦
    nonCloserPos_not_isCloser M ⟨r.1 + 1, hr1⟩
      ((Fin.ext heq.symm : (⟨(nonCloserPos M r).1 + 1, h1lt⟩ : Fin (m + k)) = _) ▸ hc1)
  have hlt_val : (nonCloserPos M r).1 < (nonCloserPos M ⟨r.1 + 1, hr1⟩).1 := hlt
  have h2lt : (nonCloserPos M r).1 + 2 < m + k :=
    lt_of_le_of_lt (by omega) (nonCloserPos M ⟨r.1 + 1, hr1⟩).2
  obtain ⟨s, hs⟩ := (mem_pSetNonClosers_iff_exists M).1
    (mem_pSetNonClosers_iff.2 (M.not_isCloser_succ_of_isCloser h2lt hc1))
  have hs_val : (nonCloserPos M s).1 = (nonCloserPos M r).1 + 2 := congrArg Fin.val hs
  have hrs : r < s := by
    rw [← (nonCloserPos_strictMono M).lt_iff_lt]; exact Fin.lt_def.2 (by omega)
  have hsr1 : s ≤ ⟨r.1 + 1, hr1⟩ := by
    rw [← (nonCloserPos_strictMono M).le_iff_le]; exact Fin.le_def.2 (by omega)
  rw [← le_antisymm hsr1 hrs, hs]

private theorem nonCloserPos_last_of_not_closer {m k : ℕ} (M : PSet (m + k) k)
    {r : Fin m} (hr1 : r.1 + 1 = m) (hno : ¬ pHasCloserAfter M r) :
    (nonCloserPos M r).1 + 1 = m + k := by
  by_contra hne
  have h1lt : (nonCloserPos M r).1 + 1 < m + k := by
    have : (nonCloserPos M r).1 < m + k := (nonCloserPos M r).2; omega
  have hnc : ¬ IsCloser M.1 ⟨(nonCloserPos M r).1 + 1, h1lt⟩ := fun hc ↦
    hno ((pHasCloserAfter_iff M r).2 ⟨h1lt, hc⟩)
  obtain ⟨s, hs⟩ := (mem_pSetNonClosers_iff_exists M).1 (mem_pSetNonClosers_iff.2 hnc)
  have hrs : r < s := by
    rw [← (nonCloserPos_strictMono M).lt_iff_lt, hs]; exact Fin.mk_lt_mk.2 (Nat.lt_succ_self _)
  have : s.1 < m := s.2; omega

private theorem nonCloserPos_last_of_closer {m k : ℕ} (M : PSet (m + k) k)
    {r : Fin m} (hr1 : r.1 + 1 = m) (hcl : pHasCloserAfter M r) :
    (nonCloserPos M r).1 + 2 = m + k := by
  obtain ⟨h1lt, hc1⟩ := (pHasCloserAfter_iff M r).1 hcl
  by_contra hne
  have h2lt : (nonCloserPos M r).1 + 2 < m + k := by omega
  obtain ⟨s, hs⟩ := (mem_pSetNonClosers_iff_exists M).1
    (mem_pSetNonClosers_iff.2 (M.not_isCloser_succ_of_isCloser h2lt hc1))
  have hs_val : (nonCloserPos M s).1 = (nonCloserPos M r).1 + 2 := congrArg Fin.val hs
  have hrs : r < s := by
    rw [← (nonCloserPos_strictMono M).lt_iff_lt]; exact Fin.lt_def.2 (by omega)
  have : s.1 < m := s.2; omega

private theorem exists_pHasCloserAfter_of_isCloser {m k : ℕ} (M : PSet (m + k) k)
    {c : Fin (m + k)} (hc : IsCloser M.1 c) :
    ∃ r : Fin m, pHasCloserAfter M r ∧ c.1 = (nonCloserPos M r).1 + 1 := by
  obtain ⟨hpos, hnc⟩ := pSet_isCloser_pred M hc
  obtain ⟨r, hr⟩ := (mem_pSetNonClosers_iff_exists M).1 (mem_pSetNonClosers_iff.2 hnc)
  have hr_val : (nonCloserPos M r).1 = c.1 - 1 := congrArg Fin.val hr
  have h1lt : (nonCloserPos M r).1 + 1 < m + k := by omega
  have heq : (⟨(nonCloserPos M r).1 + 1, h1lt⟩ : Fin (m + k)) = c :=
    Fin.ext (by dsimp only; omega)
  exact ⟨r, (pHasCloserAfter_iff M r).2 ⟨h1lt, heq ▸ hc⟩, by omega⟩

private theorem card_pHasCloserAfter {m k : ℕ} (M : PSet (m + k) k) :
    (Finset.univ.filter fun r : Fin m ↦ pHasCloserAfter M r).card = k := by
  trans (closers M.1).card
  · refine Finset.card_bij
      (fun r hr ↦ ⟨(nonCloserPos M r).1 + 1, ((pHasCloserAfter_iff M r).1 (mem_filter.1 hr).2).1⟩)
      (fun r hr ↦ mem_closers_iff.2 ((pHasCloserAfter_iff M r).1 (mem_filter.1 hr).2).2)
      (fun r₁ _ r₂ _ heq ↦ by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact (nonCloserPos_strictMono M).injective (Fin.ext (by omega)))
      (fun c hc ↦ by
        obtain ⟨r, hcl, hceq⟩ := exists_pHasCloserAfter_of_isCloser M (mem_closers_iff.1 hc)
        exact ⟨r, mem_filter.2 ⟨mem_univ r, hcl⟩, Fin.ext hceq.symm⟩)
  · rw [M.2.1.card_closers_eq_card_arcs, M.2.2.1]

private theorem nonCloserPos_eq_add_card {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    (nonCloserPos M r).1 =
      r.1 + (Finset.univ.filter fun s : Fin m ↦ s < r ∧ pHasCloserAfter M s).card := by
  rcases r with ⟨t, ht⟩; induction t with
  | zero =>
    have hfilt : (Finset.univ.filter fun s : Fin m ↦ s < ⟨0, ht⟩ ∧ pHasCloserAfter M s) = ∅ := by
      ext s; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and,
        Fin.lt_def]
      intro h; exact absurd h (Nat.not_lt_zero _)
    rw [hfilt, card_empty, add_zero, nonCloserPos_zero M ht]
  | succ t ih =>
    have ih' := ih (Nat.lt_of_succ_lt ht)
    have hfilt :
        (Finset.univ.filter fun s : Fin m ↦ s < ⟨t + 1, ht⟩ ∧ pHasCloserAfter M s) =
          if pHasCloserAfter M ⟨t, Nat.lt_of_succ_lt ht⟩ then
            insert ⟨t, Nat.lt_of_succ_lt ht⟩
              (Finset.univ.filter fun s : Fin m ↦
                s < ⟨t, Nat.lt_of_succ_lt ht⟩ ∧ pHasCloserAfter M s)
          else Finset.univ.filter fun s : Fin m ↦
            s < ⟨t, Nat.lt_of_succ_lt ht⟩ ∧ pHasCloserAfter M s := by
      split_ifs with h
      · ext s; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def]
        constructor
        · rintro ⟨hs_lt, hs_cl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs_lt with hlt | heq
          · exact Or.inr ⟨hlt, hs_cl⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hs_cl⟩)
          · exact ⟨Nat.lt_succ_self t, h⟩
          · exact ⟨hlt.trans (Nat.lt_succ_self t), hs_cl⟩
      · ext s; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
        refine ⟨fun ⟨hs_lt, hs_cl⟩ ↦ ⟨?_, hs_cl⟩, fun ⟨hlt, hs_cl⟩ ↦
          ⟨hlt.trans (Nat.lt_succ_self t), hs_cl⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs_lt with hlt | heq
        · exact hlt
        · exact absurd ((Fin.ext heq : s = ⟨t, Nat.lt_of_succ_lt ht⟩) ▸ hs_cl) h
    rw [hfilt]; split_ifs with h
    · have hnot : (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin m) ∉
          Finset.univ.filter fun s : Fin m ↦
            s < ⟨t, Nat.lt_of_succ_lt ht⟩ ∧ pHasCloserAfter M s := by
        simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; exact fun h ↦ lt_irrefl t h.1
      have hpos := nonCloserPos_succ_of_closer M ht h
      change (nonCloserPos M ⟨t + 1, ht⟩).1 =
        (nonCloserPos M ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 2 at hpos
      rw [card_insert_of_notMem hnot, hpos]; dsimp only at ih' ⊢; omega
    · have hpos := nonCloserPos_succ_of_not_closer M ht h
      change (nonCloserPos M ⟨t + 1, ht⟩).1 =
        (nonCloserPos M ⟨t, Nat.lt_of_succ_lt ht⟩).1 + 1 at hpos
      rw [hpos]; dsimp only at ih' ⊢; omega

/-- The unique opener vertex of the arc ending at a closer `c` of `M`. -/
def closerOpener {N k : ℕ} (M : PSet N k) {c : Fin N} (hc : IsCloser M.1 c) : Fin N :=
  (partnerLeft M.1 c).get (by
    rw [Option.isSome_iff_ne_none, ne_eq, partnerLeft_eq_none_iff]; push Not; exact hc.1)

private theorem isArc_closerOpener {N k : ℕ} (M : PSet N k) {c : Fin N} (hc : IsCloser M.1 c) :
    IsArc M.1 (closerOpener M hc) c :=
  partnerLeft_eq_some_iff.1 (Option.some_get _).symm

private theorem closerOpener_eq_nonCloserPos {m k : ℕ} (M : PSet (m + k) k)
    {r : Fin m} (h : pHasCloserAfter M r) :
    ∃ r₀ : Fin m, r₀ ≤ r ∧
      nonCloserPos M r₀ = closerOpener M ((pHasCloserAfter_iff M r).1 h).2 := by
  obtain ⟨h1lt, hc1⟩ := (pHasCloserAfter_iff M r).1 h
  have harc : IsArc M.1 (closerOpener M hc1) ⟨(nonCloserPos M r).1 + 1, h1lt⟩ :=
    isArc_closerOpener M hc1
  obtain ⟨r₀, hr₀⟩ := (mem_pSetNonClosers_iff_exists M).1
    (mem_pSetNonClosers_iff.2 fun hco ↦ hco.2 ⟨_, harc⟩)
  have hlt_c : (nonCloserPos M r₀).1 < (nonCloserPos M r).1 + 1 := hr₀ ▸ harc.lt
  have hle : r₀ ≤ r := (nonCloserPos_strictMono M).le_iff_le.1
    (Fin.mk_le_mk.2 (Nat.le_of_lt_succ hlt_c))
  exact ⟨r₀, hle, hr₀⟩

end PartialMatchingStructure

section ForwardMap

private def mVacantSet {m k : ℕ} (M : PSet (m + k) k) (i : ℕ) : Finset (Fin m) :=
  if hi : i < m then
    Finset.univ.filter fun s : Fin m ↦
      s.1 < i ∧ ¬ ∃ c : Fin (m + k), c < nonCloserPos M ⟨i, hi⟩ ∧ IsArc M.1 (nonCloserPos M s) c
  else
    Finset.univ.filter fun s : Fin m ↦
      ¬ ∃ c : Fin (m + k), IsArc M.1 (nonCloserPos M s) c

/-- The finset of vacant non-closer indices available at step `r` for `M : PSet (m + k) k`. -/
def mAvailSet {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦
    s ≤ r ∧ ¬ ∃ c : Fin (m + k), c < nonCloserPos M r ∧ IsArc M.1 (nonCloserPos M s) c

private theorem mVacantSet_zero {m k : ℕ} (M : PSet (m + k) k) : mVacantSet M 0 = ∅ := by
  dsimp [mVacantSet]; split_ifs with hm
  · ext s; simp
  · have : m = 0 := Nat.eq_zero_of_not_pos hm; ext s; exact absurd s.2 (by omega)

private theorem mAvailSet_eq_insert {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    mAvailSet M r = insert r (mVacantSet M r.1) := by
  ext s
  simp only [mAvailSet, mem_filter, mem_univ, true_and, mem_insert, mVacantSet, r.2, ↓reduceDIte]
  constructor
  · rintro ⟨hsr, hno⟩
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, hno⟩
  · rintro (rfl | ⟨hlt, hno⟩)
    · exact ⟨le_rfl, fun ⟨c, hc, harc⟩ ↦ absurd hc (not_lt_of_gt harc.lt)⟩
    · exact ⟨le_of_lt hlt, hno⟩

private theorem not_mem_mVacantSet_self {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    r ∉ mVacantSet M r.1 := by
  simp [mVacantSet, r.2]

private theorem mVacantSet_succ_of_not_closer {m k : ℕ} (M : PSet (m + k) k)
    (r : Fin m) (hno : ¬ pHasCloserAfter M r) :
    mVacantSet M (r.1 + 1) = mAvailSet M r := by
  ext s
  by_cases hr1 : r.1 + 1 < m
  · simp only [mVacantSet, mAvailSet, mem_filter, mem_univ, true_and, hr1, ↓reduceDIte,
      Nat.lt_succ_iff]
    have hpos1 := nonCloserPos_succ_of_not_closer M hr1 hno
    constructor
    · rintro ⟨hsr, hno'⟩
      refine ⟨hsr, fun ⟨c, hc, harc⟩ ↦ hno' ⟨c, lt_trans hc
        ((nonCloserPos_strictMono M) (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))), harc⟩⟩
    · rintro ⟨hsr, hno'⟩
      refine ⟨hsr, fun ⟨c, hc, harc⟩ ↦ ?_⟩
      have hne : c ≠ nonCloserPos M r := fun heq ↦ nonCloserPos_not_isCloser M r
        (heq ▸ M.2.1.isCloser_iff_hasIncoming.2 ⟨_, harc⟩)
      have hc_lt : c.1 < (nonCloserPos M r).1 + 1 := hpos1 ▸ hc
      exact hno' ⟨c, lt_of_le_of_ne (Fin.mk_le_mk.2 (Nat.le_of_lt_succ hc_lt)) hne, harc⟩
  · simp only [mVacantSet, mAvailSet, mem_filter, mem_univ, true_and, hr1, ↓reduceDIte]
    have hsle : s ≤ r := Fin.mk_le_mk.2 (by have := r.2; omega)
    have hlast := nonCloserPos_last_of_not_closer M (by have := r.2; omega) hno
    constructor
    · intro hno'
      refine ⟨hsle, fun ⟨c, _, harc⟩ ↦ hno' ⟨c, harc⟩⟩
    · rintro ⟨_, hno'⟩ ⟨c, harc⟩
      have hne : c ≠ nonCloserPos M r := fun heq ↦ nonCloserPos_not_isCloser M r
        (heq ▸ M.2.1.isCloser_iff_hasIncoming.2 ⟨_, harc⟩)
      have hc_lt : c.1 < (nonCloserPos M r).1 + 1 := by rw [hlast]; exact c.2
      exact hno' ⟨c, lt_of_le_of_ne (Fin.mk_le_mk.2 (Nat.le_of_lt_succ hc_lt)) hne, harc⟩

private theorem mVacantSet_succ_of_closer {m k : ℕ} (M : PSet (m + k) k)
    (r : Fin m) (hcl : pHasCloserAfter M r) :
    ∃ r₀ ∈ mAvailSet M r,
      nonCloserPos M r₀ = closerOpener M ((pHasCloserAfter_iff M r).1 hcl).2 ∧
      mVacantSet M (r.1 + 1) = (mAvailSet M r).erase r₀ := by
  obtain ⟨h1lt, hc1⟩ := (pHasCloserAfter_iff M r).1 hcl
  let c1 : Fin (m + k) := ⟨(nonCloserPos M r).1 + 1, h1lt⟩
  obtain ⟨r₀, hr₀_le, hr₀_eq⟩ := closerOpener_eq_nonCloserPos M hcl
  have harc₀ : IsArc M.1 (nonCloserPos M r₀) c1 := hr₀_eq ▸ isArc_closerOpener M hc1
  have hr₀_mem : r₀ ∈ mAvailSet M r := by
    refine mem_filter.2 ⟨mem_univ r₀, hr₀_le, fun ⟨c', hc', harc'⟩ ↦ ?_⟩
    have hlt : c1 < nonCloserPos M r := isArc_unique_right harc₀ harc' ▸ hc'
    exact absurd hlt (not_lt_of_gt (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)))
  refine ⟨r₀, hr₀_mem, hr₀_eq, ?_⟩
  ext s
  by_cases hr1 : r.1 + 1 < m
  · simp only [mVacantSet, mAvailSet, mem_erase, mem_filter, mem_univ, true_and, hr1,
      ↓reduceDIte, Nat.lt_succ_iff]
    have hpos2 := nonCloserPos_succ_of_closer M hr1 hcl
    constructor
    · rintro ⟨hsr, hno⟩
      refine ⟨fun hsr0 ↦ hno ⟨c1, Fin.lt_def.2 (by dsimp [c1]; rw [hpos2]; omega), hsr0 ▸ harc₀⟩,
        hsr, fun ⟨c, hc, harc⟩ ↦ hno ⟨c, lt_trans hc
          ((nonCloserPos_strictMono M) (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))), harc⟩⟩
    · rintro ⟨hne, hsr, hno⟩
      refine ⟨hsr, fun ⟨c, hc, harc⟩ ↦ ?_⟩
      have hne_nc : c ≠ nonCloserPos M r := fun heq ↦ nonCloserPos_not_isCloser M r
        (heq ▸ M.2.1.isCloser_iff_hasIncoming.2 ⟨_, harc⟩)
      have hc_lt2 : c.1 < (nonCloserPos M r).1 + 2 := hpos2 ▸ hc
      rcases lt_trichotomy c (nonCloserPos M r) with hlt | heq | hgt
      · exact hno ⟨c, hlt, harc⟩
      · exact hne_nc heq
      · have hc_gt : (nonCloserPos M r).1 < c.1 := hgt
        have heq1 : c = c1 := Fin.ext (by dsimp [c1]; omega)
        exact hne ((nonCloserPos_strictMono M).injective (isArc_unique_left (heq1 ▸ harc) harc₀))
  · simp only [mVacantSet, mAvailSet, mem_erase, mem_filter, mem_univ, true_and, hr1, ↓reduceDIte]
    have hsle : s ≤ r := Fin.mk_le_mk.2 (by have := r.2; omega)
    have hlast := nonCloserPos_last_of_closer M (by have := r.2; omega) hcl
    constructor
    · intro hno
      exact ⟨fun hsr0 ↦ hno ⟨c1, hsr0 ▸ harc₀⟩, hsle, fun ⟨c, _, harc⟩ ↦ hno ⟨c, harc⟩⟩
    · rintro ⟨hne, _, hno⟩ ⟨c, harc⟩
      have hne_nc : c ≠ nonCloserPos M r := fun heq ↦ nonCloserPos_not_isCloser M r
        (heq ▸ M.2.1.isCloser_iff_hasIncoming.2 ⟨_, harc⟩)
      rcases lt_trichotomy c (nonCloserPos M r) with hlt | heq | hgt
      · exact hno ⟨c, hlt, harc⟩
      · exact hne_nc heq
      · have hc_lt2 : c.1 < (nonCloserPos M r).1 + 2 := by rw [hlast]; exact c.2
        have hc_gt : (nonCloserPos M r).1 < c.1 := hgt
        have heq1 : c = c1 := Fin.ext (by dsimp [c1]; omega)
        exact hne ((nonCloserPos_strictMono M).injective (isArc_unique_left (heq1 ▸ harc) harc₀))

/-- Forward sequence map $\alpha(M)$ taking `M : PSet (m + k) k` to `Fin (m + 1) → ℕ`. -/
def pToSeqFun {m k : ℕ} (M : PSet (m + k) k) : Fin (m + 1) → ℕ :=
  Fin.cases 0 fun rFin ↦
    if h : pHasCloserAfter M rFin then
      let h1lt : (nonCloserPos M rFin).1 + 1 < m + k := by
        exact ((pHasCloserAfter_iff M rFin).1 h).1
      let hcl : IsCloser M.1 ⟨(nonCloserPos M rFin).1 + 1, h1lt⟩ := by
        exact ((pHasCloserAfter_iff M rFin).1 h).2
      ((mAvailSet M rFin).filter fun s ↦ nonCloserPos M s < closerOpener M hcl).card
    else (mAvailSet M rFin).card

private theorem pToSeqFun_zero {m k : ℕ} (M : PSet (m + k) k) : pToSeqFun M 0 = 0 :=
  Fin.cases_zero

private theorem pToSeqFun_succ_of_not_closer {m k : ℕ} (M : PSet (m + k) k)
    (r : Fin m) (hno : ¬ pHasCloserAfter M r) :
    pToSeqFun M r.succ = (mAvailSet M r).card := by
  rw [pToSeqFun, Fin.cases_succ]; exact dite_eq_right hno

private theorem pToSeqFun_succ_of_closer {m k : ℕ} (M : PSet (m + k) k)
    (r : Fin m) (hcl : pHasCloserAfter M r) :
    ∃ r₀ ∈ mAvailSet M r,
      nonCloserPos M r₀ = closerOpener M ((pHasCloserAfter_iff M r).1 hcl).2 ∧
      mVacantSet M (r.1 + 1) = (mAvailSet M r).erase r₀ ∧
      pToSeqFun M r.succ = ((mAvailSet M r).filter (· < r₀)).card := by
  obtain ⟨r₀, hr₀_mem, hr₀_eq, hvac⟩ := mVacantSet_succ_of_closer M r hcl
  refine ⟨r₀, hr₀_mem, hr₀_eq, hvac, ?_⟩
  rw [pToSeqFun, Fin.cases_succ, dite_eq_left hcl]; dsimp only
  have hco : closerOpener M ((pHasCloserAfter_iff M r).1 hcl).2 = nonCloserPos M r₀ := hr₀_eq.symm
  congr 1; ext s; simp only [mem_filter]
  exact ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs, (nonCloserPos_strictMono M).lt_iff_lt.1 (hco ▸ hlt)⟩,
    fun ⟨hs, hlt⟩ ↦ ⟨hs, hco ▸ (nonCloserPos_strictMono M) hlt⟩⟩

private theorem prefixMax_pToSeqFun {m k : ℕ} (M : PSet (m + k) k) :
    ∀ i : Fin (m + 1), prefixMax (pToSeqFun M) i = (mVacantSet M i.1).card := by
  intro i; rcases i with ⟨t, ht⟩; induction t with
  | zero =>
    have h0 : (⟨0, ht⟩ : Fin (m + 1)) = 0 := Fin.ext (Fin.val_zero _).symm
    rw [h0, prefixMax_zero_fin, pToSeqFun_zero, Fin.val_zero, mVacantSet_zero, card_empty]
  | succ t ih =>
    let r : Fin m := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
    have ih' := ih (Nat.lt_of_succ_lt ht)
    have hr_succ : (⟨t + 1, ht⟩ : Fin (m + 1)) = r.succ := rfl
    have hr_cast : (⟨t, Nat.lt_of_succ_lt ht⟩ : Fin (m + 1)) = r.castSucc := rfl
    rw [hr_succ, prefixMax_finSucc, ← hr_cast, ih']
    change max (mVacantSet M r.1).card (pToSeqFun M r.succ) = (mVacantSet M (r.1 + 1)).card
    have hcard_avail : (mAvailSet M r).card = (mVacantSet M r.1).card + 1 := by
      rw [mAvailSet_eq_insert, card_insert_of_notMem (not_mem_mVacantSet_self M r)]
    by_cases hcl : pHasCloserAfter M r
    · obtain ⟨r₀, hr₀_mem, _, hvac, hp⟩ := pToSeqFun_succ_of_closer M r hcl
      have hcard_lt : ((mAvailSet M r).filter (· < r₀)).card < (mAvailSet M r).card :=
        Finset.card_lt_card ⟨filter_subset _ _, fun hsub ↦
          lt_irrefl r₀ (mem_filter.1 (hsub hr₀_mem)).2⟩
      have hle : pToSeqFun M r.succ ≤ (mVacantSet M r.1).card := by rw [hp]; omega
      rw [max_eq_left hle, hvac, card_erase_of_mem hr₀_mem, hcard_avail]; omega
    · have hp := pToSeqFun_succ_of_not_closer M r hcl
      have hge : (mVacantSet M r.1).card ≤ pToSeqFun M r.succ := by
        rw [hp, hcard_avail]; exact Nat.le_succ _
      rw [max_eq_right hge, hp, mVacantSet_succ_of_not_closer M r hcl]

private theorem isLRMax_pToSeqFun_succ {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    IsLRMax (pToSeqFun M) r.succ ↔ ¬ pHasCloserAfter M r := by
  rw [isLRMax_finSucc, prefixMax_pToSeqFun, Fin.val_castSucc]
  have hcard_avail : (mAvailSet M r).card = (mVacantSet M r.1).card + 1 := by
    rw [mAvailSet_eq_insert, card_insert_of_notMem (not_mem_mVacantSet_self M r)]
  by_cases hcl : pHasCloserAfter M r
  · simp only [hcl, not_true_eq_false, iff_false, not_lt]
    obtain ⟨r₀, hr₀_mem, _, _, hp⟩ := pToSeqFun_succ_of_closer M r hcl
    have hcard_lt : ((mAvailSet M r).filter (· < r₀)).card < (mAvailSet M r).card :=
      Finset.card_lt_card ⟨filter_subset _ _, fun hsub ↦
        lt_irrefl r₀ (mem_filter.1 (hsub hr₀_mem)).2⟩
    rw [hp]; change ((mAvailSet M r).filter (· < r₀)).card ≤ (mVacantSet M r.1).card; omega
  · simp only [hcl, not_false_eq_true, iff_true]
    rw [pToSeqFun_succ_of_not_closer M r hcl, hcard_avail]; exact Nat.lt_succ_self _

private theorem lrMaxCount_pToSeqFun {m k : ℕ} (M : PSet (m + k) k) :
    lrMaxCount (pToSeqFun M) = m + 1 - k := by
  have hle : k ≤ m := by have h2 := M.2.1.two_mul_card_arcs_le; rw [M.2.2.1] at h2; omega
  have hlr : lrMaxima (pToSeqFun M) = Finset.univ.filter (IsLRMax (pToSeqFun M)) := by ext i; simp
  rw [lrMaxCount_def, hlr, Finset.card_filter, Fin.sum_univ_succ]
  simp only [isLRMax_zero_fin, ↓reduceIte, isLRMax_pToSeqFun_succ]
  have hsum : (∑ x : Fin m, if ¬ pHasCloserAfter M x then 1 else 0) =
      (Finset.univ.filter fun x : Fin m ↦ ¬ pHasCloserAfter M x).card := by
    rw [Finset.card_filter]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun x ↦ pHasCloserAfter M x)
  rw [card_pHasCloserAfter M, card_univ, Fintype.card_fin] at htot
  rw [hsum]; omega

private theorem isValidSeq_pToSeqFun {m k : ℕ} (M : PSet (m + k) k) :
    IsValidSeq (pToSeqFun M) := by
  refine IsValidSeq.mk (Nat.succ_pos m) (pToSeqFun_zero M) ?_ ?_
  · intro i hi; rcases i with ⟨t, ht⟩; cases t with
    | zero => cases hi
    | succ t =>
      let r : Fin m := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
      change pToSeqFun M r.succ ≤ prefixMax (pToSeqFun M) r.castSucc + 1
      rw [prefixMax_pToSeqFun, Fin.val_castSucc]
      have hcard_avail : (mAvailSet M r).card = (mVacantSet M r.1).card + 1 := by
        rw [mAvailSet_eq_insert, card_insert_of_notMem (not_mem_mVacantSet_self M r)]
      by_cases hcl : pHasCloserAfter M r
      · obtain ⟨r₀, hr₀_mem, _, _, hp⟩ := pToSeqFun_succ_of_closer M r hcl
        have hcard_lt : ((mAvailSet M r).filter (· < r₀)).card < (mAvailSet M r).card :=
          Finset.card_lt_card ⟨filter_subset _ _, fun hsub ↦
            lt_irrefl r₀ (mem_filter.1 (hsub hr₀_mem)).2⟩
        rw [hp]; omega
      · rw [pToSeqFun_succ_of_not_closer M r hcl, hcard_avail]
  · intro i hi hlt; rcases i with ⟨t, ht⟩; cases t with
    | zero => cases hi
    | succ t => cases t with
      | zero =>
        have h0 : (⟨(⟨0 + 1, ht⟩ : Fin (m + 1)).1 - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) ht⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (Fin.val_zero _).symm
        rw [h0, prefixMax_zero_fin, pToSeqFun_zero] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      | succ t' =>
        let r : Fin m := ⟨t' + 1, Nat.lt_of_succ_lt_succ ht⟩
        let r' : Fin m := ⟨t', Nat.lt_of_succ_lt r.2⟩
        have hlt' : pToSeqFun M r.succ < prefixMax (pToSeqFun M) r.castSucc := hlt
        change pToSeqFun M r.succ < pToSeqFun M r'.succ
        rw [prefixMax_pToSeqFun, Fin.val_castSucc] at hlt'
        have hcl : pHasCloserAfter M r := by
          by_contra hno
          rw [pToSeqFun_succ_of_not_closer M r hno, mAvailSet_eq_insert,
            card_insert_of_notMem (not_mem_mVacantSet_self M r)] at hlt'
          omega
        obtain ⟨p, hp_mem, hp_eq, _, hp_card⟩ := pToSeqFun_succ_of_closer M r hcl
        have hp_lt_r : p < r := by
          by_contra hge
          have hpr : p = r := le_antisymm (mem_filter.1 hp_mem).2.1 (not_lt.1 hge)
          have hfilt : (mAvailSet M r).filter (· < r) = mVacantSet M r.1 := by
            ext s; simp only [mem_filter, mAvailSet_eq_insert, mem_insert]
            constructor
            · rintro ⟨rfl | hs, hlt_s⟩
              · exact absurd hlt_s (lt_irrefl _)
              · exact hs
            · intro hs
              have hs' : s.1 < r.1 ∧
                  ¬ ∃ c < nonCloserPos M r, IsArc M.1 (nonCloserPos M s) c := by
                simpa [mVacantSet, r.2] using hs
              exact ⟨Or.inr hs, hs'.1⟩
          rw [hpr, hfilt] at hp_card
          omega
        by_cases hcl' : pHasCloserAfter M r'
        · obtain ⟨q, _, hq_eq, hvac', hq_card⟩ := pToSeqFun_succ_of_closer M r' hcl'
          obtain ⟨h1lt_c2, hc2⟩ := (pHasCloserAfter_iff M r).1 hcl
          obtain ⟨h1lt_c1, hc1⟩ := (pHasCloserAfter_iff M r').1 hcl'
          let c₁ : Fin (m + k) := ⟨(nonCloserPos M r').1 + 1, h1lt_c1⟩
          let c₂ : Fin (m + k) := ⟨(nonCloserPos M r).1 + 1, h1lt_c2⟩
          have hr_pos : (nonCloserPos M r).1 = (nonCloserPos M r').1 + 2 :=
            nonCloserPos_succ_of_closer M r.2 hcl'
          have hp_lt_c1 : nonCloserPos M p < c₁ := lt_of_le_of_lt
            ((nonCloserPos_strictMono M).monotone (Fin.mk_le_mk.2 (Nat.le_of_lt_succ hp_lt_r)))
            (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
          have hpq : p < q := (nonCloserPos_strictMono M).lt_iff_lt.1
            (M.lt_of_isArc_dist_two (hq_eq ▸ isArc_closerOpener M hc1)
              (hp_eq ▸ isArc_closerOpener M hc2) (by dsimp [c₁, c₂]; omega) hp_lt_c1)
          have hp_mem_vac : p ∈ mVacantSet M (r'.1 + 1) := by
            rw [mAvailSet_eq_insert] at hp_mem
            rcases mem_insert.1 hp_mem with rfl | hp_v
            · exact absurd hp_lt_r (lt_irrefl _)
            · exact hp_v
          have hp_mem_avail' : p ∈ mAvailSet M r' :=
            Finset.erase_subset _ _ (hvac' ▸ hp_mem_vac)
          have hfilt_eq :
              (mAvailSet M r).filter (· < p) = (mAvailSet M r').filter (· < p) := by
            have hr_eq : r.1 = r'.1 + 1 := rfl
            rw [mAvailSet_eq_insert, hr_eq, hvac']
            ext s; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hs⟩, hslt⟩
              · exact absurd (lt_trans hp_lt_r hslt) (lt_irrefl _)
              · exact ⟨hs, hslt⟩
            · rintro ⟨hs, hslt⟩; exact ⟨Or.inr ⟨(lt_trans hslt hpq).ne, hs⟩, hslt⟩
          rw [hp_card, hq_card, hfilt_eq]
          exact Finset.card_lt_card ⟨fun s hs ↦ mem_filter.2
            ⟨(mem_filter.1 hs).1, lt_trans (mem_filter.1 hs).2 hpq⟩,
            fun hsub ↦ lt_irrefl p (mem_filter.1 (hsub (mem_filter.2 ⟨hp_mem_avail', hpq⟩))).2⟩
        · have hvac_eq : mVacantSet M r.1 = mAvailSet M r' :=
            mVacantSet_succ_of_not_closer M r' hcl'
          rw [pToSeqFun_succ_of_not_closer M r' hcl', ← hvac_eq]; exact hlt'

/-- Forward bijection `PSet (m + k) k → SeqSet (m + 1) k`. -/
def pToSeq {m k : ℕ} (M : PSet (m + k) k) : SeqSet (m + 1) k :=
  ⟨pToSeqFun M, by exact isValidSeq_pToSeqFun M, by exact lrMaxCount_pToSeqFun M⟩

end ForwardMap

section InverseMap

/-- Predicate stating that step `r` inserts a closer immediately after vertex `r`. -/
def seqHasCloser {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) : Prop :=
  ¬ IsLRMax x r.succ

/-- Decidability of `seqHasCloser`. -/
instance instDecidableSeqHasCloser {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) :
    Decidable (seqHasCloser x r) :=
  inferInstanceAs (Decidable (¬ IsLRMax x r.succ))

/-- Vacant non-closer indices after processing the first `t` steps of `x`. -/
def seqVacantAux {m : ℕ} (x : Fin (m + 1) → ℕ) : ℕ → Finset (Fin m)
  | 0 => ∅
  | r + 1 =>
    if hr : r < m then
      let rFin : Fin m := ⟨r, hr⟩
      let avail := insert rFin (seqVacantAux x r)
      if ¬ IsLRMax x rFin.succ then
        if hlt : x rFin.succ < avail.card then
          avail.erase ((avail.orderEmbOfFin rfl) ⟨x rFin.succ, hlt⟩)
        else avail
      else avail
    else seqVacantAux x r

/-- Vacant non-closer indices available at step `r` (including `r` itself). -/
def seqAvail {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) : Finset (Fin m) :=
  insert r (seqVacantAux x r.1)

private theorem mem_seqVacantAux_succ {m : ℕ} (x : Fin (m + 1) → ℕ) (t : ℕ) (s : Fin m) :
    s ∈ seqVacantAux x (t + 1) →
      (∃ ht : t < m, s ∈ insert (⟨t, ht⟩ : Fin m) (seqVacantAux x t)) ∨ s ∈ seqVacantAux x t := by
  intro hs; rw [seqVacantAux] at hs; dsimp only at hs
  by_cases hr : t < m
  · rw [dite_eq_left hr] at hs
    by_cases hcl : ¬ IsLRMax x (⟨t, hr⟩ : Fin m).succ
    · rw [ite_eq_left hcl] at hs
      by_cases hlt : x (⟨t, hr⟩ : Fin m).succ <
          (insert (⟨t, hr⟩ : Fin m) (seqVacantAux x t)).card
      · rw [dite_eq_left hlt] at hs; exact Or.inl ⟨hr, Finset.erase_subset _ _ hs⟩
      · rw [dite_eq_right hlt] at hs; exact Or.inl ⟨hr, hs⟩
    · rw [ite_eq_right hcl] at hs; exact Or.inl ⟨hr, hs⟩
  · rw [dite_eq_right hr] at hs; exact Or.inr hs

private theorem seqVacantAux_lt {m : ℕ} (x : Fin (m + 1) → ℕ) :
    ∀ t : ℕ, ∀ s ∈ seqVacantAux x t, s.1 < t := by
  intro t; induction t with
  | zero => intro s hs; simp [seqVacantAux] at hs
  | succ t ih =>
    intro s hs; rcases mem_seqVacantAux_succ x t s hs with ⟨_, hs'⟩ | hs'
    · rcases mem_insert.1 hs' with rfl | hmem
      · exact Nat.lt_succ_self _
      · exact (ih s hmem).trans (Nat.lt_succ_self _)
    · exact (ih s hs').trans (Nat.lt_succ_self _)

private theorem not_mem_seqVacantAux_self {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) :
    r ∉ seqVacantAux x r.1 := fun h ↦
  Nat.lt_irrefl r.1 (seqVacantAux_lt x r.1 r h)

private theorem seqAvail_card_eq {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x) :
    ∀ t : ℕ, ∀ ht : t < m + 1, (seqVacantAux x t).card = prefixMax x ⟨t, ht⟩ := by
  intro t; induction t with
  | zero => intro ht; rw [prefixMax_zero ht, hx.zero_eq ht, seqVacantAux, card_empty]
  | succ t ih =>
    intro ht
    have hr : t < m := Nat.lt_of_succ_lt_succ ht
    let rFin : Fin m := ⟨t, hr⟩
    have ih' := ih (Nat.lt_of_succ_lt ht)
    have hcard_av : (seqAvail x rFin).card = prefixMax x rFin.castSucc + 1 := by
      rw [seqAvail, card_insert_of_notMem (not_mem_seqVacantAux_self x rFin)]
      exact congrArg (· + 1) ih'
    rw [seqVacantAux]; dsimp only
    rw [dite_eq_left hr]
    by_cases hcl : ¬ IsLRMax x rFin.succ
    · have hle_pm : x rFin.succ ≤ prefixMax x rFin.castSucc := by
        rw [isLRMax_finSucc] at hcl; exact Nat.not_lt.1 hcl
      have hlt_av : x rFin.succ < (insert rFin (seqVacantAux x t)).card := by
        change x rFin.succ < (seqAvail x rFin).card; rw [hcard_av]; exact Nat.lt_succ_of_le hle_pm
      rw [ite_eq_left hcl, dite_eq_left hlt_av,
        card_erase_of_mem (Finset.orderEmbOfFin_mem _ rfl _)]
      change (seqAvail x rFin).card - 1 = prefixMax x rFin.succ
      rw [hcard_av, prefixMax_finSucc, max_eq_left hle_pm]; omega
    · have hlr : IsLRMax x rFin.succ := not_not.1 hcl
      rw [ite_eq_right hcl]
      change (seqAvail x rFin).card = prefixMax x rFin.succ
      rw [hcard_av, hlr.prefixMax_eq, hx.eq_prefixMax_add_one_of_isLRMax (Nat.succ_pos _) hlr]; rfl

private theorem seqAvail_card_gt {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x)
    {r : Fin m} (hcl : seqHasCloser x r) : x r.succ < (seqAvail x r).card := by
  have hle : x r.succ ≤ prefixMax x r.castSucc := by
    rw [seqHasCloser, isLRMax_finSucc] at hcl; exact Nat.not_lt.1 hcl
  have hcard : (seqAvail x r).card = prefixMax x r.castSucc + 1 := by
    rw [seqAvail, card_insert_of_notMem (not_mem_seqVacantAux_self x r),
      seqAvail_card_eq hx r.1 (Nat.lt_succ_of_lt r.2)]
    rfl
  omega

/-- The opener index chosen at step `r` when `seqHasCloser x r` holds. -/
def seqOpener {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) : Fin m :=
  if hlt : x r.succ < (seqAvail x r).card then
    ((seqAvail x r).orderEmbOfFin rfl) ⟨x r.succ, hlt⟩
  else r

private theorem seqOpener_mem_avail {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x)
    {r : Fin m} (hcl : seqHasCloser x r) : seqOpener x r ∈ seqAvail x r := by
  rw [seqOpener, dite_eq_left (seqAvail_card_gt hx hcl)]
  exact (seqAvail x r).orderEmbOfFin_mem rfl _

private theorem seqOpener_le {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x)
    {r : Fin m} (hcl : seqHasCloser x r) : seqOpener x r ≤ r := by
  have hmem : seqOpener x r ∈ insert r (seqVacantAux x r.1) := seqOpener_mem_avail hx hcl
  rcases mem_insert.1 hmem with heq | hv
  · exact heq.le
  · exact le_of_lt (seqVacantAux_lt x r.1 _ hv)

private theorem seqVacantAux_succ_of_not_closer {m : ℕ} (x : Fin (m + 1) → ℕ)
    {r : Fin m} (hno : ¬ seqHasCloser x r) : seqVacantAux x (r.1 + 1) = seqAvail x r := by
  dsimp only [seqHasCloser] at hno
  rw [seqVacantAux]; dsimp only; rw [dite_eq_left r.2, ite_eq_right hno]; rfl

private theorem seqVacantAux_succ_of_closer {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x)
    {r : Fin m} (hcl : seqHasCloser x r) :
    seqVacantAux x (r.1 + 1) = (seqAvail x r).erase (seqOpener x r) := by
  have hlt := seqAvail_card_gt hx hcl
  dsimp only [seqHasCloser] at hcl
  rw [seqVacantAux]; dsimp only; rw [dite_eq_left r.2, ite_eq_left hcl]
  change (if hlt' : x r.succ < (seqAvail x r).card then
    (seqAvail x r).erase (((seqAvail x r).orderEmbOfFin rfl) ⟨x r.succ, hlt'⟩)
    else seqAvail x r) = _
  rw [dite_eq_left hlt, seqOpener, dite_eq_left hlt]

private theorem card_filter_lt_seqOpener {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x)
    {r : Fin m} (hcl : seqHasCloser x r) :
    ((seqAvail x r).filter (· < seqOpener x r)).card = x r.succ := by
  have hlt := seqAvail_card_gt hx hcl
  rw [seqOpener, dite_eq_left hlt]
  exact card_filter_lt_orderEmbOfFin (seqAvail x r) rfl ⟨x r.succ, hlt⟩

private theorem seqOpener_not_mem_seqVacantAux_of_lt {m : ℕ} {x : Fin (m + 1) → ℕ}
    (hx : IsValidSeq x) {r : Fin m} (hcl : seqHasCloser x r) :
    ∀ t : ℕ, r.1 < t → seqOpener x r ∉ seqVacantAux x t := by
  intro t ht; induction t with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt_t | rfl
    · intro hmem
      rcases mem_seqVacantAux_succ x t (seqOpener x r) hmem with ⟨_, hmem'⟩ | hmem'
      · rcases mem_insert.1 hmem' with heq | hmem''
        · have : (seqOpener x r).1 = t := congrArg Fin.val heq
          have := seqOpener_le hx hcl; omega
        · exact ih hlt_t hmem''
      · exact ih hlt_t hmem'
    · rw [seqVacantAux_succ_of_closer hx hcl]; exact Finset.notMem_erase _ _

private theorem seqOpener_injOn {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : IsValidSeq x) :
    ∀ {r₁ r₂ : Fin m}, seqHasCloser x r₁ → seqHasCloser x r₂ →
      seqOpener x r₁ = seqOpener x r₂ → r₁ = r₂ := by
  intro r₁ r₂ h₁ h₂ heq
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hmem : seqOpener x r₁ ∈ insert r₂ (seqVacantAux x r₂.1) :=
      heq ▸ seqOpener_mem_avail hx h₂
    rcases mem_insert.1 hmem with heq2 | hmem2
    · exact absurd hlt (not_lt_of_ge (heq2 ▸ seqOpener_le hx h₁))
    · exact absurd hmem2 (seqOpener_not_mem_seqVacantAux_of_lt hx h₁ r₂.1 hlt)
  · rfl
  · have hmem : seqOpener x r₂ ∈ insert r₁ (seqVacantAux x r₁.1) :=
      heq.symm ▸ seqOpener_mem_avail hx h₁
    rcases mem_insert.1 hmem with heq1 | hmem1
    · exact absurd hgt (not_lt_of_ge (heq1 ▸ seqOpener_le hx h₂))
    · exact absurd hmem1 (seqOpener_not_mem_seqVacantAux_of_lt hx h₂ r₁.1 hgt)

/-- Number of closers inserted strictly before non-closer index `r`. -/
def seqClosersBefore {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) : ℕ :=
  (Finset.univ.filter fun s : Fin m ↦ s < r ∧ seqHasCloser x s).card

/-- Position of the `r`-th non-closer in `Fin (m + k)`. -/
def seqPos {m : ℕ} (x : Fin (m + 1) → ℕ) (r : Fin m) : ℕ :=
  r.1 + seqClosersBefore x r

private theorem seqClosersBefore_succ_le {m : ℕ} (x : Fin (m + 1) → ℕ)
    {r₁ r₂ : Fin m} (hr : r₁ < r₂) (hcl : seqHasCloser x r₁) :
    seqClosersBefore x r₁ + 1 ≤ seqClosersBefore x r₂ := by
  have hsub : insert r₁ (Finset.univ.filter fun s : Fin m ↦ s < r₁ ∧ seqHasCloser x s) ⊆
      Finset.univ.filter fun s : Fin m ↦ s < r₂ ∧ seqHasCloser x s := by
    intro s hs; rw [mem_insert, mem_filter] at hs; rw [mem_filter]
    rcases hs with rfl | ⟨_, hslt, hscl⟩
    · exact ⟨mem_univ s, hr, hcl⟩
    · exact ⟨mem_univ s, hslt.trans hr, hscl⟩
  have hnot : r₁ ∉ Finset.univ.filter fun s : Fin m ↦ s < r₁ ∧ seqHasCloser x s :=
    fun h ↦ lt_irrefl r₁ (mem_filter.1 h).2.1
  simpa [seqClosersBefore, card_insert_of_notMem hnot] using Finset.card_le_card hsub

private theorem seqPos_strictMono {m : ℕ} (x : Fin (m + 1) → ℕ) : StrictMono (seqPos x) := by
  intro r₁ r₂ hr
  have hsub : (Finset.univ.filter fun s : Fin m ↦ s < r₁ ∧ seqHasCloser x s) ⊆
      Finset.univ.filter fun s : Fin m ↦ s < r₂ ∧ seqHasCloser x s := fun s hs ↦ by
    rw [mem_filter] at hs ⊢; exact ⟨mem_univ s, hs.2.1.trans hr, hs.2.2⟩
  have hcard := Finset.card_le_card hsub
  have : r₁.1 < r₂.1 := hr; dsimp [seqPos, seqClosersBefore]; omega

private theorem card_seqHasCloser {m k : ℕ} (x : SeqSet (m + 1) k) :
    (Finset.univ.filter fun r : Fin m ↦ seqHasCloser x.1 r).card = k := by
  have hk : k ≤ m := Nat.le_of_lt_succ (SeqSet.k_lt_n x.2)
  have hcnt : lrMaxCount x.1 = m + 1 - k := x.2.2
  have hlr : lrMaxima x.1 = Finset.univ.filter (IsLRMax x.1) := by ext i; simp
  rw [lrMaxCount_def, hlr, Finset.card_filter, Fin.sum_univ_succ] at hcnt
  simp only [isLRMax_zero_fin, ↓reduceIte] at hcnt
  have hsum : (∑ r : Fin m, if IsLRMax x.1 r.succ then 1 else 0) =
      (Finset.univ.filter fun r : Fin m ↦ IsLRMax x.1 r.succ).card := by
    rw [Finset.card_filter]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (p := fun r ↦ IsLRMax x.1 r.succ)
  rw [card_univ, Fintype.card_fin] at htot
  change (Finset.univ.filter fun r : Fin m ↦ IsLRMax x.1 r.succ).card +
      (Finset.univ.filter fun r : Fin m ↦ seqHasCloser x.1 r).card = m at htot
  omega

private theorem seqPos_lt_add_closer {m k : ℕ} (x : SeqSet (m + 1) k) (r : Fin m) :
    seqPos x.1 r + (if seqHasCloser x.1 r then 1 else 0) < m + k := by
  have hsub : (Finset.univ.filter fun s : Fin m ↦ s < r ∧ seqHasCloser x.1 s) ⊆
      Finset.univ.filter fun s : Fin m ↦ seqHasCloser x.1 s := fun s hs ↦ by
    rw [mem_filter] at hs ⊢; exact ⟨mem_univ s, hs.2.2⟩
  have hcard_k := card_seqHasCloser x
  by_cases hcl : seqHasCloser x.1 r
  · rw [ite_eq_left hcl]
    have hss : (Finset.univ.filter fun s : Fin m ↦ s < r ∧ seqHasCloser x.1 s) ⊂
        Finset.univ.filter fun s : Fin m ↦ seqHasCloser x.1 s :=
      Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦
        lt_irrefl r (mem_filter.1 (heq ▸ mem_filter.2 ⟨mem_univ r, hcl⟩)).2.1⟩
    have hcard_lt : seqClosersBefore x.1 r < k := by
      have h1 := Finset.card_lt_card hss; rw [hcard_k] at h1; exact h1
    dsimp [seqPos]; have := r.2; omega
  · rw [ite_eq_right hcl, add_zero]
    have hcard_le : seqClosersBefore x.1 r ≤ k := by
      have h1 := Finset.card_le_card hsub; rw [hcard_k] at h1; exact h1
    dsimp [seqPos]; have := r.2; omega

private theorem seqPos_lt {m k : ℕ} (x : SeqSet (m + 1) k) (r : Fin m) :
    seqPos x.1 r < m + k := by
  have h := seqPos_lt_add_closer x r; omega

private theorem seqCloserPos_lt {m k : ℕ} (x : SeqSet (m + 1) k) {r : Fin m}
    (hcl : seqHasCloser x.1 r) : seqPos x.1 r + 1 < m + k := by
  have h := seqPos_lt_add_closer x r; rwa [ite_eq_left hcl] at h

private theorem seqPos_ne_seqCloserPos {m : ℕ} (x : Fin (m + 1) → ℕ)
    (r₁ r₂ : Fin m) (hcl : seqHasCloser x r₂) : seqPos x r₁ ≠ seqPos x r₂ + 1 := by
  intro heq
  rcases le_or_gt r₁ r₂ with hle | hgt
  · have hpos := (seqPos_strictMono x).monotone hle; omega
  · have hcb := seqClosersBefore_succ_le x hgt hcl
    have : r₂.1 < r₁.1 := hgt; dsimp [seqPos] at heq; omega

private theorem seqPos_or_seqCloserPos {m k : ℕ} (x : SeqSet (m + 1) k) (v : Fin (m + k)) :
    (∃ r : Fin m, seqPos x.1 r = v.1) ∨
      (∃ r : Fin m, seqHasCloser x.1 r ∧ seqPos x.1 r + 1 = v.1) := by
  let S₁ : Finset (Fin (m + k)) :=
    Finset.univ.image fun r : Fin m ↦ ⟨seqPos x.1 r, seqPos_lt x r⟩
  let S₂ : Finset (Fin (m + k)) :=
    (Finset.univ.filter fun r : Fin m ↦ seqHasCloser x.1 r).attach.image
      fun r ↦ ⟨seqPos x.1 r.1 + 1, seqCloserPos_lt x (mem_filter.1 r.2).2⟩
  have hS₁ : S₁.card = m := by
    rw [card_image_of_injective _ (fun r₁ r₂ h ↦
      (seqPos_strictMono x.1).injective (congrArg Fin.val h)), card_univ, Fintype.card_fin]
  have hS₂ : S₂.card = k := by
    rw [card_image_of_injective, card_attach, card_seqHasCloser x]
    intro r₁ r₂ h
    have hval : seqPos x.1 r₁.1 + 1 = seqPos x.1 r₂.1 + 1 := congrArg Fin.val h
    exact Subtype.ext ((seqPos_strictMono x.1).injective (by omega))
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun w hw₁ hw₂ ↦ by
    obtain ⟨r₁, _, hr₁⟩ := mem_image.1 hw₁
    obtain ⟨⟨r₂, hr₂_mem⟩, _, hr₂⟩ := mem_image.1 hw₂
    exact seqPos_ne_seqCloserPos x.1 r₁ r₂ (mem_filter.1 hr₂_mem).2
      (congrArg Fin.val (hr₁.trans hr₂.symm))
  have hv : v ∈ S₁ ∪ S₂ :=
    Finset.eq_univ_of_card (S₁ ∪ S₂)
      (by rw [card_union_of_disjoint hdisj, hS₁, hS₂, Fintype.card_fin]) ▸ mem_univ v
  rcases mem_union.1 hv with hv₁ | hv₂
  · obtain ⟨r, _, hr⟩ := mem_image.1 hv₁; exact Or.inl ⟨r, congrArg Fin.val hr⟩
  · obtain ⟨⟨r, hr_mem⟩, _, hr⟩ := mem_image.1 hv₂
    exact Or.inr ⟨r, (mem_filter.1 hr_mem).2, congrArg Fin.val hr⟩

/-- Block identifier function assigning matching pairs to the same natural number. -/
def seqBlockId {m k : ℕ} (x : SeqSet (m + 1) k) (v : Fin (m + k)) : ℕ :=
  let s₁ := (Finset.univ : Finset (Fin m)).filter fun r ↦ seqPos x.1 r = v.1
  if h₁ : s₁.Nonempty then (s₁.min' h₁).1
  else
    let s₂ := (Finset.univ : Finset (Fin m)).filter fun r ↦
      seqHasCloser x.1 r ∧ seqPos x.1 r + 1 = v.1
    if h₂ : s₂.Nonempty then (seqOpener x.1 (s₂.min' h₂)).1 else 0

private theorem seqBlockId_pos {m k : ℕ} (x : SeqSet (m + 1) k) (r : Fin m) :
    seqBlockId x ⟨seqPos x.1 r, seqPos_lt x r⟩ = r.1 := by
  dsimp [seqBlockId]
  let s₁ := (Finset.univ : Finset (Fin m)).filter fun s ↦ seqPos x.1 s = seqPos x.1 r
  have h₁ : s₁.Nonempty := ⟨r, mem_filter.2 ⟨mem_univ r, rfl⟩⟩
  rw [dite_eq_left h₁]
  exact congrArg Fin.val ((seqPos_strictMono x.1).injective
    (mem_filter.1 (Finset.min'_mem s₁ h₁)).2)

private theorem seqBlockId_closerPos {m k : ℕ} (x : SeqSet (m + 1) k) {r : Fin m}
    (hcl : seqHasCloser x.1 r) :
    seqBlockId x ⟨seqPos x.1 r + 1, seqCloserPos_lt x hcl⟩ = (seqOpener x.1 r).1 := by
  dsimp [seqBlockId]
  let s₁ := (Finset.univ : Finset (Fin m)).filter fun s ↦ seqPos x.1 s = seqPos x.1 r + 1
  have h₁ : ¬ s₁.Nonempty := fun ⟨s, hs⟩ ↦
    seqPos_ne_seqCloserPos x.1 s r hcl (mem_filter.1 hs).2
  rw [dite_eq_right h₁]
  let s₂ := (Finset.univ : Finset (Fin m)).filter fun s ↦
    seqHasCloser x.1 s ∧ seqPos x.1 s + 1 = seqPos x.1 r + 1
  have h₂ : s₂.Nonempty := ⟨r, mem_filter.2 ⟨mem_univ r, hcl, rfl⟩⟩
  rw [dite_eq_left h₂]
  have heq : s₂.min' h₂ = r := (seqPos_strictMono x.1).injective
    (by have := (mem_filter.1 (Finset.min'_mem s₂ h₂)).2.2; omega)
  rw [heq]

private theorem seqBlockId_eq_iff {m k : ℕ} (x : SeqSet (m + 1) k)
    {u v : Fin (m + k)} (huv : u < v) :
    seqBlockId x u = seqBlockId x v ↔
      ∃ r : Fin m, ∃ _ : seqHasCloser x.1 r,
        u.1 = seqPos x.1 (seqOpener x.1 r) ∧ v.1 = seqPos x.1 r + 1 := by
  rcases seqPos_or_seqCloserPos x u with ⟨r₁, hr₁⟩ | ⟨r₁, hcl₁, hr₁⟩ <;>
    rcases seqPos_or_seqCloserPos x v with ⟨r₂, hr₂⟩ | ⟨r₂, hcl₂, hr₂⟩
  · obtain rfl : u = ⟨seqPos x.1 r₁, seqPos_lt x r₁⟩ := Fin.ext hr₁.symm
    obtain rfl : v = ⟨seqPos x.1 r₂, seqPos_lt x r₂⟩ := Fin.ext hr₂.symm
    rw [seqBlockId_pos, seqBlockId_pos]
    exact ⟨fun heq ↦ absurd (Fin.ext (congrArg (seqPos x.1) (Fin.ext heq))) huv.ne,
      fun ⟨r, hcl, _, hv_eq⟩ ↦ absurd hv_eq (seqPos_ne_seqCloserPos x.1 r₂ r hcl)⟩
  · obtain rfl : u = ⟨seqPos x.1 r₁, seqPos_lt x r₁⟩ := Fin.ext hr₁.symm
    obtain rfl : v = ⟨seqPos x.1 r₂ + 1, seqCloserPos_lt x hcl₂⟩ := Fin.ext hr₂.symm
    rw [seqBlockId_pos, seqBlockId_closerPos x hcl₂]
    constructor
    · intro heq; refine ⟨r₂, hcl₂, ?_, rfl⟩
      rw [(Fin.ext heq : r₁ = seqOpener x.1 r₂)]
    · rintro ⟨r, _, hu_eq, hv_eq⟩
      obtain rfl : r₂ = r := (seqPos_strictMono x.1).injective (by omega)
      exact congrArg Fin.val ((seqPos_strictMono x.1).injective hu_eq)
  · obtain rfl : u = ⟨seqPos x.1 r₁ + 1, seqCloserPos_lt x hcl₁⟩ := Fin.ext hr₁.symm
    obtain rfl : v = ⟨seqPos x.1 r₂, seqPos_lt x r₂⟩ := Fin.ext hr₂.symm
    rw [seqBlockId_closerPos x hcl₁, seqBlockId_pos]
    constructor
    · intro heq
      have hpos_le := (seqPos_strictMono x.1).monotone
        ((Fin.ext heq : seqOpener x.1 r₁ = r₂) ▸ seqOpener_le x.2.1 hcl₁)
      have huv_val : (seqPos x.1 r₁ + 1) < seqPos x.1 r₂ := huv
      omega
    · rintro ⟨r, hcl, _, hv_eq⟩
      exact absurd hv_eq (seqPos_ne_seqCloserPos x.1 r₂ r hcl)
  · obtain rfl : u = ⟨seqPos x.1 r₁ + 1, seqCloserPos_lt x hcl₁⟩ := Fin.ext hr₁.symm
    obtain rfl : v = ⟨seqPos x.1 r₂ + 1, seqCloserPos_lt x hcl₂⟩ := Fin.ext hr₂.symm
    rw [seqBlockId_closerPos x hcl₁, seqBlockId_closerPos x hcl₂]
    constructor
    · intro heq
      obtain rfl := seqOpener_injOn x.2.1 hcl₁ hcl₂ (Fin.ext heq)
      exact absurd rfl huv.ne
    · rintro ⟨r, _, hu_eq, _⟩
      exact absurd hu_eq.symm (seqPos_ne_seqCloserPos x.1 (seqOpener x.1 r) r₁ hcl₁)

private theorem isPartialMatching_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) :
    IsPartialMatching (ofBlockId (seqBlockId x)) := by
  rw [isPartialMatching_ofBlockId_iff]
  intro i; by_contra hgt
  let s := (Finset.univ : Finset (Fin (m + k))).filter fun j ↦ seqBlockId x i = seqBlockId x j
  have h3 : 3 ≤ s.card := by dsimp [s]; omega
  let e := s.orderEmbOfFin rfl
  have heq0 : seqBlockId x i = seqBlockId x (e ⟨0, by omega⟩) :=
    (mem_filter.1 (s.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).2
  have heq1 : seqBlockId x i = seqBlockId x (e ⟨1, by omega⟩) :=
    (mem_filter.1 (s.orderEmbOfFin_mem rfl ⟨1, by omega⟩)).2
  have heq2 : seqBlockId x i = seqBlockId x (e ⟨2, by omega⟩) :=
    (mem_filter.1 (s.orderEmbOfFin_mem rfl ⟨2, by omega⟩)).2
  obtain ⟨r₁, hcl₁, _, hv₁⟩ :=
    (seqBlockId_eq_iff x (e.strictMono (Fin.mk_lt_mk.2 (by decide : 0 < 1)))).1
      (heq0.symm.trans heq1)
  obtain ⟨r₂, _, hu₂, _⟩ :=
    (seqBlockId_eq_iff x (e.strictMono (Fin.mk_lt_mk.2 (by decide : 1 < 2)))).1
      (heq1.symm.trans heq2)
  exact seqPos_ne_seqCloserPos x.1 (seqOpener x.1 r₂) r₁ hcl₁ (hu₂.symm.trans hv₁)

private theorem isArc_seqToP_iff {m k : ℕ} (x : SeqSet (m + 1) k) {u v : Fin (m + k)} :
    IsArc (ofBlockId (seqBlockId x)) u v ↔
      ∃ r : Fin m, ∃ _ : seqHasCloser x.1 r,
        u.1 = seqPos x.1 (seqOpener x.1 r) ∧ v.1 = seqPos x.1 r + 1 := by
  rw [isArc_ofBlockId_iff]
  constructor
  · rintro ⟨huv, heq, _⟩; exact (seqBlockId_eq_iff x huv).1 heq
  · rintro ⟨r, hcl, hu, hv⟩
    have hpos_le := (seqPos_strictMono x.1).monotone (seqOpener_le x.2.1 hcl)
    have huv : u < v := Fin.lt_def.2 (by omega)
    refine ⟨huv, (seqBlockId_eq_iff x huv).2 ⟨r, hcl, hu, hv⟩, fun w hw huw ↦ ?_⟩
    obtain ⟨r', hcl', hu', _⟩ := (seqBlockId_eq_iff x huw).1 hw
    obtain rfl : r' = r := seqOpener_injOn x.2.1 hcl' hcl
      ((seqPos_strictMono x.1).injective (hu'.symm.trans hu))
    exact Fin.le_iff_val_le_val.2 (by omega)

private theorem card_arcs_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) :
    (arcs (ofBlockId (seqBlockId x))).card = k := by
  trans (Finset.univ.filter fun r : Fin m ↦ seqHasCloser x.1 r).card
  · symm
    refine Finset.card_bij
      (fun r hr ↦ (⟨seqPos x.1 (seqOpener x.1 r), seqPos_lt x _⟩,
        ⟨seqPos x.1 r + 1, seqCloserPos_lt x (mem_filter.1 hr).2⟩)) ?_ ?_ ?_
    · intro r hr; rw [mem_arcs_iff, isArc_seqToP_iff]; exact ⟨r, (mem_filter.1 hr).2, rfl, rfl⟩
    · intro r₁ _ r₂ _ heq
      exact (seqPos_strictMono x.1).injective
        (by have : seqPos x.1 r₁ + 1 = seqPos x.1 r₂ + 1 := congrArg (fun p ↦ p.2.1) heq; omega)
    · rintro ⟨u, v⟩ huv; rw [mem_arcs_iff, isArc_seqToP_iff] at huv
      obtain ⟨r, hcl, hu, hv⟩ := huv
      exact ⟨r, mem_filter.2 ⟨mem_univ r, hcl⟩, Prod.ext (Fin.ext hu.symm) (Fin.ext hv.symm)⟩
  · exact card_seqHasCloser x

private theorem isCloser_seqToP_iff {m k : ℕ} (x : SeqSet (m + 1) k) {v : Fin (m + k)} :
    IsCloser (ofBlockId (seqBlockId x)) v ↔
      ∃ r : Fin m, seqHasCloser x.1 r ∧ v.1 = seqPos x.1 r + 1 := by
  rw [(isPartialMatching_seqToP x).isCloser_iff_hasIncoming, hasIncoming_iff]
  exact ⟨fun ⟨_, hu⟩ ↦ (isArc_seqToP_iff x).1 hu |>.imp fun _ ⟨hcl, _, hv⟩ ↦ ⟨hcl, hv⟩,
    fun ⟨r, hcl, hv⟩ ↦ ⟨⟨seqPos x.1 (seqOpener x.1 r), seqPos_lt x _⟩,
      (isArc_seqToP_iff x).2 ⟨r, hcl, rfl, hv⟩⟩⟩

private theorem avoiding_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) :
    AvoidingRightCrossings 2 (ofBlockId (seqBlockId x)) ∧
      AvoidingRightNestings 1 (ofBlockId (seqBlockId x)) := by
  rw [isPartialMatching_avoiding_two_right_crossing_and_right_nesting_iff
    (isPartialMatching_seqToP x)]
  refine ⟨?_, ?_⟩
  · rintro c hc ⟨hc1, hc2⟩
    obtain ⟨r₁, hcl₁, hc₁⟩ := (isCloser_seqToP_iff x).1 hc1
    obtain ⟨r₂, _, hc₂⟩ := (isCloser_seqToP_iff x).1 hc2
    have hval : c.1 + 1 = seqPos x.1 r₂ + 1 := hc₂
    have hr12 : r₁ < r₂ := (seqPos_strictMono x.1).lt_iff_lt.1 (by omega)
    have hcb := seqClosersBefore_succ_le x.1 hr12 hcl₁
    have : r₁.1 < r₂.1 := hr12; dsimp [seqPos] at hc₁ hval; omega
  · intro p₁ c₁ p₂ c₂ h₁ h₂ hdist hp₂c₁
    obtain ⟨r₁, hcl₁, hp₁, hc₁⟩ := (isArc_seqToP_iff x).1 h₁
    obtain ⟨r₂, hcl₂, hp₂, hc₂⟩ := (isArc_seqToP_iff x).1 h₂
    have hr12 : r₁ < r₂ := (seqPos_strictMono x.1).lt_iff_lt.1 (by omega)
    have hcb := seqClosersBefore_succ_le x.1 hr12 hcl₁
    have hr_succ_eq : r₂.1 = r₁.1 + 1 := by
      by_contra hne; have : r₁.1 < r₂.1 := hr12; dsimp [seqPos] at hdist hc₁ hc₂; omega
    let q := seqOpener x.1 r₁
    let p := seqOpener x.1 r₂
    have hp_lt_r2 : p < r₂ := by
      by_contra hge
      have hpr2 : p = r₂ := le_antisymm (seqOpener_le x.2.1 hcl₂) (not_lt.1 hge)
      have hp₂_eq : p₂.1 = seqPos x.1 r₂ := by dsimp [p] at hpr2; rw [hp₂, hpr2]
      have hp₂_lt : p₂.1 < c₁.1 := hp₂c₁
      have : r₁.1 < r₂.1 := hr12; dsimp [seqPos] at hp₂_eq hc₁; omega
    have hvac1 : seqVacantAux x.1 r₂.1 = (seqAvail x.1 r₁).erase q := by
      rw [hr_succ_eq]; exact seqVacantAux_succ_of_closer x.2.1 hcl₁
    have hp_mem_vac : p ∈ seqVacantAux x.1 r₂.1 := by
      have hmem : p ∈ insert r₂ (seqVacantAux x.1 r₂.1) := seqOpener_mem_avail x.2.1 hcl₂
      rcases mem_insert.1 hmem with heq | hv
      · exact absurd heq hp_lt_r2.ne
      · exact hv
    have hp_ne_q : p ≠ q := (mem_erase.1 (hvac1 ▸ hp_mem_vac)).1
    have hfilt_p : (seqAvail x.1 r₂).filter (· < p) = (seqVacantAux x.1 r₂.1).filter (· < p) := by
      rw [seqAvail]; ext s; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hs, hlt_s⟩
        · exact absurd (lt_trans hp_lt_r2 hlt_s) (lt_irrefl _)
        · exact ⟨hs, hlt_s⟩
      · rintro ⟨hs, hlt_s⟩; exact ⟨Or.inr hs, hlt_s⟩
    have hx_r2 : x.1 r₂.succ = ((seqVacantAux x.1 r₂.1).filter (· < p)).card := by
      rw [← hfilt_p]; exact (card_filter_lt_seqOpener x.2.1 hcl₂).symm
    have hx_r2_lt_pm : x.1 r₂.succ < prefixMax x.1 r₂.castSucc := by
      have hcard_eq : (seqVacantAux x.1 r₂.1).card = prefixMax x.1 r₂.castSucc :=
        seqAvail_card_eq x.2.1 r₂.1 (Nat.lt_succ_of_lt r₂.2)
      rw [hx_r2, ← hcard_eq]
      exact Finset.card_lt_card ⟨filter_subset _ _, fun hsub ↦
        lt_irrefl p (mem_filter.1 (hsub hp_mem_vac)).2⟩
    have hlt_prev : x.1 r₂.succ < x.1 r₁.succ := by
      have hr2_cast : (⟨r₂.succ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₂.succ.2⟩ :
          Fin (m + 1)) = r₂.castSucc := Fin.ext rfl
      have hr1_eq : (⟨r₂.succ.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r₂.succ.2⟩ :
          Fin (m + 1)) = r₁.succ := Fin.ext hr_succ_eq
      exact hr1_eq ▸ x.2.1.lt_prev_of_lt_prefixMax r₂.succ (Nat.succ_pos _) (hr2_cast ▸ hx_r2_lt_pm)
    have hpq : p < q := by
      by_contra hqp
      have hlt_qp : q < p := lt_of_le_of_ne (not_lt.1 hqp) hp_ne_q.symm
      have hsub : (seqAvail x.1 r₁).filter (· < q) ⊆ (seqVacantAux x.1 r₂.1).filter (· < p) := by
        intro s hs; rw [mem_filter] at hs; rw [mem_filter, hvac1, mem_erase]
        exact ⟨⟨hs.2.ne, hs.1⟩, lt_trans hs.2 hlt_qp⟩
      have hle := Finset.card_le_card hsub
      rw [card_filter_lt_seqOpener x.2.1 hcl₁, ← hx_r2] at hle; omega
    rw [Fin.lt_def, hp₁, hp₂]; exact (seqPos_strictMono x.1) hpq

/-- Inverse bijection `SeqSet (m + 1) k → PSet (m + k) k`. -/
def seqToP {m k : ℕ} (x : SeqSet (m + 1) k) : PSet (m + k) k :=
  ⟨ofBlockId (seqBlockId x), by exact isPartialMatching_seqToP x,
    by exact card_arcs_seqToP x, by exact (avoiding_seqToP x).1, by exact (avoiding_seqToP x).2⟩

end InverseMap

section EquivalenceProofs

private theorem seqHasCloser_pToSeq {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    seqHasCloser (pToSeqFun M) r ↔ pHasCloserAfter M r := by
  rw [seqHasCloser, isLRMax_pToSeqFun_succ, not_not]

private theorem seqOpener_pToSeq {m k : ℕ} (M : PSet (m + k) k) {r : Fin m}
    (hcl : pHasCloserAfter M r) (hav : seqAvail (pToSeqFun M) r = mAvailSet M r)
    {r₀ : Fin m} (hr₀_mem : r₀ ∈ mAvailSet M r)
    (hp : pToSeqFun M r.succ = ((mAvailSet M r).filter (· < r₀)).card) :
    seqOpener (pToSeqFun M) r = r₀ := by
  have hcl_s := (seqHasCloser_pToSeq M r).2 hcl
  rw [seqOpener, dite_eq_left (seqAvail_card_gt (isValidSeq_pToSeqFun M) hcl_s)]
  obtain ⟨_, heq'⟩ := orderEmbOfFin_card_filter_lt (seqAvail (pToSeqFun M) r) rfl (hav ▸ hr₀_mem)
  convert heq' using 2; exact Fin.ext (by dsimp only; rw [hp, hav])

private theorem seqVacantAux_pToSeq {m k : ℕ} (M : PSet (m + k) k) :
    ∀ t : ℕ, t ≤ m → seqVacantAux (pToSeqFun M) t = mVacantSet M t := by
  intro t; induction t with
  | zero => intro _; rw [seqVacantAux, mVacantSet_zero]
  | succ t ih =>
    intro ht; have hr : t < m := Nat.lt_of_succ_le ht; let r : Fin m := ⟨t, hr⟩
    have hav : seqAvail (pToSeqFun M) r = mAvailSet M r := by
      rw [seqAvail, mAvailSet_eq_insert, ih (Nat.le_of_lt hr)]
    by_cases hcl : pHasCloserAfter M r
    · have hcl_s := (seqHasCloser_pToSeq M r).2 hcl
      obtain ⟨r₀, hr₀_mem, _, hvac, hp⟩ := pToSeqFun_succ_of_closer M r hcl
      rw [seqVacantAux_succ_of_closer (isValidSeq_pToSeqFun M) hcl_s, hvac, hav,
        seqOpener_pToSeq M hcl hav hr₀_mem hp]
    · have hno_s := (seqHasCloser_pToSeq M r).not.2 hcl
      rw [seqVacantAux_succ_of_not_closer (pToSeqFun M) hno_s,
        mVacantSet_succ_of_not_closer M r hcl, hav]

private theorem seqPos_pToSeq {m k : ℕ} (M : PSet (m + k) k) (r : Fin m) :
    seqPos (pToSeqFun M) r = (nonCloserPos M r).1 := by
  rw [nonCloserPos_eq_add_card]; dsimp [seqPos, seqClosersBefore]; congr 2; ext s
  simp only [seqHasCloser, isLRMax_pToSeqFun_succ, not_not]

private theorem seqToP_pToSeq {m k : ℕ} (M : PSet (m + k) k) : seqToP (pToSeq M) = M := by
  ext1; refine eq_of_arcs_eq_of_isPartialMatching (isPartialMatching_seqToP _) M.2.1 ?_
  ext ⟨u, v⟩; rw [mem_arcs_iff, mem_arcs_iff]
  change IsArc (ofBlockId (seqBlockId (pToSeq M))) u v ↔ IsArc M.1 u v
  rw [isArc_seqToP_iff]; dsimp only [pToSeq]; constructor
  · rintro ⟨r, hcl_s, hu, hv⟩
    have hcl := (seqHasCloser_pToSeq M r).1 hcl_s
    obtain ⟨r₀, hr₀_mem, hr₀_eq, _, hp⟩ := pToSeqFun_succ_of_closer M r hcl
    have hav : seqAvail (pToSeqFun M) r = mAvailSet M r := by
      rw [seqAvail, mAvailSet_eq_insert, seqVacantAux_pToSeq M r.1 (Nat.le_of_lt r.2)]
    have hop := seqOpener_pToSeq M hcl hav hr₀_mem hp
    have hu_eq : u = nonCloserPos M r₀ := Fin.ext (by rw [hu, hop, seqPos_pToSeq])
    have hv_eq : v = ⟨(nonCloserPos M r).1 + 1, ((pHasCloserAfter_iff M r).1 hcl).1⟩ :=
      Fin.ext (by rw [hv, seqPos_pToSeq])
    rw [hu_eq, hv_eq, hr₀_eq]
    exact isArc_closerOpener M ((pHasCloserAfter_iff M r).1 hcl).2
  · intro harc
    obtain ⟨r, hcl, hv⟩ := exists_pHasCloserAfter_of_isCloser M
      (M.2.1.isCloser_iff_hasIncoming.2 ⟨u, harc⟩)
    have hcl_s : seqHasCloser (pToSeqFun M) r := by
      rwa [seqHasCloser, isLRMax_pToSeqFun_succ, not_not]
    obtain ⟨r₀, hr₀_mem, hr₀_eq, _, hp⟩ := pToSeqFun_succ_of_closer M r hcl
    have hav : seqAvail (pToSeqFun M) r = mAvailSet M r := by
      rw [seqAvail, mAvailSet_eq_insert, seqVacantAux_pToSeq M r.1 (Nat.le_of_lt r.2)]
    have hop := seqOpener_pToSeq M hcl hav hr₀_mem hp
    have hv_fin : v = ⟨(nonCloserPos M r).1 + 1, ((pHasCloserAfter_iff M r).1 hcl).1⟩ :=
      Fin.ext hv
    have harc₀ : IsArc M.1 (nonCloserPos M r₀) v :=
      hr₀_eq ▸ hv_fin ▸ isArc_closerOpener M ((pHasCloserAfter_iff M r).1 hcl).2
    refine ⟨r, hcl_s, ?_, ?_⟩
    · rw [isArc_unique_left harc harc₀, hop, seqPos_pToSeq]
    · rw [hv, seqPos_pToSeq]

private theorem nonCloserPos_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) (r : Fin m) :
    nonCloserPos (seqToP x) r = ⟨seqPos x.1 r, seqPos_lt x r⟩ := by
  let f : Fin m → Fin (m + k) := fun s ↦ ⟨seqPos x.1 s, seqPos_lt x s⟩
  have hf : StrictMono f := fun _ _ hab ↦ (seqPos_strictMono x.1) hab
  have him : Finset.univ.image f = pSetNonClosers (seqToP x) := by
    ext v; rw [mem_pSetNonClosers_iff]
    have hpart : (seqToP x).1 = ofBlockId (seqBlockId x) := rfl
    rw [hpart, isCloser_seqToP_iff]
    constructor
    · intro hv
      obtain ⟨s, _, rfl⟩ := mem_image.1 hv
      rintro ⟨r', hcl', heq⟩
      exact seqPos_ne_seqCloserPos x.1 s r' hcl' heq
    · intro hno
      rcases seqPos_or_seqCloserPos x v with ⟨s, hs⟩ | ⟨s, hcl', hs⟩
      · exact mem_image.2 ⟨s, mem_univ s, Fin.ext hs⟩
      · exact absurd ⟨s, hcl', hs.symm⟩ hno
  exact orderEmbOfFin_eq_of_strictMono (pSetNonClosers (seqToP x))
    (pSet_card_nonClosers (seqToP x)) hf him r

private theorem pHasCloserAfter_seqToP_iff {m k : ℕ} (x : SeqSet (m + 1) k) (r : Fin m) :
    pHasCloserAfter (seqToP x) r ↔ seqHasCloser x.1 r := by
  rw [pHasCloserAfter_iff]
  constructor
  · rintro ⟨_, hcl⟩
    change IsCloser (ofBlockId (seqBlockId x)) _ at hcl
    obtain ⟨r', hcl', heq⟩ := (isCloser_seqToP_iff x).1 hcl
    have hpos : (nonCloserPos (seqToP x) r).1 = seqPos x.1 r :=
      congrArg Fin.val (nonCloserPos_seqToP x r)
    change (nonCloserPos (seqToP x) r).1 + 1 = seqPos x.1 r' + 1 at heq
    have hr : r = r' := (seqPos_strictMono x.1).injective (by omega)
    exact hr ▸ hcl'
  · intro hcl
    refine ⟨by simp only [nonCloserPos_seqToP]; exact seqCloserPos_lt x hcl, ?_⟩
    change IsCloser (ofBlockId (seqBlockId x)) _
    rw [isCloser_seqToP_iff]
    exact ⟨r, hcl, by simp only [nonCloserPos_seqToP]⟩

private theorem closerOpener_seqToP_eq {m k : ℕ} (x : SeqSet (m + 1) k) {r : Fin m}
    (hcl : seqHasCloser x.1 r) (hcl_p : pHasCloserAfter (seqToP x) r)
    {r₀ : Fin m} (hr₀_eq : nonCloserPos (seqToP x) r₀ =
      closerOpener (seqToP x) ((pHasCloserAfter_iff (seqToP x) r).1 hcl_p).2) :
    r₀ = seqOpener x.1 r := by
  have h1lt := ((pHasCloserAfter_iff (seqToP x) r).1 hcl_p).1
  have hc1 := ((pHasCloserAfter_iff (seqToP x) r).1 hcl_p).2
  have hc1_eq : (⟨(nonCloserPos (seqToP x) r).1 + 1, h1lt⟩ : Fin (m + k)).1 =
      seqPos x.1 r + 1 := by simp only [nonCloserPos_seqToP]
  have harc1 : IsArc (seqToP x).1
      ⟨seqPos x.1 (seqOpener x.1 r), seqPos_lt x _⟩
      ⟨(nonCloserPos (seqToP x) r).1 + 1, h1lt⟩ := by
    change IsArc (ofBlockId (seqBlockId x)) _ _
    rw [isArc_seqToP_iff]; exact ⟨r, hcl, rfl, hc1_eq⟩
  have harc2 : IsArc (seqToP x).1 (nonCloserPos (seqToP x) r₀)
      ⟨(nonCloserPos (seqToP x) r).1 + 1, h1lt⟩ :=
    hr₀_eq ▸ isArc_closerOpener (seqToP x) hc1
  have hpos_eq := isArc_unique_left harc2 harc1
  simp only [nonCloserPos_seqToP] at hpos_eq
  exact (seqPos_strictMono x.1).injective (congrArg Fin.val hpos_eq)

private theorem mVacantSet_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) :
    ∀ t : ℕ, t ≤ m → mVacantSet (seqToP x) t = seqVacantAux x.1 t := by
  intro t; induction t with
  | zero => intro _; rw [mVacantSet_zero, seqVacantAux]
  | succ t ih =>
    intro ht
    have hr : t < m := Nat.lt_of_succ_le ht
    let r : Fin m := ⟨t, hr⟩
    have hav : mAvailSet (seqToP x) r = seqAvail x.1 r := by
      rw [mAvailSet_eq_insert, seqAvail, ih (Nat.le_of_lt hr)]
    by_cases hcl : seqHasCloser x.1 r
    · have hcl_p : pHasCloserAfter (seqToP x) r := (pHasCloserAfter_seqToP_iff x r).2 hcl
      obtain ⟨r₀, _, hr₀_eq, hvac, _⟩ := pToSeqFun_succ_of_closer (seqToP x) r hcl_p
      rw [hvac, hav, closerOpener_seqToP_eq x hcl hcl_p hr₀_eq,
        seqVacantAux_succ_of_closer x.2.1 hcl]
    · have hno_p : ¬ pHasCloserAfter (seqToP x) r := (pHasCloserAfter_seqToP_iff x r).not.2 hcl
      rw [mVacantSet_succ_of_not_closer (seqToP x) r hno_p, hav,
        seqVacantAux_succ_of_not_closer x.1 hcl]

private theorem pToSeq_seqToP {m k : ℕ} (x : SeqSet (m + 1) k) : pToSeq (seqToP x) = x := by
  ext1; funext i; rcases i with ⟨t, ht⟩; cases t with
  | zero =>
    change pToSeqFun (seqToP x) 0 = x.1 0
    rw [pToSeqFun_zero]; exact (x.2.1.zero_eq (Nat.succ_pos m)).symm
  | succ t =>
    let r : Fin m := ⟨t, Nat.lt_of_succ_lt_succ ht⟩
    change pToSeqFun (seqToP x) r.succ = x.1 r.succ
    have hav : mAvailSet (seqToP x) r = seqAvail x.1 r := by
      rw [mAvailSet_eq_insert, seqAvail, mVacantSet_seqToP x r.1 (Nat.le_of_lt r.2)]
    by_cases hcl : seqHasCloser x.1 r
    · have hcl_p : pHasCloserAfter (seqToP x) r := (pHasCloserAfter_seqToP_iff x r).2 hcl
      obtain ⟨r₀, _, hr₀_eq, _, hp⟩ := pToSeqFun_succ_of_closer (seqToP x) r hcl_p
      rw [hp, hav, closerOpener_seqToP_eq x hcl hcl_p hr₀_eq, card_filter_lt_seqOpener x.2.1 hcl]
    · have hno_p : ¬ pHasCloserAfter (seqToP x) r := (pHasCloserAfter_seqToP_iff x r).not.2 hcl
      rw [pToSeqFun_succ_of_not_closer (seqToP x) r hno_p, hav, seqAvail,
        card_insert_of_notMem (not_mem_seqVacantAux_self x.1 r),
        seqAvail_card_eq x.2.1 r.1 (Nat.lt_succ_of_lt r.2)]
      exact (x.2.1.eq_prefixMax_add_one_of_isLRMax (Nat.succ_pos _) (not_not.1 hcl)).symm

/-- Equivalence `PSet (m + k) k ≃ SeqSet (m + 1) k` for nonnegative `m` and `k`. -/
def equivPSeqAux (m k : ℕ) : PSet (m + k) k ≃ SeqSet (m + 1) k where
  toFun := pToSeq; invFun := seqToP
  left_inv := by exact seqToP_pToSeq
  right_inv := by exact pToSeq_seqToP

end EquivalenceProofs

section MainResults

/-- Transport equivalence on `PSet` across equal vertex counts. -/
def pSetCast {n₁ n₂ k : ℕ} (h : n₁ = n₂) : PSet n₁ k ≃ PSet n₂ k := by
  subst h; exact Equiv.refl _

/-- Transport equivalence on `SeqSet` across equal sequence lengths. -/
def seqSetCast {n₁ n₂ k : ℕ} (h : n₁ = n₂) : SeqSet n₁ k ≃ SeqSet n₂ k := by
  subst h; exact Equiv.refl _

private theorem isEmpty_pSet_of_le {n k : ℕ} (hn : 1 ≤ n) (hle : n ≤ k) :
    IsEmpty (PSet (n + k - 1) k) :=
  ⟨fun M ↦ by have h2 := M.2.1.two_mul_card_arcs_le; rw [M.2.2.1] at h2; omega⟩

private theorem isEmpty_seqSet_of_le {n k : ℕ} (hle : n ≤ k) : IsEmpty (SeqSet n k) :=
  ⟨fun x ↦ Nat.not_lt.2 hle (SeqSet.k_lt_n x.2)⟩

/-- Explicit bijection between `PSet (n + k - 1) k` (partial matchings of `[n + k - 1]` with `k`
arcs avoiding 2-right crossings and 1-right nestings) and `SeqSet n k` (valid sequences of length
`n` with `n - k` left-to-right maxima) for `1 ≤ n`. -/
def equivPSeq (n k : ℕ) (hn : 1 ≤ n) : PSet (n + k - 1) k ≃ SeqSet n k :=
  if hkn : k < n then
    (pSetCast (by omega : n + k - 1 = (n - 1) + k)).trans
      ((equivPSeqAux (n - 1) k).trans (seqSetCast (Nat.sub_add_cancel hn)))
  else
    have hle : n ≤ k := Nat.le_of_not_lt hkn
    let _ : IsEmpty (PSet (n + k - 1) k) := by exact isEmpty_pSet_of_le hn hle
    let _ : IsEmpty (SeqSet n k) := by exact isEmpty_seqSet_of_le hle
    Equiv.equivOfIsEmpty (PSet (n + k - 1) k) (SeqSet n k)

/-- Equality of cardinalities `PCount (n + k - 1) k = SCount n k` for `1 ≤ n`. -/
theorem pCount_add_sub_one_eq_sCount (n k : ℕ) (hn : 1 ≤ n) :
    PCount (n + k - 1) k = SCount n k := by
  rw [pCount_def, sCount_def]; exact Fintype.card_congr (equivPSeq n k hn)

/-- Equality of cardinalities `PCount (n + k) k = SCount (n + 1) k`. -/
theorem pCount_add_eq_sCount (n k : ℕ) : PCount (n + k) k = SCount (n + 1) k := by
  have h := pCount_add_sub_one_eq_sCount (n + 1) k (Nat.succ_pos n)
  rwa [show n + 1 + k - 1 = n + k by omega] at h

/-- Worked example verification: the bijection maps `exampleM ∈ PSet 12 5` to the valid sequence
`01120210 ∈ SeqSet 8 5`. -/
theorem equivPSeq_exampleM :
    (equivPSeq 8 5 (by decide) exampleM).1 = ![0, 1, 1, 2, 0, 2, 1, 0] := by
  let exM : PSet (7 + 5) 5 := exampleM
  have heqv : (equivPSeq 8 5 (by decide) exampleM).1 = pToSeqFun exM := by
    simp [equivPSeq, pSetCast, seqSetCast, equivPSeqAux, pToSeq, exM]
  rw [heqv]
  let f : Fin 7 → Fin 12 := ![0, 1, 3, 4, 6, 8, 10]
  let exArcs : Finset (Fin 12 × Fin 12) := {(0, 5), (1, 2), (3, 11), (4, 9), (6, 7)}
  let exClosers : Finset (Fin 12) := {2, 5, 7, 9, 11}
  let exOpeners : Fin 7 → Fin 12 := ![0, 1, 0, 0, 6, 4, 3]
  have hf_im : Finset.univ.image f = pSetNonClosers exM := by
    ext v; rw [mem_pSetNonClosers_iff]; change _ ↔ ¬ IsCloser exampleM.1 v
    rw [isCloser_iff_mem_arcs, exampleM_arcs]; revert v; decide
  have hnc : ∀ r : Fin 7, nonCloserPos exM r = f r :=
    orderEmbOfFin_eq_of_strictMono _ _ (by intro a b; revert a b; decide) hf_im
  have harc_iff : ∀ u v : Fin 12, IsArc exM.1 u v ↔ (u, v) ∈ exArcs := fun u v ↦ by
    change IsArc exampleM.1 u v ↔ _; rw [← mem_arcs_iff (a := (u, v)), exampleM_arcs]
  have hcl_iff : ∀ v : Fin 12, IsCloser exM.1 v ↔ v ∈ exClosers := fun v ↦ by
    change IsCloser exampleM.1 v ↔ _; rw [← mem_closers_iff, exampleM_closers]
  have hp_cl : ∀ r : Fin 7, pHasCloserAfter exM r ↔
      ∃ h : (f r).1 + 1 < 12, (⟨(f r).1 + 1, h⟩ : Fin 12) ∈ exClosers := fun r ↦ by
    rw [pHasCloserAfter_iff]; simp only [hnc, hcl_iff]
  have hop_mem : ∀ r : Fin 7, ∀ h : (f r).1 + 1 < 12, (⟨(f r).1 + 1, h⟩ : Fin 12) ∈ exClosers →
      (exOpeners r, ⟨(f r).1 + 1, h⟩) ∈ exArcs := by decide
  have hm_avail : ∀ r : Fin 7, mAvailSet exM r =
      Finset.univ.filter fun s : Fin 7 ↦ s ≤ r ∧ ¬ ∃ c < f r, (f s, c) ∈ exArcs := fun r ↦ by
    ext s; simp only [mAvailSet, mem_filter, mem_univ, true_and, hnc, harc_iff]
  have hm_seq : ∀ r : Fin 7, pToSeqFun exM r.succ =
      if h : ∃ hlt : (f r).1 + 1 < 12, (⟨(f r).1 + 1, hlt⟩ : Fin 12) ∈ exClosers then
        ((Finset.univ.filter fun s : Fin 7 ↦ s ≤ r ∧
          ¬ ∃ c < f r, (f s, c) ∈ exArcs).filter fun s ↦ f s < exOpeners r).card
      else (Finset.univ.filter fun s : Fin 7 ↦ s ≤ r ∧ ¬ ∃ c < f r, (f s, c) ∈ exArcs).card := by
    intro r; rw [pToSeqFun, Fin.cases_succ]
    by_cases hcl : pHasCloserAfter exM r
    · obtain ⟨hlt, hmem⟩ := (hp_cl r).1 hcl
      have hcl_obj := ((pHasCloserAfter_iff _ r).1 hcl).2
      have heq_c : (⟨(nonCloserPos exM r).1 + 1, ((pHasCloserAfter_iff _ r).1 hcl).1⟩ : Fin 12) =
          ⟨(f r).1 + 1, hlt⟩ := Fin.ext (by simp [hnc r])
      have ho_eq : closerOpener exM hcl_obj = exOpeners r :=
        isArc_unique_left (isArc_closerOpener _ hcl_obj)
          ((harc_iff _ _).2 (heq_c ▸ hop_mem r hlt hmem))
      rw [dite_eq_left hcl, dite_eq_left ⟨hlt, hmem⟩]; dsimp only
      have ho' : closerOpener exM _ = exOpeners r := ho_eq
      rw [ho']; congr 1; ext s; simp only [mem_filter, hm_avail, hnc]
    · have hno' : ¬ ∃ hlt : (f r).1 + 1 < 12, (⟨(f r).1 + 1, hlt⟩ : Fin 12) ∈ exClosers :=
        fun h ↦ hcl ((hp_cl r).2 h)
      rw [dite_eq_right hcl, dite_eq_right hno', hm_avail]
  funext i; induction i using Fin.cases with
  | zero => exact pToSeqFun_zero exM
  | succ r => rw [hm_seq r]; fin_cases r <;> decide

open scoped MvPowerSeries.WithPiTopology in
/-- Bivariate generating function formula for the number $P(n + k - 1, k)$ of partial matchings of
`[n + k - 1]` with `k` arcs avoiding 2-right crossings and 1-right nestings, over
`MvPowerSeries (Fin 2) ℤ` (with `X 0` representing $x$ and `X 1` representing $y$). -/
theorem thm_P_gf :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (PCount (n + 1 + k - 1) k : ℤ) •
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (n + 1) *
          MvPowerSeries.X (1 : Fin 2) ^ k)) =
      ∑' m : ℕ, (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (m + 1) *
        (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ ((m + 1).choose 2) *
        ∏ j ∈ Finset.range (m + 1),
          MvPowerSeries.invOfUnit
            (1 - (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ j *
              (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2))) 1 := by
  rw [← thm_S_gf]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pCount_add_sub_one_eq_sCount (n + 1) k (Nat.succ_pos n)]

end MainResults

end Papers.arxiv_1110_0904
