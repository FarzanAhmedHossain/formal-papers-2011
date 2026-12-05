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
public import Papers.arxiv_1110_0904.SequenceBijection
import TauCeti.Order.Partition.Finpartition

/-!
# Bijection Between Restricted Partial Matchings and Right-Crossing-Avoiding Partitions

This module establishes the explicit bijection between the class $\mathcal{P}(n+k-1, k)$ of
partial matchings on $[n+k-1]$ with $k$ arcs avoiding 2-right crossings and 1-right nestings and
the class $\mathcal{CT}(n, k)$ of set partitions on $[n]$ with $k$ arcs avoiding 1-right crossings,
sending the number of neighbor alignments to the number of transient vertices.

## Main declarations

- **Arc-based partition reconstruction**: `eq_of_forall_isArc_iff`, `tailNext`, `Reaches`,
  `partitionOfNext`, `isArc_partitionOfNext_iff`.
- **Forward and inverse maps**: `collapse`, `forwardNext`, `forward`, `leftPos`, `rightPos`,
  `backwardNext`, `backward`, `forward_backward`, `backward_forward`.
- **Main bijection and enumeration corollaries**: `equivPCT`, `equivPCT_card_transients`,
  `pCount_add_sub_one_eq_ctCount`, `equivPCT_exampleM`, and `thm_CT_gf`.

## Source correspondence

- `main.tex` (`arXiv:1110.0904`):
  - Section 1: bivariate generating function for $CT(n, k)$.
  - Section 3: bijection between $\mathcal{P}(n+k-1, k)$ and $\mathcal{CT}(n, k)$ preserving
    neighbor alignments versus transients, and the worked example in Figure 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1110_0904

open Finset

section PartitionFromNext

/-- Equivalence between `IsArc π i j` and membership of `(i, j)` in `arcs π`. -/
theorem isArc_iff_mem_arcs {m : ℕ} {π : Finpartition (Finset.univ : Finset (Fin m))}
    {i j : Fin m} : IsArc π i j ↔ (i, j) ∈ arcs π :=
  (@mem_arcs_iff m π (i, j)).symm

/-- Two partitions of `Fin m` with identical arc relations are equal. -/
theorem eq_of_forall_isArc_iff {m : ℕ}
    {π₁ π₂ : Finpartition (Finset.univ : Finset (Fin m))}
    (h : ∀ i j : Fin m, IsArc π₁ i j ↔ IsArc π₂ i j) : π₁ = π₂ := by
  have hmem_le : ∀ {p₁ p₂ : Finpartition (Finset.univ : Finset (Fin m))},
      (∀ i j, IsArc p₁ i j ↔ IsArc p₂ i j) →
      ∀ (d : ℕ) (x y : Fin m), x ≤ y → y.val - x.val = d →
        y ∈ p₁.part x → y ∈ p₂.part x := by
    intro p₁ p₂ hp d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x y hxy _ hyx
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact p₂.mem_part (mem_univ x)
      · obtain ⟨z, hxz₁⟩ := hasOutgoing_iff_exists_gt.2 ⟨y, hyx, hlt⟩
        have hzy : z ≤ y := hxz₁.le_of_lt hyx hlt
        have hxz₂ : IsArc p₂ x z := (hp x z).1 hxz₁
        have hyz₁ : y ∈ p₁.part z := hxz₁.part_eq ▸ hyx
        have hd' : y.val - z.val < d := by
          have h1 : x.val < z.val := hxz₁.lt
          have h2 : z.val ≤ y.val := hzy
          omega
        exact hxz₂.part_eq ▸ ih (y.val - z.val) hd' z y hzy rfl hyz₁
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact ⟨hmem_le h (y.val - x.val) x y hxy rfl,
      hmem_le (fun i j ↦ (h i j).symm) (y.val - x.val) x y hxy rfl⟩
  · rw [Finpartition.mem_part_comm, Finpartition.mem_part_comm (a := x)]
    exact ⟨hmem_le h (x.val - y.val) y x hyx rfl,
      hmem_le (fun i j ↦ (h i j).symm) (x.val - y.val) y x hyx rfl⟩

/-- Follow a strictly increasing `next : Fin m → Option (Fin m)` pointer to its terminal sink. -/
def tailNext {m : ℕ} (next : Fin m → Option (Fin m))
    (h_lt : ∀ i j, next i = some j → i < j) (i : Fin m) : Fin m :=
  if h : (next i).isSome then
    let j := (next i).get h
    tailNext next h_lt j
  else i
termination_by m - i.val
decreasing_by
  exact Nat.sub_lt_sub_left (lt_trans (h_lt i j (Option.some_get h).symm) j.isLt)
    (h_lt i j (Option.some_get h).symm)

/-- At a terminal vertex (`next i = none`), `tailNext` returns `i`. -/
theorem tailNext_eq_self_of_none {m : ℕ} {next : Fin m → Option (Fin m)}
    {h_lt : ∀ i j, next i = some j → i < j} {i : Fin m} (h : next i = none) :
    tailNext next h_lt i = i := by
  conv_lhs => unfold tailNext
  simp [h]

/-- Along an edge `next i = some j`, `tailNext` is invariant. -/
theorem tailNext_eq_of_some {m : ℕ} {next : Fin m → Option (Fin m)}
    {h_lt : ∀ i j, next i = some j → i < j} {i j : Fin m} (h : next i = some j) :
    tailNext next h_lt i = tailNext next h_lt j := by
  conv_lhs => unfold tailNext
  simp [h]

/-- Every vertex is at most its terminal sink under `tailNext`. -/
theorem le_tailNext {m : ℕ} {next : Fin m → Option (Fin m)}
    (h_lt : ∀ i j, next i = some j → i < j) (i : Fin m) :
    i ≤ tailNext next h_lt i := by
  have aux : ∀ d (x : Fin m), m - x.val = d → x ≤ tailNext next h_lt x := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x _
      cases hnx : next x with
      | none => rw [tailNext_eq_self_of_none hnx]
      | some j =>
        rw [tailNext_eq_of_some hnx]
        have hij : x.val < j.val := h_lt x j hnx
        have hj : j.val < m := j.isLt
        exact le_trans (h_lt x j hnx).le (ih (m - j.val) (by omega) j rfl)
  exact aux (m - i.val) i rfl

/-- Reachability along `next` in zero or more forward steps. -/
inductive Reaches {m : ℕ} (next : Fin m → Option (Fin m)) : Fin m → Fin m → Prop
  | refl (x : Fin m) : Reaches next x x
  | step {x y z : Fin m} (hxy : next x = some y) (hyz : Reaches next y z) :
      Reaches next x z

/-- Reachability along a strictly increasing `next` implies `x ≤ y`. -/
theorem Reaches.le {m : ℕ} {next : Fin m → Option (Fin m)}
    (h_lt : ∀ i j, next i = some j → i < j) {x y : Fin m} (h : Reaches next x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | step hxy _ ih => exact le_trans (h_lt _ _ hxy).le ih

/-- Every vertex reaches its terminal sink `tailNext next h_lt x`. -/
theorem Reaches.tailNext {m : ℕ} {next : Fin m → Option (Fin m)}
    (h_lt : ∀ i j, next i = some j → i < j) (x : Fin m) :
    Reaches next x (tailNext next h_lt x) := by
  have aux : ∀ d (i : Fin m), m - i.val = d →
      Reaches next i (_root_.Papers.arxiv_1110_0904.tailNext next h_lt i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i _
      cases hni : next i with
      | none =>
        rw [tailNext_eq_self_of_none hni]
        exact Reaches.refl i
      | some j =>
        rw [tailNext_eq_of_some hni]
        have hij : i.val < j.val := h_lt i j hni
        have hj : j.val < m := j.isLt
        exact Reaches.step hni (ih (m - j.val) (by omega) j rfl)
  exact aux (m - x.val) x rfl

private theorem reaches_eq_or_exists_pred {m : ℕ} {next : Fin m → Option (Fin m)}
    {x z : Fin m} (h : Reaches next x z) (hne : x ≠ z) :
    ∃ w : Fin m, Reaches next x w ∧ next w = some z := by
  induction h with
  | refl => exact absurd rfl hne
  | @step x y z hxy _ ih =>
    by_cases hy : y = z
    · exact hy ▸ ⟨x, Reaches.refl x, hxy⟩
    · obtain ⟨w, hyw, hwz⟩ := ih hy
      exact ⟨w, Reaches.step hxy hyw, hwz⟩

/-- When `next` is injective on targets and strictly increasing, any two vertices reaching the
same sink are comparable under `Reaches`. -/
theorem Reaches.linear {m : ℕ} {next : Fin m → Option (Fin m)}
    (h_lt : ∀ i j, next i = some j → i < j)
    (h_inj : ∀ i₁ i₂ j, next i₁ = some j → next i₂ = some j → i₁ = i₂)
    {x y s : Fin m} (hx : Reaches next x s) (hy : Reaches next y s) :
    Reaches next x y ∨ Reaches next y x := by
  have aux : ∀ d (a b : Fin m), (m - a.val) + (m - b.val) = d →
      Reaches next a s → Reaches next b s → Reaches next a b ∨ Reaches next b a := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro a b _ ha hb
      rcases lt_trichotomy a b with hab | rfl | hba
      · left
        have has_ne : a ≠ s := fun heq ↦ not_lt_of_ge (heq ▸ hb.le h_lt) hab
        cases ha with
        | refl => exact absurd rfl has_ne
        | @step _ a' _ haa' ha's =>
          have hlt : a.val < a'.val := h_lt a a' haa'
          have ha' : a'.val < m := a'.isLt
          rcases ih ((m - a'.val) + (m - b.val)) (by omega) a' b rfl ha's hb with h1 | h2
          · exact Reaches.step haa' h1
          · by_cases hba' : b = a'
            · exact hba' ▸ Reaches.step haa' (Reaches.refl a')
            · obtain ⟨w, hbw, hwa'⟩ := reaches_eq_or_exists_pred h2 hba'
              exact absurd ((h_inj w a a' hwa' haa' ▸ hbw).le h_lt) (not_le_of_gt hab)
      · exact Or.inl (Reaches.refl a)
      · right
        have hbs_ne : b ≠ s := fun heq ↦ not_lt_of_ge (heq ▸ ha.le h_lt) hba
        cases hb with
        | refl => exact absurd rfl hbs_ne
        | @step _ b' _ hbb' hb's =>
          have hlt : b.val < b'.val := h_lt b b' hbb'
          have hb' : b'.val < m := b'.isLt
          rcases ih ((m - a.val) + (m - b'.val)) (by omega) a b' rfl ha hb's with h1 | h2
          · by_cases hab' : a = b'
            · exact hab' ▸ Reaches.step hbb' (Reaches.refl b')
            · obtain ⟨w, haw, hwb'⟩ := reaches_eq_or_exists_pred h1 hab'
              exact absurd ((h_inj w b b' hwb' hbb' ▸ haw).le h_lt) (not_le_of_gt hba)
          · exact Reaches.step hbb' h2
  exact aux ((m - x.val) + (m - y.val)) x y rfl hx hy

/-- Construct the partition of `Fin m` whose blocks are the fibers of `tailNext`. -/
def partitionOfNext {m : ℕ} (next : Fin m → Option (Fin m))
    (h_lt : ∀ i j, next i = some j → i < j) :
    Finpartition (Finset.univ : Finset (Fin m)) :=
  ofBlockId (fun i ↦ (tailNext next h_lt i).val)

/-- Under `h_lt` and `h_inj`, the arcs of `partitionOfNext next h_lt` are exactly the pairs
`(i, j)` with `next i = some j`. -/
theorem isArc_partitionOfNext_iff {m : ℕ} {next : Fin m → Option (Fin m)}
    (h_lt : ∀ i j, next i = some j → i < j)
    (h_inj : ∀ i₁ i₂ j, next i₁ = some j → next i₂ = some j → i₁ = i₂)
    {i j : Fin m} :
    IsArc (partitionOfNext next h_lt) i j ↔ next i = some j := by
  have fwd : ∀ a b, next a = some b → IsArc (partitionOfNext next h_lt) a b := by
    intro a b hab
    rw [partitionOfNext, isArc_ofBlockId_iff]
    refine ⟨h_lt a b hab, congrArg Fin.val (tailNext_eq_of_some hab), fun x htx hax ↦ ?_⟩
    have htx' : tailNext next h_lt a = tailNext next h_lt x := Fin.ext htx
    have hra : Reaches next a (tailNext next h_lt a) := Reaches.tailNext h_lt a
    have hrx : Reaches next x (tailNext next h_lt a) := htx' ▸ Reaches.tailNext h_lt x
    have hax_reach : Reaches next a x := by
      rcases Reaches.linear h_lt h_inj hra hrx with h | h
      · exact h
      · exact absurd (h.le h_lt) (not_le_of_gt hax)
    cases hax_reach with
    | refl => exact absurd hax (lt_irrefl a)
    | @step _ z _ haz hzx =>
      exact ((Option.some.inj (haz.symm.trans hab)) ▸ hzx).le h_lt
  refine ⟨fun hij ↦ ?_, fwd i j⟩
  have hinfo := isArc_ofBlockId_iff.1 hij
  cases hni : next i with
  | none =>
    have h1 : tailNext next h_lt i = i := tailNext_eq_self_of_none hni
    have h2 : tailNext next h_lt j = tailNext next h_lt i := (Fin.ext hinfo.2.1).symm
    exact absurd hinfo.1 (not_lt_of_ge ((le_tailNext h_lt j).trans (by rw [h2, h1])))
  | some j' =>
    have heq : j = j' := isArc_unique_right hij (fwd i j' hni)
    exact congrArg some heq.symm

end PartitionFromNext

section ForwardConstruction

variable {n k : ℕ}

/-- The last closer of a partial matching `M : PSet (n + k - 1) k` with `k ≥ 1`. -/
def lastCloser (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : Fin (n + k - 1) :=
  (closers M.1).max' (Finset.card_pos.1 (by
    rw [M.2.1.card_closers_eq_card_arcs, M.2.2.1]; exact hk))

/-- `lastCloser hk M` belongs to `closers M.1`. -/
theorem lastCloser_mem (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    lastCloser hk M ∈ closers M.1 :=
  Finset.max'_mem _ _

/-- Every closer of `M.1` is at most `lastCloser hk M`. -/
theorem le_lastCloser (hk : 1 ≤ k) (M : PSet (n + k - 1) k) {c : Fin (n + k - 1)}
    (hc : c ∈ closers M.1) : c ≤ lastCloser hk M :=
  Finset.le_max' _ c hc

/-- The finset of all non-last closers of `M : PSet (n + k - 1) k`. -/
def nonLastClosers (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : Finset (Fin (n + k - 1)) :=
  (closers M.1).erase (lastCloser hk M)

/-- Membership characterization for `nonLastClosers`. -/
theorem mem_nonLastClosers_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {c : Fin (n + k - 1)} :
    c ∈ nonLastClosers hk M ↔ c ∈ closers M.1 ∧ c ≠ lastCloser hk M := by
  simp [nonLastClosers, and_comm]

/-- Every non-last closer `c` satisfies `c.val + 1 < n + k - 1`. -/
theorem succ_lt_of_mem_nonLastClosers {hk : 1 ≤ k} {M : PSet (n + k - 1) k}
    {c : Fin (n + k - 1)} (hc : c ∈ nonLastClosers hk M) : c.val + 1 < n + k - 1 := by
  rw [mem_nonLastClosers_iff] at hc
  have hlt_fin : c < lastCloser hk M := lt_of_le_of_ne (le_lastCloser hk M hc.1) hc.2
  have hlt : c.val < (lastCloser hk M).val := hlt_fin
  have hmax : (lastCloser hk M).val < n + k - 1 := (lastCloser hk M).isLt
  omega

/-- There are `k - 1` non-last closers. -/
theorem card_nonLastClosers (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    (nonLastClosers hk M).card = k - 1 := by
  rw [nonLastClosers, Finset.card_erase_of_mem (lastCloser_mem hk M),
    M.2.1.card_closers_eq_card_arcs, M.2.2.1]

/-- The `k - 1` vertices deleted from `M`: immediate successors of non-last closers. -/
def deleted (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : Finset (Fin (n + k - 1)) :=
  (Finset.univ : Finset (Fin (n + k - 1))).filter fun v ↦
    ∃ h : 0 < v.val, (⟨v.val - 1, by omega⟩ : Fin (n + k - 1)) ∈ nonLastClosers hk M

/-- Membership characterization for `deleted`. -/
theorem mem_deleted_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {v : Fin (n + k - 1)} :
    v ∈ deleted hk M ↔
      ∃ h : 0 < v.val, (⟨v.val - 1, by omega⟩ : Fin (n + k - 1)) ∈ nonLastClosers hk M := by
  simp [deleted]

/-- If `c` is a non-last closer, its successor `c + 1` belongs to `deleted`. -/
theorem succ_mem_deleted_of_mem_nonLastClosers {hk : 1 ≤ k} {M : PSet (n + k - 1) k}
    {c : Fin (n + k - 1)} (hc : c ∈ nonLastClosers hk M) :
    (⟨c.val + 1, succ_lt_of_mem_nonLastClosers hc⟩ : Fin (n + k - 1)) ∈ deleted hk M := by
  rw [mem_deleted_iff]
  exact ⟨Nat.succ_pos c.val, by convert hc using 1; ext; simp⟩

/-- The deleted set has cardinality `k - 1`. -/
theorem card_deleted (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : (deleted hk M).card = k - 1 := by
  rw [← card_nonLastClosers hk M]
  symm
  refine Finset.card_bij
    (fun c hc ↦ (⟨c.val + 1, succ_lt_of_mem_nonLastClosers hc⟩ : Fin (n + k - 1)))
    (fun c hc ↦ succ_mem_deleted_of_mem_nonLastClosers hc)
    (fun _ _ _ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)) ?_
  intro v hv
  obtain ⟨_, hc⟩ := mem_deleted_iff.1 hv
  exact ⟨⟨v.val - 1, by omega⟩, hc, Fin.ext (by simp; omega)⟩

/-- The `n` kept vertices of `M` remaining after deletion. -/
def kept (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : Finset (Fin (n + k - 1)) :=
  Finset.univ \ deleted hk M

/-- Membership characterization for `kept`. -/
theorem mem_kept_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {v : Fin (n + k - 1)} :
    v ∈ kept hk M ↔ v ∉ deleted hk M := by
  simp [kept]

/-- Every closer of `M.1` belongs to `kept`. -/
theorem closer_mem_kept {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {c : Fin (n + k - 1)}
    (hc : c ∈ closers M.1) : c ∈ kept hk M := by
  rw [mem_kept_iff, mem_deleted_iff]
  rintro ⟨_, hc'⟩
  rw [mem_nonLastClosers_iff, mem_closers_iff] at hc'
  have hc_lt : c.val - 1 + 1 < n + k - 1 := by omega
  have hsucc := M.not_isCloser_succ_of_isCloser hc_lt hc'.1
  have heq : (⟨c.val - 1 + 1, hc_lt⟩ : Fin (n + k - 1)) = c := Fin.ext (by simp; omega)
  rw [heq] at hsucc
  exact hsucc (mem_closers_iff.1 hc)

/-- There are exactly `n` kept vertices. -/
theorem card_kept (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : (kept hk M).card = n := by
  rw [kept, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_deleted hk M]
  omega

/-- The increasing order isomorphism from `Fin n` onto `kept hk M`. -/
def keptIso (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    Fin n ≃o {x : Fin (n + k - 1) // x ∈ kept hk M} :=
  (kept hk M).orderIsoOfFin (card_kept hk M)

/-- Collapse every vertex of `Fin (n + k - 1)` to its representative index in `Fin n`, merging
each deleted vertex `c + 1` with its preceding closer `c`. -/
def collapse (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (u : Fin (n + k - 1)) : Fin n :=
  if hu : u ∈ kept hk M then
    (keptIso hk M).symm ⟨u, hu⟩
  else
    let c : Fin (n + k - 1) := ⟨u.val - 1, by omega⟩
    have hc : c ∈ kept hk M := by
      have hdel : u ∈ deleted hk M := by rw [mem_kept_iff, not_not] at hu; exact hu
      obtain ⟨_, hnl⟩ := mem_deleted_iff.1 hdel
      exact closer_mem_kept (mem_nonLastClosers_iff.1 hnl).1
    (keptIso hk M).symm ⟨c, hc⟩

/-- On a kept vertex `u`, `collapse` is the inverse of `keptIso`. -/
theorem collapse_of_mem_kept {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {u : Fin (n + k - 1)}
    (hu : u ∈ kept hk M) :
    collapse hk M u = (keptIso hk M).symm ⟨u, hu⟩ := by
  unfold collapse
  simp [hu]

/-- `collapse` is a left inverse to `keptIso`. -/
@[simp]
theorem collapse_keptIso {hk : 1 ≤ k} {M : PSet (n + k - 1) k} (v : Fin n) :
    collapse hk M (keptIso hk M v).1 = v := by
  rw [collapse_of_mem_kept (keptIso hk M v).2]
  simp

/-- On a deleted vertex `c + 1`, `collapse` agrees with `collapse c`. -/
theorem collapse_of_mem_deleted {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {u : Fin (n + k - 1)}
    (hu : u ∈ deleted hk M) :
    collapse hk M u =
      collapse hk M ⟨u.val - 1, by omega⟩ := by
  have hnot : u ∉ kept hk M := fun h ↦ (mem_kept_iff.1 h) hu
  obtain ⟨_, hnl⟩ := mem_deleted_iff.1 hu
  have hc : (⟨u.val - 1, by omega⟩ : Fin (n + k - 1)) ∈ kept hk M :=
    closer_mem_kept (mem_nonLastClosers_iff.1 hnl).1
  unfold collapse
  rw [dite_eq_right (fun h ↦ absurd h hnot)]
  exact (collapse_of_mem_kept hc).symm

/-- `collapse` is monotone (`u ≤ v → collapse M u ≤ collapse M v`). -/
theorem collapse_monotone (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    Monotone (collapse hk M) := by
  intro u v huv
  let rep : Fin (n + k - 1) → {x : Fin (n + k - 1) // x ∈ kept hk M} := fun x ↦
    if hx : x ∈ kept hk M then ⟨x, hx⟩
    else
      ⟨⟨x.val - 1, by omega⟩, by
        have hdel : x ∈ deleted hk M := by rw [mem_kept_iff, not_not] at hx; exact hx
        exact closer_mem_kept (mem_nonLastClosers_iff.1 (mem_deleted_iff.1 hdel).2).1⟩
  have hcol : ∀ x, collapse hk M x = (keptIso hk M).symm (rep x) := fun x ↦ by
    dsimp only [rep]
    split_ifs with hx
    · exact collapse_of_mem_kept hx
    · have hdel : x ∈ deleted hk M := by rw [mem_kept_iff, not_not] at hx; exact hx
      have hc := closer_mem_kept (hk := hk) (mem_nonLastClosers_iff.1 (mem_deleted_iff.1 hdel).2).1
      rw [collapse_of_mem_deleted hdel, collapse_of_mem_kept hc]
  have hrep_le : ∀ x, (rep x).1 ≤ x := fun x ↦ by
    dsimp only [rep]
    split_ifs with hx
    · exact le_rfl
    · exact Fin.le_def.2 (Nat.sub_le x.val 1)
  rw [hcol u, hcol v, (keptIso hk M).symm.le_iff_le, Subtype.mk_le_mk]
  change (rep u).1 ≤ (rep v).1
  conv_rhs => dsimp only [rep]
  split_ifs with hv
  · exact le_trans (hrep_le u) huv
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · conv_lhs => dsimp only [rep]
      rw [dite_eq_right (fun h ↦ absurd h hv)]
    · have huv_val : u.val < v.val := hlt
      exact le_trans (hrep_le u) (Fin.le_def.2 (by dsimp; omega))

/-- Exact characterization of the fiber `{x | collapse hk M x = v}`. -/
theorem collapse_eq_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {x : Fin (n + k - 1)}
    {v : Fin n} :
    collapse hk M x = v ↔
      x = (keptIso hk M v).1 ∨
        ((keptIso hk M v).1 ∈ nonLastClosers hk M ∧ x.val = (keptIso hk M v).1.val + 1) := by
  constructor
  · intro hcol
    by_cases hx : x ∈ kept hk M
    · left
      rw [collapse_of_mem_kept hx] at hcol
      simpa using congrArg (fun t ↦ (keptIso hk M t).1) hcol
    · right
      have hdel : x ∈ deleted hk M := by rw [mem_kept_iff, not_not] at hx; exact hx
      obtain ⟨hpos, hnl⟩ := mem_deleted_iff.1 hdel
      have hc : (⟨x.val - 1, by omega⟩ : Fin (n + k - 1)) ∈ kept hk M :=
        closer_mem_kept (mem_nonLastClosers_iff.1 hnl).1
      rw [collapse_of_mem_deleted hdel, collapse_of_mem_kept hc] at hcol
      have heq := congrArg (fun t ↦ (keptIso hk M t).1) hcol
      simp only [OrderIso.apply_symm_apply] at heq
      rw [← heq]
      exact ⟨hnl, by dsimp; omega⟩
  · rintro (rfl | ⟨hnl, hx⟩)
    · exact collapse_keptIso v
    · have hx_lt : (keptIso hk M v).1.val + 1 < n + k - 1 := succ_lt_of_mem_nonLastClosers hnl
      have hx_eq : x = ⟨(keptIso hk M v).1.val + 1, hx_lt⟩ := Fin.ext hx
      rw [hx_eq, collapse_of_mem_deleted (succ_mem_deleted_of_mem_nonLastClosers hnl)]
      have hpred : (⟨(⟨(keptIso hk M v).1.val + 1, hx_lt⟩ : Fin (n + k - 1)).val - 1,
          by omega⟩ : Fin (n + k - 1)) = (keptIso hk M v).1 := Fin.ext (by simp)
      rw [hpred]
      exact collapse_keptIso v

/-- Every arc of `M` maps under `collapse` to a strictly increasing pair in `Fin n`. -/
theorem collapse_lt_of_isArc {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {a b : Fin (n + k - 1)}
    (hab : IsArc M.1 a b) : collapse hk M a < collapse hk M b := by
  have hb_kept : b ∈ kept hk M :=
    closer_mem_kept (mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a, hab⟩))
  by_cases ha_kept : a ∈ kept hk M
  · rw [collapse_of_mem_kept ha_kept, collapse_of_mem_kept hb_kept,
      (keptIso hk M).symm.lt_iff_lt, Subtype.mk_lt_mk]
    exact hab.lt
  · have ha_del : a ∈ deleted hk M := by rw [mem_kept_iff, not_not] at ha_kept; exact ha_kept
    obtain ⟨hpos, hnl⟩ := mem_deleted_iff.1 ha_del
    have hc_kept : (⟨a.val - 1, by omega⟩ : Fin (n + k - 1)) ∈ kept hk M :=
      closer_mem_kept (mem_nonLastClosers_iff.1 hnl).1
    rw [collapse_of_mem_deleted ha_del, collapse_of_mem_kept hc_kept,
      collapse_of_mem_kept hb_kept, (keptIso hk M).symm.lt_iff_lt, Subtype.mk_lt_mk]
    have h1 : a.val - 1 < a.val := by omega
    have h2 : a.val < b.val := hab.lt
    exact Fin.lt_def.2 (lt_trans h1 h2)

/-- `collapse` is injective on `closers M.1`. -/
theorem collapse_inj_on_closers {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {b₁ b₂ : Fin (n + k - 1)}
    (hb₁ : b₁ ∈ closers M.1) (hb₂ : b₂ ∈ closers M.1)
    (heq : collapse hk M b₁ = collapse hk M b₂) : b₁ = b₂ := by
  rw [collapse_of_mem_kept (closer_mem_kept hb₁),
    collapse_of_mem_kept (closer_mem_kept hb₂)] at heq
  exact congrArg Subtype.val ((keptIso hk M).symm.injective heq)

/-- The outgoing arc target map on `Fin n` induced by `collapse`. -/
def forwardNext (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) : Option (Fin n) :=
  let x₀ : Fin (n + k - 1) := (keptIso hk M v).1
  match partnerRight M.1 x₀ with
  | some b => some (collapse hk M b)
  | none =>
    if h : x₀ ∈ nonLastClosers hk M then
      let x₁ : Fin (n + k - 1) := ⟨x₀.val + 1, succ_lt_of_mem_nonLastClosers h⟩
      match partnerRight M.1 x₁ with
      | some b => some (collapse hk M b)
      | none => none
    else none

/-- Exact characterization of `forwardNext hk M v = some w`. -/
theorem forwardNext_eq_some_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {v w : Fin n} :
    forwardNext hk M v = some w ↔
      ∃ a b : Fin (n + k - 1),
        IsArc M.1 a b ∧ collapse hk M a = v ∧ collapse hk M b = w := by
  set x₀ : Fin (n + k - 1) := (keptIso hk M v).1
  constructor
  · intro hfn
    unfold forwardNext at hfn
    dsimp only at hfn
    cases hpr0 : partnerRight M.1 x₀ with
    | some b =>
      rw [hpr0] at hfn
      simp only [Option.some.injEq] at hfn
      exact ⟨x₀, b, partnerRight_eq_some_iff.1 hpr0, collapse_keptIso v, hfn⟩
    | none =>
      rw [hpr0] at hfn
      dsimp only at hfn
      split_ifs at hfn with hnl
      cases hpr1 : partnerRight M.1 ⟨x₀.val + 1, succ_lt_of_mem_nonLastClosers hnl⟩ with
      | some b =>
        rw [hpr1] at hfn
        simp only [Option.some.injEq] at hfn
        exact ⟨⟨x₀.val + 1, succ_lt_of_mem_nonLastClosers hnl⟩, b,
          partnerRight_eq_some_iff.1 hpr1, collapse_eq_iff.2 (Or.inr ⟨hnl, rfl⟩), hfn⟩
      | none => rw [hpr1] at hfn; cases hfn
  · rintro ⟨a, b, hab, rfl, rfl⟩
    have ha := collapse_eq_iff.1 (rfl : collapse hk M a = collapse hk M a)
    unfold forwardNext
    dsimp only
    rcases ha with ha0 | ⟨hnl, ha1⟩
    · rw [partnerRight_eq_some_iff.2 (ha0 ▸ hab)]
    · have hcl : IsCloser M.1 x₀ := mem_closers_iff.1 (mem_nonLastClosers_iff.1 hnl).1
      rw [partnerRight_eq_none_iff.2 hcl.2]
      dsimp only
      rw [dite_eq_left hnl]
      have ha_eq : a = ⟨x₀.val + 1, succ_lt_of_mem_nonLastClosers hnl⟩ := Fin.ext ha1
      rw [partnerRight_eq_some_iff.2 (ha_eq ▸ hab)]

/-- Every edge of `forwardNext` is strictly increasing. -/
theorem forwardNext_lt {hk : 1 ≤ k} {M : PSet (n + k - 1) k} (v w : Fin n)
    (h : forwardNext hk M v = some w) : v < w := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := forwardNext_eq_some_iff.1 h
  exact collapse_lt_of_isArc hab

/-- `forwardNext` is injective on targets. -/
theorem forwardNext_inj {hk : 1 ≤ k} {M : PSet (n + k - 1) k} (v₁ v₂ w : Fin n)
    (h₁ : forwardNext hk M v₁ = some w) (h₂ : forwardNext hk M v₂ = some w) : v₁ = v₂ := by
  obtain ⟨a₁, b₁, hab₁, rfl, hw₁⟩ := forwardNext_eq_some_iff.1 h₁
  obtain ⟨a₂, b₂, hab₂, rfl, hw₂⟩ := forwardNext_eq_some_iff.1 h₂
  have hb₁ : b₁ ∈ closers M.1 := mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a₁, hab₁⟩)
  have hb₂ : b₂ ∈ closers M.1 := mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a₂, hab₂⟩)
  have hbeq : b₁ = b₂ := collapse_inj_on_closers hb₁ hb₂ (hw₁.trans hw₂.symm)
  rw [isArc_unique_left hab₁ (hbeq ▸ hab₂)]

/-- The underlying partition on `Fin n` constructed from `M : PSet (n + k - 1) k`. -/
def forwardPart (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  partitionOfNext (forwardNext hk M) (forwardNext_lt (hk := hk))

/-- Characterization of arcs in `forwardPart hk M`. -/
theorem isArc_forwardPart_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {v w : Fin n} :
    IsArc (forwardPart hk M) v w ↔
      ∃ a b : Fin (n + k - 1),
        IsArc M.1 a b ∧ collapse hk M a = v ∧ collapse hk M b = w :=
  (isArc_partitionOfNext_iff (forwardNext_lt (hk := hk)) (forwardNext_inj (hk := hk))).trans
    forwardNext_eq_some_iff

/-- `forwardPart hk M` has `k` arcs. -/
theorem card_arcs_forwardPart (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    (arcs (forwardPart hk M)).card = k := by
  refine Eq.trans ?_ M.2.2.1
  symm
  refine Finset.card_bij (fun p _ ↦ (collapse hk M p.1, collapse hk M p.2))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) ?_
  · exact mem_arcs_iff.2 (isArc_forwardPart_iff.2 ⟨p.1, p.2, mem_arcs_iff.1 hp, rfl, rfl⟩)
  · rw [mem_arcs_iff] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := collapse_inj_on_closers
      (mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨p₁.1, hp₁⟩))
      (mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨p₂.1, hp₂⟩))
      (congrArg Prod.snd heq)
    exact Prod.ext (isArc_unique_left hp₁ (h2 ▸ hp₂)) h2
  · intro q hq
    obtain ⟨a, b, hab, ha, hb⟩ := isArc_forwardPart_iff.1 (mem_arcs_iff.1 hq)
    exact ⟨(a, b), mem_arcs_iff.2 hab, Prod.ext ha hb⟩

/-- `forwardPart hk M` avoids 1-right crossings. -/
theorem avoidingRightCrossings_forwardPart (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    AvoidingRightCrossings 1 (forwardPart hk M) := by
  intro q₁ hq₁ q₂ hq₂ hrc
  rw [mem_arcs_iff, isArc_forwardPart_iff] at hq₁ hq₂
  rw [isRightCrossing_one_iff, isCrossing_iff] at hrc
  obtain ⟨⟨hq11, hq12, hq22⟩, hstep⟩ := hrc
  obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := hq₁
  obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := hq₂
  have ha_lt : a₁ < a₂ := by
    by_contra hle
    have h1 := collapse_monotone hk M (not_lt.1 hle)
    rw [ha₁, ha₂] at h1
    exact absurd hq11 (not_lt_of_ge h1)
  have ha2_lt_b1 : a₂ < b₁ := by
    by_contra hle
    have h1 := collapse_monotone hk M (not_lt.1 hle)
    rw [hb₁, ha₂] at h1
    exact absurd hq12 (not_lt_of_ge h1)
  have hb1_closer : b₁ ∈ closers M.1 :=
    mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a₁, hab₁⟩)
  have hb2_closer : b₂ ∈ closers M.1 :=
    mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a₂, hab₂⟩)
  have hb1_iso : b₁ = (keptIso hk M q₁.2).1 := by
    rw [← hb₁, collapse_of_mem_kept (closer_mem_kept hb1_closer)]; simp
  have hb2_iso : b₂ = (keptIso hk M q₂.2).1 := by
    rw [← hb₂, collapse_of_mem_kept (closer_mem_kept hb2_closer)]; simp
  have hb_lt : b₁ < b₂ := hb1_iso ▸ hb2_iso ▸ (keptIso hk M).strictMono hq22
  have hb_dist : b₂.val ≤ b₁.val + 2 := by
    by_contra hgt
    have h3 : b₁.val + 2 < b₂.val := by omega
    let z : Fin (n + k - 1) := ⟨b₁.val + 2, by have := b₂.isLt; omega⟩
    have hb1z : b₁ < z := Fin.lt_def.2 (by dsimp [z]; omega)
    have hzb2 : z < b₂ := Fin.lt_def.2 (by dsimp [z]; omega)
    by_cases hz_kept : z ∈ kept hk M
    · let w : Fin n := (keptIso hk M).symm ⟨z, hz_kept⟩
      have h1w : q₁.2 < w := (keptIso hk M).strictMono.lt_iff_lt.1 (by
        have hlt1 : keptIso hk M q₁.2 < ⟨z, hz_kept⟩ := Subtype.mk_lt_mk.2 (hb1_iso ▸ hb1z)
        simpa [w] using hlt1)
      have hw2 : w < q₂.2 := (keptIso hk M).strictMono.lt_iff_lt.1 (by
        have hlt2 : ⟨z, hz_kept⟩ < keptIso hk M q₂.2 := Subtype.mk_lt_mk.2 (hb2_iso ▸ hzb2)
        simpa [w] using hlt2)
      have h1v : q₁.2.val < w.val := h1w
      have h2v : w.val < q₂.2.val := hw2
      omega
    · have hz_del : z ∈ deleted hk M := by rw [mem_kept_iff, not_not] at hz_kept; exact hz_kept
      have hz' := mem_deleted_iff.1 hz_del
      have hzpred_eq : (⟨z.val - 1, by omega⟩ : Fin (n + k - 1)) =
          ⟨b₁.val + 1, by have := b₂.isLt; omega⟩ := Fin.ext (by dsimp [z])
      have hb1_succ_closer : IsCloser M.1 ⟨b₁.val + 1, by have := b₂.isLt; omega⟩ :=
        mem_closers_iff.1 (mem_nonLastClosers_iff.1 (hzpred_eq ▸ hz'.2)).1
      exact M.not_isCloser_succ_of_isCloser (by have := b₂.isLt; omega)
        (mem_closers_iff.1 hb1_closer) hb1_succ_closer
  exact M.2.2.2.1 (a₁, b₁) (mem_arcs_iff.2 hab₁) (a₂, b₂) (mem_arcs_iff.2 hab₂)
    (isRightCrossing_iff.2 ⟨ha_lt, ha2_lt_b1, hb_lt, hb_dist⟩)

/-- The forward map from `PSet (n + k - 1) k` to `CTSet n k` (for `1 ≤ k`). -/
def forward (hk : 1 ≤ k) (M : PSet (n + k - 1) k) : CTSet n k :=
  ⟨forwardPart hk M, card_arcs_forwardPart hk M, avoidingRightCrossings_forwardPart hk M⟩

/-- Characterization of transients in `forward hk M` as closers `c` of `M` whose successor
`c + 1` is an opener of `M`. -/
theorem isTransient_forward_iff {hk : 1 ≤ k} {M : PSet (n + k - 1) k} {v : Fin n} :
    IsTransient (forward hk M).1 v ↔
      IsCloser M.1 (keptIso hk M v).1 ∧
        ∃ h : (keptIso hk M v).1.val + 1 < n + k - 1,
          IsOpener M.1 ⟨(keptIso hk M v).1.val + 1, h⟩ := by
  set x₀ : Fin (n + k - 1) := (keptIso hk M v).1
  constructor
  · rintro ⟨⟨u, huv⟩, ⟨w, hvw⟩⟩
    obtain ⟨a₁, b₁, hab₁, _, hb₁⟩ := isArc_forwardPart_iff.1 huv
    obtain ⟨a₂, b₂, hab₂, ha₂, _⟩ := isArc_forwardPart_iff.1 hvw
    have hb1_closer : b₁ ∈ closers M.1 :=
      mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a₁, hab₁⟩)
    have hb1_eq : b₁ = x₀ := by
      dsimp only [x₀]
      rw [← hb₁, collapse_of_mem_kept (closer_mem_kept hb1_closer)]
      simp
    have hx₀_closer : IsCloser M.1 x₀ := hb1_eq ▸ mem_closers_iff.1 hb1_closer
    rcases collapse_eq_iff.1 ha₂ with ha2_eq | ⟨hnl, ha2_val⟩
    · dsimp only [x₀] at hx₀_closer
      exact absurd ⟨b₂, ha2_eq ▸ hab₂⟩ hx₀_closer.2
    · refine ⟨hx₀_closer, succ_lt_of_mem_nonLastClosers hnl, ?_⟩
      have ha2_eq : ⟨x₀.val + 1, succ_lt_of_mem_nonLastClosers hnl⟩ = a₂ := Fin.ext ha2_val.symm
      exact M.2.1.isOpener_iff_hasOutgoing.2 ⟨b₂, ha2_eq ▸ hab₂⟩
  · rintro ⟨hx₀_closer, hlt, hx₁_opener⟩
    obtain ⟨a₁, ha₁⟩ := hx₀_closer.1
    obtain ⟨b₂, hb₂⟩ := hx₁_opener.1
    have hb₂_closer : b₂ ∈ closers M.1 :=
      mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨_, hb₂⟩)
    have hx₀_lt_b₂ : x₀ < b₂ := Fin.lt_def.2 (lt_trans (Nat.lt_succ_self x₀.val)
      (hb₂.lt : (⟨x₀.val + 1, hlt⟩ : Fin (n + k - 1)).val < b₂.val))
    have hne_last : x₀ ≠ lastCloser hk M := fun heq ↦
      not_lt_of_ge (le_lastCloser hk M hb₂_closer) (heq ▸ hx₀_lt_b₂)
    have hx₀_nl : x₀ ∈ nonLastClosers hk M :=
      mem_nonLastClosers_iff.2 ⟨mem_closers_iff.2 hx₀_closer, hne_last⟩
    exact ⟨⟨collapse hk M a₁, isArc_forwardPart_iff.2 ⟨a₁, x₀, ha₁, rfl, collapse_keptIso v⟩⟩,
      ⟨collapse hk M b₂, isArc_forwardPart_iff.2
        ⟨⟨x₀.val + 1, hlt⟩, b₂, hb₂, collapse_eq_iff.2 (Or.inr ⟨hx₀_nl, rfl⟩), rfl⟩⟩⟩

/-- The forward map sends neighbor alignments of `M` to transients of `forward hk M`. -/
theorem card_transients_forward_eq_card_neighborAlignments (hk : 1 ≤ k)
    (M : PSet (n + k - 1) k) :
    (transients (forward hk M).1).card = (neighborAlignments M.1).card := by
  rw [M.2.1.card_neighborAlignments_eq]
  refine Finset.card_bij (fun v _ ↦ (keptIso hk M v).1)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ (keptIso hk M).injective (Subtype.ext heq)) ?_
  · rw [mem_transients_iff, isTransient_forward_iff] at hv
    exact mem_filter.2 ⟨mem_univ _, hv⟩
  · intro c hc
    obtain ⟨_, hcc, hlt, hop⟩ := mem_filter.1 hc
    refine ⟨(keptIso hk M).symm ⟨c, closer_mem_kept (mem_closers_iff.2 hcc)⟩, ?_, by simp⟩
    rw [mem_transients_iff, isTransient_forward_iff]
    simpa using ⟨hcc, hlt, hop⟩

end ForwardConstruction

section BackwardConstruction

variable {n k : ℕ}

/-- Vertices of `P : CTSet n k` that receive an incoming arc. -/
def inSet (P : CTSet n k) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun v ↦ HasIncoming P.1 v

/-- Membership characterization for `inSet`. -/
theorem mem_inSet_iff {P : CTSet n k} {v : Fin n} :
    v ∈ inSet P ↔ HasIncoming P.1 v := by
  simp [inSet]

/-- `inSet P` has cardinality `k`. -/
theorem card_inSet (P : CTSet n k) : (inSet P).card = k := by
  rw [inSet, card_filter_hasIncoming_eq, P.2.1]

/-- `inSet P` is nonempty when `k ≥ 1`. -/
theorem inSet_nonempty (hk : 1 ≤ k) (P : CTSet n k) : (inSet P).Nonempty :=
  Finset.card_pos.1 (by rw [card_inSet]; exact hk)

/-- The rightmost vertex of `P` with an incoming arc. -/
def lastIn (hk : 1 ≤ k) (P : CTSet n k) : Fin n :=
  (inSet P).max' (inSet_nonempty hk P)

/-- `lastIn hk P` belongs to `inSet P`. -/
theorem lastIn_mem (hk : 1 ≤ k) (P : CTSet n k) : lastIn hk P ∈ inSet P :=
  Finset.max'_mem _ _

/-- Every vertex in `inSet P` is at most `lastIn hk P`. -/
theorem le_lastIn (hk : 1 ≤ k) (P : CTSet n k) {v : Fin n} (hv : v ∈ inSet P) :
    v ≤ lastIn hk P :=
  Finset.le_max' _ v hv

/-- `lastIn hk P` has no outgoing arc. -/
theorem not_hasOutgoing_lastIn (hk : 1 ≤ k) (P : CTSet n k) : ¬ HasOutgoing P.1 (lastIn hk P) := by
  rintro ⟨w, hw⟩
  exact absurd (le_lastIn hk P (mem_inSet_iff.2 ⟨lastIn hk P, hw⟩)) (not_le_of_gt hw.lt)

/-- The `k - 1` vertices of `P` that expand into two consecutive vertices in `M`. -/
def expSet (hk : 1 ≤ k) (P : CTSet n k) : Finset (Fin n) :=
  (inSet P).erase (lastIn hk P)

/-- Membership characterization for `expSet`. -/
theorem mem_expSet_iff {hk : 1 ≤ k} {P : CTSet n k} {v : Fin n} :
    v ∈ expSet hk P ↔ v ∈ inSet P ∧ v ≠ lastIn hk P := by
  simp [expSet, and_comm]

/-- `expSet hk P` has cardinality `k - 1`. -/
theorem card_expSet (hk : 1 ≤ k) (P : CTSet n k) : (expSet hk P).card = k - 1 := by
  rw [expSet, Finset.card_erase_of_mem (lastIn_mem hk P), card_inSet]

/-- Number of expanded vertices strictly to the left of `v`. -/
def shift (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) : ℕ :=
  ((expSet hk P).filter (· < v)).card

/-- Monotonicity of `shift` across `v < w`. -/
theorem shift_add_ite_le (hk : 1 ≤ k) (P : CTSet n k) {v w : Fin n} (hvw : v < w) :
    shift hk P v + (if v ∈ expSet hk P then 1 else 0) ≤ shift hk P w := by
  have hsub : (expSet hk P).filter (· < v) ⊆ (expSet hk P).filter (· < w) := fun x hx ↦
    mem_filter.2 ⟨(mem_filter.1 hx).1, lt_trans (mem_filter.1 hx).2 hvw⟩
  split_ifs with hv
  · have hins : insert v ((expSet hk P).filter (· < v)) ⊆ (expSet hk P).filter (· < w) := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨hv, hvw⟩
      · exact hsub hx
    have hcard := Finset.card_le_card hins
    rwa [Finset.card_insert_of_notMem (by simp)] at hcard
  · rw [Nat.add_zero]
    exact Finset.card_le_card hsub

/-- Upper bound `shift hk P v + (if v ∈ expSet hk P then 1 else 0) ≤ k - 1`. -/
theorem shift_add_ite_le_pred (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    shift hk P v + (if v ∈ expSet hk P then 1 else 0) ≤ k - 1 := by
  rw [← card_expSet hk P]
  split_ifs with hv
  · have hins : insert v ((expSet hk P).filter (· < v)) ⊆ expSet hk P := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hv
      · exact (mem_filter.1 hx).1
    have hcard := Finset.card_le_card hins
    rwa [Finset.card_insert_of_notMem (by simp)] at hcard
  · rw [Nat.add_zero]
    exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Bounds showing `v.val + shift hk P v + (if v ∈ expSet hk P then 1 else 0) < n + k - 1`. -/
theorem pos_val_lt (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    v.val + shift hk P v + (if v ∈ expSet hk P then 1 else 0) < n + k - 1 := by
  have hshift := shift_add_ite_le_pred hk P v
  split_ifs at hshift ⊢ with hv
  · have hmem := mem_expSet_iff.1 hv
    have hlt_fin : v < lastIn hk P := lt_of_le_of_ne (le_lastIn hk P hmem.1) hmem.2
    have hlt : v.val < (lastIn hk P).val := hlt_fin
    have hlast_lt : (lastIn hk P).val < n := (lastIn hk P).isLt
    omega
  · have hv_lt : v.val < n := v.isLt
    omega

/-- Left expanded position of vertex `v` in `Fin (n + k - 1)`. -/
def leftPos (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) : Fin (n + k - 1) :=
  ⟨v.val + shift hk P v, by have := pos_val_lt hk P v; omega⟩

/-- Right expanded position of vertex `v` in `Fin (n + k - 1)`. -/
def rightPos (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) : Fin (n + k - 1) :=
  ⟨v.val + shift hk P v + (if v ∈ expSet hk P then 1 else 0), pos_val_lt hk P v⟩

/-- `leftPos hk P v ≤ rightPos hk P v`. -/
theorem leftPos_le_rightPos {hk : 1 ≤ k} {P : CTSet n k} (v : Fin n) :
    leftPos hk P v ≤ rightPos hk P v :=
  Fin.le_def.2 (Nat.le_add_right _ _)

/-- For `v < w`, `rightPos hk P v < leftPos hk P w`. -/
theorem rightPos_lt_leftPos_of_lt {hk : 1 ≤ k} {P : CTSet n k} {v w : Fin n} (hvw : v < w) :
    rightPos hk P v < leftPos hk P w := by
  have hs := shift_add_ite_le hk P hvw
  have hvw_val : v.val < w.val := hvw
  exact Fin.lt_def.2 (by dsimp [rightPos, leftPos]; omega)

/-- For `v ∈ expSet hk P`, `(rightPos hk P v).val = (leftPos hk P v).val + 1`. -/
theorem rightPos_val_eq_succ_of_mem {hk : 1 ≤ k} {P : CTSet n k} {v : Fin n}
    (hv : v ∈ expSet hk P) :
    (rightPos hk P v).val = (leftPos hk P v).val + 1 := by
  simp [rightPos, leftPos, hv]

/-- For `v ∉ expSet hk P`, `rightPos hk P v = leftPos hk P v`. -/
theorem rightPos_eq_leftPos_of_notMem {hk : 1 ≤ k} {P : CTSet n k} {v : Fin n}
    (hv : v ∉ expSet hk P) :
    rightPos hk P v = leftPos hk P v := by
  ext
  simp [rightPos, leftPos, hv]

/-- `leftPos hk P` is strictly monotone. -/
theorem leftPos_strictMono (hk : 1 ≤ k) (P : CTSet n k) : StrictMono (leftPos hk P) :=
  fun _ _ h ↦ lt_of_le_of_lt (leftPos_le_rightPos _) (rightPos_lt_leftPos_of_lt h)

/-- `rightPos hk P` is strictly monotone. -/
theorem rightPos_strictMono (hk : 1 ≤ k) (P : CTSet n k) : StrictMono (rightPos hk P) :=
  fun _ _ h ↦ lt_of_lt_of_le (rightPos_lt_leftPos_of_lt h) (leftPos_le_rightPos _)

/-- The outgoing arc target map on `Fin (n + k - 1)` induced by `P`. -/
def backwardNext (hk : 1 ≤ k) (P : CTSet n k) (u : Fin (n + k - 1)) :
    Option (Fin (n + k - 1)) :=
  let s := (Finset.univ : Finset (Fin n)).filter fun i ↦ rightPos hk P i = u
  if h : s.Nonempty then
    match partnerRight P.1 (s.min' h) with
    | some j => some (leftPos hk P j)
    | none => none
  else none

/-- Exact characterization of `backwardNext hk P u = some v`. -/
theorem backwardNext_eq_some_iff {hk : 1 ≤ k} {P : CTSet n k} {u v : Fin (n + k - 1)} :
    backwardNext hk P u = some v ↔
      ∃ i j : Fin n, IsArc P.1 i j ∧ rightPos hk P i = u ∧ leftPos hk P j = v := by
  constructor
  · intro hbn
    unfold backwardNext at hbn
    dsimp only at hbn
    split_ifs at hbn with h
    set s := (Finset.univ : Finset (Fin n)).filter fun i ↦ rightPos hk P i = u
    have hm := (mem_filter.1 (Finset.min'_mem s h)).2
    cases hpr : partnerRight P.1 (s.min' h) with
    | some j =>
      rw [hpr] at hbn
      simp only [Option.some.injEq] at hbn
      exact ⟨s.min' h, j, partnerRight_eq_some_iff.1 hpr, hm, hbn⟩
    | none => rw [hpr] at hbn; cases hbn
  · rintro ⟨i, j, hij, rfl, rfl⟩
    unfold backwardNext
    dsimp only
    set s := (Finset.univ : Finset (Fin n)).filter fun t ↦ rightPos hk P t = rightPos hk P i
    have hs : s.Nonempty := ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩
    rw [dite_eq_left hs]
    have hm_eq : s.min' hs = i :=
      (rightPos_strictMono hk P).injective (mem_filter.1 (Finset.min'_mem s hs)).2
    rw [hm_eq, partnerRight_eq_some_iff.2 hij]

/-- Every edge of `backwardNext` is strictly increasing. -/
theorem backwardNext_lt {hk : 1 ≤ k} {P : CTSet n k} (u v : Fin (n + k - 1))
    (h : backwardNext hk P u = some v) : u < v := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := backwardNext_eq_some_iff.1 h
  exact rightPos_lt_leftPos_of_lt hij.lt

/-- `backwardNext` is injective on targets. -/
theorem backwardNext_inj {hk : 1 ≤ k} {P : CTSet n k} (u₁ u₂ v : Fin (n + k - 1))
    (h₁ : backwardNext hk P u₁ = some v) (h₂ : backwardNext hk P u₂ = some v) : u₁ = u₂ := by
  obtain ⟨i₁, j₁, hij₁, rfl, hv₁⟩ := backwardNext_eq_some_iff.1 h₁
  obtain ⟨i₂, j₂, hij₂, rfl, hv₂⟩ := backwardNext_eq_some_iff.1 h₂
  have hj : j₁ = j₂ := (leftPos_strictMono hk P).injective (hv₁.trans hv₂.symm)
  rw [isArc_unique_left hij₁ (hj ▸ hij₂)]

/-- The underlying partition on `Fin (n + k - 1)` constructed from `P : CTSet n k`. -/
def backwardPart (hk : 1 ≤ k) (P : CTSet n k) :
    Finpartition (Finset.univ : Finset (Fin (n + k - 1))) :=
  partitionOfNext (backwardNext hk P) (backwardNext_lt (hk := hk))

/-- Characterization of arcs in `backwardPart hk P`. -/
theorem isArc_backwardPart_iff {hk : 1 ≤ k} {P : CTSet n k} {u v : Fin (n + k - 1)} :
    IsArc (backwardPart hk P) u v ↔
      ∃ i j : Fin n, IsArc P.1 i j ∧ rightPos hk P i = u ∧ leftPos hk P j = v :=
  (isArc_partitionOfNext_iff (backwardNext_lt (hk := hk)) (backwardNext_inj (hk := hk))).trans
    backwardNext_eq_some_iff

/-- `backwardPart hk P` has `k` arcs. -/
theorem card_arcs_backwardPart (hk : 1 ≤ k) (P : CTSet n k) :
    (arcs (backwardPart hk P)).card = k := by
  refine Eq.trans ?_ P.2.1
  symm
  refine Finset.card_bij (fun a _ ↦ (rightPos hk P a.1, leftPos hk P a.2))
    (fun a ha ↦ mem_arcs_iff.2 (isArc_backwardPart_iff.2 ⟨a.1, a.2, mem_arcs_iff.1 ha, rfl, rfl⟩))
    (fun _ _ _ _ heq ↦ Prod.ext ((rightPos_strictMono hk P).injective (congrArg Prod.fst heq))
      ((leftPos_strictMono hk P).injective (congrArg Prod.snd heq))) ?_
  intro p hp
  obtain ⟨i, j, hij, hi, hj⟩ := isArc_backwardPart_iff.1 (mem_arcs_iff.1 hp)
  exact ⟨(i, j), mem_arcs_iff.2 hij, Prod.ext hi hj⟩

/-- `backwardPart hk P` is a partial matching. -/
theorem isPartialMatching_backwardPart (hk : 1 ≤ k) (P : CTSet n k) :
    IsPartialMatching (backwardPart hk P) := by
  rw [isPartialMatching_iff_forall_not_transient]
  rintro u ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  obtain ⟨i₁, j₁, hij₁, _, hleft⟩ := isArc_backwardPart_iff.1 hu₁
  obtain ⟨i₂, j₂, hij₂, hright, _⟩ := isArc_backwardPart_iff.1 hu₂
  have heq : leftPos hk P j₁ = rightPos hk P i₂ := hleft.trans hright.symm
  have hij_eq : j₁ = i₂ := by
    rcases lt_trichotomy j₁ i₂ with h1 | rfl | h2
    · exact absurd heq (lt_of_lt_of_le (leftPos_strictMono hk P h1) (leftPos_le_rightPos i₂)).ne
    · rfl
    · exact absurd heq (rightPos_lt_leftPos_of_lt h2).ne'
  subst hij_eq
  by_cases hj_last : j₁ = lastIn hk P
  · exact not_hasOutgoing_lastIn hk P ⟨j₂, hj_last ▸ hij₂⟩
  · have hj_exp : j₁ ∈ expSet hk P := mem_expSet_iff.2 ⟨mem_inSet_iff.2 ⟨i₁, hij₁⟩, hj_last⟩
    have hlt : leftPos hk P j₁ < rightPos hk P j₁ :=
      Fin.lt_def.2 (by rw [rightPos_val_eq_succ_of_mem hj_exp]; omega)
    exact absurd heq hlt.ne

/-- `backwardPart hk P` avoids 2-right crossings and 1-right nestings. -/
theorem avoiding_backwardPart (hk : 1 ≤ k) (P : CTSet n k) :
    AvoidingRightCrossings 2 (backwardPart hk P) ∧
      AvoidingRightNestings 1 (backwardPart hk P) := by
  have hpm := isPartialMatching_backwardPart hk P
  rw [isPartialMatching_avoiding_two_right_crossing_and_right_nesting_iff hpm]
  refine ⟨fun c hc ⟨hcc, hc1⟩ ↦ ?_, fun q u₁ p u₂ hq hp hdist hpu₁ ↦ ?_⟩
  · obtain ⟨a₁, ha₁⟩ := hcc.1
    obtain ⟨a₂, ha₂⟩ := hc1.1
    obtain ⟨i₁, j₁, hij₁, _, hj₁⟩ := isArc_backwardPart_iff.1 ha₁
    obtain ⟨i₂, j₂, hij₂, _, hj₂⟩ := isArc_backwardPart_iff.1 ha₂
    have hj_lt : j₁ < j₂ := by
      rw [← (leftPos_strictMono hk P).lt_iff_lt, hj₁, hj₂]
      exact Nat.lt_succ_self c.val
    have hj1_ne : j₁ ≠ lastIn hk P := fun heq ↦
      not_lt_of_ge (le_lastIn hk P (mem_inSet_iff.2 ⟨i₂, hij₂⟩)) (heq ▸ hj_lt)
    have hj1_exp : j₁ ∈ expSet hk P := mem_expSet_iff.2 ⟨mem_inSet_iff.2 ⟨i₁, hij₁⟩, hj1_ne⟩
    have hgap : (rightPos hk P j₁).val < (leftPos hk P j₂).val := rightPos_lt_leftPos_of_lt hj_lt
    have hr1 := rightPos_val_eq_succ_of_mem hj1_exp
    have h1 := congrArg Fin.val hj₁
    have h2 := congrArg Fin.val hj₂
    dsimp at h2
    omega
  · obtain ⟨i₁, j₁, hij₁, hq_eq, hu1_eq⟩ := isArc_backwardPart_iff.1 hq
    obtain ⟨i₂, j₂, hij₂, hp_eq, hu2_eq⟩ := isArc_backwardPart_iff.1 hp
    have hj_lt : j₁ < j₂ := by
      rw [← (leftPos_strictMono hk P).lt_iff_lt, hu1_eq, hu2_eq]
      exact Fin.lt_def.2 (by omega)
    have hj1_ne : j₁ ≠ lastIn hk P := fun heq ↦
      not_lt_of_ge (le_lastIn hk P (mem_inSet_iff.2 ⟨i₂, hij₂⟩)) (heq ▸ hj_lt)
    have hj1_exp : j₁ ∈ expSet hk P := mem_expSet_iff.2 ⟨mem_inSet_iff.2 ⟨i₁, hij₁⟩, hj1_ne⟩
    have hj2_val : j₂.val = j₁.val + 1 := by
      by_contra hne
      have h3 : j₁.val + 1 < j₂.val := by have : j₁.val < j₂.val := hj_lt; omega
      let m : Fin n := ⟨j₁.val + 1, by have := j₂.isLt; omega⟩
      have hg1 : (rightPos hk P j₁).val < (leftPos hk P m).val :=
        rightPos_lt_leftPos_of_lt (Fin.lt_def.2 (by dsimp [m]; omega))
      have hg2 : (leftPos hk P m).val < (leftPos hk P j₂).val :=
        leftPos_strictMono hk P (Fin.lt_def.2 (by dsimp [m]; omega))
      have hr1 := rightPos_val_eq_succ_of_mem hj1_exp
      have h1 := congrArg Fin.val hu1_eq
      have h2 := congrArg Fin.val hu2_eq
      omega
    have hi2_lt_j1 : i₂ < j₁ := by
      by_contra hle
      have h1 := ((leftPos_strictMono hk P).monotone (not_lt.1 hle)).trans (leftPos_le_rightPos i₂)
      rw [hu1_eq, hp_eq] at h1
      exact absurd hpu₁ (not_lt_of_ge h1)
    have hi_lt : i₂ < i₁ := by
      rcases lt_trichotomy i₂ i₁ with hlt | rfl | hgt
      · exact hlt
      · exact absurd (isArc_unique_right hij₁ hij₂) hj_lt.ne
      · exfalso
        exact P.2.2 (i₁, j₁) (mem_arcs_iff.2 hij₁) (i₂, j₂) (mem_arcs_iff.2 hij₂)
          (isRightCrossing_one_iff.2 ⟨⟨hgt, hi2_lt_j1, hj_lt⟩, hj2_val⟩)
    exact hp_eq ▸ hq_eq ▸ rightPos_strictMono hk P hi_lt

/-- The inverse map from `CTSet n k` to `PSet (n + k - 1) k` (for `1 ≤ k`). -/
def backward (hk : 1 ≤ k) (P : CTSet n k) : PSet (n + k - 1) k :=
  ⟨backwardPart hk P, isPartialMatching_backwardPart hk P,
    card_arcs_backwardPart hk P, (avoiding_backwardPart hk P).1,
    (avoiding_backwardPart hk P).2⟩

end BackwardConstruction

section InverseProofs

variable {n k : ℕ}

private theorem card_filter_lt_fin {m : ℕ} (x : Fin m) :
    #((Finset.univ : Finset (Fin m)).filter (· < x)) = x.val := by
  rw [← Finset.card_range x.val]
  symm
  refine Finset.card_bij (fun i hi ↦ ⟨i, lt_trans (Finset.mem_range.1 hi) x.isLt⟩)
    (fun i hi ↦ mem_filter.2 ⟨mem_univ _, Fin.lt_def.2 (by dsimp; exact Finset.mem_range.1 hi)⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h) ?_
  intro y hy
  exact ⟨y.val, Finset.mem_range.2 (Fin.lt_def.1 (mem_filter.1 hy).2), rfl⟩

private theorem card_filter_kept_lt (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) :
    #((kept hk M).filter (· < (keptIso hk M v).1)) = v.val := by
  rw [← card_filter_lt_fin v]
  symm
  refine Finset.card_bij (fun w _ ↦ (keptIso hk M w).1)
    (fun w hw ↦ mem_filter.2 ⟨(keptIso hk M w).2, (keptIso hk M).strictMono (mem_filter.1 hw).2⟩)
    (fun _ _ _ _ h ↦ (keptIso hk M).injective (Subtype.ext h)) ?_
  intro y hy
  rw [mem_filter] at hy
  refine ⟨(keptIso hk M).symm ⟨y, hy.1⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
  have hlt : keptIso hk M ((keptIso hk M).symm ⟨y, hy.1⟩) < keptIso hk M v := by
    rw [(keptIso hk M).apply_symm_apply]
    exact Subtype.mk_lt_mk.2 hy.2
  exact (keptIso hk M).lt_iff_lt.1 hlt

private theorem closers_backward (hk : 1 ≤ k) (P : CTSet n k) :
    closers (backward hk P).1 = (inSet P).image (leftPos hk P) := by
  ext u
  rw [mem_closers_iff, (backward hk P).2.1.isCloser_iff_hasIncoming, mem_image]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i, j, hij, _, rfl⟩ := isArc_backwardPart_iff.1 ha
    exact ⟨j, mem_inSet_iff.2 ⟨i, hij⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨i, hij⟩ := mem_inSet_iff.1 hj
    exact ⟨rightPos hk P i, isArc_backwardPart_iff.2 ⟨i, j, hij, rfl, rfl⟩⟩

private theorem lastCloser_backward (hk : 1 ≤ k) (P : CTSet n k) :
    lastCloser hk (backward hk P) = leftPos hk P (lastIn hk P) := by
  refine le_antisymm ?_ ?_
  · have hm := lastCloser_mem hk (backward hk P)
    rw [closers_backward] at hm
    obtain ⟨j, hj, heq⟩ := mem_image.1 hm
    exact heq ▸ (leftPos_strictMono hk P).monotone (le_lastIn hk P hj)
  · refine le_lastCloser hk (backward hk P) ?_
    rw [closers_backward]
    exact mem_image_of_mem _ (lastIn_mem hk P)

private theorem nonLastClosers_backward (hk : 1 ≤ k) (P : CTSet n k) :
    nonLastClosers hk (backward hk P) = (expSet hk P).image (leftPos hk P) := by
  ext u
  simp only [mem_nonLastClosers_iff, closers_backward, lastCloser_backward, mem_image]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hne⟩
    exact ⟨j, mem_expSet_iff.2 ⟨hj, fun h ↦ hne (congrArg _ h)⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rw [mem_expSet_iff] at hj
    exact ⟨⟨j, hj.1, rfl⟩, fun h ↦ hj.2 ((leftPos_strictMono hk P).injective h)⟩

private theorem deleted_backward (hk : 1 ≤ k) (P : CTSet n k) :
    deleted hk (backward hk P) = (expSet hk P).image (rightPos hk P) := by
  ext u
  simp only [mem_deleted_iff, nonLastClosers_backward, mem_image]
  constructor
  · rintro ⟨hpos, ⟨j, hj, hjeq⟩⟩
    refine ⟨j, hj, Fin.ext ?_⟩
    rw [rightPos_val_eq_succ_of_mem hj]
    have h1 := congrArg Fin.val hjeq
    dsimp at h1
    omega
  · rintro ⟨j, hj, rfl⟩
    have hr := rightPos_val_eq_succ_of_mem hj
    exact ⟨by omega, j, hj, Fin.ext (by dsimp; omega)⟩

private theorem leftPos_notMem_deleted (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    leftPos hk P v ∉ deleted hk (backward hk P) := by
  rw [deleted_backward, mem_image]
  rintro ⟨j, hj, heq⟩
  rcases lt_trichotomy j v with hlt | rfl | hgt
  · exact absurd heq (rightPos_lt_leftPos_of_lt hlt).ne
  · have := congrArg Fin.val heq
    rw [rightPos_val_eq_succ_of_mem hj] at this
    omega
  · exact absurd heq (lt_of_lt_of_le (leftPos_strictMono hk P hgt) (leftPos_le_rightPos j)).ne'

private theorem kept_eq_image_leftPos (hk : 1 ≤ k) (P : CTSet n k) :
    kept hk (backward hk P) = (Finset.univ : Finset (Fin n)).image (leftPos hk P) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨w, -, rfl⟩ := mem_image.1 hy
    exact mem_kept_iff.2 (leftPos_notMem_deleted hk P w)
  · rw [card_kept hk (backward hk P),
      Finset.card_image_of_injective _ (leftPos_strictMono hk P).injective,
      Finset.card_univ, Fintype.card_fin]

private theorem keptIso_backward_val (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    (keptIso hk (backward hk P) v).1 = leftPos hk P v := by
  have hx_mem : (keptIso hk (backward hk P) v).1 ∈
      (Finset.univ : Finset (Fin n)).image (leftPos hk P) :=
    kept_eq_image_leftPos hk P ▸ (keptIso hk (backward hk P) v).2
  rw [mem_image] at hx_mem
  obtain ⟨w, -, hw⟩ := hx_mem
  have h1 := card_filter_kept_lt hk (backward hk P) v
  have h2 : #((kept hk (backward hk P)).filter (· < leftPos hk P w)) = w.val := by
    rw [← card_filter_lt_fin w]
    symm
    refine Finset.card_bij (fun u _ ↦ leftPos hk P u)
      (fun u hu ↦ mem_filter.2 ⟨(kept_eq_image_leftPos hk P).symm ▸ mem_image_of_mem _ (mem_univ u),
        leftPos_strictMono hk P (mem_filter.1 hu).2⟩)
      (fun _ _ _ _ h ↦ (leftPos_strictMono hk P).injective h) ?_
    intro y hy
    rw [mem_filter, kept_eq_image_leftPos hk P, mem_image] at hy
    obtain ⟨⟨u, -, rfl⟩, hyw⟩ := hy
    exact ⟨u, mem_filter.2 ⟨mem_univ u, (leftPos_strictMono hk P).lt_iff_lt.1 hyw⟩, rfl⟩
  rw [hw] at h2
  exact hw.symm.trans (congrArg (leftPos hk P) (Fin.ext (h2.symm.trans h1)))

private theorem collapse_backward_leftPos (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    collapse hk (backward hk P) (leftPos hk P v) = v := by
  rw [← keptIso_backward_val hk P v]
  exact collapse_keptIso v

private theorem collapse_backward_rightPos (hk : 1 ≤ k) (P : CTSet n k) (v : Fin n) :
    collapse hk (backward hk P) (rightPos hk P v) = v := by
  by_cases hv : v ∈ expSet hk P
  · rw [collapse_eq_iff]
    right
    rw [keptIso_backward_val hk P v, nonLastClosers_backward, rightPos_val_eq_succ_of_mem hv]
    exact ⟨mem_image_of_mem _ hv, rfl⟩
  · rw [rightPos_eq_leftPos_of_notMem hv]
    exact collapse_backward_leftPos hk P v

/-- `forward` is a right inverse to `backward` on `CTSet n k` (for `1 ≤ k`). -/
theorem forward_backward (hk : 1 ≤ k) (P : CTSet n k) : forward hk (backward hk P) = P := by
  ext1
  refine eq_of_forall_isArc_iff fun i j ↦ ?_
  rw [forward, isArc_forwardPart_iff]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    obtain ⟨i', j', hij', rfl, rfl⟩ := isArc_backwardPart_iff.1 hab
    rw [collapse_backward_rightPos hk P i'] at ha
    rw [collapse_backward_leftPos hk P j'] at hb
    rwa [← ha, ← hb]
  · intro hij
    exact ⟨rightPos hk P i, leftPos hk P j,
      isArc_backwardPart_iff.2 ⟨i, j, hij, rfl, rfl⟩,
      collapse_backward_rightPos hk P i, collapse_backward_leftPos hk P j⟩

private theorem inSet_forward_iff (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) :
    v ∈ inSet (forward hk M) ↔ (keptIso hk M v).1 ∈ closers M.1 := by
  rw [mem_inSet_iff, hasIncoming_iff, mem_closers_iff, M.2.1.isCloser_iff_hasIncoming,
    hasIncoming_iff]
  constructor
  · rintro ⟨u, huv⟩
    obtain ⟨a, b, hab, _, hb⟩ := isArc_forwardPart_iff.1 huv
    have hb_closer : b ∈ closers M.1 :=
      mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a, hab⟩)
    have hb_eq : b = (keptIso hk M v).1 := by
      rw [← hb, collapse_of_mem_kept (closer_mem_kept hb_closer)]
      simp
    exact ⟨a, hb_eq ▸ hab⟩
  · rintro ⟨a, ha⟩
    exact ⟨collapse hk M a,
      isArc_forwardPart_iff.2 ⟨a, (keptIso hk M v).1, ha, rfl, collapse_keptIso v⟩⟩

private theorem lastIn_forward (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    (keptIso hk M (lastIn hk (forward hk M))).1 = lastCloser hk M := by
  refine le_antisymm ?_ ?_
  · exact le_lastCloser hk M ((inSet_forward_iff hk M _).1 (lastIn_mem hk (forward hk M)))
  · have hc := lastCloser_mem hk M
    set w : Fin n := (keptIso hk M).symm ⟨lastCloser hk M, closer_mem_kept hc⟩
    have hw_in : w ∈ inSet (forward hk M) := (inSet_forward_iff hk M w).2 (by simpa [w] using hc)
    have hle : (⟨lastCloser hk M, closer_mem_kept hc⟩ :
        {x : Fin (n + k - 1) // x ∈ kept hk M}) ≤ keptIso hk M (lastIn hk (forward hk M)) := by
      simpa [w] using (keptIso hk M).monotone (le_lastIn hk _ hw_in)
    exact Subtype.mk_le_mk.1 hle

private theorem expSet_forward_iff (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) :
    v ∈ expSet hk (forward hk M) ↔ (keptIso hk M v).1 ∈ nonLastClosers hk M := by
  rw [mem_expSet_iff, inSet_forward_iff, mem_nonLastClosers_iff, ← lastIn_forward hk M]
  exact and_congr_right fun _ ↦
    ⟨fun hne heq ↦ hne ((keptIso hk M).injective (Subtype.ext heq)),
      fun hne heq ↦ hne (congrArg (fun t ↦ (keptIso hk M t).1) heq)⟩

private theorem card_filter_deleted_lt (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) :
    #((deleted hk M).filter (· < (keptIso hk M v).1)) = shift hk (forward hk M) v := by
  symm
  rw [shift]
  refine Finset.card_bij
    (fun w hw ↦ (⟨(keptIso hk M w).1.val + 1,
      succ_lt_of_mem_nonLastClosers ((expSet_forward_iff hk M w).1 (mem_filter.1 hw).1)⟩ :
        Fin (n + k - 1)))
    (fun w hw ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_) ?_
  · rw [mem_filter] at hw
    have hw_nl := (expSet_forward_iff hk M w).1 hw.1
    have hdel := succ_mem_deleted_of_mem_nonLastClosers hw_nl
    have hlt_x : (keptIso hk M w).1 < (keptIso hk M v).1 := (keptIso hk M).strictMono hw.2
    have hne : (⟨(keptIso hk M w).1.val + 1, succ_lt_of_mem_nonLastClosers hw_nl⟩ :
        Fin (n + k - 1)) ≠ (keptIso hk M v).1 := fun heq ↦
      (mem_kept_iff.1 (keptIso hk M v).2) (heq ▸ hdel)
    have hle : (keptIso hk M w).1.val + 1 ≤ (keptIso hk M v).1.val := hlt_x
    exact mem_filter.2 ⟨hdel, Fin.lt_def.2 (lt_of_le_of_ne hle (fun h ↦ hne (Fin.ext h)))⟩
  · have h1 : (keptIso hk M w₁).1.val = (keptIso hk M w₂).1.val := by
      have := congrArg Fin.val heq; dsimp at this; omega
    exact (keptIso hk M).injective (Subtype.ext (Fin.ext h1))
  · intro d hd
    rw [mem_filter] at hd
    obtain ⟨hpos, hc_nl⟩ := mem_deleted_iff.1 hd.1
    set w : Fin n := (keptIso hk M).symm
      ⟨⟨d.val - 1, by omega⟩, closer_mem_kept (mem_nonLastClosers_iff.1 hc_nl).1⟩
    have hw_exp : w ∈ expSet hk (forward hk M) :=
      (expSet_forward_iff hk M w).2 (by simpa [w] using hc_nl)
    have hw_lt : w < v := by
      rw [← (keptIso hk M).lt_iff_lt]
      have hcd : (⟨d.val - 1, by omega⟩ : Fin (n + k - 1)) < d := Fin.lt_def.2 (by dsimp; omega)
      have hlt : (⟨⟨d.val - 1, by omega⟩, closer_mem_kept (mem_nonLastClosers_iff.1 hc_nl).1⟩ :
          {x : Fin (n + k - 1) // x ∈ kept hk M}) < keptIso hk M v :=
        Subtype.mk_lt_mk.2 (lt_trans hcd hd.2)
      simpa [w] using hlt
    refine ⟨w, mem_filter.2 ⟨hw_exp, hw_lt⟩, Fin.ext ?_⟩
    have hval : (keptIso hk M w).1.val = d.val - 1 := by
      simp [w]
    dsimp; omega

private theorem leftPos_forward_eq (hk : 1 ≤ k) (M : PSet (n + k - 1) k) (v : Fin n) :
    leftPos hk (forward hk M) v = (keptIso hk M v).1 := by
  apply Fin.ext
  change v.val + shift hk (forward hk M) v = (keptIso hk M v).1.val
  set x := (keptIso hk M v).1
  have hunion : (Finset.univ : Finset (Fin (n + k - 1))).filter (· < x) =
      (kept hk M).filter (· < x) ∪ (deleted hk M).filter (· < x) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_kept_iff]
    tauto
  have hdisj : Disjoint ((kept hk M).filter (· < x)) ((deleted hk M).filter (· < x)) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact (mem_kept_iff.1 (mem_filter.1 hy₁).1) (mem_filter.1 hy₂).1
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_fin x,
    card_filter_kept_lt hk M v, card_filter_deleted_lt hk M v] at hcard
  exact hcard.symm

private theorem rightPos_forward_collapse_of_isArc (hk : 1 ≤ k) (M : PSet (n + k - 1) k)
    {a b : Fin (n + k - 1)} (hab : IsArc M.1 a b) :
    rightPos hk (forward hk M) (collapse hk M a) = a := by
  set v := collapse hk M a
  rcases collapse_eq_iff.1 (rfl : collapse hk M a = v) with ha_kept | ⟨hnl, ha_val⟩
  · have ha_not_closer : a ∉ closers M.1 := fun hc ↦ (mem_closers_iff.1 hc).2 ⟨b, hab⟩
    have hv_not_exp : v ∉ expSet hk (forward hk M) := by
      rw [expSet_forward_iff, mem_nonLastClosers_iff, ← ha_kept]
      exact fun h ↦ ha_not_closer h.1
    rw [rightPos_eq_leftPos_of_notMem hv_not_exp, leftPos_forward_eq hk M v, ← ha_kept]
  · apply Fin.ext
    rw [rightPos_val_eq_succ_of_mem ((expSet_forward_iff hk M v).2 hnl),
      leftPos_forward_eq hk M v]
    exact ha_val.symm

/-- `backward` is a left inverse to `forward` on `PSet (n + k - 1) k` (for `1 ≤ k`). -/
theorem backward_forward (hk : 1 ≤ k) (M : PSet (n + k - 1) k) :
    backward hk (forward hk M) = M := by
  ext1
  refine eq_of_forall_isArc_iff fun a b ↦ ?_
  rw [backward, isArc_backwardPart_iff]
  constructor
  · rintro ⟨i, j, hij, ha, hb⟩
    obtain ⟨a', b', ha'b', rfl, rfl⟩ := isArc_forwardPart_iff.1 hij
    rw [rightPos_forward_collapse_of_isArc hk M ha'b'] at ha
    have hb'_closer : b' ∈ closers M.1 :=
      mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a', ha'b'⟩)
    have hb'_eq : leftPos hk (forward hk M) (collapse hk M b') = b' := by
      rw [leftPos_forward_eq hk M, collapse_of_mem_kept (closer_mem_kept hb'_closer)]; simp
    rw [hb'_eq] at hb
    rwa [← ha, ← hb]
  · intro hab
    have hb_closer : b ∈ closers M.1 :=
      mem_closers_iff.2 (M.2.1.isCloser_iff_hasIncoming.2 ⟨a, hab⟩)
    have hb_eq : leftPos hk (forward hk M) (collapse hk M b) = b := by
      rw [leftPos_forward_eq hk M, collapse_of_mem_kept (closer_mem_kept hb_closer)]; simp
    exact ⟨collapse hk M a, collapse hk M b, isArc_forwardPart_iff.2 ⟨a, b, hab, rfl, rfl⟩,
      rightPos_forward_collapse_of_isArc hk M hab, hb_eq⟩

end InverseProofs

section MainTheoremAndExample

/-- The discrete partition `⊥` as an element of `PSet m 0`. -/
def botPSet (m : ℕ) : PSet m 0 :=
  ⟨⊥, fun B hB ↦ by obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 hB; simp,
    by simp, fun a ha ↦ by simp at ha, fun a ha ↦ by simp at ha⟩

/-- The discrete partition `⊥` as an element of `CTSet m 0`. -/
def botCTSet (m : ℕ) : CTSet m 0 :=
  ⟨⊥, by simp, fun a ha ↦ by simp at ha⟩

/-- The equivalence `PSet (n + k - 1) k ≃ CTSet n k` when `1 ≤ k`. -/
def equivPCTAux {n k : ℕ} (hk : 1 ≤ k) : PSet (n + k - 1) k ≃ CTSet n k where
  toFun := forward hk
  invFun := backward hk
  left_inv := backward_forward hk
  right_inv := forward_backward hk

/-- Transport equivalence on `CTSet` across equal vertex counts. -/
def ctSetCast {n₁ n₂ k : ℕ} (h : n₁ = n₂) : CTSet n₁ k ≃ CTSet n₂ k := by
  subst h; exact Equiv.refl _

private theorem transients_card_ctSetCast {n₁ n₂ k : ℕ} (h : n₁ = n₂) (P : CTSet n₁ k) :
    (transients (ctSetCast h P).1).card = (transients P.1).card := by subst h; rfl

private theorem neighborAlignments_card_pSetCast {n₁ n₂ k : ℕ} (h : n₁ = n₂) (M : PSet n₁ k) :
    (neighborAlignments (pSetCast h M).1).card = (neighborAlignments M.1).card := by subst h; rfl

private theorem pSetCast_self {n k : ℕ} (h : n = n) (M : PSet n k) : pSetCast h M = M := by
  cases h; rfl

private theorem ctSetCast_self {n k : ℕ} (h : n = n) (P : CTSet n k) : ctSetCast h P = P := by
  cases h; rfl

/-- Bijection between `PSet (n + k - 1) k` (partial matchings of `Fin (n + k - 1)` with `k` arcs
avoiding 2-right crossings and 1-right nestings) and `CTSet n k` (partitions of `Fin n` with `k`
arcs avoiding 1-right crossings) for all `1 ≤ n` and `k`. -/
def equivPCT (n k : ℕ) (hn : 1 ≤ n) : PSet (n + k - 1) k ≃ CTSet n k :=
  match k with
  | 0 =>
    (pSetCast (Nat.add_zero n ▸ rfl : n + 0 - 1 = n - 1)).trans
      (({ toFun := fun _ ↦ botCTSet (n - 1 + 1)
          invFun := fun _ ↦ botPSet (n - 1)
          left_inv := fun M ↦ Subtype.ext (eq_bot_of_card_arcs_eq_zero M.2.2.1).symm
          right_inv := fun P ↦ Subtype.ext (eq_bot_of_card_arcs_eq_zero P.2.1).symm } :
          PSet (n - 1) 0 ≃ CTSet (n - 1 + 1) 0).trans
        (ctSetCast (Nat.sub_add_cancel hn)))
  | k + 1 =>
    (pSetCast (by rw [Nat.sub_add_cancel hn] :
        n + (k + 1) - 1 = (n - 1 + 1) + (k + 1) - 1)).trans
      ((equivPCTAux (n := n - 1 + 1) (Nat.succ_pos k)).trans
        (ctSetCast (Nat.sub_add_cancel hn)))

private theorem equivPCT_succ_apply {n k : ℕ} (hn : 1 ≤ n)
    (M : PSet (n + (k + 1) - 1) (k + 1)) :
    equivPCT n (k + 1) hn M = ctSetCast (Nat.sub_add_cancel hn)
      (forward (Nat.succ_pos k) (pSetCast (by rw [Nat.sub_add_cancel hn]) M)) := rfl

/-- The bijection `equivPCT` carries the number of neighbor alignments of `M` to the number of
transient vertices of `equivPCT n k hn M`. -/
theorem equivPCT_card_transients {n k : ℕ} (hn : 1 ≤ n) (M : PSet (n + k - 1) k) :
    (transients (equivPCT n k hn M).1).card = (neighborAlignments M.1).card := by
  cases k with
  | zero =>
    have hPbot : (equivPCT n 0 hn M).1 = ⊥ :=
      eq_bot_of_card_arcs_eq_zero (equivPCT n 0 hn M).2.1
    have hMbot : M.1 = ⊥ := eq_bot_of_card_arcs_eq_zero M.2.2.1
    have ht : transients (equivPCT n 0 hn M).1 = ∅ := by
      ext v; simp [mem_transients_iff, isTransient_iff, hPbot, isArc_iff_mem_arcs]
    have hna : neighborAlignments M.1 = ∅ := by
      ext p; simp [mem_neighborAlignments_iff, hMbot, isArc_iff_mem_arcs]
    simp [ht, hna]
  | succ k =>
    rw [equivPCT_succ_apply, transients_card_ctSetCast]
    exact (card_transients_forward_eq_card_neighborAlignments (Nat.succ_pos k) _).trans
      (neighborAlignments_card_pSetCast _ M)

/-- Cardinality equality `P(n + k - 1, k) = CT(n, k)` for all `1 ≤ n` and `k`. -/
theorem pCount_add_sub_one_eq_ctCount (n k : ℕ) (hn : 1 ≤ n) :
    PCount (n + k - 1) k = CTCount n k := by
  rw [pCount_def, ctCount_def]
  exact Fintype.card_congr (equivPCT n k hn)

/-- The bijection `equivPCT 8 5` maps the worked example partial matching `exampleM` to the
worked example partition `exampleP`. -/
theorem equivPCT_exampleM : (equivPCT 8 5 (by decide) exampleM).1 = exampleP.1 := by
  have hk : (1 : ℕ) ≤ 5 := Nat.succ_pos 4
  have hin : inSet exampleP = {2, 4, 5, 6, 7} := by
    ext v; simp only [mem_inSet_iff, hasIncoming_iff, isArc_iff_mem_arcs, exampleP_arcs]
    revert v; decide
  have hlast : lastIn hk exampleP = 7 := le_antisymm
    ((Finset.max'_le_iff _ _).2 fun x hx ↦ by rw [hin] at hx; revert x; decide)
    (le_lastIn hk exampleP (by rw [hin]; decide))
  have hexp : expSet hk exampleP = {2, 4, 5, 6} := by rw [expSet, hin, hlast]; decide
  have hback_eq : backward hk exampleP = exampleM := by
    ext1
    refine eq_of_forall_isArc_iff fun a b ↦ ?_
    rw [backward, isArc_backwardPart_iff]
    simp only [isArc_iff_mem_arcs, exampleP_arcs, exampleM_arcs, Fin.ext_iff]
    have hleft : ∀ v : Fin 8, (leftPos hk exampleP v).val =
        v.val + (({2, 4, 5, 6} : Finset (Fin 8)).filter (· < v)).card :=
      fun v ↦ by simp [leftPos, shift, hexp]
    have hright : ∀ v : Fin 8, (rightPos hk exampleP v).val =
        v.val + (({2, 4, 5, 6} : Finset (Fin 8)).filter (· < v)).card +
          (if v ∈ ({2, 4, 5, 6} : Finset (Fin 8)) then 1 else 0) :=
      fun v ↦ by simp [rightPos, shift, hexp]
    simp only [hleft, hright]; clear hk hin hlast hexp hleft hright; revert a b; decide
  have heq : equivPCT 8 5 (by decide) exampleM = exampleP := by
    rw [equivPCT_succ_apply]
    have hp : ∀ h : 8 + (4 + 1) - 1 = (8 - 1 + 1) + (4 + 1) - 1,
        pSetCast h exampleM = exampleM := fun h ↦ pSetCast_self h exampleM
    have hc : ∀ (h : 8 - 1 + 1 = 8) (P : CTSet (8 - 1 + 1) (4 + 1)),
        ctSetCast h P = P := fun h P ↦ ctSetCast_self h P
    rw [hp, hc, ← hback_eq]
    exact forward_backward hk exampleP
  exact congrArg Subtype.val heq

open scoped MvPowerSeries.WithPiTopology in
/-- Bivariate generating function formula for the number $CT(n, k)$ of set partitions of `[n]`
with `k` arcs avoiding 1-right crossings over `MvPowerSeries (Fin 2) ℤ` (with `X 0` representing
$x$ and `X 1` representing $y$). -/
theorem thm_CT_gf :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (CTCount (n + 1) k : ℤ) •
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (n + 1) *
          MvPowerSeries.X (1 : Fin 2) ^ k)) =
      ∑' m : ℕ, (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (m + 1) *
        (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ ((m + 1).choose 2) *
        ∏ j ∈ Finset.range (m + 1),
          MvPowerSeries.invOfUnit
            (1 - (1 + MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2)) ^ j *
              (MvPowerSeries.X (0 : Fin 2) * MvPowerSeries.X (1 : Fin 2))) 1 := by
  rw [← thm_P_gf]
  refine tsum_congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pCount_add_sub_one_eq_ctCount (n + 1) k (Nat.succ_pos n)]

end MainTheoremAndExample

end Papers.arxiv_1110_0904
