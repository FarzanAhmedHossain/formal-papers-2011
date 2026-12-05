module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Xu, Sanyang Liu, "Soundness and
   completeness of the cirquent calculus system CL6 for computability logic", arXiv:1106.2272,
   https://arxiv.org/abs/1106.2272. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_2272.Syntax
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# The Cirquent Calculus System CL6 and Lemmas 1–6

This module formalizes all eight rules of **CL6** (`main.tex:166-333`) and proves Lemmas 1–6
(`main.tex:362-399`) of Wenyan Xu and Sanyang Liu, *Soundness and completeness of the cirquent
calculus system CL6 for computability logic* (`arXiv:1106.2272`).

## Main definitions

- `Papers.arxiv_1106_2272.Cirquent.axiomNeg`, `Cirquent.axiomTop`, `Cirquent.mix`
- `Papers.arxiv_1106_2272.CL6.ExchangeStep`, `CL6.WeakeningStep`, `CL6.DuplicationStep`,
  `CL6.ContractionStep`, `CL6.OrIntroStep`, `CL6.AndIntroStep`
- `Papers.arxiv_1106_2272.CL6.Provable`: inductive derivability in **CL6**.

## Main results

- `Papers.arxiv_1106_2272.CL6.lemma_1`: top-down truth preservation of all **CL6** rules
  (`main.tex:362-365`).
- `Papers.arxiv_1106_2272.CL6.lemma_2`: bottom-up truth preservation of mix, exchange,
  duplication, contraction, `∨`-introduction, and `∧`-introduction (`main.tex:367-370`).
- `Papers.arxiv_1106_2272.CL6.lemma_3`: preservation of binarity and normal binarity by
  exchange, duplication, `∨`-introduction, `∧`-introduction (both directions) and mix
  (bottom-up unconditionally, top-down for general-atom-disjoint premises), together with
  `lemma_3_mix_top_down_binary_counterexample` and `lemma_3_mix_top_down_normal_counterexample`
  (`main.tex:372-375`).
- `Papers.arxiv_1106_2272.CL6.lemma_4`: bottom-up preservation of binarity and normal
  binarity by weakening (`main.tex:377-379`).
- `Papers.arxiv_1106_2272.CL6.lemma_5`: closure of **CL6** provability under substitution
  (`main.tex:381-390`).
- `Papers.arxiv_1106_2272.CL6.lemma_6`: bidirectional preservation of binarity and normal
  binarity by contraction (`main.tex:392-399`).
- `Papers.arxiv_1106_2272.CL6.cl6_provable_elem_contraction`: warm-up derivation of
  `p → p ∧ p` (`main.tex:330-332`).
-/

public section

namespace Papers.arxiv_1106_2272

universe u v

/-- Adjacent transposition of indices `i` and `i + 1`. -/
def swapAdjNat (i k : ℕ) : ℕ :=
  if k = i then i + 1 else if k = i + 1 then i else k

/-- Shift indices `≥ i` upward by `1` to make room for an insertion at `i`. -/
def shiftUp (i k : ℕ) : ℕ :=
  if k < i then k else k + 1

/-- Merge adjacent indices `i` and `i + 1` into `i`, shifting indices `> i + 1` down by `1`. -/
def mergeDown (i k : ℕ) : ℕ :=
  if k ≤ i then k else k - 1

/-- Group transformation for bottom-up `∨`-introduction at pool index `i`. -/
def expandOrGroup (i : ℕ) (g : Finset ℕ) : Finset ℕ :=
  g.image (shiftUp (i + 1)) ∪ if i ∈ g then {i + 1} else ∅

/-- Group transformation for bottom-up `∧`-introduction at pool index `i`. -/
def expandAndGroup (i : ℕ) (g : Finset ℕ) : List (Finset ℕ) :=
  if i ∈ g then
    [g.image (shiftUp (i + 1)), (g.erase i).image (shiftUp (i + 1)) ∪ {i + 1}]
  else
    [g.image (shiftUp (i + 1))]

theorem swapAdjNat_apply (i k : ℕ) :
    swapAdjNat i k = if k = i then i + 1 else if k = i + 1 then i else k := by rfl

theorem shiftUp_apply (i k : ℕ) :
    shiftUp i k = if k < i then k else k + 1 := by rfl

theorem mergeDown_apply (i k : ℕ) :
    mergeDown i k = if k ≤ i then k else k - 1 := by rfl

theorem expandOrGroup_eq (i : ℕ) (g : Finset ℕ) :
    expandOrGroup i g = g.image (shiftUp (i + 1)) ∪ if i ∈ g then {i + 1} else ∅ := by rfl

theorem expandAndGroup_eq (i : ℕ) (g : Finset ℕ) :
    expandAndGroup i g =
      if i ∈ g then
        [g.image (shiftUp (i + 1)), (g.erase i).image (shiftUp (i + 1)) ∪ {i + 1}]
      else
        [g.image (shiftUp (i + 1))] := by rfl

@[simp]
theorem swapAdjNat_invol (i k : ℕ) : swapAdjNat i (swapAdjNat i k) = k := by
  unfold swapAdjNat
  split_ifs <;> omega

theorem swapAdjNat_lt {i k n : ℕ} (hi : i + 1 < n) (hk : k < n) : swapAdjNat i k < n := by
  unfold swapAdjNat
  split_ifs <;> omega

theorem shiftUp_lt {i k n : ℕ} (hk : k < n) : shiftUp i k < n + 1 := by
  unfold shiftUp
  split_ifs <;> omega

theorem shiftUp_ne (i k : ℕ) : shiftUp i k ≠ i := by
  unfold shiftUp
  split_ifs <;> omega

theorem shiftUp_injective (i : ℕ) : Function.Injective (shiftUp i) := by
  intro a b h
  unfold shiftUp at h
  split_ifs at h <;> omega

theorem mergeDown_lt {i k n : ℕ} (hk : k < n + 1) (hi : i < n) : mergeDown i k < n := by
  unfold mergeDown
  split_ifs <;> omega

@[simp]
theorem mergeDown_shiftUp (i k : ℕ) : mergeDown i (shiftUp (i + 1) k) = k := by
  unfold mergeDown shiftUp
  split_ifs <;> omega

/-- Indexing a list after swapping adjacent elements at `pre.length` and `pre.length + 1`. -/
theorem getElem_swapAdj {α : Type*} (pre post : List α) (E F : α) {k : ℕ}
    (hk : k < (pre ++ [E, F] ++ post).length) :
    (pre ++ [F, E] ++ post)[swapAdjNat pre.length k]'(by
      have hlen : (pre ++ [F, E] ++ post).length = (pre ++ [E, F] ++ post).length := by
        simp
      rw [hlen]
      exact swapAdjNat_lt (by simp) hk) =
      (pre ++ [E, F] ++ post)[k]'hk := by
  unfold swapAdjNat
  by_cases h1 : k = pre.length
  · subst h1
    simp
  · by_cases h2 : k = pre.length + 1
    · subst h2
      simp
    · simp only [h1, ↓reduceIte, h2]
      by_cases hlt : k < pre.length
      · simp [List.getElem_append_left, hlt]
      · have hgt : pre.length + 2 ≤ k := by omega
        have h1' : ¬ k < (pre ++ [F, E]).length := by simp; omega
        have h2' : ¬ k < (pre ++ [E, F]).length := by simp; omega
        rw [List.getElem_append_right (by simpa using h1'),
          List.getElem_append_right (by simpa using h2')]
        simp

/-- Indexing a list after inserting an element at `pre.length`. -/
theorem getElem_shiftUp {α : Type*} (pre post : List α) (F : α) {k : ℕ}
    (hk : k < (pre ++ post).length) :
    (pre ++ [F] ++ post)[shiftUp pre.length k]'(by
      have hlen : (pre ++ [F] ++ post).length = (pre ++ post).length + 1 := by simp; omega
      rw [hlen]
      exact shiftUp_lt hk) =
      (pre ++ post)[k]'hk := by
  unfold shiftUp
  by_cases hlt : k < pre.length
  · simp [hlt, List.getElem_append_left]
  · simp only [hlt, ↓reduceIte]
    have hge : pre.length ≤ k := by omega
    rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_right hge]
    simp

/-- Indexing a list after merging two identical adjacent elements at `pre.length`. -/
theorem getElem_mergeDown {α : Type*} (pre post : List α) (F : α) {k : ℕ}
    (hk : k < (pre ++ [F, F] ++ post).length) :
    (pre ++ [F] ++ post)[mergeDown pre.length k]'(by
      have hlen : (pre ++ [F, F] ++ post).length = (pre ++ [F] ++ post).length + 1 := by
        simp; omega
      exact mergeDown_lt (hlen ▸ hk) (by simp)) =
      (pre ++ [F, F] ++ post)[k]'hk := by
  unfold mergeDown
  by_cases hlt : k < pre.length
  · have hle : k ≤ pre.length := by omega
    simp [hle, hlt, List.getElem_append_left]
  · by_cases heq : k = pre.length
    · subst heq
      simp
    · by_cases heq1 : k = pre.length + 1
      · subst heq1
        simp
      · have hle : ¬ k ≤ pre.length := by omega
        simp only [hle, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        have hsub : k - 1 - (pre.length + 1) = k - (pre.length + 2) := by omega
        simp [hsub]

/-- Indexing a list at `k ≠ pre.length` after replacing one element at `pre.length` by two. -/
theorem getElem_split_other {α : Type*} (pre post : List α) (C₁ E F : α) {k : ℕ}
    (hk : k < (pre ++ [C₁] ++ post).length) (hne : k ≠ pre.length) :
    (pre ++ [E, F] ++ post)[shiftUp (pre.length + 1) k]'(by
      have hlen : (pre ++ [E, F] ++ post).length = (pre ++ [C₁] ++ post).length + 1 := by
        simp; omega
      rw [hlen]
      exact shiftUp_lt hk) =
      (pre ++ [C₁] ++ post)[k]'hk := by
  unfold shiftUp
  by_cases hlt : k < pre.length
  · have hlt1 : k < pre.length + 1 := by omega
    simp [hlt1, hlt, List.getElem_append_left]
  · have hgt : pre.length + 1 ≤ k := by omega
    have hnlt : ¬ k < pre.length + 1 := by omega
    simp only [hnlt, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    have hsub : k + 1 - (pre.length + 2) = k - (pre.length + 1) := by omega
    simp [hsub]

namespace Cirquent

variable {Gen : Type u} {Elem : Type v}

/-- The second **CL6** axiom `(⟨{0, 1}⟩, ⟨F, ¬F⟩)`. -/
def axiomNeg (F : Formula Gen Elem) : Cirquent Gen Elem where
  pool := [F, F.neg]
  groups := [{0, 1}]
  groups_subset g hg i hi := by
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp

/-- The third **CL6** axiom `(⟨{0}⟩, ⟨⊤⟩)`. -/
def axiomTop : Cirquent Gen Elem where
  pool := [.top]
  groups := [{0}]
  groups_subset g hg i hi := by
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp

/-- The mix of two cirquents `C₁` and `C₂`: concatenating pools and structures with right-side
group indices shifted by `C₁.pool.length`. -/
def mix (C₁ C₂ : Cirquent Gen Elem) : Cirquent Gen Elem where
  pool := C₁.pool ++ C₂.pool
  groups := C₁.groups ++ C₂.groups.map (Finset.image (· + C₁.pool.length))
  groups_subset g hg i hi := by
    rw [List.length_append]
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g₂, hg₂, rfl⟩
    · exact Nat.lt_of_lt_of_le (C₁.groups_subset g hg i hi) (Nat.le_add_right _ _)
    · simp only [Finset.mem_image] at hi
      rcases hi with ⟨j, hj, rfl⟩
      have hlt := C₂.groups_subset g₂ hg₂ j hj
      omega

@[simp]
theorem axiomNeg_pool (F : Formula Gen Elem) : (axiomNeg F).pool = [F, F.neg] := by rfl

@[simp]
theorem axiomNeg_groups (F : Formula Gen Elem) : (axiomNeg F).groups = [{0, 1}] := by rfl

@[simp]
theorem axiomTop_pool : (axiomTop : Cirquent Gen Elem).pool = [.top] := by rfl

@[simp]
theorem axiomTop_groups : (axiomTop : Cirquent Gen Elem).groups = [{0}] := by rfl

@[simp]
theorem mix_pool (C₁ C₂ : Cirquent Gen Elem) : (C₁.mix C₂).pool = C₁.pool ++ C₂.pool := by rfl

@[simp]
theorem mix_groups (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).groups = C₁.groups ++ C₂.groups.map (Finset.image (· + C₁.pool.length)) := by rfl

@[simp]
theorem subst_empty (σ : Subst Gen Elem) :
    (Cirquent.empty : Cirquent Gen Elem).subst σ = Cirquent.empty := by
  refine Cirquent.ext ?_ ?_ <;> simp

@[simp]
theorem subst_axiomNeg (σ : Subst Gen Elem) (F : Formula Gen Elem) :
    (axiomNeg F).subst σ = axiomNeg (F.subst σ) := by
  refine Cirquent.ext ?_ ?_ <;> simp

@[simp]
theorem subst_axiomTop (σ : Subst Gen Elem) :
    (axiomTop : Cirquent Gen Elem).subst σ = axiomTop := by
  refine Cirquent.ext ?_ ?_ <;> simp

@[simp]
theorem subst_mix (σ : Subst Gen Elem) (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).subst σ = (C₁.subst σ).mix (C₂.subst σ) := by
  refine Cirquent.ext ?_ ?_ <;> simp

@[simp]
theorem posCount_mix [DecidableEq Gen] (P : Gen) (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).posCount P = C₁.posCount P + C₂.posCount P := by
  simp [posCount_eq_poolSum]

@[simp]
theorem negCount_mix [DecidableEq Gen] (P : Gen) (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).negCount P = C₁.negCount P + C₂.negCount P := by
  simp [negCount_eq_poolSum]

@[simp]
theorem genCount_mix [DecidableEq Gen] (P : Gen) (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).genCount P = C₁.genCount P + C₂.genCount P := by
  simp only [genCount_eq_add, posCount_mix, negCount_mix]
  omega

end Cirquent

namespace CL6

variable {Gen : Type u} {Elem : Type v}

/-- One step of oformula exchange: swapping two adjacent oformulas and redirecting arcs. -/
def PoolExchangeStep (prem concl : Cirquent Gen Elem) : Prop :=
  ∃ pre post E F,
    prem.pool = pre ++ [E, F] ++ post ∧
    concl.pool = pre ++ [F, E] ++ post ∧
    concl.groups = prem.groups.map (Finset.image (swapAdjNat pre.length))

/-- One step of ogroup exchange: swapping two adjacent ogroups. -/
def GroupExchangeStep (prem concl : Cirquent Gen Elem) : Prop :=
  concl.pool = prem.pool ∧
  ∃ pre post g₁ g₂,
    prem.groups = pre ++ [g₁, g₂] ++ post ∧
    concl.groups = pre ++ [g₂, g₁] ++ post

/-- One step of exchange (either oformula exchange or ogroup exchange). -/
def ExchangeStep (prem concl : Cirquent Gen Elem) : Prop :=
  PoolExchangeStep prem concl ∨ GroupExchangeStep prem concl

/-- One step of ogroup weakening: adding a new arc between an existing ogroup and an existing
oformula. -/
def GroupWeakeningStep (prem concl : Cirquent Gen Elem) : Prop :=
  concl.pool = prem.pool ∧
  ∃ pre post g i,
    i < prem.pool.length ∧
    i ∉ g ∧
    prem.groups = pre ++ [g] ++ post ∧
    concl.groups = pre ++ [insert i g] ++ post

/-- One step of pool weakening: inserting a new oformula anywhere in the pool. -/
def PoolWeakeningStep (prem concl : Cirquent Gen Elem) : Prop :=
  ∃ pre post F,
    prem.pool = pre ++ post ∧
    concl.pool = pre ++ [F] ++ post ∧
    concl.groups = prem.groups.map (Finset.image (shiftUp pre.length))

/-- One step of weakening (either ogroup weakening or pool weakening). -/
def WeakeningStep (prem concl : Cirquent Gen Elem) : Prop :=
  GroupWeakeningStep prem concl ∨ PoolWeakeningStep prem concl

/-- One step of duplication: replacing an ogroup by two adjacent identical copies. -/
def DuplicationStep (prem concl : Cirquent Gen Elem) : Prop :=
  concl.pool = prem.pool ∧
  ∃ pre post g,
    prem.groups = pre ++ [g] ++ post ∧
    concl.groups = pre ++ [g, g] ++ post

/-- One step of contraction: merging two adjacent identical elementary oformulas and
redirecting all arcs pointing to either occurrence to the merged occurrence. -/
def ContractionStep (prem concl : Cirquent Gen Elem) : Prop :=
  ∃ pre post F,
    F.IsElementary ∧
    prem.pool = pre ++ [F, F] ++ post ∧
    concl.pool = pre ++ [F] ++ post ∧
    concl.groups = prem.groups.map (Finset.image (mergeDown pre.length))

/-- One step of `∨`-introduction (described bottom-up from `concl` to `prem`). -/
def OrIntroStep (prem concl : Cirquent Gen Elem) : Prop :=
  ∃ pre post E F,
    (∃ g ∈ concl.groups, pre.length ∈ g) ∧
    concl.pool = pre ++ [.or E F] ++ post ∧
    prem.pool = pre ++ [E, F] ++ post ∧
    prem.groups = concl.groups.map (expandOrGroup pre.length)

/-- One step of `∧`-introduction (described bottom-up from `concl` to `prem`). -/
def AndIntroStep (prem concl : Cirquent Gen Elem) : Prop :=
  ∃ pre post E F,
    (∃ g ∈ concl.groups, pre.length ∈ g) ∧
    concl.pool = pre ++ [.and E F] ++ post ∧
    prem.pool = pre ++ [E, F] ++ post ∧
    prem.groups = concl.groups.flatMap (expandAndGroup pre.length)

theorem poolExchangeStep_iff (prem concl : Cirquent Gen Elem) :
    PoolExchangeStep prem concl ↔
      ∃ pre post E F,
        prem.pool = pre ++ [E, F] ++ post ∧
        concl.pool = pre ++ [F, E] ++ post ∧
        concl.groups = prem.groups.map (Finset.image (swapAdjNat pre.length)) := by rfl

theorem groupExchangeStep_iff (prem concl : Cirquent Gen Elem) :
    GroupExchangeStep prem concl ↔
      concl.pool = prem.pool ∧
      ∃ pre post g₁ g₂,
        prem.groups = pre ++ [g₁, g₂] ++ post ∧
        concl.groups = pre ++ [g₂, g₁] ++ post := by rfl

theorem exchangeStep_iff (prem concl : Cirquent Gen Elem) :
    ExchangeStep prem concl ↔
      PoolExchangeStep prem concl ∨ GroupExchangeStep prem concl := by rfl

theorem groupWeakeningStep_iff (prem concl : Cirquent Gen Elem) :
    GroupWeakeningStep prem concl ↔
      concl.pool = prem.pool ∧
      ∃ pre post g i,
        i < prem.pool.length ∧
        i ∉ g ∧
        prem.groups = pre ++ [g] ++ post ∧
        concl.groups = pre ++ [insert i g] ++ post := by rfl

theorem poolWeakeningStep_iff (prem concl : Cirquent Gen Elem) :
    PoolWeakeningStep prem concl ↔
      ∃ pre post F,
        prem.pool = pre ++ post ∧
        concl.pool = pre ++ [F] ++ post ∧
        concl.groups = prem.groups.map (Finset.image (shiftUp pre.length)) := by rfl

theorem weakeningStep_iff (prem concl : Cirquent Gen Elem) :
    WeakeningStep prem concl ↔
      GroupWeakeningStep prem concl ∨ PoolWeakeningStep prem concl := by rfl

theorem duplicationStep_iff (prem concl : Cirquent Gen Elem) :
    DuplicationStep prem concl ↔
      concl.pool = prem.pool ∧
      ∃ pre post g,
        prem.groups = pre ++ [g] ++ post ∧
        concl.groups = pre ++ [g, g] ++ post := by rfl

theorem contractionStep_iff (prem concl : Cirquent Gen Elem) :
    ContractionStep prem concl ↔
      ∃ pre post F,
        F.IsElementary ∧
        prem.pool = pre ++ [F, F] ++ post ∧
        concl.pool = pre ++ [F] ++ post ∧
        concl.groups = prem.groups.map (Finset.image (mergeDown pre.length)) := by rfl

theorem orIntroStep_iff (prem concl : Cirquent Gen Elem) :
    OrIntroStep prem concl ↔
      ∃ pre post E F,
        (∃ g ∈ concl.groups, pre.length ∈ g) ∧
        concl.pool = pre ++ [.or E F] ++ post ∧
        prem.pool = pre ++ [E, F] ++ post ∧
        prem.groups = concl.groups.map (expandOrGroup pre.length) := by rfl

theorem andIntroStep_iff (prem concl : Cirquent Gen Elem) :
    AndIntroStep prem concl ↔
      ∃ pre post E F,
        (∃ g ∈ concl.groups, pre.length ∈ g) ∧
        concl.pool = pre ++ [.and E F] ++ post ∧
        prem.pool = pre ++ [E, F] ++ post ∧
        prem.groups = concl.groups.flatMap (expandAndGroup pre.length) := by rfl

/-- Provability of a cirquent in the cirquent calculus system **CL6** (`main.tex:166-200`). -/
inductive Provable : Cirquent Gen Elem → Prop where
  /-- Empty cirquent axiom. -/
  | axiom_empty : Provable Cirquent.empty
  /-- Opposite-formula axiom `(⟨{0, 1}⟩, ⟨F, ¬F⟩)`. -/
  | axiom_neg (F : Formula Gen Elem) : Provable (Cirquent.axiomNeg F)
  /-- Logical-truth axiom `(⟨{0}⟩, ⟨⊤⟩)`. -/
  | axiom_top : Provable Cirquent.axiomTop
  /-- Mix rule (M). -/
  | mix {C₁ C₂ : Cirquent Gen Elem} : Provable C₁ → Provable C₂ → Provable (C₁.mix C₂)
  /-- Exchange rule (E): oformula or ogroup exchange. -/
  | exchange {prem concl : Cirquent Gen Elem} :
      ExchangeStep prem concl → Provable prem → Provable concl
  /-- Weakening rule (W): ogroup or pool weakening. -/
  | weakening {prem concl : Cirquent Gen Elem} :
      WeakeningStep prem concl → Provable prem → Provable concl
  /-- Duplication rule (D). -/
  | duplication {prem concl : Cirquent Gen Elem} :
      DuplicationStep prem concl → Provable prem → Provable concl
  /-- Contraction rule (C), restricted to elementary formulas. -/
  | contraction {prem concl : Cirquent Gen Elem} :
      ContractionStep prem concl → Provable prem → Provable concl
  /-- `∨`-introduction rule (`∨`). -/
  | or_intro {prem concl : Cirquent Gen Elem} :
      OrIntroStep prem concl → Provable prem → Provable concl
  /-- `∧`-introduction rule (`∧`). -/
  | and_intro {prem concl : Cirquent Gen Elem} :
      AndIntroStep prem concl → Provable prem → Provable concl

/-! ### Truth preservation (Lemmas 1 and 2) -/

theorem isTrue_empty (M : Model Gen Elem) : (Cirquent.empty : Cirquent Gen Elem).IsTrue M := by
  rw [Cirquent.isTrue_iff]
  intro g hg
  simp at hg

theorem isTrue_axiomNeg (M : Model Gen Elem) (F : Formula Gen Elem) :
    (Cirquent.axiomNeg F).IsTrue M := by
  rw [Cirquent.isTrue_iff]
  intro g hg
  simp only [Cirquent.axiomNeg_groups, List.mem_singleton] at hg
  subst hg
  rw [Cirquent.groupTrue_iff]
  by_cases hF : F.eval M = true
  · exact ⟨0, by simp, by simp, hF⟩
  · refine ⟨1, by simp, by simp, ?_⟩
    simp [hF]

theorem isTrue_axiomTop (M : Model Gen Elem) :
    (Cirquent.axiomTop : Cirquent Gen Elem).IsTrue M := by
  rw [Cirquent.isTrue_iff]
  intro g hg
  simp only [Cirquent.axiomTop_groups, List.mem_singleton] at hg
  subst hg
  rw [Cirquent.groupTrue_iff]
  exact ⟨0, by simp, by simp, by simp⟩

theorem isTrue_mix_iff (M : Model Gen Elem) (C₁ C₂ : Cirquent Gen Elem) :
    (C₁.mix C₂).IsTrue M ↔ C₁.IsTrue M ∧ C₂.IsTrue M := by
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  constructor
  · intro h
    refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rcases h g (by simp [hg]) with ⟨i, hi, hlt, heval⟩
      have hi1 : i < C₁.pool.length := C₁.groups_subset g hg i hi
      refine ⟨i, hi, hi1, ?_⟩
      simpa [Cirquent.mix_pool, List.getElem_append_left hi1] using heval
    · rcases h (g.image (· + C₁.pool.length))
        (by
          simp only [Cirquent.mix_groups, List.mem_append, List.mem_map]
          exact Or.inr ⟨g, hg, rfl⟩)
        with ⟨k, hk, hlt, heval⟩
      simp only [Finset.mem_image] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hj2 : j < C₂.pool.length := C₂.groups_subset g hg j hj
      refine ⟨j, hj, hj2, ?_⟩
      have hge : C₁.pool.length ≤ j + C₁.pool.length := Nat.le_add_left _ _
      simpa [Cirquent.mix_pool, List.getElem_append_right hge] using heval
  · rintro ⟨h₁, h₂⟩ g hg
    simp only [Cirquent.mix_groups, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g₂, hg₂, rfl⟩
    · rcases h₁ g hg with ⟨i, hi, hlt, heval⟩
      refine ⟨i, hi, by simp; omega, ?_⟩
      simpa [Cirquent.mix_pool, List.getElem_append_left hlt] using heval
    · rcases h₂ g₂ hg₂ with ⟨j, hj, hlt, heval⟩
      refine ⟨j + C₁.pool.length, Finset.mem_image_of_mem _ hj, by simp; omega, ?_⟩
      have hge : C₁.pool.length ≤ j + C₁.pool.length := Nat.le_add_left _ _
      simpa [Cirquent.mix_pool, List.getElem_append_right hge] using heval

private theorem isTrue_iff_of_poolMap (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (f : ℕ → ℕ)
    (hcg : concl.groups = prem.groups.map (fun g ↦ g.image f))
    (hbound : ∀ {i}, i < prem.pool.length → f i < concl.pool.length)
    (hget : ∀ {i} (hi : i < prem.pool.length),
      concl.pool[f i]'(hbound hi) = prem.pool[i]'hi) :
    concl.IsTrue M ↔ prem.IsTrue M := by
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  constructor <;> intro ht g hg
  · rcases ht (g.image f) (by rw [hcg]; exact List.mem_map_of_mem hg) with ⟨k, hk, hlt, heval⟩
    simp only [Finset.mem_image] at hk
    rcases hk with ⟨i, hi, rfl⟩
    have hi_lt : i < prem.pool.length := prem.groups_subset g hg i hi
    exact ⟨i, hi, hi_lt, by simpa [hget hi_lt] using heval⟩
  · rw [hcg, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    rcases ht g₀ hg₀ with ⟨i, hi, hlt, heval⟩
    exact ⟨f i, Finset.mem_image_of_mem _ hi, hbound hlt, by simpa [hget hlt] using heval⟩

theorem isTrue_poolExchange_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : PoolExchangeStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨pre, post, E, F, hpp, hcp, hcg⟩
  refine isTrue_iff_of_poolMap M (swapAdjNat pre.length) hcg (fun hi ↦ ?_) (fun hi ↦ ?_)
  · rw [hcp]
    have hlen : (pre ++ [F, E] ++ post).length = (pre ++ [E, F] ++ post).length := by simp
    rw [hlen]
    exact swapAdjNat_lt (by simp) (hpp ▸ hi)
  · have hget := getElem_swapAdj pre post E F (hpp ▸ hi)
    simpa [hpp, hcp] using hget

theorem isTrue_groupExchange_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : GroupExchangeStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨hpool, pre, post, g₁, g₂, hpg, hcg⟩
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  have hmem : ∀ g, g ∈ concl.groups ↔ g ∈ prem.groups := by
    intro g
    rw [hcg, hpg]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  constructor <;> intro ht g hg
  · rcases ht g ((hmem g).mpr hg) with ⟨i, hi, hlt, heval⟩
    exact ⟨i, hi, hpool ▸ hlt, by simpa [hpool] using heval⟩
  · rcases ht g ((hmem g).mp hg) with ⟨i, hi, hlt, heval⟩
    exact ⟨i, hi, hpool.symm ▸ hlt, by simpa [hpool] using heval⟩

theorem isTrue_exchange_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : ExchangeStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with h | h
  · exact isTrue_poolExchange_iff M h
  · exact isTrue_groupExchange_iff M h

theorem isTrue_of_groupWeakening (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : GroupWeakeningStep prem concl) (ht : prem.IsTrue M) : concl.IsTrue M := by
  rcases h with ⟨hpool, pre, post, g₀, i, _, _, hpg, hcg⟩
  rw [Cirquent.isTrue_iff] at ht ⊢
  intro g hg
  rw [Cirquent.groupTrue_iff]
  rw [hcg] at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg | rfl) | hg
  · rcases (Cirquent.groupTrue_iff M prem g).mp (ht g (by rw [hpg]; simp [hg]))
      with ⟨k, hk, hlt, heval⟩
    exact ⟨k, hk, hpool.symm ▸ hlt, by simpa [hpool] using heval⟩
  · rcases (Cirquent.groupTrue_iff M prem g₀).mp (ht g₀ (by rw [hpg]; simp))
      with ⟨k, hk, hlt, heval⟩
    exact ⟨k, Finset.mem_insert_of_mem hk, hpool.symm ▸ hlt, by simpa [hpool] using heval⟩
  · rcases (Cirquent.groupTrue_iff M prem g).mp (ht g (by rw [hpg]; simp [hg]))
      with ⟨k, hk, hlt, heval⟩
    exact ⟨k, hk, hpool.symm ▸ hlt, by simpa [hpool] using heval⟩

theorem isTrue_poolWeakening_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : PoolWeakeningStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨pre, post, F, hpp, hcp, hcg⟩
  refine isTrue_iff_of_poolMap M (shiftUp pre.length) hcg (fun hi ↦ ?_) (fun hi ↦ ?_)
  · rw [hcp]
    have hlen : (pre ++ [F] ++ post).length = (pre ++ post).length + 1 := by simp; omega
    rw [hlen]
    exact shiftUp_lt (hpp ▸ hi)
  · have hget := getElem_shiftUp pre post F (hpp ▸ hi)
    simpa [hpp, hcp] using hget

theorem isTrue_of_weakening (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : WeakeningStep prem concl) (ht : prem.IsTrue M) : concl.IsTrue M := by
  rcases h with h | h
  · exact isTrue_of_groupWeakening M h ht
  · exact (isTrue_poolWeakening_iff M h).mpr ht

theorem isTrue_duplication_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : DuplicationStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨hpool, pre, post, g₀, hpg, hcg⟩
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  have hmem : ∀ g, g ∈ concl.groups ↔ g ∈ prem.groups := by
    intro g
    rw [hcg, hpg]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  constructor <;> intro ht g hg
  · rcases ht g ((hmem g).mpr hg) with ⟨i, hi, hlt, heval⟩
    exact ⟨i, hi, hpool ▸ hlt, by simpa [hpool] using heval⟩
  · rcases ht g ((hmem g).mp hg) with ⟨i, hi, hlt, heval⟩
    exact ⟨i, hi, hpool.symm ▸ hlt, by simpa [hpool] using heval⟩

theorem isTrue_contraction_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : ContractionStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨pre, post, F, _, hpp, hcp, hcg⟩
  refine isTrue_iff_of_poolMap M (mergeDown pre.length) hcg (fun hi ↦ ?_) (fun hi ↦ ?_)
  · rw [hcp]
    have hlen : (pre ++ [F, F] ++ post).length = (pre ++ [F] ++ post).length + 1 := by
      simp; omega
    exact mergeDown_lt (hlen ▸ hpp ▸ hi) (by simp)
  · have hget := getElem_mergeDown pre post F (hpp ▸ hi)
    simpa [hpp, hcp] using hget

theorem isTrue_orIntro_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : OrIntroStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨pre, post, E, F, _, hcp, hpp, hpg⟩
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  have hlen_p : prem.pool.length = concl.pool.length + 1 := by rw [hpp, hcp]; simp; omega
  have hE : (prem.pool[pre.length]'(by rw [hpp]; simp)) = E := by simp [hpp]
  have hF : (prem.pool[pre.length + 1]'(by rw [hpp]; simp)) = F := by
    simp [hpp]
  have hEF : (concl.pool[pre.length]'(by rw [hcp]; simp)) = Formula.or E F := by simp [hcp]
  constructor
  · intro ht g' hg'
    rw [hpg, List.mem_map] at hg'
    rcases hg' with ⟨g, hg, rfl⟩
    rcases ht g hg with ⟨k, hk, hlt, heval⟩
    by_cases hkeq : k = pre.length
    · subst hkeq
      have hor : E.eval M = true ∨ F.eval M = true := by
        have : (Formula.or E F).eval M = true := by simpa [hEF] using heval
        simpa [Formula.eval_or, Bool.or_eq_true] using this
      rcases hor with hEv | hFv
      · refine ⟨pre.length, ?_, by rw [hpp]; simp, by simpa [hE] using hEv⟩
        simp only [expandOrGroup, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨pre.length, hk, by simp [shiftUp]⟩
      · refine ⟨pre.length + 1, ?_, by rw [hpp]; simp, by simpa [hF] using hFv⟩
        simp only [expandOrGroup, Finset.mem_union, hk, ↓reduceIte, Finset.mem_singleton]
        exact Or.inr trivial
    · have hk_lt : k < (pre ++ [Formula.or E F] ++ post).length := hcp ▸ hlt
      have hsh_lt : shiftUp (pre.length + 1) k < prem.pool.length := by
        rw [hlen_p]; exact shiftUp_lt hlt
      refine ⟨shiftUp (pre.length + 1) k, ?_, hsh_lt, ?_⟩
      · simp only [expandOrGroup, Finset.mem_union]
        exact Or.inl (Finset.mem_image_of_mem _ hk)
      · have hget := getElem_split_other pre post (Formula.or E F) E F hk_lt hkeq
        convert heval using 2
        simpa [hpp, hcp] using hget
  · intro ht g hg
    rcases ht (expandOrGroup pre.length g) (by rw [hpg]; exact List.mem_map_of_mem hg)
      with ⟨j, hj, hlt, heval⟩
    simp only [expandOrGroup, Finset.mem_union, Finset.mem_image] at hj
    rcases hj with ⟨k, hk, rfl⟩ | hj
    · by_cases hkeq : k = pre.length
      · subst hkeq
        have hEv : E.eval M = true := by
          have hsh : shiftUp (pre.length + 1) pre.length = pre.length := by simp [shiftUp]
          simpa [hsh, hE] using heval
        refine ⟨pre.length, hk, by rw [hcp]; simp, ?_⟩
        simp [hEF, hEv]
      · have hk_lt : k < (pre ++ [Formula.or E F] ++ post).length :=
          hcp ▸ concl.groups_subset g hg k hk
        refine ⟨k, hk, hcp.symm ▸ hk_lt, ?_⟩
        have hget := getElem_split_other pre post (Formula.or E F) E F hk_lt hkeq
        convert heval using 2
        symm
        simpa [hpp, hcp] using hget
    · split_ifs at hj with hin
      · simp only [Finset.mem_singleton] at hj
        subst hj
        have hFv : F.eval M = true := by simpa [hF] using heval
        refine ⟨pre.length, hin, by rw [hcp]; simp, ?_⟩
        simp [hEF, hFv]
      · simp at hj

theorem isTrue_andIntro_iff (M : Model Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : AndIntroStep prem concl) : concl.IsTrue M ↔ prem.IsTrue M := by
  rcases h with ⟨pre, post, E, F, _, hcp, hpp, hpg⟩
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff]
  have hlen_p : prem.pool.length = concl.pool.length + 1 := by rw [hpp, hcp]; simp; omega
  have hE : (prem.pool[pre.length]'(by rw [hpp]; simp)) = E := by simp [hpp]
  have hF : (prem.pool[pre.length + 1]'(by rw [hpp]; simp)) = F := by
    simp [hpp]
  have hEF : (concl.pool[pre.length]'(by rw [hcp]; simp)) = Formula.and E F := by simp [hcp]
  constructor
  · intro ht g' hg'
    rw [hpg, List.mem_flatMap] at hg'
    rcases hg' with ⟨g, hg, hg'⟩
    rcases ht g hg with ⟨k, hk, hlt, heval⟩
    by_cases hin : pre.length ∈ g
    · simp only [expandAndGroup, hin, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl
      · by_cases hkeq : k = pre.length
        · subst hkeq
          have hand : E.eval M = true ∧ F.eval M = true := by
            have : (Formula.and E F).eval M = true := by simpa [hEF] using heval
            simpa [Formula.eval_and, Bool.and_eq_true] using this
          refine ⟨pre.length, ?_, by rw [hpp]; simp, by simpa [hE] using hand.1⟩
          exact Finset.mem_image.mpr ⟨pre.length, hin, by simp [shiftUp]⟩
        · have hk_lt : k < (pre ++ [Formula.and E F] ++ post).length := hcp ▸ hlt
          refine ⟨shiftUp (pre.length + 1) k, Finset.mem_image_of_mem _ hk,
            hlen_p ▸ shiftUp_lt hlt, ?_⟩
          have hget := getElem_split_other pre post (Formula.and E F) E F hk_lt hkeq
          convert heval using 2
          simpa [hpp, hcp] using hget
      · by_cases hkeq : k = pre.length
        · subst hkeq
          have hand : E.eval M = true ∧ F.eval M = true := by
            have : (Formula.and E F).eval M = true := by simpa [hEF] using heval
            simpa [Formula.eval_and, Bool.and_eq_true] using this
          exact ⟨pre.length + 1, Finset.mem_union_right _ (Finset.mem_singleton_self _),
            by rw [hpp]; simp, by simpa [hF] using hand.2⟩
        · have hk_lt : k < (pre ++ [Formula.and E F] ++ post).length := hcp ▸ hlt
          refine ⟨shiftUp (pre.length + 1) k,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hkeq, hk⟩)),
            hlen_p ▸ shiftUp_lt hlt, ?_⟩
          have hget := getElem_split_other pre post (Formula.and E F) E F hk_lt hkeq
          convert heval using 2
          simpa [hpp, hcp] using hget
    · simp only [expandAndGroup, hin, ↓reduceIte, List.mem_singleton] at hg'
      subst hg'
      have hkeq : k ≠ pre.length := fun heq ↦ hin (heq ▸ hk)
      have hk_lt : k < (pre ++ [Formula.and E F] ++ post).length := hcp ▸ hlt
      refine ⟨shiftUp (pre.length + 1) k, Finset.mem_image_of_mem _ hk,
        hlen_p ▸ shiftUp_lt hlt, ?_⟩
      have hget := getElem_split_other pre post (Formula.and E F) E F hk_lt hkeq
      convert heval using 2
      simpa [hpp, hcp] using hget
  · intro ht g hg
    by_cases hin : pre.length ∈ g
    · have hE_mem : g.image (shiftUp (pre.length + 1)) ∈ prem.groups := by
        rw [hpg, List.mem_flatMap]
        exact ⟨g, hg, by simp [expandAndGroup, hin]⟩
      have hF_mem : (g.erase pre.length).image (shiftUp (pre.length + 1)) ∪ {pre.length + 1} ∈
          prem.groups := by
        rw [hpg, List.mem_flatMap]
        exact ⟨g, hg, by simp [expandAndGroup, hin]⟩
      rcases ht _ hE_mem with ⟨j₁, hj₁, hlt₁, heval₁⟩
      rcases ht _ hF_mem with ⟨j₂, hj₂, hlt₂, heval₂⟩
      simp only [Finset.mem_image] at hj₁
      rcases hj₁ with ⟨k₁, hk₁, rfl⟩
      by_cases hk₁_eq : k₁ = pre.length
      · subst hk₁_eq
        have hEv : E.eval M = true := by
          have hsh : shiftUp (pre.length + 1) pre.length = pre.length := by simp [shiftUp]
          simpa [hsh, hE] using heval₁
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
          Finset.mem_singleton] at hj₂
        rcases hj₂ with ⟨k₂, ⟨hk₂_ne, hk₂⟩, rfl⟩ | rfl
        · have hk₂_lt : k₂ < (pre ++ [Formula.and E F] ++ post).length :=
            hcp ▸ concl.groups_subset g hg k₂ hk₂
          refine ⟨k₂, hk₂, hcp.symm ▸ hk₂_lt, ?_⟩
          have hget := getElem_split_other pre post (Formula.and E F) E F hk₂_lt hk₂_ne
          convert heval₂ using 2
          symm
          simpa [hpp, hcp] using hget
        · have hFv : F.eval M = true := by simpa [hF] using heval₂
          refine ⟨pre.length, hin, by rw [hcp]; simp, ?_⟩
          simp [hEF, hEv, hFv]
      · have hk₁_lt : k₁ < (pre ++ [Formula.and E F] ++ post).length :=
          hcp ▸ concl.groups_subset g hg k₁ hk₁
        refine ⟨k₁, hk₁, hcp.symm ▸ hk₁_lt, ?_⟩
        have hget := getElem_split_other pre post (Formula.and E F) E F hk₁_lt hk₁_eq
        convert heval₁ using 2
        symm
        simpa [hpp, hcp] using hget
    · have hmem : g.image (shiftUp (pre.length + 1)) ∈ prem.groups := by
        rw [hpg, List.mem_flatMap]
        exact ⟨g, hg, by simp [expandAndGroup, hin]⟩
      rcases ht _ hmem with ⟨j, hj, hlt, heval⟩
      simp only [Finset.mem_image] at hj
      rcases hj with ⟨k, hk, rfl⟩
      have hkeq : k ≠ pre.length := fun heq ↦ hin (heq ▸ hk)
      have hk_lt : k < (pre ++ [Formula.and E F] ++ post).length :=
        hcp ▸ concl.groups_subset g hg k hk
      refine ⟨k, hk, hcp.symm ▸ hk_lt, ?_⟩
      have hget := getElem_split_other pre post (Formula.and E F) E F hk_lt hkeq
      convert heval using 2
      symm
      simpa [hpp, hcp] using hget

/-- **Lemma 1** (`main.tex:362-365`): All rules of **CL6** preserve truth in the top-down
direction, and in particular axioms are tautologies. -/
theorem lemma_1 (M : Model Gen Elem) :
    (Cirquent.empty : Cirquent Gen Elem).IsTrue M ∧
    (∀ F : Formula Gen Elem, (Cirquent.axiomNeg F).IsTrue M) ∧
    (Cirquent.axiomTop : Cirquent Gen Elem).IsTrue M ∧
    (∀ C₁ C₂ : Cirquent Gen Elem, C₁.IsTrue M → C₂.IsTrue M → (C₁.mix C₂).IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, ExchangeStep prem concl → prem.IsTrue M → concl.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, WeakeningStep prem concl → prem.IsTrue M → concl.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem,
      DuplicationStep prem concl → prem.IsTrue M → concl.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem,
      ContractionStep prem concl → prem.IsTrue M → concl.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, OrIntroStep prem concl → prem.IsTrue M → concl.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, AndIntroStep prem concl → prem.IsTrue M → concl.IsTrue M) :=
  ⟨isTrue_empty M, isTrue_axiomNeg M, isTrue_axiomTop M,
    fun C₁ C₂ h₁ h₂ ↦ (isTrue_mix_iff M C₁ C₂).mpr ⟨h₁, h₂⟩,
    fun _ _ h ht ↦ (isTrue_exchange_iff M h).mpr ht,
    fun _ _ h ht ↦ isTrue_of_weakening M h ht,
    fun _ _ h ht ↦ (isTrue_duplication_iff M h).mpr ht,
    fun _ _ h ht ↦ (isTrue_contraction_iff M h).mpr ht,
    fun _ _ h ht ↦ (isTrue_orIntro_iff M h).mpr ht,
    fun _ _ h ht ↦ (isTrue_andIntro_iff M h).mpr ht⟩

/-- Corollary of Lemma 1: every **CL6**-provable cirquent is a tautology. -/
theorem provable_isTautology {C : Cirquent Gen Elem} (h : Provable C) : C.IsTautology := by
  rw [Cirquent.isTautology_iff]
  induction h with
  | axiom_empty => exact fun M ↦ isTrue_empty M
  | axiom_neg F => exact fun M ↦ isTrue_axiomNeg M F
  | axiom_top => exact fun M ↦ isTrue_axiomTop M
  | mix _ _ ih₁ ih₂ => exact fun M ↦ (isTrue_mix_iff M _ _).mpr ⟨ih₁ M, ih₂ M⟩
  | exchange hstep _ ih => exact fun M ↦ (isTrue_exchange_iff M hstep).mpr (ih M)
  | weakening hstep _ ih => exact fun M ↦ isTrue_of_weakening M hstep (ih M)
  | duplication hstep _ ih => exact fun M ↦ (isTrue_duplication_iff M hstep).mpr (ih M)
  | contraction hstep _ ih => exact fun M ↦ (isTrue_contraction_iff M hstep).mpr (ih M)
  | or_intro hstep _ ih => exact fun M ↦ (isTrue_orIntro_iff M hstep).mpr (ih M)
  | and_intro hstep _ ih => exact fun M ↦ (isTrue_andIntro_iff M hstep).mpr (ih M)

/-- **Lemma 2** (`main.tex:367-370`): Mix, exchange, duplication, contraction, `∨`-introduction,
and `∧`-introduction preserve truth in the bottom-up direction as well. -/
theorem lemma_2 (M : Model Gen Elem) :
    (∀ C₁ C₂ : Cirquent Gen Elem, (C₁.mix C₂).IsTrue M → C₁.IsTrue M ∧ C₂.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, ExchangeStep prem concl → concl.IsTrue M → prem.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem,
      DuplicationStep prem concl → concl.IsTrue M → prem.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem,
      ContractionStep prem concl → concl.IsTrue M → prem.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, OrIntroStep prem concl → concl.IsTrue M → prem.IsTrue M) ∧
    (∀ prem concl : Cirquent Gen Elem, AndIntroStep prem concl → concl.IsTrue M → prem.IsTrue M) :=
  ⟨fun C₁ C₂ h ↦ (isTrue_mix_iff M C₁ C₂).mp h,
    fun _ _ h ht ↦ (isTrue_exchange_iff M h).mp ht,
    fun _ _ h ht ↦ (isTrue_duplication_iff M h).mp ht,
    fun _ _ h ht ↦ (isTrue_contraction_iff M h).mp ht,
    fun _ _ h ht ↦ (isTrue_orIntro_iff M h).mp ht,
    fun _ _ h ht ↦ (isTrue_andIntro_iff M h).mp ht⟩

/-! ### Binarity and normal binarity preservation (Lemmas 3, 4, and 6) -/

section Binarity

variable [DecidableEq Gen]

theorem counts_eq_of_exchangeStep {prem concl : Cirquent Gen Elem}
    (h : ExchangeStep prem concl) (P : Gen) :
    concl.posCount P = prem.posCount P ∧ concl.negCount P = prem.negCount P := by
  rcases h with ⟨pre, post, E, F, hpp, hcp, _⟩ | ⟨hpool, _⟩
  · constructor
    · simp only [Cirquent.posCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
        Cirquent.poolSum_cons, Cirquent.poolSum_nil]
      omega
    · simp only [Cirquent.negCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
        Cirquent.poolSum_cons, Cirquent.poolSum_nil]
      omega
  · simp [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, hpool]

theorem counts_eq_of_duplicationStep {prem concl : Cirquent Gen Elem}
    (h : DuplicationStep prem concl) (P : Gen) :
    concl.posCount P = prem.posCount P ∧ concl.negCount P = prem.negCount P := by
  simp [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, h.1]

theorem counts_eq_of_orIntroStep {prem concl : Cirquent Gen Elem}
    (h : OrIntroStep prem concl) (P : Gen) :
    concl.posCount P = prem.posCount P ∧ concl.negCount P = prem.negCount P := by
  rcases h with ⟨pre, post, E, F, _, hcp, hpp, _⟩
  constructor
  · simp only [Cirquent.posCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, Formula.posCount_or]
    omega
  · simp only [Cirquent.negCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, Formula.negCount_or]
    omega

theorem counts_eq_of_andIntroStep {prem concl : Cirquent Gen Elem}
    (h : AndIntroStep prem concl) (P : Gen) :
    concl.posCount P = prem.posCount P ∧ concl.negCount P = prem.negCount P := by
  rcases h with ⟨pre, post, E, F, _, hcp, hpp, _⟩
  constructor
  · simp only [Cirquent.posCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, Formula.posCount_and]
    omega
  · simp only [Cirquent.negCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, Formula.negCount_and]
    omega

theorem counts_eq_of_contractionStep {prem concl : Cirquent Gen Elem}
    (h : ContractionStep prem concl) (P : Gen) :
    concl.posCount P = prem.posCount P ∧ concl.negCount P = prem.negCount P := by
  rcases h with ⟨pre, post, F, hElem, hpp, hcp, _⟩
  have hp := Formula.posCount_eq_zero_of_isElementary hElem P
  have hn := Formula.negCount_eq_zero_of_isElementary hElem P
  constructor
  · simp only [Cirquent.posCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, hp, Nat.zero_add]
  · simp only [Cirquent.negCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
      Cirquent.poolSum_cons, Cirquent.poolSum_nil, hn, Nat.zero_add]

theorem counts_le_of_weakeningStep {prem concl : Cirquent Gen Elem}
    (h : WeakeningStep prem concl) (P : Gen) :
    prem.posCount P ≤ concl.posCount P ∧ prem.negCount P ≤ concl.negCount P := by
  rcases h with ⟨hpool, _⟩ | ⟨pre, post, F, hpp, hcp, _⟩
  · simp [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, hpool]
  · constructor
    · simp only [Cirquent.posCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
        Cirquent.poolSum_cons, Cirquent.poolSum_nil]
      omega
    · simp only [Cirquent.negCount_eq_poolSum, hpp, hcp, Cirquent.poolSum_append,
        Cirquent.poolSum_cons, Cirquent.poolSum_nil]
      omega

private theorem binary_and_normal_iff_of_counts_eq {A B : Cirquent Gen Elem}
    (h : ∀ P : Gen, A.posCount P = B.posCount P ∧ A.negCount P = B.negCount P) :
    (A.IsBinary ↔ B.IsBinary) ∧ (A.IsNormalBinary ↔ B.IsNormalBinary) := by
  constructor
  · simp only [Cirquent.isBinary_iff, Cirquent.genCount_eq_add]
    constructor <;> intro hbin P <;> have := h P <;> have := hbin P <;> omega
  · simp only [Cirquent.isNormalBinary_iff]
    constructor <;> intro hnorm P <;> have := h P <;> have := hnorm P <;> omega

theorem isBinary_of_mix_bottom_up {C₁ C₂ : Cirquent Gen Elem}
    (h : (C₁.mix C₂).IsBinary) : C₁.IsBinary ∧ C₂.IsBinary := by
  rw [Cirquent.isBinary_iff] at h
  rw [Cirquent.isBinary_iff, Cirquent.isBinary_iff]
  constructor <;> intro P <;> have := h P <;> simp only [Cirquent.genCount_mix] at this <;> omega

theorem isNormalBinary_of_mix_bottom_up {C₁ C₂ : Cirquent Gen Elem}
    (h : (C₁.mix C₂).IsNormalBinary) : C₁.IsNormalBinary ∧ C₂.IsNormalBinary := by
  rw [Cirquent.isNormalBinary_iff] at h
  rw [Cirquent.isNormalBinary_iff, Cirquent.isNormalBinary_iff]
  constructor <;> intro P <;> have := h P <;>
    simp only [Cirquent.posCount_mix, Cirquent.negCount_mix] at this <;> omega

theorem isBinary_mix_of_disjoint {C₁ C₂ : Cirquent Gen Elem}
    (h₁ : C₁.IsBinary) (h₂ : C₂.IsBinary) (hdisj : Disjoint C₁.genAtoms C₂.genAtoms) :
    (C₁.mix C₂).IsBinary := by
  rw [Cirquent.isBinary_iff] at h₁ h₂ ⊢
  intro P
  rw [Cirquent.genCount_mix]
  by_cases hP₁ : P ∈ C₁.genAtoms
  · have hP₂ : P ∉ C₂.genAtoms := Finset.disjoint_left.mp hdisj hP₁
    have hz : C₂.genCount P = 0 := by
      have := (Cirquent.mem_genAtoms_iff P C₂).not.mp hP₂
      omega
    have := h₁ P
    omega
  · have hz : C₁.genCount P = 0 := by
      have := (Cirquent.mem_genAtoms_iff P C₁).not.mp hP₁
      omega
    have := h₂ P
    omega

theorem isNormalBinary_mix_of_disjoint {C₁ C₂ : Cirquent Gen Elem}
    (h₁ : C₁.IsNormalBinary) (h₂ : C₂.IsNormalBinary)
    (hdisj : Disjoint C₁.genAtoms C₂.genAtoms) :
    (C₁.mix C₂).IsNormalBinary := by
  rw [Cirquent.isNormalBinary_iff] at h₁ h₂ ⊢
  intro P
  simp only [Cirquent.posCount_mix, Cirquent.negCount_mix]
  by_cases hP₁ : P ∈ C₁.genAtoms
  · have hP₂ : P ∉ C₂.genAtoms := Finset.disjoint_left.mp hdisj hP₁
    have hz : C₂.genCount P = 0 := by
      have := (Cirquent.mem_genAtoms_iff P C₂).not.mp hP₂
      omega
    rw [Cirquent.genCount_eq_add] at hz
    have := h₁ P
    omega
  · have hz : C₁.genCount P = 0 := by
      have := (Cirquent.mem_genAtoms_iff P C₁).not.mp hP₁
      omega
    rw [Cirquent.genCount_eq_add] at hz
    have := h₂ P
    omega

/-- **Lemma 3** (`main.tex:372-375`, sharp statement): Exchange, duplication, `∨`-introduction,
and `∧`-introduction preserve binarity and normal binarity in both directions; mix preserves
binarity and normal binarity bottom-up unconditionally, and top-down whenever its two premises
share no general atoms (as used in Lemma 7, `main.tex:468-471`). -/
theorem lemma_3 :
    (∀ prem concl : Cirquent Gen Elem, ExchangeStep prem concl →
      (concl.IsBinary ↔ prem.IsBinary) ∧ (concl.IsNormalBinary ↔ prem.IsNormalBinary)) ∧
    (∀ prem concl : Cirquent Gen Elem, DuplicationStep prem concl →
      (concl.IsBinary ↔ prem.IsBinary) ∧ (concl.IsNormalBinary ↔ prem.IsNormalBinary)) ∧
    (∀ prem concl : Cirquent Gen Elem, OrIntroStep prem concl →
      (concl.IsBinary ↔ prem.IsBinary) ∧ (concl.IsNormalBinary ↔ prem.IsNormalBinary)) ∧
    (∀ prem concl : Cirquent Gen Elem, AndIntroStep prem concl →
      (concl.IsBinary ↔ prem.IsBinary) ∧ (concl.IsNormalBinary ↔ prem.IsNormalBinary)) ∧
    (∀ C₁ C₂ : Cirquent Gen Elem, (C₁.mix C₂).IsBinary → C₁.IsBinary ∧ C₂.IsBinary) ∧
    (∀ C₁ C₂ : Cirquent Gen Elem, (C₁.mix C₂).IsNormalBinary →
      C₁.IsNormalBinary ∧ C₂.IsNormalBinary) ∧
    (∀ C₁ C₂ : Cirquent Gen Elem, Disjoint C₁.genAtoms C₂.genAtoms →
      C₁.IsBinary → C₂.IsBinary → (C₁.mix C₂).IsBinary) ∧
    (∀ C₁ C₂ : Cirquent Gen Elem, Disjoint C₁.genAtoms C₂.genAtoms →
      C₁.IsNormalBinary → C₂.IsNormalBinary → (C₁.mix C₂).IsNormalBinary) :=
  ⟨fun _ _ h ↦ binary_and_normal_iff_of_counts_eq (counts_eq_of_exchangeStep h),
    fun _ _ h ↦ binary_and_normal_iff_of_counts_eq (counts_eq_of_duplicationStep h),
    fun _ _ h ↦ binary_and_normal_iff_of_counts_eq (counts_eq_of_orIntroStep h),
    fun _ _ h ↦ binary_and_normal_iff_of_counts_eq (counts_eq_of_andIntroStep h),
    fun _ _ h ↦ isBinary_of_mix_bottom_up h,
    fun _ _ h ↦ isNormalBinary_of_mix_bottom_up h,
    fun _ _ hd h₁ h₂ ↦ isBinary_mix_of_disjoint h₁ h₂ hd,
    fun _ _ hd h₁ h₂ ↦ isNormalBinary_mix_of_disjoint h₁ h₂ hd⟩

/-- Counterexample showing that the literal top-down mix clause of Lemma 3 (`main.tex:372-375`)
fails for binarity without a disjoint-general-atoms condition: mixing two copies of the normal
binary axiom `(⟨{0, 1}⟩, ⟨P, ¬P⟩)` yields four occurrences of `P`. -/
theorem lemma_3_mix_top_down_binary_counterexample :
    ∃ C₁ C₂ : Cirquent ℕ ℕ,
      C₁.IsNormalBinary ∧ C₂.IsNormalBinary ∧ ¬ (C₁.mix C₂).IsBinary := by
  let A : Cirquent ℕ ℕ := Cirquent.axiomNeg (.genLit true 0)
  have hA : A.IsNormalBinary := by
    rw [Cirquent.isNormalBinary_iff]
    intro P
    simp only [A, Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum,
      Cirquent.axiomNeg_pool, Formula.neg_genLit, Bool.not_true, Cirquent.poolSum_cons,
      Cirquent.poolSum_nil, Formula.posCount_genLit_true, Formula.posCount_genLit_false,
      Formula.negCount_genLit_true, Formula.negCount_genLit_false]
    split_ifs <;> omega
  refine ⟨A, A, hA, hA, ?_⟩
  rw [Cirquent.isBinary_iff]
  intro hbin
  have hle := hbin 0
  have h4 : (A.mix A).genCount 0 = 4 := by
    simp [A, Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
      Cirquent.negCount_eq_poolSum]
  omega

/-- Counterexample showing that top-down mix without disjoint general atoms can also break
normality even while remaining binary: mixing two copies of `(⟨{0}⟩, ⟨P⟩)` gives two positive
occurrences of `P`. -/
theorem lemma_3_mix_top_down_normal_counterexample :
    ∃ C₁ C₂ : Cirquent ℕ ℕ,
      C₁.IsNormalBinary ∧ C₂.IsNormalBinary ∧ (C₁.mix C₂).IsBinary ∧
      ¬ (C₁.mix C₂).IsNormalBinary := by
  let A : Cirquent ℕ ℕ := Cirquent.ofFormula (.genLit true 0)
  have hA : A.IsNormalBinary := by
    rw [Cirquent.isNormalBinary_iff]
    intro P
    simp only [A, Cirquent.posCount_ofFormula, Cirquent.negCount_ofFormula,
      Formula.posCount_genLit_true, Formula.negCount_genLit_true]
    split_ifs <;> omega
  refine ⟨A, A, hA, hA, ?_, ?_⟩
  · rw [Cirquent.isBinary_iff]
    intro P
    simp only [A, Cirquent.genCount_mix, Cirquent.genCount_ofFormula, Formula.genCount_eq_add,
      Formula.posCount_genLit_true, Formula.negCount_genLit_true]
    split_ifs <;> omega
  · rw [Cirquent.isNormalBinary_iff]
    intro hnorm
    have hle := (hnorm 0).1
    have h2 : (A.mix A).posCount 0 = 2 := by
      simp [A, Cirquent.posCount_mix, Cirquent.posCount_ofFormula]
    omega

/-- **Lemma 4** (`main.tex:377-379`): Weakening preserves binarity and normal binarity in the
bottom-up direction. -/
theorem lemma_4 {prem concl : Cirquent Gen Elem} (h : WeakeningStep prem concl) :
    (concl.IsBinary → prem.IsBinary) ∧ (concl.IsNormalBinary → prem.IsNormalBinary) := by
  constructor
  · intro hbin
    rw [Cirquent.isBinary_iff] at hbin ⊢
    intro P
    have ⟨hp, hn⟩ := counts_le_of_weakeningStep h P
    have hc := hbin P
    rw [Cirquent.genCount_eq_add] at hc ⊢
    omega
  · intro hnorm
    rw [Cirquent.isNormalBinary_iff] at hnorm ⊢
    intro P
    have ⟨hp, hn⟩ := counts_le_of_weakeningStep h P
    have ⟨hcp, hcn⟩ := hnorm P
    omega

/-- **Lemma 6** (`main.tex:392-399`): Contraction preserves binarity and normal binarity in
both top-down and bottom-up directions. -/
theorem lemma_6 {prem concl : Cirquent Gen Elem} (h : ContractionStep prem concl) :
    (concl.IsBinary ↔ prem.IsBinary) ∧ (concl.IsNormalBinary ↔ prem.IsNormalBinary) :=
  binary_and_normal_iff_of_counts_eq (counts_eq_of_contractionStep h)

end Binarity

/-! ### Closure under substitution (Lemma 5) -/

theorem poolExchangeStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : PoolExchangeStep prem concl) : PoolExchangeStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨pre, post, E, F, hpp, hcp, hcg⟩
  refine ⟨pre.map (Formula.subst σ), post.map (Formula.subst σ), E.subst σ, F.subst σ, ?_, ?_, ?_⟩
  · simp [hpp]
  · simp [hcp]
  · simpa using hcg

theorem groupExchangeStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : GroupExchangeStep prem concl) : GroupExchangeStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨hpool, pre, post, g₁, g₂, hpg, hcg⟩
  exact ⟨by simp [hpool], pre, post, g₁, g₂, by simpa using hpg, by simpa using hcg⟩

theorem exchangeStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : ExchangeStep prem concl) : ExchangeStep (prem.subst σ) (concl.subst σ) :=
  h.imp (poolExchangeStep_subst σ) (groupExchangeStep_subst σ)

theorem weakeningStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : WeakeningStep prem concl) : WeakeningStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨hpool, pre, post, g, i, hi, hnot, hpg, hcg⟩ | ⟨pre, post, F, hpp, hcp, hcg⟩
  · left
    exact ⟨by simp [hpool], pre, post, g, i, by simpa using hi, hnot, by simpa using hpg,
      by simpa using hcg⟩
  · right
    refine ⟨pre.map (Formula.subst σ), post.map (Formula.subst σ), F.subst σ, ?_, ?_, ?_⟩
    · simp [hpp]
    · simp [hcp]
    · simpa using hcg

theorem duplicationStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : DuplicationStep prem concl) : DuplicationStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨hpool, pre, post, g, hpg, hcg⟩
  exact ⟨by simp [hpool], pre, post, g, by simpa using hpg, by simpa using hcg⟩

theorem contractionStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : ContractionStep prem concl) : ContractionStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨pre, post, F, hElem, hpp, hcp, hcg⟩
  have hF : F.subst σ = F := Formula.subst_of_isElementary hElem σ
  refine ⟨pre.map (Formula.subst σ), post.map (Formula.subst σ), F, hElem, ?_, ?_, ?_⟩
  · simp [hpp, hF]
  · simp [hcp, hF]
  · simpa using hcg

theorem orIntroStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : OrIntroStep prem concl) : OrIntroStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨pre, post, E, F, hgrp, hcp, hpp, hpg⟩
  refine ⟨pre.map (Formula.subst σ), post.map (Formula.subst σ), E.subst σ, F.subst σ,
    by simpa using hgrp, ?_, ?_, ?_⟩
  · simp [hcp]
  · simp [hpp]
  · simpa using hpg

theorem andIntroStep_subst (σ : Subst Gen Elem) {prem concl : Cirquent Gen Elem}
    (h : AndIntroStep prem concl) : AndIntroStep (prem.subst σ) (concl.subst σ) := by
  rcases h with ⟨pre, post, E, F, hgrp, hcp, hpp, hpg⟩
  refine ⟨pre.map (Formula.subst σ), post.map (Formula.subst σ), E.subst σ, F.subst σ,
    by simpa using hgrp, ?_, ?_, ?_⟩
  · simp [hcp]
  · simp [hpp]
  · simpa using hpg

/-- **Lemma 5** (`main.tex:381-390`): If **CL6** proves a cirquent `C`, then it also proves
every instance of `C`. -/
theorem lemma_5 {C : Cirquent Gen Elem} (h : Provable C) (σ : Subst Gen Elem) :
    Provable (C.subst σ) := by
  induction h with
  | axiom_empty =>
      rw [Cirquent.subst_empty]
      exact Provable.axiom_empty
  | axiom_neg F =>
      rw [Cirquent.subst_axiomNeg]
      exact Provable.axiom_neg (F.subst σ)
  | axiom_top =>
      rw [Cirquent.subst_axiomTop]
      exact Provable.axiom_top
  | mix _ _ ih₁ ih₂ =>
      rw [Cirquent.subst_mix]
      exact Provable.mix ih₁ ih₂
  | exchange hstep _ ih => exact Provable.exchange (exchangeStep_subst σ hstep) ih
  | weakening hstep _ ih => exact Provable.weakening (weakeningStep_subst σ hstep) ih
  | duplication hstep _ ih => exact Provable.duplication (duplicationStep_subst σ hstep) ih
  | contraction hstep _ ih => exact Provable.contraction (contractionStep_subst σ hstep) ih
  | or_intro hstep _ ih => exact Provable.or_intro (orIntroStep_subst σ hstep) ih
  | and_intro hstep _ ih => exact Provable.and_intro (andIntroStep_subst σ hstep) ih

/-- Instance form of Lemma 5. -/
theorem provable_of_isInstance {C C' : Cirquent Gen Elem}
    (h : Provable C) (hinst : C'.IsInstance C) : Provable C' := by
  rw [Cirquent.isInstance_iff] at hinst
  rcases hinst with ⟨σ, rfl⟩
  exact lemma_5 h σ

/-- Warm-up exercise (`main.tex:330-332`, positive part): **CL6** proves `p → p ∧ p` for any
non-logical elementary atom `p`. -/
theorem cl6_provable_elem_contraction (p : Elem) :
    Provable (Cirquent.ofFormula
      (Formula.imp (.elemLit true p) (.and (.elemLit true p) (.elemLit true p))) :
      Cirquent Gen Elem) := by
  let np : Formula Gen Elem := .elemLit false p
  let pp : Formula Gen Elem := .elemLit true p
  have hax : Provable (Cirquent.axiomNeg np) := Provable.axiom_neg np
  have hmix : Provable ((Cirquent.axiomNeg np).mix (Cirquent.axiomNeg np)) :=
    Provable.mix hax hax
  let c1 : Cirquent Gen Elem :=
    ⟨[np, np, pp, pp], [{0, 2}, {1, 3}], by
      intro g hg i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
        rcases hi with rfl | rfl <;> simp⟩
  have hc1 : Provable c1 := by
    refine Provable.exchange (Or.inl ?_) hmix
    refine ⟨[np], [pp], pp, np, ?_, rfl, ?_⟩
    · simp [np, pp]
    · simp [c1, swapAdjNat]
  let c2 : Cirquent Gen Elem :=
    ⟨[np, pp, pp], [{0, 1}, {0, 2}], by
      intro g hg i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
        rcases hi with rfl | rfl <;> simp⟩
  have hc2 : Provable c2 := by
    refine Provable.contraction ?_ hc1
    refine ⟨[], [pp, pp], np, Formula.isElementary_elemLit false p, rfl, rfl, ?_⟩
    simp [c1, c2, mergeDown]
  let c3 : Cirquent Gen Elem :=
    ⟨[np, .and pp pp], [{0, 1}], by
      intro g hg i hi
      simp only [List.mem_singleton] at hg
      subst hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp⟩
  have hc3 : Provable c3 := by
    refine Provable.and_intro ?_ hc2
    refine ⟨[np], [], pp, pp, ⟨{0, 1}, by simp [c3], by simp⟩, rfl, rfl, ?_⟩
    simp only [c2, c3, List.length_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    decide
  refine Provable.or_intro ?_ hc3
  refine ⟨[], [], np, .and pp pp, ⟨{0}, by simp, by simp⟩, ?_, rfl, ?_⟩
  · simp [Formula.imp_eq, np, pp]
  · simp [c3, expandOrGroup, shiftUp]

end CL6

end Papers.arxiv_1106_2272

end
