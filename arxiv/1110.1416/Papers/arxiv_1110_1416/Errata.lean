module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Yuming, "The matrices of argumentation
   frameworks", arXiv:1110.1416 (v2), https://arxiv.org/abs/1110.1416. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1110_1416.Examples
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Statement Discrepancies

Compiling counterexamples on finite `Digraph` and `Matrix` carriers demonstrating the statement
discrepancies in `arXiv:1110.1416v2` documented in `README.md ## Formalization Notes`.

## Main declarations

- `PaperLiteralAdmissible`, `erratum1_no_literal_admissible`, `erratum1_block_mismatch`:
  counterexamples showing that literal `Definition 1(2)` (`main.tex`, line 82, defending `A \ S`
  instead of `S`) violates both `a(F) ≠ ∅` (`main.tex`, line 109) and `Theorem 16`.
- `paperLiteralRange`, `PaperLiteralSemiStable`, `erratum2_range_collapses`,
  `erratum2_empty_literal_semistable`: counterexample showing that literal `Definition 1(7)`
  (`main.tex`, line 103, using `∩` instead of `∪` in `R⁺(U)`) collapses `R⁺(U)` to `∅` on all
  conflict-free sets.
- `erratum3AF`, `erratum3_isComplete`, `erratum3_violates_thm20_cond1`,
  `example17_violates_thm20_cond1`: counterexamples (including the paper's own loopless
  `example17AF` at `main.tex`, lines 472–476) showing that condition (1) in the necessity
  direction of `Theorem 20` (`main.tex`, lines 489–499) does not hold for all complete extensions.
- `erratum4_lemma19_literal_false`: counterexample showing that literal `Lemma 19` (`main.tex`,
  line 485, printing `j_t ∈ S` instead of `j_t ∈ A \ S`) fails for `S = {0}` on `singleEdgeAF`.

## Source correspondence

- Section 2, Definition 1(2) and line 109 (`main.tex`, lines 80–82, 109).
- Section 2, Definition 1(7) (`main.tex`, lines 101–103).
- Section 7, Example 17, Lemma 19, and Theorem 20(1) (`main.tex`, lines 472–499).
-/

namespace Papers.arxiv_1110_1416

public section

section Erratum1

/-- Literal wording of Definition 1(2) (`main.tex`, line 82), requiring every argument in `Sᶜ`
(rather than `S`) to be defended by `S`. -/
def PaperLiteralAdmissible {α : Type*} (F : Digraph α) (S : Set α) : Prop :=
  IsConflictFree F S ∧ ∀ a ∉ S, IsDefended F S a

/-- Single-argument self-attacking framework `F₁ = ({0}, {(0, 0)})`. -/
def selfLoopAF : Digraph (Fin 1) where
  Adj _ _ := True

@[simp]
theorem selfLoopAF_adj (i j : Fin 1) : selfLoopAF.Adj i j ↔ True := by
  rfl

/-- Under literal Definition 1(2), `selfLoopAF` has no admissible sets at all, falsifying
`a(F) ≠ ∅` (`main.tex`, line 109). -/
theorem erratum1_no_literal_admissible :
    ∀ S : Set (Fin 1), ¬ PaperLiteralAdmissible selfLoopAF S := by
  intro S ⟨hcf, hdef⟩
  rw [isConflictFree_iff] at hcf
  by_cases h0 : (0 : Fin 1) ∈ S
  · exact hcf 0 h0 0 h0 ((selfLoopAF_adj 0 0).mpr trivial)
  · have hd := hdef 0 h0
    rw [isDefended_iff] at hd
    obtain ⟨c, hcS, _⟩ := hd 0 ((selfLoopAF_adj 0 0).mpr trivial)
    exact h0 (Fin.eq_zero c ▸ hcS)

/-- Two-argument directed edge `F₂ = ({0, 1}, {(0, 1)})`. -/
def singleEdgeAF : Digraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1

@[simp]
theorem singleEdgeAF_adj (i j : Fin 2) : singleEdgeAF.Adj i j ↔ i = 0 ∧ j = 1 := by
  rfl

instance instDecidableRelSingleEdgeAF : DecidableRel singleEdgeAF.Adj :=
  fun i j ↦ decidable_of_iff' _ (singleEdgeAF_adj i j)

/-- On `singleEdgeAF`, `S = {0}` satisfies the block conditions of Theorem 16 (`cfBlock = 0` and
the `s`-block column is non-zero) and is admissible under Dung's definition, yet fails literal
Definition 1(2) because `1 ∉ {0}` is not defended by `{0}`. -/
theorem erratum1_block_mismatch :
    (cfBlock singleEdgeAF ({0} : Set (Fin 2)) = 0 ∧
      ∀ t : ↥(({0} : Set (Fin 2))ᶜ),
        rowVec (aBlock singleEdgeAF ({0} : Set (Fin 2))) t ≠ 0 →
          colVec (sBlock singleEdgeAF ({0} : Set (Fin 2))) t ≠ 0) ∧
      ¬ PaperLiteralAdmissible singleEdgeAF ({0} : Set (Fin 2)) := by
  refine ⟨(isAdmissibleExtension_iff_blocks singleEdgeAF {0}).mp ?_, ?_⟩
  · rw [isAdmissibleExtension_iff, isConflictFree_iff]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hadj
      rw [Set.mem_singleton_iff] at ha hb
      rw [singleEdgeAF_adj] at hadj
      subst ha hb
      exact absurd hadj.2 (by decide)
    · intro a ha
      rw [isDefended_iff]
      intro b hba
      rw [Set.mem_singleton_iff] at ha
      rw [singleEdgeAF_adj] at hba
      subst ha
      exact absurd hba.2 (by decide)
  · intro ⟨_, hdef⟩
    have hd := hdef 1 (by decide)
    rw [isDefended_iff] at hd
    obtain ⟨c, hcS, hc0⟩ := hd 0 ((singleEdgeAF_adj 0 1).mpr ⟨rfl, rfl⟩)
    rw [Set.mem_singleton_iff] at hcS
    rw [singleEdgeAF_adj] at hc0
    subst hcS
    exact absurd hc0.2 (by decide)

end Erratum1

section Erratum2

/-- Literal range formula in Definition 1(7) (`main.tex`, line 103), printed with intersection
`∩` instead of union `∪`. -/
def paperLiteralRange {α : Type*} (F : Digraph α) (U : Set α) : Set α :=
  U ∩ {b | IsDefeated F U b}

/-- Literal semi-stable extension using `paperLiteralRange`. -/
def PaperLiteralSemiStable {α : Type*} (F : Digraph α) (S : Set α) : Prop :=
  IsAdmissibleExtension F S ∧
    ∀ T, IsAdmissibleExtension F T → ¬ (paperLiteralRange F S ⊂ paperLiteralRange F T)

/-- For every conflict-free set `U`, `paperLiteralRange F U` is empty. -/
theorem erratum2_range_collapses {α : Type*} {F : Digraph α} {U : Set α}
    (hcf : IsConflictFree F U) : paperLiteralRange F U = ∅ := by
  rw [isConflictFree_iff] at hcf
  ext x
  simp only [paperLiteralRange, Set.mem_inter_iff, Set.mem_ofPred_eq, isDefeated_iff,
    Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hxU b hbU hbx
  exact hcf b hbU x hxU hbx

/-- Under literal Definition 1(7), `∅` is falsely classified as semi-stable on `singleEdgeAF`,
even though `rangeSet singleEdgeAF ∅ = ∅ ⊂ {0, 1} = rangeSet singleEdgeAF {0}`. -/
theorem erratum2_empty_literal_semistable :
    PaperLiteralSemiStable singleEdgeAF ∅ ∧
      rangeSet singleEdgeAF ∅ ⊂ rangeSet singleEdgeAF ({0} : Set (Fin 2)) := by
  refine ⟨⟨?_, fun T hT ↦ ?_⟩, ?_⟩
  · rw [isAdmissibleExtension_iff, isConflictFree_iff]
    exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  · rw [isAdmissibleExtension_iff] at hT
    rw [erratum2_range_collapses hT.1]
    exact not_ssubset_of_subset (Set.empty_subset _)
  · constructor
    · intro x hx
      rw [mem_rangeSet_iff, isDefeated_iff] at hx
      rcases hx with h | ⟨_, hb, _⟩
      · exact False.elim h
      · exact False.elim hb
    · intro hsub
      have h0 : (0 : Fin 2) ∈ rangeSet singleEdgeAF {0} :=
        (mem_rangeSet_iff).mpr (Or.inl rfl)
      have h0' := hsub h0
      rw [mem_rangeSet_iff, isDefeated_iff] at h0'
      rcases h0' with h | ⟨_, hb, _⟩
      · exact False.elim h
      · exact False.elim hb

end Erratum2

section Erratum3

/-- Three-argument counterexample `F₃ = ({0, 1, 2}, {(0, 1), (1, 2), (2, 2)})` to the necessity
direction of Theorem 20(1) (`main.tex`, lines 489–499). -/
def erratum3AF : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2)

@[simp]
theorem erratum3AF_adj (i j : Fin 3) :
    erratum3AF.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := by
  rfl

instance instDecidableRelErratum3AF : DecidableRel erratum3AF.Adj :=
  fun i j ↦ decidable_of_iff' _ (erratum3AF_adj i j)

/-- On `erratum3AF`, `S = {0}` is a complete extension: `0` has no attackers, `1` is attacked
by `0 ∈ S` (undefended), and `2` is attacked by `2` (undefended). -/
theorem erratum3_isComplete :
    IsCompleteExtension erratum3AF ({0} : Set (Fin 3)) := by
  rw [isCompleteExtension_iff_isAdmissible_and_not_defended_compl, isAdmissibleExtension_iff,
    isConflictFree_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb hadj
    rw [Set.mem_singleton_iff] at ha hb
    rw [erratum3AF_adj] at hadj
    subst ha hb
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro a ha
    rw [isDefended_iff]
    intro b hba
    rw [Set.mem_singleton_iff] at ha
    rw [erratum3AF_adj] at hba
    subst ha
    rcases hba with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · intro j hjS hjdef
    rw [isDefended_iff] at hjdef
    fin_cases j
    · exact absurd rfl hjS
    · obtain ⟨c, hcS, hc0⟩ := hjdef 0 ((erratum3AF_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
      rw [Set.mem_singleton_iff] at hcS
      rw [erratum3AF_adj] at hc0
      subst hcS
      rcases hc0 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · obtain ⟨c, hcS, hc2⟩ := hjdef 2 ((erratum3AF_adj 2 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      rw [Set.mem_singleton_iff] at hcS
      rw [erratum3AF_adj] at hc2
      subst hcS
      rcases hc2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Yet for `S = {0}` in `erratum3AF`, the element `1 ∈ Sᶜ` has a non-zero row in `cBlock`
(since `(1, 2) ∈ R`) and simultaneously a non-zero column in `sBlock` (since `(0, 1) ∈ R`),
falsifying condition (1) of Theorem 20. -/
theorem erratum3_violates_thm20_cond1 :
    ∃ r : ↥(({0} : Set (Fin 3))ᶜ),
      rowVec (cBlock erratum3AF ({0} : Set (Fin 3))) r ≠ 0 ∧
        colVec (sBlock erratum3AF ({0} : Set (Fin 3))) r ≠ 0 := by
  refine ⟨⟨1, by decide⟩, ?_, ?_⟩
  · rw [rowVec_ne_zero_iff]
    refine ⟨⟨2, by decide⟩, ?_⟩
    rw [cBlock_apply, afMatrix_ne_zero_iff, erratum3AF_adj]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [colVec_ne_zero_iff]
    refine ⟨⟨0, rfl⟩, ?_⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff, erratum3AF_adj]
    exact Or.inl ⟨rfl, rfl⟩

/-- Even on the paper's own loopless `example17AF` (`main.tex`, lines 472–476), `S₁ = {0, 2, 4}`
(`{1, 3, 5}`) is complete, yet argument `1 ∈ S₁ᶜ` (`2` in 1-based indexing) has a non-zero row
in `cBlock` (`(1, 3) ∈ R`) and a non-zero column in `sBlock` (`(0, 1) ∈ R`), falsifying both
`main.tex:474–476` and condition (1) of Theorem 20. -/
theorem example17_violates_thm20_cond1 :
    IsCompleteExtension example17AF (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      ∃ r : ↥((({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))ᶜ),
        rowVec (cBlock example17AF (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))) r ≠ 0 ∧
          colVec (sBlock example17AF (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5))) r ≠ 0 := by
  refine ⟨(example17_complete_iff {0, 2, 4}).mpr rfl, ⟨1, by decide⟩, ?_, ?_⟩
  · rw [rowVec_ne_zero_iff]
    refine ⟨⟨3, by decide⟩, ?_⟩
    rw [cBlock_apply, afMatrix_ne_zero_iff, example17AF_adj]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rw [colVec_ne_zero_iff]
    refine ⟨⟨0, by decide⟩, ?_⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff, example17AF_adj]
    exact Or.inl ⟨rfl, rfl⟩

end Erratum3

section Erratum4

/-- Literal wording of Lemma 19 (`main.tex`, line 485) fails on `singleEdgeAF`: `S = {0}` is a
complete extension, yet `0 ∈ {0}` is defended by `{0}`, falsifying `∀ j ∈ S, ¬ IsDefended F S j`. -/
theorem erratum4_lemma19_literal_false :
    IsCompleteExtension singleEdgeAF ({0} : Set (Fin 2)) ∧
      ¬ (IsAdmissibleExtension singleEdgeAF ({0} : Set (Fin 2)) ∧
        ∀ j ∈ ({0} : Set (Fin 2)), ¬ IsDefended singleEdgeAF ({0} : Set (Fin 2)) j) := by
  have h0def : IsDefended singleEdgeAF ({0} : Set (Fin 2)) 0 := by
    rw [isDefended_iff]
    intro b hb
    rw [singleEdgeAF_adj] at hb
    exact absurd hb.2 (by decide)
  have hcomp : IsCompleteExtension singleEdgeAF ({0} : Set (Fin 2)) := by
    rw [isCompleteExtension_iff, isAdmissibleExtension_iff, isConflictFree_iff]
    refine ⟨⟨fun a ha b hb hadj ↦ ?_, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb
      rw [singleEdgeAF_adj] at hadj
      subst ha hb
      exact absurd hadj.2 (by decide)
    · rw [Set.mem_singleton_iff] at ha
      subst ha
      exact h0def
    · rw [isDefended_iff] at ha
      by_contra ha0
      fin_cases a
      · exact ha0 rfl
      · obtain ⟨c, hc, hc0⟩ := ha 0 ((singleEdgeAF_adj 0 1).mpr ⟨rfl, rfl⟩)
        rw [Set.mem_singleton_iff] at hc
        rw [singleEdgeAF_adj] at hc0
        subst hc
        exact absurd hc0.2 (by decide)
  exact ⟨hcomp, fun ⟨_, hno⟩ ↦ hno 0 rfl h0def⟩

end Erratum4

end

end Papers.arxiv_1110_1416
