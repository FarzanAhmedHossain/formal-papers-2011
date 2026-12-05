module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Yuming, "The matrices of argumentation
   frameworks", arXiv:1110.1416 (v1), https://arxiv.org/abs/1110.1416. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1110_1416.BlockCharacterizations
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Worked Examples from the Paper

Formalizes Examples 6, 7, 8, 11, 14, and 17 from Xu Yuming, *The matrices of argumentation
frameworks* (`arXiv:1110.1416v1`), verifying the adjacency matrices and complete classifications
of conflict-free sets and stable, admissible, and complete extensions (using 0-based `Fin n`
indices corresponding to `{1, …, n}` in the paper).

## Main declarations

- `example6AF`, `afMatrix_example6AF`: Example 6 (3-cycle on `Fin 3`).
- `example7AF`, `afMatrix_example7AF`: Example 7 (4-argument framework on `Fin 4`).
- `example8AF`, `afMatrix_example8AF`: Example 8 (5-argument framework on `Fin 5`).
- `example8_conflictFree_iff`, `example8_cfBlockSeq_135_eq_zero`: exact classification of the 12
  conflict-free subsets of `example8AF` and vanishing of `M^{1,3,5}_{1,3,5}` (Example 8).
- `example11_stable_iff`, `example11_sBlockSeq_135_cols_ne_zero`: uniqueness of `{0, 2, 4}`
  (`{1, 3, 5}`) as the stable extension of `example8AF` and non-zero `s`-block columns
  (Example 11).
- `example14_admissible_iff`, `example14_nonempty_admissible_iff`,
  `example14_nonstable_admissible`, `example14_blocksSeq_15`: exact classification `∅`, `{0}`,
  `{0, 4}`, `{0, 2, 4}` (`∅`, `{1}`, `{1, 5}`, `{1, 3, 5}`) of admissible extensions of
  `example8AF` (with `{0}`, `{0, 4}`, `{0, 2, 4}` as all nonempty admissible extensions), showing
  `{0, 4}` is admissible without being stable and satisfies the block condition (Example 14).
- `example17AF`, `afMatrix_example17AF`, `example17_admissible_iff`, `example17_complete_iff`,
  `example17_S2_isAdmissible_not_complete`, `example17_blocksSeq_135_sharp`: Example 17 on
  `Fin 5`, classifying all admissible extensions `∅`, `{0}`, `{0, 4}`, `{0, 2, 4}`, verifying
  `{0, 2, 4}` is the unique complete extension, and showing `{0, 4}` is admissible but not
  complete.

## Source correspondence

- Section 3 (`main.tex`, lines 184–206): Examples 6 and 7.
- Section 4 (`main.tex`, lines 217–250): Example 8.
- Section 5 (`main.tex`, lines 284–303): Example 11.
- Section 6 (`main.tex`, lines 344–370): Example 14.
- Section 7 (`main.tex`, lines 419–440, 472–481): Example 17.
-/

namespace Papers.arxiv_1110_1416

public section

section Examples

/-- Example 6 (`main.tex`, lines 184–192): argumentation framework on `Fin 3` (`{1, 2, 3}`)
with attack relation `{(0, 1), (1, 2), (2, 0)}`. -/
def example6AF : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

@[simp]
theorem example6AF_adj (i j : Fin 3) :
    example6AF.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  rfl

instance instDecidableRelExample6AF : DecidableRel example6AF.Adj :=
  fun i j ↦ decidable_of_iff' _ (example6AF_adj i j)

/-- Verification of the `3 × 3` matrix `M(F)` in Example 6. -/
theorem afMatrix_example6AF :
    afMatrix example6AF =
      Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 1 => (1 : ZMod 2)
        | 1, 2 => 1
        | 2, 0 => 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [afMatrix_apply] <;> decide

/-- Example 7 (`main.tex`, lines 197–206): argumentation framework on `Fin 4` (`{1, 2, 3, 4}`)
with attack relation `{(0, 1), (0, 2), (1, 0), (1, 2), (2, 3)}`. -/
def example7AF : Digraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)

@[simp]
theorem example7AF_adj (i j : Fin 4) :
    example7AF.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
        (i = 2 ∧ j = 3) := by
  rfl

instance instDecidableRelExample7AF : DecidableRel example7AF.Adj :=
  fun i j ↦ decidable_of_iff' _ (example7AF_adj i j)

/-- Verification of the `4 × 4` matrix `M(F)` in Example 7. -/
theorem afMatrix_example7AF :
    afMatrix example7AF =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 1 => (1 : ZMod 2)
        | 0, 2 => 1
        | 1, 0 => 1
        | 1, 2 => 1
        | 2, 3 => 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [afMatrix_apply] <;> decide

/-- Examples 8, 11, and 14 (`main.tex`, lines 217, 284, 344): argumentation framework on `Fin 5`
(`{1, 2, 3, 4, 5}`) with attack relation `{(0, 1), (1, 2), (1, 4), (3, 2), (4, 3)}`. -/
def example8AF : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 3)

@[simp]
theorem example8AF_adj (i j : Fin 5) :
    example8AF.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨
        (i = 4 ∧ j = 3) := by
  rfl

instance instDecidableRelExample8AF : DecidableRel example8AF.Adj :=
  fun i j ↦ decidable_of_iff' _ (example8AF_adj i j)

/-- Verification of the `5 × 5` matrix `M(F)` in Examples 8, 11, and 14. -/
theorem afMatrix_example8AF :
    afMatrix example8AF =
      Matrix.of fun i j : Fin 5 ↦
        match i.1, j.1 with
        | 0, 1 => (1 : ZMod 2)
        | 1, 2 => 1
        | 1, 4 => 1
        | 3, 2 => 1
        | 4, 3 => 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [afMatrix_apply] <;> decide

/-- Example 8 (`main.tex`, line 219): the 12 conflict-free subsets of `example8AF` are
`∅`, `{0}`, `{1}`, `{2}`, `{3}`, `{4}`, `{0, 2}`, `{0, 3}`, `{0, 4}`, `{1, 3}`, `{2, 4}`, and
`{0, 2, 4}` (corresponding to `{1, …, 5}` in 1-based indexing). -/
theorem example8_conflictFree_iff (S : Finset (Fin 5)) :
    IsConflictFree example8AF (S : Set (Fin 5)) ↔
      S ∈ ({∅, {0}, {1}, {2}, {3}, {4},
        {0, 2}, {0, 3}, {0, 4}, {1, 3}, {2, 4}, {0, 2, 4}} : Finset (Finset (Fin 5))) := by
  simp only [isConflictFree_iff, Finset.mem_coe]
  revert S
  decide

/-- Example 8 (`main.tex`, line 247): the order-3 principal `cf`-block `M^{1,3,5}_{1,3,5}` of
`{0, 2, 4}` in `example8AF` is zero. -/
theorem example8_cfBlockSeq_135_eq_zero :
    let sIdx : Fin 3 → Fin 5 := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 | _ => 4
    cfBlockSeq example8AF sIdx = 0 := by
  intro sIdx
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [cfBlockSeq_apply, afMatrix_apply, Matrix.zero_apply, sIdx] <;> decide

/-- Example 11 (`main.tex`, line 288): `{0, 2, 4}` (`{1, 3, 5}`) is the unique stable extension
of `example8AF`. -/
theorem example11_stable_iff (S : Finset (Fin 5)) :
    IsStableExtension example8AF (S : Set (Fin 5)) ↔ S = {0, 2, 4} := by
  simp only [isStableExtension_iff, isConflictFree_iff, isDefeated_iff, Finset.mem_coe]
  revert S
  decide

/-- Example 11 (`main.tex`, lines 300–302): every column of the `3 × 2` `s`-block
`M^{1,3,5}_{2,4}` of `{0, 2, 4}` in `example8AF` is non-zero. -/
theorem example11_sBlockSeq_135_cols_ne_zero :
    let sIdx : Fin 3 → Fin 5 := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 | _ => 4
    let cIdx : Fin 2 → Fin 5 := fun j ↦ if j.1 = 0 then 1 else 3
    ∀ t : Fin 2, colVec (sBlockSeq example8AF sIdx cIdx) t ≠ 0 := by
  intro sIdx cIdx t
  rw [colVec_ne_zero_iff]
  fin_cases t
  · refine ⟨0, ?_⟩
    simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
    decide
  · refine ⟨2, ?_⟩
    simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
    decide

/-- Example 14 (`main.tex`, line 348): `∅`, `{0}`, `{0, 4}`, and `{0, 2, 4}` (`∅`, `{1}`,
`{1, 5}`, and `{1, 3, 5}`) are all the admissible extensions of `example8AF`. -/
theorem example14_admissible_iff (S : Finset (Fin 5)) :
    IsAdmissibleExtension example8AF (S : Set (Fin 5)) ↔
      S ∈ ({∅, {0}, {0, 4}, {0, 2, 4}} : Finset (Finset (Fin 5))) := by
  simp only [isAdmissibleExtension_iff, isConflictFree_iff, isDefended_iff, Finset.mem_coe]
  revert S
  decide

/-- Example 14 (`main.tex`, line 348): `{0}`, `{0, 4}`, and `{0, 2, 4}` (`{1}`, `{1, 5}`, and
`{1, 3, 5}`) are all the nonempty admissible extensions of `example8AF`. -/
theorem example14_nonempty_admissible_iff (S : Finset (Fin 5)) (hS : S.Nonempty) :
    IsAdmissibleExtension example8AF (S : Set (Fin 5)) ↔
      S ∈ ({({0} : Finset (Fin 5)), {0, 4}, {0, 2, 4}} : Finset (Finset (Fin 5))) := by
  rw [example14_admissible_iff]
  rcases Finset.eq_empty_or_nonempty S with rfl | _
  · exact absurd hS (by simp)
  · simp [hS.ne_empty]

/-- Example 14 (`main.tex`, line 350): `{0, 4}` (`{1, 5}`) is admissible but not stable. -/
theorem example14_nonstable_admissible :
    IsAdmissibleExtension example8AF (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      ¬ IsStableExtension example8AF (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  simp only [isAdmissibleExtension_iff, isStableExtension_iff, isConflictFree_iff,
    isDefended_iff, isDefeated_iff, Finset.mem_coe]
  decide

/-- Example 14 (`main.tex`, lines 365–370): explicit `cf`-, `a`-, and `s`-block check for
`{0, 4}` (`{1, 5}`) in `example8AF`. -/
theorem example14_blocksSeq_15 :
    let sIdx : Fin 2 → Fin 5 := fun i ↦ if i.1 = 0 then 0 else 4
    let cIdx : Fin 3 → Fin 5 := fun j ↦ match j.1 with | 0 => 1 | 1 => 2 | _ => 3
    cfBlockSeq example8AF sIdx = 0 ∧
      ∀ t : Fin 3,
        rowVec (aBlockSeq example8AF cIdx sIdx) t ≠ 0 →
          colVec (sBlockSeq example8AF sIdx cIdx) t ≠ 0 := by
  intro sIdx cIdx
  refine ⟨?_, ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [cfBlockSeq_apply, afMatrix_apply, Matrix.zero_apply, sIdx] <;> decide
  · intro t hrow
    rw [rowVec_ne_zero_iff] at hrow
    rcases hrow with ⟨r, hr⟩
    rw [colVec_ne_zero_iff]
    fin_cases t
    · refine ⟨0, ?_⟩
      simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
      decide
    · refine ⟨0, ?_⟩
      simp only [aBlockSeq_apply, afMatrix_apply, sIdx, cIdx] at hr
      fin_cases r <;> revert hr <;> decide
    · refine ⟨1, ?_⟩
      simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
      decide

/-- Example 17 (`main.tex`, line 419, where `{2, 4}` is printed for `(2, 4)`): argumentation
framework on `Fin 5` (`{1, 2, 3, 4, 5}`) with attack relation
`{(0, 1), (1, 2), (1, 3), (1, 4), (3, 2), (4, 3)}`. -/
def example17AF : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 3)

@[simp]
theorem example17AF_adj (i j : Fin 5) :
    example17AF.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 1 ∧ j = 4) ∨ (i = 3 ∧ j = 2) ∨ (i = 4 ∧ j = 3) := by
  rfl

instance instDecidableRelExample17AF : DecidableRel example17AF.Adj :=
  fun i j ↦ decidable_of_iff' _ (example17AF_adj i j)

/-- Verification of the `5 × 5` matrix `M(F)` in Example 17 (`main.tex`, line 430). -/
theorem afMatrix_example17AF :
    afMatrix example17AF =
      Matrix.of fun i j : Fin 5 ↦
        match i.1, j.1 with
        | 0, 1 => (1 : ZMod 2)
        | 1, 2 => 1
        | 1, 3 => 1
        | 1, 4 => 1
        | 3, 2 => 1
        | 4, 3 => 1
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [afMatrix_apply] <;> decide

/-- Example 17 (`main.tex`, line 423): `∅`, `{0}`, `{0, 4}`, and `{0, 2, 4}` (`∅`, `{1}`,
`{1, 5}`, and `{1, 3, 5}`) are all the admissible extensions of `example17AF`. -/
theorem example17_admissible_iff (S : Finset (Fin 5)) :
    IsAdmissibleExtension example17AF (S : Set (Fin 5)) ↔
      S ∈ ({∅, {0}, {0, 4}, {0, 2, 4}} : Finset (Finset (Fin 5))) := by
  simp only [isAdmissibleExtension_iff, isConflictFree_iff, isDefended_iff, Finset.mem_coe]
  revert S
  decide

/-- Example 17 (`main.tex`, line 423): `{0, 2, 4}` (`{1, 3, 5}`) is the unique complete
extension of `example17AF`. -/
theorem example17_complete_iff (S : Finset (Fin 5)) :
    IsCompleteExtension example17AF (S : Set (Fin 5)) ↔ S = {0, 2, 4} := by
  simp only [isCompleteExtension_iff, isAdmissibleExtension_iff, isConflictFree_iff,
    isDefended_iff, Finset.mem_coe]
  revert S
  decide

/-- Example 17 (`main.tex`, lines 423, 438): `S₂ = {0, 4}` (`{1, 5}`) is admissible in
`example17AF` and defends `2` (`3` in 1-based indexing), hence is not a complete extension. -/
theorem example17_S2_isAdmissible_not_complete :
    IsAdmissibleExtension example17AF (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) ∧
      IsDefended example17AF (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) 2 ∧
      ¬ IsCompleteExtension example17AF (({0, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  rw [example17_complete_iff]
  simp only [isAdmissibleExtension_iff, isConflictFree_iff, isDefended_iff, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton]
  decide

/-- Example 17 (`main.tex`, lines 472–481): verification of the sharp Theorem 20 block condition
on `S₁ = {0, 2, 4}` (`{1, 3, 5}`), where every column of the `s`-block `M^{1,3,5}_{2,4}` is
non-zero (and condition (2) holds vacuously since `M^{2,4}_{2,4}` has a zero column at `2` and
non-zero `s`-block column). -/
theorem example17_blocksSeq_135_sharp :
    let sIdx : Fin 3 → Fin 5 := fun i ↦ match i.1 with | 0 => 0 | 1 => 2 | _ => 4
    let cIdx : Fin 2 → Fin 5 := fun j ↦ if j.1 = 0 then 1 else 3
    cfBlockSeq example17AF sIdx = 0 ∧
      ∀ t : Fin 2,
        colVec (sBlockSeq example17AF sIdx cIdx) t ≠ 0 ∨
          ∃ r : Fin 2,
            cBlockSeq example17AF cIdx r t = 1 ∧
              colVec (sBlockSeq example17AF sIdx cIdx) r = 0 := by
  intro sIdx cIdx
  refine ⟨?_, fun t ↦ ?_⟩
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [cfBlockSeq_apply, afMatrix_apply, Matrix.zero_apply, sIdx] <;> decide
  · left
    rw [colVec_ne_zero_iff]
    fin_cases t
    · refine ⟨0, ?_⟩
      simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
      decide
    · refine ⟨2, ?_⟩
      simp only [sBlockSeq_apply, afMatrix_apply, sIdx, cIdx]
      decide

end Examples

end

end Papers.arxiv_1110_1416
