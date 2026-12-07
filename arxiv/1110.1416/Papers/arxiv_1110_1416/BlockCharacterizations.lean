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

public import Papers.arxiv_1110_1416.Defs
import Papers.arxiv_1110_1416.Semantics

/-!
# Matrix-Block Characterizations of Argumentation Semantics

Formalizes Theorems 10, 13, and 16, the remark following Theorem 16, Lemma 19, both the
sufficiency direction and sharp necessary-and-sufficient characterization for Theorem 20, and the
Section 8 grounded-extension matrix-block criterion in Xu Yuming, *The matrices of argumentation
frameworks* (`arXiv:1110.1416v2`).

## Main declarations

- `isConflictFree_iff_cfBlock_eq_zero`, `isConflictFree_iff_cfBlockSeq_eq_zero`: Theorem 10,
  characterizing conflict-free sets by vanishing of the `cf`-block.
- `isStableExtension_iff_blocks`, `isStableExtension_iff_blocksSeq`: Theorem 13, characterizing
  stable extensions by vanishing of the `cf`-block and non-vanishing of every column of the
  `s`-block.
- `isAdmissibleExtension_iff_blocks`, `isAdmissibleExtension_iff_blocksSeq`: Theorem 16,
  characterizing admissible extensions by vanishing of the `cf`-block and non-vanishing of each
  column of the `s`-block corresponding to a non-zero row of the `a`-block.
- `isStableExtension_blocks_imp_isAdmissibleExtension_blocks`: direct block-level deduction
  that every stable extension is admissible (Remark after Theorem 16).
- `isCompleteExtension_iff_isAdmissible_and_not_defended_compl`: Lemma 19, characterizing
  complete extensions among admissible extensions by non-defense of every element of `Sᶜ`.
- `isCompleteExtension_of_blocks_paper`, `isCompleteExtension_iff_blocks`,
  `isCompleteExtension_iff_blocksSeq`: Theorem 20 sufficiency and sharp necessary-and-sufficient
  characterization of complete extensions via the `s`-block and `c`-block.
- `isGroundedExtension_iff_blocks_minimal`, `isGroundedExtension_iff_blocks_min_order`: Section 8
  characterizations of grounded extensions directly via matrix blocks.

## Source correspondence

- Section 4 (`main.tex`, lines 270–275): Theorem 10.
- Section 5 (`main.tex`, lines 323–336): Theorem 13.
- Section 6 (`main.tex`, lines 393–411): Theorem 16 and Remark.
- Section 7 (`main.tex`, lines 485–514): Lemma 19 and Theorem 20.
- Section 8 (`main.tex`, line 523): Grounded-extension criterion via matrix blocks.
-/

namespace Papers.arxiv_1110_1416

public section

section ConflictFreeCharacterization

variable {α : Type*}

/-- Theorem 10: A subset `S` of arguments is conflict-free in `F` iff its `cf`-block
`cfBlock F S` is zero. -/
theorem isConflictFree_iff_cfBlock_eq_zero (F : Digraph α) (S : Set α) :
    IsConflictFree F S ↔ cfBlock F S = 0 := by
  rw [isConflictFree_iff]
  constructor
  · intro hcf
    ext r c
    rw [cfBlock_apply, Matrix.zero_apply, afMatrix_eq_zero_iff]
    exact hcf r.1 r.2 c.1 c.2
  · intro hzero a ha b hb hadj
    have h := congrFun (congrFun hzero ⟨a, ha⟩) ⟨b, hb⟩
    rw [cfBlock_apply, Matrix.zero_apply, afMatrix_eq_zero_iff] at h
    exact h hadj

/-- Ordered-sequence form of Theorem 10: for any enumeration `sIdx : Fin k → α` with range `S`,
`S` is conflict-free in `F` iff `cfBlockSeq F sIdx = 0`. -/
theorem isConflictFree_iff_cfBlockSeq_eq_zero (F : Digraph α)
    {S : Set α} {k : ℕ} {sIdx : Fin k → α} (hsIdx : Set.range sIdx = S) :
    IsConflictFree F S ↔ cfBlockSeq F sIdx = 0 := by
  rw [isConflictFree_iff]
  constructor
  · intro hcf
    ext r c
    rw [cfBlockSeq_apply, Matrix.zero_apply, afMatrix_eq_zero_iff]
    apply hcf
    · rw [← hsIdx]
      exact ⟨r, rfl⟩
    · rw [← hsIdx]
      exact ⟨c, rfl⟩
  · intro hzero a ha b hb hadj
    rw [← hsIdx] at ha hb
    rcases ha with ⟨r, rfl⟩
    rcases hb with ⟨c, rfl⟩
    have h := congrFun (congrFun hzero r) c
    rw [cfBlockSeq_apply, Matrix.zero_apply, afMatrix_eq_zero_iff] at h
    exact h hadj

end ConflictFreeCharacterization

section StableCharacterization

variable {α : Type*}

/-- Theorem 13: A subset `S` of arguments is a stable extension of `F` iff:
1. the `cf`-block `cfBlock F S` is zero, and
2. every column vector `colVec (sBlock F S) j` (`j : ↥Sᶜ`) of the `s`-block is non-zero. -/
theorem isStableExtension_iff_blocks (F : Digraph α) (S : Set α) :
    IsStableExtension F S ↔
      cfBlock F S = 0 ∧ ∀ j : ↥Sᶜ, colVec (sBlock F S) j ≠ 0 := by
  rw [isStableExtension_iff, isConflictFree_iff_cfBlock_eq_zero]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hdef j
    rw [colVec_ne_zero_iff]
    have hj := hdef j.1 j.2
    rw [isDefeated_iff] at hj
    obtain ⟨b, hbS, hbj⟩ := hj
    refine ⟨⟨b, hbS⟩, ?_⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff]
    exact hbj
  · intro hcol a haS
    rw [isDefeated_iff]
    have h := hcol ⟨a, haS⟩
    rw [colVec_ne_zero_iff] at h
    rcases h with ⟨i, hi⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff] at hi
    exact ⟨i.1, i.2, hi⟩

/-- Ordered-sequence form of Theorem 13 for enumerations `sIdx` of `S` and `cIdx` of `Sᶜ`. -/
theorem isStableExtension_iff_blocksSeq (F : Digraph α)
    {S : Set α} {k h : ℕ} {sIdx : Fin k → α} {cIdx : Fin h → α}
    (hsIdx : Set.range sIdx = S) (hcIdx : Set.range cIdx = Sᶜ) :
    IsStableExtension F S ↔
      cfBlockSeq F sIdx = 0 ∧ ∀ t : Fin h, colVec (sBlockSeq F sIdx cIdx) t ≠ 0 := by
  rw [isStableExtension_iff, isConflictFree_iff_cfBlockSeq_eq_zero F hsIdx]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hdef t
    rw [colVec_ne_zero_iff]
    have ht : cIdx t ∈ Sᶜ := by
      rw [← hcIdx]
      exact ⟨t, rfl⟩
    have hdt := hdef (cIdx t) ht
    rw [isDefeated_iff] at hdt
    obtain ⟨b, hbS, hbt⟩ := hdt
    rw [← hsIdx] at hbS
    rcases hbS with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [sBlockSeq_apply, afMatrix_ne_zero_iff]
    exact hbt
  · intro hcol a haS
    rw [isDefeated_iff]
    have ha : a ∈ Sᶜ := haS
    rw [← hcIdx] at ha
    rcases ha with ⟨t, rfl⟩
    have h := hcol t
    rw [colVec_ne_zero_iff] at h
    rcases h with ⟨r, hr⟩
    rw [sBlockSeq_apply, afMatrix_ne_zero_iff] at hr
    refine ⟨sIdx r, ?_, hr⟩
    rw [← hsIdx]
    exact ⟨r, rfl⟩

end StableCharacterization

section AdmissibleCharacterization

variable {α : Type*}

/-- Theorem 16: A subset `S` of arguments is an admissible extension of `F` iff:
1. the `cf`-block `cfBlock F S` is zero, and
2. for every `t : ↥Sᶜ` whose row vector `rowVec (aBlock F S) t` in the `a`-block is non-zero,
   the corresponding column vector `colVec (sBlock F S) t` in the `s`-block is non-zero. -/
theorem isAdmissibleExtension_iff_blocks (F : Digraph α) (S : Set α) :
    IsAdmissibleExtension F S ↔
      cfBlock F S = 0 ∧
        ∀ t : ↥Sᶜ, rowVec (aBlock F S) t ≠ 0 → colVec (sBlock F S) t ≠ 0 := by
  rw [isAdmissibleExtension_iff, isConflictFree_iff_cfBlock_eq_zero]
  refine and_congr_right fun hcf0 ↦ ?_
  have hcf : IsConflictFree F S := (isConflictFree_iff_cfBlock_eq_zero F S).mpr hcf0
  rw [isConflictFree_iff] at hcf
  constructor
  · intro hadm t hrow
    rw [rowVec_ne_zero_iff] at hrow
    rcases hrow with ⟨r, hr⟩
    rw [aBlock_apply, afMatrix_ne_zero_iff] at hr
    have hrdef := hadm r.1 r.2
    rw [isDefended_iff] at hrdef
    obtain ⟨q, hqS, hqt⟩ := hrdef t.1 hr
    rw [colVec_ne_zero_iff]
    refine ⟨⟨q, hqS⟩, ?_⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff]
    exact hqt
  · intro hblk a haS
    rw [isDefended_iff]
    intro b hba
    by_cases hbS : b ∈ S
    · exact False.elim (hcf b hbS a haS hba)
    · have hrow : rowVec (aBlock F S) ⟨b, hbS⟩ ≠ 0 := by
        rw [rowVec_ne_zero_iff]
        refine ⟨⟨a, haS⟩, ?_⟩
        rw [aBlock_apply, afMatrix_ne_zero_iff]
        exact hba
      have hcol := hblk ⟨b, hbS⟩ hrow
      rw [colVec_ne_zero_iff] at hcol
      rcases hcol with ⟨q, hq⟩
      rw [sBlock_apply, afMatrix_ne_zero_iff] at hq
      exact ⟨q.1, q.2, hq⟩

/-- Ordered-sequence form of Theorem 16 for enumerations `sIdx` of `S` and `cIdx` of `Sᶜ`. -/
theorem isAdmissibleExtension_iff_blocksSeq (F : Digraph α)
    {S : Set α} {k h : ℕ} {sIdx : Fin k → α} {cIdx : Fin h → α}
    (hsIdx : Set.range sIdx = S) (hcIdx : Set.range cIdx = Sᶜ) :
    IsAdmissibleExtension F S ↔
      cfBlockSeq F sIdx = 0 ∧
        ∀ t : Fin h,
          rowVec (aBlockSeq F cIdx sIdx) t ≠ 0 → colVec (sBlockSeq F sIdx cIdx) t ≠ 0 := by
  rw [isAdmissibleExtension_iff, isConflictFree_iff_cfBlockSeq_eq_zero F hsIdx]
  refine and_congr_right fun hcf0 ↦ ?_
  have hcf : IsConflictFree F S := (isConflictFree_iff_cfBlockSeq_eq_zero F hsIdx).mpr hcf0
  rw [isConflictFree_iff] at hcf
  constructor
  · intro hadm t hrow
    rw [rowVec_ne_zero_iff] at hrow
    rcases hrow with ⟨r, hr⟩
    rw [aBlockSeq_apply, afMatrix_ne_zero_iff] at hr
    have hrS : sIdx r ∈ S := by
      rw [← hsIdx]
      exact ⟨r, rfl⟩
    have hrdef := hadm (sIdx r) hrS
    rw [isDefended_iff] at hrdef
    obtain ⟨q, hqS, hqt⟩ := hrdef (cIdx t) hr
    rw [← hsIdx] at hqS
    rcases hqS with ⟨u, rfl⟩
    rw [colVec_ne_zero_iff]
    refine ⟨u, ?_⟩
    rw [sBlockSeq_apply, afMatrix_ne_zero_iff]
    exact hqt
  · intro hblk a haS
    rw [isDefended_iff]
    intro b hba
    by_cases hbS : b ∈ S
    · exact False.elim (hcf b hbS a haS hba)
    · have haS' : a ∈ S := haS
      rw [← hsIdx] at haS'
      rcases haS' with ⟨r, rfl⟩
      have hbC : b ∈ Sᶜ := hbS
      rw [← hcIdx] at hbC
      rcases hbC with ⟨t, rfl⟩
      have hrow : rowVec (aBlockSeq F cIdx sIdx) t ≠ 0 := by
        rw [rowVec_ne_zero_iff]
        refine ⟨r, ?_⟩
        rw [aBlockSeq_apply, afMatrix_ne_zero_iff]
        exact hba
      have hcol := hblk t hrow
      rw [colVec_ne_zero_iff] at hcol
      rcases hcol with ⟨u, hu⟩
      rw [sBlockSeq_apply, afMatrix_ne_zero_iff] at hu
      refine ⟨sIdx u, ?_, hu⟩
      rw [← hsIdx]
      exact ⟨u, rfl⟩

/-- Remark after Theorem 16 (`main.tex`, line 411): in matrix terms, the condition of Theorem 13
that all columns of the `s`-block are non-zero directly implies the condition of Theorem 16 that
columns corresponding to non-zero rows of the `a`-block are non-zero. -/
theorem isStableExtension_blocks_imp_isAdmissibleExtension_blocks
    (F : Digraph α) (S : Set α)
    (h : cfBlock F S = 0 ∧ ∀ t : ↥Sᶜ, colVec (sBlock F S) t ≠ 0) :
    cfBlock F S = 0 ∧
      ∀ t : ↥Sᶜ, rowVec (aBlock F S) t ≠ 0 → colVec (sBlock F S) t ≠ 0 :=
  ⟨h.1, fun t _ ↦ h.2 t⟩

end AdmissibleCharacterization

section CompleteCharacterization

variable {α : Type*}

/-- Lemma 19 (`main.tex`, line 485, where `j_t ∈ S` is a typographical slip for `j_t ∈ A \ S`):
a set `S` is a complete extension of `F` iff `S` is an admissible extension and no argument
outside `S` is defended by `S`. -/
theorem isCompleteExtension_iff_isAdmissible_and_not_defended_compl
    (F : Digraph α) (S : Set α) :
    IsCompleteExtension F S ↔ IsAdmissibleExtension F S ∧ ∀ j ∉ S, ¬ IsDefended F S j := by
  rw [isCompleteExtension_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hcomp j hjS hjdef
    exact hjS (hcomp j hjdef)
  · intro hnotdef a hadef
    by_contra haS
    exact hnotdef a haS hadef

/-- Theorem 20 (sufficiency direction): if `S` is an admissible extension such that
1. every non-zero row vector of `cBlock F S` corresponds to a zero column vector of `sBlock F S`,
   and
2. every zero column vector of `cBlock F S` corresponds to a non-zero column vector of
   `sBlock F S`,
then `S` is a complete extension of `F`. -/
theorem isCompleteExtension_of_blocks_paper (F : Digraph α) {S : Set α}
    (hadm : IsAdmissibleExtension F S)
    (h1 : ∀ r : ↥Sᶜ, rowVec (cBlock F S) r ≠ 0 → colVec (sBlock F S) r = 0)
    (h2 : ∀ t : ↥Sᶜ, colVec (cBlock F S) t = 0 → colVec (sBlock F S) t ≠ 0) :
    IsCompleteExtension F S := by
  rw [isCompleteExtension_iff_isAdmissible_and_not_defended_compl]
  refine ⟨hadm, fun j hjS hjdef ↦ ?_⟩
  have hcf : IsConflictFree F S := (isAdmissibleExtension_iff.mp hadm).1
  rw [isConflictFree_iff] at hcf
  rw [isDefended_iff] at hjdef
  let t : ↥Sᶜ := ⟨j, hjS⟩
  by_cases hcolc : colVec (cBlock F S) t = 0
  · have hcols := h2 t hcolc
    rw [colVec_ne_zero_iff] at hcols
    rcases hcols with ⟨q, hq⟩
    rw [sBlock_apply, afMatrix_ne_zero_iff] at hq
    obtain ⟨u, huS, huq⟩ := hjdef q.1 hq
    exact hcf u huS q.1 q.2 huq
  · have hcolc' : colVec (cBlock F S) t ≠ 0 := hcolc
    rw [colVec_ne_zero_iff] at hcolc'
    rcases hcolc' with ⟨r, hr⟩
    rw [cBlock_apply, afMatrix_ne_zero_iff] at hr
    have hrowc : rowVec (cBlock F S) r ≠ 0 := by
      rw [rowVec_ne_zero_iff]
      refine ⟨t, ?_⟩
      rw [cBlock_apply, afMatrix_ne_zero_iff]
      exact hr
    have hcols := h1 r hrowc
    rw [colVec_eq_zero_iff] at hcols
    obtain ⟨u, huS, hur⟩ := hjdef r.1 hr
    have hu0 := hcols ⟨u, huS⟩
    rw [sBlock_apply, afMatrix_eq_zero_iff] at hu0
    exact hu0 hur

/-- Theorem 20 (sharp necessary and sufficient characterization): `S` is a complete extension of
`F` iff `S` is admissible and for every `t : ↥Sᶜ`, either the `t`-th column vector of the
`s`-block is non-zero, or there exists `r : ↥Sᶜ` with `(cBlock F S) r t = 1` whose `r`-th column
vector in the `s`-block is zero. -/
theorem isCompleteExtension_iff_blocks (F : Digraph α) (S : Set α) :
    IsCompleteExtension F S ↔
      IsAdmissibleExtension F S ∧
        ∀ t : ↥Sᶜ,
          colVec (sBlock F S) t ≠ 0 ∨
            ∃ r : ↥Sᶜ, cBlock F S r t = 1 ∧ colVec (sBlock F S) r = 0 := by
  rw [isCompleteExtension_iff_isAdmissible_and_not_defended_compl]
  refine and_congr_right fun hadm ↦ ?_
  have hcf : IsConflictFree F S := (isAdmissibleExtension_iff.mp hadm).1
  rw [isConflictFree_iff] at hcf
  constructor
  · intro hnotdef t
    have ht := hnotdef t.1 t.2
    rw [isDefended_iff] at ht
    push Not at ht
    obtain ⟨b, hbt, hno⟩ := ht
    by_cases hbS : b ∈ S
    · left
      rw [colVec_ne_zero_iff]
      refine ⟨⟨b, hbS⟩, ?_⟩
      rw [sBlock_apply, afMatrix_ne_zero_iff]
      exact hbt
    · right
      refine ⟨⟨b, hbS⟩, ?_, ?_⟩
      · rw [cBlock_apply, afMatrix_eq_one_iff]
        exact hbt
      · rw [colVec_eq_zero_iff]
        intro q
        rw [sBlock_apply, afMatrix_eq_zero_iff]
        exact hno q.1 q.2
  · intro hblk j hjS hjdef
    rw [isDefended_iff] at hjdef
    rcases hblk ⟨j, hjS⟩ with hcols | ⟨r, hcrt, hcols⟩
    · rw [colVec_ne_zero_iff] at hcols
      rcases hcols with ⟨q, hq⟩
      rw [sBlock_apply, afMatrix_ne_zero_iff] at hq
      obtain ⟨u, huS, huq⟩ := hjdef q.1 hq
      exact hcf u huS q.1 q.2 huq
    · rw [cBlock_apply, afMatrix_eq_one_iff] at hcrt
      rw [colVec_eq_zero_iff] at hcols
      obtain ⟨u, huS, hur⟩ := hjdef r.1 hcrt
      have hu0 := hcols ⟨u, huS⟩
      rw [sBlock_apply, afMatrix_eq_zero_iff] at hu0
      exact hu0 hur

/-- Ordered-sequence form of the sharp characterization in Theorem 20 for enumerations `sIdx` of
`S` and `cIdx` of `Sᶜ`. -/
theorem isCompleteExtension_iff_blocksSeq (F : Digraph α)
    {S : Set α} {k h : ℕ} {sIdx : Fin k → α} {cIdx : Fin h → α}
    (hsIdx : Set.range sIdx = S) (hcIdx : Set.range cIdx = Sᶜ) :
    IsCompleteExtension F S ↔
      IsAdmissibleExtension F S ∧
        ∀ t : Fin h,
          colVec (sBlockSeq F sIdx cIdx) t ≠ 0 ∨
            ∃ r : Fin h, cBlockSeq F cIdx r t = 1 ∧ colVec (sBlockSeq F sIdx cIdx) r = 0 := by
  rw [isCompleteExtension_iff_isAdmissible_and_not_defended_compl]
  refine and_congr_right fun hadm ↦ ?_
  have hcf : IsConflictFree F S := (isAdmissibleExtension_iff.mp hadm).1
  rw [isConflictFree_iff] at hcf
  constructor
  · intro hnotdef t
    have htC : cIdx t ∈ Sᶜ := by
      rw [← hcIdx]
      exact ⟨t, rfl⟩
    have ht := hnotdef (cIdx t) htC
    rw [isDefended_iff] at ht
    push Not at ht
    obtain ⟨b, hbt, hno⟩ := ht
    by_cases hbS : b ∈ S
    · left
      rw [← hsIdx] at hbS
      rcases hbS with ⟨q, rfl⟩
      rw [colVec_ne_zero_iff]
      refine ⟨q, ?_⟩
      rw [sBlockSeq_apply, afMatrix_ne_zero_iff]
      exact hbt
    · right
      have hbC : b ∈ Sᶜ := hbS
      rw [← hcIdx] at hbC
      rcases hbC with ⟨r, rfl⟩
      refine ⟨r, ?_, ?_⟩
      · rw [cBlockSeq_apply, afMatrix_eq_one_iff]
        exact hbt
      · rw [colVec_eq_zero_iff]
        intro q
        rw [sBlockSeq_apply, afMatrix_eq_zero_iff]
        apply hno
        rw [← hsIdx]
        exact ⟨q, rfl⟩
  · intro hblk j hjS hjdef
    rw [isDefended_iff] at hjdef
    have hjC : j ∈ Sᶜ := hjS
    rw [← hcIdx] at hjC
    rcases hjC with ⟨t, rfl⟩
    rcases hblk t with hcols | ⟨r, hcrt, hcols⟩
    · rw [colVec_ne_zero_iff] at hcols
      rcases hcols with ⟨q, hq⟩
      rw [sBlockSeq_apply, afMatrix_ne_zero_iff] at hq
      obtain ⟨u, huS, huq⟩ := hjdef (sIdx q) hq
      have hqS : sIdx q ∈ S := by
        rw [← hsIdx]
        exact ⟨q, rfl⟩
      exact hcf u huS (sIdx q) hqS huq
    · rw [cBlockSeq_apply, afMatrix_eq_one_iff] at hcrt
      rw [colVec_eq_zero_iff] at hcols
      obtain ⟨u, huS, hur⟩ := hjdef (cIdx r) hcrt
      rw [← hsIdx] at huS
      rcases huS with ⟨q, rfl⟩
      have hq0 := hcols q
      rw [sBlockSeq_apply, afMatrix_eq_zero_iff] at hq0
      exact hq0 hur

end CompleteCharacterization

section GroundedBlockCharacterization

variable {α : Type*}

/-- Pure matrix-block characterization of complete extensions combining Theorems 10, 16, and 20
(`cf`-, `a`-, `s`-, and `c`-blocks with no semantic predicates in the RHS). -/
theorem isCompleteExtension_iff_all_blocks (F : Digraph α) (S : Set α) :
    IsCompleteExtension F S ↔
      cfBlock F S = 0 ∧
        (∀ t : ↥Sᶜ, rowVec (aBlock F S) t ≠ 0 → colVec (sBlock F S) t ≠ 0) ∧
        ∀ t : ↥Sᶜ,
          colVec (sBlock F S) t ≠ 0 ∨
            ∃ r : ↥Sᶜ, cBlock F S r t = 1 ∧ colVec (sBlock F S) r = 0 := by
  rw [isCompleteExtension_iff_blocks, isAdmissibleExtension_iff_blocks, and_assoc]

/-- Section 8 grounded-extension criterion (`main.tex`, line 523) via matrix blocks: `S` is a
grounded extension of `F` iff `S` satisfies the matrix-block characterization of a complete
extension and has a `⊆`-minimal `cf`-block index set among all subsets satisfying those block
conditions. -/
theorem isGroundedExtension_iff_blocks_minimal (F : Digraph α) (S : Set α) :
    IsGroundedExtension F S ↔
      (cfBlock F S = 0 ∧
        (∀ t : ↥Sᶜ, rowVec (aBlock F S) t ≠ 0 → colVec (sBlock F S) t ≠ 0) ∧
        ∀ t : ↥Sᶜ,
          colVec (sBlock F S) t ≠ 0 ∨
            ∃ r : ↥Sᶜ, cBlock F S r t = 1 ∧ colVec (sBlock F S) r = 0) ∧
      ∀ T : Set α,
        (cfBlock F T = 0 ∧
          (∀ t : ↥Tᶜ, rowVec (aBlock F T) t ≠ 0 → colVec (sBlock F T) t ≠ 0) ∧
          ∀ t : ↥Tᶜ,
            colVec (sBlock F T) t ≠ 0 ∨
              ∃ r : ↥Tᶜ, cBlock F T r t = 1 ∧ colVec (sBlock F T) r = 0) →
        ¬ (T ⊂ S) := by
  rw [isGroundedExtension_iff]
  simp only [← isCompleteExtension_iff_all_blocks]

/-- Section 8 order-minimality criterion (`main.tex`, line 523) on finite frameworks: `S` is a
grounded extension of `F` iff `S` satisfies the matrix-block characterization of a complete
extension and its `cf`-block order `Nat.card S` is minimal among all subsets satisfying those
block conditions. -/
theorem isGroundedExtension_iff_blocks_min_order [Finite α] (F : Digraph α) (S : Set α) :
    IsGroundedExtension F S ↔
      (cfBlock F S = 0 ∧
        (∀ t : ↥Sᶜ, rowVec (aBlock F S) t ≠ 0 → colVec (sBlock F S) t ≠ 0) ∧
        ∀ t : ↥Sᶜ,
          colVec (sBlock F S) t ≠ 0 ∨
            ∃ r : ↥Sᶜ, cBlock F S r t = 1 ∧ colVec (sBlock F S) r = 0) ∧
      ∀ T : Set α,
        (cfBlock F T = 0 ∧
          (∀ t : ↥Tᶜ, rowVec (aBlock F T) t ≠ 0 → colVec (sBlock F T) t ≠ 0) ∧
          ∀ t : ↥Tᶜ,
            colVec (sBlock F T) t ≠ 0 ∨
              ∃ r : ↥Tᶜ, cBlock F T r t = 1 ∧ colVec (sBlock F T) r = 0) →
        Nat.card S ≤ Nat.card T := by
  rw [isGroundedExtension_iff_min_order_cfBlock]
  constructor
  · rintro ⟨hS, _, hmin⟩
    refine ⟨(isCompleteExtension_iff_all_blocks F S).mp hS, fun T hT ↦ ?_⟩
    exact hmin T ((isCompleteExtension_iff_all_blocks F T).mpr hT)
  · rintro ⟨hS, hmin⟩
    have hSc : IsCompleteExtension F S := (isCompleteExtension_iff_all_blocks F S).mpr hS
    exact ⟨hSc, hS.1, fun T hT ↦ hmin T ((isCompleteExtension_iff_all_blocks F T).mp hT)⟩

end GroundedBlockCharacterization

end

end Papers.arxiv_1110_1416
