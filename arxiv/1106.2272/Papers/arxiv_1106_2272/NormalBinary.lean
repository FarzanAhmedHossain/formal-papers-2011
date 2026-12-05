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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Lemma 8: Normal Binary Tautologies and Atomic-Level Instances

This module formalizes **Lemma 8** (`main.tex:664-703`) of Wenyan Xu and Sanyang Liu,
*Soundness and completeness of the cirquent calculus system CL6 for computability logic*
(`arXiv:1106.2272`): a cirquent is an instance of a binary tautology if and only if it is an
atomic-level instance of a normal binary tautology.

## Main results

- `Papers.arxiv_1106_2272.CL6.exists_normalBinary_of_binaryTautology`: every binary tautology
  is an instance of a normal binary tautology.
- `Papers.arxiv_1106_2272.CL6.lemma_8`: a cirquent is an instance of a binary tautology if and
  only if it is an atomic-level instance of some normal binary tautology (`main.tex:664-703`).
- `Papers.arxiv_1106_2272.CL6.formula_isInstanceOfBinaryTautology_iff_normal_atomic`:
  formula-level specialization of Lemma 8 for Lemma 9 and soundness.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CL6

universe u v

variable {Gen : Type u} {Elem : Type v}

/-! ### Part 1: Normalizing a binary tautology -/

/-- Substitution mapping `Q` to `genLit true P` and leaving all other general atoms unchanged. -/
private def renameOneSubst [DecidableEq Gen] (Q P : Gen) : Subst Gen Elem :=
  fun X ↦ if X = Q then .genLit true P else .genLit true X

private theorem eval_subst_renameOneSubst [DecidableEq Gen] {Q P : Gen} {M : Model Gen Elem}
    (hMQP : M.gen Q = M.gen P) (F : Formula Gen Elem) :
    (F.subst (renameOneSubst Q P)).eval M = F.eval M := by
  induction F with
  | top | bot => simp
  | elemLit b p => cases b <;> simp
  | genLit b a =>
      cases b <;> simp only [Formula.subst_genLit_true, Formula.subst_genLit_false,
        renameOneSubst] <;> split_ifs with h
      · subst h; simp [hMQP]
      · simp
      · subst h; simp [hMQP]
      · simp
  | and F G ihF ihG => simp [ihF, ihG]
  | or F G ihF ihG => simp [ihF, ihG]

private theorem isTrue_subst_renameOneSubst [DecidableEq Gen] {Q P : Gen} {M : Model Gen Elem}
    (hMQP : M.gen Q = M.gen P) (C : Cirquent Gen Elem) :
    (C.subst (renameOneSubst Q P)).IsTrue M ↔ C.IsTrue M := by
  simp only [Cirquent.isTrue_iff, Cirquent.groupTrue_iff, Cirquent.subst_groups,
    Cirquent.subst_pool, List.length_map, List.getElem_map, eval_subst_renameOneSubst hMQP]

/-- Replace the first occurrence of general atom `P` in `F` by `Q`, returning whether a
replacement took place. -/
private def replaceFirstGen [DecidableEq Gen] (P Q : Gen) :
    Formula Gen Elem → Formula Gen Elem × Bool
  | .top => (.top, false)
  | .bot => (.bot, false)
  | .elemLit b p => (.elemLit b p, false)
  | .genLit b a => if a = P then (.genLit b Q, true) else (.genLit b a, false)
  | .and F G =>
      let rF := replaceFirstGen P Q F
      if rF.2 then (.and rF.1 G, true)
      else
        let rG := replaceFirstGen P Q G
        (.and F rG.1, rG.2)
  | .or F G =>
      let rF := replaceFirstGen P Q F
      if rF.2 then (.or rF.1 G, true)
      else
        let rG := replaceFirstGen P Q G
        (.or F rG.1, rG.2)

private theorem replaceFirstGen_snd_iff [DecidableEq Gen] (P Q : Gen) (F : Formula Gen Elem) :
    (replaceFirstGen P Q F).2 = true ↔ 0 < F.genCount P := by
  induction F with
  | top | bot | elemLit _ _ => simp [replaceFirstGen, Formula.genCount_eq_add]
  | genLit b a =>
      simp only [replaceFirstGen, Formula.genCount_eq_add]
      by_cases h : a = P
      · subst h; cases b <;> simp
      · cases b <;> simp [h]
  | and F G ihF ihG =>
      simp only [replaceFirstGen, Formula.genCount_eq_add, Formula.posCount_and,
        Formula.negCount_and]
      cases hr : (replaceFirstGen P Q F).2
      · simp only [Bool.false_eq_true, ↓reduceIte, ihG, Formula.genCount_eq_add]
        have hF0 : F.posCount P + F.negCount P = 0 := by
          have := ihF.not.mp (by simp [hr]); rw [Formula.genCount_eq_add] at this; omega
        omega
      · simp only [↓reduceIte, true_iff]
        have := ihF.mp hr; rw [Formula.genCount_eq_add] at this; omega
  | or F G ihF ihG =>
      simp only [replaceFirstGen, Formula.genCount_eq_add, Formula.posCount_or,
        Formula.negCount_or]
      cases hr : (replaceFirstGen P Q F).2
      · simp only [Bool.false_eq_true, ↓reduceIte, ihG, Formula.genCount_eq_add]
        have hF0 : F.posCount P + F.negCount P = 0 := by
          have := ihF.not.mp (by simp [hr]); rw [Formula.genCount_eq_add] at this; omega
        omega
      · simp only [↓reduceIte, true_iff]
        have := ihF.mp hr; rw [Formula.genCount_eq_add] at this; omega

private theorem subst_renameOneSubst_of_notMem [DecidableEq Gen] {Q P : Gen}
    {F : Formula Gen Elem} (hQ : Q ∉ F.genAtoms) :
    F.subst (renameOneSubst Q P) = F := by
  have hcongr : F.subst (renameOneSubst Q P) = F.subst Formula.idSubst := by
    apply Formula.subst_congr
    intro X hX
    have hne : X ≠ Q := fun h ↦ hQ (h ▸ hX)
    simp [renameOneSubst, Formula.idSubst_apply, hne]
  rw [hcongr, Formula.subst_idSubst]

private theorem replaceFirstGen_subst [DecidableEq Gen] {P Q : Gen} {F : Formula Gen Elem}
    (hQ : Q ∉ F.genAtoms) :
    (replaceFirstGen P Q F).1.subst (renameOneSubst Q P) = F := by
  induction F with
  | top | bot | elemLit _ _ => simp [replaceFirstGen]
  | genLit b a =>
      simp only [replaceFirstGen]
      by_cases h : a = P
      · subst h; cases b <;> simp [renameOneSubst]
      · have hneQ : a ≠ Q := fun heq ↦ hQ (by simp [heq])
        cases b <;> simp [h, renameOneSubst, hneQ]
  | and F G ihF ihG =>
      rw [Formula.genAtoms_and, Finset.mem_union, not_or] at hQ
      simp only [replaceFirstGen]
      cases (replaceFirstGen P Q F).2
      · simp [ihG hQ.2, subst_renameOneSubst_of_notMem hQ.1]
      · simp [ihF hQ.1, subst_renameOneSubst_of_notMem hQ.2]
  | or F G ihF ihG =>
      rw [Formula.genAtoms_or, Finset.mem_union, not_or] at hQ
      simp only [replaceFirstGen]
      cases (replaceFirstGen P Q F).2
      · simp [ihG hQ.2, subst_renameOneSubst_of_notMem hQ.1]
      · simp [ihF hQ.1, subst_renameOneSubst_of_notMem hQ.2]

private theorem replaceFirstGen_counts_other [DecidableEq Gen] {P Q R : Gen}
    (hRP : R ≠ P) (hRQ : R ≠ Q) (F : Formula Gen Elem) :
    (replaceFirstGen P Q F).1.posCount R = F.posCount R ∧
    (replaceFirstGen P Q F).1.negCount R = F.negCount R := by
  induction F with
  | top | bot | elemLit _ _ => simp [replaceFirstGen]
  | genLit b a =>
      simp only [replaceFirstGen]
      by_cases h : a = P
      · subst h; cases b <;> simp [Ne.symm hRP, Ne.symm hRQ]
      · simp [h]
  | and F G ihF ihG =>
      simp only [replaceFirstGen]
      cases (replaceFirstGen P Q F).2 <;> simp [ihF, ihG]
  | or F G ihF ihG =>
      simp only [replaceFirstGen]
      cases (replaceFirstGen P Q F).2 <;> simp [ihF, ihG]

private theorem replaceFirstGen_counts_posOnly [DecidableEq Gen] {P Q : Gen} (hne : P ≠ Q)
    {F : Formula Gen Elem} (hQ : Q ∉ F.genAtoms) (hneg0 : F.negCount P = 0) :
    let r := replaceFirstGen P Q F
    r.1.negCount P = 0 ∧ r.1.negCount Q = 0 ∧
    (if r.2 then r.1.posCount P + 1 = F.posCount P ∧ r.1.posCount Q = 1
     else r.1.posCount P = F.posCount P ∧ r.1.posCount Q = 0) := by
  have hQ0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
    have h0 : F.genCount Q = 0 := by
      by_contra hc
      exact hQ ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
    rw [Formula.genCount_eq_add] at h0; omega
  induction F with
  | top | bot | elemLit _ _ => simp [replaceFirstGen]
  | genLit b a =>
      simp only [replaceFirstGen]
      by_cases h : a = P
      · subst h
        cases b
        · simp at hneg0
        · simp [Ne.symm hne]
      · have hneQ : a ≠ Q := fun heq ↦ hQ (by simp [heq])
        cases b <;> simp [h, hneQ]
  | and F G ihF ihG =>
      rw [Formula.genAtoms_and, Finset.mem_union, not_or] at hQ
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQ.1 ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQG0 : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
        have h0 : G.genCount Q = 0 := by
          by_contra hc; exact hQ.2 ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      simp only [Formula.negCount_and] at hneg0
      have hF := ihF hQ.1 (by omega) hQF0
      have hG := ihG hQ.2 (by omega) hQG0
      simp only [replaceFirstGen]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrG : (replaceFirstGen P Q G).2 <;>
          simp only [hrG, Bool.false_eq_true, ↓reduceIte] at hG ⊢ <;>
          simp [hG, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQG0]; omega
  | or F G ihF ihG =>
      rw [Formula.genAtoms_or, Finset.mem_union, not_or] at hQ
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQ.1 ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQG0 : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
        have h0 : G.genCount Q = 0 := by
          by_contra hc; exact hQ.2 ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      simp only [Formula.negCount_or] at hneg0
      have hF := ihF hQ.1 (by omega) hQF0
      have hG := ihG hQ.2 (by omega) hQG0
      simp only [replaceFirstGen]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrG : (replaceFirstGen P Q G).2 <;>
          simp only [hrG, Bool.false_eq_true, ↓reduceIte] at hG ⊢ <;>
          simp [hG, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQG0]; omega

private theorem replaceFirstGen_counts_negOnly [DecidableEq Gen] {P Q : Gen} (hne : P ≠ Q)
    {F : Formula Gen Elem} (hQ : Q ∉ F.genAtoms) (hpos0 : F.posCount P = 0) :
    let r := replaceFirstGen P Q F
    r.1.posCount P = 0 ∧ r.1.posCount Q = 0 ∧
    (if r.2 then r.1.negCount P + 1 = F.negCount P ∧ r.1.negCount Q = 1
     else r.1.negCount P = F.negCount P ∧ r.1.negCount Q = 0) := by
  have hQ0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
    have h0 : F.genCount Q = 0 := by
      by_contra hc
      exact hQ ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
    rw [Formula.genCount_eq_add] at h0; omega
  induction F with
  | top | bot | elemLit _ _ => simp [replaceFirstGen]
  | genLit b a =>
      simp only [replaceFirstGen]
      by_cases h : a = P
      · subst h
        cases b
        · simp [Ne.symm hne]
        · simp at hpos0
      · have hneQ : a ≠ Q := fun heq ↦ hQ (by simp [heq])
        cases b <;> simp [h, hneQ]
  | and F G ihF ihG =>
      rw [Formula.genAtoms_and, Finset.mem_union, not_or] at hQ
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQ.1 ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQG0 : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
        have h0 : G.genCount Q = 0 := by
          by_contra hc; exact hQ.2 ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      simp only [Formula.posCount_and] at hpos0
      have hF := ihF hQ.1 (by omega) hQF0
      have hG := ihG hQ.2 (by omega) hQG0
      simp only [replaceFirstGen]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrG : (replaceFirstGen P Q G).2 <;>
          simp only [hrG, Bool.false_eq_true, ↓reduceIte] at hG ⊢ <;>
          simp [hG, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQG0]; omega
  | or F G ihF ihG =>
      rw [Formula.genAtoms_or, Finset.mem_union, not_or] at hQ
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQ.1 ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQG0 : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
        have h0 : G.genCount Q = 0 := by
          by_contra hc; exact hQ.2 ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      simp only [Formula.posCount_or] at hpos0
      have hF := ihF hQ.1 (by omega) hQF0
      have hG := ihG hQ.2 (by omega) hQG0
      simp only [replaceFirstGen]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrG : (replaceFirstGen P Q G).2 <;>
          simp only [hrG, Bool.false_eq_true, ↓reduceIte] at hG ⊢ <;>
          simp [hG, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQG0]; omega

/-- Replace the first occurrence of general atom `P` across a formula pool by `Q`. -/
private def replaceFirstGenList [DecidableEq Gen] (P Q : Gen) :
    List (Formula Gen Elem) → List (Formula Gen Elem) × Bool
  | [] => ([], false)
  | F :: rest =>
      let rF := replaceFirstGen P Q F
      if rF.2 then (rF.1 :: rest, true)
      else
        let rR := replaceFirstGenList P Q rest
        (F :: rR.1, rR.2)

private theorem replaceFirstGenList_length [DecidableEq Gen] (P Q : Gen)
    (l : List (Formula Gen Elem)) :
    (replaceFirstGenList P Q l).1.length = l.length := by
  induction l with
  | nil => rfl
  | cons F rest ih =>
      simp only [replaceFirstGenList]
      cases (replaceFirstGen P Q F).2 <;> simp [ih]

private theorem replaceFirstGenList_snd_iff [DecidableEq Gen] (P Q : Gen)
    (l : List (Formula Gen Elem)) :
    (replaceFirstGenList P Q l).2 = true ↔
      0 < Cirquent.poolSum (Formula.posCount P) l + Cirquent.poolSum (Formula.negCount P) l := by
  induction l with
  | nil => simp [replaceFirstGenList]
  | cons F rest ih =>
      simp only [replaceFirstGenList, Cirquent.poolSum_cons]
      cases hr : (replaceFirstGen P Q F).2
      · have hF0 : F.posCount P + F.negCount P = 0 := by
          have := (replaceFirstGen_snd_iff P Q F).not.mp (by simp [hr])
          rw [Formula.genCount_eq_add] at this; omega
        simp only [Bool.false_eq_true, ↓reduceIte, ih]
        omega
      · have hFpos := (replaceFirstGen_snd_iff P Q F).mp hr
        rw [Formula.genCount_eq_add] at hFpos
        simp only [↓reduceIte, true_iff]
        omega

private theorem replaceFirstGenList_subst [DecidableEq Gen] {P Q : Gen}
    {l : List (Formula Gen Elem)} (hQ : ∀ F ∈ l, Q ∉ F.genAtoms) :
    (replaceFirstGenList P Q l).1.map (Formula.subst (renameOneSubst Q P)) = l := by
  induction l with
  | nil => rfl
  | cons F rest ih =>
      have hQF : Q ∉ F.genAtoms := hQ F (List.mem_cons_self ..)
      have hQR : ∀ G ∈ rest, Q ∉ G.genAtoms := fun G hG ↦ hQ G (List.mem_cons_of_mem F hG)
      simp only [replaceFirstGenList]
      cases (replaceFirstGen P Q F).2
      · simp [subst_renameOneSubst_of_notMem hQF, ih hQR]
      · simp only [↓reduceIte, List.map_cons, replaceFirstGen_subst hQF, List.cons.injEq, true_and]
        conv_rhs => rw [← List.map_id rest]
        exact List.map_congr_left (fun G hG ↦ subst_renameOneSubst_of_notMem (hQR G hG))

private theorem replaceFirstGenList_counts_other [DecidableEq Gen] {P Q R : Gen}
    (hRP : R ≠ P) (hRQ : R ≠ Q) (l : List (Formula Gen Elem)) :
    Cirquent.poolSum (Formula.posCount R) (replaceFirstGenList P Q l).1 =
      Cirquent.poolSum (Formula.posCount R) l ∧
    Cirquent.poolSum (Formula.negCount R) (replaceFirstGenList P Q l).1 =
      Cirquent.poolSum (Formula.negCount R) l := by
  induction l with
  | nil => simp [replaceFirstGenList]
  | cons F rest ih =>
      have hF := replaceFirstGen_counts_other (Elem := Elem) hRP hRQ F
      simp only [replaceFirstGenList]
      cases (replaceFirstGen P Q F).2 <;> simp [hF, ih]

private theorem replaceFirstGenList_counts_posOnly [DecidableEq Gen] {P Q : Gen} (hne : P ≠ Q)
    {l : List (Formula Gen Elem)} (hQ : ∀ F ∈ l, Q ∉ F.genAtoms)
    (hneg0 : Cirquent.poolSum (Formula.negCount P) l = 0) :
    let r := replaceFirstGenList P Q l
    Cirquent.poolSum (Formula.negCount P) r.1 = 0 ∧
    Cirquent.poolSum (Formula.negCount Q) r.1 = 0 ∧
    (if r.2 then
       Cirquent.poolSum (Formula.posCount P) r.1 + 1 = Cirquent.poolSum (Formula.posCount P) l ∧
       Cirquent.poolSum (Formula.posCount Q) r.1 = 1
     else
       Cirquent.poolSum (Formula.posCount P) r.1 = Cirquent.poolSum (Formula.posCount P) l ∧
       Cirquent.poolSum (Formula.posCount Q) r.1 = 0) := by
  induction l with
  | nil => simp [replaceFirstGenList]
  | cons F rest ih =>
      have hQF : Q ∉ F.genAtoms := hQ F (List.mem_cons_self ..)
      have hQR : ∀ G ∈ rest, Q ∉ G.genAtoms := fun G hG ↦ hQ G (List.mem_cons_of_mem F hG)
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQF ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQR0 : Cirquent.poolSum (Formula.posCount Q) rest = 0 ∧
          Cirquent.poolSum (Formula.negCount Q) rest = 0 := by
        clear ih hneg0 hQF hQF0 hQ
        induction rest with
        | nil => simp
        | cons G rs ihr =>
            have hG : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
              have h0 : G.genCount Q = 0 := by
                by_contra hc
                exact hQR G (List.mem_cons_self ..)
                  ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
              rw [Formula.genCount_eq_add] at h0; omega
            have hRs := ihr (fun H hH ↦ hQR H (List.mem_cons_of_mem G hH))
            simp [hG, hRs]
      simp only [Cirquent.poolSum_cons] at hneg0
      have hF := replaceFirstGen_counts_posOnly hne hQF (by omega)
      have hR := ih hQR (by omega)
      simp only [replaceFirstGenList]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrR : (replaceFirstGenList P Q rest).2 <;>
          simp only [hrR, Bool.false_eq_true, ↓reduceIte] at hR ⊢ <;>
          simp [hR, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQR0]; omega

private theorem replaceFirstGenList_counts_negOnly [DecidableEq Gen] {P Q : Gen} (hne : P ≠ Q)
    {l : List (Formula Gen Elem)} (hQ : ∀ F ∈ l, Q ∉ F.genAtoms)
    (hpos0 : Cirquent.poolSum (Formula.posCount P) l = 0) :
    let r := replaceFirstGenList P Q l
    Cirquent.poolSum (Formula.posCount P) r.1 = 0 ∧
    Cirquent.poolSum (Formula.posCount Q) r.1 = 0 ∧
    (if r.2 then
       Cirquent.poolSum (Formula.negCount P) r.1 + 1 = Cirquent.poolSum (Formula.negCount P) l ∧
       Cirquent.poolSum (Formula.negCount Q) r.1 = 1
     else
       Cirquent.poolSum (Formula.negCount P) r.1 = Cirquent.poolSum (Formula.negCount P) l ∧
       Cirquent.poolSum (Formula.negCount Q) r.1 = 0) := by
  induction l with
  | nil => simp [replaceFirstGenList]
  | cons F rest ih =>
      have hQF : Q ∉ F.genAtoms := hQ F (List.mem_cons_self ..)
      have hQR : ∀ G ∈ rest, Q ∉ G.genAtoms := fun G hG ↦ hQ G (List.mem_cons_of_mem F hG)
      have hQF0 : F.posCount Q = 0 ∧ F.negCount Q = 0 := by
        have h0 : F.genCount Q = 0 := by
          by_contra hc; exact hQF ((Formula.mem_genAtoms_iff Q F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.genCount_eq_add] at h0; omega
      have hQR0 : Cirquent.poolSum (Formula.posCount Q) rest = 0 ∧
          Cirquent.poolSum (Formula.negCount Q) rest = 0 := by
        clear ih hpos0 hQF hQF0 hQ
        induction rest with
        | nil => simp
        | cons G rs ihr =>
            have hG : G.posCount Q = 0 ∧ G.negCount Q = 0 := by
              have h0 : G.genCount Q = 0 := by
                by_contra hc
                exact hQR G (List.mem_cons_self ..)
                  ((Formula.mem_genAtoms_iff Q G).mpr (Nat.pos_of_ne_zero hc))
              rw [Formula.genCount_eq_add] at h0; omega
            have hRs := ihr (fun H hH ↦ hQR H (List.mem_cons_of_mem G hH))
            simp [hG, hRs]
      simp only [Cirquent.poolSum_cons] at hpos0
      have hF := replaceFirstGen_counts_negOnly hne hQF (by omega)
      have hR := ih hQR (by omega)
      simp only [replaceFirstGenList]
      cases hrF : (replaceFirstGen P Q F).2
      · simp only [hrF, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        cases hrR : (replaceFirstGenList P Q rest).2 <;>
          simp only [hrR, Bool.false_eq_true, ↓reduceIte] at hR ⊢ <;>
          simp [hR, hQF0] <;> omega
      · simp only [hrF, ↓reduceIte] at hF ⊢
        simp [hF, hQR0]; omega

private theorem poolSum_le_of_mem {f : Formula Gen Elem → ℕ} {l : List (Formula Gen Elem)}
    {F : Formula Gen Elem} (hF : F ∈ l) : f F ≤ Cirquent.poolSum f l := by
  induction l with
  | nil => cases hF
  | cons G rest ih =>
      simp only [Cirquent.poolSum_cons]
      rcases List.mem_cons.mp hF with rfl | hmem
      · omega
      · have := ih hmem; omega

/-- Every binary tautology is an instance of some normal binary tautology. -/
theorem exists_normalBinary_of_binaryTautology [DecidableEq Gen] [Infinite Gen]
    {B : Cirquent Gen Elem} (hbin : B.IsBinary) (htaut : B.IsTautology) :
    ∃ C : Cirquent Gen Elem, C.IsNormalBinary ∧ C.IsTautology ∧ B.IsInstance C := by
  let badAtoms : Cirquent Gen Elem → Finset Gen :=
    fun X ↦ X.genAtoms.filter (fun P ↦ X.posCount P = 2 ∨ X.negCount P = 2)
  suffices ∀ n (X : Cirquent Gen Elem), (badAtoms X).card = n →
      X.IsBinary → X.IsTautology →
      ∃ C : Cirquent Gen Elem, C.IsNormalBinary ∧ C.IsTautology ∧ X.IsInstance C from
    this (badAtoms B).card B rfl hbin htaut
  intro n
  induction n with
  | zero =>
      intro X hcard hXbin hXtaut
      refine ⟨X, ?_, hXtaut, Cirquent.isInstance_refl X⟩
      rw [Cirquent.isNormalBinary_iff]
      intro P
      have hle2 := (Cirquent.isBinary_iff X).mp hXbin P
      rw [Cirquent.genCount_eq_add] at hle2
      have hnotbad : P ∉ badAtoms X := by
        rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty P
      simp only [badAtoms, Finset.mem_filter, Cirquent.mem_genAtoms_iff,
        Cirquent.genCount_eq_add] at hnotbad
      omega
  | succ m ih =>
      intro X hcard hXbin hXtaut
      have hne_bad : (badAtoms X).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨P, hPbad⟩ := hne_bad
      have hPbad' := hPbad
      simp only [badAtoms, Finset.mem_filter, Cirquent.mem_genAtoms_iff,
        Cirquent.genCount_eq_add] at hPbad'
      obtain ⟨hPpos_cnt, hP2⟩ := hPbad'
      obtain ⟨Q, hQnot⟩ := Infinite.exists_notMem_finset X.genAtoms
      have hnePQ : P ≠ Q := fun heq ↦ hQnot (heq ▸ (Cirquent.mem_genAtoms_iff P X).mpr (by
        rw [Cirquent.genCount_eq_add]; omega))
      have hQpool : ∀ F ∈ X.pool, Q ∉ F.genAtoms := fun F hF hQF ↦
        hQnot ((Cirquent.mem_genAtoms_iff_exists Q X).mpr ⟨F, hF, hQF⟩)
      let X' : Cirquent Gen Elem :=
        ⟨(replaceFirstGenList P Q X.pool).1, X.groups, fun g hg i hi ↦ by
          rw [replaceFirstGenList_length]; exact X.groups_subset g hg i hi⟩
      have hsubst : X'.subst (renameOneSubst Q P) = X := by
        refine Cirquent.ext ?_ (Cirquent.subst_groups _ _)
        rw [Cirquent.subst_pool]
        exact replaceFirstGenList_subst hQpool
      have hrep : (replaceFirstGenList P Q X.pool).2 = true := by
        rw [replaceFirstGenList_snd_iff]
        rw [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum] at hPpos_cnt
        exact hPpos_cnt
      have hXbinP := (Cirquent.isBinary_iff X).mp hXbin P
      rw [Cirquent.genCount_eq_add] at hXbinP
      have hother : ∀ R, R ≠ P → R ≠ Q →
          X'.posCount R = X.posCount R ∧ X'.negCount R = X.negCount R := by
        intro R hRP hRQ
        simp only [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, X']
        exact replaceFirstGenList_counts_other hRP hRQ X.pool
      have hPQ_counts : (X'.posCount P = 1 ∧ X'.negCount P = 0 ∧
          X'.posCount Q = 1 ∧ X'.negCount Q = 0) ∨
          (X'.posCount P = 0 ∧ X'.negCount P = 1 ∧
          X'.posCount Q = 0 ∧ X'.negCount Q = 1) := by
        rcases hP2 with hpos2 | hneg2
        · left
          have hneg0 : Cirquent.poolSum (Formula.negCount P) X.pool = 0 := by
            rw [← Cirquent.negCount_eq_poolSum]; omega
          have hc := replaceFirstGenList_counts_posOnly hnePQ hQpool hneg0
          simp only [hrep, ↓reduceIte] at hc
          simp only [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, X'] at hpos2 ⊢
          omega
        · right
          have hpos0 : Cirquent.poolSum (Formula.posCount P) X.pool = 0 := by
            rw [← Cirquent.posCount_eq_poolSum]; omega
          have hc := replaceFirstGenList_counts_negOnly hnePQ hQpool hpos0
          simp only [hrep, ↓reduceIte] at hc
          simp only [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, X'] at hneg2 ⊢
          omega
      have hX'bin : X'.IsBinary := by
        rw [Cirquent.isBinary_iff]
        intro R
        rw [Cirquent.genCount_eq_add]
        by_cases hRP : R = P
        · subst hRP; rcases hPQ_counts with h | h <;> omega
        · by_cases hRQ : R = Q
          · subst hRQ; rcases hPQ_counts with h | h <;> omega
          · have hR := hother R hRP hRQ
            have hle := (Cirquent.isBinary_iff X).mp hXbin R
            rw [Cirquent.genCount_eq_add] at hle
            omega
      have hX'taut : X'.IsTautology := by
        rw [Cirquent.isTautology_iff]
        intro M
        rcases hPQ_counts with ⟨_, hnp0, _, hnq0⟩ | ⟨hpp0, _, hpq0, _⟩
        · let M' : Model Gen Elem :=
            ⟨fun R ↦ if R = P ∨ R = Q then false else M.gen R, M.elem⟩
          have hM'QP : M'.gen Q = M'.gen P := by simp [M']
          have hM'true : X'.IsTrue M' := by
            have h1 := (Cirquent.isTautology_iff X).mp hXtaut M'
            rw [← hsubst, isTrue_subst_renameOneSubst hM'QP] at h1
            exact h1
          rw [Cirquent.isTrue_iff] at hM'true ⊢
          intro g hg
          rcases (Cirquent.groupTrue_iff M' X' g).mp (hM'true g hg) with ⟨i, hi, hlt, heval⟩
          refine (Cirquent.groupTrue_iff M X' g).mpr ⟨i, hi, hlt, ?_⟩
          refine Formula.eval_mono_false (M₁ := M) (M₂ := M') (fun _ ↦ rfl)
            (fun R _ hR ↦ ?_) (fun R hRneg hR ↦ ?_) heval
          · by_cases hPQ : R = P ∨ R = Q
            · simp [M', hPQ] at hR
            · simpa [M', hPQ] using hR
          · have hmem : X'.pool[i]'hlt ∈ X'.pool := List.getElem_mem hlt
            have hle := poolSum_le_of_mem (f := Formula.negCount R) hmem
            rw [← Cirquent.negCount_eq_poolSum] at hle
            have hne1 : ¬ (R = P ∨ R = Q) := by
              rintro (rfl | rfl) <;> omega
            simpa [M', hne1] using hR
        · let M' : Model Gen Elem :=
            ⟨fun R ↦ if R = P ∨ R = Q then true else M.gen R, M.elem⟩
          have hM'QP : M'.gen Q = M'.gen P := by simp [M']
          have hM'true : X'.IsTrue M' := by
            have h1 := (Cirquent.isTautology_iff X).mp hXtaut M'
            rw [← hsubst, isTrue_subst_renameOneSubst hM'QP] at h1
            exact h1
          rw [Cirquent.isTrue_iff] at hM'true ⊢
          intro g hg
          rcases (Cirquent.groupTrue_iff M' X' g).mp (hM'true g hg) with ⟨i, hi, hlt, heval⟩
          refine (Cirquent.groupTrue_iff M X' g).mpr ⟨i, hi, hlt, ?_⟩
          refine Formula.eval_mono_false (M₁ := M) (M₂ := M') (fun _ ↦ rfl)
            (fun R hRpos hR ↦ ?_) (fun R _ hR ↦ ?_) heval
          · have hmem : X'.pool[i]'hlt ∈ X'.pool := List.getElem_mem hlt
            have hle := poolSum_le_of_mem (f := Formula.posCount R) hmem
            rw [← Cirquent.posCount_eq_poolSum] at hle
            have hne1 : ¬ (R = P ∨ R = Q) := by
              rintro (rfl | rfl) <;> omega
            simpa [M', hne1] using hR
          · by_cases hPQ : R = P ∨ R = Q
            · simp [M', hPQ] at hR
            · simpa [M', hPQ] using hR
      have hbad_eq : badAtoms X' = (badAtoms X).erase P := by
        ext R
        simp only [badAtoms, Finset.mem_erase, Finset.mem_filter, Cirquent.mem_genAtoms_iff,
          Cirquent.genCount_eq_add]
        by_cases hRP : R = P
        · subst hRP; rcases hPQ_counts with h | h <;> simp <;> omega
        · by_cases hRQ : R = Q
          · subst hRQ
            have hQ0 : X.genCount R = 0 := by
              by_contra hc
              exact hQnot ((Cirquent.mem_genAtoms_iff R X).mpr (Nat.pos_of_ne_zero hc))
            rw [Cirquent.genCount_eq_add] at hQ0
            rcases hPQ_counts with h | h <;> simp [hRP] <;> omega
          · have hR := hother R hRP hRQ
            simp [hRP, hR]
      have hcard' : (badAtoms X').card = m := by
        rw [hbad_eq, Finset.card_erase_of_mem hPbad]; omega
      obtain ⟨C, hCnorm, hCtaut, hX'inst⟩ := ih X' hcard' hX'bin hX'taut
      have hXX' : X.IsInstance X' := (Cirquent.isInstance_iff X X').mpr ⟨renameOneSubst Q P, hsubst⟩
      exact ⟨C, hCnorm, hCtaut, Cirquent.isInstance_trans hXX' hX'inst⟩

/-! ### Part 2: Linearizing a substitution on a normal binary tautology -/

private theorem linFormula_spec [DecidableEq Gen] (e : ℕ ↪ Gen) (F : Formula Gen Elem) (k : ℕ) :
    ∃ (k' : ℕ) (F' : Formula Gen Elem) (τ : Subst Gen Elem),
      k ≤ k' ∧
      Formula.IsAtomicSubst τ ∧
      F'.subst τ = F ∧
      (∀ X : Gen, F'.genCount X ≤ 1) ∧
      (∀ X ∈ F'.genAtoms, ∃ m, k ≤ m ∧ m < k' ∧ X = e m) := by
  classical
  have hid_at : Formula.IsAtomicSubst (Formula.idSubst : Subst Gen Elem) :=
    (Formula.isAtomicSubst_iff _).mpr (fun P ↦ by
      rw [Formula.idSubst_apply]; exact Formula.isAtom_genLit_true P)
  induction F generalizing k with
  | top =>
      exact ⟨k, .top, Formula.idSubst, le_refl k, hid_at, Formula.subst_top _,
        fun _ ↦ by simp [Formula.genCount_eq_add], fun _ h ↦ by simp at h⟩
  | bot =>
      exact ⟨k, .bot, Formula.idSubst, le_refl k, hid_at, Formula.subst_bot _,
        fun _ ↦ by simp [Formula.genCount_eq_add], fun _ h ↦ by simp at h⟩
  | elemLit b p =>
      exact ⟨k, .elemLit b p, Formula.idSubst, le_refl k, hid_at, Formula.subst_elemLit _ _ _,
        fun _ ↦ by simp [Formula.genCount_eq_add], fun _ h ↦ by simp at h⟩
  | genLit b P =>
      refine ⟨k + 1, .genLit b (e k), fun X ↦ if X = e k then .genLit true P else .genLit true X,
        Nat.le_succ k, ?_, ?_, ?_, ?_⟩
      · rw [Formula.isAtomicSubst_iff]; intro X; split_ifs <;> exact Formula.isAtom_genLit_true _
      · cases b <;> simp
      · intro X; rw [Formula.genCount_eq_add]; cases b <;> by_cases h : e k = X <;> simp [h]
      · intro X hX; simp only [Formula.genAtoms_genLit, Finset.mem_singleton] at hX
        exact ⟨k, le_refl k, Nat.lt_succ_self k, hX⟩
  | and F G ihF ihG =>
      obtain ⟨k₁, F', τ₁, hk₁, hat₁, hsub₁, hcnt₁, hrng₁⟩ := ihF k
      obtain ⟨k₂, G', τ₂, hk₂, hat₂, hsub₂, hcnt₂, hrng₂⟩ := ihG k₁
      have hdisj : Disjoint F'.genAtoms G'.genAtoms := by
        rw [Finset.disjoint_left]
        intro X hXF hXG
        obtain ⟨m₁, _, hm₁, rfl⟩ := hrng₁ X hXF
        obtain ⟨m₂, hm₂, _, heq⟩ := hrng₂ (e m₁) hXG
        have := e.injective heq
        omega
      let τ : Subst Gen Elem := fun X ↦ if X ∈ F'.genAtoms then τ₁ X else τ₂ X
      refine ⟨k₂, .and F' G', τ, le_trans hk₁ hk₂, ?_, ?_, ?_, ?_⟩
      · rw [Formula.isAtomicSubst_iff]
        intro X
        simp only [τ]
        split_ifs
        · exact (Formula.isAtomicSubst_iff _).mp hat₁ X
        · exact (Formula.isAtomicSubst_iff _).mp hat₂ X
      · simp only [Formula.subst_and]
        congr 1
        · rw [Formula.subst_congr (τ := τ₁) (fun X hX ↦ by simp [τ, hX]), hsub₁]
        · rw [Formula.subst_congr (τ := τ₂) (fun X hX ↦ by
            have hnot : X ∉ F'.genAtoms := fun h ↦ Finset.disjoint_left.mp hdisj h hX
            simp [τ, hnot]), hsub₂]
      · intro X
        rw [Formula.genCount_eq_add, Formula.posCount_and, Formula.negCount_and]
        by_cases hXF : X ∈ F'.genAtoms
        · have hXG : X ∉ G'.genAtoms := Finset.disjoint_left.mp hdisj hXF
          have hG0 : G'.genCount X = 0 := by
            by_contra hc; exact hXG ((Formula.mem_genAtoms_iff X G').mpr (Nat.pos_of_ne_zero hc))
          have hF1 := hcnt₁ X
          rw [Formula.genCount_eq_add] at hF1 hG0; omega
        · have hF0 : F'.genCount X = 0 := by
            by_contra hc; exact hXF ((Formula.mem_genAtoms_iff X F').mpr (Nat.pos_of_ne_zero hc))
          have hG1 := hcnt₂ X
          rw [Formula.genCount_eq_add] at hF0 hG1; omega
      · intro X hX
        simp only [Formula.genAtoms_and, Finset.mem_union] at hX
        rcases hX with hXF | hXG
        · obtain ⟨m, hm1, hm2, rfl⟩ := hrng₁ X hXF
          exact ⟨m, hm1, lt_of_lt_of_le hm2 hk₂, rfl⟩
        · obtain ⟨m, hm1, hm2, rfl⟩ := hrng₂ X hXG
          exact ⟨m, le_trans hk₁ hm1, hm2, rfl⟩
  | or F G ihF ihG =>
      obtain ⟨k₁, F', τ₁, hk₁, hat₁, hsub₁, hcnt₁, hrng₁⟩ := ihF k
      obtain ⟨k₂, G', τ₂, hk₂, hat₂, hsub₂, hcnt₂, hrng₂⟩ := ihG k₁
      have hdisj : Disjoint F'.genAtoms G'.genAtoms := by
        rw [Finset.disjoint_left]
        intro X hXF hXG
        obtain ⟨m₁, _, hm₁, rfl⟩ := hrng₁ X hXF
        obtain ⟨m₂, hm₂, _, heq⟩ := hrng₂ (e m₁) hXG
        have := e.injective heq
        omega
      let τ : Subst Gen Elem := fun X ↦ if X ∈ F'.genAtoms then τ₁ X else τ₂ X
      refine ⟨k₂, .or F' G', τ, le_trans hk₁ hk₂, ?_, ?_, ?_, ?_⟩
      · rw [Formula.isAtomicSubst_iff]
        intro X
        simp only [τ]
        split_ifs
        · exact (Formula.isAtomicSubst_iff _).mp hat₁ X
        · exact (Formula.isAtomicSubst_iff _).mp hat₂ X
      · simp only [Formula.subst_or]
        congr 1
        · rw [Formula.subst_congr (τ := τ₁) (fun X hX ↦ by simp [τ, hX]), hsub₁]
        · rw [Formula.subst_congr (τ := τ₂) (fun X hX ↦ by
            have hnot : X ∉ F'.genAtoms := fun h ↦ Finset.disjoint_left.mp hdisj h hX
            simp [τ, hnot]), hsub₂]
      · intro X
        rw [Formula.genCount_eq_add, Formula.posCount_or, Formula.negCount_or]
        by_cases hXF : X ∈ F'.genAtoms
        · have hXG : X ∉ G'.genAtoms := Finset.disjoint_left.mp hdisj hXF
          have hG0 : G'.genCount X = 0 := by
            by_contra hc; exact hXG ((Formula.mem_genAtoms_iff X G').mpr (Nat.pos_of_ne_zero hc))
          have hF1 := hcnt₁ X
          rw [Formula.genCount_eq_add] at hF1 hG0; omega
        · have hF0 : F'.genCount X = 0 := by
            by_contra hc; exact hXF ((Formula.mem_genAtoms_iff X F').mpr (Nat.pos_of_ne_zero hc))
          have hG1 := hcnt₂ X
          rw [Formula.genCount_eq_add] at hF0 hG1; omega
      · intro X hX
        simp only [Formula.genAtoms_or, Finset.mem_union] at hX
        rcases hX with hXF | hXG
        · obtain ⟨m, hm1, hm2, rfl⟩ := hrng₁ X hXF
          exact ⟨m, hm1, lt_of_lt_of_le hm2 hk₂, rfl⟩
        · obtain ⟨m, hm1, hm2, rfl⟩ := hrng₂ X hXG
          exact ⟨m, le_trans hk₁ hm1, hm2, rfl⟩

/-- Factor any substitution `σ` over a finite set `S` of general atoms as `τ ∘ σ'` where `τ` is
atomic-level, each `σ' P` (`P ∈ S`) has at most one occurrence of each general atom, and the
general-atom sets of `σ' P` for distinct `P ∈ S` are pairwise disjoint. -/
private theorem exists_linear_subst [DecidableEq Gen] [Infinite Gen]
    (S : Finset Gen) (σ : Subst Gen Elem) :
    ∃ (σ' τ : Subst Gen Elem),
      Formula.IsAtomicSubst τ ∧
      (∀ P ∈ S, (σ' P).subst τ = σ P) ∧
      (∀ P ∈ S, ∀ X : Gen, (σ' P).genCount X ≤ 1) ∧
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint (σ' P).genAtoms (σ' Q).genAtoms) := by
  let e : ℕ ↪ Gen := Infinite.natEmbedding Gen
  have hid_at : Formula.IsAtomicSubst (Formula.idSubst : Subst Gen Elem) :=
    (Formula.isAtomicSubst_iff _).mpr (fun P ↦ by
      rw [Formula.idSubst_apply]; exact Formula.isAtom_genLit_true P)
  suffices ∀ (T : Finset Gen) (k : ℕ),
      ∃ (k' : ℕ) (σ' τ : Subst Gen Elem),
        k ≤ k' ∧
        Formula.IsAtomicSubst τ ∧
        (∀ P ∈ T, (σ' P).subst τ = σ P) ∧
        (∀ P ∈ T, ∀ X : Gen, (σ' P).genCount X ≤ 1) ∧
        (∀ P ∈ T, ∀ X ∈ (σ' P).genAtoms, ∃ m, k ≤ m ∧ m < k' ∧ X = e m) ∧
        (∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → Disjoint (σ' P).genAtoms (σ' Q).genAtoms) by
    obtain ⟨_, σ', τ, _, hat, hsub, hcnt, _, hdisj⟩ := this S 0
    exact ⟨σ', τ, hat, hsub, hcnt, hdisj⟩
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro k
      exact ⟨k, Formula.idSubst, Formula.idSubst, le_refl k, hid_at,
        by simp, by simp, by simp, by simp⟩
  | insert P T hPnot ih =>
      intro k
      obtain ⟨k₁, F', τ₁, hk₁, hat₁, hsub₁, hcnt₁, hrng₁⟩ := linFormula_spec e (σ P) k
      obtain ⟨k₂, σ₂, τ₂, hk₂, hat₂, hsub₂, hcnt₂, hrng₂, hdisj₂⟩ := ih k₁
      have hdisjP : ∀ Q ∈ T, Disjoint F'.genAtoms (σ₂ Q).genAtoms := by
        intro Q hQ
        rw [Finset.disjoint_left]
        intro X hXF hXQ
        obtain ⟨m₁, _, hm₁, rfl⟩ := hrng₁ X hXF
        obtain ⟨m₂, hm₂, _, heq⟩ := hrng₂ Q hQ (e m₁) hXQ
        have := e.injective heq
        omega
      let σ' : Subst Gen Elem := fun X ↦ if X = P then F' else σ₂ X
      let τ : Subst Gen Elem := fun X ↦ if X ∈ F'.genAtoms then τ₁ X else τ₂ X
      refine ⟨k₂, σ', τ, le_trans hk₁ hk₂, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Formula.isAtomicSubst_iff]
        intro X; simp only [τ]; split_ifs
        · exact (Formula.isAtomicSubst_iff _).mp hat₁ X
        · exact (Formula.isAtomicSubst_iff _).mp hat₂ X
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQT
        · simp only [σ', ↓reduceIte]
          rw [Formula.subst_congr (τ := τ₁) (fun X hX ↦ by simp [τ, hX]), hsub₁]
        · have hQP : Q ≠ P := fun h ↦ hPnot (h ▸ hQT)
          simp only [σ', hQP, ↓reduceIte]
          rw [Formula.subst_congr (τ := τ₂) (fun X hX ↦ by
            have hnot : X ∉ F'.genAtoms := fun h ↦ Finset.disjoint_left.mp (hdisjP Q hQT) h hX
            simp [τ, hnot]), hsub₂ Q hQT]
      · intro Q hQ X
        rcases Finset.mem_insert.mp hQ with rfl | hQT
        · simpa [σ'] using hcnt₁ X
        · have hQP : Q ≠ P := fun h ↦ hPnot (h ▸ hQT)
          simpa [σ', hQP] using hcnt₂ Q hQT X
      · intro Q hQ X hX
        rcases Finset.mem_insert.mp hQ with rfl | hQT
        · simp only [σ', ↓reduceIte] at hX
          obtain ⟨m, hm1, hm2, rfl⟩ := hrng₁ X hX
          exact ⟨m, hm1, lt_of_lt_of_le hm2 hk₂, rfl⟩
        · have hQP : Q ≠ P := fun h ↦ hPnot (h ▸ hQT)
          simp only [σ', hQP, ↓reduceIte] at hX
          obtain ⟨m, hm1, hm2, rfl⟩ := hrng₂ Q hQT X hX
          exact ⟨m, le_trans hk₁ hm1, hm2, rfl⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        rcases Finset.mem_insert.mp hQ₁ with rfl | hQ₁T <;>
          rcases Finset.mem_insert.mp hQ₂ with rfl | hQ₂T
        · exact False.elim (hne rfl)
        · simp only [σ', ↓reduceIte, Ne.symm hne]; exact hdisjP Q₂ hQ₂T
        · simp only [σ', ↓reduceIte, hne]; exact (hdisjP Q₁ hQ₁T).symm
        · have h1 : Q₁ ≠ P := fun h ↦ hPnot (h ▸ hQ₁T)
          have h2 : Q₂ ≠ P := fun h ↦ hPnot (h ▸ hQ₂T)
          simp only [σ', h1, h2, ↓reduceIte]; exact hdisj₂ Q₁ hQ₁T Q₂ hQ₂T hne

private theorem formula_counts_subst_single [DecidableEq Gen] (σ' : Subst Gen Elem)
    (P X : Gen) (F : Formula Gen Elem)
    (hother : ∀ Q ∈ F.genAtoms, Q ≠ P → (σ' Q).posCount X = 0 ∧ (σ' Q).negCount X = 0) :
    (F.subst σ').posCount X =
      F.posCount P * (σ' P).posCount X + F.negCount P * (σ' P).negCount X ∧
    (F.subst σ').negCount X =
      F.posCount P * (σ' P).negCount X + F.negCount P * (σ' P).posCount X := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b a =>
      by_cases h : a = P
      · subst h; cases b <;> simp
      · have h0 := hother a (by simp) h
        cases b <;> simp [h, h0]
  | and F G ihF ihG =>
      have hF := ihF (fun Q hQ ↦
        hother Q (by rw [Formula.genAtoms_and]; exact Finset.mem_union_left _ hQ))
      have hG := ihG (fun Q hQ ↦
        hother Q (by rw [Formula.genAtoms_and]; exact Finset.mem_union_right _ hQ))
      simp only [Formula.subst_and, Formula.posCount_and, Formula.negCount_and, hF, hG]
      constructor <;> ring
  | or F G ihF ihG =>
      have hF := ihF (fun Q hQ ↦
        hother Q (by rw [Formula.genAtoms_or]; exact Finset.mem_union_left _ hQ))
      have hG := ihG (fun Q hQ ↦
        hother Q (by rw [Formula.genAtoms_or]; exact Finset.mem_union_right _ hQ))
      simp only [Formula.subst_or, Formula.posCount_or, Formula.negCount_or, hF, hG]
      constructor <;> ring

private theorem pool_counts_subst_single [DecidableEq Gen] (σ' : Subst Gen Elem)
    (P X : Gen) (l : List (Formula Gen Elem))
    (hpool : ∀ F ∈ l, ∀ Q ∈ F.genAtoms, Q ≠ P → (σ' Q).posCount X = 0 ∧ (σ' Q).negCount X = 0) :
    Cirquent.poolSum (Formula.posCount X) (l.map (Formula.subst σ')) =
      Cirquent.poolSum (Formula.posCount P) l * (σ' P).posCount X +
      Cirquent.poolSum (Formula.negCount P) l * (σ' P).negCount X ∧
    Cirquent.poolSum (Formula.negCount X) (l.map (Formula.subst σ')) =
      Cirquent.poolSum (Formula.posCount P) l * (σ' P).negCount X +
      Cirquent.poolSum (Formula.negCount P) l * (σ' P).posCount X := by
  induction l with
  | nil => simp
  | cons F rest ih =>
      have hF := formula_counts_subst_single σ' P X F (hpool F (List.mem_cons_self ..))
      have hR := ih (fun G hG ↦ hpool G (List.mem_cons_of_mem F hG))
      simp only [List.map_cons, Cirquent.poolSum_cons, hF, hR]
      constructor <;> ring

private theorem cirquent_counts_subst_single [DecidableEq Gen] (σ' : Subst Gen Elem)
    (P X : Gen) (C : Cirquent Gen Elem)
    (hother : ∀ Q ∈ C.genAtoms, Q ≠ P → (σ' Q).posCount X = 0 ∧ (σ' Q).negCount X = 0) :
    (C.subst σ').posCount X =
      C.posCount P * (σ' P).posCount X + C.negCount P * (σ' P).negCount X ∧
    (C.subst σ').negCount X =
      C.posCount P * (σ' P).negCount X + C.negCount P * (σ' P).posCount X := by
  simp only [Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum, Cirquent.subst_pool]
  exact pool_counts_subst_single σ' P X C.pool
    (fun F hF Q hQ hQP ↦ hother Q ((Cirquent.mem_genAtoms_iff_exists Q C).mpr ⟨F, hF, hQ⟩) hQP)

/-- **Lemma 8** (`main.tex:664-703`): A cirquent is an instance of a binary tautology if and only
if it is an atomic-level instance of some normal binary tautology. -/
theorem lemma_8 [DecidableEq Gen] [Infinite Gen] (A : Cirquent Gen Elem) :
    A.IsInstanceOfBinaryTautology ↔ A.IsAtomicInstanceOfNormalBinaryTautology := by
  constructor
  · intro hA
    rw [Cirquent.isInstanceOfBinaryTautology_iff] at hA
    rcases hA with ⟨B, hBbin, hBtaut, hAB⟩
    obtain ⟨C, hCnorm, hCtaut, hBC⟩ := exists_normalBinary_of_binaryTautology hBbin hBtaut
    have hAC : A.IsInstance C := Cirquent.isInstance_trans hAB hBC
    rcases (Cirquent.isInstance_iff A C).mp hAC with ⟨σ, hσ⟩
    obtain ⟨σ', τ, hτ_at, hτ_eq, hcnt, hdisj⟩ := exists_linear_subst C.genAtoms σ
    refine (Cirquent.isAtomicInstanceOfNormalBinaryTautology_iff A).mpr
      ⟨C.subst σ', ?_, Cirquent.isTautology_subst hCtaut σ', ?_⟩
    · rw [Cirquent.isNormalBinary_iff] at hCnorm ⊢
      intro X
      by_cases hex : ∃ P ∈ C.genAtoms, X ∈ (σ' P).genAtoms
      · rcases hex with ⟨P, hPC, hXP⟩
        have hother : ∀ Q ∈ C.genAtoms, Q ≠ P →
            (σ' Q).posCount X = 0 ∧ (σ' Q).negCount X = 0 := by
          intro Q hQC hQP
          have hnot : X ∉ (σ' Q).genAtoms :=
            Finset.disjoint_left.mp (hdisj P hPC Q hQC hQP.symm) hXP
          have h0 : (σ' Q).genCount X = 0 := by
            by_contra hc
            exact hnot ((Formula.mem_genAtoms_iff X (σ' Q)).mpr (Nat.pos_of_ne_zero hc))
          rw [Formula.genCount_eq_add] at h0; omega
        have hc := cirquent_counts_subst_single σ' P X C hother
        have hCP := hCnorm P
        have hσP := hcnt P hPC X
        rw [Formula.genCount_eq_add] at hσP
        rw [hc.1, hc.2]
        have h1 : (σ' P).posCount X = 0 ∨ (σ' P).negCount X = 0 := by omega
        rcases h1 with h0 | h0
        · simp only [h0, mul_zero, zero_add, add_zero]
          have hle1 : (σ' P).negCount X ≤ 1 := by omega
          exact ⟨Nat.mul_le_mul hCP.2 hle1, Nat.mul_le_mul hCP.1 hle1⟩
        · simp only [h0, mul_zero, zero_add, add_zero]
          have hle1 : (σ' P).posCount X ≤ 1 := by omega
          exact ⟨Nat.mul_le_mul hCP.1 hle1, Nat.mul_le_mul hCP.2 hle1⟩
      · push Not at hex
        have hother : ∀ Q ∈ C.genAtoms, Q ≠ X →
            (σ' Q).posCount X = 0 ∧ (σ' Q).negCount X = 0 := by
          intro Q hQC _
          have h0 : (σ' Q).genCount X = 0 := by
            by_contra hc
            exact hex Q hQC ((Formula.mem_genAtoms_iff X (σ' Q)).mpr (Nat.pos_of_ne_zero hc))
          rw [Formula.genCount_eq_add] at h0; omega
        have hc := cirquent_counts_subst_single σ' X X C hother
        by_cases hXC : X ∈ C.genAtoms
        · have h0 : (σ' X).genCount X = 0 := by
            by_contra hc0
            exact hex X hXC ((Formula.mem_genAtoms_iff X (σ' X)).mpr (Nat.pos_of_ne_zero hc0))
          rw [Formula.genCount_eq_add] at h0
          have hp0 : (σ' X).posCount X = 0 := by omega
          have hn0 : (σ' X).negCount X = 0 := by omega
          simp [hc.1, hc.2, hp0, hn0]
        · have h0 : C.genCount X = 0 := by
            by_contra hc0
            exact hXC ((Cirquent.mem_genAtoms_iff X C).mpr (Nat.pos_of_ne_zero hc0))
          rw [Cirquent.genCount_eq_add] at h0
          have hp0 : C.posCount X = 0 := by omega
          have hn0 : C.negCount X = 0 := by omega
          simp [hc.1, hc.2, hp0, hn0]
    · refine (Cirquent.isAtomicInstance_iff A (C.subst σ')).mpr ⟨τ, hτ_at, ?_⟩
      rw [← Cirquent.subst_compSubst]
      have hcongr : C.subst (Formula.compSubst τ σ') = C.subst σ := by
        apply Cirquent.subst_congr
        intro P hP
        rw [Formula.compSubst_apply]
        exact hτ_eq P hP
      rw [hcongr, hσ]
  · intro hA
    rw [Cirquent.isAtomicInstanceOfNormalBinaryTautology_iff] at hA
    rcases hA with ⟨T, hTnorm, hTtaut, hAT⟩
    rcases (Cirquent.isAtomicInstance_iff A T).mp hAT with ⟨σ, _, hσ⟩
    refine (Cirquent.isInstanceOfBinaryTautology_iff A).mpr
      ⟨T, ?_, hTtaut, (Cirquent.isInstance_iff A T).mpr ⟨σ, hσ⟩⟩
    rw [Cirquent.isBinary_iff]
    intro P
    have := (Cirquent.isNormalBinary_iff T).mp hTnorm P
    rw [Cirquent.genCount_eq_add]
    omega

/-- Formula-level specialization of **Lemma 8**: `ofFormula F` is an instance of a binary
tautology iff `F` is an atomic-level substitution instance of a normal binary tautology formula. -/
theorem formula_isInstanceOfBinaryTautology_iff_normal_atomic [DecidableEq Gen] [Infinite Gen]
    (F : Formula Gen Elem) :
    (Cirquent.ofFormula F).IsInstanceOfBinaryTautology ↔
      ∃ (T : Formula Gen Elem) (σ : Subst Gen Elem),
        (Cirquent.ofFormula T).IsNormalBinary ∧
        (∀ M : Model Gen Elem, T.eval M = true) ∧
        Formula.IsAtomicSubst σ ∧
        T.subst σ = F := by
  rw [lemma_8, Cirquent.isAtomicInstanceOfNormalBinaryTautology_iff]
  constructor
  · rintro ⟨C, hCnorm, hCtaut, hI⟩
    rcases (Cirquent.isAtomicInstance_iff _ C).mp hI with ⟨σ, hσ_at, hσ⟩
    have hinst : (Cirquent.ofFormula F).IsInstance C := (Cirquent.isInstance_iff _ C).mpr ⟨σ, hσ⟩
    rcases (Cirquent.isInstance_ofFormula_iff).mp hinst with ⟨T, rfl, _, _⟩
    have hsub : T.subst σ = F := by
      have := congrArg Cirquent.pool hσ
      simpa using this
    exact ⟨T, σ, hCnorm, (Cirquent.isTautology_ofFormula_iff T).mp hCtaut, hσ_at, hsub⟩
  · rintro ⟨T, σ, hTnorm, hTtaut, hσ_at, hsub⟩
    exact ⟨Cirquent.ofFormula T, hTnorm, (Cirquent.isTautology_ofFormula_iff T).mpr hTtaut,
      (Cirquent.isAtomicInstance_iff _ _).mpr ⟨σ, hσ_at, by simp [hsub]⟩⟩

end CL6

end Papers.arxiv_1106_2272

end
