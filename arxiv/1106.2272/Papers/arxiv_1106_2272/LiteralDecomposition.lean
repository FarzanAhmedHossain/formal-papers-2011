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

public import Papers.arxiv_1106_2272.CL6
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Bottom-Up Decomposition of Binary Tautologies to Literal Partitions

This module implements Stages 1–4 of the `(⇐)` proof of **Lemma 7** (`main.tex:546-662`) of
Wenyan Xu and Sanyang Liu, *Soundness and completeness of the cirquent calculus system CL6 for
computability logic* (`arXiv:1106.2272`): reducing any binary tautology bottom-up via
`(D E C W ∨ ∧)` to a binary cirquent with no homeless oformulas, no shared elementary
oformulas, no duplicate ogroups, and every ogroup either `{i}` (with `⊤`) or `{i, j}` (with
opposite non-logical literals).

## Main definitions

- `Papers.arxiv_1106_2272.CL6.IsHoused`: whether a pool index belongs to some ogroup.
- `Papers.arxiv_1106_2272.CL6.IsMinLitGroup`: minimal tautological literal ogroup.
- `Papers.arxiv_1106_2272.CL6.groupCount`: number of ogroups containing a pool index.

## Main results

- `Papers.arxiv_1106_2272.CL6.provable_of_nodup_unshared_binary`: reduction of **CL6**
  provability of any binary tautology to the unshared, duplicate-free minimal literal case.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CL6

universe u v

variable {Gen : Type u} {Elem : Type v}

/-- Whether pool index `i` belongs to at least one ogroup of `C` ("housed"). -/
def IsHoused (C : Cirquent Gen Elem) (i : ℕ) : Prop :=
  ∃ g ∈ C.groups, i ∈ g

theorem isHoused_iff (C : Cirquent Gen Elem) (i : ℕ) :
    IsHoused C i ↔ ∃ g ∈ C.groups, i ∈ g := by rfl

/-- A group `g` of `C` is a minimal tautological literal group: either `{i}` with
`C.pool[i] = ⊤`, or `{i, j}` (`i ≠ j`) with opposite non-logical literals. -/
def IsMinLitGroup (C : Cirquent Gen Elem) (g : Finset ℕ) : Prop :=
  (∃ i, ∃ hi : i < C.pool.length, g = {i} ∧ C.pool[i]'hi = .top) ∨
  (∃ i j, i ≠ j ∧ ∃ hi : i < C.pool.length, ∃ hj : j < C.pool.length,
    g = {i, j} ∧ (C.pool[i]'hi).IsNonLogicalLiteral ∧ C.pool[j]'hj = (C.pool[i]'hi).neg)

theorem isMinLitGroup_iff (C : Cirquent Gen Elem) (g : Finset ℕ) :
    IsMinLitGroup C g ↔
      (∃ i, ∃ hi : i < C.pool.length, g = {i} ∧ C.pool[i]'hi = .top) ∨
      (∃ i j, i ≠ j ∧ ∃ hi : i < C.pool.length, ∃ hj : j < C.pool.length,
        g = {i, j} ∧ (C.pool[i]'hi).IsNonLogicalLiteral ∧ C.pool[j]'hj = (C.pool[i]'hi).neg) := by
  rfl

/-- Number of ogroups of `C` containing pool index `i`. -/
def groupCount (C : Cirquent Gen Elem) (i : ℕ) : ℕ :=
  C.groups.countP (fun g ↦ decide (i ∈ g))

theorem groupCount_eq (C : Cirquent Gen Elem) (i : ℕ) :
    groupCount C i = C.groups.countP (fun g ↦ decide (i ∈ g)) := by rfl

private instance (C : Cirquent Gen Elem) (i : ℕ) : Decidable (IsHoused C i) :=
  inferInstanceAs (Decidable (∃ g ∈ C.groups, i ∈ g))

/-- Total connective count across all housed oformulas of `C`. -/
private def housedConnectives (C : Cirquent Gen Elem) : ℕ :=
  (List.range C.pool.length).foldr
    (fun i acc ↦ (if IsHoused C i then (C.pool[i]?.map Formula.numConnectives).getD 0 else 0) + acc)
    0

private theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ [l[i]'hi] ++ l.drop (i + 1) := by
  have h1 := (List.take_append_drop i l).symm
  rw [List.drop_eq_getElem_cons hi] at h1
  simp at h1 ⊢

private theorem foldr_add_range_succ (f : ℕ → ℕ) (n : ℕ) :
    (List.range (n + 1)).foldr (fun i acc ↦ f i + acc) 0 =
      (List.range n).foldr (fun i acc ↦ f i + acc) 0 + f n := by
  rw [List.range_succ, List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
  have hfold : ∀ (l : List ℕ) (c : ℕ),
      l.foldr (fun i acc ↦ f i + acc) c = l.foldr (fun i acc ↦ f i + acc) 0 + c := by
    intro l c
    induction l with
    | nil => simp
    | cons x xs ihx => simp only [List.foldr_cons, ihx]; omega
  exact hfold _ _

private theorem foldr_add_range_congr {n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < n, f i = g i) :
    (List.range n).foldr (fun i acc ↦ f i + acc) 0 =
      (List.range n).foldr (fun i acc ↦ g i + acc) 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [foldr_add_range_succ f m, foldr_add_range_succ g m,
        ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem foldr_add_range_shift (f g : ℕ → ℕ) (i n : ℕ) (hi : i < n)
    (hlt : ∀ k < i, g k = f k)
    (hgt : ∀ k, i < k → k < n → g (k + 1) = f k)
    (hmid : g i + g (i + 1) < f i) :
    (List.range (n + 1)).foldr (fun k acc ↦ g k + acc) 0 <
      (List.range n).foldr (fun k acc ↦ f k + acc) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - (i + 1), by omega⟩
  clear hi
  induction d with
  | zero =>
      rw [Nat.add_zero, foldr_add_range_succ g (i + 1), foldr_add_range_succ g i,
        foldr_add_range_succ f i]
      have heq := foldr_add_range_congr (n := i) hlt
      omega
  | succ d' ih =>
      have h1 : i + 1 + (d' + 1) + 1 = (i + 1 + d' + 1) + 1 := by omega
      have h2 : i + 1 + (d' + 1) = (i + 1 + d') + 1 := by omega
      rw [h1, h2, foldr_add_range_succ g, foldr_add_range_succ f]
      have ih' := ih (fun k h1' h2' ↦ hgt k h1' (by omega))
      have hstep := hgt (i + 1 + d') (by omega) (by omega)
      omega

/-- Stage 1: Reduce any binary tautology bottom-up via `(∨ ∧)` to an essentially literal
binary tautology. -/
private theorem provable_of_essentiallyLiteral_reduction [DecidableEq Gen]
    (hbase : ∀ B : Cirquent Gen Elem, B.IsBinary → B.IsTautology →
      (∀ i (hi : i < B.pool.length), IsHoused B i → (B.pool[i]'hi).IsLiteral) → Provable B)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary) (htaut : C.IsTautology) :
    Provable C := by
  classical
  suffices ∀ n (A : Cirquent Gen Elem), housedConnectives A = n →
      A.IsBinary → A.IsTautology → Provable A from this (housedConnectives C) C rfl hbin htaut
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hAn hAbin hAtaut
      by_cases hall : ∀ i (hi : i < A.pool.length), IsHoused A i → (A.pool[i]'hi).IsLiteral
      · exact hbase A hAbin hAtaut hall
      · push Not at hall
        rcases hall with ⟨i, hi, hh, hnonlit⟩
        let pre := A.pool.take i
        let post := A.pool.drop (i + 1)
        have hprelen : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
        have hAp : A.pool = pre ++ [A.pool[i]'hi] ++ post := list_split_at A.pool hi
        cases hF : A.pool[i]'hi with
        | top | bot | elemLit _ _ | genLit _ _ =>
            rw [hF] at hnonlit
            exact False.elim (hnonlit (by simp))
        | or E F =>
            rw [hF] at hAp
            let prem : Cirquent Gen Elem :=
              ⟨pre ++ [E, F] ++ post, A.groups.map (expandOrGroup pre.length), by
                intro g' hg' k hk
                rw [List.mem_map] at hg'
                rcases hg' with ⟨g, hg, rfl⟩
                have hlen : (pre ++ [E, F] ++ post).length = A.pool.length + 1 := by
                  rw [hAp]; simp; omega
                rw [hlen]
                simp only [expandOrGroup_eq, Finset.mem_union, Finset.mem_image] at hk
                rcases hk with ⟨j, hj, rfl⟩ | hk
                · exact shiftUp_lt (A.groups_subset g hg j hj)
                · split_ifs at hk with hin
                  · simp only [Finset.mem_singleton] at hk
                    subst hk
                    omega
                  · simp at hk⟩
            have hstep : OrIntroStep prem A :=
              (orIntroStep_iff prem A).mpr ⟨pre, post, E, F, hprelen.symm ▸ hh, hAp, rfl, rfl⟩
            have hprem_bin : prem.IsBinary := ((lemma_3.2.2.1 prem A hstep).1).mp hAbin
            have hprem_taut : prem.IsTautology := by
              rw [Cirquent.isTautology_iff] at hAtaut ⊢
              exact fun M ↦ (isTrue_orIntro_iff M hstep).mp (hAtaut M)
            have hmeas : housedConnectives prem < housedConnectives A := by
              have hlen_p : prem.pool.length = A.pool.length + 1 := by
                simp only [prem, hAp, List.length_append, List.length_cons, List.length_nil]
                omega
              unfold housedConnectives
              rw [hlen_p]
              apply foldr_add_range_shift _ _ i A.pool.length hi
              · intro k hki
                have hkA : k < A.pool.length := Nat.lt_trans hki hi
                have hkP : k < prem.pool.length := by omega
                have hget : prem.pool[k]'hkP = A.pool[k]'hkA := by
                  have := getElem_split_other pre post (.or E F) E F (hAp ▸ hkA) (by omega)
                  have hsh : shiftUp (pre.length + 1) k = k := by
                    rw [shiftUp_apply, hprelen]; split_ifs <;> omega
                  simpa [prem, hAp, hsh] using this
                have hhiff : IsHoused prem k ↔ IsHoused A k := by
                  simp only [isHoused_iff, prem, List.mem_map]
                  constructor
                  · rintro ⟨_, ⟨g, hg, rfl⟩, hk'⟩
                    simp only [expandOrGroup_eq, Finset.mem_union, Finset.mem_image] at hk'
                    rcases hk' with ⟨j, hj, heq⟩ | hk'
                    · have hjk : j = k := by
                        rw [shiftUp_apply, hprelen] at heq
                        split_ifs at heq <;> omega
                      exact ⟨g, hg, hjk ▸ hj⟩
                    · split_ifs at hk'
                      · simp only [Finset.mem_singleton] at hk'; omega
                      · simp at hk'
                  · rintro ⟨g, hg, hk'⟩
                    refine ⟨expandOrGroup pre.length g, ⟨g, hg, rfl⟩, ?_⟩
                    simp only [expandOrGroup_eq, Finset.mem_union, Finset.mem_image]
                    exact Or.inl ⟨k, hk', by rw [shiftUp_apply, hprelen]; split_ifs <;> omega⟩
                simp only [List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkA,
                  Option.map_some, Option.getD_some, hget, hhiff]
              · intro k hki hkA
                have hkP : k + 1 < prem.pool.length := by omega
                have hget : prem.pool[k + 1]'hkP = A.pool[k]'hkA := by
                  have := getElem_split_other pre post (.or E F) E F (hAp ▸ hkA) (by omega)
                  have hsh : shiftUp (pre.length + 1) k = k + 1 := by
                    rw [shiftUp_apply, hprelen]; split_ifs <;> omega
                  simpa [prem, hAp, hsh] using this
                have hhiff : IsHoused prem (k + 1) ↔ IsHoused A k := by
                  simp only [isHoused_iff, prem, List.mem_map]
                  constructor
                  · rintro ⟨_, ⟨g, hg, rfl⟩, hk'⟩
                    simp only [expandOrGroup_eq, Finset.mem_union, Finset.mem_image] at hk'
                    rcases hk' with ⟨j, hj, heq⟩ | hk'
                    · have hjk : j = k := by
                        rw [shiftUp_apply, hprelen] at heq
                        split_ifs at heq <;> omega
                      exact ⟨g, hg, hjk ▸ hj⟩
                    · split_ifs at hk'
                      · simp only [Finset.mem_singleton] at hk'; omega
                      · simp at hk'
                  · rintro ⟨g, hg, hk'⟩
                    refine ⟨expandOrGroup pre.length g, ⟨g, hg, rfl⟩, ?_⟩
                    simp only [expandOrGroup_eq, Finset.mem_union, Finset.mem_image]
                    exact Or.inl ⟨k, hk', by rw [shiftUp_apply, hprelen]; split_ifs <;> omega⟩
                simp only [List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkA,
                  Option.map_some, Option.getD_some, hget, hhiff]
              · have hiP : i < prem.pool.length := by omega
                have hiP1 : i + 1 < prem.pool.length := by omega
                have hE : prem.pool[i]'hiP = E := by simp [prem, ← hprelen]
                have hF' : prem.pool[i + 1]'hiP1 = F := by simp [prem, ← hprelen]
                simp only [hh, ↓reduceIte, List.getElem?_eq_getElem hi,
                  List.getElem?_eq_getElem hiP, List.getElem?_eq_getElem hiP1,
                  Option.map_some, Option.getD_some, hF, hE, hF', Formula.numConnectives_or]
                split_ifs <;> omega
            exact Provable.or_intro hstep
              (ih (housedConnectives prem) (hAn ▸ hmeas) prem rfl hprem_bin hprem_taut)
        | and E F =>
            rw [hF] at hAp
            let prem : Cirquent Gen Elem :=
              ⟨pre ++ [E, F] ++ post, A.groups.flatMap (expandAndGroup pre.length), by
                intro g' hg' k hk
                rw [List.mem_flatMap] at hg'
                rcases hg' with ⟨g, hg, hg'⟩
                have hlen : (pre ++ [E, F] ++ post).length = A.pool.length + 1 := by
                  rw [hAp]; simp; omega
                rw [hlen]
                simp only [expandAndGroup_eq] at hg'
                split_ifs at hg' with hin
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
                  rcases hg' with rfl | rfl
                  · rw [Finset.mem_image] at hk
                    rcases hk with ⟨j, hj, rfl⟩
                    exact shiftUp_lt (A.groups_subset g hg j hj)
                  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
                      Finset.mem_singleton] at hk
                    rcases hk with ⟨j, ⟨_, hj⟩, rfl⟩ | rfl
                    · exact shiftUp_lt (A.groups_subset g hg j hj)
                    · omega
                · simp only [List.mem_singleton] at hg'
                  subst hg'
                  rw [Finset.mem_image] at hk
                  rcases hk with ⟨j, hj, rfl⟩
                  exact shiftUp_lt (A.groups_subset g hg j hj)⟩
            have hstep : AndIntroStep prem A :=
              (andIntroStep_iff prem A).mpr ⟨pre, post, E, F, hprelen.symm ▸ hh, hAp, rfl, rfl⟩
            have hprem_bin : prem.IsBinary := ((lemma_3.2.2.2.1 prem A hstep).1).mp hAbin
            have hprem_taut : prem.IsTautology := by
              rw [Cirquent.isTautology_iff] at hAtaut ⊢
              exact fun M ↦ (isTrue_andIntro_iff M hstep).mp (hAtaut M)
            have hmeas : housedConnectives prem < housedConnectives A := by
              have hlen_p : prem.pool.length = A.pool.length + 1 := by
                simp only [prem, hAp, List.length_append, List.length_cons, List.length_nil]
                omega
              unfold housedConnectives
              rw [hlen_p]
              apply foldr_add_range_shift _ _ i A.pool.length hi
              · intro k hki
                have hkA : k < A.pool.length := Nat.lt_trans hki hi
                have hkP : k < prem.pool.length := by omega
                have hget : prem.pool[k]'hkP = A.pool[k]'hkA := by
                  have := getElem_split_other pre post (.and E F) E F (hAp ▸ hkA) (by omega)
                  have hsh : shiftUp (pre.length + 1) k = k := by
                    rw [shiftUp_apply, hprelen]; split_ifs <;> omega
                  simpa [prem, hAp, hsh] using this
                have hhiff : IsHoused prem k ↔ IsHoused A k := by
                  simp only [isHoused_iff, prem, List.mem_flatMap]
                  constructor
                  · rintro ⟨g', ⟨g, hg, hg'⟩, hk'⟩
                    simp only [expandAndGroup_eq] at hg'
                    split_ifs at hg' with hin
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
                      rcases hg' with rfl | rfl
                      · rw [Finset.mem_image] at hk'
                        rcases hk' with ⟨j, hj, heq⟩
                        have hjk : j = k := by
                          rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                        exact ⟨g, hg, hjk ▸ hj⟩
                      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
                          Finset.mem_singleton] at hk'
                        rcases hk' with ⟨j, ⟨_, hj⟩, heq⟩ | heq
                        · have hjk : j = k := by
                            rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                          exact ⟨g, hg, hjk ▸ hj⟩
                        · omega
                    · simp only [List.mem_singleton] at hg'
                      subst hg'
                      rw [Finset.mem_image] at hk'
                      rcases hk' with ⟨j, hj, heq⟩
                      have hjk : j = k := by
                        rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                      exact ⟨g, hg, hjk ▸ hj⟩
                  · rintro ⟨g, hg, hk'⟩
                    refine ⟨g.image (shiftUp (pre.length + 1)), ⟨g, hg, ?_⟩, ?_⟩
                    · simp only [expandAndGroup_eq]; split_ifs <;> simp
                    · exact Finset.mem_image.mpr
                        ⟨k, hk', by rw [shiftUp_apply, hprelen]; split_ifs <;> omega⟩
                simp only [List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkA,
                  Option.map_some, Option.getD_some, hget, hhiff]
              · intro k hki hkA
                have hkP : k + 1 < prem.pool.length := by omega
                have hget : prem.pool[k + 1]'hkP = A.pool[k]'hkA := by
                  have := getElem_split_other pre post (.and E F) E F (hAp ▸ hkA) (by omega)
                  have hsh : shiftUp (pre.length + 1) k = k + 1 := by
                    rw [shiftUp_apply, hprelen]; split_ifs <;> omega
                  simpa [prem, hAp, hsh] using this
                have hhiff : IsHoused prem (k + 1) ↔ IsHoused A k := by
                  simp only [isHoused_iff, prem, List.mem_flatMap]
                  constructor
                  · rintro ⟨g', ⟨g, hg, hg'⟩, hk'⟩
                    simp only [expandAndGroup_eq] at hg'
                    split_ifs at hg' with hin
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
                      rcases hg' with rfl | rfl
                      · rw [Finset.mem_image] at hk'
                        rcases hk' with ⟨j, hj, heq⟩
                        have hjk : j = k := by
                          rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                        exact ⟨g, hg, hjk ▸ hj⟩
                      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase,
                          Finset.mem_singleton] at hk'
                        rcases hk' with ⟨j, ⟨_, hj⟩, heq⟩ | heq
                        · have hjk : j = k := by
                            rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                          exact ⟨g, hg, hjk ▸ hj⟩
                        · omega
                    · simp only [List.mem_singleton] at hg'
                      subst hg'
                      rw [Finset.mem_image] at hk'
                      rcases hk' with ⟨j, hj, heq⟩
                      have hjk : j = k := by
                        rw [shiftUp_apply, hprelen] at heq; split_ifs at heq <;> omega
                      exact ⟨g, hg, hjk ▸ hj⟩
                  · rintro ⟨g, hg, hk'⟩
                    refine ⟨g.image (shiftUp (pre.length + 1)), ⟨g, hg, ?_⟩, ?_⟩
                    · simp only [expandAndGroup_eq]; split_ifs <;> simp
                    · exact Finset.mem_image.mpr
                        ⟨k, hk', by rw [shiftUp_apply, hprelen]; split_ifs <;> omega⟩
                simp only [List.getElem?_eq_getElem hkP, List.getElem?_eq_getElem hkA,
                  Option.map_some, Option.getD_some, hget, hhiff]
              · have hiP : i < prem.pool.length := by omega
                have hiP1 : i + 1 < prem.pool.length := by omega
                have hE : prem.pool[i]'hiP = E := by simp [prem, ← hprelen]
                have hF' : prem.pool[i + 1]'hiP1 = F := by simp [prem, ← hprelen]
                simp only [hh, ↓reduceIte, List.getElem?_eq_getElem hi,
                  List.getElem?_eq_getElem hiP, List.getElem?_eq_getElem hiP1,
                  Option.map_some, Option.getD_some, hF, hE, hF', Formula.numConnectives_and]
                split_ifs <;> omega
            exact Provable.and_intro hstep
              (ih (housedConnectives prem) (hAn ▸ hmeas) prem rfl hprem_bin hprem_taut)

private theorem exists_minLitGroup_subset {C : Cirquent Gen Elem} {g : Finset ℕ}
    (hlit : ∀ i (hi : i < C.pool.length), i ∈ g → (C.pool[i]'hi).IsLiteral)
    (htaut : ∀ M : Model Gen Elem, C.GroupTrue M g) :
    ∃ g₀ ⊆ g, IsMinLitGroup C g₀ := by
  classical
  by_contra hno
  push Not at hno
  let M : Model Gen Elem :=
    { gen := fun P ↦ decide (∃ i ∈ g, ∃ hi : i < C.pool.length, C.pool[i]'hi = .genLit false P)
      elem := fun p ↦ decide (∃ i ∈ g, ∃ hi : i < C.pool.length, C.pool[i]'hi = .elemLit false p) }
  rcases (Cirquent.groupTrue_iff M C g).mp (htaut M) with ⟨i, hi_mem, hi_lt, heval⟩
  have hli := hlit i hi_lt hi_mem
  cases hFi : C.pool[i]'hi_lt with
  | top =>
      exact hno {i} (Finset.singleton_subset_iff.mpr hi_mem) (Or.inl ⟨i, hi_lt, rfl, hFi⟩)
  | bot =>
      rw [hFi, Formula.eval_bot] at heval
      cases heval
  | elemLit b p =>
      cases b
      · rw [hFi, Formula.eval_elemLit_false, Bool.not_eq_true'] at heval
        have htrue : M.elem p = true := decide_eq_true ⟨i, hi_mem, hi_lt, hFi⟩
        rw [htrue] at heval
        cases heval
      · rw [hFi, Formula.eval_elemLit_true] at heval
        have hex : ∃ j ∈ g, ∃ hj : j < C.pool.length, C.pool[j]'hj = .elemLit false p :=
          of_decide_eq_true heval
        rcases hex with ⟨j, hj_mem, hj_lt, hFj⟩
        have hne : i ≠ j := by
          intro heq
          subst heq
          rw [hFi] at hFj
          cases hFj
        refine hno {i, j} (by intro k hk; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption) ?_
        exact Or.inr ⟨i, j, hne, hi_lt, hj_lt, rfl, by rw [hFi]; simp, by rw [hFi, hFj]; simp⟩
  | genLit b P =>
      cases b
      · rw [hFi, Formula.eval_genLit_false, Bool.not_eq_true'] at heval
        have htrue : M.gen P = true := decide_eq_true ⟨i, hi_mem, hi_lt, hFi⟩
        rw [htrue] at heval
        cases heval
      · rw [hFi, Formula.eval_genLit_true] at heval
        have hex : ∃ j ∈ g, ∃ hj : j < C.pool.length, C.pool[j]'hj = .genLit false P :=
          of_decide_eq_true heval
        rcases hex with ⟨j, hj_mem, hj_lt, hFj⟩
        have hne : i ≠ j := by
          intro heq
          subst heq
          rw [hFi] at hFj
          cases hFj
        refine hno {i, j} (by intro k hk; simp only [Finset.mem_insert,
          Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption) ?_
        exact Or.inr ⟨i, j, hne, hi_lt, hj_lt, rfl, by rw [hFi]; simp, by rw [hFi, hFj]; simp⟩
  | and F G => rw [hFi] at hli; exact Formula.not_isLiteral_and F G hli
  | or F G => rw [hFi] at hli; exact Formula.not_isLiteral_or F G hli

/-- Stage 2a: Shrink every group of an essentially literal tautology via ogroup weakening so
that every group satisfies `IsMinLitGroup`. -/
private theorem provable_of_minLitGroups_reduction [DecidableEq Gen]
    (hbase : ∀ B : Cirquent Gen Elem, B.IsBinary →
      (∀ g ∈ B.groups, IsMinLitGroup B g) → Provable B)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary) (htaut : C.IsTautology)
    (hlit : ∀ i (hi : i < C.pool.length), IsHoused C i → (C.pool[i]'hi).IsLiteral) :
    Provable C := by
  classical
  have hex : ∀ g ∈ C.groups, ∃ g₀ ⊆ g, IsMinLitGroup C g₀ := by
    intro g hg
    exact exists_minLitGroup_subset
      (fun i hi hmem ↦ hlit i hi ⟨g, hg, hmem⟩)
      (fun M ↦ (Cirquent.isTrue_iff M C).mp ((Cirquent.isTautology_iff C).mp htaut M) g hg)
  let totalCard (A : Cirquent Gen Elem) : ℕ := (A.groups.map Finset.card).sum
  suffices ∀ n (A : Cirquent Gen Elem), totalCard A = n → A.IsBinary →
      (∀ g ∈ A.groups, ∃ g₀ ⊆ g, IsMinLitGroup A g₀) → Provable A from
    this (totalCard C) C rfl hbin hex
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hAn hAbin hAex
      by_cases hall : ∀ g ∈ A.groups, IsMinLitGroup A g
      · exact hbase A hAbin hall
      · push Not at hall
        rcases hall with ⟨g, hg, hnotmin⟩
        obtain ⟨g₀, hsub, hmin⟩ := hAex g hg
        have hssub : g₀ ⊂ g :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnotmin (h ▸ hmin)⟩
        obtain ⟨k, hkg, hk0⟩ := Finset.exists_of_ssubset hssub
        obtain ⟨pre, post, hAg⟩ := List.append_of_mem hg
        let g' := g.erase k
        let A' : Cirquent Gen Elem :=
          ⟨A.pool, pre ++ [g'] ++ post, by
            intro g₁ hg₁ i hi
            simp only [List.mem_append, List.mem_singleton] at hg₁
            rcases hg₁ with (hg₁ | rfl) | hg₁
            · exact A.groups_subset g₁ (by rw [hAg]; simp [hg₁]) i hi
            · exact A.groups_subset g hg i (Finset.mem_of_mem_erase hi)
            · exact A.groups_subset g₁ (by rw [hAg]; simp [hg₁]) i hi⟩
        have hstep : WeakeningStep A' A :=
          (weakeningStep_iff A' A).mpr (Or.inl ((groupWeakeningStep_iff A' A).mpr
            ⟨rfl, pre, post, g', k, A.groups_subset g hg k hkg, Finset.notMem_erase k g, rfl, by
              simpa [g', Finset.insert_erase hkg] using hAg⟩))
        have hA'bin : A'.IsBinary := (lemma_4 hstep).1 hAbin
        have hA'ex : ∀ g₁ ∈ A'.groups, ∃ g₂ ⊆ g₁, IsMinLitGroup A' g₂ := by
          intro g₁ hg₁
          simp only [A', List.mem_append, List.mem_singleton] at hg₁
          rcases hg₁ with (hg₁ | rfl) | hg₁
          · exact hAex g₁ (by rw [hAg]; simp [hg₁])
          · refine ⟨g₀, ?_, hmin⟩
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hk0 (heq ▸ hx), hsub hx⟩
          · exact hAex g₁ (by rw [hAg]; simp [hg₁])
        have hlt : totalCard A' < totalCard A := by
          have hcard : g'.card < g.card := Finset.card_erase_lt_of_mem hkg
          simp only [totalCard, A', hAg, List.map_append, List.map_cons, List.map_nil,
            List.sum_append, List.sum_cons, List.sum_nil]
          omega
        exact Provable.weakening hstep (ih (totalCard A') (hAn ▸ hlt) A' rfl hA'bin hA'ex)

/-- Stage 2b: Delete all homeless oformulas via pool weakening bottom-up. -/
private theorem provable_of_noHomeless_reduction [DecidableEq Gen]
    (hbase : ∀ B : Cirquent Gen Elem, B.IsBinary →
      (∀ g ∈ B.groups, IsMinLitGroup B g) →
      (∀ i < B.pool.length, IsHoused B i) → Provable B)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary)
    (hmin : ∀ g ∈ C.groups, IsMinLitGroup C g) : Provable C := by
  classical
  suffices ∀ n (A : Cirquent Gen Elem), A.pool.length = n → A.IsBinary →
      (∀ g ∈ A.groups, IsMinLitGroup A g) → Provable A from
    this C.pool.length C rfl hbin hmin
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hAn hAbin hAmin
      by_cases hall : ∀ i < A.pool.length, IsHoused A i
      · exact hbase A hAbin hAmin hall
      · push Not at hall
        rcases hall with ⟨i, hi, hnh⟩
        let Fi := A.pool[i]'hi
        let pre := A.pool.take i
        let post := A.pool.drop (i + 1)
        have hprelen : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
        have hAp : A.pool = pre ++ [Fi] ++ post := list_split_at A.pool hi
        let unshift (k : ℕ) : ℕ := if k < i then k else k - 1
        have hsh_un : ∀ k, k ≠ i → shiftUp pre.length (unshift k) = k := by
          intro k hne
          rw [shiftUp_apply, hprelen]
          simp only [unshift]
          split_ifs <;> omega
        have hun_lt : ∀ k < A.pool.length, k ≠ i → unshift k < (pre ++ post).length := by
          intro k hk hne
          have hlen : (pre ++ post).length + 1 = A.pool.length := by rw [hAp]; simp; omega
          simp only [unshift]
          split_ifs <;> omega
        let A' : Cirquent Gen Elem :=
          ⟨pre ++ post, A.groups.map (Finset.image unshift), by
            intro g' hg' k hk
            rw [List.mem_map] at hg'
            rcases hg' with ⟨g, hg, rfl⟩
            rw [Finset.mem_image] at hk
            rcases hk with ⟨j, hj, rfl⟩
            have hne : j ≠ i := fun heq ↦ hnh ⟨g, hg, heq ▸ hj⟩
            exact hun_lt j (A.groups_subset g hg j hj) hne⟩
        have hstep : WeakeningStep A' A := by
          rw [weakeningStep_iff]
          right
          rw [poolWeakeningStep_iff]
          refine ⟨pre, post, Fi, rfl, hAp, ?_⟩
          simp only [A', List.map_map]
          symm
          simpa using List.map_congr_left (l := A.groups) (g := id) fun g hg ↦ by
            ext k
            simp only [Function.comp_apply, id_eq, Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
              have hne : j ≠ i := fun heq ↦ hnh ⟨g, hg, heq ▸ hj⟩
              rwa [hsh_un j hne]
            · intro hkg
              have hne : k ≠ i := fun heq ↦ hnh ⟨g, hg, heq ▸ hkg⟩
              exact ⟨unshift k, ⟨k, hkg, rfl⟩, hsh_un k hne⟩
        have hA'bin : A'.IsBinary := (lemma_4 hstep).1 hAbin
        have hgetA' : ∀ j (hj : j < A.pool.length) (hne : j ≠ i),
            A'.pool[unshift j]'(hun_lt j hj hne) = A.pool[j]'hj := by
          intro j hj hne
          have h1 := getElem_shiftUp pre post Fi (hun_lt j hj hne)
          have h2 : shiftUp pre.length (unshift j) = j := hsh_un j hne
          simpa [A', hAp, h2] using h1.symm
        have hA'min : ∀ g' ∈ A'.groups, IsMinLitGroup A' g' := by
          intro g' hg'
          simp only [A', List.mem_map] at hg'
          rcases hg' with ⟨g, hg, rfl⟩
          rcases hAmin g hg with ⟨j, hj, rfl, htop⟩ | ⟨j₁, j₂, hne12, hj₁, hj₂, rfl, hnl, hneg⟩
          · have hne : j ≠ i := fun heq ↦ hnh ⟨{j}, hg, by simp [heq]⟩
            left
            refine ⟨unshift j, hun_lt j hj hne, by simp, ?_⟩
            rw [hgetA' j hj hne, htop]
          · have hne1 : j₁ ≠ i := fun heq ↦ hnh ⟨{j₁, j₂}, hg, by simp [heq]⟩
            have hne2 : j₂ ≠ i := fun heq ↦ hnh ⟨{j₁, j₂}, hg, by simp [heq]⟩
            have hun_ne : unshift j₁ ≠ unshift j₂ := by
              simp only [unshift]; split_ifs <;> omega
            right
            refine ⟨unshift j₁, unshift j₂, hun_ne, hun_lt j₁ hj₁ hne1, hun_lt j₂ hj₂ hne2,
              by simp, ?_, ?_⟩
            · rw [hgetA' j₁ hj₁ hne1]; exact hnl
            · rw [hgetA' j₁ hj₁ hne1, hgetA' j₂ hj₂ hne2]; exact hneg
        have hlt : A'.pool.length < A.pool.length := by
          have hlen : A.pool.length = (pre ++ [Fi] ++ post).length := congrArg List.length hAp
          simp only [A', hlen, List.length_append, List.length_cons, List.length_nil]
          omega
        exact Provable.weakening hstep (ih A'.pool.length (hAn ▸ hlt) A' rfl hA'bin hA'min)

/-- Total sharing excess `(groupCount C i - 1)` over all elementary oformulas of `C`. -/
private noncomputable def elemSharingExcess (C : Cirquent Gen Elem) : ℕ := by
  classical
  exact (List.range C.pool.length).foldr
    (fun i acc ↦
      (if ∃ hi : i < C.pool.length, (C.pool[i]'hi).IsElementary then groupCount C i - 1 else 0) +
        acc)
    0

/-- Stage 3: Separate all shared elementary oformulas via contraction bottom-up. -/
private theorem provable_of_unsharedElem_reduction [DecidableEq Gen]
    (hbase : ∀ B : Cirquent Gen Elem, B.IsBinary →
      (∀ g ∈ B.groups, IsMinLitGroup B g) →
      (∀ i < B.pool.length, IsHoused B i) →
      (∀ i (hi : i < B.pool.length), (B.pool[i]'hi).IsElementary → groupCount B i ≤ 1) →
      Provable B)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary)
    (hmin : ∀ g ∈ C.groups, IsMinLitGroup C g)
    (hhoused : ∀ i < C.pool.length, IsHoused C i) : Provable C := by
  classical
  suffices ∀ n (A : Cirquent Gen Elem), elemSharingExcess A = n → A.IsBinary →
      (∀ g ∈ A.groups, IsMinLitGroup A g) →
      (∀ i < A.pool.length, IsHoused A i) → Provable A from
    this (elemSharingExcess C) C rfl hbin hmin hhoused
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hAn hAbin hAmin hAhoused
      by_cases hall : ∀ i (hi : i < A.pool.length),
          (A.pool[i]'hi).IsElementary → groupCount A i ≤ 1
      · exact hbase A hAbin hAmin hAhoused hall
      · push Not at hall
        rcases hall with ⟨i, hi, hElem, hgt1⟩
        let F := A.pool[i]'hi
        let pre := A.pool.take i
        let post := A.pool.drop (i + 1)
        have hprelen : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
        have hAp : A.pool = pre ++ [F] ++ post := list_split_at A.pool hi
        have hex_mem : ∃ g ∈ A.groups, i ∈ g := hAhoused i hi
        have hsplit : ∃ gpre g₀ gpost, A.groups = gpre ++ [g₀] ++ gpost ∧
            (∀ g ∈ gpre, i ∉ g) ∧ i ∈ g₀ := by
          suffices ∀ gs : List (Finset ℕ), (∃ g ∈ gs, i ∈ g) →
              ∃ gpre g₀ gpost, gs = gpre ++ [g₀] ++ gpost ∧ (∀ g ∈ gpre, i ∉ g) ∧ i ∈ g₀ from
            this A.groups hex_mem
          intro gs hgs
          induction gs with
          | nil =>
              rcases hgs with ⟨_, hmem, _⟩
              cases hmem
          | cons g rest ihr =>
              by_cases hig : i ∈ g
              · exact ⟨[], g, rest, rfl, by simp, hig⟩
              · rcases hgs with ⟨g', hg', hig'⟩
                simp only [List.mem_cons] at hg'
                rcases hg' with rfl | hg'
                · exact False.elim (hig hig')
                · obtain ⟨gp, g₀, gpo, hrest, hnot, hg0⟩ := ihr ⟨g', hg', hig'⟩
                  refine ⟨g :: gp, g₀, gpo, by simp [hrest], ?_, hg0⟩
                  intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact hig
                  · exact hnot x hx
        rcases hsplit with ⟨gpre, g₀, gpost, hAg, hnotpre, hig0⟩
        have hcnt_post : 0 < gpost.countP (fun g ↦ decide (i ∈ g)) := by
          have h0 : gpre.countP (fun g ↦ decide (i ∈ g)) = 0 := by
            rw [List.countP_eq_zero]
            intro g hg
            simp [hnotpre g hg]
          have htot : groupCount A i =
              gpre.countP (fun g ↦ decide (i ∈ g)) + 1 +
              gpost.countP (fun g ↦ decide (i ∈ g)) := by
            simp only [groupCount_eq, hAg, List.countP_append, List.countP_cons, List.countP_nil,
              hig0, decide_true, ↓reduceIte]
          omega
        let A' : Cirquent Gen Elem :=
          ⟨pre ++ [F, F] ++ post,
            gpre.map (Finset.image (shiftUp (i + 1))) ++
              [g₀.image (shiftUp (i + 1))] ++
              gpost.map (Finset.image (shiftUp i)),
            by
              intro g' hg' k hk
              have hlen : (pre ++ [F, F] ++ post).length = A.pool.length + 1 := by
                rw [hAp]; simp; omega
              rw [hlen]
              simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg'
              rcases hg' with (⟨g, hg, rfl⟩ | rfl) | ⟨g, hg, rfl⟩
              · rw [Finset.mem_image] at hk; rcases hk with ⟨j, hj, rfl⟩
                exact shiftUp_lt (A.groups_subset g (by rw [hAg]; simp [hg]) j hj)
              · rw [Finset.mem_image] at hk; rcases hk with ⟨j, hj, rfl⟩
                exact shiftUp_lt (A.groups_subset g₀ (by rw [hAg]; simp) j hj)
              · rw [Finset.mem_image] at hk; rcases hk with ⟨j, hj, rfl⟩
                exact shiftUp_lt (A.groups_subset g (by rw [hAg]; simp [hg]) j hj)⟩
        have hmerge_sh1 : ∀ g : Finset ℕ,
            (g.image (shiftUp (i + 1))).image (mergeDown i) = g := by
          intro g
          rw [Finset.image_image]
          have hcomp : mergeDown i ∘ shiftUp (i + 1) = id := funext (mergeDown_shiftUp i)
          simp [hcomp]
        have hmerge_sh0 : ∀ g : Finset ℕ,
            (g.image (shiftUp i)).image (mergeDown i) = g := by
          intro g
          rw [Finset.image_image]
          have hcomp : mergeDown i ∘ shiftUp i = id := by
            funext k
            simp only [Function.comp_apply, id_eq, mergeDown_apply, shiftUp_apply]
            split_ifs <;> omega
          simp [hcomp]
        have hstep : ContractionStep A' A := by
          rw [contractionStep_iff]
          refine ⟨pre, post, F, hElem, rfl, hAp, ?_⟩
          rw [hprelen]
          simp only [A', hAg, List.map_append, List.map_cons, List.map_nil, List.map_map]
          congr 1
          · congr 1
            · symm
              simpa [Function.comp_def] using
                List.map_congr_left (l := gpre) (g := id) fun g _ ↦ hmerge_sh1 g
            · simp [hmerge_sh1]
          · symm
            simpa [Function.comp_def] using
              List.map_congr_left (l := gpost) (g := id) fun g _ ↦ hmerge_sh0 g
        have hA'bin : A'.IsBinary := ((lemma_6 hstep).1).mp hAbin
        have hlenA' : A'.pool.length = A.pool.length + 1 := by
          simp only [A', hAp, List.length_append, List.length_cons, List.length_nil]; omega
        have hget_sh1 : ∀ j (hj : j < A.pool.length),
            A'.pool[shiftUp (i + 1) j]'(hlenA' ▸ shiftUp_lt hj) = A.pool[j]'hj := by
          intro j hj
          have hlt' : shiftUp (i + 1) j < (pre ++ [F, F] ++ post).length :=
            hlenA' ▸ shiftUp_lt hj
          have hm := getElem_mergeDown pre post F hlt'
          have hms : mergeDown pre.length (shiftUp (i + 1) j) = j := by
            rw [hprelen]; exact mergeDown_shiftUp i j
          simpa [A', hAp, hms] using hm.symm
        have hget_sh0 : ∀ j (hj : j < A.pool.length),
            A'.pool[shiftUp i j]'(hlenA' ▸ shiftUp_lt hj) = A.pool[j]'hj := by
          intro j hj
          have hlt' : shiftUp i j < (pre ++ [F, F] ++ post).length :=
            hlenA' ▸ shiftUp_lt hj
          have hm := getElem_mergeDown pre post F hlt'
          have hms : mergeDown pre.length (shiftUp i j) = j := by
            rw [hprelen, mergeDown_apply, shiftUp_apply]; split_ifs <;> omega
          simpa [A', hAp, hms] using hm.symm
        have hA'min : ∀ g' ∈ A'.groups, IsMinLitGroup A' g' := by
          intro g' hg'
          simp only [A', List.mem_append, List.mem_map, List.mem_singleton] at hg'
          rcases hg' with (⟨g, hg, rfl⟩ | rfl) | ⟨g, hg, rfl⟩
          · rcases hAmin g (by rw [hAg]; simp [hg]) with
                ⟨j, hj, rfl, htop⟩ | ⟨j₁, j₂, hne, hj₁, hj₂, rfl, hnl, hneg⟩
            · left; exact ⟨shiftUp (i + 1) j, hlenA' ▸ shiftUp_lt hj, by simp,
                by rw [hget_sh1 j hj, htop]⟩
            · right; refine ⟨shiftUp (i + 1) j₁, shiftUp (i + 1) j₂,
                fun h ↦ hne (shiftUp_injective (i + 1) h),
                hlenA' ▸ shiftUp_lt hj₁, hlenA' ▸ shiftUp_lt hj₂, by simp, ?_, ?_⟩
              · rw [hget_sh1 j₁ hj₁]; exact hnl
              · rw [hget_sh1 j₁ hj₁, hget_sh1 j₂ hj₂]; exact hneg
          · rcases hAmin g₀ (by rw [hAg]; simp) with
                ⟨j, hj, rfl, htop⟩ | ⟨j₁, j₂, hne, hj₁, hj₂, rfl, hnl, hneg⟩
            · left; exact ⟨shiftUp (i + 1) j, hlenA' ▸ shiftUp_lt hj, by simp,
                by rw [hget_sh1 j hj, htop]⟩
            · right; refine ⟨shiftUp (i + 1) j₁, shiftUp (i + 1) j₂,
                fun h ↦ hne (shiftUp_injective (i + 1) h),
                hlenA' ▸ shiftUp_lt hj₁, hlenA' ▸ shiftUp_lt hj₂, by simp, ?_, ?_⟩
              · rw [hget_sh1 j₁ hj₁]; exact hnl
              · rw [hget_sh1 j₁ hj₁, hget_sh1 j₂ hj₂]; exact hneg
          · rcases hAmin g (by rw [hAg]; simp [hg]) with
                ⟨j, hj, rfl, htop⟩ | ⟨j₁, j₂, hne, hj₁, hj₂, rfl, hnl, hneg⟩
            · left; exact ⟨shiftUp i j, hlenA' ▸ shiftUp_lt hj, by simp,
                by rw [hget_sh0 j hj, htop]⟩
            · right; refine ⟨shiftUp i j₁, shiftUp i j₂,
                fun h ↦ hne (shiftUp_injective i h),
                hlenA' ▸ shiftUp_lt hj₁, hlenA' ▸ shiftUp_lt hj₂, by simp, ?_, ?_⟩
              · rw [hget_sh0 j₁ hj₁]; exact hnl
              · rw [hget_sh0 j₁ hj₁, hget_sh0 j₂ hj₂]; exact hneg
        have hgc_lt : ∀ k < i, groupCount A' k = groupCount A k := by
          intro k hki
          have hmem1 : ∀ g : Finset ℕ, k ∈ g.image (shiftUp (i + 1)) ↔ k ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hjk : j = k := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hjk ▸ hj
            · intro hk; exact ⟨k, hk, by rw [shiftUp_apply]; split_ifs <;> omega⟩
          have hmem0 : ∀ g : Finset ℕ, k ∈ g.image (shiftUp i) ↔ k ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hjk : j = k := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hjk ▸ hj
            · intro hk; exact ⟨k, hk, by simp [shiftUp_apply, hki]⟩
          simp only [groupCount_eq, A', hAg, List.countP_append, List.countP_map, List.countP_cons,
            List.countP_nil, Function.comp_def, hmem1, hmem0]
        have hgc_gt : ∀ k, i < k → groupCount A' (k + 1) = groupCount A k := by
          intro k hki
          have hmem1 : ∀ g : Finset ℕ, k + 1 ∈ g.image (shiftUp (i + 1)) ↔ k ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hjk : j = k := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hjk ▸ hj
            · intro hk; exact ⟨k, hk, by rw [shiftUp_apply]; split_ifs <;> omega⟩
          have hmem0 : ∀ g : Finset ℕ, k + 1 ∈ g.image (shiftUp i) ↔ k ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hjk : j = k := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hjk ▸ hj
            · intro hk; exact ⟨k, hk, by rw [shiftUp_apply]; split_ifs <;> omega⟩
          simp only [groupCount_eq, A', hAg, List.countP_append, List.countP_map, List.countP_cons,
            List.countP_nil, Function.comp_def, hmem1, hmem0]
        have hgc_i : groupCount A' i = 1 := by
          have hmem1 : ∀ g : Finset ℕ, i ∈ g.image (shiftUp (i + 1)) ↔ i ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hji : j = i := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hji ▸ hj
            · intro h; exact ⟨i, h, by rw [shiftUp_apply]; split_ifs <;> omega⟩
          have hmem0 : ∀ g : Finset ℕ, i ∉ g.image (shiftUp i) := by
            intro g h; rw [Finset.mem_image] at h; rcases h with ⟨j, _, heq⟩
            exact shiftUp_ne i j heq
          have h0 : gpre.countP (fun g ↦ decide (i ∈ g)) = 0 := by
            rw [List.countP_eq_zero]; intro g hg; simp [hnotpre g hg]
          have h0' : (gpost.map (Finset.image (shiftUp i))).countP
              (fun g ↦ decide (i ∈ g)) = 0 := by
            rw [List.countP_eq_zero]; intro g' hg'
            rw [List.mem_map] at hg'; rcases hg' with ⟨g, _, rfl⟩
            simp [hmem0 g]
          simp only [groupCount_eq, A', List.countP_append, h0', List.countP_map, List.countP_cons,
            List.countP_nil, Function.comp_def, hmem1, h0, hig0, decide_true, ↓reduceIte]
        have hgc_i1 : groupCount A' (i + 1) = groupCount A i - 1 := by
          have hmem1 : ∀ g : Finset ℕ, i + 1 ∉ g.image (shiftUp (i + 1)) := by
            intro g h; rw [Finset.mem_image] at h; rcases h with ⟨j, _, heq⟩
            exact shiftUp_ne (i + 1) j heq
          have hmem0 : ∀ g : Finset ℕ, i + 1 ∈ g.image (shiftUp i) ↔ i ∈ g := by
            intro g; simp only [Finset.mem_image]
            constructor
            · rintro ⟨j, hj, heq⟩
              have hji : j = i := by rw [shiftUp_apply] at heq; split_ifs at heq <;> omega
              exact hji ▸ hj
            · intro h; exact ⟨i, h, by rw [shiftUp_apply]; split_ifs <;> omega⟩
          have h0 : gpre.countP (fun g ↦ decide (i ∈ g)) = 0 := by
            rw [List.countP_eq_zero]; intro g hg; simp [hnotpre g hg]
          have h0pre : (gpre.map (Finset.image (shiftUp (i + 1)))).countP
              (fun g ↦ decide (i + 1 ∈ g)) = 0 := by
            rw [List.countP_eq_zero]; intro g' hg'
            rw [List.mem_map] at hg'; rcases hg' with ⟨g, _, rfl⟩; simp [hmem1 g]
          have htotA : groupCount A i = 1 + gpost.countP (fun g ↦ decide (i ∈ g)) := by
            simp only [groupCount_eq, hAg, List.countP_append, h0, List.countP_cons,
              List.countP_nil, hig0, decide_true, ↓reduceIte]
          rw [htotA]
          simp only [groupCount_eq, A', List.countP_append, h0pre, List.countP_cons,
            List.countP_nil, hmem1 g₀, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.countP_map, Function.comp_def, hmem0]
          omega
        have hA'housed : ∀ k < A'.pool.length, IsHoused A' k := by
          intro k hk
          have hpos : 0 < groupCount A' k := by
            by_cases hlt : k < i
            · rw [hgc_lt k hlt]
              rcases hAhoused k (by omega) with ⟨g, hg, hkg⟩
              exact List.countP_pos_iff.mpr ⟨g, hg, by simp [hkg]⟩
            · by_cases heq : k = i
              · subst heq; omega
              · by_cases heq1 : k = i + 1
                · subst heq1; omega
                · have hgt : i < k - 1 := by omega
                  have heqk : k = (k - 1) + 1 := by omega
                  rw [heqk, hgc_gt (k - 1) hgt]
                  rcases hAhoused (k - 1) (by omega) with ⟨g, hg, hkg⟩
                  exact List.countP_pos_iff.mpr ⟨g, hg, by simp [hkg]⟩
          rw [groupCount_eq] at hpos
          obtain ⟨g, hg, hdec⟩ := List.countP_pos_iff.mp hpos
          exact ⟨g, hg, of_decide_eq_true hdec⟩
        have hmeas : elemSharingExcess A' < elemSharingExcess A := by
          unfold elemSharingExcess
          have hrng : List.range A'.pool.length = List.range (A.pool.length + 1) :=
            congrArg List.range hlenA'
          rw [hrng]
          apply foldr_add_range_shift _ _ i A.pool.length hi
          · intro k hki
            have hkA : k < A.pool.length := Nat.lt_trans hki hi
            have hkA' : k < A'.pool.length := by omega
            have hget : A'.pool[k]'hkA' = A.pool[k]'hkA := by
              have hsh : shiftUp (i + 1) k = k := by rw [shiftUp_apply]; split_ifs <;> omega
              simpa [hsh] using hget_sh1 k hkA
            simp only [hkA', hkA, exists_true_left, hget, hgc_lt k hki]
          · intro k hki hkA
            have hkA' : k + 1 < A'.pool.length := by omega
            have hget : A'.pool[k + 1]'hkA' = A.pool[k]'hkA := by
              have hsh : shiftUp (i + 1) k = k + 1 := by rw [shiftUp_apply]; split_ifs <;> omega
              simpa [hsh] using hget_sh1 k hkA
            simp only [hkA', hkA, exists_true_left, hget, hgc_gt k hki]
          · have hiA' : i < A'.pool.length := by omega
            have hi1A' : i + 1 < A'.pool.length := by omega
            have hget0 : A'.pool[i]'hiA' = F := by simp [A', ← hprelen]
            have hget1 : A'.pool[i + 1]'hi1A' = F := by simp [A', ← hprelen]
            simp only [hiA', hi1A', hi, exists_true_left, hget0, hget1, F, hElem, ↓reduceIte,
              hgc_i, hgc_i1]
            omega
        exact Provable.contraction hstep
          (ih (elemSharingExcess A') (hAn ▸ hmeas) A' rfl hA'bin hA'min hA'housed)

/-- General adjacent-bubble lemma for ogroups: moving a group `g` rightward past `ys` preserves
**CL6** provability. -/
private theorem provable_group_bubble_right {pre ys post : List (Finset ℕ)} {g : Finset ℕ}
    {A B : Cirquent Gen Elem}
    (hp : A.pool = B.pool)
    (hA : A.groups = pre ++ [g] ++ ys ++ post)
    (hB : B.groups = pre ++ ys ++ [g] ++ post)
    (hPA : Provable A) : Provable B := by
  induction ys generalizing pre A with
  | nil =>
      have heq : A = B := Cirquent.ext hp (by simpa [hA] using hB.symm)
      exact heq ▸ hPA
  | cons y ys' ih =>
      let A1 : Cirquent Gen Elem :=
        ⟨B.pool, (pre ++ [y]) ++ [g] ++ ys' ++ post, by
          intro g' hg' i hi
          have hmem : g' ∈ B.groups := by
            rw [hB]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg' ⊢
            tauto
          exact B.groups_subset g' hmem i hi⟩
      have hstep : ExchangeStep A A1 :=
        (exchangeStep_iff A A1).mpr (Or.inr ((groupExchangeStep_iff A A1).mpr
          ⟨hp.symm, pre, ys' ++ post, g, y,
            by simpa [List.append_assoc] using hA,
            by simp [A1, List.append_assoc]⟩))
      exact ih (pre := pre ++ [y]) (A := A1) rfl rfl (by simpa [List.append_assoc] using hB)
        (Provable.exchange hstep hPA)

/-- Stage 4: Eliminate duplicate ogroups via ogroup exchange and duplication bottom-up. -/
private theorem provable_of_nodupGroups_reduction [DecidableEq Gen]
    (hbase : ∀ B : Cirquent Gen Elem, B.IsBinary →
      (∀ g ∈ B.groups, IsMinLitGroup B g) →
      (∀ i < B.pool.length, IsHoused B i) →
      (∀ i (hi : i < B.pool.length), (B.pool[i]'hi).IsElementary → groupCount B i ≤ 1) →
      B.groups.Nodup → Provable B)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary)
    (hmin : ∀ g ∈ C.groups, IsMinLitGroup C g)
    (hhoused : ∀ i < C.pool.length, IsHoused C i)
    (hunsh : ∀ i (hi : i < C.pool.length), (C.pool[i]'hi).IsElementary → groupCount C i ≤ 1) :
    Provable C := by
  classical
  suffices ∀ n (A : Cirquent Gen Elem), A.groups.length = n → A.IsBinary →
      (∀ g ∈ A.groups, IsMinLitGroup A g) →
      (∀ i < A.pool.length, IsHoused A i) →
      (∀ i (hi : i < A.pool.length), (A.pool[i]'hi).IsElementary → groupCount A i ≤ 1) →
      Provable A from
    this C.groups.length C rfl hbin hmin hhoused hunsh
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hAn hAbin hAmin hAhoused hAunsh
      by_cases hnd : A.groups.Nodup
      · exact hbase A hAbin hAmin hAhoused hAunsh hnd
      · have hdup : ∃ pre mid post g, A.groups = pre ++ [g] ++ mid ++ [g] ++ post := by
          suffices ∀ gs : List (Finset ℕ), ¬ gs.Nodup →
              ∃ pre mid post g, gs = pre ++ [g] ++ mid ++ [g] ++ post from
            this A.groups hnd
          intro gs hnd'
          induction gs with
          | nil => exact False.elim (hnd' List.nodup_nil)
          | cons g rest ihr =>
              rw [List.nodup_cons] at hnd'
              push Not at hnd'
              by_cases hmem : g ∈ rest
              · obtain ⟨mid, post, rfl⟩ := List.append_of_mem hmem
                exact ⟨[], mid, post, g, by simp [List.append_assoc]⟩
              · obtain ⟨pre, mid, post, g', hrest⟩ := ihr (hnd' hmem)
                exact ⟨g :: pre, mid, post, g', by simp [hrest, List.append_assoc]⟩
        rcases hdup with ⟨pre, mid, post, g, hAg⟩
        let A₁ : Cirquent Gen Elem :=
          ⟨A.pool, pre ++ [g] ++ mid ++ post, by
            intro g' hg' i hi
            have hmem : g' ∈ A.groups := by
              rw [hAg]
              simp only [List.mem_append, List.mem_singleton] at hg' ⊢
              tauto
            exact A.groups_subset g' hmem i hi⟩
        let A₂ : Cirquent Gen Elem :=
          ⟨A.pool, pre ++ [g, g] ++ mid ++ post, by
            intro g' hg' i hi
            have hmem : g' ∈ A.groups := by
              rw [hAg]
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg' ⊢
              tauto
            exact A.groups_subset g' hmem i hi⟩
        have hdupStep : DuplicationStep A₁ A₂ :=
          (duplicationStep_iff A₁ A₂).mpr
            ⟨rfl, pre, mid ++ post, g,
              by simp [A₁, List.append_assoc], by simp [A₂, List.append_assoc]⟩
        have hA₁bin : A₁.IsBinary := by
          rw [Cirquent.isBinary_iff] at hAbin ⊢
          intro P; simpa [A₁, Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
            Cirquent.negCount_eq_poolSum] using hAbin P
        have hA₁min : ∀ g' ∈ A₁.groups, IsMinLitGroup A₁ g' := by
          intro g' hg'
          have hmem : g' ∈ A.groups := by
            rw [hAg]
            simp only [A₁, List.mem_append, List.mem_singleton] at hg' ⊢
            tauto
          exact hAmin g' hmem
        have hA₁housed : ∀ i < A₁.pool.length, IsHoused A₁ i := by
          intro i hi
          rcases hAhoused i hi with ⟨g', hg', hig'⟩
          rw [hAg] at hg'
          have hmem : g' ∈ A₁.groups := by
            simp only [A₁, List.mem_append, List.mem_singleton] at hg' ⊢
            tauto
          exact ⟨g', hmem, hig'⟩
        have hA₁unsh : ∀ i (hi : i < A₁.pool.length),
            (A₁.pool[i]'hi).IsElementary → groupCount A₁ i ≤ 1 := by
          intro i hi hElem
          have hle : groupCount A₁ i ≤ groupCount A i := by
            simp only [groupCount_eq, A₁, hAg, List.countP_append, List.countP_cons,
              List.countP_nil]
            omega
          exact Nat.le_trans hle (hAunsh i hi hElem)
        have hlen : A₁.groups.length < A.groups.length := by
          simp only [A₁, hAg, List.length_append, List.length_cons, List.length_nil]
          omega
        have hPA₁ : Provable A₁ :=
          ih A₁.groups.length (hAn ▸ hlen) A₁ rfl hA₁bin hA₁min hA₁housed hA₁unsh
        have hPA₂ : Provable A₂ := Provable.duplication hdupStep hPA₁
        exact provable_group_bubble_right (pre := pre ++ [g]) (ys := mid) (post := post) (g := g)
          (A := A₂) (B := A) rfl (by simp [A₂, List.append_assoc])
          (by simpa [List.append_assoc] using hAg) hPA₂

/-- Combined Stages 1–4 reduction: to prove any binary tautology `C` in **CL6**, it suffices to
prove all binary cirquents with minimal literal ogroups, no homeless oformulas, no shared
elementary oformulas, and duplicate-free ogroups. -/
theorem provable_of_nodup_unshared_binary [DecidableEq Gen]
    (hbase : ∀ E : Cirquent Gen Elem, E.IsBinary →
      (∀ g ∈ E.groups, IsMinLitGroup E g) →
      (∀ i < E.pool.length, IsHoused E i) →
      (∀ i (hi : i < E.pool.length), (E.pool[i]'hi).IsElementary → groupCount E i ≤ 1) →
      E.groups.Nodup → Provable E)
    {C : Cirquent Gen Elem} (hbin : C.IsBinary) (htaut : C.IsTautology) : Provable C := by
  refine provable_of_essentiallyLiteral_reduction (fun B hBbin hBtaut hBlit ↦ ?_) hbin htaut
  refine provable_of_minLitGroups_reduction (fun B₁ hB₁bin hB₁min ↦ ?_) hBbin hBtaut hBlit
  refine provable_of_noHomeless_reduction (fun B₂ hB₂bin hB₂min hB₂housed ↦ ?_) hB₁bin hB₁min
  refine provable_of_unsharedElem_reduction (fun B₃ hB₃bin hB₃min hB₃housed hB₃unsh ↦ ?_)
    hB₂bin hB₂min hB₂housed
  exact provable_of_nodupGroups_reduction hbase hB₃bin hB₃min hB₃housed hB₃unsh

end CL6

end Papers.arxiv_1106_2272

end
