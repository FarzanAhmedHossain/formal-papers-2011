module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhua Sun, Hui Li, Zilong Wang, Tongjiang
   Yan, "$p$-ary sequences with six-valued cross-correlation function: a new decimation of Niho
   type", arXiv:1105.2783 (v1), https://arxiv.org/abs/1105.2783. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1105_2783.Example1Field

/-!
# Frobenius-Orbit Decomposition and Trace Table for Example 1

This module establishes the period-$728$ $m$-sequence lookup table, residue-difference counter,
Frobenius-orbit partition of $\{0, \dots, 727\}$ under $\tau \mapsto 3\tau \bmod 728$, and the
first two orbit-chunk evaluations for Example 1 (`main.tex:347-359`):

- `Papers.arxiv_1105_2783.mSequence_example1_eq_lookupTrace`: equates
  $s_t = \mathrm{Tr}_1^6(\alpha^t)$ for every $t \in \mathbb{N}$ to the verified period-$728$ trace
  table `lookupTrace (t % 728)`.
- `Papers.arxiv_1105_2783.range_perm_orbitExpanded`: proves that the $129$ Frobenius orbits in
  `orbitList` partition $\{0, 1, \dots, 727\}$ without repetition.
- `Papers.arxiv_1105_2783.checkOrbitChunk0_ok` and `checkOrbitChunk1_ok`: verifies balance of
  non-zero residue differences and exact cross-correlation multiplicities on the first two orbit
  chunks.

## Source correspondence

- `main.tex`, Example 1 (`lines 347–359`).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1105_2783

/-- Binary tree representation of the period-$728$ $m$-sequence table for Example 1. -/
inductive TraceTree
  | leaf (v0 v1 v2 v3 v4 v5 v6 v7 : ℕ)
  | node (sz : ℕ) (l r : TraceTree)

/-- Lookup of index `idx` in a `TraceTree`. -/
def TraceTree.get : TraceTree → ℕ → ℕ
  | .leaf v0 v1 v2 v3 v4 v5 v6 v7, r =>
    match r with
    | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
    | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7
  | .node sz l r, idx =>
    if idx < sz then l.get idx else r.get (idx - sz)

/-- Flattens a `TraceTree` to a list. -/
def TraceTree.toList : TraceTree → List ℕ
  | .leaf v0 v1 v2 v3 v4 v5 v6 v7 => [v0, v1, v2, v3, v4, v5, v6, v7]
  | .node _ l r => l.toList ++ r.toList

/-- Total leaf count of a `TraceTree`. -/
def TraceTree.size : TraceTree → ℕ
  | .leaf _ _ _ _ _ _ _ _ => 8
  | .node _ l r => l.size + r.size

private lemma TraceTree.length_toList : ∀ (t : TraceTree), t.toList.length = t.size
  | .leaf _ _ _ _ _ _ _ _ => rfl
  | .node _ l r => by
    simp [TraceTree.toList, TraceTree.size, l.length_toList, r.length_toList]

private def TraceTree.wfBool : TraceTree → Bool
  | .leaf _ _ _ _ _ _ _ _ => true
  | .node sz l r => (l.size == sz) && l.wfBool && r.wfBool

private def TraceTree.wf : TraceTree → Prop
  | .leaf _ _ _ _ _ _ _ _ => True
  | .node sz l r => l.toList.length = sz ∧ l.wf ∧ r.wf

private lemma TraceTree.wf_of_wfBool : ∀ (t : TraceTree), t.wfBool = true → t.wf
  | .leaf _ _ _ _ _ _ _ _, _ => trivial
  | .node sz l r, h => by
    dsimp [TraceTree.wfBool] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨l.length_toList.trans h.1.1, l.wf_of_wfBool h.1.2, r.wf_of_wfBool h.2⟩

private lemma TraceTree.get_eq_getElem (t : TraceTree) (hwf : t.wf) (i : ℕ)
    (hi : i < t.toList.length) :
    t.get i = t.toList[i] := by
  induction t generalizing i with
  | leaf v0 v1 v2 v3 v4 v5 v6 v7 =>
    dsimp [TraceTree.toList] at hi
    interval_cases i <;> rfl
  | node sz l r ihl ihr =>
    rcases hwf with ⟨hsz, hwfl, hwfr⟩
    dsimp [TraceTree.get, TraceTree.toList] at hi ⊢
    split
    · rename_i hlt
      rw [ihl hwfl i (hsz ▸ hlt), List.getElem_append_left (hsz ▸ hlt)]
    · rename_i hge
      have hge' : l.toList.length ≤ i := hsz ▸ Nat.not_lt.mp hge
      rw [ihr hwfr (i - sz) (by rw [List.length_append] at hi; omega),
        List.getElem_append_right hge']
      congr 1
      omega

/-- First $256$ entries of the Example 1 $m$-sequence as a balanced binary tree. -/
def traceTreeLL : TraceTree :=
  .node 128 (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 0 2 1 2 1 2 1
  1) (.leaf 0 2 2 0 1 0 0 2)) (.node 8 (.leaf 0 0 1 2 1 1 2 1) (.leaf 0 2 2 2 0 1 2 0)))
  (.node 16 (.node 8 (.leaf 2 0 0 1 1 2 0 0) (.leaf 0 1 0 2 1 2 1 0)) (.node 8 (.leaf 0 2 2 0
  1 2 1 1) (.leaf 1 2 2 0 1 0 1 1)))) (.node 32 (.node 16 (.node 8 (.leaf 1 2 2 1 0 1 0 2)
  (.leaf 0 1 2 2 1 1 2 2)) (.node 8 (.leaf 0 2 2 2 0 2 1 1) (.leaf 1 1 2 0 1 0 1 0))) (.node
  16 (.node 8 (.leaf 2 1 0 0 1 2 0 1) (.leaf 2 1 0 2 1 0 2 2)) (.node 8 (.leaf 1 1 0 0 2 0 1
  0) (.leaf 0 0 2 1 0 0 0 0))))) (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 2 2 1 2 1 2 0
  2) (.leaf 2 0 1 1 2 0 2 1)) (.node 8 (.leaf 0 1 1 2 0 1 2 2) (.leaf 2 0 0 1 1 1 1 2)))
  (.node 16 (.node 8 (.leaf 1 0 1 0 1 1 0 0) (.leaf 1 2 2 2 1 2 2 0)) (.node 8 (.leaf 2 0 1 1
  1 2 0 0) (.leaf 1 0 1 1 2 1 0 0)))) (.node 32 (.node 16 (.node 8 (.leaf 1 0 2 2 1 2 2 1)
  (.leaf 1 1 0 2 0 1 0 1)) (.node 8 (.leaf 2 0 0 1 2 2 0 0) (.leaf 0 1 1 1 2 1 2 2))) (.node
  16 (.node 8 (.leaf 2 2 0 1 1 1 1 1) (.leaf 2 2 2 2 2 2 0 2)) (.node 8 (.leaf 0 2 0 2 1 1 2
  0) (.leaf 0 2 2 2 0 0 0 2)))))

/-- Entries $256$ through $511$ of the Example 1 $m$-sequence as a balanced binary tree. -/
def traceTreeLR : TraceTree :=
  .node 128 (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 0 2
  1 2 1 1 2 0) (.leaf 1 1 0 1 1 2 2 2)) (.node 8 (.leaf 1 0 1 1 1 1 0 0) (.leaf 1 0 1 0 0 0 1
  2))) (.node 16 (.node 8 (.leaf 2 1 2 1 0 2 0 1) (.leaf 1 0 0 2 1 0 1 2)) (.node 8 (.leaf 1 1
  0 0 1 1 0 1) (.leaf 2 1 0 1 2 2 0 1)))) (.node 32 (.node 16 (.node 8 (.leaf 2 2 0 2 1 0 2 0)
  (.leaf 0 2 2 1 1 2 1 1)) (.node 8 (.leaf 1 0 1 1 0 1 0 0) (.leaf 1 0 0 1 2 1 0 0))) (.node
  16 (.node 8 (.leaf 0 1 1 0 0 0 0 1) (.leaf 0 0 0 0 0 1 2 1)) (.node 8 (.leaf 2 1 2 2 0 1 1
  0) (.leaf 2 0 0 1 0 0 2 1))))) (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 2 2 1 2 0 1 1
  1) (.leaf 0 2 1 0 1 0 0 2)) (.node 8 (.leaf 2 1 0 0 0 2 0 1) (.leaf 2 1 2 0 0 1 1 0)))
  (.node 16 (.node 8 (.leaf 2 1 2 2 2 1 1 0) (.leaf 2 0 2 2 2 1 1 2)) (.node 8 (.leaf 0 2 0 1
  0 2 1 1) (.leaf 2 2 1 1 0 1 1 1)))) (.node 32 (.node 16 (.node 8 (.leaf 0 1 2 2 2 2 1 0)
  (.leaf 2 0 2 0 1 2 0 0)) (.node 8 (.leaf 2 1 0 2 1 2 0 1) (.leaf 2 0 1 1 2 2 0 0))) (.node
  16 (.node 8 (.leaf 1 0 2 0 0 0 1 2) (.leaf 0 0 0 0 1 1 2 1)) (.node 8 (.leaf 2 1 0 1 1 0 2
  2) (.leaf 1 0 1 2 0 2 2 1)))))

/-- First $512$ entries of the Example 1 $m$-sequence as a balanced binary tree. -/
def traceTreeL : TraceTree :=
  .node 256 traceTreeLL traceTreeLR

/-- Remaining $216$ entries of the Example 1 $m$-sequence as a balanced binary tree. -/
def traceTreeR : TraceTree :=
  .node 128 (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 0
  2 1 1 1 0 0 2) (.leaf 2 2 2 1 2 0 2 0)) (.node 8 (.leaf 2 2 0 0 2 1 1 1) (.leaf 2 1 1 0 1 0
  2 2))) (.node 16 (.node 8 (.leaf 2 1 0 0 2 0 2 2) (.leaf 1 2 0 0 2 0 1 1)) (.node 8 (.leaf 2
  1 1 2 2 2 0 1) (.leaf 0 2 0 2 1 0 0 2)))) (.node 32 (.node 16 (.node 8 (.leaf 1 1 0 0 0 2 2
  2) (.leaf 1 2 1 1 1 1 0 2)) (.node 8 (.leaf 2 2 2 2 1 1 1 1) (.leaf 1 1 0 1 0 1 0 1)))
  (.node 16 (.node 8 (.leaf 2 2 1 0 0 1 1 1) (.leaf 0 0 0 1 0 1 2 1)) (.node 8 (.leaf 2 2 1 0
  2 2 0 2) (.leaf 2 1 1 1 2 0 2 2))))) (.node 64 (.node 32 (.node 16 (.node 8 (.leaf 2 2 0 0 2
  0 2 0) (.leaf 0 0 2 1 1 2 1 2)) (.node 8 (.leaf 0 1 0 2 2 0 0 1) (.leaf 2 0 2 1 2 2 0 0)))
  (.node 16 (.node 8 (.leaf 2 2 0 2 1 2 0 2) (.leaf 1 1 0 2 1 1 0 1)) (.node 8 (.leaf 2 0 1 0
  0 1 1 2) (.leaf 2 1 2 2 2 0 2 2)))) (.node 16 (.node 8 (.leaf 0 2 0 0 2 0 0 2) (.leaf 1 2 0
  0 0 2 2 0)) (.leaf 0 0 0 2 0 0 0 0)))

/-- Period-$728$ binary lookup tree for $s_t = \mathrm{Tr}_1^6(\alpha^t)$ in Example 1. -/
def traceTree : TraceTree :=
  .node 512 traceTreeL traceTreeR

private lemma traceTree_wfBool : traceTree.wfBool = true := rfl

private lemma traceTree_wf : traceTree.wf :=
  traceTree.wf_of_wfBool traceTree_wfBool

/-- List of the first $728$ entries of the Example 1 $m$-sequence. -/
def traceList : List ℕ := traceTree.toList

private lemma traceTree_size_eq : traceTree.size = 728 := rfl

/-- Length of `traceList` is $728$. -/
lemma traceList_len : traceList.length = 728 :=
  traceTree.length_toList.trans traceTree_size_eq

private structure RecState where
  ok : Bool
  skip : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ

private def checkStep : RecState → ℕ → RecState
  | ⟨ok, s + 1, _, a1, a2, a3, a4, a5⟩, x => ⟨ok, s, a1, a2, a3, a4, a5, x⟩
  | ⟨ok, 0, a0, a1, a2, a3, a4, a5⟩, x =>
    ⟨ok && (x == (2 * a5 + a0) % 3), 0, a1, a2, a3, a4, a5, x⟩

private def checkListRec : RecState → List ℕ → RecState
  | st, [] => st
  | st, x :: xs => checkListRec (checkStep st x) xs

private def checkTreeRec : RecState → TraceTree → RecState
  | st, .leaf x0 x1 x2 x3 x4 x5 x6 x7 =>
    checkStep (checkStep (checkStep (checkStep
      (checkStep (checkStep (checkStep (checkStep st x0) x1) x2) x3) x4) x5) x6) x7
  | st, .node _ l r => checkTreeRec (checkTreeRec st l) r

private lemma checkListRec_append : ∀ (xs ys : List ℕ) (st : RecState),
    checkListRec st (xs ++ ys) = checkListRec (checkListRec st xs) ys
  | [], _, _ => rfl
  | x :: xs, ys, st => checkListRec_append xs ys (checkStep st x)

private lemma checkTreeRec_eq_checkListRec : ∀ (t : TraceTree) (st : RecState),
    checkTreeRec st t = checkListRec st t.toList
  | .leaf _ _ _ _ _ _ _ _, _ => rfl
  | .node _ l r, st => by
    simp only [TraceTree.toList, checkListRec_append, checkTreeRec,
      checkTreeRec_eq_checkListRec l, checkTreeRec_eq_checkListRec r]

private def traceSub1 : TraceTree :=
  match traceTreeLL with
  | .node _ l _ => l
  | t => t

private def traceSub2 : TraceTree :=
  match traceTreeLL with
  | .node _ _ r => r
  | t => t

private def traceSub3 : TraceTree :=
  match traceTreeLR with
  | .node _ l _ => l
  | t => t

private def traceSub4 : TraceTree :=
  match traceTreeLR with
  | .node _ _ r => r
  | t => t

private def traceSub5 : TraceTree :=
  match traceTreeR with
  | .node _ l _ => l
  | t => t

private def traceSub6 : TraceTree :=
  match traceTreeR with
  | .node _ _ r => r
  | t => t

private lemma traceTree_eq_subs :
    traceTree =
      .node 512 (.node 256 (.node 128 traceSub1 traceSub2) (.node 128 traceSub3 traceSub4))
        (.node 128 traceSub5 traceSub6) := rfl

private lemma checkTreeRec_s1 :
    checkTreeRec ⟨true, 6, 0, 0, 0, 0, 0, 0⟩ traceSub1 =
      ⟨true, 0, 2, 1, 0, 0, 0, 0⟩ := rfl

private lemma checkTreeRec_s2 :
    checkTreeRec ⟨true, 0, 2, 1, 0, 0, 0, 0⟩ traceSub2 =
      ⟨true, 0, 2, 2, 0, 0, 0, 2⟩ := rfl

private lemma checkTreeRec_s3 :
    checkTreeRec ⟨true, 0, 2, 2, 0, 0, 0, 2⟩ traceSub3 =
      ⟨true, 0, 0, 1, 0, 0, 2, 1⟩ := rfl

private lemma checkTreeRec_s4 :
    checkTreeRec ⟨true, 0, 0, 1, 0, 0, 2, 1⟩ traceSub4 =
      ⟨true, 0, 1, 2, 0, 2, 2, 1⟩ := rfl

private lemma checkTreeRec_s5 :
    checkTreeRec ⟨true, 0, 1, 2, 0, 2, 2, 1⟩ traceSub5 =
      ⟨true, 0, 1, 1, 2, 0, 2, 2⟩ := rfl

private lemma checkTreeRec_s6 :
    checkTreeRec ⟨true, 0, 1, 1, 2, 0, 2, 2⟩ traceSub6 =
      ⟨true, 0, 0, 2, 0, 0, 0, 0⟩ := rfl

private lemma checkTreeRec_ok :
    (checkTreeRec ⟨true, 6, 0, 0, 0, 0, 0, 0⟩ traceTree).ok = true := by
  rw [traceTree_eq_subs]
  dsimp only [checkTreeRec]
  rw [checkTreeRec_s1, checkTreeRec_s2, checkTreeRec_s3,
    checkTreeRec_s4, checkTreeRec_s5, checkTreeRec_s6]

private lemma checkListRec_ok :
    (checkListRec ⟨true, 6, 0, 0, 0, 0, 0, 0⟩ traceList).ok = true := by
  dsimp only [traceList]
  rw [← checkTreeRec_eq_checkListRec]
  exact checkTreeRec_ok

private lemma checkListRec_ok_imp : ∀ (xs : List ℕ) (st : RecState),
    (checkListRec st xs).ok = true → st.ok = true
  | [], _, h => h
  | x :: xs, ⟨ok, 0, a0, a1, a2, a3, a4, a5⟩, h => by
    have h' := checkListRec_ok_imp xs _ h
    simp only [checkStep, Bool.and_eq_true] at h'
    exact h'.1
  | x :: xs, ⟨ok, s + 1, a0, a1, a2, a3, a4, a5⟩, h => by
    have h' := checkListRec_ok_imp xs _ h
    simp only [checkStep] at h'
    exact h'

private lemma checkListRec_spec :
    ∀ (xs : List ℕ) (skip a0 a1 a2 a3 a4 a5 : ℕ),
      (checkListRec ⟨true, skip, a0, a1, a2, a3, a4, a5⟩ xs).ok = true →
      ∀ (i : ℕ) (hi : i < xs.length), skip ≤ i →
        xs[i] = (2 * (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: xs)[i + 5]! +
          (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: xs)[i]!) % 3
  | [], _, _, _, _, _, _, _, _, _, hi, _ => by simp at hi
  | x :: xs, skip, a0, a1, a2, a3, a4, a5, h, 0, _, hskip => by
    have h0 : skip = 0 := by omega
    subst h0
    have hstep := checkListRec_ok_imp xs _ h
    simp only [checkStep, Bool.and_eq_true, beq_iff_eq] at hstep
    exact hstep.2
  | x :: xs, 0, a0, a1, a2, a3, a4, a5, h, i + 1, hi, hskip => by
    have hstep := checkListRec_ok_imp xs _ h
    dsimp only [checkListRec, checkStep] at h hstep
    rw [hstep] at h
    exact checkListRec_spec xs 0 a1 a2 a3 a4 a5 x h i (by simp at hi; omega) (by omega)
  | x :: xs, s + 1, a0, a1, a2, a3, a4, a5, h, i + 1, hi, hskip => by
    dsimp only [checkListRec, checkStep] at h
    exact checkListRec_spec xs s a1 a2 a3 a4 a5 x h i (by simp at hi; omega) (by omega)

private lemma traceList_elem0 : traceList[0]'(traceList_len ▸ by decide) = 0 := rfl
private lemma traceList_elem1 : traceList[1]'(traceList_len ▸ by decide) = 2 := rfl
private lemma traceList_elem2 : traceList[2]'(traceList_len ▸ by decide) = 1 := rfl
private lemma traceList_elem3 : traceList[3]'(traceList_len ▸ by decide) = 2 := rfl
private lemma traceList_elem4 : traceList[4]'(traceList_len ▸ by decide) = 1 := rfl
private lemma traceList_elem5 : traceList[5]'(traceList_len ▸ by decide) = 2 := rfl

private lemma traceList_getElem_spec : ∀ (k : ℕ) (hk : k < 728),
    traceList[k]'(traceList_len ▸ hk) < 3 ∧
    (traceList[k]'(traceList_len ▸ hk) : ZMod 3) = mSequence 3 example1Alpha k
  | 0, _ => ⟨by rw [traceList_elem0]; decide,
      by rw [traceList_elem0]; exact mSequence_example1_init.1.symm⟩
  | 1, _ => ⟨by rw [traceList_elem1]; decide,
      by rw [traceList_elem1]; exact mSequence_example1_init.2.1.symm⟩
  | 2, _ => ⟨by rw [traceList_elem2]; decide,
      by rw [traceList_elem2]; exact mSequence_example1_init.2.2.1.symm⟩
  | 3, _ => ⟨by rw [traceList_elem3]; decide,
      by rw [traceList_elem3]; exact mSequence_example1_init.2.2.2.1.symm⟩
  | 4, _ => ⟨by rw [traceList_elem4]; decide,
      by rw [traceList_elem4]; exact mSequence_example1_init.2.2.2.2.1.symm⟩
  | 5, _ => ⟨by rw [traceList_elem5]; decide,
      by rw [traceList_elem5]; exact mSequence_example1_init.2.2.2.2.2.symm⟩
  | n + 6, hk => by
    have ih0 := traceList_getElem_spec n (by omega)
    have ih5 := traceList_getElem_spec (n + 5) (by omega)
    have hrec := checkListRec_spec traceList 6 0 0 0 0 0 0 checkListRec_ok (n + 6)
      (traceList_len ▸ hk) (by omega)
    have hidx5 : (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: traceList)[n + 6 + 5]! =
        traceList[n + 5]! := by
      rw [show n + 6 + 5 = (n + 5) + 6 by omega]
      rfl
    have hidx0 : (0 :: 0 :: 0 :: 0 :: 0 :: 0 :: traceList)[n + 6]! = traceList[n]! := rfl
    have hstep : traceList[n + 6]'(traceList_len ▸ hk) =
        (2 * traceList[n + 5]'(traceList_len ▸ by omega) +
          traceList[n]'(traceList_len ▸ by omega)) % 3 := by
      rw [hrec, hidx5, hidx0]
      simp only [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (traceList_len ▸ (by omega : n + 5 < 728)),
        List.getElem?_eq_getElem (traceList_len ▸ (by omega : n < 728)), Option.getD_some]
    refine ⟨?_, ?_⟩
    · rw [hstep]
      exact Nat.mod_lt _ (by decide)
    · rw [hstep, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ih5.2, ih0.2, mSequence_example1_recurrence]

/-- Fast lookup of the period-$728$ Example 1 $m$-sequence value at `idx % 728`. -/
def lookupTrace (idx : ℕ) : ℕ :=
  traceTree.get idx

private lemma lookupTrace_eq_traceList {idx : ℕ} (hidx : idx < 728) :
    lookupTrace idx = traceList[idx]'(traceList_len ▸ hidx) := by
  dsimp [lookupTrace, traceList]
  exact TraceTree.get_eq_getElem traceTree traceTree_wf idx (traceList_len ▸ hidx)

/-- The Example 1 $m$-sequence value at any index `t` equals `lookupTrace (t % 728)`. -/
lemma mSequence_example1_eq_lookupTrace (t : ℕ) :
    mSequence 3 example1Alpha t = (lookupTrace (t % 728) : ZMod 3) := by
  have hmod : mSequence 3 example1Alpha (t % 728) = mSequence 3 example1Alpha t := by
    rw [mSequence_apply, mSequence_apply, example1Alpha_pow_mod_728]
  rw [← hmod, lookupTrace_eq_traceList (Nat.mod_lt t (by decide))]
  exact (traceList_getElem_spec (t % 728) (Nat.mod_lt t (by decide))).2.symm

/-- Every entry of `lookupTrace` at an index reduced modulo $728$ lies in $\{0, 1, 2\}$. -/
lemma lookupTrace_mod_lt_three (m : ℕ) : lookupTrace (m % 728) < 3 := by
  rw [lookupTrace_eq_traceList (Nat.mod_lt m (by decide))]
  exact (traceList_getElem_spec (m % 728) (Nat.mod_lt m (by decide))).1

/-- Fast modulo-$3$ reduction on $\{0, 1, 2, 3, 4, 5\}$. -/
def fastMod3 (n : ℕ) : ℕ :=
  if n < 3 then n else n - 3

/-- `fastMod3 n` agrees with `n % 3` for `n < 6`. -/
lemma fastMod3_eq_mod {n : ℕ} (hn : n < 6) : fastMod3 n = n % 3 := by
  dsimp [fastMod3]
  split_ifs <;> omega

/-- The residue difference $(s_{t+\tau} - s_{339 t}) \bmod 3 \in \{0, 1, 2\}$ for Example 1. -/
def corrDiffNat (τ t : ℕ) : ℕ :=
  fastMod3 (lookupTrace ((t + τ) % 728) + 3 - lookupTrace ((339 * t) % 728))

/-- Unfolding definition of `corrDiffNat`. -/
lemma corrDiffNat_def (τ t : ℕ) :
    corrDiffNat τ t =
      fastMod3 (lookupTrace ((t + τ) % 728) + 3 - lookupTrace ((339 * t) % 728)) :=
  rfl

/-- Casting `corrDiffNat τ t` to $\mathbb{F}_3$ gives the difference of trace lookup entries. -/
lemma corrDiffNat_cast (τ t : ℕ) :
    (corrDiffNat τ t : ZMod 3) =
      (lookupTrace ((t + τ) % 728) : ZMod 3) - (lookupTrace ((339 * t) % 728) : ZMod 3) := by
  have hlt1 : lookupTrace ((t + τ) % 728) < 3 := lookupTrace_mod_lt_three (t + τ)
  have hlt2 : lookupTrace ((339 * t) % 728) < 3 := lookupTrace_mod_lt_three (339 * t)
  dsimp [corrDiffNat]
  rw [fastMod3_eq_mod (by omega), ZMod.natCast_mod, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_ofNat]
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3]
  ring

/-- Componentwise sum of two residue-count triples. -/
def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Residue-difference indicator triple at index `t` for shift `τ`. -/
def singleCount (τ t : ℕ) : ℕ × ℕ × ℕ :=
  let d := corrDiffNat τ t
  (if d = 0 then 1 else 0, if d = 1 then 1 else 0, if d = 2 then 1 else 0)

/-- Sum of residue-difference indicator triples across `[lo, lo + 8)`. -/
def block8Counts (τ lo : ℕ) : ℕ × ℕ × ℕ :=
  add3 (add3 (add3 (singleCount τ lo) (singleCount τ (lo + 1)))
             (add3 (singleCount τ (lo + 2)) (singleCount τ (lo + 3))))
       (add3 (add3 (singleCount τ (lo + 4)) (singleCount τ (lo + 5)))
             (add3 (singleCount τ (lo + 6)) (singleCount τ (lo + 7))))

/-- Structurally recursive binary aggregation of `blocks` 8-element blocks starting at `lo`. -/
def rangeCounts8Aux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, _, _ => (0, 0, 0)
  | fuel + 1, τ, lo, blocks =>
    if blocks = 0 then (0, 0, 0)
    else if blocks = 1 then block8Counts τ lo
    else
      let half := blocks / 2
      add3 (rangeCounts8Aux fuel τ lo half)
        (rangeCounts8Aux fuel τ (lo + 8 * half) (blocks - half))

private lemma filter_Ico_split_card {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.Ico a c).filter P).card =
      ((Finset.Ico a b).filter P).card + ((Finset.Ico b c).filter P).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma singleCount_spec (τ t : ℕ) :
    singleCount τ t =
      (((Finset.Ico t (t + 1)).filter (fun x ↦ corrDiffNat τ x = 0)).card,
       ((Finset.Ico t (t + 1)).filter (fun x ↦ corrDiffNat τ x = 1)).card,
       ((Finset.Ico t (t + 1)).filter (fun x ↦ corrDiffNat τ x = 2)).card) := by
  dsimp [singleCount]
  have h1 : Finset.Ico t (t + 1) = {t} := by ext x; simp
  rw [h1, Finset.filter_singleton, Finset.filter_singleton, Finset.filter_singleton]
  split_ifs <;> simp

private lemma block8Counts_spec (τ lo : ℕ) :
    block8Counts τ lo =
      (((Finset.Ico lo (lo + 8)).filter (fun t ↦ corrDiffNat τ t = 0)).card,
       ((Finset.Ico lo (lo + 8)).filter (fun t ↦ corrDiffNat τ t = 1)).card,
       ((Finset.Ico lo (lo + 8)).filter (fun t ↦ corrDiffNat τ t = 2)).card) := by
  dsimp [block8Counts, add3]
  rw [singleCount_spec τ lo, singleCount_spec τ (lo + 1), singleCount_spec τ (lo + 2),
    singleCount_spec τ (lo + 3), singleCount_spec τ (lo + 4), singleCount_spec τ (lo + 5),
    singleCount_spec τ (lo + 6), singleCount_spec τ (lo + 7)]
  have hsplit : ∀ (P : ℕ → Prop) [DecidablePred P],
      (((Finset.Ico lo (lo + 1)).filter P).card +
        ((Finset.Ico (lo + 1) (lo + 2)).filter P).card) +
       (((Finset.Ico (lo + 2) (lo + 3)).filter P).card +
        ((Finset.Ico (lo + 3) (lo + 4)).filter P).card) +
      ((((Finset.Ico (lo + 4) (lo + 5)).filter P).card +
        ((Finset.Ico (lo + 5) (lo + 6)).filter P).card) +
       (((Finset.Ico (lo + 6) (lo + 7)).filter P).card +
        ((Finset.Ico (lo + 7) (lo + 8)).filter P).card)) =
      ((Finset.Ico lo (lo + 8)).filter P).card := by
    intro P _
    have h02 := filter_Ico_split_card (a := lo) (b := lo + 1) (c := lo + 2) (by omega) (by omega) P
    have h24 := filter_Ico_split_card (a := lo + 2) (b := lo + 3) (c := lo + 4)
      (by omega) (by omega) P
    have h46 := filter_Ico_split_card (a := lo + 4) (b := lo + 5) (c := lo + 6)
      (by omega) (by omega) P
    have h68 := filter_Ico_split_card (a := lo + 6) (b := lo + 7) (c := lo + 8)
      (by omega) (by omega) P
    have h04 := filter_Ico_split_card (a := lo) (b := lo + 2) (c := lo + 4) (by omega) (by omega) P
    have h48 := filter_Ico_split_card (a := lo + 4) (b := lo + 6) (c := lo + 8)
      (by omega) (by omega) P
    have h08 := filter_Ico_split_card (a := lo) (b := lo + 4) (c := lo + 8) (by omega) (by omega) P
    omega
  exact Prod.ext (hsplit _) (Prod.ext (hsplit _) (hsplit _))

private lemma rangeCounts8Aux_succ (fuel τ lo blocks : ℕ) :
    rangeCounts8Aux (fuel + 1) τ lo blocks =
      if blocks = 0 then (0, 0, 0)
      else if blocks = 1 then block8Counts τ lo
      else
        let h := blocks / 2
        add3 (rangeCounts8Aux fuel τ lo h) (rangeCounts8Aux fuel τ (lo + 8 * h) (blocks - h)) := rfl

private lemma rangeCounts8Aux_spec (τ : ℕ) :
    ∀ (fuel lo blocks : ℕ), (fuel = 0 → blocks = 0) → (∀ k, fuel = k + 1 → blocks ≤ 2 ^ k) →
      rangeCounts8Aux fuel τ lo blocks =
        (((Finset.Ico lo (lo + 8 * blocks)).filter (fun t ↦ corrDiffNat τ t = 0)).card,
         ((Finset.Ico lo (lo + 8 * blocks)).filter (fun t ↦ corrDiffNat τ t = 1)).card,
         ((Finset.Ico lo (lo + 8 * blocks)).filter (fun t ↦ corrDiffNat τ t = 2)).card)
  | 0, lo, blocks, h0, _ => by
    have hb : blocks = 0 := h0 rfl
    subst hb
    simp [rangeCounts8Aux]
  | 1, lo, blocks, _, h1 => by
    have hle : blocks ≤ 1 := by simpa using h1 0 rfl
    interval_cases blocks
    · simp [rangeCounts8Aux]
    · rw [rangeCounts8Aux_succ]
      simp [block8Counts_spec]
  | fuel + 2, lo, blocks, _, h1 => by
    by_cases hb0 : blocks = 0
    · subst hb0; simp [rangeCounts8Aux]
    · by_cases hb1 : blocks = 1
      · subst hb1; simp [rangeCounts8Aux, block8Counts_spec]
      · rw [rangeCounts8Aux_succ]
        dsimp only [add3]
        simp only [hb0, hb1, ↓reduceIte]
        have hle : blocks ≤ 2 ^ (fuel + 1) := h1 (fuel + 1) rfl
        have hp : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
        rw [hp] at hle
        have hhalf1 : blocks / 2 ≤ 2 ^ fuel := by omega
        have hhalf2 : blocks - blocks / 2 ≤ 2 ^ fuel := by omega
        rw [rangeCounts8Aux_spec τ (fuel + 1) lo _ (by omega)
            (fun k hk ↦ by cases hk; exact hhalf1),
          rangeCounts8Aux_spec τ (fuel + 1) (lo + 8 * (blocks / 2)) _ (by omega)
            (fun k hk ↦ by cases hk; exact hhalf2),
          show lo + 8 * (blocks / 2) + 8 * (blocks - blocks / 2) = lo + 8 * blocks by omega]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (filter_Ico_split_card (by omega) (by omega) _).symm
        · exact (filter_Ico_split_card (by omega) (by omega) _).symm
        · exact (filter_Ico_split_card (by omega) (by omega) _).symm

/-- Counts of residue differences `0`, `1`, `2` across $0 \le t < 728$ for shift `τ`. -/
def corrCounts (τ : ℕ) : ℕ × ℕ × ℕ :=
  rangeCounts8Aux 8 τ 0 91

/-- `corrCounts τ` equals the triple of cardinalities of `corrDiffNat τ t = 0, 1, 2`
on `[0, 728)`. -/
lemma corrCounts_spec (τ : ℕ) :
    corrCounts τ =
      (((Finset.range 728).filter (fun t ↦ corrDiffNat τ t = 0)).card,
       ((Finset.range 728).filter (fun t ↦ corrDiffNat τ t = 1)).card,
       ((Finset.range 728).filter (fun t ↦ corrDiffNat τ t = 2)).card) := by
  dsimp [corrCounts]
  rw [rangeCounts8Aux_spec τ 8 0 91 (by omega) (fun k hk ↦ by cases hk; decide), zero_add,
    show 8 * 91 = 728 from rfl, Nat.Ico_zero_eq_range]

/-- Integer difference `#0 - #1` of residue-difference counts for shift `τ`. -/
def corrDiffInt (τ : ℕ) : ℤ :=
  let c := corrCounts τ
  (c.1 : ℤ) - (c.2.1 : ℤ)

/-- Unfolding definition of `corrDiffInt`. -/
lemma corrDiffInt_def (τ : ℕ) :
    corrDiffInt τ = ((corrCounts τ).1 : ℤ) - ((corrCounts τ).2.1 : ℤ) :=
  rfl

/-- Six-bucket frequency histogram for the six cross-correlation values in Example 1. -/
abbrev Hist6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Orbit chunk 0 (16 Frobenius orbits). -/
def orbitChunk0 : List (ℕ × ℕ) :=
  [(0, 1), (1, 6), (2, 6), (4, 6), (5, 6), (7, 6), (8, 6), (10, 6), (11, 6), (13, 6), (14, 6),
   (16, 6), (17, 6), (19, 6), (20, 6), (22, 6)]

/-- Orbit chunk 1 (16 Frobenius orbits). -/
def orbitChunk1 : List (ℕ × ℕ) :=
  [(23, 6), (25, 6), (26, 6), (28, 3), (29, 6), (31, 6), (32, 6), (34, 6), (35, 6), (37, 6),
   (38, 6), (40, 6), (41, 6), (43, 6), (44, 6), (46, 6)]

/-- Orbit chunk 2 (16 Frobenius orbits). -/
def orbitChunk2 : List (ℕ × ℕ) :=
  [(47, 6), (49, 6), (50, 6), (52, 6), (53, 6), (56, 3), (58, 6), (59, 6), (61, 6), (62, 6),
   (64, 6), (65, 6), (67, 6), (68, 6), (70, 6), (71, 6)]

/-- Orbit chunk 3 (16 Frobenius orbits). -/
def orbitChunk3 : List (ℕ × ℕ) :=
  [(73, 6), (74, 6), (76, 6), (77, 6), (79, 6), (80, 6), (91, 2), (92, 6), (94, 6), (95, 6),
   (97, 6), (98, 6), (101, 6), (103, 6), (104, 6), (106, 6)]

/-- Orbit chunk 4 (16 Frobenius orbits). -/
def orbitChunk4 : List (ℕ × ℕ) :=
  [(107, 6), (112, 3), (113, 6), (115, 6), (116, 6), (119, 6), (121, 6), (122, 6), (124, 6),
   (125, 6), (128, 6), (130, 6), (131, 6), (133, 6), (134, 6), (140, 3)]

/-- Orbit chunk 5 (16 Frobenius orbits). -/
def orbitChunk5 : List (ℕ × ℕ) :=
  [(142, 6), (143, 6), (146, 6), (148, 6), (149, 6), (151, 6), (152, 6), (155, 6), (157, 6),
   (158, 6), (160, 6), (161, 6), (182, 2), (184, 6), (185, 6), (187, 6)]

/-- Orbit chunk 6 (16 Frobenius orbits). -/
def orbitChunk6 : List (ℕ × ℕ) :=
  [(188, 6), (196, 3), (197, 6), (202, 6), (203, 6), (205, 6), (206, 6), (211, 6), (212, 6),
   (214, 6), (215, 6), (224, 3), (229, 6), (230, 6), (232, 6), (233, 6)]

/-- Orbit chunk 7 (17 Frobenius orbits). -/
def orbitChunk7 : List (ℕ × ℕ) :=
  [(238, 6), (239, 6), (241, 6), (242, 6), (364, 1), (365, 6), (368, 6), (374, 6), (377, 6),
   (392, 3), (395, 6), (401, 6), (404, 6), (455, 2), (458, 6), (476, 3), (485, 6)]

/-- Complete list of the $129$ Frobenius orbits `(representative, size)` modulo $728$. -/
def orbitList : List (ℕ × ℕ) :=
  orbitChunk0 ++ orbitChunk1 ++ orbitChunk2 ++ orbitChunk3 ++
  orbitChunk4 ++ orbitChunk5 ++ orbitChunk6 ++ orbitChunk7

/-- Unfolding definition of `orbitList`. -/
lemma orbitList_def :
    orbitList =
      orbitChunk0 ++ orbitChunk1 ++ orbitChunk2 ++ orbitChunk3 ++
      orbitChunk4 ++ orbitChunk5 ++ orbitChunk6 ++ orbitChunk7 :=
  rfl

/-- Multiplication by $3$ modulo $728$. -/
def orbitStep (x : ℕ) : ℕ :=
  (3 * x) % 728

/-- Unfolding definition of `orbitStep`. -/
lemma orbitStep_def (x : ℕ) : orbitStep x = (3 * x) % 728 :=
  rfl

/-- Structural enumeration of the first `k` iterates of `orbitStep` starting at `x`. -/
def orbitPowers : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x :: orbitPowers k (orbitStep x)

/-- Equivalence between `orbitPowers k r` and `(List.range k).map (Nat.iterate orbitStep · r)`. -/
lemma orbitPowers_eq_map : ∀ (k r : ℕ),
    orbitPowers k r = (List.range k).map (fun m ↦ Nat.iterate orbitStep m r)
  | 0, _ => rfl
  | k + 1, r => by
    dsimp [orbitPowers]
    rw [orbitPowers_eq_map k (orbitStep r), List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (r :: ·) (List.map_congr_left fun m _ ↦ ?_)
    dsimp [Function.comp_apply]

/-- Flat list of elements generated by a chunk of Frobenius orbits. -/
def chunkExpanded (c : List (ℕ × ℕ)) : List ℕ :=
  c.flatMap (fun p ↦ orbitPowers p.2 p.1)

/-- Flat list of all $728$ elements generated by `orbitList`. -/
def orbitExpanded : List ℕ :=
  chunkExpanded orbitList

private lemma orbitExpanded_eq_chunks :
    orbitExpanded =
      chunkExpanded orbitChunk0 ++ chunkExpanded orbitChunk1 ++
      chunkExpanded orbitChunk2 ++ chunkExpanded orbitChunk3 ++
      chunkExpanded orbitChunk4 ++ chunkExpanded orbitChunk5 ++
      chunkExpanded orbitChunk6 ++ chunkExpanded orbitChunk7 := by
  dsimp [orbitExpanded, chunkExpanded, orbitList]
  simp only [List.flatMap_append]

private def orbitBucketFromChunks (b : ℕ) : List ℕ :=
  (chunkExpanded orbitChunk0).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk1).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk2).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk3).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk4).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk5).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk6).filter (fun x ↦ x / 91 == b) ++
  (chunkExpanded orbitChunk7).filter (fun x ↦ x / 91 == b)

private lemma orbitBucket_eq_chunks (b : ℕ) :
    orbitExpanded.filter (fun x ↦ x / 91 == b) = orbitBucketFromChunks b := by
  rw [orbitExpanded_eq_chunks]
  simp only [List.filter_append, orbitBucketFromChunks]

private lemma chunk0_lt_728 :
    (chunkExpanded orbitChunk0).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk1_lt_728 :
    (chunkExpanded orbitChunk1).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk2_lt_728 :
    (chunkExpanded orbitChunk2).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk3_lt_728 :
    (chunkExpanded orbitChunk3).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk4_lt_728 :
    (chunkExpanded orbitChunk4).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk5_lt_728 :
    (chunkExpanded orbitChunk5).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk6_lt_728 :
    (chunkExpanded orbitChunk6).all (fun x ↦ decide (x < 728)) = true := rfl
private lemma chunk7_lt_728 :
    (chunkExpanded orbitChunk7).all (fun x ↦ decide (x < 728)) = true := rfl

private lemma bucket0_len : (orbitBucketFromChunks 0).length = 91 := rfl
private lemma bucket1_len : (orbitBucketFromChunks 1).length = 91 := rfl
private lemma bucket2_len : (orbitBucketFromChunks 2).length = 91 := rfl
private lemma bucket3_len : (orbitBucketFromChunks 3).length = 91 := rfl
private lemma bucket4_len : (orbitBucketFromChunks 4).length = 91 := rfl
private lemma bucket5_len : (orbitBucketFromChunks 5).length = 91 := rfl
private lemma bucket6_len : (orbitBucketFromChunks 6).length = 91 := rfl
private lemma bucket7_len : (orbitBucketFromChunks 7).length = 91 := rfl

private lemma bucket0_mem :
    (List.range' 0 91).all (fun x ↦ (orbitBucketFromChunks 0).elem x) = true := rfl
private lemma bucket1_mem :
    (List.range' 91 91).all (fun x ↦ (orbitBucketFromChunks 1).elem x) = true := rfl
private lemma bucket2_mem :
    (List.range' 182 91).all (fun x ↦ (orbitBucketFromChunks 2).elem x) = true := rfl
private lemma bucket3_mem :
    (List.range' 273 91).all (fun x ↦ (orbitBucketFromChunks 3).elem x) = true := rfl
private lemma bucket4_mem :
    (List.range' 364 91).all (fun x ↦ (orbitBucketFromChunks 4).elem x) = true := rfl
private lemma bucket5_mem :
    (List.range' 455 91).all (fun x ↦ (orbitBucketFromChunks 5).elem x) = true := rfl
private lemma bucket6_mem :
    (List.range' 546 91).all (fun x ↦ (orbitBucketFromChunks 6).elem x) = true := rfl
private lemma bucket7_mem :
    (List.range' 637 91).all (fun x ↦ (orbitBucketFromChunks 7).elem x) = true := rfl

private lemma perm_of_nodup_subset_len {l₁ : List ℕ} {s : ℕ}
    (hlen : l₁.length = 91)
    (hsub : (List.range' s 91).all (fun x ↦ l₁.elem x) = true) :
    l₁.Perm (List.range' s 91) := by
  have hsub' : List.range' s 91 ⊆ l₁ := fun x hx ↦
    List.mem_of_elem_eq_true (List.all_eq_true.mp hsub x hx)
  exact ((List.subperm_of_subset List.nodup_range' hsub').perm_of_length_le
    (by rw [hlen, List.length_range'])).symm

private lemma perm_cons_append_mid (x : ℕ) (l₁ l₂ : List ℕ) :
    (x :: (l₁ ++ l₂)).Perm (l₁ ++ x :: l₂) := by
  have h := List.perm_append_comm_assoc [x] l₁ l₂
  simpa using h

private lemma perm_cons_append_step {x : ℕ} {a l₁ l₂ : List ℕ}
    (h : (x :: l₁).Perm l₂) : (x :: (a ++ l₁)).Perm (a ++ l₂) :=
  (perm_cons_append_mid x a l₁).trans (h.append_left a)

private lemma list_perm_buckets8 : ∀ (xs : List ℕ), (∀ x ∈ xs, x < 728) →
    xs.Perm (xs.filter (fun x ↦ x / 91 == 0) ++ xs.filter (fun x ↦ x / 91 == 1) ++
      xs.filter (fun x ↦ x / 91 == 2) ++ xs.filter (fun x ↦ x / 91 == 3) ++
      xs.filter (fun x ↦ x / 91 == 4) ++ xs.filter (fun x ↦ x / 91 == 5) ++
      xs.filter (fun x ↦ x / 91 == 6) ++ xs.filter (fun x ↦ x / 91 == 7))
  | [], _ => by simp
  | x :: xs, hxs => by
    have hx : x < 728 := hxs x List.mem_cons_self
    have ih := list_perm_buckets8 xs (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
    have hdiv : x / 91 < 8 := by omega
    have hb0 : (x / 91 == 0) = decide (x / 91 = 0) := rfl
    have hb1 : (x / 91 == 1) = decide (x / 91 = 1) := rfl
    have hb2 : (x / 91 == 2) = decide (x / 91 = 2) := rfl
    have hb3 : (x / 91 == 3) = decide (x / 91 = 3) := rfl
    have hb4 : (x / 91 == 4) = decide (x / 91 = 4) := rfl
    have hb5 : (x / 91 == 5) = decide (x / 91 = 5) := rfl
    have hb6 : (x / 91 == 6) = decide (x / 91 = 6) := rfl
    have hb7 : (x / 91 == 7) = decide (x / 91 = 7) := rfl
    have hgoal : (x :: xs).Perm
        (x :: (xs.filter (fun y ↦ y / 91 == 0) ++ (xs.filter (fun y ↦ y / 91 == 1) ++
          (xs.filter (fun y ↦ y / 91 == 2) ++ (xs.filter (fun y ↦ y / 91 == 3) ++
            (xs.filter (fun y ↦ y / 91 == 4) ++ (xs.filter (fun y ↦ y / 91 == 5) ++
              (xs.filter (fun y ↦ y / 91 == 6) ++ xs.filter (fun y ↦ y / 91 == 7))))))))) := by
      simpa only [List.append_assoc] using ih.cons x
    simp only [List.filter_cons, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    interval_cases hd : x / 91 <;>
      simp only [decide_eq_true_eq, Nat.reduceEqDiff, ↓reduceIte, List.append_assoc]
    · exact hgoal
    · exact hgoal.trans (perm_cons_append_mid x _ _)
    · exact hgoal.trans (perm_cons_append_step (perm_cons_append_mid x _ _))
    · exact hgoal.trans
        (perm_cons_append_step (perm_cons_append_step (perm_cons_append_mid x _ _)))
    · exact hgoal.trans
        (perm_cons_append_step (perm_cons_append_step
          (perm_cons_append_step (perm_cons_append_mid x _ _))))
    · exact hgoal.trans
        (perm_cons_append_step (perm_cons_append_step
          (perm_cons_append_step (perm_cons_append_step (perm_cons_append_mid x _ _)))))
    · exact hgoal.trans
        (perm_cons_append_step (perm_cons_append_step
          (perm_cons_append_step (perm_cons_append_step
            (perm_cons_append_step (perm_cons_append_mid x _ _))))))
    · exact hgoal.trans
        (perm_cons_append_step (perm_cons_append_step
          (perm_cons_append_step (perm_cons_append_step
            (perm_cons_append_step (perm_cons_append_step (perm_cons_append_mid x _ _)))))))

/-- `List.range 728` is a permutation of the expanded Frobenius orbits `orbitExpanded`. -/
lemma range_perm_orbitExpanded : (List.range 728).Perm orbitExpanded := by
  have hall_lt : orbitExpanded.all (fun x ↦ decide (x < 728)) = true := by
    rw [orbitExpanded_eq_chunks]
    simp only [List.all_append, chunk0_lt_728, chunk1_lt_728, chunk2_lt_728, chunk3_lt_728,
      chunk4_lt_728, chunk5_lt_728, chunk6_lt_728, chunk7_lt_728, Bool.and_self]
  have hlt : ∀ x ∈ orbitExpanded, x < 728 := fun x hx ↦
    decide_eq_true_eq.mp (List.all_eq_true.mp hall_lt x hx)
  have hb0 : (orbitExpanded.filter (fun x ↦ x / 91 == 0)).Perm (List.range' 0 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket0_len bucket0_mem
  have hb1 : (orbitExpanded.filter (fun x ↦ x / 91 == 1)).Perm (List.range' 91 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket1_len bucket1_mem
  have hb2 : (orbitExpanded.filter (fun x ↦ x / 91 == 2)).Perm (List.range' 182 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket2_len bucket2_mem
  have hb3 : (orbitExpanded.filter (fun x ↦ x / 91 == 3)).Perm (List.range' 273 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket3_len bucket3_mem
  have hb4 : (orbitExpanded.filter (fun x ↦ x / 91 == 4)).Perm (List.range' 364 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket4_len bucket4_mem
  have hb5 : (orbitExpanded.filter (fun x ↦ x / 91 == 5)).Perm (List.range' 455 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket5_len bucket5_mem
  have hb6 : (orbitExpanded.filter (fun x ↦ x / 91 == 6)).Perm (List.range' 546 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket6_len bucket6_mem
  have hb7 : (orbitExpanded.filter (fun x ↦ x / 91 == 7)).Perm (List.range' 637 91) := by
    rw [orbitBucket_eq_chunks]
    exact perm_of_nodup_subset_len bucket7_len bucket7_mem
  have hall := (list_perm_buckets8 orbitExpanded hlt).trans
    ((((((((hb0.append hb1).append hb2).append hb3).append hb4).append hb5).append hb6).append hb7))
  have hcat : List.range' 0 91 ++ List.range' 91 91 ++ List.range' 182 91 ++ List.range' 273 91 ++
      List.range' 364 91 ++ List.range' 455 91 ++ List.range' 546 91 ++ List.range' 637 91 =
      List.range 728 := by
    have h01 : List.range' 0 91 ++ List.range' 91 91 = List.range' 0 182 :=
      List.range'_append (s := 0) (m := 91) (n := 91) (step := 1)
    have h02 : List.range' 0 182 ++ List.range' 182 91 = List.range' 0 273 :=
      List.range'_append (s := 0) (m := 182) (n := 91) (step := 1)
    have h03 : List.range' 0 273 ++ List.range' 273 91 = List.range' 0 364 :=
      List.range'_append (s := 0) (m := 273) (n := 91) (step := 1)
    have h04 : List.range' 0 364 ++ List.range' 364 91 = List.range' 0 455 :=
      List.range'_append (s := 0) (m := 364) (n := 91) (step := 1)
    have h05 : List.range' 0 455 ++ List.range' 455 91 = List.range' 0 546 :=
      List.range'_append (s := 0) (m := 455) (n := 91) (step := 1)
    have h06 : List.range' 0 546 ++ List.range' 546 91 = List.range' 0 637 :=
      List.range'_append (s := 0) (m := 546) (n := 91) (step := 1)
    have h07 : List.range' 0 637 ++ List.range' 637 91 = List.range' 0 728 :=
      List.range'_append (s := 0) (m := 637) (n := 91) (step := 1)
    rw [h01, h02, h03, h04, h05, h06, h07, ← List.range_eq_range']
  rw [hcat] at hall
  exact hall.symm

/-- Componentwise sum of two six-entry frequency histograms. -/
def addHist6 (a b : Hist6) : Hist6 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

/-- Unfolding definition of `addHist6`. -/
lemma addHist6_def (a b : Hist6) :
    addHist6 a b =
      (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
       a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2) :=
  rfl

/-- Checks balance `#1 = #2` and accumulates orbit sizes by `corrDiffInt` across `xs`. -/
def checkOrbitList : List (ℕ × ℕ) → Bool × Hist6
  | [] => (true, (0, 0, 0, 0, 0, 0))
  | (r, sz) :: rest =>
    let res := checkOrbitList rest
    let c := corrCounts r
    let v : ℤ := (c.1 : ℤ) - (c.2.1 : ℤ)
    (res.1 && (c.2.1 == c.2.2),
     (if v = -28 then res.2.1 + sz else res.2.1,
      if v = -1 then res.2.2.1 + sz else res.2.2.1,
      if v = 26 then res.2.2.2.1 + sz else res.2.2.2.1,
      if v = 53 then res.2.2.2.2.1 + sz else res.2.2.2.2.1,
      if v = 80 then res.2.2.2.2.2.1 + sz else res.2.2.2.2.2.1,
      if v = 107 then res.2.2.2.2.2.2 + sz else res.2.2.2.2.2.2))

/-- Evaluation of `checkOrbitList` on the empty list. -/
@[simp]
lemma checkOrbitList_nil :
    checkOrbitList [] = (true, (0, 0, 0, 0, 0, 0)) :=
  rfl

/-- Evaluation of `checkOrbitList` on a cons cell. -/
lemma checkOrbitList_cons (r sz : ℕ) (rest : List (ℕ × ℕ)) :
    checkOrbitList ((r, sz) :: rest) =
      let res := checkOrbitList rest
      let c := corrCounts r
      let v : ℤ := (c.1 : ℤ) - (c.2.1 : ℤ)
      (res.1 && (c.2.1 == c.2.2),
       (if v = -28 then res.2.1 + sz else res.2.1,
        if v = -1 then res.2.2.1 + sz else res.2.2.1,
        if v = 26 then res.2.2.2.1 + sz else res.2.2.2.1,
        if v = 53 then res.2.2.2.2.1 + sz else res.2.2.2.2.1,
        if v = 80 then res.2.2.2.2.2.1 + sz else res.2.2.2.2.2.1,
        if v = 107 then res.2.2.2.2.2.2 + sz else res.2.2.2.2.2.2)) :=
  rfl

/-- Verification of orbit chunk 0. -/
lemma checkOrbitChunk0_ok :
    checkOrbitList orbitChunk0 = (true, (30, 36, 24, 0, 1, 0)) := rfl

/-- Verification of orbit chunk 1. -/
lemma checkOrbitChunk1_ok :
    checkOrbitList orbitChunk1 = (true, (24, 21, 24, 24, 0, 0)) := rfl

end Papers.arxiv_1105_2783
