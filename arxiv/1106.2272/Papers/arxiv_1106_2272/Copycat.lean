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

public import Papers.arxiv_1106_2272.GameSemantics
import Mathlib.Computability.Primrec.List

/-!
# Leaf Addresses, Game Projections, and Primitive-Recursive Copycat HPMs

This module establishes the binary-tree address machinery for **CL6**-formulas and constructs
the explicit primitive-recursive copycat Hard-Play Machine (`CoL.copycatHPM`) used to prove
soundness of **CL6** and **CL2** in Computability Logic.

## Main definitions

- `Papers.arxiv_1106_2272.CoL.PrefixIncomp`: pairwise prefix-incomparability of bitstring
  addresses (`Move`).
- `Papers.arxiv_1106_2272.CoL.stripAddrMove`: single-move prefix stripping along an address.
- `Papers.arxiv_1106_2272.CoL.genLeaves`: list of `(addr, polarity, atom)` triples for all
  general literal occurrences in a **CL6**-formula.
- `Papers.arxiv_1106_2272.CoL.copyMove`, `CoL.copyOut`, `CoL.allEnds`, `CoL.copycatHPM`:
  primitive-recursive copycat Hard-Play Machine synchronizing paired leaf addresses.

## Main results

- `Papers.arxiv_1106_2272.CoL.genLeaves_pairwise_prefixIncomp`: all general literal addresses
  in a formula are pairwise prefix-incomparable.
- `Papers.arxiv_1106_2272.CoL.evalGame_legalPos_at_leaf`,
  `CoL.evalGame_legalPos_append_at_leaf`, `CoL.evalGame_isLegalRun_at_leaf`: leaf-projection
  legality theorems for `evalGame I F.toCL2`.
- `Papers.arxiv_1106_2272.CoL.copycat_isDelay_left`, `CoL.copycat_isDelay_right`: delay
  invariants between paired leaf projections of a `copycatHPM` run.
-/

universe u v

public section

namespace Papers.arxiv_1106_2272

namespace CoL

/-! ### Prefix-incomparable addresses and address filtering -/

/-- Two bitstring addresses `u` and `v` are prefix-incomparable if neither is a prefix of the
other. -/
def PrefixIncomp (u v : Move) : Prop :=
  ¬ (u <+: v) ∧ ¬ (v <+: u)

theorem prefixIncomp_iff (u v : Move) :
    PrefixIncomp u v ↔ ¬ (u <+: v) ∧ ¬ (v <+: u) := by rfl

theorem PrefixIncomp.symm {u v : Move} (h : PrefixIncomp u v) : PrefixIncomp v u :=
  ⟨h.2, h.1⟩

theorem PrefixIncomp.ne {u v : Move} (h : PrefixIncomp u v) : u ≠ v := by
  rintro rfl
  exact h.1 (List.prefix_refl u)

theorem PrefixIncomp.cons_same (b : Bool) {u v : Move} (h : PrefixIncomp u v) :
    PrefixIncomp (b :: u) (b :: v) := by
  refine ⟨fun h1 ↦ h.1 ?_, fun h2 ↦ h.2 ?_⟩
  · simpa using h1
  · simpa using h2

theorem PrefixIncomp.cons_diff {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) (u v : Move) :
    PrefixIncomp (b₁ :: u) (b₂ :: v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩; injection ht with h; exact hb h
  · rintro ⟨t, ht⟩; injection ht with h; exact hb h.symm

theorem PrefixIncomp.not_both_prefix {u v m : Move} (h : PrefixIncomp u v)
    (hu : u <+: m) (hv : v <+: m) : False := by
  rcases hu with ⟨tu, rfl⟩
  rcases hv with ⟨tv, htv⟩
  rcases List.append_eq_append_iff.mp htv with ⟨a, rfl, _⟩ | ⟨a, rfl, _⟩
  · exact h.2 ⟨a, rfl⟩
  · exact h.1 ⟨a, rfl⟩

theorem take_eq_iff_prefix (u m : Move) : m.take u.length = u ↔ u <+: m := by
  constructor
  · intro h
    refine ⟨m.drop u.length, ?_⟩
    conv_rhs => rw [← List.take_append_drop u.length m]
    rw [h]
  · rintro ⟨t, rfl⟩
    exact List.take_left

theorem drop_of_prefix_append (u rest : Move) : (u ++ rest).drop u.length = rest :=
  List.drop_left

/-- Single-move address filter: strips prefix `addr` from moves starting with `addr`. -/
def stripAddrMove (addr : List Bool) (lm : LabMove) : Option LabMove :=
  if lm.2.take addr.length = addr then some (lm.1, lm.2.drop addr.length) else none

theorem stripAddrMove_eq_some_iff (addr : List Bool) (lm lm' : LabMove) :
    stripAddrMove addr lm = some lm' ↔
      lm.2.take addr.length = addr ∧ lm' = (lm.1, lm.2.drop addr.length) := by
  unfold stripAddrMove
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

@[simp]
theorem stripAddrMove_nil (lm : LabMove) : stripAddrMove [] lm = some lm := by
  rcases lm with ⟨p, m⟩
  simp [stripAddrMove]

theorem stripAddrMove_cons (b : Bool) (rest : List Bool) (lm : LabMove) :
    stripAddrMove (b :: rest) lm = (stripPrefixMove b lm).bind (stripAddrMove rest) := by
  rcases lm with ⟨p, m⟩
  cases m with
  | nil => simp [stripAddrMove, stripPrefixMove_nil]
  | cons b' ms =>
      by_cases hb : b' = b
      · subst hb
        simp [stripAddrMove, stripPrefixMove_cons]
      · simp [stripAddrMove, stripPrefixMove_cons, hb]

theorem posFilterAddr_eq_filterMap (addr : List Bool) (pos : Position) :
    posFilterAddr addr pos = pos.filterMap (stripAddrMove addr) := by
  induction addr generalizing pos with
  | nil =>
      rw [posFilterAddr_nil]
      simp
  | cons b rest ih =>
      rw [posFilterAddr_cons, ih, posFilterPrefix_eq_filterMap, List.filterMap_filterMap]
      congr 1; funext lm
      exact (stripAddrMove_cons b rest lm).symm

theorem run_filterAddr_eq_filterMap (addr : List Bool) (r : Run) :
    r.filterAddr addr = r.filterMap (stripAddrMove addr) := by
  induction addr generalizing r with
  | nil =>
      rw [Run.filterAddr_nil]
      apply Run.ext; funext j
      by_cases hj : ∃ n, j < ((r.prefixPos n).filterMap (stripAddrMove [])).length
      · obtain ⟨n, hn⟩ := hj
        rw [Run.filterMap_nth_eq_of_lt _ r hn]
        have hmap : (r.prefixPos n).filterMap (stripAddrMove []) = r.prefixPos n := by simp
        rw [hmap] at hn ⊢
        rw [r.prefixPos_getElem?]
        have hlt : j < n := lt_of_lt_of_le hn (r.prefixPos_length_le n)
        simp [hlt]
      · push Not at hj
        rw [(Run.filterMap_nth_eq_none_iff _ r j).mpr hj]
        have hle := hj (j + 1)
        have hmap : (r.prefixPos (j + 1)).filterMap (stripAddrMove []) = r.prefixPos (j + 1) := by
          simp
        rw [hmap] at hle
        cases h : r.nth j with
        | none => rfl
        | some lm =>
            have hlen : (r.prefixPos (j + 1)).length = j + 1 := by
              have := r.prefixPos_succ_some h
              have hprev : (r.prefixPos j).length = j := by
                by_contra hne
                have hlt : (r.prefixPos j).length < j :=
                  lt_of_le_of_ne (r.prefixPos_length_le j) hne
                have hnone : r.nth (r.prefixPos j).length = none := by
                  have hge := r.prefixPos_getElem? j (r.prefixPos j).length
                  simp only [hlt, ↓reduceIte] at hge
                  rw [← hge, List.getElem?_eq_none (le_refl _)]
                have := r.none_of_le (Nat.le_of_lt hlt) hnone
                rw [h] at this; cases this
              rw [this, List.length_append, hprev]; simp
            omega
  | cons b rest ih =>
      rw [Run.filterAddr_cons, ih, Run.filterPrefix_eq_filterMap, Run.filterMap_comp]
      congr 1; funext lm
      exact (stripAddrMove_cons b rest lm).symm

theorem run_filterAddr_append (u v : List Bool) (r : Run) :
    r.filterAddr (u ++ v) = (r.filterAddr u).filterAddr v := by
  induction u generalizing r with
  | nil => simp
  | cons b rest ih => simp [ih]

theorem run_filterAddr_append_singleton (u : List Bool) (b : Bool) (r : Run) :
    r.filterAddr (u ++ [b]) = (r.filterAddr u).filterPrefix b := by
  rw [run_filterAddr_append]; simp

theorem posFilterAddr_append_singleton (u : List Bool) (b : Bool) (pos : Position) :
    posFilterAddr (u ++ [b]) pos = posFilterPrefix b (posFilterAddr u pos) := by
  induction u generalizing pos with
  | nil => simp
  | cons c rest ih => simp [ih]

theorem posFilterAddr_singleton_append (u : List Bool) (p : Player) (m : Move) :
    posFilterAddr u [(p, u ++ m)] = [(p, m)] := by
  rw [posFilterAddr_eq_filterMap]
  simp [stripAddrMove]

theorem posFilterAddr_singleton_of_prefixIncomp {u v : List Bool} (h : PrefixIncomp u v)
    (p : Player) (m : Move) :
    posFilterAddr u [(p, v ++ m)] = [] := by
  rw [posFilterAddr_eq_filterMap]
  simp only [List.filterMap_cons, List.filterMap_nil, stripAddrMove]
  split_ifs with hpref
  · exact False.elim (h.not_both_prefix ((take_eq_iff_prefix u (v ++ m)).mp hpref) ⟨m, rfl⟩)
  · rfl

theorem run_filterAddr_prefixPos_eq (addr : List Bool) (r : Run) (n : ℕ) :
    (r.filterAddr addr).prefixPos (posFilterAddr addr (r.prefixPos n)).length =
      posFilterAddr addr (r.prefixPos n) := by
  rw [run_filterAddr_eq_filterMap, posFilterAddr_eq_filterMap]
  exact r.filterMap_prefixPos_eq (stripAddrMove addr) n

theorem filter_posFilterAddr_eq (q : Player) (addr : List Bool) (pos : Position) :
    (posFilterAddr addr pos).filter (fun lm ↦ decide (lm.1 = q)) =
      posFilterAddr addr (pos.filter (fun lm ↦ decide (lm.1 = q))) := by
  rw [posFilterAddr_eq_filterMap, posFilterAddr_eq_filterMap]
  induction pos with
  | nil => rfl
  | cons lm rest ih =>
      rcases lm with ⟨p, m⟩
      by_cases hpref : m.take addr.length = addr <;> by_cases hp : p = q <;>
        simp [stripAddrMove, hpref, hp, ih]

/-! ### General literal leaf addresses of a CL6-formula -/

/-- All general literal occurrences `(addr, polarity, atom)` in a **CL6**-formula, together with
their binary-tree path addresses (`false` = left, `true` = right). -/
def genLeaves {Gen : Type u} {Elem : Type v} : Formula Gen Elem → List (Move × Bool × Gen)
  | .top | .bot | .elemLit _ _ => []
  | .genLit b P => [([], b, P)]
  | .and A B | .or A B =>
      (genLeaves A).map (fun x ↦ (false :: x.1, x.2)) ++
      (genLeaves B).map (fun x ↦ (true :: x.1, x.2))

@[simp]
theorem genLeaves_top {Gen : Type u} {Elem : Type v} :
    genLeaves (.top : Formula Gen Elem) = [] := by rfl

@[simp]
theorem genLeaves_bot {Gen : Type u} {Elem : Type v} :
    genLeaves (.bot : Formula Gen Elem) = [] := by rfl

@[simp]
theorem genLeaves_elemLit {Gen : Type u} {Elem : Type v} (b : Bool) (p : Elem) :
    genLeaves (.elemLit b p : Formula Gen Elem) = [] := by rfl

@[simp]
theorem genLeaves_genLit {Gen : Type u} {Elem : Type v} (b : Bool) (P : Gen) :
    genLeaves (.genLit b P : Formula Gen Elem) = [([], b, P)] := by rfl

@[simp]
theorem genLeaves_and {Gen : Type u} {Elem : Type v} (A B : Formula Gen Elem) :
    genLeaves (.and A B) =
      (genLeaves A).map (fun x ↦ (false :: x.1, x.2)) ++
      (genLeaves B).map (fun x ↦ (true :: x.1, x.2)) := by rfl

@[simp]
theorem genLeaves_or {Gen : Type u} {Elem : Type v} (A B : Formula Gen Elem) :
    genLeaves (.or A B) =
      (genLeaves A).map (fun x ↦ (false :: x.1, x.2)) ++
      (genLeaves B).map (fun x ↦ (true :: x.1, x.2)) := by rfl

/-- All leaf addresses occurring in `genLeaves F` are pairwise prefix-incomparable. -/
theorem genLeaves_pairwise_prefixIncomp {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) :
    List.Pairwise PrefixIncomp ((genLeaves F).map Prod.fst) := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit _ _ => simp
  | and A B ihA ihB | or A B ihA ihB =>
      simp only [genLeaves_and, genLeaves_or, List.map_append, List.map_map]
      have hA : List.Pairwise PrefixIncomp (((genLeaves A).map Prod.fst).map (false :: ·)) := by
        rw [List.pairwise_map]
        exact ihA.imp (fun h ↦ h.cons_same false)
      have hB : List.Pairwise PrefixIncomp (((genLeaves B).map Prod.fst).map (true :: ·)) := by
        rw [List.pairwise_map]
        exact ihB.imp (fun h ↦ h.cons_same true)
      have hmapA : (List.map (Prod.fst ∘ fun x : Move × Bool × Gen ↦ (false :: x.1, x.2))
          (genLeaves A)) = ((genLeaves A).map Prod.fst).map (false :: ·) := by
        rw [List.map_map]; rfl
      have hmapB : (List.map (Prod.fst ∘ fun x : Move × Bool × Gen ↦ (true :: x.1, x.2))
          (genLeaves B)) = ((genLeaves B).map Prod.fst).map (true :: ·) := by
        rw [List.map_map]; rfl
      rw [hmapA, hmapB, List.pairwise_append]
      refine ⟨hA, hB, fun u hu v hv ↦ ?_⟩
      rcases List.mem_map.mp hu with ⟨u', _, rfl⟩
      rcases List.mem_map.mp hv with ⟨v', _, rfl⟩
      exact PrefixIncomp.cons_diff (by decide) u' v'

theorem genLeaves_map_fst_nodup {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) :
    ((genLeaves F).map Prod.fst).Nodup :=
  (genLeaves_pairwise_prefixIncomp F).imp (fun h ↦ h.ne)

theorem genLeaves_eq_of_same_addr {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {u : Move} {b₁ b₂ : Bool} {P₁ P₂ : Gen}
    (h1 : (u, b₁, P₁) ∈ genLeaves F) (h2 : (u, b₂, P₂) ∈ genLeaves F) :
    b₁ = b₂ ∧ P₁ = P₂ := by
  induction F generalizing u with
  | top | bot | elemLit _ _ => simp at h1
  | genLit b P =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at h1 h2
      exact ⟨h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩
  | and A B ihA ihB | or A B ihA ihB =>
      simp only [genLeaves_and, genLeaves_or, List.mem_append, List.mem_map] at h1 h2
      rcases h1 with ⟨⟨u₁, b₁', P₁'⟩, hA1, heq1⟩ | ⟨⟨u₁, b₁', P₁'⟩, hB1, heq1⟩
      · injection heq1 with hu1 hrest1; injection hrest1 with hb1 hP1; subst hb1 hP1
        rcases h2 with ⟨⟨u₂, b₂', P₂'⟩, hA2, heq2⟩ | ⟨⟨u₂, b₂', P₂'⟩, hB2, heq2⟩
        · injection heq2 with hu2 hrest2; injection hrest2 with hb2 hP2; subst hb2 hP2
          rw [← hu1] at hu2; injection hu2 with _ hu12; subst hu12
          exact ihA hA1 hA2
        · injection heq2 with hu2 _; rw [← hu1] at hu2; cases hu2
      · injection heq1 with hu1 hrest1; injection hrest1 with hb1 hP1; subst hb1 hP1
        rcases h2 with ⟨⟨u₂, b₂', P₂'⟩, hA2, heq2⟩ | ⟨⟨u₂, b₂', P₂'⟩, hB2, heq2⟩
        · injection heq2 with hu2 _; rw [← hu1] at hu2; cases hu2
        · injection heq2 with hu2 hrest2; injection hrest2 with hb2 hP2; subst hb2 hP2
          rw [← hu1] at hu2; injection hu2 with _ hu12; subst hu12
          exact ihB hB1 hB2

theorem genLeaves_count_pos {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    (F : Formula Gen Elem) (R : Gen) :
    ((genLeaves F).filter (fun x ↦ decide (x.2 = (true, R)))).length = F.posCount R := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b P =>
      cases b with
      | true => by_cases hP : P = R <;> simp [hP]
      | false => simp
  | and A B ihA ihB | or A B ihA ihB =>
      simp only [genLeaves_and, genLeaves_or, List.filter_append, List.length_append,
        List.filter_map, List.length_map, Formula.posCount_and, Formula.posCount_or]
      exact congrArg₂ (· + ·) ihA ihB

theorem genLeaves_count_neg {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    (F : Formula Gen Elem) (R : Gen) :
    ((genLeaves F).filter (fun x ↦ decide (x.2 = (false, R)))).length = F.negCount R := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b P =>
      cases b with
      | true => simp
      | false => by_cases hP : P = R <;> simp [hP]
  | and A B ihA ihB | or A B ihA ihB =>
      simp only [genLeaves_and, genLeaves_or, List.filter_append, List.length_append,
        List.filter_map, List.length_map, Formula.negCount_and, Formula.negCount_or]
      exact congrArg₂ (· + ·) ihA ihB

theorem genLeaves_unique_of_posCount_le_one {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {F : Formula Gen Elem} {R : Gen} (h1 : F.posCount R ≤ 1) {u₁ u₂ : Move}
    (hu₁ : (u₁, true, R) ∈ genLeaves F) (hu₂ : (u₂, true, R) ∈ genLeaves F) :
    u₁ = u₂ := by
  have hlen : ((genLeaves F).filter (fun x ↦ decide (x.2 = (true, R)))).length ≤ 1 := by
    rw [genLeaves_count_pos]; exact h1
  have hm₁ : (u₁, true, R) ∈ (genLeaves F).filter (fun x ↦ decide (x.2 = (true, R))) :=
    List.mem_filter.mpr ⟨hu₁, by simp⟩
  have hm₂ : (u₂, true, R) ∈ (genLeaves F).filter (fun x ↦ decide (x.2 = (true, R))) :=
    List.mem_filter.mpr ⟨hu₂, by simp⟩
  cases h : (genLeaves F).filter (fun x ↦ decide (x.2 = (true, R))) with
  | nil => rw [h] at hm₁; cases hm₁
  | cons a rest =>
      rw [h] at hlen hm₁ hm₂
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [List.mem_singleton] at hm₁ hm₂
          exact (Prod.mk.inj (hm₁.trans hm₂.symm)).1

theorem genLeaves_unique_of_negCount_le_one {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {F : Formula Gen Elem} {R : Gen} (h1 : F.negCount R ≤ 1) {v₁ v₂ : Move}
    (hv₁ : (v₁, false, R) ∈ genLeaves F) (hv₂ : (v₂, false, R) ∈ genLeaves F) :
    v₁ = v₂ := by
  have hlen : ((genLeaves F).filter (fun x ↦ decide (x.2 = (false, R)))).length ≤ 1 := by
    rw [genLeaves_count_neg]; exact h1
  have hm₁ : (v₁, false, R) ∈ (genLeaves F).filter (fun x ↦ decide (x.2 = (false, R))) :=
    List.mem_filter.mpr ⟨hv₁, by simp⟩
  have hm₂ : (v₂, false, R) ∈ (genLeaves F).filter (fun x ↦ decide (x.2 = (false, R))) :=
    List.mem_filter.mpr ⟨hv₂, by simp⟩
  cases h : (genLeaves F).filter (fun x ↦ decide (x.2 = (false, R))) with
  | nil => rw [h] at hm₁; cases hm₁
  | cons a rest =>
      rw [h] at hlen hm₁ hm₂
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [List.mem_singleton] at hm₁ hm₂
          exact (Prod.mk.inj (hm₁.trans hm₂.symm)).1

theorem genLeaves_subst_mem_of_genLit {Gen : Type u} {Elem : Type v} {T : Formula Gen Elem}
    {σ : Subst Gen Elem} {u : Move} {b : Bool} {R P : Gen}
    (hu : (u, b, R) ∈ genLeaves T) (hσR : σ R = .genLit true P) :
    (u, b, P) ∈ genLeaves (T.subst σ) := by
  induction T generalizing u with
  | top | bot | elemLit _ _ => simp at hu
  | genLit b' R' =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl, rfl⟩
      cases b
      · simp [Formula.subst_genLit_false, hσR, Formula.neg_genLit]
      · simp [Formula.subst_genLit_true, hσR]
  | and A B ihA ihB | or A B ihA ihB =>
      simp only [genLeaves_and, genLeaves_or, List.mem_append, List.mem_map] at hu
      simp only [Formula.subst_and, Formula.subst_or, genLeaves_and, genLeaves_or,
        List.mem_append, List.mem_map]
      rcases hu with ⟨⟨u', b', R'⟩, hA, heq⟩ | ⟨⟨u', b', R'⟩, hB, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hR'; subst hu' hb' hR'
        left; exact ⟨(u', b', P), ihA hA, rfl⟩
      · injection heq with hu' hrest; injection hrest with hb' hR'; subst hu' hb' hR'
        right; exact ⟨(u', b', P), ihB hB, rfl⟩

/-! ### Legality of positions and runs at formula leaves -/

/-- If `pos` is legal in `evalGame I F.toCL2` and `(u, b, P) ∈ genLeaves F`, then the projection
`posFilterAddr u pos` is legal in the leaf game (`I.gen P` or `(I.gen P).neg`). -/
theorem evalGame_legalPos_at_leaf {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    {F : Formula Gen Elem} {pos : Position} (hleg : (evalGame I F.toCL2).legalPos pos)
    {u : Move} {b : Bool} {P : Gen} (hu : (u, b, P) ∈ genLeaves F) :
    (if b then I.gen P else (I.gen P).neg).legalPos (posFilterAddr u pos) := by
  induction F generalizing pos u with
  | top | bot | elemLit _ _ => simp at hu
  | genLit b' P' =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl, rfl⟩
      rw [posFilterAddr_nil]
      cases b <;> simpa [Formula.toCL2_genLit] using hleg
  | and A B ihA ihB =>
      rw [Formula.toCL2_and, evalGame_and, StaticGame.parAnd_legalPos_iff] at hleg
      simp only [genLeaves_and, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hA, heq⟩ | ⟨⟨u', b', P'⟩, hB, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons]; exact ihA hleg.2.1 hA
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons]; exact ihB hleg.2.2 hB
  | or A B ihA ihB =>
      rw [Formula.toCL2_or, evalGame_or, StaticGame.parOr_legalPos_iff] at hleg
      simp only [genLeaves_or, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hA, heq⟩ | ⟨⟨u', b', P'⟩, hB, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons]; exact ihA hleg.2.1 hA
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons]; exact ihB hleg.2.2 hB

/-- Appending a move `(p, u ++ m)` at a general literal leaf `(u, b, P) ∈ genLeaves F` preserves
legality in `evalGame I F.toCL2` whenever it preserves legality in the leaf game. -/
theorem evalGame_legalPos_append_at_leaf {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    {F : Formula Gen Elem} {pos : Position} (hleg : (evalGame I F.toCL2).legalPos pos)
    {u : Move} {b : Bool} {P : Gen} (hu : (u, b, P) ∈ genLeaves F)
    {p : Player} {m : Move}
    (hleaf : (if b then I.gen P else (I.gen P).neg).legalPos
      (posFilterAddr u pos ++ [(p, m)])) :
    (evalGame I F.toCL2).legalPos (pos ++ [(p, u ++ m)]) := by
  induction F generalizing pos u with
  | top | bot | elemLit _ _ => simp at hu
  | genLit b' P' =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl, rfl⟩
      rw [posFilterAddr_nil] at hleaf
      cases b <;> simpa [Formula.toCL2_genLit] using hleaf
  | and A B ihA ihB =>
      rw [Formula.toCL2_and, evalGame_and, StaticGame.parAnd_legalPos_iff] at hleg ⊢
      simp only [genLeaves_and, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hA, heq⟩ | ⟨⟨u', b', P'⟩, hB, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons] at hleaf
        refine ⟨?_, ?_, ?_⟩
        · intro lm hlm
          rw [List.mem_append, List.mem_singleton] at hlm
          rcases hlm with hlm | rfl
          · exact hleg.1 lm hlm
          · simp
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simp only [↓reduceIte]
          exact ihA hleg.2.1 hA hleaf
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simpa using hleg.2.2
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons] at hleaf
        refine ⟨?_, ?_, ?_⟩
        · intro lm hlm
          rw [List.mem_append, List.mem_singleton] at hlm
          rcases hlm with hlm | rfl
          · exact hleg.1 lm hlm
          · simp
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simpa using hleg.2.1
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simp only [↓reduceIte]
          exact ihB hleg.2.2 hB hleaf
  | or A B ihA ihB =>
      rw [Formula.toCL2_or, evalGame_or, StaticGame.parOr_legalPos_iff] at hleg ⊢
      simp only [genLeaves_or, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hA, heq⟩ | ⟨⟨u', b', P'⟩, hB, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons] at hleaf
        refine ⟨?_, ?_, ?_⟩
        · intro lm hlm
          rw [List.mem_append, List.mem_singleton] at hlm
          rcases hlm with hlm | rfl
          · exact hleg.1 lm hlm
          · simp
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simp only [↓reduceIte]
          exact ihA hleg.2.1 hA hleaf
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simpa using hleg.2.2
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [posFilterAddr_cons] at hleaf
        refine ⟨?_, ?_, ?_⟩
        · intro lm hlm
          rw [List.mem_append, List.mem_singleton] at hlm
          rcases hlm with hlm | rfl
          · exact hleg.1 lm hlm
          · simp
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simpa using hleg.2.1
        · rw [posFilterPrefix_append, List.cons_append, posFilterPrefix_singleton_cons]
          simp only [↓reduceIte]
          exact ihB hleg.2.2 hB hleaf

/-- If `r` is a legal run of `evalGame I F.toCL2`, then `r.filterAddr u` is legal at every general
literal leaf `(u, b, P) ∈ genLeaves F`. -/
theorem evalGame_isLegalRun_at_leaf {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    {F : Formula Gen Elem} {r : Run} (hleg : (evalGame I F.toCL2).IsLegalRun r)
    {u : Move} {b : Bool} {P : Gen} (hu : (u, b, P) ∈ genLeaves F) :
    (if b then I.gen P else (I.gen P).neg).IsLegalRun (r.filterAddr u) := by
  induction F generalizing r u with
  | top | bot | elemLit _ _ => simp at hu
  | genLit b' P' =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl, rfl⟩
      rw [Run.filterAddr_nil]
      cases b <;> simpa [Formula.toCL2_genLit] using hleg
  | and A B ihA ihB =>
      rw [Formula.toCL2_and, evalGame_and] at hleg
      have ⟨hA, hB⟩ := StaticGame.parAnd_isLegalRun_components _ _ hleg
      simp only [genLeaves_and, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hmem, heq⟩ | ⟨⟨u', b', P'⟩, hmem, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [Run.filterAddr_cons]; exact ihA hA hmem
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [Run.filterAddr_cons]; exact ihB hB hmem
  | or A B ihA ihB =>
      rw [Formula.toCL2_or, evalGame_or] at hleg
      have ⟨hA, hB⟩ := StaticGame.parOr_isLegalRun_components _ _ hleg
      simp only [genLeaves_or, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨⟨u', b', P'⟩, hmem, heq⟩ | ⟨⟨u', b', P'⟩, hmem, heq⟩
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [Run.filterAddr_cons]; exact ihA hA hmem
      · injection heq with hu' hrest; injection hrest with hb' hP'; subst hu' hb' hP'
        rw [Run.filterAddr_cons]; exact ihB hB hmem

/-! ### Explicit primitive-recursive copycat HPM -/

/-- Translate a move by swapping prefixes `(u, v)` according to `pairs`. -/
def copyMove : List (Move × Move) → Move → Option Move
  | [], _ => none
  | (u, v) :: rest, m =>
      if m.take u.length = u then some (v ++ m.drop u.length)
      else if m.take v.length = v then some (u ++ m.drop v.length)
      else copyMove rest m

/-- Single-move copycat output on a labeled move. -/
def copyOut (pairs : List (Move × Move)) (lm : LabMove) : Option LabMove :=
  if lm.1 = .env then (copyMove pairs lm.2).map (fun m' ↦ (.machine, m')) else none

/-- Flat list of all endpoints occurring in `pairs`. -/
def allEnds (pairs : List (Move × Move)) : List Move :=
  pairs.flatMap fun uv ↦ [uv.1, uv.2]

@[simp]
theorem allEnds_nil : allEnds [] = [] := by rfl

@[simp]
theorem allEnds_cons (u v : Move) (rest : List (Move × Move)) :
    allEnds ((u, v) :: rest) = u :: v :: allEnds rest := by rfl

theorem mem_allEnds_iff (w : Move) (pairs : List (Move × Move)) :
    w ∈ allEnds pairs ↔ ∃ u v, (u, v) ∈ pairs ∧ (w = u ∨ w = v) := by
  simp [allEnds]

private theorem primrec_copyMove (pairs : List (Move × Move)) : Primrec (copyMove pairs) := by
  induction pairs with
  | nil => exact Primrec.const none
  | cons uv rest ih =>
      rcases uv with ⟨u, v⟩
      have htake_u : Primrec (fun m : Move ↦ m.take u.length) :=
        Primrec.list_take.comp (Primrec.const u.length) Primrec.id
      have hcond_u : PrimrecPred (fun m : Move ↦ m.take u.length = u) :=
        Primrec.eq.comp htake_u (Primrec.const u)
      have hval_u : Primrec (fun m : Move ↦ some (v ++ m.drop u.length)) :=
        Primrec.option_some.comp (Primrec.list_append.comp (Primrec.const v)
          (Primrec.list_drop.comp (Primrec.const u.length) Primrec.id))
      have htake_v : Primrec (fun m : Move ↦ m.take v.length) :=
        Primrec.list_take.comp (Primrec.const v.length) Primrec.id
      have hcond_v : PrimrecPred (fun m : Move ↦ m.take v.length = v) :=
        Primrec.eq.comp htake_v (Primrec.const v)
      have hval_v : Primrec (fun m : Move ↦ some (u ++ m.drop v.length)) :=
        Primrec.option_some.comp (Primrec.list_append.comp (Primrec.const u)
          (Primrec.list_drop.comp (Primrec.const v.length) Primrec.id))
      exact Primrec.ite hcond_u hval_u (Primrec.ite hcond_v hval_v ih)

/-- Transition function of the copycat HPM: scans `pos` at cursor `s`, advancing `s` by `1` per
observed move and echoing any `.env`-move matching a pair in `pairs`. -/
def copycatStep (pairs : List (Move × Move)) (_ : ℕ) (s : ℕ) (pos : Position) :
    ℕ × Option Move :=
  match pos[s]? with
  | none => (s, none)
  | some lm => if lm.1 = .env then (s + 1, copyMove pairs lm.2) else (s + 1, none)

/-- Explicit primitive-recursive copycat Hard-Play Machine synchronizing paired addresses. -/
def copycatHPM (pairs : List (Move × Move)) : HPM where
  step := copycatStep pairs
  computable_step := by
    have hs : Primrec (fun x : ℕ × ℕ × Position ↦ x.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hpos : Primrec (fun x : ℕ × ℕ × Position ↦ x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hget : Primrec (fun x : ℕ × ℕ × Position ↦ x.2.2[x.2.1]?) :=
      Primrec.list_getElem?.comp hpos hs
    have hnone : Primrec (fun x : ℕ × ℕ × Position ↦ (x.2.1, (none : Option Move))) :=
      Primrec.pair hs (Primrec.const none)
    have hsome : Primrec₂ (fun (x : ℕ × ℕ × Position) (lm : LabMove) ↦
        if lm.1 = .env then (x.2.1 + 1, copyMove pairs lm.2) else (x.2.1 + 1, none)) := by
      have hcond : PrimrecPred (fun p : (ℕ × ℕ × Position) × LabMove ↦ p.2.1 = Player.env) :=
        Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const Player.env)
      have hs1 : Primrec (fun p : (ℕ × ℕ × Position) × LabMove ↦ p.1.2.1 + 1) :=
        Primrec.succ.comp (hs.comp Primrec.fst)
      have hthen : Primrec (fun p : (ℕ × ℕ × Position) × LabMove ↦
          (p.1.2.1 + 1, copyMove pairs p.2.2)) :=
        Primrec.pair hs1 ((primrec_copyMove pairs).comp (Primrec.snd.comp Primrec.snd))
      have helse : Primrec (fun p : (ℕ × ℕ × Position) × LabMove ↦
          (p.1.2.1 + 1, (none : Option Move))) :=
        Primrec.pair hs1 (Primrec.const none)
      exact Primrec.ite hcond hthen helse
    exact (Primrec.of_eq (Primrec.option_casesOn hget hnone hsome) fun x ↦ by
      rcases x with ⟨e, s, pos⟩
      simp only [copycatStep]
      cases pos[s]? <;> rfl).to_comp

theorem copyOut_machine (pairs : List (Move × Move)) (m : Move) :
    copyOut pairs (.machine, m) = none := by
  simp [copyOut]

theorem copyOut_env_iff (pairs : List (Move × Move)) (lm : LabMove) (m : Move) :
    copyOut pairs lm = some (.machine, m) ↔ lm.1 = .env ∧ copyMove pairs lm.2 = some m := by
  rcases lm with ⟨q, m₀⟩
  cases q with
  | machine => simp [copyOut]
  | env => simp [copyOut]

theorem copyMove_eq_some_iff_pair {pairs : List (Move × Move)} {m m' : Move}
    (h : copyMove pairs m = some m') :
    ∃ u v rest, (u, v) ∈ pairs ∧
      ((m = u ++ rest ∧ m' = v ++ rest) ∨ (m = v ++ rest ∧ m' = u ++ rest)) := by
  induction pairs with
  | nil => simp [copyMove] at h
  | cons ab rest_p ih =>
      rcases ab with ⟨a, b⟩
      simp only [copyMove] at h
      split_ifs at h with ha hb
      · injection h with heq
        refine ⟨a, b, m.drop a.length, List.mem_cons_self, Or.inl ⟨?_, heq.symm⟩⟩
        have := (List.take_append_drop a.length m).symm
        rwa [ha] at this
      · injection h with heq
        refine ⟨a, b, m.drop b.length, List.mem_cons_self, Or.inr ⟨?_, heq.symm⟩⟩
        have := (List.take_append_drop b.length m).symm
        rwa [hb] at this
      · obtain ⟨u, v, rest, hmem, hcase⟩ := ih h
        exact ⟨u, v, rest, List.mem_cons_of_mem _ hmem, hcase⟩

private theorem swap_pairs_invariants {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs)) :
    (∀ m, copyMove (pairs.map Prod.swap) m = copyMove pairs m) ∧
    List.Pairwise PrefixIncomp (allEnds (pairs.map Prod.swap)) ∧
    copycatHPM (pairs.map Prod.swap) = copycatHPM pairs := by
  have hcm : ∀ m, copyMove (pairs.map Prod.swap) m = copyMove pairs m := by
    intro m
    induction pairs with
    | nil => rfl
    | cons ab rest ih =>
        rcases ab with ⟨a, b⟩
        simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
          List.pairwise_cons] at hpw
        rcases hpw with ⟨ha, _, hrest⟩
        have hinc : PrefixIncomp a b := ha b (by simp)
        simp only [List.map_cons, Prod.swap_prod_mk, copyMove]
        by_cases h1 : m.take a.length = a
        · have h2 : m.take b.length ≠ b := fun h2 ↦
            hinc.not_both_prefix ((take_eq_iff_prefix a m).mp h1) ((take_eq_iff_prefix b m).mp h2)
          simp [h1, h2]
        · by_cases h2 : m.take b.length = b
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte]; exact ih hrest
  have hpw' : List.Pairwise PrefixIncomp (allEnds (pairs.map Prod.swap)) := by
    clear hcm
    induction pairs with
    | nil => simp [allEnds]
    | cons ab rest ih =>
        rcases ab with ⟨a, b⟩
        simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
          List.pairwise_cons] at hpw
        rcases hpw with ⟨ha, hb, hrest⟩
        simp only [List.map_cons, Prod.swap_prod_mk, allEnds, List.flatMap_cons,
          List.cons_append, List.nil_append, List.pairwise_cons]
        have hmem_iff : ∀ w, w ∈ allEnds (rest.map Prod.swap) ↔ w ∈ allEnds rest := by
          intro w
          simp only [allEnds, List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨⟨x, y⟩, ⟨⟨x', y'⟩, hxy, heq⟩, hw⟩
            injection heq with h1 h2; subst h1 h2
            refine ⟨(x', y'), hxy, ?_⟩; simpa [or_comm] using hw
          · rintro ⟨⟨x, y⟩, hxy, hw⟩
            refine ⟨(y, x), ⟨(x, y), hxy, rfl⟩, ?_⟩; simpa [or_comm] using hw
        refine ⟨?_, ?_, ih hrest⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact (ha b (by simp)).symm
          · exact hb w ((hmem_iff w).mp hw')
        · intro w hw
          exact ha w (List.mem_cons_of_mem b ((hmem_iff w).mp hw))
  have hHPM : copycatHPM (pairs.map Prod.swap) = copycatHPM pairs := by
    apply HPM.ext; funext e s pos; simp [copycatHPM, copycatStep, hcm]
  exact ⟨hcm, hpw', hHPM⟩

private theorem copyMove_prefix_right {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (m : Move) :
    copyMove pairs (v ++ m) = some (u ++ m) := by
  induction pairs with
  | nil => cases hmem
  | cons ab rest ih =>
      rcases ab with ⟨a, b⟩
      simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
        List.pairwise_cons] at hpw
      rcases hpw with ⟨ha, hb, hrest⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · injection heq with hau hbv; subst hau hbv
        have hinc : PrefixIncomp u v := ha v (by simp)
        have hnu : (v ++ m).take u.length ≠ u := fun h ↦
          hinc.not_both_prefix ((take_eq_iff_prefix u (v ++ m)).mp h) ⟨m, rfl⟩
        simp [copyMove, hnu]
      · have hv_in : v ∈ allEnds rest := List.mem_flatMap.mpr ⟨(u, v), hmem', by simp⟩
        have hinc_a : PrefixIncomp a v := ha v (List.mem_cons_of_mem b hv_in)
        have hinc_b : PrefixIncomp b v := hb v hv_in
        have hna : (v ++ m).take a.length ≠ a := fun h ↦
          hinc_a.not_both_prefix ((take_eq_iff_prefix a (v ++ m)).mp h) ⟨m, rfl⟩
        have hnb : (v ++ m).take b.length ≠ b := fun h ↦
          hinc_b.not_both_prefix ((take_eq_iff_prefix b (v ++ m)).mp h) ⟨m, rfl⟩
        simp only [copyMove, hna, hnb, ↓reduceIte]
        exact ih hrest hmem'

private theorem stripAddrMove_bind_copyOut_left {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (lm : LabMove) :
    (copyOut pairs lm).bind (stripAddrMove u) =
      if lm.1 = .env then (stripAddrMove v lm).map LabMove.neg else none := by
  rcases lm with ⟨q, m⟩
  by_cases hq : q = .env
  · subst hq
    simp only [copyOut, ↓reduceIte]
    cases hcm : copyMove pairs m with
    | none =>
        simp only [Option.map_none, Option.bind_none, stripAddrMove]
        split_ifs with hpref
        · rcases (take_eq_iff_prefix v m).mp hpref with ⟨rest, rfl⟩
          rw [copyMove_prefix_right hpw hmem rest] at hcm; cases hcm
        · rfl
    | some m' =>
        simp only [Option.map_some, Option.bind_some]
        obtain ⟨a, b, rest, hab, hcase⟩ := copyMove_eq_some_iff_pair hcm
        have hinc_pair : ∀ w₁ w₂ : Move, w₁ ∈ allEnds pairs → w₂ ∈ allEnds pairs →
            w₁ ≠ w₂ → PrefixIncomp w₁ w₂ := by
          intro w₁ w₂ hw₁ hw₂ hne
          clear hcm hab hcase hmem
          induction pairs with
          | nil => cases hw₁
          | cons xy tl ih =>
              rcases xy with ⟨x, y⟩
              simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
                List.pairwise_cons, List.mem_cons] at hpw hw₁ hw₂
              rcases hpw with ⟨hx, hy, htl⟩
              rcases hw₁ with rfl | rfl | hw₁' <;> rcases hw₂ with rfl | rfl | hw₂'
              · exact False.elim (hne rfl)
              · exact hx w₂ (by simp)
              · exact hx w₂ (by right; exact hw₂')
              · exact (hx w₁ (by simp)).symm
              · exact False.elim (hne rfl)
              · exact hy w₂ hw₂'
              · exact (hx w₁ (by right; exact hw₁')).symm
              · exact (hy w₁ hw₁').symm
              · exact ih htl hw₁' hw₂'
        have hnodup : (allEnds pairs).Nodup := hpw.imp (fun h ↦ h.ne)
        have hdisj_sides : ∀ {x₁ y₁ x₂ y₂ : Move}, (x₁, y₁) ∈ pairs → (x₂, y₂) ∈ pairs →
            x₁ ≠ y₂ := by
          intro x₁ y₁ x₂ y₂ h1 h2 hxy
          subst hxy
          clear hcm hab hcase hinc_pair hmem hpw
          induction pairs with
          | nil => cases h1
          | cons pq tl ih =>
              rcases pq with ⟨p, q⟩
              simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
                List.nodup_cons] at hnodup
              rcases hnodup with ⟨hp, hq', htl⟩
              simp only [List.mem_cons] at h1 h2
              rcases h1 with he1 | h1' <;> rcases h2 with he2 | h2'
              · injection he1 with h1a _; injection he2 with _ h2b; subst h1a h2b
                exact hp (by simp)
              · injection he1 with h1a _; rw [← h1a] at hp
                exact hp (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(x₂, x₁), h2', by simp⟩))
              · injection he2 with _ h2b; rw [← h2b] at hq'
                exact hq' (List.mem_flatMap.mpr ⟨(x₁, y₁), h1', by simp⟩)
              · exact ih htl h1' h2'
        have huniq_left : ∀ {x y₁ y₂ : Move}, (x, y₁) ∈ pairs → (x, y₂) ∈ pairs → y₁ = y₂ := by
          intro x y₁ y₂ h1 h2
          clear hcm hab hcase hinc_pair hdisj_sides hmem hpw
          induction pairs with
          | nil => cases h1
          | cons pq tl ih =>
              rcases pq with ⟨p, q⟩
              simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
                List.nodup_cons] at hnodup
              rcases hnodup with ⟨hp, _, htl⟩
              simp only [List.mem_cons] at h1 h2
              rcases h1 with he1 | h1' <;> rcases h2 with he2 | h2'
              · injection he1 with _ h1b; injection he2 with _ h2b; exact h1b.trans h2b.symm
              · injection he1 with h1a _; rw [← h1a] at hp
                exact False.elim (hp (List.mem_cons_of_mem _
                  (List.mem_flatMap.mpr ⟨(x, y₂), h2', by simp⟩)))
              · injection he2 with h2a _; rw [← h2a] at hp
                exact False.elim (hp (List.mem_cons_of_mem _
                  (List.mem_flatMap.mpr ⟨(x, y₁), h1', by simp⟩)))
              · exact ih htl h1' h2'
        have huniq_right : ∀ {x₁ x₂ y : Move}, (x₁, y) ∈ pairs → (x₂, y) ∈ pairs → x₁ = x₂ := by
          intro x₁ x₂ y h1 h2
          clear hcm hab hcase hinc_pair hdisj_sides huniq_left hmem hpw
          induction pairs with
          | nil => cases h1
          | cons pq tl ih =>
              rcases pq with ⟨p, q⟩
              simp only [allEnds, List.flatMap_cons, List.cons_append, List.nil_append,
                List.nodup_cons] at hnodup
              rcases hnodup with ⟨_, hq', htl⟩
              simp only [List.mem_cons] at h1 h2
              rcases h1 with he1 | h1' <;> rcases h2 with he2 | h2'
              · injection he1 with h1a _; injection he2 with h2a _; exact h1a.trans h2a.symm
              · injection he1 with _ h1b; rw [← h1b] at hq'
                exact False.elim (hq' (List.mem_flatMap.mpr ⟨(x₂, y), h2', by simp⟩))
              · injection he2 with _ h2b; rw [← h2b] at hq'
                exact False.elim (hq' (List.mem_flatMap.mpr ⟨(x₁, y), h1', by simp⟩))
              · exact ih htl h1' h2'
        have hu_in : u ∈ allEnds pairs := List.mem_flatMap.mpr ⟨(u, v), hmem, by simp⟩
        have hv_in : v ∈ allEnds pairs := List.mem_flatMap.mpr ⟨(u, v), hmem, by simp⟩
        have ha_in : a ∈ allEnds pairs := List.mem_flatMap.mpr ⟨(a, b), hab, by simp⟩
        have hb_in : b ∈ allEnds pairs := List.mem_flatMap.mpr ⟨(a, b), hab, by simp⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hbu : b ≠ u := (hdisj_sides hmem hab).symm
          have hav : a ≠ v := hdisj_sides hab hmem
          have hnu : (b ++ rest).take u.length ≠ u := fun h ↦
            (hinc_pair b u hb_in hu_in hbu).not_both_prefix ⟨rest, rfl⟩
              ((take_eq_iff_prefix u (b ++ rest)).mp h)
          have hnv : (a ++ rest).take v.length ≠ v := fun h ↦
            (hinc_pair a v ha_in hv_in hav).not_both_prefix ⟨rest, rfl⟩
              ((take_eq_iff_prefix v (a ++ rest)).mp h)
          simp [stripAddrMove, hnu, hnv]
        · by_cases hau : a = u
          · subst hau
            have hbv : b = v := huniq_left hab hmem
            subst hbv
            simp only [stripAddrMove, List.take_left, List.drop_left, ↓reduceIte, Option.map_some,
              Option.some.injEq]
            apply Prod.ext <;> simp
          · have hbv : b ≠ v := fun h ↦ hau (huniq_right (h ▸ hab) hmem)
            have hnu : (a ++ rest).take u.length ≠ u := fun h ↦
              (hinc_pair a u ha_in hu_in hau).not_both_prefix ⟨rest, rfl⟩
                ((take_eq_iff_prefix u (a ++ rest)).mp h)
            have hnv : (b ++ rest).take v.length ≠ v := fun h ↦
              (hinc_pair b v hb_in hv_in hbv).not_both_prefix ⟨rest, rfl⟩
                ((take_eq_iff_prefix v (b ++ rest)).mp h)
            simp [stripAddrMove, hnu, hnv]
  · simp [copyOut, hq]

theorem posFilterAddr_filterMap_copyOut_left {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (pos : Position) :
    posFilterAddr u (pos.filterMap (copyOut pairs)) =
      ((posFilterAddr v pos).filter (fun lm ↦ decide (lm.1 = .env))).map LabMove.neg := by
  rw [posFilterAddr_eq_filterMap, List.filterMap_filterMap, posFilterAddr_eq_filterMap]
  induction pos with
  | nil => simp
  | cons lm rest ih =>
      rw [List.filterMap_cons, List.filterMap_cons, stripAddrMove_bind_copyOut_left hpw hmem lm]
      rcases lm with ⟨q, m⟩
      by_cases hq : q = .env
      · subst hq
        cases hs : stripAddrMove v (.env, m) with
        | none => simp [ih]
        | some lm' =>
            have hq' : lm'.1 = .env := by
              simp only [stripAddrMove] at hs
              split_ifs at hs with hpref
              injection hs with heq; rw [← heq]
            simp [hq', ih]
      · cases hs : stripAddrMove v (q, m) with
        | none => simp [hq, ih]
        | some lm' =>
            have hq' : lm'.1 ≠ .env := by
              simp only [stripAddrMove] at hs
              split_ifs at hs with hpref
              injection hs with heq; rw [← heq]; exact hq
            simp [hq, hq', ih]

theorem posFilterAddr_filterMap_copyOut_right {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (pos : Position) :
    posFilterAddr v (pos.filterMap (copyOut pairs)) =
      ((posFilterAddr u pos).filter (fun lm ↦ decide (lm.1 = .env))).map LabMove.neg := by
  have ⟨hcm, hpw', _⟩ := swap_pairs_invariants hpw
  have hco : pos.filterMap (copyOut (pairs.map Prod.swap)) = pos.filterMap (copyOut pairs) := by
    congr 1; funext lm; simp [copyOut, hcm]
  rw [← hco]
  exact posFilterAddr_filterMap_copyOut_left hpw' (List.mem_map.mpr ⟨(u, v), hmem, rfl⟩) pos

/-! ### Fundamental copycat run invariants -/

private theorem copycat_runState_invariant (pairs : List (Move × Move)) (env : ℕ → Option Move)
    (t : ℕ) :
    let st := (copycatHPM pairs).runState 0 env t
    st.1 ≤ st.2.length ∧
    st.2.filter (fun lm : LabMove ↦ decide (lm.1 = .machine)) =
      (st.2.take st.1).filterMap (copyOut pairs) ∧
    ∀ N, (st.2.take N).filter (fun lm : LabMove ↦ decide (lm.1 = .machine)) <+:
      (st.2.take N).filterMap (copyOut pairs) := by
  induction t with
  | zero => simp [HPM.runState_zero]
  | succ t ih =>
      dsimp only at ih ⊢
      rcases ih with ⟨hs_le, hfilt, hpref⟩
      set st := (copycatHPM pairs).runState 0 env t
      rw [HPM.runState_succ]
      change let out := copycatStep pairs 0 st.1 st.2
        let pos₁ : Position := match out.2 with
          | none => st.2 | some m => st.2 ++ [(Player.machine, m)]
        let pos₂ : Position := match env t with
          | none => pos₁ | some m => pos₁ ++ [(Player.env, m)]
        out.1 ≤ pos₂.length ∧
        pos₂.filter (fun lm : LabMove ↦ decide (lm.1 = Player.machine)) =
          (pos₂.take out.1).filterMap (copyOut pairs) ∧
        ∀ N, (pos₂.take N).filter (fun lm : LabMove ↦ decide (lm.1 = Player.machine)) <+:
          (pos₂.take N).filterMap (copyOut pairs)
      have hstep_env : ∀ (s' : ℕ) (pos₁ : Position),
          s' ≤ pos₁.length →
          pos₁.filter (fun lm : LabMove ↦ decide (lm.1 = .machine)) =
            (pos₁.take s').filterMap (copyOut pairs) →
          (∀ N, (pos₁.take N).filter (fun lm : LabMove ↦ decide (lm.1 = .machine)) <+:
            (pos₁.take N).filterMap (copyOut pairs)) →
          let pos₂ : Position := match env t with
            | none => pos₁ | some m => pos₁ ++ [(Player.env, m)]
          s' ≤ pos₂.length ∧
          pos₂.filter (fun lm : LabMove ↦ decide (lm.1 = Player.machine)) =
            (pos₂.take s').filterMap (copyOut pairs) ∧
          ∀ N, (pos₂.take N).filter (fun lm : LabMove ↦ decide (lm.1 = Player.machine)) <+:
            (pos₂.take N).filterMap (copyOut pairs) := by
        intro s' pos₁ hs1 hf1 hp1
        cases env t with
        | none => exact ⟨hs1, hf1, hp1⟩
        | some em =>
            refine ⟨by simp; omega, ?_, ?_⟩
            · rw [List.filter_append, List.take_append_of_le_length hs1]
              simpa using hf1
            · intro N
              by_cases hN : N ≤ pos₁.length
              · rw [List.take_append_of_le_length hN]; exact hp1 N
              · have htake : (pos₁ ++ [(Player.env, em)]).take N = pos₁ ++ [(Player.env, em)] :=
                  List.take_of_length_le (by simp; omega)
                rw [htake, List.filter_append, List.filterMap_append]
                simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq, reduceCtorEq,
                  ↓reduceIte, List.append_nil]
                have := hp1 pos₁.length
                rw [List.take_length] at this
                exact this.trans (List.prefix_append _ _)
      unfold copycatStep
      cases hget : st.2[st.1]? with
      | none =>
          dsimp only
          exact hstep_env st.1 st.2 hs_le hfilt hpref
      | some lm =>
          have hlt : st.1 < st.2.length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hget; cases hget
          have htake_succ : st.2.take (st.1 + 1) = st.2.take st.1 ++ [lm] := by
            rw [List.take_add_one, hget]; simp
          by_cases hq : lm.1 = .env
          · simp only [hq, ↓reduceIte]
            cases hcm : copyMove pairs lm.2 with
            | none =>
                dsimp only
                apply hstep_env (st.1 + 1) st.2 (by omega)
                · rw [htake_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                    ← hfilt]
                  simp [copyOut, hq, hcm]
                · exact hpref
            | some m' =>
                dsimp only
                have hfilt1 : (st.2 ++ [(Player.machine, m')]).filter
                    (fun lm : LabMove ↦ decide (lm.1 = Player.machine)) =
                    ((st.2 ++ [(Player.machine, m')]).take (st.1 + 1)).filterMap
                      (copyOut pairs) := by
                  rw [List.filter_append, List.take_append_of_le_length (by omega),
                    htake_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                    ← hfilt]
                  simp [copyOut, hq, hcm]
                apply hstep_env (st.1 + 1) (st.2 ++ [(Player.machine, m')]) (by simp; omega) hfilt1
                intro N
                by_cases hN : N ≤ st.2.length
                · rw [List.take_append_of_le_length hN]; exact hpref N
                · have htake : (st.2 ++ [(Player.machine, m')]).take N =
                      st.2 ++ [(Player.machine, m')] :=
                    List.take_of_length_le (by simp; omega)
                  rw [htake, hfilt1]
                  exact list_filterMap_prefix (copyOut pairs)
                    (List.take_prefix (st.1 + 1) (st.2 ++ [(Player.machine, m')]))
          · simp only [hq, ↓reduceIte]
            apply hstep_env (st.1 + 1) st.2 (by omega)
            · rw [htake_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
                ← hfilt]
              simp [copyOut, hq]
            · exact hpref

private theorem copycat_liveness (pairs : List (Move × Move)) (env : ℕ → Option Move)
    {t₀ k : ℕ} (hk : k < ((copycatHPM pairs).runState 0 env t₀).2.length) :
    k + 1 ≤ ((copycatHPM pairs).runState 0 env (t₀ + (k + 1))).1 := by
  suffices ∀ d, min (k + 1) (((copycatHPM pairs).runState 0 env t₀).1 + d) ≤
      ((copycatHPM pairs).runState 0 env (t₀ + d)).1 by
    have := this (k + 1); omega
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      conv_rhs => rw [← Nat.add_assoc, HPM.runState_succ]
      set st := (copycatHPM pairs).runState 0 env (t₀ + d)
      have hlen : k < st.2.length := lt_of_lt_of_le hk
        (((copycatHPM pairs).runState_prefix_of_le 0 env (Nat.le_add_right t₀ d)).length_le)
      change min (k + 1) (((copycatHPM pairs).runState 0 env t₀).1 + (d + 1)) ≤
        (copycatStep pairs 0 st.1 st.2).1
      by_cases hdone : k + 1 ≤ st.1
      · cases h : st.2[st.1]? with
        | none => simp [copycatStep, h]; omega
        | some lm => by_cases hq : lm.1 = .env <;> simp [copycatStep, h, hq] <;> omega
      · have hlt : st.1 < st.2.length := by omega
        have hsome : ∃ lm, st.2[st.1]? = some lm :=
          Option.ne_none_iff_exists'.mp (by rw [ne_eq, List.getElem?_eq_none_iff]; omega)
        rcases hsome with ⟨lm, hlm⟩
        by_cases hq : lm.1 = .env <;> simp [copycatStep, hlm, hq] <;> omega

private theorem playRun_prefixPos_eq_take (M : HPM) (e : ℕ) (env : ℕ → Option Move) (N : ℕ) :
    ∃ t, (M.playRun e env).prefixPos N = (M.runState e env t).2.take N := by
  set r := M.playRun e env
  by_cases hex : ∃ n, n < N ∧ r.nth n = none
  · classical
    have hm := Nat.find_spec hex
    cases hmeq : Nat.find hex with
    | zero =>
        rw [hmeq] at hm
        refine ⟨0, ?_⟩
        rw [r.prefixPos_eq_of_none (Nat.zero_le N) hm.2, Run.prefixPos_zero]; simp
    | succ m' =>
        rw [hmeq] at hm
        have hsome : r.nth m' ≠ none := fun h ↦
          Nat.find_min hex (by omega : m' < Nat.find hex) ⟨by omega, h⟩
        have hex_t : ∃ t, m' < (M.runState e env t).2.length := by
          by_contra hno
          exact hsome ((M.playRun_nth_eq_none_iff e env m').mpr
            (by push Not at hno; exact hno))
        obtain ⟨t, ht⟩ := hex_t
        refine ⟨t, ?_⟩
        apply List.ext_getElem?; intro j
        rw [r.prefixPos_getElem?, List.getElem?_take]
        by_cases hj : j < N
        · simp only [hj, ↓reduceIte]
          by_cases hjm : j < m' + 1
          · exact M.playRun_nth_eq_of_lt e env (by omega)
          · rw [r.none_of_le (by omega) hm.2]
            symm; rw [List.getElem?_eq_none_iff]
            by_contra hlt'
            have hbad := M.playRun_nth_eq_of_lt e env
              (by omega : m' + 1 < (M.runState e env t).2.length)
            rw [hm.2] at hbad
            have hnone' := hbad.symm
            rw [List.getElem?_eq_none_iff] at hnone'
            omega
        · simp [hj]
  · push Not at hex
    cases N with
    | zero => exact ⟨0, by simp [Run.prefixPos_zero]⟩
    | succ N' =>
        have hsome : r.nth N' ≠ none := hex N' (Nat.lt_succ_self N')
        have hex_t : ∃ t, N' < (M.runState e env t).2.length := by
          by_contra hno
          exact hsome ((M.playRun_nth_eq_none_iff e env N').mpr
            (by push Not at hno; exact hno))
        obtain ⟨t, ht⟩ := hex_t
        refine ⟨t, ?_⟩
        apply List.ext_getElem?; intro j
        rw [r.prefixPos_getElem?, List.getElem?_take]
        by_cases hj : j < N' + 1
        · simp only [hj, ↓reduceIte]
          exact M.playRun_nth_eq_of_lt e env (by omega)
        · simp [hj]

private theorem length_filter_machine_add_env (pos : Position) :
    (pos.filter (fun lm : LabMove ↦ decide (lm.1 = .machine))).length +
    (pos.filter (fun lm : LabMove ↦ decide (lm.1 = .env))).length = pos.length := by
  induction pos with
  | nil => rfl
  | cons lm rest ih =>
      rcases lm with ⟨q, m⟩
      cases q <;> simp <;> omega

private theorem exists_prefixPos_prefix_posFilterAddr (u : Move) (r : Run) (m : ℕ) :
    ∃ N, (r.filterAddr u).prefixPos m <+: posFilterAddr u (r.prefixPos N) := by
  cases hlen : ((r.filterAddr u).prefixPos m).length with
  | zero => exact ⟨0, by rw [List.eq_nil_of_length_eq_zero hlen]; exact List.nil_prefix⟩
  | succ len' =>
      have hsome : (r.filterAddr u).nth len' ≠ none := by
        have hlt' : len' < ((r.filterAddr u).prefixPos m).length := by omega
        have hget := (r.filterAddr u).prefixPos_getElem? m len'
        have hlenm : len' < m := lt_of_lt_of_le hlt' ((r.filterAddr u).prefixPos_length_le m)
        simp only [hlenm, ↓reduceIte] at hget
        rw [← hget, ne_eq, List.getElem?_eq_none_iff]; omega
      rw [run_filterAddr_eq_filterMap] at hsome
      have hex' : ∃ N, len' < ((r.prefixPos N).filterMap (stripAddrMove u)).length := by
        by_contra hno; push Not at hno
        exact hsome ((Run.filterMap_nth_eq_none_iff _ r len').mpr hno)
      obtain ⟨N, hN⟩ := hex'
      refine ⟨N, ?_⟩
      rw [← posFilterAddr_eq_filterMap] at hN
      rw [← run_filterAddr_prefixPos_eq u r N]
      rcases le_total m (posFilterAddr u (r.prefixPos N)).length with hmn | hnm
      · exact (r.filterAddr u).prefixPos_prefix_of_le hmn
      · have hpref := (r.filterAddr u).prefixPos_prefix_of_le hnm
        have hlen_eq : ((r.filterAddr u).prefixPos
            (posFilterAddr u (r.prefixPos N)).length).length =
            (posFilterAddr u (r.prefixPos N)).length := by rw [run_filterAddr_prefixPos_eq]
        have hlen_le := hpref.length_le
        have heq := List.IsPrefix.eq_of_length hpref (by omega)
        rw [heq]

theorem copycat_prefixPos_machine_prefix (pairs : List (Move × Move))
    (env : ℕ → Option Move) (N : ℕ) :
    let r := (copycatHPM pairs).playRun 0 env
    (r.prefixPos N).filter (fun lm : LabMove ↦ decide (lm.1 = .machine)) <+:
      (r.prefixPos N).filterMap (copyOut pairs) := by
  obtain ⟨t, ht⟩ := playRun_prefixPos_eq_take (copycatHPM pairs) 0 env N
  dsimp only
  rw [ht]
  exact (copycat_runState_invariant pairs env t).2.2 N

private theorem copycat_playerRun_eq {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (env : ℕ → Option Move) :
    let r := (copycatHPM pairs).playRun 0 env
    (r.filterAddr u).playerRun .machine = ((r.filterAddr v).neg).playerRun .machine := by
  intro r
  have h1 : ∀ N,
      (posFilterAddr u (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .machine)) <+:
        ((posFilterAddr v (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map
          LabMove.neg := by
    intro N
    have hpref := copycat_prefixPos_machine_prefix pairs env N
    have hpa := list_filterMap_prefix (stripAddrMove u) hpref
    rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
      ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_left hpw hmem] at hpa
    exact hpa
  have h2 : ∀ N, ∃ M,
      ((posFilterAddr v (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map LabMove.neg <+:
        (posFilterAddr u (r.prefixPos M)).filter (fun lm ↦ decide (lm.1 = .machine)) := by
    intro N
    obtain ⟨t, ht_eq⟩ := playRun_prefixPos_eq_take (copycatHPM pairs) 0 env N
    have ht : r.prefixPos N <+: ((copycatHPM pairs).runState 0 env t).2 := by
      rw [ht_eq]; exact List.take_prefix _ _
    cases hL : (r.prefixPos N).length with
    | zero =>
        have hnil : r.prefixPos N = [] := List.eq_nil_of_length_eq_zero hL
        exact ⟨0, by rw [hnil]; simp⟩
    | succ L' =>
        have hL_le : L' + 1 ≤ ((copycatHPM pairs).runState 0 env t).2.length := by
          have := ht.length_le; omega
        let t' := t + (L' + 1)
        have hs_ge : L' + 1 ≤ ((copycatHPM pairs).runState 0 env t').1 :=
          copycat_liveness pairs env (by omega : L' < _)
        have hpref_t' : r.prefixPos N <+: ((copycatHPM pairs).runState 0 env t').2 :=
          ht.trans ((copycatHPM pairs).runState_prefix_of_le 0 env (Nat.le_add_right t (L' + 1)))
        have htake_eq : ((copycatHPM pairs).runState 0 env t').2.take (L' + 1) = r.prefixPos N := by
          rcases hpref_t' with ⟨rest, hrest⟩
          rw [← hrest, List.take_append_of_le_length (by omega)]
          exact List.take_of_length_le (by omega)
        have hpref_s : r.prefixPos N <+:
            ((copycatHPM pairs).runState 0 env t').2.take
              ((copycatHPM pairs).runState 0 env t').1 := by
          rw [← htake_eq]
          have := List.take_prefix (L' + 1)
            (((copycatHPM pairs).runState 0 env t').2.take
              ((copycatHPM pairs).runState 0 env t').1)
          rwa [List.take_take, Nat.min_eq_left hs_ge] at this
        have hinv := (copycat_runState_invariant pairs env t').2.1
        have hM_eq : r.prefixPos ((copycatHPM pairs).runState 0 env t').2.length =
            ((copycatHPM pairs).runState 0 env t').2 := by
          apply List.ext_getElem?; intro j
          rw [r.prefixPos_getElem?]
          by_cases hj : j < ((copycatHPM pairs).runState 0 env t').2.length
          · simp only [hj, ↓reduceIte]
            exact (copycatHPM pairs).playRun_nth_eq_of_lt 0 env hj
          · simp only [hj, ↓reduceIte]
            exact (List.getElem?_eq_none (by omega)).symm
        refine ⟨((copycatHPM pairs).runState 0 env t').2.length, ?_⟩
        conv_rhs => rw [hM_eq, filter_posFilterAddr_eq, hinv]
        have hfm := list_filterMap_prefix (copyOut pairs) hpref_s
        have hpa := list_filterMap_prefix (stripAddrMove u) hfm
        rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
          posFilterAddr_filterMap_copyOut_left hpw hmem] at hpa
        exact hpa
  have hkeep_eq : ∀ (q : Player) (pos : Position),
      pos.filterMap (keepPlayerMove q) = pos.filter (fun lm ↦ decide (lm.1 = q)) := by
    intro q pos
    induction pos with
    | nil => rfl
    | cons lm rest ih =>
        rcases lm with ⟨p, m⟩
        rw [List.filterMap_cons, List.filter_cons, ih]
        cases p <;> cases q <;> simp
  have hneg_env : ∀ N,
      (((r.filterAddr v).neg).prefixPos (posFilterAddr v (r.prefixPos N)).length).filterMap
        (keepPlayerMove .machine) =
      ((posFilterAddr v (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map
        LabMove.neg := by
    intro N
    rw [Run.neg_prefixPos, run_filterAddr_prefixPos_eq, hkeep_eq, List.filter_map]
    congr 1; apply List.filter_congr
    intro lm _; simp only [Function.comp_apply, LabMove.neg_fst]; cases lm.1 <;> simp
  have hmach_u : ∀ N,
      ((r.filterAddr u).prefixPos (posFilterAddr u (r.prefixPos N)).length).filterMap
        (keepPlayerMove .machine) =
      (posFilterAddr u (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .machine)) := by
    intro N
    rw [run_filterAddr_prefixPos_eq, hkeep_eq]
  apply Run.ext; funext j
  by_cases hex : ∃ N, j < ((posFilterAddr u (r.prefixPos N)).filter
      (fun lm ↦ decide (lm.1 = .machine))).length
  · obtain ⟨N, hN⟩ := hex
    have hN' : j < (((posFilterAddr v (r.prefixPos N)).filter
        (fun lm ↦ decide (lm.1 = .env))).map LabMove.neg).length :=
      lt_of_lt_of_le hN (h1 N).length_le
    rw [Run.playerRun_eq_filterMap, Run.playerRun_eq_filterMap]
    rw [Run.filterMap_nth_eq_of_lt _ (r.filterAddr u) (by rw [hmach_u]; exact hN)]
    rw [Run.filterMap_nth_eq_of_lt _ (r.filterAddr v).neg (by rw [hneg_env]; exact hN')]
    rw [hmach_u, hneg_env]
    exact list_getElem?_eq_of_prefix (h1 N) hN
  · push Not at hex
    have hL : ((r.filterAddr u).playerRun .machine).nth j = none := by
      rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
      intro m
      by_contra hlt; push Not at hlt
      obtain ⟨N, hN⟩ := exists_prefixPos_prefix_posFilterAddr u r m
      have hle := (list_filterMap_prefix (keepPlayerMove .machine) hN).length_le
      rw [hkeep_eq, hkeep_eq] at hle
      rw [hkeep_eq] at hlt
      have := hex N; omega
    have hR : (((r.filterAddr v).neg).playerRun .machine).nth j = none := by
      rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
      intro m
      by_contra hlt; push Not at hlt
      obtain ⟨N, hN⟩ := exists_prefixPos_prefix_posFilterAddr v r m
      have hN' : ((r.filterAddr v).neg).prefixPos m <+:
          (posFilterAddr v (r.prefixPos N)).map LabMove.neg := by
        rw [Run.neg_prefixPos]; exact hN.map LabMove.neg
      obtain ⟨M, hM⟩ := h2 N
      have hle1 := (list_filterMap_prefix (keepPlayerMove .machine) hN').length_le
      have hfilt_eq : ((posFilterAddr v (r.prefixPos N)).map LabMove.neg).filterMap
          (keepPlayerMove .machine) =
          ((posFilterAddr v (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map
            LabMove.neg := by
        rw [hkeep_eq, List.filter_map]; congr 1; apply List.filter_congr
        intro lm _; simp only [Function.comp_apply, LabMove.neg_fst]; cases lm.1 <;> simp
      rw [hfilt_eq] at hle1
      have hle2 := hM.length_le
      have := hex M; omega
    rw [hL, hR]

/-- Delay invariant for `copycatHPM` in the `v → u` direction: `r.filterAddr u` is a
`.machine`-delay of `(r.filterAddr v).neg`. -/
theorem copycat_isDelay_left {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (env : ℕ → Option Move) :
    let r := (copycatHPM pairs).playRun 0 env
    IsDelay .machine (r.filterAddr v).neg (r.filterAddr u) := by
  intro r
  have hpr_mach : ((r.filterAddr v).neg).playerRun .machine = (r.filterAddr u).playerRun .machine :=
    (copycat_playerRun_eq hpw hmem env).symm
  have hpr_env : ((r.filterAddr v).neg).playerRun .env = (r.filterAddr u).playerRun .env := by
    have ⟨_, hpw', hHPM⟩ := swap_pairs_invariants hpw
    have hmem' : (v, u) ∈ pairs.map Prod.swap := List.mem_map.mpr ⟨(u, v), hmem, rfl⟩
    have hswap :
        (r.filterAddr v).playerRun .machine = ((r.filterAddr u).neg).playerRun .machine := by
      simpa [r, hHPM] using copycat_playerRun_eq hpw' hmem' env
    have := congrArg Run.neg hswap
    simpa [Run.playerRun_neg] using this
  have hcnt_le : ∀ n, (r.filterAddr u).playerCount .machine n ≤
      ((r.filterAddr v).neg).playerCount .machine n := by
    intro n
    set k := (r.filterAddr u).playerCount .machine n
    by_cases hk0 : k = 0
    · omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hkle_len : k ≤ ((r.filterAddr u).prefixPos n).length := by
        rw [show k = (r.filterAddr u).playerCount .machine n from rfl, Run.playerCount_eq_countP]
        exact List.countP_le_length
      have hle_n : k ≤ n := le_trans hkle_len ((r.filterAddr u).prefixPos_length_le n)
      have hexN : ∃ N, k ≤ ((posFilterAddr u (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .machine))).length := by
        obtain ⟨N, hpref⟩ := exists_prefixPos_prefix_posFilterAddr u r n
        refine ⟨N, ?_⟩
        rcases hpref with ⟨t, ht⟩
        rw [← ht, List.filter_append, List.length_append]
        have hkdef : k = (((r.filterAddr u).prefixPos n).filter
            (fun lm ↦ decide (lm.1 = .machine))).length := by
          rw [← List.countP_eq_length_filter, ← Run.playerCount_eq_countP]
        omega
      classical
      have hN_spec : k ≤ ((posFilterAddr u (r.prefixPos (Nat.find hexN))).filter
          (fun lm ↦ decide (lm.1 = .machine))).length := Nat.find_spec hexN
      have hN_len_le : (posFilterAddr u (r.prefixPos (Nat.find hexN))).length ≤ n := by
        by_contra hgt
        push Not at hgt
        cases hNeq : Nat.find hexN with
        | zero => rw [hNeq, Run.prefixPos_zero, posFilterAddr_empty] at hgt; simp at hgt
        | succ N' =>
            have hstep_len : (posFilterAddr u (r.prefixPos (N' + 1))).length ≤
                (posFilterAddr u (r.prefixPos N')).length + 1 := by
              cases hrN : r.nth N' with
              | none => rw [r.prefixPos_succ_none hrN]; omega
              | some lm =>
                  rw [r.prefixPos_succ_some hrN, posFilterAddr_append, List.length_append]
                  have h1 : (posFilterAddr u [lm]).length ≤ 1 := by
                    rw [posFilterAddr_eq_filterMap, List.filterMap_cons, List.filterMap_nil]
                    cases stripAddrMove u lm <;> simp
                  omega
            rw [hNeq] at hgt
            have hge_n : n ≤ (posFilterAddr u (r.prefixPos N')).length := by omega
            have hpref_n : (r.filterAddr u).prefixPos n <+: posFilterAddr u (r.prefixPos N') := by
              rw [← run_filterAddr_prefixPos_eq u r N']
              exact (r.filterAddr u).prefixPos_prefix_of_le hge_n
            have hge_k : k ≤ ((posFilterAddr u (r.prefixPos N')).filter
                (fun lm ↦ decide (lm.1 = .machine))).length := by
              rcases hpref_n with ⟨t, ht⟩
              rw [← ht, List.filter_append, List.length_append]
              have hkdef : k = (((r.filterAddr u).prefixPos n).filter
                  (fun lm ↦ decide (lm.1 = .machine))).length := by
                rw [← List.countP_eq_length_filter, ← Run.playerCount_eq_countP]
              omega
            exact Nat.find_min hexN (by omega : N' < Nat.find hexN) hge_k
      set N := Nat.find hexN
      have hu_part := length_filter_machine_add_env (posFilterAddr u (r.prefixPos N))
      have hu_env_le : ((posFilterAddr u (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .env))).length ≤ n - k := by omega
      have hcopy_u : (posFilterAddr u (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .machine)) <+:
          ((posFilterAddr v (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map
            LabMove.neg := by
        have h := list_filterMap_prefix (stripAddrMove u)
          (copycat_prefixPos_machine_prefix pairs env N)
        rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
          ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_left hpw hmem] at h
        exact h
      have hv_env_ge : k ≤ ((posFilterAddr v (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .env))).length := by
        have := hcopy_u.length_le; rw [List.length_map] at this; omega
      have hcopy_v : (posFilterAddr v (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .machine)) <+:
          ((posFilterAddr u (r.prefixPos N)).filter (fun lm ↦ decide (lm.1 = .env))).map
            LabMove.neg := by
        have h := list_filterMap_prefix (stripAddrMove v)
          (copycat_prefixPos_machine_prefix pairs env N)
        rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
          ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_right hpw hmem] at h
        exact h
      have hv_mach_le : ((posFilterAddr v (r.prefixPos N)).filter
          (fun lm ↦ decide (lm.1 = .machine))).length ≤ n - k := by
        have := hcopy_v.length_le; rw [List.length_map] at this; omega
      have hexN' : ∃ M, k ≤ ((posFilterAddr v (r.prefixPos M)).filter
          (fun lm ↦ decide (lm.1 = .env))).length := ⟨N, hv_env_ge⟩
      have hN'_spec : k ≤ ((posFilterAddr v (r.prefixPos (Nat.find hexN'))).filter
          (fun lm ↦ decide (lm.1 = .env))).length := Nat.find_spec hexN'
      have hN'_le_N : Nat.find hexN' ≤ N := Nat.find_min' hexN' hv_env_ge
      have hv_env_eq : ((posFilterAddr v (r.prefixPos (Nat.find hexN'))).filter
          (fun lm ↦ decide (lm.1 = .env))).length = k := by
        cases hN'eq : Nat.find hexN' with
        | zero =>
            rw [hN'eq, Run.prefixPos_zero, posFilterAddr_empty] at hN'_spec
            simp at hN'_spec; omega
        | succ M' =>
            have hlt_k : ((posFilterAddr v (r.prefixPos M')).filter
                (fun lm ↦ decide (lm.1 = .env))).length < k := by
              by_contra hge
              exact Nat.find_min hexN' (by omega : M' < Nat.find hexN') (by omega)
            have hstep : ((posFilterAddr v (r.prefixPos (M' + 1))).filter
                (fun lm ↦ decide (lm.1 = .env))).length ≤
                ((posFilterAddr v (r.prefixPos M')).filter
                  (fun lm ↦ decide (lm.1 = .env))).length + 1 := by
              cases hrM : r.nth M' with
              | none => rw [r.prefixPos_succ_none hrM]; omega
              | some lm =>
                  rw [r.prefixPos_succ_some hrM, posFilterAddr_append, List.filter_append,
                    List.length_append]
                  have h1 : ((posFilterAddr v [lm]).filter
                      (fun lm ↦ decide (lm.1 = .env))).length ≤ 1 := by
                    have := List.length_filter_le (fun lm : LabMove ↦ decide (lm.1 = .env))
                      (posFilterAddr v [lm])
                    have h2 : (posFilterAddr v [lm]).length ≤ 1 := by
                      rw [posFilterAddr_eq_filterMap, List.filterMap_cons, List.filterMap_nil]
                      cases stripAddrMove v lm <;> simp
                    omega
                  omega
            rw [hN'eq] at hN'_spec; omega
      set N' := Nat.find hexN'
      have hv_mach_N'_le : ((posFilterAddr v (r.prefixPos N')).filter
          (fun lm ↦ decide (lm.1 = .machine))).length ≤ n - k := by
        have hpref := list_filterMap_prefix (stripAddrMove v) (r.prefixPos_prefix_of_le hN'_le_N)
        rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap] at hpref
        rcases hpref with ⟨t, ht⟩
        have hle' : ((posFilterAddr v (r.prefixPos N')).filter
            (fun lm ↦ decide (lm.1 = .machine))).length ≤
            ((posFilterAddr v (r.prefixPos N)).filter
              (fun lm ↦ decide (lm.1 = .machine))).length := by
          rw [← ht, List.filter_append, List.length_append]; omega
        omega
      have hv_part' := length_filter_machine_add_env (posFilterAddr v (r.prefixPos N'))
      have hv_len_le : (posFilterAddr v (r.prefixPos N')).length ≤ n := by omega
      have hpref_v : (posFilterAddr v (r.prefixPos N')).map LabMove.neg <+:
          ((r.filterAddr v).neg).prefixPos n := by
        rw [← run_filterAddr_prefixPos_eq v r N', ← Run.neg_prefixPos]
        exact ((r.filterAddr v).neg).prefixPos_prefix_of_le hv_len_le
      rw [Run.playerCount_eq_countP, List.countP_eq_length_filter]
      rcases hpref_v with ⟨t, ht⟩
      rw [← ht, List.filter_append, List.length_append, List.filter_map, List.length_map]
      have hcomp : (posFilterAddr v (r.prefixPos N')).filter
          ((fun lm ↦ decide (lm.1 = .machine)) ∘ LabMove.neg) =
          (posFilterAddr v (r.prefixPos N')).filter (fun lm ↦ decide (lm.1 = .env)) := by
        apply List.filter_congr
        intro lm _; simp only [Function.comp_apply, LabMove.neg_fst]; cases lm.1 <;> simp
      rw [hcomp, hv_env_eq]; omega
  exact (isDelay_iff .machine (r.filterAddr v).neg (r.filterAddr u)).mpr
    ⟨hpr_mach, hpr_env, hcnt_le⟩

/-- Delay invariant for `copycatHPM` in the `u → v` direction: `r.filterAddr v` is a
`.machine`-delay of `(r.filterAddr u).neg`. -/
theorem copycat_isDelay_right {pairs : List (Move × Move)}
    (hpw : List.Pairwise PrefixIncomp (allEnds pairs))
    {u v : Move} (hmem : (u, v) ∈ pairs) (env : ℕ → Option Move) :
    let r := (copycatHPM pairs).playRun 0 env
    IsDelay .machine (r.filterAddr u).neg (r.filterAddr v) := by
  have ⟨_, hpw', hHPM⟩ := swap_pairs_invariants hpw
  have hmem' : (v, u) ∈ pairs.map Prod.swap := List.mem_map.mpr ⟨(u, v), hmem, rfl⟩
  simpa [hHPM] using copycat_isDelay_left hpw' hmem' env

end CoL

end Papers.arxiv_1106_2272

end
