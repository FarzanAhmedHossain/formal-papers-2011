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

public import Papers.arxiv_1106_2272.CL2
public import Papers.arxiv_1106_2272.CL6
public import Papers.arxiv_1106_2272.Copycat
import Papers.arxiv_1106_2272.BinaryTautologyForward

/-!
# Soundness of CL6 and CL2 via Explicit Copycat HPMs

This module proves the soundness of **CL6** and **CL2** (on **CL6**-formulas) with respect to
uniform validity (and hence Computability Logic validity) under standard Lean axioms. Given any
normal binary tautology `T` and atomic substitution `σ`, we pair the positive and negative leaf
addresses of every married general atom of `T`, verify `.machine`-legality of `CoL.copycatHPM`
via `CoL.StaticGame.isPlayerLegal_of_prefix_delay`, and deduce winning of
`evalGame I (T.subst σ).toCL2`.

## Main results

- `Papers.arxiv_1106_2272.CoL.uniformValid_of_normal_atomic`: every atomic substitution instance
  of a normal binary tautology is uniformly valid in **CoL**.
- `Papers.arxiv_1106_2272.CL6.cl6_sound`: every **CL6**-provable formula is uniformly valid.
- `Papers.arxiv_1106_2272.CL6.cl6_sound_col`: every **CL6**-provable formula is **CoL**-valid.
- `Papers.arxiv_1106_2272.CL2.cl2_sound_on_cl6`: every **CL2**-provable **CL6**-formula is
  uniformly valid.
-/

universe u v

public section

namespace Papers.arxiv_1106_2272

namespace CoL

/-! ### Pairing married general atoms of a normal binary tautology -/

private def isPosGenLit {Gen : Type u} {Elem : Type v} : Formula Gen Elem → Bool
  | .genLit true _ => true
  | _ => false

private def findNegAddr {Gen : Type u} [DecidableEq Gen] (R : Gen) :
    List (Move × Bool × Gen) → Option Move
  | [] => none
  | (v, false, Q) :: rest => if Q = R then some v else findNegAddr R rest
  | _ :: rest => findNegAddr R rest

private theorem findNegAddr_eq_some_of_mem {Gen : Type u} [DecidableEq Gen]
    {L : List (Move × Bool × Gen)} {R : Gen} {v : Move}
    (hv : (v, false, R) ∈ L)
    (huniq : ∀ v', (v', false, R) ∈ L → v' = v) :
    findNegAddr R L = some v := by
  induction L with
  | nil => cases hv
  | cons hd rest ih =>
      rcases hd with ⟨w, b, Q⟩
      cases b with
      | true =>
          simp only [findNegAddr]
          rcases List.mem_cons.mp hv with heq | hv'
          · cases heq
          · exact ih hv' (fun v' h' ↦ huniq v' (List.mem_cons_of_mem _ h'))
      | false =>
          simp only [findNegAddr]
          by_cases hQ : Q = R
          · subst hQ
            simp only [↓reduceIte, Option.some.injEq]
            exact huniq w List.mem_cons_self
          · simp only [hQ, ↓reduceIte]
            rcases List.mem_cons.mp hv with heq | hv'
            · injection heq with _ hrest; injection hrest with _ hQR; exact False.elim (hQ hQR.symm)
            · exact ih hv' (fun v' h' ↦ huniq v' (List.mem_cons_of_mem _ h'))

private theorem mem_of_findNegAddr_eq_some {Gen : Type u} [DecidableEq Gen]
    {L : List (Move × Bool × Gen)} {R : Gen} {v : Move} (h : findNegAddr R L = some v) :
    (v, false, R) ∈ L := by
  induction L with
  | nil => simp [findNegAddr] at h
  | cons hd rest ih =>
      rcases hd with ⟨w, b, Q⟩
      cases b with
      | true => exact List.mem_cons_of_mem _ (ih h)
      | false =>
          simp only [findNegAddr] at h
          split_ifs at h with hQ
          · subst hQ; injection h with heq; subst heq; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih h)

private def marriedPairs {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    (T : Formula Gen Elem) (σ : Subst Gen Elem) : List (Move × Move) :=
  (genLeaves T).filterMap fun x ↦
    match x with
    | (u, true, R) =>
        if isPosGenLit (σ R) then (findNegAddr R (genLeaves T)).map fun v ↦ (u, v) else none
    | (_, false, _) => none

private theorem mem_marriedPairs_iff {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {T : Formula Gen Elem} (hTnorm : (Cirquent.ofFormula T).IsNormalBinary)
    (σ : Subst Gen Elem) (u v : Move) :
    (u, v) ∈ marriedPairs T σ ↔
      ∃ R P : Gen, (u, true, R) ∈ genLeaves T ∧ (v, false, R) ∈ genLeaves T ∧
        σ R = .genLit true P := by
  unfold marriedPairs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u', b', R⟩, hmem, hopt⟩
    cases b' with
    | false => cases hopt
    | true =>
        simp only at hopt
        split_ifs at hopt with hpos
        cases hf : findNegAddr R (genLeaves T) with
        | none => rw [hf] at hopt; cases hopt
        | some v' =>
            rw [hf] at hopt; simp only [Option.map_some, Option.some.injEq] at hopt
            injection hopt with hu hv; subst u' v'
            cases hσ : σ R with
            | genLit b P =>
                cases b with
                | false => rw [hσ] at hpos; simp [isPosGenLit] at hpos
                | true =>
                    exact ⟨R, P, hmem, mem_of_findNegAddr_eq_some hf, hσ⟩
            | top | bot | elemLit _ _ | and _ _ | or _ _ =>
                rw [hσ] at hpos; simp [isPosGenLit] at hpos
  · rintro ⟨R, P, hu, hv, hσ⟩
    refine ⟨(u, true, R), hu, ?_⟩
    have hn1 : T.negCount R ≤ 1 := by
      have := (Cirquent.isNormalBinary_iff (Cirquent.ofFormula T)).mp hTnorm R
      simpa using this.2
    have hfn : findNegAddr R (genLeaves T) = some v :=
      findNegAddr_eq_some_of_mem hv (fun v' hv' ↦
        genLeaves_unique_of_negCount_le_one hn1 hv' hv)
    simp [hσ, isPosGenLit, hfn]

private theorem pairwise_prefixIncomp_of_nodup_subset {L₁ L₂ : List Move}
    (hpw : List.Pairwise PrefixIncomp L₂) (hnodup : L₁.Nodup) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    List.Pairwise PrefixIncomp L₁ := by
  have hpw_pair : ∀ x ∈ L₂, ∀ y ∈ L₂, x ≠ y → PrefixIncomp x y := by
    clear hnodup hsub
    induction L₂ with
    | nil => intro _ h; cases h
    | cons a rest ih =>
        rw [List.pairwise_cons] at hpw
        intro x hx y hy hne
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · exact False.elim (hne rfl)
        · exact hpw.1 y hy'
        · exact (hpw.1 x hx').symm
        · exact ih hpw.2 x hx' y hy' hne
  induction L₁ with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.pairwise_cons]
      refine ⟨fun b hb ↦ hpw_pair a (hsub a List.mem_cons_self) b
        (hsub b (List.mem_cons_of_mem a hb)) (fun h ↦ hnodup.1 (h ▸ hb)),
        ih hnodup.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem a hx))⟩

private theorem marriedPairs_pairwise_prefixIncomp {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {T : Formula Gen Elem} (hTnorm : (Cirquent.ofFormula T).IsNormalBinary) (σ : Subst Gen Elem) :
    List.Pairwise PrefixIncomp (allEnds (marriedPairs T σ)) := by
  apply pairwise_prefixIncomp_of_nodup_subset (genLeaves_pairwise_prefixIncomp T)
  · have hnodup_mp : (marriedPairs T σ).Nodup := by
      have hfst : ((marriedPairs T σ).map Prod.fst).Nodup := by
        have hsub_gen : ∀ L : List (Move × Bool × Gen),
            List.Sublist ((L.filterMap fun x ↦
              match x with
              | (u, true, R) =>
                  if isPosGenLit (σ R) then (findNegAddr R (genLeaves T)).map fun v ↦ (u, v)
                  else none
              | (_, false, _) => none).map Prod.fst) (L.map Prod.fst) := by
          intro L
          induction L with
          | nil => simp
          | cons hd rest ih =>
              rcases hd with ⟨u, b, R⟩
              cases b with
              | false =>
                  simp only [List.filterMap_cons, List.map_cons]
                  exact List.Sublist.cons _ ih
              | true =>
                  simp only [List.filterMap_cons, List.map_cons]
                  split_ifs with hpos
                  · cases hf : findNegAddr R (genLeaves T) with
                    | none => simp only [Option.map_none]; exact List.Sublist.cons _ ih
                    | some v =>
                        simp only [Option.map_some, List.map_cons]
                        exact List.Sublist.cons_cons u ih
                  · exact List.Sublist.cons _ ih
        exact (hsub_gen (genLeaves T)).nodup (genLeaves_map_fst_nodup T)
      exact List.Nodup.of_map Prod.fst hfst
    have hall : ∀ (ps : List (Move × Move)),
        (∀ uv ∈ ps, uv ∈ marriedPairs T σ) →
        ps.Nodup →
        (allEnds ps).Nodup := by
      intro ps hsub hnd
      induction ps with
      | nil => simp
      | cons uv rest ih =>
          rcases uv with ⟨u, v⟩
          rw [List.nodup_cons] at hnd
          simp only [allEnds_cons, List.nodup_cons]
          obtain ⟨R, _, hu, hv, _⟩ :=
            (mem_marriedPairs_iff hTnorm σ u v).mp (hsub (u, v) List.mem_cons_self)
          refine ⟨?_, ?_, ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) hnd.2⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · have := genLeaves_eq_of_same_addr hu hv; cases this.1
            · rw [mem_allEnds_iff] at hmem'
              rcases hmem' with ⟨u', v', hrest, heq | heq⟩
              · subst heq
                obtain ⟨R', _, hu', hv', _⟩ := (mem_marriedPairs_iff hTnorm σ u v').mp
                  (hsub (u, v') (List.mem_cons_of_mem _ hrest))
                have ⟨_, hRR'⟩ := genLeaves_eq_of_same_addr hu hu'; subst hRR'
                have hn1 : T.negCount R ≤ 1 := by
                  have := (Cirquent.isNormalBinary_iff (Cirquent.ofFormula T)).mp hTnorm R
                  simpa using this.2
                have hvv' : v = v' := genLeaves_unique_of_negCount_le_one hn1 hv hv'
                subst hvv'; exact hnd.1 hrest
              · subst heq
                obtain ⟨R', _, _, hv', _⟩ := (mem_marriedPairs_iff hTnorm σ u' u).mp
                  (hsub (u', u) (List.mem_cons_of_mem _ hrest))
                have := genLeaves_eq_of_same_addr hu hv'; cases this.1
          · intro hmem'
            rw [mem_allEnds_iff] at hmem'
            rcases hmem' with ⟨u', v', hrest, heq | heq⟩
            · subst heq
              obtain ⟨R', _, hu', _, _⟩ := (mem_marriedPairs_iff hTnorm σ v v').mp
                (hsub (v, v') (List.mem_cons_of_mem _ hrest))
              have := genLeaves_eq_of_same_addr hu' hv; cases this.1
            · subst heq
              obtain ⟨R', _, hu', hv', _⟩ := (mem_marriedPairs_iff hTnorm σ u' v).mp
                (hsub (u', v) (List.mem_cons_of_mem _ hrest))
              have ⟨_, hRR'⟩ := genLeaves_eq_of_same_addr hv hv'; subst hRR'
              have hp1 : T.posCount R ≤ 1 := by
                have := (Cirquent.isNormalBinary_iff (Cirquent.ofFormula T)).mp hTnorm R
                simpa using this.1
              have huu' : u = u' := genLeaves_unique_of_posCount_le_one hp1 hu hu'
              subst huu'; exact hnd.1 hrest
    exact hall (marriedPairs T σ) (fun _ h ↦ h) hnodup_mp
  · intro w hw
    rw [mem_allEnds_iff] at hw
    rcases hw with ⟨u, v, huv, heq | heq⟩
    · subst heq
      obtain ⟨R, _, hu, _, _⟩ := (mem_marriedPairs_iff hTnorm σ w v).mp huv
      exact List.mem_map.mpr ⟨(w, true, R), hu, rfl⟩
    · subst heq
      obtain ⟨R, _, _, hv, _⟩ := (mem_marriedPairs_iff hTnorm σ u w).mp huv
      exact List.mem_map.mpr ⟨(w, false, R), hv, rfl⟩

/-! ### Machine-legality of copycatHPM and soundness proof -/

private theorem evalGame_neg_of_isAtom {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    {A : Formula Gen Elem} (hA : A.IsAtom) :
    evalGame I A.neg.toCL2 = (evalGame I A.toCL2).neg := by
  cases A with
  | top => simp [Formula.neg_top, StaticGame.bot_eq_top_neg]
  | bot => simp [Formula.neg_bot, StaticGame.bot_eq_top_neg]
  | elemLit b p =>
      cases b
      · exact False.elim (Formula.not_isAtom_elemLit_false p hA)
      · cases h : I.elem p <;> simp [Formula.neg_elemLit, h, StaticGame.bot_eq_top_neg]
  | genLit b P =>
      cases b
      · exact False.elim (Formula.not_isAtom_genLit_false P hA)
      · simp [Formula.neg_genLit]
  | and F G => exact False.elim (Formula.not_isAtom_and F G hA)
  | or F G => exact False.elim (Formula.not_isAtom_or F G hA)

private theorem copycat_isPlayerLegal_machine {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {T : Formula Gen Elem} (hTnorm : (Cirquent.ofFormula T).IsNormalBinary)
    {σ : Subst Gen Elem} (I : ConstInterp Gen Elem) (env : ℕ → Option Move) :
    (evalGame I (T.subst σ).toCL2).IsPlayerLegal .machine
      ((copycatHPM (marriedPairs T σ)).playRun 0 env) := by
  set pairs := marriedPairs T σ
  set r := (copycatHPM pairs).playRun 0 env
  have hpw : List.Pairwise PrefixIncomp (allEnds pairs) :=
    marriedPairs_pairwise_prefixIncomp hTnorm σ
  rw [ConstGame.isPlayerLegal_iff]
  intro k hlegk lm hnth hmach
  rcases lm with ⟨q, m⟩; simp only at hmach; subst q
  have hmem_filt : (.machine, m) ∈
      (r.prefixPos (k + 1)).filter (fun x : LabMove ↦ decide (x.1 = .machine)) := by
    rw [r.prefixPos_succ_some hnth, List.filter_append]
    simp
  have hmem_co : (.machine, m) ∈ (r.prefixPos (k + 1)).filterMap (copyOut pairs) :=
    (copycat_prefixPos_machine_prefix pairs env (k + 1)).subset hmem_filt
  rw [List.mem_filterMap] at hmem_co
  rcases hmem_co with ⟨lm₀, _, hco⟩
  have ⟨_, hcm⟩ := (copyOut_env_iff pairs lm₀ m).mp hco
  obtain ⟨u, v, rest, huv, hcase⟩ := copyMove_eq_some_iff_pair hcm
  obtain ⟨R, P, hu, hv, hσR⟩ := (mem_marriedPairs_iff hTnorm σ u v).mp huv
  have hu_sub : (u, true, P) ∈ genLeaves (T.subst σ) := genLeaves_subst_mem_of_genLit hu hσR
  have hv_sub : (v, false, P) ∈ genLeaves (T.subst σ) := genLeaves_subst_mem_of_genLit hv hσR
  have hprove_step : ∀ (w w' : Move) (b : Bool),
      m = w ++ rest →
      (w, b, P) ∈ genLeaves (T.subst σ) →
      (w', !b, P) ∈ genLeaves (T.subst σ) →
      IsDelay .machine (r.filterAddr w').neg (r.filterAddr w) →
      (posFilterAddr w (r.prefixPos (k + 1))).filter (fun x ↦ decide (x.1 = .machine)) <+:
        ((posFilterAddr w' (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .env))).map
          LabMove.neg →
      (posFilterAddr w' (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .machine)) <+:
        ((posFilterAddr w (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .env))).map
          LabMove.neg →
      (evalGame I (T.subst σ).toCL2).legalPos (r.prefixPos (k + 1)) := by
    intro w w' b hm' hw hw' hdel hmach_pref henv_pref
    rw [r.prefixPos_succ_some hnth, hm']
    apply evalGame_legalPos_append_at_leaf I hlegk hw
    let G := if b then I.gen P else (I.gen P).neg
    let G' := if !b then I.gen P else (I.gen P).neg
    have hG_eq : G' = G.neg := by
      cases b <;> simp [G, G', StaticGame.neg_neg]
    have hleg_w : G.legalPos (posFilterAddr w (r.prefixPos k)) :=
      evalGame_legalPos_at_leaf I hlegk hw
    have hleg_w' : G'.legalPos (posFilterAddr w' (r.prefixPos k)) :=
      evalGame_legalPos_at_leaf I hlegk hw'
    let pos₂ := posFilterAddr w (r.prefixPos k) ++ [(.machine, rest)]
    have hpos2_eq : pos₂ = posFilterAddr w (r.prefixPos (k + 1)) := by
      rw [r.prefixPos_succ_some hnth, hm', posFilterAddr_append, posFilterAddr_singleton_append]
    let pos₁_full := (posFilterAddr w' (r.prefixPos k)).map LabMove.neg
    have hleg_pos1_full : G.legalPos pos₁_full := by
      rw [hG_eq, StaticGame.neg_legalPos_iff] at hleg_w'
      exact hleg_w'
    have hfilt1_full : pos₁_full.filter (fun x ↦ decide (x.1 = .machine)) =
        ((posFilterAddr w' (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .env))).map
          LabMove.neg := by
      simp only [pos₁_full, List.filter_map]
      congr 1; apply List.filter_congr
      intro x _; simp only [Function.comp_apply, LabMove.neg_fst]; cases x.1 <;> simp
    have hfilt2_pref : pos₂.filter (fun x ↦ decide (x.1 = .machine)) <+:
        pos₁_full.filter (fun x ↦ decide (x.1 = .machine)) := by
      rw [hpos2_eq, hfilt1_full]; exact hmach_pref
    set c := (pos₂.filter (fun x ↦ decide (x.1 = .machine))).length
    have hexL : ∃ L, L ≤ pos₁_full.length ∧
        ((pos₁_full.take L).filter (fun x ↦ decide (x.1 = .machine))).length = c := by
      have hcle : c ≤ (pos₁_full.filter (fun x ↦ decide (x.1 = .machine))).length :=
        hfilt2_pref.length_le
      have hgen : ∀ (l : Position) (m : ℕ),
          m ≤ (l.filter (fun x ↦ decide (x.1 = .machine))).length →
          ∃ L ≤ l.length, ((l.take L).filter (fun x ↦ decide (x.1 = .machine))).length = m := by
        intro l
        induction l with
        | nil =>
            intro m hm
            simp only [List.filter_nil, List.length_nil, Nat.le_zero] at hm
            subst hm; exact ⟨0, le_refl 0, by simp⟩
        | cons x xs ih =>
            intro m hm
            rcases x with ⟨q, mv⟩
            cases q with
            | machine =>
                cases m with
                | zero => exact ⟨0, Nat.zero_le _, by simp⟩
                | succ m' =>
                    simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons] at hm
                    obtain ⟨L, hLle, hLeq⟩ := ih m' (by omega)
                    refine ⟨L + 1, by simp; omega, ?_⟩
                    simp [List.take_succ_cons, hLeq]
            | env =>
                simp only [List.filter_cons, reduceCtorEq, decide_false, Bool.false_eq_true,
                  ↓reduceIte] at hm
                obtain ⟨L, hLle, hLeq⟩ := ih m hm
                refine ⟨L + 1, by simp; omega, ?_⟩
                simp [List.take_succ_cons, hLeq]
      exact hgen pos₁_full c hcle
    obtain ⟨L, hLle, hLeq⟩ := hexL
    set pos₁ := pos₁_full.take L
    have hleg_pos1 : G.legalPos pos₁ :=
      G.legalPos_of_prefix (List.take_prefix L pos₁_full) hleg_pos1_full
    have hp1_pref_full : pos₁.filter (fun x ↦ decide (x.1 = .machine)) <+:
        pos₁_full.filter (fun x ↦ decide (x.1 = .machine)) := by
      rcases List.take_prefix L pos₁_full with ⟨t, ht⟩
      rw [← ht, List.filter_append]; exact List.prefix_append _ _
    have hp_eq : pos₁.filter (fun x ↦ decide (x.1 = .machine)) =
        pos₂.filter (fun x ↦ decide (x.1 = .machine)) := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < c
      · rw [list_getElem?_eq_of_prefix hp1_pref_full (by omega),
          list_getElem?_eq_of_prefix hfilt2_pref hj]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    have hopp_pref : pos₁.filter (fun x ↦ decide (x.1 = Player.machine.neg)) <+:
        pos₂.filter (fun x ↦ decide (x.1 = Player.machine.neg)) := by
      simp only [Player.neg_machine]
      have h1 : pos₁.filter (fun x ↦ decide (x.1 = .env)) <+:
          pos₁_full.filter (fun x ↦ decide (x.1 = .env)) := by
        rcases List.take_prefix L pos₁_full with ⟨t, ht⟩
        rw [← ht, List.filter_append]; exact List.prefix_append _ _
      have h2 : pos₁_full.filter (fun x ↦ decide (x.1 = .env)) =
          ((posFilterAddr w' (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .machine))).map
            LabMove.neg := by
        simp only [pos₁_full, List.filter_map]
        congr 1; apply List.filter_congr
        intro x _; simp only [Function.comp_apply, LabMove.neg_fst]; cases x.1 <;> simp
      have h3 : ((posFilterAddr w' (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .machine))).map
          LabMove.neg <+:
          (posFilterAddr w (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .env)) := by
        have hmap := henv_pref.map LabMove.neg
        have hinv : LabMove.neg ∘ LabMove.neg = id := funext LabMove.neg_neg
        rwa [List.map_map, hinv, List.map_id] at hmap
      have h4 : (posFilterAddr w (r.prefixPos k)).filter (fun x ↦ decide (x.1 = .env)) <+:
          pos₂.filter (fun x ↦ decide (x.1 = .env)) := by
        simp only [pos₂, List.filter_append]; exact List.prefix_append _ _
      rw [h2] at h1
      exact (h1.trans h3).trans h4
    have hcnt : ∀ n : ℕ, (pos₂.take n).countP (fun x ↦ decide (x.1 = .machine)) ≤
        (pos₁.take n).countP (fun x ↦ decide (x.1 = .machine)) := by
      intro n
      have hpos1_run : pos₁ = ((r.filterAddr w').neg).prefixPos L := by
        have hfull : pos₁_full =
            ((r.filterAddr w').neg).prefixPos (posFilterAddr w' (r.prefixPos k)).length := by
          rw [Run.neg_prefixPos, run_filterAddr_prefixPos_eq]
        have htake_pref : ∀ (R : Run) (M n : ℕ), n ≤ (R.prefixPos M).length →
            (R.prefixPos M).take n = R.prefixPos n := by
          intro R M n hn
          apply List.ext_getElem?; intro j
          rw [List.getElem?_take, R.prefixPos_getElem?, R.prefixPos_getElem?]
          have hM : n ≤ M := le_trans hn (R.prefixPos_length_le M)
          by_cases hj : j < n
          · have hjM : j < M := lt_of_lt_of_le hj hM; simp [hj, hjM]
          · simp [hj]
        have hLle' : L ≤ (((r.filterAddr w').neg).prefixPos
            (posFilterAddr w' (r.prefixPos k)).length).length := by
          rw [← hfull]; exact hLle
        calc pos₁ = (((r.filterAddr w').neg).prefixPos
                (posFilterAddr w' (r.prefixPos k)).length).take L := by rw [← hfull]
          _ = ((r.filterAddr w').neg).prefixPos L := htake_pref _ _ _ hLle'
      have hpos2_run : pos₂ = (r.filterAddr w).prefixPos pos₂.length := by
        rw [hpos2_eq, run_filterAddr_prefixPos_eq]
      by_cases hn : n ≤ L
      · have htake1 : pos₁.take n = ((r.filterAddr w').neg).prefixPos n := by
          rw [hpos1_run]
          apply List.ext_getElem?; intro j
          rw [List.getElem?_take, Run.prefixPos_getElem?, Run.prefixPos_getElem?]
          by_cases hj : j < n
          · have hjL : j < L := lt_of_lt_of_le hj hn; simp [hj, hjL]
          · simp [hj]
        rw [htake1, ← Run.playerCount_eq_countP]
        have h2le : (pos₂.take n).countP (fun x ↦ decide (x.1 = .machine)) ≤
            (r.filterAddr w).playerCount .machine n := by
          by_cases hn2 : n ≤ pos₂.length
          · have htake2 : pos₂.take n = (r.filterAddr w).prefixPos n := by
              conv_lhs => rw [hpos2_run]
              apply List.ext_getElem?; intro j
              rw [List.getElem?_take, Run.prefixPos_getElem?, Run.prefixPos_getElem?]
              by_cases hj : j < n
              · have hj2 : j < pos₂.length := lt_of_lt_of_le hj hn2; simp [hj, hj2]
              · simp [hj]
            rw [htake2, ← Run.playerCount_eq_countP]
          · rw [List.take_of_length_le (by omega)]
            conv_lhs => rw [hpos2_run]
            rw [← Run.playerCount_eq_countP]
            exact (r.filterAddr w).playerCount_mono .machine (by omega)
        exact le_trans h2le (hdel.playerCount_le n)
      · have hlen1 : pos₁.length = L := by
          simp only [pos₁, List.length_take]; omega
        rw [List.take_of_length_le (l := pos₁) (by omega)]
        conv_rhs => rw [List.countP_eq_length_filter, hp_eq, ← List.countP_eq_length_filter]
        rcases List.take_prefix n pos₂ with ⟨t, ht⟩
        conv_rhs => rw [← ht, List.countP_append]
        omega
    have hpl2 := G.isPlayerLegal_of_prefix_delay .machine hleg_pos1 hp_eq hopp_pref hcnt
    have hstep := (ConstGame.isPlayerLegal_iff _ _ _).mp hpl2
      (posFilterAddr w (r.prefixPos k)).length
      (by rw [Run.ofList_prefixPos]; simp [pos₂, hleg_w])
      (.machine, rest)
      (by
        rw [Run.ofList_nth]
        simp only [pos₂, List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]) rfl
    rw [Run.ofList_prefixPos, List.take_of_length_le (by simp [pos₂])] at hstep
    exact hstep
  have hco_k : (r.prefixPos (k + 1)).filterMap (copyOut pairs) =
      (r.prefixPos k).filterMap (copyOut pairs) := by
    rw [r.prefixPos_succ_some hnth, List.filterMap_append]
    simp [copyOut_machine]
  have hpref_k1 := copycat_prefixPos_machine_prefix pairs env (k + 1)
  dsimp only at hpref_k1
  rw [hco_k] at hpref_k1
  have hpref_k := copycat_prefixPos_machine_prefix pairs env k
  dsimp only at hpref_k
  rcases hcase with ⟨_, hm'⟩ | ⟨_, hm'⟩
  · have h1 := list_filterMap_prefix (stripAddrMove v) hpref_k1
    rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
      ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_right hpw huv] at h1
    have h2 := list_filterMap_prefix (stripAddrMove u) hpref_k
    rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
      ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_left hpw huv] at h2
    exact hprove_step v u false hm' hv_sub hu_sub (copycat_isDelay_right hpw huv env) h1 h2
  · have h1 := list_filterMap_prefix (stripAddrMove u) hpref_k1
    rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
      ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_left hpw huv] at h1
    have h2 := list_filterMap_prefix (stripAddrMove v) hpref_k
    rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
      ← filter_posFilterAddr_eq, posFilterAddr_filterMap_copyOut_right hpw huv] at h2
    exact hprove_step u v true hm' hu_sub hv_sub (copycat_isDelay_left hpw huv env) h1 h2

/-- Every atomic substitution instance of a normal binary tautology is uniformly valid in **CoL**
(witnessed by `copycatHPM`). -/
theorem uniformValid_of_normal_atomic {Gen : Type u} {Elem : Type v} [DecidableEq Gen]
    {T : Formula Gen Elem} (hTnorm : (Cirquent.ofFormula T).IsNormalBinary)
    (hTtaut : ∀ M : Model Gen Elem, T.eval M = true)
    {σ : Subst Gen Elem} (hσ_at : Formula.IsAtomicSubst σ) :
    UniformValid (T.subst σ).toCL2 := by
  classical
  set pairs := marriedPairs T σ
  have hpw : List.Pairwise PrefixIncomp (allEnds pairs) :=
    marriedPairs_pairwise_prefixIncomp hTnorm σ
  rw [uniformValid_iff]
  refine ⟨copycatHPM pairs, fun I ↦ (HPM.winsConst_iff _ _ _).mpr fun env ↦ ?_⟩
  set r := (copycatHPM pairs).playRun 0 env
  have hpl : (evalGame I (T.subst σ).toCL2).IsPlayerLegal .machine r :=
    copycat_isPlayerLegal_machine hTnorm I env
  by_cases hleg : (evalGame I (T.subst σ).toCL2).IsLegalRun r
  · let M : Model Gen Elem :=
      { elem := I.elem
        gen := fun R ↦
          if hpos : ∃ u, (u, true, R) ∈ genLeaves T then
            decide ((evalGame I (σ R).toCL2).winner (r.filterAddr hpos.choose) = .machine)
          else if hneg : ∃ v, (v, false, R) ∈ genLeaves T then
            !decide ((evalGame I (σ R).toCL2).neg.winner (r.filterAddr hneg.choose) = .machine)
          else false }
    have heval : ∀ (S : Formula Gen Elem) (pref : Move),
        (∀ u b R, (u, b, R) ∈ genLeaves S → (pref ++ u, b, R) ∈ genLeaves T) →
        (evalGame I (S.subst σ).toCL2).IsLegalRun (r.filterAddr pref) →
        S.eval M = true →
        (evalGame I (S.subst σ).toCL2).winner (r.filterAddr pref) = .machine := by
      intro S
      induction S with
      | top =>
          intro pref _ hlegS _
          rw [Formula.subst_top, Formula.toCL2_top, evalGame_top] at hlegS ⊢
          exact StaticGame.top_winner_of_isLegalRun hlegS
      | bot =>
          intro _ _ _ hval; simp at hval
      | elemLit b p =>
          intro pref _ hlegS hval
          simp only [Formula.subst_elemLit, Formula.toCL2_elemLit, evalGame_elemLit] at hlegS ⊢
          have hb : (if b then I.elem p else !(I.elem p)) = true := by
            cases b <;> simpa [M] using hval
          simp only [hb, ↓reduceIte] at hlegS ⊢
          exact StaticGame.top_winner_of_isLegalRun hlegS
      | and A B ihA ihB =>
          intro pref hsub hlegS hval
          simp only [Formula.subst_and, Formula.toCL2_and, evalGame_and] at hlegS ⊢
          have ⟨hA, hB⟩ := StaticGame.parAnd_isLegalRun_components _ _ hlegS
          rw [← run_filterAddr_append_singleton] at hA hB
          simp only [Formula.eval_and, Bool.and_eq_true] at hval
          rw [StaticGame.parAnd_winner_of_isLegalRun _ _ hlegS,
            ← run_filterAddr_append_singleton, ← run_filterAddr_append_singleton]
          refine ⟨ihA (pref ++ [false]) (fun u b R hm ↦ ?_) hA hval.1,
            ihB (pref ++ [true]) (fun u b R hm ↦ ?_) hB hval.2⟩
          · rw [List.append_assoc, List.singleton_append]
            refine hsub (false :: u) b R ?_
            simp only [genLeaves_and, List.mem_append, List.mem_map]
            left; exact ⟨(u, b, R), hm, rfl⟩
          · rw [List.append_assoc, List.singleton_append]
            refine hsub (true :: u) b R ?_
            simp only [genLeaves_and, List.mem_append, List.mem_map]
            right; exact ⟨(u, b, R), hm, rfl⟩
      | or A B ihA ihB =>
          intro pref hsub hlegS hval
          simp only [Formula.subst_or, Formula.toCL2_or, evalGame_or] at hlegS ⊢
          have ⟨hA, hB⟩ := StaticGame.parOr_isLegalRun_components _ _ hlegS
          rw [← run_filterAddr_append_singleton] at hA hB
          simp only [Formula.eval_or, Bool.or_eq_true] at hval
          rw [StaticGame.parOr_winner_of_isLegalRun _ _ hlegS,
            ← run_filterAddr_append_singleton, ← run_filterAddr_append_singleton]
          rcases hval with hA_val | hB_val
          · left
            refine ihA (pref ++ [false]) (fun u b R hm ↦ ?_) hA hA_val
            rw [List.append_assoc, List.singleton_append]
            refine hsub (false :: u) b R ?_
            simp only [genLeaves_or, List.mem_append, List.mem_map]
            left; exact ⟨(u, b, R), hm, rfl⟩
          · right
            refine ihB (pref ++ [true]) (fun u b R hm ↦ ?_) hB hB_val
            rw [List.append_assoc, List.singleton_append]
            refine hsub (true :: u) b R ?_
            simp only [genLeaves_or, List.mem_append, List.mem_map]
            right; exact ⟨(u, b, R), hm, rfl⟩
      | genLit b R =>
          intro pref hsub hlegS hval
          have hmemT : (pref, b, R) ∈ genLeaves T := by
            have := hsub [] b R (by simp)
            simpa using this
          have hnormR := (Cirquent.isNormalBinary_iff (Cirquent.ofFormula T)).mp hTnorm R
          simp only [Cirquent.posCount_ofFormula, Cirquent.negCount_ofFormula] at hnormR
          cases b with
          | true =>
              simp only [Formula.subst_genLit_true] at hlegS ⊢
              have hpos : ∃ u, (u, true, R) ∈ genLeaves T := ⟨pref, hmemT⟩
              have hchoose : hpos.choose = pref :=
                genLeaves_unique_of_posCount_le_one hnormR.1 hpos.choose_spec hmemT
              simp only [Formula.eval_genLit_true, M, hpos, ↓reduceDIte, hchoose,
                decide_eq_true_eq] at hval
              exact hval
          | false =>
              have hσ_atR : (σ R).IsAtom := (Formula.isAtomicSubst_iff σ).mp hσ_at R
              simp only [Formula.subst_genLit_false, evalGame_neg_of_isAtom I hσ_atR] at hlegS ⊢
              simp only [Formula.eval_genLit_false, Bool.not_eq_true'] at hval
              by_cases hpos : ∃ u, (u, true, R) ∈ genLeaves T
              · set u := hpos.choose
                have hu : (u, true, R) ∈ genLeaves T := hpos.choose_spec
                simp only [M, hpos, ↓reduceDIte, decide_eq_false_iff_not] at hval
                have hleg_u : (evalGame I (σ R).toCL2).IsLegalRun (r.filterAddr u) := by
                  have hat_u : ∀ (X : Formula Gen Elem) (p0 : Move),
                      (evalGame I (X.subst σ).toCL2).IsLegalRun (r.filterAddr p0) →
                      ∀ w, (w, true, R) ∈ genLeaves X →
                        (evalGame I (σ R).toCL2).IsLegalRun (r.filterAddr (p0 ++ w)) := by
                    intro X
                    induction X with
                    | top | bot | elemLit _ _ => intro _ _ _ h; simp at h
                    | genLit b' R' =>
                        intro p0 hX w hw
                        simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hw
                        rcases hw with ⟨rfl, rfl, rfl⟩
                        simpa using hX
                    | and A B ihA ihB =>
                        intro p0 hX w hw
                        rw [Formula.subst_and, Formula.toCL2_and, evalGame_and] at hX
                        have ⟨hA, hB⟩ := StaticGame.parAnd_isLegalRun_components _ _ hX
                        rw [← run_filterAddr_append_singleton] at hA hB
                        simp only [genLeaves_and, List.mem_append, List.mem_map] at hw
                        rcases hw with ⟨⟨w', b', R'⟩, hm, heq⟩ | ⟨⟨w', b', R'⟩, hm, heq⟩
                        · injection heq with hw' hr; injection hr with hb' hR'; subst hw' hb' hR'
                          have := ihA (p0 ++ [false]) hA w' hm
                          simpa [List.append_assoc] using this
                        · injection heq with hw' hr; injection hr with hb' hR'; subst hw' hb' hR'
                          have := ihB (p0 ++ [true]) hB w' hm
                          simpa [List.append_assoc] using this
                    | or A B ihA ihB =>
                        intro p0 hX w hw
                        rw [Formula.subst_or, Formula.toCL2_or, evalGame_or] at hX
                        have ⟨hA, hB⟩ := StaticGame.parOr_isLegalRun_components _ _ hX
                        rw [← run_filterAddr_append_singleton] at hA hB
                        simp only [genLeaves_or, List.mem_append, List.mem_map] at hw
                        rcases hw with ⟨⟨w', b', R'⟩, hm, heq⟩ | ⟨⟨w', b', R'⟩, hm, heq⟩
                        · injection heq with hw' hr; injection hr with hb' hR'; subst hw' hb' hR'
                          have := ihA (p0 ++ [false]) hA w' hm
                          simpa [List.append_assoc] using this
                        · injection heq with hw' hr; injection hr with hb' hR'; subst hw' hb' hR'
                          have := ihB (p0 ++ [true]) hB w' hm
                          simpa [List.append_assoc] using this
                  have := hat_u T [] (by simpa using hleg) u hu
                  simpa using this
                cases hσR : σ R with
                | top =>
                    simp only [hσR, Formula.toCL2_top, evalGame_top] at hval hleg_u
                    exact False.elim (hval (StaticGame.top_winner_of_isLegalRun hleg_u))
                | bot =>
                    simp only [hσR, Formula.toCL2_bot, evalGame_bot, StaticGame.bot_eq_top_neg,
                      StaticGame.neg_neg] at hlegS ⊢
                    exact StaticGame.top_winner_of_isLegalRun hlegS
                | elemLit b' p =>
                    cases b' with
                    | false =>
                        rw [hσR] at hσ_atR
                        exact False.elim (Formula.not_isAtom_elemLit_false p hσ_atR)
                    | true =>
                        simp only [hσR, Formula.toCL2_elemLit, evalGame_elemLit]
                          at hval hleg_u hlegS ⊢
                        cases hp : I.elem p with
                        | true =>
                            simp only [hp, ↓reduceIte] at hval hleg_u
                            exact False.elim (hval (StaticGame.top_winner_of_isLegalRun hleg_u))
                        | false =>
                            simp only [hp, Bool.false_eq_true, ↓reduceIte,
                              StaticGame.bot_eq_top_neg, StaticGame.neg_neg] at hlegS ⊢
                            exact StaticGame.top_winner_of_isLegalRun hlegS
                | genLit b' P =>
                    cases b' with
                    | false =>
                        rw [hσR] at hσ_atR
                        exact False.elim (Formula.not_isAtom_genLit_false P hσ_atR)
                    | true =>
                        simp only [hσR, Formula.toCL2_genLit, evalGame_genLit_true] at hval ⊢
                        have huv : (u, pref) ∈ pairs :=
                          (mem_marriedPairs_iff hTnorm σ u pref).mpr ⟨R, P, hu, hmemT, hσR⟩
                        have hdel : IsDelay .machine (r.filterAddr u).neg (r.filterAddr pref) :=
                          copycat_isDelay_right hpw huv env
                        have hwin_u : (I.gen P).neg.winner (r.filterAddr u).neg = .machine := by
                          rw [StaticGame.neg_winner]
                          cases hw : (I.gen P).winner (r.filterAddr u) with
                          | machine => exact False.elim (hval hw)
                          | env => simp [Run.neg_neg, hw]
                        exact (I.gen P).neg.static_win .machine _ _ hdel hwin_u
                | and F₁ F₂ =>
                    rw [hσR] at hσ_atR; exact False.elim (Formula.not_isAtom_and F₁ F₂ hσ_atR)
                | or F₁ F₂ =>
                    rw [hσR] at hσ_atR; exact False.elim (Formula.not_isAtom_or F₁ F₂ hσ_atR)
              · have hneg : ∃ v, (v, false, R) ∈ genLeaves T := ⟨pref, hmemT⟩
                have hchoose : hneg.choose = pref :=
                  genLeaves_unique_of_negCount_le_one hnormR.2 hneg.choose_spec hmemT
                simp only [M, hpos, hneg, ↓reduceDIte, hchoose, Bool.not_eq_false',
                  decide_eq_true_eq] at hval
                exact hval
    have hwin := heval T [] (fun _ _ _ h ↦ h) (by simpa using hleg) (hTtaut M)
    simpa using hwin
  · exact (ConstGame.winner_eq_iff _ _ _).mpr (Or.inr ⟨hleg, hpl⟩)

end CoL

namespace CL6

/-- Soundness of **CL6** with respect to uniform validity in Computability Logic: every
**CL6**-provable formula is uniformly valid. -/
theorem cl6_sound {Gen : Type u} {Elem : Type v} [Infinite Gen]
    {F : Formula Gen Elem} (hprov : Provable (Cirquent.ofFormula F)) :
    CoL.UniformValid F.toCL2 := by
  classical
  have hbin : (Cirquent.ofFormula F).IsInstanceOfBinaryTautology :=
    isInstanceOfBinaryTautology_of_provable hprov
  obtain ⟨T, σ, hTnorm, hTtaut, hσ_at, rfl⟩ :=
    (formula_isInstanceOfBinaryTautology_iff_normal_atomic F).mp hbin
  exact CoL.uniformValid_of_normal_atomic hTnorm hTtaut hσ_at

/-- Soundness of **CL6** with respect to **CoL** validity (`main.tex:796-805`, forward
direction). -/
theorem cl6_sound_col {Gen : Type u} {Elem : Type v} [Infinite Gen]
    {F : Formula Gen Elem} (hprov : Provable (Cirquent.ofFormula F)) :
    CoL.CoLValid F.toCL2 :=
  CoL.uniformValid_imp_colValid (cl6_sound hprov)

end CL6

namespace CL2

/-- Soundness of **CL2** on **CL6**-formulas with respect to uniform validity in Computability
Logic. -/
theorem cl2_sound_on_cl6 {Gen : Type u} {Elem : Type v} [Infinite Gen] [Infinite Elem]
    {F : Formula Gen Elem} (hprov : Provable F.toCL2) :
    CoL.UniformValid F.toCL2 := by
  classical
  have hbin : (Cirquent.ofFormula F).IsInstanceOfBinaryTautology := (lemma_9 F).mp hprov
  obtain ⟨T, σ, hTnorm, hTtaut, hσ_at, rfl⟩ :=
    (CL6.formula_isInstanceOfBinaryTautology_iff_normal_atomic F).mp hbin
  exact CoL.uniformValid_of_normal_atomic hTnorm hTtaut hσ_at

end CL2

end Papers.arxiv_1106_2272

end
