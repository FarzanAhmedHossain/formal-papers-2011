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
public import Papers.arxiv_1106_2272.Runs
public import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List

/-!
# Computability Logic Game Operations, HPMs, and Validity

This module completes the formalization of Japaridze's Computability Logic (**CoL**) static game
semantics (`main.tex:69-71`, `main.tex:338-346`, `main.tex:796-805`):

## Main definitions

- `Papers.arxiv_1106_2272.CoL.StaticGame.top`, `StaticGame.bot`, `StaticGame.parAnd`,
  `StaticGame.parOr`, `StaticGame.chAnd`, `StaticGame.chOr`: elementary, parallel, and choice
  game operations on static games.
- `Papers.arxiv_1106_2272.CoL.ConstInterp`, `CoL.Interp`, `CoL.evalGame`: constant and
  valuation-indexed interpretations of **CL2**-formulas as static games.
- `Papers.arxiv_1106_2272.CoL.HPM`, `HPM.runState`, `HPM.playRun`, `HPM.WinsConst`:
  Hard-Play Machines backed by `Mathlib.Computability.Partrec`.
- `Papers.arxiv_1106_2272.CoL.UniformValid`, `CoL.CoLValid`: uniform and multiform **CoL**
  validity.

## Main results

- `Papers.arxiv_1106_2272.CoL.instCountableHPM`: countability of all HPMs via
  `Nat.Partrec.Code`.
- `Papers.arxiv_1106_2272.CoL.uniformValid_imp_colValid`: uniform validity implies **CoL**
  validity.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CoL

universe u v

namespace StaticGame

/-! ### Elementary static games `⊤` and `⊥` -/

private theorem top_illegal_delay (p : Player) {Δ Γ : Run} (hdel : IsDelay p Δ Γ)
    (hΔ0 : ∃ lm, Δ.nth 0 = some lm ∧ lm.1 = p.neg) :
    ∃ lm', Γ.nth 0 = some lm' ∧ lm'.1 = p.neg := by
  rcases hΔ0 with ⟨lm, hnth, hq⟩
  have hΔ1 : Δ.playerCount p.neg 1 = 1 := by rw [Δ.playerCount_succ_some hnth]; simp [hq]
  have hΓ1 : 1 ≤ Γ.playerCount p.neg 1 := by
    have := hdel.symm_neg.playerCount_le 1; omega
  cases hΓ0 : Γ.nth 0 with
  | none =>
      rw [Γ.playerCount_succ_none hΓ0, Run.playerCount_zero] at hΓ1; omega
  | some lm' =>
      have hΓ1' := Γ.playerCount_succ_some (p := p.neg) hΓ0
      simp only [Run.playerCount_zero, zero_add] at hΓ1'
      have hq' : lm'.1 = p.neg := by by_contra hne; simp [hne] at hΓ1'; omega
      exact ⟨lm', rfl, hq'⟩

/-- Elementary static game `⊤` (moveless, won by `machine`). -/
def top : StaticGame where
  legalPos pos := pos = []
  legalPos_nil := rfl
  legalPos_prefix h := by simp at h
  winLegal _ := .machine
  static_legal p Δ Γ hdel hΔ := by
    rw [ConstGame.isPlayerLegal_iff] at hΔ ⊢
    intro n hn lm hnth hp
    have h0 : n = 0 := by
      by_contra hne
      have hsome := Γ.isSome_of_lt (Nat.pos_of_ne_zero hne) (by simp [hnth])
      rcases Option.ne_none_iff_exists'.mp hsome with ⟨lm₀, hlm₀⟩
      have hlen := (Γ.prefixPos_prefix_of_le (by omega : 1 ≤ n)).length_le
      rw [Γ.prefixPos_succ_some hlm₀] at hlen; rw [hn] at hlen; simp at hlen
    subst h0
    have h1 : Γ.playerCount p 1 = 1 := by rw [Γ.playerCount_succ_some hnth]; simp [hp]
    have hle := hdel.playerCount_le 1
    rw [h1] at hle
    cases hΔ0 : Δ.nth 0 with
    | none =>
        rw [Δ.playerCount_succ_none hΔ0, Run.playerCount_zero] at hle; omega
    | some lm₀ =>
        have hΔ1 := Δ.playerCount_succ_some (p := p) hΔ0
        simp only [Run.playerCount_zero, zero_add] at hΔ1
        have hp₀ : lm₀.1 = p := by by_contra hne; simp [hne] at hΔ1; omega
        have hbad := hΔ 0 (by rw [Run.prefixPos_zero]) lm₀ hΔ0 hp₀
        rw [Δ.prefixPos_succ_some hΔ0] at hbad; simp at hbad
  static_win p Δ Γ hdel hΔ := by
    rw [ConstGame.winner_eq_iff] at hΔ ⊢
    rcases hΔ with ⟨hleg, hw⟩ | ⟨hnleg, hpl⟩
    · left
      have hΔ0 : Δ.nth 0 = none := by
        by_contra hsome
        rcases Option.ne_none_iff_exists'.mp hsome with ⟨lm', hlm'⟩
        have h1 := (ConstGame.isLegalRun_iff _ _).mp hleg 1
        rw [Δ.prefixPos_succ_some hlm'] at h1; simp at h1
      have hΓ0 : Γ.nth 0 = none := by
        cases h : Γ.nth 0 with
        | none => rfl
        | some lm =>
            have hlen := Run.length_prefixPos_eq_of_playerRun_eq
              hdel.playerRun_machine hdel.playerRun_env 1
            rw [Δ.prefixPos_succ_none hΔ0, Γ.prefixPos_succ_some h] at hlen; simp at hlen
      refine ⟨(ConstGame.isLegalRun_iff _ _).mpr (fun n ↦ ?_), hw⟩
      rw [Γ.prefixPos_eq_of_none (Nat.zero_le n) hΓ0, Run.prefixPos_zero]
    · right
      obtain ⟨n, lm, hn, hnth, hbad⟩ := ConstGame.exists_first_illegal hnleg
      have h0 : n = 0 := by
        by_contra hne
        have hsome := Δ.isSome_of_lt (Nat.pos_of_ne_zero hne) (by simp [hnth])
        rcases Option.ne_none_iff_exists'.mp hsome with ⟨lm₀, hlm₀⟩
        have hlen := (Δ.prefixPos_prefix_of_le (by omega : 1 ≤ n)).length_le
        rw [Δ.prefixPos_succ_some hlm₀] at hlen; rw [hn] at hlen; simp at hlen
      subst h0
      have hq : lm.1 = p.neg := by
        rcases Player.eq_or_eq_neg p lm.1 with hp' | hneg'
        · exact False.elim (hbad ((ConstGame.isPlayerLegal_iff _ _ _).mp hpl 0 hn lm hnth hp'))
        · exact hneg'
      obtain ⟨lm', hΓ0, hq'⟩ := top_illegal_delay p hdel ⟨lm, hnth, hq⟩
      refine ⟨fun hlegΓ ↦ ?_, (ConstGame.isPlayerLegal_iff _ _ _).mpr (fun m hm lm₂ hnth₂ hm2 ↦ ?_)⟩
      · have h1 := (ConstGame.isLegalRun_iff _ _).mp hlegΓ 1
        rw [Γ.prefixPos_succ_some hΓ0] at h1; simp at h1
      · cases m with
        | zero =>
            rw [hΓ0] at hnth₂; injection hnth₂ with heq; subst heq
            exact False.elim (Player.neg_ne_self p (hq'.symm.trans hm2))
        | succ m' =>
            have hlen := (Γ.prefixPos_prefix_of_le (by omega : 1 ≤ m' + 1)).length_le
            rw [Γ.prefixPos_succ_some hΓ0] at hlen; rw [hm] at hlen; simp at hlen

/-- Elementary static game `⊥` (moveless, won by `env`). -/
def bot : StaticGame := top.neg

theorem bot_eq_top_neg : bot = top.neg := by rfl

@[simp]
theorem neg_neg (G : StaticGame) : G.neg.neg = G := by
  have hlp : G.neg.neg.toConstGame.legalPos = G.toConstGame.legalPos := by
    funext pos
    apply propext
    rw [neg_toConstGame, neg_toConstGame, ConstGame.neg_legalPos_iff, ConstGame.neg_legalPos_iff]
    have hinv : LabMove.neg ∘ LabMove.neg = id := funext LabMove.neg_neg
    simp [List.map_map, hinv]
  have hwl : G.neg.neg.toConstGame.winLegal = G.toConstGame.winLegal := by
    funext r
    rw [neg_toConstGame, neg_toConstGame, ConstGame.neg_winLegal, ConstGame.neg_winLegal,
      Run.neg_neg, Player.neg_neg]
  cases hnn : G.neg.neg with
  | mk c _ _ =>
      cases G with
      | mk c' _ _ =>
          simp only [hnn] at hlp hwl
          cases c with
          | mk lp _ _ wl =>
              cases c' with
              | mk lp' _ _ wl' =>
                  simp only at hlp hwl
                  subst hlp hwl
                  rfl

theorem top_legalPos_iff (pos : Position) : top.legalPos pos ↔ pos = [] := by rfl

theorem bot_legalPos_iff (pos : Position) : bot.legalPos pos ↔ pos = [] := by
  rw [bot, neg_legalPos_iff, top_legalPos_iff, List.map_eq_nil_iff]

@[simp]
theorem top_winner_ofList_nil : top.winner (Run.ofList []) = .machine := by
  rw [ConstGame.winner_of_isLegalRun]
  · rfl
  · rw [ConstGame.isLegalRun_iff]; intro n
    rw [top_legalPos_iff, Run.ofList_prefixPos]; simp

@[simp]
theorem bot_winner_ofList_nil : bot.winner (Run.ofList []) = .env := by
  rw [bot, neg_winner, Run.neg_ofList]; simp

theorem top_winner_of_isLegalRun {r : Run} (h : top.IsLegalRun r) : top.winner r = .machine := by
  rw [ConstGame.winner_of_isLegalRun h]; rfl

theorem bot_winner_of_isLegalRun {r : Run} (h : bot.IsLegalRun r) : bot.winner r = .env := by
  rw [bot, neg_winner, top_winner_of_isLegalRun ((neg_isLegalRun_iff _ _).mp h)]; simp

/-! ### Parallel game operations `∧` and `∨` -/

private theorem filter_posFilterPrefix_eq (q : Player) (b : Bool) (pos : Position) :
    (posFilterPrefix b pos).filter (fun lm ↦ decide (lm.1 = q)) =
      posFilterPrefix b (pos.filterMap (keepPlayerMove q)) := by
  induction pos with
  | nil => simp
  | cons lm rest ih =>
      rcases lm with ⟨p, m⟩
      rw [posFilterPrefix_cons, List.filterMap_cons]
      cases m with
      | nil =>
          by_cases h : p = q <;>
            simp [stripPrefixMove_nil, keepPlayerMove_apply, h, posFilterPrefix_cons, ih]
      | cons b' ms =>
          by_cases h : p = q <;> by_cases hb : b' = b <;>
            simp [stripPrefixMove_cons, keepPlayerMove_apply, h, hb, posFilterPrefix_cons, ih]

private theorem take_prefixPos_eq (r : Run) (M n : ℕ) (hn : n ≤ (r.prefixPos M).length) :
    (r.prefixPos M).take n = r.prefixPos n := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, r.prefixPos_getElem?, r.prefixPos_getElem?]
  have hM : n ≤ M := le_trans hn (r.prefixPos_length_le M)
  by_cases hk : k < n
  · have hkM : k < M := lt_of_lt_of_le hk hM
    simp [hk, hkM]
  · simp [hk]

private theorem parAnd_component_legal_contradiction (G : StaticGame) (b : Bool) (p : Player)
    {Δ Γ : Run} (hdel : IsDelay p Δ Γ) {kΔ kΓ : ℕ}
    (hlegΔ : G.legalPos (posFilterPrefix b (Δ.prefixPos (kΔ + 1))))
    (hbadΓ : ¬ G.legalPos (posFilterPrefix b (Γ.prefixPos (kΓ + 1))))
    (hlegΓ_prev : G.legalPos (posFilterPrefix b (Γ.prefixPos kΓ)))
    {m : Move} (hΔk : Δ.nth kΔ = some (p, b :: m)) (hΓk : Γ.nth kΓ = some (p, b :: m))
    (hsame_j : Δ.playerCount p kΔ = Γ.playerCount p kΓ) : False := by
  let pos₁ := posFilterPrefix b (Δ.prefixPos (kΔ + 1))
  let pos₂ := posFilterPrefix b (Γ.prefixPos (kΓ + 1))
  have hdel_b := hdel.filterPrefix b
  have hpr : Δ.playerRun p = Γ.playerRun p := hdel.playerRun_eq p
  have hpropp : Δ.playerRun p.neg = Γ.playerRun p.neg := hdel.playerRun_eq p.neg
  have hcnt1 : Δ.playerCount p (kΔ + 1) = Γ.playerCount p (kΓ + 1) := by
    rw [Δ.playerCount_succ_some hΔk, Γ.playerCount_succ_some hΓk, hsame_j]
  have hp_eq : pos₁.filter (fun lm ↦ decide (lm.1 = p)) =
      pos₂.filter (fun lm ↦ decide (lm.1 = p)) := by
    simp only [pos₁, pos₂, filter_posFilterPrefix_eq]
    congr 1
    have h1 := (Δ.filterMap_prefixPos_eq (keepPlayerMove p) (kΔ + 1)).symm
    have h2 := (Γ.filterMap_prefixPos_eq (keepPlayerMove p) (kΓ + 1)).symm
    rw [← Δ.playerCount_eq_filterMap_length p (kΔ + 1)] at h1
    rw [← Γ.playerCount_eq_filterMap_length p (kΓ + 1)] at h2
    rw [h1, h2, ← Run.playerRun_eq_filterMap, ← Run.playerRun_eq_filterMap, hpr, hcnt1]
  have hopp_le : Δ.playerCount p.neg (kΔ + 1) ≤ Γ.playerCount p.neg (kΓ + 1) := by
    have hne : p ≠ p.neg := (Player.neg_ne_self p).symm
    have h1 : Δ.playerCount p.neg (kΔ + 1) = Δ.playerCount p.neg kΔ := by
      rw [Δ.playerCount_succ_some hΔk]; simp [hne]
    have h2 : Γ.playerCount p.neg (kΓ + 1) = Γ.playerCount p.neg kΓ := by
      rw [Γ.playerCount_succ_some hΓk]; simp [hne]
    rw [h1, h2]
    exact hdel.oppCount_le_of_playerMoveAt
      ((Run.isPlayerMoveAt_iff p Δ _ kΔ).mpr ⟨rfl, b :: m, hΔk⟩)
      ((Run.isPlayerMoveAt_iff p Γ _ kΓ).mpr ⟨hsame_j.symm, b :: m, hΓk⟩)
  have hopp_pref : pos₁.filter (fun lm ↦ decide (lm.1 = p.neg)) <+:
      pos₂.filter (fun lm ↦ decide (lm.1 = p.neg)) := by
    simp only [pos₁, pos₂, filter_posFilterPrefix_eq]
    have h1 := (Δ.filterMap_prefixPos_eq (keepPlayerMove p.neg) (kΔ + 1)).symm
    have h2 := (Γ.filterMap_prefixPos_eq (keepPlayerMove p.neg) (kΓ + 1)).symm
    rw [← Δ.playerCount_eq_filterMap_length p.neg (kΔ + 1)] at h1
    rw [← Γ.playerCount_eq_filterMap_length p.neg (kΓ + 1)] at h2
    rw [h1, h2, ← Run.playerRun_eq_filterMap, ← Run.playerRun_eq_filterMap, hpropp,
      posFilterPrefix_eq_filterMap, posFilterPrefix_eq_filterMap]
    exact list_filterMap_prefix (stripPrefixMove b)
      ((Γ.playerRun p.neg).prefixPos_prefix_of_le hopp_le)
  have hpos1_eq : pos₁ = (Δ.filterPrefix b).prefixPos pos₁.length := by
    simp only [pos₁, Run.filterPrefix_eq_filterMap, posFilterPrefix_eq_filterMap]
    exact (Δ.filterMap_prefixPos_eq (stripPrefixMove b) (kΔ + 1)).symm
  have hpos2_eq : pos₂ = (Γ.filterPrefix b).prefixPos pos₂.length := by
    simp only [pos₂, Run.filterPrefix_eq_filterMap, posFilterPrefix_eq_filterMap]
    exact (Γ.filterMap_prefixPos_eq (stripPrefixMove b) (kΓ + 1)).symm
  have hcnt : ∀ n : ℕ, (pos₂.take n).countP (fun lm ↦ decide (lm.1 = p)) ≤
      (pos₁.take n).countP (fun lm ↦ decide (lm.1 = p)) := by
    intro n
    by_cases hn : n ≤ pos₁.length
    · have ht1 : pos₁.take n = (Δ.filterPrefix b).prefixPos n := by
        conv_lhs => rw [hpos1_eq]
        exact take_prefixPos_eq (Δ.filterPrefix b) pos₁.length n (by rw [← hpos1_eq]; exact hn)
      rw [ht1, ← Run.playerCount_eq_countP]
      have h2le : (pos₂.take n).countP (fun lm ↦ decide (lm.1 = p)) ≤
          (Γ.filterPrefix b).playerCount p n := by
        by_cases hn2 : n ≤ pos₂.length
        · have ht2 : pos₂.take n = (Γ.filterPrefix b).prefixPos n := by
            conv_lhs => rw [hpos2_eq]
            exact take_prefixPos_eq (Γ.filterPrefix b) pos₂.length n
              (by rw [← hpos2_eq]; exact hn2)
          rw [ht2, ← Run.playerCount_eq_countP]
        · rw [List.take_of_length_le (by omega), hpos2_eq, ← Run.playerCount_eq_countP]
          exact (Γ.filterPrefix b).playerCount_mono p (by omega)
      exact le_trans h2le (hdel_b.playerCount_le n)
    · rw [List.take_of_length_le (l := pos₁) (by omega)]
      have htot : pos₁.countP (fun lm ↦ decide (lm.1 = p)) =
          pos₂.countP (fun lm ↦ decide (lm.1 = p)) := by
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter, hp_eq]
      rw [htot]
      rcases List.take_prefix n pos₂ with ⟨t, ht⟩
      conv_rhs => rw [← ht, List.countP_append]
      omega
  have hpl2 := G.isPlayerLegal_of_prefix_delay p hlegΔ hp_eq hopp_pref hcnt
  let prev := posFilterPrefix b (Γ.prefixPos kΓ)
  have hpos2_split : pos₂ = prev ++ [(p, m)] := by
    simp only [pos₂, prev, Γ.prefixPos_succ_some hΓk, posFilterPrefix_append,
      posFilterPrefix_singleton_cons, ↓reduceIte]
  have hstep := (ConstGame.isPlayerLegal_iff _ _ _).mp hpl2 prev.length (by
      rw [Run.ofList_prefixPos, hpos2_split, List.take_left]
      exact hlegΓ_prev)
    (p, m) (by rw [Run.ofList_nth, hpos2_split, List.getElem?_append_right (le_refl _)]; simp) rfl
  rw [Run.ofList_prefixPos, hpos2_split, List.take_of_length_le (by simp)] at hstep
  rw [← hpos2_split] at hstep
  exact hbadΓ hstep

private noncomputable def parAndConst (A B : ConstGame) : ConstGame where
  legalPos pos :=
    (∀ lm ∈ pos, lm.2 ≠ []) ∧
    A.legalPos (posFilterPrefix false pos) ∧
    B.legalPos (posFilterPrefix true pos)
  legalPos_nil :=
    ⟨(fun _ h ↦ by cases h), by simp [A.legalPos_nil], by simp [B.legalPos_nil]⟩
  legalPos_prefix {pos lm} h := by
    rcases h with ⟨hne, hA, hB⟩
    refine ⟨fun x hx ↦ hne x (List.mem_append_left _ hx), ?_, ?_⟩
    · rw [posFilterPrefix_append] at hA
      exact A.legalPos_of_prefix (List.prefix_append _ _) hA
    · rw [posFilterPrefix_append] at hB
      exact B.legalPos_of_prefix (List.prefix_append _ _) hB
  winLegal r :=
    if A.winLegal (r.filterPrefix false) = .machine ∧
       B.winLegal (r.filterPrefix true) = .machine then .machine else .env

private theorem parAndConst_isLegalRun_components (A B : ConstGame) {r : Run}
    (h : (parAndConst A B).IsLegalRun r) :
    A.IsLegalRun (r.filterPrefix false) ∧ B.IsLegalRun (r.filterPrefix true) := by
  have hcomp : ∀ (C : ConstGame) (b : Bool),
      (∀ n, C.legalPos (posFilterPrefix b (r.prefixPos n))) → C.IsLegalRun (r.filterPrefix b) := by
    intro C b hC
    rw [ConstGame.isLegalRun_iff]
    intro m
    by_cases hex : ∃ n, m ≤ (posFilterPrefix b (r.prefixPos n)).length
    · obtain ⟨n, hn⟩ := hex
      have heq : posFilterPrefix b (r.prefixPos n) =
          (r.filterPrefix b).prefixPos (posFilterPrefix b (r.prefixPos n)).length := by
        rw [Run.filterPrefix_eq_filterMap, posFilterPrefix_eq_filterMap]
        exact (r.filterMap_prefixPos_eq (stripPrefixMove b) n).symm
      exact C.legalPos_of_prefix (heq ▸ (r.filterPrefix b).prefixPos_prefix_of_le hn) (hC n)
    · push Not at hex
      classical
      have hex_ub : ∃ M, ∀ k, (posFilterPrefix b (r.prefixPos k)).length ≤ M :=
        ⟨m, fun k ↦ Nat.le_of_lt (hex k)⟩
      let M := Nat.find hex_ub
      have hM_ub : ∀ k, (posFilterPrefix b (r.prefixPos k)).length ≤ M := Nat.find_spec hex_ub
      have hex_max : ∃ n, ∀ k, (posFilterPrefix b (r.prefixPos k)).length ≤
          (posFilterPrefix b (r.prefixPos n)).length := by
        by_cases hM0 : M = 0
        · exact ⟨0, fun k ↦ by have := hM_ub k; omega⟩
        · have hnot : ¬ ∀ k, (posFilterPrefix b (r.prefixPos k)).length ≤ M - 1 :=
            Nat.find_min hex_ub (show M - 1 < M by omega)
          push Not at hnot
          rcases hnot with ⟨n, hn⟩
          exact ⟨n, fun k ↦ le_trans (hM_ub k) (by omega)⟩
      obtain ⟨n, hn⟩ := hex_max
      have hnone : (r.filterPrefix b).nth (posFilterPrefix b (r.prefixPos n)).length = none := by
        rw [Run.filterPrefix_eq_filterMap, Run.filterMap_nth_eq_none_iff]
        intro k; rw [← posFilterPrefix_eq_filterMap]; exact hn k
      have hle : (posFilterPrefix b (r.prefixPos n)).length ≤ m := Nat.le_of_lt (hex n)
      rw [(r.filterPrefix b).prefixPos_eq_of_none hle hnone]
      have heq : (r.filterPrefix b).prefixPos (posFilterPrefix b (r.prefixPos n)).length =
          posFilterPrefix b (r.prefixPos n) := by
        rw [Run.filterPrefix_eq_filterMap, posFilterPrefix_eq_filterMap]
        exact r.filterMap_prefixPos_eq (stripPrefixMove b) n
      rw [heq]
      exact hC n
  have h' := (ConstGame.isLegalRun_iff _ _).mp h
  exact ⟨hcomp A false (fun n ↦ (h' n).2.1), hcomp B true (fun n ↦ (h' n).2.2)⟩

private theorem parAnd_static_legal_aux (A B : StaticGame) (p : Player) {Δ Γ : Run}
    (hdel : IsDelay p Δ Γ)
    (hΔ : (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p Δ) :
    (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p Γ := by
  rw [ConstGame.isPlayerLegal_iff] at hΔ ⊢
  intro n hΓn lm hΓnth hp
  rcases lm with ⟨q, m⟩
  simp only at hp; subst q
  by_contra hbadΓ
  let j := Γ.playerCount p n
  have hΓ_at : Γ.IsPlayerMoveAt p j n := (Run.isPlayerMoveAt_iff p Γ j n).mpr ⟨rfl, m, hΓnth⟩
  have hpr : Δ.playerRun p = Γ.playerRun p := hdel.playerRun_eq p
  have hΔ_ex : ∃ kΔ, Δ.IsPlayerMoveAt p j kΔ := by
    rw [Run.exists_isPlayerMoveAt_iff, hpr, ← Run.exists_isPlayerMoveAt_iff]
    exact ⟨n, hΓ_at⟩
  obtain ⟨kΔ, hkΔ⟩ := hΔ_ex
  have hkΔ' := (Run.isPlayerMoveAt_iff p Δ j kΔ).mp hkΔ
  have hΔnth : Δ.nth kΔ = some (p, m) := by
    rcases hkΔ'.2 with ⟨m', hm'⟩
    have h1 : (Δ.playerRun p).nth j = some (p, m') := by
      have hlt : j < ((Δ.prefixPos (kΔ + 1)).filterMap (keepPlayerMove p)).length := by
        rw [← Δ.playerCount_eq_filterMap_length, Δ.playerCount_succ_some hm', hkΔ'.1]; simp
      rw [Run.playerRun_eq_filterMap, Δ.filterMap_nth_eq_of_lt _ hlt, Δ.prefixPos_succ_some hm',
        List.filterMap_append,
        List.getElem?_append_right (by rw [← Δ.playerCount_eq_filterMap_length, hkΔ'.1]),
        ← Δ.playerCount_eq_filterMap_length, hkΔ'.1]
      simp
    have h2 : (Γ.playerRun p).nth j = some (p, m) := by
      have hlt : j < ((Γ.prefixPos (n + 1)).filterMap (keepPlayerMove p)).length := by
        rw [← Γ.playerCount_eq_filterMap_length, Γ.playerCount_succ_some hΓnth]; simp [j]
      rw [Run.playerRun_eq_filterMap, Γ.filterMap_nth_eq_of_lt _ hlt, Γ.prefixPos_succ_some hΓnth,
        List.filterMap_append,
        List.getElem?_append_right (by rw [← Γ.playerCount_eq_filterMap_length]),
        ← Γ.playerCount_eq_filterMap_length]
      simp [j]
    rw [hpr, h2] at h1
    injection h1 with heq; injection heq with _ hm_eq
    simpa [hm_eq] using hm'
  by_cases hlegΔ : (parAndConst A.toConstGame B.toConstGame).legalPos (Δ.prefixPos (kΔ + 1))
  · cases m with
    | nil =>
        have hmem : (p, ([] : Move)) ∈ Δ.prefixPos (kΔ + 1) := by
          rw [Δ.prefixPos_succ_some hΔnth]; simp
        exact hlegΔ.1 _ hmem rfl
    | cons b ms =>
        apply hbadΓ
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [Γ.prefixPos_succ_some hΓnth, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hΓn.1 x hx
          · simp
        · cases b
          · by_contra hbadA
            exact parAnd_component_legal_contradiction A false p hdel hlegΔ.2.1 hbadA hΓn.2.1
              hΔnth hΓnth hkΔ'.1
          · rw [Γ.prefixPos_succ_some hΓnth, posFilterPrefix_append]
            simpa using hΓn.2.1
        · cases b
          · rw [Γ.prefixPos_succ_some hΓnth, posFilterPrefix_append]
            simpa using hΓn.2.2
          · by_contra hbadB
            exact parAnd_component_legal_contradiction B true p hdel hlegΔ.2.2 hbadB hΓn.2.2
              hΔnth hΓnth hkΔ'.1
  · have hnlegΔ : ¬ (parAndConst A.toConstGame B.toConstGame).IsLegalRun Δ :=
      fun h ↦ hlegΔ ((ConstGame.isLegalRun_iff _ _).mp h (kΔ + 1))
    obtain ⟨r, lmr, hΔr, hΔrnth, hbadΔr⟩ := ConstGame.exists_first_illegal hnlegΔ
    have hr_le : r ≤ kΔ := by
      by_contra hgt; push Not at hgt
      exact hlegΔ (ConstGame.legalPos_of_prefix
        (Δ.prefixPos_prefix_of_le (by omega : kΔ + 1 ≤ r)) hΔr)
    have hlmr_opp : lmr.1 = p.neg := by
      rcases Player.eq_or_eq_neg p lmr.1 with hp' | hopp
      · exact False.elim (hbadΔr (hΔ r hΔr lmr hΔrnth hp'))
      · exact hopp
    rcases lmr with ⟨qr, mr⟩
    simp only at hlmr_opp; subst qr
    let jr := Δ.playerCount p.neg r
    have hΔr_at : Δ.IsPlayerMoveAt p.neg jr r :=
      (Run.isPlayerMoveAt_iff p.neg Δ jr r).mpr ⟨rfl, mr, hΔrnth⟩
    have hpropp : Δ.playerRun p.neg = Γ.playerRun p.neg := hdel.playerRun_eq p.neg
    have hΓr_ex : ∃ rΓ, Γ.IsPlayerMoveAt p.neg jr rΓ := by
      rw [Run.exists_isPlayerMoveAt_iff, ← hpropp, ← Run.exists_isPlayerMoveAt_iff]
      exact ⟨r, hΔr_at⟩
    obtain ⟨rΓ, hrΓ⟩ := hΓr_ex
    have hrΓ' := (Run.isPlayerMoveAt_iff p.neg Γ jr rΓ).mp hrΓ
    have hr_lt : r < kΔ := by
      rcases lt_or_eq_of_le hr_le with hlt | rfl
      · exact hlt
      · rw [hΔnth] at hΔrnth; injection hΔrnth with heq
        exact False.elim (Player.neg_ne_self p (congrArg Prod.fst heq).symm)
    have hjr_lt : jr < Γ.playerCount p.neg n := by
      have hstep := Δ.playerCount_succ_some (p := p.neg) hΔrnth
      simp only [↓reduceIte] at hstep
      have h1 := Δ.playerCount_mono p.neg (by omega : r + 1 ≤ kΔ)
      have h2 := hdel.oppCount_le_of_playerMoveAt hkΔ hΓ_at
      omega
    have hrΓ_lt : rΓ < n := by
      by_contra hge
      have := Γ.playerCount_mono p.neg (Nat.le_of_not_lt hge)
      rw [hrΓ'.1] at this; omega
    have hΓrnth : Γ.nth rΓ = some (p.neg, mr) := by
      rcases hrΓ'.2 with ⟨mr', hmr'⟩
      have h1 : (Δ.playerRun p.neg).nth jr = some (p.neg, mr) := by
        have hlt : jr < ((Δ.prefixPos (r + 1)).filterMap (keepPlayerMove p.neg)).length := by
          rw [← Δ.playerCount_eq_filterMap_length, Δ.playerCount_succ_some hΔrnth]; simp [jr]
        rw [Run.playerRun_eq_filterMap, Δ.filterMap_nth_eq_of_lt _ hlt,
          Δ.prefixPos_succ_some hΔrnth, List.filterMap_append,
          List.getElem?_append_right (by rw [← Δ.playerCount_eq_filterMap_length]),
          ← Δ.playerCount_eq_filterMap_length]
        simp [jr]
      have h2 : (Γ.playerRun p.neg).nth jr = some (p.neg, mr') := by
        have hlt : jr < ((Γ.prefixPos (rΓ + 1)).filterMap (keepPlayerMove p.neg)).length := by
          rw [← Γ.playerCount_eq_filterMap_length, Γ.playerCount_succ_some hmr', hrΓ'.1]; simp
        rw [Run.playerRun_eq_filterMap, Γ.filterMap_nth_eq_of_lt _ hlt, Γ.prefixPos_succ_some hmr',
          List.filterMap_append,
          List.getElem?_append_right (by rw [← Γ.playerCount_eq_filterMap_length, hrΓ'.1]),
          ← Γ.playerCount_eq_filterMap_length, hrΓ'.1]
        simp
      rw [hpropp, h2] at h1
      injection h1 with heq; injection heq with _ hmeq
      simpa [hmeq] using hmr'
    have hlegΓr : (parAndConst A.toConstGame B.toConstGame).legalPos (Γ.prefixPos (rΓ + 1)) :=
      ConstGame.legalPos_of_prefix (Γ.prefixPos_prefix_of_le (by omega : rΓ + 1 ≤ n)) hΓn
    cases mr with
    | nil =>
        have hmem : (p.neg, ([] : Move)) ∈ Γ.prefixPos (rΓ + 1) := by
          rw [Γ.prefixPos_succ_some hΓrnth]; simp
        exact hlegΓr.1 _ hmem rfl
    | cons b ms =>
        apply hbadΔr
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          rw [Δ.prefixPos_succ_some hΔrnth, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hΔr.1 x hx
          · simp
        · cases b
          · by_contra hbadA
            exact parAnd_component_legal_contradiction A false p.neg hdel.symm_neg hlegΓr.2.1
              hbadA hΔr.2.1 hΓrnth hΔrnth hrΓ'.1
          · rw [Δ.prefixPos_succ_some hΔrnth, posFilterPrefix_append]
            simpa using hΔr.2.1
        · cases b
          · rw [Δ.prefixPos_succ_some hΔrnth, posFilterPrefix_append]
            simpa using hΔr.2.2
          · by_contra hbadB
            exact parAnd_component_legal_contradiction B true p.neg hdel.symm_neg hlegΓr.2.2
              hbadB hΔr.2.2 hΓrnth hΔrnth hrΓ'.1

/-- Parallel conjunction `A ∧ B` of two static games. -/
noncomputable def parAnd (A B : StaticGame) : StaticGame where
  toConstGame := parAndConst A.toConstGame B.toConstGame
  static_legal p Δ Γ hdel hΔ := parAnd_static_legal_aux A B p hdel hΔ
  static_win p Δ Γ hdel hΔ := by
    have hplΔ : (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p Δ :=
      ConstGame.isPlayerLegal_of_winner hΔ
    have hplΓ : (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p Γ :=
      parAnd_static_legal_aux A B p hdel hplΔ
    by_cases hlegΓ : (parAndConst A.toConstGame B.toConstGame).IsLegalRun Γ
    · have hplΓ_opp : (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p.neg Γ :=
        ConstGame.isPlayerLegal_of_isLegalRun hlegΓ p.neg
      have hplΔ_opp : (parAndConst A.toConstGame B.toConstGame).IsPlayerLegal p.neg Δ :=
        parAnd_static_legal_aux A B p.neg hdel.symm_neg hplΓ_opp
      have hlegΔ : (parAndConst A.toConstGame B.toConstGame).IsLegalRun Δ := by
        rw [ConstGame.isLegalRun_iff_both_playerLegal]
        cases p with
        | machine =>
            simp only [Player.neg_machine] at hplΔ_opp
            exact ⟨hplΔ, hplΔ_opp⟩
        | env =>
            simp only [Player.neg_env] at hplΔ_opp
            exact ⟨hplΔ_opp, hplΔ⟩
      have ⟨hΔA, hΔB⟩ := parAndConst_isLegalRun_components A.toConstGame B.toConstGame hlegΔ
      have ⟨hΓA, hΓB⟩ := parAndConst_isLegalRun_components A.toConstGame B.toConstGame hlegΓ
      rw [ConstGame.winner_of_isLegalRun hlegΔ] at hΔ
      rw [ConstGame.winner_of_isLegalRun hlegΓ]
      cases p with
      | machine =>
          have hwΔ : A.winLegal (Δ.filterPrefix false) = .machine ∧
              B.winLegal (Δ.filterPrefix true) = .machine := by
            by_cases hc : A.winLegal (Δ.filterPrefix false) = .machine ∧
                B.winLegal (Δ.filterPrefix true) = .machine
            · exact hc
            · simp [parAndConst, hc] at hΔ
          have hAwin : A.winner (Γ.filterPrefix false) = .machine :=
            A.static_win .machine _ _ (hdel.filterPrefix false)
              (by rw [ConstGame.winner_of_isLegalRun hΔA]; exact hwΔ.1)
          have hBwin : B.winner (Γ.filterPrefix true) = .machine :=
            B.static_win .machine _ _ (hdel.filterPrefix true)
              (by rw [ConstGame.winner_of_isLegalRun hΔB]; exact hwΔ.2)
          rw [ConstGame.winner_of_isLegalRun hΓA] at hAwin
          rw [ConstGame.winner_of_isLegalRun hΓB] at hBwin
          simp [parAndConst, hAwin, hBwin]
      | env =>
          have hwΔ : A.winLegal (Δ.filterPrefix false) = .env ∨
              B.winLegal (Δ.filterPrefix true) = .env := by
            simp only [parAndConst] at hΔ
            cases hA : A.winLegal (Δ.filterPrefix false) <;>
              cases hB : B.winLegal (Δ.filterPrefix true) <;> simp [hA, hB] at hΔ ⊢
          rcases hwΔ with hA | hB
          · have hAwin : A.winner (Γ.filterPrefix false) = .env :=
              A.static_win .env _ _ (hdel.filterPrefix false)
                (by rw [ConstGame.winner_of_isLegalRun hΔA]; exact hA)
            rw [ConstGame.winner_of_isLegalRun hΓA] at hAwin
            simp [parAndConst, hAwin]
          · have hBwin : B.winner (Γ.filterPrefix true) = .env :=
              B.static_win .env _ _ (hdel.filterPrefix true)
                (by rw [ConstGame.winner_of_isLegalRun hΔB]; exact hB)
            rw [ConstGame.winner_of_isLegalRun hΓB] at hBwin
            simp [parAndConst, hBwin]
    · exact (ConstGame.winner_eq_iff _ _ _).mpr (Or.inr ⟨hlegΓ, hplΓ⟩)

/-- Parallel disjunction `A ∨ B := ¬(¬A ∧ ¬B)` of two static games. -/
noncomputable def parOr (A B : StaticGame) : StaticGame :=
  (parAnd A.neg B.neg).neg

theorem parAnd_legalPos_iff (A B : StaticGame) (pos : Position) :
    (parAnd A B).legalPos pos ↔
      (∀ lm ∈ pos, lm.2 ≠ []) ∧
      A.legalPos (posFilterPrefix false pos) ∧
      B.legalPos (posFilterPrefix true pos) := by rfl

theorem parOr_legalPos_iff (A B : StaticGame) (pos : Position) :
    (parOr A B).legalPos pos ↔
      (∀ lm ∈ pos, lm.2 ≠ []) ∧
      A.legalPos (posFilterPrefix false pos) ∧
      B.legalPos (posFilterPrefix true pos) := by
  rw [parOr, neg_legalPos_iff, parAnd_legalPos_iff, neg_legalPos_iff, neg_legalPos_iff,
    posFilterPrefix_map_neg, posFilterPrefix_map_neg]
  have hinv : LabMove.neg ∘ LabMove.neg = id := funext LabMove.neg_neg
  simp only [List.mem_map, List.map_map, hinv, List.map_id]
  constructor
  · rintro ⟨hne, hA, hB⟩
    exact ⟨fun lm hlm ↦ by simpa using hne lm.neg ⟨lm, hlm, rfl⟩, hA, hB⟩
  · rintro ⟨hne, hA, hB⟩
    exact ⟨by rintro _ ⟨lm, hlm, rfl⟩; simpa using hne lm hlm, hA, hB⟩

theorem parAnd_isLegalRun_components (A B : StaticGame) {r : Run}
    (h : (parAnd A B).IsLegalRun r) :
    A.IsLegalRun (r.filterPrefix false) ∧ B.IsLegalRun (r.filterPrefix true) :=
  parAndConst_isLegalRun_components A.toConstGame B.toConstGame h

theorem parOr_isLegalRun_components (A B : StaticGame) {r : Run}
    (h : (parOr A B).IsLegalRun r) :
    A.IsLegalRun (r.filterPrefix false) ∧ B.IsLegalRun (r.filterPrefix true) := by
  have h' : (parAnd A.neg B.neg).IsLegalRun r.neg := (neg_isLegalRun_iff _ r).mp h
  have ⟨hA, hB⟩ := parAnd_isLegalRun_components A.neg B.neg h'
  rw [Run.filterPrefix_neg, neg_isLegalRun_iff, Run.neg_neg] at hA hB
  exact ⟨hA, hB⟩

theorem parAnd_winner_of_isLegalRun (A B : StaticGame) {r : Run}
    (hleg : (parAnd A B).IsLegalRun r) :
    (parAnd A B).winner r = .machine ↔
      A.winner (r.filterPrefix false) = .machine ∧
      B.winner (r.filterPrefix true) = .machine := by
  have ⟨hA, hB⟩ := parAnd_isLegalRun_components A B hleg
  rw [ConstGame.winner_of_isLegalRun hleg, ConstGame.winner_of_isLegalRun hA,
    ConstGame.winner_of_isLegalRun hB]
  simp only [parAnd, parAndConst]
  cases A.winLegal (r.filterPrefix false) <;> cases B.winLegal (r.filterPrefix true) <;> simp

theorem parOr_winner_of_isLegalRun (A B : StaticGame) {r : Run}
    (hleg : (parOr A B).IsLegalRun r) :
    (parOr A B).winner r = .machine ↔
      A.winner (r.filterPrefix false) = .machine ∨
      B.winner (r.filterPrefix true) = .machine := by
  have hleg' : (parAnd A.neg B.neg).IsLegalRun r.neg := (neg_isLegalRun_iff _ r).mp hleg
  rw [parOr, neg_winner]
  have h1 : ((parAnd A.neg B.neg).winner r.neg).neg = .machine ↔
      (parAnd A.neg B.neg).winner r.neg ≠ .machine := by
    cases (parAnd A.neg B.neg).winner r.neg <;> simp
  rw [h1, ne_eq, parAnd_winner_of_isLegalRun A.neg B.neg hleg']
  simp only [neg_winner, Run.filterPrefix_neg, Run.neg_neg]
  cases A.winner (r.filterPrefix false) <;> cases B.winner (r.filterPrefix true) <;> simp

/-! ### Choice game operations `⊓` and `⊔` -/

private def chAndConst (A B : ConstGame) : ConstGame where
  legalPos
    | [] => True
    | (.env, [false]) :: rest => A.legalPos rest
    | (.env, [true]) :: rest => B.legalPos rest
    | _ :: _ => False
  legalPos_nil := trivial
  legalPos_prefix {pos lm} h := by
    cases pos with
    | nil => trivial
    | cons hd tl =>
        rcases hd with ⟨p, m⟩
        cases p with
        | machine => cases h
        | env =>
            cases m with
            | nil => cases h
            | cons b ms =>
                cases ms with
                | cons _ _ => cases b <;> cases h
                | nil =>
                    cases b
                    · exact A.legalPos_prefix h
                    · exact B.legalPos_prefix h
  winLegal r :=
    match r.nth 0 with
    | none => .machine
    | some (.env, [false]) => A.winLegal r.tail
    | some (.env, [true]) => B.winLegal r.tail
    | some _ => .machine

private theorem isDelay_tail_of_same_head {p : Player} {Δ Γ : Run} {lm : LabMove}
    (hdel : IsDelay p Δ Γ) (hΔ0 : Δ.nth 0 = some lm) (hΓ0 : Γ.nth 0 = some lm) :
    IsDelay p Δ.tail Γ.tail := by
  have hpr_tail : ∀ (q : Player) (r : Run), r.nth 0 = some lm →
      r.tail.playerRun q =
        if lm.1 = q then (r.playerRun q).tail else r.playerRun q := by
    intro q r hr0
    apply Run.ext; funext j
    by_cases hq : lm.1 = q
    · simp only [hq, ↓reduceIte, Run.tail_nth]
      have hlen : ∀ n, (r.prefixPos (n + 1)).filterMap (keepPlayerMove q) =
          lm :: (r.tail.prefixPos n).filterMap (keepPlayerMove q) := by
        intro n; rw [r.prefixPos_succ_eq_cons hr0, List.filterMap_cons]
        simp [keepPlayerMove_apply, hq]
      by_cases hex : ∃ n, j < ((r.tail.prefixPos n).filterMap (keepPlayerMove q)).length
      · obtain ⟨n, hn⟩ := hex
        have hn' : j + 1 < ((r.prefixPos (n + 1)).filterMap (keepPlayerMove q)).length := by
          rw [hlen n, List.length_cons]; omega
        rw [Run.playerRun_eq_filterMap, Run.playerRun_eq_filterMap,
          Run.filterMap_nth_eq_of_lt _ r.tail hn, Run.filterMap_nth_eq_of_lt _ r hn', hlen n]
        rfl
      · push Not at hex
        rw [Run.playerRun_eq_filterMap, (Run.filterMap_nth_eq_none_iff _ r.tail j).mpr hex]
        symm; rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
        intro n
        cases n with
        | zero => simp
        | succ n => rw [hlen n, List.length_cons]; have := hex n; omega
    · simp only [hq, ↓reduceIte]
      have hlen : ∀ n, (r.prefixPos (n + 1)).filterMap (keepPlayerMove q) =
          (r.tail.prefixPos n).filterMap (keepPlayerMove q) := by
        intro n; rw [r.prefixPos_succ_eq_cons hr0, List.filterMap_cons]
        simp [keepPlayerMove_apply, hq]
      by_cases hex : ∃ n, j < ((r.tail.prefixPos n).filterMap (keepPlayerMove q)).length
      · obtain ⟨n, hn⟩ := hex
        have hn' : j < ((r.prefixPos (n + 1)).filterMap (keepPlayerMove q)).length := by
          rw [hlen n]; exact hn
        rw [Run.playerRun_eq_filterMap, Run.playerRun_eq_filterMap,
          Run.filterMap_nth_eq_of_lt _ r.tail hn, Run.filterMap_nth_eq_of_lt _ r hn', hlen n]
      · push Not at hex
        rw [Run.playerRun_eq_filterMap, (Run.filterMap_nth_eq_none_iff _ r.tail j).mpr hex]
        symm; rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
        intro n
        cases n with
        | zero => simp
        | succ n => rw [hlen n]; exact hex n
  rw [isDelay_iff]
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · rw [hpr_tail .machine Δ hΔ0, hpr_tail .machine Γ hΓ0, hdel.playerRun_machine]
  · rw [hpr_tail .env Δ hΔ0, hpr_tail .env Γ hΓ0, hdel.playerRun_env]
  · have h1 := hdel.playerCount_le (n + 1)
    rw [Run.playerCount_eq_countP, Run.playerCount_eq_countP] at h1 ⊢
    rw [Δ.prefixPos_succ_eq_cons hΔ0, Γ.prefixPos_succ_eq_cons hΓ0,
      List.countP_cons, List.countP_cons] at h1
    omega

private theorem chAnd_head_eq_of_delay_env {Δ Γ : Run} {m : Move}
    (hdel : IsDelay .machine Δ Γ) (hΔ0 : Δ.nth 0 = some (.env, m)) :
    Γ.nth 0 = some (.env, m) := by
  have h1 : Δ.playerCount .env 1 = 1 := by rw [Δ.playerCount_succ_some hΔ0]; simp
  have hle : 1 ≤ Γ.playerCount .env 1 := by
    have := hdel.symm_neg.playerCount_le 1; simp only [Player.neg_machine] at this; omega
  cases hΓ0 : Γ.nth 0 with
  | none =>
      rw [Γ.playerCount_succ_none hΓ0, Run.playerCount_zero] at hle; omega
  | some lm =>
      have hq : lm.1 = .env := by
        have h2 := Γ.playerCount_succ_some (p := .env) hΓ0
        simp only [Run.playerCount_zero, zero_add] at h2
        by_contra hne; simp [hne] at h2; omega
      rcases lm with ⟨q, m'⟩; simp only at hq; subst q
      have hpr1 : (Δ.playerRun .env).nth 0 = some (.env, m) := by
        have hlt : 0 < ((Δ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
          rw [Δ.prefixPos_succ_some hΔ0]; simp
        rw [Run.playerRun_eq_filterMap, Δ.filterMap_nth_eq_of_lt _ hlt, Δ.prefixPos_succ_some hΔ0]
        simp
      have hpr2 : (Γ.playerRun .env).nth 0 = some (.env, m') := by
        have hlt : 0 < ((Γ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
          rw [Γ.prefixPos_succ_some hΓ0]; simp
        rw [Run.playerRun_eq_filterMap, Γ.filterMap_nth_eq_of_lt _ hlt, Γ.prefixPos_succ_some hΓ0]
        simp
      rw [hdel.playerRun_env, hpr2] at hpr1
      injection hpr1 with heq; injection heq with _ hmeq; subst hmeq; rfl

private theorem chAnd_first_move_illegal (A B : ConstGame) {r : Run} {lm : LabMove}
    (hr0 : r.nth 0 = some lm) (hbad : ¬ (chAndConst A B).legalPos [lm]) :
    (chAndConst A B).winner r = lm.1.neg ∧ (chAndConst A B).IsPlayerLegal lm.1.neg r := by
  have hbad1 : ¬ (chAndConst A B).legalPos (r.prefixPos 1) := by
    rw [r.prefixPos_succ_some hr0, Run.prefixPos_zero, List.nil_append]; exact hbad
  have hpl := (ConstGame.not_isPlayerLegal_of_first_illegal (G := chAndConst A B)
    (by rw [Run.prefixPos_zero]; trivial) hr0 hbad1).2
  exact ⟨(ConstGame.winner_eq_iff _ _ _).mpr
    (Or.inr ⟨fun h ↦ hbad1 ((ConstGame.isLegalRun_iff _ _).mp h 1), hpl⟩), hpl⟩

/-- Choice conjunction `A ⊓ B` of two static games. -/
def chAnd (A B : StaticGame) : StaticGame where
  toConstGame := chAndConst A.toConstGame B.toConstGame
  static_legal p Δ Γ hdel hΔ := by
    cases hΔ0 : Δ.nth 0 with
    | none =>
        have hΓ0 : Γ.nth 0 = none := by
          have hlen := Run.length_prefixPos_eq_of_playerRun_eq
            hdel.playerRun_machine hdel.playerRun_env 1
          cases h : Γ.nth 0 with
          | none => rfl
          | some lm =>
              rw [Δ.prefixPos_succ_none hΔ0, Γ.prefixPos_succ_some h] at hlen; simp at hlen
        rw [ConstGame.isPlayerLegal_iff]
        intro n _ _ hnth _
        rw [Γ.none_of_le (Nat.zero_le n) hΓ0] at hnth; cases hnth
    | some lm =>
        rcases lm with ⟨q, m⟩
        cases q with
        | machine =>
            cases p with
            | machine =>
                have hbad := (ConstGame.isPlayerLegal_iff _ _ _).mp hΔ 0
                  (by rw [Run.prefixPos_zero]; trivial) (.machine, m) hΔ0 rfl
                rw [Δ.prefixPos_succ_some hΔ0, Run.prefixPos_zero, List.nil_append] at hbad
                cases hbad
            | env =>
                have h1 : Δ.playerCount .machine 1 = 1 := by
                  rw [Δ.playerCount_succ_some hΔ0]; simp
                have hle : 1 ≤ Γ.playerCount .machine 1 := by
                  have := hdel.symm_neg.playerCount_le 1
                  simp only [Player.neg_env] at this; omega
                cases hΓ0 : Γ.nth 0 with
                | none =>
                    rw [Γ.playerCount_succ_none hΓ0, Run.playerCount_zero] at hle; omega
                | some lm' =>
                    have hq' : lm'.1 = .machine := by
                      have h2 := Γ.playerCount_succ_some (p := .machine) hΓ0
                      simp only [Run.playerCount_zero, zero_add] at h2
                      by_contra hne; simp [hne] at h2; omega
                    rcases lm' with ⟨q', m'⟩; simp only at hq'; subst q'
                    have hres := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).2
                    simpa using hres
        | env =>
            cases hchoice : m with
            | nil =>
                subst hchoice
                cases p with
                | env =>
                    have hbad := (ConstGame.isPlayerLegal_iff _ _ _).mp hΔ 0
                      (by rw [Run.prefixPos_zero]; trivial) (.env, []) hΔ0 rfl
                    rw [Δ.prefixPos_succ_some hΔ0, Run.prefixPos_zero, List.nil_append] at hbad
                    cases hbad
                | machine =>
                    have hΓ0 := chAnd_head_eq_of_delay_env hdel hΔ0
                    have hres := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).2
                    simpa using hres
            | cons b ms =>
                cases ms with
                | cons b₂ ms₂ =>
                    subst hchoice
                    cases p with
                    | env =>
                        have hbad := (ConstGame.isPlayerLegal_iff _ _ _).mp hΔ 0
                          (by rw [Run.prefixPos_zero]; trivial)
                          (.env, b :: b₂ :: ms₂) hΔ0 rfl
                        rw [Δ.prefixPos_succ_some hΔ0, Run.prefixPos_zero, List.nil_append] at hbad
                        cases b <;> cases hbad
                    | machine =>
                        have hΓ0 := chAnd_head_eq_of_delay_env hdel hΔ0
                        have hres := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0
                          (by cases b <;> exact id)).2
                        simpa using hres
                | nil =>
                    subst hchoice
                    cases hΓ0 : Γ.nth 0 with
                    | none =>
                        have hlen := Run.length_prefixPos_eq_of_playerRun_eq
                          hdel.playerRun_machine hdel.playerRun_env 1
                        rw [Δ.prefixPos_succ_some hΔ0, Γ.prefixPos_succ_none hΓ0] at hlen
                        simp at hlen
                    | some lm' =>
                        rcases lm' with ⟨q', m'⟩
                        cases q' with
                        | machine =>
                            cases p with
                            | machine =>
                                have hΓ0' := chAnd_head_eq_of_delay_env hdel hΔ0
                                rw [hΓ0] at hΓ0'; cases hΓ0'
                            | env =>
                                have hres :=
                                  (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).2
                                simpa using hres
                        | env =>
                            have hmeq : m' = [b] := by
                              have hpr1 : (Δ.playerRun .env).nth 0 = some (.env, [b]) := by
                                have hlt : 0 <
                                    ((Δ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
                                  rw [Δ.prefixPos_succ_some hΔ0]; simp
                                rw [Run.playerRun_eq_filterMap, Δ.filterMap_nth_eq_of_lt _ hlt,
                                  Δ.prefixPos_succ_some hΔ0]; simp
                              have hpr2 : (Γ.playerRun .env).nth 0 = some (.env, m') := by
                                have hlt : 0 <
                                    ((Γ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
                                  rw [Γ.prefixPos_succ_some hΓ0]; simp
                                rw [Run.playerRun_eq_filterMap, Γ.filterMap_nth_eq_of_lt _ hlt,
                                  Γ.prefixPos_succ_some hΓ0]; simp
                              rw [hdel.playerRun_env, hpr2] at hpr1
                              exact (Prod.mk.inj (Option.some.inj hpr1)).2
                            subst hmeq
                            have hdt := isDelay_tail_of_same_head hdel hΔ0 hΓ0
                            cases b
                            · have hΔt : A.IsPlayerLegal p Δ.tail := by
                                rw [ConstGame.isPlayerLegal_iff]
                                intro n hn lm₂ hnth₂ hp₂
                                have h1 := (ConstGame.isPlayerLegal_iff _ _ _).mp hΔ (n + 1)
                                  (by rw [Δ.prefixPos_succ_eq_cons hΔ0]; exact hn) lm₂
                                  (by rw [← Δ.tail_nth]; exact hnth₂) hp₂
                                rwa [Δ.prefixPos_succ_eq_cons hΔ0] at h1
                              have hΓt := A.static_legal p Δ.tail Γ.tail hdt hΔt
                              rw [ConstGame.isPlayerLegal_iff] at hΓt ⊢
                              intro n hn lm₂ hnth₂ hp₂
                              cases n with
                              | zero =>
                                  rw [hΓ0] at hnth₂; injection hnth₂ with heq; subst heq
                                  rw [Γ.prefixPos_succ_some hΓ0, Run.prefixPos_zero,
                                    List.nil_append]
                                  exact A.legalPos_nil
                              | succ n' =>
                                  rw [Γ.prefixPos_succ_eq_cons hΓ0] at hn ⊢
                                  exact hΓt n' hn lm₂ (by rw [Γ.tail_nth]; exact hnth₂) hp₂
                            · have hΔt : B.IsPlayerLegal p Δ.tail := by
                                rw [ConstGame.isPlayerLegal_iff]
                                intro n hn lm₂ hnth₂ hp₂
                                have h1 := (ConstGame.isPlayerLegal_iff _ _ _).mp hΔ (n + 1)
                                  (by rw [Δ.prefixPos_succ_eq_cons hΔ0]; exact hn) lm₂
                                  (by rw [← Δ.tail_nth]; exact hnth₂) hp₂
                                rwa [Δ.prefixPos_succ_eq_cons hΔ0] at h1
                              have hΓt := B.static_legal p Δ.tail Γ.tail hdt hΔt
                              rw [ConstGame.isPlayerLegal_iff] at hΓt ⊢
                              intro n hn lm₂ hnth₂ hp₂
                              cases n with
                              | zero =>
                                  rw [hΓ0] at hnth₂; injection hnth₂ with heq; subst heq
                                  rw [Γ.prefixPos_succ_some hΓ0, Run.prefixPos_zero,
                                    List.nil_append]
                                  exact B.legalPos_nil
                              | succ n' =>
                                  rw [Γ.prefixPos_succ_eq_cons hΓ0] at hn ⊢
                                  exact hΓt n' hn lm₂ (by rw [Γ.tail_nth]; exact hnth₂) hp₂
  static_win p Δ Γ hdel hΔ := by
    have hred_branch : ∀ (C : StaticGame) (b : Bool) (r : Run),
        r.nth 0 = some (.env, [b]) →
        ((chAndConst A.toConstGame B.toConstGame).IsLegalRun r ↔ C.IsLegalRun r.tail) →
        ((chAndConst A.toConstGame B.toConstGame).IsPlayerLegal .machine r ↔
          C.IsPlayerLegal .machine r.tail) →
        ((chAndConst A.toConstGame B.toConstGame).winLegal r = C.winLegal r.tail) →
        (chAndConst A.toConstGame B.toConstGame).winner r = C.winner r.tail := by
      intro C b r _ hleg hpl hw
      cases hc : C.winner r.tail with
      | machine =>
          rw [ConstGame.winner_eq_iff] at hc ⊢
          rcases hc with ⟨hl, hwl⟩ | ⟨hnl, hpm⟩
          · left; exact ⟨hleg.mpr hl, hw.trans hwl⟩
          · right; exact ⟨fun h ↦ hnl (hleg.mp h), hpl.mpr hpm⟩
      | env =>
          rw [ConstGame.winner_eq_iff] at hc ⊢
          rcases hc with ⟨hl, hwl⟩ | ⟨hnl, hpe⟩
          · left; exact ⟨hleg.mpr hl, hw.trans hwl⟩
          · right
            refine ⟨fun h ↦ hnl (hleg.mp h), ?_⟩
            have hnotm : ¬ C.IsPlayerLegal .machine r.tail := fun hm ↦
              hnl ((ConstGame.isLegalRun_iff_both_playerLegal _ _).mpr ⟨hm, hpe⟩)
            have hnotm' : ¬ (chAndConst A.toConstGame B.toConstGame).IsPlayerLegal .machine r :=
              fun hm ↦ hnotm (hpl.mp hm)
            have hnleg' : ¬ (chAndConst A.toConstGame B.toConstGame).IsLegalRun r :=
              fun h ↦ hnl (hleg.mp h)
            obtain ⟨n, lm, hn, hnth, hbad⟩ := ConstGame.exists_first_illegal hnleg'
            have ⟨_, h2⟩ := ConstGame.not_isPlayerLegal_of_first_illegal hn hnth hbad
            cases hq : lm.1
            · simp only [hq, Player.neg_machine] at h2; exact h2
            · simp only [hq, Player.neg_env] at h2; exact False.elim (hnotm' h2)
    have hred_false : ∀ r, r.nth 0 = some (.env, [false]) →
        (chAndConst A.toConstGame B.toConstGame).winner r = A.winner r.tail := by
      intro r hr0
      refine hred_branch A false r hr0 ?_ ?_ (by simp [chAndConst, hr0])
      · rw [ConstGame.isLegalRun_iff, ConstGame.isLegalRun_iff]
        constructor
        · intro h n; have := h (n + 1); rwa [r.prefixPos_succ_eq_cons hr0] at this
        · intro h n; cases n with
          | zero => rw [Run.prefixPos_zero]; trivial
          | succ n => rw [r.prefixPos_succ_eq_cons hr0]; exact h n
      · rw [ConstGame.isPlayerLegal_iff, ConstGame.isPlayerLegal_iff]
        constructor
        · intro h n hn lm hnth hp
          have := h (n + 1) (by rw [r.prefixPos_succ_eq_cons hr0]; exact hn) lm
            (by rw [← r.tail_nth]; exact hnth) hp
          rwa [r.prefixPos_succ_eq_cons hr0] at this
        · intro h n hn lm hnth hp
          cases n with
          | zero => rw [hr0] at hnth; injection hnth with heq; subst heq; cases hp
          | succ n =>
              rw [r.prefixPos_succ_eq_cons hr0] at hn ⊢
              exact h n hn lm (by rw [r.tail_nth]; exact hnth) hp
    have hred_true : ∀ r, r.nth 0 = some (.env, [true]) →
        (chAndConst A.toConstGame B.toConstGame).winner r = B.winner r.tail := by
      intro r hr0
      refine hred_branch B true r hr0 ?_ ?_ (by simp [chAndConst, hr0])
      · rw [ConstGame.isLegalRun_iff, ConstGame.isLegalRun_iff]
        constructor
        · intro h n; have := h (n + 1); rwa [r.prefixPos_succ_eq_cons hr0] at this
        · intro h n; cases n with
          | zero => rw [Run.prefixPos_zero]; trivial
          | succ n => rw [r.prefixPos_succ_eq_cons hr0]; exact h n
      · rw [ConstGame.isPlayerLegal_iff, ConstGame.isPlayerLegal_iff]
        constructor
        · intro h n hn lm hnth hp
          have := h (n + 1) (by rw [r.prefixPos_succ_eq_cons hr0]; exact hn) lm
            (by rw [← r.tail_nth]; exact hnth) hp
          rwa [r.prefixPos_succ_eq_cons hr0] at this
        · intro h n hn lm hnth hp
          cases n with
          | zero => rw [hr0] at hnth; injection hnth with heq; subst heq; cases hp
          | succ n =>
              rw [r.prefixPos_succ_eq_cons hr0] at hn ⊢
              exact h n hn lm (by rw [r.tail_nth]; exact hnth) hp
    cases hΔ0 : Δ.nth 0 with
    | none =>
        have hΓ0 : Γ.nth 0 = none := by
          have hlen := Run.length_prefixPos_eq_of_playerRun_eq
            hdel.playerRun_machine hdel.playerRun_env 1
          cases h : Γ.nth 0 with
          | none => rfl
          | some lm =>
              rw [Δ.prefixPos_succ_none hΔ0, Γ.prefixPos_succ_some h] at hlen; simp at hlen
        have hlegΔ : (chAndConst A.toConstGame B.toConstGame).IsLegalRun Δ :=
          (ConstGame.isLegalRun_iff _ _).mpr fun n ↦ by
            rw [Δ.prefixPos_eq_of_none (Nat.zero_le n) hΔ0, Run.prefixPos_zero]; trivial
        have hlegΓ : (chAndConst A.toConstGame B.toConstGame).IsLegalRun Γ :=
          (ConstGame.isLegalRun_iff _ _).mpr fun n ↦ by
            rw [Γ.prefixPos_eq_of_none (Nat.zero_le n) hΓ0, Run.prefixPos_zero]; trivial
        rw [ConstGame.winner_of_isLegalRun hlegΔ] at hΔ
        rw [ConstGame.winner_of_isLegalRun hlegΓ]
        simpa [chAndConst, hΔ0, hΓ0] using hΔ
    | some lm =>
        rcases lm with ⟨q, m⟩
        cases q with
        | machine =>
            have hΔwin := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΔ0 id).1
            simp only [Player.neg_machine] at hΔwin
            rw [hΔwin] at hΔ; subst p
            have h1 : Δ.playerCount .machine 1 = 1 := by rw [Δ.playerCount_succ_some hΔ0]; simp
            have hle : 1 ≤ Γ.playerCount .machine 1 := by
              have := hdel.symm_neg.playerCount_le 1; simp only [Player.neg_env] at this; omega
            cases hΓ0 : Γ.nth 0 with
            | none =>
                rw [Γ.playerCount_succ_none hΓ0, Run.playerCount_zero] at hle; omega
            | some lm' =>
                have hq' : lm'.1 = .machine := by
                  have h2 := Γ.playerCount_succ_some (p := .machine) hΓ0
                  simp only [Run.playerCount_zero, zero_add] at h2
                  by_contra hne; simp [hne] at h2; omega
                rcases lm' with ⟨q', m'⟩; simp only at hq'; subst q'
                simpa using (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).1
        | env =>
            cases hm : m with
            | nil =>
                subst hm
                have hΔwin := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΔ0 id).1
                simp only [Player.neg_env] at hΔwin
                rw [hΔwin] at hΔ; subst p
                have hΓ0 := chAnd_head_eq_of_delay_env hdel hΔ0
                simpa using (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).1
            | cons b ms =>
                cases ms with
                | cons b₂ ms₂ =>
                    subst hm
                    have hΔwin := (chAnd_first_move_illegal A.toConstGame B.toConstGame hΔ0
                      (by cases b <;> exact id)).1
                    simp only [Player.neg_env] at hΔwin
                    rw [hΔwin] at hΔ; subst p
                    have hΓ0 := chAnd_head_eq_of_delay_env hdel hΔ0
                    simpa using (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0
                      (by cases b <;> exact id)).1
                | nil =>
                    subst hm
                    cases hΓ0 : Γ.nth 0 with
                    | none =>
                        have hlen := Run.length_prefixPos_eq_of_playerRun_eq
                          hdel.playerRun_machine hdel.playerRun_env 1
                        rw [Δ.prefixPos_succ_some hΔ0, Γ.prefixPos_succ_none hΓ0] at hlen
                        simp at hlen
                    | some lm' =>
                        rcases lm' with ⟨q', m'⟩
                        cases q' with
                        | machine =>
                            cases p with
                            | machine =>
                                have hΓ0' := chAnd_head_eq_of_delay_env hdel hΔ0
                                rw [hΓ0] at hΓ0'; cases hΓ0'
                            | env =>
                                simpa using
                                  (chAnd_first_move_illegal A.toConstGame B.toConstGame hΓ0 id).1
                        | env =>
                            have hmeq : m' = [b] := by
                              have hpr1 : (Δ.playerRun .env).nth 0 = some (.env, [b]) := by
                                have hlt : 0 <
                                    ((Δ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
                                  rw [Δ.prefixPos_succ_some hΔ0]; simp
                                rw [Run.playerRun_eq_filterMap, Δ.filterMap_nth_eq_of_lt _ hlt,
                                  Δ.prefixPos_succ_some hΔ0]; simp
                              have hpr2 : (Γ.playerRun .env).nth 0 = some (.env, m') := by
                                have hlt : 0 <
                                    ((Γ.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
                                  rw [Γ.prefixPos_succ_some hΓ0]; simp
                                rw [Run.playerRun_eq_filterMap, Γ.filterMap_nth_eq_of_lt _ hlt,
                                  Γ.prefixPos_succ_some hΓ0]; simp
                              rw [hdel.playerRun_env, hpr2] at hpr1
                              exact (Prod.mk.inj (Option.some.inj hpr1)).2
                            subst hmeq
                            have hdt := isDelay_tail_of_same_head hdel hΔ0 hΓ0
                            cases b
                            · rw [hred_false Δ hΔ0] at hΔ
                              rw [hred_false Γ hΓ0]
                              exact A.static_win p Δ.tail Γ.tail hdt hΔ
                            · rw [hred_true Δ hΔ0] at hΔ
                              rw [hred_true Γ hΓ0]
                              exact B.static_win p Δ.tail Γ.tail hdt hΔ

/-- Choice disjunction `A ⊔ B := ¬(¬A ⊓ ¬B)` of two static games. -/
def chOr (A B : StaticGame) : StaticGame :=
  (chAnd A.neg B.neg).neg

end StaticGame

/-! ### Interpretations and evaluation of CL2-formulas as static games -/

/-- A constant interpretation maps each general atom to a static game and each elementary atom
to a Boolean truth value (representing the elementary game `⊤` or `⊥`). -/
@[ext]
structure ConstInterp (Gen : Type u) (Elem : Type v) : Type (max u v) where
  /-- Static game assigned to each general atom. -/
  gen : Gen → StaticGame
  /-- Truth value (`true ↦ ⊤`, `false ↦ ⊥`) assigned to each elementary atom. -/
  elem : Elem → Bool

/-- A valuation-indexed interpretation in Computability Logic assigns a constant interpretation
to each valuation `e : ℕ`. -/
abbrev Interp (Gen : Type u) (Elem : Type v) : Type (max u v) :=
  ℕ → ConstInterp Gen Elem

/-- Interpret a **CL2**-formula as a static game under a constant interpretation `I`. -/
noncomputable def evalGame {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem) :
    CL2Formula Gen Elem → StaticGame
  | .top => StaticGame.top
  | .bot => StaticGame.bot
  | .elemLit b p =>
      if (if b then I.elem p else !(I.elem p)) then StaticGame.top else StaticGame.bot
  | .genLit b P => if b then I.gen P else (I.gen P).neg
  | .and F G => StaticGame.parAnd (evalGame I F) (evalGame I G)
  | .or F G => StaticGame.parOr (evalGame I F) (evalGame I G)
  | .chand F G => StaticGame.chAnd (evalGame I F) (evalGame I G)
  | .chor F G => StaticGame.chOr (evalGame I F) (evalGame I G)

@[simp]
theorem evalGame_top {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem) :
    evalGame I .top = StaticGame.top := by rfl

@[simp]
theorem evalGame_bot {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem) :
    evalGame I .bot = StaticGame.bot := by rfl

@[simp]
theorem evalGame_elemLit {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    (b : Bool) (p : Elem) :
    evalGame I (.elemLit b p) =
      if (if b then I.elem p else !(I.elem p)) then StaticGame.top else StaticGame.bot := by rfl

@[simp]
theorem evalGame_genLit_true {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem) (P : Gen) :
    evalGame I (.genLit true P) = I.gen P := by rfl

@[simp]
theorem evalGame_genLit_false {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem) (P : Gen) :
    evalGame I (.genLit false P) = (I.gen P).neg := by rfl

@[simp]
theorem evalGame_and {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    (F G : CL2Formula Gen Elem) :
    evalGame I (.and F G) = StaticGame.parAnd (evalGame I F) (evalGame I G) := by rfl

@[simp]
theorem evalGame_or {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    (F G : CL2Formula Gen Elem) :
    evalGame I (.or F G) = StaticGame.parOr (evalGame I F) (evalGame I G) := by rfl

@[simp]
theorem evalGame_chand {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    (F G : CL2Formula Gen Elem) :
    evalGame I (.chand F G) = StaticGame.chAnd (evalGame I F) (evalGame I G) := by rfl

@[simp]
theorem evalGame_chor {Gen : Type u} {Elem : Type v} (I : ConstInterp Gen Elem)
    (F G : CL2Formula Gen Elem) :
    evalGame I (.chor F G) = StaticGame.chOr (evalGame I F) (evalGame I G) := by rfl

/-! ### Hard-Play Machines (HPM), runs, countability, and CoL validity -/

/-- A Hard-Play Machine (**HPM**) in Computability Logic: a computable transition function
`(e, state, runTape) ↦ (nextState, optionalMachineMove)` backed by
`Mathlib.Computability.Partrec`. -/
@[ext]
structure HPM : Type where
  /-- Transition function taking valuation `e : ℕ`, internal state `s : ℕ`, and current run tape
  `pos : Position`, returning next state and an optional machine move. -/
  step : ℕ → ℕ → Position → ℕ × Option Move
  /-- Computability of the machine transition function. -/
  computable_step : Computable (fun x : ℕ × ℕ × Position ↦ step x.1 x.2.1 x.2.2)

namespace HPM

/-- Configuration `(state, runTape)` of HPM `M` after `t` ticks on valuation `e` against
environment schedule `env : ℕ → Option Move`. -/
def runState (M : HPM) (e : ℕ) (env : ℕ → Option Move) : ℕ → ℕ × Position
  | 0 => (0, [])
  | t + 1 =>
      let st := runState M e env t
      let out := M.step e st.1 st.2
      let pos₁ := match out.2 with | none => st.2 | some m => st.2 ++ [(.machine, m)]
      let pos₂ := match env t with | none => pos₁ | some m => pos₁ ++ [(.env, m)]
      (out.1, pos₂)

@[simp]
theorem runState_zero (M : HPM) (e : ℕ) (env : ℕ → Option Move) :
    M.runState e env 0 = (0, []) := by rfl

theorem runState_succ (M : HPM) (e : ℕ) (env : ℕ → Option Move) (t : ℕ) :
    M.runState e env (t + 1) =
      let st := M.runState e env t
      let out := M.step e st.1 st.2
      let pos₁ := match out.2 with | none => st.2 | some m => st.2 ++ [(.machine, m)]
      let pos₂ := match env t with | none => pos₁ | some m => pos₁ ++ [(.env, m)]
      (out.1, pos₂) := by rfl

theorem runState_prefix_succ (M : HPM) (e : ℕ) (env : ℕ → Option Move) (t : ℕ) :
    (M.runState e env t).2 <+: (M.runState e env (t + 1)).2 := by
  rw [runState_succ]
  dsimp only
  cases (M.step e (M.runState e env t).1 (M.runState e env t).2).2 <;> cases env t
  · exact List.prefix_refl _
  · exact List.prefix_append _ _
  · exact List.prefix_append _ _
  · exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem runState_prefix_of_le (M : HPM) (e : ℕ) (env : ℕ → Option Move) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (M.runState e env t₁).2 <+: (M.runState e env t₂).2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact ih.trans (M.runState_prefix_succ e env (t₁ + d))

/-- The full run generated by HPM `M` on valuation `e` against environment schedule `env`. -/
noncomputable def playRun (M : HPM) (e : ℕ) (env : ℕ → Option Move) : Run where
  nth j := by
    classical
    exact if h : ∃ t, j < (M.runState e env t).2.length then
      (M.runState e env h.choose).2[j]?
    else
      none
  mono j hj := by
    classical
    by_cases h1 : ∃ t, j + 1 < (M.runState e env t).2.length
    · obtain ⟨t, ht⟩ := h1
      have h0 : ∃ t, j < (M.runState e env t).2.length := ⟨t, by omega⟩
      simp only [h0, ↓reduceDIte] at hj
      have hlt := h0.choose_spec
      rw [List.getElem?_eq_none_iff] at hj; omega
    · simp [h1]

theorem playRun_nth_eq_of_lt (M : HPM) (e : ℕ) (env : ℕ → Option Move) {t j : ℕ}
    (hj : j < (M.runState e env t).2.length) :
    (M.playRun e env).nth j = (M.runState e env t).2[j]? := by
  classical
  have hex : ∃ s, j < (M.runState e env s).2.length := ⟨t, hj⟩
  simp only [playRun, hex, ↓reduceDIte]
  let s := hex.choose
  have hs : j < (M.runState e env s).2.length := hex.choose_spec
  rcases le_total s t with hst | hts
  · exact list_getElem?_eq_of_prefix (M.runState_prefix_of_le e env hst) hs
  · exact (list_getElem?_eq_of_prefix (M.runState_prefix_of_le e env hts) hj).symm

theorem playRun_nth_eq_none_iff (M : HPM) (e : ℕ) (env : ℕ → Option Move) (j : ℕ) :
    (M.playRun e env).nth j = none ↔ ∀ t, (M.runState e env t).2.length ≤ j := by
  classical
  constructor
  · intro h t
    by_contra hlt; push Not at hlt
    rw [M.playRun_nth_eq_of_lt e env hlt, List.getElem?_eq_none_iff] at h; omega
  · intro h
    have hnot : ¬ ∃ t, j < (M.runState e env t).2.length := by
      rintro ⟨t, ht⟩; have := h t; omega
    simp [playRun, hnot]

theorem playRun_prefixPos_eq (M : HPM) (e : ℕ) (env : ℕ → Option Move) (t : ℕ) :
    (M.playRun e env).prefixPos (M.runState e env t).2.length = (M.runState e env t).2 := by
  apply List.ext_getElem?
  intro j
  rw [Run.prefixPos_getElem?]
  by_cases hj : j < (M.runState e env t).2.length
  · simp [hj, M.playRun_nth_eq_of_lt e env hj]
  · simp only [hj, ↓reduceIte]
    exact (List.getElem?_eq_none (by omega)).symm

/-- `M` wins constant static game `G` on valuation `e` iff `M` wins against every environment
schedule `env : ℕ → Option Move`. -/
def WinsConst (M : HPM) (e : ℕ) (G : StaticGame) : Prop :=
  ∀ env : ℕ → Option Move, G.winner (M.playRun e env) = .machine

theorem winsConst_iff (M : HPM) (e : ℕ) (G : StaticGame) :
    M.WinsConst e G ↔ ∀ env : ℕ → Option Move, G.winner (M.playRun e env) = .machine := by rfl

/-- The trivial silent HPM that never moves. -/
def silent : HPM where
  step _ s _ := (s, none)
  computable_step :=
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const none)).to_comp

instance instInhabited : Inhabited HPM := ⟨silent⟩

end HPM

/-- The set of all Hard-Play Machines is countable (via Gödel numbering `Nat.Partrec.Code`). -/
instance instCountableHPM : Countable HPM := by
  have hex : ∀ M : HPM, ∃ c : Nat.Partrec.Code,
      ∀ (e s : ℕ) (pos : Position),
        c.eval (Encodable.encode (e, s, pos)) =
          Part.some (Encodable.encode (M.step e s pos)) := by
    intro M
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp M.computable_step
    refine ⟨c, fun e s pos ↦ ?_⟩
    have h := congrFun hc (Encodable.encode (e, s, pos))
    simpa [Encodable.encodek] using h
  choose f hf using hex
  refine Function.Injective.countable (f := f) ?_
  intro M₁ M₂ hfeq
  apply HPM.ext; funext e s pos
  have h1 := hf M₁ e s pos
  have h2 := hf M₂ e s pos
  rw [hfeq, h2] at h1
  exact Encodable.encode_injective (Part.some_inj.mp h1).symm

/-- **Uniform validity** in Computability Logic: a single HPM wins `evalGame I A` across all
constant static-game interpretations `I`. -/
def UniformValid {Gen : Type u} {Elem : Type v} (A : CL2Formula Gen Elem) : Prop :=
  ∃ M : HPM, ∀ I : ConstInterp Gen Elem, M.WinsConst 0 (evalGame I A)

/-- **Computability Logic (multiform) validity** (`main.tex:70, 797-798`): under every
valuation-indexed static-game interpretation `I : ℕ → ConstInterp Gen Elem`, there exists an HPM
that wins `evalGame (I e) A` on every valuation `e : ℕ`. -/
def CoLValid {Gen : Type u} {Elem : Type v} (A : CL2Formula Gen Elem) : Prop :=
  ∀ I : Interp Gen Elem, ∃ M : HPM, ∀ e : ℕ, M.WinsConst e (evalGame (I e) A)

theorem uniformValid_iff {Gen : Type u} {Elem : Type v} (A : CL2Formula Gen Elem) :
    UniformValid A ↔ ∃ M : HPM, ∀ I : ConstInterp Gen Elem, M.WinsConst 0 (evalGame I A) := by rfl

theorem colValid_iff {Gen : Type u} {Elem : Type v} (A : CL2Formula Gen Elem) :
    CoLValid A ↔
      ∀ I : Interp Gen Elem, ∃ M : HPM, ∀ e : ℕ, M.WinsConst e (evalGame (I e) A) := by rfl

/-- Uniform validity immediately implies **CoL** validity (ignoring the valuation input `e`). -/
theorem uniformValid_imp_colValid {Gen : Type u} {Elem : Type v} {A : CL2Formula Gen Elem}
    (h : UniformValid A) : CoLValid A := by
  rcases h with ⟨M, hM⟩
  intro I
  let M₀ : HPM :=
    { step := fun _ s pos ↦ M.step 0 s pos
      computable_step :=
        M.computable_step.comp
          (Computable.pair (Computable.const 0) Computable.snd) }
  refine ⟨M₀, fun e env ↦ ?_⟩
  have hst : ∀ t, M₀.runState e env t = M.runState 0 env t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp [HPM.runState_succ, M₀, ih]
  have hrun : M₀.playRun e env = M.playRun 0 env := by
    apply Run.ext; funext j
    by_cases hex : ∃ t, j < (M.runState 0 env t).2.length
    · obtain ⟨t, ht⟩ := hex
      rw [M₀.playRun_nth_eq_of_lt e env (by rw [hst t]; exact ht),
        M.playRun_nth_eq_of_lt 0 env ht, hst t]
    · push Not at hex
      rw [(M₀.playRun_nth_eq_none_iff e env j).mpr (fun t ↦ by rw [hst t]; exact hex t),
        (M.playRun_nth_eq_none_iff 0 env j).mpr hex]
  rw [hrun]
  exact hM (I e) env

end CoL

end Papers.arxiv_1106_2272

end
