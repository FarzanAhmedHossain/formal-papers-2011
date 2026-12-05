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

public import Papers.arxiv_1106_2272.Copycat

/-!
# Static Countermodel Game `matchGame` and Adversarial Environment Schedule

This module constructs the 2-move static countermodel game `CoL.matchGame` and the deterministic
adversarial environment schedule `CoL.advEnv` used in the completeness proof of **CL2** and
**CL6** for Computability Logic (`arXiv:1106.2272`).

## Main definitions

- `Papers.arxiv_1106_2272.CoL.matchGame`: 2-move static countermodel game parameterized by a
  payoff table `h : Move → Move → Bool`, with `h`-independent legal positions.
- `Papers.arxiv_1106_2272.CoL.posLeaves`, `CoL.negLeaves`: positive and negative general
  literal leaves of a **CL6**-formula.
- `Papers.arxiv_1106_2272.CoL.initMove`, `CoL.respMove`: injective challenge and response
  move encodings.
- `Papers.arxiv_1106_2272.CoL.advEnv`: deterministic adversarial environment schedule for a
  fixed formula `F`, HPM `M`, and valuation `e`.

## Main results

- `Papers.arxiv_1106_2272.CoL.evalGame_matchGame_legalPos_indep`: legality in
  `evalGame I F.toCL2` is independent of the payoff tables of `matchGame` atoms.
- `Papers.arxiv_1106_2272.CoL.advEnv_isPlayerLegal_env`: `advEnv F M e` never makes an illegal
  environment move under any `matchGame` interpretation.
- `Papers.arxiv_1106_2272.CoL.advEnv_legal_pos_leaf`, `CoL.advEnv_legal_neg_leaf`: on any legal
  run against `advEnv F M e`, every positive leaf receives its unique `initMove i` challenge and
  every active negative leaf receives a unique `respMove t` response.
-/

universe u v

public section

namespace Papers.arxiv_1106_2272

namespace CoL

/-! ### The 2-move static countermodel game `matchGame` -/

private def matchLegalPos : Position → Prop
  | [] => True
  | [(.env, _)] => True
  | [(.env, _), (.machine, _)] => True
  | _ => False

private def matchConstGame (h : Move → Move → Bool) : ConstGame where
  legalPos := matchLegalPos
  legalPos_nil := trivial
  legalPos_prefix {pos lm} hleg := by
    cases pos with
    | nil => trivial
    | cons a rest =>
        cases rest with
        | nil =>
            rcases a with ⟨p, _⟩
            cases p <;> simp [matchLegalPos] at hleg ⊢
        | cons b rest' =>
            cases rest' with
            | nil => simp [matchLegalPos] at hleg
            | cons _ _ => simp [matchLegalPos] at hleg
  winLegal r :=
    match r.nth 0, r.nth 1 with
    | none, _ => .machine
    | some (.env, _), none => .env
    | some (.env, x), some (.machine, y) => if h x y then .machine else .env
    | _, _ => .machine

private theorem matchConstGame_isPlayerLegal_machine_iff (h : Move → Move → Bool) (r : Run) :
    (matchConstGame h).IsPlayerLegal .machine r ↔
      r.playerCount .machine 1 = 0 ∧ r.playerCount .machine 3 ≤ 1 := by
  rw [ConstGame.isPlayerLegal_iff]
  constructor
  · intro hpl
    have h0 : r.playerCount .machine 1 = 0 := by
      cases h0 : r.nth 0 with
      | none => rw [r.playerCount_succ_none h0, Run.playerCount_zero]
      | some lm =>
          rcases lm with ⟨q, m⟩
          cases q with
          | env => rw [r.playerCount_succ_some h0, Run.playerCount_zero]; simp
          | machine =>
              have hbad := hpl 0 (by rw [Run.prefixPos_zero]; trivial) (.machine, m) h0 rfl
              rw [r.prefixPos_succ_some h0, Run.prefixPos_zero, List.nil_append] at hbad
              exact False.elim hbad
    refine ⟨h0, ?_⟩
    by_contra hgt
    push Not at hgt
    cases h0' : r.nth 0 with
    | none =>
        have h1' := r.none_of_le (by omega : 0 ≤ 1) h0'
        have h2' := r.none_of_le (by omega : 0 ≤ 2) h0'
        rw [r.playerCount_succ_none h2', r.playerCount_succ_none h1',
          r.playerCount_succ_none h0', Run.playerCount_zero] at hgt; omega
    | some lm₀ =>
        have hq0 : lm₀.1 = .env := by
          cases hq : lm₀.1 with
          | env => rfl
          | machine =>
              rw [r.playerCount_succ_some h0', Run.playerCount_zero, hq] at h0; simp at h0
        cases h1' : r.nth 1 with
        | none =>
            have h2' := r.none_of_le (by omega : 1 ≤ 2) h1'
            rw [r.playerCount_succ_none h2', r.playerCount_succ_none h1'] at hgt; omega
        | some lm₁ =>
            cases h2' : r.nth 2 with
            | none =>
                rw [r.playerCount_succ_none h2', r.playerCount_succ_some h1'] at hgt
                have h1le : (if lm₁.1 = .machine then 1 else 0) ≤ 1 := by split_ifs <;> omega
                omega
            | some lm₂ =>
                rw [r.playerCount_succ_some h2', r.playerCount_succ_some h1'] at hgt
                have hq1 : lm₁.1 = .machine := by
                  by_contra hne; simp [hne] at hgt
                  have : (if lm₂.1 = .machine then 1 else 0) ≤ 1 := by split_ifs <;> omega
                  omega
                have hq2 : lm₂.1 = .machine := by
                  by_contra hne; simp [hq1, hne, h0] at hgt
                have hleg2 : (matchConstGame h).legalPos (r.prefixPos 2) := by
                  rw [r.prefixPos_succ_some h1', r.prefixPos_succ_some h0', Run.prefixPos_zero,
                    List.nil_append]
                  rcases lm₀ with ⟨p₀, m₀⟩; rcases lm₁ with ⟨p₁, m₁⟩
                  simp only at hq0 hq1; subst p₀ p₁; trivial
                have hbad := hpl 2 hleg2 lm₂ h2' hq2
                rw [r.prefixPos_succ_some h2', r.prefixPos_succ_some h1',
                  r.prefixPos_succ_some h0', Run.prefixPos_zero, List.nil_append] at hbad
                simp [matchConstGame, matchLegalPos] at hbad
  · rintro ⟨h0, h3⟩ n hlegn lm hnth hmach
    rcases lm with ⟨q, m⟩; simp only at hmach; subst q
    rcases n with _ | _ | _ | n'
    · rw [r.playerCount_succ_some hnth, Run.playerCount_zero] at h0; simp at h0
    · have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < 1) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨⟨q₀, m₀⟩, h0'⟩
      rw [r.prefixPos_succ_some h0', Run.prefixPos_zero, List.nil_append] at hlegn
      cases q₀ with
      | machine => exact False.elim hlegn
      | env =>
          rw [r.prefixPos_succ_some hnth, r.prefixPos_succ_some h0', Run.prefixPos_zero,
            List.nil_append]
          trivial
    · have h1s : r.nth 1 ≠ none := r.isSome_of_lt (by omega : 1 < 2) (by rw [hnth]; simp)
      have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < 2) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h1s with ⟨⟨q₁, m₁⟩, h1'⟩
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨⟨q₀, m₀⟩, h0'⟩
      rw [r.prefixPos_succ_some h1', r.prefixPos_succ_some h0', Run.prefixPos_zero,
        List.nil_append] at hlegn
      cases q₀ with
      | machine => exact False.elim hlegn
      | env =>
          cases q₁ with
          | env => exact False.elim hlegn
          | machine =>
              rw [r.playerCount_succ_some hnth, r.playerCount_succ_some h1',
                r.playerCount_succ_some h0', Run.playerCount_zero] at h3
              simp at h3
    · have h2s : r.nth 2 ≠ none := r.isSome_of_lt (by omega : 2 < n' + 3) (by rw [hnth]; simp)
      have h1s : r.nth 1 ≠ none := r.isSome_of_lt (by omega : 1 < n' + 3) (by rw [hnth]; simp)
      have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < n' + 3) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h2s with ⟨lm₂, h2'⟩
      rcases Option.ne_none_iff_exists'.mp h1s with ⟨lm₁, h1'⟩
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨lm₀, h0'⟩
      have h3leg : (matchConstGame h).legalPos (r.prefixPos 3) :=
        (matchConstGame h).legalPos_of_prefix
          (r.prefixPos_prefix_of_le (by omega : 3 ≤ n' + 3)) hlegn
      rw [r.prefixPos_succ_some h2', r.prefixPos_succ_some h1', r.prefixPos_succ_some h0',
        Run.prefixPos_zero, List.nil_append] at h3leg
      simp [matchConstGame, matchLegalPos] at h3leg

private theorem matchConstGame_isPlayerLegal_env_iff (h : Move → Move → Bool) (r : Run) :
    (matchConstGame h).IsPlayerLegal .env r ↔
      r.playerCount .env 2 ≤ 1 ∧ (r.playerCount .env 1 = 1 → r.playerCount .env 3 ≤ 1) := by
  rw [ConstGame.isPlayerLegal_iff]
  constructor
  · intro hpl
    have h2le : r.playerCount .env 2 ≤ 1 := by
      by_contra hgt; push Not at hgt
      cases h0' : r.nth 0 with
      | none =>
          have h1' := r.none_of_le (by omega : 0 ≤ 1) h0'
          rw [r.playerCount_succ_none h1', r.playerCount_succ_none h0',
            Run.playerCount_zero] at hgt; omega
      | some lm₀ =>
          cases h1' : r.nth 1 with
          | none =>
              rw [r.playerCount_succ_none h1', r.playerCount_succ_some h0',
                Run.playerCount_zero] at hgt
              have : (if lm₀.1 = .env then 1 else 0) ≤ 1 := by split_ifs <;> omega
              omega
          | some lm₁ =>
              rw [r.playerCount_succ_some h1', r.playerCount_succ_some h0',
                Run.playerCount_zero] at hgt
              have hq0 : lm₀.1 = .env := by
                by_contra hne; simp [hne] at hgt
                have : (if lm₁.1 = .env then 1 else 0) ≤ 1 := by split_ifs <;> omega
                omega
              have hq1 : lm₁.1 = .env := by
                by_contra hne; simp [hq0, hne] at hgt
              have hleg1 : (matchConstGame h).legalPos (r.prefixPos 1) := by
                rw [r.prefixPos_succ_some h0', Run.prefixPos_zero, List.nil_append]
                rcases lm₀ with ⟨p₀, m₀⟩; simp only at hq0; subst p₀; trivial
              have hbad := hpl 1 hleg1 lm₁ h1' hq1
              rw [r.prefixPos_succ_some h1', r.prefixPos_succ_some h0', Run.prefixPos_zero,
                List.nil_append] at hbad
              rcases lm₀ with ⟨p₀, m₀⟩; rcases lm₁ with ⟨p₁, m₁⟩
              simp only at hq0 hq1; subst p₀ p₁
              exact False.elim hbad
    refine ⟨h2le, fun h1eq ↦ ?_⟩
    by_contra hgt; push Not at hgt
    cases h0' : r.nth 0 with
    | none => rw [r.playerCount_succ_none h0', Run.playerCount_zero] at h1eq; omega
    | some lm₀ =>
        have hq0 : lm₀.1 = .env := by
          by_contra hne
          rw [r.playerCount_succ_some h0', Run.playerCount_zero] at h1eq; simp [hne] at h1eq
        cases h1' : r.nth 1 with
        | none =>
            have h2' := r.none_of_le (by omega : 1 ≤ 2) h1'
            rw [r.playerCount_succ_none h2', r.playerCount_succ_none h1'] at hgt; omega
        | some lm₁ =>
            have hq1 : lm₁.1 = .machine := by
              cases hq : lm₁.1 with
              | machine => rfl
              | env =>
                  rw [r.playerCount_succ_some h1', h1eq, hq] at h2le; simp at h2le
            cases h2' : r.nth 2 with
            | none => rw [r.playerCount_succ_none h2'] at hgt; omega
            | some lm₂ =>
                have hq2 : lm₂.1 = .env := by
                  by_contra hne
                  rw [r.playerCount_succ_some h2'] at hgt; simp [hne] at hgt; omega
                have hleg2 : (matchConstGame h).legalPos (r.prefixPos 2) := by
                  rw [r.prefixPos_succ_some h1', r.prefixPos_succ_some h0', Run.prefixPos_zero,
                    List.nil_append]
                  rcases lm₀ with ⟨p₀, m₀⟩; rcases lm₁ with ⟨p₁, m₁⟩
                  simp only at hq0 hq1; subst p₀ p₁; trivial
                have hbad := hpl 2 hleg2 lm₂ h2' hq2
                rw [r.prefixPos_succ_some h2', r.prefixPos_succ_some h1',
                  r.prefixPos_succ_some h0', Run.prefixPos_zero, List.nil_append] at hbad
                simp [matchConstGame, matchLegalPos] at hbad
  · rintro ⟨h2le, h3imp⟩ n hlegn lm hnth henv
    rcases lm with ⟨q, m⟩; simp only at henv; subst q
    rcases n with _ | _ | _ | n'
    · rw [r.prefixPos_succ_some hnth, Run.prefixPos_zero, List.nil_append]
      trivial
    · have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < 1) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨⟨q₀, m₀⟩, h0'⟩
      rw [r.prefixPos_succ_some h0', Run.prefixPos_zero, List.nil_append] at hlegn
      cases q₀ with
      | machine => exact False.elim hlegn
      | env =>
          rw [r.playerCount_succ_some hnth, r.playerCount_succ_some h0',
            Run.playerCount_zero] at h2le
          simp at h2le
    · have h1s : r.nth 1 ≠ none := r.isSome_of_lt (by omega : 1 < 2) (by rw [hnth]; simp)
      have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < 2) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h1s with ⟨⟨q₁, m₁⟩, h1'⟩
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨⟨q₀, m₀⟩, h0'⟩
      rw [r.prefixPos_succ_some h1', r.prefixPos_succ_some h0', Run.prefixPos_zero,
        List.nil_append] at hlegn
      cases q₀ with
      | machine => exact False.elim hlegn
      | env =>
          cases q₁ with
          | env => exact False.elim hlegn
          | machine =>
              have h1eq : r.playerCount .env 1 = 1 := by
                rw [r.playerCount_succ_some h0', Run.playerCount_zero]; simp
              have h3 := h3imp h1eq
              rw [r.playerCount_succ_some hnth, r.playerCount_succ_some h1', h1eq] at h3
              simp at h3
    · have h2s : r.nth 2 ≠ none := r.isSome_of_lt (by omega : 2 < n' + 3) (by rw [hnth]; simp)
      have h1s : r.nth 1 ≠ none := r.isSome_of_lt (by omega : 1 < n' + 3) (by rw [hnth]; simp)
      have h0s : r.nth 0 ≠ none := r.isSome_of_lt (by omega : 0 < n' + 3) (by rw [hnth]; simp)
      rcases Option.ne_none_iff_exists'.mp h2s with ⟨lm₂, h2'⟩
      rcases Option.ne_none_iff_exists'.mp h1s with ⟨lm₁, h1'⟩
      rcases Option.ne_none_iff_exists'.mp h0s with ⟨lm₀, h0'⟩
      have h3leg : (matchConstGame h).legalPos (r.prefixPos 3) :=
        (matchConstGame h).legalPos_of_prefix
          (r.prefixPos_prefix_of_le (by omega : 3 ≤ n' + 3)) hlegn
      rw [r.prefixPos_succ_some h2', r.prefixPos_succ_some h1', r.prefixPos_succ_some h0',
        Run.prefixPos_zero, List.nil_append] at h3leg
      simp [matchConstGame, matchLegalPos] at h3leg

private theorem matchConstGame_static_legal (h : Move → Move → Bool) (p : Player) {Δ Γ : Run}
    (hdel : IsDelay p Δ Γ) (hΔ : (matchConstGame h).IsPlayerLegal p Δ) :
    (matchConstGame h).IsPlayerLegal p Γ := by
  cases p with
  | machine =>
      rw [matchConstGame_isPlayerLegal_machine_iff] at hΔ ⊢
      have h1 := hdel.playerCount_le 1
      have h3 := hdel.playerCount_le 3
      omega
  | env =>
      rw [matchConstGame_isPlayerLegal_env_iff] at hΔ ⊢
      have h1 := hdel.playerCount_le 1
      have h2 := hdel.playerCount_le 2
      have h3 := hdel.playerCount_le 3
      refine ⟨by omega, fun hΓ1 ↦ ?_⟩
      have hΔ1_le : Δ.playerCount .env 1 ≤ 1 := by
        rw [Run.playerCount_eq_countP]
        exact le_trans List.countP_le_length (Δ.prefixPos_length_le 1)
      have hΔ1 : Δ.playerCount .env 1 = 1 := by omega
      have := hΔ.2 hΔ1
      omega

private theorem matchConstGame_eq_of_isLegalRun_playerRun_eq (h : Move → Move → Bool) {Δ Γ : Run}
    (hΔ : (matchConstGame h).IsLegalRun Δ) (hΓ : (matchConstGame h).IsLegalRun Γ)
    (hm : Δ.playerRun .machine = Γ.playerRun .machine)
    (he : Δ.playerRun .env = Γ.playerRun .env) : Δ = Γ := by
  have hshape : ∀ r : Run, (matchConstGame h).IsLegalRun r →
      (r.nth 0 = none ∧ (r.playerRun .env).nth 0 = none ∧ (r.playerRun .machine).nth 0 = none) ∨
      (∃ x, r.nth 0 = some (.env, x) ∧ r.nth 1 = none ∧
        (r.playerRun .env).nth 0 = some (.env, x) ∧ (r.playerRun .machine).nth 0 = none) ∨
      (∃ x y, r.nth 0 = some (.env, x) ∧ r.nth 1 = some (.machine, y) ∧ r.nth 2 = none ∧
        (r.playerRun .env).nth 0 = some (.env, x) ∧
        (r.playerRun .machine).nth 0 = some (.machine, y)) := by
    intro r hr
    have hleg := (ConstGame.isLegalRun_iff _ _).mp hr
    cases h0 : r.nth 0 with
    | none =>
        left
        refine ⟨rfl, ?_, ?_⟩
        · rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
          intro n; rw [r.prefixPos_eq_of_none (Nat.zero_le n) h0, Run.prefixPos_zero]; simp
        · rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
          intro n; rw [r.prefixPos_eq_of_none (Nat.zero_le n) h0, Run.prefixPos_zero]; simp
    | some lm₀ =>
        rcases lm₀ with ⟨q₀, x⟩
        have h1leg := hleg 1
        rw [r.prefixPos_succ_some h0, Run.prefixPos_zero, List.nil_append] at h1leg
        cases q₀ with
        | machine => exact False.elim h1leg
        | env =>
            have henv0 : (r.playerRun .env).nth 0 = some (.env, x) := by
              have hlt : 0 < ((r.prefixPos 1).filterMap (keepPlayerMove .env)).length := by
                rw [r.prefixPos_succ_some h0, Run.prefixPos_zero]; simp
              rw [Run.playerRun_eq_filterMap, r.filterMap_nth_eq_of_lt _ hlt,
                r.prefixPos_succ_some h0, Run.prefixPos_zero]; simp
            cases h1 : r.nth 1 with
            | none =>
                right; left
                refine ⟨x, rfl, rfl, henv0, ?_⟩
                rw [Run.playerRun_eq_filterMap, Run.filterMap_nth_eq_none_iff]
                intro n
                cases n with
                | zero => simp
                | succ n' =>
                    rw [r.prefixPos_eq_of_none (by omega : 1 ≤ n' + 1) h1,
                      r.prefixPos_succ_some h0, Run.prefixPos_zero]; simp
            | some lm₁ =>
                rcases lm₁ with ⟨q₁, y⟩
                have h2leg := hleg 2
                rw [r.prefixPos_succ_some h1, r.prefixPos_succ_some h0, Run.prefixPos_zero,
                  List.nil_append] at h2leg
                cases q₁ with
                | env => exact False.elim h2leg
                | machine =>
                    have h2none : r.nth 2 = none := by
                      cases h2 : r.nth 2 with
                      | none => rfl
                      | some lm₂ =>
                          have h3leg := hleg 3
                          rw [r.prefixPos_succ_some h2, r.prefixPos_succ_some h1,
                            r.prefixPos_succ_some h0, Run.prefixPos_zero,
                            List.nil_append] at h3leg
                          exact False.elim h3leg
                    have hmach0 : (r.playerRun .machine).nth 0 = some (.machine, y) := by
                      have hlt : 0 <
                          ((r.prefixPos 2).filterMap (keepPlayerMove .machine)).length := by
                        rw [r.prefixPos_succ_some h1, r.prefixPos_succ_some h0,
                          Run.prefixPos_zero]; simp
                      rw [Run.playerRun_eq_filterMap, r.filterMap_nth_eq_of_lt _ hlt,
                        r.prefixPos_succ_some h1, r.prefixPos_succ_some h0,
                        Run.prefixPos_zero]; simp
                    right; right
                    exact ⟨x, y, rfl, rfl, h2none, henv0, hmach0⟩
  rcases hshape Δ hΔ with ⟨hΔ0, hΔe, hΔm⟩ | ⟨x, hΔ0, hΔ1, hΔe, hΔm⟩ |
      ⟨x, y, hΔ0, hΔ1, hΔ2, hΔe, hΔm⟩ <;>
    rcases hshape Γ hΓ with ⟨hΓ0, hΓe, hΓm⟩ | ⟨x', hΓ0, hΓ1, hΓe, hΓm⟩ |
      ⟨x', y', hΓ0, hΓ1, hΓ2, hΓe, hΓm⟩
  · apply Run.ext; funext n
    rw [Δ.none_of_le (Nat.zero_le n) hΔ0, Γ.none_of_le (Nat.zero_le n) hΓ0]
  · rw [he, hΓe] at hΔe; cases hΔe
  · rw [he, hΓe] at hΔe; cases hΔe
  · rw [he, hΓe] at hΔe; cases hΔe
  · rw [he, hΓe] at hΔe
    have hx := (Prod.mk.inj (Option.some.inj hΔe)).2; subst hx
    apply Run.ext; funext n
    match n with
    | 0 => rw [hΔ0, hΓ0]
    | n' + 1 => rw [Δ.none_of_le (by omega : 1 ≤ n' + 1) hΔ1, Γ.none_of_le (by omega) hΓ1]
  · rw [hm, hΓm] at hΔm; cases hΔm
  · rw [he, hΓe] at hΔe; cases hΔe
  · rw [hm, hΓm] at hΔm; cases hΔm
  · rw [he, hΓe] at hΔe; rw [hm, hΓm] at hΔm
    have hx := (Prod.mk.inj (Option.some.inj hΔe)).2
    have hy := (Prod.mk.inj (Option.some.inj hΔm)).2
    subst hx hy
    apply Run.ext; funext n
    match n with
    | 0 => rw [hΔ0, hΓ0]
    | 1 => rw [hΔ1, hΓ1]
    | n' + 2 => rw [Δ.none_of_le (by omega : 2 ≤ n' + 2) hΔ2, Γ.none_of_le (by omega) hΓ2]

/-- The 2-move static countermodel game `matchGame h`: `.env` challenges with `x : Move`,
`.machine` replies with `y : Move`, and `.machine` wins iff `h x y = true` (or if `.env` never
moves). Its legal positions are independent of `h`. -/
def matchGame (h : Move → Move → Bool) : StaticGame where
  toConstGame := matchConstGame h
  static_legal p _ _ hdel hΔ := matchConstGame_static_legal h p hdel hΔ
  static_win p Δ Γ hdel hΔ := by
    have hplΔ : (matchConstGame h).IsPlayerLegal p Δ := ConstGame.isPlayerLegal_of_winner hΔ
    have hplΓ : (matchConstGame h).IsPlayerLegal p Γ := matchConstGame_static_legal h p hdel hplΔ
    by_cases hlegΓ : (matchConstGame h).IsLegalRun Γ
    · have hplΓ_opp : (matchConstGame h).IsPlayerLegal p.neg Γ :=
        ConstGame.isPlayerLegal_of_isLegalRun hlegΓ p.neg
      have hplΔ_opp : (matchConstGame h).IsPlayerLegal p.neg Δ :=
        matchConstGame_static_legal h p.neg hdel.symm_neg hplΓ_opp
      have hlegΔ : (matchConstGame h).IsLegalRun Δ := by
        rw [ConstGame.isLegalRun_iff_both_playerLegal]
        cases p with
        | machine => simp only [Player.neg_machine] at hplΔ_opp; exact ⟨hplΔ, hplΔ_opp⟩
        | env => simp only [Player.neg_env] at hplΔ_opp; exact ⟨hplΔ_opp, hplΔ⟩
      have heq : Δ = Γ := matchConstGame_eq_of_isLegalRun_playerRun_eq h hlegΔ hlegΓ
        hdel.playerRun_machine hdel.playerRun_env
      rwa [← heq]
    · exact (ConstGame.winner_eq_iff _ _ _).mpr (Or.inr ⟨hlegΓ, hplΓ⟩)

theorem matchGame_legalPos_iff (h : Move → Move → Bool) (pos : Position) :
    (matchGame h).legalPos pos ↔
      pos = [] ∨ (∃ x, pos = [(.env, x)]) ∨ (∃ x y, pos = [(.env, x), (.machine, y)]) := by
  change matchLegalPos pos ↔ _
  cases pos with
  | nil => simp [matchLegalPos]
  | cons a rest =>
      rcases a with ⟨p, x⟩
      cases rest with
      | nil => cases p <;> simp [matchLegalPos]
      | cons b rest' =>
          rcases b with ⟨q, y⟩
          cases rest' with
          | nil => cases p <;> cases q <;> simp [matchLegalPos]
          | cons _ _ => simp [matchLegalPos]

theorem matchGame_neg_legalPos_iff (h : Move → Move → Bool) (pos : Position) :
    (matchGame h).neg.legalPos pos ↔
      pos = [] ∨ (∃ x, pos = [(.machine, x)]) ∨ (∃ x y, pos = [(.machine, x), (.env, y)]) := by
  rw [StaticGame.neg_legalPos_iff, matchGame_legalPos_iff]
  constructor
  · rintro (h0 | ⟨x, h1⟩ | ⟨x, y, h2⟩)
    · left; exact List.map_eq_nil_iff.mp h0
    · right; left; refine ⟨x, ?_⟩
      cases pos with
      | nil => simp at h1
      | cons a rest =>
          rcases a with ⟨p, m⟩
          cases rest with
          | cons _ _ => simp at h1
          | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
              have hf := congrArg Prod.fst h1; have hs := congrArg Prod.snd h1
              simp only [LabMove.neg_fst, LabMove.neg_snd] at hf hs
              subst hs; cases p <;> simp at hf ⊢
    · right; right; refine ⟨x, y, ?_⟩
      cases pos with
      | nil => simp at h2
      | cons a rest =>
          cases rest with
          | nil => simp at h2
          | cons b rest' =>
              cases rest' with
              | cons _ _ => simp at h2
              | nil =>
                  rcases a with ⟨p, m₁⟩; rcases b with ⟨q, m₂⟩
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
                  have hf1 := congrArg Prod.fst h2.1; have hs1 := congrArg Prod.snd h2.1
                  have hf2 := congrArg Prod.fst h2.2; have hs2 := congrArg Prod.snd h2.2
                  simp only [LabMove.neg_fst, LabMove.neg_snd] at hf1 hs1 hf2 hs2
                  subst hs1 hs2; cases p <;> cases q <;> simp at hf1 hf2 ⊢
  · rintro (rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩)
    · left; rfl
    · right; left; refine ⟨x, ?_⟩; simp only [List.map_cons, List.map_nil, List.cons.injEq,
        and_true]; apply Prod.ext <;> simp
    · right; right; refine ⟨x, y, ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact ⟨by apply Prod.ext <;> simp, by apply Prod.ext <;> simp⟩

theorem matchGame_winner_of_none (h : Move → Move → Bool) {r : Run}
    (hleg : (matchGame h).IsLegalRun r) (h0 : r.nth 0 = none) :
    (matchGame h).winner r = .machine := by
  rw [ConstGame.winner_of_isLegalRun hleg]
  simp [matchGame, matchConstGame, h0]

theorem matchGame_winner_of_one (h : Move → Move → Bool) {r : Run}
    (hleg : (matchGame h).IsLegalRun r) {x : Move}
    (h0 : r.nth 0 = some (.env, x)) (h1 : r.nth 1 = none) :
    (matchGame h).winner r = .env := by
  rw [ConstGame.winner_of_isLegalRun hleg]
  simp [matchGame, matchConstGame, h0, h1]

theorem matchGame_winner_of_two (h : Move → Move → Bool) {r : Run}
    (hleg : (matchGame h).IsLegalRun r) {x y : Move}
    (h0 : r.nth 0 = some (.env, x)) (h1 : r.nth 1 = some (.machine, y)) :
    (matchGame h).winner r = if h x y then .machine else .env := by
  rw [ConstGame.winner_of_isLegalRun hleg]
  simp [matchGame, matchConstGame, h0, h1]

theorem evalGame_matchGame_legalPos_indep {Gen : Type u} {Elem : Type v}
    (F : Formula Gen Elem) (I₁ I₂ : ConstInterp Gen Elem)
    (h₁ : ∀ P, ∃ f, I₁.gen P = matchGame f) (h₂ : ∀ P, ∃ f, I₂.gen P = matchGame f)
    (pos : Position) :
    (evalGame I₁ F.toCL2).legalPos pos ↔ (evalGame I₂ F.toCL2).legalPos pos := by
  induction F generalizing pos with
  | top | bot => simp
  | elemLit b p =>
      simp only [Formula.toCL2_elemLit, evalGame_elemLit]
      cases I₁.elem p <;> cases I₂.elem p <;> cases b <;>
        simp [StaticGame.top_legalPos_iff, StaticGame.bot_legalPos_iff]
  | genLit b P =>
      obtain ⟨f₁, hf₁⟩ := h₁ P; obtain ⟨f₂, hf₂⟩ := h₂ P
      cases b with
      | true =>
          simp only [Formula.toCL2_genLit, evalGame_genLit_true, hf₁, hf₂,
            matchGame_legalPos_iff]
      | false =>
          simp only [Formula.toCL2_genLit, evalGame_genLit_false, hf₁, hf₂,
            matchGame_neg_legalPos_iff]
  | and A B ihA ihB =>
      simp only [Formula.toCL2_and, evalGame_and, StaticGame.parAnd_legalPos_iff]
      rw [ihA, ihB]
  | or A B ihA ihB =>
      simp only [Formula.toCL2_or, evalGame_or, StaticGame.parOr_legalPos_iff]
      rw [ihA, ihB]

theorem evalGame_matchGame_isLegalRun_indep {Gen : Type u} {Elem : Type v}
    (F : Formula Gen Elem) (I₁ I₂ : ConstInterp Gen Elem)
    (h₁ : ∀ P, ∃ f, I₁.gen P = matchGame f) (h₂ : ∀ P, ∃ f, I₂.gen P = matchGame f)
    (r : Run) :
    (evalGame I₁ F.toCL2).IsLegalRun r ↔ (evalGame I₂ F.toCL2).IsLegalRun r := by
  rw [ConstGame.isLegalRun_iff, ConstGame.isLegalRun_iff]
  exact forall_congr' fun n ↦ evalGame_matchGame_legalPos_indep F I₁ I₂ h₁ h₂ (r.prefixPos n)

/-! ### Adversarial environment schedule and run analysis -/

/-- Positive general literal leaves of a **CL6**-formula. -/
def posLeaves {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) :
    List (Move × Bool × Gen) :=
  (genLeaves F).filter fun x ↦ x.2.1

/-- Negative general literal leaves of a **CL6**-formula. -/
def negLeaves {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) :
    List (Move × Bool × Gen) :=
  (genLeaves F).filter fun x ↦ !x.2.1

theorem mem_posLeaves_iff {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem)
    (x : Move × Bool × Gen) :
    x ∈ posLeaves F ↔ x ∈ genLeaves F ∧ x.2.1 = true := by
  simp [posLeaves]

theorem posLeaves_map_fst_nodup {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) :
    ((posLeaves F).map Prod.fst).Nodup :=
  ((List.filter_sublist).map Prod.fst).nodup (genLeaves_map_fst_nodup F)

theorem mem_negLeaves_iff {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem)
    (x : Move × Bool × Gen) :
    x ∈ negLeaves F ↔ x ∈ genLeaves F ∧ x.2.1 = false := by
  simp [negLeaves]

/-- Distinct initial challenge move `false :: [true, ..., true]` of index `k`. -/
def initMove (k : ℕ) : Move := false :: List.replicate k true

/-- Distinct response move `true :: [true, ..., true]` of tick `t`. -/
def respMove (t : ℕ) : Move := true :: List.replicate t true

theorem initMove_injective : Function.Injective initMove := by
  intro a b h
  unfold initMove at h
  injection h with _ hrep
  have hlen := congrArg List.length hrep
  simpa using hlen

theorem respMove_injective : Function.Injective respMove := by
  intro a b h
  unfold respMove at h
  injection h with _ hrep
  have hlen := congrArg List.length hrep
  simpa using hlen

private def pickNegResp {Gen : Type u} (negs : List (Move × Bool × Gen)) (pos₁ : Position)
    (t : ℕ) : Option Move :=
  match negs.find? (fun x ↦ decide ((posFilterAddr x.1 pos₁).length = 1 ∧
      (posFilterAddr x.1 pos₁).head?.map Prod.fst = some .machine)) with
  | some x => some (x.1 ++ respMove t)
  | none => none

private def advState {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) (M : HPM) (e : ℕ) :
    ℕ → ℕ × Position
  | 0 => (0, [])
  | t + 1 =>
      let st := advState F M e t
      let out := M.step e st.1 st.2
      let pos₁ := match out.2 with | none => st.2 | some m => st.2 ++ [(.machine, m)]
      let em :=
        if h : t < (posLeaves F).length then
          some ((posLeaves F)[t].1 ++ initMove t)
        else
          pickNegResp (negLeaves F) pos₁ t
      let pos₂ := match em with | none => pos₁ | some m => pos₁ ++ [(.env, m)]
      (out.1, pos₂)

/-- Deterministic adversarial environment schedule for formula `F`, HPM `M`, and valuation `e`:
for `t < (posLeaves F).length`, sends challenge `initMove t` to positive leaf `t`; afterwards,
answers the first waiting negative leaf with `respMove t`. -/
def advEnv {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) (M : HPM) (e : ℕ)
    (t : ℕ) : Option Move :=
  let st := advState F M e t
  let out := M.step e st.1 st.2
  let pos₁ := match out.2 with | none => st.2 | some m => st.2 ++ [(.machine, m)]
  if h : t < (posLeaves F).length then
    some ((posLeaves F)[t].1 ++ initMove t)
  else
    pickNegResp (negLeaves F) pos₁ t

private theorem runState_advEnv_eq {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem)
    (M : HPM) (e : ℕ) (t : ℕ) :
    M.runState e (advEnv F M e) t = advState F M e t := by
  induction t with
  | zero => simp [HPM.runState_zero, advState]
  | succ t ih =>
      rw [HPM.runState_succ, ih]
      rfl

private theorem playRun_env_move_at (M : HPM) (e : ℕ) (env : ℕ → Option Move) {k : ℕ} {m : Move}
    (hnth : (M.playRun e env).nth k = some (.env, m)) :
    ∃ t, env t = some m ∧
      let st := M.runState e env t
      let out := M.step e st.1 st.2
      let pos₁ : Position := match out.2 with
        | none => st.2 | some m' => st.2 ++ [(Player.machine, m')]
      k = pos₁.length ∧ (M.playRun e env).prefixPos k = pos₁ := by
  classical
  have hex : ∃ t, k < (M.runState e env t).2.length := by
    by_contra hno; push Not at hno
    have := (M.playRun_nth_eq_none_iff e env k).mpr hno
    rw [hnth] at this; cases this
  have hspec := Nat.find_spec hex
  cases hteq : Nat.find hex with
  | zero => rw [hteq, HPM.runState_zero] at hspec; simp at hspec
  | succ t =>
      rw [hteq] at hspec
      have hle_t : (M.runState e env t).2.length ≤ k := by
        by_contra hlt
        exact Nat.find_min hex (by omega : t < Nat.find hex) (by omega)
      have hk_eq := M.playRun_nth_eq_of_lt e env hspec
      rw [hnth] at hk_eq
      set st := M.runState e env t
      set out := M.step e st.1 st.2
      set pos₁ : Position := match out.2 with
        | none => st.2 | some m' => st.2 ++ [(Player.machine, m')]
      have hsucc : (M.runState e env (t + 1)).2 =
          match env t with | none => pos₁ | some em => pos₁ ++ [(Player.env, em)] := by
        rw [HPM.runState_succ]; rfl
      have hk_ge_pos1 : pos₁.length ≤ k := by
        cases hm' : out.2 with
        | none => simp only [pos₁, hm']; exact hle_t
        | some mm =>
            simp only [pos₁, hm', List.length_append, List.length_singleton]
            by_cases hkeq : k = st.2.length
            · subst hkeq
              have hpref : pos₁ <+: (M.runState e env (t + 1)).2 := by
                rw [hsucc]; cases env t <;> simp [List.prefix_append]
              have hget := list_getElem?_eq_of_prefix hpref (j := st.2.length)
                (by simp [pos₁, hm'])
              rw [← hk_eq] at hget
              simp only [pos₁, hm', List.getElem?_append_right (le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at hget
              cases hget
            · omega
      cases henv : env t with
      | none =>
          rw [hsucc, henv] at hspec; dsimp only at hspec; omega
      | some em =>
          rw [hsucc, henv] at hspec hk_eq; dsimp only at hspec hk_eq
          have hk_eq_len : k = pos₁.length := by
            simp only [List.length_append, List.length_singleton] at hspec; omega
          have hem : em = m := by
            rw [hk_eq_len, List.getElem?_append_right (le_refl _), Nat.sub_self,
              List.getElem?_cons_zero] at hk_eq
            exact (Prod.mk.inj (Option.some.inj hk_eq.symm)).2
          subst hem
          refine ⟨t, henv, hk_eq_len, ?_⟩
          apply List.ext_getElem?; intro j
          rw [(M.playRun e env).prefixPos_getElem?]
          by_cases hj : j < k
          · simp only [hj, ↓reduceIte]
            have hj1 : j < (M.runState e env (t + 1)).2.length := by
              rw [hsucc, henv]; dsimp only
              simp only [List.length_append, List.length_singleton]; omega
            rw [M.playRun_nth_eq_of_lt e env hj1, hsucc, henv]
            dsimp only
            rw [List.getElem?_append_left (by omega)]
          · simp only [hj, ↓reduceIte]
            change none = pos₁[j]?
            exact (List.getElem?_eq_none (by omega)).symm

private theorem playRun_prefixPos_eq_runState (M : HPM) (e : ℕ) (env : ℕ → Option Move) (t : ℕ) :
    (M.playRun e env).prefixPos (M.runState e env t).2.length = (M.runState e env t).2 := by
  apply List.ext_getElem?; intro j
  rw [(M.playRun e env).prefixPos_getElem?]
  by_cases hj : j < (M.runState e env t).2.length
  · simp only [hj, ↓reduceIte]; exact M.playRun_nth_eq_of_lt e env hj
  · simp only [hj, ↓reduceIte]; exact (List.getElem?_eq_none (by omega)).symm

theorem prefixIncomp_of_distinct_genLeaves {Gen : Type u} {Elem : Type v}
    {F : Formula Gen Elem} {u v : Move} {b₁ b₂ : Bool} {P₁ P₂ : Gen}
    (hu : (u, b₁, P₁) ∈ genLeaves F) (hv : (v, b₂, P₂) ∈ genLeaves F) (hne : u ≠ v) :
    PrefixIncomp u v := by
  have hpw := genLeaves_pairwise_prefixIncomp F
  have hu' : u ∈ (genLeaves F).map Prod.fst := List.mem_map.mpr ⟨(u, b₁, P₁), hu, rfl⟩
  have hv' : v ∈ (genLeaves F).map Prod.fst := List.mem_map.mpr ⟨(v, b₂, P₂), hv, rfl⟩
  generalize (genLeaves F).map Prod.fst = L at hpw hu' hv'
  induction L with
  | nil => cases hu'
  | cons a rest ih =>
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hu' with rfl | hu'' <;> rcases List.mem_cons.mp hv' with rfl | hv''
      · exact False.elim (hne rfl)
      · exact hpw.1 v hv''
      · exact (hpw.1 u hu'').symm
      · exact ih hpw.2 hu'' hv''

private theorem advEnv_env_moves_origin {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem)
    (M : HPM) (e : ℕ) {t : ℕ} {m : Move} (hm : advEnv F M e t = some m) :
    (∃ h : t < (posLeaves F).length, m = (posLeaves F)[t].1 ++ initMove t) ∨
    (∃ x ∈ negLeaves F, (posLeaves F).length ≤ t ∧ m = x.1 ++ respMove t) := by
  unfold advEnv at hm
  split_ifs at hm with ht
  · left; exact ⟨ht, (Option.some.inj hm).symm⟩
  · right
    unfold pickNegResp at hm
    dsimp only at hm
    split at hm
    · rename_i x hfind
      exact ⟨x, List.mem_of_find?_eq_some hfind, by omega, (Option.some.inj hm).symm⟩
    · cases hm

/-- `advEnv F M e` never makes an illegal environment move in `evalGame I F.toCL2` under any
`matchGame` interpretation `I`. -/
theorem advEnv_isPlayerLegal_env {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem)
    (M : HPM) (e : ℕ) (I : ConstInterp Gen Elem) (hI : ∀ P, ∃ f, I.gen P = matchGame f) :
    (evalGame I F.toCL2).IsPlayerLegal .env (M.playRun e (advEnv F M e)) := by
  set r := M.playRun e (advEnv F M e)
  rw [ConstGame.isPlayerLegal_iff]
  intro k hlegk lm hnth henv
  rcases lm with ⟨q, m⟩; simp only at henv; subst q
  obtain ⟨t, ht_env, hk_len, hpref_k⟩ := playRun_env_move_at M e (advEnv F M e) hnth
  have hst_eq := runState_advEnv_eq F M e t
  rw [r.prefixPos_succ_some hnth]
  unfold advEnv at ht_env
  split_ifs at ht_env with ht
  · injection ht_env with hm_eq; subst hm_eq
    obtain ⟨u, b, P, hleaf_eq⟩ : ∃ u b P, (posLeaves F)[t] = (u, b, P) := ⟨_, _, _, rfl⟩
    have hleaf_mem : (u, b, P) ∈ posLeaves F := hleaf_eq ▸ List.getElem_mem ht
    have hleaf_gen : (u, b, P) ∈ genLeaves F := (mem_posLeaves_iff F _).mp hleaf_mem |>.1
    have hleaf_pos : b = true := (mem_posLeaves_iff F _).mp hleaf_mem |>.2
    subst hleaf_pos
    have hu_eq : (posLeaves F)[t].1 = u := by rw [hleaf_eq]
    rw [hu_eq]
    have hno_env : ∀ j < k, ∀ mj, r.nth j = some (.env, mj) → ¬ (u <+: mj) := by
      intro j hj mj hjnth hupref
      obtain ⟨t', ht'_env, hk'_len, _⟩ := playRun_env_move_at M e (advEnv F M e) hjnth
      have ht'_lt : t' < t := by
        by_contra hge; push Not at hge
        by_cases heqt : t' = t
        · subst heqt; omega
        · have hle1 : t + 1 ≤ t' := by omega
          have hpref1 := M.runState_prefix_of_le e (advEnv F M e) hle1
          have hlen1 := hpref1.length_le
          have hsucc_len : k + 1 ≤ (M.runState e (advEnv F M e) (t + 1)).2.length := by
            rw [HPM.runState_succ]
            have hinv_env : advEnv F M e t = some (u ++ initMove t) := by
              unfold advEnv; simp [ht, hu_eq]
            dsimp only
            rw [hinv_env]
            simp only [List.length_append, List.length_singleton]
            rw [hk_len]; exact le_refl _
          have hle_j : (M.runState e (advEnv F M e) t').2.length ≤ j := by
            rw [hk'_len]
            cases (M.step e (M.runState e (advEnv F M e) t').1
                (M.runState e (advEnv F M e) t').2).2 <;> simp
          omega
      rcases advEnv_env_moves_origin F M e ht'_env with ⟨ht'', hmj⟩ | ⟨_, _, hge, _⟩
      · subst hmj
        set u' := (posLeaves F)[t'].1
        have hu'_mem : (posLeaves F)[t'] ∈ genLeaves F :=
          (mem_posLeaves_iff F _).mp (List.getElem_mem ht'') |>.1
        have hne : u ≠ u' := by
          have hnd : ((posLeaves F).map Prod.fst).Nodup := by
            have hsub : List.Sublist ((posLeaves F).map Prod.fst) ((genLeaves F).map Prod.fst) :=
              (List.filter_sublist).map Prod.fst
            exact hsub.nodup (genLeaves_map_fst_nodup F)
          intro heq
          have hget : ((posLeaves F).map Prod.fst)[t]'(by simp [ht]) =
              ((posLeaves F).map Prod.fst)[t']'(by simp [ht'']) := by
            simp only [List.getElem_map, hu_eq]; exact heq
          exact absurd ((List.Nodup.getElem_inj_iff hnd).mp hget) (by omega)
        have hinc := prefixIncomp_of_distinct_genLeaves hleaf_gen hu'_mem hne
        exact hinc.not_both_prefix hupref ⟨initMove t', rfl⟩
      · omega
    have hnil : posFilterAddr u (r.prefixPos k) = [] := by
      have hleg_u := evalGame_legalPos_at_leaf I hlegk hleaf_gen
      obtain ⟨f, hf⟩ := hI P
      simp only [↓reduceIte, hf, matchGame_legalPos_iff] at hleg_u
      have hcontra : ∀ x, (.env, x) ∈ posFilterAddr u (r.prefixPos k) → False := by
        intro x hmem
        rw [posFilterAddr_eq_filterMap, List.mem_filterMap] at hmem
        rcases hmem with ⟨lm', hlm', hst⟩
        rcases List.mem_iff_getElem?.mp hlm' with ⟨j, hj⟩
        have hjk : j < k := by
          by_contra hge
          rw [r.prefixPos_getElem?] at hj; simp [hge] at hj
        rw [r.prefixPos_getElem?] at hj; simp only [hjk, ↓reduceIte] at hj
        rcases (stripAddrMove_eq_some_iff u lm' (.env, x)).mp hst with ⟨hpref, heq⟩
        rcases lm' with ⟨q', mj⟩
        have hq' : q' = .env := (congrArg Prod.fst heq).symm
        subst hq'
        exact hno_env j hjk mj hj ((take_eq_iff_prefix u mj).mp hpref)
      rcases hleg_u with h0 | ⟨x, h1⟩ | ⟨x, _, h2⟩
      · exact h0
      · exact False.elim (hcontra x (by rw [h1]; simp))
      · exact False.elim (hcontra x (by rw [h2]; simp))
    apply evalGame_legalPos_append_at_leaf I hlegk hleaf_gen
    obtain ⟨f, hf⟩ := hI P
    simp only [↓reduceIte, hf, hnil, List.nil_append, matchGame_legalPos_iff]
    right; left; exact ⟨initMove t, rfl⟩
  · unfold pickNegResp at ht_env
    dsimp only at ht_env
    split at ht_env
    · rename_i x hfind
      injection ht_env with hm_eq; subst hm_eq
      have hx_mem : x ∈ negLeaves F := List.mem_of_find?_eq_some hfind
      have hx_gen : x ∈ genLeaves F := (mem_negLeaves_iff F x).mp hx_mem |>.1
      have hx_neg : x.2.1 = false := (mem_negLeaves_iff F x).mp hx_mem |>.2
      have hx_pred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hx_pred
      rw [← hst_eq] at hx_pred
      rw [← hpref_k] at hx_pred
      rcases x with ⟨w, b, P⟩; simp only at hx_neg; subst b
      apply evalGame_legalPos_append_at_leaf I hlegk hx_gen
      obtain ⟨f, hf⟩ := hI P
      simp only [Bool.false_eq_true, ↓reduceIte, hf, matchGame_neg_legalPos_iff]
      cases hpa : posFilterAddr w (r.prefixPos k) with
      | nil => rw [hpa] at hx_pred; simp at hx_pred
      | cons a rest =>
          rw [hpa] at hx_pred
          cases rest with
          | cons _ _ => simp at hx_pred
          | nil =>
              rcases a with ⟨qa, ma⟩
              simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx_pred
              rcases hx_pred with ⟨_, rfl⟩
              right; right; exact ⟨ma, respMove t, rfl⟩
    · cases ht_env

/-! ### Exact leaf run structure on legal runs of `advEnv` -/

/-- On a legal run against `advEnv F M e`, positive leaf `i` always begins with challenge
`(.env, initMove i)` and has either `1` or `2` moves. -/
theorem advEnv_legal_pos_leaf {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {M : HPM} {e : ℕ} {I : ConstInterp Gen Elem} (hI : ∀ P, ∃ f, I.gen P = matchGame f)
    (hleg : (evalGame I F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    {i : ℕ} (hi : i < (posLeaves F).length) :
    let r := M.playRun e (advEnv F M e)
    let u := (posLeaves F)[i].1
    (r.filterAddr u).nth 0 = some (.env, initMove i) ∧
    ((r.filterAddr u).nth 1 = none ∨ ∃ y, (r.filterAddr u).nth 1 = some (.machine, y)) := by
  set r := M.playRun e (advEnv F M e)
  obtain ⟨u, b, P, hleaf_eq⟩ : ∃ u b P, (posLeaves F)[i] = (u, b, P) := ⟨_, _, _, rfl⟩
  have hleaf_mem : (u, b, P) ∈ posLeaves F := hleaf_eq ▸ List.getElem_mem hi
  have hleaf_gen : (u, b, P) ∈ genLeaves F := (mem_posLeaves_iff F _).mp hleaf_mem |>.1
  have hleaf_pos : b = true := (mem_posLeaves_iff F _).mp hleaf_mem |>.2
  subst hleaf_pos
  have hu_eq : (posLeaves F)[i].1 = u := by rw [hleaf_eq]
  dsimp only
  rw [hu_eq]
  have hleg_u := evalGame_isLegalRun_at_leaf I hleg hleaf_gen
  obtain ⟨f, hf⟩ := hI P
  simp only [↓reduceIte, hf] at hleg_u
  have hpos_mem : (.env, initMove i) ∈
      posFilterAddr u (r.prefixPos (M.runState e (advEnv F M e) (i + 1)).2.length) := by
    rw [playRun_prefixPos_eq_runState, HPM.runState_succ]
    have henv : advEnv F M e i = some (u ++ initMove i) := by
      unfold advEnv; simp [hi, hu_eq]
    dsimp only
    rw [henv, posFilterAddr_append, posFilterAddr_singleton_append]
    simp
  rw [← run_filterAddr_prefixPos_eq] at hpos_mem
  have hlen_pos : 0 < ((r.filterAddr u).prefixPos
      (posFilterAddr u (r.prefixPos
        (M.runState e (advEnv F M e) (i + 1)).2.length)).length).length :=
    List.length_pos_of_mem hpos_mem
  have h0_ne : (r.filterAddr u).nth 0 ≠ none := by
    intro h0
    rw [(r.filterAddr u).prefixPos_eq_of_none (Nat.zero_le _) h0, Run.prefixPos_zero] at hlen_pos
    simp at hlen_pos
  rcases Option.ne_none_iff_exists'.mp h0_ne with ⟨⟨q₀, x₀⟩, h0⟩
  have hleg1 := (ConstGame.isLegalRun_iff _ _).mp hleg_u 1
  rw [(r.filterAddr u).prefixPos_succ_some h0, Run.prefixPos_zero, List.nil_append,
    matchGame_legalPos_iff] at hleg1
  have hq0 : q₀ = .env := by
    rcases hleg1 with h | ⟨_, h⟩ | ⟨_, _, h⟩
    · cases h
    · exact (Prod.mk.inj (List.cons.inj h).1).1
    · cases h
  subst hq0
  have h0_eq : (r.filterAddr u).nth 0 = some (.env, initMove i) := by
    have hleg3 := (ConstGame.isLegalRun_iff _ _).mp hleg_u
      (posFilterAddr u (r.prefixPos (M.runState e (advEnv F M e) (i + 1)).2.length)).length
    rw [matchGame_legalPos_iff] at hleg3
    have hpos_len : 0 < (posFilterAddr u
        (r.prefixPos (M.runState e (advEnv F M e) (i + 1)).2.length)).length := by
      have := (r.filterAddr u).prefixPos_length_le
        (posFilterAddr u (r.prefixPos (M.runState e (advEnv F M e) (i + 1)).2.length)).length
      omega
    have hget0 := (r.filterAddr u).prefixPos_getElem?
      (posFilterAddr u (r.prefixPos (M.runState e (advEnv F M e) (i + 1)).2.length)).length 0
    simp only [hpos_len, ↓reduceIte] at hget0
    rcases hleg3 with hnil | ⟨x, h1⟩ | ⟨x, _, h2⟩
    · rw [hnil] at hpos_mem; cases hpos_mem
    · rw [h1, List.mem_singleton] at hpos_mem
      have hx := (Prod.mk.inj hpos_mem).2
      rw [h1, List.getElem?_cons_zero, h0] at hget0
      have hx0 := (Prod.mk.inj (Option.some.inj hget0)).2
      rw [h0, ← hx0, ← hx]
    · rw [h2, List.mem_cons, List.mem_singleton] at hpos_mem
      rcases hpos_mem with heq | heq
      · have hx := (Prod.mk.inj heq).2
        rw [h2, List.getElem?_cons_zero, h0] at hget0
        have hx0 := (Prod.mk.inj (Option.some.inj hget0)).2
        rw [h0, ← hx0, ← hx]
      · cases heq
  refine ⟨h0_eq, ?_⟩
  cases h1 : (r.filterAddr u).nth 1 with
  | none => left; rfl
  | some lm₁ =>
      rcases lm₁ with ⟨q₁, y⟩
      have hleg2 := (ConstGame.isLegalRun_iff _ _).mp hleg_u 2
      rw [(r.filterAddr u).prefixPos_succ_some h1, (r.filterAddr u).prefixPos_succ_some h0_eq,
        Run.prefixPos_zero, List.nil_append, matchGame_legalPos_iff] at hleg2
      rcases hleg2 with h | ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
      · have hq1 : q₁ = .machine := (Prod.mk.inj (List.cons.inj (List.cons.inj h).2).1).1
        subst hq1
        right; exact ⟨y, rfl⟩

private theorem length_filter_mono {α : Type*} (L : List α) (p q : α → Bool)
    (himp : ∀ a ∈ L, p a = true → q a = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons b bs ih =>
      have hbs := ih (fun x hx ↦ himp x (List.mem_cons_of_mem _ hx))
      cases hp : p b with
      | false => cases hq : q b <;> simp [hp, hq] <;> omega
      | true => simp [hp, himp b List.mem_cons_self hp]; omega

private theorem length_filter_lt_of_imp_exists {α : Type*} (L : List α) (p q : α → Bool)
    (himp : ∀ a ∈ L, p a = true → q a = true)
    (hex : ∃ a ∈ L, p a = false ∧ q a = true) :
    (L.filter p).length + 1 ≤ (L.filter q).length := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; cases h
  | cons hd tl ih =>
      rcases hex with ⟨a, ha, hpa, hqa⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, hqa, List.length_cons]
        have hle := length_filter_mono tl p q (fun x hx ↦ himp x (List.mem_cons_of_mem _ hx))
        omega
      · have htl := ih (fun x hx ↦ himp x (List.mem_cons_of_mem _ hx)) ⟨a, ha', hpa, hqa⟩
        cases hp : p hd with
        | false => cases hq : q hd <;> simp [hp, hq] <;> omega
        | true => simp [hp, himp hd List.mem_cons_self hp]; omega

/-- On a legal run against `advEnv F M e`, every negative leaf `(w, false, P)` is either empty or
a 2-move run `[(.machine, x), (.env, respMove t)]` answered at a unique tick `t`. -/
theorem advEnv_legal_neg_leaf {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {M : HPM} {e : ℕ} {I : ConstInterp Gen Elem} (hI : ∀ P, ∃ f, I.gen P = matchGame f)
    (hleg : (evalGame I F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    {w : Move} {P : Gen} (hw : (w, false, P) ∈ genLeaves F) :
    let r := M.playRun e (advEnv F M e)
    (r.filterAddr w).nth 0 = none ∨
    ∃ x t, (posLeaves F).length ≤ t ∧ advEnv F M e t = some (w ++ respMove t) ∧
      (r.filterAddr w).nth 0 = some (.machine, x) ∧
      (r.filterAddr w).nth 1 = some (.env, respMove t) := by
  set r := M.playRun e (advEnv F M e)
  have hw_neg : (w, false, P) ∈ negLeaves F := (mem_negLeaves_iff F _).mpr ⟨hw, rfl⟩
  have hleg_w := evalGame_isLegalRun_at_leaf I hleg hw
  obtain ⟨f, hf⟩ := hI P
  simp only [Bool.false_eq_true, ↓reduceIte, hf] at hleg_w
  cases h0 : (r.filterAddr w).nth 0 with
  | none => exact Or.inl h0
  | some lm₀ =>
      right
      rcases lm₀ with ⟨q₀, x⟩
      have hleg1 := (ConstGame.isLegalRun_iff _ _).mp hleg_w 1
      rw [(r.filterAddr w).prefixPos_succ_some h0, Run.prefixPos_zero, List.nil_append,
        matchGame_neg_legalPos_iff] at hleg1
      have hq0 : q₀ = .machine := by
        rcases hleg1 with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · exact (Prod.mk.inj (List.cons.inj h).1).1
        · cases h
      subst hq0
      have hex1 : (r.filterAddr w).nth 1 ≠ none := by
        intro h1none
        have hexN : ∃ N, 0 < ((r.prefixPos N).filterMap (stripAddrMove w)).length := by
          rw [run_filterAddr_eq_filterMap] at h0
          by_contra hno; push Not at hno
          have := (Run.filterMap_nth_eq_none_iff (stripAddrMove w) r 0).mpr
            (fun N ↦ by have := hno N; omega)
          rw [h0] at this; cases this
        obtain ⟨N, hN⟩ := hexN
        obtain ⟨lm, hlm_mem, hlm_some⟩ : ∃ lm ∈ r.prefixPos N, (stripAddrMove w lm).isSome := by
          obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos hN
          rcases List.mem_filterMap.mp hy with ⟨lm, hlm, hst⟩
          exact ⟨lm, hlm, by simp [hst]⟩
        rcases List.mem_iff_getElem?.mp hlm_mem with ⟨k, hk⟩
        have hkN : k < N := by
          by_contra hge; rw [r.prefixPos_getElem?] at hk; simp [hge] at hk
        rw [r.prefixPos_getElem?] at hk; simp only [hkN, ↓reduceIte] at hk
        have hex_t1 : ∃ t₁, k < (M.runState e (advEnv F M e) t₁).2.length := by
          by_contra hno; push Not at hno
          have := (M.playRun_nth_eq_none_iff e (advEnv F M e) k).mpr hno
          rw [hk] at this; cases this
        obtain ⟨t₁, ht₁⟩ := hex_t1
        let t₀ := max t₁ (posLeaves F).length
        have hpos_t0 : 0 < (posFilterAddr w (M.runState e (advEnv F M e) t₀).2).length := by
          have hpref := M.runState_prefix_of_le e (advEnv F M e)
            (le_max_left t₁ (posLeaves F).length)
          have hkt0 : k < (M.runState e (advEnv F M e) t₀).2.length :=
            lt_of_lt_of_le ht₁ hpref.length_le
          have hmem : lm ∈ (M.runState e (advEnv F M e) t₀).2 := by
            have := M.playRun_nth_eq_of_lt e (advEnv F M e) hkt0
            rw [hk] at this
            exact List.mem_of_getElem? this.symm
          rcases Option.isSome_iff_exists.mp hlm_some with ⟨y, hy⟩
          exact List.length_pos_of_mem
            (by rw [posFilterAddr_eq_filterMap]; exact List.mem_filterMap.mpr ⟨lm, hmem, hy⟩)
        let done (t : ℕ) : ℕ :=
          ((negLeaves F).filter fun y ↦
            decide (2 ≤ (posFilterAddr y.1 (M.runState e (advEnv F M e) t).2).length)).length
        have hdone_grow : ∀ d, d ≤ done (t₀ + d) := by
          intro d
          induction d with
          | zero => exact Nat.zero_le _
          | succ d ih =>
              set t := t₀ + d
              have ht_ge : (posLeaves F).length ≤ t := by omega
              have hpref_t0 : (M.runState e (advEnv F M e) t₀).2 <+:
                  (M.runState e (advEnv F M e) t).2 :=
                M.runState_prefix_of_le e (advEnv F M e) (Nat.le_add_right t₀ d)
              set st := M.runState e (advEnv F M e) t
              set out := M.step e st.1 st.2
              set pos₁ : Position := match out.2 with
                | none => st.2 | some mm => st.2 ++ [(Player.machine, mm)]
              have hpref_pos1 : st.2 <+: pos₁ := by
                cases h : out.2 <;> simp [pos₁, h]
              have hpref_succ : pos₁ <+: (M.runState e (advEnv F M e) (t + 1)).2 := by
                rw [HPM.runState_succ]
                dsimp only
                cases h : advEnv F M e t with
                | none => exact List.prefix_refl _
                | some _ => exact List.prefix_append _ _
              have hw_len_pos : 0 < (posFilterAddr w pos₁).length :=
                lt_of_lt_of_le hpos_t0
                  ((list_filterMap_prefix (stripAddrMove w) (hpref_t0.trans hpref_pos1)).length_le
                    |> fun h ↦ by simpa [posFilterAddr_eq_filterMap] using h)
              have hw_len_le1 : (posFilterAddr w pos₁).length ≤ 1 := by
                have hp := list_filterMap_prefix (stripAddrMove w) hpref_succ
                rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap,
                  ← playRun_prefixPos_eq_runState, ← run_filterAddr_prefixPos_eq] at hp
                have hrun_le1 : ∀ m, ((r.filterAddr w).prefixPos m).length ≤ 1 := by
                  intro m
                  rcases le_total m 1 with hm | hm
                  · exact le_trans ((r.filterAddr w).prefixPos_length_le m) hm
                  · rw [(r.filterAddr w).prefixPos_eq_of_none hm h1none]
                    exact (r.filterAddr w).prefixPos_length_le 1
                exact le_trans hp.length_le (hrun_le1 _)
              have hw_len1 : (posFilterAddr w pos₁).length = 1 := by omega
              have hw_head : (posFilterAddr w pos₁).head?.map Prod.fst = some .machine := by
                have hleg_pos1 : (evalGame I F.toCL2).legalPos pos₁ := by
                  have hleg_s := (ConstGame.isLegalRun_iff _ _).mp hleg
                    (M.runState e (advEnv F M e) (t + 1)).2.length
                  rw [playRun_prefixPos_eq_runState] at hleg_s
                  exact (evalGame I F.toCL2).legalPos_of_prefix hpref_succ hleg_s
                have hlw := evalGame_legalPos_at_leaf I hleg_pos1 hw
                simp only [Bool.false_eq_true, ↓reduceIte, hf, matchGame_neg_legalPos_iff] at hlw
                rcases hlw with hnil | ⟨x', h1⟩ | ⟨x', y', h2⟩
                · rw [hnil] at hw_len1; simp at hw_len1
                · rw [h1]; rfl
                · rw [h2] at hw_len1; simp at hw_len1
              have hfind_some : ∃ y, (negLeaves F).find? (fun y ↦
                  decide ((posFilterAddr y.1 pos₁).length = 1 ∧
                    (posFilterAddr y.1 pos₁).head?.map Prod.fst = some .machine)) = some y := by
                by_contra hnone
                have hfn : (negLeaves F).find? (fun y ↦
                    decide ((posFilterAddr y.1 pos₁).length = 1 ∧
                      (posFilterAddr y.1 pos₁).head?.map Prod.fst = some .machine)) = none := by
                  cases hf' : (negLeaves F).find? _ with
                  | none => rfl
                  | some y => exact False.elim (hnone ⟨y, hf'⟩)
                have hbad := List.find?_eq_none.mp hfn (w, false, P) hw_neg
                simp [hw_len1, hw_head] at hbad
              rcases hfind_some with ⟨y, hy_find⟩
              have hy_mem : y ∈ negLeaves F := List.mem_of_find?_eq_some hy_find
              have hy_pred : (posFilterAddr y.1 pos₁).length = 1 ∧
                  (posFilterAddr y.1 pos₁).head?.map Prod.fst = some .machine := by
                simpa using List.find?_some hy_find
              have henv_t : advEnv F M e t = some (y.1 ++ respMove t) := by
                unfold advEnv
                have hnotlt : ¬ t < (posLeaves F).length := by omega
                simp only [hnotlt, ↓reduceDIte, pickNegResp, ← runState_advEnv_eq]
                change (match (negLeaves F).find? (fun x ↦
                    decide ((posFilterAddr x.1 pos₁).length = 1 ∧
                      (posFilterAddr x.1 pos₁).head?.map Prod.fst = some .machine)) with
                  | some x => some (x.1 ++ respMove t) | none => none) = some (y.1 ++ respMove t)
                rw [hy_find]
              have hy_old : (posFilterAddr y.1 st.2).length < 2 := by
                have hle := (list_filterMap_prefix (stripAddrMove y.1) hpref_pos1).length_le
                rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap] at hle
                omega
              have hy_new :
                  2 ≤ (posFilterAddr y.1 (M.runState e (advEnv F M e) (t + 1)).2).length := by
                have hsucc_eq : (M.runState e (advEnv F M e) (t + 1)).2 =
                    pos₁ ++ [(.env, y.1 ++ respMove t)] := by
                  rw [HPM.runState_succ, henv_t]; rfl
                rw [hsucc_eq, posFilterAddr_append, posFilterAddr_singleton_append,
                  List.length_append, hy_pred.1]
                simp
              have hgrow := length_filter_lt_of_imp_exists (negLeaves F)
                (fun z ↦ decide (2 ≤ (posFilterAddr z.1 st.2).length))
                (fun z ↦
                  decide (2 ≤ (posFilterAddr z.1 (M.runState e (advEnv F M e) (t + 1)).2).length))
                (fun z _ hz ↦ by
                  simp only [decide_eq_true_eq] at hz ⊢
                  have hle := (list_filterMap_prefix (stripAddrMove z.1)
                    (hpref_pos1.trans hpref_succ)).length_le
                  rw [← posFilterAddr_eq_filterMap, ← posFilterAddr_eq_filterMap] at hle
                  omega)
                ⟨y, hy_mem, by simp; omega, by simp [hy_new]⟩
              have hstep : done (t₀ + d) + 1 ≤ done (t₀ + d + 1) := hgrow
              have ih' : d ≤ done (t₀ + d) := ih
              rw [← Nat.add_assoc]
              omega
        have hbig := hdone_grow ((negLeaves F).length + 1)
        have hbound : done (t₀ + ((negLeaves F).length + 1)) ≤ (negLeaves F).length :=
          List.length_filter_le _ _
        omega
      rcases Option.ne_none_iff_exists'.mp hex1 with ⟨⟨q₁, y⟩, h1⟩
      have hleg2 := (ConstGame.isLegalRun_iff _ _).mp hleg_w 2
      rw [(r.filterAddr w).prefixPos_succ_some h1, (r.filterAddr w).prefixPos_succ_some h0,
        Run.prefixPos_zero, List.nil_append, matchGame_neg_legalPos_iff] at hleg2
      have hq1 : q₁ = .env := by
        rcases hleg2 with h | ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · cases h
        · exact (Prod.mk.inj (List.cons.inj (List.cons.inj h).2).1).1
      subst hq1
      have hexN : ∃ N, 1 < ((r.prefixPos N).filterMap (stripAddrMove w)).length := by
        rw [run_filterAddr_eq_filterMap] at h1
        by_contra hno; push Not at hno
        have := (Run.filterMap_nth_eq_none_iff (stripAddrMove w) r 1).mpr
          (fun N ↦ by have := hno N; omega)
        rw [h1] at this; cases this
      obtain ⟨N, hN⟩ := hexN
      have hy_mem : (.env, y) ∈ (r.prefixPos N).filterMap (stripAddrMove w) := by
        rw [← posFilterAddr_eq_filterMap, ← run_filterAddr_prefixPos_eq]
        have hget := (r.filterAddr w).prefixPos_getElem?
          (posFilterAddr w (r.prefixPos N)).length 1
        rw [posFilterAddr_eq_filterMap] at hget
        simp only [hN, ↓reduceIte, h1] at hget
        rw [← posFilterAddr_eq_filterMap] at hget
        exact List.mem_of_getElem? hget
      rcases List.mem_filterMap.mp hy_mem with ⟨lm', hlm', hst⟩
      rcases List.mem_iff_getElem?.mp hlm' with ⟨k, hk⟩
      have hkN : k < N := by
        by_contra hge; rw [r.prefixPos_getElem?] at hk; simp [hge] at hk
      rw [r.prefixPos_getElem?] at hk; simp only [hkN, ↓reduceIte] at hk
      rcases lm' with ⟨q', m'⟩
      rcases (stripAddrMove_eq_some_iff w (q', m') (.env, y)).mp hst with ⟨hpref, heq⟩
      have hq' : q' = .env := (congrArg Prod.fst heq).symm
      have hm'_drop : m'.drop w.length = y := (congrArg Prod.snd heq).symm
      subst hq'
      have hm'_eq : m' = w ++ y := by
        simp only at hpref
        calc m' = m'.take w.length ++ m'.drop w.length := (List.take_append_drop w.length m').symm
          _ = w ++ y := by rw [hpref, hm'_drop]
      subst hm'_eq
      obtain ⟨t, ht_env, _, _⟩ := playRun_env_move_at M e (advEnv F M e) hk
      rcases advEnv_env_moves_origin F M e ht_env with ⟨htlt, hmeq⟩ | ⟨z, hz_neg, htge, hmeq⟩
      · exfalso
        obtain ⟨u', b', P', hpos_eq⟩ : ∃ u' b' P', (posLeaves F)[t] = (u', b', P') := ⟨_, _, _, rfl⟩
        have hu_mem := (mem_posLeaves_iff F (u', b', P')).mp (hpos_eq ▸ List.getElem_mem htlt)
        have hne : w ≠ u' := by
          intro hweq; subst hweq
          have := genLeaves_eq_of_same_addr hw hu_mem.1
          have hb' : b' = true := hu_mem.2
          rw [hb'] at this; cases this.1
        have hinc := prefixIncomp_of_distinct_genLeaves hw hu_mem.1 hne
        rw [hpos_eq] at hmeq
        exact hinc.not_both_prefix ⟨y, rfl⟩ ⟨initMove t, hmeq.symm⟩
      · have hz_gen : z ∈ genLeaves F := (mem_negLeaves_iff F z).mp hz_neg |>.1
        have hweq : w = z.1 := by
          by_contra hne
          have hinc := prefixIncomp_of_distinct_genLeaves hw hz_gen hne
          exact hinc.not_both_prefix ⟨y, rfl⟩ ⟨respMove t, hmeq.symm⟩
        rw [← hweq] at hmeq
        have hy_eq : y = respMove t := List.append_cancel_left hmeq
        subst hy_eq
        exact ⟨x, t, htge, ht_env, h0, h1⟩

end CoL

end Papers.arxiv_1106_2272

end
