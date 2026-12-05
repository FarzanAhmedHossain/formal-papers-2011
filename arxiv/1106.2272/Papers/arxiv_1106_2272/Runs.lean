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

public import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Primrec.List

/-!
# Runs, Delays, Constant Games, and Static Games for Computability Logic

This module defines the foundational game-theoretic carriers of Japaridze's Computability Logic
(**CoL**): players (`machine` = `⊤`, `env` = `⊥`), bitstring moves, positions, runs, the
`p`-delay relation `IsDelay`, constant games (`ConstGame`), and static games (`StaticGame`),
together with the elementary games `top`, `bot`, and game negation `neg`.

## Main definitions

- `Papers.arxiv_1106_2272.CoL.Player`, `CoL.Move`, `CoL.LabMove`, `CoL.Position`, `CoL.Run`
- `Papers.arxiv_1106_2272.CoL.posFilterPrefix`, `CoL.posFilterAddr`
- `Papers.arxiv_1106_2272.CoL.IsDelay`: Japaridze's `p`-delay relation between runs.
- `Papers.arxiv_1106_2272.CoL.ConstGame`, `CoL.StaticGame`

## Main results

- `Papers.arxiv_1106_2272.CoL.IsDelay.symm_neg`, `IsDelay.neg`, `IsDelay.filterPrefix`,
  `IsDelay.filterAddr`: structural closure properties of `p`-delays.
- `Papers.arxiv_1106_2272.CoL.StaticGame.isPlayerLegal_of_prefix_delay`: prefix-delay legality
  transfer used both for parallel game operations and copycat strategies.
- `Papers.arxiv_1106_2272.CoL.StaticGame.neg`: negation of a static game.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CoL

/-! ### Players, moves, positions, and prefix filters -/

/-- The two players of Computability Logic: `machine` (`⊤`) and `env` (`⊥`). -/
inductive Player : Type
  | machine : Player
  | env : Player
  deriving DecidableEq, Repr

namespace Player

/-- Role-switch involution on players (`⊤ ↔ ⊥`). -/
def neg : Player → Player
  | .machine => .env
  | .env => .machine

@[simp]
theorem neg_machine : Player.machine.neg = .env := by rfl

@[simp]
theorem neg_env : Player.env.neg = .machine := by rfl

@[simp]
theorem neg_neg (p : Player) : p.neg.neg = p := by
  cases p <;> rfl

theorem neg_ne_self (p : Player) : p.neg ≠ p := by
  cases p <;> decide

theorem eq_or_eq_neg (p q : Player) : q = p ∨ q = p.neg := by
  cases p <;> cases q <;> simp

theorem neg_injective : Function.Injective Player.neg :=
  Function.LeftInverse.injective neg_neg

/-- Equivalence between `Player` and `Bool` (`machine ↔ true`, `env ↔ false`). -/
def equivBool : Player ≃ Bool where
  toFun | .machine => true | .env => false
  invFun | true => .machine | false => .env
  left_inv p := by cases p <;> rfl
  right_inv b := by cases b <;> rfl

@[simp]
theorem equivBool_machine : equivBool .machine = true := by rfl

@[simp]
theorem equivBool_env : equivBool .env = false := by rfl

instance instPrimcodable : Primcodable Player :=
  Primcodable.ofEquiv Bool equivBool

end Player

/-- A move in **CoL**, represented as a finite bitstring (`List Bool`). -/
abbrev Move : Type := List Bool

/-- A labeled move `(p, m)` made by player `p`. -/
abbrev LabMove : Type := Player × Move

/-- A finite position (finite sequence of labeled moves). -/
abbrev Position : Type := List LabMove

/-- Negate the player label of a labeled move. -/
def LabMove.neg (lm : LabMove) : LabMove := (lm.1.neg, lm.2)

@[simp]
theorem LabMove.neg_fst (lm : LabMove) : lm.neg.1 = lm.1.neg := by rfl

@[simp]
theorem LabMove.neg_snd (lm : LabMove) : lm.neg.2 = lm.2 := by rfl

@[simp]
theorem LabMove.neg_neg (lm : LabMove) : lm.neg.neg = lm := by
  cases lm; simp [LabMove.neg]

/-- Single-move prefix filter: strips bit `b` from moves starting with `b`. -/
def stripPrefixMove (b : Bool) (lm : LabMove) : Option LabMove :=
  match lm.2 with
  | b' :: rest => if b' = b then some (lm.1, rest) else none
  | [] => none

/-- Single-move player filter: keeps moves made by player `p`. -/
def keepPlayerMove (p : Player) (lm : LabMove) : Option LabMove :=
  if lm.1 = p then some lm else none

@[simp]
theorem stripPrefixMove_nil (b : Bool) (p : Player) :
    stripPrefixMove b (p, []) = none := by rfl

@[simp]
theorem stripPrefixMove_cons (b b' : Bool) (p : Player) (rest : Move) :
    stripPrefixMove b (p, b' :: rest) = if b' = b then some (p, rest) else none := by rfl

@[simp]
theorem keepPlayerMove_apply (p : Player) (lm : LabMove) :
    keepPlayerMove p lm = if lm.1 = p then some lm else none := by rfl

/-- Filter a finite position to moves beginning with bit `b`, stripping the leading bit. -/
def posFilterPrefix (b : Bool) (pos : Position) : Position :=
  pos.filterMap (stripPrefixMove b)

@[simp]
theorem posFilterPrefix_nil (b : Bool) : posFilterPrefix b [] = [] := by rfl

@[simp]
theorem posFilterPrefix_append (b : Bool) (p₁ p₂ : Position) :
    posFilterPrefix b (p₁ ++ p₂) = posFilterPrefix b p₁ ++ posFilterPrefix b p₂ := by
  simp [posFilterPrefix, List.filterMap_append]

theorem posFilterPrefix_eq_filterMap (b : Bool) (pos : Position) :
    posFilterPrefix b pos = pos.filterMap (stripPrefixMove b) := by rfl

theorem posFilterPrefix_cons (b : Bool) (lm : LabMove) (pos : Position) :
    posFilterPrefix b (lm :: pos) =
      (match stripPrefixMove b lm with | some x => [x] | none => []) ++
        posFilterPrefix b pos := by
  unfold posFilterPrefix
  cases h : stripPrefixMove b lm <;> simp [h]

@[simp]
theorem posFilterPrefix_singleton_cons (b b' : Bool) (p : Player) (m : Move) :
    posFilterPrefix b [(p, b' :: m)] = if b' = b then [(p, m)] else [] := by
  by_cases h : b' = b <;> simp [posFilterPrefix, h]

@[simp]
theorem posFilterPrefix_singleton_nil (b : Bool) (p : Player) :
    posFilterPrefix b [(p, [])] = [] := by
  simp [posFilterPrefix]

/-- Filter a finite position along a binary-tree address `addr : List Bool`. -/
def posFilterAddr : List Bool → Position → Position
  | [], pos => pos
  | b :: rest, pos => posFilterAddr rest (posFilterPrefix b pos)

@[simp]
theorem posFilterAddr_nil (pos : Position) : posFilterAddr [] pos = pos := by rfl

@[simp]
theorem posFilterAddr_cons (b : Bool) (rest : List Bool) (pos : Position) :
    posFilterAddr (b :: rest) pos = posFilterAddr rest (posFilterPrefix b pos) := by rfl

@[simp]
theorem posFilterAddr_empty (addr : List Bool) : posFilterAddr addr [] = [] := by
  induction addr with
  | nil => rfl
  | cons b rest ih => simp [ih]

@[simp]
theorem posFilterAddr_append (addr : List Bool) (p₁ p₂ : Position) :
    posFilterAddr addr (p₁ ++ p₂) = posFilterAddr addr p₁ ++ posFilterAddr addr p₂ := by
  induction addr generalizing p₁ p₂ with
  | nil => rfl
  | cons b rest ih => simp [ih]

theorem posFilterPrefix_map_neg (b : Bool) (pos : Position) :
    posFilterPrefix b (pos.map LabMove.neg) = (posFilterPrefix b pos).map LabMove.neg := by
  induction pos with
  | nil => rfl
  | cons lm rest ih =>
      rcases lm with ⟨p, m⟩
      cases m with
      | nil => simp only [List.map_cons, posFilterPrefix_cons, LabMove.neg, stripPrefixMove_nil,
          List.nil_append, ih]
      | cons b' ms =>
          by_cases hb : b' = b
          · subst hb
            simp only [List.map_cons, posFilterPrefix_cons, LabMove.neg, stripPrefixMove_cons,
              ↓reduceIte, List.singleton_append, ih]
          · simp only [List.map_cons, posFilterPrefix_cons, LabMove.neg, stripPrefixMove_cons,
              hb, ↓reduceIte, List.nil_append, ih]

theorem posFilterAddr_map_neg (addr : List Bool) (pos : Position) :
    posFilterAddr addr (pos.map LabMove.neg) = (posFilterAddr addr pos).map LabMove.neg := by
  induction addr generalizing pos with
  | nil => rfl
  | cons b rest ih => simp [posFilterPrefix_map_neg, ih]

theorem list_filterMap_prefix {α β : Type*} (f : α → Option β) {l₁ l₂ : List α}
    (h : l₁ <+: l₂) : l₁.filterMap f <+: l₂.filterMap f := by
  rcases h with ⟨t, rfl⟩
  rw [List.filterMap_append]
  exact List.prefix_append _ _

theorem list_getElem?_eq_of_prefix {α : Type*} {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {j : ℕ} (hj : j < l₁.length) : l₁[j]? = l₂[j]? := by
  rcases h with ⟨t, rfl⟩
  exact (List.getElem?_append_left hj).symm

/-! ### Runs -/

/-- A (finite or infinite) run of a **CoL** game: a sequence `nth : ℕ → Option LabMove` whose
`none` entries are upward-closed. -/
@[ext]
structure Run : Type where
  /-- The `n`-th labeled move of the run, or `none` if the run has fewer than `n + 1` moves. -/
  nth : ℕ → Option LabMove
  /-- Once the run terminates (`nth n = none`), no later move occurs. -/
  mono : ∀ n, nth n = none → nth (n + 1) = none

namespace Run

theorem none_of_le {r : Run} {m n : ℕ} (hmn : m ≤ n) (hm : r.nth m = none) :
    r.nth n = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact hm
  | succ d ih => exact r.mono (m + d) ih

theorem isSome_of_lt {r : Run} {m n : ℕ} (hmn : m < n) (hn : r.nth n ≠ none) :
    r.nth m ≠ none :=
  fun hm ↦ hn (none_of_le (Nat.le_of_lt hmn) hm)

/-- The finite prefix position consisting of the first `n` entries of `r`. -/
def prefixPos (r : Run) : ℕ → Position
  | 0 => []
  | n + 1 =>
      match r.nth n with
      | none => r.prefixPos n
      | some lm => r.prefixPos n ++ [lm]

@[simp]
theorem prefixPos_zero (r : Run) : r.prefixPos 0 = [] := by rfl

theorem prefixPos_succ_none {r : Run} {n : ℕ} (h : r.nth n = none) :
    r.prefixPos (n + 1) = r.prefixPos n := by
  simp [prefixPos, h]

theorem prefixPos_succ_some {r : Run} {n : ℕ} {lm : LabMove} (h : r.nth n = some lm) :
    r.prefixPos (n + 1) = r.prefixPos n ++ [lm] := by
  simp [prefixPos, h]

theorem prefixPos_length_le (r : Run) (n : ℕ) : (r.prefixPos n).length ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases h : r.nth n
      · rw [prefixPos_succ_none h]; omega
      · rw [prefixPos_succ_some h]; simp; omega

theorem prefixPos_length_eq_of_isSome {r : Run} {n : ℕ} (h : r.nth n ≠ none) :
    (r.prefixPos n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hprev : r.nth n ≠ none := isSome_of_lt (Nat.lt_succ_self n) h
      rcases Option.ne_none_iff_exists'.mp hprev with ⟨lm, hlm⟩
      rw [prefixPos_succ_some hlm, List.length_append, List.length_singleton, ih hprev]

theorem prefixPos_getElem? (r : Run) (n k : ℕ) :
    (r.prefixPos n)[k]? = if k < n then r.nth k else none := by
  induction n with
  | zero => simp
  | succ n ih =>
      cases h : r.nth n with
      | none =>
          rw [prefixPos_succ_none h, ih]
          by_cases hkn : k < n
          · have hlt : k < n + 1 := by omega
            simp [hkn, hlt]
          · by_cases hkeq : k = n
            · subst hkeq; simp [h]
            · have hlt : ¬ k < n + 1 := by omega
              simp [hkn, hlt]
      | some lm =>
          rw [prefixPos_succ_some h]
          have hlen : (r.prefixPos n).length = n :=
            prefixPos_length_eq_of_isSome (by simp [h])
          by_cases hkn : k < n
          · have hlt : k < n + 1 := by omega
            rw [List.getElem?_append_left (by omega), ih]
            simp [hkn, hlt]
          · by_cases hkeq : k = n
            · subst hkeq
              rw [List.getElem?_append_right (by omega), hlen]
              simp [h]
            · have hlt : ¬ k < n + 1 := by omega
              rw [List.getElem?_append_right (by omega), hlen]
              have hnone : ([lm] : Position)[k - n]? = none :=
                List.getElem?_eq_none (by simp; omega)
              simp [hlt, hnone]

theorem prefixPos_prefix_of_le (r : Run) {m n : ℕ} (hmn : m ≤ n) :
    r.prefixPos m <+: r.prefixPos n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
      rw [← Nat.add_assoc]
      cases h : r.nth (m + d) with
      | none => rw [prefixPos_succ_none h]; exact ih
      | some lm =>
          rw [prefixPos_succ_some h]
          exact ih.trans (List.prefix_append _ _)

theorem prefixPos_eq_of_none {r : Run} {m n : ℕ} (hmn : m ≤ n) (hm : r.nth m = none) :
    r.prefixPos n = r.prefixPos m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc]
      have hnone : r.nth (m + d) = none := none_of_le (Nat.le_add_right m d) hm
      rw [prefixPos_succ_none hnone, ih]

/-- Embed a finite position as a run. -/
def ofList (pos : Position) : Run where
  nth k := pos[k]?
  mono k hk := by
    rw [List.getElem?_eq_none_iff] at hk ⊢
    omega

@[simp]
theorem ofList_nth (pos : Position) (k : ℕ) : (ofList pos).nth k = pos[k]? := by rfl

theorem ofList_prefixPos (pos : Position) (n : ℕ) :
    (ofList pos).prefixPos n = pos.take n := by
  apply List.ext_getElem?
  intro k
  rw [prefixPos_getElem?, List.getElem?_take]
  simp [ofList]

theorem ofList_prefixPos_length (pos : Position) :
    (ofList pos).prefixPos pos.length = pos := by
  rw [ofList_prefixPos, List.take_length]

/-- Negate every player label in a run. -/
def neg (r : Run) : Run where
  nth k := (r.nth k).map LabMove.neg
  mono k hk := by
    simp only [Option.map_eq_none_iff] at hk ⊢
    exact r.mono k hk

@[simp]
theorem neg_nth (r : Run) (k : ℕ) : r.neg.nth k = (r.nth k).map LabMove.neg := by rfl

@[simp]
theorem neg_neg (r : Run) : r.neg.neg = r := by
  apply Run.ext; funext k
  have hinv : LabMove.neg ∘ LabMove.neg = id := funext LabMove.neg_neg
  simp [neg, Option.map_map, hinv]

theorem neg_prefixPos (r : Run) (n : ℕ) :
    r.neg.prefixPos n = (r.prefixPos n).map LabMove.neg := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases h : r.nth n with
      | none =>
          rw [prefixPos_succ_none (by simp [h]), prefixPos_succ_none h, ih]
      | some lm =>
          have h' : r.neg.nth n = some lm.neg := by simp [h]
          rw [prefixPos_succ_some h', prefixPos_succ_some h, ih, List.map_append]
          rfl

theorem neg_ofList (pos : Position) : (ofList pos).neg = ofList (pos.map LabMove.neg) := by
  apply Run.ext; funext k; simp [neg, ofList, List.getElem?_map]

/-- Drop the first move of a run. -/
def tail (r : Run) : Run where
  nth k := r.nth (k + 1)
  mono k hk := r.mono (k + 1) hk

@[simp]
theorem tail_nth (r : Run) (k : ℕ) : r.tail.nth k = r.nth (k + 1) := by rfl

theorem prefixPos_succ_eq_cons {r : Run} {lm : LabMove} (h0 : r.nth 0 = some lm) (n : ℕ) :
    r.prefixPos (n + 1) = lm :: r.tail.prefixPos n := by
  induction n with
  | zero => simp [prefixPos, h0]
  | succ n ih =>
      cases h : r.nth (n + 1) with
      | none =>
          rw [prefixPos_succ_none h, ih, prefixPos_succ_none (by simpa using h)]
      | some lm' =>
          rw [prefixPos_succ_some h, ih, prefixPos_succ_some (by simpa using h)]
          rfl

/-- Filter and map a run's moves via `f : LabMove → Option LabMove`, preserving order. -/
noncomputable def filterMap (f : LabMove → Option LabMove) (r : Run) : Run where
  nth j := by
    classical
    exact if h : ∃ n, j < ((r.prefixPos n).filterMap f).length then
      ((r.prefixPos h.choose).filterMap f)[j]?
    else
      none
  mono j hj := by
    classical
    by_cases h1 : ∃ n, j + 1 < ((r.prefixPos n).filterMap f).length
    · obtain ⟨n, hn⟩ := h1
      have h0 : ∃ n, j < ((r.prefixPos n).filterMap f).length := ⟨n, by omega⟩
      simp only [h0, ↓reduceDIte] at hj
      have hlt := h0.choose_spec
      rw [List.getElem?_eq_none_iff] at hj
      omega
    · simp [h1]

theorem filterMap_nth_eq_of_lt (f : LabMove → Option LabMove) (r : Run) {n j : ℕ}
    (hj : j < ((r.prefixPos n).filterMap f).length) :
    (r.filterMap f).nth j = ((r.prefixPos n).filterMap f)[j]? := by
  classical
  have hex : ∃ m, j < ((r.prefixPos m).filterMap f).length := ⟨n, hj⟩
  simp only [filterMap, hex, ↓reduceDIte]
  let m := hex.choose
  have hm : j < ((r.prefixPos m).filterMap f).length := hex.choose_spec
  rcases le_total m n with hmn | hnm
  · exact list_getElem?_eq_of_prefix (list_filterMap_prefix f (r.prefixPos_prefix_of_le hmn)) hm
  · exact (list_getElem?_eq_of_prefix
      (list_filterMap_prefix f (r.prefixPos_prefix_of_le hnm)) hj).symm

theorem filterMap_nth_eq_none_iff (f : LabMove → Option LabMove) (r : Run) (j : ℕ) :
    (r.filterMap f).nth j = none ↔ ∀ n, ((r.prefixPos n).filterMap f).length ≤ j := by
  classical
  constructor
  · intro h n
    by_contra hlt
    push Not at hlt
    rw [filterMap_nth_eq_of_lt f r hlt, List.getElem?_eq_none_iff] at h
    omega
  · intro h
    have hnot : ¬ ∃ n, j < ((r.prefixPos n).filterMap f).length := by
      rintro ⟨n, hn⟩; have := h n; omega
    simp [filterMap, hnot]

theorem filterMap_prefixPos_eq (f : LabMove → Option LabMove) (r : Run) (n : ℕ) :
    (r.filterMap f).prefixPos ((r.prefixPos n).filterMap f).length =
      (r.prefixPos n).filterMap f := by
  apply List.ext_getElem?
  intro j
  rw [prefixPos_getElem?]
  by_cases hj : j < ((r.prefixPos n).filterMap f).length
  · simp [hj, filterMap_nth_eq_of_lt f r hj]
  · simp only [hj, ↓reduceIte]
    exact (List.getElem?_eq_none (by omega)).symm

theorem filterMap_ofList (f : LabMove → Option LabMove) (pos : Position) :
    (ofList pos).filterMap f = ofList (pos.filterMap f) := by
  apply Run.ext; funext j
  by_cases hj : j < (pos.filterMap f).length
  · have h := filterMap_nth_eq_of_lt f (ofList pos) (n := pos.length)
      (by rwa [ofList_prefixPos_length])
    rw [ofList_prefixPos_length] at h
    exact h
  · rw [ofList_nth, List.getElem?_eq_none (by omega), filterMap_nth_eq_none_iff]
    intro n
    have hpref : (pos.take n).filterMap f <+: pos.filterMap f :=
      list_filterMap_prefix f (List.take_prefix n pos)
    have hle := hpref.length_le
    rw [ofList_prefixPos]
    omega

theorem filterMap_comp (f g : LabMove → Option LabMove) (r : Run) :
    (r.filterMap f).filterMap g = r.filterMap (fun x ↦ (f x).bind g) := by
  apply Run.ext; funext j
  have hlen_eq : ∀ n,
      (((r.filterMap f).prefixPos ((r.prefixPos n).filterMap f).length).filterMap g) =
        (r.prefixPos n).filterMap (fun x ↦ (f x).bind g) := by
    intro n
    rw [filterMap_prefixPos_eq, List.filterMap_filterMap]
  by_cases hex : ∃ n, j < ((r.prefixPos n).filterMap (fun x ↦ (f x).bind g)).length
  · obtain ⟨n, hn⟩ := hex
    rw [filterMap_nth_eq_of_lt _ r hn]
    have hn' : j < (((r.filterMap f).prefixPos
        ((r.prefixPos n).filterMap f).length).filterMap g).length := by
      rwa [hlen_eq n]
    rw [filterMap_nth_eq_of_lt g (r.filterMap f) hn', hlen_eq n]
  · push Not at hex
    have hR : (r.filterMap (fun x ↦ (f x).bind g)).nth j = none :=
      (filterMap_nth_eq_none_iff _ r j).mpr hex
    rw [hR, filterMap_nth_eq_none_iff]
    intro m
    by_contra hlt
    push Not at hlt
    by_cases hfin : ∃ n, ∀ k,
        ((r.prefixPos k).filterMap f).length ≤ ((r.prefixPos n).filterMap f).length
    · obtain ⟨n, hn⟩ := hfin
      have hnone : (r.filterMap f).nth ((r.prefixPos n).filterMap f).length = none :=
        (filterMap_nth_eq_none_iff f r _).mpr hn
      have hle : (((r.filterMap f).prefixPos m).filterMap g).length ≤
          (((r.filterMap f).prefixPos
            ((r.prefixPos n).filterMap f).length).filterMap g).length := by
        rcases le_total m ((r.prefixPos n).filterMap f).length with hmn | hnm
        · exact (list_filterMap_prefix g ((r.filterMap f).prefixPos_prefix_of_le hmn)).length_le
        · rw [prefixPos_eq_of_none hnm hnone]
      rw [hlen_eq n] at hle
      have := hex n
      omega
    · push Not at hfin
      have hgrow : ∀ M : ℕ, ∃ n, M ≤ ((r.prefixPos n).filterMap f).length := by
        intro M
        induction M with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ M ih =>
            obtain ⟨n, hn⟩ := ih
            obtain ⟨k, hk⟩ := hfin n
            exact ⟨k, by omega⟩
      obtain ⟨n, hn⟩ := hgrow m
      have hle := (list_filterMap_prefix g ((r.filterMap f).prefixPos_prefix_of_le hn)).length_le
      rw [hlen_eq n] at hle
      have := hex n
      omega

/-- Subsequence of moves made by player `p` in run `r`. -/
noncomputable def playerRun (p : Player) (r : Run) : Run :=
  r.filterMap (keepPlayerMove p)

/-- Restrict run `r` to moves beginning with bit `b`, stripping the leading bit. -/
noncomputable def filterPrefix (b : Bool) (r : Run) : Run :=
  r.filterMap (stripPrefixMove b)

/-- Restrict run `r` to moves along a binary-tree address `addr : List Bool`. -/
noncomputable def filterAddr : List Bool → Run → Run
  | [], r => r
  | b :: rest, r => (r.filterPrefix b).filterAddr rest

@[simp]
theorem filterAddr_nil (r : Run) : r.filterAddr [] = r := by rfl

@[simp]
theorem filterAddr_cons (b : Bool) (rest : List Bool) (r : Run) :
    r.filterAddr (b :: rest) = (r.filterPrefix b).filterAddr rest := by rfl

theorem playerRun_eq_filterMap (p : Player) (r : Run) :
    r.playerRun p = r.filterMap (keepPlayerMove p) := by rfl

theorem filterPrefix_eq_filterMap (b : Bool) (r : Run) :
    r.filterPrefix b = r.filterMap (stripPrefixMove b) := by rfl

theorem filterPrefix_ofList (b : Bool) (pos : Position) :
    (ofList pos).filterPrefix b = ofList (posFilterPrefix b pos) :=
  filterMap_ofList _ pos

theorem filterAddr_ofList (addr : List Bool) (pos : Position) :
    (ofList pos).filterAddr addr = ofList (posFilterAddr addr pos) := by
  induction addr generalizing pos with
  | nil => rfl
  | cons b rest ih => simp [filterPrefix_ofList, ih]

theorem filterPrefix_neg (b : Bool) (r : Run) :
    r.neg.filterPrefix b = (r.filterPrefix b).neg := by
  have h1 : ∀ n, (r.neg.prefixPos n).filterMap (stripPrefixMove b) =
      ((r.prefixPos n).filterMap (stripPrefixMove b)).map LabMove.neg := by
    intro n; rw [neg_prefixPos]; exact posFilterPrefix_map_neg b (r.prefixPos n)
  apply Run.ext; funext j
  by_cases hex : ∃ n, j < ((r.prefixPos n).filterMap (stripPrefixMove b)).length
  · obtain ⟨n, hn⟩ := hex
    have hn' : j < ((r.neg.prefixPos n).filterMap (stripPrefixMove b)).length := by
      rw [h1 n, List.length_map]; exact hn
    rw [filterPrefix, filterMap_nth_eq_of_lt _ r.neg hn', neg_nth, filterPrefix,
      filterMap_nth_eq_of_lt _ r hn, h1 n, List.getElem?_map]
  · push Not at hex
    have hL : (r.neg.filterPrefix b).nth j = none := by
      rw [filterPrefix, filterMap_nth_eq_none_iff]
      intro n; rw [h1 n, List.length_map]; exact hex n
    have hR : (r.filterPrefix b).nth j = none :=
      (filterMap_nth_eq_none_iff _ r j).mpr hex
    simp [hL, hR]

theorem filterAddr_neg (addr : List Bool) (r : Run) :
    r.neg.filterAddr addr = (r.filterAddr addr).neg := by
  induction addr generalizing r with
  | nil => rfl
  | cons b rest ih => simp [filterPrefix_neg, ih]

theorem playerRun_filterPrefix (p : Player) (b : Bool) (r : Run) :
    (r.filterPrefix b).playerRun p = (r.playerRun p).filterPrefix b := by
  unfold playerRun filterPrefix
  rw [filterMap_comp, filterMap_comp]
  congr 1
  funext ⟨q, m⟩
  cases m with
  | nil => by_cases h : q = p <;> simp [keepPlayerMove, stripPrefixMove, h]
  | cons b' rest =>
      by_cases h : q = p <;> by_cases hb : b' = b <;> simp [keepPlayerMove, stripPrefixMove, h, hb]

theorem playerRun_neg (p : Player) (r : Run) :
    r.neg.playerRun p = (r.playerRun p.neg).neg := by
  have hmap : ∀ (pos : Position), (pos.map LabMove.neg).filterMap (keepPlayerMove p) =
      (pos.filterMap (keepPlayerMove p.neg)).map LabMove.neg := by
    intro pos
    induction pos with
    | nil => rfl
    | cons lm rest ih =>
        rcases lm with ⟨q, m⟩
        rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
        cases p <;> cases q <;>
          simp only [LabMove.neg, keepPlayerMove, Player.neg_machine, Player.neg_env,
            ↓reduceIte, reduceCtorEq, List.map_cons]
        all_goals rw [ih]; rfl
  have h1 : ∀ n, (r.neg.prefixPos n).filterMap (keepPlayerMove p) =
      ((r.prefixPos n).filterMap (keepPlayerMove p.neg)).map LabMove.neg := by
    intro n; rw [neg_prefixPos]; exact hmap (r.prefixPos n)
  apply Run.ext; funext j
  by_cases hex : ∃ n, j < ((r.prefixPos n).filterMap (keepPlayerMove p.neg)).length
  · obtain ⟨n, hn⟩ := hex
    have hn' : j < ((r.neg.prefixPos n).filterMap (keepPlayerMove p)).length := by
      rw [h1 n, List.length_map]; exact hn
    rw [playerRun, filterMap_nth_eq_of_lt _ r.neg hn', neg_nth, playerRun,
      filterMap_nth_eq_of_lt _ r hn, h1 n, List.getElem?_map]
  · push Not at hex
    have hL : (r.neg.playerRun p).nth j = none := by
      rw [playerRun, filterMap_nth_eq_none_iff]
      intro n; rw [h1 n, List.length_map]; exact hex n
    have hR : (r.playerRun p.neg).nth j = none :=
      (filterMap_nth_eq_none_iff _ r j).mpr hex
    simp [hL, hR]

/-- Number of moves made by player `p` among the first `n` moves of `r`. -/
def playerCount (p : Player) (r : Run) (n : ℕ) : ℕ :=
  (r.prefixPos n).countP (fun lm ↦ decide (lm.1 = p))

@[simp]
theorem playerCount_zero (p : Player) (r : Run) : r.playerCount p 0 = 0 := by rfl

theorem playerCount_eq_countP (p : Player) (r : Run) (n : ℕ) :
    r.playerCount p n = (r.prefixPos n).countP (fun lm ↦ decide (lm.1 = p)) := by rfl

theorem playerCount_eq_filterMap_length (p : Player) (r : Run) (n : ℕ) :
    r.playerCount p n = ((r.prefixPos n).filterMap (keepPlayerMove p)).length := by
  unfold playerCount
  induction r.prefixPos n with
  | nil => rfl
  | cons lm rest ih =>
      rw [List.countP_cons, List.filterMap_cons, ih]
      by_cases h : lm.1 = p
      · simp [keepPlayerMove, h]
      · simp [keepPlayerMove, h]

theorem playerCount_add_neg (p : Player) (r : Run) (n : ℕ) :
    r.playerCount p n + r.playerCount p.neg n = (r.prefixPos n).length := by
  unfold playerCount
  induction r.prefixPos n with
  | nil => rfl
  | cons lm rest ih =>
      rcases lm with ⟨q, m⟩
      cases p <;> cases q <;> simp at ih ⊢ <;> omega

theorem playerCount_mono (p : Player) (r : Run) {m n : ℕ} (hmn : m ≤ n) :
    r.playerCount p m ≤ r.playerCount p n := by
  rcases r.prefixPos_prefix_of_le hmn with ⟨t, ht⟩
  unfold playerCount
  rw [← ht, List.countP_append]
  omega

theorem playerCount_succ_some {p : Player} {r : Run} {n : ℕ} {lm : LabMove}
    (h : r.nth n = some lm) :
    r.playerCount p (n + 1) = r.playerCount p n + if lm.1 = p then 1 else 0 := by
  unfold playerCount
  rw [prefixPos_succ_some h, List.countP_append]
  by_cases hq : lm.1 = p <;> simp [hq]

theorem playerCount_succ_none {p : Player} {r : Run} {n : ℕ} (h : r.nth n = none) :
    r.playerCount p (n + 1) = r.playerCount p n := by
  unfold playerCount
  rw [prefixPos_succ_none h]

theorem playerCount_neg (p : Player) (r : Run) (n : ℕ) :
    r.neg.playerCount p n = r.playerCount p.neg n := by
  unfold playerCount
  rw [neg_prefixPos, List.countP_map]
  congr 1
  funext ⟨q, m⟩
  cases p <;> cases q <;> rfl

/-- `r.IsPlayerMoveAt p j k` holds iff the `k`-th move of `r` is the `j`-th move made by `p`. -/
def IsPlayerMoveAt (p : Player) (r : Run) (j k : ℕ) : Prop :=
  r.playerCount p k = j ∧ ∃ m : Move, r.nth k = some (p, m)

theorem isPlayerMoveAt_iff (p : Player) (r : Run) (j k : ℕ) :
    r.IsPlayerMoveAt p j k ↔ r.playerCount p k = j ∧ ∃ m : Move, r.nth k = some (p, m) := by rfl

theorem isPlayerMoveAt_unique {p : Player} {r : Run} {j k₁ k₂ : ℕ}
    (h₁ : r.IsPlayerMoveAt p j k₁) (h₂ : r.IsPlayerMoveAt p j k₂) : k₁ = k₂ := by
  rcases h₁ with ⟨hc₁, m₁, hm₁⟩
  rcases h₂ with ⟨hc₂, m₂, hm₂⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := playerCount_succ_some (p := p) hm₁
    have hle := playerCount_mono p r (by omega : k₁ + 1 ≤ k₂)
    simp only [↓reduceIte] at hstep
    omega
  · have hstep := playerCount_succ_some (p := p) hm₂
    have hle := playerCount_mono p r (by omega : k₂ + 1 ≤ k₁)
    simp only [↓reduceIte] at hstep
    omega

theorem exists_isPlayerMoveAt_iff (p : Player) (r : Run) (j : ℕ) :
    (∃ k, r.IsPlayerMoveAt p j k) ↔ (r.playerRun p).nth j ≠ none := by
  constructor
  · rintro ⟨k, hc, m, hm⟩
    have hlt : j < ((r.prefixPos (k + 1)).filterMap (keepPlayerMove p)).length := by
      rw [← playerCount_eq_filterMap_length, playerCount_succ_some hm]
      simp [hc]
    rw [playerRun, filterMap_nth_eq_of_lt _ r hlt]
    exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem hlt⟩
  · intro hne
    have hex : ∃ n, j < r.playerCount p n := by
      by_contra hall
      push Not at hall
      apply hne
      rw [playerRun, filterMap_nth_eq_none_iff]
      intro n
      rw [← playerCount_eq_filterMap_length]
      exact hall n
    classical
    let n₀ := Nat.find hex
    have hn₀ : j < r.playerCount p n₀ := Nat.find_spec hex
    have hpos : 0 < n₀ := by
      by_contra h0
      have hzero : n₀ = 0 := by omega
      rw [hzero] at hn₀
      simp at hn₀
    obtain ⟨k, hk_eq⟩ : ∃ k, n₀ = k + 1 := ⟨n₀ - 1, by omega⟩
    have hk_le : r.playerCount p k ≤ j := by
      have hmin := Nat.find_min hex (show k < n₀ by omega)
      omega
    rw [hk_eq] at hn₀
    cases hnth : r.nth k with
    | none =>
        rw [playerCount_succ_none hnth] at hn₀
        omega
    | some lm =>
        rw [playerCount_succ_some hnth] at hn₀
        by_cases hq : lm.1 = p
        · rcases lm with ⟨q, m⟩
          simp only at hq; subst hq
          simp only [↓reduceIte] at hn₀
          exact ⟨k, by omega, m, hnth⟩
        · simp only [hq, ↓reduceIte] at hn₀
          omega

theorem length_prefixPos_eq_of_playerRun_eq {Δ Γ : Run}
    (hm : Δ.playerRun .machine = Γ.playerRun .machine)
    (he : Δ.playerRun .env = Γ.playerRun .env) (n : ℕ) :
    (Δ.prefixPos n).length = (Γ.prefixPos n).length := by
  have hle_total : ∀ A B : Run,
      A.playerRun .machine = B.playerRun .machine →
      A.playerRun .env = B.playerRun .env →
      (A.prefixPos n).length ≤ (B.prefixPos n).length := by
    intro A B hAm hAe
    by_contra hlt
    push Not at hlt
    have hBnone : B.nth (B.prefixPos n).length = none := by
      by_contra hsome
      have hlen : (B.prefixPos n).length < n :=
        lt_of_lt_of_le hlt (A.prefixPos_length_le n)
      have hge := (B.prefixPos_prefix_of_le (by omega : (B.prefixPos n).length + 1 ≤ n)).length_le
      have h1 := B.prefixPos_length_eq_of_isSome hsome
      rcases Option.ne_none_iff_exists'.mp hsome with ⟨lm, hlm⟩
      rw [B.prefixPos_succ_some hlm, List.length_append, List.length_singleton, h1] at hge
      omega
    have hBm_max : ∀ k, B.playerCount .machine k ≤ B.playerCount .machine n := by
      intro k
      rcases le_total k n with hkn | hnk
      · exact B.playerCount_mono .machine hkn
      · have hlenB : (B.prefixPos n).length ≤ n := B.prefixPos_length_le n
        have hnone_n : B.nth n = none := B.none_of_le hlenB hBnone
        unfold playerCount
        rw [B.prefixPos_eq_of_none hnk hnone_n]
    have hBe_max : ∀ k, B.playerCount .env k ≤ B.playerCount .env n := by
      intro k
      rcases le_total k n with hkn | hnk
      · exact B.playerCount_mono .env hkn
      · have hlenB : (B.prefixPos n).length ≤ n := B.prefixPos_length_le n
        have hnone_n : B.nth n = none := B.none_of_le hlenB hBnone
        unfold playerCount
        rw [B.prefixPos_eq_of_none hnk hnone_n]
    have hAm_le : A.playerCount .machine n ≤ B.playerCount .machine n := by
      by_contra hgt
      push Not at hgt
      have h1 : (A.playerRun .machine).nth (B.playerCount .machine n) ≠ none := by
        rw [playerRun, filterMap_nth_eq_of_lt _ A
          (by rw [← playerCount_eq_filterMap_length]; omega)]
        exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem
          (by rw [← playerCount_eq_filterMap_length]; omega)⟩
      rw [hAm] at h1
      apply h1
      rw [playerRun, filterMap_nth_eq_none_iff]
      intro k; rw [← playerCount_eq_filterMap_length]; exact hBm_max k
    have hAe_le : A.playerCount .env n ≤ B.playerCount .env n := by
      by_contra hgt
      push Not at hgt
      have h1 : (A.playerRun .env).nth (B.playerCount .env n) ≠ none := by
        rw [playerRun, filterMap_nth_eq_of_lt _ A
          (by rw [← playerCount_eq_filterMap_length]; omega)]
        exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem
          (by rw [← playerCount_eq_filterMap_length]; omega)⟩
      rw [hAe] at h1
      apply h1
      rw [playerRun, filterMap_nth_eq_none_iff]
      intro k; rw [← playerCount_eq_filterMap_length]; exact hBe_max k
    have hA_sum := A.playerCount_add_neg .machine n
    have hB_sum := B.playerCount_add_neg .machine n
    simp only [Player.neg_machine] at hA_sum hB_sum
    omega
  exact Nat.le_antisymm (hle_total Δ Γ hm he) (hle_total Γ Δ hm.symm he.symm)

end Run

/-! ### The `p`-delay relation between runs -/

/-- `IsDelay p Δ Γ` means `Γ` is a `p`-delay of `Δ`: both runs have identical subsequences of
`machine`-moves and `env`-moves, and at every step `n`, `Γ` contains at most as many `p`-moves
as `Δ` (equivalently, `p` never moves earlier in `Γ` than in `Δ`). -/
def IsDelay (p : Player) (Δ Γ : Run) : Prop :=
  Δ.playerRun .machine = Γ.playerRun .machine ∧
  Δ.playerRun .env = Γ.playerRun .env ∧
  ∀ n : ℕ, Γ.playerCount p n ≤ Δ.playerCount p n

theorem isDelay_iff (p : Player) (Δ Γ : Run) :
    IsDelay p Δ Γ ↔
      Δ.playerRun .machine = Γ.playerRun .machine ∧
      Δ.playerRun .env = Γ.playerRun .env ∧
      ∀ n : ℕ, Γ.playerCount p n ≤ Δ.playerCount p n := by rfl

namespace IsDelay

theorem playerRun_machine {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) :
    Δ.playerRun .machine = Γ.playerRun .machine := h.1

theorem playerRun_env {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) :
    Δ.playerRun .env = Γ.playerRun .env := h.2.1

theorem playerRun_eq {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) (q : Player) :
    Δ.playerRun q = Γ.playerRun q := by
  cases q with | machine => exact h.1 | env => exact h.2.1

theorem playerCount_le {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) (n : ℕ) :
    Γ.playerCount p n ≤ Δ.playerCount p n := h.2.2 n

theorem refl (p : Player) (r : Run) : IsDelay p r r :=
  ⟨rfl, rfl, fun _ ↦ le_refl _⟩

theorem trans {p : Player} {r₁ r₂ r₃ : Run}
    (h₁ : IsDelay p r₁ r₂) (h₂ : IsDelay p r₂ r₃) : IsDelay p r₁ r₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun n ↦ le_trans (h₂.2.2 n) (h₁.2.2 n)⟩

theorem symm_neg {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) : IsDelay p.neg Γ Δ := by
  refine ⟨h.1.symm, h.2.1.symm, fun n ↦ ?_⟩
  have hlen := Run.length_prefixPos_eq_of_playerRun_eq h.1 h.2.1 n
  have hΔ := Δ.playerCount_add_neg p n
  have hΓ := Γ.playerCount_add_neg p n
  have hle := h.2.2 n
  omega

theorem neg {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) : IsDelay p.neg Δ.neg Γ.neg := by
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · simp [Run.playerRun_neg, h.2.1]
  · simp [Run.playerRun_neg, h.1]
  · simp [Run.playerCount_neg, h.2.2 n]

theorem playerMoveAt_le {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) {j kΔ kΓ : ℕ}
    (hΔ : Δ.IsPlayerMoveAt p j kΔ) (hΓ : Γ.IsPlayerMoveAt p j kΓ) : kΔ ≤ kΓ := by
  by_contra hlt
  push Not at hlt
  have hstep := Run.playerCount_succ_some (p := p) hΓ.2.choose_spec
  simp only [↓reduceIte] at hstep
  have hmono := Γ.playerCount_mono p (by omega : kΓ + 1 ≤ kΔ)
  have hdel := h.2.2 kΔ
  rw [hΓ.1] at hstep
  rw [hΔ.1] at hdel
  omega

theorem of_playerMoveAt_le {p : Player} {Δ Γ : Run}
    (hm : Δ.playerRun .machine = Γ.playerRun .machine)
    (he : Δ.playerRun .env = Γ.playerRun .env)
    (hle : ∀ j kΔ kΓ, Δ.IsPlayerMoveAt p j kΔ → Γ.IsPlayerMoveAt p j kΓ → kΔ ≤ kΓ) :
    IsDelay p Δ Γ := by
  refine ⟨hm, he, fun n ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let j := Δ.playerCount p n
  have hj_lt : j < Γ.playerCount p n := hgt
  have hΓ_ex : ∃ kΓ, Γ.IsPlayerMoveAt p j kΓ := by
    rw [Run.exists_isPlayerMoveAt_iff, Run.playerRun,
      Run.filterMap_nth_eq_of_lt _ Γ (by rw [← Run.playerCount_eq_filterMap_length]; exact hj_lt)]
    exact Option.ne_none_iff_exists'.mpr ⟨_, List.getElem?_eq_getElem
      (by rw [← Run.playerCount_eq_filterMap_length]; exact hj_lt)⟩
  obtain ⟨kΓ, hkΓ⟩ := hΓ_ex
  have hkΓ_lt : kΓ < n := by
    by_contra hge
    have := Γ.playerCount_mono p (Nat.le_of_not_lt hge)
    rw [hkΓ.1] at this
    omega
  have hΔ_ex : ∃ kΔ, Δ.IsPlayerMoveAt p j kΔ := by
    rw [Run.exists_isPlayerMoveAt_iff]
    have hpr : Δ.playerRun p = Γ.playerRun p := by cases p <;> assumption
    rw [hpr, ← Run.exists_isPlayerMoveAt_iff]
    exact ⟨kΓ, hkΓ⟩
  obtain ⟨kΔ, hkΔ⟩ := hΔ_ex
  have hkΔ_ge : n ≤ kΔ := by
    by_contra hlt
    push Not at hlt
    have hstep := Run.playerCount_succ_some (p := p) hkΔ.2.choose_spec
    simp only [↓reduceIte] at hstep
    have hmono := Δ.playerCount_mono p (by omega : kΔ + 1 ≤ n)
    rw [hkΔ.1] at hstep
    omega
  have := hle j kΔ kΓ hkΔ hkΓ
  omega

theorem oppCount_le_of_playerMoveAt {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) {j kΔ kΓ : ℕ}
    (hΔ : Δ.IsPlayerMoveAt p j kΔ) (hΓ : Γ.IsPlayerMoveAt p j kΓ) :
    Δ.playerCount p.neg kΔ ≤ Γ.playerCount p.neg kΓ := by
  have hk : kΔ ≤ kΓ := h.playerMoveAt_le hΔ hΓ
  have hlenΔ : (Δ.prefixPos kΔ).length = kΔ :=
    Δ.prefixPos_length_eq_of_isSome (by rcases hΔ.2 with ⟨m, hm⟩; simp [hm])
  have hlenΓ : (Γ.prefixPos kΓ).length = kΓ :=
    Γ.prefixPos_length_eq_of_isSome (by rcases hΓ.2 with ⟨m, hm⟩; simp [hm])
  have hsΔ := Δ.playerCount_add_neg p kΔ
  have hsΓ := Γ.playerCount_add_neg p kΓ
  rw [hΔ.1, hlenΔ] at hsΔ
  rw [hΓ.1, hlenΓ] at hsΓ
  omega

private theorem countP_posFilterPrefix_eq (q : Player) (b : Bool) (pos : Position) :
    (posFilterPrefix b pos).countP (fun lm ↦ decide (lm.1 = q)) =
      (posFilterPrefix b (pos.filterMap (keepPlayerMove q))).length := by
  induction pos with
  | nil => rfl
  | cons lm rest ih =>
      rcases lm with ⟨p, m⟩
      rw [posFilterPrefix_cons, List.filterMap_cons]
      cases m with
      | nil =>
          by_cases h : p = q <;>
            simp [stripPrefixMove, keepPlayerMove, h, posFilterPrefix_cons, ih]
      | cons b' ms =>
          by_cases h : p = q <;> by_cases hb : b' = b <;>
            simp [stripPrefixMove, keepPlayerMove, h, hb, posFilterPrefix_cons, ih]

private theorem filterPrefix_isPlayerMoveAt_lift (p : Player) (b : Bool) (r : Run)
    {j k : ℕ} (hk : (r.filterPrefix b).IsPlayerMoveAt p j k) :
    ∃ K : ℕ,
      (r.filterPrefix b).playerCount p.neg k =
        (posFilterPrefix b ((r.playerRun p.neg).prefixPos (r.playerCount p.neg K))).length ∧
      ∃ (J : ℕ) (m : Move),
        r.IsPlayerMoveAt p J K ∧
        (posFilterPrefix b ((r.playerRun p).prefixPos J)).length = j ∧
        (r.playerRun p).nth J = some (p, b :: m) := by
  rcases hk with ⟨hc, m, hm⟩
  have hex : ∃ N, k < (posFilterPrefix b (r.prefixPos N)).length := by
    by_contra hall
    push Not at hall
    have hnone : (r.filterPrefix b).nth k = none :=
      (Run.filterMap_nth_eq_none_iff (stripPrefixMove b) r k).mpr hall
    rw [hm] at hnone; cases hnone
  classical
  let N := Nat.find hex
  have hN : k < (posFilterPrefix b (r.prefixPos N)).length := Nat.find_spec hex
  have hNpos : 0 < N := by
    by_contra h0
    have hzero : N = 0 := by omega
    rw [hzero] at hN; simp at hN
  obtain ⟨K, hNK⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  have hKle : (posFilterPrefix b (r.prefixPos K)).length ≤ k := by
    have := Nat.find_min hex (show K < N by omega); omega
  rw [hNK] at hN
  cases hKnth : r.nth K with
  | none =>
      rw [r.prefixPos_succ_none hKnth] at hN; omega
  | some lm =>
      rw [r.prefixPos_succ_some hKnth, posFilterPrefix_append] at hN
      rcases lm with ⟨q, mv⟩
      cases mv with
      | nil =>
          rw [List.length_append, show (posFilterPrefix b [(q, [])]).length = 0 by
            simp [posFilterPrefix]] at hN
          omega
      | cons b' ms =>
          by_cases hb : b' = b
          · subst b'
            have hk_eq : (posFilterPrefix b (r.prefixPos K)).length = k := by
              have hlen1 : (posFilterPrefix b [(q, b :: ms)]).length = 1 := by
                simp [posFilterPrefix]
              rw [List.length_append, hlen1] at hN
              omega
            have hget := Run.filterMap_nth_eq_of_lt (stripPrefixMove b) r (n := K + 1) (j := k)
              (by simpa [posFilterPrefix, r.prefixPos_succ_some hKnth] using hN)
            rw [← Run.filterPrefix_eq_filterMap, hm, r.prefixPos_succ_some hKnth,
              ← posFilterPrefix_eq_filterMap, posFilterPrefix_append,
              List.getElem?_append_right (by omega), hk_eq] at hget
            simp only [posFilterPrefix, List.filterMap_cons, stripPrefixMove_cons, ↓reduceIte,
              List.filterMap_nil, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hget
            rcases hget with ⟨rfl, rfl⟩
            have hpref_k : (r.filterPrefix b).prefixPos k = posFilterPrefix b (r.prefixPos K) := by
              rw [← hk_eq]; exact r.filterMap_prefixPos_eq (stripPrefixMove b) K
            have hJ_len : ((r.prefixPos K).filterMap (keepPlayerMove p)).length =
                r.playerCount p K := (r.playerCount_eq_filterMap_length p K).symm
            have hJ_opp : ((r.prefixPos K).filterMap (keepPlayerMove p.neg)).length =
                r.playerCount p.neg K := (r.playerCount_eq_filterMap_length p.neg K).symm
            refine ⟨K, ?_, r.playerCount p K, m, ⟨rfl, b :: m, hKnth⟩, ?_, ?_⟩
            · rw [show (r.filterPrefix b).playerCount p.neg k =
                  ((r.filterPrefix b).prefixPos k).countP (fun lm ↦ decide (lm.1 = p.neg)) from rfl,
                hpref_k, countP_posFilterPrefix_eq, ← hJ_opp]
              congr 2
              exact (r.filterMap_prefixPos_eq (keepPlayerMove p.neg) K).symm
            · have hc' : (posFilterPrefix b (r.prefixPos K)).countP
                  (fun lm ↦ decide (lm.1 = p)) = j := by
                simpa [Run.playerCount, hpref_k] using hc
              rw [← hc', countP_posFilterPrefix_eq, ← hJ_len]
              congr 2
              exact r.filterMap_prefixPos_eq (keepPlayerMove p) K
            · have hJlt : r.playerCount p K <
                  ((r.prefixPos (K + 1)).filterMap (keepPlayerMove p)).length := by
                rw [← r.playerCount_eq_filterMap_length, r.playerCount_succ_some hKnth]; simp
              rw [Run.playerRun, Run.filterMap_nth_eq_of_lt _ r hJlt, r.prefixPos_succ_some hKnth,
                List.filterMap_append, List.getElem?_append_right (by omega), hJ_len]
              simp
          · simp only [posFilterPrefix_eq_filterMap, List.length_append, List.filterMap_cons,
              stripPrefixMove_cons, hb, ↓reduceIte, List.filterMap_nil, List.length_nil] at hKle hN
            omega

theorem filterPrefix (b : Bool) {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) :
    IsDelay p (Δ.filterPrefix b) (Γ.filterPrefix b) := by
  have hm : (Δ.filterPrefix b).playerRun .machine = (Γ.filterPrefix b).playerRun .machine := by
    rw [Run.playerRun_filterPrefix, Run.playerRun_filterPrefix, h.1]
  have he : (Δ.filterPrefix b).playerRun .env = (Γ.filterPrefix b).playerRun .env := by
    rw [Run.playerRun_filterPrefix, Run.playerRun_filterPrefix, h.2.1]
  refine of_playerMoveAt_le hm he (fun j kΔ kΓ hΔ hΓ ↦ ?_)
  obtain ⟨KΔ, hΔ_opp, JΔ, mΔ, hJΔ_at, hJΔ_len, hJΔ_nth⟩ := filterPrefix_isPlayerMoveAt_lift p b Δ hΔ
  obtain ⟨KΓ, hΓ_opp, JΓ, mΓ, hJΓ_at, hJΓ_len, hJΓ_nth⟩ := filterPrefix_isPlayerMoveAt_lift p b Γ hΓ
  have hpr : Δ.playerRun p = Γ.playerRun p := by
    cases p with | machine => exact h.1 | env => exact h.2.1
  have hpropp : Δ.playerRun p.neg = Γ.playerRun p.neg := by
    cases p with | machine => exact h.2.1 | env => exact h.1
  have hJeq : JΔ = JΓ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (Δ.playerRun p).prefixPos_prefix_of_le (by omega : JΔ + 1 ≤ JΓ)
      have h2 := (list_filterMap_prefix (stripPrefixMove b) h1).length_le
      have h3 : (posFilterPrefix b ((Δ.playerRun p).prefixPos (JΔ + 1))).length = j + 1 := by
        rw [(Δ.playerRun p).prefixPos_succ_some hJΔ_nth, posFilterPrefix_append,
          List.length_append, hJΔ_len]
        simp [posFilterPrefix]
      rw [← posFilterPrefix_eq_filterMap, ← posFilterPrefix_eq_filterMap, hpr] at h2
      rw [hpr] at h3
      omega
    · have h1 := (Γ.playerRun p).prefixPos_prefix_of_le (by omega : JΓ + 1 ≤ JΔ)
      have h2 := (list_filterMap_prefix (stripPrefixMove b) h1).length_le
      have h3 : (posFilterPrefix b ((Γ.playerRun p).prefixPos (JΓ + 1))).length = j + 1 := by
        rw [(Γ.playerRun p).prefixPos_succ_some hJΓ_nth, posFilterPrefix_append,
          List.length_append, hJΓ_len]
        simp [posFilterPrefix]
      rw [← posFilterPrefix_eq_filterMap, ← posFilterPrefix_eq_filterMap, ← hpr] at h2
      rw [← hpr] at h3
      omega
  subst hJeq
  have hopp_le := h.oppCount_le_of_playerMoveAt hJΔ_at hJΓ_at
  have hpref_opp : (Δ.playerRun p.neg).prefixPos (Δ.playerCount p.neg KΔ) <+:
      (Γ.playerRun p.neg).prefixPos (Γ.playerCount p.neg KΓ) := by
    rw [hpropp]
    exact (Γ.playerRun p.neg).prefixPos_prefix_of_le hopp_le
  have hopp_b : (Δ.filterPrefix b).playerCount p.neg kΔ ≤
      (Γ.filterPrefix b).playerCount p.neg kΓ := by
    rw [hΔ_opp, hΓ_opp]
    exact (list_filterMap_prefix (stripPrefixMove b) hpref_opp).length_le
  have hlenΔ : ((Δ.filterPrefix b).prefixPos kΔ).length = kΔ :=
    (Δ.filterPrefix b).prefixPos_length_eq_of_isSome (by rcases hΔ.2 with ⟨m, hm'⟩; simp [hm'])
  have hlenΓ : ((Γ.filterPrefix b).prefixPos kΓ).length = kΓ :=
    (Γ.filterPrefix b).prefixPos_length_eq_of_isSome (by rcases hΓ.2 with ⟨m, hm'⟩; simp [hm'])
  have hsΔ := (Δ.filterPrefix b).playerCount_add_neg p kΔ
  have hsΓ := (Γ.filterPrefix b).playerCount_add_neg p kΓ
  rw [hΔ.1, hlenΔ] at hsΔ
  rw [hΓ.1, hlenΓ] at hsΓ
  omega

theorem filterAddr (addr : List Bool) {p : Player} {Δ Γ : Run} (h : IsDelay p Δ Γ) :
    IsDelay p (Δ.filterAddr addr) (Γ.filterAddr addr) := by
  induction addr generalizing Δ Γ with
  | nil => exact h
  | cons b rest ih => exact ih (h.filterPrefix b)

end IsDelay

/-! ### Constant games and static games -/

/-- A constant game in Computability Logic: prefix-closed legal positions plus a winner function
on legal runs. Illegal runs are automatically lost by the player who made the first illegal
move. -/
structure ConstGame : Type where
  /-- Predicate determining whether a finite position is legal. -/
  legalPos : Position → Prop
  /-- The empty position is always legal. -/
  legalPos_nil : legalPos []
  /-- Every prefix of a legal position is legal. -/
  legalPos_prefix : ∀ {pos lm}, legalPos (pos ++ [lm]) → legalPos pos
  /-- Winner on legal runs. -/
  winLegal : Run → Player

namespace ConstGame

theorem legalPos_of_prefix {G : ConstGame} {p₁ p₂ : Position} (hpref : p₁ <+: p₂)
    (h₂ : G.legalPos p₂) : G.legalPos p₁ := by
  rcases hpref with ⟨t, rfl⟩
  induction t using List.reverseRecOn with
  | nil => simpa using h₂
  | append_singleton xs x ih =>
      rw [← List.append_assoc] at h₂
      exact ih (G.legalPos_prefix h₂)

/-- A run `r` is legal in `G` iff every finite prefix of `r` is a legal position of `G`. -/
def IsLegalRun (G : ConstGame) (r : Run) : Prop :=
  ∀ n : ℕ, G.legalPos (r.prefixPos n)

/-- `r` is `p`-legal in `G` iff `p` never makes the first illegal move of `r`. -/
def IsPlayerLegal (G : ConstGame) (p : Player) (r : Run) : Prop :=
  ∀ n : ℕ, G.legalPos (r.prefixPos n) →
    ∀ lm : LabMove, r.nth n = some lm → lm.1 = p → G.legalPos (r.prefixPos (n + 1))

theorem isLegalRun_iff (G : ConstGame) (r : Run) :
    G.IsLegalRun r ↔ ∀ n : ℕ, G.legalPos (r.prefixPos n) := by rfl

theorem isPlayerLegal_iff (G : ConstGame) (p : Player) (r : Run) :
    G.IsPlayerLegal p r ↔
      ∀ n : ℕ, G.legalPos (r.prefixPos n) →
        ∀ lm : LabMove, r.nth n = some lm → lm.1 = p → G.legalPos (r.prefixPos (n + 1)) := by rfl

theorem isPlayerLegal_of_isLegalRun {G : ConstGame} {r : Run} (h : G.IsLegalRun r) (p : Player) :
    G.IsPlayerLegal p r :=
  fun n _ _ _ _ ↦ h (n + 1)

theorem isLegalRun_iff_both_playerLegal (G : ConstGame) (r : Run) :
    G.IsLegalRun r ↔ G.IsPlayerLegal .machine r ∧ G.IsPlayerLegal .env r := by
  constructor
  · intro h; exact ⟨isPlayerLegal_of_isLegalRun h .machine, isPlayerLegal_of_isLegalRun h .env⟩
  · rintro ⟨hm, he⟩ n
    induction n with
    | zero => exact G.legalPos_nil
    | succ n ih =>
        cases h : r.nth n with
        | none => rw [r.prefixPos_succ_none h]; exact ih
        | some lm =>
            cases hp : lm.1
            · exact hm n ih lm h hp
            · exact he n ih lm h hp

theorem exists_first_illegal {G : ConstGame} {r : Run} (h : ¬ G.IsLegalRun r) :
    ∃ (n : ℕ) (lm : LabMove),
      G.legalPos (r.prefixPos n) ∧ r.nth n = some lm ∧ ¬ G.legalPos (r.prefixPos (n + 1)) := by
  classical
  have hex : ∃ k, ¬ G.legalPos (r.prefixPos k) := not_forall.mp h
  let k := Nat.find hex
  have hk : ¬ G.legalPos (r.prefixPos k) := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hzero : k = 0 := by omega
    rw [hzero] at hk
    exact hk G.legalPos_nil
  obtain ⟨n, hkn⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hn : G.legalPos (r.prefixPos n) := by
    by_contra hnot; exact Nat.find_min hex (show n < k by omega) hnot
  rw [hkn] at hk
  cases hnth : r.nth n with
  | none => rw [r.prefixPos_succ_none hnth] at hk; exact False.elim (hk hn)
  | some lm => exact ⟨n, lm, hn, hnth, hk⟩

theorem not_isPlayerLegal_of_first_illegal {G : ConstGame} {r : Run} {n : ℕ} {lm : LabMove}
    (hn : G.legalPos (r.prefixPos n)) (hnth : r.nth n = some lm)
    (hbad : ¬ G.legalPos (r.prefixPos (n + 1))) :
    ¬ G.IsPlayerLegal lm.1 r ∧ G.IsPlayerLegal lm.1.neg r := by
  constructor
  · intro hpl; exact hbad (hpl n hn lm hnth rfl)
  · intro m hm lm' hnth' hp
    by_contra hbad'
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hbad' (legalPos_of_prefix (r.prefixPos_prefix_of_le (by omega : m + 1 ≤ n)) hn)
    · rw [hnth] at hnth'; injection hnth' with heq; subst heq
      exact Player.neg_ne_self lm.1 hp.symm
    · exact hbad (legalPos_of_prefix (r.prefixPos_prefix_of_le (by omega : n + 1 ≤ m)) hm)

/-- The winner of run `r` in constant game `G`: `winLegal r` if `r` is legal, otherwise the
opponent of the player who made the first illegal move. -/
noncomputable def winner (G : ConstGame) (r : Run) : Player := by
  classical
  exact if G.IsLegalRun r then G.winLegal r
  else if G.IsPlayerLegal .machine r then .machine else .env

theorem winner_of_isLegalRun {G : ConstGame} {r : Run} (h : G.IsLegalRun r) :
    G.winner r = G.winLegal r := by
  classical simp [winner, h]

theorem winner_eq_iff (G : ConstGame) (r : Run) (p : Player) :
    G.winner r = p ↔
      (G.IsLegalRun r ∧ G.winLegal r = p) ∨ (¬ G.IsLegalRun r ∧ G.IsPlayerLegal p r) := by
  classical
  by_cases hleg : G.IsLegalRun r
  · simp [winner, hleg]
  · obtain ⟨n, lm, hn, hnth, hbad⟩ := exists_first_illegal hleg
    have ⟨hnot, hyes⟩ := not_isPlayerLegal_of_first_illegal hn hnth hbad
    cases p <;> cases hq : lm.1 <;> rw [hq] at hnot hyes <;>
      simp only [Player.neg_machine, Player.neg_env] at hyes <;>
      simp [winner, hleg, hnot, hyes]

theorem isPlayerLegal_of_winner {G : ConstGame} {r : Run} {p : Player} (h : G.winner r = p) :
    G.IsPlayerLegal p r := by
  rcases (winner_eq_iff G r p).mp h with ⟨hleg, _⟩ | ⟨_, hpl⟩
  · exact isPlayerLegal_of_isLegalRun hleg p
  · exact hpl

/-- Negation of a constant game: swaps player roles in positions and outcomes. -/
def neg (G : ConstGame) : ConstGame where
  legalPos pos := G.legalPos (pos.map LabMove.neg)
  legalPos_nil := G.legalPos_nil
  legalPos_prefix h := by
    rw [List.map_append, List.map_singleton] at h
    exact G.legalPos_prefix h
  winLegal r := (G.winLegal r.neg).neg

theorem neg_legalPos_iff (G : ConstGame) (pos : Position) :
    G.neg.legalPos pos ↔ G.legalPos (pos.map LabMove.neg) := by rfl

theorem neg_winLegal (G : ConstGame) (r : Run) :
    G.neg.winLegal r = (G.winLegal r.neg).neg := by rfl

theorem isLegalRun_neg_iff (G : ConstGame) (r : Run) :
    G.neg.IsLegalRun r ↔ G.IsLegalRun r.neg := by
  simp only [isLegalRun_iff, neg, Run.neg_prefixPos]

theorem isPlayerLegal_neg_iff (G : ConstGame) (p : Player) (r : Run) :
    G.neg.IsPlayerLegal p r ↔ G.IsPlayerLegal p.neg r.neg := by
  simp only [isPlayerLegal_iff, neg, Run.neg_prefixPos]
  constructor
  · intro h n hn lm hnth hp
    cases hr : r.nth n with
    | none => simp [hr] at hnth
    | some lm₀ =>
        simp only [Run.neg_nth, hr, Option.map_some, Option.some.injEq] at hnth
        subst hnth
        have hp₀ : lm₀.1 = p := by
          have := congrArg Player.neg hp; simpa using this
        exact h n hn lm₀ hr hp₀
  · intro h n hn lm hnth hp
    exact h n hn lm.neg (by simp [hnth]) (by simp [hp])

@[simp]
theorem winner_neg (G : ConstGame) (r : Run) : G.neg.winner r = (G.winner r.neg).neg := by
  cases h : G.winner r.neg with
  | machine =>
      rw [Player.neg_machine, winner_eq_iff]
      rcases (winner_eq_iff G r.neg .machine).mp h with ⟨hleg, hw⟩ | ⟨hnleg, hpl⟩
      · left; exact ⟨(isLegalRun_neg_iff G r).mpr hleg, by simp [neg, hw]⟩
      · right
        refine ⟨fun h' ↦ hnleg ((isLegalRun_neg_iff G r).mp h'), ?_⟩
        exact (isPlayerLegal_neg_iff G .env r).mpr (by simpa using hpl)
  | env =>
      rw [Player.neg_env, winner_eq_iff]
      rcases (winner_eq_iff G r.neg .env).mp h with ⟨hleg, hw⟩ | ⟨hnleg, hpl⟩
      · left; exact ⟨(isLegalRun_neg_iff G r).mpr hleg, by simp [neg, hw]⟩
      · right
        refine ⟨fun h' ↦ hnleg ((isLegalRun_neg_iff G r).mp h'), ?_⟩
        exact (isPlayerLegal_neg_iff G .machine r).mpr (by simpa using hpl)

end ConstGame

/-- A **static game** in Computability Logic (Japaridze 2003, Definition 4.7): a constant game
whose `p`-legality and `p`-winning are both preserved under `p`-delays. -/
structure StaticGame extends ConstGame where
  /-- Delaying `p` preserves `p`-legality. -/
  static_legal : ∀ (p : Player) (Δ Γ : Run),
    IsDelay p Δ Γ → toConstGame.IsPlayerLegal p Δ → toConstGame.IsPlayerLegal p Γ
  /-- Delaying `p` preserves `p`-winning. -/
  static_win : ∀ (p : Player) (Δ Γ : Run),
    IsDelay p Δ Γ → toConstGame.winner Δ = p → toConstGame.winner Γ = p

namespace StaticGame

/-- Key reusable prefix-delay legality lemma: if `pos₁` is legal in static game `G`, `pos₁` and
`pos₂` have the same `p`-moves, `pos₁`'s `p.neg`-moves are a prefix of `pos₂`'s `p.neg`-moves,
and at every prefix length `n` we have
`(pos₂.take n).countP (·.1 = p) ≤ (pos₁.take n).countP (·.1 = p)`,
then `Run.ofList pos₂` is `p`-legal in `G`. -/
theorem isPlayerLegal_of_prefix_delay (G : StaticGame) (p : Player) {pos₁ pos₂ : Position}
    (hleg₁ : G.legalPos pos₁)
    (hp_eq : pos₁.filter (fun lm ↦ decide (lm.1 = p)) = pos₂.filter (fun lm ↦ decide (lm.1 = p)))
    (hopp_pref : pos₁.filter (fun lm ↦ decide (lm.1 = p.neg)) <+:
      pos₂.filter (fun lm ↦ decide (lm.1 = p.neg)))
    (hcnt : ∀ n : ℕ, (pos₂.take n).countP (fun lm ↦ decide (lm.1 = p)) ≤
                      (pos₁.take n).countP (fun lm ↦ decide (lm.1 = p))) :
    G.IsPlayerLegal p (Run.ofList pos₂) := by
  rcases hopp_pref with ⟨rest, hrest⟩
  have hrest_opp : ∀ lm ∈ rest, lm.1 = p.neg := by
    intro lm hlm
    have hmem : lm ∈ pos₂.filter (fun lm ↦ decide (lm.1 = p.neg)) := by
      rw [← hrest]; exact List.mem_append_right _ hlm
    exact (by simpa [List.mem_filter] using hmem : lm ∈ pos₂ ∧ lm.1 = p.neg).2
  let pos₁' := pos₁ ++ rest
  have hpl₁' : G.IsPlayerLegal p (Run.ofList pos₁') := by
    intro n _ lm hnth hp
    rw [Run.ofList_nth] at hnth
    by_cases hlt : n < pos₁.length
    · rw [Run.ofList_prefixPos]
      have htake : pos₁'.take (n + 1) = pos₁.take (n + 1) := by
        simp [pos₁', List.take_append_of_le_length (by omega : n + 1 ≤ pos₁.length)]
      rw [htake]
      exact G.legalPos_of_prefix (List.take_prefix _ pos₁) hleg₁
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hnth
      have hmem : lm ∈ rest := List.mem_of_getElem? hnth
      exact False.elim (Player.neg_ne_self p ((hrest_opp lm hmem).symm.trans hp))
  have hfilter_eq : ∀ q (l : Position),
      l.filterMap (keepPlayerMove q) = l.filter (fun lm ↦ decide (lm.1 = q)) := by
    intro q l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.filterMap_cons, List.filter_cons, ih]
        by_cases h : x.1 = q <;> simp [keepPlayerMove, h]
  have hrest_no_p : rest.filter (fun lm ↦ decide (lm.1 = p)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro lm hlm
    have hne := hrest_opp lm hlm
    simp [hne, Player.neg_ne_self]
  have hrest_all_opp : rest.filter (fun lm ↦ decide (lm.1 = p.neg)) = rest := by
    rw [List.filter_eq_self]
    intro lm hlm
    simp [hrest_opp lm hlm]
  have hdel : IsDelay p (Run.ofList pos₁') (Run.ofList pos₂) := by
    have hpr_p : (Run.ofList pos₁').playerRun p = (Run.ofList pos₂).playerRun p := by
      rw [Run.playerRun, Run.playerRun, Run.filterMap_ofList, Run.filterMap_ofList,
        hfilter_eq, hfilter_eq]
      congr 1
      simp [pos₁', List.filter_append, hrest_no_p, hp_eq]
    have hpr_opp : (Run.ofList pos₁').playerRun p.neg = (Run.ofList pos₂).playerRun p.neg := by
      rw [Run.playerRun, Run.playerRun, Run.filterMap_ofList, Run.filterMap_ofList,
        hfilter_eq, hfilter_eq]
      congr 1
      simp [pos₁', List.filter_append, hrest_all_opp, hrest]
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · cases p with | machine => exact hpr_p | env => exact hpr_opp
    · cases p with | machine => exact hpr_opp | env => exact hpr_p
    · unfold Run.playerCount
      rw [Run.ofList_prefixPos, Run.ofList_prefixPos]
      have htake_cnt : (pos₁'.take n).countP (fun lm ↦ decide (lm.1 = p)) =
          (pos₁.take n).countP (fun lm ↦ decide (lm.1 = p)) := by
        simp only [pos₁', List.take_append, List.countP_append]
        have h0 : (rest.take (n - pos₁.length)).countP (fun lm ↦ decide (lm.1 = p)) = 0 := by
          rw [List.countP_eq_zero]
          intro lm hlm
          have := hrest_opp lm (List.mem_of_mem_take hlm)
          simp [this, Player.neg_ne_self]
        omega
      rw [htake_cnt]
      exact hcnt n
  exact G.static_legal p _ _ hdel hpl₁'

/-- Negation of a static game. -/
def neg (G : StaticGame) : StaticGame where
  toConstGame := G.toConstGame.neg
  static_legal p Δ Γ hdel hΔ := by
    rw [ConstGame.isPlayerLegal_neg_iff] at hΔ ⊢
    exact G.static_legal p.neg Δ.neg Γ.neg hdel.neg hΔ
  static_win p Δ Γ hdel hΔ := by
    rw [ConstGame.winner_neg] at hΔ ⊢
    have hΔ' : G.winner Δ.neg = p.neg := by
      have := congrArg Player.neg hΔ; simpa using this
    rw [G.static_win p.neg Δ.neg Γ.neg hdel.neg hΔ', Player.neg_neg]

theorem neg_toConstGame (G : StaticGame) : G.neg.toConstGame = G.toConstGame.neg := by rfl

@[simp]
theorem neg_winner (G : StaticGame) (r : Run) : G.neg.winner r = (G.winner r.neg).neg :=
  ConstGame.winner_neg G.toConstGame r

theorem neg_legalPos_iff (G : StaticGame) (pos : Position) :
    G.neg.legalPos pos ↔ G.legalPos (pos.map LabMove.neg) := by rfl

theorem neg_isLegalRun_iff (G : StaticGame) (r : Run) :
    G.neg.IsLegalRun r ↔ G.IsLegalRun r.neg :=
  ConstGame.isLegalRun_neg_iff G.toConstGame r

end StaticGame

end CoL

end Papers.arxiv_1106_2272

end
