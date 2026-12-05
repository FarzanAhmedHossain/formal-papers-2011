module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Dennunzio, Enrico Formenti, Julien
   Provillard, "Non-Uniform Cellular Automata: classes, dynamics, and decidability",
   arXiv:1107.5228 (v1), https://arxiv.org/abs/1107.5228. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1107_5228.RewritingSystem

/-!
# Forbidden Factors, Asymptotic Tail Lemmata, and Sensitivity of the Perturbed `dν-CA`

This module completes the formalization of the second example in Section 6.1
("Perturbing almost equicontinuous CA") of *Non-Uniform Cellular Automata: classes, dynamics, and
decidability* (`arXiv:1107.5228v1`) by Alberto Dennunzio, Enrico Formenti, and Julien Provillard
under standard Lean axioms, establishing forbidden-pair preservation, the
asymptotic `0`-tail and `2`-tail lemmata (`\label{sens1}` and `\label{sens2}`), sensitivity to
initial conditions, and failure of almost equicontinuity for `exSec6_2.globalRule`.

## Main declarations

* **Forbidden-pair invariance**: `exSec6_2_isForbiddenPair`,
  `exSec6_2_isForbiddenPair_def`, and `exSec6_2_interdits`.
* **Canonical right-padded configurations (`u c^∞`)**: `exSec6_2_padRight`,
  `exSec6_2_padRight_def`, `exSec6_2_padRight_of_lt`, `exSec6_2_padRight_of_le`,
  `exSec6_2_padRight_natCast_of_lt`, and `exSec6_2_padRight_natCast_of_le`.
* **Asymptotic `0`-tail and `2`-tail lemmata**:
  `exSec6_2_sens1_rightTail`, `exSec6_2_sens1`, `exSec6_2_sens2_rightTail`, and `exSec6_2_sens2`.
* **Sensitivity and non-almost-equicontinuity**: `exSec6_2_isSensitiveWith` (sensitivity constant
  `1 / 3`), `exSec6_2_isSensitive`, and `exSec6_2_not_isAlmostEquicontinuous`.

## Source correspondence

Corresponds to Section 6.1 ("Perturbing almost equicontinuous CA", lines 1365–1467) of
`latajou.tex` (`arXiv:1107.5228v1`):

* Lemma `\label{interdits}` (lines 1365–1383): `exSec6_2_isForbiddenPair`, `exSec6_2_interdits`.
* Lemma `\label{sens1}` (lines 1385–1433): `exSec6_2_padRight`, `exSec6_2_sens1_rightTail`,
  `exSec6_2_sens1`.
* Lemma `\label{sens2}` (lines 1436–1445): `exSec6_2_sens2_rightTail`, `exSec6_2_sens2`.
* Sensitivity of `exSec6_2` (lines 1446–1467): `exSec6_2_isSensitiveWith`, `exSec6_2_isSensitive`,
  `exSec6_2_not_isAlmostEquicontinuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### Lemma `\ref{interdits}`: right-tail preservation of forbidden two-letter factors -/

section Interdits

/-- Forbidden two-letter factors `01, 12, 20, 22` in `exSec6_2` configurations. -/
def exSec6_2_isForbiddenPair (a b : Fin 3) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 0) || (a == 2 && b == 2)

/-- Definitional expansion of `exSec6_2_isForbiddenPair`. -/
theorem exSec6_2_isForbiddenPair_def (a b : Fin 3) :
    exSec6_2_isForbiddenPair a b =
      ((a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 0) || (a == 2 && b == 2)) :=
  rfl

private lemma exSec6_2_forbiddenPair_step (a b c d : Fin 3)
    (hab : ¬ exSec6_2_isForbiddenPair a b) (hbc : ¬ exSec6_2_isForbiddenPair b c)
    (hcd : ¬ exSec6_2_isForbiddenPair c d) :
    ¬ exSec6_2_isForbiddenPair (exSec6_1_localFn a b c) (exSec6_1_localFn b c d) := by
  revert a b c d hab hbc hcd; decide

/-- Lemma `\ref{interdits}`: if no forbidden factor from `{01, 12, 20, 22}` occurs on `[i, ∞)` in
`x`, then none occurs on `[i + 1, ∞)` in `exSec6_2.globalRule x`. -/
theorem exSec6_2_interdits (x : ℤ → Fin 3) (i : ℕ)
    (hx : ∀ j : ℕ, i ≤ j → ¬ exSec6_2_isForbiddenPair (x j) (x (j + 1))) :
    ∀ j : ℕ, i + 1 ≤ j →
      ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule x j) (exSec6_2.globalRule x (j + 1)) := by
  intro j hj
  have hj0 : (j : ℤ) ≠ 0 := by omega
  have hj1 : (j : ℤ) + 1 ≠ 0 := by omega
  rw [exSec6_2_globalRule_apply x (j : ℤ), exSec6_2_globalRule_apply x ((j : ℤ) + 1),
    ite_eq_right hj0, ite_eq_right hj1,
    show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
    show (j : ℤ) + 1 - 1 = (j : ℤ) by omega,
    show (j : ℤ) + 1 + 1 = ((j + 2 : ℕ) : ℤ) by omega]
  have h1 : ¬ exSec6_2_isForbiddenPair (x ((j - 1 : ℕ) : ℤ)) (x (j : ℤ)) := by
    have h := hx (j - 1) (by omega)
    simpa [show ((j - 1 : ℕ) : ℤ) + 1 = (j : ℤ) by omega] using h
  have h2 : ¬ exSec6_2_isForbiddenPair (x (j : ℤ)) (x ((j : ℤ) + 1)) := hx j (by omega)
  have h3 : ¬ exSec6_2_isForbiddenPair (x ((j : ℤ) + 1)) (x ((j + 2 : ℕ) : ℤ)) := by
    have h := hx (j + 1) (by omega)
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h
  exact exSec6_2_forbiddenPair_step _ _ _ _ h1 h2 h3

end Interdits

/-! ### Canonical right-padded configurations `u c^∞` -/

section PadRight

/-- Canonical configuration extending a finite word `u : List (Fin 3)` placed on `[0, |u|)` by the
constant symbol `c : Fin 3` outside `[0, |u|)`. -/
def exSec6_2_padRight (u : List (Fin 3)) (c : Fin 3) : ℤ → Fin 3 :=
  fun i ↦ if h : 0 ≤ i ∧ i < (u.length : ℤ) then u[i.toNat]'(by omega) else c

/-- Definitional expansion of `exSec6_2_padRight`. -/
theorem exSec6_2_padRight_def (u : List (Fin 3)) (c : Fin 3) :
    exSec6_2_padRight u c =
      fun i ↦ if h : 0 ≤ i ∧ i < (u.length : ℤ) then u[i.toNat]'(by omega) else c := rfl

/-- Evaluation of `exSec6_2_padRight u c` inside `[0, |u|)`. -/
theorem exSec6_2_padRight_of_lt (u : List (Fin 3)) (c : Fin 3) {i : ℤ}
    (hi0 : 0 ≤ i) (hi : i < (u.length : ℤ)) :
    exSec6_2_padRight u c i = u[i.toNat]'(by omega) :=
  dite_eq_left ⟨hi0, hi⟩

/-- Evaluation of `exSec6_2_padRight u c` on `[|u|, ∞)`. -/
theorem exSec6_2_padRight_of_le (u : List (Fin 3)) (c : Fin 3) {i : ℤ}
    (hi : (u.length : ℤ) ≤ i) : exSec6_2_padRight u c i = c :=
  dite_eq_right (by omega)

/-- Evaluation of `exSec6_2_padRight u c` at natural index `j < |u|`. -/
@[simp]
theorem exSec6_2_padRight_natCast_of_lt (u : List (Fin 3)) (c : Fin 3) {j : ℕ}
    (hj : j < u.length) : exSec6_2_padRight u c (j : ℤ) = u[j] := by
  rw [exSec6_2_padRight_of_lt u c (Int.natCast_nonneg j) (Int.ofNat_lt.mpr hj)]
  simp

/-- Evaluation of `exSec6_2_padRight u c` at natural index `|u| ≤ j`. -/
@[simp]
theorem exSec6_2_padRight_natCast_of_le (u : List (Fin 3)) (c : Fin 3) {j : ℕ}
    (hj : u.length ≤ j) : exSec6_2_padRight u c (j : ℤ) = c :=
  exSec6_2_padRight_of_le u c (Int.ofNat_le.mpr hj)

end PadRight

/-! ### Lemma `\ref{sens1}`: asymptotic `0`-tail stabilization at site `1` -/

section Sens1

private lemma exSec6_2_globalRule_two_step {y : ℤ → Fin 3} {L : ℕ} {a b : Fin 3}
    (ha : y ((L : ℤ) + 1) = a) (hb : y ((L : ℤ) + 2) = b) :
    exSec6_2.globalRule y ((L : ℤ) + 2) = exSec6_1_localFn a b (y ((L : ℤ) + 3)) := by
  rw [show (L : ℤ) + 2 = ((L + 1 : ℕ) : ℤ) + 1 by push_cast; omega,
    exSec6_2_globalRule_pos_apply]
  push_cast
  rw [show (L : ℤ) + 1 + 1 = (L : ℤ) + 2 by omega,
    show (L : ℤ) + 1 + 2 = (L : ℤ) + 3 by omega, ha, hb]

private def fin2ToFin3 (b : Fin 2) : Fin 3 := ⟨b.1, by omega⟩

@[simp] private lemma fin2ToFin3_zero : fin2ToFin3 0 = 0 := rfl
@[simp] private lemma fin2ToFin3_one : fin2ToFin3 1 = 1 := rfl

private def exSec6_2_simStep : List (Fin 3) × Fin 2 × ℕ → List (Fin 3) × Fin 2 × ℕ
  | (w, b, k) =>
    match exSec6_2_splitLast w with
    | none => ([], 1, k + 1)
    | some (u, a) =>
      match b, a with
      | 0, 0 => (u, 0, k)
      | 0, 1 => (u, 1, k)
      | 0, 2 => (exSec6_2_wordStep (u ++ [2]), 0, k + 1)
      | 1, 0 => (exSec6_2_wordStep u, 1, k + 1)
      | 1, 1 => (u, 1, k)
      | 1, 2 => (wordRule 1 exSec6_1_rule.rule ([1] ++ u ++ [2]), 0, k + 1)

private lemma exSec6_2_simStep_fst_snd (n : ℕ) (w : List (Fin 3)) (b : Fin 2) (k : ℕ) :
    ((exSec6_2_simStep^[n] (w, b, k)).1, (exSec6_2_simStep^[n] (w, b, k)).2.1) =
      exSec6_2_rewriteStep^[n] (w, b) := by
  induction n generalizing w b k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases hs : exSec6_2_splitLast w with
    | none =>
      obtain rfl := exSec6_2_splitLast_eq_none hs
      simpa [exSec6_2_simStep] using ih [] 1 (k + 1)
    | some ua =>
      obtain ⟨u, a⟩ := ua; obtain rfl := exSec6_2_splitLast_eq_some hs
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        simpa [exSec6_2_simStep] using ih _ _ _

private def SimInv (x : ℤ → Fin 3) (s : List (Fin 3) × Fin 2 × ℕ) : Prop :=
  let y := exSec6_2.globalRule^[1 + s.2.2] x
  (∀ m : ℕ, (hm : m < s.1.length) → y ((m : ℤ) + 1) = s.1[m]) ∧
  y ((s.1.length : ℤ) + 1) = fin2ToFin3 s.2.1 ∧
  (∀ j : ℕ, s.1.length + 1 ≤ j → ¬ exSec6_2_isForbiddenPair (y (j : ℤ)) (y ((j : ℤ) + 1)))

private lemma simInv_wordRule_wrap {y : ℤ → Fin 3} (hy0 : y 0 = 1)
    (w : List (Fin 3)) (c : Fin 3)
    (hpref : ∀ m : ℕ, (hm : m < w.length) → y ((m : ℤ) + 1) = w[m])
    (hc : y ((w.length : ℤ) + 1) = c) (m : ℕ) (hm : m < w.length) :
    exSec6_2.globalRule y ((m : ℤ) + 1) =
      (wordRule 1 exSec6_1_rule.rule (1 :: (w ++ [c])))[m]'(by simp [hm]) := by
  rw [wordRule_one_wrap_getElem w c m hm, exSec6_2_globalRule_pos_apply,
    show (m : ℤ) + 2 = (((m + 1 : ℕ) : ℤ) + 1) by push_cast; omega]
  congr 1
  · cases m with
    | zero => exact hy0
    | succ m' => have h := hpref m' (by omega); simpa using h
  · exact hpref m hm
  · split_ifs with h2
    · simpa using hpref (m + 1) h2
    · have hcast : (((m + 1 : ℕ) : ℤ) + 1) = (w.length : ℤ) + 1 := by omega
      rw [hcast]; exact hc

private lemma simInv_tail_join {y : ℤ → Fin 3} {L : ℕ}
    (hy_L1 : ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y ((L : ℤ) + 1))
      (exSec6_2.globalRule y ((L : ℤ) + 2)))
    (hy_L2 : ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y ((L : ℤ) + 2))
      (exSec6_2.globalRule y ((L : ℤ) + 3)))
    (hinter : ∀ j : ℕ, L + 3 ≤ j →
      ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y (j : ℤ))
        (exSec6_2.globalRule y ((j : ℤ) + 1))) :
    ∀ j : ℕ, L + 1 ≤ j →
      ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y (j : ℤ))
        (exSec6_2.globalRule y ((j : ℤ) + 1)) := by
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | hj1
  · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hy_L1
  · rcases eq_or_lt_of_le (by omega : L + 2 ≤ j) with rfl | hj2
    · simpa [Nat.cast_add, Nat.cast_ofNat, add_assoc] using hy_L2
    · exact hinter j hj2

private lemma simInv_forb_step_at {y : ℤ → Fin 3} {L : ℕ} {val b0 : Fin 3}
    (hval : exSec6_2.globalRule y ((L : ℤ) + 2) = val) (hb0 : y ((L : ℤ) + 2) = b0)
    (hf1 : ¬ exSec6_2_isForbiddenPair b0 (y ((L : ℤ) + 3)))
    (hf2 : ¬ exSec6_2_isForbiddenPair (y ((L : ℤ) + 3)) (y ((L : ℤ) + 4)))
    (hstep : ∀ c d : Fin 3, ¬ exSec6_2_isForbiddenPair b0 c →
      ¬ exSec6_2_isForbiddenPair c d →
      ¬ exSec6_2_isForbiddenPair val (exSec6_1_localFn b0 c d)) :
    ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y ((L : ℤ) + 2))
      (exSec6_2.globalRule y ((L : ℤ) + 3)) := by
  rw [hval, show (L : ℤ) + 3 = ((L + 2 : ℕ) : ℤ) + 1 by push_cast; omega,
    exSec6_2_globalRule_pos_apply]
  push_cast
  rw [show (L : ℤ) + 2 + 1 = (L : ℤ) + 3 by omega,
    show (L : ℤ) + 2 + 2 = (L : ℤ) + 4 by omega, hb0]
  exact hstep _ _ hf1 hf2

private lemma simInv_drop_last (x : ℤ → Fin 3) (u : List (Fin 3)) (k : ℕ)
    {a b0 : Fin 3} {b' : Fin 2} (hb' : fin2ToFin3 b' = a)
    (hab : ¬ exSec6_2_isForbiddenPair a b0)
    (hpref_u : ∀ m : ℕ, (hm : m < u.length) →
      (exSec6_2.globalRule^[1 + k] x) ((m : ℤ) + 1) = u[m])
    (ha_val : (exSec6_2.globalRule^[1 + k] x) ((u.length : ℤ) + 1) = a)
    (hb_val : (exSec6_2.globalRule^[1 + k] x) ((u.length : ℤ) + 2) = b0)
    (hforb_u : ∀ j : ℕ, u.length + 2 ≤ j →
      ¬ exSec6_2_isForbiddenPair ((exSec6_2.globalRule^[1 + k] x) (j : ℤ))
        ((exSec6_2.globalRule^[1 + k] x) ((j : ℤ) + 1))) :
    SimInv x (u, b', k) := by
  refine ⟨hpref_u, by rw [hb', ha_val], fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le hj with rfl | hjgt
  · simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, ha_val, hb_val]
    exact hab
  · exact hforb_u j hjgt

private lemma localFn_two_zero_of_not_forb {c : Fin 3} (hc : ¬ exSec6_2_isForbiddenPair 0 c) :
    exSec6_1_localFn 2 0 c = 0 := by revert c hc; decide

private lemma localFn_zero_one_of_not_forb {c : Fin 3} (hc : ¬ exSec6_2_isForbiddenPair 1 c) :
    exSec6_1_localFn 0 1 c = 1 := by revert c hc; decide

private lemma simInv_step (x : ℤ → Fin 3) (s : List (Fin 3) × Fin 2 × ℕ)
    (hs : SimInv x s) : SimInv x (exSec6_2_simStep s) := by
  rcases s with ⟨w, b, k⟩
  obtain ⟨hpref, hmid, hforb⟩ := hs
  dsimp only at hpref hmid hforb
  set y := exSec6_2.globalRule^[1 + k] x
  have hy0 : y 0 = 1 := by
    have h1k : 1 + k = k + 1 := by omega
    dsimp only [y]; rw [h1k, Function.iterate_succ_apply', exSec6_2_globalRule_apply]; rfl
  cases hsplit : exSec6_2_splitLast w with
  | none =>
    obtain rfl := exSec6_2_splitLast_eq_none hsplit
    dsimp only [exSec6_2_simStep, SimInv]; rw [exSec6_2_splitLast_nil]
    have h1k : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [h1k, Function.iterate_succ_apply']
    have hy1 : y 1 = fin2ToFin3 b := by simpa using hmid
    have hforb0 : ∀ j : ℕ, 0 ≤ j → ¬ exSec6_2_isForbiddenPair (y j) (y ((j : ℤ) + 1)) := by
      intro j _
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [Nat.cast_zero, zero_add, hy0, hy1]
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
      · exact hforb j (by simp; omega)
    have hinter := exSec6_2_interdits y 0 hforb0
    refine ⟨fun m hm ↦ by simp at hm, ?_, fun j hj ↦ hinter j (by simpa using hj)⟩
    rw [List.length_nil, Nat.cast_zero, zero_add, fin2ToFin3_one,
      exSec6_2_globalRule_apply _ 1, ite_eq_right (by decide)]
    have hy2_nf : ¬ exSec6_2_isForbiddenPair (y 1) (y 2) := by simpa using hforb 1 (by simp)
    dsimp only [y] at hy0 hy1 hy2_nf ⊢
    rw [show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl, hy0, hy1]
    rw [hy1] at hy2_nf
    rcases (by omega : (exSec6_2.globalRule^[1 + k] x) 2 = 0 ∨
        (exSec6_2.globalRule^[1 + k] x) 2 = 1 ∨
        (exSec6_2.globalRule^[1 + k] x) 2 = 2) with h2 | h2 | h2 <;>
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      simp_all [exSec6_1_localFn_def, exSec6_2_isForbiddenPair]
  | some ua =>
    obtain ⟨u, a⟩ := ua; obtain rfl := exSec6_2_splitLast_eq_some hsplit
    have hpref_u : ∀ m : ℕ, (hm : m < u.length) → y ((m : ℤ) + 1) = u[m] := fun m hm ↦ by
      have h := hpref m (by simp; omega); simpa [List.getElem_append_left hm] using h
    have ha_val : y ((u.length : ℤ) + 1) = a := by
      have h := hpref u.length (by simp); simpa using h
    have hb_val : y ((u.length : ℤ) + 2) = fin2ToFin3 b := by
      have h := hmid
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h
      simpa [add_assoc] using h
    have hforb_u : ∀ j : ℕ, u.length + 2 ≤ j →
        ¬ exSec6_2_isForbiddenPair (y (j : ℤ)) (y ((j : ℤ) + 1)) :=
      fun j hj ↦ hforb j (by simp [hj])
    have hf1 : ¬ exSec6_2_isForbiddenPair (y ((u.length : ℤ) + 2)) (y ((u.length : ℤ) + 3)) := by
      have h := hforb_u (u.length + 2) le_rfl
      simpa [Nat.cast_add, Nat.cast_ofNat, add_assoc] using h
    have hf2 : ¬ exSec6_2_isForbiddenPair (y ((u.length : ℤ) + 3)) (y ((u.length : ℤ) + 4)) := by
      have h := hforb_u (u.length + 3) (by omega)
      simpa [Nat.cast_add, Nat.cast_ofNat, add_assoc] using h
    have h1k : 1 + (k + 1) = (1 + k) + 1 := by omega
    dsimp only [exSec6_2_simStep]; rw [exSec6_2_splitLast_append_singleton]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact simInv_drop_last x u k rfl (by decide) hpref_u ha_val hb_val hforb_u
    · exact simInv_drop_last x u k rfl (by decide) hpref_u ha_val hb_val hforb_u
    · dsimp only [SimInv]; rw [h1k, Function.iterate_succ_apply']
      have hinter := exSec6_2_interdits y (u.length + 2) hforb_u
      have hy_mid0 : exSec6_2.globalRule y ((u.length : ℤ) + 2) = 0 := by
        rw [exSec6_2_globalRule_two_step ha_val hb_val]
        exact localFn_two_zero_of_not_forb (by simpa [hb_val] using hf1)
      have hlen_w : (exSec6_2_wordStep (u ++ [2])).length = u.length + 1 := by simp
      refine ⟨fun m hm ↦ simInv_wordRule_wrap hy0 (u ++ [2]) 0 hpref
        (by simpa [add_assoc] using hb_val) m (by simpa using hm), ?_, fun j hj ↦ ?_⟩
      · rw [hlen_w, fin2ToFin3_zero]; simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hy_mid0
      · rw [hlen_w] at hj
        rcases eq_or_lt_of_le hj with rfl | hjgt
        · simp only [Nat.cast_add]
          change ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule y ((u.length : ℤ) + 2))
            (exSec6_2.globalRule y ((u.length : ℤ) + 3))
          rw [hb_val] at hf1
          exact simInv_forb_step_at hy_mid0 hb_val hf1 hf2 (fun c d h1 h2 ↦ by
            revert c d h1 h2; decide)
        · exact hinter j hjgt
    · dsimp only [SimInv]; rw [h1k, Function.iterate_succ_apply']
      have hinter := exSec6_2_interdits y (u.length + 2) hforb_u
      have hy_mid1 : exSec6_2.globalRule y ((u.length : ℤ) + 1) = 1 := by
        rw [exSec6_2_globalRule_pos_apply, ha_val, hb_val]; simp [exSec6_1_localFn_def]
      have hy_mid2 : exSec6_2.globalRule y ((u.length : ℤ) + 2) = 1 := by
        rw [exSec6_2_globalRule_two_step ha_val hb_val]
        exact localFn_zero_one_of_not_forb (by simpa [hb_val] using hf1)
      refine ⟨fun m hm ↦ simInv_wordRule_wrap hy0 u 0 hpref_u ha_val m (by simpa using hm),
        by simpa using hy_mid1,
        fun j hj ↦ simInv_tail_join (L := u.length) ?_ ?_ hinter j (by simpa using hj)⟩
      · rw [hy_mid1, hy_mid2]; decide
      · rw [hb_val] at hf1
        exact simInv_forb_step_at hy_mid2 hb_val hf1 hf2 (fun c d h1 h2 ↦ by
          revert c d h1 h2; decide)
    · exact simInv_drop_last x u k rfl (by decide) hpref_u ha_val hb_val hforb_u
    · dsimp only [SimInv]; rw [h1k, Function.iterate_succ_apply']
      have hinter := exSec6_2_interdits y (u.length + 2) hforb_u
      have hy_mid1 : exSec6_2.globalRule y ((u.length : ℤ) + 1) = 0 := by
        rw [exSec6_2_globalRule_pos_apply, ha_val, hb_val]; simp [exSec6_1_localFn_def]
      have hy_mid2 : exSec6_2.globalRule y ((u.length : ℤ) + 2) = 2 := by
        rw [exSec6_2_globalRule_two_step ha_val hb_val]; simp [exSec6_1_localFn_def]
      have hlen_w : (wordRule 1 exSec6_1_rule.rule ([1] ++ u ++ [2])).length = u.length :=
        wordRule_one_wrap_length u 2
      refine ⟨fun m hm ↦ simInv_wordRule_wrap hy0 u 2 hpref_u ha_val m
          (by rw [hlen_w] at hm; exact hm),
        by rw [hlen_w, fin2ToFin3_zero]; exact hy_mid1,
        fun j hj ↦ simInv_tail_join (L := u.length) ?_ ?_ hinter j
          (by rw [hlen_w] at hj; exact hj)⟩
      · rw [hy_mid1, hy_mid2]; decide
      · rw [hb_val] at hf1
        exact simInv_forb_step_at hy_mid2 hb_val hf1 hf2 (fun c d h1 h2 ↦ by
          revert c d h1 h2; decide)

private lemma exSec6_2_sens1_of_stepOne (u₀ : List (Fin 3)) (x : ℤ → Fin 3)
    (hpref : ∀ m : ℕ, (hm : m < u₀.length) → exSec6_2.globalRule x ((m : ℤ) + 1) = u₀[m])
    (htail : ∀ j : ℕ, u₀.length + 1 ≤ j → exSec6_2.globalRule x (j : ℤ) = 0) :
    ∃ n₀ : ℕ, ∀ n > n₀, exSec6_2.globalRule^[n] x 1 = 1 := by
  have hinit : SimInv x (u₀, 0, 0) := by
    refine ⟨hpref, ?_, fun j hj ↦ ?_⟩
    · simpa using htail (u₀.length + 1) le_rfl
    · dsimp only at hj
      change ¬ exSec6_2_isForbiddenPair (exSec6_2.globalRule x (j : ℤ))
        (exSec6_2.globalRule x ((j : ℤ) + 1))
      rw [htail j hj]
      have hj1 : exSec6_2.globalRule x ((j : ℤ) + 1) = 0 := by
        have h := htail (j + 1) (by omega)
        have hcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
        rwa [hcast] at h
      rw [hj1]; decide
  have hinv : ∀ n : ℕ, SimInv x (exSec6_2_simStep^[n] (u₀, 0, 0)) := fun n ↦ by
    induction n with
    | zero => exact hinit
    | succ n ih => rw [Function.iterate_succ_apply']; exact simInv_step x _ ih
  obtain ⟨m, hm⟩ := exSec6_2_rewriting (u₀, 0)
  have hm_pair := hm m le_rfl
  rw [← exSec6_2_simStep_fst_snd] at hm_pair
  set sm := exSec6_2_simStep^[m] (u₀, 0, 0)
  have hsm1 : sm.1 = [] := congrArg Prod.fst hm_pair
  have hsm2 : sm.2.1 = 1 := congrArg Prod.snd hm_pair
  have hsm_eq : sm = ([], 1, sm.2.2) := Prod.ext hsm1 (Prod.ext hsm2 rfl)
  refine ⟨sm.2.2, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  have hr_step : exSec6_2_simStep^[r] ([], 1, sm.2.2) = ([], 1, sm.2.2 + r) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih]; simp [exSec6_2_simStep, add_assoc]
  have hinv_r := hinv (m + r)
  have hsm_r : exSec6_2_simStep^[m + r] (u₀, 0, 0) = ([], 1, sm.2.2 + r) := by
    rw [add_comm m r, Function.iterate_add_apply]
    change exSec6_2_simStep^[r] sm = _; rw [hsm_eq, hr_step]
  rw [hsm_r] at hinv_r
  obtain ⟨_, h1, _⟩ := hinv_r
  simp only [List.length_nil, Nat.cast_zero, zero_add, fin2ToFin3_one] at h1
  rwa [show sm.2.2 + 1 + r = 1 + (sm.2.2 + r) by omega]

/-- Right-tail version of Lemma `\ref{sens1}`: any configuration `x : ℤ → Fin 3` equal to `0` on
`[M, ∞)` eventually stabilizes at value `1` at site `1` under `exSec6_2.globalRule`. -/
theorem exSec6_2_sens1_rightTail (M : ℕ) (x : ℤ → Fin 3)
    (htail : ∀ j : ℕ, M ≤ j → x j = 0) :
    ∃ n₀ : ℕ, ∀ n > n₀, exSec6_2.globalRule^[n] x 1 = 1 := by
  let u₀ : List (Fin 3) := List.ofFn fun m : Fin M ↦ exSec6_2.globalRule x ((m.1 : ℤ) + 1)
  refine exSec6_2_sens1_of_stepOne u₀ x (fun m hm ↦ ?_) fun j hj ↦ ?_
  · dsimp only [u₀]; rw [List.getElem_ofFn]
  · have hjM : M + 1 ≤ j := by simpa [u₀] using hj
    rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
      show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega,
      htail (j - 1) (by omega), htail j (by omega), htail (j + 1) (by omega)]
    decide

/-- Lemma `\ref{sens1}`: for every finite word `u : List (Fin 3)`, `H^n(u 0^∞)_1 = 1` for all
sufficiently large `n`. -/
theorem exSec6_2_sens1 (u : List (Fin 3)) :
    ∃ n₀ : ℕ, ∀ n > n₀, exSec6_2.globalRule^[n] (exSec6_2_padRight u 0) 1 = 1 :=
  exSec6_2_sens1_rightTail u.length (exSec6_2_padRight u 0)
    fun _ hj ↦ exSec6_2_padRight_natCast_of_le u 0 hj

end Sens1

/-! ### Lemma `\ref{sens2}` and sensitivity of `exSec6_2` -/

section Sens2AndSensitivity

private def IsPivotPair (z : ℤ → Fin 3) (a b : ℕ) : Prop :=
  a < b ∧ z a = 1 ∧ (∀ j : ℕ, a < j → j < b → z j = 0) ∧ z b = 2 ∧
    (∀ j : ℕ, b < j → z j ≠ 1)

private lemma exists_isPivotPair (z : ℤ → Fin 3) (hz0 : z 0 = 1)
    (hzB : ∃ B : ℕ, ∀ j : ℕ, B ≤ j → z j = 2) :
    ∃ a b : ℕ, IsPivotPair z a b := by
  obtain ⟨B, hB⟩ := hzB
  let ones := (Finset.range (B + 1)).filter (fun i : ℕ ↦ z (i : ℤ) = 1)
  have hones : ones.Nonempty := ⟨0, by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hz0⟩⟩
  let a := ones.max' hones
  have ha_mem := Finset.mem_filter.mp (Finset.max'_mem ones hones)
  have ha_lt : a < B + 1 := Finset.mem_range.mp ha_mem.1
  have ha1 : z a = 1 := ha_mem.2
  have ha_gt : ∀ j : ℕ, a < j → z j ≠ 1 := fun j haj ↦ by
    by_cases hjB : j ≤ B
    · intro h1
      have hle := Finset.le_max' ones j (by
        rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h1⟩)
      omega
    · rw [hB j (by omega)]; decide
  have haB : a < B := by
    by_contra hge
    have hzB1 : z B = 1 := (show a = B by omega) ▸ ha1
    rw [hB B le_rfl] at hzB1; exact absurd hzB1 (by decide)
  let twos := (Finset.range (B + 1)).filter (fun i : ℕ ↦ a < i ∧ z (i : ℤ) = 2)
  have htwos : twos.Nonempty := ⟨B, by
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, haB, hB B le_rfl⟩⟩
  let b := twos.min' htwos
  have hb_mem := Finset.mem_filter.mp (Finset.min'_mem twos htwos)
  have hb_lt : b < B + 1 := Finset.mem_range.mp hb_mem.1
  obtain ⟨hab, hb2⟩ := hb_mem.2
  refine ⟨a, b, hab, ha1, fun j haj hjb ↦ ?_, hb2, fun j hbj ↦ ha_gt j (by omega)⟩
  have hj_ne1 : z j ≠ 1 := ha_gt j haj
  have hj_ne2 : z j ≠ 2 := fun hj2 ↦ by
    have hle := Finset.min'_le twos j (by
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, haj, hj2⟩)
    omega
  generalize z j = v at hj_ne1 hj_ne2 ⊢; revert v hj_ne1 hj_ne2; decide

private lemma isPivotPair_right_le {w : ℤ → Fin 3} {a a' b' : ℕ}
    (hp : IsPivotPair w a' b') (hwa : w a = 2) (hwgt : ∀ j : ℕ, a < j → w j ≠ 1) :
    b' ≤ a := by
  obtain ⟨ha'b', ha'1, hzero, _, _⟩ := hp
  by_contra hlt
  have ha'a : a' ≤ a := by by_contra haa'; exact hwgt a' (by omega) ha'1
  have ha'a_lt : a' < a := by
    rcases eq_or_lt_of_le ha'a with rfl | h
    · rw [ha'1] at hwa; exact absurd hwa (by decide)
    · exact h
  rw [hzero a ha'a_lt (by omega)] at hwa; exact absurd hwa (by decide)

private lemma exSec6_2_step_eventually_two {z : ℤ → Fin 3}
    (hzB : ∃ B : ℕ, ∀ j : ℕ, B ≤ j → z j = 2) :
    ∃ B' : ℕ, ∀ j : ℕ, B' ≤ j → exSec6_2.globalRule z j = 2 := by
  obtain ⟨B, hB⟩ := hzB
  refine ⟨B + 1, fun j hj ↦ ?_⟩
  rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
    show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
    show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega,
    hB (j - 1) (by omega), hB j (by omega), hB (j + 1) (by omega)]
  decide

private lemma exSec6_2_iterate_eventually_two (t : ℕ) (z : ℤ → Fin 3)
    (hzB : ∃ B : ℕ, ∀ j : ℕ, B ≤ j → z j = 2) :
    ∃ B' : ℕ, ∀ j : ℕ, B' ≤ j → (exSec6_2.globalRule^[t] z) j = 2 := by
  induction t with
  | zero => exact hzB
  | succ t iht => rw [Function.iterate_succ_apply']; exact exSec6_2_step_eventually_two iht

private lemma sens2_descend_b :
    ∀ (d : ℕ) (z : ℤ → Fin 3) (a b : ℕ),
      z 0 = 1 → (∃ B : ℕ, ∀ j : ℕ, B ≤ j → z j = 2) →
      IsPivotPair z a b → 1 < b → b - a ≤ d →
      ∃ k : ℕ, 0 < k ∧ ∃ a' b' : ℕ, IsPivotPair (exSec6_2.globalRule^[k] z) a' b' ∧ b' < b := by
  intro d
  induction d with
  | zero => intro z a b _ _ hp _ hd; obtain ⟨hab, _⟩ := hp; omega
  | succ d ih =>
    intro z a b hz0 hzB hp hb1 hd
    obtain ⟨hab, ha1, hzero, hb2, hbgt⟩ := hp
    have hzB1 := exSec6_2_step_eventually_two hzB
    have hHz0 : exSec6_2.globalRule z 0 = 1 := by rw [exSec6_2_globalRule_apply]; rfl
    have hHz_tail : ∀ j : ℕ, b < j → exSec6_2.globalRule z j ≠ 1 := by
      intro j hbj
      rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
        show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
        show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]
      have h1 : z ((j - 1 : ℕ) : ℤ) ≠ 1 := by
        rcases eq_or_lt_of_le (by omega : b ≤ j - 1) with h | h
        · rw [← h, hb2]; decide
        · exact hbgt (j - 1) h
      exact exSec6_1_localFn_ne_one_of_ne_one h1 (hbgt j hbj) (hbgt (j + 1) (by omega))
    rcases eq_or_lt_of_le (by omega : a + 1 ≤ b) with hab_eq | hab1
    · obtain ⟨a', b', hp'⟩ := exists_isPivotPair (exSec6_2.globalRule z) hHz0 hzB1
      have ha_pos : 0 < a := by omega
      have hb2' : z ((a : ℤ) + 1) = 2 := by
        have hcast : ((a : ℤ) + 1) = (b : ℤ) := by omega
        rw [hcast, hb2]
      have hHza : exSec6_2.globalRule z a = 2 := by
        rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
          show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, ha1, hb2']
        simp [exSec6_1_localFn_def]
      have hHz_ap1 : exSec6_2.globalRule z ((a : ℤ) + 1) = 0 := by
        rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
          show (a : ℤ) + 1 - 1 = (a : ℤ) by omega, ha1, hb2']
        simp [exSec6_1_localFn_def]
      have hHz_agt : ∀ j : ℕ, a < j → exSec6_2.globalRule z j ≠ 1 := fun j haj ↦ by
        rcases eq_or_lt_of_le (by omega : a + 1 ≤ j) with rfl | hgt
        · push_cast; rw [hHz_ap1]; decide
        · exact hHz_tail j (by omega)
      have hb'le := isPivotPair_right_le hp' hHza hHz_agt
      exact ⟨1, Nat.one_pos, a', b', hp', by omega⟩
    · have hp1 : IsPivotPair (exSec6_2.globalRule z) (a + 1) b := by
        refine ⟨hab1, ?_, fun j haj hjb ↦ ?_, ?_, hHz_tail⟩
        · push_cast
          rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
            show (a : ℤ) + 1 - 1 = (a : ℤ) by omega,
            show (a : ℤ) + 1 + 1 = ((a + 2 : ℕ) : ℤ) by omega, ha1]
          have ha1_z : z ((a : ℤ) + 1) = 0 := by
            simpa [Nat.cast_add, Nat.cast_one] using hzero (a + 1) (by omega) hab1
          rw [ha1_z]; simp [exSec6_1_localFn_def]
        · rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
            show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega,
            show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega,
            hzero (j - 1) (by omega) (by omega), hzero j (by omega) hjb]
          have hj1_ne : z ((j + 1 : ℕ) : ℤ) ≠ 1 := by
            rcases eq_or_lt_of_le (by omega : j + 1 ≤ b) with h | h
            · rw [h, hb2]; decide
            · rw [hzero (j + 1) (by omega) h]; decide
          exact exSec6_1_localFn_ne_one_eq_mid (by decide) (by decide) hj1_ne
        · rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
            show (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ) by omega,
            show (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) by omega,
            hzero (b - 1) (by omega) (by omega), hb2]
          exact exSec6_1_localFn_ne_one_eq_mid (by decide) (by decide) (hbgt (b + 1) (by omega))
      obtain ⟨k, hkpos, a', b', hp', hb'lt⟩ :=
        ih (exSec6_2.globalRule z) (a + 1) b hHz0 hzB1 hp1 hb1 (by omega)
      refine ⟨k + 1, by omega, a', b', ?_, hb'lt⟩
      rw [Function.iterate_succ_apply]; exact hp'

private lemma sens2_reach_one :
    ∀ (b : ℕ) (z : ℤ → Fin 3) (a : ℕ),
      z 0 = 1 → (∃ B : ℕ, ∀ j : ℕ, B ≤ j → z j = 2) →
      IsPivotPair z a b → ∃ k : ℕ, (exSec6_2.globalRule^[k] z) 1 = 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro z a hz0 hzB hp
    have hab : a < b := hp.1
    have hb2 : z b = 2 := hp.2.2.2.1
    rcases eq_or_lt_of_le (by omega : 1 ≤ b) with hb_eq | hb1
    · exact ⟨0, by simpa [← hb_eq] using hb2⟩
    · obtain ⟨k₁, hk₁_pos, a₁, b₁, hp₁, hb₁lt⟩ :=
        sens2_descend_b (b - a) z a b hz0 hzB hp hb1 le_rfl
      have hk₁_0 : (exSec6_2.globalRule^[k₁] z) 0 = 1 := by
        obtain ⟨k', rfl⟩ : ∃ k', k₁ = k' + 1 := ⟨k₁ - 1, by omega⟩
        rw [Function.iterate_succ_apply', exSec6_2_globalRule_apply]; rfl
      have hk₁_B := exSec6_2_iterate_eventually_two k₁ z hzB
      obtain ⟨k₂, hk₂⟩ := ih b₁ hb₁lt (exSec6_2.globalRule^[k₁] z) a₁ hk₁_0 hk₁_B hp₁
      refine ⟨k₁ + k₂, ?_⟩
      rw [add_comm k₁ k₂, Function.iterate_add_apply]; exact hk₂

/-- Right-tail version of Lemma `\ref{sens2}`: for any configuration `x : ℤ → Fin 3` equal to `2`
on `[M, ∞)` and any `n : ℕ`, there exists `m > n` such that `exSec6_2.globalRule^[m] x 1 = 2`. -/
theorem exSec6_2_sens2_rightTail (M : ℕ) (x : ℤ → Fin 3)
    (htail : ∀ j : ℕ, M ≤ j → x j = 2) (n : ℕ) :
    ∃ m > n, exSec6_2.globalRule^[m] x 1 = 2 := by
  let z := exSec6_2.globalRule^[n + 1] x
  have hz0 : z 0 = 1 := by
    dsimp only [z]; rw [Function.iterate_succ_apply', exSec6_2_globalRule_apply]; rfl
  have hzB := exSec6_2_iterate_eventually_two (n + 1) x ⟨M, htail⟩
  obtain ⟨a, b, hp⟩ := exists_isPivotPair z hz0 hzB
  obtain ⟨k, hk⟩ := sens2_reach_one b z a hz0 hzB hp
  refine ⟨n + 1 + k, by omega, ?_⟩
  rw [add_comm (n + 1) k, Function.iterate_add_apply]; exact hk

/-- Lemma `\ref{sens2}`: for every finite word `u : List (Fin 3)` and every `n : ℕ`, there exists
`m > n` such that `H^m(u 2^∞)_1 = 2`. -/
theorem exSec6_2_sens2 (u : List (Fin 3)) (n : ℕ) :
    ∃ m > n, exSec6_2.globalRule^[m] (exSec6_2_padRight u 2) 1 = 2 :=
  exSec6_2_sens2_rightTail u.length (exSec6_2_padRight u 2)
    (fun _ hj ↦ exSec6_2_padRight_natCast_of_le u 2 hj) n

/-- `exSec6_2.globalRule` is sensitive to initial conditions with sensitivity constant `1 / 3`. -/
theorem exSec6_2_isSensitiveWith :
    let _ := cantorMetricSpace (Fin 3)
    Dynamics.IsSensitiveWith exSec6_2.globalRule (1 / 3) := by
  let _ := cantorMetricSpace (Fin 3)
  refine ⟨by norm_num, fun x δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  let y₀ : ℤ → Fin 3 := fun i ↦ if |i| ≤ (N : ℤ) then x i else 0
  let y₂ : ℤ → Fin 3 := fun i ↦ if |i| ≤ (N : ℤ) then x i else 2
  have hy₀_dist : dist y₀ x < δ := by
    rw [cantorMetricSpace_dist]
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hN; simp [y₀, hi]
  have hy₂_dist : dist y₂ x < δ := by
    rw [cantorMetricSpace_dist]
    refine (cantorDist_lt_pow_half_iff.mpr fun i hi ↦ ?_).trans hN; simp [y₂, hi]
  have hy₀_tail : ∀ j : ℕ, N + 1 ≤ j → y₀ j = 0 := fun j hj ↦
    ite_eq_right (by rw [abs_of_nonneg (Int.natCast_nonneg j)]; omega)
  have hy₂_tail : ∀ j : ℕ, N + 1 ≤ j → y₂ j = 2 := fun j hj ↦
    ite_eq_right (by rw [abs_of_nonneg (Int.natCast_nonneg j)]; omega)
  obtain ⟨n₀, hn₀⟩ := exSec6_2_sens1_rightTail (N + 1) y₀ hy₀_tail
  obtain ⟨m, hm, hm₂⟩ := exSec6_2_sens2_rightTail (N + 1) y₂ hy₂_tail n₀
  have hm₀ : exSec6_2.globalRule^[m] y₀ 1 = 1 := hn₀ m hm
  by_cases hx1 : exSec6_2.globalRule^[m] x 1 = 1
  · refine ⟨y₂, hy₂_dist, m, ?_⟩
    rw [cantorMetricSpace_dist]
    have hne : exSec6_2.globalRule^[m] x 1 ≠ exSec6_2.globalRule^[m] y₂ 1 := by
      rw [hx1, hm₂]; decide
    have hpow := pow_half_natAbs_le_cantorDist hne
    have h12 : (1 / 2 : ℝ) ^ (1 : ℤ).natAbs = 1 / 2 := by norm_num
    linarith
  · refine ⟨y₀, hy₀_dist, m, ?_⟩
    rw [cantorMetricSpace_dist]
    have hne : exSec6_2.globalRule^[m] x 1 ≠ exSec6_2.globalRule^[m] y₀ 1 := by
      rw [hm₀]; exact hx1
    have hpow := pow_half_natAbs_le_cantorDist hne
    have h12 : (1 / 2 : ℝ) ^ (1 : ℤ).natAbs = 1 / 2 := by norm_num
    linarith

/-- `exSec6_2.globalRule` is sensitive to initial conditions on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_2_isSensitive :
    let _ := cantorMetricSpace (Fin 3)
    Dynamics.IsSensitive exSec6_2.globalRule := by
  let _ := cantorMetricSpace (Fin 3)
  exact exSec6_2_isSensitiveWith.isSensitive

/-- `exSec6_2.globalRule` is not almost equicontinuous on `cantorMetricSpace (Fin 3)`. -/
theorem exSec6_2_not_isAlmostEquicontinuous :
    let _ := cantorMetricSpace (Fin 3)
    ¬ IsAlmostEquicontinuous exSec6_2.globalRule := by
  let _ := cantorMetricSpace (Fin 3)
  exact not_isAlmostEquicontinuous_of_isSensitive exSec6_2_isSensitive

end Sens2AndSensitivity

end Papers.arxiv_1107_5228

end
