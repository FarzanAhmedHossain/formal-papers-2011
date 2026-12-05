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

public import Papers.arxiv_1107_5228.BlockingExamples

/-!
# Word Iteration and Terminating Rewriting System for the Perturbed Ternary `dν-CA`

This module formalizes the `dν-CA` `exSec6_2`, the finite-word stabilization
lemma, and the deterministic seven-rule rewriting system
from Section 6.1 ("Perturbing almost equicontinuous CA") of *Non-Uniform Cellular Automata:
classes, dynamics, and decidability* (`arXiv:1107.5228v1`) by Alberto Dennunzio, Enrico Formenti,
and Julien Provillard under standard Lean axioms.

## Main declarations

* **Perturbed `dν-CA` (`exSec6_2`)**: `exSec6_2`, `exSec6_2_globalRule_apply`,
  `exSec6_2_globalRule_pos_apply`, and `exSec6_2_isDNUCA`.
* **Word transition and Lemma `\ref{regle3}`**: `exSec6_2_wordStep`, `exSec6_2_wordStep_def`,
  `wordRule_one_wrap_length`, `exSec6_2_wordStep_length`, `wordRule_one_wrap_getElem`, and
  `exSec6_2_regle3`.
* **Deterministic rewriting system and Lemma `\ref{rewriting}`**: `exSec6_2_splitLast`,
  `exSec6_2_rewriteStep` (with `_def` and `@[simp]` rule lemmas for rules 1–7), and
  `exSec6_2_rewriting`.

## Source correspondence

Corresponds to Section 6.1 ("Perturbing almost equicontinuous CA", lines 1227–1363) of
`latajou.tex` (`arXiv:1107.5228v1`):

* Example `\label{ex:aeqsens}` (lines 1230–1257): `exSec6_2`, `exSec6_2_globalRule_apply`,
  `exSec6_2_globalRule_pos_apply`, `exSec6_2_isDNUCA`.
* Lemma `\label{regle3}` (lines 1260–1329): `exSec6_2_wordStep`, `wordRule_one_wrap_length`,
  `wordRule_one_wrap_getElem`, `exSec6_2_regle3`.
* Lemma `\label{rewriting}` (lines 1331–1363): `exSec6_2_splitLast`, `exSec6_2_rewriteStep`,
  `exSec6_2_rewriting`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

private lemma list_getElem_congr {α : Type*} (l : List α) (i j : ℕ)
    {hi : i < l.length} (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

section SecondExampleDef

/-- Second Section 6.1 non-uniform CA on `Fin 3`, fixing site `0` to `1`
and applying `exSec6_1_rule` elsewhere. -/
def exSec6_2 : NonUniformCA (Fin 3) where
  localRule i := if i = 0 then ⟨0, fun _ ↦ 1⟩ else exSec6_1_rule

/-- Pointwise evaluation of `exSec6_2.globalRule` at any integer site `i : ℤ`. -/
theorem exSec6_2_globalRule_apply (z : ℤ → Fin 3) (i : ℤ) :
    exSec6_2.globalRule z i =
      if i = 0 then 1 else exSec6_1_localFn (z (i - 1)) (z i) (z (i + 1)) := by
  rw [NonUniformCA.globalRule_apply]
  by_cases hi : i = 0
  · subst hi; rfl
  · have hloc : exSec6_2.localRule i = exSec6_1_rule := by simp [exSec6_2, hi]
    rw [hloc, ite_eq_right hi, ← caGlobalRule_apply]; exact caGlobalRule_exSec6_1_apply z i

/-- Pointwise evaluation of `exSec6_2.globalRule` at positive site `(n : ℤ) + 1`. -/
theorem exSec6_2_globalRule_pos_apply (z : ℤ → Fin 3) (n : ℕ) :
    exSec6_2.globalRule z ((n : ℤ) + 1) =
      exSec6_1_localFn (z (n : ℤ)) (z ((n : ℤ) + 1)) (z ((n : ℤ) + 2)) := by
  rw [exSec6_2_globalRule_apply, ite_eq_right (by omega),
    show (n : ℤ) + 1 - 1 = (n : ℤ) by omega, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega]

/-- `exSec6_2` is a `dν-CA` with cutoff `0` and default rule `exSec6_1_rule`. -/
theorem exSec6_2_isDNUCA : IsDNUCA exSec6_2 := by
  refine ⟨0, exSec6_1_rule, fun i hi ↦ ?_⟩
  rw [lt_abs] at hi; have hne : i ≠ 0 := by omega
  simp [exSec6_2, hne]

end SecondExampleDef

section Regle3

/-- One-step word transition `w ↦ f(1 w 0)` induced by `exSec6_1_rule`. -/
def exSec6_2_wordStep (w : List (Fin 3)) : List (Fin 3) :=
  wordRule 1 exSec6_1_rule.rule ([1] ++ w ++ [0])

/-- Definitional expansion of `exSec6_2_wordStep`. -/
theorem exSec6_2_wordStep_def (w : List (Fin 3)) :
    exSec6_2_wordStep w = wordRule 1 exSec6_1_rule.rule ([1] ++ w ++ [0]) := rfl

/-- Length of `wordRule 1 exSec6_1_rule.rule (1 :: (w ++ [c]))`. -/
@[simp] theorem wordRule_one_wrap_length (w : List (Fin 3)) (c : Fin 3) :
    (wordRule 1 exSec6_1_rule.rule (1 :: (w ++ [c]))).length = w.length := by
  rw [@wordRule_length _ 1 exSec6_1_rule.rule]; simp

/-- `exSec6_2_wordStep` preserves word length. -/
@[simp] theorem exSec6_2_wordStep_length (w : List (Fin 3)) :
    (exSec6_2_wordStep w).length = w.length := wordRule_one_wrap_length w 0

/-- Elementwise evaluation of `wordRule 1 exSec6_1_rule.rule (1 :: (w ++ [c]))` at `j < |w|`. -/
theorem wordRule_one_wrap_getElem (w : List (Fin 3)) (c : Fin 3) (j : ℕ) (hj : j < w.length) :
    (wordRule 1 exSec6_1_rule.rule (1 :: (w ++ [c])))[j]'(by simp [hj]) =
      exSec6_1_localFn (if j = 0 then 1 else w[j - 1]'(by omega)) (w[j]'hj)
        (if h2 : j + 1 < w.length then w[j + 1]'h2 else c) := by
  rw [@wordRule_getElem _ 1 exSec6_1_rule.rule (1 :: (w ++ [c])) j (by simp; omega),
    exSec6_1_rule_rule]
  congr 1
  · change (([1] ++ w) ++ [c])[j + 0]'(by simp; omega) = _
    rw [List.getElem_append_left (by simp; omega)]
    cases j with | zero => rfl | succ _ => simp
  · change (([1] ++ w) ++ [c])[j + 1]'(by simp; omega) = _
    rw [List.getElem_append_left (by simp; omega)]; simp
  · change (([1] ++ w) ++ [c])[j + 2]'(by simp; omega) = _
    by_cases h2 : j + 1 < w.length
    · rw [List.getElem_append_left (by simp; omega), dite_eq_left h2]; simp
    · rw [List.getElem_append_right (by simp; omega), dite_eq_right h2,
        list_getElem_congr _ _ 0 (by simp) (by simp; omega)]; rfl

private lemma exSec6_2_wordStep_getElem (w : List (Fin 3)) (j : ℕ) (hj : j < w.length) :
    (exSec6_2_wordStep w)[j]'(by simp [hj]) =
      exSec6_1_localFn (if j = 0 then 1 else w[j - 1]'(by omega)) (w[j]'hj)
        (if h2 : j + 1 < w.length then w[j + 1]'h2 else 0) :=
  wordRule_one_wrap_getElem w 0 j hj

private def HasTrailingNoOnes (v : List (Fin 3)) (i : ℕ) : Prop :=
  ∃ hi : i < v.length, v[i] = 2 ∧ ∀ j : Fin v.length, i < j.1 → v[j] ≠ 1

private instance (v : List (Fin 3)) : DecidablePred (HasTrailingNoOnes v) := fun i ↦
  inferInstanceAs (Decidable (∃ hi : i < v.length, v[i] = 2 ∧
    ∀ j : Fin v.length, i < j.1 → v[j] ≠ 1))

private lemma no_ones_of_hasTrailingNoOnes_zero {v : List (Fin 3)} (h : HasTrailingNoOnes v 0)
    (j : ℕ) (hj : j < v.length) : v[j] ≠ 1 := by
  obtain ⟨_, hv0, hvtail⟩ := h
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [hv0]; decide
  · exact hvtail ⟨j, hj⟩ hjpos

private def distToOne (v : List (Fin 3)) (i : ℕ) : ℕ :=
  let s := (Finset.range i).filter (fun h ↦ v[h]! = 1)
  if hne : s.Nonempty then i - 1 - s.max' hne else i

private lemma distToOne_le (v : List (Fin 3)) (i : ℕ) : distToOne v i ≤ i := by
  dsimp only [distToOne]; split_ifs <;> omega

private lemma distToOne_pos_of_ne_one {v : List (Fin 3)} {i : ℕ} (hi : 0 < i)
    (hiv : i ≤ v.length) (hne1 : v[i - 1]'(by omega) ≠ 1) : 0 < distToOne v i := by
  dsimp only [distToOne]
  split_ifs with hne
  · let m := ((Finset.range i).filter (fun h ↦ v[h]! = 1)).max' hne
    change 0 < i - 1 - m
    have hmem := Finset.mem_filter.mp
      (Finset.max'_mem ((Finset.range i).filter (fun h ↦ v[h]! = 1)) hne)
    have hlt : m < i := Finset.mem_range.mp hmem.1
    have hget : v[m]'(by omega) = 1 := by
      have hm2 := hmem.2; rwa [getElem!_pos v m (by omega)] at hm2
    have hne_idx : m ≠ i - 1 := fun heq ↦
      hne1 (by rw [list_getElem_congr v (i - 1) m (by omega) heq.symm]; exact hget)
    omega
  · exact hi

private lemma distToOne_le_of_eq_one {v : List (Fin 3)} {i h : ℕ}
    (hi : h < i) (hv : i ≤ v.length) (h1 : v[h]'(by omega) = 1) :
    distToOne v i ≤ i - 1 - h := by
  dsimp only [distToOne]
  have hmem : h ∈ (Finset.range i).filter (fun k ↦ v[k]! = 1) := by
    rw [Finset.mem_filter, Finset.mem_range, getElem!_pos v h (by omega)]; exact ⟨hi, h1⟩
  have hne : ((Finset.range i).filter (fun k ↦ v[k]! = 1)).Nonempty := ⟨h, hmem⟩
  rw [dite_eq_left hne]
  have hle := Finset.le_max' ((Finset.range i).filter (fun k ↦ v[k]! = 1)) h hmem
  omega

private lemma regle3_pot_step_aux (v v' : List (Fin 3)) (hv' : v' = exSec6_2_wordStep v)
    (hex : ∃ i : ℕ, HasTrailingNoOnes v i) (hi₀pos : 0 < Nat.find hex) :
    ∃ hex' : ∃ i : ℕ, HasTrailingNoOnes v' i,
      Nat.find hex' * (v'.length + 1) + distToOne v' (Nat.find hex') <
      Nat.find hex * (v.length + 1) + distToOne v (Nat.find hex) := by
  set i₀ := Nat.find hex
  have hi₀_spec : HasTrailingNoOnes v i₀ := Nat.find_spec hex
  obtain ⟨hi₀L, hvi₀, hvtail⟩ := hi₀_spec
  have hi₀_lt : i₀ < v.length := hi₀L
  have hv'len : v'.length = v.length := hv' ▸ exSec6_2_wordStep_length v
  have hv'get : ∀ j : ℕ, (hj : j < v.length) →
      v'[j]'(by rw [hv'len]; exact hj) = (exSec6_2_wordStep v)[j]'(by simp [hj]) := fun j hj ↦ by
    subst hv'; rfl
  have hv'tail : ∀ j : ℕ, i₀ < j → (hjL : j < v.length) →
      v'[j]'(by rw [hv'len]; exact hjL) ≠ 1 := by
    intro j hj hjL
    rw [hv'get j hjL, exSec6_2_wordStep_getElem v j hjL]
    have h0 : (if j = 0 then (1 : Fin 3) else v[j - 1]'(by omega)) ≠ 1 := by
      rw [ite_eq_right (by omega : j ≠ 0)]
      rcases eq_or_lt_of_le (by omega : i₀ ≤ j - 1) with h | h
      · rw [list_getElem_congr v (j - 1) i₀ hi₀L h.symm, hvi₀]; decide
      · exact hvtail ⟨j - 1, by omega⟩ (by dsimp; omega)
    have h2 : (if h2 : j + 1 < v.length then v[j + 1]'h2 else (0 : Fin 3)) ≠ 1 := by
      split_ifs with h2
      · exact hvtail ⟨j + 1, h2⟩ (by dsimp; omega)
      · decide
    exact exSec6_1_localFn_ne_one_of_ne_one h0 (hvtail ⟨j, hjL⟩ (by dsimp; exact hj)) h2
  have hmul_sub : ∀ k : ℕ, k ≤ i₀ - 1 →
      k * (v'.length + 1) + distToOne v' k < i₀ * (v.length + 1) := by
    intro k hk
    have hdist' : distToOne v' k ≤ k := distToOne_le _ _
    have hmul : k * (v.length + 1) ≤ (i₀ - 1) * (v.length + 1) := Nat.mul_le_mul_right _ hk
    have hsub : (i₀ - 1) * (v.length + 1) + v.length = i₀ * (v.length + 1) - 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i₀ ≠ 0)
      rw [hm]; simp [Nat.succ_mul]
    calc k * (v'.length + 1) + distToOne v' k
        = k * (v.length + 1) + distToOne v' k := by rw [hv'len]
      _ ≤ (i₀ - 1) * (v.length + 1) + v.length := by omega
      _ = i₀ * (v.length + 1) - 1 := hsub
      _ < i₀ * (v.length + 1) := Nat.sub_lt (Nat.mul_pos hi₀pos (by omega)) Nat.one_pos
  by_cases hprev : v[i₀ - 1]'(by omega) = 1
  · have hi₀_spec_pred : HasTrailingNoOnes v' (i₀ - 1) := by
      refine ⟨by rw [hv'len]; omega, ?_, fun j hj ↦ ?_⟩
      · rw [hv'get (i₀ - 1) (by omega), exSec6_2_wordStep_getElem v (i₀ - 1) (by omega), hprev,
          dite_eq_left (by omega : i₀ - 1 + 1 < v.length),
          list_getElem_congr v (i₀ - 1 + 1) i₀ hi₀L (by omega), hvi₀]
        simp [exSec6_1_localFn_def]
      · have hjL : j.1 < v.length := by rw [← hv'len]; exact j.2
        rw [Fin.getElem_fin]
        rcases eq_or_lt_of_le (by omega : i₀ ≤ j.1) with h | h
        · rw [list_getElem_congr v' j.1 i₀ (by rw [hv'len]; exact hi₀L) h.symm,
            hv'get i₀ hi₀L, exSec6_2_wordStep_getElem v i₀ hi₀L,
            ite_eq_right (by omega : i₀ ≠ 0), hprev, hvi₀]
          simp [exSec6_1_localFn_def]
        · exact hv'tail j.1 h hjL
    exact ⟨⟨i₀ - 1, hi₀_spec_pred⟩,
      (hmul_sub _ (Nat.find_le hi₀_spec_pred)).trans_le (Nat.le_add_right _ _)⟩
  · have hright_ne : (if h2 : i₀ + 1 < v.length then v[i₀ + 1]'h2 else (0 : Fin 3)) ≠ 1 := by
      split_ifs with h2
      · exact hvtail ⟨i₀ + 1, h2⟩ (by dsimp; omega)
      · decide
    have hi₀_spec' : HasTrailingNoOnes v' i₀ := by
      refine ⟨by rw [hv'len]; exact hi₀L, ?_, fun j hj ↦ ?_⟩
      · rw [hv'get i₀ hi₀L, exSec6_2_wordStep_getElem v i₀ hi₀L,
          ite_eq_right (by omega : i₀ ≠ 0), hvi₀]
        exact exSec6_1_localFn_ne_one_eq_mid hprev (by decide) hright_ne
      · rw [Fin.getElem_fin]; exact hv'tail j.1 hj (by rw [← hv'len]; exact j.2)
    have hex' : ∃ i : ℕ, HasTrailingNoOnes v' i := ⟨i₀, hi₀_spec'⟩
    refine ⟨hex', ?_⟩
    rcases eq_or_lt_of_le (Nat.find_le hi₀_spec') with hi₀eq | hi₀lt
    · have hmin : ∀ k (hk : k < i₀),
          (∀ j : ℕ, k ≤ j → (hj : j < i₀) → v[j]'(hj.trans hi₀_lt) ≠ 1) →
          v[k]'(hk.trans hi₀_lt) = 0 := by
        intro k hk hno1
        have hnot : ¬ HasTrailingNoOnes v k := Nat.find_min hex hk
        have hne1 : v[k]'(hk.trans hi₀_lt) ≠ 1 := hno1 k le_rfl hk
        have hne2 : v[k]'(hk.trans hi₀_lt) ≠ 2 := fun h2 ↦ hnot ⟨hk.trans hi₀_lt, h2, fun j hkj ↦ by
          rw [Fin.getElem_fin]
          rcases lt_trichotomy j.1 i₀ with hjlt | hjeq | hjgt
          · exact hno1 j.1 (le_of_lt hkj) hjlt
          · rw [list_getElem_congr v j.1 i₀ hi₀L hjeq, hvi₀]; decide
          · exact hvtail j hjgt⟩
        rcases (by omega : v[k]'(hk.trans hi₀_lt) = 0 ∨
            v[k]'(hk.trans hi₀_lt) = 1 ∨ v[k]'(hk.trans hi₀_lt) = 2) with h0 | h1 | h2
        · exact h0
        · exact absurd h1 hne1
        · exact absurd h2 hne2
      have hdist_pos : 0 < distToOne v i₀ :=
        distToOne_pos_of_ne_one hi₀pos (le_of_lt hi₀_lt) hprev
      have hwitness : ∃ h : ℕ, ∃ hh_lt : h < i₀,
          v'[h]'(by rw [hv'len]; exact hh_lt.trans hi₀_lt) = 1 ∧
          i₀ - 1 - h ≤ distToOne v i₀ - 1 := by
        by_cases hne : ((Finset.range i₀).filter (fun h ↦ v[h]! = 1)).Nonempty
        · set s := (Finset.range i₀).filter (fun h ↦ v[h]! = 1)
          set h₀ := s.max' hne
          have hh₀_mem := Finset.mem_filter.mp (Finset.max'_mem s hne)
          have hh₀_lt : h₀ < i₀ := Finset.mem_range.mp hh₀_mem.1
          have hh₀_v : h₀ < v.length := hh₀_lt.trans hi₀_lt
          have hh₀_one : v[h₀]'hh₀_v = 1 := by
            have hm2 := hh₀_mem.2; rwa [getElem!_pos v h₀ hh₀_v] at hm2
          have hh₀_lt_pred : h₀ < i₀ - 1 := by
            by_contra hge
            exact hprev (by rw [list_getElem_congr v (i₀ - 1) h₀ hh₀_v (by omega)]; exact hh₀_one)
          have hh₀p1_lt : h₀ + 1 < i₀ := by omega
          have hh₀p1_zero : v[h₀ + 1]'(hh₀p1_lt.trans hi₀_lt) = 0 := by
            refine hmin (h₀ + 1) hh₀p1_lt fun j hj1 hj2 h1 ↦ ?_
            have hle := Finset.le_max' s j (by
              rw [Finset.mem_filter, Finset.mem_range, getElem!_pos v j (hj2.trans hi₀_lt)]
              exact ⟨hj2, h1⟩)
            omega
          have hv'_one : v'[h₀ + 1]'(by rw [hv'len]; exact hh₀p1_lt.trans hi₀_lt) = 1 := by
            rw [hv'get (h₀ + 1) (hh₀p1_lt.trans hi₀_lt),
              exSec6_2_wordStep_getElem v (h₀ + 1) (hh₀p1_lt.trans hi₀_lt),
              ite_eq_right (by omega : h₀ + 1 ≠ 0),
              list_getElem_congr v (h₀ + 1 - 1) h₀ hh₀_v (by omega), hh₀_one, hh₀p1_zero]
            simp [exSec6_1_localFn_def]
          have hdist_eq : distToOne v i₀ = i₀ - 1 - h₀ := dite_eq_left hne
          exact ⟨h₀ + 1, hh₀p1_lt, hv'_one, by omega⟩
        · have hv0_zero : v[0]'(hi₀pos.trans hi₀_lt) = 0 := by
            refine hmin 0 hi₀pos fun j _ hj2 h1 ↦ hne ⟨j, ?_⟩
            rw [Finset.mem_filter, Finset.mem_range, getElem!_pos v j (hj2.trans hi₀_lt)]
            exact ⟨hj2, h1⟩
          have hv'_one : v'[0]'(by rw [hv'len]; exact hi₀pos.trans hi₀_lt) = 1 := by
            rw [hv'get 0 (hi₀pos.trans hi₀_lt),
              exSec6_2_wordStep_getElem v 0 (hi₀pos.trans hi₀_lt), ite_eq_left rfl, hv0_zero]
            simp [exSec6_1_localFn_def]
          have hdist_eq : distToOne v i₀ = i₀ := dite_eq_right hne
          exact ⟨0, hi₀pos, hv'_one, by omega⟩
      obtain ⟨h, hh_lt, hv'_one, hle_sub⟩ := hwitness
      have hdist_dec : distToOne v' i₀ ≤ distToOne v i₀ - 1 :=
        (distToOne_le_of_eq_one hh_lt (by rw [hv'len]; exact le_of_lt hi₀_lt) hv'_one).trans hle_sub
      rw [hi₀eq, hv'len]; omega
    · exact (hmul_sub _ (by omega)).trans_le (Nat.le_add_right _ _)

private lemma regle3_phase1 (v : List (Fin 3)) (hex : ∃ i : ℕ, HasTrailingNoOnes v i) :
    ∃ n : ℕ, ∀ j : ℕ, (hj : j < (exSec6_2_wordStep^[n] v).length) →
      (exSec6_2_wordStep^[n] v)[j] ≠ 1 := by
  suffices h : ∀ (P : ℕ) (w : List (Fin 3)) (hw : ∃ i : ℕ, HasTrailingNoOnes w i),
      Nat.find hw * (w.length + 1) + distToOne w (Nat.find hw) ≤ P →
      ∃ n : ℕ, ∀ j : ℕ, (hj : j < (exSec6_2_wordStep^[n] w).length) →
        (exSec6_2_wordStep^[n] w)[j] ≠ 1 from h _ v hex le_rfl
  intro P
  induction P with
  | zero =>
    intro w hw hP
    have hi0 : Nat.find hw = 0 := by
      by_contra hne
      have h1 := Nat.le_mul_of_pos_left (w.length + 1) (Nat.pos_of_ne_zero hne)
      omega
    have hspec := Nat.find_spec hw; rw [hi0] at hspec
    exact ⟨0, no_ones_of_hasTrailingNoOnes_zero hspec⟩
  | succ P ih =>
    intro w hw hP
    rcases Nat.eq_zero_or_pos (Nat.find hw) with hi0 | hipos
    · have hspec := Nat.find_spec hw; rw [hi0] at hspec
      exact ⟨0, no_ones_of_hasTrailingNoOnes_zero hspec⟩
    · obtain ⟨hw', hlt⟩ := regle3_pot_step_aux w (exSec6_2_wordStep w) rfl hw hipos
      obtain ⟨n, hn⟩ := ih (exSec6_2_wordStep w) hw' (by omega)
      exact ⟨n + 1, hn⟩

private lemma wordStep_replicate_one_prefix (k : ℕ) (q : List (Fin 3)) (j : ℕ) (hj : j + 1 < k) :
    (exSec6_2_wordStep (List.replicate k 1 ++ q))[j]'(by simp; omega) = 1 := by
  rw [exSec6_2_wordStep_getElem (List.replicate k 1 ++ q) j (by simp; omega)]
  have hleft : (if j = 0 then (1 : Fin 3) else
      (List.replicate k 1 ++ q)[j - 1]'(by simp; omega)) = 1 := by
    split_ifs <;> [rfl; (rw [List.getElem_append_left (by simp; omega), List.getElem_replicate])]
  rw [hleft, List.getElem_append_left (by simp; omega), List.getElem_replicate,
    dite_eq_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_replicate]
  decide

private lemma wordStep_append_cons_tail_eq (q : List (Fin 3)) (c : Fin 3) (hc : c ≠ 1)
    (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1)
    (j : ℕ) (hqj : q.length + 1 ≤ j) (hj : j < (q ++ c :: r).length) :
    (exSec6_2_wordStep (q ++ c :: r))[j]'(by rw [exSec6_2_wordStep_length]; exact hj) =
      r[j - (q.length + 1)]'(by simp at hj; omega) := by
  have hcr : ∀ x ∈ c :: r, x ≠ 1 := fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact hc
    · exact hr x hxr
  rw [exSec6_2_wordStep_getElem (q ++ c :: r) j hj]
  have hleft : (if j = 0 then (1 : Fin 3) else (q ++ c :: r)[j - 1]'(by omega)) ≠ 1 := by
    rw [ite_eq_right (by omega : j ≠ 0), List.getElem_append_right (by omega)]
    exact hcr _ (List.getElem_mem _)
  have hmid_eq : (q ++ c :: r)[j]'hj = r[j - (q.length + 1)]'(by simp at hj; omega) := by
    rw [List.getElem_append_right (by omega)]
    obtain ⟨d, hd⟩ : ∃ d, j - q.length = d + 1 := ⟨j - (q.length + 1), by omega⟩
    have hd_lt : d + 1 < (c :: r).length := by simp at hj ⊢; omega
    rw [list_getElem_congr (c :: r) (j - q.length) (d + 1) hd_lt hd, List.getElem_cons_succ]
    exact list_getElem_congr r d (j - (q.length + 1)) (by simp at hj; omega) (by omega)
  have hmid_ne : r[j - (q.length + 1)]'(by simp at hj; omega) ≠ 1 := hr _ (List.getElem_mem _)
  have hright :
      (if h2 : j + 1 < (q ++ c :: r).length then (q ++ c :: r)[j + 1]'h2 else (0 : Fin 3)) ≠ 1 := by
    split_ifs with h2
    · rw [List.getElem_append_right (by omega)]; exact hcr _ (List.getElem_mem _)
    · decide
  rw [hmid_eq]
  exact exSec6_1_localFn_ne_one_eq_mid hleft hmid_ne hright

private lemma wordStep_replicate_one (k : ℕ) :
    exSec6_2_wordStep (List.replicate k 1) = List.replicate k 1 := by
  refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
  rw [exSec6_2_wordStep_getElem (List.replicate k 1) j (by simpa using hj1)]
  simp only [List.getElem_replicate]; split_ifs <;> decide

private lemma wordStep_replicate_one_cons_zero (k : ℕ) (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1) :
    exSec6_2_wordStep (List.replicate k 1 ++ 0 :: r) = List.replicate (k + 1) 1 ++ r := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
  have hj_len : j < (List.replicate k 1 ++ 0 :: r).length := by simpa using hj1
  rcases lt_trichotomy (j + 1) k with hjk | hjk | hkj
  · rw [list_getElem_congr _ j j (by simp; omega) rfl,
      wordStep_replicate_one_prefix k (0 :: r) j hjk,
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · rw [exSec6_2_wordStep_getElem _ j hj_len]
    have hleft : (if j = 0 then (1 : Fin 3) else
        (List.replicate k 1 ++ 0 :: r)[j - 1]'(by omega)) = 1 := by
      split_ifs <;> [rfl; (rw [List.getElem_append_left (by simp; omega), List.getElem_replicate])]
    have hright : (List.replicate k 1 ++ 0 :: r)[j + 1]'(by simp; omega) = 0 := by
      rw [List.getElem_append_right (by simp; omega),
        list_getElem_congr (0 :: r) _ 0 (by simp) (by simp; omega)]; rfl
    rw [hleft, List.getElem_append_left (by simp; omega), List.getElem_replicate,
      dite_eq_left (by simp; omega), hright,
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
    decide
  · rcases eq_or_lt_of_le (by omega : k ≤ j) with rfl | hgt
    · rw [exSec6_2_wordStep_getElem _ k hj_len]
      have hleft : (if k = 0 then (1 : Fin 3) else
          (List.replicate k 1 ++ 0 :: r)[k - 1]'(by omega)) = 1 := by
        split_ifs
        · rfl
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      have hmid : (List.replicate k 1 ++ 0 :: r)[k]'hj_len = 0 := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [hleft, hmid, List.getElem_append_left (by simp), List.getElem_replicate]
      generalize (if h2 : k + 1 < (List.replicate k 1 ++ 0 :: r).length then
        (List.replicate k 1 ++ 0 :: r)[k + 1]'h2 else (0 : Fin 3)) = c
      revert c; decide
    · have htail := wordStep_append_cons_tail_eq (List.replicate k 1) 0 (by decide) r hr
        j (by simp; omega) hj_len
      rw [list_getElem_congr _ j j (by rw [exSec6_2_wordStep_length]; exact hj_len) rfl,
        htail, List.getElem_append_right (by simp; omega)]
      exact list_getElem_congr r _ _ (by simp at hj_len ⊢; omega) (by simp)

private lemma wordStep_cons_two (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1) :
    exSec6_2_wordStep (2 :: r) = 0 :: r := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  have hj_len : j < (2 :: r).length := by simpa using hj1
  cases j with
  | zero => rw [exSec6_2_wordStep_getElem (2 :: r) 0 hj_len]; simp [exSec6_1_localFn_def]
  | succ j' =>
    have htail := wordStep_append_cons_tail_eq [] 2 (by decide) r hr (j' + 1) (by simp) hj_len
    rw [list_getElem_congr _ (j' + 1) (j' + 1) (by rw [exSec6_2_wordStep_length]; exact hj_len) rfl]
    change (exSec6_2_wordStep ([] ++ 2 :: r))[j' + 1]'(by
      rw [exSec6_2_wordStep_length]; exact hj_len) = (0 :: r)[j' + 1]'hj2
    rw [htail]; simp

private lemma wordStep_replicate_one_succ_cons_two (k : ℕ) (r : List (Fin 3))
    (hr : ∀ x ∈ r, x ≠ 1) :
    exSec6_2_wordStep (List.replicate (k + 1) 1 ++ 2 :: r) =
      List.replicate k 1 ++ 2 :: 0 :: r := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
  have hj_len : j < (List.replicate (k + 1) 1 ++ 2 :: r).length := by simpa using hj1
  by_cases hjk : j < k
  · rw [list_getElem_congr _ j j (by simp; omega) rfl,
      wordStep_replicate_one_prefix (k + 1) (2 :: r) j (by omega),
      List.getElem_append_left (by simp; omega), List.getElem_replicate]
  · rcases eq_or_lt_of_le (by omega : k ≤ j) with rfl | hgt
    · rw [exSec6_2_wordStep_getElem _ k hj_len]
      have hleft : (if k = 0 then (1 : Fin 3) else
          (List.replicate (k + 1) 1 ++ 2 :: r)[k - 1]'(by omega)) = 1 := by
        split_ifs <;> [rfl; (rw [List.getElem_append_left (by simp), List.getElem_replicate])]
      have hright : (List.replicate (k + 1) 1 ++ 2 :: r)[k + 1]'(by simp) = 2 := by
        rw [List.getElem_append_right (by simp)]; simp
      have hrhs : (List.replicate k 1 ++ 2 :: 0 :: r)[k]'hj2 = 2 := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [hleft, List.getElem_append_left (by simp), List.getElem_replicate,
        dite_eq_left (by simp), hright, hrhs]; decide
    · rcases eq_or_lt_of_le (by omega : k + 1 ≤ j) with rfl | hgt2
      · rw [exSec6_2_wordStep_getElem _ (k + 1) hj_len]
        have hleft : (if k + 1 = 0 then (1 : Fin 3) else
            (List.replicate (k + 1) 1 ++ 2 :: r)[k + 1 - 1]'(by omega)) = 1 := by
          rw [ite_eq_right (by omega), List.getElem_append_left (by simp), List.getElem_replicate]
        have hmid : (List.replicate (k + 1) 1 ++ 2 :: r)[k + 1]'hj_len = 2 := by
          rw [List.getElem_append_right (by simp)]; simp
        have hrhs : (List.replicate k 1 ++ 2 :: 0 :: r)[k + 1]'hj2 = 0 := by
          rw [List.getElem_append_right (by simp),
            list_getElem_congr (2 :: 0 :: r) _ 1 (by simp) (by simp)]; rfl
        rw [hleft, hmid, hrhs]
        generalize (if h2 : k + 1 + 1 < (List.replicate (k + 1) 1 ++ 2 :: r).length then
          (List.replicate (k + 1) 1 ++ 2 :: r)[k + 1 + 1]'h2 else (0 : Fin 3)) = c
        revert c; decide
      · have htail := wordStep_append_cons_tail_eq (List.replicate (k + 1) 1) 2 (by decide) r hr
          j (by simp; omega) hj_len
        have hrhs : (List.replicate k 1 ++ 2 :: 0 :: r)[j]'hj2 =
            r[j - ((List.replicate (k + 1) (1 : Fin 3)).length + 1)]'(by
              simp at hj_len ⊢; omega) := by
          rw [List.getElem_append_right (by simp; omega),
            list_getElem_congr (2 :: 0 :: r) _
              ((j - ((List.replicate (k + 1) (1 : Fin 3)).length + 1)) + 2)
              (by simp at hj_len ⊢; omega) (by simp; omega)]; rfl
        rw [list_getElem_congr _ j j (by rw [exSec6_2_wordStep_length]; exact hj_len) rfl,
          htail, hrhs]

private lemma wordStep_shift_two (k : ℕ) (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1) :
    exSec6_2_wordStep^[k] (List.replicate k 1 ++ 2 :: r) = 2 :: (List.replicate k 0 ++ r) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, wordStep_replicate_one_succ_cons_two k r hr]
    have hr' : ∀ x ∈ (0 :: r), x ≠ 1 := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hxr
      · decide
      · exact hr x hxr
    rw [ih (0 :: r) hr', List.replicate_succ']; simp

private lemma wordStep_eat_zeros (k h : ℕ) (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1) :
    exSec6_2_wordStep^[h] (List.replicate k 1 ++ (List.replicate h 0 ++ r)) =
      List.replicate (k + h) 1 ++ r := by
  induction h generalizing k with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply, List.replicate_succ]
    have hcons : List.replicate k 1 ++ ((0 :: List.replicate h 0) ++ r) =
        List.replicate k 1 ++ 0 :: (List.replicate h 0 ++ r) := by simp
    have hr' : ∀ x ∈ List.replicate h 0 ++ r, x ≠ 1 := fun x hx ↦ by
      rcases List.mem_append.mp hx with hx0 | hxr
      · rw [List.eq_of_mem_replicate hx0]; decide
      · exact hr x hxr
    rw [hcons, wordStep_replicate_one_cons_zero k (List.replicate h 0 ++ r) hr', ih (k + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1 h]

private lemma split_no_ones (r : List (Fin 3)) (hr : ∀ x ∈ r, x ≠ 1) :
    (r = List.replicate r.length 0) ∨ ∃ (h : ℕ) (r' : List (Fin 3)),
      r = List.replicate h 0 ++ 2 :: r' ∧ (∀ x ∈ r', x ≠ 1) ∧ r'.count 2 < r.count 2 := by
  induction r with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    have ha : a ≠ 1 := hr a List.mem_cons_self
    have ht : ∀ x ∈ t, x ≠ 1 := fun x hx ↦ hr x (List.mem_cons_of_mem a hx)
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · rcases ih ht with hrep | ⟨h, r', htr, hr', hcnt⟩
      · left; simp only [List.length_cons, List.replicate_succ]; exact congrArg (0 :: ·) hrep
      · right; exact ⟨h + 1, r', by rw [htr, List.replicate_succ]; rfl, hr', by simpa using hcnt⟩
    · exact absurd rfl ha
    · right; exact ⟨0, t, rfl, ht, by simp⟩

private lemma regle3_phase2 :
    ∀ (c k : ℕ) (r : List (Fin 3)), (∀ x ∈ r, x ≠ 1) → r.count 2 = c →
      ∃ m : ℕ, exSec6_2_wordStep^[m] (List.replicate k 1 ++ r) =
        List.replicate (k + r.length) 1 := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro k r hr hcnt
    rcases split_no_ones r hr with hrep | ⟨h, r', hrr', hr', hcnt'⟩
    · refine ⟨r.length, ?_⟩
      have heat := wordStep_eat_zeros k r.length [] (by simp); simp only [List.append_nil] at heat
      rw [congrArg (fun l ↦ exSec6_2_wordStep^[r.length] (List.replicate k 1 ++ l)) hrep, heat]
    · have hm1 : exSec6_2_wordStep^[h] (List.replicate k 1 ++ r) =
          List.replicate (k + h) 1 ++ 2 :: r' := by
        rw [hrr']; exact wordStep_eat_zeros k h (2 :: r') fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · decide
          · exact hr' x hx
      have hm2 := wordStep_shift_two (k + h) r' hr'
      have hm3 : exSec6_2_wordStep (2 :: (List.replicate (k + h) 0 ++ r')) =
          List.replicate 0 1 ++ (List.replicate (k + h + 1) 0 ++ r') := by
        rw [wordStep_cons_two (List.replicate (k + h) 0 ++ r') fun x hx ↦ by
          rcases List.mem_append.mp hx with hx0 | hxr
          · rw [List.eq_of_mem_replicate hx0]; decide
          · exact hr' x hxr]
        simp [List.replicate_succ]
      have hr'' : ∀ x ∈ (List.replicate (k + h + 1) 0 ++ r'), x ≠ 1 := fun x hx ↦ by
        rcases List.mem_append.mp hx with hx0 | hxr
        · rw [List.eq_of_mem_replicate hx0]; decide
        · exact hr' x hxr
      have hcnt'' : (List.replicate (k + h + 1) 0 ++ r').count 2 < c := by
        rw [List.count_append, List.count_replicate, ite_eq_right (by decide), zero_add]; omega
      obtain ⟨m', hm'⟩ := ih _ hcnt'' 0 (List.replicate (k + h + 1) 0 ++ r') hr'' rfl
      have hlen : (List.replicate (k + h + 1) (0 : Fin 3) ++ r').length = k + r.length := by
        rw [hrr']; simp; omega
      refine ⟨h + (k + h) + 1 + m', ?_⟩
      rw [add_assoc (h + (k + h)) 1 m', add_comm (h + (k + h)) (1 + m'),
        Function.iterate_add_apply, add_comm 1 m', Function.iterate_add_apply,
        Function.iterate_one, add_comm h (k + h), Function.iterate_add_apply,
        hm1, hm2, hm3, hm', zero_add, hlen]

/-- Lemma `\ref{regle3}`: iterating `exSec6_2_wordStep` on `u ++ [2]` eventually stabilizes at
`1^{|u| + 1}`. -/
theorem exSec6_2_regle3 (u : List (Fin 3)) :
    ∃ m : ℕ, ∀ n ≥ m, exSec6_2_wordStep^[n] (u ++ [2]) = List.replicate (u.length + 1) 1 := by
  have hex : ∃ i : ℕ, HasTrailingNoOnes (u ++ [2]) i := ⟨u.length, by simp, by simp, fun j hj ↦ by
    have hjlt : j.1 < (u ++ [2]).length := j.2; simp at hjlt; omega⟩
  obtain ⟨m₁, hm₁⟩ := regle3_phase1 (u ++ [2]) hex
  let v₁ := exSec6_2_wordStep^[m₁] (u ++ [2])
  have hv₁_len : v₁.length = u.length + 1 := by
    have hlen : ∀ n : ℕ, ∀ w : List (Fin 3),
        (exSec6_2_wordStep^[n] w).length = w.length := fun n w ↦ by
      induction n generalizing w with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, ih, exSec6_2_wordStep_length]
    have h := hlen m₁ (u ++ [2]); simpa [v₁] using h
  have hv₁_no1 : ∀ x ∈ v₁, x ≠ 1 := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx; exact hm₁ j hj
  obtain ⟨m₂, hm₂⟩ := regle3_phase2 (v₁.count 2) 0 v₁ hv₁_no1 rfl
  change exSec6_2_wordStep^[m₂] v₁ = List.replicate (0 + v₁.length) 1 at hm₂
  rw [zero_add, hv₁_len] at hm₂
  refine ⟨m₁ + m₂, fun n hn ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfix : ∀ t : ℕ, exSec6_2_wordStep^[t] (List.replicate (u.length + 1) 1) =
      List.replicate (u.length + 1) 1 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, wordStep_replicate_one]
  rw [add_assoc, add_comm m₁ (m₂ + r), Function.iterate_add_apply, add_comm m₂ r,
    Function.iterate_add_apply]
  change exSec6_2_wordStep^[r] (exSec6_2_wordStep^[m₂] v₁) = _; rw [hm₂, hfix r]

end Regle3

section Rewriting

/-- Split a nonempty list into its prefix and last element, returning `none` on `[]`. -/
def exSec6_2_splitLast {α : Type*} : List α → Option (List α × α)
  | [] => none
  | a :: t =>
    match exSec6_2_splitLast t with
    | none => some ([], a)
    | some (u, c) => some (a :: u, c)

/-- `exSec6_2_splitLast` evaluates to `none` on `[]`. -/
@[simp] theorem exSec6_2_splitLast_nil {α : Type*} :
    (exSec6_2_splitLast ([] : List α)) = none := rfl

/-- `exSec6_2_splitLast` recovers `(u, a)` from `u ++ [a]`. -/
@[simp] theorem exSec6_2_splitLast_append_singleton {α : Type*} (u : List α) (a : α) :
    exSec6_2_splitLast (u ++ [a]) = some (u, a) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change (match exSec6_2_splitLast (u ++ [a]) with
      | none => some ([], x) | some (u', c) => some (x :: u', c)) = some (x :: u, a)
    rw [ih]

/-- If `exSec6_2_splitLast w = some (u, a)`, then `w = u ++ [a]`. -/
theorem exSec6_2_splitLast_eq_some {α : Type*} {w u : List α} {a : α}
    (h : exSec6_2_splitLast w = some (u, a)) : w = u ++ [a] := by
  induction w generalizing u with
  | nil => simp at h
  | cons x t ih =>
    dsimp only [exSec6_2_splitLast] at h
    cases ht : exSec6_2_splitLast t with
    | none =>
      rw [ht] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
      cases t with
      | nil => rfl
      | cons y t' =>
        dsimp only [exSec6_2_splitLast] at ht
        cases h2 : exSec6_2_splitLast t' <;> rw [h2] at ht <;> simp at ht
    | some p => rw [ht] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h; rw [ih ht]; rfl

/-- If `exSec6_2_splitLast w = none`, then `w = []`. -/
theorem exSec6_2_splitLast_eq_none {α : Type*} {w : List α}
    (h : exSec6_2_splitLast w = none) : w = [] := by
  cases w with
  | nil => rfl
  | cons _ t =>
    dsimp only [exSec6_2_splitLast] at h
    cases h2 : exSec6_2_splitLast t <;> rw [h2] at h <;> simp at h

/-- Deterministic seven-rule rewriting step on `List (Fin 3) × Fin 2`. -/
def exSec6_2_rewriteStep : List (Fin 3) × Fin 2 → List (Fin 3) × Fin 2
  | (w, b) =>
    match exSec6_2_splitLast w with
    | none => ([], 1)
    | some (u, a) =>
      match b, a with
      | 0, 0 => (u, 0) | 0, 1 => (u, 1) | 0, 2 => (exSec6_2_wordStep (u ++ [2]), 0)
      | 1, 0 => (exSec6_2_wordStep u, 1) | 1, 1 => (u, 1)
      | 1, 2 => (wordRule 1 exSec6_1_rule.rule ([1] ++ u ++ [2]), 0)

/-- Definitional expansion of `exSec6_2_rewriteStep`. -/
theorem exSec6_2_rewriteStep_def (w : List (Fin 3)) (b : Fin 2) :
    exSec6_2_rewriteStep (w, b) =
      match exSec6_2_splitLast w with
      | none => ([], 1)
      | some (u, a) =>
        match b, a with
        | 0, 0 => (u, 0) | 0, 1 => (u, 1) | 0, 2 => (exSec6_2_wordStep (u ++ [2]), 0)
        | 1, 0 => (exSec6_2_wordStep u, 1) | 1, 1 => (u, 1)
        | 1, 2 => (wordRule 1 exSec6_1_rule.rule ([1] ++ u ++ [2]), 0) := rfl

/-- Rule 1 of `exSec6_2_rewriteStep`: `(u0, 0) → (u, 0)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule1 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [0], 0) = (u, 0) := by simp [exSec6_2_rewriteStep]

/-- Rule 2 of `exSec6_2_rewriteStep`: `(u1, 0) → (u, 1)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule2 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [1], 0) = (u, 1) := by simp [exSec6_2_rewriteStep]

/-- Rule 3 of `exSec6_2_rewriteStep`: `(u2, 0) → (f(1 u 2 0), 0)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule3 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [2], 0) = (exSec6_2_wordStep (u ++ [2]), 0) := by
  simp [exSec6_2_rewriteStep]

/-- Rule 4 of `exSec6_2_rewriteStep`: `(u0, 1) → (f(1 u 0), 1)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule4 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [0], 1) = (exSec6_2_wordStep u, 1) := by
  simp [exSec6_2_rewriteStep]

/-- Rule 5 of `exSec6_2_rewriteStep`: `(u1, 1) → (u, 1)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule5 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [1], 1) = (u, 1) := by simp [exSec6_2_rewriteStep]

/-- Rule 6 of `exSec6_2_rewriteStep`: `(u2, 1) → (f(1 u 2), 0)`. -/
@[simp] theorem exSec6_2_rewriteStep_rule6 (u : List (Fin 3)) :
    exSec6_2_rewriteStep (u ++ [2], 1) =
      (wordRule 1 exSec6_1_rule.rule ([1] ++ u ++ [2]), 0) := by simp [exSec6_2_rewriteStep]

/-- Rule 7 of `exSec6_2_rewriteStep`: `(ε, b) → (ε, 1)`. -/
@[simp] theorem exSec6_2_rewriteStep_nil (b : Fin 2) :
    exSec6_2_rewriteStep ([], b) = ([], 1) := rfl

private lemma exSec6_2_rewriteStep_length_le (p : List (Fin 3) × Fin 2) :
    (exSec6_2_rewriteStep p).1.length ≤ p.1.length := by
  rcases p with ⟨w, b⟩
  cases hs : exSec6_2_splitLast w with
  | none => rw [exSec6_2_splitLast_eq_none hs]; simp
  | some q =>
    obtain ⟨u, a⟩ := q; rw [exSec6_2_splitLast_eq_some hs]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> simp

private lemma exSec6_2_rewriteStep_iterate_length_le (n : ℕ) (p : List (Fin 3) × Fin 2) :
    (exSec6_2_rewriteStep^[n] p).1.length ≤ p.1.length := by
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (exSec6_2_rewriteStep p)).trans (exSec6_2_rewriteStep_length_le p)

/-- Lemma `\ref{rewriting}`: starting from any `(u, b) : List (Fin 3) × Fin 2`, iterating
`exSec6_2_rewriteStep` eventually reaches and stays at `([], 1)`. -/
theorem exSec6_2_rewriting (p : List (Fin 3) × Fin 2) :
    ∃ m : ℕ, ∀ n ≥ m, exSec6_2_rewriteStep^[n] p = ([], 1) := by
  suffices h : ∀ L : ℕ, ∀ q : List (Fin 3) × Fin 2, q.1.length ≤ L →
      ∃ m : ℕ, ∀ n ≥ m, exSec6_2_rewriteStep^[n] q = ([], 1) from h p.1.length p le_rfl
  intro L
  induction L with
  | zero =>
    intro q hq
    have hnil : q.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rcases q with ⟨w, b⟩; dsimp only at hnil; subst hnil
    refine ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one, exSec6_2_rewriteStep_nil]
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, exSec6_2_rewriteStep_nil]
  | succ L ih =>
    intro q hq
    by_cases hdrop : ∃ k : ℕ, (exSec6_2_rewriteStep^[k] q).1.length ≤ L
    · obtain ⟨k, hk⟩ := hdrop; obtain ⟨m, hm⟩ := ih (exSec6_2_rewriteStep^[k] q) hk
      refine ⟨k + m, fun n hn ↦ ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_assoc, add_comm k (m + r), Function.iterate_add_apply]; exact hm (m + r) (by omega)
    · push Not at hdrop
      have hlen_eq : ∀ k : ℕ, (exSec6_2_rewriteStep^[k] q).1.length = L + 1 := fun k ↦
        le_antisymm ((exSec6_2_rewriteStep_iterate_length_le k q).trans hq) (hdrop k)
      have hstep3 : ∀ s : List (Fin 3) × Fin 2,
          s.1.length = L + 1 → (exSec6_2_rewriteStep s).1.length = L + 1 →
          ∃ u : List (Fin 3), s = (u ++ [2], 0) := by
        intro ⟨w, b⟩ hw1 hw2
        cases hs : exSec6_2_splitLast w with
        | none => rw [exSec6_2_splitLast_eq_none hs] at hw1; simp at hw1
        | some ua =>
          obtain ⟨u, a⟩ := ua; obtain rfl := exSec6_2_splitLast_eq_some hs
          have hu_len : u.length = L := by simp at hw1; omega
          rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
            rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
          all_goals try (simp [hu_len] at hw2; done)
          exact ⟨u, rfl⟩
      obtain ⟨u₀, hu₀⟩ := hstep3 q (hlen_eq 0) (by simpa [Function.iterate_one] using hlen_eq 1)
      have horb : ∀ k : ℕ,
          exSec6_2_rewriteStep^[k] q = (exSec6_2_wordStep^[k] (u₀ ++ [2]), 0) := by
        intro k
        induction k with
        | zero => exact hu₀
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk]
          have hsucc : (exSec6_2_rewriteStep (exSec6_2_rewriteStep^[k] q)).1.length = L + 1 := by
            have h := hlen_eq (k + 1); rw [Function.iterate_succ_apply'] at h; exact h
          obtain ⟨uk, huk⟩ := hstep3 (exSec6_2_rewriteStep^[k] q) (hlen_eq k) hsucc
          rw [ihk] at huk; obtain ⟨huk1, _⟩ := Prod.mk.inj huk
          rw [huk1, exSec6_2_rewriteStep_rule3, ← huk1, Function.iterate_succ_apply']
      obtain ⟨m, hm⟩ := exSec6_2_regle3 u₀
      have hsucc_m : (exSec6_2_rewriteStep (exSec6_2_rewriteStep^[m] q)).1.length = L + 1 := by
        have h := hlen_eq (m + 1); rw [Function.iterate_succ_apply'] at h; exact h
      obtain ⟨um, hum⟩ := hstep3 (exSec6_2_rewriteStep^[m] q) (hlen_eq m) hsucc_m
      rw [horb m, hm m le_rfl] at hum; obtain ⟨hum1, _⟩ := Prod.mk.inj hum
      have hum_len : um.length = u₀.length := by
        have hlen := congrArg List.length hum1; simp at hlen; omega
      have hcontra := congrArg (fun l : List (Fin 3) ↦ l[u₀.length]?) hum1
      rw [List.getElem?_replicate, ite_eq_left (by omega),
        List.getElem?_append_right (by omega), hum_len, Nat.sub_self] at hcontra
      simp at hcontra

end Rewriting

end Papers.arxiv_1107_5228

end
