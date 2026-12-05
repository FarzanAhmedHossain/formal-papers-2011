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

public import Papers.arxiv_1107_5228.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Injectivity and Surjectivity: Structural Implications for Non-Uniform Cellular Automata

This module formalizes Section 5.1 ("Injectivity and surjectivity: structural implications") of
*Non-Uniform Cellular Automata: classes, dynamics, and decidability* (`arXiv:1107.5228v1`) by
Alberto Dennunzio, Enrico Formenti, and Julien Provillard under standard Lean axioms.

## Main declarations

* **Compactness block-preimage characterization and Hedlund's Diamond Lemma**:
  `surjective_caGlobalRule_iff_forall_pos_block`, `surjective_caGlobalRule_iff_forall_block`,
  `exists_diamond_of_not_surjective_caGlobalRule`, and
  `exists_aFinite_diamond_configs_of_not_surjective_caGlobalRule`.
* **Structural implications for period-`1` `pν-CA` (`\ref{prop:injsurj}`)**:
  `pnuCA_periodOne_default_surjective_of_surjective`,
  `pnuCA_periodOne_default_surjective_of_injective_isAFinite`,
  `pnuCA_periodOne_default_surjective_of_forall_injective_isAFinite`, and
  `pnuCA_periodOne_default_surjective_of_injective`.
* **Garden-of-Eden and default-rule injectivity for `dν-CA` (Proposition 5.4)**:
  `dnuCA_default_injective_of_injective`, `dnuCA_surjective_of_injective`, and
  `dnuCA_default_injective_and_surjective_of_injective`.

## Source correspondence

Corresponds to Section 5.1 (lines 924–980) of `latajou.tex`
(`arXiv:1107.5228v1`):

* Surjectivity of right and left default rules of a period-`1` `pν-CA` from surjectivity,
  injectivity, or injectivity on `a`-finite configurations:
  `pnuCA_periodOne_default_surjective_of_surjective`,
  `pnuCA_periodOne_default_surjective_of_injective`,
  `pnuCA_periodOne_default_surjective_of_injective_isAFinite`,
  `pnuCA_periodOne_default_surjective_of_forall_injective_isAFinite`.
* Injectivity of the default rule and surjectivity of any injective `dν-CA`:
  `dnuCA_default_injective_of_injective`, `dnuCA_surjective_of_injective`,
  `dnuCA_default_injective_and_surjective_of_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1107_5228

/-! ### Block preimages and Hedlund's Diamond Lemma for classical CA -/

section DiamondLemma

private def slideBlock {A : Type*} (r : ℕ) (rule : (Fin (2 * r + 1) → A) → A)
    {n : ℕ} (u : Fin (n + 2 * r) → A) : Fin n → A :=
  fun i ↦ rule fun k ↦ u ⟨i.1 + k.1, by omega⟩

private lemma wordRule_ofFn_eq_ofFn_slideBlock {A : Type*} (r : ℕ)
    (rule : (Fin (2 * r + 1) → A) → A) {n : ℕ} (u : Fin (n + 2 * r) → A) :
    wordRule r rule (List.ofFn u) = List.ofFn (slideBlock r rule u) := by
  by_cases hn : n = 0
  · subst hn
    have hle : (List.ofFn u).length ≤ 2 * r := by simp
    rw [wordRule_def, dite_eq_left hle]; simp
  · refine List.ext_getElem (by rw [wordRule_length]; simp) fun i hi1 _ ↦ ?_
    rw [wordRule_getElem r rule (List.ofFn u) i hi1, List.getElem_ofFn]
    simp only [slideBlock, List.getElem_ofFn]

private lemma ofFn_inj {A : Type*} {n : ℕ} {u₁ u₂ : Fin n → A}
    (h : List.ofFn u₁ = List.ofFn u₂) : u₁ = u₂ := by
  funext i
  have heq : (List.ofFn u₁)[i.1]'(by simp) = (List.ofFn u₂)[i.1]'(by simp) := by simp [h]
  simpa only [List.getElem_ofFn] using heq

private def pasteWord {A : Type*} (a : A) {L : ℕ} (u : Fin L → A) (s₀ : ℤ) (i : ℤ) : A :=
  if h : 0 ≤ i - s₀ ∧ i - s₀ < (L : ℤ) then u ⟨(i - s₀).natAbs, by omega⟩ else a

private lemma pasteWord_add_nat {A : Type*} (a : A) {L : ℕ} (u : Fin L → A) (s₀ : ℤ)
    (j : Fin L) : pasteWord a u s₀ (s₀ + (j.1 : ℤ)) = u j := by
  have h : 0 ≤ (s₀ + (j.1 : ℤ)) - s₀ ∧ (s₀ + (j.1 : ℤ)) - s₀ < (L : ℤ) := by omega
  simp only [pasteWord, dite_eq_left h]
  exact congrArg u (Fin.ext (by dsimp only; omega))

private lemma pasteWord_mem_cylinder {A : Type*} (a : A) {L : ℕ} (u : Fin L → A) (s₀ : ℤ) :
    pasteWord a u s₀ ∈ cylinder u s₀ :=
  mem_cylinder_iff.mpr fun j ↦ pasteWord_add_nat a u s₀ j

private lemma pasteWord_outside {A : Type*} (a : A) {L : ℕ} (u : Fin L → A) (s₀ : ℤ) {i : ℤ}
    (hi : i < s₀ ∨ s₀ + (L : ℤ) ≤ i) : pasteWord a u s₀ i = a := by
  have h : ¬ (0 ≤ i - s₀ ∧ i - s₀ < (L : ℤ)) := by omega
  simp only [pasteWord, dite_eq_right h]

private lemma isAFinite_pasteWord {A : Type*} (a : A) {L : ℕ} (u : Fin L → A) (s₀ : ℤ) :
    IsAFinite a (pasteWord a u s₀) := by
  refine ⟨s₀.natAbs + L, fun i hi ↦ pasteWord_outside a u s₀ ?_⟩
  rcases Int.natAbs_eq s₀ with hs | hs <;> rw [lt_abs] at hi <;> omega

private lemma exists_preimage_block_of_surjective_at {A : Type*} {G : (ℤ → A) → (ℤ → A)}
    (hsurj : Function.Surjective G) {r m : ℕ} (hm : 0 < m)
    (rule : (Fin (2 * r + 1) → A) → A) (s₀ : ℤ)
    (hloc : ∀ (x : ℤ → A) (idx : Fin m),
      G x (s₀ + (idx.1 : ℤ)) = rule (Dynamics.twoSidedWindow r x (s₀ + (idx.1 : ℤ))))
    (w : Fin m → A) :
    ∃ v : Fin (m + 2 * r) → A, wordRule r rule (List.ofFn v) = List.ofFn w := by
  obtain ⟨x, hx⟩ := hsurj (pasteWord (w ⟨0, hm⟩) w s₀)
  let v : Fin (m + 2 * r) → A := fun j ↦ x (s₀ - (r : ℤ) + (j.1 : ℤ))
  refine ⟨v, ?_⟩
  rw [wordRule_ofFn_eq_ofFn_slideBlock]
  refine congrArg List.ofFn (funext fun idx ↦ ?_)
  have hval := (hloc x idx).symm.trans (congrFun hx (s₀ + (idx.1 : ℤ)))
  have hwin : Dynamics.twoSidedWindow r x (s₀ + (idx.1 : ℤ)) =
      fun j : Fin (2 * r + 1) ↦ v ⟨idx.1 + j.1, by omega⟩ := funext fun j ↦ by
    simp only [Dynamics.twoSidedWindow_apply, v]
    exact congrArg x (by push_cast; ring)
  rw [hwin] at hval
  exact hval.trans (pasteWord_add_nat (w ⟨0, hm⟩) w s₀ idx)

/-- Over a finite alphabet `A`, `caGlobalRule f` is surjective if and only if every nonempty target
word `w : Fin m → A` (`0 < m`) admits a preimage word `v : Fin (m + 2 * f.radius) → A` under
`wordRule f.radius f.rule`. -/
theorem surjective_caGlobalRule_iff_forall_pos_block {A : Type*} [Finite A] (f : LocalRule A) :
    Function.Surjective (caGlobalRule f) ↔
      ∀ (m : ℕ), 0 < m → ∀ w : Fin m → A, ∃ v : Fin (m + 2 * f.radius) → A,
        wordRule f.radius f.rule (List.ofFn v) = List.ofFn w := by
  classical
  refine ⟨fun hsurj m hm w ↦ exists_preimage_block_of_surjective_at hsurj hm f.rule 0
    (fun _ _ ↦ rfl) w, fun hblock y ↦ ?_⟩
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let T : ℕ → Set (ℤ → A) := fun n ↦
    { x : ℤ → A | ∀ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), caGlobalRule f x i = y i }
  have htd : ∀ n : ℕ, T (n + 1) ⊆ T n := fun n x hx i hi ↦ by
    rw [Finset.mem_Icc] at hi; exact hx i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have htn : ∀ n : ℕ, (T n).Nonempty := fun n ↦ by
    let m : ℕ := 2 * n + 1
    let w : Fin m → A := fun j ↦ y (-(n : ℤ) + (j.1 : ℤ))
    obtain ⟨v, hv⟩ := hblock m (by omega) w
    have hslide : slideBlock f.radius f.rule v = w :=
      ofFn_inj ((wordRule_ofFn_eq_ofFn_slideBlock f.radius f.rule v).symm.trans hv)
    refine ⟨pasteWord (y 0) v (-(n : ℤ) - (f.radius : ℤ)), fun i hi ↦ ?_⟩
    rw [Finset.mem_Icc] at hi
    let idx : Fin m := ⟨(i + (n : ℤ)).natAbs, by omega⟩
    have hidx : (idx.1 : ℤ) = i + (n : ℤ) := Int.natAbs_of_nonneg (by omega)
    have hw_idx : w idx = y i := congrArg y (by omega)
    rw [← hw_idx, ← congrFun hslide idx, caGlobalRule_apply]
    dsimp only [slideBlock]; congr 1; funext k
    simp only [Dynamics.twoSidedWindow_apply]
    have hpos : i - (f.radius : ℤ) + (k.1 : ℤ) =
        (-(n : ℤ) - (f.radius : ℤ)) + ((idx.1 + k.1 : ℕ) : ℤ) := by push_cast; omega
    rw [hpos]
    exact pasteWord_add_nat (y 0) v (-(n : ℤ) - (f.radius : ℤ)) ⟨idx.1 + k.1, by omega⟩
  have htcl : ∀ n : ℕ, IsClosed (T n) := fun n ↦ by
    have heq : T n = ⋂ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (fun x : ℤ → A ↦ caGlobalRule f x i) ⁻¹' {y i} := by ext x; simp [T]
    rw [heq]
    exact isClosed_biInter fun i _ ↦
      (isClosed_discrete _).preimage ((continuous_apply i).comp (continuous_caGlobalRule f))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    htd htn (htcl 0).isCompact htcl
  refine ⟨x, funext fun i ↦ Set.mem_iInter.mp hx i.natAbs i ?_⟩
  rw [Finset.mem_Icc]; rcases Int.natAbs_eq i with h | h <;> omega

/-- Over a finite nonempty alphabet `A`, `caGlobalRule f` is surjective if and only if every target
word `w : Fin m → A` of any length `m : ℕ` admits a preimage word `v : Fin (m + 2 * f.radius) → A`
under `wordRule f.radius f.rule`. -/
theorem surjective_caGlobalRule_iff_forall_block {A : Type*} [Finite A] [Nonempty A]
    (f : LocalRule A) :
    Function.Surjective (caGlobalRule f) ↔
      ∀ (m : ℕ) (w : Fin m → A), ∃ v : Fin (m + 2 * f.radius) → A,
        wordRule f.radius f.rule (List.ofFn v) = List.ofFn w := by
  rw [surjective_caGlobalRule_iff_forall_pos_block]
  refine ⟨fun h m w ↦ ?_, fun h m _ w ↦ h m w⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    exact ⟨fun _ ↦ a₀, by rw [wordRule_ofFn_eq_ofFn_slideBlock]; simp⟩
  · exact h m hm w

private def padMidBlocks {A : Type*} (a : A) (r K S : ℕ) (hS : 0 < S) (mid : Fin K → Fin S → A)
    (j : Fin (K * S + 4 * r)) : A :=
  if h1 : j.1 < 2 * r then a
  else if h2 : j.1 < 2 * r + K * S then
    mid ⟨(j.1 - 2 * r) / S, (Nat.div_lt_iff_lt_mul hS).mpr (by omega)⟩
      ⟨(j.1 - 2 * r) % S, Nat.mod_lt _ hS⟩
  else a

private lemma padMidBlocks_mid {A : Type*} (a : A) (r K S : ℕ) (hS : 0 < S)
    (mid : Fin K → Fin S → A) (t : Fin K) (s : Fin S) :
    padMidBlocks a r K S hS mid ⟨2 * r + S * t.1 + s.1, by
      have := t.2; have := s.2; nlinarith⟩ = mid t s := by
  have h1 : ¬ (2 * r + S * t.1 + s.1 < 2 * r) := by omega
  have h2 : 2 * r + S * t.1 + s.1 < 2 * r + K * S := by have := t.2; have := s.2; nlinarith
  simp only [padMidBlocks, dite_eq_right h1, dite_eq_left h2]
  have hsub : 2 * r + S * t.1 + s.1 - 2 * r = S * t.1 + s.1 := by omega
  have hdiv : (2 * r + S * t.1 + s.1 - 2 * r) / S = t.1 := by
    rw [hsub, Nat.mul_add_div hS, Nat.div_eq_of_lt s.2, Nat.add_zero]
  have hmod : (2 * r + S * t.1 + s.1 - 2 * r) % S = s.1 := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  have ht_eq : (⟨(2 * r + S * t.1 + s.1 - 2 * r) / S,
      (Nat.div_lt_iff_lt_mul hS).mpr (by omega)⟩ : Fin K) = t := Fin.ext hdiv
  have hs_eq : (⟨(2 * r + S * t.1 + s.1 - 2 * r) % S, Nat.mod_lt _ hS⟩ : Fin S) = s :=
    Fin.ext hmod
  simp only [ht_eq, hs_eq]

private lemma padMidBlocks_injective {A : Type*} (a : A) (r K S : ℕ) (hS : 0 < S) :
    Function.Injective (padMidBlocks a r K S hS) := fun mid₁ mid₂ h ↦ by
  funext t s
  have hj := congrFun h ⟨2 * r + S * t.1 + s.1, by have := t.2; have := s.2; nlinarith⟩
  rwa [padMidBlocks_mid, padMidBlocks_mid] at hj

/-- **Hedlund's Diamond Lemma**: if `caGlobalRule f` is not surjective over a finite alphabet `A`,
then `A` is nontrivial and for every symbol `a : A` there exist `L > 4 * f.radius` and two distinct
words `u₁ ≠ u₂` of length `L` padded by `a^{2 * f.radius}` at both ends that have the exact same
image under `wordRule f.radius f.rule`. -/
theorem exists_diamond_of_not_surjective_caGlobalRule {A : Type*} [Finite A] {f : LocalRule A}
    (hnsurj : ¬ Function.Surjective (caGlobalRule f)) :
    Nontrivial A ∧
      ∀ a : A, ∃ (L : ℕ) (u₁ u₂ : Fin L → A),
        4 * f.radius < L ∧ u₁ ≠ u₂ ∧
        (∀ j : Fin L, j.1 < 2 * f.radius → u₁ j = a ∧ u₂ j = a) ∧
        (∀ j : Fin L, L - 2 * f.radius ≤ j.1 → u₁ j = a ∧ u₂ j = a) ∧
        wordRule f.radius f.rule (List.ofFn u₁) =
          wordRule f.radius f.rule (List.ofFn u₂) := by
  classical
  let _ := Fintype.ofFinite A
  have hnontriv : Nontrivial A := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnsurj fun y ↦ ⟨y, funext fun _ ↦ Subsingleton.elim _ _⟩
  refine ⟨hnontriv, fun a ↦ ?_⟩
  have hnot_all : ¬ ∀ (m : ℕ), 0 < m → ∀ w : Fin m → A, ∃ v : Fin (m + 2 * f.radius) → A,
      wordRule f.radius f.rule (List.ofFn v) = List.ofFn w :=
    fun hall ↦ hnsurj ((surjective_caGlobalRule_iff_forall_pos_block f).mpr hall)
  push Not at hnot_all
  obtain ⟨m, hm, B, hB⟩ := hnot_all
  have hB_slide : ∀ v : Fin (m + 2 * f.radius) → A, slideBlock f.radius f.rule v ≠ B :=
    fun v hv ↦ hB v ((wordRule_ofFn_eq_ofFn_slideBlock f.radius f.rule v).trans
      (congrArg List.ofFn hv))
  let r : ℕ := f.radius
  let S : ℕ := m + 2 * r
  have hS_pos : 0 < S := by omega
  let q : ℕ := Fintype.card A
  have hq_ge : 2 ≤ q := Fintype.one_lt_card
  have hqS_ge : 2 ≤ q ^ S := (by simp [hq_ge] : 2 ≤ q ^ 1).trans
    (Nat.pow_le_pow_right (by omega) hS_pos)
  have hratio_lt : ((q ^ S - 1 : ℕ) : ℝ) / ((q ^ S : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact Nat.cast_lt.mpr (by omega)
  have hq2r_pos : (0 : ℝ) < ((q ^ (2 * r) : ℕ) : ℝ) := by
    have : 0 < q ^ (2 * r) := Nat.pow_pos (by omega)
    positivity
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hq2r_pos) hratio_lt
  let K : ℕ := K₀ + 1
  have hpow_lt : (((q ^ S - 1 : ℕ) : ℝ) / ((q ^ S : ℕ) : ℝ)) ^ K <
      1 / ((q ^ (2 * r) : ℕ) : ℝ) :=
    (pow_le_pow_of_le_one (by positivity) hratio_lt.le (Nat.le_succ K₀)).trans_lt hK₀
  have hcard_ineq : q ^ (2 * r) * (q ^ S - 1) ^ K < (q ^ S) ^ K := by
    have hqS_pos : (0 : ℝ) < ((q ^ S : ℕ) : ℝ) ^ K := by
      have : 0 < q ^ S := by omega
      positivity
    rw [div_pow, div_lt_iff₀ hqS_pos, one_div, lt_inv_mul_iff₀ hq2r_pos] at hpow_lt
    exact_mod_cast hpow_lt
  let ValidOut := { w : Fin (K * S + 2 * r) → A //
    ∀ t : Fin K, (fun i : Fin m ↦ w ⟨2 * r + S * t.1 + i.1, by
      have := t.2; have := i.2; dsimp [S] at *; nlinarith⟩) ≠ B }
  let Cod := (Fin (2 * r) → A) × (Fin K → { u : Fin m → A // u ≠ B } × (Fin (2 * r) → A))
  let enc : ValidOut → Cod := fun w ↦
    (fun j ↦ w.1 ⟨j.1, by omega⟩,
     fun t ↦ (⟨fun i ↦ w.1 ⟨2 * r + S * t.1 + i.1, by
        have := t.2; have := i.2; dsimp [S] at *; nlinarith⟩, w.2 t⟩,
      fun j ↦ w.1 ⟨2 * r + S * t.1 + m + j.1, by
        have := t.2; have := j.2; dsimp [S] at *; nlinarith⟩))
  have henc_inj : Function.Injective enc := fun w₁ w₂ heq ↦ by
    ext idx
    have hp1 := congrArg Prod.fst heq
    have hp2 := congrArg Prod.snd heq
    by_cases h1 : idx.1 < 2 * r
    · exact congrFun hp1 ⟨idx.1, h1⟩
    · let t_nat : ℕ := (idx.1 - 2 * r) / S
      let rem : ℕ := (idx.1 - 2 * r) % S
      have ht_lt : t_nat < K := (Nat.div_lt_iff_lt_mul hS_pos).mpr (by omega)
      have hrem_lt : rem < S := Nat.mod_lt _ hS_pos
      have hdecomp : idx.1 = 2 * r + S * t_nat + rem := by
        have hdm := Nat.div_add_mod (idx.1 - 2 * r) S; dsimp [t_nat, rem]; omega
      have hblock_t := congrFun hp2 ⟨t_nat, ht_lt⟩
      by_cases hrem_m : rem < m
      · have hval := congrFun (congrArg (fun p ↦ p.1.1) hblock_t) ⟨rem, hrem_m⟩
        dsimp only [enc] at hval
        have hidx : (⟨2 * r + S * t_nat + rem, by omega⟩ : Fin (K * S + 2 * r)) = idx :=
          Fin.ext hdecomp.symm
        simpa only [hidx] using hval
      · have hval := congrFun (congrArg Prod.snd hblock_t) ⟨rem - m, by dsimp [S] at hrem_lt; omega⟩
        dsimp only [enc] at hval
        have hidx : (⟨2 * r + S * t_nat + m + (rem - m), by omega⟩ : Fin (K * S + 2 * r)) = idx :=
          Fin.ext (by dsimp only; omega)
        simpa only [hidx] using hval
  have hcard_sub : Fintype.card { u : Fin m → A // u ≠ B } ≤ q ^ m - 1 := by
    have hlt := Fintype.card_subtype_lt (p := fun u : Fin m → A ↦ u ≠ B) (x := B) (by simp)
    have hfm : Fintype.card (Fin m → A) = q ^ m := by simp [q]
    omega
  have hcard_cod : Fintype.card Cod ≤ q ^ (2 * r) * (q ^ S - 1) ^ K := by
    have h1 : Fintype.card Cod =
        q ^ (2 * r) * (Fintype.card { u : Fin m → A // u ≠ B } * q ^ (2 * r)) ^ K := by
      simp [Cod, q]
    rw [h1]
    have hstep : Fintype.card { u : Fin m → A // u ≠ B } * q ^ (2 * r) ≤ q ^ S - 1 := by
      have hmul_le := Nat.mul_le_mul_right (q ^ (2 * r)) hcard_sub
      have h2r_pos : 1 ≤ q ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
      have hexp : (q ^ m - 1) * q ^ (2 * r) = q ^ S - q ^ (2 * r) := by
        rw [Nat.sub_mul, one_mul, ← pow_add]
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep K)
  have hcard_valid : Fintype.card ValidOut < Fintype.card (Fin K → Fin S → A) := by
    have hle := (Fintype.card_le_of_injective enc henc_inj).trans hcard_cod
    have hdom : Fintype.card (Fin K → Fin S → A) = (q ^ S) ^ K := by simp [q]
    rw [hdom]; exact hle.trans_lt hcard_ineq
  let outMap : (Fin K → Fin S → A) → ValidOut := fun mid ↦
    ⟨slideBlock r f.rule (fun j : Fin ((K * S + 2 * r) + 2 * r) ↦
        padMidBlocks a r K S hS_pos mid ⟨j.1, by omega⟩),
     fun t ↦ by
      have heq_sub : (fun i : Fin m ↦
          slideBlock r f.rule (fun j : Fin ((K * S + 2 * r) + 2 * r) ↦
            padMidBlocks a r K S hS_pos mid ⟨j.1, by omega⟩)
            ⟨2 * r + S * t.1 + i.1, by have := t.2; have := i.2; dsimp [S] at *; nlinarith⟩)
          = slideBlock r f.rule (mid t) := funext fun i ↦ by
        dsimp only [slideBlock]; congr 1; funext k
        have hik : i.1 + k.1 < S := by have := i.2; have := k.2; dsimp [S]; omega
        simpa only [Nat.add_assoc] using
          padMidBlocks_mid a r K S hS_pos mid t ⟨i.1 + k.1, hik⟩
      rw [heq_sub]; exact hB_slide (mid t)⟩
  obtain ⟨mid₁, mid₂, hmid_ne, hout_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt outMap hcard_valid
  let L : ℕ := K * S + 4 * r
  let u₁ : Fin L → A := padMidBlocks a r K S hS_pos mid₁
  let u₂ : Fin L → A := padMidBlocks a r K S hS_pos mid₂
  have hKS_pos : 0 < K * S := Nat.mul_pos (by dsimp [K]; omega) hS_pos
  refine ⟨L, u₁, u₂, by dsimp [L, r]; omega,
    fun heq ↦ hmid_ne (padMidBlocks_injective a r K S hS_pos heq),
    fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · have hj' : j.1 < 2 * r := hj
    simp only [u₁, u₂, padMidBlocks, dite_eq_left hj', and_self]
  · have h1 : ¬ (j.1 < 2 * r) := by dsimp [L, r] at hj ⊢; omega
    have h2 : ¬ (j.1 < 2 * r + K * S) := by dsimp [L, r] at hj ⊢; omega
    simp only [u₁, u₂, padMidBlocks, dite_eq_right h1, dite_eq_right h2, and_self]
  · let u₁' : Fin ((K * S + 2 * r) + 2 * r) → A := fun j ↦ u₁ ⟨j.1, by dsimp [L]; omega⟩
    let u₂' : Fin ((K * S + 2 * r) + 2 * r) → A := fun j ↦ u₂ ⟨j.1, by dsimp [L]; omega⟩
    have hl₁ : List.ofFn u₁ = List.ofFn u₁' := List.ext_getElem (by simp [L]; omega) (by simp [u₁'])
    have hl₂ : List.ofFn u₂ = List.ofFn u₂' := List.ext_getElem (by simp [L]; omega) (by simp [u₂'])
    rw [hl₁, hl₂]; change wordRule r f.rule (List.ofFn u₁') = wordRule r f.rule (List.ofFn u₂')
    rw [wordRule_ofFn_eq_ofFn_slideBlock, wordRule_ofFn_eq_ofFn_slideBlock]
    exact congrArg List.ofFn (congrArg Subtype.val hout_eq)

/-- Configuration-level corollary of Hedlund's Diamond Lemma: if `caGlobalRule f` is not surjective
over a finite alphabet `A`, then for every `a : A` and placement map `s₀ : ℤ → ℤ` there exist
`L > 4 * f.radius`, words `u₁ ≠ u₂` of length `L`, and distinct `a`-finite configurations
`x₁ ∈ cylinder u₁ (s₀ L)` and `x₂ ∈ cylinder u₂ (s₀ L)` agreeing with `a` outside
`[s₀ L + 2 * f.radius, s₀ L + L - 2 * f.radius)` with `caGlobalRule f x₁ = caGlobalRule f x₂`. -/
theorem exists_aFinite_diamond_configs_of_not_surjective_caGlobalRule {A : Type*} [Finite A]
    {f : LocalRule A} (hnsurj : ¬ Function.Surjective (caGlobalRule f)) (a : A)
    (s₀ : ℤ → ℤ := id) :
    ∃ (L : ℕ) (u₁ u₂ : Fin L → A),
      4 * f.radius < L ∧ u₁ ≠ u₂ ∧
      ∃ x₁ x₂ : ℤ → A,
        x₁ ∈ cylinder u₁ (s₀ (L : ℤ)) ∧ x₂ ∈ cylinder u₂ (s₀ (L : ℤ)) ∧
        x₁ ≠ x₂ ∧ IsAFinite a x₁ ∧ IsAFinite a x₂ ∧
        (∀ i : ℤ, i < s₀ (L : ℤ) + 2 * (f.radius : ℤ) ∨
            s₀ (L : ℤ) + (L : ℤ) - 2 * (f.radius : ℤ) ≤ i → x₁ i = a ∧ x₂ i = a) ∧
        caGlobalRule f x₁ = caGlobalRule f x₂ := by
  obtain ⟨_, hdiam⟩ := exists_diamond_of_not_surjective_caGlobalRule hnsurj
  obtain ⟨L, u₁, u₂, hL, hne, hleft, hright, hword⟩ := hdiam a
  let pos : ℤ := s₀ (L : ℤ)
  let x₁ : ℤ → A := pasteWord a u₁ pos
  let x₂ : ℤ → A := pasteWord a u₂ pos
  have hx_ne : x₁ ≠ x₂ := fun hxe ↦ hne (funext fun j ↦
    (pasteWord_add_nat a u₁ pos j).symm.trans
      ((congrFun hxe (pos + (j.1 : ℤ))).trans (pasteWord_add_nat a u₂ pos j)))
  have hout_a : ∀ i : ℤ, i < pos + 2 * (f.radius : ℤ) ∨ pos + (L : ℤ) - 2 * (f.radius : ℤ) ≤ i →
      x₁ i = a ∧ x₂ i = a := fun i hi ↦ by
    by_cases hin : 0 ≤ i - pos ∧ i - pos < (L : ℤ)
    · let j : Fin L := ⟨(i - pos).natAbs, by omega⟩
      have hij : i = pos + (j.1 : ℤ) := by dsimp [j]; omega
      rw [hij]
      change pasteWord a u₁ pos (pos + (j.1 : ℤ)) = a ∧ pasteWord a u₂ pos (pos + (j.1 : ℤ)) = a
      rw [pasteWord_add_nat, pasteWord_add_nat]
      rcases hi with hi | hi
      · exact hleft j (by omega)
      · exact hright j (by omega)
    · exact ⟨pasteWord_outside a u₁ pos (by omega), pasteWord_outside a u₂ pos (by omega)⟩
  refine ⟨L, u₁, u₂, hL, hne, x₁, x₂, pasteWord_mem_cylinder a u₁ pos,
    pasteWord_mem_cylinder a u₂ pos, hx_ne, isAFinite_pasteWord a u₁ pos,
    isAFinite_pasteWord a u₂ pos, hout_a, funext fun i ↦ ?_⟩
  by_cases h1 : i < pos + (f.radius : ℤ)
  · refine Dynamics.twoSidedCA_apply_congr f.radius f.rule fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact (hout_a j (Or.inl (by omega))).1.trans (hout_a j (Or.inl (by omega))).2.symm
  · by_cases h2 : pos + (L : ℤ) - (f.radius : ℤ) ≤ i
    · refine Dynamics.twoSidedCA_apply_congr f.radius f.rule fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      exact (hout_a j (Or.inr (by omega))).1.trans (hout_a j (Or.inr (by omega))).2.symm
    · let u₁' : Fin ((L - 2 * f.radius) + 2 * f.radius) → A := fun j ↦ u₁ ⟨j.1, by omega⟩
      let u₂' : Fin ((L - 2 * f.radius) + 2 * f.radius) → A := fun j ↦ u₂ ⟨j.1, by omega⟩
      have hl₁ : List.ofFn u₁ = List.ofFn u₁' := List.ext_getElem (by simp; omega) (by simp [u₁'])
      have hl₂ : List.ofFn u₂ = List.ofFn u₂' := List.ext_getElem (by simp; omega) (by simp [u₂'])
      rw [hl₁, hl₂, wordRule_ofFn_eq_ofFn_slideBlock, wordRule_ofFn_eq_ofFn_slideBlock] at hword
      let idx : Fin (L - 2 * f.radius) := ⟨(i - (pos + (f.radius : ℤ))).natAbs, by omega⟩
      have hidx : (idx.1 : ℤ) = i - (pos + (f.radius : ℤ)) := Int.natAbs_of_nonneg (by omega)
      have heval := congrFun (ofFn_inj hword) idx
      dsimp only [slideBlock, u₁', u₂'] at heval
      have hwin_eq : ∀ u : Fin L → A, Dynamics.twoSidedWindow f.radius (pasteWord a u pos) i =
          fun k : Fin (2 * f.radius + 1) ↦ u ⟨idx.1 + k.1, by omega⟩ := fun u ↦ funext fun k ↦ by
        simp only [Dynamics.twoSidedWindow_apply]
        have hpos_eq : i - (f.radius : ℤ) + (k.1 : ℤ) = pos + ((idx.1 + k.1 : ℕ) : ℤ) := by
          push_cast; omega
        rw [hpos_eq]; exact pasteWord_add_nat a u pos ⟨idx.1 + k.1, by omega⟩
      rw [caGlobalRule_apply, caGlobalRule_apply, hwin_eq u₁, hwin_eq u₂]; exact heval

end DiamondLemma

/-! ### Structural implications for period-`1` `pν-CA` and `dν-CA` -/

section PeriodOneAndDNUCA

/-- Proposition `\ref{prop:injsurj}`(1): if a period-`1` `pν-CA` `H` with right default rule `f`
and left default rule `g` is surjective, then both `caGlobalRule ⟨r, f⟩` and `caGlobalRule ⟨r, g⟩`
are surjective. -/
theorem pnuCA_periodOne_default_surjective_of_surjective {A : Type*} [Finite A]
    {H : NonUniformCA A} {k r : ℕ} {f g : (Fin (2 * r + 1) → A) → A}
    (hH : IsPNUCAWith H k r 1 (fun _ ↦ f) (fun _ ↦ g))
    (hsurj : Function.Surjective H.globalRule) :
    Function.Surjective (caGlobalRule ⟨r, f⟩) ∧ Function.Surjective (caGlobalRule ⟨r, g⟩) := by
  obtain ⟨_, hright, hleft⟩ := isPNUCAWith_iff.mp hH
  rw [surjective_caGlobalRule_iff_forall_pos_block, surjective_caGlobalRule_iff_forall_pos_block]
  refine ⟨fun m hm w ↦ exists_preimage_block_of_surjective_at hsurj hm f ((k : ℤ) + 1)
      (fun x idx ↦ by rw [NonUniformCA.globalRule_apply, hright _ (by omega)]) w,
    fun m hm w ↦ exists_preimage_block_of_surjective_at hsurj hm g (-(k : ℤ) - (m : ℤ))
      (fun x idx ↦ by rw [NonUniformCA.globalRule_apply, hleft _ (by have := idx.2; omega)]) w⟩

/-- Proposition `\ref{prop:injsurj}`(3): for any `a : A`, if a period-`1` `pν-CA` `H` with right
default rule `f` and left default rule `g` is injective on `a`-finite configurations, then both
`caGlobalRule ⟨r, f⟩` and `caGlobalRule ⟨r, g⟩` are surjective. -/
theorem pnuCA_periodOne_default_surjective_of_injective_isAFinite {A : Type*} [Finite A]
    {H : NonUniformCA A} {k r : ℕ} {f g : (Fin (2 * r + 1) → A) → A}
    (hH : IsPNUCAWith H k r 1 (fun _ ↦ f) (fun _ ↦ g)) (a : A)
    (hinj : Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ H.globalRule x.1)) :
    Function.Surjective (caGlobalRule ⟨r, f⟩) ∧ Function.Surjective (caGlobalRule ⟨r, g⟩) := by
  obtain ⟨_, hright, hleft⟩ := isPNUCAWith_iff.mp hH
  let R₀ : ℕ := (Finset.Icc (-(k : ℤ)) (k : ℤ)).sup fun i ↦ (H.localRule i).radius
  have hR₀ : ∀ m ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ((H.localRule m).radius : ℤ) ≤ (R₀ : ℤ) :=
    fun m hm ↦ Int.ofNat_le.mpr (Finset.le_sup (f := fun n ↦ (H.localRule n).radius) hm)
  refine ⟨?_, ?_⟩
  · by_contra hnsurj
    obtain ⟨L, u₁, u₂, _, _, x₁, x₂, _, _, hx_ne, hfin₁, hfin₂, hout, hca_eq⟩ :=
      exists_aFinite_diamond_configs_of_not_surjective_caGlobalRule hnsurj a
        (fun _ ↦ (k : ℤ) + (R₀ : ℤ) + (r : ℤ) + 1)
    dsimp only at hout
    refine hx_ne (congrArg Subtype.val (@hinj ⟨x₁, hfin₁⟩ ⟨x₂, hfin₂⟩ (funext fun i ↦ ?_)))
    dsimp only
    by_cases hik : (k : ℤ) < i
    · rw [NonUniformCA.globalRule_apply, NonUniformCA.globalRule_apply, hright i hik]
      exact congrFun hca_eq i
    · refine H.globalRule_apply_congr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_lt : j < (k : ℤ) + (R₀ : ℤ) + (r : ℤ) + 1 + 2 * (r : ℤ) := by
        by_cases hneg : i < -(k : ℤ)
        · rw [hleft i hneg] at hj; dsimp only at hj; omega
        · have := hR₀ i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
      exact (hout j (Or.inl hj_lt)).1.trans (hout j (Or.inl hj_lt)).2.symm
  · by_contra hnsurj
    obtain ⟨L, u₁, u₂, _, _, x₁, x₂, _, _, hx_ne, hfin₁, hfin₂, hout, hca_eq⟩ :=
      exists_aFinite_diamond_configs_of_not_surjective_caGlobalRule hnsurj a
        (fun Lz ↦ -(k : ℤ) - (R₀ : ℤ) - (r : ℤ) - Lz - 1)
    dsimp only at hout
    refine hx_ne (congrArg Subtype.val (@hinj ⟨x₁, hfin₁⟩ ⟨x₂, hfin₂⟩ (funext fun i ↦ ?_)))
    dsimp only
    by_cases hik : i < -(k : ℤ)
    · rw [NonUniformCA.globalRule_apply, NonUniformCA.globalRule_apply, hleft i hik]
      exact congrFun hca_eq i
    · refine H.globalRule_apply_congr fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_ge : -(k : ℤ) - (R₀ : ℤ) - (r : ℤ) - (L : ℤ) - 1 + (L : ℤ) - 2 * (r : ℤ) ≤ j := by
        by_cases hpos : (k : ℤ) < i
        · rw [hright i hpos] at hj; dsimp only at hj; omega
        · have := hR₀ i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
      exact (hout j (Or.inr hj_ge)).1.trans (hout j (Or.inr hj_ge)).2.symm

/-- Corollary of `pnuCA_periodOne_default_surjective_of_injective_isAFinite` quantified over all
background symbols `a : A` without requiring an explicit `Nonempty A` witness. -/
theorem pnuCA_periodOne_default_surjective_of_forall_injective_isAFinite {A : Type*} [Finite A]
    {H : NonUniformCA A} {k r : ℕ} {f g : (Fin (2 * r + 1) → A) → A}
    (hH : IsPNUCAWith H k r 1 (fun _ ↦ f) (fun _ ↦ g))
    (hinj : ∀ a : A,
      Function.Injective (fun x : { x : ℤ → A // IsAFinite a x } ↦ H.globalRule x.1)) :
    Function.Surjective (caGlobalRule ⟨r, f⟩) ∧ Function.Surjective (caGlobalRule ⟨r, g⟩) := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a⟩⟩
  · exact ⟨fun y ↦ isEmptyElim (y 0), fun y ↦ isEmptyElim (y 0)⟩
  · exact pnuCA_periodOne_default_surjective_of_injective_isAFinite hH a (hinj a)

/-- Proposition `\ref{prop:injsurj}`(2): if a period-`1` `pν-CA` `H` with right default rule `f`
and left default rule `g` is injective, then both `caGlobalRule ⟨r, f⟩` and `caGlobalRule ⟨r, g⟩`
are surjective. -/
theorem pnuCA_periodOne_default_surjective_of_injective {A : Type*} [Finite A]
    {H : NonUniformCA A} {k r : ℕ} {f g : (Fin (2 * r + 1) → A) → A}
    (hH : IsPNUCAWith H k r 1 (fun _ ↦ f) (fun _ ↦ g))
    (hinj : Function.Injective H.globalRule) :
    Function.Surjective (caGlobalRule ⟨r, f⟩) ∧ Function.Surjective (caGlobalRule ⟨r, g⟩) :=
  pnuCA_periodOne_default_surjective_of_forall_injective_isAFinite hH
    fun _ _ _ hxy ↦ Subtype.ext (hinj hxy)

private lemma isDNUCAWith_to_isPNUCAWith_periodOne {A : Type*} {H : NonUniformCA A} {k : ℕ}
    {f : LocalRule A} (hH : IsDNUCAWith H k f) :
    IsPNUCAWith H k f.radius 1 (fun _ ↦ f.rule) (fun _ ↦ f.rule) := by
  refine isPNUCAWith_iff.mpr ⟨Nat.one_pos, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [isDNUCAWith_iff.mp hH i (by rw [abs_of_pos (by omega)]; omega)]
  · rw [isDNUCAWith_iff.mp hH i (by rw [abs_of_neg (by omega)]; omega)]

/-- Proposition 5.4 (combined): for any `dν-CA` `H` over a finite alphabet `A` with default rule
`f`, injectivity of `H.globalRule` implies both injectivity of `caGlobalRule f` and surjectivity
of `H.globalRule`. -/
theorem dnuCA_default_injective_and_surjective_of_injective {A : Type*} [Finite A]
    {H : NonUniformCA A} {k : ℕ} {f : LocalRule A} (hH : IsDNUCAWith H k f)
    (hinj : Function.Injective H.globalRule) :
    Function.Injective (caGlobalRule f) ∧ Function.Surjective H.globalRule := by
  classical
  have hF_surj : Function.Surjective (caGlobalRule f) :=
    (pnuCA_periodOne_default_surjective_of_injective
      (isDNUCAWith_to_isPNUCAWith_periodOne hH) hinj).1
  have hbij : ∀ y : ℤ → A,
      let Y := { z : ℤ → A // ∀ i : ℤ, (k : ℤ) < |i| → z i = y i }
      let X := { x : ℤ → A // ∀ i : ℤ, (k : ℤ) < |i| → caGlobalRule f x i = y i }
      Function.Bijective (fun x : X ↦ (⟨H.globalRule x.1, fun i hi ↦ by
        rw [NonUniformCA.globalRule_apply, isDNUCAWith_iff.mp hH i hi]
        exact x.2 i hi⟩ : Y)) ∧
      Function.Bijective (fun x : X ↦ (⟨caGlobalRule f x.1, x.2⟩ : Y)) := by
    intro y Y X
    let I := Finset.Icc (-(k : ℤ)) (k : ℤ)
    have hY_fin : Finite Y := by
      refine Finite.of_injective (fun (z : Y) (j : I) ↦ z.1 j.1) fun z₁ z₂ heq ↦ Subtype.ext ?_
      funext i
      by_cases hi : (k : ℤ) < |i|
      · exact (z₁.2 i hi).trans (z₂.2 i hi).symm
      · exact congrFun heq ⟨i, Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hi))⟩
    let hMap : X → Y := fun x ↦ ⟨H.globalRule x.1, fun i hi ↦ by
      rw [NonUniformCA.globalRule_apply, isDNUCAWith_iff.mp hH i hi]; exact x.2 i hi⟩
    let fMap : X → Y := fun x ↦ ⟨caGlobalRule f x.1, x.2⟩
    have hh_inj : Function.Injective hMap := fun x₁ x₂ heq ↦
      Subtype.ext (hinj (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective fMap := fun z ↦ by
      obtain ⟨x, hx⟩ := hF_surj z.1
      exact ⟨⟨x, fun i hi ↦ by rw [hx]; exact z.2 i hi⟩, Subtype.ext hx⟩
    have _ : Finite X := Finite.of_injective hMap hh_inj
    let _ : Fintype Y := Fintype.ofFinite Y
    let _ : Fintype X := Fintype.ofFinite X
    have hcard := le_antisymm (Fintype.card_le_of_injective hMap hh_inj)
      (Fintype.card_le_of_surjective fMap hf_surj)
    exact ⟨(Fintype.bijective_iff_injective_and_card hMap).mpr ⟨hh_inj, hcard⟩,
      (Fintype.bijective_iff_surjective_and_card fMap).mpr ⟨hf_surj, hcard⟩⟩
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have hf_inj := (hbij (caGlobalRule f x₁)).2.1
    exact congrArg Subtype.val (@hf_inj ⟨x₁, fun _ _ ↦ rfl⟩
      ⟨x₂, fun i _ ↦ congrFun hx.symm i⟩ (Subtype.ext hx))
  · obtain ⟨x, hx⟩ := (hbij y).1.2 ⟨y, fun _ _ ↦ rfl⟩
    exact ⟨x.1, congrArg Subtype.val hx⟩

/-- Proposition 5.4(1): if a `dν-CA` `H` over a finite alphabet `A` with default rule `f` is
injective, then `caGlobalRule f` is injective. -/
theorem dnuCA_default_injective_of_injective {A : Type*} [Finite A]
    {H : NonUniformCA A} {k : ℕ} {f : LocalRule A} (hH : IsDNUCAWith H k f)
    (hinj : Function.Injective H.globalRule) :
    Function.Injective (caGlobalRule f) :=
  (dnuCA_default_injective_and_surjective_of_injective hH hinj).1

/-- Proposition 5.4(2): every injective `dν-CA` `H` over a finite alphabet `A` is surjective. -/
theorem dnuCA_surjective_of_injective {A : Type*} [Finite A]
    {H : NonUniformCA A} {k : ℕ} {f : LocalRule A} (hH : IsDNUCAWith H k f)
    (hinj : Function.Injective H.globalRule) :
    Function.Surjective H.globalRule :=
  (dnuCA_default_injective_and_surjective_of_injective hH hinj).2

end PeriodOneAndDNUCA

end Papers.arxiv_1107_5228

end
