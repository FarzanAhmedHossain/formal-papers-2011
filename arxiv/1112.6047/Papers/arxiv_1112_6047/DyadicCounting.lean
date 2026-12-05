module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqin Zhou, Jun Liu, Wanquan Liu,
   "Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear
   complexity", arXiv:1112.6047, https://arxiv.org/abs/1112.6047. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1112_6047.DyadicMaps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Residue-Class and Half-Class Subset Counting

This module provides reusable combinatorial counting lemmas for subsets of size $2$, $3$, and $4$
in `Fin (2 ^ n)` partitioned by mod-$2^t$ residue classes `classOf n t` and mod-$2^{t+1}$ halves
`halfOf t`:

* `classOf`, `halfOf`, `classFiber` (`card_classFiber`), and `halfClassFiber`
  (`card_halfClassFiber`).
* `sum_weightShell_eq_sum_powersetCard`: rewriting sums over `weightShell n w` as sums over
  `w`-element subsets of `Fin (2 ^ n)`.
* `card_filter_inter_card_eq`: general product formula
  $\prod_{b \in P} \binom{|F(b)|}{d(b)}$ for subsets hitting pairwise disjoint fibers $F(b)$ in
  prescribed cardinalities $d(b)$.
* Exact counting formulas for pairs (shapes `(2)` and `(1,1)` with half refinements), triples
  (shapes `(1,1,1)`, `(2,1)`, `(3)` with half refinements), and quadruples (shapes `(1,1,1,1)`,
  `(2,1,1)`, `(2,2)`, `(3,1)`, `(4)` with half refinements).
-/

public section

open Finset

namespace Papers.arxiv_1112_6047

/-! ### 1. Dyadic Classes, Halves, and Fiber Cardinalities -/

/-- Residue class modulo $2^t$ of an index in `Fin (2 ^ n)`. -/
def classOf (n t : ℕ) (i : Fin (2 ^ n)) : Fin (2 ^ t) :=
  ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩

/-- Parity bit at binary position $t$ of an index in `Fin (2 ^ n)`: `true` iff `Odd (i / 2^t)`. -/
def halfOf (t : ℕ) {n : ℕ} (i : Fin (2 ^ n)) : Bool :=
  decide (Odd (i.1 / 2 ^ t))

/-- The mod-$2^t$ residue class fiber $\{i \in \mathrm{Fin}(2^n) : i \equiv r \pmod{2^t}\}$. -/
def classFiber (n t : ℕ) (r : Fin (2 ^ t)) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ classOf n t i = r

/-- The mod-$2^{t+1}$ half-class fiber
$\{i \in \mathrm{Fin}(2^n) : i \equiv r \pmod{2^t} \land \mathrm{halfOf}_t(i) = h\}$. -/
def halfClassFiber (n t : ℕ) (r : Fin (2 ^ t)) (h : Bool) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ classOf n t i = r ∧ halfOf t i = h

@[simp]
theorem mem_classFiber {n t : ℕ} {r : Fin (2 ^ t)} {i : Fin (2 ^ n)} :
    i ∈ classFiber n t r ↔ classOf n t i = r := by
  simp [classFiber]

@[simp]
theorem mem_halfClassFiber {n t : ℕ} {r : Fin (2 ^ t)} {h : Bool} {i : Fin (2 ^ n)} :
    i ∈ halfClassFiber n t r h ↔ classOf n t i = r ∧ halfOf t i = h := by
  simp [halfClassFiber]

theorem classOf_val {n t : ℕ} (i : Fin (2 ^ n)) : (classOf n t i).1 = i.1 % 2 ^ t := by
  rfl

theorem halfOf_eq_true_iff {n t : ℕ} (i : Fin (2 ^ n)) :
    halfOf t i = true ↔ Odd (i.1 / 2 ^ t) := by
  simp [halfOf]

theorem halfOf_eq_false_iff {n t : ℕ} (i : Fin (2 ^ n)) :
    halfOf t i = false ↔ Even (i.1 / 2 ^ t) := by
  simp [halfOf, Nat.not_odd_iff_even]

/-- Every mod-$2^t$ class fiber in `Fin (2 ^ n)` has cardinality $2^{n - t}$ ($t \le n$). -/
theorem card_classFiber {n t : ℕ} (ht : t ≤ n) (r : Fin (2 ^ t)) :
    (classFiber n t r).card = 2 ^ (n - t) := by
  have hbij : (classFiber n t r).card = (Finset.univ : Finset (Fin (2 ^ (n - t)))).card := by
    refine Finset.card_bij
      (fun i _ ↦ (⟨i.1 / 2 ^ t, by
        have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        linarith [i.2]⟩ : Fin (2 ^ (n - t))))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have hmod1 : i₁.1 % 2 ^ t = r.1 := congr_arg Fin.val (mem_classFiber.mp hi₁)
      have hmod2 : i₂.1 % 2 ^ t = r.1 := congr_arg Fin.val (mem_classFiber.mp hi₂)
      have hdiv : i₁.1 / 2 ^ t = i₂.1 / 2 ^ t := by simpa using congr_arg Fin.val heq
      apply Fin.ext
      have h1 := Nat.mod_add_div i₁.1 (2 ^ t)
      have h2 := Nat.mod_add_div i₂.1 (2 ^ t)
      rw [← h1, ← h2, hmod1, hmod2, hdiv]
    · intro q _
      have hlt : r.1 + q.1 * 2 ^ t < 2 ^ n := by
        have hpow : 2 ^ t * 2 ^ (n - t) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le ht]
        have h1 : (q.1 + 1) * 2 ^ t ≤ 2 ^ (n - t) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) q.2
        rw [add_mul, one_mul] at h1
        nlinarith [r.2]
      refine ⟨⟨r.1 + q.1 * 2 ^ t, hlt⟩, mem_classFiber.mpr (Fin.ext ?_), Fin.ext ?_⟩
      · simp [classOf, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      · dsimp only
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt r.2, zero_add]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Every mod-$2^{t+1}$ half-class fiber in `Fin (2 ^ n)` has cardinality $2^{n - t - 1}$
($t + 1 \le n$). -/
theorem card_halfClassFiber {n t : ℕ} (ht : t + 1 ≤ n) (r : Fin (2 ^ t)) (h : Bool) :
    (halfClassFiber n t r h).card = 2 ^ (n - t - 1) := by
  have hsub : n - (t + 1) = n - t - 1 := by omega
  rw [← hsub]
  set r' : Fin (2 ^ (t + 1)) :=
    ⟨r.1 + (if h then 2 ^ t else 0), by
      have hr := r.2; rw [pow_succ']; split_ifs <;> omega⟩
  have hfib : halfClassFiber n t r h = classFiber n (t + 1) r' := by
    ext i
    simp only [mem_halfClassFiber, mem_classFiber]
    have hmod_div : i.1 % 2 ^ (t + 1) = i.1 % 2 ^ t + (i.1 / 2 ^ t % 2) * 2 ^ t := by
      have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
      rw [hpow, Nat.mod_mul, mul_comm (2 ^ t)]
    constructor
    · rintro ⟨hr_eq, hh_eq⟩
      apply Fin.ext
      have h1 : i.1 % 2 ^ t = r.1 := congr_arg Fin.val hr_eq
      dsimp only [classOf, r']
      rw [hmod_div, h1]
      cases h
      · have hev : Even (i.1 / 2 ^ t) := (halfOf_eq_false_iff i).mp hh_eq
        simp [Nat.even_iff.mp hev]
      · have hodd : Odd (i.1 / 2 ^ t) := (halfOf_eq_true_iff i).mp hh_eq
        simp [Nat.odd_iff.mp hodd]
    · intro hr'
      have hv : i.1 % 2 ^ (t + 1) = r.1 + if h then 2 ^ t else 0 := congr_arg Fin.val hr'
      rw [hmod_div] at hv
      have hlt2 : i.1 / 2 ^ t % 2 < 2 := Nat.mod_lt _ (by decide)
      have hrmod : i.1 % 2 ^ t = r.1 := by
        have h1 := congr_arg (· % 2 ^ t) hv
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))] at h1
        cases h
        · simpa only [Bool.false_eq_true, ite_false, add_zero, Nat.mod_eq_of_lt r.2] using h1
        · simpa only [ite_true, Nat.add_mod_right, Nat.mod_eq_of_lt r.2] using h1
      refine ⟨Fin.ext hrmod, ?_⟩
      cases h
      · rw [halfOf_eq_false_iff, Nat.even_iff]
        simp only [Bool.false_eq_true, ite_false, add_zero, hrmod] at hv
        have hpos : 0 < 2 ^ t := by positivity
        have : (i.1 / 2 ^ t % 2) * 2 ^ t = 0 * 2 ^ t := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos this
      · rw [halfOf_eq_true_iff, Nat.odd_iff]
        simp only [ite_true, hrmod] at hv
        have hpos : 0 < 2 ^ t := by positivity
        have : (i.1 / 2 ^ t % 2) * 2 ^ t = 1 * 2 ^ t := by omega
        exact Nat.eq_of_mul_eq_mul_right hpos this
  rw [hfib, card_classFiber ht r']

/-- Rewriting a sum over `weightShell n w` as a sum over `w`-element subsets of `Fin (2 ^ n)`. -/
theorem sum_weightShell_eq_sum_powersetCard {n w : ℕ} (F : (Fin (2 ^ n) → ZMod 2) → ℕ) :
    ∑ s ∈ weightShell n w, F s =
      ∑ A ∈ (Finset.univ : Finset (Fin (2 ^ n))).powersetCard w, F (indicatorSeq A) := by
  refine Finset.sum_bij (fun s _ ↦ seqSupport s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [card_seqSupport_eq_hammingNorm]
    exact mem_weightShell.mp hs
  · intro s₁ _ s₂ _ heq
    rw [← indicatorSeq_seqSupport s₁, ← indicatorSeq_seqSupport s₂, heq]
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    exact ⟨indicatorSeq A, mem_weightShell.mpr (by rw [hammingNorm_indicatorSeq, hA.2]),
      seqSupport_indicatorSeq A⟩
  · intro s _
    rw [indicatorSeq_seqSupport]

/-! ### 2. Master Fiber-Product Subset Counting Lemma -/

/-- General fiber-product formula: given pairwise disjoint finite sets `F b` indexed by `b ∈ P`
and target cardinalities `d b`, the number of subsets `A ⊆ P.biUnion F` with
`(A ∩ F b).card = d b` for all `b ∈ P` is `∏ b ∈ P, (F b).card.choose (d b)`. -/
theorem card_filter_inter_card_eq {α β : Type*} [DecidableEq α]
    (P : Finset β) (F : β → Finset α)
    (hdisj : ∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ ≠ b₂ → Disjoint (F b₁) (F b₂))
    (d : β → ℕ) :
    ((P.biUnion F).powerset.filter fun A ↦ ∀ b ∈ P, (A ∩ F b).card = d b).card =
      ∏ b ∈ P, (F b).card.choose (d b) := by
  classical
  have hbij :
      ((P.biUnion F).powerset.filter fun A ↦ ∀ b ∈ P, (A ∩ F b).card = d b).card =
        (P.pi fun b ↦ (F b).powersetCard (d b)).card := by
    refine Finset.card_bij
      (fun A _ b _ ↦ A ∩ F b) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨_, hcard⟩
      rw [Finset.mem_pi]
      intro b hb
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.inter_subset_right, hcard b hb⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have hsub1 : A₁ ⊆ P.biUnion F := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
      have hsub2 : A₂ ⊆ P.biUnion F := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
      ext x
      constructor
      · intro hx
        rcases Finset.mem_biUnion.mp (hsub1 hx) with ⟨b, hbP, hxb⟩
        have h1 : x ∈ A₁ ∩ F b := Finset.mem_inter.mpr ⟨hx, hxb⟩
        have h2 : A₁ ∩ F b = A₂ ∩ F b := congr_fun (congr_fun heq b) hbP
        exact (Finset.mem_inter.mp (h2 ▸ h1)).1
      · intro hx
        rcases Finset.mem_biUnion.mp (hsub2 hx) with ⟨b, hbP, hxb⟩
        have h1 : x ∈ A₂ ∩ F b := Finset.mem_inter.mpr ⟨hx, hxb⟩
        have h2 : A₁ ∩ F b = A₂ ∩ F b := congr_fun (congr_fun heq b) hbP
        exact (Finset.mem_inter.mp (h2.symm ▸ h1)).1
    · intro g hg
      rw [Finset.mem_pi] at hg
      refine ⟨P.attach.biUnion fun b ↦ g b.1 b.2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨b, _, hxb⟩
          have hsub := (Finset.mem_powersetCard.mp (hg b.1 b.2)).1
          exact Finset.mem_biUnion.mpr ⟨b.1, b.2, hsub hxb⟩
        · intro b hbP
          have hinter : (P.attach.biUnion fun b' ↦ g b'.1 b'.2) ∩ F b = g b hbP := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro ⟨⟨b', hb', hxb'⟩, hxb⟩
              have hsub' := (Finset.mem_powersetCard.mp (hg b' hb')).1
              have hbb' : b' = b := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj b' hb' b hbP hne) (hsub' hxb') hxb
              subst hbb'
              exact hxb'
            · intro hxg
              have hsub := (Finset.mem_powersetCard.mp (hg b hbP)).1
              exact ⟨⟨b, hbP, hxg⟩, hsub hxg⟩
          rw [hinter]
          exact (Finset.mem_powersetCard.mp (hg b hbP)).2
      · funext b hbP
        ext x
        simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨⟨b', hb', hxb'⟩, hxb⟩
          have hsub' := (Finset.mem_powersetCard.mp (hg b' hb')).1
          have hbb' : b' = b := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj b' hb' b hbP hne) (hsub' hxb') hxb
          subst hbb'
          exact hxb'
        · intro hxg
          have hsub := (Finset.mem_powersetCard.mp (hg b hbP)).1
          exact ⟨⟨b, hbP, hxg⟩, hsub hxg⟩
  rw [hbij, Finset.card_pi]
  refine Finset.prod_congr rfl fun b _ ↦ Finset.card_powersetCard (d b) (F b)

/-- Counting subsets `A` of cardinality `k` whose `f`-image is `P` and whose fiber sizes over
`P` are given by `d : β → ℕ` (`∑ b ∈ P, d b = k` and `∀ b ∈ P, 1 ≤ d b`). -/
theorem card_powersetCard_image_eq_and_fiber_card {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (P : Finset β) (d : β → ℕ) (k : ℕ)
    (hsum : ∑ b ∈ P, d b = k) (hpos : ∀ b ∈ P, 1 ≤ d b) :
    (((Finset.univ : Finset α).powersetCard k).filter fun A ↦
        A.image f = P ∧ ∀ b ∈ P, (A.filter fun a ↦ f a = b).card = d b).card =
      ∏ b ∈ P, (Finset.univ.filter fun a : α ↦ f a = b).card.choose (d b) := by
  classical
  let F : β → Finset α := fun b ↦ Finset.univ.filter fun a ↦ f a = b
  have hdisj : ∀ b₁ ∈ P, ∀ b₂ ∈ P, b₁ ≠ b₂ → Disjoint (F b₁) (F b₂) := by
    intro b₁ _ b₂ _ hne
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← card_filter_inter_card_eq P F hdisj d]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset, Finset.subset_univ,
    true_and]
  have hinter : ∀ b, A ∩ F b = A.filter fun a ↦ f a = b := by
    intro b; ext a; simp [F]
  simp_rw [hinter]
  constructor
  · rintro ⟨_, him, hcard⟩
    refine ⟨?_, hcard⟩
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨f a, him ▸ Finset.mem_image_of_mem f ha,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
  · rintro ⟨hsub, hcard⟩
    have him : A.image f = P := by
      ext b
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_biUnion.mp (hsub ha) with ⟨b', hb'P, hab'⟩
        have : f a = b' := (Finset.mem_filter.mp hab').2
        rwa [this]
      · intro hbP
        have hcpos : 0 < (A.filter fun a ↦ f a = b).card := by
          rw [hcard b hbP]; exact hpos b hbP
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hcpos
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
    have hA_card : A.card = k := by
      have hpart : A = P.biUnion fun b ↦ A.filter fun a ↦ f a = b := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ha
          exact ⟨f a, him ▸ Finset.mem_image_of_mem f ha, ha, rfl⟩
        · rintro ⟨_, _, ha, _⟩
          exact ha
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hcard, hsum]
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact ⟨hA_card, him, hcard⟩

/-! ### 3. Subset Counting for Pairs, Triples, and Quadruples -/

private lemma choose_two_mul_two (H : ℕ) : (2 * H).choose 2 = 2 * H.choose 2 + H ^ 2 := by
  have h2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := fun m ↦ by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  cases H with
  | zero => simp
  | succ k =>
    have h1 := h2 (2 * (k + 1))
    have h3 := h2 (k + 1)
    have hs1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hs2 : k + 1 - 1 = k := by omega
    rw [hs1] at h1
    rw [hs2] at h3
    nlinarith

private lemma card_powersetCard_const_fiber {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β]
    (f : α → β) (S : ℕ)
    (hS : ∀ b : β, (Finset.univ.filter fun a : α ↦ f a = b).card = S)
    (k : ℕ) :
    (((Finset.univ : Finset α).powersetCard k).filter fun A ↦ (A.image f).card = k).card =
      (Fintype.card β).choose k * S ^ k := by
  classical
  have hbiUnion :
      (((Finset.univ : Finset α).powersetCard k).filter fun A ↦ (A.image f).card = k) =
        ((Finset.univ : Finset β).powersetCard k).biUnion fun P ↦
          ((Finset.univ : Finset α).powersetCard k).filter fun A ↦
            A.image f = P ∧ ∀ b ∈ P, (A.filter fun a ↦ f a = b).card = 1 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hAk, himk⟩
      refine ⟨A.image f, himk, hAk, rfl, ?_⟩
      intro b hb
      have hinj : Set.InjOn f A := Finset.injOn_of_card_image_eq (himk.trans hAk.symm)
      rcases Finset.mem_image.mp hb with ⟨a₀, ha₀, rfl⟩
      have hfilt : A.filter (fun a ↦ f a = f a₀) = {a₀} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨ha, hfa⟩ ↦ hinj ha ha₀ hfa, fun h ↦ h.symm ▸ ⟨ha₀, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
    · rintro ⟨P, hPk, hAk, rfl, _⟩
      exact ⟨hAk, hPk⟩
  rw [hbiUnion, Finset.card_biUnion]
  · have hterm : ∀ P ∈ (Finset.univ : Finset β).powersetCard k,
        (((Finset.univ : Finset α).powersetCard k).filter fun A ↦
            A.image f = P ∧ ∀ b ∈ P, (A.filter fun a ↦ f a = b).card = 1).card = S ^ k := by
      intro P hP
      have hPk : P.card = k := (Finset.mem_powersetCard.mp hP).2
      have hcard := card_powersetCard_image_eq_and_fiber_card f P (fun _ ↦ 1) k
        (by simp [hPk]) (fun _ _ ↦ le_rfl)
      trans (∏ b ∈ P, (Finset.univ.filter fun a : α ↦ f a = b).card.choose 1)
      · convert hcard
      · simp only [hS, Nat.choose_one_right, Finset.prod_const, hPk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ]
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- Counting `k`-element subsets of `Fin (2 ^ n)` whose elements lie in `k` distinct
mod-$2^t$ classes ($t \le n$): $\binom{2^t}{k} (2^{n-t})^k$. -/
theorem card_powersetCard_distinct_classes {n t k : ℕ} (ht : t ≤ n) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k).filter
        fun A ↦ (A.image (classOf n t)).card = k).card =
      (2 ^ t).choose k * (2 ^ (n - t)) ^ k := by
  have h := card_powersetCard_const_fiber (classOf n t) (2 ^ (n - t))
    (fun r ↦ card_classFiber ht r) k
  simpa [Fintype.card_fin] using h

/-- Counting `k`-element subsets of `Fin (2 ^ n)` contained in a single mod-$2^t$ class
($t \le n$, $1 \le k$): $2^t \binom{2^{n-t}}{k}$. -/
theorem card_powersetCard_single_class {n t k : ℕ} (ht : t ≤ n) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k).filter
        fun A ↦ (A.image (classOf n t)).card = 1).card =
      2 ^ t * (2 ^ (n - t)).choose k := by
  have hbiUnion :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k).filter
          fun A ↦ (A.image (classOf n t)).card = 1) =
        (Finset.univ : Finset (Fin (2 ^ t))).biUnion fun r ↦
          (classFiber n t r).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.subset_univ]
    constructor
    · rintro ⟨hAk, h1⟩
      rcases Finset.card_eq_one.mp h1 with ⟨r, hr⟩
      refine ⟨r, fun a ha ↦ mem_classFiber.mpr ?_, hAk⟩
      have hmem : classOf n t a ∈ ({r} : Finset (Fin (2 ^ t))) :=
        hr ▸ Finset.mem_image_of_mem _ ha
      exact Finset.mem_singleton.mp hmem
    · rintro ⟨r, hsub, hAk⟩
      refine ⟨hAk, Finset.card_eq_one.mpr ⟨r, ?_⟩⟩
      ext r'
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact mem_classFiber.mp (hsub ha)
      · rintro rfl
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact ⟨a, ha, mem_classFiber.mp (hsub ha)⟩
  rw [hbiUnion, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, card_classFiber ht, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    rcases Finset.mem_powersetCard.mp h1 with ⟨hsub1, hAk⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hsub2, _⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact hne ((mem_classFiber.mp (hsub1 ha)).symm.trans (mem_classFiber.mp (hsub2 ha)))

/-- Counting `k`-element subsets of `Fin (2 ^ n)` contained in a single mod-$2^{t+1}$ half-class
($t + 1 \le n$, $1 \le k$): $2 \cdot 2^t \binom{2^{n-t-1}}{k}$. -/
theorem card_powersetCard_single_half {n t k : ℕ} (ht : t + 1 ≤ n) (hk : 1 ≤ k) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k).filter
        fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 1).card =
      2 * 2 ^ t * (2 ^ (n - t - 1)).choose k := by
  have hbiUnion :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard k).filter
          fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 1) =
        (Finset.univ : Finset (Fin (2 ^ t) × Bool)).biUnion fun p ↦
          (halfClassFiber n t p.1 p.2).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.subset_univ]
    constructor
    · rintro ⟨hAk, h1, h2⟩
      rcases Finset.card_eq_one.mp h1 with ⟨r, hr⟩
      rcases Finset.card_eq_one.mp h2 with ⟨b, hb⟩
      refine ⟨(r, b), fun a ha ↦ mem_halfClassFiber.mpr ⟨?_, ?_⟩, hAk⟩
      · exact Finset.mem_singleton.mp (hr ▸ Finset.mem_image_of_mem _ ha)
      · exact Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)
    · rintro ⟨⟨r, b⟩, hsub, hAk⟩
      refine ⟨hAk, Finset.card_eq_one.mpr ⟨r, ?_⟩, Finset.card_eq_one.mpr ⟨b, ?_⟩⟩
      · ext r'
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact (mem_halfClassFiber.mp (hsub ha)).1
        · rintro rfl
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          exact ⟨a, ha, (mem_halfClassFiber.mp (hsub ha)).1⟩
      · ext b'
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact (mem_halfClassFiber.mp (hsub ha)).2
        · rintro rfl
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          exact ⟨a, ha, (mem_halfClassFiber.mp (hsub ha)).2⟩
  rw [hbiUnion, Finset.card_biUnion]
  · simp only [Finset.card_powersetCard, card_halfClassFiber ht, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    ring
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    rcases Finset.mem_powersetCard.mp h1 with ⟨hsub1, hAk⟩
    rcases Finset.mem_powersetCard.mp h2 with ⟨hsub2, _⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hp1 := mem_halfClassFiber.mp (hsub1 ha)
    have hp2 := mem_halfClassFiber.mp (hsub2 ha)
    exact hne (Prod.ext (hp1.1.symm.trans hp2.1) (hp1.2.symm.trans hp2.2))

/-- Counting pairs in the same mod-$2^t$ class but opposite mod-$2^{t+1}$ halves ($t + 1 \le n$):
$2^t \cdot (2^{n - t - 1})^2$. -/
theorem card_pairs_same_class_opp_half {n t : ℕ} (ht : t + 1 ≤ n) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
        fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 2).card =
      2 ^ t * (2 ^ (n - t - 1)) ^ 2 := by
  have ht' : t ≤ n := by omega
  have htot := card_powersetCard_single_class (n := n) (t := t) (k := 2) ht' (by decide)
  have hsame := card_powersetCard_single_half (n := n) (t := t) (k := 2) ht (by decide)
  have hpart :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
          fun A ↦ (A.image (classOf n t)).card = 1) =
        (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
          fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 1) ∪
        (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
          fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 2) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hA2, h1⟩
      have hpos : 1 ≤ (A.image (halfOf t)).card := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact Finset.card_pos.mpr ⟨halfOf t a, Finset.mem_image_of_mem _ ha⟩
      have hle2 : (A.image (halfOf t)).card ≤ 2 :=
        (Finset.card_image_le (s := A) (f := halfOf t)).trans hA2.le
      rcases (by omega : (A.image (halfOf t)).card = 1 ∨ (A.image (halfOf t)).card = 2) with h | h
      · exact Or.inl ⟨hA2, h1, h⟩
      · exact Or.inr ⟨hA2, h1, h⟩
    · rintro (⟨hA2, h1, _⟩ | ⟨hA2, h1, _⟩) <;> exact ⟨hA2, h1⟩
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
        fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 1)
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
        fun A ↦ (A.image (classOf n t)).card = 1 ∧ (A.image (halfOf t)).card = 2) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    have h1' := (Finset.mem_filter.mp h1).2.2
    have h2' := (Finset.mem_filter.mp h2).2.2
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj, hsame] at htot
  have hpow : 2 ^ (n - t) = 2 * 2 ^ (n - t - 1) := by
    have : n - t = (n - t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  set H : ℕ := 2 ^ (n - t - 1)
  rw [hpow, choose_two_mul_two H, mul_add] at htot
  have hmul_eq : 2 ^ t * (2 * H.choose 2) = 2 * 2 ^ t * H.choose 2 := by ring
  omega

/-- Weighted sum over pairs in distinct mod-$2^t$ classes ($t \le n$): any weight `g`
depending only on the pair of classes `{r₁, r₂}` multiplies by `(2^(n - t))^2`. -/
theorem sum_pairs_diff_class {n t : ℕ} (ht : t ≤ n) (g : Finset (Fin (2 ^ t)) → ℕ) :
    ∑ A ∈ ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
        (fun A ↦ (A.image (classOf n t)).card = 2), g (A.image (classOf n t)) =
      (∑ P ∈ (Finset.univ : Finset (Fin (2 ^ t))).powersetCard 2, g P) * (2 ^ (n - t)) ^ 2 := by
  have hbiUnion :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
          fun A ↦ (A.image (classOf n t)).card = 2) =
        ((Finset.univ : Finset (Fin (2 ^ t))).powersetCard 2).biUnion fun P ↦
          ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter fun A ↦
            A.image (classOf n t) = P ∧
              ∀ r ∈ P, (A.filter fun a ↦ classOf n t a = r).card = 1 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hA2, him2⟩
      refine ⟨A.image (classOf n t), him2, hA2, rfl, ?_⟩
      intro r hr
      have hinj : Set.InjOn (classOf n t) A :=
        Finset.injOn_of_card_image_eq (him2.trans hA2.symm)
      rcases Finset.mem_image.mp hr with ⟨a₀, ha₀, rfl⟩
      have hfilt : A.filter (fun a ↦ classOf n t a = classOf n t a₀) = {a₀} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨ha, hfa⟩ ↦ hinj ha ha₀ hfa, fun h ↦ h.symm ▸ ⟨ha₀, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
    · rintro ⟨P, hP2, hA2, rfl, _⟩
      exact ⟨hA2, hP2⟩
  rw [hbiUnion, Finset.sum_biUnion, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    have hcongr :
        ∑ A ∈ ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
            (fun A ↦ A.image (classOf n t) = P ∧
              ∀ r ∈ P, (A.filter fun a ↦ classOf n t a = r).card = 1),
          g (A.image (classOf n t)) =
        ∑ _A ∈ ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 2).filter
            (fun A ↦ A.image (classOf n t) = P ∧
              ∀ r ∈ P, (A.filter fun a ↦ classOf n t a = r).card = 1), g P :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2.1]
    have hcard := card_powersetCard_image_eq_and_fiber_card (classOf n t) P (fun _ ↦ 1) 2
      (by simp [hP2]) (fun _ _ ↦ le_rfl)
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    trans (∏ b ∈ P,
        (Finset.univ.filter fun a : Fin (2 ^ n) ↦ classOf n t a = b).card.choose 1)
    · convert hcard
    · have hfib : ∀ b ∈ P,
          (Finset.univ.filter fun a : Fin (2 ^ n) ↦ classOf n t a = b).card.choose 1 =
            2 ^ (n - t) := fun b _ ↦ by
        change (classFiber n t b).card.choose 1 = 2 ^ (n - t)
        rw [card_classFiber ht b, Nat.choose_one_right]
      rw [Finset.prod_congr rfl hfib, Finset.prod_const, hP2]
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)

/-- Shape `(m, 1, ..., 1)` counting: subsets of size `m + l` with `m ≥ 2` elements in one class
satisfying a predicate `P_main` on that `m`-element fiber, and `l` singletons in `l` other
distinct classes ($t \le n$). -/
theorem card_powersetCard_main_and_singletons {n t m l : ℕ} (ht : t ≤ n) (hm : 2 ≤ m)
    (P_main : Fin (2 ^ t) → Finset (Fin (2 ^ n)) → Prop) [∀ r, DecidablePred (P_main r)]
    (M : ℕ)
    (hM : ∀ r : Fin (2 ^ t),
      (((classFiber n t r).powersetCard m).filter (P_main r)).card = M) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard (m + l)).filter fun A ↦
        (A.image (classOf n t)).card = l + 1 ∧
        ∃ r ∈ A.image (classOf n t),
          (A.filter fun a ↦ classOf n t a = r).card = m ∧
          P_main r (A.filter fun a ↦ classOf n t a = r)).card =
      2 ^ t * M * (2 ^ t - 1).choose l * (2 ^ (n - t)) ^ l := by
  classical
  -- Decompose over `(r, Q)` where `r : Fin (2^t)` is the unique heavy class and
  -- `Q ∈ (univ.erase r).powersetCard l` are the `l` singleton classes.
  let idxSet : Finset (Σ r : Fin (2 ^ t), Finset (Fin (2 ^ t))) :=
    Finset.univ.sigma fun r ↦ (Finset.univ.erase r).powersetCard l
  let bucket (p : Σ r : Fin (2 ^ t), Finset (Fin (2 ^ t))) : Finset (Finset (Fin (2 ^ n))) :=
    ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard (m + l)).filter fun A ↦
      A.image (classOf n t) = insert p.1 p.2 ∧
      (A.filter fun a ↦ classOf n t a = p.1).card = m ∧
      P_main p.1 (A.filter fun a ↦ classOf n t a = p.1) ∧
      ∀ r' ∈ p.2, (A.filter fun a ↦ classOf n t a = r').card = 1
  have hbiUnion :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard (m + l)).filter fun A ↦
          (A.image (classOf n t)).card = l + 1 ∧
          ∃ r ∈ A.image (classOf n t),
            (A.filter fun a ↦ classOf n t a = r).card = m ∧
            P_main r (A.filter fun a ↦ classOf n t a = r)) =
        idxSet.biUnion bucket := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, idxSet, bucket, Finset.mem_sigma, Finset.mem_univ]
    constructor
    · rintro ⟨hAcard, himCard, r, hrIm, hrM, hrP⟩
      let Q : Finset (Fin (2 ^ t)) := (A.image (classOf n t)).erase r
      have hQsub : Q ⊆ Finset.univ.erase r := fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      have hQcard : Q.card = l := by
        rw [Finset.card_erase_of_mem hrIm, himCard]; omega
      have hins : A.image (classOf n t) = insert r Q := (Finset.insert_erase hrIm).symm
      have hsum_fib :
          ∑ r' ∈ A.image (classOf n t),
            (A.filter fun a ↦ classOf n t a = r').card = A.card := by
        have hpart : A = (A.image (classOf n t)).biUnion fun r' ↦
            A.filter fun a ↦ classOf n t a = r' := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun ha ↦ ⟨classOf n t a, Finset.mem_image_of_mem _ ha, ha, rfl⟩,
            fun ⟨_, _, ha, _⟩ ↦ ha⟩
        conv_rhs => rw [hpart]
        rw [Finset.card_biUnion]
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro a h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hins, Finset.sum_insert (Finset.notMem_erase r _), hrM, hAcard] at hsum_fib
      change m + ∑ r' ∈ Q, (A.filter fun a ↦ classOf n t a = r').card = m + l at hsum_fib
      have hge1 : ∀ r' ∈ Q, 1 ≤ (A.filter fun a ↦ classOf n t a = r').card := by
        intro r' hr'
        have hr'Im : r' ∈ A.image (classOf n t) := Finset.mem_of_mem_erase hr'
        rcases Finset.mem_image.mp hr'Im with ⟨a, ha, rfl⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have heq1 : ∀ r' ∈ Q, (A.filter fun a ↦ classOf n t a = r').card = 1 := by
        have hsumQ :
            ∑ r' ∈ Q, (A.filter fun a ↦ classOf n t a = r').card = ∑ _r' ∈ Q, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hQcard]; omega
        intro r' hr'
        by_contra hne1
        have hgt : 1 < (A.filter fun a ↦ classOf n t a = r').card := by
          have := hge1 r' hr'; omega
        have hstrict := Finset.sum_lt_sum hge1 ⟨r', hr', hgt⟩
        omega
      exact ⟨⟨r, Q⟩, ⟨hQsub, hQcard⟩, hAcard, hins, hrM, hrP, heq1⟩
    · rintro ⟨⟨r, Q⟩, ⟨hQsub, hQcard⟩, hAcard, hins, hrM, hrP, hQ1⟩
      have hrNotQ : r ∉ Q := fun h ↦ (Finset.mem_erase.mp (hQsub h)).1 rfl
      refine ⟨hAcard, ?_, r, hins ▸ Finset.mem_insert_self r Q, hrM, hrP⟩
      rw [hins, Finset.card_insert_of_notMem hrNotQ, hQcard]
  have hdisj_idx : Set.PairwiseDisjoint (↑idxSet) bucket := by
    intro p₁ hp₁ p₂ hp₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_filter.mp hA1 with ⟨_, him1, hm1, _, h1_1⟩
    rcases Finset.mem_filter.mp hA2 with ⟨_, him2, hm2, _, h1_2⟩
    have hp1_not : p₁.1 ∉ p₁.2 := by
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2).1
      exact fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    have hp2_not : p₂.1 ∉ p₂.2 := by
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2).1
      exact fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl
    have hr_eq : p₁.1 = p₂.1 := by
      by_contra hne_r
      have hmem : p₁.1 ∈ insert p₂.1 p₂.2 := by
        rw [← him2, him1]; exact Finset.mem_insert_self _ _
      have hmemQ : p₁.1 ∈ p₂.2 := by
        rcases Finset.mem_insert.mp hmem with h | h
        · exact absurd h hne_r
        · exact h
      have := h1_2 p₁.1 hmemQ
      omega
    have hQ_eq : p₁.2 = p₂.2 := by
      have heq_ins : insert p₁.1 p₁.2 = insert p₁.1 p₂.2 := by
        rw [← him1, him2, ← hr_eq]
      have h1 := congr_arg (fun S ↦ S.erase p₁.1) heq_ins
      rwa [Finset.erase_insert hp1_not, Finset.erase_insert (hr_eq ▸ hp2_not)] at h1
    apply hne
    cases p₁; cases p₂
    dsimp only at hr_eq hQ_eq
    subst hr_eq; subst hQ_eq; rfl
  have hbucket_card : ∀ p ∈ idxSet, (bucket p).card = M * (2 ^ (n - t)) ^ l := by
    intro ⟨r, Q⟩ hp
    rcases Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2 with ⟨hQsub, hQcard⟩
    have hrNotQ : r ∉ Q := fun h ↦ (Finset.mem_erase.mp (hQsub h)).1 rfl
    let S_main := ((classFiber n t r).powersetCard m).filter (P_main r)
    let S_rest := ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard l).filter fun B ↦
      B.image (classOf n t) = Q ∧ ∀ r' ∈ Q, (B.filter fun a ↦ classOf n t a = r').card = 1
    have hbij : (bucket ⟨r, Q⟩).card = (S_main ×ˢ S_rest).card := by
      refine Finset.card_bij
        (fun A _ ↦ (A.filter fun a ↦ classOf n t a = r, A.filter fun a ↦ classOf n t a ≠ r))
        ?_ ?_ ?_
      · intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAcard, him, hm_eq, hPm, hQ1⟩
        have hA_card : A.card = m + l := (Finset.mem_powersetCard.mp hAcard).2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hm_eq⟩, hPm⟩
          intro a ha; exact mem_classFiber.mpr (Finset.mem_filter.mp ha).2
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
          · have hsplit := Finset.card_filter_add_card_filter_not
              (s := A) (p := fun a ↦ classOf n t a = r)
            have hne_eq :
                (A.filter fun a ↦ classOf n t a ≠ r) = A.filter fun a ↦ ¬classOf n t a = r := by
              ext a; simp [ne_eq]
            dsimp only at hm_eq ⊢
            rw [hne_eq]
            omega
          · ext r'
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨a, ⟨haA, hne⟩, rfl⟩
              have hmem : classOf n t a ∈ insert r Q := him ▸ Finset.mem_image_of_mem _ haA
              rcases Finset.mem_insert.mp hmem with h | h
              · exact absurd h hne
              · exact h
            · intro hr'Q
              have hr'ne : r' ≠ r := fun h ↦ hrNotQ (h ▸ hr'Q)
              have hr'Im : r' ∈ A.image (classOf n t) := him ▸ Finset.mem_insert_of_mem hr'Q
              rcases Finset.mem_image.mp hr'Im with ⟨a, haA, rfl⟩
              exact ⟨a, ⟨haA, hr'ne⟩, rfl⟩
          · intro r' hr'Q
            have hr'ne : r' ≠ r := fun h ↦ hrNotQ (h ▸ hr'Q)
            have hfilt :
                (A.filter fun a ↦ classOf n t a ≠ r).filter (fun a ↦ classOf n t a = r') =
                  A.filter fun a ↦ classOf n t a = r' := by
              ext a; simp only [Finset.mem_filter]
              exact ⟨fun ⟨⟨ha, _⟩, h⟩ ↦ ⟨ha, h⟩,
                fun ⟨ha, h⟩ ↦ ⟨⟨ha, h ▸ hr'ne⟩, h⟩⟩
            rw [hfilt]
            exact hQ1 r' hr'Q
      · intro A₁ _ A₂ _ heq
        have h1 :
            A₁.filter (fun a ↦ classOf n t a = r) = A₂.filter (fun a ↦ classOf n t a = r) :=
          congr_arg Prod.fst heq
        have h2 :
            A₁.filter (fun a ↦ classOf n t a ≠ r) =
              A₂.filter (fun a ↦ classOf n t a ≠ r) :=
          congr_arg Prod.snd heq
        ext a
        by_cases h : classOf n t a = r
        · have := Finset.ext_iff.mp h1 a; simpa [h] using this
        · have := Finset.ext_iff.mp h2 a; simpa [h] using this
      · intro ⟨A₁, A₂⟩ hmem
        rcases Finset.mem_product.mp hmem with ⟨hA1, hA2⟩
        rcases Finset.mem_filter.mp hA1 with ⟨hA1pc, hPA1⟩
        rcases Finset.mem_powersetCard.mp hA1pc with ⟨hA1sub, hA1card⟩
        rcases Finset.mem_filter.mp hA2 with ⟨hA2pc, hA2im, hA2_1⟩
        have hA2card : A₂.card = l := (Finset.mem_powersetCard.mp hA2pc).2
        have hdisj12 : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          have h1 : classOf n t a = r := mem_classFiber.mp (hA1sub ha1)
          have h2 : classOf n t a ∈ Q := hA2im ▸ Finset.mem_image_of_mem _ ha2
          exact hrNotQ (h1 ▸ h2)
        have hfilt1 : (A₁ ∪ A₂).filter (fun a ↦ classOf n t a = r) = A₁ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨ha1 | ha2, hr_eq⟩
            · exact ha1
            · exfalso; exact hrNotQ (hr_eq ▸ hA2im ▸ Finset.mem_image_of_mem _ ha2)
          · intro ha1; exact ⟨Or.inl ha1, mem_classFiber.mp (hA1sub ha1)⟩
        have hfilt2 : (A₁ ∪ A₂).filter (fun a ↦ classOf n t a ≠ r) = A₂ := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨ha1 | ha2, hne⟩
            · exact absurd (mem_classFiber.mp (hA1sub ha1)) hne
            · exact ha2
          · intro ha2
            refine ⟨Or.inr ha2, fun hr_eq ↦ hrNotQ ?_⟩
            exact hr_eq ▸ hA2im ▸ Finset.mem_image_of_mem _ ha2
        refine ⟨A₁ ∪ A₂, ?_, Prod.ext hfilt1 hfilt2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj12, hA1card, hA2card]
        · rw [Finset.image_union, hA2im]
          have hA1im : A₁.image (classOf n t) = {r} := by
            ext r'
            simp only [Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨a, ha1, rfl⟩; exact mem_classFiber.mp (hA1sub ha1)
            · rintro rfl
              have hA1pos : 0 < A₁.card := by dsimp only at hA1card; omega
              obtain ⟨a, ha1⟩ := Finset.card_pos.mp hA1pos
              exact ⟨a, ha1, mem_classFiber.mp (hA1sub ha1)⟩
          rw [hA1im, Finset.singleton_union]
        · rw [hfilt1, hA1card]
        · rw [hfilt1]; exact hPA1
        · intro r' hr'Q
          have hr'ne : r' ≠ r := fun h ↦ hrNotQ (h ▸ hr'Q)
          have hf : (A₁ ∪ A₂).filter (fun a ↦ classOf n t a = r') =
              A₂.filter (fun a ↦ classOf n t a = r') := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨ha1 | ha2, h⟩
              · exact absurd ((mem_classFiber.mp (hA1sub ha1)).symm.trans h) hr'ne.symm
              · exact ⟨ha2, h⟩
            · rintro ⟨ha2, h⟩; exact ⟨Or.inr ha2, h⟩
          rw [hf]
          exact hA2_1 r' hr'Q
    rw [hbij, Finset.card_product, hM r]
    congr 1
    dsimp only [S_rest]
    have hcard := card_powersetCard_image_eq_and_fiber_card (classOf n t) Q (fun _ ↦ 1) l
      (by simp [hQcard]) (fun _ _ ↦ le_rfl)
    trans (∏ b ∈ Q,
        (Finset.univ.filter fun a : Fin (2 ^ n) ↦ classOf n t a = b).card.choose 1)
    · convert hcard
    · have hfib : ∀ b ∈ Q,
          (Finset.univ.filter fun a : Fin (2 ^ n) ↦ classOf n t a = b).card.choose 1 =
            2 ^ (n - t) := fun b _ ↦ by
        change (classFiber n t b).card.choose 1 = 2 ^ (n - t)
        rw [card_classFiber ht b, Nat.choose_one_right]
      rw [Finset.prod_congr rfl hfib, Finset.prod_const, hQcard]
  rw [hbiUnion, Finset.card_biUnion hdisj_idx, Finset.sum_congr rfl hbucket_card,
    Finset.sum_const, smul_eq_mul]
  have hidx_card : idxSet.card = 2 ^ t * (2 ^ t - 1).choose l := by
    dsimp only [idxSet]
    rw [Finset.card_sigma]
    have hcard : ∀ r : Fin (2 ^ t), ((Finset.univ.erase r).powersetCard l).card =
        (2 ^ t - 1).choose l := fun r ↦ by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
        Fintype.card_fin]
    simp [hcard]
  rw [hidx_card]
  ring

/-- Weighted sum over shape-`(2, 2)` quadruples in `Fin (2 ^ n)` whose two mod-$2^t$ classes
satisfy per-fiber predicates `P_fib` (giving a constant count `C_fib` on each class fiber) and
class-pair weight `g : Finset (Fin (2 ^ t)) → ℕ`. -/
theorem sum_quads_22_by_classes {n t : ℕ}
    (P_fib : Fin (2 ^ t) → Finset (Fin (2 ^ n)) → Prop) [∀ r, DecidablePred (P_fib r)]
    (C_fib : ℕ)
    (hC : ∀ r : Fin (2 ^ t), (((classFiber n t r).powersetCard 2).filter (P_fib r)).card = C_fib)
    (g : Finset (Fin (2 ^ t)) → ℕ) :
    ∑ A ∈ ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter
        (fun A ↦ (A.image (classOf n t)).card = 2 ∧
          ∀ r ∈ A.image (classOf n t),
            (A.filter fun a ↦ classOf n t a = r).card = 2 ∧
            P_fib r (A.filter fun a ↦ classOf n t a = r)),
        g (A.image (classOf n t)) =
      (∑ P ∈ (Finset.univ : Finset (Fin (2 ^ t))).powersetCard 2, g P) * C_fib ^ 2 := by
  classical
  let bucket (P : Finset (Fin (2 ^ t))) : Finset (Finset (Fin (2 ^ n))) :=
    ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
      A.image (classOf n t) = P ∧
      ∀ r ∈ P,
        (A.filter fun a ↦ classOf n t a = r).card = 2 ∧
        P_fib r (A.filter fun a ↦ classOf n t a = r)
  have hbiUnion :
      (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
          (A.image (classOf n t)).card = 2 ∧
          ∀ r ∈ A.image (classOf n t),
            (A.filter fun a ↦ classOf n t a = r).card = 2 ∧
            P_fib r (A.filter fun a ↦ classOf n t a = r)) =
        ((Finset.univ : Finset (Fin (2 ^ t))).powersetCard 2).biUnion bucket := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, bucket]
    constructor
    · rintro ⟨hA4, him2, hfib⟩
      exact ⟨A.image (classOf n t), him2, hA4, rfl, hfib⟩
    · rintro ⟨P, hP2, hA4, rfl, hfib⟩
      exact ⟨hA4, hP2, hfib⟩
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin (2 ^ t))).powersetCard 2)) bucket := by
    intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  rw [hbiUnion, Finset.sum_biUnion hdisj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hP2 : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
  have hcongr : ∑ A ∈ bucket P, g (A.image (classOf n t)) = ∑ _A ∈ bucket P, g P :=
    Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2.1]
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  -- Biject `bucket P` with `P.pi (fun r ↦ ((classFiber n t r).powersetCard 2).filter (P_fib r))`.
  have hbij : (bucket P).card =
      (P.pi fun r ↦ ((classFiber n t r).powersetCard 2).filter (P_fib r)).card := by
    refine Finset.card_bij (fun A _ r _ ↦ A.filter fun a ↦ classOf n t a = r) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨_, _, hfib⟩
      rw [Finset.mem_pi]
      intro r hrP
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, (hfib r hrP).1⟩,
        (hfib r hrP).2⟩
      intro a ha; exact mem_classFiber.mpr (Finset.mem_filter.mp ha).2
    · intro A₁ hA₁ A₂ hA₂ heq
      have him1 : A₁.image (classOf n t) = P := (Finset.mem_filter.mp hA₁).2.1
      have him2 : A₂.image (classOf n t) = P := (Finset.mem_filter.mp hA₂).2.1
      ext a
      constructor
      · intro ha1
        have hrP : classOf n t a ∈ P := him1 ▸ Finset.mem_image_of_mem _ ha1
        have h1 : a ∈ A₁.filter (fun x ↦ classOf n t x = classOf n t a) :=
          Finset.mem_filter.mpr ⟨ha1, rfl⟩
        have h2 := congr_fun (congr_fun heq (classOf n t a)) hrP
        exact (Finset.mem_filter.mp (h2 ▸ h1)).1
      · intro ha2
        have hrP : classOf n t a ∈ P := him2 ▸ Finset.mem_image_of_mem _ ha2
        have h1 : a ∈ A₂.filter (fun x ↦ classOf n t x = classOf n t a) :=
          Finset.mem_filter.mpr ⟨ha2, rfl⟩
        have h2 := congr_fun (congr_fun heq (classOf n t a)) hrP
        exact (Finset.mem_filter.mp (h2.symm ▸ h1)).1
    · intro f hf
      rw [Finset.mem_pi] at hf
      let A := P.attach.biUnion fun r ↦ f r.1 r.2
      have hfilt : ∀ r (hr : r ∈ P), A.filter (fun a ↦ classOf n t a = r) = f r hr := by
        intro r hr
        ext a
        simp only [A, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨⟨r', hr', ha⟩, heq⟩
          have hsub' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r' hr')).1).1
          have hr_eq : r' = r := (mem_classFiber.mp (hsub' ha)).symm.trans heq
          subst hr_eq; exact ha
        · intro ha
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r hr)).1).1
          exact ⟨⟨r, hr, ha⟩, mem_classFiber.mp (hsub ha)⟩
      refine ⟨A, ?_, by funext r hr; exact hfilt r hr⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        ?_, ?_⟩
      · have hcardA : A.card = ∑ r ∈ P.attach, (f r.1 r.2).card := by
          dsimp only [A]
          rw [Finset.card_biUnion]
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          have h1 := mem_classFiber.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r₁.1 r₁.2)).1).1 ha1)
          have h2 := mem_classFiber.mp
            ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r₂.1 r₂.2)).1).1 ha2)
          exact hne (Subtype.ext (h1.symm.trans h2))
        rw [hcardA]
        have h2 : ∀ r ∈ P.attach, (f r.1 r.2).card = 2 := fun r _ ↦
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r.1 r.2)).1).2
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_attach, hP2]
        rfl
      · ext r
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨a, haA, rfl⟩
          rcases Finset.mem_biUnion.mp haA with ⟨⟨r', hr'⟩, _, ha'⟩
          have hsub' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r' hr')).1).1
          rwa [mem_classFiber.mp (hsub' ha')]
        · intro hrP
          have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r hrP)).1).2
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (f r hrP).card)
          have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r hrP)).1).1
          exact ⟨a, Finset.mem_biUnion.mpr ⟨⟨r, hrP⟩, Finset.mem_attach _ _, ha⟩,
            mem_classFiber.mp (hsub ha)⟩
      · intro r hrP
        rw [hfilt r hrP]
        exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hf r hrP)).1).2,
          (Finset.mem_filter.mp (hf r hrP)).2⟩
  rw [hbij, Finset.card_pi]
  have hprod :
      ∏ r ∈ P, (((classFiber n t r).powersetCard 2).filter (P_fib r)).card = C_fib ^ 2 := by
    rw [Finset.prod_congr rfl (fun r _ ↦ hC r), Finset.prod_const, hP2]
  exact hprod

/-- Exact count of shape-`(2, 2)` quadruples in `Fin (2 ^ n)` where one mod-$2^t$ pair lies in a
single mod-$2^{t+1}$ half and the other splits across opposite halves ($t + 1 \le n$). -/
theorem card_quads_22_one_same_one_opp {n t : ℕ} (ht : t + 1 ≤ n) :
    (((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
        (A.image (classOf n t)).card = 2 ∧
        (∀ r ∈ A.image (classOf n t), (A.filter fun a ↦ classOf n t a = r).card = 2) ∧
        (∃ r₁ ∈ A.image (classOf n t), ∃ r₂ ∈ A.image (classOf n t), r₁ ≠ r₂ ∧
          ((A.filter fun a ↦ classOf n t a = r₁).image (halfOf t)).card = 1 ∧
          ((A.filter fun a ↦ classOf n t a = r₂).image (halfOf t)).card = 2)).card =
      (2 ^ t).choose 2 * (2 * (2 * (2 ^ (n - t - 1)).choose 2) * (2 ^ (n - t - 1)) ^ 2) := by
  classical
  set H : ℕ := 2 ^ (n - t - 1)
  have ht' : t ≤ n := by omega
  have hS : 2 ^ (n - t) = 2 * H := by
    have : n - t = (n - t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hsame_fib : ∀ r : Fin (2 ^ t),
      (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 1).card =
        2 * H.choose 2 := by
    intro r
    have hbiUnion :
        (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 1) =
          (halfClassFiber n t r false).powersetCard 2 ∪
            (halfClassFiber n t r true).powersetCard 2 := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hsub, hB2⟩, h1⟩
        rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
        cases b
        · left
          refine ⟨fun a ha ↦ mem_halfClassFiber.mpr
            ⟨mem_classFiber.mp (hsub ha), ?_⟩, hB2⟩
          exact Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)
        · right
          refine ⟨fun a ha ↦ mem_halfClassFiber.mpr
            ⟨mem_classFiber.mp (hsub ha), ?_⟩, hB2⟩
          exact Finset.mem_singleton.mp (hb ▸ Finset.mem_image_of_mem _ ha)
      · rintro (⟨hsub, hB2⟩ | ⟨hsub, hB2⟩)
        · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hB2⟩,
            Finset.card_eq_one.mpr ⟨false, ?_⟩⟩
          ext b; simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact (mem_halfClassFiber.mp (hsub ha)).2
          · rintro rfl
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, (mem_halfClassFiber.mp (hsub ha)).2⟩
        · refine ⟨⟨fun a ha ↦ mem_classFiber.mpr (mem_halfClassFiber.mp (hsub ha)).1, hB2⟩,
            Finset.card_eq_one.mpr ⟨true, ?_⟩⟩
          ext b; simp only [Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact (mem_halfClassFiber.mp (hsub ha)).2
          · rintro rfl
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
            exact ⟨a, ha, (mem_halfClassFiber.mp (hsub ha)).2⟩
    have hdisj : Disjoint ((halfClassFiber n t r false).powersetCard 2)
        ((halfClassFiber n t r true).powersetCard 2) := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      rcases Finset.mem_powersetCard.mp h1 with ⟨hs1, hB2⟩
      rcases Finset.mem_powersetCard.mp h2 with ⟨hs2, _⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have := (mem_halfClassFiber.mp (hs1 ha)).2.symm.trans (mem_halfClassFiber.mp (hs2 ha)).2
      exact Bool.false_ne_true this
    rw [hbiUnion, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
      Finset.card_powersetCard, card_halfClassFiber ht, card_halfClassFiber ht]
    ring
  have hopp_fib : ∀ r : Fin (2 ^ t),
      (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 2).card =
        H ^ 2 := by
    intro r
    have htot : ((classFiber n t r).powersetCard 2).card = (2 * H).choose 2 := by
      rw [Finset.card_powersetCard, card_classFiber ht', hS]
    have hpart : (classFiber n t r).powersetCard 2 =
        (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 1) ∪
        (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 2) := by
      ext B
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · intro hB
        have hpos : 1 ≤ (B.image (halfOf t)).card := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          exact Finset.card_pos.mpr ⟨halfOf t a, Finset.mem_image_of_mem _ ha⟩
        have hle2 : (B.image (halfOf t)).card ≤ 2 :=
          (Finset.card_image_le (s := B) (f := halfOf t)).trans hB.2.le
        rcases (by omega : (B.image (halfOf t)).card = 1 ∨ (B.image (halfOf t)).card = 2) with
          h | h
        · exact Or.inl ⟨hB, h⟩
        · exact Or.inr ⟨hB, h⟩
      · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
    have hdisj : Disjoint
        (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 1)
        (((classFiber n t r).powersetCard 2).filter fun B ↦ (B.image (halfOf t)).card = 2) := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj, hsame_fib r, choose_two_mul_two H] at htot
    omega
  -- Partition ALL shape-(2,2) sets into: both same, both opp, one-same-one-opp!
  have htot_all := sum_quads_22_by_classes (n := n) (t := t) (fun _ _ ↦ True) ((2 * H).choose 2)
    (fun r ↦ by simp [Finset.card_powersetCard, card_classFiber ht', hS]) (fun _ ↦ 1)
  have hboth_same := sum_quads_22_by_classes (n := n) (t := t)
    (fun _ B ↦ (B.image (halfOf t)).card = 1) (2 * H.choose 2) hsame_fib (fun _ ↦ 1)
  have hboth_opp := sum_quads_22_by_classes (n := n) (t := t)
    (fun _ B ↦ (B.image (halfOf t)).card = 2) (H ^ 2) hopp_fib (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin] at htot_all hboth_same hboth_opp
  set S_all := ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
    (A.image (classOf n t)).card = 2 ∧
      ∀ r ∈ A.image (classOf n t), (A.filter fun a ↦ classOf n t a = r).card = 2 ∧ True
  set S_ss := ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
    (A.image (classOf n t)).card = 2 ∧
      ∀ r ∈ A.image (classOf n t), (A.filter fun a ↦ classOf n t a = r).card = 2 ∧
        ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 1
  set S_oo := ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
    (A.image (classOf n t)).card = 2 ∧
      ∀ r ∈ A.image (classOf n t), (A.filter fun a ↦ classOf n t a = r).card = 2 ∧
        ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 2
  set S_so := ((Finset.univ : Finset (Fin (2 ^ n))).powersetCard 4).filter fun A ↦
    (A.image (classOf n t)).card = 2 ∧
      (∀ r ∈ A.image (classOf n t), (A.filter fun a ↦ classOf n t a = r).card = 2) ∧
      (∃ r₁ ∈ A.image (classOf n t), ∃ r₂ ∈ A.image (classOf n t), r₁ ≠ r₂ ∧
        ((A.filter fun a ↦ classOf n t a = r₁).image (halfOf t)).card = 1 ∧
        ((A.filter fun a ↦ classOf n t a = r₂).image (halfOf t)).card = 2)
  have hpart_all : S_all = (S_ss ∪ S_oo) ∪ S_so := by
    ext A
    simp only [S_all, S_ss, S_oo, S_so, Finset.mem_union, Finset.mem_filter, and_true]
    constructor
    · rintro ⟨hA4, him2, h2⟩
      have h12 : ∀ r ∈ A.image (classOf n t),
          ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 1 ∨
          ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 2 := by
        intro r hr
        have hc2 := h2 r hr
        have hpos : 1 ≤ ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp
            (by omega : 0 < (A.filter fun a ↦ classOf n t a = r).card)
          exact Finset.card_pos.mpr ⟨halfOf t a, Finset.mem_image_of_mem _ ha⟩
        have hle2 : ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card ≤ 2 :=
          (Finset.card_image_le (f := halfOf t)).trans hc2.le
        omega
      by_cases hall1 : ∀ r ∈ A.image (classOf n t),
          ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 1
      · exact Or.inl (Or.inl ⟨hA4, him2, fun r hr ↦ ⟨h2 r hr, hall1 r hr⟩⟩)
      · by_cases hall2 : ∀ r ∈ A.image (classOf n t),
            ((A.filter fun a ↦ classOf n t a = r).image (halfOf t)).card = 2
        · exact Or.inl (Or.inr ⟨hA4, him2, fun r hr ↦ ⟨h2 r hr, hall2 r hr⟩⟩)
        · push Not at hall1 hall2
          rcases hall1 with ⟨r₂, hr₂, hne1⟩
          rcases hall2 with ⟨r₁, hr₁, hne2⟩
          have hr1_1 : ((A.filter fun a ↦ classOf n t a = r₁).image (halfOf t)).card = 1 :=
            (h12 r₁ hr₁).resolve_right hne2
          have hr2_2 : ((A.filter fun a ↦ classOf n t a = r₂).image (halfOf t)).card = 2 :=
            (h12 r₂ hr₂).resolve_left hne1
          have hne_r : r₁ ≠ r₂ := fun h ↦ by rw [h, hr2_2] at hr1_1; omega
          exact Or.inr ⟨hA4, him2, h2, r₁, hr₁, r₂, hr₂, hne_r, hr1_1, hr2_2⟩
    · rintro ((⟨hA4, him2, h⟩ | ⟨hA4, him2, h⟩) | ⟨hA4, him2, h, _⟩)
      · exact ⟨hA4, him2, fun r hr ↦ (h r hr).1⟩
      · exact ⟨hA4, him2, fun r hr ↦ (h r hr).1⟩
      · exact ⟨hA4, him2, h⟩
  have hd1 : Disjoint S_ss S_oo := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨_, him2, hf1⟩
    rcases Finset.mem_filter.mp h2 with ⟨_, _, hf2⟩
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (A.image (classOf n t)).card)
    have e1 := (hf1 r hr).2
    have e2 := (hf2 r hr).2
    omega
  have hd2 : Disjoint (S_ss ∪ S_oo) S_so := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    rcases Finset.mem_filter.mp h2 with ⟨_, _, _, r₁, hr₁, r₂, hr₂, _, h1_1, h2_2⟩
    rcases Finset.mem_union.mp h1 with hss | hoo
    · have := ((Finset.mem_filter.mp hss).2.2 r₂ hr₂).2; omega
    · have := ((Finset.mem_filter.mp hoo).2.2 r₁ hr₁).2; omega
  have hsum_card : S_all.card = S_ss.card + S_oo.card + S_so.card := by
    rw [hpart_all, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [htot_all, hboth_same, hboth_opp] at hsum_card
  have halg : (2 ^ t).choose 2 * ((2 * H).choose 2) ^ 2 =
      (2 ^ t).choose 2 * (2 * H.choose 2) ^ 2 + (2 ^ t).choose 2 * (H ^ 2) ^ 2 +
        (2 ^ t).choose 2 * (2 * (2 * H.choose 2) * H ^ 2) := by
    rw [choose_two_mul_two H]; ring
  omega

/-! ### Universal subgroup `goodCosetCard` formulas for `(dyadicPhi, dyadicSigma)` -/

/-- Congruence between `(polyMod (2 ^ t), polyMod (2 ^ t + 1))` and
`(dyadicPhiHom k t ht, dyadicSigmaHom k t ht)` on any finite set of length-$2^k$ sequences. -/
theorem goodCosetCard_congr_dyadicPhi_sigma {k t : ℕ} (ht : t ≤ k)
    (B : Finset (Fin (2 ^ k) → ZMod 2)) :
    goodCosetCard B (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
      goodCosetCard B (dyadicPhiHom k t ht) (dyadicSigmaHom k t ht) := by
  refine goodCosetCard_congr B _ _ _ _ ?_ ?_
  · intro a _ b _
    rw [polyMod_eq_iff_dvd, dvd_one_add_X_pow_two_pow_iff ht, dyadicPhi_add, dyadicPhiHom_apply,
      dyadicPhiHom_apply]
    constructor
    · intro h
      have := congr_arg (· + dyadicPhi k t ht b) h
      rwa [add_assoc, add_self_zmod2, add_zero, zero_add] at this
    · intro h; rw [h, add_self_zmod2]
  · intro a _ b _ hfeq
    have hphi : dyadicPhi k t ht a + dyadicPhi k t ht b = 0 := by
      rw [← dyadicPhi_add, ← dvd_one_add_X_pow_two_pow_iff ht, ← polyMod_eq_iff_dvd]
      exact hfeq
    rw [polyMod_eq_iff_dvd, dvd_one_add_X_pow_two_pow_add_one_iff ht, dyadicPhi_add,
      dyadicSigma_add, dyadicSigmaHom_apply, dyadicSigmaHom_apply]
    simp only [hphi, true_and]
    constructor
    · intro h2
      have := congr_arg (· + dyadicSigma k t ht b) h2
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
      exact this
    · intro h2
      rw [h2, CharTwo.add_self_eq_zero]

/-- For any subset `A ⊆ Fin (2 ^ k)` with `A.card = m`, the image of the subgroup
`halfFiber k m (indicatorSeq A)` under `dyadicPhiHom k t ht` has cardinality
`2 ^ (A.image (classOf k t)).card`. -/
theorem card_image_dyadicPhi_halfFiber {k t m : ℕ} (ht : t ≤ k)
    {A : Finset (Fin (2 ^ k))} (hA : A.card = m) :
    ((halfFiber k m (indicatorSeq A)).image (dyadicPhiHom k t ht)).card =
      2 ^ (A.image (classOf k t)).card := by
  classical
  have hwm : hammingNorm (indicatorSeq A) = m := by rw [hammingNorm_indicatorSeq, hA]
  have him_set : (halfFiber k m (indicatorSeq A)).image (dyadicPhiHom k t ht) =
      (A.image (classOf k t)).powerset.image (indicatorSeq (N := 2 ^ t)) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨x, hxG, rfl⟩
      have hsubA : seqSupport x ⊆ A := by
        have := (mem_halfFiber_iff_subset_of_weight_eq hwm).mp hxG
        rwa [seqSupport_indicatorSeq] at this
      refine ⟨seqSupport (dyadicPhiHom k t ht x), ?_, indicatorSeq_seqSupport _⟩
      intro r hr
      rw [mem_seqSupport, dyadicPhiHom_apply] at hr
      have hsum : dyadicPhi k t ht x r =
          ∑ i ∈ seqSupport x, dyadicPhi k t ht (unitSeq i) r := by
        conv_lhs =>
          rw [← indicatorSeq_seqSupport x, indicatorSeq_eq_sum_unitSeq, ← dyadicPhiHom_apply,
            map_sum]
        simp only [dyadicPhiHom_apply, Finset.sum_apply]
      rw [hsum] at hr
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      rw [dyadicPhi_unitSeq ht i, unitSeq_apply] at hne
      have hcl : classOf k t i = r := by
        by_contra h
        have hval : r ≠ ⟨i.1 % 2 ^ t, Nat.mod_lt _ (by positivity)⟩ := fun heq ↦
          h (Fin.ext (by rw [classOf_val]; exact (congr_arg Fin.val heq).symm))
        simp [hval] at hne
      exact hcl ▸ Finset.mem_image_of_mem _ (hsubA hi)
    · rintro ⟨S, hSsub, rfl⟩
      have hrep : ∀ r ∈ S, ∃ a ∈ A, classOf k t a = r := fun r hr ↦
        Finset.mem_image.mp (hSsub hr)
      choose f hfA hff using hrep
      let T : Finset (Fin (2 ^ k)) := S.attach.image fun r ↦ f r.1 r.2
      have hTA : T ⊆ A := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
        exact hfA r.1 r.2
      have hTG : indicatorSeq T ∈ halfFiber k m (indicatorSeq A) := by
        rw [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq,
          seqSupport_indicatorSeq]
        exact hTA
      refine ⟨indicatorSeq T, hTG, ?_⟩
      rw [indicatorSeq_eq_sum_unitSeq, map_sum, indicatorSeq_eq_sum_unitSeq]
      have hinjT : Set.InjOn (fun r : {r // r ∈ S} ↦ f r.1 r.2) (S.attach : Set _) := by
        intro r₁ _ r₂ _ heq
        dsimp only at heq
        exact Subtype.ext ((hff r₁.1 r₁.2).symm.trans (by rw [heq]; exact hff r₂.1 r₂.2))
      rw [Finset.sum_image (fun r₁ h₁ r₂ h₂ h ↦ hinjT h₁ h₂ h)]
      have hsum_eq : ∑ r ∈ S.attach, dyadicPhiHom k t ht (unitSeq (f r.1 r.2)) =
          ∑ r ∈ S.attach, unitSeq r.1 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [dyadicPhiHom_apply, dyadicPhi_unitSeq ht]
        congr 1
        apply Fin.ext
        dsimp only
        rw [← classOf_val, hff r.1 r.2]
      rw [hsum_eq, Finset.sum_attach S unitSeq]
  rw [him_set, Finset.card_image_of_injective _ (fun S₁ S₂ h ↦ by
    rw [← seqSupport_indicatorSeq S₁, ← seqSupport_indicatorSeq S₂, h]),
    Finset.card_powerset]

/-- Universal subgroup evaluation: for ANY `A ⊆ Fin (2 ^ k)` of cardinality `m` and `t ≤ k`,
`goodCosetCard (halfFiber k m (indicatorSeq A)) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1))` equals
`2 ^ (A.image (classOf k t)).card` iff every mod-$2^t$ class fiber of `A` lies in a single
mod-$2^{t+1}$ half, and `0` otherwise. -/
theorem goodCosetCard_halfFiber_dyadicPhi_sigma {k t m : ℕ} (ht : t ≤ k)
    {A : Finset (Fin (2 ^ k))} (hA : A.card = m) :
    goodCosetCard (halfFiber k m (indicatorSeq A)) (polyMod (2 ^ t)) (polyMod (2 ^ t + 1)) =
      if ∀ r ∈ A.image (classOf k t),
          ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1
      then 2 ^ (A.image (classOf k t)).card else 0 := by
  classical
  rw [goodCosetCard_congr_dyadicPhi_sigma ht]
  set G := halfFiber k m (indicatorSeq A)
  have hwm : hammingNorm (indicatorSeq A) = m := by rw [hammingNorm_indicatorSeq, hA]
  have hGadd : ∀ x ∈ G, ∀ y ∈ G, x + y ∈ G := by
    intro x hx y hy
    rw [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq] at hx hy ⊢
    intro i hi
    simp only [mem_seqSupport, Pi.add_apply] at hi
    by_cases hxi : x i = 0
    · rw [hxi, zero_add] at hi; exact hy (mem_seqSupport.mpr hi)
    · exact hx (mem_seqSupport.mpr hxi)
  rw [goodCosetCard_subgroup G hGadd add_self_zmod2 (dyadicPhiHom k t ht) (dyadicSigmaHom k t ht),
    card_image_dyadicPhi_halfFiber ht hA]
  -- Helper: `dyadicSigma k t ht (unitSeq i)` in terms of `halfOf t i`.
  have hsig_u : ∀ i : Fin (2 ^ k),
      dyadicSigma k t ht (unitSeq i) = if halfOf t i = true then 1 else 0 := by
    intro i
    rw [dyadicSigma_unitSeq ht i]
    cases hb : halfOf t i
    · simp [Nat.not_odd_iff_even.mpr ((halfOf_eq_false_iff i).mp hb)]
    · simp [(halfOf_eq_true_iff i).mp hb]
  have hphi_u : ∀ i : Fin (2 ^ k), dyadicPhi k t ht (unitSeq i) = unitSeq (classOf k t i) := by
    intro i
    rw [dyadicPhi_unitSeq ht i]
    rfl
  -- Show equivalence between absence of bad kernel vector and constant `halfOf t` on each fiber.
  have hiff : (¬ ∃ v ∈ G, dyadicPhiHom k t ht v = 0 ∧ dyadicSigmaHom k t ht v = 1) ↔
      (∀ r ∈ A.image (classOf k t),
        ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1) := by
    constructor
    · intro hno r hr
      rcases Finset.mem_image.mp hr with ⟨a₀, ha₀, rfl⟩
      have hne : (A.filter fun a ↦ classOf k t a = classOf k t a₀).Nonempty :=
        ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
      rw [card_image_eq_one_iff hne]
      intro a ha b hb
      rcases Finset.mem_filter.mp ha with ⟨haA, hca⟩
      rcases Finset.mem_filter.mp hb with ⟨hbA, hcb⟩
      by_contra hne
      apply hno
      refine ⟨unitSeq a + unitSeq b, ?_, ?_, ?_⟩
      · rw [mem_halfFiber_iff_subset_of_weight_eq hwm, seqSupport_indicatorSeq]
        intro i hi
        simp only [mem_seqSupport, Pi.add_apply, unitSeq_apply] at hi
        by_cases hia : i = a
        · exact hia ▸ haA
        · by_cases hib : i = b
          · exact hib ▸ hbA
          · simp [hia, hib] at hi
      · rw [map_add, dyadicPhiHom_apply, dyadicPhiHom_apply, hphi_u, hphi_u, hca, hcb,
          add_self_zmod2]
      · rw [map_add, dyadicSigmaHom_apply, dyadicSigmaHom_apply, hsig_u, hsig_u]
        cases ha' : halfOf t a <;> cases hb' : halfOf t b <;> simp_all
    · intro hall ⟨v, hvG, hphi0, hsig1⟩
      have hsubA : seqSupport v ⊆ A := by
        have := (mem_halfFiber_iff_subset_of_weight_eq hwm).mp hvG
        rwa [seqSupport_indicatorSeq] at this
      -- Each class fiber of `seqSupport v` has even cardinality.
      have hfib_even : ∀ r : Fin (2 ^ t),
          Even ((seqSupport v).filter fun i ↦ classOf k t i = r).card := by
        intro r
        have hr := congr_fun hphi0 r
        rw [dyadicPhiHom_apply] at hr
        conv_lhs at hr =>
          rw [← indicatorSeq_seqSupport v, indicatorSeq_eq_sum_unitSeq, ← dyadicPhiHom_apply,
            map_sum]
        simp only [dyadicPhiHom_apply, Finset.sum_apply, Pi.zero_apply] at hr
        have hterm : ∑ i ∈ seqSupport v, dyadicPhi k t ht (unitSeq i) r =
            (((seqSupport v).filter fun i ↦ classOf k t i = r).card : ZMod 2) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hphi_u i, unitSeq_apply]
          by_cases h : classOf k t i = r
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hterm] at hr
        exact ZMod.natCast_eq_zero_iff_even.mp hr
      -- Sum `dyadicSigma` fiberwise by `classOf k t`: every fiber has constant `halfOf`.
      have hsig0 : dyadicSigmaHom k t ht v = 0 := by
        rw [dyadicSigmaHom_apply]
        conv_lhs =>
          rw [← indicatorSeq_seqSupport v, indicatorSeq_eq_sum_unitSeq, ← dyadicSigmaHom_apply,
            map_sum]
        simp only [dyadicSigmaHom_apply]
        rw [← Finset.sum_fiberwise_of_maps_to (t := A.image (classOf k t))
          (g := classOf k t) (fun i hi ↦ Finset.mem_image_of_mem _ (hsubA hi))]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rcases Finset.mem_image.mp hr with ⟨a₀, ha₀A, rfl⟩
        have hne_f : (A.filter fun a ↦ classOf k t a = classOf k t a₀).Nonempty :=
          ⟨a₀, Finset.mem_filter.mpr ⟨ha₀A, rfl⟩⟩
        have hconst := (card_image_eq_one_iff hne_f (halfOf t)).mp (hall _ hr)
        have hsum_c : ∑ i ∈ (seqSupport v).filter (fun i ↦ classOf k t i = classOf k t a₀),
            dyadicSigma k t ht (unitSeq i) =
            ∑ _i ∈ (seqSupport v).filter (fun i ↦ classOf k t i = classOf k t a₀),
              (if halfOf t a₀ = true then (1 : ZMod 2) else 0) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases Finset.mem_filter.mp hi with ⟨hiv, hci⟩
          rw [hsig_u i, hconst i (Finset.mem_filter.mpr ⟨hsubA hiv, hci⟩) a₀
            (Finset.mem_filter.mpr ⟨ha₀A, rfl⟩)]
        rw [hsum_c, Finset.sum_const, nsmul_eq_mul,
          ZMod.natCast_eq_zero_iff_even.mpr (hfib_even _), zero_mul]
      rw [hsig0] at hsig1
      exact zero_ne_one hsig1
  by_cases h : ∀ r ∈ A.image (classOf k t),
      ((A.filter fun a ↦ classOf k t a = r).image (halfOf t)).card = 1
  · have hno := hiff.mpr h
    rw [ite_eq_right hno, ite_eq_left h]
  · have hex : ∃ v ∈ G, dyadicPhiHom k t ht v = 0 ∧ dyadicSigmaHom k t ht v = 1 :=
      by_contra fun hno ↦ h (hiff.mp hno)
    rw [ite_eq_left hex, ite_eq_right h]

end Papers.arxiv_1112_6047
