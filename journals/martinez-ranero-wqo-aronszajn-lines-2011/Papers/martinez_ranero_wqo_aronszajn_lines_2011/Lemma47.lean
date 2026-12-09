/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Martinez-Ranero, "Well-quasi-ordering
   Aronszajn lines", Fund. Math. 213 (2011), 197-211, DOI:
   https://doi.org/10.4064/fm213-3-1. Original paper copyright (c) the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Lemma47Defs

/-!
# [MR] Lemma 4.7, repaired

Throughout, `C` satisfies the abstract hypotheses `HypC C` (`Setup.lean`). The lines
`D^±_α = DD C α b` are defined in `Lemma47Defs.lean`.

For `α < ω₂` (`α.card ≤ ℵ₁`), `Good C α` holds (`good`): `D^±_α ∈ 𝒜^α`; every `A ∈ 𝒜^α` is
`≡ D^+_α`, or `≡ D^-_α`, or is `⪯` a countable sum of lines of rank `< α` (`CS`); lines of the
last kind are **strictly** below both `D^+_α` and `D^-_α` (`lemma47_three`; [MR] states strict
`≺` but proves only `⪯`); `D^+_α`, `D^-_α` are incomparable; and every line of rank exactly `α`
contains `D^±_ξ` for all `ξ < α` (hence every line of smaller rank: `emb_of_rank_lt`).
That `D^±_α` are Aronszajn lines ([MR]: "two incomparable A-lines of rank `α`") is proved in
`LvlALine.lean` (`DD_isAronszajnLine`).

The proof is by induction on `α`; its structural core (`core`) says that a `B_σ`-indexed sum
of lines of rank `< α` either contains `D^σ_α` or is `⪯` a countable sum of lines of rank `< α`.
At successors and limits the countable case uses the regrouping criterion `cs_of_regroup`
(replacing [MR]'s count of equivalence classes), and at limits the uncountable case uses
`emb_sigma_of_gaps` (replacing [MR]'s use of Fact 3.9 and of dense partitions).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `Good`, `good`: the main induction.
- `lemma47_one`, `lemma47_two`, `lemma47_three`: [MR] Lemma 4.7(1)–(3).
- `DD_incomparable`, `DD_rank`, `decomp`, `emb_of_rank_lt`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Lemma 4.7.
-/

public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order.Laver

variable {C : Type u} [LinearOrder C]

/-! ### The induction: `Good C α` for all `α < ω₂` -/

/-- The statement of the main induction ([MR] Lemma 4.7 at level `α`, repaired and
strengthened):
* `mem`: `D^±_α ∈ 𝒜^α`;
* `tri`: every `A ∈ 𝒜^α` is `≡ D^+_α`, `≡ D^-_α`, or `⪯` a countable sum of lines of rank `< α`;
* `cs_le`: lines of the last kind embed into both `D^±_α`;
* `incomp`: `D^+_α`, `D^-_α` are incomparable;
* `big`: a line of rank exactly `α` contains `D^±_ξ` for every `ξ < α`
  (this extra clause drives the limit step). -/
structure Good (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Prop where
  mem : ∀ b, Lvl C α (DD C α b)
  tri : ∀ A : LinOrd.{u}, Lvl C α A → (∃ b, Equi A (DD C α b)) ∨ CS C α A
  cs_le : ∀ A : LinOrd.{u}, CS C α A → ∀ b, Emb A (DD C α b)
  incomp : ∀ b, ¬ Emb (DD C α b) (DD C α (!b))
  big : ∀ A : LinOrd.{u}, Lvl C α A → ¬ Low C α A → ∀ ξ < α, ∀ b, Emb (DD C ξ b) A

namespace Good

variable {α : Ordinal.{u}} (G : Good C α)
include G

/-- Under `Good C α`, every line of `𝒜^α` embeds into `D^+_α` or into `D^-_α`. -/
private theorem emb {X : LinOrd.{u}} (hX : Lvl C α X) : ∃ b, Emb X (DD C α b) := by
  rcases G.tri X hX with ⟨b, hb⟩ | hcs
  · exact ⟨b, hb.1⟩
  · exact ⟨true, G.cs_le X hcs true⟩

/-- Under `Good C α`, `D^σ_α` is not `⪯` a countable sum of lines of rank `< α`. -/
private theorem not_cs_D (b : Bool) : ¬ CS C α (DD C α b) := fun h ↦ G.incomp b (G.cs_le _ h (!b))

/-- Under `Good C α`, `D^σ_α` has rank `α` (it is not `Low C α`). -/
private theorem not_low_D (b : Bool) : ¬ Low C α (DD C α b) := fun h ↦ G.not_cs_D b (CS.of_low h)

end Good

section Step

variable {α : Ordinal.{u}}

/-- The structural core at `α = 0`. -/
private theorem core_zero (hC : HypC C) (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C 0 (A i)) :
    Emb (DD C 0 b) (Σₗ i, A i) ∨ CS C 0 (LinOrd.of (Σₗ i, A i)) := by
  have hA1 : ∀ i, Emb (A i) PUnit.{u + 1} := fun i ↦
    (hA i).resolve_right fun ⟨_, hξ, _⟩ ↦ not_lt_bot hξ
  let X : Set I := {i | Nonempty (A i)}
  have e1 : Emb (Σₗ i, A i) X := by
    refine Emb.ofStrictMono (fun p ↦ ⟨(ofLex p).1, ⟨(ofLex p).2⟩⟩) ?_
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, a2, h⟩)
    · exact h
    · exact absurd h (by rw [eq_of_emb_punit (hA1 _) a a2]; exact lt_irrefl _)
  by_cases hX : X.Countable
  · exact Or.inr (CS.of_countable (L := LinOrd.of X) hX.to_subtype e1)
  · left
    have e2 : Emb (Bse C b) X := (hC.isBase b).minimal_set hI X hX
    have e3 : Emb X (Σₗ i, A i) := Emb.ofStrictMono
      (fun x ↦ toLex (⟨x.1, Classical.choice x.2⟩ : Σ i, A i)) fun _ _ h ↦ Sigma.Lex.left _ _ h
    have e0 : Emb (DD C 0 b) (Bse C b) := by
      refine (DD_emb_lex hC b (Y := PUnit.{u + 1}) fun k ↦ ?_).trans emb_lex_punit
      rcases k with _ | ⟨b', x⟩
      · exact emb_refl _
      · exact absurd (ordOf_lt x) not_lt_bot
    exact e0.trans (e2.trans e3)

/-- Ordinals below an ordinal `< ω₂` are `< ω₂`. -/
theorem card_le_of_lt {ξ α : Ordinal.{u}} (h : ξ < α) (hα : α.card ≤ ℵ₁) : ξ.card ≤ ℵ₁ :=
  (Ordinal.card_le_card h.le).trans hα

/-- A line of rank `< β + 1` has at most one point or lies in `𝒜^β`. -/
private theorem low_succ {β : Ordinal.{u}} {X : LinOrd.{u}} (h : Low C (Order.succ β) X) :
    Emb X PUnit.{u + 1} ∨ Lvl C β X :=
  h.imp id fun ⟨_, hξ, h⟩ ↦ h.mono (Order.lt_succ_iff.mp hξ)

/-- The one-point line embeds into `D^σ_α`. -/
private theorem punit_emb_DD (hC : HypC C) (α : Ordinal.{u}) (b : Bool) :
    Emb PUnit.{u + 1} (DD C α b) := by
  obtain ⟨d⟩ := DD_nonempty hC α b
  exact Emb.ofStrictMono (fun _ ↦ d) fun a b h ↦ absurd h (by simp)

/-- `D^σ_{β+1} ⪯ B_σ × D^{-σ}_β` (one half of `DD_succ_equi`). -/
private theorem DD_succ_emb (hC : HypC C) {β : Ordinal.{u}} (hβ : β.card ≤ ℵ₁) (b : Bool) :
    Emb (DD C (Order.succ β) b) ((Bse C b) ×ₗ DD C β (!b)) := by
  have hc : ∀ c, Emb (DD C β c) ((Bse C b) ×ₗ DD C β (!b)) := fun c ↦ by
    have := (hC.isBase b).nonempty
    by_cases hcb : c = b
    · exact hcb ▸ DD_emb_lex_neg hC hβ b
    · have : c = !b := by cases b <;> cases c <;> simp_all
      exact this ▸ emb_lex_right
  refine (DD_emb_lex hC b fun k ↦ ?_).trans (hC.isBase b).lex_lex
  rcases k with _ | ⟨b', x⟩
  · exact (punit_emb_DD hC β (!b)).trans (hc (!b))
  · rw [P_some]
    rcases (Order.lt_succ_iff.mp (ordOf_lt x)).lt_or_eq with hlt | heq
    · have := piece_emb hC hβ (!b) (some (b', toLab _ hlt))
      rw [P_toLab] at this
      exact this.trans (hc (!b))
    · rw [heq]; exact hc b'

/-- At successors our `D^±` agree with [MR]'s up to `≡`: `D^σ_{β+1} ≡ B_σ × D^{-σ}_β`. -/
theorem DD_succ_equi (hC : HypC C) {β : Ordinal.{u}} (hα : (Order.succ β).card ≤ ℵ₁)
    (b : Bool) : Equi (DD C (Order.succ β) b) ((Bse C b) ×ₗ DD C β (!b)) := by
  refine ⟨DD_succ_emb hC (card_le_of_lt (Order.lt_succ β) hα) b, ?_⟩
  refine equi_sigma_const.2.trans (emb_DD_of_sum hC hα b (emb_refl _) (fun _ ↦ DD C β (!b))
    fun _ ↦ ⟨some (!b, toLab β (Order.lt_succ β)), ?_⟩)
  rw [P_toLab]; exact emb_refl _

/-- The structural core at successors. -/
private theorem core_succ (hC : HypC C) {β : Ordinal.{u}} (hα : (Order.succ β).card ≤ ℵ₁)
    (Gβ : Good C β) (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C (Order.succ β) (A i)) :
    Emb (DD C (Order.succ β) b) (Σₗ i, A i) ∨ CS C (Order.succ β) (LinOrd.of (Σₗ i, A i)) := by
  have hβ : β.card ≤ ℵ₁ := card_le_of_lt (Order.lt_succ β) hα
  let X : Set I := {i | Emb (DD C β (!b)) (A i)}
  by_cases hX : X.Countable
  · right
    refine cs_of_regroup ((hC.isBase b).real' hI) A X hX (fun y _ ↦ hA y) fun S _ hSY ↦ ?_
    have hAi : ∀ i : S, Emb (A i) (DD C β b) := fun i ↦ by
      have hiX : i.1 ∉ X := fun h ↦ hSY _ h i.2
      rcases low_succ (hA i) with h1 | h
      · exact h1.trans (punit_emb_DD hC β b)
      · rcases Gβ.tri _ h with ⟨b', hb'⟩ | hcs
        · by_cases hbb : b' = b
          · exact hbb ▸ hb'.1
          · have : b' = !b := by cases b <;> cases b' <;> simp_all
            exact absurd (show Emb (DD C β (!b)) (A i) by rw [← this]; exact hb'.2) hiX
        · exact Gβ.cs_le _ hcs b
    have hS : Emb S (Bse C b) := Emb.trans ⟨OrderEmbedding.subtype _⟩ hI
    refine Low.of_lvl (ξ := β) ((Gβ.mem b).of_emb ?_) (Order.lt_succ β)
    exact (emb_sigma_lex hAi).trans ((emb_lex hS (emb_refl _)).trans (lex_DD_emb hC hβ b))
  · left
    have e1 : Emb (Bse C b) X := (hC.isBase b).minimal_set hI X hX
    have e2 : Emb ((Bse C b) ×ₗ DD C β (!b)) (Σₗ i, A i) :=
      (emb_lex e1 (emb_refl _)).trans ((emb_lex_sigma (A := fun x : X ↦ (A x.1 : Type u))
        fun x ↦ x.2).trans (emb_sigma_reindex (A := fun i ↦ (A i : Type u))
          (OrderEmbedding.subtype (· ∈ X))))
    exact (DD_succ_emb hC hβ b).trans e2

/-- The structural core at limits. -/
private theorem core_limit (hC : HypC C) (hlim : Order.IsSuccLimit α) (IH : ∀ ξ < α, Good C ξ)
    (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C α (A i)) :
    Emb (DD C α b) (Σₗ i, A i) ∨ CS C α (LinOrd.of (Σₗ i, A i)) := by
  have hC0 : Nonempty C := hC.base.nonempty
  have hα0 : 0 < α := hlim.pos
  have hlv : ∀ i, ∃ ζ < α, Lvl C ζ (A i) := fun i ↦ (hA i).exists_lvl hα0
  -- `i ~ j` iff all summands between `i` and `j` have rank bounded below `α`
  let rel : I → I → Prop := fun i j ↦ ∃ ζ < α, ∀ k ∈ Set.uIcc i j, Lvl C ζ (A k)
  have rrefl : ∀ i, rel i i := fun i ↦ by
    obtain ⟨ζ, hζ, h⟩ := hlv i
    refine ⟨ζ, hζ, fun k hk ↦ ?_⟩
    rw [Set.uIcc_self, Set.mem_singleton_iff] at hk
    exact hk ▸ h
  have rsymm : ∀ i j, rel i j → rel j i := fun i j ⟨ζ, hζ, h⟩ ↦
    ⟨ζ, hζ, fun k hk ↦ h k (Set.uIcc_comm i j ▸ hk)⟩
  have rtrans : ∀ i j k, rel i j → rel j k → rel i k := fun i j k ⟨ζ, hζ, h⟩ ⟨ζ', hζ', h'⟩ ↦
    ⟨max ζ ζ', max_lt hζ hζ', fun l hl ↦ (Set.uIcc_subset_uIcc_union_uIcc hl).elim
      (fun hl ↦ (h l hl).mono (le_max_left _ _)) fun hl ↦ (h' l hl).mono (le_max_right _ _)⟩
  let rep : I → I := fun i ↦ @Classical.epsilon I ⟨i⟩ (rel i)
  have hrep : ∀ i, rel i (rep i) := fun i ↦ Classical.epsilon_spec ⟨i, rrefl i⟩
  have rep_eq : ∀ i j, rel i j → rep i = rep j := fun i j h ↦ by
    have : rel i = rel j := funext fun k ↦ propext
      ⟨fun h' ↦ rtrans _ _ _ (rsymm _ _ h) h', fun h' ↦ rtrans _ _ _ h h'⟩
    change @Classical.epsilon I ⟨i⟩ (rel i) = @Classical.epsilon I ⟨j⟩ (rel j)
    rw [this]
  have rel_of_rep : ∀ i j, rep i = rep j → rel i j := fun i j h ↦
    rtrans _ _ _ (hrep i) (h ▸ rsymm _ _ (hrep j))
  let Z : Set I := Set.range rep
  by_cases hZ : Z.Countable
  · -- countably many classes: regroup
    right
    have h1 := (hC.isBase b).not_emb_omega1' hI
    have h2 := (hC.isBase b).not_emb_omega1_dual' hI
    choose Tp hTp1 hTp2 hTp3 using fun z : I ↦ exists_countable_cofinal h1 {i | rep i = z}
    choose Tm hTm1 hTm2 hTm3 using fun z : I ↦ exists_countable_coinitial h2 {i | rep i = z}
    let Y : Set I := ⋃ z ∈ Z, (Tp z ∪ Tm z)
    have hY : Y.Countable := hZ.biUnion fun z _ ↦ (hTp2 z).union (hTm2 z)
    refine cs_of_regroup ((hC.isBase b).real' hI) A Y hY (fun y _ ↦ hA y) fun S hS hSY ↦ ?_
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact Or.inl (Emb.ofStrictMono (fun p ↦ absurd (ofLex p).1.2 (Set.notMem_empty _))
        fun p ↦ absurd (ofLex p).1.2 (Set.notMem_empty _))
    obtain ⟨y2, hy2, hsy2⟩ := hTp3 (rep s) s rfl
    obtain ⟨y1, hy1, hy1s⟩ := hTm3 (rep s) s rfl
    have hy2Y : y2 ∈ Y := Set.mem_biUnion (x := rep s) ⟨s, rfl⟩ (Or.inl hy2)
    have hy1Y : y1 ∈ Y := Set.mem_biUnion (x := rep s) ⟨s, rfl⟩ (Or.inr hy1)
    have hsub : S ⊆ Set.Icc y1 y2 := fun t ht ↦ by
      constructor
      · by_contra hlt
        exact hSY y1 hy1Y (hS.out ht hs ⟨(not_le.mp hlt).le, hy1s⟩)
      · by_contra hlt
        exact hSY y2 hy2Y (hS.out hs ht ⟨hsy2, (not_le.mp hlt).le⟩)
    have hr1 : rep y1 = rep s := hTm1 _ hy1
    have hr2 : rep y2 = rep s := hTp1 _ hy2
    obtain ⟨ζ, hζ, hlvl⟩ := rel_of_rep y1 y2 (hr1.trans hr2.symm)
    refine Low.of_lvl (ξ := Order.succ ζ) ?_ (hlim.succ_lt hζ)
    exact Lvl.sum S (emb_C_or_dual_iff.mpr ⟨b, Emb.trans ⟨OrderEmbedding.subtype _⟩ hI⟩)
      (fun i ↦ A i) (fun _ ↦ ζ) (fun _ ↦ Order.lt_succ ζ)
      (fun i ↦ hlvl i (Set.Icc_subset_uIcc (hsub i.2))) (emb_refl _)
  · -- uncountably many classes: `D^σ_α` embeds via the gaps between classes
    left
    obtain ⟨ψ⟩ : Emb ((Bse C b) ×ₗ Bool) Z :=
      (hC.isBase b).lex_bool.trans ((hC.isBase b).minimal_set hI Z hZ)
    obtain ⟨k⟩ := (hC.isBase b).idx
    refine (DD_equi b).1.trans (emb_sigma_of_gaps k Z ψ ?_)
    intro z z' hz hz' hzz' m
    obtain ⟨i, rfl⟩ := hz
    obtain ⟨i', rfl⟩ := hz'
    have hrr : ∀ j, rep (rep j) = rep j := fun j ↦ (rep_eq _ _ (hrep j)).symm
    have hnrel : ¬ rel (rep i) (rep i') := fun h ↦
      hzz'.ne ((hrr i).symm.trans ((rep_eq _ _ h).trans (hrr i')))
    have key : ∀ ζ < α, ∃ j, rep i ≤ j ∧ j ≤ rep i' ∧ ¬ Lvl C ζ (A j) := by
      intro ζ hζ
      by_contra hcon
      push Not at hcon
      exact hnrel ⟨ζ, hζ, fun j hj ↦ by
        rw [Set.uIcc_of_le hzz'.le] at hj; exact hcon j hj.1 hj.2⟩
    change ∃ j, rep i ≤ j ∧ j ≤ rep i' ∧ Emb (P C α (labD C α b m)) (A j)
    rcases labD C α b m with _ | ⟨b', x⟩
    · obtain ⟨j, h1, h2, hj⟩ := key 0 hα0
      refine ⟨j, h1, h2, ?_⟩
      have : Nonempty (A j) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hj (Lvl.base (Or.inl Emb.of_isEmpty))
      rw [P_none]
      exact Emb.ofStrictMono (fun _ : PUnit.{u + 1} ↦ Classical.choice this)
        fun a b h ↦ absurd h (by simp)
    · obtain ⟨j, h1, h2, hj⟩ := key (Order.succ (ordOf x)) (hlim.succ_lt (ordOf_lt x))
      refine ⟨j, h1, h2, ?_⟩
      obtain ⟨ζ, hζ, hlvj⟩ := hlv j
      have hρ : rank C (A j) < α := (rank_le hlvj).trans_lt hζ
      have hρξ : Order.succ (ordOf x) < rank C (A j) :=
        lt_of_not_ge fun h ↦ hj ((lvl_rank hlvj).mono h)
      have hn1 : ¬ Emb (A j) PUnit.{u + 1} := fun h ↦ hj (Low.lvl (Or.inl h))
      rw [P_some]
      exact (IH _ hρ).big (A j) (lvl_rank hlvj) (not_low_rank hn1) (ordOf x)
        ((Order.lt_succ _).trans hρξ) b'

/-- The structural core of the induction: a `B_σ`-indexed sum of lines of rank `< α` either
contains `D^σ_α`, or is `⪯` a countable sum of lines of rank `< α`. -/
private theorem core (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (b : Bool) {I : Type u} [LinearOrder I]
    (hI : Emb I (Bse C b)) (A : I → LinOrd.{u}) (hA : ∀ i, Low C α (A i)) :
    Emb (DD C α b) (Σₗ i, A i) ∨ CS C α (LinOrd.of (Σₗ i, A i)) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact core_zero hC b hI A hA
  · exact core_succ hC hα (IH β (Order.lt_succ β)) b hI A hA
  · exact core_limit hC hlim IH b hI A hA

/-- Every `A ∈ 𝒜^α` embeds into a `B_σ`-indexed sum of lines of rank `< α`. -/
private theorem Lvl.exists_sum {A : LinOrd.{u}} (hA : Lvl C α A) :
    ∃ b, ∃ I : LinOrd.{u}, Emb I (Bse C b) ∧ ∃ F : I → LinOrd.{u}, (∀ i, Low C α (F i)) ∧
      Emb A (Σₗ i, F i) := by
  cases hA with
  | base h =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp h
    exact ⟨b, A, hb, fun _ ↦ LinOrd.of PUnit.{u + 1}, fun _ ↦ Or.inl (emb_refl _),
      Emb.ofStrictMono (fun a ↦ toLex (⟨a, PUnit.unit⟩ : Σ _ : A, PUnit.{u + 1}))
        fun _ _ h ↦ Sigma.Lex.left _ _ h⟩
  | sum I hI F ξ hξ hF hA =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp hI
    exact ⟨b, LinOrd.of I, hb, F, fun i ↦ Low.of_lvl (hF i) (hξ i), hA⟩

/-- **Normal form**: every `A ∈ 𝒜^α` is *equimorphic* to a `B_σ`-indexed sum of lines of rank
`< α`, each of which embeds into `A`. -/
private theorem Lvl.exists_sum_equi {A : LinOrd.{u}} (hA : Lvl C α A) :
    ∃ b, ∃ I : LinOrd.{u}, Emb I (Bse C b) ∧ ∃ G : I → LinOrd.{u}, (∀ i, Low C α (G i)) ∧
      (∀ i, Emb (G i) A) ∧ Equi A (Σₗ i, G i) := by
  obtain ⟨b, I, hI, F, hF, ⟨f⟩⟩ := hA.exists_sum
  obtain ⟨hG, hAG⟩ := sigma_normalize f
  exact ⟨b, I, hI, fun i ↦ LinOrd.of {a : A // (ofLex (f a)).1 = i},
    fun i ↦ (hF i).of_emb (hG i), fun _ ↦ ⟨OrderEmbedding.subtype _⟩, hAG⟩

/-- Normal form for countable sums. -/
private theorem CS.exists_sum_equi {A : LinOrd.{u}} (hA : CS C α A) :
    ∃ L : LinOrd.{u}, Countable L ∧ ∃ G : L → LinOrd.{u}, (∀ l, Low C α (G l)) ∧
      (∀ l, Emb (G l) A) ∧ Equi A (Σₗ l, G l) := by
  obtain ⟨L, hL, F, hF, ⟨f⟩⟩ := hA
  obtain ⟨hG, hAG⟩ := sigma_normalize f
  exact ⟨L, hL, fun l ↦ LinOrd.of {a : A // (ofLex (f a)).1 = l},
    fun l ↦ (hF l).of_emb (hG l), fun _ ↦ ⟨OrderEmbedding.subtype _⟩, hAG⟩

/-- The trichotomy clause of `Good C α`, from `Good C ξ` for `ξ < α`. -/
private theorem tri_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (A : LinOrd.{u}) (hA : Lvl C α A) : (∃ b, Equi A (DD C α b)) ∨ CS C α A := by
  obtain ⟨b, I, hI, G, hGlow, -, hAG⟩ := hA.exists_sum_equi
  rcases core hC hα IH b hI G hGlow with h | h
  · refine Or.inl ⟨b, hAG.1.trans (emb_DD_of_sum hC hα b hI G fun i ↦
      piece_univ (fun ξ hξ X hX ↦ (IH ξ hξ).emb hX) (hGlow i)), h.trans hAG.2⟩
  · exact Or.inr (h.of_emb hAG.1)

/-- The incomparability clause of `Good C α`, from `Good C ξ` for `ξ < α`. -/
private theorem incomp_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ) (b : Bool) :
    ¬ Emb (DD C α b) (DD C α (!b)) := by
  intro h
  obtain ⟨f⟩ := (DD_equi b).2.trans (h.trans (DD_equi (!b)).1)
  have : ∀ m, Nonempty (P C α (labD C α b m)) := fun m ↦ P_nonempty hC α _
  have hMN : ∀ S : Set (Idx C (!b)), ¬ S.Countable → Emb S (Idx C b) → False :=
    fun S hS hSM ↦ by
      have h1 := ((hC.isBase (!b)).minimal_set (hC.isBase (!b)).idx S hS).trans
        (hSM.trans (hC.isBase b).idx)
      have h2 := hC.not_emb_bse (!b)
      rw [Bool.not_not] at h2
      exact h2 h1
  obtain ⟨F, hFc, hFconv, n, hFn⟩ := exists_fiber_of_emb (hC.isBase b).idx_uncountable hMN f
  have hden := (hC.isBase b).dense
  have hit : ∀ k : Lab α, Emb (P C α k) (P C α (labD C α (!b) n)) := fun k ↦ by
    obtain ⟨m, hmF, hm⟩ := convex_hit (hC.isBase b).uncountable (sInj_injective (hC.isBase b))
      (gLab_spec hα) F hFconv hFc k
    have hm' : labD C α b m = k := hm
    have e : Emb (P C α (labD C α b m)) (Σₗ m : F, P C α (labD C α b m.1)) :=
      emb_block (A := fun m : F ↦ (P C α (labD C α b m.1) : Type u)) ⟨m, hmF⟩
    rw [hm'] at e
    exact e.trans hFn
  have hFn' := hFn
  revert hit hFn'
  rcases labD C α (!b) n with _ | ⟨b', x⟩
  · -- the target piece is a point, but `F` has at least two points
    intro _ hFn'
    have hF2 : Emb F (Σₗ m : F, P C α (labD C α b m.1)) := Emb.ofStrictMono
      (fun m ↦ toLex (⟨m, Classical.choice (this m.1)⟩ : Σ m : F, P C α (labD C α b m.1)))
      fun _ _ h ↦ Sigma.Lex.left _ _ h
    exact not_emb_punit_of_not_countable (by rwa [Set.countable_coe_iff]) (hF2.trans hFn')
  · -- the target piece is `D^{b'}_γ`, `γ < α`; but `D^{-b'}_γ` also embeds into it
    intro hit _
    have e := hit (some (!b', x))
    rw [P_some, P_some] at e
    exact (IH _ (ordOf_lt x)).incomp (!b') (by rw [Bool.not_not]; exact e)

/-- The clause `big` of `Good C α`, from `Good C ξ` for `ξ < α` and the trichotomy at
`α`. -/
private theorem big_step (hC : HypC C) (hα : α.card ≤ ℵ₁) (IH : ∀ ξ < α, Good C ξ)
    (tri : ∀ A : LinOrd.{u}, Lvl C α A → (∃ b, Equi A (DD C α b)) ∨ CS C α A)
    (A : LinOrd.{u}) (hA : Lvl C α A) (hnl : ¬ Low C α A) (ξ : Ordinal.{u}) (hξ : ξ < α)
    (b : Bool) : Emb (DD C ξ b) A := by
  have hC0 : Nonempty C := hC.base.nonempty
  rcases tri A hA with ⟨b', hb'⟩ | hcs
  · have := piece_emb hC hα b' (some (b, toLab ξ hξ))
    rw [P_toLab] at this
    exact this.trans hb'.2
  obtain ⟨L, hL, G, hGlow, hGA, hAG⟩ := hcs.exists_sum_equi
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
  · exact absurd hξ not_lt_bot
  · have hβ : β.card ≤ ℵ₁ := card_le_of_lt (Order.lt_succ β) hα
    have Gβ := IH β (Order.lt_succ β)
    suffices hall : ∀ c, Emb (DD C β c) A by
      rcases (Order.lt_succ_iff.mp hξ).lt_or_eq with hlt | rfl
      · exact (Gβ.cs_le _ (CS.of_low (Low.of_lvl ((IH ξ (hlt.trans (Order.lt_succ β))).mem b)
          hlt)) b).trans (hall b)
      · exact hall b
    intro c
    by_contra hc
    apply hnl
    have hGl : ∀ l, Emb (G l) (DD C β (!c)) := fun l ↦ by
      rcases low_succ (hGlow l) with h1 | h
      · exact h1.trans (punit_emb_DD hC β _)
      · rcases Gβ.tri _ h with ⟨c', hc'⟩ | hcs'
        · by_cases hcc : c' = c
          · exact absurd ((hcc ▸ hc'.2).trans (hGA l)) hc
          · have : c' = !c := by cases c <;> cases c' <;> simp_all
            exact this ▸ hc'.1
        · exact Gβ.cs_le _ hcs' _
    have := hL
    refine Low.of_lvl ((Gβ.mem (!c)).of_emb ?_) (Order.lt_succ β)
    exact hAG.1.trans ((emb_sigma_lex hGl).trans ((emb_lex ((hC.isBase (!c)).countable L)
      (emb_refl _)).trans (lex_DD_emb hC hβ (!c))))
  · by_cases hall : ∀ l, Lvl C (Order.succ ξ) (G l)
    · exfalso
      apply hnl
      have := hL
      exact Low.of_lvl (Lvl.sum L (Or.inl (hC.base.countable L)) G (fun _ ↦ Order.succ ξ)
        (fun _ ↦ Order.lt_succ _) hall hAG.1) (hlim.succ_lt (hlim.succ_lt hξ))
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      obtain ⟨ζ, hζ, hlv⟩ := (hGlow l).exists_lvl hlim.pos
      have hρ : rank C (G l) < α := (rank_le hlv).trans_lt hζ
      have hρξ : Order.succ ξ < rank C (G l) :=
        lt_of_not_ge fun h ↦ hl ((lvl_rank hlv).mono h)
      have hn1 : ¬ Emb (G l) PUnit.{u + 1} := fun h ↦ hl (Low.lvl (Or.inl h))
      exact ((IH _ hρ).big _ (lvl_rank hlv) (not_low_rank hn1) ξ
        ((Order.lt_succ ξ).trans hρξ) b).trans (hGA l)

end Step

/-- **The main induction** ([MR] Lemma 4.7, repaired): `Good C α` for every `α < ω₂`. -/
theorem good (hC : HypC C) : ∀ α : Ordinal.{u}, α.card ≤ ℵ₁ → Good C α := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro hα
    have IH : ∀ ξ < α, Good C ξ := fun ξ hξ ↦ ih ξ hξ (card_le_of_lt hξ hα)
    have tri := tri_step hC hα IH
    exact ⟨DD_lvl hC (fun ξ hξ ↦ (IH ξ hξ).mem), tri,
      fun A hA b ↦ cs_emb hC hα (fun ξ hξ X hX ↦ (IH ξ hξ).emb hX) hA b,
      incomp_step hC hα IH, big_step hC hα IH tri⟩


/-! ### [MR] Lemma 4.7 and its consequences -/

section Main

variable (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁)
include hC hα

/-- `D^±_α ∈ 𝒜^α`. -/
theorem DD_mem (b : Bool) : Lvl C α (DD C α b) := (good hC α hα).mem b

/-- **[MR] Lemma 4.7(1)**: `C × D^+_α ≡ D^+_α` and `C* × D^-_α ≡ D^-_α`. -/
theorem lemma47_one (b : Bool) : Equi ((Bse C b) ×ₗ DD C α b) (DD C α b) :=
  lex_DD_equi hC hα b

/-- **[MR] Lemma 4.7(2)**: `D^+_α ⪯ C × D^-_α` and `D^-_α ⪯ C* × D^+_α`. -/
theorem lemma47_two (b : Bool) : Emb (DD C α b) ((Bse C b) ×ₗ DD C α (!b)) :=
  DD_emb_lex_neg hC hα b

/-- **Incomparability** of `D^+_α` and `D^-_α`. -/
theorem DD_incomparable (b : Bool) : ¬ Emb (DD C α b) (DD C α (!b)) :=
  (good hC α hα).incomp b

/-- `D^±_α` has rank exactly `α`. -/
theorem DD_rank (b : Bool) : rank C (DD C α b) = α :=
  le_antisymm (rank_le (DD_mem hC hα b)) (not_lt.mp fun h ↦
    (good hC α hα).not_low_D b (Low.of_lvl (lvl_rank (DD_mem hC hα b)) h))

/-- Lines `⪯` a countable sum of lines of rank `< α` are **strictly** below both `D^±_α`. -/
private theorem lt_DD_of_cs {A : LinOrd.{u}} (hA : CS C α A) (b : Bool) :
    Emb A (DD C α b) ∧ ¬ Emb (DD C α b) A :=
  ⟨(good hC α hα).cs_le A hA b, fun h ↦ (good hC α hα).not_cs_D b (hA.of_emb h)⟩

/-- **[MR] Lemma 4.7(3)**, with the strict inequalities that [MR] states (and the extra
information that the third alternative means "`⪯` a countable sum of lines of rank `< α`"):
every `A ∈ 𝒜^α` satisfies `A ≡ D^+_α`, or `A ≡ D^-_α`, or `A ≺ D^+_α` and `A ≺ D^-_α`. -/
theorem lemma47_three {A : LinOrd.{u}} (hA : Lvl C α A) :
    Equi A (DD C α true) ∨ Equi A (DD C α false) ∨
      (CS C α A ∧ ∀ b, Emb A (DD C α b) ∧ ¬ Emb (DD C α b) A) := by
  rcases (good hC α hα).tri A hA with ⟨b, hb⟩ | hcs
  · cases b
    · exact Or.inr (Or.inl hb)
    · exact Or.inl hb
  · exact Or.inr (Or.inr ⟨hcs, lt_DD_of_cs hC hα hcs⟩)

/-- **Decomposition** (the form used by the bqo induction): every `A ∈ 𝒜^α` is equimorphic to
`D^+_α`, to `D^-_α`, or to a countable sum of lines of rank `< α`, each embeddable into `A`. -/
theorem decomp {A : LinOrd.{u}} (hA : Lvl C α A) :
    (∃ b, Equi A (DD C α b)) ∨
      ∃ L : LinOrd.{u}, Countable L ∧ ∃ G : L → LinOrd.{u}, (∀ l, Low C α (G l)) ∧
        (∀ l, Emb (G l) A) ∧ Equi A (Σₗ l, G l) :=
  ((good hC α hα).tri A hA).imp id CS.exists_sum_equi

/-- Every line of `𝒜^α` embeds into `D^+_α` or into `D^-_α`. -/
private theorem emb_DD_of_lvl {A : LinOrd.{u}} (hA : Lvl C α A) : ∃ b, Emb A (DD C α b) :=
  (good hC α hα).emb hA

/-- A line of rank exactly `α` contains `D^±_ξ` for every `ξ < α`. -/
private theorem DD_emb_of_rank {X : LinOrd.{u}} (hX : Lvl C α X) (hXα : ¬ Low C α X)
    {ξ : Ordinal.{u}} (hξ : ξ < α) (b : Bool) : Emb (DD C ξ b) X :=
  (good hC α hα).big X hX hXα ξ hξ b

end Main

/-- **Lines of smaller rank embed**: if `X ∈ 𝒜` has rank `ρ < ω₂` and `A ∈ 𝒜^ξ` with `ξ < ρ`,
then `A ⪯ X`. -/
private theorem emb_of_lvl_of_lt_rank (hC : HypC C) {X A : LinOrd.{u}} {β ξ : Ordinal.{u}}
    (hX : Lvl C β X) (hρ : (rank C X).card ≤ ℵ₁) (hA : Lvl C ξ A) (hξ : ξ < rank C X) :
    Emb A X := by
  have : Nonempty C := hC.base.nonempty
  have hpos : 0 < rank C X := (eq_zero_or_pos ξ).elim (fun h ↦ h ▸ hξ) fun h ↦ h.trans hξ
  have hn1 : ¬ Emb X PUnit.{u + 1} := fun h ↦ not_lvl_of_lt_rank hpos (Low.lvl (Or.inl h))
  obtain ⟨b, hAb⟩ := emb_DD_of_lvl hC (card_le_of_lt hξ hρ) hA
  exact hAb.trans (DD_emb_of_rank hC hρ (lvl_rank hX) (not_low_rank hn1) hξ b)

/-- Rank comparison: lines of `𝒜` of rank `< ω₂` with `rank A < rank X` satisfy `A ⪯ X`. -/
theorem emb_of_rank_lt (hC : HypC C) {X A : LinOrd.{u}} {β γ : Ordinal.{u}}
    (hX : Lvl C β X) (hA : Lvl C γ A) (hρ : (rank C X).card ≤ ℵ₁)
    (hlt : rank C A < rank C X) : Emb A X :=
  emb_of_lvl_of_lt_rank hC hX hρ (lvl_rank hA) hlt


end Papers.martinez_ranero_wqo_aronszajn_lines_2011
