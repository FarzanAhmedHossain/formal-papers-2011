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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Setup

/-!
# The class `⋃_{α<ω₂} 𝒜^α` and its closure properties

`InH C A` means that `A` lies in some level `𝒜^α` of the repaired hierarchy (`Lvl`,
`Hierarchy.lean`) with `α < ω₂` (stated as `α.card ≤ ℵ₁`). This is the right-hand side of
[MR] Theorem 4.5 (`𝒜_F = ⋃_{ξ<ω₂} 𝒜^ξ`).

Closure properties proved here (ZFC on top of `HypC`):

* downward closure under `⪯` (`InH.of_emb`);
* all suborders of `C`, `C*` and all countable orders are in it (`inH_of_emb_base`,
  `inH_of_countable`);
* **closure under `C`- or `C*`-indexed sums** (`InH.sigma`). This uses that `ℵ₂` is regular:
  the index has size `≤ ℵ₁`, so the supremum of the levels of the summands is `< ω₂`. [MR]'s
  proof of Theorem 4.5 uses the same fact implicitly ("since `A` has size `ℵ₁`");
* unions of two convex pieces sharing a point (`inH_union`).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `InH`, `InHS`, `InH.of_emb`, `InH.sigma`, `inH_union`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorem 4.5.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal PaperLib.Order.Laver

variable {C : Type u} [LinearOrder C]

/-- `A ∈ ⋃_{α<ω₂} 𝒜^α` (repaired hierarchy). -/
@[expose] def InH (C : Type u) [LinearOrder C] (A : LinOrd.{u}) : Prop :=
  ∃ α : Ordinal.{u}, α.card ≤ ℵ₁ ∧ Lvl C α A

/-- A set `S` (as a suborder) lies in `⋃_{α<ω₂} 𝒜^α`. -/
abbrev InHS (C : Type u) [LinearOrder C] {X : Type u} [LinearOrder X] (S : Set X) : Prop :=
  InH C (LinOrd.of S)

/-- `InH C` is closed under embeddings. -/
theorem InH.of_emb {A B : LinOrd.{u}} (h : InH C A) (hBA : Emb B A) : InH C B :=
  let ⟨α, hα, hA⟩ := h
  ⟨α, hα, hA.of_emb hBA⟩

/-- `InHS C` is closed under subsets. -/
theorem InHS.mono {X : Type u} [LinearOrder X] {S T : Set X} (h : InHS C T) (hST : S ⊆ T) :
    InHS C S :=
  InH.of_emb h (Emb.ofStrictMono (fun x : S ↦ (⟨x.1, hST x.2⟩ : T)) fun _ _ h ↦ h)

/-- Suborders of `C` and of `C*` are in `InH C`. -/
theorem inH_of_emb_base {A : LinOrd.{u}} (h : Emb A C ∨ Emb A Cᵒᵈ) : InH C A :=
  ⟨0, by simp, Lvl.base h⟩

/-- Countable orders are in `InH C`. -/
theorem inH_of_countable (hC : HypC C) {A : LinOrd.{u}} (h : Countable A) : InH C A :=
  inH_of_emb_base (Or.inl (hC.base.countable A))

/-- A `B`-indexed family, `B ⪯ C` or `B ⪯ C*`, has at most `ℵ₁` indices. -/
theorem mk_le_aleph_one_of_emb (hC : HypC C) {I : Type u} [LinearOrder I]
    (hI : Emb I C ∨ Emb I Cᵒᵈ) : #I ≤ ℵ₁ := by
  have h1 : #I ≤ #Omega1.{u} := by
    rcases hI with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨s, hs⟩ := hC.base.inj
      exact Cardinal.mk_le_of_injective (hs.comp f.injective)
    · obtain ⟨s, hs⟩ := hC.base_dual.inj
      exact Cardinal.mk_le_of_injective (hs.comp f.injective)
  rwa [mk_toType, Cardinal.card_ord] at h1

/-- `ℵ₁ < cof ω₂`. -/
theorem aleph_one_lt_cof_omega_two : ℵ₁ < (ω_ 2 : Ordinal.{u}).cof := by
  rw [show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm, cof_omega_add_one]
  exact Cardinal.aleph_lt_aleph.mpr (by simp)

/-- **Closure under `C`- or `C*`-indexed sums.** Uses the regularity of `ℵ₂`. -/
theorem InH.sigma (hC : HypC C) {I : Type u} [LinearOrder I] (hI : Emb I C ∨ Emb I Cᵒᵈ)
    (F : I → LinOrd.{u}) (hF : ∀ i, InH C (F i)) : InH C (LinOrd.of (Σₗ i, F i)) := by
  choose α hα hl using hF
  have hlt : ∀ i, α i < ω_ 2 := fun i ↦ card_le_aleph_one_iff_lt_omega2.mp (hα i)
  have hsup : ⨆ i, α i + 1 < ω_ 2 :=
    iSup_add_one_lt_of_lt_cof ((mk_le_aleph_one_of_emb hC hI).trans_lt
      aleph_one_lt_cof_omega_two) hlt
  refine ⟨⨆ i, α i + 1, card_le_aleph_one_iff_lt_omega2.mpr hsup,
    Lvl.sum I hI F α (fun i ↦ ?_) hl (emb_refl _)⟩
  exact (Order.lt_add_one_iff.mpr le_rfl).trans_le
    (Ordinal.le_iSup (fun i ↦ α i + 1) i)

/-- Closure under countably-indexed sums. -/
theorem InH.sigma_countable (hC : HypC C) {I : Type u} [LinearOrder I] [Countable I]
    (F : I → LinOrd.{u}) (hF : ∀ i, InH C (F i)) : InH C (LinOrd.of (Σₗ i, F i)) :=
  InH.sigma hC (Or.inl (hC.base.countable I)) F hF

/-- If `A` embeds into a sum of `InH` lines over an index `⪯ C` or `⪯ C*`, then `InH C A`. -/
theorem InH.of_emb_sigma (hC : HypC C) {A : LinOrd.{u}} {I : Type u} [LinearOrder I]
    (hI : Emb I C ∨ Emb I Cᵒᵈ) (F : I → Type u) [∀ i, LinearOrder (F i)]
    (hF : ∀ i, InH C (LinOrd.of (F i))) (hA : Emb A (Σₗ i, F i)) : InH C A :=
  (InH.sigma hC hI (fun i ↦ LinOrd.of (F i)) hF).of_emb hA

/-- Two convex sets with a common point `y`: below `y`, one is contained in the other. -/
theorem convex_nested_below {X : Type*} [LinearOrder X] {S T : Set X} (hS : S.OrdConnected)
    (hT : T.OrdConnected) {y : X} (hyS : y ∈ S) (hyT : y ∈ T) :
    (∀ p ∈ T, p ≤ y → p ∈ S) ∨ (∀ p ∈ S, p ≤ y → p ∈ T) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hpT, hpy, hpS⟩, ⟨q, hqS, hqy, hqT⟩⟩ := hcon
  rcases le_total p q with hpq | hqp
  · exact hqT (hT.out hpT hyT ⟨hpq, hqy⟩)
  · exact hpS (hS.out hqS hyS ⟨hqp, hpy⟩)

/-- Two convex sets with a common point `y`: above `y`, one is contained in the other. -/
theorem convex_nested_above {X : Type*} [LinearOrder X] {S T : Set X} (hS : S.OrdConnected)
    (hT : T.OrdConnected) {y : X} (hyS : y ∈ S) (hyT : y ∈ T) :
    (∀ p ∈ T, y ≤ p → p ∈ S) ∨ (∀ p ∈ S, y ≤ p → p ∈ T) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hpT, hpy, hpS⟩, ⟨q, hqS, hqy, hqT⟩⟩ := hcon
  rcases le_total p q with hpq | hqp
  · exact hpS (hS.out hyS hqS ⟨hpy, hpq⟩)
  · exact hqT (hT.out hyT hpT ⟨hqy, hqp⟩)

/-- **Union of two convex `InH` sets with a common point is `InH`.** -/
theorem inH_union (hC : HypC C) {X : Type u} [LinearOrder X] {S T : Set X}
    (hS : S.OrdConnected) (hT : T.OrdConnected) {y : X} (hyS : y ∈ S) (hyT : y ∈ T)
    (hS' : InHS C S) (hT' : InHS C T) : InHS C (S ∪ T) := by
  let φ : (S ∪ T : Set X) → ULift.{u} Bool := fun p ↦ ULift.up (decide (y < p.1))
  have hφ : Monotone φ := by
    intro a b hab
    change decide (y < a.1) ≤ decide (y < b.1)
    by_cases ha : y < a.1
    · have hb : y < b.1 := ha.trans_le hab
      simp [ha, hb]
    · simp [ha]
  refine InH.of_emb_sigma hC (Or.inl (hC.base.countable (ULift.{u} Bool))) _ (fun b ↦ ?_)
    (emb_fiber_sigma φ hφ)
  obtain ⟨b⟩ := b
  cases b with
  | false =>
    have hsub : ∀ p : {p : (S ∪ T : Set X) // φ p = ULift.up false}, p.1.1 ≤ y := fun p ↦
      not_lt.mp (by simpa [φ] using congrArg ULift.down p.2)
    rcases convex_nested_below hS hT hyS hyT with h | h
    · refine hS'.of_emb (Emb.ofStrictMono (fun p ↦ (⟨p.1.1, ?_⟩ : S)) fun _ _ h ↦ h)
      rcases p.1.2 with hp | hp
      · exact hp
      · exact h _ hp (hsub p)
    · refine hT'.of_emb (Emb.ofStrictMono (fun p ↦ (⟨p.1.1, ?_⟩ : T)) fun _ _ h ↦ h)
      rcases p.1.2 with hp | hp
      · exact h _ hp (hsub p)
      · exact hp
  | true =>
    have hsub : ∀ p : {p : (S ∪ T : Set X) // φ p = ULift.up true}, y ≤ p.1.1 := fun p ↦
      (by simpa [φ] using congrArg ULift.down p.2 : y < p.1.1).le
    rcases convex_nested_above hS hT hyS hyT with h | h
    · refine hS'.of_emb (Emb.ofStrictMono (fun p ↦ (⟨p.1.1, ?_⟩ : S)) fun _ _ h ↦ h)
      rcases p.1.2 with hp | hp
      · exact hp
      · exact h _ hp (hsub p)
    · refine hT'.of_emb (Emb.ofStrictMono (fun p ↦ (⟨p.1.1, ?_⟩ : T)) fun _ _ h ↦ h)
      rcases p.1.2 with hp | hp
      · exact h _ hp (hsub p)
      · exact hp

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
