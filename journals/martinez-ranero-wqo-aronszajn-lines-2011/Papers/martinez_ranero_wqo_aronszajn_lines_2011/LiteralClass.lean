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


public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.SumTools
public import PaperLib.Order.LinearOrder.Laver.Theorem

/-!
# The literal class `𝒜` of [MR] Section 1

[MR] §1 defines `𝒜` as "the class of those linear orderings which do not contain uncountable
separable suborders or `ω₁` or `ω₁*`". Read literally, this class also contains all countable
linear orders. The carrier `Order.IsAronszajnLine` used for the headline theorems (following
Moore) adds **uncountability**, so the headline bqo theorem is literally about the uncountable
members of `𝒜`.

This file shows that nothing is lost: from the bqo of the (uncountable) Aronszajn lines we get
the bqo of the literal class (`isBQO_literal_of_isBQO`). Proof: send a countable member `L` to
`inl L` in the class of σ-scattered orders (bqo by Laver's theorem,
`PaperLib.Order.isBetterQuasiOrder_sigmaScattered_embedding`) and an uncountable member to
`inr L` among the Aronszajn lines; the disjoint sum of two bqos is bqo
(`PaperLib.Order.BQO.IsBQO.sum`), and the code reflects embeddability (`Sum.LiftRel` only
relates elements on the same side).

**Reading of "separable".** `IsLiteralA` reads "uncountable separable suborder" as "uncountable
suborder of real type" (one that embeds into `ℝ`), as Moore does and as PaperLib's
`Order.IsAronszajnLine` does. The two readings define the same class (every real type is
separable in its own order topology, and every uncountable separable linear order contains an
uncountable real type), but this equivalence is **not formalized** here.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsLiteralA`: the literal class `𝒜` (real-type reading of "separable").
- `isLiteralA_iff`, `isAronszajnLine_iff_isLiteralA`: `𝒜` is "Aronszajn line or countable".
- `isBQO_literal_of_isBQO`: bqo transfers from the Aronszajn lines to the literal class.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 1.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.Laver PaperLib.Order.BQO

/-- **The literal class `𝒜` of [MR] §1**: linear orders containing no `ω₁`, no `ω₁*` and no
uncountable suborder of real type ("separable", read as real type; see the module docstring).
Unlike `Order.IsAronszajnLine`, uncountability is not required, so every countable order
belongs to it. -/
structure IsLiteralA (A : Type u) [LinearOrder A] : Prop where
  /-- `ω₁ ⋠ A`. -/
  not_emb_omega1 : ¬ Emb Omega1.{u} A
  /-- `ω₁* ⋠ A`. -/
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ A
  /-- Every suborder of real type is countable. -/
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

/-- The literal class `𝒜` consists exactly of the Aronszajn lines and the countable orders. -/
theorem isLiteralA_iff {A : Type u} [LinearOrder A] :
    IsLiteralA A ↔ Order.IsAronszajnLine A ∨ Countable A := by
  rw [isAronszajnLine_or_countable_iff.{u, u}]
  exact ⟨fun h ↦ ⟨⟨fun f ↦ h.1 ⟨f⟩⟩, ⟨fun f ↦ h.2 ⟨f⟩⟩, h.3⟩,
    fun h ↦ ⟨fun ⟨f⟩ ↦ h.1.false f, fun ⟨f⟩ ↦ h.2.1.false f, h.2.2⟩⟩

/-- Aronszajn lines are exactly the uncountable members of the literal class. -/
theorem isAronszajnLine_iff_isLiteralA {A : Type u} [LinearOrder A] :
    Order.IsAronszajnLine A ↔ IsLiteralA A ∧ ¬ Countable A := by
  rw [isLiteralA_iff]
  refine ⟨fun h ↦ ⟨Or.inl h, fun hc ↦ not_isAronszajnLine_of_countable A h⟩, fun h ↦ ?_⟩
  exact h.1.resolve_right h.2

/-- Every countable linear order belongs to the literal class. -/
theorem IsLiteralA.of_countable (A : Type u) [LinearOrder A] [Countable A] : IsLiteralA A :=
  isLiteralA_iff.mpr (Or.inr ‹_›)

/-- No Aronszajn line embeds into a countable order. -/
theorem IsAronszajnLine.not_emb_countable {A : Type u} [LinearOrder A]
    (hA : Order.IsAronszajnLine A) (L : Type u) [LinearOrder L] [Countable L] : ¬ Emb A L :=
  fun ⟨f⟩ ↦ not_countable_iff.mpr hA.1 (Function.Injective.countable f.injective)

/-- The σ-scattered linear orders are bqo under embeddability (Laver), in the `IsBQO` form. -/
theorem isBQO_sigmaScattered :
    IsBQO (fun A B : {L : LinOrd.{u} // PaperLib.Order.IsSigmaScattered L} ↦ Emb A.1 B.1) := by
  have : IsTrans {L : LinOrd.{u} // PaperLib.Order.IsSigmaScattered L}
      (fun A B ↦ Emb A.1 B.1) := ⟨fun _ _ _ h₁ h₂ ↦ Emb.trans h₁ h₂⟩
  rw [isBQO_iff_isBetterQuasiOrder]
  exact PaperLib.Order.isBetterQuasiOrder_sigmaScattered_embedding

/-- **Transfer to the literal class**: if the Aronszajn lines are bqo under embeddability, so is
the literal class `𝒜` (countable orders included). The countable members are handled by Laver's
theorem. -/
theorem isBQO_literal_of_isBQO
    (h : IsBQO (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Emb A.1 B.1)) :
    IsBQO (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Emb A.1 B.1) := by
  classical
  let σ : {L : LinOrd.{u} // IsLiteralA L} →
      {L : LinOrd.{u} // PaperLib.Order.IsSigmaScattered L} ⊕
        {L : LinOrd.{u} // Order.IsAronszajnLine L} := fun A ↦
    if hc : Countable A.1 then
      Sum.inl ⟨A.1, @PaperLib.Order.isSigmaScattered_of_countable _ _ hc⟩
    else Sum.inr ⟨A.1, isAronszajnLine_iff_isLiteralA.2 ⟨A.2, hc⟩⟩
  refine IsBQO.of_reflect σ (fun A B hAB ↦ ?_) (IsBQO.sum isBQO_sigmaScattered h)
  simp only [σ] at hAB
  split_ifs at hAB with h1 h2 h2
  · cases hAB with | inl h => exact h
  · exact absurd hAB (by simp)
  · exact absurd hAB (by simp)
  · cases hAB with | inr h => exact h

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
