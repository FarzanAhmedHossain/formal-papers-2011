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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Hierarchy
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Hypotheses
import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# The properties of the base line `C` used in Section 4 of [MR]

The fine-structure theory of [MR] Section 4 (the hierarchy `𝒜^α`, the lines `D^±_α`,
Lemma 4.7) uses only a handful of properties of the fixed Countryman line `C` and of its
reverse `C*`. They are collected in the `Prop`-valued structures `IsBase` (properties of one
"base" line `B ∈ {C, C*}`) and `HypC` (both bases, plus the incomparability of `C` and `C*`).

`hypC_of_martinsAxiom` derives `HypC C` for every **densely ordered** Countryman line `C` from
`MA(ℵ₁)` and the cited minimality theorem `MooreMinimality` (Moore 2007, Theorem 1.6; [MR]
Fact 3.10). Every other field is a ZFC fact about Countryman lines; `C × C ⪯ C` ([MR]
Fact 3.11) is `fact_3_11`. [MR] fixes an `ℵ₁`-dense Countryman line; only its density is used
here. Working relative to `HypC` keeps the Section 4 files independent of the forcing-axiom
hypotheses.

Under `PFA`, every Countryman line is bi-embeddable with `C` or `C*`
(`IsCountryman.equi_or_equi_orderDual`), so the paper's literal hierarchy is contained in the
repaired one (`origLvl_lvl`).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsBase`, `HypC`: the abstract hypotheses on `C`.
- `hypC_of_martinsAxiom`, `hypC_of_pfa`: `HypC C` for a densely ordered Countryman line `C`.
- `origLvl_lvl`: [MR]'s literal Definition 4.4 is contained in the repaired hierarchy (`PFA`).

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Section 3 (Facts 3.10, 3.11) and Section 4.
- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), no. 2, 437–457, Theorem 1.6, DOI: 10.1307/mmj/1187647002.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order.Laver

/-- The properties of a *base line* `B` (one of `C`, `C*`) used in [MR] Section 4. -/
structure IsBase (B : Type u) [LinearOrder B] : Prop where
  /-- `B` is uncountable. -/
  uncountable : ¬ Countable B
  /-- `B` is densely ordered. -/
  dense : DenselyOrdered B
  /-- `ω₁ ⋠ B`. -/
  not_emb_omega1 : ¬ Emb Omega1.{u} B
  /-- `ω₁* ⋠ B`. -/
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ B
  /-- Every real-type suborder of `B` is countable. -/
  real : ∀ S : Set B, Emb S ℝ → S.Countable
  /-- `B × B ⪯ B` ([MR] Fact 3.11). -/
  square : Emb (B ×ₗ B) B
  /-- `ℕ ⪯ B`. -/
  nat : Emb ℕ B
  /-- Every countable order (in `Type u`) embeds into `B`. -/
  countable : ∀ (L : Type u) [LinearOrder L] [Countable L], Emb L B
  /-- Minimality ([MR] Fact 3.10, `MA(ℵ₁)`): every uncountable `X ⪯ B` contains `B`. -/
  minimal : ∀ (X : Type u) [LinearOrder X], ¬ Countable X → Emb X B → Emb B X
  /-- `#B ≤ ℵ₁`, in the form of an injection into `ω₁`. -/
  inj : ∃ s : B → Omega1.{u}, Function.Injective s

/-- The hypotheses on `C` used in [MR] Section 4: both `C` and `C*` are base lines, and they
are incomparable. Derived from `MA(ℵ₁)` and `MooreMinimality` in `hypC_of_martinsAxiom`. -/
structure HypC (C : Type u) [LinearOrder C] : Prop where
  /-- `C` is a base line. -/
  base : IsBase C
  /-- `C*` is a base line. -/
  base_dual : IsBase Cᵒᵈ
  /-- `C ⋠ C*`. -/
  not_emb_dual : ¬ Emb C Cᵒᵈ
  /-- `C* ⋠ C`. -/
  not_dual_emb : ¬ Emb Cᵒᵈ C

/-- A base line is nonempty. -/
theorem IsBase.nonempty {B : Type u} [LinearOrder B] (h : IsBase B) : Nonempty B := by
  by_contra hne
  exact h.uncountable (by rw [not_nonempty_iff] at hne; infer_instance)

/-- An Aronszajn line `B` with the listed extra properties is a base line (the remaining fields
are ZFC consequences of being an Aronszajn line). -/
theorem isBase_of {B : Type u} [LinearOrder B] (hA : Order.IsAronszajnLine B)
    (hd : DenselyOrdered B) (hsq : Emb (B ×ₗ B) B)
    (hmin : ∀ (X : Type u) [LinearOrder X], ¬ Countable X → Emb X B → Emb B X) :
    IsBase B := by
  obtain ⟨hu, h1, h2, h3⟩ := isAronszajnLine_iff_forall_countable.{u, u}.mp hA
  refine
    { uncountable := not_countable_iff.mpr hu
      dense := hd
      not_emb_omega1 := fun ⟨f⟩ ↦ h1.false f
      not_emb_omega1_dual := fun ⟨f⟩ ↦ h2.false f
      real := h3
      square := hsq
      nat := IsAronszajnLine.nonempty_orderEmbedding_of_countable hA ℕ
      countable := fun L _ _ ↦ IsAronszajnLine.nonempty_orderEmbedding_of_countable hA L
      minimal := hmin
      inj := ?_ }
  have hmk : #B ≤ #Omega1.{u} := by
    rw [mk_toType, Cardinal.card_ord, IsAronszajnLine.mk_eq_aleph_one hA]
  obtain ⟨j⟩ := hmk
  exact ⟨j, j.injective⟩

/-- **`HypC C` for a densely ordered Countryman line `C`**, from `MA(ℵ₁)` and the cited
minimality theorem (Moore 2007, Theorem 1.6; [MR] Fact 3.10). -/
theorem hypC_of_martinsAxiom (hMin : MooreMinimality.{u})
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) {C : Type u}
    [LinearOrder C] (hC : IsCountryman C) [DenselyOrdered C] : HypC C where
  base := isBase_of hC.isAronszajnLine inferInstance (fact_3_11 hMin hma hC).2
    fun _ _ hX ⟨f⟩ ↦ (hC.equi_of_orderEmbedding hMin hma (not_countable_iff.mp hX) f).2
  base_dual := isBase_of hC.orderDual.isAronszajnLine inferInstance
    (fact_3_11 hMin hma hC.orderDual).2
    fun _ _ hX ⟨f⟩ ↦
      (hC.orderDual.equi_of_orderEmbedding hMin hma (not_countable_iff.mp hX) f).2
  not_emb_dual := fun ⟨f⟩ ↦ hC.isEmpty_orderEmbedding_orderDual.false f
  not_dual_emb := fun ⟨f⟩ ↦ hC.isEmpty_orderDual_orderEmbedding.false f

/-- `HypC C` for a densely ordered Countryman line `C` under `PFA` (which implies
`MA(ℵ₁)`). -/
theorem hypC_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
    {C : Type u} [LinearOrder C] (hC : IsCountryman C) [DenselyOrdered C] : HypC C :=
  hypC_of_martinsAxiom hMin hPFA.martinsAxiom_aleph_one hC

/-- Under `PFA`, [MR]'s literal hierarchy (Def 4.4: Countryman lines at level `0`, `≡` to sums
at higher levels) is contained in the repaired one. -/
theorem origLvl_lvl (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
    (hDich : MooreDichotomy.{u}) {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    {α : Ordinal.{u}} {A : LinOrd.{u}} (hA : OrigLvl C α A) : Lvl C α A :=
  hA.lvl fun _ _ hD ↦
    (hC.equi_or_equi_orderDual hPFA hMin hDich hD).imp (fun e ↦ e.1) fun e ↦ e.1

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
