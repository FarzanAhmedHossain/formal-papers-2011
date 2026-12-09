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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Main

/-!
# Non-vacuity witnesses (ZFC)

The headline theorems of `Main.lean` and the labelled results of [MR] quantify over Aronszajn
lines, the literal class `IsLiteralA`, Countryman lines, fragmented lines and the hierarchy
`Lvl`. This file shows, in ZFC (no forcing axiom and none of the three cited hypotheses), that
none of these is empty and that the relevant dichotomies have both sides inhabited:

* there are Aronszajn lines (`nonempty_aronszajnLine`), including two incomparable ones
  (`exists_incomparable_aronszajnLines`), so the wqo of [MR] Theorem 1.2 is not about a class
  of pairwise bi-embeddable lines;
* the literal class `𝒜` contains uncountable members and countable ones
  (`isLiteralA_denseCountrymanLine`, `isLiteralA_rat`);
* the binders `IsCountryman C` and `[DenselyOrdered C]` of [MR] Lemma 4.7 and Theorem 4.5 are
  jointly satisfied, by `DenseCountrymanLine` (`denseCountrymanLine_binders`);
* `η_C` is an Aronszajn line (`isAronszajnLine_mooreEta_denseCountrymanLine`) and is not
  fragmented, while `C` itself is fragmented and lies in level `0` of the hierarchy
  (`isFragmented_self`, `lvl_zero_self`); so both sides of [MR] Theorem 4.5 are inhabited.

`PFA` and the three cited hypotheses `MooreMinimality`, `MooreUniversality` and
`MooreDichotomy` are **not** witnessed: `PFA` is independent of ZFC, and the three hypotheses are
results Moore proved (or, for `MooreDichotomy`, stated without proof), whose proofs are not
formalized here.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `nonempty_aronszajnLine`, `exists_incomparable_aronszajnLines`
- `isLiteralA_denseCountrymanLine`, `isLiteralA_rat`
- `denseCountrymanLine_binders`
- `isAronszajnLine_mooreEta_denseCountrymanLine`, `not_isFragmented_mooreEta`
- `isFragmented_self`, `lvl_zero_self`

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.Laver

/-- There is an Aronszajn line in every universe (ZFC): the class of [MR] Theorems 1.2 and 4.8
is nonempty. -/
theorem nonempty_aronszajnLine : Nonempty {L : LinOrd.{u} // Order.IsAronszajnLine L} :=
  ⟨⟨LinOrd.of DenseCountrymanLine.{u}, isCountryman_denseCountrymanLine.isAronszajnLine⟩⟩

/-- There are two **incomparable** Aronszajn lines (ZFC): a Countryman line `C` and its reverse
`C*`. -/
theorem exists_incomparable_aronszajnLines :
    ∃ A B : {L : LinOrd.{u} // Order.IsAronszajnLine L},
      ¬ Nonempty (A.1 ↪o B.1) ∧ ¬ Nonempty (B.1 ↪o A.1) := by
  have hC := isCountryman_denseCountrymanLine.{u}
  refine ⟨⟨LinOrd.of DenseCountrymanLine.{u}, hC.isAronszajnLine⟩,
    ⟨LinOrd.of DenseCountrymanLine.{u}ᵒᵈ, hC.orderDual.isAronszajnLine⟩, ?_, ?_⟩
  · exact not_nonempty_iff.mpr hC.isEmpty_orderEmbedding_orderDual
  · exact not_nonempty_iff.mpr hC.isEmpty_orderDual_orderEmbedding

/-- The literal class `𝒜` of [MR] §1 has an uncountable member. -/
theorem isLiteralA_denseCountrymanLine :
    IsLiteralA DenseCountrymanLine.{u} ∧ ¬ Countable DenseCountrymanLine.{u} :=
  isAronszajnLine_iff_isLiteralA.mp isCountryman_denseCountrymanLine.isAronszajnLine

/-- The literal class `𝒜` of [MR] §1 contains countable orders, e.g. `ℚ`. -/
theorem isLiteralA_rat : IsLiteralA (ULift.{u} ℚ) :=
  IsLiteralA.of_countable _

/-- The binders `IsCountryman C` and `[DenselyOrdered C]` of [MR] Lemma 4.7 (`lemma_4_7`) and
Theorem 4.5 (`theorem_4_5`) are jointly satisfied in ZFC, by `DenseCountrymanLine`. -/
theorem denseCountrymanLine_binders :
    IsCountryman DenseCountrymanLine.{u} ∧ DenselyOrdered DenseCountrymanLine.{u} :=
  ⟨isCountryman_denseCountrymanLine, inferInstance⟩

/-- `η_C` is an Aronszajn line for the Countryman line `C = DenseCountrymanLine` (ZFC). -/
theorem isAronszajnLine_mooreEta_denseCountrymanLine :
    Order.IsAronszajnLine (MooreEta DenseCountrymanLine.{u}) :=
  isCountryman_denseCountrymanLine.isAronszajnLine_mooreEta

/-- `η_C` is not fragmented ([MR] Definition 4.1): it embeds into itself. -/
theorem not_isFragmented_mooreEta {C : Type u} [LinearOrder C] :
    ¬ IsFragmented C (MooreEta C) :=
  fun h ↦ h.2 ⟨RelEmbedding.refl _⟩

/-- A Countryman line `C` is a fragmented Aronszajn line ([MR] Definition 4.1): `η_C ⋠ C`,
since `C* ⪯ η_C` and `C* ⋠ C`. -/
theorem isFragmented_self {C : Type u} [LinearOrder C] (hC : IsCountryman C) :
    IsFragmented C C := by
  refine ⟨hC.isAronszajnLine, fun ⟨f⟩ ↦ ?_⟩
  obtain ⟨g⟩ := MooreEta.nonempty_orderDual_orderEmbedding (C := C)
  exact hC.isEmpty_orderDual_orderEmbedding.false (g.trans f)

/-- Every line `C` lies in level `0` of its own hierarchy ([MR] Definition 4.4, repaired). -/
theorem lvl_zero_self (C : Type u) [LinearOrder C] : Lvl C 0 (LinOrd.of C) :=
  Lvl.base (Or.inl ⟨RelEmbedding.refl _⟩)

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
