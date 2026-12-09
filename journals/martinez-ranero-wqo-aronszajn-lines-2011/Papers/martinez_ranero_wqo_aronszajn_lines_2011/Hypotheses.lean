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

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.MooreLine
import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# The three cited results of Moore, as explicit hypotheses

[MR] relies on three results of J. T. Moore whose proofs (forcing arguments under `MA(ℵ₁)` and
`PFA`) are not formalized here. Each is carried as an explicit `Prop`-valued hypothesis whose
body is exactly the cited statement, **including its forcing-axiom antecedent**:

* `MooreMinimality`: `MA(ℵ₁)` implies that every Countryman line is minimal, i.e. embeds into
  each of its uncountable suborders (Moore 2007, Theorem 1.6; [MR] Fact 3.10).
* `MooreUniversality`: under `PFA`, for every Countryman line `C`, every Aronszajn line embeds
  into `η_C` (Moore 2009, Theorem 1.2; [MR] Theorem 1.4).
* `MooreDichotomy`: under `PFA`, every Aronszajn line `A` is bi-embeddable with `η_C`, or
  contains a nonempty interval bi-embeddable with `C` or with `C*` (Moore 2009,
  Proposition 6.1; [MR] Theorem 3.12).

These are hypotheses, not axioms or `megatheorem`s: the axiom checker of this repository
admits only `propext`, `Classical.choice` and `Quot.sound` in paper packages, and canonical
`megatheorem`s may only be declared in `PaperLib`. Because each hypothesis contains its own
forcing-axiom antecedent, it is a statement that Moore proved (or, for `MooreDichotomy`, stated)
in ZFC; a theorem of this package that assumes it asserts nothing beyond the cited result.

**Universe convention.** `Cardinal.MartinsAxiom (ℵ₁ : Cardinal.{u})` and
`Forcing.ProperForcingAxiom.{u}` quantify over forcing notions in `Type u`, and the linear orders
are taken in the same `Type u`. Reading `Type u` as `V_κ` for an inaccessible `κ`, these are
the usual `MA(ℵ₁)` and `PFA`, and every forcing notion used by Moore for orders of size `ℵ₁`
lies in `Type u`.

This module also derives the elementary consequences used in [MR]: Fact 3.10, Fact 3.11,
Theorems 1.3, 1.4 and 3.12 in the paper's numbering, the greatest-element property of `η_C`,
and the fact that under `PFA` every Countryman line is bi-embeddable with `C` or with `C*`.
Moore's basis theorem ([MR] Theorem 1.3) is **derived** from `MooreDichotomy`, not assumed.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `MooreMinimality`, `MooreUniversality`, `MooreDichotomy`: the three hypotheses.
- `fact_3_10`, `fact_3_11`: [MR] Facts 3.10 and 3.11 (`MA(ℵ₁)`), for every Countryman line.
- `theorem_1_3`, `theorem_1_4`, `theorem_3_12`: [MR] Theorems 1.3, 1.4, 3.12 (`PFA`).
- `MooreEta.equi_of_orderEmbedding`, `MooreEta.equi_of_isCountryman`: under `PFA`, `η_C` is the
  greatest Aronszajn line and does not depend on `C`.
- `IsCountryman.equi_or_equi_orderDual`: under `PFA`, every Countryman line is bi-embeddable
  with `C` or with `C*`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Sections 1 and 3.
- J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*, Michigan
  Math. J. 55 (2007), no. 2, 437–457, Theorem 1.6, DOI: 10.1307/mmj/1187647002.
- J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), no. 1, 121–131,
  Theorem 1.2 and Proposition 6.1, DOI: 10.4310/MRL.2009.v16.n1.a12.
- J. T. Moore, *A five element basis for the uncountable linear orders*, Ann. of Math. (2) 163
  (2006), 669–688, DOI: 10.4007/annals.2006.163.669 (the basis theorem, [MR] Theorem 1.3).
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open OrderDual PaperLib.Order.Laver

/-! ## The hypotheses -/

/-- **Minimality of Countryman lines under `MA(ℵ₁)`** (cited, not proved): Martin's Axiom at
`ℵ₁` implies that every Countryman line `D` embeds into each of its uncountable suborders `S`.

Source: J. T. Moore, *`ω₁` and `−ω₁` may be the only minimal uncountable linear orders*,
Michigan Math. J. 55 (2007), 437–457, Theorem 1.6 ("`MA(ℵ₁)` implies that every Countryman line
is minimal"). Moore notes that it is unclear who first proved it; a proof can be obtained using
techniques of Todorčević (Lipschitz maps on trees), and S. Todorčević, *Walks on Ordinals and
Their Characteristics* (2007), Theorem 2.1.12, essentially proves it. [MR] uses it as Fact 3.10,
citing *Walks*.

It is an explicit hypothesis because its proof is a ccc-forcing argument that is not
formalized here, and paper packages may not declare axioms or `megatheorem`s. The antecedent
`MA(ℵ₁)` is part of the hypothesis, so it is a ZFC theorem. Here `MA(ℵ₁)` is
`Cardinal.MartinsAxiom` for ccc preorders in `Type u`, and `D : Type u`. -/
@[expose] def MooreMinimality : Prop :=
  Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}) →
    ∀ (D : Type u) [LinearOrder D], IsCountryman D →
      ∀ S : Set D, Uncountable S → Nonempty (D ↪o S)

/-- **Moore's universal Aronszajn line** (cited, not proved): under `PFA`, for every
Countryman line `C`, every Aronszajn line embeds into `η_C = MooreEta C`.

Source: J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
Theorem 1.2 ("(PFA) Every Aronszajn line is isomorphic to a suborder of `η_C`", for a fixed
but arbitrary Countryman line `C`). Used by [MR] as Theorem 1.4.

It is an explicit hypothesis because its proof is a `PFA` argument that is not formalized
here, and paper packages may not declare axioms or `megatheorem`s. The antecedent `PFA` is part
of the hypothesis, so it is a ZFC theorem. Here `PFA` is `Forcing.ProperForcingAxiom.{u}`
(proper posets in `Type u`), and `C`, `A : Type u`. -/
@[expose] def MooreUniversality : Prop :=
  Forcing.ProperForcingAxiom.{u} →
    ∀ (C : Type u) [LinearOrder C], IsCountryman C →
      ∀ (A : Type u) [LinearOrder A], Order.IsAronszajnLine A → Nonempty (A ↪o MooreEta C)

/-- **Moore's dichotomy for Aronszajn lines** (cited, not proved): under `PFA`, for every
Countryman line `C` and every Aronszajn line `A`, either `A` is bi-embeddable with `η_C`, or
`A` contains a nonempty interval (a nonempty order-convex set) bi-embeddable with `C` or with
`C*`.

Source: J. T. Moore, *A universal Aronszajn line*, Math. Res. Lett. 16 (2009), 121–131,
Proposition 6.1, stated in the concluding remarks **without proof**. As printed, its first
alternative reads "bi-embeddable with `C`"; this is a misprint for `η_C` (as printed the
statement is false: `η_C` itself is an Aronszajn line that is not bi-embeddable with `C`, since
`C* ⪯ η_C` but `C* ⋠ C`, and every interval of `η_C` with at least two points contains a copy
of `η_C` (hence of `C*`), and an interval bi-embeddable with `C` is uncountable). [MR] uses the
corrected form as Theorem 3.12, citing Moore.

It is an explicit hypothesis because no written proof is available to formalize, and paper
packages may not declare axioms or `megatheorem`s. The antecedent `PFA` is part of the
hypothesis. Here `PFA` is `Forcing.ProperForcingAxiom.{u}` and `C`, `A : Type u`. -/
@[expose] def MooreDichotomy : Prop :=
  Forcing.ProperForcingAxiom.{u} →
    ∀ (C : Type u) [LinearOrder C] (A : Type u) [LinearOrder A],
      IsCountryman C → Order.IsAronszajnLine A →
        Equi A (MooreEta C) ∨
          ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ)

/-! ## Consequences of minimality (`MA(ℵ₁)`) -/

section Minimality

variable {C : Type u} [LinearOrder C]

/-- **[MR] Fact 3.10** (`MA(ℵ₁)`): a Countryman line `C` is bi-embeddable with each of its
uncountable suborders.

[MR] states this for its fixed (`ℵ₁`-dense) Countryman line `C`; it is stated here for every
Countryman line. -/
theorem fact_3_10 (hMin : MooreMinimality.{u})
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C)
    (S : Set C) (hS : Uncountable S) : Equi C S :=
  ⟨hMin hma C hC S hS, ⟨OrderEmbedding.subtype _⟩⟩

/-- **[MR] Fact 3.11** (`MA(ℵ₁)`): a Countryman line `C` is bi-embeddable with its
lexicographic square `C ×ₗ C`.

[MR] proves this from Fact 3.10 and Fact 3.9 (a Countryman line contains no Suslin suborder)
for its fixed `ℵ₁`-dense `C`. Here it is proved for every Countryman line, without Fact 3.9:
`C ×ₗ C` is itself Countryman (`IsCountryman.lexSquare`), so by minimality it embeds into the
copy `{(c, c₀) : c ∈ C}` of `C`. -/
theorem fact_3_11 (hMin : MooreMinimality.{u})
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C) :
    Equi C (C ×ₗ C) := by
  have : Uncountable C := hC.uncountable
  obtain ⟨f⟩ : Emb C (C ×ₗ C) := emb_lex_left
  have hS : Uncountable (Set.range f) := f.orderIso.toEquiv.uncountable_iff.mp inferInstance
  obtain ⟨g⟩ := hMin hma _ hC.lexSquare _ hS
  exact ⟨⟨f⟩, ⟨g.trans f.orderIso.symm.toOrderEmbedding⟩⟩

/-- [MR] Fact 3.10 under `PFA` (which implies `MA(ℵ₁)`). -/
theorem fact_3_10_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
    (hC : IsCountryman C) (S : Set C) (hS : Uncountable S) : Equi C S :=
  fact_3_10 hMin hPFA.martinsAxiom_aleph_one hC S hS

/-- [MR] Fact 3.11 under `PFA` (which implies `MA(ℵ₁)`). -/
theorem fact_3_11_of_pfa (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
    (hC : IsCountryman C) : Equi C (C ×ₗ C) :=
  fact_3_11 hMin hPFA.martinsAxiom_aleph_one hC

/-- Under `MA(ℵ₁)`, an uncountable order embedding into a Countryman line `C` is bi-embeddable
with `C`. -/
theorem IsCountryman.equi_of_orderEmbedding (hMin : MooreMinimality.{u})
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hC : IsCountryman C)
    {D : Type u} [LinearOrder D] (hD : Uncountable D) (f : D ↪o C) : Equi D C := by
  have hS : Uncountable (Set.range f) := f.orderIso.toEquiv.uncountable_iff.mp hD
  obtain ⟨g⟩ := hMin hma C hC _ hS
  exact ⟨⟨f⟩, ⟨g.trans f.orderIso.symm.toOrderEmbedding⟩⟩

end Minimality

/-! ## Consequences of universality and of the dichotomy (`PFA`) -/

section PFA

variable {C : Type u} [LinearOrder C] {A : Type u} [LinearOrder A]

/-- **[MR] Theorem 1.4** (`PFA`, Moore): every Aronszajn line embeds into `η_C`, for any
Countryman line `C`. -/
theorem theorem_1_4 (hPFA : Forcing.ProperForcingAxiom.{u}) (hUniv : MooreUniversality.{u})
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) : Nonempty (A ↪o MooreEta C) :=
  hUniv hPFA C hC A hA

/-- **[MR] Theorem 3.12** (`PFA`, Moore): an Aronszajn line `A` is bi-embeddable with `η_C`,
or contains a nonempty interval bi-embeddable with `C` or with `C*`. -/
theorem theorem_3_12 (hPFA : Forcing.ProperForcingAxiom.{u}) (hDich : MooreDichotomy.{u})
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) :
    Equi A (MooreEta C) ∨ ∃ I : Set A, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ) :=
  hDich hPFA C A hC hA

/-- **[MR] Theorem 1.3** (`PFA`, Moore's basis theorem for Aronszajn lines): every Aronszajn
line contains a copy of `C` or a copy of `C*`, for any Countryman line `C`.

Derived from the dichotomy (`theorem_3_12`) and `C ⪯ η_C`; it is not a separate
hypothesis. -/
theorem theorem_1_3 (hPFA : Forcing.ProperForcingAxiom.{u}) (hDich : MooreDichotomy.{u})
    (hC : IsCountryman C) (hA : Order.IsAronszajnLine A) :
    Nonempty (C ↪o A) ∨ Nonempty (Cᵒᵈ ↪o A) := by
  rcases theorem_3_12 hPFA hDich hC hA with h | ⟨I, -, -, h | h⟩
  · exact Or.inl (Emb.trans (MooreEta.nonempty_orderEmbedding (C := C)) h.2)
  · exact Or.inl (h.2.trans ⟨OrderEmbedding.subtype _⟩)
  · exact Or.inr (h.2.trans ⟨OrderEmbedding.subtype _⟩)

/-- Under `PFA`, an Aronszajn line into which `η_C` embeds is bi-embeddable with `η_C` ([MR],
remark opening Section 4). -/
theorem MooreEta.equi_of_orderEmbedding (hPFA : Forcing.ProperForcingAxiom.{u})
    (hUniv : MooreUniversality.{u}) (hC : IsCountryman C) (hA : Order.IsAronszajnLine A)
    (h : Nonempty (MooreEta C ↪o A)) : Equi A (MooreEta C) :=
  ⟨theorem_1_4 hPFA hUniv hC hA, h⟩

/-- Under `PFA`, `η_C` is the greatest Aronszajn line: it is an Aronszajn line, and every
Aronszajn line embeds into it. -/
theorem MooreEta.isGreatest (hPFA : Forcing.ProperForcingAxiom.{u})
    (hUniv : MooreUniversality.{u}) (hC : IsCountryman C) :
    Order.IsAronszajnLine (MooreEta C) ∧
      ∀ (B : Type u) [LinearOrder B], Order.IsAronszajnLine B → Nonempty (B ↪o MooreEta C) :=
  ⟨hC.isAronszajnLine_mooreEta, fun _ _ hB ↦ theorem_1_4 hPFA hUniv hC hB⟩

/-- Under `PFA`, `η_C` does not depend on the Countryman line `C` up to bi-embeddability. -/
theorem MooreEta.equi_of_isCountryman (hPFA : Forcing.ProperForcingAxiom.{u})
    (hUniv : MooreUniversality.{u}) (hC : IsCountryman C) {C' : Type u} [LinearOrder C']
    (hC' : IsCountryman C') : Equi (MooreEta C) (MooreEta C') :=
  ⟨theorem_1_4 hPFA hUniv hC' hC.isAronszajnLine_mooreEta,
    theorem_1_4 hPFA hUniv hC hC'.isAronszajnLine_mooreEta⟩

/-- Under `PFA`, every Countryman line `D` is bi-embeddable with `C` or with `C*`, for any
Countryman line `C` (Moore's basis theorem plus minimality). -/
theorem IsCountryman.equi_or_equi_orderDual (hPFA : Forcing.ProperForcingAxiom.{u})
    (hMin : MooreMinimality.{u}) (hDich : MooreDichotomy.{u}) (hC : IsCountryman C)
    {D : Type u} [LinearOrder D] (hD : IsCountryman D) : Equi D C ∨ Equi D Cᵒᵈ := by
  have hma := hPFA.martinsAxiom_aleph_one
  rcases theorem_1_3 hPFA hDich hC hD.isAronszajnLine with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inl (hD.equi_of_orderEmbedding hMin hma hC.uncountable f).symm
  · exact Or.inr (hD.equi_of_orderEmbedding hMin hma hC.orderDual.uncountable f).symm

end PFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
