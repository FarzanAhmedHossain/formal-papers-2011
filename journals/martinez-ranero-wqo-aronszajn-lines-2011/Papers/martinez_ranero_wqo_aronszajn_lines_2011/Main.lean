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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Theorem48
import Papers.martinez_ranero_wqo_aronszajn_lines_2011.CountrymanExistence

/-!
# Headline theorems of [MR]: Aronszajn lines are wqo and bqo under `PFA`

This file states the main results of C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*
([MR]):

* **[MR] Theorem 1.2** (`PFA`): the class of Aronszajn lines is well-quasi-ordered by
  embeddability (`theorem_1_2`, and the sequence form `theorem_1_2_seq`);
* **[MR] Theorem 4.8** (`PFA`): it is even better-quasi-ordered (`theorem_4_8`).

Embeddability is `Nonempty (A ↪o B)`; [MR]'s `A ⪯ B` ("there is a strictly increasing map
`A → B`") is the same thing for linear orders. No quotient by bi-embeddability is needed: wqo and
bqo are statements about the quasi-order itself.

**Hypotheses.** Besides `PFA` (`Forcing.ProperForcingAxiom.{u}`), the theorems assume the three
cited results of J. T. Moore that [MR] uses without proof, as explicit `Prop` hypotheses
(`Hypotheses.lean`): `MooreMinimality` (Moore 2007), `MooreUniversality` (Moore 2009,
Theorem 1.2) and `MooreDichotomy` (Moore 2009, Proposition 6.1). These are results Moore proved
(or, for `MooreDichotomy`, stated without proof). Each contains its own forcing-axiom
antecedent, so it is exactly the cited statement (`MooreDichotomy` in its corrected form, as
used by [MR] Thm 3.12).

**The line `C`.** [MR] fixes a Countryman line `C`, whose existence in ZFC (Shelah) it cites.
Here that existence is **proved** (`CountrymanExistence.lean`), and the proofs below
instantiate the relative results of `Theorem48.lean` with the densely ordered Countryman line
`DenseCountrymanLine`. The statements below do not mention `C`.

**The literal class.** [MR] §1 calls a line Aronszajn if it contains no `ω₁`, no `ω₁*` and no
uncountable separable suborder, without requiring uncountability. The `_literal` theorems state
the results for that class (`IsLiteralA`), which also contains every countable order.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `theorem_1_2`, `theorem_1_2_seq`: [MR] Theorem 1.2.
- `theorem_4_8`: [MR] Theorem 4.8.
- `theorem_1_2_literal`, `theorem_4_8_literal`: the same for the literal class of [MR] §1.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Theorems 1.2 and 4.8.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open PaperLib.Order.BQO

section Headline

variable (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
  (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u})
include hPFA hMin hUniv hDich

/-- **[MR] Theorem 1.2** (`PFA`): the Aronszajn lines (carriers in `Type u`) are
well-quasi-ordered by embeddability. Assumes the three cited results of Moore
(`MooreMinimality`, `MooreUniversality`, `MooreDichotomy`) as explicit hypotheses. -/
theorem theorem_1_2 :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_1_2_of_isCountryman hPFA hUniv hDich isCountryman_denseCountrymanLine hMin

/-- **[MR] Theorem 1.2** (`PFA`), sequence form: every sequence `A 0, A 1, …` of Aronszajn lines
has indices `i < j` with `A i ⪯ A j`. -/
theorem theorem_1_2_seq (A : ℕ → Type u) [∀ n, LinearOrder (A n)]
    (hA : ∀ n, Order.IsAronszajnLine (A n)) : ∃ i j, i < j ∧ Nonempty (A i ↪o A j) :=
  theorem_1_2_seq_of_isCountryman hPFA hUniv hDich isCountryman_denseCountrymanLine hMin A hA

/-- **[MR] Theorem 4.8** (`PFA`): the Aronszajn lines (carriers in `Type u`) are
better-quasi-ordered by embeddability. Assumes the three cited results of Moore as explicit
hypotheses. -/
theorem theorem_4_8 :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  isBetterQuasiOrder_of_isCountryman hPFA hUniv hDich isCountryman_denseCountrymanLine hMin

/-- **[MR] Theorem 1.2 for the literal class `𝒜`** of [MR] §1 (`PFA`): the linear orders with
no `ω₁`, no `ω₁*` and no uncountable suborder of real type (countable orders included) are
well-quasi-ordered by embeddability. -/
theorem theorem_1_2_literal :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) :=
  theorem_1_2_literal_of_isCountryman hPFA hUniv hDich isCountryman_denseCountrymanLine hMin

/-- **[MR] Theorem 4.8 for the literal class `𝒜`** of [MR] §1 (`PFA`): the class is
better-quasi-ordered by embeddability. -/
theorem theorem_4_8_literal :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) := by
  have : IsTrans {L : LinOrd.{u} // IsLiteralA L} (fun A B ↦ Nonempty (A.1 ↪o B.1)) :=
    ⟨fun _ _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩
  rw [← isBQO_iff_isBetterQuasiOrder]
  exact theorem_4_8_literal_of_isCountryman hPFA hUniv hDich isCountryman_denseCountrymanLine hMin

end Headline

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
