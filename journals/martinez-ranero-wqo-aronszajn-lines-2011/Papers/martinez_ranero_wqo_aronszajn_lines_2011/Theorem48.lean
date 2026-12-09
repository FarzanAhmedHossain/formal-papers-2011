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


public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.LevelBQO
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.LiteralClass
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Thm45

/-!
# [MR] Lemma 4.7 and Theorem 4.8 for a given densely ordered Countryman line

This file assembles [MR] Theorem 4.8 ("(PFA) the class of Aronszajn lines is
better-quasi-ordered by embeddability") **relative to a given densely ordered Countryman line
`C`**, under `PFA` and the three cited hypotheses of `Hypotheses.lean`. The final headline
theorems (in `Main.lean`) remove the parameter `C` using the existence of such a line in ZFC.

## Final assembly (repair of [MR]'s last step)

[MR] ends with "the class of Aronszajn lines is bqo" after proving that each `𝒜^α` is bqo; the
passage to the union over `α < ω₂` and the addition of `η_C` are not spelled out. Here: an
Aronszajn line `A` either contains `η_C` (and then `A ≡ η_C` by universality, [MR] Thm 1.4), or
is fragmented, hence in `⋃_{α<ω₂} 𝒜^α` (Theorem 4.5, `inH_of_isFragmented`), which is bqo by the
rank lemma (`inH_bqo`). The code `A ↦ inl ⋆` / `inr A` into `PUnit ⊕ ⋃_{α<ω₂} 𝒜^α` reflects
embeddability, and the disjoint sum of two bqos is bqo (`PaperLib.Order.BQO.IsBQO.sum`).

## The choice of `C`

[MR] fixes an `ℵ₁`-dense Countryman line (Definition 3.7, `IsAleph1Dense`). Only its density is
used, so the results below assume `[DenselyOrdered C]`, which every `ℵ₁`-dense line satisfies
(`IsAleph1Dense.denselyOrdered`).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsAleph1Dense`: [MR] Definition 3.7.
- `lemma_4_7`: [MR] Lemma 4.7 (repaired hierarchy; `MA(ℵ₁)` and minimality only).
- `isBQO_isFragmented`: the fragmented Aronszajn lines are bqo.
- `theorem_4_8_of_isCountryman`, `isBetterQuasiOrder_of_isCountryman`,
  `theorem_1_2_of_isCountryman`, `theorem_1_2_seq_of_isCountryman`: [MR] Theorems 4.8 and 1.2
  for a given densely ordered Countryman line.
- `theorem_4_8_literal_of_isCountryman`, `theorem_1_2_literal_of_isCountryman`: the same for
  the literal class `𝒜` of [MR] §1 (countable orders included).

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Definition 3.7, Lemma 4.7, Theorems 1.2 and 4.8.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal PaperLib.Order.Laver PaperLib.Order.BQO

/-! ### `ℵ₁`-dense lines -/

/-- **`ℵ₁`-dense** linear order ([MR] Definition 3.7): cardinality `ℵ₁`, no end-points, and
between any two elements there are exactly `ℵ₁` elements. -/
structure IsAleph1Dense (A : Type u) [LinearOrder A] : Prop where
  /-- `#A = ℵ₁`. -/
  mk_eq : #A = ℵ₁
  /-- `A` has no least element. -/
  noMin : NoMinOrder A
  /-- `A` has no greatest element. -/
  noMax : NoMaxOrder A
  /-- Every nonempty open interval has exactly `ℵ₁` elements. -/
  mk_Ioo : ∀ a b : A, a < b → #(Set.Ioo a b) = ℵ₁

/-- An `ℵ₁`-dense line is densely ordered. -/
theorem IsAleph1Dense.denselyOrdered {A : Type u} [LinearOrder A] (h : IsAleph1Dense A) :
    DenselyOrdered A := by
  refine ⟨fun a b hab ↦ ?_⟩
  have hne : (Set.Ioo a b).Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, h.mk_Ioo a b hab]
    exact aleph_pos 1 |>.ne'
  obtain ⟨c, hc⟩ := hne
  exact ⟨c, hc⟩

variable {C : Type u} [LinearOrder C]

/-! ### [MR] Lemma 4.7 -/

/-- **[MR] Lemma 4.7** (`MA(ℵ₁)`), for the repaired hierarchy `Lvl` and a densely ordered
Countryman line `C`: for every `α < ω₂`, the lines `D^+_α = DD C α true` and
`D^-_α = DD C α false` lie in `𝒜^α`, are Aronszajn lines of rank exactly `α`, and are
incomparable; moreover

1. `C × D^+_α ≡ D^+_α` and `C* × D^-_α ≡ D^-_α`;
2. `D^+_α ⪯ C × D^-_α` and `D^-_α ⪯ C* × D^+_α`;
3. every `A ∈ 𝒜^α` satisfies `A ≡ D^+_α`, or `A ≡ D^-_α`, or `A ≺ D^+_α` and `A ≺ D^-_α`
   (strict, as [MR] states; [MR]'s proof gives only `⪯`).

[MR] states the lemma under `MA(ℵ₁)`. For the repaired hierarchy `Lvl`, `MA(ℵ₁)` plus
`MooreMinimality` suffice, and that is what is proved. For the literal Definition 4.4, clause (3)
at `α = 0` would need every Countryman line to be `≡ C` or `≡ C*`, which is consistently false
under `MA(ℵ₁)` alone (Moore–Todorčević 2026, arXiv:2610.05574; Polymeris 2026,
arXiv:2610.05582) and follows under `PFA`. -/
theorem lemma_4_7 (hMin : MooreMinimality.{u})
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u})) (hCc : IsCountryman C)
    [DenselyOrdered C] {α : Ordinal.{u}} (hα : α < ω_ 2) :
    (∀ b, Lvl C α (DD C α b) ∧ Order.IsAronszajnLine (DD C α b) ∧ rank C (DD C α b) = α) ∧
      ¬ Nonempty (DD C α true ↪o DD C α false) ∧ ¬ Nonempty (DD C α false ↪o DD C α true) ∧
      (Equi (C ×ₗ DD C α true) (DD C α true) ∧ Equi (Cᵒᵈ ×ₗ DD C α false) (DD C α false)) ∧
      (Nonempty (DD C α true ↪o C ×ₗ DD C α false) ∧
        Nonempty (DD C α false ↪o Cᵒᵈ ×ₗ DD C α true)) ∧
      ∀ A : LinOrd.{u}, Lvl C α A →
        Equi A (DD C α true) ∨ Equi A (DD C α false) ∨
          ∀ b, Nonempty (A ↪o DD C α b) ∧ ¬ Nonempty (DD C α b ↪o A) := by
  have hC := hypC_of_martinsAxiom hMin hma hCc
  have hα' := card_le_aleph_one_iff_lt_omega2.mpr hα
  refine ⟨fun b ↦ ⟨DD_mem hC hα' b, DD_isAronszajnLine hC hα' b, DD_rank hC hα' b⟩,
    DD_incomparable hC hα' true, DD_incomparable hC hα' false,
    ⟨lemma47_one hC hα' true, lemma47_one hC hα' false⟩,
    ⟨lemma47_two hC hα' true, lemma47_two hC hα' false⟩, fun A hA ↦ ?_⟩
  exact (lemma47_three hC hα' hA).imp_right (Or.imp_right And.right)

/-! ### [MR] Theorem 4.8 -/

section Theorem48

variable (hPFA : Forcing.ProperForcingAxiom.{u}) (hUniv : MooreUniversality.{u})
  (hDich : MooreDichotomy.{u}) (hCc : IsCountryman C)
include hPFA hDich hCc

/-- **The fragmented Aronszajn lines are bqo** under embeddability (`PFA`, relative to
`HypC C`). -/
theorem isBQO_isFragmented (hC : HypC C) :
    IsBQO (fun A B : {A : LinOrd.{u} // IsFragmented C A} ↦ Emb A.1 B.1) :=
  IsBQO.of_reflect (fun A ↦ (⟨A.1, inH_of_isFragmented hPFA hDich hCc hC A.2⟩ : EmbQ (InH C)))
    (fun _ _ hAB ↦ hAB) (inH_bqo hC)

include hUniv in
/-- **[MR] Theorem 4.8, relative to `HypC C`**: under `PFA`, universality and the dichotomy,
the Aronszajn lines (carriers in `Type u`) are bqo under embeddability. -/
theorem isBQO_aronszajnLine_of_hypC (hC : HypC C) :
    IsBQO (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Emb A.1 B.1) := by
  classical
  have key : ∀ A : {L : LinOrd.{u} // Order.IsAronszajnLine L},
      ∃ s : PUnit.{1} ⊕ EmbQ (InH C),
        Sum.elim (fun _ ↦ Emb (MooreEta C) A.1) (fun X : EmbQ (InH C) ↦ Equi A.1 X.1) s := by
    intro A
    by_cases hη : Emb (MooreEta C) A.1
    · exact ⟨Sum.inl PUnit.unit, hη⟩
    · exact ⟨Sum.inr ⟨A.1, inH_of_isFragmented hPFA hDich hCc hC ⟨A.2, hη⟩⟩, Equi.refl _⟩
  choose σ hσ using key
  refine IsBQO.of_reflect σ (fun A B hAB ↦ ?_)
    (IsBQO.sum (bqo_of_wellFoundedLT PUnit.{1}) (inH_bqo hC))
  have hA := hσ A
  have hB := hσ B
  revert hA hB hAB
  generalize σ A = s
  generalize σ B = t
  intro hAB hA hB
  cases hAB with
  | inl _ =>
    exact Emb.trans (theorem_1_4 hPFA hUniv hCc A.2) (hB : Emb (MooreEta C) B.1)
  | @inr X Y hXY =>
    have hXY' : Emb X.1 Y.1 := hXY
    exact (hA : Equi A.1 X.1).1.trans (hXY'.trans (hB : Equi B.1 Y.1).2)

variable (hMin : MooreMinimality.{u}) [DenselyOrdered C]
include hUniv hMin

/-- **[MR] Theorem 4.8** for a given densely ordered Countryman line `C` (`PFA` and the three
cited hypotheses): the Aronszajn lines with carriers in `Type u` are bqo under embeddability, in
the locally-constant-map form `PaperLib.Order.BQO.IsBQO`. -/
theorem theorem_4_8_of_isCountryman :
    IsBQO (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  isBQO_aronszajnLine_of_hypC hPFA hUniv hDich hCc (hypC_of_pfa hPFA hMin hCc)

/-- **[MR] Theorem 4.8** for a given densely ordered Countryman line `C`, stated with
`Descriptive.IsBetterQuasiOrder`. -/
theorem isBetterQuasiOrder_of_isCountryman :
    Descriptive.IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) := by
  have : IsTrans {L : LinOrd.{u} // Order.IsAronszajnLine L}
      (fun A B ↦ Nonempty (A.1 ↪o B.1)) := ⟨fun _ _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩
  rw [← isBQO_iff_isBetterQuasiOrder]
  exact theorem_4_8_of_isCountryman hPFA hUniv hDich hCc hMin

/-- **[MR] Theorem 1.2** for a given densely ordered Countryman line `C`: the Aronszajn lines
are well-quasi-ordered by embeddability. -/
theorem theorem_1_2_of_isCountryman :
    WellQuasiOrdered
      (fun A B : {L : LinOrd.{u} // Order.IsAronszajnLine L} ↦ Nonempty (A.1 ↪o B.1)) :=
  (theorem_4_8_of_isCountryman hPFA hUniv hDich hCc hMin).wellQuasiOrdered

/-- **[MR] Theorem 1.2**, sequence form, for a given densely ordered Countryman line `C`: in
every sequence of Aronszajn lines there are `i < j` with `A i ⪯ A j`. -/
theorem theorem_1_2_seq_of_isCountryman (A : ℕ → Type u) [∀ n, LinearOrder (A n)]
    (hA : ∀ n, Order.IsAronszajnLine (A n)) : ∃ i j, i < j ∧ Nonempty (A i ↪o A j) :=
  theorem_1_2_of_isCountryman hPFA hUniv hDich hCc hMin fun n ↦ ⟨LinOrd.of (A n), hA n⟩

/-- **[MR] Theorem 4.8 for the literal class `𝒜`** of [MR] §1 (countable orders included),
for a given densely ordered Countryman line `C`. -/
theorem theorem_4_8_literal_of_isCountryman :
    IsBQO (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) :=
  isBQO_literal_of_isBQO (theorem_4_8_of_isCountryman hPFA hUniv hDich hCc hMin)

/-- **[MR] Theorem 1.2 for the literal class `𝒜`** of [MR] §1, for a given densely ordered
Countryman line `C`. -/
theorem theorem_1_2_literal_of_isCountryman :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // IsLiteralA L} ↦ Nonempty (A.1 ↪o B.1)) :=
  (theorem_4_8_literal_of_isCountryman hPFA hUniv hDich hCc hMin).wellQuasiOrdered

end Theorem48

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
