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

public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Lemma47

/-!
# Members of the repaired hierarchy are Aronszajn lines or countable

[MR] Lemma 4.7 asserts that `D^+_α`, `D^-_α` are "two incomparable **A-lines** of rank `α`".
Rank and incomparability are proved in `Lemma47.lean` (`DD_rank`, `DD_incomparable`); this
module proves the Aronszajn-line part:

* `isAronszajnLine_or_countable_sigma`: the class "Aronszajn line or countable" (equivalently:
  no `ω₁`, no `ω₁*`, no uncountable real type) is closed under lexicographic sums `Σₗ i, A i`
  over an index order of the same class (ZFC);
* `Lvl.isAronszajnLine_or_countable`: under `HypC C`, every member of every level `𝒜^α` of the
  repaired hierarchy is an Aronszajn line or countable; hence every **uncountable** member is an
  Aronszajn line (`Lvl.isAronszajnLine`);
* `DD_isAronszajnLine`: `D^±_α` is an Aronszajn line for `α < ω₂`.

Only ZFC reasoning is used on top of `HypC`.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `isAronszajnLine_or_countable_sigma`, `Lvl.isAronszajnLine`, `DD_isAronszajnLine`.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Lemma 4.7.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal OrderDual PaperLib.Order.Laver

/-- The internal form of "Aronszajn line or countable" for orders in `Type u`: no `ω₁`, no
`ω₁*`, no uncountable real type. -/
private structure NoBad (A : Type u) [LinearOrder A] : Prop where
  not_emb_omega1 : ¬ Emb Omega1.{u} A
  not_emb_omega1_dual : ¬ Emb (Omega1.{u})ᵒᵈ A
  countable_of_emb_real : ∀ S : Set A, Emb S ℝ → S.Countable

namespace NoBad

variable {A : Type u} [LinearOrder A] {B : Type u} [LinearOrder B]

private theorem iff : NoBad A ↔ Order.IsAronszajnLine A ∨ Countable A := by
  rw [isAronszajnLine_or_countable_iff.{u, u}]
  refine ⟨fun h ↦ ⟨?_, ?_, h.3⟩, fun h ↦ ⟨?_, ?_, h.2.2⟩⟩
  · exact not_nonempty_iff.mp h.1
  · exact not_nonempty_iff.mp h.2
  · exact fun ⟨f⟩ ↦ h.1.false f
  · exact fun ⟨f⟩ ↦ h.2.1.false f

private theorem of_emb (hB : NoBad B) (h : Emb A B) : NoBad A :=
  iff.mpr (isAronszajnLine_or_countable_of_orderEmbedding (iff.mp hB) h.some)

private theorem dual (h : NoBad A) : NoBad Aᵒᵈ :=
  iff.mpr (isAronszajnLine_or_countable_orderDual (iff.mp h))

section SigmaNoBad

variable {I : Type u} [LinearOrder I] {A : I → Type u} [∀ i, LinearOrder (A i)]

/-- The reverse of a lexicographic sum embeds into the reversed sum of the reversed summands. -/
private theorem emb_sigma_dual :
    Emb (Σₗ i, A i)ᵒᵈ (Σₗ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) := by
  refine Emb.ofStrictMono (fun x ↦ toLex (⟨toDual (ofLex (ofDual x)).1,
    toDual (ofLex (ofDual x)).2⟩ : Σ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ)) fun x y hxy ↦ ?_
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  change (toLex ⟨j, b⟩ : Σₗ i, A i) < toLex ⟨i, a⟩ at hxy
  change toLex (⟨toDual i, toDual a⟩ : Σ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) <
    toLex ⟨toDual j, toDual b⟩
  rcases hxy with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact Sigma.Lex.left _ _ (toDual_lt_toDual.mpr h)
  · exact Sigma.Lex.right _ _ (toDual_lt_toDual.mpr h)

/-- No `ω₁` in a lexicographic sum of orders without `ω₁` over an index without `ω₁`. -/
private theorem not_emb_omega1_sigma (hI : ¬ Emb Omega1.{u} I)
    (hA : ∀ i, ¬ Emb Omega1.{u} (A i)) : ¬ Emb Omega1.{u} (Σₗ i, A i) := by
  rintro ⟨f⟩
  let π : Omega1.{u} → I := fun a ↦ (ofLex (f a)).1
  have hπ : Monotone π := fun a b hab ↦ sigma_fst_le_of_le (f.monotone hab)
  let T : Set Omega1.{u} := {a | ∀ b < a, π b < π a}
  by_cases hT : T.Countable
  · have hcov : ∀ a, ∃ t ∈ T, π a = π t := by
      intro a
      let F : Set Omega1.{u} := {b | π b = π a}
      have hF : F.Nonempty := ⟨a, rfl⟩
      refine ⟨WellFounded.min wellFounded_lt F hF, fun b hb ↦ ?_,
        (WellFounded.min_mem _ F hF).symm⟩
      have hle := hπ hb.le
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have : b ∈ F := heq.trans (WellFounded.min_mem _ F hF)
      exact WellFounded.not_lt_min _ F this hb
    have : ∃ t ∈ T, ¬ ({b | π b = π t} : Set Omega1.{u}).Countable := by
      by_contra hc
      push Not at hc
      apply not_countable_omega1.{u}
      rw [← Set.countable_univ_iff]
      refine (hT.biUnion hc).mono fun a _ ↦ ?_
      obtain ⟨t, ht, hat⟩ := hcov a
      exact Set.mem_biUnion ht hat
    obtain ⟨t, -, ht⟩ := this
    apply hA (π t)
    exact Emb.trans (nonempty_omega1_orderEmbedding_of_not_countable _ ht) (Emb.ofStrictMono
      (fun b ↦ sget (π t) (f b.1) b.2) fun b b' hbb' ↦
        sget_lt _ _ (f.lt_iff_lt.mpr (show b.1 < b'.1 from hbb')))
  · apply hI
    exact Emb.trans (nonempty_omega1_orderEmbedding_of_not_countable T hT)
      (Emb.ofStrictMono (fun a ↦ π a.1) fun a b hab ↦ b.2 a.1 hab)

/-- No uncountable real type in a lexicographic sum of orders without one, over an index
without one. -/
private theorem countable_of_emb_real_sigma (hI : ∀ S : Set I, Emb S ℝ → S.Countable)
    (hA : ∀ i, ∀ S : Set (A i), Emb S ℝ → S.Countable) (S : Set (Σₗ i, A i)) (hS : Emb S ℝ) :
    S.Countable := by
  obtain ⟨g⟩ := hS
  let π : (Σₗ i, A i) → I := fun p ↦ (ofLex p).1
  let X : Set I := π '' S
  have hs : ∀ x : X, ∃ p ∈ S, π p = x := fun x ↦ x.2
  choose s hsS hsπ using hs
  have hX : X.Countable := hI X (Emb.ofStrictMono (fun x ↦ g ⟨s x, hsS x⟩) fun x x' hxx' ↦ by
    apply g.lt_iff_lt.mpr
    change s x < s x'
    apply sigma_lt_of_fst_lt
    change π (s x) < π (s x')
    rw [hsπ x, hsπ x']
    exact hxx')
  have hT : ∀ x : I, ({a : A x | toLex (⟨x, a⟩ : Σ i, A i) ∈ S} : Set (A x)).Countable :=
    fun x ↦ hA x _ (Emb.ofStrictMono (fun a ↦ g ⟨toLex ⟨x, a.1⟩, a.2⟩) fun a a' haa' ↦
      g.lt_iff_lt.mpr (show toLex (⟨x, a.1⟩ : Σ i, A i) < toLex ⟨x, a'.1⟩ from
        Sigma.Lex.right _ _ haa'))
  refine (hX.biUnion fun x _ ↦ (hT x).image fun a ↦ toLex (⟨x, a⟩ : Σ i, A i)).mono
    fun p hp ↦ ?_
  obtain ⟨i, a⟩ := p
  exact Set.mem_biUnion (x := i) ⟨toLex ⟨i, a⟩, hp, rfl⟩ ⟨a, hp, rfl⟩

/-- `NoBad` is closed under lexicographic sums with a `NoBad` index order. -/
private theorem sigma (hI : NoBad I) (hA : ∀ i, NoBad (A i)) : NoBad (Σₗ i, A i) := by
  refine ⟨not_emb_omega1_sigma hI.not_emb_omega1 fun i ↦ (hA i).not_emb_omega1,
    fun h ↦ ?_, countable_of_emb_real_sigma hI.countable_of_emb_real
      fun i ↦ (hA i).countable_of_emb_real⟩
  have h' : Emb Omega1.{u} (Σₗ i : Iᵒᵈ, (A (ofDual i))ᵒᵈ) :=
    (emb_dual_right.mpr h).trans emb_sigma_dual
  exact not_emb_omega1_sigma hI.dual.not_emb_omega1
    (fun i ↦ (hA (ofDual i)).dual.not_emb_omega1) h'

end SigmaNoBad

/-- A base line is `NoBad`. -/
private theorem of_isBase {B : Type u} [LinearOrder B] (hB : IsBase B) : NoBad B :=
  ⟨hB.not_emb_omega1, hB.not_emb_omega1_dual, hB.real⟩

end NoBad

/-- **The class "Aronszajn line or countable" is closed under lexicographic sums** over an
index order of the same class (ZFC). -/
theorem isAronszajnLine_or_countable_sigma {I : Type u} [LinearOrder I] {A : I → Type u}
    [∀ i, LinearOrder (A i)] (hI : Order.IsAronszajnLine I ∨ Countable I)
    (hA : ∀ i, Order.IsAronszajnLine (A i) ∨ Countable (A i)) :
    Order.IsAronszajnLine (Σₗ i, A i) ∨ Countable (Σₗ i, A i) :=
  NoBad.iff.mp (NoBad.sigma (NoBad.iff.mpr hI) fun i ↦ NoBad.iff.mpr (hA i))

variable {C : Type u} [LinearOrder C]

/-- Under `HypC C`, every member of every level of the repaired hierarchy is an Aronszajn line
or countable (no `ω₁`, no `ω₁*`, no uncountable real type). ZFC on top of `HypC`. -/
theorem Lvl.isAronszajnLine_or_countable (hC : HypC C) {α : Ordinal.{u}} {A : LinOrd.{u}}
    (h : Lvl C α A) : Order.IsAronszajnLine A ∨ Countable A := by
  refine NoBad.iff.mp ?_
  induction h with
  | base h =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp h
    exact (NoBad.of_isBase (hC.isBase b)).of_emb hb
  | sum I hI F ξ hξ hF hA ih =>
    obtain ⟨b, hb⟩ := emb_C_or_dual_iff.mp hI
    exact (NoBad.sigma ((NoBad.of_isBase (hC.isBase b)).of_emb hb) ih).of_emb hA

/-- Under `HypC C`, every **uncountable** member of the repaired hierarchy is an Aronszajn
line. -/
theorem Lvl.isAronszajnLine (hC : HypC C) {α : Ordinal.{u}} {A : LinOrd.{u}} (h : Lvl C α A)
    (hA : ¬ Countable A) : Order.IsAronszajnLine A :=
  (h.isAronszajnLine_or_countable hC).resolve_right hA

/-- **`D^±_α` are Aronszajn lines** ([MR] Lemma 4.7, "two incomparable A-lines of rank `α`";
together with `DD_incomparable` and `DD_rank`), for `α < ω₂`. -/
theorem DD_isAronszajnLine (hC : HypC C) {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) (b : Bool) :
    Order.IsAronszajnLine (DD C α b) := by
  refine (DD_mem hC hα b).isAronszajnLine hC fun hc ↦ (hC.isBase b).uncountable ?_
  obtain ⟨f⟩ := bse_emb_DD hC α b
  exact Function.Injective.countable f.injective

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
