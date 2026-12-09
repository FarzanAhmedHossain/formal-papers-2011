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


public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.InH
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.Lemma47
public import Papers.martinez_ranero_wqo_aronszajn_lines_2011.LvlALine

/-!
# [MR] Theorem 4.5, repaired: fragmented Aronszajn lines lie in `⋃_{α<ω₂} 𝒜^α`

[MR] Thm 4.5 ("(PFA) `𝒜_F = ⋃_{ξ<ω₂} 𝒜^ξ`") is proved in [MR] by iterating a condensation
operation transfinitely (Def 4.2, the "C-rank", Thm 4.3) and an induction on the C-rank. That
proof uses several unproved claims: that condensations of fragmented A-lines are fragmented
A-lines (stated without proof before Def 4.2; false for countable partitions), that the C-rank
is `< ω₂` "since `A` has size `ℵ₁`", and a bound `α + 2` on the level whose limit case is only
sketched.

## The repaired proof (a single condensation)

We work with the repaired hierarchy and the class `InH C` of lines in some `𝒜^α`, `α < ω₂`
(`InH.lean`). Define, on a line `A` that is an Aronszajn line or countable, the relation

  `x ∼ y` iff the closed interval `[x, y]` is in `InH C` (`HRel`).

* `∼` is an equivalence relation with convex classes (`hSetoid`, `hrel_of_mem`); transitivity
  is `inH_union` (two convex `InH` sets with a common point).
* **Every class is in `InH C`** (`inHS_of_hrel`): a class `K` has countable cofinal and
  coinitial subsets (no `ω₁`, no `ω₁*`); regrouping `K` along a monotone map to `ℝ` with
  countable range (`exists_regroup`) writes `K` as a countable sum of singletons and of convex
  pieces lying between two points of `K`; the latter are in `InH C` by definition of `∼`.
* Let `R ⊆ A` be a set of representatives and `c : A → R` the (monotone) class map. Then
  `A ⪯ ∑_{r∈R} [r]`.
  - If `R` is countable, `A ∈ InH C` by closure under countable sums (`InH.sigma`).
  - If `R` is uncountable, `R` is an A-line (a suborder of `A`): this is the formal content of
    [MR]'s "the condensation of an A-line is an A-line". If `η_C ⋠ A` then `η_C ⋠ R`, so by
    Moore's dichotomy ([MR] Thm 3.12) `R` has an uncountable interval `I ⪯ C` or `⪯ C*`. The
    union `E = c⁻¹(I)` is `⪯ ∑_{r∈I} [r]`, hence in `InH C` (`InH.sigma`; this is where the
    regularity of `ℵ₂` enters, replacing [MR]'s "since `A` has size `ℵ₁`"). But `E` contains
    `[r₁, r₂]` for two representatives `r₁ < r₂` in `I`, so `r₁ ∼ r₂`, a contradiction.

The converse inclusion (`isFragmented_of_inH`) uses the universality of `η_C` ([MR] Thm 1.4)
and the rank of `D^+_{α+1}` (`DD_rank`). Together they give `theorem_4_5`.

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `IsFragmented`: [MR] Definition 4.1.
- `HRel`, `hSetoid`, `inHS_of_hrel`: the condensation relation.
- `inH_of_isFragmented`, `isFragmented_of_inH`, `isFragmented_iff_inH`.
- `theorem_4_5`: [MR] Theorem 4.5 for the repaired hierarchy.
- `isFragmented_of_origLvl`: the inclusion `⋃_{ξ<ω₂} 𝒜^ξ ⊆ 𝒜_F` for [MR]'s literal hierarchy.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Definition 4.1 and Theorem 4.5.
-/

public section

universe u

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal PaperLib.Order.Laver

variable {C : Type u} [LinearOrder C]

/-- A **fragmented** Aronszajn line ([MR] Definition 4.1): an Aronszajn line into which `η_C`
does not embed. `𝒜_F` is the class of fragmented Aronszajn lines. -/
@[expose] def IsFragmented (C : Type u) [LinearOrder C] (A : Type u) [LinearOrder A] : Prop :=
  Order.IsAronszajnLine A ∧ ¬ Nonempty (MooreEta C ↪o A)

section Rel

variable (C) {A : Type u} [LinearOrder A]

/-- The relation `x ∼ y` ([MR] §4, repaired): the interval `[x, y]` lies in
`⋃_{α<ω₂} 𝒜^α`. -/
def HRel (x y : A) : Prop := InHS C (Set.uIcc x y)

variable {C}

/-- `∼` is reflexive. -/
private theorem hrel_refl (hC : HypC C) (x : A) : HRel C x x := by
  have : Countable (Set.uIcc x x) := by
    rw [Set.uIcc_self]; exact Set.countable_singleton x |>.to_subtype
  exact inH_of_countable hC this

/-- `∼` is symmetric. -/
private theorem hrel_symm {x y : A} (h : HRel C x y) : HRel C y x := by
  unfold HRel; rwa [Set.uIcc_comm]

/-- `∼` is transitive. -/
private theorem hrel_trans (hC : HypC C) {x y z : A} (h₁ : HRel C x y) (h₂ : HRel C y z) :
    HRel C x z :=
  InHS.mono (inH_union hC Set.ordConnected_uIcc Set.ordConnected_uIcc Set.right_mem_uIcc
    Set.left_mem_uIcc h₁ h₂) Set.uIcc_subset_uIcc_union_uIcc

/-- Classes of `∼` are convex. -/
private theorem hrel_of_mem {a b m : A} (h : HRel C a b) (hm : m ∈ Set.uIcc a b) : HRel C a m :=
  InHS.mono h (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm)

/-- `∼` as a setoid. -/
private def hSetoid (hC : HypC C) : Setoid A :=
  ⟨HRel C, ⟨hrel_refl hC, hrel_symm, hrel_trans hC⟩⟩

/-- **Every set of pairwise `∼`-related points is in `InH C`** (in particular every
`∼`-class). -/
private theorem inHS_of_hrel (hC : HypC C) (hA : Order.IsAronszajnLine A ∨ Countable A) (K : Set A)
    (hK : ∀ x ∈ K, ∀ y ∈ K, HRel C x y) : InHS C K := by
  obtain ⟨hK1, hK2, hKr⟩ := isAronszajnLine_or_countable_iff.{u, u}.mp
    (isAronszajnLine_or_countable_of_orderEmbedding hA (OrderEmbedding.subtype (· ∈ K)))
  obtain ⟨T₁, -, hT₁, hcof⟩ := exists_countable_cofinal (I := K)
    (fun ⟨f⟩ ↦ hK1.false f) Set.univ
  obtain ⟨T₂, -, hT₂, hcoi⟩ := exists_countable_coinitial (I := K)
    (fun ⟨f⟩ ↦ hK2.false f) Set.univ
  let Y : Set K := T₁ ∪ T₂
  obtain ⟨π, hπ, hrange, hinj⟩ := exists_regroup hKr Y (hT₁.union hT₂)
  let π' : K → ULift.{u} (Set.range π) := fun i ↦ ULift.up (Set.rangeFactorization π i)
  have hπ' : Monotone π' := fun a b h ↦ hπ h
  have : Countable (Set.range π) := hrange.to_subtype
  refine InH.of_emb_sigma hC (Or.inl (hC.base.countable _)) (fun r ↦ {k // π' k = r})
    (fun r ↦ ?_) (emb_fiber_sigma π' hπ')
  by_cases hr : ∃ y ∈ Y, π' y = r
  · obtain ⟨y, hy, rfl⟩ := hr
    have : Subsingleton {k // π' k = π' y} := ⟨fun a b ↦ Subtype.ext <|
      (hinj y hy a.1 (congrArg (fun r ↦ r.down.1) a.2)).trans
        (hinj y hy b.1 (congrArg (fun r ↦ r.down.1) b.2)).symm⟩
    exact inH_of_countable hC (inferInstanceAs (Countable {k // π' k = π' y}))
  · push Not at hr
    by_cases hne : Nonempty {k // π' k = r}
    · obtain ⟨⟨k₀, hk₀⟩⟩ := hne
      obtain ⟨y₁, hy₁, hy₁k⟩ := hcoi k₀ trivial
      obtain ⟨y₂, hy₂, hy₂k⟩ := hcof k₀ trivial
      have hconv := ordConnected_fiber hπ' r
      have hlo : ∀ k : {k // π' k = r}, y₁ ≤ k.1 := fun k ↦ by
        by_contra hlt
        push Not at hlt
        exact hr y₁ (Or.inr hy₁) (hconv.out k.2 hk₀ ⟨hlt.le, hy₁k⟩)
      have hhi : ∀ k : {k // π' k = r}, k.1 ≤ y₂ := fun k ↦ by
        by_contra hlt
        push Not at hlt
        exact hr y₂ (Or.inl hy₂) (hconv.out hk₀ k.2 ⟨hy₂k, hlt.le⟩)
      have hH : HRel C y₁.1 y₂.1 := hK _ y₁.2 _ y₂.2
      refine InH.of_emb hH (Emb.ofStrictMono
        (fun k ↦ (⟨k.1.1, Set.Icc_subset_uIcc ⟨hlo k, hhi k⟩⟩ : Set.uIcc y₁.1 y₂.1))
        fun _ _ h ↦ h)
    · have : IsEmpty {k // π' k = r} := not_nonempty_iff.mp hne
      exact inH_of_countable hC (inferInstanceAs (Countable {k // π' k = r}))

end Rel

/-- **[MR] Theorem 4.5 (repaired), main inclusion, relative form.** Under `HypC C` and Moore's
dichotomy for `C` (given as the hypothesis `hdich`, the conclusion of [MR] Theorem 3.12 for this
`C`), every line `A` that is an Aronszajn line or countable and satisfies `η_C ⋠ A` lies in
some level `𝒜^α` with `α < ω₂`. See the module docstring for the proof. -/
private theorem inH_of_isAronszajnLine_or_countable (hC : HypC C)
    (hdich : ∀ (R : Type u) [LinearOrder R], Order.IsAronszajnLine R →
      Equi R (MooreEta C) ∨ ∃ I : Set R, I.Nonempty ∧ I.OrdConnected ∧ (Equi I C ∨ Equi I Cᵒᵈ))
    {A : Type u} [LinearOrder A] (hA : Order.IsAronszajnLine A ∨ Countable A)
    (hη : ¬ Emb (MooreEta C) A) : InH C (LinOrd.of A) := by
  classical
  let s : Setoid A := hSetoid hC
  let rep : A → A := fun x ↦ Quotient.out (Quotient.mk s x)
  have hrep : ∀ x, HRel C (rep x) x := fun x ↦ Quotient.mk_out (s := s) x
  have hrep_eq : ∀ x y, rep x = rep y ↔ HRel C x y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun h ↦ congrArg Quotient.out (Quotient.sound (s := s) h)⟩
    have h1 := hrep x
    rw [h] at h1
    exact hrel_trans hC (hrel_symm h1) (hrep y)
  have hidem : ∀ x, rep (rep x) = rep x := fun x ↦ (hrep_eq _ _).mpr (hrep x)
  have hmono : Monotone rep := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have hxy' : ¬ HRel C x y := fun h ↦ hlt.ne ((hrep_eq x y).mpr h).symm
    rcases lt_or_ge (rep y) x with h | h
    · have h1 : HRel C (rep y) x := hrel_of_mem (hrep y) (Set.Icc_subset_uIcc ⟨h.le, hxy⟩)
      exact hxy' (hrel_trans hC (hrel_symm h1) (hrep y))
    · have h1 : HRel C x (rep y) :=
        hrel_of_mem (hrel_symm (hrep x)) (Set.Icc_subset_uIcc ⟨h, hlt.le⟩)
      exact hxy' (hrel_trans hC h1 (hrep y))
  let R : Set A := Set.range rep
  let c : A → R := fun x ↦ ⟨rep x, x, rfl⟩
  have hcm : Monotone c := fun x y h ↦ hmono h
  have hc_rep : ∀ r : R, c r.1 = r := by
    rintro ⟨_, z, rfl⟩
    exact Subtype.ext (hidem z)
  have hfib : ∀ r : R, InH C (LinOrd.of {x // c x = r}) := by
    intro r
    refine (inHS_of_hrel hC hA {x | c x = r} fun x hx y hy ↦ ?_).of_emb
      (Emb.ofStrictMono (fun x ↦ (⟨x.1, x.2⟩ : {x | c x = r})) fun _ _ h ↦ h)
    have : c x = c y := hx.trans hy.symm
    exact (hrep_eq x y).mp (congrArg Subtype.val this)
  have hemb : Emb A (Σₗ r : R, {x // c x = r}) := emb_fiber_sigma c hcm
  by_cases hR : Countable R
  · exact InH.of_emb_sigma hC (Or.inl (hC.base.countable R)) _ hfib hemb
  · exfalso
    have hRA : Order.IsAronszajnLine R :=
      (isAronszajnLine_or_countable_of_orderEmbedding hA (OrderEmbedding.subtype _)).resolve_right
        hR
    rcases hdich R hRA with hE | ⟨I, -, hIc, hI⟩
    · exact hη (hE.2.trans ⟨OrderEmbedding.subtype _⟩)
    have hIC : Emb I C ∨ Emb I Cᵒᵈ := hI.imp (·.1) (·.1)
    have hIunc : ¬ Countable I := by
      rcases hI with hI | hI
      · obtain ⟨f⟩ := hI.2
        exact fun h ↦ hC.base.uncountable (Function.Injective.countable f.injective)
      · obtain ⟨f⟩ := hI.2
        exact fun h ↦ hC.base_dual.uncountable (Function.Injective.countable f.injective)
    have hnt : Nontrivial I := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      exact hIunc inferInstance
    obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne I
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ r₁ hr.symm (lt_of_le_of_ne (not_lt.mp hlt) hr.symm)
    let E : Set A := {x | c x ∈ I}
    let ψ : E → I := fun e ↦ ⟨c e.1, e.2⟩
    have hψ : Monotone ψ := fun a b h ↦ hcm h
    have hE : InHS C E := InH.of_emb_sigma hC hIC (fun i ↦ {e : E // ψ e = i})
      (fun i ↦ (hfib i.1).of_emb (Emb.ofStrictMono
        (fun e ↦ (⟨e.1.1, congrArg Subtype.val e.2⟩ : {x // c x = i.1})) fun _ _ h ↦ h))
      (emb_fiber_sigma ψ hψ)
    have hsub : Set.uIcc r₁.1.1 r₂.1.1 ⊆ E := by
      intro x hx
      rw [Set.uIcc_of_le (le_of_lt (show r₁.1.1 < r₂.1.1 from hlt))] at hx
      have h1 : r₁.1 ≤ c x := (hc_rep r₁.1) ▸ hcm hx.1
      have h2 : c x ≤ r₂.1 := (hc_rep r₂.1) ▸ hcm hx.2
      exact hIc.out r₁.2 r₂.2 ⟨h1, h2⟩
    have hH : HRel C r₁.1.1 r₂.1.1 := InHS.mono hE hsub
    have heq : c r₁.1.1 = c r₂.1.1 := Subtype.ext ((hrep_eq _ _).mpr hH)
    rw [hc_rep, hc_rep] at heq
    exact hr (Subtype.ext heq)

section PFA

variable {A : Type u} [LinearOrder A]

/-- **[MR] Theorem 4.5 (`PFA`), `𝒜_F ⊆ ⋃_{α<ω₂} 𝒜^α`** (repaired hierarchy): under `HypC C`,
every fragmented Aronszajn line lies in some level `𝒜^α` with `α < ω₂`. -/
theorem inH_of_isFragmented (hPFA : Forcing.ProperForcingAxiom.{u})
    (hDich : MooreDichotomy.{u}) (hCc : IsCountryman C) (hC : HypC C) (hF : IsFragmented C A) :
    InH C (LinOrd.of A) :=
  inH_of_isAronszajnLine_or_countable hC (fun _ _ hR ↦ theorem_3_12 hPFA hDich hCc hR)
    (Or.inl hF.1) hF.2

/-- **[MR] Theorem 4.5 (`PFA`), `⋃_{α<ω₂} 𝒜^α ∩ 𝒜 ⊆ 𝒜_F`**: an Aronszajn line in some level
`𝒜^α`, `α < ω₂`, is fragmented. (If `η_C ⪯ A ∈ 𝒜^α`, then by universality
`D^+_{α+1} ⪯ η_C ⪯ A`, so `rank D^+_{α+1} ≤ α`, contradicting `DD_rank`.) -/
private theorem isFragmented_of_inH (hPFA : Forcing.ProperForcingAxiom.{u})
    (hUniv : MooreUniversality.{u}) (hCc : IsCountryman C) (hC : HypC C)
    (hA : Order.IsAronszajnLine A) (hH : InH C (LinOrd.of A)) : IsFragmented C A := by
  refine ⟨hA, fun hη ↦ ?_⟩
  obtain ⟨α, hα, hl⟩ := hH
  have hα1 : (α + 1).card ≤ ℵ₁ := by
    rw [Ordinal.card_add_one]
    calc α.card + 1 ≤ ℵ₁ + 1 := add_le_add_left hα 1
      _ = ℵ₁ := add_one_eq (aleph0_le_aleph 1)
  have hD := DD_isAronszajnLine hC hα1 true
  have h1 : Lvl C α (DD C (α + 1) true) :=
    hl.of_emb (Emb.trans (theorem_1_4 hPFA hUniv hCc hD) hη)
  have h2 := rank_le h1
  rw [DD_rank hC hα1 true] at h2
  exact absurd h2 (not_le.mpr (Order.lt_add_one_iff.mpr le_rfl))

/-- **[MR] Theorem 4.5 (`PFA`)**, both inclusions, relative to `HypC C`: an Aronszajn line is
fragmented iff it lies in some level `𝒜^α` (repaired hierarchy) with `α < ω₂`. -/
theorem isFragmented_iff_inH (hPFA : Forcing.ProperForcingAxiom.{u})
    (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u}) (hCc : IsCountryman C)
    (hC : HypC C) (hA : Order.IsAronszajnLine A) :
    IsFragmented C A ↔ InH C (LinOrd.of A) :=
  ⟨inH_of_isFragmented hPFA hDich hCc hC, isFragmented_of_inH hPFA hUniv hCc hC hA⟩

/-- **[MR] Theorem 4.5** (`PFA`): `𝒜_F = ⋃_{ξ<ω₂} 𝒜^ξ` (restricted to Aronszajn lines), for the
repaired hierarchy `Lvl` and a densely ordered Countryman line `C` ([MR] fixes an `ℵ₁`-dense
one; only density is used). For an Aronszajn line `A`: `η_C ⋠ A` iff `A ∈ 𝒜^α` for some
`α < ω₂`. -/
theorem theorem_4_5 (hPFA : Forcing.ProperForcingAxiom.{u}) (hMin : MooreMinimality.{u})
    (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u}) (hCc : IsCountryman C)
    [DenselyOrdered C] (hA : Order.IsAronszajnLine A) :
    ¬ Nonempty (MooreEta C ↪o A) ↔ ∃ α : Ordinal.{u}, α < ω_ 2 ∧ Lvl C α (LinOrd.of A) := by
  have hC := hypC_of_pfa hPFA hMin hCc
  refine ((and_iff_right hA).symm.trans
    (isFragmented_iff_inH hPFA hUniv hDich hCc hC hA)).trans ?_
  exact exists_congr fun α ↦ and_congr_left' card_le_aleph_one_iff_lt_omega2

/-- [MR]'s **literal** hierarchy (Definition 4.4, `OrigLvl`), one inclusion of Theorem 4.5
(`PFA`): an Aronszajn line in some literal level `𝒜^α`, `α < ω₂`, is fragmented. The other
inclusion for the literal hierarchy is not formalized (see `origLvl_lvl`). -/
theorem isFragmented_of_origLvl (hPFA : Forcing.ProperForcingAxiom.{u})
    (hMin : MooreMinimality.{u}) (hUniv : MooreUniversality.{u}) (hDich : MooreDichotomy.{u})
    (hCc : IsCountryman C) [DenselyOrdered C] (hA : Order.IsAronszajnLine A) {α : Ordinal.{u}}
    (hα : α < ω_ 2) (hO : OrigLvl C α (LinOrd.of A)) : IsFragmented C A :=
  isFragmented_of_inH hPFA hUniv hCc (hypC_of_pfa hPFA hMin hCc) hA
    ⟨α, card_le_aleph_one_iff_lt_omega2.mpr hα, origLvl_lvl hPFA hMin hDich hCc hO⟩

end PFA

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
