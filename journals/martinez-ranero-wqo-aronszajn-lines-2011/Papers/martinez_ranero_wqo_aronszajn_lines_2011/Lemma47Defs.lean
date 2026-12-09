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
# The lines `D^±_α` of [MR] Lemma 4.7: definition and generic properties

Throughout, `C` satisfies the abstract hypotheses `HypC C` (`Setup.lean`), which hold for every
densely ordered Countryman line under `MA(ℵ₁)` and `MooreMinimality` (`hypC_of_martinsAxiom`).
The base lines are `Bse C true = C` and `Bse C false = C*`; we write `D^+_α = DD C α true` and
`D^-_α = DD C α false`.

## Definition of `D^±_α` (deviation from [MR], justified)

[MR] defines `D^+_0 = C`, `D^-_0 = C*`, `D^+_{β+1} = C × D^-_β`, `D^-_{β+1} = C* × D^+_β`, and
at limits `D^+_α = ∑_{x∈C} A_x` with `A_x = D^+_{α_j}` for a cofinal sequence `(α_j)` such that
each `{x | A_x = D^+_{α_j}}` is dense in `C` (the existence of such a dense partition of `C`
into `cf(α)`-many pieces, and the use of Fact 3.9, are left implicit). We use one uniform
definition:

  `D^σ_α = ∑_{m ∈ B×(B×ℕ)} P_α(λ(m))`,  `B = C` for `σ = +`, `B = C*` for `σ = -`,

where the *labels* are `Lab α = {⋆} ∪ ({+,-} × α)`, the pieces are `P_α(⋆) = 1`,
`P_α(σ', ξ) = D^{σ'}_ξ`, and the labelling `λ(b, (b', n)) = g(s(b'), n)` uses an injection
`s : B → ω₁` and a map `g : ω₁ × ℕ → Lab α` in which every label occurs in every late enough
column (`EventuallySurj`; exists since `|α| ≤ ℵ₁`, i.e. `α < ω₂`). Consequences:

* every block `{b} × (B × ℕ)` carries every label (`block_hit`), which gives the universality
  of `D^σ_α` for `B`-indexed sums of lines of rank `< α`, and Lemma 4.7(1), (2);
* every **uncountable convex** subset of the index `B × (B × ℕ)` carries every label
  (`convex_hit`), which is what the incomparability of `D^+_α` and `D^-_α` needs (this is our
  substitute for [MR]'s dense partitions).

Up to `≡` this agrees with [MR] at `0` and at successors (`D^+_{β+1} ≡ C × D^-_β`,
`DD_succ_equi` in `Lemma47.lean`). At limits our `D^σ_α` is the `⪯`-least upper bound of the
`B`-indexed sums of lines of rank `< α` (`emb_DD_of_sum`); that [MR]'s limit construction also
has this property (and hence agrees with ours up to `≡`) is plausible but not formalized (and
not needed).

## Main declarations

All names are in the namespace `Papers.martinez_ranero_wqo_aronszajn_lines_2011`.

- `Bse`, `Lab`, `DD`, `P`: the base lines, the labels, the lines `D^±_α` and their pieces.
- `emb_DD_of_sum`: universality of `D^σ_α` for `B_σ`-indexed sums of pieces.
- `DD_emb_lex_neg`, `lex_DD_emb`: [MR] Lemma 4.7(2) and (1).
- `cs_of_regroup`: the regrouping criterion for countable sums of lower-rank lines.

## References

- C. Martinez-Ranero, *Well-quasi-ordering Aronszajn lines*, Fund. Math. 213 (2011), 197–211,
  DOI: 10.4064/fm213-3-1, Lemma 4.7.
-/

public section

universe u v

namespace Papers.martinez_ranero_wqo_aronszajn_lines_2011

open Cardinal Ordinal OrderDual PaperLib.Order.Laver

/-- `ω₁` is nonempty. Used as a local instance only, so that no global instance is declared on
the upstream type `Omega1` (an abbreviation for `(ℵ₁).ord.ToType`). -/
theorem nonempty_omega1 : Nonempty Omega1.{u} := by
  by_contra h
  exact not_countable_omega1 (by rw [not_nonempty_iff] at h; infer_instance)

attribute [local instance] nonempty_omega1

/-! ### Consequences of `IsBase` -/

namespace IsBase

variable {B : Type u} [LinearOrder B] (hB : IsBase B)
include hB

/-- `B × ℕ ⪯ B`. -/
private theorem lex_nat : Emb (B ×ₗ ℕ) B := (emb_lex (emb_refl B) hB.nat).trans hB.square

/-- The index set of `D^σ_α` embeds into its base line: `B × (B × ℕ) ⪯ B`. -/
theorem idx : Emb (B ×ₗ (B ×ₗ ℕ)) B := (emb_lex (emb_refl B) hB.lex_nat).trans hB.square

/-- `B × 2 ⪯ B`. -/
theorem lex_bool : Emb (B ×ₗ Bool) B := by
  refine (emb_lex (emb_refl B) (Emb.ofStrictMono (fun b : Bool ↦ cond b 1 0) ?_)).trans
    hB.lex_nat
  intro a b hab
  cases a <;> cases b <;> first | exact absurd hab (by decide) | simp

/-- `B × (B × Y) ⪯ B × Y`. -/
theorem lex_lex {Y : Type*} [LinearOrder Y] : Emb (B ×ₗ (B ×ₗ Y)) (B ×ₗ Y) := by
  obtain ⟨φ⟩ := hB.square
  refine Emb.ofStrictMono (fun p ↦ toLex (φ (toLex ((ofLex p).1, (ofLex (ofLex p).2).1)),
    (ofLex (ofLex p).2).2)) ?_
  rintro ⟨b, ⟨c, y⟩⟩ ⟨b', ⟨c', y'⟩⟩ h
  rcases lex_lt_iff.mp h with h1 | ⟨rfl, h2⟩
  · exact lex_lt_iff.mpr (Or.inl (φ.strictMono (lex_lt_iff.mpr (Or.inl h1))))
  · have h3 : toLex (c, y) < toLex (c', y') := h2
    rcases lex_lt_iff.mp h3 with h4 | ⟨rfl, h5⟩
    · exact lex_lt_iff.mpr (Or.inl (φ.strictMono (lex_lt_iff.mpr (Or.inr ⟨rfl, h4⟩))))
    · exact lex_lt_iff.mpr (Or.inr ⟨rfl, h5⟩)

omit hB in
/-- Every real-type suborder of an order embeddable into `B` is countable, given the same for
`B`. -/
private theorem real_of_emb {I : Type u} [LinearOrder I]
    (hreal : ∀ S : Set B, Emb S ℝ → S.Countable) (f : I ↪o B) :
    ∀ S : Set I, Emb S ℝ → S.Countable := by
  intro S ⟨g⟩
  have hT : (f '' S).Countable := by
    refine hreal _ (Emb.ofStrictMono (fun t : f '' S ↦ g ⟨Classical.choose t.2,
      (Classical.choose_spec t.2).1⟩) fun t t' htt' ↦ g.strictMono ?_)
    change Classical.choose t.2 < Classical.choose t'.2
    have h1 := (Classical.choose_spec t.2).2
    have h2 := (Classical.choose_spec t'.2).2
    rw [← f.lt_iff_lt, h1, h2]
    exact htt'
  exact (hT.preimage f.injective).mono (Set.subset_preimage_image f S)

/-- Every real-type suborder of an order embeddable into `B` is countable. -/
theorem real' {I : Type u} [LinearOrder I] (h : Emb I B) : ∀ S : Set I, Emb S ℝ → S.Countable :=
  real_of_emb hB.real h.some

/-- `ω₁` does not embed into an order embeddable into `B`. -/
theorem not_emb_omega1' {I : Type u} [LinearOrder I] (h : Emb I B) : ¬ Emb Omega1.{u} I :=
  fun h' ↦ hB.not_emb_omega1 (h'.trans h)

/-- `ω₁*` does not embed into an order embeddable into `B`. -/
theorem not_emb_omega1_dual' {I : Type u} [LinearOrder I] (h : Emb I B) :
    ¬ Emb (Omega1.{u})ᵒᵈ I :=
  fun h' ↦ hB.not_emb_omega1_dual (h'.trans h)

/-- Minimality, for uncountable subsets of an order embeddable into `B`. -/
theorem minimal_set {I : Type u} [LinearOrder I] (h : Emb I B) (Z : Set I) (hZ : ¬ Z.Countable) :
    Emb B Z :=
  hB.minimal Z (by rwa [Set.countable_coe_iff]) (Emb.trans ⟨OrderEmbedding.subtype (· ∈ Z)⟩ h)

/-- The index set `B × (B × ℕ)` is uncountable. -/
theorem idx_uncountable : ¬ Countable (B ×ₗ (B ×ₗ ℕ)) := by
  intro h
  obtain ⟨f, hf⟩ := h.exists_injective_nat
  exact hB.uncountable ⟨fun b ↦ f (toLex (b, toLex (b, 0))), fun a b hab ↦ by
    have := hf hab
    exact congrArg (fun p ↦ (ofLex p).1) this⟩

end IsBase

/-! ### The two base lines `C` and `C*` -/

/-- `Bse C true = C`, `Bse C false = C*`. -/
@[expose] def Bse (C : Type u) [LinearOrder C] (b : Bool) : LinOrd.{u} :=
  cond b (LinOrd.of C) (LinOrd.of Cᵒᵈ)

variable {C : Type u} [LinearOrder C]

/-- Both `Bse C true = C` and `Bse C false = C*` are base lines. -/
theorem HypC.isBase (h : HypC C) : ∀ b, IsBase (Bse C b)
  | true => h.base
  | false => h.base_dual

/-- The two base lines are incomparable. -/
theorem HypC.not_emb_bse (h : HypC C) : ∀ b, ¬ Emb (Bse C b) (Bse C !b)
  | true => h.not_emb_dual
  | false => h.not_dual_emb

/-- `I ⪯ C ∨ I ⪯ C*` in terms of `Bse`. -/
theorem emb_C_or_dual_iff {I : Type u} [LinearOrder I] :
    (Emb I C ∨ Emb I Cᵒᵈ) ↔ ∃ b, Emb I (Bse C b) :=
  ⟨fun h ↦ h.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩,
    fun ⟨b, h⟩ ↦ by cases b; exacts [Or.inr h, Or.inl h]⟩

/-- The base lines of a nonempty `C` are nonempty. -/
instance instNonemptyBse (b : Bool) [Nonempty C] : Nonempty (Bse C b) := by
  cases b
  · exact inferInstanceAs (Nonempty Cᵒᵈ)
  · exact inferInstanceAs (Nonempty C)

/-! ### Labels -/

/-- The labels at level `α`: `none` (the one-point line) or `some (σ, ξ)` (the line `D^σ_ξ`,
`ξ < α`). -/
abbrev Lab (α : Ordinal.{u}) : Type u := Option (Bool × α.ToType)

/-- The ordinal `< α` coded by `x : α.ToType`. -/
noncomputable def ordOf {α : Ordinal.{u}} (x : α.ToType) : Ordinal.{u} :=
  (ToType.mk.symm x).1

/-- The ordinal coded by `x : α.ToType` is `< α`. -/
theorem ordOf_lt {α : Ordinal.{u}} (x : α.ToType) : ordOf x < α := (ToType.mk.symm x).2

/-- The code of `ξ < α` in `α.ToType`. -/
noncomputable def toLab {α : Ordinal.{u}} (ξ : Ordinal.{u}) (h : ξ < α) : α.ToType :=
  ToType.mk ⟨ξ, h⟩

/-- `ordOf` inverts `toLab`. -/
@[simp] private theorem ordOf_toLab {α ξ : Ordinal.{u}} (h : ξ < α) : ordOf (toLab ξ h) = ξ := by
  simp [ordOf, toLab]

/-- For `α < ω₂`, there are at most `ℵ₁` labels. -/
private theorem mk_lab_le {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) : #(Lab α) ≤ ℵ₁ := by
  rw [mk_option, mk_prod, mk_toType, Cardinal.lift_uzero]
  have h2 : lift.{u} #Bool ≤ ℵ₁ :=
    (lift_lt_aleph0.mpr (lt_aleph0_of_finite Bool)).le.trans aleph0_lt_aleph_one.le
  calc _ ≤ max (max (lift.{u} #Bool * α.card) 1) ℵ₀ := add_le_max _ _
    _ ≤ ℵ₁ := by
      refine max_le (max_le ((mul_le_max _ _).trans (max_le (max_le h2 hα)
        aleph0_lt_aleph_one.le)) (one_le_aleph0.trans aleph0_lt_aleph_one.le))
        aleph0_lt_aleph_one.le

/-- For `α < ω₂`, an eventually surjective labelling `ω₁ × ℕ → Lab α` exists. -/
private theorem exists_eventuallySurj {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) :
    ∃ g : Omega1.{u} × ℕ → Lab α, EventuallySurj g := by
  have hmk : #(Lab α) ≤ #Omega1.{u} := by
    rw [mk_toType, Cardinal.card_ord]; exact mk_lab_le hα
  obtain ⟨j⟩ := hmk
  let r : Omega1.{u} → Lab α := Function.invFun j
  have hr : Function.Surjective r := Function.invFun_surjective j.injective
  have hIic : ∀ ν : Omega1.{u}, (Set.Iic ν).Countable := fun ν ↦ by
    rw [← Set.Iio_union_right]
    exact (countable_Iio_omega1 ν).union (Set.countable_singleton ν)
  choose e he using fun ν : Omega1.{u} ↦ (hIic ν).exists_eq_range Set.nonempty_Iic
  refine ⟨fun p ↦ r (e p.1 p.2), fun k ↦ ?_⟩
  obtain ⟨ν₀, rfl⟩ := hr k
  refine ⟨ν₀, fun ν hν ↦ ?_⟩
  have : ν₀ ∈ Set.range (e ν) := he ν ▸ hν
  obtain ⟨n, hn⟩ := this
  exact ⟨n, by simp [hn]⟩

open Classical in
/-- The labelling `ω₁ × ℕ → Lab α` used to define `D^±_α` (chosen; `EventuallySurj` for
`α < ω₂`). -/
noncomputable def gLab (α : Ordinal.{u}) : Omega1.{u} × ℕ → Lab α :=
  if h : ∃ g : Omega1.{u} × ℕ → Lab α, EventuallySurj g then h.choose else fun _ ↦ none

/-- For `α < ω₂`, the chosen labelling `gLab α` is eventually surjective. -/
theorem gLab_spec {α : Ordinal.{u}} (hα : α.card ≤ ℵ₁) : EventuallySurj (gLab α) := by
  have h := exists_eventuallySurj hα
  simp only [gLab, h, ↓reduceDIte]
  exact h.choose_spec

open Classical in
/-- A chosen injection `B → ω₁` (when one exists). -/
@[expose] noncomputable def sInj (B : Type u) : B → Omega1.{u} :=
  if h : ∃ s : B → Omega1.{u}, Function.Injective s then h.choose
  else fun _ ↦ Classical.arbitrary _

/-- For a base line, the chosen map `sInj B : B → ω₁` is injective. -/
theorem sInj_injective {B : Type u} [LinearOrder B] (hB : IsBase B) :
    Function.Injective (sInj B) := by
  simp only [sInj, hB.inj, ↓reduceDIte]
  exact hB.inj.choose_spec

/-! ### The lines `D^±_α` -/

/-- The pieces at level `α`, given the lines `D^±_ξ` for `ξ < α`. -/
@[expose] noncomputable def piece (α : Ordinal.{u}) (IH : ∀ ξ < α, Bool → LinOrd.{u}) :
    Lab α → LinOrd.{u}
  | none => LinOrd.of PUnit.{u + 1}
  | some (b, x) => IH (ordOf x) (ordOf_lt x) b

/-- The index set `B × (B × ℕ)` of `D^σ_α`. -/
abbrev Idx (C : Type u) [LinearOrder C] (b : Bool) : Type u := (Bse C b) ×ₗ ((Bse C b) ×ₗ ℕ)

/-- The label of an index. -/
@[expose] noncomputable def labD (C : Type u) [LinearOrder C] (α : Ordinal.{u}) (b : Bool) :
    Idx C b → Lab α :=
  lab (sInj (Bse C b)) (gLab α)

/-- One step of the recursion. -/
@[expose] noncomputable def Dbody (C : Type u) [LinearOrder C] (α : Ordinal.{u})
    (IH : ∀ ξ < α, Bool → LinOrd.{u}) (b : Bool) : LinOrd.{u} :=
  LinOrd.of (Σₗ m : Idx C b, piece α IH (labD C α b m))

/-- **The lines `D^+_α = DD C α true` and `D^-_α = DD C α false`** (see the module docstring). -/
@[expose] noncomputable def DD (C : Type u) [LinearOrder C] : Ordinal.{u} → Bool → LinOrd.{u} :=
  fun α ↦ WellFounded.fix (C := fun _ ↦ Bool → LinOrd.{u}) wellFounded_lt
    (fun α IH ↦ Dbody C α IH) α

/-- The pieces of `D^±_α`. -/
@[expose] noncomputable def P (C : Type u) [LinearOrder C] (α : Ordinal.{u}) : Lab α → LinOrd.{u} :=
  piece α (fun ξ _ ↦ DD C ξ)

/-- The unfolding equation of `D^σ_α`. -/
private theorem DD_eq (α : Ordinal.{u}) (b : Bool) :
    DD C α b = LinOrd.of (Σₗ m : Idx C b, P C α (labD C α b m)) := by
  unfold DD
  rw [WellFounded.fix_eq]
  rfl

/-- The piece with label `⋆` is the one-point line. -/
@[simp] theorem P_none (α : Ordinal.{u}) : P C α none = LinOrd.of PUnit.{u + 1} := rfl

/-- The piece with label `(σ, ξ)` is `D^σ_ξ`. -/
@[simp] theorem P_some (α : Ordinal.{u}) (b : Bool) (x : α.ToType) :
    P C α (some (b, x)) = DD C (ordOf x) b := rfl

/-- The piece with label `(σ, ξ)` is `D^σ_ξ`, for `ξ` given as an ordinal. -/
theorem P_toLab {α ξ : Ordinal.{u}} (h : ξ < α) (b : Bool) :
    P C α (some (b, toLab ξ h)) = DD C ξ b := by
  rw [P_some, ordOf_toLab]

/-! ### Generic properties of `D^±_α` (no induction hypothesis needed) -/

section Generic

variable {α : Ordinal.{u}}

/-- `D^σ_α` is bi-embeddable with its defining sum. -/
theorem DD_equi (b : Bool) :
    Equi (DD C α b) (Σₗ m : Idx C b, P C α (labD C α b m)) := by
  rw [DD_eq]

/-- An uncountable order does not embed into a point. -/
theorem not_emb_punit_of_not_countable {X : Type*} [LinearOrder X] (h : ¬ Countable X) :
    ¬ Emb X PUnit.{v + 1} := fun ⟨f⟩ ↦
  h (Function.Injective.countable (f := f) f.injective)

/-- Every block of the index set of `D^σ_α` carries every label (`α < ω₂`). -/
private theorem labD_hit (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) (c : Bse C b) (k : Lab α) :
    ∃ x : (Bse C b) ×ₗ ℕ, labD C α b (toLex (c, x)) = k :=
  block_hit (hC.isBase b).uncountable (sInj_injective (hC.isBase b)) (gLab_spec hα) c k

/-- **Universality of `D^σ_α`**: a `B_σ`-indexed sum of lines each of which embeds into a
piece embeds into `D^σ_α`. -/
theorem emb_DD_of_sum (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) {I : Type u}
    [LinearOrder I] (hI : Emb I (Bse C b)) (A : I → LinOrd.{u})
    (hA : ∀ i, ∃ k, Emb (A i) (P C α k)) : Emb (Σₗ i, A i) (DD C α b) := by
  obtain ⟨φ⟩ := hI
  choose k hk using hA
  choose x hx using fun i ↦ labD_hit hC hα b (φ i) (k i)
  let ι : I ↪o Idx C b := OrderEmbedding.ofStrictMono (fun i ↦ toLex (φ i, x i))
    fun i j hij ↦ lex_lt_iff.mpr (Or.inl (φ.strictMono hij))
  refine Emb.trans (emb_sigma_map ι fun i ↦ ?_) (DD_equi b).2
  change Emb (A i) (P C α (labD C α b (toLex (φ i, x i))))
  rw [hx i]; exact hk i

/-- Every piece embeds into `D^±_α`. -/
theorem piece_emb (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) (k : Lab α) :
    Emb (P C α k) (DD C α b) :=
  (emb_block (A := fun _ : PUnit.{u + 1} ↦ (P C α k : Type u)) PUnit.unit).trans
    (emb_DD_of_sum hC hα b ((hC.isBase b).countable PUnit) (fun _ ↦ P C α k)
      fun _ ↦ ⟨k, emb_refl _⟩)

/-- Every `D^σ_α` is nonempty. -/
theorem DD_nonempty (hC : HypC C) : ∀ (α : Ordinal.{u}) (b : Bool), Nonempty (DD C α b) := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro b
    obtain ⟨c⟩ := (hC.isBase b).nonempty
    let m : Idx C b := toLex (c, toLex (c, 0))
    have hm : Nonempty (P C α (labD C α b m)) := by
      rcases labD C α b m with _ | ⟨b', x⟩
      · exact ⟨PUnit.unit⟩
      · exact ih _ (ordOf_lt x) b'
    obtain ⟨p⟩ := hm
    obtain ⟨f⟩ := (DD_equi (C := C) (α := α) b).2
    exact ⟨f (toLex ⟨m, p⟩)⟩

/-- Every piece is nonempty. -/
theorem P_nonempty (hC : HypC C) (α : Ordinal.{u}) : ∀ k : Lab α, Nonempty (P C α k)
  | none => ⟨PUnit.unit⟩
  | some (b', x) => DD_nonempty hC (ordOf x) b'

/-- `B_σ ⪯ D^σ_α`. -/
theorem bse_emb_DD (hC : HypC C) (α : Ordinal.{u}) (b : Bool) : Emb (Bse C b) (DD C α b) := by
  have hP := P_nonempty hC α
  refine Emb.trans ?_ (DD_equi b).2
  exact Emb.ofStrictMono (fun c ↦ toLex (⟨toLex (c, toLex (c, 0)), Classical.choice (hP _)⟩ :
    Σ m : Idx C b, P C α (labD C α b m))) fun c c' h ↦ Sigma.Lex.left _ _
      (lex_lt_iff.mpr (Or.inl h))

/-- `D^σ_α` has at least two points. -/
private theorem DD_not_emb_punit (hC : HypC C) (α : Ordinal.{u}) (b : Bool) :
    ¬ Emb (DD C α b) PUnit.{u + 1} := fun h ↦
  not_emb_punit_of_not_countable (hC.isBase b).uncountable ((bse_emb_DD hC α b).trans h)

/-- `D^σ_α ⪯ B_σ × Y` whenever every piece embeds into `Y`. -/
theorem DD_emb_lex (hC : HypC C) (b : Bool) {Y : Type u} [LinearOrder Y]
    (h : ∀ k, Emb (P C α k) Y) : Emb (DD C α b) ((Bse C b) ×ₗ Y) :=
  (DD_equi b).1.trans ((emb_sigma_lex fun _ ↦ h _).trans
    (emb_lex (hC.isBase b).idx (emb_refl Y)))

/-- **[MR] Lemma 4.7(2)** (in our form): `D^σ_α ⪯ B_σ × D^{-σ}_α`. -/
theorem DD_emb_lex_neg (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Emb (DD C α b) ((Bse C b) ×ₗ DD C α (!b)) :=
  DD_emb_lex hC b fun k ↦ piece_emb hC hα (!b) k

/-- **[MR] Lemma 4.7(1)**, the nontrivial half: `B_σ × D^σ_α ⪯ D^σ_α`. -/
theorem lex_DD_emb (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Emb ((Bse C b) ×ₗ DD C α b) (DD C α b) := by
  refine (emb_lex (emb_refl _) (DD_equi b).1).trans (emb_lex_sigma_assoc.trans ?_)
  have hI : Emb ((Bse C b) ×ₗ Idx C b) (Bse C b) :=
    (hC.isBase b).lex_lex.trans (hC.isBase b).idx
  exact emb_DD_of_sum hC hα b hI (fun q ↦ P C α (labD C α b (ofLex q).2))
    fun q ↦ ⟨_, emb_refl _⟩

/-- **[MR] Lemma 4.7(1)**: `B_σ × D^σ_α ≡ D^σ_α`. -/
theorem lex_DD_equi (hC : HypC C) (hα : α.card ≤ ℵ₁) (b : Bool) :
    Equi ((Bse C b) ×ₗ DD C α b) (DD C α b) := by
  have := (hC.isBase b).nonempty
  exact ⟨lex_DD_emb hC hα b, emb_lex_right⟩

/-- Pieces are `Low C α` (given that `D^±_ξ ∈ 𝒜^ξ` for `ξ < α`). -/
private theorem piece_low (hmem : ∀ ξ < α, ∀ b, Lvl C ξ (DD C ξ b)) : ∀ k : Lab α, Low C α (P C α k)
  | none => Or.inl (emb_refl _)
  | some (b', x) => Low.of_lvl (hmem _ (ordOf_lt x) b') (ordOf_lt x)

/-- `D^σ_α ∈ 𝒜^α` (given the same for `ξ < α`). -/
theorem DD_lvl (hC : HypC C) (hmem : ∀ ξ < α, ∀ b, Lvl C ξ (DD C ξ b)) (b : Bool) :
    Lvl C α (DD C α b) := by
  have := hC.base.nonempty
  refine Lvl.of_sum_low (Idx C b) ?_ (fun m ↦ P C α (labD C α b m))
    (fun m ↦ piece_low hmem _) (DD_equi b).1
  rw [emb_C_or_dual_iff]; exact ⟨b, (hC.isBase b).idx⟩

/-- Universality: every `Low C α` line embeds into some piece (given that every line of
`𝒜^ξ`, `ξ < α`, embeds into `D^+_ξ` or `D^-_ξ`). -/
theorem piece_univ (hemb : ∀ ξ < α, ∀ X : LinOrd.{u}, Lvl C ξ X → ∃ b, Emb X (DD C ξ b))
    {X : LinOrd.{u}} (hX : Low C α X) : ∃ k, Emb X (P C α k) := by
  rcases hX with h | ⟨ξ, hξ, h⟩
  · exact ⟨none, h⟩
  · obtain ⟨b, hb⟩ := hemb ξ hξ X h
    exact ⟨some (b, toLab ξ hξ), by rw [P_toLab]; exact hb⟩

/-- Countable sums of `Low C α` lines embed into both `D^±_α`. -/
theorem cs_emb (hC : HypC C) (hα : α.card ≤ ℵ₁)
    (hemb : ∀ ξ < α, ∀ X : LinOrd.{u}, Lvl C ξ X → ∃ b, Emb X (DD C ξ b))
    {A : LinOrd.{u}} (hA : CS C α A) (b : Bool) : Emb A (DD C α b) := by
  obtain ⟨L, hL, F, hF, hAF⟩ := hA
  have := hL
  exact hAF.trans (emb_DD_of_sum hC hα b ((hC.isBase b).countable L) F
    fun l ↦ piece_univ hemb (hF l))

end Generic

/-! ### A criterion for being a countable sum of lower-rank lines -/

section CSCrit

variable {α : Ordinal.{u}}

/-- A suborder of a countable order is a countable sum of points. -/
theorem CS.of_countable {A L : LinOrd.{u}} (hL : Countable L) (h : Emb A L) : CS C α A :=
  ⟨L, hL, fun _ ↦ LinOrd.of PUnit.{u + 1}, fun _ ↦ Or.inl (emb_refl _),
    h.trans (Emb.ofStrictMono (fun l ↦ toLex (⟨l, PUnit.unit⟩ : Σ _ : L, PUnit.{u + 1}))
      fun _ _ hl ↦ Sigma.Lex.left _ _ hl)⟩

/-- The fibres of a monotone map are convex. -/
theorem ordConnected_fiber {I J : Type*} [LinearOrder I] [PartialOrder J] {π : I → J}
    (hπ : Monotone π) (j : J) : ({i | π i = j} : Set I).OrdConnected := by
  refine ⟨fun a ha c hc x hx ↦ ?_⟩
  have ha' : π a = j := ha
  have hc' : π c = j := hc
  exact le_antisymm (hc' ▸ hπ hx.2) (ha' ▸ hπ hx.1)

/-- An order embeddable into a point has at most one element. -/
theorem eq_of_emb_punit {X : Type*} [LinearOrder X] (h : Emb X PUnit.{v + 1}) (a a' : X) :
    a = a' :=
  let ⟨f⟩ := h; f.injective (Subsingleton.elim _ _)

/-- **Regrouping criterion.** Let `I` have only countable real-type suborders, let `Y ⊆ I` be
countable with `A_y` of rank `< α` for `y ∈ Y`, and suppose that for every convex `S ⊆ I`
missing `Y` the partial sum `∑_{i∈S} A_i` has rank `< α`. Then `∑_{i∈I} A_i` is `⪯` a countable
sum of lines of rank `< α`. (Group `I` along a monotone `π : I → ℝ` with countable range that
separates the points of `Y`.) -/
theorem cs_of_regroup {I : Type u} [LinearOrder I] (hreal : ∀ S : Set I, Emb S ℝ → S.Countable)
    (A : I → LinOrd.{u}) (Y : Set I) (hY : Y.Countable) (hYlow : ∀ y ∈ Y, Low C α (A y))
    (hS : ∀ S : Set I, S.OrdConnected → (∀ y ∈ Y, y ∉ S) →
      Low C α (LinOrd.of (Σₗ i : S, A i))) :
    CS C α (LinOrd.of (Σₗ i, A i)) := by
  obtain ⟨π, hπ, hrange, hinj⟩ := exists_regroup hreal Y hY
  let π' : I → ULift.{u} (Set.range π) := fun i ↦ ULift.up (Set.rangeFactorization π i)
  have hπ' : Monotone π' := fun a b h ↦ hπ h
  have : Countable (Set.range π) := hrange.to_subtype
  refine ⟨LinOrd.of (ULift.{u} (Set.range π)), inferInstance,
    fun r ↦ LinOrd.of (Σₗ i : {i // π' i = r}, A i.1), fun r ↦ ?_, emb_regroup π' hπ' _⟩
  by_cases hr : ∃ y ∈ Y, π' y = r
  · obtain ⟨y, hy, rfl⟩ := hr
    refine (hYlow y hy).of_emb ?_
    exact emb_sigma_of_subsingleton (A := fun i : {i // π' i = π' y} ↦ (A i.1 : Type u))
      ⟨y, rfl⟩ fun i ↦ Subtype.ext (hinj y hy i.1 (congrArg (fun r ↦ r.down.1) i.2))
  · push Not at hr
    exact hS {i | π' i = r} (ordConnected_fiber hπ' r) fun y hy hyS ↦ hr y hy hyS

end CSCrit

end Papers.martinez_ranero_wqo_aronszajn_lines_2011
