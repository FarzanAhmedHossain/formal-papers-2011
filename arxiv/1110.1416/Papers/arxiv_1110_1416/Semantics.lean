module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Yuming, "The matrices of argumentation
   frameworks", arXiv:1110.1416 (v2), https://arxiv.org/abs/1110.1416. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1110_1416.Defs
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Extension Semantics Relations, Existence, and Uniqueness

Formalizes the elementary properties of Dung's extension-based semantics stated in Section 2
(`main.tex`, lines 109–113) and the grounded-extension characterization via minimal `cf`-blocks
in Section 8 (`main.tex`, line 523).

## Main declarations

- `isAdmissibleExtension_insert`: Dung's Fundamental Lemma (`S` admissible and defending `a`
  implies `insert a S` is admissible).
- `IsStableExtension.isPreferredExtension`, `IsPreferredExtension.isCompleteExtension`,
  `IsCompleteExtension.isAdmissibleExtension`: the inclusion chain `s(F) ⊆ p(F) ⊆ c(F) ⊆ a(F)`.
- `empty_isAdmissibleExtension`, `exists_isPreferredExtension`, `exists_isCompleteExtension`,
  `exists_isGroundedExtension`, `exists_isSemiStableExtension`: nonemptiness of `a(F)`, `p(F)`,
  `c(F)`, `g(F)`, and `ss(F)` on finite argumentation frameworks.
- `existsUnique_isGroundedExtension`, `existsUnique_isIdealExtension`,
  `existsUnique_isEagerExtension`: uniqueness of grounded, ideal, and eager extensions on
  finite argumentation frameworks.
- `isGroundedExtension_iff_minimal_cfBlock`, `isGroundedExtension_iff_min_order_cfBlock`:
  characterizations of grounded extensions as complete extensions whose `cf`-block is
  `⊆`-minimal (equivalently, of minimum order) among complete extensions.

## Source correspondence

- Section 2 (`main.tex`, lines 109–113): nonemptiness of `σ(F)` for `σ ∈ {a, p, c, g}`,
  uniqueness of `σ(F)` for `σ ∈ {g, i, e}`, and `s(F) ⊆ p(F) ⊆ c(F) ⊆ a(F)`.
- Section 8 (`main.tex`, line 523): grounded-extension selection among complete extensions via
  minimality of `cf`-blocks.
-/

namespace Papers.arxiv_1110_1416

public section

section MonotonicityAndFundamentalLemma

variable {α : Type*}

theorem isConflictFree_mono {F : Digraph α} {S T : Set α} (hST : S ⊆ T)
    (hT : IsConflictFree F T) : IsConflictFree F S := by
  rw [isConflictFree_iff] at hT ⊢
  exact fun a ha b hb ↦ hT a (hST ha) b (hST hb)

theorem isDefeated_mono {F : Digraph α} {S T : Set α} (hST : S ⊆ T) {a : α}
    (ha : IsDefeated F S a) : IsDefeated F T a := by
  rw [isDefeated_iff] at ha ⊢
  rcases ha with ⟨b, hb, hba⟩
  exact ⟨b, hST hb, hba⟩

theorem isDefended_mono {F : Digraph α} {S T : Set α} (hST : S ⊆ T) {a : α}
    (ha : IsDefended F S a) : IsDefended F T a := by
  rw [isDefended_def] at ha ⊢
  exact fun b hba ↦ isDefeated_mono hST (ha b hba)

/-- Dung's defense operator `defenseOp F` is monotone with respect to set inclusion. -/
theorem defenseOp_mono (F : Digraph α) : Monotone (defenseOp F) := by
  intro S T hST a ha
  rw [mem_defenseOp_iff] at ha ⊢
  exact isDefended_mono hST ha

/-- Bundled order homomorphism for `defenseOp F`. -/
def defenseOrderHom (F : Digraph α) : Set α →o Set α where
  toFun := defenseOp F
  monotone' := defenseOp_mono F

@[simp]
theorem defenseOrderHom_apply (F : Digraph α) (S : Set α) :
    defenseOrderHom F S = defenseOp F S := by
  rfl

/-- A set `S` is a complete extension iff it is conflict-free and a fixed point of `defenseOp F`. -/
theorem isCompleteExtension_iff_isConflictFree_and_defenseOp_eq (F : Digraph α) (S : Set α) :
    IsCompleteExtension F S ↔ IsConflictFree F S ∧ defenseOp F S = S := by
  rw [isCompleteExtension_iff, isAdmissibleExtension_iff]
  constructor
  · rintro ⟨⟨hcf, hadm⟩, hcomp⟩
    refine ⟨hcf, Set.Subset.antisymm (fun a ha ↦ ?_) (fun a ha ↦ ?_)⟩
    · rw [mem_defenseOp_iff] at ha
      exact hcomp a ha
    · rw [mem_defenseOp_iff]
      exact hadm a ha
  · rintro ⟨hcf, hfix⟩
    refine ⟨⟨hcf, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
    · rw [← hfix, mem_defenseOp_iff] at ha
      exact ha
    · rw [← hfix, mem_defenseOp_iff]
      exact ha

/-- Dung's Fundamental Lemma: if `S` is admissible in `F` and defends `a`, then `insert a S` is
admissible in `F` (note that `¬ F.Adj a a` follows automatically from `IsConflictFree F S` and
`IsDefended F S a`). -/
theorem isAdmissibleExtension_insert {F : Digraph α} {S : Set α}
    (hS : IsAdmissibleExtension F S) {a : α} (ha : IsDefended F S a) :
    IsAdmissibleExtension F (insert a S) := by
  rw [isAdmissibleExtension_iff] at hS ⊢
  rcases hS with ⟨hcf, hadm⟩
  rw [isConflictFree_iff] at hcf
  rw [isDefended_iff] at ha
  refine ⟨?_, ?_⟩
  · rw [isConflictFree_iff]
    intro x hx y hy hxy
    rcases Set.mem_insert_iff.mp hx with rfl | hxS <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hyS
    · obtain ⟨c, hcS, hca⟩ := ha _ hxy
      obtain ⟨d, hdS, hdc⟩ := ha c hca
      exact hcf d hdS c hcS hdc
    · have hy' := hadm y hyS
      rw [isDefended_iff] at hy'
      obtain ⟨c, hcS, hcx⟩ := hy' x hxy
      obtain ⟨d, hdS, hdc⟩ := ha c hcx
      exact hcf d hdS c hcS hdc
    · obtain ⟨c, hcS, hcx⟩ := ha x hxy
      exact hcf c hcS x hxS hcx
    · exact hcf x hxS y hyS hxy
  · intro z hz
    have hsub : S ⊆ insert a S := Set.subset_insert a S
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact isDefended_mono hsub ((isDefended_iff).mpr ha)
    · exact isDefended_mono hsub (hadm z hzS)

end MonotonicityAndFundamentalLemma

section InclusionChain

variable {α : Type*}

/-- Every stable extension is admissible. -/
theorem IsStableExtension.isAdmissibleExtension {F : Digraph α} {S : Set α}
    (hS : IsStableExtension F S) : IsAdmissibleExtension F S := by
  rw [isStableExtension_iff] at hS
  rw [isAdmissibleExtension_iff]
  rcases hS with ⟨hcf, hdef⟩
  refine ⟨hcf, fun a ha ↦ ?_⟩
  rw [isDefended_def]
  intro b hba
  by_cases hbS : b ∈ S
  · rw [isConflictFree_iff] at hcf
    exact False.elim (hcf b hbS a ha hba)
  · exact hdef b hbS

/-- Inclusion `s(F) ⊆ p(F)`: every stable extension is a preferred extension. -/
theorem IsStableExtension.isPreferredExtension {F : Digraph α} {S : Set α}
    (hS : IsStableExtension F S) : IsPreferredExtension F S := by
  have hadm := hS.isAdmissibleExtension
  rw [isStableExtension_iff] at hS
  rw [isPreferredExtension_iff]
  refine ⟨hadm, fun T hT hST ↦ ?_⟩
  obtain ⟨a, haT, haS⟩ := Set.exists_of_ssubset hST
  have hdef := hS.2 a haS
  rw [isDefeated_iff] at hdef
  obtain ⟨b, hbS, hba⟩ := hdef
  rw [isAdmissibleExtension_iff, isConflictFree_iff] at hT
  exact hT.1 b (hST.1 hbS) a haT hba

/-- Inclusion `p(F) ⊆ c(F)`: every preferred extension is complete. -/
theorem IsPreferredExtension.isCompleteExtension {F : Digraph α} {S : Set α}
    (hS : IsPreferredExtension F S) : IsCompleteExtension F S := by
  rw [isPreferredExtension_iff] at hS
  rw [isCompleteExtension_iff]
  refine ⟨hS.1, fun a ha ↦ ?_⟩
  by_contra haS
  have hins : IsAdmissibleExtension F (insert a S) :=
    isAdmissibleExtension_insert hS.1 ha
  exact hS.2 (insert a S) hins (Set.ssubset_insert haS)

/-- Inclusion `c(F) ⊆ a(F)`: every complete extension is an admissible extension. -/
theorem IsCompleteExtension.isAdmissibleExtension {F : Digraph α} {S : Set α}
    (hS : IsCompleteExtension F S) : IsAdmissibleExtension F S := by
  rw [isCompleteExtension_iff] at hS
  exact hS.1

/-- Every stable extension is semi-stable. -/
theorem IsStableExtension.isSemiStableExtension {F : Digraph α} {S : Set α}
    (hS : IsStableExtension F S) : IsSemiStableExtension F S := by
  have hadm := hS.isAdmissibleExtension
  rw [isStableExtension_iff] at hS
  rw [isSemiStableExtension_iff]
  refine ⟨hadm, fun T _ hRT ↦ ?_⟩
  have hruniv : rangeSet F S = Set.univ := by
    ext x
    simp only [mem_rangeSet_iff, Set.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr (hS.2 x hxS)
  rw [hruniv] at hRT
  exact not_ssubset_of_subset (Set.subset_univ _) hRT

/-- Every semi-stable extension is preferred. -/
theorem IsSemiStableExtension.isPreferredExtension {F : Digraph α} {S : Set α}
    (hS : IsSemiStableExtension F S) : IsPreferredExtension F S := by
  rw [isSemiStableExtension_iff] at hS
  rw [isPreferredExtension_iff]
  refine ⟨hS.1, fun T hT hST ↦ ?_⟩
  have hrsub : rangeSet F S ⊆ rangeSet F T := by
    intro x hx
    rw [mem_rangeSet_iff] at hx ⊢
    rcases hx with hxS | hxD
    · exact Or.inl (hST.1 hxS)
    · exact Or.inr (isDefeated_mono hST.1 hxD)
  obtain ⟨a, haT, haS⟩ := Set.exists_of_ssubset hST
  have haRangeT : a ∈ rangeSet F T := (mem_rangeSet_iff).mpr (Or.inl haT)
  have haNotRangeS : a ∉ rangeSet F S := by
    rw [mem_rangeSet_iff, isDefeated_iff]
    rintro (haS' | ⟨b, hbS, hba⟩)
    · exact haS haS'
    · rw [isAdmissibleExtension_iff, isConflictFree_iff] at hT
      exact hT.1 b (hST.1 hbS) a haT hba
  exact hS.2 T hT ⟨hrsub, fun hback ↦ haNotRangeS (hback haRangeT)⟩

end InclusionChain

section NonemptinessAndUniqueness

variable {α : Type*}

/-- The empty set is always admissible, so `a(F) ≠ ∅`. -/
theorem empty_isAdmissibleExtension (F : Digraph α) : IsAdmissibleExtension F ∅ := by
  rw [isAdmissibleExtension_iff, isConflictFree_iff]
  exact ⟨fun _ ha ↦ False.elim ha, fun _ ha ↦ False.elim ha⟩

theorem nonempty_admissibleExtensions (F : Digraph α) :
    {S : Set α | IsAdmissibleExtension F S}.Nonempty :=
  ⟨∅, empty_isAdmissibleExtension F⟩

/-- On a finite framework, `p(F) ≠ ∅`. -/
theorem exists_isPreferredExtension [Finite α] (F : Digraph α) :
    ∃ S, IsPreferredExtension F S := by
  obtain ⟨S, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {S : Set α | IsAdmissibleExtension F S}) (nonempty_admissibleExtensions F)
  refine ⟨S, ?_⟩
  rw [isPreferredExtension_iff]
  refine ⟨hmax.prop, fun T hT hST ↦ ?_⟩
  exact hST.2 (hmax.le_of_ge hT hST.1)

/-- On a finite framework, `c(F) ≠ ∅`. -/
theorem exists_isCompleteExtension [Finite α] (F : Digraph α) :
    ∃ S, IsCompleteExtension F S := by
  obtain ⟨S, hS⟩ := exists_isPreferredExtension F
  exact ⟨S, hS.isCompleteExtension⟩

/-- On a finite framework, `g(F) ≠ ∅`. -/
theorem exists_isGroundedExtension [Finite α] (F : Digraph α) :
    ∃ S, IsGroundedExtension F S := by
  obtain ⟨S₀, hS₀⟩ := exists_isCompleteExtension F
  let 𝒞 : Set (Set α)ᵒᵈ := {S : Set α | IsCompleteExtension F S}
  obtain ⟨S, hmin⟩ := Set.Finite.exists_maximal (Set.toFinite 𝒞) ⟨OrderDual.toDual S₀, hS₀⟩
  refine ⟨OrderDual.ofDual S, ?_⟩
  rw [isGroundedExtension_iff]
  refine ⟨hmin.prop, fun T hT hTS ↦ ?_⟩
  have hle : OrderDual.toDual (OrderDual.ofDual S) ≤ OrderDual.toDual T := hTS.1
  have hge : OrderDual.toDual T ≤ OrderDual.toDual (OrderDual.ofDual S) := hmin.le_of_ge hT hle
  exact hTS.2 hge

/-- On a finite framework, `ss(F) ≠ ∅`. -/
theorem exists_isSemiStableExtension [Finite α] (F : Digraph α) :
    ∃ S, IsSemiStableExtension F S := by
  obtain ⟨S, hmax⟩ := Set.Finite.exists_maximalFor (rangeSet F)
    {S : Set α | IsAdmissibleExtension F S} (Set.toFinite _) (nonempty_admissibleExtensions F)
  refine ⟨S, ?_⟩
  rw [isSemiStableExtension_iff]
  refine ⟨hmax.1, fun T hT hRT ↦ ?_⟩
  exact hRT.2 (hmax.2 hT hRT.1)

/-- On a finite framework, `g(F)` contains a unique extension, equal to the least fixed point of
`defenseOp F`. -/
theorem existsUnique_isGroundedExtension [Finite α] (F : Digraph α) :
    ∃! S, IsGroundedExtension F S := by
  let G : Set α := OrderHom.lfp (defenseOrderHom F)
  have hG_le_complete : ∀ T, IsCompleteExtension F T → G ⊆ T := by
    intro T hT
    have hfix : defenseOrderHom F T ≤ T := by
      rw [defenseOrderHom_apply,
        ((isCompleteExtension_iff_isConflictFree_and_defenseOp_eq F T).mp hT).2]
    exact OrderHom.lfp_le (defenseOrderHom F) hfix
  have hG_complete : IsCompleteExtension F G := by
    rw [isCompleteExtension_iff_isConflictFree_and_defenseOp_eq]
    refine ⟨?_, ?_⟩
    · obtain ⟨T₀, hT₀⟩ := exists_isCompleteExtension F
      have hT₀cf : IsConflictFree F T₀ := by
        rw [isCompleteExtension_iff, isAdmissibleExtension_iff] at hT₀
        exact hT₀.1.1
      exact isConflictFree_mono (hG_le_complete T₀ hT₀) hT₀cf
    · exact OrderHom.map_lfp (defenseOrderHom F)
  have hG_grounded : IsGroundedExtension F G := by
    rw [isGroundedExtension_iff]
    exact ⟨hG_complete, fun T hT hTG ↦ not_ssubset_of_subset (hG_le_complete T hT) hTG⟩
  refine ⟨G, hG_grounded, fun S hS ↦ ?_⟩
  dsimp only at hS
  rw [isGroundedExtension_iff] at hS
  have hGS : G ⊆ S := hG_le_complete S hS.1
  by_contra hne
  exact hS.2 G hG_complete ⟨hGS, fun hSG ↦ hne (Set.Subset.antisymm hSG hGS)⟩

/-- The grounded extension `g(F)` is a subset of every complete extension of `F`. -/
theorem IsGroundedExtension.subset_of_isCompleteExtension {F : Digraph α} {S T : Set α}
    (hS : IsGroundedExtension F S) (hT : IsCompleteExtension F T) : S ⊆ T := by
  let L : Set α := OrderHom.lfp (defenseOrderHom F)
  have hL_le : ∀ U, IsCompleteExtension F U → L ⊆ U := fun U hU ↦
    OrderHom.lfp_le (defenseOrderHom F) (by
      rw [defenseOrderHom_apply,
        ((isCompleteExtension_iff_isConflictFree_and_defenseOp_eq F U).mp hU).2])
  have hL_comp : IsCompleteExtension F L := by
    rw [isCompleteExtension_iff_isConflictFree_and_defenseOp_eq]
    have hScf : IsConflictFree F S :=
      (isAdmissibleExtension_iff.mp
        ((isCompleteExtension_iff.mp (isGroundedExtension_iff.mp hS).1).1)).1
    exact ⟨isConflictFree_mono (hL_le S (isGroundedExtension_iff.mp hS).1) hScf,
      OrderHom.map_lfp (defenseOrderHom F)⟩
  have hLS : L ⊆ S := hL_le S (isGroundedExtension_iff.mp hS).1
  have hSL : S ⊆ L := by
    by_contra hnot
    exact (isGroundedExtension_iff.mp hS).2 L hL_comp ⟨hLS, hnot⟩
  exact hSL.trans (hL_le T hT)

/-- On a finite framework, `i(F)` contains a unique extension. -/
theorem existsUnique_isIdealExtension [Finite α] (F : Digraph α) :
    ∃! S, IsIdealExtension F S := by
  let P : Set α := preferredCap F
  have hP_cf : IsConflictFree F P := by
    obtain ⟨T₀, hT₀⟩ := exists_isPreferredExtension F
    have hT₀cf : IsConflictFree F T₀ := by
      rw [isPreferredExtension_iff, isAdmissibleExtension_iff] at hT₀
      exact hT₀.1.1
    exact isConflictFree_mono (fun _ hx ↦ mem_preferredCap_iff.mp hx T₀ hT₀) hT₀cf
  let I : Set α := ⋃ U ∈ {U : Set α | IsAdmissibleExtension F U ∧ U ⊆ P}, U
  have hI_sub_P : I ⊆ P := Set.iUnion₂_subset fun _ hU ↦ hU.2
  have hI_adm : IsAdmissibleExtension F I := by
    rw [isAdmissibleExtension_iff]
    refine ⟨isConflictFree_mono hI_sub_P hP_cf, fun a ha ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp ha with ⟨U, hU, haU⟩
    have hUadm := hU.1
    rw [isAdmissibleExtension_iff] at hUadm
    exact isDefended_mono (Set.subset_iUnion₂ U hU) (hUadm.2 a haU)
  have hI_ideal : IsIdealExtension F I := by
    rw [isIdealExtension_iff]
    refine ⟨hI_adm, hI_sub_P, fun U hUadm hUP hIU ↦ ?_⟩
    exact not_ssubset_of_subset (Set.subset_iUnion₂ U ⟨hUadm, hUP⟩) hIU
  refine ⟨I, hI_ideal, fun S hS ↦ ?_⟩
  dsimp only at hS
  rw [isIdealExtension_iff] at hS
  have hSI : S ⊆ I :=
    Set.subset_iUnion₂ (s := fun U _ ↦ U) S (⟨hS.1, hS.2.1⟩ : IsAdmissibleExtension F S ∧ S ⊆ P)
  by_contra hne
  exact hS.2.2 I hI_adm hI_sub_P ⟨hSI, fun hIS ↦ hne (Set.Subset.antisymm hSI hIS)⟩

/-- On a finite framework, `e(F)` contains a unique extension. -/
theorem existsUnique_isEagerExtension [Finite α] (F : Digraph α) :
    ∃! S, IsEagerExtension F S := by
  let Q : Set α := semiStableCap F
  have hQ_cf : IsConflictFree F Q := by
    obtain ⟨T₀, hT₀⟩ := exists_isSemiStableExtension F
    have hT₀cf : IsConflictFree F T₀ := by
      rw [isSemiStableExtension_iff, isAdmissibleExtension_iff] at hT₀
      exact hT₀.1.1
    exact isConflictFree_mono (fun _ hx ↦ mem_semiStableCap_iff.mp hx T₀ hT₀) hT₀cf
  let E : Set α := ⋃ U ∈ {U : Set α | IsAdmissibleExtension F U ∧ U ⊆ Q}, U
  have hE_sub_Q : E ⊆ Q := Set.iUnion₂_subset fun _ hU ↦ hU.2
  have hE_adm : IsAdmissibleExtension F E := by
    rw [isAdmissibleExtension_iff]
    refine ⟨isConflictFree_mono hE_sub_Q hQ_cf, fun a ha ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp ha with ⟨U, hU, haU⟩
    have hUadm := hU.1
    rw [isAdmissibleExtension_iff] at hUadm
    exact isDefended_mono (Set.subset_iUnion₂ U hU) (hUadm.2 a haU)
  have hE_comp : IsCompleteExtension F E := by
    rw [isCompleteExtension_iff]
    refine ⟨hE_adm, fun a ha ↦ ?_⟩
    have hins_sub_Q : insert a E ⊆ Q := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxE
      · rw [mem_semiStableCap_iff]
        intro T hT
        have hTcomp : IsCompleteExtension F T :=
          hT.isPreferredExtension.isCompleteExtension
        rw [isCompleteExtension_iff] at hTcomp
        have hET : E ⊆ T := fun y hy ↦ mem_semiStableCap_iff.mp (hE_sub_Q hy) T hT
        exact hTcomp.2 x (isDefended_mono hET ha)
      · exact hE_sub_Q hxE
    have hins_adm : IsAdmissibleExtension F (insert a E) :=
      isAdmissibleExtension_insert hE_adm ha
    exact Set.subset_iUnion₂ (insert a E)
      (⟨hins_adm, hins_sub_Q⟩ : IsAdmissibleExtension F (insert a E) ∧ insert a E ⊆ Q)
      (Set.mem_insert a E)
  have hE_eager : IsEagerExtension F E := by
    rw [isEagerExtension_iff]
    refine ⟨hE_comp, hE_sub_Q, fun U hUadm hUQ hEU ↦ ?_⟩
    exact not_ssubset_of_subset (Set.subset_iUnion₂ U ⟨hUadm, hUQ⟩) hEU
  refine ⟨E, hE_eager, fun S hS ↦ ?_⟩
  dsimp only at hS
  rw [isEagerExtension_iff] at hS
  have hSE : S ⊆ E :=
    Set.subset_iUnion₂ (s := fun U _ ↦ U) S
      (⟨hS.1.isAdmissibleExtension, hS.2.1⟩ : IsAdmissibleExtension F S ∧ S ⊆ Q)
  by_contra hne
  exact hS.2.2 E hE_adm hE_sub_Q ⟨hSE, fun hES ↦ hne (Set.Subset.antisymm hSE hES)⟩

/-- Grounded-extension criterion from Section 8 (`main.tex`, line 523): a complete extension `S`
is grounded iff its `cf`-block index set is `⊆`-minimal among all complete extensions (so `cfBlock
F S` is zero and no complete extension has a strictly smaller principal `cf`-block). -/
theorem isGroundedExtension_iff_minimal_cfBlock (F : Digraph α) (S : Set α) :
    IsGroundedExtension F S ↔
      IsCompleteExtension F S ∧ cfBlock F S = 0 ∧
        ∀ T, IsCompleteExtension F T → ¬ (T ⊂ S) := by
  rw [isGroundedExtension_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, ?_, hmin⟩
    ext r c
    rw [cfBlock_apply, Matrix.zero_apply, afMatrix_eq_zero_iff]
    have hS' := hS
    rw [isCompleteExtension_iff, isAdmissibleExtension_iff, isConflictFree_iff] at hS'
    exact hS'.1.1 r.1 r.2 c.1 c.2
  · rintro ⟨hS, _, hmin⟩
    exact ⟨hS, hmin⟩

/-- Order-minimality form of the Section 8 criterion on finite frameworks: a complete extension
`S` is grounded iff its `cf`-block has zero entries and minimum order `Nat.card S` among all
complete extensions of `F`. -/
theorem isGroundedExtension_iff_min_order_cfBlock [Finite α] (F : Digraph α) (S : Set α) :
    IsGroundedExtension F S ↔
      IsCompleteExtension F S ∧ cfBlock F S = 0 ∧
        ∀ T, IsCompleteExtension F T → Nat.card S ≤ Nat.card T := by
  constructor
  · intro hS
    refine ⟨(isGroundedExtension_iff.mp hS).1,
      (isGroundedExtension_iff_minimal_cfBlock F S).mp hS |>.2.1, fun T hT ↦ ?_⟩
    exact Nat.card_le_card_of_injective (Set.inclusion (hS.subset_of_isCompleteExtension hT))
      (Set.inclusion_injective _)
  · rintro ⟨hS, _, hcard⟩
    rw [isGroundedExtension_iff]
    refine ⟨hS, fun T hT hTS ↦ ?_⟩
    have hle : Nat.card S ≤ Nat.card T := hcard T hT
    classical
    let _ : Fintype α := Fintype.ofFinite α
    let _ : Fintype S := Set.Finite.fintype (Set.toFinite S)
    let _ : Fintype T := Set.Finite.fintype (Set.toFinite T)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
    have hlt : Fintype.card T < Fintype.card S := by
      have hss := Set.toFinset_ssubset_toFinset.mpr hTS
      simpa only [Set.toFinset_card] using Finset.card_lt_card hss
    exact Nat.not_lt_of_ge hle hlt

end NonemptinessAndUniqueness

end

end Papers.arxiv_1110_1416
