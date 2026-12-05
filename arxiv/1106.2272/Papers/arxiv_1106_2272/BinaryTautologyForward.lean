module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Xu, Sanyang Liu, "Soundness and
   completeness of the cirquent calculus system CL6 for computability logic", arXiv:1106.2272,
   https://arxiv.org/abs/1106.2272. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_2272.CL6
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Forward Direction of Lemma 7: CL6-Provable Cirquents Are Instances of Binary Tautologies

This module proves the `(⇒)` direction of **Lemma 7** (`main.tex:406-544`) of Wenyan Xu and
Sanyang Liu, *Soundness and completeness of the cirquent calculus system CL6 for computability
logic* (`arXiv:1106.2272`): every cirquent provable in **CL6** is an instance of a binary
tautology.

## Main results

- `Papers.arxiv_1106_2272.CL6.isInstanceOfBinaryTautology_of_provable`:
  `CL6.Provable C → C.IsInstanceOfBinaryTautology`.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CL6

universe u v

variable {Gen : Type u} {Elem : Type v}

private theorem exists_disjoint_renaming [Infinite Gen] (avoid S : Finset Gen) :
    ∃ f : Gen → Gen, (∀ P ∈ S, f P ∉ avoid) ∧ Set.InjOn f S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert a s ha ih =>
      rcases ih with ⟨f, hdisj, hinj⟩
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (avoid ∪ s.image f)
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hb
      refine ⟨Function.update f a b, ?_, ?_⟩
      · intro P hP
        simp only [Finset.mem_insert] at hP
        rcases hP with rfl | hP
        · simpa using hb.1
        · have hne : P ≠ a := fun h ↦ ha (h ▸ hP)
          simpa [Function.update, hne] using hdisj P hP
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with hxa | hx <;> rcases hy with hya | hy
        · rw [hxa, hya]
        · subst hxa
          have hne : y ≠ x := fun h ↦ ha (h ▸ hy)
          simp only [Function.update_self, Function.update_of_ne hne] at hxy
          exact False.elim (hb.2 y hy hxy.symm)
        · subst hya
          have hne : x ≠ y := fun h ↦ ha (h ▸ hx)
          simp only [Function.update_self, Function.update_of_ne hne] at hxy
          exact False.elim (hb.2 x hx hxy)
        · have hnx : x ≠ a := fun h ↦ ha (h ▸ hx)
          have hny : y ≠ a := fun h ↦ ha (h ▸ hy)
          simp only [Function.update_of_ne hnx, Function.update_of_ne hny] at hxy
          exact hinj hx hy hxy

private theorem formula_posCount_rename [DecidableEq Gen] {S : Finset Gen} {f : Gen → Gen}
    (hinj : Set.InjOn f S) {F : Formula Gen Elem} (hsub : F.genAtoms ⊆ S) (Q : Gen) :
    (F.subst (fun P ↦ .genLit true (f P))).posCount Q =
      if h : ∃ P ∈ S, f P = Q then F.posCount h.choose else 0 := by
  classical
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b a =>
      have ha : a ∈ S := hsub (by simp)
      cases b
      · simp
      · simp only [Formula.subst_genLit_true, Formula.posCount_genLit_true]
        by_cases h1 : f a = Q
        · have h2 : ∃ P ∈ S, f P = Q := ⟨a, ha, h1⟩
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have heq : h2.choose = a := hinj h2.choose_spec.1 ha (h2.choose_spec.2.trans h1.symm)
          simp [heq]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ∃ P ∈ S, f P = Q
          · simp only [h2, ↓reduceDIte]
            have hne : a ≠ h2.choose := fun h ↦ h1 (h ▸ h2.choose_spec.2)
            simp [hne]
          · simp [h2]
  | and F G ihF ihG =>
      simp only [Formula.genAtoms_and] at hsub
      have hF : F.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_left hsub
      have hG : G.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_right hsub
      simp only [Formula.subst_and, Formula.posCount_and, ihF hF, ihG hG]
      split_ifs <;> omega
  | or F G ihF ihG =>
      simp only [Formula.genAtoms_or] at hsub
      have hF : F.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_left hsub
      have hG : G.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_right hsub
      simp only [Formula.subst_or, Formula.posCount_or, ihF hF, ihG hG]
      split_ifs <;> omega

private theorem formula_negCount_rename [DecidableEq Gen] {S : Finset Gen} {f : Gen → Gen}
    (hinj : Set.InjOn f S) {F : Formula Gen Elem} (hsub : F.genAtoms ⊆ S) (Q : Gen) :
    (F.subst (fun P ↦ .genLit true (f P))).negCount Q =
      if h : ∃ P ∈ S, f P = Q then F.negCount h.choose else 0 := by
  classical
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b a =>
      have ha : a ∈ S := hsub (by simp)
      cases b
      · simp only [Formula.subst_genLit_false, Formula.neg_genLit, Bool.not_true,
          Formula.negCount_genLit_false]
        by_cases h1 : f a = Q
        · have h2 : ∃ P ∈ S, f P = Q := ⟨a, ha, h1⟩
          simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
          have heq : h2.choose = a := hinj h2.choose_spec.1 ha (h2.choose_spec.2.trans h1.symm)
          simp [heq]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : ∃ P ∈ S, f P = Q
          · simp only [h2, ↓reduceDIte]
            have hne : a ≠ h2.choose := fun h ↦ h1 (h ▸ h2.choose_spec.2)
            simp [hne]
          · simp [h2]
      · simp
  | and F G ihF ihG =>
      simp only [Formula.genAtoms_and] at hsub
      have hF : F.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_left hsub
      have hG : G.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_right hsub
      simp only [Formula.subst_and, Formula.negCount_and, ihF hF, ihG hG]
      split_ifs <;> omega
  | or F G ihF ihG =>
      simp only [Formula.genAtoms_or] at hsub
      have hF : F.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_left hsub
      have hG : G.genAtoms ⊆ S := Finset.Subset.trans Finset.subset_union_right hsub
      simp only [Formula.subst_or, Formula.negCount_or, ihF hF, ihG hG]
      split_ifs <;> omega

private theorem formula_genAtoms_rename [DecidableEq Gen] (f : Gen → Gen)
    (F : Formula Gen Elem) :
    (F.subst (fun P ↦ .genLit true (f P))).genAtoms = F.genAtoms.image f := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b a => cases b <;> simp
  | and F G ihF ihG => simp [ihF, ihG, Finset.image_union]
  | or F G ihF ihG => simp [ihF, ihG, Finset.image_union]

private theorem cirquent_rename_disjoint [DecidableEq Gen] [Infinite Gen]
    (avoid : Finset Gen) (C : Cirquent Gen Elem) (hbin : C.IsBinary) (htaut : C.IsTautology)
    (σ : Subst Gen Elem) :
    ∃ (C' : Cirquent Gen Elem) (σ' : Subst Gen Elem),
      C'.IsBinary ∧ C'.IsTautology ∧ Disjoint avoid C'.genAtoms ∧ C'.subst σ' = C.subst σ := by
  classical
  obtain ⟨f, hdisj, hinj⟩ := exists_disjoint_renaming avoid C.genAtoms
  let ren : Subst Gen Elem := fun P ↦ .genLit true (f P)
  let C' : Cirquent Gen Elem := C.subst ren
  let σ' : Subst Gen Elem := fun Q ↦
    if h : ∃ P ∈ C.genAtoms, f P = Q then σ h.choose else .genLit true Q
  refine ⟨C', σ', ?_, Cirquent.isTautology_subst htaut ren, ?_, ?_⟩
  · rw [Cirquent.isBinary_iff] at hbin ⊢
    intro Q
    have hpool_pos : ∀ l : List (Formula Gen Elem),
        (∀ F ∈ l, F.genAtoms ⊆ C.genAtoms) →
        Cirquent.poolSum (Formula.posCount Q) (l.map (Formula.subst ren)) =
          if h : ∃ P ∈ C.genAtoms, f P = Q then
            Cirquent.poolSum (Formula.posCount h.choose) l
          else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons F rest ih =>
          simp only [List.map_cons, Cirquent.poolSum_cons,
            ih (fun G hG ↦ hl G (List.mem_cons_of_mem _ hG))]
          have hF := formula_posCount_rename hinj (hl F List.mem_cons_self) Q
          dsimp only [ren]
          rw [hF]
          split_ifs <;> omega
    have hpool_neg : ∀ l : List (Formula Gen Elem),
        (∀ F ∈ l, F.genAtoms ⊆ C.genAtoms) →
        Cirquent.poolSum (Formula.negCount Q) (l.map (Formula.subst ren)) =
          if h : ∃ P ∈ C.genAtoms, f P = Q then
            Cirquent.poolSum (Formula.negCount h.choose) l
          else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons F rest ih =>
          simp only [List.map_cons, Cirquent.poolSum_cons,
            ih (fun G hG ↦ hl G (List.mem_cons_of_mem _ hG))]
          have hF := formula_negCount_rename hinj (hl F List.mem_cons_self) Q
          dsimp only [ren]
          rw [hF]
          split_ifs <;> omega
    have hsub : ∀ F ∈ C.pool, F.genAtoms ⊆ C.genAtoms := fun F hF P hP ↦
      (Cirquent.mem_genAtoms_iff_exists P C).mpr ⟨F, hF, hP⟩
    rw [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum]
    simp only [C', Cirquent.subst_pool, hpool_pos C.pool hsub, hpool_neg C.pool hsub]
    split_ifs with h
    · have := hbin h.choose
      rw [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
        Cirquent.negCount_eq_poolSum] at this
      exact this
    · omega
  · rw [Finset.disjoint_left]
    intro Q hQa hQC'
    rw [Cirquent.mem_genAtoms_iff_exists] at hQC'
    rcases hQC' with ⟨F', hF', hQ⟩
    simp only [C', Cirquent.subst_pool, List.mem_map] at hF'
    rcases hF' with ⟨F, hF, rfl⟩
    rw [formula_genAtoms_rename, Finset.mem_image] at hQ
    rcases hQ with ⟨P, hP, rfl⟩
    exact hdisj P ((Cirquent.mem_genAtoms_iff_exists P C).mpr ⟨F, hF, hP⟩) hQa
  · rw [← Cirquent.subst_compSubst]
    apply Cirquent.subst_congr
    intro P hP
    have hex : ∃ P' ∈ C.genAtoms, f P' = f P := ⟨P, hP, rfl⟩
    simp only [Formula.compSubst_apply, ren, Formula.subst_genLit_true, σ', hex, ↓reduceDIte]
    have heq : hex.choose = P := hinj hex.choose_spec.1 hP hex.choose_spec.2
    rw [heq]

private theorem formula_counts_subst_elem_or_id [DecidableEq Gen]
    (δ : Subst Gen Elem)
    (hδ : ∀ P : Gen, (δ P).IsElementary ∨ δ P = .genLit true P)
    (F : Formula Gen Elem) (Q : Gen) :
    (F.subst δ).posCount Q ≤ F.posCount Q ∧ (F.subst δ).negCount Q ≤ F.negCount Q := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit b a =>
      rcases hδ a with hElem | hid
      · cases b
        · simp [Formula.posCount_eq_zero_of_isElementary (Formula.isElementary_neg hElem),
            Formula.negCount_eq_zero_of_isElementary (Formula.isElementary_neg hElem)]
        · simp [Formula.posCount_eq_zero_of_isElementary hElem,
            Formula.negCount_eq_zero_of_isElementary hElem]
      · cases b <;> simp [hid]
  | and F G ihF ihG =>
      simp only [Formula.subst_and, Formula.posCount_and, Formula.negCount_and]
      omega
  | or F G ihF ihG =>
      simp only [Formula.subst_or, Formula.posCount_or, Formula.negCount_or]
      omega

private theorem list_map_eq_append_pair {α β : Type*} (f : α → β) {l : List α}
    {pre post : List β} {E F : β} (h : l.map f = pre ++ [E, F] ++ post) :
    ∃ pre' post' E' F',
      l = pre' ++ [E', F'] ++ post' ∧
      pre'.map f = pre ∧ post'.map f = post ∧ f E' = E ∧ f F' = F := by
  have hlen : pre.length + 2 ≤ l.length := by
    have := congrArg List.length h
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at this
    omega
  refine ⟨l.take pre.length, l.drop (pre.length + 2),
    l[pre.length]'(by omega), l[pre.length + 1]'(by omega), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (List.take_append_drop pre.length l).symm
    have h2 : l.drop pre.length =
        [l[pre.length]'(by omega), l[pre.length + 1]'(by omega)] ++ l.drop (pre.length + 2) := by
      rw [List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (by omega)]
      simp
    rw [h2] at h1
    simp [List.append_assoc] at h1 ⊢
  · have := congrArg (List.take pre.length) h
    simpa [List.map_take, List.append_assoc] using this
  · have := congrArg (List.drop (pre.length + 2)) h
    have hlen' : (pre ++ [E, F]).length = pre.length + 2 := by simp
    rw [← List.map_drop, List.drop_append_of_le_length (by omega)] at this
    simpa [hlen'] using this
  · have := congrArg (fun m ↦ m[pre.length]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : pre.length < l.length),
      Option.map_some] at this
    have hr : (pre ++ [E, F] ++ post)[pre.length]? = some E := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp
    rw [hr] at this
    exact Option.some.inj this
  · have := congrArg (fun m ↦ m[pre.length + 1]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : pre.length + 1 < l.length),
      Option.map_some] at this
    have hr : (pre ++ [E, F] ++ post)[pre.length + 1]? = some F := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp
    rw [hr] at this
    exact Option.some.inj this

private theorem list_map_eq_append {α β : Type*} (f : α → β) {l : List α}
    {pre post : List β} (h : l.map f = pre ++ post) :
    ∃ pre' post', l = pre' ++ post' ∧ pre'.map f = pre ∧ post'.map f = post := by
  refine ⟨l.take pre.length, l.drop pre.length, (List.take_append_drop pre.length l).symm, ?_, ?_⟩
  · have := congrArg (List.take pre.length) h
    simpa [List.map_take] using this
  · have := congrArg (List.drop pre.length) h
    simpa [List.map_drop] using this

/-- Forward direction of Lemma 7 (`main.tex:406-544`): every cirquent provable in **CL6** is an
instance of a binary tautology. -/
theorem isInstanceOfBinaryTautology_of_provable [DecidableEq Gen] [Infinite Gen]
    {C : Cirquent Gen Elem} (h : Provable C) : C.IsInstanceOfBinaryTautology := by
  classical
  rw [Cirquent.isInstanceOfBinaryTautology_iff]
  induction h with
  | axiom_empty =>
      refine ⟨Cirquent.empty, ?_, ?_, Cirquent.isInstance_refl _⟩
      · rw [Cirquent.isBinary_iff]
        intro P
        simp [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum]
      · rw [Cirquent.isTautology_iff]
        exact fun M ↦ isTrue_empty M
  | axiom_neg F =>
      obtain ⟨P₀⟩ := (inferInstance : Nonempty Gen)
      refine ⟨Cirquent.axiomNeg (.genLit true P₀), ?_, ?_, ?_⟩
      · rw [Cirquent.isBinary_iff]
        intro P
        simp only [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
          Cirquent.negCount_eq_poolSum, Cirquent.axiomNeg_pool, Formula.neg_genLit, Bool.not_true,
          Cirquent.poolSum_cons, Cirquent.poolSum_nil, Formula.posCount_genLit_true,
          Formula.posCount_genLit_false, Formula.negCount_genLit_true,
          Formula.negCount_genLit_false]
        split_ifs <;> omega
      · rw [Cirquent.isTautology_iff]
        exact fun M ↦ isTrue_axiomNeg M _
      · rw [Cirquent.isInstance_iff]
        exact ⟨fun _ ↦ F, by simp⟩
  | axiom_top =>
      refine ⟨Cirquent.axiomTop, ?_, ?_, Cirquent.isInstance_refl _⟩
      · rw [Cirquent.isBinary_iff]
        intro P
        simp [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum, Cirquent.negCount_eq_poolSum]
      · rw [Cirquent.isTautology_iff]
        exact fun M ↦ isTrue_axiomTop M
  | mix _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨T₁, hbin₁, htaut₁, hinst₁⟩
      rcases ih₂ with ⟨T₂, hbin₂, htaut₂, hinst₂⟩
      rw [Cirquent.isInstance_iff] at hinst₁ hinst₂
      rcases hinst₁ with ⟨σ₁, hσ₁⟩
      rcases hinst₂ with ⟨σ₂, hσ₂⟩
      obtain ⟨T₂', σ₂', hbin₂', htaut₂', hdisj, hσ₂'⟩ :=
        cirquent_rename_disjoint T₁.genAtoms T₂ hbin₂ htaut₂ σ₂
      let σ : Subst Gen Elem := fun P ↦ if P ∈ T₁.genAtoms then σ₁ P else σ₂' P
      refine ⟨T₁.mix T₂', isBinary_mix_of_disjoint hbin₁ hbin₂' hdisj, ?_, ?_⟩
      · rw [Cirquent.isTautology_iff] at htaut₁ htaut₂' ⊢
        exact fun M ↦ (isTrue_mix_iff M T₁ T₂').mpr ⟨htaut₁ M, htaut₂' M⟩
      · rw [Cirquent.isInstance_iff]
        refine ⟨σ, ?_⟩
        rw [Cirquent.subst_mix, ← hσ₁, ← hσ₂, ← hσ₂']
        congr 1
        · apply Cirquent.subst_congr
          intro P hP
          simp [σ, hP]
        · apply Cirquent.subst_congr
          intro P hP
          have hnot : P ∉ T₁.genAtoms := Finset.disjoint_right.mp hdisj hP
          simp [σ, hnot]
  | exchange hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [exchangeStep_iff] at hstep
      rcases hstep with hpe | hge
      · rw [poolExchangeStep_iff] at hpe
        rcases hpe with ⟨pre, post, E, F, hpp, hcp, hcg⟩
        have hmap : T.pool.map (Formula.subst σ) = pre ++ [E, F] ++ post := by
          rw [← Cirquent.subst_pool, hσ, hpp]
        obtain ⟨pre', post', E', F', hTp, hpre, hpost, hE, hF⟩ :=
          list_map_eq_append_pair (Formula.subst σ) hmap
        have hprelen : pre'.length = pre.length := by rw [← hpre, List.length_map]
        let T' : Cirquent Gen Elem :=
          ⟨pre' ++ [F', E'] ++ post', T.groups.map (Finset.image (swapAdjNat pre'.length)), by
            intro g hg k hk
            rw [List.mem_map] at hg
            rcases hg with ⟨g₀, hg₀, rfl⟩
            rw [Finset.mem_image] at hk
            rcases hk with ⟨i, hi, rfl⟩
            have hi_lt : i < (pre' ++ [E', F'] ++ post').length :=
              hTp ▸ T.groups_subset g₀ hg₀ i hi
            have hlen : (pre' ++ [F', E'] ++ post').length =
                (pre' ++ [E', F'] ++ post').length := by simp
            rw [hlen]
            exact swapAdjNat_lt (by simp) hi_lt⟩
        have hExT : ExchangeStep T T' :=
          (exchangeStep_iff T T').mpr (Or.inl ((poolExchangeStep_iff T T').mpr
            ⟨pre', post', E', F', hTp, rfl, rfl⟩))
        refine ⟨T', ((lemma_3.1 T T' hExT).1).mpr hbin, ?_, ?_⟩
        · rw [Cirquent.isTautology_iff] at htaut ⊢
          exact fun M ↦ (isTrue_exchange_iff M hExT).mpr (htaut M)
        · rw [Cirquent.isInstance_iff]
          refine ⟨σ, Cirquent.ext ?_ ?_⟩
          · simp [T', hcp, hpre, hpost, hE, hF]
          · have hTg := congrArg Cirquent.groups hσ
            simp only [Cirquent.subst_groups] at hTg
            simpa [T', hcg, hprelen] using
              congrArg (List.map (Finset.image (swapAdjNat pre.length))) hTg
      · rw [groupExchangeStep_iff] at hge
        rcases hge with ⟨hpool, pre, post, g₁, g₂, hpg, hcg⟩
        have hTg : T.groups = pre ++ [g₁, g₂] ++ post := by
          rw [← Cirquent.subst_groups σ T, hσ, hpg]
        let T' : Cirquent Gen Elem :=
          ⟨T.pool, pre ++ [g₂, g₁] ++ post, by
            intro g hg i hi
            have hmem : g ∈ T.groups := by
              rw [hTg]
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
              tauto
            exact T.groups_subset g hmem i hi⟩
        have hExT : ExchangeStep T T' :=
          (exchangeStep_iff T T').mpr (Or.inr ((groupExchangeStep_iff T T').mpr
            ⟨rfl, pre, post, g₁, g₂, hTg, rfl⟩))
        refine ⟨T', ((lemma_3.1 T T' hExT).1).mpr hbin, ?_, ?_⟩
        · rw [Cirquent.isTautology_iff] at htaut ⊢
          exact fun M ↦ (isTrue_exchange_iff M hExT).mpr (htaut M)
        · rw [Cirquent.isInstance_iff]
          refine ⟨σ, Cirquent.ext ?_ ?_⟩
          · have hTp := congrArg Cirquent.pool hσ
            simpa [T', hpool] using hTp
          · simp [T', hcg]
  | weakening hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [weakeningStep_iff] at hstep
      rcases hstep with hgw | hpw
      · rw [groupWeakeningStep_iff] at hgw
        rcases hgw with ⟨hpool, pre, post, g, i, hi, hnot, hpg, hcg⟩
        have hTg : T.groups = pre ++ [g] ++ post := by
          rw [← Cirquent.subst_groups σ T, hσ, hpg]
        have hiT : i < T.pool.length := by
          have := congrArg (fun c ↦ c.pool.length) hσ
          simp only [Cirquent.subst_pool, List.length_map] at this
          omega
        let T' : Cirquent Gen Elem :=
          ⟨T.pool, pre ++ [insert i g] ++ post, by
            intro g' hg' k hk
            simp only [List.mem_append, List.mem_singleton] at hg'
            rcases hg' with (hg' | rfl) | hg'
            · exact T.groups_subset g' (by rw [hTg]; simp [hg']) k hk
            · simp only [Finset.mem_insert] at hk
              rcases hk with rfl | hk
              · exact hiT
              · exact T.groups_subset g (by rw [hTg]; simp) k hk
            · exact T.groups_subset g' (by rw [hTg]; simp [hg']) k hk⟩
        have hWT : WeakeningStep T T' :=
          (weakeningStep_iff T T').mpr (Or.inl ((groupWeakeningStep_iff T T').mpr
            ⟨rfl, pre, post, g, i, hiT, hnot, hTg, rfl⟩))
        refine ⟨T', ?_, ?_, ?_⟩
        · rw [Cirquent.isBinary_iff] at hbin ⊢
          intro P
          simpa [T', Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
            Cirquent.negCount_eq_poolSum] using hbin P
        · rw [Cirquent.isTautology_iff] at htaut ⊢
          exact fun M ↦ isTrue_of_weakening M hWT (htaut M)
        · rw [Cirquent.isInstance_iff]
          refine ⟨σ, Cirquent.ext ?_ ?_⟩
          · have hTp := congrArg Cirquent.pool hσ
            simpa [T', hpool] using hTp
          · simp [T', hcg]
      · rw [poolWeakeningStep_iff] at hpw
        rcases hpw with ⟨pre, post, F, hpp, hcp, hcg⟩
        have hmap : T.pool.map (Formula.subst σ) = pre ++ post := by
          rw [← Cirquent.subst_pool, hσ, hpp]
        obtain ⟨pre', post', hTp, hpre, hpost⟩ := list_map_eq_append (Formula.subst σ) hmap
        have hprelen : pre'.length = pre.length := by rw [← hpre, List.length_map]
        obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset T.genAtoms
        let T' : Cirquent Gen Elem :=
          ⟨pre' ++ [.genLit true P₀] ++ post', T.groups.map (Finset.image (shiftUp pre'.length)),
            by
              intro g hg k hk
              rw [List.mem_map] at hg
              rcases hg with ⟨g₀, hg₀, rfl⟩
              rw [Finset.mem_image] at hk
              rcases hk with ⟨i, hi, rfl⟩
              have hi_lt : i < (pre' ++ post').length := hTp ▸ T.groups_subset g₀ hg₀ i hi
              have hlen : (pre' ++ [Formula.genLit true P₀] ++ post').length =
                  (pre' ++ post').length + 1 := by simp; omega
              rw [hlen]
              exact shiftUp_lt hi_lt⟩
        have hWT : WeakeningStep T T' :=
          (weakeningStep_iff T T').mpr (Or.inr ((poolWeakeningStep_iff T T').mpr
            ⟨pre', post', .genLit true P₀, hTp, rfl, rfl⟩))
        refine ⟨T', ?_, ?_, ?_⟩
        · rw [Cirquent.isBinary_iff] at hbin ⊢
          intro P
          have hPcnt : T'.genCount P = T.genCount P + if P₀ = P then 1 else 0 := by
            simp only [T', Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
              Cirquent.negCount_eq_poolSum, hTp, Cirquent.poolSum_append, Cirquent.poolSum_cons,
              Cirquent.poolSum_nil, Formula.posCount_genLit_true, Formula.negCount_genLit_true]
            omega
          rw [hPcnt]
          by_cases heq : P₀ = P
          · subst heq
            have hz : T.genCount P₀ = 0 := by
              have := (Cirquent.mem_genAtoms_iff P₀ T).not.mp hP₀
              omega
            simp only [↓reduceIte]
            omega
          · have := hbin P
            simp only [heq, ↓reduceIte]
            omega
        · rw [Cirquent.isTautology_iff] at htaut ⊢
          exact fun M ↦ isTrue_of_weakening M hWT (htaut M)
        · rw [Cirquent.isInstance_iff]
          let σ' : Subst Gen Elem := Function.update σ P₀ F
          refine ⟨σ', Cirquent.ext ?_ ?_⟩
          · have hcongr : ∀ l : List (Formula Gen Elem),
                (∀ G ∈ l, P₀ ∉ G.genAtoms) →
                l.map (Formula.subst σ') = l.map (Formula.subst σ) := by
              intro l hl
              apply List.map_congr_left
              intro G hG
              apply Formula.subst_congr
              intro P hP
              have hne : P ≠ P₀ := fun heq ↦ hl G hG (heq ▸ hP)
              simp [σ', Function.update_of_ne hne]
            have hnot_pre : ∀ G ∈ pre', P₀ ∉ G.genAtoms := fun G hG hmem ↦
              hP₀ ((Cirquent.mem_genAtoms_iff_exists P₀ T).mpr
                ⟨G, by rw [hTp]; exact List.mem_append_left _ hG, hmem⟩)
            have hnot_post : ∀ G ∈ post', P₀ ∉ G.genAtoms := fun G hG hmem ↦
              hP₀ ((Cirquent.mem_genAtoms_iff_exists P₀ T).mpr
                ⟨G, by rw [hTp]; exact List.mem_append_right _ hG, hmem⟩)
            simp [T', hcp, hcongr pre' hnot_pre, hcongr post' hnot_post, hpre, hpost, σ']
          · have hTg := congrArg Cirquent.groups hσ
            simp only [Cirquent.subst_groups] at hTg
            simpa [T', hcg, hprelen] using
              congrArg (List.map (Finset.image (shiftUp pre.length))) hTg
  | duplication hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [duplicationStep_iff] at hstep
      rcases hstep with ⟨hpool, pre, post, g, hpg, hcg⟩
      have hTg : T.groups = pre ++ [g] ++ post := by
        rw [← Cirquent.subst_groups σ T, hσ, hpg]
      let T' : Cirquent Gen Elem :=
        ⟨T.pool, pre ++ [g, g] ++ post, by
          intro g' hg' i hi
          have hmem : g' ∈ T.groups := by
            rw [hTg]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg' ⊢
            tauto
          exact T.groups_subset g' hmem i hi⟩
      have hDT : DuplicationStep T T' :=
        (duplicationStep_iff T T').mpr ⟨rfl, pre, post, g, hTg, rfl⟩
      refine ⟨T', ((lemma_3.2.1 T T' hDT).1).mpr hbin, ?_, ?_⟩
      · rw [Cirquent.isTautology_iff] at htaut ⊢
        exact fun M ↦ (isTrue_duplication_iff M hDT).mpr (htaut M)
      · rw [Cirquent.isInstance_iff]
        refine ⟨σ, Cirquent.ext ?_ ?_⟩
        · have hTp := congrArg Cirquent.pool hσ
          simpa [T', hpool] using hTp
        · simp [T', hcg]
  | contraction hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [contractionStep_iff] at hstep
      rcases hstep with ⟨pre, post, F, hElem, hpp, hcp, hcg⟩
      have hmap : T.pool.map (Formula.subst σ) = pre ++ [F, F] ++ post := by
        rw [← Cirquent.subst_pool, hσ, hpp]
      obtain ⟨pre', post', F₁', F₂', hTp, hpre, hpost, hF₁, hF₂⟩ :=
        list_map_eq_append_pair (Formula.subst σ) hmap
      let δ : Subst Gen Elem :=
        fun P ↦ if P ∈ F₁'.genAtoms ∪ F₂'.genAtoms then σ P else .genLit true P
      have hδ : ∀ P : Gen, (δ P).IsElementary ∨ δ P = .genLit true P := by
        intro P
        by_cases hP : P ∈ F₁'.genAtoms ∪ F₂'.genAtoms
        · left
          simp only [δ, hP, ↓reduceIte]
          rcases Finset.mem_union.mp hP with hP₁ | hP₂
          · exact Formula.isElementary_of_subst_isElementary (hF₁.symm ▸ hElem) hP₁
          · exact Formula.isElementary_of_subst_isElementary (hF₂.symm ▸ hElem) hP₂
        · right
          simp only [δ, hP, ↓reduceIte]
      let T'' : Cirquent Gen Elem := T.subst δ
      have hT''_bin : T''.IsBinary := by
        rw [Cirquent.isBinary_iff] at hbin ⊢
        intro Q
        have hle : ∀ l : List (Formula Gen Elem),
            Cirquent.poolSum (Formula.posCount Q) (l.map (Formula.subst δ)) ≤
              Cirquent.poolSum (Formula.posCount Q) l ∧
            Cirquent.poolSum (Formula.negCount Q) (l.map (Formula.subst δ)) ≤
              Cirquent.poolSum (Formula.negCount Q) l := by
          intro l
          induction l with
          | nil => simp
          | cons G rest ihr =>
              have hG := formula_counts_subst_elem_or_id δ hδ G Q
              simp only [List.map_cons, Cirquent.poolSum_cons]
              omega
        have hT := hle T.pool
        have hbQ := hbin Q
        rw [Cirquent.genCount_eq_add, Cirquent.posCount_eq_poolSum,
          Cirquent.negCount_eq_poolSum] at hbQ ⊢
        simp only [T'', Cirquent.subst_pool]
        omega
      have hT''_taut : T''.IsTautology := Cirquent.isTautology_subst htaut δ
      have hF₁δ : F₁'.subst δ = F := by
        rw [← hF₁]
        apply Formula.subst_congr
        intro P hP
        have hu : P ∈ F₁'.genAtoms ∪ F₂'.genAtoms := Finset.mem_union_left _ hP
        simp only [δ, hu, ↓reduceIte]
      have hF₂δ : F₂'.subst δ = F := by
        rw [← hF₂]
        apply Formula.subst_congr
        intro P hP
        have hu : P ∈ F₁'.genAtoms ∪ F₂'.genAtoms := Finset.mem_union_right _ hP
        simp only [δ, hu, ↓reduceIte]
      have hT''_pool : T''.pool =
          pre'.map (Formula.subst δ) ++ [F, F] ++ post'.map (Formula.subst δ) := by
        simp [T'', hTp, hF₁δ, hF₂δ]
      have hprelen : (pre'.map (Formula.subst δ)).length = pre.length := by
        rw [List.length_map, ← hpre, List.length_map]
      let T' : Cirquent Gen Elem :=
        ⟨pre'.map (Formula.subst δ) ++ [F] ++ post'.map (Formula.subst δ),
          T''.groups.map (Finset.image (mergeDown (pre'.map (Formula.subst δ)).length)), by
            intro g hg k hk
            rw [List.mem_map] at hg
            rcases hg with ⟨g₀, hg₀, rfl⟩
            rw [Finset.mem_image] at hk
            rcases hk with ⟨i, hi, rfl⟩
            have hi_lt := hT''_pool ▸ T''.groups_subset g₀ hg₀ i hi
            have hlen : (pre'.map (Formula.subst δ) ++ [F, F] ++
                post'.map (Formula.subst δ)).length =
                (pre'.map (Formula.subst δ) ++ [F] ++
                post'.map (Formula.subst δ)).length + 1 := by
              simp; omega
            exact mergeDown_lt (hlen ▸ hi_lt) (by simp)⟩
      have hCT : ContractionStep T'' T' :=
        (contractionStep_iff T'' T').mpr
          ⟨pre'.map (Formula.subst δ), post'.map (Formula.subst δ), F, hElem, hT''_pool, rfl, rfl⟩
      refine ⟨T', ((lemma_6 hCT).1).mpr hT''_bin, ?_, ?_⟩
      · rw [Cirquent.isTautology_iff] at hT''_taut ⊢
        exact fun M ↦ (isTrue_contraction_iff M hCT).mpr (hT''_taut M)
      · rw [Cirquent.isInstance_iff]
        have hcomp : ∀ G : Formula Gen Elem, (G.subst δ).subst σ = G.subst σ := by
          intro G
          rw [← Formula.subst_compSubst]
          apply Formula.subst_congr
          intro P _
          simp only [Formula.compSubst_apply]
          rcases hδ P with hEδ | hid
          · rw [Formula.subst_of_isElementary hEδ]
            by_cases hP : P ∈ F₁'.genAtoms ∪ F₂'.genAtoms
            · simp only [δ, hP, ↓reduceIte]
            · simp only [δ, hP, ↓reduceIte] at hEδ
              exact False.elim (Formula.not_isElementary_genLit true P hEδ)
          · rw [hid, Formula.subst_genLit_true]
        refine ⟨σ, Cirquent.ext ?_ ?_⟩
        · have hpre' : (pre'.map (Formula.subst δ)).map (Formula.subst σ) = pre := by
            rw [← hpre, List.map_map]
            apply List.map_congr_left
            intro G _
            exact hcomp G
          have hpost' : (post'.map (Formula.subst δ)).map (Formula.subst σ) = post := by
            rw [← hpost, List.map_map]
            apply List.map_congr_left
            intro G _
            exact hcomp G
          simp [T', hcp, hpre', hpost', Formula.subst_of_isElementary hElem σ]
        · have hTg := congrArg Cirquent.groups hσ
          simp only [Cirquent.subst_groups] at hTg
          simpa [T', T'', hcg, hprelen] using
            congrArg (List.map (Finset.image (mergeDown pre.length))) hTg
  | or_intro hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [orIntroStep_iff] at hstep
      rcases hstep with ⟨pre, post, E, F, hgrp, hcp, hpp, hpg⟩
      have hmap : T.pool.map (Formula.subst σ) = pre ++ [E, F] ++ post := by
        rw [← Cirquent.subst_pool, hσ, hpp]
      obtain ⟨pre', post', E', F', hTp, hpre, hpost, hE, hF⟩ :=
        list_map_eq_append_pair (Formula.subst σ) hmap
      have hprelen : pre'.length = pre.length := by rw [← hpre, List.length_map]
      have hlen_eq : (pre' ++ [Formula.or E' F'] ++ post').length =
          (pre ++ [Formula.or E F] ++ post).length := by
        simp [hprelen, ← hpost]
      let T' : Cirquent Gen Elem :=
        ⟨pre' ++ [Formula.or E' F'] ++ post', _, by
          intro g hg i hi
          rw [hlen_eq, ← hcp]
          exact Cirquent.groups_subset _ g hg i hi⟩
      have hOT : OrIntroStep T T' := by
        rw [orIntroStep_iff]
        refine ⟨pre', post', E', F', ?_, rfl, hTp, ?_⟩
        · simpa [T', hprelen] using hgrp
        · have hTg := congrArg Cirquent.groups hσ
          simp only [Cirquent.subst_groups] at hTg
          simpa [T', hpg, hprelen] using hTg
      refine ⟨T', ((lemma_3.2.2.1 T T' hOT).1).mpr hbin, ?_, ?_⟩
      · rw [Cirquent.isTautology_iff] at htaut ⊢
        exact fun M ↦ (isTrue_orIntro_iff M hOT).mpr (htaut M)
      · rw [Cirquent.isInstance_iff]
        refine ⟨σ, Cirquent.ext ?_ (by simp [T'])⟩
        simp [T', hcp, hpre, hpost, hE, hF]
  | and_intro hstep _ ih =>
      rcases ih with ⟨T, hbin, htaut, hinst⟩
      rw [Cirquent.isInstance_iff] at hinst
      rcases hinst with ⟨σ, hσ⟩
      rw [andIntroStep_iff] at hstep
      rcases hstep with ⟨pre, post, E, F, hgrp, hcp, hpp, hpg⟩
      have hmap : T.pool.map (Formula.subst σ) = pre ++ [E, F] ++ post := by
        rw [← Cirquent.subst_pool, hσ, hpp]
      obtain ⟨pre', post', E', F', hTp, hpre, hpost, hE, hF⟩ :=
        list_map_eq_append_pair (Formula.subst σ) hmap
      have hprelen : pre'.length = pre.length := by rw [← hpre, List.length_map]
      have hlen_eq : (pre' ++ [Formula.and E' F'] ++ post').length =
          (pre ++ [Formula.and E F] ++ post).length := by
        simp [hprelen, ← hpost]
      let T' : Cirquent Gen Elem :=
        ⟨pre' ++ [Formula.and E' F'] ++ post', _, by
          intro g hg i hi
          rw [hlen_eq, ← hcp]
          exact Cirquent.groups_subset _ g hg i hi⟩
      have hAT : AndIntroStep T T' := by
        rw [andIntroStep_iff]
        refine ⟨pre', post', E', F', ?_, rfl, hTp, ?_⟩
        · simpa [T', hprelen] using hgrp
        · have hTg := congrArg Cirquent.groups hσ
          simp only [Cirquent.subst_groups] at hTg
          simpa [T', hpg, hprelen] using hTg
      refine ⟨T', ((lemma_3.2.2.2.1 T T' hAT).1).mpr hbin, ?_, ?_⟩
      · rw [Cirquent.isTautology_iff] at htaut ⊢
        exact fun M ↦ (isTrue_andIntro_iff M hAT).mpr (htaut M)
      · rw [Cirquent.isInstance_iff]
        refine ⟨σ, Cirquent.ext ?_ (by simp [T'])⟩
        simp [T', hcp, hpre, hpost, hE, hF]

end CL6

end Papers.arxiv_1106_2272

end
