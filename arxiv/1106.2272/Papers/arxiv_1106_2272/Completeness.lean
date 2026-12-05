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

public import Papers.arxiv_1106_2272.BinaryTautology
public import Papers.arxiv_1106_2272.Soundness
public import Papers.arxiv_1106_2272.CountermodelGame
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Completeness of CL2 on CL6-Formulas and Theorem 10

This module proves completeness of **CL2** on **CL6**-formulas with respect to Computability Logic
semantics (`CoL.CoLValid`), and combines it with **Lemma 7** (`CL6.lemma_7`) and **Lemma 9**
(`CL2.lemma_9`) to establish **Theorem 10** (`main.tex:796-805`) of Wenyan Xu and Sanyang Liu,
*Soundness and completeness of the cirquent calculus system CL6 for computability logic*
(`arXiv:1106.2272`): a **CL6**-formula is provable in **CL6** if and only if it is valid in
Computability Logic.

## Main results

- `Papers.arxiv_1106_2272.CL2.cl2_complete_on_cl6`: every **CoL**-valid **CL6**-formula is
  provable in **CL2**.
- `Papers.arxiv_1106_2272.CL2.cl2_sound_and_complete_cl6`: soundness and completeness of **CL2**
  on **CL6**-formulas with respect to Computability Logic semantics.
- `Papers.arxiv_1106_2272.CL6.theorem_10`: **Theorem 10** (`main.tex:796-805`) — a
  **CL6**-formula is provable in **CL6** if and only if it is valid in Computability Logic.
- `Papers.arxiv_1106_2272.CL6.theorem_10_uniform`: equivalence of **CL6**-provability and
  uniform validity in Computability Logic.
-/

public section

namespace Papers.arxiv_1106_2272

namespace CoL

universe u v

/-! ### Address-targeted leaf replacement and Rule (c) chains -/

private def replaceAtAddr {Gen : Type u} {Elem : Type v} :
    Move → Bool → Elem → Formula Gen Elem → Formula Gen Elem
  | [], b, q, .genLit _ _ => .elemLit b q
  | false :: rest, b, q, .and A B => .and (replaceAtAddr rest b q A) B
  | true :: rest, b, q, .and A B => .and A (replaceAtAddr rest b q B)
  | false :: rest, b, q, .or A B => .or (replaceAtAddr rest b q A) B
  | true :: rest, b, q, .or A B => .or A (replaceAtAddr rest b q B)
  | _, _, _, F => F

/-- `IsReplacedFormula assign pref F G` tracks that `G` is obtained from `F` (located at tree
prefix `pref`) by replacing each general literal leaf at `pref ++ w` with
`assign (pref ++ w) = some q` by `.elemLit b q`, while leaving unassigned leaves intact. -/
private def IsReplacedFormula {Gen : Type u} {Elem : Type v}
    (assign : Move → Option Elem) (pref : Move) :
    Formula Gen Elem → Formula Gen Elem → Prop
  | .top, .top => True
  | .bot, .bot => True
  | .elemLit b p, .elemLit b' p' => b = b' ∧ p = p'
  | .genLit b P, G =>
      (assign pref = none ∧ G = .genLit b P) ∨
      (∃ q, assign pref = some q ∧ G = .elemLit b q)
  | .and A₁ B₁, .and A₂ B₂ =>
      IsReplacedFormula assign (pref ++ [false]) A₁ A₂ ∧
      IsReplacedFormula assign (pref ++ [true]) B₁ B₂
  | .or A₁ B₁, .or A₂ B₂ =>
      IsReplacedFormula assign (pref ++ [false]) A₁ A₂ ∧
      IsReplacedFormula assign (pref ++ [true]) B₁ B₂
  | _, _ => False

private theorem isReplacedFormula_self {Gen : Type u} {Elem : Type v} (pref : Move)
    (F : Formula Gen Elem) :
    IsReplacedFormula (fun _ ↦ none) pref F F := by
  induction F generalizing pref with
  | top | bot => trivial
  | elemLit _ _ => exact ⟨rfl, rfl⟩
  | genLit _ _ => exact Or.inl ⟨rfl, rfl⟩
  | and A B ihA ihB => exact ⟨ihA _, ihB _⟩
  | or A B ihA ihB => exact ⟨ihA _, ihB _⟩

private theorem isReplacedFormula_congr {Gen : Type u} {Elem : Type v}
    {assign₁ assign₂ : Move → Option Elem} {pref : Move} {F G : Formula Gen Elem}
    (hcongr : ∀ x, pref <+: x → assign₁ x = assign₂ x)
    (h : IsReplacedFormula assign₁ pref F G) :
    IsReplacedFormula assign₂ pref F G := by
  induction F generalizing pref G with
  | top => cases G with | top => trivial | _ => exact False.elim h
  | bot => cases G with | bot => trivial | _ => exact False.elim h
  | elemLit b p => cases G with | elemLit _ _ => exact h | _ => exact False.elim h
  | genLit b P =>
      simp only [IsReplacedFormula] at h ⊢
      rw [← hcongr pref (List.prefix_refl pref)]
      exact h
  | and A₁ B₁ ihA ihB =>
      cases G with
      | and A₂ B₂ =>
          exact ⟨ihA (fun x hx ↦ hcongr x ((List.prefix_append pref [false]).trans hx)) h.1,
            ihB (fun x hx ↦ hcongr x ((List.prefix_append pref [true]).trans hx)) h.2⟩
      | top | bot | elemLit _ _ | genLit _ _ | or _ _ => exact False.elim h
  | or A₁ B₁ ihA ihB =>
      cases G with
      | or A₂ B₂ =>
          exact ⟨ihA (fun x hx ↦ hcongr x ((List.prefix_append pref [false]).trans hx)) h.1,
            ihB (fun x hx ↦ hcongr x ((List.prefix_append pref [true]).trans hx)) h.2⟩
      | top | bot | elemLit _ _ | genLit _ _ | and _ _ => exact False.elim h

private theorem not_prefix_append_flip (pref : Move) (b : Bool) (w : Move) :
    ¬ (pref ++ [!b] <+: pref ++ (b :: w)) := by
  rintro ⟨t, ht⟩
  rw [List.append_assoc] at ht
  have h1 := List.append_cancel_left ht
  simp only [List.cons_append] at h1
  injection h1 with hneq _
  cases b <;> cases hneq

private theorem isReplacedFormula_replaceAtAddr {Gen : Type u} {Elem : Type v}
    {assign : Move → Option Elem} {pref : Move} {F G : Formula Gen Elem}
    (hrep : IsReplacedFormula assign pref F G) {w : Move} {b : Bool} {P : Gen}
    (hw : (w, b, P) ∈ genLeaves F) (hnone : assign (pref ++ w) = none) (q : Elem) :
    CL2.ReplaceOneSurfaceGenLit b P q G.toCL2 (replaceAtAddr w b q G).toCL2 ∧
    IsReplacedFormula (fun x ↦ if x = pref ++ w then some q else assign x)
      pref F (replaceAtAddr w b q G) := by
  induction F generalizing pref G w with
  | top | bot | elemLit _ _ => simp at hw
  | genLit b' P' =>
      simp only [genLeaves_genLit, List.mem_singleton, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, rfl, rfl⟩
      simp only [List.append_nil] at hnone ⊢
      simp only [IsReplacedFormula] at hrep
      rcases hrep with ⟨_, rfl⟩ | ⟨q₀, hsome, _⟩
      · refine ⟨?_, ?_⟩
        · simp only [replaceAtAddr, Formula.toCL2_genLit, Formula.toCL2_elemLit]
          exact CL2.ReplaceOneSurfaceGenLit.here
        · simp [replaceAtAddr, IsReplacedFormula]
      · rw [hnone] at hsome; cases hsome
  | and A₁ B₁ ihA ihB =>
      cases G with
      | top | bot | elemLit _ _ | genLit _ _ | or _ _ => exact False.elim hrep
      | and A₂ B₂ =>
          simp only [genLeaves_and, List.mem_append, List.mem_map] at hw
          rcases hw with ⟨⟨w', b', P'⟩, hw', heq⟩ | ⟨⟨w', b', P'⟩, hw', heq⟩
          · injection heq with hw_eq hr; injection hr with hb hP; subst hw_eq hb hP
            have hnone' : assign ((pref ++ [false]) ++ w') = none := by
              simpa [List.append_assoc] using hnone
            obtain ⟨hstep, hrepA⟩ := ihA hrep.1 hw' hnone'
            refine ⟨?_, ?_, ?_⟩
            · simp only [replaceAtAddr, Formula.toCL2_and]
              exact CL2.ReplaceOneSurfaceGenLit.and_left hstep
            · simpa [replaceAtAddr, List.append_assoc] using hrepA
            · refine isReplacedFormula_congr (fun x hx ↦ ?_) hrep.2
              have hne : x ≠ pref ++ (false :: w') := by
                rintro rfl
                exact not_prefix_append_flip pref false w' hx
              simp [hne]
          · injection heq with hw_eq hr; injection hr with hb hP; subst hw_eq hb hP
            have hnone' : assign ((pref ++ [true]) ++ w') = none := by
              simpa [List.append_assoc] using hnone
            obtain ⟨hstep, hrepB⟩ := ihB hrep.2 hw' hnone'
            refine ⟨?_, ?_, ?_⟩
            · simp only [replaceAtAddr, Formula.toCL2_and]
              exact CL2.ReplaceOneSurfaceGenLit.and_right hstep
            · refine isReplacedFormula_congr (fun x hx ↦ ?_) hrep.1
              have hne : x ≠ pref ++ (true :: w') := by
                rintro rfl
                exact not_prefix_append_flip pref true w' hx
              simp [hne]
            · simpa [replaceAtAddr, List.append_assoc] using hrepB
  | or A₁ B₁ ihA ihB =>
      cases G with
      | top | bot | elemLit _ _ | genLit _ _ | and _ _ => exact False.elim hrep
      | or A₂ B₂ =>
          simp only [genLeaves_or, List.mem_append, List.mem_map] at hw
          rcases hw with ⟨⟨w', b', P'⟩, hw', heq⟩ | ⟨⟨w', b', P'⟩, hw', heq⟩
          · injection heq with hw_eq hr; injection hr with hb hP; subst hw_eq hb hP
            have hnone' : assign ((pref ++ [false]) ++ w') = none := by
              simpa [List.append_assoc] using hnone
            obtain ⟨hstep, hrepA⟩ := ihA hrep.1 hw' hnone'
            refine ⟨?_, ?_, ?_⟩
            · simp only [replaceAtAddr, Formula.toCL2_or]
              exact CL2.ReplaceOneSurfaceGenLit.or_left hstep
            · simpa [replaceAtAddr, List.append_assoc] using hrepA
            · refine isReplacedFormula_congr (fun x hx ↦ ?_) hrep.2
              have hne : x ≠ pref ++ (false :: w') := by
                rintro rfl
                exact not_prefix_append_flip pref false w' hx
              simp [hne]
          · injection heq with hw_eq hr; injection hr with hb hP; subst hw_eq hb hP
            have hnone' : assign ((pref ++ [true]) ++ w') = none := by
              simpa [List.append_assoc] using hnone
            obtain ⟨hstep, hrepB⟩ := ihB hrep.2 hw' hnone'
            refine ⟨?_, ?_, ?_⟩
            · simp only [replaceAtAddr, Formula.toCL2_or]
              exact CL2.ReplaceOneSurfaceGenLit.or_right hstep
            · refine isReplacedFormula_congr (fun x hx ↦ ?_) hrep.1
              have hne : x ≠ pref ++ (true :: w') := by
                rintro rfl
                exact not_prefix_append_flip pref true w' hx
              simp [hne]
            · simpa [replaceAtAddr, List.append_assoc] using hrepB

private theorem isReplacedFormula_ruleCStep {Gen : Type u} {Elem : Type v} [DecidableEq Elem]
    {assign : Move → Option Elem} {F G : Formula Gen Elem}
    (hrep : IsReplacedFormula assign [] F G) {u w : Move} {P : Gen}
    (hu : (u, true, P) ∈ genLeaves F) (hw : (w, false, P) ∈ genLeaves F)
    (hu_none : assign u = none) (hw_none : assign w = none)
    {q : Elem} (hq : q ∉ G.elemAtoms) :
    let G' := replaceAtAddr w false q (replaceAtAddr u true q G)
    let assign' : Move → Option Elem := fun x ↦ if x = u ∨ x = w then some q else assign x
    CL2.RuleCStep P q G.toCL2 G'.toCL2 ∧ IsReplacedFormula assign' [] F G' := by
  have huw : u ≠ w := by
    rintro rfl
    have h := genLeaves_eq_of_same_addr hu hw
    cases h.1
  obtain ⟨hstep1, hrep1⟩ :=
    isReplacedFormula_replaceAtAddr hrep hu (by simpa using hu_none) q
  have hw_none1 : (fun x ↦ if x = [] ++ u then some q else assign x) ([] ++ w) = none := by
    simp [Ne.symm huw, hw_none]
  obtain ⟨hstep2, hrep2⟩ := isReplacedFormula_replaceAtAddr hrep1 hw hw_none1 q
  refine ⟨?_, ?_⟩
  · rw [CL2.ruleCStep_iff]
    refine ⟨?_, (replaceAtAddr u true q G).toCL2, hstep1, hstep2⟩
    rw [CL2.elemOccurs_iff_mem_elemAtoms, CL2Formula.elemAtoms_toCL2]
    exact hq
  · refine isReplacedFormula_congr (fun x _ ↦ ?_) hrep2
    simp only [List.nil_append]
    by_cases hxu : x = u <;> by_cases hxw : x = w <;> simp [hxu, hxw]

/-! ### Matching extraction on legal runs against `advEnv` -/

/-- Positive leaf `u` and negative leaf `w` of the same general atom `P` are matched by machine `M`
on valuation `e` against `advEnv F M e` iff `M` copies the environment's initial challenge from `u`
to `w` and copies the environment's response from `w` back to `u`. -/
private def Matched {Gen : Type u} {Elem : Type v} (F : Formula Gen Elem) (M : HPM) (e : ℕ)
    (u w : Move) (P : Gen) : Prop :=
  let r := M.playRun e (advEnv F M e)
  (u, true, P) ∈ genLeaves F ∧ (w, false, P) ∈ genLeaves F ∧
  ∃ x y,
    (r.filterAddr u).nth 0 = some (.env, x) ∧
    (r.filterAddr u).nth 1 = some (.machine, y) ∧
    (r.filterAddr w).nth 0 = some (.machine, x) ∧
    (r.filterAddr w).nth 1 = some (.env, y)

private theorem posLeaf_nth0_unique {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {M : HPM} {e : ℕ} {I : ConstInterp Gen Elem} (hI : ∀ P, ∃ f, I.gen P = matchGame f)
    (hleg : (evalGame I F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    {u₁ u₂ : Move} {P₁ P₂ : Gen} {x : Move}
    (hu₁ : (u₁, true, P₁) ∈ genLeaves F) (hu₂ : (u₂, true, P₂) ∈ genLeaves F)
    (h1 : ((M.playRun e (advEnv F M e)).filterAddr u₁).nth 0 = some (.env, x))
    (h2 : ((M.playRun e (advEnv F M e)).filterAddr u₂).nth 0 = some (.env, x)) :
    u₁ = u₂ := by
  have hm₁ : (u₁, true, P₁) ∈ posLeaves F := (mem_posLeaves_iff F _).mpr ⟨hu₁, rfl⟩
  have hm₂ : (u₂, true, P₂) ∈ posLeaves F := (mem_posLeaves_iff F _).mpr ⟨hu₂, rfl⟩
  rcases List.mem_iff_getElem.mp hm₁ with ⟨i₁, hi₁, hget₁⟩
  rcases List.mem_iff_getElem.mp hm₂ with ⟨i₂, hi₂, hget₂⟩
  have hpos₁ := (advEnv_legal_pos_leaf hI hleg hi₁).1
  have hpos₂ := (advEnv_legal_pos_leaf hI hleg hi₂).1
  have hu₁_eq : (posLeaves F)[i₁].1 = u₁ := by rw [hget₁]
  have hu₂_eq : (posLeaves F)[i₂].1 = u₂ := by rw [hget₂]
  rw [hu₁_eq] at hpos₁; rw [hu₂_eq] at hpos₂
  rw [h1] at hpos₁; rw [h2] at hpos₂
  have hx₁ : x = initMove i₁ := (Prod.mk.inj (Option.some.inj hpos₁)).2
  have hx₂ : x = initMove i₂ := (Prod.mk.inj (Option.some.inj hpos₂)).2
  have hi_eq : i₁ = i₂ := initMove_injective (hx₁.symm.trans hx₂)
  subst hi_eq
  rw [← hu₁_eq, ← hu₂_eq]

private theorem matched_unique_left {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {M : HPM} {e : ℕ} {I : ConstInterp Gen Elem} (hI : ∀ P, ∃ f, I.gen P = matchGame f)
    (hleg : (evalGame I F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    {u₁ u₂ w : Move} {P₁ P₂ : Gen}
    (hm₁ : Matched F M e u₁ w P₁) (hm₂ : Matched F M e u₂ w P₂) :
    u₁ = u₂ := by
  rcases hm₁ with ⟨hu₁, _, x₁, _, hu₁0, _, hw₁0, _⟩
  rcases hm₂ with ⟨hu₂, _, x₂, _, hu₂0, _, hw₂0, _⟩
  rw [hw₁0] at hw₂0
  have hx : x₁ = x₂ := (Prod.mk.inj (Option.some.inj hw₂0)).2
  subst hx
  exact posLeaf_nth0_unique hI hleg hu₁ hu₂ hu₁0 hu₂0

private theorem matched_unique_right {Gen : Type u} {Elem : Type v} {F : Formula Gen Elem}
    {M : HPM} {e : ℕ} {I : ConstInterp Gen Elem} (hI : ∀ P, ∃ f, I.gen P = matchGame f)
    (hleg : (evalGame I F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    {u w₁ w₂ : Move} {P₁ P₂ : Gen}
    (hm₁ : Matched F M e u w₁ P₁) (hm₂ : Matched F M e u w₂ P₂) :
    w₁ = w₂ := by
  rcases hm₁ with ⟨_, hw₁, x₁, y₁, _, hu₁1, hw₁0, hw₁1⟩
  rcases hm₂ with ⟨_, hw₂, x₂, y₂, _, hu₂1, hw₂0, hw₂1⟩
  rw [hu₁1] at hu₂1
  have hy : y₁ = y₂ := (Prod.mk.inj (Option.some.inj hu₂1)).2
  subst hy
  rcases advEnv_legal_neg_leaf hI hleg hw₁ with hnone | ⟨_, t₁, _, henv₁, _, hresp₁⟩
  · rw [hw₁0] at hnone; cases hnone
  rcases advEnv_legal_neg_leaf hI hleg hw₂ with hnone | ⟨_, t₂, _, henv₂, _, hresp₂⟩
  · rw [hw₂0] at hnone; cases hnone
  rw [hw₁1] at hresp₁; rw [hw₂1] at hresp₂
  have hy₁ : y₁ = respMove t₁ := (Prod.mk.inj (Option.some.inj hresp₁)).2
  have hy₂ : y₁ = respMove t₂ := (Prod.mk.inj (Option.some.inj hresp₂)).2
  have ht : t₁ = t₂ := respMove_injective (hy₁.symm.trans hy₂)
  subst ht
  rw [henv₁] at henv₂
  exact List.append_cancel_right (Option.some.inj henv₂)

private theorem exists_replaced_for_matched {Gen : Type u} {Elem : Type v} [Infinite Elem]
    (F : Formula Gen Elem) (M : HPM) (e : ℕ)
    {I₀ : ConstInterp Gen Elem} (hI₀ : ∀ P, ∃ f, I₀.gen P = matchGame f)
    (hleg₀ : (evalGame I₀ F.toCL2).IsLegalRun (M.playRun e (advEnv F M e)))
    (L : List (Move × Bool × Gen)) (hLsub : ∀ x ∈ L, x ∈ posLeaves F)
    (hLnodup : (L.map Prod.fst).Nodup) :
    ∃ (G : Formula Gen Elem) (assign : Move → Option Elem),
      (CL2.Provable G.toCL2 → CL2.Provable F.toCL2) ∧
      IsReplacedFormula assign [] F G ∧
      (∀ x, (assign x).isSome →
        ∃ u w P, (u, true, P) ∈ L ∧ Matched F M e u w P ∧ (x = u ∨ x = w)) ∧
      (∀ u w P, (u, true, P) ∈ L → Matched F M e u w P →
        ∃ q, assign u = some q ∧ assign w = some q) := by
  classical
  induction L with
  | nil =>
      refine ⟨F, fun _ ↦ none, id, isReplacedFormula_self [] F, ?_, ?_⟩
      · intro x hx; simp at hx
      · intro _ _ _ h; cases h
  | cons hd rest ih =>
      rcases hd with ⟨u, b, P⟩
      have hhd_mem : (u, b, P) ∈ posLeaves F := hLsub _ List.mem_cons_self
      have hhd_gen : (u, b, P) ∈ genLeaves F := (mem_posLeaves_iff F _).mp hhd_mem |>.1
      have hb : b = true := (mem_posLeaves_iff F _).mp hhd_mem |>.2
      subst hb
      rw [List.map_cons, List.nodup_cons] at hLnodup
      obtain ⟨hu_not_rest, hrest_nodup⟩ := hLnodup
      obtain ⟨G₀, assign₀, hprov₀, hrep₀, hdom₀, hcov₀⟩ :=
        ih (fun x hx ↦ hLsub x (List.mem_cons_of_mem _ hx)) hrest_nodup
      by_cases hex : ∃ w, Matched F M e u w P
      · obtain ⟨w, hmatch⟩ := hex
        have hu_none : assign₀ u = none := by
          cases hu0 : assign₀ u with
          | none => rfl
          | some q₀ =>
              obtain ⟨u', w', P', hmem', hmatch', hcase⟩ := hdom₀ u (by simp [hu0])
              rcases hcase with rfl | rfl
              · exact False.elim (hu_not_rest (List.mem_map.mpr ⟨(u, true, P'), hmem', rfl⟩))
              · have := genLeaves_eq_of_same_addr hhd_gen hmatch'.2.1; cases this.1
        have hw_none : assign₀ w = none := by
          cases hw0 : assign₀ w with
          | none => rfl
          | some q₀ =>
              obtain ⟨u', w', P', hmem', hmatch', hcase⟩ := hdom₀ w (by simp [hw0])
              rcases hcase with rfl | rfl
              · have := genLeaves_eq_of_same_addr hmatch.2.1 hmatch'.1; cases this.1
              · have heq := matched_unique_left hI₀ hleg₀ hmatch hmatch'
                subst heq
                exact False.elim (hu_not_rest (List.mem_map.mpr ⟨(u, true, P'), hmem', rfl⟩))
        obtain ⟨q, hq_not⟩ := Infinite.exists_notMem_finset G₀.elemAtoms
        obtain ⟨hstep, hrep₁⟩ :=
          isReplacedFormula_ruleCStep hrep₀ hmatch.1 hmatch.2.1 hu_none hw_none hq_not
        refine ⟨replaceAtAddr w false q (replaceAtAddr u true q G₀),
          fun x ↦ if x = u ∨ x = w then some q else assign₀ x,
          fun h ↦ hprov₀ (CL2.Provable.rule_c hstep h), hrep₁, ?_, ?_⟩
        · intro x hx
          by_cases hxw : x = u ∨ x = w
          · exact ⟨u, w, P, List.mem_cons_self, hmatch, hxw⟩
          · simp only [hxw, ↓reduceIte] at hx
            obtain ⟨u', w', P', hmem', hmatch', hcase⟩ := hdom₀ x hx
            exact ⟨u', w', P', List.mem_cons_of_mem _ hmem', hmatch', hcase⟩
        · intro u' w' P' hmem' hmatch'
          rcases List.mem_cons.mp hmem' with heq | hmem_rest
          · injection heq with hu' hr; injection hr with _ hP'; subst hu' hP'
            have hw' := matched_unique_right hI₀ hleg₀ hmatch hmatch'
            subst hw'
            exact ⟨q, by simp, by simp⟩
          · obtain ⟨q', hq'u, hq'w⟩ := hcov₀ u' w' P' hmem_rest hmatch'
            have hu'u : u' ≠ u := by
              rintro rfl
              exact hu_not_rest (List.mem_map.mpr ⟨(u', true, P'), hmem_rest, rfl⟩)
            have hu'w : u' ≠ w := by
              rintro rfl
              have := genLeaves_eq_of_same_addr hmatch'.1 hmatch.2.1; cases this.1
            have hw'u : w' ≠ u := by
              rintro rfl
              have := genLeaves_eq_of_same_addr hmatch'.2.1 hmatch.1; cases this.1
            have hw'w : w' ≠ w := by
              rintro rfl
              exact hu'u (matched_unique_left hI₀ hleg₀ hmatch' hmatch)
            exact ⟨q', by simp [hu'u, hu'w, hq'u], by simp [hw'u, hw'w, hq'w]⟩
      · refine ⟨G₀, assign₀, hprov₀, hrep₀, ?_, ?_⟩
        · intro x hx
          obtain ⟨u', w', P', hmem', hmatch', hcase⟩ := hdom₀ x hx
          exact ⟨u', w', P', List.mem_cons_of_mem _ hmem', hmatch', hcase⟩
        · intro u' w' P' hmem' hmatch'
          rcases List.mem_cons.mp hmem' with heq | hmem_rest
          · injection heq with hu' hr; injection hr with _ hP'; subst hu' hP'
            exact False.elim (hex ⟨w', hmatch'⟩)
          · exact hcov₀ u' w' P' hmem_rest hmatch'

/-! ### Defeating constant interpretation for a single `(M, e)` -/

private theorem matchGame_neg_winner_eq_machine_iff (h : Move → Move → Bool) {r : Run}
    (hleg : (matchGame h).neg.IsLegalRun r) :
    ((r.nth 0 = none) → (matchGame h).neg.winner r = .env) ∧
    (∀ x y, r.nth 0 = some (.machine, x) → r.nth 1 = some (.env, y) →
      ((matchGame h).neg.winner r = .machine ↔ h x y = false)) := by
  have hleg_neg : (matchGame h).IsLegalRun r.neg := (StaticGame.neg_isLegalRun_iff _ r).mp hleg
  constructor
  · intro h0
    rw [StaticGame.neg_winner]
    have h0' : r.neg.nth 0 = none := by simp [Run.neg_nth, h0]
    rw [matchGame_winner_of_none h hleg_neg h0', Player.neg_machine]
  · intro x y h0 h1
    rw [StaticGame.neg_winner]
    have h0' : r.neg.nth 0 = some (.env, x) := by
      simp [Run.neg_nth, h0, LabMove.neg_fst, LabMove.neg_snd, Prod.ext_iff]
    have h1' : r.neg.nth 1 = some (.machine, y) := by
      simp [Run.neg_nth, h1, LabMove.neg_fst, LabMove.neg_snd, Prod.ext_iff]
    rw [matchGame_winner_of_two h hleg_neg h0' h1']
    cases h x y <;> simp

private theorem evalGame_winner_iff_elementarization {Gen : Type u} {Elem : Type v}
    (F : Formula Gen Elem) (M : HPM) (e : ℕ)
    (I : ConstInterp Gen Elem)
    (M₀ : Model Gen Elem) (hIelem : I.elem = M₀.elem)
    (assign : Move → Option Elem)
    (hpos_ok : ∀ u P, (u, true, P) ∈ genLeaves F →
      ((assign u = none →
          (I.gen P).winner ((M.playRun e (advEnv F M e)).filterAddr u) ≠ .machine) ∧
       (∀ q, assign u = some q →
          ((I.gen P).winner ((M.playRun e (advEnv F M e)).filterAddr u) = .machine ↔
            M₀.elem q = true))))
    (hneg_ok : ∀ w P, (w, false, P) ∈ genLeaves F →
      ((assign w = none →
          (I.gen P).neg.winner ((M.playRun e (advEnv F M e)).filterAddr w) ≠ .machine) ∧
       (∀ q, assign w = some q →
          ((I.gen P).neg.winner ((M.playRun e (advEnv F M e)).filterAddr w) = .machine ↔
            M₀.elem q = false)))) :
    ∀ (A B : Formula Gen Elem) (pref : Move),
      (∀ w b P, (w, b, P) ∈ genLeaves A → (pref ++ w, b, P) ∈ genLeaves F) →
      IsReplacedFormula assign pref A B →
      (evalGame I A.toCL2).IsLegalRun ((M.playRun e (advEnv F M e)).filterAddr pref) →
      ((evalGame I A.toCL2).winner ((M.playRun e (advEnv F M e)).filterAddr pref) = .machine ↔
        B.toCL2.elementarization.eval M₀ = true) := by
  intro A
  induction A with
  | top =>
      intro B pref _ hrep hleg
      cases B with
      | top =>
          simp only [Formula.toCL2_top, evalGame_top] at hleg ⊢
          simp [StaticGame.top_winner_of_isLegalRun hleg]
      | _ => exact False.elim hrep
  | bot =>
      intro B pref _ hrep hleg
      cases B with
      | bot =>
          simp only [Formula.toCL2_bot, evalGame_bot] at hleg ⊢
          rw [StaticGame.bot_winner_of_isLegalRun hleg]
          simp
      | _ => exact False.elim hrep
  | elemLit b p =>
      intro B pref _ hrep hleg
      cases B with
      | elemLit b' p' =>
          rcases hrep with ⟨rfl, rfl⟩
          simp only [Formula.toCL2_elemLit, evalGame_elemLit, hIelem,
            CL2Formula.elementarization_elemLit] at hleg ⊢
          cases b with
          | false =>
              cases hp : M₀.elem p with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, hp, Bool.not_false,
                    Formula.eval_elemLit_false] at hleg ⊢
                  simp [StaticGame.top_winner_of_isLegalRun hleg]
              | true =>
                  simp only [Bool.false_eq_true, ↓reduceIte, hp, Bool.not_true,
                    Formula.eval_elemLit_false] at hleg ⊢
                  simp [StaticGame.bot_winner_of_isLegalRun hleg]
          | true =>
              cases hp : M₀.elem p with
              | false =>
                  simp only [↓reduceIte, hp, Formula.eval_elemLit_true] at hleg ⊢
                  simp [StaticGame.bot_winner_of_isLegalRun hleg]
              | true =>
                  simp only [↓reduceIte, hp, Formula.eval_elemLit_true] at hleg ⊢
                  simp [StaticGame.top_winner_of_isLegalRun hleg]
      | top | bot | genLit _ _ | and _ _ | or _ _ => exact False.elim hrep
  | genLit b P =>
      intro B pref hsub hrep _
      have hleaf : (pref, b, P) ∈ genLeaves F := by
        simpa using hsub [] b P (by simp)
      simp only [IsReplacedFormula] at hrep
      cases b with
      | true =>
          rcases hrep with ⟨hnone, rfl⟩ | ⟨q, hsome, rfl⟩
          · simp only [Formula.toCL2_genLit, evalGame_genLit_true,
              CL2Formula.elementarization_genLit, Formula.eval_bot, Bool.false_eq_true, iff_false]
            exact (hpos_ok pref P hleaf).1 hnone
          · simp only [Formula.toCL2_genLit, evalGame_genLit_true, Formula.toCL2_elemLit,
              CL2Formula.elementarization_elemLit, Formula.eval_elemLit_true]
            exact (hpos_ok pref P hleaf).2 q hsome
      | false =>
          rcases hrep with ⟨hnone, rfl⟩ | ⟨q, hsome, rfl⟩
          · simp only [Formula.toCL2_genLit, evalGame_genLit_false,
              CL2Formula.elementarization_genLit, Formula.eval_bot, Bool.false_eq_true, iff_false]
            exact (hneg_ok pref P hleaf).1 hnone
          · simp only [Formula.toCL2_genLit, evalGame_genLit_false, Formula.toCL2_elemLit,
              CL2Formula.elementarization_elemLit, Formula.eval_elemLit_false, Bool.not_eq_true']
            exact (hneg_ok pref P hleaf).2 q hsome
  | and A₁ A₂ ih₁ ih₂ =>
      intro B pref hsub hrep hleg
      cases B with
      | and B₁ B₂ =>
          rw [Formula.toCL2_and, evalGame_and] at hleg ⊢
          rw [StaticGame.parAnd_winner_of_isLegalRun _ _ hleg]
          have ⟨hleg₁, hleg₂⟩ := StaticGame.parAnd_isLegalRun_components _ _ hleg
          simp only [← run_filterAddr_append_singleton] at hleg₁ hleg₂ ⊢
          have hsub₁ : ∀ w b P, (w, b, P) ∈ genLeaves A₁ →
              ((pref ++ [false]) ++ w, b, P) ∈ genLeaves F := by
            intro w b P hw
            have hm : (false :: w, b, P) ∈ genLeaves (A₁.and A₂) := by
              rw [genLeaves_and, List.mem_append]
              exact Or.inl (List.mem_map.mpr ⟨(w, b, P), hw, rfl⟩)
            simpa [List.append_assoc] using hsub (false :: w) b P hm
          have hsub₂ : ∀ w b P, (w, b, P) ∈ genLeaves A₂ →
              ((pref ++ [true]) ++ w, b, P) ∈ genLeaves F := by
            intro w b P hw
            have hm : (true :: w, b, P) ∈ genLeaves (A₁.and A₂) := by
              rw [genLeaves_and, List.mem_append]
              exact Or.inr (List.mem_map.mpr ⟨(w, b, P), hw, rfl⟩)
            simpa [List.append_assoc] using hsub (true :: w) b P hm
          rw [ih₁ B₁ (pref ++ [false]) hsub₁ hrep.1 hleg₁,
            ih₂ B₂ (pref ++ [true]) hsub₂ hrep.2 hleg₂]
          simp
      | top | bot | elemLit _ _ | genLit _ _ | or _ _ => exact False.elim hrep
  | or A₁ A₂ ih₁ ih₂ =>
      intro B pref hsub hrep hleg
      cases B with
      | or B₁ B₂ =>
          rw [Formula.toCL2_or, evalGame_or] at hleg ⊢
          rw [StaticGame.parOr_winner_of_isLegalRun _ _ hleg]
          have ⟨hleg₁, hleg₂⟩ := StaticGame.parOr_isLegalRun_components _ _ hleg
          simp only [← run_filterAddr_append_singleton] at hleg₁ hleg₂ ⊢
          have hsub₁ : ∀ w b P, (w, b, P) ∈ genLeaves A₁ →
              ((pref ++ [false]) ++ w, b, P) ∈ genLeaves F := by
            intro w b P hw
            have hm : (false :: w, b, P) ∈ genLeaves (A₁.or A₂) := by
              rw [genLeaves_or, List.mem_append]
              exact Or.inl (List.mem_map.mpr ⟨(w, b, P), hw, rfl⟩)
            simpa [List.append_assoc] using hsub (false :: w) b P hm
          have hsub₂ : ∀ w b P, (w, b, P) ∈ genLeaves A₂ →
              ((pref ++ [true]) ++ w, b, P) ∈ genLeaves F := by
            intro w b P hw
            have hm : (true :: w, b, P) ∈ genLeaves (A₁.or A₂) := by
              rw [genLeaves_or, List.mem_append]
              exact Or.inr (List.mem_map.mpr ⟨(w, b, P), hw, rfl⟩)
            simpa [List.append_assoc] using hsub (true :: w) b P hm
          rw [ih₁ B₁ (pref ++ [false]) hsub₁ hrep.1 hleg₁,
            ih₂ B₂ (pref ++ [true]) hsub₂ hrep.2 hleg₂]
          simp
      | top | bot | elemLit _ _ | genLit _ _ | and _ _ => exact False.elim hrep

private theorem exists_defeating_constInterp {Gen : Type u} {Elem : Type v} [Infinite Elem]
    (F : Formula Gen Elem) (M : HPM) (e : ℕ) (hnot : ¬ CL2.Provable F.toCL2) :
    ∃ I : ConstInterp Gen Elem, ¬ M.WinsConst e (evalGame I F.toCL2) := by
  classical
  set r := M.playRun e (advEnv F M e)
  let I₀ : ConstInterp Gen Elem := ⟨fun _ ↦ matchGame (fun _ _ ↦ false), fun _ ↦ false⟩
  have hI₀ : ∀ P : Gen, ∃ f, I₀.gen P = matchGame f := fun _ ↦ ⟨fun _ _ ↦ false, rfl⟩
  by_cases hleg₀ : (evalGame I₀ F.toCL2).IsLegalRun r
  · have hnd : ((posLeaves F).map Prod.fst).Nodup := posLeaves_map_fst_nodup F
    obtain ⟨G, assign, hGprov, hrep, hdom, hcov⟩ :=
      exists_replaced_for_matched F M e hI₀ hleg₀ (posLeaves F) (fun _ h ↦ h) hnd
    have hGnot : ¬ CL2.Provable G.toCL2 := fun h ↦ hnot (hGprov h)
    have hnot_stable : ¬ G.toCL2.Stable := by
      intro hst
      exact hGnot (CL2.Provable.rule_a hst
        (fun H hstep ↦ False.elim (CL2.not_surfaceChandStep_toCL2 G H hstep)))
    rw [CL2Formula.stable_iff] at hnot_stable
    push Not at hnot_stable
    obtain ⟨M₀, hM₀_ne⟩ := hnot_stable
    have hM₀ : G.toCL2.elementarization.eval M₀ = false := by
      cases h : G.toCL2.elementarization.eval M₀ with
      | false => rfl
      | true => exact False.elim (hM₀_ne h)
    let hfun : Gen → Move → Move → Bool := fun P x y ↦
      if h1 : ∃ u w q, Matched F M e u w P ∧ assign u = some q ∧
          (r.filterAddr u).nth 0 = some (.env, x) ∧ (r.filterAddr u).nth 1 = some (.machine, y) then
        M₀.elem h1.choose_spec.choose_spec.choose
      else if ∃ w, (w, false, P) ∈ genLeaves F ∧ assign w = none ∧
          (r.filterAddr w).nth 0 = some (.machine, x) ∧ (r.filterAddr w).nth 1 = some (.env, y) then
        true
      else
        false
    let I : ConstInterp Gen Elem := ⟨fun P ↦ matchGame (hfun P), M₀.elem⟩
    have hI : ∀ P : Gen, ∃ f, I.gen P = matchGame f := fun P ↦ ⟨hfun P, rfl⟩
    have hleg : (evalGame I F.toCL2).IsLegalRun r :=
      (evalGame_matchGame_isLegalRun_indep F I₀ I hI₀ hI r).mp hleg₀
    have hbranch1_eq : ∀ {P x y u w q},
        Matched F M e u w P → assign u = some q →
        (r.filterAddr u).nth 0 = some (.env, x) → (r.filterAddr u).nth 1 = some (.machine, y) →
        hfun P x y = M₀.elem q := by
      intro P x y u w q hm hq hu0 hu1
      have hex : ∃ u' w' q', Matched F M e u' w' P ∧ assign u' = some q' ∧
          (r.filterAddr u').nth 0 = some (.env, x) ∧
          (r.filterAddr u').nth 1 = some (.machine, y) := ⟨u, w, q, hm, hq, hu0, hu1⟩
      simp only [hfun, hex, ↓reduceDIte]
      have hspec := hex.choose_spec.choose_spec.choose_spec
      have hu_eq : hex.choose = u :=
        posLeaf_nth0_unique hI₀ hleg₀ hspec.1.1 hm.1 hspec.2.2.1 hu0
      have hq_eq : assign u = some hex.choose_spec.choose_spec.choose := by
        rw [← hu_eq]; exact hspec.2.1
      rw [hq] at hq_eq
      injection hq_eq with hqeq
      rw [← hqeq]
    have hpos_ok : ∀ u P, (u, true, P) ∈ genLeaves F →
        ((assign u = none → (I.gen P).winner (r.filterAddr u) ≠ .machine) ∧
         (∀ q, assign u = some q →
            ((I.gen P).winner (r.filterAddr u) = .machine ↔ M₀.elem q = true))) := by
      intro u P hu
      have hleg_u : (matchGame (hfun P)).IsLegalRun (r.filterAddr u) := by
        simpa [I] using evalGame_isLegalRun_at_leaf I hleg hu
      have hu_pos : (u, true, P) ∈ posLeaves F := (mem_posLeaves_iff F _).mpr ⟨hu, rfl⟩
      rcases List.mem_iff_getElem.mp hu_pos with ⟨i, hi, hget⟩
      have hpos := advEnv_legal_pos_leaf hI hleg hi
      dsimp only at hpos
      have hu_eq : (posLeaves F)[i].1 = u := by rw [hget]
      rw [hu_eq] at hpos
      constructor
      · intro hnone
        rcases hpos.2 with h1none | ⟨y, h1some⟩
        · rw [show I.gen P = matchGame (hfun P) from rfl,
            matchGame_winner_of_one (hfun P) hleg_u hpos.1 h1none]
          simp
        · rw [show I.gen P = matchGame (hfun P) from rfl,
            matchGame_winner_of_two (hfun P) hleg_u hpos.1 h1some]
          have hnot1 : ¬ ∃ u' w' q', Matched F M e u' w' P ∧ assign u' = some q' ∧
              (r.filterAddr u').nth 0 = some (.env, initMove i) ∧
              (r.filterAddr u').nth 1 = some (.machine, y) := by
            rintro ⟨u', w', q', hm', hq', hu'0, _⟩
            have := posLeaf_nth0_unique hI₀ hleg₀ hm'.1 hu hu'0 hpos.1
            subst this; rw [hnone] at hq'; cases hq'
          have hnot2 : ¬ ∃ w', (w', false, P) ∈ genLeaves F ∧ assign w' = none ∧
              (r.filterAddr w').nth 0 = some (.machine, initMove i) ∧
              (r.filterAddr w').nth 1 = some (.env, y) := by
            rintro ⟨w', hw', _, hw'0, hw'1⟩
            have hm' : Matched F M e u w' P :=
              ⟨hu, hw', initMove i, y, hpos.1, h1some, hw'0, hw'1⟩
            obtain ⟨q', hqu, _⟩ := hcov u w' P hu_pos hm'
            rw [hnone] at hqu; cases hqu
          have hval_false : hfun P (initMove i) y = false := by
            dsimp only [hfun]; split_ifs; rfl
          simp [hval_false]
      · intro q hq
        obtain ⟨u', w', P', hmem', hm', hcase⟩ := hdom u (by simp [hq])
        have hEq : u = u' := by
          rcases hcase with rfl | rfl
          · rfl
          · have := genLeaves_eq_of_same_addr hu hm'.2.1; cases this.1
        subst hEq
        have hPeq : P = P' := (genLeaves_eq_of_same_addr hu hm'.1).2
        subst hPeq
        rcases hm' with ⟨_, hw', x, y, hu0, hu1, hw0, hw1⟩
        have hm'' : Matched F M e u w' P := ⟨hu, hw', x, y, hu0, hu1, hw0, hw1⟩
        rw [show I.gen P = matchGame (hfun P) from rfl,
          matchGame_winner_of_two (hfun P) hleg_u hu0 hu1,
          hbranch1_eq hm'' hq hu0 hu1]
        cases M₀.elem q <;> simp
    have hneg_ok : ∀ w P, (w, false, P) ∈ genLeaves F →
        ((assign w = none → (I.gen P).neg.winner (r.filterAddr w) ≠ .machine) ∧
         (∀ q, assign w = some q →
            ((I.gen P).neg.winner (r.filterAddr w) = .machine ↔ M₀.elem q = false))) := by
      intro w P hw
      have hleg_w : (matchGame (hfun P)).neg.IsLegalRun (r.filterAddr w) := by
        simpa [I] using evalGame_isLegalRun_at_leaf I hleg hw
      have hneg_win := matchGame_neg_winner_eq_machine_iff (hfun P) hleg_w
      constructor
      · intro hnone
        rcases advEnv_legal_neg_leaf hI hleg hw with h0none | ⟨x, t, _, _, hw0, hw1⟩
        · rw [show I.gen P = matchGame (hfun P) from rfl, hneg_win.1 h0none]; simp
        · rw [show I.gen P = matchGame (hfun P) from rfl, ne_eq,
            hneg_win.2 x (respMove t) hw0 hw1]
          have hnot1 : ¬ ∃ u' w' q', Matched F M e u' w' P ∧ assign u' = some q' ∧
              (r.filterAddr u').nth 0 = some (.env, x) ∧
              (r.filterAddr u').nth 1 = some (.machine, respMove t) := by
            rintro ⟨u', w', q', hm', _, hu'0, hu'1⟩
            have hm_w : Matched F M e u' w P :=
              ⟨hm'.1, hw, x, respMove t, hu'0, hu'1, hw0, hw1⟩
            have hu'_pos : (u', true, P) ∈ posLeaves F := (mem_posLeaves_iff F _).mpr ⟨hm'.1, rfl⟩
            obtain ⟨q₀, _, hqw⟩ := hcov u' w P hu'_pos hm_w
            rw [hnone] at hqw; cases hqw
          have hyes2 : ∃ w', (w', false, P) ∈ genLeaves F ∧ assign w' = none ∧
              (r.filterAddr w').nth 0 = some (.machine, x) ∧
              (r.filterAddr w').nth 1 = some (.env, respMove t) :=
            ⟨w, hw, hnone, hw0, hw1⟩
          have hval_true : hfun P x (respMove t) = true := by
            dsimp only [hfun]; split_ifs; rfl
          simp [hval_true]
      · intro q hq
        obtain ⟨u', w', P', hmem', hm', hcase⟩ := hdom w (by simp [hq])
        have hEq : w = w' := by
          rcases hcase with rfl | rfl
          · have := genLeaves_eq_of_same_addr hw hm'.1; cases this.1
          · rfl
        subst hEq
        have hPeq : P = P' := (genLeaves_eq_of_same_addr hw hm'.2.1).2
        subst hPeq
        obtain ⟨q₀, hqu', hqw⟩ := hcov u' w P hmem' hm'
        rw [hq] at hqw; injection hqw with hqeq; subst hqeq
        rcases hm' with ⟨hu', _, x, y, hu0, hu1, hw0, hw1⟩
        have hm'' : Matched F M e u' w P := ⟨hu', hw, x, y, hu0, hu1, hw0, hw1⟩
        rw [show I.gen P = matchGame (hfun P) from rfl, hneg_win.2 x y hw0 hw1,
          hbranch1_eq hm'' hqu' hu0 hu1]
    have hwin_iff := evalGame_winner_iff_elementarization F M e I M₀ rfl assign
      hpos_ok hneg_ok F G [] (fun _ _ _ h ↦ h) hrep (by simpa using hleg)
    refine ⟨I, fun hwin ↦ ?_⟩
    have hmach : (evalGame I F.toCL2).winner (r.filterAddr []) = .machine := by
      simpa using (HPM.winsConst_iff M e (evalGame I F.toCL2)).mp hwin (advEnv F M e)
    have htrue := hwin_iff.mp hmach
    rw [hM₀] at htrue; cases htrue
  · refine ⟨I₀, fun hwin ↦ ?_⟩
    have hmach : (evalGame I₀ F.toCL2).winner r = .machine :=
      (HPM.winsConst_iff M e (evalGame I₀ F.toCL2)).mp hwin (advEnv F M e)
    have hpl_env := advEnv_isPlayerLegal_env F M e I₀ hI₀
    have henv : (evalGame I₀ F.toCL2).winner r = .env :=
      (ConstGame.winner_eq_iff _ _ _).mpr (Or.inr ⟨hleg₀, hpl_env⟩)
    rw [hmach] at henv; cases henv

end CoL

/-! ### Completeness of CL2 on CL6-formulas and Theorem 10 -/

namespace CL2

universe u v

/-- Completeness of **CL2** on **CL6**-formulas with respect to Computability Logic validity
(`CoL.CoLValid`): if a **CL6**-formula is valid in Computability Logic, it is provable in
**CL2**. -/
theorem cl2_complete_on_cl6 {Gen : Type u} {Elem : Type v} [Infinite Elem]
    {F : Formula Gen Elem} (hval : CoL.CoLValid F.toCL2) :
    Provable F.toCL2 := by
  classical
  by_contra hnot
  obtain ⟨enum, hsurj⟩ := exists_surjective_nat CoL.HPM
  have hex : ∀ e : ℕ, ∃ I : CoL.ConstInterp Gen Elem,
      ¬ (enum e).WinsConst e (CoL.evalGame I F.toCL2) :=
    fun e ↦ CoL.exists_defeating_constInterp F (enum e) e hnot
  let I : CoL.Interp Gen Elem := fun e ↦ (hex e).choose
  obtain ⟨M, hM⟩ := (CoL.colValid_iff F.toCL2).mp hval I
  obtain ⟨e, he⟩ := hsurj M
  have hdef : ¬ (enum e).WinsConst e (CoL.evalGame (I e) F.toCL2) := (hex e).choose_spec
  rw [he] at hdef
  exact hdef (hM e)

/-- Soundness and completeness of **CL2** on **CL6**-formulas with respect to Computability Logic
semantics (`main.tex:802-804`, Japaridze 2006). -/
theorem cl2_sound_and_complete_cl6 {Gen : Type u} {Elem : Type v} [Infinite Gen] [Infinite Elem]
    (F : Formula Gen Elem) :
    Provable F.toCL2 ↔ CoL.CoLValid F.toCL2 :=
  ⟨fun h ↦ CoL.uniformValid_imp_colValid (cl2_sound_on_cl6 h), cl2_complete_on_cl6⟩

end CL2

namespace CL6

universe u v

/-- **Theorem 10** (`main.tex:796-805`): A **CL6**-formula `F` is provable in **CL6** if and only
if it is valid in Computability Logic. -/
theorem theorem_10 {Gen : Type u} {Elem : Type v} [Infinite Gen] [Infinite Elem]
    (F : Formula Gen Elem) :
    Provable (Cirquent.ofFormula F) ↔ CoL.CoLValid F.toCL2 := by
  classical
  exact (lemma_7 (Cirquent.ofFormula F)).trans
    ((CL2.lemma_9 F).symm.trans (CL2.cl2_sound_and_complete_cl6 F))

/-- Uniform-validity strengthening of **Theorem 10**: a **CL6**-formula `F` is provable in **CL6**
if and only if it is uniformly valid in Computability Logic. -/
theorem theorem_10_uniform {Gen : Type u} {Elem : Type v} [Infinite Gen] [Infinite Elem]
    (F : Formula Gen Elem) :
    Provable (Cirquent.ofFormula F) ↔ CoL.UniformValid F.toCL2 :=
  ⟨cl6_sound, fun h ↦ (theorem_10 F).mpr (CoL.uniformValid_imp_colValid h)⟩

/-! ### Semantic warm-up corollaries and ground witnesses -/

/-- Semantic corollary of the positive warm-up (`main.tex:327-329`): `p → p ∧ p` is **CoL**-valid
for every elementary atom `p`. -/
theorem colValid_elem_contraction {Gen : Type u} {Elem : Type v} [Infinite Gen] (p : Elem) :
    CoL.CoLValid
      (Formula.imp (.elemLit true p) (.and (.elemLit true p) (.elemLit true p)) :
        Formula Gen Elem).toCL2 :=
  cl6_sound_col (cl6_provable_elem_contraction p)

/-- Semantic corollary of the negative warm-up (`main.tex:330-332`): `P → P ∧ P` is not
**CoL**-valid for any general atom `P`. -/
theorem not_colValid_gen_contraction {Gen : Type u} {Elem : Type v}
    [Infinite Gen] [Infinite Elem] (P : Gen) :
    ¬ CoL.CoLValid
      (Formula.imp (.genLit true P) (.and (.genLit true P) (.genLit true P)) :
        Formula Gen Elem).toCL2 :=
  fun h ↦ cl6_not_provable_gen_contraction P ((theorem_10 _).mpr h)

/-- Concrete non-vacuity ground witness for **Theorem 10** on `Gen = ℕ`, `Elem = ℕ`, exhibiting
both a valid/provable formula (`p₀ → p₀ ∧ p₀`) and an invalid/unprovable formula
(`P₀ → P₀ ∧ P₀`). -/
theorem theorem_10_ground_witness :
    let Fpos : Formula ℕ ℕ :=
      Formula.imp (.elemLit true 0) (.and (.elemLit true 0) (.elemLit true 0))
    let Fneg : Formula ℕ ℕ :=
      Formula.imp (.genLit true 0) (.and (.genLit true 0) (.genLit true 0))
    Provable (Cirquent.ofFormula Fpos) ∧ CoL.CoLValid Fpos.toCL2 ∧
    ¬ Provable (Cirquent.ofFormula Fneg) ∧ ¬ CoL.CoLValid Fneg.toCL2 :=
  ⟨cl6_provable_elem_contraction 0, colValid_elem_contraction 0,
    cl6_not_provable_gen_contraction 0, not_colValid_gen_contraction 0⟩

end CL6

end Papers.arxiv_1106_2272

end
