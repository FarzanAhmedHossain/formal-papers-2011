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

public import Papers.arxiv_1106_2272.NormalBinary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# The Proof System CL2 and Lemma 9

This module formalizes Japaridze's deductive system **CL2** (`main.tex:338-356`) and proves
**Lemma 9** (`main.tex:705-794`) of Wenyan Xu and Sanyang Liu, *Soundness and completeness of
the cirquent calculus system CL6 for computability logic* (`arXiv:1106.2272`): a **CL6**-formula
is provable in **CL2** if and only if it is an instance of a binary tautology.

## Main definitions

- `Papers.arxiv_1106_2272.CL2.ElemOccurs`: occurrence of a non-logical elementary atom in a
  **CL2**-formula.
- `Papers.arxiv_1106_2272.CL2.SurfaceChandStep`, `CL2.SurfaceChorStep`: surface replacements
  of choice conjunctions (`⊓`) and choice disjunctions (`⊔`).
- `Papers.arxiv_1106_2272.CL2.ReplaceOneSurfaceGenLit`, `CL2.RuleCStep`: Rule (c) premise
  relation replacing one positive and one negative surface occurrence of a general atom by a
  fresh non-logical elementary atom.
- `Papers.arxiv_1106_2272.CL2.Provable`: inductive derivability in **CL2** (`Rules (a)-(c)`).

## Main results

- `Papers.arxiv_1106_2272.CL2.lemma_9`: a **CL6**-formula `F` is provable in **CL2** if and
  only if `Cirquent.ofFormula F` is an instance of a binary tautology (`main.tex:705-794`).
-/

public section

namespace Papers.arxiv_1106_2272

namespace CL2

universe u v

variable {Gen : Type u} {Elem : Type v}

/-- `ElemOccurs p F` holds iff non-logical elementary atom `p` occurs anywhere in `F`. -/
def ElemOccurs (p : Elem) : CL2Formula Gen Elem → Prop
  | .top | .bot | .genLit _ _ => False
  | .elemLit _ a => a = p
  | .and F G | .or F G | .chand F G | .chor F G => ElemOccurs p F ∨ ElemOccurs p G

theorem elemOccurs_iff_mem_elemAtoms [DecidableEq Elem] (p : Elem) (F : CL2Formula Gen Elem) :
    ElemOccurs p F ↔ p ∈ F.elemAtoms := by
  induction F with
  | top | bot | genLit _ _ => simp [ElemOccurs]
  | elemLit b a => simp [ElemOccurs, eq_comm]
  | and F G ihF ihG | or F G ihF ihG | chand F G ihF ihG | chor F G ihF ihG =>
      simp [ElemOccurs, ihF, ihG]

/-- `SurfaceChandStep F H` holds iff `H` is obtained from `F` by replacing one surface
occurrence of a choice conjunction `G₁ ⊓ G₂` by `G₁` or `G₂` (`Rule (a)` premise relation). -/
inductive SurfaceChandStep : CL2Formula Gen Elem → CL2Formula Gen Elem → Prop
  | left (A B : CL2Formula Gen Elem) : SurfaceChandStep (.chand A B) A
  | right (A B : CL2Formula Gen Elem) : SurfaceChandStep (.chand A B) B
  | and_left {A A' B : CL2Formula Gen Elem} :
      SurfaceChandStep A A' → SurfaceChandStep (.and A B) (.and A' B)
  | and_right {A B B' : CL2Formula Gen Elem} :
      SurfaceChandStep B B' → SurfaceChandStep (.and A B) (.and A B')
  | or_left {A A' B : CL2Formula Gen Elem} :
      SurfaceChandStep A A' → SurfaceChandStep (.or A B) (.or A' B)
  | or_right {A B B' : CL2Formula Gen Elem} :
      SurfaceChandStep B B' → SurfaceChandStep (.or A B) (.or A B')

/-- `SurfaceChorStep F H` holds iff `H` is obtained from `F` by replacing one surface
occurrence of a choice disjunction `G₁ ⊔ G₂` by `G₁` or `G₂` (`Rule (b)` premise relation). -/
inductive SurfaceChorStep : CL2Formula Gen Elem → CL2Formula Gen Elem → Prop
  | left (A B : CL2Formula Gen Elem) : SurfaceChorStep (.chor A B) A
  | right (A B : CL2Formula Gen Elem) : SurfaceChorStep (.chor A B) B
  | and_left {A A' B : CL2Formula Gen Elem} :
      SurfaceChorStep A A' → SurfaceChorStep (.and A B) (.and A' B)
  | and_right {A B B' : CL2Formula Gen Elem} :
      SurfaceChorStep B B' → SurfaceChorStep (.and A B) (.and A B')
  | or_left {A A' B : CL2Formula Gen Elem} :
      SurfaceChorStep A A' → SurfaceChorStep (.or A B) (.or A' B)
  | or_right {A B B' : CL2Formula Gen Elem} :
      SurfaceChorStep B B' → SurfaceChorStep (.or A B) (.or A B')

/-- `ReplaceOneSurfaceGenLit b P p F H` holds iff `H` is obtained from `F` by replacing one
surface occurrence of general literal `.genLit b P` by `.elemLit b p`. -/
inductive ReplaceOneSurfaceGenLit (b : Bool) (P : Gen) (p : Elem) :
    CL2Formula Gen Elem → CL2Formula Gen Elem → Prop
  | here : ReplaceOneSurfaceGenLit b P p (.genLit b P) (.elemLit b p)
  | and_left {A A' B : CL2Formula Gen Elem} :
      ReplaceOneSurfaceGenLit b P p A A' → ReplaceOneSurfaceGenLit b P p (.and A B) (.and A' B)
  | and_right {A B B' : CL2Formula Gen Elem} :
      ReplaceOneSurfaceGenLit b P p B B' → ReplaceOneSurfaceGenLit b P p (.and A B) (.and A B')
  | or_left {A A' B : CL2Formula Gen Elem} :
      ReplaceOneSurfaceGenLit b P p A A' → ReplaceOneSurfaceGenLit b P p (.or A B) (.or A' B)
  | or_right {A B B' : CL2Formula Gen Elem} :
      ReplaceOneSurfaceGenLit b P p B B' → ReplaceOneSurfaceGenLit b P p (.or A B) (.or A B')

/-- **Rule (c)** step (`main.tex:354`): `H` is obtained from `F` by replacing one positive and one
negative surface occurrence of general atom `P` by a non-logical elementary atom `p` that does not
occur in `F`. -/
def RuleCStep (P : Gen) (p : Elem) (F H : CL2Formula Gen Elem) : Prop :=
  ¬ ElemOccurs p F ∧
  ∃ M : CL2Formula Gen Elem,
    ReplaceOneSurfaceGenLit true P p F M ∧
    ReplaceOneSurfaceGenLit false P p M H

theorem ruleCStep_iff (P : Gen) (p : Elem) (F H : CL2Formula Gen Elem) :
    RuleCStep P p F H ↔
      ¬ ElemOccurs p F ∧
      ∃ M : CL2Formula Gen Elem,
        ReplaceOneSurfaceGenLit true P p F M ∧
        ReplaceOneSurfaceGenLit false P p M H := by rfl

/-- Provability in **CL2** (`main.tex:348-356`). -/
inductive Provable : CL2Formula Gen Elem → Prop
  /-- **Rule (a)**: if `F` is stable and every surface `⊓`-elimination premise is provable, then
  `F` is provable. -/
  | rule_a {F : CL2Formula Gen Elem} :
      F.Stable → (∀ H : CL2Formula Gen Elem, SurfaceChandStep F H → Provable H) → Provable F
  /-- **Rule (b)**: if a surface `⊔`-elimination premise `H` is provable, then `F` is provable. -/
  | rule_b {F H : CL2Formula Gen Elem} :
      SurfaceChorStep F H → Provable H → Provable F
  /-- **Rule (c)**: if `H` results from replacing one positive and one negative surface occurrence
  of a general atom `P` in `F` by a fresh elementary atom `p`, and `H` is provable, then `F` is
  provable. -/
  | rule_c {P : Gen} {p : Elem} {F H : CL2Formula Gen Elem} :
      RuleCStep P p F H → Provable H → Provable F

theorem not_surfaceChandStep_toCL2 (F : Formula Gen Elem) (H : CL2Formula Gen Elem) :
    ¬ SurfaceChandStep F.toCL2 H := by
  intro h
  induction F generalizing H with
  | top => rw [Formula.toCL2_top] at h; cases h
  | bot => rw [Formula.toCL2_bot] at h; cases h
  | elemLit b a => rw [Formula.toCL2_elemLit] at h; cases h
  | genLit b a => rw [Formula.toCL2_genLit] at h; cases h
  | and F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_and] at h
      cases h with
      | and_left h₁ => exact ih₁ _ h₁
      | and_right h₂ => exact ih₂ _ h₂
  | or F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_or] at h
      cases h with
      | or_left h₁ => exact ih₁ _ h₁
      | or_right h₂ => exact ih₂ _ h₂

theorem not_surfaceChorStep_toCL2 (F : Formula Gen Elem) (H : CL2Formula Gen Elem) :
    ¬ SurfaceChorStep F.toCL2 H := by
  intro h
  induction F generalizing H with
  | top => rw [Formula.toCL2_top] at h; cases h
  | bot => rw [Formula.toCL2_bot] at h; cases h
  | elemLit b a => rw [Formula.toCL2_elemLit] at h; cases h
  | genLit b a => rw [Formula.toCL2_genLit] at h; cases h
  | and F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_and] at h
      cases h with
      | and_left h₁ => exact ih₁ _ h₁
      | and_right h₂ => exact ih₂ _ h₂
  | or F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_or] at h
      cases h with
      | or_left h₁ => exact ih₁ _ h₁
      | or_right h₂ => exact ih₂ _ h₂

/-! ### Forward direction of Lemma 9 (`CL2.Provable F.toCL2 → IsInstanceOfBinaryTautology`) -/

/-- Replace every occurrence of elementary atom `p` in `F` by general atom `P` (preserving
polarity). -/
private def replaceElemByGen [DecidableEq Elem] (p : Elem) (P : Gen) :
    Formula Gen Elem → Formula Gen Elem
  | .top => .top
  | .bot => .bot
  | .elemLit b a => if a = p then .genLit b P else .elemLit b a
  | .genLit b a => .genLit b a
  | .and F G => .and (replaceElemByGen p P F) (replaceElemByGen p P G)
  | .or F G => .or (replaceElemByGen p P F) (replaceElemByGen p P G)

private theorem replaceElemByGen_neg [DecidableEq Elem] (p : Elem) (P : Gen)
    (F : Formula Gen Elem) :
    replaceElemByGen p P F.neg = (replaceElemByGen p P F).neg := by
  induction F with
  | top | bot => simp [replaceElemByGen]
  | elemLit b a =>
      simp only [Formula.neg_elemLit, replaceElemByGen]
      split_ifs <;> simp
  | genLit b a => simp [replaceElemByGen]
  | and F G ihF ihG => simp [replaceElemByGen, ihF, ihG]
  | or F G ihF ihG => simp [replaceElemByGen, ihF, ihG]

private theorem replaceElemByGen_of_notMem [DecidableEq Elem] {p : Elem} {P : Gen}
    {F : Formula Gen Elem} (hp : p ∉ F.elemAtoms) :
    replaceElemByGen p P F = F := by
  induction F with
  | top | bot | genLit _ _ => rfl
  | elemLit b a =>
      have hne : a ≠ p := fun h ↦ hp (by simp [h])
      simp [replaceElemByGen, hne]
  | and F G ihF ihG =>
      rw [Formula.elemAtoms_and, Finset.mem_union, not_or] at hp
      simp [replaceElemByGen, ihF hp.1, ihG hp.2]
  | or F G ihF ihG =>
      rw [Formula.elemAtoms_or, Finset.mem_union, not_or] at hp
      simp [replaceElemByGen, ihF hp.1, ihG hp.2]

private theorem replaceElemByGen_subst [DecidableEq Elem] {p : Elem} {P : Gen}
    {T : Formula Gen Elem} (hp : p ∉ T.elemAtoms) (σ : Subst Gen Elem) :
    replaceElemByGen p P (T.subst σ) = T.subst (fun X ↦ replaceElemByGen p P (σ X)) := by
  induction T with
  | top | bot => simp [replaceElemByGen]
  | elemLit b a =>
      have hne : a ≠ p := fun h ↦ hp (by simp [h])
      simp [replaceElemByGen, hne]
  | genLit b a =>
      cases b <;> simp [replaceElemByGen_neg]
  | and F G ihF ihG =>
      rw [Formula.elemAtoms_and, Finset.mem_union, not_or] at hp
      simp [replaceElemByGen, ihF hp.1, ihG hp.2]
  | or F G ihF ihG =>
      rw [Formula.elemAtoms_or, Finset.mem_union, not_or] at hp
      simp [replaceElemByGen, ihF hp.1, ihG hp.2]

private theorem replaceOneSurfaceGenLit_toCL2 [DecidableEq Elem] {b : Bool} {P : Gen} {p : Elem}
    {F : Formula Gen Elem} {H : CL2Formula Gen Elem}
    (hstep : ReplaceOneSurfaceGenLit b P p F.toCL2 H) :
    ∃ H₀ : Formula Gen Elem,
      H = H₀.toCL2 ∧
      H₀.posElemCount p = F.posElemCount p + (if b then 1 else 0) ∧
      H₀.negElemCount p = F.negElemCount p + (if b then 0 else 1) ∧
      (∀ q : Elem, q ≠ p →
        H₀.posElemCount q = F.posElemCount q ∧ H₀.negElemCount q = F.negElemCount q) ∧
      replaceElemByGen p P H₀ = replaceElemByGen p P F := by
  induction F generalizing H with
  | top => rw [Formula.toCL2_top] at hstep; cases hstep
  | bot => rw [Formula.toCL2_bot] at hstep; cases hstep
  | elemLit b' a => rw [Formula.toCL2_elemLit] at hstep; cases hstep
  | genLit b' a =>
      rw [Formula.toCL2_genLit] at hstep
      cases hstep with
      | here =>
          refine ⟨.elemLit b p, (Formula.toCL2_elemLit b p).symm, ?_, ?_, ?_, ?_⟩
          · cases b <;> simp
          · cases b <;> simp
          · intro q hqp; cases b <;> simp [Ne.symm hqp]
          · simp [replaceElemByGen]
  | and F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_and] at hstep
      cases hstep with
      | and_left h₁ =>
          obtain ⟨H₁, rfl, hpos, hneg, hoth, hrep⟩ := ih₁ h₁
          refine ⟨.and H₁ F₂, (Formula.toCL2_and H₁ F₂).symm, ?_, ?_, ?_, ?_⟩
          · simp [hpos]; omega
          · simp [hneg]; omega
          · intro q hqp; have := hoth q hqp; simp [this]
          · simp [replaceElemByGen, hrep]
      | and_right h₂ =>
          obtain ⟨H₂, rfl, hpos, hneg, hoth, hrep⟩ := ih₂ h₂
          refine ⟨.and F₁ H₂, (Formula.toCL2_and F₁ H₂).symm, ?_, ?_, ?_, ?_⟩
          · simp [hpos]; omega
          · simp [hneg]; omega
          · intro q hqp; have := hoth q hqp; simp [this]
          · simp [replaceElemByGen, hrep]
  | or F₁ F₂ ih₁ ih₂ =>
      rw [Formula.toCL2_or] at hstep
      cases hstep with
      | or_left h₁ =>
          obtain ⟨H₁, rfl, hpos, hneg, hoth, hrep⟩ := ih₁ h₁
          refine ⟨.or H₁ F₂, (Formula.toCL2_or H₁ F₂).symm, ?_, ?_, ?_, ?_⟩
          · simp [hpos]; omega
          · simp [hneg]; omega
          · intro q hqp; have := hoth q hqp; simp [this]
          · simp [replaceElemByGen, hrep]
      | or_right h₂ =>
          obtain ⟨H₂, rfl, hpos, hneg, hoth, hrep⟩ := ih₂ h₂
          refine ⟨.or F₁ H₂, (Formula.toCL2_or F₁ H₂).symm, ?_, ?_, ?_, ?_⟩
          · simp [hpos]; omega
          · simp [hneg]; omega
          · intro q hqp; have := hoth q hqp; simp [this]
          · simp [replaceElemByGen, hrep]

/-- Base substitution mapping each `gElem p` (`p ∈ S`) to `.elemLit true p`. -/
private noncomputable def baseElemSubst (S : Finset Elem) (gElem : Elem → Gen) : Subst Gen Elem :=
  fun X ↦ by
    classical
    exact if h : ∃ p ∈ S, X = gElem p then .elemLit true h.choose else .genLit true X

private theorem baseElemSubst_apply_mem {S : Finset Elem} {gElem : Elem → Gen}
    (hgElem_inj : ∀ p ∈ S, ∀ q ∈ S, gElem p = gElem q → p = q) {p : Elem} (hp : p ∈ S) :
    baseElemSubst S gElem (gElem p) = .elemLit true p := by
  classical
  have hex : ∃ q ∈ S, gElem p = gElem q := ⟨p, hp, rfl⟩
  simp only [baseElemSubst, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  congr 1
  exact hgElem_inj _ hspec.1 p hp hspec.2.symm

/-- Base-case lifting for Rule (a) on a **CL6**-formula: given a finite set `S` of elementary atoms
encoded into indices `< base` of `e : ℕ ↪ Gen` via `gElem`, replace every `p ∈ S` by `gElem p`
and every general literal occurrence by a fresh atom `e m` (`m ≥ k`). -/
private theorem lift_rule_a_spec [DecidableEq Gen] [DecidableEq Elem]
    (e : ℕ ↪ Gen) (S : Finset Elem) (gElem : Elem → Gen) (base : ℕ)
    (hgElem_lt : ∀ p ∈ S, ∃ m < base, gElem p = e m)
    (hgElem_inj : ∀ p ∈ S, ∀ q ∈ S, gElem p = gElem q → p = q)
    (F : Formula Gen Elem) (k : ℕ) (hkbase : base ≤ k) :
    ∃ (k' : ℕ) (T : Formula Gen Elem) (σ : Subst Gen Elem),
      k ≤ k' ∧
      Disjoint S T.elemAtoms ∧
      T.subst σ = F ∧
      (∀ p ∈ S, σ (gElem p) = .elemLit true p) ∧
      (∀ p ∈ S, T.posCount (gElem p) = F.posElemCount p ∧
                T.negCount (gElem p) = F.negElemCount p) ∧
      (∀ X : Gen, (∀ p ∈ S, X ≠ gElem p) → T.genCount X ≤ 1) ∧
      (∀ X ∈ T.genAtoms, (∃ p ∈ S, X = gElem p) ∨ ∃ m, k ≤ m ∧ m < k' ∧ X = e m) ∧
      (∀ M : Model Gen Elem,
        F.toCL2.elementarization.eval
          ⟨M.gen, fun p ↦ if p ∈ S then M.gen (gElem p) else M.elem p⟩ = true →
        T.eval M = true) := by
  have hgElem_ne : ∀ p ∈ S, ∀ m, base ≤ m → gElem p ≠ e m := by
    intro p hp m hm heq
    obtain ⟨m₀, hm₀, heq₀⟩ := hgElem_lt p hp
    have := e.injective (heq₀.symm.trans heq)
    omega
  induction F generalizing k with
  | top =>
      refine ⟨k, .top, baseElemSubst S gElem, le_refl k, by simp, Formula.subst_top _,
        fun p hp ↦ baseElemSubst_apply_mem hgElem_inj hp,
        fun p _ ↦ by simp, fun _ _ ↦ by simp [Formula.genCount_eq_add],
        fun _ h ↦ by simp at h, fun _ _ ↦ Formula.eval_top _⟩
  | bot =>
      refine ⟨k, .bot, baseElemSubst S gElem, le_refl k, by simp, Formula.subst_bot _,
        fun p hp ↦ baseElemSubst_apply_mem hgElem_inj hp,
        fun p _ ↦ by simp, fun _ _ ↦ by simp [Formula.genCount_eq_add],
        fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | elemLit b a =>
      by_cases ha : a ∈ S
      · refine ⟨k, .genLit b (gElem a), baseElemSubst S gElem,
          le_refl k, by simp, ?_, fun p hp ↦ baseElemSubst_apply_mem hgElem_inj hp,
          ?_, ?_, ?_, ?_⟩
        · cases b <;> simp [baseElemSubst_apply_mem hgElem_inj ha]
        · intro p hp
          by_cases hpa : a = p
          · subst hpa; cases b <;> simp
          · have hne : gElem a ≠ gElem p := fun h ↦ hpa (hgElem_inj a ha p hp h)
            cases b <;> simp [hpa, hne]
        · intro X hX
          have hne : gElem a ≠ X := Ne.symm (hX a ha)
          rw [Formula.genCount_eq_add]
          cases b <;> simp [hne]
        · intro X hX
          simp only [Formula.genAtoms_genLit, Finset.mem_singleton] at hX
          exact Or.inl ⟨a, ha, hX⟩
        · intro M hM
          cases b <;> simpa [ha] using hM
      · refine ⟨k, .elemLit b a, baseElemSubst S gElem, le_refl k, by simp [ha],
          Formula.subst_elemLit _ _ _, fun p hp ↦ baseElemSubst_apply_mem hgElem_inj hp,
          ?_, fun _ _ ↦ by simp [Formula.genCount_eq_add],
          fun _ h ↦ by simp at h, ?_⟩
        · intro p hp
          have hne : a ≠ p := fun h ↦ ha (h ▸ hp)
          cases b <;> simp [hne]
        · intro M hM
          cases b <;> simpa [ha] using hM
  | genLit b P =>
      let σ : Subst Gen Elem := fun X ↦ if X = e k then .genLit true P else baseElemSubst S gElem X
      refine ⟨k + 1, .genLit b (e k), σ, Nat.le_succ k, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases b <;> simp [σ]
      · intro p hp
        have hne : gElem p ≠ e k := hgElem_ne p hp k hkbase
        simp [σ, hne, baseElemSubst_apply_mem hgElem_inj hp]
      · intro p hp
        have hne : e k ≠ gElem p := Ne.symm (hgElem_ne p hp k hkbase)
        cases b <;> simp [hne]
      · intro X _
        rw [Formula.genCount_eq_add]
        cases b <;> by_cases h : e k = X <;> simp [h]
      · intro X hX
        simp only [Formula.genAtoms_genLit, Finset.mem_singleton] at hX
        exact Or.inr ⟨k, le_refl k, Nat.lt_succ_self k, hX⟩
      · intro M hM
        simp at hM
  | and F₁ F₂ ih₁ ih₂ =>
      obtain ⟨k₁, T₁, σ₁, hk₁, hdisj₁, hsub₁, hσel₁, hel₁, hcnt₁, hrng₁, hev₁⟩ := ih₁ k hkbase
      obtain ⟨k₂, T₂, σ₂, hk₂, hdisj₂, hsub₂, hσel₂, hel₂, hcnt₂, hrng₂, hev₂⟩ :=
        ih₂ k₁ (le_trans hkbase hk₁)
      have hfresh_disj : ∀ X, X ∈ T₁.genAtoms → X ∈ T₂.genAtoms → ∃ p ∈ S, X = gElem p := by
        intro X hX₁ hX₂
        rcases hrng₁ X hX₁ with hp | ⟨m₁, _, hm₁, rfl⟩
        · exact hp
        · rcases hrng₂ (e m₁) hX₂ with hp | ⟨m₂, hm₂, _, heq⟩
          · exact hp
          · have := e.injective heq; omega
      let σ : Subst Gen Elem := fun X ↦ if X ∈ T₁.genAtoms then σ₁ X else σ₂ X
      refine ⟨k₂, .and T₁ T₂, σ, le_trans hk₁ hk₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Formula.elemAtoms_and]; exact Finset.disjoint_union_right.mpr ⟨hdisj₁, hdisj₂⟩
      · simp only [Formula.subst_and]
        congr 1
        · rw [Formula.subst_congr (τ := σ₁) (fun X hX ↦ by simp [σ, hX]), hsub₁]
        · rw [Formula.subst_congr (τ := σ₂) (fun X hX ↦ by
            simp only [σ]
            split_ifs with hX₁
            · obtain ⟨p, hp, rfl⟩ := hfresh_disj X hX₁ hX
              rw [hσel₁ p hp, hσel₂ p hp]
            · rfl), hsub₂]
      · intro p hp
        simp only [σ]
        split_ifs
        · exact hσel₁ p hp
        · exact hσel₂ p hp
      · intro p hp
        have h1 := hel₁ p hp
        have h2 := hel₂ p hp
        simp [h1, h2]
      · intro X hX
        rw [Formula.genCount_eq_add, Formula.posCount_and, Formula.negCount_and]
        by_cases hX₁ : X ∈ T₁.genAtoms
        · have hX₂ : X ∉ T₂.genAtoms := fun h2 ↦ by
            obtain ⟨p, hp, heq⟩ := hfresh_disj X hX₁ h2
            exact hX p hp heq
          have h2 : T₂.genCount X = 0 := by
            by_contra hc; exact hX₂ ((Formula.mem_genAtoms_iff X T₂).mpr (Nat.pos_of_ne_zero hc))
          have h1 := hcnt₁ X hX
          rw [Formula.genCount_eq_add] at h1 h2; omega
        · have h1 : T₁.genCount X = 0 := by
            by_contra hc; exact hX₁ ((Formula.mem_genAtoms_iff X T₁).mpr (Nat.pos_of_ne_zero hc))
          have h2 := hcnt₂ X hX
          rw [Formula.genCount_eq_add] at h1 h2; omega
      · intro X hX
        rw [Formula.genAtoms_and, Finset.mem_union] at hX
        rcases hX with hX₁ | hX₂
        · rcases hrng₁ X hX₁ with hp | ⟨m, hm1, hm2, rfl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨m, hm1, lt_of_lt_of_le hm2 hk₂, rfl⟩
        · rcases hrng₂ X hX₂ with hp | ⟨m, hm1, hm2, rfl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨m, le_trans hk₁ hm1, hm2, rfl⟩
      · intro M hM
        simp only [Formula.toCL2_and, CL2Formula.elementarization_and, Formula.eval_and,
          Bool.and_eq_true] at hM ⊢
        exact ⟨hev₁ M hM.1, hev₂ M hM.2⟩
  | or F₁ F₂ ih₁ ih₂ =>
      obtain ⟨k₁, T₁, σ₁, hk₁, hdisj₁, hsub₁, hσel₁, hel₁, hcnt₁, hrng₁, hev₁⟩ := ih₁ k hkbase
      obtain ⟨k₂, T₂, σ₂, hk₂, hdisj₂, hsub₂, hσel₂, hel₂, hcnt₂, hrng₂, hev₂⟩ :=
        ih₂ k₁ (le_trans hkbase hk₁)
      have hfresh_disj : ∀ X, X ∈ T₁.genAtoms → X ∈ T₂.genAtoms → ∃ p ∈ S, X = gElem p := by
        intro X hX₁ hX₂
        rcases hrng₁ X hX₁ with hp | ⟨m₁, _, hm₁, rfl⟩
        · exact hp
        · rcases hrng₂ (e m₁) hX₂ with hp | ⟨m₂, hm₂, _, heq⟩
          · exact hp
          · have := e.injective heq; omega
      let σ : Subst Gen Elem := fun X ↦ if X ∈ T₁.genAtoms then σ₁ X else σ₂ X
      refine ⟨k₂, .or T₁ T₂, σ, le_trans hk₁ hk₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Formula.elemAtoms_or]; exact Finset.disjoint_union_right.mpr ⟨hdisj₁, hdisj₂⟩
      · simp only [Formula.subst_or]
        congr 1
        · rw [Formula.subst_congr (τ := σ₁) (fun X hX ↦ by simp [σ, hX]), hsub₁]
        · rw [Formula.subst_congr (τ := σ₂) (fun X hX ↦ by
            simp only [σ]
            split_ifs with hX₁
            · obtain ⟨p, hp, rfl⟩ := hfresh_disj X hX₁ hX
              rw [hσel₁ p hp, hσel₂ p hp]
            · rfl), hsub₂]
      · intro p hp
        simp only [σ]
        split_ifs
        · exact hσel₁ p hp
        · exact hσel₂ p hp
      · intro p hp
        have h1 := hel₁ p hp
        have h2 := hel₂ p hp
        simp [h1, h2]
      · intro X hX
        rw [Formula.genCount_eq_add, Formula.posCount_or, Formula.negCount_or]
        by_cases hX₁ : X ∈ T₁.genAtoms
        · have hX₂ : X ∉ T₂.genAtoms := fun h2 ↦ by
            obtain ⟨p, hp, heq⟩ := hfresh_disj X hX₁ h2
            exact hX p hp heq
          have h2 : T₂.genCount X = 0 := by
            by_contra hc; exact hX₂ ((Formula.mem_genAtoms_iff X T₂).mpr (Nat.pos_of_ne_zero hc))
          have h1 := hcnt₁ X hX
          rw [Formula.genCount_eq_add] at h1 h2; omega
        · have h1 : T₁.genCount X = 0 := by
            by_contra hc; exact hX₁ ((Formula.mem_genAtoms_iff X T₁).mpr (Nat.pos_of_ne_zero hc))
          have h2 := hcnt₂ X hX
          rw [Formula.genCount_eq_add] at h1 h2; omega
      · intro X hX
        rw [Formula.genAtoms_or, Finset.mem_union] at hX
        rcases hX with hX₁ | hX₂
        · rcases hrng₁ X hX₁ with hp | ⟨m, hm1, hm2, rfl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨m, hm1, lt_of_lt_of_le hm2 hk₂, rfl⟩
        · rcases hrng₂ X hX₂ with hp | ⟨m, hm1, hm2, rfl⟩
          · exact Or.inl hp
          · exact Or.inr ⟨m, le_trans hk₁ hm1, hm2, rfl⟩
      · intro M hM
        simp only [Formula.toCL2_or, CL2Formula.elementarization_or, Formula.eval_or,
          Bool.or_eq_true] at hM ⊢
        exact hM.imp (hev₁ M) (hev₂ M)

private theorem isInstanceOfBinaryTautology_of_cl2_provable_aux
    [DecidableEq Gen] [DecidableEq Elem] [Infinite Gen]
    {A : CL2Formula Gen Elem} (hprov : Provable A) :
    ∀ (F : Formula Gen Elem) (S : Finset Elem),
      A = F.toCL2 →
      (∀ p ∈ S, F.posElemCount p ≤ 1 ∧ F.negElemCount p ≤ 1) →
      ∃ (T : Formula Gen Elem) (σ : Subst Gen Elem),
        (Cirquent.ofFormula T).IsBinary ∧
        (∀ M : Model Gen Elem, T.eval M = true) ∧
        Disjoint S T.elemAtoms ∧
        T.subst σ = F := by
  induction hprov with
  | rule_a hstab _ _ =>
      intro F S hAF hS
      subst hAF
      let e : ℕ ↪ Gen := Infinite.natEmbedding Gen
      let L : List Elem := S.toList
      let gElem : Elem → Gen := fun p ↦ e (L.idxOf p)
      have hgElem_lt : ∀ p ∈ S, ∃ m < L.length, gElem p = e m := fun p hp ↦
        ⟨L.idxOf p, List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hp), rfl⟩
      have hgElem_inj : ∀ p ∈ S, ∀ q ∈ S, gElem p = gElem q → p = q := by
        intro p hp q hq heq
        have hidx : L.idxOf p = L.idxOf q := e.injective heq
        have hpL : p ∈ L := Finset.mem_toList.mpr hp
        have hqL : q ∈ L := Finset.mem_toList.mpr hq
        have hp_eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem hpL)
        have hq_eq := List.getElem_idxOf (List.idxOf_lt_length_of_mem hqL)
        rw [← hp_eq, ← hq_eq]
        congr 1
      obtain ⟨_, T, σ, _, hdisj, hsub, _, hel, hcnt, _, hev⟩ :=
        lift_rule_a_spec e S gElem L.length hgElem_lt hgElem_inj F L.length (le_refl _)
      refine ⟨T, σ, ?_, ?_, hdisj, hsub⟩
      · rw [Cirquent.isBinary_iff]
        intro X
        rw [Cirquent.genCount_ofFormula]
        by_cases hex : ∃ p ∈ S, X = gElem p
        · rcases hex with ⟨p, hp, rfl⟩
          have h1 := hel p hp
          have h2 := hS p hp
          rw [Formula.genCount_eq_add]; omega
        · push Not at hex
          exact le_trans (hcnt X hex) (by decide)
      · intro M
        exact hev M ((CL2Formula.stable_iff _).mp hstab _)
  | rule_b hstep _ _ =>
      intro F _ hAF _
      subst hAF
      exact False.elim (not_surfaceChorStep_toCL2 F _ hstep)
  | @rule_c P p A H hstep _ ih =>
      intro F S hAF hS
      subst hAF
      rcases (ruleCStep_iff P p F.toCL2 H).mp hstep with ⟨hnotOcc, M, hposStep, hnegStep⟩
      have hpnotF : p ∉ F.elemAtoms := by
        rw [← CL2Formula.elemAtoms_toCL2, ← elemOccurs_iff_mem_elemAtoms]
        exact hnotOcc
      obtain ⟨M₀, rfl, hMpos, hMneg, hMoth, hMrep⟩ := replaceOneSurfaceGenLit_toCL2 hposStep
      obtain ⟨H₀, rfl, hHpos, hHneg, hHoth, hHrep⟩ := replaceOneSurfaceGenLit_toCL2 hnegStep
      have hFp0 : F.posElemCount p = 0 ∧ F.negElemCount p = 0 := by
        have h0 : F.elemCount p = 0 := by
          by_contra hc; exact hpnotF ((Formula.mem_elemAtoms_iff p F).mpr (Nat.pos_of_ne_zero hc))
        rw [Formula.elemCount_eq_add] at h0; omega
      have hS' : ∀ q ∈ insert p S, H₀.posElemCount q ≤ 1 ∧ H₀.negElemCount q ≤ 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · simp only [↓reduceIte, Bool.false_eq_true] at hMpos hMneg hHpos hHneg
          omega
        · by_cases hqp : q = p
          · subst hqp
            simp only [↓reduceIte, Bool.false_eq_true] at hMpos hMneg hHpos hHneg
            omega
          · have h1 := hMoth q hqp
            have h2 := hHoth q hqp
            have h3 := hS q hqS
            omega
      obtain ⟨T, σ, hTbin, hTtaut, hdisj', hsub⟩ := ih H₀ (insert p S) rfl hS'
      have hpnotT : p ∉ T.elemAtoms :=
        Finset.disjoint_left.mp hdisj' (Finset.mem_insert_self p S)
      have hdisj : Disjoint S T.elemAtoms :=
        Finset.disjoint_of_subset_left (Finset.subset_insert p S) hdisj'
      refine ⟨T, fun X ↦ replaceElemByGen p P (σ X), hTbin, hTtaut, hdisj, ?_⟩
      rw [← replaceElemByGen_subst hpnotT σ, hsub, hHrep, hMrep,
        replaceElemByGen_of_notMem hpnotF]

/-! ### Backward direction of Lemma 9 (`IsInstanceOfBinaryTautology → CL2.Provable F.toCL2`) -/

private theorem subst_eq_of_zero_counts [DecidableEq Gen] {R : Gen} {σ σ' : Subst Gen Elem}
    (hoth : ∀ X : Gen, X ≠ R → σ' X = σ X) {U : Formula Gen Elem}
    (hp0 : U.posCount R = 0) (hn0 : U.negCount R = 0) :
    U.subst σ' = U.subst σ := by
  apply Formula.subst_congr
  intro X hX
  have hne : X ≠ R := by
    intro heq; subst heq
    have hpos := (Formula.mem_genAtoms_iff X U).mp hX
    rw [Formula.genCount_eq_add] at hpos; omega
  exact hoth X hne

private theorem replaceOne_of_posOne_negZero [DecidableEq Gen] {R Q : Gen} {r : Elem}
    {σ σ' : Subst Gen Elem} (hσR : σ R = .genLit true Q) (hσ'R : σ' R = .elemLit true r)
    (hoth : ∀ X : Gen, X ≠ R → σ' X = σ X) {U : Formula Gen Elem}
    (hp1 : U.posCount R = 1) (hn0 : U.negCount R = 0) :
    ReplaceOneSurfaceGenLit true Q r (U.subst σ).toCL2 (U.subst σ').toCL2 := by
  induction U with
  | top | bot | elemLit _ _ => simp at hp1
  | genLit b a =>
      cases b
      · simp at hp1
      · by_cases ha : a = R
        · subst ha
          simp only [Formula.subst_genLit_true, hσR, hσ'R, Formula.toCL2_genLit,
            Formula.toCL2_elemLit]
          exact ReplaceOneSurfaceGenLit.here
        · simp [ha] at hp1
  | and U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_and, Formula.negCount_and] at hp1 hn0
      simp only [Formula.subst_and, Formula.toCL2_and]
      by_cases h1 : U₁.posCount R = 1
      · have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ReplaceOneSurfaceGenLit.and_left (ih₁ h1 (by omega))
      · have h1' : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1']
        exact ReplaceOneSurfaceGenLit.and_right (ih₂ (by omega) (by omega))
  | or U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_or, Formula.negCount_or] at hp1 hn0
      simp only [Formula.subst_or, Formula.toCL2_or]
      by_cases h1 : U₁.posCount R = 1
      · have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ReplaceOneSurfaceGenLit.or_left (ih₁ h1 (by omega))
      · have h1' : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1']
        exact ReplaceOneSurfaceGenLit.or_right (ih₂ (by omega) (by omega))

private theorem replaceOne_of_posZero_negOne [DecidableEq Gen] {R Q : Gen} {r : Elem}
    {σ σ' : Subst Gen Elem} (hσR : σ R = .genLit true Q) (hσ'R : σ' R = .elemLit true r)
    (hoth : ∀ X : Gen, X ≠ R → σ' X = σ X) {U : Formula Gen Elem}
    (hp0 : U.posCount R = 0) (hn1 : U.negCount R = 1) :
    ReplaceOneSurfaceGenLit false Q r (U.subst σ).toCL2 (U.subst σ').toCL2 := by
  induction U with
  | top | bot | elemLit _ _ => simp at hn1
  | genLit b a =>
      cases b
      · by_cases ha : a = R
        · subst ha
          simp only [Formula.subst_genLit_false, hσR, hσ'R, Formula.neg_genLit, Formula.neg_elemLit,
            Bool.not_true, Formula.toCL2_genLit, Formula.toCL2_elemLit]
          exact ReplaceOneSurfaceGenLit.here
        · simp [ha] at hn1
      · simp at hn1
  | and U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_and, Formula.negCount_and] at hp0 hn1
      simp only [Formula.subst_and, Formula.toCL2_and]
      by_cases h1 : U₁.negCount R = 1
      · have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ReplaceOneSurfaceGenLit.and_left (ih₁ (by omega) h1)
      · have h1' : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1']
        exact ReplaceOneSurfaceGenLit.and_right (ih₂ (by omega) (by omega))
  | or U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_or, Formula.negCount_or] at hp0 hn1
      simp only [Formula.subst_or, Formula.toCL2_or]
      by_cases h1 : U₁.negCount R = 1
      · have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ReplaceOneSurfaceGenLit.or_left (ih₁ (by omega) h1)
      · have h1' : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1']
        exact ReplaceOneSurfaceGenLit.or_right (ih₂ (by omega) (by omega))

private theorem replacePair_of_posOne_negOne [DecidableEq Gen] {R Q : Gen} {r : Elem}
    {σ σ' : Subst Gen Elem} (hσR : σ R = .genLit true Q) (hσ'R : σ' R = .elemLit true r)
    (hoth : ∀ X : Gen, X ≠ R → σ' X = σ X) {U : Formula Gen Elem}
    (hp1 : U.posCount R = 1) (hn1 : U.negCount R = 1) :
    ∃ M : CL2Formula Gen Elem,
      ReplaceOneSurfaceGenLit true Q r (U.subst σ).toCL2 M ∧
      ReplaceOneSurfaceGenLit false Q r M (U.subst σ').toCL2 := by
  induction U with
  | top | bot | elemLit _ _ => simp at hp1
  | genLit b a => cases b <;> simp at hp1 hn1
  | and U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_and, Formula.negCount_and] at hp1 hn1
      simp only [Formula.subst_and, Formula.toCL2_and]
      by_cases hp : U₁.posCount R = 1 <;> by_cases hn : U₁.negCount R = 1
      · obtain ⟨M₁, hM₁, hM₂⟩ := ih₁ hp hn
        have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ⟨.and M₁ (U₂.subst σ).toCL2, .and_left hM₁, .and_left hM₂⟩
      · refine ⟨.and (U₁.subst σ').toCL2 (U₂.subst σ).toCL2, ?_, ?_⟩
        · exact .and_left (replaceOne_of_posOne_negZero hσR hσ'R hoth hp (by omega))
        · exact .and_right (replaceOne_of_posZero_negOne hσR hσ'R hoth (by omega) (by omega))
      · refine ⟨.and (U₁.subst σ).toCL2 (U₂.subst σ').toCL2, ?_, ?_⟩
        · exact .and_right (replaceOne_of_posOne_negZero hσR hσ'R hoth (by omega) (by omega))
        · exact .and_left (replaceOne_of_posZero_negOne hσR hσ'R hoth (by omega) hn)
      · obtain ⟨M₂, hM₁, hM₂⟩ := ih₂ (by omega) (by omega)
        have h1 : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1]
        exact ⟨.and (U₁.subst σ).toCL2 M₂, .and_right hM₁, .and_right hM₂⟩
  | or U₁ U₂ ih₁ ih₂ =>
      simp only [Formula.posCount_or, Formula.negCount_or] at hp1 hn1
      simp only [Formula.subst_or, Formula.toCL2_or]
      by_cases hp : U₁.posCount R = 1 <;> by_cases hn : U₁.negCount R = 1
      · obtain ⟨M₁, hM₁, hM₂⟩ := ih₁ hp hn
        have h2 : U₂.subst σ' = U₂.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h2]
        exact ⟨.or M₁ (U₂.subst σ).toCL2, .or_left hM₁, .or_left hM₂⟩
      · refine ⟨.or (U₁.subst σ').toCL2 (U₂.subst σ).toCL2, ?_, ?_⟩
        · exact .or_left (replaceOne_of_posOne_negZero hσR hσ'R hoth hp (by omega))
        · exact .or_right (replaceOne_of_posZero_negOne hσR hσ'R hoth (by omega) (by omega))
      · refine ⟨.or (U₁.subst σ).toCL2 (U₂.subst σ').toCL2, ?_, ?_⟩
        · exact .or_right (replaceOne_of_posOne_negZero hσR hσ'R hoth (by omega) (by omega))
        · exact .or_left (replaceOne_of_posZero_negOne hσR hσ'R hoth (by omega) hn)
      · obtain ⟨M₂, hM₁, hM₂⟩ := ih₂ (by omega) (by omega)
        have h1 : U₁.subst σ' = U₁.subst σ := subst_eq_of_zero_counts hoth (by omega) (by omega)
        rw [h1]
        exact ⟨.or (U₁.subst σ).toCL2 M₂, .or_right hM₁, .or_right hM₂⟩

private theorem elementarization_of_isElementary (F : Formula Gen Elem) (hF : F.IsElementary) :
    F.toCL2.elementarization = F := by
  induction F with
  | top | bot | elemLit _ _ => simp
  | genLit _ _ => exact False.elim (Formula.not_isElementary_genLit _ _ hF)
  | and F₁ F₂ ih₁ ih₂ =>
      rw [Formula.isElementary_and_iff] at hF
      simp [ih₁ hF.1, ih₂ hF.2]
  | or F₁ F₂ ih₁ ih₂ =>
      rw [Formula.isElementary_or_iff] at hF
      simp [ih₁ hF.1, ih₂ hF.2]

private theorem isElementary_neg {F : Formula Gen Elem} (hF : F.IsElementary) :
    F.neg.IsElementary := by
  induction F with
  | top => simp
  | bot => simp
  | elemLit b a => simp
  | genLit _ _ => exact False.elim (Formula.not_isElementary_genLit _ _ hF)
  | and F₁ F₂ ih₁ ih₂ =>
      rw [Formula.isElementary_and_iff] at hF
      rw [Formula.neg_and, Formula.isElementary_or_iff]
      exact ⟨ih₁ hF.1, ih₂ hF.2⟩
  | or F₁ F₂ ih₁ ih₂ =>
      rw [Formula.isElementary_or_iff] at hF
      rw [Formula.neg_or, Formula.isElementary_and_iff]
      exact ⟨ih₁ hF.1, ih₂ hF.2⟩

private theorem stable_of_no_married_gen [DecidableEq Gen]
    {T : Formula Gen Elem} {σ : Subst Gen Elem}
    (hTtaut : ∀ M : Model Gen Elem, T.eval M = true)
    (hno : ∀ R : Gen, ¬ (T.posCount R > 0 ∧ T.negCount R > 0 ∧ ¬ (σ R).IsElementary)) :
    (T.subst σ).toCL2.Stable := by
  classical
  rw [CL2Formula.stable_iff]
  intro M
  let M' : Model Gen Elem :=
    ⟨fun R ↦
      if (σ R).IsElementary then (σ R).eval M
      else if 0 < T.posCount R then false
      else true, M.elem⟩
  have hev : ∀ U : Formula Gen Elem,
      (∀ R, 0 < U.posCount R → ¬ (σ R).IsElementary → M'.gen R = false) →
      (∀ R, 0 < U.negCount R → ¬ (σ R).IsElementary → M'.gen R = true) →
      U.eval M' = true →
      (U.subst σ).toCL2.elementarization.eval M = true := by
    intro U
    induction U with
    | top => intro _ _ _; simp
    | bot => intro _ _ h; simp at h
    | elemLit b a => intro _ _ h; cases b <;> simpa [M'] using h
    | genLit b R =>
        intro hpos hneg h
        by_cases hEl : (σ R).IsElementary
        · cases b
          · simp only [Formula.subst_genLit_false,
              elementarization_of_isElementary _ (isElementary_neg hEl), Formula.eval_neg]
            simpa [M', hEl] using h
          · simp only [Formula.subst_genLit_true, elementarization_of_isElementary _ hEl]
            simpa [M', hEl] using h
        · cases b
          · have h1 := hneg R (by simp) hEl
            simp [h1] at h
          · have h1 := hpos R (by simp) hEl
            simp [h1] at h
    | and U₁ U₂ ih₁ ih₂ =>
        intro hpos hneg h
        simp only [Formula.eval_and, Bool.and_eq_true] at h
        simp only [Formula.subst_and, Formula.toCL2_and, CL2Formula.elementarization_and,
          Formula.eval_and, Bool.and_eq_true]
        refine ⟨ih₁ (fun R hR ↦ hpos R (by simp; omega))
          (fun R hR ↦ hneg R (by simp; omega)) h.1,
          ih₂ (fun R hR ↦ hpos R (by simp; omega))
          (fun R hR ↦ hneg R (by simp; omega)) h.2⟩
    | or U₁ U₂ ih₁ ih₂ =>
        intro hpos hneg h
        simp only [Formula.eval_or, Bool.or_eq_true] at h
        simp only [Formula.subst_or, Formula.toCL2_or, CL2Formula.elementarization_or,
          Formula.eval_or, Bool.or_eq_true]
        exact h.imp
          (ih₁ (fun R hR ↦ hpos R (by simp; omega)) (fun R hR ↦ hneg R (by simp; omega)))
          (ih₂ (fun R hR ↦ hpos R (by simp; omega)) (fun R hR ↦ hneg R (by simp; omega)))
  refine hev T (fun R hR hnotEl ↦ ?_) (fun R hR hnotEl ↦ ?_) (hTtaut M')
  · simp [M', hnotEl, hR]
  · have hpos0 : ¬ (0 < T.posCount R) := fun hp ↦ hno R ⟨hp, hR, hnotEl⟩
    simp [M', hnotEl, hpos0]

private theorem cl2_provable_of_normal_atomic [DecidableEq Gen] [Infinite Elem]
    {T : Formula Gen Elem} (hTnorm : (Cirquent.ofFormula T).IsNormalBinary)
    (hTtaut : ∀ M : Model Gen Elem, T.eval M = true) :
    ∀ (σ : Subst Gen Elem), Formula.IsAtomicSubst σ → Provable (T.subst σ).toCL2 := by
  classical
  let marriedGen : Subst Gen Elem → Finset Gen :=
    fun σ ↦ T.genAtoms.filter (fun R ↦ T.posCount R = 1 ∧ T.negCount R = 1 ∧ ¬ (σ R).IsElementary)
  suffices ∀ n (σ : Subst Gen Elem), (marriedGen σ).card = n →
      Formula.IsAtomicSubst σ → Provable (T.subst σ).toCL2 from
    fun σ hσ ↦ this (marriedGen σ).card σ rfl hσ
  intro n
  induction n with
  | zero =>
      intro σ hcard _
      refine Provable.rule_a ?_ (fun H hstep ↦
        False.elim (not_surfaceChandStep_toCL2 (T.subst σ) H hstep))
      refine stable_of_no_married_gen hTtaut (fun R ⟨hp, hn, hnotEl⟩ ↦ ?_)
      have hTnormR := (Cirquent.isNormalBinary_iff (Cirquent.ofFormula T)).mp hTnorm R
      simp only [Cirquent.posCount_ofFormula, Cirquent.negCount_ofFormula] at hTnormR
      have hmem : R ∈ marriedGen σ := by
        simp only [marriedGen, Finset.mem_filter, Formula.mem_genAtoms_iff, Formula.genCount_eq_add]
        exact ⟨by omega, by omega, by omega, hnotEl⟩
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty R hmem
  | succ m ih =>
      intro σ hcard hσ_at
      obtain ⟨R, hRmem⟩ := Finset.card_pos.mp (by omega : 0 < (marriedGen σ).card)
      have hRspec := hRmem
      simp only [marriedGen, Finset.mem_filter] at hRspec
      obtain ⟨_, hRp1, hRn1, hnotEl⟩ := hRspec
      have hσR_ex : ∃ Q : Gen, σ R = .genLit true Q := by
        have hat := (Formula.isAtomicSubst_iff σ).mp hσ_at R
        cases hσR : σ R with
        | top => exact False.elim (hnotEl (by rw [hσR]; exact Formula.isElementary_top))
        | bot => exact False.elim (hnotEl (by rw [hσR]; exact Formula.isElementary_bot))
        | elemLit b p =>
            exact False.elim (hnotEl (by rw [hσR]; exact Formula.isElementary_elemLit b p))
        | genLit b Q =>
            cases b
            · rw [hσR] at hat; exact False.elim (Formula.not_isAtom_genLit_false Q hat)
            · exact ⟨Q, rfl⟩
        | and F₁ F₂ => rw [hσR] at hat; exact False.elim (Formula.not_isAtom_and F₁ F₂ hat)
        | or F₁ F₂ => rw [hσR] at hat; exact False.elim (Formula.not_isAtom_or F₁ F₂ hat)
      obtain ⟨Q, hσR⟩ := hσR_ex
      obtain ⟨r, hrnot⟩ := Infinite.exists_notMem_finset (T.subst σ).elemAtoms
      let σ' : Subst Gen Elem := fun X ↦ if X = R then .elemLit true r else σ X
      have hσ'_at : Formula.IsAtomicSubst σ' := by
        rw [Formula.isAtomicSubst_iff]
        intro X; simp only [σ']; split_ifs
        · exact Formula.isAtom_elemLit_true r
        · exact (Formula.isAtomicSubst_iff σ).mp hσ_at X
      have hmar_eq : marriedGen σ' = (marriedGen σ).erase R := by
        ext X
        simp only [marriedGen, Finset.mem_erase, Finset.mem_filter]
        by_cases hXR : X = R
        · subst hXR; simp [σ']
        · simp [σ', hXR]
      have hcard' : (marriedGen σ').card = m := by
        rw [hmar_eq, Finset.card_erase_of_mem hRmem]; omega
      have hprov' : Provable (T.subst σ').toCL2 := ih σ' hcard' hσ'_at
      have hstep : RuleCStep Q r (T.subst σ).toCL2 (T.subst σ').toCL2 := by
        rw [ruleCStep_iff]
        refine ⟨?_, replacePair_of_posOne_negOne hσR (by simp [σ'])
          (fun X hXR ↦ by simp [σ', hXR]) hRp1 hRn1⟩
        rw [elemOccurs_iff_mem_elemAtoms, CL2Formula.elemAtoms_toCL2]
        exact hrnot
      exact Provable.rule_c hstep hprov'

/-- **Lemma 9** (`main.tex:705-794`): A **CL6**-formula `F` is provable in **CL2** if and only
if `Cirquent.ofFormula F` is an instance of a binary tautology. -/
theorem lemma_9 [DecidableEq Gen] [Infinite Gen] [Infinite Elem] (F : Formula Gen Elem) :
    Provable F.toCL2 ↔ (Cirquent.ofFormula F).IsInstanceOfBinaryTautology := by
  classical
  constructor
  · intro hprov
    obtain ⟨T, σ, hTbin, hTtaut, _, hsub⟩ :=
      isInstanceOfBinaryTautology_of_cl2_provable_aux hprov F ∅ rfl (by simp)
    exact (Cirquent.isInstanceOfBinaryTautology_iff _).mpr
      ⟨Cirquent.ofFormula T, hTbin, (Cirquent.isTautology_ofFormula_iff T).mpr hTtaut,
        (Cirquent.isInstance_iff _ _).mpr ⟨σ, by simp [hsub]⟩⟩
  · intro hinst
    obtain ⟨T, σ, hTnorm, hTtaut, hσ_at, rfl⟩ :=
      (CL6.formula_isInstanceOfBinaryTautology_iff_normal_atomic F).mp hinst
    exact cl2_provable_of_normal_atomic hTnorm hTtaut σ hσ_at

end CL2

end Papers.arxiv_1106_2272

end
