module

public import Papers.arxiv_1106_4853.CategoryAut

/-!
# Verbal Operations, Derived Algebras, and Strongly Stable Automorphisms

This module formalizes Sections 2 and 4 (Lemma 3 and composition of strongly stable automorphisms)
of A. Tsurkov, *Automorphic Equivalence of Linear Algebras* (`arXiv:1106.4853v2`,
https://arxiv.org/abs/1106.4853, public domain):

1. Word families (`WordFamily V`), verbal operations (`verbalOp`), derived verbal algebras
   `VerbalAlgebra W H hH`, `verbalHom`, admissible word families (`IsAdmissibleWordFamily`,
   `admissibleIso`), language homomorphisms (`IsLangHom`), bijection families (`BijectionFamily`,
   `IsAdmissibleBijectionFamily`), the correspondences `stronglyStableEquivBijectionFamily`,
   `bijectionFamilyEquivWordFamily`, and `stronglyStableEquivWordFamily`, and the composition laws
   `stronglyStableEquivBijectionFamily_apply_mul` and `stronglyStableEquivWordFamily_mul_word_eq`.
2. Preservation of varieties under admissible verbal operations
   (`verbalAlgebra_models_of_admissible`), homomorphism lifting (`homVerbalEquiv`,
   `homOfVerbalAlgebraHom`), and the Plotkin–Zhitomirski criterion for when a strongly stable
   automorphism is inner (`isInnerAut_stronglyStable_iff`).

## Main declarations

- `WordFamily`, `verbalOp`, `VerbalAlgebra`, `verbalHom`, `IsAdmissibleWordFamily`,
  `admissibleIso`, `admissibleIso_finGen`, `IsLangHom`, `BijectionFamily`,
  `IsAdmissibleBijectionFamily`
- `stronglyStableEquivBijectionFamily`, `bijectionFamilyEquivWordFamily`,
  `stronglyStableEquivWordFamily`, `stronglyStableEquivBijectionFamily_apply_mul`,
  `stronglyStableEquivWordFamily_mul_word_eq`
- `verbalAlgebra_models_of_admissible`, `homVerbalEquiv`, `homOfVerbalAlgebraHom`,
  `isInnerAut_stronglyStable_iff`

## Source correspondence

All references are to `main.tex`:
- Section 2 (`\label{operations}`, `\label{autom_bijections}`, `\label{der_veb_opr}`,
  lines 252–357): `WordFamily`, `verbalOp`, `VerbalAlgebra`, `verbalHom`,
  `IsAdmissibleWordFamily`, `admissibleIso`, `IsLangHom`, `IsAdmissibleBijectionFamily`,
  `stronglyStableEquivBijectionFamily`, `bijectionFamilyEquivWordFamily`,
  `stronglyStableEquivWordFamily`.
- Section 4 (Plotkin–Zhitomirski Lemma 3, lines 898–905; Proposition 4.2 (`\label{str_stb_group}`),
  lines 1096–1148): `isInnerAut_stronglyStable_iff`,
  `stronglyStableEquivBijectionFamily_apply_mul`, `stronglyStableEquivWordFamily_mul_word_eq`.
- Section 3 & Section 5 verbal lifting (`verbalAlgebra_models_of_admissible`, `homVerbalEquiv`,
  `homOfVerbalAlgebraHom`, lines 551–556, 1213, 1231–1240).
-/

@[expose] public section

universe u v w w'

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

/-! ### 1. Verbal Operations, Derived Algebras, and Admissible Word Families -/

section VerbalOperations

variable {L : Language.{u, 0}}

/-- A word family $W = \{w_\omega \mid \omega \in \Omega\}$ (condition Op1), associating to each
`n`-ary function symbol `ω : L.Functions n` an element `W ω` of
`(FreeAlgObj.ofRange V n).carrier`. -/
abbrev WordFamily (V : L.Variety) : Type u :=
  ∀ {n : ℕ}, L.Functions n → (FreeAlgObj.ofRange V n).carrier

/-- A family of carrier bijections `s X : X.carrier ≃ X.carrier` over all `X : FreeAlgObj V`. -/
abbrev BijectionFamily (V : L.Variety) : Type u :=
  ∀ X : FreeAlgObj V, X.carrier ≃ X.carrier

variable {V : L.Variety}

/-- The `n`-ary verbal operation $w_H^\ast : H^n \to H$ induced on a `V`-model `H` by a word
`w : (FreeAlgObj.ofRange V n).carrier`. -/
def verbalOp {n : ℕ} (w : (FreeAlgObj.ofRange V n).carrier) {H : Type w} [L.Structure H]
    (hH : V.Models H) (h : Fin n → H) : H :=
  FreeAlgObj.finLift V n hH h w

/-- Definitional equality for `verbalOp`. -/
theorem verbalOp_def {n : ℕ} (w : (FreeAlgObj.ofRange V n).carrier) {H : Type w} [L.Structure H]
    (hH : V.Models H) (h : Fin n → H) :
    verbalOp w hH h = FreeAlgObj.finLift V n hH h w := rfl

@[simp, grind =] theorem verbalOp_finGen {n : ℕ} (i : Fin n) {H : Type w} [L.Structure H]
    (hH : V.Models H) (h : Fin n → H) :
    verbalOp (FreeAlgObj.finGen V n i) hH h = h i :=
  FreeAlgObj.finLift_finGen V n hH h i

/-- Every `L`-homomorphism between `V`-models commutes with every verbal operation `verbalOp w`. -/
theorem map_verbalOp {n : ℕ} (w : (FreeAlgObj.ofRange V n).carrier)
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (hA : V.Models A) (hB : V.Models B) (α : A →[L] B) (h : Fin n → A) :
    α (verbalOp w hA h) = verbalOp w hB (α ∘ h) := by
  have hcomp : α.comp (FreeAlgObj.finLift V n hA h) = FreeAlgObj.finLift V n hB (α ∘ h) :=
    FreeAlgObj.finHom_ext fun i ↦ by simp
  exact DFunLike.congr_fun hcomp w

@[simp] theorem verbalOp_funMap_finGen {n : ℕ} (ω : L.Functions n)
    {H : Type w} [L.Structure H] (hH : V.Models H) (h : Fin n → H) :
    verbalOp (Structure.funMap ω (FreeAlgObj.finGen V n)) hH h = Structure.funMap ω h := by
  rw [verbalOp_def, (FreeAlgObj.finLift V n hH h).map_fun]
  exact congrArg (Structure.funMap ω) (funext fun i ↦ FreeAlgObj.finLift_finGen V n hH h i)

/-- The derived verbal `L`-algebra $H_W^\ast$ on the carrier of a `V`-model `H`, interpreting each
function symbol `ω` via `verbalOp (W ω) hH`. -/
structure VerbalAlgebra (W : WordFamily V) (H : Type w) [L.Structure H]
    (hH : V.Models H) : Type w where
  /-- Underlying element of `H`. -/
  ofVerbal : H

namespace VerbalAlgebra

/-- Extensionality for elements of `VerbalAlgebra W H hH`. -/
@[ext] theorem ext {W : WordFamily V} {H : Type w} [L.Structure H] {hH : V.Models H}
    {a b : VerbalAlgebra W H hH} (h : a.ofVerbal = b.ofVerbal) : a = b := by
  cases a; cases b; exact congrArg VerbalAlgebra.mk h

/-- Wrap an element `a : H` as an element of `VerbalAlgebra W H hH`. -/
def toVerbal (W : WordFamily V) {H : Type w} [L.Structure H] (hH : V.Models H) (a : H) :
    VerbalAlgebra W H hH := ⟨a⟩

@[simp, grind =] theorem ofVerbal_toVerbal (W : WordFamily V) {H : Type w} [L.Structure H]
    (hH : V.Models H) (a : H) : (toVerbal W hH a).ofVerbal = a := rfl

@[simp, grind =] theorem toVerbal_ofVerbal (W : WordFamily V) {H : Type w} [L.Structure H]
    (hH : V.Models H) (a : VerbalAlgebra W H hH) : toVerbal W hH a.ofVerbal = a := rfl

/-- Canonical `L`-structure on `VerbalAlgebra W H hH` interpreting `ω` via `verbalOp (W ω) hH`. -/
instance instStructure (W : WordFamily V) (H : Type w) [L.Structure H] (hH : V.Models H) :
    L.Structure (VerbalAlgebra W H hH) where
  funMap {_} ω x := ⟨verbalOp (W ω) hH (fun i ↦ (x i).ofVerbal)⟩
  RelMap {_} r x := Structure.RelMap r (fun i ↦ (x i).ofVerbal)

@[simp, grind =] theorem funMap_apply {W : WordFamily V} {H : Type w} [L.Structure H]
    (hH : V.Models H) {n : ℕ} (ω : L.Functions n) (x : Fin n → VerbalAlgebra W H hH) :
    (Structure.funMap ω x).ofVerbal = verbalOp (W ω) hH (fun i ↦ (x i).ofVerbal) := rfl

@[simp, grind =] theorem relMap_iff {W : WordFamily V} {H : Type w} [L.Structure H]
    (hH : V.Models H) {n : ℕ} (r : L.Relations n) (x : Fin n → VerbalAlgebra W H hH) :
    Structure.RelMap r x ↔ Structure.RelMap r (fun i ↦ (x i).ofVerbal) := Iff.rfl

end VerbalAlgebra

/-- Any `L`-homomorphism `α : A →[L] B` between `V`-models induces an `L`-homomorphism
`VerbalAlgebra W A hA →[L] VerbalAlgebra W B hB` with the same underlying function. -/
def verbalHom (W : WordFamily V) {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (hA : V.Models A) (hB : V.Models B) (α : A →[L] B) :
    VerbalAlgebra W A hA →[L] VerbalAlgebra W B hB where
  toFun a := ⟨α a.ofVerbal⟩
  map_fun' {_} ω x := VerbalAlgebra.ext (map_verbalOp (W ω) hA hB α (fun i ↦ (x i).ofVerbal))
  map_rel' {_} r x hr := α.map_rel r (fun i ↦ (x i).ofVerbal) hr

@[simp, grind =] theorem verbalHom_ofVerbal (W : WordFamily V) {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (hA : V.Models A) (hB : V.Models B)
    (α : A →[L] B) (a : VerbalAlgebra W A hA) :
    (verbalHom W hA hB α a).ofVerbal = α a.ofVerbal := rfl

@[simp] theorem verbalHom_id (W : WordFamily V) {A : Type w} [L.Structure A] (hA : V.Models A) :
    verbalHom W hA hA (Hom.id L A) = Hom.id L (VerbalAlgebra W A hA) :=
  Hom.ext fun _ ↦ rfl

theorem verbalHom_comp (W : WordFamily V) {A : Type w} {B : Type w'} {C : Type*}
    [L.Structure A] [L.Structure B] [L.Structure C]
    (hA : V.Models A) (hB : V.Models B) (hC : V.Models C)
    (β : B →[L] C) (α : A →[L] B) :
    verbalHom W hA hC (β.comp α) = (verbalHom W hB hC β).comp (verbalHom W hA hB α) :=
  Hom.ext fun _ ↦ rfl

/-- A word family `W : WordFamily V` is *admissible* (condition Op2) if every finitely generated
free algebra $F(X)$ admits an `L`-isomorphism `X.carrier ≃[L] VerbalAlgebra W X.carrier X.models`
fixing the generators `X.gen x`. -/
def IsAdmissibleWordFamily (W : WordFamily V) : Prop :=
  ∀ X : FreeAlgObj V,
    ∃ σ : X.carrier ≃[L] VerbalAlgebra W X.carrier X.models,
      ∀ x : X.vars, (σ (X.gen x)).ofVerbal = X.gen x

/-- Definitional equality for `IsAdmissibleWordFamily`. -/
theorem isAdmissibleWordFamily_def (W : WordFamily V) :
    IsAdmissibleWordFamily W =
      ∀ X : FreeAlgObj V,
        ∃ σ : X.carrier ≃[L] VerbalAlgebra W X.carrier X.models,
          ∀ x : X.vars, (σ (X.gen x)).ofVerbal = X.gen x := rfl

/-- Any two `L`-isomorphisms `X.carrier ≃[L] VerbalAlgebra W X.carrier X.models` fixing all
generators `X.gen x` coincide. -/
theorem admissibleIso_unique {W : WordFamily V} {X : FreeAlgObj V}
    {σ₁ σ₂ : X.carrier ≃[L] VerbalAlgebra W X.carrier X.models}
    (h₁ : ∀ x : X.vars, (σ₁ (X.gen x)).ofVerbal = X.gen x)
    (h₂ : ∀ x : X.vars, (σ₂ (X.gen x)).ofVerbal = X.gen x) : σ₁ = σ₂ := by
  apply Language.Equiv.ext
  have hhom : σ₁.toHom = σ₂.toHom :=
    FreeAlgObj.hom_ext fun x ↦ VerbalAlgebra.ext ((h₁ x).trans (h₂ x).symm)
  exact fun a ↦ DFunLike.congr_fun hhom a

/-- The unique generator-fixing `L`-isomorphism `X.carrier ≃[L] VerbalAlgebra W X.carrier X.models`
for an admissible word family `W`. -/
noncomputable def admissibleIso {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    (X : FreeAlgObj V) : X.carrier ≃[L] VerbalAlgebra W X.carrier X.models :=
  Classical.choose (hW X)

@[simp] theorem admissibleIso_gen {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    (X : FreeAlgObj V) (x : X.vars) : (admissibleIso hW X (X.gen x)).ofVerbal = X.gen x :=
  Classical.choose_spec (hW X) x

@[simp] theorem admissibleIso_finGen {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    (n : ℕ) (i : Fin n) :
    (admissibleIso hW (FreeAlgObj.ofRange V n) (FreeAlgObj.finGen V n i)).ofVerbal =
      FreeAlgObj.finGen V n i :=
  admissibleIso_gen hW (FreeAlgObj.ofRange V n) _

@[simp] theorem admissibleIso_symm_toVerbal_gen {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    (X : FreeAlgObj V) (x : X.vars) :
    (admissibleIso hW X).symm ⟨X.gen x⟩ = X.gen x := by
  apply (admissibleIso hW X).injective
  ext
  simp

theorem admissibleIso_eq_of_gen {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    {X : FreeAlgObj V} {σ : X.carrier ≃[L] VerbalAlgebra W X.carrier X.models}
    (hσ : ∀ x : X.vars, (σ (X.gen x)).ofVerbal = X.gen x) : σ = admissibleIso hW X :=
  admissibleIso_unique hσ (admissibleIso_gen hW X)

/-- A map `f : A → B` between `L`-structures preserves every function symbol of `L`. -/
def IsLangHom (L : Language.{u, 0}) {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] (f : A → B) : Prop :=
  ∀ (n : ℕ) (ω : L.Functions n) (x : Fin n → A),
    f (Structure.funMap ω x) = Structure.funMap ω (f ∘ x)

/-- Definitional equality for `IsLangHom`. -/
theorem isLangHom_def {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] (f : A → B) :
    IsLangHom L f = ∀ (n : ℕ) (ω : L.Functions n) (x : Fin n → A),
      f (Structure.funMap ω x) = Structure.funMap ω (f ∘ x) := rfl

/-- Upgrade a function-symbol-preserving map over an algebraic language to an `L`-homomorphism. -/
def IsLangHom.toHom [L.IsAlgebraic] {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    {f : A → B} (hf : IsLangHom L f) : A →[L] B where
  toFun := f
  map_fun' {n} ω x := hf n ω x
  map_rel' {_} r := isEmptyElim r

@[simp] theorem IsLangHom.toHom_apply [L.IsAlgebraic] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {f : A → B} (hf : IsLangHom L f) (a : A) :
    hf.toHom a = f a := rfl

/-- A family of bijections `s X : X.carrier ≃ X.carrier` is *admissible* (conditions B1–B2) if
conjugating morphisms of `FreeAlgObj V` forward and backward by `s` gives `L`-homomorphisms and
each `s X` fixes every generator `X.gen x`. -/
def IsAdmissibleBijectionFamily (s : BijectionFamily V) : Prop :=
  (∀ {A B : FreeAlgObj V} (α : A ⟶ B),
    IsLangHom L (fun a : A.carrier ↦ s B (α.hom ((s A).symm a))) ∧
    IsLangHom L (fun a : A.carrier ↦ (s B).symm (α.hom (s A a)))) ∧
  (∀ (X : FreeAlgObj V) (x : X.vars), s X (X.gen x) = X.gen x)

/-- Definitional equality for `IsAdmissibleBijectionFamily`. -/
theorem isAdmissibleBijectionFamily_def (s : BijectionFamily V) :
    IsAdmissibleBijectionFamily s =
      ((∀ {A B : FreeAlgObj V} (α : A ⟶ B),
        IsLangHom L (fun a : A.carrier ↦ s B (α.hom ((s A).symm a))) ∧
        IsLangHom L (fun a : A.carrier ↦ (s B).symm (α.hom (s A a)))) ∧
      (∀ (X : FreeAlgObj V) (x : X.vars), s X (X.gen x) = X.gen x)) := rfl

end VerbalOperations

/-! ### 2. Bijections between $\mathfrak{S}$, Admissible Bijections, and Admissible Words -/

section Bijections

variable {L : Language.{u, 0}}

/-- Object-identity witness for a strongly stable automorphism `Φ : stronglyStableSubgroup V`. -/
theorem stronglyStable_obj {V : L.Variety} (Φ : stronglyStableSubgroup V)
    (X : FreeAlgObj V) : Φ.1.toFunctor.obj X = X :=
  (mem_stronglyStableSubgroup.mp Φ.2).choose X

/-- Object-identity witness for the inverse functor of `Φ : stronglyStableSubgroup V`. -/
theorem stronglyStable_invObj {V : L.Variety} (Φ : stronglyStableSubgroup V)
    (X : FreeAlgObj V) : Φ.1.invFunctor.obj X = X := by
  have h := Φ.1.inv_obj_obj X
  rwa [stronglyStable_obj Φ X] at h

/-- Conjugated action of `Φ : stronglyStableSubgroup V` on a morphism `α : D ⟶ F`, yielding a
morphism `D ⟶ F` with the same source and target. -/
noncomputable def stronglyStableConjAct {V : L.Variety} (Φ : stronglyStableSubgroup V)
    {D F : FreeAlgObj V} (α : D ⟶ F) : D ⟶ F :=
  eqToHom (stronglyStable_obj Φ D).symm ≫ Φ.1.toFunctor.map α ≫
    eqToHom (stronglyStable_obj Φ F)

/-- Conjugated action of `Φ.1.invFunctor` on a morphism `α : D ⟶ F`. -/
noncomputable def stronglyStableConjActInv {V : L.Variety} (Φ : stronglyStableSubgroup V)
    {D F : FreeAlgObj V} (α : D ⟶ F) : D ⟶ F :=
  eqToHom (stronglyStable_invObj Φ D).symm ≫ Φ.1.invFunctor.map α ≫
    eqToHom (stronglyStable_invObj Φ F)

private theorem stronglyStableConjAct_comp {V : L.Variety} (Φ : stronglyStableSubgroup V)
    {A B C : FreeAlgObj V} (f : A ⟶ B) (g : B ⟶ C) :
    stronglyStableConjAct Φ (f ≫ g) = stronglyStableConjAct Φ f ≫ stronglyStableConjAct Φ g := by
  simp [stronglyStableConjAct, Category.assoc]

private theorem stronglyStableConjAct_inv {V : L.Variety} (Φ : stronglyStableSubgroup V)
    {A B : FreeAlgObj V} (f : A ⟶ B) :
    stronglyStableConjActInv Φ (stronglyStableConjAct Φ f) = f := by
  have h1 := stronglyStable_obj Φ
  have h2 := stronglyStable_invObj Φ
  have hc : eqToHom (by simp [h1, h2] : (Φ.1.toFunctor ⋙ Φ.1.invFunctor).obj A = A).symm ≫
      (Φ.1.toFunctor ⋙ Φ.1.invFunctor).map f ≫
      eqToHom (by simp [h1, h2] : (Φ.1.toFunctor ⋙ Φ.1.invFunctor).obj B = B) =
      stronglyStableConjActInv Φ (stronglyStableConjAct Φ f) := by
    simp only [Functor.map_comp, eqToHom_map, Functor.comp_map, stronglyStableConjAct,
      stronglyStableConjActInv, Category.assoc]
    rw [← Category.assoc (eqToHom (h2 A).symm), eqToHom_trans, eqToHom_trans]
  have hcomp := Functor.congr_hom Φ.1.comp_inv f
  rw [← hc, hcomp]; simp [Category.assoc]

private theorem stronglyStableConjAct_actInv {V : L.Variety} (Φ : stronglyStableSubgroup V)
    {A B : FreeAlgObj V} (f : A ⟶ B) :
    stronglyStableConjAct Φ (stronglyStableConjActInv Φ f) = f := by
  have h1 := stronglyStable_invObj Φ
  have h2 := stronglyStable_obj Φ
  have hc : eqToHom (by simp [h1, h2] : (Φ.1.invFunctor ⋙ Φ.1.toFunctor).obj A = A).symm ≫
      (Φ.1.invFunctor ⋙ Φ.1.toFunctor).map f ≫
      eqToHom (by simp [h1, h2] : (Φ.1.invFunctor ⋙ Φ.1.toFunctor).obj B = B) =
      stronglyStableConjAct Φ (stronglyStableConjActInv Φ f) := by
    simp only [Functor.map_comp, eqToHom_map, Functor.comp_map, stronglyStableConjAct,
      stronglyStableConjActInv, Category.assoc]
    rw [← Category.assoc (eqToHom (h2 A).symm), eqToHom_trans, eqToHom_trans]
  have hcomp := Functor.congr_hom Φ.1.inv_comp f
  rw [← hc, hcomp]; simp [Category.assoc]

/-- Canonical bijection family $s_F^\Phi$ extracted from `Φ : stronglyStableSubgroup V` via
$s_F^\Phi(f) = \Phi(\alpha)(x)$ where $\alpha : F(x) \to F$ sends $x \mapsto f$. -/
noncomputable def stronglyStableToBijection {V : L.Variety}
    (Φ : stronglyStableSubgroup V) (X : FreeAlgObj V) : X.carrier ≃ X.carrier where
  toFun a := (stronglyStableConjAct Φ (FreeAlgObj.elemHom X a)).hom (FreeAlgObj.finGen V 1 0)
  invFun a := (stronglyStableConjActInv Φ (FreeAlgObj.elemHom X a)).hom (FreeAlgObj.finGen V 1 0)
  left_inv a := by
    dsimp only
    have heq : FreeAlgObj.elemHom X
        ((stronglyStableConjAct Φ (FreeAlgObj.elemHom X a)).hom (FreeAlgObj.finGen V 1 0)) =
        stronglyStableConjAct Φ (FreeAlgObj.elemHom X a) :=
      FreeAlgObj.mor_ext_fin fun i ↦ by fin_cases i; simp
    rw [heq, stronglyStableConjAct_inv, FreeAlgObj.elemHom_hom_finGen]
  right_inv a := by
    dsimp only
    have heq : FreeAlgObj.elemHom X
        ((stronglyStableConjActInv Φ (FreeAlgObj.elemHom X a)).hom (FreeAlgObj.finGen V 1 0)) =
        stronglyStableConjActInv Φ (FreeAlgObj.elemHom X a) :=
      FreeAlgObj.mor_ext_fin fun i ↦ by fin_cases i; simp
    rw [heq, stronglyStableConjAct_actInv, FreeAlgObj.elemHom_hom_finGen]

private theorem stronglyStableToBijection_unique {V : L.Variety}
    (Φ : stronglyStableSubgroup V)
    {hobj : ∀ X : FreeAlgObj V, Φ.1.toFunctor.obj X = X}
    {s : BijectionFamily V}
    (hs : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (eqToHom (hobj D).symm ≫ Φ.1.toFunctor.map α ≫ eqToHom (hobj F)).hom d =
        s F (α.hom ((s D).symm d)))
    (hgen : ∀ (X : FreeAlgObj V) (x : X.vars), s X (X.gen x) = X.gen x) :
    stronglyStableToBijection Φ = s := by
  ext X a
  change (stronglyStableConjAct Φ (FreeAlgObj.elemHom X a)).hom (FreeAlgObj.finGen V 1 0) = s X a
  have hcongr : stronglyStableConjAct Φ (FreeAlgObj.elemHom X a) =
      eqToHom (hobj (FreeAlgObj.ofRange V 1)).symm ≫
        Φ.1.toFunctor.map (FreeAlgObj.elemHom X a) ≫ eqToHom (hobj X) := rfl
  rw [hcongr, hs]
  have hfix : (s (FreeAlgObj.ofRange V 1)).symm (FreeAlgObj.finGen V 1 0) =
      FreeAlgObj.finGen V 1 0 :=
    (s (FreeAlgObj.ofRange V 1)).symm_apply_eq.mpr
      (hgen (FreeAlgObj.ofRange V 1) (FreeAlgObj.rangeEquiv V 1 0)).symm
  rw [hfix, FreeAlgObj.elemHom_hom_finGen]

private theorem stronglyStableToBijection_spec {V : L.Variety}
    (Φ : stronglyStableSubgroup V) :
    (∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (stronglyStableConjAct Φ α).hom d =
        stronglyStableToBijection Φ F (α.hom ((stronglyStableToBijection Φ D).symm d))) ∧
    (∀ (X : FreeAlgObj V) (x : X.vars),
      stronglyStableToBijection Φ X (X.gen x) = X.gen x) := by
  obtain ⟨hobj, s, hs, hgen⟩ := mem_stronglyStableSubgroup.mp Φ.2
  have heq := stronglyStableToBijection_unique Φ hs hgen
  refine ⟨fun {D F} α d ↦ ?_, fun X x ↦ ?_⟩
  · have hact : stronglyStableConjAct Φ α =
        eqToHom (hobj D).symm ≫ Φ.1.toFunctor.map α ≫ eqToHom (hobj F) := rfl
    rw [hact, hs, heq]
  · rw [heq, hgen]

theorem stronglyStableToBijection_inv {V : L.Variety} (Φ : stronglyStableSubgroup V)
    (X : FreeAlgObj V) :
    stronglyStableToBijection Φ⁻¹ X = (stronglyStableToBijection Φ X).symm := by
  obtain ⟨hs, hgen⟩ := stronglyStableToBijection_spec Φ
  have hsInv : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (eqToHom (stronglyStable_invObj Φ D).symm ≫ Φ⁻¹.1.toFunctor.map α ≫
        eqToHom (stronglyStable_invObj Φ F)).hom d =
        (stronglyStableToBijection Φ F).symm
          (α.hom (((stronglyStableToBijection Φ D).symm).symm d)) := by
    intro D F α d
    let β : D ⟶ F := stronglyStableConjActInv Φ α
    have hβ : stronglyStableConjAct Φ β = α := stronglyStableConjAct_actInv Φ α
    have hact := hs β (stronglyStableToBijection Φ D d)
    rw [hβ] at hact
    simpa [β, stronglyStableConjActInv] using
      (congrArg (stronglyStableToBijection Φ F).symm hact).symm
  have hgenInv : ∀ (Y : FreeAlgObj V) (y : Y.vars),
      (stronglyStableToBijection Φ Y).symm (Y.gen y) = Y.gen y := fun Y y ↦
    (stronglyStableToBijection Φ Y).symm_apply_eq.mpr (hgen Y y).symm
  exact congrFun (stronglyStableToBijection_unique Φ⁻¹ hsInv hgenInv) X

/-- Word family $W$ constructed from a bijection family $s$ via
$w_\omega(x_0, \ldots, x_{n-1}) = s_{F_\omega}(\omega(x_0, \ldots, x_{n-1}))$. -/
def wordFamilyOfBijectionFamily {V : L.Variety} (s : BijectionFamily V) : WordFamily V :=
  fun {n} ω ↦ s (FreeAlgObj.ofRange V n) (Structure.funMap ω (FreeAlgObj.finGen V n))

variable [L.IsAlgebraic]

/-- Isomorphism $F(X) \simeq F(X)_W^\ast$ induced by an admissible bijection family `s`. -/
def equivOfBijectionFamily {V : L.Variety}
    (s : { s : BijectionFamily V // IsAdmissibleBijectionFamily s }) (X : FreeAlgObj V) :
    X.carrier ≃[L] VerbalAlgebra (wordFamilyOfBijectionFamily s.1) X.carrier X.models where
  toFun a := ⟨s.1 X a⟩
  invFun a := (s.1 X).symm a.ofVerbal
  left_inv a := (s.1 X).symm_apply_apply a
  right_inv a := VerbalAlgebra.ext ((s.1 X).apply_symm_apply a.ofVerbal)
  map_fun' := fun {n} ω a ↦ VerbalAlgebra.ext <| by
    let Fω := FreeAlgObj.ofRange V n
    let α : Fω ⟶ X := FreeAlgObj.ofHom (FreeAlgObj.finLift V n X.models a)
    let β : Fω ⟶ X :=
      FreeAlgObj.ofHom (FreeAlgObj.finLift V n X.models fun i ↦ s.1 X (a i))
    let γ : Fω.carrier →[L] X.carrier := IsLangHom.toHom (s.2.1 α).1
    have hγβ : γ = β.hom := FreeAlgObj.finHom_ext fun i ↦ by
      have hfix : (s.1 Fω).symm (FreeAlgObj.finGen V n i) = FreeAlgObj.finGen V n i :=
        (s.1 Fω).symm_apply_eq.mpr (s.2.2 Fω (FreeAlgObj.rangeEquiv V n i)).symm
      change s.1 X (α.hom ((s.1 Fω).symm (FreeAlgObj.finGen V n i))) =
        β.hom (FreeAlgObj.finGen V n i)
      rw [hfix]
      change s.1 X (FreeAlgObj.finLift V n X.models a (FreeAlgObj.finGen V n i)) =
        FreeAlgObj.finLift V n X.models (fun j ↦ s.1 X (a j)) (FreeAlgObj.finGen V n i)
      rw [FreeAlgObj.finLift_finGen, FreeAlgObj.finLift_finGen]
    have heval := DFunLike.congr_fun hγβ (wordFamilyOfBijectionFamily s.1 ω)
    change s.1 X (α.hom ((s.1 Fω).symm
        (s.1 Fω (Structure.funMap ω (FreeAlgObj.finGen V n))))) =
      verbalOp (wordFamilyOfBijectionFamily s.1 ω) X.models (fun i ↦ s.1 X (a i)) at heval
    rw [(s.1 Fω).symm_apply_apply, α.hom.map_fun] at heval
    have hfa : (α.hom ∘ FreeAlgObj.finGen V n) = a :=
      funext (FreeAlgObj.finLift_finGen V n X.models a)
    rwa [hfa] at heval
  map_rel' := fun {_} r _ ↦ isEmptyElim r

/-- Bijection between strongly stable automorphisms of `FreeAlgObj V` and admissible bijection
families. -/
noncomputable def stronglyStableEquivBijectionFamily (V : L.Variety) :
    stronglyStableSubgroup V ≃ { s : BijectionFamily V // IsAdmissibleBijectionFamily s } where
  toFun Φ := ⟨stronglyStableToBijection Φ, by
    obtain ⟨hs, hgen⟩ := stronglyStableToBijection_spec Φ
    obtain ⟨hsInv, _⟩ := stronglyStableToBijection_spec Φ⁻¹
    refine ⟨fun {A B} α ↦ ⟨?_, ?_⟩, hgen⟩
    · intro n ω x
      have hmap : ∀ a, stronglyStableToBijection Φ B
          (α.hom ((stronglyStableToBijection Φ A).symm a)) =
          (stronglyStableConjAct Φ α).hom a := fun a ↦ (hs α a).symm
      simp_rw [hmap]
      exact (stronglyStableConjAct Φ α).hom.map_fun ω x
    · intro n ω x
      have hmap : ∀ a, (stronglyStableToBijection Φ B).symm
          (α.hom (stronglyStableToBijection Φ A a)) =
          (stronglyStableConjAct Φ⁻¹ α).hom a := fun a ↦ by
        have ha : stronglyStableToBijection Φ A a =
            (stronglyStableToBijection Φ⁻¹ A).symm a := by
          rw [stronglyStableToBijection_inv]; rfl
        have hb : (stronglyStableToBijection Φ B).symm = stronglyStableToBijection Φ⁻¹ B :=
          (stronglyStableToBijection_inv Φ B).symm
        rw [ha, hb]
        exact (hsInv α a).symm
      simp_rw [hmap]
      exact (stronglyStableConjAct Φ⁻¹ α).hom.map_fun ω x⟩
  invFun s :=
    ⟨{ toFunctor :=
        { obj := fun X ↦ X
          map := fun {A B} α ↦ FreeAlgObj.ofHom (IsLangHom.toHom (s.2.1 α).1)
          map_id := fun X ↦ FreeAlgObj.mor_ext fun a ↦ by simp
          map_comp := fun {A B C} f g ↦ FreeAlgObj.mor_ext fun a ↦ by simp }
       invFunctor :=
        { obj := fun X ↦ X
          map := fun {A B} α ↦ FreeAlgObj.ofHom (IsLangHom.toHom (s.2.1 α).2)
          map_id := fun X ↦ FreeAlgObj.mor_ext fun a ↦ by simp
          map_comp := fun {A B C} f g ↦ FreeAlgObj.mor_ext fun a ↦ by simp }
       comp_inv := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B f ↦ by
         simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
           eqToHom_refl, Category.id_comp, Category.comp_id]
         exact FreeAlgObj.mor_ext fun a ↦ by simp
       inv_comp := CategoryTheory.Functor.ext (fun _ ↦ rfl) fun A B f ↦ by
         simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
           eqToHom_refl, Category.id_comp, Category.comp_id]
         exact FreeAlgObj.mor_ext fun a ↦ by simp },
      ⟨fun _ ↦ rfl, s.1, fun {D F} α d ↦ by simp, s.2.2⟩⟩
  left_inv Φ := by
    apply Subtype.ext
    apply CatAut.ext
    refine CategoryTheory.Functor.ext (fun X ↦ (stronglyStable_obj Φ X).symm) fun A B α ↦ ?_
    obtain ⟨hs, _⟩ := stronglyStableToBijection_spec Φ
    apply FreeAlgObj.mor_ext
    intro a
    change _ = (eqToHom (stronglyStable_obj Φ A).symm ≫ Φ.1.toFunctor.map α ≫
      eqToHom (stronglyStable_obj Φ B)).hom a
    exact (hs α a).symm
  right_inv s := by
    apply Subtype.ext
    refine (stronglyStableToBijection_unique _ (hobj := fun _ ↦ rfl)
      (fun {D F} α d ↦ by simp) s.2.2)

@[simp] theorem stronglyStableEquivBijectionFamily_apply_gen {V : L.Variety}
    (Φ : stronglyStableSubgroup V) (X : FreeAlgObj V) (x : X.vars) :
    (stronglyStableEquivBijectionFamily V Φ).1 X (X.gen x) = X.gen x :=
  (stronglyStableEquivBijectionFamily V Φ).2.2 X x

@[simp] theorem stronglyStableEquivBijectionFamily_symm_obj {V : L.Variety}
    (s : { s : BijectionFamily V // IsAdmissibleBijectionFamily s }) (X : FreeAlgObj V) :
    ((stronglyStableEquivBijectionFamily V).symm s).1.toFunctor.obj X = X := rfl

theorem stronglyStableEquivBijectionFamily_apply_act {V : L.Variety}
    (Φ : stronglyStableSubgroup V) {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier) :
    (eqToHom (stronglyStable_obj Φ D).symm ≫ Φ.1.toFunctor.map α ≫
      eqToHom (stronglyStable_obj Φ F)).hom d =
      (stronglyStableEquivBijectionFamily V Φ).1 F
        (α.hom (((stronglyStableEquivBijectionFamily V Φ).1 D).symm d)) :=
  (stronglyStableToBijection_spec Φ).1 α d

/-- Composition of strongly stable automorphisms composes their bijection families:
$s_F^{\Phi_2 \Phi_1} = s_F^{\Phi_2} \circ s_F^{\Phi_1}$. -/
theorem stronglyStableEquivBijectionFamily_apply_mul {V : L.Variety}
    (Φ₁ Φ₂ : stronglyStableSubgroup V) (X : FreeAlgObj V) :
    (stronglyStableEquivBijectionFamily V (Φ₂ * Φ₁)).1 X =
      ((stronglyStableEquivBijectionFamily V Φ₁).1 X).trans
        ((stronglyStableEquivBijectionFamily V Φ₂).1 X) := by
  have h1 := stronglyStable_obj Φ₁
  have h2 := stronglyStable_obj Φ₂
  have h12 : ∀ Y : FreeAlgObj V, (Φ₂ * Φ₁).1.toFunctor.obj Y = Y := fun Y ↦ by
    simp [h1, h2]
  have hs : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (eqToHom (h12 D).symm ≫ (Φ₂ * Φ₁).1.toFunctor.map α ≫ eqToHom (h12 F)).hom d =
        (((stronglyStableEquivBijectionFamily V Φ₁).1 F).trans
          ((stronglyStableEquivBijectionFamily V Φ₂).1 F))
          (α.hom ((((stronglyStableEquivBijectionFamily V Φ₁).1 D).trans
            ((stronglyStableEquivBijectionFamily V Φ₂).1 D)).symm d)) := by
    intro D F α d
    have hc : eqToHom (h12 D).symm ≫ (Φ₂ * Φ₁).1.toFunctor.map α ≫ eqToHom (h12 F) =
        eqToHom (h2 D).symm ≫ Φ₂.1.toFunctor.map (eqToHom (h1 D).symm ≫ Φ₁.1.toFunctor.map α ≫
          eqToHom (h1 F)) ≫ eqToHom (h2 F) := by
      simp only [Subgroup.coe_mul, CatAut.mul_toFunctor, Functor.map_comp, eqToHom_map,
        Functor.comp_map, Category.assoc]
      rw [← Category.assoc (eqToHom (h2 D).symm), eqToHom_trans, eqToHom_trans]
    rw [FreeAlgObj.congr_hom hc d, stronglyStableEquivBijectionFamily_apply_act Φ₂]
    rw [stronglyStableEquivBijectionFamily_apply_act Φ₁]
    rfl
  have hgen : ∀ (Y : FreeAlgObj V) (y : Y.vars),
      (((stronglyStableEquivBijectionFamily V Φ₁).1 Y).trans
        ((stronglyStableEquivBijectionFamily V Φ₂).1 Y)) (Y.gen y) = Y.gen y := fun Y y ↦ by
    simp
  exact congrFun (stronglyStableToBijection_unique (Φ₂ * Φ₁) hs hgen) X

@[simp] theorem stronglyStableEquivBijectionFamily_mul_apply {V : L.Variety}
    (Φ₁ Φ₂ : stronglyStableSubgroup V) (X : FreeAlgObj V) (a : X.carrier) :
    (stronglyStableEquivBijectionFamily V (Φ₂ * Φ₁)).1 X a =
      (stronglyStableEquivBijectionFamily V Φ₂).1 X
        ((stronglyStableEquivBijectionFamily V Φ₁).1 X a) := by
  rw [stronglyStableEquivBijectionFamily_apply_mul]; rfl

/-- Bijection between admissible bijection families and admissible word families. -/
noncomputable def bijectionFamilyEquivWordFamily (V : L.Variety) :
    { s : BijectionFamily V // IsAdmissibleBijectionFamily s } ≃
      { W : WordFamily V // IsAdmissibleWordFamily W } where
  toFun s :=
    ⟨wordFamilyOfBijectionFamily s.1,
      fun X ↦ ⟨equivOfBijectionFamily s X, fun x ↦ s.2.2 X x⟩⟩
  invFun W := by
    let σ := admissibleIso W.2
    let s : BijectionFamily V := fun X ↦
      { toFun := fun a ↦ (σ X a).ofVerbal
        invFun := fun a ↦ (σ X).symm ⟨a⟩
        left_inv := fun a ↦ (σ X).symm_apply_apply a
        right_inv := fun a ↦ by
          have hσ : σ X ((σ X).symm ⟨a⟩) = ⟨a⟩ := (σ X).apply_symm_apply ⟨a⟩
          exact congrArg VerbalAlgebra.ofVerbal hσ }
    refine ⟨s, ⟨fun {A B} α ↦ ⟨?_, ?_⟩, fun X x ↦ admissibleIso_gen W.2 X x⟩⟩
    · let γ : A.carrier →[L] B.carrier := A.lift B.models fun x ↦ s B (α.hom (A.gen x))
      let f₁ : A.carrier →[L] VerbalAlgebra W.1 B.carrier B.models :=
        (verbalHom W.1 A.models B.models γ).comp (σ A).toHom
      let f₂ : A.carrier →[L] VerbalAlgebra W.1 B.carrier B.models := (σ B).toHom.comp α.hom
      have hf : f₁ = f₂ := FreeAlgObj.hom_ext fun x ↦ VerbalAlgebra.ext <| by
        change γ (s A (A.gen x)) = s B (α.hom (A.gen x))
        rw [show s A (A.gen x) = A.gen x from admissibleIso_gen W.2 A x]
        simp [γ]
      have hγeq : ∀ a, s B (α.hom ((s A).symm a)) = γ a := fun a ↦ by
        have h := DFunLike.congr_fun hf ((s A).symm a)
        have h' : γ (s A ((s A).symm a)) = s B (α.hom ((s A).symm a)) :=
          congrArg VerbalAlgebra.ofVerbal h
        simpa [(s A).apply_symm_apply] using h'.symm
      intro n ω x
      simp_rw [hγeq]
      exact γ.map_fun ω x
    · let ψ : A.carrier →[L] B.carrier :=
        (σ B).symm.toHom.comp ((verbalHom W.1 A.models B.models α.hom).comp (σ A).toHom)
      have hψ : ∀ a, (s B).symm (α.hom (s A a)) = ψ a := fun _ ↦ rfl
      intro n ω x
      simp_rw [hψ]
      exact ψ.map_fun ω x
  left_inv s := by
    apply Subtype.ext
    ext X a
    have heq : equivOfBijectionFamily s X =
        admissibleIso (fun Y ↦ ⟨equivOfBijectionFamily s Y, fun y ↦ s.2.2 Y y⟩) X :=
      admissibleIso_eq_of_gen _ (fun x ↦ s.2.2 X x)
    change (admissibleIso (fun Y ↦ ⟨equivOfBijectionFamily s Y, fun y ↦ s.2.2 Y y⟩)
      X a).ofVerbal = s.1 X a
    rw [← heq]
    rfl
  right_inv W := by
    apply Subtype.ext
    funext n ω
    let Fω := FreeAlgObj.ofRange V n
    have hmap := congrArg VerbalAlgebra.ofVerbal
      ((admissibleIso W.2 Fω).map_fun ω (FreeAlgObj.finGen V n))
    have hid : FreeAlgObj.finLift V n Fω.models (FreeAlgObj.finGen V n) = Hom.id L Fω.carrier :=
      FreeAlgObj.finHom_ext fun i ↦ by rw [FreeAlgObj.finLift_finGen]; rfl
    have heq : (fun i ↦ ((admissibleIso W.2 Fω ∘ FreeAlgObj.finGen V n) i).ofVerbal) =
        FreeAlgObj.finGen V n := funext fun i ↦ admissibleIso_finGen W.2 n i
    change (admissibleIso W.2 Fω (Structure.funMap ω (FreeAlgObj.finGen V n))).ofVerbal = W.1 ω
    rw [hmap, VerbalAlgebra.funMap_apply, heq, verbalOp_def, hid]
    rfl

/-- Composite bijection between strongly stable automorphisms of `FreeAlgObj V` and admissible
word families. -/
noncomputable def stronglyStableEquivWordFamily (V : L.Variety) :
    stronglyStableSubgroup V ≃ { W : WordFamily V // IsAdmissibleWordFamily W } :=
  (stronglyStableEquivBijectionFamily V).trans (bijectionFamilyEquivWordFamily V)

theorem stronglyStableEquivWordFamily_apply_eq {V : L.Variety}
    (Φ : stronglyStableSubgroup V) {n : ℕ} (ω : L.Functions n) :
    (stronglyStableEquivWordFamily V Φ).1 ω =
      (stronglyStableEquivBijectionFamily V Φ).1 (FreeAlgObj.ofRange V n)
        (Structure.funMap ω (FreeAlgObj.finGen V n)) := rfl

@[simp] theorem stronglyStableEquivWordFamily_symm_bij {V : L.Variety}
    (W : { W : WordFamily V // IsAdmissibleWordFamily W }) (X : FreeAlgObj V) (a : X.carrier) :
    (stronglyStableEquivBijectionFamily V
      ((stronglyStableEquivWordFamily V).symm W)).1 X a = (admissibleIso W.2 X a).ofVerbal := by
  have hsub : stronglyStableEquivBijectionFamily V ((stronglyStableEquivWordFamily V).symm W) =
      (bijectionFamilyEquivWordFamily V).symm W :=
    (stronglyStableEquivBijectionFamily V).apply_symm_apply
      ((bijectionFamilyEquivWordFamily V).symm W)
  rw [hsub]
  rfl

/-- Composition of strongly stable automorphisms evaluates the composed word family via
`admissibleIso` of the outer factor on the words of the inner factor. -/
theorem stronglyStableEquivWordFamily_mul_word_eq {V : L.Variety}
    (Φ₁ Φ₂ : stronglyStableSubgroup V) {n : ℕ} (ω : L.Functions n) :
    (stronglyStableEquivWordFamily V (Φ₂ * Φ₁)).1 ω =
      (admissibleIso (stronglyStableEquivWordFamily V Φ₂).2 (FreeAlgObj.ofRange V n)
        ((stronglyStableEquivWordFamily V Φ₁).1 ω)).ofVerbal := by
  rw [stronglyStableEquivWordFamily_apply_eq, stronglyStableEquivBijectionFamily_mul_apply]
  have hfix : (stronglyStableEquivBijectionFamily V Φ₂).1 (FreeAlgObj.ofRange V n) =
      fun a ↦ (admissibleIso (stronglyStableEquivWordFamily V Φ₂).2
        (FreeAlgObj.ofRange V n) a).ofVerbal := by
    ext a
    have heq := stronglyStableEquivWordFamily_symm_bij (stronglyStableEquivWordFamily V Φ₂)
      (FreeAlgObj.ofRange V n) a
    rw [Equiv.symm_apply_apply] at heq
    exact heq
  rw [hfix, ← stronglyStableEquivWordFamily_apply_eq]

end Bijections

/-! ### 3. Verbal Algebra Models, Homomorphism Lifting, and Inner Criterion -/

section ModelsAndInner

variable {L : Language.{u, 0}}

/-- Every derived verbal algebra `VerbalAlgebra W H hH` from an admissible word family `W` models
the variety `V`. -/
theorem verbalAlgebra_models_of_admissible {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) {H : Type w} [L.Structure H] (hH : V.Models H) :
    V.Models (VerbalAlgebra W H hH) := by
  rw [Variety.models_iff]
  rintro ⟨n, t₁, t₂⟩ he
  rw [satisfiesEquation_iff]
  intro v
  let Fn := FreeAlgObj.ofRange V n
  let α : Fn.carrier →[L] H := FreeAlgObj.finLift V n hH (fun i ↦ (v i).ofVerbal)
  let μ : Fn.carrier →[L] VerbalAlgebra W H hH :=
    (verbalHom W Fn.models hH α).comp (admissibleIso hW Fn).toHom
  have hv : μ ∘ FreeAlgObj.finGen V n = v := funext fun i ↦ by
    apply VerbalAlgebra.ext
    change α (admissibleIso hW Fn (FreeAlgObj.finGen V n i)).ofVerbal = (v i).ofVerbal
    rw [admissibleIso_finGen]
    exact FreeAlgObj.finLift_finGen V n hH _ i
  have hFn : t₁.realize (FreeAlgObj.finGen V n) = t₂.realize (FreeAlgObj.finGen V n) :=
    satisfiesEquation_iff.mp (Fn.models ⟨n, t₁, t₂⟩ he) (FreeAlgObj.finGen V n)
  rw [← hv, HomClass.realize_term μ, HomClass.realize_term μ, hFn]

/-- Canonical bijection `(X.carrier →[L] H) ≃ (X.carrier →[L] VerbalAlgebra W H hH)` induced by
an admissible word family `W`. -/
noncomputable def homVerbalEquiv {V : L.Variety} {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
    (X : FreeAlgObj V) {H : Type w} [L.Structure H] (hH : V.Models H) :
    (X.carrier →[L] H) ≃ (X.carrier →[L] VerbalAlgebra W H hH) where
  toFun α := (verbalHom W X.models hH α).comp (admissibleIso hW X).toHom
  invFun μ := X.lift hH fun x ↦ (μ (X.gen x)).ofVerbal
  left_inv α := FreeAlgObj.hom_ext fun x ↦ by
    change (verbalHom W X.models hH α (admissibleIso hW X (X.gen x))).ofVerbal = α (X.gen x)
    simp
  right_inv μ := FreeAlgObj.hom_ext fun x ↦ VerbalAlgebra.ext <| by
    change (X.lift hH fun y ↦ (μ (X.gen y)).ofVerbal)
      (admissibleIso hW X (X.gen x)).ofVerbal = (μ (X.gen x)).ofVerbal
    simp

@[simp] theorem homVerbalEquiv_apply_ofVerbal {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) {X : FreeAlgObj V} {H : Type w} [L.Structure H]
    (hH : V.Models H) (α : X.carrier →[L] H) (a : X.carrier) :
    (homVerbalEquiv hW X hH α a).ofVerbal = α (admissibleIso hW X a).ofVerbal := rfl

@[simp] theorem homVerbalEquiv_symm_apply {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) {X : FreeAlgObj V} {H : Type w} [L.Structure H]
    (hH : V.Models H) (μ : X.carrier →[L] VerbalAlgebra W H hH) :
    (homVerbalEquiv hW X hH).symm μ = X.lift hH (fun x ↦ (μ (X.gen x)).ofVerbal) := rfl

/-- Recover the unique `L`-homomorphism `X.carrier →[L] H` corresponding to
`μ : X.carrier →[L] VerbalAlgebra W H hH` along an admissible word family `W`. -/
noncomputable def homOfVerbalAlgebraHom {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) {X : FreeAlgObj V} {H : Type w} [L.Structure H]
    (hH : V.Models H) (μ : X.carrier →[L] VerbalAlgebra W H hH) : X.carrier →[L] H :=
  (homVerbalEquiv hW X hH).symm μ

theorem homOfVerbalAlgebraHom_spec {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) {X : FreeAlgObj V} {H : Type w} [L.Structure H]
    (hH : V.Models H) (μ : X.carrier →[L] VerbalAlgebra W H hH) :
    (verbalHom W X.models hH (homOfVerbalAlgebraHom hW hH μ)).comp (admissibleIso hW X).toHom =
      μ :=
  (homVerbalEquiv hW X hH).apply_symm_apply μ

/-- **Plotkin–Zhitomirski criterion**: for a word family `W` satisfying Op1 and Op2, the associated
strongly stable automorphism is inner if and only if there exists a natural family of
isomorphisms `c F : F.carrier ≃[L] VerbalAlgebra W F.carrier F.models` commuting with all
morphisms of `FreeAlgObj V`. -/
theorem isInnerAut_stronglyStable_iff [L.IsAlgebraic] {V : L.Variety} {W : WordFamily V}
    (hW : IsAdmissibleWordFamily W) :
    IsInnerAut ((stronglyStableEquivWordFamily V).symm ⟨W, hW⟩).1 ↔
      ∃ c : ∀ F : FreeAlgObj V, F.carrier ≃[L] VerbalAlgebra W F.carrier F.models,
        ∀ {D F : FreeAlgObj V} (α : D ⟶ F),
          (c F).toHom.comp α.hom = (verbalHom W D.models F.models α.hom).comp (c D).toHom := by
  let Φsub : stronglyStableSubgroup V := (stronglyStableEquivWordFamily V).symm ⟨W, hW⟩
  let Φinv : CatAut (FreeAlgObj V) := Φsub.1⁻¹
  have hinner_iff : IsInnerAut Φsub.1 ↔ IsInnerAut Φinv := by
    rw [← mem_innerAutSubgroup (C := FreeAlgObj V), ← mem_innerAutSubgroup (C := FreeAlgObj V)]
    exact (Subgroup.inv_mem_iff _).symm
  rw [hinner_iff, isInnerAut_iff]
  have hobjInv : ∀ X : FreeAlgObj V, Φinv.toFunctor.obj X = X := fun X ↦ by
    change Φsub.1.invFunctor.obj X = X
    have h := Φsub.1.inv_obj_obj X
    rwa [stronglyStable_obj Φsub X] at h
  have hmapInv : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F)).hom d =
        (admissibleIso hW F).symm ⟨α.hom (admissibleIso hW D d).ofVerbal⟩ := by
    intro D F α d
    have hact := stronglyStableEquivBijectionFamily_apply_act Φsub⁻¹ α d
    have hinv_eq : (stronglyStableEquivBijectionFamily V Φsub⁻¹).1 =
        fun X ↦ ((stronglyStableEquivBijectionFamily V Φsub).1 X).symm := funext fun X ↦
      stronglyStableToBijection_inv Φsub X
    have hbij : ∀ X a, (stronglyStableEquivBijectionFamily V Φsub).1 X a =
        (admissibleIso hW X a).ofVerbal := fun X a ↦
      stronglyStableEquivWordFamily_symm_bij ⟨W, hW⟩ X a
    change (eqToHom (stronglyStable_obj Φsub⁻¹ D).symm ≫
      Φsub⁻¹.1.toFunctor.map α ≫ eqToHom (stronglyStable_obj Φsub⁻¹ F)).hom d = _
    rw [hact, hinv_eq]
    dsimp only [Equiv.symm_symm]
    rw [hbij D d]
    apply (admissibleIso hW F).injective
    apply VerbalAlgebra.ext
    rw [← hbij F _, Equiv.apply_symm_apply]
    exact congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW F).apply_symm_apply _) |>.symm
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun F ↦ (admissibleIso hW F).comp
      (FreeAlgObj.isoToEquiv (e F ≪≫ eqToIso (hobjInv F))), fun {D F} α ↦ ?_⟩
    apply Hom.ext
    intro d
    apply VerbalAlgebra.ext
    have hact := hmapInv α ((e D ≪≫ eqToIso (hobjInv D)).hom.hom d)
    have hcomp : eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F) =
        (e D ≪≫ eqToIso (hobjInv D)).inv ≫ α ≫ (e F ≪≫ eqToIso (hobjInv F)).hom := by
      simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
      rw [← Category.assoc α (e F).hom, he α]
      simp [Category.assoc]
    have h1 := FreeAlgObj.congr_hom hcomp ((e D ≪≫ eqToIso (hobjInv D)).hom.hom d)
    change (admissibleIso hW F ((FreeAlgObj.isoToEquiv (e F ≪≫ eqToIso (hobjInv F)))
      (α.hom d))).ofVerbal =
      α.hom (admissibleIso hW D ((FreeAlgObj.isoToEquiv (e D ≪≫ eqToIso (hobjInv D))) d)).ofVerbal
    have h2 : (eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F)).hom
        ((e D ≪≫ eqToIso (hobjInv D)).hom.hom d) =
        (e F ≪≫ eqToIso (hobjInv F)).hom.hom (α.hom d) := by
      rw [h1]
      change (((e D ≪≫ eqToIso (hobjInv D)).hom ≫ (e D ≪≫ eqToIso (hobjInv D)).inv) ≫ α ≫
        (e F ≪≫ eqToIso (hobjInv F)).hom).hom d = _
      simp
    rw [h2] at hact
    have h3 := congrArg (fun z : F.carrier ↦ (admissibleIso hW F z).ofVerbal) hact
    simpa using h3
  · rintro ⟨c, hc⟩
    refine ⟨fun F ↦ FreeAlgObj.equivToIso ((admissibleIso hW F).symm.comp (c F)) ≪≫
      eqToIso (hobjInv F).symm, fun {D F} α ↦ ?_⟩
    apply FreeAlgObj.mor_ext
    intro d
    have hact := hmapInv α ((admissibleIso hW D).symm (c D d))
    have hcd : (c F (α.hom d)).ofVerbal = α.hom (c D d).ofVerbal :=
      congrArg VerbalAlgebra.ofVerbal (DFunLike.congr_fun (hc α) d)
    have hcd' : α.hom (admissibleIso hW D ((admissibleIso hW D).symm (c D d))).ofVerbal =
        (c F (α.hom d)).ofVerbal := by
      rw [(admissibleIso hW D).apply_symm_apply]; exact hcd.symm
    have hrhs : (eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F)).hom
        ((admissibleIso hW D).symm (c D d)) = (admissibleIso hW F).symm (c F (α.hom d)) := by
      rw [hact]
      congr 1
      exact VerbalAlgebra.ext hcd'
    have hlhs_mor : (FreeAlgObj.equivToIso ((admissibleIso hW D).symm.comp (c D)) ≪≫
        eqToIso (hobjInv D).symm).hom ≫ Φinv.toFunctor.map α =
        (FreeAlgObj.equivToIso ((admissibleIso hW D).symm.comp (c D))).hom ≫
          (eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F)) ≫
          eqToHom (hobjInv F).symm := by
      simp [Category.assoc]
    have hlhs : ((FreeAlgObj.equivToIso ((admissibleIso hW D).symm.comp (c D)) ≪≫
        eqToIso (hobjInv D).symm).hom ≫ Φinv.toFunctor.map α).hom d =
        (eqToHom (hobjInv F).symm).hom
          ((eqToHom (hobjInv D).symm ≫ Φinv.toFunctor.map α ≫ eqToHom (hobjInv F)).hom
            ((admissibleIso hW D).symm (c D d))) :=
      FreeAlgObj.congr_hom hlhs_mor d
    change _ = ((FreeAlgObj.equivToIso ((admissibleIso hW D).symm.comp (c D)) ≪≫
      eqToIso (hobjInv D).symm).hom ≫ Φinv.toFunctor.map α).hom d
    rw [hlhs, hrhs]
    simp

end ModelsAndInner

end Papers.arxiv_1106_4853
