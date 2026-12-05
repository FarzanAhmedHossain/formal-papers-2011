module

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-!
# Category Automorphisms, Free Algebras, and $\mathfrak{A} = \mathfrak{Y}\mathfrak{S}$

This module formalizes Section 1 (the group of category automorphisms, inner automorphisms, the
category $\Theta^0$ of finitely generated free algebras of a variety, and the
Plotkin–Zhitomirski decomposition) of A. Tsurkov, *Automorphic Equivalence of Linear Algebras*
(`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain):

1. Strict automorphisms of a category (`CatAut C`), inner automorphisms (`IsInnerAut`), and the
   normal subgroup `innerAutSubgroup C` of inner automorphisms.
2. The category `FreeAlgObj V` ($\Theta^0$) of finitely generated free algebras of an equational
   variety `V : L.Variety` over a first-order language `L`, indexed by finite subsets
   `vars : Finset ℕ`.
3. The IBN property (`HasIBN`), strongly stable automorphisms (`IsStronglyStable`,
   `stronglyStableSubgroup V`), the Plotkin–Zhitomirski decomposition
   $\mathfrak{A} = \mathfrak{Y}\mathfrak{S}$ (`catAut_decomp_inner_stronglyStable`), and the
   quotient isomorphism $\mathfrak{A}/\mathfrak{Y} \cong \mathfrak{S}/(\mathfrak{S} \cap
   \mathfrak{Y})$ (`autQuotInnerMulEquivStronglyStableQuot`).

## Main declarations

- `CatAut`, `IsInnerAut`, `isInnerAut_iff`, `innerAutSubgroup`, `instNormalInnerAutSubgroup`
- `FreeAlgObj`, `FreeAlgObj.carrier`, `FreeAlgObj.gen`, `FreeAlgObj.lift`,
  `FreeAlgObj.liftEquiv`, `FreeAlgObj.Hom`, `FreeAlgObj.instCategory`, `FreeAlgObj.ofRange`,
  `FreeAlgObj.finGen`, `FreeAlgObj.finLift`, `FreeAlgObj.elemHom`, `FreeAlgObj.homOneEquiv`,
  `FreeAlgObj.equivFreeAlgebra`
- `HasIBN`, `IsStronglyStable`, `stronglyStableSubgroup`, `catAut_preserves_card`,
  `catAut_decomp_inner_stronglyStable`, `autQuotInnerMulEquivStronglyStableQuot`

## Source correspondence

All references are to `main.tex`:
- Section 1 (`\label{intro}`, `\label{decomp}`, `\label{inner}`, `\label{str_stab_aut}`,
  `\label{biject_action}`, lines 107–176): `CatAut`, `IsInnerAut`, `isInnerAut_iff`,
  `innerAutSubgroup`, `instNormalInnerAutSubgroup`, `FreeAlgObj`, `HasIBN`, `IsStronglyStable`,
  `stronglyStableSubgroup`, `catAut_decomp_inner_stronglyStable`,
  `autQuotInnerMulEquivStronglyStableQuot`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

/-! ### 1. Strict Category Automorphisms and Inner Automorphisms -/

section CatAutSection

variable {C : Type u} [Category.{v} C]

/-- A strict automorphism of a category `C`, consisting of mutually inverse endofunctors
`toFunctor` and `invFunctor` satisfying strict functor identities. -/
structure CatAut (C : Type u) [Category.{v} C] where
  /-- Forward endofunctor of the strict category automorphism. -/
  toFunctor : C ⥤ C
  /-- Inverse endofunctor of the strict category automorphism. -/
  invFunctor : C ⥤ C
  /-- Right-inverse identity `toFunctor ⋙ invFunctor = 𝟭 C`. -/
  comp_inv : toFunctor ⋙ invFunctor = 𝟭 C
  /-- Left-inverse identity `invFunctor ⋙ toFunctor = 𝟭 C`. -/
  inv_comp : invFunctor ⋙ toFunctor = 𝟭 C

namespace CatAut

/-- Strict category automorphisms with equal forward functors are equal. -/
@[ext] theorem ext {Φ Ψ : CatAut C} (h : Φ.toFunctor = Ψ.toFunctor) : Φ = Ψ := by
  have hinv : Φ.invFunctor = Ψ.invFunctor := by
    calc Φ.invFunctor
        = 𝟭 C ⋙ Φ.invFunctor := (Functor.id_comp _).symm
      _ = (Ψ.invFunctor ⋙ Ψ.toFunctor) ⋙ Φ.invFunctor := by rw [Ψ.inv_comp]
      _ = Ψ.invFunctor ⋙ (Φ.toFunctor ⋙ Φ.invFunctor) := by rw [← h, Functor.assoc]
      _ = Ψ.invFunctor ⋙ 𝟭 C := by rw [Φ.comp_inv]
      _ = Ψ.invFunctor := Functor.comp_id _
  cases Φ; cases Ψ; congr

/-- Applying `Φ.invFunctor` after `Φ.toFunctor` on an object yields the original object. -/
@[simp] theorem inv_obj_obj (Φ : CatAut C) (X : C) :
    Φ.invFunctor.obj (Φ.toFunctor.obj X) = X :=
  congrArg (fun F : C ⥤ C ↦ F.obj X) Φ.comp_inv

/-- Applying `Φ.toFunctor` after `Φ.invFunctor` on an object yields the original object. -/
@[simp] theorem obj_inv_obj (Φ : CatAut C) (X : C) :
    Φ.toFunctor.obj (Φ.invFunctor.obj X) = X :=
  congrArg (fun F : C ⥤ C ↦ F.obj X) Φ.inv_comp

/-- Strict category automorphisms form a group under functor composition with
`(Φ * Ψ).toFunctor = Ψ.toFunctor ⋙ Φ.toFunctor` (so `(Φ * Ψ)(α) = Φ(Ψ(α))`). -/
instance instGroup : Group (CatAut C) where
  one := ⟨𝟭 C, 𝟭 C, Functor.id_comp _, Functor.id_comp _⟩
  mul Φ Ψ :=
    { toFunctor := Ψ.toFunctor ⋙ Φ.toFunctor
      invFunctor := Φ.invFunctor ⋙ Ψ.invFunctor
      comp_inv := by
        rw [Functor.assoc, ← Functor.assoc Φ.toFunctor, Φ.comp_inv, Functor.id_comp, Ψ.comp_inv]
      inv_comp := by
        rw [Functor.assoc, ← Functor.assoc Ψ.invFunctor, Ψ.inv_comp, Functor.id_comp, Φ.inv_comp] }
  inv Φ := ⟨Φ.invFunctor, Φ.toFunctor, Φ.inv_comp, Φ.comp_inv⟩
  mul_assoc _ _ _ := ext (Functor.assoc _ _ _).symm
  one_mul _ := ext (Functor.comp_id _)
  mul_one _ := ext (Functor.id_comp _)
  inv_mul_cancel Φ := ext Φ.comp_inv

@[simp] theorem one_toFunctor : (1 : CatAut C).toFunctor = 𝟭 C := rfl
@[simp] theorem one_invFunctor : (1 : CatAut C).invFunctor = 𝟭 C := rfl
@[simp] theorem mul_toFunctor (Φ Ψ : CatAut C) :
    (Φ * Ψ).toFunctor = Ψ.toFunctor ⋙ Φ.toFunctor := rfl
@[simp] theorem mul_invFunctor (Φ Ψ : CatAut C) :
    (Φ * Ψ).invFunctor = Φ.invFunctor ⋙ Ψ.invFunctor := rfl
@[simp] theorem inv_toFunctor (Φ : CatAut C) : Φ⁻¹.toFunctor = Φ.invFunctor := rfl
@[simp] theorem inv_invFunctor (Φ : CatAut C) : Φ⁻¹.invFunctor = Φ.toFunctor := rfl

/-- The action of `Φ : CatAut C` on objects as an equivalence `C ≃ C`. -/
def objEquiv (Φ : CatAut C) : C ≃ C where
  toFun := Φ.toFunctor.obj; invFun := Φ.invFunctor.obj
  left_inv := Φ.inv_obj_obj; right_inv := Φ.obj_inv_obj

@[simp] theorem objEquiv_apply (Φ : CatAut C) (X : C) : Φ.objEquiv X = Φ.toFunctor.obj X := rfl
@[simp] theorem objEquiv_symm_apply (Φ : CatAut C) (X : C) :
    Φ.objEquiv.symm X = Φ.invFunctor.obj X := rfl

/-- Action of `Φ : CatAut C` on morphisms as an equivalence `(X ⟶ Y) ≃ (Φ X ⟶ Φ Y)`. -/
def mapEquiv (Φ : CatAut C) {X Y : C} :
    (X ⟶ Y) ≃ (Φ.toFunctor.obj X ⟶ Φ.toFunctor.obj Y) where
  toFun f := Φ.toFunctor.map f
  invFun g := eqToHom (Φ.inv_obj_obj X).symm ≫ Φ.invFunctor.map g ≫ eqToHom (Φ.inv_obj_obj Y)
  left_inv f := by
    dsimp only
    have h := Functor.congr_hom Φ.comp_inv f
    rw [show Φ.invFunctor.map (Φ.toFunctor.map f) = (Φ.toFunctor ⋙ Φ.invFunctor).map f from rfl,
      h]
    simp [Category.assoc]
  right_inv g := by
    dsimp only
    have h := Functor.congr_hom Φ.inv_comp g
    have hmap : Φ.toFunctor.map (Φ.invFunctor.map g) = (Φ.invFunctor ⋙ Φ.toFunctor).map g := rfl
    simp only [Functor.map_comp, eqToHom_map]
    rw [hmap, h]
    simp [Category.assoc]

@[simp] theorem mapEquiv_apply (Φ : CatAut C) {X Y : C} (f : X ⟶ Y) :
    Φ.mapEquiv f = Φ.toFunctor.map f := rfl

/-- Every strict category automorphism is an equivalence of categories. -/
def toEquivalence (Φ : CatAut C) : C ≌ C where
  functor := Φ.toFunctor
  inverse := Φ.invFunctor
  unitIso := eqToIso Φ.comp_inv.symm
  counitIso := eqToIso Φ.inv_comp
  functor_unitIso_comp X := by simp [eqToHom_map]

/-- Build an inner strict category automorphism from an objectwise bijection `σ : C ≃ C`
together with chosen isomorphisms `e X : X ≅ σ X` for every `X : C`. -/
def ofIsoFamily (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) : CatAut C where
  toFunctor :=
    { obj := σ
      map := fun {X Y} f ↦ (e X).inv ≫ f ≫ (e Y).hom
      map_id := fun X ↦ by simp
      map_comp := fun f g ↦ by simp [Category.assoc] }
  invFunctor :=
    { obj := σ.symm
      map := fun {X Y} g ↦
        (e (σ.symm X)).hom ≫ eqToHom (σ.apply_symm_apply X) ≫ g ≫
          eqToHom (σ.apply_symm_apply Y).symm ≫ (e (σ.symm Y)).inv
      map_id := fun X ↦ by simp
      map_comp := fun {X Y Z} f g ↦ by simp [Category.assoc] }
  comp_inv := by
    refine CategoryTheory.Functor.ext (fun X ↦ σ.symm_apply_apply X) (fun X Y f ↦ ?_)
    have h1 : ∀ {A B : C} (h : A = B),
        eqToHom h.symm ≫ (e A).hom ≫ eqToHom (congrArg σ h) = (e B).hom := by
      rintro A B rfl; simp
    have h2 : ∀ {A B : C} (h : A = B),
        eqToHom (congrArg σ h).symm ≫ (e A).inv ≫ eqToHom h = (e B).inv := by
      rintro A B rfl; simp
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      Category.assoc]
    calc (e (σ.symm (σ X))).hom ≫ eqToHom (σ.apply_symm_apply (σ X)) ≫ (e X).inv ≫ f ≫
            (e Y).hom ≫ eqToHom (σ.apply_symm_apply (σ Y)).symm ≫ (e (σ.symm (σ Y))).inv
        = eqToHom (σ.symm_apply_apply X) ≫
            (eqToHom (σ.symm_apply_apply X).symm ≫ (e (σ.symm (σ X))).hom ≫
            eqToHom (congrArg σ (σ.symm_apply_apply X))) ≫ (e X).inv ≫ f ≫ (e Y).hom ≫
            (eqToHom (congrArg σ (σ.symm_apply_apply Y)).symm ≫ (e (σ.symm (σ Y))).inv ≫
            eqToHom (σ.symm_apply_apply Y)) ≫ eqToHom (σ.symm_apply_apply Y).symm := by
          simp
      _ = eqToHom (σ.symm_apply_apply X) ≫ f ≫ eqToHom (σ.symm_apply_apply Y).symm := by
          rw [h1 (σ.symm_apply_apply X), h2 (σ.symm_apply_apply Y)]
          simp
  inv_comp := by
    refine CategoryTheory.Functor.ext (fun X ↦ σ.apply_symm_apply X) (fun X Y f ↦ ?_)
    simp

@[simp] theorem ofIsoFamily_obj (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) (X : C) :
    (ofIsoFamily σ e).toFunctor.obj X = σ X := rfl

@[simp] theorem ofIsoFamily_map (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) {X Y : C} (f : X ⟶ Y) :
    (ofIsoFamily σ e).toFunctor.map f = (e X).inv ≫ f ≫ (e Y).hom := rfl

@[simp] theorem ofIsoFamily_inv_obj (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) (X : C) :
    (ofIsoFamily σ e).invFunctor.obj X = σ.symm X := rfl

@[simp] theorem ofIsoFamily_inv_map (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) {X Y : C} (f : X ⟶ Y) :
    (ofIsoFamily σ e).invFunctor.map f =
      (e (σ.symm X)).hom ≫ eqToHom (σ.apply_symm_apply X) ≫ f ≫
        eqToHom (σ.apply_symm_apply Y).symm ≫ (e (σ.symm Y)).inv := rfl

@[simp] theorem ofIsoFamily_refl_inv_map (e : ∀ X : C, X ≅ X) {X Y : C} (f : X ⟶ Y) :
    (ofIsoFamily (_root_.Equiv.refl C) e).invFunctor.map f = (e X).hom ≫ f ≫ (e Y).inv := by
  change (e X).hom ≫ eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) ≫ (e Y).inv = _
  simp

end CatAut

/-- A strict category automorphism `Υ : CatAut C` is *inner* if its underlying endofunctor is
naturally isomorphic to the identity functor `𝟭 C`. -/
def IsInnerAut (Υ : CatAut C) : Prop := Nonempty (𝟭 C ≅ Υ.toFunctor)

/-- Definitional equality for `IsInnerAut`. -/
theorem isInnerAut_def (Υ : CatAut C) : IsInnerAut Υ = Nonempty (𝟭 C ≅ Υ.toFunctor) := rfl

/-- Naturality-diagram characterization of inner category automorphisms: `Υ` is inner iff there
exists a family of isomorphisms `s A : A ≅ Υ A` commuting with every morphism `α : A ⟶ B`. -/
theorem isInnerAut_iff {Υ : CatAut C} :
    IsInnerAut Υ ↔
      ∃ s : ∀ A : C, A ≅ Υ.toFunctor.obj A,
        ∀ {A B : C} (α : A ⟶ B), α ≫ (s B).hom = (s A).hom ≫ Υ.toFunctor.map α := by
  constructor
  · rintro ⟨η⟩
    exact ⟨fun A ↦ η.app A, fun α ↦ by simpa using η.hom.naturality α⟩
  · rintro ⟨s, hs⟩
    exact ⟨NatIso.ofComponents s fun α ↦ hs α⟩

/-- Every `CatAut.ofIsoFamily σ e` is an inner automorphism of `C`. -/
theorem isInnerAut_ofIsoFamily (σ : C ≃ C) (e : ∀ X : C, X ≅ σ X) :
    IsInnerAut (CatAut.ofIsoFamily σ e) :=
  isInnerAut_iff.mpr ⟨e, fun α ↦ by simp⟩

/-- The subgroup `𝔜` of all inner automorphisms of a category `C`. -/
def innerAutSubgroup (C : Type u) [Category.{v} C] : Subgroup (CatAut C) where
  carrier := {Υ | IsInnerAut Υ}
  one_mem' := ⟨Iso.refl (𝟭 C)⟩
  mul_mem' := by
    rintro Φ Ψ ⟨ηΦ⟩ ⟨ηΨ⟩
    exact ⟨ηΨ ≪≫ Functor.isoWhiskerLeft Ψ.toFunctor ηΦ⟩
  inv_mem' := by
    rintro Φ ⟨η⟩
    exact ⟨eqToIso Φ.comp_inv.symm ≪≫ Functor.isoWhiskerRight η.symm Φ.invFunctor ≪≫
      eqToIso (Functor.id_comp Φ.invFunctor)⟩

/-- Membership in `innerAutSubgroup C` is equivalent to `IsInnerAut`. -/
@[simp, grind =] theorem mem_innerAutSubgroup {Υ : CatAut C} :
    Υ ∈ innerAutSubgroup C ↔ IsInnerAut Υ := Iff.rfl

/-- The subgroup `innerAutSubgroup C` of inner automorphisms is normal in `CatAut C`. -/
instance instNormalInnerAutSubgroup : (innerAutSubgroup C).Normal where
  conj_mem Υ hΥ Φ := by
    obtain ⟨η⟩ := hΥ
    have hcomp : Φ.invFunctor ⋙ Υ.toFunctor ⋙ Φ.toFunctor = (Φ * Υ * Φ⁻¹).toFunctor := by
      simp
    have h₁ : 𝟭 C ≅ Φ.invFunctor ⋙ Φ.toFunctor := eqToIso Φ.inv_comp.symm
    have h₂ : Φ.invFunctor ⋙ 𝟭 C ⋙ Φ.toFunctor ≅ Φ.invFunctor ⋙ Υ.toFunctor ⋙ Φ.toFunctor :=
      Functor.isoWhiskerLeft Φ.invFunctor (Functor.isoWhiskerRight η Φ.toFunctor)
    have h₃ : Φ.invFunctor ⋙ Φ.toFunctor ≅ Φ.invFunctor ⋙ 𝟭 C ⋙ Φ.toFunctor :=
      eqToIso (by rw [Functor.id_comp])
    exact ⟨h₁ ≪≫ h₃ ≪≫ h₂ ≪≫ eqToIso hcomp⟩

end CatAutSection

/-! ### 2. The Category $\Theta^0$ of Finitely Generated Free Algebras -/

section FreeAlgCat

variable {L : Language.{u, 0}}

/-- Objects of the category $\Theta^0$ of finitely generated free algebras of a variety `V`,
parametrized by finite subsets `vars : Finset ℕ` of the countable generator set $\mathbb{N}$. -/
@[ext] structure FreeAlgObj (V : L.Variety) : Type where
  /-- Finite subset of variables generating this free algebra. -/
  vars : Finset ℕ

namespace FreeAlgObj

variable {V : L.Variety}

/-- The underlying free algebra carrier $F(X)$ of `X : FreeAlgObj V`, constructed as the
syntactic Birkhoff quotient `(derivesCongruence V.equations X.vars).Quotient`. -/
def carrier (X : FreeAlgObj V) : Type u :=
  (derivesCongruence V.equations (X.vars : Type)).Quotient

/-- Canonical `L`-structure on the free algebra carrier `X.carrier`. -/
instance instStructureCarrier (X : FreeAlgObj V) : L.Structure X.carrier :=
  inferInstanceAs <| L.Structure (derivesCongruence V.equations (X.vars : Type)).Quotient

/-- Canonical quotient homomorphism from the term algebra `L.Term X.vars` onto `X.carrier`. -/
def quotMk (X : FreeAlgObj V) : L.Term X.vars →[L] X.carrier :=
  (derivesCongruence V.equations (X.vars : Type)).quotMk

/-- Surjectivity of `X.quotMk : L.Term X.vars →[L] X.carrier`. -/
theorem quotMk_surjective (X : FreeAlgObj V) : Function.Surjective X.quotMk :=
  (derivesCongruence V.equations (X.vars : Type)).quotMk_surjective
/-- Induction principle for elements of `X.carrier`. -/
@[elab_as_elim] protected theorem induction_on {X : FreeAlgObj V} {p : X.carrier → Prop}
    (x : X.carrier) (h : ∀ t : L.Term X.vars, p (X.quotMk t)) : p x :=
  Congruence.induction_on x h
/-- Every free algebra `X.carrier` models the variety `V`. -/
theorem models (X : FreeAlgObj V) : V.Models X.carrier := fun _ he ↦
  derivesCongruence_quotient_satisfies V.equations (X.vars : Type) he
/-- Canonical generator inclusion $X \to F(X)$. -/
def gen (X : FreeAlgObj V) (x : X.vars) : X.carrier := X.quotMk (Term.var x)
/-- Definitional equality for `FreeAlgObj.gen`. -/
theorem gen_def (X : FreeAlgObj V) (x : X.vars) : X.gen x = X.quotMk (Term.var x) := rfl

/-- Universal lift $F(X) \to M$ of a valuation `v : X.vars → M` into any `V`-model `M` in any
universe `w`. -/
def lift (X : FreeAlgObj V) {M : Type w} [L.Structure M] (hM : V.Models M) (v : X.vars → M) :
    X.carrier →[L] M :=
  (derivesCongruence V.equations (X.vars : Type)).lift (Term.evalHom v) fun _ _ h ↦
    Derives.sound hM h v
/-- Definitional equality for `FreeAlgObj.lift`. -/
theorem lift_def (X : FreeAlgObj V) {M : Type w} [L.Structure M] (hM : V.Models M)
    (v : X.vars → M) :
    X.lift hM v = (derivesCongruence V.equations (X.vars : Type)).lift (Term.evalHom v)
      fun _ _ h ↦ Derives.sound hM h v := rfl
/-- `X.lift hM v` evaluated on `X.quotMk t` equals `t.realize v`. -/
@[simp, grind =] theorem lift_quotMk (X : FreeAlgObj V) {M : Type w} [L.Structure M]
    (hM : V.Models M) (v : X.vars → M) (t : L.Term X.vars) :
    X.lift hM v (X.quotMk t) = t.realize v := rfl
/-- `X.lift hM v` sends each generator `X.gen x` to `v x`. -/
@[simp, grind =] theorem lift_gen (X : FreeAlgObj V) {M : Type w} [L.Structure M]
    (hM : V.Models M) (v : X.vars → M) (x : X.vars) : X.lift hM v (X.gen x) = v x := rfl
/-- Two `L`-homomorphisms out of `X.carrier` are equal iff they agree on all generators. -/
theorem hom_ext {X : FreeAlgObj V} {M : Type w} [L.Structure M] {f g : X.carrier →[L] M}
    (h : ∀ x : X.vars, f (X.gen x) = g (X.gen x)) : f = g := Congruence.hom_ext (Term.hom_ext h)
/-- Uniqueness of the universal lift out of `X.carrier`. -/
theorem lift_unique {X : FreeAlgObj V} {M : Type w} [L.Structure M] (hM : V.Models M)
    {v : X.vars → M} {f : X.carrier →[L] M} (hf : ∀ x : X.vars, f (X.gen x) = v x) :
    f = X.lift hM v := hom_ext fun x ↦ by simp [hf x]
/-- Any `L`-homomorphism out of `X.carrier` into a `V`-model equals the lift of its generator
values. -/
@[simp] theorem lift_gen_comp {X : FreeAlgObj V} {M : Type w} [L.Structure M] (hM : V.Models M)
    (f : X.carrier →[L] M) : X.lift hM (fun x ↦ f (X.gen x)) = f :=
  (lift_unique hM fun _ ↦ rfl).symm
/-- Post-composing a universal lift with an `L`-homomorphism yields the lift of the composed
valuation. -/
theorem comp_lift {X : FreeAlgObj V} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (hM : V.Models M) (hN : V.Models N) (g : M →[L] N) (v : X.vars → M) :
    g.comp (X.lift hM v) = X.lift hN (fun x ↦ g (v x)) := hom_ext fun x ↦ by simp

/-- Universal mapping bijection `(X.carrier →[L] M) ≃ (X.vars → M)` for any `V`-model `M`. -/
def liftEquiv (X : FreeAlgObj V) {M : Type w} [L.Structure M] (hM : V.Models M) :
    (X.carrier →[L] M) ≃ (X.vars → M) where
  toFun f x := f (X.gen x); invFun := X.lift hM
  left_inv f := X.lift_gen_comp hM f; right_inv v := funext fun x ↦ X.lift_gen hM v x
@[simp] theorem liftEquiv_apply (X : FreeAlgObj V) {M : Type w} [L.Structure M] (hM : V.Models M)
    (f : X.carrier →[L] M) (x : X.vars) : X.liftEquiv hM f x = f (X.gen x) := rfl
@[simp] theorem liftEquiv_symm_apply (X : FreeAlgObj V) {M : Type w} [L.Structure M]
    (hM : V.Models M) (v : X.vars → M) : (X.liftEquiv hM).symm v = X.lift hM v := rfl

/-- Bundled morphisms in `FreeAlgObj V` ($\Theta^0$), wrapping `X.carrier →[L] Y.carrier`. -/
structure Hom (X Y : FreeAlgObj V) : Type u where
  /-- Underlying first-order `L`-homomorphism. -/
  hom : X.carrier →[L] Y.carrier

/-- Category instance on `FreeAlgObj V` ($\Theta^0$) with bundled `L`-homomorphisms as morphisms
and diagrammatic composition `f ≫ g = g.hom.comp f.hom`. -/
instance instCategory : Category.{u} (FreeAlgObj V) where
  Hom X Y := Hom X Y
  id X := ⟨Language.Hom.id L X.carrier⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Wrap an `L`-homomorphism `f : X.carrier →[L] Y.carrier` as a morphism in `FreeAlgObj V`. -/
def ofHom {X Y : FreeAlgObj V} (f : X.carrier →[L] Y.carrier) : X ⟶ Y := ⟨f⟩

/-- Definitional equality for `FreeAlgObj.ofHom`. -/
theorem ofHom_def {X Y : FreeAlgObj V} (f : X.carrier →[L] Y.carrier) : ofHom f = ⟨f⟩ := rfl

@[simp, grind =] theorem ofHom_hom {X Y : FreeAlgObj V} (f : X.carrier →[L] Y.carrier) :
    (ofHom f).hom = f := rfl
@[simp, grind =] theorem id_hom (X : FreeAlgObj V) :
    (𝟙 X : X ⟶ X).hom = Language.Hom.id L X.carrier := rfl
@[simp, grind =] theorem comp_hom {X Y Z : FreeAlgObj V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp] theorem id_hom_apply (X : FreeAlgObj V) (x : X.carrier) : (𝟙 X : X ⟶ X).hom x = x := rfl
@[simp] theorem comp_hom_apply {X Y Z : FreeAlgObj V} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- Extensionality for morphisms in `FreeAlgObj V`. -/
@[ext] theorem mor_ext {X Y : FreeAlgObj V} {f g : X ⟶ Y}
    (h : ∀ x : X.carrier, f.hom x = g.hom x) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (Language.Hom.ext h)

/-- Two morphisms in `FreeAlgObj V` are equal iff they agree on all generators. -/
theorem mor_ext_gen {X Y : FreeAlgObj V} {f g : X ⟶ Y}
    (h : ∀ x : X.vars, f.hom (X.gen x) = g.hom (X.gen x)) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (hom_ext h)

/-- Congruence of underlying functions for equal morphisms in `FreeAlgObj V`. -/
theorem congr_hom {X Y : FreeAlgObj V} {f g : X ⟶ Y} (h : f = g) (x : X.carrier) :
    f.hom x = g.hom x := by subst h; rfl

/-- Converting an isomorphism in `FreeAlgObj V` over an algebraic language `L` to a first-order
isomorphism `X.carrier ≃[L] Y.carrier`. -/
def isoToEquiv [L.IsAlgebraic] {X Y : FreeAlgObj V} (e : X ≅ Y) : X.carrier ≃[L] Y.carrier where
  toFun := e.hom.hom; invFun := e.inv.hom
  left_inv x := congr_hom e.hom_inv_id x; right_inv y := congr_hom e.inv_hom_id y
  map_fun' := e.hom.hom.map_fun'; map_rel' {_} r := isEmptyElim r

/-- Converting a first-order isomorphism `X.carrier ≃[L] Y.carrier` to an isomorphism in
`FreeAlgObj V`. -/
def equivToIso {X Y : FreeAlgObj V} (e : X.carrier ≃[L] Y.carrier) : X ≅ Y where
  hom := ofHom e.toHom; inv := ofHom e.symm.toHom
  hom_inv_id := mor_ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := mor_ext fun y ↦ e.apply_symm_apply y

@[simp] theorem isoToEquiv_apply [L.IsAlgebraic] {X Y : FreeAlgObj V} (e : X ≅ Y) (x : X.carrier) :
    isoToEquiv e x = e.hom.hom x := rfl
@[simp] theorem isoToEquiv_symm_apply [L.IsAlgebraic] {X Y : FreeAlgObj V} (e : X ≅ Y)
    (y : Y.carrier) : (isoToEquiv e).symm y = e.inv.hom y := rfl
@[simp] theorem equivToIso_hom {X Y : FreeAlgObj V} (e : X.carrier ≃[L] Y.carrier) :
    (equivToIso e).hom = ofHom e.toHom := rfl
@[simp] theorem equivToIso_inv {X Y : FreeAlgObj V} (e : X.carrier ≃[L] Y.carrier) :
    (equivToIso e).inv = ofHom e.symm.toHom := rfl
@[simp] theorem equivToIso_hom_apply {X Y : FreeAlgObj V} (e : X.carrier ≃[L] Y.carrier)
    (x : X.carrier) : (equivToIso e).hom.hom x = e x := rfl
@[simp] theorem equivToIso_inv_apply {X Y : FreeAlgObj V} (e : X.carrier ≃[L] Y.carrier)
    (y : Y.carrier) : (equivToIso e).inv.hom y = e.symm y := rfl

/-- Any bijection between generator sets induces an isomorphism in `FreeAlgObj V`. -/
def isoOfEquiv {X Y : FreeAlgObj V} (e : X.vars ≃ Y.vars) : X ≅ Y where
  hom := ofHom (X.lift Y.models fun x ↦ Y.gen (e x))
  inv := ofHom (Y.lift X.models fun y ↦ X.gen (e.symm y))
  hom_inv_id := mor_ext_gen fun x ↦ by simp
  inv_hom_id := mor_ext_gen fun y ↦ by simp

/-- The standard `n`-generated free algebra $F(x_0, \ldots, x_{n-1})$ on `Finset.range n`. -/
def ofRange (V : L.Variety) (n : ℕ) : FreeAlgObj V := ⟨Finset.range n⟩
/-- Definitional equality for `FreeAlgObj.ofRange`. -/
theorem ofRange_vars (V : L.Variety) (n : ℕ) : (ofRange V n).vars = Finset.range n := rfl
/-- Equivalence between `Fin n` and the generator set `(ofRange V n).vars`. -/
def rangeEquiv (V : L.Variety) (n : ℕ) : Fin n ≃ (ofRange V n).vars where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩; invFun x := ⟨x.1, Finset.mem_range.mp x.2⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- The `i`-th canonical generator of `ofRange V n`. -/
def finGen (V : L.Variety) (n : ℕ) (i : Fin n) : (ofRange V n).carrier :=
  (ofRange V n).gen (rangeEquiv V n i)
/-- Universal lift out of `ofRange V n` specified by a `Fin n`-indexed tuple of values. -/
def finLift (V : L.Variety) (n : ℕ) {M : Type w} [L.Structure M] (hM : V.Models M)
    (v : Fin n → M) : (ofRange V n).carrier →[L] M :=
  (ofRange V n).lift hM (v ∘ (rangeEquiv V n).symm)
@[simp, grind =] theorem finLift_finGen (V : L.Variety) (n : ℕ) {M : Type w} [L.Structure M]
    (hM : V.Models M) (v : Fin n → M) (i : Fin n) :
    finLift V n hM v (finGen V n i) = v i := by simp [finLift, finGen]
/-- Two homomorphisms out of `(ofRange V n).carrier` agree iff they agree on all `finGen V n i`. -/
theorem finHom_ext {n : ℕ} {M : Type w} [L.Structure M] {f g : (ofRange V n).carrier →[L] M}
    (h : ∀ i : Fin n, f (finGen V n i) = g (finGen V n i)) : f = g :=
  hom_ext fun x ↦ by have := h ((rangeEquiv V n).symm x); simpa [finGen] using this
/-- Two morphisms out of `ofRange V n` in `FreeAlgObj V` agree iff they agree on all
`finGen V n i`. -/
theorem mor_ext_fin {n : ℕ} {Y : FreeAlgObj V} {f g : ofRange V n ⟶ Y}
    (h : ∀ i : Fin n, f.hom (finGen V n i) = g.hom (finGen V n i)) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (finHom_ext h)
/-- The unique homomorphism $F(x_0) \to X$ sending the single generator to `a : X.carrier`. -/
def elemHom (X : FreeAlgObj V) (a : X.carrier) : ofRange V 1 ⟶ X :=
  ofHom (finLift V 1 X.models fun _ ↦ a)
@[simp] theorem elemHom_hom_finGen (X : FreeAlgObj V) (a : X.carrier) :
    (elemHom X a).hom (finGen V 1 0) = a := finLift_finGen V 1 X.models (fun _ ↦ a) 0
theorem comp_elemHom {X Y : FreeAlgObj V} (α : X ⟶ Y) (a : X.carrier) :
    elemHom X a ≫ α = elemHom Y (α.hom a) := mor_ext_fin fun i ↦ by fin_cases i; simp
/-- Canonical equivalence `(ofRange V 1 ⟶ X) ≃ X.carrier` evaluating at `finGen V 1 0`. -/
def homOneEquiv (X : FreeAlgObj V) : (ofRange V 1 ⟶ X) ≃ X.carrier where
  toFun α := α.hom (finGen V 1 0); invFun := elemHom X
  left_inv α := mor_ext_fin fun i ↦ by fin_cases i; simp
  right_inv a := elemHom_hom_finGen X a
@[simp] theorem homOneEquiv_apply (X : FreeAlgObj V) (α : ofRange V 1 ⟶ X) :
    homOneEquiv X α = α.hom (finGen V 1 0) := rfl
@[simp] theorem homOneEquiv_symm_apply (X : FreeAlgObj V) (a : X.carrier) :
    (homOneEquiv X).symm a = elemHom X a := rfl

/-- Every `X.carrier` is canonically `L`-isomorphic to
`FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) X.vars`. -/
def equivFreeAlgebra (X : FreeAlgObj V) :
    X.carrier ≃[L] FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) :=
  let hFA : V.Models (FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type)) :=
    fun _ he ↦
      FreeAlgebra.satisfiesEquation_of_equationalCongruence (X.vars : Type)
        (equationalCongruence_rel.mpr fun _ hA ↦ hA _ he)
  let fwd : X.carrier →[L]
      FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) :=
    X.lift hFA (FreeAlgebra.iot _ _)
  let hXmem : CategoryTheory.Bundled.of (c := L.Structure) X.carrier ∈
      modelsFinEquations.{u, 0, u} V.equations :=
    (V.models_iff_mem_modelsFinEquations X.carrier).mp X.models
  let bwd : FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) →[L]
      X.carrier :=
    FreeAlgebra.liftOfMem hXmem X.gen
  have hleft : ∀ x : X.carrier, bwd (fwd x) = x := by
    have hcomp : bwd.comp fwd = Language.Hom.id L X.carrier :=
      hom_ext fun x ↦ by
        change bwd (fwd (X.gen x)) = X.gen x
        rw [show fwd (X.gen x) =
          FreeAlgebra.iot (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) x from rfl]
        exact FreeAlgebra.liftOfMem_iot hXmem X.gen x
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hright : ∀ y : FreeAlgebra (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type),
      fwd (bwd y) = y := by
    have hcomp : fwd.comp bwd = Language.Hom.id L _ :=
      FreeAlgebra.hom_ext fun x ↦ by
        change fwd (bwd (FreeAlgebra.iot _ _ x)) = FreeAlgebra.iot _ _ x
        dsimp only [bwd]
        rw [FreeAlgebra.liftOfMem_iot hXmem]
        rfl
    exact fun y ↦ DFunLike.congr_fun hcomp y
  { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright
    map_fun' := fwd.map_fun'
    map_rel' := fun {_} r x ↦ ⟨fun hr ↦ by
      have hr' : Structure.RelMap r (fun i ↦ bwd (fwd (x i))) := bwd.map_rel r _ hr
      simpa [hleft] using hr', fun hr ↦ fwd.map_rel r x hr⟩ }

@[simp] theorem equivFreeAlgebra_gen (X : FreeAlgObj V) (x : X.vars) :
    X.equivFreeAlgebra (X.gen x) =
      FreeAlgebra.iot (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) x := rfl
@[simp] theorem equivFreeAlgebra_symm_iot (X : FreeAlgObj V) (x : X.vars) :
    X.equivFreeAlgebra.symm
      (FreeAlgebra.iot (modelsFinEquations.{u, 0, u} V.equations) (X.vars : Type) x) = X.gen x :=
  FreeAlgebra.liftOfMem_iot ((V.models_iff_mem_modelsFinEquations X.carrier).mp X.models) X.gen x

end FreeAlgObj
end FreeAlgCat

/-! ### 3. IBN, Strongly Stable Automorphisms, and $\mathfrak{A} = \mathfrak{Y}\mathfrak{S}$ -/

section PlotkinZhitomirski

variable {L : Language.{u, 0}}

/-- The IBN (Invariant Basis Number) property for a variety `V`: two finitely generated free
algebras in $\Theta^0$ are isomorphic iff their generating sets have equal cardinality. -/
def HasIBN (V : L.Variety) : Prop :=
  ∀ X Y : FreeAlgObj V, Nonempty (X ≅ Y) ↔ X.vars.card = Y.vars.card

/-- Definitional equality for `HasIBN`. -/
theorem hasIBN_def (V : L.Variety) :
    HasIBN V = ∀ X Y : FreeAlgObj V, Nonempty (X ≅ Y) ↔ X.vars.card = Y.vars.card := rfl

/-- An automorphism `Φ : CatAut (FreeAlgObj V)` is *strongly stable* if it fixes every object
strictly and acts on morphisms via conjugation by a family of bijections
`s X : X.carrier ≃ X.carrier` fixing every generator `X.gen x`. -/
def IsStronglyStable {V : L.Variety} (Φ : CatAut (FreeAlgObj V)) : Prop :=
  ∃ hobj : ∀ X : FreeAlgObj V, Φ.toFunctor.obj X = X,
    ∃ s : ∀ X : FreeAlgObj V, X.carrier ≃ X.carrier,
      (∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
        (eqToHom (hobj D).symm ≫ Φ.toFunctor.map α ≫ eqToHom (hobj F)).hom d =
          s F (α.hom ((s D).symm d))) ∧
      (∀ (X : FreeAlgObj V) (x : X.vars), s X (X.gen x) = X.gen x)

/-- Definitional equality for `IsStronglyStable`. -/
theorem isStronglyStable_def {V : L.Variety} (Φ : CatAut (FreeAlgObj V)) :
    IsStronglyStable Φ =
      ∃ hobj : ∀ X : FreeAlgObj V, Φ.toFunctor.obj X = X,
        ∃ s : ∀ X : FreeAlgObj V, X.carrier ≃ X.carrier,
          (∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
            (eqToHom (hobj D).symm ≫ Φ.toFunctor.map α ≫ eqToHom (hobj F)).hom d =
              s F (α.hom ((s D).symm d))) ∧
          (∀ (X : FreeAlgObj V) (x : X.vars), s X (X.gen x) = X.gen x) := rfl

private theorem eqToHom_conj_comp {C : Type u} [Category.{v} C] {F G : C ⥤ C}
    (hF : ∀ X : C, F.obj X = X) (hG : ∀ X : C, G.obj X = X) {X Y : C} (α : X ⟶ Y) :
    eqToHom (by simp [hF, hG] : (F ⋙ G).obj X = X).symm ≫ (F ⋙ G).map α ≫
      eqToHom (by simp [hF, hG] : (F ⋙ G).obj Y = Y) =
      eqToHom (hG X).symm ≫ G.map (eqToHom (hF X).symm ≫ F.map α ≫ eqToHom (hF Y)) ≫
        eqToHom (hG Y) := by
  simp only [Functor.map_comp, eqToHom_map, Functor.comp_map, Category.assoc]
  rw [← Category.assoc (eqToHom (hG X).symm), eqToHom_trans, eqToHom_trans]

/-- The subgroup `𝔖` of all strongly stable automorphisms of `FreeAlgObj V`. -/
def stronglyStableSubgroup (V : L.Variety) : Subgroup (CatAut (FreeAlgObj V)) where
  carrier := {Φ | IsStronglyStable Φ}
  one_mem' := ⟨fun _ ↦ rfl, fun X ↦ _root_.Equiv.refl X.carrier,
    fun α d ↦ by simp, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro Φ Ψ ⟨hΦ, sΦ, hsΦ, hgΦ⟩ ⟨hΨ, sΨ, hsΨ, hgΨ⟩
    refine ⟨fun X ↦ by simp [hΨ, hΦ], fun X ↦ (sΨ X).trans (sΦ X), fun {D F} α d ↦ ?_,
      fun X x ↦ by simp [hgΨ, hgΦ]⟩
    have hcomp : eqToHom (by simp [hΨ, hΦ] : (Φ * Ψ).toFunctor.obj D = D).symm ≫
        (Φ * Ψ).toFunctor.map α ≫
        eqToHom (by simp [hΨ, hΦ] : (Φ * Ψ).toFunctor.obj F = F) =
        eqToHom (hΦ D).symm ≫ Φ.toFunctor.map (eqToHom (hΨ D).symm ≫ Ψ.toFunctor.map α ≫
          eqToHom (hΨ F)) ≫ eqToHom (hΦ F) :=
      eqToHom_conj_comp hΨ hΦ α
    have hstep := FreeAlgObj.congr_hom hcomp d
    rw [hstep, hsΦ, hsΨ]
    rfl
  inv_mem' := by
    rintro Φ ⟨hΦ, sΦ, hsΦ, hgΦ⟩
    have hinv : ∀ X : FreeAlgObj V, Φ.invFunctor.obj X = X := fun X ↦ by
      have := Φ.inv_obj_obj X; rwa [hΦ X] at this
    refine ⟨hinv, fun X ↦ (sΦ X).symm, fun {D F} α d ↦ ?_, fun X x ↦ ?_⟩
    · let β : D ⟶ F := eqToHom (hinv D).symm ≫ Φ.invFunctor.map α ≫ eqToHom (hinv F)
      have hΦβ : eqToHom (hΦ D).symm ≫ Φ.toFunctor.map β ≫ eqToHom (hΦ F) = α := by
        have hc := eqToHom_conj_comp hinv hΦ α
        have hcomp := Functor.congr_hom Φ.inv_comp α
        rw [← hc, hcomp]
        simp [Category.assoc]
      have hact := hsΦ β (sΦ D d)
      rw [hΦβ] at hact
      have := congrArg (sΦ F).symm hact
      simpa [β] using this.symm
    · exact (sΦ X).injective (by simp [hgΦ X x])

/-- Membership in `stronglyStableSubgroup V` is equivalent to `IsStronglyStable`. -/
@[simp, grind =] theorem mem_stronglyStableSubgroup {V : L.Variety}
    {Φ : CatAut (FreeAlgObj V)} :
    Φ ∈ stronglyStableSubgroup V ↔ IsStronglyStable Φ := Iff.rfl

private theorem card_coprod_eq_of_IBN {V : L.Variety} (hIBN : HasIBN V) (k : ℕ)
    (Y Z : FreeAlgObj V) (ι : Fin k → (Y ⟶ Z))
    (hcop : ∀ W : FreeAlgObj V, Function.Bijective (fun f : Z ⟶ W ↦ fun i : Fin k ↦ ι i ≫ f)) :
    Z.vars.card = k * Y.vars.card := by
  classical
  let m := Y.vars.card
  let U : FreeAlgObj V := FreeAlgObj.ofRange V (k * m)
  let eY : Y.vars ≃ Fin m := Y.vars.equivFin
  let eProd : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
  let eU : Fin (k * m) ≃ U.vars := FreeAlgObj.rangeEquiv V (k * m)
  let j : Fin k → (Y ⟶ U) := fun i ↦
    FreeAlgObj.ofHom (Y.lift U.models fun y ↦ U.gen (eU (eProd (i, eY y))))
  have hj : ∀ W : FreeAlgObj V,
      Function.Bijective (fun f : U ⟶ W ↦ fun i : Fin k ↦ j i ≫ f) := fun W ↦ by
    refine ⟨fun f₁ f₂ h ↦ FreeAlgObj.mor_ext_fin fun idx ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨⟨i, r⟩, hr⟩ := eProd.surjective idx
      have hi := FreeAlgObj.congr_hom (congrFun h i) (Y.gen (eY.symm r))
      simpa [j, hr, FreeAlgObj.finGen] using hi
    · refine ⟨FreeAlgObj.ofHom (FreeAlgObj.finLift V (k * m) W.models
        (fun idx ↦ (g (eProd.symm idx).1).hom (Y.gen (eY.symm (eProd.symm idx).2)))),
        funext fun i ↦ ?_⟩
      exact FreeAlgObj.mor_ext_gen fun y ↦ by
        simp [j, FreeAlgObj.finLift, U, eU]
  obtain ⟨fZU, hfZU⟩ := (hcop U).2 j
  obtain ⟨fUZ, hfUZ⟩ := (hj Z).2 ι
  have h1 : fZU ≫ fUZ = 𝟙 Z := (hcop Z).1 (funext fun i ↦ by
    have hfi : ι i ≫ fZU = j i := congrFun hfZU i
    have hgi : j i ≫ fUZ = ι i := congrFun hfUZ i
    change ι i ≫ fZU ≫ fUZ = ι i ≫ 𝟙 Z
    rw [← Category.assoc, hfi, hgi, Category.comp_id])
  have h2 : fUZ ≫ fZU = 𝟙 U := (hj U).1 (funext fun i ↦ by
    have hfi : j i ≫ fUZ = ι i := congrFun hfUZ i
    have hgi : ι i ≫ fZU = j i := congrFun hfZU i
    change j i ≫ fUZ ≫ fZU = j i ≫ 𝟙 U
    rw [← Category.assoc, hfi, hgi, Category.comp_id])
  have hcard := (hIBN Z U).mp ⟨⟨fZU, fUZ, h1, h2⟩⟩
  simpa [U, FreeAlgObj.ofRange_vars] using hcard

private theorem catAut_card_mul {V : L.Variety} (hIBN : HasIBN V)
    (Φ : CatAut (FreeAlgObj V)) (X : FreeAlgObj V) :
    (Φ.toFunctor.obj X).vars.card =
      X.vars.card * (Φ.toFunctor.obj (FreeAlgObj.ofRange V 1)).vars.card := by
  classical
  let eX : X.vars ≃ Fin X.vars.card := X.vars.equivFin
  let ι : Fin X.vars.card → (FreeAlgObj.ofRange V 1 ⟶ X) := fun i ↦
    FreeAlgObj.elemHom X (X.gen (eX.symm i))
  have hcop : ∀ W : FreeAlgObj V,
      Function.Bijective (fun f : X ⟶ W ↦ fun i : Fin X.vars.card ↦ ι i ≫ f) := fun W ↦ by
    refine ⟨fun f₁ f₂ h ↦ FreeAlgObj.mor_ext_gen fun x ↦ ?_, fun g ↦ ?_⟩
    · have := FreeAlgObj.congr_hom (congrFun h (eX x)) (FreeAlgObj.finGen V 1 0)
      simpa [ι] using this
    · refine ⟨FreeAlgObj.ofHom (X.lift W.models (fun x ↦ (g (eX x)).hom (FreeAlgObj.finGen V 1 0))),
        funext fun i ↦ ?_⟩
      exact FreeAlgObj.mor_ext_fin fun r ↦ by fin_cases r; simp [ι]
  refine card_coprod_eq_of_IBN hIBN X.vars.card (Φ.toFunctor.obj (FreeAlgObj.ofRange V 1))
    (Φ.toFunctor.obj X) (fun i ↦ Φ.toFunctor.map (ι i)) fun W ↦ ?_
  have hbijW := hcop (Φ.invFunctor.obj W)
  have hW : Φ.toFunctor.obj (Φ.invFunctor.obj W) = W := Φ.obj_inv_obj W
  constructor
  · intro f₁ f₂ hf
    let g₁ : X ⟶ Φ.invFunctor.obj W := Φ.mapEquiv.symm (f₁ ≫ eqToHom hW.symm)
    let g₂ : X ⟶ Φ.invFunctor.obj W := Φ.mapEquiv.symm (f₂ ≫ eqToHom hW.symm)
    have hg : (fun i ↦ ι i ≫ g₁) = (fun i ↦ ι i ≫ g₂) := funext fun i ↦ by
      apply Φ.mapEquiv.injective
      simp only [CatAut.mapEquiv_apply, Functor.map_comp, g₁, g₂]
      have hfg1 : Φ.toFunctor.map (Φ.mapEquiv.symm (f₁ ≫ eqToHom hW.symm)) =
          f₁ ≫ eqToHom hW.symm := Φ.mapEquiv.apply_symm_apply _
      have hfg2 : Φ.toFunctor.map (Φ.mapEquiv.symm (f₂ ≫ eqToHom hW.symm)) =
          f₂ ≫ eqToHom hW.symm := Φ.mapEquiv.apply_symm_apply _
      have hfi : Φ.toFunctor.map (ι i) ≫ f₁ = Φ.toFunctor.map (ι i) ≫ f₂ := congrFun hf i
      rw [hfg1, hfg2, ← Category.assoc, ← Category.assoc, hfi]
    have hgEq : g₁ = g₂ := hbijW.1 hg
    have := congrArg (fun g ↦ Φ.mapEquiv g ≫ eqToHom hW) hgEq
    simpa [g₁, g₂, Category.assoc] using this
  · intro u
    let u' : Fin X.vars.card → (FreeAlgObj.ofRange V 1 ⟶ Φ.invFunctor.obj W) := fun i ↦
      Φ.mapEquiv.symm (u i ≫ eqToHom hW.symm)
    obtain ⟨g, hg⟩ := hbijW.2 u'
    refine ⟨Φ.mapEquiv g ≫ eqToHom hW, funext fun i ↦ ?_⟩
    have hgi := congrArg (fun h ↦ Φ.mapEquiv h ≫ eqToHom hW) (congrFun hg i)
    simpa [u', Functor.map_comp, Category.assoc] using hgi

/-- Under `HasIBN V`, every strict automorphism of `FreeAlgObj V` preserves generator
cardinality. -/
theorem catAut_preserves_card {V : L.Variety} (hIBN : HasIBN V)
    (Φ : CatAut (FreeAlgObj V)) (X : FreeAlgObj V) :
    (Φ.toFunctor.obj X).vars.card = X.vars.card := by
  let F1 := FreeAlgObj.ofRange V 1
  have h1 := catAut_card_mul hIBN Φ⁻¹ (Φ.toFunctor.obj F1)
  have h2 := catAut_card_mul hIBN Φ F1
  simp only [CatAut.inv_toFunctor, CatAut.inv_obj_obj] at h1 h2
  have hmul : (Φ.toFunctor.obj F1).vars.card * (Φ.invFunctor.obj F1).vars.card = 1 := by
    simpa [F1, FreeAlgObj.ofRange_vars] using h1.symm
  have hcard1 : (Φ.toFunctor.obj F1).vars.card = 1 :=
    Nat.eq_one_of_mul_eq_one_right hmul
  rw [catAut_card_mul hIBN Φ X, hcard1, mul_one]

/-- **Plotkin–Zhitomirski decomposition** ($\mathfrak{A} = \mathfrak{Y}\mathfrak{S}$): under the IBN
property, every strict automorphism `Φ` of `FreeAlgObj V` decomposes as `Φ = Υ * S` with `Υ`
inner and `S` strongly stable. -/
theorem catAut_decomp_inner_stronglyStable {V : L.Variety} (hIBN : HasIBN V)
    (Φ : CatAut (FreeAlgObj V)) :
    ∃ Υ ∈ innerAutSubgroup (FreeAlgObj V),
      ∃ S ∈ stronglyStableSubgroup V, Φ = Υ * S := by
  have hex : ∀ X : FreeAlgObj V, Nonempty (X ≅ Φ.toFunctor.obj X) := fun X ↦
    (hIBN X (Φ.toFunctor.obj X)).mpr (catAut_preserves_card hIBN Φ X).symm
  let e : ∀ X : FreeAlgObj V, X ≅ Φ.toFunctor.obj X := fun X ↦ Classical.choice (hex X)
  let Υ₁ : CatAut (FreeAlgObj V) := CatAut.ofIsoFamily Φ.objEquiv e
  have hΥ₁ : Υ₁ ∈ innerAutSubgroup (FreeAlgObj V) := isInnerAut_ofIsoFamily Φ.objEquiv e
  let Ψ : CatAut (FreeAlgObj V) := Υ₁⁻¹ * Φ
  have hΨobj : ∀ X : FreeAlgObj V, Ψ.toFunctor.obj X = X := fun X ↦ Φ.inv_obj_obj X
  have hΨinvObj : ∀ X : FreeAlgObj V, Ψ.invFunctor.obj X = X := fun X ↦ by
    have := Ψ.inv_obj_obj X; rwa [hΨobj X] at this
  let act : ∀ {D F : FreeAlgObj V}, (D ⟶ F) → (D ⟶ F) := fun {D F} α ↦
    eqToHom (hΨobj D).symm ≫ Ψ.toFunctor.map α ≫ eqToHom (hΨobj F)
  let actInv : ∀ {D F : FreeAlgObj V}, (D ⟶ F) → (D ⟶ F) := fun {D F} α ↦
    eqToHom (hΨinvObj D).symm ≫ Ψ.invFunctor.map α ≫ eqToHom (hΨinvObj F)
  have hact_comp : ∀ {A B C : FreeAlgObj V} (f : A ⟶ B) (g : B ⟶ C),
      act (f ≫ g) = act f ≫ act g := fun f g ↦ by simp [act, Category.assoc]
  have hact_id : ∀ A : FreeAlgObj V, act (𝟙 A) = 𝟙 A := fun A ↦ by simp [act]
  have hact_inv : ∀ {A B : FreeAlgObj V} (f : A ⟶ B), actInv (act f) = f := fun {A B} f ↦ by
    have hc := eqToHom_conj_comp hΨobj hΨinvObj f
    have hcomp := Functor.congr_hom Ψ.comp_inv f
    dsimp only [act, actInv]; rw [← hc, hcomp]; simp [Category.assoc]
  have hinv_act : ∀ {A B : FreeAlgObj V} (f : A ⟶ B), act (actInv f) = f := fun {A B} f ↦ by
    have hc := eqToHom_conj_comp hΨinvObj hΨobj f
    have hcomp := Functor.congr_hom Ψ.inv_comp f
    dsimp only [act, actInv]; rw [← hc, hcomp]; simp [Category.assoc]
  let t : ∀ F : FreeAlgObj V, F.carrier ≃ F.carrier := fun F ↦
    { toFun := fun f ↦ (act (FreeAlgObj.elemHom F f)).hom (FreeAlgObj.finGen V 1 0)
      invFun := fun f ↦ (actInv (FreeAlgObj.elemHom F f)).hom (FreeAlgObj.finGen V 1 0)
      left_inv := fun f ↦ by
        dsimp only
        have heq : FreeAlgObj.elemHom F
            ((act (FreeAlgObj.elemHom F f)).hom (FreeAlgObj.finGen V 1 0)) =
            act (FreeAlgObj.elemHom F f) :=
          FreeAlgObj.mor_ext_fin fun i ↦ by fin_cases i; simp
        rw [heq, hact_inv, FreeAlgObj.elemHom_hom_finGen]
      right_inv := fun f ↦ by
        dsimp only
        have heq : FreeAlgObj.elemHom F
            ((actInv (FreeAlgObj.elemHom F f)).hom (FreeAlgObj.finGen V 1 0)) =
            actInv (FreeAlgObj.elemHom F f) :=
          FreeAlgObj.mor_ext_fin fun i ↦ by fin_cases i; simp
        rw [heq, hinv_act, FreeAlgObj.elemHom_hom_finGen] }
  have ht_elem : ∀ (F : FreeAlgObj V) (f : F.carrier),
      act (FreeAlgObj.elemHom F f) = FreeAlgObj.elemHom F (t F f) := fun F f ↦
    FreeAlgObj.mor_ext_fin fun i ↦ by fin_cases i; rfl
  have ht_act : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (act α).hom (t D d) = t F (α.hom d) := fun {D F} α d ↦ by
    have h := congrArg
      (fun h : FreeAlgObj.ofRange V 1 ⟶ F ↦ h.hom (FreeAlgObj.finGen V 1 0))
      (hact_comp (FreeAlgObj.elemHom D d) α)
    rw [FreeAlgObj.comp_elemHom, ht_elem, ht_elem] at h
    simpa using h.symm
  have ht_actInv : ∀ {D F : FreeAlgObj V} (α : D ⟶ F) (d : D.carrier),
      (actInv α).hom ((t D).symm d) = (t F).symm (α.hom d) := fun {D F} α d ↦ by
    have h := ht_act (actInv α) ((t D).symm d)
    rw [hinv_act, (t D).apply_symm_apply] at h
    exact ((t F).symm_apply_eq.mpr h).symm
  let v : ∀ F : FreeAlgObj V, F ⟶ F := fun F ↦
    FreeAlgObj.ofHom (F.lift F.models fun x ↦ t F (F.gen x))
  let w : ∀ F : FreeAlgObj V, F ⟶ F := fun F ↦
    FreeAlgObj.ofHom (F.lift F.models fun x ↦ (t F).symm (F.gen x))
  have hv_inv1 : ∀ F : FreeAlgObj V, v F ≫ act (w F) = 𝟙 F := fun F ↦
    FreeAlgObj.mor_ext_gen fun x ↦ by
      simp only [FreeAlgObj.comp_hom_apply, FreeAlgObj.id_hom_apply, v, FreeAlgObj.ofHom_hom,
        FreeAlgObj.lift_gen]
      rw [ht_act (w F) (F.gen x)]; simp [w]
  have hw_inv : ∀ F : FreeAlgObj V, w F ≫ actInv (v F) = 𝟙 F := fun F ↦
    FreeAlgObj.mor_ext_gen fun x ↦ by
      simp only [FreeAlgObj.comp_hom_apply, FreeAlgObj.id_hom_apply, w, FreeAlgObj.ofHom_hom,
        FreeAlgObj.lift_gen]
      rw [ht_actInv (v F) (F.gen x)]; simp [v]
  have hv_inv2 : ∀ F : FreeAlgObj V, act (w F) ≫ v F = 𝟙 F := fun F ↦ by
    calc act (w F) ≫ v F = act (w F) ≫ act (actInv (v F)) := by rw [hinv_act]
      _ = act (w F ≫ actInv (v F)) := (hact_comp _ _).symm
      _ = act (𝟙 F) := by rw [hw_inv]
      _ = 𝟙 F := hact_id F
  let vIso : ∀ F : FreeAlgObj V, F ≅ F := fun F ↦ ⟨v F, act (w F), hv_inv1 F, hv_inv2 F⟩
  let Υ₂ : CatAut (FreeAlgObj V) := CatAut.ofIsoFamily (_root_.Equiv.refl _) vIso
  have hΥ₂ : Υ₂ ∈ innerAutSubgroup (FreeAlgObj V) :=
    isInnerAut_ofIsoFamily (_root_.Equiv.refl _) vIso
  let Υ : CatAut (FreeAlgObj V) := Υ₁ * Υ₂
  have hΥ : Υ ∈ innerAutSubgroup (FreeAlgObj V) := (innerAutSubgroup (FreeAlgObj V)).mul_mem hΥ₁ hΥ₂
  let S : CatAut (FreeAlgObj V) := Υ₂⁻¹ * Ψ
  refine ⟨Υ, hΥ, S, ?_, by simp [Υ, S, Ψ, mul_assoc]⟩
  have hSobj : ∀ X : FreeAlgObj V, S.toFunctor.obj X = X := fun X ↦ hΨobj X
  let s : ∀ F : FreeAlgObj V, F.carrier ≃ F.carrier := fun F ↦
    (t F).trans
      { toFun := (vIso F).inv.hom
        invFun := (vIso F).hom.hom
        left_inv := fun y ↦ by
          simpa only [FreeAlgObj.comp_hom_apply, FreeAlgObj.id_hom_apply] using
            FreeAlgObj.congr_hom (vIso F).inv_hom_id y
        right_inv := fun y ↦ by
          simpa only [FreeAlgObj.comp_hom_apply, FreeAlgObj.id_hom_apply] using
            FreeAlgObj.congr_hom (vIso F).hom_inv_id y }
  refine ⟨hSobj, s, fun {D F} α d ↦ ?_, fun X x ↦ ?_⟩
  · let hΥ₂obj : ∀ X : FreeAlgObj V, Υ₂.invFunctor.obj X = X := fun _ ↦ rfl
    have hconj : eqToHom (hSobj D).symm ≫ S.toFunctor.map α ≫ eqToHom (hSobj F) =
        (vIso D).hom ≫ act α ≫ (vIso F).inv := by
      have hc := eqToHom_conj_comp hΨobj hΥ₂obj α
      change eqToHom (hSobj D).symm ≫ (Ψ.toFunctor ⋙ Υ₂.invFunctor).map α ≫ eqToHom (hSobj F) = _
      rw [hc]
      simp only [Υ₂, CatAut.ofIsoFamily_refl_inv_map]
      rfl
    rw [hconj]
    simp only [FreeAlgObj.comp_hom_apply, s, _root_.Equiv.trans_apply]
    have hact_eq := ht_act α ((t D).symm ((vIso D).hom.hom d))
    rw [(t D).apply_symm_apply] at hact_eq
    rw [hact_eq]; rfl
  · simp only [s, _root_.Equiv.trans_apply]
    have hvx : (vIso X).hom.hom (X.gen x) = t X (X.gen x) := by simp [vIso, v]
    rw [← hvx]
    exact FreeAlgObj.congr_hom (vIso X).hom_inv_id (X.gen x)

/-- Quotient isomorphism
$\mathfrak{A}/\mathfrak{Y} \cong \mathfrak{S}/(\mathfrak{S} \cap \mathfrak{Y})$
under the IBN property. -/
noncomputable def autQuotInnerMulEquivStronglyStableQuot {V : L.Variety} (hIBN : HasIBN V) :
    (CatAut (FreeAlgObj V) ⧸ innerAutSubgroup (FreeAlgObj V)) ≃*
      (stronglyStableSubgroup V ⧸
        (innerAutSubgroup (FreeAlgObj V)).subgroupOf (stronglyStableSubgroup V)) :=
  let N := innerAutSubgroup (FreeAlgObj V)
  let H := stronglyStableSubgroup V
  let φ : H →* CatAut (FreeAlgObj V) ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : φ.ker = N.subgroupOf H := by
    ext x; simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨Φ, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨Υ, hΥ, S, hS, rfl⟩ := catAut_decomp_inner_stronglyStable hIBN Φ
    refine ⟨⟨S, hS⟩, ?_⟩
    have hqΥ : QuotientGroup.mk' N Υ = 1 := (QuotientGroup.eq_one_iff _).mpr hΥ
    change QuotientGroup.mk' N S = QuotientGroup.mk' N (Υ * S)
    rw [map_mul, hqΥ, one_mul]
  ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)).symm

@[simp] theorem autQuotInnerMulEquivStronglyStableQuot_mk_stronglyStable {V : L.Variety}
    (hIBN : HasIBN V) {S : CatAut (FreeAlgObj V)} (hS : S ∈ stronglyStableSubgroup V) :
    autQuotInnerMulEquivStronglyStableQuot hIBN
      (QuotientGroup.mk (s := innerAutSubgroup (FreeAlgObj V)) S) =
      QuotientGroup.mk
        (s := (innerAutSubgroup (FreeAlgObj V)).subgroupOf (stronglyStableSubgroup V)) ⟨S, hS⟩ := by
  apply (autQuotInnerMulEquivStronglyStableQuot hIBN).symm.injective
  rw [MulEquiv.symm_apply_apply]; rfl

end PlotkinZhitomirski
end Papers.arxiv_1106_4853
