module

public import Papers.arxiv_1106_4853.VerbalAlgGeom

/-!
# Universal Algebraic Geometry and Automorphic Equivalence of Verbal Algebras

This module formalizes the universal-algebraic geometry definitions and invariance theorem from
Sections 1 and 5 of A. Tsurkov, *Automorphic Equivalence of Linear Algebras*
(`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain):

1. Solution sets (`solSet`), equation congruences (`eqCong`), algebraic closure (`algClosure`),
   `H`-closed congruences (`IsHClosed`, `ClosedCong`), and identity congruences (`idCong`).
2. Geometric equivalence (`GeomEquiv`), the category of coordinate algebras (`CoordAlgObj`,
   `coordNatEpi`), strict category isomorphisms (`CatIso`), and automorphic equivalence
   (`AutomEquiv`).
3. Remark 5.1 (`closedCongEquivVerbalAlgebra`, `idCong_verbalAlgebra`) and Theorem 5.1 of Tsurkov
   2007 (`automEquiv_verbalAlgebra`), establishing `AutomEquiv V H (VerbalAlgebra W H hH)` for any
   admissible word family `W`.

## Main declarations

- `solSet`, `eqCong`, `algClosure`, `congToSet`, `IsHClosed`, `ClosedCong`, `idCong`,
  `idCong_mem_closedCong`, `idCong_le_of_mem_closedCong`
- `GeomEquiv`, `geomEquiv_iff_closedCong`, `idCong_eq_of_geomEquiv`, `CoordAlgObj`,
  `CoordAlgObj.coordNatEpi`, `CatIso`, `AutomEquiv`
- `closedCongEquivVerbalAlgebra`, `closedCongEquivVerbalAlgebra_rel`,
  `closedCongEquivVerbalAlgebra_symm_rel`, `idCong_verbalAlgebra`, `automEquiv_verbalAlgebra`

## Source correspondence

All references are to `main.tex`:
- Section 1 (`\label{automorphic_equivalence}`, lines 178–238): `solSet`, `eqCong`, `algClosure`,
  `IsHClosed`, `ClosedCong`, `idCong`, `GeomEquiv`, `CoordAlgObj`, `CoordAlgObj.coordNatEpi`,
  `CatIso`, `AutomEquiv`.
- Section 5 (Tsurkov 2007 Theorem 5.1 & Remark 5.1, `\label{closed_bijection}`, lines 1213,
  1231–1240): `closedCongEquivVerbalAlgebra`, `idCong_verbalAlgebra`, `automEquiv_verbalAlgebra`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

/-! ### 1. Universal Algebraic Geometry, Geometric Equivalence, and Automorphic Equivalence -/

section UniversalAlgGeom

variable {L : Language.{u, 0}}

/-- Solution set $T'_H = \{\mu \in \mathrm{Hom}(F(X), H) \mid T \subseteq \ker \mu\}$ of a
set of equations `T : Set (X.carrier × X.carrier)` in `H`. -/
def solSet (V : L.Variety) {H : Type w} [L.Structure H] (X : FreeAlgObj V)
    (T : Set (X.carrier × X.carrier)) : Set (X.carrier →[L] H) :=
  { μ | ∀ p ∈ T, μ p.1 = μ p.2 }

theorem solSet_def (V : L.Variety) {H : Type w} [L.Structure H] (X : FreeAlgObj V)
    (T : Set (X.carrier × X.carrier)) :
    solSet V X T = { μ : X.carrier →[L] H | ∀ p ∈ T, μ p.1 = μ p.2 } := rfl

@[simp, grind =] theorem mem_solSet_iff (V : L.Variety) {H : Type w} [L.Structure H]
    (X : FreeAlgObj V) (T : Set (X.carrier × X.carrier)) (μ : X.carrier →[L] H) :
    μ ∈ solSet V (H := H) X T ↔ ∀ p ∈ T, μ p.1 = μ p.2 := Iff.rfl

/-- Equation congruence $R'_H = \bigcap_{\mu \in R} \ker \mu$ defined by a set of points `R`
in `X.carrier →[L] H`. -/
def eqCong (V : L.Variety) {H : Type w} [L.Structure H] (X : FreeAlgObj V)
    (R : Set (X.carrier →[L] H)) : L.Congruence X.carrier :=
  ⨅ μ ∈ R, Congruence.ker μ

theorem eqCong_def (V : L.Variety) {H : Type w} [L.Structure H] (X : FreeAlgObj V)
    (R : Set (X.carrier →[L] H)) :
    eqCong V X R = ⨅ μ ∈ R, Congruence.ker μ := rfl

@[simp, grind =] theorem eqCong_rel (V : L.Variety) {H : Type w} [L.Structure H]
    (X : FreeAlgObj V) (R : Set (X.carrier →[L] H)) (a b : X.carrier) :
    eqCong V X R a b ↔ ∀ μ ∈ R, μ a = μ b := by
  simp [eqCong_def]

/-- Algebraic closure $T''_H = (T'_H)'_H$ of a set of equations `T : Set (X.carrier × X.carrier)`
with respect to `H`. -/
def algClosure (V : L.Variety) (H : Type w) [L.Structure H] {X : FreeAlgObj V}
    (T : Set (X.carrier × X.carrier)) : L.Congruence X.carrier :=
  eqCong V X (solSet V (H := H) X T)

theorem algClosure_def (V : L.Variety) (H : Type w) [L.Structure H] {X : FreeAlgObj V}
    (T : Set (X.carrier × X.carrier)) :
    algClosure V H T = eqCong V X (solSet V (H := H) X T) := rfl

@[simp, grind =] theorem algClosure_rel (V : L.Variety) (H : Type w) [L.Structure H]
    {X : FreeAlgObj V} (T : Set (X.carrier × X.carrier)) (a b : X.carrier) :
    algClosure V H T a b ↔ ∀ μ : X.carrier →[L] H, (∀ p ∈ T, μ p.1 = μ p.2) → μ a = μ b := by
  simp [algClosure_def]

/-- Every pair `(a, b) ∈ T` lies in the algebraic closure `algClosure V H T`. -/
theorem rel_of_mem_algClosure {V : L.Variety} {H : Type w} [L.Structure H]
    {X : FreeAlgObj V} {T : Set (X.carrier × X.carrier)} {p : X.carrier × X.carrier}
    (hp : p ∈ T) : algClosure V H T p.1 p.2 :=
  (algClosure_rel V H T p.1 p.2).mpr fun _ hμ ↦ hμ p hp

/-- Algebraic closure `algClosure V H` is monotone with respect to inclusion of equation sets. -/
theorem algClosure_mono {V : L.Variety} {H : Type w} [L.Structure H] {X : FreeAlgObj V}
    {T₁ T₂ : Set (X.carrier × X.carrier)} (h : T₁ ⊆ T₂) :
    algClosure V H T₁ ≤ algClosure V H T₂ := fun a b hab ↦
  (algClosure_rel V H T₂ a b).mpr fun μ hμ ↦
    (algClosure_rel V H T₁ a b).mp hab μ fun p hp ↦ hμ p (h hp)

/-- View a congruence `c : L.Congruence X.carrier` as a subset of pairs in
`X.carrier × X.carrier`. -/
def congToSet {V : L.Variety} {X : FreeAlgObj V} (c : L.Congruence X.carrier) :
    Set (X.carrier × X.carrier) :=
  { p | c p.1 p.2 }

@[simp, grind =] theorem mem_congToSet {V : L.Variety} {X : FreeAlgObj V}
    (c : L.Congruence X.carrier) {p : X.carrier × X.carrier} :
    p ∈ congToSet c ↔ c p.1 p.2 := Iff.rfl

/-- An `L`-congruence `c` on `X.carrier` is *`H`-closed* if `algClosure V H (congToSet c) = c`. -/
def IsHClosed (V : L.Variety) (H : Type w) [L.Structure H] {X : FreeAlgObj V}
    (c : L.Congruence X.carrier) : Prop :=
  algClosure V H (congToSet c) = c

theorem isHClosed_def (V : L.Variety) (H : Type w) [L.Structure H] {X : FreeAlgObj V}
    (c : L.Congruence X.carrier) :
    IsHClosed V H c = (algClosure V H (congToSet c) = c) := rfl

/-- Every equation congruence `eqCong V X R` defined by a set of homomorphisms `R` is `H`-closed. -/
theorem eqCong_isHClosed (V : L.Variety) {H : Type w} [L.Structure H] (X : FreeAlgObj V)
    (R : Set (X.carrier →[L] H)) : IsHClosed V H (eqCong V X R) := by
  ext a b
  rw [algClosure_rel, eqCong_rel]
  refine ⟨fun h μ hμ ↦ h μ fun p hp ↦ (eqCong_rel V X R p.1 p.2).mp hp μ hμ, fun h μ hμ ↦ ?_⟩
  exact hμ (a, b) ((eqCong_rel V X R a b).mpr h)

/-- The algebraic closure `algClosure V H T` is always `H`-closed. -/
theorem algClosure_isHClosed (V : L.Variety) (H : Type w) [L.Structure H] {X : FreeAlgObj V}
    (T : Set (X.carrier × X.carrier)) : IsHClosed V H (algClosure V H T) :=
  eqCong_isHClosed V X (solSet V X T)

/-- `algClosure V H T` is the least `H`-closed congruence containing `T`. -/
theorem algClosure_le_of_isHClosed {V : L.Variety} {H : Type w} [L.Structure H]
    {X : FreeAlgObj V} {T : Set (X.carrier × X.carrier)} {c : L.Congruence X.carrier}
    (hT : ∀ p ∈ T, c p.1 p.2) (hc : IsHClosed V H c) : algClosure V H T ≤ c := by
  have hle : algClosure V H T ≤ algClosure V H (congToSet c) :=
    algClosure_mono fun p hp ↦ hT p hp
  rwa [hc] at hle

/-- The poset $Cl_H(F(X))$ of `H`-closed congruences on `X.carrier`. -/
@[ext] structure ClosedCong (V : L.Variety) (H : Type w) [L.Structure H]
    (X : FreeAlgObj V) : Type u where
  /-- Underlying `L`-congruence on `X.carrier`. -/
  val : L.Congruence X.carrier
  /-- Proof that `val` is `H`-closed. -/
  isHClosed : IsHClosed V H val

/-- Partial order on `ClosedCong V H X` induced by inclusion of congruences. -/
instance (V : L.Variety) (H : Type w) [L.Structure H] (X : FreeAlgObj V) :
    PartialOrder (ClosedCong V H X) where
  le c₁ c₂ := c₁.val ≤ c₂.val
  le_refl _ := le_refl _
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ClosedCong.ext (le_antisymm h₁ h₂)

/-- The identity congruence $\mathrm{Id}(H, X) = \bigcap_{\varphi \in \mathrm{Hom}(F(X), H)} \ker
\varphi$. -/
def idCong (V : L.Variety) (H : Type w) [L.Structure H] (X : FreeAlgObj V) :
    L.Congruence X.carrier :=
  eqCong V X (Set.univ : Set (X.carrier →[L] H))

theorem idCong_def (V : L.Variety) (H : Type w) [L.Structure H] (X : FreeAlgObj V) :
    idCong V H X = eqCong V X (Set.univ : Set (X.carrier →[L] H)) := rfl

@[simp, grind =] theorem idCong_rel (V : L.Variety) (H : Type w) [L.Structure H]
    (X : FreeAlgObj V) (a b : X.carrier) :
    idCong V H X a b ↔ ∀ φ : X.carrier →[L] H, φ a = φ b := by
  simp [idCong_def]

/-- The identity congruence `idCong V H X` coincides with the algebraic closure of `∅`. -/
theorem idCong_eq_algClosure_empty (V : L.Variety) (H : Type w) [L.Structure H]
    (X : FreeAlgObj V) :
    idCong V H X = algClosure V H (∅ : Set (X.carrier × X.carrier)) := by
  ext a b; simp

/-- The identity congruence `idCong V H X` is `H`-closed. -/
theorem idCong_mem_closedCong (V : L.Variety) (H : Type w) [L.Structure H] (X : FreeAlgObj V) :
    IsHClosed V H (idCong V H X) :=
  eqCong_isHClosed V X (Set.univ : Set (X.carrier →[L] H))

/-- The identity congruence `idCong V H X` is the least element of `ClosedCong V H X`. -/
theorem idCong_le_of_mem_closedCong {V : L.Variety} {H : Type w} [L.Structure H]
    {X : FreeAlgObj V} (T : ClosedCong V H X) : idCong V H X ≤ T.val := by
  rw [idCong_eq_algClosure_empty]
  exact algClosure_le_of_isHClosed (fun _ h ↦ False.elim h) T.isHClosed

/-- Two structures `H₁` and `H₂` are *geometrically equivalent* if `T''_{H₁} = T''_{H₂}` for every
finitely generated free algebra `X` and every set of equations `T ⊆ X.carrier × X.carrier`. -/
def GeomEquiv (V : L.Variety) (H₁ : Type w) (H₂ : Type w') [L.Structure H₁] [L.Structure H₂] :
    Prop :=
  ∀ (X : FreeAlgObj V) (T : Set (X.carrier × X.carrier)), algClosure V H₁ T = algClosure V H₂ T

theorem geomEquiv_def (V : L.Variety) (H₁ : Type w) (H₂ : Type w')
    [L.Structure H₁] [L.Structure H₂] :
    GeomEquiv V H₁ H₂ =
      ∀ (X : FreeAlgObj V) (T : Set (X.carrier × X.carrier)),
        algClosure V H₁ T = algClosure V H₂ T := rfl

/-- Geometric equivalence holds if and only if `H₁` and `H₂` determine the exact same `H`-closed
congruences on every `X : FreeAlgObj V`. -/
theorem geomEquiv_iff_closedCong (V : L.Variety) (H₁ : Type w) (H₂ : Type w')
    [L.Structure H₁] [L.Structure H₂] :
    GeomEquiv V H₁ H₂ ↔
      ∀ (X : FreeAlgObj V) (c : L.Congruence X.carrier), IsHClosed V H₁ c ↔ IsHClosed V H₂ c := by
  constructor
  · intro h X c
    simp only [isHClosed_def, h X (congToSet c)]
  · intro h X T
    exact le_antisymm
      (algClosure_le_of_isHClosed (fun _ hp ↦ rel_of_mem_algClosure hp)
        ((h X _).mpr (algClosure_isHClosed V H₂ T)))
      (algClosure_le_of_isHClosed (fun _ hp ↦ rel_of_mem_algClosure hp)
        ((h X _).mp (algClosure_isHClosed V H₁ T)))

/-- Geometrically equivalent structures `H₁` and `H₂` have identical identity congruences
`idCong V H₁ X = idCong V H₂ X`. -/
theorem idCong_eq_of_geomEquiv {V : L.Variety} {H₁ : Type w} {H₂ : Type w'}
    [L.Structure H₁] [L.Structure H₂] (h : GeomEquiv V H₁ H₂) (X : FreeAlgObj V) :
    idCong V H₁ X = idCong V H₂ X := by
  rw [idCong_eq_algClosure_empty, idCong_eq_algClosure_empty, h X ∅]

/-- Objects of the category $C_\Theta(H)$ of coordinate algebras connected with `H`. -/
@[ext] structure CoordAlgObj (V : L.Variety) (H : Type w) [L.Structure H] : Type u where
  /-- Generating finitely generated free algebra `X : FreeAlgObj V`. -/
  freeObj : FreeAlgObj V
  /-- `H`-closed congruence `T ∈ Cl_H(F(X))` defining the coordinate quotient `F(X)/T`. -/
  cong : ClosedCong V H freeObj

namespace CoordAlgObj

section ExplicitVars
variable (V : L.Variety) (H : Type w) [L.Structure H]

/-- Underlying coordinate algebra carrier $F(X)/T$. -/
def carrier (A : CoordAlgObj V H) : Type u := A.cong.val.Quotient

/-- Quotient `L`-structure on the coordinate algebra carrier `A.carrier`. -/
instance instStructureCarrier (A : CoordAlgObj V H) : L.Structure A.carrier :=
  inferInstanceAs <| L.Structure A.cong.val.Quotient

/-- Natural quotient map $F(X) \to F(X)/T$. -/
def quotMk (A : CoordAlgObj V H) : A.freeObj.carrier →[L] A.carrier := A.cong.val.quotMk

/-- Every coordinate algebra models `V`. -/
theorem models (A : CoordAlgObj V H) : V.Models A.carrier :=
  A.freeObj.models.quotient A.cong.val

/-- Bundled morphisms in $C_\Theta(H)$. -/
structure Hom (A B : CoordAlgObj V H) : Type u where
  /-- Underlying `L`-homomorphism between coordinate algebras. -/
  hom : A.carrier →[L] B.carrier

/-- Category structure on `CoordAlgObj V H` with `L`-homomorphisms as morphisms. -/
instance instCategory : Category.{u} (CoordAlgObj V H) where
  Hom A B := Hom V H A B
  id A := ⟨Language.Hom.id L A.carrier⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The free coordinate object $F(X) / \mathrm{Id}(H, X)$ in $C_\Theta(H)$. -/
def idObj (X : FreeAlgObj V) : CoordAlgObj V H :=
  ⟨X, ⟨idCong V H X, idCong_mem_closedCong V H X⟩⟩

/-- Natural epimorphism $F(X)/\mathrm{Id}(H, X) \to F(X)/T$ in $C_\Theta(H)$. -/
def coordNatEpi {X : FreeAlgObj V} (T : ClosedCong V H X) :
    idObj V H X ⟶ ⟨X, T⟩ :=
  ⟨(idCong V H X).lift T.val.quotMk <| by
    intro a b hab
    exact (T.val.quotMk_eq_iff).mpr (idCong_le_of_mem_closedCong T hab)⟩

@[simp] theorem coordNatEpi_hom_toQuotient {X : FreeAlgObj V} (T : ClosedCong V H X)
    (a : X.carrier) :
    (coordNatEpi V H T).hom ((idCong V H X).toQuotient a) = T.val.toQuotient a := rfl

end ExplicitVars

section ImplicitVars
variable {V : L.Variety} {H : Type w} [L.Structure H]

@[simp] theorem id_hom (A : CoordAlgObj V H) :
    (𝟙 A : A ⟶ A).hom = Language.Hom.id L A.carrier := rfl

@[simp] theorem comp_hom {A B C : CoordAlgObj V H} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem mor_ext {A B : CoordAlgObj V H} {f g : A ⟶ B}
    (h : ∀ x : A.carrier, f.hom x = g.hom x) : f = g := by
  cases f; cases g; exact congrArg Hom.mk (Language.Hom.ext h)

/-- Congruence evaluation of equal morphisms `f = g` in `CoordAlgObj V H` at an element `x`. -/
theorem congr_hom {A B : CoordAlgObj V H} {f g : A ⟶ B} (h : f = g) (x : A.carrier) :
    f.hom x = g.hom x := by subst h; rfl

end ImplicitVars

end CoordAlgObj

/-- Strict isomorphism between two categories `C` and `D`. -/
structure CatIso (C : Type*) [Category C] (D : Type*) [Category D] where
  /-- Forward functor `C ⥤ D`. -/
  toFunctor : C ⥤ D
  /-- Inverse functor `D ⥤ C`. -/
  invFunctor : D ⥤ C
  /-- Left inverse strict functor identity. -/
  comp_inv : toFunctor ⋙ invFunctor = 𝟭 C
  /-- Right inverse strict functor identity. -/
  inv_comp : invFunctor ⋙ toFunctor = 𝟭 D

/-- Two structures `H₁` and `H₂` are *automorphically equivalent* if there exist a category
automorphism `Φ : CatAut (FreeAlgObj V)` and a category isomorphism
`Ψ : CatIso (CoordAlgObj V H₁) (CoordAlgObj V H₂)` satisfying Conditions A, B, and C. -/
def AutomEquiv (V : L.Variety) (H₁ : Type w) (H₂ : Type w')
    [L.Structure H₁] [L.Structure H₂] : Prop :=
  ∃ (Φ : CatAut (FreeAlgObj V)) (Ψ : CatIso (CoordAlgObj V H₁) (CoordAlgObj V H₂)),
    (∀ X : FreeAlgObj V,
      Ψ.toFunctor.obj (CoordAlgObj.idObj V H₁ X) =
        CoordAlgObj.idObj V H₂ (Φ.toFunctor.obj X)) ∧
    (∀ (X : FreeAlgObj V) (T : ClosedCong V H₁ X),
      ∃ Ttilde : ClosedCong V H₂ (Φ.toFunctor.obj X),
        Ψ.toFunctor.obj ⟨X, T⟩ = ⟨Φ.toFunctor.obj X, Ttilde⟩) ∧
    (∀ (X : FreeAlgObj V) (T : ClosedCong V H₁ X)
      (hA : Ψ.toFunctor.obj (CoordAlgObj.idObj V H₁ X) =
        CoordAlgObj.idObj V H₂ (Φ.toFunctor.obj X))
      (Ttilde : ClosedCong V H₂ (Φ.toFunctor.obj X))
      (hB : Ψ.toFunctor.obj ⟨X, T⟩ = ⟨Φ.toFunctor.obj X, Ttilde⟩),
      eqToHom hA.symm ≫ Ψ.toFunctor.map (CoordAlgObj.coordNatEpi V H₁ T) ≫ eqToHom hB =
        CoordAlgObj.coordNatEpi V H₂ Ttilde)

theorem automEquiv_def (V : L.Variety) (H₁ : Type w) (H₂ : Type w')
    [L.Structure H₁] [L.Structure H₂] :
    AutomEquiv V H₁ H₂ =
      ∃ (Φ : CatAut (FreeAlgObj V)) (Ψ : CatIso (CoordAlgObj V H₁) (CoordAlgObj V H₂)),
        (∀ X : FreeAlgObj V,
          Ψ.toFunctor.obj (CoordAlgObj.idObj V H₁ X) =
            CoordAlgObj.idObj V H₂ (Φ.toFunctor.obj X)) ∧
        (∀ (X : FreeAlgObj V) (T : ClosedCong V H₁ X),
          ∃ Ttilde : ClosedCong V H₂ (Φ.toFunctor.obj X),
            Ψ.toFunctor.obj ⟨X, T⟩ = ⟨Φ.toFunctor.obj X, Ttilde⟩) ∧
        (∀ (X : FreeAlgObj V) (T : ClosedCong V H₁ X)
          (hA : Ψ.toFunctor.obj (CoordAlgObj.idObj V H₁ X) =
            CoordAlgObj.idObj V H₂ (Φ.toFunctor.obj X))
          (Ttilde : ClosedCong V H₂ (Φ.toFunctor.obj X))
          (hB : Ψ.toFunctor.obj ⟨X, T⟩ = ⟨Φ.toFunctor.obj X, Ttilde⟩),
          eqToHom hA.symm ≫ Ψ.toFunctor.map (CoordAlgObj.coordNatEpi V H₁ T) ≫ eqToHom hB =
            CoordAlgObj.coordNatEpi V H₂ Ttilde) := rfl

private theorem coordAlgObj_eqToHom_toQuotient {V : L.Variety} {H : Type w} [L.Structure H]
    {X : FreeAlgObj V} {T₁ T₂ : ClosedCong V H X} (h : T₁ = T₂) (a : X.carrier) :
    (eqToHom (congrArg (CoordAlgObj.mk X) h :
        (⟨X, T₁⟩ : CoordAlgObj V H) = ⟨X, T₂⟩)).hom (T₁.val.toQuotient a) =
      T₂.val.toQuotient a := by
  subst h; rfl

private theorem coordAlgObj_eqToHom_toQuotient_obj {V : L.Variety} {H : Type w} [L.Structure H]
    {A B : CoordAlgObj V H} (hfree : A.freeObj = B.freeObj) (h : A = B) (a : A.freeObj.carrier) :
    (eqToHom h).hom (A.cong.val.toQuotient a) =
      B.cong.val.toQuotient (cast (congrArg FreeAlgObj.carrier hfree) a) := by
  subst h; rfl

/-! ### 2. Remark 5.1 and Theorem 5.1 (Automorphic Equivalence with Verbal Algebras) -/

section VerbalAlgGeomMain

variable {V : L.Variety} {W : WordFamily V} (hW : IsAdmissibleWordFamily W)
  {H : Type w} [L.Structure H] (hH : V.Models H)

/-- Map an `H_W*`-closed congruence `T` on `X` to the `H`-closed congruence `s_X(T)`. -/
noncomputable def closedCongVerbalToBase (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) : ClosedCong V H X where
  val := eqCong V X ((homVerbalEquiv hW X hH).symm '' solSet V X (congToSet T.val))
  isHClosed := eqCong_isHClosed V X _

/-- Map an `H`-closed congruence `T` on `X` back to an `H_W*`-closed congruence on `X`. -/
noncomputable def closedCongBaseToVerbal (X : FreeAlgObj V)
    (T : ClosedCong V H X) : ClosedCong V (VerbalAlgebra W H hH) X where
  val := eqCong V X (homVerbalEquiv hW X hH '' solSet V X (congToSet T.val))
  isHClosed := eqCong_isHClosed V X _

private theorem closedCongVerbalToBase_rel (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) (a b : X.carrier) :
    (closedCongVerbalToBase hW hH X T).val (admissibleIso hW X a).ofVerbal
        (admissibleIso hW X b).ofVerbal ↔ T.val a b := by
  have hrel : (closedCongVerbalToBase hW hH X T).val (admissibleIso hW X a).ofVerbal
        (admissibleIso hW X b).ofVerbal ↔
      algClosure V (VerbalAlgebra W H hH) (congToSet T.val) a b := by
    rw [closedCongVerbalToBase, eqCong_rel, algClosure_rel]
    constructor
    · intro h μ hμ
      have hα := h ((homVerbalEquiv hW X hH).symm μ) ⟨μ, hμ, rfl⟩
      have hμeq := DFunLike.congr_fun
        ((homVerbalEquiv hW X hH).apply_symm_apply μ)
      apply VerbalAlgebra.ext
      rw [← hμeq a, ← hμeq b, homVerbalEquiv_apply_ofVerbal, homVerbalEquiv_apply_ofVerbal]
      exact hα
    · rintro h α ⟨μ, hμ, hα⟩
      have hμeq := DFunLike.congr_fun ((homVerbalEquiv hW X hH).apply_symm_apply μ)
      have ha : α (admissibleIso hW X a).ofVerbal = (μ a).ofVerbal := by
        rw [← hα, ← homVerbalEquiv_apply_ofVerbal hW hH, hμeq a]
      have hb : α (admissibleIso hW X b).ofVerbal = (μ b).ofVerbal := by
        rw [← hα, ← homVerbalEquiv_apply_ofVerbal hW hH, hμeq b]
      rw [ha, hb]
      exact congrArg VerbalAlgebra.ofVerbal (h μ hμ)
  rw [hrel, T.isHClosed]

private theorem closedCongBaseToVerbal_rel (X : FreeAlgObj V)
    (T : ClosedCong V H X) (a b : X.carrier) :
    (closedCongBaseToVerbal hW hH X T).val a b ↔
      T.val (admissibleIso hW X a).ofVerbal (admissibleIso hW X b).ofVerbal := by
  have hrel : (closedCongBaseToVerbal hW hH X T).val a b ↔
      algClosure V H (congToSet T.val)
        (admissibleIso hW X a).ofVerbal (admissibleIso hW X b).ofVerbal := by
    rw [closedCongBaseToVerbal, eqCong_rel, algClosure_rel]
    constructor
    · intro h α hα
      have hμ := h (homVerbalEquiv hW X hH α) ⟨α, hα, rfl⟩
      exact congrArg VerbalAlgebra.ofVerbal hμ
    · rintro h μ ⟨α, hα, rfl⟩
      exact VerbalAlgebra.ext (h α hα)
  rw [hrel, T.isHClosed]

/-- Order isomorphism between `ClosedCong V (VerbalAlgebra W H hH) X` and `ClosedCong V H X`,
sending `T` to `s_X(T)`. -/
noncomputable def closedCongEquivVerbalAlgebra (X : FreeAlgObj V) :
    ClosedCong V (VerbalAlgebra W H hH) X ≃o ClosedCong V H X where
  toFun := closedCongVerbalToBase hW hH X
  invFun := closedCongBaseToVerbal hW hH X
  left_inv T := ClosedCong.ext <| Congruence.ext fun a b ↦ by
    rw [closedCongBaseToVerbal_rel, closedCongVerbalToBase_rel]
  right_inv T := ClosedCong.ext <| Congruence.ext fun a b ↦ by
    let x := (admissibleIso hW X).symm ⟨a⟩
    let y := (admissibleIso hW X).symm ⟨b⟩
    have hx : (admissibleIso hW X x).ofVerbal = a :=
      congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X).apply_symm_apply ⟨a⟩)
    have hy : (admissibleIso hW X y).ofVerbal = b :=
      congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X).apply_symm_apply ⟨b⟩)
    rw [← hx, ← hy, closedCongVerbalToBase_rel, closedCongBaseToVerbal_rel]
  map_rel_iff' {T₁ T₂} := by
    constructor
    · intro h a b hab
      rw [← closedCongVerbalToBase_rel hW hH X T₂ a b]
      exact h ((closedCongVerbalToBase_rel hW hH X T₁ a b).mpr hab)
    · intro h a b hab
      let x := (admissibleIso hW X).symm ⟨a⟩
      let y := (admissibleIso hW X).symm ⟨b⟩
      have hx : (admissibleIso hW X x).ofVerbal = a :=
        congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X).apply_symm_apply ⟨a⟩)
      have hy : (admissibleIso hW X y).ofVerbal = b :=
        congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X).apply_symm_apply ⟨b⟩)
      change (closedCongVerbalToBase hW hH X T₁).val a b at hab
      change (closedCongVerbalToBase hW hH X T₂).val a b
      rw [← hx, ← hy] at hab ⊢
      rw [closedCongVerbalToBase_rel] at hab ⊢
      exact h hab

/-- Congruence relation characterization of the forward map `closedCongEquivVerbalAlgebra`. -/
theorem closedCongEquivVerbalAlgebra_rel (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) (a b : X.carrier) :
    (closedCongEquivVerbalAlgebra hW hH X T).val
        (admissibleIso hW X a).ofVerbal (admissibleIso hW X b).ofVerbal ↔ T.val a b :=
  closedCongVerbalToBase_rel hW hH X T a b

/-- Congruence relation characterization of the inverse map
`(closedCongEquivVerbalAlgebra hW hH X).symm`. -/
theorem closedCongEquivVerbalAlgebra_symm_rel (X : FreeAlgObj V)
    (T : ClosedCong V H X) (a b : X.carrier) :
    ((closedCongEquivVerbalAlgebra hW hH X).symm T).val a b ↔
      T.val (admissibleIso hW X a).ofVerbal (admissibleIso hW X b).ofVerbal :=
  closedCongBaseToVerbal_rel hW hH X T a b

/-- The congruence order isomorphism maps `idCong` of `VerbalAlgebra W H hH` to `idCong` of `H`. -/
theorem idCong_verbalAlgebra (X : FreeAlgObj V) :
    (closedCongEquivVerbalAlgebra hW hH X ⟨idCong V (VerbalAlgebra W H hH) X,
      idCong_mem_closedCong V (VerbalAlgebra W H hH) X⟩).val = idCong V H X := by
  ext a b
  change (closedCongVerbalToBase hW hH X ⟨idCong V (VerbalAlgebra W H hH) X,
    idCong_mem_closedCong V (VerbalAlgebra W H hH) X⟩).val a b ↔ idCong V H X a b
  rw [show (closedCongVerbalToBase hW hH X ⟨idCong V (VerbalAlgebra W H hH) X,
      idCong_mem_closedCong V (VerbalAlgebra W H hH) X⟩).val =
      eqCong V X ((homVerbalEquiv hW X hH).symm '' solSet V X (congToSet
        (idCong V (VerbalAlgebra W H hH) X))) from rfl,
    eqCong_rel, idCong_rel]
  constructor
  · intro h φ
    refine h φ ⟨homVerbalEquiv hW X hH φ, ?_, (homVerbalEquiv hW X hH).left_inv φ⟩
    exact (mem_solSet_iff _ _ _ _).mpr fun p hp ↦ (idCong_rel V _ X p.1 p.2).mp hp _
  · rintro h φ ⟨μ, _, rfl⟩
    exact h _

private lemma admissibleIso_ofVerbal_cancel (X : FreeAlgObj V) (a : X.carrier) :
    (admissibleIso hW X).symm ⟨(admissibleIso hW X a).ofVerbal⟩ = a :=
  (admissibleIso hW X).symm_apply_apply a

private lemma admissibleIso_symm_ofVerbal (X : FreeAlgObj V) (a : X.carrier) :
    (admissibleIso hW X ((admissibleIso hW X).symm ⟨a⟩)).ofVerbal = a :=
  congrArg VerbalAlgebra.ofVerbal ((admissibleIso hW X).apply_symm_apply ⟨a⟩)

private noncomputable def coordQuotEquiv (X : FreeAlgObj V) (T : ClosedCong V H X) :
    (closedCongBaseToVerbal hW hH X T).val.Quotient ≃ T.val.Quotient where
  toFun := Quotient.lift (fun a ↦ T.val.toQuotient (admissibleIso hW X a).ofVerbal) fun a b hab ↦
    Congruence.toQuotient_eq_iff.mpr ((closedCongBaseToVerbal_rel hW hH X T a b).mp hab)
  invFun := Quotient.lift (fun a ↦ (closedCongBaseToVerbal hW hH X T).val.toQuotient
      ((admissibleIso hW X).symm ⟨a⟩)) fun a b hab ↦ by
    apply Congruence.toQuotient_eq_iff.mpr
    rw [closedCongBaseToVerbal_rel, admissibleIso_symm_ofVerbal, admissibleIso_symm_ofVerbal]
    exact hab
  left_inv q := by
    induction q using Congruence.induction_on with | h a
    change (closedCongBaseToVerbal hW hH X T).val.toQuotient
      ((admissibleIso hW X).symm ⟨(admissibleIso hW X a).ofVerbal⟩) = _
    rw [admissibleIso_ofVerbal_cancel]
  right_inv q := by
    induction q using Congruence.induction_on with | h a
    change T.val.toQuotient (admissibleIso hW X ((admissibleIso hW X).symm ⟨a⟩)).ofVerbal = _
    rw [admissibleIso_symm_ofVerbal]

private noncomputable def coordQuotEquivVerbal (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) :
    T.val.Quotient ≃ (closedCongVerbalToBase hW hH X T).val.Quotient where
  toFun := Quotient.lift (fun a ↦ (closedCongVerbalToBase hW hH X T).val.toQuotient
      (admissibleIso hW X a).ofVerbal) fun a b hab ↦
    Congruence.toQuotient_eq_iff.mpr ((closedCongVerbalToBase_rel hW hH X T a b).mpr hab)
  invFun := Quotient.lift (fun a ↦ T.val.toQuotient ((admissibleIso hW X).symm ⟨a⟩))
    fun a b hab ↦ by
      apply Congruence.toQuotient_eq_iff.mpr
      rw [← closedCongVerbalToBase_rel hW hH X T, admissibleIso_symm_ofVerbal,
        admissibleIso_symm_ofVerbal]
      exact hab
  left_inv q := by
    induction q using Congruence.induction_on with | h a
    change T.val.toQuotient ((admissibleIso hW X).symm ⟨(admissibleIso hW X a).ofVerbal⟩) = _
    rw [admissibleIso_ofVerbal_cancel]
  right_inv q := by
    induction q using Congruence.induction_on with | h a
    change (closedCongVerbalToBase hW hH X T).val.toQuotient
      (admissibleIso hW X ((admissibleIso hW X).symm ⟨a⟩)).ofVerbal = _
    rw [admissibleIso_symm_ofVerbal]

private theorem coordQuotEquiv_toQuotient (X : FreeAlgObj V) (T : ClosedCong V H X)
    (a : X.carrier) :
    coordQuotEquiv hW hH X T ((closedCongBaseToVerbal hW hH X T).val.toQuotient a) =
      T.val.toQuotient (admissibleIso hW X a).ofVerbal := rfl

private theorem coordQuotEquiv_symm_toQuotient (X : FreeAlgObj V) (T : ClosedCong V H X)
    (a : X.carrier) :
    (coordQuotEquiv hW hH X T).symm (T.val.toQuotient a) =
      (closedCongBaseToVerbal hW hH X T).val.toQuotient ((admissibleIso hW X).symm ⟨a⟩) := rfl

private theorem coordQuotEquivVerbal_toQuotient (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) (a : X.carrier) :
    coordQuotEquivVerbal hW hH X T (T.val.toQuotient a) =
      (closedCongVerbalToBase hW hH X T).val.toQuotient (admissibleIso hW X a).ofVerbal := rfl

private theorem coordQuotEquivVerbal_symm_toQuotient (X : FreeAlgObj V)
    (T : ClosedCong V (VerbalAlgebra W H hH) X) (a : X.carrier) :
    (coordQuotEquivVerbal hW hH X T).symm ((closedCongVerbalToBase hW hH X T).val.toQuotient a) =
      T.val.toQuotient ((admissibleIso hW X).symm ⟨a⟩) := rfl

private noncomputable def verbalCoordToObj (A : CoordAlgObj V H) :
    CoordAlgObj V (VerbalAlgebra W H hH) :=
  ⟨A.freeObj, (closedCongEquivVerbalAlgebra hW hH A.freeObj).symm A.cong⟩

private noncomputable def verbalCoordInvObj (B : CoordAlgObj V (VerbalAlgebra W H hH)) :
    CoordAlgObj V H :=
  ⟨B.freeObj, closedCongEquivVerbalAlgebra hW hH B.freeObj B.cong⟩

private theorem verbalCoordInvObj_toObj (A : CoordAlgObj V H) :
    verbalCoordInvObj hW hH (verbalCoordToObj hW hH A) = A := by
  dsimp only [verbalCoordInvObj, verbalCoordToObj]
  congr 1
  exact (closedCongEquivVerbalAlgebra hW hH A.freeObj).apply_symm_apply A.cong

private theorem verbalCoordToObj_invObj (B : CoordAlgObj V (VerbalAlgebra W H hH)) :
    verbalCoordToObj hW hH (verbalCoordInvObj hW hH B) = B := by
  dsimp only [verbalCoordInvObj, verbalCoordToObj]
  congr 1
  exact (closedCongEquivVerbalAlgebra hW hH B.freeObj).left_inv B.cong

variable [L.IsAlgebraic]

private noncomputable def mapHomBaseToVerbal {A B : CoordAlgObj V H} (f : A ⟶ B) :
    (⟨A.freeObj, closedCongBaseToVerbal hW hH A.freeObj A.cong⟩ :
      CoordAlgObj V (VerbalAlgebra W H hH)) ⟶
    ⟨B.freeObj, closedCongBaseToVerbal hW hH B.freeObj B.cong⟩ := by
  let s := (bijectionFamilyEquivWordFamily V).symm ⟨W, hW⟩
  let qA := coordQuotEquiv hW hH A.freeObj A.cong
  let qB := coordQuotEquiv hW hH B.freeObj B.cong
  let gFun : (closedCongBaseToVerbal hW hH A.freeObj A.cong).val.Quotient →
      (closedCongBaseToVerbal hW hH B.freeObj B.cong).val.Quotient :=
    fun x ↦ qB.symm (f.hom (qA x))
  let y : A.freeObj.vars → B.freeObj.carrier := fun v ↦
    Classical.choose (B.cong.val.quotMk_surjective (f.hom (A.cong.val.quotMk (A.freeObj.gen v))))
  have hy : ∀ v : A.freeObj.vars,
      B.cong.val.quotMk (y v) = f.hom (A.cong.val.quotMk (A.freeObj.gen v)) := fun v ↦
    Classical.choose_spec
      (B.cong.val.quotMk_surjective (f.hom (A.cong.val.quotMk (A.freeObj.gen v))))
  let α : A.freeObj ⟶ B.freeObj := FreeAlgObj.ofHom (A.freeObj.lift B.freeObj.models y)
  have hα : B.cong.val.quotMk.comp α.hom = f.hom.comp A.cong.val.quotMk :=
    A.freeObj.hom_ext fun v ↦ by
      change B.cong.val.quotMk (A.freeObj.lift B.freeObj.models y (A.freeObj.gen v)) =
        f.hom (A.cong.val.quotMk (A.freeObj.gen v))
      rw [FreeAlgObj.lift_gen, hy v]
  let β : A.freeObj.carrier →[L] B.freeObj.carrier := IsLangHom.toHom (s.2.1 α).2
  have hcomm : ∀ a : A.freeObj.carrier,
      gFun ((closedCongBaseToVerbal hW hH A.freeObj A.cong).val.toQuotient a) =
        (closedCongBaseToVerbal hW hH B.freeObj B.cong).val.toQuotient (β a) := fun a ↦ by
    dsimp only [gFun]
    rw [coordQuotEquiv_toQuotient]
    have hf1 : f.hom (A.cong.val.toQuotient (admissibleIso hW A.freeObj a).ofVerbal) =
        B.cong.val.toQuotient (α.hom (admissibleIso hW A.freeObj a).ofVerbal) :=
      DFunLike.congr_fun hα.symm (admissibleIso hW A.freeObj a).ofVerbal
    rw [hf1, coordQuotEquiv_symm_toQuotient]
    rfl
  refine ⟨⟨gFun, fun {n} ω x ↦ ?_, fun {_} r _ ↦ isEmptyElim r⟩⟩
  induction x using Congruence.induction_on_fin with | h xs
  have h1 := congrArg gFun
    ((closedCongBaseToVerbal hW hH A.freeObj A.cong).val.quotMk.map_fun ω xs).symm
  have h2 := ((closedCongBaseToVerbal hW hH B.freeObj B.cong).val.quotMk.map_fun ω (β ∘ xs)).trans
    (congrArg (Structure.funMap ω) (funext fun i ↦ (hcomm (xs i)).symm))
  exact h1.trans ((hcomm (Structure.funMap ω xs)).trans
    ((congrArg (closedCongBaseToVerbal hW hH B.freeObj B.cong).val.toQuotient
      (β.map_fun ω xs)).trans h2))

private noncomputable def mapHomVerbalToBase {A B : CoordAlgObj V (VerbalAlgebra W H hH)}
    (g : A ⟶ B) :
    (⟨A.freeObj, closedCongVerbalToBase hW hH A.freeObj A.cong⟩ : CoordAlgObj V H) ⟶
    ⟨B.freeObj, closedCongVerbalToBase hW hH B.freeObj B.cong⟩ := by
  let s := (bijectionFamilyEquivWordFamily V).symm ⟨W, hW⟩
  let qA := coordQuotEquivVerbal hW hH A.freeObj A.cong
  let qB := coordQuotEquivVerbal hW hH B.freeObj B.cong
  let fFun : (closedCongVerbalToBase hW hH A.freeObj A.cong).val.Quotient →
      (closedCongVerbalToBase hW hH B.freeObj B.cong).val.Quotient :=
    fun x ↦ qB (g.hom (qA.symm x))
  let y : A.freeObj.vars → B.freeObj.carrier := fun v ↦
    Classical.choose (B.cong.val.quotMk_surjective (g.hom (A.cong.val.quotMk (A.freeObj.gen v))))
  have hy : ∀ v : A.freeObj.vars,
      B.cong.val.quotMk (y v) = g.hom (A.cong.val.quotMk (A.freeObj.gen v)) := fun v ↦
    Classical.choose_spec
      (B.cong.val.quotMk_surjective (g.hom (A.cong.val.quotMk (A.freeObj.gen v))))
  let α : A.freeObj ⟶ B.freeObj := FreeAlgObj.ofHom (A.freeObj.lift B.freeObj.models y)
  have hα : B.cong.val.quotMk.comp α.hom = g.hom.comp A.cong.val.quotMk :=
    A.freeObj.hom_ext fun v ↦ by
      change B.cong.val.quotMk (A.freeObj.lift B.freeObj.models y (A.freeObj.gen v)) =
        g.hom (A.cong.val.quotMk (A.freeObj.gen v))
      rw [FreeAlgObj.lift_gen, hy v]
  let β : A.freeObj.carrier →[L] B.freeObj.carrier := IsLangHom.toHom (s.2.1 α).1
  have hcomm : ∀ a : A.freeObj.carrier,
      fFun ((closedCongVerbalToBase hW hH A.freeObj A.cong).val.toQuotient a) =
        (closedCongVerbalToBase hW hH B.freeObj B.cong).val.toQuotient (β a) := fun a ↦ by
    dsimp only [fFun]
    rw [coordQuotEquivVerbal_symm_toQuotient]
    have hg1 : g.hom (A.cong.val.toQuotient ((admissibleIso hW A.freeObj).symm ⟨a⟩)) =
        B.cong.val.toQuotient (α.hom ((admissibleIso hW A.freeObj).symm ⟨a⟩)) :=
      DFunLike.congr_fun hα.symm ((admissibleIso hW A.freeObj).symm ⟨a⟩)
    rw [hg1, coordQuotEquivVerbal_toQuotient]
    rfl
  refine ⟨⟨fFun, fun {n} ω x ↦ ?_, fun {_} r _ ↦ isEmptyElim r⟩⟩
  induction x using Congruence.induction_on_fin with | h xs
  have h1 := congrArg fFun
    ((closedCongVerbalToBase hW hH A.freeObj A.cong).val.quotMk.map_fun ω xs).symm
  have h2 := ((closedCongVerbalToBase hW hH B.freeObj B.cong).val.quotMk.map_fun ω (β ∘ xs)).trans
    (congrArg (Structure.funMap ω) (funext fun i ↦ (hcomm (xs i)).symm))
  exact h1.trans ((hcomm (Structure.funMap ω xs)).trans
    ((congrArg (closedCongVerbalToBase hW hH B.freeObj B.cong).val.toQuotient
      (β.map_fun ω xs)).trans h2))

private noncomputable def verbalCoordToFunctor :
    CoordAlgObj V H ⥤ CoordAlgObj V (VerbalAlgebra W H hH) where
  obj := verbalCoordToObj hW hH
  map f := mapHomBaseToVerbal hW hH f
  map_id A := CoordAlgObj.mor_ext fun x ↦
    (coordQuotEquiv hW hH A.freeObj A.cong).symm_apply_apply x
  map_comp {A B C} f g := CoordAlgObj.mor_ext fun x ↦
    congrArg (fun t ↦ (coordQuotEquiv hW hH C.freeObj C.cong).symm (g.hom t))
      ((coordQuotEquiv hW hH B.freeObj B.cong).apply_symm_apply
        (f.hom (coordQuotEquiv hW hH A.freeObj A.cong x))).symm

private noncomputable def verbalCoordInvFunctor :
    CoordAlgObj V (VerbalAlgebra W H hH) ⥤ CoordAlgObj V H where
  obj := verbalCoordInvObj hW hH
  map g := mapHomVerbalToBase hW hH g
  map_id A := CoordAlgObj.mor_ext fun x ↦
    (coordQuotEquivVerbal hW hH A.freeObj A.cong).apply_symm_apply x
  map_comp {A B C} f g := CoordAlgObj.mor_ext fun x ↦
    congrArg (fun t ↦ coordQuotEquivVerbal hW hH C.freeObj C.cong (g.hom t))
      ((coordQuotEquivVerbal hW hH B.freeObj B.cong).symm_apply_apply
        (f.hom ((coordQuotEquivVerbal hW hH A.freeObj A.cong).symm x))).symm

private theorem verbalCoordFunctor_comp_inv :
    verbalCoordToFunctor hW hH ⋙ verbalCoordInvFunctor hW hH = 𝟭 (CoordAlgObj V H) := by
  refine CategoryTheory.Functor.ext (verbalCoordInvObj_toObj hW hH) fun A B f ↦ ?_
  apply CoordAlgObj.mor_ext
  intro x
  dsimp only [Functor.comp_obj, verbalCoordToFunctor, verbalCoordInvFunctor,
    verbalCoordToObj, verbalCoordInvObj] at x
  induction x using Congruence.induction_on with | h a
  let x₀ := (admissibleIso hW A.freeObj).symm ⟨a⟩
  have hxa : (admissibleIso hW A.freeObj x₀).ofVerbal = a :=
    admissibleIso_symm_ofVerbal hW A.freeObj a
  let y_q := f.hom (A.cong.val.toQuotient a)
  obtain ⟨b, hb⟩ := B.cong.val.quotMk_surjective y_q
  let y₀ := (admissibleIso hW B.freeObj).symm ⟨b⟩
  have hyb : (admissibleIso hW B.freeObj y₀).ofVerbal = b :=
    admissibleIso_symm_ofVerbal hW B.freeObj b
  have hLHS_1 :
      (eqToHom (verbalCoordInvObj_toObj hW hH A)).hom
          ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a) =
        A.cong.val.toQuotient a :=
    coordAlgObj_eqToHom_toQuotient_obj
      (A := verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)) (B := A) rfl
      (verbalCoordInvObj_toObj hW hH A) a
  have hLHS_2 :
      (eqToHom (verbalCoordInvObj_toObj hW hH B).symm).hom (B.cong.val.toQuotient b) =
        (verbalCoordInvObj hW hH (verbalCoordToObj hW hH B)).cong.val.toQuotient b :=
    coordAlgObj_eqToHom_toQuotient_obj
      (A := B) (B := verbalCoordInvObj hW hH (verbalCoordToObj hW hH B)) rfl
      (verbalCoordInvObj_toObj hW hH B).symm b
  have hLHS :
      (eqToHom (verbalCoordInvObj_toObj hW hH A) ≫ f ≫
          eqToHom (verbalCoordInvObj_toObj hW hH B).symm).hom
          ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a) =
        (verbalCoordInvObj hW hH (verbalCoordToObj hW hH B)).cong.val.toQuotient b := by
    change (eqToHom (verbalCoordInvObj_toObj hW hH B).symm).hom
      (f.hom ((eqToHom (verbalCoordInvObj_toObj hW hH A)).hom
        ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a))) = _
    rw [hLHS_1]
    change (eqToHom (verbalCoordInvObj_toObj hW hH B).symm).hom y_q = _
    rw [← hb]
    exact hLHS_2
  have hRHS_qA : (coordQuotEquivVerbal hW hH A.freeObj
      (closedCongBaseToVerbal hW hH A.freeObj A.cong)).symm
      ((closedCongVerbalToBase hW hH A.freeObj
        (closedCongBaseToVerbal hW hH A.freeObj A.cong)).val.toQuotient a) =
      (closedCongBaseToVerbal hW hH A.freeObj A.cong).val.toQuotient x₀ := rfl
  have hRHS_to : ((verbalCoordToFunctor hW hH).map f).hom
      ((closedCongBaseToVerbal hW hH A.freeObj A.cong).val.toQuotient x₀) =
      (closedCongBaseToVerbal hW hH B.freeObj B.cong).val.toQuotient y₀ := by
    change (coordQuotEquiv hW hH B.freeObj B.cong).symm
      (f.hom (coordQuotEquiv hW hH A.freeObj A.cong
        ((closedCongBaseToVerbal hW hH A.freeObj A.cong).val.toQuotient x₀))) = _
    rw [coordQuotEquiv_toQuotient, hxa]
    change (coordQuotEquiv hW hH B.freeObj B.cong).symm y_q = _
    rw [← hb]
    exact coordQuotEquiv_symm_toQuotient hW hH B.freeObj B.cong b
  have hRHS : ((verbalCoordInvFunctor hW hH).map ((verbalCoordToFunctor hW hH).map f)).hom
      ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a) =
      (verbalCoordInvObj hW hH (verbalCoordToObj hW hH B)).cong.val.toQuotient b := by
    change coordQuotEquivVerbal hW hH B.freeObj
        (closedCongBaseToVerbal hW hH B.freeObj B.cong)
      (((verbalCoordToFunctor hW hH).map f).hom ((coordQuotEquivVerbal hW hH A.freeObj
        (closedCongBaseToVerbal hW hH A.freeObj A.cong)).symm
        ((closedCongVerbalToBase hW hH A.freeObj
          (closedCongBaseToVerbal hW hH A.freeObj A.cong)).val.toQuotient a))) = _
    rw [hRHS_qA, hRHS_to, coordQuotEquivVerbal_toQuotient, hyb]
    rfl
  change ((verbalCoordInvFunctor hW hH).map ((verbalCoordToFunctor hW hH).map f)).hom
      ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a) =
    (eqToHom (verbalCoordInvObj_toObj hW hH A) ≫ f ≫
        eqToHom (verbalCoordInvObj_toObj hW hH B).symm).hom
      ((verbalCoordInvObj hW hH (verbalCoordToObj hW hH A)).cong.val.toQuotient a)
  rw [hLHS, hRHS]

private theorem verbalCoordFunctor_inv_comp :
    verbalCoordInvFunctor hW hH ⋙ verbalCoordToFunctor hW hH =
      𝟭 (CoordAlgObj V (VerbalAlgebra W H hH)) := by
  refine CategoryTheory.Functor.ext (verbalCoordToObj_invObj hW hH) fun A B g ↦ ?_
  apply CoordAlgObj.mor_ext
  intro x
  dsimp only [Functor.comp_obj, verbalCoordToFunctor, verbalCoordInvFunctor,
    verbalCoordToObj, verbalCoordInvObj] at x
  induction x using Congruence.induction_on with | h a
  let y_q := g.hom (A.cong.val.toQuotient a)
  obtain ⟨b, hb⟩ := B.cong.val.quotMk_surjective y_q
  have hLHS_1 :
      (eqToHom (verbalCoordToObj_invObj hW hH A)).hom
          ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a) =
        A.cong.val.toQuotient a :=
    coordAlgObj_eqToHom_toQuotient_obj
      (A := verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)) (B := A) rfl
      (verbalCoordToObj_invObj hW hH A) a
  have hLHS_2 :
      (eqToHom (verbalCoordToObj_invObj hW hH B).symm).hom (B.cong.val.toQuotient b) =
        (verbalCoordToObj hW hH (verbalCoordInvObj hW hH B)).cong.val.toQuotient b :=
    coordAlgObj_eqToHom_toQuotient_obj
      (A := B) (B := verbalCoordToObj hW hH (verbalCoordInvObj hW hH B)) rfl
      (verbalCoordToObj_invObj hW hH B).symm b
  have hLHS :
      (eqToHom (verbalCoordToObj_invObj hW hH A) ≫ g ≫
          eqToHom (verbalCoordToObj_invObj hW hH B).symm).hom
          ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a) =
        (verbalCoordToObj hW hH (verbalCoordInvObj hW hH B)).cong.val.toQuotient b := by
    change (eqToHom (verbalCoordToObj_invObj hW hH B).symm).hom
      (g.hom ((eqToHom (verbalCoordToObj_invObj hW hH A)).hom
        ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a))) = _
    rw [hLHS_1]
    change (eqToHom (verbalCoordToObj_invObj hW hH B).symm).hom y_q = _
    rw [← hb]
    exact hLHS_2
  have hRHS_qA : coordQuotEquiv hW hH A.freeObj
      (closedCongVerbalToBase hW hH A.freeObj A.cong)
      ((closedCongBaseToVerbal hW hH A.freeObj
        (closedCongVerbalToBase hW hH A.freeObj A.cong)).val.toQuotient a) =
      (closedCongVerbalToBase hW hH A.freeObj A.cong).val.toQuotient
        (admissibleIso hW A.freeObj a).ofVerbal := rfl
  have hRHS_inv : ((verbalCoordInvFunctor hW hH).map g).hom
      ((closedCongVerbalToBase hW hH A.freeObj A.cong).val.toQuotient
        (admissibleIso hW A.freeObj a).ofVerbal) =
      (closedCongVerbalToBase hW hH B.freeObj B.cong).val.toQuotient
        (admissibleIso hW B.freeObj b).ofVerbal := by
    change coordQuotEquivVerbal hW hH B.freeObj B.cong
      (g.hom ((coordQuotEquivVerbal hW hH A.freeObj A.cong).symm
        ((closedCongVerbalToBase hW hH A.freeObj A.cong).val.toQuotient
          (admissibleIso hW A.freeObj a).ofVerbal))) = _
    rw [coordQuotEquivVerbal_symm_toQuotient, admissibleIso_ofVerbal_cancel]
    change coordQuotEquivVerbal hW hH B.freeObj B.cong y_q = _
    rw [← hb]
    exact coordQuotEquivVerbal_toQuotient hW hH B.freeObj B.cong b
  have hRHS : ((verbalCoordToFunctor hW hH).map ((verbalCoordInvFunctor hW hH).map g)).hom
      ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a) =
      (verbalCoordToObj hW hH (verbalCoordInvObj hW hH B)).cong.val.toQuotient b := by
    change (coordQuotEquiv hW hH B.freeObj
        (closedCongVerbalToBase hW hH B.freeObj B.cong)).symm
      (((verbalCoordInvFunctor hW hH).map g).hom (coordQuotEquiv hW hH A.freeObj
        (closedCongVerbalToBase hW hH A.freeObj A.cong)
        ((closedCongBaseToVerbal hW hH A.freeObj
          (closedCongVerbalToBase hW hH A.freeObj A.cong)).val.toQuotient a))) = _
    rw [hRHS_qA, hRHS_inv, coordQuotEquiv_symm_toQuotient, admissibleIso_ofVerbal_cancel]
    rfl
  change ((verbalCoordToFunctor hW hH).map ((verbalCoordInvFunctor hW hH).map g)).hom
      ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a) =
    (eqToHom (verbalCoordToObj_invObj hW hH A) ≫ g ≫
        eqToHom (verbalCoordToObj_invObj hW hH B).symm).hom
      ((verbalCoordToObj hW hH (verbalCoordInvObj hW hH A)).cong.val.toQuotient a)
  rw [hLHS, hRHS]

private theorem verbalCoord_condC {Φ : CatAut (FreeAlgObj V)}
    (hΦ : ∀ X : FreeAlgObj V, Φ.toFunctor.obj X = X)
    (X : FreeAlgObj V) (T : ClosedCong V H X)
    (hA : (verbalCoordToFunctor hW hH).obj (CoordAlgObj.idObj V H X) =
      CoordAlgObj.idObj V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X))
    (Ttilde : ClosedCong V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X))
    (hB : (verbalCoordToFunctor hW hH).obj ⟨X, T⟩ = ⟨Φ.toFunctor.obj X, Ttilde⟩) :
    eqToHom hA.symm ≫ (verbalCoordToFunctor hW hH).map (CoordAlgObj.coordNatEpi V H T) ≫
        eqToHom hB =
      CoordAlgObj.coordNatEpi V (VerbalAlgebra W H hH) Ttilde := by
  apply CoordAlgObj.mor_ext
  intro x
  induction x using Congruence.induction_on with | h a
  have hX : Φ.toFunctor.obj X = X := hΦ X
  let idC : ClosedCong V H X := ⟨idCong V H X, idCong_mem_closedCong V H X⟩
  have hstep1 : (eqToHom hA.symm).hom
      ((idCong V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X)).toQuotient a) =
      (closedCongBaseToVerbal hW hH X idC).val.toQuotient
        (cast (congrArg FreeAlgObj.carrier hX) a) :=
    coordAlgObj_eqToHom_toQuotient_obj (A := CoordAlgObj.idObj V (VerbalAlgebra W H hH)
      (Φ.toFunctor.obj X)) (B := verbalCoordToObj hW hH (CoordAlgObj.idObj V H X)) hX hA.symm a
  have hstep2 : ((verbalCoordToFunctor hW hH).map (CoordAlgObj.coordNatEpi V H T)).hom
      ((closedCongBaseToVerbal hW hH X idC).val.toQuotient
        (cast (congrArg FreeAlgObj.carrier hX) a)) =
      (closedCongBaseToVerbal hW hH X T).val.toQuotient
        (cast (congrArg FreeAlgObj.carrier hX) a) := by
    change (coordQuotEquiv hW hH X T).symm
      ((CoordAlgObj.coordNatEpi V H T).hom (coordQuotEquiv hW hH X idC
        ((closedCongBaseToVerbal hW hH X idC).val.toQuotient
          (cast (congrArg FreeAlgObj.carrier hX) a)))) = _
    rw [coordQuotEquiv_toQuotient, CoordAlgObj.coordNatEpi_hom_toQuotient,
      coordQuotEquiv_symm_toQuotient, admissibleIso_ofVerbal_cancel]
  have hstep3 : (eqToHom hB).hom ((closedCongBaseToVerbal hW hH X T).val.toQuotient
      (cast (congrArg FreeAlgObj.carrier hX) a)) =
      Ttilde.val.toQuotient a := by
    have h3 : (eqToHom hB).hom ((closedCongBaseToVerbal hW hH X T).val.toQuotient
        (cast (congrArg FreeAlgObj.carrier hX) a)) =
        Ttilde.val.toQuotient (cast (congrArg FreeAlgObj.carrier hX.symm)
          (cast (congrArg FreeAlgObj.carrier hX) a)) :=
      coordAlgObj_eqToHom_toQuotient_obj (A := verbalCoordToObj hW hH ⟨X, T⟩)
        (B := ⟨Φ.toFunctor.obj X, Ttilde⟩) hX.symm hB
        (cast (congrArg FreeAlgObj.carrier hX) a)
    exact h3.trans (congrArg Ttilde.val.toQuotient (cast_cast _ _ _))
  change (eqToHom hB).hom (((verbalCoordToFunctor hW hH).map (CoordAlgObj.coordNatEpi V H T)).hom
    ((eqToHom hA.symm).hom
      ((idCong V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X)).toQuotient a))) =
    (CoordAlgObj.coordNatEpi V (VerbalAlgebra W H hH) Ttilde).hom
      ((idCong V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X)).toQuotient a)
  rw [hstep1, hstep2, hstep3]
  rfl

/-- For any admissible word family `W : WordFamily V` and any `V`-model `H`, `H` and
`VerbalAlgebra W H hH` are automorphically equivalent. -/
theorem automEquiv_verbalAlgebra (hW : IsAdmissibleWordFamily W) :
    AutomEquiv V H (VerbalAlgebra W H hH) := by
  let Φ : CatAut (FreeAlgObj V) := ((stronglyStableEquivWordFamily V).symm ⟨W, hW⟩).1
  let hΦ : ∀ X : FreeAlgObj V, Φ.toFunctor.obj X = X := fun X ↦
    stronglyStable_obj ((stronglyStableEquivWordFamily V).symm ⟨W, hW⟩) X
  let Ψ : CatIso (CoordAlgObj V H) (CoordAlgObj V (VerbalAlgebra W H hH)) :=
    { toFunctor := verbalCoordToFunctor hW hH
      invFunctor := verbalCoordInvFunctor hW hH
      comp_inv := verbalCoordFunctor_comp_inv hW hH
      inv_comp := verbalCoordFunctor_inv_comp hW hH }
  have hidId : ∀ X : FreeAlgObj V,
      (closedCongEquivVerbalAlgebra hW hH X).symm
        ⟨idCong V H X, idCong_mem_closedCong V H X⟩ =
        ⟨idCong V (VerbalAlgebra W H hH) X,
          idCong_mem_closedCong V (VerbalAlgebra W H hH) X⟩ := fun X ↦ by
    apply (closedCongEquivVerbalAlgebra hW hH X).injective
    rw [(closedCongEquivVerbalAlgebra hW hH X).apply_symm_apply]
    exact ClosedCong.ext (idCong_verbalAlgebra hW hH X).symm
  have hAcond : ∀ X : FreeAlgObj V,
      Ψ.toFunctor.obj (CoordAlgObj.idObj V H X) =
        CoordAlgObj.idObj V (VerbalAlgebra W H hH) (Φ.toFunctor.obj X) := fun X ↦ by
    dsimp only [Ψ, verbalCoordToFunctor, verbalCoordToObj, CoordAlgObj.idObj]
    rw [hΦ X, hidId X]
  refine ⟨Φ, Ψ, hAcond, fun X T ↦ ?_, fun X T hA Ttilde hB ↦ ?_⟩
  · refine ⟨(hΦ X).symm ▸ (closedCongEquivVerbalAlgebra hW hH X).symm T, ?_⟩
    change verbalCoordToObj hW hH ⟨X, T⟩ =
      ⟨Φ.toFunctor.obj X, (hΦ X).symm ▸ (closedCongEquivVerbalAlgebra hW hH X).symm T⟩
    dsimp only [verbalCoordToObj]
    have hmk : ∀ (Y : FreeAlgObj V) (h : X = Y)
        (c : ClosedCong V (VerbalAlgebra W H hH) X),
        (⟨X, c⟩ : CoordAlgObj V (VerbalAlgebra W H hH)) = ⟨Y, h ▸ c⟩ := by
      rintro Y rfl c; rfl
    exact hmk (Φ.toFunctor.obj X) (hΦ X).symm _
  · exact verbalCoord_condC hW hH hΦ X T hA Ttilde hB

end VerbalAlgGeomMain

end UniversalAlgGeom

end Papers.arxiv_1106_4853
