module

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import PaperLib.Algebra.NonAssociative.Variety
public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

import Mathlib.Algebra.BigOperators.Fin

/-!
# One-Sorted Universal-Algebraic Bridge for Linear Algebras

This module develops the one-sorted universal-algebraic formalization of non-unital,
non-associative linear algebras over a field `k` and its bidirectional bridge to Mathlib's
`NonUnitalNonAssocRing`/`Module k` algebras for A. Tsurkov, *Automorphic Equivalence of Linear
Algebras* (`arXiv:1106.4853v2`, https://arxiv.org/abs/1106.4853, public domain).

## Main declarations

- `Papers.«arxiv-1106.4853».LinearAlgFn`, `Papers.«arxiv-1106.4853».linearAlgLang`,
  `Papers.«arxiv-1106.4853».LinearAlgAxiom`,
  `Papers.«arxiv-1106.4853».linearAlgEquations`,
  `Papers.«arxiv-1106.4853».linearAlgVariety`: one-sorted signature `Ω` (`0`, `-`, scalar
  multiplications `λ • ·` for `λ ∈ k`, `+`, `*`) and equational variety `Θ` of linear algebras
  over `k`.
- `Papers.«arxiv-1106.4853».IsCompatibleLinearAlg`,
  `Papers.«arxiv-1106.4853».linearAlgStructureOfAlg`,
  `Papers.«arxiv-1106.4853».linearAlgVariety_models_ofAlg`,
  `Papers.«arxiv-1106.4853».nonUnitalNonAssocRingOfModels`,
  `Papers.«arxiv-1106.4853».moduleOfModels`,
  `Papers.«arxiv-1106.4853».isScalarTowerOfModels`,
  `Papers.«arxiv-1106.4853».smulCommClassOfModels`,
  `Papers.«arxiv-1106.4853».linearAlgStructureOfAlg_ofModels`: bidirectional bridge between
  models of `linearAlgVariety k` and Mathlib non-unital, non-associative `k`-algebras.
- `Papers.«arxiv-1106.4853».nonUnitalAlgHomEquivLangHom`,
  `Papers.«arxiv-1106.4853».nonUnitalAlgEquivEquivLangEquiv`,
  `Papers.«arxiv-1106.4853».freeLinearAlgEquiv`,
  `Papers.«arxiv-1106.4853».freeLinearAlgNonUnitalAlgEquiv`,
  `Papers.«arxiv-1106.4853».freeLinearAlg_lift_comp_equiv`: canonical correspondences for
  homomorphisms, isomorphisms, and free linear algebras on a generating set `X`.

## Source correspondence

- `main.tex` (`\label{operations_in_linear_alg}`, lines 363–388):
  `LinearAlgFn`, `linearAlgLang`, `linearAlgVariety`, `linearAlgStructureOfAlg`,
  `nonUnitalAlgHomEquivLangHom`, `nonUnitalAlgEquivEquivLangEquiv`, `freeLinearAlgEquiv`.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
universe u v w w'

open FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

/-! ### 1. One-sorted signature `Ω` and equational variety `Θ` of `k`-linear algebras -/

/-- Function symbols of the one-sorted language `Ω` of linear algebras over a scalar type `k`:
`0` (arity `0`), negation and scalar multiplications by `c : k` (arity `1`), and addition and
algebra multiplication (arity `2`). -/
inductive LinearAlgFn (k : Type u) : ℕ → Type u
  /-- Constant symbol `0` of arity `0`. -/
  | zero : LinearAlgFn k 0
  /-- Unary negation symbol `-` of arity `1`. -/
  | neg : LinearAlgFn k 1
  /-- Unary scalar multiplication symbol `c • ·` of arity `1` for `c : k`. -/
  | smul : k → LinearAlgFn k 1
  /-- Binary addition symbol `+` of arity `2`. -/
  | add : LinearAlgFn k 2
  /-- Binary multiplication symbol `*` of arity `2`. -/
  | mul : LinearAlgFn k 2

/-- One-sorted algebraic first-order language `Ω` of linear algebras over `k`. -/
def linearAlgLang (k : Type u) : FirstOrder.Language.{u, 0} where
  Functions := LinearAlgFn k
  Relations _ := PEmpty

theorem linearAlgLang_def (k : Type u) :
    linearAlgLang k = ⟨LinearAlgFn k, fun _ ↦ PEmpty⟩ := rfl

@[simp, grind =]
theorem linearAlgLang_functions (k : Type u) : (linearAlgLang k).Functions = LinearAlgFn k := rfl

@[simp, grind =]
theorem linearAlgLang_relations (k : Type u) (n : ℕ) :
    (linearAlgLang k).Relations n = PEmpty := rfl

/-- The one-sorted language `linearAlgLang k` is algebraic (has no relation symbols). -/
instance instIsAlgebraicLinearAlgLang (k : Type u) : (linearAlgLang k).IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

section TermConstructors
variable {k : Type u} {α : Type*}

/-- Syntactic zero term `0` in `(linearAlgLang k).Term α`. -/
def linZero : (linearAlgLang k).Term α :=
  Constants.term (L := linearAlgLang k) LinearAlgFn.zero

theorem linZero_def :
    (linZero : (linearAlgLang k).Term α) =
      Constants.term (L := linearAlgLang k) LinearAlgFn.zero := rfl

/-- Syntactic negation term `-t` in `(linearAlgLang k).Term α`. -/
def linNeg (t : (linearAlgLang k).Term α) : (linearAlgLang k).Term α :=
  Functions.apply₁ (L := linearAlgLang k) LinearAlgFn.neg t

theorem linNeg_def (t : (linearAlgLang k).Term α) :
    linNeg t = Functions.apply₁ (L := linearAlgLang k) LinearAlgFn.neg t := rfl

/-- Syntactic scalar-multiplication term `c • t` in `(linearAlgLang k).Term α`. -/
def linSmul (c : k) (t : (linearAlgLang k).Term α) : (linearAlgLang k).Term α :=
  Functions.apply₁ (L := linearAlgLang k) (LinearAlgFn.smul c) t

theorem linSmul_def (c : k) (t : (linearAlgLang k).Term α) :
    linSmul c t = Functions.apply₁ (L := linearAlgLang k) (LinearAlgFn.smul c) t := rfl

/-- Syntactic addition term `t₁ + t₂` in `(linearAlgLang k).Term α`. -/
def linAdd (t₁ t₂ : (linearAlgLang k).Term α) : (linearAlgLang k).Term α :=
  Functions.apply₂ (L := linearAlgLang k) LinearAlgFn.add t₁ t₂

theorem linAdd_def (t₁ t₂ : (linearAlgLang k).Term α) :
    linAdd t₁ t₂ = Functions.apply₂ (L := linearAlgLang k) LinearAlgFn.add t₁ t₂ := rfl

/-- Syntactic multiplication term `t₁ * t₂` in `(linearAlgLang k).Term α`. -/
def linMul (t₁ t₂ : (linearAlgLang k).Term α) : (linearAlgLang k).Term α :=
  Functions.apply₂ (L := linearAlgLang k) LinearAlgFn.mul t₁ t₂

theorem linMul_def (t₁ t₂ : (linearAlgLang k).Term α) :
    linMul t₁ t₂ = Functions.apply₂ (L := linearAlgLang k) LinearAlgFn.mul t₁ t₂ := rfl

end TermConstructors

/-- Axiom tags enumerating the defining finitary equations of a non-unital, non-associative
`k`-linear algebra. -/
inductive LinearAlgAxiom (k : Type u) : Type u
  /-- Associativity of addition `(x + y) + z = x + (y + z)`. -/
  | addAssoc : LinearAlgAxiom k
  /-- Left additive identity `0 + x = x`. -/
  | zeroAdd : LinearAlgAxiom k
  /-- Right additive identity `x + 0 = x`. -/
  | addZero : LinearAlgAxiom k
  /-- Commutativity of addition `x + y = y + x`. -/
  | addComm : LinearAlgAxiom k
  /-- Left additive inverse `(-x) + x = 0`. -/
  | negAddCancel : LinearAlgAxiom k
  /-- Left distributivity `x * (y + z) = x * y + x * z`. -/
  | mulAdd : LinearAlgAxiom k
  /-- Right distributivity `(x + y) * z = x * z + y * z`. -/
  | addMul : LinearAlgAxiom k
  /-- Left annihilation by zero `0 * x = 0`. -/
  | zeroMul : LinearAlgAxiom k
  /-- Right annihilation by zero `x * 0 = 0`. -/
  | mulZero : LinearAlgAxiom k
  /-- Distributivity of scalar multiplication over addition `c • (x + y) = c • x + c • y`. -/
  | smulAdd : k → LinearAlgAxiom k
  /-- Distributivity of scalar addition `(c + d) • x = c • x + d • x`. -/
  | addSmul : k → k → LinearAlgAxiom k
  /-- Compatibility of scalar multiplication `(c * d) • x = c • (d • x)`. -/
  | mulSmul : k → k → LinearAlgAxiom k
  /-- Unitality of scalar multiplication `1 • x = x`. -/
  | oneSmul : LinearAlgAxiom k
  /-- Left bilinearity `(c • x) * y = c • (x * y)`. -/
  | smulMulAssoc : k → LinearAlgAxiom k
  /-- Right bilinearity `x * (c • y) = c • (x * y)`. -/
  | mulSmulComm : k → LinearAlgAxiom k

/-- Interpret each `LinearAlgAxiom k` as a finitary equation in `(linearAlgLang k).FinEquation`. -/
def LinearAlgAxiom.toFinEquation {k : Type u} [Semiring k] :
    LinearAlgAxiom k → (linearAlgLang k).FinEquation
  | .addAssoc => ⟨3, linAdd (linAdd (.var 0) (.var 1)) (.var 2),
      linAdd (.var 0) (linAdd (.var 1) (.var 2))⟩
  | .zeroAdd => ⟨1, linAdd linZero (.var 0), .var 0⟩
  | .addZero => ⟨1, linAdd (.var 0) linZero, .var 0⟩
  | .addComm => ⟨2, linAdd (.var 0) (.var 1), linAdd (.var 1) (.var 0)⟩
  | .negAddCancel => ⟨1, linAdd (linNeg (.var 0)) (.var 0), linZero⟩
  | .mulAdd => ⟨3, linMul (.var 0) (linAdd (.var 1) (.var 2)),
      linAdd (linMul (.var 0) (.var 1)) (linMul (.var 0) (.var 2))⟩
  | .addMul => ⟨3, linMul (linAdd (.var 0) (.var 1)) (.var 2),
      linAdd (linMul (.var 0) (.var 2)) (linMul (.var 1) (.var 2))⟩
  | .zeroMul => ⟨1, linMul linZero (.var 0), linZero⟩
  | .mulZero => ⟨1, linMul (.var 0) linZero, linZero⟩
  | .smulAdd c => ⟨2, linSmul c (linAdd (.var 0) (.var 1)),
      linAdd (linSmul c (.var 0)) (linSmul c (.var 1))⟩
  | .addSmul c d => ⟨1, linSmul (c + d) (.var 0),
      linAdd (linSmul c (.var 0)) (linSmul d (.var 0))⟩
  | .mulSmul c d => ⟨1, linSmul (c * d) (.var 0), linSmul c (linSmul d (.var 0))⟩
  | .oneSmul => ⟨1, linSmul 1 (.var 0), .var 0⟩
  | .smulMulAssoc c => ⟨2, linMul (linSmul c (.var 0)) (.var 1),
      linSmul c (linMul (.var 0) (.var 1))⟩
  | .mulSmulComm c => ⟨2, linMul (.var 0) (linSmul c (.var 1)),
      linSmul c (linMul (.var 0) (.var 1))⟩

/-- Set of defining finitary equations of non-unital, non-associative `k`-linear algebras. -/
def linearAlgEquations (k : Type u) [Semiring k] : Set (linearAlgLang k).FinEquation :=
  Set.range (LinearAlgAxiom.toFinEquation (k := k))

theorem linearAlgEquations_def (k : Type u) [Semiring k] :
    linearAlgEquations k = Set.range (LinearAlgAxiom.toFinEquation (k := k)) := rfl

/-- Equational variety `Θ` of non-unital, non-associative linear algebras over a field `k`. -/
def linearAlgVariety (k : Type u) [Field k] : (linearAlgLang k).Variety :=
  ⟨linearAlgEquations k⟩

theorem linearAlgVariety_def (k : Type u) [Field k] :
    linearAlgVariety k = ⟨linearAlgEquations k⟩ := rfl

@[grind =]
theorem linearAlgVariety_equations (k : Type u) [Field k] :
    (linearAlgVariety k).equations = linearAlgEquations k := rfl

/-! ### 2. Bidirectional canonical bridge to Mathlib non-unital `k`-algebras -/

/-- Compatibility predicate asserting that a `(linearAlgLang k).Structure A` interprets `zero`,
`neg`, `smul`, `add`, and `mul` via `0`, `-`, `•`, `+`, and `*` on `A`. -/
class IsCompatibleLinearAlg (k : Type u) (A : Type w)
    [Zero A] [Add A] [Neg A] [Mul A] [SMul k A] [(linearAlgLang k).Structure A] : Prop where
  /-- `LinearAlgFn.zero` evaluates to `0 : A`. -/
  funMap_zero : ∀ x : Fin 0 → A,
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero x = 0
  /-- `LinearAlgFn.neg` evaluates to unary negation. -/
  funMap_neg : ∀ x : Fin 1 → A,
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg x = -(x 0)
  /-- `LinearAlgFn.smul c` evaluates to scalar multiplication by `c`. -/
  funMap_smul : ∀ (c : k) (x : Fin 1 → A),
    Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) x = c • x 0
  /-- `LinearAlgFn.add` evaluates to binary addition. -/
  funMap_add : ∀ x : Fin 2 → A,
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.add x = x 0 + x 1
  /-- `LinearAlgFn.mul` evaluates to binary multiplication. -/
  funMap_mul : ∀ x : Fin 2 → A,
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul x = x 0 * x 1

section CompatibleSimp
variable {k : Type u} {A : Type w}
  [Zero A] [Add A] [Neg A] [Mul A] [SMul k A] [(linearAlgLang k).Structure A]
  [IsCompatibleLinearAlg k A]

@[simp, grind =]
theorem funMap_linearAlgFn_zero (x : Fin 0 → A) :
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero x = 0 :=
  IsCompatibleLinearAlg.funMap_zero x

@[simp, grind =]
theorem constantMap_linearAlgFn_zero :
    constantMap (L := linearAlgLang k) (M := A) LinearAlgFn.zero = 0 :=
  IsCompatibleLinearAlg.funMap_zero default

@[simp, grind =]
theorem funMap_linearAlgFn_neg (x : Fin 1 → A) :
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg x = -(x 0) :=
  IsCompatibleLinearAlg.funMap_neg x

@[simp, grind =]
theorem funMap_linearAlgFn_smul (c : k) (x : Fin 1 → A) :
    Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) x = c • x 0 :=
  IsCompatibleLinearAlg.funMap_smul c x

@[simp, grind =]
theorem funMap_linearAlgFn_add (x : Fin 2 → A) :
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.add x = x 0 + x 1 :=
  IsCompatibleLinearAlg.funMap_add x

@[simp, grind =]
theorem funMap_linearAlgFn_mul (x : Fin 2 → A) :
    Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul x = x 0 * x 1 :=
  IsCompatibleLinearAlg.funMap_mul x

@[simp, grind =]
theorem realize_linZero {α : Type*} (v : α → A) :
    (linZero : (linearAlgLang k).Term α).realize v = 0 :=
  (Term.realize_constants (L := linearAlgLang k)
    (c := (LinearAlgFn.zero : (linearAlgLang k).Constants))).trans constantMap_linearAlgFn_zero

@[simp, grind =]
theorem realize_linNeg {α : Type*} (t : (linearAlgLang k).Term α) (v : α → A) :
    (linNeg t).realize v = -(t.realize v) :=
  (Term.realize_functions_apply₁ (L := linearAlgLang k)
    (f := (LinearAlgFn.neg : (linearAlgLang k).Functions 1))).trans (funMap_linearAlgFn_neg _)

@[simp, grind =]
theorem realize_linSmul {α : Type*} (c : k) (t : (linearAlgLang k).Term α) (v : α → A) :
    (linSmul c t).realize v = c • t.realize v :=
  (Term.realize_functions_apply₁ (L := linearAlgLang k)
    (f := (LinearAlgFn.smul c : (linearAlgLang k).Functions 1))).trans
    (funMap_linearAlgFn_smul c _)

@[simp, grind =]
theorem realize_linAdd {α : Type*} (t₁ t₂ : (linearAlgLang k).Term α) (v : α → A) :
    (linAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v :=
  (Term.realize_functions_apply₂ (L := linearAlgLang k)
    (f := (LinearAlgFn.add : (linearAlgLang k).Functions 2))).trans (funMap_linearAlgFn_add _)

@[simp, grind =]
theorem realize_linMul {α : Type*} (t₁ t₂ : (linearAlgLang k).Term α) (v : α → A) :
    (linMul t₁ t₂).realize v = t₁.realize v * t₂.realize v :=
  (Term.realize_functions_apply₂ (L := linearAlgLang k)
    (f := (LinearAlgFn.mul : (linearAlgLang k).Functions 2))).trans (funMap_linearAlgFn_mul _)

end CompatibleSimp

/-- Canonical `(linearAlgLang k).Structure` on any Mathlib non-unital, non-associative ring `A`
equipped with a `k`-module structure. -/
@[instance_reducible]
def linearAlgStructureOfAlg (k : Type u) [Semiring k] (A : Type w)
    [NonUnitalNonAssocRing A] [Module k A] : (linearAlgLang k).Structure A where
  funMap {n} f :=
    match n, f with
    | _, .zero => fun _ ↦ 0
    | _, .neg => fun x ↦ -(x 0)
    | _, .smul c => fun x ↦ c • x 0
    | _, .add => fun x ↦ x 0 + x 1
    | _, .mul => fun x ↦ x 0 * x 1
  RelMap r _ := PEmpty.elim r

theorem linearAlgStructureOfAlg_def (k : Type u) [Semiring k] (A : Type w)
    [NonUnitalNonAssocRing A] [Module k A] :
    linearAlgStructureOfAlg k A =
      { funMap := fun {n} f ↦
          match n, f with
          | _, .zero => fun _ ↦ 0
          | _, .neg => fun x ↦ -(x 0)
          | _, .smul c => fun x ↦ c • x 0
          | _, .add => fun x ↦ x 0 + x 1
          | _, .mul => fun x ↦ x 0 * x 1
        RelMap := fun r _ ↦ PEmpty.elim r } := rfl

/-- `linearAlgStructureOfAlg k A` is compatible with the algebra operations of `A`. -/
instance instIsCompatibleLinearAlgOfAlg (k : Type u) [Semiring k] (A : Type w)
    [NonUnitalNonAssocRing A] [Module k A] :
    @IsCompatibleLinearAlg k A _ _ _ _ _ (linearAlgStructureOfAlg k A) :=
  let _ := linearAlgStructureOfAlg k A
  { funMap_zero := fun _ ↦ rfl
    funMap_neg := fun _ ↦ rfl
    funMap_smul := fun _ _ ↦ rfl
    funMap_add := fun _ ↦ rfl
    funMap_mul := fun _ ↦ rfl }

/-- Canonical `(linearAlgLang k).Structure` instance on `FreeNonUnitalNonAssocAlgebra k X`. -/
noncomputable instance instLinearAlgStructureFree (k : Type u) [Ring k] (X : Type v) :
    (linearAlgLang k).Structure (FreeNonUnitalNonAssocAlgebra k X) :=
  linearAlgStructureOfAlg k (FreeNonUnitalNonAssocAlgebra k X)

/-- Any compatible `(linearAlgLang k).Structure` on a non-unital, non-associative `k`-linear
algebra over a field `k` models `linearAlgVariety k`. -/
theorem linearAlgVariety_models_ofCompatible (k : Type u) [Field k] (A : Type w)
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [(linearAlgLang k).Structure A] [IsCompatibleLinearAlg k A] :
    (linearAlgVariety k).Models A := by
  rw [Variety.models_iff, linearAlgVariety_equations, linearAlgEquations_def]
  rintro _ ⟨ax, rfl⟩
  cases ax <;> rw [LinearAlgAxiom.toFinEquation, satisfiesEquation_iff] <;> intro v <;>
    simp [add_assoc, add_comm, mul_add, add_mul, smul_add, add_smul, mul_smul,
      smul_mul_assoc, mul_smul_comm]

/-- Every non-unital, non-associative `k`-linear algebra over a field `k` models
`linearAlgVariety k`. -/
theorem linearAlgVariety_models_ofAlg (k : Type u) [Field k] (A : Type w)
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] :
    let _ := linearAlgStructureOfAlg k A
    (linearAlgVariety k).Models A :=
  let _ := linearAlgStructureOfAlg k A
  linearAlgVariety_models_ofCompatible k A

section OfModels
variable {k : Type u} [Field k] {A : Type w} [str : (linearAlgLang k).Structure A]

private lemma models_axiom (hA : (linearAlgVariety k).Models A) (ax : LinearAlgAxiom k) :
    SatisfiesEquation A ax.toFinEquation.2.1 ax.toFinEquation.2.2 :=
  (Variety.models_iff (linearAlgVariety k) A).mp hA ax.toFinEquation ⟨ax, rfl⟩

/-- Canonical `IsCompatibleLinearAlg` witness for operations defined directly from `funMap` on a
`(linearAlgLang k).Structure`. -/
instance instIsCompatibleLinearAlgOfStructure :
    @IsCompatibleLinearAlg k A
      ⟨Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero default⟩
      ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.add ![a, b]⟩
      ⟨fun a ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg ![a]⟩
      ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul ![a, b]⟩
      ⟨fun c a ↦ Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) ![a]⟩
      str :=
  @IsCompatibleLinearAlg.mk k A
    ⟨Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero default⟩
    ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.add ![a, b]⟩
    ⟨fun a ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg ![a]⟩
    ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul ![a, b]⟩
    ⟨fun c a ↦ Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) ![a]⟩
    str
    (fun _ ↦ congrArg (Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero)
      (Subsingleton.elim _ default))
    (fun _ ↦ congrArg (Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg)
      (funext (Fin.forall_fin_one.mpr rfl)))
    (fun c _ ↦ congrArg (Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c))
      (funext (Fin.forall_fin_one.mpr rfl)))
    (fun _ ↦ congrArg (Structure.funMap (L := linearAlgLang k) LinearAlgFn.add)
      (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))
    (fun _ ↦ congrArg (Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul)
      (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))

/-- Build a `NonUnitalNonAssocRing A` from any model `hA : (linearAlgVariety k).Models A`, with
`0`, `+`, `-`, and `*` defined directly by `Structure.funMap`. -/
@[instance_reducible]
def nonUnitalNonAssocRingOfModels (hA : (linearAlgVariety k).Models A) :
    NonUnitalNonAssocRing A :=
  let z : Zero A := ⟨Structure.funMap (L := linearAlgLang k) LinearAlgFn.zero default⟩
  let ad : Add A := ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.add ![a, b]⟩
  let ng : Neg A := ⟨fun a ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.neg ![a]⟩
  let ml : Mul A := ⟨fun a b ↦ Structure.funMap (L := linearAlgLang k) LinearAlgFn.mul ![a, b]⟩
  let sm : SMul k A :=
    ⟨fun c a ↦ Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) ![a]⟩
  { zero := z.zero
    add := ad.add
    neg := ng.neg
    mul := ml.mul
    add_assoc := fun a b c ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .addAssoc) ![a, b, c]
    zero_add := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .zeroAdd) ![a]
    add_zero := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .addZero) ![a]
    add_comm := fun a b ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .addComm) ![a, b]
    neg_add_cancel := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .negAddCancel) ![a]
    left_distrib := fun a b c ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .mulAdd) ![a, b, c]
    right_distrib := fun a b c ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .addMul) ![a, b, c]
    zero_mul := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .zeroMul) ![a]
    mul_zero := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .mulZero) ![a]
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Build `Module k A` on `(nonUnitalNonAssocRingOfModels hA).toAddCommMonoid` from
`hA : (linearAlgVariety k).Models A`, with `•` defined directly by `Structure.funMap`. -/
@[instance_reducible]
def moduleOfModels (hA : (linearAlgVariety k).Models A) :
    @Module k A _ (nonUnitalNonAssocRingOfModels hA).toAddCommMonoid :=
  let _ : NonUnitalNonAssocRing A := nonUnitalNonAssocRingOfModels hA
  let sm : SMul k A :=
    ⟨fun c a ↦ Structure.funMap (L := linearAlgLang k) (LinearAlgFn.smul c) ![a]⟩
  have h_smul_add : ∀ (c : k) (a b : A), c • (a + b) = c • a + c • b := fun c a b ↦ by
    simpa [LinearAlgAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (models_axiom hA (.smulAdd c)) ![a, b]
  have h_add_smul : ∀ (c d : k) (a : A), (c + d) • a = c • a + d • a := fun c d a ↦ by
    simpa [LinearAlgAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (models_axiom hA (.addSmul c d)) ![a]
  { smul := sm.smul
    one_smul := fun a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA .oneSmul) ![a]
    mul_smul := fun c d a ↦ by
      simpa [LinearAlgAxiom.toFinEquation] using
        satisfiesEquation_iff.mp (models_axiom hA (.mulSmul c d)) ![a]
    smul_add := h_smul_add
    add_smul := h_add_smul
    smul_zero := fun c ↦ by
      have h0 : c • (0 : A) + c • 0 = c • 0 + 0 := by
        rw [← h_smul_add, add_zero, add_zero]
      exact add_left_cancel h0
    zero_smul := fun a ↦ by
      have h0 : (0 : k) • a + (0 : k) • a = (0 : k) • a + 0 := by
        rw [← h_add_smul, add_zero, add_zero]
      exact add_left_cancel h0 }

/-- Build `IsScalarTower k A A` (`(c • a) * b = c • (a * b)`) from
`hA : (linearAlgVariety k).Models A`. -/
theorem isScalarTowerOfModels (hA : (linearAlgVariety k).Models A) :
    @IsScalarTower k A A (moduleOfModels hA).toSMul
      (@instSMulOfMul A (nonUnitalNonAssocRingOfModels hA).toMul) (moduleOfModels hA).toSMul :=
  let _ : NonUnitalNonAssocRing A := nonUnitalNonAssocRingOfModels hA
  let _ : Module k A := moduleOfModels hA
  ⟨fun c a b ↦ by
    simpa [LinearAlgAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (models_axiom hA (.smulMulAssoc c)) ![a, b]⟩

/-- Build `SMulCommClass k A A` (`c • (a * b) = a * (c • b)`) from
`hA : (linearAlgVariety k).Models A`. -/
theorem smulCommClassOfModels (hA : (linearAlgVariety k).Models A) :
    @SMulCommClass k A A (moduleOfModels hA).toSMul
      (@instSMulOfMul A (nonUnitalNonAssocRingOfModels hA).toMul) :=
  let _ : NonUnitalNonAssocRing A := nonUnitalNonAssocRingOfModels hA
  let _ : Module k A := moduleOfModels hA
  ⟨fun c a b ↦ by
    symm
    simpa [LinearAlgAxiom.toFinEquation] using
      satisfiesEquation_iff.mp (models_axiom hA (.mulSmulComm c)) ![a, b]⟩

/-- Rebuilding `linearAlgStructureOfAlg` from `nonUnitalNonAssocRingOfModels` and
`moduleOfModels` recovers the original `(linearAlgLang k).Structure A`. -/
theorem linearAlgStructureOfAlg_ofModels (hA : (linearAlgVariety k).Models A) :
    @linearAlgStructureOfAlg k _ A
      (nonUnitalNonAssocRingOfModels hA) (moduleOfModels hA) = str := by
  let _ := nonUnitalNonAssocRingOfModels hA
  let _ := moduleOfModels hA
  apply Language.Structure.ext
  · funext n f x
    cases f
    · exact (funMap_linearAlgFn_zero x).symm
    · exact (funMap_linearAlgFn_neg x).symm
    · exact (funMap_linearAlgFn_smul _ x).symm
    · exact (funMap_linearAlgFn_add x).symm
    · exact (funMap_linearAlgFn_mul x).symm
  · funext _ r
    exact PEmpty.elim r

end OfModels

section HomAndEquivBridge
variable {k : Type u} [Semiring k]
  {A : Type w} [NonUnitalNonAssocRing A] [Module k A] [(linearAlgLang k).Structure A]
  [IsCompatibleLinearAlg k A]
  {B : Type w'} [NonUnitalNonAssocRing B] [Module k B] [(linearAlgLang k).Structure B]
  [IsCompatibleLinearAlg k B]

/-- Canonical bijection `(A →ₙₐ[k] B) ≃ (A →[linearAlgLang k] B)` between Mathlib non-unital
`k`-algebra homomorphisms and first-order `(linearAlgLang k)`-homomorphisms (applicable whenever
each side uses `linearAlgStructureOfAlg` or `...OfModels`). -/
def nonUnitalAlgHomEquivLangHom : (A →ₙₐ[k] B) ≃ (A →[linearAlgLang k] B) where
  toFun f :=
    { toFun := f
      map_fun' := fun {_} fn x ↦ by
        cases fn <;> simp [map_zero, map_neg, map_smul, map_add, map_mul]
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  invFun φ :=
    { toFun := φ
      map_zero' := by simpa using φ.map_fun LinearAlgFn.zero default
      map_add' := fun x y ↦ by simpa using φ.map_fun LinearAlgFn.add ![x, y]
      map_mul' := fun x y ↦ by simpa using φ.map_fun LinearAlgFn.mul ![x, y]
      map_smul' := fun c x ↦ by simpa using φ.map_fun (LinearAlgFn.smul c) ![x] }
  left_inv _ := NonUnitalAlgHom.ext fun _ ↦ rfl
  right_inv _ := Language.Hom.ext fun _ ↦ rfl

@[simp, grind =]
theorem nonUnitalAlgHomEquivLangHom_apply (f : A →ₙₐ[k] B) (a : A) :
    nonUnitalAlgHomEquivLangHom f a = f a := rfl

@[simp, grind =]
theorem nonUnitalAlgHomEquivLangHom_symm_apply (φ : A →[linearAlgLang k] B) (a : A) :
    nonUnitalAlgHomEquivLangHom.symm φ a = φ a := rfl

@[simp]
theorem nonUnitalAlgHomEquivLangHom_id :
    nonUnitalAlgHomEquivLangHom (NonUnitalAlgHom.id k A) = Language.Hom.id (linearAlgLang k) A :=
  Language.Hom.ext fun _ ↦ rfl

@[simp]
theorem nonUnitalAlgHomEquivLangHom_symm_id :
    (nonUnitalAlgHomEquivLangHom (k := k) (A := A) (B := A)).symm
      (Language.Hom.id (linearAlgLang k) A) = NonUnitalAlgHom.id k A :=
  NonUnitalAlgHom.ext fun _ ↦ rfl

theorem nonUnitalAlgHomEquivLangHom_comp {C : Type*}
    [NonUnitalNonAssocRing C] [Module k C] [(linearAlgLang k).Structure C]
    [IsCompatibleLinearAlg k C] (g : B →ₙₐ[k] C) (f : A →ₙₐ[k] B) :
    nonUnitalAlgHomEquivLangHom (g.comp f) =
      (nonUnitalAlgHomEquivLangHom g).comp (nonUnitalAlgHomEquivLangHom f) :=
  Language.Hom.ext fun _ ↦ rfl

/-- Canonical bijection `(A ≃ₙₐ[k] B) ≃ (A ≃[linearAlgLang k] B)` between Mathlib non-unital
`k`-algebra isomorphisms and first-order `(linearAlgLang k)`-isomorphisms. -/
def nonUnitalAlgEquivEquivLangEquiv : (A ≃ₙₐ[k] B) ≃ (A ≃[linearAlgLang k] B) where
  toFun e :=
    { toEquiv := e.toEquiv
      map_fun' := (nonUnitalAlgHomEquivLangHom e.toNonUnitalAlgHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  invFun e :=
    { toEquiv := e.toEquiv
      map_add' := (nonUnitalAlgHomEquivLangHom.symm e.toHom).map_add'
      map_mul' := (nonUnitalAlgHomEquivLangHom.symm e.toHom).map_mul'
      map_smul' := (nonUnitalAlgHomEquivLangHom.symm e.toHom).map_smul' }
  left_inv _ := NonUnitalAlgEquiv.ext fun _ ↦ rfl
  right_inv _ := Language.Equiv.ext fun _ ↦ rfl

@[simp, grind =]
theorem nonUnitalAlgEquivEquivLangEquiv_apply (e : A ≃ₙₐ[k] B) (a : A) :
    nonUnitalAlgEquivEquivLangEquiv (k := k) e a = e a := rfl

@[simp, grind =]
theorem nonUnitalAlgEquivEquivLangEquiv_symm_apply (e : A ≃[linearAlgLang k] B) (a : A) :
    (nonUnitalAlgEquivEquivLangEquiv (k := k)).symm e a = e a := rfl

@[simp]
theorem nonUnitalAlgEquivEquivLangEquiv_refl :
    nonUnitalAlgEquivEquivLangEquiv (NonUnitalAlgEquiv.refl k A) =
      Language.Equiv.refl (linearAlgLang k) A :=
  Language.Equiv.ext fun _ ↦ rfl

@[simp]
theorem nonUnitalAlgEquivEquivLangEquiv_symm (e : A ≃ₙₐ[k] B) :
    (nonUnitalAlgEquivEquivLangEquiv (k := k) e).symm =
      nonUnitalAlgEquivEquivLangEquiv (k := k) e.symm :=
  Language.Equiv.ext fun _ ↦ rfl

theorem nonUnitalAlgEquivEquivLangEquiv_trans {C : Type*}
    [NonUnitalNonAssocRing C] [Module k C] [(linearAlgLang k).Structure C]
    [IsCompatibleLinearAlg k C] (e₁ : A ≃ₙₐ[k] B) (e₂ : B ≃ₙₐ[k] C) :
    nonUnitalAlgEquivEquivLangEquiv (k := k) (e₁.trans e₂) =
      (nonUnitalAlgEquivEquivLangEquiv (k := k) e₂).comp
        (nonUnitalAlgEquivEquivLangEquiv (k := k) e₁) :=
  Language.Equiv.ext fun _ ↦ rfl

end HomAndEquivBridge

/-! ### 3. Canonical isomorphism of free linear algebras -/

section FreeAlgebraBridge

/-- The syntactic quotient `(derivesCongruence (linearAlgVariety k).equations X).Quotient` models
`linearAlgVariety k`. -/
theorem freeLinearAlg_models (k : Type u) [Field k] (X : Type v) :
    (linearAlgVariety k).Models
      (derivesCongruence (linearAlgVariety k).equations X).Quotient :=
  (Variety.models_iff _ _).mpr fun _ he ↦
    derivesCongruence_quotient_satisfies (linearAlgVariety k).equations X he

/-- Canonical `(linearAlgLang k)`-homomorphism from the universal-algebraic free algebra
`(derivesCongruence (linearAlgVariety k).equations X).Quotient` to
`FreeNonUnitalNonAssocAlgebra k X`. -/
noncomputable def freeLinearAlgToMathlib (k : Type u) [Field k] (X : Type v) :
    (derivesCongruence (linearAlgVariety k).equations X).Quotient →[linearAlgLang k]
      FreeNonUnitalNonAssocAlgebra k X :=
  (derivesCongruence (linearAlgVariety k).equations X).lift
    (Term.evalHom (FreeNonUnitalNonAssocAlgebra.of k))
    fun _ _ hd ↦
      satisfiesEquation_iff.mp
        (hd.sound ((Variety.models_iff _ _).mp
          (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k X))))
        (FreeNonUnitalNonAssocAlgebra.of k)

@[grind =]
theorem freeLinearAlgToMathlib_quotMk_var (k : Type u) [Field k] (X : Type v) (x : X) :
    freeLinearAlgToMathlib k X
      ((derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x)) =
      FreeNonUnitalNonAssocAlgebra.of k x := rfl

@[simp, grind =]
theorem freeLinearAlgToMathlib_toQuotient_var (k : Type u) [Field k] (X : Type v) (x : X) :
    freeLinearAlgToMathlib k X
      ((derivesCongruence (linearAlgVariety k).equations X).toQuotient (Term.var x)) =
      FreeNonUnitalNonAssocAlgebra.of k x := rfl

/-- Canonical `(linearAlgLang k)`-homomorphism from `FreeNonUnitalNonAssocAlgebra k X` to
`(derivesCongruence (linearAlgVariety k).equations X).Quotient`. -/
noncomputable def mathlibToFreeLinearAlg (k : Type u) [Field k] (X : Type v) :
    FreeNonUnitalNonAssocAlgebra k X →[linearAlgLang k]
      (derivesCongruence (linearAlgVariety k).equations X).Quotient :=
  let hQ := freeLinearAlg_models k X
  let _ := nonUnitalNonAssocRingOfModels hQ
  let _ := moduleOfModels hQ
  let _ := isScalarTowerOfModels hQ
  let _ := smulCommClassOfModels hQ
  nonUnitalAlgHomEquivLangHom (k := k)
    (FreeNonUnitalNonAssocAlgebra.lift k
      (fun x : X ↦ (derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x)))

@[simp, grind =]
theorem mathlibToFreeLinearAlg_of (k : Type u) [Field k] (X : Type v) (x : X) :
    mathlibToFreeLinearAlg k X (FreeNonUnitalNonAssocAlgebra.of k x) =
      (derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x) := by
  let hQ := freeLinearAlg_models k X
  let _ := nonUnitalNonAssocRingOfModels hQ
  let _ := moduleOfModels hQ
  let _ := isScalarTowerOfModels hQ
  let _ := smulCommClassOfModels hQ
  exact FreeNonUnitalNonAssocAlgebra.lift_of_apply k
    (fun y : X ↦ (derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var y)) x

/-- Canonical `(linearAlgLang k)`-isomorphism between the syntactic variety free algebra
`(derivesCongruence (linearAlgVariety k).equations X).Quotient` and Mathlib's
`FreeNonUnitalNonAssocAlgebra k X`. -/
noncomputable def freeLinearAlgEquiv (k : Type u) [Field k] (X : Type v) :
    (derivesCongruence (linearAlgVariety k).equations X).Quotient ≃[linearAlgLang k]
      FreeNonUnitalNonAssocAlgebra k X := by
  have hcomp₁ : (mathlibToFreeLinearAlg k X).comp (freeLinearAlgToMathlib k X) =
      Language.Hom.id (linearAlgLang k) _ :=
    Congruence.hom_ext (Term.hom_ext fun x ↦ by
      change mathlibToFreeLinearAlg k X
        (freeLinearAlgToMathlib k X
          ((derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x))) = _
      rw [freeLinearAlgToMathlib_quotMk_var, mathlibToFreeLinearAlg_of]; rfl)
  have hcomp₂ : (freeLinearAlgToMathlib k X).comp (mathlibToFreeLinearAlg k X) =
      Language.Hom.id (linearAlgLang k) _ := by
    let hQ := freeLinearAlg_models k X
    let _ := nonUnitalNonAssocRingOfModels hQ
    let _ := moduleOfModels hQ
    let _ := isScalarTowerOfModels hQ
    let _ := smulCommClassOfModels hQ
    apply (nonUnitalAlgHomEquivLangHom (k := k)).symm.injective
    apply FreeNonUnitalNonAssocAlgebra.hom_ext
    intro x
    change freeLinearAlgToMathlib k X
      (mathlibToFreeLinearAlg k X (FreeNonUnitalNonAssocAlgebra.of k x)) =
      FreeNonUnitalNonAssocAlgebra.of k x
    rw [mathlibToFreeLinearAlg_of, freeLinearAlgToMathlib_quotMk_var]
  exact
    { toEquiv :=
        { toFun := freeLinearAlgToMathlib k X
          invFun := mathlibToFreeLinearAlg k X
          left_inv := fun q ↦ DFunLike.congr_fun hcomp₁ q
          right_inv := fun p ↦ DFunLike.congr_fun hcomp₂ p }
      map_fun' := (freeLinearAlgToMathlib k X).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }

@[grind =]
theorem freeLinearAlgEquiv_gen (k : Type u) [Field k] (X : Type v) (x : X) :
    freeLinearAlgEquiv k X
      ((derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x)) =
      FreeNonUnitalNonAssocAlgebra.of k x := rfl

@[simp, grind =]
theorem freeLinearAlgEquiv_toQuotient_var (k : Type u) [Field k] (X : Type v) (x : X) :
    freeLinearAlgEquiv k X
      ((derivesCongruence (linearAlgVariety k).equations X).toQuotient (Term.var x)) =
      FreeNonUnitalNonAssocAlgebra.of k x := rfl

@[simp, grind =]
theorem freeLinearAlgEquiv_symm_of (k : Type u) [Field k] (X : Type v) (x : X) :
    (freeLinearAlgEquiv k X).symm (FreeNonUnitalNonAssocAlgebra.of k x) =
      (derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x) :=
  mathlibToFreeLinearAlg_of k X x

/-- Non-unital `k`-algebra isomorphism counterpart of `freeLinearAlgEquiv`. -/
noncomputable def freeLinearAlgNonUnitalAlgEquiv (k : Type u) [Field k] (X : Type v) :
    let hQ := freeLinearAlg_models k X
    let _ := nonUnitalNonAssocRingOfModels hQ
    let _ := moduleOfModels hQ
    (derivesCongruence (linearAlgVariety k).equations X).Quotient ≃ₙₐ[k]
      FreeNonUnitalNonAssocAlgebra k X :=
  let hQ := freeLinearAlg_models k X
  let _ := nonUnitalNonAssocRingOfModels hQ
  let _ := moduleOfModels hQ
  (nonUnitalAlgEquivEquivLangEquiv (k := k)).symm (freeLinearAlgEquiv k X)

/-- Universal-lifting correspondence: lifting `a : X → A` out of `FreeNonUnitalNonAssocAlgebra k X`
via `FreeNonUnitalNonAssocAlgebra.lift k a` corresponds along `freeLinearAlgEquiv k X` to universal
congruence lifting of `Term.evalHom a` out of
`(derivesCongruence (linearAlgVariety k).equations X).Quotient`. -/
theorem freeLinearAlg_lift_comp_equiv (k : Type u) [Field k] (X : Type v)
    {A : Type w} [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (a : X → A) :
    let _ := linearAlgStructureOfAlg k A
    (nonUnitalAlgHomEquivLangHom (FreeNonUnitalNonAssocAlgebra.lift k a)).comp
      (freeLinearAlgEquiv k X).toHom =
      (derivesCongruence (linearAlgVariety k).equations X).lift (Term.evalHom a)
        (fun _ _ hd ↦ satisfiesEquation_iff.mp
          (hd.sound ((Variety.models_iff _ _).mp (linearAlgVariety_models_ofAlg k A))) a) := by
  let _ := linearAlgStructureOfAlg k A
  refine Congruence.hom_ext (Term.hom_ext fun x ↦ ?_)
  change FreeNonUnitalNonAssocAlgebra.lift k a
    (freeLinearAlgEquiv k X
      ((derivesCongruence (linearAlgVariety k).equations X).quotMk (Term.var x))) = a x
  rw [freeLinearAlgEquiv_gen, FreeNonUnitalNonAssocAlgebra.lift_of_apply]

end FreeAlgebraBridge

end Papers.arxiv_1106_4853
