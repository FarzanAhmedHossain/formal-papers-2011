module

public import Papers.arxiv_1106_4853.FreeLinearAlg

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Parametric Verbal Word Families and Sufficiency for Linear Algebras

This module formalizes the canonical polynomial identification for finitely generated free linear
algebras, the parametric word family
$W(\varphi, a, b) = \{0, \varphi(\lambda) x_1, -x_1, x_1 + x_2, a x_1 x_2 + b x_2 x_1\}$, equation
(3.2) (`\label{epi_homo}`), and the sufficiency direction (`←`) of Theorem 3.1 (`\label{words}`) in
A. Tsurkov, *Automorphic Equivalence of Linear Algebras* (`arXiv:1106.4853v2`,
https://arxiv.org/abs/1106.4853, public domain).

## Main declarations

- `freeNonUnitalMapVars`, `freeOfFinEquiv`, `verbalOp_eq_eval`, `eval_of_eq_self`,
  `eval_const_zero`, `verbal_funMap_apply`: canonical `linearAlgLang k`-isomorphism
  `(FreeAlgObj.ofRange (linearAlgVariety k) n).carrier ≃ FreeNonUnitalNonAssocAlgebra k (Fin n)`
  and evaluation correspondence.
- `linearAlgWordFamily`, `linearAlgWordFamily_injective`: parametric word family determined by
  `φ : RingAut k` and `a, b : k`.
- `verbalAlgebra_models_linearAlgWordFamily`: direct verification that `H_W^*` models
  `linearAlgVariety k` for every `k`-linear algebra `H`.
- `sigmaLinearAlgHom`, `sigmaLinearAlgHom_homogSubmodule`, `sigmaLinearAlgHom_bijective`,
  `isAdmissibleWordFamily_linearAlgWordFamily`: sufficiency (`←` of Theorem 3.1) valid over any
  field `k`, including equation (3.2) (`\label{epi_homo}`, $\sigma_F(F_i) = F_i$).

## Source correspondence

All references are to `main.tex`:
- Section 3 (`\label{words}`, `\label{words_list}`, `\label{epi_homo}`, lines 501–511, 743–888):
  `linearAlgWordFamily`, `verbalAlgebra_models_linearAlgWordFamily`,
  `sigmaLinearAlgHom_homogSubmodule`, `isAdmissibleWordFamily_linearAlgWordFamily`.
-/

@[expose] public section


open scoped NonUnitalAlgEquiv
open scoped MonoidAlgebra
open FirstOrder FirstOrder.Language

namespace Papers.arxiv_1106_4853

universe u v w

/-! ### 1. Canonical Polynomial Representation and `linearAlgWordFamily` -/

section CanonicalFreeFin

/-- Non-unital `k`-algebra isomorphism induced by a bijection `e : S ≃ T` on variables. -/
noncomputable def freeNonUnitalMapVars (k : Type u) [CommSemiring k] {S T : Type*} (e : S ≃ T) :
    FreeNonUnitalNonAssocAlgebra k S ≃ₙₐ[k] FreeNonUnitalNonAssocAlgebra k T :=
  { toFun := FreeNonUnitalNonAssocAlgebra.lift k (fun s ↦ FreeNonUnitalNonAssocAlgebra.of k (e s))
    invFun := FreeNonUnitalNonAssocAlgebra.lift k
      (fun t ↦ FreeNonUnitalNonAssocAlgebra.of k (e.symm t))
    left_inv := fun p ↦ by
      have hcomp :
          (FreeNonUnitalNonAssocAlgebra.lift k
              (fun t ↦ FreeNonUnitalNonAssocAlgebra.of k (e.symm t))).comp
            (FreeNonUnitalNonAssocAlgebra.lift k
              (fun s ↦ FreeNonUnitalNonAssocAlgebra.of k (e s))) =
            NonUnitalAlgHom.id k (FreeNonUnitalNonAssocAlgebra k S) :=
        FreeNonUnitalNonAssocAlgebra.hom_ext k fun s ↦ by simp
      exact DFunLike.congr_fun hcomp p
    right_inv := fun q ↦ by
      have hcomp :
          (FreeNonUnitalNonAssocAlgebra.lift k
              (fun s ↦ FreeNonUnitalNonAssocAlgebra.of k (e s))).comp
            (FreeNonUnitalNonAssocAlgebra.lift k
              (fun t ↦ FreeNonUnitalNonAssocAlgebra.of k (e.symm t))) =
            NonUnitalAlgHom.id k (FreeNonUnitalNonAssocAlgebra k T) :=
        FreeNonUnitalNonAssocAlgebra.hom_ext k fun t ↦ by simp
      exact DFunLike.congr_fun hcomp q
    map_mul' := fun _ _ ↦ map_mul _ _ _
    map_add' := fun _ _ ↦ map_add _ _ _
    map_smul' := fun _ _ ↦ map_smul _ _ _ }

@[simp] theorem freeNonUnitalMapVars_of (k : Type u) [CommSemiring k] {S T : Type*} (e : S ≃ T)
    (s : S) :
    freeNonUnitalMapVars k e (FreeNonUnitalNonAssocAlgebra.of k s) =
      FreeNonUnitalNonAssocAlgebra.of k (e s) :=
  FreeNonUnitalNonAssocAlgebra.lift_of_apply k
    (fun x ↦ FreeNonUnitalNonAssocAlgebra.of k (e x)) s

@[simp] theorem freeNonUnitalMapVars_symm_of (k : Type u) [CommSemiring k] {S T : Type*} (e : S ≃ T)
    (t : T) :
    (freeNonUnitalMapVars k e).symm (FreeNonUnitalNonAssocAlgebra.of k t) =
      FreeNonUnitalNonAssocAlgebra.of k (e.symm t) :=
  FreeNonUnitalNonAssocAlgebra.lift_of_apply k
    (fun x ↦ FreeNonUnitalNonAssocAlgebra.of k (e.symm x)) t

/-- Evaluating after renaming variables along `e : S ≃ T` agrees with evaluating at `a ∘ e`. -/
theorem eval_freeNonUnitalMapVars {k : Type u} [Field k] {S T : Type*} (e : S ≃ T)
    {A : Type w} [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (a : T → A)
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.eval a (freeNonUnitalMapVars k e p) =
      FreeNonUnitalNonAssocAlgebra.eval (a ∘ e) p := by
  have hcomp : (FreeNonUnitalNonAssocAlgebra.lift k a).comp
        (freeNonUnitalMapVars k e).toNonUnitalAlgHom =
      FreeNonUnitalNonAssocAlgebra.lift k (a ∘ e) :=
    FreeNonUnitalNonAssocAlgebra.hom_ext k fun s ↦ by simp
  exact DFunLike.congr_fun hcomp p

/-- Canonical `linearAlgLang k`-isomorphism from `ofRange (linearAlgVariety k) n` to
`FreeNonUnitalNonAssocAlgebra k (Fin n)`. -/
noncomputable def freeOfFinEquiv (k : Type u) [Field k] (n : ℕ) :
    (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier ≃[linearAlgLang k]
      FreeNonUnitalNonAssocAlgebra k (Fin n) :=
  let V := linearAlgVariety k
  let eVars := FreeAlgObj.rangeEquiv V n
  let eAlg : FreeNonUnitalNonAssocAlgebra k (FreeAlgObj.ofRange V n).vars ≃[linearAlgLang k]
      FreeNonUnitalNonAssocAlgebra k (Fin n) :=
    nonUnitalAlgEquivEquivLangEquiv (k := k) (freeNonUnitalMapVars k eVars.symm)
  eAlg.comp (freeLinearAlgEquiv k (FreeAlgObj.ofRange V n).vars)

@[simp] theorem freeOfFinEquiv_finGen (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    freeOfFinEquiv k n (FreeAlgObj.finGen (linearAlgVariety k) n i) =
      FreeNonUnitalNonAssocAlgebra.of k i := by
  change nonUnitalAlgEquivEquivLangEquiv (k := k)
      (freeNonUnitalMapVars k (FreeAlgObj.rangeEquiv (linearAlgVariety k) n).symm)
      (freeLinearAlgEquiv k (FreeAlgObj.ofRange (linearAlgVariety k) n).vars
        ((FreeAlgObj.ofRange (linearAlgVariety k) n).gen
          (FreeAlgObj.rangeEquiv (linearAlgVariety k) n i))) = _
  rw [FreeAlgObj.gen_def]
  change (freeNonUnitalMapVars k (FreeAlgObj.rangeEquiv (linearAlgVariety k) n).symm)
    (freeLinearAlgEquiv k _ ((derivesCongruence _ _).quotMk (Term.var _))) = _
  rw [freeLinearAlgEquiv_gen, freeNonUnitalMapVars_of, Equiv.symm_apply_apply]

@[simp] theorem freeOfFinEquiv_symm_of (k : Type u) [Field k] (n : ℕ) (i : Fin n) :
    (freeOfFinEquiv k n).symm (FreeNonUnitalNonAssocAlgebra.of k i) =
      FreeAlgObj.finGen (linearAlgVariety k) n i := by
  apply (freeOfFinEquiv k n).injective
  rw [Language.Equiv.apply_symm_apply, freeOfFinEquiv_finGen]

/-- Evaluating a verbal operation `verbalOp w` in any linear algebra `A` coincides with
non-associative polynomial evaluation of `freeOfFinEquiv k n w`. -/
theorem verbalOp_eq_eval {k : Type u} [Field k] {n : ℕ}
    (w : (FreeAlgObj.ofRange (linearAlgVariety k) n).carrier)
    {A : Type w} [NonUnitalNonAssocRing A] [Module k A]
    [IsScalarTower k A A] [SMulCommClass k A A] (a : Fin n → A) :
    let _ := linearAlgStructureOfAlg k A
    verbalOp w (linearAlgVariety_models_ofAlg k A) a =
      FreeNonUnitalNonAssocAlgebra.eval a (freeOfFinEquiv k n w) := by
  let _ := linearAlgStructureOfAlg k A
  let V := linearAlgVariety k
  let lhs : (FreeAlgObj.ofRange V n).carrier →[linearAlgLang k] A :=
    FreeAlgObj.finLift V n (linearAlgVariety_models_ofAlg k A) a
  let rhs : (FreeAlgObj.ofRange V n).carrier →[linearAlgLang k] A :=
    (nonUnitalAlgHomEquivLangHom (FreeNonUnitalNonAssocAlgebra.lift k a)).comp
      (freeOfFinEquiv k n).toHom
  have heq : lhs = rhs := FreeAlgObj.finHom_ext fun i ↦ by
    rw [FreeAlgObj.finLift_finGen]
    change _ = FreeNonUnitalNonAssocAlgebra.lift k a
      (freeOfFinEquiv k n (FreeAlgObj.finGen V n i))
    rw [freeOfFinEquiv_finGen, FreeNonUnitalNonAssocAlgebra.lift_of_apply]
  exact DFunLike.congr_fun heq w

/-- Evaluating `p : FreeNonUnitalNonAssocAlgebra k S` at the canonical generators recovers `p`. -/
theorem eval_of_eq_self {k : Type u} [Field k] {S : Type*}
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.eval (FreeNonUnitalNonAssocAlgebra.of k) p = p :=
  DFunLike.congr_fun
    (FreeNonUnitalNonAssocAlgebra.hom_ext k fun s ↦ FreeNonUnitalNonAssocAlgebra.lift_of_apply k
      (FreeNonUnitalNonAssocAlgebra.of k) s :
      FreeNonUnitalNonAssocAlgebra.lift k (FreeNonUnitalNonAssocAlgebra.of k) =
        NonUnitalAlgHom.id k (FreeNonUnitalNonAssocAlgebra k S)) p

/-- Evaluating `p : FreeNonUnitalNonAssocAlgebra k S` at the constant zero valuation gives `0`. -/
theorem eval_const_zero {k : Type u} [Field k] {S : Type*} {A : Type w}
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    FreeNonUnitalNonAssocAlgebra.eval (fun _ : S ↦ (0 : A)) p = 0 :=
  DFunLike.congr_fun
    (FreeNonUnitalNonAssocAlgebra.hom_ext k fun s ↦ by simp :
      FreeNonUnitalNonAssocAlgebra.lift k (fun _ : S ↦ (0 : A)) = 0) p

/-- Typed `funMap` bridge for `VerbalAlgebra` over `linearAlgVariety k`. -/
theorem verbal_funMap_apply {k : Type u} [Field k] {W : WordFamily (linearAlgVariety k)}
    {H : Type w} [(linearAlgLang k).Structure H] (hH : (linearAlgVariety k).Models H)
    {n : ℕ} (ω : LinearAlgFn k n) (x : Fin n → VerbalAlgebra W H hH) :
    (Structure.funMap (L := linearAlgLang k) (ω : (linearAlgLang k).Functions n) x).ofVerbal =
      verbalOp (W ω) hH (fun i ↦ (x i).ofVerbal) :=
  VerbalAlgebra.funMap_apply hH ω x

/-- Canonical `WordFamily` of `linearAlgVariety k` parametrized by `φ : RingAut k` and
`a, b : k`: $w_0 = 0$, $w_\lambda = \varphi(\lambda) x_1$, $w_- = -x_1$, $w_+ = x_1 + x_2$,
$w_\cdot = a x_1 x_2 + b x_2 x_1$. -/
noncomputable def linearAlgWordFamily {k : Type u} [Field k]
    (φ : RingAut k) (a b : k) : WordFamily (linearAlgVariety k)
  | _, .zero => (freeOfFinEquiv k 0).symm 0
  | _, .neg => (freeOfFinEquiv k 1).symm (-FreeNonUnitalNonAssocAlgebra.of k 0)
  | _, .smul c => (freeOfFinEquiv k 1).symm (φ c • FreeNonUnitalNonAssocAlgebra.of k 0)
  | _, .add => (freeOfFinEquiv k 2).symm
      (FreeNonUnitalNonAssocAlgebra.of k 0 + FreeNonUnitalNonAssocAlgebra.of k 1)
  | _, .mul => (freeOfFinEquiv k 2).symm
      (a • (FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1) +
       b • (FreeNonUnitalNonAssocAlgebra.of k 1 * FreeNonUnitalNonAssocAlgebra.of k 0))

section LinearAlgWordFamilySimp
variable {k : Type u} [Field k] (φ : RingAut k) (a b : k)

@[simp] theorem freeOfFinEquiv_linearAlgWordFamily_zero :
    freeOfFinEquiv k 0 (linearAlgWordFamily φ a b LinearAlgFn.zero) = 0 :=
  (freeOfFinEquiv k 0).apply_symm_apply _

@[simp] theorem freeOfFinEquiv_linearAlgWordFamily_neg :
    freeOfFinEquiv k 1 (linearAlgWordFamily φ a b LinearAlgFn.neg) =
      -FreeNonUnitalNonAssocAlgebra.of k 0 :=
  (freeOfFinEquiv k 1).apply_symm_apply _

@[simp] theorem freeOfFinEquiv_linearAlgWordFamily_smul (c : k) :
    freeOfFinEquiv k 1 (linearAlgWordFamily φ a b (LinearAlgFn.smul c)) =
      φ c • FreeNonUnitalNonAssocAlgebra.of k 0 :=
  (freeOfFinEquiv k 1).apply_symm_apply _

@[simp] theorem freeOfFinEquiv_linearAlgWordFamily_add :
    freeOfFinEquiv k 2 (linearAlgWordFamily φ a b LinearAlgFn.add) =
      FreeNonUnitalNonAssocAlgebra.of k 0 + FreeNonUnitalNonAssocAlgebra.of k 1 :=
  (freeOfFinEquiv k 2).apply_symm_apply _

@[simp] theorem freeOfFinEquiv_linearAlgWordFamily_mul :
    freeOfFinEquiv k 2 (linearAlgWordFamily φ a b LinearAlgFn.mul) =
      a • (FreeNonUnitalNonAssocAlgebra.of k 0 * FreeNonUnitalNonAssocAlgebra.of k 1) +
      b • (FreeNonUnitalNonAssocAlgebra.of k 1 * FreeNonUnitalNonAssocAlgebra.of k 0) :=
  (freeOfFinEquiv k 2).apply_symm_apply _

theorem verbalOp_linearAlgWordFamily_zero {H : Type w} [NonUnitalNonAssocRing H] [Module k H]
    [IsScalarTower k H H] [SMulCommClass k H H] (x : Fin 0 → H) :
    let _ := linearAlgStructureOfAlg k H
    verbalOp (linearAlgWordFamily φ a b LinearAlgFn.zero)
      (linearAlgVariety_models_ofAlg k H) x = 0 := by
  let _ := linearAlgStructureOfAlg k H
  rw [verbalOp_eq_eval, freeOfFinEquiv_linearAlgWordFamily_zero,
    FreeNonUnitalNonAssocAlgebra.eval_zero]

theorem verbalOp_linearAlgWordFamily_neg {H : Type w} [NonUnitalNonAssocRing H] [Module k H]
    [IsScalarTower k H H] [SMulCommClass k H H] (x : Fin 1 → H) :
    let _ := linearAlgStructureOfAlg k H
    verbalOp (linearAlgWordFamily φ a b LinearAlgFn.neg)
      (linearAlgVariety_models_ofAlg k H) x = -(x 0) := by
  let _ := linearAlgStructureOfAlg k H
  rw [verbalOp_eq_eval, freeOfFinEquiv_linearAlgWordFamily_neg,
    FreeNonUnitalNonAssocAlgebra.eval_neg, FreeNonUnitalNonAssocAlgebra.eval_of]

theorem verbalOp_linearAlgWordFamily_smul {H : Type w} [NonUnitalNonAssocRing H] [Module k H]
    [IsScalarTower k H H] [SMulCommClass k H H] (c : k) (x : Fin 1 → H) :
    let _ := linearAlgStructureOfAlg k H
    verbalOp (linearAlgWordFamily φ a b (LinearAlgFn.smul c))
      (linearAlgVariety_models_ofAlg k H) x = φ c • x 0 := by
  let _ := linearAlgStructureOfAlg k H
  rw [verbalOp_eq_eval, freeOfFinEquiv_linearAlgWordFamily_smul,
    FreeNonUnitalNonAssocAlgebra.eval_smul, FreeNonUnitalNonAssocAlgebra.eval_of]

theorem verbalOp_linearAlgWordFamily_add {H : Type w} [NonUnitalNonAssocRing H] [Module k H]
    [IsScalarTower k H H] [SMulCommClass k H H] (x : Fin 2 → H) :
    let _ := linearAlgStructureOfAlg k H
    verbalOp (linearAlgWordFamily φ a b LinearAlgFn.add)
      (linearAlgVariety_models_ofAlg k H) x = x 0 + x 1 := by
  let _ := linearAlgStructureOfAlg k H
  rw [verbalOp_eq_eval, freeOfFinEquiv_linearAlgWordFamily_add,
    FreeNonUnitalNonAssocAlgebra.eval_add, FreeNonUnitalNonAssocAlgebra.eval_of,
    FreeNonUnitalNonAssocAlgebra.eval_of]

theorem verbalOp_linearAlgWordFamily_mul {H : Type w} [NonUnitalNonAssocRing H] [Module k H]
    [IsScalarTower k H H] [SMulCommClass k H H] (x : Fin 2 → H) :
    let _ := linearAlgStructureOfAlg k H
    verbalOp (linearAlgWordFamily φ a b LinearAlgFn.mul)
      (linearAlgVariety_models_ofAlg k H) x = a • (x 0 * x 1) + b • (x 1 * x 0) := by
  let _ := linearAlgStructureOfAlg k H
  rw [verbalOp_eq_eval, freeOfFinEquiv_linearAlgWordFamily_mul,
    FreeNonUnitalNonAssocAlgebra.eval_add, FreeNonUnitalNonAssocAlgebra.eval_smul,
    FreeNonUnitalNonAssocAlgebra.eval_smul, FreeNonUnitalNonAssocAlgebra.eval_mul,
    FreeNonUnitalNonAssocAlgebra.eval_mul, FreeNonUnitalNonAssocAlgebra.eval_of,
    FreeNonUnitalNonAssocAlgebra.eval_of]

end LinearAlgWordFamilySimp

/-- Parameters `(φ, a, b)` are uniquely determined by `linearAlgWordFamily φ a b`. -/
theorem linearAlgWordFamily_injective {k : Type u} [Field k]
    {φ₁ φ₂ : RingAut k} {a₁ b₁ a₂ b₂ : k}
    (h : @Eq (WordFamily (linearAlgVariety k))
      (linearAlgWordFamily φ₁ a₁ b₁) (linearAlgWordFamily φ₂ a₂ b₂)) :
    φ₁ = φ₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hφ : ∀ c : k, φ₁ c = φ₂ c := fun c ↦ by
    have hsm := congrArg (fun (W : WordFamily (linearAlgVariety k)) ↦ W (LinearAlgFn.smul c)) h
    have hp := congrArg (freeOfFinEquiv k 1) hsm
    rw [freeOfFinEquiv_linearAlgWordFamily_smul, freeOfFinEquiv_linearAlgWordFamily_smul] at hp
    have hcoeff := congrArg (fun p : FreeNonUnitalNonAssocAlgebra k (Fin 1) ↦
      p.coeff (FreeMagma.of 0)) hp
    simpa [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.coeff_single] using hcoeff
  have hmul := congrArg (fun (W : WordFamily (linearAlgVariety k)) ↦ W LinearAlgFn.mul) h
  have hpm := congrArg (freeOfFinEquiv k 2) hmul
  rw [freeOfFinEquiv_linearAlgWordFamily_mul, freeOfFinEquiv_linearAlgWordFamily_mul] at hpm
  have hne01 : (FreeMagma.of (1 : Fin 2) * FreeMagma.of 0) ≠
      (FreeMagma.of (0 : Fin 2) * FreeMagma.of 1) := by
    intro heq; injection heq with h0; cases h0
  have ha : a₁ = a₂ := by
    have hc := congrArg (fun p : FreeNonUnitalNonAssocAlgebra k (Fin 2) ↦
      p.coeff (FreeMagma.of 0 * FreeMagma.of 1)) hpm
    simpa [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, hne01] using hc
  have hb : b₁ = b₂ := by
    have hc := congrArg (fun p : FreeNonUnitalNonAssocAlgebra k (Fin 2) ↦
      p.coeff (FreeMagma.of 1 * FreeMagma.of 0)) hpm
    simpa [FreeNonUnitalNonAssocAlgebra.of, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.coeff_single, hne01.symm] using hc
  exact ⟨RingEquiv.ext hφ, ha, hb⟩

end CanonicalFreeFin

/-! ### 2. Sufficiency (`←` of Theorem 3.1) over Any Field `k` -/

section Sufficiency

variable {k : Type u} [Field k] (φ : RingAut k) (a b : k)

/-- For `W = linearAlgWordFamily φ a b` and any `k`-linear algebra `H`, the derived verbal
algebra `VerbalAlgebra W H _` models `linearAlgVariety k`. -/
theorem verbalAlgebra_models_linearAlgWordFamily {H : Type w} [NonUnitalNonAssocRing H]
    [Module k H] [IsScalarTower k H H] [SMulCommClass k H H] :
    let _ := linearAlgStructureOfAlg k H
    (linearAlgVariety k).Models
      (VerbalAlgebra (linearAlgWordFamily φ a b) H (linearAlgVariety_models_ofAlg k H)) := by
  let _ := linearAlgStructureOfAlg k H
  let hH := linearAlgVariety_models_ofAlg k H
  let W : WordFamily (linearAlgVariety k) := linearAlgWordFamily φ a b
  let VA := VerbalAlgebra W H hH
  let _ : Zero VA := ⟨⟨0⟩⟩
  let _ : Add VA := ⟨fun x y ↦ ⟨x.ofVerbal + y.ofVerbal⟩⟩
  let _ : Neg VA := ⟨fun x ↦ ⟨-x.ofVerbal⟩⟩
  let _ : Mul VA := ⟨fun x y ↦ ⟨a • (x.ofVerbal * y.ofVerbal) + b • (y.ofVerbal * x.ofVerbal)⟩⟩
  let _ : SMul k VA := ⟨fun c x ↦ ⟨φ c • x.ofVerbal⟩⟩
  let _ : NonUnitalNonAssocRing VA :=
    { zero := (0 : VA)
      add := (· + ·)
      neg := (-·)
      mul := (· * ·)
      add_assoc := fun x y z ↦ VerbalAlgebra.ext (add_assoc x.ofVerbal y.ofVerbal z.ofVerbal)
      zero_add := fun x ↦ VerbalAlgebra.ext (zero_add x.ofVerbal)
      add_zero := fun x ↦ VerbalAlgebra.ext (add_zero x.ofVerbal)
      add_comm := fun x y ↦ VerbalAlgebra.ext (add_comm x.ofVerbal y.ofVerbal)
      neg_add_cancel := fun x ↦ VerbalAlgebra.ext (neg_add_cancel x.ofVerbal)
      left_distrib := fun x y z ↦ VerbalAlgebra.ext <| by
        change a • (x.ofVerbal * (y.ofVerbal + z.ofVerbal)) +
            b • ((y.ofVerbal + z.ofVerbal) * x.ofVerbal) =
          (a • (x.ofVerbal * y.ofVerbal) + b • (y.ofVerbal * x.ofVerbal)) +
            (a • (x.ofVerbal * z.ofVerbal) + b • (z.ofVerbal * x.ofVerbal))
        simp only [mul_add, add_mul, smul_add]; abel
      right_distrib := fun x y z ↦ VerbalAlgebra.ext <| by
        change a • ((x.ofVerbal + y.ofVerbal) * z.ofVerbal) +
            b • (z.ofVerbal * (x.ofVerbal + y.ofVerbal)) =
          (a • (x.ofVerbal * z.ofVerbal) + b • (z.ofVerbal * x.ofVerbal)) +
            (a • (y.ofVerbal * z.ofVerbal) + b • (z.ofVerbal * y.ofVerbal))
        simp only [mul_add, add_mul, smul_add]; abel
      zero_mul := fun x ↦ VerbalAlgebra.ext <| by
        change a • (0 * x.ofVerbal) + b • (x.ofVerbal * 0) = 0; simp
      mul_zero := fun x ↦ VerbalAlgebra.ext <| by
        change a • (x.ofVerbal * 0) + b • (0 * x.ofVerbal) = 0; simp
      nsmul := nsmulRec
      zsmul := zsmulRec }
  let _ : Module k VA :=
    { smul := (· • ·)
      one_smul := fun x ↦ VerbalAlgebra.ext <| by
        change φ 1 • x.ofVerbal = x.ofVerbal; simp
      mul_smul := fun c d x ↦ VerbalAlgebra.ext <| by
        change φ (c * d) • x.ofVerbal = φ c • (φ d • x.ofVerbal)
        simp [map_mul, mul_smul]
      smul_zero := fun c ↦ VerbalAlgebra.ext <| by change φ c • (0 : H) = 0; simp
      smul_add := fun c x y ↦ VerbalAlgebra.ext <| by
        change φ c • (x.ofVerbal + y.ofVerbal) = φ c • x.ofVerbal + φ c • y.ofVerbal
        simp [smul_add]
      add_smul := fun c d x ↦ VerbalAlgebra.ext <| by
        change φ (c + d) • x.ofVerbal = φ c • x.ofVerbal + φ d • x.ofVerbal
        simp [map_add, add_smul]
      zero_smul := fun x ↦ VerbalAlgebra.ext <| by
        change φ 0 • x.ofVerbal = 0; simp }
  let _ : IsScalarTower k VA VA := ⟨fun c x y ↦ VerbalAlgebra.ext <| by
    change a • ((φ c • x.ofVerbal) * y.ofVerbal) + b • (y.ofVerbal * (φ c • x.ofVerbal)) =
      φ c • (a • (x.ofVerbal * y.ofVerbal) + b • (y.ofVerbal * x.ofVerbal))
    simp [smul_mul_assoc, mul_smul_comm, smul_add, smul_comm a (φ c), smul_comm b (φ c)]⟩
  let _ : SMulCommClass k VA VA := ⟨fun c x y ↦ VerbalAlgebra.ext <| by
    change φ c • (a • (x.ofVerbal * y.ofVerbal) + b • (y.ofVerbal * x.ofVerbal)) =
      a • (x.ofVerbal * (φ c • y.ofVerbal)) + b • ((φ c • y.ofVerbal) * x.ofVerbal)
    simp [smul_mul_assoc, mul_smul_comm, smul_add, smul_comm a (φ c), smul_comm b (φ c)]⟩
  let _ : IsCompatibleLinearAlg k VA :=
    { funMap_zero := fun x ↦ VerbalAlgebra.ext <|
        (verbal_funMap_apply hH .zero x).trans (verbalOp_linearAlgWordFamily_zero φ a b _)
      funMap_neg := fun x ↦ VerbalAlgebra.ext <|
        (verbal_funMap_apply hH .neg x).trans (verbalOp_linearAlgWordFamily_neg φ a b _)
      funMap_smul := fun c x ↦ VerbalAlgebra.ext <|
        (verbal_funMap_apply hH (.smul c) x).trans (verbalOp_linearAlgWordFamily_smul φ a b c _)
      funMap_add := fun x ↦ VerbalAlgebra.ext <|
        (verbal_funMap_apply hH .add x).trans (verbalOp_linearAlgWordFamily_add φ a b _)
      funMap_mul := fun x ↦ VerbalAlgebra.ext <|
        (verbal_funMap_apply hH .mul x).trans (verbalOp_linearAlgWordFamily_mul φ a b _) }
  exact linearAlgVariety_models_ofCompatible k VA

/-- Canonical generator-fixing `linearAlgLang k`-homomorphism
$\sigma_{F(S)} : F(S) \to F(S)_W^*$ for `W = linearAlgWordFamily φ a b`. -/
noncomputable def sigmaLinearAlgHom (S : Type v) :
    FreeNonUnitalNonAssocAlgebra k S →[linearAlgLang k]
      VerbalAlgebra (linearAlgWordFamily φ a b) (FreeNonUnitalNonAssocAlgebra k S)
        (linearAlgVariety_models_ofAlg k (FreeNonUnitalNonAssocAlgebra k S)) :=
  let A := FreeNonUnitalNonAssocAlgebra k S
  let hVA := verbalAlgebra_models_linearAlgWordFamily φ a b (H := A)
  let _ := nonUnitalNonAssocRingOfModels hVA
  let _ := moduleOfModels hVA
  let _ := isScalarTowerOfModels hVA
  let _ := smulCommClassOfModels hVA
  nonUnitalAlgHomEquivLangHom (k := k)
    (FreeNonUnitalNonAssocAlgebra.lift k
      fun x : S ↦ (⟨FreeNonUnitalNonAssocAlgebra.of k x⟩ :
        VerbalAlgebra (linearAlgWordFamily φ a b) A (linearAlgVariety_models_ofAlg k A)))

section SigmaEval
variable {S : Type v}

@[simp] theorem sigmaLinearAlgHom_of (x : S) :
    (sigmaLinearAlgHom φ a b S (FreeNonUnitalNonAssocAlgebra.of k x)).ofVerbal =
      FreeNonUnitalNonAssocAlgebra.of k x := by
  let A := FreeNonUnitalNonAssocAlgebra k S
  let hVA := verbalAlgebra_models_linearAlgWordFamily φ a b (H := A)
  let _ := nonUnitalNonAssocRingOfModels hVA
  let _ := moduleOfModels hVA
  let _ := isScalarTowerOfModels hVA
  let _ := smulCommClassOfModels hVA
  exact congrArg VerbalAlgebra.ofVerbal (FreeNonUnitalNonAssocAlgebra.lift_of_apply k
    (fun s : S ↦ (⟨FreeNonUnitalNonAssocAlgebra.of k s⟩ :
      VerbalAlgebra (linearAlgWordFamily φ a b) A (linearAlgVariety_models_ofAlg k A))) x)

@[simp] theorem sigmaLinearAlgHom_zero :
    (sigmaLinearAlgHom φ a b S 0).ofVerbal = 0 := by
  have h := congrArg VerbalAlgebra.ofVerbal
    ((sigmaLinearAlgHom φ a b S).map_fun (LinearAlgFn.zero : (linearAlgLang k).Functions 0)
      default)
  rw [funMap_linearAlgFn_zero default,
    verbal_funMap_apply (linearAlgVariety_models_ofAlg k _) .zero] at h
  exact h.trans (verbalOp_linearAlgWordFamily_zero φ a b _)

@[simp] theorem sigmaLinearAlgHom_neg (p : FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S (-p)).ofVerbal = -(sigmaLinearAlgHom φ a b S p).ofVerbal := by
  have h := congrArg VerbalAlgebra.ofVerbal
    ((sigmaLinearAlgHom φ a b S).map_fun (LinearAlgFn.neg : (linearAlgLang k).Functions 1) ![p])
  rw [funMap_linearAlgFn_neg ![p],
    verbal_funMap_apply (linearAlgVariety_models_ofAlg k _) .neg] at h
  exact h.trans (verbalOp_linearAlgWordFamily_neg φ a b _)

@[simp] theorem sigmaLinearAlgHom_smul (c : k) (p : FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S (c • p)).ofVerbal =
      φ c • (sigmaLinearAlgHom φ a b S p).ofVerbal := by
  have h := congrArg VerbalAlgebra.ofVerbal
    ((sigmaLinearAlgHom φ a b S).map_fun
      (LinearAlgFn.smul c : (linearAlgLang k).Functions 1) ![p])
  rw [funMap_linearAlgFn_smul c ![p],
    verbal_funMap_apply (linearAlgVariety_models_ofAlg k _) (.smul c)] at h
  exact h.trans (verbalOp_linearAlgWordFamily_smul φ a b c _)

@[simp] theorem sigmaLinearAlgHom_add (p q : FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S (p + q)).ofVerbal =
      (sigmaLinearAlgHom φ a b S p).ofVerbal + (sigmaLinearAlgHom φ a b S q).ofVerbal := by
  have h := congrArg VerbalAlgebra.ofVerbal
    ((sigmaLinearAlgHom φ a b S).map_fun (LinearAlgFn.add : (linearAlgLang k).Functions 2)
      ![p, q])
  rw [funMap_linearAlgFn_add ![p, q],
    verbal_funMap_apply (linearAlgVariety_models_ofAlg k _) .add] at h
  exact h.trans (verbalOp_linearAlgWordFamily_add φ a b _)

@[simp] theorem sigmaLinearAlgHom_mul (p q : FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S (p * q)).ofVerbal =
      a • ((sigmaLinearAlgHom φ a b S p).ofVerbal * (sigmaLinearAlgHom φ a b S q).ofVerbal) +
      b • ((sigmaLinearAlgHom φ a b S q).ofVerbal * (sigmaLinearAlgHom φ a b S p).ofVerbal) := by
  have h := congrArg VerbalAlgebra.ofVerbal
    ((sigmaLinearAlgHom φ a b S).map_fun (LinearAlgFn.mul : (linearAlgLang k).Functions 2)
      ![p, q])
  rw [funMap_linearAlgFn_mul ![p, q],
    verbal_funMap_apply (linearAlgVariety_models_ofAlg k _) .mul] at h
  exact h.trans (verbalOp_linearAlgWordFamily_mul φ a b _)

theorem sigmaLinearAlgHom_sum {ι : Type*} (s : Finset ι)
    (f : ι → FreeNonUnitalNonAssocAlgebra k S) :
    (sigmaLinearAlgHom φ a b S (∑ i ∈ s, f i)).ofVerbal =
      ∑ i ∈ s, (sigmaLinearAlgHom φ a b S (f i)).ofVerbal := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi,
      sigmaLinearAlgHom_add, ih]

end SigmaEval

private lemma freeNonUnital_eq_sum_support_smul {S : Type v}
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p, p.coeff w • MonoidAlgebra.single w 1 := by
  have h : p = ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support p, MonoidAlgebra.single w (p.coeff w) :=
    MonoidAlgebra.coeff_inj.mp
      (by rw [MonoidAlgebra.coeff_sum]; exact (Finsupp.sum_single p.coeff).symm)
  conv_lhs => rw [h]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma sigmaLinearAlgHom_homogSubmodule_one {S : Type v} :
    (∀ p ∈ homogSubmodule k S 1,
      (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ homogSubmodule k S 1) ∧
    (∀ q ∈ homogSubmodule k S 1,
      ∃ p ∈ homogSubmodule k S 1, (sigmaLinearAlgHom φ a b S p).ofVerbal = q) := by
  classical
  constructor
  · intro p hp
    rw [freeNonUnital_eq_sum_support_smul (k := k) p, sigmaLinearAlgHom_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hdeg : w.degree = 1 := hp w hw
    cases w with
    | mul u v =>
      change (u * v).degree = 1 at hdeg
      rw [FreeMagma.degree_mul] at hdeg
      have hu := u.degree_pos; have hv := v.degree_pos; omega
    | of x =>
      have hof : (MonoidAlgebra.single (FreeMagma.of x) (1 : k) :
          FreeNonUnitalNonAssocAlgebra k S) = FreeNonUnitalNonAssocAlgebra.of k x := rfl
      rw [hof, sigmaLinearAlgHom_smul, sigmaLinearAlgHom_of]
      exact (homogSubmodule k S 1).smul_mem _ (of_mem_homogSubmodule k S x)
  · intro q hq
    let p : FreeNonUnitalNonAssocAlgebra k S :=
      ∑ w ∈ FreeNonUnitalNonAssocAlgebra.support q,
        φ.symm (q.coeff w) • MonoidAlgebra.single w (1 : k)
    refine ⟨p, Submodule.sum_mem _ fun w hw ↦
        (homogSubmodule k S 1).smul_mem _ (single_mem_homogSubmodule k S (hq w hw)), ?_⟩
    rw [sigmaLinearAlgHom_sum]
    conv_rhs => rw [freeNonUnital_eq_sum_support_smul (k := k) q]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hdeg : w.degree = 1 := hq w hw
    cases w with
    | mul u v =>
      change (u * v).degree = 1 at hdeg
      rw [FreeMagma.degree_mul] at hdeg
      have hu := u.degree_pos; have hv := v.degree_pos; omega
    | of x =>
      have hof : (MonoidAlgebra.single (FreeMagma.of x) (1 : k) :
          FreeNonUnitalNonAssocAlgebra k S) = FreeNonUnitalNonAssocAlgebra.of k x := rfl
      rw [hof, sigmaLinearAlgHom_smul, sigmaLinearAlgHom_of, φ.apply_symm_apply]

private lemma sigmaLinearAlgHom_homogSubmodule_succ {S : Type v} (hab₁ : a ≠ b) (hab₂ : a ≠ -b)
    {r : ℕ} (hr : 2 ≤ r)
    (ih : ∀ m < r,
      (∀ p ∈ homogSubmodule k S m,
        (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ homogSubmodule k S m) ∧
      (∀ q ∈ homogSubmodule k S m,
        ∃ p ∈ homogSubmodule k S m, (sigmaLinearAlgHom φ a b S p).ofVerbal = q)) :
    (∀ p ∈ homogSubmodule k S r,
      (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ homogSubmodule k S r) ∧
    (∀ q ∈ homogSubmodule k S r,
      ∃ p ∈ homogSubmodule k S r, (sigmaLinearAlgHom φ a b S p).ofVerbal = q) := by
  classical
  constructor
  · intro p hp
    rw [freeNonUnital_eq_sum_support_smul (k := k) p, sigmaLinearAlgHom_sum]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hdeg : w.degree = r := hp w hw
    cases w with
    | of x => simp only [FreeMagma.degree_of] at hdeg; omega
    | mul u v =>
      change (u * v).degree = r at hdeg
      rw [FreeMagma.degree_mul] at hdeg
      have hu_pos := u.degree_pos; have hv_pos := v.degree_pos
      have hu_img := (ih u.degree (by omega)).1 (MonoidAlgebra.single u (1 : k))
        (single_mem_homogSubmodule k S (c := (1 : k)) (rfl : u.degree = u.degree))
      have hv_img := (ih v.degree (by omega)).1 (MonoidAlgebra.single v (1 : k))
        (single_mem_homogSubmodule k S (c := (1 : k)) (rfl : v.degree = v.degree))
      have hmul : (MonoidAlgebra.single (u.mul v) (1 : k) :
          FreeNonUnitalNonAssocAlgebra k S) =
          MonoidAlgebra.single u 1 * MonoidAlgebra.single v 1 := by
        rw [show u.mul v = u * v from rfl, MonoidAlgebra.single_mul_single, one_mul]
      rw [hmul, sigmaLinearAlgHom_smul, sigmaLinearAlgHom_mul]
      refine (homogSubmodule k S r).smul_mem _ ((homogSubmodule k S r).add_mem ?_ ?_)
      · exact (homogSubmodule k S r).smul_mem _
          (hdeg ▸ mul_mem_homogSubmodule k S hu_img hv_img)
      · exact (homogSubmodule k S r).smul_mem _
          ((by omega : v.degree + u.degree = r) ▸ mul_mem_homogSubmodule k S hv_img hu_img)
  · intro q hq
    have hword : ∀ w ∈ FreeNonUnitalNonAssocAlgebra.support q,
        ∃ pw ∈ homogSubmodule k S r,
          (sigmaLinearAlgHom φ a b S pw).ofVerbal = MonoidAlgebra.single w (q.coeff w) := by
      intro w hw
      have hdeg : w.degree = r := hq w hw
      cases w with
      | of x => simp only [FreeMagma.degree_of] at hdeg; omega
      | mul u v =>
        change (u * v).degree = r at hdeg
        rw [FreeMagma.degree_mul] at hdeg
        have hu_pos := u.degree_pos; have hv_pos := v.degree_pos
        obtain ⟨u', hu'_mem, hu'_eq⟩ :=
          (ih u.degree (by omega)).2 _ (single_mem_homogSubmodule k S rfl)
        obtain ⟨v', hv'_mem, hv'_eq⟩ :=
          (ih v.degree (by omega)).2 _ (single_mem_homogSubmodule k S rfl)
        have hd : a * a - b * b ≠ 0 := by
          rw [show a * a - b * b = (a - b) * (a + b) by ring]
          exact mul_ne_zero (sub_ne_zero.mpr hab₁) fun h ↦
            hab₂ (add_eq_zero_iff_eq_neg.mp h)
        let d : k := (a * a - b * b)⁻¹
        let α : k := a * d
        let β : k := -b * d
        let pw : FreeNonUnitalNonAssocAlgebra k S :=
          φ.symm (q.coeff (u.mul v) * α) • (u' * v') +
          φ.symm (q.coeff (u.mul v) * β) • (v' * u')
        refine ⟨pw, (homogSubmodule k S r).add_mem
            ((homogSubmodule k S r).smul_mem _
              (hdeg ▸ mul_mem_homogSubmodule k S hu'_mem hv'_mem))
            ((homogSubmodule k S r).smul_mem _
              ((by omega : v.degree + u.degree = r) ▸
                mul_mem_homogSubmodule k S hv'_mem hu'_mem)), ?_⟩
        have hsu : (MonoidAlgebra.single u (1 : k) : FreeNonUnitalNonAssocAlgebra k S) *
            MonoidAlgebra.single v 1 = MonoidAlgebra.single (u.mul v) 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]; rfl
        have hsv : (MonoidAlgebra.single v (1 : k) : FreeNonUnitalNonAssocAlgebra k S) *
            MonoidAlgebra.single u 1 = MonoidAlgebra.single (v.mul u) 1 := by
          rw [MonoidAlgebra.single_mul_single, one_mul]; rfl
        have huv_val : (sigmaLinearAlgHom φ a b S (u' * v')).ofVerbal =
            a • MonoidAlgebra.single (u.mul v) (1 : k) +
            b • MonoidAlgebra.single (v.mul u) (1 : k) := by
          rw [sigmaLinearAlgHom_mul, hu'_eq, hv'_eq, hsu, hsv]
        have hvu_val : (sigmaLinearAlgHom φ a b S (v' * u')).ofVerbal =
            b • MonoidAlgebra.single (u.mul v) (1 : k) +
            a • MonoidAlgebra.single (v.mul u) (1 : k) := by
          rw [sigmaLinearAlgHom_mul, hu'_eq, hv'_eq, hsu, hsv, add_comm]
        have hcoeff1 : q.coeff (u.mul v) * α * a + q.coeff (u.mul v) * β * b =
            q.coeff (u.mul v) := by
          calc q.coeff (u.mul v) * α * a + q.coeff (u.mul v) * β * b
              = q.coeff (u.mul v) * ((a * a - b * b) * d) := by dsimp only [α, β]; ring
            _ = q.coeff (u.mul v) := by dsimp only [d]; rw [mul_inv_cancel₀ hd, mul_one]
        have hcoeff2 : q.coeff (u.mul v) * α * b + q.coeff (u.mul v) * β * a = 0 := by
          dsimp only [α, β]; ring
        dsimp only [pw]
        rw [sigmaLinearAlgHom_add, sigmaLinearAlgHom_smul, sigmaLinearAlgHom_smul,
          φ.apply_symm_apply, φ.apply_symm_apply, huv_val, hvu_val]
        simp only [smul_add, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        calc (MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v) * α * a) +
                MonoidAlgebra.single (v.mul u) (q.coeff (u.mul v) * α * b)) +
              (MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v) * β * b) +
                MonoidAlgebra.single (v.mul u) (q.coeff (u.mul v) * β * a))
            = (MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v) * α * a) +
                  MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v) * β * b)) +
                (MonoidAlgebra.single (v.mul u) (q.coeff (u.mul v) * α * b) +
                  MonoidAlgebra.single (v.mul u) (q.coeff (u.mul v) * β * a)) := by abel
          _ = MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v)) +
                MonoidAlgebra.single (v.mul u) 0 := by
              rw [← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add, hcoeff1, hcoeff2]
          _ = MonoidAlgebra.single (u.mul v) (q.coeff (u.mul v)) := by
              rw [MonoidAlgebra.single_zero, add_zero]
    choose pw hpw_mem hpw_eq using fun w : FreeNonUnitalNonAssocAlgebra.support q ↦
      hword w.1 w.2
    refine ⟨∑ w : FreeNonUnitalNonAssocAlgebra.support q, pw w,
      Submodule.sum_mem _ fun w _ ↦ hpw_mem w, ?_⟩
    rw [sigmaLinearAlgHom_sum]
    simp_rw [hpw_eq]
    rw [Finset.sum_coe_sort (FreeNonUnitalNonAssocAlgebra.support q)
      (fun w ↦ MonoidAlgebra.single w (q.coeff w))]
    exact (Finset.sum_congr rfl fun w _ ↦
        (MonoidAlgebra.smul_single _ _ _ :
          (q.coeff w • MonoidAlgebra.single w (1 : k) : FreeNonUnitalNonAssocAlgebra k S) =
            _).trans (by rw [smul_eq_mul, mul_one])).symm.trans
      (freeNonUnital_eq_sum_support_smul (k := k) q).symm

/-- When `a ≠ b` and `a ≠ -b`, $\sigma_{F(S)}$ maps each homogeneous component $F_i$ onto
$F_i$. -/
theorem sigmaLinearAlgHom_homogSubmodule {S : Type v} (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    ∀ i : ℕ,
      (∀ p ∈ homogSubmodule k S i,
        (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ homogSubmodule k S i) ∧
      (∀ q ∈ homogSubmodule k S i,
        ∃ p ∈ homogSubmodule k S i, (sigmaLinearAlgHom φ a b S p).ofVerbal = q) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hr2
    · have hr : r = 0 := by omega
      subst hr
      simp only [homogSubmodule_zero, Submodule.mem_bot]
      exact ⟨fun p hp ↦ by subst hp; simp, fun q hq ↦ ⟨0, rfl, by subst hq; simp⟩⟩
    · subst hr1
      exact sigmaLinearAlgHom_homogSubmodule_one φ a b
    · exact sigmaLinearAlgHom_homogSubmodule_succ φ a b hab₁ hab₂ hr2 ih

private noncomputable def mapCoeffFreeAlg (ψ : k →+* k) (S : Type v) :
    FreeNonUnitalNonAssocAlgebra k S →+ FreeNonUnitalNonAssocAlgebra k S where
  toFun p := (MonoidAlgebra.coeffLinearEquiv k).symm (p.coeff.mapRange ψ (map_zero ψ))
  map_zero' := MonoidAlgebra.coeff_inj.mp (by ext w; simp)
  map_add' p q := MonoidAlgebra.coeff_inj.mp (by ext w; simp [map_add])

private lemma mapCoeffFreeAlg_coeff (ψ : k →+* k) {S : Type v}
    (p : FreeNonUnitalNonAssocAlgebra k S) (w : FreeMagma S) :
    (mapCoeffFreeAlg ψ S p).coeff w = ψ (p.coeff w) := rfl

private lemma mapCoeffFreeAlg_smul (ψ : k →+* k) {S : Type v} (c : k)
    (p : FreeNonUnitalNonAssocAlgebra k S) :
    mapCoeffFreeAlg ψ S (c • p) = ψ c • mapCoeffFreeAlg ψ S p := by
  apply MonoidAlgebra.coeff_inj.mp; ext w; simp [mapCoeffFreeAlg_coeff, map_mul]

private lemma mapCoeffFreeAlg_mem_degLeq {ψ : RingAut k} {S : Type v} {m : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k S} (hp : p ∈ degLeqSubmodule k S m) :
    mapCoeffFreeAlg ψ.toRingHom S p ∈ degLeqSubmodule k S m := fun w hw ↦ by
  rw [FreeNonUnitalNonAssocAlgebra.mem_support_iff, mapCoeffFreeAlg_coeff,
    map_ne_zero_iff ψ.toRingHom ψ.injective] at hw
  exact hp w (FreeNonUnitalNonAssocAlgebra.mem_support_iff.mpr hw)

private lemma mapCoeffFreeAlg_comp_symm {S : Type v} (p : FreeNonUnitalNonAssocAlgebra k S) :
    mapCoeffFreeAlg φ.symm.toRingHom S (mapCoeffFreeAlg φ.toRingHom S p) = p := by
  apply MonoidAlgebra.coeff_inj.mp; ext w; simp [mapCoeffFreeAlg_coeff]

private lemma sigmaLinearAlgHom_mem_degLeq {S : Type v} (hab₁ : a ≠ b) (hab₂ : a ≠ -b) {m : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra k S} (hp : p ∈ degLeqSubmodule k S m) :
    (sigmaLinearAlgHom φ a b S p).ofVerbal ∈ degLeqSubmodule k S m := by
  have hdeg : FreeNonUnitalNonAssocAlgebra.degree p ≤ m := Finset.sup_le fun w hw ↦ hp w hw
  rw [← sum_homogProj_eq k S p m hdeg, sigmaLinearAlgHom_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  have hmem := (sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ i).1
    (homogProj k S i p) (homogProj_mem k S i p)
  exact fun w hw ↦ (hmem w hw).symm ▸ (Finset.mem_Icc.mp hi).2

/-- For `a ≠ ±b` and any finite generating set `S`, $\sigma_{F(S)}$ is bijective. -/
theorem sigmaLinearAlgHom_bijective {S : Type v} [Finite S] (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    Function.Bijective (sigmaLinearAlgHom φ a b S) := by
  have hsurj_val : ∀ q : FreeNonUnitalNonAssocAlgebra k S,
      ∃ p : FreeNonUnitalNonAssocAlgebra k S, (sigmaLinearAlgHom φ a b S p).ofVerbal = q := by
    intro q
    let m := FreeNonUnitalNonAssocAlgebra.degree q
    choose pi _ hpi_eq using fun i : ℕ ↦
      (sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ i).2 (homogProj k S i q)
        (homogProj_mem k S i q)
    refine ⟨∑ i ∈ Finset.Icc 1 m, pi i, ?_⟩
    rw [sigmaLinearAlgHom_sum]
    simp_rw [hpi_eq]
    exact sum_homogProj_eq k S q m le_rfl
  refine ⟨fun p₁ p₂ heq ↦ ?_, fun q ↦ by
    obtain ⟨p, hp⟩ := hsurj_val q.ofVerbal; exact ⟨p, VerbalAlgebra.ext hp⟩⟩
  have hdiff : (sigmaLinearAlgHom φ a b S (p₁ - p₂)).ofVerbal = 0 := by
    have hadd : p₁ = (p₁ - p₂) + p₂ := (sub_add_cancel p₁ p₂).symm
    have heq' := congrArg VerbalAlgebra.ofVerbal heq
    rw [hadd, sigmaLinearAlgHom_add] at heq'
    exact add_right_cancel (heq'.trans (zero_add _).symm)
  suffices hzero : ∀ p : FreeNonUnitalNonAssocAlgebra k S,
      (sigmaLinearAlgHom φ a b S p).ofVerbal = 0 → p = 0 from
    sub_eq_zero.mp (hzero (p₁ - p₂) hdiff)
  intro p hp0
  let m := FreeNonUnitalNonAssocAlgebra.degree p
  let T : degLeqSubmodule k S m →ₗ[k] degLeqSubmodule k S m :=
    { toFun := fun q ↦
        ⟨mapCoeffFreeAlg φ.symm.toRingHom S (sigmaLinearAlgHom φ a b S q.1).ofVerbal,
          mapCoeffFreeAlg_mem_degLeq (ψ := φ.symm)
            (sigmaLinearAlgHom_mem_degLeq φ a b hab₁ hab₂ q.2)⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by simp)
      map_smul' := fun c q ↦ Subtype.ext <| by
        change mapCoeffFreeAlg φ.symm.toRingHom S
            (sigmaLinearAlgHom φ a b S (c • q.1)).ofVerbal =
          c • mapCoeffFreeAlg φ.symm.toRingHom S (sigmaLinearAlgHom φ a b S q.1).ofVerbal
        rw [sigmaLinearAlgHom_smul, mapCoeffFreeAlg_smul]
        simp }
  have hT_surj : Function.Surjective T := by
    intro q
    let q' : FreeNonUnitalNonAssocAlgebra k S := mapCoeffFreeAlg φ.toRingHom S q.1
    have hq'_deg : FreeNonUnitalNonAssocAlgebra.degree q' ≤ m :=
      Finset.sup_le fun w hw ↦ mapCoeffFreeAlg_mem_degLeq (ψ := φ) q.2 w hw
    choose pi hpi_mem hpi_eq using fun i : ℕ ↦
      (sigmaLinearAlgHom_homogSubmodule φ a b hab₁ hab₂ i).2 (homogProj k S i q')
        (homogProj_mem k S i q')
    let p₀ : FreeNonUnitalNonAssocAlgebra k S := ∑ i ∈ Finset.Icc 1 m, pi i
    have hp₀_mem : p₀ ∈ degLeqSubmodule k S m :=
      Submodule.sum_mem _ fun i hi ↦ fun w hw ↦
        (hpi_mem i w hw).symm ▸ (Finset.mem_Icc.mp hi).2
    refine ⟨⟨p₀, hp₀_mem⟩, Subtype.ext ?_⟩
    change mapCoeffFreeAlg φ.symm.toRingHom S (sigmaLinearAlgHom φ a b S p₀).ofVerbal = q.1
    have hsig : (sigmaLinearAlgHom φ a b S p₀).ofVerbal = q' := by
      dsimp only [p₀]; rw [sigmaLinearAlgHom_sum]; simp_rw [hpi_eq]
      exact sum_homogProj_eq k S q' m hq'_deg
    rw [hsig]; exact mapCoeffFreeAlg_comp_symm φ q.1
  have _ : Module.Finite k (degLeqSubmodule k S m) := finite_degLeqSubmodule k S m
  have hT_inj : Function.Injective T := LinearMap.injective_iff_surjective.mpr hT_surj
  have hp_mem : p ∈ degLeqSubmodule k S m := fun w hw ↦ Finset.le_sup hw
  have hTp : T ⟨p, hp_mem⟩ = T 0 := Subtype.ext <| by
    change mapCoeffFreeAlg φ.symm.toRingHom S (sigmaLinearAlgHom φ a b S p).ofVerbal =
      mapCoeffFreeAlg φ.symm.toRingHom S (sigmaLinearAlgHom φ a b S 0).ofVerbal
    rw [hp0, sigmaLinearAlgHom_zero]
  exact congrArg Subtype.val (hT_inj hTp)

/-- For any field `k`, any field automorphism `φ : RingAut k`, and any scalars `a, b : k` with
`a ≠ b` and `a ≠ -b`, the parametric word family `linearAlgWordFamily φ a b` is admissible. -/
theorem isAdmissibleWordFamily_linearAlgWordFamily (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    IsAdmissibleWordFamily (linearAlgWordFamily φ a b) := by
  intro X
  let W : WordFamily (linearAlgVariety k) := linearAlgWordFamily φ a b
  let eX := freeLinearAlgEquiv k X.vars
  let A := FreeNonUnitalNonAssocAlgebra k X.vars
  let hA := linearAlgVariety_models_ofAlg k A
  have hbij := sigmaLinearAlgHom_bijective φ a b (S := X.vars) hab₁ hab₂
  let σA : A ≃[linearAlgLang k] VerbalAlgebra W A hA :=
    { toEquiv := Equiv.ofBijective (sigmaLinearAlgHom φ a b X.vars) hbij
      map_fun' := (sigmaLinearAlgHom φ a b X.vars).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  let eV : VerbalAlgebra W X.carrier X.models ≃[linearAlgLang k] VerbalAlgebra W A hA :=
    { toFun := fun z ↦ ⟨eX z.ofVerbal⟩
      invFun := fun z ↦ ⟨eX.symm z.ofVerbal⟩
      left_inv := fun z ↦ VerbalAlgebra.ext (eX.symm_apply_apply z.ofVerbal)
      right_inv := fun z ↦ VerbalAlgebra.ext (eX.apply_symm_apply z.ofVerbal)
      map_fun' := (verbalHom W X.models hA eX.toHom).map_fun'
      map_rel' := fun {_} r _ ↦ PEmpty.elim r }
  refine ⟨(eV.symm.comp σA).comp eX, fun x ↦ ?_⟩
  change eX.symm (sigmaLinearAlgHom φ a b X.vars (eX (X.gen x))).ofVerbal = X.gen x
  have hx : eX (X.gen x) = FreeNonUnitalNonAssocAlgebra.of k x := freeLinearAlgEquiv_gen k X.vars x
  rw [hx, sigmaLinearAlgHom_of, freeLinearAlgEquiv_symm_of]; rfl

end Sufficiency

end Papers.arxiv_1106_4853
