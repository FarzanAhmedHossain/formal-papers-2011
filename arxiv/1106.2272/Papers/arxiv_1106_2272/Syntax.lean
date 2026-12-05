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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syntax, Cirquents, Models, Substitutions, and Binarity for CL6 and CL2

This module defines the formulas of **CL6** and **CL2**, cirquents, classical models and
tautologies, formula and atomic-level substitutions, and the binarity / normal-binarity
conditions from Section 2 of Wenyan Xu and Sanyang Liu, *Soundness and completeness of the
cirquent calculus system CL6 for computability logic* (`arXiv:1106.2272`, `main.tex:97-165`,
`main.tex:338-347`).

## Main definitions

- `Papers.arxiv_1106_2272.Formula`: **CL6**-formulas in negation normal form over general
  atoms `Gen`, non-logical elementary atoms `Elem`, and logical atoms `⊤`, `⊥`.
- `Papers.arxiv_1106_2272.CL2Formula`: **CL2**-formulas extending **CL6** with choice
  conjunction `⊓` (`chand`) and choice disjunction `⊔` (`chor`), together with
  `CL2Formula.elementarization` and `CL2Formula.Stable`.
- `Papers.arxiv_1106_2272.Cirquent`: a finite pool of **CL6**-formulas paired with a finite
  list of groups (finite subsets of pool indices).
- `Papers.arxiv_1106_2272.Model`, `Cirquent.IsTautology`, `Subst`, `Cirquent.IsInstance`,
  `Cirquent.IsAtomicInstance`, `Cirquent.IsBinary`, `Cirquent.IsNormalBinary`.
-/

public section

namespace Papers.arxiv_1106_2272

universe u v

/-- A **CL6**-formula in negation normal form over general atoms `Gen` and non-logical
elementary atoms `Elem`, with logical atoms `⊤` (`top`) and `⊥` (`bot`), parallel conjunction
`∧` (`and`), and parallel disjunction `∨` (`or`). Negation is defined by De Morgan duality via
`Formula.neg`. -/
inductive Formula (Gen : Type u) (Elem : Type v) : Type (max u v) where
  /-- The logical elementary atom `⊤`. -/
  | top : Formula Gen Elem
  /-- The logical elementary atom `⊥`. -/
  | bot : Formula Gen Elem
  /-- A non-logical elementary literal: `pos = true` for `p`, `pos = false` for `¬p`. -/
  | elemLit (pos : Bool) (a : Elem) : Formula Gen Elem
  /-- A general literal: `pos = true` for `P`, `pos = false` for `¬P`. -/
  | genLit (pos : Bool) (a : Gen) : Formula Gen Elem
  /-- Parallel conjunction `F ∧ G`. -/
  | and (lhs rhs : Formula Gen Elem) : Formula Gen Elem
  /-- Parallel disjunction `F ∨ G`. -/
  | or (lhs rhs : Formula Gen Elem) : Formula Gen Elem
  deriving DecidableEq

/-- A **CL2**-formula in negation normal form, extending `Formula` with choice conjunction
`⊓` (`chand`) and choice disjunction `⊔` (`chor`). -/
inductive CL2Formula (Gen : Type u) (Elem : Type v) : Type (max u v) where
  /-- The logical elementary atom `⊤`. -/
  | top : CL2Formula Gen Elem
  /-- The logical elementary atom `⊥`. -/
  | bot : CL2Formula Gen Elem
  /-- A non-logical elementary literal. -/
  | elemLit (pos : Bool) (a : Elem) : CL2Formula Gen Elem
  /-- A general literal. -/
  | genLit (pos : Bool) (a : Gen) : CL2Formula Gen Elem
  /-- Parallel conjunction `F ∧ G`. -/
  | and (lhs rhs : CL2Formula Gen Elem) : CL2Formula Gen Elem
  /-- Parallel disjunction `F ∨ G`. -/
  | or (lhs rhs : CL2Formula Gen Elem) : CL2Formula Gen Elem
  /-- Choice conjunction `F ⊓ G`. -/
  | chand (lhs rhs : CL2Formula Gen Elem) : CL2Formula Gen Elem
  /-- Choice disjunction `F ⊔ G`. -/
  | chor (lhs rhs : CL2Formula Gen Elem) : CL2Formula Gen Elem
  deriving DecidableEq

/-- A classical model assigning truth values to general atoms and non-logical elementary atoms
(with `⊤` always `true` and `⊥` always `false`). -/
@[ext]
structure Model (Gen : Type u) (Elem : Type v) : Type (max u v) where
  /-- Truth assignment to general atoms. -/
  gen : Gen → Bool
  /-- Truth assignment to non-logical elementary atoms. -/
  elem : Elem → Bool

/-- A substitution sending each general atom to a **CL6**-formula and fixing elementary
atoms. -/
abbrev Subst (Gen : Type u) (Elem : Type v) := Gen → Formula Gen Elem

namespace Formula

variable {Gen : Type u} {Elem : Type v}

/-- Negation on **CL6**-formulas via De Morgan duality (`¬⊤ = ⊥`, `¬⊥ = ⊤`, `¬¬F = F`,
`¬(F ∧ G) = ¬F ∨ ¬G`, `¬(F ∨ G) = ¬F ∧ ¬G`). -/
def neg : Formula Gen Elem → Formula Gen Elem
  | .top => .bot
  | .bot => .top
  | .elemLit b a => .elemLit (!b) a
  | .genLit b a => .genLit (!b) a
  | .and F G => .or F.neg G.neg
  | .or F G => .and F.neg G.neg

/-- Implication `F → G`, defined as `¬F ∨ G`. -/
def imp (F G : Formula Gen Elem) : Formula Gen Elem := .or F.neg G

/-- Embedding of **CL6**-formulas into **CL2**-formulas. -/
def toCL2 : Formula Gen Elem → CL2Formula Gen Elem
  | .top => .top
  | .bot => .bot
  | .elemLit b a => .elemLit b a
  | .genLit b a => .genLit b a
  | .and F G => .and F.toCL2 G.toCL2
  | .or F G => .or F.toCL2 G.toCL2

/-- A **CL6**-formula is elementary iff it contains no general atoms. -/
def IsElementary : Formula Gen Elem → Prop
  | .top => True
  | .bot => True
  | .elemLit _ _ => True
  | .genLit _ _ => False
  | .and F G => F.IsElementary ∧ G.IsElementary
  | .or F G => F.IsElementary ∧ G.IsElementary

/-- A **CL6**-formula is a literal (an atomic formula or its negation, including `⊤`, `⊥`). -/
def IsLiteral : Formula Gen Elem → Prop
  | .top => True
  | .bot => True
  | .elemLit _ _ => True
  | .genLit _ _ => True
  | .and _ _ => False
  | .or _ _ => False

/-- A **CL6**-formula is an atom (positive general, positive non-logical elementary, `⊤`, `⊥`). -/
def IsAtom : Formula Gen Elem → Prop
  | .top => True
  | .bot => True
  | .elemLit true _ => True
  | .genLit true _ => True
  | _ => False

/-- A **CL6**-formula is a non-logical literal (`p`, `¬p`, `P`, or `¬P`). -/
def IsNonLogicalLiteral : Formula Gen Elem → Prop
  | .elemLit _ _ => True
  | .genLit _ _ => True
  | _ => False

/-- Number of binary connectives (`∧`, `∨`) in a **CL6**-formula. -/
def numConnectives : Formula Gen Elem → ℕ
  | .top => 0
  | .bot => 0
  | .elemLit _ _ => 0
  | .genLit _ _ => 0
  | .and F G => F.numConnectives + G.numConnectives + 1
  | .or F G => F.numConnectives + G.numConnectives + 1

/-- Evaluate a **CL6**-formula in a classical model `M`. -/
def eval (M : Model Gen Elem) : Formula Gen Elem → Bool
  | .top => true
  | .bot => false
  | .elemLit true a => M.elem a
  | .elemLit false a => !(M.elem a)
  | .genLit true a => M.gen a
  | .genLit false a => !(M.gen a)
  | .and F G => F.eval M && G.eval M
  | .or F G => F.eval M || G.eval M

/-- Apply a substitution `σ` to a **CL6**-formula. -/
def subst (σ : Subst Gen Elem) : Formula Gen Elem → Formula Gen Elem
  | .top => .top
  | .bot => .bot
  | .elemLit b a => .elemLit b a
  | .genLit true a => σ a
  | .genLit false a => (σ a).neg
  | .and F G => .and (F.subst σ) (G.subst σ)
  | .or F G => .or (F.subst σ) (G.subst σ)

/-- Number of positive occurrences of general atom `P` in `F`. -/
def posCount [DecidableEq Gen] (P : Gen) : Formula Gen Elem → ℕ
  | .top => 0
  | .bot => 0
  | .elemLit _ _ => 0
  | .genLit true a => if a = P then 1 else 0
  | .genLit false _ => 0
  | .and F G => F.posCount P + G.posCount P
  | .or F G => F.posCount P + G.posCount P

/-- Number of negative occurrences of general atom `P` in `F`. -/
def negCount [DecidableEq Gen] (P : Gen) : Formula Gen Elem → ℕ
  | .top => 0
  | .bot => 0
  | .elemLit _ _ => 0
  | .genLit true _ => 0
  | .genLit false a => if a = P then 1 else 0
  | .and F G => F.negCount P + G.negCount P
  | .or F G => F.negCount P + G.negCount P

/-- Total number of occurrences of general atom `P` in `F`. -/
def genCount [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) : ℕ :=
  F.posCount P + F.negCount P

/-- Number of positive occurrences of non-logical elementary atom `p` in `F`. -/
def posElemCount [DecidableEq Elem] (p : Elem) : Formula Gen Elem → ℕ
  | .top => 0
  | .bot => 0
  | .elemLit true a => if a = p then 1 else 0
  | .elemLit false _ => 0
  | .genLit _ _ => 0
  | .and F G => F.posElemCount p + G.posElemCount p
  | .or F G => F.posElemCount p + G.posElemCount p

/-- Number of negative occurrences of non-logical elementary atom `p` in `F`. -/
def negElemCount [DecidableEq Elem] (p : Elem) : Formula Gen Elem → ℕ
  | .top => 0
  | .bot => 0
  | .elemLit true _ => 0
  | .elemLit false a => if a = p then 1 else 0
  | .genLit _ _ => 0
  | .and F G => F.negElemCount p + G.negElemCount p
  | .or F G => F.negElemCount p + G.negElemCount p

/-- Total number of occurrences of non-logical elementary atom `p` in `F`. -/
def elemCount [DecidableEq Elem] (p : Elem) (F : Formula Gen Elem) : ℕ :=
  F.posElemCount p + F.negElemCount p

/-- Finite set of general atoms occurring in `F`. -/
def genAtoms [DecidableEq Gen] : Formula Gen Elem → Finset Gen
  | .top => ∅
  | .bot => ∅
  | .elemLit _ _ => ∅
  | .genLit _ a => {a}
  | .and F G => F.genAtoms ∪ G.genAtoms
  | .or F G => F.genAtoms ∪ G.genAtoms

/-- Finite set of non-logical elementary atoms occurring in `F`. -/
def elemAtoms [DecidableEq Elem] : Formula Gen Elem → Finset Elem
  | .top => ∅
  | .bot => ∅
  | .elemLit _ a => {a}
  | .genLit _ _ => ∅
  | .and F G => F.elemAtoms ∪ G.elemAtoms
  | .or F G => F.elemAtoms ∪ G.elemAtoms

/-- A substitution `σ` is atomic-level iff `σ P` is an atom for every general atom `P`. -/
def IsAtomicSubst (σ : Subst Gen Elem) : Prop :=
  ∀ P : Gen, (σ P).IsAtom

/-- Identity substitution sending every general atom `P` to `genLit true P`. -/
def idSubst : Subst Gen Elem := fun P ↦ .genLit true P

/-- Composition of substitutions: `(compSubst σ τ) P = (τ P).subst σ`. -/
def compSubst (σ τ : Subst Gen Elem) : Subst Gen Elem := fun P ↦ (τ P).subst σ

theorem imp_eq (F G : Formula Gen Elem) : F.imp G = .or F.neg G := by rfl

@[simp]
theorem idSubst_apply (P : Gen) : (idSubst : Subst Gen Elem) P = .genLit true P := by rfl

@[simp]
theorem compSubst_apply (σ τ : Subst Gen Elem) (P : Gen) :
    compSubst σ τ P = (τ P).subst σ := by rfl

@[simp]
theorem isElementary_top : (.top : Formula Gen Elem).IsElementary := by trivial

@[simp]
theorem isElementary_bot : (.bot : Formula Gen Elem).IsElementary := by trivial

@[simp]
theorem isElementary_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).IsElementary := by trivial

@[simp]
theorem not_isElementary_genLit (b : Bool) (a : Gen) :
    ¬ (.genLit b a : Formula Gen Elem).IsElementary := by intro h; exact h

theorem isElementary_and_iff (F G : Formula Gen Elem) :
    (Formula.and F G).IsElementary ↔ F.IsElementary ∧ G.IsElementary := by rfl

theorem isElementary_or_iff (F G : Formula Gen Elem) :
    (Formula.or F G).IsElementary ↔ F.IsElementary ∧ G.IsElementary := by rfl

@[simp]
theorem isLiteral_top : (.top : Formula Gen Elem).IsLiteral := by trivial

@[simp]
theorem isLiteral_bot : (.bot : Formula Gen Elem).IsLiteral := by trivial

@[simp]
theorem isLiteral_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).IsLiteral := by trivial

@[simp]
theorem isLiteral_genLit (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).IsLiteral := by trivial

@[simp]
theorem not_isLiteral_and (F G : Formula Gen Elem) :
    ¬ (Formula.and F G).IsLiteral := by intro h; exact h

@[simp]
theorem not_isLiteral_or (F G : Formula Gen Elem) :
    ¬ (Formula.or F G).IsLiteral := by intro h; exact h

@[simp]
theorem isAtom_top : (.top : Formula Gen Elem).IsAtom := by trivial

@[simp]
theorem isAtom_bot : (.bot : Formula Gen Elem).IsAtom := by trivial

@[simp]
theorem isAtom_elemLit_true (a : Elem) : (.elemLit true a : Formula Gen Elem).IsAtom := by trivial

@[simp]
theorem not_isAtom_elemLit_false (a : Elem) :
    ¬ (.elemLit false a : Formula Gen Elem).IsAtom := by intro h; exact h

@[simp]
theorem isAtom_genLit_true (a : Gen) : (.genLit true a : Formula Gen Elem).IsAtom := by trivial

@[simp]
theorem not_isAtom_genLit_false (a : Gen) :
    ¬ (.genLit false a : Formula Gen Elem).IsAtom := by intro h; exact h

@[simp]
theorem not_isAtom_and (F G : Formula Gen Elem) :
    ¬ (Formula.and F G).IsAtom := by intro h; exact h

@[simp]
theorem not_isAtom_or (F G : Formula Gen Elem) :
    ¬ (Formula.or F G).IsAtom := by intro h; exact h

@[simp]
theorem isNonLogicalLiteral_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).IsNonLogicalLiteral := by trivial

@[simp]
theorem isNonLogicalLiteral_genLit (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).IsNonLogicalLiteral := by trivial

@[simp]
theorem not_isNonLogicalLiteral_top : ¬ (.top : Formula Gen Elem).IsNonLogicalLiteral := by
  intro h; exact h

@[simp]
theorem not_isNonLogicalLiteral_bot : ¬ (.bot : Formula Gen Elem).IsNonLogicalLiteral := by
  intro h; exact h

@[simp]
theorem not_isNonLogicalLiteral_and (F G : Formula Gen Elem) :
    ¬ (Formula.and F G).IsNonLogicalLiteral := by intro h; exact h

@[simp]
theorem not_isNonLogicalLiteral_or (F G : Formula Gen Elem) :
    ¬ (Formula.or F G).IsNonLogicalLiteral := by intro h; exact h

@[simp]
theorem numConnectives_top : (.top : Formula Gen Elem).numConnectives = 0 := by rfl

@[simp]
theorem numConnectives_bot : (.bot : Formula Gen Elem).numConnectives = 0 := by rfl

@[simp]
theorem numConnectives_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).numConnectives = 0 := by rfl

@[simp]
theorem numConnectives_genLit (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).numConnectives = 0 := by rfl

@[simp]
theorem posCount_top [DecidableEq Gen] (P : Gen) :
    (.top : Formula Gen Elem).posCount P = 0 := by rfl

@[simp]
theorem posCount_bot [DecidableEq Gen] (P : Gen) :
    (.bot : Formula Gen Elem).posCount P = 0 := by rfl

@[simp]
theorem posCount_elemLit [DecidableEq Gen] (P : Gen) (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).posCount P = 0 := by rfl

@[simp]
theorem posCount_genLit_true [DecidableEq Gen] (P a : Gen) :
    (.genLit true a : Formula Gen Elem).posCount P = if a = P then 1 else 0 := by rfl

@[simp]
theorem posCount_genLit_false [DecidableEq Gen] (P a : Gen) :
    (.genLit false a : Formula Gen Elem).posCount P = 0 := by rfl

@[simp]
theorem negCount_top [DecidableEq Gen] (P : Gen) :
    (.top : Formula Gen Elem).negCount P = 0 := by rfl

@[simp]
theorem negCount_bot [DecidableEq Gen] (P : Gen) :
    (.bot : Formula Gen Elem).negCount P = 0 := by rfl

@[simp]
theorem negCount_elemLit [DecidableEq Gen] (P : Gen) (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).negCount P = 0 := by rfl

@[simp]
theorem negCount_genLit_true [DecidableEq Gen] (P a : Gen) :
    (.genLit true a : Formula Gen Elem).negCount P = 0 := by rfl

@[simp]
theorem negCount_genLit_false [DecidableEq Gen] (P a : Gen) :
    (.genLit false a : Formula Gen Elem).negCount P = if a = P then 1 else 0 := by rfl

theorem genCount_eq_add [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    F.genCount P = F.posCount P + F.negCount P := by rfl

@[simp]
theorem posElemCount_top [DecidableEq Elem] (p : Elem) :
    (.top : Formula Gen Elem).posElemCount p = 0 := by rfl

@[simp]
theorem posElemCount_bot [DecidableEq Elem] (p : Elem) :
    (.bot : Formula Gen Elem).posElemCount p = 0 := by rfl

@[simp]
theorem posElemCount_elemLit_true [DecidableEq Elem] (p a : Elem) :
    (.elemLit true a : Formula Gen Elem).posElemCount p = if a = p then 1 else 0 := by rfl

@[simp]
theorem posElemCount_elemLit_false [DecidableEq Elem] (p a : Elem) :
    (.elemLit false a : Formula Gen Elem).posElemCount p = 0 := by rfl

@[simp]
theorem posElemCount_genLit [DecidableEq Elem] (p : Elem) (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).posElemCount p = 0 := by rfl

@[simp]
theorem posElemCount_and [DecidableEq Elem] (p : Elem) (F G : Formula Gen Elem) :
    (Formula.and F G).posElemCount p = F.posElemCount p + G.posElemCount p := by rfl

@[simp]
theorem posElemCount_or [DecidableEq Elem] (p : Elem) (F G : Formula Gen Elem) :
    (Formula.or F G).posElemCount p = F.posElemCount p + G.posElemCount p := by rfl

@[simp]
theorem negElemCount_top [DecidableEq Elem] (p : Elem) :
    (.top : Formula Gen Elem).negElemCount p = 0 := by rfl

@[simp]
theorem negElemCount_bot [DecidableEq Elem] (p : Elem) :
    (.bot : Formula Gen Elem).negElemCount p = 0 := by rfl

@[simp]
theorem negElemCount_elemLit_true [DecidableEq Elem] (p a : Elem) :
    (.elemLit true a : Formula Gen Elem).negElemCount p = 0 := by rfl

@[simp]
theorem negElemCount_elemLit_false [DecidableEq Elem] (p a : Elem) :
    (.elemLit false a : Formula Gen Elem).negElemCount p = if a = p then 1 else 0 := by rfl

@[simp]
theorem negElemCount_genLit [DecidableEq Elem] (p : Elem) (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).negElemCount p = 0 := by rfl

@[simp]
theorem negElemCount_and [DecidableEq Elem] (p : Elem) (F G : Formula Gen Elem) :
    (Formula.and F G).negElemCount p = F.negElemCount p + G.negElemCount p := by rfl

@[simp]
theorem negElemCount_or [DecidableEq Elem] (p : Elem) (F G : Formula Gen Elem) :
    (Formula.or F G).negElemCount p = F.negElemCount p + G.negElemCount p := by rfl

theorem elemCount_eq_add [DecidableEq Elem] (p : Elem) (F : Formula Gen Elem) :
    F.elemCount p = F.posElemCount p + F.negElemCount p := by rfl

@[simp]
theorem genAtoms_top [DecidableEq Gen] : (.top : Formula Gen Elem).genAtoms = ∅ := by rfl

@[simp]
theorem genAtoms_bot [DecidableEq Gen] : (.bot : Formula Gen Elem).genAtoms = ∅ := by rfl

@[simp]
theorem genAtoms_elemLit [DecidableEq Gen] (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).genAtoms = ∅ := by rfl

@[simp]
theorem genAtoms_genLit [DecidableEq Gen] (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).genAtoms = {a} := by rfl

@[simp]
theorem genAtoms_and [DecidableEq Gen] (F G : Formula Gen Elem) :
    (Formula.and F G).genAtoms = F.genAtoms ∪ G.genAtoms := by rfl

@[simp]
theorem genAtoms_or [DecidableEq Gen] (F G : Formula Gen Elem) :
    (Formula.or F G).genAtoms = F.genAtoms ∪ G.genAtoms := by rfl

@[simp]
theorem elemAtoms_top [DecidableEq Elem] : (.top : Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_bot [DecidableEq Elem] : (.bot : Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_elemLit [DecidableEq Elem] (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).elemAtoms = {a} := by rfl

@[simp]
theorem elemAtoms_genLit [DecidableEq Elem] (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_and [DecidableEq Elem] (F G : Formula Gen Elem) :
    (Formula.and F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

@[simp]
theorem elemAtoms_or [DecidableEq Elem] (F G : Formula Gen Elem) :
    (Formula.or F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

theorem isAtomicSubst_iff (σ : Subst Gen Elem) :
    IsAtomicSubst σ ↔ ∀ P : Gen, (σ P).IsAtom := by rfl

@[simp]
theorem neg_top : (.top : Formula Gen Elem).neg = .bot := by rfl

@[simp]
theorem neg_bot : (.bot : Formula Gen Elem).neg = .top := by rfl

@[simp]
theorem neg_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).neg = .elemLit (!b) a := by rfl

@[simp]
theorem neg_genLit (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).neg = .genLit (!b) a := by rfl

@[simp]
theorem neg_and (F G : Formula Gen Elem) : (Formula.and F G).neg = .or F.neg G.neg := by rfl

@[simp]
theorem neg_or (F G : Formula Gen Elem) : (Formula.or F G).neg = .and F.neg G.neg := by rfl

@[simp]
theorem neg_neg (F : Formula Gen Elem) : F.neg.neg = F := by
  induction F with
  | top | bot => rfl
  | elemLit b a => simp [neg]
  | genLit b a => simp [neg]
  | and F G ihF ihG => simp [neg, ihF, ihG]
  | or F G ihF ihG => simp [neg, ihF, ihG]

theorem neg_injective : Function.Injective (@neg Gen Elem) :=
  Function.LeftInverse.injective neg_neg

@[simp]
theorem toCL2_top : (.top : Formula Gen Elem).toCL2 = .top := by rfl

@[simp]
theorem toCL2_bot : (.bot : Formula Gen Elem).toCL2 = .bot := by rfl

@[simp]
theorem toCL2_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).toCL2 = .elemLit b a := by rfl

@[simp]
theorem toCL2_genLit (b : Bool) (a : Gen) :
    (.genLit b a : Formula Gen Elem).toCL2 = .genLit b a := by rfl

@[simp]
theorem toCL2_and (F G : Formula Gen Elem) :
    (Formula.and F G).toCL2 = .and F.toCL2 G.toCL2 := by rfl

@[simp]
theorem toCL2_or (F G : Formula Gen Elem) :
    (Formula.or F G).toCL2 = .or F.toCL2 G.toCL2 := by rfl

theorem toCL2_injective : Function.Injective (@toCL2 Gen Elem) := by
  intro F G h
  induction F generalizing G with
  | top => cases G <;> simp_all [toCL2]
  | bot => cases G <;> simp_all [toCL2]
  | elemLit b a => cases G <;> simp_all [toCL2]
  | genLit b a => cases G <;> simp_all [toCL2]
  | and F₁ F₂ ih₁ ih₂ =>
      cases G with
      | and G₁ G₂ =>
          simp only [toCL2, CL2Formula.and.injEq] at h
          rw [ih₁ h.1, ih₂ h.2]
      | _ => simp [toCL2] at h
  | or F₁ F₂ ih₁ ih₂ =>
      cases G with
      | or G₁ G₂ =>
          simp only [toCL2, CL2Formula.or.injEq] at h
          rw [ih₁ h.1, ih₂ h.2]
      | _ => simp [toCL2] at h

@[simp]
theorem eval_top (M : Model Gen Elem) : (.top : Formula Gen Elem).eval M = true := by rfl

@[simp]
theorem eval_bot (M : Model Gen Elem) : (.bot : Formula Gen Elem).eval M = false := by rfl

@[simp]
theorem eval_elemLit_true (M : Model Gen Elem) (a : Elem) :
    (.elemLit true a : Formula Gen Elem).eval M = M.elem a := by rfl

@[simp]
theorem eval_elemLit_false (M : Model Gen Elem) (a : Elem) :
    (.elemLit false a : Formula Gen Elem).eval M = !(M.elem a) := by rfl

@[simp]
theorem eval_genLit_true (M : Model Gen Elem) (a : Gen) :
    (.genLit true a : Formula Gen Elem).eval M = M.gen a := by rfl

@[simp]
theorem eval_genLit_false (M : Model Gen Elem) (a : Gen) :
    (.genLit false a : Formula Gen Elem).eval M = !(M.gen a) := by rfl

@[simp]
theorem eval_and (M : Model Gen Elem) (F G : Formula Gen Elem) :
    (Formula.and F G).eval M = (F.eval M && G.eval M) := by rfl

@[simp]
theorem eval_or (M : Model Gen Elem) (F G : Formula Gen Elem) :
    (Formula.or F G).eval M = (F.eval M || G.eval M) := by rfl

@[simp]
theorem eval_neg (M : Model Gen Elem) (F : Formula Gen Elem) :
    F.neg.eval M = !(F.eval M) := by
  induction F with
  | top | bot => rfl
  | elemLit b a => cases b <;> simp [neg, eval]
  | genLit b a => cases b <;> simp [neg, eval]
  | and F G ihF ihG => simp [neg, eval, ihF, ihG, Bool.not_and]
  | or F G ihF ihG => simp [neg, eval, ihF, ihG, Bool.not_or]

@[simp]
theorem subst_top (σ : Subst Gen Elem) : (.top : Formula Gen Elem).subst σ = .top := by rfl

@[simp]
theorem subst_bot (σ : Subst Gen Elem) : (.bot : Formula Gen Elem).subst σ = .bot := by rfl

@[simp]
theorem subst_elemLit (σ : Subst Gen Elem) (b : Bool) (a : Elem) :
    (.elemLit b a : Formula Gen Elem).subst σ = .elemLit b a := by rfl

@[simp]
theorem subst_genLit_true (σ : Subst Gen Elem) (a : Gen) :
    (.genLit true a : Formula Gen Elem).subst σ = σ a := by rfl

@[simp]
theorem subst_genLit_false (σ : Subst Gen Elem) (a : Gen) :
    (.genLit false a : Formula Gen Elem).subst σ = (σ a).neg := by rfl

@[simp]
theorem subst_and (σ : Subst Gen Elem) (F G : Formula Gen Elem) :
    (Formula.and F G).subst σ = .and (F.subst σ) (G.subst σ) := by rfl

@[simp]
theorem subst_or (σ : Subst Gen Elem) (F G : Formula Gen Elem) :
    (Formula.or F G).subst σ = .or (F.subst σ) (G.subst σ) := by rfl

@[simp]
theorem subst_neg (σ : Subst Gen Elem) (F : Formula Gen Elem) :
    F.neg.subst σ = (F.subst σ).neg := by
  induction F with
  | top | bot => rfl
  | elemLit b a => cases b <;> rfl
  | genLit b a => cases b <;> simp [neg, subst]
  | and F G ihF ihG => simp [neg, subst, ihF, ihG]
  | or F G ihF ihG => simp [neg, subst, ihF, ihG]

@[simp]
theorem subst_idSubst (F : Formula Gen Elem) : F.subst idSubst = F := by
  induction F with
  | top | bot => rfl
  | elemLit b a => rfl
  | genLit b a => cases b <;> rfl
  | and F G ihF ihG => simp [subst, ihF, ihG]
  | or F G ihF ihG => simp [subst, ihF, ihG]

theorem subst_compSubst (σ τ : Subst Gen Elem) (F : Formula Gen Elem) :
    F.subst (compSubst σ τ) = (F.subst τ).subst σ := by
  induction F with
  | top | bot => rfl
  | elemLit b a => rfl
  | genLit b a => cases b <;> simp [subst, compSubst]
  | and F G ihF ihG => simp [subst, ihF, ihG]
  | or F G ihF ihG => simp [subst, ihF, ihG]

/-- Pullback of a model `M` along a substitution `σ`. -/
def substModel (M : Model Gen Elem) (σ : Subst Gen Elem) : Model Gen Elem where
  gen P := (σ P).eval M
  elem p := M.elem p

theorem eval_subst (M : Model Gen Elem) (σ : Subst Gen Elem) (F : Formula Gen Elem) :
    (F.subst σ).eval M = F.eval (substModel M σ) := by
  induction F with
  | top | bot => rfl
  | elemLit b a => cases b <;> rfl
  | genLit b a => cases b <;> simp [subst, eval, substModel]
  | and F G ihF ihG => simp [subst, eval, ihF, ihG]
  | or F G ihF ihG => simp [subst, eval, ihF, ihG]

theorem isElementary_iff_genAtoms_empty [DecidableEq Gen] (F : Formula Gen Elem) :
    F.IsElementary ↔ F.genAtoms = ∅ := by
  induction F with
  | top | bot => simp [IsElementary, genAtoms]
  | elemLit b a => simp [IsElementary, genAtoms]
  | genLit b a => simp [IsElementary, genAtoms]
  | and F G ihF ihG => simp [IsElementary, genAtoms, ihF, ihG]
  | or F G ihF ihG => simp [IsElementary, genAtoms, ihF, ihG]

theorem isElementary_iff_genCount_zero [DecidableEq Gen] (F : Formula Gen Elem) :
    F.IsElementary ↔ ∀ P : Gen, F.genCount P = 0 := by
  induction F with
  | top | bot | elemLit _ _ => simp [IsElementary, genCount, posCount, negCount]
  | genLit b a =>
      simp only [IsElementary, false_iff, not_forall]
      refine ⟨a, ?_⟩
      cases b <;> simp [genCount, posCount, negCount]
  | and F G ihF ihG =>
      simp only [IsElementary, ihF, ihG, genCount, posCount, negCount]
      constructor
      · intro ⟨hF, hG⟩ P
        have := hF P
        have := hG P
        omega
      · intro h
        constructor <;> intro P <;> have := h P <;> omega
  | or F G ihF ihG =>
      simp only [IsElementary, ihF, ihG, genCount, posCount, negCount]
      constructor
      · intro ⟨hF, hG⟩ P
        have := hF P
        have := hG P
        omega
      · intro h
        constructor <;> intro P <;> have := h P <;> omega

theorem posCount_eq_zero_of_isElementary [DecidableEq Gen] {F : Formula Gen Elem}
    (hF : F.IsElementary) (P : Gen) : F.posCount P = 0 := by
  have h := (isElementary_iff_genCount_zero F).mp hF P
  unfold genCount at h
  omega

theorem negCount_eq_zero_of_isElementary [DecidableEq Gen] {F : Formula Gen Elem}
    (hF : F.IsElementary) (P : Gen) : F.negCount P = 0 := by
  have h := (isElementary_iff_genCount_zero F).mp hF P
  unfold genCount at h
  omega

theorem subst_of_isElementary {F : Formula Gen Elem} (hF : F.IsElementary)
    (σ : Subst Gen Elem) : F.subst σ = F := by
  induction F with
  | top | bot | elemLit _ _ => rfl
  | genLit _ _ => cases hF
  | and F G ihF ihG => simp [subst, ihF hF.1, ihG hF.2]
  | or F G ihF ihG => simp [subst, ihF hF.1, ihG hF.2]

theorem isElementary_neg {F : Formula Gen Elem} (hF : F.IsElementary) :
    F.neg.IsElementary := by
  induction F with
  | top | bot | elemLit _ _ => trivial
  | genLit _ _ => cases hF
  | and F G ihF ihG => exact ⟨ihF hF.1, ihG hF.2⟩
  | or F G ihF ihG => exact ⟨ihF hF.1, ihG hF.2⟩

theorem isElementary_of_subst_isElementary [DecidableEq Gen] {F : Formula Gen Elem}
    {σ : Subst Gen Elem} (h : (F.subst σ).IsElementary) {P : Gen} (hP : P ∈ F.genAtoms) :
    (σ P).IsElementary := by
  induction F with
  | top | bot | elemLit _ _ => simp [genAtoms] at hP
  | genLit b a =>
      simp only [genAtoms, Finset.mem_singleton] at hP
      subst hP
      cases b
      · simpa [neg_neg] using isElementary_neg h
      · exact h
  | and F G ihF ihG =>
      simp only [genAtoms, Finset.mem_union] at hP
      rcases hP with hP | hP
      · exact ihF h.1 hP
      · exact ihG h.2 hP
  | or F G ihF ihG =>
      simp only [genAtoms, Finset.mem_union] at hP
      rcases hP with hP | hP
      · exact ihF h.1 hP
      · exact ihG h.2 hP

theorem subst_congr [DecidableEq Gen] {F : Formula Gen Elem} {σ τ : Subst Gen Elem}
    (h : ∀ P ∈ F.genAtoms, σ P = τ P) : F.subst σ = F.subst τ := by
  induction F with
  | top | bot | elemLit _ _ => rfl
  | genLit b a =>
      have ha : σ a = τ a := h a (by simp [genAtoms])
      cases b <;> simp [subst, ha]
  | and F G ihF ihG =>
      simp only [subst]
      rw [ihF (fun P hP ↦ h P (Finset.mem_union_left _ hP)),
        ihG (fun P hP ↦ h P (Finset.mem_union_right _ hP))]
  | or F G ihF ihG =>
      simp only [subst]
      rw [ihF (fun P hP ↦ h P (Finset.mem_union_left _ hP)),
        ihG (fun P hP ↦ h P (Finset.mem_union_right _ hP))]

theorem mem_genAtoms_iff [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    P ∈ F.genAtoms ↔ 0 < F.genCount P := by
  induction F with
  | top | bot | elemLit _ _ => simp [genAtoms, genCount, posCount, negCount]
  | genLit b a =>
      cases b <;> simp only [genAtoms, Finset.mem_singleton, genCount, posCount, negCount]
      · by_cases h : a = P
        · subst h; simp
        · simp [h, Ne.symm h]
      · by_cases h : a = P
        · subst h; simp
        · simp [h, Ne.symm h]
  | and F G ihF ihG =>
      simp only [genAtoms, Finset.mem_union, ihF, ihG, genCount, posCount, negCount]
      omega
  | or F G ihF ihG =>
      simp only [genAtoms, Finset.mem_union, ihF, ihG, genCount, posCount, negCount]
      omega

theorem mem_elemAtoms_iff [DecidableEq Elem] (p : Elem) (F : Formula Gen Elem) :
    p ∈ F.elemAtoms ↔ 0 < F.elemCount p := by
  induction F with
  | top | bot | genLit _ _ => simp [elemAtoms, elemCount, posElemCount, negElemCount]
  | elemLit b a =>
      cases b <;> simp only [elemAtoms, Finset.mem_singleton, elemCount, posElemCount, negElemCount]
      · by_cases h : a = p
        · subst h; simp
        · simp [h, Ne.symm h]
      · by_cases h : a = p
        · subst h; simp
        · simp [h, Ne.symm h]
  | and F G ihF ihG =>
      simp only [elemAtoms, Finset.mem_union, ihF, ihG, elemCount, posElemCount, negElemCount]
      omega
  | or F G ihF ihG =>
      simp only [elemAtoms, Finset.mem_union, ihF, ihG, elemCount, posElemCount, negElemCount]
      omega

@[simp]
theorem posCount_neg [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    F.neg.posCount P = F.negCount P := by
  induction F with
  | top | bot | elemLit _ _ => rfl
  | genLit b a => cases b <;> rfl
  | and F G ihF ihG => simp [neg, posCount, negCount, ihF, ihG]
  | or F G ihF ihG => simp [neg, posCount, negCount, ihF, ihG]

@[simp]
theorem negCount_neg [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    F.neg.negCount P = F.posCount P := by
  induction F with
  | top | bot | elemLit _ _ => rfl
  | genLit b a => cases b <;> rfl
  | and F G ihF ihG => simp [neg, posCount, negCount, ihF, ihG]
  | or F G ihF ihG => simp [neg, posCount, negCount, ihF, ihG]

@[simp]
theorem genAtoms_neg [DecidableEq Gen] (F : Formula Gen Elem) :
    F.neg.genAtoms = F.genAtoms := by
  induction F with
  | top | bot | elemLit _ _ => rfl
  | genLit b a => cases b <;> rfl
  | and F G ihF ihG => simp [neg, genAtoms, ihF, ihG]
  | or F G ihF ihG => simp [neg, genAtoms, ihF, ihG]

@[simp]
theorem elemAtoms_neg [DecidableEq Elem] (F : Formula Gen Elem) :
    F.neg.elemAtoms = F.elemAtoms := by
  induction F with
  | top | bot | genLit _ _ => rfl
  | elemLit b a => cases b <;> rfl
  | and F G ihF ihG => simp [neg, elemAtoms, ihF, ihG]
  | or F G ihF ihG => simp [neg, elemAtoms, ihF, ihG]

@[simp]
theorem posCount_and [DecidableEq Gen] (P : Gen) (F G : Formula Gen Elem) :
    (Formula.and F G).posCount P = F.posCount P + G.posCount P := by rfl

@[simp]
theorem posCount_or [DecidableEq Gen] (P : Gen) (F G : Formula Gen Elem) :
    (Formula.or F G).posCount P = F.posCount P + G.posCount P := by rfl

@[simp]
theorem negCount_and [DecidableEq Gen] (P : Gen) (F G : Formula Gen Elem) :
    (Formula.and F G).negCount P = F.negCount P + G.negCount P := by rfl

@[simp]
theorem negCount_or [DecidableEq Gen] (P : Gen) (F G : Formula Gen Elem) :
    (Formula.or F G).negCount P = F.negCount P + G.negCount P := by rfl

@[simp]
theorem numConnectives_and (F G : Formula Gen Elem) :
    (Formula.and F G).numConnectives = F.numConnectives + G.numConnectives + 1 := by rfl

@[simp]
theorem numConnectives_or (F G : Formula Gen Elem) :
    (Formula.or F G).numConnectives = F.numConnectives + G.numConnectives + 1 := by rfl

theorem isLiteral_iff_numConnectives_zero (F : Formula Gen Elem) :
    F.IsLiteral ↔ F.numConnectives = 0 := by
  cases F <;> simp [IsLiteral, numConnectives]

theorem eval_congr [DecidableEq Gen] [DecidableEq Elem] {F : Formula Gen Elem}
    {M₁ M₂ : Model Gen Elem}
    (hg : ∀ P ∈ F.genAtoms, M₁.gen P = M₂.gen P)
    (he : ∀ p ∈ F.elemAtoms, M₁.elem p = M₂.elem p) :
    F.eval M₁ = F.eval M₂ := by
  induction F with
  | top | bot => rfl
  | elemLit b a =>
      have ha := he a (by simp [elemAtoms])
      cases b <;> simp [eval, ha]
  | genLit b a =>
      have ha := hg a (by simp [genAtoms])
      cases b <;> simp [eval, ha]
  | and F G ihF ihG =>
      simp only [eval]
      rw [ihF (fun P h ↦ hg P (Finset.mem_union_left _ h))
          (fun p h ↦ he p (Finset.mem_union_left _ h)),
        ihG (fun P h ↦ hg P (Finset.mem_union_right _ h))
          (fun p h ↦ he p (Finset.mem_union_right _ h))]
  | or F G ihF ihG =>
      simp only [eval]
      rw [ihF (fun P h ↦ hg P (Finset.mem_union_left _ h))
          (fun p h ↦ he p (Finset.mem_union_left _ h)),
        ihG (fun P h ↦ hg P (Finset.mem_union_right _ h))
          (fun p h ↦ he p (Finset.mem_union_right _ h))]

/-- Monotonicity of evaluation on NNF formulas: if every positive/negative literal occurring
in `F` stays false (i.e. whenever true in `M₂`, also true in `M₁`), then `F` does too. -/
theorem eval_mono_false [DecidableEq Gen] {F : Formula Gen Elem} {M₁ M₂ : Model Gen Elem}
    (he : ∀ p, M₂.elem p = M₁.elem p)
    (hpos : ∀ P, 0 < F.posCount P → M₂.gen P = true → M₁.gen P = true)
    (hneg : ∀ P, 0 < F.negCount P → M₂.gen P = false → M₁.gen P = false)
    (hF : F.eval M₂ = true) : F.eval M₁ = true := by
  induction F with
  | top => rfl
  | bot => simp [eval] at hF
  | elemLit b a =>
      cases b <;> simpa [eval, he a] using hF
  | genLit b a =>
      cases b
      · simp only [eval, Bool.not_eq_true'] at hF ⊢
        exact hneg a (by simp [negCount]) hF
      · exact hpos a (by simp [posCount]) hF
  | and F G ihF ihG =>
      simp only [eval, Bool.and_eq_true] at hF ⊢
      refine ⟨ihF (fun P hP ↦ hpos P (by simp [posCount]; omega))
          (fun P hP ↦ hneg P (by simp [negCount]; omega)) hF.1,
        ihG (fun P hP ↦ hpos P (by simp [posCount]; omega))
          (fun P hP ↦ hneg P (by simp [negCount]; omega)) hF.2⟩
  | or F G ihF ihG =>
      simp only [eval, Bool.or_eq_true] at hF ⊢
      rcases hF with hF | hG
      · exact Or.inl (ihF (fun P hP ↦ hpos P (by simp [posCount]; omega))
          (fun P hP ↦ hneg P (by simp [negCount]; omega)) hF)
      · exact Or.inr (ihG (fun P hP ↦ hpos P (by simp [posCount]; omega))
          (fun P hP ↦ hneg P (by simp [negCount]; omega)) hG)

end Formula

namespace CL2Formula

variable {Gen : Type u} {Elem : Type v}

/-- Negation on **CL2**-formulas via De Morgan duality. -/
def neg : CL2Formula Gen Elem → CL2Formula Gen Elem
  | .top => .bot
  | .bot => .top
  | .elemLit b a => .elemLit (!b) a
  | .genLit b a => .genLit (!b) a
  | .and F G => .or F.neg G.neg
  | .or F G => .and F.neg G.neg
  | .chand F G => .chor F.neg G.neg
  | .chor F G => .chand F.neg G.neg

/-- Elementarization of a **CL2**-formula: replaces every surface general literal and every
surface `⊔`-subformula by `⊥`, and every surface `⊓`-subformula by `⊤`. -/
def elementarization : CL2Formula Gen Elem → Formula Gen Elem
  | .top => .top
  | .bot => .bot
  | .elemLit b a => .elemLit b a
  | .genLit _ _ => .bot
  | .and F G => .and F.elementarization G.elementarization
  | .or F G => .or F.elementarization G.elementarization
  | .chand _ _ => .top
  | .chor _ _ => .bot

/-- A **CL2**-formula is stable iff its elementarization is a classical tautology. -/
def Stable (F : CL2Formula Gen Elem) : Prop :=
  ∀ M : Model Gen Elem, F.elementarization.eval M = true

/-- Finite set of non-logical elementary atoms occurring anywhere in a **CL2**-formula. -/
def elemAtoms [DecidableEq Elem] : CL2Formula Gen Elem → Finset Elem
  | .top => ∅
  | .bot => ∅
  | .elemLit _ a => {a}
  | .genLit _ _ => ∅
  | .and F G => F.elemAtoms ∪ G.elemAtoms
  | .or F G => F.elemAtoms ∪ G.elemAtoms
  | .chand F G => F.elemAtoms ∪ G.elemAtoms
  | .chor F G => F.elemAtoms ∪ G.elemAtoms

@[simp]
theorem elementarization_top :
    (.top : CL2Formula Gen Elem).elementarization = .top := by rfl

@[simp]
theorem elementarization_bot :
    (.bot : CL2Formula Gen Elem).elementarization = .bot := by rfl

@[simp]
theorem elementarization_elemLit (b : Bool) (a : Elem) :
    (.elemLit b a : CL2Formula Gen Elem).elementarization = .elemLit b a := by rfl

@[simp]
theorem elementarization_genLit (b : Bool) (a : Gen) :
    (.genLit b a : CL2Formula Gen Elem).elementarization = .bot := by rfl

@[simp]
theorem elementarization_and (F G : CL2Formula Gen Elem) :
    (CL2Formula.and F G).elementarization =
      .and F.elementarization G.elementarization := by rfl

@[simp]
theorem elementarization_or (F G : CL2Formula Gen Elem) :
    (CL2Formula.or F G).elementarization =
      .or F.elementarization G.elementarization := by rfl

@[simp]
theorem elementarization_chand (F G : CL2Formula Gen Elem) :
    (CL2Formula.chand F G).elementarization = .top := by rfl

@[simp]
theorem elementarization_chor (F G : CL2Formula Gen Elem) :
    (CL2Formula.chor F G).elementarization = .bot := by rfl

theorem stable_iff (F : CL2Formula Gen Elem) :
    F.Stable ↔ ∀ M : Model Gen Elem, F.elementarization.eval M = true := by rfl

@[simp]
theorem elemAtoms_top [DecidableEq Elem] : (.top : CL2Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_bot [DecidableEq Elem] : (.bot : CL2Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_elemLit [DecidableEq Elem] (b : Bool) (a : Elem) :
    (.elemLit b a : CL2Formula Gen Elem).elemAtoms = {a} := by rfl

@[simp]
theorem elemAtoms_genLit [DecidableEq Elem] (b : Bool) (a : Gen) :
    (.genLit b a : CL2Formula Gen Elem).elemAtoms = ∅ := by rfl

@[simp]
theorem elemAtoms_and [DecidableEq Elem] (F G : CL2Formula Gen Elem) :
    (CL2Formula.and F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

@[simp]
theorem elemAtoms_or [DecidableEq Elem] (F G : CL2Formula Gen Elem) :
    (CL2Formula.or F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

@[simp]
theorem elemAtoms_chand [DecidableEq Elem] (F G : CL2Formula Gen Elem) :
    (CL2Formula.chand F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

@[simp]
theorem elemAtoms_chor [DecidableEq Elem] (F G : CL2Formula Gen Elem) :
    (CL2Formula.chor F G).elemAtoms = F.elemAtoms ∪ G.elemAtoms := by rfl

theorem elemAtoms_toCL2 [DecidableEq Elem] (F : Formula Gen Elem) :
    F.toCL2.elemAtoms = F.elemAtoms := by
  induction F with
  | top | bot | elemLit _ _ | genLit _ _ => rfl
  | and F G ihF ihG => simp [ihF, ihG]
  | or F G ihF ihG => simp [ihF, ihG]

theorem elementarization_isElementary (F : CL2Formula Gen Elem) :
    F.elementarization.IsElementary := by
  induction F with
  | top | bot | elemLit _ _ | genLit _ _ | chand _ _ | chor _ _ => trivial
  | and F G ihF ihG => exact ⟨ihF, ihG⟩
  | or F G ihF ihG => exact ⟨ihF, ihG⟩

theorem elementarization_toCL2_le_eval (M : Model Gen Elem) (F : Formula Gen Elem)
    (h : F.toCL2.elementarization.eval M = true) : F.eval M = true := by
  induction F with
  | top => rfl
  | bot => simp [Formula.toCL2] at h
  | elemLit b a => simpa [Formula.toCL2] using h
  | genLit b a => simp [Formula.toCL2] at h
  | and F G ihF ihG =>
      simp only [Formula.toCL2, elementarization, Formula.eval_and, Bool.and_eq_true] at h ⊢
      exact ⟨ihF h.1, ihG h.2⟩
  | or F G ihF ihG =>
      simp only [Formula.toCL2, elementarization, Formula.eval_or, Bool.or_eq_true] at h ⊢
      exact h.imp ihF ihG

end CL2Formula

/-- A cirquent `C = (St^C, Pl^C)`: a finite sequence `pool` of **CL6**-formulas and a finite
sequence `groups` of subsets of pool indices `{0, ..., pool.length - 1}`. -/
@[ext]
structure Cirquent (Gen : Type u) (Elem : Type v) : Type (max u v) where
  /-- The pool of oformulas. -/
  pool : List (Formula Gen Elem)
  /-- The structure (sequence of ogroups), represented as subsets of `{0, ..., pool.length - 1}`. -/
  groups : List (Finset ℕ)
  /-- Every index in every group lies strictly below `pool.length`. -/
  groups_subset : ∀ g ∈ groups, ∀ i ∈ g, i < pool.length

namespace Cirquent

variable {Gen : Type u} {Elem : Type v}

/-- Sum of a `ℕ`-valued function over a list of formulas. -/
def poolSum (f : Formula Gen Elem → ℕ) (l : List (Formula Gen Elem)) : ℕ :=
  l.foldr (fun F acc ↦ f F + acc) 0

@[simp]
theorem poolSum_nil (f : Formula Gen Elem → ℕ) : poolSum f [] = 0 := by rfl

@[simp]
theorem poolSum_cons (f : Formula Gen Elem → ℕ) (F : Formula Gen Elem)
    (l : List (Formula Gen Elem)) : poolSum f (F :: l) = f F + poolSum f l := by rfl

@[simp]
theorem poolSum_append (f : Formula Gen Elem → ℕ) (l₁ l₂ : List (Formula Gen Elem)) :
    poolSum f (l₁ ++ l₂) = poolSum f l₁ + poolSum f l₂ := by
  induction l₁ with
  | nil => simp
  | cons F rest ih =>
      simp only [List.cons_append, poolSum_cons, ih]
      omega

/-- The empty cirquent `⟨⟨⟩, ⟨⟩⟩`. -/
def empty : Cirquent Gen Elem where
  pool := []
  groups := []
  groups_subset _ hg := by cases hg

/-- The single-formula cirquent `(⟨{0}⟩, ⟨F⟩)` representing a **CL6**-formula `F`. -/
def ofFormula (F : Formula Gen Elem) : Cirquent Gen Elem where
  pool := [F]
  groups := [{0}]
  groups_subset g hg i hi := by
    simp only [List.mem_singleton] at hg
    subst hg
    simp only [Finset.mem_singleton] at hi
    subst hi
    exact Nat.zero_lt_one

/-- A group `g` of cirquent `C` is true in model `M` iff at least one of its oformulas is true
in `M`. -/
def GroupTrue (M : Model Gen Elem) (C : Cirquent Gen Elem) (g : Finset ℕ) : Prop :=
  ∃ i ∈ g, ∃ hi : i < C.pool.length, (C.pool[i]'hi).eval M = true

/-- A cirquent `C` is true in model `M` iff every group of `C` is true in `M`. -/
def IsTrue (M : Model Gen Elem) (C : Cirquent Gen Elem) : Prop :=
  ∀ g ∈ C.groups, C.GroupTrue M g

/-- A cirquent `C` is a tautology iff it is true in every classical model. -/
def IsTautology (C : Cirquent Gen Elem) : Prop :=
  ∀ M : Model Gen Elem, C.IsTrue M

/-- Number of positive occurrences of general atom `P` in the pool of `C`. -/
def posCount [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) : ℕ :=
  poolSum (Formula.posCount P) C.pool

/-- Number of negative occurrences of general atom `P` in the pool of `C`. -/
def negCount [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) : ℕ :=
  poolSum (Formula.negCount P) C.pool

/-- Total number of occurrences of general atom `P` in `C`. -/
def genCount [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) : ℕ :=
  C.posCount P + C.negCount P

/-- Finite set of general atoms occurring in `C`. -/
def genAtoms [DecidableEq Gen] (C : Cirquent Gen Elem) : Finset Gen :=
  C.pool.foldr (fun F acc ↦ F.genAtoms ∪ acc) ∅

/-- A cirquent is binary iff no general atom has more than two occurrences in it. -/
def IsBinary [DecidableEq Gen] (C : Cirquent Gen Elem) : Prop :=
  ∀ P : Gen, C.genCount P ≤ 2

/-- A binary cirquent is normal iff whenever a general atom has two occurrences, one is positive
and the other is negative. -/
def IsNormalBinary [DecidableEq Gen] (C : Cirquent Gen Elem) : Prop :=
  C.IsBinary ∧ ∀ P : Gen, C.genCount P = 2 → C.posCount P = 1 ∧ C.negCount P = 1

/-- Apply a substitution `σ` to every oformula in `C`, preserving its structure. -/
def subst (σ : Subst Gen Elem) (C : Cirquent Gen Elem) : Cirquent Gen Elem where
  pool := C.pool.map (Formula.subst σ)
  groups := C.groups
  groups_subset g hg i hi := by
    rw [List.length_map]
    exact C.groups_subset g hg i hi

/-- `B` is an instance of `A` iff `B = A.subst σ` for some substitution `σ`. -/
def IsInstance (B A : Cirquent Gen Elem) : Prop :=
  ∃ σ : Subst Gen Elem, A.subst σ = B

/-- `B` is an atomic-level instance of `A` iff `B = A.subst σ` for some atomic-level
substitution `σ`. -/
def IsAtomicInstance (B A : Cirquent Gen Elem) : Prop :=
  ∃ σ : Subst Gen Elem, Formula.IsAtomicSubst σ ∧ A.subst σ = B

/-- `C` is an instance of some binary tautology. -/
def IsInstanceOfBinaryTautology [DecidableEq Gen] (C : Cirquent Gen Elem) : Prop :=
  ∃ T : Cirquent Gen Elem, T.IsBinary ∧ T.IsTautology ∧ C.IsInstance T

/-- `C` is an atomic-level instance of some normal binary tautology. -/
def IsAtomicInstanceOfNormalBinaryTautology [DecidableEq Gen] (C : Cirquent Gen Elem) : Prop :=
  ∃ T : Cirquent Gen Elem, T.IsNormalBinary ∧ T.IsTautology ∧ C.IsAtomicInstance T

@[simp]
theorem empty_pool : (empty : Cirquent Gen Elem).pool = [] := by rfl

@[simp]
theorem empty_groups : (empty : Cirquent Gen Elem).groups = [] := by rfl

@[simp]
theorem ofFormula_pool (F : Formula Gen Elem) : (ofFormula F).pool = [F] := by rfl

@[simp]
theorem ofFormula_groups (F : Formula Gen Elem) : (ofFormula F).groups = [{0}] := by rfl

@[simp]
theorem subst_pool (σ : Subst Gen Elem) (C : Cirquent Gen Elem) :
    (C.subst σ).pool = C.pool.map (Formula.subst σ) := by rfl

@[simp]
theorem subst_groups (σ : Subst Gen Elem) (C : Cirquent Gen Elem) :
    (C.subst σ).groups = C.groups := by rfl

theorem groupTrue_iff (M : Model Gen Elem) (C : Cirquent Gen Elem) (g : Finset ℕ) :
    C.GroupTrue M g ↔ ∃ i ∈ g, ∃ hi : i < C.pool.length, (C.pool[i]'hi).eval M = true := by rfl

theorem isTrue_iff (M : Model Gen Elem) (C : Cirquent Gen Elem) :
    C.IsTrue M ↔ ∀ g ∈ C.groups, C.GroupTrue M g := by rfl

theorem isTautology_iff (C : Cirquent Gen Elem) :
    C.IsTautology ↔ ∀ M : Model Gen Elem, C.IsTrue M := by rfl

theorem posCount_eq_poolSum [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) :
    C.posCount P = poolSum (Formula.posCount P) C.pool := by rfl

theorem negCount_eq_poolSum [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) :
    C.negCount P = poolSum (Formula.negCount P) C.pool := by rfl

theorem genCount_eq_add [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) :
    C.genCount P = C.posCount P + C.negCount P := by rfl

theorem isBinary_iff [DecidableEq Gen] (C : Cirquent Gen Elem) :
    C.IsBinary ↔ ∀ P : Gen, C.genCount P ≤ 2 := by rfl

theorem isInstance_iff (B A : Cirquent Gen Elem) :
    B.IsInstance A ↔ ∃ σ : Subst Gen Elem, A.subst σ = B := by rfl

theorem isAtomicInstance_iff (B A : Cirquent Gen Elem) :
    B.IsAtomicInstance A ↔ ∃ σ : Subst Gen Elem, Formula.IsAtomicSubst σ ∧ A.subst σ = B := by rfl

theorem isInstanceOfBinaryTautology_iff [DecidableEq Gen] (C : Cirquent Gen Elem) :
    C.IsInstanceOfBinaryTautology ↔
      ∃ T : Cirquent Gen Elem, T.IsBinary ∧ T.IsTautology ∧ C.IsInstance T := by rfl

theorem isAtomicInstanceOfNormalBinaryTautology_iff [DecidableEq Gen] (C : Cirquent Gen Elem) :
    C.IsAtomicInstanceOfNormalBinaryTautology ↔
      ∃ T : Cirquent Gen Elem, T.IsNormalBinary ∧ T.IsTautology ∧ C.IsAtomicInstance T := by rfl

theorem isNormalBinary_iff [DecidableEq Gen] (C : Cirquent Gen Elem) :
    C.IsNormalBinary ↔ ∀ P : Gen, C.posCount P ≤ 1 ∧ C.negCount P ≤ 1 := by
  unfold IsNormalBinary IsBinary genCount
  constructor
  · intro ⟨hbin, hnorm⟩ P
    have hle := hbin P
    by_cases h2 : C.posCount P + C.negCount P = 2
    · have ⟨hp, hn⟩ := hnorm P h2
      omega
    · omega
  · intro h
    refine ⟨fun P ↦ ?_, fun P h2 ↦ ?_⟩
    · have ⟨hp, hn⟩ := h P
      omega
    · have ⟨hp, hn⟩ := h P
      omega

theorem isTrue_ofFormula_iff (M : Model Gen Elem) (F : Formula Gen Elem) :
    (ofFormula F).IsTrue M ↔ F.eval M = true := by
  simp only [IsTrue, GroupTrue, ofFormula, List.mem_singleton, forall_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl, _, h⟩
    exact h
  · intro h
    exact ⟨0, rfl, Nat.zero_lt_one, h⟩

theorem isTautology_ofFormula_iff (F : Formula Gen Elem) :
    (ofFormula F).IsTautology ↔ ∀ M : Model Gen Elem, F.eval M = true := by
  simp only [IsTautology, isTrue_ofFormula_iff]

@[simp]
theorem posCount_ofFormula [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    (ofFormula F).posCount P = F.posCount P := by
  simp [posCount, ofFormula]

@[simp]
theorem negCount_ofFormula [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    (ofFormula F).negCount P = F.negCount P := by
  simp [negCount, ofFormula]

@[simp]
theorem genCount_ofFormula [DecidableEq Gen] (P : Gen) (F : Formula Gen Elem) :
    (ofFormula F).genCount P = F.genCount P := by
  simp [genCount, Formula.genCount]

@[simp]
theorem subst_ofFormula (σ : Subst Gen Elem) (F : Formula Gen Elem) :
    (ofFormula F).subst σ = ofFormula (F.subst σ) := by rfl

@[simp]
theorem subst_idSubst (C : Cirquent Gen Elem) : C.subst Formula.idSubst = C := by
  refine Cirquent.ext ?_ rfl
  simp only [subst]
  simpa using List.map_congr_left (l := C.pool) (g := id) (fun F _ ↦ Formula.subst_idSubst F)

theorem subst_compSubst (σ τ : Subst Gen Elem) (C : Cirquent Gen Elem) :
    C.subst (Formula.compSubst σ τ) = (C.subst τ).subst σ := by
  refine Cirquent.ext ?_ rfl
  simp [subst, Function.comp_def, Formula.subst_compSubst]

theorem isInstance_refl (C : Cirquent Gen Elem) : C.IsInstance C :=
  ⟨Formula.idSubst, subst_idSubst C⟩

theorem isInstance_trans {A B C : Cirquent Gen Elem}
    (hAB : A.IsInstance B) (hBC : B.IsInstance C) : A.IsInstance C := by
  rcases hAB with ⟨σ, rfl⟩
  rcases hBC with ⟨τ, rfl⟩
  exact ⟨Formula.compSubst σ τ, subst_compSubst σ τ C⟩

theorem isTrue_subst (M : Model Gen Elem) (σ : Subst Gen Elem) (C : Cirquent Gen Elem) :
    (C.subst σ).IsTrue M ↔ C.IsTrue (Formula.substModel M σ) := by
  simp only [IsTrue, GroupTrue, subst]
  constructor <;> intro h g hg
  · rcases h g hg with ⟨i, hi, hlt, heval⟩
    refine ⟨i, hi, by simpa using hlt, ?_⟩
    simpa [Formula.eval_subst] using heval
  · rcases h g hg with ⟨i, hi, hlt, heval⟩
    refine ⟨i, hi, by simpa using hlt, ?_⟩
    simpa [Formula.eval_subst] using heval

theorem isTautology_subst {C : Cirquent Gen Elem} (hC : C.IsTautology) (σ : Subst Gen Elem) :
    (C.subst σ).IsTautology := fun M ↦ (isTrue_subst M σ C).mpr (hC _)

theorem mem_genAtoms_iff [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) :
    P ∈ C.genAtoms ↔ 0 < C.genCount P := by
  unfold genAtoms genCount posCount negCount
  induction C.pool with
  | nil => simp
  | cons F rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, poolSum_cons,
        Formula.mem_genAtoms_iff, Formula.genCount, ih]
      omega

theorem mem_genAtoms_iff_exists [DecidableEq Gen] (P : Gen) (C : Cirquent Gen Elem) :
    P ∈ C.genAtoms ↔ ∃ F ∈ C.pool, P ∈ F.genAtoms := by
  unfold genAtoms
  induction C.pool with
  | nil => simp
  | cons F rest ih => simp [ih]

theorem subst_congr [DecidableEq Gen] {C : Cirquent Gen Elem} {σ τ : Subst Gen Elem}
    (h : ∀ P ∈ C.genAtoms, σ P = τ P) : C.subst σ = C.subst τ := by
  refine Cirquent.ext ?_ rfl
  simp only [subst]
  apply List.map_congr_left
  intro F hF
  exact Formula.subst_congr (fun P hP ↦ h P ((mem_genAtoms_iff_exists P C).mpr ⟨F, hF, hP⟩))

theorem isInstance_ofFormula_iff {F : Formula Gen Elem} {T : Cirquent Gen Elem} :
    (ofFormula F).IsInstance T ↔ ∃ T₀ : Formula Gen Elem, T = ofFormula T₀ ∧
      ∃ σ : Subst Gen Elem, T₀.subst σ = F := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hpool : T.pool.map (Formula.subst σ) = [F] := congrArg Cirquent.pool hσ
    have hgroups : T.groups = [{0}] := congrArg Cirquent.groups hσ
    cases hTp : T.pool with
    | nil => simp [hTp] at hpool
    | cons T₀ rest =>
        cases rest with
        | nil =>
            simp only [hTp, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpool
            refine ⟨T₀, ?_, σ, hpool⟩
            exact Cirquent.ext (by simp [ofFormula, hTp]) (by simp [ofFormula, hgroups])
        | cons _ _ => simp [hTp] at hpool
  · rintro ⟨T₀, rfl, σ, hσ⟩
    exact ⟨σ, by simp [hσ]⟩

end Cirquent

end Papers.arxiv_1106_2272

end
