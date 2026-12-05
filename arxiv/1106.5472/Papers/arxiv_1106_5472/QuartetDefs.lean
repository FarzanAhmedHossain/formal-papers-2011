module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Karapinar, "Quartet fixed point for
   nonlinear contraction", arXiv:1106.5472v1, https://arxiv.org/abs/1106.5472. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Section 2 Definitions: Quartet Mixed Monotonicity, Product Metric, and Control Functions

Formalization of the Section 2 definitions and supporting metric/order/control-function APIs of
Erdal Karapinar, *Quartet fixed point theorems for nonlinear contractions in partially ordered
metric spaces* (`arXiv:1106.5472v1`), under standard Lean axioms, using `X × X × X × X` as the
canonical carrier for `X^4`.

## Main declarations

- `Papers.«arxiv-1106.5472».IsQuartetMixedMonotone`: quartet mixed monotone property on a
  preordered set (`IsQuartetMixedMonotone.apply_le_apply` combines all four coordinate comparisons).
- `Papers.«arxiv-1106.5472».IsQuartetFixedPoint`: quartet fixed point condition (2-by-2 swap
  equations).
- `Papers.«arxiv-1106.5472».IsQuartetMixedGMonotone`: mixed `g`-monotone property for quartet maps
  (`isQuartetMixedGMonotone_id_iff` reduces it to `IsQuartetMixedMonotone`).
- `Papers.«arxiv-1106.5472».IsQuartetCoincidencePoint`: 2-by-2 swap quartet coincidence point
  condition (`isQuartetCoincidencePoint_id_iff` reduces it to `IsQuartetFixedPoint`).
- `Papers.«arxiv-1106.5472».IsCyclicQuartetCoincidencePoint`: cyclic-shift quartet coincidence
  point condition, together with a witness on `ℝ` showing it differs from
  `IsQuartetCoincidencePoint` even for `g = id`.
- `Papers.«arxiv-1106.5472».QuartetCommutes`: commutativity of `g : X → X` and `F : X^4 → X`.
- `Papers.«arxiv-1106.5472».quartetSumDist`: sum product metric on `X^4`, with metric laws,
  comparison inequalities against the supremum product metric, and `CauchySeq`/`Tendsto`
  characterizations.
- `Papers.«arxiv-1106.5472».IsQuartetPhi`: class of continuous control functions
  `φ : [0, ∞) → [0, ∞)` satisfying `φ t < t` for `t > 0`, with `map_zero`, `map_le_self`,
  `tendsto_nhdsWithin_Ioi`, and positive/negative benchmark examples.

## Source correspondence

- `main.tex`, Section 2 (lines 266–354):
  - Definition 11 (lines 271–285): `IsQuartetMixedMonotone`
  - Definition 12 (lines 288–298): `IsQuartetFixedPoint`
  - Definition 13 (lines 299–314): `IsQuartetMixedGMonotone`
  - Definition 14 (lines 317–328): `IsCyclicQuartetCoincidencePoint`
  - Coincidence equations in Theorem 16 (lines 390–395): `IsQuartetCoincidencePoint`
  - Definition 15 (Eq. (2.5), lines 334–341): `QuartetCommutes`
  - Sum metric `\rho` on `X^4` (lines 344–346): `quartetSumDist`
  - Control-function class `\Phi` (lines 348–353): `IsQuartetPhi`,
    `IsQuartetPhi.tendsto_nhdsWithin_Ioi`

## Formalization notes

- Definition 14 (lines 317–328 of `arXiv:1106.5472v1`) writes cyclic shifts
  `F (x, y, z, w) = g x`, `F (y, z, w, x) = g y`, `F (z, w, x, y) = g z`, `F (w, x, y, z) = g w`,
  whereas Definition 12 (lines 288–298) and Theorem 16 (lines
  390–395) use the 2-by-2 swap equations `F (x, y, z, w) = g x`, `F (x, w, z, y) = g y`,
  `F (z, y, x, w) = g z`, `F (z, w, x, y) = g w`. Both predicates are formalized explicitly
  (`IsCyclicQuartetCoincidencePoint` vs `IsQuartetCoincidencePoint`), and
  `exists_isQuartetCoincidencePoint_ne_isCyclicQuartetCoincidencePoint` exhibits their distinction
  even when `g = id` on `ℝ`.
- Class `\Phi` (lines 348–353) writes `(i) \phi(t) < t` without explicitly restricting to `t > 0`
  and writes `(i) \lim_{r \to t+} \phi(r) < t for each r > 0` (which follows from continuity and
  `\phi(t) < t` for `t > 0`, whereas `\phi(0) < 0` would contradict `\phi : [0, ∞) → [0, ∞)`).
  `IsQuartetPhi` formalizes the intended condition `∀ t > 0, φ t < t` on `[0, ∞)`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_1106_5472

section QuartetDefinitions

/-- A mapping `F : X × X × X × X → X` on a preordered set `(X, ≤)` has the quartet mixed monotone
property if `F (x, y, z, w)` is nondecreasing in `x` and `z`, and nonincreasing in `y` and `w`. -/
def IsQuartetMixedMonotone {X : Type*} [Preorder X] (F : X × X × X × X → X) : Prop :=
  (∀ y z w ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
    (∀ x z w ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
    (∀ x y w ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
    (∀ x y z ⦃w₁ w₂ : X⦄, w₁ ≤ w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁))

/-- Definitional unfolding of `IsQuartetMixedMonotone`. -/
theorem isQuartetMixedMonotone_def {X : Type*} [Preorder X] (F : X × X × X × X → X) :
    IsQuartetMixedMonotone F ↔
      (∀ y z w ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
        (∀ x z w ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
        (∀ x y w ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
        (∀ x y z ⦃w₁ w₂ : X⦄, w₁ ≤ w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁)) :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuartetMixedMonotone`. -/
@[simp, grind =]
theorem isQuartetMixedMonotone_iff {X : Type*} [Preorder X] {F : X × X × X × X → X} :
    IsQuartetMixedMonotone F ↔
      (∀ y z w ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
        (∀ x z w ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
        (∀ x y w ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
        (∀ x y z ⦃w₁ w₂ : X⦄, w₁ ≤ w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁)) :=
  Iff.rfl

/-- Combined order comparison for a quartet mixed monotone mapping: if `x₁ ≤ x₂`, `y₂ ≤ y₁`,
`z₁ ≤ z₂`, and `w₂ ≤ w₁`, then `F (x₁, y₁, z₁, w₁) ≤ F (x₂, y₂, z₂, w₂)`. -/
theorem IsQuartetMixedMonotone.apply_le_apply {X : Type*} [Preorder X]
    {F : X × X × X × X → X} (hF : IsQuartetMixedMonotone F) {x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : X}
    (hx : x₁ ≤ x₂) (hy : y₂ ≤ y₁) (hz : z₁ ≤ z₂) (hw : w₂ ≤ w₁) :
    F (x₁, y₁, z₁, w₁) ≤ F (x₂, y₂, z₂, w₂) :=
  ((hF.1 y₁ z₁ w₁ hx).trans (hF.2.1 x₂ z₁ w₁ hy)).trans
    ((hF.2.2.1 x₂ y₂ w₁ hz).trans (hF.2.2.2 x₂ y₂ z₂ hw))

/-- An element `(x, y, z, w) ∈ X × X × X × X` is a quartet fixed point of `F` if
`F (x, y, z, w) = x`, `F (x, w, z, y) = y`, `F (z, y, x, w) = z`, and `F (z, w, x, y) = w`. -/
def IsQuartetFixedPoint {X : Type*} (F : X × X × X × X → X) (p : X × X × X × X) : Prop :=
  F (p.1, p.2.1, p.2.2.1, p.2.2.2) = p.1 ∧
    F (p.1, p.2.2.2, p.2.2.1, p.2.1) = p.2.1 ∧
    F (p.2.2.1, p.2.1, p.1, p.2.2.2) = p.2.2.1 ∧
    F (p.2.2.1, p.2.2.2, p.1, p.2.1) = p.2.2.2

/-- Definitional unfolding of `IsQuartetFixedPoint`. -/
theorem isQuartetFixedPoint_def {X : Type*} (F : X × X × X × X → X) (p : X × X × X × X) :
    IsQuartetFixedPoint F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = p.1 ∧
        F (p.1, p.2.2.2, p.2.2.1, p.2.1) = p.2.1 ∧
        F (p.2.2.1, p.2.1, p.1, p.2.2.2) = p.2.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = p.2.2.2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuartetFixedPoint`. -/
@[simp, grind =]
theorem isQuartetFixedPoint_iff {X : Type*} {F : X × X × X × X → X} {p : X × X × X × X} :
    IsQuartetFixedPoint F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = p.1 ∧
        F (p.1, p.2.2.2, p.2.2.1, p.2.1) = p.2.1 ∧
        F (p.2.2.1, p.2.1, p.1, p.2.2.2) = p.2.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = p.2.2.2 :=
  Iff.rfl

/-- A mapping `F : X × X × X × X → X` has the mixed `g`-monotone property for `g : X → X` on a
preordered set `(X, ≤)` if `F (x, y, z, w)` is `g`-nondecreasing in `x` and `z`, and
`g`-nonincreasing in `y` and `w`. -/
def IsQuartetMixedGMonotone {X : Type*} [Preorder X] (g : X → X)
    (F : X × X × X × X → X) : Prop :=
  (∀ y z w ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
    (∀ x z w ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
    (∀ x y w ⦃z₁ z₂ : X⦄, g z₁ ≤ g z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
    (∀ x y z ⦃w₁ w₂ : X⦄, g w₁ ≤ g w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁))

/-- Definitional unfolding of `IsQuartetMixedGMonotone`. -/
theorem isQuartetMixedGMonotone_def {X : Type*} [Preorder X] (g : X → X)
    (F : X × X × X × X → X) :
    IsQuartetMixedGMonotone g F ↔
      (∀ y z w ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
        (∀ x z w ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
        (∀ x y w ⦃z₁ z₂ : X⦄, g z₁ ≤ g z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
        (∀ x y z ⦃w₁ w₂ : X⦄, g w₁ ≤ g w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁)) :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuartetMixedGMonotone`. -/
@[simp, grind =]
theorem isQuartetMixedGMonotone_iff {X : Type*} [Preorder X] {g : X → X}
    {F : X × X × X × X → X} :
    IsQuartetMixedGMonotone g F ↔
      (∀ y z w ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y, z, w) ≤ F (x₂, y, z, w)) ∧
        (∀ x z w ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂, z, w) ≤ F (x, y₁, z, w)) ∧
        (∀ x y w ⦃z₁ z₂ : X⦄, g z₁ ≤ g z₂ → F (x, y, z₁, w) ≤ F (x, y, z₂, w)) ∧
        (∀ x y z ⦃w₁ w₂ : X⦄, g w₁ ≤ g w₂ → F (x, y, z, w₂) ≤ F (x, y, z, w₁)) :=
  Iff.rfl

/-- Combined order comparison for a mixed `g`-monotone mapping: if `g x₁ ≤ g x₂`, `g y₂ ≤ g y₁`,
`g z₁ ≤ g z₂`, and `g w₂ ≤ g w₁`, then `F (x₁, y₁, z₁, w₁) ≤ F (x₂, y₂, z₂, w₂)`. -/
theorem IsQuartetMixedGMonotone.apply_le_apply {X : Type*} [Preorder X] {g : X → X}
    {F : X × X × X × X → X} (hF : IsQuartetMixedGMonotone g F) {x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : X}
    (hx : g x₁ ≤ g x₂) (hy : g y₂ ≤ g y₁) (hz : g z₁ ≤ g z₂) (hw : g w₂ ≤ g w₁) :
    F (x₁, y₁, z₁, w₁) ≤ F (x₂, y₂, z₂, w₂) :=
  ((hF.1 y₁ z₁ w₁ hx).trans (hF.2.1 x₂ z₁ w₁ hy)).trans
    ((hF.2.2.1 x₂ y₂ w₁ hz).trans (hF.2.2.2 x₂ y₂ z₂ hw))

/-- When `g = id`, the mixed `g`-monotone property coincides with the quartet mixed monotone
property. -/
theorem isQuartetMixedGMonotone_id_iff {X : Type*} [Preorder X] {F : X × X × X × X → X} :
    IsQuartetMixedGMonotone id F ↔ IsQuartetMixedMonotone F :=
  Iff.rfl

/-- An element `(x, y, z, w) ∈ X × X × X × X` is a 2-by-2 swap quartet coincidence point of `F` and
`g` if `F (x, y, z, w) = g x`, `F (x, w, z, y) = g y`, `F (z, y, x, w) = g z`, and
`F (z, w, x, y) = g w`. -/
def IsQuartetCoincidencePoint {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (p : X × X × X × X) : Prop :=
  F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
    F (p.1, p.2.2.2, p.2.2.1, p.2.1) = g p.2.1 ∧
    F (p.2.2.1, p.2.1, p.1, p.2.2.2) = g p.2.2.1 ∧
    F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.2

/-- Definitional unfolding of `IsQuartetCoincidencePoint`. -/
theorem isQuartetCoincidencePoint_def {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (p : X × X × X × X) :
    IsQuartetCoincidencePoint g F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
        F (p.1, p.2.2.2, p.2.2.1, p.2.1) = g p.2.1 ∧
        F (p.2.2.1, p.2.1, p.1, p.2.2.2) = g p.2.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuartetCoincidencePoint`. -/
@[simp, grind =]
theorem isQuartetCoincidencePoint_iff {X : Type*} {g : X → X} {F : X × X × X × X → X}
    {p : X × X × X × X} :
    IsQuartetCoincidencePoint g F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
        F (p.1, p.2.2.2, p.2.2.1, p.2.1) = g p.2.1 ∧
        F (p.2.2.1, p.2.1, p.1, p.2.2.2) = g p.2.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.2 :=
  Iff.rfl

/-- When `g = id`, `IsQuartetCoincidencePoint id F p` reduces to `IsQuartetFixedPoint F p`. -/
theorem isQuartetCoincidencePoint_id_iff {X : Type*} {F : X × X × X × X → X}
    {p : X × X × X × X} :
    IsQuartetCoincidencePoint id F p ↔ IsQuartetFixedPoint F p :=
  Iff.rfl

/-- An element `(x, y, z, w) ∈ X × X × X × X` is a cyclic quartet coincidence point of `F` and `g`
if `F (x, y, z, w) = g x`, `F (y, z, w, x) = g y`, `F (z, w, x, y) = g z`, and
`F (w, x, y, z) = g w`. -/
def IsCyclicQuartetCoincidencePoint {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (p : X × X × X × X) : Prop :=
  F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
    F (p.2.1, p.2.2.1, p.2.2.2, p.1) = g p.2.1 ∧
    F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.1 ∧
    F (p.2.2.2, p.1, p.2.1, p.2.2.1) = g p.2.2.2

/-- Definitional unfolding of `IsCyclicQuartetCoincidencePoint`. -/
theorem isCyclicQuartetCoincidencePoint_def {X : Type*} (g : X → X) (F : X × X × X × X → X)
    (p : X × X × X × X) :
    IsCyclicQuartetCoincidencePoint g F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
        F (p.2.1, p.2.2.1, p.2.2.2, p.1) = g p.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.1 ∧
        F (p.2.2.2, p.1, p.2.1, p.2.2.1) = g p.2.2.2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsCyclicQuartetCoincidencePoint`. -/
@[simp, grind =]
theorem isCyclicQuartetCoincidencePoint_iff {X : Type*} {g : X → X} {F : X × X × X × X → X}
    {p : X × X × X × X} :
    IsCyclicQuartetCoincidencePoint g F p ↔
      F (p.1, p.2.1, p.2.2.1, p.2.2.2) = g p.1 ∧
        F (p.2.1, p.2.2.1, p.2.2.2, p.1) = g p.2.1 ∧
        F (p.2.2.1, p.2.2.2, p.1, p.2.1) = g p.2.2.1 ∧
        F (p.2.2.2, p.1, p.2.1, p.2.2.1) = g p.2.2.2 :=
  Iff.rfl

/-- The 2-by-2 swap coincidence definition `IsQuartetCoincidencePoint` and the cyclic-shift
definition `IsCyclicQuartetCoincidencePoint` differ even for `g = id` on `ℝ`. -/
theorem exists_isQuartetCoincidencePoint_ne_isCyclicQuartetCoincidencePoint :
    ∃ (F : ℝ × ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ × ℝ),
      IsQuartetCoincidencePoint id F p ∧ ¬ IsCyclicQuartetCoincidencePoint id F p := by
  refine ⟨fun q ↦ q.1 + 2 * (3 - q.2.2.2), (0, 2, 1, 3), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · intro h
    have h3 : (1 : ℝ) + 2 * (3 - 2) = 1 := h.2.2.1
    norm_num at h3

/-- Two mappings `g : X → X` and `F : X × X × X × X → X` commute if
`g (F (x, y, z, w)) = F (g x, g y, g z, g w)` for all `x, y, z, w ∈ X`. -/
def QuartetCommutes {X : Type*} (g : X → X) (F : X × X × X × X → X) : Prop :=
  ∀ x y z w : X, g (F (x, y, z, w)) = F (g x, g y, g z, g w)

/-- Definitional unfolding of `QuartetCommutes`. -/
theorem quartetCommutes_def {X : Type*} (g : X → X) (F : X × X × X × X → X) :
    QuartetCommutes g F ↔ ∀ x y z w : X, g (F (x, y, z, w)) = F (g x, g y, g z, g w) :=
  Iff.rfl

/-- Unfolding equivalence for `QuartetCommutes`. -/
@[simp, grind =]
theorem quartetCommutes_iff {X : Type*} {g : X → X} {F : X × X × X × X → X} :
    QuartetCommutes g F ↔ ∀ x y z w : X, g (F (x, y, z, w)) = F (g x, g y, g z, g w) :=
  Iff.rfl

end QuartetDefinitions

section QuartetProductMetric

/-- The sum product metric `ρ ((x, y, z, w), (u, v, r, t)) = d x u + d y v + d z r + d w t`
on `X × X × X × X`. -/
noncomputable def quartetSumDist {X : Type*} [PseudoMetricSpace X]
    (p q : X × X × X × X) : ℝ :=
  dist p.1 q.1 + dist p.2.1 q.2.1 + dist p.2.2.1 q.2.2.1 + dist p.2.2.2 q.2.2.2

/-- Definitional unfolding of `quartetSumDist`. -/
theorem quartetSumDist_def {X : Type*} [PseudoMetricSpace X] (p q : X × X × X × X) :
    quartetSumDist p q =
      dist p.1 q.1 + dist p.2.1 q.2.1 + dist p.2.2.1 q.2.2.1 + dist p.2.2.2 q.2.2.2 :=
  rfl

/-- Evaluation formula for `quartetSumDist`. -/
@[simp, grind =]
theorem quartetSumDist_apply {X : Type*} [PseudoMetricSpace X] (p q : X × X × X × X) :
    quartetSumDist p q =
      dist p.1 q.1 + dist p.2.1 q.2.1 + dist p.2.2.1 q.2.2.1 + dist p.2.2.2 q.2.2.2 :=
  rfl

/-- `quartetSumDist p p = 0`. -/
theorem quartetSumDist_self {X : Type*} [PseudoMetricSpace X] (p : X × X × X × X) :
    quartetSumDist p p = 0 := by
  simp

/-- Nonnegativity of `quartetSumDist`. -/
theorem quartetSumDist_nonneg {X : Type*} [PseudoMetricSpace X] (p q : X × X × X × X) :
    0 ≤ quartetSumDist p q := by
  rw [quartetSumDist_apply]
  positivity

/-- Symmetry of `quartetSumDist`. -/
theorem quartetSumDist_comm {X : Type*} [PseudoMetricSpace X] (p q : X × X × X × X) :
    quartetSumDist p q = quartetSumDist q p := by
  simp [dist_comm]

/-- Triangle inequality for `quartetSumDist`. -/
theorem quartetSumDist_triangle {X : Type*} [PseudoMetricSpace X] (p q r : X × X × X × X) :
    quartetSumDist p r ≤ quartetSumDist p q + quartetSumDist q r := by
  rw [quartetSumDist_apply, quartetSumDist_apply, quartetSumDist_apply]
  linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2.1 q.2.1 r.2.1,
    dist_triangle p.2.2.1 q.2.2.1 r.2.2.1, dist_triangle p.2.2.2 q.2.2.2 r.2.2.2]

/-- Identity of indiscernibles for `quartetSumDist` on a metric space. -/
theorem quartetSumDist_eq_zero_iff {X : Type*} [MetricSpace X] {p q : X × X × X × X} :
    quartetSumDist p q = 0 ↔ p = q := by
  rw [quartetSumDist_apply]
  constructor
  · intro h
    have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
    have hd2 : 0 ≤ dist p.2.1 q.2.1 := dist_nonneg
    have hd3 : 0 ≤ dist p.2.2.1 q.2.2.1 := dist_nonneg
    have hd4 : 0 ≤ dist p.2.2.2 q.2.2.2 := dist_nonneg
    have h1 : dist p.1 q.1 = 0 := by linarith
    have h2 : dist p.2.1 q.2.1 = 0 := by linarith
    have h3 : dist p.2.2.1 q.2.2.1 = 0 := by linarith
    have h4 : dist p.2.2.2 q.2.2.2 = 0 := by linarith
    exact Prod.ext (dist_eq_zero.mp h1)
      (Prod.ext (dist_eq_zero.mp h2) (Prod.ext (dist_eq_zero.mp h3) (dist_eq_zero.mp h4)))
  · rintro rfl
    simp

/-- Upper comparison between `quartetSumDist` and the supremum product metric `dist` on
`X × X × X × X`. -/
theorem quartetSumDist_le_four_mul_dist {X : Type*} [PseudoMetricSpace X]
    (p q : X × X × X × X) :
    quartetSumDist p q ≤ 4 * dist p q := by
  rw [quartetSumDist_apply, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  have h1 : dist p.1 q.1 ≤ max (dist p.1 q.1)
      (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    le_max_left _ _
  have h234 : max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2)) ≤
      max (dist p.1 q.1)
        (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    le_max_right _ _
  have h2 : dist p.2.1 q.2.1 ≤ max (dist p.1 q.1)
      (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    (le_max_left _ _).trans h234
  have h34 : max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2) ≤
      max (dist p.1 q.1)
        (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    (le_max_right _ _).trans h234
  have h3 : dist p.2.2.1 q.2.2.1 ≤ max (dist p.1 q.1)
      (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    (le_max_left _ _).trans h34
  have h4 : dist p.2.2.2 q.2.2.2 ≤ max (dist p.1 q.1)
      (max (dist p.2.1 q.2.1) (max (dist p.2.2.1 q.2.2.1) (dist p.2.2.2 q.2.2.2))) :=
    (le_max_right _ _).trans h34
  linarith

/-- Lower comparison between `dist` and `quartetSumDist` on `X × X × X × X`. -/
theorem dist_le_quartetSumDist {X : Type*} [PseudoMetricSpace X] (p q : X × X × X × X) :
    dist p q ≤ quartetSumDist p q := by
  rw [quartetSumDist_apply, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
  have hd2 : 0 ≤ dist p.2.1 q.2.1 := dist_nonneg
  have hd3 : 0 ≤ dist p.2.2.1 q.2.2.1 := dist_nonneg
  have hd4 : 0 ≤ dist p.2.2.2 q.2.2.2 := dist_nonneg
  refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

/-- Equivalence between `CauchySeq` in the product metric on `X × X × X × X` and the
`quartetSumDist` Cauchy criterion. -/
theorem cauchySeq_iff_quartetSumDist {X : Type*} [PseudoMetricSpace X]
    {Z : ℕ → X × X × X × X} :
    CauchySeq Z ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, quartetSumDist (Z m) (Z n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h (ε / 4) (by linarith) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    linarith [quartetSumDist_le_four_mul_dist (Z m) (Z n)]
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ (dist_le_quartetSumDist (Z m) (Z n)).trans_lt (hN m hm n hn)⟩

/-- Equivalence between convergence in `X × X × X × X` and `quartetSumDist (Z n) p → 0`. -/
theorem tendsto_iff_quartetSumDist_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    {Z : ℕ → X × X × X × X} {p : X × X × X × X} :
    Tendsto Z atTop (𝓝 p) ↔ Tendsto (fun n ↦ quartetSumDist (Z n) p) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  constructor
  · intro h
    refine squeeze_zero (fun n ↦ quartetSumDist_nonneg (Z n) p)
      (fun n ↦ quartetSumDist_le_four_mul_dist (Z n) p) ?_
    simpa using h.const_mul 4
  · intro h
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_le_quartetSumDist (Z n) p) h

end QuartetProductMetric

section QuartetPhi

/-- Control-function class `Φ`: functions `φ : ℝ → ℝ` mapping `[0, ∞)` into `[0, ∞)`, continuous on
`[0, ∞)`, and satisfying `φ t < t` for every `t > 0`. -/
def IsQuartetPhi (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, φ t < t

/-- Definitional unfolding of `IsQuartetPhi`. -/
theorem isQuartetPhi_def (φ : ℝ → ℝ) :
    IsQuartetPhi φ ↔ MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, φ t < t :=
  Iff.rfl

/-- Unfolding equivalence for `IsQuartetPhi`. -/
@[simp, grind =]
theorem isQuartetPhi_iff {φ : ℝ → ℝ} :
    IsQuartetPhi φ ↔ MapsTo φ (Ici 0) (Ici 0) ∧ ContinuousOn φ (Ici 0) ∧ ∀ t > 0, φ t < t :=
  Iff.rfl

/-- Every `φ` in class `Φ` satisfies `φ 0 = 0`, proved by right continuity at `0` and
`0 ≤ φ t < t` for `t > 0`. -/
theorem IsQuartetPhi.map_zero {φ : ℝ → ℝ} (hφ : IsQuartetPhi φ) : φ 0 = 0 := by
  have hnonneg : 0 ≤ φ 0 := hφ.1 (mem_Ici.mpr le_rfl)
  have hcont : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) :=
    (hφ.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have hle : φ 0 ≤ 0 := by
    refine le_of_tendsto_of_tendsto hcont hid ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hφ.2.2 t ht).le
  exact le_antisymm hle hnonneg

/-- For every `t ≥ 0` and `φ ∈ Φ`, we have `φ t ≤ t`. -/
theorem IsQuartetPhi.map_le_self {φ : ℝ → ℝ} (hφ : IsQuartetPhi φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hφ.map_zero]
  · exact (hφ.2.2 t ht_pos).le

/-- Every `φ ∈ Φ` satisfies the right-limit inequality `lim_{r → t+} φ(r) = φ(t) < t` for `t > 0`.
-/
theorem IsQuartetPhi.tendsto_nhdsWithin_Ioi {φ : ℝ → ℝ} (hφ : IsQuartetPhi φ) {t : ℝ}
    (ht : 0 < t) : Tendsto φ (𝓝[>] t) (𝓝 (φ t)) ∧ φ t < t :=
  ⟨(hφ.2.1 t (mem_Ici.mpr ht.le)).mono_left
    (nhdsWithin_mono t fun _ hr ↦ mem_Ici.mpr (ht.trans hr).le), hφ.2.2 t ht⟩

/-- Linear scaling `t ↦ c * t` with `0 ≤ c < 1` belongs to `Φ`. -/
theorem isQuartetPhi_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsQuartetPhi (fun t ↦ c * t) := by
  refine ⟨fun t ht ↦ mem_Ici.mpr (mul_nonneg hc0 (mem_Ici.mp ht)), ?_, fun t ht ↦ ?_⟩
  · exact (continuousOn_id.const_mul c)
  · nlinarith

/-- Rational comparison function `t ↦ t / (t + 1)` belongs to `Φ`. -/
theorem isQuartetPhi_ratComparison : IsQuartetPhi (fun t : ℝ ↦ t / (t + 1)) := by
  refine ⟨fun t ht ↦ mem_Ici.mpr ?_, ?_, fun t ht ↦ ?_⟩
  · have ht0 : 0 ≤ t := mem_Ici.mp ht
    exact div_nonneg ht0 (by linarith)
  · refine continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

/-- The identity map is not in `Φ`. -/
theorem not_isQuartetPhi_id : ¬ IsQuartetPhi (fun t : ℝ ↦ t) := by
  intro h
  have h1 := h.2.2 1 zero_lt_one
  linarith

/-- The constant map `1` is not in `Φ`. -/
theorem not_isQuartetPhi_const_one : ¬ IsQuartetPhi (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  have h1 := h.2.2 1 zero_lt_one
  linarith

end QuartetPhi

end Papers.arxiv_1106_5472
