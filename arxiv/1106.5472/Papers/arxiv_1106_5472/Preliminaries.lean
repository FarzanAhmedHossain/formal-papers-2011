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

public import PaperLib.Topology.FixedPoint.CoupledFixedPoint.Existence
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 1 Preliminaries: Coupled and Tripled Fixed Point Results

Formalization of Section 1 ("Introduction and Preliminaries") of Erdal Karapinar,
*Quartet fixed point theorems for nonlinear contractions in partially ordered metric spaces*
(`arXiv:1106.5472v1`), under standard Lean axioms, reusing `CoupledMixedMonotone` from
`PaperLib.Topology.FixedPoint.CoupledFixedPoint`.

## Main declarations

- `Papers.«arxiv-1106.5472».coupledSumDist`, `coupledSumDist_def`, `coupledSumDist_apply`,
  `coupledSumDist_eq_two_mul_coupledAvgDist`, `coupledSumDist_self`, `coupledSumDist_nonneg`,
  `coupledSumDist_comm`, `coupledSumDist_triangle`, `coupledSumDist_eq_zero_iff`: sum product
  metric on `X × X`.
- `Papers.«arxiv-1106.5472».bhaskarLakshmikantham_thm1`,
  `Papers.«arxiv-1106.5472».bhaskarLakshmikantham_thm2`: Bhaskar–Lakshmikantham coupled fixed point
  theorems (continuous and order-regular cases).
- `Papers.«arxiv-1106.5472».IsCoupledMixedGMonotone`,
  `Papers.«arxiv-1106.5472».isCoupledMixedGMonotone_id_iff`,
  `Papers.«arxiv-1106.5472».IsCoupledCoincidencePoint`,
  `Papers.«arxiv-1106.5472».isCoupledCoincidencePoint_id_iff`,
  `Papers.«arxiv-1106.5472».CoupledCommutes`: coupled `g`-mixed monotonicity, coincidence points,
  and commutativity.
- `Papers.«arxiv-1106.5472».lakshmikanthamCiric_thm3_continuous`,
  `Papers.«arxiv-1106.5472».lakshmikanthamCiric_thm3_orderRegular`: Lakshmikantham–Ćirić coupled
  coincidence point theorems.
- `Papers.«arxiv-1106.5472».IsTripledLe`, `Papers.«arxiv-1106.5472».IsTripledMixedMonotone`,
  `Papers.«arxiv-1106.5472».berindeBorcut_thm4`: Berinde–Borcut tripled product order, tripled
  mixed monotone property, and tripled fixed point theorem.

## Source correspondence

- `main.tex`, Section 1 (lines 73–265):
  - Sum product distance (`\rho`, lines 85–86): `coupledSumDist`, `coupledSumDist_self`,
    `coupledSumDist_nonneg`, `coupledSumDist_comm`, `coupledSumDist_triangle`,
    `coupledSumDist_eq_zero_iff`
  - Definition 1: `CoupledMixedMonotone.IsMixedMonotone`
  - Definition 2: `CoupledMixedMonotone.IsCoupledFixedPoint`
  - Coupled partial order Eq. (1.1): `CoupledMixedMonotone.IsCoupledLe`
  - Theorem 3: `bhaskarLakshmikantham_thm1`
  - Theorem 4: `bhaskarLakshmikantham_thm2`
  - Definition 5 and `g = id` reduction (line 173):
    `IsCoupledMixedGMonotone`, `isCoupledMixedGMonotone_id_iff`
  - Definition 6: `IsCoupledCoincidencePoint`, `isCoupledCoincidencePoint_id_iff`
  - Definition 7: `CoupledCommutes`
  - Theorem 8: `lakshmikanthamCiric_thm3_continuous` (branch (a)),
    `lakshmikanthamCiric_thm3_orderRegular` (branch (b))
  - Tripled partial order on `X^3` (lines 217–219): `IsTripledLe`
  - Definition 9: `IsTripledMixedMonotone`
  - Theorem 10: `berindeBorcut_thm4`

## Formalization notes

- In `lakshmikanthamCiric_thm3_orderRegular` (the order-regular branch of Theorem 8 in
  `arXiv:1106.5472v1`), the hypotheses `Monotone g` and `F (y₀, x₀) ≤ g y₀` (printed as
  `g(y_0) ≤ F(y_0, x_0)` on line 207) are made explicit as in Lakshmikantham–Ćirić; necessity of
  both hypotheses is demonstrated by counterexamples in `Counterexamples.lean` and
  `ContractionSwapCounterexamples.lean`.
-/

@[expose] public section

open Filter Topology PaperLib

namespace Papers.arxiv_1106_5472

section CoupledMetricAndBhaskarLakshmikantham

/-- The sum product metric `ρ ((x₁, y₁), (x₂, y₂)) = dist x₁ x₂ + dist y₁ y₂` on `X × X`. -/
noncomputable def coupledSumDist {X : Type*} [PseudoMetricSpace X] (p q : X × X) : ℝ :=
  dist p.1 q.1 + dist p.2 q.2

/-- Definitional unfolding of `coupledSumDist`. -/
theorem coupledSumDist_def {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledSumDist p q = dist p.1 q.1 + dist p.2 q.2 :=
  rfl

/-- Evaluation formula for `coupledSumDist`. -/
@[simp, grind =]
theorem coupledSumDist_apply {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledSumDist p q = dist p.1 q.1 + dist p.2 q.2 :=
  rfl

/-- Relating `coupledSumDist` to `CoupledMixedMonotone.coupledAvgDist`:
`coupledSumDist p q = 2 * coupledAvgDist p q`. -/
theorem coupledSumDist_eq_two_mul_coupledAvgDist {X : Type*} [PseudoMetricSpace X]
    (p q : X × X) :
    coupledSumDist p q = 2 * CoupledMixedMonotone.coupledAvgDist p q := by
  rw [coupledSumDist_apply, CoupledMixedMonotone.coupledAvgDist_apply]
  ring

/-- `coupledSumDist p p = 0`. -/
theorem coupledSumDist_self {X : Type*} [PseudoMetricSpace X] (p : X × X) :
    coupledSumDist p p = 0 := by
  simp

/-- Nonnegativity of `coupledSumDist`. -/
theorem coupledSumDist_nonneg {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    0 ≤ coupledSumDist p q := by
  rw [coupledSumDist_apply]
  positivity

/-- Symmetry of `coupledSumDist`. -/
theorem coupledSumDist_comm {X : Type*} [PseudoMetricSpace X] (p q : X × X) :
    coupledSumDist p q = coupledSumDist q p := by
  simp [dist_comm]

/-- Triangle inequality for `coupledSumDist`. -/
theorem coupledSumDist_triangle {X : Type*} [PseudoMetricSpace X] (p q r : X × X) :
    coupledSumDist p r ≤ coupledSumDist p q + coupledSumDist q r := by
  rw [coupledSumDist_apply, coupledSumDist_apply, coupledSumDist_apply]
  linarith [dist_triangle p.1 q.1 r.1, dist_triangle p.2 q.2 r.2]

/-- Identity of indiscernibles for `coupledSumDist` on a metric space. -/
theorem coupledSumDist_eq_zero_iff {X : Type*} [MetricSpace X] {p q : X × X} :
    coupledSumDist p q = 0 ↔ p = q := by
  rw [coupledSumDist_apply]
  constructor
  · intro h
    have hd1 : 0 ≤ dist p.1 q.1 := dist_nonneg
    have hd2 : 0 ≤ dist p.2 q.2 := dist_nonneg
    have h1 : dist p.1 q.1 = 0 := by linarith
    have h2 : dist p.2 q.2 = 0 := by linarith
    exact Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)
  · rintro rfl
    simp

/-- **Bhaskar–Lakshmikantham Coupled Fixed Point Theorem (Continuous Case)**: if `(X, d, ≤)` is a
complete partially ordered metric space and `F : X × X → X` is continuous, mixed monotone, satisfies
`dist (F (x, y)) (F (u, v)) ≤ (k / 2) * (dist x u + dist y v)` with `0 ≤ k < 1` whenever `u ≤ x`
and `y ≤ v`, and admits `x₀, y₀` with `x₀ ≤ F (x₀, y₀)` and `F (y₀, x₀) ≤ y₀`, then `F` admits
`x, y ∈ X` such that `x = F (x, y)` and `y = F (y, x)`. -/
theorem bhaskarLakshmikantham_thm1 {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    {F : X × X → X} (hcont : Continuous F) (hmono : CoupledMixedMonotone.IsMixedMonotone F)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
      dist (F (x, y)) (F (u, v)) ≤ k / 2 * (dist x u + dist y v))
    (hseed : ∃ x₀ y₀ : X, x₀ ≤ F (x₀, y₀) ∧ F (y₀, x₀) ≤ y₀) :
    ∃ x y : X, x = F (x, y) ∧ y = F (y, x) := by
  rcases hseed with ⟨x₀, y₀, hx₀, hy₀⟩
  have hz₀ : CoupledMixedMonotone.IsCoupledSeeded F (x₀, y₀) := Or.inl ⟨hx₀, hy₀⟩
  rcases CoupledMixedMonotone.bhaskarLakshmikantham_exists_coupledFixedPoint hcont hmono hk0 hk1
      hcontr hz₀ with ⟨⟨x, y⟩, hfp, _⟩
  exact ⟨x, y, hfp.1.symm, hfp.2.symm⟩

/-- **Bhaskar–Lakshmikantham Coupled Fixed Point Theorem (Order-Regular Case)**: if `(X, d, ≤)` is
a complete partially ordered metric space satisfying `CoupledMixedMonotone.IsCoupledOrderRegular X`,
and `F : X × X → X` is mixed monotone, satisfies
`dist (F (x, y)) (F (u, v)) ≤ (k / 2) * (dist x u + dist y v)` with `0 ≤ k < 1` whenever `u ≤ x`
and `y ≤ v`, and admits `x₀, y₀` with `x₀ ≤ F (x₀, y₀)` and `F (y₀, x₀) ≤ y₀`, then `F` admits
`x, y ∈ X` such that `x = F (x, y)` and `y = F (y, x)`. -/
theorem bhaskarLakshmikantham_thm2 {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    {F : X × X → X} (hmono : CoupledMixedMonotone.IsMixedMonotone F)
    (hreg : CoupledMixedMonotone.IsCoupledOrderRegular X)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ ⦃x y u v : X⦄, u ≤ x → y ≤ v →
      dist (F (x, y)) (F (u, v)) ≤ k / 2 * (dist x u + dist y v))
    (hseed : ∃ x₀ y₀ : X, x₀ ≤ F (x₀, y₀) ∧ F (y₀, x₀) ≤ y₀) :
    ∃ x y : X, x = F (x, y) ∧ y = F (y, x) := by
  rcases hseed with ⟨x₀, y₀, hx₀, hy₀⟩
  have hz₀ : CoupledMixedMonotone.IsCoupledSeeded F (x₀, y₀) := Or.inl ⟨hx₀, hy₀⟩
  have hbh : CoupledMixedMonotone.IsBhaskarContraction k F := hcontr
  rcases CoupledMixedMonotone.exists_coupledFixedPoint_of_orderRegular hreg hmono hk0 hk1
      hbh.isSymmetricCoupledContraction hz₀ with ⟨⟨x, y⟩, hfp, _⟩
  exact ⟨x, y, hfp.1.symm, hfp.2.symm⟩

end CoupledMetricAndBhaskarLakshmikantham

section LakshmikanthamCiric

/-- A mapping `F : X × X → X` has the mixed `g`-monotone property for `g : X → X` on a preordered
set `(X, ≤)` if `F (x, y)` is `g`-nondecreasing in `x` and `g`-nonincreasing in `y`. -/
def IsCoupledMixedGMonotone {X : Type*} [Preorder X] (g : X → X) (F : X × X → X) : Prop :=
  (∀ y ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y) ≤ F (x₂, y)) ∧
    (∀ x ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂) ≤ F (x, y₁))

/-- Definitional unfolding of `IsCoupledMixedGMonotone`. -/
theorem isCoupledMixedGMonotone_def {X : Type*} [Preorder X] (g : X → X) (F : X × X → X) :
    IsCoupledMixedGMonotone g F ↔
      (∀ y ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y) ≤ F (x₂, y)) ∧
        (∀ x ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂) ≤ F (x, y₁)) :=
  Iff.rfl

/-- Unfolding equivalence for `IsCoupledMixedGMonotone`. -/
@[simp, grind =]
theorem isCoupledMixedGMonotone_iff {X : Type*} [Preorder X] {g : X → X} {F : X × X → X} :
    IsCoupledMixedGMonotone g F ↔
      (∀ y ⦃x₁ x₂ : X⦄, g x₁ ≤ g x₂ → F (x₁, y) ≤ F (x₂, y)) ∧
        (∀ x ⦃y₁ y₂ : X⦄, g y₁ ≤ g y₂ → F (x, y₂) ≤ F (x, y₁)) :=
  Iff.rfl

/-- When `g = id`, `IsCoupledMixedGMonotone id F` reduces to
`CoupledMixedMonotone.IsMixedMonotone F`. -/
theorem isCoupledMixedGMonotone_id_iff {X : Type*} [Preorder X] {F : X × X → X} :
    IsCoupledMixedGMonotone id F ↔ CoupledMixedMonotone.IsMixedMonotone F :=
  Iff.rfl

private theorem isCoupledMixedGMonotone_apply_le {X : Type*} [Preorder X] {g : X → X}
    {F : X × X → X} (hF : IsCoupledMixedGMonotone g F) {a b : X × X}
    (h1 : g a.1 ≤ g b.1) (h2 : g b.2 ≤ g a.2) : F a ≤ F b :=
  (hF.2 a.1 h2).trans (hF.1 b.2 h1)

/-- An element `(x, y) ∈ X × X` is a coupled coincidence point of `F : X × X → X` and `g : X → X`
if `F (x, y) = g x` and `F (y, x) = g y`. -/
def IsCoupledCoincidencePoint {X : Type*} (g : X → X) (F : X × X → X) (p : X × X) : Prop :=
  F p = g p.1 ∧ F p.swap = g p.2

/-- Definitional unfolding of `IsCoupledCoincidencePoint`. -/
theorem isCoupledCoincidencePoint_def {X : Type*} (g : X → X) (F : X × X → X) (p : X × X) :
    IsCoupledCoincidencePoint g F p ↔ F p = g p.1 ∧ F p.swap = g p.2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsCoupledCoincidencePoint`. -/
@[simp, grind =]
theorem isCoupledCoincidencePoint_iff {X : Type*} {g : X → X} {F : X × X → X} {p : X × X} :
    IsCoupledCoincidencePoint g F p ↔ F p = g p.1 ∧ F p.swap = g p.2 :=
  Iff.rfl

/-- When `g = id`, `IsCoupledCoincidencePoint id F p` reduces to
`CoupledMixedMonotone.IsCoupledFixedPoint F p`. -/
theorem isCoupledCoincidencePoint_id_iff {X : Type*} {F : X × X → X} {p : X × X} :
    IsCoupledCoincidencePoint id F p ↔ CoupledMixedMonotone.IsCoupledFixedPoint F p :=
  Iff.rfl

/-- Two mappings `g : X → X` and `F : X × X → X` commute if `g (F (x, y)) = F (g x, g y)` for all
`x, y ∈ X`. -/
def CoupledCommutes {X : Type*} (g : X → X) (F : X × X → X) : Prop :=
  ∀ x y : X, g (F (x, y)) = F (g x, g y)

/-- Definitional unfolding of `CoupledCommutes`. -/
theorem coupledCommutes_def {X : Type*} (g : X → X) (F : X × X → X) :
    CoupledCommutes g F ↔ ∀ x y : X, g (F (x, y)) = F (g x, g y) :=
  Iff.rfl

/-- Unfolding equivalence for `CoupledCommutes`. -/
@[simp, grind =]
theorem coupledCommutes_iff {X : Type*} {g : X → X} {F : X × X → X} :
    CoupledCommutes g F ↔ ∀ x y : X, g (F (x, y)) = F (g x, g y) :=
  Iff.rfl

private noncomputable def gLiftStep {X : Type*} (g : X → X) (F : X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X) : X × X :=
  ((hrange ⟨p, rfl⟩).choose, (hrange ⟨p.swap, rfl⟩).choose)

private theorem gLiftStep_fst {X : Type*} (g : X → X) (F : X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X) :
    g (gLiftStep g F hrange p).1 = F p :=
  (hrange ⟨p, rfl⟩).choose_spec

private theorem gLiftStep_snd {X : Type*} (g : X → X) (F : X × X → X)
    (hrange : Set.range F ⊆ Set.range g) (p : X × X) :
    g (gLiftStep g F hrange p).2 = F p.swap :=
  (hrange ⟨p.swap, rfl⟩).choose_spec

private theorem gLiftStep_preserves_isCoupledLe {X : Type*} [Preorder X] {g : X → X}
    {F : X × X → X} (hrange : Set.range F ⊆ Set.range g) (hmono : IsCoupledMixedGMonotone g F)
    {a b : X × X}
    (hab : CoupledMixedMonotone.IsCoupledLe (g a.1, g a.2) (g b.1, g b.2)) :
    CoupledMixedMonotone.IsCoupledLe
      (g (gLiftStep g F hrange a).1, g (gLiftStep g F hrange a).2)
      (g (gLiftStep g F hrange b).1, g (gLiftStep g F hrange b).2) := by
  rw [CoupledMixedMonotone.isCoupledLe_iff] at hab ⊢
  rw [gLiftStep_fst g F hrange, gLiftStep_fst g F hrange,
    gLiftStep_snd g F hrange, gLiftStep_snd g F hrange]
  exact ⟨isCoupledMixedGMonotone_apply_le hmono hab.1 hab.2,
    isCoupledMixedGMonotone_apply_le hmono hab.2 hab.1⟩

private theorem coupledAvgDist_gLiftStep_le {X : Type*} [PseudoMetricSpace X] [Preorder X]
    {g : X → X} {F : X × X → X} {k : ℝ} (hrange : Set.range F ⊆ Set.range g)
    (hcontr : ∀ ⦃x y u v : X⦄, g x ≤ g u → g v ≤ g y →
      dist (F (x, y)) (F (u, v)) ≤ k / 2 * ((dist (g x) (g u) + dist (g y) (g v)) / 2))
    {a b : X × X}
    (hab : CoupledMixedMonotone.IsCoupledLe (g a.1, g a.2) (g b.1, g b.2) ∨
      CoupledMixedMonotone.IsCoupledLe (g b.1, g b.2) (g a.1, g a.2)) :
    CoupledMixedMonotone.coupledAvgDist
        (g (gLiftStep g F hrange a).1, g (gLiftStep g F hrange a).2)
        (g (gLiftStep g F hrange b).1, g (gLiftStep g F hrange b).2) ≤
      (k / 2) * CoupledMixedMonotone.coupledAvgDist (g a.1, g a.2) (g b.1, g b.2) := by
  have hordered : ∀ ⦃p q : X × X⦄,
      CoupledMixedMonotone.IsCoupledLe (g p.1, g p.2) (g q.1, g q.2) →
      CoupledMixedMonotone.coupledAvgDist
          (g (gLiftStep g F hrange p).1, g (gLiftStep g F hrange p).2)
          (g (gLiftStep g F hrange q).1, g (gLiftStep g F hrange q).2) ≤
        (k / 2) * CoupledMixedMonotone.coupledAvgDist (g p.1, g p.2) (g q.1, g q.2) := by
    intro p q hpq
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rcases hpq with ⟨h1, h2⟩
    have ha1 := hcontr h1 h2
    have ha2 := hcontr h2 h1
    rw [dist_comm (F (q2, q1)) (F (p2, p1)), dist_comm (g q2) (g p2),
      dist_comm (g q1) (g p1)] at ha2
    rw [CoupledMixedMonotone.coupledAvgDist_apply, CoupledMixedMonotone.coupledAvgDist_apply,
      gLiftStep_fst g F hrange, gLiftStep_fst g F hrange,
      gLiftStep_snd g F hrange, gLiftStep_snd g F hrange]
    dsimp only at ha1 ha2 ⊢
    simp only [Prod.swap_prod_mk]
    linarith
  rcases hab with h | h
  · exact hordered h
  · rw [CoupledMixedMonotone.coupledAvgDist_comm,
      CoupledMixedMonotone.coupledAvgDist_comm (g a.1, g a.2)]
    exact hordered h

/-- **Lakshmikantham–Ćirić Coupled Coincidence Point Theorem (Continuous Case)**: if `(X, d, ≤)`
is a complete partially ordered metric space, `F : X × X → X` is continuous and mixed
`g`-monotone, `g : X → X` is sequentially continuous and commutes with `F`, `Set.range F ⊆
Set.range g`, the contraction condition holds for `0 ≤ k < 1`, and there exist `x₀, y₀` with
`g x₀ ≤ F (x₀, y₀)` and `g y₀ ≤ F (y₀, x₀)`, then `F` and `g` admit a coupled coincidence point.
-/
theorem lakshmikanthamCiric_thm3_continuous {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {F : X × X → X} {g : X → X} (hmono : IsCoupledMixedGMonotone g F)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ ⦃x y u v : X⦄, g x ≤ g u → g v ≤ g y →
      dist (F (x, y)) (F (u, v)) ≤ k / 2 * ((dist (g x) (g u) + dist (g y) (g v)) / 2))
    (hrange : Set.range F ⊆ Set.range g) (hg_cont : SeqContinuous g)
    (hcomm : CoupledCommutes g F) (hF_cont : Continuous F)
    (hseed : ∃ x₀ y₀ : X, g x₀ ≤ F (x₀, y₀) ∧ g y₀ ≤ F (y₀, x₀)) :
    ∃ x y : X, g x = F (x, y) ∧ g y = F (y, x) := by
  rcases hseed with ⟨x₀, y₀, hx₀, hy₀⟩
  let step : X × X → X × X := gLiftStep g F hrange
  let x₁ : X := (step (x₀, y₀)).1
  let p : ℕ → X × X := fun n ↦ step^[n] (x₀, y₀)
  let q : ℕ → X × X := fun n ↦ step^[n] (x₁, y₀)
  let Z : ℕ → X × X := fun n ↦ (g (p n).1, g (p n).2)
  let W : ℕ → X × X := fun n ↦ (g (q n).1, g (q n).2)
  have hZ0W0 : CoupledMixedMonotone.IsCoupledLe (Z 0) (W 0) := by
    refine ⟨?_, le_rfl⟩
    simpa [Z, W, p, q, x₁, step, gLiftStep_fst] using hx₀
  have hZ1W0 : CoupledMixedMonotone.IsCoupledLe (Z 1) (W 0) := by
    refine ⟨?_, ?_⟩
    · simp [Z, W, p, q, x₁, step]
    · simpa [Z, W, p, q, step, gLiftStep_snd] using hy₀
  have hcompZW : ∀ n, CoupledMixedMonotone.IsCoupledLe (Z n) (W n) := by
    intro n
    induction n with
    | zero => exact hZ0W0
    | succ n ih =>
      simpa [Z, W, p, q, Function.iterate_succ_apply'] using
        gLiftStep_preserves_isCoupledLe hrange hmono ih
  have hcompZ1W : ∀ n, CoupledMixedMonotone.IsCoupledLe (Z (n + 1)) (W n) := by
    intro n
    induction n with
    | zero => exact hZ1W0
    | succ n ih =>
      simpa [Z, W, p, q, Function.iterate_succ_apply'] using
        gLiftStep_preserves_isCoupledLe hrange hmono ih
  have hk2_0 : 0 ≤ k / 2 := by linarith
  have hk2_1 : k / 2 < 1 := by linarith
  have hdistZW : ∀ n, CoupledMixedMonotone.coupledAvgDist (Z n) (W n) ≤
      (k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 0) (W 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hle := coupledAvgDist_gLiftStep_le hrange hcontr (Or.inl (hcompZW n))
      have heq : (k / 2) * CoupledMixedMonotone.coupledAvgDist (Z n) (W n) ≤
          (k / 2) * ((k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 0) (W 0)) :=
        mul_le_mul_of_nonneg_left ih hk2_0
      simpa [Z, W, p, q, Function.iterate_succ_apply'] using hle.trans heq
  have hdistZ1W : ∀ n, CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (W n) ≤
      (k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 1) (W 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hle := coupledAvgDist_gLiftStep_le hrange hcontr (Or.inl (hcompZ1W n))
      have heq : (k / 2) * CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (W n) ≤
          (k / 2) * ((k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 1) (W 0)) :=
        mul_le_mul_of_nonneg_left ih hk2_0
      simpa [Z, W, p, q, Function.iterate_succ_apply'] using hle.trans heq
  let M : ℝ :=
    CoupledMixedMonotone.coupledAvgDist (Z 1) (W 0) +
      CoupledMixedMonotone.coupledAvgDist (W 0) (Z 0)
  have hM : 0 ≤ M := add_nonneg (CoupledMixedMonotone.coupledAvgDist_nonneg _ _)
    (CoupledMixedMonotone.coupledAvgDist_nonneg _ _)
  have hstepZ : ∀ n, CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (Z n) ≤
      (k / 2) ^ n * M := by
    intro n
    calc CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (Z n)
      _ ≤ CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (W n) +
          CoupledMixedMonotone.coupledAvgDist (W n) (Z n) :=
        CoupledMixedMonotone.coupledAvgDist_triangle _ _ _
      _ ≤ (k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 1) (W 0) +
          (k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 0) (W 0) := by
        rw [CoupledMixedMonotone.coupledAvgDist_comm (W n) (Z n)]
        exact add_le_add (hdistZ1W n) (hdistZW n)
      _ = (k / 2) ^ n * M := by
        dsimp only [M]
        rw [CoupledMixedMonotone.coupledAvgDist_comm (W 0) (Z 0)]
        ring
  have hcauchy : CauchySeq Z :=
    (CoupledMixedMonotone.cauchySeq_and_coupledAvgDist_le_of_step_geometric
      hk2_0 hk2_1 hM hstepZ).1
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨⟨x, y⟩, hlim⟩
  have hlim1 : Tendsto (fun n ↦ g (p n).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, y)).comp hlim
  have hlim2 : Tendsto (fun n ↦ g (p n).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto (x, y)).comp hlim
  have hglim1 : Tendsto (fun n ↦ g (g (p (n + 1)).1)) atTop (𝓝 (g x)) :=
    (hg_cont hlim1).comp (tendsto_add_atTop_nat 1)
  have hglim2 : Tendsto (fun n ↦ g (g (p (n + 1)).2)) atTop (𝓝 (g y)) :=
    (hg_cont hlim2).comp (tendsto_add_atTop_nat 1)
  have heq1 : (fun n ↦ g (g (p (n + 1)).1)) = fun n ↦ F (Z n) := by
    ext n
    have hp : p (n + 1) = step (p n) := Function.iterate_succ_apply' step n (x₀, y₀)
    rw [hp]
    dsimp only [step]
    rw [gLiftStep_fst g F hrange]
    exact hcomm (p n).1 (p n).2
  have heq2 : (fun n ↦ g (g (p (n + 1)).2)) = fun n ↦ F (Z n).swap := by
    ext n
    have hp : p (n + 1) = step (p n) := Function.iterate_succ_apply' step n (x₀, y₀)
    rw [hp]
    dsimp only [step]
    rw [gLiftStep_snd g F hrange]
    exact hcomm (p n).2 (p n).1
  have hFlim1 : Tendsto (fun n ↦ F (Z n)) atTop (𝓝 (F (x, y))) :=
    (hF_cont.tendsto (x, y)).comp hlim
  have hFlim2 : Tendsto (fun n ↦ F (Z n).swap) atTop (𝓝 (F (y, x))) :=
    ((hF_cont.comp continuous_swap).tendsto (x, y)).comp hlim
  rw [heq1] at hglim1
  rw [heq2] at hglim2
  exact ⟨x, y, tendsto_nhds_unique hglim1 hFlim1, tendsto_nhds_unique hglim2 hFlim2⟩

/-- **Lakshmikantham–Ćirić Coupled Coincidence Point Theorem (Order-Regular Case)**: if `(X, d,
≤)` is a complete partially ordered metric space satisfying
`CoupledMixedMonotone.IsCoupledOrderRegular X`, `F : X × X → X` is mixed `g`-monotone,
`g : X → X` is monotone, sequentially continuous, and commutes with `F`,
`Set.range F ⊆ Set.range g`, the contraction condition holds for `0 ≤ k < 1`, and there exist
`x₀, y₀` with `g x₀ ≤ F (x₀, y₀)` and `F (y₀, x₀) ≤ g y₀`, then `F` and `g` admit a coupled
coincidence point. -/
theorem lakshmikanthamCiric_thm3_orderRegular {X : Type*} [MetricSpace X] [CompleteSpace X]
    [PartialOrder X] {F : X × X → X} {g : X → X} (hmono : IsCoupledMixedGMonotone g F)
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hcontr : ∀ ⦃x y u v : X⦄, g x ≤ g u → g v ≤ g y →
      dist (F (x, y)) (F (u, v)) ≤ k / 2 * ((dist (g x) (g u) + dist (g y) (g v)) / 2))
    (hrange : Set.range F ⊆ Set.range g) (hg_cont : SeqContinuous g)
    (hcomm : CoupledCommutes g F) (hreg : CoupledMixedMonotone.IsCoupledOrderRegular X)
    (hg_mono : Monotone g)
    (hseed : ∃ x₀ y₀ : X, g x₀ ≤ F (x₀, y₀) ∧ F (y₀, x₀) ≤ g y₀) :
    ∃ x y : X, g x = F (x, y) ∧ g y = F (y, x) := by
  rcases hseed with ⟨x₀, y₀, hx₀, hy₀⟩
  let step : X × X → X × X := gLiftStep g F hrange
  let p : ℕ → X × X := fun n ↦ step^[n] (x₀, y₀)
  let Z : ℕ → X × X := fun n ↦ (g (p n).1, g (p n).2)
  have hcomp_step : ∀ n, CoupledMixedMonotone.IsCoupledLe (Z n) (Z (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa [Z, p, step, gLiftStep_fst] using hx₀
      · simpa [Z, p, step, gLiftStep_snd] using hy₀
    | succ n ih =>
      simpa [Z, p, Function.iterate_succ_apply'] using
        gLiftStep_preserves_isCoupledLe hrange hmono ih
  have hZ1_mono : Monotone (fun n ↦ (Z n).1) :=
    monotone_nat_of_le_succ fun n ↦ (hcomp_step n).1
  have hZ2_anti : Antitone (fun n ↦ (Z n).2) :=
    antitone_nat_of_succ_le fun n ↦ (hcomp_step n).2
  have hk2_0 : 0 ≤ k / 2 := by linarith
  have hk2_1 : k / 2 < 1 := by linarith
  have hstepZ : ∀ n, CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (Z n) ≤
      (k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 1) (Z 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hle := coupledAvgDist_gLiftStep_le hrange hcontr (Or.inr (hcomp_step n))
      have heq : (k / 2) * CoupledMixedMonotone.coupledAvgDist (Z (n + 1)) (Z n) ≤
          (k / 2) * ((k / 2) ^ n * CoupledMixedMonotone.coupledAvgDist (Z 1) (Z 0)) :=
        mul_le_mul_of_nonneg_left ih hk2_0
      simpa [Z, p, Function.iterate_succ_apply'] using hle.trans heq
  have hcauchy : CauchySeq Z :=
    (CoupledMixedMonotone.cauchySeq_and_coupledAvgDist_le_of_step_geometric
      hk2_0 hk2_1 (CoupledMixedMonotone.coupledAvgDist_nonneg _ _) hstepZ).1
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨⟨x, y⟩, hlim⟩
  have hlim1 : Tendsto (fun n ↦ (Z n).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, y)).comp hlim
  have hlim2 : Tendsto (fun n ↦ (Z n).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto (x, y)).comp hlim
  have hle_x : ∀ n, (Z n).1 ≤ x := hreg.1 hZ1_mono hlim1
  have hge_y : ∀ n, y ≤ (Z n).2 := hreg.2 hZ2_anti hlim2
  have hglim1 : Tendsto (fun n ↦ g (Z n).1) atTop (𝓝 (g x)) := hg_cont hlim1
  have hglim2 : Tendsto (fun n ↦ g (Z n).2) atTop (𝓝 (g y)) := hg_cont hlim2
  have hglim1_shift : Tendsto (fun n ↦ g (Z (n + 1)).1) atTop (𝓝 (g x)) :=
    hglim1.comp (tendsto_add_atTop_nat 1)
  have hglim2_shift : Tendsto (fun n ↦ g (Z (n + 1)).2) atTop (𝓝 (g y)) :=
    hglim2.comp (tendsto_add_atTop_nat 1)
  have heq1 : ∀ n, g (Z (n + 1)).1 = F (Z n) := by
    intro n
    have hp : p (n + 1) = step (p n) := Function.iterate_succ_apply' step n (x₀, y₀)
    dsimp only [Z]
    rw [hp]
    dsimp only [step]
    rw [gLiftStep_fst g F hrange]
    exact hcomm (p n).1 (p n).2
  have heq2 : ∀ n, g (Z (n + 1)).2 = F ((Z n).2, (Z n).1) := by
    intro n
    have hp : p (n + 1) = step (p n) := Function.iterate_succ_apply' step n (x₀, y₀)
    dsimp only [Z]
    rw [hp]
    dsimp only [step]
    rw [gLiftStep_snd g F hrange]
    exact hcomm (p n).2 (p n).1
  have hbd1 : ∀ n, dist (g x) (F (x, y)) ≤
      dist (g x) (g (Z (n + 1)).1) +
        k / 2 * ((dist (g (Z n).1) (g x) + dist (g (Z n).2) (g y)) / 2) := by
    intro n
    have hc := hcontr (hg_mono (hle_x n)) (hg_mono (hge_y n))
    rw [← heq1 n] at hc
    exact (dist_triangle _ (g (Z (n + 1)).1) _).trans (add_le_add le_rfl hc)
  have hbd2 : ∀ n, dist (g y) (F (y, x)) ≤
      dist (g y) (g (Z (n + 1)).2) +
        k / 2 * ((dist (g y) (g (Z n).2) + dist (g x) (g (Z n).1)) / 2) := by
    intro n
    have hc := hcontr (hg_mono (hge_y n)) (hg_mono (hle_x n))
    rw [dist_comm (F (y, x)) (F ((Z n).2, (Z n).1)), ← heq2 n] at hc
    exact (dist_triangle _ (g (Z (n + 1)).2) _).trans (add_le_add le_rfl hc)
  have hrhs1 : Tendsto (fun n ↦ dist (g x) (g (Z (n + 1)).1) +
      k / 2 * ((dist (g (Z n).1) (g x) + dist (g (Z n).2) (g y)) / 2)) atTop (𝓝 0) := by
    have hd1 : Tendsto (fun n ↦ dist (g x) (g (Z (n + 1)).1)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := g x)).dist hglim1_shift
    have hd2 : Tendsto (fun n ↦ dist (g (Z n).1) (g x)) atTop (𝓝 0) := by
      simpa only [dist_self] using hglim1.dist (tendsto_const_nhds (x := g x))
    have hd3 : Tendsto (fun n ↦ dist (g (Z n).2) (g y)) atTop (𝓝 0) := by
      simpa only [dist_self] using hglim2.dist (tendsto_const_nhds (x := g y))
    simpa only [add_zero, zero_div, mul_zero] using
      Tendsto.add hd1 (Tendsto.const_mul (k / 2) (Tendsto.div_const (Tendsto.add hd2 hd3) 2))
  have hrhs2 : Tendsto (fun n ↦ dist (g y) (g (Z (n + 1)).2) +
      k / 2 * ((dist (g y) (g (Z n).2) + dist (g x) (g (Z n).1)) / 2)) atTop (𝓝 0) := by
    have hd1 : Tendsto (fun n ↦ dist (g y) (g (Z (n + 1)).2)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := g y)).dist hglim2_shift
    have hd2 : Tendsto (fun n ↦ dist (g y) (g (Z n).2)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := g y)).dist hglim2
    have hd3 : Tendsto (fun n ↦ dist (g x) (g (Z n).1)) atTop (𝓝 0) := by
      simpa only [dist_self] using (tendsto_const_nhds (x := g x)).dist hglim1
    simpa only [add_zero, zero_div, mul_zero] using
      Tendsto.add hd1 (Tendsto.const_mul (k / 2) (Tendsto.div_const (Tendsto.add hd2 hd3) 2))
  have hgx : dist (g x) (F (x, y)) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs1
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd1 n⟩)) dist_nonneg
  have hgy : dist (g y) (F (y, x)) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hrhs2
      (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hbd2 n⟩)) dist_nonneg
  exact ⟨x, y, dist_eq_zero.mp hgx, dist_eq_zero.mp hgy⟩

end LakshmikanthamCiric

section BerindeBorcut

/-- Berinde–Borcut mixed product relation on `X × X × X`: `(u, v, w) ≤_3 (x, y, z)` iff
`u ≤ x`, `y ≤ v`, and `w ≤ z`. -/
def IsTripledLe {X : Type*} [LE X] (p q : X × X × X) : Prop :=
  p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 ≤ q.2.2

/-- Definitional unfolding of `IsTripledLe`. -/
theorem isTripledLe_def {X : Type*} [LE X] (p q : X × X × X) :
    IsTripledLe p q ↔ p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 ≤ q.2.2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsTripledLe`. -/
@[simp, grind =]
theorem isTripledLe_iff {X : Type*} [LE X] {p q : X × X × X} :
    IsTripledLe p q ↔ p.1 ≤ q.1 ∧ q.2.1 ≤ p.2.1 ∧ p.2.2 ≤ q.2.2 :=
  Iff.rfl

/-- A mapping `F : X × X × X → X` on a preordered set `(X, ≤)` has the tripled mixed monotone
property if `F (x, y, z)` is nondecreasing in `x` and `z`, and nonincreasing in `y`. -/
def IsTripledMixedMonotone {X : Type*} [Preorder X] (F : X × X × X → X) : Prop :=
  (∀ y z ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z) ≤ F (x₂, y, z)) ∧
    (∀ x z ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z) ≤ F (x, y₁, z)) ∧
    (∀ x y ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁) ≤ F (x, y, z₂))

/-- Definitional unfolding of `IsTripledMixedMonotone`. -/
theorem isTripledMixedMonotone_def {X : Type*} [Preorder X] (F : X × X × X → X) :
    IsTripledMixedMonotone F ↔
      (∀ y z ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z) ≤ F (x₂, y, z)) ∧
        (∀ x z ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z) ≤ F (x, y₁, z)) ∧
        (∀ x y ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁) ≤ F (x, y, z₂)) :=
  Iff.rfl

/-- Unfolding equivalence for `IsTripledMixedMonotone`. -/
@[simp, grind =]
theorem isTripledMixedMonotone_iff {X : Type*} [Preorder X] {F : X × X × X → X} :
    IsTripledMixedMonotone F ↔
      (∀ y z ⦃x₁ x₂ : X⦄, x₁ ≤ x₂ → F (x₁, y, z) ≤ F (x₂, y, z)) ∧
        (∀ x z ⦃y₁ y₂ : X⦄, y₁ ≤ y₂ → F (x, y₂, z) ≤ F (x, y₁, z)) ∧
        (∀ x y ⦃z₁ z₂ : X⦄, z₁ ≤ z₂ → F (x, y, z₁) ≤ F (x, y, z₂)) :=
  Iff.rfl

/-- Combined order comparison for a tripled mixed monotone mapping with respect to `IsTripledLe`. -/
theorem IsTripledMixedMonotone.apply_le_apply {X : Type*} [Preorder X] {F : X × X × X → X}
    (hF : IsTripledMixedMonotone F) {p q : X × X × X} (hpq : IsTripledLe p q) :
    F p ≤ F q :=
  ((hF.1 p.2.1 p.2.2 hpq.1).trans (hF.2.1 q.1 p.2.2 hpq.2.1)).trans
    (hF.2.2 q.1 q.2.1 hpq.2.2)

/-- **Berinde–Borcut Tripled Fixed Point Theorem**: if `(X, d, ≤)` is a complete partially ordered
metric space satisfying `CoupledMixedMonotone.IsCoupledOrderRegular X`, `F : X × X × X → X` has the
tripled mixed monotone property, satisfies
`dist (F (x, y, z)) (F (u, v, w)) ≤ a * dist x u + b * dist y v + c * dist z w` whenever
`u ≤ x`, `y ≤ v`, `w ≤ z` with `0 ≤ a, b, c` and `a + b + c < 1`, and admits `x₀, y₀, z₀` with
`x₀ ≤ F (x₀, y₀, z₀)`, `F (y₀, x₀, y₀) ≤ y₀`, and `z₀ ≤ F (x₀, y₀, z₀)`, then there exist
`x, y, z ∈ X` such that `F (x, y, z) = x`, `F (y, x, y) = y`, and `F (z, y, x) = z`. -/
theorem berindeBorcut_thm4 {X : Type*} [MetricSpace X] [CompleteSpace X] [PartialOrder X]
    {F : X × X × X → X} (hmono : IsTripledMixedMonotone F)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c < 1)
    (hcontr : ∀ ⦃x y z u v w : X⦄, u ≤ x → y ≤ v → w ≤ z →
      dist (F (x, y, z)) (F (u, v, w)) ≤ a * dist x u + b * dist y v + c * dist z w)
    (hreg : CoupledMixedMonotone.IsCoupledOrderRegular X)
    (hseed : ∃ x₀ y₀ z₀ : X,
      x₀ ≤ F (x₀, y₀, z₀) ∧ F (y₀, x₀, y₀) ≤ y₀ ∧ z₀ ≤ F (x₀, y₀, z₀)) :
    ∃ x y z : X, F (x, y, z) = x ∧ F (y, x, y) = y ∧ F (z, y, x) = z := by
  rcases hseed with ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀⟩
  let G : X × X → X := fun p ↦ F (p.1, p.2, p.1)
  have hG_mono : CoupledMixedMonotone.IsMixedMonotone G := by
    refine ⟨fun y x₁ x₂ hx ↦ ?_, fun x y₁ y₂ hy ↦ ?_⟩
    · exact (hmono.1 y x₁ hx).trans (hmono.2.2 x₂ y hx)
    · exact hmono.2.1 x x hy
  have hG_contr : CoupledMixedMonotone.IsSymmetricCoupledContraction (a + b + c) G := by
    intro x y u v hux hyv
    have h1 : dist (G (x, y)) (G (u, v)) ≤
        a * dist x u + b * dist y v + c * dist x u := hcontr hux hyv hux
    have h2 : dist (G (v, u)) (G (y, x)) ≤
        a * dist v y + b * dist u x + c * dist v y := hcontr hyv hux hyv
    rw [dist_comm (G (v, u)) (G (y, x)), dist_comm v y, dist_comm u x] at h2
    linarith
  let w₀ : X := F (x₀, y₀, z₀)
  have hw₀ : w₀ ≤ G (w₀, y₀) :=
    (hmono.1 y₀ z₀ hx₀).trans (hmono.2.2 w₀ y₀ hz₀)
  have hy₀' : G (y₀, w₀) ≤ y₀ :=
    (hmono.2.1 y₀ y₀ hx₀).trans hy₀
  have hG_seed : CoupledMixedMonotone.IsCoupledSeeded G (w₀, y₀) := Or.inl ⟨hw₀, hy₀'⟩
  rcases CoupledMixedMonotone.exists_coupledFixedPoint_of_orderRegular hreg hG_mono
      (add_nonneg (add_nonneg ha hb) hc) habc hG_contr hG_seed with
    ⟨⟨x, y⟩, hfp, _⟩
  exact ⟨x, y, x, hfp.1, hfp.2, hfp.1⟩

end BerindeBorcut

end Papers.arxiv_1106_5472
