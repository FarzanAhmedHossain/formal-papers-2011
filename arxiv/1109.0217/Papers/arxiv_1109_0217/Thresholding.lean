module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohao Cai, Raymond Chan, Serena Morigi,
   and Fiorella Sgallari, "Vessel Segmentation in Medical Imaging Using a Tight-Frame Based
   Algorithm", arXiv:1109.0217 (v1), https://arxiv.org/abs/1109.0217v1. Original paper copyright
   (c) 2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Iterative Range Estimation and Contrast-Stretching Thresholding

Formalization of the initialization, tri-mean boundary-intensity range estimation (Step (i)),
three-part linear contrast-stretching thresholding (Step (ii)), candidate-boundary refinement, and
stopping criterion from Section III of Xiaohao Cai, Raymond Chan, Serena Morigi, and Fiorella
Sgallari, *"Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm"*,
`arXiv:1109.0217v1`.

## Main declarations

* `Papers.arxiv_1109_0217.IsBinaryImage`, `Papers.arxiv_1109_0217.HasUnitDynamicRange`,
  `Papers.arxiv_1109_0217.gridStepNext`, `Papers.arxiv_1109_0217.discreteGradGrid`,
  `Papers.arxiv_1109_0217.discreteGradL1NormGrid`, `Papers.arxiv_1109_0217.discreteGrad2D`,
  `Papers.arxiv_1109_0217.discreteGradL1Norm2D`,
  `Papers.arxiv_1109_0217.discreteGradL1Norm3D`,
  `Papers.arxiv_1109_0217.forall_discreteGradL1Norm2D_eq_zero_iff`,
  `Papers.arxiv_1109_0217.initialBoundarySetGrid`,
  `Papers.arxiv_1109_0217.initialBoundarySet2D`,
  `Papers.arxiv_1109_0217.initialBoundarySet3D`.
* `Papers.arxiv_1109_0217.boundaryMean`, `Papers.arxiv_1109_0217.lowerMeanSublevel`,
  `Papers.arxiv_1109_0217.upperMeanSuperlevel`, `Papers.arxiv_1109_0217.boundaryLowerMean`,
  `Papers.arxiv_1109_0217.boundaryUpperMean`, `Papers.arxiv_1109_0217.boundaryAlpha`,
  `Papers.arxiv_1109_0217.boundaryBeta`,
  `Papers.arxiv_1109_0217.boundaryAlpha_le_boundaryBeta_of_mem_Icc`.
* `Papers.arxiv_1109_0217.activeRangeSet`, `Papers.arxiv_1109_0217.boundaryMin`,
  `Papers.arxiv_1109_0217.boundaryMax`, `Papers.arxiv_1109_0217.contrastThresholdStep`,
  `Papers.arxiv_1109_0217.nextBoundarySet`,
  `Papers.arxiv_1109_0217.isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty`,
  `Papers.arxiv_1109_0217.nextBoundarySet_subset_of_outside_extreme`,
  `Papers.arxiv_1109_0217.card_nextBoundarySet_add_two_le_card_univ`,
  `Papers.arxiv_1109_0217.card_nextBoundarySet_add_two_le_card`,
  `Papers.arxiv_1109_0217.card_nextBoundarySet_lt_card`.
* `Papers.arxiv_1109_0217.literalPaperThresholdStep`,
  `Papers.arxiv_1109_0217.degenerateStretchImage2D_discrepancy`,
  `Papers.arxiv_1109_0217.outOfBoundsStretchImage2D_discrepancy`,
  `Papers.arxiv_1109_0217.nonMonotoneStepZeroImage2D_discrepancy`.

## Source correspondence

* Section III, `arXiv:1109.0217v1`:
  - Initialization (Eq. (6), lines 375–395) and Section IV (line 590):
    `IsBinaryImage`, `HasUnitDynamicRange`, `gridStepNext`, `discreteGradGrid`,
    `discreteGradL1NormGrid`, `discreteGrad2D`, `discreteGradL1Norm2D`, `discreteGradL1Norm3D`,
    `initialBoundarySetGrid`, `initialBoundarySet2D`, `initialBoundarySet3D`.
  - Step (i) (Eqs. (7)–(10), lines 398–425):
    `boundaryMean`, `lowerMeanSublevel`, `upperMeanSuperlevel`, `boundaryLowerMean`,
    `boundaryUpperMean`, `boundaryAlpha`, `boundaryBeta`,
    `boundaryAlpha_le_boundaryBeta_of_mem_Icc`.
  - Step (ii), stopping criterion, and cardinality decrease (Eqs. (11)–(13) and Theorem 1,
    TeX label `thm1`, lines 428–475, 517–560): `activeRangeSet`, `boundaryMin`, `boundaryMax`,
    `contrastThresholdStep`, `nextBoundarySet`,
    `isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty`,
    `nextBoundarySet_subset_of_outside_extreme`, `card_nextBoundarySet_add_two_le_card_univ`,
    `card_nextBoundarySet_add_two_le_card`, `card_nextBoundarySet_lt_card`.

## Formalization notes

Two statement discrepancies in Section III of `arXiv:1109.0217v1` affect Step (ii) and the $i = 0$
cardinality step in Theorem 1 (see `README.md`, `## Formalization Notes`):

1. **Step (ii) contrast-stretch degeneracy and exterior pixels (Eqs. (11)–(13))**:
   $M_i$ and $m_i$ in Eq. (11) are taken over $j \in \Lambda^{(i)}$ in $[\alpha_i, \beta_i]$,
   whereas Eq. (12) applies $(f^{(i)}_j - m_i) / (M_i - m_i)$ to all $j \in \Omega$ in
   $[\alpha_i, \beta_i]$. A nonempty active slice in $\Lambda^{(i)}$ can satisfy $M_i = m_i$
   (`degenerateStretchImage2D_discrepancy` at $\epsilon = 3 / 1000$), and at $i = 0$ an exterior
   pixel $j \notin \Lambda^{(0)}$ can lie in $(\alpha_0, m_0)$ with $m_0 < M_0$, giving a negative
   stretched value so $f^{(1/2)}$ is non-binary while $\{j \in \Omega \mid 0 < f^{(1/2)}_j < 1\} =
   \emptyset$ (`outOfBoundsStretchImage2D_discrepancy`). Clamping to $[m_i, M_i]$ (with binary
   `{0, 1}` fallback when `activeRangeSet` is empty or $M_i = m_i$) in `contrastThresholdStep`
   preserves $[0, 1]$ and coincides with `literalPaperThresholdStep` on $\Lambda^{(i)}$ and
   globally whenever $m_i < M_i$ and exterior pixels lie outside $(0, 1)$ (all steps $i \ge 1$).
2. **Initial-step ($i = 0$) cardinality non-monotonicity (Eq. (6), Eq. (13), Theorem 1)**:
   At $i = 0$, plateau pixels $j \notin \Lambda^{(0)}$ with $m_0 < f^{(0)}_j < M_0$ enter
   $\Lambda^{(1)}$, so $|\Lambda^{(0)}| < |\Lambda^{(1)}|$ can occur even when
   `literalPaperThresholdStep` and `contrastThresholdStep` coincide everywhere
   (`nonMonotoneStepZeroImage2D_discrepancy`, $|\Lambda^{(0)}| = 15 < 24 = |\Lambda^{(1)}|$ at
   $\epsilon = 3 / 1000$). At $i = 0$ one has $|\Lambda^{(1)}| \le |\Omega| - 2$, and for every
   $i \ge 1$ one has $\Lambda^{(i+1)} \subseteq \Lambda^{(i)}$ and
   $|\Lambda^{(i+1)}| \le |\Lambda^{(i)}| - 2$.
-/

public section

namespace Papers.arxiv_1109_0217

/-! ### 1. Binary images, dynamic range, and concrete discrete gradients -/
section DiscreteGradient

/-- An image `f : Ω → ℝ` is binary if every pixel value is `0` or `1`. -/
def IsBinaryImage {Ω : Type*} (f : Ω → ℝ) : Prop := ∀ j : Ω, f j = 0 ∨ f j = 1
/-- Definitional unfolding of `IsBinaryImage`. -/
theorem isBinaryImage_def {Ω : Type*} (f : Ω → ℝ) :
    IsBinaryImage f = (∀ j : Ω, f j = 0 ∨ f j = 1) := by rfl
/-- Characterization of `IsBinaryImage`. -/
@[simp, grind =] theorem isBinaryImage_iff {Ω : Type*} {f : Ω → ℝ} :
    IsBinaryImage f ↔ ∀ j : Ω, f j = 0 ∨ f j = 1 := by rfl

/-- An image `f : Ω → ℝ` has unit dynamic range if every pixel value belongs to `[0, 1]`. -/
def HasUnitDynamicRange {Ω : Type*} (f : Ω → ℝ) : Prop := ∀ j : Ω, f j ∈ Set.Icc 0 1
/-- Definitional unfolding of `HasUnitDynamicRange`. -/
theorem hasUnitDynamicRange_def {Ω : Type*} (f : Ω → ℝ) :
    HasUnitDynamicRange f = (∀ j : Ω, f j ∈ Set.Icc 0 1) := by rfl
/-- Characterization of `HasUnitDynamicRange`. -/
@[simp, grind =] theorem hasUnitDynamicRange_iff {Ω : Type*} {f : Ω → ℝ} :
    HasUnitDynamicRange f ↔ ∀ j : Ω, f j ∈ Set.Icc 0 1 := by rfl
/-- Every binary image has dynamic range contained in `[0, 1]`. -/
theorem IsBinaryImage.hasUnitDynamicRange {Ω : Type*} {f : Ω → ℝ} (hf : IsBinaryImage f) :
    HasUnitDynamicRange f := by
  rw [hasUnitDynamicRange_iff]; intro j; rcases isBinaryImage_iff.mp hf j with hj | hj <;> simp [hj]

/-- Forward clamped coordinate step on `Fin n`, sending `i` to `min (i + 1) (n - 1)`. -/
def gridStepNext {n : ℕ} (i : Fin n) : Fin n := ⟨min (i.val + 1) (n - 1), by omega⟩
/-- Definitional unfolding of `gridStepNext`. -/
theorem gridStepNext_def {n : ℕ} (i : Fin n) :
    gridStepNext i = ⟨min (i.val + 1) (n - 1), by omega⟩ := by rfl
/-- Underlying natural-number index of `gridStepNext i`. -/
@[simp, grind =] theorem val_gridStepNext {n : ℕ} (i : Fin n) :
    (gridStepNext i).val = min (i.val + 1) (n - 1) := by rfl

/-- Forward discrete partial difference of a `d`-dimensional grid image `f` along axis `a`. -/
def discreteGradGrid {d : ℕ} {N : Fin d → ℕ} (f : (∀ a : Fin d, Fin (N a)) → ℝ)
    (j : ∀ a : Fin d, Fin (N a)) (a : Fin d) : ℝ :=
  f (Function.update j a (gridStepNext (j a))) - f j
/-- Definitional unfolding of `discreteGradGrid`. -/
theorem discreteGradGrid_def {d : ℕ} {N : Fin d → ℕ} (f : (∀ a : Fin d, Fin (N a)) → ℝ)
    (j : ∀ a : Fin d, Fin (N a)) (a : Fin d) :
    discreteGradGrid f j a = f (Function.update j a (gridStepNext (j a))) - f j := by rfl
/-- Pointwise `ℓ₁` norm of the forward discrete gradient on a `d`-dimensional grid. -/
def discreteGradL1NormGrid {d : ℕ} {N : Fin d → ℕ} (f : (∀ a : Fin d, Fin (N a)) → ℝ)
    (j : ∀ a : Fin d, Fin (N a)) : ℝ := ∑ a : Fin d, |discreteGradGrid f j a|
/-- Definitional unfolding of `discreteGradL1NormGrid`. -/
theorem discreteGradL1NormGrid_def {d : ℕ} {N : Fin d → ℕ} (f : (∀ a : Fin d, Fin (N a)) → ℝ)
    (j : ∀ a : Fin d, Fin (N a)) :
    discreteGradL1NormGrid f j = ∑ a : Fin d, |discreteGradGrid f j a| := by rfl
/-- Pointwise nonnegativity of `discreteGradL1NormGrid`. -/
theorem discreteGradL1NormGrid_nonneg {d : ℕ} {N : Fin d → ℕ} (f : (∀ a : Fin d, Fin (N a)) → ℝ)
    (j : ∀ a : Fin d, Fin (N a)) : 0 ≤ discreteGradL1NormGrid f j :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Forward discrete gradient of a 2D grid image `f : Fin nr × Fin nc → ℝ` at pixel `p`. -/
def discreteGrad2D {nr nc : ℕ} (f : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc) : ℝ × ℝ :=
  (f (gridStepNext p.1, p.2) - f p, f (p.1, gridStepNext p.2) - f p)
/-- Definitional unfolding of `discreteGrad2D`. -/
theorem discreteGrad2D_def {nr nc : ℕ} (f : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc) :
    discreteGrad2D f p =
      (f (gridStepNext p.1, p.2) - f p, f (p.1, gridStepNext p.2) - f p) := by rfl
/-- Pointwise `ℓ₁` norm of the forward discrete gradient of a 2D grid image `f` at pixel `p`. -/
def discreteGradL1Norm2D {nr nc : ℕ} (f : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc) : ℝ :=
  |f (gridStepNext p.1, p.2) - f p| + |f (p.1, gridStepNext p.2) - f p|
/-- Definitional unfolding of `discreteGradL1Norm2D`. -/
theorem discreteGradL1Norm2D_def {nr nc : ℕ} (f : Fin nr × Fin nc → ℝ) (p : Fin nr × Fin nc) :
    discreteGradL1Norm2D f p =
      |f (gridStepNext p.1, p.2) - f p| + |f (p.1, gridStepNext p.2) - f p| := by rfl
/-- Pointwise nonnegativity of `discreteGradL1Norm2D`. -/
theorem discreteGradL1Norm2D_nonneg {nr nc : ℕ} (f : Fin nr × Fin nc → ℝ)
    (p : Fin nr × Fin nc) : 0 ≤ discreteGradL1Norm2D f p := add_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Pointwise `ℓ₁` norm of the forward discrete gradient of a 3D volume image `f` at voxel `p`. -/
def discreteGradL1Norm3D {n₁ n₂ n₃ : ℕ} (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ)
    (p : Fin n₁ × Fin n₂ × Fin n₃) : ℝ :=
  |f (gridStepNext p.1, p.2.1, p.2.2) - f p| + |f (p.1, gridStepNext p.2.1, p.2.2) - f p| +
    |f (p.1, p.2.1, gridStepNext p.2.2) - f p|
/-- Definitional unfolding of `discreteGradL1Norm3D`. -/
theorem discreteGradL1Norm3D_def {n₁ n₂ n₃ : ℕ} (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ)
    (p : Fin n₁ × Fin n₂ × Fin n₃) :
    discreteGradL1Norm3D f p =
      |f (gridStepNext p.1, p.2.1, p.2.2) - f p| + |f (p.1, gridStepNext p.2.1, p.2.2) - f p| +
        |f (p.1, p.2.1, gridStepNext p.2.2) - f p| := by rfl
/-- Pointwise nonnegativity of `discreteGradL1Norm3D`. -/
theorem discreteGradL1Norm3D_nonneg {n₁ n₂ n₃ : ℕ} (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ)
    (p : Fin n₁ × Fin n₂ × Fin n₃) : 0 ≤ discreteGradL1Norm3D f p :=
  add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

private lemma const_of_gridStepNext_eq {n : ℕ} {g : Fin n → ℝ}
    (hg : ∀ i : Fin n, g (gridStepNext i) = g i) (i j : Fin n) : g i = g j := by
  have h0 : ∀ (k : ℕ) (hk : k < n), g ⟨k, hk⟩ = g ⟨0, i.pos⟩ := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; rw [← show gridStepNext ⟨k, by omega⟩ = ⟨k + 1, hk⟩ by ext; simp; omega, hg,
        ih (by omega)]
  exact (h0 i.val i.isLt).trans (h0 j.val j.isLt).symm

/-- The 2D discrete gradient `ℓ₁` norm vanishes at every pixel if and only if `f` is constant. -/
theorem forall_discreteGradL1Norm2D_eq_zero_iff {nr nc : ℕ} {f : Fin nr × Fin nc → ℝ} :
    (∀ p, discreteGradL1Norm2D f p = 0) ↔ ∀ p q, f p = f q := by
  refine ⟨fun h p q ↦ ?_, fun hconst p ↦ ?_⟩
  · have hrow : ∀ (c : Fin nc) (r : Fin nr), f (gridStepNext r, c) = f (r, c) := fun c r ↦ by
      have hrc := h (r, c); rw [discreteGradL1Norm2D_def] at hrc
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (f (r, gridStepNext c) - f (r, c))]) (abs_nonneg _)))
    have hcol : ∀ (r : Fin nr) (c : Fin nc), f (r, gridStepNext c) = f (r, c) := fun r c ↦ by
      have hrc := h (r, c); rw [discreteGradL1Norm2D_def] at hrc
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (by linarith [abs_nonneg (f (gridStepNext r, c) - f (r, c))]) (abs_nonneg _)))
    exact (const_of_gridStepNext_eq (g := fun r ↦ f (r, p.2)) (hrow p.2) p.1 q.1).trans
      (const_of_gridStepNext_eq (g := fun c ↦ f (q.1, c)) (hcol q.1) p.2 q.2)
  · rw [discreteGradL1Norm2D_def, hconst (gridStepNext p.1, p.2) p,
      hconst (p.1, gridStepNext p.2) p]; simp

/-- Initial candidate boundary set `{j | ε ≤ discreteGradL1NormGrid f j}` on a `d`-D grid. -/
noncomputable def initialBoundarySetGrid {d : ℕ} {N : Fin d → ℕ} (ε : ℝ)
    (f : (∀ a : Fin d, Fin (N a)) → ℝ) : Finset (∀ a : Fin d, Fin (N a)) :=
  Finset.univ.filter fun j ↦ ε ≤ discreteGradL1NormGrid f j
/-- Definitional unfolding of `initialBoundarySetGrid`. -/
theorem initialBoundarySetGrid_def {d : ℕ} {N : Fin d → ℕ} (ε : ℝ)
    (f : (∀ a : Fin d, Fin (N a)) → ℝ) :
    initialBoundarySetGrid ε f =
      Finset.univ.filter fun j ↦ ε ≤ discreteGradL1NormGrid f j := by rfl
/-- Membership characterization for `initialBoundarySetGrid`. -/
@[simp, grind =] theorem mem_initialBoundarySetGrid_iff {d : ℕ} {N : Fin d → ℕ} {ε : ℝ}
    {f : (∀ a : Fin d, Fin (N a)) → ℝ} {j : ∀ a : Fin d, Fin (N a)} :
    j ∈ initialBoundarySetGrid ε f ↔ ε ≤ discreteGradL1NormGrid f j := by
  simp [initialBoundarySetGrid_def]
/-- Initial candidate boundary set `{p | ε ≤ discreteGradL1Norm2D f p}` on a 2D pixel grid. -/
noncomputable def initialBoundarySet2D {nr nc : ℕ} (ε : ℝ) (f : Fin nr × Fin nc → ℝ) :
    Finset (Fin nr × Fin nc) := Finset.univ.filter fun p ↦ ε ≤ discreteGradL1Norm2D f p
/-- Definitional unfolding of `initialBoundarySet2D`. -/
theorem initialBoundarySet2D_def {nr nc : ℕ} (ε : ℝ) (f : Fin nr × Fin nc → ℝ) :
    initialBoundarySet2D ε f =
      Finset.univ.filter fun p ↦ ε ≤ discreteGradL1Norm2D f p := by rfl
/-- Membership characterization for `initialBoundarySet2D`. -/
@[simp, grind =] theorem mem_initialBoundarySet2D_iff {nr nc : ℕ} {ε : ℝ} {f : Fin nr × Fin nc → ℝ}
    {p : Fin nr × Fin nc} : p ∈ initialBoundarySet2D ε f ↔ ε ≤ discreteGradL1Norm2D f p := by
  simp [initialBoundarySet2D_def]
/-- For a nonpositive gradient threshold `ε ≤ 0`, `initialBoundarySet2D ε f` contains all pixels. -/
theorem initialBoundarySet2D_eq_univ_of_nonpos {nr nc : ℕ} {ε : ℝ} (hε : ε ≤ 0)
    (f : Fin nr × Fin nc → ℝ) : initialBoundarySet2D ε f = Finset.univ := by
  ext p; simp [hε.trans (discreteGradL1Norm2D_nonneg f p)]
/-- Initial candidate boundary set `{p | ε ≤ discreteGradL1Norm3D f p}` on a 3D voxel grid. -/
noncomputable def initialBoundarySet3D {n₁ n₂ n₃ : ℕ} (ε : ℝ)
    (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ) : Finset (Fin n₁ × Fin n₂ × Fin n₃) :=
  Finset.univ.filter fun p ↦ ε ≤ discreteGradL1Norm3D f p
/-- Definitional unfolding of `initialBoundarySet3D`. -/
theorem initialBoundarySet3D_def {n₁ n₂ n₃ : ℕ} (ε : ℝ)
    (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ) :
    initialBoundarySet3D ε f =
      Finset.univ.filter fun p ↦ ε ≤ discreteGradL1Norm3D f p := by rfl
/-- Membership characterization for `initialBoundarySet3D`. -/
@[simp, grind =] theorem mem_initialBoundarySet3D_iff {n₁ n₂ n₃ : ℕ} {ε : ℝ}
    {f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ} {p : Fin n₁ × Fin n₂ × Fin n₃} :
    p ∈ initialBoundarySet3D ε f ↔ ε ≤ discreteGradL1Norm3D f p := by
  simp [initialBoundarySet3D_def]
end DiscreteGradient

/-! ### 2. Step (i): Tri-mean intensity range `[α_i, β_i]` -/
section TriMeanRange
variable {Ω : Type*}

/-- Mean pixel intensity `μ^{(i)} = (∑ j ∈ Λ, f j) / |Λ|` over a candidate boundary set `Λ`. -/
noncomputable def boundaryMean (Λ : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ j ∈ Λ, f j) / (Λ.card : ℝ)
/-- Definitional unfolding of `boundaryMean`. -/
theorem boundaryMean_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryMean Λ f = (∑ j ∈ Λ, f j) / (Λ.card : ℝ) := by rfl
/-- Sublevel subset `{j ∈ Λ | f j ≤ boundaryMean Λ f}` of boundary pixels at or below the mean. -/
noncomputable def lowerMeanSublevel (Λ : Finset Ω) (f : Ω → ℝ) : Finset Ω :=
  Λ.filter fun j ↦ f j ≤ boundaryMean Λ f
/-- Definitional unfolding of `lowerMeanSublevel`. -/
theorem lowerMeanSublevel_def (Λ : Finset Ω) (f : Ω → ℝ) :
    lowerMeanSublevel Λ f = Λ.filter fun j ↦ f j ≤ boundaryMean Λ f := by rfl
/-- Membership characterization for `lowerMeanSublevel`. -/
@[simp, grind =] theorem mem_lowerMeanSublevel_iff {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω} :
    j ∈ lowerMeanSublevel Λ f ↔ j ∈ Λ ∧ f j ≤ boundaryMean Λ f := by
  rw [lowerMeanSublevel_def, Finset.mem_filter]
/-- `lowerMeanSublevel Λ f` is a subset of `Λ`. -/
theorem lowerMeanSublevel_subset (Λ : Finset Ω) (f : Ω → ℝ) : lowerMeanSublevel Λ f ⊆ Λ :=
  Finset.filter_subset _ _
/-- Superlevel subset `{j ∈ Λ | boundaryMean Λ f ≤ f j}` of boundary pixels at or above the mean. -/
noncomputable def upperMeanSuperlevel (Λ : Finset Ω) (f : Ω → ℝ) : Finset Ω :=
  Λ.filter fun j ↦ boundaryMean Λ f ≤ f j
/-- Definitional unfolding of `upperMeanSuperlevel`. -/
theorem upperMeanSuperlevel_def (Λ : Finset Ω) (f : Ω → ℝ) :
    upperMeanSuperlevel Λ f = Λ.filter fun j ↦ boundaryMean Λ f ≤ f j := by rfl
/-- Membership characterization for `upperMeanSuperlevel`. -/
@[simp, grind =] theorem mem_upperMeanSuperlevel_iff {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω} :
    j ∈ upperMeanSuperlevel Λ f ↔ j ∈ Λ ∧ boundaryMean Λ f ≤ f j := by
  rw [upperMeanSuperlevel_def, Finset.mem_filter]
/-- `upperMeanSuperlevel Λ f` is a subset of `Λ`. -/
theorem upperMeanSuperlevel_subset (Λ : Finset Ω) (f : Ω → ℝ) : upperMeanSuperlevel Λ f ⊆ Λ :=
  Finset.filter_subset _ _
/-- Lower conditional mean `μ^{(i)}_-` over `lowerMeanSublevel Λ f`. -/
noncomputable def boundaryLowerMean (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ j ∈ lowerMeanSublevel Λ f, f j) / ((lowerMeanSublevel Λ f).card : ℝ)
/-- Definitional unfolding of `boundaryLowerMean`. -/
theorem boundaryLowerMean_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryLowerMean Λ f =
      (∑ j ∈ lowerMeanSublevel Λ f, f j) / ((lowerMeanSublevel Λ f).card : ℝ) := by rfl
/-- Upper conditional mean `μ^{(i)}_+` over `upperMeanSuperlevel Λ f`. -/
noncomputable def boundaryUpperMean (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  (∑ j ∈ upperMeanSuperlevel Λ f, f j) / ((upperMeanSuperlevel Λ f).card : ℝ)
/-- Definitional unfolding of `boundaryUpperMean`. -/
theorem boundaryUpperMean_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryUpperMean Λ f =
      (∑ j ∈ upperMeanSuperlevel Λ f, f j) / ((upperMeanSuperlevel Λ f).card : ℝ) := by rfl
/-- Lower range endpoint `α_i = max ((μ^{(i)} + μ^{(i)}_-) / 2, 0)`. -/
noncomputable def boundaryAlpha (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  max ((boundaryMean Λ f + boundaryLowerMean Λ f) / 2) 0
/-- Definitional unfolding of `boundaryAlpha`. -/
theorem boundaryAlpha_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryAlpha Λ f = max ((boundaryMean Λ f + boundaryLowerMean Λ f) / 2) 0 := by rfl
/-- Upper range endpoint `β_i = min ((μ^{(i)} + μ^{(i)}_+) / 2, 1)`. -/
noncomputable def boundaryBeta (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  min ((boundaryMean Λ f + boundaryUpperMean Λ f) / 2) 1
/-- Definitional unfolding of `boundaryBeta`. -/
theorem boundaryBeta_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryBeta Λ f = min ((boundaryMean Λ f + boundaryUpperMean Λ f) / 2) 1 := by rfl

/-- The minimum of `f` on a nonempty `Λ` is at most `boundaryMean Λ f`. -/
theorem inf'_le_boundaryMean {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    Λ.inf' hΛ f ≤ boundaryMean Λ f := by
  rw [boundaryMean_def, le_div_iff₀ (Nat.cast_pos.mpr hΛ.card_pos), mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum Λ f _ fun j hj ↦ Finset.inf'_le f hj
/-- `boundaryMean Λ f` is at most the maximum of `f` on a nonempty `Λ`. -/
theorem boundaryMean_le_sup' {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    boundaryMean Λ f ≤ Λ.sup' hΛ f := by
  rw [boundaryMean_def, div_le_iff₀ (Nat.cast_pos.mpr hΛ.card_pos), mul_comm, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul Λ f _ fun j hj ↦ Finset.le_sup' f hj
/-- For every nonempty `Λ`, `lowerMeanSublevel Λ f` is nonempty. -/
theorem lowerMeanSublevel_nonempty {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    (lowerMeanSublevel Λ f).Nonempty := by
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_inf' hΛ f
  exact ⟨j, mem_lowerMeanSublevel_iff.mpr ⟨hj, hfj ▸ inf'_le_boundaryMean hΛ f⟩⟩
/-- For every nonempty `Λ`, `upperMeanSuperlevel Λ f` is nonempty. -/
theorem upperMeanSuperlevel_nonempty {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    (upperMeanSuperlevel Λ f).Nonempty := by
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' hΛ f
  exact ⟨j, mem_upperMeanSuperlevel_iff.mpr ⟨hj, hfj ▸ boundaryMean_le_sup' hΛ f⟩⟩
/-- For every nonempty `Λ`, `boundaryLowerMean Λ f ≤ boundaryMean Λ f`. -/
theorem boundaryLowerMean_le_boundaryMean {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    boundaryLowerMean Λ f ≤ boundaryMean Λ f := by
  rw [boundaryLowerMean_def,
    div_le_iff₀ (Nat.cast_pos.mpr (lowerMeanSublevel_nonempty hΛ f).card_pos), mul_comm,
    ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ f _ fun j hj ↦ (mem_lowerMeanSublevel_iff.mp hj).2
/-- For every nonempty `Λ`, `boundaryMean Λ f ≤ boundaryUpperMean Λ f`. -/
theorem boundaryMean_le_boundaryUpperMean {Λ : Finset Ω} (hΛ : Λ.Nonempty) (f : Ω → ℝ) :
    boundaryMean Λ f ≤ boundaryUpperMean Λ f := by
  rw [boundaryUpperMean_def,
    le_div_iff₀ (Nat.cast_pos.mpr (upperMeanSuperlevel_nonempty hΛ f).card_pos), mul_comm,
    ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ f _ fun j hj ↦ (mem_upperMeanSuperlevel_iff.mp hj).2
/-- `boundaryAlpha Λ f` is always nonnegative. -/
@[simp] theorem boundaryAlpha_nonneg (Λ : Finset Ω) (f : Ω → ℝ) : 0 ≤ boundaryAlpha Λ f :=
  le_max_right _ _
/-- `boundaryBeta Λ f` is always at most `1`. -/
@[simp] theorem boundaryBeta_le_one (Λ : Finset Ω) (f : Ω → ℝ) : boundaryBeta Λ f ≤ 1 :=
  min_le_right _ _
/-- If `Λ` is nonempty and `f` takes values in `[0, 1]` on `Λ`, then `α_i ≤ β_i`. -/
theorem boundaryAlpha_le_boundaryBeta_of_mem_Icc {Λ : Finset Ω} (hΛ : Λ.Nonempty) {f : Ω → ℝ}
    (hf : ∀ j ∈ Λ, f j ∈ Set.Icc 0 1) : boundaryAlpha Λ f ≤ boundaryBeta Λ f := by
  have hμ0 := (Finset.le_inf' hΛ f fun j hj ↦ (hf j hj).1).trans (inf'_le_boundaryMean hΛ f)
  have hμ1 := (boundaryMean_le_sup' hΛ f).trans (Finset.sup'_le hΛ f fun j hj ↦ (hf j hj).2)
  have hlo := boundaryLowerMean_le_boundaryMean hΛ f
  have hhi := boundaryMean_le_boundaryUpperMean hΛ f
  rw [boundaryAlpha_def, boundaryBeta_def]
  exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one)
/-- Specialization of `boundaryAlpha_le_boundaryBeta_of_mem_Icc` to `HasUnitDynamicRange f`. -/
theorem HasUnitDynamicRange.boundaryAlpha_le_boundaryBeta {Λ : Finset Ω} {f : Ω → ℝ}
    (hf : HasUnitDynamicRange f) (hΛ : Λ.Nonempty) : boundaryAlpha Λ f ≤ boundaryBeta Λ f :=
  boundaryAlpha_le_boundaryBeta_of_mem_Icc hΛ fun j _ ↦ hasUnitDynamicRange_iff.mp hf j
end TriMeanRange

/-! ### 3. Step (ii): Three-part contrast-stretching thresholding and boundary update -/
section ContrastThreshold
variable {Ω : Type*}

/-- Active boundary slice `{j ∈ Λ | boundaryAlpha Λ f ≤ f j ∧ f j ≤ boundaryBeta Λ f}`. -/
noncomputable def activeRangeSet (Λ : Finset Ω) (f : Ω → ℝ) : Finset Ω :=
  Λ.filter fun j ↦ boundaryAlpha Λ f ≤ f j ∧ f j ≤ boundaryBeta Λ f
/-- Definitional unfolding of `activeRangeSet`. -/
theorem activeRangeSet_def (Λ : Finset Ω) (f : Ω → ℝ) :
    activeRangeSet Λ f =
      Λ.filter fun j ↦ boundaryAlpha Λ f ≤ f j ∧ f j ≤ boundaryBeta Λ f := by rfl
/-- Membership characterization for `activeRangeSet`. -/
@[simp, grind =] theorem mem_activeRangeSet_iff {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω} :
    j ∈ activeRangeSet Λ f ↔ j ∈ Λ ∧ boundaryAlpha Λ f ≤ f j ∧ f j ≤ boundaryBeta Λ f := by
  rw [activeRangeSet_def, Finset.mem_filter]
/-- `activeRangeSet Λ f` is a subset of `Λ`. -/
theorem activeRangeSet_subset (Λ : Finset Ω) (f : Ω → ℝ) : activeRangeSet Λ f ⊆ Λ :=
  Finset.filter_subset _ _
/-- Active minimum `m_i` on `activeRangeSet Λ f` (defaulting to `α_i` when empty). -/
noncomputable def boundaryMin (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  if h : (activeRangeSet Λ f).Nonempty then (activeRangeSet Λ f).inf' h f else boundaryAlpha Λ f
/-- Definitional unfolding of `boundaryMin`. -/
theorem boundaryMin_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryMin Λ f =
      if h : (activeRangeSet Λ f).Nonempty then (activeRangeSet Λ f).inf' h f
      else boundaryAlpha Λ f := by rfl
/-- Evaluation of `boundaryMin` on a nonempty `activeRangeSet Λ f`. -/
theorem boundaryMin_of_nonempty {Λ : Finset Ω} {f : Ω → ℝ} (hs : (activeRangeSet Λ f).Nonempty) :
    boundaryMin Λ f = (activeRangeSet Λ f).inf' hs f := by
  simp only [boundaryMin_def, hs, ↓reduceDIte]
/-- Active maximum `M_i` on `activeRangeSet Λ f` (defaulting to `β_i` when empty). -/
noncomputable def boundaryMax (Λ : Finset Ω) (f : Ω → ℝ) : ℝ :=
  if h : (activeRangeSet Λ f).Nonempty then (activeRangeSet Λ f).sup' h f else boundaryBeta Λ f
/-- Definitional unfolding of `boundaryMax`. -/
theorem boundaryMax_def (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryMax Λ f =
      if h : (activeRangeSet Λ f).Nonempty then (activeRangeSet Λ f).sup' h f
      else boundaryBeta Λ f := by rfl
/-- Evaluation of `boundaryMax` on a nonempty `activeRangeSet Λ f`. -/
theorem boundaryMax_of_nonempty {Λ : Finset Ω} {f : Ω → ℝ} (hs : (activeRangeSet Λ f).Nonempty) :
    boundaryMax Λ f = (activeRangeSet Λ f).sup' hs f := by
  simp only [boundaryMax_def, hs, ↓reduceDIte]

/-- `boundaryAlpha Λ f` never exceeds `boundaryMin Λ f`. -/
theorem boundaryAlpha_le_boundaryMin (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryAlpha Λ f ≤ boundaryMin Λ f := by
  rw [boundaryMin_def]; split_ifs with hs
  · exact Finset.le_inf' hs f fun j hj ↦ (mem_activeRangeSet_iff.mp hj).2.1
  · exact le_rfl
/-- `boundaryMin Λ f` is always nonnegative. -/
theorem boundaryMin_nonneg (Λ : Finset Ω) (f : Ω → ℝ) : 0 ≤ boundaryMin Λ f :=
  (boundaryAlpha_nonneg Λ f).trans (boundaryAlpha_le_boundaryMin Λ f)
/-- `boundaryMax Λ f` never exceeds `boundaryBeta Λ f`. -/
theorem boundaryMax_le_boundaryBeta (Λ : Finset Ω) (f : Ω → ℝ) :
    boundaryMax Λ f ≤ boundaryBeta Λ f := by
  rw [boundaryMax_def]; split_ifs with hs
  · exact Finset.sup'_le hs f fun j hj ↦ (mem_activeRangeSet_iff.mp hj).2.2
  · exact le_rfl
/-- `boundaryMax Λ f` is always at most `1`. -/
theorem boundaryMax_le_one (Λ : Finset Ω) (f : Ω → ℝ) : boundaryMax Λ f ≤ 1 :=
  (boundaryMax_le_boundaryBeta Λ f).trans (boundaryBeta_le_one Λ f)
/-- When `activeRangeSet Λ f` is nonempty, `boundaryMin Λ f ≤ boundaryMax Λ f`. -/
theorem boundaryMin_le_boundaryMax {Λ : Finset Ω} {f : Ω → ℝ}
    (hs : (activeRangeSet Λ f).Nonempty) : boundaryMin Λ f ≤ boundaryMax Λ f := by
  obtain ⟨j, hj⟩ := hs; rw [boundaryMin_of_nonempty ⟨j, hj⟩, boundaryMax_of_nonempty ⟨j, hj⟩]
  exact (Finset.inf'_le f hj).trans (Finset.le_sup' f hj)
/-- Every active boundary pixel has value at least `boundaryMin Λ f`. -/
theorem boundaryMin_le_of_mem_activeRangeSet {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hj : j ∈ activeRangeSet Λ f) : boundaryMin Λ f ≤ f j := by
  rw [boundaryMin_of_nonempty ⟨j, hj⟩]; exact Finset.inf'_le f hj
/-- Every active boundary pixel has value at most `boundaryMax Λ f`. -/
theorem le_boundaryMax_of_mem_activeRangeSet {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hj : j ∈ activeRangeSet Λ f) : f j ≤ boundaryMax Λ f := by
  rw [boundaryMax_of_nonempty ⟨j, hj⟩]; exact Finset.le_sup' f hj
/-- When `activeRangeSet Λ f` is nonempty, some active pixel attains `boundaryMin Λ f`. -/
theorem exists_mem_activeRangeSet_eq_boundaryMin {Λ : Finset Ω} {f : Ω → ℝ}
    (hs : (activeRangeSet Λ f).Nonempty) : ∃ j ∈ activeRangeSet Λ f, f j = boundaryMin Λ f := by
  rw [boundaryMin_of_nonempty hs]
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_inf' hs f; exact ⟨j, hj, hfj.symm⟩
/-- When `activeRangeSet Λ f` is nonempty, some active pixel attains `boundaryMax Λ f`. -/
theorem exists_mem_activeRangeSet_eq_boundaryMax {Λ : Finset Ω} {f : Ω → ℝ}
    (hs : (activeRangeSet Λ f).Nonempty) : ∃ j ∈ activeRangeSet Λ f, f j = boundaryMax Λ f := by
  rw [boundaryMax_of_nonempty hs]
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_sup' hs f; exact ⟨j, hj, hfj.symm⟩

/-- Step (ii) three-part contrast-stretching thresholding operator producing `f^{(i+1/2)}` in
`[0, 1]`, clamping values outside `(m_i, M_i)` to `{0, 1}` (falling back to `{0, 1}` when
`activeRangeSet Λ f` is empty or `m_i = M_i`) and stretching `(m_i, M_i)` linearly. -/
noncomputable def contrastThresholdStep (Λ : Finset Ω) (f : Ω → ℝ) (j : Ω) : ℝ :=
  if (activeRangeSet Λ f).Nonempty then
    if f j ≤ 0 then 0
    else if 1 ≤ f j then 1
    else if boundaryMax Λ f ≤ f j then 1
    else if f j ≤ boundaryMin Λ f then 0
    else (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f)
  else
    if f j ≤ 0 then 0 else if 1 ≤ f j then 1 else if f j ≤ boundaryAlpha Λ f then 0 else 1
/-- Definitional unfolding of `contrastThresholdStep`. -/
theorem contrastThresholdStep_def (Λ : Finset Ω) (f : Ω → ℝ) (j : Ω) :
    contrastThresholdStep Λ f j =
      if (activeRangeSet Λ f).Nonempty then
        if f j ≤ 0 then 0
        else if 1 ≤ f j then 1
        else if boundaryMax Λ f ≤ f j then 1
        else if f j ≤ boundaryMin Λ f then 0
        else (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f)
      else
        if f j ≤ 0 then 0 else if 1 ≤ f j then 1
        else if f j ≤ boundaryAlpha Λ f then 0 else 1 := by rfl

/-- Nonpositive pixel intensities map to `0` under `contrastThresholdStep`. -/
theorem contrastThresholdStep_eq_zero_of_nonpos (Λ : Finset Ω) {f : Ω → ℝ} {j : Ω}
    (hj : f j ≤ 0) : contrastThresholdStep Λ f j = 0 := by
  simp only [contrastThresholdStep_def, hj, ↓reduceIte, ite_self]
/-- Pixel intensities at least `1` map to `1` under `contrastThresholdStep`. -/
theorem contrastThresholdStep_eq_one_of_one_le (Λ : Finset Ω) {f : Ω → ℝ} {j : Ω}
    (hj : 1 ≤ f j) : contrastThresholdStep Λ f j = 1 := by
  have hnot0 : ¬ f j ≤ 0 := by linarith
  simp only [contrastThresholdStep_def, hnot0, hj, ↓reduceIte, ite_self]
/-- When `activeRangeSet Λ f` is nonempty and `m_i < M_i`, pixels with `f j ≤ m_i` map to `0`. -/
theorem contrastThresholdStep_eq_zero_of_le_boundaryMin {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hj : f j ≤ boundaryMin Λ f) : contrastThresholdStep Λ f j = 0 := by
  have hM1 := boundaryMax_le_one Λ f
  simp only [contrastThresholdStep_def, hs, ↓reduceIte]; split_ifs <;> first | rfl | linarith
/-- When `activeRangeSet Λ f` is nonempty and `m_i < M_i`, pixels with `M_i ≤ f j` map to `1`. -/
theorem contrastThresholdStep_eq_one_of_boundaryMax_le {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hj : boundaryMax Λ f ≤ f j) : contrastThresholdStep Λ f j = 1 := by
  have hm0 := boundaryMin_nonneg Λ f
  simp only [contrastThresholdStep_def, hs, ↓reduceIte]; split_ifs <;> first | rfl | linarith
/-- Linear contrast-stretching formula on strictly interior intensities `(m_i, M_i)`. -/
theorem contrastThresholdStep_eq_div_of_btwn {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (h1 : boundaryMin Λ f < f j)
    (h2 : f j < boundaryMax Λ f) :
    contrastThresholdStep Λ f j =
      (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f) := by
  have hm0 := boundaryMin_nonneg Λ f; have hM1 := boundaryMax_le_one Λ f
  simp only [contrastThresholdStep_def, hs, ↓reduceIte]; split_ifs <;> linarith

/-- Exact characterization of pixels mapped strictly into `(0, 1)` by `contrastThresholdStep`. -/
theorem contrastThresholdStep_pos_and_lt_one_iff {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω} :
    0 < contrastThresholdStep Λ f j ∧ contrastThresholdStep Λ f j < 1 ↔
      (activeRangeSet Λ f).Nonempty ∧ boundaryMin Λ f < f j ∧ f j < boundaryMax Λ f := by
  refine ⟨fun ⟨hpos, hlt1⟩ ↦ ?_, fun ⟨hs, h1, h2⟩ ↦ ?_⟩
  · rw [contrastThresholdStep_def] at hpos hlt1
    by_cases hs : (activeRangeSet Λ f).Nonempty
    · simp only [hs, ↓reduceIte] at hpos hlt1
      split_ifs at hpos hlt1 with h0 h1 hM hm <;> try linarith
      exact ⟨hs, not_le.mp hm, not_le.mp hM⟩
    · simp only [hs, ↓reduceIte] at hpos hlt1; split_ifs at hpos hlt1 <;> linarith
  · have hden : 0 < boundaryMax Λ f - boundaryMin Λ f := sub_pos.mpr (h1.trans h2)
    rw [contrastThresholdStep_eq_div_of_btwn hs h1 h2]
    exact ⟨div_pos (sub_pos.mpr h1) hden, (div_lt_one hden).mpr (sub_lt_sub_right h2 _)⟩
/-- Every value produced by `contrastThresholdStep` lies in `[0, 1]`. -/
theorem contrastThresholdStep_mem_Icc (Λ : Finset Ω) (f : Ω → ℝ) (j : Ω) :
    contrastThresholdStep Λ f j ∈ Set.Icc 0 1 := by
  rw [contrastThresholdStep_def]
  split_ifs with hs h0 h1 hM hm <;>
    try first | exact ⟨le_rfl, zero_le_one⟩ | exact ⟨zero_le_one, le_rfl⟩
  have hden : 0 < boundaryMax Λ f - boundaryMin Λ f :=
    sub_pos.mpr ((not_le.mp hm).trans (not_le.mp hM))
  exact ⟨le_of_lt (div_pos (sub_pos.mpr (not_le.mp hm)) hden),
    le_of_lt ((div_lt_one hden).mpr (sub_lt_sub_right (not_le.mp hM) _))⟩
/-- `contrastThresholdStep Λ f` always has unit dynamic range `[0, 1]`. -/
theorem hasUnitDynamicRange_contrastThresholdStep (Λ : Finset Ω) (f : Ω → ℝ) :
    HasUnitDynamicRange (contrastThresholdStep Λ f) :=
  hasUnitDynamicRange_iff.mpr (contrastThresholdStep_mem_Icc Λ f)

/-- In the non-degenerate case `m_i < M_i`, pixels at or below `α_i` map to `0`. -/
theorem contrastThresholdStep_eq_zero_of_le_boundaryAlpha {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hj : f j ≤ boundaryAlpha Λ f) : contrastThresholdStep Λ f j = 0 :=
  contrastThresholdStep_eq_zero_of_le_boundaryMin hs hlt
    (hj.trans (boundaryAlpha_le_boundaryMin Λ f))
/-- In the non-degenerate case `m_i < M_i`, pixels at or above `β_i` map to `1`. -/
theorem contrastThresholdStep_eq_one_of_boundaryBeta_le {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hj : boundaryBeta Λ f ≤ f j) : contrastThresholdStep Λ f j = 1 :=
  contrastThresholdStep_eq_one_of_boundaryMax_le hs hlt
    ((boundaryMax_le_boundaryBeta Λ f).trans hj)
/-- In the non-degenerate case `m_i < M_i`, `contrastThresholdStep` agrees with the linear
contrast-stretching ratio `(f j - m_i) / (M_i - m_i)` on every `j ∈ Λ` with `α_i ≤ f j ≤ β_i`. -/
theorem contrastThresholdStep_eq_div_of_mem_activeRange {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hjΛ : j ∈ Λ) (hα : boundaryAlpha Λ f ≤ f j) (hβ : f j ≤ boundaryBeta Λ f) :
    contrastThresholdStep Λ f j =
      (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f) := by
  have hjact : j ∈ activeRangeSet Λ f := mem_activeRangeSet_iff.mpr ⟨hjΛ, hα, hβ⟩
  rcases eq_or_lt_of_le (boundaryMin_le_of_mem_activeRangeSet hjact) with hmeq | hmlt
  · rw [contrastThresholdStep_eq_zero_of_le_boundaryMin hs hlt (le_of_eq hmeq.symm), ← hmeq,
      sub_self, zero_div]
  · rcases eq_or_lt_of_le (le_boundaryMax_of_mem_activeRangeSet hjact) with hMeq | hMlt
    · rw [contrastThresholdStep_eq_one_of_boundaryMax_le hs hlt (le_of_eq hMeq.symm), hMeq,
        div_self (sub_ne_zero.mpr (ne_of_gt hlt))]
    · exact contrastThresholdStep_eq_div_of_btwn hs hmlt hMlt
/-- When all exterior pixels `k ∉ Λ` satisfy `f k ≤ 0 ∨ 1 ≤ f k` and `m_i < M_i`, every pixel in
`Ω` with `α_i < f j < β_i` belongs to `Λ` and satisfies the linear contrast-stretching formula. -/
theorem contrastThresholdStep_eq_div_of_outside_extreme {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω}
    (hs : (activeRangeSet Λ f).Nonempty) (hlt : boundaryMin Λ f < boundaryMax Λ f)
    (hext : ∀ k ∉ Λ, f k ≤ 0 ∨ 1 ≤ f k) (hα : boundaryAlpha Λ f < f j)
    (hβ : f j < boundaryBeta Λ f) :
    contrastThresholdStep Λ f j =
      (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f) := by
  have hjΛ : j ∈ Λ := by
    by_contra hjnot; rcases hext j hjnot with hj0 | hj1
    · linarith [boundaryAlpha_nonneg Λ f]
    · linarith [boundaryBeta_le_one Λ f]
  exact contrastThresholdStep_eq_div_of_mem_activeRange hs hlt hjΛ (le_of_lt hα) (le_of_lt hβ)
/-- If either `activeRangeSet Λ f` is empty or `boundaryMax Λ f ≤ boundaryMin Λ f`, then
`contrastThresholdStep Λ f` is a binary image. -/
theorem isBinaryImage_contrastThresholdStep_of_degenerate {Λ : Finset Ω} {f : Ω → ℝ}
    (hdeg : ¬ (activeRangeSet Λ f).Nonempty ∨ boundaryMax Λ f ≤ boundaryMin Λ f) :
    IsBinaryImage (contrastThresholdStep Λ f) := by
  rw [isBinaryImage_iff]; intro j; obtain ⟨h0, h1⟩ := contrastThresholdStep_mem_Icc Λ f j
  refine (eq_or_lt_of_le h0).elim (fun h0eq ↦ Or.inl h0eq.symm) fun h0lt ↦
    (eq_or_lt_of_le h1).elim Or.inr fun h1lt ↦ ?_
  obtain ⟨hs, hm, hM⟩ := contrastThresholdStep_pos_and_lt_one_iff.mp ⟨h0lt, h1lt⟩
  exact hdeg.elim (fun hns ↦ False.elim (hns hs)) fun hle ↦ by linarith
end ContrastThreshold

section NextBoundarySet
variable {Ω : Type*} [Fintype Ω]

/-- Next candidate boundary set `Λ^{(i+1)} = {j ∈ Ω | 0 < f^{(i+1/2)}_j < 1}`. -/
noncomputable def nextBoundarySet (Λ : Finset Ω) (f : Ω → ℝ) : Finset Ω :=
  Finset.univ.filter fun j ↦ 0 < contrastThresholdStep Λ f j ∧ contrastThresholdStep Λ f j < 1
/-- Definitional unfolding of `nextBoundarySet`. -/
theorem nextBoundarySet_def (Λ : Finset Ω) (f : Ω → ℝ) :
    nextBoundarySet Λ f =
      Finset.univ.filter fun j ↦
        0 < contrastThresholdStep Λ f j ∧ contrastThresholdStep Λ f j < 1 := by rfl
/-- Membership characterization for `nextBoundarySet`. -/
@[simp, grind =] theorem mem_nextBoundarySet_iff {Λ : Finset Ω} {f : Ω → ℝ} {j : Ω} :
    j ∈ nextBoundarySet Λ f ↔
      0 < contrastThresholdStep Λ f j ∧ contrastThresholdStep Λ f j < 1 := by
  simp [nextBoundarySet_def]
/-- Stopping criterion equivalence: `contrastThresholdStep Λ f` is a binary image if and only if
`nextBoundarySet Λ f` is empty. -/
theorem isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty
    (Λ : Finset Ω) (f : Ω → ℝ) :
    IsBinaryImage (contrastThresholdStep Λ f) ↔ nextBoundarySet Λ f = ∅ := by
  rw [isBinaryImage_iff, Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun j ↦ ?_; rw [mem_nextBoundarySet_iff]
  obtain ⟨h0, h1⟩ := contrastThresholdStep_mem_Icc Λ f j
  refine ⟨by rintro (hj0 | hj1) ⟨hp, hq⟩ <;> linarith, fun hnot ↦ ?_⟩
  exact (eq_or_lt_of_le h0).elim (fun hj0 ↦ Or.inl hj0.symm) fun hp ↦
    (eq_or_lt_of_le h1).elim Or.inr fun hq ↦ False.elim (hnot ⟨hp, hq⟩)
/-- Whenever all pixels outside `Λ` satisfy `f j ≤ 0 ∨ 1 ≤ f j`, `nextBoundarySet Λ f ⊆ Λ`. -/
theorem nextBoundarySet_subset_of_outside_extreme {Λ : Finset Ω} {f : Ω → ℝ}
    (hext : ∀ j ∉ Λ, f j ≤ 0 ∨ 1 ≤ f j) : nextBoundarySet Λ f ⊆ Λ := by
  intro j hj
  obtain ⟨_, hm, hM⟩ := contrastThresholdStep_pos_and_lt_one_iff.mp (mem_nextBoundarySet_iff.mp hj)
  by_contra hjnot; rcases hext j hjnot with hj0 | hj1
  · linarith [boundaryMin_nonneg Λ f]
  · linarith [boundaryMax_le_one Λ f]
/-- Specialization of `nextBoundarySet_subset_of_outside_extreme` when exterior pixels take binary
values `0` or `1`. -/
theorem nextBoundarySet_subset_of_outside_binary {Λ : Finset Ω} {f : Ω → ℝ}
    (hext : ∀ j ∉ Λ, f j = 0 ∨ f j = 1) : nextBoundarySet Λ f ⊆ Λ :=
  nextBoundarySet_subset_of_outside_extreme fun j hj ↦
    (hext j hj).imp le_of_eq fun h1 ↦ le_of_eq h1.symm

private lemma card_nextBoundarySet_add_two_le_of_subset {Λ T : Finset Ω} {f : Ω → ℝ}
    (hN : nextBoundarySet Λ f ⊆ T) (hΛ : Λ ⊆ T)
    (hnb : ¬ IsBinaryImage (contrastThresholdStep Λ f)) :
    (nextBoundarySet Λ f).card + 2 ≤ T.card := by
  classical
  obtain ⟨j₀, hj₀⟩ : (nextBoundarySet Λ f).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
    hnb ((isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty Λ f).mpr he)
  obtain ⟨hs, h1, h2⟩ :=
    contrastThresholdStep_pos_and_lt_one_iff.mp (mem_nextBoundarySet_iff.mp hj₀)
  obtain ⟨jMin, hjMinAct, hfjMin⟩ := exists_mem_activeRangeSet_eq_boundaryMin hs
  obtain ⟨jMax, hjMaxAct, hfjMax⟩ := exists_mem_activeRangeSet_eq_boundaryMax hs
  have hjne : jMin ≠ jMax := by rintro rfl; linarith
  have hjMinNot : jMin ∉ nextBoundarySet Λ f := by
    rw [mem_nextBoundarySet_iff, contrastThresholdStep_pos_and_lt_one_iff]
    rintro ⟨_, hlt, _⟩; linarith
  have hjMaxNot : jMax ∉ nextBoundarySet Λ f := by
    rw [mem_nextBoundarySet_iff, contrastThresholdStep_pos_and_lt_one_iff]
    rintro ⟨_, _, hlt⟩; linarith
  have hdisj : Disjoint (nextBoundarySet Λ f) ({jMin, jMax} : Finset Ω) :=
    Finset.disjoint_insert_right.mpr ⟨hjMinNot, Finset.disjoint_singleton_right.mpr hjMaxNot⟩
  rw [← Finset.card_pair hjne, ← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card (Finset.union_subset hN fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hΛ (activeRangeSet_subset Λ f hjMinAct)
  · exact Finset.mem_singleton.mp hx' ▸ hΛ (activeRangeSet_subset Λ f hjMaxAct)

/-- Global cardinality bound: whenever `contrastThresholdStep Λ f` is not binary, at least two
distinct pixels in `Λ` are excluded from `nextBoundarySet Λ f`, so
`(nextBoundarySet Λ f).card + 2 ≤ Fintype.card Ω`. -/
theorem card_nextBoundarySet_add_two_le_card_univ {Λ : Finset Ω} {f : Ω → ℝ}
    (hnb : ¬ IsBinaryImage (contrastThresholdStep Λ f)) :
    (nextBoundarySet Λ f).card + 2 ≤ Fintype.card Ω := by
  rw [← Finset.card_univ]
  exact card_nextBoundarySet_add_two_le_of_subset (Finset.subset_univ _) (Finset.subset_univ _) hnb
/-- Monotone step cardinality drop: when all exterior pixels `j ∉ Λ` satisfy `f j ≤ 0 ∨ 1 ≤ f j`
and `contrastThresholdStep Λ f` is not binary, `(nextBoundarySet Λ f).card + 2 ≤ Λ.card`. -/
theorem card_nextBoundarySet_add_two_le_card {Λ : Finset Ω} {f : Ω → ℝ}
    (hext : ∀ j ∉ Λ, f j ≤ 0 ∨ 1 ≤ f j) (hnb : ¬ IsBinaryImage (contrastThresholdStep Λ f)) :
    (nextBoundarySet Λ f).card + 2 ≤ Λ.card :=
  card_nextBoundarySet_add_two_le_of_subset
    (nextBoundarySet_subset_of_outside_extreme hext) Finset.Subset.rfl hnb
/-- Strict boundary-set cardinality decrease `(nextBoundarySet Λ f).card < Λ.card` when exterior
pixels satisfy `f j ≤ 0 ∨ 1 ≤ f j` and `contrastThresholdStep Λ f` is not binary. -/
theorem card_nextBoundarySet_lt_card {Λ : Finset Ω} {f : Ω → ℝ}
    (hext : ∀ j ∉ Λ, f j ≤ 0 ∨ 1 ≤ f j) (hnb : ¬ IsBinaryImage (contrastThresholdStep Λ f)) :
    (nextBoundarySet Λ f).card < Λ.card := by
  have h := card_nextBoundarySet_add_two_le_card hext hnb; omega
end NextBoundarySet

/-! ### 4. Concrete 2D grid counterexamples for compiled-source discrepancies -/
section DiscrepancyCounterexamples

/-- Literal Step (ii) piecewise formula from the compiled source, stretching every pixel with
`α_i < f j < β_i` by `(f j - m_i) / (M_i - m_i)` without clamping to `[m_i, M_i]`. -/
noncomputable def literalPaperThresholdStep {Ω : Type*} (Λ : Finset Ω) (f : Ω → ℝ) (j : Ω) : ℝ :=
  if f j ≤ boundaryAlpha Λ f then 0
  else if boundaryBeta Λ f ≤ f j then 1
  else (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f)
/-- Definitional unfolding of `literalPaperThresholdStep`. -/
theorem literalPaperThresholdStep_def {Ω : Type*} (Λ : Finset Ω) (f : Ω → ℝ) (j : Ω) :
    literalPaperThresholdStep Λ f j =
      if f j ≤ boundaryAlpha Λ f then 0
      else if boundaryBeta Λ f ≤ f j then 1
      else (f j - boundaryMin Λ f) / (boundaryMax Λ f - boundaryMin Λ f) := by rfl
/-- When `m_i < M_i` and all exterior pixels satisfy `f k ≤ 0 ∨ 1 ≤ f k` (in particular on every
step `i ≥ 1`), `literalPaperThresholdStep Λ f` agrees pointwise with `contrastThresholdStep`. -/
theorem literalPaperThresholdStep_eq_contrastThresholdStep_of_outside_extreme {Ω : Type*}
    {Λ : Finset Ω} {f : Ω → ℝ} (hs : (activeRangeSet Λ f).Nonempty)
    (hlt : boundaryMin Λ f < boundaryMax Λ f) (hext : ∀ k ∉ Λ, f k ≤ 0 ∨ 1 ≤ f k) (j : Ω) :
    literalPaperThresholdStep Λ f j = contrastThresholdStep Λ f j := by
  rw [literalPaperThresholdStep_def]; split_ifs with hα hβ
  · exact (contrastThresholdStep_eq_zero_of_le_boundaryAlpha hs hlt hα).symm
  · exact (contrastThresholdStep_eq_one_of_boundaryBeta_le hs hlt hβ).symm
  · exact (contrastThresholdStep_eq_div_of_outside_extreme hs hlt hext
      (not_le.mp hα) (not_le.mp hβ)).symm
/-- When `m_i < M_i`, `α_i = m_i`, and `M_i = β_i`, `literalPaperThresholdStep Λ f` agrees with
`contrastThresholdStep Λ f` on all of `Ω`. -/
theorem literalPaperThresholdStep_eq_contrastThresholdStep_of_endpoints_eq {Ω : Type*}
    {Λ : Finset Ω} {f : Ω → ℝ} (hs : (activeRangeSet Λ f).Nonempty)
    (hlt : boundaryMin Λ f < boundaryMax Λ f) (hα : boundaryAlpha Λ f = boundaryMin Λ f)
    (hβ : boundaryMax Λ f = boundaryBeta Λ f) :
    literalPaperThresholdStep Λ f = contrastThresholdStep Λ f := by
  ext j; rw [literalPaperThresholdStep_def]; split_ifs with hjα hjβ
  · exact (contrastThresholdStep_eq_zero_of_le_boundaryMin hs hlt (hα ▸ hjα)).symm
  · exact (contrastThresholdStep_eq_one_of_boundaryMax_le hs hlt (hβ.symm ▸ hjβ)).symm
  · exact (contrastThresholdStep_eq_div_of_btwn hs (hα ▸ not_le.mp hjα)
      (hβ.symm ▸ not_le.mp hjβ)).symm

private lemma boundaryMean_univ_product {m nc : ℕ} (S : Finset (Fin nc)) (v : Fin nc → ℝ) :
    boundaryMean ((Finset.univ : Finset (Fin (m + 1))) ×ˢ S)
      (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = boundaryMean S v := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [boundaryMean_def, boundaryMean_def, Finset.sum_product, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, Nat.cast_mul]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_mul_left _ _ hm]

private lemma col_profile_stats {m nc : ℕ} {ε μ α β m₀ M₀ : ℝ} {v : Fin nc → ℝ}
    {C₀ Clo Chi Cact : Finset (Fin nc)} {cMin cMax : Fin nc}
    (hC₀ : (Finset.univ.filter fun c : Fin nc ↦ ε ≤ |v (gridStepNext c) - v c|) = C₀)
    (hμ : (∑ c ∈ C₀, v c) / (C₀.card : ℝ) = μ)
    (hClo : (C₀.filter fun c ↦ v c ≤ μ) = Clo) (hChi : (C₀.filter fun c ↦ μ ≤ v c) = Chi)
    (hα : max ((μ + (∑ c ∈ Clo, v c) / (Clo.card : ℝ)) / 2) 0 = α)
    (hβ : min ((μ + (∑ c ∈ Chi, v c) / (Chi.card : ℝ)) / 2) 1 = β)
    (hCact : (C₀.filter fun c ↦ α ≤ v c ∧ v c ≤ β) = Cact)
    (hcMin : cMin ∈ Cact) (hvMin : v cMin = m₀) (hleMin : ∀ c ∈ Cact, m₀ ≤ v c)
    (hcMax : cMax ∈ Cact) (hvMax : v cMax = M₀) (hleMax : ∀ c ∈ Cact, v c ≤ M₀) :
    let f : Fin (m + 1) × Fin nc → ℝ := fun p ↦ v p.2
    let Λ₀ := initialBoundarySet2D ε f
    Λ₀ = Finset.univ ×ˢ C₀ ∧ boundaryAlpha Λ₀ f = α ∧ boundaryBeta Λ₀ f = β ∧
      activeRangeSet Λ₀ f = Finset.univ ×ˢ Cact ∧
      boundaryMin Λ₀ f = m₀ ∧ boundaryMax Λ₀ f = M₀ := by
  dsimp only
  have hΛ : initialBoundarySet2D ε (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = Finset.univ ×ˢ C₀ := by
    rw [← hC₀]; ext ⟨r, c⟩; simp [discreteGradL1Norm2D_def]
  have hμ2 : boundaryMean (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = μ := by
    rw [boundaryMean_univ_product, boundaryMean_def, hμ]
  have hlo2 : lowerMeanSublevel (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) =
      Finset.univ ×ˢ Clo := by rw [← hClo]; ext ⟨_, c⟩; simp [hμ2]
  have hhi2 : upperMeanSuperlevel (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) =
      Finset.univ ×ˢ Chi := by rw [← hChi]; ext ⟨_, c⟩; simp [hμ2]
  have hα2 : boundaryAlpha (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = α := by
    rw [boundaryAlpha_def, hμ2, boundaryLowerMean_def, hlo2, ← boundaryMean_def,
      boundaryMean_univ_product, boundaryMean_def, hα]
  have hβ2 : boundaryBeta (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = β := by
    rw [boundaryBeta_def, hμ2, boundaryUpperMean_def, hhi2, ← boundaryMean_def,
      boundaryMean_univ_product, boundaryMean_def, hβ]
  have hact2 : activeRangeSet (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) =
      Finset.univ ×ˢ Cact := by rw [← hCact]; ext ⟨_, c⟩; simp [hα2, hβ2]
  have hpMin : ((0 : Fin (m + 1)), cMin) ∈
      activeRangeSet (Finset.univ ×ˢ C₀) (fun p ↦ v p.2) := by
    rw [hact2]; exact Finset.mem_product.mpr ⟨Finset.mem_univ 0, hcMin⟩
  have hpMax : ((0 : Fin (m + 1)), cMax) ∈
      activeRangeSet (Finset.univ ×ˢ C₀) (fun p ↦ v p.2) := by
    rw [hact2]; exact Finset.mem_product.mpr ⟨Finset.mem_univ 0, hcMax⟩
  have hm2 : boundaryMin (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = m₀ := by
    rw [boundaryMin_of_nonempty ⟨(0, cMin), hpMin⟩]
    refine le_antisymm (hvMin ▸ Finset.inf'_le (fun p : Fin (m + 1) × Fin nc ↦ v p.2) hpMin)
      (Finset.le_inf' _ _ fun ⟨_, c⟩ hc ↦ ?_)
    rw [hact2] at hc; exact hleMin c (Finset.mem_product.mp hc).2
  have hM2 : boundaryMax (Finset.univ ×ˢ C₀) (fun p : Fin (m + 1) × Fin nc ↦ v p.2) = M₀ := by
    rw [boundaryMax_of_nonempty ⟨(0, cMax), hpMax⟩]
    refine le_antisymm (Finset.sup'_le _ _ fun ⟨_, c⟩ hc ↦ ?_)
      (hvMax ▸ Finset.le_sup' (fun p : Fin (m + 1) × Fin nc ↦ v p.2) hpMax)
    rw [hact2] at hc; exact hleMax c (Finset.mem_product.mp hc).2
  rw [hΛ]; exact ⟨rfl, hα2, hβ2, hact2, hm2, hM2⟩

/-- Genuine `3 × 4` 2D image `[0, 1/2, 1, 0]` across columns witnessing `m_0 = M_0 = 1/2` on a
nonempty active boundary slice at the 2D gradient threshold `ε = 3 / 1000`. -/
noncomputable def degenerateStretchImage2D (p : Fin 3 × Fin 4) : ℝ := ![0, 1 / 2, 1, 0] p.2
/-- Definitional unfolding of `degenerateStretchImage2D`. -/
theorem degenerateStretchImage2D_def (p : Fin 3 × Fin 4) :
    degenerateStretchImage2D p = ![0, 1 / 2, 1, 0] p.2 := by rfl
/-- Discrepancy 1A witness: at `ε = 3 / 1000`, `degenerateStretchImage2D` has dynamic range
`[0, 1]`, attains `0` and `1`, has a nonempty boundary set containing a pixel strictly inside
`(α_0, β_0) = (3/8, 5/8)`, and satisfies `m_0 = 1/2 = M_0` (`M_0 - m_0 = 0`). -/
theorem degenerateStretchImage2D_discrepancy :
    let Λ₀ := initialBoundarySet2D (3 / 1000) degenerateStretchImage2D
    HasUnitDynamicRange degenerateStretchImage2D ∧
      (∃ p, degenerateStretchImage2D p = 0) ∧ (∃ p, degenerateStretchImage2D p = 1) ∧
      Λ₀.Nonempty ∧
      (∃ p ∈ Λ₀, boundaryAlpha Λ₀ degenerateStretchImage2D < degenerateStretchImage2D p ∧
        degenerateStretchImage2D p < boundaryBeta Λ₀ degenerateStretchImage2D) ∧
      (activeRangeSet Λ₀ degenerateStretchImage2D).Nonempty ∧
      boundaryMin Λ₀ degenerateStretchImage2D = 1 / 2 ∧
      boundaryMax Λ₀ degenerateStretchImage2D = 1 / 2 := by
  let v : Fin 4 → ℝ := ![0, 1 / 2, 1, 0]
  have hf : degenerateStretchImage2D = fun p : Fin 3 × Fin 4 ↦ v p.2 :=
    funext degenerateStretchImage2D_def
  obtain ⟨hΛ, hα, hβ, hact, hm, hM⟩ := col_profile_stats (m := 2) (ε := 3 / 1000) (v := v)
    (C₀ := {0, 1, 2}) (Clo := {0, 1}) (Chi := {1, 2}) (Cact := {1}) (cMin := 1) (cMax := 1)
    (μ := 1 / 2) (α := 3 / 8) (β := 5 / 8) (m₀ := 1 / 2) (M₀ := 1 / 2)
    (by ext c; fin_cases c <;> simp [v, gridStepNext_def] <;> norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v]; norm_num) (by ext c; fin_cases c <;> simp [v]; norm_num)
    (by simp [v]; norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by simp) (by simp [v]) (fun c hc ↦ by rw [Finset.mem_singleton.mp hc]; simp [v])
    (by simp) (by simp [v]) (fun c hc ↦ by rw [Finset.mem_singleton.mp hc]; simp [v])
  dsimp only; rw [hf, hα, hβ, hact, hm, hM, hΛ]
  refine ⟨?_, ⟨(0, 0), by simp [v]⟩, ⟨(0, 2), by simp [v]⟩, ⟨(0, 0), by simp⟩,
    ⟨(0, 1), by simp, by simp [v]; norm_num⟩, ⟨(0, 1), by simp⟩, rfl, rfl⟩
  rw [hasUnitDynamicRange_iff]; intro ⟨_, c⟩; fin_cases c <;> simp [v]; norm_num

/-- Genuine `3 × 13` 2D image witnessing an exterior low-gradient peak at column `4` (`f = 2/5`)
lying strictly inside `(α_0, m_0) = (29/80, 9/20)` when `m_0 = 9/20 < 11/20 = M_0`. -/
noncomputable def outOfBoundsStretchImage2D (p : Fin 3 × Fin 13) : ℝ :=
  ![0, 1 / 10, 2 / 10, 3 / 10, 2 / 5, 3 / 10, 2 / 10, 1 / 10, 0, 9 / 20, 1, 11 / 20, 0] p.2
/-- Definitional unfolding of `outOfBoundsStretchImage2D`. -/
theorem outOfBoundsStretchImage2D_def (p : Fin 3 × Fin 13) :
    outOfBoundsStretchImage2D p =
      ![0, 1 / 10, 2 / 10, 3 / 10, 2 / 5, 3 / 10, 2 / 10, 1 / 10, 0, 9 / 20, 1, 11 / 20, 0]
        p.2 := by rfl
/-- Discrepancy 1B witness: at `ε = 3 / 20`, `outOfBoundsStretchImage2D` has unit dynamic range
`[0, 1]`, attains `0` and `1`, satisfies `m_0 = 9 / 20 < 11 / 20 = M_0` (no division by zero),
produces `-1 / 2` at `(0, 4)` under `literalPaperThresholdStep` (non-binary), yet has empty
open-interval set `{p | 0 < f^{(1/2)}_p < 1} = ∅`. -/
theorem outOfBoundsStretchImage2D_discrepancy :
    let Λ₀ := initialBoundarySet2D (3 / 20) outOfBoundsStretchImage2D
    HasUnitDynamicRange outOfBoundsStretchImage2D ∧
      (∃ p, outOfBoundsStretchImage2D p = 0) ∧ (∃ p, outOfBoundsStretchImage2D p = 1) ∧
      Λ₀.Nonempty ∧
      boundaryMin Λ₀ outOfBoundsStretchImage2D < boundaryMax Λ₀ outOfBoundsStretchImage2D ∧
      literalPaperThresholdStep Λ₀ outOfBoundsStretchImage2D (0, 4) = -1 / 2 ∧
      ¬ IsBinaryImage (literalPaperThresholdStep Λ₀ outOfBoundsStretchImage2D) ∧
      Finset.univ.filter (fun p ↦
        0 < literalPaperThresholdStep Λ₀ outOfBoundsStretchImage2D p ∧
          literalPaperThresholdStep Λ₀ outOfBoundsStretchImage2D p < 1) = ∅ := by
  let v : Fin 13 → ℝ :=
    ![0, 1 / 10, 2 / 10, 3 / 10, 2 / 5, 3 / 10, 2 / 10, 1 / 10, 0, 9 / 20, 1, 11 / 20, 0]
  have hf : outOfBoundsStretchImage2D = fun p : Fin 3 × Fin 13 ↦ v p.2 :=
    funext outOfBoundsStretchImage2D_def
  obtain ⟨hΛ, hα, hβ, -, hm, hM⟩ := col_profile_stats (m := 2) (ε := 3 / 20) (v := v)
    (C₀ := {8, 9, 10, 11}) (Clo := {8, 9}) (Chi := {10, 11}) (Cact := {9, 11})
    (cMin := 9) (cMax := 11) (μ := 1 / 2) (α := 29 / 80) (β := 51 / 80)
    (m₀ := 9 / 20) (M₀ := 11 / 20)
    (by ext c; fin_cases c <;> simp [v, gridStepNext_def] <;> norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by simp [v]; norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by simp) (by simp [v]) (fun c hc ↦ by fin_cases c <;> simp_all [v]; norm_num)
    (by simp) (by simp [v]) (fun c hc ↦ by fin_cases c <;> simp_all [v]; norm_num)
  dsimp only; rw [hf]
  have hval4 :
      literalPaperThresholdStep (initialBoundarySet2D (3 / 20) fun p : Fin 3 × Fin 13 ↦ v p.2)
        (fun p ↦ v p.2) (0, 4) = -1 / 2 := by
    rw [literalPaperThresholdStep_def, hα, hβ, hm, hM]; simp [v]; norm_num
  refine ⟨?_, ⟨(0, 0), by simp [v]⟩, ⟨(0, 10), by simp [v]⟩, ⟨(0, 8), by rw [hΛ]; simp⟩,
    by rw [hm, hM]; norm_num, hval4, ?_, ?_⟩
  · rw [hasUnitDynamicRange_iff]; intro ⟨_, c⟩; fin_cases c <;> simp [v] <;> norm_num
  · rw [isBinaryImage_iff]; intro hbin; rcases hbin (0, 4) with h0 | h1 <;> linarith [hval4]
  · ext ⟨_, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      literalPaperThresholdStep_def, hα, hβ, hm, hM]
    fin_cases c <;> simp [v] <;> norm_num

/-- Genuine `3 × 13` 2D image witnessing initial-step candidate-boundary growth
`|Λ^{(0)}| = 15 < 24 = |Λ^{(1)}|` at the 2D gradient threshold `ε = 3 / 1000`. -/
noncomputable def nonMonotoneStepZeroImage2D (p : Fin 3 × Fin 13) : ℝ :=
  ![0, 2 / 5, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 3 / 5, 1, 0] p.2
/-- Definitional unfolding of `nonMonotoneStepZeroImage2D`. -/
theorem nonMonotoneStepZeroImage2D_def (p : Fin 3 × Fin 13) :
    nonMonotoneStepZeroImage2D p =
      ![0, 2 / 5, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 3 / 5, 1, 0] p.2 := by
  rfl
/-- Discrepancy 2 witness: at `ε = 3 / 1000`, `nonMonotoneStepZeroImage2D` has unit dynamic range
`[0, 1]`, attains `0` and `1`, satisfies `α_0 = m_0 = 2 / 5 < 3 / 5 = M_0 = β_0` (so
`literalPaperThresholdStep` and `contrastThresholdStep` agree identically on all of
`Fin 3 × Fin 13`), yet `|Λ^{(0)}| = 15 < 24 = |Λ^{(1)}|`. -/
theorem nonMonotoneStepZeroImage2D_discrepancy :
    let Λ₀ := initialBoundarySet2D (3 / 1000) nonMonotoneStepZeroImage2D
    HasUnitDynamicRange nonMonotoneStepZeroImage2D ∧
      (∃ p, nonMonotoneStepZeroImage2D p = 0) ∧ (∃ p, nonMonotoneStepZeroImage2D p = 1) ∧
      Λ₀.Nonempty ∧
      boundaryAlpha Λ₀ nonMonotoneStepZeroImage2D = 2 / 5 ∧
      boundaryMin Λ₀ nonMonotoneStepZeroImage2D = 2 / 5 ∧
      boundaryMax Λ₀ nonMonotoneStepZeroImage2D = 3 / 5 ∧
      boundaryBeta Λ₀ nonMonotoneStepZeroImage2D = 3 / 5 ∧
      literalPaperThresholdStep Λ₀ nonMonotoneStepZeroImage2D =
        contrastThresholdStep Λ₀ nonMonotoneStepZeroImage2D ∧
      Λ₀.card = 15 ∧ (nextBoundarySet Λ₀ nonMonotoneStepZeroImage2D).card = 24 ∧
      Λ₀.card < (nextBoundarySet Λ₀ nonMonotoneStepZeroImage2D).card := by
  let v : Fin 13 → ℝ :=
    ![0, 2 / 5, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 3 / 5, 1, 0]
  have hf : nonMonotoneStepZeroImage2D = fun p : Fin 3 × Fin 13 ↦ v p.2 :=
    funext nonMonotoneStepZeroImage2D_def
  obtain ⟨hΛ, hα, hβ, hact, hm, hM⟩ := col_profile_stats (m := 2) (ε := 3 / 1000) (v := v)
    (C₀ := {0, 1, 9, 10, 11}) (Clo := {0, 1, 9}) (Chi := {9, 10, 11}) (Cact := {1, 9, 10})
    (cMin := 1) (cMax := 10) (μ := 1 / 2) (α := 2 / 5) (β := 3 / 5) (m₀ := 2 / 5) (M₀ := 3 / 5)
    (by ext c; fin_cases c <;> simp [v, gridStepNext_def] <;> norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by simp [v]; norm_num) (by simp [v]; norm_num)
    (by ext c; fin_cases c <;> simp [v] <;> norm_num)
    (by simp) (by simp [v]) (fun c hc ↦ by fin_cases c <;> simp_all [v] <;> norm_num)
    (by simp) (by simp [v]) (fun c hc ↦ by fin_cases c <;> simp_all [v] <;> norm_num)
  dsimp only; rw [hf]
  have hs : (activeRangeSet (initialBoundarySet2D (3 / 1000) fun p : Fin 3 × Fin 13 ↦ v p.2)
      (fun p ↦ v p.2)).Nonempty := ⟨(0, 1), by rw [hact]; simp⟩
  have hnext :
      nextBoundarySet (initialBoundarySet2D (3 / 1000) fun p : Fin 3 × Fin 13 ↦ v p.2)
        (fun p ↦ v p.2) = Finset.univ ×ˢ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 13)) := by
    ext ⟨_, c⟩
    rw [mem_nextBoundarySet_iff, contrastThresholdStep_pos_and_lt_one_iff, hact, hm, hM,
      Finset.mem_product]
    fin_cases c <;> simp [v] <;> norm_num
  have hcard0 :
      (initialBoundarySet2D (3 / 1000) fun p : Fin 3 × Fin 13 ↦ v p.2).card = 15 := by
    rw [hΛ, Finset.card_product, Finset.card_univ, Fintype.card_fin]; simp
  have hcard1 :
      (nextBoundarySet (initialBoundarySet2D (3 / 1000) fun p : Fin 3 × Fin 13 ↦ v p.2)
        fun p ↦ v p.2).card = 24 := by
    rw [hnext, Finset.card_product, Finset.card_univ, Fintype.card_fin]; simp
  refine ⟨?_, ⟨(0, 0), by simp [v]⟩, ⟨(0, 11), by simp [v]⟩, ⟨(0, 0), by rw [hΛ]; simp⟩,
    hα, hm, hM, hβ,
    literalPaperThresholdStep_eq_contrastThresholdStep_of_endpoints_eq hs
      (by linarith) (by linarith) (by linarith),
    hcard0, hcard1, by omega⟩
  rw [hasUnitDynamicRange_iff]; intro ⟨_, c⟩; fin_cases c <;> simp [v] <;> norm_num

end DiscrepancyCounterexamples
end Papers.arxiv_1109_0217
