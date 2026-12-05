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

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign

/-!
# Tight-Frame Analysis Transforms, Separable Filter Banks, and Shrinkage Iteration

Formalization of general tight-frame forward transforms (perfect reconstruction, Parseval norm
preservation, and overcomplete range-projection redundancy), block-stacked and separable Kronecker
filter-bank operators, coordinatewise soft thresholding, weighted $\ell_1$-penalized proximal
optimality, and the generic two-step tight-frame shrinkage iteration from Section II of Xiaohao Cai,
Raymond Chan, Serena Morigi, and Fiorella Sgallari, *"Vessel Segmentation in Medical Imaging Using
a Tight-Frame Based Algorithm"*, `arXiv:1109.0217v1`.

## Main declarations

* `Papers.arxiv_1109_0217.IsTightFrameAnalysis`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_iff_isTightFrameMatrix`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_iff_isTightFrame_frameCol`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.transpose_mulVec_mulVec`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.dotProduct_mulVec`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_iff_forall_dotProduct_mulVec_self`.
* `Papers.arxiv_1109_0217.isSymm_mul_transpose`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.mul_transpose_mul_self`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.dotProduct_transpose_mulVec_self_le`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.trace_mul_transpose`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.mul_transpose_ne_one_of_card_lt`.
* `Papers.arxiv_1109_0217.stackAnalysisMatrix`,
  `Papers.arxiv_1109_0217.transpose_stackAnalysisMatrix_mul`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_stackAnalysisMatrix_iff`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_smul_stackAnalysisMatrix`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.kronecker`,
  `Papers.arxiv_1109_0217.separable2DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.separable2DAnalysisMatrix_mulVec_vec`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_separable2DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.bSpline1DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_bSpline1DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.bSpline2DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_bSpline2DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.dcwt2DAnalysisMatrix`,
  `Papers.arxiv_1109_0217.isTightFrameAnalysis_dcwt2DAnalysisMatrix`.
* `Papers.arxiv_1109_0217.vecSoftThreshold`,
  `Papers.arxiv_1109_0217.softThreshold_eq_sign_mul_of_nonneg`,
  `Papers.arxiv_1109_0217.vecSoftThreshold_apply_eq_sign_mul`,
  `Papers.arxiv_1109_0217.weightedL1ProximalObj`,
  `Papers.arxiv_1109_0217.weightedL1ProximalObj_gap`,
  `Papers.arxiv_1109_0217.weightedL1ProximalObj_le_forall_iff_eq_vecSoftThreshold`,
  `Papers.arxiv_1109_0217.frameShrinkage`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.frameShrinkage_zero_left`,
  `Papers.arxiv_1109_0217.IsTightFrameAnalysis.sum_sq_frameShrinkage_sub_le`,
  `Papers.arxiv_1109_0217.tightFrameGenericStep`.

## Source correspondence

* Section II, `arXiv:1109.0217v1`:
  - Perfect reconstruction ($\mathcal{A}^T \mathcal{A} = \mathcal{I}$) and overcomplete redundancy
    ($\mathcal{A} \mathcal{A}^T \ne \mathcal{I}$, lines 207–211): `IsTightFrameAnalysis`,
    `isTightFrameAnalysis_iff_isTightFrameMatrix`,
    `isTightFrameAnalysis_iff_isTightFrame_frameCol`,
    `IsTightFrameAnalysis.transpose_mulVec_mulVec`, `IsTightFrameAnalysis.dotProduct_mulVec`,
    `isTightFrameAnalysis_iff_forall_dotProduct_mulVec_self`, `isSymm_mul_transpose`,
    `IsTightFrameAnalysis.mul_transpose_mul_self`,
    `IsTightFrameAnalysis.dotProduct_transpose_mulVec_self_le`,
    `IsTightFrameAnalysis.trace_mul_transpose`,
    `IsTightFrameAnalysis.mul_transpose_ne_one_of_card_lt`.
  - Piecewise linear B-spline tight frame (Eqs. (1)–(2), lines 218–256):
    `bSpline1DFilter`, `bSpline1DAnalysisMatrix`, `isTightFrameAnalysis_bSpline1DAnalysisMatrix`,
    `bSpline2DAnalysisMatrix`, `isTightFrameAnalysis_bSpline2DAnalysisMatrix`.
  - Dual-tree complex wavelet transform (2D D$\mathbb{C}$WT, lines 259–295): `dcwt2DAnalysisMatrix`,
    `isTightFrameAnalysis_dcwt2DAnalysisMatrix`.
  - Stacked filter-bank forward transforms and 2D separable Kronecker transforms
    (lines 230–257, 275–295): `stackAnalysisMatrix`,
    `transpose_stackAnalysisMatrix_mul`, `isTightFrameAnalysis_stackAnalysisMatrix_iff`,
    `isTightFrameAnalysis_smul_stackAnalysisMatrix`, `IsTightFrameAnalysis.kronecker`,
    `separable2DAnalysisMatrix`, `separable2DAnalysisMatrix_mulVec_vec`,
    `isTightFrameAnalysis_separable2DAnalysisMatrix`.
  - Soft-thresholding operator, $\ell_1$-regularized proximal optimality, and generic tight-frame
    iteration (Eqs. (3)–(5), lines 304–341): `vecSoftThreshold`,
    `softThreshold_eq_sign_mul_of_nonneg`, `vecSoftThreshold_apply_eq_sign_mul`,
    `weightedL1ProximalObj`, `weightedL1ProximalObj_gap`,
    `weightedL1ProximalObj_le_forall_iff_eq_vecSoftThreshold`, `frameShrinkage`,
    `IsTightFrameAnalysis.frameShrinkage_zero_left`,
    `IsTightFrameAnalysis.sum_sq_frameShrinkage_sub_le`, `tightFrameGenericStep`.

## Formalization notes

See `Papers/arxiv_1109_0217/README.md` (`## Formalization Notes`); no statement discrepancies arise
in Section II (the finite-grid boundary condition in `bSpline1DFilter` uses standard symmetric
boundary reflection).
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_1109_0217

/-! ### 1. Tight-frame analysis transforms, perfect reconstruction, and range projection -/

section TightFrameAnalysis

/-- A forward transform matrix `A : Matrix M Ω ℝ` is a tight-frame analysis transform if it
satisfies the perfect reconstruction identity `Aᵀ * A = 1`. -/
def IsTightFrameAnalysis {M Ω : Type*} [Fintype M] [DecidableEq Ω]
    (A : Matrix M Ω ℝ) : Prop :=
  Aᵀ * A = 1

/-- Definitional unfolding of `IsTightFrameAnalysis`. -/
theorem isTightFrameAnalysis_def {M Ω : Type*} [Fintype M] [DecidableEq Ω]
    (A : Matrix M Ω ℝ) :
    IsTightFrameAnalysis A = (Aᵀ * A = 1) := by
  rfl

/-- Characterization of `IsTightFrameAnalysis`. -/
@[simp, grind =]
theorem isTightFrameAnalysis_iff {M Ω : Type*} [Fintype M] [DecidableEq Ω]
    {A : Matrix M Ω ℝ} :
    IsTightFrameAnalysis A ↔ Aᵀ * A = 1 := by
  rfl

/-- `A` is a tight-frame analysis transform if and only if its synthesis transpose `Aᵀ` is a
`1`-tight frame matrix in the sense of `Matrix.IsTightFrameMatrix`. -/
theorem isTightFrameAnalysis_iff_isTightFrameMatrix {M Ω : Type*} [Fintype M] [DecidableEq Ω]
    {A : Matrix M Ω ℝ} :
    IsTightFrameAnalysis A ↔ Matrix.IsTightFrameMatrix Aᵀ 1 := by
  rw [isTightFrameAnalysis_iff, Matrix.isTightFrameMatrix_iff]
  simp

/-- `A` is a tight-frame analysis transform if and only if the synthesis column family
`Matrix.frameCol Aᵀ` forms a `1`-tight frame in `EuclideanSpace ℝ Ω`. -/
theorem isTightFrameAnalysis_iff_isTightFrame_frameCol {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} :
    IsTightFrameAnalysis A ↔ InnerProductSpace.IsTightFrame ℝ (Matrix.frameCol Aᵀ) 1 := by
  rw [isTightFrameAnalysis_iff_isTightFrameMatrix,
    Matrix.isTightFrame_frameCol_iff_isTightFrameMatrix]

/-- Perfect reconstruction property: for any tight-frame analysis transform `A` and signal
`v : Ω → ℝ`, applying analysis `A` followed by synthesis `Aᵀ` recovers `v`. -/
theorem IsTightFrameAnalysis.transpose_mulVec_mulVec {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) (v : Ω → ℝ) :
    Aᵀ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, isTightFrameAnalysis_iff.mp hA, Matrix.one_mulVec]

private lemma dotProduct_mulVec_left {M Ω : Type*} [Fintype M] [Fintype Ω]
    (B : Matrix M Ω ℝ) (u : Ω → ℝ) (y : M → ℝ) :
    (B *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-- Inner-product preservation (Parseval identity) of a tight-frame analysis transform `A`:
`(A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ v` for all `u v : Ω → ℝ`. -/
theorem IsTightFrameAnalysis.dotProduct_mulVec {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) (u v : Ω → ℝ) :
    (A *ᵥ u) ⬝ᵥ (A *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec_left, hA.transpose_mulVec_mulVec]

/-- Quadratic-form polarization characterization: `A` is a tight-frame analysis transform if and
only if it preserves Euclidean squared norms `(A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v` for all
`v : Ω → ℝ`. -/
theorem isTightFrameAnalysis_iff_forall_dotProduct_mulVec_self {M Ω : Type*} [Fintype M]
    [Fintype Ω] [DecidableEq Ω] {A : Matrix M Ω ℝ} :
    IsTightFrameAnalysis A ↔ ∀ v : Ω → ℝ, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
  refine ⟨fun hA v ↦ hA.dotProduct_mulVec v v, fun hv ↦ ?_⟩
  rw [isTightFrameAnalysis_iff]
  let G : Matrix Ω Ω ℝ := Aᵀ * A
  have hG_quad (v : Ω → ℝ) : v ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left, hv v]
  have hG_symm (i j : Ω) : G j i = G i j := by
    simp [G, Matrix.mul_apply, mul_comm]
  have hdiag (i : Ω) : G i i = 1 := by
    have hi := hG_quad (Pi.single i 1)
    simpa using hi
  ext i j
  by_cases hij : i = j
  · subst hij
    simpa using hdiag i
  · let ei : Ω → ℝ := Pi.single i 1
    let ej : Ω → ℝ := Pi.single j 1
    have hij_sum := hG_quad (ei + ej)
    have hmul_add : (ei + ej) ⬝ᵥ (G *ᵥ (ei + ej)) = G i i + G j i + (G i j + G j j) := by
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      simp [ei, ej]
    have hrhs : (ei + ej) ⬝ᵥ (ei + ej) = 2 := by
      rw [dotProduct_add, add_dotProduct, add_dotProduct]
      simp [ei, ej, hij, Ne.symm hij]
      norm_num
    rw [hmul_add, hrhs, hdiag i, hdiag j, hG_symm i j] at hij_sum
    have hzero : G i j = 0 := by linarith
    simpa [G, hij] using hzero

/-- For any matrix `A : Matrix M Ω ℝ`, the product `A * Aᵀ` is symmetric. -/
theorem isSymm_mul_transpose {M Ω : Type*} [Fintype Ω] (A : Matrix M Ω ℝ) :
    (A * Aᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- For a tight-frame analysis transform `A`, the matrix `A * Aᵀ` is idempotent, hence an
orthogonal projection onto the range of `A`. -/
theorem IsTightFrameAnalysis.mul_transpose_mul_self {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) :
    (A * Aᵀ) * (A * Aᵀ) = A * Aᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, isTightFrameAnalysis_iff.mp hA, Matrix.one_mul]

/-- Synthesis contraction bound: for any tight-frame analysis transform `A` and coefficient vector
`w : M → ℝ`, `(Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ≤ w ⬝ᵥ w`. -/
theorem IsTightFrameAnalysis.dotProduct_transpose_mulVec_self_le {M Ω : Type*} [Fintype M]
    [Fintype Ω] [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) (w : M → ℝ) :
    (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) ≤ w ⬝ᵥ w := by
  classical
  let Q : Matrix M M ℝ := 1 - A * Aᵀ
  have hQ_symm : Q.IsSymm := Matrix.isSymm_one.sub (isSymm_mul_transpose A)
  have hQ_sq : Qᵀ * Q = Q := by
    rw [hQ_symm.eq]
    dsimp [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hA.mul_transpose_mul_self, sub_self, sub_zero]
  have hnonneg : 0 ≤ (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) :=
    Finset.sum_nonneg fun m _ ↦ mul_self_nonneg ((Q *ᵥ w) m)
  have hident : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w - (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) := by
    calc
      (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ ((Qᵀ * Q) *ᵥ w) := by
        rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec]
      _ = w ⬝ᵥ (Q *ᵥ w) := by rw [hQ_sq]
      _ = w ⬝ᵥ w - w ⬝ᵥ ((A * Aᵀ) *ᵥ w) := by
        dsimp [Q]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      _ = w ⬝ᵥ w - (Aᵀ *ᵥ w) ⬝ᵥ (Aᵀ *ᵥ w) := by
        rw [dotProduct_mulVec_left Aᵀ, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  linarith

/-- The trace of the range projection `A * Aᵀ` of a tight-frame analysis transform `A` equals the
signal-domain cardinality `Fintype.card Ω`. -/
theorem IsTightFrameAnalysis.trace_mul_transpose {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) :
    Matrix.trace (A * Aᵀ) = Fintype.card Ω := by
  rw [Matrix.trace_mul_comm, isTightFrameAnalysis_iff.mp hA, Matrix.trace_one]

/-- Redundancy of overcomplete tight frames: whenever `Fintype.card Ω < Fintype.card M`, a
tight-frame analysis transform `A : Matrix M Ω ℝ` satisfies `A * Aᵀ ≠ 1`. -/
theorem IsTightFrameAnalysis.mul_transpose_ne_one_of_card_lt {M Ω : Type*} [Fintype M]
    [Fintype Ω] [DecidableEq M] [DecidableEq Ω] {A : Matrix M Ω ℝ}
    (hA : IsTightFrameAnalysis A) (hlt : Fintype.card Ω < Fintype.card M) :
    A * Aᵀ ≠ 1 := by
  intro heq
  have htr : Matrix.trace (A * Aᵀ) = Fintype.card M := by
    rw [heq, Matrix.trace_one]
  rw [hA.trace_mul_transpose] at htr
  exact hlt.ne (Nat.cast_injective htr)

end TightFrameAnalysis

/-! ### 2. Block-stacked and 2D separable Kronecker analysis transforms -/

section StackedAndSeparable

/-- Block-row stacking of a family of filter matrices `H : κ → Matrix M Ω ℝ` into a single
analysis matrix `Matrix (κ × M) Ω ℝ` with entries `(k, m), j ↦ H k m j`. -/
def stackAnalysisMatrix {κ M Ω : Type*} (H : κ → Matrix M Ω ℝ) : Matrix (κ × M) Ω ℝ :=
  Matrix.of fun km j ↦ H km.1 km.2 j

/-- Definitional unfolding of `stackAnalysisMatrix`. -/
theorem stackAnalysisMatrix_def {κ M Ω : Type*} (H : κ → Matrix M Ω ℝ) :
    stackAnalysisMatrix H = Matrix.of fun km j ↦ H km.1 km.2 j := by
  rfl

/-- Entry evaluation of `stackAnalysisMatrix` at row `(km.1, km.2)` and column `j`. -/
@[simp, grind =]
theorem stackAnalysisMatrix_apply {κ M Ω : Type*} (H : κ → Matrix M Ω ℝ) (km : κ × M) (j : Ω) :
    stackAnalysisMatrix H km j = H km.1 km.2 j := by
  rfl

/-- Matrix-vector product evaluation of `stackAnalysisMatrix` at block-row index `km`. -/
@[simp, grind =]
theorem stackAnalysisMatrix_mulVec_apply {κ M Ω : Type*} [Fintype Ω] (H : κ → Matrix M Ω ℝ)
    (v : Ω → ℝ) (km : κ × M) :
    (stackAnalysisMatrix H *ᵥ v) km = (H km.1 *ᵥ v) km.2 := by
  rfl

/-- The Gram product `(stackAnalysisMatrix H)ᵀ * stackAnalysisMatrix H` of a stacked filter bank
equals the sum `∑ k, (H k)ᵀ * H k` of the individual filter Gram matrices. -/
theorem transpose_stackAnalysisMatrix_mul {κ M Ω : Type*} [Fintype κ] [Fintype M]
    (H : κ → Matrix M Ω ℝ) :
    (stackAnalysisMatrix H)ᵀ * stackAnalysisMatrix H = ∑ k : κ, (H k)ᵀ * H k := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- A stacked filter bank `stackAnalysisMatrix H` is a tight-frame analysis transform if and only
if the filter Gram matrices sum to the identity: `∑ k, (H k)ᵀ * H k = 1`. -/
theorem isTightFrameAnalysis_stackAnalysisMatrix_iff {κ M Ω : Type*} [Fintype κ] [Fintype M]
    [DecidableEq Ω] {H : κ → Matrix M Ω ℝ} :
    IsTightFrameAnalysis (stackAnalysisMatrix H) ↔ ∑ k : κ, (H k)ᵀ * H k = 1 := by
  rw [isTightFrameAnalysis_iff, transpose_stackAnalysisMatrix_mul]

/-- Rescaling a stacked filter bank whose Gram sum satisfies `∑ k, (H k)ᵀ * H k = c • 1` for
`0 < c` by `1 / Real.sqrt c` yields a tight-frame analysis transform. -/
theorem isTightFrameAnalysis_smul_stackAnalysisMatrix {κ M Ω : Type*} [Fintype κ] [Fintype M]
    [DecidableEq Ω] {H : κ → Matrix M Ω ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∑ k : κ, (H k)ᵀ * H k = c • 1) :
    IsTightFrameAnalysis ((1 / Real.sqrt c) • stackAnalysisMatrix H) := by
  rw [isTightFrameAnalysis_iff, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    transpose_stackAnalysisMatrix_mul, hsum, smul_smul, smul_smul]
  have hsq : 1 / Real.sqrt c * (1 / Real.sqrt c) * c = 1 := by
    have hne : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc
    field_simp
    exact (Real.sq_sqrt hc.le).symm
  rw [hsq, one_smul]

/-- The Kronecker product `A ⊗ₖ B` of two tight-frame analysis transforms `A` and `B` is again a
tight-frame analysis transform. -/
theorem IsTightFrameAnalysis.kronecker {M₁ Ω₁ M₂ Ω₂ : Type*} [Fintype M₁] [Fintype M₂]
    [DecidableEq Ω₁] [DecidableEq Ω₂] {A : Matrix M₁ Ω₁ ℝ} {B : Matrix M₂ Ω₂ ℝ}
    (hA : IsTightFrameAnalysis A) (hB : IsTightFrameAnalysis B) :
    IsTightFrameAnalysis (A ⊗ₖ B) := by
  rw [isTightFrameAnalysis_iff, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    isTightFrameAnalysis_iff.mp hA, isTightFrameAnalysis_iff.mp hB, Matrix.one_kronecker_one]

/-- 2D separable analysis matrix formed by stacking all Kronecker-product filter pairs
`G i ⊗ₖ H k` over `(i, k) : ι × κ`. -/
def separable2DAnalysisMatrix {ι κ mr nr mc nc : Type*} (G : ι → Matrix mr nr ℝ)
    (H : κ → Matrix mc nc ℝ) : Matrix ((ι × κ) × (mr × mc)) (nr × nc) ℝ :=
  stackAnalysisMatrix fun ik ↦ G ik.1 ⊗ₖ H ik.2

/-- Definitional unfolding of `separable2DAnalysisMatrix`. -/
theorem separable2DAnalysisMatrix_def {ι κ mr nr mc nc : Type*} (G : ι → Matrix mr nr ℝ)
    (H : κ → Matrix mc nc ℝ) :
    separable2DAnalysisMatrix G H = stackAnalysisMatrix fun ik ↦ G ik.1 ⊗ₖ H ik.2 := by
  rfl

/-- Entry evaluation of `separable2DAnalysisMatrix` at row index `ik` and column index `rc`. -/
@[simp, grind =]
theorem separable2DAnalysisMatrix_apply {ι κ mr nr mc nc : Type*} (G : ι → Matrix mr nr ℝ)
    (H : κ → Matrix mc nc ℝ) (ik : (ι × κ) × (mr × mc)) (rc : nr × nc) :
    separable2DAnalysisMatrix G H ik rc = G ik.1.1 ik.2.1 rc.1 * H ik.1.2 ik.2.2 rc.2 := by
  rfl

/-- Action of a 2D separable analysis matrix `separable2DAnalysisMatrix H G` on a column-stacked
2D image `F.vec`: the `(k, i)` filter block computes `(G i * F * (H k)ᵀ).vec`. -/
theorem separable2DAnalysisMatrix_mulVec_vec {ι κ mr nr mc nc : Type*} [Fintype nr] [Fintype nc]
    (H : κ → Matrix mc nc ℝ) (G : ι → Matrix mr nr ℝ) (F : Matrix nr nc ℝ)
    (k : κ) (i : ι) (cm : mc × mr) :
    (separable2DAnalysisMatrix H G *ᵥ F.vec) ((k, i), cm) = (G i * F * (H k)ᵀ).vec cm := by
  rw [separable2DAnalysisMatrix_def, stackAnalysisMatrix_mulVec_apply, Matrix.kronecker_mulVec_vec]

/-- Tensor-product tight-frame construction: if two 1D filter banks `G` and `H` each form a
tight-frame analysis transform when stacked, then their 2D separable filter bank
`separable2DAnalysisMatrix G H` is also a tight-frame analysis transform. -/
theorem isTightFrameAnalysis_separable2DAnalysisMatrix {ι κ mr nr mc nc : Type*}
    [Fintype ι] [Fintype κ] [Fintype mr] [Fintype mc] [DecidableEq nr] [DecidableEq nc]
    {G : ι → Matrix mr nr ℝ} {H : κ → Matrix mc nc ℝ}
    (hG : IsTightFrameAnalysis (stackAnalysisMatrix G))
    (hH : IsTightFrameAnalysis (stackAnalysisMatrix H)) :
    IsTightFrameAnalysis (separable2DAnalysisMatrix G H) := by
  rw [separable2DAnalysisMatrix_def, isTightFrameAnalysis_stackAnalysisMatrix_iff]
  have hsum :
      (∑ ik : ι × κ, (G ik.1 ⊗ₖ H ik.2)ᵀ * (G ik.1 ⊗ₖ H ik.2)) =
        (∑ i : ι, (G i)ᵀ * G i) ⊗ₖ (∑ k : κ, (H k)ᵀ * H k) := by
    ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    simp_rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    simp [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsum, isTightFrameAnalysis_stackAnalysisMatrix_iff.mp hG,
    isTightFrameAnalysis_stackAnalysisMatrix_iff.mp hH, Matrix.one_kronecker_one]

/-- Backward clamped neighbor index on `Fin n` used for symmetric boundary reflection. -/
def bSplineStepPrev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val - 1, by omega⟩

/-- Forward clamped neighbor index on `Fin n` used for symmetric boundary reflection. -/
def bSplineStepNext {n : ℕ} (i : Fin n) : Fin n := ⟨min (i.val + 1) (n - 1), by omega⟩

/-- The three 1D piecewise linear B-spline tight-frame filter matrices (`k = 0, 1, 2`) on `Fin n`
with symmetric boundary reflection, corresponding to `h_0 = [1, 2, 1] / 4`,
`h_1 = [1, 0, -1] * √2 / 4`, and `h_2 = [-1, 2, -1] / 4`. -/
noncomputable def bSpline1DFilter (n : ℕ) (k : Fin 3) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    let a : ℝ := if c = bSplineStepPrev r then 1 else 0
    let b : ℝ := if c = r then 1 else 0
    let d : ℝ := if c = bSplineStepNext r then 1 else 0
    match k with
    | ⟨0, _⟩ => (1 / 4) * (a + 2 * b + d)
    | ⟨1, _⟩ => (Real.sqrt 2 / 4) * (a - d)
    | ⟨2, _⟩ => (1 / 4) * (-a + 2 * b - d)

/-- Definitional unfolding of `bSpline1DFilter`. -/
theorem bSpline1DFilter_def (n : ℕ) (k : Fin 3) :
    bSpline1DFilter n k = Matrix.of fun r c ↦
      let a : ℝ := if c = bSplineStepPrev r then 1 else 0
      let b : ℝ := if c = r then 1 else 0
      let d : ℝ := if c = bSplineStepNext r then 1 else 0
      match k with
      | ⟨0, _⟩ => (1 / 4) * (a + 2 * b + d)
      | ⟨1, _⟩ => (Real.sqrt 2 / 4) * (a - d)
      | ⟨2, _⟩ => (1 / 4) * (-a + 2 * b - d) := by
  rfl

/-- Entry evaluation of `bSpline1DFilter n 0`. -/
@[simp, grind =]
theorem bSpline1DFilter_zero_apply (n : ℕ) (r c : Fin n) :
    bSpline1DFilter n 0 r c =
      (1 / 4) * ((if c = bSplineStepPrev r then 1 else 0) + 2 * (if c = r then 1 else 0) +
        (if c = bSplineStepNext r then 1 else 0)) := by
  rfl

/-- Entry evaluation of `bSpline1DFilter n 1`. -/
@[simp, grind =]
theorem bSpline1DFilter_one_apply (n : ℕ) (r c : Fin n) :
    bSpline1DFilter n 1 r c =
      (Real.sqrt 2 / 4) * ((if c = bSplineStepPrev r then 1 else 0) -
        (if c = bSplineStepNext r then 1 else 0)) := by
  rfl

/-- Entry evaluation of `bSpline1DFilter n 2`. -/
@[simp, grind =]
theorem bSpline1DFilter_two_apply (n : ℕ) (r c : Fin n) :
    bSpline1DFilter n 2 r c =
      (1 / 4) * (-(if c = bSplineStepPrev r then 1 else 0) + 2 * (if c = r then 1 else 0) -
        (if c = bSplineStepNext r then 1 else 0)) := by
  rfl

/-- 1D piecewise linear B-spline tight-frame forward transform `A = [H_0; H_1; H_2]` on `Fin n`. -/
noncomputable def bSpline1DAnalysisMatrix (n : ℕ) : Matrix (Fin 3 × Fin n) (Fin n) ℝ :=
  stackAnalysisMatrix (bSpline1DFilter n)

/-- Definitional unfolding of `bSpline1DAnalysisMatrix`. -/
theorem bSpline1DAnalysisMatrix_def (n : ℕ) :
    bSpline1DAnalysisMatrix n = stackAnalysisMatrix (bSpline1DFilter n) := by
  rfl

private lemma bSpline_row_outer_sum (n : ℕ) (r j k : Fin n) :
    ∑ i : Fin 3, bSpline1DFilter n i r j * bSpline1DFilter n i r k =
      (1 / 4) * ((if j = bSplineStepPrev r then (1 : ℝ) else 0) *
          (if k = bSplineStepPrev r then 1 else 0)) +
      (1 / 2) * ((if j = r then (1 : ℝ) else 0) * (if k = r then 1 else 0)) +
      (1 / 4) * ((if j = bSplineStepNext r then (1 : ℝ) else 0) *
          (if k = bSplineStepNext r then 1 else 0)) := by
  rw [Fin.sum_univ_three]
  simp only [bSpline1DFilter_zero_apply, bSpline1DFilter_one_apply, bSpline1DFilter_two_apply]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set a : ℝ := if j = bSplineStepPrev r then 1 else 0
  set b : ℝ := if j = r then 1 else 0
  set d : ℝ := if j = bSplineStepNext r then 1 else 0
  set a' : ℝ := if k = bSplineStepPrev r then 1 else 0
  set b' : ℝ := if k = r then 1 else 0
  set d' : ℝ := if k = bSplineStepNext r then 1 else 0
  calc
    1 / 4 * (a + 2 * b + d) * (1 / 4 * (a' + 2 * b' + d')) +
        Real.sqrt 2 / 4 * (a - d) * (Real.sqrt 2 / 4 * (a' - d')) +
        1 / 4 * (-a + 2 * b - d) * (1 / 4 * (-a' + 2 * b' - d'))
      = (1 / 16) * ((a + 2 * b + d) * (a' + 2 * b' + d') +
          (Real.sqrt 2 * Real.sqrt 2) * (a - d) * (a' - d') +
          (-a + 2 * b - d) * (-a' + 2 * b' - d')) := by ring
    _ = (1 / 16) * ((a + 2 * b + d) * (a' + 2 * b' + d') +
          2 * (a - d) * (a' - d') +
          (-a + 2 * b - d) * (-a' + 2 * b' - d')) := by rw [hsq]
    _ = 1 / 4 * (a * a') + 1 / 2 * (b * b') + 1 / 4 * (d * d') := by ring

private lemma sum_bSplineStepPrev_add_bSplineStepNext_eq_two (n : ℕ) (j : Fin n) :
    (∑ r : Fin n, if j = bSplineStepPrev r then (1 : ℝ) else 0) +
      (∑ r : Fin n, if j = bSplineStepNext r then (1 : ℝ) else 0) = 2 := by
  have hjlt : j.val < n := j.isLt
  have hprev :
      (∑ r : Fin n, if j = bSplineStepPrev r then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r : Fin n ↦ bSplineStepPrev r = j).card : ℝ) := by
    simp [Finset.sum_boole, eq_comm]
  have hnext :
      (∑ r : Fin n, if j = bSplineStepNext r then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r : Fin n ↦ bSplineStepNext r = j).card : ℝ) := by
    simp [Finset.sum_boole, eq_comm]
  rw [hprev, hnext]
  suffices hnat :
      (Finset.univ.filter fun r : Fin n ↦ bSplineStepPrev r = j).card +
        (Finset.univ.filter fun r : Fin n ↦ bSplineStepNext r = j).card = 2 by
    exact_mod_cast hnat
  by_cases hn1 : n = 1
  · subst hn1
    fin_cases j
    decide
  · have hn2 : 2 ≤ n := by omega
    by_cases hj0 : j.val = 0
    · have hp : (Finset.univ.filter fun r : Fin n ↦ bSplineStepPrev r = j) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, bSplineStepPrev]
        omega
      have hx : (Finset.univ.filter fun r : Fin n ↦ bSplineStepNext r = j) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.ext_iff, bSplineStepNext]
        omega
      rw [hp, hx, Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_empty]
    · by_cases hjn : j.val = n - 1
      · have hp : (Finset.univ.filter fun r : Fin n ↦ bSplineStepPrev r = j) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.ext_iff, bSplineStepPrev]
          omega
        have hx : (Finset.univ.filter fun r : Fin n ↦ bSplineStepNext r = j) =
            {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, bSplineStepNext]
          omega
        rw [hp, hx, Finset.card_empty, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      · have hp : (Finset.univ.filter fun r : Fin n ↦ bSplineStepPrev r = j) =
            {⟨j.val + 1, by omega⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, bSplineStepPrev]
          omega
        have hx : (Finset.univ.filter fun r : Fin n ↦ bSplineStepNext r = j) =
            {⟨j.val - 1, by omega⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, bSplineStepNext]
          omega
        rw [hp, hx, Finset.card_singleton, Finset.card_singleton]

/-- Perfect reconstruction for the 1D piecewise linear B-spline tight frame:
`bSpline1DAnalysisMatrix n` satisfies `Aᵀ * A = 1` for every grid size `n : ℕ`. -/
theorem isTightFrameAnalysis_bSpline1DAnalysisMatrix (n : ℕ) :
    IsTightFrameAnalysis (bSpline1DAnalysisMatrix n) := by
  rw [bSpline1DAnalysisMatrix_def, isTightFrameAnalysis_stackAnalysisMatrix_iff]
  ext j k
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [bSpline_row_outer_sum, Matrix.one_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    have h1 : ∀ r : Fin n,
        (if j = bSplineStepPrev r then (1 : ℝ) else 0) *
            (if j = bSplineStepPrev r then 1 else 0) =
          if j = bSplineStepPrev r then 1 else 0 := fun r ↦ by split_ifs <;> simp
    have h2 : ∀ r : Fin n,
        (if j = r then (1 : ℝ) else 0) * (if j = r then 1 else 0) =
          if j = r then 1 else 0 := fun r ↦ by split_ifs <;> simp
    have h3 : ∀ r : Fin n,
        (if j = bSplineStepNext r then (1 : ℝ) else 0) *
            (if j = bSplineStepNext r then 1 else 0) =
          if j = bSplineStepNext r then 1 else 0 := fun r ↦ by split_ifs <;> simp
    simp only [h1, h2]
    have hmid : (∑ r : Fin n, if j = r then (1 : ℝ) else 0) = 1 := by
      simp
    have hpn := sum_bSplineStepPrev_add_bSplineStepNext_eq_two n j
    simp only [↓reduceIte]
    linarith
  · have h1 : ∀ r : Fin n,
        (if j = bSplineStepPrev r then (1 : ℝ) else 0) *
            (if k = bSplineStepPrev r then 1 else 0) = 0 := by
      intro r; split_ifs with h1 h2
      · exact False.elim (hjk (h1.trans h2.symm))
      · simp
      · simp
      · simp
    have h2 : ∀ r : Fin n,
        (if j = r then (1 : ℝ) else 0) * (if k = r then 1 else 0) = 0 := by
      intro r; split_ifs with h1 h2
      · exact False.elim (hjk (h1.trans h2.symm))
      · simp
      · simp
      · simp
    have h3 : ∀ r : Fin n,
        (if j = bSplineStepNext r then (1 : ℝ) else 0) *
            (if k = bSplineStepNext r then 1 else 0) = 0 := by
      intro r; split_ifs with h1 h2
      · exact False.elim (hjk (h1.trans h2.symm))
      · simp
      · simp
      · simp
    simp [hjk, h1, h2]

/-- 2D separable piecewise linear B-spline tight-frame analysis matrix with nine tensor-product
filters `h_iᵀ ⊗ h_j` (`i, j = 0, 1, 2`) on an `nr × nc` pixel grid. -/
noncomputable def bSpline2DAnalysisMatrix (nr nc : ℕ) :
    Matrix ((Fin 3 × Fin 3) × (Fin nr × Fin nc)) (Fin nr × Fin nc) ℝ :=
  separable2DAnalysisMatrix (bSpline1DFilter nr) (bSpline1DFilter nc)

/-- Definitional unfolding of `bSpline2DAnalysisMatrix`. -/
theorem bSpline2DAnalysisMatrix_def (nr nc : ℕ) :
    bSpline2DAnalysisMatrix nr nc =
      separable2DAnalysisMatrix (bSpline1DFilter nr) (bSpline1DFilter nc) := by
  rfl

/-- Perfect reconstruction for the 2D separable piecewise linear B-spline tight frame on every
`nr × nc` pixel grid. -/
theorem isTightFrameAnalysis_bSpline2DAnalysisMatrix (nr nc : ℕ) :
    IsTightFrameAnalysis (bSpline2DAnalysisMatrix nr nc) :=
  isTightFrameAnalysis_separable2DAnalysisMatrix
    (isTightFrameAnalysis_bSpline1DAnalysisMatrix nr)
    (isTightFrameAnalysis_bSpline1DAnalysisMatrix nc)

/-- 2D Dual-Tree Complex Wavelet Transform (D$\mathbb{C}$WT) block-butterfly analysis matrix
`(1 / √8) • [[I, -I, 0, 0], [I, I, 0, 0], [0, 0, I, I], [0, 0, I, -I]] * [Agg; Ahh; Ahg; Agh]`
formed from four parallel separable wavelet transforms `Agg, Ahh, Ahg, Agh`. -/
noncomputable def dcwt2DAnalysisMatrix {M Ω : Type*} (Agg Ahh Ahg Agh : Matrix M Ω ℝ) :
    Matrix (Fin 4 × M) Ω ℝ :=
  (1 / Real.sqrt 8) •
    stackAnalysisMatrix ![Agg - Ahh, Agg + Ahh, Ahg + Agh, Ahg - Agh]

/-- Definitional unfolding of `dcwt2DAnalysisMatrix`. -/
theorem dcwt2DAnalysisMatrix_def {M Ω : Type*} (Agg Ahh Ahg Agh : Matrix M Ω ℝ) :
    dcwt2DAnalysisMatrix Agg Ahh Ahg Agh =
      (1 / Real.sqrt 8) •
        stackAnalysisMatrix ![Agg - Ahh, Agg + Ahh, Ahg + Agh, Ahg - Agh] := by
  rfl

/-- Perfect reconstruction for the 2D D$\mathbb{C}$WT block-butterfly transform whenever each of
the four component separable wavelet transforms `Agg, Ahh, Ahg, Agh` satisfies `Aᵀ * A = 1`. -/
theorem isTightFrameAnalysis_dcwt2DAnalysisMatrix {M Ω : Type*} [Fintype M] [DecidableEq Ω]
    {Agg Ahh Ahg Agh : Matrix M Ω ℝ}
    (hgg : IsTightFrameAnalysis Agg) (hhh : IsTightFrameAnalysis Ahh)
    (hhg : IsTightFrameAnalysis Ahg) (hgh : IsTightFrameAnalysis Agh) :
    IsTightFrameAnalysis (dcwt2DAnalysisMatrix Agg Ahh Ahg Agh) := by
  rw [dcwt2DAnalysisMatrix_def]
  refine isTightFrameAnalysis_smul_stackAnalysisMatrix (c := 8) (by norm_num) ?_
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  have h1 : (Agg - Ahh)ᵀ * (Agg - Ahh) + (Agg + Ahh)ᵀ * (Agg + Ahh) =
      (2 : ℝ) • (Aggᵀ * Agg + Ahhᵀ * Ahh) := by
    rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (Ahg + Agh)ᵀ * (Ahg + Agh) + (Ahg - Agh)ᵀ * (Ahg - Agh) =
      (2 : ℝ) • (Ahgᵀ * Ahg + Aghᵀ * Agh) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    (Agg - Ahh)ᵀ * (Agg - Ahh) + (Agg + Ahh)ᵀ * (Agg + Ahh) +
        (Ahg + Agh)ᵀ * (Ahg + Agh) + (Ahg - Agh)ᵀ * (Ahg - Agh)
      = ((Agg - Ahh)ᵀ * (Agg - Ahh) + (Agg + Ahh)ᵀ * (Agg + Ahh)) +
          ((Ahg + Agh)ᵀ * (Ahg + Agh) + (Ahg - Agh)ᵀ * (Ahg - Agh)) := by abel
    _ = (2 : ℝ) • (Aggᵀ * Agg + Ahhᵀ * Ahh) + (2 : ℝ) • (Ahgᵀ * Ahg + Aghᵀ * Agh) := by
        rw [h1, h2]
    _ = (2 : ℝ) • ((1 + 1) + (1 + 1)) := by
        rw [isTightFrameAnalysis_iff.mp hgg, isTightFrameAnalysis_iff.mp hhh,
          isTightFrameAnalysis_iff.mp hhg, isTightFrameAnalysis_iff.mp hgh, ← smul_add]
    _ = (8 : ℝ) • 1 := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        ring

end StackedAndSeparable

/-! ### 3. Coordinatewise soft thresholding, proximal optimality, and generic shrinkage step -/

section Shrinkage

/-- Coordinatewise soft-thresholding operator applying `Real.softThreshold (lam k)` to each
coordinate `v k` of `v : M → ℝ`. -/
def vecSoftThreshold {M : Type*} (lam v : M → ℝ) : M → ℝ :=
  fun k ↦ Real.softThreshold (lam k) (v k)

/-- Definitional unfolding of `vecSoftThreshold`. -/
theorem vecSoftThreshold_def {M : Type*} (lam v : M → ℝ) :
    vecSoftThreshold lam v = fun k ↦ Real.softThreshold (lam k) (v k) := by
  rfl

/-- Coordinate evaluation of `vecSoftThreshold` at index `k`. -/
@[simp, grind =]
theorem vecSoftThreshold_apply {M : Type*} (lam v : M → ℝ) (k : M) :
    vecSoftThreshold lam v k = Real.softThreshold (lam k) (v k) := by
  rfl

/-- At zero threshold vector `0`, coordinatewise soft thresholding is the identity. -/
@[simp]
theorem vecSoftThreshold_zero_left {M : Type*} (v : M → ℝ) :
    vecSoftThreshold 0 v = v := by
  ext k
  simp

/-- Coordinatewise soft thresholding is odd in its input vector `v`. -/
@[simp]
theorem vecSoftThreshold_neg {M : Type*} (lam v : M → ℝ) :
    vecSoftThreshold lam (-v) = -vecSoftThreshold lam v := by
  ext k
  simp

/-- When all coordinate thresholds are nonnegative, `vecSoftThreshold lam 0 = 0`. -/
theorem vecSoftThreshold_zero_right_of_nonneg {M : Type*} {lam : M → ℝ}
    (hlam : ∀ k : M, 0 ≤ lam k) :
    vecSoftThreshold lam 0 = 0 := by
  ext k
  exact Real.softThreshold_zero_right_of_nonneg (hlam k)

/-- Piecewise `Real.sign` characterization of scalar soft thresholding for `0 ≤ lam`:
`Real.softThreshold lam x` equals `Real.sign x * (|x| - lam)` when `lam < |x|` and `0` when
`|x| ≤ lam`. -/
theorem softThreshold_eq_sign_mul_of_nonneg {lam x : ℝ} (hlam : 0 ≤ lam) :
    Real.softThreshold lam x = if lam < |x| then Real.sign x * (|x| - lam) else 0 := by
  split_ifs with hlt
  · rcases lt_abs.mp hlt with hx | hx
    · have hpos : 0 < x := lt_of_le_of_lt hlam hx
      rw [Real.softThreshold_of_ge hlam hx.le, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]
    · have hneg : x < 0 := by linarith
      rw [Real.softThreshold_of_le_neg hlam (by linarith), Real.sign_of_neg hneg, abs_of_neg hneg]
      ring
  · exact Real.softThreshold_of_abs_le (le_of_not_gt hlt)

/-- Coordinatewise `Real.sign` characterization of `vecSoftThreshold` at coordinate `k` when
`0 ≤ lam k`. -/
theorem vecSoftThreshold_apply_eq_sign_mul {M : Type*} {lam : M → ℝ} (v : M → ℝ) {k : M}
    (hlam : 0 ≤ lam k) :
    vecSoftThreshold lam v k =
      if lam k < |v k| then Real.sign (v k) * (|v k| - lam k) else 0 :=
  softThreshold_eq_sign_mul_of_nonneg hlam

/-- Weighted $\ell_1$-penalized proximal objective
$\frac{1}{2} \sum_k (z_k - w_k)^2 + \sum_k \lambda_k |z_k|$ on coefficient space `M → ℝ`. -/
noncomputable def weightedL1ProximalObj {M : Type*} [Fintype M] (lam w z : M → ℝ) : ℝ :=
  (1 / 2) * ∑ k : M, (z k - w k) ^ 2 + ∑ k : M, lam k * |z k|

/-- Definitional unfolding of `weightedL1ProximalObj`. -/
theorem weightedL1ProximalObj_def {M : Type*} [Fintype M] (lam w z : M → ℝ) :
    weightedL1ProximalObj lam w z =
      (1 / 2) * ∑ k : M, (z k - w k) ^ 2 + ∑ k : M, lam k * |z k| := by
  rfl

/-- Quadratic strong-convexity proximal gap for `weightedL1ProximalObj`: when `∀ k, 0 ≤ lam k`,
`vecSoftThreshold lam w` improves upon any competitor `z` by at least
`(1 / 2) * ∑ k, (z k - vecSoftThreshold lam w k) ^ 2`. -/
theorem weightedL1ProximalObj_gap {M : Type*} [Fintype M] {lam : M → ℝ}
    (hlam : ∀ k : M, 0 ≤ lam k) (w z : M → ℝ) :
    weightedL1ProximalObj lam w (vecSoftThreshold lam w) +
        (1 / 2) * ∑ k : M, (z k - vecSoftThreshold lam w k) ^ 2 ≤
      weightedL1ProximalObj lam w z := by
  rw [weightedL1ProximalObj_def, weightedL1ProximalObj_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [vecSoftThreshold_apply, sub_sq_comm (Real.softThreshold (lam k) (w k)) (w k),
    sub_sq_comm (z k) (w k)]
  exact Real.proximal_gap_softThreshold (hlam k) (w k) (z k)

/-- Unique global optimality of `vecSoftThreshold lam w` for `weightedL1ProximalObj lam w` when
`∀ k, 0 ≤ lam k`. -/
theorem weightedL1ProximalObj_le_forall_iff_eq_vecSoftThreshold {M : Type*} [Fintype M]
    {lam w z : M → ℝ} (hlam : ∀ k : M, 0 ≤ lam k) :
    (∀ v : M → ℝ, weightedL1ProximalObj lam w z ≤ weightedL1ProximalObj lam w v) ↔
      z = vecSoftThreshold lam w := by
  constructor
  · intro hmin
    have hle := hmin (vecSoftThreshold lam w)
    have hgap := weightedL1ProximalObj_gap hlam w z
    have hsum_nonpos : ∑ k : M, (z k - vecSoftThreshold lam w k) ^ 2 ≤ 0 := by linarith
    have hsum_zero : ∑ k : M, (z k - vecSoftThreshold lam w k) ^ 2 = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp hsum_zero
    ext k
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall k (Finset.mem_univ k)))
  · rintro rfl v
    have hgap := weightedL1ProximalObj_gap hlam w v
    have hsq : 0 ≤ (1 / 2 : ℝ) * ∑ k : M, (v k - vecSoftThreshold lam w k) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    linarith

/-- Tight-frame soft-thresholding shrinkage operator `u ↦ Aᵀ *ᵥ vecSoftThreshold lam (A *ᵥ u)`
combining forward analysis `A`, coordinatewise soft thresholding, and transpose synthesis `Aᵀ`. -/
def frameShrinkage {M Ω : Type*} [Fintype M] [Fintype Ω] (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (u : Ω → ℝ) : Ω → ℝ :=
  Aᵀ *ᵥ vecSoftThreshold lam (A *ᵥ u)

/-- Definitional unfolding of `frameShrinkage`. -/
theorem frameShrinkage_def {M Ω : Type*} [Fintype M] [Fintype Ω] (A : Matrix M Ω ℝ)
    (lam : M → ℝ) (u : Ω → ℝ) :
    frameShrinkage A lam u = Aᵀ *ᵥ vecSoftThreshold lam (A *ᵥ u) := by
  rfl

/-- Tight-frame shrinkage is odd in the input signal `u`. -/
@[simp]
theorem frameShrinkage_neg {M Ω : Type*} [Fintype M] [Fintype Ω] (A : Matrix M Ω ℝ)
    (lam : M → ℝ) (u : Ω → ℝ) :
    frameShrinkage A lam (-u) = -frameShrinkage A lam u := by
  rw [frameShrinkage_def, frameShrinkage_def, Matrix.mulVec_neg, vecSoftThreshold_neg,
    Matrix.mulVec_neg]

/-- For a tight-frame analysis transform `A`, frame shrinkage at zero threshold vector `0` is the
identity on signals `u : Ω → ℝ` by perfect reconstruction. -/
theorem IsTightFrameAnalysis.frameShrinkage_zero_left {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) (u : Ω → ℝ) :
    frameShrinkage A 0 u = u := by
  rw [frameShrinkage_def, vecSoftThreshold_zero_left, hA.transpose_mulVec_mulVec]

/-- Euclidean $\ell_2$ non-expansiveness of tight-frame shrinkage: for any tight-frame analysis
transform `A`, nonnegative threshold vector `lam`, and signals `u v : Ω → ℝ`,
`∑ j, (frameShrinkage A lam u j - frameShrinkage A lam v j) ^ 2 ≤ ∑ j, (u j - v j) ^ 2`. -/
theorem IsTightFrameAnalysis.sum_sq_frameShrinkage_sub_le {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {A : Matrix M Ω ℝ} (hA : IsTightFrameAnalysis A) {lam : M → ℝ}
    (hlam : ∀ k : M, 0 ≤ lam k) (u v : Ω → ℝ) :
    ∑ j : Ω, (frameShrinkage A lam u j - frameShrinkage A lam v j) ^ 2 ≤
      ∑ j : Ω, (u j - v j) ^ 2 := by
  let d : M → ℝ := vecSoftThreshold lam (A *ᵥ u) - vecSoftThreshold lam (A *ᵥ v)
  have hlhs :
      ∑ j : Ω, (frameShrinkage A lam u j - frameShrinkage A lam v j) ^ 2 =
        (Aᵀ *ᵥ d) ⬝ᵥ (Aᵀ *ᵥ d) := by
    have hsub : frameShrinkage A lam u - frameShrinkage A lam v = Aᵀ *ᵥ d := by
      rw [frameShrinkage_def, frameShrinkage_def, ← Matrix.mulVec_sub]
    calc
      ∑ j : Ω, (frameShrinkage A lam u j - frameShrinkage A lam v j) ^ 2
          = ∑ j : Ω, ((frameShrinkage A lam u - frameShrinkage A lam v) j) ^ 2 := by rfl
      _ = ∑ j : Ω, ((Aᵀ *ᵥ d) j) ^ 2 := by rw [hsub]
      _ = (Aᵀ *ᵥ d) ⬝ᵥ (Aᵀ *ᵥ d) := by simp [dotProduct, sq]
  have hrhs : ∑ j : Ω, (u j - v j) ^ 2 = (u - v) ⬝ᵥ (u - v) := by
    simp [dotProduct, sq]
  rw [hlhs, hrhs]
  calc
    (Aᵀ *ᵥ d) ⬝ᵥ (Aᵀ *ᵥ d) ≤ d ⬝ᵥ d := hA.dotProduct_transpose_mulVec_self_le d
    _ = ∑ k : M,
          (Real.softThreshold (lam k) ((A *ᵥ u) k) -
            Real.softThreshold (lam k) ((A *ᵥ v) k)) ^ 2 := by
        simp [d, dotProduct, sq]
    _ ≤ ∑ k : M, ((A *ᵥ u) k - (A *ᵥ v) k) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact sq_le_sq.mpr
          (Real.abs_softThreshold_sub_softThreshold_le (hlam k) ((A *ᵥ u) k) ((A *ᵥ v) k))
    _ = (A *ᵥ (u - v)) ⬝ᵥ (A *ᵥ (u - v)) := by
        rw [Matrix.mulVec_sub]
        simp [dotProduct, sq]
    _ = (u - v) ⬝ᵥ (u - v) := hA.dotProduct_mulVec (u - v) (u - v)

/-- One step of the generic tight-frame algorithm `f ↦ frameShrinkage A lam (U f)` combining a
problem-dependent data-fitting operator `U : (Ω → ℝ) → (Ω → ℝ)` with tight-frame soft-thresholding
shrinkage. -/
def tightFrameGenericStep {M Ω : Type*} [Fintype M] [Fintype Ω] (U : (Ω → ℝ) → (Ω → ℝ))
    (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  frameShrinkage A lam (U f)

/-- Definitional unfolding of `tightFrameGenericStep`. -/
theorem tightFrameGenericStep_def {M Ω : Type*} [Fintype M] [Fintype Ω]
    (U : (Ω → ℝ) → (Ω → ℝ)) (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ) :
    tightFrameGenericStep U A lam f = frameShrinkage A lam (U f) := by
  rfl

end Shrinkage

end Papers.arxiv_1109_0217
