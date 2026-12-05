module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Waheed U. Bajwa, Robert
   Calderbank, "Frame Coherence and Sparse Signal Processing", arXiv:1105.4279 (v1),
   https://arxiv.org/abs/1105.4279, DOI: https://doi.org/10.1109/ISIT.2011.6034214. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison

/-!
# Definitions and Core API for Frame Coherence and Sparse Signal Processing (`arXiv:1105.4279v1`)

This module formalizes the foundational definitions, algorithms, and basic geometric identities from
Dustin G. Mixon, Waheed U. Bajwa, and Robert Calderbank, *"Frame Coherence and Sparse Signal
Processing"*, Proc. IEEE Int. Symp. Information Theory (ISIT), 2011, pp. 663–667
(`arXiv:1105.4279v1`).

## Main declarations

* `Papers.«arxiv-1105.4279».frameCol`: the `j`-th column of an `m × n` matrix `F` as a vector in
  `EuclideanSpace 𝕜 m`.
* `Papers.«arxiv-1105.4279».IsFrameBounds`, `IsFrame`, `IsTightFrameWith`, `IsTightFrame`,
  `IsUnitNormFrame`: finite-dimensional frame predicates and frame bounds `0 < A ≤ B`.
* `Papers.«arxiv-1105.4279».spectralNorm`: the Euclidean operator norm `‖F‖₂`.
* `Papers.«arxiv-1105.4279».worstCaseCoherence`: worst-case coherence `μ_F` (Equation (1)).
* `Papers.«arxiv-1105.4279».averageCoherence`: average coherence `ν_F` (Equation (2)).
* `Papers.«arxiv-1105.4279».HasStrongCoherenceProperty`: Definition 1 (`(SCP-1)` and `(SCP-2)`).
* `Papers.«arxiv-1105.4279».IsWigglingEquivalent`, `IsFlippingEquivalent`: Definition 9 (wiggling
  and flipping equivalent frames).
* `Papers.«arxiv-1105.4279».linearTimeFlipping`: Algorithm 1 (linear-time flipping).
* `Papers.«arxiv-1105.4279».IsKSparse`, `HasWeakRIP`: Definition 13 (`(K, δ, p)`-Weak Restricted
  Isometry Property).
* `Papers.«arxiv-1105.4279».noiseFloorSupport`, `selfInterferenceFloorSupport`, `ostSupport`,
  `ostReconstruct`, `c1_ost`, `c2_ost`, `c3_ost`: Algorithm 2 (One-Step Thresholding) and Section
  V-B sparse reconstruction setup.
-/

public section

namespace Papers.arxiv_1105_4279

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Section I: Frames, Spectral Norm, Worst-Case Coherence, and Average Coherence -/

/-- The `j`-th column of a matrix `F : Matrix m n 𝕜` viewed as an element of
`EuclideanSpace 𝕜 m`. -/
noncomputable def frameCol {𝕜 m n : Type*} (F : Matrix m n 𝕜) (j : n) :
    EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (fun i ↦ F i j)

theorem frameCol_def {𝕜 m n : Type*} (F : Matrix m n 𝕜) (j : n) :
    frameCol F j = WithLp.toLp 2 (fun i ↦ F i j) := by rfl

@[simp]
theorem frameCol_apply {𝕜 m n : Type*} (F : Matrix m n 𝕜) (j : n) (i : m) :
    (frameCol F j).ofLp i = F i j := by rfl

theorem inner_frameCol {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (i j : n) :
    ⟪frameCol F i, frameCol F j⟫_𝕜 = ∑ k : m, star (F k i) * F k j := by
  simp [frameCol, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem inner_frameCol_eq_conjTranspose_mul {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (i j : n) :
    ⟪frameCol F i, frameCol F j⟫_𝕜 = (Fᴴ * F) i j := by
  rw [inner_frameCol, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

theorem norm_frameCol_sq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (j : n) :
    ‖frameCol F j‖ ^ 2 = ∑ k : m, ‖F k j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- An `m × n` matrix `F` has frame bounds `A` and `B` if `0 < A ≤ B` and
`A ‖x‖² ≤ ∑ j, ‖⟪x, f_j⟫‖² ≤ B ‖x‖²` for every `x ∈ EuclideanSpace 𝕜 m`. -/
def IsFrameBounds {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ ∀ x : EuclideanSpace 𝕜 m,
    A * ‖x‖ ^ 2 ≤ (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ∧
      (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

theorem isFrameBounds_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (A B : ℝ) :
    IsFrameBounds F A B = (0 < A ∧ A ≤ B ∧ ∀ x : EuclideanSpace 𝕜 m,
      A * ‖x‖ ^ 2 ≤ (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ∧
        (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by rfl

@[simp]
theorem isFrameBounds_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {A B : ℝ} :
    IsFrameBounds F A B ↔ 0 < A ∧ A ≤ B ∧ ∀ x : EuclideanSpace 𝕜 m,
      A * ‖x‖ ^ 2 ≤ (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ∧
        (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by rfl

/-- `F` is a frame if there exist frame bounds `0 < A ≤ B`. -/
def IsFrame {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) : Prop :=
  ∃ A B : ℝ, IsFrameBounds F A B

theorem isFrame_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) :
    IsFrame F = ∃ A B : ℝ, IsFrameBounds F A B := by rfl

@[simp]
theorem isFrame_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} :
    IsFrame F ↔ ∃ A B : ℝ, IsFrameBounds F A B := by rfl

/-- `F` is a tight frame with frame bound `A` if `0 < A` and
`∑ j, ‖⟪x, f_j⟫‖² = A ‖x‖²` for every `x`. -/
def IsTightFrameWith {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (A : ℝ) : Prop :=
  0 < A ∧ ∀ x : EuclideanSpace 𝕜 m,
    (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2

theorem isTightFrameWith_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (A : ℝ) :
    IsTightFrameWith F A = (0 < A ∧ ∀ x : EuclideanSpace 𝕜 m,
      (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2) := by rfl

@[simp]
theorem isTightFrameWith_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {A : ℝ} :
    IsTightFrameWith F A ↔ 0 < A ∧ ∀ x : EuclideanSpace 𝕜 m,
      (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := by rfl

theorem IsTightFrameWith.isFrameBounds {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {A : ℝ} (h : IsTightFrameWith F A) :
    IsFrameBounds F A A :=
  ⟨h.1, le_rfl, fun x ↦ ⟨(h.2 x).ge, (h.2 x).le⟩⟩

theorem IsTightFrameWith.isFrame {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {A : ℝ} (h : IsTightFrameWith F A) :
    IsFrame F :=
  ⟨A, A, h.isFrameBounds⟩

/-- `F` is a tight frame if there exists `A > 0` such that `IsTightFrameWith F A`. -/
def IsTightFrame {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) : Prop :=
  ∃ A : ℝ, IsTightFrameWith F A

theorem isTightFrame_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) :
    IsTightFrame F = ∃ A : ℝ, IsTightFrameWith F A := by rfl

@[simp]
theorem isTightFrame_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} :
    IsTightFrame F ↔ ∃ A : ℝ, IsTightFrameWith F A := by rfl

/-- `F` is a unit norm frame (collection of unit-norm column vectors) if every column of `F` has
Euclidean norm `1`. -/
def IsUnitNormFrame {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (F : Matrix m n 𝕜) : Prop :=
  ∀ j : n, ‖frameCol F j‖ = 1

theorem isUnitNormFrame_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (F : Matrix m n 𝕜) :
    IsUnitNormFrame F = ∀ j : n, ‖frameCol F j‖ = 1 := by rfl

@[simp]
theorem isUnitNormFrame_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] {F : Matrix m n 𝕜} :
    IsUnitNormFrame F ↔ ∀ j : n, ‖frameCol F j‖ = 1 := by rfl

theorem IsUnitNormFrame.norm_frameCol {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) (j : n) :
    ‖frameCol F j‖ = 1 := hF j

theorem IsUnitNormFrame.inner_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) (j : n) :
    ⟪frameCol F j, frameCol F j⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hF j, RCLike.ofReal_one, one_pow]

theorem IsUnitNormFrame.conjTranspose_mul_self_apply_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) (j : n) :
    (Fᴴ * F) j j = 1 := by
  rw [← inner_frameCol_eq_conjTranspose_mul, hF.inner_self]

/-- The spectral norm `‖F‖₂` of a matrix `F : Matrix m n 𝕜` as a continuous linear operator
`EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m`. -/
noncomputable def spectralNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) : ℝ :=
  ‖F.toEuclideanLin.toContinuousLinearMap‖

theorem spectralNorm_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) :
    spectralNorm F = ‖F.toEuclideanLin.toContinuousLinearMap‖ := by rfl

@[simp]
theorem spectralNorm_eq_l2_opNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) :
    spectralNorm F = ‖F‖ := by rfl

theorem spectralNorm_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) :
    0 ≤ spectralNorm F := norm_nonneg _

theorem sum_norm_inner_frameCol_sq_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 m) :
    (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) =
      ‖WithLp.toLp 2 (Fᴴ *ᵥ x.ofLp)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_inner_symm]
  have h : ⟪frameCol F j, x⟫_𝕜 = (Fᴴ *ᵥ x.ofLp) j := by
    simp [frameCol, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, mul_comm]
  rw [h]

theorem sum_norm_inner_frameCol_sq_of_mul_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m]
    {F : Matrix m n 𝕜} {A : ℝ} (hF : F * Fᴴ = (A : 𝕜) • (1 : Matrix m m 𝕜))
    (x : EuclideanSpace 𝕜 m) :
    (∑ j : n, ‖⟪x, frameCol F j⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := by
  rw [sum_norm_inner_frameCol_sq_eq, ← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow,
    ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
  have h1 : ⟪WithLp.toLp 2 (Fᴴ *ᵥ x.ofLp), WithLp.toLp 2 (Fᴴ *ᵥ x.ofLp)⟫_𝕜 =
      ⟪x, WithLp.toLp 2 ((F * Fᴴ) *ᵥ x.ofLp)⟫_𝕜 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, ← starRingEnd_apply, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : WithLp.toLp 2 ((F * Fᴴ) *ᵥ x.ofLp) = (A : 𝕜) • x := by
    ext i
    change ((F * Fᴴ) *ᵥ x.ofLp) i = ((A : 𝕜) • x).ofLp i
    rw [hF]
    simp [Matrix.smul_mulVec]
  rw [h1, h2, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_mul, RCLike.ofReal_pow]

theorem isTightFrameWith_of_mul_conjTranspose_eq_smul_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m]
    {F : Matrix m n 𝕜} {A : ℝ} (hA : 0 < A)
    (hF : F * Fᴴ = (A : 𝕜) • (1 : Matrix m m 𝕜)) :
    IsTightFrameWith F A :=
  ⟨hA, sum_norm_inner_frameCol_sq_of_mul_conjTranspose hF⟩

theorem spectralNorm_sq_of_mul_conjTranspose_eq_smul_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Nonempty m]
    {F : Matrix m n 𝕜} {A : ℝ} (hA : 0 ≤ A)
    (hF : F * Fᴴ = (A : 𝕜) • (1 : Matrix m m 𝕜)) :
    spectralNorm F ^ 2 = A := by
  have h1 : ‖F * Fᴴ‖ = ‖F‖ ^ 2 := by
    have hmul := Matrix.l2_opNorm_conjTranspose_mul_self (Fᴴ)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hmul
    linarith [sq (‖F‖)]
  have hdiag : ((A : 𝕜) • (1 : Matrix m m 𝕜)) = Matrix.diagonal (fun _ : m ↦ (A : 𝕜)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [spectralNorm_eq_l2_opNorm, ← h1, hF, hdiag, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_const (ι := m) (A : 𝕜), RCLike.norm_ofReal, abs_of_nonneg hA]

/-- **Worst-case coherence** `μ_F := max_{i ≠ j} |⟨f_i, f_j⟩|` (Equation (1), line 500). -/
@[irreducible]
noncomputable def worstCaseCoherence {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) : ℝ :=
  (((Finset.univ : Finset n).offDiag.sup
    (fun p ↦ ‖⟪frameCol F p.1, frameCol F p.2⟫_𝕜‖₊) : ℝ≥0) : ℝ)

theorem worstCaseCoherence_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) :
    worstCaseCoherence F =
      (((Finset.univ : Finset n).offDiag.sup
        (fun p ↦ ‖⟪frameCol F p.1, frameCol F p.2⟫_𝕜‖₊) : ℝ≥0) : ℝ) := by
  unfold worstCaseCoherence; rfl

theorem worstCaseCoherence_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) :
    0 ≤ worstCaseCoherence F := by
  rw [worstCaseCoherence_def]; exact NNReal.coe_nonneg _

theorem norm_inner_le_worstCaseCoherence {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) {i j : n} (hij : i ≠ j) :
    ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ≤ worstCaseCoherence F := by
  change (‖⟪frameCol F i, frameCol F j⟫_𝕜‖₊ : ℝ) ≤ worstCaseCoherence F
  rw [worstCaseCoherence_def]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun p : n × n ↦ ‖⟪frameCol F p.1, frameCol F p.2⟫_𝕜‖₊) (b := (i, j))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩))

theorem worstCaseCoherence_le_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {B : ℝ} (hB : 0 ≤ B) :
    worstCaseCoherence F ≤ B ↔
      ∀ i j : n, i ≠ j → ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ≤ B := by
  rw [worstCaseCoherence_def, ← NNReal.coe_mk B hB, NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h i j hij
    exact h (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  · rintro h ⟨i, j⟩ hp
    exact h i j (Finset.mem_offDiag.mp hp).2.2

theorem le_worstCaseCoherence_of_ne {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) {i j : n} (hij : i ≠ j) :
    ‖(Fᴴ * F) i j‖ ≤ worstCaseCoherence F := by
  rw [← inner_frameCol_eq_conjTranspose_mul]
  exact norm_inner_le_worstCaseCoherence F hij

private lemma sum_norm_inner_frameCol_sq_ge {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) :
    (Fintype.card n : ℝ) ^ 2 ≤
      (Fintype.card m : ℝ) * ∑ i : n, ∑ j : n, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2 := by
  have hcol (j : n) : ∑ k : m, ‖F k j‖ ^ 2 = 1 := by
    rw [← norm_frameCol_sq, hF j, one_pow]
  have htotal : ∑ k : m, ∑ j : n, ‖F k j‖ ^ 2 = (Fintype.card n : ℝ) := by
    rw [Finset.sum_comm]
    simp [hcol]
  set a : m → ℝ := fun k ↦ ∑ j : n, ‖F k j‖ ^ 2
  have hcs : (Fintype.card n : ℝ) ^ 2 ≤ (Fintype.card m : ℝ) * ∑ k : m, a k ^ 2 := by
    rw [← htotal]
    have hdiff : 0 ≤ ∑ k : m, ∑ l : m, (a k - a l) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ k : m, ∑ l : m, (a k - a l) ^ 2 =
        2 * ((Fintype.card m : ℝ) * ∑ k : m, a k ^ 2 - (∑ k : m, a k) ^ 2) := by
      simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hgram_eq :
      ∑ i : n, ∑ j : n, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2 =
        ∑ k : m, ∑ l : m, ‖∑ j : n, F k j * star (F l j)‖ ^ 2 := by
    rw [← RCLike.ofReal_inj (K := 𝕜)]
    push_cast
    have hnorm_sq (z : 𝕜) : (‖z‖ : 𝕜) ^ 2 = z * star z := by
      rw [← RCLike.mul_conj]
      rfl
    simp_rw [hnorm_sq, inner_frameCol]
    simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset m))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiag_le :
      ∑ k : m, a k ^ 2 ≤
        ∑ k : m, ∑ l : m, ‖∑ j : n, F k j * star (F l j)‖ ^ 2 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsingle : ‖∑ j : n, F k j * star (F k j)‖ ^ 2 ≤
        ∑ l : m, ‖∑ j : n, F k j * star (F l j)‖ ^ 2 :=
      Finset.single_le_sum (f := fun l : m ↦ ‖∑ j : n, F k j * star (F l j)‖ ^ 2)
        (fun l _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have hkk : ‖∑ j : n, F k j * star (F k j)‖ ^ 2 = a k ^ 2 := by
      have : (∑ j : n, F k j * star (F k j)) = ((a k : ℝ) : 𝕜) := by
        dsimp [a]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact RCLike.mul_conj (F k j)
      rw [this, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith
  exact hcs.trans (mul_le_mul_of_nonneg_left (hdiag_le.trans_eq hgram_eq.symm) (Nat.cast_nonneg _))

/-- **Theorem 5 (Welch bound, lines 616–619)**:
Every `M × N` unit norm frame `F` has worst-case coherence
`μ_F ≥ √((N - M) / (M (N - 1)))`. -/
theorem welch_bound {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Nonempty n]
    {F : Matrix m n 𝕜} (hF : IsUnitNormFrame F) :
    Real.sqrt (((Fintype.card n : ℝ) - (Fintype.card m : ℝ)) /
      ((Fintype.card m : ℝ) * ((Fintype.card n : ℝ) - 1))) ≤
      worstCaseCoherence F := by
  classical
  set M : ℝ := (Fintype.card m : ℝ)
  set N : ℝ := (Fintype.card n : ℝ)
  by_cases hM : Fintype.card m = 0
  · have hM0 : M = 0 := by simp [M, hM]
    rw [hM0, zero_mul, div_zero, Real.sqrt_zero]
    exact worstCaseCoherence_nonneg F
  · by_cases hN : Fintype.card n ≤ 1
    · have hN1 : Fintype.card n = 1 := le_antisymm hN Fintype.card_pos
      have hN1' : N = 1 := by simp [N, hN1]
      rw [hN1', sub_self, mul_zero, div_zero, Real.sqrt_zero]
      exact worstCaseCoherence_nonneg F
    · have hN_lt : 1 < Fintype.card n := not_le.mp hN
      have hM_pos : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
      have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
      have hN1_pos : 0 < N - 1 := by
        have : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN_lt
        linarith
      have hlower := sum_norm_inner_frameCol_sq_ge hF
      have hupper :
          ∑ i : n, ∑ j : n, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2 ≤
            N + N * (N - 1) * worstCaseCoherence F ^ 2 := by
        have hrow (i : n) :
            ∑ j : n, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2 ≤
              1 + (N - 1) * worstCaseCoherence F ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hF.inner_self, norm_one, one_pow]
          have herase :
              ∑ j ∈ Finset.univ.erase i, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2 ≤
                (N - 1) * worstCaseCoherence F ^ 2 := by
            calc ∑ j ∈ Finset.univ.erase i, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2
                ≤ ∑ _j ∈ Finset.univ.erase i, worstCaseCoherence F ^ 2 :=
                  Finset.sum_le_sum fun j hj ↦ sq_le_sq₀ (norm_nonneg _)
                    (worstCaseCoherence_nonneg F) |>.mpr
                    (norm_inner_le_worstCaseCoherence F (Finset.ne_of_mem_erase hj).symm)
              _ = (N - 1) * worstCaseCoherence F ^ 2 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          linarith
        calc ∑ i : n, ∑ j : n, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ ^ 2
            ≤ ∑ _i : n, (1 + (N - 1) * worstCaseCoherence F ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hrow i
          _ = N + N * (N - 1) * worstCaseCoherence F ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              ring
      have hcomb : N ^ 2 ≤ M * (N + N * (N - 1) * worstCaseCoherence F ^ 2) :=
        hlower.trans (mul_le_mul_of_nonneg_left hupper hM_pos.le)
      have hdiv : (N - M) / (M * (N - 1)) ≤ worstCaseCoherence F ^ 2 := by
        rw [div_le_iff₀ (mul_pos hM_pos hN1_pos)]
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨worstCaseCoherence_nonneg F, hdiv⟩

/-- **Average coherence** `ν_F := (N - 1)⁻¹ max_i |∑_{j ≠ i} ⟨f_i, f_j⟩|`
(Equation (2), line 514). -/
noncomputable def averageCoherence {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) : ℝ :=
  ((Fintype.card n : ℝ) - 1)⁻¹ *
    (((Finset.univ : Finset n).sup
      (fun i ↦ ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖₊) : ℝ≥0) : ℝ)

theorem averageCoherence_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) :
    averageCoherence F =
      ((Fintype.card n : ℝ) - 1)⁻¹ *
        (((Finset.univ : Finset n).sup
          (fun i ↦ ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖₊) : ℝ≥0) : ℝ) := by
  rfl

theorem averageCoherence_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (hN : 1 ≤ Fintype.card n) :
    0 ≤ averageCoherence F := by
  rw [averageCoherence_def]
  refine mul_nonneg (inv_nonneg.mpr ?_) (NNReal.coe_nonneg _)
  exact sub_nonneg.mpr (Nat.one_le_cast.mpr hN)

theorem norm_sum_inner_erase_le_averageCoherence {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (F : Matrix m n 𝕜) (hN : 1 < Fintype.card n) (i : n) :
    ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖ ≤
      ((Fintype.card n : ℝ) - 1) * averageCoherence F := by
  have hN1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card n : ℝ) := Nat.one_lt_cast.mpr hN
    linarith
  rw [averageCoherence_def, mul_inv_cancel_left₀ hN1.ne']
  change (‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖₊ : ℝ) ≤ _
  exact NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun i : n ↦ ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖₊) (b := i)
    (Finset.mem_univ i))

theorem averageCoherence_le_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F : Matrix m n 𝕜} (hN : 1 < Fintype.card n) {B : ℝ} (hB : 0 ≤ B) :
    averageCoherence F ≤ B ↔
      ∀ i : n, ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖ ≤
        ((Fintype.card n : ℝ) - 1) * B := by
  have hN1 : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
    have : (1 : ℝ) < (Fintype.card n : ℝ) := Nat.one_lt_cast.mpr hN
    linarith
  rw [averageCoherence_def, inv_mul_le_iff₀ hN1]
  have hNB : 0 ≤ ((Fintype.card n : ℝ) - 1) * B := mul_nonneg hN1.le hB
  rw [← NNReal.coe_mk (((Fintype.card n : ℝ) - 1) * B) hNB, NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, ← NNReal.coe_le_coe, coe_nnNorm]

theorem averageCoherence_le_worstCaseCoherence {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (F : Matrix m n 𝕜) (hN : 1 < Fintype.card n) :
    averageCoherence F ≤ worstCaseCoherence F := by
  rw [averageCoherence_le_iff hN (worstCaseCoherence_nonneg F)]
  intro i
  calc ‖∑ j ∈ Finset.univ.erase i, ⟪frameCol F i, frameCol F j⟫_𝕜‖
      ≤ ∑ j ∈ Finset.univ.erase i, ‖⟪frameCol F i, frameCol F j⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.univ.erase i, worstCaseCoherence F :=
        Finset.sum_le_sum fun j hj ↦
          norm_inner_le_worstCaseCoherence F (Finset.ne_of_mem_erase hj).symm
    _ = ((Fintype.card n : ℝ) - 1) * worstCaseCoherence F := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

/-- **Definition 1 (Strong Coherence Property, lines 532–538)**:
An `M × N` unit norm frame `F` satisfies the Strong Coherence Property if
`(SCP-1)` `μ_F ≤ 1 / (164 log N)` and `(SCP-2)` `ν_F ≤ μ_F / √M`. -/
def HasStrongCoherenceProperty {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) : Prop :=
  IsUnitNormFrame F ∧
    worstCaseCoherence F ≤ 1 / (164 * Real.log (Fintype.card n)) ∧
    averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (Fintype.card m)

theorem hasStrongCoherenceProperty_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) :
    HasStrongCoherenceProperty F =
      (IsUnitNormFrame F ∧
        worstCaseCoherence F ≤ 1 / (164 * Real.log (Fintype.card n)) ∧
        averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (Fintype.card m)) := by rfl

@[simp]
theorem hasStrongCoherenceProperty_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {F : Matrix m n 𝕜} :
    HasStrongCoherenceProperty F ↔
      IsUnitNormFrame F ∧
        worstCaseCoherence F ≤ 1 / (164 * Real.log (Fintype.card n)) ∧
        averageCoherence F ≤ worstCaseCoherence F / Real.sqrt (Fintype.card m) := by rfl

/-! ### Section IV: Wiggling Equivalence, Flipping Equivalence, and Linear-Time Flipping -/

/-- **Definition 9 (Wiggling equivalent frames, lines 671–674)**:
Frames `F` and `G` are wiggling equivalent if there exists a diagonal matrix `D` with unimodular
diagonal entries (`‖d_j‖ = 1`) such that `G = F D`. -/
def IsWigglingEquivalent {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F G : Matrix m n 𝕜) : Prop :=
  ∃ d : n → 𝕜, (∀ j : n, ‖d j‖ = 1) ∧ G = F * Matrix.diagonal d

theorem isWigglingEquivalent_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F G : Matrix m n 𝕜) :
    IsWigglingEquivalent F G =
      (∃ d : n → 𝕜, (∀ j : n, ‖d j‖ = 1) ∧ G = F * Matrix.diagonal d) := by rfl

@[simp]
theorem isWigglingEquivalent_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G : Matrix m n 𝕜} :
    IsWigglingEquivalent F G ↔
      ∃ d : n → 𝕜, (∀ j : n, ‖d j‖ = 1) ∧ G = F * Matrix.diagonal d := by rfl

/-- **Definition 9 (Flipping equivalent frames, lines 674–675)**:
Frames `F` and `G` are flipping equivalent if there exists a diagonal matrix `D` with diagonal
entries in `{+1, -1}` such that `G = F D`. -/
def IsFlippingEquivalent {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F G : Matrix m n 𝕜) : Prop :=
  ∃ d : n → 𝕜, (∀ j : n, d j = 1 ∨ d j = -1) ∧ G = F * Matrix.diagonal d

theorem isFlippingEquivalent_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (F G : Matrix m n 𝕜) :
    IsFlippingEquivalent F G =
      (∃ d : n → 𝕜, (∀ j : n, d j = 1 ∨ d j = -1) ∧ G = F * Matrix.diagonal d) := by rfl

@[simp]
theorem isFlippingEquivalent_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {F G : Matrix m n 𝕜} :
    IsFlippingEquivalent F G ↔
      ∃ d : n → 𝕜, (∀ j : n, d j = 1 ∨ d j = -1) ∧ G = F * Matrix.diagonal d := by rfl

theorem IsFlippingEquivalent.isWigglingEquivalent {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {F G : Matrix m n 𝕜} (h : IsFlippingEquivalent F G) :
    IsWigglingEquivalent F G := by
  rcases h with ⟨d, hd, hG⟩
  refine ⟨d, fun j ↦ ?_, hG⟩
  rcases hd j with h1 | hm1
  · simp [h1]
  · simp [hm1]

/-- Sequential partial sum `S_k = ∑_{i < k} g_i` and column signs produced by **Algorithm 1
(Linear-time flipping, lines 700–715)** on the first `k` columns of `F`. -/
noncomputable def linearTimeFlippingState {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    (k : ℕ) → (hk : k ≤ N) → EuclideanSpace 𝕜 (Fin M) × (Fin k → 𝕜)
  | 0, _ => (0, Fin.elim0)
  | k + 1, hk =>
    let prev := linearTimeFlippingState F k (Nat.le_of_succ_le hk)
    let S := prev.1
    let fk := frameCol F ⟨k, hk⟩
    let s : 𝕜 := if ‖S + fk‖ ≤ ‖S - fk‖ then 1 else -1
    (S + s • fk, Fin.snoc prev.2 s)

/-- The sign vector `d : Fin N → 𝕜` (`d_j ∈ {+1, -1}`) chosen by **Algorithm 1 (Linear-time
flipping, lines 700–715)**. -/
noncomputable def linearTimeFlippingSigns {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    Fin N → 𝕜 :=
  (linearTimeFlippingState F N le_rfl).2

/-- **Algorithm 1 (Linear-time flipping, lines 700–715)**: greedy sequential column-sign selection
`G = F * diagonal (linearTimeFlippingSigns F)`. -/
noncomputable def linearTimeFlipping {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    Matrix (Fin M) (Fin N) 𝕜 :=
  F * Matrix.diagonal (linearTimeFlippingSigns F)

theorem linearTimeFlipping_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (F : Matrix (Fin M) (Fin N) 𝕜) :
    linearTimeFlipping F = F * Matrix.diagonal (linearTimeFlippingSigns F) := by rfl

/-! ### Section V-A: The Weak Restricted Isometry Property -/

/-- Support of a vector `x : n → 𝕜` as a `Finset n`. -/
noncomputable def supportFinset {𝕜 n : Type*} [Zero 𝕜] [Fintype n] (x : n → 𝕜) : Finset n :=
  by classical exact Finset.univ.filter (fun j ↦ x j ≠ 0)

theorem supportFinset_def {𝕜 n : Type*} [Zero 𝕜] [Fintype n] [DecidableEq 𝕜] (x : n → 𝕜) :
    supportFinset x = Finset.univ.filter (fun j ↦ x j ≠ 0) := by
  unfold supportFinset
  congr

@[simp]
theorem mem_supportFinset_iff {𝕜 n : Type*} [Zero 𝕜] [Fintype n] {x : n → 𝕜} {j : n} :
    j ∈ supportFinset x ↔ x j ≠ 0 := by
  classical
  simp [supportFinset]

/-- A vector `x : n → 𝕜` is `K`-sparse if at most `K` of its entries are nonzero. -/
def IsKSparse {𝕜 n : Type*} [Zero 𝕜] [Fintype n] (K : ℕ) (x : n → 𝕜) : Prop :=
  (supportFinset x).card ≤ K

theorem isKSparse_def {𝕜 n : Type*} [Zero 𝕜] [Fintype n] (K : ℕ) (x : n → 𝕜) :
    IsKSparse K x = ((supportFinset x).card ≤ K) := by rfl

@[simp]
theorem isKSparse_iff {𝕜 n : Type*} [Zero 𝕜] [Fintype n] {K : ℕ} {x : n → 𝕜} :
    IsKSparse K x ↔ (supportFinset x).card ≤ K := by rfl

/-- Permutation of the entries of a vector `x : n → 𝕜` by `π : Equiv.Perm n`. -/
def permuteVec {𝕜 n : Type*} (π : Equiv.Perm n) (x : n → 𝕜) : n → 𝕜 :=
  fun j ↦ x (π.symm j)

theorem permuteVec_def {𝕜 n : Type*} (π : Equiv.Perm n) (x : n → 𝕜) :
    permuteVec π x = fun j ↦ x (π.symm j) := by rfl

@[simp]
theorem permuteVec_apply {𝕜 n : Type*} (π : Equiv.Perm n) (x : n → 𝕜) (j : n) :
    permuteVec π x j = x (π.symm j) := by rfl

theorem norm_toLp_permuteVec {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (π : Equiv.Perm n) (x : n → 𝕜) :
    ‖WithLp.toLp 2 (permuteVec π x)‖ = ‖WithLp.toLp 2 x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp π.symm (fun j ↦ ‖x j‖ ^ 2)

/-- **Definition 13 (`(K, δ, p)`-Weak Restricted Isometry Property, lines 750–756)**:
An `M × N` frame `F` satisfies the `(K, δ, p)`-Weak RIP if for every `K`-sparse vector `x ∈ ℂ^N`,
a uniform random permutation `y` of `x`'s entries satisfies
`(1 - δ) ‖y‖² ≤ ‖F y‖² ≤ (1 + δ) ‖y‖²` with probability at least `1 - p` (and exceeding `1 - p`
for nonzero `x`). -/
def HasWeakRIP {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (K : ℕ) (δ p : ℝ) : Prop :=
  ∀ x : n → 𝕜, IsKSparse K x →
    1 - p ≤
      ((Finset.univ.filter (fun π : Equiv.Perm n ↦
        (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
          ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
        ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
          (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2)).card : ℝ) /
        (Fintype.card (Equiv.Perm n) : ℝ)

theorem hasWeakRIP_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (K : ℕ) (δ p : ℝ) :
    HasWeakRIP F K δ p =
      (∀ x : n → 𝕜, IsKSparse K x →
        1 - p ≤
          ((Finset.univ.filter (fun π : Equiv.Perm n ↦
            (1 - δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2 ≤
              ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ∧
            ‖F.toEuclideanLin (WithLp.toLp 2 (permuteVec π x))‖ ^ 2 ≤
              (1 + δ) * ‖WithLp.toLp 2 (permuteVec π x)‖ ^ 2)).card : ℝ) /
            (Fintype.card (Equiv.Perm n) : ℝ)) := by rfl

/-! ### Section V-B: One-Step Thresholding (OST) and Sparse Signal Reconstruction -/

/-- Numerical constant `c₁ = 37 e` from Theorem 15 (`thm:RSP`, line 847). -/
noncomputable def c1_ost : ℝ := 37 * Real.exp 1

/-- Numerical constant `c₂ = 2 / (1 - e^{-1/2})` from Theorem 15 (`thm:RSP`, line 847). -/
noncomputable def c2_ost : ℝ := 2 / (1 - Real.exp (- (1 / 2 : ℝ)))

/-- Numerical constant `c₃ = 1 + e^{-1/2} / (1 - e^{-1/2})` from Theorem 15 (`thm:RSP`,
line 847). -/
noncomputable def c3_ost : ℝ :=
  1 + Real.exp (- (1 / 2 : ℝ)) / (1 - Real.exp (- (1 / 2 : ℝ)))

theorem c1_ost_def : c1_ost = 37 * Real.exp 1 := by rfl
theorem c2_ost_def : c2_ost = 2 / (1 - Real.exp (- (1 / 2 : ℝ))) := by rfl
theorem c3_ost_def :
    c3_ost = 1 + Real.exp (- (1 / 2 : ℝ)) / (1 - Real.exp (- (1 / 2 : ℝ))) := by rfl

/-- Signal-to-noise ratio `SNR := ‖x‖² / E[‖e‖²] = ‖x‖² / (M σ²)` for noise `e ∈ ℂ^M` with i.i.d.
mean-zero variance-`σ²` entries (lines 788–800). -/
noncomputable def snr {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (M : ℕ) (x : n → 𝕜) (σ : ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖ ^ 2 / ((M : ℝ) * σ ^ 2)

theorem snr_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (M : ℕ) (x : n → 𝕜) (σ : ℝ) :
    snr M x σ = ‖WithLp.toLp 2 x‖ ^ 2 / ((M : ℝ) * σ ^ 2) := by rfl

/-- Entries of `x` above the noise floor:
`𝒯_σ(t) := {j : |x_j| > (2√2 / (1 - t)) √(2 σ² log N)}` (lines 801–804). -/
noncomputable def noiseFloorSupport {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (x : n → 𝕜) (σ t : ℝ) : Finset n :=
  by classical exact Finset.univ.filter fun j ↦
    (2 * Real.sqrt 2 / (1 - t)) * Real.sqrt (2 * σ ^ 2 * Real.log (Fintype.card n)) < ‖x j‖

@[simp]
theorem mem_noiseFloorSupport_iff {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {x : n → 𝕜} {σ t : ℝ} {j : n} :
    j ∈ noiseFloorSupport x σ t ↔
      (2 * Real.sqrt 2 / (1 - t)) * Real.sqrt (2 * σ ^ 2 * Real.log (Fintype.card n)) < ‖x j‖ := by
  classical
  simp [noiseFloorSupport]

/-- Entries of `x` above the self-interference floor:
`𝒯_μ(t) := {j : |x_j| > (20 / t) μ_F ‖x‖ √(2 log N)}` (lines 805–807). -/
noncomputable def selfInterferenceFloorSupport {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] (F : Matrix m n 𝕜) (x : n → 𝕜) (t : ℝ) : Finset n :=
  Finset.univ.filter fun j ↦
    (20 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
      Real.sqrt (2 * Real.log (Fintype.card n)) < ‖x j‖

@[simp]
theorem mem_selfInterferenceFloorSupport_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] {F : Matrix m n 𝕜} {x : n → 𝕜} {t : ℝ} {j : n} :
    j ∈ selfInterferenceFloorSupport F x t ↔
      (20 / t) * worstCaseCoherence F * ‖WithLp.toLp 2 x‖ *
        Real.sqrt (2 * Real.log (Fintype.card n)) < ‖x j‖ := by
  simp [selfInterferenceFloorSupport]

/-- Threshold `λ` from Theorem 15 (`thm:RSP`, lines 827–829):
`λ = √(2 σ² log N) max {(10 / t) μ_F √(M · SNR), √2 / (1 - t)}`. -/
noncomputable def ostThreshold {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (x : n → 𝕜) (σ t : ℝ) : ℝ :=
  Real.sqrt (2 * σ ^ 2 * Real.log (Fintype.card n)) *
    max ((10 / t) * worstCaseCoherence F *
        Real.sqrt ((Fintype.card m : ℝ) * snr (Fintype.card m) x σ))
      (Real.sqrt 2 / (1 - t))

theorem ostThreshold_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (x : n → 𝕜) (σ t : ℝ) :
    ostThreshold F x σ t =
      Real.sqrt (2 * σ ^ 2 * Real.log (Fintype.card n)) *
        max ((10 / t) * worstCaseCoherence F *
            Real.sqrt ((Fintype.card m : ℝ) * snr (Fintype.card m) x σ))
          (Real.sqrt 2 / (1 - t)) := by rfl

/-- Signal proxy `z = F^* y` in **Algorithm 2 (One-Step Thresholding, line 817)**. -/
def ostProxy {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (y : m → 𝕜) : n → 𝕜 :=
  Fᴴ *ᵥ y

theorem ostProxy_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (y : m → 𝕜) :
    ostProxy F y = Fᴴ *ᵥ y := by rfl

@[simp]
theorem ostProxy_apply {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (F : Matrix m n 𝕜) (y : m → 𝕜) (j : n) :
    ostProxy F y j = (Fᴴ *ᵥ y) j := by rfl

/-- Estimated support `K̂ = {j : |z_j| > λ}` in **Algorithm 2 (One-Step Thresholding,
line 818)**. -/
noncomputable def ostSupport {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (F : Matrix m n 𝕜) (y : m → 𝕜) (lam : ℝ) : Finset n :=
  by classical exact Finset.univ.filter fun j ↦ lam < ‖ostProxy F y j‖

@[simp]
theorem mem_ostSupport_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {F : Matrix m n 𝕜} {y : m → 𝕜} {lam : ℝ} {j : n} :
    j ∈ ostSupport F y lam ↔ lam < ‖ostProxy F y j‖ := by
  classical
  simp [ostSupport]

/-- Submatrix `F_S : Matrix m S 𝕜` obtained by restricting the columns of `F` to `S : Finset n`. -/
def subframeMatrix {𝕜 m n : Type*} (F : Matrix m n 𝕜) (S : Finset n) : Matrix m S 𝕜 :=
  F.submatrix id Subtype.val

theorem subframeMatrix_def {𝕜 m n : Type*} (F : Matrix m n 𝕜) (S : Finset n) :
    subframeMatrix F S = F.submatrix id Subtype.val := by rfl

@[simp]
theorem subframeMatrix_apply {𝕜 m n : Type*} (F : Matrix m n 𝕜) (S : Finset n) (i : m) (j : S) :
    subframeMatrix F S i j = F i j.1 := by rfl

/-- Reconstructed signal `x̂ ∈ 𝕜^n` produced by **Algorithm 2 (One-Step Thresholding,
lines 816–820)** using the Moore–Penrose pseudoinverse `(F_{K̂})^† y` on `K̂` and `0` outside
`K̂`. -/
noncomputable def ostReconstruct {𝕜 m n : Type*} [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (y : m → 𝕜) (lam : ℝ) : n → 𝕜 :=
  let K_hat := ostSupport F y lam
  let x_K := (subframeMatrix F K_hat).pinv *ᵥ y
  fun j ↦ if h : j ∈ K_hat then x_K ⟨j, h⟩ else 0

theorem ostReconstruct_def {𝕜 m n : Type*} [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n 𝕜) (y : m → 𝕜) (lam : ℝ) :
    ostReconstruct F y lam =
      fun j ↦ if h : j ∈ ostSupport F y lam then
        ((subframeMatrix F (ostSupport F y lam)).pinv *ᵥ y) ⟨j, h⟩
      else 0 := by rfl

/-- Restriction `x_S : n → 𝕜` of a vector `x : n → 𝕜` to a subset `S : Finset n` (setting entries
outside `S` to `0`). -/
def restrictToFinset {𝕜 n : Type*} [Zero 𝕜] [DecidableEq n] (x : n → 𝕜) (S : Finset n) : n → 𝕜 :=
  fun j ↦ if j ∈ S then x j else 0

theorem restrictToFinset_def {𝕜 n : Type*} [Zero 𝕜] [DecidableEq n]
    (x : n → 𝕜) (S : Finset n) :
    restrictToFinset x S = fun j ↦ if j ∈ S then x j else 0 := by rfl

@[simp]
theorem restrictToFinset_apply {𝕜 n : Type*} [Zero 𝕜] [DecidableEq n]
    (x : n → 𝕜) (S : Finset n) (j : n) :
    restrictToFinset x S j = if j ∈ S then x j else 0 := by rfl

/-- Signal `x_T` retaining the entries of `x` in `𝒯_σ(t) ∩ 𝒯_μ(t)` (which has cardinality
`T := |𝒯_σ(t) ∩ 𝒯_μ(t)|`, lines 841–845). -/
noncomputable def aboveFloorApprox {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (x : n → 𝕜) (σ t : ℝ) : n → 𝕜 :=
  restrictToFinset x (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t)

theorem aboveFloorApprox_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (F : Matrix m n 𝕜) (x : n → 𝕜) (σ t : ℝ) :
    aboveFloorApprox F x σ t =
      restrictToFinset x (noiseFloorSupport x σ t ∩ selfInterferenceFloorSupport F x t) := by rfl

end Papers.arxiv_1105_4279
