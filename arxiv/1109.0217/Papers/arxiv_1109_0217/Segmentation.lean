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

public import Papers.arxiv_1109_0217.Shrinkage
public import Papers.arxiv_1109_0217.Thresholding

/-!
# Tight-Frame Vessel Segmentation Algorithm and Convergence Theorem

Formalization of the boundary-masked tight-frame denoising update (Step (iii)), the complete
iterative segmentation procedure (Algorithm 1), and its finite-step convergence to a binary image
(Theorem 1) from Section III of Xiaohao Cai, Raymond Chan, Serena Morigi, and Fiorella Sgallari,
*"Vessel Segmentation in Medical Imaging Using a Tight-Frame Based Algorithm"*,
`arXiv:1109.0217v1`.

## Main declarations

* `Papers.arxiv_1109_0217.boundaryMaskMatrix`,
  `Papers.arxiv_1109_0217.maskedFrameUpdate`,
  `Papers.arxiv_1109_0217.maskedFrameUpdate_apply`,
  `Papers.arxiv_1109_0217.maskedFrameUpdate_eq_of_notMem`,
  `Papers.arxiv_1109_0217.maskedFrameUpdate_eq_frameShrinkage_of_mem`,
  `Papers.arxiv_1109_0217.maskedFrameUpdate_eq_self_of_empty`.
* `Papers.arxiv_1109_0217.segmentationStep`,
  `Papers.arxiv_1109_0217.segmentationIterateFrom`,
  `Papers.arxiv_1109_0217.segmentationHalfStepFrom`,
  `Papers.arxiv_1109_0217.segmentationIterateGrid`,
  `Papers.arxiv_1109_0217.segmentationHalfStepGrid`,
  `Papers.arxiv_1109_0217.segmentationIterate2D`,
  `Papers.arxiv_1109_0217.segmentationHalfStep2D`,
  `Papers.arxiv_1109_0217.segmentationIterate3D`,
  `Papers.arxiv_1109_0217.segmentationHalfStep3D`.
* `Papers.arxiv_1109_0217.segmentationIterateFrom_outside_binary`,
  `Papers.arxiv_1109_0217.segmentationIterateFrom_succ_snd_subset`,
  `Papers.arxiv_1109_0217.segmentationIterateFrom_card_add_two_le`,
  `Papers.arxiv_1109_0217.segmentationIterateFrom_card_bound`,
  `Papers.arxiv_1109_0217.tightFrameSegmentation_converges`,
  `Papers.arxiv_1109_0217.tightFrameSegmentationGrid_converges`,
  `Papers.arxiv_1109_0217.tightFrameSegmentation2D_converges`,
  `Papers.arxiv_1109_0217.tightFrameSegmentation3D_converges`,
  `Papers.arxiv_1109_0217.segmentationHalfStepFrom_eq_of_isBinaryImage`,
  `Papers.arxiv_1109_0217.vesselCrossSection2D_segmentation_converges`.

## Source correspondence

* Section III, `arXiv:1109.0217v1`:
  - Step (iii) boundary-masked tight-frame update (Eq. (14), lines 492–514):
    `boundaryMaskMatrix`, `maskedFrameUpdate`, `maskedFrameUpdate_apply`,
    `maskedFrameUpdate_eq_of_notMem`, `maskedFrameUpdate_eq_frameShrinkage_of_mem`,
    `maskedFrameUpdate_eq_self_of_empty`.
  - Algorithm 1 (lines 528–543): `segmentationStep`, `segmentationIterateFrom`,
    `segmentationHalfStepFrom`, `segmentationIterateGrid`, `segmentationHalfStepGrid`,
    `segmentationIterate2D`, `segmentationHalfStep2D`, `segmentationIterate3D`,
    `segmentationHalfStep3D`.
  - Theorem 1 (TeX label `thm1`,
    `Vessel_Segmentation_in_Medical_Imaging_Using_a_Tight-Frame_Based_Algorithm.tex:546-559`):
    `segmentationIterateFrom_outside_binary`, `segmentationIterateFrom_succ_snd_subset`,
    `segmentationIterateFrom_card_add_two_le`, `segmentationIterateFrom_card_bound`,
    `tightFrameSegmentation_converges`, `tightFrameSegmentationGrid_converges`,
    `tightFrameSegmentation2D_converges`, `tightFrameSegmentation3D_converges`,
    `segmentationHalfStepFrom_eq_of_isBinaryImage`.

## Formalization notes

* For the $i = 0$ cardinality step in Theorem 1 (`|\Lambda^{(1)}| \le |\Omega| - 2` rather
  than `|\Lambda^{(1)}| < |\Lambda^{(0)}|`, while `|\Lambda^{(i+1)}| \le |\Lambda^{(i)}| - 2` holds
  for all $i \ge 1$), see `Papers/arxiv_1109_0217/Thresholding.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1109_0217

/-! ### 1. Step (iii): Boundary-masked tight-frame denoising update -/

section MaskedUpdate

/-- Diagonal indicator matrix `P^{(i+1)}` with entry `1` on `Λ` and `0` outside `Λ`. -/
noncomputable def boundaryMaskMatrix {Ω : Type*} [DecidableEq Ω] (Λ : Finset Ω) :
    Matrix Ω Ω ℝ :=
  Matrix.diagonal fun j ↦ if j ∈ Λ then 1 else 0

/-- Definitional unfolding of `boundaryMaskMatrix`. -/
theorem boundaryMaskMatrix_def {Ω : Type*} [DecidableEq Ω] (Λ : Finset Ω) :
    boundaryMaskMatrix Λ = Matrix.diagonal fun j ↦ if j ∈ Λ then 1 else 0 := by
  rfl

/-- Step (iii) boundary-masked tight-frame update
`f^{(i+1)} = (I - P^{(i+1)}) f^{(i+1/2)} + P^{(i+1)} Aᵀ T_λ(A f^{(i+1/2)})`. -/
noncomputable def maskedFrameUpdate {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (Λ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ) : Ω → ℝ :=
  Matrix.mulVec ((1 : Matrix Ω Ω ℝ) - boundaryMaskMatrix Λ) fHalf +
    Matrix.mulVec (boundaryMaskMatrix Λ) (frameShrinkage A lam fHalf)

/-- Definitional unfolding of `maskedFrameUpdate`. -/
theorem maskedFrameUpdate_def {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (Λ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ) :
    maskedFrameUpdate Λ A lam fHalf =
      Matrix.mulVec ((1 : Matrix Ω Ω ℝ) - boundaryMaskMatrix Λ) fHalf +
        Matrix.mulVec (boundaryMaskMatrix Λ) (frameShrinkage A lam fHalf) := by
  rfl

/-- Coordinatewise characterization of `maskedFrameUpdate`: pixels in `Λ` receive the
tight-frame shrinkage value, while pixels outside `Λ` retain `fHalf j`. -/
@[simp, grind =]
theorem maskedFrameUpdate_apply {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (Λ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ) (j : Ω) :
    maskedFrameUpdate Λ A lam fHalf j =
      if j ∈ Λ then frameShrinkage A lam fHalf j else fHalf j := by
  rw [maskedFrameUpdate_def, boundaryMaskMatrix_def, Pi.add_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  split_ifs <;> ring

/-- Outside `Λ`, `maskedFrameUpdate` leaves pixel intensities unchanged. -/
theorem maskedFrameUpdate_eq_of_notMem {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    {Λ : Finset Ω} (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ) {j : Ω} (hj : j ∉ Λ) :
    maskedFrameUpdate Λ A lam fHalf j = fHalf j := by
  simp [hj]

/-- Inside `Λ`, `maskedFrameUpdate` applies tight-frame soft-thresholding shrinkage. -/
theorem maskedFrameUpdate_eq_frameShrinkage_of_mem {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] {Λ : Finset Ω} (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ)
    {j : Ω} (hj : j ∈ Λ) :
    maskedFrameUpdate Λ A lam fHalf j = frameShrinkage A lam fHalf j := by
  simp [hj]

/-- When the boundary set is empty, `maskedFrameUpdate` is the identity on `fHalf`. -/
@[simp]
theorem maskedFrameUpdate_eq_self_of_empty {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (A : Matrix M Ω ℝ) (lam : M → ℝ) (fHalf : Ω → ℝ) :
    maskedFrameUpdate ∅ A lam fHalf = fHalf := by
  ext j
  simp

/-- Every pixel outside `Λ' := nextBoundarySet Λ f` has binary value `0` or `1` after Step (iii). -/
theorem maskedFrameUpdate_nextBoundarySet_outside_binary {M Ω : Type*} [Fintype M] [Fintype Ω]
    [DecidableEq Ω] (Λ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ)
    {j : Ω} (hj : j ∉ nextBoundarySet Λ f) :
    maskedFrameUpdate (nextBoundarySet Λ f) A lam (contrastThresholdStep Λ f) j = 0 ∨
      maskedFrameUpdate (nextBoundarySet Λ f) A lam (contrastThresholdStep Λ f) j = 1 := by
  rw [maskedFrameUpdate_eq_of_notMem _ _ _ hj]
  rw [mem_nextBoundarySet_iff, not_and_or] at hj
  obtain ⟨h0, h1⟩ := contrastThresholdStep_mem_Icc Λ f j
  rcases hj with hle0 | hge1
  · exact Or.inl (le_antisymm (not_lt.mp hle0) h0)
  · exact Or.inr (le_antisymm h1 (not_lt.mp hge1))

end MaskedUpdate

/-! ### 2. Algorithm 1 iteration and finite-step binary convergence (Theorem 1) -/

section AlgorithmIteration

/-- One full iteration `(f^{(i)}, Λ^{(i)}) ↦ (f^{(i+1)}, Λ^{(i+1)})` of Algorithm 1 combining
Steps (i)–(ii) (`contrastThresholdStep` and `nextBoundarySet`) with Step (iii)
(`maskedFrameUpdate`). -/
noncomputable def segmentationStep {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (A : Matrix M Ω ℝ) (lam : M → ℝ) (state : (Ω → ℝ) × Finset Ω) : (Ω → ℝ) × Finset Ω :=
  let Λ' := nextBoundarySet state.2 state.1
  (maskedFrameUpdate Λ' A lam (contrastThresholdStep state.2 state.1), Λ')

/-- Definitional unfolding of `segmentationStep`. -/
theorem segmentationStep_def {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (A : Matrix M Ω ℝ) (lam : M → ℝ) (state : (Ω → ℝ) × Finset Ω) :
    segmentationStep A lam state =
      let Λ' := nextBoundarySet state.2 state.1
      (maskedFrameUpdate Λ' A lam (contrastThresholdStep state.2 state.1), Λ') := by
  rfl

/-- State sequence `(f^{(k)}, Λ^{(k)})` of Algorithm 1 starting from `(f, Λ₀)`. -/
noncomputable def segmentationIterateFrom {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ) :
    ℕ → (Ω → ℝ) × Finset Ω
  | 0 => (f, Λ₀)
  | k + 1 => segmentationStep A lam (segmentationIterateFrom Λ₀ A lam f k)

/-- Half-step thresholded image `f^{(k + 1/2)}` produced at iteration `k` of Algorithm 1. -/
noncomputable def segmentationHalfStepFrom {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]
    (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  let st := segmentationIterateFrom Λ₀ A lam f k
  contrastThresholdStep st.2 st.1

/-- Algorithm 1 state sequence on a `d`-dimensional grid initialized with
`Λ₀ = initialBoundarySetGrid ε f`. -/
noncomputable def segmentationIterateGrid {M : Type*} [Fintype M] {d : ℕ} {N : Fin d → ℕ}
    (A : Matrix M (∀ a : Fin d, Fin (N a)) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : (∀ a : Fin d, Fin (N a)) → ℝ) (k : ℕ) :
    ((∀ a : Fin d, Fin (N a)) → ℝ) × Finset (∀ a : Fin d, Fin (N a)) :=
  segmentationIterateFrom (initialBoundarySetGrid ε f) A lam f k

/-- Half-step thresholded image `f^{(k + 1/2)}` of Algorithm 1 on a `d`-dimensional grid. -/
noncomputable def segmentationHalfStepGrid {M : Type*} [Fintype M] {d : ℕ} {N : Fin d → ℕ}
    (A : Matrix M (∀ a : Fin d, Fin (N a)) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : (∀ a : Fin d, Fin (N a)) → ℝ) (k : ℕ) : (∀ a : Fin d, Fin (N a)) → ℝ :=
  segmentationHalfStepFrom (initialBoundarySetGrid ε f) A lam f k

/-- Algorithm 1 state sequence on a 2D pixel grid initialized with
`Λ₀ = initialBoundarySet2D ε f`. -/
noncomputable def segmentationIterate2D {M : Type*} [Fintype M] {nr nc : ℕ}
    (A : Matrix M (Fin nr × Fin nc) ℝ) (lam : M → ℝ) (ε : ℝ) (f : Fin nr × Fin nc → ℝ) (k : ℕ) :
    (Fin nr × Fin nc → ℝ) × Finset (Fin nr × Fin nc) :=
  segmentationIterateFrom (initialBoundarySet2D ε f) A lam f k

/-- Half-step thresholded image `f^{(k + 1/2)}` of Algorithm 1 on a 2D pixel grid. -/
noncomputable def segmentationHalfStep2D {M : Type*} [Fintype M] {nr nc : ℕ}
    (A : Matrix M (Fin nr × Fin nc) ℝ) (lam : M → ℝ) (ε : ℝ) (f : Fin nr × Fin nc → ℝ) (k : ℕ) :
    Fin nr × Fin nc → ℝ :=
  segmentationHalfStepFrom (initialBoundarySet2D ε f) A lam f k

/-- Algorithm 1 state sequence on a 3D voxel grid initialized with
`Λ₀ = initialBoundarySet3D ε f`. -/
noncomputable def segmentationIterate3D {M : Type*} [Fintype M] {n₁ n₂ n₃ : ℕ}
    (A : Matrix M (Fin n₁ × Fin n₂ × Fin n₃) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ) (k : ℕ) :
    (Fin n₁ × Fin n₂ × Fin n₃ → ℝ) × Finset (Fin n₁ × Fin n₂ × Fin n₃) :=
  segmentationIterateFrom (initialBoundarySet3D ε f) A lam f k

/-- Half-step thresholded image `f^{(k + 1/2)}` of Algorithm 1 on a 3D voxel grid. -/
noncomputable def segmentationHalfStep3D {M : Type*} [Fintype M] {n₁ n₂ n₃ : ℕ}
    (A : Matrix M (Fin n₁ × Fin n₂ × Fin n₃) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ) (k : ℕ) : Fin n₁ × Fin n₂ × Fin n₃ → ℝ :=
  segmentationHalfStepFrom (initialBoundarySet3D ε f) A lam f k

section Convergence
variable {M Ω : Type*} [Fintype M] [Fintype Ω] [DecidableEq Ω]

/-- The candidate boundary set `Λ^{(k+1)}` at step `k + 1` equals
`nextBoundarySet Λ^{(k)} f^{(k)}`. -/
@[simp]
theorem segmentationIterateFrom_succ_snd (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) (k : ℕ) :
    (segmentationIterateFrom Λ₀ A lam f (k + 1)).2 =
      nextBoundarySet (segmentationIterateFrom Λ₀ A lam f k).2
        (segmentationIterateFrom Λ₀ A lam f k).1 := by
  rfl

/-- Stopping criterion equivalence at iteration `k`: `f^{(k+1/2)}` is binary if and only if
`Λ^{(k+1)} = ∅`. -/
theorem isBinaryImage_segmentationHalfStepFrom_iff_succ_snd_eq_empty (Λ₀ : Finset Ω)
    (A : Matrix M Ω ℝ) (lam : M → ℝ) (f : Ω → ℝ) (k : ℕ) :
    IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f k) ↔
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).2 = ∅ :=
  isBinaryImage_contrastThresholdStep_iff_nextBoundarySet_eq_empty _ _

/-- At every step `k + 1 ≥ 1`, all pixels outside `Λ^{(k+1)}` take binary values `{0, 1}`. -/
theorem segmentationIterateFrom_outside_binary (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) (k : ℕ) {j : Ω} (hj : j ∉ (segmentationIterateFrom Λ₀ A lam f (k + 1)).2) :
    (segmentationIterateFrom Λ₀ A lam f (k + 1)).1 j = 0 ∨
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).1 j = 1 :=
  maskedFrameUpdate_nextBoundarySet_outside_binary _ A lam _ hj

/-- Monotonicity of candidate boundary sets for `k ≥ 1`: `Λ^{(k+2)} ⊆ Λ^{(k+1)}`. -/
theorem segmentationIterateFrom_succ_snd_subset (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) (k : ℕ) :
    (segmentationIterateFrom Λ₀ A lam f (k + 2)).2 ⊆
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).2 :=
  nextBoundarySet_subset_of_outside_binary fun _ hj ↦
    segmentationIterateFrom_outside_binary Λ₀ A lam f k hj

/-- Strict two-pixel cardinality drop at every non-binary step `k + 1 ≥ 1`:
`|Λ^{(k+2)}| + 2 ≤ |Λ^{(k+1)}|`. -/
theorem segmentationIterateFrom_card_add_two_le (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) (k : ℕ) (hnb : ¬ IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f (k + 1))) :
    (segmentationIterateFrom Λ₀ A lam f (k + 2)).2.card + 2 ≤
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).2.card :=
  card_nextBoundarySet_add_two_le_card
    (fun _ hj ↦
      (segmentationIterateFrom_outside_binary Λ₀ A lam f k hj).imp le_of_eq fun h1 ↦
        le_of_eq h1.symm)
    hnb

/-- Quantitative cardinality bound along non-binary prefixes: if steps `0, 1, …, k` are all
non-binary, then `|Λ^{(k+1)}| + 2(k + 1) ≤ |Ω|`. -/
theorem segmentationIterateFrom_card_bound (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) :
    ∀ k : ℕ, (∀ m ≤ k, ¬ IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f m)) →
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).2.card + 2 * (k + 1) ≤ Fintype.card Ω
  | 0, hnb => by
      simpa using card_nextBoundarySet_add_two_le_card_univ (hnb 0 le_rfl)
  | k + 1, hnb => by
      have hprev := segmentationIterateFrom_card_bound Λ₀ A lam f k fun m hm ↦
        hnb m (hm.trans (Nat.le_succ k))
      have hstep := segmentationIterateFrom_card_add_two_le Λ₀ A lam f k (hnb (k + 1) le_rfl)
      change (segmentationIterateFrom Λ₀ A lam f (k + 2)).2.card + 2 * (k + 2) ≤ Fintype.card Ω
      omega

/-- **Theorem 1** (TeX label `thm1`,
`Vessel_Segmentation_in_Medical_Imaging_Using_a_Tight-Frame_Based_Algorithm.tex:546-548`): on any
finite image domain `Ω`, Algorithm 1 terminates at a binary half-step image `f^{(k + 1/2)}` (with
`Λ^{(k + 1)} = ∅`) in at most `|Ω| / 2` steps. -/
theorem tightFrameSegmentation_converges (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ) (lam : M → ℝ)
    (f : Ω → ℝ) :
    ∃ k : ℕ, 2 * k ≤ Fintype.card Ω ∧
      IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f k) ∧
      (segmentationIterateFrom Λ₀ A lam f (k + 1)).2 = ∅ := by
  by_cases hex : ∃ m ≤ Fintype.card Ω / 2, IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f m)
  · obtain ⟨k, hk, hbin⟩ := hex
    exact ⟨k, by omega, hbin,
      (isBinaryImage_segmentationHalfStepFrom_iff_succ_snd_eq_empty Λ₀ A lam f k).mp hbin⟩
  · push Not at hex
    have hbound := segmentationIterateFrom_card_bound Λ₀ A lam f (Fintype.card Ω / 2) hex
    omega

/-- Once `f^{(k + 1/2)}` becomes binary, all subsequent iterations leave the binary image
unchanged and maintain `Λ^{(m)} = ∅` for all `m > k`. -/
theorem segmentationHalfStepFrom_eq_of_isBinaryImage (Λ₀ : Finset Ω) (A : Matrix M Ω ℝ)
    (lam : M → ℝ) (f : Ω → ℝ) {k : ℕ}
    (hbin : IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f k)) :
    ∀ m : ℕ,
      (segmentationIterateFrom Λ₀ A lam f (k + 1 + m)).2 = ∅ ∧
      (segmentationIterateFrom Λ₀ A lam f (k + 1 + m)).1 = segmentationHalfStepFrom Λ₀ A lam f k ∧
      segmentationHalfStepFrom Λ₀ A lam f (k + m) = segmentationHalfStepFrom Λ₀ A lam f k ∧
      IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f (k + m))
  | 0 => by
      have hempty : (segmentationIterateFrom Λ₀ A lam f (k + 1)).2 = ∅ :=
        (isBinaryImage_segmentationHalfStepFrom_iff_succ_snd_eq_empty Λ₀ A lam f k).mp hbin
      have himg : (segmentationIterateFrom Λ₀ A lam f (k + 1)).1 =
          segmentationHalfStepFrom Λ₀ A lam f k := by
        simp only [segmentationIterateFrom, segmentationStep_def, segmentationHalfStepFrom]
        rw [← segmentationIterateFrom_succ_snd, hempty, maskedFrameUpdate_eq_self_of_empty]
      exact ⟨hempty, himg, rfl, hbin⟩
  | m + 1 => by
      obtain ⟨hempty_m, himg_m, -, -⟩ :=
        segmentationHalfStepFrom_eq_of_isBinaryImage Λ₀ A lam f hbin m
      have hhalf_step :
          segmentationHalfStepFrom Λ₀ A lam f (k + (m + 1)) =
            segmentationHalfStepFrom Λ₀ A lam f k := by
        have hidx : k + (m + 1) = k + 1 + m := by omega
        rw [hidx, segmentationHalfStepFrom, hempty_m, himg_m]
        ext j
        rcases isBinaryImage_iff.mp hbin j with hj0 | hj1
        · exact (contrastThresholdStep_eq_zero_of_nonpos ∅ (le_of_eq hj0)).trans hj0.symm
        · exact (contrastThresholdStep_eq_one_of_one_le ∅ (le_of_eq hj1.symm)).trans hj1.symm
      have hbin_step : IsBinaryImage (segmentationHalfStepFrom Λ₀ A lam f (k + (m + 1))) := by
        rw [hhalf_step]
        exact hbin
      have hempty_next : (segmentationIterateFrom Λ₀ A lam f (k + 1 + (m + 1))).2 = ∅ := by
        have hidx : k + 1 + (m + 1) = (k + (m + 1)) + 1 := by omega
        rw [hidx]
        exact (isBinaryImage_segmentationHalfStepFrom_iff_succ_snd_eq_empty
          Λ₀ A lam f (k + (m + 1))).mp hbin_step
      have himg_next : (segmentationIterateFrom Λ₀ A lam f (k + 1 + (m + 1))).1 =
          segmentationHalfStepFrom Λ₀ A lam f k := by
        have hidx : k + 1 + (m + 1) = (k + (m + 1)) + 1 := by omega
        rw [hidx, segmentationIterateFrom, segmentationStep_def]
        dsimp only
        have hsnd :
            nextBoundarySet (segmentationIterateFrom Λ₀ A lam f (k + (m + 1))).2
              (segmentationIterateFrom Λ₀ A lam f (k + (m + 1))).1 = ∅ := by
          rw [← segmentationIterateFrom_succ_snd, ← hidx, hempty_next]
        rw [hsnd, maskedFrameUpdate_eq_self_of_empty]
        exact hhalf_step
      exact ⟨hempty_next, himg_next, hhalf_step, hbin_step⟩

end Convergence

/-- Finite-step binary convergence of Algorithm 1 on a `d`-dimensional grid (`d`-dimensional
specialization of Theorem 1, TeX label `thm1`). -/
theorem tightFrameSegmentationGrid_converges {M : Type*} [Fintype M] {d : ℕ} {N : Fin d → ℕ}
    (A : Matrix M (∀ a : Fin d, Fin (N a)) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : (∀ a : Fin d, Fin (N a)) → ℝ) :
    ∃ k : ℕ, 2 * k ≤ Fintype.card (∀ a : Fin d, Fin (N a)) ∧
      IsBinaryImage (segmentationHalfStepGrid A lam ε f k) ∧
      (segmentationIterateGrid A lam ε f (k + 1)).2 = ∅ :=
  tightFrameSegmentation_converges (initialBoundarySetGrid ε f) A lam f

/-- Finite-step binary convergence of Algorithm 1 on a 2D pixel grid (2D specialization of
Theorem 1, TeX label `thm1`). -/
theorem tightFrameSegmentation2D_converges {M : Type*} [Fintype M] {nr nc : ℕ}
    (A : Matrix M (Fin nr × Fin nc) ℝ) (lam : M → ℝ) (ε : ℝ) (f : Fin nr × Fin nc → ℝ) :
    ∃ k : ℕ, 2 * k ≤ nr * nc ∧
      IsBinaryImage (segmentationHalfStep2D A lam ε f k) ∧
      (segmentationIterate2D A lam ε f (k + 1)).2 = ∅ := by
  obtain ⟨k, hk, hbin, hempty⟩ :=
    tightFrameSegmentation_converges (initialBoundarySet2D ε f) A lam f
  exact ⟨k, by simpa [Fintype.card_prod, Fintype.card_fin] using hk, hbin, hempty⟩

/-- Finite-step binary convergence of Algorithm 1 on a 3D voxel grid (3D specialization of
Theorem 1, TeX label `thm1`). -/
theorem tightFrameSegmentation3D_converges {M : Type*} [Fintype M] {n₁ n₂ n₃ : ℕ}
    (A : Matrix M (Fin n₁ × Fin n₂ × Fin n₃) ℝ) (lam : M → ℝ) (ε : ℝ)
    (f : Fin n₁ × Fin n₂ × Fin n₃ → ℝ) :
    ∃ k : ℕ, 2 * k ≤ n₁ * (n₂ * n₃) ∧
      IsBinaryImage (segmentationHalfStep3D A lam ε f k) ∧
      (segmentationIterate3D A lam ε f (k + 1)).2 = ∅ := by
  obtain ⟨k, hk, hbin, hempty⟩ :=
    tightFrameSegmentation_converges (initialBoundarySet3D ε f) A lam f
  exact ⟨k, by simpa [Fintype.card_prod, Fintype.card_fin] using hk, hbin, hempty⟩

/-! ### 3. Non-degenerate intended-domain sanity witness -/

/-- Concrete `3 × 6` 2D cross-section profile `[0, 1/4, 1/3, 2/5, 3/4, 1]` modeling a vessel
boundary transition from background `0` to interior `1`. -/
noncomputable def vesselCrossSection2D (p : Fin 3 × Fin 6) : ℝ :=
  ![0, 1 / 4, 1 / 3, 2 / 5, 3 / 4, 1] p.2

/-- Definitional unfolding of `vesselCrossSection2D`. -/
theorem vesselCrossSection2D_def (p : Fin 3 × Fin 6) :
    vesselCrossSection2D p = ![0, 1 / 4, 1 / 3, 2 / 5, 3 / 4, 1] p.2 := by
  rfl

/-- Intended-domain execution check: on `vesselCrossSection2D` with the 2D piecewise linear
B-spline tight frame (`bSpline2DAnalysisMatrix 3 6`), soft-threshold parameter `λ ≡ 1 / 10`, and
gradient threshold `ε = 3 / 1000`, `vesselCrossSection2D` has unit dynamic range, has nonempty
active boundary slice with `m_0 = 1/3 < 2/5 = M_0`, and Algorithm 1 converges to a non-trivial
binary segmentation attaining both `0` (background) and `1` (vessel). -/
theorem vesselCrossSection2D_segmentation_converges :
    let A := bSpline2DAnalysisMatrix 3 6
    let lam := fun _ ↦ (1 / 10 : ℝ)
    let Λ₀ := initialBoundarySet2D (3 / 1000) vesselCrossSection2D
    HasUnitDynamicRange vesselCrossSection2D ∧
      Λ₀.Nonempty ∧
      boundaryMin Λ₀ vesselCrossSection2D = 1 / 3 ∧
      boundaryMax Λ₀ vesselCrossSection2D = 2 / 5 ∧
      ∃ k : ℕ, 2 * k ≤ 18 ∧
        IsBinaryImage (segmentationHalfStep2D A lam (3 / 1000) vesselCrossSection2D k) ∧
        (∃ p, segmentationHalfStep2D A lam (3 / 1000) vesselCrossSection2D k p = 0) ∧
        (∃ p, segmentationHalfStep2D A lam (3 / 1000) vesselCrossSection2D k p = 1) := by
  dsimp only
  let v : Fin 6 → ℝ := ![0, 1 / 4, 1 / 3, 2 / 5, 3 / 4, 1]
  have hf : vesselCrossSection2D = fun p : Fin 3 × Fin 6 ↦ v p.2 :=
    funext vesselCrossSection2D_def
  have hΛ : initialBoundarySet2D (3 / 1000) vesselCrossSection2D =
      (Finset.univ : Finset (Fin 3)) ×ˢ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
    rw [hf]; ext ⟨_, c⟩
    simp only [mem_initialBoundarySet2D_iff, discreteGradL1Norm2D_def, Fin.isValue,
      Finset.mem_product, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    fin_cases c <;> simp [v, gridStepNext_def] <;> norm_num
  have hμ :
      boundaryMean (initialBoundarySet2D (3 / 1000) vesselCrossSection2D) vesselCrossSection2D =
        26 / 75 := by
    rw [hΛ, hf, boundaryMean_def, Finset.sum_product, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [v]
    norm_num
  have hlo : lowerMeanSublevel (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = (Finset.univ : Finset (Fin 3)) ×ˢ ({0, 1, 2} : Finset (Fin 6)) := by
    ext ⟨_, c⟩
    rw [mem_lowerMeanSublevel_iff, hμ, hΛ, hf]
    fin_cases c <;> simp [v] <;> norm_num
  have hhi : upperMeanSuperlevel (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = (Finset.univ : Finset (Fin 3)) ×ˢ ({3, 4} : Finset (Fin 6)) := by
    ext ⟨_, c⟩
    rw [mem_upperMeanSuperlevel_iff, hμ, hΛ, hf]
    fin_cases c <;> simp [v] <;> norm_num
  have hα : boundaryAlpha (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = 487 / 1800 := by
    rw [boundaryAlpha_def, hμ, boundaryLowerMean_def, hlo, hf, Finset.sum_product,
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [v]
    norm_num
  have hβ : boundaryBeta (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = 553 / 1200 := by
    rw [boundaryBeta_def, hμ, boundaryUpperMean_def, hhi, hf, Finset.sum_product,
      Finset.card_product, Finset.card_univ, Fintype.card_fin]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [v]
    norm_num
  have hact : activeRangeSet (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = (Finset.univ : Finset (Fin 3)) ×ˢ ({2, 3} : Finset (Fin 6)) := by
    ext ⟨_, c⟩
    rw [mem_activeRangeSet_iff, hα, hβ, hΛ, hf]
    fin_cases c <;> simp [v] <;> norm_num
  have hs : (activeRangeSet (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D).Nonempty := ⟨(0, 2), by rw [hact]; simp⟩
  have hm : boundaryMin (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = 1 / 3 := by
    rw [boundaryMin_of_nonempty hs]
    refine le_antisymm ?_ (Finset.le_inf' hs _ fun ⟨_, c⟩ hc ↦ ?_)
    · have hp : ((0 : Fin 3), (2 : Fin 6)) ∈
          activeRangeSet (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
            vesselCrossSection2D := by rw [hact]; simp
      calc (activeRangeSet _ _).inf' hs vesselCrossSection2D ≤ vesselCrossSection2D (0, 2) :=
            Finset.inf'_le _ hp
        _ = 1 / 3 := by simp [vesselCrossSection2D_def]
    · rw [hact] at hc; simp only [Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [vesselCrossSection2D_def]
      · simp [vesselCrossSection2D_def]; norm_num
  have hM : boundaryMax (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
      vesselCrossSection2D = 2 / 5 := by
    rw [boundaryMax_of_nonempty hs]
    refine le_antisymm (Finset.sup'_le hs _ fun ⟨_, c⟩ hc ↦ ?_) ?_
    · rw [hact] at hc; simp only [Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [vesselCrossSection2D_def]; norm_num
      · simp [vesselCrossSection2D_def]
    · have hp : ((0 : Fin 3), (3 : Fin 6)) ∈
          activeRangeSet (initialBoundarySet2D (3 / 1000) vesselCrossSection2D)
            vesselCrossSection2D := by rw [hact]; simp
      calc (2 / 5 : ℝ) = vesselCrossSection2D (0, 3) := by simp [vesselCrossSection2D_def]
        _ ≤ (activeRangeSet _ _).sup' hs vesselCrossSection2D := Finset.le_sup' _ hp
  have hbin0 : IsBinaryImage (segmentationHalfStep2D (bSpline2DAnalysisMatrix 3 6)
      (fun _ ↦ 1 / 10) (3 / 1000) vesselCrossSection2D 0) := by
    rw [isBinaryImage_iff]; intro ⟨_, c⟩
    simp only [segmentationHalfStep2D, segmentationHalfStepFrom, segmentationIterateFrom,
      contrastThresholdStep_def, hs, ↓reduceIte, hm, hM]
    fin_cases c <;> simp [vesselCrossSection2D_def] <;> norm_num
  have hval00 : segmentationHalfStep2D (bSpline2DAnalysisMatrix 3 6)
      (fun _ ↦ 1 / 10) (3 / 1000) vesselCrossSection2D 0 (0, 0) = 0 := by
    simp only [segmentationHalfStep2D, segmentationHalfStepFrom, segmentationIterateFrom,
      contrastThresholdStep_def, hs, ↓reduceIte, hm, hM]
    simp [vesselCrossSection2D_def]
  have hval05 : segmentationHalfStep2D (bSpline2DAnalysisMatrix 3 6)
      (fun _ ↦ 1 / 10) (3 / 1000) vesselCrossSection2D 0 (0, 5) = 1 := by
    simp only [segmentationHalfStep2D, segmentationHalfStepFrom, segmentationIterateFrom,
      contrastThresholdStep_def, hs, ↓reduceIte, hm, hM]
    simp [vesselCrossSection2D_def]
  refine ⟨?_, ⟨(0, 0), by rw [hΛ]; simp⟩, hm, hM, 0, by norm_num, hbin0,
    ⟨(0, 0), hval00⟩, ⟨(0, 5), hval05⟩⟩
  rw [hasUnitDynamicRange_iff]; intro ⟨_, c⟩
  fin_cases c <;> simp [vesselCrossSection2D_def] <;> norm_num

end AlgorithmIteration

end Papers.arxiv_1109_0217
