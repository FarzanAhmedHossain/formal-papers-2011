module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.LinearAlgebra.Projectivization.CrossRatio
public import Mathlib.GroupTheory.Coxeter.Matrix
public import Papers.arxiv_1111_3511.LorentzPlane
public import Papers.arxiv_1111_3511.PolyhedralCone

import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Spherical Orthoschemes, Coxeter Obstruction, Cross-Ratio, and Realization

This module formalizes Section 6 of François Fillastre, *Polygons of the Lorentzian plane and
spherical simplexes* (`arXiv:1111.3511v3`), under standard Lean axioms:

1. **Dual extreme rays, unit vertices, and `n = 3` spherical triangles**: `orthoschemeDualRay`,
   `orthoschemeDualRayBasis`, dual-cone characterization of `closedSupportCone`,
   `orthoschemeVertex`, facet characterization `orthoschemeVertex_mem_orthoschemeFacet_iff`, and
   identification of `openOrthoscheme` at `n = 3` with `InnerProductGeometry.sphericalTriangle`.
2. **Circle arc length at `n = 2` and formalization note**: explicit `n = 2` dual rays, geodesic
   arc-length formula `cos_sphericalDist_orthoschemeVertex_fin_two`, geodesic-segment
   characterization `closedOrthoscheme_fin_two_eq`, and verification of the `n = 2` formula
   discrepancy.
3. **Acute spherical orthoschemes and Coxeter obstruction**: `IsAcuteSphericalOrthoscheme`,
   `isAcuteSphericalOrthoscheme_orthoschemeUnitNormal`,
   `not_exists_coxeter_isAcuteSphericalOrthoscheme`, and `not_cycle_sphericalCoxeterSimplex`.
4. **Cross-ratio of time-like lines**: `timelikeLine`, affine-line cross-ratio formula
   `crossRatio_affineLine`, and the Papadopoulos–Yamada cross-ratio identity
   `crossRatio_timelikeLine_hypTransMatrix`.
5. **Realization and sequential-proof formalization note**:
   `exists_angles_linearIsometryEquiv_closedOrthoscheme`,
   `exists_angles_fin_two_sphericalDist_eq`,
   and counterexamples showing why sequential solving for `φ₄` can fail on genuine `4`-facet
   acute spherical orthoschemes.

## Main declarations

- `orthoschemeDualRay`, `formalEdgeLength_toVec_orthoschemeDualRay`,
  `orthoschemeDualRayBasis`, `mem_closedSupportCone_iff_exists_nonneg`, `orthoschemeVertex`,
  `orthoschemeVertex_mem_closedOrthoscheme`, `orthoschemeVertex_mem_orthoschemeFacet_iff`,
  `image_toEuclideanSpace_openOrthoscheme_eq_sphericalTriangle`.
- `fin_two_orthoschemeDualRay_eq`, `cos_sphericalDist_orthoschemeVertex_fin_two`,
  `sphericalDist_orthoschemeVertex_fin_two_mem_Ioo`, `closedOrthoscheme_fin_two_eq`,
  `cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed`.
- `IsAcuteSphericalOrthoscheme`, `isAcuteSphericalOrthoscheme_orthoschemeUnitNormal`,
  `not_exists_coxeter_isAcuteSphericalOrthoscheme`, `not_cycle_sphericalCoxeterSimplex`.
- `timelikeLine`, `crossRatio_affineLine`, `crossRatio_timelikeLine_hypTransMatrix`.
- `exists_angles_linearIsometryEquiv_closedOrthoscheme`,
  `exists_angles_fin_two_sphericalDist_eq`, `equilateralFourOrthoscheme`,
  `isAcuteSphericalOrthoscheme_equilateralFourOrthoscheme`,
  `not_exists_sequential_step_four_one_fifth`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v3`), Section 6:
  - Lines 579–599 (`Spherical orthoschemes` and `n = 3` triangles): `orthoschemeDualRay`,
    `orthoschemeDualRayBasis`, `orthoschemeVertex`,
    `image_toEuclideanSpace_openOrthoscheme_eq_sphericalTriangle`.
  - Lines 592–593 (`n = 2` arc length): `cos_sphericalDist_orthoschemeVertex_fin_two`,
    `closedOrthoscheme_fin_two_eq`.
  - Lines 601–608 (acute spherical orthoschemes and Coxeter nonexistence):
    `IsAcuteSphericalOrthoscheme`, `isAcuteSphericalOrthoscheme_orthoschemeUnitNormal`,
    `not_exists_coxeter_isAcuteSphericalOrthoscheme`, `not_cycle_sphericalCoxeterSimplex`.
  - Lines 611–619 (cross-ratio of time-like lines): `timelikeLine`, `crossRatio_affineLine`,
    `crossRatio_timelikeLine_hypTransMatrix`.
  - Lines 620–637 (orthoscheme realization):
    `exists_angles_linearIsometryEquiv_closedOrthoscheme`,
    `exists_angles_fin_two_sphericalDist_eq`.

## Formalization notes

- Section 6 (`n = 2` arc length, lines 592–593, `arXiv:1111.3511v3`): the printed numerator
  `sinh φ₂` omits `sinh φ₁`; the true cosine is `(sinh φ₁ + sinh φ₂) / sinh (φ₁ + φ₂)`
  (`cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed`).
- Section 6 (sequential realization of `φ_k`, lines 629–635, `arXiv:1111.3511v3`): after fixing
  `(φ₁, φ₂, φ₃)` in Step 1, Step 2's equation for `φ₄` need not admit a positive solution on a
  valid `4`-facet acute spherical orthoscheme (`not_exists_sequential_step_four_one_fifth`); the
  global realization `exists_angles_linearIsometryEquiv_closedOrthoscheme` uses the monotone
  fixed-point construction `exists_angles_coareaMatrix_eq_diag_mul_gram`.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix OnePoint Pointwise

namespace Papers.arxiv_1111_3511

noncomputable section

/-! ### 1. Dual extreme rays, unit vertices, and `n = 3` spherical triangles -/

section DualRaysAndVertices

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-- Dual extreme-ray vector `w_j` in `CoareaSpace φ hφ` satisfying `ℓ_i(w_j) = δ_{ij}`. -/
def orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    CoareaSpace φ hφ :=
  CoareaSpace.ofVec φ hφ ((coareaMatrix φ)⁻¹ *ᵥ ((1 / 2 : ℝ) • Pi.single j 1))

/-- Definitional unfolding of `orthoschemeDualRay`. -/
theorem orthoschemeDualRay_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    orthoschemeDualRay φ hφ j =
      CoareaSpace.ofVec φ hφ ((coareaMatrix φ)⁻¹ *ᵥ ((1 / 2 : ℝ) • Pi.single j 1)) := by
  rfl

/-- Coordinate vector of `orthoschemeDualRay φ hφ j`. -/
@[simp, grind =] theorem toVec_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (j : Fin n) :
    CoareaSpace.toVec φ hφ (orthoschemeDualRay φ hφ j) =
      (coareaMatrix φ)⁻¹ *ᵥ ((1 / 2 : ℝ) • Pi.single j 1) := by
  rw [orthoschemeDualRay_def, CoareaSpace.toVec_ofVec]

/-- The `i`-th formal edge length of `orthoschemeDualRay φ hφ j` is `1` if `i = j` and `0`
otherwise. -/
theorem formalEdgeLength_toVec_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) :
    formalEdgeLength φ i (CoareaSpace.toVec φ hφ (orthoschemeDualRay φ hφ j)) =
      if i = j then 1 else 0 := by
  have hdet : IsUnit (coareaMatrix φ).det := (posDef_coareaMatrix hφ).det_pos.ne'.isUnit
  rw [← two_mul_mixedCoarea_single_left, mixedCoarea_eq_dotProduct_mulVec,
    toVec_orthoschemeDualRay, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (coareaMatrix φ) hdet, Matrix.one_mulVec]
  simp only [dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> simp [eq_comm]

/-- `2 * ⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ j⟫_ℝ = δ_{ij}`. -/
theorem two_mul_inner_orthoschemeInwardNormal_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    2 * ⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ j⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [two_mul_inner_orthoschemeInwardNormal, formalEdgeLength_toVec_orthoschemeDualRay]

/-- `⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ j⟫_ℝ` equals `1 / 2` if `i = j`
and `0` otherwise. -/
theorem inner_orthoschemeInwardNormal_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (i j : Fin n) :
    ⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ j⟫_ℝ =
      if i = j then (1 / 2 : ℝ) else 0 := by
  have h := two_mul_inner_orthoschemeInwardNormal_orthoschemeDualRay φ hφ i j
  split_ifs at h ⊢ <;> linarith

/-- Every dual ray `orthoschemeDualRay φ hφ j` is nonzero. -/
theorem orthoschemeDualRay_ne_zero {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    orthoschemeDualRay φ hφ j ≠ 0 := fun h0 ↦ by
  have h1 := formalEdgeLength_toVec_orthoschemeDualRay φ hφ j j
  simp only [h0, map_zero, formalEdgeLength_zero, ↓reduceIte] at h1
  exact zero_ne_one h1

/-- Every dual ray `orthoschemeDualRay φ hφ j` has strictly positive norm. -/
theorem norm_orthoschemeDualRay_pos {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    0 < ‖orthoschemeDualRay φ hφ j‖ :=
  norm_pos_iff.mpr (orthoschemeDualRay_ne_zero φ hφ j)

private lemma eq_of_forall_inner_orthoschemeInwardNormal_eq {n : ℕ} {φ : Fin n → ℝ}
    {hφ : ∀ i, 0 < φ i} {x y : CoareaSpace φ hφ}
    (hxy : ∀ i, ⟪orthoschemeInwardNormal φ hφ i, x⟫_ℝ = ⟪orthoschemeInwardNormal φ hφ i, y⟫_ℝ) :
    x = y := by
  let b := orthoschemeInwardNormalBasis φ hφ
  have horth : ∀ z : CoareaSpace φ hφ, ⟪z, x - y⟫_ℝ = 0 := fun z ↦ by
    rw [← b.sum_repr z, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left, orthoschemeInwardNormalBasis_apply, inner_sub_right, hxy i,
      sub_self, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (x - y)))

/-- Expansion of any `x : CoareaSpace φ hφ` in the dual ray basis with coefficients given by
formal edge lengths `formalEdgeLength φ j (CoareaSpace.toVec φ hφ x)`. -/
theorem eq_sum_formalEdgeLength_smul_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (x : CoareaSpace φ hφ) :
    x = ∑ j : Fin n, formalEdgeLength φ j (CoareaSpace.toVec φ hφ x) •
      orthoschemeDualRay φ hφ j := by
  refine (eq_of_forall_inner_orthoschemeInwardNormal_eq fun i ↦ ?_).symm
  have h2 : 2 * ⟪orthoschemeInwardNormal φ hφ i,
      ∑ j : Fin n, formalEdgeLength φ j (CoareaSpace.toVec φ hφ x) •
        orthoschemeDualRay φ hφ j⟫_ℝ =
      2 * ⟪orthoschemeInwardNormal φ hφ i, x⟫_ℝ := by
    rw [inner_sum, Finset.mul_sum, two_mul_inner_orthoschemeInwardNormal]
    simp only [real_inner_smul_right, mul_left_comm (2 : ℝ),
      two_mul_inner_orthoschemeInwardNormal, formalEdgeLength_toVec_orthoschemeDualRay,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

/-- The dual extreme rays `orthoschemeDualRay φ hφ` are linearly independent over `ℝ`. -/
theorem linearIndependent_orthoschemeDualRay {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    LinearIndependent ℝ (orthoschemeDualRay φ hφ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congr_arg (fun z : CoareaSpace φ hφ ↦ 2 * ⟪orthoschemeInwardNormal φ hφ i, z⟫_ℝ) hc
  rw [inner_sum, Finset.mul_sum, inner_zero_right, mul_zero] at hi
  simp only [real_inner_smul_right, mul_left_comm (2 : ℝ),
    two_mul_inner_orthoschemeInwardNormal, formalEdgeLength_toVec_orthoschemeDualRay,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  exact hi

/-- Basis of `CoareaSpace φ hφ` formed by the dual extreme rays `orthoschemeDualRay φ hφ`. -/
def orthoschemeDualRayBasis {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Module.Basis (Fin n) ℝ (CoareaSpace φ hφ) :=
  Module.Basis.mk (linearIndependent_orthoschemeDualRay φ hφ) fun x _ ↦ by
    rw [eq_sum_formalEdgeLength_smul_orthoschemeDualRay φ hφ x]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Definitional unfolding of `orthoschemeDualRayBasis`. -/
theorem orthoschemeDualRayBasis_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    orthoschemeDualRayBasis φ hφ =
      Module.Basis.mk (linearIndependent_orthoschemeDualRay φ hφ) (fun x _ ↦ by
        rw [eq_sum_formalEdgeLength_smul_orthoschemeDualRay φ hφ x]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) := by rfl

/-- Evaluation of `orthoschemeDualRayBasis φ hφ` at index `j`. -/
@[simp, grind =] theorem orthoschemeDualRayBasis_apply {n : ℕ} (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    orthoschemeDualRayBasis φ hφ j = orthoschemeDualRay φ hφ j := by
  rw [orthoschemeDualRayBasis_def, Module.Basis.mk_apply]

/-- A vector `h : Fin n → ℝ` lies in `closedSupportCone φ` iff it is a nonnegative linear
combination of the dual extreme rays `orthoschemeDualRay φ hφ`. -/
theorem mem_closedSupportCone_iff_exists_nonneg {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (h : Fin n → ℝ) :
    h ∈ closedSupportCone φ ↔
      ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧
        h = ∑ j : Fin n, c j • CoareaSpace.toVec φ hφ (orthoschemeDualRay φ hφ j) := by
  refine ⟨fun hh ↦ ⟨fun j ↦ formalEdgeLength φ j h, ?_, ?_⟩, ?_⟩
  · rwa [mem_closedSupportCone_iff] at hh
  · have hx := eq_sum_formalEdgeLength_smul_orthoschemeDualRay φ hφ (CoareaSpace.ofVec φ hφ h)
    have htv := congr_arg (CoareaSpace.toVec φ hφ) hx
    simpa only [CoareaSpace.toVec_ofVec, map_sum, map_smul] using htv
  · rintro ⟨c, hc, rfl⟩
    rw [mem_closedSupportCone_iff]
    intro i
    rw [← formalEdgeLengthLM_apply, map_sum]
    simp only [map_smul, smul_eq_mul, formalEdgeLengthLM_apply,
      formalEdgeLength_toVec_orthoschemeDualRay, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact hc i

/-- Unit vertex `‖w_j‖⁻¹ • w_j` on the unit sphere of `CoareaSpace φ hφ`. -/
def orthoschemeVertex {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    Metric.sphere (0 : CoareaSpace φ hφ) 1 :=
  ⟨‖orthoschemeDualRay φ hφ j‖⁻¹ • orthoschemeDualRay φ hφ j, by
    have hp := norm_orthoschemeDualRay_pos φ hφ j
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hp.le,
      inv_mul_cancel₀ hp.ne']⟩

/-- Definitional unfolding of `orthoschemeVertex`. -/
theorem orthoschemeVertex_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (j : Fin n) :
    (orthoschemeVertex φ hφ j : CoareaSpace φ hφ) =
      ‖orthoschemeDualRay φ hφ j‖⁻¹ • orthoschemeDualRay φ hφ j := by rfl

/-- Coercion of `orthoschemeVertex φ hφ j` to `CoareaSpace φ hφ`. -/
@[simp, grind =] theorem coe_orthoschemeVertex {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (j : Fin n) :
    (orthoschemeVertex φ hφ j : CoareaSpace φ hφ) =
      ‖orthoschemeDualRay φ hφ j‖⁻¹ • orthoschemeDualRay φ hφ j := by rfl

/-- Formal edge length at `i` of `orthoschemeVertex φ hφ j`. -/
theorem formalEdgeLength_toVec_orthoschemeVertex {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) :
    formalEdgeLength φ i (CoareaSpace.toVec φ hφ (orthoschemeVertex φ hφ j)) =
      if i = j then ‖orthoschemeDualRay φ hφ j‖⁻¹ else 0 := by
  rw [coe_orthoschemeVertex, map_smul, formalEdgeLength_smul,
    formalEdgeLength_toVec_orthoschemeDualRay]
  split_ifs <;> simp

/-- Every vertex `orthoschemeVertex φ hφ j` belongs to `closedOrthoscheme φ hφ`. -/
theorem orthoschemeVertex_mem_closedOrthoscheme {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (j : Fin n) : orthoschemeVertex φ hφ j ∈ closedOrthoscheme φ hφ := by
  rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff]
  intro i; rw [formalEdgeLength_toVec_orthoschemeVertex]
  split_ifs <;> [exact inv_nonneg.mpr (norm_nonneg _); exact le_rfl]

/-- `orthoschemeVertex φ hφ j` lies on the `i`-th facet `orthoschemeFacet φ hφ i` iff `i ≠ j`. -/
theorem orthoschemeVertex_mem_orthoschemeFacet_iff {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (i j : Fin n) : orthoschemeVertex φ hφ j ∈ orthoschemeFacet φ hφ i ↔ i ≠ j := by
  rw [mem_orthoschemeFacet_iff, and_iff_right (orthoschemeVertex_mem_closedOrthoscheme φ hφ j),
    formalEdgeLength_toVec_orthoschemeVertex]
  have hinv_ne : ‖orthoschemeDualRay φ hφ j‖⁻¹ ≠ 0 :=
    (inv_pos.mpr (norm_orthoschemeDualRay_pos φ hφ j)).ne'
  split_ifs with hij <;> simp [hij, hinv_ne]

/-- The ambient vertex vectors `(orthoschemeVertex φ hφ j : CoareaSpace φ hφ)` are linearly
independent over `ℝ`. -/
theorem linearIndependent_orthoschemeVertex {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    LinearIndependent ℝ (fun j ↦ (orthoschemeVertex φ hφ j : CoareaSpace φ hφ)) := by
  let s : Fin n → ℝˣ := fun j ↦ Units.mk0 ‖orthoschemeDualRay φ hφ j‖⁻¹
    (inv_pos.mpr (norm_orthoschemeDualRay_pos φ hφ j)).ne'
  exact (linearIndependent_orthoschemeDualRay φ hφ).units_smul s

private lemma pos_inner_sphericalTriangleNormal_iff_pos_inner
    {a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {n : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![a.1, b.1, c.1])
    (hb : ⟪b.1, n⟫_ℝ = 0) (hc : ⟪c.1, n⟫_ℝ = 0) (ha : 0 < ⟪a.1, n⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < ⟪x, InnerProductGeometry.sphericalTriangleNormal a.1 b.1 c.1⟫_ℝ ↔ 0 < ⟪x, n⟫_ℝ := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (b.1.ofLp ⨯₃ c.1.ofLp)
  have hlp (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hbw : ⟪b.1, w⟫_ℝ = 0 := by rw [hlp]; exact dot_self_cross _ _
  have hcw : ⟪c.1, w⟫_ℝ = 0 := by rw [hlp]; exact dot_cross_self _ _
  have hbc_li : LinearIndependent ℝ ![b.1.ofLp, c.1.ofLp] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hg' : ∑ j : Fin 3, ![0, g 0, g 1] j • ![a.1, b.1, c.1] j = 0 :=
      WithLp.ofLp_injective 2 (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg)
    have hf := Fintype.linearIndependent_iff.mp hli ![0, g 0, g 1] hg'
    fin_cases i <;> [exact hf 1; exact hf 2]
  have hw_ne : w ≠ 0 := fun h0 ↦
    (crossProduct_ne_zero_iff_linearIndependent.mpr hbc_li) (congr_arg WithLp.ofLp h0)
  let z : EuclideanSpace ℝ (Fin 3) := ⟪a.1, w⟫_ℝ • n - ⟪a.1, n⟫_ℝ • w
  have hz_orth : ∀ u ∈ Submodule.span ℝ (Set.range ![a.1, b.1, c.1]), ⟪u, z⟫_ℝ = 0 := by
    intro u hu
    refine Submodule.span_induction (fun y ⟨i, hi⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hu
    subst hi; fin_cases i <;> dsimp [z] <;>
      simp only [inner_sub_right, real_inner_smul_right, hb, hbw, hc, hcw] <;> ring
  have hspan : Submodule.span ℝ (Set.range ![a.1, b.1, c.1]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hrel : ⟪a.1, n⟫_ℝ • w = ⟪a.1, w⟫_ℝ • n :=
    (sub_eq_zero.mp (inner_self_eq_zero.mp (hz_orth z (hspan ▸ Submodule.mem_top)))).symm
  have haw_ne : ⟪a.1, w⟫_ℝ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hrel; exact hw_ne ((smul_eq_zero.mp hrel).resolve_left ha.ne')
  have hdiv : w = (⟪a.1, w⟫_ℝ / ⟪a.1, n⟫_ℝ) • n := by
    calc w = (⟪a.1, n⟫_ℝ)⁻¹ • (⟪a.1, n⟫_ℝ • w) := (inv_smul_smul₀ ha.ne' w).symm
      _ = (⟪a.1, w⟫_ℝ / ⟪a.1, n⟫_ℝ) • n := by rw [hrel, smul_smul, inv_mul_eq_div]
  have hnorm_eq : InnerProductGeometry.sphericalTriangleNormal a.1 b.1 c.1 =
      (⟪a.1, w⟫_ℝ ^ 2 / ⟪a.1, n⟫_ℝ) • n := by
    rw [InnerProductGeometry.sphericalTriangleNormal_def]
    calc ⟪a.1, w⟫_ℝ • w = ⟪a.1, w⟫_ℝ • ((⟪a.1, w⟫_ℝ / ⟪a.1, n⟫_ℝ) • n) := congr_arg _ hdiv
      _ = (⟪a.1, w⟫_ℝ ^ 2 / ⟪a.1, n⟫_ℝ) • n := by rw [smul_smul]; congr 1; ring
  rw [hnorm_eq, real_inner_smul_right,
    mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero haw_ne) ha)]

/-- For `n = 3`, `CoareaSpace.toEuclideanSpace φ hφ` maps `openOrthoscheme φ hφ` onto
`InnerProductGeometry.sphericalTriangle` spanned by the three unit vertices. -/
theorem image_toEuclideanSpace_openOrthoscheme_eq_sphericalTriangle (φ : Fin 3 → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    let e := CoareaSpace.toEuclideanSpace φ hφ
    e.sphereEquiv 1 '' openOrthoscheme φ hφ =
      InnerProductGeometry.sphericalTriangle
        (e.sphereEquiv 1 (orthoschemeVertex φ hφ 0))
        (e.sphereEquiv 1 (orthoschemeVertex φ hφ 1))
        (e.sphereEquiv 1 (orthoschemeVertex φ hφ 2)) := by
  dsimp only
  let e := CoareaSpace.toEuclideanSpace φ hφ
  let v : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun j ↦ e.sphereEquiv 1 (orthoschemeVertex φ hφ j)
  let n : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ e (orthoschemeInwardNormal φ hφ i)
  have hli : LinearIndependent ℝ ![ (v 0).1, (v 1).1, (v 2).1 ] := by
    have hli0 := (linearIndependent_orthoschemeVertex φ hφ).map' e.toLinearMap
      (LinearEquiv.ker e.toLinearEquiv)
    have heq : (e.toLinearMap ∘ fun j ↦ (orthoschemeVertex φ hφ j : CoareaSpace φ hφ)) =
        ![ (v 0).1, (v 1).1, (v 2).1 ] := by ext j k; fin_cases j <;> simp [v, e]
    rwa [heq] at hli0
  have hli_rot : ∀ {a b c : EuclideanSpace ℝ (Fin 3)},
      LinearIndependent ℝ ![a, b, c] → LinearIndependent ℝ ![b, c, a] := fun {a b c} h ↦ by
    rw [show ![b, c, a] = ![a, b, c] ∘ finRotate 3 by ext i; fin_cases i <;> rfl]
    exact h.comp (finRotate 3) (finRotate 3).injective
  have hli12 := hli_rot hli
  have hli20 := hli_rot hli12
  have hpair : ∀ i j : Fin 3, ⟪(v j).1, n i⟫_ℝ =
      if i = j then (1 / 2 : ℝ) * ‖orthoschemeDualRay φ hφ j‖⁻¹ else 0 := fun i j ↦ by
    dsimp only [v, n]
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, e.inner_map_map, coe_orthoschemeVertex,
      real_inner_smul_left, real_inner_comm, inner_orthoschemeInwardNormal_orthoschemeDualRay]
    split_ifs <;> ring
  have hpos : ∀ i : Fin 3, 0 < ⟪(v i).1, n i⟫_ℝ := fun i ↦ by
    rw [hpair i i, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact mul_pos (by norm_num) (inv_pos.mpr (norm_orthoschemeDualRay_pos φ hφ i))
  ext x
  rw [InnerProductGeometry.mem_sphericalTriangle_iff,
    pos_inner_sphericalTriangleNormal_iff_pos_inner hli
      (by rw [hpair 0 1]; simp) (by rw [hpair 0 2]; simp) (hpos 0),
    pos_inner_sphericalTriangleNormal_iff_pos_inner hli12
      (by rw [hpair 1 2]; simp) (by rw [hpair 1 0]; simp) (hpos 1),
    pos_inner_sphericalTriangleNormal_iff_pos_inner hli20
      (by rw [hpair 2 0]; simp) (by rw [hpair 2 1]; simp) (hpos 2)]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun ⟨hx0, hx1, hx2⟩ ↦ ?_⟩
  · subst hyx; rw [mem_openOrthoscheme_iff_inner_pos] at hy
    refine ⟨?_, ?_, ?_⟩ <;>
      simpa only [n, e, LinearIsometryEquiv.coe_sphereEquiv_apply, e.inner_map_map,
        real_inner_comm] using hy _
  · refine ⟨(e.sphereEquiv 1).symm x, ?_, (e.sphereEquiv 1).apply_symm_apply x⟩
    rw [mem_openOrthoscheme_iff_inner_pos]
    intro i
    rw [LinearIsometryEquiv.sphereEquiv_symm, LinearIsometryEquiv.coe_sphereEquiv_apply,
      ← e.inner_map_eq_flip, real_inner_comm]
    fin_cases i <;> assumption

end DualRaysAndVertices

/-! ### 2. Circle arc length for `n = 2` and discrepancy verification -/

section FinTwoArcLength

private lemma formalEdgeLength_fin_two_vec (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    let v0 : Fin 2 → ℝ := ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]
    let v1 : Fin 2 → ℝ := ![Real.sinh (φ 0) + Real.sinh (φ 1), Real.sinh (φ 0 + φ 1)]
    formalEdgeLength φ 0 v0 = 2 * (Real.cosh (φ 0 + φ 1) - 1) ∧
    formalEdgeLength φ 1 v0 = 0 ∧
    formalEdgeLength φ 0 v1 = 0 ∧
    formalEdgeLength φ 1 v1 = 2 * (Real.cosh (φ 0 + φ 1) - 1) := by
  have hs0 : Real.sinh (φ 0) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ 0)).ne'
  have hs1 : Real.sinh (φ 1) ≠ 0 := (Real.sinh_pos_iff.mpr (hφ 1)).ne'
  have h0 := Real.cosh_sq_sub_sinh_sq (φ 0)
  have h1 := Real.cosh_sq_sub_sinh_sq (φ 1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [formalEdgeLength_def, cyclicPrev_fin_two_zero, cyclicNext_fin_two_zero,
      cyclicPrev_fin_two_one, cyclicNext_fin_two_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    field_simp [hs0, hs1] <;>
    simp only [Real.sinh_add, Real.cosh_add]
  · linear_combination Real.sinh (φ 0) ^ 2 * h1 + Real.sinh (φ 1) ^ 2 * h0
  · ring
  · ring
  · linear_combination Real.sinh (φ 0) ^ 2 * h1 + Real.sinh (φ 1) ^ 2 * h0

/-- Explicit formula for the `n = 2` dual extreme rays `orthoschemeDualRay φ hφ 0` and
`orthoschemeDualRay φ hφ 1`. -/
theorem fin_two_orthoschemeDualRay_eq (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    let α := (2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹
    orthoschemeDualRay φ hφ 0 =
      α • CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)] ∧
    orthoschemeDualRay φ hφ 1 =
      α • CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0) + Real.sinh (φ 1), Real.sinh (φ 0 + φ 1)] := by
  have hc_pos : 0 < Real.cosh (φ 0 + φ 1) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (add_pos (hφ 0) (hφ 1)).ne')
  have h2c : 2 * (Real.cosh (φ 0 + φ 1) - 1) ≠ 0 := (mul_pos two_pos hc_pos).ne'
  obtain ⟨h00, h01, h10, h11⟩ := formalEdgeLength_fin_two_vec φ hφ
  refine ⟨?_, ?_⟩
  · refine eq_of_forall_inner_orthoschemeInwardNormal_eq fun i ↦ ?_
    have h2 : 2 * ⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ 0⟫_ℝ =
        2 * ⟪orthoschemeInwardNormal φ hφ i, (2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ •
          CoareaSpace.ofVec φ hφ
            ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]⟫_ℝ := by
      rw [two_mul_inner_orthoschemeInwardNormal_orthoschemeDualRay,
        two_mul_inner_orthoschemeInwardNormal, map_smul, CoareaSpace.toVec_ofVec,
        formalEdgeLength_smul]
      fin_cases i <;> dsimp
      · simp [h00]; field_simp [h2c]
      · simp [h01]
    linarith
  · refine eq_of_forall_inner_orthoschemeInwardNormal_eq fun i ↦ ?_
    have h2 : 2 * ⟪orthoschemeInwardNormal φ hφ i, orthoschemeDualRay φ hφ 1⟫_ℝ =
        2 * ⟪orthoschemeInwardNormal φ hφ i, (2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ •
          CoareaSpace.ofVec φ hφ
            ![Real.sinh (φ 0) + Real.sinh (φ 1), Real.sinh (φ 0 + φ 1)]⟫_ℝ := by
      rw [two_mul_inner_orthoschemeInwardNormal_orthoschemeDualRay,
        two_mul_inner_orthoschemeInwardNormal, map_smul, CoareaSpace.toVec_ofVec,
        formalEdgeLength_smul]
      fin_cases i <;> dsimp
      · simp [h10]
      · simp [h11]; field_simp [h2c]
    linarith

/-- Inner product of the two vertices of `closedOrthoscheme φ hφ` when `n = 2`. -/
theorem inner_orthoschemeVertex_fin_two (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    ⟪(orthoschemeVertex φ hφ 0 : CoareaSpace φ hφ),
        (orthoschemeVertex φ hφ 1 : CoareaSpace φ hφ)⟫_ℝ =
      (Real.sinh (φ 0) + Real.sinh (φ 1)) / Real.sinh (φ 0 + φ 1) := by
  have hc_pos : 0 < Real.cosh (φ 0 + φ 1) - 1 :=
    sub_pos.mpr (Real.one_lt_cosh.mpr (add_pos (hφ 0) (hφ 1)).ne')
  have hs_pos : 0 < Real.sinh (φ 0 + φ 1) := Real.sinh_pos_iff.mpr (add_pos (hφ 0) (hφ 1))
  let α := (2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (mul_pos two_pos hc_pos)
  let v0 := CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]
  let v1 := CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0) + Real.sinh (φ 1), Real.sinh (φ 0 + φ 1)]
  obtain ⟨hw0, hw1⟩ := fin_two_orthoschemeDualRay_eq φ hφ
  obtain ⟨h00, h01, h10, h11⟩ := formalEdgeLength_fin_two_vec φ hφ
  have hnorm0_sq : ‖v0‖ ^ 2 = Real.sinh (φ 0 + φ 1) * (Real.cosh (φ 0 + φ 1) - 1) := by
    rw [norm_sq_coareaSpace_eq, coarea_eq_half_sum, CoareaSpace.toVec_ofVec, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01]; ring
  have hnorm1_sq : ‖v1‖ ^ 2 = Real.sinh (φ 0 + φ 1) * (Real.cosh (φ 0 + φ 1) - 1) := by
    rw [norm_sq_coareaSpace_eq, coarea_eq_half_sum, CoareaSpace.toVec_ofVec, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11]; ring
  have hv01 : ⟪v0, v1⟫_ℝ = (Real.sinh (φ 0) + Real.sinh (φ 1)) * (Real.cosh (φ 0 + φ 1) - 1) := by
    rw [inner_coareaSpace_eq, CoareaSpace.toVec_ofVec, CoareaSpace.toVec_ofVec, mixedCoarea_apply,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11]; ring
  have hnorm_eq : ‖v0‖ = ‖v1‖ :=
    eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) (hnorm0_sq.trans hnorm1_sq.symm)
  have hnorm0_pos : 0 < ‖v0‖ := by
    have hsq : 0 < ‖v0‖ ^ 2 := by rw [hnorm0_sq]; exact mul_pos hs_pos hc_pos
    nlinarith [norm_nonneg v0]
  rw [coe_orthoschemeVertex, coe_orthoschemeVertex, hw0, hw1, norm_smul, norm_smul,
    Real.norm_of_nonneg hα_pos.le, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, ← hnorm_eq, hv01]
  have hα_ne := hα_pos.ne'
  have hn_ne := hnorm0_pos.ne'
  have hc_ne := hc_pos.ne'
  have hs_ne := hs_pos.ne'
  dsimp only [α, v0] at *
  rw [show ((2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ *
      ‖CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]‖)⁻¹ *
      (((2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ *
      ‖CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]‖)⁻¹ *
      ((2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ * ((2 * (Real.cosh (φ 0 + φ 1) - 1))⁻¹ *
      ((Real.sinh (φ 0) + Real.sinh (φ 1)) * (Real.cosh (φ 0 + φ 1) - 1))))) =
      ((Real.sinh (φ 0) + Real.sinh (φ 1)) * (Real.cosh (φ 0 + φ 1) - 1)) /
      ‖CoareaSpace.ofVec φ hφ ![Real.sinh (φ 0 + φ 1), Real.sinh (φ 0) + Real.sinh (φ 1)]‖ ^ 2 by
    field_simp, hnorm0_sq]
  field_simp

/-- Cosine of the geodesic arc length of `closedOrthoscheme φ hφ` for `n = 2`. -/
theorem cos_sphericalDist_orthoschemeVertex_fin_two (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    Real.cos (Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)) =
      (Real.sinh (φ 0) + Real.sinh (φ 1)) / Real.sinh (φ 0 + φ 1) := by
  rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle,
    mem_sphere_zero_iff_norm.mp (orthoschemeVertex φ hφ 0).2,
    mem_sphere_zero_iff_norm.mp (orthoschemeVertex φ hφ 1).2, mul_one, div_one,
    inner_orthoschemeVertex_fin_two]

private lemma sinh_add_sinh_lt_sinh_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sinh a + Real.sinh b < Real.sinh (a + b) := by
  rw [Real.sinh_add]
  linarith [mul_lt_mul_of_pos_left (Real.one_lt_cosh.mpr hb.ne') (Real.sinh_pos_iff.mpr ha),
    mul_lt_mul_of_pos_left (Real.one_lt_cosh.mpr ha.ne') (Real.sinh_pos_iff.mpr hb)]

/-- For `n = 2`, the geodesic arc length between `orthoschemeVertex φ hφ 0` and
`orthoschemeVertex φ hφ 1` lies strictly in `(0, π / 2)`. -/
theorem sphericalDist_orthoschemeVertex_fin_two_mem_Ioo (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1) ∈
      Set.Ioo 0 (Real.pi / 2) := by
  set θ := Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)
  have hcos := cos_sphericalDist_orthoschemeVertex_fin_two φ hφ
  have hs0 : 0 < Real.sinh (φ 0) := Real.sinh_pos_iff.mpr (hφ 0)
  have hs1 : 0 < Real.sinh (φ 1) := Real.sinh_pos_iff.mpr (hφ 1)
  have hs01 : 0 < Real.sinh (φ 0 + φ 1) := Real.sinh_pos_iff.mpr (add_pos (hφ 0) (hφ 1))
  have hcos_pos : 0 < Real.cos θ := by rw [hcos]; positivity
  have hcos_lt_one : Real.cos θ < 1 := by
    rw [hcos, div_lt_one hs01]; exact sinh_add_sinh_lt_sinh_add (φ 0) (φ 1) (hφ 0) (hφ 1)
  have hnn : 0 ≤ θ := Metric.sphericalDist_nonneg zero_le_one _ _
  have hle_pi : θ ≤ Real.pi := by
    simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one
      (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)
  refine ⟨lt_of_le_of_ne hnn fun h0 ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
  · rw [← h0, Real.cos_zero] at hcos_lt_one; exact lt_irrefl 1 hcos_lt_one
  · have := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hnn, hle_pi⟩ hge
    rw [Real.cos_pi_div_two] at this; linarith

/-- For `n = 2`, `closedOrthoscheme φ hφ` is the spherical geodesic arc bounded by
`orthoschemeVertex φ hφ 0` and `orthoschemeVertex φ hφ 1`, and its boundary is `{v₀, v₁}`. -/
theorem closedOrthoscheme_fin_two_eq (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i) :
    let v0 := orthoschemeVertex φ hφ 0
    let v1 := orthoschemeVertex φ hφ 1
    closedOrthoscheme φ hφ =
        {x | Metric.sphericalDist 1 v0 x + Metric.sphericalDist 1 x v1 =
          Metric.sphericalDist 1 v0 v1} ∧
      closedOrthoscheme φ hφ \ openOrthoscheme φ hφ = {v0, v1} := by
  set v0 := orthoschemeVertex φ hφ 0
  set v1 := orthoschemeVertex φ hφ 1
  set θ := Metric.sphericalDist 1 v0 v1 with hθ_def
  have hθ := sphericalDist_orthoschemeVertex_fin_two_mem_Ioo φ hφ
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hnorm : ∀ p : Metric.sphere (0 : CoareaSpace φ hφ) 1, ⟪p.1, p.1⟫_ℝ = 1 := fun p ↦ by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  have hd_cos : ∀ p q : Metric.sphere (0 : CoareaSpace φ hφ) 1,
      ⟪p.1, q.1⟫_ℝ = Real.cos (Metric.sphericalDist 1 p q) := fun p q ↦ by
    rw [Metric.sphericalDist_one, InnerProductGeometry.cos_angle,
      mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp q.2, mul_one, div_one]
  have hcos_inner : ⟪v0.1, v1.1⟫_ℝ = Real.cos θ := hd_cos v0 v1
  have hdist_le_pi2 : ∀ p q : Metric.sphere (0 : CoareaSpace φ hφ) 1,
      0 ≤ ⟪p.1, q.1⟫_ℝ → Metric.sphericalDist 1 p q ≤ Real.pi / 2 := fun p q hpq ↦ by
    by_contra! hgt
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
        by simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q⟩ hgt.le
    rw [Real.cos_pi_div_two, ← hd_cos p q] at hle
    have hzero : Real.cos (Metric.sphericalDist 1 p q) = Real.cos (Real.pi / 2) := by
      rw [← hd_cos p q, Real.cos_pi_div_two]; exact le_antisymm hle hpq
    have heq := Real.strictAntiOn_cos.injOn
      ⟨Metric.sphericalDist_nonneg zero_le_one _ _,
        by simpa only [one_mul] using Metric.sphericalDist_le_mul_pi zero_le_one p q⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hzero
    linarith
  have harc : closedOrthoscheme φ hφ =
      {x | Metric.sphericalDist 1 v0 x + Metric.sphericalDist 1 x v1 = θ} := by
    ext x; constructor
    · intro hx
      rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff] at hx
      have hx_exists : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x.1 = a • v0.1 + b • v1.1 := by
        refine ⟨formalEdgeLength φ 0 (CoareaSpace.toVec φ hφ x.1) * ‖orthoschemeDualRay φ hφ 0‖,
          formalEdgeLength φ 1 (CoareaSpace.toVec φ hφ x.1) * ‖orthoschemeDualRay φ hφ 1‖,
          mul_nonneg (hx 0) (norm_nonneg _), mul_nonneg (hx 1) (norm_nonneg _), ?_⟩
        have hvec := eq_sum_formalEdgeLength_smul_orthoschemeDualRay φ hφ x.1
        rw [Fin.sum_univ_two] at hvec
        conv_lhs => rw [hvec]
        simp only [v0, v1, coe_orthoschemeVertex, smul_smul]
        have hn0 := (norm_orthoschemeDualRay_pos φ hφ 0).ne'
        have hn1 := (norm_orthoschemeDualRay_pos φ hφ 1).ne'
        congr 1 <;> congr 1 <;> field_simp
      obtain ⟨a, b, ha, hb, hx_ab⟩ := hx_exists
      have hquad : a ^ 2 + 2 * a * b * Real.cos θ + b ^ 2 = 1 := by
        have h1 := congr_arg (fun z : CoareaSpace φ hφ ↦ ⟪z, z⟫_ℝ) hx_ab
        have hv10 : ⟪v1.1, v0.1⟫_ℝ = Real.cos θ := by rw [real_inner_comm, hcos_inner]
        simp_rw [inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hnorm v0, hnorm v1] at h1
        rw [hnorm x, hcos_inner, hv10] at h1
        linarith
      have hxv0 : ⟪v0.1, x.1⟫_ℝ = a + b * Real.cos θ := by
        rw [hx_ab, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnorm v0,
          hcos_inner]; ring
      have hxv1 : ⟪x.1, v1.1⟫_ℝ = a * Real.cos θ + b := by
        rw [hx_ab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos_inner,
          hnorm v1]; ring
      set t := Metric.sphericalDist 1 v0 x
      set s := Metric.sphericalDist 1 x v1
      have ht_nn : 0 ≤ t := Metric.sphericalDist_nonneg zero_le_one _ _
      have hs_nn : 0 ≤ s := Metric.sphericalDist_nonneg zero_le_one _ _
      have ht_pi2 : t ≤ Real.pi / 2 := hdist_le_pi2 v0 x (by rw [hxv0]; positivity)
      have hs_pi2 : s ≤ Real.pi / 2 := hdist_le_pi2 x v1 (by rw [hxv1]; positivity)
      have hct : Real.cos t = a + b * Real.cos θ := by rw [← hd_cos v0 x, hxv0]
      have hcs : Real.cos s = a * Real.cos θ + b := by rw [← hd_cos x v1, hxv1]
      have hst : Real.sin t = b * Real.sin θ := eq_of_sq_eq_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi ht_nn (by linarith [Real.pi_pos]))
        (mul_nonneg hb hsin_pos.le) <| by
          linear_combination Real.sin_sq_add_cos_sq t - b ^ 2 * Real.sin_sq_add_cos_sq θ -
            hquad - (Real.cos t + (a + b * Real.cos θ)) * hct
      have hss : Real.sin s = a * Real.sin θ := eq_of_sq_eq_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hs_nn (by linarith [Real.pi_pos]))
        (mul_nonneg ha hsin_pos.le) <| by
          linear_combination Real.sin_sq_add_cos_sq s - a ^ 2 * Real.sin_sq_add_cos_sq θ -
            hquad - (Real.cos s + (a * Real.cos θ + b)) * hcs
      have hcos_sum : Real.cos (t + s) = Real.cos θ := by
        rw [Real.cos_add, hct, hcs, hst, hss]
        linear_combination Real.cos θ * hquad - a * b * Real.sin_sq_add_cos_sq θ
      exact Real.injOn_cos ⟨add_nonneg ht_nn hs_nn, by linarith⟩
        ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hcos_sum
    · intro hsum
      change Metric.sphericalDist 1 v0 x + Metric.sphericalDist 1 x v1 = θ at hsum
      set t := Metric.sphericalDist 1 v0 x
      set s := Metric.sphericalDist 1 x v1
      have ht_nn : 0 ≤ t := Metric.sphericalDist_nonneg zero_le_one _ _
      have hs_nn : 0 ≤ s := Metric.sphericalDist_nonneg zero_le_one _ _
      have hst_eq : s = θ - t := by linarith
      have hts_eq : t = θ - s := by linarith
      let y : CoareaSpace φ hφ := (Real.sin s / Real.sin θ) • v0.1 +
        (Real.sin t / Real.sin θ) • v1.1
      have hs_ne := hsin_pos.ne'
      have hy0 : ⟪v0.1, y⟫_ℝ = ⟪v0.1, x.1⟫_ℝ := by
        rw [hd_cos v0 x, inner_add_right, real_inner_smul_right, real_inner_smul_right, hnorm v0,
          hcos_inner, hst_eq, Real.sin_sub]
        field_simp; ring
      have hy1 : ⟪v1.1, y⟫_ℝ = ⟪v1.1, x.1⟫_ℝ := by
        have hv1x : ⟪v1.1, x.1⟫_ℝ = Real.cos s := by rw [real_inner_comm, hd_cos x v1]
        have hv10 : ⟪v1.1, v0.1⟫_ℝ = Real.cos θ := by rw [real_inner_comm, hcos_inner]
        rw [hv1x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hv10, hnorm v1, hts_eq, Real.sin_sub]
        field_simp; ring
      have hli : LinearIndependent ℝ ![v0.1, v1.1] := by
        rw [show ![v0.1, v1.1] = fun j : Fin 2 ↦ (orthoschemeVertex φ hφ j : CoareaSpace φ hφ) by
          ext j; fin_cases j <;> rfl]
        exact linearIndependent_orthoschemeVertex φ hφ
      have hspan : Submodule.span ℝ (Set.range ![v0.1, v1.1]) = ⊤ :=
        hli.span_eq_top_of_card_eq_finrank (by simp)
      have horth : ∀ z ∈ Submodule.span ℝ (Set.range ![v0.1, v1.1]), ⟪z, y - x.1⟫_ℝ = 0 := by
        intro z hz
        refine Submodule.span_induction (fun w ⟨i, hi⟩ ↦ ?_) (by simp)
          (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
          (fun _ _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hz
        subst hi; fin_cases i <;> dsimp <;> rw [inner_sub_right, sub_eq_zero]
        · exact hy0
        · exact hy1
      have hxy : x.1 = y := (sub_eq_zero.mp (inner_self_eq_zero.mp
        (horth (y - x.1) (hspan ▸ Submodule.mem_top)))).symm
      rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff_exists_nonneg φ hφ]
      refine ⟨![(Real.sin s / Real.sin θ) * ‖orthoschemeDualRay φ hφ 0‖⁻¹,
        (Real.sin t / Real.sin θ) * ‖orthoschemeDualRay φ hφ 1‖⁻¹], fun j ↦ ?_, ?_⟩
      · fin_cases j <;> dsimp
        · exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs_nn
            (by linarith [hθ.2, Real.pi_pos])) hsin_pos.le) (inv_nonneg.mpr (norm_nonneg _))
        · exact mul_nonneg (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht_nn
            (by linarith [hθ.2, Real.pi_pos])) hsin_pos.le) (inv_nonneg.mpr (norm_nonneg _))
      · rw [Fin.sum_univ_two, ← map_smul, ← map_smul, ← map_add]
        congr 1; rw [hxy]
        simp only [y, v0, v1, coe_orthoschemeVertex, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_smul]
  refine ⟨harc, ?_⟩
  rw [closedOrthoscheme_diff_openOrthoscheme_eq_iUnion_orthoschemeFacet]
  have hfac : ∀ j : Fin 2, orthoschemeFacet φ hφ j = {orthoschemeVertex φ hφ (1 - j)} := by
    intro j; ext x; rw [Set.mem_singleton_iff, mem_orthoschemeFacet_iff]
    refine ⟨fun ⟨hx, hlj⟩ ↦ ?_, fun hxv ↦ ?_⟩
    · have hvec := eq_sum_formalEdgeLength_smul_orthoschemeDualRay φ hφ x.1
      rw [Fin.sum_univ_two] at hvec
      rw [mem_closedOrthoscheme_iff, mem_closedSupportCone_iff] at hx
      set k := (1 : Fin 2) - j
      have hsum : x.1 = formalEdgeLength φ k (CoareaSpace.toVec φ hφ x.1) •
          orthoschemeDualRay φ hφ k := by
        conv_lhs => rw [hvec]
        fin_cases j <;> dsimp [k] at hlj ⊢ <;> simp [hlj]
      set c := formalEdgeLength φ k (CoareaSpace.toVec φ hφ x.1) * ‖orthoschemeDualRay φ hφ k‖
      have hc : 0 ≤ c := mul_nonneg (hx k) (norm_nonneg _)
      have hxc : x.1 = c • (orthoschemeVertex φ hφ k).1 := by
        rw [hsum, coe_orthoschemeVertex, smul_smul]
        have hnk := (norm_orthoschemeDualRay_pos φ hφ k).ne'
        congr 1; dsimp only [c]; field_simp
      have hn1 := congr_arg norm hxc
      rw [mem_sphere_zero_iff_norm.mp x.2, norm_smul, Real.norm_of_nonneg hc,
        mem_sphere_zero_iff_norm.mp (orthoschemeVertex φ hφ k).2, mul_one] at hn1
      exact Subtype.ext (by rw [hxc, ← hn1, one_smul])
    · subst hxv
      exact ⟨orthoschemeVertex_mem_closedOrthoscheme φ hφ (1 - j),
        by rw [formalEdgeLength_toVec_orthoschemeVertex]; fin_cases j <;> simp⟩
  ext z; simp only [Set.mem_iUnion, hfac, Set.mem_singleton_iff, Set.mem_insert_iff,
    Fin.exists_fin_two]
  tauto

/-- **Formalization note (`n = 2` arc length, lines 592–593)**: for all positive angles
`φ : Fin 2 → ℝ`, the printed cosine `sinh (φ 1) / sinh (φ 0 + φ 1)` differs strictly from
`cos (sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1))`. -/
theorem cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed (φ : Fin 2 → ℝ)
    (hφ : ∀ i, 0 < φ i) :
    Real.cos (Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)) ≠
      Real.sinh (φ 1) / Real.sinh (φ 0 + φ 1) := by
  rw [cos_sphericalDist_orthoschemeVertex_fin_two]
  exact (div_lt_div_of_pos_right (lt_add_of_pos_left _ (Real.sinh_pos_iff.mpr (hφ 0)))
    (Real.sinh_pos_iff.mpr (add_pos (hφ 0) (hφ 1)))).ne'

/-- Explicit counterexample witnesses at `φ = ![arsinh 1, arsinh 1]` and `φ = ![2, 1]`. -/
theorem cos_sphericalDist_orthoschemeVertex_fin_two_witnesses :
    (let φ : Fin 2 → ℝ := ![Real.arsinh 1, Real.arsinh 1]
     have hφ : ∀ i, 0 < φ i := fun i ↦ by
       fin_cases i
       · exact Real.arsinh_pos_iff.mpr one_pos
       · exact Real.arsinh_pos_iff.mpr one_pos
     Real.cos (Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)) ≠
       Real.sinh (φ 1) / Real.sinh (φ 0 + φ 1)) ∧
    (let φ : Fin 2 → ℝ := ![2, 1]
     have hφ : ∀ i, 0 < φ i := fun i ↦ by
       fin_cases i
       · exact (by norm_num : (0 : ℝ) < 2)
       · exact (by norm_num : (0 : ℝ) < 1)
     Real.cos (Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1)) ≠
       Real.sinh (φ 1) / Real.sinh (φ 0 + φ 1)) :=
  ⟨cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed _ _,
    cos_sphericalDist_orthoschemeVertex_fin_two_ne_printed _ _⟩

end FinTwoArcLength

/-! ### 3. Acute spherical orthoschemes and Coxeter obstruction -/

section AcuteAndCoxeter

/-- Predicate characterizing unit inward facet normals `u : Fin n → E` (`3 ≤ n`) of an acute
spherical orthoscheme: `u` is linearly independent, cyclic-adjacent dihedral angles lie in
`(0, π / 2)`, and non-adjacent normals are orthogonal. -/
def IsAcuteSphericalOrthoscheme {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Fin n → E) : Prop :=
  3 ≤ n ∧ LinearIndependent ℝ u ∧ (∀ i, ‖u i‖ = 1) ∧
    (∀ k, Real.pi - InnerProductGeometry.angle (u k) (u (cyclicNext k)) ∈
      Set.Ioo 0 (Real.pi / 2)) ∧
    ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → ⟪u k, u j⟫_ℝ = 0

/-- Definitional unfolding of `IsAcuteSphericalOrthoscheme`. -/
theorem isAcuteSphericalOrthoscheme_def {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : Fin n → E) :
    IsAcuteSphericalOrthoscheme u =
      (3 ≤ n ∧ LinearIndependent ℝ u ∧ (∀ i, ‖u i‖ = 1) ∧
        (∀ k, Real.pi - InnerProductGeometry.angle (u k) (u (cyclicNext k)) ∈
          Set.Ioo 0 (Real.pi / 2)) ∧
        ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → ⟪u k, u j⟫_ℝ = 0) := by rfl

/-- Characterization of `IsAcuteSphericalOrthoscheme`. -/
@[simp, grind =] theorem isAcuteSphericalOrthoscheme_iff {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : Fin n → E} :
    IsAcuteSphericalOrthoscheme u ↔
      3 ≤ n ∧ LinearIndependent ℝ u ∧ (∀ i, ‖u i‖ = 1) ∧
        (∀ k, Real.pi - InnerProductGeometry.angle (u k) (u (cyclicNext k)) ∈
          Set.Ioo 0 (Real.pi / 2)) ∧
        ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → ⟪u k, u j⟫_ℝ = 0 := Iff.rfl

/-- For `3 ≤ n` and positive angles `φ`, the unit inward normals `orthoschemeUnitNormal φ hφ`
form an acute spherical orthoscheme. -/
theorem isAcuteSphericalOrthoscheme_orthoschemeUnitNormal {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (hφ : ∀ i, 0 < φ i) : IsAcuteSphericalOrthoscheme (orthoschemeUnitNormal φ hφ) := by
  refine ⟨hn, ?_, norm_orthoschemeUnitNormal φ hφ, ?_, ?_⟩
  · let s : Fin n → ℝˣ := fun i ↦ Units.mk0 ‖orthoschemeInwardNormal φ hφ i‖⁻¹
      (inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ i)).ne'
    have hli := (linearIndependent_orthoschemeInwardNormal φ hφ).units_smul s
    have heq : (s • orthoschemeInwardNormal φ hφ) = orthoschemeUnitNormal φ hφ :=
      funext fun i ↦ (orthoschemeUnitNormal_def φ hφ i).symm
    rwa [heq] at hli
  · intro k
    have hpos1 := inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ k)
    have hpos2 := inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ (cyclicNext k))
    rw [orthoschemeUnitNormal_def, orthoschemeUnitNormal_def,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hpos1,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos2, ← orthoschemeDihedralAngle_def]
    exact orthoschemeDihedralAngle_cyclicNext_mem_Ioo hn φ hφ k
  · intro k j hjk hprev hnext
    rw [inner_orthoschemeUnitNormal, coareaMatrix_of_nonadj φ hjk hprev hnext, zero_div]

private lemma cos_pi_div_nat_ge_half {m : ℕ} (hm : 3 ≤ m) :
    (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hle : Real.pi / (m : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm3
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨(div_pos Real.pi_pos hm_pos).le, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hle

private lemma inner_unit_eq_neg_cos_dihedral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫_ℝ = -Real.cos (Real.pi - InnerProductGeometry.angle u v) := by
  rw [Real.cos_pi_sub, neg_neg, InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]

private lemma not_exists_acute_coxeter_cycle {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hm : 3 ≤ m) {v : Fin m → E}
    (hli : LinearIndependent ℝ v) (hnorm : ∀ r, ‖v r‖ = 1)
    (hnonpos : ∀ r s, r ≠ s → ⟪v r, v s⟫_ℝ ≤ 0)
    (hadj : ∀ r, ⟪v r, v (cyclicNext r)⟫_ℝ ≤ -(1 / 2 : ℝ)) : False := by
  have hm2 : 2 ≤ m := by omega
  have hrow_le : ∀ r : Fin m, (∑ s : Fin m, ⟪v r, v s⟫_ℝ) ≤ 0 := fun r ↦ by
    let t : Finset (Fin m) := {r, cyclicPrev r, cyclicNext r}
    have hrest : (∑ s ∈ Finset.univ \ t, ⟪v r, v s⟫_ℝ) ≤ 0 :=
      Finset.sum_nonpos fun s hs ↦
        hnonpos r s fun hsr ↦ (Finset.mem_sdiff.mp hs).2 (by simp [t, hsr])
    have ht_sum : (∑ s ∈ t, ⟪v r, v s⟫_ℝ) ≤ 0 := by
      have hnot : r ∉ ({cyclicPrev r, cyclicNext r} : Finset (Fin m)) := by
        simp [(cyclicPrev_ne_self hm2 r).symm, (cyclicNext_ne_self hm2 r).symm]
      rw [show t = insert r {cyclicPrev r, cyclicNext r} from rfl,
        Finset.sum_insert hnot, Finset.sum_pair (cyclicPrev_ne_cyclicNext hm r)]
      have hrr : ⟪v r, v r⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm r, one_pow]
      have hprev : ⟪v r, v (cyclicPrev r)⟫_ℝ ≤ -(1 / 2 : ℝ) := by
        rw [real_inner_comm]
        simpa only [cyclicNext_cyclicPrev] using hadj (cyclicPrev r)
      linarith [hadj r]
    rw [← Finset.sum_sdiff (Finset.subset_univ t)]
    linarith
  have hsq_le : ‖∑ r : Fin m, v r‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    exact Finset.sum_nonpos fun r _ ↦ hrow_le r
  have hsum0 : ∑ r : Fin m, v r = 0 :=
    norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (∑ r : Fin m, v r)]) (norm_nonneg _))
  have hzero := Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : ℝ))
    (by simpa only [one_smul] using hsum0)
  exact one_ne_zero (hzero ⟨0, by omega⟩)

/-- **Nonexistence of spherical Coxeter orthoschemes**: there is no acute spherical orthoscheme
(`3 ≤ n`) whose adjacent dihedral angles are all submultiples `π / m_k` (`m_k ≥ 3`). -/
theorem not_exists_coxeter_isAcuteSphericalOrthoscheme {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : Fin n → E)
    (hu : IsAcuteSphericalOrthoscheme u) (m : Fin n → ℕ) (hm : ∀ k, 3 ≤ m k)
    (hang : ∀ k, Real.pi - InnerProductGeometry.angle (u k) (u (cyclicNext k)) =
      Real.pi / (m k : ℝ)) : False := by
  have hnonpos : ∀ r s : Fin n, r ≠ s → ⟪u r, u s⟫_ℝ ≤ 0 := fun r s hrs ↦ by
    by_cases hp : s = cyclicPrev r
    · subst hp; rw [real_inner_comm]
      have hc := hu.2.2.2.1 (cyclicPrev r)
      rw [cyclicNext_cyclicPrev] at hc
      rw [inner_unit_eq_neg_cos_dihedral (hu.2.2.1 (cyclicPrev r)) (hu.2.2.1 r)]
      exact neg_nonpos.mpr
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.1, Real.pi_pos], hc.2.le⟩)
    · by_cases hn' : s = cyclicNext r
      · subst hn'
        have hc := hu.2.2.2.1 r
        rw [inner_unit_eq_neg_cos_dihedral (hu.2.2.1 r) (hu.2.2.1 (cyclicNext r))]
        exact neg_nonpos.mpr
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hc.1, Real.pi_pos], hc.2.le⟩)
      · rw [hu.2.2.2.2 r s hrs.symm hp hn']
  have hadj : ∀ k : Fin n, ⟪u k, u (cyclicNext k)⟫_ℝ ≤ -(1 / 2 : ℝ) := fun k ↦ by
    rw [inner_unit_eq_neg_cos_dihedral (hu.2.2.1 k) (hu.2.2.1 (cyclicNext k)), hang k]
    linarith [cos_pi_div_nat_ge_half (hm k)]
  exact not_exists_acute_coxeter_cycle hu.1 hu.2.1 hu.2.2.1 hnonpos hadj

/-- **Coxeter diagram cycle obstruction**: the Coxeter diagram of a spherical Coxeter simplex
cannot contain a cycle of length `m ≥ 3` with edge labels `M (c r) (c (r + 1)) ≥ 3`. -/
theorem not_cycle_sphericalCoxeterSimplex {n m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : CoxeterMatrix (Fin n)) (u : Fin n → E)
    (hli : LinearIndependent ℝ u) (hnorm : ∀ i, ‖u i‖ = 1)
    (hcox : ∀ i j, i ≠ j → 2 ≤ M i j ∧
      Real.pi - InnerProductGeometry.angle (u i) (u j) = Real.pi / (M i j : ℝ))
    (hm : 3 ≤ m) (c : Fin m ↪ Fin n) (hcycle : ∀ r, 3 ≤ M (c r) (c (cyclicNext r))) :
    False := by
  let v : Fin m → E := fun r ↦ u (c r)
  have hv_li : LinearIndependent ℝ v := hli.comp c c.injective
  have hv_norm : ∀ r, ‖v r‖ = 1 := fun r ↦ hnorm (c r)
  have hv_nonpos : ∀ r s, r ≠ s → ⟪v r, v s⟫_ℝ ≤ 0 := fun r s hrs ↦ by
    obtain ⟨hm2, hang⟩ := hcox (c r) (c s) (c.injective.ne hrs)
    rw [inner_unit_eq_neg_cos_dihedral (hv_norm r) (hv_norm s), hang]
    have hmR : (2 : ℝ) ≤ (M (c r) (c s) : ℝ) := by exact_mod_cast hm2
    have hnn : 0 ≤ Real.pi / (M (c r) (c s) : ℝ) :=
      div_nonneg Real.pi_pos.le (by positivity)
    exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hmR⟩)
  have hv_adj : ∀ r, ⟪v r, v (cyclicNext r)⟫_ℝ ≤ -(1 / 2 : ℝ) := fun r ↦ by
    have hm2 : 2 ≤ m := by omega
    obtain ⟨_, hang⟩ := hcox (c r) (c (cyclicNext r))
      (c.injective.ne (cyclicNext_ne_self hm2 r).symm)
    rw [inner_unit_eq_neg_cos_dihedral (hv_norm r) (hv_norm (cyclicNext r)), hang]
    linarith [cos_pi_div_nat_ge_half (hcycle r)]
  exact not_exists_acute_coxeter_cycle hm hv_li hv_norm hv_nonpos hv_adj

end AcuteAndCoxeter

/-! ### 4. Cross-ratio of time-like lines and Papadopoulos–Yamada identity -/

section CrossRatio

/-- Every vector in `futureCone` is nonzero. -/
theorem ne_zero_of_mem_futureCone {x : Fin 2 → ℝ} (hx : x ∈ futureCone) : x ≠ 0 := fun h0 ↦ by
  have hx1 := (mem_futureCone_iff.mp hx).2
  rw [h0, Pi.zero_apply] at hx1
  exact lt_irrefl 0 hx1

/-- Projective line in `ℙ ℝ (Fin 2 → ℝ)` spanned by a future time-like vector `x ∈ futureCone`. -/
def timelikeLine (x : Fin 2 → ℝ) (hx : x ∈ futureCone) : ℙ ℝ (Fin 2 → ℝ) :=
  Projectivization.mk ℝ x (ne_zero_of_mem_futureCone hx)

/-- Definitional unfolding of `timelikeLine`. -/
theorem timelikeLine_def (x : Fin 2 → ℝ) (hx : x ∈ futureCone) :
    timelikeLine x hx = Projectivization.mk ℝ x (ne_zero_of_mem_futureCone hx) := by rfl

/-- `timelikeLine` is invariant under positive scalar multiplication. -/
@[simp, grind =] theorem timelikeLine_smul {c : ℝ} (hc : 0 < c) {x : Fin 2 → ℝ}
    (hx : x ∈ futureCone) :
    timelikeLine (c • x) (smul_mem_futureCone hc hx) = timelikeLine x hx :=
  (Projectivization.mk_eq_mk_iff' ℝ (c • x) x
    (ne_zero_of_mem_futureCone (smul_mem_futureCone hc hx))
    (ne_zero_of_mem_futureCone hx)).mpr ⟨c, rfl⟩

/-- Any point on an affine line `t ↦ a + t • v` missing the origin (`detFinTwo a v ≠ 0`) is
nonzero. -/
theorem affineLine_ne_zero {a v : Fin 2 → ℝ} (hav : Projectivization.detFinTwo a v ≠ 0) (t : ℝ) :
    a + t • v ≠ 0 := fun h0 ↦ by
  have ha : a = (-t) • v := (eq_neg_of_add_eq_zero_left h0).trans (neg_smul t v).symm
  apply hav
  rw [ha, Projectivization.detFinTwo_smul_left, Projectivization.detFinTwo_self, mul_zero]

private lemma detFinTwo_affineLine (a v : Fin 2 → ℝ) (s t : ℝ) :
    Projectivization.detFinTwo (a + s • v) (a + t • v) =
      (t - s) * Projectivization.detFinTwo a v := by
  simp only [Projectivization.detFinTwo_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Affine-line cross-ratio formula (lines 612–615): for an affine line `t ↦ a + t • v` missing
`0`, the projective cross-ratio of the four lines through `a + u_i • v` equals
`((u₂ - u₀) / (u₂ - u₁)) * ((u₃ - u₁) / (u₃ - u₀))`. -/
theorem crossRatio_affineLine {a v : Fin 2 → ℝ} (hav : Projectivization.detFinTwo a v ≠ 0)
    {u₀ u₁ u₂ u₃ : ℝ} (h₀₃ : u₀ ≠ u₃) (h₁₂ : u₁ ≠ u₂) :
    Projectivization.crossRatio
        (Projectivization.mk ℝ (a + u₀ • v) (affineLine_ne_zero hav u₀))
        (Projectivization.mk ℝ (a + u₁ • v) (affineLine_ne_zero hav u₁))
        (Projectivization.mk ℝ (a + u₂ • v) (affineLine_ne_zero hav u₂))
        (Projectivization.mk ℝ (a + u₃ • v) (affineLine_ne_zero hav u₃)) =
      ((((u₂ - u₀) / (u₂ - u₁)) * ((u₃ - u₁) / (u₃ - u₀)) : ℝ) : OnePoint ℝ) := by
  have hden : Projectivization.detFinTwo (a + u₀ • v) (a + u₃ • v) *
      Projectivization.detFinTwo (a + u₁ • v) (a + u₂ • v) ≠ 0 := by
    rw [detFinTwo_affineLine, detFinTwo_affineLine]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₀₃.symm) hav)
      (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) hav)
  rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden, OnePoint.coe_eq_coe]
  simp only [detFinTwo_affineLine]
  field_simp [hav, sub_ne_zero.mpr h₀₃.symm, sub_ne_zero.mpr h₁₂.symm]

private lemma detFinTwo_hypTransMatrix {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) (α β : ℝ) :
    Projectivization.detFinTwo ((hypTransMatrix α).mulVec η) ((hypTransMatrix β).mulVec η) =
      -Real.sinh (β - α) := by
  have hl := (mem_unitHyperbola_iff.mp hη).1
  rw [lorentzInner_apply] at hl
  rw [Projectivization.detFinTwo_def, mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one,
    mulVec_hypTransMatrix_zero, mulVec_hypTransMatrix_one, Real.sinh_sub]
  linear_combination (Real.cosh α * Real.sinh β - Real.sinh α * Real.cosh β) * hl

private lemma detFinTwo_self_hypTransMatrix {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola) (β : ℝ) :
    Projectivization.detFinTwo η ((hypTransMatrix β).mulVec η) = -Real.sinh β := by
  simpa only [hypTransMatrix_zero, Matrix.one_mulVec, sub_zero] using
    detFinTwo_hypTransMatrix hη 0 β

/-- **Papadopoulos–Yamada cross-ratio identity** (lines 616–619): for `η ∈ unitHyperbola` and
positive angles `φ₁, φ₂, φ₃ > 0`, the cross-ratio `λ = [L₀, L₁; L₂, L₃]` of the four ordered
time-like lines `η, H_{φ₁} η, H_{φ₁+φ₂} η, H_{φ₁+φ₂+φ₃} η` satisfies `1 < λ` and
`(sinh φ₁ * sinh φ₃) / (sinh (φ₁ + φ₂) * sinh (φ₂ + φ₃)) = (λ - 1) / λ = [L₀, L₃; L₁, L₂]`. -/
theorem crossRatio_timelikeLine_hypTransMatrix {η : Fin 2 → ℝ} (hη : η ∈ unitHyperbola)
    {φ₁ φ₂ φ₃ : ℝ} (h₁ : 0 < φ₁) (h₂ : 0 < φ₂) (h₃ : 0 < φ₃) :
    let hη_fut := unitHyperbola_subset_futureCone hη
    let L₀ := timelikeLine η hη_fut
    let L₁ := timelikeLine ((hypTransMatrix φ₁).mulVec η) (mem_futureCone_hypTransMatrix hη_fut)
    let L₂ := timelikeLine ((hypTransMatrix (φ₁ + φ₂)).mulVec η)
      (mem_futureCone_hypTransMatrix hη_fut)
    let L₃ := timelikeLine ((hypTransMatrix (φ₁ + φ₂ + φ₃)).mulVec η)
      (mem_futureCone_hypTransMatrix hη_fut)
    let lam := (Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) /
      (Real.sinh φ₂ * Real.sinh (φ₁ + φ₂ + φ₃))
    1 < lam ∧
    Projectivization.crossRatio L₀ L₁ L₂ L₃ = (lam : OnePoint ℝ) ∧
    (Real.sinh φ₁ * Real.sinh φ₃) / (Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) =
      (lam - 1) / lam ∧
    ((lam - 1) / lam : OnePoint ℝ) = Projectivization.crossRatio L₀ L₃ L₁ L₂ := by
  dsimp only
  have hs1 : 0 < Real.sinh φ₁ := Real.sinh_pos_iff.mpr h₁
  have hs2 : 0 < Real.sinh φ₂ := Real.sinh_pos_iff.mpr h₂
  have hs3 : 0 < Real.sinh φ₃ := Real.sinh_pos_iff.mpr h₃
  have hs12 : 0 < Real.sinh (φ₁ + φ₂) := Real.sinh_pos_iff.mpr (add_pos h₁ h₂)
  have hs23 : 0 < Real.sinh (φ₂ + φ₃) := Real.sinh_pos_iff.mpr (add_pos h₂ h₃)
  have hs123 : 0 < Real.sinh (φ₁ + φ₂ + φ₃) := Real.sinh_pos_iff.mpr (by linarith)
  have hid := sinh_add_mul_sinh_add_sub_sinh_mul_sinh φ₁ φ₂ φ₃
  have h1_lt : 1 < (Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) /
      (Real.sinh φ₂ * Real.sinh (φ₁ + φ₂ + φ₃)) := by
    rw [one_lt_div (mul_pos hs2 hs123)]; nlinarith [mul_pos hs1 hs3]
  have hratio : (Real.sinh φ₁ * Real.sinh φ₃) / (Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) =
      ((Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) / (Real.sinh φ₂ * Real.sinh (φ₁ + φ₂ + φ₃)) -
        1) / ((Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) /
          (Real.sinh φ₂ * Real.sinh (φ₁ + φ₂ + φ₃))) := by
    have hne1 : Real.sinh φ₂ * Real.sinh (φ₁ + φ₂ + φ₃) ≠ 0 := (mul_pos hs2 hs123).ne'
    have hne2 : Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃) ≠ 0 := (mul_pos hs12 hs23).ne'
    field_simp; linarith
  have hden1 : Projectivization.detFinTwo η ((hypTransMatrix (φ₁ + φ₂ + φ₃)).mulVec η) *
      Projectivization.detFinTwo ((hypTransMatrix φ₁).mulVec η)
        ((hypTransMatrix (φ₁ + φ₂)).mulVec η) ≠ 0 := by
    rw [detFinTwo_self_hypTransMatrix hη, detFinTwo_hypTransMatrix hη, add_sub_cancel_left]
    exact mul_ne_zero (neg_ne_zero.mpr hs123.ne') (neg_ne_zero.mpr hs2.ne')
  have hden2 : Projectivization.detFinTwo η ((hypTransMatrix (φ₁ + φ₂)).mulVec η) *
      Projectivization.detFinTwo ((hypTransMatrix (φ₁ + φ₂ + φ₃)).mulVec η)
        ((hypTransMatrix φ₁).mulVec η) ≠ 0 := by
    rw [detFinTwo_self_hypTransMatrix hη, detFinTwo_hypTransMatrix hη,
      show φ₁ - (φ₁ + φ₂ + φ₃) = -(φ₂ + φ₃) by ring, Real.sinh_neg, neg_neg]
    exact mul_ne_zero (neg_ne_zero.mpr hs12.ne') hs23.ne'
  refine ⟨h1_lt, ?_, hratio, ?_⟩
  · simp only [timelikeLine_def]
    rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden1, OnePoint.coe_eq_coe,
      detFinTwo_self_hypTransMatrix hη, detFinTwo_self_hypTransMatrix hη,
      detFinTwo_hypTransMatrix hη, detFinTwo_hypTransMatrix hη, add_sub_cancel_left,
      show φ₁ + φ₂ + φ₃ - φ₁ = φ₂ + φ₃ by ring]
    ring
  · rw [← hratio]
    symm
    simp only [timelikeLine_def]
    rw [Projectivization.crossRatio_mk_eq_coe_of_ne_zero _ _ _ _ hden2, OnePoint.coe_eq_coe,
      detFinTwo_self_hypTransMatrix hη, detFinTwo_self_hypTransMatrix hη,
      detFinTwo_hypTransMatrix hη, detFinTwo_hypTransMatrix hη,
      show φ₁ + φ₂ - (φ₁ + φ₂ + φ₃) = -φ₃ by ring,
      show φ₁ - (φ₁ + φ₂ + φ₃) = -(φ₂ + φ₃) by ring, Real.sinh_neg, Real.sinh_neg, neg_neg]
    field_simp [hs12.ne', hs23.ne']

end CrossRatio

/-! ### 5. Realization of acute spherical orthoschemes and sequential-proof note -/

section Realization

private lemma mem_equiv_image_iff {α β : Type*} (e : α ≃ β) (s : Set α) (y : β) :
    y ∈ e '' s ↔ e.symm y ∈ s :=
  ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- **Realization of all acute spherical orthoschemes** (`3 ≤ n`, lines 620–621): every
`n`-dimensional acute spherical orthoscheme with unit inward normals `u : Fin n → E` is
linearly isometric to `closedOrthoscheme φ hφ` for suitable positive angles `φ : Fin n → ℝ`. -/
theorem exists_angles_linearIsometryEquiv_closedOrthoscheme {n : ℕ} (hn : 3 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim : Module.finrank ℝ E = n)
    {u : Fin n → E} (hu : IsAcuteSphericalOrthoscheme u) :
    ∃ (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) (e : E ≃ₗᵢ[ℝ] CoareaSpace φ hφ),
      (∀ i, e (u i) = orthoschemeUnitNormal φ hφ i) ∧
      e.sphereEquiv 1 '' {x : Metric.sphere (0 : E) 1 | ∀ i, 0 ≤ ⟪u i, x.1⟫_ℝ} =
        closedOrthoscheme φ hφ ∧
      e.sphereEquiv 1 '' {x : Metric.sphere (0 : E) 1 | ∀ i, 0 < ⟪u i, x.1⟫_ℝ} =
        openOrthoscheme φ hφ ∧
      ∀ i, e.sphereEquiv 1 '' {x : Metric.sphere (0 : E) 1 |
        (∀ j, 0 ≤ ⟪u j, x.1⟫_ℝ) ∧ ⟪u i, x.1⟫_ℝ = 0} = orthoschemeFacet φ hφ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hdim
  let G : Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ := Matrix.gram ℝ u
  have hG_apply : ∀ i j, G i j = ⟪u i, u j⟫_ℝ := fun i j ↦ by
    dsimp only [G]; exact Matrix.gram_apply u i j
  have hG : G.PosDef := Matrix.posDef_gram_of_linearIndependent hu.2.1
  have hdiag : ∀ k, G k k = 1 := fun k ↦ by
    rw [hG_apply, real_inner_self_eq_norm_sq, hu.2.2.1 k, one_pow]
  have hadj : ∀ k, G k (cyclicNext k) < 0 := fun k ↦ by
    have hc := hu.2.2.2.1 k
    rw [hG_apply, inner_unit_eq_neg_cos_dihedral (hu.2.2.1 k) (hu.2.2.1 (cyclicNext k))]
    exact neg_neg_iff_pos.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], hc.2⟩)
  have hnonadj : ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → G k j = 0 :=
    fun k j hjk hprev hnext ↦ by rw [hG_apply]; exact hu.2.2.2.2 k j hjk hprev hnext
  obtain ⟨φ, d, hφ, hd, hcoarea⟩ :=
    exists_angles_coareaMatrix_eq_diag_mul_gram hn hG hdiag hadj hnonadj
  have hd_eq : ∀ i, ‖orthoschemeInwardNormal φ hφ i‖ = d i := fun i ↦
    eq_of_sq_eq_nonneg (norm_nonneg _) (hd i).le <| by
      rw [norm_sq_orthoschemeInwardNormal, hcoarea i i, hdiag i]; ring
  have hunit_inner : ∀ i j,
      ⟪orthoschemeUnitNormal φ hφ i, orthoschemeUnitNormal φ hφ j⟫_ℝ = ⟪u i, u j⟫_ℝ :=
    fun i j ↦ by
      rw [inner_orthoschemeUnitNormal, ← norm_orthoschemeInwardNormal φ hφ i,
        ← norm_orthoschemeInwardNormal φ hφ j, hd_eq i, hd_eq j, hcoarea i j, hG_apply]
      have hdi := (hd i).ne'; have hdj := (hd j).ne'; field_simp
  have hunit_li : LinearIndependent ℝ (orthoschemeUnitNormal φ hφ) :=
    (isAcuteSphericalOrthoscheme_orthoschemeUnitNormal hn φ hφ).2.1
  let bu : Module.Basis (Fin (m + 3)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hu.2.1 (by simp [hdim])
  let bv : Module.Basis (Fin (m + 3)) ℝ (CoareaSpace φ hφ) :=
    basisOfLinearIndependentOfCardEqFinrank hunit_li (by simp)
  have hbu : ∀ i, bu i = u i := fun i ↦
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank hu.2.1 (by simp [hdim])) i
  have hbv : ∀ i, bv i = orthoschemeUnitNormal φ hφ i := fun i ↦
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank hunit_li (by simp)) i
  let T : E ≃ₗ[ℝ] CoareaSpace φ hφ := bu.equiv bv (Equiv.refl (Fin (m + 3)))
  have hT_apply : ∀ i, T (u i) = orthoschemeUnitNormal φ hφ i := fun i ↦ by
    dsimp only [T]; rw [← hbu i, bu.equiv_apply, Equiv.refl_apply, hbv i]
  have hT_inner : ∀ x y : E, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
    conv_lhs => rw [← bu.sum_repr x, ← bu.sum_repr y]
    conv_rhs => rw [← bu.sum_repr x, ← bu.sum_repr y]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbu i, hbu j, hT_apply i, hT_apply j, hunit_inner i j]
  let e : E ≃ₗᵢ[ℝ] CoareaSpace φ hφ := T.isometryOfInner hT_inner
  have he_u : ∀ i, e (u i) = orthoschemeUnitNormal φ hφ i := fun i ↦ hT_apply i
  have hinner_e : ∀ (y : Metric.sphere (0 : CoareaSpace φ hφ) 1) (i : Fin (m + 3)),
      ⟪u i, ((e.sphereEquiv 1).symm y).1⟫_ℝ =
        ‖orthoschemeInwardNormal φ hφ i‖⁻¹ * ⟪orthoschemeInwardNormal φ hφ i, y.1⟫_ℝ :=
    fun y i ↦ by
      rw [LinearIsometryEquiv.sphereEquiv_symm, LinearIsometryEquiv.coe_sphereEquiv_apply,
        ← e.inner_map_eq_flip, he_u i, orthoschemeUnitNormal_def, real_inner_smul_left]
  refine ⟨φ, hφ, e, he_u, ?_, ?_, ?_⟩
  · ext y; rw [mem_equiv_image_iff, mem_closedOrthoscheme_iff_inner_nonneg]
    simp only [Set.mem_ofPred_eq, hinner_e]
    exact forall_congr' fun i ↦
      mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ i))
  · ext y; rw [mem_equiv_image_iff, mem_openOrthoscheme_iff_inner_pos]
    simp only [Set.mem_ofPred_eq, hinner_e]
    exact forall_congr' fun i ↦
      mul_pos_iff_of_pos_left (inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ i))
  · intro i; ext y
    rw [mem_equiv_image_iff, mem_orthoschemeFacet_iff_inner_eq_zero,
      mem_closedOrthoscheme_iff_inner_nonneg]
    simp only [Set.mem_ofPred_eq, hinner_e, mul_eq_zero,
      (inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ i)).ne', false_or]
    exact and_congr_left' <| forall_congr' fun j ↦
      mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_orthoschemeInwardNormal_pos φ hφ j))

/-- **Realization of acute arcs (`n = 2`)**: every geodesic arc length `θ ∈ (0, π / 2)` is
realized by equal positive angles `φ : Fin 2 → ℝ`. -/
theorem exists_angles_fin_two_sphericalDist_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ (φ : Fin 2 → ℝ) (hφ : ∀ i, 0 < φ i),
      Metric.sphericalDist 1 (orthoschemeVertex φ hφ 0) (orthoschemeVertex φ hφ 1) = θ := by
  have hc_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hc_lt1 : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ hθ.1
  have hinv_gt1 : 1 < (Real.cos θ)⁻¹ := (one_lt_inv₀ hc_pos).mpr hc_lt1
  let φ₀ : ℝ := Real.arcosh (Real.cos θ)⁻¹
  have hφ₀ : 0 < φ₀ := Real.arcosh_pos hinv_gt1
  let φ : Fin 2 → ℝ := fun _ ↦ φ₀
  have hφ : ∀ i, 0 < φ i := fun _ ↦ hφ₀
  refine ⟨φ, hφ, ?_⟩
  have hdist_mem := sphericalDist_orthoschemeVertex_fin_two_mem_Ioo φ hφ
  refine Real.injOn_cos ⟨hdist_mem.1.le, by linarith [hdist_mem.2, Real.pi_pos]⟩
    ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ ?_
  rw [cos_sphericalDist_orthoschemeVertex_fin_two]
  dsimp only [φ]
  rw [show φ₀ + φ₀ = 2 * φ₀ by ring, Real.sinh_two_mul,
    show Real.sinh φ₀ + Real.sinh φ₀ = 2 * Real.sinh φ₀ by ring]
  have hs0 : Real.sinh φ₀ ≠ 0 := (Real.sinh_pos_iff.mpr hφ₀).ne'
  have hcosh : Real.cosh φ₀ = (Real.cos θ)⁻¹ := Real.cosh_arcosh hinv_gt1.le
  rw [show 2 * Real.sinh φ₀ / (2 * Real.sinh φ₀ * Real.cosh φ₀) = (Real.cosh φ₀)⁻¹ by
    field_simp [hs0], hcosh, inv_inv]

/-- Explicit `4`-facet equilateral acute spherical orthoscheme in `EuclideanSpace ℝ (Fin 4)` with
adjacent dihedral cosine `1 / √5` (`cos² θ = 1 / 5`). -/
def equilateralFourOrthoscheme : Fin 4 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2), Real.sqrt (1 / 2), 0,
      Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2)]
  | 1 => WithLp.toLp 2 ![Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2), 0, Real.sqrt (1 / 2),
      -Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2)]
  | 2 => WithLp.toLp 2 ![Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2), -Real.sqrt (1 / 2), 0,
      Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2)]
  | 3 => WithLp.toLp 2 ![Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2), 0, -Real.sqrt (1 / 2),
      -Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2)]

private lemma one_fourth_sub_half_inv_sqrt5_pos :
    0 < 1 / 4 - (1 / Real.sqrt 5) / 2 := by
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc_lt : 1 / Real.sqrt 5 < 1 / 2 :=
    (one_div_lt_one_div (by positivity) (by norm_num)).mpr h2_lt
  linarith

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma inner_equilateralFourOrthoscheme_eq (i j : Fin 4) :
    ⟪equilateralFourOrthoscheme i, equilateralFourOrthoscheme j⟫_ℝ =
      if i = j then 1
      else if j = cyclicNext i ∨ i = cyclicNext j then -(1 / Real.sqrt 5) else 0 := by
  have ha2 : Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2) *
      Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2) = 1 / 4 - (1 / Real.sqrt 5) / 2 :=
    Real.mul_self_sqrt one_fourth_sub_half_inv_sqrt5_pos.le
  have hb2 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hd2 : Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2) *
      Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2) = 1 / 4 + (1 / Real.sqrt 5) / 2 :=
    Real.mul_self_sqrt (by positivity)
  have hc0 : cyclicNext (0 : Fin 4) = 1 := by rw [cyclicNext_def]; decide
  have hc1 : cyclicNext (1 : Fin 4) = 2 := by rw [cyclicNext_def]; decide
  have hc2 : cyclicNext (2 : Fin 4) = 3 := by rw [cyclicNext_def]; decide
  have hc3 : cyclicNext (3 : Fin 4) = 0 := by rw [cyclicNext_def]; decide
  revert i j
  refine forall_fin_four ?_ ?_ ?_ ?_ <;> refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp only [equilateralFourOrthoscheme, PiLp.inner_apply, Fin.sum_univ_four,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      hc0, hc1, hc2, hc3, Fin.reduceEq, or_self, or_true, or_false,
      ite_true, ite_false, mul_zero, zero_mul, add_zero, neg_mul,
      mul_neg, neg_neg] <;>
    (rw [ha2]; (try rw [hb2]); rw [hd2]; ring)

/-- `equilateralFourOrthoscheme` is a genuine `4`-facet acute spherical orthoscheme with
all adjacent dihedral angles satisfying `cos² θ = 1 / 5`. -/
theorem isAcuteSphericalOrthoscheme_equilateralFourOrthoscheme :
    IsAcuteSphericalOrthoscheme equilateralFourOrthoscheme ∧
      ∀ k : Fin 4, Real.cos (Real.pi - InnerProductGeometry.angle
        (equilateralFourOrthoscheme k) (equilateralFourOrthoscheme (cyclicNext k))) ^ 2 =
        1 / 5 := by
  have ha_pos : 0 < Real.sqrt (1 / 4 - (1 / Real.sqrt 5) / 2) :=
    Real.sqrt_pos.mpr one_fourth_sub_half_inv_sqrt5_pos
  have hb_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hd_pos : 0 < Real.sqrt (1 / 4 + (1 / Real.sqrt 5) / 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnorm : ∀ i : Fin 4, ‖equilateralFourOrthoscheme i‖ = 1 := fun i ↦
    eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one <| by
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_equilateralFourOrthoscheme_eq i i,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hli : LinearIndependent ℝ equilateralFourOrthoscheme := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hc0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) hg
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 1) hg
    have hc2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 2) hg
    have hc3 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 3) hg
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      equilateralFourOrthoscheme, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, zero_add]
      at hc0 hc1 hc2 hc3
    have h02 : g 0 = g 2 := by nlinarith
    have h13 : g 1 = g 3 := by nlinarith
    have hsum1 : g 0 + g 1 + g 2 + g 3 = 0 := by nlinarith
    have hsum2 : g 0 - g 1 + g 2 - g 3 = 0 := by nlinarith
    intro i; fin_cases i <;> dsimp <;> linarith
  have hadj_inner : ∀ k : Fin 4,
      ⟪equilateralFourOrthoscheme k, equilateralFourOrthoscheme (cyclicNext k)⟫_ℝ =
        -(1 / Real.sqrt 5) := fun k ↦ by
    rw [inner_equilateralFourOrthoscheme_eq,
      ite_eq_right_iff.mpr fun h ↦ ((cyclicNext_ne_self (by decide) k).symm h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim]
  have hcos_eq : ∀ k : Fin 4, Real.cos (Real.pi - InnerProductGeometry.angle
      (equilateralFourOrthoscheme k) (equilateralFourOrthoscheme (cyclicNext k))) =
      1 / Real.sqrt 5 := fun k ↦ by
    rw [Real.cos_pi_sub, InnerProductGeometry.cos_angle, hnorm k, hnorm (cyclicNext k), mul_one,
      div_one, hadj_inner k, neg_neg]
  have hacute : ∀ k : Fin 4, Real.pi - InnerProductGeometry.angle
      (equilateralFourOrthoscheme k) (equilateralFourOrthoscheme (cyclicNext k)) ∈
      Set.Ioo 0 (Real.pi / 2) := fun k ↦ by
    set α := Real.pi - InnerProductGeometry.angle
      (equilateralFourOrthoscheme k) (equilateralFourOrthoscheme (cyclicNext k))
    have hnn : 0 ≤ α := sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _)
    have hle_pi : α ≤ Real.pi := sub_le_self _ (InnerProductGeometry.angle_nonneg _ _)
    have h1_lt : (1 : ℝ) < Real.sqrt 5 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hcos_mem : Real.cos α ∈ Set.Ioo 0 1 := by
      rw [hcos_eq k]; exact ⟨by positivity, (div_lt_one (by positivity)).mpr h1_lt⟩
    refine ⟨lt_of_le_of_ne hnn fun h0 ↦ ?_, lt_of_not_ge fun hge ↦ ?_⟩
    · rw [← h0, Real.cos_zero] at hcos_mem; exact hcos_mem.2.ne rfl
    · have hle := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hnn, hle_pi⟩ hge
      rw [Real.cos_pi_div_two] at hle; linarith [hcos_mem.1]
  have hnonadj : ∀ k j : Fin 4, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k →
      ⟪equilateralFourOrthoscheme k, equilateralFourOrthoscheme j⟫_ℝ = 0 := by
    intro k j hjk hprev hnext
    rw [inner_equilateralFourOrthoscheme_eq,
      ite_eq_right_iff.mpr fun h ↦ (hjk.symm h).elim, ite_eq_right_iff.mpr]
    rintro (rfl | hkj)
    · exact False.elim (hnext rfl)
    · exact False.elim (hprev (by rw [hkj, cyclicPrev_cyclicNext]))
  refine ⟨⟨by decide, hli, hnorm, hacute, hnonadj⟩, fun k ↦ ?_⟩
  rw [hcos_eq k, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- **Formalization note (sequential proof obstruction, lines 629–635)**:
1. There exist valid Step-1 parameters `φ₁ = log (5 / 2), φ₂ = log 2, φ₃ = log 3 > 0`
   satisfying `(sinh φ₁ * sinh φ₃) / (sinh (φ₁ + φ₂) * sinh (φ₂ + φ₃)) = 1 / 5` for which no
   `φ₄ > 0` solves Step 2's equation
   `(sinh φ₂ * sinh φ₄) / (sinh (φ₂ + φ₃) * sinh (φ₃ + φ₄)) = 1 / 5`.
2. Likewise for `φ₂ = 1, φ₃ = 1`, no `φ₄ > 0` solves
   `(sinh 1 * sinh φ₄) / (sinh (1 + 1) * sinh (1 + φ₄)) = 1 / 5`. -/
theorem not_exists_sequential_step_four_one_fifth :
    (∃ φ₁ φ₂ φ₃ : ℝ, 0 < φ₁ ∧ 0 < φ₂ ∧ 0 < φ₃ ∧
      (Real.sinh φ₁ * Real.sinh φ₃) / (Real.sinh (φ₁ + φ₂) * Real.sinh (φ₂ + φ₃)) = 1 / 5 ∧
      ¬ ∃ φ₄ : ℝ, 0 < φ₄ ∧
        (Real.sinh φ₂ * Real.sinh φ₄) / (Real.sinh (φ₂ + φ₃) * Real.sinh (φ₃ + φ₄)) = 1 / 5) ∧
    ¬ ∃ φ₄ : ℝ, 0 < φ₄ ∧
      (Real.sinh 1 * Real.sinh φ₄) / (Real.sinh (1 + 1) * Real.sinh (1 + φ₄)) = 1 / 5 := by
  refine ⟨⟨Real.log (5 / 2), Real.log 2, Real.log 3, Real.log_pos (by norm_num),
      Real.log_pos (by norm_num), Real.log_pos (by norm_num), ?_, ?_⟩, ?_⟩
  · have he1 : Real.exp (Real.log (5 / 2)) = 5 / 2 := Real.exp_log (by norm_num)
    have he2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have he3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
    have hs1 : Real.sinh (Real.log (5 / 2)) = 21 / 20 := by
      rw [Real.sinh_eq, Real.exp_neg, he1]; norm_num
    have hs3 : Real.sinh (Real.log 3) = 4 / 3 := by
      rw [Real.sinh_eq, Real.exp_neg, he3]; norm_num
    have hs12 : Real.sinh (Real.log (5 / 2) + Real.log 2) = 12 / 5 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_add, he1, he2]; norm_num
    have hs23 : Real.sinh (Real.log 2 + Real.log 3) = 35 / 12 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_add, he2, he3]; norm_num
    rw [hs1, hs3, hs12, hs23]; norm_num
  · rintro ⟨φ₄, hφ₄, heq⟩
    have he2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have he3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
    have hs2 : Real.sinh (Real.log 2) = 3 / 4 := by
      rw [Real.sinh_eq, Real.exp_neg, he2]; norm_num
    have hs23 : Real.sinh (Real.log 2 + Real.log 3) = 35 / 12 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_add, he2, he3]; norm_num
    have h3s : 3 * Real.sinh φ₄ < Real.sinh (Real.log 3 + φ₄) := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add, he3,
        show -(Real.log 3 + φ₄) = -Real.log 3 + -φ₄ by ring, Real.exp_add,
        Real.exp_neg (Real.log 3), he3]
      linarith [Real.exp_pos (-φ₄)]
    have hs4_pos : 0 < Real.sinh φ₄ := Real.sinh_pos_iff.mpr hφ₄
    have hden_pos : 0 < (35 / 12 : ℝ) * Real.sinh (Real.log 3 + φ₄) :=
      mul_pos (by norm_num) (lt_trans (mul_pos (by norm_num) hs4_pos) h3s)
    rw [hs2, hs23, div_eq_iff hden_pos.ne'] at heq
    nlinarith
  · rintro ⟨φ₄, hφ₄, heq⟩
    have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      exact hs
    have hexp_mul_lt : Real.exp 1 * Real.sinh φ₄ < Real.sinh (1 + φ₄) := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add,
        show -(1 + φ₄) = -1 + -φ₄ by ring, Real.exp_add, Real.exp_neg 1]
      have hinv_lt : (Real.exp 1)⁻¹ < Real.exp 1 := by
        have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
        exact (inv_lt_one_of_one_lt₀ h1).trans h1
      linarith [mul_lt_mul_of_pos_right hinv_lt (Real.exp_pos (-φ₄))]
    have h2cosh : Real.sinh (1 + 1) = 2 * Real.sinh 1 * Real.cosh 1 := by
      rw [show (1 + 1 : ℝ) = 2 * 1 by ring, Real.sinh_two_mul]
    have hcosh_exp : Real.exp 1 < 2 * Real.cosh 1 := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-1)]
    have hs1_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    have hs4_pos : 0 < Real.sinh φ₄ := Real.sinh_pos_iff.mpr hφ₄
    have hs14_pos : 0 < Real.sinh (1 + φ₄) := Real.sinh_pos_iff.mpr (by linarith)
    have hs2_pos : 0 < Real.sinh (1 + 1) := Real.sinh_pos_iff.mpr (by norm_num)
    rw [div_eq_iff (mul_pos hs2_pos hs14_pos).ne'] at heq
    have hstep0 : Real.sinh (1 + 1) * Real.sinh (1 + φ₄) =
        Real.sinh 1 * ((2 * Real.cosh 1) * Real.sinh (1 + φ₄)) := by rw [h2cosh]; ring
    have hstep1 : Real.sinh 1 * (Real.exp 1 * (Real.exp 1 * Real.sinh φ₄)) <
        Real.sinh 1 * ((2 * Real.cosh 1) * Real.sinh (1 + φ₄)) := by
      refine mul_lt_mul_of_pos_left ?_ hs1_pos
      exact mul_lt_mul hcosh_exp hexp_mul_lt.le (mul_pos (by linarith) hs4_pos) (by positivity)
    have hstep2 : 5 * Real.sinh 1 * Real.sinh φ₄ <
        Real.sinh 1 * (Real.exp 1 * (Real.exp 1 * Real.sinh φ₄)) := by
      nlinarith [sq_nonneg (Real.exp 1 - 5 / 2), mul_pos hs1_pos hs4_pos]
    rw [hstep0] at heq
    linarith [hstep1, hstep2]

end Realization

end
end Papers.arxiv_1111_3511
