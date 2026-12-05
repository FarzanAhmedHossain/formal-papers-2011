module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.DepthOfField

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three-Dimensional Tilt and Swing Depth of Field Geometry and Profile

Formalization of the 3D hinge line geometry, f-number reduction to `depthLambda`, exact
azimuthal rotation reduction to 2D tilt, 3D profile function `profileN3D` and `profileN3DAngles`,
and the two-point contact characterization for general finite point clouds.

## Main declarations

* 3D Hinge line, limiting planes, and f-number (Section 3.4):
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.hingeDir3D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.hingeDir3D_eq_cross3`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.hingeBase3D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.hingeBase3D_eq_minNorm`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.fNumber3D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.fNumber3D_eq_directrix_ratio`.
* Azimuthal rotation reduction (Remark 8):
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.zRotMatrix`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.zRotMatrix_mem_specialOrthogonalGroup`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.zRotMulVec`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.zRotInvMulVec`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.exists_zRot_reduction`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.paperRemRot_vanishes_at_theta_zero`.
* Depth-ratio coordinate and f-number equivalence:
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.depthLambda`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.inner_plane_line_nS0`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.fNumber3D_eq_depthLambda`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.fNumber3D_eq_depthLambda_of_planes`.
* 3D profile function and two-point contact characterization (Section 3.4.1–3.4.2):
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3DAngles`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3DAngles_eq_tiltOnly`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3DAngles_zero_zero_eq_fNumberZero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3D_nonneg_and_lt`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.profileN3DAngles_le_fNumber3D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D.exists_fNumber3D_eq_profileN3DAngles`.

## Source correspondence

* Section 3.4, Eqs. (18)–(19) and Remark 8 (`egpaper_for_review.tex`, lines 621–680): 3D hinge
  line, limiting-plane f-number `fNumber3D`, and azimuthal rotation reduction
  `exists_zRot_reduction` to 2D tilt.
* Section 3.4.1–3.4.2, Eqs. (20)–(21) (lines 681–700): depth-ratio coordinate `depthLambda`,
  3D profile function `profileN3D` / `profileN3DAngles`, and two-point contact optimality
  `profileN3DAngles_le_fNumber3D` / `exists_fNumber3D_eq_profileN3DAngles`.

## Formalization notes

* In Section 3.4 (`egpaper_for_review.tex`, line 642), the normals of $\mathrm{SFP_1}$ and
  $\mathrm{SFP_2}$ are printed as $\mathbf{n^1}$ and $\mathbf{n^1}$ instead of $\mathbf{n^1}$
  and $\mathbf{n^2}$.
* In Remark 8 (lines 663–680, formula on line 676), $\sin\psi = \mathrm{sign}\,\theta \sqrt{\dots}$
  vanishes at $\theta = 0, \phi \neq 0$ under the convention $\mathrm{sign}\, 0 = 0$
  (`paperRemRot_vanishes_at_theta_zero`); using a nonvanishing sign choice $\pm 1$
  (`exists_zRot_reduction`) handles $\theta = 0, \phi \neq 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

open Papers.arxiv_1102_0048.ViewCamera
open scoped Matrix RealInnerProductSpace

/-! ### Section 3.4 — 3D Hinge line, limiting planes, and f-number -/

section Hinge3D

@[simp]
theorem inner_nS0_left (v : EuclideanSpace ℝ (Fin 3)) : inner ℝ nS0 v = v 2 := by
  rw [real_inner_comm, inner_nS0]

/-- Direction vector `V(θ, φ) = (-sin θ, sin φ cos θ, 0)ᵀ` of the 3D hinge line. -/
def hingeDir3D (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin θ) (Real.sin φ * Real.cos θ) 0

/-- Definitional unfolding of `hingeDir3D`. -/
theorem hingeDir3D_def (θ φ : ℝ) :
    hingeDir3D θ φ = vec3 (-Real.sin θ) (Real.sin φ * Real.cos θ) 0 := rfl

@[simp] theorem hingeDir3D_apply_zero (θ φ : ℝ) : hingeDir3D θ φ 0 = -Real.sin θ := rfl
@[simp] theorem hingeDir3D_apply_one (θ φ : ℝ) :
    hingeDir3D θ φ 1 = Real.sin φ * Real.cos θ := rfl
@[simp] theorem hingeDir3D_apply_two (θ φ : ℝ) : hingeDir3D θ φ 2 = 0 := rfl

/-- The 3D hinge direction vector equals `lensNormal θ φ × nS0`. -/
theorem hingeDir3D_eq_cross3 (θ φ : ℝ) : hingeDir3D θ φ = cross3 (lensNormal θ φ) nS0 := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm of `hingeDir3D θ φ`. -/
theorem norm_hingeDir3D_sq (θ φ : ℝ) :
    ‖hingeDir3D θ φ‖ ^ 2 = Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  rw [hingeDir3D_def, norm_vec3_sq]; ring

/-- `hingeDir3D θ φ ≠ 0` if and only if `sin² φ cos² θ + sin² θ ≠ 0`. -/
theorem hingeDir3D_ne_zero_iff (θ φ : ℝ) :
    hingeDir3D θ φ ≠ 0 ↔ Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := by
  rw [← norm_ne_zero_iff, ne_eq, ← sq_eq_zero_iff, norm_hingeDir3D_sq]

/-- Minimum-norm base point `W(θ, φ)` on the 3D hinge line `PSLP ∩ FFP`. -/
def hingeBase3D (f θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d := Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  vec3 (-f * (Real.sin φ * Real.cos θ) / d) (-f * Real.sin θ / d) 0

/-- Definitional unfolding of `hingeBase3D`. -/
theorem hingeBase3D_def (f θ φ : ℝ) :
    hingeBase3D f θ φ =
      let d := Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
      vec3 (-f * (Real.sin φ * Real.cos θ) / d) (-f * Real.sin θ / d) 0 := rfl

@[simp] theorem hingeBase3D_apply_zero (f θ φ : ℝ) :
    hingeBase3D f θ φ 0 =
      -f * (Real.sin φ * Real.cos θ) / (Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := rfl
@[simp] theorem hingeBase3D_apply_one (f θ φ : ℝ) :
    hingeBase3D f θ φ 1 =
      -f * Real.sin θ / (Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) := rfl
@[simp] theorem hingeBase3D_apply_two (f θ φ : ℝ) : hingeBase3D f θ φ 2 = 0 := rfl

/-- When `sin² φ cos² θ + sin² θ ≠ 0`, `hingeBase3D f θ φ` coincides with the closed-form
minimum-norm two-plane intersection solution `minNormTwoPlaneSol nS0 (lensNormal θ φ) 0 f`. -/
theorem hingeBase3D_eq_minNorm (f θ φ : ℝ)
    (hd : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    hingeBase3D f θ φ = minNormTwoPlaneSol nS0 (lensNormal θ φ) 0 f := by
  have hg : ‖cross3 nS0 (lensNormal θ φ)‖ ^ 2 =
      Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
    rw [← neg_neg (cross3 nS0 (lensNormal θ φ)), ← cross3_antisymm, ← hingeDir3D_eq_cross3,
      norm_neg, norm_hingeDir3D_sq]
  have h1 : ‖nS0‖ ^ 2 = 1 := by rw [norm_nS0, one_pow]
  have h2 : inner ℝ nS0 (lensNormal θ φ) = Real.cos φ * Real.cos θ := by
    rw [inner_nS0_left, lensNormal_apply_two]
  rw [minNormTwoPlaneSol_def, hg, h1, h2]
  ext i; fin_cases i <;> simp [nS0_def] <;> field_simp [hd]; ring

/-- `hingeBase3D f θ φ` lies on `PSLP = { X | ⟨X, nS0⟩ = 0 }`. -/
theorem inner_hingeBase3D_nS0 (f θ φ : ℝ) : inner ℝ (hingeBase3D f θ φ) nS0 = 0 := by simp

/-- When `sin² φ cos² θ + sin² θ ≠ 0`, `hingeBase3D f θ φ` lies on `FFP` (`⟨W, n_L⟩ = f`). -/
theorem inner_hingeBase3D_lensNormal (f θ φ : ℝ)
    (hd : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    inner ℝ (hingeBase3D f θ φ) (lensNormal θ φ) = f := by
  rw [inner_euclid3]
  simp only [hingeBase3D_apply_zero, hingeBase3D_apply_one, hingeBase3D_apply_two,
    lensNormal_apply_zero, lensNormal_apply_one, lensNormal_apply_two]
  field_simp [hd]; ring

/-- `hingeBase3D f θ φ` is orthogonal to the hinge direction `hingeDir3D θ φ`. -/
theorem inner_hingeBase3D_hingeDir3D (f θ φ : ℝ) :
    inner ℝ (hingeBase3D f θ φ) (hingeDir3D θ φ) = 0 := by
  rw [inner_euclid3]
  simp only [hingeBase3D_apply_zero, hingeBase3D_apply_one, hingeBase3D_apply_two,
    hingeDir3D_apply_zero, hingeDir3D_apply_one, hingeDir3D_apply_two]
  ring

/-- When `sin² φ cos² θ + sin² θ ≠ 0`, `hingeBase3D f θ φ` lies on `PSLP ∩ FFP`. -/
theorem hingeBase3D_mem_hingeLine (f θ φ : ℝ)
    (hd : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    hingeBase3D f θ φ ∈ parallelSensorLensPlane nS0 ∩ frontFocalPlane f (lensNormal θ φ) :=
  ⟨by rw [mem_parallelSensorLensPlane_iff]; exact inner_hingeBase3D_nS0 f θ φ,
   by rw [mem_frontFocalPlane_iff, inner_hingeBase3D_lensNormal f θ φ hd, sub_self]⟩

/-- 3D f-number determined by points `U₁` and `U₂` on the two Scheimpflug lines `SP₁ ∩ LP` and
`SP₂ ∩ LP`: `(f / c) * |⟨U₁ - U₂, nS0⟩ / ⟨U₁ + U₂, nS0⟩|`. -/
def fNumber3D (f c : ℝ) (U₁ U₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (f / c) * |inner ℝ (U₁ - U₂) nS0 / inner ℝ (U₁ + U₂) nS0|

/-- Definitional unfolding of `fNumber3D`. -/
theorem fNumber3D_def (f c : ℝ) (U₁ U₂ : EuclideanSpace ℝ (Fin 3)) :
    fNumber3D f c U₁ U₂ = (f / c) * |inner ℝ (U₁ - U₂) nS0 / inner ℝ (U₁ + U₂) nS0| := rfl

/-- `fNumber3D` is symmetric in `U₁` and `U₂`. -/
theorem fNumber3D_comm (f c : ℝ) (U₁ U₂ : EuclideanSpace ℝ (Fin 3)) :
    fNumber3D f c U₁ U₂ = fNumber3D f c U₂ U₁ := by
  rw [fNumber3D_def, fNumber3D_def, show U₂ - U₁ = -(U₁ - U₂) from by abel,
    show U₂ + U₁ = U₁ + U₂ from add_comm _ _, inner_neg_left, neg_div, abs_neg]

end Hinge3D

/-! ### Azimuthal rotation around `nS0` and exact reduction to 2D tilt -/

section ZRotation

/-- Rotation matrix around the `z`-axis `(0, 0, 1)ᵀ` by angle `α`. -/
def zRotMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 0, 2 => 0
    | 1, 0 => Real.sin α | 1, 1 => Real.cos α  | 1, 2 => 0
    | 2, 0 => 0          | 2, 1 => 0           | 2, 2 => 1

/-- Definitional unfolding of `zRotMatrix`. -/
theorem zRotMatrix_def (α : ℝ) :
    zRotMatrix α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos α | 0, 1 => -Real.sin α | 0, 2 => 0
      | 1, 0 => Real.sin α | 1, 1 => Real.cos α  | 1, 2 => 0
      | 2, 0 => 0          | 2, 1 => 0           | 2, 2 => 1 := rfl

@[simp] theorem zRotMatrix_00 (α : ℝ) : zRotMatrix α 0 0 = Real.cos α := rfl
@[simp] theorem zRotMatrix_01 (α : ℝ) : zRotMatrix α 0 1 = -Real.sin α := rfl
@[simp] theorem zRotMatrix_02 (α : ℝ) : zRotMatrix α 0 2 = 0 := rfl
@[simp] theorem zRotMatrix_10 (α : ℝ) : zRotMatrix α 1 0 = Real.sin α := rfl
@[simp] theorem zRotMatrix_11 (α : ℝ) : zRotMatrix α 1 1 = Real.cos α := rfl
@[simp] theorem zRotMatrix_12 (α : ℝ) : zRotMatrix α 1 2 = 0 := rfl
@[simp] theorem zRotMatrix_20 (α : ℝ) : zRotMatrix α 2 0 = 0 := rfl
@[simp] theorem zRotMatrix_21 (α : ℝ) : zRotMatrix α 2 1 = 0 := rfl
@[simp] theorem zRotMatrix_22 (α : ℝ) : zRotMatrix α 2 2 = 1 := rfl

/-- Left orthogonality `R_z(α)ᵀ R_z(α) = I`. -/
theorem zRotMatrix_transpose_mul_self (α : ℝ) : (zRotMatrix α)ᵀ * zRotMatrix α = 1 := by
  have hα := Real.sin_sq_add_cos_sq α
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination hα
  · ring
  · ring
  · linear_combination hα

/-- Right orthogonality `R_z(α) R_z(α)ᵀ = I`. -/
theorem zRotMatrix_mul_transpose (α : ℝ) : zRotMatrix α * (zRotMatrix α)ᵀ = 1 := by
  have hα := Real.sin_sq_add_cos_sq α
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination hα
  · ring
  · ring
  · linear_combination hα

/-- Determinant of `zRotMatrix α` is `1`. -/
theorem zRotMatrix_det (α : ℝ) : (zRotMatrix α).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [zRotMatrix_00, zRotMatrix_01, zRotMatrix_02,
    zRotMatrix_10, zRotMatrix_11, zRotMatrix_12, zRotMatrix_20, zRotMatrix_21, zRotMatrix_22]
  linear_combination Real.sin_sq_add_cos_sq α

/-- `zRotMatrix α` belongs to `SO(3)`. -/
theorem zRotMatrix_mem_specialOrthogonalGroup (α : ℝ) :
    zRotMatrix α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨zRotMatrix_mul_transpose α, zRotMatrix_det α⟩

/-- Action of the `z`-axis rotation `zRotMatrix α` on `EuclideanSpace ℝ (Fin 3)`. -/
def zRotMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (zRotMatrix α *ᵥ v.ofLp)

/-- Definitional unfolding of `zRotMulVec`. -/
theorem zRotMulVec_def (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α v = WithLp.toLp 2 (zRotMatrix α *ᵥ v.ofLp) := rfl

/-- Action of the inverse `z`-axis rotation `(zRotMatrix α)ᵀ` on `EuclideanSpace ℝ (Fin 3)`. -/
def zRotInvMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((zRotMatrix α)ᵀ *ᵥ v.ofLp)

/-- Definitional unfolding of `zRotInvMulVec`. -/
theorem zRotInvMulVec_def (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α v = WithLp.toLp 2 ((zRotMatrix α)ᵀ *ᵥ v.ofLp) := rfl

@[simp] theorem zRotMulVec_apply_zero (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α v 0 = Real.cos α * v 0 - Real.sin α * v 1 := by
  simp [zRotMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
@[simp] theorem zRotMulVec_apply_one (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α v 1 = Real.sin α * v 0 + Real.cos α * v 1 := by
  simp [zRotMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem zRotMulVec_apply_two (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α v 2 = v 2 := by
  simp [zRotMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem zRotInvMulVec_apply_zero (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α v 0 = Real.cos α * v 0 + Real.sin α * v 1 := by
  simp [zRotInvMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem zRotInvMulVec_apply_one (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α v 1 = -Real.sin α * v 0 + Real.cos α * v 1 := by
  simp [zRotInvMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
@[simp] theorem zRotInvMulVec_apply_two (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α v 2 = v 2 := by
  simp [zRotInvMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `zRotInvMulVec α` equals `zRotMulVec (-α)`. -/
theorem zRotInvMulVec_eq_zRotMulVec_neg (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α v = zRotMulVec (-α) v := by
  ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]

@[simp] theorem zRotInvMulVec_zRotMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotInvMulVec α (zRotMulVec α v) = v := by
  rw [zRotInvMulVec_def, zRotMulVec_def]
  change WithLp.toLp 2 ((zRotMatrix α)ᵀ *ᵥ (zRotMatrix α *ᵥ v.ofLp)) = v
  rw [Matrix.mulVec_mulVec, zRotMatrix_transpose_mul_self, Matrix.one_mulVec]

@[simp] theorem zRotMulVec_zRotInvMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α (zRotInvMulVec α v) = v := by
  rw [zRotMulVec_def, zRotInvMulVec_def]
  change WithLp.toLp 2 (zRotMatrix α *ᵥ ((zRotMatrix α)ᵀ *ᵥ v.ofLp)) = v
  rw [Matrix.mulVec_mulVec, zRotMatrix_mul_transpose, Matrix.one_mulVec]

@[simp] theorem zRotMulVec_smul (α c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α (c • v) = c • zRotMulVec α v := by
  ext i; simp [zRotMulVec_def, Matrix.mulVec_smul]
@[simp] theorem zRotMulVec_add (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α (u + v) = zRotMulVec α u + zRotMulVec α v := by
  ext i; fin_cases i <;> simp <;> ring
@[simp] theorem zRotMulVec_sub (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α (u - v) = zRotMulVec α u - zRotMulVec α v := by
  ext i; fin_cases i <;> simp <;> ring

/-- `zRotMulVec α` preserves the Euclidean inner product. -/
theorem inner_zRotMulVec (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (zRotMulVec α u) (zRotMulVec α v) = inner ℝ u v := by
  have hα := Real.sin_sq_add_cos_sq α
  rw [inner_euclid3, inner_euclid3]
  simp only [zRotMulVec_apply_zero, zRotMulVec_apply_one, zRotMulVec_apply_two]
  linear_combination (u 0 * v 0 + u 1 * v 1) * hα

/-- `zRotInvMulVec α` preserves the Euclidean inner product. -/
theorem inner_zRotInvMulVec (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (zRotInvMulVec α u) (zRotInvMulVec α v) = inner ℝ u v := by
  rw [zRotInvMulVec_eq_zRotMulVec_neg, zRotInvMulVec_eq_zRotMulVec_neg, inner_zRotMulVec]

/-- `zRotMulVec α` preserves the Euclidean norm. -/
theorem norm_zRotMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖zRotMulVec α v‖ = ‖v‖ := by
  have hsq : ‖zRotMulVec α v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_zRotMulVec]
  nlinarith [norm_nonneg (zRotMulVec α v), norm_nonneg v]

/-- `zRotInvMulVec α` preserves the Euclidean norm. -/
theorem norm_zRotInvMulVec (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖zRotInvMulVec α v‖ = ‖v‖ := by
  rw [zRotInvMulVec_eq_zRotMulVec_neg, norm_zRotMulVec]

@[simp] theorem zRotMulVec_nS0 (α : ℝ) : zRotMulVec α nS0 = nS0 := by
  ext i; fin_cases i <;> simp
@[simp] theorem zRotInvMulVec_nS0 (α : ℝ) : zRotInvMulVec α nS0 = nS0 := by
  ext i; fin_cases i <;> simp

/-- `zRotMulVec α` is equivariant with respect to `cross3`. -/
theorem cross3_zRotMulVec (α : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    zRotMulVec α (cross3 u v) = cross3 (zRotMulVec α u) (zRotMulVec α v) := by
  have hα := Real.sin_sq_add_cos_sq α
  ext i; fin_cases i <;> simp
  · ring
  · ring
  · linear_combination -(u 0 * v 1 - u 1 * v 0) * hα

private def angleOfUnit (x y : ℝ) : ℝ :=
  if 0 ≤ x then Real.arcsin y else Real.pi - Real.arcsin y

private lemma sin_cos_angleOfUnit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    Real.sin (angleOfUnit x y) = y ∧ Real.cos (angleOfUnit x y) = x := by
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg (y + 1), sq_nonneg (y - 1)]
  have hcos : Real.cos (Real.arcsin y) = |x| := by
    rw [Real.cos_arcsin, show 1 - y ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hx : 0 ≤ x
  · simp only [angleOfUnit, hx, ↓reduceIte, Real.sin_arcsin hy.1 hy.2, hcos, abs_of_nonneg hx,
      and_self]
  · simp only [angleOfUnit, hx, ↓reduceIte, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_arcsin hy.1 hy.2, hcos, abs_of_neg (lt_of_not_ge hx), neg_neg, and_self]

/-- With zero swing (`φ = 0`), `hingeDir3D ψ 0` simplifies to `(-sin ψ, 0, 0)ᵀ`. -/
theorem hingeDir3D_zero_swing (ψ : ℝ) : hingeDir3D ψ 0 = vec3 (-Real.sin ψ) 0 0 := by
  ext i; fin_cases i <;> simp

/-- With zero swing (`φ = 0`), `hingeBase3D f ψ 0` simplifies to `(0, -f / sin ψ, 0)ᵀ`. -/
theorem hingeBase3D_zero_swing (f ψ : ℝ) : hingeBase3D f ψ 0 = vec3 0 (-f / Real.sin ψ) 0 := by
  ext i; fin_cases i <;> simp
  · by_cases hψ : Real.sin ψ = 0
    · simp [hψ]
    · field_simp [hψ]

/-- Exact azimuthal rotation reduction from 3D tilt-and-swing `(θ, φ)` to pure 2D tilt `ψ`:
whenever `sin² φ cos² θ + sin² θ ≠ 0`, there exist an azimuthal rotation angle `α` around `nS0`
and a pure tilt angle `ψ` such that `zRotMulVec α` maps `lensNormal θ φ`, `hingeBase3D f θ φ`,
and `hingeDir3D θ φ` onto their zero-swing counterparts at `(ψ, 0)`. -/
theorem exists_zRot_reduction (f θ φ : ℝ)
    (hd : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    ∃ α ψ : ℝ,
      Real.sin ψ =
        (if θ < 0 then (-1 : ℝ) else 1) *
          Real.sqrt (Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ∧
      Real.cos ψ = Real.cos φ * Real.cos θ ∧
      Real.sin α = Real.sin φ * Real.cos θ / Real.sin ψ ∧
      Real.cos α = Real.sin θ / Real.sin ψ ∧
      zRotMulVec α (lensNormal θ φ) = lensNormal ψ 0 ∧
      zRotInvMulVec α (lensNormal ψ 0) = lensNormal θ φ ∧
      zRotMulVec α (hingeBase3D f θ φ) = hingeBase3D f ψ 0 ∧
      zRotInvMulVec α (vec3 0 (-f / Real.sin ψ) 0) = hingeBase3D f θ φ ∧
      zRotMulVec α (hingeDir3D θ φ) = hingeDir3D ψ 0 ∧
      zRotInvMulVec α (vec3 1 0 0) = -(1 / Real.sin ψ) • hingeDir3D θ φ := by
  set d := Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2
  set s := Real.sqrt d
  set sgn : ℝ := if θ < 0 then -1 else 1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hd_pos : 0 < d := lt_of_le_of_ne (by positivity) hd.symm
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hd_pos
  have hs_sq : s ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
  have hunit_ψ : (Real.cos φ * Real.cos θ) ^ 2 + (sgn * s) ^ 2 = 1 := by
    have hφ := Real.sin_sq_add_cos_sq φ; have hθ := Real.sin_sq_add_cos_sq θ
    rw [mul_pow sgn s 2, hsgn_sq, one_mul, hs_sq]; dsimp only [d]
    linear_combination (Real.cos θ) ^ 2 * hφ + hθ
  set ψ := angleOfUnit (Real.cos φ * Real.cos θ) (sgn * s)
  have hψ := sin_cos_angleOfUnit hunit_ψ
  have hsinψ : Real.sin ψ = sgn * s := hψ.1
  have hcosψ : Real.cos ψ = Real.cos φ * Real.cos θ := hψ.2
  have hsinψ_ne : Real.sin ψ ≠ 0 := by
    rw [hsinψ]; exact mul_ne_zero (by dsimp only [sgn]; split_ifs <;> norm_num) (ne_of_gt hs_pos)
  have hsinψ_sq : Real.sin ψ ^ 2 = d := by rw [hsinψ, mul_pow, hsgn_sq, one_mul, hs_sq]
  have hunit_α : (Real.sin θ / Real.sin ψ) ^ 2 +
      (Real.sin φ * Real.cos θ / Real.sin ψ) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hsinψ_ne), hsinψ_sq]
    dsimp only [d]; ring
  set α := angleOfUnit (Real.sin θ / Real.sin ψ) (Real.sin φ * Real.cos θ / Real.sin ψ)
  have hα := sin_cos_angleOfUnit hunit_α
  have hsinα : Real.sin α = Real.sin φ * Real.cos θ / Real.sin ψ := hα.1
  have hcosα : Real.cos α = Real.sin θ / Real.sin ψ := hα.2
  have hlens : zRotMulVec α (lensNormal θ φ) = lensNormal ψ 0 := by
    ext i; fin_cases i <;> simp [hsinα, hcosα, hcosψ]
    · ring
    · field_simp [hsinψ_ne]; rw [hsinψ_sq]; dsimp only [d]; ring
  have hbase : zRotMulVec α (hingeBase3D f θ φ) = hingeBase3D f ψ 0 := by
    have hd' : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0 := hd
    ext i; fin_cases i <;> simp [hingeBase3D_zero_swing, hsinα, hcosα]
    · ring
    · field_simp [hd']; ring
  have hdir : zRotMulVec α (hingeDir3D θ φ) = hingeDir3D ψ 0 := by
    ext i; fin_cases i <;> simp [hingeDir3D_zero_swing, hsinα, hcosα]
    · field_simp [hsinψ_ne]; rw [hsinψ_sq]; dsimp only [d]; ring
    · ring
  refine ⟨α, ψ, hsinψ, hcosψ, hsinα, hcosα, hlens,
    by rw [← hlens, zRotInvMulVec_zRotMulVec], hbase,
    by rw [← hingeBase3D_zero_swing f ψ, ← hbase, zRotInvMulVec_zRotMulVec], hdir, ?_⟩
  have hdir_smul : zRotMulVec α (hingeDir3D θ φ) = (-Real.sin ψ) • vec3 1 0 0 := by
    rw [hdir, hingeDir3D_zero_swing]; ext i; fin_cases i <;> simp
  have hinv := congrArg (zRotInvMulVec α) hdir_smul
  rw [zRotInvMulVec_zRotMulVec, zRotInvMulVec_eq_zRotMulVec_neg, zRotMulVec_smul,
    ← zRotInvMulVec_eq_zRotMulVec_neg] at hinv
  simpa [smul_smul, hsinψ_ne] using congrArg (fun v ↦ -(1 / Real.sin ψ) • v) hinv.symm

end ZRotation

/-! ### Depth-ratio coordinate and f-number equivalence -/

section DepthRatio

/-- Depth-ratio coordinate `(⟨X, n_L⟩ - f) / X_3` of a 3D object point `X`. -/
def depthLambda (f : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) : ℝ := (inner ℝ X nL - f) / X 2

/-- Definitional unfolding of `depthLambda`. -/
theorem depthLambda_def (f : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) :
    depthLambda f nL X = (inner ℝ X nL - f) / X 2 := rfl

@[simp]
theorem depthLambda_zRotMulVec (f α : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) :
    depthLambda f (zRotMulVec α nL) (zRotMulVec α X) = depthLambda f nL X := by
  rw [depthLambda_def, depthLambda_def, inner_zRotMulVec, zRotMulVec_apply_two]

@[simp]
theorem depthLambda_zRotInvMulVec (f α : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) :
    depthLambda f (zRotInvMulVec α nL) (zRotInvMulVec α X) = depthLambda f nL X := by
  rw [depthLambda_def, depthLambda_def, inner_zRotInvMulVec, zRotInvMulVec_apply_two]

/-- The `nS0`-coordinate of the thin-lens conjugate image of `X` equals
`-f / depthLambda f nL X`. -/
theorem inner_thinLensConjugate_nS0 {f : ℝ} {nL X : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hX2 : X 2 ≠ 0) (hXf : inner ℝ X nL ≠ f) :
    inner ℝ (thinLensConjugate f nL X) nS0 = -f / depthLambda f nL X := by
  have h1 : f - inner ℝ X nL ≠ 0 := sub_ne_zero.mpr (Ne.symm hXf)
  have h2 : inner ℝ X nL - f ≠ 0 := sub_ne_zero.mpr hXf
  rw [thinLensConjugate_def, real_inner_smul_left, inner_nS0, depthLambda_def]
  field_simp [hf, hX2, h1, h2]; ring

private lemma normal_orth_hinge_decomp (nL n : EuclideanSpace ℝ (Fin 3))
    (hnV : inner ℝ n (cross3 nL nS0) = 0) :
    ‖cross3 nL nS0‖ ^ 2 • n =
      (inner ℝ n nS0 * ‖nL‖ ^ 2 - inner ℝ n nL * inner ℝ nL nS0) • nS0 +
      (inner ℝ n nL * ‖nS0‖ ^ 2 - inner ℝ n nS0 * inner ℝ nL nS0) • nL := by
  set V := cross3 nL nS0
  have h1 : cross3 V (cross3 n V) = ‖V‖ ^ 2 • n := by
    rw [cross3_cross3, real_inner_self_eq_norm_sq, show inner ℝ V n = 0 by
      rw [real_inner_comm]; exact hnV, zero_smul, sub_zero]
  have h2 : cross3 n V = inner ℝ n nS0 • nL - inner ℝ n nL • nS0 := cross3_cross3 n nL nS0
  have h3 : cross3 V nL = ‖nL‖ ^ 2 • nS0 - inner ℝ nL nS0 • nL := by
    rw [cross3_antisymm, cross3_cross3, real_inner_self_eq_norm_sq]; abel
  have h4 : cross3 V nS0 = inner ℝ nL nS0 • nS0 - ‖nS0‖ ^ 2 • nL := by
    rw [cross3_antisymm, cross3_cross3, real_inner_self_eq_norm_sq, real_inner_comm nL nS0]; abel
  rw [h2, sub_eq_add_neg, cross3_add_right, ← neg_smul, cross3_smul_right, cross3_smul_right,
    h3, h4] at h1
  rw [← h1]; ext i; fin_cases i <;> simp <;> ring

private lemma cross3_nL_nS0_ne_zero_of_hinge {f : ℝ} {nL W : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f) :
    cross3 nL nS0 ≠ 0 := by
  intro hV0
  have hnS0 : nS0 ≠ 0 := fun h0 ↦ by have h1 := norm_nS0; rw [h0, norm_zero] at h1; norm_num at h1
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hnS0 (by rw [cross3_antisymm, hV0, neg_zero])
  rw [hc, real_inner_smul_right, hWS, mul_zero] at hWL; exact hf hWL.symm

private lemma hinge_plane_coeffs {f : ℝ} {nL n W U X : EuclideanSpace ℝ (Fin 3)}
    (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f)
    (hnV : inner ℝ n (cross3 nL nS0) = 0) (hUL : inner ℝ U nL = 0)
    (hUn : inner ℝ U n = inner ℝ W n) :
    ∃ a b : ℝ,
      ‖cross3 nL nS0‖ ^ 2 • n = b • nS0 + a • nL ∧
      ‖cross3 nL nS0‖ ^ 2 * inner ℝ W n = a * f ∧
      ‖cross3 nL nS0‖ ^ 2 * inner ℝ U n = b * inner ℝ U nS0 ∧
      ‖cross3 nL nS0‖ ^ 2 * inner ℝ X n = b * X 2 + a * inner ℝ X nL ∧
      b * inner ℝ U nS0 = a * f := by
  have hdec := normal_orth_hinge_decomp nL n hnV
  have hW : ‖cross3 nL nS0‖ ^ 2 * inner ℝ W n =
      (inner ℝ n nL * ‖nS0‖ ^ 2 - inner ℝ n nS0 * inner ℝ nL nS0) * f := by
    rw [← real_inner_smul_right, hdec, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hWS, hWL]; ring
  have hU : ‖cross3 nL nS0‖ ^ 2 * inner ℝ U n =
      (inner ℝ n nS0 * ‖nL‖ ^ 2 - inner ℝ n nL * inner ℝ nL nS0) * inner ℝ U nS0 := by
    rw [← real_inner_smul_right, hdec, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hUL]; ring
  refine ⟨_, _, hdec, hW, hU, ?_, by rw [← hU, ← hW, hUn]⟩
  rw [← real_inner_smul_right, hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [inner_nS0]

/-- Exact sensor-plane height identity: for any plane `SFP` passing through the hinge line
`PSLP ∩ FFP` and touching `X`, and any point `U` on the Scheimpflug line `LP ∩ SFP`, the
signed distance `⟨U, nS0⟩` equals `-f / depthLambda f nL X`. -/
theorem inner_plane_line_nS0 {f : ℝ} {nL n W U X : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hn : n ≠ 0) (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f)
    (hnV : inner ℝ n (cross3 nL nS0) = 0) (hXn : inner ℝ X n = inner ℝ W n)
    (hUL : inner ℝ U nL = 0) (hUn : inner ℝ U n = inner ℝ W n)
    (hX2 : X 2 ≠ 0) (hXf : inner ℝ X nL ≠ f) :
    inner ℝ U nS0 = -f / depthLambda f nL X := by
  have hVne := cross3_nL_nS0_ne_zero_of_hinge hf hWS hWL
  have hV2 : ‖cross3 nL nS0‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨a, b, hdec, hW_eq, _, hX_eq, hU_rel⟩ := hinge_plane_coeffs hWS hWL hnV hUL hUn
  have hX_rel : b * X 2 = a * (f - inner ℝ X nL) := by
    have h1 := congrArg (‖cross3 nL nS0‖ ^ 2 * ·) hXn; rw [hX_eq, hW_eq] at h1; linarith
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hab; push Not at hab
    have h0 : ‖cross3 nL nS0‖ ^ 2 • n = 0 := by
      rw [hdec, hab.1, hab.2, zero_smul, zero_smul, add_zero]
    exact hn ((smul_eq_zero.mp h0).resolve_left hV2)
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have ha_ne := hab_ne.resolve_right (not_not.mpr hb0)
    rw [hb0, zero_mul] at hX_rel
    exact hXf (sub_eq_zero.mp ((mul_eq_zero.mp hX_rel.symm).resolve_left ha_ne)).symm
  have hlam_ne : depthLambda f nL X ≠ 0 := by
    rw [depthLambda_def]; exact div_ne_zero (sub_ne_zero.mpr hXf) hX2
  have hzero : b * (inner ℝ U nS0 * depthLambda f nL X + f) = 0 := by
    rw [depthLambda_def]; field_simp [hX2]
    linear_combination (inner ℝ X nL - f) * hU_rel + f * hX_rel
  have hprod : inner ℝ U nS0 * depthLambda f nL X = -f :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_left hb_ne)
  exact eq_div_of_mul_eq hlam_ne hprod

/-- Exact object-space signed plane distance formula in terms of `depthLambda` and the sensor
plane height `⟨U, nS0⟩`. -/
theorem inner_sub_plane_eq_depthLambda {f : ℝ} {nL n W U X : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f)
    (hnV : inner ℝ n (cross3 nL nS0) = 0) (hUL : inner ℝ U nL = 0)
    (hUn : inner ℝ U n = inner ℝ W n) (hUS : inner ℝ U nS0 ≠ 0) (hX2 : X 2 ≠ 0) :
    inner ℝ (X - W) n =
      (inner ℝ W n / f) * X 2 * (depthLambda f nL X - (-f / inner ℝ U nS0)) := by
  have hVne := cross3_nL_nS0_ne_zero_of_hinge hf hWS hWL
  have hV2 : ‖cross3 nL nS0‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨a, b, _, hW_eq, _, hX_eq, hU_rel⟩ := hinge_plane_coeffs hWS hWL hnV hUL hUn
  have hXW_eq : ‖cross3 nL nS0‖ ^ 2 * inner ℝ (X - W) n = b * X 2 + a * (inner ℝ X nL - f) := by
    rw [inner_sub_left, mul_sub, hX_eq, hW_eq]; ring
  have hzero : ‖cross3 nL nS0‖ ^ 2 * f * inner ℝ U nS0 * (inner ℝ (X - W) n -
      (inner ℝ W n / f) * X 2 * (depthLambda f nL X - (-f / inner ℝ U nS0))) = 0 := by
    rw [depthLambda_def]; field_simp [hf, hUS, hX2]
    linear_combination f * inner ℝ U nS0 * hXW_eq -
      (inner ℝ U nS0 * (inner ℝ X nL - f) + f * X 2) * hW_eq + f * X 2 * hU_rel
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (mul_ne_zero hV2 hf) hUS))

/-- Exact reduction of `fNumber3D` when the two Scheimpflug-line heights are `-f / lam₁` and
`-f / lam₂` with `0 < lam₁ + lam₂`. -/
theorem fNumber3D_eq_depthLambda {f c lam₁ lam₂ : ℝ} {U₁ U₂ : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (h₁ : inner ℝ U₁ nS0 = -f / lam₁) (h₂ : inner ℝ U₂ nS0 = -f / lam₂)
    (hlam₁ : lam₁ ≠ 0) (hlam₂ : lam₂ ≠ 0) (hsum : 0 < lam₁ + lam₂) :
    fNumber3D f c U₁ U₂ = (f / c) * |lam₁ - lam₂| / (lam₁ + lam₂) := by
  have hsum_ne : lam₁ + lam₂ ≠ 0 := ne_of_gt hsum
  have hdiff : inner ℝ (U₁ - U₂) nS0 = f * (lam₁ - lam₂) / (lam₁ * lam₂) := by
    rw [inner_sub_left, h₁, h₂]; field_simp [hlam₁, hlam₂]; ring
  have hadd : inner ℝ (U₁ + U₂) nS0 = -f * (lam₁ + lam₂) / (lam₁ * lam₂) := by
    rw [inner_add_left, h₁, h₂]; field_simp [hlam₁, hlam₂]; ring
  have hratio :
      inner ℝ (U₁ - U₂) nS0 / inner ℝ (U₁ + U₂) nS0 = -((lam₁ - lam₂) / (lam₁ + lam₂)) := by
    rw [hdiff, hadd]; field_simp [hf, hlam₁, hlam₂, hsum_ne]
  rw [fNumber3D_def, hratio, abs_neg, abs_div, abs_of_pos hsum]; ring

/-- Combined 3D f-number equivalence: for any two limiting planes passing through `HL` and
touching object points `X₁` and `X₂` with positive `depthLambda`, the 3D f-number equals
`(f / c) * |lam₁ - lam₂| / (lam₁ + lam₂)`. -/
theorem fNumber3D_eq_depthLambda_of_planes {f c : ℝ}
    {nL n₁ n₂ W U₁ U₂ X₁ X₂ : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f)
    (hn₁V : inner ℝ n₁ (cross3 nL nS0) = 0) (hn₂V : inner ℝ n₂ (cross3 nL nS0) = 0)
    (hX₁n : inner ℝ X₁ n₁ = inner ℝ W n₁) (hX₂n : inner ℝ X₂ n₂ = inner ℝ W n₂)
    (hU₁L : inner ℝ U₁ nL = 0) (hU₁n : inner ℝ U₁ n₁ = inner ℝ W n₁)
    (hU₂L : inner ℝ U₂ nL = 0) (hU₂n : inner ℝ U₂ n₂ = inner ℝ W n₂)
    (hX₁_2 : X₁ 2 ≠ 0) (hX₂_2 : X₂ 2 ≠ 0)
    (hlam₁ : 0 < depthLambda f nL X₁) (hlam₂ : 0 < depthLambda f nL X₂) :
    fNumber3D f c U₁ U₂ =
      (f / c) * |depthLambda f nL X₁ - depthLambda f nL X₂| /
        (depthLambda f nL X₁ + depthLambda f nL X₂) := by
  have hX₁f : inner ℝ X₁ nL ≠ f := fun heq ↦ by
    have h0 : depthLambda f nL X₁ = 0 := by rw [depthLambda_def, heq, sub_self, zero_div]
    linarith
  have hX₂f : inner ℝ X₂ nL ≠ f := fun heq ↦ by
    have h0 : depthLambda f nL X₂ = 0 := by rw [depthLambda_def, heq, sub_self, zero_div]
    linarith
  exact fNumber3D_eq_depthLambda hf
    (inner_plane_line_nS0 hf hn₁ hWS hWL hn₁V hX₁n hU₁L hU₁n hX₁_2 hX₁f)
    (inner_plane_line_nS0 hf hn₂ hWS hWL hn₂V hX₂n hU₂L hU₂n hX₂_2 hX₂f)
    (ne_of_gt hlam₁) (ne_of_gt hlam₂) (add_pos hlam₁ hlam₂)

end DepthRatio

/-! ### Section 3.4.2 — 3D profile function and two-point contact lemma -/

section Profile3D

/-- Minimum achievable 3D f-number `n(n_L)` enclosing the finite point set `X` for lens
optical-axis normal `n_L`. -/
def profileN3D {m : ℕ} (f c : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3))
    [Nonempty (Fin m)] (nL : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  (f / c) * (lamMax - lamMin) / (lamMax + lamMin)

/-- Definitional unfolding of `profileN3D`. -/
theorem profileN3D_def {m : ℕ} (f c : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3))
    [Nonempty (Fin m)] (nL : EuclideanSpace ℝ (Fin 3)) :
    profileN3D f c X nL =
      let lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
      let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
      (f / c) * (lamMax - lamMin) / (lamMax + lamMin) := rfl

/-- Minimum achievable 3D f-number `n(θ, φ)` as a function of front-standard tilt `θ` and
swing `φ`. -/
def profileN3DAngles {m : ℕ} (f c : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3))
    [Nonempty (Fin m)] (θ φ : ℝ) : ℝ :=
  profileN3D f c X (lensNormal θ φ)

/-- Definitional unfolding of `profileN3DAngles`. -/
theorem profileN3DAngles_def {m : ℕ} (f c : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3))
    [Nonempty (Fin m)] (θ φ : ℝ) :
    profileN3DAngles f c X θ φ = profileN3D f c X (lensNormal θ φ) := rfl

/-- `profileN3D` is invariant under simultaneous `z`-axis rotation of the vertices and `n_L`. -/
@[simp]
theorem profileN3D_zRotMulVec {m : ℕ} (f c α : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) [Nonempty (Fin m)] (nL : EuclideanSpace ℝ (Fin 3)) :
    profileN3D f c (fun i ↦ zRotMulVec α (X i)) (zRotMulVec α nL) = profileN3D f c X nL := by
  simp only [profileN3D_def]; simp_rw [depthLambda_zRotMulVec]

/-- For `(θ, φ)` with `sin² φ cos² θ + sin² θ ≠ 0`, `profileN3DAngles f c X θ φ` reduces to a
pure-tilt `profileN3DAngles` evaluation at `(ψ, 0)` on rotated vertices. -/
theorem profileN3DAngles_eq_tiltOnly {m : ℕ} (f c θ φ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) [Nonempty (Fin m)]
    (hd : Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 ≠ 0) :
    ∃ α ψ : ℝ,
      zRotMulVec α (lensNormal θ φ) = lensNormal ψ 0 ∧
      profileN3DAngles f c X θ φ =
        profileN3DAngles f c (fun i ↦ zRotMulVec α (X i)) ψ 0 := by
  obtain ⟨α, ψ, _, _, _, _, hlens, _⟩ := exists_zRot_reduction f θ φ hd
  exact ⟨α, ψ, hlens, by
    rw [profileN3DAngles_def, profileN3DAngles_def, ← hlens, profileN3D_zRotMulVec]⟩

/-- At zero tilt and zero swing `(θ, φ) = (0, 0)` with `0 < f` and `∀ i, 0 < (X i) 2`,
`profileN3DAngles f c X 0 0` agrees with `fNumberZero` from `DepthOfField`. -/
theorem profileN3DAngles_zero_zero_eq_fNumberZero {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hz : ∀ i : Fin m, 0 < (X i) 2) :
    profileN3DAngles f c X 0 0 =
      fNumberZero f c
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (X i) 2))
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (X i) 2)) := by
  set z₁ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (X i) 2)
  set z₂ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (X i) 2)
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ (X i) 2)
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ (X i) 2)
  have hz₁_pos : 0 < z₁ := by dsimp [z₁]; rw [hi₁]; exact hz i₁
  have hz₂_pos : 0 < z₂ := by dsimp [z₂]; rw [hi₂]; exact hz i₂
  have hz_le : z₂ ≤ z₁ := by
    dsimp [z₂, z₁]; rw [hi₂]
    exact Finset.le_sup' (fun i ↦ (X i) 2) (Finset.mem_univ i₂)
  have hlam : ∀ i : Fin m, depthLambda f (lensNormal 0 0) (X i) = 1 - f / (X i) 2 := fun i ↦ by
    rw [depthLambda_def, lensNormal_zero_zero, ← nS0_def, inner_nS0]
    field_simp [ne_of_gt (hz i)]
  have hmax : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ depthLambda f (lensNormal 0 0) (X i)) = 1 - f / z₁ := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [hlam i]
      have hle : f / z₁ ≤ f / (X i) 2 := div_le_div_of_nonneg_left (le_of_lt hf) (hz i)
        (Finset.le_sup' (fun j ↦ (X j) 2) (Finset.mem_univ i))
      linarith
    · have h := Finset.le_sup' (fun i ↦ depthLambda f (lensNormal 0 0) (X i)) (Finset.mem_univ i₁)
      rw [hlam i₁, ← hi₁] at h; exact h
  have hmin : Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ depthLambda f (lensNormal 0 0) (X i)) = 1 - f / z₂ := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · have h := Finset.inf'_le (fun i ↦ depthLambda f (lensNormal 0 0) (X i)) (Finset.mem_univ i₂)
      rw [hlam i₂, ← hi₂] at h; exact h
    · rw [hlam i]
      have hle : f / (X i) 2 ≤ f / z₂ := div_le_div_of_nonneg_left (le_of_lt hf) hz₂_pos
        (Finset.inf'_le (fun j ↦ (X j) 2) (Finset.mem_univ i))
      linarith
  rw [profileN3DAngles_def, profileN3D_def]
  dsimp only
  rw [hmax, hmin, fNumberZero_def,
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hz₂_pos hz_le))]
  field_simp [ne_of_gt hf, ne_of_gt hz₁_pos, ne_of_gt hz₂_pos]; ring

/-- When all points lie in front of `FFP` and `PSLP` with `0 < f` and `0 < c`,
`0 ≤ profileN3D f c X nL < f / c`. -/
theorem profileN3D_nonneg_and_lt {m : ℕ} {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)] {nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hX2 : ∀ i, 0 < (X i) 2) (hXf : ∀ i, f < inner ℝ (X i) nL) :
    0 ≤ profileN3D f c X nL ∧ profileN3D f c X nL < f / c := by
  set lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  set lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  change lamMin = depthLambda f nL (X iMin) at hiMin
  have hlamMin_pos : 0 < lamMin := by
    rw [hiMin, depthLambda_def]; exact div_pos (sub_pos.mpr (hXf iMin)) (hX2 iMin)
  have hle : lamMin ≤ lamMax :=
    hiMin ▸ Finset.le_sup' (fun i ↦ depthLambda f nL (X i)) (Finset.mem_univ iMin)
  have hsum_pos : 0 < lamMax + lamMin := by linarith
  have hfc_pos : 0 < f / c := div_pos hf hc
  rw [profileN3D_def]
  exact ⟨div_nonneg (mul_nonneg (le_of_lt hfc_pos) (sub_nonneg.mpr hle)) (le_of_lt hsum_pos),
    by rw [mul_div_assoc, mul_lt_iff_lt_one_right hfc_pos, div_lt_one hsum_pos]; linarith⟩

private lemma inner_U_nS0_ne_zero {f : ℝ} {nL n W U : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hWS : inner ℝ W nS0 = 0) (hWL : inner ℝ W nL = f)
    (hnV : inner ℝ n (cross3 nL nS0) = 0) (hUL : inner ℝ U nL = 0)
    (hUn : inner ℝ U n = inner ℝ W n) (hWn : 0 < inner ℝ W n) : inner ℝ U nS0 ≠ 0 := by
  intro h0
  have hVne := cross3_nL_nS0_ne_zero_of_hinge hf hWS hWL
  have hV2 : ‖cross3 nL nS0‖ ^ 2 ≠ 0 := by positivity
  obtain ⟨_, _, _, _, hU_eq, _, _⟩ := hinge_plane_coeffs (X := W) hWS hWL hnV hUL hUn
  rw [h0, mul_zero, mul_eq_zero] at hU_eq
  linarith [hU_eq.resolve_left hV2]

/-- Two-point contact lemma in 3D: for any admissible limiting planes `SFP₁` and `SFP₂`
passing through the hinge line `HL` and enclosing all vertices `X i`, the 3D profile
`profileN3DAngles f c X θ φ` is bounded above by `fNumber3D f c U₁ U₂`, with equality if and
only if both `SFP₁` and `SFP₂` touch at least one vertex. -/
theorem profileN3DAngles_le_fNumber3D {m : ℕ} {f c θ φ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    {W n₁ n₂ U₁ U₂ : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hX2 : ∀ i, 0 < (X i) 2)
    (hXf : ∀ i, f < inner ℝ (X i) (lensNormal θ φ))
    (hW : W ∈ parallelSensorLensPlane nS0 ∩ frontFocalPlane f (lensNormal θ φ))
    (hn₁V : inner ℝ n₁ (hingeDir3D θ φ) = 0) (hn₂V : inner ℝ n₂ (hingeDir3D θ φ) = 0)
    (hU₁ : U₁ ∈ lensPlane (lensNormal θ φ) ∩ sharpFocusPlane W n₁)
    (hU₂ : U₂ ∈ lensPlane (lensNormal θ φ) ∩ sharpFocusPlane W n₂)
    (hW1 : 0 < inner ℝ W n₁) (hW2 : 0 < inner ℝ W n₂)
    (hX1 : ∀ i, 0 ≤ inner ℝ (X i - W) n₁) (hX2_le : ∀ i, inner ℝ (X i - W) n₂ ≤ 0)
    (hsum : inner ℝ (U₁ + U₂) nS0 ≠ 0) :
    profileN3DAngles f c X θ φ ≤ fNumber3D f c U₁ U₂ ∧
      (profileN3DAngles f c X θ φ = fNumber3D f c U₁ U₂ ↔
        (∃ i, X i ∈ sharpFocusPlane W n₁) ∧ (∃ j, X j ∈ sharpFocusPlane W n₂)) := by
  set nL := lensNormal θ φ
  rcases hW with ⟨hWS, hWF⟩; rcases hU₁ with ⟨hU₁L, hU₁SFP⟩; rcases hU₂ with ⟨hU₂L, hU₂SFP⟩
  rw [mem_parallelSensorLensPlane_iff] at hWS; rw [mem_frontFocalPlane_iff, sub_eq_zero] at hWF
  rw [mem_lensPlane_iff] at hU₁L hU₂L
  rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] at hU₁SFP hU₂SFP
  rw [hingeDir3D_eq_cross3] at hn₁V hn₂V
  have hf_ne := ne_of_gt hf
  have ht₁_ne := inner_U_nS0_ne_zero hf_ne hWS hWF hn₁V hU₁L hU₁SFP hW1
  have ht₂_ne := inner_U_nS0_ne_zero hf_ne hWS hWF hn₂V hU₂L hU₂SFP hW2
  set t₁ := inner ℝ U₁ nS0; set t₂ := inner ℝ U₂ nS0
  set lam₁ := -f / t₁; set lam₂ := -f / t₂
  have hplane₁ : ∀ i, inner ℝ (X i - W) n₁ =
      (inner ℝ W n₁ / f) * (X i) 2 * (depthLambda f nL (X i) - lam₁) := fun i ↦
    inner_sub_plane_eq_depthLambda hf_ne hWS hWF hn₁V hU₁L hU₁SFP ht₁_ne (ne_of_gt (hX2 i))
  have hplane₂ : ∀ i, inner ℝ (X i - W) n₂ =
      (inner ℝ W n₂ / f) * (X i) 2 * (depthLambda f nL (X i) - lam₂) := fun i ↦
    inner_sub_plane_eq_depthLambda hf_ne hWS hWF hn₂V hU₂L hU₂SFP ht₂_ne (ne_of_gt (hX2 i))
  have hlam₁_le : ∀ i, lam₁ ≤ depthLambda f nL (X i) := fun i ↦ by
    linarith [nonneg_of_mul_nonneg_right (hplane₁ i ▸ hX1 i) (mul_pos (div_pos hW1 hf) (hX2 i))]
  have hle_lam₂ : ∀ i, depthLambda f nL (X i) ≤ lam₂ := fun i ↦ by
    linarith [nonpos_of_mul_nonpos_right (hplane₂ i ▸ hX2_le i) (mul_pos (div_pos hW2 hf) (hX2 i))]
  have hpos_pt : ∀ i, 0 < depthLambda f nL (X i) := fun i ↦ by
    rw [depthLambda_def]; exact div_pos (sub_pos.mpr (hXf i)) (hX2 i)
  have hlam₂_pos : 0 < lam₂ := lt_of_lt_of_le (hpos_pt (Classical.arbitrary (Fin m))) (hle_lam₂ _)
  have ht₂_neg : t₂ < 0 := by
    by_contra ht2_ge; push Not at ht2_ge
    linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hf) (lt_of_le_of_ne ht2_ge (Ne.symm ht₂_ne))]
  set lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  set lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  change lamMin = depthLambda f nL (X iMin) at hiMin
  change lamMax = depthLambda f nL (X iMax) at hiMax
  have hlamMin_pos : 0 < lamMin := by rw [hiMin]; exact hpos_pt iMin
  have hlam₁_le_Min : lam₁ ≤ lamMin := by rw [hiMin]; exact hlam₁_le iMin
  have hMax_le_lam₂ : lamMax ≤ lam₂ := by rw [hiMax]; exact hle_lam₂ iMax
  have hMin_le_Max : lamMin ≤ lamMax :=
    hiMin ▸ Finset.le_sup' (fun i ↦ depthLambda f nL (X i)) (Finset.mem_univ iMin)
  have hbound := profileN3D_nonneg_and_lt hf hc hX2 hXf
  have hfc_pos : 0 < f / c := div_pos hf hc
  have hN_eq : profileN3DAngles f c X θ φ = (f / c) * (lamMax - lamMin) / (lamMax + lamMin) :=
    rfl
  by_cases ht₁_neg : t₁ < 0
  · have hlam₁_pos : 0 < lam₁ := div_pos_of_neg_of_neg (neg_lt_zero.mpr hf) ht₁_neg
    have hsum_lam : 0 < lam₁ + lam₂ := add_pos hlam₁_pos hlam₂_pos
    have hf3d : fNumber3D f c U₁ U₂ = (f / c) * (lam₂ - lam₁) / (lam₁ + lam₂) := by
      rw [fNumber3D_eq_depthLambda hf_ne (by change t₁ = -f / (-f / t₁); field_simp [hf_ne, ht₁_ne])
        (by change t₂ = -f / (-f / t₂); field_simp [hf_ne, ht₂_ne])
        (ne_of_gt hlam₁_pos) (ne_of_gt hlam₂_pos) hsum_lam, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    have hdiff_mul : ((lam₂ - lam₁) / (lam₁ + lam₂) - (lamMax - lamMin) / (lamMax + lamMin)) *
        ((lam₁ + lam₂) * (lamMax + lamMin)) = 2 * (lamMin * lam₂ - lam₁ * lamMax) := by
      field_simp [ne_of_gt hsum_lam, show lamMax + lamMin ≠ 0 by linarith]; ring
    have hpos_den : 0 < (lam₁ + lam₂) * (lamMax + lamMin) := mul_pos hsum_lam (by linarith)
    have hnonneg_num : 0 ≤ lamMin * lam₂ - lam₁ * lamMax := by nlinarith
    have hle_ratio : (lamMax - lamMin) / (lamMax + lamMin) ≤ (lam₂ - lam₁) / (lam₁ + lam₂) := by
      linarith [nonneg_of_mul_nonneg_left (show 0 ≤ ((lam₂ - lam₁) / (lam₁ + lam₂) -
        (lamMax - lamMin) / (lamMax + lamMin)) * ((lam₁ + lam₂) * (lamMax + lamMin)) by
        rw [hdiff_mul]; linarith) hpos_den]
    refine ⟨?_, ⟨fun heq ↦ ?_, ?_⟩⟩
    · rw [hN_eq, hf3d, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hle_ratio (le_of_lt hfc_pos)
    · rw [hN_eq, hf3d, mul_div_assoc, mul_div_assoc] at heq
      have hzero : lamMin * lam₂ - lam₁ * lamMax = 0 := by
        rw [mul_left_cancel₀ (ne_of_gt hfc_pos) heq, sub_self, zero_mul] at hdiff_mul; linarith
      have hlam₁_eq : lam₁ = lamMin := by
        by_contra hne; have hlt := lt_of_le_of_ne hlam₁_le_Min hne; nlinarith
      have hlam₂_eq : lam₂ = lamMax := by
        by_contra hne; have hlt := lt_of_le_of_ne hMax_le_lam₂ (Ne.symm hne); nlinarith
      exact ⟨⟨iMin, by rw [mem_sharpFocusPlane_iff, hplane₁ iMin, ← hiMin, hlam₁_eq, sub_self,
          mul_zero]⟩,
        ⟨iMax, by rw [mem_sharpFocusPlane_iff, hplane₂ iMax, ← hiMax, hlam₂_eq, sub_self,
          mul_zero]⟩⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      rw [mem_sharpFocusPlane_iff, hplane₁ i] at hi; rw [mem_sharpFocusPlane_iff, hplane₂ j] at hj
      have hi_lam : depthLambda f nL (X i) = lam₁ := sub_eq_zero.mp
        ((mul_eq_zero.mp hi).resolve_left (ne_of_gt (mul_pos (div_pos hW1 hf) (hX2 i))))
      have hj_lam : depthLambda f nL (X j) = lam₂ := sub_eq_zero.mp
        ((mul_eq_zero.mp hj).resolve_left (ne_of_gt (mul_pos (div_pos hW2 hf) (hX2 j))))
      have hlam₁_eq : lam₁ = lamMin := le_antisymm hlam₁_le_Min
        (hi_lam ▸ Finset.inf'_le (fun k ↦ depthLambda f nL (X k)) (Finset.mem_univ i))
      have hlam₂_eq : lam₂ = lamMax := le_antisymm
        (hj_lam ▸ Finset.le_sup' (fun k ↦ depthLambda f nL (X k)) (Finset.mem_univ j)) hMax_le_lam₂
      rw [hN_eq, hf3d, hlam₁_eq, hlam₂_eq, add_comm lamMin lamMax]
  · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne (not_lt.mp ht₁_neg) (Ne.symm ht₁_ne)
    have hgt_one : 1 < |(t₁ - t₂) / (t₁ + t₂)| := by
      have hsum_ne : t₁ + t₂ ≠ 0 := by dsimp only [t₁, t₂]; rw [← inner_add_left]; exact hsum
      rw [abs_div, one_lt_div (abs_pos.mpr hsum_ne)]
      exact sq_lt_sq.mp (by have hneg := mul_neg_of_pos_of_neg ht₁_pos ht₂_neg; linarith)
    have hstrict : profileN3DAngles f c X θ φ < fNumber3D f c U₁ U₂ := by
      rw [profileN3DAngles_def, fNumber3D_def, inner_sub_left, inner_add_left]
      exact lt_trans hbound.2 (lt_mul_of_one_lt_right hfc_pos hgt_one)
    refine ⟨le_of_lt hstrict, ⟨fun heq ↦ absurd heq (ne_of_lt hstrict), ?_⟩⟩
    rintro ⟨⟨i, hi⟩, _⟩
    rw [mem_sharpFocusPlane_iff, hplane₁ i] at hi
    have hi_lam : depthLambda f nL (X i) = lam₁ := sub_eq_zero.mp
      ((mul_eq_zero.mp hi).resolve_left (ne_of_gt (mul_pos (div_pos hW1 hf) (hX2 i))))
    have hlam₁_neg : lam₁ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hf) ht₁_pos
    linarith [hpos_pt i]

private lemma inner_sub_smul_nS0_rel (f θ φ lam : ℝ)
    (W X : EuclideanSpace ℝ (Fin 3)) (hWS : inner ℝ W nS0 = 0)
    (hWL : inner ℝ W (lensNormal θ φ) = f) (hX2 : X 2 ≠ 0) :
    inner ℝ (lensNormal θ φ - lam • nS0) (hingeDir3D θ φ) = 0 ∧
      inner ℝ W (lensNormal θ φ - lam • nS0) = f ∧
      inner ℝ (X - W) (lensNormal θ φ - lam • nS0) =
        X 2 * (depthLambda f (lensNormal θ φ) X - lam) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hingeDir3D_eq_cross3, inner_sub_left, real_inner_smul_left, inner_cross3_left,
      inner_cross3_right, mul_zero, sub_self]
  · rw [inner_sub_right, real_inner_smul_right, hWL, hWS, mul_zero, sub_zero]
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, hWL, hWS,
      inner_nS0, depthLambda_def]
    field_simp [hX2]; ring

/-- Realizability of `profileN3DAngles`: whenever `hingeDir3D θ φ ≠ 0` and all vertices satisfy
`0 < (X i) 2` and `f < ⟨X i, n_L⟩`, there exist admissible planes `SFP₁`, `SFP₂` through `HL`
enclosing `X` whose `fNumber3D` attains `profileN3DAngles f c X θ φ`. -/
theorem exists_fNumber3D_eq_profileN3DAngles {m : ℕ} {f c θ φ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} [Nonempty (Fin m)]
    (hf : 0 < f) (hX2 : ∀ i, 0 < (X i) 2) (hXf : ∀ i, f < inner ℝ (X i) (lensNormal θ φ))
    (hdir : hingeDir3D θ φ ≠ 0) :
    ∃ W n₁ n₂ U₁ U₂ : EuclideanSpace ℝ (Fin 3),
      W ∈ parallelSensorLensPlane nS0 ∩ frontFocalPlane f (lensNormal θ φ) ∧
      n₁ ≠ 0 ∧ n₂ ≠ 0 ∧
      inner ℝ n₁ (hingeDir3D θ φ) = 0 ∧ inner ℝ n₂ (hingeDir3D θ φ) = 0 ∧
      U₁ ∈ lensPlane (lensNormal θ φ) ∩ sharpFocusPlane W n₁ ∧
      U₂ ∈ lensPlane (lensNormal θ φ) ∩ sharpFocusPlane W n₂ ∧
      0 < inner ℝ W n₁ ∧ 0 < inner ℝ W n₂ ∧
      (∀ i, 0 ≤ inner ℝ (X i - W) n₁) ∧ (∀ i, inner ℝ (X i - W) n₂ ≤ 0) ∧
      inner ℝ (U₁ + U₂) nS0 ≠ 0 ∧
      fNumber3D f c U₁ U₂ = profileN3DAngles f c X θ φ := by
  have hd := (hingeDir3D_ne_zero_iff θ φ).mp hdir
  set nL := lensNormal θ φ; set W := hingeBase3D f θ φ
  set lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  set lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  obtain ⟨iMin, _, hiMin⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ depthLambda f nL (X i))
  change lamMin = depthLambda f nL (X iMin) at hiMin
  change lamMax = depthLambda f nL (X iMax) at hiMax
  have hpos : ∀ i, 0 < depthLambda f nL (X i) := fun i ↦ by
    rw [depthLambda_def]; exact div_pos (sub_pos.mpr (hXf i)) (hX2 i)
  have hlamMin_pos : 0 < lamMin := hiMin ▸ hpos iMin
  have hlamMax_pos : 0 < lamMax := hiMax ▸ hpos iMax
  set n₁ := nL - lamMin • nS0; set n₂ := nL - lamMax • nS0
  have hWS := inner_hingeBase3D_nS0 f θ φ
  have hWL := inner_hingeBase3D_lensNormal f θ φ hd
  have hrelMin := inner_sub_smul_nS0_rel f θ φ lamMin W (X iMin) hWS hWL (ne_of_gt (hX2 iMin))
  have hrelMax := inner_sub_smul_nS0_rel f θ φ lamMax W (X iMax) hWS hWL (ne_of_gt (hX2 iMax))
  have hn₁ : n₁ ≠ 0 := fun h0 ↦ by
    have hz : inner ℝ W n₁ = 0 := by rw [h0, inner_zero_right]
    linarith [hrelMin.2.1]
  have hn₂ : n₂ ≠ 0 := fun h0 ↦ by
    have hz : inner ℝ W n₂ = 0 := by rw [h0, inner_zero_right]
    linarith [hrelMax.2.1]
  have hcrossV : cross3 nL nS0 ≠ 0 := hingeDir3D_eq_cross3 θ φ ▸ hdir
  have hcross₁ : cross3 nL n₁ ≠ 0 := by
    have hce : cross3 nL n₁ = (-lamMin) • cross3 nL nS0 := by
      dsimp only [n₁]
      rw [sub_eq_add_neg, cross3_add_right, cross3_self, zero_add, ← neg_smul, cross3_smul_right]
    exact hce ▸ smul_ne_zero (neg_ne_zero.mpr (ne_of_gt hlamMin_pos)) hcrossV
  have hcross₂ : cross3 nL n₂ ≠ 0 := by
    have hce : cross3 nL n₂ = (-lamMax) • cross3 nL nS0 := by
      dsimp only [n₂]
      rw [sub_eq_add_neg, cross3_add_right, cross3_self, zero_add, ← neg_smul, cross3_smul_right]
    exact hce ▸ smul_ne_zero (neg_ne_zero.mpr (ne_of_gt hlamMax_pos)) hcrossV
  set U₁ := scheimpflugBase nL n₁ W; set U₂ := scheimpflugBase nL n₂ W
  have hU₁_mem := algo1_step3 (Y := W) (W := W)
    (by rw [mem_sharpFocusPlane_iff, sub_self, inner_zero_left]) hcross₁
  have hU₂_mem := algo1_step3 (Y := W) (W := W)
    (by rw [mem_sharpFocusPlane_iff, sub_self, inner_zero_left]) hcross₂
  have hX₁n : inner ℝ (X iMin) n₁ = inner ℝ W n₁ := by
    have h := hrelMin.2.2; rw [← hiMin, sub_self, mul_zero, inner_sub_left, sub_eq_zero] at h
    exact h
  have hX₂n : inner ℝ (X iMax) n₂ = inner ℝ W n₂ := by
    have h := hrelMax.2.2; rw [← hiMax, sub_self, mul_zero, inner_sub_left, sub_eq_zero] at h
    exact h
  have hU₁L := mem_lensPlane_iff.mp hU₁_mem.1; have hU₂L := mem_lensPlane_iff.mp hU₂_mem.1
  have hU₁n : inner ℝ U₁ n₁ = inner ℝ W n₁ := by
    simpa [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] using hU₁_mem.2
  have hU₂n : inner ℝ U₂ n₂ = inner ℝ W n₂ := by
    simpa [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] using hU₂_mem.2
  have hU₁_S := hiMin ▸ inner_plane_line_nS0 (ne_of_gt hf) hn₁ hWS hWL
    (hingeDir3D_eq_cross3 θ φ ▸ hrelMin.1) hX₁n hU₁L hU₁n (ne_of_gt (hX2 iMin))
    (ne_of_gt (hXf iMin))
  have hU₂_S := hiMax ▸ inner_plane_line_nS0 (ne_of_gt hf) hn₂ hWS hWL
    (hingeDir3D_eq_cross3 θ φ ▸ hrelMax.1) hX₂n hU₂L hU₂n (ne_of_gt (hX2 iMax))
    (ne_of_gt (hXf iMax))
  have hsum_ne : inner ℝ (U₁ + U₂) nS0 ≠ 0 := by
    rw [inner_add_left, hU₁_S, hU₂_S]
    linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hf) hlamMin_pos,
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hf) hlamMax_pos]
  refine ⟨W, n₁, n₂, U₁, U₂, hingeBase3D_mem_hingeLine f θ φ hd, hn₁, hn₂, hrelMin.1, hrelMax.1,
    hU₁_mem, hU₂_mem, by linarith [hrelMin.2.1], by linarith [hrelMax.2.1],
    fun i ↦ by
      rw [(inner_sub_smul_nS0_rel f θ φ lamMin W (X i) hWS hWL (ne_of_gt (hX2 i))).2.2]
      exact mul_nonneg (le_of_lt (hX2 i))
        (sub_nonneg.mpr (Finset.inf'_le (fun k ↦ depthLambda f nL (X k)) (Finset.mem_univ i))),
    fun i ↦ by
      rw [(inner_sub_smul_nS0_rel f θ φ lamMax W (X i) hWS hWL (ne_of_gt (hX2 i))).2.2]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hX2 i))
        (sub_nonpos.mpr (Finset.le_sup' (fun k ↦ depthLambda f nL (X k)) (Finset.mem_univ i))),
    hsum_ne, ?_⟩
  have hfn := fNumber3D_eq_depthLambda_of_planes (c := c) (ne_of_gt hf) hn₁ hn₂ hWS hWL
    (hingeDir3D_eq_cross3 θ φ ▸ hrelMin.1) (hingeDir3D_eq_cross3 θ φ ▸ hrelMax.1) hX₁n hX₂n
    hU₁L hU₁n hU₂L hU₂n (ne_of_gt (hX2 iMin)) (ne_of_gt (hX2 iMax)) (hpos iMin) (hpos iMax)
  have hMin_le_Max : lamMin ≤ lamMax :=
    hiMin ▸ Finset.le_sup' (fun k ↦ depthLambda f nL (X k)) (Finset.mem_univ iMin)
  rw [hfn, ← hiMin, ← hiMax, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hMin_le_Max),
    add_comm lamMin lamMax, profileN3DAngles_def, profileN3D_def]

end Profile3D

/-- Connection of `fNumber3D` with Section 3.2's direction-independent focal-distance ratio
`dof_ratio_direction_independent`: along any directrix `d` not orthogonal to `nS0`,
`fNumber3D f c U₁ U₂ = (f / c) * |(t₁ - t₂) / (t₁ + t₂)|`. -/
theorem fNumber3D_eq_directrix_ratio {f c t₁ t₂ : ℝ} {d U₁ U₂ : EuclideanSpace ℝ (Fin 3)}
    (hd : inner ℝ d nS0 ≠ 0) (ht₁ : t₁ • d ∈ sensorPlane U₁ nS0)
    (ht₂ : t₂ • d ∈ sensorPlane U₂ nS0) (ht12 : t₁ + t₂ ≠ 0) :
    fNumber3D f c U₁ U₂ = (f / c) * |(t₁ - t₂) / (t₁ + t₂)| := by
  rw [fNumber3D_def, (dof_ratio_direction_independent hd ht₁ ht₂ ht12).2]

/-- Witness showing the literal formula `sign θ * √(sin² φ cos² θ + sin² θ)` in Remark 8
(line 676) vanishes when `θ = 0` and `φ ≠ 0` (`φ = 1 / 10`), even though the 3D hinge line
is nondegenerate (`hingeDir3D 0 (1 / 10) ≠ 0`). -/
theorem paperRemRot_vanishes_at_theta_zero :
    let θ : ℝ := 0
    let φ : ℝ := 1 / 10
    hingeDir3D θ φ ≠ 0 ∧
      Real.sign θ * Real.sqrt (Real.sin φ ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) = 0 := by
  intro θ φ
  refine ⟨?_, ?_⟩
  · rw [hingeDir3D_ne_zero_iff]
    dsimp [θ, φ]
    rw [Real.cos_zero, Real.sin_zero, one_pow, mul_one, zero_pow two_ne_zero, add_zero]
    have hsin : Real.sin (1 / 10 : ℝ) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi]))
    exact pow_ne_zero 2 hsin
  · simp [θ]

end Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

end

