module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Tactic.Positivity

/-!
# View Camera Geometry, Thin-Lens Optics, and Algorithm 1

Euclidean 3D vector and cross-product calculus, alt-azimuth rotation matrices in $SO(3)$,
thin-lens Gaussian optics and 3D object-point reconstruction, and the algebraic Scheimpflug
and Hinge rules culminating in Algorithm 1 for placing a sharp focus plane by front-standard
tilt/swing angles and rear-standard translation.

## Main declarations (in `Papers.arxiv_1102_0048.ViewCamera`)

* 3D vector and cross-product API on `EuclideanSpace ℝ (Fin 3)`:
  `vec3`, `cross3`, `norm_cross3_sq_add_inner_sq`, `cross3_cross3`,
  `triple_prod_expand_unit`, `exists_smul_eq_of_cross3_eq_zero`.
* Alt-azimuth mount rotations (Section 2.1):
  `lensNormal`, `altAzimuthMatrix`, `altAzimuthMatrix_mem_specialOrthogonalGroup`,
  `altAzimuthMulVec`, `altAzimuthInvMulVec`, and the source sign-discrepancy witness
  `paperAltAzimuthMatrix`.
* Thin-lens optics and 3D coordinate reconstruction (Section 2.2):
  `localCoords`, `globalCoords`, `thinLensImage`, `thinLensObject`,
  `thinLens_gaussian_eq`, `sensorPointGlobal`, `reconstructObjectPoint`,
  `reconstructObjectPoint_eq_of_focused`, `thinLensConjugate`.
* Scheimpflug rule, Hinge rule, minimum-norm two-plane solver, and Algorithm 1 (Section 3.1):
  `sensorPlane`, `parallelSensorLensPlane`, `lensPlane`, `frontFocalPlane`,
  `sharpFocusPlane`, `conjugateFocusPlane`, `scheimpflug_rule`, `hinge_rule`,
  `scheimpflug_hinge_parallel`, `minNormTwoPlaneSol`, `twoPlaneInter_eq_param`,
  `algo1_step1`, `algo1_step2_param`, `algo1_step2_quadratic`, `algo1_step2_exists_unit`,
  `tiltAngleFromNormal`, `swingAngleFromNormal`, `lensNormal_tilt_swing_eq`,
  `algo1_step3`, `algo1_step4`, `algo1_soundness`.

## Source correspondence

* Section 2.1 (`egpaper_for_review.tex`, lines 101–114): alt-azimuth rotation matrix
  `altAzimuthMatrix` and lens optical-axis normal `lensNormal`.
* Section 2.2, Eqs. (1)–(2) (lines 134–163): thin-lens Gaussian equation `thinLens_gaussian_eq`,
  conjugate maps `thinLensImage` / `thinLensObject`, and 3D point acquisition
  `reconstructObjectPoint_eq_of_focused`.
* Section 3.1, Algorithm 1, Eqs. (3)–(4) (lines 199–276): camera planes, `scheimpflug_rule`,
  `hinge_rule`, `algo1_step1` through `algo1_step4`, angle recovery
  `lensNormal_tilt_swing_eq`, and end-to-end soundness `algo1_soundness`.

## Formalization notes

* In Section 2.1 (`egpaper_for_review.tex`, lines 107–109), the $(3,1)$ entry (0-indexed `(2, 0)`)
  of $\mathbf{R}(\theta, \phi)$ is printed as $-\sin\phi$ instead of $+\sin\phi$. With the
  printed sign, $\det(\mathbf{R}(\theta, \phi)) = \cos(2\phi)$, which vanishes at
  $\phi = \pi/4$ and fails orthogonality (`paperAltAzimuthMatrix_det`,
  `paperAltAzimuthMatrix_det_pi_div_four`, `paperAltAzimuthMatrix_not_orthogonal_pi_div_four`).
  The repaired matrix `altAzimuthMatrix` uses $+\sin\phi$ and belongs to $SO(3)$ for all
  $(\theta, \phi)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera

open scoped Matrix RealInnerProductSpace

/-! ### Euclidean 3D vector and cross product API -/

section Vector3

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three Cartesian coordinates. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Definitional unfolding of `vec3`. -/
theorem vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl

@[simp]
theorem vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
theorem vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
theorem vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- Coordinate expansion of the inner product on `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_euclid3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Squared norm expansion on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_sq_euclid3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclid3]
  ring

/-- Inner product of two vectors built with `vec3`. -/
theorem inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_euclid3]
  simp

/-- Squared Euclidean norm of a vector built with `vec3`. -/
theorem norm_vec3_sq (x y z : ℝ) :
    ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_euclid3]
  simp

/-- Every vector in `EuclideanSpace ℝ (Fin 3)` equals `vec3` applied to its coordinates. -/
theorem euclid3_eq_vec3 (v : EuclideanSpace ℝ (Fin 3)) :
    v = vec3 (v 0) (v 1) (v 2) := by
  ext i
  fin_cases i <;> rfl

/-- Three-dimensional cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) := rfl

@[simp]
theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp]
theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp]
theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

@[simp]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Antisymmetry of `cross3`. -/
theorem cross3_antisymm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left additivity of `cross3`. -/
theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right additivity of `cross3`. -/
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left scalar linearity of `cross3`. -/
theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right scalar linearity of `cross3`. -/
theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (cross3 u v) = 0 := by
  rw [inner_euclid3]
  simp
  ring

@[simp]
theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (cross3 u v) = 0 := by
  rw [inner_euclid3]
  simp
  ring

/-- Cyclic invariance of the scalar triple product. -/
theorem inner_cross3_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (cross3 v w) = inner ℝ v (cross3 w u) := by
  rw [inner_euclid3, inner_euclid3]
  simp
  ring

/-- Lagrange's identity in `ℝ³`: `‖u × v‖² + ⟨u, v⟩² = ‖u‖² ‖v‖²`. -/
theorem norm_cross3_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_euclid3, norm_sq_euclid3, norm_sq_euclid3, inner_euclid3]
  simp
  ring

/-- Vector triple product (BAC-CAB) identity: `u × (v × w) = ⟨u, w⟩ v - ⟨u, v⟩ w`. -/
theorem cross3_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = inner ℝ u w • v - inner ℝ u v • w := by
  ext i
  fin_cases i <;> simp [inner_euclid3] <;> ring

/-- Unit-normal expansion of the scalar triple product in `ℝ³`: for any unit vector `n`,
`⟨a, b × c⟩ = ⟨n, a⟩ ⟨n, b × c⟩ + ⟨n, b⟩ ⟨n, c × a⟩ + ⟨n, c⟩ ⟨n, a × b⟩`. -/
theorem triple_prod_expand_unit {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (a b c : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a (cross3 b c) =
      inner ℝ n a * inner ℝ n (cross3 b c) +
      inner ℝ n b * inner ℝ n (cross3 c a) +
      inner ℝ n c * inner ℝ n (cross3 a b) := by
  have hn2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := norm_sq_euclid3 n
    rw [hn, one_pow] at h
    linarith
  rw [inner_euclid3, inner_euclid3, inner_euclid3, inner_euclid3,
    inner_euclid3, inner_euclid3, inner_euclid3]
  simp only [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
  have hpoly :
      (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) *
        (a 0 * (b 1 * c 2 - b 2 * c 1) +
         a 1 * (b 2 * c 0 - b 0 * c 2) +
         a 2 * (b 0 * c 1 - b 1 * c 0)) =
      (n 0 * a 0 + n 1 * a 1 + n 2 * a 2) *
        (n 0 * (b 1 * c 2 - b 2 * c 1) +
         n 1 * (b 2 * c 0 - b 0 * c 2) +
         n 2 * (b 0 * c 1 - b 1 * c 0)) +
      (n 0 * b 0 + n 1 * b 1 + n 2 * b 2) *
        (n 0 * (c 1 * a 2 - c 2 * a 1) +
         n 1 * (c 2 * a 0 - c 0 * a 2) +
         n 2 * (c 0 * a 1 - c 1 * a 0)) +
      (n 0 * c 0 + n 1 * c 1 + n 2 * c 2) *
        (n 0 * (a 1 * b 2 - a 2 * b 1) +
         n 1 * (a 2 * b 0 - a 0 * b 2) +
         n 2 * (a 0 * b 1 - a 1 * b 0)) := by
    ring
  rw [hn2, one_mul] at hpoly
  exact hpoly

/-- If `u ≠ 0` and `cross3 u v = 0`, then `v` is a scalar multiple of `u`. -/
theorem exists_smul_eq_of_cross3_eq_zero {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : u ≠ 0) (h : cross3 u v = 0) : ∃ c : ℝ, v = c • u := by
  refine ⟨inner ℝ u v / ‖u‖ ^ 2, ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by positivity
  have h1 : cross3 u (cross3 u v) = 0 := by
    rw [h]
    ext i
    fin_cases i <;> simp
  rw [cross3_cross3, real_inner_self_eq_norm_sq, sub_eq_zero] at h1
  have h2 : v = (‖u‖ ^ 2)⁻¹ • (inner ℝ u v • u) := by
    rw [h1, smul_smul, inv_mul_cancel₀ hu2, one_smul]
  rw [smul_smul, ← div_eq_inv_mul] at h2
  exact h2

end Vector3

/-! ### Section 2.1 — Alt-azimuth rotation matrix -/

section AltAzimuth

/-- Unit optical-axis normal vector of a standard rotated by tilt `θ` and swing `φ`:
`(-sin φ cos θ, -sin θ, cos φ cos θ)ᵀ`. -/
def lensNormal (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin φ * Real.cos θ) (-Real.sin θ) (Real.cos φ * Real.cos θ)

/-- Definitional unfolding of `lensNormal`. -/
theorem lensNormal_def (θ φ : ℝ) :
    lensNormal θ φ =
      vec3 (-Real.sin φ * Real.cos θ) (-Real.sin θ) (Real.cos φ * Real.cos θ) := rfl

@[simp]
theorem lensNormal_apply_zero (θ φ : ℝ) :
    lensNormal θ φ 0 = -Real.sin φ * Real.cos θ := rfl

@[simp]
theorem lensNormal_apply_one (θ φ : ℝ) :
    lensNormal θ φ 1 = -Real.sin θ := rfl

@[simp]
theorem lensNormal_apply_two (θ φ : ℝ) :
    lensNormal θ φ 2 = Real.cos φ * Real.cos θ := rfl

/-- `lensNormal θ φ` has unit Euclidean norm for all tilt and swing angles `θ, φ`. -/
theorem norm_lensNormal (θ φ : ℝ) : ‖lensNormal θ φ‖ = 1 := by
  have hsq : ‖lensNormal θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_euclid3]
    simp only [lensNormal_apply_zero, lensNormal_apply_one, lensNormal_apply_two]
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (Real.cos θ)]
  nlinarith [norm_nonneg (lensNormal θ φ)]

@[simp]
theorem lensNormal_zero_right (θ : ℝ) :
    lensNormal θ 0 = vec3 0 (-Real.sin θ) (Real.cos θ) := by
  ext i
  fin_cases i <;> simp [lensNormal_def]

/-- At zero tilt and zero swing, the lens normal is the standard unit vector `(0, 0, 1)`. -/
theorem lensNormal_zero_zero : lensNormal 0 0 = vec3 0 0 1 := by
  simp [lensNormal_zero_right]

/-- Alt-azimuth mount rotation matrix `R(θ, φ) = R_y(-φ) R_x(θ) ∈ SO(3)` for tilt `θ` and
swing `φ`, repairing the `(2, 0)` sign typo in the source paper. -/
def altAzimuthMatrix (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => -Real.sin φ * Real.sin θ
    | 0, 2 => -Real.sin φ * Real.cos θ
    | 1, 0 => 0
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 0 => Real.sin φ
    | 2, 1 => Real.cos φ * Real.sin θ
    | 2, 2 => Real.cos φ * Real.cos θ

/-- Definitional unfolding of `altAzimuthMatrix`. -/
theorem altAzimuthMatrix_def (θ φ : ℝ) :
    altAzimuthMatrix θ φ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Real.cos φ
        | 0, 1 => -Real.sin φ * Real.sin θ
        | 0, 2 => -Real.sin φ * Real.cos θ
        | 1, 0 => 0
        | 1, 1 => Real.cos θ
        | 1, 2 => -Real.sin θ
        | 2, 0 => Real.sin φ
        | 2, 1 => Real.cos φ * Real.sin θ
        | 2, 2 => Real.cos φ * Real.cos θ := rfl

@[simp] theorem altAzimuthMatrix_00 (θ φ : ℝ) : altAzimuthMatrix θ φ 0 0 = Real.cos φ := rfl
@[simp] theorem altAzimuthMatrix_01 (θ φ : ℝ) :
    altAzimuthMatrix θ φ 0 1 = -Real.sin φ * Real.sin θ := rfl
@[simp] theorem altAzimuthMatrix_02 (θ φ : ℝ) :
    altAzimuthMatrix θ φ 0 2 = -Real.sin φ * Real.cos θ := rfl
@[simp] theorem altAzimuthMatrix_10 (θ φ : ℝ) : altAzimuthMatrix θ φ 1 0 = 0 := rfl
@[simp] theorem altAzimuthMatrix_11 (θ φ : ℝ) : altAzimuthMatrix θ φ 1 1 = Real.cos θ := rfl
@[simp] theorem altAzimuthMatrix_12 (θ φ : ℝ) : altAzimuthMatrix θ φ 1 2 = -Real.sin θ := rfl
@[simp] theorem altAzimuthMatrix_20 (θ φ : ℝ) : altAzimuthMatrix θ φ 2 0 = Real.sin φ := rfl
@[simp] theorem altAzimuthMatrix_21 (θ φ : ℝ) :
    altAzimuthMatrix θ φ 2 1 = Real.cos φ * Real.sin θ := rfl
@[simp] theorem altAzimuthMatrix_22 (θ φ : ℝ) :
    altAzimuthMatrix θ φ 2 2 = Real.cos φ * Real.cos θ := rfl

/-- Left orthogonality `R(θ, φ)ᵀ R(θ, φ) = I`. -/
theorem altAzimuthMatrix_transpose_mul_self (θ φ : ℝ) :
    (altAzimuthMatrix θ φ)ᵀ * altAzimuthMatrix θ φ = 1 := by
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination hφ
  · ring
  · ring
  · ring
  · linear_combination Real.sin θ ^ 2 * hφ + hθ
  · linear_combination Real.sin θ * Real.cos θ * hφ
  · ring
  · linear_combination Real.sin θ * Real.cos θ * hφ
  · linear_combination Real.cos θ ^ 2 * hφ + hθ

/-- Right orthogonality `R(θ, φ) R(θ, φ)ᵀ = I`. -/
theorem altAzimuthMatrix_mul_transpose (θ φ : ℝ) :
    altAzimuthMatrix θ φ * (altAzimuthMatrix θ φ)ᵀ = 1 := by
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  · linear_combination Real.sin φ ^ 2 * hθ + hφ
  · ring
  · linear_combination -(Real.sin φ * Real.cos φ) * hθ
  · ring
  · linear_combination hθ
  · ring
  · linear_combination -(Real.sin φ * Real.cos φ) * hθ
  · ring
  · linear_combination Real.cos φ ^ 2 * hθ + hφ

/-- Determinant of the alt-azimuth rotation matrix is `1`. -/
theorem altAzimuthMatrix_det (θ φ : ℝ) : (altAzimuthMatrix θ φ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [altAzimuthMatrix_00, altAzimuthMatrix_01, altAzimuthMatrix_02,
    altAzimuthMatrix_10, altAzimuthMatrix_11, altAzimuthMatrix_12,
    altAzimuthMatrix_20, altAzimuthMatrix_21, altAzimuthMatrix_22]
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]

/-- `altAzimuthMatrix θ φ` lies in the special orthogonal group `SO(3)`. -/
theorem altAzimuthMatrix_mem_specialOrthogonalGroup (θ φ : ℝ) :
    altAzimuthMatrix θ φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨altAzimuthMatrix_mul_transpose θ φ, altAzimuthMatrix_det θ φ⟩

/-- Action of the alt-azimuth rotation `R(θ, φ)` on `EuclideanSpace ℝ (Fin 3)`. -/
def altAzimuthMulVec (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (altAzimuthMatrix θ φ *ᵥ v.ofLp)

/-- Definitional unfolding of `altAzimuthMulVec`. -/
theorem altAzimuthMulVec_def (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthMulVec θ φ v = WithLp.toLp 2 (altAzimuthMatrix θ φ *ᵥ v.ofLp) := rfl

/-- Action of the inverse alt-azimuth rotation `R(θ, φ)ᵀ` on `EuclideanSpace ℝ (Fin 3)`. -/
def altAzimuthInvMulVec (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((altAzimuthMatrix θ φ)ᵀ *ᵥ v.ofLp)

/-- Definitional unfolding of `altAzimuthInvMulVec`. -/
theorem altAzimuthInvMulVec_def (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthInvMulVec θ φ v = WithLp.toLp 2 ((altAzimuthMatrix θ φ)ᵀ *ᵥ v.ofLp) := rfl

@[simp]
theorem altAzimuthInvMulVec_altAzimuthMulVec (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthInvMulVec θ φ (altAzimuthMulVec θ φ v) = v := by
  rw [altAzimuthInvMulVec_def, altAzimuthMulVec_def]
  change WithLp.toLp 2 ((altAzimuthMatrix θ φ)ᵀ *ᵥ (altAzimuthMatrix θ φ *ᵥ v.ofLp)) = v
  rw [Matrix.mulVec_mulVec, altAzimuthMatrix_transpose_mul_self, Matrix.one_mulVec]

@[simp]
theorem altAzimuthMulVec_altAzimuthInvMulVec (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthMulVec θ φ (altAzimuthInvMulVec θ φ v) = v := by
  rw [altAzimuthMulVec_def, altAzimuthInvMulVec_def]
  change WithLp.toLp 2 (altAzimuthMatrix θ φ *ᵥ ((altAzimuthMatrix θ φ)ᵀ *ᵥ v.ofLp)) = v
  rw [Matrix.mulVec_mulVec, altAzimuthMatrix_mul_transpose, Matrix.one_mulVec]

@[simp]
theorem altAzimuthMulVec_smul (θ φ c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthMulVec θ φ (c • v) = c • altAzimuthMulVec θ φ v := by
  ext i
  simp [altAzimuthMulVec_def, Matrix.mulVec_smul]

@[simp]
theorem altAzimuthInvMulVec_smul (θ φ c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    altAzimuthInvMulVec θ φ (c • v) = c • altAzimuthInvMulVec θ φ v := by
  ext i
  simp [altAzimuthInvMulVec_def, Matrix.mulVec_smul]

/-- The alt-azimuth rotation preserves the Euclidean inner product. -/
theorem inner_altAzimuthMulVec (θ φ : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (altAzimuthMulVec θ φ u) (altAzimuthMulVec θ φ v) = inner ℝ u v := by
  have h1 : inner ℝ (altAzimuthMulVec θ φ u) (altAzimuthMulVec θ φ v) =
      (altAzimuthMatrix θ φ *ᵥ u.ofLp) ⬝ᵥ (altAzimuthMatrix θ φ *ᵥ v.ofLp) := by
    rw [inner_euclid3, dotProduct, Fin.sum_univ_three]
    rfl
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    altAzimuthMatrix_transpose_mul_self, Matrix.one_mulVec, inner_euclid3,
    dotProduct, Fin.sum_univ_three]

/-- The alt-azimuth rotation preserves the Euclidean norm. -/
theorem norm_altAzimuthMulVec (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖altAzimuthMulVec θ φ v‖ = ‖v‖ := by
  have hsq : ‖altAzimuthMulVec θ φ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_altAzimuthMulVec]
  nlinarith [norm_nonneg (altAzimuthMulVec θ φ v), norm_nonneg v]

/-- The third column of `R(θ, φ)` is the optical-axis normal `lensNormal θ φ`. -/
theorem altAzimuthMulVec_e3 (θ φ : ℝ) :
    altAzimuthMulVec θ φ (vec3 0 0 1) = lensNormal θ φ := by
  ext i
  fin_cases i <;>
    simp [altAzimuthMulVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The third local coordinate under `R(θ, φ)ᵀ` is the inner product with `lensNormal θ φ`. -/
theorem altAzimuthInvMulVec_apply_two (θ φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (altAzimuthInvMulVec θ φ v) 2 = inner ℝ v (lensNormal θ φ) := by
  rw [inner_euclid3, altAzimuthInvMulVec_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- The literal matrix printed in Section 2.1 of the source paper (`egpaper_for_review.tex`,
lines 107–109), which has `-sin φ` instead of `+sin φ` at entry `(2, 0)`. -/
def paperAltAzimuthMatrix (θ φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => -Real.sin φ * Real.sin θ
    | 0, 2 => -Real.sin φ * Real.cos θ
    | 1, 0 => 0
    | 1, 1 => Real.cos θ
    | 1, 2 => -Real.sin θ
    | 2, 0 => -Real.sin φ
    | 2, 1 => Real.cos φ * Real.sin θ
    | 2, 2 => Real.cos φ * Real.cos θ

/-- Definitional unfolding of `paperAltAzimuthMatrix`. -/
theorem paperAltAzimuthMatrix_def (θ φ : ℝ) :
    paperAltAzimuthMatrix θ φ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Real.cos φ
        | 0, 1 => -Real.sin φ * Real.sin θ
        | 0, 2 => -Real.sin φ * Real.cos θ
        | 1, 0 => 0
        | 1, 1 => Real.cos θ
        | 1, 2 => -Real.sin θ
        | 2, 0 => -Real.sin φ
        | 2, 1 => Real.cos φ * Real.sin θ
        | 2, 2 => Real.cos φ * Real.cos θ := rfl

/-- The printed matrix `paperAltAzimuthMatrix θ φ` has determinant `cos (2 * φ)`. -/
theorem paperAltAzimuthMatrix_det (θ φ : ℝ) :
    (paperAltAzimuthMatrix θ φ).det = Real.cos (2 * φ) := by
  rw [Matrix.det_fin_three, Real.cos_two_mul']
  have hθ := Real.sin_sq_add_cos_sq θ
  change Real.cos φ * Real.cos θ * (Real.cos φ * Real.cos θ) -
    Real.cos φ * (-Real.sin θ) * (Real.cos φ * Real.sin θ) -
    (-Real.sin φ * Real.sin θ) * 0 * (Real.cos φ * Real.cos θ) +
    (-Real.sin φ * Real.sin θ) * (-Real.sin θ) * (-Real.sin φ) +
    (-Real.sin φ * Real.cos θ) * 0 * (Real.cos φ * Real.sin θ) -
    (-Real.sin φ * Real.cos θ) * Real.cos θ * (-Real.sin φ) = _
  nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ)]

/-- At `θ = 0` and `φ = π / 4`, the printed matrix is singular (`det = 0`). -/
theorem paperAltAzimuthMatrix_det_pi_div_four :
    (paperAltAzimuthMatrix 0 (Real.pi / 4)).det = 0 := by
  rw [paperAltAzimuthMatrix_det]
  have h : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]

/-- At `θ = 0` and `φ = π / 4`, the printed matrix fails orthogonality `Mᵀ M ≠ I`. -/
theorem paperAltAzimuthMatrix_not_orthogonal_pi_div_four :
    (paperAltAzimuthMatrix 0 (Real.pi / 4))ᵀ * paperAltAzimuthMatrix 0 (Real.pi / 4) ≠ 1 := by
  intro h
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
    paperAltAzimuthMatrix_det_pi_div_four] at hdet
  norm_num at hdet

end AltAzimuth

/-! ### Section 2.2 — Thin-lens optics and 3D coordinate acquisition -/

section ThinLens

/-- Local optical coordinates `x = R(θ_L, φ_L)ᵀ (X - L)` of a global point `X`. -/
def localCoords (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  altAzimuthInvMulVec θL φL (X - L)

/-- Definitional unfolding of `localCoords`. -/
theorem localCoords_def (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    localCoords L θL φL X = altAzimuthInvMulVec θL φL (X - L) := rfl

/-- Global coordinates `X = L + R(θ_L, φ_L) x` of a local optical-frame point `x`. -/
def globalCoords (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  L + altAzimuthMulVec θL φL x

/-- Definitional unfolding of `globalCoords`. -/
theorem globalCoords_def (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    globalCoords L θL φL x = L + altAzimuthMulVec θL φL x := rfl

@[simp]
theorem globalCoords_localCoords (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    globalCoords L θL φL (localCoords L θL φL X) = X := by
  rw [globalCoords_def, localCoords_def, altAzimuthMulVec_altAzimuthInvMulVec, add_sub_cancel]

@[simp]
theorem localCoords_globalCoords (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    localCoords L θL φL (globalCoords L θL φL x) = x := by
  rw [localCoords_def, globalCoords_def, add_sub_cancel_left,
    altAzimuthInvMulVec_altAzimuthMulVec]

/-- Thin-lens image point `a = (f / (f - x_3)) x` in local optical coordinates. -/
def thinLensImage (f : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (f / (f - x 2)) • x

/-- Definitional unfolding of `thinLensImage`. -/
theorem thinLensImage_def (f : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    thinLensImage f x = (f / (f - x 2)) • x := rfl

/-- Reciprocal thin-lens object point `x = (f / (f + a_3)) a` in local optical coordinates. -/
def thinLensObject (f : ℝ) (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (f / (f + a 2)) • a

/-- Definitional unfolding of `thinLensObject`. -/
theorem thinLensObject_def (f : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    thinLensObject f a = (f / (f + a 2)) • a := rfl

/-- Gaussian thin-lens equation `-1 / a_3 + 1 / x_3 = 1 / f` satisfied by `thinLensImage`. -/
theorem thinLens_gaussian_eq {f : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hx0 : x 2 ≠ 0) (hxf : x 2 ≠ f) :
    -(1 / (thinLensImage f x) 2) + 1 / x 2 = 1 / f := by
  have hsub : f - x 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxf)
  have ha : (thinLensImage f x) 2 = f / (f - x 2) * x 2 := rfl
  rw [ha]
  field_simp [hf, hx0, hsub]
  ring

/-- `thinLensObject` is left inverse to `thinLensImage` away from the focal plane `x_3 = f`. -/
theorem thinLensObject_thinLensImage {f : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hxf : x 2 ≠ f) :
    thinLensObject f (thinLensImage f x) = x := by
  have hsub : f - x 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxf)
  rw [thinLensObject_def, thinLensImage_def, smul_smul]
  have hcoeff : f / (f + ((f / (f - x 2)) • x) 2) * (f / (f - x 2)) = 1 := by
    have h2 : ((f / (f - x 2)) • x) 2 = f / (f - x 2) * x 2 := rfl
    rw [h2]
    have hden : f + f / (f - x 2) * x 2 = f ^ 2 / (f - x 2) := by
      field_simp [hsub]
      ring
    rw [hden]
    field_simp [hf, hsub]
  rw [hcoeff, one_smul]

/-- `thinLensImage` is left inverse to `thinLensObject` away from `f + a_3 = 0`. -/
theorem thinLensImage_thinLensObject {f : ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (haf : f + a 2 ≠ 0) :
    thinLensImage f (thinLensObject f a) = a := by
  rw [thinLensImage_def, thinLensObject_def, smul_smul]
  have hcoeff : f / (f - ((f / (f + a 2)) • a) 2) * (f / (f + a 2)) = 1 := by
    have h2 : ((f / (f + a 2)) • a) 2 = f / (f + a 2) * a 2 := rfl
    rw [h2]
    have hden : f - f / (f + a 2) * a 2 = f ^ 2 / (f + a 2) := by
      field_simp [haf]
      ring
    rw [hden]
    field_simp [hf, haf]
  rw [hcoeff, one_smul]

/-- Global coordinates `A = S + R(θ_S, φ_S) (u, v, 0)ᵀ` of a sensor point `(u, v)`. -/
def sensorPointGlobal (S : EuclideanSpace ℝ (Fin 3)) (θS φS u v : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  S + altAzimuthMulVec θS φS (vec3 u v 0)

/-- Definitional unfolding of `sensorPointGlobal`. -/
theorem sensorPointGlobal_def (S : EuclideanSpace ℝ (Fin 3)) (θS φS u v : ℝ) :
    sensorPointGlobal S θS φS u v = S + altAzimuthMulVec θS φS (vec3 u v 0) := rfl

/-- Reconstruct global 3D object coordinates from a focused sensor measurement `(u, v)`. -/
def reconstructObjectPoint (f : ℝ) (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (S : EuclideanSpace ℝ (Fin 3)) (θS φS u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  globalCoords L θL φL (thinLensObject f (localCoords L θL φL (sensorPointGlobal S θS φS u v)))

/-- Definitional unfolding of `reconstructObjectPoint`. -/
theorem reconstructObjectPoint_def (f : ℝ) (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (S : EuclideanSpace ℝ (Fin 3)) (θS φS u v : ℝ) :
    reconstructObjectPoint f L θL φL S θS φS u v =
      globalCoords L θL φL
        (thinLensObject f (localCoords L θL φL (sensorPointGlobal S θS φS u v))) := rfl

/-- Exact 3D reconstruction: if sensor point `(u, v)` coincides with the thin-lens image of `X`
and `X` does not lie on the front focal plane, then `reconstructObjectPoint` recovers `X`. -/
theorem reconstructObjectPoint_eq_of_focused {f : ℝ} {L : EuclideanSpace ℝ (Fin 3)}
    {θL φL : ℝ} {S : EuclideanSpace ℝ (Fin 3)} {θS φS u v : ℝ}
    {X : EuclideanSpace ℝ (Fin 3)}
    (hfocus : sensorPointGlobal S θS φS u v =
      globalCoords L θL φL (thinLensImage f (localCoords L θL φL X)))
    (hf : f ≠ 0) (hxf : (localCoords L θL φL X) 2 ≠ f) :
    reconstructObjectPoint f L θL φL S θS φS u v = X := by
  rw [reconstructObjectPoint_def, hfocus, localCoords_globalCoords,
    thinLensObject_thinLensImage hf hxf, globalCoords_localCoords]

/-- Coordinate-free thin-lens conjugate map `(f / (f - ⟨X, n_L⟩)) X` with optical center `L = 0`. -/
def thinLensConjugate (f : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (f / (f - inner ℝ X nL)) • X

/-- Definitional unfolding of `thinLensConjugate`. -/
theorem thinLensConjugate_def (f : ℝ) (nL X : EuclideanSpace ℝ (Fin 3)) :
    thinLensConjugate f nL X = (f / (f - inner ℝ X nL)) • X := rfl

/-- Coordinate-free thin-lens conjugation agrees with local-frame `thinLensImage` conjugated by
`R(θ_L, φ_L)` when the optical center is the origin `L = 0`. -/
theorem thinLensConjugate_eq_global_thinLensImage (f θL φL : ℝ) (X : EuclideanSpace ℝ (Fin 3)) :
    thinLensConjugate f (lensNormal θL φL) X =
      altAzimuthMulVec θL φL (thinLensImage f (altAzimuthInvMulVec θL φL X)) := by
  rw [thinLensConjugate_def, thinLensImage_def, altAzimuthMulVec_smul,
    altAzimuthInvMulVec_apply_two, altAzimuthMulVec_altAzimuthInvMulVec]

end ThinLens

/-! ### Section 3.1 — Planes, Scheimpflug Rule, Hinge Rule, and Algorithm 1 -/

section ScheimpflugHinge

/-- Sensor plane `SP = { X | ⟨X - S, n_S⟩ = 0 }`. -/
def sensorPlane (S nS : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | inner ℝ (X - S) nS = 0 }

/-- Parallel-to-sensor lens plane `PSLP = { X | ⟨X, n_S⟩ = 0 }` passing through `L = 0`. -/
def parallelSensorLensPlane (nS : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | inner ℝ X nS = 0 }

/-- Lens plane `LP = { X | ⟨X, n_L⟩ = 0 }` passing through `L = 0`. -/
def lensPlane (nL : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | inner ℝ X nL = 0 }

/-- Front focal plane `FFP = { X | ⟨X, n_L⟩ - f = 0 }`. -/
def frontFocalPlane (f : ℝ) (nL : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | inner ℝ X nL - f = 0 }

/-- Sharp focus plane `SFP = { X | ⟨X - Y, n_SF⟩ = 0 }`. -/
def sharpFocusPlane (Y nSF : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | inner ℝ (X - Y) nSF = 0 }

/-- Optical conjugate plane of `SP` through a thin lens of focal length `f` and normal `n_L`:
`{ X | f ⟨X, n_S⟩ + ⟨S, n_S⟩ (⟨X, n_L⟩ - f) = 0 }`. -/
def conjugateFocusPlane (f : ℝ) (S nS nL : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | f * inner ℝ X nS + inner ℝ S nS * (inner ℝ X nL - f) = 0 }

@[simp]
theorem mem_sensorPlane_iff {S nS X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ sensorPlane S nS ↔ inner ℝ (X - S) nS = 0 := Iff.rfl

@[simp]
theorem mem_parallelSensorLensPlane_iff {nS X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ parallelSensorLensPlane nS ↔ inner ℝ X nS = 0 := Iff.rfl

@[simp]
theorem mem_lensPlane_iff {nL X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ lensPlane nL ↔ inner ℝ X nL = 0 := Iff.rfl

@[simp]
theorem mem_frontFocalPlane_iff {f : ℝ} {nL X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ frontFocalPlane f nL ↔ inner ℝ X nL - f = 0 := Iff.rfl

@[simp]
theorem mem_sharpFocusPlane_iff {Y nSF X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ sharpFocusPlane Y nSF ↔ inner ℝ (X - Y) nSF = 0 := Iff.rfl

@[simp]
theorem mem_conjugateFocusPlane_iff {f : ℝ} {S nS nL X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ conjugateFocusPlane f S nS nL ↔
      f * inner ℝ X nS + inner ℝ S nS * (inner ℝ X nL - f) = 0 := Iff.rfl

/-- Away from the front focal plane, the thin-lens conjugate of `X` lies on the sensor plane `SP`
if and only if `X` lies on `conjugateFocusPlane f S nS nL`. -/
theorem thinLensConjugate_mem_sensorPlane_iff {f : ℝ} {S nS nL X : EuclideanSpace ℝ (Fin 3)}
    (hffp : inner ℝ X nL ≠ f) :
    thinLensConjugate f nL X ∈ sensorPlane S nS ↔ X ∈ conjugateFocusPlane f S nS nL := by
  have hsub : f - inner ℝ X nL ≠ 0 := sub_ne_zero.mpr (Ne.symm hffp)
  rw [mem_sensorPlane_iff, mem_conjugateFocusPlane_iff, thinLensConjugate_def,
    inner_sub_left, real_inner_smul_left]
  constructor
  · intro h
    have hmul :
        (f - inner ℝ X nL) * (f / (f - inner ℝ X nL) * inner ℝ X nS - inner ℝ S nS) = 0 := by
      rw [h, mul_zero]
    have hsimp :
        (f - inner ℝ X nL) * (f / (f - inner ℝ X nL) * inner ℝ X nS - inner ℝ S nS) =
        f * inner ℝ X nS + inner ℝ S nS * (inner ℝ X nL - f) := by
      field_simp [hsub]
      ring
    linarith
  · intro h
    have hsimp : f / (f - inner ℝ X nL) * inner ℝ X nS - inner ℝ S nS =
        (f * inner ℝ X nS + inner ℝ S nS * (inner ℝ X nL - f)) / (f - inner ℝ X nL) := by
      field_simp [hsub]
      ring
    rw [hsimp, h, zero_div]

/-- **Scheimpflug Rule**: when `f ≠ 0` and `⟨S, n_S⟩ ≠ 0`, the sensor plane `SP`, lens plane `LP`,
and conjugate sharp-focus plane intersect pairwise in the exact same Scheimpflug line `SL`. -/
theorem scheimpflug_rule {f : ℝ} {S nS nL : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hS : inner ℝ S nS ≠ 0) :
    sensorPlane S nS ∩ lensPlane nL =
      sensorPlane S nS ∩ conjugateFocusPlane f S nS nL ∧
    sensorPlane S nS ∩ lensPlane nL =
      lensPlane nL ∩ conjugateFocusPlane f S nS nL := by
  constructor
  · ext X
    simp only [Set.mem_inter_iff, mem_sensorPlane_iff, mem_lensPlane_iff,
      mem_conjugateFocusPlane_iff, inner_sub_left, sub_eq_zero]
    constructor
    · rintro ⟨hSP, hLP⟩
      refine ⟨hSP, ?_⟩
      rw [hSP, hLP]
      ring
    · rintro ⟨hSP, hCFP⟩
      refine ⟨hSP, ?_⟩
      rw [hSP] at hCFP
      have hmul : inner ℝ S nS * inner ℝ X nL = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hS
  · ext X
    simp only [Set.mem_inter_iff, mem_sensorPlane_iff, mem_lensPlane_iff,
      mem_conjugateFocusPlane_iff, inner_sub_left, sub_eq_zero]
    constructor
    · rintro ⟨hSP, hLP⟩
      refine ⟨hLP, ?_⟩
      rw [hSP, hLP]
      ring
    · rintro ⟨hLP, hCFP⟩
      refine ⟨?_, hLP⟩
      rw [hLP] at hCFP
      have hmul : f * (inner ℝ X nS - inner ℝ S nS) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hf)

/-- **Hinge Rule**: when `f ≠ 0` and `⟨S, n_S⟩ ≠ 0`, the parallel-to-sensor lens plane `PSLP`,
front focal plane `FFP`, and conjugate sharp-focus plane intersect pairwise in the exact same
Hinge line `HL`. -/
theorem hinge_rule {f : ℝ} {S nS nL : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hS : inner ℝ S nS ≠ 0) :
    parallelSensorLensPlane nS ∩ frontFocalPlane f nL =
      parallelSensorLensPlane nS ∩ conjugateFocusPlane f S nS nL ∧
    parallelSensorLensPlane nS ∩ frontFocalPlane f nL =
      frontFocalPlane f nL ∩ conjugateFocusPlane f S nS nL := by
  constructor
  · ext X
    simp only [Set.mem_inter_iff, mem_parallelSensorLensPlane_iff, mem_frontFocalPlane_iff,
      mem_conjugateFocusPlane_iff]
    constructor
    · rintro ⟨hPSLP, hFFP⟩
      refine ⟨hPSLP, ?_⟩
      rw [hPSLP, hFFP]
      ring
    · rintro ⟨hPSLP, hCFP⟩
      refine ⟨hPSLP, ?_⟩
      rw [hPSLP, mul_zero, zero_add] at hCFP
      exact (mul_eq_zero.mp hCFP).resolve_left hS
  · ext X
    simp only [Set.mem_inter_iff, mem_parallelSensorLensPlane_iff, mem_frontFocalPlane_iff,
      mem_conjugateFocusPlane_iff]
    constructor
    · rintro ⟨hPSLP, hFFP⟩
      refine ⟨hFFP, ?_⟩
      rw [hPSLP, hFFP]
      ring
    · rintro ⟨hFFP, hCFP⟩
      refine ⟨?_, hFFP⟩
      rw [hFFP, mul_zero, add_zero] at hCFP
      exact (mul_eq_zero.mp hCFP).resolve_left hf

/-- Any difference of two points on the Scheimpflug line `SP ∩ LP`, or on the Hinge line
`PSLP ∩ FFP`, is orthogonal to both `n_L` and `n_S` (and hence collinear with `n_L × n_S`
whenever `n_L × n_S ≠ 0`). -/
theorem scheimpflug_hinge_parallel {f : ℝ} {S nS nL : EuclideanSpace ℝ (Fin 3)} :
    (∀ P₁ ∈ sensorPlane S nS ∩ lensPlane nL, ∀ P₂ ∈ sensorPlane S nS ∩ lensPlane nL,
      inner ℝ (P₁ - P₂) nL = 0 ∧ inner ℝ (P₁ - P₂) nS = 0 ∧
      cross3 (P₁ - P₂) (cross3 nL nS) = 0) ∧
    (∀ Q₁ ∈ parallelSensorLensPlane nS ∩ frontFocalPlane f nL,
      ∀ Q₂ ∈ parallelSensorLensPlane nS ∩ frontFocalPlane f nL,
      inner ℝ (Q₁ - Q₂) nL = 0 ∧ inner ℝ (Q₁ - Q₂) nS = 0 ∧
      cross3 (Q₁ - Q₂) (cross3 nL nS) = 0) := by
  constructor
  · intro P₁ hP₁ P₂ hP₂
    rcases hP₁ with ⟨hP₁S, hP₁L⟩
    rcases hP₂ with ⟨hP₂S, hP₂L⟩
    simp only [mem_sensorPlane_iff, mem_lensPlane_iff, inner_sub_left] at hP₁S hP₁L hP₂S hP₂L
    have hL : inner ℝ (P₁ - P₂) nL = 0 := by rw [inner_sub_left]; linarith
    have hS : inner ℝ (P₁ - P₂) nS = 0 := by rw [inner_sub_left]; linarith
    refine ⟨hL, hS, ?_⟩
    rw [cross3_cross3, hS, hL, zero_smul, zero_smul, sub_zero]
  · intro Q₁ hQ₁ Q₂ hQ₂
    rcases hQ₁ with ⟨hQ₁S, hQ₁F⟩
    rcases hQ₂ with ⟨hQ₂S, hQ₂F⟩
    simp only [mem_parallelSensorLensPlane_iff, mem_frontFocalPlane_iff] at hQ₁S hQ₁F hQ₂S hQ₂F
    have hL : inner ℝ (Q₁ - Q₂) nL = 0 := by rw [inner_sub_left]; linarith
    have hS : inner ℝ (Q₁ - Q₂) nS = 0 := by rw [inner_sub_left]; linarith
    refine ⟨hL, hS, ?_⟩
    rw [cross3_cross3, hS, hL, zero_smul, zero_smul, sub_zero]

/-! #### Minimum-norm two-plane intersection solver -/

/-- Closed-form minimum-norm solution of the two-equation linear system `⟨X, u⟩ = α`, `⟨X, v⟩ = β`
in `ℝ³` when `u × v ≠ 0`. -/
def minNormTwoPlaneSol (u v : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let g := ‖cross3 u v‖ ^ 2
  ((α * ‖v‖ ^ 2 - β * inner ℝ u v) / g) • u + ((β * ‖u‖ ^ 2 - α * inner ℝ u v) / g) • v

/-- Definitional unfolding of `minNormTwoPlaneSol`. -/
theorem minNormTwoPlaneSol_def (u v : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    minNormTwoPlaneSol u v α β =
      ((α * ‖v‖ ^ 2 - β * inner ℝ u v) / ‖cross3 u v‖ ^ 2) • u +
      ((β * ‖u‖ ^ 2 - α * inner ℝ u v) / ‖cross3 u v‖ ^ 2) • v := rfl

/-- `minNormTwoPlaneSol u v α β` satisfies the first equation `⟨X, u⟩ = α`. -/
theorem inner_minNormTwoPlaneSol_left {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : cross3 u v ≠ 0) (α β : ℝ) :
    inner ℝ (minNormTwoPlaneSol u v α β) u = α := by
  have hg : ‖cross3 u v‖ ^ 2 ≠ 0 := by positivity
  have hlag := norm_cross3_sq_add_inner_sq u v
  rw [minNormTwoPlaneSol_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  field_simp [hg]
  linear_combination -α * hlag

/-- `minNormTwoPlaneSol u v α β` satisfies the second equation `⟨X, v⟩ = β`. -/
theorem inner_minNormTwoPlaneSol_right {u v : EuclideanSpace ℝ (Fin 3)}
    (huv : cross3 u v ≠ 0) (α β : ℝ) :
    inner ℝ (minNormTwoPlaneSol u v α β) v = β := by
  have hg : ‖cross3 u v‖ ^ 2 ≠ 0 := by positivity
  have hlag := norm_cross3_sq_add_inner_sq u v
  rw [minNormTwoPlaneSol_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  field_simp [hg]
  linear_combination -β * hlag

/-- `minNormTwoPlaneSol u v α β` is orthogonal to `u × v`. -/
theorem inner_minNormTwoPlaneSol_cross3 (u v : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    inner ℝ (minNormTwoPlaneSol u v α β) (cross3 u v) = 0 := by
  rw [minNormTwoPlaneSol_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_cross3_left, inner_cross3_right]
  ring

/-- Pythagorean decomposition for any solution `X` of `⟨X, u⟩ = α`, `⟨X, v⟩ = β` relative to
`minNormTwoPlaneSol u v α β`. -/
theorem minNormTwoPlaneSol_norm_sq_add {u v X : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    (huv : cross3 u v ≠ 0) (hXu : inner ℝ X u = α) (hXv : inner ℝ X v = β) :
    ‖X‖ ^ 2 = ‖minNormTwoPlaneSol u v α β‖ ^ 2 + ‖X - minNormTwoPlaneSol u v α β‖ ^ 2 := by
  set X₀ := minNormTwoPlaneSol u v α β
  have hdiff_u : inner ℝ (X - X₀) u = 0 := by
    rw [inner_sub_left, hXu, inner_minNormTwoPlaneSol_left huv α β, sub_self]
  have hdiff_v : inner ℝ (X - X₀) v = 0 := by
    rw [inner_sub_left, hXv, inner_minNormTwoPlaneSol_right huv α β, sub_self]
  have horth : inner ℝ (X - X₀) X₀ = 0 := by
    have hX₀ : X₀ = ((α * ‖v‖ ^ 2 - β * inner ℝ u v) / ‖cross3 u v‖ ^ 2) • u +
        ((β * ‖u‖ ^ 2 - α * inner ℝ u v) / ‖cross3 u v‖ ^ 2) • v := rfl
    nth_rw 2 [hX₀]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hdiff_u, hdiff_v]
    ring
  have hsplit : X = X₀ + (X - X₀) := by abel
  calc ‖X‖ ^ 2 = ‖X₀ + (X - X₀)‖ ^ 2 := by rw [← hsplit]
    _ = ‖X₀‖ ^ 2 + 2 * inner ℝ X₀ (X - X₀) + ‖X - X₀‖ ^ 2 := norm_add_sq_real X₀ (X - X₀)
    _ = ‖X₀‖ ^ 2 + ‖X - X₀‖ ^ 2 := by rw [real_inner_comm, horth]; ring

/-- Minimum-norm optimality of `minNormTwoPlaneSol u v α β` among all solutions of
`⟨X, u⟩ = α`, `⟨X, v⟩ = β`. -/
theorem minNormTwoPlaneSol_norm_le {u v X : EuclideanSpace ℝ (Fin 3)} {α β : ℝ}
    (huv : cross3 u v ≠ 0) (hXu : inner ℝ X u = α) (hXv : inner ℝ X v = β) :
    ‖minNormTwoPlaneSol u v α β‖ ≤ ‖X‖ := by
  have hpyth := minNormTwoPlaneSol_norm_sq_add huv hXu hXv
  nlinarith [norm_nonneg (minNormTwoPlaneSol u v α β), norm_nonneg X,
    sq_nonneg ‖X - minNormTwoPlaneSol u v α β‖]

/-- Complete parametric description of the intersection of two non-parallel planes in `ℝ³`. -/
theorem twoPlaneInter_eq_param {u v : EuclideanSpace ℝ (Fin 3)} (huv : cross3 u v ≠ 0) (α β : ℝ) :
    { X : EuclideanSpace ℝ (Fin 3) | inner ℝ X u = α ∧ inner ℝ X v = β } =
      { X : EuclideanSpace ℝ (Fin 3) |
        ∃ t : ℝ, X = minNormTwoPlaneSol u v α β + t • cross3 u v } := by
  ext X
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hXu, hXv⟩
    set X₀ := minNormTwoPlaneSol u v α β
    have hdiff_u : inner ℝ (X - X₀) u = 0 := by
      rw [inner_sub_left, hXu, inner_minNormTwoPlaneSol_left huv α β, sub_self]
    have hdiff_v : inner ℝ (X - X₀) v = 0 := by
      rw [inner_sub_left, hXv, inner_minNormTwoPlaneSol_right huv α β, sub_self]
    have hcross : cross3 (cross3 u v) (X - X₀) = 0 := by
      rw [cross3_antisymm, cross3_cross3, hdiff_v, hdiff_u, zero_smul, zero_smul, sub_zero,
        neg_zero]
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross3_eq_zero huv hcross
    exact ⟨t, by rw [← ht]; abel⟩
  · rintro ⟨t, rfl⟩
    constructor
    · rw [inner_add_left, inner_minNormTwoPlaneSol_left huv α β, real_inner_smul_left,
        real_inner_comm, inner_cross3_left, mul_zero, add_zero]
    · rw [inner_add_left, inner_minNormTwoPlaneSol_right huv α β, real_inner_smul_left,
        real_inner_comm, inner_cross3_right, mul_zero, add_zero]

/-! #### Algorithm 1 -/

/-- Direction vector `V = n_SF × n_S` of the Hinge line in Algorithm 1, Step 1. -/
def hingeLineDir (nSF nS : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 nSF nS

/-- Definitional unfolding of `hingeLineDir`. -/
theorem hingeLineDir_def (nSF nS : EuclideanSpace ℝ (Fin 3)) :
    hingeLineDir nSF nS = cross3 nSF nS := rfl

/-- Minimum-norm base point `W` on the Hinge line `PSLP ∩ SFP` in Algorithm 1, Step 1. -/
def hingeLineBase (nS nSF Y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  minNormTwoPlaneSol nS nSF 0 (inner ℝ Y nSF)

/-- Definitional unfolding of `hingeLineBase`. -/
theorem hingeLineBase_def (nS nSF Y : EuclideanSpace ℝ (Fin 3)) :
    hingeLineBase nS nSF Y = minNormTwoPlaneSol nS nSF 0 (inner ℝ Y nSF) := rfl

/-- Algorithm 1, Step 1: when `n_SF × n_S ≠ 0`, the Hinge line `PSLP ∩ SFP` is parametrized as
`W + t • V` with `W = hingeLineBase nS nSF Y` and `V = hingeLineDir nSF nS`. -/
theorem algo1_step1 {nS nSF Y : EuclideanSpace ℝ (Fin 3)} (hcross : cross3 nSF nS ≠ 0) :
    parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF =
      { X : EuclideanSpace ℝ (Fin 3) |
        ∃ t : ℝ, X = hingeLineBase nS nSF Y + t • hingeLineDir nSF nS } := by
  have hcross' : cross3 nS nSF ≠ 0 := by
    rw [cross3_antisymm]
    exact neg_ne_zero.mpr hcross
  have hset : parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF =
      { X : EuclideanSpace ℝ (Fin 3) | inner ℝ X nS = 0 ∧ inner ℝ X nSF = inner ℝ Y nSF } := by
    ext X
    simp only [Set.mem_inter_iff, mem_parallelSensorLensPlane_iff, mem_sharpFocusPlane_iff,
      Set.mem_ofPred_eq, inner_sub_left, sub_eq_zero]
  rw [hset, twoPlaneInter_eq_param hcross' 0 (inner ℝ Y nSF)]
  ext X
  simp only [Set.mem_ofPred_eq, hingeLineBase_def, hingeLineDir_def]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [cross3_antisymm nS nSF, neg_smul, smul_neg]
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [cross3_antisymm nS nSF, neg_smul, smul_neg, neg_neg]

/-- Algorithm 1, Step 2(1): parametric description of all solutions `n_L` to the linear system
`⟨n_L, W⟩ = f`, `⟨n_L, V⟩ = 0` when `V × W ≠ 0`. -/
theorem algo1_step2_param {V W nL : EuclideanSpace ℝ (Fin 3)} {f : ℝ}
    (hVW : cross3 V W ≠ 0) :
    (inner ℝ nL W = f ∧ inner ℝ nL V = 0) ↔
      ∃ t : ℝ, nL = minNormTwoPlaneSol W V f 0 + t • cross3 V W := by
  have hWV : cross3 W V ≠ 0 := by
    rw [cross3_antisymm]
    exact neg_ne_zero.mpr hVW
  have hmem := Set.ext_iff.mp (twoPlaneInter_eq_param hWV f 0) nL
  simp only [Set.mem_ofPred_eq] at hmem
  rw [hmem]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [cross3_antisymm W V, neg_smul, smul_neg]
  · rintro ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    rw [cross3_antisymm W V, neg_smul, smul_neg, neg_neg]

/-- Algorithm 1, Step 2(2): the unit-norm constraint `‖Ṽ + t W̃‖² = 1` is equivalent to the
scalar quadratic equation `⟨W̃, W̃⟩ t² + 2 ⟨W̃, Ṽ⟩ t + ⟨Ṽ, Ṽ⟩ - 1 = 0`. -/
theorem algo1_step2_quadratic (Vtilde Wtilde : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖Vtilde + t • Wtilde‖ ^ 2 = 1 ↔
      inner ℝ Wtilde Wtilde * t ^ 2 + 2 * inner ℝ Wtilde Vtilde * t +
        inner ℝ Vtilde Vtilde - 1 = 0 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm Wtilde Vtilde]
  constructor <;> intro h <;> linarith

/-- Algorithm 1, Step 2 existence criterion: when `V × W ≠ 0`, a unit normal `n_L` satisfying
`⟨n_L, W⟩ = f` and `⟨n_L, V⟩ = 0` exists if and only if the minimum-norm solution satisfies
`‖minNormTwoPlaneSol W V f 0‖ ≤ 1`. Moreover, when `⟨W, V⟩ = 0` and `W ≠ 0`, this norm equals
`|f| / ‖W‖`. -/
theorem algo1_step2_exists_unit {V W : EuclideanSpace ℝ (Fin 3)} {f : ℝ}
    (hVW : cross3 V W ≠ 0) :
    ((∃ nL : EuclideanSpace ℝ (Fin 3), inner ℝ nL W = f ∧ inner ℝ nL V = 0 ∧ ‖nL‖ = 1) ↔
      ‖minNormTwoPlaneSol W V f 0‖ ≤ 1) ∧
    (inner ℝ W V = 0 → W ≠ 0 → ‖minNormTwoPlaneSol W V f 0‖ = |f| / ‖W‖) := by
  have hWV : cross3 W V ≠ 0 := by
    rw [cross3_antisymm]
    exact neg_ne_zero.mpr hVW
  set Vtilde := minNormTwoPlaneSol W V f 0
  set Wtilde := cross3 V W
  constructor
  · constructor
    · rintro ⟨nL, hW, hV, hnL⟩
      have hle := minNormTwoPlaneSol_norm_le hWV hW hV
      linarith
    · intro hle
      have hWtilde_pos : 0 < ‖Wtilde‖ := norm_pos_iff.mpr hVW
      have hnonneg : 0 ≤ 1 - ‖Vtilde‖ ^ 2 := by
        nlinarith [norm_nonneg Vtilde]
      set t := Real.sqrt (1 - ‖Vtilde‖ ^ 2) / ‖Wtilde‖
      refine ⟨Vtilde + t • Wtilde, ?_, ?_, ?_⟩
      · exact ((algo1_step2_param hVW).mpr ⟨t, rfl⟩).1
      · exact ((algo1_step2_param hVW).mpr ⟨t, rfl⟩).2
      · have horth : inner ℝ Wtilde Vtilde = 0 := by
          rw [real_inner_comm, show Wtilde = -cross3 W V from cross3_antisymm V W,
            inner_neg_right, inner_minNormTwoPlaneSol_cross3, neg_zero]
        have hsq : ‖Vtilde + t • Wtilde‖ ^ 2 = 1 := by
          rw [algo1_step2_quadratic, horth, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq]
          have ht2 : ‖Wtilde‖ ^ 2 * t ^ 2 = 1 - ‖Vtilde‖ ^ 2 := by
            dsimp only [t]
            rw [div_pow, Real.sq_sqrt hnonneg]
            have hne : ‖Wtilde‖ ^ 2 ≠ 0 := by positivity
            field_simp [hne]
          linarith
        nlinarith [norm_nonneg (Vtilde + t • Wtilde)]
  · intro hWV0 hW0
    have hV0 : V ≠ 0 := by
      intro hV
      apply hVW
      change cross3 V W = 0
      rw [hV]
      ext i
      fin_cases i <;> simp
    have hlag : ‖cross3 W V‖ ^ 2 = ‖W‖ ^ 2 * ‖V‖ ^ 2 := by
      have h := norm_cross3_sq_add_inner_sq W V
      rw [hWV0, zero_pow two_ne_zero, add_zero] at h
      exact h
    have hV2 : ‖V‖ ^ 2 ≠ 0 := by positivity
    have hW2 : ‖W‖ ^ 2 ≠ 0 := by positivity
    have hsol : Vtilde = (f / ‖W‖ ^ 2) • W := by
      rw [show Vtilde = minNormTwoPlaneSol W V f 0 from rfl, minNormTwoPlaneSol_def,
        hWV0, hlag]
      simp only [zero_mul, mul_zero, sub_zero, zero_div, zero_smul, add_zero]
      congr 1
      field_simp [hV2, hW2]
    rw [hsol, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖W‖)]
    have hWpos : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr hW0
    field_simp [hWpos]

/-- Tilt angle `θ_L = -arcsin(n_L,2)` extracted from a lens unit normal `n_L`. -/
def tiltAngleFromNormal (nL : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Real.arcsin (nL 1)

/-- Definitional unfolding of `tiltAngleFromNormal`. -/
theorem tiltAngleFromNormal_def (nL : EuclideanSpace ℝ (Fin 3)) :
    tiltAngleFromNormal nL = -Real.arcsin (nL 1) := rfl

/-- Swing angle `φ_L = -arcsin(n_L,1 / cos θ_L)` extracted from a lens unit normal `n_L`. -/
def swingAngleFromNormal (nL : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -Real.arcsin (nL 0 / Real.cos (tiltAngleFromNormal nL))

/-- Definitional unfolding of `swingAngleFromNormal`. -/
theorem swingAngleFromNormal_def (nL : EuclideanSpace ℝ (Fin 3)) :
    swingAngleFromNormal nL = -Real.arcsin (nL 0 / Real.cos (tiltAngleFromNormal nL)) := rfl

/-- Angle extraction soundness: for any unit vector `n_L` with `0 < n_L 2`, the extracted tilt
and swing angles reconstruct `n_L` via `lensNormal`. -/
theorem lensNormal_tilt_swing_eq {nL : EuclideanSpace ℝ (Fin 3)}
    (hn : ‖nL‖ = 1) (hz : 0 < nL 2) :
    lensNormal (tiltAngleFromNormal nL) (swingAngleFromNormal nL) = nL := by
  have hsq : nL 0 ^ 2 + nL 1 ^ 2 + nL 2 ^ 2 = 1 := by
    have h := norm_sq_euclid3 nL
    rw [hn, one_pow] at h
    linarith
  have h1_Icc : -1 ≤ nL 1 ∧ nL 1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (nL 0), sq_nonneg (nL 2), sq_nonneg (nL 1 + 1),
      sq_nonneg (nL 1 - 1)]
  have hcos_θ : Real.cos (tiltAngleFromNormal nL) = Real.sqrt (1 - nL 1 ^ 2) := by
    rw [tiltAngleFromNormal_def, Real.cos_neg, Real.cos_arcsin]
  have h1sub_pos : 0 < 1 - nL 1 ^ 2 := by
    nlinarith [sq_nonneg (nL 0), sq_pos_of_pos hz]
  have hcos_θ_pos : 0 < Real.cos (tiltAngleFromNormal nL) := by
    rw [hcos_θ]
    exact Real.sqrt_pos.mpr h1sub_pos
  have hcos_θ_ne : Real.cos (tiltAngleFromNormal nL) ≠ 0 := ne_of_gt hcos_θ_pos
  have hcos_θ_sq : Real.cos (tiltAngleFromNormal nL) ^ 2 = 1 - nL 1 ^ 2 := by
    rw [hcos_θ, Real.sq_sqrt (le_of_lt h1sub_pos)]
  have hratio_sq : (nL 0 / Real.cos (tiltAngleFromNormal nL)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hcos_θ_pos), hcos_θ_sq]
    nlinarith [sq_nonneg (nL 2)]
  have hratio_Icc : -1 ≤ nL 0 / Real.cos (tiltAngleFromNormal nL) ∧
      nL 0 / Real.cos (tiltAngleFromNormal nL) ≤ 1 := by
    set r := nL 0 / Real.cos (tiltAngleFromNormal nL)
    constructor <;> nlinarith [sq_nonneg (r + 1), sq_nonneg (r - 1)]
  have hsin_θ : Real.sin (tiltAngleFromNormal nL) = -nL 1 := by
    rw [tiltAngleFromNormal_def, Real.sin_neg, Real.sin_arcsin h1_Icc.1 h1_Icc.2]
  have hsin_φ : Real.sin (swingAngleFromNormal nL) =
      -(nL 0 / Real.cos (tiltAngleFromNormal nL)) := by
    rw [swingAngleFromNormal_def, Real.sin_neg, Real.sin_arcsin hratio_Icc.1 hratio_Icc.2]
  have hcos_φ : Real.cos (swingAngleFromNormal nL) =
      Real.sqrt (1 - (nL 0 / Real.cos (tiltAngleFromNormal nL)) ^ 2) := by
    rw [swingAngleFromNormal_def, Real.cos_neg, Real.cos_arcsin]
  have h0 : lensNormal (tiltAngleFromNormal nL) (swingAngleFromNormal nL) 0 = nL 0 := by
    rw [lensNormal_apply_zero, hsin_φ, neg_neg, div_mul_cancel₀ (nL 0) hcos_θ_ne]
  have h1 : lensNormal (tiltAngleFromNormal nL) (swingAngleFromNormal nL) 1 = nL 1 := by
    rw [lensNormal_apply_one, hsin_θ, neg_neg]
  have h2 : lensNormal (tiltAngleFromNormal nL) (swingAngleFromNormal nL) 2 = nL 2 := by
    rw [lensNormal_apply_two, hcos_φ]
    have hinside : 1 - (nL 0 / Real.cos (tiltAngleFromNormal nL)) ^ 2 =
        (nL 2 / Real.cos (tiltAngleFromNormal nL)) ^ 2 := by
      rw [div_pow, div_pow, hcos_θ_sq]
      field_simp [ne_of_gt h1sub_pos]
      linarith
    rw [hinside, Real.sqrt_sq (div_nonneg (le_of_lt hz) (le_of_lt hcos_θ_pos)),
      div_mul_cancel₀ (nL 2) hcos_θ_ne]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Minimum-norm point `U` on the Scheimpflug line `LP ∩ SFP` in Algorithm 1, Step 3. -/
def scheimpflugBase (nL nSF W : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  minNormTwoPlaneSol nL nSF 0 (inner ℝ W nSF)

/-- Definitional unfolding of `scheimpflugBase`. -/
theorem scheimpflugBase_def (nL nSF W : EuclideanSpace ℝ (Fin 3)) :
    scheimpflugBase nL nSF W = minNormTwoPlaneSol nL nSF 0 (inner ℝ W nSF) := rfl

/-- Algorithm 1, Step 3: when `W ∈ SFP` and `n_L × n_SF ≠ 0`, `scheimpflugBase nL nSF W` lies
on the Scheimpflug line `LP ∩ SFP`. -/
theorem algo1_step3 {nL nSF Y W : EuclideanSpace ℝ (Fin 3)}
    (hW : W ∈ sharpFocusPlane Y nSF) (hcross : cross3 nL nSF ≠ 0) :
    scheimpflugBase nL nSF W ∈ lensPlane nL ∩ sharpFocusPlane Y nSF := by
  simp only [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] at hW
  refine ⟨?_, ?_⟩
  · rw [mem_lensPlane_iff, scheimpflugBase_def, inner_minNormTwoPlaneSol_left hcross]
  · rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero, scheimpflugBase_def,
      inner_minNormTwoPlaneSol_right hcross, hW]

/-- Third coordinate `S_3` of the sensor center placing `U` on the sensor plane `SP` in
Algorithm 1, Step 4. -/
def sensorCenterZ (nS U : EuclideanSpace ℝ (Fin 3)) (s₁ s₂ : ℝ) : ℝ :=
  (inner ℝ U nS - s₁ * nS 0 - s₂ * nS 1) / nS 2

/-- Definitional unfolding of `sensorCenterZ`. -/
theorem sensorCenterZ_def (nS U : EuclideanSpace ℝ (Fin 3)) (s₁ s₂ : ℝ) :
    sensorCenterZ nS U s₁ s₂ = (inner ℝ U nS - s₁ * nS 0 - s₂ * nS 1) / nS 2 := rfl

/-- Algorithm 1, Step 4: when `n_S,3 ≠ 0`, choosing `S = (s₁, s₂, sensorCenterZ nS U s₁ s₂)ᵀ`
places `U` on the sensor plane `SP`. -/
theorem algo1_step4 {nS U : EuclideanSpace ℝ (Fin 3)} {s₁ s₂ : ℝ} (hnS2 : nS 2 ≠ 0) :
    U ∈ sensorPlane (vec3 s₁ s₂ (sensorCenterZ nS U s₁ s₂)) nS := by
  rw [mem_sensorPlane_iff, inner_sub_left, sub_eq_zero,
    inner_euclid3 (vec3 s₁ s₂ (sensorCenterZ nS U s₁ s₂)) nS]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, sensorCenterZ_def]
  field_simp [hnS2]
  ring

/-- End-to-end soundness of Algorithm 1: any lens normal `n_L` and sensor center `S` produced by
Steps 1–4 bring the entire prescribed sharp focus plane `SFP` into exact conjugate focus with
the sensor plane `SP`, and map every point of `SFP \ FFP` onto `SP` under `thinLensConjugate`. -/
theorem algo1_soundness {f : ℝ} {nS nSF Y W V nL U S : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hcross : cross3 nSF nS ≠ 0)
    (hW : W ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF)
    (hV : V = cross3 nSF nS)
    (hstep2_W : inner ℝ W nL = f) (hstep2_V : inner ℝ V nL = 0)
    (hU : U ∈ lensPlane nL ∩ sharpFocusPlane Y nSF)
    (hS : U ∈ sensorPlane S nS) :
    sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL ∧
    ∀ X ∈ sharpFocusPlane Y nSF, X ∉ frontFocalPlane f nL →
      thinLensConjugate f nL X ∈ sensorPlane S nS := by
  rcases hW with ⟨hW_PSLP, hW_SFP⟩
  rcases hU with ⟨hU_LP, hU_SFP⟩
  simp only [mem_parallelSensorLensPlane_iff, mem_sharpFocusPlane_iff, mem_lensPlane_iff,
    mem_sensorPlane_iff, inner_sub_left, sub_eq_zero] at hW_PSLP hW_SFP hU_LP hU_SFP hS
  have hUnS : inner ℝ U nS ≠ 0 := by
    intro hU0
    have hU_in : U ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF :=
      ⟨hU0, by rw [mem_sharpFocusPlane_iff, inner_sub_left, hU_SFP, sub_self]⟩
    have hW_in : W ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF :=
      ⟨hW_PSLP, by rw [mem_sharpFocusPlane_iff, inner_sub_left, hW_SFP, sub_self]⟩
    have hpar := algo1_step1 (Y := Y) hcross
    have hU_p : ∃ t : ℝ, U = hingeLineBase nS nSF Y + t • hingeLineDir nSF nS :=
      (Set.ext_iff.mp hpar U).mp hU_in
    have hW_p : ∃ t : ℝ, W = hingeLineBase nS nSF Y + t • hingeLineDir nSF nS :=
      (Set.ext_iff.mp hpar W).mp hW_in
    rcases hU_p with ⟨tU, rfl⟩
    rcases hW_p with ⟨tW, hWeq⟩
    have hdiff : hingeLineBase nS nSF Y + tU • hingeLineDir nSF nS =
        W + (tU - tW) • hingeLineDir nSF nS := by
      rw [hWeq, add_assoc, ← add_smul, add_sub_cancel]
    have hU_nL : inner ℝ (hingeLineBase nS nSF Y + tU • hingeLineDir nSF nS) nL = f := by
      rw [hdiff, inner_add_left, real_inner_smul_left, hstep2_W, hingeLineDir_def, ← hV, hstep2_V,
        mul_zero, add_zero]
    rw [hU_LP] at hU_nL
    exact hf hU_nL.symm
  have hSnS : inner ℝ S nS = inner ℝ U nS := hS.symm
  have hSnS_ne : inner ℝ S nS ≠ 0 := by rw [hSnS]; exact hUnS
  -- Show that `f • nS + ⟨S, nS⟩ • nL` is a nonzero scalar multiple of `nSF`.
  set nC : EuclideanSpace ℝ (Fin 3) := f • nS + inner ℝ S nS • nL
  have hnC_V : inner ℝ V nC = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hstep2_V, hV,
      real_inner_comm, inner_cross3_right]
    ring
  have hnC_WU : inner ℝ (W - U) nC = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hW_PSLP, hstep2_W, hU_LP, hSnS]
    ring
  have hnSF_V : inner ℝ V nSF = 0 := by
    rw [hV, real_inner_comm, inner_cross3_left]
  have hnSF_WU : inner ℝ (W - U) nSF = 0 := by
    rw [inner_sub_left, hW_SFP, hU_SFP, sub_self]
  -- `V` and `W - U` are linearly independent: `⟨W - U, nS⟩ = -⟨U, nS⟩ ≠ 0` while `⟨V, nS⟩ = 0`.
  have hV_WU_ne : cross3 V (W - U) ≠ 0 := by
    intro h0
    have hVnS : inner ℝ V nS = 0 := by
      rw [hV, real_inner_comm, inner_cross3_right]
    have hVne : V ≠ 0 := by rw [hV]; exact hcross
    obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hVne h0
    have hcontra : inner ℝ (W - U) nS = 0 := by
      rw [hc, real_inner_smul_left, hVnS, mul_zero]
    rw [inner_sub_left, hW_PSLP, zero_sub, neg_eq_zero] at hcontra
    exact hUnS hcontra
  -- Both `nSF` and `nC` are orthogonal to `V` and `W - U`, hence collinear with `V × (W - U)`.
  have hnSF_col : cross3 (cross3 V (W - U)) nSF = 0 := by
    rw [cross3_antisymm, cross3_cross3, real_inner_comm (W - U) nSF, real_inner_comm V nSF,
      hnSF_WU, hnSF_V, zero_smul, zero_smul, sub_zero, neg_zero]
  have hnC_col : cross3 (cross3 V (W - U)) nC = 0 := by
    rw [cross3_antisymm, cross3_cross3, real_inner_comm (W - U) nC, real_inner_comm V nC,
      hnC_WU, hnC_V, zero_smul, zero_smul, sub_zero, neg_zero]
  obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_cross3_eq_zero hV_WU_ne hnSF_col
  obtain ⟨c₂, hc₂⟩ := exists_smul_eq_of_cross3_eq_zero hV_WU_ne hnC_col
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    apply hcross
    rw [hc₁, h0, zero_smul]
    ext i
    fin_cases i <;> simp
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    have hnC0 : nC = 0 := by rw [hc₂, h0, zero_smul]
    have hW0 : inner ℝ W nC = 0 := by rw [hnC0, inner_zero_right]
    rw [show nC = f • nS + inner ℝ S nS • nL from rfl, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hW_PSLP, hstep2_W, mul_zero, zero_add] at hW0
    exact (mul_eq_zero.mp hW0).elim hSnS_ne hf
  have hratio : nC = (c₂ / c₁) • nSF := by
    rw [hc₂, hc₁, smul_smul, div_mul_cancel₀ _ hc₁_ne]
  have hratio_ne : c₂ / c₁ ≠ 0 := div_ne_zero hc₂_ne hc₁_ne
  have hplane : sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL := by
    ext X
    rw [mem_sharpFocusPlane_iff, mem_conjugateFocusPlane_iff]
    have hrew : f * inner ℝ X nS + inner ℝ S nS * (inner ℝ X nL - f) =
        inner ℝ (X - W) nC := by
      rw [inner_sub_left, show nC = f • nS + inner ℝ S nS • nL from rfl,
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hW_PSLP, hstep2_W]
      ring
    rw [hrew, hratio, real_inner_smul_right, mul_eq_zero]
    have hXWY : inner ℝ (X - W) nSF = inner ℝ (X - Y) nSF := by
      rw [inner_sub_left, inner_sub_left, hW_SFP]
    rw [hXWY]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hratio_ne⟩
  refine ⟨hplane, ?_⟩
  intro X hX hnotF
  rw [mem_frontFocalPlane_iff, sub_eq_zero] at hnotF
  rw [thinLensConjugate_mem_sensorPlane_iff hnotF, ← hplane]
  exact hX

/-- Three non-collinear points `X₀, X₁, X₂` uniquely determine the sharp focus plane passing
through them (`nSF ≠ 0`). -/
theorem sharpFocusPlane_eq_of_noncollinear {Y nSF X₀ X₁ X₂ : EuclideanSpace ℝ (Fin 3)}
    (hnSF : nSF ≠ 0) (hcross : cross3 (X₁ - X₀) (X₂ - X₀) ≠ 0)
    (h₀ : X₀ ∈ sharpFocusPlane Y nSF) (h₁ : X₁ ∈ sharpFocusPlane Y nSF)
    (h₂ : X₂ ∈ sharpFocusPlane Y nSF) :
    sharpFocusPlane Y nSF = sharpFocusPlane X₀ (cross3 (X₁ - X₀) (X₂ - X₀)) := by
  simp only [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] at h₀ h₁ h₂
  set v₁ := X₁ - X₀
  set v₂ := X₂ - X₀
  have hv₁ : inner ℝ v₁ nSF = 0 := by dsimp [v₁]; rw [inner_sub_left, h₁, h₀, sub_self]
  have hv₂ : inner ℝ v₂ nSF = 0 := by dsimp [v₂]; rw [inner_sub_left, h₂, h₀, sub_self]
  have hcol : cross3 (cross3 v₁ v₂) nSF = 0 := by
    rw [cross3_antisymm, cross3_cross3, real_inner_comm v₂ nSF, real_inner_comm v₁ nSF,
      hv₂, hv₁, zero_smul, zero_smul, sub_zero, neg_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hcross hcol
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hnSF
    rw [hc, h0, zero_smul]
  ext X
  simp only [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero]
  have hdiff : inner ℝ (X - X₀) nSF = c * inner ℝ (X - X₀) (cross3 v₁ v₂) := by
    rw [hc, real_inner_smul_right]
  have hswap : inner ℝ X nSF - inner ℝ Y nSF = inner ℝ (X - X₀) nSF := by
    rw [inner_sub_left, h₀]
  have hswap2 : inner ℝ X (cross3 v₁ v₂) - inner ℝ X₀ (cross3 v₁ v₂) =
      inner ℝ (X - X₀) (cross3 v₁ v₂) := (inner_sub_left X X₀ _).symm
  rw [← sub_eq_zero, hswap, hdiff, ← sub_eq_zero (a := inner ℝ X (cross3 v₁ v₂)), hswap2,
    mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc_ne, fun h ↦ Or.inr h⟩

/-- Centroid `(1 / m) • ∑ i, X i` of a nonempty finite point cloud in `ℝ³`. -/
def centroid3 {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / (m : ℝ)) • ∑ i : Fin m, X i

/-- Definitional unfolding of `centroid3`. -/
theorem centroid3_def {m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    centroid3 X = (1 / (m : ℝ)) • ∑ i : Fin m, X i := rfl

/-- Parallel-axis decomposition for the sum of squared orthogonal distances to `sharpFocusPlane Y n`
(`‖n‖ = 1`): the residual decomposes into the centered variance along `n` plus
`m * ⟨centroid3 X - Y, n⟩²`, minimized at `Y = centroid3 X`. -/
theorem sum_sq_inner_sub_eq_centroid {m : ℕ} (hm : m ≠ 0)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (Y n : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin m, (inner ℝ (X i - Y) n) ^ 2 =
      ∑ i : Fin m, (inner ℝ (X i - centroid3 X) n) ^ 2 +
        (m : ℝ) * (inner ℝ (centroid3 X - Y) n) ^ 2 := by
  set Xbar := centroid3 X
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hsum_zero : ∑ i : Fin m, inner ℝ (X i - Xbar) n = 0 := by
    simp only [inner_sub_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← sum_inner]
    have hXbar : (m : ℝ) * inner ℝ Xbar n = inner ℝ (∑ i : Fin m, X i) n := by
      rw [show Xbar = centroid3 X from rfl, centroid3_def, real_inner_smul_left]
      field_simp [hmR]
    linarith
  have hexp : ∀ i : Fin m, (inner ℝ (X i - Y) n) ^ 2 =
      (inner ℝ (X i - Xbar) n) ^ 2 +
        2 * inner ℝ (Xbar - Y) n * inner ℝ (X i - Xbar) n +
        (inner ℝ (Xbar - Y) n) ^ 2 := fun i ↦ by
    have hrew : inner ℝ (X i - Y) n = inner ℝ (X i - Xbar) n + inner ℝ (Xbar - Y) n := by
      rw [← inner_add_left, show X i - Xbar + (Xbar - Y) = X i - Y by abel]
    rw [hrew]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Existence of a best-fitting unit normal `n ∈ S²` minimizing the sum of squared orthogonal
distances from `X` to `sharpFocusPlane (centroid3 X) n`. -/
theorem exists_unitNormal_minimizing_sum_sq_orth_dist {m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    ∃ n₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∑ i : Fin m, (inner ℝ (X i - centroid3 X) n₀) ^ 2 ≤
          ∑ i : Fin m, (inner ℝ (X i - centroid3 X) n) ^ 2 := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty := by
    refine ⟨vec3 0 0 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖vec3 0 0 1‖ ^ 2 = 1 := by rw [norm_vec3_sq]; norm_num
    nlinarith [norm_nonneg (vec3 0 0 1)]
  have hcont : Continuous
      (fun n : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin m, (inner ℝ (X i - centroid3 X) n) ^ 2) := by
    fun_prop
  exact hcomp.exists_isMinOn hne hcont.continuousOn

/-- End-to-end Algorithm 1 pipeline: starting from `n_S`, `n_SF`, `Y`, `f`, and sensor coordinates
`(s₁, s₂)`, when `hingeLineBase` and `hingeLineDir` satisfy the Step-2 unit-norm feasibility
bound and `|⟨Y, n_SF⟩| ≠ ‖n_SF‖ * |f|` (so `SFP ≠ FFP`), Algorithm 1 constructs a unit lens
normal `n_L` and sensor center `S` bringing `sharpFocusPlane Y n_SF` into conjugate focus with
`sensorPlane S n_S`. -/
theorem algo1_pipeline_soundness {f s₁ s₂ : ℝ} {nS nSF Y : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hnS2 : nS 2 ≠ 0) (hcrossSF : cross3 nSF nS ≠ 0)
    (hVW : cross3 (hingeLineDir nSF nS) (hingeLineBase nS nSF Y) ≠ 0)
    (hnorm : ‖minNormTwoPlaneSol (hingeLineBase nS nSF Y) (hingeLineDir nSF nS) f 0‖ ≤ 1)
    (hdist : |inner ℝ Y nSF| ≠ ‖nSF‖ * |f|) :
    ∃ nL : EuclideanSpace ℝ (Fin 3), ‖nL‖ = 1 ∧
      let W := hingeLineBase nS nSF Y
      let U := scheimpflugBase nL nSF W
      let S := vec3 s₁ s₂ (sensorCenterZ nS U s₁ s₂)
      sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL ∧
      ∀ X ∈ sharpFocusPlane Y nSF, X ∉ frontFocalPlane f nL →
        thinLensConjugate f nL X ∈ sensorPlane S nS := by
  set W := hingeLineBase nS nSF Y
  set V := hingeLineDir nSF nS
  obtain ⟨nL, hW_nL, hV_nL, hnL⟩ := (algo1_step2_exists_unit hVW).1.mpr hnorm
  have hW_nL' : inner ℝ W nL = f := by rwa [real_inner_comm]
  have hV_nL' : inner ℝ V nL = 0 := by rwa [real_inner_comm]
  have hcrossSF' : cross3 nS nSF ≠ 0 := by rw [cross3_antisymm]; exact neg_ne_zero.mpr hcrossSF
  have hW_mem : W ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF := by
    refine ⟨?_, ?_⟩
    · dsimp only [W]
      rw [mem_parallelSensorLensPlane_iff, hingeLineBase_def,
        inner_minNormTwoPlaneSol_left hcrossSF' 0 (inner ℝ Y nSF)]
    · dsimp only [W]
      rw [mem_sharpFocusPlane_iff, inner_sub_left, hingeLineBase_def,
        inner_minNormTwoPlaneSol_right hcrossSF' 0 (inner ℝ Y nSF), sub_self]
  have hcrossL : cross3 nL nSF ≠ 0 := by
    intro h0
    have hnL_ne : nL ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnL; norm_num at hnL
    obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hnL_ne h0
    have hnSF_norm : ‖nSF‖ = |c| := by rw [hc, norm_smul, Real.norm_eq_abs, hnL, mul_one]
    have hW_SFP : inner ℝ W nSF = inner ℝ Y nSF := by
      have hm := hW_mem.2
      rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] at hm
      exact hm
    have hYeq : inner ℝ Y nSF = c * f := by rw [← hW_SFP, hc, real_inner_smul_right, hW_nL']
    apply hdist
    rw [hYeq, hnSF_norm, abs_mul]
  have hU_mem := algo1_step3 hW_mem.2 hcrossL
  have hS_mem := algo1_step4 (U := scheimpflugBase nL nSF W) (s₁ := s₁) (s₂ := s₂) hnS2
  exact ⟨nL, hnL, algo1_soundness hf hcrossSF hW_mem rfl hW_nL' hV_nL' hU_mem hS_mem⟩

end ScheimpflugHinge

end Papers.arxiv_1102_0048.ViewCamera

end
