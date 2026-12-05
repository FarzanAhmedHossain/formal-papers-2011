module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.TiltEnumeration3D

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tetrahedron Finite Enumeration and Global Minimum Attainment in 3D

Formalization of the two-pair linear solver and 7-candidate tetrahedron reduction of Section
3.4.2 for the 3D tilt-and-swing depth of field problem:
* Closed-form `2 × 2` planar linear solver (`twoPairDet`, `solveTwoPairNormal`) computing the
  lens normal `n_L` for `edge-edge` and `face-vertex` contacts (`solveTwoPairNormal_sound`,
  `solveTwoPairNormal_unique`).
* Non-coplanarity criterion `IsNonCoplanar4`, affine independence, determinant nonvanishing for
  realizable `edge-edge` and `face-vertex` contacts, and a witness
  `skew_parallel_proj_inconsistent` for skew edges with parallel perspective projections.
* The 7-candidate tetrahedron theorem (`tetrahedron_local_min_is_edge_edge_or_face_vertex`,
  `tetrahedronCandidates`, `card_tetrahedronCandidates_le`,
  `tetrahedron_local_min_mem_seven_candidates`) and global minimum attainment on the closed front
  hemisphere (`exists_globalMin_profileN3D`).

## Main declarations (in `Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D`)

* `twoPairDet`, `solveTwoPairNormal`, `solveTwoPairNormal_norm_and_pos`,
  `solveTwoPairNormal_sound`, `solveTwoPairNormal_unique`.
* `IsNonCoplanar4`, `affine_rel_eq_zero_of_isNonCoplanar4`,
  `edge_edge_det_ne_zero_of_consistent`, `face_vertex_det_ne_zero_of_consistent`,
  `skew_parallel_proj_inconsistent`, `line_dist_ge_plane_dist`.
* `tetrahedron_local_min_is_edge_edge_or_face_vertex`, `tetrahedronCandidates`,
  `card_tetrahedronCandidates_le`, `tetrahedron_local_min_mem_seven_candidates`,
  `exists_globalMin_profileN3D`.

## Source correspondence

* Section 3.4.2, Eq. (21) (`egpaper_for_review.tex`, lines 691–719): reduction of a non-coplanar
  tetrahedron to at most 7 `edge-edge` (3 pairs) and `face-vertex` (4 faces) candidate
  configurations, and global attainment over the front-facing hemisphere.

## Formalization notes

* When two skew edges of a non-coplanar tetrahedron have parallel perspective projections
  (`twoPairDet = 0`), the `edge-edge` equal-depth system is inconsistent
  (`skew_parallel_proj_inconsistent`), whereas every realizable `edge-edge` or `face-vertex`
  contact has `twoPairDet ≠ 0` (`edge_edge_det_ne_zero_of_consistent`,
  `face_vertex_det_ne_zero_of_consistent`).
* The 7-candidate reduction (`tetrahedron_local_min_mem_seven_candidates`,
  `exists_globalMin_profileN3D`) assumes the triple plane-distance bound `hplane` (exceeding `f`)
  and conditions candidate membership on the interior front-hemisphere guard `0 < ns 2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

open Papers.arxiv_1102_0048.ViewCamera
open scoped Matrix RealInnerProductSpace

section TetrahedronEnumeration

/-- Determinant of the `2 × 2` `(n_L,0, n_L,1)`-system associated with two equal-depth edge
constraints `(i₁, j₁)` and `(i₂, j₂)`: `w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0`. -/
def twoPairDet (Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  edgeConstraintVec Xᵢ₁ Xⱼ₁ 0 * edgeConstraintVec Xᵢ₂ Xⱼ₂ 1 -
    edgeConstraintVec Xᵢ₁ Xⱼ₁ 1 * edgeConstraintVec Xᵢ₂ Xⱼ₂ 0

/-- Definitional unfolding of `twoPairDet`. -/
theorem twoPairDet_def (Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)) :
    twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ =
      edgeConstraintVec Xᵢ₁ Xⱼ₁ 0 * edgeConstraintVec Xᵢ₂ Xⱼ₂ 1 -
        edgeConstraintVec Xᵢ₁ Xⱼ₁ 1 * edgeConstraintVec Xᵢ₂ Xⱼ₂ 0 := rfl

/-- Unit lens normal `n_L` with `0 ≤ n_L 2` solving the `2 × 2` planar system
`edgeConstraintVec Xᵢ₁ Xⱼ₁ · n_L = f / Xᵢ₁ 2 - f / Xⱼ₁ 2` and
`edgeConstraintVec Xᵢ₂ Xⱼ₂ · n_L = f / Xᵢ₂ 2 - f / Xⱼ₂ 2` (`n_L 2 = √(1 - u₀² - u₁²)`). -/
def solveTwoPairNormal (f : ℝ) (Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let w₁ := edgeConstraintVec Xᵢ₁ Xⱼ₁
  let w₂ := edgeConstraintVec Xᵢ₂ Xⱼ₂
  let r₁ := f / Xᵢ₁ 2 - f / Xⱼ₁ 2
  let r₂ := f / Xᵢ₂ 2 - f / Xⱼ₂ 2
  let det := twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
  let u₀ := (r₁ * w₂ 1 - r₂ * w₁ 1) / det
  let u₁ := (w₁ 0 * r₂ - w₂ 0 * r₁) / det
  vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2))

/-- Definitional unfolding of `solveTwoPairNormal`. -/
theorem solveTwoPairNormal_def (f : ℝ) (Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)) :
    solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ =
      let w₁ := edgeConstraintVec Xᵢ₁ Xⱼ₁
      let w₂ := edgeConstraintVec Xᵢ₂ Xⱼ₂
      let r₁ := f / Xᵢ₁ 2 - f / Xⱼ₁ 2
      let r₂ := f / Xᵢ₂ 2 - f / Xⱼ₂ 2
      let det := twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
      let u₀ := (r₁ * w₂ 1 - r₂ * w₁ 1) / det
      let u₁ := (w₁ 0 * r₂ - w₂ 0 * r₁) / det
      vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2)) := rfl

/-- When the planar solution `(u₀, u₁)` lies strictly inside the unit disk `u₀² + u₁² < 1`,
`solveTwoPairNormal` has unit Euclidean norm and strictly positive third coordinate. -/
theorem solveTwoPairNormal_norm_and_pos {f : ℝ} {Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)}
    (hsub : solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ 0 ^ 2 +
      solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ 1 ^ 2 < 1) :
    ‖solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂‖ = 1 ∧
      0 < solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ 2 := by
  set n := solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
  have h01 : n 0 ^ 2 + n 1 ^ 2 < 1 := hsub
  have hnonneg : 0 ≤ 1 - n 0 ^ 2 - n 1 ^ 2 := by linarith
  have h2_pos : 0 < Real.sqrt (1 - n 0 ^ 2 - n 1 ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hn_eq : n = vec3 (n 0) (n 1) (Real.sqrt (1 - n 0 ^ 2 - n 1 ^ 2)) := by
    ext k; fin_cases k <;> rfl
  have hnorm_sq : ‖n‖ ^ 2 = 1 := by
    rw [hn_eq, norm_vec3_sq, Real.sq_sqrt hnonneg]; ring
  exact ⟨by nlinarith [norm_nonneg n], h2_pos⟩

private lemma twoPair_linear_rel {f : ℝ} {nL Xᵢ Xⱼ : EuclideanSpace ℝ (Fin 3)}
    (hXᵢ2 : Xᵢ 2 ≠ 0) (hXⱼ2 : Xⱼ 2 ≠ 0) :
    depthLambda f nL Xᵢ = depthLambda f nL Xⱼ ↔
      edgeConstraintVec Xᵢ Xⱼ 0 * nL 0 + edgeConstraintVec Xᵢ Xⱼ 1 * nL 1 =
        f / Xᵢ 2 - f / Xⱼ 2 := by
  have hsub := depthLambda_sub_depthLambda_eq f nL Xᵢ Xⱼ
  rw [inner_euclid3, edgeConstraintVec_apply_two hXᵢ2 hXⱼ2, zero_mul, add_zero] at hsub
  constructor <;> intro h <;> linarith

private lemma solveTwoPair_cramer {w₁0 w₁1 w₂0 w₂1 r₁ r₂ det u₀ u₁ x₀ x₁ : ℝ}
    (hdet : det = w₁0 * w₂1 - w₁1 * w₂0) (hdet_ne : det ≠ 0)
    (hu₀ : u₀ = (r₁ * w₂1 - r₂ * w₁1) / det) (hu₁ : u₁ = (w₁0 * r₂ - w₂0 * r₁) / det)
    (h₁ : w₁0 * x₀ + w₁1 * x₁ = r₁) (h₂ : w₂0 * x₀ + w₂1 * x₁ = r₂) :
    x₀ = u₀ ∧ x₁ = u₁ := by
  have h0 : x₀ * det = r₁ * w₂1 - r₂ * w₁1 := by
    rw [hdet]; linear_combination w₂1 * h₁ - w₁1 * h₂
  have h1 : x₁ * det = w₁0 * r₂ - w₂0 * r₁ := by
    rw [hdet]; linear_combination w₁0 * h₂ - w₂0 * h₁
  refine ⟨?_, ?_⟩
  · rw [hu₀]; field_simp [hdet_ne]; linarith
  · rw [hu₁]; field_simp [hdet_ne]; linarith

/-- Soundness of `solveTwoPairNormal`: whenever `twoPairDet ≠ 0` and all four third coordinates
are nonzero, `solveTwoPairNormal` satisfies both equal-depth equations. -/
theorem solveTwoPairNormal_sound {f : ℝ} {Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)}
    (hXᵢ₁ : Xᵢ₁ 2 ≠ 0) (hXⱼ₁ : Xⱼ₁ 2 ≠ 0) (hXᵢ₂ : Xᵢ₂ 2 ≠ 0) (hXⱼ₂ : Xⱼ₂ 2 ≠ 0)
    (hdet : twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ ≠ 0) :
    depthLambda f (solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂) Xᵢ₁ =
      depthLambda f (solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂) Xⱼ₁ ∧
    depthLambda f (solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂) Xᵢ₂ =
      depthLambda f (solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂) Xⱼ₂ := by
  set w₁ := edgeConstraintVec Xᵢ₁ Xⱼ₁; set w₂ := edgeConstraintVec Xᵢ₂ Xⱼ₂
  set r₁ := f / Xᵢ₁ 2 - f / Xⱼ₁ 2; set r₂ := f / Xᵢ₂ 2 - f / Xⱼ₂ 2
  set det := twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
  set u₀ := (r₁ * w₂ 1 - r₂ * w₁ 1) / det; set u₁ := (w₁ 0 * r₂ - w₂ 0 * r₁) / det
  have hdet_eq : det = w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 := twoPairDet_def Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
  rw [twoPair_linear_rel hXᵢ₁ hXⱼ₁, twoPair_linear_rel hXᵢ₂ hXⱼ₂]
  have h0 : solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ 0 = u₀ := rfl
  have h1 : solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ 1 = u₁ := rfl
  rw [h0, h1]
  change w₁ 0 * u₀ + w₁ 1 * u₁ = r₁ ∧ w₂ 0 * u₀ + w₂ 1 * u₁ = r₂
  dsimp only [u₀, u₁]
  constructor <;> (field_simp [hdet]; rw [hdet_eq]; ring)

/-- Uniqueness of `solveTwoPairNormal`: any unit vector `n_L` with `0 ≤ n_L 2` satisfying both
equal-depth equations when `twoPairDet ≠ 0` equals `solveTwoPairNormal`. -/
theorem solveTwoPairNormal_unique {f : ℝ} {nL Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)}
    (hXᵢ₁ : Xᵢ₁ 2 ≠ 0) (hXⱼ₁ : Xⱼ₁ 2 ≠ 0) (hXᵢ₂ : Xᵢ₂ 2 ≠ 0) (hXⱼ₂ : Xⱼ₂ 2 ≠ 0)
    (hdet : twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ ≠ 0) (hnL : ‖nL‖ = 1) (hnL2 : 0 ≤ nL 2)
    (heq₁ : depthLambda f nL Xᵢ₁ = depthLambda f nL Xⱼ₁)
    (heq₂ : depthLambda f nL Xᵢ₂ = depthLambda f nL Xⱼ₂) :
    nL = solveTwoPairNormal f Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ := by
  set w₁ := edgeConstraintVec Xᵢ₁ Xⱼ₁; set w₂ := edgeConstraintVec Xᵢ₂ Xⱼ₂
  set r₁ := f / Xᵢ₁ 2 - f / Xⱼ₁ 2; set r₂ := f / Xᵢ₂ 2 - f / Xⱼ₂ 2
  set det := twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂
  set u₀ := (r₁ * w₂ 1 - r₂ * w₁ 1) / det; set u₁ := (w₁ 0 * r₂ - w₂ 0 * r₁) / det
  have h1 := (twoPair_linear_rel hXᵢ₁ hXⱼ₁).mp heq₁
  have h2 := (twoPair_linear_rel hXᵢ₂ hXⱼ₂).mp heq₂
  obtain ⟨hnL0, hnL1⟩ := solveTwoPair_cramer (twoPairDet_def Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂) hdet rfl rfl h1 h2
  change nL 0 = u₀ at hnL0
  change nL 1 = u₁ at hnL1
  have hnorm_sq : nL 0 ^ 2 + nL 1 ^ 2 + nL 2 ^ 2 = 1 := by
    have h := norm_sq_euclid3 nL; rw [hnL, one_pow] at h; linarith
  have hnL2_eq : nL 2 = Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2) := by
    rw [← Real.sqrt_sq hnL2, show nL 2 ^ 2 = 1 - u₀ ^ 2 - u₁ ^ 2 by rw [← hnL0, ← hnL1]; linarith]
  ext k; fin_cases k
  · exact hnL0
  · exact hnL1
  · exact hnL2_eq

/-- Non-coplanarity of 4 points `X : Fin 4 → ℝ³` via nonvanishing tetrahedron determinant. -/
def IsNonCoplanar4 (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  inner ℝ (X 1 - X 0) (cross3 (X 2 - X 0) (X 3 - X 0)) ≠ 0

/-- Definitional unfolding of `IsNonCoplanar4`. -/
theorem isNonCoplanar4_def (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    IsNonCoplanar4 X ↔ inner ℝ (X 1 - X 0) (cross3 (X 2 - X 0) (X 3 - X 0)) ≠ 0 := Iff.rfl

/-- Affine independence of 4 non-coplanar points: any affine combination summing to zero with
coefficient sum zero must vanish identically. -/
theorem affine_rel_eq_zero_of_isNonCoplanar4 {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : IsNonCoplanar4 X) {c : Fin 4 → ℝ} (hsum0 : ∑ i : Fin 4, c i = 0)
    (hlin : ∑ i : Fin 4, c i • X i = 0) : ∀ i : Fin 4, c i = 0 := by
  have hc0 : c 0 = -(c 1 + c 2 + c 3) := by
    rw [Fin.sum_univ_four] at hsum0; linarith
  have hdiff : c 1 • (X 1 - X 0) + c 2 • (X 2 - X 0) + c 3 • (X 3 - X 0) = 0 := by
    rw [Fin.sum_univ_four, hc0] at hlin
    calc c 1 • (X 1 - X 0) + c 2 • (X 2 - X 0) + c 3 • (X 3 - X 0)
        = -(c 1 + c 2 + c 3) • X 0 + c 1 • X 1 + c 2 • X 2 + c 3 • X 3 := by
            rw [smul_sub, smul_sub, smul_sub, neg_add, neg_add, add_smul, add_smul, neg_smul,
              neg_smul, neg_smul]
            abel
      _ = 0 := hlin
  have hkill : ∀ u v w : EuclideanSpace ℝ (Fin 3), ∀ a b d : ℝ,
      a • u + b • v + d • w = 0 → a * inner ℝ u (cross3 v w) = 0 := fun u v w a b d h ↦ by
    have hdot := congrArg (fun x ↦ inner ℝ x (cross3 v w)) h
    rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_cross3_left,
      inner_cross3_right, mul_zero, mul_zero, add_zero, add_zero] at hdot
    exact hdot
  have h1 : c 1 = 0 := (mul_eq_zero.mp (hkill _ _ _ _ _ _ hdiff)).resolve_right hnc
  have h2 : c 2 = 0 := by
    have hdiff' : c 2 • (X 2 - X 0) + c 3 • (X 3 - X 0) + c 1 • (X 1 - X 0) = 0 := by
      rw [← hdiff]; abel
    have hdot := hkill _ _ _ _ _ _ hdiff'
    have hcyc : inner ℝ (X 2 - X 0) (cross3 (X 3 - X 0) (X 1 - X 0)) =
        inner ℝ (X 1 - X 0) (cross3 (X 2 - X 0) (X 3 - X 0)) := by
      rw [inner_cross3_cyclic, inner_cross3_cyclic]
    exact (mul_eq_zero.mp (hcyc ▸ hdot)).resolve_right hnc
  have h3 : c 3 = 0 := by
    have hdiff' : c 3 • (X 3 - X 0) + c 1 • (X 1 - X 0) + c 2 • (X 2 - X 0) = 0 := by
      rw [← hdiff]; abel
    have hdot := hkill _ _ _ _ _ _ hdiff'
    have hcyc : inner ℝ (X 3 - X 0) (cross3 (X 1 - X 0) (X 2 - X 0)) =
        inner ℝ (X 1 - X 0) (cross3 (X 2 - X 0) (X 3 - X 0)) :=
      inner_cross3_cyclic _ _ _
    exact (mul_eq_zero.mp (hcyc ▸ hdot)).resolve_right hnc
  intro i; fin_cases i
  · change c 0 = 0; rw [hc0, h1, h2, h3]; ring
  · exact h1
  · exact h2
  · exact h3

private lemma pairwise_ne_of_isNonCoplanar4 {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : IsNonCoplanar4 X) : Pairwise fun i j ↦ X i ≠ X j := by
  intro i j hij hEq
  classical
  let c : Fin 4 → ℝ := fun r ↦ (if r = i then 1 else 0) + (if r = j then -1 else 0)
  have hsum : ∑ r : Fin 4, c r = 0 := by
    simp [c, Finset.sum_add_distrib]
  have hlin : ∑ r : Fin 4, c r • X r = 0 := by
    simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_smul, one_smul, hEq, add_neg_cancel]
  have hc := affine_rel_eq_zero_of_isNonCoplanar4 hnc hsum hlin i
  simp [c, hij] at hc

private lemma noncollinear_of_isNonCoplanar4 {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hnc : IsNonCoplanar4 X) {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cross3 (X j - X i) (X k - X i) ≠ 0 := by
  intro h0
  have hne : X j - X i ≠ 0 := sub_ne_zero.mpr (pairwise_ne_of_isNonCoplanar4 hnc hij.symm)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_cross3_eq_zero hne h0
  classical
  let c : Fin 4 → ℝ := fun r ↦
    (if r = i then t - 1 else 0) + (if r = j then -t else 0) + (if r = k then 1 else 0)
  have hsum : ∑ r : Fin 4, c r = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin : ∑ r : Fin 4, c r • X r = 0 := by
    simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, one_smul]
    have hrel : (t - 1) • X i + (-t) • X j + X k = (X k - X i) - t • (X j - X i) := by
      rw [sub_smul, one_smul, neg_smul, smul_sub]
      abel
    rw [hrel, ht, sub_self]
  have hck := affine_rel_eq_zero_of_isNonCoplanar4 hnc hsum hlin k
  simp [c, hik.symm, hjk.symm] at hck

private lemma not_all_inner_eq_of_isNonCoplanar4 {f : ℝ} {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hnc : IsNonCoplanar4 X) (n : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∀ i : Fin 4, inner ℝ (X i) n = f := by
  intro hall
  have h01 : inner ℝ (X 1 - X 0) n = 0 := by rw [inner_sub_left, hall 1, hall 0, sub_self]
  have h02 : inner ℝ (X 2 - X 0) n = 0 := by rw [inner_sub_left, hall 2, hall 0, sub_self]
  have h03 : inner ℝ (X 3 - X 0) n = 0 := by rw [inner_sub_left, hall 3, hall 0, sub_self]
  have hcross23 : cross3 (X 2 - X 0) (X 3 - X 0) ≠ 0 := fun h0 ↦
    hnc (by rw [h0, inner_zero_right])
  have hcol : cross3 (cross3 (X 2 - X 0) (X 3 - X 0)) n = 0 := by
    rw [cross3_antisymm, cross3_cross3, real_inner_comm (X 3 - X 0) n,
      real_inner_comm (X 2 - X 0) n, h03, h02, zero_smul, zero_smul, sub_zero, neg_zero]
  obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hcross23 hcol
  have hc_ne : c ≠ 0 := fun h0 ↦ hf
    (by have := hall 0; rw [hc, h0, zero_smul, inner_zero_right] at this; exact this.symm)
  rw [hc, real_inner_smul_right, mul_eq_zero] at h01
  exact hnc (h01.resolve_left hc_ne)

private lemma not_all_depthLambda_eq_of_isNonCoplanar4 {f : ℝ}
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hf : f ≠ 0) (hnc : IsNonCoplanar4 X)
    (hX2 : ∀ i : Fin 4, X i 2 ≠ 0) (nL : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∀ i j : Fin 4, depthLambda f nL (X i) = depthLambda f nL (X j) := by
  intro hall
  set lam := depthLambda f nL (X 0)
  apply not_all_inner_eq_of_isNonCoplanar4 hf hnc (nL - lam • nS0)
  intro i
  have hi := hall i 0
  rw [depthLambda_def] at hi
  change (inner ℝ (X i) nL - f) / X i 2 = lam at hi
  rw [div_eq_iff (hX2 i)] at hi
  rw [inner_sub_right, real_inner_smul_right, inner_nS0]
  linarith

private lemma twoPairDet_eq_zero_lin_dep {Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ : EuclideanSpace ℝ (Fin 3)}
    (hXᵢ₁ : Xᵢ₁ 2 ≠ 0) (hXⱼ₁ : Xⱼ₁ 2 ≠ 0) (hXᵢ₂ : Xᵢ₂ 2 ≠ 0) (hXⱼ₂ : Xⱼ₂ 2 ≠ 0)
    (hdet : twoPairDet Xᵢ₁ Xⱼ₁ Xᵢ₂ Xⱼ₂ = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      a • edgeConstraintVec Xᵢ₁ Xⱼ₁ + b • edgeConstraintVec Xᵢ₂ Xⱼ₂ = 0 := by
  set w₁ := edgeConstraintVec Xᵢ₁ Xⱼ₁; set w₂ := edgeConstraintVec Xᵢ₂ Xⱼ₂
  rw [twoPairDet_def] at hdet
  by_cases hw₂ : w₂ 0 = 0 ∧ w₂ 1 = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    rw [zero_smul, one_smul, zero_add]
    ext k; fin_cases k
    · exact hw₂.1
    · exact hw₂.2
    · exact edgeConstraintVec_apply_two hXᵢ₂ hXⱼ₂
  · by_cases hw₂1 : w₂ 1 = 0
    · have hw₂0 : w₂ 0 ≠ 0 := fun h0 ↦ hw₂ ⟨h0, hw₂1⟩
      have hw₁1 : w₁ 1 = 0 := by
        rw [hw₂1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
        exact hdet.resolve_right hw₂0
      refine ⟨w₂ 0, -w₁ 0, Or.inl hw₂0, ?_⟩
      ext k; fin_cases k
      · change w₂ 0 * w₁ 0 + (-w₁ 0) * w₂ 0 = 0; ring
      · change w₂ 0 * w₁ 1 + (-w₁ 0) * w₂ 1 = 0; rw [hw₁1, hw₂1]; ring
      · change w₂ 0 * w₁ 2 + (-w₁ 0) * w₂ 2 = 0
        rw [edgeConstraintVec_apply_two hXᵢ₁ hXⱼ₁, edgeConstraintVec_apply_two hXᵢ₂ hXⱼ₂]; ring
    · refine ⟨w₂ 1, -w₁ 1, Or.inl hw₂1, ?_⟩
      ext k; fin_cases k
      · change w₂ 1 * w₁ 0 + (-w₁ 1) * w₂ 0 = 0
        dsimp only [w₁, w₂] at hdet ⊢; linarith
      · change w₂ 1 * w₁ 1 + (-w₁ 1) * w₂ 1 = 0; ring
      · change w₂ 1 * w₁ 2 + (-w₁ 1) * w₂ 2 = 0
        rw [edgeConstraintVec_apply_two hXᵢ₁ hXⱼ₁, edgeConstraintVec_apply_two hXᵢ₂ hXⱼ₂]; ring

/-- Consistency implies nonvanishing determinant for any edge-edge pair of a non-coplanar
tetrahedron: if `i, j, k, l` are four distinct vertices (`Function.Injective ![i, j, k, l]`) and
admit any solution `n_L` with `λᵢ = λⱼ` and `λₖ = λₗ` (`f ≠ 0`, `X_r 2 ≠ 0`), then
`twoPairDet (X i) (X j) (X k) (X l) ≠ 0`. -/
theorem edge_edge_det_ne_zero_of_consistent {f : ℝ} {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hnc : IsNonCoplanar4 X) (hX2 : ∀ r : Fin 4, X r 2 ≠ 0)
    {i j k l : Fin 4} (hdistinct : Function.Injective ![i, j, k, l])
    (hcons : ∃ nL : EuclideanSpace ℝ (Fin 3),
      depthLambda f nL (X i) = depthLambda f nL (X j) ∧
      depthLambda f nL (X k) = depthLambda f nL (X l)) :
    twoPairDet (X i) (X j) (X k) (X l) ≠ 0 := by
  intro hdet
  have hij : i ≠ j := hdistinct.ne (by decide : (0 : Fin 4) ≠ 1)
  have hik : i ≠ k := hdistinct.ne (by decide : (0 : Fin 4) ≠ 2)
  have hil : i ≠ l := hdistinct.ne (by decide : (0 : Fin 4) ≠ 3)
  have hjk : j ≠ k := hdistinct.ne (by decide : (1 : Fin 4) ≠ 2)
  have hkl : k ≠ l := hdistinct.ne (by decide : (2 : Fin 4) ≠ 3)
  obtain ⟨nL, heq₁, heq₂⟩ := hcons
  obtain ⟨a, b, hab, hvec⟩ := twoPairDet_eq_zero_lin_dep (hX2 i) (hX2 j) (hX2 k) (hX2 l) hdet
  have hlin₁ := (twoPair_linear_rel (hX2 i) (hX2 j)).mp heq₁
  have hlin₂ := (twoPair_linear_rel (hX2 k) (hX2 l)).mp heq₂
  have hrhs : a * (f / X i 2 - f / X j 2) + b * (f / X k 2 - f / X l 2) = 0 := by
    have hdot := congrArg (fun v ↦ inner ℝ v nL) hvec
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_euclid3, inner_euclid3, edgeConstraintVec_apply_two (hX2 i) (hX2 j),
      edgeConstraintVec_apply_two (hX2 k) (hX2 l)] at hdot
    linear_combination hdot - a * hlin₁ - b * hlin₂
  have hsum_inv : a * (1 / X i 2 - 1 / X j 2) + b * (1 / X k 2 - 1 / X l 2) = 0 := by
    have hmul : f * (a * (1 / X i 2 - 1 / X j 2) + b * (1 / X k 2 - 1 / X l 2)) = 0 := by
      linear_combination hrhs
    exact (mul_eq_zero.mp hmul).resolve_left hf
  classical
  let c : Fin 4 → ℝ := fun r ↦
    (if r = i then a / X i 2 else 0) + (if r = j then -a / X j 2 else 0) +
    (if r = k then b / X k 2 else 0) + (if r = l then -b / X l 2 else 0)
  have hsum0 : ∑ r : Fin 4, c r = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination hsum_inv
  have hlin0 : ∑ r : Fin 4, c r • X r = 0 := by
    have heq : ∑ r : Fin 4, c r • X r =
        a • edgeConstraintVec (X i) (X j) + b • edgeConstraintVec (X k) (X l) := by
      simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, edgeConstraintVec_def, smul_sub, smul_smul]
      rw [show a * (1 / X i 2) = a / X i 2 by ring, show a * (1 / X j 2) = a / X j 2 by ring,
        show b * (1 / X k 2) = b / X k 2 by ring, show b * (1 / X l 2) = b / X l 2 by ring,
        show -a / X j 2 = -(a / X j 2) by ring, show -b / X l 2 = -(b / X l 2) by ring,
        neg_smul, neg_smul]
      abel
    rw [heq, hvec]
  have hcz := affine_rel_eq_zero_of_isNonCoplanar4 hnc hsum0 hlin0
  rcases hab with ha | hb
  · have hci := hcz i
    simp [c, hij, hik, hil] at hci
    exact ha (hci.resolve_right (hX2 i))
  · have hck := hcz k
    simp [c, hik.symm, hjk.symm, hkl] at hck
    exact hb (hck.resolve_right (hX2 k))

/-- Consistency implies nonvanishing determinant for any face-vertex configuration of a
non-coplanar tetrahedron: if `i, j, k` are distinct and admit any `n_L` with
`λᵢ = λⱼ = λₖ` (`f ≠ 0`, `X_r 2 ≠ 0`), then `twoPairDet (X i) (X j) (X i) (X k) ≠ 0`. -/
theorem face_vertex_det_ne_zero_of_consistent {f : ℝ} {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hnc : IsNonCoplanar4 X) (hX2 : ∀ r : Fin 4, X r 2 ≠ 0)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcons : ∃ nL : EuclideanSpace ℝ (Fin 3),
      depthLambda f nL (X i) = depthLambda f nL (X j) ∧
      depthLambda f nL (X i) = depthLambda f nL (X k)) :
    twoPairDet (X i) (X j) (X i) (X k) ≠ 0 := by
  intro hdet
  obtain ⟨nL, heq₁, heq₂⟩ := hcons
  obtain ⟨a, b, hab, hvec⟩ := twoPairDet_eq_zero_lin_dep (hX2 i) (hX2 j) (hX2 i) (hX2 k) hdet
  have hlin₁ := (twoPair_linear_rel (hX2 i) (hX2 j)).mp heq₁
  have hlin₂ := (twoPair_linear_rel (hX2 i) (hX2 k)).mp heq₂
  have hrhs : a * (f / X i 2 - f / X j 2) + b * (f / X i 2 - f / X k 2) = 0 := by
    have hdot := congrArg (fun v ↦ inner ℝ v nL) hvec
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_euclid3, inner_euclid3, edgeConstraintVec_apply_two (hX2 i) (hX2 j),
      edgeConstraintVec_apply_two (hX2 i) (hX2 k)] at hdot
    linear_combination hdot - a * hlin₁ - b * hlin₂
  have hsum_inv : a * (1 / X i 2 - 1 / X j 2) + b * (1 / X i 2 - 1 / X k 2) = 0 := by
    have hmul : f * (a * (1 / X i 2 - 1 / X j 2) + b * (1 / X i 2 - 1 / X k 2)) = 0 := by
      linear_combination hrhs
    exact (mul_eq_zero.mp hmul).resolve_left hf
  classical
  let c : Fin 4 → ℝ := fun r ↦
    (if r = i then (a + b) / X i 2 else 0) +
    (if r = j then -a / X j 2 else 0) +
    (if r = k then -b / X k 2 else 0)
  have hsum0 : ∑ r : Fin 4, c r = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linear_combination hsum_inv
  have hlin0 : ∑ r : Fin 4, c r • X r = 0 := by
    have heq : ∑ r : Fin 4, c r • X r =
        a • edgeConstraintVec (X i) (X j) + b • edgeConstraintVec (X i) (X k) := by
      simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, edgeConstraintVec_def, smul_sub, smul_smul]
      rw [show (a + b) / X i 2 = a / X i 2 + b / X i 2 by ring, add_smul,
        show a * (1 / X i 2) = a / X i 2 by ring, show a * (1 / X j 2) = a / X j 2 by ring,
        show b * (1 / X i 2) = b / X i 2 by ring, show b * (1 / X k 2) = b / X k 2 by ring,
        show -a / X j 2 = -(a / X j 2) by ring, show -b / X k 2 = -(b / X k 2) by ring,
        neg_smul, neg_smul]
      abel
    rw [heq, hvec]
  have hcz := affine_rel_eq_zero_of_isNonCoplanar4 hnc hsum0 hlin0
  rcases hab with ha | hb
  · have hcj := hcz j
    simp [c, hij.symm, hjk] at hcj
    exact ha (hcj.resolve_right (hX2 j))
  · have hck := hcz k
    simp [c, hik.symm, hjk.symm] at hck
    exact hb (hck.resolve_right (hX2 k))

/-- Witness showing how two skew edges of a non-coplanar tetrahedron can have parallel
perspective projections (`twoPairDet = 0`), rendering the `edge-edge` linear system inconsistent:
`X = [(0,0,1), (1,0,1), (0,1,2), (2,2,4)]` with `f ≠ 0`. -/
theorem skew_parallel_proj_inconsistent {f : ℝ} (hf : f ≠ 0) :
    let X : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![vec3 0 0 1, vec3 1 0 1, vec3 0 1 2, vec3 2 2 4]
    IsNonCoplanar4 X ∧ twoPairDet (X 0) (X 1) (X 2) (X 3) = 0 ∧
      ¬ ∃ nL : EuclideanSpace ℝ (Fin 3),
        depthLambda f nL (X 0) = depthLambda f nL (X 1) ∧
        depthLambda f nL (X 2) = depthLambda f nL (X 3) := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · rw [isNonCoplanar4_def, inner_euclid3]
    simp [X, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  · rw [twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def]
    simp [X]; norm_num
  · rintro ⟨nL, heq₁, heq₂⟩
    have h1 := (twoPair_linear_rel (by simp [X] : X 0 2 ≠ 0) (by simp [X] : X 1 2 ≠ 0)).mp heq₁
    have h2 := (twoPair_linear_rel (by simp [X] : X 2 2 ≠ 0) (by simp [X] : X 3 2 ≠ 0)).mp heq₂
    simp only [edgeConstraintVec_def, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two] at h1 h2
    have hnL0 : nL 0 = 0 := by linarith
    rw [hnL0] at h2
    have hcontra : f / 2 - f / 4 = 0 := by linarith
    exact hf (by linarith)

/-- Monotonicity of distance to affine subspaces: the distance `|⟨P, (Q - P) × (R - P)⟩| / ‖N‖`
from the origin to the plane `aff(P, Q, R)` never exceeds the distance `‖P × Q‖ / ‖P - Q‖` to
the line `aff(P, Q)`. -/
theorem line_dist_ge_plane_dist {P Q R : EuclideanSpace ℝ (Fin 3)}
    (hPQ : P ≠ Q) (hN : cross3 (Q - P) (R - P) ≠ 0) :
    |inner ℝ P (cross3 (Q - P) (R - P))| / ‖cross3 (Q - P) (R - P)‖ ≤
      ‖cross3 P Q‖ / ‖P - Q‖ := by
  set u := Q - P; set v := R - P; set N := cross3 u v
  have hPu : cross3 P u = cross3 P Q := by
    dsimp only [u]
    rw [sub_eq_add_neg, cross3_add_right, ← neg_one_smul ℝ P, cross3_smul_right, cross3_self,
      smul_zero, add_zero]
  have hbac : cross3 (cross3 P u) N = inner ℝ P N • u := by
    dsimp only [N]
    rw [cross3_cross3, real_inner_comm u (cross3 P u), inner_cross3_right, zero_smul, sub_zero]
    congr 1
    rw [hPu]
    simp only [inner_euclid3, cross3_apply_zero, cross3_apply_one, cross3_apply_two, u, v,
      PiLp.sub_apply]
    ring
  have hlag := norm_cross3_sq_add_inner_sq (cross3 P u) N
  rw [hbac, hPu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show ‖u‖ = ‖P - Q‖ by rw [show u = -(P - Q) by dsimp [u]; abel, norm_neg]] at hlag
  have hsq : inner ℝ P N ^ 2 * ‖P - Q‖ ^ 2 ≤ ‖cross3 P Q‖ ^ 2 * ‖N‖ ^ 2 := by
    linarith [sq_nonneg (inner ℝ (cross3 P Q) N)]
  have hPQ_pos : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ)
  have hN_pos : 0 < ‖N‖ := norm_pos_iff.mpr hN
  rw [div_le_div_iff₀ hN_pos hPQ_pos, ← abs_of_pos hPQ_pos, ← abs_mul,
    ← abs_of_nonneg (norm_nonneg (cross3 P Q)), ← abs_of_pos hN_pos, ← abs_mul, ← sq_le_sq]
  linarith [mul_pow (inner ℝ P N) ‖P - Q‖ 2, mul_pow ‖cross3 P Q‖ ‖N‖ 2]

/-- Every local minimizer `n_L` of `profileN3D` on the open feasible unit sphere of a non-coplanar
tetrahedron satisfying the triple plane-distance condition must be either an `edge-edge` `(2, 2)`
or a `face-vertex` `(3, 1)`/`(1, 3)` contact configuration. -/
theorem tetrahedron_local_min_is_edge_edge_or_face_vertex {f c : ℝ}
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hnc : IsNonCoplanar4 X)
    (hX2 : ∀ l : Fin 4, 0 < (X l) 2) (hnL : ‖nL‖ = 1) (hXf : ∀ l : Fin 4, f < inner ℝ (X l) nL)
    (hplane : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
        ‖cross3 (X j - X i) (X k - X i)‖)
    (hmin : IsLocalMinOn (profileN3D f c X)
      { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l : Fin 4, f < inner ℝ (X l) n } nL) :
    let lamMax := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f nL (X l))
    let lamMin := Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f nL (X l))
    let S₁ := Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) = lamMax
    let S₂ := Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) = lamMin
    Disjoint S₁ S₂ ∧
      ((S₁.card = 2 ∧ S₂.card = 2) ∨ (S₁.card = 3 ∧ S₂.card = 1) ∨
        (S₁.card = 1 ∧ S₂.card = 3)) := by
  classical
  intro lamMax lamMin S₁ S₂
  have hX2_ne : ∀ l : Fin 4, X l 2 ≠ 0 := fun l ↦ ne_of_gt (hX2 l)
  have hlt_minmax : lamMin < lamMax := by
    by_contra hnot
    have hle : lamMin ≤ lamMax := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun l : Fin 4 ↦ depthLambda f nL (X l))
      change lamMin = depthLambda f nL (X i) at hi
      rw [hi]
      exact Finset.le_sup' (fun l : Fin 4 ↦ depthLambda f nL (X l)) (Finset.mem_univ i)
    have heq_mm : lamMin = lamMax := le_antisymm hle (not_lt.mp hnot)
    apply not_all_depthLambda_eq_of_isNonCoplanar4 (ne_of_gt hf) hnc hX2_ne nL
    intro i j
    have hi : depthLambda f nL (X i) = lamMax := le_antisymm
      (Finset.le_sup' (fun l : Fin 4 ↦ depthLambda f nL (X l)) (Finset.mem_univ i))
      (heq_mm ▸ Finset.inf'_le (fun l : Fin 4 ↦ depthLambda f nL (X l)) (Finset.mem_univ i))
    have hj : depthLambda f nL (X j) = lamMax := le_antisymm
      (Finset.le_sup' (fun l : Fin 4 ↦ depthLambda f nL (X l)) (Finset.mem_univ j))
      (heq_mm ▸ Finset.inf'_le (fun l : Fin 4 ↦ depthLambda f nL (X l)) (Finset.mem_univ j))
    rw [hi, hj]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun l h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun l : Fin 4 ↦ depthLambda f nL (X l))
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun l : Fin 4 ↦ depthLambda f nL (X l))
  have hc₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr
    ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁.symm⟩⟩
  have hc₂_pos : 1 ≤ S₂.card := Finset.card_pos.mpr
    ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂.symm⟩⟩
  have hsum_le : S₁.card + S₂.card ≤ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hnot11 : ¬ (S₁.card = 1 ∧ S₂.card = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h2
    have ha_mem : depthLambda f nL (X a) = lamMax := by
      have haS : a ∈ S₁ := by rw [ha]; exact Finset.mem_singleton_self a
      exact (Finset.mem_filter.mp haS).2
    have hb_mem : depthLambda f nL (X b) = lamMin := by
      have hbS : b ∈ S₂ := by rw [hb]; exact Finset.mem_singleton_self b
      exact (Finset.mem_filter.mp hbS).2
    have hab : a ≠ b := fun h0 ↦ by subst h0; linarith
    obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 4, a ≠ k ∧ b ≠ k :=
      (by decide : ∀ x y : Fin 4, ∃ z : Fin 4, x ≠ z ∧ y ≠ z) a b
    have hdist_line : f < ‖cross3 (X a) (X b)‖ / ‖X a - X b‖ := lt_of_lt_of_le
      (hplane a b k hab hka hkb)
      (line_dist_ge_plane_dist (pairwise_ne_of_isNonCoplanar4 hnc hab)
        (noncollinear_of_isNonCoplanar4 hnc hab hka hkb))
    refine vertex_vertex_not_localMin hf hc hnL hX2 hXf (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      hdist_line hmin
    · rw [ha_mem]
      refine lt_of_le_of_ne (Finset.le_sup' (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ hl ?_
      have hlm : l ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [ha] at hlm; exact Finset.mem_singleton.mp hlm
    · rw [hb_mem]
      refine lt_of_le_of_ne (Finset.inf'_le (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ hl ?_
      have hlm : l ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      rw [hb] at hlm; exact Finset.mem_singleton.mp hlm
  have hnot21 : ¬ (S₁.card = 2 ∧ S₂.card = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h1
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h2
    have ha_lam : depthLambda f nL (X a) = lamMax := by
      have haS : a ∈ S₁ := by rw [hab_eq]; exact Finset.mem_insert_self a {b}
      exact (Finset.mem_filter.mp haS).2
    have hb_lam : depthLambda f nL (X b) = lamMax := by
      have hbS : b ∈ S₁ := by
        rw [hab_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact (Finset.mem_filter.mp hbS).2
    have hk_lam : depthLambda f nL (X k) = lamMin := by
      have hkS : k ∈ S₂ := by rw [hk_eq]; exact Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp hkS).2
    have hak : a ≠ k := fun h0 ↦ by subst h0; linarith
    have hbk : b ≠ k := fun h0 ↦ by subst h0; linarith
    refine edge_vertex_not_localMin hf hc hnL hX2 hXf (ha_lam.trans hb_lam.symm) (Or.inl ⟨?_, ?_⟩)
      (hplane a b k hab hak hbk) hmin
    · intro l hla hlb
      rw [ha_lam]
      refine lt_of_le_of_ne (Finset.le_sup' (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ ?_
      have hlm : l ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hlm
      exact hlm.elim hla hlb
    · intro l hlk
      rw [hk_lam]
      refine lt_of_le_of_ne (Finset.inf'_le (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ hlk ?_
      have hlm : l ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      rw [hk_eq] at hlm; exact Finset.mem_singleton.mp hlm
  have hnot12 : ¬ (S₁.card = 1 ∧ S₂.card = 2) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
    have ha_lam : depthLambda f nL (X a) = lamMin := by
      have haS : a ∈ S₂ := by rw [hab_eq]; exact Finset.mem_insert_self a {b}
      exact (Finset.mem_filter.mp haS).2
    have hb_lam : depthLambda f nL (X b) = lamMin := by
      have hbS : b ∈ S₂ := by
        rw [hab_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact (Finset.mem_filter.mp hbS).2
    have hk_lam : depthLambda f nL (X k) = lamMax := by
      have hkS : k ∈ S₁ := by rw [hk_eq]; exact Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp hkS).2
    have hak : a ≠ k := fun h0 ↦ by subst h0; linarith
    have hbk : b ≠ k := fun h0 ↦ by subst h0; linarith
    refine edge_vertex_not_localMin hf hc hnL hX2 hXf (ha_lam.trans hb_lam.symm) (Or.inr ⟨?_, ?_⟩)
      (hplane a b k hab hak hbk) hmin
    · intro l hla hlb
      rw [ha_lam]
      refine lt_of_le_of_ne (Finset.inf'_le (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ ?_
      have hlm : l ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hlm
      exact hlm.elim hla hlb
    · intro l hlk
      rw [hk_lam]
      refine lt_of_le_of_ne (Finset.le_sup' (fun r : Fin 4 ↦ depthLambda f nL (X r))
        (Finset.mem_univ l)) fun heq ↦ hlk ?_
      have hlm : l ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hk_eq] at hlm; exact Finset.mem_singleton.mp hlm
  refine ⟨hdisj, ?_⟩
  omega

/-- Explicit finite set of at most 7 candidate lens normals (3 `edge-edge` and 4 `face-vertex`)
for a 4-point tetrahedron `X`. -/
def tetrahedronCandidates (f : ℝ) (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    Finset (EuclideanSpace ℝ (Fin 3)) :=
  { solveTwoPairNormal f (X 0) (X 1) (X 2) (X 3),
    solveTwoPairNormal f (X 0) (X 2) (X 1) (X 3),
    solveTwoPairNormal f (X 0) (X 3) (X 1) (X 2),
    solveTwoPairNormal f (X 0) (X 1) (X 0) (X 2),
    solveTwoPairNormal f (X 0) (X 1) (X 0) (X 3),
    solveTwoPairNormal f (X 0) (X 2) (X 0) (X 3),
    solveTwoPairNormal f (X 1) (X 2) (X 1) (X 3) }

/-- Definitional unfolding of `tetrahedronCandidates`. -/
theorem tetrahedronCandidates_def (f : ℝ) (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    tetrahedronCandidates f X =
      { solveTwoPairNormal f (X 0) (X 1) (X 2) (X 3),
        solveTwoPairNormal f (X 0) (X 2) (X 1) (X 3),
        solveTwoPairNormal f (X 0) (X 3) (X 1) (X 2),
        solveTwoPairNormal f (X 0) (X 1) (X 0) (X 2),
        solveTwoPairNormal f (X 0) (X 1) (X 0) (X 3),
        solveTwoPairNormal f (X 0) (X 2) (X 0) (X 3),
        solveTwoPairNormal f (X 1) (X 2) (X 1) (X 3) } := rfl

/-- Cardinality bound `(tetrahedronCandidates f X).card ≤ 7`. -/
theorem card_tetrahedronCandidates_le (f : ℝ) (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (tetrahedronCandidates f X).card ≤ 7 := by
  classical
  rw [tetrahedronCandidates_def]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))))

private lemma mem_tetrahedronCandidates_edge_edge {f : ℝ}
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hnc : IsNonCoplanar4 X) (hX2 : ∀ l : Fin 4, X l 2 ≠ 0)
    (hnL : ‖nL‖ = 1) (hnL2 : 0 ≤ nL 2)
    (hdisj : Disjoint
      (Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
        Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r)))
      (Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
        Finset.univ.inf' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r))))
    (h1 : (Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
      Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r))).card = 2)
    (h2 : (Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r))).card = 2) :
    nL ∈ tetrahedronCandidates f X := by
  classical
  set S₁ := Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
    Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r))
  set S₂ := Finset.univ.filter fun l : Fin 4 ↦ depthLambda f nL (X l) =
    Finset.univ.inf' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f nL (X r))
  have huniv : S₁ ∪ S₂ = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisj, h1, h2, Fintype.card_fin])
  have hsolve : ∀ {i j k l : Fin 4}, Function.Injective ![i, j, k, l] →
      depthLambda f nL (X i) = depthLambda f nL (X j) →
      depthLambda f nL (X k) = depthLambda f nL (X l) →
      nL = solveTwoPairNormal f (X i) (X j) (X k) (X l) := by
    intro i j k l hinj he1 he2
    exact solveTwoPairNormal_unique (hX2 i) (hX2 j) (hX2 k) (hX2 l)
      (edge_edge_det_ne_zero_of_consistent (ne_of_gt hf) hnc hX2 hinj ⟨nL, he1, he2⟩)
      hnL hnL2 he1 he2
  have hzero_in : ∀ (S T : Finset (Fin 4)), S.card = 2 → T.card = 2 → Disjoint S T →
      S ∪ T = Finset.univ → (0 : Fin 4) ∈ S →
      (∀ x ∈ S, ∀ y ∈ S, depthLambda f nL (X x) = depthLambda f nL (X y)) →
      (∀ x ∈ T, ∀ y ∈ T, depthLambda f nL (X x) = depthLambda f nL (X y)) →
      nL ∈ tetrahedronCandidates f X := by
    intro S T hS _ _ hST h0 heS heT
    have hmemT : ∀ x : Fin 4, x ∉ S → x ∈ T := fun x hx ↦
      (Finset.mem_union.mp (hST ▸ Finset.mem_univ x)).resolve_left hx
    by_cases h01 : (1 : Fin 4) ∈ S
    · have hSeq : ({0, 1} : Finset (Fin 4)) = S :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h01⟩)
          (by rw [hS]; decide)
      have h2T : (2 : Fin 4) ∈ T := hmemT 2 (by rw [← hSeq]; decide)
      have h3T : (3 : Fin 4) ∈ T := hmemT 3 (by rw [← hSeq]; decide)
      have hinj : Function.Injective ![(0 : Fin 4), 1, 2, 3] := by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      rw [hsolve hinj (heS 0 h0 1 h01) (heT 2 h2T 3 h3T), tetrahedronCandidates_def]
      exact Finset.mem_insert_self _ _
    · by_cases h02 : (2 : Fin 4) ∈ S
      · have hSeq : ({0, 2} : Finset (Fin 4)) = S :=
          Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h02⟩)
            (by rw [hS]; decide)
        have h1T : (1 : Fin 4) ∈ T := hmemT 1 h01
        have h3T : (3 : Fin 4) ∈ T := hmemT 3 (by rw [← hSeq]; decide)
        have hinj : Function.Injective ![(0 : Fin 4), 2, 1, 3] := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        rw [hsolve hinj (heS 0 h0 2 h02) (heT 1 h1T 3 h3T), tetrahedronCandidates_def]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have h03 : (3 : Fin 4) ∈ S := by
          by_contra h3
          have hsub : S ⊆ ({0} : Finset (Fin 4)) := fun x hx ↦ by
            fin_cases x
            · exact Finset.mem_singleton_self 0
            · exact absurd hx h01
            · exact absurd hx h02
            · exact absurd hx h3
          have hcard := Finset.card_le_card hsub
          simp [hS] at hcard
        have h1T : (1 : Fin 4) ∈ T := hmemT 1 h01
        have h2T : (2 : Fin 4) ∈ T := hmemT 2 h02
        have hinj : Function.Injective ![(0 : Fin 4), 3, 1, 2] := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        rw [hsolve hinj (heS 0 h0 3 h03) (heT 1 h1T 2 h2T), tetrahedronCandidates_def]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have heS₁ : ∀ x ∈ S₁, ∀ y ∈ S₁, depthLambda f nL (X x) = depthLambda f nL (X y) :=
    fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have heS₂ : ∀ x ∈ S₂, ∀ y ∈ S₂, depthLambda f nL (X x) = depthLambda f nL (X y) :=
    fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  by_cases h0 : (0 : Fin 4) ∈ S₁
  · exact hzero_in S₁ S₂ h1 h2 hdisj huniv h0 heS₁ heS₂
  · have h0' : (0 : Fin 4) ∈ S₂ :=
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ 0)).resolve_left h0
    exact hzero_in S₂ S₁ h2 h1 hdisj.symm (Finset.union_comm S₁ S₂ ▸ huniv) h0' heS₂ heS₁

private lemma mem_tetrahedronCandidates_face_vertex {f : ℝ}
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hnc : IsNonCoplanar4 X) (hX2 : ∀ l : Fin 4, X l 2 ≠ 0)
    (hnL : ‖nL‖ = 1) (hnL2 : 0 ≤ nL 2) {S T : Finset (Fin 4)} (hdisj : Disjoint S T)
    (hS : S.card = 3) (hT : T.card = 1)
    (hconst : ∀ x ∈ S, ∀ y ∈ S, depthLambda f nL (X x) = depthLambda f nL (X y)) :
    nL ∈ tetrahedronCandidates f X := by
  classical
  have huniv : S ∪ T = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisj, hS, hT, Fintype.card_fin])
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hT
  have hmemS : ∀ x : Fin 4, x ≠ v → x ∈ S := fun x hx ↦ by
    have hu := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hu with hs | ht
    · exact hs
    · rw [hv, Finset.mem_singleton] at ht; exact absurd ht hx
  have hsolve : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      depthLambda f nL (X i) = depthLambda f nL (X j) →
      depthLambda f nL (X i) = depthLambda f nL (X k) →
      nL = solveTwoPairNormal f (X i) (X j) (X i) (X k) := by
    intro i j k hij hik hjk he1 he2
    exact solveTwoPairNormal_unique (hX2 i) (hX2 j) (hX2 i) (hX2 k)
      (face_vertex_det_ne_zero_of_consistent (ne_of_gt hf) hnc hX2 hij hik hjk ⟨nL, he1, he2⟩)
      hnL hnL2 he1 he2
  fin_cases v
  · have he1 := hconst 1 (hmemS 1 (by decide)) 2 (hmemS 2 (by decide))
    have he2 := hconst 1 (hmemS 1 (by decide)) 3 (hmemS 3 (by decide))
    rw [hsolve (by decide : (1 : Fin 4) ≠ 2) (by decide) (by decide) he1 he2]
    simp [tetrahedronCandidates]
  · have he1 := hconst 0 (hmemS 0 (by decide)) 2 (hmemS 2 (by decide))
    have he2 := hconst 0 (hmemS 0 (by decide)) 3 (hmemS 3 (by decide))
    rw [hsolve (by decide : (0 : Fin 4) ≠ 2) (by decide) (by decide) he1 he2]
    simp [tetrahedronCandidates]
  · have he1 := hconst 0 (hmemS 0 (by decide)) 1 (hmemS 1 (by decide))
    have he2 := hconst 0 (hmemS 0 (by decide)) 3 (hmemS 3 (by decide))
    rw [hsolve (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) he1 he2]
    simp [tetrahedronCandidates]
  · have he1 := hconst 0 (hmemS 0 (by decide)) 1 (hmemS 1 (by decide))
    have he2 := hconst 0 (hmemS 0 (by decide)) 2 (hmemS 2 (by decide))
    rw [hsolve (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide) he1 he2]
    simp [tetrahedronCandidates]

/-- Tetrahedron 7-candidate theorem (Section 3.4.2): every interior local minimizer `n_L` with
`0 ≤ n_L 2` of `profileN3D f c X` on a non-coplanar tetrahedron satisfying the triple plane-distance
condition belongs to `tetrahedronCandidates f X`. -/
theorem tetrahedron_local_min_mem_seven_candidates {f c : ℝ}
    {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} {nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hnc : IsNonCoplanar4 X)
    (hX2 : ∀ l : Fin 4, 0 < (X l) 2) (hnL : ‖nL‖ = 1) (hnL2 : 0 ≤ nL 2)
    (hXf : ∀ l : Fin 4, f < inner ℝ (X l) nL)
    (hplane : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
        ‖cross3 (X j - X i) (X k - X i)‖)
    (hmin : IsLocalMinOn (profileN3D f c X)
      { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l : Fin 4, f < inner ℝ (X l) n } nL) :
    nL ∈ tetrahedronCandidates f X := by
  obtain ⟨hdisj, hcases⟩ :=
    tetrahedron_local_min_is_edge_edge_or_face_vertex hf hc hnc hX2 hnL hXf hplane hmin
  have hX2_ne : ∀ l : Fin 4, X l 2 ≠ 0 := fun l ↦ ne_of_gt (hX2 l)
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mem_tetrahedronCandidates_edge_edge hf hnc hX2_ne hnL hnL2 hdisj h1 h2
  · exact mem_tetrahedronCandidates_face_vertex hf hnc hX2_ne hnL hnL2 hdisj h1 h2
      (fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  · exact mem_tetrahedronCandidates_face_vertex hf hnc hX2_ne hnL hnL2 hdisj.symm h2 h1
      (fun x hx y hy ↦ (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

/-- Global minimum attainment on the closed front hemisphere for a non-coplanar tetrahedron:
whenever `0 < f`, `0 < c`, `IsNonCoplanar4 X`, and `∀ l, f < (X l) 2`, `profileN3D f c X` attains
its minimum over `H = { n | ‖n‖ = 1 ∧ 0 ≤ n 2 ∧ ∀ l, f ≤ ⟨X l, n⟩ }` at a strictly feasible point
`n* ∈ H` with `∀ l, f < ⟨X l, n*⟩`. Moreover, if `0 < n* 2` and the plane-distance condition holds,
then `n* ∈ tetrahedronCandidates f X`. -/
theorem exists_globalMin_profileN3D {f c : ℝ} {X : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hnc : IsNonCoplanar4 X) (hz : ∀ l : Fin 4, f < (X l) 2)
    (hplane : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      f < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
        ‖cross3 (X j - X i) (X k - X i)‖) :
    ∃ ns : EuclideanSpace ℝ (Fin 3),
      ‖ns‖ = 1 ∧ 0 ≤ ns 2 ∧ (∀ l : Fin 4, f < inner ℝ (X l) ns) ∧
      (∀ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 → 0 ≤ n 2 → (∀ l : Fin 4, f ≤ inner ℝ (X l) n) →
        profileN3D f c X ns ≤ profileN3D f c X n) ∧
      (0 < ns 2 → ns ∈ tetrahedronCandidates f X) := by
  have hX2 : ∀ l : Fin 4, 0 < (X l) 2 := fun l ↦ lt_trans hf (hz l)
  let H : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      { n : EuclideanSpace ℝ (Fin 3) | 0 ≤ n 2 } ∩
      ⋂ l : Fin 4, { n : EuclideanSpace ℝ (Fin 3) | f ≤ inner ℝ (X l) n }
  have hcoord2 : Continuous (fun n : EuclideanSpace ℝ (Fin 3) ↦ n 2) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2
  have hH_closed : IsClosed H :=
    (Metric.isClosed_sphere.inter
      (isClosed_le continuous_const hcoord2)).inter
      (isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_const.inner continuous_id))
  have hH_comp : IsCompact H :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset hH_closed
      fun _ h ↦ h.1.1
  have hnS0_mem : nS0 ∈ H := by
    refine ⟨⟨by rw [Metric.mem_sphere, dist_zero_right, norm_nS0], by simp⟩,
      Set.mem_iInter.mpr fun l ↦ ?_⟩
    rw [Set.mem_ofPred_eq, inner_nS0]; exact le_of_lt (hz l)
  have hH_den : ∀ n ∈ H,
      Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f n (X l)) +
        Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f n (X l)) ≠ 0 := by
    intro n hn hsum0
    have hnonneg : ∀ l : Fin 4, 0 ≤ depthLambda f n (X l) := fun l ↦ by
      rw [depthLambda_def]
      exact div_nonneg (sub_nonneg.mpr (Set.mem_iInter.mp hn.2 l)) (le_of_lt (hX2 l))
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun l : Fin 4 ↦ depthLambda f n (X l))
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin 4 ↦ depthLambda f n (X l))
    have hmin_ge :
        0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f n (X l)) :=
      hiMin ▸ hnonneg iMin
    have hmax_ge :
        0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f n (X l)) :=
      hiMax ▸ hnonneg iMax
    have hmax0 :
        Finset.univ.sup' Finset.univ_nonempty (fun l : Fin 4 ↦ depthLambda f n (X l)) = 0 := by
      linarith
    apply not_all_inner_eq_of_isNonCoplanar4 (ne_of_gt hf) hnc n
    intro l
    have hle0 : depthLambda f n (X l) ≤ 0 :=
      hmax0 ▸ Finset.le_sup' (fun r : Fin 4 ↦ depthLambda f n (X r)) (Finset.mem_univ l)
    have heq0 : depthLambda f n (X l) = 0 := le_antisymm hle0 (hnonneg l)
    rw [depthLambda_def, div_eq_zero_iff] at heq0
    exact sub_eq_zero.mp (heq0.resolve_right (ne_of_gt (hX2 l)))
  have hcont_lam :
      ∀ l : Fin 4, Continuous (fun n : EuclideanSpace ℝ (Fin 3) ↦ depthLambda f n (X l)) :=
    fun l ↦ by simp only [depthLambda_def]; exact ((continuous_const.inner continuous_id).sub
      continuous_const).div_const _
  have hcont_sup : ∀ (s : Finset (Fin 4)) (hs : s.Nonempty),
      Continuous (fun n ↦ s.sup' hs (fun l ↦ depthLambda f n (X l))) := by
    classical
    intro s hs; induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s' _ ih =>
      rcases s'.eq_empty_or_nonempty with rfl | hs'
      · simpa using hcont_lam a
      · rw [show (fun n ↦ (insert a s').sup' hs (fun l ↦ depthLambda f n (X l))) =
            fun n ↦ max (depthLambda f n (X a)) (s'.sup' hs' (fun l ↦ depthLambda f n (X l))) from
          funext fun n ↦ Finset.sup'_insert hs' _]
        exact (hcont_lam a).max (ih hs')
  have hcont_inf : ∀ (s : Finset (Fin 4)) (hs : s.Nonempty),
      Continuous (fun n ↦ s.inf' hs (fun l ↦ depthLambda f n (X l))) := by
    classical
    intro s hs; induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s' _ ih =>
      rcases s'.eq_empty_or_nonempty with rfl | hs'
      · simpa using hcont_lam a
      · rw [show (fun n ↦ (insert a s').inf' hs (fun l ↦ depthLambda f n (X l))) =
            fun n ↦ min (depthLambda f n (X a)) (s'.inf' hs' (fun l ↦ depthLambda f n (X l))) from
          funext fun n ↦ Finset.inf'_insert hs' _]
        exact (hcont_lam a).min (ih hs')
  have hcont_max := hcont_sup Finset.univ Finset.univ_nonempty
  have hcont_min := hcont_inf Finset.univ Finset.univ_nonempty
  have hcont : ContinuousOn (profileN3D f c X) H := fun n hn ↦ by
    change ContinuousWithinAt (fun m ↦ profileN3D f c X m) H n
    simp_rw [profileN3D_def]
    exact ((continuousAt_const.mul (hcont_max.sub hcont_min).continuousAt).div
      (hcont_max.add hcont_min).continuousAt (hH_den n hn)).continuousWithinAt
  obtain ⟨ns, hns_mem, hns_min⟩ := hH_comp.exists_isMinOn ⟨nS0, hnS0_mem⟩ hcont
  have hnS0_lt : profileN3D f c X nS0 < f / c :=
    (profileN3D_nonneg_and_lt hf hc hX2 fun l ↦ by rw [inner_nS0]; exact hz l).2
  have hns_lt : profileN3D f c X ns < f / c := lt_of_le_of_lt (hns_min hnS0_mem) hnS0_lt
  have hns_norm : ‖ns‖ = 1 := by
    have := hns_mem.1.1; rwa [Metric.mem_sphere, dist_zero_right] at this
  have hns_strict : ∀ l : Fin 4, f < inner ℝ (X l) ns := fun l ↦ by
    by_contra hnot
    have hle := Set.mem_iInter.mp hns_mem.2 l
    rw [Set.mem_ofPred_eq] at hle
    have heq : inner ℝ (X l) ns = f := le_antisymm (not_lt.mp hnot) hle
    have hlam0 : depthLambda f ns (X l) = 0 := by rw [depthLambda_def, heq, sub_self, zero_div]
    have hnonneg : ∀ r : Fin 4, 0 ≤ depthLambda f ns (X r) := fun r ↦ by
      rw [depthLambda_def]
      exact div_nonneg (sub_nonneg.mpr (Set.mem_iInter.mp hns_mem.2 r)) (le_of_lt (hX2 r))
    have hmin_eq0 : Finset.univ.inf' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f ns (X r)) =
        0 := le_antisymm
      (hlam0 ▸ Finset.inf'_le (fun r : Fin 4 ↦ depthLambda f ns (X r)) (Finset.mem_univ l))
      (Finset.le_inf' _ _ fun r _ ↦ hnonneg r)
    have hmax_ne : Finset.univ.sup' Finset.univ_nonempty (fun r : Fin 4 ↦ depthLambda f ns (X r)) ≠
        0 := by
      have := hH_den ns hns_mem; rw [hmin_eq0, add_zero] at this; exact this
    have hfc : profileN3D f c X ns = f / c := by
      rw [profileN3D_def, hmin_eq0]
      dsimp only
      rw [sub_zero, add_zero, mul_div_assoc, div_self hmax_ne, mul_one]
    linarith
  refine ⟨ns, hns_norm, hns_mem.1.2, hns_strict, fun n hn hn2 hnf ↦ hns_min ?_, fun hns2 ↦ ?_⟩
  · refine ⟨⟨by rw [Metric.mem_sphere, dist_zero_right, hn], hn2⟩, Set.mem_iInter.mpr hnf⟩
  · have hloc : IsLocalMinOn (profileN3D f c X)
        { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l : Fin 4, f < inner ℝ (X l) n } ns := by
      have hopen : IsOpen { n : EuclideanSpace ℝ (Fin 3) | 0 < n 2 } :=
        isOpen_lt continuous_const hcoord2
      have hev2 : ∀ᶠ n in nhdsWithin ns
          { n : EuclideanSpace ℝ (Fin 3) | ‖n‖ = 1 ∧ ∀ l : Fin 4, f < inner ℝ (X l) n },
          0 < n 2 :=
        nhdsWithin_le_nhds (hopen.mem_nhds hns2)
      filter_upwards [hev2, self_mem_nhdsWithin] with n hn2 hnS
      exact hns_min ⟨⟨by rw [Metric.mem_sphere, dist_zero_right, hnS.1], le_of_lt hn2⟩,
        Set.mem_iInter.mpr fun l ↦ le_of_lt (hnS.2 l)⟩
    exact tetrahedron_local_min_mem_seven_candidates hf hc hnc hX2 hns_norm hns_mem.1.2 hns_strict
      hplane hloc

end TetrahedronEnumeration

end Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D

end
