module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "On the Expected
   Complexity of Random Convex Hulls", arXiv:1111.5340, https://arxiv.org/abs/1111.5340.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_5340.PolarSectors

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direction Sets, Generalized `𝒟`-Convexity, and Corollary 3.6 Items 1–3 (Section 3.1)

This module develops the foundational geometry of planar direction sets `𝒟`, `𝒟`-pairs, quadrants
`𝒬(𝒟)`, the generalized convex hull `𝒟-𝒞ℋ(S)` (`dConvexHull`), and proves **Corollary 3.6**,
items 1–3 (`main.tex:816-827`). Item 4 and the accompanying counterexamples live in
`DirectionLimits.lean`.

## Main results

* `ccwAngle_unitDir_unitDir`, `ccwAngle_le_pi_of_isDPair`, `exists_isDPair_containing`:
  angular and gap structure of closed nonempty direction sets.
* `leftQuadrant_eq_inter_leftHalfPlane`, `rightQuadrant_eq_inter_rightHalfPlane`:
  half-plane intersection characterization of open quadrants for `ccwAngle v₁ v₂ < π`.
* `dConvexHull_allDirections_eq_closure_convexHull`: `𝒟_ℝ-𝒞ℋ(S) = closure (convexHull ℝ S)`.
* `dConvexHull_isDConvex`, `dConvexHull_mono`, `dConvexHull_mono_directions`:
  **Corollary 3.6**, items 1–3.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Determinant, unit-circle, and `ccwAngle` algebra -/

/-- Determinant antisymmetry `det2 v u = -det2 u v`. -/
theorem det2_comm (u v : Plane) : det2 v u = -det2 u v := by
  simp only [det2_eq]; ring

/-- Determinant of a vector with itself is `0`. -/
theorem det2_self (u : Plane) : det2 u u = 0 := by
  simp only [det2_eq]; ring

/-- Linearity of `det2` in the left argument (addition). -/
theorem det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_eq, PiLp.add_apply]; ring

/-- Linearity of `det2` in the right argument (addition). -/
theorem det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2_eq, PiLp.add_apply]; ring

/-- Linearity of `det2` in the left argument (subtraction). -/
theorem det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Linearity of `det2` in the right argument (subtraction). -/
theorem det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Linearity of `det2` in the left argument (scalar multiplication). -/
theorem det2_smul_left' (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp only [det2_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Linearity of `det2` in the right argument (scalar multiplication). -/
theorem det2_smul_right' (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp only [det2_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Negation in the left argument of `det2`. -/
theorem det2_neg_left (u v : Plane) : det2 (-u) v = -det2 u v := by
  simp only [det2_eq, PiLp.neg_apply]; ring

/-- Negation in the right argument of `det2`. -/
theorem det2_neg_right (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp only [det2_eq, PiLp.neg_apply]; ring

/-- Continuity of `det2 v`. -/
theorem continuous_det2_right (v : Plane) : Continuous (fun x : Plane ↦ det2 v x) := by
  have heq : (fun x : Plane ↦ det2 v x) = fun x ↦ v 0 * x 1 - v 1 * x 0 :=
    funext fun x ↦ det2_eq v x
  rw [heq]
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ 1)).sub
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0))

/-- Cauchy-Schwarz bound `|det2 u v| ≤ ‖u‖ * ‖v‖`. -/
theorem abs_det2_le (u v : Plane) : |det2 u v| ≤ ‖u‖ * ‖v‖ := by
  have hsq : |det2 u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, det2_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  nlinarith [abs_nonneg (det2 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Membership in `directionTranslates` expanded directly to a quadrant and translation vector. -/
theorem mem_directionTranslates_iff' {D I : Set Plane} :
    I ∈ directionTranslates D ↔
      ∃ Q ∈ directionQuadrants D, ∃ p : Plane, I = (fun x ↦ x + p) '' Q := by
  simp only [mem_directionTranslates_iff, mem_translates_iff]

/-- Every vector in a direction set has unit norm. -/
theorem norm_eq_one_of_mem_directionSet {D : Set Plane} (hD : IsDirectionSet D)
    {v : Plane} (hv : v ∈ D) : ‖v‖ = 1 :=
  (isDirectionSet_iff.mp hD).1 v hv

/-- A direction set is closed under negation. -/
theorem neg_mem_of_mem_directionSet {D : Set Plane} (hD : IsDirectionSet D)
    {v : Plane} (hv : v ∈ D) : -v ∈ D :=
  (isDirectionSet_iff.mp hD).2 v hv

/-- Left and right quadrants are related by negating both directions. -/
theorem leftQuadrant_eq_rightQuadrant_neg (v₁ v₂ : Plane) :
    leftQuadrant v₁ v₂ = rightQuadrant (-v₁) (-v₂) := by
  rw [leftQuadrant_eq, rightQuadrant_eq, neg_neg]

/-- Plücker-Cramer identity: `(det2 b c) • a + (det2 c a) • b + (det2 a b) • c = 0`. -/
theorem det2_plucker (a b c : Plane) :
    det2 b c • a + det2 c a • b + det2 a b • c = 0 := by
  ext i; fin_cases i
  · change (det2 b c • a + det2 c a • b + det2 a b • c) 0 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_eq]; ring
  · change (det2 b c • a + det2 c a • b + det2 a b • c) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_eq]; ring

/-- Every unit vector in `Plane` equals `unitDir θ` for a unique `θ ∈ (-π, π]`. -/
theorem exists_unitDir_of_norm_eq_one {v : Plane} (hv : ‖v‖ = 1) :
    ∃ θ ∈ Set.Ioc (-Real.pi) Real.pi, v = unitDir θ := by
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hvsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hvsq
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hvsq
      simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      nlinarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨Complex.arg z, Complex.arg_mem_Ioc z, ?_⟩
  ext i; fin_cases i
  · change v 0 = unitDir (Complex.arg z) 0
    rw [unitDir_apply_zero, Complex.cos_arg hz_ne, hz_norm, div_one]
    simp [z]
  · change v 1 = unitDir (Complex.arg z) 1
    rw [unitDir_apply_one, Complex.sin_arg z, hz_norm, div_one]
    simp [z]

/-- Negating `unitDir θ` shifts the angle by `π`. -/
theorem neg_unitDir (θ : ℝ) : -unitDir θ = unitDir (θ + Real.pi) := by
  ext i; fin_cases i
  · change -(unitDir θ 0) = unitDir (θ + Real.pi) 0
    simp [Real.cos_add_pi]
  · change -(unitDir θ 1) = unitDir (θ + Real.pi) 1
    simp [Real.sin_add_pi]

/-- Periodicity of `unitDir` under `2π`. -/
theorem unitDir_add_two_pi (θ : ℝ) : unitDir (θ + 2 * Real.pi) = unitDir θ := by
  ext i; fin_cases i
  · change unitDir (θ + 2 * Real.pi) 0 = unitDir θ 0; simp [Real.cos_add_two_pi]
  · change unitDir (θ + 2 * Real.pi) 1 = unitDir θ 1; simp [Real.sin_add_two_pi]

/-- Evaluation of `ccwAngle (unitDir θ₁) (unitDir θ₂)` when `0 < θ₂ - θ₁ ≤ 2π`. -/
theorem ccwAngle_unitDir_unitDir {θ₁ θ₂ : ℝ} (hlo : 0 < θ₂ - θ₁) (hhi : θ₂ - θ₁ ≤ 2 * Real.pi) :
    ccwAngle (unitDir θ₁) (unitDir θ₂) = θ₂ - θ₁ := by
  rw [ccwAngle_eq, inner_unitDir_unitDir, det2_unitDir_unitDir,
    show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, Real.cos_neg]
  dsimp only
  by_cases hpi : θ₂ - θ₁ ≤ Real.pi
  · have harg : Complex.arg ((Real.cos (θ₂ - θ₁) : ℂ) + (Real.sin (θ₂ - θ₁) : ℂ) * Complex.I) =
        θ₂ - θ₁ := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hpi⟩
    rw [harg]
    simp only [hlo, ↓reduceIte]
  · push Not at hpi
    have hcos : Real.cos (θ₂ - θ₁) = Real.cos (θ₂ - θ₁ - 2 * Real.pi) :=
      (Real.cos_sub_two_pi (θ₂ - θ₁)).symm
    have hsin : Real.sin (θ₂ - θ₁) = Real.sin (θ₂ - θ₁ - 2 * Real.pi) :=
      (Real.sin_sub_two_pi (θ₂ - θ₁)).symm
    rw [hcos, hsin]
    have harg : Complex.arg ((Real.cos (θ₂ - θ₁ - 2 * Real.pi) : ℂ) +
        (Real.sin (θ₂ - θ₁ - 2 * Real.pi) : ℂ) * Complex.I) = θ₂ - θ₁ - 2 * Real.pi := by
      rw [Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
    rw [harg]
    have hnot : ¬ (0 < θ₂ - θ₁ - 2 * Real.pi) := by linarith
    simp only [hnot, ↓reduceIte]
    ring

/-- `ccwAngle v v = 2π` for any unit vector `v`. -/
theorem ccwAngle_self_of_norm_eq_one {v : Plane} (hv : ‖v‖ = 1) : ccwAngle v v = 2 * Real.pi := by
  obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one hv
  conv_rhs => rw [← show (θ + 2 * Real.pi) - θ = 2 * Real.pi by ring]
  conv_lhs => arg 2; rw [← unitDir_add_two_pi θ]
  exact ccwAngle_unitDir_unitDir (by linarith [Real.pi_pos]) (by linarith)

/-- `ccwAngle v (-v) = π` for any unit vector `v`. -/
theorem ccwAngle_neg_self {v : Plane} (hv : ‖v‖ = 1) : ccwAngle v (-v) = Real.pi := by
  obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one hv
  rw [neg_unitDir, ccwAngle_unitDir_unitDir (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

/-- `ccwAngle` is invariant under simultaneous negation `(-v₁, -v₂)`. -/
theorem ccwAngle_neg_neg (v₁ v₂ : Plane) : ccwAngle (-v₁) (-v₂) = ccwAngle v₁ v₂ := by
  simp only [ccwAngle_eq, inner_neg_left, inner_neg_right, neg_neg, det2_neg_left, det2_neg_right]

/-- Complementary sum `ccwAngle v₁ v₂ + ccwAngle v₂ v₁ = 2π` for distinct unit vectors. -/
theorem ccwAngle_add_symm {v₁ v₂ : Plane} (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1) (hne : v₁ ≠ v₂) :
    ccwAngle v₁ v₂ + ccwAngle v₂ v₁ = 2 * Real.pi := by
  obtain ⟨θ₁, hθ₁, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  obtain ⟨θ₂, hθ₂, rfl⟩ := exists_unitDir_of_norm_eq_one h2
  have hθ_ne : θ₁ ≠ θ₂ := fun h ↦ hne (congrArg unitDir h)
  rcases lt_or_gt_of_ne hθ_ne with hlt | hgt
  · have h12 := ccwAngle_unitDir_unitDir (θ₁ := θ₁) (θ₂ := θ₂) (by linarith)
      (by linarith [hθ₁.1, hθ₂.2])
    have h21 : ccwAngle (unitDir θ₂) (unitDir θ₁) = (θ₁ + 2 * Real.pi) - θ₂ := by
      conv_lhs => arg 2; rw [← unitDir_add_two_pi θ₁]
      exact ccwAngle_unitDir_unitDir (by linarith [hθ₁.1, hθ₂.2]) (by linarith)
    linarith
  · have h21 := ccwAngle_unitDir_unitDir (θ₁ := θ₂) (θ₂ := θ₁) (by linarith)
      (by linarith [hθ₂.1, hθ₁.2])
    have h12 : ccwAngle (unitDir θ₁) (unitDir θ₂) = (θ₂ + 2 * Real.pi) - θ₁ := by
      conv_lhs => arg 2; rw [← unitDir_add_two_pi θ₂]
      exact ccwAngle_unitDir_unitDir (by linarith [hθ₂.1, hθ₁.2]) (by linarith)
    linarith

/-- Expressing `v₂` as rotation of `v₁` by `ccwAngle v₁ v₂`. -/
theorem planarRot_ccwAngle_eq {v₁ v₂ : Plane} (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1) :
    EuclideanGeometry.planarRot (ccwAngle v₁ v₂) v₁ = v₂ := by
  obtain ⟨θ₁, hθ₁, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  obtain ⟨θ₂, hθ₂, rfl⟩ := exists_unitDir_of_norm_eq_one h2
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith [hθ₁.1, hθ₂.2]),
      planarRot_unitDir, show θ₂ - θ₁ + θ₁ = θ₂ by ring]
  · rw [ccwAngle_self_of_norm_eq_one (norm_unitDir θ₁), planarRot_unitDir,
      add_comm, unitDir_add_two_pi]
  · have h12 : ccwAngle (unitDir θ₁) (unitDir θ₂) = (θ₂ + 2 * Real.pi) - θ₁ := by
      conv_lhs => arg 2; rw [← unitDir_add_two_pi θ₂]
      exact ccwAngle_unitDir_unitDir (by linarith [hθ₂.1, hθ₁.2]) (by linarith)
    rw [h12, planarRot_unitDir, show θ₂ + 2 * Real.pi - θ₁ + θ₁ = θ₂ + 2 * Real.pi by ring,
      unitDir_add_two_pi]

/-- Sign of `det2 v₁ v₂` equals the sign of `sin (ccwAngle v₁ v₂)`. -/
theorem det2_eq_sin_ccwAngle {v₁ v₂ : Plane} (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1) :
    det2 v₁ v₂ = Real.sin (ccwAngle v₁ v₂) := by
  obtain ⟨θ₁, _, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  have hv₂ := (planarRot_ccwAngle_eq (norm_unitDir θ₁) h2).symm
  rw [planarRot_unitDir] at hv₂
  conv_lhs => rw [hv₂]
  rw [det2_unitDir_unitDir]
  congr 1; ring

/-- Inner product of unit vectors equals `cos (ccwAngle v₁ v₂)`. -/
theorem inner_eq_cos_ccwAngle {v₁ v₂ : Plane} (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1) :
    inner ℝ v₁ v₂ = Real.cos (ccwAngle v₁ v₂) := by
  obtain ⟨θ₁, _, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  have hv₂ := (planarRot_ccwAngle_eq (norm_unitDir θ₁) h2).symm
  rw [planarRot_unitDir] at hv₂
  conv_lhs => rw [hv₂]
  rw [inner_unitDir_unitDir, show θ₁ - (ccwAngle (unitDir θ₁) v₂ + θ₁) =
    -ccwAngle (unitDir θ₁) v₂ by ring, Real.cos_neg]

/-- Additivity of `ccwAngle` along a counterclockwise triple `v₁ → w → v₂`. -/
theorem ccwAngle_add_of_lt {v₁ w v₂ : Plane} (h1 : ‖v₁‖ = 1) (hw : ‖w‖ = 1) (h2 : ‖v₂‖ = 1)
    (hlt : ccwAngle v₁ w < ccwAngle v₁ v₂) :
    ccwAngle v₁ w + ccwAngle w v₂ = ccwAngle v₁ v₂ := by
  obtain ⟨θ₁, _, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  have hweq : w = unitDir (θ₁ + ccwAngle (unitDir θ₁) w) := by
    have := (planarRot_ccwAngle_eq (norm_unitDir θ₁) hw).symm
    rwa [planarRot_unitDir, add_comm] at this
  have hv2eq : v₂ = unitDir (θ₁ + ccwAngle (unitDir θ₁) v₂) := by
    have := (planarRot_ccwAngle_eq (norm_unitDir θ₁) h2).symm
    rwa [planarRot_unitDir, add_comm] at this
  have hw2 : ccwAngle w v₂ = ccwAngle (unitDir θ₁) v₂ - ccwAngle (unitDir θ₁) w := by
    conv_lhs => rw [hweq, hv2eq]
    rw [ccwAngle_unitDir_unitDir (by linarith)
      (by linarith [ccwAngle_pos (unitDir θ₁) w, ccwAngle_le_two_pi (unitDir θ₁) v₂])]
    ring
  linarith

/-- Continuity of `v ↦ ccwAngle u v` away from `u` on the unit circle. -/
theorem continuousOn_ccwAngle_sphere {u : Plane} (hu : ‖u‖ = 1) :
    ContinuousOn (fun v : Plane ↦ ccwAngle u v) ({v : Plane | ‖v‖ = 1} \ {u}) := by
  intro v ⟨hv_norm, hv_ne⟩
  have hv_ne' : v ≠ u := fun h ↦ hv_ne (mem_singleton_iff.mpr h)
  have hα_pos : 0 < ccwAngle u v := ccwAngle_pos u v
  have hα_lt : ccwAngle u v < 2 * Real.pi := by
    have hle := ccwAngle_le_two_pi u v
    by_contra hge
    have heq : ccwAngle u v = 2 * Real.pi := le_antisymm hle (not_lt.mp hge)
    have hrot := planarRot_ccwAngle_eq hu hv_norm
    rw [heq] at hrot
    obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one hu
    rw [planarRot_unitDir, add_comm, unitDir_add_two_pi] at hrot
    exact hv_ne' hrot.symm
  -- Rewrite `ccwAngle u w` near `v` using `Complex.arg` of the rotated vector `rot (-θ_u - π) w`
  -- which avoids the branch cut at `(-∞, 0]` because `w ≠ u`!
  have hrepr : ∀ w : Plane, ‖w‖ = 1 → w ≠ u →
      ccwAngle u w =
        Complex.arg (((-inner ℝ u w : ℝ) : ℂ) + ((-det2 u w : ℝ) : ℂ) * Complex.I) + Real.pi := by
    intro w hw hwne
    have hcos := inner_eq_cos_ccwAngle hu hw
    have hsin := det2_eq_sin_ccwAngle hu hw
    have hlt2 : ccwAngle u w < 2 * Real.pi := by
      have hle := ccwAngle_le_two_pi u w
      by_contra hge
      have heq : ccwAngle u w = 2 * Real.pi := le_antisymm hle (not_lt.mp hge)
      have hrot := planarRot_ccwAngle_eq hu hw
      rw [heq] at hrot
      obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one hu
      rw [planarRot_unitDir, add_comm, unitDir_add_two_pi] at hrot
      exact hwne hrot.symm
    have hneg_cos : -inner ℝ u w = Real.cos (ccwAngle u w - Real.pi) := by
      rw [hcos, Real.cos_sub_pi]
    have hneg_sin : -det2 u w = Real.sin (ccwAngle u w - Real.pi) := by
      rw [hsin, Real.sin_sub_pi]
    rw [hneg_cos, hneg_sin, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [ccwAngle_pos u w], by linarith⟩]
    ring
  let g : Plane → ℂ := fun w ↦
    (((-inner ℝ u w : ℝ) : ℂ) + ((-det2 u w : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id).neg).add
      ((Complex.continuous_ofReal.comp (continuous_det2_right u).neg).mul continuous_const)
  have hg_slit : g v ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases him : (g v).im = 0
    · left
      have hdet0 : det2 u v = 0 := by
        have : (g v).im = -det2 u v := by simp [g]
        linarith
      rw [det2_eq_sin_ccwAngle hu hv_norm] at hdet0
      have hα_pi : ccwAngle u v = Real.pi := by
        rcases lt_trichotomy (ccwAngle u v) Real.pi with hlt | heq | hgt
        · linarith [Real.sin_pos_of_pos_of_lt_pi hα_pos hlt]
        · exact heq
        · have hsin_neg : Real.sin (ccwAngle u v) < 0 := by
            rw [show ccwAngle u v = (ccwAngle u v - Real.pi) + Real.pi by ring, Real.sin_add_pi]
            have h1 : 0 < ccwAngle u v - Real.pi := by linarith
            have h2 : ccwAngle u v - Real.pi < Real.pi := by linarith
            linarith [Real.sin_pos_of_pos_of_lt_pi h1 h2]
          linarith
      have hre : (g v).re = -inner ℝ u v := by simp [g]
      rw [hre, inner_eq_cos_ccwAngle hu hv_norm, hα_pi, Real.cos_pi]; norm_num
    · exact Or.inr him
  have hcont_at : ContinuousAt (fun w ↦ Complex.arg (g w) + Real.pi) v :=
    ((Complex.continuousAt_arg hg_slit).comp hg_cont.continuousAt).add continuousAt_const
  refine hcont_at.continuousWithinAt.congr (fun w ⟨hw_norm, hw_ne⟩ ↦ ?_) (hrepr v hv_norm hv_ne')
  exact hrepr w hw_norm (fun h ↦ hw_ne (mem_singleton_iff.mpr h))

/-! ### `𝒟`-pairs, gap coverage, and quadrant characterizations -/

/-- Every `𝒟`-pair in a direction set has counterclockwise angle at most `π`. -/
theorem ccwAngle_le_pi_of_isDPair {D : Set Plane} (hD : IsDirectionSet D)
    {v₁ v₂ : Plane} (hp : IsDPair D v₁ v₂) :
    ccwAngle v₁ v₂ ≤ Real.pi := by
  obtain ⟨hv₁, _, _, hno⟩ := isDPair_iff.mp hp
  have hneg : -v₁ ∈ D := neg_mem_of_mem_directionSet hD hv₁
  have hnot := hno (-v₁) hneg
  rw [ccwAngle_neg_self (norm_eq_one_of_mem_directionSet hD hv₁)] at hnot
  exact not_lt.mp hnot

/-- Negating both vectors of a `𝒟`-pair yields another `𝒟`-pair. -/
theorem isDPair_neg {D : Set Plane} (hD : IsDirectionSet D)
    {v₁ v₂ : Plane} (hp : IsDPair D v₁ v₂) :
    IsDPair D (-v₁) (-v₂) := by
  obtain ⟨hv₁, hv₂, hne, hno⟩ := isDPair_iff.mp hp
  refine isDPair_iff.mpr ⟨neg_mem_of_mem_directionSet hD hv₁,
    neg_mem_of_mem_directionSet hD hv₂, fun h ↦ hne (neg_inj.mp h), fun w hw ↦ ?_⟩
  rw [ccwAngle_neg_neg, ← ccwAngle_neg_neg (-v₁) w, neg_neg]
  exact hno (-w) (neg_mem_of_mem_directionSet hD hw)

/-- Density `directionDensity D ≤ π` for any direction set `D`. -/
theorem directionDensity_le_pi {D : Set Plane} (hD : IsDirectionSet D) :
    directionDensity D ≤ Real.pi := by
  rw [directionDensity_eq]
  by_cases hemp :
      (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)).Nonempty
  · refine csSup_le hemp ?_
    rintro _ ⟨⟨v₁, v₂⟩, hp, rfl⟩
    exact ccwAngle_le_pi_of_isDPair hD hp
  · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
    exact Real.pi_pos.le

/-- Density `directionDensity D ≥ 0` for any direction set `D`. -/
theorem directionDensity_nonneg (D : Set Plane) : 0 ≤ directionDensity D := by
  rw [directionDensity_eq]
  by_cases hemp :
      (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)).Nonempty
  · obtain ⟨y, hy⟩ := hemp
    have hbdd : BddAbove
        (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)) :=
      ⟨2 * Real.pi, by rintro _ ⟨⟨v₁, v₂⟩, _, rfl⟩; exact ccwAngle_le_two_pi v₁ v₂⟩
    rcases hy with ⟨⟨v₁, v₂⟩, hp, rfl⟩
    exact (ccwAngle_pos v₁ v₂).le.trans (le_csSup hbdd ⟨⟨v₁, v₂⟩, hp, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]

/-- For any `𝒟`-pair `(v₁, v₂)`, `ccwAngle v₁ v₂ ≤ directionDensity D`. -/
theorem ccwAngle_le_directionDensity {D : Set Plane} {v₁ v₂ : Plane} (hp : IsDPair D v₁ v₂) :
    ccwAngle v₁ v₂ ≤ directionDensity D := by
  rw [directionDensity_eq]
  have hbdd : BddAbove
      (({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)) :=
    ⟨2 * Real.pi, by rintro _ ⟨⟨u₁, u₂⟩, _, rfl⟩; exact ccwAngle_le_two_pi u₁ u₂⟩
  exact le_csSup hbdd ⟨⟨v₁, v₂⟩, hp, rfl⟩

/-- `allDirections` is a closed nonempty direction set with zero density. -/
theorem isDirectionSet_allDirections : IsDirectionSet allDirections :=
  isDirectionSet_iff.mpr ⟨fun _ hv ↦ mem_allDirections_iff.mp hv,
    fun v hv ↦ mem_allDirections_iff.mpr (by rw [norm_neg]; exact mem_allDirections_iff.mp hv)⟩

/-- `allDirections` is closed. -/
theorem isClosed_allDirections : IsClosed allDirections := by
  have heq : allDirections = {v : Plane | ‖v‖ = 1} := by
    ext v; exact mem_allDirections_iff
  rw [heq]
  exact isClosed_eq continuous_norm continuous_const

/-- `allDirections` has no `𝒟`-pairs. -/
theorem not_isDPair_allDirections (v₁ v₂ : Plane) : ¬ IsDPair allDirections v₁ v₂ := by
  intro hp
  obtain ⟨h1, _, _, hno⟩ := isDPair_iff.mp hp
  rw [mem_allDirections_iff] at h1
  obtain ⟨θ₁, _, rfl⟩ := exists_unitDir_of_norm_eq_one h1
  let α : ℝ := ccwAngle (unitDir θ₁) v₂
  have hα_pos : 0 < α := ccwAngle_pos _ _
  have hα_le : α ≤ 2 * Real.pi := ccwAngle_le_two_pi _ _
  let w : Plane := unitDir (θ₁ + α / 2)
  have hw_mem : w ∈ allDirections := mem_allDirections_iff.mpr (norm_unitDir _)
  have hw_ang : ccwAngle (unitDir θ₁) w = α / 2 := by
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
  exact hno w hw_mem (by rw [hw_ang]; linarith)

/-- `directionDensity allDirections = 0`. -/
theorem directionDensity_allDirections : directionDensity allDirections = 0 := by
  rw [directionDensity_eq]
  have hemp : ({p : Plane × Plane | IsDPair allDirections p.1 p.2}).image
      (fun p ↦ ccwAngle p.1 p.2) = ∅ := by
    ext x; simp [not_isDPair_allDirections]
  rw [hemp, Real.sSup_empty]

/-- For a closed nonempty direction set `D` and any unit vector `u ∉ D`, there exists a `𝒟`-pair
`(v₁, v₂)` strictly straddling `u` (i.e. `ccwAngle v₁ u < ccwAngle v₁ v₂`). -/
theorem exists_isDPair_containing {D : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hne : D.Nonempty) {u : Plane} (hu : ‖u‖ = 1) (huD : u ∉ D) :
    ∃ v₁ v₂, IsDPair D v₁ v₂ ∧ ccwAngle v₁ u < ccwAngle v₁ v₂ := by
  have hD_comp : IsCompact D := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Plane) 1) hclosed ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_one_of_mem_directionSet hD hv]
  have hD_sub : D ⊆ {v : Plane | ‖v‖ = 1} \ {u} := fun v hv ↦
    ⟨norm_eq_one_of_mem_directionSet hD hv, fun h ↦ huD (mem_singleton_iff.mp h ▸ hv)⟩
  have hcont : ContinuousOn (fun v : Plane ↦ ccwAngle u v) D :=
    (continuousOn_ccwAngle_sphere hu).mono hD_sub
  obtain ⟨v₂, hv₂D, hv₂_min⟩ := hD_comp.exists_isMinOn hne hcont
  obtain ⟨v₁, hv₁D, hv₁_max⟩ := hD_comp.exists_isMaxOn hne hcont
  have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₁D
  have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₂D
  have hv₁_ne_u : v₁ ≠ u := fun h ↦ huD (h ▸ hv₁D)
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    intro heq
    have hneg : -v₁ ∈ D := neg_mem_of_mem_directionSet hD hv₁D
    have hle1 : ccwAngle u v₁ ≤ ccwAngle u (-v₁) := by
      have := hv₂_min hneg; rwa [← heq] at this
    have hle2 : ccwAngle u (-v₁) ≤ ccwAngle u v₁ := hv₁_max hneg
    have hEq : ccwAngle u v₁ = ccwAngle u (-v₁) := le_antisymm hle1 hle2
    have hrot1 := planarRot_ccwAngle_eq hu hv₁_n
    have hrot2 := planarRot_ccwAngle_eq hu (norm_eq_one_of_mem_directionSet hD hneg)
    rw [← hEq, hrot1] at hrot2
    have hzero : v₁ = 0 := by
      have h2v : (2 : ℝ) • v₁ = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hrot2
      exact (smul_eq_zero.mp h2v).resolve_left two_ne_zero
    rw [hzero, norm_zero] at hv₁_n; norm_num at hv₁_n
  have hα2_le_α1 : ccwAngle u v₂ < ccwAngle u v₁ := by
    have hle : ccwAngle u v₂ ≤ ccwAngle u v₁ := hv₂_min hv₁D
    refine lt_of_le_of_ne hle fun heq ↦ hv₁_ne_v₂ ?_
    have h1 := planarRot_ccwAngle_eq hu hv₁_n
    have h2 := planarRot_ccwAngle_eq hu hv₂_n
    rw [← h1, ← h2, heq]
  have hv1u : ccwAngle v₁ u = 2 * Real.pi - ccwAngle u v₁ := by
    linarith [ccwAngle_add_symm hu hv₁_n hv₁_ne_u.symm]
  have hv1v2 : ccwAngle v₁ v₂ = 2 * Real.pi - ccwAngle u v₁ + ccwAngle u v₂ := by
    have h1 : ccwAngle v₂ v₁ = ccwAngle u v₁ - ccwAngle u v₂ := by
      linarith [ccwAngle_add_of_lt hu hv₂_n hv₁_n hα2_le_α1]
    linarith [ccwAngle_add_symm hv₁_n hv₂_n hv₁_ne_v₂]
  refine ⟨v₁, v₂, isDPair_iff.mpr ⟨hv₁D, hv₂D, hv₁_ne_v₂, fun w hw hlt ↦ ?_⟩,
    by linarith [ccwAngle_pos u v₂]⟩
  have hw_n : ‖w‖ = 1 := norm_eq_one_of_mem_directionSet hD hw
  have hmin_w : ccwAngle u v₂ ≤ ccwAngle u w := hv₂_min hw
  have hmax_w : ccwAngle u w ≤ ccwAngle u v₁ := hv₁_max hw
  by_cases hwv1 : w = v₁
  · subst hwv1; rw [ccwAngle_self_of_norm_eq_one hw_n] at hlt
    linarith [ccwAngle_le_two_pi w v₂]
  · have h1 : ccwAngle v₁ w = 2 * Real.pi - (ccwAngle u v₁ - ccwAngle u w) := by
      have hlt_w : ccwAngle u w < ccwAngle u v₁ := by
        refine lt_of_le_of_ne hmax_w fun heq ↦ hwv1 ?_
        have h1 := planarRot_ccwAngle_eq hu hw_n
        have h2 := planarRot_ccwAngle_eq hu hv₁_n
        rw [← h1, ← h2, heq]
      have hadd := ccwAngle_add_of_lt hu hw_n hv₁_n hlt_w
      linarith [ccwAngle_add_symm hv₁_n hw_n (Ne.symm hwv1)]
    linarith

/-- Half-plane characterization of `leftQuadrant v₁ v₂` when `det2 v₁ v₂ > 0`. -/
theorem leftQuadrant_eq_inter_leftHalfPlane {v₁ v₂ : Plane} (hdet : 0 < det2 v₁ v₂) :
    leftQuadrant v₁ v₂ = leftHalfPlane v₁ ∩ leftHalfPlane v₂ := by
  ext x
  rw [leftQuadrant_eq, mem_pspan_iff, mem_inter_iff, mem_leftHalfPlane_iff, mem_leftHalfPlane_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [det2_add_right, det2_smul_right', det2_smul_right', det2_neg_right, det2_self,
      det2_add_right, det2_smul_right', det2_smul_right', det2_neg_right, det2_comm v₁ v₂,
      det2_self]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨det2 v₂ x / det2 v₁ v₂, div_pos h2 hdet, det2 v₁ x / det2 v₁ v₂, div_pos h1 hdet, ?_⟩
    have hcram := det2_plucker v₁ v₂ x
    have hsub : det2 v₁ v₂ • x = det2 v₂ x • (-v₁) + det2 v₁ x • v₂ := by
      have h0 : det2 v₁ v₂ • x = -(det2 v₂ x • v₁ + det2 x v₁ • v₂) :=
        eq_neg_of_add_eq_zero_right hcram
      rw [h0, det2_comm v₁ x]; module
    calc x = (det2 v₁ v₂)⁻¹ • (det2 v₁ v₂ • x) := by
          rw [smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
      _ = (det2 v₁ v₂)⁻¹ • (det2 v₂ x • (-v₁) + det2 v₁ x • v₂) := by rw [hsub]
      _ = (det2 v₂ x / det2 v₁ v₂) • (-v₁) + (det2 v₁ x / det2 v₁ v₂) • v₂ := by
          simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 v₁ v₂)⁻¹]

/-- Half-plane characterization of `rightQuadrant v₁ v₂` when `det2 v₁ v₂ > 0`. -/
theorem rightQuadrant_eq_inter_rightHalfPlane {v₁ v₂ : Plane} (hdet : 0 < det2 v₁ v₂) :
    rightQuadrant v₁ v₂ = rightHalfPlane v₁ ∩ rightHalfPlane v₂ := by
  ext x
  rw [rightQuadrant_eq, mem_pspan_iff, mem_inter_iff, mem_rightHalfPlane_iff,
    mem_rightHalfPlane_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [det2_add_right, det2_smul_right', det2_smul_right', det2_neg_right, det2_self,
      det2_add_right, det2_smul_right', det2_smul_right', det2_neg_right, det2_comm v₁ v₂,
      det2_self]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨-det2 v₂ x / det2 v₁ v₂, div_pos (by linarith) hdet,
      -det2 v₁ x / det2 v₁ v₂, div_pos (by linarith) hdet, ?_⟩
    have hcram := det2_plucker v₁ v₂ x
    have hsub : det2 v₁ v₂ • x = (-det2 v₂ x) • v₁ + (-det2 v₁ x) • (-v₂) := by
      have h0 : det2 v₁ v₂ • x = -(det2 v₂ x • v₁ + det2 x v₁ • v₂) :=
        eq_neg_of_add_eq_zero_right hcram
      rw [h0, det2_comm v₁ x]; module
    calc x = (det2 v₁ v₂)⁻¹ • (det2 v₁ v₂ • x) := by
          rw [smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
      _ = (det2 v₁ v₂)⁻¹ • ((-det2 v₂ x) • v₁ + (-det2 v₁ x) • (-v₂)) := by rw [hsub]
      _ = (-det2 v₂ x / det2 v₁ v₂) • v₁ + (-det2 v₁ x / det2 v₁ v₂) • (-v₂) := by
          simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 v₁ v₂)⁻¹]

/-- Openness of `leftHalfPlane v`. -/
theorem isOpen_leftHalfPlane (v : Plane) : IsOpen (leftHalfPlane v) := by
  have heq : leftHalfPlane v = {x : Plane | 0 < det2 v x} := by
    ext x; exact mem_leftHalfPlane_iff
  rw [heq]
  exact isOpen_lt continuous_const (continuous_det2_right v)

/-- Openness of `rightHalfPlane v`. -/
theorem isOpen_rightHalfPlane (v : Plane) : IsOpen (rightHalfPlane v) := by
  have heq : rightHalfPlane v = {x : Plane | det2 v x < 0} := by
    ext x; exact mem_rightHalfPlane_iff
  rw [heq]
  exact isOpen_lt (continuous_det2_right v) continuous_const

/-- Openness of every `Q ∈ directionQuadrants D` when `directionDensity D < π`. -/
theorem isOpen_of_mem_directionQuadrants {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D < Real.pi) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D) :
    IsOpen Q := by
  rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
  · exact isOpen_leftHalfPlane v
  · exact isOpen_rightHalfPlane v
  · obtain ⟨hv₁, hv₂, _, _⟩ := isDPair_iff.mp hp
    have hlt : ccwAngle v₁ v₂ < Real.pi := (ccwAngle_le_directionDensity hp).trans_lt hα
    have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD hv₁)
        (norm_eq_one_of_mem_directionSet hD hv₂)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v₁ v₂) hlt
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet]
    exact (isOpen_rightHalfPlane v₁).inter (isOpen_rightHalfPlane v₂)
  · obtain ⟨hv₁, hv₂, _, _⟩ := isDPair_iff.mp hp
    have hlt : ccwAngle v₁ v₂ < Real.pi := (ccwAngle_le_directionDensity hp).trans_lt hα
    have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD hv₁)
        (norm_eq_one_of_mem_directionSet hD hv₂)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v₁ v₂) hlt
    rw [leftQuadrant_eq_inter_leftHalfPlane hdet]
    exact (isOpen_leftHalfPlane v₁).inter (isOpen_leftHalfPlane v₂)

/-- `dConvexHull D S` is closed whenever `directionDensity D < π`. -/
theorem isClosed_dConvexHull {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D < Real.pi) (S : Set Plane) :
    IsClosed (dConvexHull D S) := by
  rw [← isOpen_compl_iff]
  have heq : (dConvexHull D S)ᶜ = ⋃ I ∈ {I ∈ directionTranslates D | I ∩ S = ∅}, I := by
    ext x
    simp only [mem_compl_iff, mem_dConvexHull_iff, mem_iUnion, mem_ofPred_eq,
      Set.nonempty_iff_ne_empty]
    push Not
    constructor
    · rintro ⟨I, hI, hxI, hemp⟩; exact ⟨I, ⟨hI, hemp⟩, hxI⟩
    · rintro ⟨I, ⟨hI, hemp⟩, hxI⟩; exact ⟨I, hI, hxI, hemp⟩
  rw [heq]
  refine isOpen_biUnion fun I hI ↦ ?_
  rcases mem_directionTranslates_iff'.mp hI.1 with ⟨Q, hQ, p, rfl⟩
  have hopenQ : IsOpen Q := isOpen_of_mem_directionQuadrants hD hα hQ
  have htr : (fun x ↦ x + p) '' Q = (fun x ↦ x - p) ⁻¹' Q := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨y - p, hy, sub_add_cancel y p⟩
  rw [htr]
  exact hopenQ.preimage (continuous_id.sub continuous_const)

/-- `S ⊆ dConvexHull D S`. -/
theorem subset_dConvexHull (D S : Set Plane) : S ⊆ dConvexHull D S := fun x hx ↦
  mem_dConvexHull_iff.mpr fun _ _ hxI ↦ ⟨x, hxI, hx⟩

/-- Idempotence of `dConvexHull`: `dConvexHull D (dConvexHull D S) = dConvexHull D S`. -/
theorem dConvexHull_idem (D S : Set Plane) : dConvexHull D (dConvexHull D S) = dConvexHull D S := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_dConvexHull_iff] at hx ⊢
    intro I hI hxI
    obtain ⟨y, hyI, hyC⟩ := hx I hI hxI
    exact mem_dConvexHull_iff.mp hyC I hI hyI
  · exact subset_dConvexHull D (dConvexHull D S)

/-- For `allDirections`, `dConvexHull allDirections S = closure (convexHull ℝ S)`. -/
theorem dConvexHull_allDirections_eq_closure_convexHull (S : Set Plane) :
    dConvexHull allDirections S = closure (convexHull ℝ S) := by
  apply Subset.antisymm
  · intro x hx
    by_contra hnot
    obtain ⟨f, u, hfu, hfx⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S).closure isClosed_closure hnot
    let w : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
    have hfw : ∀ y, f y = inner ℝ w y := fun y ↦ by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane) (y := f) (x := y)
      simp [w]
    have hw_ne : w ≠ 0 := by
      intro h0
      have h1 : f x = 0 := by rw [hfw, h0, inner_zero_left]
      by_cases hSne : S.Nonempty
      · obtain ⟨y, hy⟩ := hSne
        have h2 : f y = 0 := by rw [hfw, h0, inner_zero_left]
        linarith [hfu y (subset_closure (subset_convexHull ℝ S hy))]
      · have hSemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
        have hI : (fun y ↦ y + (x - unitDir (Real.pi / 2))) '' leftHalfPlane (unitDir 0) ∈
            directionTranslates allDirections :=
          mem_directionTranslates_iff'.mpr ⟨leftHalfPlane (unitDir 0),
            mem_directionQuadrants_iff.mpr
              (Or.inl ⟨unitDir 0, mem_allDirections_iff.mpr (norm_unitDir 0), Or.inl rfl⟩),
            x - unitDir (Real.pi / 2), rfl⟩
        have hxI : x ∈ (fun y ↦ y + (x - unitDir (Real.pi / 2))) '' leftHalfPlane (unitDir 0) := by
          refine ⟨unitDir (Real.pi / 2), ?_, by dsimp only; abel⟩
          rw [mem_leftHalfPlane_iff, det2_unitDir_unitDir]; simp
        obtain ⟨_, _, hyS⟩ := mem_dConvexHull_iff.mp hx _ hI hxI
        rw [hSemp] at hyS; exact hyS
    let v : Plane := EuclideanGeometry.planarPoint (w 1 / ‖w‖) (-w 0 / ‖w‖)
    have hv_norm : ‖v‖ = 1 := by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hwsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, v,
          EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
        field_simp [hw_pos.ne']; nlinarith
      nlinarith [norm_nonneg v]
    have hdet_v : ∀ y : Plane, det2 v y = inner ℝ w y / ‖w‖ := fun y ↦ by
      rw [det2_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [v, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, star_trivial]
      ring
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let p : Plane := (u / ‖w‖ ^ 2) • w
    have hdet_p : det2 v p = u / ‖w‖ := by
      rw [hdet_v, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hw_pos.ne']
    let I : Set Plane := (fun y ↦ y + p) '' leftHalfPlane v
    have hI : I ∈ directionTranslates allDirections :=
      mem_directionTranslates_iff'.mpr ⟨leftHalfPlane v,
        mem_directionQuadrants_iff.mpr
          (Or.inl ⟨v, mem_allDirections_iff.mpr hv_norm, Or.inl rfl⟩),
        p, rfl⟩
    have hxI : x ∈ I := by
      refine ⟨x - p, ?_, sub_add_cancel x p⟩
      rw [mem_leftHalfPlane_iff, det2_sub_right, hdet_v, hdet_p, ← hfw]
      exact sub_pos.mpr (div_lt_div_of_pos_right hfx hw_pos)
    obtain ⟨_, ⟨z, hz, rfl⟩, hyS⟩ := mem_dConvexHull_iff.mp hx I hI hxI
    rw [mem_leftHalfPlane_iff] at hz
    have hfy_lt : f (z + p) < u := hfu (z + p) (subset_closure (subset_convexHull ℝ S hyS))
    have hdet_y : det2 v (z + p) = inner ℝ w (z + p) / ‖w‖ := hdet_v _
    rw [det2_add_right, hdet_p] at hdet_y
    rw [hfw] at hfy_lt
    have hlt_div : u / ‖w‖ < inner ℝ w (z + p) / ‖w‖ := by linarith
    linarith [(div_lt_div_iff_of_pos_right hw_pos).mp hlt_div]
  · have hcl : IsClosed (dConvexHull allDirections S) :=
      isClosed_dConvexHull isDirectionSet_allDirections
        (by rw [directionDensity_allDirections]; exact Real.pi_pos) S
    refine closure_minimal (convexHull_min (subset_dConvexHull allDirections S) ?_) hcl
    intro x hx y hy a b ha hb hab
    rw [mem_dConvexHull_iff] at hx hy ⊢
    intro I hI hcomb
    rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
    rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, _⟩
    · rcases hcomb with ⟨z, hz, hzeq⟩
      rw [mem_leftHalfPlane_iff] at hz
      have hpos : 0 < det2 v (a • x + b • y - p) := by
        have : a • x + b • y - p = z := by rw [← hzeq, add_sub_cancel_right]
        rwa [this]
      have hlin : det2 v (a • x + b • y - p) = a * det2 v (x - p) + b * det2 v (y - p) := by
        have h1 : a • x + b • y - p = a • (x - p) + b • (y - p) := by
          calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
            _ = a • (x - p) + b • (y - p) := by module
        rw [h1, det2_add_right, det2_smul_right', det2_smul_right']
      rw [hlin] at hpos
      have hor : 0 < det2 v (x - p) ∨ 0 < det2 v (y - p) := by
        by_contra hnot
        push Not at hnot
        nlinarith [hnot.1, hnot.2]
      rcases hor with hx' | hy'
      · exact hx _ hI ⟨x - p, mem_leftHalfPlane_iff.mpr hx', sub_add_cancel x p⟩
      · exact hy _ hI ⟨y - p, mem_leftHalfPlane_iff.mpr hy', sub_add_cancel y p⟩
    · rcases hcomb with ⟨z, hz, hzeq⟩
      rw [mem_rightHalfPlane_iff] at hz
      have hneg : det2 v (a • x + b • y - p) < 0 := by
        have : a • x + b • y - p = z := by rw [← hzeq, add_sub_cancel_right]
        rwa [this]
      have hlin : det2 v (a • x + b • y - p) = a * det2 v (x - p) + b * det2 v (y - p) := by
        have h1 : a • x + b • y - p = a • (x - p) + b • (y - p) := by
          calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
            _ = a • (x - p) + b • (y - p) := by module
        rw [h1, det2_add_right, det2_smul_right', det2_smul_right']
      rw [hlin] at hneg
      have hor : det2 v (x - p) < 0 ∨ det2 v (y - p) < 0 := by
        by_contra hnot
        push Not at hnot
        nlinarith [hnot.1, hnot.2]
      rcases hor with hx' | hy'
      · exact hx _ hI ⟨x - p, mem_rightHalfPlane_iff.mpr hx', sub_add_cancel x p⟩
      · exact hy _ hI ⟨y - p, mem_rightHalfPlane_iff.mpr hy', sub_add_cancel y p⟩
    · exact absurd hp (not_isDPair_allDirections v₁ v₂)

/-! ### Corollary 3.6 (`main.tex:816-843`) -/

/-- **Corollary 3.6, item 1** (`main.tex:819-820`):
For every direction set `D` and every set `A ⊆ ℝ²`, `dConvexHull D A` is `D`-convex. -/
theorem dConvexHull_isDConvex {D : Set Plane} (hD : IsDirectionSet D) (A : Set Plane) :
    IsDConvex D (dConvexHull D A) := by
  rw [isDConvex_iff_preconnected]
  intro x v hv
  rw [isPreconnected_iff_ordConnected]
  refine ⟨fun t₁ ht₁ t₃ ht₃ t₂ ht₂ ↦ ?_⟩
  change x + t₁ • v ∈ dConvexHull D A at ht₁
  change x + t₃ • v ∈ dConvexHull D A at ht₃
  change x + t₂ • v ∈ dConvexHull D A
  rw [mem_dConvexHull_iff]
  intro I hI hx₂I
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
  rcases hx₂I with ⟨z, hzQ, hz_eq⟩
  have hshift : ∀ t : ℝ, x + t • v - p = z + (t - t₂) • v := fun t ↦ by
    have : z = x + t₂ • v - p := by rw [← hz_eq, add_sub_cancel_right]
    rw [this]; module
  have hright_either : ∀ (v₁ v₂ : Plane), IsDPair D v₁ v₂ → z ∈ rightQuadrant v₁ v₂ →
      x + t₁ • v ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ ∨
      x + t₃ • v ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ := by
    intro v₁ v₂ hp hzR
    obtain ⟨hv₁, hv₂, _, hno⟩ := isDPair_iff.mp hp
    have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₁
    have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₂
    have hv_n : ‖v‖ = 1 := norm_eq_one_of_mem_directionSet hD hv
    have hle_pi := ccwAngle_le_pi_of_isDPair hD hp
    by_cases hlt_pi : ccwAngle v₁ v₂ < Real.pi
    · have hdet : 0 < det2 v₁ v₂ := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v₁ v₂) hlt_pi
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet] at hzR ⊢
      have hsame : (det2 v₁ v ≤ 0 ∧ det2 v₂ v ≤ 0) ∨ (0 ≤ det2 v₁ v ∧ 0 ≤ det2 v₂ v) := by
        by_contra hnot
        have hstrict : (0 < det2 v₁ v ∧ det2 v₂ v < 0) ∨ (det2 v₁ v < 0 ∧ 0 < det2 v₂ v) := by
          by_cases h1 : det2 v₁ v ≤ 0 <;> by_cases h2 : det2 v₂ v ≤ 0
          · exact absurd (Or.inl ⟨h1, h2⟩) hnot
          · exact Or.inr ⟨lt_of_le_of_ne h1 (fun h0 ↦ hnot (Or.inr ⟨h0.ge, le_of_not_ge h2⟩)),
              not_le.mp h2⟩
          · exact Or.inl ⟨not_le.mp h1,
              lt_of_le_of_ne h2 (fun h0 ↦ hnot (Or.inr ⟨le_of_not_ge h1, h0.ge⟩))⟩
          · exact absurd (Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩) hnot
        have hbad : ∀ w ∈ D, ¬ (0 < det2 v₁ w ∧ det2 v₂ w < 0) := by
          intro w hw ⟨hd1, hd2⟩
          have hw_n : ‖w‖ = 1 := norm_eq_one_of_mem_directionSet hD hw
          have hsin1 : 0 < Real.sin (ccwAngle v₁ w) := by
            rwa [← det2_eq_sin_ccwAngle hv₁_n hw_n]
          have hlt1 : ccwAngle v₁ w < Real.pi := by
            by_contra hge
            have hge' : Real.pi ≤ ccwAngle v₁ w := not_lt.mp hge
            have hsin_le : Real.sin (ccwAngle v₁ w) ≤ 0 := by
              rw [show ccwAngle v₁ w = (ccwAngle v₁ w - Real.pi) + Real.pi by ring,
                Real.sin_add_pi]
              linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle v₁ w - Real.pi)
                (by linarith) (by linarith [ccwAngle_le_two_pi v₁ w])]
            linarith
          have hge2 : ccwAngle v₁ v₂ ≤ ccwAngle v₁ w := not_lt.mp (hno w hw)
          by_cases heq2 : ccwAngle v₁ v₂ = ccwAngle v₁ w
          · have hweq : w = v₂ := by
              have h1 := planarRot_ccwAngle_eq hv₁_n hv₂_n
              have h2 := planarRot_ccwAngle_eq hv₁_n hw_n
              rw [← h1, ← h2, heq2]
            rw [hweq, det2_self] at hd2; exact lt_irrefl 0 hd2
          · have hgt2 : ccwAngle v₁ v₂ < ccwAngle v₁ w := lt_of_le_of_ne hge2 heq2
            have hadd := ccwAngle_add_of_lt hv₁_n hv₂_n hw_n hgt2
            have hsin2 : 0 < Real.sin (ccwAngle v₂ w) :=
              Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v₂ w) (by linarith [ccwAngle_pos v₁ v₂])
            rw [← det2_eq_sin_ccwAngle hv₂_n hw_n] at hsin2
            linarith
        rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hbad v hv ⟨h1, h2⟩
        · exact hbad (-v) (neg_mem_of_mem_directionSet hD hv)
            ⟨by rw [det2_neg_right]; linarith, by rw [det2_neg_right]; linarith⟩
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; refine ⟨x + t₃ • v - p, ⟨?_, ?_⟩, sub_add_cancel _ p⟩
        · rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
          nlinarith [mem_rightHalfPlane_iff.mp hzR.1, ht₂.2]
        · rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
          nlinarith [mem_rightHalfPlane_iff.mp hzR.2, ht₂.2]
      · left; refine ⟨x + t₁ • v - p, ⟨?_, ?_⟩, sub_add_cancel _ p⟩
        · rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
          nlinarith [mem_rightHalfPlane_iff.mp hzR.1, ht₂.1]
        · rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
          nlinarith [mem_rightHalfPlane_iff.mp hzR.2, ht₂.1]
    · have heq_pi : ccwAngle v₁ v₂ = Real.pi := le_antisymm hle_pi (not_lt.mp hlt_pi)
      have hv2_neg : v₂ = -v₁ := by
        have h1 := planarRot_ccwAngle_eq hv₁_n hv₂_n
        have h2 := planarRot_ccwAngle_eq hv₁_n (by rw [norm_neg]; exact hv₁_n)
        rw [ccwAngle_neg_self hv₁_n, ← heq_pi, h1] at h2
        exact h2
      have hv_pm : v = v₁ ∨ v = -v₁ := by
        by_contra hnot
        push Not at hnot
        have hne1 : v ≠ v₁ := hnot.1
        have hne2 : v ≠ -v₁ := hnot.2
        have hlt_or : ccwAngle v₁ v < Real.pi ∨ ccwAngle v₁ (-v) < Real.pi := by
          have hle1 : ccwAngle v₁ v ≠ Real.pi := fun hpi ↦ by
            have h1 := planarRot_ccwAngle_eq hv₁_n hv_n
            have h2 := planarRot_ccwAngle_eq hv₁_n (by rw [norm_neg]; exact hv₁_n)
            rw [ccwAngle_neg_self hv₁_n, ← hpi, h1] at h2
            exact hne2 h2
          rcases lt_or_gt_of_ne hle1 with hlt | hgt
          · exact Or.inl hlt
          · right
            have hadd := ccwAngle_add_of_lt hv₁_n (by rw [norm_neg]; exact hv₁_n) hv_n
              (by rw [ccwAngle_neg_self hv₁_n]; exact hgt)
            rw [ccwAngle_neg_self hv₁_n, ← ccwAngle_neg_neg (-v₁) v, neg_neg] at hadd
            have hlt2 : ccwAngle v₁ v < 2 * Real.pi := by
              have hle := ccwAngle_le_two_pi v₁ v
              by_contra hge
              have h2pi : ccwAngle v₁ v = 2 * Real.pi := le_antisymm hle (not_lt.mp hge)
              have hrot := planarRot_ccwAngle_eq hv₁_n hv_n
              rw [h2pi] at hrot
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hv₁_n
              rw [hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
              exact hne1 hrot.symm
            linarith
        rcases hlt_or with h1 | h2
        · exact hno v hv (by rw [heq_pi]; exact h1)
        · exact hno (-v) (neg_mem_of_mem_directionSet hD hv) (by rw [heq_pi]; exact h2)
      rw [rightQuadrant_eq, hv2_neg, neg_neg, mem_pspan_iff] at hzR
      obtain ⟨a, ha, b, hb, hz_eq'⟩ := hzR
      rcases hv_pm with hveq | hveq
      · right; refine ⟨x + t₃ • v - p, ?_, sub_add_cancel _ p⟩
        rw [rightQuadrant_eq, hv2_neg, neg_neg, mem_pspan_iff, hshift, hz_eq', hveq]
        refine ⟨a + (t₃ - t₂), by linarith [ht₂.2], b, hb, by module⟩
      · left; refine ⟨x + t₁ • v - p, ?_, sub_add_cancel _ p⟩
        rw [rightQuadrant_eq, hv2_neg, neg_neg, mem_pspan_iff, hshift, hz_eq', hveq]
        refine ⟨a + (t₂ - t₁), by linarith [ht₂.1], b, hb, by module⟩
  have heither : x + t₁ • v ∈ (fun y ↦ y + p) '' Q ∨ x + t₃ • v ∈ (fun y ↦ y + p) '' Q := by
    rcases mem_directionQuadrants_iff.mp hQ with ⟨u, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
    · rw [mem_leftHalfPlane_iff] at hzQ
      by_cases hdv : 0 ≤ det2 u v
      · right; refine ⟨x + t₃ • v - p, ?_, sub_add_cancel _ p⟩
        rw [mem_leftHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
        nlinarith [ht₂.2]
      · left; refine ⟨x + t₁ • v - p, ?_, sub_add_cancel _ p⟩
        rw [mem_leftHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
        nlinarith [ht₂.1]
    · rw [mem_rightHalfPlane_iff] at hzQ
      by_cases hdv : det2 u v ≤ 0
      · right; refine ⟨x + t₃ • v - p, ?_, sub_add_cancel _ p⟩
        rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
        nlinarith [ht₂.2]
      · left; refine ⟨x + t₁ • v - p, ?_, sub_add_cancel _ p⟩
        rw [mem_rightHalfPlane_iff, hshift, det2_add_right, det2_smul_right']
        nlinarith [ht₂.1]
    · exact hright_either v₁ v₂ hp hzQ
    · rw [leftQuadrant_eq_rightQuadrant_neg] at hzQ ⊢
      exact hright_either (-v₁) (-v₂) (isDPair_neg hD hp) hzQ
  rcases heither with h1 | h3
  · exact mem_dConvexHull_iff.mp ht₁ _ hI h1
  · exact mem_dConvexHull_iff.mp ht₃ _ hI h3

/-- **Corollary 3.6, item 2** (`main.tex:822-823`):
`dConvexHull D` is monotone in the point set: `A ⊆ B → dConvexHull D A ⊆ dConvexHull D B`. -/
theorem dConvexHull_mono (D : Set Plane) {A B : Set Plane} (hAB : A ⊆ B) :
    dConvexHull D A ⊆ dConvexHull D B := fun _ hx ↦
  mem_dConvexHull_iff.mpr fun I hI hxI ↦
    let ⟨y, hyI, hyA⟩ := mem_dConvexHull_iff.mp hx I hI hxI
    ⟨y, hyI, hAB hyA⟩

/-- **Corollary 3.6, item 3** (`main.tex:825-827`, sharp form):
For closed nonempty direction sets `D₁ ⊆ D₂`, `dConvexHull D₁ S ⊆ dConvexHull D₂ S` for every
`S ⊆ ℝ²`. (Closedness and nonemptiness of `D₁` are required; see
`corollary3_6_item3_counterexample_nonclosed`.) -/
theorem dConvexHull_mono_directions {D₁ D₂ : Set Plane}
    (hD₁ : IsDirectionSet D₁) (hD₂ : IsDirectionSet D₂)
    (hclosed₁ : IsClosed D₁) (hne₁ : D₁.Nonempty) (hsub : D₁ ⊆ D₂) (S : Set Plane) :
    dConvexHull D₁ S ⊆ dConvexHull D₂ S := by
  intro x hx
  rw [mem_dConvexHull_iff] at hx ⊢
  intro I hI hxI
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q₂, hQ₂, p, rfl⟩
  have hpush_open : ∀ (Q₁ Q₂' : Set Plane), Q₁ ∈ directionQuadrants D₁ →
      x ∈ (fun y ↦ y + p) '' Q₂' → IsOpen Q₂' →
      (∀ y ∈ Q₂', ∀ z ∈ Q₁, y + z ∈ Q₂') → Q₁.Nonempty →
      ((fun y ↦ y + p) '' Q₂' ∩ S).Nonempty := by
    intro Q₁ Q₂' hQ₁ hxI' hopen₂ hadd ⟨d, hd⟩
    rcases hxI' with ⟨w, hw, hweq⟩
    have hcont : Continuous (fun t : ℝ ↦ w - t • d) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have h0 : w - (0 : ℝ) • d ∈ Q₂' := by simpa using hw
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      ((hopen₂.preimage hcont).mem_nhds h0)
    have ht_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith
    have hw' : w - (δ / 2) • d ∈ Q₂' := hball ht_mem
    let p' : Plane := x - (δ / 2) • d
    have hI' : (fun y ↦ y + p') '' Q₁ ∈ directionTranslates D₁ :=
      mem_directionTranslates_iff'.mpr ⟨Q₁, hQ₁, p', rfl⟩
    have hcone₁ : ∀ r > (0 : ℝ), ∀ z ∈ Q₁, r • z ∈ Q₁ := by
      intro r hr z hz
      rcases mem_directionQuadrants_iff.mp hQ₁ with ⟨u, _, rfl | rfl⟩ | ⟨u₁, u₂, _, rfl | rfl⟩
      · rw [mem_leftHalfPlane_iff, det2_smul_right']
        exact mul_pos hr (mem_leftHalfPlane_iff.mp hz)
      · rw [mem_rightHalfPlane_iff, det2_smul_right']
        exact mul_neg_of_pos_of_neg hr (mem_rightHalfPlane_iff.mp hz)
      · rw [rightQuadrant_eq, mem_pspan_iff] at hz ⊢
        rcases hz with ⟨a, ha, b, hb, rfl⟩
        exact ⟨r * a, mul_pos hr ha, r * b, mul_pos hr hb, by module⟩
      · rw [leftQuadrant_eq, mem_pspan_iff] at hz ⊢
        rcases hz with ⟨a, ha, b, hb, rfl⟩
        exact ⟨r * a, mul_pos hr ha, r * b, mul_pos hr hb, by module⟩
    have hxI'' : x ∈ (fun y ↦ y + p') '' Q₁ :=
      ⟨(δ / 2) • d, hcone₁ (δ / 2) (by positivity) d hd, by dsimp only [p']; abel⟩
    obtain ⟨y, ⟨z, hzQ₁, rfl⟩, hyS⟩ := hx _ hI' hxI''
    refine ⟨z + p', ⟨(w - (δ / 2) • d) + z, hadd _ hw' z hzQ₁, ?_⟩, hyS⟩
    have hwp : w + p = x := hweq
    dsimp only [p']; rw [← hwp]; abel
  have hright_case : ∀ (w₁ w₂ : Plane), IsDPair D₂ w₁ w₂ →
      x ∈ (fun y ↦ y + p) '' rightQuadrant w₁ w₂ →
      ((fun y ↦ y + p) '' rightQuadrant w₁ w₂ ∩ S).Nonempty := by
    intro w₁ w₂ hp₂ hxR
    obtain ⟨hw₁, hw₂, _, hno₂⟩ := isDPair_iff.mp hp₂
    have hw₁_n : ‖w₁‖ = 1 := norm_eq_one_of_mem_directionSet hD₂ hw₁
    have hw₂_n : ‖w₂‖ = 1 := norm_eq_one_of_mem_directionSet hD₂ hw₂
    have hle_pi₂ := ccwAngle_le_pi_of_isDPair hD₂ hp₂
    by_cases hlt_pi₂ : ccwAngle w₁ w₂ < Real.pi
    · have hdet₂ : 0 < det2 w₁ w₂ := by
        rw [det2_eq_sin_ccwAngle hw₁_n hw₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos w₁ w₂) hlt_pi₂
      have hopen₂ : IsOpen (rightQuadrant w₁ w₂) := by
        rw [rightQuadrant_eq_inter_rightHalfPlane hdet₂]
        exact (isOpen_rightHalfPlane w₁).inter (isOpen_rightHalfPlane w₂)
      obtain ⟨θ₁, _, hθ₁⟩ := exists_unitDir_of_norm_eq_one hw₁_n
      let vm : Plane := unitDir (θ₁ + ccwAngle w₁ w₂ / 2)
      have hvm_ang : ccwAngle w₁ vm = ccwAngle w₁ w₂ / 2 := by
        dsimp only [vm]
        conv_lhs => arg 1; rw [hθ₁]
        rw [ccwAngle_unitDir_unitDir (by linarith [ccwAngle_pos w₁ w₂])
          (by linarith [Real.pi_pos])]
        ring
      have hvm_notD₂ : vm ∉ D₂ := fun hmem ↦
        hno₂ vm hmem (by rw [hvm_ang]; linarith [ccwAngle_pos w₁ w₂])
      obtain ⟨u₁, u₂, hpu, hlt_m⟩ := exists_isDPair_containing hD₁ hclosed₁ hne₁ (norm_unitDir _)
        (fun h ↦ hvm_notD₂ (hsub h))
      obtain ⟨hu₁, hu₂, _, _⟩ := isDPair_iff.mp hpu
      have hu₁_n : ‖u₁‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₁
      have hu₂_n : ‖u₂‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₂
      have hle_pi₁ := ccwAngle_le_pi_of_isDPair hD₁ hpu
      have hu₁_lt_of_ne : u₁ ≠ w₁ → ccwAngle u₁ w₁ < ccwAngle u₁ vm := by
        intro hu₁w₁
        by_contra hge
        have hle : ccwAngle u₁ vm ≤ ccwAngle u₁ w₁ := not_lt.mp hge
        by_cases heq : ccwAngle u₁ vm = ccwAngle u₁ w₁
        · have : vm = w₁ := by
            have h1 := planarRot_ccwAngle_eq hu₁_n (show ‖vm‖ = 1 from norm_unitDir _)
            have h2 := planarRot_ccwAngle_eq hu₁_n hw₁_n
            rw [← h1, ← h2, heq]
          exact hvm_notD₂ (this ▸ hw₁)
        · have hgt : ccwAngle u₁ vm < ccwAngle u₁ w₁ := lt_of_le_of_ne hle heq
          have hadd : ccwAngle u₁ vm + ccwAngle vm w₁ = ccwAngle u₁ w₁ :=
            ccwAngle_add_of_lt hu₁_n (norm_unitDir _) hw₁_n hgt
          have hne : w₁ ≠ vm := fun h ↦ hvm_notD₂ (h ▸ hw₁)
          have hmw1 : ccwAngle vm w₁ = 2 * Real.pi - ccwAngle w₁ w₂ / 2 := by
            linarith [ccwAngle_add_symm hw₁_n (norm_unitDir _) hne]
          have hsym := ccwAngle_add_symm hu₁_n hw₁_n hu₁w₁
          exact hno₂ u₁ (hsub hu₁) (by linarith [ccwAngle_pos u₁ vm, ccwAngle_pos w₁ w₂])
      have hw1m_le : ccwAngle w₁ vm ≤ ccwAngle u₁ vm := by
        by_cases hu₁w₁ : u₁ = w₁
        · rw [hu₁w₁]
        · linarith [ccwAngle_add_of_lt hu₁_n hw₁_n (norm_unitDir _) (hu₁_lt_of_ne hu₁w₁),
            ccwAngle_pos u₁ w₁]
      have hu₁_side : det2 w₁ u₁ ≤ 0 ∧ det2 w₂ u₁ ≤ 0 := by
        by_cases hu₁w₁ : u₁ = w₁
        · subst hu₁w₁; exact ⟨by rw [det2_self], by rw [det2_comm]; linarith⟩
        · have hu₁_lt : ccwAngle u₁ w₁ < ccwAngle u₁ vm := hu₁_lt_of_ne hu₁w₁
          have h1 : 0 < det2 u₁ w₁ := by
            rw [det2_eq_sin_ccwAngle hu₁_n hw₁_n]
            exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos u₁ w₁)
              (lt_trans hu₁_lt (lt_of_lt_of_le hlt_m hle_pi₁))
          have h2 : 0 ≤ det2 u₁ w₂ := by
            have hle_u2 : ccwAngle u₁ w₁ + ccwAngle w₁ w₂ ≤ ccwAngle u₁ u₂ := by
              by_contra hgt
              push Not at hgt
              have hadd_u2 := ccwAngle_add_of_lt hu₁_n hw₁_n hu₂_n (hu₁_lt.trans hlt_m)
              exact hno₂ u₂ (hsub hu₂) (by linarith)
            have hw2_eq : ccwAngle u₁ w₂ = ccwAngle u₁ w₁ + ccwAngle w₁ w₂ := by
              obtain ⟨φ, _, hφ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
              have hw1' : w₁ = unitDir (φ + ccwAngle u₁ w₁) := by
                have hrot : EuclideanGeometry.planarRot (ccwAngle u₁ w₁) (unitDir φ) = w₁ := by
                  rw [← hφ]; exact planarRot_ccwAngle_eq hu₁_n hw₁_n
                rw [planarRot_unitDir, add_comm] at hrot
                exact hrot.symm
              have hw2' : w₂ = unitDir (φ + ccwAngle u₁ w₁ + ccwAngle w₁ w₂) := by
                have hrot : EuclideanGeometry.planarRot (ccwAngle w₁ w₂)
                    (unitDir (φ + ccwAngle u₁ w₁)) = w₂ := by
                  rw [← hw1']; exact planarRot_ccwAngle_eq hw₁_n hw₂_n
                rw [planarRot_unitDir] at hrot
                conv_lhs => rw [← hrot]
                congr 1; ring
              conv_lhs => rw [hφ, hw2']
              rw [ccwAngle_unitDir_unitDir (by linarith [ccwAngle_pos u₁ w₁, ccwAngle_pos w₁ w₂])
                (by linarith [Real.pi_pos])]
              ring
            rw [det2_eq_sin_ccwAngle hu₁_n hw₂_n, hw2_eq]
            exact Real.sin_nonneg_of_nonneg_of_le_pi
              (by linarith [ccwAngle_pos u₁ w₁, ccwAngle_pos w₁ w₂]) (hle_u2.trans hle_pi₁)
          exact ⟨by rw [det2_comm]; linarith, by rw [det2_comm]; linarith⟩
      have hu₂_side : det2 w₁ (-u₂) ≤ 0 ∧ det2 w₂ (-u₂) ≤ 0 := by
        have hvm_u2 : ccwAngle vm u₂ = ccwAngle u₁ u₂ - ccwAngle u₁ vm := by
          linarith [ccwAngle_add_of_lt hu₁_n (norm_unitDir _) hu₂_n hlt_m]
        have hvm_w2 : ccwAngle vm w₂ = ccwAngle w₁ w₂ / 2 := by
          have hlt_m2 : ccwAngle w₁ vm < ccwAngle w₁ w₂ := by
            rw [hvm_ang]; linarith [ccwAngle_pos w₁ w₂]
          linarith [ccwAngle_add_of_lt hw₁_n (norm_unitDir _) hw₂_n hlt_m2]
        have hle_m : ccwAngle vm w₂ ≤ ccwAngle vm u₂ := by
          by_contra hlt
          push Not at hlt
          have hw1_u2 : ccwAngle w₁ u₂ = ccwAngle w₁ vm + ccwAngle vm u₂ := by
            have hvm' : vm = unitDir (θ₁ + ccwAngle w₁ vm) := by rw [hvm_ang]
            have hu2' : u₂ = unitDir (θ₁ + ccwAngle w₁ vm + ccwAngle vm u₂) := by
              have hrot : EuclideanGeometry.planarRot (ccwAngle vm u₂) vm = u₂ :=
                planarRot_ccwAngle_eq (show ‖vm‖ = 1 from norm_unitDir _) hu₂_n
              conv_lhs at hrot => arg 2; rw [hvm']
              rw [planarRot_unitDir] at hrot
              conv_lhs => rw [← hrot]
              congr 1; ring
            conv_lhs => rw [hθ₁, hu2']
            rw [ccwAngle_unitDir_unitDir (by linarith [ccwAngle_pos w₁ vm, ccwAngle_pos vm u₂])
              (by linarith [Real.pi_pos])]
            ring
          exact hno₂ u₂ (hsub hu₂) (by linarith)
        have h1 : 0 ≤ det2 w₁ u₂ := by
          have hsum_le : ccwAngle w₁ vm + ccwAngle vm u₂ ≤ Real.pi := by linarith
          have hw1_u2 : ccwAngle w₁ u₂ = ccwAngle w₁ vm + ccwAngle vm u₂ := by
            have hvm' : vm = unitDir (θ₁ + ccwAngle w₁ vm) := by rw [hvm_ang]
            have hu2' : u₂ = unitDir (θ₁ + ccwAngle w₁ vm + ccwAngle vm u₂) := by
              have hrot : EuclideanGeometry.planarRot (ccwAngle vm u₂) vm = u₂ :=
                planarRot_ccwAngle_eq (show ‖vm‖ = 1 from norm_unitDir _) hu₂_n
              conv_lhs at hrot => arg 2; rw [hvm']
              rw [planarRot_unitDir] at hrot
              conv_lhs => rw [← hrot]
              congr 1; ring
            conv_lhs => rw [hθ₁, hu2']
            rw [ccwAngle_unitDir_unitDir (by linarith [ccwAngle_pos w₁ vm, ccwAngle_pos vm u₂])
              (by linarith [Real.pi_pos])]
            ring
          rw [det2_eq_sin_ccwAngle hw₁_n hu₂_n, hw1_u2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith [ccwAngle_pos w₁ vm, ccwAngle_pos vm u₂]) hsum_le
        have h2 : 0 ≤ det2 w₂ u₂ := by
          by_cases hu₂w₂ : u₂ = w₂
          · rw [hu₂w₂, det2_self]
          · have hlt_m' : ccwAngle vm w₂ < ccwAngle vm u₂ := by
              refine lt_of_le_of_ne hle_m fun heq ↦ hu₂w₂ ?_
              have h1 := planarRot_ccwAngle_eq (show ‖vm‖ = 1 from norm_unitDir _) hw₂_n
              have h2 := planarRot_ccwAngle_eq (show ‖vm‖ = 1 from norm_unitDir _) hu₂_n
              rw [← h1, ← h2, heq]
            have hadd := ccwAngle_add_of_lt (show ‖vm‖ = 1 from norm_unitDir _) hw₂_n hu₂_n hlt_m'
            rw [det2_eq_sin_ccwAngle hw₂_n hu₂_n]
            exact Real.sin_nonneg_of_nonneg_of_le_pi (ccwAngle_pos _ _).le
              (by linarith [ccwAngle_pos vm w₂, ccwAngle_pos u₁ vm])
        exact ⟨by rw [det2_neg_right]; linarith, by rw [det2_neg_right]; linarith⟩
      refine hpush_open (rightQuadrant u₁ u₂) (rightQuadrant w₁ w₂)
        (mem_directionQuadrants_iff.mpr (Or.inr ⟨u₁, u₂, hpu, Or.inl rfl⟩)) hxR hopen₂
        (fun y hy z hz ↦ ?_)
        ⟨u₁ + (-u₂), by
          rw [rightQuadrant_eq, mem_pspan_iff]
          exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet₂] at hy ⊢
      rw [rightQuadrant_eq, mem_pspan_iff] at hz
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      rw [mem_inter_iff, mem_rightHalfPlane_iff, mem_rightHalfPlane_iff] at hy ⊢
      rw [det2_add_right, det2_add_right, det2_smul_right', det2_smul_right',
        det2_add_right, det2_add_right, det2_smul_right', det2_smul_right']
      exact ⟨by nlinarith [hy.1, hu₁_side.1, hu₂_side.1],
        by nlinarith [hy.2, hu₁_side.2, hu₂_side.2]⟩
    · have heq_pi : ccwAngle w₁ w₂ = Real.pi := le_antisymm hle_pi₂ (not_lt.mp hlt_pi₂)
      have hD₂_eq : D₂ = {w₁, -w₁} := by
        ext v; constructor
        · intro hv
          have hv_n : ‖v‖ = 1 := norm_eq_one_of_mem_directionSet hD₂ hv
          by_contra hnot
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          have hne1 : v ≠ w₁ := hnot.1
          have hne2 : v ≠ -w₁ := hnot.2
          have hne_pi : ccwAngle w₁ v ≠ Real.pi := fun hpi ↦ by
            have h1 := planarRot_ccwAngle_eq hw₁_n hv_n
            have h2 := planarRot_ccwAngle_eq hw₁_n (by rw [norm_neg]; exact hw₁_n)
            rw [ccwAngle_neg_self hw₁_n, ← hpi, h1] at h2
            exact hne2 h2
          rcases lt_or_gt_of_ne hne_pi with hlt | hgt
          · exact hno₂ v hv (by rw [heq_pi]; exact hlt)
          · have hadd := ccwAngle_add_of_lt hw₁_n (by rw [norm_neg]; exact hw₁_n) hv_n
              (by rw [ccwAngle_neg_self hw₁_n]; exact hgt)
            rw [ccwAngle_neg_self hw₁_n, ← ccwAngle_neg_neg (-w₁) v, neg_neg] at hadd
            have hlt2 : ccwAngle w₁ v < 2 * Real.pi := by
              have hle := ccwAngle_le_two_pi w₁ v
              by_contra hge
              have h2pi : ccwAngle w₁ v = 2 * Real.pi := le_antisymm hle (not_lt.mp hge)
              have hrot := planarRot_ccwAngle_eq hw₁_n hv_n
              rw [h2pi] at hrot
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hw₁_n
              rw [hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
              exact hne1 hrot.symm
            exact hno₂ (-v) (neg_mem_of_mem_directionSet hD₂ hv) (by rw [heq_pi]; linarith)
        · intro hv; rcases hv with rfl | rfl
          · exact hw₁
          · exact neg_mem_of_mem_directionSet hD₂ hw₁
      have hD₁_eq : D₁ = D₂ := by
        apply Subset.antisymm hsub
        obtain ⟨u, hu⟩ := hne₁
        have hu₂ : u ∈ ({w₁, -w₁} : Set Plane) := hD₂_eq ▸ hsub hu
        rw [hD₂_eq]
        intro v hv
        rcases hu₂ with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hu
        · exact neg_mem_of_mem_directionSet hD₁ hu
        · simpa using neg_mem_of_mem_directionSet hD₁ hu
        · exact hu
      have hI_D₁ : (fun y ↦ y + p) '' rightQuadrant w₁ w₂ ∈ directionTranslates D₁ := by
        rw [hD₁_eq]
        exact mem_directionTranslates_iff'.mpr ⟨rightQuadrant w₁ w₂,
          mem_directionQuadrants_iff.mpr (Or.inr ⟨w₁, w₂, hp₂, Or.inl rfl⟩), p, rfl⟩
      exact hx _ hI_D₁ hxR
  rcases mem_directionQuadrants_iff.mp hQ₂ with ⟨v, hvD₂, rfl | rfl⟩ | ⟨w₁, w₂, hp₂, rfl | rfl⟩
  · by_cases hvD₁ : v ∈ D₁
    · exact hx _ (mem_directionTranslates_iff'.mpr ⟨leftHalfPlane v,
        mem_directionQuadrants_iff.mpr (Or.inl ⟨v, hvD₁, Or.inl rfl⟩), p, rfl⟩) hxI
    · have hv_n : ‖v‖ = 1 := norm_eq_one_of_mem_directionSet hD₂ hvD₂
      obtain ⟨u₁, u₂, hpu, hlt⟩ := exists_isDPair_containing hD₁ hclosed₁ hne₁ hv_n hvD₁
      obtain ⟨hu₁, hu₂, _, _⟩ := isDPair_iff.mp hpu
      have hu₁_n : ‖u₁‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₁
      have hu₂_n : ‖u₂‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₂
      have hle_pi := ccwAngle_le_pi_of_isDPair hD₁ hpu
      have h1 : 0 < det2 v (-u₁) := by
        rw [det2_neg_right, ← det2_comm v u₁, det2_eq_sin_ccwAngle hu₁_n hv_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos u₁ v) (lt_of_lt_of_le hlt hle_pi)
      have h2 : 0 < det2 v u₂ := by
        have hadd := ccwAngle_add_of_lt hu₁_n hv_n hu₂_n hlt
        rw [det2_eq_sin_ccwAngle hv_n hu₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v u₂) (by linarith [ccwAngle_pos u₁ v])
      refine hpush_open (leftQuadrant u₁ u₂) (leftHalfPlane v)
        (mem_directionQuadrants_iff.mpr (Or.inr ⟨u₁, u₂, hpu, Or.inr rfl⟩)) hxI
        (isOpen_leftHalfPlane v) (fun y hy z hz ↦ ?_)
        ⟨(-u₁) + u₂, by
          rw [leftQuadrant_eq, mem_pspan_iff]
          exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩⟩
      rw [leftQuadrant_eq, mem_pspan_iff] at hz
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      rw [mem_leftHalfPlane_iff] at hy ⊢
      rw [det2_add_right, det2_add_right, det2_smul_right', det2_smul_right']
      nlinarith
  · by_cases hvD₁ : v ∈ D₁
    · exact hx _ (mem_directionTranslates_iff'.mpr ⟨rightHalfPlane v,
        mem_directionQuadrants_iff.mpr (Or.inl ⟨v, hvD₁, Or.inr rfl⟩), p, rfl⟩) hxI
    · have hv_n : ‖v‖ = 1 := norm_eq_one_of_mem_directionSet hD₂ hvD₂
      obtain ⟨u₁, u₂, hpu, hlt⟩ := exists_isDPair_containing hD₁ hclosed₁ hne₁ hv_n hvD₁
      obtain ⟨hu₁, hu₂, _, _⟩ := isDPair_iff.mp hpu
      have hu₁_n : ‖u₁‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₁
      have hu₂_n : ‖u₂‖ = 1 := norm_eq_one_of_mem_directionSet hD₁ hu₂
      have hle_pi := ccwAngle_le_pi_of_isDPair hD₁ hpu
      have h1 : det2 v u₁ < 0 := by
        rw [det2_comm, det2_eq_sin_ccwAngle hu₁_n hv_n]
        linarith [Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos u₁ v) (lt_of_lt_of_le hlt hle_pi)]
      have h2 : det2 v (-u₂) < 0 := by
        have hadd := ccwAngle_add_of_lt hu₁_n hv_n hu₂_n hlt
        rw [det2_neg_right, det2_eq_sin_ccwAngle hv_n hu₂_n]
        have hsin := Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v u₂)
          (by linarith [ccwAngle_pos u₁ v])
        linarith
      refine hpush_open (rightQuadrant u₁ u₂) (rightHalfPlane v)
        (mem_directionQuadrants_iff.mpr (Or.inr ⟨u₁, u₂, hpu, Or.inl rfl⟩)) hxI
        (isOpen_rightHalfPlane v) (fun y hy z hz ↦ ?_)
        ⟨u₁ + (-u₂), by
          rw [rightQuadrant_eq, mem_pspan_iff]
          exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp⟩⟩
      rw [rightQuadrant_eq, mem_pspan_iff] at hz
      rcases hz with ⟨a, ha, b, hb, rfl⟩
      rw [mem_rightHalfPlane_iff] at hy ⊢
      rw [det2_add_right, det2_add_right, det2_smul_right', det2_smul_right']
      nlinarith
  · exact hright_case w₁ w₂ hp₂ hxI
  · rw [leftQuadrant_eq_rightQuadrant_neg] at hxI ⊢
    exact hright_case (-w₁) (-w₂) (isDPair_neg hD₂ hp₂) hxI

end Papers.arxiv_1111_5340
