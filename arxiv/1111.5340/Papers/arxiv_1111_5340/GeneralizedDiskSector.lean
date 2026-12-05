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

public import Papers.arxiv_1111_5340.GeneralizedDiskCaps

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe-Sector Capture and Cap-Sector Counting for `𝒟`-Convex Hulls

This module provides the geometric capture lemma (`mem_dConvexHull_sector_safe`), the cap-sector
intersection count (`card_sectors_inter_cap_le`), and elementary logarithmic bounds used in the
proof of **Theorem 3.14** (`GeneralizedDiskHull.lean`).

## Main results

* `mem_dConvexHull_sector_safe`: safe adjacent-sector capture inside `dConvexHull D S`.
* `card_sectors_inter_cap_le`: upper bound on sectors meeting a circular cap of `unitDisk`.
* `log_le_twelve_rpow`, `log_div_rpow_three_quarters_le`: elementary logarithmic bounds.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Wide-arc property of quadrants and safe-sector capture -/

/-- Every `Q ∈ directionQuadrants D` (when `directionDensity D ≤ π / 2`) is closed under positive
scalar multiplication. -/
private theorem smul_mem_of_mem_directionQuadrants {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D)
    {t : ℝ} (ht : 0 < t) {v : Plane} (hv : v ∈ Q) : t • v ∈ Q := by
  have hlt_pi : directionDensity D < Real.pi := by linarith [Real.pi_pos]
  rcases mem_directionQuadrants_iff.mp hQ with ⟨u, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
  · rw [mem_leftHalfPlane_iff, det2_smul_right']
    exact mul_pos ht (mem_leftHalfPlane_iff.mp hv)
  · rw [mem_rightHalfPlane_iff, det2_smul_right']
    exact mul_neg_of_pos_of_neg ht (mem_rightHalfPlane_iff.mp hv)
  · have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1)
        (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
        ((ccwAngle_le_directionDensity hp).trans_lt hlt_pi)
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet] at hv ⊢
    exact ⟨mem_rightHalfPlane_iff.mpr (by
        rw [det2_smul_right']; exact mul_neg_of_pos_of_neg ht (mem_rightHalfPlane_iff.mp hv.1)),
      mem_rightHalfPlane_iff.mpr (by
        rw [det2_smul_right']; exact mul_neg_of_pos_of_neg ht (mem_rightHalfPlane_iff.mp hv.2))⟩
  · have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1)
        (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
        ((ccwAngle_le_directionDensity hp).trans_lt hlt_pi)
    rw [leftQuadrant_eq_inter_leftHalfPlane hdet] at hv ⊢
    exact ⟨mem_leftHalfPlane_iff.mpr (by
        rw [det2_smul_right']; exact mul_pos ht (mem_leftHalfPlane_iff.mp hv.1)),
      mem_leftHalfPlane_iff.mpr (by
        rw [det2_smul_right']; exact mul_pos ht (mem_leftHalfPlane_iff.mp hv.2))⟩

/-- Every `Q ∈ directionQuadrants D` (with `directionDensity D ≤ π / 2`) contains an open angular
arc of width at least `π - directionDensity D`. -/
private theorem exists_wide_arc_in_quadrant {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D) :
    ∃ φ₀ : ℝ, ∀ t > (0 : ℝ), ∀ φ ∈ Ioo φ₀ (φ₀ + (Real.pi - directionDensity D)),
      t • unitDir φ ∈ Q := by
  have hα0 : 0 ≤ directionDensity D := directionDensity_nonneg D
  have hright : ∀ v₁ v₂ : Plane, IsDPair D v₁ v₂ →
      ∃ φ₀ : ℝ, ∀ t > (0 : ℝ), ∀ φ ∈ Ioo φ₀ (φ₀ + (Real.pi - directionDensity D)),
        t • unitDir φ ∈ rightQuadrant v₁ v₂ := by
    intro v₁ v₂ hp
    have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
    have hv₂_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
    have hβ_pos : 0 < ccwAngle v₁ v₂ := ccwAngle_pos v₁ v₂
    have hβ_le : ccwAngle v₁ v₂ ≤ directionDensity D := ccwAngle_le_directionDensity hp
    have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
      exact Real.sin_pos_of_pos_of_lt_pi hβ_pos (by linarith [Real.pi_pos])
    obtain ⟨θ₁, _, hv₁_eq⟩ := exists_unitDir_of_norm_eq_one hv₁_n
    have hv₂_eq : v₂ = unitDir (θ₁ + ccwAngle v₁ v₂) := by
      have hrot := (planarRot_ccwAngle_eq hv₁_n hv₂_n).symm
      conv_rhs at hrot => arg 2; rw [hv₁_eq]
      rw [planarRot_unitDir, add_comm] at hrot
      exact hrot
    refine ⟨θ₁ + ccwAngle v₁ v₂ - Real.pi, fun t ht φ ⟨hφ1, hφ2⟩ ↦ ?_⟩
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet]
    refine ⟨mem_rightHalfPlane_iff.mpr ?_, mem_rightHalfPlane_iff.mpr ?_⟩
    · rw [hv₁_eq, det2_smul_right', det2_unitDir_unitDir]
      have hsin : Real.sin (φ - θ₁) < 0 := by
        rw [show φ - θ₁ = -(θ₁ - φ) by ring, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - φ) (by linarith) (by linarith)]
      nlinarith
    · rw [hv₂_eq, det2_smul_right', det2_unitDir_unitDir]
      have hsin : Real.sin (φ - (θ₁ + ccwAngle v₁ v₂)) < 0 := by
        rw [show φ - (θ₁ + ccwAngle v₁ v₂) = -((θ₁ + ccwAngle v₁ v₂) - φ) by ring, Real.sin_neg]
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := (θ₁ + ccwAngle v₁ v₂) - φ)
          (by linarith [Real.pi_pos]) (by linarith)]
      nlinarith
  rcases mem_directionQuadrants_iff.mp hQ with ⟨v, hv, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
  · obtain ⟨θ₀, _, hv_eq⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
    refine ⟨θ₀, fun t ht φ ⟨hφ1, hφ2⟩ ↦ ?_⟩
    rw [mem_leftHalfPlane_iff, hv_eq, det2_smul_right', det2_unitDir_unitDir]
    exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · obtain ⟨θ₁, _, hv_eq⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
    refine ⟨θ₁ - Real.pi, fun t ht φ ⟨hφ1, hφ2⟩ ↦ ?_⟩
    rw [mem_rightHalfPlane_iff, hv_eq, det2_smul_right', det2_unitDir_unitDir]
    have hsin : Real.sin (φ - θ₁) < 0 := by
      rw [show φ - θ₁ = -(θ₁ - φ) by ring, Real.sin_neg]
      linarith [Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - φ) (by linarith) (by linarith)]
    nlinarith
  · exact hright v₁ v₂ hp
  · rw [leftQuadrant_eq_rightQuadrant_neg]
    exact hright (-v₁) (-v₂) (isDPair_neg hD hp)

/-- Safe-triangle capture lemma: if `segment ℝ 0 p ⊆ dConvexHull D S` and
`segment ℝ 0 q ⊆ dConvexHull D S` with `0 < det2 p q`, `x = cp • p + cq • q` (`0 ≤ cp`, `0 ≤ cq`,
`cp + cq ≤ 1`), and `(‖p - q‖ ^ 2 / (2 * det2 p q)) * directionDensity D < 1 - cp - cq`, then
`x ∈ dConvexHull D S`. -/
private theorem mem_dConvexHull_of_segment_triangle {D S : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {p q x : Plane} {cp cq : ℝ}
    (hp_seg : segment ℝ (0 : Plane) p ⊆ dConvexHull D S)
    (hq_seg : segment ℝ (0 : Plane) q ⊆ dConvexHull D S)
    (hdet_pq : 0 < det2 p q) (hcp0 : 0 ≤ cp) (hcq0 : 0 ≤ cq) (hsum : cp + cq ≤ 1)
    (hx_eq : x = cp • p + cq • q)
    (hmargin : ‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D < 1 - cp - cq) :
    x ∈ dConvexHull D S := by
  -- Boundary rays `cp = 0` or `cq = 0` lie directly on `segment 0 q` or `segment 0 p`
  by_cases hcpz : cp = 0
  · apply hq_seg
    rw [segment_eq_image]
    refine ⟨cq, ⟨hcq0, by linarith⟩, ?_⟩
    dsimp only; rw [smul_zero, zero_add, hx_eq, hcpz, zero_smul, zero_add]
  by_cases hcqz : cq = 0
  · apply hp_seg
    rw [segment_eq_image]
    refine ⟨cp, ⟨hcp0, by linarith⟩, ?_⟩
    dsimp only; rw [smul_zero, zero_add, hx_eq, hcqz, zero_smul, add_zero]
  have hcp_pos : 0 < cp := lt_of_le_of_ne hcp0 (Ne.symm hcpz)
  have hcq_pos : 0 < cq := lt_of_le_of_ne hcq0 (Ne.symm hcqz)
  have hα0 : 0 ≤ directionDensity D := directionDensity_nonneg D
  have hrem_pos : 0 < 1 - cp - cq := by
    have : 0 ≤ ‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D := by positivity
    linarith
  by_contra hx_notC
  rw [mem_dConvexHull_iff] at hx_notC
  push Not at hx_notC
  obtain ⟨I, hI, hxI, hIS_empty⟩ := hx_notC
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, a, rfl⟩
  have htr := translate_subset_of_mem_directionQuadrants hD hα hQ hxI
  have hQ_miss_C : ∀ y ∈ dConvexHull D S, y - x ∉ Q := fun y hyC hyQ ↦ by
    have hyI : y ∈ (fun z ↦ z + a) '' Q := htr ⟨y - x, hyQ, sub_add_cancel y x⟩
    obtain ⟨s, hsI, hsS⟩ := mem_dConvexHull_iff.mp hyC _ hI hyI
    exact Set.eq_empty_iff_forall_notMem.mp hIS_empty s ⟨hsI, hsS⟩
  -- Key determinant identities for `p - x`, `q - x`, and `-x`
  have hdet_px_qx : det2 (p - x) (q - x) = (1 - cp - cq) * det2 p q := by
    have h1 : p - x = (1 - cp) • p + (-cq) • q := by rw [hx_eq]; module
    have h2 : q - x = (-cp) • p + (1 - cq) • q := by rw [hx_eq]; module
    rw [h1, h2, det2_add_left, det2_add_right, det2_add_right,
      det2_smul_left', det2_smul_left', det2_smul_left', det2_smul_left',
      det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right',
      det2_self, det2_self, det2_comm p q]
    ring
  have hdet_qx_0x : det2 (q - x) (-x) = cp * det2 p q := by
    have h1 : q - x = (-cp) • p + (1 - cq) • q := by rw [hx_eq]; module
    have h2 : -x = (-cp) • p + (-cq) • q := by rw [hx_eq]; module
    rw [h1, h2, det2_add_left, det2_add_right, det2_add_right,
      det2_smul_left', det2_smul_left', det2_smul_left', det2_smul_left',
      det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right',
      det2_self, det2_self, det2_comm p q]
    ring
  have hdet_0x_px : det2 (-x) (p - x) = cq * det2 p q := by
    have h1 : p - x = (1 - cp) • p + (-cq) • q := by rw [hx_eq]; module
    have h2 : -x = (-cp) • p + (-cq) • q := by rw [hx_eq]; module
    rw [h1, h2, det2_add_left, det2_add_right, det2_add_right,
      det2_smul_left', det2_smul_left', det2_smul_left', det2_smul_left',
      det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right',
      det2_self, det2_self, det2_comm p q]
    ring
  have hdet_px_qx_pos : 0 < det2 (p - x) (q - x) := by
    rw [hdet_px_qx]; exact mul_pos hrem_pos hdet_pq
  have hdet_qx_0x_pos : 0 < det2 (q - x) (-x) := by rw [hdet_qx_0x]; exact mul_pos hcp_pos hdet_pq
  have hdet_0x_px_pos : 0 < det2 (-x) (p - x) := by rw [hdet_0x_px]; exact mul_pos hcq_pos hdet_pq
  have hpx_pos : 0 < ‖p - x‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h, det2_eq] at hdet_px_qx_pos; simp at hdet_px_qx_pos
  have hqx_pos : 0 < ‖q - x‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h, det2_eq] at hdet_qx_0x_pos; simp at hdet_qx_0x_pos
  have h0x_pos : 0 < ‖-x‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h, det2_eq] at hdet_0x_px_pos; simp at hdet_0x_px_pos
  let up : Plane := (‖p - x‖)⁻¹ • (p - x)
  let uq : Plane := (‖q - x‖)⁻¹ • (q - x)
  let u0 : Plane := (‖-x‖)⁻¹ • (-x)
  have hup_n : ‖up‖ = 1 := by
    dsimp only [up]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hpx_pos.le,
      inv_mul_cancel₀ hpx_pos.ne']
  have huq_n : ‖uq‖ = 1 := by
    dsimp only [uq]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hqx_pos.le,
      inv_mul_cancel₀ hqx_pos.ne']
  have hu0_n : ‖u0‖ = 1 := by
    dsimp only [u0]; rw [norm_smul, norm_inv, Real.norm_of_nonneg h0x_pos.le,
      inv_mul_cancel₀ h0x_pos.ne']
  have hdet_up_uq : 0 < det2 up uq := by
    dsimp only [up, uq]; rw [det2_smul_left', det2_smul_right']; positivity
  have hdet_uq_u0 : 0 < det2 uq u0 := by
    dsimp only [uq, u0]; rw [det2_smul_left', det2_smul_right']; positivity
  have hdet_u0_up : 0 < det2 u0 up := by
    dsimp only [u0, up]; rw [det2_smul_left', det2_smul_right']; positivity
  have hang_lt_pi : ∀ {u v : Plane}, ‖u‖ = 1 → ‖v‖ = 1 → 0 < det2 u v → ccwAngle u v < Real.pi := by
    intro u v hu hv hd
    have hsin : 0 < Real.sin (ccwAngle u v) := by rwa [← det2_eq_sin_ccwAngle hu hv]
    by_contra hge
    have hge' : Real.pi ≤ ccwAngle u v := not_lt.mp hge
    have hsin_le : Real.sin (ccwAngle u v) ≤ 0 := by
      rw [show ccwAngle u v = (ccwAngle u v - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle u v - Real.pi)
        (by linarith) (by linarith [ccwAngle_le_two_pi u v])]
    linarith
  have hγ_lt_pi : ccwAngle up uq < Real.pi := hang_lt_pi hup_n huq_n hdet_up_uq
  have hα2_lt_pi : ccwAngle uq u0 < Real.pi := hang_lt_pi huq_n hu0_n hdet_uq_u0
  have hα3_lt_pi : ccwAngle u0 up < Real.pi := hang_lt_pi hu0_n hup_n hdet_u0_up
  have hup_ne_u0 : up ≠ u0 := fun h ↦ by
    rw [h, det2_self] at hdet_u0_up; exact lt_irrefl 0 hdet_u0_up
  have hup_u0_eq : ccwAngle up u0 = 2 * Real.pi - ccwAngle u0 up := by
    linarith [ccwAngle_add_symm hup_n hu0_n hup_ne_u0]
  have hγ_lt_u0 : ccwAngle up uq < ccwAngle up u0 := by
    have hsum_eq : ccwAngle up uq + ccwAngle uq u0 = ccwAngle up u0 := by
      -- Since `ccwAngle up uq + ccwAngle uq u0 ∈ (0, 2π)` and rotating `up` by it yields `u0`
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hup_n
      have huq_eq : uq = unitDir (θ + ccwAngle up uq) := by
        have hrot := (planarRot_ccwAngle_eq hup_n huq_n).symm
        conv_rhs at hrot => arg 2; rw [hθ]
        rw [planarRot_unitDir, add_comm] at hrot; exact hrot
      have hu0_eq : u0 = unitDir (θ + ccwAngle up uq + ccwAngle uq u0) := by
        have hrot := (planarRot_ccwAngle_eq huq_n hu0_n).symm
        conv_rhs at hrot => arg 2; rw [huq_eq]
        rw [planarRot_unitDir, add_comm] at hrot; exact hrot
      have h1 : ccwAngle up u0 = (θ + ccwAngle up uq + ccwAngle uq u0) - θ := by
        conv_lhs => rw [hθ, hu0_eq]
        exact ccwAngle_unitDir_unitDir (by linarith [ccwAngle_pos up uq, ccwAngle_pos uq u0])
          (by linarith)
      linarith
    linarith [ccwAngle_pos uq u0]
  -- Every unit vector `v ∈ Q` lies strictly inside the open arc `(up, uq)`
  have hQ_in_arc : ∀ v : Plane, ‖v‖ = 1 → v ∈ Q → ccwAngle up v < ccwAngle up uq := by
    intro v hv_n hvQ
    by_contra hge
    have hge' : ccwAngle up uq ≤ ccwAngle up v := not_lt.mp hge
    -- Helper: if `v` is a positive combination of `y₁ - x`, `y₂ - x` with `[y₁, y₂] ⊆ C`, absurd
    have hcontra_ray : ∀ y₁ y₂ : Plane, segment ℝ y₁ y₂ ⊆ dConvexHull D S →
        ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → 0 ≤ a₂ → 0 < a₁ + a₂ →
        v = a₁ • (y₁ - x) + a₂ • (y₂ - x) → False := by
      intro y₁ y₂ hseg a₁ a₂ ha₁ ha₂ hpos hv_comb
      let y : Plane := (a₁ / (a₁ + a₂)) • y₁ + (a₂ / (a₁ + a₂)) • y₂
      have hy_seg : y ∈ segment ℝ y₁ y₂ :=
        ⟨a₁ / (a₁ + a₂), a₂ / (a₁ + a₂), div_nonneg ha₁ hpos.le, div_nonneg ha₂ hpos.le,
          by field_simp [hpos.ne'], rfl⟩
      have hyx : y - x = (a₁ + a₂)⁻¹ • v := by
        rw [hv_comb, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
        dsimp only [y]
        have h1 : (a₁ / (a₁ + a₂)) + (a₂ / (a₁ + a₂)) = 1 := by field_simp [hpos.ne']
        calc (a₁ / (a₁ + a₂)) • y₁ + (a₂ / (a₁ + a₂)) • y₂ - x
            = (a₁ / (a₁ + a₂)) • y₁ + (a₂ / (a₁ + a₂)) • y₂ -
                ((a₁ / (a₁ + a₂)) + (a₂ / (a₁ + a₂))) • x := by rw [h1, one_smul]
          _ = (a₁ / (a₁ + a₂)) • (y₁ - x) + (a₂ / (a₁ + a₂)) • (y₂ - x) := by module
      exact hQ_miss_C y (hseg hy_seg)
        (hyx ▸ smul_mem_of_mem_directionQuadrants hD hα hQ (inv_pos.mpr hpos) hvQ)
    -- Check the 5 cases for `ccwAngle up v ∈ [ccwAngle up uq, 2π]`
    by_cases hv_uq : ccwAngle up v = ccwAngle up uq
    · have hveq : v = uq := by
        rw [← planarRot_ccwAngle_eq hup_n hv_n, ← planarRot_ccwAngle_eq hup_n huq_n, hv_uq]
      exact hQ_miss_C q (hq_seg (right_mem_segment ℝ 0 q))
        (by
          have : q - x = ‖q - x‖ • v := by
            rw [hveq]; dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hqx_pos.ne', one_smul]
          rw [this]; exact smul_mem_of_mem_directionQuadrants hD hα hQ hqx_pos hvQ)
    have hgt_uq : ccwAngle up uq < ccwAngle up v := lt_of_le_of_ne hge' (Ne.symm hv_uq)
    rcases lt_trichotomy (ccwAngle up v) (ccwAngle up u0) with hv_lt_u0 | hv_eq_u0 | hv_gt_u0
    · -- `v` lies strictly between `uq` and `u0`: ray from `x` hits `segment 0 q`
      have h1 := ccwAngle_add_of_lt hup_n huq_n hv_n hgt_uq
      have h2 := ccwAngle_add_of_lt hup_n hv_n hu0_n hv_lt_u0
      have h3 := ccwAngle_add_of_lt hup_n huq_n hu0_n hγ_lt_u0
      have hdet1 : 0 < det2 uq v := by
        rw [det2_eq_sin_ccwAngle huq_n hv_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (by linarith [ccwAngle_pos v u0])
      have hdet2 : 0 < det2 v u0 := by
        rw [det2_eq_sin_ccwAngle hv_n hu0_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (by linarith [ccwAngle_pos uq v])
      have hpl := det2_plucker uq u0 v
      have hv_comb : v = (det2 v u0 / det2 uq u0 * (‖q - x‖)⁻¹) • (q - x) +
          (det2 uq v / det2 uq u0 * (‖-x‖)⁻¹) • (0 - x) := by
        have hlin : det2 uq u0 • v = det2 v u0 • uq + det2 uq v • u0 := by
          have hc1 : det2 u0 v = -det2 v u0 := det2_comm v u0
          have hc2 : det2 v uq = -det2 uq v := det2_comm uq v
          rw [hc1, hc2] at hpl
          have hsub : det2 uq u0 • v = -((-det2 v u0) • uq + (-det2 uq v) • u0) := by
            exact eq_neg_of_add_eq_zero_right hpl
          rw [hsub]; module
        have hinv := congrArg ((det2 uq u0)⁻¹ • ·) hlin
        rw [smul_smul, inv_mul_cancel₀ hdet_uq_u0.ne', one_smul, smul_add, smul_smul,
          smul_smul] at hinv
        conv_lhs => rw [hinv]
        rw [zero_sub]
        dsimp only [uq, u0]
        rw [smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
      exact hcontra_ray q 0 (by rwa [segment_symm]) _ _ (by positivity) (by positivity)
        (by positivity) hv_comb
    · -- `v = u0`: `0 - x` is in `Q`
      have hveq : v = u0 := by
        rw [← planarRot_ccwAngle_eq hup_n hv_n, ← planarRot_ccwAngle_eq hup_n hu0_n, hv_eq_u0]
      exact hQ_miss_C 0 (hp_seg (left_mem_segment ℝ 0 p))
        (by
          have : (0 : Plane) - x = ‖-x‖ • v := by
            rw [zero_sub, hveq]; dsimp only [u0]
            rw [smul_smul, mul_inv_cancel₀ h0x_pos.ne', one_smul]
          rw [this]; exact smul_mem_of_mem_directionQuadrants hD hα hQ h0x_pos hvQ)
    · -- `ccwAngle up u0 < ccwAngle up v ≤ 2π`
      by_cases hv_2pi : ccwAngle up v = 2 * Real.pi
      · have hveq : v = up := by
          have hrot := planarRot_ccwAngle_eq hup_n hv_n
          rw [hv_2pi] at hrot
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hup_n
          rw [hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
          exact hrot.symm
        exact hQ_miss_C p (hp_seg (right_mem_segment ℝ 0 p))
          (by
            have : p - x = ‖p - x‖ • v := by
              rw [hveq]; dsimp only [up]; rw [smul_smul, mul_inv_cancel₀ hpx_pos.ne', one_smul]
            rw [this]; exact smul_mem_of_mem_directionQuadrants hD hα hQ hpx_pos hvQ)
      have hv_lt_2pi : ccwAngle up v < 2 * Real.pi :=
        lt_of_le_of_ne (ccwAngle_le_two_pi up v) hv_2pi
      have hne_up_v : up ≠ v := fun h ↦ by
        rw [← h, ccwAngle_self_of_norm_eq_one hup_n] at hv_lt_2pi; exact lt_irrefl _ hv_lt_2pi
      have h1 := ccwAngle_add_of_lt hup_n hu0_n hv_n hv_gt_u0
      have h2 := ccwAngle_add_symm hup_n hv_n hne_up_v
      have hdet1 : 0 < det2 u0 v := by
        rw [det2_eq_sin_ccwAngle hu0_n hv_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (by linarith)
      have hdet2 : 0 < det2 v up := by
        rw [det2_eq_sin_ccwAngle hv_n hup_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (by linarith)
      have hpl := det2_plucker u0 up v
      have hv_comb : v = (det2 v up / det2 u0 up * (‖-x‖)⁻¹) • (0 - x) +
          (det2 u0 v / det2 u0 up * (‖p - x‖)⁻¹) • (p - x) := by
        have hlin : det2 u0 up • v = det2 v up • u0 + det2 u0 v • up := by
          have hc1 : det2 up v = -det2 v up := det2_comm v up
          have hc2 : det2 v u0 = -det2 u0 v := det2_comm u0 v
          rw [hc1, hc2] at hpl
          have hsub : det2 u0 up • v = -((-det2 v up) • u0 + (-det2 u0 v) • up) :=
            eq_neg_of_add_eq_zero_right hpl
          rw [hsub]; module
        have hinv := congrArg ((det2 u0 up)⁻¹ • ·) hlin
        rw [smul_smul, inv_mul_cancel₀ hdet_u0_up.ne', one_smul, smul_add, smul_smul,
          smul_smul] at hinv
        conv_lhs => rw [hinv]
        rw [zero_sub]
        dsimp only [u0, up]
        rw [smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
      exact hcontra_ray 0 p hp_seg _ _ (by positivity) (by positivity) (by positivity) hv_comb
  -- Therefore the opening angle `ccwAngle up uq` must be at least `π - directionDensity D`
  have hγ_ge : Real.pi - directionDensity D ≤ ccwAngle up uq := by
    by_contra hlt
    have hlt' : ccwAngle up uq < Real.pi - directionDensity D := not_le.mp hlt
    obtain ⟨φ₀, hwide⟩ := exists_wide_arc_in_quadrant hD hα hQ
    let ε : ℝ := (Real.pi - directionDensity D - ccwAngle up uq) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let w : Plane := unitDir (φ₀ + ε)
    have hw_Q : w ∈ Q := by
      have := hwide 1 zero_lt_one (φ₀ + ε)
        ⟨by linarith, by dsimp only [ε]; linarith [ccwAngle_pos up uq]⟩
      simpa [w] using this
    have hw_lt : ccwAngle up w < ccwAngle up uq := hQ_in_arc w (norm_unitDir _) hw_Q
    have hadd := ccwAngle_add_of_lt hup_n (norm_unitDir _) huq_n hw_lt
    have huq_eq : uq = unitDir (φ₀ + ε + ccwAngle w uq) := by
      have hrot := (planarRot_ccwAngle_eq (norm_unitDir (φ₀ + ε)) huq_n).symm
      rw [planarRot_unitDir, add_comm] at hrot
      exact hrot
    have huq_Q : uq ∈ Q := by
      have hIoo : φ₀ + ε + ccwAngle w uq ∈ Ioo φ₀ (φ₀ + (Real.pi - directionDensity D)) := by
        refine ⟨by linarith [ccwAngle_pos w uq], ?_⟩
        dsimp only [ε]
        linarith [ccwAngle_pos up w]
      have := hwide 1 zero_lt_one (φ₀ + ε + ccwAngle w uq) hIoo
      simpa [← huq_eq] using this
    exact hQ_miss_C q (hq_seg (right_mem_segment ℝ 0 q))
      (by
        have : q - x = ‖q - x‖ • uq := by
          dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hqx_pos.ne', one_smul]
        rw [this]; exact smul_mem_of_mem_directionQuadrants hD hα hQ hqx_pos huq_Q)
  -- Law of cosines + sine bound contradicts `hmargin`
  have hcos_le : Real.cos (ccwAngle up uq) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  have hinner_le : inner ℝ (p - x) (q - x) ≤ 0 := by
    have heq : inner ℝ (p - x) (q - x) = ‖p - x‖ * ‖q - x‖ * Real.cos (ccwAngle up uq) := by
      have hp' : p - x = ‖p - x‖ • up := by
        dsimp only [up]; rw [smul_smul, mul_inv_cancel₀ hpx_pos.ne', one_smul]
      have hq' : q - x = ‖q - x‖ • uq := by
        dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hqx_pos.ne', one_smul]
      conv_lhs => rw [hp', hq']
      rw [inner_smul_left, inner_smul_right, inner_eq_cos_ccwAngle hup_n huq_n]
      simp only [conj_trivial]; ring
    rw [heq]
    nlinarith [mul_nonneg hpx_pos.le hqx_pos.le]
  have hnorm_ge : 2 * (‖p - x‖ * ‖q - x‖) ≤ ‖p - q‖ ^ 2 := by
    have hsq : ‖p - q‖ ^ 2 = ‖p - x‖ ^ 2 + ‖q - x‖ ^ 2 - 2 * inner ℝ (p - x) (q - x) := by
      have : p - q = (p - x) - (q - x) := by abel
      rw [this, norm_sub_sq_real]; ring
    nlinarith [sq_nonneg (‖p - x‖ - ‖q - x‖)]
  have hsin_le : Real.sin (ccwAngle up uq) ≤ directionDensity D := by
    rw [← Real.sin_pi_sub]
    calc Real.sin (Real.pi - ccwAngle up uq) ≤ Real.pi - ccwAngle up uq :=
          Real.sin_le (by linarith)
      _ ≤ directionDensity D := by linarith
  have hdet_eq_sin : det2 (p - x) (q - x) = ‖p - x‖ * ‖q - x‖ * Real.sin (ccwAngle up uq) := by
    have hp' : p - x = ‖p - x‖ • up := by
      dsimp only [up]; rw [smul_smul, mul_inv_cancel₀ hpx_pos.ne', one_smul]
    have hq' : q - x = ‖q - x‖ • uq := by
      dsimp only [uq]; rw [smul_smul, mul_inv_cancel₀ hqx_pos.ne', one_smul]
    conv_lhs => rw [hp', hq']
    rw [det2_smul_left', det2_smul_right', det2_eq_sin_ccwAngle hup_n huq_n]
    ring
  have hdet_le : det2 (p - x) (q - x) ≤ ‖p - q‖ ^ 2 / 2 * directionDensity D := by
    rw [hdet_eq_sin]
    exact mul_le_mul (by linarith) hsin_le
      (Real.sin_nonneg_of_nonneg_of_le_pi (ccwAngle_pos _ _).le hγ_lt_pi.le) (by positivity)
  rw [hdet_px_qx] at hdet_le
  have hdiv_le : 1 - cp - cq ≤ ‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D := by
    have h1 : (1 - cp - cq) * det2 p q ≤
        (‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D) * det2 p q := by
      have heq : (‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D) * det2 p q =
          ‖p - q‖ ^ 2 / 2 * directionDensity D := by field_simp [hdet_pq.ne']
      rwa [heq]
    exact le_of_mul_le_mul_right h1 hdet_pq
  linarith

/-- Safe adjacent-sector capture lemma for `dConvexHull`: if `m ≥ 100`, `p'`, `q'` lie in the
two sectors adjacent to sector `o` at radius `≥ R > 0` with `segment 0 p' ⊆ C`, `segment 0 q' ⊆ C`
(`C = dConvexHull D S`), then every `x` in sector `o` with
`‖x‖ < R * cos (3π / m) * (1 - 6π * directionDensity D / m)` belongs to `C`. -/
theorem mem_dConvexHull_sector_safe {D S : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {m : ℕ} (hm : 100 ≤ m) {R o : ℝ} (hR : 0 < R)
    {p' q' x : Plane}
    (hp' : p' ∈ annularSector 0 R 1 (o - 2 * Real.pi / m) (2 * Real.pi / m))
    (hq' : q' ∈ annularSector 0 R 1 (o + 2 * Real.pi / m) (2 * Real.pi / m))
    (hp_seg : segment ℝ (0 : Plane) p' ⊆ dConvexHull D S)
    (hq_seg : segment ℝ (0 : Plane) q' ⊆ dConvexHull D S)
    (hx : x ∈ annularSector 0 0 1 o (2 * Real.pi / m))
    (hx_rad : ‖x‖ < R * Real.cos (3 * Real.pi / m) * (1 - 6 * Real.pi * directionDensity D / m)) :
    x ∈ dConvexHull D S := by
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hθ0 : 0 ≤ 2 * Real.pi / (m : ℝ) := by positivity
  have hθ2 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) (by linarith)
  obtain ⟨ρp, hρp, φp, hφp, hp'_eq⟩ := mem_annularSector_zero_polar hR.le hθ0 hθ2 hp'
  obtain ⟨ρq, hρq, φq, hφq, hq'_eq⟩ := mem_annularSector_zero_polar hR.le hθ0 hθ2 hq'
  obtain ⟨ρx, hρx, φx, hφx, hx_eq⟩ := mem_annularSector_zero_polar le_rfl hθ0 hθ2 hx
  have hρp_pos : 0 < ρp := lt_of_lt_of_le hR hρp.1
  have hρq_pos : 0 < ρq := lt_of_lt_of_le hR hρq.1
  have hx_norm_eq : ‖x‖ = ρx := by
    rw [hx_eq, norm_smul, Real.norm_of_nonneg hρx.1, norm_unitDir, mul_one]
  -- Shrink `p'` and `q'` radially to equal radius `R`
  let p : Plane := R • unitDir φp
  let q : Plane := R • unitDir φq
  have hp_sub : segment ℝ (0 : Plane) p ⊆ dConvexHull D S := by
    intro y hy
    apply hp_seg
    rw [segment_eq_image] at hy ⊢
    rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t * (R / ρp), ⟨mul_nonneg ht0 (div_nonneg hR.le hρp_pos.le), ?_⟩, ?_⟩
    · have hle1 : R / ρp ≤ 1 := (div_le_one hρp_pos).mpr hρp.1
      nlinarith
    · dsimp only
      rw [smul_zero, zero_add, smul_zero, zero_add, hp'_eq, smul_smul, smul_smul]
      congr 1; field_simp [hρp_pos.ne']
  have hq_sub : segment ℝ (0 : Plane) q ⊆ dConvexHull D S := by
    intro y hy
    apply hq_seg
    rw [segment_eq_image] at hy ⊢
    rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t * (R / ρq), ⟨mul_nonneg ht0 (div_nonneg hR.le hρq_pos.le), ?_⟩, ?_⟩
    · have hle1 : R / ρq ≤ 1 := (div_le_one hρq_pos).mpr hρq.1
      nlinarith
    · dsimp only
      rw [smul_zero, zero_add, smul_zero, zero_add, hq'_eq, smul_smul, smul_smul]
      congr 1; field_simp [hρq_pos.ne']
  have hhalf_eq : 2 * Real.pi / (m : ℝ) / 2 = Real.pi / (m : ℝ) := by ring
  have h2_eq : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
  have h3_eq : 3 * Real.pi / (m : ℝ) = 3 * (Real.pi / (m : ℝ)) := by ring
  have h6_eq : 6 * Real.pi / (m : ℝ) = 6 * (Real.pi / (m : ℝ)) := by ring
  have hgap_lo : 2 * Real.pi / (m : ℝ) ≤ φq - φp := by linarith [hφp.2, hφq.1, hhalf_eq, h2_eq]
  have hgap_hi : φq - φp ≤ 6 * Real.pi / (m : ℝ) := by
    linarith [hφp.1, hφq.2, hhalf_eq, h2_eq, h6_eq]
  have h6lt : 6 * Real.pi / (m : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hmR (by positivity)]; nlinarith [Real.pi_pos]
  have hgap_pos : 0 < φq - φp := lt_of_lt_of_le (by positivity) hgap_lo
  have hgap_lt_pi : φq - φp < Real.pi := by linarith [Real.pi_pos]
  have hsin_gap_pos : 0 < Real.sin (φq - φp) := Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt_pi
  have hdet_pq : det2 p q = R ^ 2 * Real.sin (φq - φp) := by
    dsimp only [p, q]; rw [det2_smul_left', det2_smul_right', det2_unitDir_unitDir]; ring
  have hdet_pq_pos : 0 < det2 p q := by rw [hdet_pq]; positivity
  -- Express `x = cp • p + cq • q`
  have hφp_le_x : φp ≤ φx := by linarith [hφp.2, hφx.1, hhalf_eq]
  have hφx_le_q : φx ≤ φq := by linarith [hφx.2, hφq.1, hhalf_eq]
  let a : ℝ := Real.sin (φq - φx) / Real.sin (φq - φp)
  let b : ℝ := Real.sin (φx - φp) / Real.sin (φq - φp)
  have ha0 : 0 ≤ a := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_gap_pos.le
  have hb0 : 0 ≤ b := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_gap_pos.le
  have hdecomp : unitDir φx = a • unitDir φp + b • unitDir φq := by
    ext i; fin_cases i
    · change unitDir φx 0 = (a • unitDir φp + b • unitDir φq) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, a, b]
      field_simp [hsin_gap_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
    · change unitDir φx 1 = (a • unitDir φp + b • unitDir φq) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, a, b]
      field_simp [hsin_gap_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  let cp : ℝ := ρx / R * a
  let cq : ℝ := ρx / R * b
  have hx_comb : x = cp • p + cq • q := by
    rw [hx_eq, hdecomp, smul_add]
    dsimp only [cp, cq, p, q]
    rw [smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [hR.ne']
  have hcos_half_pos : 0 < Real.cos ((φq - φp) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_3_pos : 0 < Real.cos (3 * Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hmR, h3_eq],
      by linarith [h3_eq, h6_eq]⟩
  have hsin_half_pos : 0 < Real.sin ((φq - φp) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hab_le : a + b ≤ 1 / Real.cos (3 * Real.pi / (m : ℝ)) := by
    have hab_eq : a + b = Real.cos (φx - (φp + φq) / 2) / Real.cos ((φq - φp) / 2) := by
      dsimp only [a, b]
      rw [← add_div, Real.sin_add_sin, show φq - φp = 2 * ((φq - φp) / 2) by ring, Real.sin_two_mul]
      have h1 : (φq - φx + (φx - φp)) / 2 = (φq - φp) / 2 := by ring
      have h2 : (φq - φx - (φx - φp)) / 2 = -(φx - (φp + φq) / 2) := by ring
      rw [h1, h2, Real.cos_neg]
      field_simp [hsin_half_pos.ne', hcos_half_pos.ne']
    rw [hab_eq]
    have hcos_le : Real.cos (3 * Real.pi / (m : ℝ)) ≤ Real.cos ((φq - φp) / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [h3_eq, h6_eq]⟩
        ⟨by positivity, by linarith [h3_eq, h6_eq, Real.pi_pos]⟩ (by linarith [h3_eq, h6_eq])
    calc Real.cos (φx - (φp + φq) / 2) / Real.cos ((φq - φp) / 2)
        ≤ 1 / Real.cos ((φq - φp) / 2) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) hcos_half_pos.le
      _ ≤ 1 / Real.cos (3 * Real.pi / (m : ℝ)) := one_div_le_one_div_of_le hcos_3_pos hcos_le
  have hsum_lt : cp + cq < 1 - 6 * Real.pi * directionDensity D / (m : ℝ) := by
    have hcpq : cp + cq = ρx / R * (a + b) := by dsimp only [cp, cq]; ring
    rw [hcpq]
    have hρ_lt : ρx / (R * Real.cos (3 * Real.pi / (m : ℝ))) <
        1 - 6 * Real.pi * directionDensity D / (m : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hR hcos_3_pos), ← hx_norm_eq]
      linarith
    calc ρx / R * (a + b) ≤ ρx / R * (1 / Real.cos (3 * Real.pi / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hab_le (div_nonneg hρx.1 hR.le)
      _ = ρx / (R * Real.cos (3 * Real.pi / (m : ℝ))) := by ring
      _ < 1 - 6 * Real.pi * directionDensity D / (m : ℝ) := hρ_lt
  have hratio_le : ‖p - q‖ ^ 2 / (2 * det2 p q) ≤ 6 * Real.pi / (m : ℝ) := by
    have hnorm_sq : ‖p - q‖ ^ 2 = 4 * R ^ 2 * Real.sin ((φq - φp) / 2) ^ 2 := by
      have h1 : p - q = R • (unitDir φp - unitDir φq) := by dsimp only [p, q]; rw [smul_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg hR.le, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        unitDir_apply_zero, unitDir_apply_one]
      have hcos_sub := Real.cos_sub φq φp
      have hcos_half : Real.cos (φq - φp) = 1 - 2 * Real.sin ((φq - φp) / 2) ^ 2 := by
        have := Real.cos_two_mul' ((φq - φp) / 2)
        have hsq1 := Real.sin_sq_add_cos_sq ((φq - φp) / 2)
        rw [show 2 * ((φq - φp) / 2) = φq - φp by ring] at this
        linarith
      have hc1 := Real.sin_sq_add_cos_sq φp
      have hc2 := Real.sin_sq_add_cos_sq φq
      linear_combination R ^ 2 * hc1 + R ^ 2 * hc2 + 2 * R ^ 2 * hcos_sub - 2 * R ^ 2 * hcos_half
    have hsin_dbl : Real.sin (φq - φp) =
        2 * Real.sin ((φq - φp) / 2) * Real.cos ((φq - φp) / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    rw [hnorm_sq, hdet_pq, hsin_dbl]
    have hsimp : 4 * R ^ 2 * Real.sin ((φq - φp) / 2) ^ 2 /
        (2 * (R ^ 2 * (2 * Real.sin ((φq - φp) / 2) * Real.cos ((φq - φp) / 2)))) =
        Real.sin ((φq - φp) / 2) / Real.cos ((φq - φp) / 2) := by
      field_simp [hR.ne', hsin_half_pos.ne', hcos_half_pos.ne']; ring
    rw [hsimp]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ((φq - φp) / 2) := by
      have hle_pi3 : (φq - φp) / 2 ≤ Real.pi / 3 := by linarith
      calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
        _ ≤ Real.cos ((φq - φp) / 2) :=
          Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hle_pi3
    have hsin_le : Real.sin ((φq - φp) / 2) ≤ (φq - φp) / 2 := Real.sin_le (by linarith)
    calc Real.sin ((φq - φp) / 2) / Real.cos ((φq - φp) / 2)
        ≤ ((φq - φp) / 2) / (1 / 2) := by
          refine div_le_div₀ (by linarith) hsin_le (by norm_num) hcos_ge
      _ = φq - φp := by ring
      _ ≤ 6 * Real.pi / (m : ℝ) := hgap_hi
  have hmargin : ‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D < 1 - cp - cq := by
    have hα0 : 0 ≤ directionDensity D := directionDensity_nonneg D
    have h1 : ‖p - q‖ ^ 2 / (2 * det2 p q) * directionDensity D ≤
        6 * Real.pi * directionDensity D / (m : ℝ) := by
      rw [show 6 * Real.pi * directionDensity D / (m : ℝ) =
        (6 * Real.pi / (m : ℝ)) * directionDensity D by ring]
      exact mul_le_mul_of_nonneg_right hratio_le hα0
    linarith
  have hsum_le1 : cp + cq ≤ 1 := by
    have hα0 : 0 ≤ directionDensity D := directionDensity_nonneg D
    have : 0 ≤ 6 * Real.pi * directionDensity D / (m : ℝ) := by positivity
    linarith
  exact mem_dConvexHull_of_segment_triangle hD hα hp_sub hq_sub hdet_pq_pos
    (mul_nonneg (div_nonneg hρx.1 hR.le) ha0) (mul_nonneg (div_nonneg hρx.1 hR.le) hb0)
    hsum_le1 hx_comb hmargin

/-! ### Sector-cap intersection counting and elementary analytic bounds -/

/-- Number of sectors among `m` uniform angular sectors around `0` intersecting a circular cap `c`
of height `< 1` is at most `(m : ℝ) * c.baseLength / 4 + 3`. -/
theorem card_sectors_inter_cap_le {m : ℕ} (hm : 1 ≤ m) (c : DiskCap) (hh : c.height < 1)
    [DecidablePred fun j : Fin m ↦
      (annularSector 0 0 1 (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) (2 * Real.pi / (m : ℝ)) ∩
        c.toSet).Nonempty] :
    let sec : Fin m → Set Plane := fun j ↦
      annularSector 0 0 1 (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) (2 * Real.pi / (m : ℝ))
    ((Finset.univ.filter fun j : Fin m ↦ (sec j ∩ c.toSet).Nonempty).card : ℝ) ≤
      (m : ℝ) * c.baseLength / 4 + 3 := by
  intro sec
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨θc, _, hθc⟩ := exists_unitDir_of_norm_eq_one c.norm_direction
  let ψmax : ℝ := (Real.pi / 4) * c.baseLength
  have hψmax_nn : 0 ≤ ψmax := by
    dsimp only [ψmax]; rw [DiskCap.baseLength_eq]; positivity
  -- Every `j` hitting `c.toSet` has angle `2π j / m` within `ψmax + π / m` of `θc` mod `2π`
  have hang_hit : ∀ j : Fin m, (sec j ∩ c.toSet).Nonempty →
      ∃ s : ℤ, |2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - (θc + (s : ℝ) * (2 * Real.pi))| ≤
        ψmax + Real.pi / (m : ℝ) := by
    intro j ⟨p, hp_sec, hp_cap⟩
    rw [DiskCap.mem_toSet_iff] at hp_cap
    have hinner_ge : 1 - c.height ≤ inner ℝ p c.direction := hp_cap.2
    have h1h_pos : 0 < 1 - c.height := by linarith
    have hp_pos : 0 < ‖p‖ := by
      have hcs := real_inner_le_norm p c.direction
      rw [c.norm_direction, mul_one] at hcs
      linarith
    have hp_le1 : ‖p‖ ≤ 1 := mem_unitDisk_iff.mp hp_cap.1
    have hθ2 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
      div_le_self (by positivity) (by exact_mod_cast hm)
    obtain ⟨ρ', hρ', φ', hφ', hp'_eq⟩ :=
      mem_annularSector_zero_polar le_rfl (by positivity) hθ2 hp_sec
    have hρ'_eq : ρ' = ‖p‖ := by
      rw [hp'_eq, norm_smul, Real.norm_of_nonneg hρ'.1, norm_unitDir, mul_one]
    -- Shift `φ' - θc` by a multiple of `2π` into `[-π, π)`
    let d : ℝ := φ' - θc
    let s : ℤ := Int.floor ((d + Real.pi) / (2 * Real.pi))
    let δ : ℝ := d - (s : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hδ_lo : -Real.pi ≤ δ := by
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((d + Real.pi) / (2 * Real.pi)))
      dsimp only [δ]; linarith
    have hδ_hi : δ < Real.pi := by
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((d + Real.pi) / (2 * Real.pi)))
      dsimp only [δ]; linarith
    have hcos_ge : 1 - c.height ≤ Real.cos δ := by
      have hin : inner ℝ p c.direction = ‖p‖ * Real.cos δ := by
        conv_lhs => rw [hp'_eq, hθc, hρ'_eq]
        rw [inner_smul_left, inner_unitDir_unitDir]
        simp only [conj_trivial]
        congr 1
        have heq : φ' - θc = δ + (s : ℝ) * (2 * Real.pi) := by dsimp only [δ, d]; ring
        rw [heq, Real.cos_add_int_mul_two_pi]
      rw [hin] at hinner_ge
      have hcos_pos : 0 < Real.cos δ := by nlinarith
      nlinarith
    have hδ_abs_lt : |δ| ≤ Real.pi / 2 := by
      by_contra hgt
      have hgt' : Real.pi / 2 < |δ| := not_le.mp hgt
      have hcos_le : Real.cos |δ| ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hgt'.le
          (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      rw [Real.cos_abs] at hcos_le
      linarith
    have hsin_le : Real.sin |δ| ≤ c.baseLength / 2 := by
      have hsq : Real.sin |δ| ^ 2 ≤ (c.baseLength / 2) ^ 2 := by
        rw [DiskCap.baseLength_eq, show 2 * Real.sqrt (c.height * (2 - c.height)) / 2 =
          Real.sqrt (c.height * (2 - c.height)) by ring,
          Real.sq_sqrt (mul_nonneg c.height_nonneg (by linarith [c.height_le_two]))]
        have hsc := Real.sin_sq_add_cos_sq |δ|
        rw [Real.cos_abs] at hsc
        nlinarith [sq_nonneg (Real.cos δ - (1 - c.height))]
      have hsin_nn : 0 ≤ Real.sin |δ| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg δ) (by linarith [Real.pi_pos])
      have hb_nn : 0 ≤ c.baseLength / 2 := by rw [DiskCap.baseLength_eq]; positivity
      nlinarith
    have hδ_le_ψ : |δ| ≤ ψmax := by
      have hjordan : 2 / Real.pi * |δ| ≤ Real.sin |δ| :=
        Real.mul_le_sin (abs_nonneg δ) hδ_abs_lt
      have h1 : |δ| ≤ Real.pi / 2 * Real.sin |δ| := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have := mul_le_mul_of_nonneg_left hjordan (show 0 ≤ Real.pi / 2 by positivity)
        have hl : Real.pi / 2 * (2 / Real.pi * |δ|) = |δ| := by field_simp [hpi.ne']
        rwa [hl] at this
      dsimp only [ψmax]; nlinarith [Real.pi_pos]
    refine ⟨s, ?_⟩
    have hdiff_φ : |2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - φ'| ≤ Real.pi / (m : ℝ) := by
      rw [abs_le]
      have hhalf : 2 * Real.pi / (m : ℝ) / 2 = Real.pi / (m : ℝ) := by ring
      exact ⟨by linarith [hφ'.2, hhalf], by linarith [hφ'.1, hhalf]⟩
    have htri : |2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - (θc + (s : ℝ) * (2 * Real.pi))| ≤
        |2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - φ'| + |δ| := by
      have heq : 2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - (θc + (s : ℝ) * (2 * Real.pi)) =
          (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - φ') + δ := by dsimp only [δ, d]; ring
      rw [heq]; exact abs_add_le _ _
    linarith
  -- Count `j : Fin m` satisfying the modular interval condition
  let L : ℝ := ψmax * (m : ℝ) / (2 * Real.pi) + 1 / 2
  let k₀ : ℝ := θc * (m : ℝ) / (2 * Real.pi)
  let N : ℕ := Nat.floor (2 * L) + 2
  by_cases hbig : (m : ℝ) ≤ (N : ℝ)
  · have hcard : ((Finset.univ.filter fun j : Fin m ↦ (sec j ∩ c.toSet).Nonempty).card : ℝ) ≤
        (m : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hN_le : (N : ℝ) ≤ (m : ℝ) * c.baseLength / 4 + 3 := by
      dsimp only [N]
      push_cast
      have hfl : (Nat.floor (2 * L) : ℝ) ≤ 2 * L := Nat.floor_le (by dsimp only [L]; positivity)
      have h2L : 2 * L = (m : ℝ) * c.baseLength / 4 + 1 := by
        dsimp only [L, ψmax]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
      linarith
    exact hcard.trans (hbig.trans hN_le)
  -- Inject matching indices `j : Fin m` into `Fin N` via offset from `Int.floor (k₀ - L)`
  let base : ℤ := Int.floor (k₀ - L)
  let F : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (sec j ∩ c.toSet).Nonempty
  have hmem_range : ∀ j ∈ F, ∃ t : Fin N,
      ((j.1 : ℤ) - (base + (t.1 : ℤ))) % (m : ℤ) = 0 := by
    intro j hj
    obtain ⟨s, hs⟩ := hang_hit j (Finset.mem_filter.mp hj).2
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hscale : |(j.1 : ℝ) - (k₀ + (s : ℝ) * (m : ℝ))| ≤ L := by
      have heq : (j.1 : ℝ) - (k₀ + (s : ℝ) * (m : ℝ)) =
          (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - (θc + (s : ℝ) * (2 * Real.pi))) *
            ((m : ℝ) / (2 * Real.pi)) := by
        dsimp only [k₀]; field_simp [hmR.ne', h2pi.ne']
      rw [heq, abs_mul, abs_of_pos (div_pos hmR h2pi)]
      have hmul := mul_le_mul_of_nonneg_right hs (div_nonneg hmR.le h2pi.le)
      have hrhs : (ψmax + Real.pi / (m : ℝ)) * ((m : ℝ) / (2 * Real.pi)) = L := by
        dsimp only [L]; field_simp [hmR.ne', h2pi.ne']
      rwa [hrhs] at hmul
    let z : ℤ := (j.1 : ℤ) - s * (m : ℤ) - base
    have hz_ge : 0 ≤ z := by
      have h1 : (base : ℝ) ≤ k₀ - L := Int.floor_le _
      have h2 : k₀ - L ≤ (j.1 : ℝ) - (s : ℝ) * (m : ℝ) := by linarith [(abs_le.mp hscale).1]
      have hzR : (0 : ℝ) ≤ (z : ℝ) := by dsimp only [z]; push_cast; linarith
      exact_mod_cast hzR
    have hz_lt : z < (N : ℤ) := by
      have h1 : k₀ - L < (base : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : (j.1 : ℝ) - (s : ℝ) * (m : ℝ) ≤ k₀ + L := by linarith [(abs_le.mp hscale).2]
      have h3 : 2 * L < (Nat.floor (2 * L) : ℝ) + 1 := Nat.lt_floor_add_one (2 * L)
      have hzR : (z : ℝ) < (N : ℝ) := by dsimp only [z, N]; push_cast; linarith
      exact_mod_cast hzR
    refine ⟨⟨z.toNat, by omega⟩, ?_⟩
    have hzt : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz_ge
    rw [hzt]
    have hdiv : (j.1 : ℤ) - (base + z) = s * (m : ℤ) := by dsimp only [z]; ring
    rw [hdiv, Int.mul_emod_left]
  choose f hf using fun j : {j // j ∈ F} ↦ hmem_range j.1 j.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha := hf a
    have hb := hf b
    rw [← hab] at hb
    have hdiff : ((a.1.1 : ℤ) - (b.1.1 : ℤ)) % (m : ℤ) = 0 := by
      have heq : (a.1.1 : ℤ) - (b.1.1 : ℤ) =
          ((a.1.1 : ℤ) - (base + ((f a).1 : ℤ))) - ((b.1.1 : ℤ) - (base + ((f a).1 : ℤ))) := by
        ring
      rw [heq, Int.sub_emod, ha, hb, sub_self, Int.zero_emod]
    have hlt_a : (a.1.1 : ℤ) < (m : ℤ) := by exact_mod_cast a.1.2
    have hlt_b : (b.1.1 : ℤ) < (m : ℤ) := by exact_mod_cast b.1.2
    have hdiv : (m : ℤ) ∣ (a.1.1 : ℤ) - (b.1.1 : ℤ) := Int.dvd_of_emod_eq_zero hdiff
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    have heq : (a.1.1 : ℤ) = (b.1.1 : ℤ) := by linarith
    exact Subtype.ext (Fin.ext (by exact_mod_cast heq))
  have hcard_le : F.card ≤ N := by
    have := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_coe, Fintype.card_fin] using this
  have hcardR : (F.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard_le
  have hN_le : (N : ℝ) ≤ (m : ℝ) * c.baseLength / 4 + 3 := by
    dsimp only [N]; push_cast
    have hfl : (Nat.floor (2 * L) : ℝ) ≤ 2 * L := Nat.floor_le (by dsimp only [L]; positivity)
    have h2L : 2 * L = (m : ℝ) * c.baseLength / 4 + 1 := by
      dsimp only [L, ψmax]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    linarith
  exact hcardR.trans hN_le

/-- Elementary logarithm bound `Real.log n ≤ 12 * n ^ (1 / 12)` for all `n ≥ 1`. -/
theorem log_le_twelve_rpow {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn_pos _
  have h1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hn_pos] at h1
  linarith

/-- Elementary bound `(Real.log n / n) ^ (3 / 4) ≤ 12 * n ^ (-2 / 3)` for all `n ≥ 1`. -/
theorem log_div_rpow_three_quarters_le {n : ℕ} (hn : 1 ≤ n) :
    (Real.log (n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 4) ≤ 12 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 12 * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
    calc Real.log (n : ℝ) / (n : ℝ)
        ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) / (n : ℝ) :=
          div_le_div_of_nonneg_right (log_le_twelve_rpow hn) hn_pos.le
      _ = 12 * ((n : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = 12 * (n : ℝ) ^ (-(11 : ℝ) / 12) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hpow := Real.rpow_le_rpow (div_nonneg hlog_nn hn_pos.le) h1 (by positivity : (0 : ℝ) ≤ 3 / 4)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hn_pos.le] at hpow
  have h12 : (12 : ℝ) ^ ((3 : ℝ) / 4) ≤ 12 := by
    calc (12 : ℝ) ^ ((3 : ℝ) / 4) ≤ (12 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 12 := Real.rpow_one 12
  have hexp : (n : ℝ) ^ (-(11 : ℝ) / 12 * (3 / 4)) ≤ (n : ℝ) ^ (-(2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc (Real.log (n : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 4)
      ≤ (12 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (-(11 : ℝ) / 12 * (3 / 4)) := hpow
    _ ≤ 12 * (n : ℝ) ^ (-(2 : ℝ) / 3) :=
        mul_le_mul h12 hexp (Real.rpow_nonneg hn_pos.le _) (by positivity)


end Papers.arxiv_1111_5340
