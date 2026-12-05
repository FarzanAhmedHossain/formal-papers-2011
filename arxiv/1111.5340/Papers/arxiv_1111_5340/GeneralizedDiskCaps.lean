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

public import Papers.arxiv_1111_5340.DirectionStaircase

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
# Large Inscribed Disk and Unsafe Cap Coverings for `𝒟`-Convex Hulls (Lemmas 3.11 and 3.13)

This module proves the two geometric probability and covering lemmas used in the proof of
Theorem 3.14 for generalized `𝒟`-convex hulls of random point sets in the unit disk:

* **Lemma 3.11** (`lemma:big:disk`, `main.tex:933-942`): for any direction set `D` with
  `directionDensity D ≤ π / 2`, the `D`-convex hull of `n` i.i.d. uniform points in `unitDisk`
  contains `disk (1 - c √(log n / n))` in its interior with probability at least `1 - n⁻¹⁰`.
* **Lemma 3.13** (`lamma:bad:bad:bad:caps`, `main.tex:1028-1038`): the unsafe region
  `unsafeSet D r` relative to `disk r` is covered by at most `16` circular caps of `unitDisk`
  with height `O(1 - r)` and base length `O(√(1 - r²))`.

## Main results

* `exists_badEvent_big_disk`: explicit `c = 40` measurable bad-event form of Lemma 3.11.
* `lemma_big_disk`: **Lemma 3.11** (`lemma:big:disk`, `main.tex:933-942`).
* `unsafeSet_covered_by_caps`: general `≤ 16`-cap covering for all `0 ≤ r ≤ 1`.
* `lemma_unsafe_caps`: **Lemma 3.13** (`lamma:bad:bad:bad:caps`, `main.tex:1028-1038`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Helper geometry for quadrants and angular sectors -/

/-- Every quadrant or half-plane `Q ∈ directionQuadrants D` (when `directionDensity D ≤ π / 2`)
is closed under vector addition. -/
theorem add_mem_of_mem_directionQuadrants {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D)
    {y z : Plane} (hy : y ∈ Q) (hz : z ∈ Q) : y + z ∈ Q := by
  have hlt_pi : directionDensity D < Real.pi := by linarith [Real.pi_pos]
  rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
  · rw [mem_leftHalfPlane_iff, det2_add_right]
    linarith [mem_leftHalfPlane_iff.mp hy, mem_leftHalfPlane_iff.mp hz]
  · rw [mem_rightHalfPlane_iff, det2_add_right]
    linarith [mem_rightHalfPlane_iff.mp hy, mem_rightHalfPlane_iff.mp hz]
  · have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1)
        (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
        ((ccwAngle_le_directionDensity hp).trans_lt hlt_pi)
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet] at hy hz ⊢
    exact ⟨mem_rightHalfPlane_iff.mpr (by
        rw [det2_add_right]
        linarith [mem_rightHalfPlane_iff.mp hy.1, mem_rightHalfPlane_iff.mp hz.1]),
      mem_rightHalfPlane_iff.mpr (by
        rw [det2_add_right]
        linarith [mem_rightHalfPlane_iff.mp hy.2, mem_rightHalfPlane_iff.mp hz.2])⟩
  · have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1)
        (norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1)]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
        ((ccwAngle_le_directionDensity hp).trans_lt hlt_pi)
    rw [leftQuadrant_eq_inter_leftHalfPlane hdet] at hy hz ⊢
    exact ⟨mem_leftHalfPlane_iff.mpr (by
        rw [det2_add_right]
        linarith [mem_leftHalfPlane_iff.mp hy.1, mem_leftHalfPlane_iff.mp hz.1]),
      mem_leftHalfPlane_iff.mpr (by
        rw [det2_add_right]
        linarith [mem_leftHalfPlane_iff.mp hy.2, mem_leftHalfPlane_iff.mp hz.2])⟩

/-- If `x ∈ (· + p) '' Q` and `Q ∈ directionQuadrants D` (with `directionDensity D ≤ π / 2`), then
the translate `(· + x) '' Q` is contained in `(· + p) '' Q`. -/
theorem translate_subset_of_mem_directionQuadrants {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D)
    {p x : Plane} (hx : x ∈ (fun y ↦ y + p) '' Q) :
    (fun y ↦ y + x) '' Q ⊆ (fun y ↦ y + p) '' Q := by
  rcases hx with ⟨w, hwQ, rfl⟩
  rintro _ ⟨z, hzQ, rfl⟩
  refine ⟨z + w, add_mem_of_mem_directionQuadrants hD hα hQ hzQ hwQ, ?_⟩
  abel

/-- Every `Q ∈ directionQuadrants D` (with `directionDensity D ≤ π / 2`) contains an open angular
sector of width `π / 2`. -/
private theorem exists_quarter_sector_in_quadrant {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {Q : Set Plane} (hQ : Q ∈ directionQuadrants D) :
    ∃ θ₀ : ℝ, ∀ t > (0 : ℝ), ∀ φ ∈ Ioo θ₀ (θ₀ + Real.pi / 2), t • unitDir φ ∈ Q := by
  have hright : ∀ v₁ v₂ : Plane, IsDPair D v₁ v₂ →
      ∃ θ₀ : ℝ, ∀ t > (0 : ℝ), ∀ φ ∈ Ioo θ₀ (θ₀ + Real.pi / 2),
        t • unitDir φ ∈ rightQuadrant v₁ v₂ := by
    intro v₁ v₂ hp
    have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
    have hv₂_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
    have hα_pos : 0 < ccwAngle v₁ v₂ := ccwAngle_pos v₁ v₂
    have hα_le : ccwAngle v₁ v₂ ≤ Real.pi / 2 := (ccwAngle_le_directionDensity hp).trans hα
    have hdet : 0 < det2 v₁ v₂ := by
      rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
      exact Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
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
    exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  · obtain ⟨θ₁, _, hv_eq⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
    refine ⟨θ₁ - Real.pi / 2, fun t ht φ ⟨hφ1, hφ2⟩ ↦ ?_⟩
    rw [mem_rightHalfPlane_iff, hv_eq, det2_smul_right', det2_unitDir_unitDir]
    have hsin : Real.sin (φ - θ₁) < 0 := by
      rw [show φ - θ₁ = -(θ₁ - φ) by ring, Real.sin_neg]
      linarith [Real.sin_pos_of_pos_of_lt_pi (x := θ₁ - φ) (by linarith)
        (by linarith [Real.pi_pos])]
    nlinarith
  · exact hright v₁ v₂ hp
  · rw [leftQuadrant_eq_rightQuadrant_neg]
    exact hright (-v₁) (-v₂) (isDPair_neg hD hp)

/-- Integer multiples of `2π` leave `unitDir` unchanged. -/
private theorem unitDir_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    unitDir (θ + (k : ℝ) * (2 * Real.pi)) = unitDir θ := by
  ext i; fin_cases i
  · change unitDir (θ + (k : ℝ) * (2 * Real.pi)) 0 = unitDir θ 0
    rw [unitDir_apply_zero, unitDir_apply_zero]
    exact Real.cos_add_int_mul_two_pi θ k
  · change unitDir (θ + (k : ℝ) * (2 * Real.pi)) 1 = unitDir θ 1
    rw [unitDir_apply_one, unitDir_apply_one]
    exact Real.sin_add_int_mul_two_pi θ k

/-- Any open angular sector of width `π / 2` contains one of the 8 fixed `π / 4`-sectors
`openAnnularSector q 0 r'' (k * π / 4) (π / 4)` shifted back to `0`. -/
private theorem exists_eighth_sector_subset_quarter {Q : Set Plane} {θ₀ r'' : ℝ}
    (hQ : ∀ t > (0 : ℝ), ∀ φ ∈ Ioo θ₀ (θ₀ + Real.pi / 2), t • unitDir φ ∈ Q)
    (q : Plane) :
    ∃ k : Fin 8,
      openAnnularSector q 0 r'' ((k.1 : ℝ) * Real.pi / 4) (Real.pi / 4) ⊆
        (fun x ↦ x + q) '' Q := by
  have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
  let m : ℤ := Int.ceil (θ₀ / (Real.pi / 4) + 1 / 2)
  have hm_lo : θ₀ / (Real.pi / 4) + 1 / 2 ≤ (m : ℝ) := Int.le_ceil _
  have hm_hi : (m : ℝ) < θ₀ / (Real.pi / 4) + 3 / 2 := by
    dsimp only [m]
    linarith [Int.ceil_lt_add_one (θ₀ / (Real.pi / 4) + 1 / 2)]
  have hm_ang_lo : θ₀ ≤ (m : ℝ) * (Real.pi / 4) - Real.pi / 8 := by
    have h1 : (θ₀ / (Real.pi / 4) + 1 / 2) * (Real.pi / 4) ≤ (m : ℝ) * (Real.pi / 4) :=
      mul_le_mul_of_nonneg_right hm_lo hpi4.le
    have h2 : (θ₀ / (Real.pi / 4) + 1 / 2) * (Real.pi / 4) = θ₀ + Real.pi / 8 := by
      field_simp [hpi4.ne']; ring
    linarith
  have hm_ang_hi : (m : ℝ) * (Real.pi / 4) + Real.pi / 8 < θ₀ + Real.pi / 2 := by
    have h1 : (m : ℝ) * (Real.pi / 4) < (θ₀ / (Real.pi / 4) + 3 / 2) * (Real.pi / 4) :=
      mul_lt_mul_of_pos_right hm_hi hpi4
    have h2 : (θ₀ / (Real.pi / 4) + 3 / 2) * (Real.pi / 4) = θ₀ + 3 * Real.pi / 8 := by
      field_simp [hpi4.ne']; ring
    linarith
  have hmod_nonneg : 0 ≤ m % 8 := Int.emod_nonneg m (by norm_num)
  have hmod_lt : m % 8 < 8 := Int.emod_lt_of_pos m (by norm_num)
  let k : Fin 8 := ⟨(m % 8).toNat, by omega⟩
  have hk_cast : (k.1 : ℤ) = m % 8 := Int.toNat_of_nonneg hmod_nonneg
  have hunit_eq : unitDir ((k.1 : ℝ) * Real.pi / 4) = unitDir ((m : ℝ) * (Real.pi / 4)) := by
    have hdiv : (m : ℤ) = (k.1 : ℤ) + (m / 8) * 8 := by
      have := Int.emod_add_mul_ediv m 8
      linarith [hk_cast]
    have hdivR : (m : ℝ) = (k.1 : ℝ) + ((m / 8 : ℤ) : ℝ) * 8 := by exact_mod_cast hdiv
    rw [hdivR, show ((k.1 : ℝ) + ((m / 8 : ℤ) : ℝ) * 8) * (Real.pi / 4) =
      (k.1 : ℝ) * Real.pi / 4 + ((m / 8 : ℤ) : ℝ) * (2 * Real.pi) by ring]
    exact (unitDir_add_int_mul_two_pi _ _).symm
  refine ⟨k, fun p hp ↦ ?_⟩
  rw [mem_openAnnularSector_iff, dist_eq_norm, hunit_eq] at hp
  have hpos : 0 < ‖p - q‖ := hp.1
  let u : Plane := (‖p - q‖)⁻¹ • (p - q)
  have hu_n : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨α, hα_Ioc, hα_eq⟩ := exists_unitDir_of_norm_eq_one hu_n
  -- Shift `α` by a multiple of `2π` into `(m * π / 4 - π, m * π / 4 + π]`
  let center : ℝ := (m : ℝ) * (Real.pi / 4)
  let d : ℝ := α - center
  let s : ℤ := Int.floor ((d + Real.pi) / (2 * Real.pi))
  have hs_lo : (s : ℝ) ≤ (d + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hs_hi : (d + Real.pi) / (2 * Real.pi) < (s : ℝ) + 1 := Int.lt_floor_add_one _
  let δ : ℝ := d - (s : ℝ) * (2 * Real.pi)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hδ_lo : -Real.pi ≤ δ := by
    have : (s : ℝ) * (2 * Real.pi) ≤ d + Real.pi := (le_div_iff₀ h2pi).mp hs_lo
    dsimp only [δ]; linarith
  have hδ_hi : δ < Real.pi := by
    have : d + Real.pi < ((s : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hs_hi
    dsimp only [δ]; linarith
  let φ : ℝ := center + δ
  have hunit_φ : unitDir φ = u := by
    have hφ_eq : α = φ + (s : ℝ) * (2 * Real.pi) := by dsimp only [φ, δ, d]; ring
    rw [hα_eq, hφ_eq, unitDir_add_int_mul_two_pi]
  have hcos_lt : Real.cos (Real.pi / 8) < Real.cos δ := by
    have hpq : p - q = ‖p - q‖ • unitDir φ := by
      rw [hunit_φ]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hin : inner ℝ (unitDir center) (p - q) = ‖p - q‖ * Real.cos δ := by
      conv_lhs => rw [hpq]
      rw [inner_smul_right, inner_unitDir_unitDir,
        show center - φ = -δ by dsimp only [φ]; ring, Real.cos_neg]
    have hlt := hp.2.2
    rw [hin, show Real.pi / 4 / 2 = Real.pi / 8 by ring] at hlt
    exact lt_of_mul_lt_mul_left hlt hpos.le
  have habs_lt : |δ| < Real.pi / 8 := by
    have h1 : |δ| ∈ Icc 0 Real.pi := ⟨abs_nonneg δ, abs_le.mpr ⟨hδ_lo, hδ_hi.le⟩⟩
    have h2 : Real.pi / 8 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [← Real.cos_abs δ] at hcos_lt
    exact (Real.strictAntiOn_cos.lt_iff_gt h2 h1).mp hcos_lt
  have hδ_Ioo := abs_lt.mp habs_lt
  have hφ_Ioo : φ ∈ Ioo θ₀ (θ₀ + Real.pi / 2) := by
    dsimp only [φ, center]
    exact ⟨by linarith [hδ_Ioo.1, hm_ang_lo], by linarith [hδ_Ioo.2, hm_ang_hi]⟩
  refine ⟨p - q, ?_, sub_add_cancel p q⟩
  have hpq : p - q = ‖p - q‖ • unitDir φ := by
    rw [hunit_φ]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [hpq]
  exact hQ ‖p - q‖ hpos φ hφ_Ioo

/-- If all 8 open `π / 4`-sectors around `q` of radius `r''` meet `S`, then `q ∈ dConvexHull D S`
whenever `directionDensity D ≤ π / 2`. -/
private theorem mem_dConvexHull_of_hit_eight_sectors {D S : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {q : Plane} {r'' : ℝ}
    (hhit : ∀ k : Fin 8,
      (openAnnularSector q 0 r'' ((k.1 : ℝ) * Real.pi / 4) (Real.pi / 4) ∩ S).Nonempty) :
    q ∈ dConvexHull D S := by
  rw [mem_dConvexHull_iff]
  intro I hI hqI
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
  obtain ⟨θ₀, hsec⟩ := exists_quarter_sector_in_quadrant hD hα hQ
  obtain ⟨k, hsub_q⟩ := exists_eighth_sector_subset_quarter hsec q
  obtain ⟨x, hx_sec, hxS⟩ := hhit k
  have htr := translate_subset_of_mem_directionQuadrants hD hα hQ hqI
  exact ⟨x, htr (hsub_q hx_sec), hxS⟩

/-- Norm distance between two unit direction vectors is bounded by the angle difference. -/
private theorem norm_unitDir_sub_le (θ₁ θ₂ : ℝ) : ‖unitDir θ₁ - unitDir θ₂‖ ≤ |θ₁ - θ₂| := by
  have hsq : ‖unitDir θ₁ - unitDir θ₂‖ ^ 2 = (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      unitDir_apply_zero, unitDir_apply_one]
    have hcos_sub := Real.cos_sub θ₁ θ₂
    have hcos_half : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
      have hsq1 := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      linarith
    have hc1 := Real.sin_sq_add_cos_sq θ₁
    have hc2 := Real.sin_sq_add_cos_sq θ₂
    nlinarith
  have hnorm_eq : ‖unitDir θ₁ - unitDir θ₂‖ = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
    have h1 : ‖unitDir θ₁ - unitDir θ₂‖ ^ 2 = (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
      rw [hsq, mul_pow, mul_pow, sq_abs]
    nlinarith [norm_nonneg (unitDir θ₁ - unitDir θ₂), abs_nonneg (Real.sin ((θ₁ - θ₂) / 2))]
  rw [hnorm_eq]
  have hsin := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

/-- Any vector `w` strictly on the left of `unitDir θ₀` and strictly on the right of
`unitDir (θ₀ + π / 2)` lies in `{t • unitDir φ | t > 0, φ ∈ (θ₀, θ₀ + π / 2)}`. -/
private theorem mem_quarter_sector_of_det2 {θ₀ : ℝ} {w : Plane}
    (h1 : 0 < det2 (unitDir θ₀) w) (h2 : det2 (unitDir (θ₀ + Real.pi / 2)) w < 0) :
    ∃ t > (0 : ℝ), ∃ φ ∈ Ioo θ₀ (θ₀ + Real.pi / 2), w = t • unitDir φ := by
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, det2_eq] at h1; simp at h1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : Plane := (‖w‖)⁻¹ • w
  have hu_n : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
  let α : ℝ := ccwAngle (unitDir θ₀) u
  have hα_pos : 0 < α := ccwAngle_pos _ _
  have hα_le : α ≤ 2 * Real.pi := ccwAngle_le_two_pi _ _
  have hu_eq : u = unitDir (θ₀ + α) := by
    have := (planarRot_ccwAngle_eq (norm_unitDir θ₀) hu_n).symm
    rwa [planarRot_unitDir, add_comm] at this
  have hw_eq : w = ‖w‖ • unitDir (θ₀ + α) := by
    rw [← hu_eq]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hsin_pos : 0 < Real.sin α := by
    have h := h1
    rw [hw_eq, det2_smul_right', det2_unitDir_unitDir, show θ₀ + α - θ₀ = α by ring] at h
    exact (mul_pos_iff_of_pos_left hw_pos).mp h
  have hα_lt_pi : α < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ α := not_lt.mp hge
    have hsin_le : Real.sin α ≤ 0 := by
      rw [show α = (α - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := α - Real.pi)
        (by linarith) (by linarith)]
    linarith
  have hcos_pos : 0 < Real.cos α := by
    have h := h2
    rw [hw_eq, det2_smul_right', det2_unitDir_unitDir,
      show θ₀ + α - (θ₀ + Real.pi / 2) = α - Real.pi / 2 by ring, Real.sin_sub_pi_div_two] at h
    nlinarith
  have hα_lt_half : α < Real.pi / 2 := by
    by_contra hge
    have hge' : Real.pi / 2 ≤ α := not_lt.mp hge
    have hcos_le : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith [Real.pi_pos])
    linarith
  exact ⟨‖w‖, hw_pos, θ₀ + α, ⟨by linarith, by linarith⟩, hw_eq⟩

/-- An equally spaced `M`-point grid on `∂B_{r'}` covers `Metric.ball 0 r₀` in its `D`-convex hull
provided `π * r' / M < (r' - r₀) * (√2 / 2)`. -/
private theorem ball_subset_dConvexHull_circle_grid {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {r₀ r' : ℝ} {M : ℕ} (hM : 0 < M)
    (hr₀ : 0 < r₀) (hr' : r₀ < r')
    (hstep : Real.pi * r' / (M : ℝ) < (r' - r₀) * (Real.sqrt 2 / 2)) :
    Metric.ball (0 : Plane) r₀ ⊆
      dConvexHull D (Set.range fun j : Fin M ↦
        r' • unitDir (2 * Real.pi * (j.1 : ℝ) / (M : ℝ))) := by
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  rw [mem_dConvexHull_iff]
  intro I hI hyI
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
  obtain ⟨θ₀, hsec⟩ := exists_quarter_sector_in_quadrant hD hα hQ
  have htr := translate_subset_of_mem_directionQuadrants hD hα hQ hyI
  let u : Plane := unitDir (θ₀ + Real.pi / 4)
  have hu_n : ‖u‖ = 1 := norm_unitDir _
  have hdisc : 0 < inner ℝ y u ^ 2 + (r' ^ 2 - ‖y‖ ^ 2) := by
    have : ‖y‖ ^ 2 < r' ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith [sq_nonneg (inner ℝ y u)]
  let t₀ : ℝ := -inner ℝ y u + Real.sqrt (inner ℝ y u ^ 2 + (r' ^ 2 - ‖y‖ ^ 2))
  have ht₀_pos : 0 < t₀ := by
    have hlt : |inner ℝ y u| < Real.sqrt (inner ℝ y u ^ 2 + (r' ^ 2 - ‖y‖ ^ 2)) := by
      have hsq : |inner ℝ y u| ^ 2 < Real.sqrt (inner ℝ y u ^ 2 + (r' ^ 2 - ‖y‖ ^ 2)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hdisc.le]
        nlinarith [norm_nonneg y]
      nlinarith [abs_nonneg (inner ℝ y u), Real.sqrt_nonneg (inner ℝ y u ^ 2 + (r' ^ 2 - ‖y‖ ^ 2))]
    dsimp only [t₀]
    linarith [(abs_lt.mp hlt).2]
  let z : Plane := y + t₀ • u
  have hz_norm : ‖z‖ = r' := by
    have hsq : ‖z‖ ^ 2 = r' ^ 2 := by
      have h1 : ‖z‖ ^ 2 = ‖y‖ ^ 2 + 2 * t₀ * inner ℝ y u + t₀ ^ 2 := by
        dsimp only [z]
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_n, mul_one,
          inner_smul_right]
        ring
      rw [h1]
      have hrt := Real.sq_sqrt hdisc.le
      dsimp only [t₀]
      nlinarith
    nlinarith [norm_nonneg z]
  have ht₀_gt : r' - r₀ < t₀ := by
    have htri : ‖z‖ ≤ ‖y‖ + ‖t₀ • u‖ := norm_add_le y (t₀ • u)
    rw [hz_norm, norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_n, mul_one] at htri
    linarith
  have hr'_pos : 0 < r' := by linarith
  have hz_unit_n : ‖r'⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr'_pos.le, hz_norm, inv_mul_cancel₀ hr'_pos.ne']
  obtain ⟨ψ₀, hψ₀, hψ₀_eq⟩ := exists_unitDir_of_norm_eq_one hz_unit_n
  let ψ : ℝ := if 0 ≤ ψ₀ then ψ₀ else ψ₀ + 2 * Real.pi
  have hψ_nonneg : 0 ≤ ψ := by
    dsimp only [ψ]; split_ifs with h
    · exact h
    · linarith [hψ₀.1]
  have hψ_lt : ψ < 2 * Real.pi := by
    dsimp only [ψ]; split_ifs with h
    · linarith [hψ₀.2, Real.pi_pos]
    · linarith
  have hz_polar : z = r' • unitDir ψ := by
    have h1 : unitDir ψ = r'⁻¹ • z := by
      dsimp only [ψ]; split_ifs
      · exact hψ₀_eq.symm
      · rw [unitDir_add_two_pi]; exact hψ₀_eq.symm
    rw [h1, smul_smul, mul_inv_cancel₀ hr'_pos.ne', one_smul]
  -- Pick nearest grid index `j : Fin M` to angle `ψ`
  have hMR : (0 : ℝ) < (M : ℝ) := by positivity
  let a : ℝ := ψ * (M : ℝ) / (2 * Real.pi) + 1 / 2
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  let k : ℕ := Nat.floor a
  let j : Fin M := ⟨k % M, Nat.mod_lt k hM⟩
  have hk_le : (k : ℝ) ≤ a := Nat.floor_le ha0
  have hk_gt : a < (k : ℝ) + 1 := Nat.lt_floor_add_one a
  have hk_le_M : k ≤ M := by
    have ha_lt : a < (M : ℝ) + 1 / 2 := by
      dsimp only [a]
      have : ψ * (M : ℝ) / (2 * Real.pi) < (M : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [hψ_lt]
      linarith
    by_contra hgt; push Not at hgt
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
    push_cast at h1; linarith
  have hunit_j : unitDir (2 * Real.pi * (j.1 : ℝ) / (M : ℝ)) =
      unitDir (2 * Real.pi * (k : ℝ) / (M : ℝ)) := by
    by_cases hkM : k = M
    · have hj0 : j.1 = 0 := by simp [j, hkM]
      rw [hj0, hkM, Nat.cast_zero, mul_zero, zero_div, mul_div_cancel_right₀ _ hMR.ne']
      simpa using (unitDir_add_two_pi 0).symm
    · have hjeq : j.1 = k := Nat.mod_eq_of_lt (lt_of_le_of_ne hk_le_M hkM)
      rw [hjeq]
  have habs_ang : |2 * Real.pi * (k : ℝ) / (M : ℝ) - ψ| ≤ Real.pi / (M : ℝ) := by
    rw [abs_le]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ ψ * (M : ℝ) :=
      (le_div_iff₀ h2pi).mp (by dsimp only [a] at hk_le; linarith)
    have h2 : ψ * (M : ℝ) < ((k : ℝ) + 1 / 2) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (by dsimp only [a] at hk_gt; linarith)
    have hmk : (2 * Real.pi * (k : ℝ) / (M : ℝ)) * (M : ℝ) = 2 * Real.pi * (k : ℝ) := by
      field_simp [hMR.ne']
    have hmp : (Real.pi / (M : ℝ)) * (M : ℝ) = Real.pi := by field_simp [hMR.ne']
    constructor
    · have : (ψ - Real.pi / (M : ℝ)) * (M : ℝ) ≤ (2 * Real.pi * (k : ℝ) / (M : ℝ)) * (M : ℝ) := by
        nlinarith [h2, hmk, hmp]
      linarith [le_of_mul_le_mul_right this hMR]
    · have : (2 * Real.pi * (k : ℝ) / (M : ℝ)) * (M : ℝ) ≤ (ψ + Real.pi / (M : ℝ)) * (M : ℝ) := by
        nlinarith [h1, hmk, hmp]
      linarith [le_of_mul_le_mul_right this hMR]
  let g : Plane := r' • unitDir (2 * Real.pi * (j.1 : ℝ) / (M : ℝ))
  let d : Plane := g - z
  have hd_norm : ‖d‖ ≤ Real.pi * r' / (M : ℝ) := by
    have hd_eq : d = r' • (unitDir (2 * Real.pi * (k : ℝ) / (M : ℝ)) - unitDir ψ) := by
      dsimp only [d, g]; rw [hunit_j, hz_polar, smul_sub]
    rw [hd_eq, norm_smul, Real.norm_of_nonneg hr'_pos.le]
    calc r' * ‖unitDir (2 * Real.pi * (k : ℝ) / (M : ℝ)) - unitDir ψ‖
        ≤ r' * |2 * Real.pi * (k : ℝ) / (M : ℝ) - ψ| :=
          mul_le_mul_of_nonneg_left (norm_unitDir_sub_le _ _) hr'_pos.le
      _ ≤ r' * (Real.pi / (M : ℝ)) := mul_le_mul_of_nonneg_left habs_ang hr'_pos.le
      _ = Real.pi * r' / (M : ℝ) := by ring
  have hd_lt : ‖d‖ < t₀ * (Real.sqrt 2 / 2) := by
    have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
    calc ‖d‖ ≤ Real.pi * r' / (M : ℝ) := hd_norm
      _ < (r' - r₀) * (Real.sqrt 2 / 2) := hstep
      _ < t₀ * (Real.sqrt 2 / 2) := mul_lt_mul_of_pos_right ht₀_gt hsq2
  have hgy : g - y = t₀ • u + d := by dsimp only [d, z]; abel
  have hdet1 : 0 < det2 (unitDir θ₀) (g - y) := by
    rw [hgy, det2_add_right, det2_smul_right', det2_unitDir_unitDir,
      show θ₀ + Real.pi / 4 - θ₀ = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hab := abs_det2_le (unitDir θ₀) d
    rw [norm_unitDir, one_mul] at hab
    linarith [(abs_le.mp hab).1]
  have hdet2 : det2 (unitDir (θ₀ + Real.pi / 2)) (g - y) < 0 := by
    rw [hgy, det2_add_right, det2_smul_right', det2_unitDir_unitDir,
      show θ₀ + Real.pi / 4 - (θ₀ + Real.pi / 2) = -(Real.pi / 4) by ring,
      Real.sin_neg, Real.sin_pi_div_four]
    have hab := abs_det2_le (unitDir (θ₀ + Real.pi / 2)) d
    rw [norm_unitDir, one_mul] at hab
    linarith [(abs_le.mp hab).2]
  obtain ⟨t, ht, φ, hφ, hgy_eq⟩ := mem_quarter_sector_of_det2 hdet1 hdet2
  have hg_in_I : g ∈ (fun x ↦ x + p) '' Q := by
    apply htr
    refine ⟨g - y, ?_, sub_add_cancel g y⟩
    rw [hgy_eq]
    exact hsec t ht φ hφ
  exact ⟨g, hg_in_I, ⟨j, rfl⟩⟩

/-! ### Lemma 3.11 (`lemma:big:disk`, `main.tex:933-942`) -/

/-- Explicit measurable bad-event form of **Lemma 3.11** with constant `c = 40`:
there exists a measurable event `E` of probability at most `n⁻¹⁰` outside of which
`disk (1 - 40 √(log n / n)) ⊆ interior (dConvexHull D (Set.range ω))`. -/
theorem exists_badEvent_big_disk {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {n : ℕ} (hn : 1 ≤ n) :
    let r := 1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    ∃ E : Set (Fin n → Plane), MeasurableSet E ∧
      (iidUniformMeasure unitDisk n).real E ≤ (n : ℝ) ^ (-10 : ℤ) ∧
      ∀ ω, ω ∉ E → disk r ⊆ interior (dConvexHull D (Set.range ω)) := by
  intro r
  have : IsProbabilityMeasure (iidUniformMeasure unitDisk n) :=
    isProbabilityMeasure_iidUniformMeasure volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  by_cases hn1 : n = 1
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, fun _ h ↦ False.elim (h trivial)⟩
    rw [Measure.real, measure_univ, ENNReal.toReal_one, hn1, Nat.cast_one, one_zpow]
  have hn2 : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hr_neg : r < 0
  · refine ⟨∅, MeasurableSet.empty, ?_, fun ω _ p hp ↦ ?_⟩
    · rw [measureReal_empty]; positivity
    · exfalso; rw [mem_disk_iff] at hp; linarith [norm_nonneg p]
  have hr0 : 0 ≤ r := not_lt.mp hr_neg
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [one_sub_le_exp_neg (1 / 4 : ℝ)]
    have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      rw [Real.exp_neg, le_inv_comm₀ (show (0 : ℝ) < 3 / 4 by norm_num) hpos] at h1
      linarith
    have h3 : Real.exp (1 / 2 : ℝ) < 2 := by
      have heq : Real.exp (1 / 2 : ℝ) = Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [heq]; nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rwa [Real.log_exp] at h4
  have hlog_ge : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by positivity) hnR)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog_pos hn_pos)
  let r'' : ℝ := 20 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  let r' : ℝ := 1 - r''
  let r₀ : ℝ := 1 - (3 / 2) * r''
  have hr''_pos : 0 < r'' := by positivity
  have hr''_le : r'' ≤ 1 / 2 := by dsimp only [r'']; dsimp only [r] at hr0; linarith
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hr_lt_r₀ : r < r₀ := by dsimp only [r, r₀, r'']; linarith
  have hr₀_lt_r' : r₀ < r' := by dsimp only [r₀, r']; linarith
  let M : ℕ := n ^ 2
  have hM_pos : 0 < M := by positivity
  let gridPt : Fin M → Plane := fun j ↦ r' • unitDir (2 * Real.pi * (j.1 : ℝ) / (M : ℝ))
  let R : Fin M → Fin 8 → Set Plane := fun j k ↦
    openAnnularSector (gridPt j) 0 r'' ((k.1 : ℝ) * Real.pi / 4) (Real.pi / 4)
  let E : Set (Fin n → Plane) := ⋃ j : Fin M, ⋃ k : Fin 8, {ω | Set.range ω ∩ R j k = ∅}
  have hR_meas : ∀ j k, MeasurableSet (R j k) := fun j k ↦ measurableSet_openAnnularSector _ _ _ _ _
  have hE_meas : MeasurableSet E := by
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ ?_
    have heq : {ω : Fin n → Plane | Set.range ω ∩ R j k = ∅} =
        Set.univ.pi (fun _ : Fin n ↦ (R j k)ᶜ) := by
      ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ (hR_meas j k).compl
  have hR_sub : ∀ j k, R j k ⊆ unitDisk := fun j k p hp ↦ by
    rw [mem_openAnnularSector_iff, dist_eq_norm] at hp
    rw [mem_unitDisk_iff]
    have hgn : ‖gridPt j‖ = r' := by
      dsimp only [gridPt]; rw [norm_smul, Real.norm_of_nonneg hr'_pos.le, norm_unitDir, mul_one]
    have htri : ‖p‖ ≤ ‖p - gridPt j‖ + ‖gridPt j‖ := by
      simpa [sub_add_cancel] using norm_add_le (p - gridPt j) (gridPt j)
    dsimp only [r'] at hgn; linarith [hp.2.1]
  have hR_vol : ∀ j k, volume.real (unitDisk ∩ R j k) / volume.real unitDisk =
      50 * Real.log (n : ℝ) / (n : ℝ) := fun j k ↦ by
    rw [Set.inter_eq_right.mpr (hR_sub j k), volume_real_unitDisk,
      volume_real_openAnnularSector (gridPt j) le_rfl hr''_pos.le (by positivity)
        (by linarith [Real.pi_pos])]
    have hsq : r'' ^ 2 = 400 * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [r'']
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]
      norm_num
    rw [hsq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hn_pos.ne']
    ring
  have hprob_jk : ∀ j k,
      (iidUniformMeasure unitDisk n).real {ω | Set.range ω ∩ R j k = ∅} ≤
        (n : ℝ) ^ (-50 : ℤ) := fun j k ↦ by
    rw [iidUniformMeasure_disjoint_range measurableSet_unitDisk (hR_meas j k)
      volume_unitDisk_ne_zero volume_unitDisk_ne_top n, hR_vol j k]
    have hle1 : 50 * Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
      have hsq : (40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤ 1 := by
        dsimp only [r] at hr0; nlinarith
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)] at hsq
      rw [mul_div_assoc]; linarith
    calc (1 - 50 * Real.log (n : ℝ) / (n : ℝ)) ^ n
        ≤ Real.exp (-(n : ℝ) * (50 * Real.log (n : ℝ) / (n : ℝ))) :=
          one_sub_pow_le_exp_neg hle1 n
      _ = Real.exp ((-50 : ℝ) * Real.log (n : ℝ)) := by
          congr 1; field_simp [hn_pos.ne']
      _ = (n : ℝ) ^ (-50 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      _ = (n : ℝ) ^ (-50 : ℤ) := by norm_cast
  have hE_prob : (iidUniformMeasure unitDisk n).real E ≤ (n : ℝ) ^ (-10 : ℤ) := by
    calc (iidUniformMeasure unitDisk n).real E
        ≤ ∑ j : Fin M, (iidUniformMeasure unitDisk n).real
            (⋃ k : Fin 8, {ω | Set.range ω ∩ R j k = ∅}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin M, ∑ k : Fin 8,
            (iidUniformMeasure unitDisk n).real {ω | Set.range ω ∩ R j k = ∅} :=
          Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin M, ∑ _k : Fin 8, (n : ℝ) ^ (-50 : ℤ) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hprob_jk j k
      _ = 8 * (n : ℝ) ^ (2 : ℤ) * (n : ℝ) ^ (-50 : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M,
            Nat.cast_pow, zpow_ofNat]
          ring
      _ = 8 * (n : ℝ) ^ (-48 : ℤ) := by
          rw [mul_assoc, ← zpow_add₀ hn_pos.ne']
          norm_num
      _ ≤ (n : ℝ) ^ (-10 : ℤ) := by
          have hpow : (8 : ℝ) ≤ (n : ℝ) ^ (38 : ℤ) := by
            calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ (38 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
              _ ≤ (n : ℝ) ^ (38 : ℕ) := pow_le_pow_left₀ (by norm_num) hnR 38
              _ = (n : ℝ) ^ (38 : ℤ) := by norm_cast
          have hpos48 : (0 : ℝ) < (n : ℝ) ^ (-48 : ℤ) := zpow_pos hn_pos _
          calc 8 * (n : ℝ) ^ (-48 : ℤ)
              ≤ (n : ℝ) ^ (38 : ℤ) * (n : ℝ) ^ (-48 : ℤ) :=
                mul_le_mul_of_nonneg_right hpow hpos48.le
            _ = (n : ℝ) ^ (-10 : ℤ) := by rw [← zpow_add₀ hn_pos.ne']; norm_num
  have hstep : Real.pi * r' / (M : ℝ) < (r' - r₀) * (Real.sqrt 2 / 2) := by
    have hdiff : r' - r₀ = 10 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [r', r₀, r'']; ring
    rw [hdiff]
    have hsq_lt : (Real.pi * r' / (M : ℝ)) ^ 2 <
        (10 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * (Real.sqrt 2 / 2)) ^ 2 := by
      have hM_eq : (M : ℝ) = (n : ℝ) ^ 2 := by dsimp only [M]; push_cast; rfl
      have hpi_lt : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
      have hr'_le1 : r' ^ 2 ≤ 1 := by dsimp only [r']; nlinarith
      have h1 : (Real.pi * r' / (M : ℝ)) ^ 2 ≤ 10 / (n : ℝ) ^ 4 := by
        rw [hM_eq, div_pow, mul_pow, show ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 by ring]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg Real.pi]
      have h2 : (10 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * (Real.sqrt 2 / 2)) ^ 2 =
          50 * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqL : Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ^ 2 = Real.log (n : ℝ) / (n : ℝ) :=
          Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)
        rw [mul_pow, mul_pow, div_pow, hsq2, hsqL]; ring
      rw [h2]
      have h3 : 25 / (n : ℝ) < 50 * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [show 50 * (Real.log (n : ℝ) / (n : ℝ)) = 50 * Real.log (n : ℝ) / (n : ℝ) by ring]
        exact div_lt_div_of_pos_right (by linarith) hn_pos
      have h4 : 10 / (n : ℝ) ^ 4 ≤ 25 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      linarith
    have hnn1 : 0 ≤ Real.pi * r' / (M : ℝ) := by positivity
    have hnn2 : 0 ≤ 10 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) * (Real.sqrt 2 / 2) := by
      positivity
    nlinarith
  refine ⟨E, hE_meas, hE_prob, fun ω hω ↦ ?_⟩
  have hhit : ∀ j : Fin M, ∀ k : Fin 8, (R j k ∩ Set.range ω).Nonempty := by
    intro j k
    have hne : Set.range ω ∩ R j k ≠ ∅ := fun hemp ↦
      hω (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, hemp⟩⟩)
    rw [inter_comm]
    exact Set.nonempty_iff_ne_empty.mpr hne
  have hgrid_sub : Set.range gridPt ⊆ dConvexHull D (Set.range ω) := by
    rintro _ ⟨j, rfl⟩
    exact mem_dConvexHull_of_hit_eight_sectors hD hα (hhit j)
  have hball_sub : Metric.ball (0 : Plane) r₀ ⊆ dConvexHull D (Set.range ω) := by
    calc Metric.ball (0 : Plane) r₀
        ⊆ dConvexHull D (Set.range gridPt) :=
          ball_subset_dConvexHull_circle_grid hD hα hM_pos hr₀_pos hr₀_lt_r' hstep
      _ ⊆ dConvexHull D (dConvexHull D (Set.range ω)) := dConvexHull_mono D hgrid_sub
      _ = dConvexHull D (Set.range ω) := dConvexHull_idem D _
  have hdisk_sub : disk r ⊆ Metric.ball (0 : Plane) r₀ := fun p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_disk_iff.mp hp).trans_lt hr_lt_r₀
  exact hdisk_sub.trans (interior_maximal hball_sub Metric.isOpen_ball)

/-- **Lemma 3.11** (`lemma:big:disk`, `main.tex:933-942`):
Let `D` be a direction set with `directionDensity D ≤ π / 2`, and let `N` be `n ≥ 1` points chosen
uniformly and independently from `unitDisk`. Then with probability at least `1 - n⁻¹⁰`, the
`D`-convex hull `dConvexHull D N` contains `disk (1 - c √(log n / n))` in its interior for a
universal constant `c > 0`. -/
theorem lemma_big_disk {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      let r := 1 - c * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      1 - ((n : ℝ) ^ (-10 : ℤ)) ≤
        (iidUniformMeasure unitDisk n).real
          {ω | disk r ⊆ interior (dConvexHull D (Set.range ω))} := by
  refine ⟨40, by positivity, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (iidUniformMeasure unitDisk n) :=
    isProbabilityMeasure_iidUniformMeasure volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  obtain ⟨E, hE_meas, hE_prob, hE_good⟩ := exists_badEvent_big_disk hD hα hn
  have hsub : Eᶜ ⊆ {ω | disk (1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ⊆
      interior (dConvexHull D (Set.range ω))} := fun ω hω ↦ hE_good ω hω
  have hcompl : (iidUniformMeasure unitDisk n).real Eᶜ =
      1 - (iidUniformMeasure unitDisk n).real E := by
    rw [Measure.real, measure_compl hE_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one, Measure.real]
  calc 1 - (n : ℝ) ^ (-10 : ℤ)
      ≤ 1 - (iidUniformMeasure unitDisk n).real E := by linarith
    _ = (iidUniformMeasure unitDisk n).real Eᶜ := hcompl.symm
    _ ≤ (iidUniformMeasure unitDisk n).real
          {ω | disk (1 - 40 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ⊆
            interior (dConvexHull D (Set.range ω))} :=
        measureReal_mono hsub (measure_ne_top _ _)

/-! ### Safe-point criterion and Lemma 3.13 (`lamma:bad:bad:bad:caps`, `main.tex:1028-1038`) -/

/-- Orthogonal rotation inner-product identity: `inner ℝ p (planarRot (π / 2) v) = det2 v p`. -/
private theorem inner_planarRot_pi_div_two (v p : Plane) :
    inner ℝ p (EuclideanGeometry.planarRot (Real.pi / 2) v) = det2 v p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, det2_eq]
  simp only [star_trivial, EuclideanGeometry.planarRot_apply_zero,
    EuclideanGeometry.planarRot_apply_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Orthogonal rotation inner-product identity: `inner ℝ p (planarRot (-π / 2) v) = -det2 v p`. -/
private theorem inner_planarRot_neg_pi_div_two (v p : Plane) :
    inner ℝ p (EuclideanGeometry.planarRot (-(Real.pi / 2)) v) = -det2 v p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, det2_eq]
  simp only [star_trivial, EuclideanGeometry.planarRot_apply_zero,
    EuclideanGeometry.planarRot_apply_one, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- Lagrange identity in `ℝ²`: `(inner ℝ p v) ^ 2 + (det2 v p) ^ 2 = ‖v‖ ^ 2 * ‖p‖ ^ 2`. -/
private theorem inner_sq_add_det2_sq (v p : Plane) :
    inner ℝ p v ^ 2 + det2 v p ^ 2 = ‖v‖ ^ 2 * ‖p‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, det2_eq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, star_trivial]
  ring

/-- Two unit vectors with zero determinant are equal or opposite. -/
private theorem eq_or_eq_neg_of_det2_eq_zero' {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h0 : det2 u v = 0) : u = v ∨ u = -v := by
  have hlag := inner_sq_add_det2_sq u v
  rw [hu, hv, h0] at hlag
  have hsq : inner ℝ v u ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left
    have hnorm : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, real_inner_comm, h1]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
  · right
    have hnorm : ‖u + v‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, real_inner_comm, h1]; ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (by nlinarith [norm_nonneg (u + v)]))

/-- If `a, b` are unit vectors and `u` is a unit vector satisfying `det2 a u > 0` and
`det2 b u < 0`, then `ccwAngle a u < ccwAngle a b`. -/
private theorem ccwAngle_lt_of_det2_pos_neg_unit {a b u : Plane}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hu : ‖u‖ = 1)
    (h1 : 0 < det2 a u) (h2 : det2 b u < 0) :
    ccwAngle a u < ccwAngle a b := by
  have hsin1 : 0 < Real.sin (ccwAngle a u) := by rwa [← det2_eq_sin_ccwAngle ha hu]
  have hlt_pi : ccwAngle a u < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ ccwAngle a u := not_lt.mp hge
    have hsin_le : Real.sin (ccwAngle a u) ≤ 0 := by
      rw [show ccwAngle a u = (ccwAngle a u - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle a u - Real.pi)
        (by linarith) (by linarith [ccwAngle_le_two_pi a u])]
    linarith
  by_contra hge
  have hge' : ccwAngle a b ≤ ccwAngle a u := not_lt.mp hge
  rcases eq_or_lt_of_le hge' with heq | hgt
  · have hbu : u = b := by
      rw [← planarRot_ccwAngle_eq ha hu, ← planarRot_ccwAngle_eq ha hb, heq]
    rw [hbu, det2_self] at h2; exact lt_irrefl 0 h2
  · have hadd := ccwAngle_add_of_lt ha hb hu hgt
    have hsin2 : 0 < Real.sin (ccwAngle b u) :=
      Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos b u) (by linarith [ccwAngle_pos a b])
    rw [← det2_eq_sin_ccwAngle hb hu] at hsin2
    linarith

/-- If `p ∈ unitDisk \ {0}`, `u = ‖p‖⁻¹ • (-p)` is not in `D`, and either no `D`-pair contains
`u` in its open arc or the unique `D`-pair `(v₁, v₂)` containing `u` satisfies
`-det2 v₁ p ≤ r` and `det2 v₂ p ≤ r`, then `p` is safe relative to `disk r`. -/
private theorem isSafePoint_of_proj_le {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {r : ℝ} (hr0 : 0 ≤ r) {p : Plane}
    (hpD : p ∈ unitDisk) (hp0 : p ≠ 0)
    (hcond : ∀ v₁ v₂ : Plane, IsDPair D v₁ v₂ →
      ccwAngle v₁ ((‖p‖)⁻¹ • (-p)) < ccwAngle v₁ v₂ →
      -det2 v₁ p ≤ r ∧ det2 v₂ p ≤ r) :
    IsSafePoint D r p := by
  refine isSafePoint_iff.mpr ⟨hpD, ?_⟩
  let u : Plane := (‖p‖)⁻¹ • (-p)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hu_n : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_neg, Real.norm_of_nonneg hp_pos.le,
      inv_mul_cancel₀ hp_pos.ne']
  have hp_eq_u : p = -‖p‖ • u := by
    dsimp only [u]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul, neg_neg]
  -- If `u ∈ D`, then `[0, p]` lies on a `D`-line between `0 ∈ disk r` and `p`
  by_cases huD : u ∈ D
  · have h0_in : (0 : Plane) ∈ dConvexHull D (disk r ∪ {p}) :=
      subset_dConvexHull D _ (Or.inl (mem_disk_iff.mpr (by simpa using hr0)))
    have hp_in : p ∈ dConvexHull D (disk r ∪ {p}) :=
      subset_dConvexHull D _ (Or.inr (mem_singleton p))
    have hconn := (isDConvex_iff_preconnected D _).mp (dConvexHull_isDConvex hD (disk r ∪ {p}))
      0 (-u) (neg_mem_of_mem_directionSet hD huD)
    have hord := isPreconnected_iff_ordConnected.mp hconn
    intro x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have h0_mem : (0 : ℝ) ∈ {s : ℝ | (0 : Plane) + s • (-u) ∈ dConvexHull D (disk r ∪ {p})} := by
      simpa using h0_in
    have hp_mem : ‖p‖ ∈ {s : ℝ | (0 : Plane) + s • (-u) ∈ dConvexHull D (disk r ∪ {p})} := by
      change (0 : Plane) + ‖p‖ • (-u) ∈ dConvexHull D (disk r ∪ {p})
      have heq : (0 : Plane) + ‖p‖ • (-u) = p := by rw [zero_add, smul_neg, ← neg_smul, ← hp_eq_u]
      rwa [heq]
    have hmem := hord.out h0_mem hp_mem ⟨mul_nonneg ht0 hp_pos.le, by nlinarith⟩
    change (0 : Plane) + (t * ‖p‖) • (-u) ∈ dConvexHull D (disk r ∪ {p}) at hmem
    have hxeq : (1 - t) • (0 : Plane) + t • p = (0 : Plane) + (t * ‖p‖) • (-u) := by
      rw [smul_zero, zero_add, zero_add, mul_smul, smul_neg, ← neg_smul, ← hp_eq_u]
    dsimp only
    rwa [hxeq]
  -- Main case: `u ∉ D`, so `det2 v p ≠ 0` for every `v ∈ D`
  have hdet_ne : ∀ v ∈ D, det2 v p ≠ 0 := by
    intro v hv h0
    have hv_n := norm_eq_one_of_mem_directionSet hD hv
    have h0u : det2 v u = 0 := by
      dsimp only [u]; rw [det2_smul_right', det2_neg_right, h0, neg_zero, mul_zero]
    rcases eq_or_eq_neg_of_det2_eq_zero' hv_n hu_n h0u with rfl | hneg
    · exact huD hv
    · have : u = -v := by rw [hneg, neg_neg]
      rw [this] at huD
      exact huD (neg_mem_of_mem_directionSet hD hv)
  intro x hx
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only
  rw [smul_zero, zero_add]
  by_cases ht0' : t = 0
  · rw [ht0', zero_smul]
    exact subset_dConvexHull D _ (Or.inl (mem_disk_iff.mpr (by simpa using hr0)))
  by_cases ht1' : t = 1
  · rw [ht1', one_smul]
    exact subset_dConvexHull D _ (Or.inr (mem_singleton p))
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht1'
  rw [mem_dConvexHull_iff]
  intro I hI hxI
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, q, rfl⟩
  have htr := translate_subset_of_mem_directionQuadrants hD hα hQ hxI
  have h0_mem_S : (0 : Plane) ∈ disk r ∪ {p} := Or.inl (mem_disk_iff.mpr (by simpa using hr0))
  have hp_mem_S : p ∈ disk r ∪ {p} := Or.inr (mem_singleton p)
  -- Helper: if some `y ∈ disk r ∪ {p}` has `y - t • p ∈ Q`, then `I` meets `disk r ∪ {p}`
  have hit_of : ∀ y ∈ disk r ∪ {p}, y - t • p ∈ Q →
      ((fun z ↦ z + q) '' Q ∩ (disk r ∪ {p})).Nonempty := fun y hyS hyQ ↦
    ⟨y, htr ⟨y - t • p, hyQ, sub_add_cancel y (t • p)⟩, hyS⟩
  -- Helper for `rightQuadrant a b` (`IsDPair D a b`), which also handles `leftQuadrant` by negation
  have hright_hit : ∀ a b : Plane, IsDPair D a b →
      ∃ y ∈ disk r ∪ {p}, y - t • p ∈ rightQuadrant a b := by
    intro a b hp_ab
    have haD := (isDPair_iff.mp hp_ab).1
    have hbD := (isDPair_iff.mp hp_ab).2.1
    have ha_n := norm_eq_one_of_mem_directionSet hD haD
    have hb_n := norm_eq_one_of_mem_directionSet hD hbD
    have hα_ab : ccwAngle a b ≤ Real.pi / 2 := (ccwAngle_le_directionDensity hp_ab).trans hα
    have hdet_ab : 0 < det2 a b := by
      rw [det2_eq_sin_ccwAngle ha_n hb_n]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos a b) (by linarith [Real.pi_pos])
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet_ab]
    rcases lt_or_gt_of_ne (hdet_ne a haD) with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne (hdet_ne b hbD) with hb_neg | hb_pos
    · -- Both `< 0`: `p - t • p = (1 - t) • p` works
      refine ⟨p, hp_mem_S, mem_rightHalfPlane_iff.mpr ?_, mem_rightHalfPlane_iff.mpr ?_⟩
      · rw [show p - t • p = (1 - t) • p by module, det2_smul_right']; nlinarith
      · rw [show p - t • p = (1 - t) • p by module, det2_smul_right']; nlinarith
    · -- `det2 a p < 0` and `det2 b p > 0`: `u` lies strictly inside `(a, b)`!
      have hdet_au : 0 < det2 a u := by
        dsimp only [u]; rw [det2_smul_right', det2_neg_right]; nlinarith [inv_pos.mpr hp_pos]
      have hdet_bu : det2 b u < 0 := by
        dsimp only [u]; rw [det2_smul_right', det2_neg_right]; nlinarith [inv_pos.mpr hp_pos]
      have hlt_ab : ccwAngle a u < ccwAngle a b :=
        ccwAngle_lt_of_det2_pos_neg_unit ha_n hb_n hu_n hdet_au hdet_bu
      have hproj_le : -det2 a p ≤ r := (hcond a b hp_ab hlt_ab).1
      -- Orthogonal projection `p₁` of `0` onto `p + ℝ a` lies in `disk r` and `p₁ - t • p ∈ Q`
      let p₁ : Plane := p + (-inner ℝ p a) • a
      have hp₁_norm : ‖p₁‖ ≤ r := by
        have hsq : ‖p₁‖ ^ 2 = det2 a p ^ 2 := by
          have h1 : ‖p₁‖ ^ 2 = ‖p‖ ^ 2 - inner ℝ p a ^ 2 := by
            dsimp only [p₁]
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, ha_n, mul_one,
              inner_smul_right, sq_abs]
            ring
          have hlag := inner_sq_add_det2_sq a p
          rw [ha_n, one_pow, one_mul] at hlag
          linarith
        nlinarith [norm_nonneg p₁]
      refine ⟨p₁, Or.inl (mem_disk_iff.mpr hp₁_norm),
        mem_rightHalfPlane_iff.mpr ?_, mem_rightHalfPlane_iff.mpr ?_⟩
      · dsimp only [p₁]
        rw [show p + (-inner ℝ p a) • a - t • p = (1 - t) • p + (-inner ℝ p a) • a by module,
          det2_add_right, det2_smul_right', det2_smul_right', det2_self, mul_zero, add_zero]
        nlinarith
      · -- Compute `det2 b p₁ = -‖p‖ * sin φ₁ * cos(ccwAngle a b) ≤ 0`
        have hφ₁_add := ccwAngle_add_of_lt ha_n hu_n hb_n hlt_ab
        have hdet_bp₁ : det2 b p₁ ≤ 0 := by
          have h1 : det2 b p₁ = det2 b p + (-inner ℝ p a) * det2 b a := by
            dsimp only [p₁]; rw [det2_add_right, det2_smul_right']
          rw [h1, hp_eq_u, det2_smul_right', inner_smul_left, real_inner_comm a u,
            det2_comm a b]
          simp only [conj_trivial]
          rw [det2_eq_sin_ccwAngle hb_n hu_n, inner_eq_cos_ccwAngle ha_n hu_n,
            det2_eq_sin_ccwAngle ha_n hb_n]
          have hbu_eq : ccwAngle b u = 2 * Real.pi - ccwAngle u b := by
            have hne_bu : b ≠ u := fun h ↦ by
              rw [h, det2_self] at hdet_bu; exact lt_irrefl 0 hdet_bu
            linarith [ccwAngle_add_symm hb_n hu_n hne_bu]
          rw [hbu_eq, Real.sin_two_pi_sub, ← hφ₁_add, Real.sin_add]
          have htrig : -‖p‖ * -Real.sin (ccwAngle u b) + -(-‖p‖ * Real.cos (ccwAngle a u)) *
              -(Real.sin (ccwAngle a u) * Real.cos (ccwAngle u b) +
                Real.cos (ccwAngle a u) * Real.sin (ccwAngle u b)) =
              -‖p‖ * Real.sin (ccwAngle a u) *
                (Real.cos (ccwAngle a u) * Real.cos (ccwAngle u b) -
                  Real.sin (ccwAngle a u) * Real.sin (ccwAngle u b)) := by
            have hsc := Real.sin_sq_add_cos_sq (ccwAngle a u)
            linear_combination (-‖p‖ * Real.sin (ccwAngle u b)) * hsc
          rw [htrig, ← Real.cos_add, hφ₁_add]
          have hsin_pos : 0 < Real.sin (ccwAngle a u) := by
            rwa [← det2_eq_sin_ccwAngle ha_n hu_n]
          have hcos_nn : 0 ≤ Real.cos (ccwAngle a b) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [ccwAngle_pos a b, Real.pi_pos], hα_ab⟩
          nlinarith [mul_nonneg (mul_nonneg hp_pos.le hsin_pos.le) hcos_nn]
        rw [det2_sub_right, det2_smul_right']
        nlinarith
    · -- `det2 a p > 0` and `det2 b p < 0`: `u` lies strictly inside `(-a, -b)`!
      have hna_n : ‖-a‖ = 1 := by rw [norm_neg]; exact ha_n
      have hnb_n : ‖-b‖ = 1 := by rw [norm_neg]; exact hb_n
      have hdet_nau : 0 < det2 (-a) u := by
        dsimp only [u]; rw [det2_neg_left, det2_smul_right', det2_neg_right]
        nlinarith [inv_pos.mpr hp_pos]
      have hdet_nbu : det2 (-b) u < 0 := by
        dsimp only [u]; rw [det2_neg_left, det2_smul_right', det2_neg_right]
        nlinarith [inv_pos.mpr hp_pos]
      have hlt_nab : ccwAngle (-a) u < ccwAngle (-a) (-b) :=
        ccwAngle_lt_of_det2_pos_neg_unit hna_n hnb_n hu_n hdet_nau hdet_nbu
      have hproj_le : det2 (-b) p ≤ r := (hcond (-a) (-b) (isDPair_neg hD hp_ab) hlt_nab).2
      -- Orthogonal projection `p₂` of `0` onto `p + ℝ b` lies in `disk r` and `p₂ - t • p ∈ Q`
      let p₂ : Plane := p + (-inner ℝ p b) • b
      have hp₂_norm : ‖p₂‖ ≤ r := by
        have hsq : ‖p₂‖ ^ 2 = det2 b p ^ 2 := by
          have h1 : ‖p₂‖ ^ 2 = ‖p‖ ^ 2 - inner ℝ p b ^ 2 := by
            dsimp only [p₂]
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hb_n, mul_one,
              inner_smul_right, sq_abs]
            ring
          have hlag := inner_sq_add_det2_sq b p
          rw [hb_n, one_pow, one_mul] at hlag
          linarith
        rw [det2_neg_left] at hproj_le
        nlinarith [norm_nonneg p₂]
      refine ⟨p₂, Or.inl (mem_disk_iff.mpr hp₂_norm),
        mem_rightHalfPlane_iff.mpr ?_, mem_rightHalfPlane_iff.mpr ?_⟩
      · -- Compute `det2 a p₂ = -‖p‖ * sin(u, -b) * cos(ccwAngle a b) ≤ 0`
        have hφ_add := ccwAngle_add_of_lt hna_n hu_n hnb_n hlt_nab
        have hdet_ap₂ : det2 a p₂ ≤ 0 := by
          have h1 : det2 a p₂ = det2 a p + (-inner ℝ p b) * det2 a b := by
            dsimp only [p₂]; rw [det2_add_right, det2_smul_right']
          rw [h1, hp_eq_u, det2_smul_right', inner_smul_left, real_inner_comm b u]
          simp only [conj_trivial]
          have hbu : inner ℝ b u = -inner ℝ (-b) u := by rw [inner_neg_left, neg_neg]
          have hau : det2 a u = -det2 (-a) u := by rw [det2_neg_left, neg_neg]
          rw [hbu, hau, inner_eq_cos_ccwAngle hnb_n hu_n, det2_eq_sin_ccwAngle hna_n hu_n,
            det2_eq_sin_ccwAngle ha_n hb_n, ← ccwAngle_neg_neg a b]
          have hnbu_eq : ccwAngle (-b) u = 2 * Real.pi - ccwAngle u (-b) := by
            have hne : (-b) ≠ u := by
              intro h; rw [h, det2_self] at hdet_nbu; exact lt_irrefl 0 hdet_nbu
            linarith [ccwAngle_add_symm hnb_n hu_n hne]
          rw [hnbu_eq, Real.cos_two_pi_sub, ← hφ_add, Real.sin_add]
          have htrig : -‖p‖ * -Real.sin (ccwAngle (-a) u) +
              -(-‖p‖ * -Real.cos (ccwAngle u (-b))) *
                (Real.sin (ccwAngle (-a) u) * Real.cos (ccwAngle u (-b)) +
                  Real.cos (ccwAngle (-a) u) * Real.sin (ccwAngle u (-b))) =
              -‖p‖ * Real.sin (ccwAngle u (-b)) *
                (Real.cos (ccwAngle (-a) u) * Real.cos (ccwAngle u (-b)) -
                  Real.sin (ccwAngle (-a) u) * Real.sin (ccwAngle u (-b))) := by
            have hsc := Real.sin_sq_add_cos_sq (ccwAngle u (-b))
            linear_combination (-‖p‖ * Real.sin (ccwAngle (-a) u)) * hsc
          rw [htrig, ← Real.cos_add, hφ_add, ccwAngle_neg_neg]
          have hsin_pos : 0 < Real.sin (ccwAngle u (-b)) := by
            have hle : ccwAngle u (-b) < Real.pi := by
              have hle2 : ccwAngle (-a) (-b) ≤ Real.pi / 2 := by rw [ccwAngle_neg_neg]; exact hα_ab
              linarith [ccwAngle_pos (-a) u, Real.pi_pos]
            exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) hle
          have hcos_nn : 0 ≤ Real.cos (ccwAngle a b) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [ccwAngle_pos a b, Real.pi_pos], hα_ab⟩
          nlinarith [mul_nonneg (mul_nonneg hp_pos.le hsin_pos.le) hcos_nn]
        rw [det2_sub_right, det2_smul_right']
        nlinarith
      · dsimp only [p₂]
        rw [show p + (-inner ℝ p b) • b - t • p = (1 - t) • p + (-inner ℝ p b) • b by module,
          det2_add_right, det2_smul_right', det2_smul_right', det2_self, mul_zero, add_zero]
        exact mul_neg_of_pos_of_neg (by linarith) hb_neg
    · -- Both `> 0`: `0 - t • p = -t • p` works
      refine ⟨0, h0_mem_S, mem_rightHalfPlane_iff.mpr ?_, mem_rightHalfPlane_iff.mpr ?_⟩
      · rw [zero_sub, det2_neg_right, det2_smul_right']; nlinarith
      · rw [zero_sub, det2_neg_right, det2_smul_right']; nlinarith
  rcases mem_directionQuadrants_iff.mp hQ with ⟨v, hv, rfl | rfl⟩ | ⟨a, b, hp_ab, rfl | rfl⟩
  · rcases lt_or_gt_of_ne (hdet_ne v hv) with hneg | hpos
    · exact hit_of 0 h0_mem_S (mem_leftHalfPlane_iff.mpr (by
        rw [zero_sub, det2_neg_right, det2_smul_right']; nlinarith))
    · exact hit_of p hp_mem_S (mem_leftHalfPlane_iff.mpr (by
        rw [show p - t • p = (1 - t) • p by module, det2_smul_right']; nlinarith))
  · rcases lt_or_gt_of_ne (hdet_ne v hv) with hneg | hpos
    · exact hit_of p hp_mem_S (mem_rightHalfPlane_iff.mpr (by
        rw [show p - t • p = (1 - t) • p by module, det2_smul_right']; nlinarith))
    · exact hit_of 0 h0_mem_S (mem_rightHalfPlane_iff.mpr (by
        rw [zero_sub, det2_neg_right, det2_smul_right']; nlinarith))
  · obtain ⟨y, hyS, hyQ⟩ := hright_hit a b hp_ab
    exact hit_of y hyS hyQ
  · obtain ⟨y, hyS, hyQ⟩ := hright_hit (-a) (-b) (isDPair_neg hD hp_ab)
    exact hit_of y hyS (by rwa [leftQuadrant_eq_rightQuadrant_neg])

/-- Every `D`-pair of angular width strictly larger than `π / 4` contains at least one of the 8
grid directions `unitDir (k * π / 4)` in its open counterclockwise arc, so there are at most `8`
such `D`-pairs. -/
private theorem bigDPairs_finite_card_le_eight {D : Set Plane} (hD : IsDirectionSet D) :
    let Big : Set (Plane × Plane) := {p | IsDPair D p.1 p.2 ∧ Real.pi / 4 < ccwAngle p.1 p.2}
    Big.Finite ∧ Big.ncard ≤ 8 := by
  intro Big
  have hex_k : ∀ p : Big, ∃ k : Fin 8,
      ccwAngle p.1.1 (unitDir ((k.1 : ℝ) * Real.pi / 4)) < ccwAngle p.1.1 p.1.2 := by
    rintro ⟨⟨v₁, v₂⟩, hp, hgt⟩
    have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
    obtain ⟨θ₁, _, hv₁_eq⟩ := exists_unitDir_of_norm_eq_one hv₁_n
    have hpi4 : (0 : ℝ) < Real.pi / 4 := by positivity
    let m : ℤ := Int.floor (θ₁ / (Real.pi / 4)) + 1
    have hm_gt : θ₁ / (Real.pi / 4) < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Int.lt_floor_add_one _
    have hm_le : (m : ℝ) ≤ θ₁ / (Real.pi / 4) + 1 := by
      dsimp only [m]; push_cast; linarith [Int.floor_le (θ₁ / (Real.pi / 4))]
    have h1 : θ₁ < (m : ℝ) * (Real.pi / 4) := by
      have := mul_lt_mul_of_pos_right hm_gt hpi4
      rwa [div_mul_cancel₀ _ hpi4.ne'] at this
    have h2 : (m : ℝ) * (Real.pi / 4) ≤ θ₁ + Real.pi / 4 := by
      have := mul_le_mul_of_nonneg_right hm_le hpi4.le
      rw [add_mul, div_mul_cancel₀ _ hpi4.ne', one_mul] at this
      exact this
    have hmod_nn : 0 ≤ m % 8 := Int.emod_nonneg m (by norm_num)
    have hmod_lt : m % 8 < 8 := Int.emod_lt_of_pos m (by norm_num)
    let k : Fin 8 := ⟨(m % 8).toNat, by omega⟩
    have hk_cast : (k.1 : ℤ) = m % 8 := Int.toNat_of_nonneg hmod_nn
    have hunit_eq : unitDir ((k.1 : ℝ) * Real.pi / 4) = unitDir ((m : ℝ) * (Real.pi / 4)) := by
      have hdiv : (m : ℤ) = (k.1 : ℤ) + (m / 8) * 8 := by
        have := Int.emod_add_mul_ediv m 8; linarith [hk_cast]
      have hdivR : (m : ℝ) = (k.1 : ℝ) + ((m / 8 : ℤ) : ℝ) * 8 := by exact_mod_cast hdiv
      rw [hdivR, show ((k.1 : ℝ) + ((m / 8 : ℤ) : ℝ) * 8) * (Real.pi / 4) =
        (k.1 : ℝ) * Real.pi / 4 + ((m / 8 : ℤ) : ℝ) * (2 * Real.pi) by ring]
      exact (unitDir_add_int_mul_two_pi _ _).symm
    refine ⟨k, ?_⟩
    change ccwAngle v₁ (unitDir ((k.1 : ℝ) * Real.pi / 4)) < ccwAngle v₁ v₂
    dsimp only at hv₁_eq
    rw [hunit_eq]
    conv_lhs => rw [hv₁_eq]
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith [Real.pi_pos])]
    linarith
  let f : Big → Fin 8 := fun p ↦ Classical.choose (hex_k p)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hfeq
    by_contra hne
    have h1 : ccwAngle p₁.1.1 (unitDir (((f p₁).1 : ℝ) * Real.pi / 4)) < ccwAngle p₁.1.1 p₁.1.2 :=
      Classical.choose_spec (hex_k p₁)
    have h2 : ccwAngle p₂.1.1 (unitDir (((f p₂).1 : ℝ) * Real.pi / 4)) < ccwAngle p₂.1.1 p₂.1.2 :=
      Classical.choose_spec (hex_k p₂)
    rw [← hfeq] at h2
    exact dpair_openArc_disjoint hD p₁.2.1 p₂.2.1 (fun h ↦ hne (Subtype.ext h))
      (norm_unitDir _) h1 h2
  have : Finite Big := Finite.of_injective f hf_inj
  have hfin : Big.Finite := Set.toFinite Big
  refine ⟨hfin, ?_⟩
  have hcard : Nat.card Big ≤ Nat.card (Fin 8) := Nat.card_le_card_of_injective f hf_inj
  rw [Set.ncard_def, ← Nat.card_fin 8]
  exact hcard

/-- General geometric cap covering of the unsafe set relative to `disk r` for all `0 ≤ r ≤ 1`:
`unsafeSet D r` is covered by at most `16` circular caps of `unitDisk` with height `≤ 4 (1 - r)`
and base length `≤ 4 √(1 - r²)`. -/
theorem unsafeSet_covered_by_caps {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ caps : Finset DiskCap, caps.card ≤ 16 ∧
      unsafeSet D r ⊆ ⋃ c ∈ caps, c.toSet ∧
      (∀ c ∈ caps, c.height ≤ 4 * (1 - r) ∧ c.baseLength ≤ 4 * Real.sqrt (1 - r ^ 2)) := by
  classical
  by_cases hr_small : r ≤ Real.sqrt 2 / 2
  · -- Small `r ≤ √2 / 2`: two half-disk caps cover all of `unitDisk`
    let c₁ : DiskCap := ⟨unitDir 0, 1, norm_unitDir 0, zero_le_one, by norm_num⟩
    let c₂ : DiskCap := ⟨-unitDir 0, 1, by rw [norm_neg]; exact norm_unitDir 0,
      zero_le_one, by norm_num⟩
    have h4h : (1 : ℝ) ≤ 4 * (1 - r) := by
      have hsq2 : Real.sqrt 2 < 3 / 2 := by
        have : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have h4b : (2 : ℝ) ≤ 4 * Real.sqrt (1 - r ^ 2) := by
      have hsq : (1 / 2 : ℝ) ≤ 1 - r ^ 2 := by
        have : r ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by nlinarith
        rw [div_pow, Real.sq_sqrt (by norm_num)] at this
        linarith
      have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - r ^ 2) := by
        have : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt (1 - r ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (by linarith)]; norm_num; linarith
        nlinarith [Real.sqrt_nonneg (1 - r ^ 2)]
      linarith
    refine ⟨{c₁, c₂}, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by norm_num)
    · intro p hp
      have hpD : p ∈ unitDisk := (mem_unsafeSet_iff.mp hp).1
      rcases le_total 0 (inner ℝ p (unitDir 0)) with hpos | hneg
      · exact mem_iUnion₂.mpr ⟨c₁, Finset.mem_insert_self _ _,
          DiskCap.mem_toSet_iff.mpr ⟨hpD, by simpa [c₁] using hpos⟩⟩
      · exact mem_iUnion₂.mpr ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          DiskCap.mem_toSet_iff.mpr ⟨hpD, by simp only [c₂, sub_self, inner_neg_right]; linarith⟩⟩
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;>
        exact ⟨h4h, by rw [DiskCap.baseLength_eq]; dsimp only [c₁, c₂]; norm_num; exact h4b⟩
  -- Main case: `√2 / 2 < r ≤ 1`
  have hr_gt : Real.sqrt 2 / 2 < r := not_le.mp hr_small
  let Big : Set (Plane × Plane) := {p | IsDPair D p.1 p.2 ∧ Real.pi / 4 < ccwAngle p.1 p.2}
  obtain ⟨hBig_fin, hBig_card⟩ := bigDPairs_finite_card_le_eight hD
  let BigF : Finset (Plane × Plane) := hBig_fin.toFinset
  have hBigF_card : BigF.card ≤ 8 := by
    rwa [← Set.ncard_coe_finset BigF, Set.Finite.coe_toFinset]
  let mkCap1 : Plane × Plane → DiskCap := fun pair ↦
    if h : ‖pair.1‖ = 1 then
      ⟨EuclideanGeometry.planarRot (-(Real.pi / 2)) pair.1, 1 - r,
        by rw [(EuclideanGeometry.planarRot _).norm_map]; exact h,
        by linarith, by linarith⟩
    else ⟨unitDir 0, 1 - r, norm_unitDir 0, by linarith, by linarith⟩
  let mkCap2 : Plane × Plane → DiskCap := fun pair ↦
    if h : ‖pair.2‖ = 1 then
      ⟨EuclideanGeometry.planarRot (Real.pi / 2) pair.2, 1 - r,
        by rw [(EuclideanGeometry.planarRot _).norm_map]; exact h,
        by linarith, by linarith⟩
    else ⟨unitDir 0, 1 - r, norm_unitDir 0, by linarith, by linarith⟩
  let caps : Finset DiskCap := BigF.image mkCap1 ∪ BigF.image mkCap2
  refine ⟨caps, ?_, ?_, ?_⟩
  · calc caps.card ≤ (BigF.image mkCap1).card + (BigF.image mkCap2).card := Finset.card_union_le _ _
      _ ≤ BigF.card + BigF.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 16 := by omega
  · intro p hp
    obtain ⟨hpD, hunsafe⟩ := mem_unsafeSet_iff.mp hp
    have hp0 : p ≠ 0 := by
      intro h0; apply hunsafe
      refine isSafePoint_iff.mpr ⟨hpD, ?_⟩
      rw [h0, segment_same]
      exact singleton_subset_iff.mpr
        (subset_dConvexHull D _ (Or.inl (mem_disk_iff.mpr (by simpa using hr0))))
    have hex : ∃ v₁ v₂ : Plane, IsDPair D v₁ v₂ ∧
        ccwAngle v₁ ((‖p‖)⁻¹ • (-p)) < ccwAngle v₁ v₂ ∧
        (r < -det2 v₁ p ∨ r < det2 v₂ p) := by
      by_contra hno; push Not at hno
      exact hunsafe (isSafePoint_of_proj_le hD hα hr0 hpD hp0 hno)
    obtain ⟨v₁, v₂, hpair, hlt_u, hbig⟩ := hex
    have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair).1
    have hv₂_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair).2.1
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hp_le1 : ‖p‖ ≤ 1 := mem_unitDisk_iff.mp hpD
    let u : Plane := (‖p‖)⁻¹ • (-p)
    have hu_n : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, norm_neg, Real.norm_of_nonneg hp_pos.le,
        inv_mul_cancel₀ hp_pos.ne']
    have hp_eq_u : p = -‖p‖ • u := by
      dsimp only [u]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul, neg_neg]
    have hα_le : ccwAngle v₁ v₂ ≤ Real.pi / 2 := (ccwAngle_le_directionDensity hpair).trans hα
    have hadd := ccwAngle_add_of_lt hv₁_n hu_n hv₂_n hlt_u
    have hsin_gt : Real.sin (Real.pi / 4) < Real.sin (ccwAngle v₁ v₂) := by
      rw [Real.sin_pi_div_four]
      rcases hbig with h1 | h2
      · have heq : -det2 v₁ p = ‖p‖ * Real.sin (ccwAngle v₁ u) := by
          conv_lhs => rw [hp_eq_u]
          rw [det2_smul_right', det2_eq_sin_ccwAngle hv₁_n hu_n]; ring
        rw [heq] at h1
        have hsin_u : Real.sin (ccwAngle v₁ u) ≤ Real.sin (ccwAngle v₁ v₂) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ccwAngle_pos v₁ u, Real.pi_pos])
            hα_le hlt_u.le
        have hsin_nn : 0 ≤ Real.sin (ccwAngle v₁ u) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (ccwAngle_pos _ _).le (by linarith [Real.pi_pos])
        have : ‖p‖ * Real.sin (ccwAngle v₁ u) ≤ Real.sin (ccwAngle v₁ u) := by nlinarith
        linarith
      · have heq : det2 v₂ p = ‖p‖ * Real.sin (ccwAngle u v₂) := by
          conv_lhs => rw [hp_eq_u]
          rw [det2_smul_right', det2_comm u v₂, det2_eq_sin_ccwAngle hu_n hv₂_n]; ring
        rw [heq] at h2
        have hsin_u : Real.sin (ccwAngle u v₂) ≤ Real.sin (ccwAngle v₁ v₂) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ccwAngle_pos u v₂, Real.pi_pos])
            hα_le (by linarith [ccwAngle_pos v₁ u])
        have hsin_nn : 0 ≤ Real.sin (ccwAngle u v₂) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (ccwAngle_pos _ _).le
            (by linarith [ccwAngle_pos v₁ u, Real.pi_pos])
        have : ‖p‖ * Real.sin (ccwAngle u v₂) ≤ Real.sin (ccwAngle u v₂) := by nlinarith
        linarith
    have hgt_pi4 : Real.pi / 4 < ccwAngle v₁ v₂ := by
      by_contra hle
      have hle' := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [ccwAngle_pos v₁ v₂, Real.pi_pos]) (by linarith [Real.pi_pos]) (not_lt.mp hle)
      linarith
    have hmem_BigF : (v₁, v₂) ∈ BigF :=
      hBig_fin.mem_toFinset.mpr ⟨hpair, hgt_pi4⟩
    rcases hbig with h1 | h2
    · refine mem_iUnion₂.mpr ⟨mkCap1 (v₁, v₂),
        Finset.mem_union_left _ (Finset.mem_image_of_mem mkCap1 hmem_BigF), ?_⟩
      rw [DiskCap.mem_toSet_iff]
      refine ⟨hpD, ?_⟩
      dsimp only [mkCap1]; rw [dite_eq_left hv₁_n, sub_sub_cancel, inner_planarRot_neg_pi_div_two]
      exact h1.le
    · refine mem_iUnion₂.mpr ⟨mkCap2 (v₁, v₂),
        Finset.mem_union_right _ (Finset.mem_image_of_mem mkCap2 hmem_BigF), ?_⟩
      rw [DiskCap.mem_toSet_iff]
      refine ⟨hpD, ?_⟩
      dsimp only [mkCap2]; rw [dite_eq_left hv₂_n, sub_sub_cancel, inner_planarRot_pi_div_two]
      exact h2.le
  · intro c hc
    have hch : c.height = 1 - r := by
      rcases Finset.mem_union.mp hc with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨pair, _, rfl⟩
        dsimp only [mkCap1]; split_ifs <;> rfl
      · rcases Finset.mem_image.mp h2 with ⟨pair, _, rfl⟩
        dsimp only [mkCap2]; split_ifs <;> rfl
    refine ⟨by linarith, ?_⟩
    rw [DiskCap.baseLength_eq, hch, show (1 - r) * (2 - (1 - r)) = 1 - r ^ 2 by ring]
    linarith [Real.sqrt_nonneg (1 - r ^ 2)]

/-- **Lemma 3.13** (`lamma:bad:bad:bad:caps`, `main.tex:1028-1038`):
Let `D` be a direction set with `directionDensity D ≤ π / 2`, and let
`r = max 0 (1 - c₀ √(log n / n))` (`c₀ > 0`). Then for all `n ≥ 1`, the unsafe area
`unsafeSet D r` in `unitDisk` is covered by at most `K = 16` circular caps of `unitDisk`, each
of height `O(√(log n / n))` and base length `O((log n / n)^{1/4})`. -/
theorem lemma_unsafe_caps {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D ≤ Real.pi / 2) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ (K : ℕ) (C_h C_b : ℝ), 0 < C_h ∧ 0 < C_b ∧
      ∀ n : ℕ, 1 ≤ n →
        let r := max (0 : ℝ) (1 - c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))
        ∃ caps : Finset DiskCap, caps.card ≤ K ∧
          unsafeSet D r ⊆ ⋃ c ∈ caps, c.toSet ∧
          (∀ c ∈ caps,
            c.height ≤ C_h * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ∧
            c.baseLength ≤ C_b * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4)) := by
  refine ⟨16, 4 * c₀, 4 * Real.sqrt (2 * c₀), by positivity, by positivity, fun n hn ↦ ?_⟩
  intro r
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn (Nat.cast_nonneg n)
  have hr0 : 0 ≤ r := le_max_left 0 _
  have hr1 : r ≤ 1 := max_le zero_le_one (by linarith [mul_nonneg hc₀.le (Real.sqrt_nonneg
    (Real.log (n : ℝ) / (n : ℝ)))])
  obtain ⟨caps, hcard, hcov, hbounds⟩ := unsafeSet_covered_by_caps hD hα hr0 hr1
  refine ⟨caps, hcard, hcov, fun c hc ↦ ?_⟩
  obtain ⟨hh, hb⟩ := hbounds c hc
  have h1r : 1 - r ≤ c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp only [r]; linarith [le_max_right (0 : ℝ)
      (1 - c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)))]
  have h1r2 : 1 - r ^ 2 ≤ 2 * c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
    have : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    rw [this]; nlinarith
  have hrt_eq : Real.sqrt (Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) =
      (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hdiv_nn]
    norm_num
  refine ⟨by linarith, ?_⟩
  calc c.baseLength ≤ 4 * Real.sqrt (1 - r ^ 2) := hb
    _ ≤ 4 * Real.sqrt (2 * c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1r2) (by positivity)
    _ = 4 * Real.sqrt (2 * c₀) * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_mul (by positivity), hrt_eq]; ring

end Papers.arxiv_1111_5340
