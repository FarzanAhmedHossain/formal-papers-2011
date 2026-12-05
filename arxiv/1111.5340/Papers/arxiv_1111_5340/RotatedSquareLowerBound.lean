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

public import Papers.arxiv_1111_5340.DirectionEfron

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for the 45-Degree Rotated Rectilinear Hull in the Unit Square (Corollary 3.15)

This module proves **Corollary 3.15** (`main.tex:1287-1293`): for the 45-degree rotated
rectilinear direction set `𝒟_{xy}'` (`rotatedRectilinearDirections`), the expected number of
vertices of `𝒟_{xy}'-𝒞ℋ(N)` for `n` i.i.d. uniform points in `unitSquare` is `Ω(√n)`.

## Main results

* `isDirectionSet_rotatedRectilinearDirections`, `isClosed_rotatedRectilinearDirections`,
  `nonempty_rotatedRectilinearDirections`, `directionDensity_rotatedRectilinearDirections`:
  basic properties of `rotatedRectilinearDirections`.
* `corollary_rotated_square_lower_bound`: **Corollary 3.15** (`main.tex:1287-1293`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Properties of `rotatedRectilinearDirections` (`𝒟_{xy}'`) -/

/-- `rotatedRectilinearDirections` is a direction set (`‖v‖ = 1` and centrally symmetric). -/
theorem isDirectionSet_rotatedRectilinearDirections :
    IsDirectionSet rotatedRectilinearDirections := by
  refine isDirectionSet_iff.mpr ⟨?_, ?_⟩
  · intro v hv
    rcases mem_rotatedRectilinearDirections_iff.mp hv with rfl | rfl | rfl | rfl <;>
      exact norm_unitDir _
  · intro v hv
    rw [mem_rotatedRectilinearDirections_iff] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · right; right; left
      rw [neg_unitDir]; congr 1; ring
    · right; right; right
      rw [neg_unitDir]; congr 1; ring
    · left
      rw [neg_unitDir, show 5 * Real.pi / 4 + Real.pi = Real.pi / 4 + 2 * Real.pi by ring,
        unitDir_add_two_pi]
    · right; left
      rw [neg_unitDir, show 7 * Real.pi / 4 + Real.pi = 3 * Real.pi / 4 + 2 * Real.pi by ring,
        unitDir_add_two_pi]

/-- `rotatedRectilinearDirections` is closed (it has 4 elements). -/
theorem isClosed_rotatedRectilinearDirections : IsClosed rotatedRectilinearDirections := by
  have hfin : rotatedRectilinearDirections.Finite := by
    have heq : rotatedRectilinearDirections =
        ({unitDir (Real.pi / 4), unitDir (3 * Real.pi / 4),
          unitDir (5 * Real.pi / 4), unitDir (7 * Real.pi / 4)} : Set Plane) := by
      ext v; exact mem_rotatedRectilinearDirections_iff
    rw [heq]
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  exact hfin.isClosed

/-- `rotatedRectilinearDirections` is nonempty. -/
theorem nonempty_rotatedRectilinearDirections : rotatedRectilinearDirections.Nonempty :=
  ⟨unitDir (Real.pi / 4), mem_rotatedRectilinearDirections_iff.mpr (Or.inl rfl)⟩

/-- Helper: `ccwAngle` between the four consecutive directions of `rotatedRectilinearDirections`. -/
private theorem isDPair_rotated_34_54 :
    IsDPair rotatedRectilinearDirections
      (unitDir (3 * Real.pi / 4)) (unitDir (5 * Real.pi / 4)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang : ccwAngle (unitDir (3 * Real.pi / 4)) (unitDir (5 * Real.pi / 4)) = Real.pi / 2 := by
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
  refine isDPair_iff.mpr ⟨mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inl rfl)),
    mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_⟩
  · intro heq
    rw [heq] at hang
    linarith [ccwAngle_self_of_norm_eq_one (norm_unitDir (5 * Real.pi / 4))]
  · intro w hw hlt
    rw [hang] at hlt
    rcases mem_rotatedRectilinearDirections_iff.mp hw with rfl | rfl | rfl | rfl
    · have h1 : ccwAngle (unitDir (3 * Real.pi / 4)) (unitDir (Real.pi / 4)) =
          3 * Real.pi / 2 := by
        conv_lhs =>
          arg 2
          rw [← unitDir_add_two_pi (Real.pi / 4)]
        rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
      linarith
    · rw [ccwAngle_self_of_norm_eq_one (norm_unitDir _)] at hlt; linarith
    · rw [hang] at hlt; exact lt_irrefl _ hlt
    · have h1 : ccwAngle (unitDir (3 * Real.pi / 4)) (unitDir (7 * Real.pi / 4)) = Real.pi := by
        rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
      linarith

/-- The direction density of `rotatedRectilinearDirections` equals `π / 2`. -/
theorem directionDensity_rotatedRectilinearDirections :
    directionDensity rotatedRectilinearDirections = Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  apply le_antisymm
  · rw [directionDensity_eq]
    have hne : (({p : Plane × Plane | IsDPair rotatedRectilinearDirections p.1 p.2}).image
        (fun p ↦ ccwAngle p.1 p.2)).Nonempty :=
      ⟨_, ⟨(unitDir (3 * Real.pi / 4), unitDir (5 * Real.pi / 4)), isDPair_rotated_34_54, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨⟨v₁, v₂⟩, hp, rfl⟩
    obtain ⟨hv₁, _, _, hno⟩ := isDPair_iff.mp hp
    rcases mem_rotatedRectilinearDirections_iff.mp hv₁ with rfl | rfl | rfl | rfl
    · have hmem : unitDir (3 * Real.pi / 4) ∈ rotatedRectilinearDirections :=
        mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inl rfl))
      have hle := not_lt.mp (hno _ hmem)
      rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)] at hle
      linarith
    · have hmem : unitDir (5 * Real.pi / 4) ∈ rotatedRectilinearDirections :=
        mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hle := not_lt.mp (hno _ hmem)
      rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)] at hle
      linarith
    · have hmem : unitDir (7 * Real.pi / 4) ∈ rotatedRectilinearDirections :=
        mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
      have hle := not_lt.mp (hno _ hmem)
      rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)] at hle
      linarith
    · have hmem : unitDir (Real.pi / 4) ∈ rotatedRectilinearDirections :=
        mem_rotatedRectilinearDirections_iff.mpr (Or.inl rfl)
      have hle := not_lt.mp (hno _ hmem)
      have h1 : ccwAngle (unitDir (7 * Real.pi / 4)) (unitDir (Real.pi / 4)) = Real.pi / 2 := by
        conv_lhs =>
          arg 2
          rw [← unitDir_add_two_pi (Real.pi / 4)]
        rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
      linarith
  · have h1 := ccwAngle_le_directionDensity isDPair_rotated_34_54
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)] at h1
    linarith

/-- Explicit coordinate characterization of the upward `π / 2`-quadrant
`Q_top = rightQuadrant (unitDir (3π/4)) (unitDir (5π/4)) = {z | |z 0| < z 1}`. -/
private theorem mem_topQuadrant_iff {z : Plane} :
    z ∈ rightQuadrant (unitDir (3 * Real.pi / 4)) (unitDir (5 * Real.pi / 4)) ↔ |z 0| < z 1 := by
  have hdet : 0 < det2 (unitDir (3 * Real.pi / 4)) (unitDir (5 * Real.pi / 4)) := by
    rw [det2_unitDir_unitDir, show 5 * Real.pi / 4 - 3 * Real.pi / 4 = Real.pi / 2 by ring,
      Real.sin_pi_div_two]
    norm_num
  rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff, mem_rightHalfPlane_iff,
    mem_rightHalfPlane_iff, det2_eq, det2_eq, unitDir_apply_zero, unitDir_apply_one,
    unitDir_apply_zero, unitDir_apply_one]
  have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hc5 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_four]
  have hs5 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_four]
  rw [hc3, hs3, hc5, hs5, abs_lt]
  have hsq : 0 < Real.sqrt 2 / 2 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Vertex criterion for `𝒟_{xy}'`: if `S` is finite, `q ∈ S`, and every other point `s ∈ S \ {q}`
lies strictly below the upward 45-degree cone `q + {z | |z 0| ≤ z 1}`, then `q` is a geometric
vertex of `dConvexHull rotatedRectilinearDirections S`. -/
private theorem mem_polygonalVertices_of_empty_closed_topCone {S : Set Plane} (hS : S.Finite)
    {q : Plane} (hqS : q ∈ S)
    (hcone : ∀ s ∈ S, s ≠ q → s 1 - q 1 < |s 0 - q 0|) :
    q ∈ polygonalVertices (dConvexHull rotatedRectilinearDirections S) := by
  classical
  let D' := rotatedRectilinearDirections
  let C := dConvexHull D' S
  let Qtop := rightQuadrant (unitDir (3 * Real.pi / 4)) (unitDir (5 * Real.pi / 4))
  have hQtop_mem : Qtop ∈ directionQuadrants D' :=
    mem_directionQuadrants_iff.mpr (Or.inr ⟨_, _, isDPair_rotated_34_54, Or.inl rfl⟩)
  have hclC : IsClosed C :=
    isClosed_dConvexHull isDirectionSet_rotatedRectilinearDirections
      (by rw [directionDensity_rotatedRectilinearDirections]; linarith [Real.pi_pos]) S
  -- Positive margin `δ > 0` separating all `s ∈ S \ {q}` from the closed top cone at `q`
  have hδ_exists : ∃ δ > (0 : ℝ), ∀ s ∈ S, s ≠ q → s 1 - q 1 + 2 * δ ≤ |s 0 - q 0| := by
    let T : Finset Plane := hS.toFinset.erase q
    by_cases hT : T.Nonempty
    · let m : ℝ := T.inf' hT (fun s ↦ |s 0 - q 0| - (s 1 - q 1))
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro s hs
        have hs' := Finset.mem_erase.mp hs
        linarith [hcone s (hS.mem_toFinset.mp hs'.2) hs'.1]
      refine ⟨m / 2, by positivity, fun s hs hne ↦ ?_⟩
      have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hne, hS.mem_toFinset.mpr hs⟩
      have hle : m ≤ |s 0 - q 0| - (s 1 - q 1) := Finset.inf'_le _ hsT
      linarith
    · refine ⟨1, zero_lt_one, fun s hs hne ↦ ?_⟩
      exfalso; exact hT ⟨s, Finset.mem_erase.mpr ⟨hne, hS.mem_toFinset.mpr hs⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_exists
  -- Every point `p ∈ B(q, δ)` with `p 1 - q 1 > -|p 0 - q 0|` lies outside `C`
  have hout : ∀ p ∈ Metric.ball q δ, -|p 0 - q 0| < p 1 - q 1 → p ∉ C := by
    intro p hp_b hp_above hpC
    rw [Metric.mem_ball, dist_eq_norm] at hp_b
    let gap : ℝ := (p 1 - q 1) + |p 0 - q 0|
    have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
    let ε : ℝ := min (gap / 2) ((δ - ‖p - q‖) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
    let p' : Plane := p - ε • unitDir (Real.pi / 2)
    have hp'_0 : p' 0 = p 0 := by
      simp [p', PiLp.sub_apply, PiLp.smul_apply, unitDir_apply_zero, Real.cos_pi_div_two]
    have hp'_1 : p' 1 = p 1 - ε := by
      simp [p', PiLp.sub_apply, PiLp.smul_apply, unitDir_apply_one, Real.sin_pi_div_two]
    have hp'_ball : ‖p' - q‖ < δ := by
      have h1 : ‖p' - p‖ = ε := by
        rw [show p' - p = (-ε) • unitDir (Real.pi / 2) by dsimp only [p']; module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos, norm_unitDir, mul_one]
      have htri : ‖p' - q‖ ≤ ‖p' - p‖ + ‖p - q‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (p' - p) (p - q)
      have hε_le : ε ≤ (δ - ‖p - q‖) / 2 := min_le_right _ _
      linarith
    have hp_in_I : p ∈ (fun z ↦ z + p') '' Qtop := by
      refine ⟨p - p', ?_, sub_add_cancel p p'⟩
      rw [mem_topQuadrant_iff]
      change |p 0 - p' 0| < p 1 - p' 1
      rw [hp'_0, hp'_1, sub_self, abs_zero]
      linarith
    have hI_mem : (fun z ↦ z + p') '' Qtop ∈ directionTranslates D' :=
      mem_directionTranslates_iff'.mpr ⟨Qtop, hQtop_mem, p', rfl⟩
    obtain ⟨s, ⟨z, hzQ, hzs⟩, hsS⟩ := mem_dConvexHull_iff.mp hpC _ hI_mem hp_in_I
    have hz_eq : z = s - p' := by rw [← hzs, add_sub_cancel_right]
    rw [hz_eq, mem_topQuadrant_iff] at hzQ
    change |s 0 - p' 0| < s 1 - p' 1 at hzQ
    by_cases hsq : s = q
    · rw [hsq, hp'_0, hp'_1, abs_sub_comm] at hzQ
      have hε_le : ε ≤ gap / 2 := min_le_left _ _
      dsimp only [gap] at hε_le
      linarith
    · have hmar := hδ s hsS hsq
      have h0_le : |p' 0 - q 0| < δ := by
        have hcomp : |(p' - q) 0| ≤ ‖p' - q‖ := PiLp.norm_apply_le (p' - q) 0
        exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using hcomp) hp'_ball
      have h1_le : |p' 1 - q 1| < δ := by
        have hcomp : |(p' - q) 1| ≤ ‖p' - q‖ := PiLp.norm_apply_le (p' - q) 1
        exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using hcomp) hp'_ball
      have htri : |s 0 - q 0| ≤ |s 0 - p' 0| + |p' 0 - q 0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (s 0 - p' 0) (p' 0 - q 0)
      have h1_abs := (abs_lt.mp h1_le).1
      linarith
  have hqC : q ∈ C := subset_dConvexHull D' S hqS
  have hq_fr : q ∈ frontier C := by
    refine ⟨subset_closure hqC, fun hq_int ↦ ?_⟩
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq_int)
    let t : ℝ := min (ρ / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let p : Plane := q + t • unitDir (Real.pi / 2)
    have hp_norm : ‖p - q‖ = t := by
      rw [show p - q = t • unitDir (Real.pi / 2) by dsimp only [p]; abel,
        norm_smul, Real.norm_of_nonneg ht_pos.le, norm_unitDir, mul_one]
    have hp_in_C : p ∈ C := hρ_ball (by
      rw [Metric.mem_ball, dist_eq_norm, hp_norm]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hp_ball_δ : p ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm, hp_norm]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hp_0 : p 0 - q 0 = 0 := by
      simp [p, PiLp.add_apply, PiLp.smul_apply, unitDir_apply_zero, Real.cos_pi_div_two]
    have hp_1 : p 1 - q 1 = t := by
      simp [p, PiLp.add_apply, PiLp.smul_apply, unitDir_apply_one, Real.sin_pi_div_two]
    exact hout p hp_ball_δ (by rw [hp_0, hp_1, abs_zero, neg_zero]; exact ht_pos) hp_in_C
  refine mem_polygonalVertices_iff.mpr ⟨hq_fr, fun hflat ↦ ?_⟩
  obtain ⟨_, ε, hε_pos, u, hu_n, hfr_eq⟩ := isFlatBoundaryPoint_iff.mp hflat
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hle_side : ∀ s : ℝ, |s| = t → s * u 1 ≤ -|s * u 0| := by
    intro s hs_abs
    have hs_Ioo : s ∈ Ioo (-ε) ε := abs_lt.mp (by
      rw [hs_abs]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hp_fr : q + s • u ∈ frontier C ∩ Metric.ball q ε := by
      rw [hfr_eq]; exact ⟨s, hs_Ioo, rfl⟩
    have hp_C : q + s • u ∈ C := hclC.closure_eq ▸ hp_fr.1.1
    have hp_b : q + s • u ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        hu_n, mul_one, hs_abs]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hnot_above : ¬ (-|(q + s • u) 0 - q 0| < (q + s • u) 1 - q 1) := fun h ↦
      hout (q + s • u) hp_b h hp_C
    have h0 : (q + s • u) 0 - q 0 = s * u 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : (q + s • u) 1 - q 1 = s * u 1 := by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [h0, h1] at hnot_above
    exact not_lt.mp hnot_above
  have hp_side := hle_side t (abs_of_pos ht_pos)
  have hm_side := hle_side (-t) (by rw [abs_neg, abs_of_pos ht_pos])
  rw [abs_mul, abs_of_pos ht_pos] at hp_side
  rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_of_pos ht_pos] at hm_side
  have hu0 : u 0 = 0 := by
    have : t * |u 0| ≤ 0 := by linarith
    have : |u 0| ≤ 0 := nonpos_of_mul_nonpos_right this ht_pos
    exact abs_nonpos_iff.mp this
  have hu1 : u 1 = 0 := by
    rw [hu0, abs_zero, mul_zero, neg_zero] at hp_side hm_side
    have h1 : u 1 ≤ 0 := nonpos_of_mul_nonpos_right hp_side ht_pos
    have h2 : 0 ≤ u 1 := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * u 1) ht_pos
    linarith
  have hnorm0 : ‖u‖ ^ 2 = 0 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, hu0, hu1]
  rw [hu_n, one_pow] at hnorm0
  norm_num at hnorm0

/-! ### Open square tiles and measure-zero coordinate lines -/

/-- Open axis-aligned box `(a, b) × (c, d)` in `Plane`. -/
private def openPlaneBox (a b c d : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c d}

private theorem isOpen_openPlaneBox (a b c d : ℝ) : IsOpen (openPlaneBox a b c d) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

private theorem measurableSet_openPlaneBox (a b c d : ℝ) : MeasurableSet (openPlaneBox a b c d) :=
  (isOpen_openPlaneBox a b c d).measurableSet

/-- Vertical line `{p | p 0 = a}` has Lebesgue measure zero. -/
private theorem volume_vertical_line (a : ℝ) : volume {p : Plane | p 0 = a} = 0 := by
  have heq : {p : Plane | p 0 = a} = lineOf (unitDir (Real.pi / 2), -a) := by
    ext p
    rw [mem_lineOf_iff, det2_eq, unitDir_apply_zero, unitDir_apply_one,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [eq_comm]
  rw [heq]
  exact volume_lineOf_eq_zero (norm_unitDir _)

/-- Horizontal line `{p | p 1 = c}` has Lebesgue measure zero. -/
private theorem volume_horizontal_line (c : ℝ) : volume {p : Plane | p 1 = c} = 0 := by
  have heq : {p : Plane | p 1 = c} = lineOf (unitDir 0, c) := by
    ext p
    rw [mem_lineOf_iff, det2_eq, unitDir_apply_zero, unitDir_apply_one,
      Real.cos_zero, Real.sin_zero]
    simp [eq_comm]
  rw [heq]
  exact volume_lineOf_eq_zero (norm_unitDir _)

/-- Lebesgue area of an open axis-aligned box `(a, b) × (c, d)` equals `(b - a) * (d - c)`. -/
private theorem volume_real_openPlaneBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (openPlaneBox a b c d) = (b - a) * (d - c) := by
  let B : Set Plane := {p : Plane | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d}
  have hsub : openPlaneBox a b c d ⊆ B := fun p ⟨h0, h1⟩ ↦ ⟨⟨h0.1.le, h0.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
  have hsdiff_sub : B \ openPlaneBox a b c d ⊆
      {p : Plane | p 0 = a} ∪ {p : Plane | p 0 = b} ∪
      {p : Plane | p 1 = c} ∪ {p : Plane | p 1 = d} := by
    intro p ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hnot⟩
    simp only [openPlaneBox, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at hnot
    simp only [mem_union, mem_ofPred_eq]
    rcases hnot with (h1 | h2) | (h3 | h4)
    · left; left; left; linarith
    · left; left; right; linarith
    · left; right; linarith
    · right; linarith
  have hsdiff_zero : volume (B \ openPlaneBox a b c d) = 0 := by
    refine measure_mono_null hsdiff_sub ?_
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact volume_vertical_line a
    · exact volume_vertical_line b
    · exact volume_horizontal_line c
    · exact volume_horizontal_line d
  have hvol_eq : volume (openPlaneBox a b c d) = volume B := by
    have := measure_inter_add_sdiff (μ := volume) B (measurableSet_openPlaneBox a b c d)
    rw [hsdiff_zero, add_zero, Set.inter_eq_right.mpr hsub] at this
    exact this
  rw [measureReal_def, hvol_eq, EuclideanGeometry.volume_box a b c d,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

/-- Almost every `n`-tuple drawn from `iidUniformMeasure unitSquare n` has pairwise distinct
`y`-coordinates. -/
private theorem ae_distinct_y_iidUniformMeasure (n : ℕ) :
    ∀ᵐ ω ∂(iidUniformMeasure unitSquare n),
      ∀ i j : Fin n, i ≠ j → ω i 1 ≠ ω j 1 := by
  have hv0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have hvtop : volume unitSquare ≠ ∞ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure hv0 hvtop
  have hpair : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ ω ∂(iidUniformMeasure unitSquare n), ω i 1 ≠ ω j 1 := by
    intro i j hij
    rw [ae_iff]
    have hcond_prod : ((uniformMeasure unitSquare).prod (uniformMeasure unitSquare))
        {p : Plane × Plane | p.1 1 = p.2 1} = 0 := by
      have hmeas : MeasurableSet {p : Plane × Plane | p.1 1 = p.2 1} :=
        (isClosed_eq ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
          ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).measurableSet
      rw [Measure.prod_apply hmeas]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr ?_
      refine ae_of_all _ fun x ↦ ?_
      have heq : Prod.mk x ⁻¹' {p : Plane × Plane | p.1 1 = p.2 1} = {y : Plane | y 1 = x 1} := by
        ext y; simp [eq_comm]
      change (uniformMeasure unitSquare) (Prod.mk x ⁻¹' {p : Plane × Plane | p.1 1 = p.2 1}) = 0
      rw [heq, uniformMeasure_apply measurableSet_unitSquare,
        measure_mono_null inter_subset_right (volume_horizontal_line (x 1)), mul_zero]
    -- Push forward via the coordinate-pair map `ω ↦ (ω i, ω j)`
    have hmp : MeasurePreserving (fun ω : Fin n → Plane ↦ (ω i, ω j))
        (iidUniformMeasure unitSquare n)
        ((uniformMeasure unitSquare).prod (uniformMeasure unitSquare)) := by
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        rw [iidUniformMeasure_eq_pi]
        obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
        have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ uniformMeasure unitSquare) i
        have h2 := MeasurePreserving.prod (MeasurePreserving.id (uniformMeasure unitSquare))
          (MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ uniformMeasure unitSquare) j')
        have hcomp := h2.comp h1
        have hfun : (Prod.map id (Function.eval j') ∘
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Plane) i)) =
            fun ω : Fin (m + 1) → Plane ↦ (ω i, ω j) := by
          funext ω
          exact Prod.ext rfl (by
            change (Fin.removeNth i ω) j' = ω j
            rw [Fin.removeNth, hj'])
        rw [hfun] at hcomp
        exact hcomp
    have hpre : {ω : Fin n → Plane | ¬ (ω i 1 ≠ ω j 1)} =
        (fun ω : Fin n → Plane ↦ (ω i, ω j)) ⁻¹' {p : Plane × Plane | p.1 1 = p.2 1} := by
      ext ω; simp
    have hmeas : MeasurableSet {p : Plane × Plane | p.1 1 = p.2 1} :=
      (isClosed_eq ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).measurableSet
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, hcond_prod]
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h ↦ False.elim (h hij)
  · filter_upwards [hpair i j hij] with ω hω _
    exact hω

/-- Almost every `n`-tuple drawn from `iidUniformMeasure unitSquare n` avoids a vertical line. -/
private theorem ae_avoid_vertical_line (n : ℕ) (a : ℝ) :
    ∀ᵐ ω ∂(iidUniformMeasure unitSquare n), ∀ i : Fin n, ω i 0 ≠ a := by
  have hv0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have hvtop : volume unitSquare ≠ ∞ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure hv0 hvtop
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i)
      (iidUniformMeasure unitSquare n) (uniformMeasure unitSquare) := by
    rw [iidUniformMeasure_eq_pi]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure unitSquare) i
  have hnull : uniformMeasure unitSquare {p : Plane | p 0 = a} = 0 := by
    rw [uniformMeasure_apply measurableSet_unitSquare,
      measure_mono_null inter_subset_right (volume_vertical_line a), mul_zero]
  rw [ae_iff]
  have hpre : {ω : Fin n → Plane | ¬ ω i 0 ≠ a} =
      (Function.eval i) ⁻¹' {p : Plane | p 0 = a} := by ext ω; simp
  have hmeas : MeasurableSet {p : Plane | p 0 = a} :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, hnull]

/-- Almost every `n`-tuple drawn from `iidUniformMeasure unitSquare n` avoids a fixed horizontal
line. -/
private theorem ae_avoid_horizontal_line (n : ℕ) (c : ℝ) :
    ∀ᵐ ω ∂(iidUniformMeasure unitSquare n), ∀ i : Fin n, ω i 1 ≠ c := by
  have hv0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have hvtop : volume unitSquare ≠ ∞ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure hv0 hvtop
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i)
      (iidUniformMeasure unitSquare n) (uniformMeasure unitSquare) := by
    rw [iidUniformMeasure_eq_pi]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure unitSquare) i
  have hnull : uniformMeasure unitSquare {p : Plane | p 1 = c} = 0 := by
    rw [uniformMeasure_apply measurableSet_unitSquare,
      measure_mono_null inter_subset_right (volume_horizontal_line c), mul_zero]
  rw [ae_iff]
  have hpre : {ω : Fin n → Plane | ¬ ω i 1 ≠ c} =
      (Function.eval i) ⁻¹' {p : Plane | p 1 = c} := by ext ω; simp
  have hmeas : MeasurableSet {p : Plane | p 1 = c} :=
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, hnull]

/-! ### Corollary 3.15 (`main.tex:1287-1293`) -/

/-- **Corollary 3.15** (`main.tex:1287-1293`):
Let `𝒟_{xy}'` (`rotatedRectilinearDirections`) be the 45-degree rotation of the rectilinear
direction set, and let `N` be `n ≥ 1` points chosen uniformly and independently from `unitSquare`.
Then the expected number of vertices of `𝒟_{xy}'-𝒞ℋ(N)` is `Ω(√n)`. -/
theorem corollary_rotated_square_lower_bound :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt (n : ℝ) ≤
        expectedDConvexHullVertices rotatedRectilinearDirections unitSquare n := by
  let D' := rotatedRectilinearDirections
  have hD' : IsDirectionSet D' := isDirectionSet_rotatedRectilinearDirections
  have hclD' : IsClosed D' := isClosed_rotatedRectilinearDirections
  have hneD' : D'.Nonempty := nonempty_rotatedRectilinearDirections
  have hαD' : directionDensity D' < Real.pi := by
    rw [directionDensity_rotatedRectilinearDirections]; linarith [Real.pi_pos]
  have hv0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have hvtop : volume unitSquare ≠ ∞ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  refine ⟨Real.exp (-12) / 6, by positivity, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (iidUniformMeasure unitSquare n) :=
    isProbabilityMeasure_iidUniformMeasure hv0 hvtop n
  have hint_V : Integrable
      (fun ω : Fin n → Plane ↦
        ((polygonalVertices (dConvexHull D' (Set.range ω))).ncard : ℝ))
      (iidUniformMeasure unitSquare n) := by
    refine Integrable.of_bound
      (measurable_polygonalVertices_dConvexHull_ncard hD' hclD' hneD' hαD' n).aestronglyMeasurable
      (5 * (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h37 := (lemma_on_boundary hD' hclD' (Set.finite_range ω)).2.2
    have hle_n : (Set.range ω ∩ frontier (dConvexHull D' (Set.range ω))).ncard ≤ n :=
      (Set.ncard_le_ncard inter_subset_left (Set.finite_range ω)).trans (ncard_range_fin_le ω)
    have hnat : (polygonalVertices (dConvexHull D' (Set.range ω))).ncard ≤ 5 * n :=
      h37.trans (Nat.mul_le_mul_left 5 hle_n)
    exact_mod_cast hnat
  by_cases hn12 : n < 12
  · -- Small `1 ≤ n < 12`: a.s. the highest point is a vertex, so `E[|V|] ≥ 1 ≥ (exp(-12)/6) √n`
    have hge1 : (1 : ℝ) ≤ expectedDConvexHullVertices D' unitSquare n := by
      rw [expectedDConvexHullVertices_eq]
      have h1_eq : (1 : ℝ) = ∫ _ : Fin n → Plane, (1 : ℝ) ∂(iidUniformMeasure unitSquare n) := by
        rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      rw [h1_eq]
      refine integral_mono_ae (integrable_const (1 : ℝ)) hint_V ?_
      filter_upwards [ae_distinct_y_iidUniformMeasure n] with ω hdist
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ω i 1) hne_fin
      have hvtx : ω i₀ ∈ polygonalVertices (dConvexHull D' (Set.range ω)) := by
        refine mem_polygonalVertices_of_empty_closed_topCone (Set.finite_range ω) ⟨i₀, rfl⟩ ?_
        rintro _ ⟨j, rfl⟩ hne_pts
        have hij : j ≠ i₀ := fun h ↦ hne_pts (congrArg ω h)
        have hle := hi₀_max j (Finset.mem_univ j)
        have hne_y := hdist j i₀ hij
        have hlt : ω j 1 < ω i₀ 1 := lt_of_le_of_ne hle hne_y
        linarith [abs_nonneg (ω j 0 - ω i₀ 0)]
      have hfin_V : (polygonalVertices (dConvexHull D' (Set.range ω))).Finite :=
        (lemma_on_boundary hD' hclD' (Set.finite_range ω)).2.1
      have hpos_card : 1 ≤ (polygonalVertices (dConvexHull D' (Set.range ω))).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos hfin_V).mpr ⟨ω i₀, hvtx⟩)
      exact_mod_cast hpos_card
    have hsmall : Real.exp (-12) / 6 * Real.sqrt (n : ℝ) ≤ 1 := by
      have hexp_le : Real.exp (-12) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hsq_le : Real.sqrt (n : ℝ) ≤ 4 := by
        have h1 : (n : ℝ) ≤ 16 := by exact_mod_cast (by omega : n ≤ 16)
        have h2 : Real.sqrt (n : ℝ) ^ 2 ≤ 4 ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hexp_nn : 0 ≤ Real.exp (-12) := Real.exp_nonneg _
      nlinarith
    exact hsmall.trans hge1
  -- Main case: `n ≥ 12`, set `m = Nat.sqrt n ≥ 3`
  have hn_ge12 : 12 ≤ n := not_lt.mp hn12
  let m : ℕ := Nat.sqrt n
  have hm3 : 3 ≤ m := by
    dsimp only [m]
    exact Nat.le_sqrt.mpr (by omega)
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_sq_le : m ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt_succ : n < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hn_le_2m2 : n ≤ 2 * m ^ 2 := by
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 + 1 := by nlinarith
    omega
  -- Top row of `m` open squares `S j = (j/m, (j+1)/m) × (1 - 1/m, 1)`
  let S : ℕ → Set Plane := fun j ↦
    openPlaneBox ((j : ℝ) / (m : ℝ)) (((j : ℝ) + 1) / (m : ℝ)) (1 - 1 / (m : ℝ)) 1
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j ↦ measurableSet_openPlaneBox _ _ _ _
  have hS_sub : ∀ j < m, S j ⊆ unitSquare := fun j hj p ⟨h0, h1⟩ ↦ by
    rw [mem_unitSquare_iff]
    have hj1 : ((j : ℝ) + 1) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmR]; exact_mod_cast hj
    have h1m : (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hmR]; exact_mod_cast hm_pos
    exact ⟨⟨le_trans (by positivity) h0.1.le, h0.2.le.trans hj1⟩,
      ⟨h1m.trans h1.1.le, h1.2.le⟩⟩
  have hS_area : ∀ j, volume.real (S j) = 1 / (m : ℝ) ^ 2 := fun j ↦ by
    dsimp only [S]
    have h1 : (j : ℝ) / (m : ℝ) ≤ ((j : ℝ) + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hmR.le
    have h2 : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
    rw [volume_real_openPlaneBox h1 h2]
    field_simp [hmR.ne']; ring
  have hS_disj : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((j₁ : ℝ) + 1) / (m : ℝ) ≤ (j₂ : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hmR.le
      linarith [hp1.1.2, hp2.1.1]
    · have hle : ((j₂ : ℝ) + 1) / (m : ℝ) ≤ (j₁ : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hmR.le
      linarith [hp2.1.2, hp1.1.1]
  -- Events `A j` for interior top-row indices `j ∈ Finset.Ico 1 (m - 1)`
  let J : Finset ℕ := Finset.Ico 1 (m - 1)
  let A : ℕ → Set (Fin n → Plane) := fun j ↦
    {ω | Set.range ω ∩ (S (j - 1) ∪ S (j + 1)) = ∅} \
    {ω | Set.range ω ∩ (S (j - 1) ∪ S j ∪ S (j + 1)) = ∅}
  have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
    have hmiss : ∀ U : Set Plane, MeasurableSet U →
        MeasurableSet {ω : Fin n → Plane | Set.range ω ∩ U = ∅} := fun U hU ↦ by
      have heq : {ω : Fin n → Plane | Set.range ω ∩ U = ∅} =
          Set.univ.pi (fun _ : Fin n ↦ Uᶜ) := by
        ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ hU.compl
    exact (hmiss _ ((hS_meas _).union (hS_meas _))).diff
      (hmiss _ (((hS_meas _).union (hS_meas _)).union (hS_meas _)))
  -- Probability lower bound `P(A j) ≥ exp(-12)` for every `j ∈ J`
  have hA_prob : ∀ j ∈ J, Real.exp (-12) ≤ (iidUniformMeasure unitSquare n).real (A j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm : j + 1 < m := by have := (Finset.mem_Ico.mp hj).2; omega
    let U2 : Set Plane := S (j - 1) ∪ S (j + 1)
    let U3 : Set Plane := S (j - 1) ∪ S j ∪ S (j + 1)
    have hU2_meas : MeasurableSet U2 := (hS_meas _).union (hS_meas _)
    have hU3_meas : MeasurableSet U3 := ((hS_meas _).union (hS_meas _)).union (hS_meas _)
    have hsub_ev : {ω : Fin n → Plane | Set.range ω ∩ U3 = ∅} ⊆
        {ω : Fin n → Plane | Set.range ω ∩ U2 = ∅} := fun ω hω ↦ by
      change Set.range ω ∩ U3 = ∅ at hω
      change Set.range ω ∩ U2 = ∅
      rw [Set.eq_empty_iff_forall_notMem] at hω ⊢
      intro x ⟨hxR, hxU2⟩
      apply hω x ⟨hxR, ?_⟩
      rcases hxU2 with hL | hR
      · exact Or.inl (Or.inl hL)
      · exact Or.inr hR
    have hmeas_U3_ev : MeasurableSet {ω : Fin n → Plane | Set.range ω ∩ U3 = ∅} := by
      have heq : {ω : Fin n → Plane | Set.range ω ∩ U3 = ∅} =
          Set.univ.pi (fun _ : Fin n ↦ U3ᶜ) := by
        ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ hU3_meas.compl
    have hU2_vol : volume.real (unitSquare ∩ U2) = 2 / (m : ℝ) ^ 2 := by
      have hsub2 : U2 ⊆ unitSquare := Set.union_subset (hS_sub _ (by omega)) (hS_sub _ hjm)
      rw [Set.inter_eq_right.mpr hsub2, measureReal_union (hS_disj (j - 1) (j + 1) (by omega))
        (hS_meas _) (ne_top_of_le_ne_top hvtop (measure_mono (hS_sub _ (by omega))))
        (ne_top_of_le_ne_top hvtop (measure_mono (hS_sub _ hjm))), hS_area, hS_area]
      ring
    have hU3_vol : volume.real (unitSquare ∩ U3) = 3 / (m : ℝ) ^ 2 := by
      have hsub12 : S (j - 1) ∪ S j ⊆ unitSquare :=
        Set.union_subset (hS_sub _ (by omega)) (hS_sub _ (by omega))
      have hsub3 : U3 ⊆ unitSquare := Set.union_subset hsub12 (hS_sub _ hjm)
      have hdisj_12_3 : Disjoint (S (j - 1) ∪ S j) (S (j + 1)) :=
        Set.disjoint_union_left.mpr ⟨hS_disj (j - 1) (j + 1) (by omega),
          hS_disj j (j + 1) (by omega)⟩
      rw [Set.inter_eq_right.mpr hsub3,
        measureReal_union hdisj_12_3 (hS_meas _)
          (ne_top_of_le_ne_top hvtop (measure_mono hsub12))
          (ne_top_of_le_ne_top hvtop (measure_mono (hS_sub _ hjm))),
        measureReal_union (hS_disj (j - 1) j (by omega)) (hS_meas _)
          (ne_top_of_le_ne_top hvtop (measure_mono (hS_sub _ (by omega))))
          (ne_top_of_le_ne_top hvtop (measure_mono (hS_sub _ (by omega)))),
        hS_area, hS_area, hS_area]
      ring
    have hdiff_eq : (iidUniformMeasure unitSquare n).real (A j) =
        (1 - 2 / (m : ℝ) ^ 2) ^ n - (1 - 3 / (m : ℝ) ^ 2) ^ n := by
      dsimp only [A]
      rw [measureReal_sdiff hsub_ev hmeas_U3_ev (measure_ne_top _ _),
        iidUniformMeasure_disjoint_range measurableSet_unitSquare hU2_meas hv0 hvtop n,
        iidUniformMeasure_disjoint_range measurableSet_unitSquare hU3_meas hv0 hvtop n,
        hU2_vol, hU3_vol, volume_real_unitSquare, div_one, div_one]
    rw [hdiff_eq]
    -- Elementary algebraic lower bound `a^n - b^n ≥ (a - b) * n * b^(n - 1)`
    let a : ℝ := 1 - 2 / (m : ℝ) ^ 2
    let b : ℝ := 1 - 3 / (m : ℝ) ^ 2
    have hm2_ge9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      nlinarith
    have h3m2_le : 3 / (m : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hb_pos : 0 < b := by dsimp only [b]; linarith
    have hb_le_a : b ≤ a := by
      dsimp only [a, b]
      have h23 : (2 : ℝ) / (m : ℝ) ^ 2 ≤ 3 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hfactor : a ^ n - b ^ n ≥ (a - b) * (n : ℝ) * b ^ (n - 1) := by
      have hgeom : (a - b) * ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) = a ^ n - b ^ n := by
        have := geom_sum₂_mul a b n
        rw [mul_comm] at this
        simpa using this
      rw [← hgeom]
      have hsum_ge : (n : ℝ) * b ^ (n - 1) ≤ ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) := by
        calc (n : ℝ) * b ^ (n - 1) = ∑ _k ∈ Finset.range n, b ^ (n - 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range n, a ^ k * b ^ (n - 1 - k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt : k < n := Finset.mem_range.mp hk
              have hpow : b ^ (n - 1) = b ^ k * b ^ (n - 1 - k) := by
                rw [← pow_add, show k + (n - 1 - k) = n - 1 by omega]
              rw [hpow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb_pos.le hb_le_a k)
                (pow_nonneg hb_pos.le _)
      have hab_nn : 0 ≤ a - b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsum_ge hab_nn]
    have hab_eq : (a - b) * (n : ℝ) ≥ 1 := by
      have : a - b = 1 / (m : ℝ) ^ 2 := by dsimp only [a, b]; ring
      rw [this, one_div_mul_eq_div, ge_iff_le, one_le_div (by positivity)]
      exact_mod_cast hm_sq_le
    have hb_ge_exp : Real.exp (-(6 / (m : ℝ) ^ 2)) ≤ b := by
      have hx_nn : 0 ≤ 3 / (m : ℝ) ^ 2 := by positivity
      have h1 : (1 : ℝ) ≤ (1 - 3 / (m : ℝ) ^ 2) * (1 + 2 * (3 / (m : ℝ) ^ 2)) := by
        nlinarith
      have h2 : 1 + 2 * (3 / (m : ℝ) ^ 2) ≤ Real.exp (6 / (m : ℝ) ^ 2) := by
        have h6 : 2 * (3 / (m : ℝ) ^ 2) = 6 / (m : ℝ) ^ 2 := by ring
        have := Real.add_one_le_exp (6 / (m : ℝ) ^ 2)
        linarith
      have h3 : (1 : ℝ) ≤ b * Real.exp (6 / (m : ℝ) ^ 2) := by
        calc (1 : ℝ) ≤ b * (1 + 2 * (3 / (m : ℝ) ^ 2)) := h1
          _ ≤ b * Real.exp (6 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hb_pos.le
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
    have hpow_ge : Real.exp (-12) ≤ b ^ (n - 1) := by
      have hb_le1 : b ≤ 1 := by
        dsimp only [b]; linarith [show (0 : ℝ) < 3 / (m : ℝ) ^ 2 by positivity]
      have h1 : b ^ (2 * m ^ 2) ≤ b ^ (n - 1) :=
        pow_le_pow_of_le_one hb_pos.le hb_le1 (by omega)
      have h2 : Real.exp (-(6 / (m : ℝ) ^ 2)) ^ (2 * m ^ 2) ≤ b ^ (2 * m ^ 2) :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hb_ge_exp _
      have h3 : Real.exp (-(6 / (m : ℝ) ^ 2)) ^ (2 * m ^ 2) = Real.exp (-12) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp [hmR.ne']
        ring
      linarith
    have hbn_nn : 0 ≤ b ^ (n - 1) := pow_nonneg hb_pos.le _
    calc Real.exp (-12) ≤ b ^ (n - 1) := hpow_ge
      _ ≤ (a - b) * (n : ℝ) * b ^ (n - 1) := by nlinarith
      _ ≤ a ^ n - b ^ n := hfactor
  -- Almost surely, every occurring `A j` contributes a distinct vertex in `S j`
  have hae_grid : ∀ᵐ ω ∂(iidUniformMeasure unitSquare n),
      (Set.range ω ⊆ unitSquare) ∧
      (∀ i j : Fin n, i ≠ j → ω i 1 ≠ ω j 1) ∧
      (∀ k : Fin (m + 1), ∀ i : Fin n, ω i 0 ≠ (k.1 : ℝ) / (m : ℝ)) ∧
      (∀ i : Fin n, ω i 1 ≠ 1 - 1 / (m : ℝ)) ∧
      (∀ i : Fin n, ω i 1 ≠ 1) := by
    have hgrid0 : ∀ᵐ ω ∂(iidUniformMeasure unitSquare n),
        ∀ k : Fin (m + 1), ∀ i : Fin n, ω i 0 ≠ (k.1 : ℝ) / (m : ℝ) :=
      ae_all_iff.mpr fun k ↦ ae_avoid_vertical_line n ((k.1 : ℝ) / (m : ℝ))
    filter_upwards [ae_range_subset_iidUniformMeasure measurableSet_unitSquare hv0 hvtop n,
      ae_distinct_y_iidUniformMeasure n, hgrid0,
      ae_avoid_horizontal_line n (1 - 1 / (m : ℝ)),
      ae_avoid_horizontal_line n 1] with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hpt_bound : ∀ᵐ ω ∂(iidUniformMeasure unitSquare n),
      ∑ j ∈ J, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω ≤
        ((polygonalVertices (dConvexHull D' (Set.range ω))).ncard : ℝ) := by
    classical
    filter_upwards [hae_grid] with ω ⟨hsubU, hdist, hgrid0, hgrid1, hgridTop⟩
    let hitJ : Finset ℕ := J.filter (fun j ↦ ω ∈ A j)
    have hsum_eq : ∑ j ∈ J, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω = (hitJ.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [Set.indicator_of_mem h]; simp
      · rw [Set.indicator_of_notMem h]
    rw [hsum_eq]
    have hfin_V : (polygonalVertices (dConvexHull D' (Set.range ω))).Finite :=
      (lemma_on_boundary hD' hclD' (Set.finite_range ω)).2.1
    -- For each `j ∈ hitJ`, choose a vertex `v_j ∈ polygonalVertices (...) ∩ S j`
    have hex_vtx : ∀ j ∈ hitJ,
        ∃ v ∈ polygonalVertices (dConvexHull D' (Set.range ω)), v ∈ S j := by
      intro j hj
      have hjJ := (Finset.mem_filter.mp hj).1
      have hωA := (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjJ).1
      have hjm : j + 1 < m := by have := (Finset.mem_Ico.mp hjJ).2; omega
      have hne_Sj : (Set.range ω ∩ S j).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hωA.2
        change Set.range ω ∩ (S (j - 1) ∪ S j ∪ S (j + 1)) = ∅
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨hxR, (hL | hM) | hR⟩
        · exact Set.eq_empty_iff_forall_notMem.mp hωA.1 x ⟨hxR, Or.inl hL⟩
        · exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxR, hM⟩
        · exact Set.eq_empty_iff_forall_notMem.mp hωA.1 x ⟨hxR, Or.inr hR⟩
      let idxJ : Finset (Fin n) := Finset.univ.filter (fun i ↦ ω i ∈ S j)
      have hidxJ_ne : idxJ.Nonempty := by
        obtain ⟨_, ⟨i, rfl⟩, hiS⟩ := hne_Sj
        exact ⟨i, by simp [idxJ, hiS]⟩
      obtain ⟨i₀, hi₀_mem, hi₀_max⟩ := Finset.exists_max_image idxJ (fun i ↦ ω i 1) hidxJ_ne
      have hi₀_S : ω i₀ ∈ S j := (Finset.mem_filter.mp hi₀_mem).2
      refine ⟨ω i₀, ?_, hi₀_S⟩
      refine mem_polygonalVertices_of_empty_closed_topCone (Set.finite_range ω) ⟨i₀, rfl⟩ ?_
      rintro _ ⟨i, rfl⟩ hne_pts
      have hii₀ : i ≠ i₀ := fun h ↦ hne_pts (congrArg ω h)
      rcases lt_or_gt_of_ne (hdist i i₀ hii₀) with hlt | hgt
      · linarith [abs_nonneg (ω i 0 - ω i₀ 0)]
      · -- `ω i 1 > ω i₀ 1 > 1 - 1/m` and `ω i ∈ unitSquare`, so `ω i` misses `S (j±1)` and `S j`
        have hiU := mem_unitSquare_iff.mp (hsubU ⟨i, rfl⟩)
        have hi_y_hi : ω i 1 < 1 := lt_of_le_of_ne hiU.2.2 (hgridTop i)
        have hi_y_lo : 1 - 1 / (m : ℝ) < ω i 1 := hi₀_S.2.1.trans hgt
        have hnot_j : ω i ∉ S j := fun hmem ↦ by
          have hle := hi₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          linarith
        have hnot_jm1 : ω i ∉ S (j - 1) := fun hmem ↦
          Set.eq_empty_iff_forall_notMem.mp hωA.1 (ω i) ⟨⟨i, rfl⟩, Or.inl hmem⟩
        have hnot_jp1 : ω i ∉ S (j + 1) := fun hmem ↦
          Set.eq_empty_iff_forall_notMem.mp hωA.1 (ω i) ⟨⟨i, rfl⟩, Or.inr hmem⟩
        have hx_ne : ∀ k : ℕ, k ≤ m → ω i 0 ≠ (k : ℝ) / (m : ℝ) := fun k hk ↦
          hgrid0 ⟨k, by omega⟩ i
        have hside : ω i 0 < ((j - 1 : ℕ) : ℝ) / (m : ℝ) ∨
            ((j + 2 : ℕ) : ℝ) / (m : ℝ) < ω i 0 := by
          by_contra hmid
          push Not at hmid
          have h1 := lt_of_le_of_ne hmid.1 (Ne.symm (hx_ne (j - 1) (by omega)))
          have h2 := lt_of_le_of_ne hmid.2 (hx_ne (j + 2) (by omega))
          have hjm1_cast : (((j - 1 : ℕ) : ℝ) + 1) / (m : ℝ) = (j : ℝ) / (m : ℝ) := by
            rw [Nat.cast_sub hj1]; simp
          have hjp1_cast : (((j + 1 : ℕ) : ℝ) + 1) / (m : ℝ) = ((j + 2 : ℕ) : ℝ) / (m : ℝ) := by
            push_cast; ring
          rcases lt_or_gt_of_ne (hx_ne j (by omega)) with hltj | hgtj
          · exact hnot_jm1 ⟨⟨h1, by rwa [hjm1_cast]⟩, ⟨hi_y_lo, hi_y_hi⟩⟩
          · rcases lt_or_gt_of_ne (hx_ne (j + 1) (by omega)) with hltj1 | hgtj1
            · exact hnot_j ⟨⟨hgtj, by push_cast at hltj1; exact hltj1⟩, ⟨hi_y_lo, hi_y_hi⟩⟩
            · exact hnot_jp1 ⟨⟨hgtj1, by rwa [hjp1_cast]⟩, ⟨hi_y_lo, hi_y_hi⟩⟩
        have hdy : ω i 1 - ω i₀ 1 < 1 / (m : ℝ) := by linarith [hi₀_S.2.1]
        have hdx : 1 / (m : ℝ) < |ω i 0 - ω i₀ 0| := by
          rcases hside with hL | hR
          · have hsub : ((j - 1 : ℕ) : ℝ) / (m : ℝ) = (j : ℝ) / (m : ℝ) - 1 / (m : ℝ) := by
              rw [Nat.cast_sub hj1]; push_cast; ring
            rw [hsub] at hL
            have hneg : ω i 0 - ω i₀ 0 < -(1 / (m : ℝ)) := by linarith [hi₀_S.1.1]
            linarith [neg_le_abs (ω i 0 - ω i₀ 0)]
          · have hadd : ((j + 2 : ℕ) : ℝ) / (m : ℝ) =
                (((j : ℝ) + 1) / (m : ℝ)) + 1 / (m : ℝ) := by
              push_cast; ring
            rw [hadd] at hR
            have hpos : 1 / (m : ℝ) < ω i 0 - ω i₀ 0 := by linarith [hi₀_S.1.2]
            exact lt_of_lt_of_le hpos (le_abs_self _)
        linarith
    choose f hfV hfS using fun j : {j // j ∈ hitJ} ↦ hex_vtx j.1 j.2
    have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hne_val : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
      exact Set.disjoint_left.mp (hS_disj a.1 b.1 hne_val) (hfS a) (hab ▸ hfS b)
    have hcard_le : hitJ.card ≤ (polygonalVertices (dConvexHull D' (Set.range ω))).ncard := by
      have himg : (Finset.univ.image f : Finset Plane).card = hitJ.card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
      rw [← himg, Set.ncard_eq_toFinset_card _ hfin_V]
      refine Finset.card_le_card fun v hv ↦ ?_
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact hfin_V.mem_toFinset.mpr (hfV a)
    exact_mod_cast hcard_le
  -- Integrate the pointwise lower bound
  have hint_ind : ∀ j ∈ J, Integrable
      (fun ω : Fin n → Plane ↦ Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitSquare n) := fun j _ ↦
    Integrable.indicator (integrable_const (1 : ℝ)) (hA_meas j)
  have hint_sum : Integrable
      (fun ω : Fin n → Plane ↦ ∑ j ∈ J, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitSquare n) :=
    integrable_finsetSum J hint_ind
  have hexp_ge : (J.card : ℝ) * Real.exp (-12) ≤ expectedDConvexHullVertices D' unitSquare n := by
    rw [expectedDConvexHullVertices_eq]
    have h1 := integral_mono_ae hint_sum hint_V hpt_bound
    rw [integral_finsetSum J hint_ind] at h1
    have hsum_ge : (J.card : ℝ) * Real.exp (-12) ≤
        ∑ j ∈ J, ∫ ω, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω
          ∂(iidUniformMeasure unitSquare n) := by
      calc (J.card : ℝ) * Real.exp (-12) = ∑ _j ∈ J, Real.exp (-12) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, (iidUniformMeasure unitSquare n).real (A j) :=
            Finset.sum_le_sum fun j hj ↦ hA_prob j hj
        _ = ∑ j ∈ J, ∫ ω, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω
              ∂(iidUniformMeasure unitSquare n) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_indicator_const (1 : ℝ) (hA_meas j), smul_eq_mul, mul_one]
    exact hsum_ge.trans h1
  have hJ_card : (Real.sqrt (n : ℝ)) / 6 ≤ (J.card : ℝ) := by
    have hcard_eq : J.card = m - 2 := by dsimp only [J]; simp; omega
    rw [hcard_eq]
    have hm_ge : (m : ℝ) - 2 ≥ (m : ℝ) / 3 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      linarith
    have hm_sub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hsq_le : Real.sqrt (n : ℝ) ≤ 2 * (m : ℝ) := by
      have h1 : (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
        have : n ≤ 4 * m ^ 2 := by omega
        have : (n : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast this
        linarith
      have h2 : Real.sqrt (n : ℝ) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact h1
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    rw [hm_sub]
    linarith
  calc Real.exp (-12) / 6 * Real.sqrt (n : ℝ)
      = (Real.sqrt (n : ℝ) / 6) * Real.exp (-12) := by ring
    _ ≤ (J.card : ℝ) * Real.exp (-12) :=
        mul_le_mul_of_nonneg_right hJ_card (Real.exp_nonneg _)
    _ ≤ expectedDConvexHullVertices D' unitSquare n := hexp_ge

end Papers.arxiv_1111_5340
