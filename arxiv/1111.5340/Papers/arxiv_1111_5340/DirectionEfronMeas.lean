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

public import Papers.arxiv_1111_5340.DirectionBoundary
public import Papers.arxiv_1111_5340.Efron

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Graph and Measurability Preliminaries for Generalized Efron (Section 3.2)

This module establishes closedness of the `D`-convex hull graph, Borel measurability and
integrability of the random `D`-convex hull area, candidate line families (`CandLineIdx`), and
local boundary-diameter characterizations supporting **Lemma 3.8** in `DirectionEfron.lean`.

## Main results

* `isClosed_graph_dConvexHull`: closedness of `{(η, x) | x ∈ dConvexHull D (Set.range η)}`.
* `measurable_volume_dConvexHull`, `integrable_volume_real_dConvexHull`.
* `volume_dConvexHull_pair_eq_zero`: measure zero for a single antipodal pair `{v₀, -v₀}`.
* `CandLineIdx`, `candLine`, `candLineDom`, `frontier_ball_eq_diameter_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1111_5340

/-! ### Closed graph and measurability of `dConvexHull` volume and boundary count -/

/-- Rational grid embedding `ℚ × ℚ → ℝ²`. -/
def ratPt (q : ℚ × ℚ) : Plane :=
  WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]

/-- Every open ball in `ℝ²` contains a rational point `ratPt q`. -/
theorem exists_ratPt_mem_ball (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ q : ℚ × ℚ, ratPt q ∈ Metric.ball x r := by
  obtain ⟨q0, hq0a, hq0b⟩ := exists_rat_btwn (show x 0 - r / 2 < x 0 + r / 2 by linarith)
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show x 1 - r / 2 < x 1 + r / 2 by linarith)
  refine ⟨(q0, q1), ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖ratPt (q0, q1) - x‖ ^ 2 < r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : |((q0 : ℝ) - x 0)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h1 : |((q1 : ℝ) - x 1)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h0sq : ((q0 : ℝ) - x 0) ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((q0 : ℝ) - x 0)]) h0
    have h1sq : ((q1 : ℝ) - x 1) ^ 2 < (r / 2) ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg ((q1 : ℝ) - x 1)]) h1
    change ‖((q0 : ℝ) - x 0)‖ ^ 2 + ‖((q1 : ℝ) - x 1)‖ ^ 2 < r ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith
  nlinarith [norm_nonneg (ratPt (q0, q1) - x)]

/-- For a closed nonempty direction set `D` with `directionDensity D < π`, the graph
`{(η, x) | x ∈ dConvexHull D (Set.range η)}` is closed in `(Fin k → Plane) × Plane`. -/
theorem isClosed_graph_dConvexHull {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D < Real.pi) (k : ℕ) :
    IsClosed {p : (Fin k → Plane) × Plane | p.2 ∈ dConvexHull D (Set.range p.1)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨η, x⟩ hx_out
  simp only [mem_compl_iff, mem_ofPred_eq, mem_dConvexHull_iff, Set.nonempty_iff_ne_empty] at hx_out
  push Not at hx_out
  obtain ⟨I, hI, hxI, hemp⟩ := hx_out
  rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
  rcases hxI with ⟨w, hwQ, hwx⟩
  have hopenQ : IsOpen Q := isOpen_of_mem_directionQuadrants hD hα hQ
  -- Shift by `q₀ = (1 / 2) • w ∈ Q`: then `w - q₀ ∈ Q` and `closure ((· + q₀) '' Q) ⊆ Q`.
  let q₀ : Plane := (1 / 2 : ℝ) • w
  have hw_sub : w - q₀ ∈ Q ∧ closure ((fun y ↦ y + q₀) '' Q) ⊆ Q := by
    have hw_half : w - q₀ = (1 / 2 : ℝ) • w := by dsimp only [q₀]; module
    rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
    · have hpos : 0 < det2 v w := mem_leftHalfPlane_iff.mp hwQ
      refine ⟨by rw [hw_half, mem_leftHalfPlane_iff, det2_smul_right']; positivity, ?_⟩
      have hsub : (fun y ↦ y + q₀) '' leftHalfPlane v ⊆ {z : Plane | det2 v q₀ ≤ det2 v z} := by
        rintro _ ⟨y, hy, rfl⟩
        change det2 v q₀ ≤ det2 v (y + q₀)
        rw [det2_add_right]; linarith [mem_leftHalfPlane_iff.mp hy]
      have hcl :=
        (isClosed_le continuous_const (continuous_det2_right v)).closure_subset_iff.mpr hsub
      refine hcl.trans fun z hz ↦ ?_
      change det2 v q₀ ≤ det2 v z at hz
      rw [mem_leftHalfPlane_iff]; dsimp only [q₀] at hz; rw [det2_smul_right'] at hz; linarith
    · have hneg : det2 v w < 0 := mem_rightHalfPlane_iff.mp hwQ
      refine ⟨by rw [hw_half, mem_rightHalfPlane_iff, det2_smul_right']; linarith, ?_⟩
      have hsub : (fun y ↦ y + q₀) '' rightHalfPlane v ⊆ {z : Plane | det2 v z ≤ det2 v q₀} := by
        rintro _ ⟨y, hy, rfl⟩
        change det2 v (y + q₀) ≤ det2 v q₀
        rw [det2_add_right]; linarith [mem_rightHalfPlane_iff.mp hy]
      have hcl :=
        (isClosed_le (continuous_det2_right v) continuous_const).closure_subset_iff.mpr hsub
      refine hcl.trans fun z hz ↦ ?_
      change det2 v z ≤ det2 v q₀ at hz
      rw [mem_rightHalfPlane_iff]; dsimp only [q₀] at hz; rw [det2_smul_right'] at hz; linarith
    · have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
      have hv₂_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
      have hdet : 0 < det2 v₁ v₂ := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
          ((ccwAngle_le_directionDensity hp).trans_lt hα)
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet] at hwQ ⊢
      have h1 : det2 v₁ w < 0 := mem_rightHalfPlane_iff.mp hwQ.1
      have h2 : det2 v₂ w < 0 := mem_rightHalfPlane_iff.mp hwQ.2
      refine ⟨⟨by rw [hw_half, mem_rightHalfPlane_iff, det2_smul_right']; linarith,
          by rw [hw_half, mem_rightHalfPlane_iff, det2_smul_right']; linarith⟩, ?_⟩
      let K : Set Plane := {z | det2 v₁ z ≤ det2 v₁ q₀} ∩ {z | det2 v₂ z ≤ det2 v₂ q₀}
      have hK_cl : IsClosed K :=
        (isClosed_le (continuous_det2_right v₁) continuous_const).inter
          (isClosed_le (continuous_det2_right v₂) continuous_const)
      have hsub : (fun y ↦ y + q₀) '' (rightHalfPlane v₁ ∩ rightHalfPlane v₂) ⊆ K := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · change det2 v₁ (y + q₀) ≤ det2 v₁ q₀
          rw [det2_add_right]
          linarith [mem_rightHalfPlane_iff.mp hy.1]
        · change det2 v₂ (y + q₀) ≤ det2 v₂ q₀
          rw [det2_add_right]
          linarith [mem_rightHalfPlane_iff.mp hy.2]
      refine (hK_cl.closure_subset_iff.mpr hsub).trans fun z hz ↦ ?_
      have hz1 : det2 v₁ z ≤ det2 v₁ q₀ := hz.1
      have hz2 : det2 v₂ z ≤ det2 v₂ q₀ := hz.2
      dsimp only [q₀] at hz1 hz2; rw [det2_smul_right'] at hz1 hz2
      exact ⟨mem_rightHalfPlane_iff.mpr (by linarith), mem_rightHalfPlane_iff.mpr (by linarith)⟩
    · have hv₁_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
      have hv₂_n := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
      have hdet : 0 < det2 v₁ v₂ := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
          ((ccwAngle_le_directionDensity hp).trans_lt hα)
      rw [leftQuadrant_eq_inter_leftHalfPlane hdet] at hwQ ⊢
      have h1 : 0 < det2 v₁ w := mem_leftHalfPlane_iff.mp hwQ.1
      have h2 : 0 < det2 v₂ w := mem_leftHalfPlane_iff.mp hwQ.2
      refine ⟨⟨by rw [hw_half, mem_leftHalfPlane_iff, det2_smul_right']; linarith,
          by rw [hw_half, mem_leftHalfPlane_iff, det2_smul_right']; linarith⟩, ?_⟩
      let K : Set Plane := {z | det2 v₁ q₀ ≤ det2 v₁ z} ∩ {z | det2 v₂ q₀ ≤ det2 v₂ z}
      have hK_cl : IsClosed K :=
        (isClosed_le continuous_const (continuous_det2_right v₁)).inter
          (isClosed_le continuous_const (continuous_det2_right v₂))
      have hsub : (fun y ↦ y + q₀) '' (leftHalfPlane v₁ ∩ leftHalfPlane v₂) ⊆ K := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨?_, ?_⟩
        · change det2 v₁ q₀ ≤ det2 v₁ (y + q₀)
          rw [det2_add_right]
          linarith [mem_leftHalfPlane_iff.mp hy.1]
        · change det2 v₂ q₀ ≤ det2 v₂ (y + q₀)
          rw [det2_add_right]
          linarith [mem_leftHalfPlane_iff.mp hy.2]
      refine (hK_cl.closure_subset_iff.mpr hsub).trans fun z hz ↦ ?_
      have hz1 : det2 v₁ q₀ ≤ det2 v₁ z := hz.1
      have hz2 : det2 v₂ q₀ ≤ det2 v₂ z := hz.2
      dsimp only [q₀] at hz1 hz2; rw [det2_smul_right'] at hz1 hz2
      exact ⟨mem_leftHalfPlane_iff.mpr (by linarith), mem_leftHalfPlane_iff.mpr (by linarith)⟩
  let I' : Set Plane := (fun y ↦ y + (p + q₀)) '' Q
  have hI'_open : IsOpen I' := by
    have heq : I' = (fun y ↦ y - (p + q₀)) ⁻¹' Q := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hz; exact ⟨z - (p + q₀), hz, sub_add_cancel z (p + q₀)⟩
    rw [heq]; exact hopenQ.preimage (continuous_id.sub continuous_const)
  have hxI' : x ∈ I' := ⟨w - q₀, hw_sub.1, by rw [← hwx]; abel⟩
  have hcl_sub : closure I' ⊆ (fun y ↦ y + p) '' Q := by
    have hshift : I' = (fun y ↦ y + p) '' ((fun y ↦ y + q₀) '' Q) := by
      ext z; simp only [I', mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y + q₀, ⟨y, hy, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by abel⟩
    rw [hshift]
    have hhomeo : IsHomeomorph (fun y : Plane ↦ y + p) :=
      (Homeomorph.addRight p).isHomeomorph
    rw [hhomeo.isClosedMap.closure_image_eq_of_continuous hhomeo.continuous]
    exact Set.image_mono hw_sub.2
  let U : Set ((Fin k → Plane) × Plane) :=
    (⋂ j : Fin k, {η' : Fin k → Plane | η' j ∈ (closure I')ᶜ}) ×ˢ I'
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun j ↦ isClosed_closure.isOpen_compl.preimage
      (continuous_apply j)).prod hI'_open
  have hηx_U : (η, x) ∈ U := by
    refine ⟨mem_iInter.mpr fun j hcl ↦ ?_, hxI'⟩
    exact Set.eq_empty_iff_forall_notMem.mp hemp (η j) ⟨hcl_sub hcl, ⟨j, rfl⟩⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hηx_U) ?_
  rintro ⟨η', x'⟩ ⟨hη', hx'⟩ hx'C
  have hI'_tr : I' ∈ directionTranslates D :=
    mem_directionTranslates_iff'.mpr ⟨Q, hQ, p + q₀, rfl⟩
  obtain ⟨y, hyI', j, rfl⟩ := mem_dConvexHull_iff.mp hx'C I' hI'_tr hx'
  exact mem_iInter.mp hη' j (subset_closure hyI')

/-- Measurability of `ω ↦ volume (dConvexHull D (Set.range ω))` when `directionDensity D < π`. -/
theorem measurable_volume_dConvexHull {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D < Real.pi) (k : ℕ) :
    Measurable (fun ω : Fin k → Plane ↦ volume (dConvexHull D (Set.range ω))) :=
  measurable_volume_of_measurable_graph (isClosed_graph_dConvexHull hD hα k).measurableSet

/-- Integrability of `ω ↦ volume.real (dConvexHull D (Set.range ω))` on a bounded convex set `C`. -/
theorem integrable_volume_real_dConvexHull {D C : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hDne : D.Nonempty) (hα : directionDensity D < Real.pi)
    (hconv : Convex ℝ C) (hmeas : MeasurableSet C)
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (k : ℕ) :
    Integrable (fun ω : Fin k → Plane ↦ volume.real (dConvexHull D (Set.range ω)))
      (iidUniformMeasure C k) := by
  have : IsProbabilityMeasure (iidUniformMeasure C k) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop k
  refine Integrable.of_bound
    (ENNReal.measurable_toReal.comp (measurable_volume_dConvexHull hD hα k)).aestronglyMeasurable
    (volume.real C) ?_
  filter_upwards [ae_range_subset_iidUniformMeasure hmeas h0 htop k] with ω hω
  rw [Real.norm_of_nonneg measureReal_nonneg]
  have hsub : dConvexHull D (Set.range ω) ⊆ C := by
    have hDsub : D ⊆ allDirections := fun v hv ↦
      mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hv)
    have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hDne hDsub
      (Set.range ω)
    rw [dConvexHull_allDirections_eq_closure_convexHull,
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range ω)).isClosed.closure_eq] at h1
    exact h1.trans (convexHull_min hω hconv)
  exact measureReal_mono hsub htop

/-- For `D = {v₀, -v₀}` (`‖v₀‖ = 1`), `dConvexHull D S` is contained in the union of lines through
`S` in direction `v₀`, and hence has Lebesgue measure zero for finite `S`. -/
theorem volume_dConvexHull_pair_eq_zero {v₀ : Plane} (hv₀ : ‖v₀‖ = 1) {S : Set Plane}
    (hS : S.Finite) :
    volume (dConvexHull ({v₀, -v₀} : Set Plane) S) = 0 := by
  have hpair : IsDPair ({v₀, -v₀} : Set Plane) v₀ (-v₀) := by
    refine isDPair_iff.mpr ⟨Or.inl rfl, Or.inr rfl, ?_, fun w hw hlt ↦ ?_⟩
    · intro h
      have h2 : (2 : ℝ) • v₀ = 0 := by
        calc (2 : ℝ) • v₀ = v₀ + v₀ := two_smul ℝ v₀
          _ = v₀ + (-v₀) := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel v₀
      have h0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, norm_zero] at hv₀; norm_num at hv₀
    · rw [ccwAngle_neg_self hv₀] at hlt
      rcases hw with rfl | rfl
      · rw [ccwAngle_self_of_norm_eq_one hv₀] at hlt; linarith [Real.pi_pos]
      · rw [ccwAngle_neg_self hv₀] at hlt; exact lt_irrefl _ hlt
  have hsub : dConvexHull ({v₀, -v₀} : Set Plane) S ⊆ ⋃ s ∈ S, lineOf (v₀, det2 v₀ s) := by
    intro x hx
    have hI : (fun y ↦ y + (x - v₀)) '' rightQuadrant v₀ (-v₀) ∈
        directionTranslates ({v₀, -v₀} : Set Plane) :=
      mem_directionTranslates_iff'.mpr ⟨rightQuadrant v₀ (-v₀),
        mem_directionQuadrants_iff.mpr (Or.inr ⟨v₀, -v₀, hpair, Or.inl rfl⟩), x - v₀, rfl⟩
    have hxI : x ∈ (fun y ↦ y + (x - v₀)) '' rightQuadrant v₀ (-v₀) := by
      refine ⟨v₀, ?_, add_sub_cancel _ _⟩
      rw [rightQuadrant_eq, neg_neg, mem_pspan_iff]
      exact ⟨1 / 2, by positivity, 1 / 2, by positivity, by module⟩
    obtain ⟨s, ⟨w, hw, hws⟩, hsS⟩ := mem_dConvexHull_iff.mp hx _ hI hxI
    rw [rightQuadrant_eq, neg_neg, mem_pspan_iff] at hw
    obtain ⟨a, _, b, _, rfl⟩ := hw
    have hs_eq : s = x + (a + b - 1) • v₀ := by
      have hws' : a • v₀ + b • v₀ + (x - v₀) = s := hws
      rw [← hws']; module
    refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hsS, ?_⟩⟩
    rw [mem_lineOf_iff, hs_eq, det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero]
  exact measure_mono_null hsub
    ((measure_biUnion_null_iff hS.countable).mpr fun _ _ ↦ volume_lineOf_eq_zero hv₀)

/-- For closed `D` with `directionDensity D < π`, the boundary count
`ω ↦ ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)` is measurable. -/
theorem measurable_dConvexHull_boundary_ncard {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D < Real.pi) (n : ℕ) :
    Measurable (fun ω : Fin n → Plane ↦
      ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)) := by
  have hcl_graph := isClosed_graph_dConvexHull hD hα n
  have hmem_fr : ∀ i : Fin n,
      MeasurableSet {ω : Fin n → Plane | ω i ∈ frontier (dConvexHull D (Set.range ω))} := by
    intro i
    have heq : {ω : Fin n → Plane | ω i ∈ frontier (dConvexHull D (Set.range ω))} =
        ⋂ m : ℕ, ⋃ q : ℚ × ℚ,
          {ω : Fin n → Plane | ‖ratPt q - ω i‖ < 1 / ((m : ℝ) + 1)} ∩
          {ω : Fin n → Plane | ratPt q ∉ dConvexHull D (Set.range ω)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
      have hclC : IsClosed (dConvexHull D (Set.range ω)) := isClosed_dConvexHull hD hα _
      have hiC : ω i ∈ dConvexHull D (Set.range ω) := subset_dConvexHull D _ ⟨i, rfl⟩
      constructor
      · intro hfr m
        have hnot_ball : ¬ Metric.ball (ω i) (1 / ((m : ℝ) + 1)) ⊆ dConvexHull D (Set.range ω) :=
          fun hsub ↦ hfr.2 (mem_interior.mpr ⟨Metric.ball (ω i) (1 / ((m : ℝ) + 1)), hsub,
            Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩)
        rw [Set.not_subset] at hnot_ball
        obtain ⟨y, hy_ball, hy_notC⟩ := hnot_ball
        have hopen : IsOpen (Metric.ball (ω i) (1 / ((m : ℝ) + 1)) ∩
            (dConvexHull D (Set.range ω))ᶜ) :=
          Metric.isOpen_ball.inter hclC.isOpen_compl
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hy_ball, hy_notC⟩)
        obtain ⟨q, hq_ball⟩ := exists_ratPt_mem_ball y hδ_pos
        have hq_mem := hδ_ball hq_ball
        exact ⟨q, by simpa [Metric.mem_ball, dist_eq_norm] using hq_mem.1, hq_mem.2⟩
      · intro hall
        refine ⟨subset_closure hiC, fun hint ↦ ?_⟩
        obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
        obtain ⟨q, hq_dist, hq_notC⟩ := hall m
        have hlt : 1 / ((m : ℝ) + 1) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < δ * m := by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hm
          nlinarith
        exact hq_notC (hδ_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact hq_dist.trans hlt))
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun q ↦ ?_
    refine (isOpen_lt ((continuous_const.sub (continuous_apply i)).norm)
      continuous_const).measurableSet.inter ?_
    exact (hcl_graph.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).measurableSet
  -- Express `ncard` as a finite sum of measurable indicator functions over `Fin n`
  have hsum_eq : (fun ω : Fin n → Plane ↦
      ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)) =
      fun ω ↦ ∑ i : Fin n,
        Set.indicator ({ω' : Fin n → Plane |
            ω' i ∈ frontier (dConvexHull D (Set.range ω')) ∧
            ∀ j : Fin n, j < i → ω' j ≠ ω' i}) (fun _ ↦ (1 : ℝ)) ω := by
    funext ω
    classical
    let S' : Finset Plane :=
      ((Set.finite_range ω).subset
        (inter_subset_left (t := frontier (dConvexHull D (Set.range ω))))).toFinset
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦
      ω i ∈ frontier (dConvexHull D (Set.range ω)) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i
    have hbij : I.image ω = S' := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S', I,
        Set.Finite.mem_toFinset, mem_inter_iff, mem_range]
      constructor
      · rintro ⟨i, ⟨hfr, _⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hfr⟩
      · rintro ⟨⟨i₀, rfl⟩, hfr⟩
        let pre : Finset (Fin n) := Finset.univ.filter fun j ↦ ω j = ω i₀
        have hpre_ne : pre.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let i : Fin n := pre.min' hpre_ne
        have hi_eq : ω i = ω i₀ := (Finset.mem_filter.mp (Finset.min'_mem pre hpre_ne)).2
        refine ⟨i, ⟨hi_eq.symm ▸ hfr, fun j hj hjeq ↦ ?_⟩, hi_eq⟩
        have hj_pre : j ∈ pre := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq.trans hi_eq⟩
        exact not_le.mpr hj (Finset.min'_le pre j hj_pre)
    have hinj : Set.InjOn ω (I : Set (Fin n)) := by
      intro i hi j hj heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((Finset.mem_filter.mp hj).2.2 i hlt heq)
      · rfl
      · exact False.elim ((Finset.mem_filter.mp hi).2.2 j hgt heq.symm)
    have hcard : (Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard = I.card := by
      rw [Set.ncard_eq_toFinset_card _ ((Set.finite_range ω).subset inter_subset_left)]
      change S'.card = I.card
      rw [← hbij, Finset.card_image_of_injOn hinj]
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [Nat.cast_one, Set.indicator_of_mem (show ω ∈ {ω' : Fin n → Plane |
        ω' i ∈ frontier (dConvexHull D (Set.range ω')) ∧
          ∀ j : Fin n, j < i → ω' j ≠ ω' i} from h)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' : Fin n → Plane |
        ω' i ∈ frontier (dConvexHull D (Set.range ω')) ∧
          ∀ j : Fin n, j < i → ω' j ≠ ω' i} from h)]
  rw [hsum_eq]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
  have hset : {ω' : Fin n → Plane | ω' i ∈ frontier (dConvexHull D (Set.range ω')) ∧
      ∀ j : Fin n, j < i → ω' j ≠ ω' i} =
      {ω' | ω' i ∈ frontier (dConvexHull D (Set.range ω'))} ∩
      ⋂ j : Fin n, ⋂ (_ : j < i), {ω' | ω' j ≠ ω' i} := by
    ext ω'; simp
  rw [hset]
  refine (hmem_fr i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet

/-! ### Measurability of the polygonal vertex count of `dConvexHull D (Set.range ω)` -/

/-- Countable index set for all canonical hull lines of `(D, Set.range ω)`. -/
inductive CandLineIdx (D : Set Plane) (n : ℕ) where
  | axis (b : Bool) (k : Fin n)
  | pair (kind : Fin 3) (i j k : Fin n)
  | dpair (p : {p : Plane × Plane // IsDPair D p.1 p.2}) (b : Bool) (k : Fin n)

/-- Countability of `CandLineIdx D n` for any direction set `D`. -/
theorem countable_candLineIdx {D : Set Plane} (hD : IsDirectionSet D) (n : ℕ) :
    Countable (CandLineIdx D n) := by
  have : Countable {p : Plane × Plane // IsDPair D p.1 p.2} :=
    Set.countable_coe_iff.mpr (countable_dpairs hD)
  let e : CandLineIdx D n →
      (Bool × Fin n) ⊕ (Fin 3 × Fin n × Fin n × Fin n) ⊕
        ({p : Plane × Plane // IsDPair D p.1 p.2} × Bool × Fin n) := fun a ↦
    match a with
    | .axis b k => Sum.inl (b, k)
    | .pair kind i j k => Sum.inr (Sum.inl (kind, i, j, k))
    | .dpair p b k => Sum.inr (Sum.inr (p, b, k))
  have he_inj : Function.Injective e := by
    intro a₁ a₂ h
    cases a₁ <;> cases a₂ <;>
      simp only [e, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, CandLineIdx.axis.injEq,
        CandLineIdx.pair.injEq, CandLineIdx.dpair.injEq, reduceCtorEq] at h ⊢
    · exact h
    · exact h
    · exact h
  exact he_inj.countable

/-- Open domain on which the canonical line `a` is well-defined and continuous. -/
def candLineDom {D : Set Plane} {n : ℕ} : CandLineIdx D n → Set (Fin n → Plane)
  | .axis _ _ => Set.univ
  | .pair _ i j _ => {ω | ω i ≠ ω j}
  | .dpair _ _ _ => Set.univ

/-- Unit direction vector of canonical line `a` at configuration `ω`. -/
noncomputable def candLineDir {D : Set Plane} {n : ℕ} :
    CandLineIdx D n → (Fin n → Plane) → Plane
  | .axis false _, _ => unitDir 0
  | .axis true _, _ => unitDir (Real.pi / 2)
  | .pair kind i j _, ω =>
      let u : Plane := (‖ω j - ω i‖)⁻¹ • (ω j - ω i)
      if kind = 0 then u else if kind = 1 then -u else EuclideanGeometry.planarRot (Real.pi / 2) u
  | .dpair p false _, _ => p.1.1
  | .dpair p true _, _ => p.1.2

/-- Canonical line `(u, det2 u (ω k))` indexed by `a : CandLineIdx D n`. -/
noncomputable def candLine {D : Set Plane} {n : ℕ} (a : CandLineIdx D n)
    (ω : Fin n → Plane) : Plane × ℝ :=
  let u := candLineDir a ω
  match a with
  | .axis _ k => (u, det2 u (ω k))
  | .pair _ _ _ k => (u, det2 u (ω k))
  | .dpair _ _ k => (u, det2 u (ω k))

theorem isOpen_candLineDom {D : Set Plane} {n : ℕ} (a : CandLineIdx D n) :
    IsOpen (candLineDom a) := by
  cases a with
  | axis _ _ => exact isOpen_univ
  | pair _ i j _ => exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl
  | dpair _ _ _ => exact isOpen_univ

theorem continuousOn_candLineDir {D : Set Plane} {n : ℕ} (a : CandLineIdx D n) :
    ContinuousOn (candLineDir a) (candLineDom a) := by
  cases a with
  | axis b _ => cases b <;> exact continuousOn_const
  | pair kind i j k =>
      have hsub : ContinuousOn (fun ω : Fin n → Plane ↦ ω j - ω i)
          (candLineDom (D := D) (.pair kind i j k)) :=
        ((continuous_apply j).sub (continuous_apply i)).continuousOn
      have hne : ∀ ω ∈ candLineDom (D := D) (.pair kind i j k), ‖ω j - ω i‖ ≠ 0 := fun ω hω ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hω))
      have hu : ContinuousOn (fun ω : Fin n → Plane ↦ (‖ω j - ω i‖)⁻¹ • (ω j - ω i))
          (candLineDom (D := D) (.pair kind i j k)) :=
        (hsub.norm.inv₀ hne).smul hsub
      dsimp only [candLineDom] at hu ⊢
      change ContinuousOn (fun ω : Fin n → Plane ↦
        let u : Plane := (‖ω j - ω i‖)⁻¹ • (ω j - ω i)
        if kind = 0 then u else if kind = 1 then -u
        else EuclideanGeometry.planarRot (Real.pi / 2) u) {ω | ω i ≠ ω j}
      split_ifs
      · exact hu
      · exact hu.neg
      · exact (EuclideanGeometry.planarRot (Real.pi / 2)).continuous.comp_continuousOn hu
  | dpair p b _ => cases b <;> exact continuousOn_const

theorem continuousOn_candLine {D : Set Plane} {n : ℕ} (a : CandLineIdx D n) :
    ContinuousOn (candLine a) (candLineDom a) := by
  have hdir := continuousOn_candLineDir a
  have hdet_cont : Continuous (fun q : Plane × Plane ↦ det2 q.1 q.2) := by
    have heq : (fun q : Plane × Plane ↦ det2 q.1 q.2) =
        fun q ↦ q.1 0 * q.2 1 - q.1 1 * q.2 0 := by funext q; exact det2_eq q.1 q.2
    rw [heq]
    exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).sub
      (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
  cases a with
  | axis b k =>
      exact hdir.prodMk
        (hdet_cont.comp_continuousOn (hdir.prodMk (continuous_apply k).continuousOn))
  | pair kind i j k =>
      exact hdir.prodMk
        (hdet_cont.comp_continuousOn (hdir.prodMk (continuous_apply k).continuousOn))
  | dpair p b k =>
      exact hdir.prodMk
        (hdet_cont.comp_continuousOn (hdir.prodMk (continuous_apply k).continuousOn))

theorem norm_candLineDir {D : Set Plane} (hD : IsDirectionSet D) {n : ℕ}
    (a : CandLineIdx D n) {ω : Fin n → Plane} (hω : ω ∈ candLineDom a) :
    ‖candLineDir a ω‖ = 1 := by
  cases a with
  | axis b _ => cases b <;> exact norm_unitDir _
  | pair kind i j _ =>
      have hne : ω j - ω i ≠ 0 := sub_ne_zero.mpr (Ne.symm hω)
      have hu : ‖(‖ω j - ω i‖)⁻¹ • (ω j - ω i)‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      dsimp only [candLineDir]
      split_ifs
      · exact hu
      · rw [norm_neg]; exact hu
      · rw [(EuclideanGeometry.planarRot (Real.pi / 2)).norm_map]; exact hu
  | dpair p b _ =>
      cases b
      · exact norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp p.2).1
      · exact norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp p.2).2.1

/-- The direction vector of `candLine a ω` equals `candLineDir a ω`. -/
theorem candLine_fst {D : Set Plane} {n : ℕ} (a : CandLineIdx D n) (ω : Fin n → Plane) :
    (candLine a ω).1 = candLineDir a ω := by
  cases a <;> rfl

/-- Every canonical hull line for `(D, Set.range ω)` appears in `candLine` on its open domain. -/
theorem exists_candLine_of_isCanonicalHullLine {D : Set Plane} {n : ℕ} {ω : Fin n → Plane}
    {l : Plane × ℝ} (hl : IsCanonicalHullLine D (Set.range ω) l) :
    ∃ a : CandLineIdx D n, ω ∈ candLineDom a ∧ candLine a ω = l := by
  obtain ⟨_, ⟨k, rfl⟩, hl2, hdir⟩ := isCanonicalHullLine_iff.mp hl
  rcases hdir with h0 | h1 | ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij, hkind⟩ | ⟨v₁, v₂, hp, h12⟩
  · exact ⟨.axis false k, trivial, Prod.ext h0.symm (by simp [candLine, candLineDir, h0, hl2])⟩
  · exact ⟨.axis true k, trivial, Prod.ext h1.symm (by simp [candLine, candLineDir, h1, hl2])⟩
  · rcases hkind with h0' | h1' | h2'
    · exact ⟨.pair 0 i j k, hij, Prod.ext (by simp [candLine, candLineDir, h0'])
        (by simp [candLine, candLineDir, h0', hl2])⟩
    · exact ⟨.pair 1 i j k, hij, Prod.ext (by simp [candLine, candLineDir, h1'])
        (by simp [candLine, candLineDir, h1', hl2])⟩
    · exact ⟨.pair 2 i j k, hij, Prod.ext (by simp [candLine, candLineDir, h2'])
        (by simp [candLine, candLineDir, h2', hl2])⟩
  · rcases h12 with h1' | h2'
    · exact ⟨.dpair ⟨(v₁, v₂), hp⟩ false k, trivial,
        Prod.ext h1'.symm (by simp [candLine, candLineDir, h1', hl2])⟩
    · exact ⟨.dpair ⟨(v₁, v₂), hp⟩ true k, trivial,
        Prod.ext h2'.symm (by simp [candLine, candLineDir, h2', hl2])⟩

/-- Local flatness characterization on a ball `B(v, r)` for a closed set `C ⊆ ℝ²` with `v ∈ ∂C`
and unit direction `u`: `∂C ∩ B(v, r)` equals the open diameter `J` iff each open half-ball is
either contained in `C` or disjoint from `C`, not both are contained in `C`, and `J ⊆ C`. -/
theorem frontier_ball_eq_diameter_iff {C : Set Plane} (hclosed : IsClosed C) {v u : Plane}
    (hv_fr : v ∈ frontier C) (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    frontier C ∩ Metric.ball v r = {p : Plane | ∃ t ∈ Ioo (-r) r, p = v + t • u} ↔
      let Hp := Metric.ball v r ∩ {z : Plane | 0 < det2 u (z - v)}
      let Hn := Metric.ball v r ∩ {z : Plane | det2 u (z - v) < 0}
      let J := {p : Plane | ∃ t ∈ Ioo (-r) r, p = v + t • u}
      (Hp ⊆ C ∨ Hp ∩ C = ∅) ∧ (Hn ⊆ C ∨ Hn ∩ C = ∅) ∧ ¬ (Hp ⊆ C ∧ Hn ⊆ C) ∧ J ⊆ C := by
  dsimp only
  let Hp : Set Plane := Metric.ball v r ∩ {z : Plane | 0 < det2 u (z - v)}
  let Hn : Set Plane := Metric.ball v r ∩ {z : Plane | det2 u (z - v) < 0}
  let J : Set Plane := {p : Plane | ∃ t ∈ Ioo (-r) r, p = v + t • u}
  have hHp_open : IsOpen Hp := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const
      ((continuous_det2_right u).comp (continuous_id.sub continuous_const)))
  have hHn_open : IsOpen Hn := Metric.isOpen_ball.inter
    (isOpen_lt
      ((continuous_det2_right u).comp (continuous_id.sub continuous_const)) continuous_const)
  have hHp_conn : IsPreconnected Hp := by
    refine Convex.isPreconnected ((convex_ball v r).inter ?_)
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change 0 < det2 u (z₁ - v) at hz₁
    change 0 < det2 u (z₂ - v) at hz₂
    change 0 < det2 u (a • z₁ + b • z₂ - v)
    have hlin : a • z₁ + b • z₂ - v = a • (z₁ - v) + b • (z₂ - v) := by
      calc a • z₁ + b • z₂ - v = a • z₁ + b • z₂ - (a + b) • v := by rw [hab, one_smul]
        _ = a • (z₁ - v) + b • (z₂ - v) := by module
    rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab; rw [ha0, hab, zero_mul, zero_add, one_mul]; exact hz₂
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hHn_conn : IsPreconnected Hn := by
    refine Convex.isPreconnected ((convex_ball v r).inter ?_)
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change det2 u (z₁ - v) < 0 at hz₁
    change det2 u (z₂ - v) < 0 at hz₂
    change det2 u (a • z₁ + b • z₂ - v) < 0
    have hlin : a • z₁ + b • z₂ - v = a • (z₁ - v) + b • (z₂ - v) := by
      calc a • z₁ + b • z₂ - v = a • z₁ + b • z₂ - (a + b) • v := by rw [hab, one_smul]
        _ = a • (z₁ - v) + b • (z₂ - v) := by module
    rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
    by_cases ha0 : a = 0
    · rw [ha0, zero_add] at hab; rw [ha0, hab, zero_mul, zero_add, one_mul]; exact hz₂
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hup_n : ‖EuclideanGeometry.planarRot (Real.pi / 2) u‖ = 1 := by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
    rw [hθ, planarRot_unitDir]; exact norm_unitDir _
  have hdet_up : det2 u (EuclideanGeometry.planarRot (Real.pi / 2) u) = 1 := by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
    rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
    simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
  constructor
  · intro hfr_eq
    have hdich : ∀ H : Set Plane, IsPreconnected H → H ⊆ Metric.ball v r →
        (∀ z ∈ H, det2 u (z - v) ≠ 0) → H ⊆ C ∨ H ∩ C = ∅ := by
      intro H hconn hball hne0
      have hcov : H ⊆ interior C ∪ Cᶜ := by
        intro z hz
        by_cases hzC : z ∈ C
        · left
          by_contra hni
          have hz_fr : z ∈ frontier C ∩ Metric.ball v r := ⟨⟨subset_closure hzC, hni⟩, hball hz⟩
          rw [hfr_eq] at hz_fr
          obtain ⟨t, _, rfl⟩ := hz_fr
          exact hne0 _ hz (by rw [add_sub_cancel_left, det2_smul_right', det2_self, mul_zero])
        · exact Or.inr hzC
      by_contra hnot
      push Not at hnot
      obtain ⟨hnot_sub, hne_inter⟩ := hnot
      obtain ⟨x, hxH, hxnotC⟩ := Set.not_subset.mp hnot_sub
      obtain ⟨y, hyH, hyC⟩ := hne_inter
      have hy_int : y ∈ interior C := (hcov hyH).resolve_right (not_not.mpr hyC)
      obtain ⟨z, _, hz_int, hz_compl⟩ := hconn (interior C) Cᶜ isOpen_interior
        hclosed.isOpen_compl hcov ⟨y, hyH, hy_int⟩ ⟨x, hxH, hxnotC⟩
      exact hz_compl (interior_subset hz_int)
    refine ⟨hdich Hp hHp_conn inter_subset_left fun _ hz ↦ hz.2.ne',
      hdich Hn hHn_conn inter_subset_left fun _ hz ↦ hz.2.ne, ?_, ?_⟩
    · rintro ⟨hP, hN⟩
      have hball_sub : Metric.ball v r ⊆ C := by
        intro z hz
        rcases lt_trichotomy (det2 u (z - v)) 0 with hlt | h0 | hgt
        · exact hN ⟨hz, hlt⟩
        · have hlin := eq_inner_smul_of_det2_eq_zero hu h0
          have habs : |inner ℝ u (z - v)| < r := by
            rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hu,
              mul_one] at hz
            exact hz
          have hzJ : z ∈ J := ⟨inner ℝ u (z - v), abs_lt.mp habs, by rw [← hlin]; abel⟩
          dsimp only [J] at hzJ
          rw [← hfr_eq] at hzJ
          exact hclosed.closure_eq ▸ hzJ.1.1
        · exact hP ⟨hz, hgt⟩
      exact hv_fr.2 (mem_interior.mpr ⟨Metric.ball v r, hball_sub, Metric.isOpen_ball,
        Metric.mem_ball_self hr⟩)
    · intro p hp
      rw [← hfr_eq] at hp
      exact hclosed.closure_eq ▸ hp.1.1
  · rintro ⟨hP, hN, hnotboth, hJ⟩
    ext p
    constructor
    · rintro ⟨hp_fr, hp_ball⟩
      have hp0 : det2 u (p - v) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases hN with hN_in | hN_out
          · exact hp_fr.2 (mem_interior.mpr ⟨Hn, hN_in, hHn_open, ⟨hp_ball, hlt⟩⟩)
          · exact Set.eq_empty_iff_forall_notMem.mp hN_out p
              ⟨⟨hp_ball, hlt⟩, hclosed.closure_eq ▸ hp_fr.1⟩
        · rcases hP with hP_in | hP_out
          · exact hp_fr.2 (mem_interior.mpr ⟨Hp, hP_in, hHp_open, ⟨hp_ball, hgt⟩⟩)
          · exact Set.eq_empty_iff_forall_notMem.mp hP_out p
              ⟨⟨hp_ball, hgt⟩, hclosed.closure_eq ▸ hp_fr.1⟩
      have hlin := eq_inner_smul_of_det2_eq_zero hu hp0
      refine ⟨inner ℝ u (p - v), ?_, by rw [← hlin]; abel⟩
      rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hu, mul_one] at hp_ball
      exact abs_lt.mp hp_ball
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hp_ball : v + t • u ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu,
          mul_one]
        exact abs_lt.mpr ⟨ht1, ht2⟩
      have hpC : v + t • u ∈ C := hJ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨subset_closure hpC, fun hint ↦ ?_⟩, hp_ball⟩
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let up : Plane := EuclideanGeometry.planarRot (Real.pi / 2) u
      let η : ℝ := min (δ / 2) ((r - |t|) / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by
        have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩; linarith)
      have hzP_C : v + t • u + η • up ∈ C := hδ_ball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hzN_C : v + t • u - η • up ∈ C := hδ_ball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hzP_Hp : v + t • u + η • up ∈ Hp := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show v + t • u + η • up - v = t • u + η • up by abel]
          calc ‖t • u + η • up‖ ≤ ‖t • u‖ + ‖η • up‖ := norm_add_le _ _
            _ = |t| + η := by
              rw [norm_smul, Real.norm_eq_abs, hu, mul_one, norm_smul,
                Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
            _ < r := by
              have := min_le_right (δ / 2) ((r - |t|) / 2)
              linarith [abs_lt.mpr ⟨ht1, ht2⟩]
        · change 0 < det2 u (v + t • u + η • up - v)
          rw [show v + t • u + η • up - v = t • u + η • up by abel, det2_add_right,
            det2_smul_right', det2_self, mul_zero, zero_add, det2_smul_right', hdet_up, mul_one]
          exact hη_pos
      have hzN_Hn : v + t • u - η • up ∈ Hn := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show v + t • u - η • up - v = t • u - η • up by abel]
          calc ‖t • u - η • up‖ ≤ ‖t • u‖ + ‖η • up‖ := norm_sub_le _ _
            _ = |t| + η := by
              rw [norm_smul, Real.norm_eq_abs, hu, mul_one, norm_smul,
                Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
            _ < r := by
              have := min_le_right (δ / 2) ((r - |t|) / 2)
              linarith [abs_lt.mpr ⟨ht1, ht2⟩]
        · change det2 u (v + t • u - η • up - v) < 0
          rw [show v + t • u - η • up - v = t • u - η • up by abel, det2_sub_right,
            det2_smul_right', det2_self, mul_zero, zero_sub, det2_smul_right', hdet_up, mul_one]
          linarith
      apply hnotboth
      exact ⟨hP.resolve_right fun hemp ↦ Set.eq_empty_iff_forall_notMem.mp hemp _ ⟨hzP_Hp, hzP_C⟩,
        hN.resolve_right fun hemp ↦ Set.eq_empty_iff_forall_notMem.mp hemp _ ⟨hzN_Hn, hzN_C⟩⟩

/-- Exact characterization of the polygonal vertices of `dConvexHull {v₀, -v₀} S` for finite `S`:
the points of `S` that are extremal along `v₀` on their `v₀`-parallel line. -/
theorem polygonalVertices_dConvexHull_pair {v₀ : Plane} (hv₀ : ‖v₀‖ = 1)
    {S : Set Plane} (hS : S.Finite) :
    polygonalVertices (dConvexHull ({v₀, -v₀} : Set Plane) S) =
      {v ∈ S |
        (∀ s ∈ S, det2 v₀ s = det2 v₀ v → inner ℝ v₀ v ≤ inner ℝ v₀ s) ∨
        (∀ s ∈ S, det2 v₀ s = det2 v₀ v → inner ℝ v₀ s ≤ inner ℝ v₀ v)} := by
  classical
  let D : Set Plane := {v₀, -v₀}
  let C : Set Plane := dConvexHull D S
  have hD : IsDirectionSet D := by
    rw [isDirectionSet_iff]
    refine ⟨?_, ?_⟩
    · rintro v (rfl | rfl)
      · exact hv₀
      · rw [norm_neg]; exact hv₀
    · rintro v (rfl | rfl)
      · exact Or.inr rfl
      · simp [D]
  have hpair_pos : IsDPair D v₀ (-v₀) := by
    refine isDPair_iff.mpr ⟨Or.inl rfl, Or.inr rfl, ?_, fun w hw hlt ↦ ?_⟩
    · intro h
      have h2 : (2 : ℝ) • v₀ = 0 := by
        calc (2 : ℝ) • v₀ = v₀ + v₀ := two_smul ℝ v₀
          _ = v₀ + (-v₀) := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel v₀
      have h0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, norm_zero] at hv₀; norm_num at hv₀
    · rw [ccwAngle_neg_self hv₀] at hlt
      rcases hw with rfl | rfl
      · rw [ccwAngle_self_of_norm_eq_one hv₀] at hlt; linarith [Real.pi_pos]
      · rw [ccwAngle_neg_self hv₀] at hlt; exact lt_irrefl _ hlt
  have hC_sub_lines : C ⊆ ⋃ s ∈ S, lineOf (v₀, det2 v₀ s) := by
    intro x hx
    have hI : (fun y ↦ y + (x - v₀)) '' rightQuadrant v₀ (-v₀) ∈ directionTranslates D :=
      mem_directionTranslates_iff'.mpr ⟨rightQuadrant v₀ (-v₀),
        mem_directionQuadrants_iff.mpr (Or.inr ⟨v₀, -v₀, hpair_pos, Or.inl rfl⟩), x - v₀, rfl⟩
    have hxI : x ∈ (fun y ↦ y + (x - v₀)) '' rightQuadrant v₀ (-v₀) := by
      refine ⟨v₀, ?_, add_sub_cancel _ _⟩
      rw [rightQuadrant_eq, neg_neg, mem_pspan_iff]
      exact ⟨1 / 2, by positivity, 1 / 2, by positivity, by module⟩
    obtain ⟨s, ⟨w, hw, hws⟩, hsS⟩ := mem_dConvexHull_iff.mp hx _ hI hxI
    rw [rightQuadrant_eq, neg_neg, mem_pspan_iff] at hw
    obtain ⟨a, _, b, _, rfl⟩ := hw
    have hs_eq : s = x + (a + b - 1) • v₀ := by
      have hws' : a • v₀ + b • v₀ + (x - v₀) = s := hws
      rw [← hws']; module
    refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hsS, ?_⟩⟩
    rw [mem_lineOf_iff, hs_eq, det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero]
  have hlines_cl : IsClosed (⋃ s ∈ S, lineOf (v₀, det2 v₀ s)) := by
    refine hS.isClosed_biUnion fun s _ ↦ ?_
    have heq : lineOf (v₀, det2 v₀ s) = {x : Plane | det2 v₀ x = det2 v₀ s} := by
      ext x; simp [mem_lineOf_iff]
    rw [heq]
    exact isClosed_eq (continuous_det2_right v₀) continuous_const
  have hclC_sub : closure C ⊆ ⋃ s ∈ S, lineOf (v₀, det2 v₀ s) :=
    hlines_cl.closure_subset_iff.mpr hC_sub_lines
  have hvolC : volume C = 0 := volume_dConvexHull_pair_eq_zero hv₀ hS
  have hint_emp : interior C = ∅ := by
    ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpos : (0 : ENNReal) < volume (Metric.ball x δ) := Metric.measure_ball_pos volume x hδ_pos
    exact hpos.ne' (le_antisymm ((measure_mono hball).trans hvolC.le) (by positivity))
  have hfr_eq : frontier C = closure C := by rw [frontier, hint_emp, sdiff_empty]
  have hV_sub := (dConvexHull_pair_structure hv₀ hS).2.2.2
  let Sf : Finset Plane := hS.toFinset
  let vals : Finset ℝ := Sf.image (det2 v₀)
  ext v
  simp only [mem_ofPred_eq]
  constructor
  · intro hv
    have hvS : v ∈ S := (hV_sub hv).1
    refine ⟨hvS, ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨s₁, hs₁, hdet₁, hin₁⟩, ⟨s₂, hs₂, hdet₂, hin₂⟩⟩ := hnot
    let otherVals : Finset ℝ := vals.filter fun c' ↦ c' ≠ det2 v₀ v
    let dists : Finset ℝ := otherVals.image fun c' ↦ |c' - det2 v₀ v|
    let d_off : ℝ := if hne : dists.Nonempty then (dists.min' hne) / 2 else 1
    have hd_off_pos : 0 < d_off := by
      dsimp only [d_off]
      split_ifs with hne
      · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne)
        rw [← heq]; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2))
      · exact zero_lt_one
    let ε : ℝ := min d_off (min (inner ℝ v₀ v - inner ℝ v₀ s₁)
      (inner ℝ v₀ s₂ - inner ℝ v₀ v))
    have hε_pos : 0 < ε := lt_min hd_off_pos (lt_min (by linarith) (by linarith))
    have hnot_flat : ¬ IsFlatBoundaryPoint C v := (mem_polygonalVertices_iff.mp hv).2
    apply hnot_flat
    refine isFlatBoundaryPoint_iff.mpr ⟨(hV_sub hv).2, ε, hε_pos, v₀, hv₀, ?_⟩
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp_fr, hp_ball⟩
      have hp_cl : p ∈ closure C := hfr_eq ▸ hp_fr
      obtain ⟨s, hs, hp_line⟩ := mem_iUnion₂.mp (hclC_sub hp_cl)
      have hp_val : det2 v₀ p ∈ vals :=
        Finset.mem_image.mpr ⟨s, hS.mem_toFinset.mpr hs, (mem_lineOf_iff.mp hp_line).symm⟩
      have hdet_eq : det2 v₀ p = det2 v₀ v := by
        by_contra hne
        have hmem : |det2 v₀ p - det2 v₀ v| ∈ dists :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp_val, hne⟩)
        have hd_ne : dists.Nonempty := ⟨_, hmem⟩
        have hε_le : ε < |det2 v₀ p - det2 v₀ v| := by
          have h1 : ε ≤ d_off := min_le_left _ _
          have h2 : d_off = (dists.min' hd_ne) / 2 := by dsimp only [d_off]; simp [hd_ne]
          have h3 := Finset.min'_le dists _ hmem
          have h4 : 0 < dists.min' hd_ne := by
            obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
            rw [← heq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2)
          linarith
        have h5 : |det2 v₀ p - det2 v₀ v| ≤ ‖p - v‖ := by
          rw [← det2_sub_right]; simpa [hv₀] using abs_det2_le v₀ (p - v)
        rw [Metric.mem_ball, dist_eq_norm] at hp_ball
        linarith
      have hlin := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hdet_eq, sub_self] : det2 v₀ (p - v) = 0)
      refine ⟨inner ℝ v₀ (p - v), ?_, by rw [← hlin]; abel⟩
      rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hv₀, mul_one] at hp_ball
      exact abs_lt.mp hp_ball
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hseg12 : segment ℝ s₁ s₂ ⊆ C := by
        have h0 : det2 v₀ (s₂ - s₁) = 0 := by rw [det2_sub_right, hdet₁, hdet₂, sub_self]
        have hs_eq : s₂ = s₁ + (inner ℝ v₀ (s₂ - s₁)) • v₀ := by
          have := eq_inner_smul_of_det2_eq_zero hv₀ h0
          rw [← this]; abel
        exact segment_subset_dConvexHull_of_dir hD (subset_dConvexHull D S hs₁)
          (subset_dConvexHull D S hs₂) (Or.inl rfl)
          (by rw [inner_sub_right]; linarith) hs_eq
      have hmem_seg : v + t • v₀ ∈ segment ℝ s₁ s₂ := by
        have h1 := eq_inner_smul_of_det2_eq_zero hv₀
          (by rw [det2_sub_right, hdet₁, sub_self] : det2 v₀ (s₁ - v) = 0)
        have h2 := eq_inner_smul_of_det2_eq_zero hv₀
          (by rw [det2_sub_right, hdet₂, sub_self] : det2 v₀ (s₂ - v) = 0)
        have hpos : 0 < inner ℝ v₀ s₂ - inner ℝ v₀ s₁ := by linarith
        let τ : ℝ := (inner ℝ v₀ v + t - inner ℝ v₀ s₁) / (inner ℝ v₀ s₂ - inner ℝ v₀ s₁)
        have hτ0 : 0 ≤ τ := div_nonneg (by
          have : -ε < t := ht1
          have : ε ≤ inner ℝ v₀ v - inner ℝ v₀ s₁ :=
            (min_le_right _ _).trans (min_le_left _ _)
          linarith) hpos.le
        have hτ1 : τ ≤ 1 := (div_le_one hpos).mpr (by
          have : t < ε := ht2
          have : ε ≤ inner ℝ v₀ s₂ - inner ℝ v₀ v :=
            (min_le_right _ _).trans (min_le_right _ _)
          linarith)
        refine ⟨1 - τ, τ, by linarith, hτ0, by ring, ?_⟩
        have hs1_e : s₁ = v + (inner ℝ v₀ s₁ - inner ℝ v₀ v) • v₀ := by
          rw [inner_sub_right] at h1; rw [← h1]; abel
        have hs2_e : s₂ = v + (inner ℝ v₀ s₂ - inner ℝ v₀ v) • v₀ := by
          rw [inner_sub_right] at h2; rw [← h2]; abel
        rw [hs1_e, hs2_e]
        have hcoeff : (1 - τ) * (inner ℝ v₀ s₁ - inner ℝ v₀ v) +
            τ * (inner ℝ v₀ s₂ - inner ℝ v₀ v) = t := by
          dsimp only [τ]; field_simp [hpos.ne']; ring
        calc (1 - τ) • (v + (inner ℝ v₀ s₁ - inner ℝ v₀ v) • v₀) +
              τ • (v + (inner ℝ v₀ s₂ - inner ℝ v₀ v) • v₀)
            = ((1 - τ) + τ) • v + ((1 - τ) * (inner ℝ v₀ s₁ - inner ℝ v₀ v) +
                τ * (inner ℝ v₀ s₂ - inner ℝ v₀ v)) • v₀ := by module
          _ = v + t • v₀ := by
              rw [hcoeff, show (1 - τ) + τ = 1 by ring, one_smul]
      refine ⟨hfr_eq.symm ▸ subset_closure (hseg12 hmem_seg), ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv₀,
        mul_one]
      exact abs_lt.mpr ⟨ht1, ht2⟩
  · rintro ⟨hvS, hmin_or_max⟩
    have hv_fr : v ∈ frontier C := hfr_eq.symm ▸ subset_closure (subset_dConvexHull D S hvS)
    refine mem_polygonalVertices_iff.mpr ⟨hv_fr, fun hflat ↦ ?_⟩
    obtain ⟨_, ε, hε_pos, u, hu, hball_eq⟩ := isFlatBoundaryPoint_iff.mp hflat
    have hdet_u : det2 v₀ u = 0 := by
      by_contra hne
      have hinj : Set.InjOn (fun t : ℝ ↦ det2 v₀ (v + t • u)) (Ioo (-ε) ε) := by
        intro t₁ _ t₂ _ heq
        simp only [det2_add_right, det2_smul_right'] at heq
        exact mul_right_cancel₀ hne (by linarith)
      have hinf : ((fun t : ℝ ↦ det2 v₀ (v + t • u)) '' Ioo (-ε) ε).Infinite :=
        (Set.Ioo_infinite (by linarith : -ε < ε)).image hinj
      have hsub_vals : (fun t : ℝ ↦ det2 v₀ (v + t • u)) '' Ioo (-ε) ε ⊆
          (fun s ↦ det2 v₀ s) '' S := by
        rintro _ ⟨t, ht, rfl⟩
        have hmem_fr : v + t • u ∈ frontier C :=
          (hball_eq ▸ ⟨t, ht, rfl⟩ : v + t • u ∈ frontier C ∩ Metric.ball v ε).1
        obtain ⟨s, hs, hline⟩ := mem_iUnion₂.mp (hclC_sub (hfr_eq ▸ hmem_fr))
        exact ⟨s, hs, (mem_lineOf_iff.mp hline).symm⟩
      exact hinf ((hS.image _).subset hsub_vals)
    have hu_eq : u = v₀ ∨ u = -v₀ := by
      have hlin := eq_inner_smul_of_det2_eq_zero hv₀ hdet_u
      have habs : |inner ℝ v₀ u| = 1 := by
        have := congrArg norm hlin
        rw [hu, norm_smul, Real.norm_eq_abs, hv₀, mul_one] at this
        exact this.symm
      rcases abs_eq zero_le_one |>.mp habs with h1 | h1
      · left; rw [hlin, h1, one_smul]
      · right; rw [hlin, h1, neg_one_smul]
    let otherVals : Finset ℝ := vals.filter fun c' ↦ c' ≠ det2 v₀ v
    let dists : Finset ℝ := otherVals.image fun c' ↦ |c' - det2 v₀ v|
    let d_off : ℝ := if hne : dists.Nonempty then (dists.min' hne) / 2 else 1
    have hd_off_pos : 0 < d_off := by
      dsimp only [d_off]
      split_ifs with hne
      · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne)
        rw [← heq]; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2))
      · exact zero_lt_one
    have hd_off_lt : ∀ s ∈ S, det2 v₀ s ≠ det2 v₀ v → d_off < |det2 v₀ s - det2 v₀ v| := by
      intro s hs hne
      have hmem : |det2 v₀ s - det2 v₀ v| ∈ dists :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s, hS.mem_toFinset.mpr hs, rfl⟩, hne⟩)
      have hd_ne : dists.Nonempty := ⟨_, hmem⟩
      have h1 : d_off = (dists.min' hd_ne) / 2 := by dsimp only [d_off]; simp [hd_ne]
      have h2 := Finset.min'_le dists _ hmem
      have h3 : 0 < dists.min' hd_ne := by
        obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
        rw [← heq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2)
      linarith
    have hcl_pm : ∀ t : ℝ, t ∈ Ioo (-ε) ε → v + t • v₀ ∈ closure C := by
      intro t ht
      rcases hu_eq with rfl | rfl
      · exact hfr_eq ▸ (hball_eq ▸ ⟨t, ht, rfl⟩ : v + t • u ∈ frontier C ∩ Metric.ball v ε).1
      · have hnt : -t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hmem : v + (-t) • (-v₀) ∈ frontier C ∩ Metric.ball v ε :=
          hball_eq ▸ ⟨-t, hnt, rfl⟩
        rw [show v + (-t) • (-v₀) = v + t • v₀ by module] at hmem
        exact hfr_eq ▸ hmem.1
    rcases hmin_or_max with hmin | hmax
    · let y : Plane := v + (-(ε / 2)) • v₀
      have hy_cl : y ∈ closure C := hcl_pm (-(ε / 2)) ⟨by linarith, by linarith⟩
      let U : Set Plane :=
        {x : Plane | |det2 v₀ x - det2 v₀ v| < d_off ∧ inner ℝ v₀ x < inner ℝ v₀ v}
      have hU_open : IsOpen U := by
        have hU_eq : U = {x : Plane | |det2 v₀ x - det2 v₀ v| < d_off} ∩
            {x : Plane | inner ℝ v₀ x < inner ℝ v₀ v} := rfl
        rw [hU_eq]
        refine IsOpen.inter
          (isOpen_lt ((continuous_det2_right v₀).sub continuous_const).abs continuous_const)
          (isOpen_lt ((continuous_const : Continuous (fun _ : Plane ↦ v₀)).inner continuous_id)
            continuous_const)
      have hy_U : y ∈ U := by
        refine ⟨?_, ?_⟩
        · simp only [y, det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero, sub_self,
            abs_zero]
          exact hd_off_pos
        · simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₀,
            one_pow, mul_one]
          linarith
      obtain ⟨x, hxU, hxC⟩ := mem_closure_iff.mp hy_cl U hU_open hy_U
      obtain ⟨s, hs, hline⟩ := mem_iUnion₂.mp (hC_sub_lines hxC)
      have hline' : det2 v₀ x = det2 v₀ s := mem_lineOf_iff.mp hline
      have hdet_x : det2 v₀ x = det2 v₀ v := by
        by_contra hne
        have hs_ne : det2 v₀ s ≠ det2 v₀ v := by rw [← hline']; exact hne
        have hlt := hd_off_lt s hs hs_ne
        rw [← hline'] at hlt
        linarith [hxU.1]
      have hlin := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hdet_x, sub_self] : det2 v₀ (x - v) = 0)
      have hpos_t : 0 < inner ℝ v₀ (v - x) := by
        rw [inner_sub_right]; linarith [hxU.2]
      have hx_I : x ∈ (fun z ↦ z + v) '' leftQuadrant v₀ (-v₀) := by
        refine ⟨x - v, ?_, sub_add_cancel x v⟩
        rw [leftQuadrant_eq, mem_pspan_iff]
        refine ⟨inner ℝ v₀ (v - x) / 2, by positivity, inner ℝ v₀ (v - x) / 2, by positivity, ?_⟩
        rw [hlin, show inner ℝ v₀ (v - x) = -inner ℝ v₀ (x - v) by
          rw [inner_sub_right, inner_sub_right]; ring]
        module
      have hI_mem : (fun z ↦ z + v) '' leftQuadrant v₀ (-v₀) ∈ directionTranslates D :=
        mem_directionTranslates_iff'.mpr ⟨leftQuadrant v₀ (-v₀),
          mem_directionQuadrants_iff.mpr (Or.inr ⟨v₀, -v₀, hpair_pos, Or.inr rfl⟩), v, rfl⟩
      obtain ⟨s', hs'_I, hs'_S⟩ := mem_dConvexHull_iff.mp hxC _ hI_mem hx_I
      obtain ⟨w, hw, rfl⟩ := hs'_I
      rw [leftQuadrant_eq, mem_pspan_iff] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      have hdet_s' : det2 v₀ (a • -v₀ + b • -v₀ + v) = det2 v₀ v := by
        rw [det2_add_right, det2_add_right, det2_smul_right', det2_smul_right',
          det2_neg_right, det2_self, neg_zero, mul_zero, mul_zero, zero_add, zero_add]
      have hin_s' : inner ℝ v₀ (a • -v₀ + b • -v₀ + v) < inner ℝ v₀ v := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right,
          real_inner_self_eq_norm_sq, hv₀, one_pow]
        linarith
      linarith [hmin _ hs'_S hdet_s']
    · let y : Plane := v + (ε / 2) • v₀
      have hy_cl : y ∈ closure C := hcl_pm (ε / 2) ⟨by linarith, by linarith⟩
      let U : Set Plane :=
        {x : Plane | |det2 v₀ x - det2 v₀ v| < d_off ∧ inner ℝ v₀ v < inner ℝ v₀ x}
      have hU_open : IsOpen U := by
        have hU_eq : U = {x : Plane | |det2 v₀ x - det2 v₀ v| < d_off} ∩
            {x : Plane | inner ℝ v₀ v < inner ℝ v₀ x} := rfl
        rw [hU_eq]
        refine IsOpen.inter
          (isOpen_lt ((continuous_det2_right v₀).sub continuous_const).abs continuous_const)
          (isOpen_lt continuous_const
            ((continuous_const : Continuous (fun _ : Plane ↦ v₀)).inner continuous_id))
      have hy_U : y ∈ U := by
        refine ⟨?_, ?_⟩
        · simp only [y, det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero, sub_self,
            abs_zero]
          exact hd_off_pos
        · simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₀,
            one_pow, mul_one]
          linarith
      obtain ⟨x, hxU, hxC⟩ := mem_closure_iff.mp hy_cl U hU_open hy_U
      obtain ⟨s, hs, hline⟩ := mem_iUnion₂.mp (hC_sub_lines hxC)
      have hline' : det2 v₀ x = det2 v₀ s := mem_lineOf_iff.mp hline
      have hdet_x : det2 v₀ x = det2 v₀ v := by
        by_contra hne
        have hs_ne : det2 v₀ s ≠ det2 v₀ v := by rw [← hline']; exact hne
        have hlt := hd_off_lt s hs hs_ne
        rw [← hline'] at hlt
        linarith [hxU.1]
      have hlin := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hdet_x, sub_self] : det2 v₀ (x - v) = 0)
      have hpos_t : 0 < inner ℝ v₀ (x - v) := by
        rw [inner_sub_right]; linarith [hxU.2]
      have hx_I : x ∈ (fun z ↦ z + v) '' rightQuadrant v₀ (-v₀) := by
        refine ⟨x - v, ?_, sub_add_cancel x v⟩
        rw [rightQuadrant_eq, neg_neg, mem_pspan_iff]
        refine ⟨inner ℝ v₀ (x - v) / 2, by positivity, inner ℝ v₀ (x - v) / 2, by positivity, ?_⟩
        nth_rw 1 [hlin]; module
      have hI_mem : (fun z ↦ z + v) '' rightQuadrant v₀ (-v₀) ∈ directionTranslates D :=
        mem_directionTranslates_iff'.mpr ⟨rightQuadrant v₀ (-v₀),
          mem_directionQuadrants_iff.mpr (Or.inr ⟨v₀, -v₀, hpair_pos, Or.inl rfl⟩), v, rfl⟩
      obtain ⟨s', hs'_I, hs'_S⟩ := mem_dConvexHull_iff.mp hxC _ hI_mem hx_I
      obtain ⟨w, hw, rfl⟩ := hs'_I
      rw [rightQuadrant_eq, neg_neg, mem_pspan_iff] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      have hdet_s' : det2 v₀ (a • v₀ + b • v₀ + v) = det2 v₀ v := by
        rw [det2_add_right, det2_add_right, det2_smul_right', det2_smul_right',
          det2_self, mul_zero, mul_zero, zero_add, zero_add]
      have hin_s' : inner ℝ v₀ v < inner ℝ v₀ (a • v₀ + b • v₀ + v) := by
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hv₀, one_pow]
        linarith
      linarith [hmax _ hs'_S hdet_s']

/-- For `D = {v₀, -v₀}` with `‖v₀‖ = 1`, the polygonal vertex count
`ω ↦ ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)` is Borel measurable. -/
theorem measurable_polygonalVertices_dConvexHull_pair_ncard {v₀ : Plane} (hv₀ : ‖v₀‖ = 1)
    (n : ℕ) :
    Measurable (fun ω : Fin n → Plane ↦
      ((polygonalVertices (dConvexHull ({v₀, -v₀} : Set Plane) (Set.range ω))).ncard : ℝ)) := by
  let E : Fin n → Set (Fin n → Plane) := fun i ↦
    {ω : Fin n → Plane |
      ((∀ j : Fin n, det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω i) ≤ inner ℝ v₀ (ω j)) ∨
       (∀ j : Fin n, det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω j) ≤ inner ℝ v₀ (ω i))) ∧
      ∀ j : Fin n, j < i → ω j ≠ ω i}
  have hE_meas : ∀ i : Fin n, MeasurableSet (E i) := fun i ↦ by
    have hle1 : ∀ j : Fin n, MeasurableSet
        {ω : Fin n → Plane |
          det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω i) ≤ inner ℝ v₀ (ω j)} := fun j ↦ by
      have heq : {ω : Fin n → Plane |
            det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω i) ≤ inner ℝ v₀ (ω j)} =
          {ω : Fin n → Plane | det2 v₀ (ω j) ≠ det2 v₀ (ω i)} ∪
          {ω : Fin n → Plane | inner ℝ v₀ (ω i) ≤ inner ℝ v₀ (ω j)} := by
        ext ω; simp only [mem_union, mem_ofPred_eq, imp_iff_not_or]
      rw [heq]
      refine (isClosed_eq ((continuous_det2_right v₀).comp (continuous_apply j))
        ((continuous_det2_right v₀).comp (continuous_apply i))).isOpen_compl.measurableSet.union ?_
      exact (isClosed_le
        ((continuous_const : Continuous (fun _ : Fin n → Plane ↦ v₀)).inner (continuous_apply i))
        ((continuous_const : Continuous (fun _ : Fin n → Plane ↦ v₀)).inner
          (continuous_apply j))).measurableSet
    have hle2 : ∀ j : Fin n, MeasurableSet
        {ω : Fin n → Plane |
          det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω j) ≤ inner ℝ v₀ (ω i)} := fun j ↦ by
      have heq : {ω : Fin n → Plane |
            det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω j) ≤ inner ℝ v₀ (ω i)} =
          {ω : Fin n → Plane | det2 v₀ (ω j) ≠ det2 v₀ (ω i)} ∪
          {ω : Fin n → Plane | inner ℝ v₀ (ω j) ≤ inner ℝ v₀ (ω i)} := by
        ext ω; simp only [mem_union, mem_ofPred_eq, imp_iff_not_or]
      rw [heq]
      refine (isClosed_eq ((continuous_det2_right v₀).comp (continuous_apply j))
        ((continuous_det2_right v₀).comp (continuous_apply i))).isOpen_compl.measurableSet.union ?_
      exact (isClosed_le
        ((continuous_const : Continuous (fun _ : Fin n → Plane ↦ v₀)).inner (continuous_apply j))
        ((continuous_const : Continuous (fun _ : Fin n → Plane ↦ v₀)).inner
          (continuous_apply i))).measurableSet
    have hset : E i =
        ((⋂ j : Fin n, {ω : Fin n → Plane |
            det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω i) ≤ inner ℝ v₀ (ω j)}) ∪
         (⋂ j : Fin n, {ω : Fin n → Plane |
            det2 v₀ (ω j) = det2 v₀ (ω i) → inner ℝ v₀ (ω j) ≤ inner ℝ v₀ (ω i)})) ∩
        ⋂ j : Fin n, ⋂ (_ : j < i), {ω : Fin n → Plane | ω j ≠ ω i} := by
      ext ω; simp [E]
    rw [hset]
    refine ((MeasurableSet.iInter hle1).union (MeasurableSet.iInter hle2)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
    exact (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet
  have hsum_eq : (fun ω : Fin n → Plane ↦
      ((polygonalVertices (dConvexHull ({v₀, -v₀} : Set Plane) (Set.range ω))).ncard : ℝ)) =
      fun ω ↦ ∑ i : Fin n, Set.indicator (E i) (fun _ ↦ (1 : ℝ)) ω := by
    funext ω
    classical
    have hPV := polygonalVertices_dConvexHull_pair hv₀ (Set.finite_range ω)
    have hPV_fin : (polygonalVertices
        (dConvexHull ({v₀, -v₀} : Set Plane) (Set.range ω))).Finite :=
      (dConvexHull_pair_structure hv₀ (Set.finite_range ω)).2.1
    let S' : Finset Plane := hPV_fin.toFinset
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ ω ∈ E i
    have hbij : I.image ω = S' := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S', I,
        Set.Finite.mem_toFinset, hPV, mem_ofPred_eq, mem_range]
      constructor
      · rintro ⟨i, hiE, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rcases hiE.1 with hmin | hmax
        · left; rintro s ⟨j, rfl⟩ hdet; exact hmin j hdet
        · right; rintro s ⟨j, rfl⟩ hdet; exact hmax j hdet
      · rintro ⟨⟨i₀, rfl⟩, hcond⟩
        let pre : Finset (Fin n) := Finset.univ.filter fun j ↦ ω j = ω i₀
        have hpre_ne : pre.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let i : Fin n := pre.min' hpre_ne
        have hi_eq : ω i = ω i₀ := (Finset.mem_filter.mp (Finset.min'_mem pre hpre_ne)).2
        refine ⟨i, ⟨?_, fun j hj hjeq ↦ ?_⟩, hi_eq⟩
        · rcases hcond with hmin | hmax
          · left; intro j hdet
            rw [hi_eq] at hdet ⊢
            exact hmin (ω j) ⟨j, rfl⟩ hdet
          · right; intro j hdet
            rw [hi_eq] at hdet ⊢
            exact hmax (ω j) ⟨j, rfl⟩ hdet
        · have hj_pre : j ∈ pre := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq.trans hi_eq⟩
          exact not_le.mpr hj (Finset.min'_le pre j hj_pre)
    have hinj : Set.InjOn ω (I : Set (Fin n)) := by
      intro i hi j hj heq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim ((Finset.mem_filter.mp hj).2.2 i hlt heq)
      · rfl
      · exact False.elim ((Finset.mem_filter.mp hi).2.2 j hgt heq.symm)
    have hcard :
        (polygonalVertices (dConvexHull ({v₀, -v₀} : Set Plane) (Set.range ω))).ncard = I.card := by
      rw [Set.ncard_eq_toFinset_card _ hPV_fin]
      change S'.card = I.card
      rw [← hbij, Finset.card_image_of_injOn hinj]
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [Nat.cast_one, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
  rw [hsum_eq]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hE_meas i)

end Papers.arxiv_1111_5340
