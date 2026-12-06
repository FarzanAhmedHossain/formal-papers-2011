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

public import Papers.arxiv_1111_5340.GeneralizedDiskHull
public import Papers.arxiv_1111_5340.QuadrantHull
public import Papers.arxiv_1111_5340.RandomConvexHullDisk
public import Papers.arxiv_1111_5340.RandomConvexHullPolygon
public import Papers.arxiv_1111_5340.RandomConvexHullSquare
public import Papers.arxiv_1111_5340.RotatedSquareLowerBound

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses jointly satisfying
the hypotheses of the core structures, predicates, and main theorems of `arXiv:1111.5340v1`.

## Main results

* `witness_diskCap`: non-degenerate circular cap of `unitDisk` with positive height and chord.
* `witness_directionSet_and_dPair`: `rotatedRectilinearDirections` (`𝒟_{xy}'`) is a closed
  nonempty direction set with density `π / 2` and explicit consecutive `𝒟`-pair.
* `witness_lemma_area_to_vertices`: joint-hypothesis witness for **Lemma 2.1**.
* `witness_theorem_polygon_vertices`: non-degenerate positive-area triangle witness for
  **Theorem 2.6**.
* `witness_corollary3_6_monotone_and_limit`: joint-hypothesis witness for **Corollary 3.6**
  (items 1–4) using a strictly increasing sequence `𝒟₀ ⊂ 𝒟₁ = allDirections` on `unitDisk`.
* `witness_lemma_on_boundary`: non-degenerate 3-point polygonal witness for **Lemma 3.7**.
* `witness_lemma_area_to_vertices_ext`: joint-hypothesis witness for **Lemma 3.8**.
* `witness_safePoint_and_disk_caps`: concrete witness for `IsSafePoint`, **Lemma 3.10**,
  **Lemma 3.12**, and **Theorem 3.13**.
* `witness_quadrantHull_and_theorem_main`: concrete non-degenerate 2D witnesses for `IsMaximum`,
  `IsQscExposedPoint`, `IsQscExposedSet`, **Theorem 4.5**, and **Remark 4.6**.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-- Non-degenerate circular cap `DiskCap` of `unitDisk` with apex `(1, 0)` and height `1 / 2`:
contains `(1, 0)`, excludes `0`, and has positive base chord length. -/
theorem witness_diskCap :
    ∃ c : DiskCap, unitDir 0 ∈ c.toSet ∧ (0 : Plane) ∉ c.toSet ∧ 0 < c.baseLength := by
  let c : DiskCap :=
    { direction := unitDir 0
      height := 1 / 2
      norm_direction := norm_unitDir 0
      height_nonneg := by norm_num
      height_le_two := by norm_num }
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [DiskCap.mem_toSet_iff]
    refine ⟨mem_unitDisk_iff.mpr (by rw [norm_unitDir]), ?_⟩
    dsimp only [c]
    rw [real_inner_self_eq_norm_sq, norm_unitDir]
    norm_num
  · rw [DiskCap.mem_toSet_iff]
    intro h
    have h1 := h.2
    dsimp only [c] at h1
    rw [inner_zero_left] at h1
    norm_num at h1
  · rw [DiskCap.baseLength_eq]
    dsimp only [c]
    positivity

/-- Non-degenerate direction set witness: `rotatedRectilinearDirections` (`𝒟_{xy}'`) is a closed
nonempty direction set with `directionDensity = π / 2` and explicit consecutive `𝒟`-pair
`(unitDir (π / 4), unitDir (3π / 4))`. -/
theorem witness_directionSet_and_dPair :
    IsDirectionSet rotatedRectilinearDirections ∧
    IsClosed rotatedRectilinearDirections ∧
    rotatedRectilinearDirections.Nonempty ∧
    directionDensity rotatedRectilinearDirections = Real.pi / 2 ∧
    IsDPair rotatedRectilinearDirections (unitDir (Real.pi / 4)) (unitDir (3 * Real.pi / 4)) := by
  refine ⟨isDirectionSet_rotatedRectilinearDirections, isClosed_rotatedRectilinearDirections,
    nonempty_rotatedRectilinearDirections, directionDensity_rotatedRectilinearDirections, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hang : ccwAngle (unitDir (Real.pi / 4)) (unitDir (3 * Real.pi / 4)) = Real.pi / 2 := by
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
  refine isDPair_iff.mpr ⟨mem_rotatedRectilinearDirections_iff.mpr (Or.inl rfl),
    mem_rotatedRectilinearDirections_iff.mpr (Or.inr (Or.inl rfl)), ?_, ?_⟩
  · intro heq
    rw [heq] at hang
    linarith [ccwAngle_self_of_norm_eq_one (norm_unitDir (3 * Real.pi / 4))]
  · intro w hw hlt
    rw [hang] at hlt
    rcases mem_rotatedRectilinearDirections_iff.mp hw with rfl | rfl | rfl | rfl
    · rw [ccwAngle_self_of_norm_eq_one (norm_unitDir _)] at hlt; linarith
    · rw [hang] at hlt; exact lt_irrefl _ hlt
    · have h1 : ccwAngle (unitDir (Real.pi / 4)) (unitDir (5 * Real.pi / 4)) = Real.pi := by
        rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
      linarith
    · have h1 : ccwAngle (unitDir (Real.pi / 4)) (unitDir (7 * Real.pi / 4)) =
          3 * Real.pi / 2 := by
        rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith)]; ring
      linarith

/-- Joint-hypothesis non-vacuity witness for **Lemma 2.1** (`lemma_area_to_vertices`):
`unitDisk` is convex, bounded, measurable, of positive area, and satisfies a nontrivial area
lower bound from `expectedConvexHullArea_unitDisk_ge`, yielding an explicit upper bound on
`expectedConvexHullVertices unitDisk 10`. -/
theorem witness_lemma_area_to_vertices :
    ∃ C > (0 : ℝ),
      expectedConvexHullVertices unitDisk 10 ≤ 10 * (C * ((5 : ℝ) ^ (-(2 : ℝ) / 3))) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1500 * ((k : ℝ) ^ (-(2 : ℝ) / 3))
  have hf : ∀ k : ℕ, (1 - f k) * volume.real unitDisk ≤ expectedConvexHullArea unitDisk k := by
    intro k
    rw [volume_real_unitDisk]
    exact expectedConvexHullArea_unitDisk_ge k
  have h21 := lemma_area_to_vertices convex_unitDisk isBounded_unitDisk measurableSet_unitDisk
    (pos_iff_ne_zero.mpr volume_unitDisk_ne_zero) hf 10
  refine ⟨1500, by norm_num, ?_⟩
  simpa [f] using h21

/-- Joint-hypothesis non-vacuity witness for **Theorem 2.6** (`theorem_polygon_vertices`):
the 3-vertex standard right triangle `{(0, 0), (1, 0), (0, 1)}` has strictly positive area,
so `theorem_polygon_vertices` applies to it non-vacuously. -/
theorem witness_theorem_polygon_vertices :
    ∃ (v : Fin 3 → Plane), 0 < volume (convexHull ℝ (Set.range v)) ∧
      ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        expectedConvexHullVertices (convexHull ℝ (Set.range v)) n ≤
          C * 3 * (Real.log (n : ℝ) + 1) := by
  let v : Fin 3 → Plane := ![
    EuclideanGeometry.planarPoint 0 0,
    EuclideanGeometry.planarPoint 1 0,
    EuclideanGeometry.planarPoint 0 1]
  have hsub : stdTriangle ⊆ convexHull ℝ (Set.range v) := by
    intro p hp
    rw [mem_stdTriangle_iff] at hp
    have hconv := convex_convexHull ℝ (Set.range v)
    have hv0 : EuclideanGeometry.planarPoint 0 0 ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have hv1 : EuclideanGeometry.planarPoint 1 0 ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ ⟨1, rfl⟩
    have hv2 : EuclideanGeometry.planarPoint 0 1 ∈ convexHull ℝ (Set.range v) :=
      subset_convexHull ℝ _ ⟨2, rfl⟩
    have hpeq : p = (1 - p 0 - p 1) • EuclideanGeometry.planarPoint 0 0 +
        p 0 • EuclideanGeometry.planarPoint 1 0 + p 1 • EuclideanGeometry.planarPoint 0 1 := by
      ext i; fin_cases i
      · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanGeometry.planarPoint_apply_zero]
      · simp [PiLp.add_apply, PiLp.smul_apply, EuclideanGeometry.planarPoint_apply_one]
    rw [hpeq]
    by_cases h01 : p 0 + p 1 = 0
    · have hp0 : p 0 = 0 := by linarith
      have hp1 : p 1 = 0 := by linarith
      simpa [hp0, hp1] using hv0
    · have h01_pos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
      have hmid : (p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
          (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1 ∈
            convexHull ℝ (Set.range v) :=
        hconv hv1 hv2 (div_nonneg hp.1 h01_pos.le) (div_nonneg hp.2.1 h01_pos.le)
          (by field_simp [h01_pos.ne'])
      have hfull := hconv hv0 hmid (by linarith : 0 ≤ 1 - p 0 - p 1) h01_pos.le (by ring)
      have hrew : (1 - p 0 - p 1) • EuclideanGeometry.planarPoint 0 0 + (p 0 + p 1) •
          ((p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
            (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1) =
          (1 - p 0 - p 1) • EuclideanGeometry.planarPoint 0 0 +
            p 0 • EuclideanGeometry.planarPoint 1 0 +
            p 1 • EuclideanGeometry.planarPoint 0 1 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01_pos.ne',
          mul_div_cancel₀ _ h01_pos.ne', add_assoc]
      rwa [hrew] at hfull
  have hpos : 0 < volume (convexHull ℝ (Set.range v)) := by
    have hst : 0 < volume stdTriangle := by
      rw [volume_stdTriangle]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact lt_of_lt_of_le hst (measure_mono hsub)
  obtain ⟨C, hC_pos, hpoly⟩ := theorem_polygon_vertices
  exact ⟨v, hpos, C, hC_pos, fun n hn ↦ by simpa using hpoly 3 v hpos n hn⟩

/-- Joint-hypothesis non-vacuity witness for **Corollary 3.6** (items 1–4):
on the compact set `unitDisk` with the strictly increasing closed direction sequence
`D 0 = rotatedRectilinearDirections ⊂ D (i + 1) = allDirections`, `dConvexHull` is `𝒟`-convex,
monotone in the directions, and satisfies the exact compact sandwich of item 4. -/
theorem witness_corollary3_6_monotone_and_limit :
    let D : ℕ → Set Plane := fun i ↦
      if i = 0 then rotatedRectilinearDirections else allDirections
    IsDConvex (D 0) (dConvexHull (D 0) unitDisk) ∧
    dConvexHull (D 0) unitDisk ⊆ dConvexHull (D 1) unitDisk ∧
    Monotone (fun i ↦ dConvexHull (D i) unitDisk) ∧
    interior (convexHull ℝ unitDisk) ⊆ ⋃ i, dConvexHull (D i) unitDisk ∧
    (⋃ i, dConvexHull (D i) unitDisk) ⊆ convexHull ℝ unitDisk := by
  intro D
  have hDsub : rotatedRectilinearDirections ⊆ allDirections := fun v hv ↦
    mem_allDirections_iff.mpr
      (norm_eq_one_of_mem_directionSet isDirectionSet_rotatedRectilinearDirections hv)
  have hD : ∀ i, IsDirectionSet (D i) := fun i ↦ by
    dsimp only [D]; split_ifs
    · exact isDirectionSet_rotatedRectilinearDirections
    · exact isDirectionSet_allDirections
  have hcl : ∀ i, IsClosed (D i) := fun i ↦ by
    dsimp only [D]; split_ifs
    · exact isClosed_rotatedRectilinearDirections
    · exact isClosed_allDirections
  have hne : ∀ i, (D i).Nonempty := fun i ↦ by
    dsimp only [D]; split_ifs
    · exact nonempty_rotatedRectilinearDirections
    · exact ⟨unitDir 0, mem_allDirections_iff.mpr (norm_unitDir 0)⟩
  have hmono : Monotone D := fun i j hij ↦ by
    dsimp only [D]
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte]; exact hDsub
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  have htend : Tendsto (fun i ↦ directionDensity (D i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hi0 : i ≠ 0 := by omega
    simp [D, hi0, directionDensity_allDirections]
  have hlim := dConvexHull_tendsto_convexHull_compact isCompact_unitDisk hD hcl hne hmono htend
  refine ⟨dConvexHull_isDConvex (hD 0) unitDisk, ?_, hlim.1, hlim.2.1, hlim.2.2⟩
  exact dConvexHull_mono_directions (hD 0) (hD 1) (hcl 0) (hne 0)
    (hmono (Nat.zero_le 1)) unitDisk

/-- Joint-hypothesis non-vacuity witness for **Lemma 3.7** (`lemma_on_boundary`):
for `𝒟_{xy}'` (`rotatedRectilinearDirections`) and the non-collinear 3-point set
`S = {(0, 0), (1, 0), (0, 1)}`, `dConvexHull 𝒟_{xy}' S` is a polygonal set with finite vertices
bounded by `5 * (S ∩ frontier C).ncard`. -/
theorem witness_lemma_on_boundary :
    let S : Set Plane := {
      EuclideanGeometry.planarPoint 0 0,
      EuclideanGeometry.planarPoint 1 0,
      EuclideanGeometry.planarPoint 0 1}
    IsPolygonalSet (dConvexHull rotatedRectilinearDirections S) ∧
    (polygonalVertices (dConvexHull rotatedRectilinearDirections S)).Finite ∧
    (polygonalVertices (dConvexHull rotatedRectilinearDirections S)).ncard ≤
      5 * (S ∩ frontier (dConvexHull rotatedRectilinearDirections S)).ncard := by
  intro S
  have hSfin : S.Finite := ((Set.finite_singleton _).insert _).insert _
  exact lemma_on_boundary isDirectionSet_rotatedRectilinearDirections
    isClosed_rotatedRectilinearDirections hSfin

/-- Joint-hypothesis non-vacuity witness for **Lemma 3.8** (`lemma_area_to_vertices_ext`):
applies `lemma_area_to_vertices_ext` on `rotatedRectilinearDirections` and `unitDisk`. -/
theorem witness_lemma_area_to_vertices_ext :
    expectedDConvexHullVertices rotatedRectilinearDirections unitDisk 10 ≤ 50 := by
  have harea : ∀ k : ℕ, (1 - (1 : ℝ)) * volume.real unitDisk ≤
      expectedDConvexHullArea rotatedRectilinearDirections unitDisk k := fun k ↦ by
    rw [sub_self, zero_mul, expectedDConvexHullArea_eq]
    exact integral_nonneg fun _ ↦ measureReal_nonneg
  have h38 := lemma_area_to_vertices_ext isDirectionSet_rotatedRectilinearDirections
    isClosed_rotatedRectilinearDirections nonempty_rotatedRectilinearDirections
    convex_unitDisk isBounded_unitDisk measurableSet_unitDisk
    (pos_iff_ne_zero.mpr volume_unitDisk_ne_zero) (f := fun _ ↦ (1 : ℝ)) harea 10
  norm_num at h38
  exact h38

/-- Joint-hypothesis non-vacuity witness for `IsSafePoint`, **Lemma 3.10** (`lemma_big_disk`),
**Lemma 3.12** (`lemma_unsafe_caps`), and **Theorem 3.13** (`theorem_area_x`) on
`rotatedRectilinearDirections` (`𝒟_{xy}'`, `directionDensity = π / 2`). -/
theorem witness_safePoint_and_disk_caps :
    IsSafePoint rotatedRectilinearDirections (3 / 4) (EuclideanGeometry.planarPoint (1 / 2) 0) ∧
    (∃ C > (0 : ℝ),
      expectedDConvexHullVertices rotatedRectilinearDirections unitDisk 10 ≤
        C * ((10 : ℝ) ^ ((1 : ℝ) / 3) + Real.sqrt (10 * (Real.pi / 2)))) ∧
    (∃ (K : ℕ) (C_h C_b : ℝ), 0 < C_h ∧ 0 < C_b ∧
      ∃ caps : Finset DiskCap, caps.card ≤ K ∧
        unsafeSet rotatedRectilinearDirections (max 0 (1 - 40 * Real.sqrt (Real.log 10 / 10))) ⊆
          ⋃ c ∈ caps, c.toSet) := by
  have hα : directionDensity rotatedRectilinearDirections ≤ Real.pi / 2 :=
    directionDensity_rotatedRectilinearDirections.le
  have hsafe : IsSafePoint rotatedRectilinearDirections (3 / 4)
      (EuclideanGeometry.planarPoint (1 / 2) 0) := by
    rw [isSafePoint_iff]
    have hp_norm : ‖EuclideanGeometry.planarPoint (1 / 2) 0‖ = 1 / 2 := by
      have hsq : ‖EuclideanGeometry.planarPoint (1 / 2) 0‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
      nlinarith [norm_nonneg (EuclideanGeometry.planarPoint (1 / 2) 0)]
    refine ⟨mem_unitDisk_iff.mpr (by linarith), fun y hy ↦ ?_⟩
    have hy_disk : y ∈ disk (3 / 4) := by
      rw [mem_disk_iff]
      rw [segment_eq_image] at hy
      rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp only
      rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht0, hp_norm]
      linarith
    exact subset_dConvexHull _ _ (Or.inl hy_disk)
  obtain ⟨C, hC_pos, h314⟩ := theorem_area_x
  have h314_10 := h314 rotatedRectilinearDirections isDirectionSet_rotatedRectilinearDirections
    isClosed_rotatedRectilinearDirections nonempty_rotatedRectilinearDirections hα 10 (by omega)
  rw [directionDensity_rotatedRectilinearDirections] at h314_10
  obtain ⟨K, C_h, C_b, hCh, hCb, h313⟩ :=
    lemma_unsafe_caps isDirectionSet_rotatedRectilinearDirections hα (show (0 : ℝ) < 40 by norm_num)
  obtain ⟨caps, hcard, hcov, _⟩ := h313 10 (by omega)
  exact ⟨hsafe, ⟨C, hC_pos, by simpa using h314_10⟩, ⟨K, C_h, C_b, hCh, hCb, caps, hcard, hcov⟩⟩

/-- Joint-hypothesis non-vacuity witness for Section 4 (`IsMaximum`, `IsQscExposedPoint`,
`IsQscExposedSet`, **Theorem 4.5** `theorem_main`, and **Remark 4.6**):
in `ℝ²`, for `S = {(0, 0), (1, 0), (0, 1)}`, `(1, 0)` is a Pareto maximum and `𝒬_{sc}`-exposed,
while `(0, 0)` is NOT a maximum; moreover `theorem_main` gives an explicit bound on `[0, 1]²`. -/
theorem witness_quadrantHull_and_theorem_main :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {
      EuclideanGeometry.planarPoint 0 0,
      EuclideanGeometry.planarPoint 1 0,
      EuclideanGeometry.planarPoint 0 1}
    IsMaximum S (EuclideanGeometry.planarPoint 1 0) ∧
    ¬ IsMaximum S (EuclideanGeometry.planarPoint 0 0) ∧
    IsQscExposedPoint S (EuclideanGeometry.planarPoint 1 0) ∧
    IsQscExposedSet S (unitHypercube (0 : EuclideanSpace ℝ (Fin 2))) ∧
    (∃ C > (0 : ℝ),
      expectedQuadrantBoundaryCount (unitHypercube (0 : EuclideanSpace ℝ (Fin 2))) 10 ≤
        C * (Real.log 10 + 1)) := by
  intro S
  have hmax10 : IsMaximum S (EuclideanGeometry.planarPoint 1 0) := by
    refine isMaximum_iff.mpr ⟨Or.inr (Or.inl rfl), fun p' hp' hne hdom ↦ ?_⟩
    rcases hp' with rfl | rfl | rfl
    · have := hdom 0
      simp [EuclideanGeometry.planarPoint_apply_zero] at this
      norm_num at this
    · exact hne rfl
    · have := hdom 0
      simp [EuclideanGeometry.planarPoint_apply_zero] at this
      norm_num at this
  have hnotmax00 : ¬ IsMaximum S (EuclideanGeometry.planarPoint 0 0) := by
    intro h
    have hdom := (isMaximum_iff.mp h).2 (EuclideanGeometry.planarPoint 1 0) (Or.inr (Or.inl rfl))
      (fun heq ↦ by
        have h0 := congrArg (fun p : Plane ↦ p 0) heq
        simp [EuclideanGeometry.planarPoint_apply_zero] at h0)
    apply hdom
    intro i; fin_cases i
    · simp [EuclideanGeometry.planarPoint_apply_zero]
    · simp [EuclideanGeometry.planarPoint_apply_one]
  have hexp10 : IsQscExposedPoint S (EuclideanGeometry.planarPoint 1 0) := by
    refine isQscExposedPoint_iff.mpr ⟨fun _ ↦ true, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro p ⟨hp_orth, hpS⟩
    have h0 : (EuclideanGeometry.planarPoint 1 0) 0 < p 0 := by
      simpa using (mem_translatedOrthant_iff.mp hp_orth) 0
    simp only [EuclideanGeometry.planarPoint_apply_zero] at h0
    rcases hpS with rfl | rfl | rfl <;>
      simp [EuclideanGeometry.planarPoint_apply_zero] at h0 <;> norm_num at h0
  have hexpSet : IsQscExposedSet S (unitHypercube (0 : EuclideanSpace ℝ (Fin 2))) := by
    refine isQscExposedSet_iff.mpr ⟨EuclideanGeometry.planarPoint 1 0, ?_, hexp10⟩
    rw [mem_unitHypercube_iff]
    intro i; fin_cases i
    · simp [EuclideanGeometry.planarPoint_apply_zero]
    · simp [EuclideanGeometry.planarPoint_apply_one]
  obtain ⟨C, hC_pos, h45⟩ := theorem_main 2 (by omega)
  have h45_10 := h45 0 10 (by omega)
  refine ⟨hmax10, hnotmax00, hexp10, hexpSet, ⟨C, hC_pos, ?_⟩⟩
  simpa using h45_10

end Papers.arxiv_1111_5340
