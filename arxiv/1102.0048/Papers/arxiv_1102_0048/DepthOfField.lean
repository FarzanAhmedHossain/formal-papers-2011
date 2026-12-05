module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1102_0048.CameraGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Depth of Field Region, Homothety Derivation, and Tilt-Only f-Number

Circle-of-confusion cone geometry defining the 3D depth of field region on
`EuclideanSpace ℝ (Fin 3)`, the homothety derivation on parallel-to-lens planes in Appendix A.1
yielding the harmonic-mean and f-number relations, direction independence of the focal-distance
ratio, and the closed-form f-number formulas for tilt-only (`φ = 0`), zero-tilt (`θ = 0`),
and Merklinger's hyperfocal approximation.

## Main declarations

* Depth of field region and approximate cone-plane intersection:
  `Papers.arxiv_1102_0048.ViewCamera.pupilDisk`, `Papers.arxiv_1102_0048.ViewCamera.rayCone`,
  `Papers.arxiv_1102_0048.ViewCamera.inDepthOfFieldRegion`,
  `Papers.arxiv_1102_0048.ViewCamera.conjugateFocusPlane_mem_inDepthOfFieldRegion`,
  `Papers.arxiv_1102_0048.ViewCamera.parallelLensPlane`,
  `Papers.arxiv_1102_0048.ViewCamera.parallelLensPlane_inter_rayCone_pupilDisk`,
  `Papers.arxiv_1102_0048.ViewCamera.diam_parallelLensPlane_inter_rayCone_pupilDisk`,
  `Papers.arxiv_1102_0048.ViewCamera.diam_parallelLensPlane_inter_rayCone_le_iff`,
  `Papers.arxiv_1102_0048.ViewCamera.directrix_segment_mem_parallel_sensorPlanes`,
  `Papers.arxiv_1102_0048.ViewCamera.parallelLensPlane_inter_rayCone_le_iff_mem_conjugateWedge`.
* Similar-triangles identities and direction independence:
  `Papers.arxiv_1102_0048.ViewCamera.harmonic_mean_of_similar_triangles`,
  `Papers.arxiv_1102_0048.ViewCamera.dof_fnumber_le_upper_bound`,
  `Papers.arxiv_1102_0048.ViewCamera.dof_ratio_direction_independent`,
  `Papers.arxiv_1102_0048.ViewCamera.signedDist_origin_sensorPlane`.
* Tilt-only (`φ = 0`) and zero-tilt (`θ = 0`) closed-form f-numbers:
  `Papers.arxiv_1102_0048.ViewCamera.nS0`, `Papers.arxiv_1102_0048.ViewCamera.lensNormal2D`,
  `Papers.arxiv_1102_0048.ViewCamera.hingePoint2D`,
  `Papers.arxiv_1102_0048.ViewCamera.hingePoint2D_eq_minNorm`,
  `Papers.arxiv_1102_0048.ViewCamera.hingePoint2D_mem_hingeLine`,
  `Papers.arxiv_1102_0048.ViewCamera.sfpNormal2D`,
  `Papers.arxiv_1102_0048.ViewCamera.sensorPlaneZ2D`,
  `Papers.arxiv_1102_0048.ViewCamera.algo1_step3_4_2D`,
  `Papers.arxiv_1102_0048.ViewCamera.tiltOnly_slope_bounds_of_constraints`,
  `Papers.arxiv_1102_0048.ViewCamera.frontFocalPlane_strict_iff_slope`,
  `Papers.arxiv_1102_0048.ViewCamera.fNumber2D`,
  `Papers.arxiv_1102_0048.ViewCamera.fNumber2D_eq_abs_ratio`,
  `Papers.arxiv_1102_0048.ViewCamera.fNumberZero`,
  `Papers.arxiv_1102_0048.ViewCamera.thinLensConjugate_nS0_z`,
  `Papers.arxiv_1102_0048.ViewCamera.fNumberZero_eq_thinLens_ratio`,
  `Papers.arxiv_1102_0048.ViewCamera.paperFNumberZero`,
  `Papers.arxiv_1102_0048.ViewCamera.paperFNumberZero_neg`,
  `Papers.arxiv_1102_0048.ViewCamera.paperFNumberZero_counterexample`.
* Merklinger's hyperfocal approximation:
  `Papers.arxiv_1102_0048.ViewCamera.approxFNumber2D`,
  `Papers.arxiv_1102_0048.ViewCamera.hyperfocalDist`,
  `Papers.arxiv_1102_0048.ViewCamera.merklinger_approx_eq`,
  `Papers.arxiv_1102_0048.ViewCamera.fNumber2D_div_approxFNumber2D`,
  `Papers.arxiv_1102_0048.ViewCamera.approxFNumber2D_eq_first_order`.

## Source correspondence

* Section 3.2, Definition 1, Eqs. (5)–(7), and Remark 2 (`egpaper_for_review.tex`, lines 305–342):
  circle-of-confusion cone depth-of-field region `inDepthOfFieldRegion`, similar-triangles
  identities `harmonic_mean_of_similar_triangles`, and direction independence
  `dof_ratio_direction_independent` / `signedDist_origin_sensorPlane`.
* Section 3.3 and Section 3.3.1, Eqs. (8)–(10), Remark 3 (lines 347–417), and Section 3.3.2,
  Remark 6, Eq. (16) (lines 462–473): upper bound `dof_fnumber_le_upper_bound`, tilt-only geometry
  `hingePoint2D_eq_minNorm` and `algo1_step3_4_2D`, closed-form f-number `fNumber2D_eq_abs_ratio`,
  zero-tilt parallel-planes formula `fNumberZero_eq_thinLens_ratio`, and Merklinger's approximation
  `approxFNumber2D`.
* Appendix A.1, Eq. (23) (lines 815–836): homothety locus derivation
  `parallelLensPlane_inter_rayCone_pupilDisk` through
  `directrix_segment_mem_parallel_sensorPlanes`.
* Appendix A.4, Eq. (27) (lines 883–915): hyperfocal derivation
  `merklinger_approx_eq` and first-order asymptotics `approxFNumber2D_eq_first_order`.

## Formalization notes

* In Section 3.3.1 (`egpaper_for_review.tex`, lines 413–416), the zero-tilt formula for
  `N_0(z_1, z_2)` prints the denominator as `1 / z_1 + 1 / z_2 - 2 / f` while taking the
  absolute value only on the numerator `|1 / z_2 - 1 / z_1|`. Because both object planes lie
  in front of the front focal plane (`f < z_1` and `f < z_2`), this denominator is strictly
  negative, making `paperFNumberZero` negative whenever `z_1 ≠ z_2`
  (`paperFNumberZero_neg`, witnessed at `f = 0.05`, `c = 3e-5`, `z_1 = 1.5`, `z_2 = 1` by
  `paperFNumberZero_counterexample`). The repaired formula `fNumberZero` uses the negated
  denominator `2 / f - 1 / z_1 - 1 / z_2` (consistent with the `\theta = 0` limit of the
  conjugation denominator in Appendix A.3).
* In Section 3.3.1 (`egpaper_for_review.tex`, line 394), the displayed equation for the sensor
  planes `SP_i = {X | X_3 = t_i}` prints the label `SFP_i` instead of `SP_i`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera

open scoped RealInnerProductSpace Topology

/-! ### Section 3.2 & Appendix A.1 — Depth of field region and homothety -/

section DepthOfFieldRegion

/-- Circular lens entrance pupil disk in the lens plane `LP` centered at `L = 0` with diameter
`f / N` (radius `f / (2 * N)`). -/
def pupilDisk (f N : ℝ) (nL : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { P | P ∈ lensPlane nL ∧ ‖P‖ ≤ f / (2 * N) }

/-- Definitional unfolding of `pupilDisk`. -/
theorem pupilDisk_def (f N : ℝ) (nL : EuclideanSpace ℝ (Fin 3)) :
    pupilDisk f N nL = { P | P ∈ lensPlane nL ∧ ‖P‖ ≤ f / (2 * N) } := rfl

@[simp]
theorem mem_pupilDisk_iff {f N : ℝ} {nL P : EuclideanSpace ℝ (Fin 3)} :
    P ∈ pupilDisk f N nL ↔ P ∈ lensPlane nL ∧ ‖P‖ ≤ f / (2 * N) := Iff.rfl

/-- Full double ray cone with vertex `A` generated by all affine lines through `A` and points of
`base`. -/
def rayCone (A : EuclideanSpace ℝ (Fin 3)) (base : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { Q | ∃ P ∈ base, ∃ t : ℝ, Q = A + t • (P - A) }

/-- Definitional unfolding of `rayCone`. -/
theorem rayCone_def (A : EuclideanSpace ℝ (Fin 3)) (base : Set (EuclideanSpace ℝ (Fin 3))) :
    rayCone A base = { Q | ∃ P ∈ base, ∃ t : ℝ, Q = A + t • (P - A) } := rfl

@[simp]
theorem mem_rayCone_iff {A Q : EuclideanSpace ℝ (Fin 3)}
    {base : Set (EuclideanSpace ℝ (Fin 3))} :
    Q ∈ rayCone A base ↔ ∃ P ∈ base, ∃ t : ℝ, Q = A + t • (P - A) := Iff.rfl

/-- The base of a ray cone is contained in the cone. -/
theorem subset_rayCone (A : EuclideanSpace ℝ (Fin 3)) (base : Set (EuclideanSpace ℝ (Fin 3))) :
    base ⊆ rayCone A base := by
  intro P hP
  refine ⟨P, hP, 1, ?_⟩
  rw [one_smul, add_sub_cancel]

/-- The vertex of a ray cone belongs to the cone whenever the base is nonempty. -/
theorem vertex_mem_rayCone {A : EuclideanSpace ℝ (Fin 3)}
    {base : Set (EuclideanSpace ℝ (Fin 3))} (hbase : base.Nonempty) :
    A ∈ rayCone A base := by
  rcases hbase with ⟨P, hP⟩
  exact ⟨P, hP, 0, by rw [zero_smul, add_zero]⟩

/-- A 3D point `X` (not on the front focal plane `⟨X, n_L⟩ = f`) lies in the depth of field
region for circle of confusion diameter `c` and f-number `N` if the intersection of `SP` with
the circle-of-confusion cone `rayCone (thinLensConjugate f n_L X) (pupilDisk f N n_L)` is bounded
and has metric diameter at most `c`. -/
def inDepthOfFieldRegion (f N c : ℝ) (S nS nL X : EuclideanSpace ℝ (Fin 3)) : Prop :=
  inner ℝ X nL ≠ f ∧
    Bornology.IsBounded
      (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ∧
    Metric.diam (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ≤ c

/-- Definitional unfolding of `inDepthOfFieldRegion`. -/
theorem inDepthOfFieldRegion_def (f N c : ℝ) (S nS nL X : EuclideanSpace ℝ (Fin 3)) :
    inDepthOfFieldRegion f N c S nS nL X =
      (inner ℝ X nL ≠ f ∧
        Bornology.IsBounded
          (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ∧
        Metric.diam (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ≤
          c) := rfl

@[simp]
theorem inDepthOfFieldRegion_iff {f N c : ℝ} {S nS nL X : EuclideanSpace ℝ (Fin 3)} :
    inDepthOfFieldRegion f N c S nS nL X ↔
      inner ℝ X nL ≠ f ∧
        Bornology.IsBounded
          (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ∧
        Metric.diam (sensorPlane S nS ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ≤
          c := Iff.rfl

/-- Any point on the conjugate sharp-focus plane (away from the front focal plane) lies in the
depth of field region whenever the pupil disk does not meet the sensor plane and `0 ≤ f / (2 * N)`
and `0 ≤ c`. -/
theorem conjugateFocusPlane_mem_inDepthOfFieldRegion {f N c : ℝ}
    {S nS nL X : EuclideanSpace ℝ (Fin 3)}
    (hfN : 0 ≤ f / (2 * N)) (hc : 0 ≤ c) (hffp : inner ℝ X nL ≠ f)
    (hX : X ∈ conjugateFocusPlane f S nS nL)
    (hdisj : Disjoint (pupilDisk f N nL) (sensorPlane S nS)) :
    inDepthOfFieldRegion f N c S nS nL X := by
  refine ⟨hffp, ?_⟩
  set A := thinLensConjugate f nL X
  have hA : A ∈ sensorPlane S nS := (thinLensConjugate_mem_sensorPlane_iff hffp).mpr hX
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ pupilDisk f N nL := by
    refine ⟨?_, ?_⟩
    · rw [mem_lensPlane_iff, inner_zero_left]
    · rw [norm_zero]
      exact hfN
  have hinter : sensorPlane S nS ∩ rayCone A (pupilDisk f N nL) = {A} := by
    ext Q
    simp only [Set.mem_inter_iff, mem_rayCone_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hQ, P, hP, t, rfl⟩
      have hPnot : P ∉ sensorPlane S nS := Set.disjoint_left.mp hdisj hP
      rw [mem_sensorPlane_iff] at hA hQ hPnot
      have ht : t = 0 := by
        have hlin : inner ℝ (A - S) nS + t * inner ℝ (P - A) nS = 0 := by
          have hrew : A + t • (P - A) - S = (A - S) + t • (P - A) := by abel
          rw [hrew, inner_add_left, real_inner_smul_left] at hQ
          exact hQ
        rw [hA, zero_add] at hlin
        have hPA : inner ℝ (P - A) nS ≠ 0 := by
          have hsub : inner ℝ (P - A) nS = inner ℝ (P - S) nS - inner ℝ (A - S) nS := by
            rw [inner_sub_left, inner_sub_left, inner_sub_left]
            ring
          rw [hsub, hA, sub_zero]
          exact hPnot
        exact (mul_eq_zero.mp hlin).resolve_right hPA
      rw [ht, zero_smul, add_zero]
    · rintro rfl
      exact ⟨hA, vertex_mem_rayCone ⟨0, h0⟩⟩
  rw [hinter]
  refine ⟨Bornology.isBounded_singleton, ?_⟩
  rw [Metric.diam_singleton]
  exact hc

/-- Plane through `A` parallel to the lens plane `LP`: `{ Q | ⟨Q - A, n_L⟩ = 0 }`. -/
def parallelLensPlane (A nL : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { Q | inner ℝ (Q - A) nL = 0 }

/-- Definitional unfolding of `parallelLensPlane`. -/
theorem parallelLensPlane_def (A nL : EuclideanSpace ℝ (Fin 3)) :
    parallelLensPlane A nL = { Q | inner ℝ (Q - A) nL = 0 } := rfl

@[simp]
theorem mem_parallelLensPlane_iff {A nL Q : EuclideanSpace ℝ (Fin 3)} :
    Q ∈ parallelLensPlane A nL ↔ inner ℝ (Q - A) nL = 0 := Iff.rfl

/-- Exact homothety characterization in Appendix A.1: for a cone with vertex `s • A` (`s ≠ 0`) on
the directrix through `0` and `A` (`⟨A, n_L⟩ ≠ 0`) and base `pupilDisk f N n_L`, the intersection
with the plane through `A` parallel to `LP` is the disk centered at `A` of radius
`|(1 - s) / s| * (f / (2 * N))`. -/
theorem parallelLensPlane_inter_rayCone_pupilDisk {f N s : ℝ}
    {A nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 ≤ f) (hN : 0 < N) (hs : s ≠ 0) (hAnL : inner ℝ A nL ≠ 0) :
    parallelLensPlane A nL ∩ rayCone (s • A) (pupilDisk f N nL) =
      { Q | Q ∈ parallelLensPlane A nL ∧ ‖Q - A‖ ≤ |(1 - s) / s| * (f / (2 * N)) } := by
  ext Q
  simp only [Set.mem_inter_iff, mem_parallelLensPlane_iff, mem_rayCone_iff, mem_pupilDisk_iff,
    mem_lensPlane_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hQ, P, ⟨hP_LP, hP_norm⟩, t, rfl⟩
    refine ⟨hQ, ?_⟩
    have ht_eq : s * (1 - t) - 1 = 0 := by
      have hlin : inner ℝ (s • A + t • (P - s • A) - A) nL =
          (s * (1 - t) - 1) * inner ℝ A nL := by
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_left, real_inner_smul_left, hP_LP]
        ring
      rw [hQ] at hlin
      exact (mul_eq_zero.mp hlin.symm).resolve_right hAnL
    have ht : t = (s - 1) / s := by
      rw [eq_div_iff hs]
      linarith
    have hdiff : s • A + t • (P - s • A) - A = ((s - 1) / s) • P := by
      rw [ht, smul_sub, smul_smul, div_mul_cancel₀ _ hs, sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have habs : |(s - 1) / s| = |(1 - s) / s| := by
      rw [show (s - 1) / s = -((1 - s) / s) by ring, abs_neg]
    rw [habs]
    exact mul_le_mul_of_nonneg_left hP_norm (abs_nonneg _)
  · rintro ⟨hQ, hnorm⟩
    refine ⟨hQ, ?_⟩
    by_cases hs1 : s = 1
    · have hQA : Q = A := by
        rw [hs1, sub_self, zero_div, abs_zero, zero_mul] at hnorm
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
      refine ⟨0, ⟨inner_zero_left nL, ?_⟩, 0, ?_⟩
      · rw [norm_zero]
        exact div_nonneg hf (mul_nonneg zero_le_two hN.le)
      · rw [hs1, one_smul, zero_smul, add_zero, hQA]
    · have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      refine ⟨(s / (s - 1)) • (Q - A), ⟨?_, ?_⟩, (s - 1) / s, ?_⟩
      · rw [real_inner_smul_left, hQ, mul_zero]
      · rw [norm_smul, Real.norm_eq_abs]
        calc
          |s / (s - 1)| * ‖Q - A‖
              ≤ |s / (s - 1)| * (|(1 - s) / s| * (f / (2 * N))) :=
            mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
          _ = (|s / (s - 1)| * |(1 - s) / s|) * (f / (2 * N)) := by ring
          _ = 1 * (f / (2 * N)) := by
            rw [← abs_mul, show s / (s - 1) * ((1 - s) / s) = -1 by
              field_simp [hs, hs1']
              ring, abs_neg, abs_one]
          _ = f / (2 * N) := one_mul _
      · rw [smul_sub, smul_smul, smul_smul,
          show (s - 1) / s * (s / (s - 1)) = 1 by field_simp [hs, hs1'],
          div_mul_cancel₀ _ hs, one_smul, sub_smul, one_smul]
        abel

private lemma exists_unit_orth (n : EuclideanSpace ℝ (Fin 3)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), inner ℝ u n = 0 ∧ ‖u‖ = 1 := by
  by_cases h01 : n 0 = 0 ∧ n 1 = 0
  · refine ⟨vec3 1 0 0, ?_, ?_⟩
    · rw [inner_euclid3]
      simp [h01.1, h01.2]
    · have hsq : ‖vec3 1 0 0‖ ^ 2 = 1 := by
        rw [norm_vec3_sq]
        ring
      nlinarith [norm_nonneg (vec3 1 0 0)]
  · set v : EuclideanSpace ℝ (Fin 3) := vec3 (-n 1) (n 0) 0
    have hv_sq : 0 < ‖v‖ ^ 2 := by
      rw [norm_vec3_sq]
      rcases not_and_or.mp h01 with h0 | h1
      · have hsq : 0 < (n 0) ^ 2 := sq_pos_of_ne_zero h0
        positivity
      · have hsq : 0 < (-n 1) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr h1)
        positivity
    have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [real_inner_smul_left, inner_euclid3]
      dsimp only [v]
      rw [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
      ring
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

/-- Boundedness of the intersection of `parallelLensPlane A n_L` with
`rayCone (s • A) (pupilDisk f N n_L)` whenever `0 ≤ f`, `0 < N`, `s ≠ 0`, and `⟨A, n_L⟩ ≠ 0`. -/
theorem isBounded_parallelLensPlane_inter_rayCone_pupilDisk {f N s : ℝ}
    {A nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 ≤ f) (hN : 0 < N) (hs : s ≠ 0) (hAnL : inner ℝ A nL ≠ 0) :
    Bornology.IsBounded (parallelLensPlane A nL ∩ rayCone (s • A) (pupilDisk f N nL)) := by
  rw [parallelLensPlane_inter_rayCone_pupilDisk hf hN hs hAnL]
  exact Metric.isBounded_closedBall.subset fun _ hQ ↦ Metric.mem_closedBall.mpr
    (by rw [dist_eq_norm]; exact hQ.2)

/-- Diameter of the approximate intersection disk of `parallelLensPlane A n_L` with
`rayCone (s • A) (pupilDisk f N n_L)` equals `|1 - 1 / s| * (f / N)` whenever `0 < f`, `0 < N`,
`s ≠ 0`, and `⟨A, n_L⟩ ≠ 0`. -/
theorem diam_parallelLensPlane_inter_rayCone_pupilDisk {f N s : ℝ}
    {A nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hN : 0 < N) (hs : s ≠ 0) (hAnL : inner ℝ A nL ≠ 0) :
    Metric.diam (parallelLensPlane A nL ∩ rayCone (s • A) (pupilDisk f N nL)) =
      |1 - 1 / s| * (f / N) := by
  set R : ℝ := |(1 - s) / s| * (f / (2 * N))
  have hR_nonneg : 0 ≤ R := by positivity
  have hset : parallelLensPlane A nL ∩ rayCone (s • A) (pupilDisk f N nL) =
      { Q | Q ∈ parallelLensPlane A nL ∧ ‖Q - A‖ ≤ R } :=
    parallelLensPlane_inter_rayCone_pupilDisk hf.le hN hs hAnL
  set D : Set (EuclideanSpace ℝ (Fin 3)) := { Q | Q ∈ parallelLensPlane A nL ∧ ‖Q - A‖ ≤ R }
  have hsub : D ⊆ Metric.closedBall A R := by
    intro Q hQ
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hQ.2
  have hbdd : Bornology.IsBounded D := Metric.isBounded_closedBall.subset hsub
  have hle : Metric.diam D ≤ 2 * R := Metric.diam_le_of_subset_closedBall hR_nonneg hsub
  obtain ⟨u, hu_orth, hu_norm⟩ := exists_unit_orth nL
  have hQ₁ : A + R • u ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_parallelLensPlane_iff, add_sub_cancel_left, real_inner_smul_left, hu_orth, mul_zero]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_nonneg, hu_norm,
        mul_one]
  have hQ₂ : A - R • u ∈ D := by
    refine ⟨?_, ?_⟩
    · rw [mem_parallelLensPlane_iff, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left,
        hu_orth, mul_zero, neg_zero]
    · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_nonneg,
        hu_norm, mul_one]
  have hdist : dist (A + R • u) (A - R • u) = 2 * R := by
    rw [dist_eq_norm, show A + R • u - (A - R • u) = (2 * R) • u by rw [two_mul, add_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg zero_le_two hR_nonneg), hu_norm,
      mul_one]
  have hge : 2 * R ≤ Metric.diam D := by
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hbdd hQ₁ hQ₂
  have hdiam : Metric.diam D = 2 * R := le_antisymm hle hge
  rw [hset, hdiam]
  have habs : |(1 - s) / s| = |1 - 1 / s| := by
    rw [show (1 - s) / s = -(1 - 1 / s) by field_simp [hs]; ring, abs_neg]
  dsimp only [R]
  rw [habs]
  ring

/-- For `r = N * c / f ∈ (0, 1)`, the approximate cone-plane intersection has diameter at most `c`
if and only if the directrix parameter `s` lies in `[1 / (1 + r), 1 / (1 - r)]`. -/
theorem diam_parallelLensPlane_inter_rayCone_le_iff {f N c s : ℝ}
    {A nL : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hN : 0 < N) (hc : 0 < c)
    (hs : s ≠ 0) (hAnL : inner ℝ A nL ≠ 0) (hr : N * c / f < 1) :
    Metric.diam (parallelLensPlane A nL ∩ rayCone (s • A) (pupilDisk f N nL)) ≤ c ↔
      s ∈ Set.Icc (1 / (1 + N * c / f)) (1 / (1 - N * c / f)) := by
  rw [diam_parallelLensPlane_inter_rayCone_pupilDisk hf hN hs hAnL]
  set r : ℝ := N * c / f
  have hr_pos : 0 < r := by positivity
  have h1pr : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have hfN : 0 < f / N := by positivity
  have hstep : |1 - 1 / s| * (f / N) ≤ c ↔ |1 - 1 / s| ≤ r := by
    have hmul : c = r * (f / N) := by
      dsimp only [r]
      field_simp [hf.ne', hN.ne']
    nth_rw 1 [hmul]
    exact mul_le_mul_iff_left₀ hfN
  rw [hstep, Set.mem_Icc]
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · constructor
    · intro hle
      have hgt : 1 < 1 - 1 / s := by
        have hinv : 1 / s < 0 := div_neg_of_pos_of_neg one_pos hs_neg
        linarith
      have hcontra : r < |1 - 1 / s| := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact absurd hle (not_le_of_gt hcontra)
    · intro hs_mem
      have hpos_lo : 0 < 1 / (1 + r) := by positivity
      linarith [hs_mem.1]
  · rw [abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : 1 - r ≤ 1 / s := by linarith
      have h2 : 1 / s ≤ 1 + r := by linarith
      constructor
      · rw [div_le_iff₀ h1pr]
        have hmul := mul_le_mul_of_nonneg_right h2 hs_pos.le
        rw [div_mul_cancel₀ _ hs_pos.ne'] at hmul
        linarith
      · rw [le_div_iff₀ h1mr]
        have hmul := mul_le_mul_of_nonneg_right h1 hs_pos.le
        rw [div_mul_cancel₀ _ hs_pos.ne'] at hmul
        linarith
    · rintro ⟨hs_lo, hs_hi⟩
      have h1 : 1 - r ≤ 1 / s := by
        rw [le_div_iff₀ hs_pos]
        rw [le_div_iff₀ h1mr] at hs_hi
        linarith
      have h2 : 1 / s ≤ 1 + r := by
        rw [div_le_iff₀ hs_pos]
        rw [div_le_iff₀ h1pr] at hs_lo
        linarith
      constructor <;> linarith

/-- When the sensor plane `sensorPlane S n_L` is parallel to `LP` (`S = A`,
`thinLensConjugate f n_L X = s • A`), `inDepthOfFieldRegion f N c A n_L n_L X` holds if and only
if `s ∈ [1 / (1 + N c / f), 1 / (1 - N c / f)]`. -/
theorem parallel_sensor_inDepthOfFieldRegion_iff {f N c s : ℝ}
    {A nL X : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hN : 0 < N) (hc : 0 < c)
    (hs : s ≠ 0) (hAnL : inner ℝ A nL ≠ 0) (hr : N * c / f < 1)
    (hffp : inner ℝ X nL ≠ f) (hconj : thinLensConjugate f nL X = s • A) :
    inDepthOfFieldRegion f N c A nL nL X ↔
      s ∈ Set.Icc (1 / (1 + N * c / f)) (1 / (1 - N * c / f)) := by
  have hpl : sensorPlane A nL = parallelLensPlane A nL := rfl
  rw [inDepthOfFieldRegion_iff, hconj, hpl]
  exact ⟨fun ⟨_, _, hdiam⟩ ↦ (diam_parallelLensPlane_inter_rayCone_le_iff hf hN hc hs hAnL hr).mp
      hdiam,
    fun hs_mem ↦ ⟨hffp,
      isBounded_parallelLensPlane_inter_rayCone_pupilDisk hf.le hN hs hAnL,
      (diam_parallelLensPlane_inter_rayCone_le_iff hf hN hc hs hAnL hr).mpr hs_mem⟩⟩

/-- Locus on two parallel sensor planes (Appendix A.1): if `A` lies on `SP = sensorPlane S n_S`
and `0 < r < 1`, then the limiting cone vertices `A₂ = (1 / (1 + r)) • A` and
`A₁ = (1 / (1 - r)) • A` lie on the two parallel planes `sensorPlane ((1 / (1 + r)) • S) n_S` and
`sensorPlane ((1 / (1 - r)) • S) n_S` independent of `A`, and every point `s • A` with
`s ∈ [1 / (1 + r), 1 / (1 - r)]` lies on the segment `[A₂, A₁]`. -/
theorem directrix_segment_mem_parallel_sensorPlanes {r : ℝ}
    {S nS A : EuclideanSpace ℝ (Fin 3)}
    (hr0 : 0 < r) (hr1 : r < 1) (hA : A ∈ sensorPlane S nS) :
    (1 / (1 - r)) • A ∈ sensorPlane ((1 / (1 - r)) • S) nS ∧
    (1 / (1 + r)) • A ∈ sensorPlane ((1 / (1 + r)) • S) nS ∧
    ∀ s ∈ Set.Icc (1 / (1 + r)) (1 / (1 - r)),
      s • A ∈ segment ℝ ((1 / (1 + r)) • A) ((1 / (1 - r)) • A) := by
  rw [mem_sensorPlane_iff] at hA
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_sensorPlane_iff, ← smul_sub, real_inner_smul_left, hA, mul_zero]
  · rw [mem_sensorPlane_iff, ← smul_sub, real_inner_smul_left, hA, mul_zero]
  · intro s hs
    rw [segment_eq_image]
    set s₂ : ℝ := 1 / (1 + r)
    set s₁ : ℝ := 1 / (1 - r)
    have h1pr : 0 < 1 + r := by linarith
    have h1mr : 0 < 1 - r := by linarith
    have hs_diff : 0 < s₁ - s₂ := by
      dsimp only [s₁, s₂]
      rw [sub_pos, div_lt_div_iff₀ h1pr h1mr]
      linarith
    set t : ℝ := (s - s₂) / (s₁ - s₂)
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hs.1) hs_diff.le
    · rw [div_le_one hs_diff]
      linarith [hs.2]
    · dsimp only
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp only [t]
      field_simp [hs_diff.ne']
      ring

/-- Tilted-sensor approximate depth-of-field wedge (Section 3.2 & Appendix A.1): for a point `X`
in front of `FFP` (`f < ⟨X, n_L⟩`) whose conjugate `thinLensConjugate f n_L X = s • A` lies on
the directrix of `A ∈ sensorPlane S n_S` (with `⟨S, n_S⟩ < 0`, `s ≠ 0`, `⟨A, n_L⟩ ≠ 0`, and
`r = N * c / f < 1`), the approximate blur disk in `parallelLensPlane A n_L` has diameter at most
`c` if and only if `X` lies in the wedge bounded by
`conjugateFocusPlane f ((1 / (1 + r)) • S) n_S n_L` and
`conjugateFocusPlane f ((1 / (1 - r)) • S) n_S n_L`. -/
theorem parallelLensPlane_inter_rayCone_le_iff_mem_conjugateWedge {f N c s : ℝ}
    {S nS nL A X : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hN : 0 < N) (hc : 0 < c) (hr : N * c / f < 1)
    (hS : inner ℝ S nS < 0) (hA : A ∈ sensorPlane S nS) (hAnL : inner ℝ A nL ≠ 0)
    (hs : s ≠ 0) (hXffp : f < inner ℝ X nL)
    (hconj : thinLensConjugate f nL X = s • A) :
    Metric.diam
        (parallelLensPlane A nL ∩ rayCone (thinLensConjugate f nL X) (pupilDisk f N nL)) ≤ c ↔
      0 ≤ f * inner ℝ X nS +
          inner ℝ ((1 / (1 + N * c / f)) • S) nS * (inner ℝ X nL - f) ∧
        f * inner ℝ X nS +
          inner ℝ ((1 / (1 - N * c / f)) • S) nS * (inner ℝ X nL - f) ≤ 0 := by
  rw [hconj, diam_parallelLensPlane_inter_rayCone_le_iff hf hN hc hs hAnL hr, Set.mem_Icc]
  rw [mem_sensorPlane_iff, inner_sub_left, sub_eq_zero] at hA
  have hXnL_sub : inner ℝ X nL - f > 0 := sub_pos.mpr hXffp
  have hf_sub : f - inner ℝ X nL ≠ 0 := sub_ne_zero.mpr hXffp.ne
  have hs_rel : s * inner ℝ S nS = f * inner ℝ X nS / (f - inner ℝ X nL) := by
    have hdot := congrArg (fun v ↦ inner ℝ v nS) hconj
    rw [thinLensConjugate_def, real_inner_smul_left, real_inner_smul_left, hA] at hdot
    rw [← hdot]
    ring
  have hid : ∀ k : ℝ,
      f * inner ℝ X nS + inner ℝ (k • S) nS * (inner ℝ X nL - f) =
        (k - s) * (inner ℝ S nS * (inner ℝ X nL - f)) := fun k ↦ by
    rw [real_inner_smul_left]
    have hmul : s * inner ℝ S nS * (inner ℝ X nL - f) = -(f * inner ℝ X nS) := by
      rw [hs_rel]
      field_simp [hf_sub]
      ring
    linarith
  have hneg_prod : inner ℝ S nS * (inner ℝ X nL - f) < 0 := mul_neg_of_neg_of_pos hS hXnL_sub
  rw [hid (1 / (1 + N * c / f)), hid (1 / (1 - N * c / f))]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlo) hneg_prod.le,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhi) hneg_prod.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonneg_left h1 hneg_prod),
      sub_nonneg.mp (nonneg_of_mul_nonpos_left h2 hneg_prod)⟩

/-- Similar-triangles equations in Appendix A.1: if `p, p₁, p₂ > 0` satisfy
`(p₁ - p) / p₁ = r` and `(p - p₂) / p₂ = r`, then `p` is the harmonic mean `2 * p₁ * p₂ / (p₁ + p₂)`
and `(p₁ - p₂) / (p₁ + p₂) = r`. -/
theorem harmonic_mean_of_similar_triangles {p p₁ p₂ r : ℝ}
    (hp : 0 < p) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h₁ : (p₁ - p) / p₁ = r) (h₂ : (p - p₂) / p₂ = r) :
    p = 2 * p₁ * p₂ / (p₁ + p₂) ∧ (p₁ - p₂) / (p₁ + p₂) = r := by
  have h1' : p₁ - p = r * p₁ := by
    rw [← h₁]
    field_simp [hp₁.ne']
  have h2' : p - p₂ = r * p₂ := by
    rw [← h₂]
    field_simp [hp₂.ne']
  have hsum : p₁ - p₂ = r * (p₁ + p₂) := by linarith
  have h12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hratio : (p₁ - p₂) / (p₁ + p₂) = r := by
    rw [hsum, mul_div_cancel_right₀ _ h12.ne']
  have hrec : 1 / p₁ + 1 / p₂ = 2 / p := by
    have hp1p2 : p / p₁ + p / p₂ = 2 := by
      have ha : p / p₁ = 1 - r := by
        rw [div_eq_iff hp₁.ne']
        linarith
      have hb : p / p₂ = 1 + r := by
        rw [div_eq_iff hp₂.ne']
        linarith
      linarith
    field_simp [hp.ne', hp₁.ne', hp₂.ne'] at hp1p2 ⊢
    linarith
  have hharm : p = 2 * p₁ * p₂ / (p₁ + p₂) := by
    field_simp [hp.ne', hp₁.ne', hp₂.ne', h12.ne'] at hrec ⊢
    linarith
  exact ⟨hharm, hratio⟩

/-- Natural upper bound on the f-number: when `p₁, p₂, f, c > 0` and
`N * c / f = |p₁ - p₂| / (p₁ + p₂)`, necessarily `N < f / c` (and hence `N ≤ f / c`). -/
theorem dof_fnumber_le_upper_bound {p₁ p₂ f c N : ℝ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hf : 0 < f) (hc : 0 < c)
    (hN : N * c / f = |p₁ - p₂| / (p₁ + p₂)) :
    N < f / c ∧ N ≤ f / c := by
  have hsum : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have habs : |p₁ - p₂| < p₁ + p₂ := by
    rw [abs_lt]
    constructor <;> linarith
  have hlt1 : N * c / f < 1 := by
    rw [hN, div_lt_one hsum]
    exact habs
  have hlt : N < f / c := by
    rw [div_lt_iff₀ hf, one_mul] at hlt1
    rwa [lt_div_iff₀ hc]
  exact ⟨hlt, hlt.le⟩

/-- Direction independence of the f-number focal-distance ratio: for any direction vector `d`
not orthogonal to `n_S`, if `t₁ • d ∈ sensorPlane U₁ n_S` and `t₂ • d ∈ sensorPlane U₂ n_S` with
`t₁ + t₂ ≠ 0`, then `⟨U₁ + U₂, n_S⟩ ≠ 0` and
`|(t₁ - t₂) / (t₁ + t₂)| = |⟨U₁ - U₂, n_S⟩ / ⟨U₁ + U₂, n_S⟩|`. -/
theorem dof_ratio_direction_independent {d U₁ U₂ nS : EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (hd : inner ℝ d nS ≠ 0) (ht₁ : t₁ • d ∈ sensorPlane U₁ nS)
    (ht₂ : t₂ • d ∈ sensorPlane U₂ nS) (ht12 : t₁ + t₂ ≠ 0) :
    inner ℝ (U₁ + U₂) nS ≠ 0 ∧
      |(t₁ - t₂) / (t₁ + t₂)| = |inner ℝ (U₁ - U₂) nS / inner ℝ (U₁ + U₂) nS| := by
  rw [mem_sensorPlane_iff, inner_sub_left, real_inner_smul_left, sub_eq_zero] at ht₁ ht₂
  have hsub : inner ℝ (U₁ - U₂) nS = (t₁ - t₂) * inner ℝ d nS := by
    rw [inner_sub_left, ← ht₁, ← ht₂]
    ring
  have hadd : inner ℝ (U₁ + U₂) nS = (t₁ + t₂) * inner ℝ d nS := by
    rw [inner_add_left, ← ht₁, ← ht₂]
    ring
  have hadd_ne : inner ℝ (U₁ + U₂) nS ≠ 0 := by
    rw [hadd]
    exact mul_ne_zero ht12 hd
  refine ⟨hadd_ne, ?_⟩
  rw [hsub, hadd, mul_div_mul_right _ _ hd]

/-- Signed distance from the origin `L = 0` to `sensorPlane S n_S`: for any `U ∈ sensorPlane S n_S`
and unit normal `‖n_S‖ = 1`, `⟨U, n_S⟩ = ⟨S, n_S⟩`, and `|⟨U, n_S⟩|` is the minimum Euclidean norm
of a point in `sensorPlane U n_S` (attained at `⟨U, n_S⟩ • n_S`). -/
theorem signedDist_origin_sensorPlane {S nS U : EuclideanSpace ℝ (Fin 3)}
    (hnS : ‖nS‖ = 1) (hU : U ∈ sensorPlane S nS) :
    inner ℝ U nS = inner ℝ S nS ∧
    (∀ X ∈ sensorPlane U nS, |inner ℝ U nS| ≤ ‖X‖) ∧
    ∃ X₀ ∈ sensorPlane U nS, ‖X₀‖ = |inner ℝ U nS| := by
  rw [mem_sensorPlane_iff, inner_sub_left, sub_eq_zero] at hU
  refine ⟨hU, ?_, ?_⟩
  · intro X hX
    rw [mem_sensorPlane_iff, inner_sub_left, sub_eq_zero] at hX
    rw [← hX]
    calc
      |inner ℝ X nS| ≤ ‖X‖ * ‖nS‖ := abs_real_inner_le_norm X nS
      _ = ‖X‖ := by rw [hnS, mul_one]
  · refine ⟨inner ℝ U nS • nS, ?_, ?_⟩
    · rw [mem_sensorPlane_iff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hnS, one_pow, mul_one, sub_self]
    · rw [norm_smul, Real.norm_eq_abs, hnS, mul_one]

end DepthOfFieldRegion

/-! ### Section 3.3.1 & Appendix A.4 — Tilt-only (`φ = 0`) and zero-tilt f-number -/

section TiltOnly

/-- Standard rear-standard unit normal `n_S^0 = (0, 0, 1)ᵀ`. -/
def nS0 : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 1

/-- Definitional unfolding of `nS0`. -/
theorem nS0_def : nS0 = vec3 0 0 1 := rfl

@[simp]
theorem nS0_apply_zero : nS0 0 = 0 := rfl

@[simp]
theorem nS0_apply_one : nS0 1 = 0 := rfl

@[simp]
theorem nS0_apply_two : nS0 2 = 1 := rfl

/-- `nS0` has unit Euclidean norm. -/
theorem norm_nS0 : ‖nS0‖ = 1 := by
  have hsq : ‖nS0‖ ^ 2 = 1 := by
    rw [nS0_def, norm_vec3_sq]
    ring
  nlinarith [norm_nonneg nS0]

/-- Inner product with `nS0` extracts the third coordinate. -/
@[simp]
theorem inner_nS0 (X : EuclideanSpace ℝ (Fin 3)) : inner ℝ X nS0 = X 2 := by
  rw [inner_euclid3]
  simp [nS0_apply_zero, nS0_apply_one, nS0_apply_two]

/-- Tilt-only (`φ = 0`) lens normal vector `(0, -sin θ, cos θ)ᵀ`. -/
def lensNormal2D (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 (-Real.sin θ) (Real.cos θ)

/-- Definitional unfolding of `lensNormal2D`. -/
theorem lensNormal2D_def (θ : ℝ) :
    lensNormal2D θ = vec3 0 (-Real.sin θ) (Real.cos θ) := rfl

@[simp]
theorem lensNormal2D_apply_zero (θ : ℝ) : lensNormal2D θ 0 = 0 := rfl

@[simp]
theorem lensNormal2D_apply_one (θ : ℝ) : lensNormal2D θ 1 = -Real.sin θ := rfl

@[simp]
theorem lensNormal2D_apply_two (θ : ℝ) : lensNormal2D θ 2 = Real.cos θ := rfl

/-- `lensNormal2D θ` coincides with `lensNormal θ 0`. -/
theorem lensNormal2D_eq_lensNormal (θ : ℝ) : lensNormal2D θ = lensNormal θ 0 := by
  rw [lensNormal2D_def, lensNormal_zero_right]

/-- `lensNormal2D θ` has unit Euclidean norm for all `θ`. -/
theorem norm_lensNormal2D (θ : ℝ) : ‖lensNormal2D θ‖ = 1 := by
  rw [lensNormal2D_eq_lensNormal, norm_lensNormal]

/-- Particular point `W(θ) = (0, -f / sin θ, 0)ᵀ` on the Hinge line for tilt-only (`φ = 0`). -/
def hingePoint2D (f θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 (-f / Real.sin θ) 0

/-- Definitional unfolding of `hingePoint2D`. -/
theorem hingePoint2D_def (f θ : ℝ) :
    hingePoint2D f θ = vec3 0 (-f / Real.sin θ) 0 := rfl

@[simp]
theorem hingePoint2D_apply_zero (f θ : ℝ) : hingePoint2D f θ 0 = 0 := rfl

@[simp]
theorem hingePoint2D_apply_one (f θ : ℝ) : hingePoint2D f θ 1 = -f / Real.sin θ := rfl

@[simp]
theorem hingePoint2D_apply_two (f θ : ℝ) : hingePoint2D f θ 2 = 0 := rfl

/-- Whenever `sin θ ≠ 0`, `hingePoint2D f θ` equals the minimum-norm Hinge-line solution
`minNormTwoPlaneSol nS0 (lensNormal2D θ) 0 f`. -/
theorem hingePoint2D_eq_minNorm {f θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    hingePoint2D f θ = minNormTwoPlaneSol nS0 (lensNormal2D θ) 0 f := by
  rw [minNormTwoPlaneSol_def]
  have hnS : ‖nS0‖ ^ 2 = 1 := by rw [norm_nS0, one_pow]
  have hcross : ‖cross3 nS0 (lensNormal2D θ)‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sq_euclid3]
    simp [nS0_apply_zero, nS0_apply_one, nS0_apply_two,
      lensNormal2D_apply_zero, lensNormal2D_apply_one, lensNormal2D_apply_two]
  have hinner : inner ℝ nS0 (lensNormal2D θ) = Real.cos θ := by
    rw [inner_euclid3]
    simp [nS0_apply_zero, nS0_apply_one, nS0_apply_two,
      lensNormal2D_apply_zero, lensNormal2D_apply_one, lensNormal2D_apply_two]
  rw [hnS, hcross, hinner]
  ext i
  fin_cases i
  · simp [hingePoint2D_apply_zero, nS0_apply_zero, lensNormal2D_apply_zero]
  · simp [hingePoint2D_apply_one, nS0_apply_one, lensNormal2D_apply_one]
    field_simp [hsin]
  · simp [hingePoint2D_apply_two, nS0_apply_two, lensNormal2D_apply_two]
    field_simp [hsin]
    ring

/-- Whenever `sin θ ≠ 0`, `hingePoint2D f θ` lies on the Hinge line `PSLP ∩ FFP`. -/
theorem hingePoint2D_mem_hingeLine {f θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    hingePoint2D f θ ∈ parallelSensorLensPlane nS0 ∩ frontFocalPlane f (lensNormal2D θ) := by
  refine ⟨?_, ?_⟩
  · rw [mem_parallelSensorLensPlane_iff, inner_nS0, hingePoint2D_apply_two]
  · rw [mem_frontFocalPlane_iff, inner_euclid3]
    simp only [hingePoint2D_apply_zero, hingePoint2D_apply_one, hingePoint2D_apply_two,
      lensNormal2D_apply_zero, lensNormal2D_apply_one, lensNormal2D_apply_two]
    field_simp [hsin]
    ring

/-- Normal vector `n = (0, -1, a)ᵀ` of a limiting sharp focus plane in the tilt-only setting. -/
def sfpNormal2D (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 (-1) a

/-- Definitional unfolding of `sfpNormal2D`. -/
theorem sfpNormal2D_def (a : ℝ) : sfpNormal2D a = vec3 0 (-1) a := rfl

@[simp]
theorem sfpNormal2D_apply_zero (a : ℝ) : sfpNormal2D a 0 = 0 := rfl

@[simp]
theorem sfpNormal2D_apply_one (a : ℝ) : sfpNormal2D a 1 = -1 := rfl

@[simp]
theorem sfpNormal2D_apply_two (a : ℝ) : sfpNormal2D a 2 = a := rfl

/-- Third coordinate `t_i = f / (a * sin θ - cos θ)` of the corresponding sensor plane `SP_i`
for a tilt-only limiting sharp focus plane with normal `sfpNormal2D a`. -/
def sensorPlaneZ2D (f θ a : ℝ) : ℝ :=
  f / (a * Real.sin θ - Real.cos θ)

/-- Definitional unfolding of `sensorPlaneZ2D`. -/
theorem sensorPlaneZ2D_def (f θ a : ℝ) :
    sensorPlaneZ2D f θ a = f / (a * Real.sin θ - Real.cos θ) := rfl

/-- Algorithm 1 Steps 3–4 in the tilt-only setting: the point
`U = (0, f cos θ / (sin θ (a sin θ - cos θ)), sensorPlaneZ2D f θ a)ᵀ` lies on the Scheimpflug
line `LP ∩ SFP` and has third coordinate `⟨U, n_S^0⟩ = sensorPlaneZ2D f θ a`. -/
theorem algo1_step3_4_2D {f θ a : ℝ} (hsin : Real.sin θ ≠ 0)
    (hden : a * Real.sin θ - Real.cos θ ≠ 0) :
    let U := vec3 0 (f * Real.cos θ / (Real.sin θ * (a * Real.sin θ - Real.cos θ)))
      (sensorPlaneZ2D f θ a)
    inner ℝ U (lensNormal2D θ) = 0 ∧
      inner ℝ U (sfpNormal2D a) = inner ℝ (hingePoint2D f θ) (sfpNormal2D a) ∧
      inner ℝ U nS0 = sensorPlaneZ2D f θ a := by
  intro U
  have hden' : Real.sin θ * a - Real.cos θ ≠ 0 := by rwa [mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_euclid3]
    simp only [U, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      lensNormal2D_apply_zero, lensNormal2D_apply_one, lensNormal2D_apply_two, sensorPlaneZ2D_def]
    field_simp [hsin, hden']
    ring
  · rw [inner_euclid3, inner_euclid3]
    simp only [U, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      sfpNormal2D_apply_zero, sfpNormal2D_apply_one, sfpNormal2D_apply_two,
      hingePoint2D_apply_zero, hingePoint2D_apply_one, hingePoint2D_apply_two, sensorPlaneZ2D_def]
    field_simp [hsin, hden']
    ring
  · rw [inner_nS0]
    simp [U]

/-- Geometric validity of the tilt-only slope inequalities from the 3D plane constraints:
if `X` with `0 < X 2` lies between `SFP_1` and `SFP_2`, then `a₂ ≤ a₁`. -/
theorem tiltOnly_slope_bounds_of_constraints {f θ a₁ a₂ : ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hX2 : 0 < X 2)
    (hcf1 : 0 ≤ inner ℝ (X - hingePoint2D f θ) (sfpNormal2D a₁))
    (hcf2 : inner ℝ (X - hingePoint2D f θ) (sfpNormal2D a₂) ≤ 0) :
    a₂ ≤ a₁ := by
  rw [inner_sub_left, inner_euclid3, inner_euclid3] at hcf1 hcf2
  simp only [sfpNormal2D_apply_zero, sfpNormal2D_apply_one, sfpNormal2D_apply_two,
    hingePoint2D_apply_zero, hingePoint2D_apply_one, hingePoint2D_apply_two] at hcf1 hcf2
  nlinarith

/-- Any point `X` on `sharpFocusPlane (hingePoint2D f θ) (sfpNormal2D a)` with `0 < X 2` lies
strictly in front of the front focal plane (`f < ⟨X, lensNormal2D θ⟩`) if and only if
`a * sin θ < cos θ` (assuming `sin θ ≠ 0`). -/
theorem frontFocalPlane_strict_iff_slope {f θ a : ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hsin : Real.sin θ ≠ 0) (hX2 : 0 < X 2)
    (hSFP : X ∈ sharpFocusPlane (hingePoint2D f θ) (sfpNormal2D a)) :
    f < inner ℝ X (lensNormal2D θ) ↔ a * Real.sin θ < Real.cos θ := by
  rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero, inner_euclid3, inner_euclid3] at hSFP
  simp only [sfpNormal2D_apply_zero, sfpNormal2D_apply_one, sfpNormal2D_apply_two,
    hingePoint2D_apply_zero, hingePoint2D_apply_one, hingePoint2D_apply_two] at hSFP
  have hX1 : X 1 = a * X 2 - f / Real.sin θ := by linear_combination -hSFP
  have hinner : inner ℝ X (lensNormal2D θ) - f = X 2 * (Real.cos θ - a * Real.sin θ) := by
    rw [inner_euclid3]
    simp only [lensNormal2D_apply_zero, lensNormal2D_apply_one, lensNormal2D_apply_two]
    rw [hX1]
    field_simp [hsin]
    ring
  constructor
  · intro hlt
    have hpos : 0 < X 2 * (Real.cos θ - a * Real.sin θ) := by linarith
    have hdiff : 0 < Real.cos θ - a * Real.sin θ := (mul_pos_iff_of_pos_left hX2).mp hpos
    linarith
  · intro hlt
    have hpos : 0 < X 2 * (Real.cos θ - a * Real.sin θ) :=
      mul_pos hX2 (sub_pos.mpr hlt)
    linarith

/-- Closed-form tilt-only (`φ = 0`, `θ ≠ 0`) f-number:
`Real.sign θ * ((a₁ - a₂) * sin θ / (2 cos θ - (a₁ + a₂) * sin θ)) * (f / c)`. -/
def fNumber2D (f c θ a₁ a₂ : ℝ) : ℝ :=
  Real.sign θ * ((a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) * (f / c)

/-- Definitional unfolding of `fNumber2D`. -/
theorem fNumber2D_def (f c θ a₁ a₂ : ℝ) :
    fNumber2D f c θ a₁ a₂ =
      Real.sign θ * ((a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) *
        (f / c) := rfl

/-- Signed algebraic identity for the sensor-plane `z`-coordinates `tᵢ = sensorPlaneZ2D f θ aᵢ`. -/
theorem sensorPlaneZ2D_ratio_eq {f θ a₁ a₂ : ℝ} (hf : f ≠ 0)
    (hd₁ : a₁ * Real.sin θ - Real.cos θ ≠ 0)
    (hd₂ : a₂ * Real.sin θ - Real.cos θ ≠ 0)
    (hden : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    let t₁ := sensorPlaneZ2D f θ a₁
    let t₂ := sensorPlaneZ2D f θ a₂
    t₁ + t₂ ≠ 0 ∧
      (t₁ - t₂) / (t₁ + t₂) =
        (a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) := by
  intro t₁ t₂
  set d₁ : ℝ := a₁ * Real.sin θ - Real.cos θ
  set d₂ : ℝ := a₂ * Real.sin θ - Real.cos θ
  have hd₁₂ : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  have hsum : t₁ + t₂ =
      f * ((a₁ + a₂) * Real.sin θ - 2 * Real.cos θ) / (d₁ * d₂) := by
    dsimp only [t₁, t₂]
    rw [sensorPlaneZ2D_def, sensorPlaneZ2D_def, div_add_div f f hd₁ hd₂]
    congr 1
    dsimp only [d₁, d₂]
    ring
  have hsub : t₁ - t₂ = f * ((a₂ - a₁) * Real.sin θ) / (d₁ * d₂) := by
    dsimp only [t₁, t₂]
    rw [sensorPlaneZ2D_def, sensorPlaneZ2D_def, div_sub_div f f hd₁ hd₂]
    congr 1
    dsimp only [d₁, d₂]
    ring
  have hneg : (a₁ + a₂) * Real.sin θ - 2 * Real.cos θ ≠ 0 := by
    intro h0
    apply hden
    linarith
  have hsum_ne : t₁ + t₂ ≠ 0 := by
    rw [hsum]
    exact div_ne_zero (mul_ne_zero hf hneg) hd₁₂
  refine ⟨hsum_ne, ?_⟩
  rw [hsub, hsum, div_div_div_cancel_right₀ hd₁₂, mul_div_mul_left _ _ hf]
  rw [show (a₂ - a₁) * Real.sin θ = -((a₁ - a₂) * Real.sin θ) by ring,
    show (a₁ + a₂) * Real.sin θ - 2 * Real.cos θ = -(2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)
      by ring, neg_div_neg_eq]

/-- Tilt-only closed-form f-number formula: for `0 < f`, `0 < c`, `θ ∈ (-π, π)` with `θ ≠ 0`,
`a₂ ≤ a₁`, and `a₁ * sin θ < cos θ`, `a₂ * sin θ < cos θ`, the sensor-plane ratio formula agrees
with `fNumber2D f c θ a₁ a₂` (which satisfies `0 ≤ fNumber2D f c θ a₁ a₂ < f / c`). -/
theorem fNumber2D_eq_abs_ratio {f c θ a₁ a₂ : ℝ}
    (hf : 0 < f) (hc : 0 < c)
    (hθ_mem : θ ∈ Set.Ioo (-Real.pi) Real.pi) (hθ_ne : θ ≠ 0)
    (ha : a₂ ≤ a₁)
    (hfront₁ : a₁ * Real.sin θ < Real.cos θ)
    (hfront₂ : a₂ * Real.sin θ < Real.cos θ) :
    let t₁ := sensorPlaneZ2D f θ a₁
    let t₂ := sensorPlaneZ2D f θ a₂
    t₁ + t₂ ≠ 0 ∧ |(t₁ - t₂) / (t₁ + t₂)| * (f / c) = fNumber2D f c θ a₁ a₂ ∧
      0 ≤ fNumber2D f c θ a₁ a₂ ∧ fNumber2D f c θ a₁ a₂ < f / c := by
  have hd₁ : a₁ * Real.sin θ - Real.cos θ ≠ 0 := ne_of_lt (sub_neg.mpr hfront₁)
  have hd₂ : a₂ * Real.sin θ - Real.cos θ ≠ 0 := ne_of_lt (sub_neg.mpr hfront₂)
  have hden_pos : 0 < 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ := by linarith
  have hratio := sensorPlaneZ2D_ratio_eq hf.ne' hd₁ hd₂ hden_pos.ne'
  have hsign_sin : |Real.sin θ| = Real.sign θ * Real.sin θ := by
    rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
    · have hsin_neg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ_mem.1
      rw [abs_of_neg hsin_neg, Real.sign_of_neg hneg, neg_one_mul]
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hθ_mem.2
      rw [abs_of_pos hsin_pos, Real.sign_of_pos hpos, one_mul]
  have ha_nonneg : 0 ≤ a₁ - a₂ := sub_nonneg.mpr ha
  have heq : |(sensorPlaneZ2D f θ a₁ - sensorPlaneZ2D f θ a₂) /
      (sensorPlaneZ2D f θ a₁ + sensorPlaneZ2D f θ a₂)| * (f / c) =
      fNumber2D f c θ a₁ a₂ := by
    rw [hratio.2, fNumber2D_def, abs_div, abs_mul, abs_of_nonneg ha_nonneg,
      abs_of_pos hden_pos, hsign_sin]
    ring
  have hfc_pos : 0 < f / c := div_pos hf hc
  have hnonneg : 0 ≤ fNumber2D f c θ a₁ a₂ := by
    rw [← heq]
    exact mul_nonneg (abs_nonneg _) hfc_pos.le
  have hlt1 : Real.sign θ * ((a₁ - a₂) * Real.sin θ /
      (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) < 1 := by
    have hcoeff : Real.sign θ * ((a₁ - a₂) * Real.sin θ /
        (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) =
        (a₁ - a₂) * |Real.sin θ| / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) := by
      rw [hsign_sin]
      ring
    rw [hcoeff, div_lt_one hden_pos]
    rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
    · have hsin_neg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ_mem.1
      rw [abs_of_neg hsin_neg]
      linarith
    · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos hθ_mem.2
      rw [abs_of_pos hsin_pos]
      linarith
  have hlt : fNumber2D f c θ a₁ a₂ < f / c := by
    rw [fNumber2D_def]
    calc
      Real.sign θ * ((a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) *
          (f / c)
          < 1 * (f / c) := mul_lt_mul_of_pos_right hlt1 hfc_pos
      _ = f / c := one_mul _
  exact ⟨hratio.1, heq, hnonneg, hlt⟩

/-- Repaired zero-tilt (`θ = 0`) parallel-planes f-number formula:
`|1 / z₂ - 1 / z₁| / (2 / f - 1 / z₁ - 1 / z₂) * (f / c)`. -/
def fNumberZero (f c z₁ z₂ : ℝ) : ℝ :=
  |1 / z₂ - 1 / z₁| / (2 / f - 1 / z₁ - 1 / z₂) * (f / c)

/-- Definitional unfolding of `fNumberZero`. -/
theorem fNumberZero_def (f c z₁ z₂ : ℝ) :
    fNumberZero f c z₁ z₂ = |1 / z₂ - 1 / z₁| / (2 / f - 1 / z₁ - 1 / z₂) * (f / c) := rfl

/-- Third coordinate of the thin-lens conjugate of `(0, 0, z)` along `nS0` equals
`f * z / (f - z)`. -/
theorem thinLensConjugate_nS0_z (f z : ℝ) :
    (thinLensConjugate f nS0 (vec3 0 0 z)) 2 = f * z / (f - z) := by
  rw [thinLensConjugate_def, inner_nS0, vec3_apply_two]
  simp only [PiLp.smul_apply, smul_eq_mul, vec3_apply_two]
  ring

/-- Equivalence of `fNumberZero` with the thin-lens image ratio formula for two parallel
front-of-FFP planes `X_3 = z₁`, `X_3 = z₂` (`f < z₁`, `f < z₂`). -/
theorem fNumberZero_eq_thinLens_ratio {f c z₁ z₂ : ℝ}
    (hf : 0 < f) (hc : 0 < c) (hz₁ : f < z₁) (hz₂ : f < z₂) :
    let t₁ := f * z₁ / (f - z₁)
    let t₂ := f * z₂ / (f - z₂)
    t₁ + t₂ ≠ 0 ∧ |(t₁ - t₂) / (t₁ + t₂)| * (f / c) = fNumberZero f c z₁ z₂ ∧
      0 ≤ fNumberZero f c z₁ z₂ := by
  intro t₁ t₂
  have hz₁_pos : 0 < z₁ := hf.trans hz₁
  have hz₂_pos : 0 < z₂ := hf.trans hz₂
  have hf1_neg : f - z₁ < 0 := sub_neg.mpr hz₁
  have hf2_neg : f - z₂ < 0 := sub_neg.mpr hz₂
  have ht₁_neg : t₁ < 0 := div_neg_of_pos_of_neg (mul_pos hf hz₁_pos) hf1_neg
  have ht₂_neg : t₂ < 0 := div_neg_of_pos_of_neg (mul_pos hf hz₂_pos) hf2_neg
  have hsum_neg : t₁ + t₂ < 0 := add_neg ht₁_neg ht₂_neg
  have h2f : 2 / f = 1 / f + 1 / f := by ring
  have hden_pos : 0 < 2 / f - 1 / z₁ - 1 / z₂ := by
    have h1 : 1 / z₁ < 1 / f := one_div_lt_one_div_of_lt hf hz₁
    have h2 : 1 / z₂ < 1 / f := one_div_lt_one_div_of_lt hf hz₂
    linarith
  have hratio : (t₁ - t₂) / (t₁ + t₂) = (1 / z₂ - 1 / z₁) / (1 / z₁ + 1 / z₂ - 2 / f) := by
    dsimp only [t₁, t₂]
    rw [div_sub_div _ _ hf1_neg.ne hf2_neg.ne, div_add_div _ _ hf1_neg.ne hf2_neg.ne,
      div_div_div_cancel_right₀ (mul_ne_zero hf1_neg.ne hf2_neg.ne)]
    have hden' : 1 / z₁ + 1 / z₂ - 2 / f ≠ 0 := by linarith
    have hsum_num : f * z₁ * (f - z₂) + (f - z₁) * (f * z₂) ≠ 0 := by
      have hid : f * z₁ * (f - z₂) + (f - z₁) * (f * z₂) =
          f * z₁ * z₂ * (f * (1 / z₁ + 1 / z₂ - 2 / f)) := by
        field_simp [hf.ne', hz₁_pos.ne', hz₂_pos.ne']
        ring
      rw [hid]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf.ne' hz₁_pos.ne') hz₂_pos.ne')
        (mul_ne_zero hf.ne' hden')
    rw [div_eq_div_iff hsum_num hden']
    field_simp [hf.ne', hz₁_pos.ne', hz₂_pos.ne']
    ring
  have hneg_den : 1 / z₁ + 1 / z₂ - 2 / f = -(2 / f - 1 / z₁ - 1 / z₂) := by ring
  refine ⟨hsum_neg.ne, ?_, ?_⟩
  · rw [hratio, hneg_den, div_neg, abs_neg, abs_div, abs_of_pos hden_pos, fNumberZero_def]
  · rw [fNumberZero_def]
    exact mul_nonneg (div_nonneg (abs_nonneg _) hden_pos.le) (div_nonneg hf.le hc.le)

/-- Literal zero-tilt formula printed in Section 3.3.1 of `egpaper_for_review.tex` (line 415),
which puts `1 / z₁ + 1 / z₂ - 2 / f` in the denominator with `|...|` only around the numerator. -/
def paperFNumberZero (f c z₁ z₂ : ℝ) : ℝ :=
  |1 / z₂ - 1 / z₁| / (1 / z₁ + 1 / z₂ - 2 / f) * (f / c)

/-- Definitional unfolding of `paperFNumberZero`. -/
theorem paperFNumberZero_def (f c z₁ z₂ : ℝ) :
    paperFNumberZero f c z₁ z₂ = |1 / z₂ - 1 / z₁| / (1 / z₁ + 1 / z₂ - 2 / f) * (f / c) := rfl

/-- For every valid physical configuration (`0 < f`, `0 < c`, `f < z₁`, `f < z₂`, `z₁ ≠ z₂`), the
printed zero-tilt formula `paperFNumberZero f c z₁ z₂` is strictly negative (and equals
`-fNumberZero f c z₁ z₂`). -/
theorem paperFNumberZero_neg {f c z₁ z₂ : ℝ}
    (hf : 0 < f) (hc : 0 < c) (hz₁ : f < z₁) (hz₂ : f < z₂) (hne : z₁ ≠ z₂) :
    paperFNumberZero f c z₁ z₂ < 0 ∧ paperFNumberZero f c z₁ z₂ = -fNumberZero f c z₁ z₂ := by
  have h1 : 1 / z₁ < 1 / f := one_div_lt_one_div_of_lt hf hz₁
  have h2 : 1 / z₂ < 1 / f := one_div_lt_one_div_of_lt hf hz₂
  have h2f : 2 / f = 1 / f + 1 / f := by ring
  have hden_neg : 1 / z₁ + 1 / z₂ - 2 / f < 0 := by linarith
  have hnum_ne : 1 / z₂ - 1 / z₁ ≠ 0 := by
    intro h0
    have heq : 1 / z₂ = 1 / z₁ := sub_eq_zero.mp h0
    simp only [one_div, inv_inj] at heq
    exact hne heq.symm
  have hnum_pos : 0 < |1 / z₂ - 1 / z₁| := abs_pos.mpr hnum_ne
  have hfc_pos : 0 < f / c := div_pos hf hc
  refine ⟨?_, ?_⟩
  · rw [paperFNumberZero_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hnum_pos hden_neg) hfc_pos
  · rw [paperFNumberZero_def, fNumberZero_def,
      show 1 / z₁ + 1 / z₂ - 2 / f = -(2 / f - 1 / z₁ - 1 / z₂) by ring, div_neg, neg_mul]

/-- Explicit counterexample witnessing the denominator sign discrepancy in `paperFNumberZero`:
with `f = 0.05` (50 mm), `c = 3e-5` (0.03 mm), `z₁ = 1.5`, `z₂ = 1`, `paperFNumberZero` yields
`-1000 / 69 < 0`, whereas the repaired `fNumberZero` yields `+1000 / 69`. -/
theorem paperFNumberZero_counterexample :
    paperFNumberZero (5 / 100) (3 / 100000) (3 / 2) 1 = -(1000 / 69) ∧
    paperFNumberZero (5 / 100) (3 / 100000) (3 / 2) 1 < 0 ∧
    fNumberZero (5 / 100) (3 / 100000) (3 / 2) 1 = 1000 / 69 := by
  rw [paperFNumberZero_def, fNumberZero_def]
  norm_num

/-- Merklinger's small-angle approximation to the tilt-only f-number:
`Real.sign θ * ((a₁ - a₂) * sin θ) * (f / (2 * c))`. -/
def approxFNumber2D (f c θ a₁ a₂ : ℝ) : ℝ :=
  Real.sign θ * ((a₁ - a₂) * Real.sin θ) * (f / (2 * c))

/-- Definitional unfolding of `approxFNumber2D`. -/
theorem approxFNumber2D_def (f c θ a₁ a₂ : ℝ) :
    approxFNumber2D f c θ a₁ a₂ = Real.sign θ * ((a₁ - a₂) * Real.sin θ) * (f / (2 * c)) := rfl

/-- Hyperfocal distance `H = f² / (N * c)`. -/
def hyperfocalDist (f N c : ℝ) : ℝ :=
  f ^ 2 / (N * c)

/-- Definitional unfolding of `hyperfocalDist`. -/
theorem hyperfocalDist_def (f N c : ℝ) :
    hyperfocalDist f N c = f ^ 2 / (N * c) := rfl

/-- Merklinger's hyperfocal derivation (Appendix A.4): from `h / (2 * z) = f / (H * sin θ)` and
`h / z = a₁ - a₂` with `H = hyperfocalDist f N c`, `f > 0`, `c > 0`, `z ≠ 0`, `θ > 0`, and
`sin θ > 0`, one obtains `N = approxFNumber2D f c θ a₁ a₂`. -/
theorem merklinger_approx_eq {f N c h z θ a₁ a₂ : ℝ}
    (hf : 0 < f) (hc : 0 < c) (hz : z ≠ 0) (hθ : 0 < θ) (hsin : 0 < Real.sin θ)
    (hhyp : h / (2 * z) = f / (hyperfocalDist f N c * Real.sin θ))
    (hslope : h / z = a₁ - a₂) :
    N = approxFNumber2D f c θ a₁ a₂ := by
  rw [approxFNumber2D_def, Real.sign_of_pos hθ, one_mul]
  by_cases hN : N = 0
  · rw [hN, hyperfocalDist_def, zero_mul, div_zero, zero_mul, div_zero] at hhyp
    have hh : h = 0 := by
      have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
      exact (div_eq_zero_iff.mp hhyp).resolve_right hz2
    rw [hh, zero_div] at hslope
    rw [hN, ← hslope, zero_mul, zero_mul]
  · rw [hyperfocalDist_def] at hhyp
    have hH_ne : f ^ 2 / (N * c) ≠ 0 := div_ne_zero (pow_ne_zero 2 hf.ne') (mul_ne_zero hN hc.ne')
    have h1 : h / (2 * z) = (a₁ - a₂) / 2 := by
      rw [← hslope]
      ring
    have h2 : f / (f ^ 2 / (N * c) * Real.sin θ) = N * c / (f * Real.sin θ) := by
      field_simp [hf.ne', hc.ne', hN, hsin.ne']
    rw [h1, h2] at hhyp
    field_simp [hf.ne', hc.ne', hsin.ne'] at hhyp ⊢
    linarith

/-- Explicit ratio between the exact tilt-only f-number and Merklinger's approximation:
`fNumber2D f c θ a₁ a₂ / approxFNumber2D f c θ a₁ a₂ = 2 / (2 * cos θ - (a₁ + a₂) * sin θ)`. -/
theorem fNumber2D_div_approxFNumber2D {f c θ a₁ a₂ : ℝ}
    (hf : f ≠ 0) (hc : c ≠ 0) (hθ : θ ≠ 0) (hsin : Real.sin θ ≠ 0) (ha : a₁ ≠ a₂)
    (hden : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    fNumber2D f c θ a₁ a₂ / approxFNumber2D f c θ a₁ a₂ =
      2 / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) := by
  have hsign : Real.sign θ ≠ 0 := by
    rw [ne_eq, Real.sign_eq_zero_iff]
    exact hθ
  have ha' : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  have happrox_ne : approxFNumber2D f c θ a₁ a₂ ≠ 0 := by
    rw [approxFNumber2D_def]
    exact mul_ne_zero (mul_ne_zero hsign (mul_ne_zero ha' hsin))
      (div_ne_zero hf (mul_ne_zero two_ne_zero hc))
  rw [div_eq_div_iff happrox_ne hden, fNumber2D_def, approxFNumber2D_def]
  set d : ℝ := 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ
  field_simp [hden]

/-- First-order asymptotic equivalence of `approxFNumber2D` with `fNumber2D` as `θ → 0`:
`(fNumber2D f c θ a₁ a₂ - approxFNumber2D f c θ a₁ a₂) / θ → 0` along `𝓝[≠] 0`. -/
theorem approxFNumber2D_eq_first_order (f c a₁ a₂ : ℝ) :
    Filter.Tendsto (fun θ ↦ (fNumber2D f c θ a₁ a₂ - approxFNumber2D f c θ a₁ a₂) / θ)
      (𝓝[≠] 0) (𝓝 0) := by
  let err : ℝ → ℝ := fun θ ↦
    (Real.sin θ / θ) * (a₁ - a₂) * (f / c) *
      ((2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ) /
        (2 * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)))
  have herr_tendsto : Filter.Tendsto err (𝓝[≠] 0) (𝓝 0) := by
    have hsin_div : Filter.Tendsto (fun θ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) :=
      Real.tendsto_sin_div_nhdsNE_zero
    have hnum : Filter.Tendsto
        (fun θ ↦ 2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun θ ↦ 2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ) := by
        fun_prop
      have h0 : Filter.Tendsto (fun θ ↦ 2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ)
          (𝓝[≠] 0) (𝓝 (2 - 2 * Real.cos 0 + (a₁ + a₂) * Real.sin 0)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0
    have hden : Filter.Tendsto
        (fun θ ↦ 2 * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) (𝓝[≠] 0) (𝓝 4) := by
      have hc : Continuous (fun θ ↦ 2 * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)) := by
        fun_prop
      have h0 : Filter.Tendsto (fun θ ↦ 2 * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ))
          (𝓝[≠] 0) (𝓝 (2 * (2 * Real.cos 0 - (a₁ + a₂) * Real.sin 0))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      convert h0 using 2
      simp [Real.cos_zero, Real.sin_zero]
      norm_num
    have hfrac : Filter.Tendsto
        (fun θ ↦ (2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ) /
          (2 * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ))) (𝓝[≠] 0) (𝓝 (0 / 4)) :=
      hnum.div hden (by norm_num)
    rw [zero_div] at hfrac
    have hmul : Filter.Tendsto err (𝓝[≠] 0) (𝓝 (1 * (a₁ - a₂) * (f / c) * 0)) :=
      ((hsin_div.mul_const (a₁ - a₂)).mul_const (f / c)).mul hfrac
    simpa only [mul_zero] using hmul
  have hden_ev : ∀ᶠ θ in 𝓝[≠] 0, 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0 := by
    have hc : Continuous (fun θ ↦ 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) := by fun_prop
    have h0 : 2 * Real.cos 0 - (a₁ + a₂) * Real.sin 0 ≠ 0 := by simp
    exact ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually_ne h0
  have heq_ev : (fun θ ↦ (fNumber2D f c θ a₁ a₂ - approxFNumber2D f c θ a₁ a₂) / θ) =ᶠ[𝓝[≠] 0]
      (fun θ ↦ Real.sign θ * err θ) := by
    filter_upwards [hden_ev, self_mem_nhdsWithin] with θ hden hθ
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hθ
    rw [fNumber2D_def, approxFNumber2D_def]
    dsimp only [err]
    set d : ℝ := 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ
    have hd_num : 2 - 2 * Real.cos θ + (a₁ + a₂) * Real.sin θ = 2 - d := by
      dsimp only [d]
      ring
    rw [hd_num]
    field_simp [hθ, hden]
  rw [Filter.tendsto_congr' heq_ev]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun θ ↦ norm_nonneg _) (fun θ ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp herr_tendsto)
  rw [norm_mul, Real.norm_eq_abs]
  have habs_le : |Real.sign θ| ≤ 1 := by
    rcases Real.sign_apply_eq θ with hs | hs | hs <;> simp [hs]
  calc
    |Real.sign θ| * ‖err θ‖ ≤ 1 * ‖err θ‖ := mul_le_mul_of_nonneg_right habs_le (norm_nonneg _)
    _ = ‖err θ‖ := one_mul _

end TiltOnly

end Papers.arxiv_1102_0048.ViewCamera

end
