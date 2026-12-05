module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.ThickLens
public import Papers.arxiv_1102_0048.Tetrahedron3D
public import Papers.arxiv_1102_0048.NumericalExamples2D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three-Dimensional Numerical Example and Pipeline Witnesses (Section 3.4.3)

Formalization of the 3D tetrahedron benchmark and Table 3 in Section 3.4.3
(`egpaper_for_review.tex`), discrepancy witnesses between the printed 3D vertices and Table 3,
and concrete non-degenerate intended-domain witnesses jointly satisfying the hypotheses of
`algo1_pipeline_soundness`, `solveRearStandardFromLens_sound`, and `thickLensFixedPoint_sound`.

## Main declarations

* Section 3.4.3, 3D Tetrahedron Example and Table 3:
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DTableVertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DPrintedVertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DTable_joint_hypotheses`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DTable_candidates_eval`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DTable_globalMin_unique`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3DPrinted_discrepancy`.
* Joint non-vacuity witnesses for Algorithm 1, rear-standard solver, and thick-lens fixed point:
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.algo1_nondegenerate_witness`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.rearStandard_nondegenerate_witness`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.thickLensFixedPoint_nondegenerate_witness`.

## Source correspondence

* Section 3.4.3, 3D Tetrahedron Example and Table 3 (lines 722–777):
  `ex3DTable_candidates_eval`, `ex3DTable_globalMin_unique`, `ex3DPrinted_discrepancy`.
* Section 3, Algorithm 1, Case 1(b) (line 172), and Remark 1 (lines 278–291):
  `algo1_nondegenerate_witness`, `rearStandard_nondegenerate_witness`,
  `thickLensFixedPoint_nondegenerate_witness`.

## Formalization notes

* Table 3 (lines 729–745) and `n(0, 0) = 28.74` (line 777) correspond to
  `(-0.5, -1, 1), (-0.5, 0, 1.5), (-0.5, 1, 3), (1, 1, 1.5)` (`ex3DTableVertices`), whereas lines
  724–728 print `(-0.5, -1, 1), (-0.5, 3, 1), (-0.5, 0, 1.5), (1, 1, 1.5)` (`ex3DPrintedVertices`,
  verified by `ex3DPrinted_discrepancy`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.NumericalExamples

open Papers.arxiv_1102_0048.ViewCamera Papers.arxiv_1102_0048.ViewCamera.TiltSwing3D
open scoped RealInnerProductSpace

/-! ### Private analytic bounding helpers -/

private lemma sin_lt_taylor5_3d {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hcos : ∀ t : ℝ, 0 < t → Real.cos t < 1 - t ^ 2 / 2 + t ^ 4 / 24 := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s
    have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g s := fun s hs ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hs
      have hd : HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2 + u ^ 4 / 24) (-s + s ^ 3 / 6) s := by
          have ha := ((hasDerivAt_pow 2 s).div_const 2).const_sub 1
          have hb := (hasDerivAt_pow 4 s).div_const 24
          refine (ha.fun_add hb).congr_deriv ?_; ring
        exact (h1.fun_sub (Real.hasDerivAt_cos s)).congr_deriv (by ring)
      rw [hd.deriv, sub_pos]; exact Real.sin_gt_sub_cube hs
    have hmono : StrictMonoOn g (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) hderiv
    have hg0 : g 0 < g t := hmono (by simp) ht.le ht
    dsimp only [g] at hg0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, Real.cos_zero] at hg0
    linarith
  let h : ℝ → ℝ := fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv h s := fun s hs ↦ by
    rw [interior_Ici, Set.mem_Ioi] at hs
    have hd : HasDerivAt h ((1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6 + u ^ 5 / 120)
          (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
        have ha := (hasDerivAt_id s).fun_sub ((hasDerivAt_pow 3 s).div_const 6)
        have hb := (hasDerivAt_pow 5 s).div_const 120
        refine (ha.fun_add hb).congr_deriv ?_; ring
      exact h1.fun_sub (Real.hasDerivAt_sin s)
    rw [hd.deriv, sub_pos]; exact hcos s hs
  have hmono : StrictMonoOn h (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) hderiv
  have hh0 : h 0 < h x := hmono (by simp) hx.le hx
  dsimp only [h] at hh0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, Real.sin_zero, sub_self] at hh0
  linarith

private lemma arcsin_bounds_of_pos_3d {s a b : ℝ} (hs1 : s ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : a - a ^ 3 / 6 + a ^ 5 / 120 ≤ s) (hhi : s ≤ b - b ^ 3 / 6) :
    a < Real.arcsin s ∧ Real.arcsin s < b := by
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have haIcc : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hbIcc : b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hsin_lt : Real.sin a < s := lt_of_lt_of_le (sin_lt_taylor5_3d ha0) hlo
  have hs_ge : -1 ≤ s := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith
    have ha3 : a ^ 3 ≤ a := by nlinarith
    have ha5 : 0 ≤ a ^ 5 := by positivity
    linarith
  have hlt_sin : s < Real.sin b := lt_of_le_of_lt hhi (Real.sin_gt_sub_cube hb0)
  exact ⟨(Real.lt_arcsin_iff_sin_lt haIcc ⟨hs_ge, hs1⟩).mpr hsin_lt,
    (Real.arcsin_lt_iff_lt_sin ⟨hs_ge, hs1⟩ hbIcc).mpr hlt_sin⟩

private lemma sqrt_bounds_of_sq_3d {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx0 : 0 ≤ x := le_trans (sq_nonneg a) h1.le
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  exact ⟨by nlinarith [Real.sqrt_nonneg x], by nlinarith [Real.sqrt_nonneg x]⟩

private lemma plane_dist_gt_of_sq {f : ℝ} {N P : EuclideanSpace ℝ (Fin 3)} (_hf : 0 ≤ f)
    (hsq : f ^ 2 * ‖N‖ ^ 2 < inner ℝ P N ^ 2) : f < |inner ℝ P N| / ‖N‖ := by
  have hN : 0 < ‖N‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hsq
    have hP0 : inner ℝ P (0 : EuclideanSpace ℝ (Fin 3)) = 0 := inner_zero_right P
    rw [hP0] at hsq
    norm_num at hsq
  rw [lt_div_iff₀ hN]
  have hmul : (f * ‖N‖) ^ 2 < |inner ℝ P N| ^ 2 := by rw [mul_pow, sq_abs]; exact hsq
  nlinarith [norm_nonneg N, abs_nonneg (inner ℝ P N)]

private lemma profileN3D_bounds_of_lam_bounds {f c u₀ u₁ rLo rHi : ℝ} (Mlo Mhi mLo mHi : ℝ)
    (nLo nHi : ℝ) {X : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hrLo : 0 ≤ rLo) (hrHi : 0 ≤ rHi) (hsq1 : rLo ^ 2 < 1 - u₀ ^ 2 - u₁ ^ 2)
    (hsq2 : 1 - u₀ ^ 2 - u₁ ^ 2 < rHi ^ 2)
    (hlamLo : Fin 4 → ℝ) (hlamHi : Fin 4 → ℝ)
    (hlams : let n := vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2))
      ∀ i : Fin 4, hlamLo i ≤ depthLambda f n (X i) ∧ depthLambda f n (X i) ≤ hlamHi i)
    (hMlo : ∃ i : Fin 4, Mlo ≤ hlamLo i) (hMhi : ∀ i : Fin 4, hlamHi i ≤ Mhi)
    (hmlo : ∀ i : Fin 4, mLo ≤ hlamLo i) (hmhi : ∃ i : Fin 4, hlamHi i ≤ mHi)
    (hM_diff : 0 ≤ Mlo - mHi) (hm_pos : 0 < Mlo + mLo)
    (hlo : nLo < (f / c) * (Mlo - mHi) / (Mhi + mHi))
    (hhi : (f / c) * (Mhi - mLo) / (Mlo + mLo) < nHi) :
    let n := vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2))
    nLo < profileN3D f c X n ∧ profileN3D f c X n < nHi := by
  intro n
  obtain ⟨hr1, hr2⟩ := sqrt_bounds_of_sq_3d hrLo hrHi hsq1 hsq2
  set lamMax := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ depthLambda f n (X i))
  set lamMin := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ depthLambda f n (X i))
  have hM1 : Mlo ≤ lamMax := by
    obtain ⟨i, hi⟩ := hMlo
    exact le_trans (le_trans hi (hlams i).1)
      (Finset.le_sup' (fun j : Fin 4 ↦ depthLambda f n (X j)) (Finset.mem_univ i))
  have hM2 : lamMax ≤ Mhi :=
    Finset.sup'_le _ _ fun i _ ↦ le_trans (hlams i).2 (hMhi i)
  have hm1 : mLo ≤ lamMin :=
    Finset.le_inf' _ _ fun i _ ↦ le_trans (hmlo i) (hlams i).1
  have hm2 : lamMin ≤ mHi := by
    obtain ⟨i, hi⟩ := hmhi
    exact le_trans
      (Finset.inf'_le (fun j : Fin 4 ↦ depthLambda f n (X j)) (Finset.mem_univ i))
      (le_trans (hlams i).2 hi)
  have hsum_pos : 0 < lamMax + lamMin := by linarith
  have hsum_hi : 0 < Mhi + mHi := by linarith
  have hfc : 0 < f / c := div_pos hf hc
  have hprof : profileN3D f c X n = (f / c) * (lamMax - lamMin) / (lamMax + lamMin) := rfl
  rw [hprof]
  have h1 : (f / c) * (Mlo - mHi) / (Mhi + mHi) ≤
      (f / c) * (lamMax - lamMin) / (lamMax + lamMin) :=
    div_le_div₀ (mul_nonneg hfc.le (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hfc.le) hsum_pos (by linarith)
  have h2 : (f / c) * (lamMax - lamMin) / (lamMax + lamMin) ≤
      (f / c) * (Mhi - mLo) / (Mlo + mLo) :=
    div_le_div₀ (mul_nonneg hfc.le (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hfc.le) hm_pos (by linarith)
  exact ⟨lt_of_lt_of_le hlo h1, lt_of_le_of_lt h2 hhi⟩

private lemma lam_bounds_from_sqrt {f u₀ u₁ rLo rHi : ℝ}
    (X : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hX2 : ∀ l : Fin 4, 0 < X l 2)
    (hrLo : 0 ≤ rLo) (hrHi : 0 ≤ rHi)
    (hsq1 : rLo ^ 2 < 1 - u₀ ^ 2 - u₁ ^ 2) (hsq2 : 1 - u₀ ^ 2 - u₁ ^ 2 < rHi ^ 2) :
    let n := vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2))
    ∀ l : Fin 4,
      (X l 0 * u₀ + X l 1 * u₁ + X l 2 * rLo - f) / X l 2 ≤ depthLambda f n (X l) ∧
      depthLambda f n (X l) ≤ (X l 0 * u₀ + X l 1 * u₁ + X l 2 * rHi - f) / X l 2 := by
  intro n l
  obtain ⟨hr1, hr2⟩ := sqrt_bounds_of_sq_3d hrLo hrHi hsq1 hsq2
  rw [depthLambda_def, inner_euclid3]
  simp only [n, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  constructor <;> exact div_le_div_of_nonneg_right (by nlinarith [hX2 l]) (hX2 l).le

/-! ### Section 3.4.3 — 3D Tetrahedron Example and Table 3 -/

section Example3D

/-- Tetrahedron `[(-0.5, -1, 1), (-0.5, 0, 1.5), (-0.5, 1, 3), (1, 1, 1.5)]` matching Table 3
and `n(0, 0) = 28.74` of Section 3.4.3 (lines 729–745, 777). -/
def ex3DTableVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 (-(1 / 2)) (-1) 1, vec3 (-(1 / 2)) 0 (3 / 2), vec3 (-(1 / 2)) 1 3, vec3 1 1 (3 / 2)]

/-- Definitional unfolding of `ex3DTableVertices`. -/
theorem ex3DTableVertices_def :
    ex3DTableVertices =
      ![vec3 (-(1 / 2)) (-1) 1, vec3 (-(1 / 2)) 0 (3 / 2),
        vec3 (-(1 / 2)) 1 3, vec3 1 1 (3 / 2)] := rfl

/-- Literally printed tetrahedron `[(-0.5, -1, 1), (-0.5, 3, 1), (-0.5, 0, 1.5), (1, 1, 1.5)]` of
Section 3.4.3 (lines 724–728). -/
def ex3DPrintedVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 (-(1 / 2)) (-1) 1, vec3 (-(1 / 2)) 3 1, vec3 (-(1 / 2)) 0 (3 / 2), vec3 1 1 (3 / 2)]

/-- Definitional unfolding of `ex3DPrintedVertices`. -/
theorem ex3DPrintedVertices_def :
    ex3DPrintedVertices =
      ![vec3 (-(1 / 2)) (-1) 1, vec3 (-(1 / 2)) 3 1,
        vec3 (-(1 / 2)) 0 (3 / 2), vec3 1 1 (3 / 2)] := rfl

private lemma ex3DTable_hplane :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      fExample < |inner ℝ (ex3DTableVertices i)
          (cross3 (ex3DTableVertices j - ex3DTableVertices i)
            (ex3DTableVertices k - ex3DTableVertices i))| /
        ‖cross3 (ex3DTableVertices j - ex3DTableVertices i)
          (ex3DTableVertices k - ex3DTableVertices i)‖ := by
  intro i j k hij hik hjk
  refine plane_dist_gt_of_sq (by rw [fExample_def]; norm_num) ?_
  rw [norm_sq_euclid3, inner_euclid3, fExample_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
      (simp [ex3DTableVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two];
        norm_num)

/-- Joint intended-domain satisfaction of all hypotheses of `exists_globalMin_profileN3D` on
`ex3DTableVertices`, together with `n(0, 0) = 2500 / 87 ≈ 28.74` and strict infeasibility of
the equator `n 2 = 0`. -/
theorem ex3DTable_joint_hypotheses :
    0 < fExample ∧ 0 < cExample ∧
      IsNonCoplanar4 ex3DTableVertices ∧
      (∀ l : Fin 4, fExample < ex3DTableVertices l 2) ∧
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        fExample < |inner ℝ (ex3DTableVertices i)
            (cross3 (ex3DTableVertices j - ex3DTableVertices i)
              (ex3DTableVertices k - ex3DTableVertices i))| /
          ‖cross3 (ex3DTableVertices j - ex3DTableVertices i)
            (ex3DTableVertices k - ex3DTableVertices i)‖) ∧
      (∀ n : EuclideanSpace ℝ (Fin 3), n 2 = 0 →
        ¬ ∀ l : Fin 4, fExample ≤ inner ℝ (ex3DTableVertices l) n) ∧
      profileN3DAngles fExample cExample ex3DTableVertices 0 0 = 2500 / 87 := by
  have hz : ∀ l : Fin 4, fExample < ex3DTableVertices l 2 := fun l ↦ by
    fin_cases l <;> simp [ex3DTableVertices_def, fExample_def] <;> norm_num
  have hnc : IsNonCoplanar4 ex3DTableVertices := by
    rw [isNonCoplanar4_def, inner_euclid3]
    simp [ex3DTableVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  have heq_infeas : ∀ n : EuclideanSpace ℝ (Fin 3), n 2 = 0 →
      ¬ ∀ l : Fin 4, fExample ≤ inner ℝ (ex3DTableVertices l) n := by
    intro n hn2 hall
    have h0 := hall 0; have h1 := hall 1; have h3 := hall 3
    rw [inner_euclid3] at h0 h1 h3
    simp [ex3DTableVertices_def, hn2, fExample_def] at h0 h1 h3
    linarith
  have hn00 : profileN3DAngles fExample cExample ex3DTableVertices 0 0 = 2500 / 87 := by
    rw [profileN3DAngles_zero_zero_eq_fNumberZero (by rw [fExample_def]; norm_num)
      (fun l ↦ lt_trans (by rw [fExample_def]; norm_num) (hz l))]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ex3DTableVertices i 2) = 3 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> simp [ex3DTableVertices_def]) ?_
      exact le_trans (by simp [ex3DTableVertices_def])
        (Finset.le_sup' (fun i ↦ ex3DTableVertices i 2) (Finset.mem_univ (2 : Fin 4)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ex3DTableVertices i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> simp [ex3DTableVertices_def] <;> norm_num)
      exact le_trans (Finset.inf'_le (fun i ↦ ex3DTableVertices i 2) (Finset.mem_univ (0 : Fin 4)))
        (by simp [ex3DTableVertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]; norm_num
  exact ⟨by rw [fExample_def]; norm_num, by rw [cExample_def]; norm_num,
    hnc, hz, ex3DTable_hplane, heq_infeas, hn00⟩

private lemma ex3DTable_solve_13_24_coords :
    let n1324 := solveTwoPairNormal fExample (ex3DTableVertices 0) (ex3DTableVertices 2)
      (ex3DTableVertices 1) (ex3DTableVertices 3)
    n1324 0 = 1 / 50 ∧ n1324 1 = -(3 / 100) := by
  rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
    ex3DTableVertices_def, fExample_def]
  simp; constructor <;> norm_num

private lemma ex3DTable_cand_bounds {i₁ j₁ i₂ j₂ : Fin 4} (u₀ u₁ rLo rHi : ℝ) {nLo nHi : ℝ}
    (hu₀ : solveTwoPairNormal fExample (ex3DTableVertices i₁) (ex3DTableVertices j₁)
        (ex3DTableVertices i₂) (ex3DTableVertices j₂) 0 = u₀)
    (hu₁ : solveTwoPairNormal fExample (ex3DTableVertices i₁) (ex3DTableVertices j₁)
        (ex3DTableVertices i₂) (ex3DTableVertices j₂) 1 = u₁)
    (hrLo : 0 ≤ rLo) (hrHi : 0 ≤ rHi) (hsq1 : rLo ^ 2 < 1 - u₀ ^ 2 - u₁ ^ 2)
    (hsq2 : 1 - u₀ ^ 2 - u₁ ^ 2 < rHi ^ 2)
    (Mlo Mhi mLo mHi : ℝ)
    (hMlo : ∃ i : Fin 4,
      Mlo ≤ (ex3DTableVertices i 0 * u₀ + ex3DTableVertices i 1 * u₁ +
        ex3DTableVertices i 2 * rLo - fExample) / ex3DTableVertices i 2)
    (hMhi : ∀ i : Fin 4,
      (ex3DTableVertices i 0 * u₀ + ex3DTableVertices i 1 * u₁ +
        ex3DTableVertices i 2 * rHi - fExample) / ex3DTableVertices i 2 ≤ Mhi)
    (hmlo : ∀ i : Fin 4,
      mLo ≤ (ex3DTableVertices i 0 * u₀ + ex3DTableVertices i 1 * u₁ +
        ex3DTableVertices i 2 * rLo - fExample) / ex3DTableVertices i 2)
    (hmhi : ∃ i : Fin 4,
      (ex3DTableVertices i 0 * u₀ + ex3DTableVertices i 1 * u₁ +
        ex3DTableVertices i 2 * rHi - fExample) / ex3DTableVertices i 2 ≤ mHi)
    (hM_diff : 0 ≤ Mlo - mHi) (hm_pos : 0 < Mlo + mLo)
    (hlo : nLo < (fExample / cExample) * (Mlo - mHi) / (Mhi + mHi))
    (hhi : (fExample / cExample) * (Mhi - mLo) / (Mlo + mLo) < nHi) :
    let cand := solveTwoPairNormal fExample (ex3DTableVertices i₁) (ex3DTableVertices j₁)
      (ex3DTableVertices i₂) (ex3DTableVertices j₂)
    nLo < profileN3D fExample cExample ex3DTableVertices cand ∧
      profileN3D fExample cExample ex3DTableVertices cand < nHi := by
  intro cand
  have hf : 0 < fExample := by rw [fExample_def]; norm_num
  have hc : 0 < cExample := by rw [cExample_def]; norm_num
  have hX2 : ∀ l : Fin 4, 0 < ex3DTableVertices l 2 := fun l ↦ by
    fin_cases l <;> simp [ex3DTableVertices_def]
  have hcand_eq : cand = vec3 u₀ u₁ (Real.sqrt (1 - u₀ ^ 2 - u₁ ^ 2)) := by
    rw [show cand = solveTwoPairNormal fExample (ex3DTableVertices i₁) (ex3DTableVertices j₁)
        (ex3DTableVertices i₂) (ex3DTableVertices j₂) from rfl]
    ext k; fin_cases k
    · change cand 0 = u₀; exact hu₀
    · change cand 1 = u₁; exact hu₁
    · rw [← hu₀, ← hu₁]; rfl
  rw [hcand_eq]
  exact profileN3D_bounds_of_lam_bounds Mlo Mhi mLo mHi nLo nHi hf hc hrLo hrHi hsq1 hsq2
    (fun l ↦ (ex3DTableVertices l 0 * u₀ + ex3DTableVertices l 1 * u₁ +
      ex3DTableVertices l 2 * rLo - fExample) / ex3DTableVertices l 2)
    (fun l ↦ (ex3DTableVertices l 0 * u₀ + ex3DTableVertices l 1 * u₁ +
      ex3DTableVertices l 2 * rHi - fExample) / ex3DTableVertices l 2)
    (lam_bounds_from_sqrt ex3DTableVertices hX2 hrLo hrHi hsq1 hsq2)
    hMlo hMhi hmlo hmhi hM_diff hm_pos hlo hhi

/-- Evaluation of all 7 Table 3 candidates (`E₁₂E₃₄`, `E₂₃E₁₄`, `E₁₃E₂₄`, `F₁₂₃V₄`, `F₂₄₃V₁`,
`F₁₃₄V₂`, `F₁₂₄V₃`) and extracted `(θ*, φ*)` angles of `E₁₃E₂₄` on `ex3DTableVertices`. -/
theorem ex3DTable_candidates_eval :
    let X := ex3DTableVertices
    let c1 := solveTwoPairNormal fExample (X 0) (X 1) (X 2) (X 3)
    let c2 := solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)
    let c3 := solveTwoPairNormal fExample (X 0) (X 3) (X 1) (X 2)
    let c4 := solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 2)
    let c5 := solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 3)
    let c6 := solveTwoPairNormal fExample (X 0) (X 2) (X 0) (X 3)
    let c7 := solveTwoPairNormal fExample (X 1) (X 2) (X 1) (X 3)
    (1235 / 100 < profileN3D fExample cExample X c1 ∧
        profileN3D fExample cExample X c1 < 1236 / 100) ∧
      (864 / 100 < profileN3D fExample cExample X c2 ∧
        profileN3D fExample cExample X c2 < 865 / 100) ∧
      (9074 / 100 < profileN3D fExample cExample X c3 ∧
        profileN3D fExample cExample X c3 < 9076 / 100) ∧
      (8818 / 100 < profileN3D fExample cExample X c4 ∧
        profileN3D fExample cExample X c4 < 8819 / 100) ∧
      (1075 / 100 < profileN3D fExample cExample X c5 ∧
        profileN3D fExample cExample X c5 < 1076 / 100) ∧
      (964 / 100 < profileN3D fExample cExample X c6 ∧
        profileN3D fExample cExample X c6 < 965 / 100) ∧
      (4291 / 100 < profileN3D fExample cExample X c7 ∧
        profileN3D fExample cExample X c7 < 4292 / 100) ∧
      (30004 / 1000000 < tiltAngleFromNormal c2 ∧ tiltAngleFromNormal c2 < 30006 / 1000000) ∧
      (-(20013 / 1000000) < swingAngleFromNormal c2 ∧
        swingAngleFromNormal c2 < -(20007 / 1000000)) := by
  intro X c1 c2 c3 c4 c5 c6 c7
  have hθ2 : 30004 / 1000000 < tiltAngleFromNormal c2 ∧
      tiltAngleFromNormal c2 < 30006 / 1000000 := by
    rw [tiltAngleFromNormal_def, ex3DTable_solve_13_24_coords.2, Real.arcsin_neg, neg_neg]
    exact arcsin_bounds_of_pos_3d (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hφ2 : -(20013 / 1000000) < swingAngleFromNormal c2 ∧
      swingAngleFromNormal c2 < -(20007 / 1000000) := by
    rw [swingAngleFromNormal_def, ex3DTable_solve_13_24_coords.1,
      show tiltAngleFromNormal c2 = Real.arcsin (3 / 100) by
        rw [tiltAngleFromNormal_def, ex3DTable_solve_13_24_coords.2, Real.arcsin_neg, neg_neg],
      Real.cos_arcsin]
    obtain ⟨hcs1, hcs2⟩ := sqrt_bounds_of_sq_3d (x := 1 - (3 / 100 : ℝ) ^ 2)
      (by norm_num : (0 : ℝ) ≤ 9995 / 10000) (by norm_num : (0 : ℝ) ≤ 9996 / 10000)
      (by norm_num) (by norm_num)
    have hq_lo : 20008 / 1000000 < (1 / 50 : ℝ) / Real.sqrt (1 - (3 / 100) ^ 2) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hq_hi : (1 / 50 : ℝ) / Real.sqrt (1 - (3 / 100) ^ 2) < 20011 / 1000000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have harc_lo : 20007 / 1000000 < Real.arcsin (20008 / 1000000) :=
      (arcsin_bounds_of_pos_3d (s := 20008 / 1000000) (a := 20007 / 1000000)
        (b := 20010 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).1
    have harc_hi : Real.arcsin (20011 / 1000000) < 20013 / 1000000 :=
      (arcsin_bounds_of_pos_3d (s := 20011 / 1000000) (a := 20010 / 1000000)
        (b := 20013 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)).2
    have hq_nn : 0 ≤ (1 / 50 : ℝ) / Real.sqrt (1 - (3 / 100) ^ 2) := by positivity
    have hm1 := Real.arcsin_lt_arcsin (by norm_num) hq_lo
      ((div_le_one (by linarith)).mpr (by linarith))
    have hm2 := Real.arcsin_lt_arcsin (by linarith) hq_hi (by norm_num)
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hθ2, hφ2⟩
  · refine ex3DTable_cand_bounds (u₀ := 1 / 35) (u₁ := -(3 / 140))
      (rLo := 499681 / 500000) (rHi := 999363 / 1000000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (3397767 / 3500000) (6795541 / 7000000) (3347767 / 3500000) (6695541 / 7000000)
      ⟨2, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := 1 / 50) (u₁ := -(3 / 100))
      (rLo := 999349 / 1000000) (rHi := 19987 / 20000)
      ex3DTable_solve_13_24_coords.1 ex3DTable_solve_13_24_coords.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (969349 / 1000000) (19387 / 20000) (959349 / 1000000) (19187 / 20000)
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := 1 / 5) (u₁ := -(3 / 20))
      (rLo := 193649 / 200000) (rHi := 3873 / 4000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (193649 / 200000) (3873 / 4000) (173649 / 200000) (3473 / 4000)
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := -(1 / 10)) (u₁ := 0)
      (rLo := 994987 / 1000000) (rHi := 248747 / 250000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (994987 / 1000000) (248747 / 250000) (894987 / 1000000) (223747 / 250000)
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨3, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := 1 / 80) (u₁ := -(3 / 160))
      (rLo := 199949 / 200000) (rHi := 3999 / 4000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (194949 / 200000) (3899 / 4000) (192449 / 200000) (3849 / 4000)
      ⟨2, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := 1 / 30) (u₁ := -(1 / 30))
      (rLo := 199777 / 200000) (rHi := 99889 / 100000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (579331 / 600000) (289667 / 300000) (1717993 / 1800000) (859001 / 900000)
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
  · refine ex3DTable_cand_bounds (u₀ := 1 / 20) (u₁ := -(3 / 40))
      (rLo := 995929 / 1000000) (rHi := 99593 / 100000)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DTableVertices_def, fExample_def]; simp; norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (995929 / 1000000) (99593 / 100000) (945929 / 1000000) (94593 / 100000)
      ⟨0, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [ex3DTableVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)

/-- Unique global optimality for the 3D Tetrahedron Example (`ex3DTableVertices`, Table 3): over
the entire feasible hemisphere `‖n‖ = 1 ∧ 0 ≤ n 2 ∧ ∀ l, f < ⟨X l, n⟩`, the unique global minimizer
is the `E₁₃E₂₄` normal `solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)`. -/
theorem ex3DTable_globalMin_unique :
    let X := ex3DTableVertices
    ∃ ns : EuclideanSpace ℝ (Fin 3),
      ns = solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) ∧
      ‖ns‖ = 1 ∧ 0 < ns 2 ∧ (∀ l : Fin 4, fExample < inner ℝ (X l) ns) ∧
      (∀ n : EuclideanSpace ℝ (Fin 3),
        ‖n‖ = 1 → 0 ≤ n 2 → (∀ l : Fin 4, fExample ≤ inner ℝ (X l) n) →
        profileN3D fExample cExample X ns ≤ profileN3D fExample cExample X n) ∧
      864 / 100 < profileN3D fExample cExample X ns ∧
      profileN3D fExample cExample X ns < 865 / 100 := by
  intro X
  obtain ⟨hf, hc, hnc, hz, hplane, heq_infeas, _⟩ := ex3DTable_joint_hypotheses
  obtain ⟨ns, hns_norm, hns2, hns_strict, hns_min, hns_cand⟩ :=
    exists_globalMin_profileN3D hf hc hnc hz hplane
  have hns2_pos : 0 < ns 2 := lt_of_le_of_ne hns2 fun h0 ↦
    heq_infeas ns h0.symm fun l ↦ le_of_lt (hns_strict l)
  have hmem := hns_cand hns2_pos
  have hc2_sub : solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) 0 ^ 2 +
      solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) 1 ^ 2 < 1 := by
    rw [ex3DTable_solve_13_24_coords.1, ex3DTable_solve_13_24_coords.2]; norm_num
  obtain ⟨hc2_norm, hc2_pos⟩ := solveTwoPairNormal_norm_and_pos hc2_sub
  have hc2_feas : ∀ l : Fin 4,
      fExample ≤ inner ℝ (X l) (solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)) := by
    intro l
    have hc2_2 : 9993 / 10000 <
        solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) 2 := by
      have h0 := ex3DTable_solve_13_24_coords.1
      have h1 := ex3DTable_solve_13_24_coords.2
      have hsq : solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) 2 ^ 2 =
          1 - (1 / 50) ^ 2 - (-(3 / 100)) ^ 2 := by
        have hnsq := norm_sq_euclid3 (solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3))
        rw [hc2_norm, one_pow, h0, h1] at hnsq; linarith
      nlinarith
    rw [inner_euclid3, ex3DTable_solve_13_24_coords.1, ex3DTable_solve_13_24_coords.2]
    dsimp only [X] at hc2_2 ⊢
    fin_cases l <;> (simp [ex3DTableVertices_def, fExample_def] at hc2_2 ⊢; nlinarith)
  have hle_c2 := hns_min _ hc2_norm hc2_pos.le hc2_feas
  obtain ⟨hc1_b, hc2_b, hc3_b, hc4_b, hc5_b, hc6_b, hc7_b, _, _⟩ := ex3DTable_candidates_eval
  rw [tetrahedronCandidates_def] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have hns_eq : ns = solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) := by
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [hc1_b.1, hc2_b.2]
    · rfl
    · linarith [hc3_b.1, hc2_b.2]
    · linarith [hc4_b.1, hc2_b.2]
    · linarith [hc5_b.1, hc2_b.2]
    · linarith [hc6_b.1, hc2_b.2]
    · linarith [hc7_b.1, hc2_b.2]
  subst hns_eq
  exact ⟨solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3), rfl, hns_norm, hns2_pos,
    hns_strict, hns_min, hc2_b.1, hc2_b.2⟩

/-- Discrepancy witness for the printed 3D tetrahedron (`ex3DPrintedVertices`, lines 724–728):
the printed vertices satisfy `IsNonCoplanar4` and all plane-distance bounds (`hplane`), yet give
`n(0, 0) = 1000 / 69 ≈ 14.49`, `F₁₂₄V₃` below `12.35`, `E₁₃E₂₄` above `37`, and exceed `100`
at Table 3's `E₁₃E₂₄` normal `(1 / 50, -3 / 100, √(9987 / 10000))`. -/
theorem ex3DPrinted_discrepancy :
    let X := ex3DPrintedVertices
    IsNonCoplanar4 X ∧
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        fExample < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
          ‖cross3 (X j - X i) (X k - X i)‖) ∧
      profileN3DAngles fExample cExample X 0 0 = 1000 / 69 ∧
      profileN3D fExample cExample X
        (solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 3)) < 1235 / 100 ∧
      37 < profileN3D fExample cExample X
        (solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)) ∧
      100 < profileN3D fExample cExample X
        (vec3 (1 / 50) (-(3 / 100)) (Real.sqrt (1 - (1 / 50) ^ 2 - (-(3 / 100)) ^ 2))) := by
  intro X
  have hf : 0 < fExample := by rw [fExample_def]; norm_num
  have hc : 0 < cExample := by rw [cExample_def]; norm_num
  have hnc : IsNonCoplanar4 X := by
    rw [isNonCoplanar4_def, inner_euclid3]
    simp [X, ex3DPrintedVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    norm_num
  have hplane : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      fExample < |inner ℝ (X i) (cross3 (X j - X i) (X k - X i))| /
        ‖cross3 (X j - X i) (X k - X i)‖ := by
    intro i j k hij hik hjk
    refine plane_dist_gt_of_sq (by rw [fExample_def]; norm_num) ?_
    rw [norm_sq_euclid3, inner_euclid3, fExample_def]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
        (simp [X, ex3DPrintedVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two];
          norm_num)
  have hz : ∀ l : Fin 4, 0 < X l 2 := fun l ↦ by
    fin_cases l <;> simp [X, ex3DPrintedVertices_def]
  have hn00 : profileN3DAngles fExample cExample X 0 0 = 1000 / 69 := by
    rw [profileN3DAngles_zero_zero_eq_fNumberZero hf hz]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2) = 3 / 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> simp [X, ex3DPrintedVertices_def] <;> norm_num) ?_
      exact le_trans (by simp [X, ex3DPrintedVertices_def])
        (Finset.le_sup' (fun i ↦ X i 2) (Finset.mem_univ (2 : Fin 4)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> simp [X, ex3DPrintedVertices_def] <;> norm_num)
      exact le_trans (Finset.inf'_le (fun i ↦ X i 2) (Finset.mem_univ (0 : Fin 4)))
        (by simp [X, ex3DPrintedVertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]; norm_num
  have hc_f124_eq : solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 3) =
      vec3 (-(1 / 70)) 0 (Real.sqrt (1 - (-(1 / 70)) ^ 2 - 0 ^ 2)) := by
    set s := solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 3)
    have h0 : s 0 = -(1 / 70) := by
      dsimp only [s, X]
      rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DPrintedVertices_def, fExample_def]
      simp; norm_num
    have h1 : s 1 = 0 := by
      dsimp only [s, X]
      rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DPrintedVertices_def, fExample_def]
      simp
    ext k; fin_cases k <;> [exact h0; exact h1; (rw [← h0, ← h1]; rfl)]
  have hc_e1324_eq : solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3) =
      vec3 (-(1 / 28)) (-(3 / 280))
        (Real.sqrt (1 - (-(1 / 28)) ^ 2 - (-(3 / 280)) ^ 2)) := by
    set s := solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)
    have h0 : s 0 = -(1 / 28) := by
      dsimp only [s, X]
      rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DPrintedVertices_def, fExample_def]
      simp; norm_num
    have h1 : s 1 = -(3 / 280) := by
      dsimp only [s, X]
      rw [solveTwoPairNormal_def, twoPairDet_def, edgeConstraintVec_def, edgeConstraintVec_def,
        ex3DPrintedVertices_def, fExample_def]
      simp; norm_num
    ext k; fin_cases k <;> [exact h0; exact h1; (rw [← h0, ← h1]; rfl)]
  have hF124 : profileN3D fExample cExample X
      (solveTwoPairNormal fExample (X 0) (X 1) (X 0) (X 3)) < 1235 / 100 := by
    rw [hc_f124_eq]
    refine (profileN3D_bounds_of_lam_bounds (6799279 / 7000000) (3399643 / 3500000)
      (6699279 / 7000000) (3349643 / 3500000) 0 (1235 / 100) hf hc (by norm_num) (by norm_num)
      (by norm_num : (999897 / 1000000 : ℝ) ^ 2 < _)
      (by norm_num : _ < (499949 / 500000 : ℝ) ^ 2)
      (fun l ↦ (X l 0 * (-(1 / 70)) + X l 1 * 0 + X l 2 * (999897 / 1000000) - fExample) / X l 2)
      (fun l ↦ (X l 0 * (-(1 / 70)) + X l 1 * 0 + X l 2 * (499949 / 500000) - fExample) / X l 2)
      (lam_bounds_from_sqrt X hz (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ⟨2, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      ⟨0, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).2
  have hE1324 : 37 < profileN3D fExample cExample X
      (solveTwoPairNormal fExample (X 0) (X 2) (X 1) (X 3)) := by
    rw [hc_e1324_eq]
    refine (profileN3D_bounds_of_lam_bounds (68451 / 70000) (34229 / 35000)
      (65451 / 70000) (32729 / 35000) 37 100 hf hc (by norm_num) (by norm_num)
      (by norm_num : (9993 / 10000 : ℝ) ^ 2 < _) (by norm_num : _ < (4997 / 5000 : ℝ) ^ 2)
      (fun l ↦ (X l 0 * (-(1 / 28)) + X l 1 * (-(3 / 280)) +
        X l 2 * (9993 / 10000) - fExample) / X l 2)
      (fun l ↦ (X l 0 * (-(1 / 28)) + X l 1 * (-(3 / 280)) +
        X l 2 * (4997 / 5000) - fExample) / X l 2)
      (lam_bounds_from_sqrt X hz (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ⟨0, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  have htab_bad : 100 < profileN3D fExample cExample X
      (vec3 (1 / 50) (-(3 / 100)) (Real.sqrt (1 - (1 / 50) ^ 2 - (-(3 / 100)) ^ 2))) := by
    refine (profileN3D_bounds_of_lam_bounds (9693 / 10000) (4847 / 5000)
      (8493 / 10000) (4247 / 5000) 100 200 hf hc (by norm_num) (by norm_num)
      (by norm_num : (9993 / 10000 : ℝ) ^ 2 < _) (by norm_num : _ < (4997 / 5000 : ℝ) ^ 2)
      (fun l ↦ (X l 0 * (1 / 50) + X l 1 * (-(3 / 100)) +
        X l 2 * (9993 / 10000) - fExample) / X l 2)
      (fun l ↦ (X l 0 * (1 / 50) + X l 1 * (-(3 / 100)) +
        X l 2 * (4997 / 5000) - fExample) / X l 2)
      (lam_bounds_from_sqrt X hz (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ⟨0, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      (fun l ↦ by fin_cases l <;> (simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num))
      ⟨1, by simp [X, ex3DPrintedVertices_def, fExample_def]; norm_num⟩
      (by norm_num) (by norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  exact ⟨hnc, hplane, hn00, hF124, hE1324, htab_bad⟩

end Example3D

/-! ### Joint non-vacuity witnesses for Algorithm 1 and Thick-Lens solvers -/

section PipelineWitnesses

/-- Non-degenerate intended-domain witness jointly satisfying all hypotheses of
`algo1_pipeline_soundness` on a genuinely tilted 3D sharp focus plane (`nSF = (1, -1, 3)`). -/
theorem algo1_nondegenerate_witness :
    let f : ℝ := 1 / 20
    let nS := vec3 0 0 1
    let nSF := vec3 1 (-1) 3
    let Y := vec3 0 0 1
    ∃ nL : EuclideanSpace ℝ (Fin 3), ‖nL‖ = 1 ∧
      let W := hingeLineBase nS nSF Y
      let U := scheimpflugBase nL nSF W
      let S := vec3 0 0 (sensorCenterZ nS U 0 0)
      sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL ∧
      ∀ X ∈ sharpFocusPlane Y nSF, X ∉ frontFocalPlane f nL →
        thinLensConjugate f nL X ∈ sensorPlane S nS := by
  intro f nS nSF Y
  have hcrossSF : cross3 nSF nS ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [nS, nSF, cross3_apply_zero] at h1
  have hW_eq : hingeLineBase nS nSF Y = vec3 (3 / 2) (-(3 / 2)) 0 := by
    rw [hingeLineBase_def, minNormTwoPlaneSol_def]
    have h1 : inner ℝ Y nSF = 3 := by rw [inner_vec3]; simp
    have h3 : ‖nS‖ ^ 2 = 1 := by rw [norm_vec3_sq]; norm_num
    have h4 : ‖cross3 nS nSF‖ ^ 2 = 2 := by
      rw [norm_sq_euclid3]; simp [nS, nSF, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
      norm_num
    rw [h1, h3, h4]
    ext i; fin_cases i <;> simp [nS, nSF]; norm_num
  have hVW : cross3 (hingeLineDir nSF nS) (hingeLineBase nS nSF Y) ≠ 0 := by
    rw [hingeLineDir_def, hW_eq]
    intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    simp [nS, nSF, cross3_apply_two] at h2
  have hnorm : ‖minNormTwoPlaneSol (hingeLineBase nS nSF Y) (hingeLineDir nSF nS) f 0‖ ≤ 1 := by
    rw [hingeLineDir_def, hW_eq]
    have hVW0 : inner ℝ (vec3 (3 / 2) (-(3 / 2)) 0) (cross3 nSF nS) = 0 := by
      rw [inner_euclid3]; simp [nS, nSF]
    have hV2 : ‖cross3 nSF nS‖ ^ 2 = 2 := by
      rw [norm_sq_euclid3]; simp [nS, nSF, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
      norm_num
    have hW2 : ‖vec3 (3 / 2) (-(3 / 2)) 0‖ ^ 2 = 9 / 2 := by rw [norm_vec3_sq]; norm_num
    have hcross2 : ‖cross3 (vec3 (3 / 2) (-(3 / 2)) 0) (cross3 nSF nS)‖ ^ 2 = 9 := by
      rw [norm_sq_euclid3]
      simp [nS, nSF, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
    have hsq : ‖minNormTwoPlaneSol (vec3 (3 / 2) (-(3 / 2)) 0) (cross3 nSF nS) f 0‖ ^ 2 =
        1 / 1800 := by
      rw [minNormTwoPlaneSol_def, hVW0, hV2, hcross2, norm_sq_euclid3]
      simp [f, nS, nSF]; norm_num
    nlinarith [norm_nonneg (minNormTwoPlaneSol (vec3 (3 / 2) (-(3 / 2)) 0) (cross3 nSF nS) f 0)]
  have hdist : |inner ℝ Y nSF| ≠ ‖nSF‖ * |f| := by
    have hY : |inner ℝ Y nSF| = 3 := by rw [inner_vec3]; simp
    have hnSF : ‖nSF‖ ^ 2 = 11 := by rw [norm_vec3_sq]; norm_num
    intro hEq
    have hsq := congrArg (· ^ 2) hEq
    rw [hY, mul_pow, hnSF, show |f| ^ 2 = 1 / 400 by rw [sq_abs]; simp [f]; norm_num] at hsq
    norm_num at hsq
  exact algo1_pipeline_soundness (by simp [f]) (by simp [nS]) hcrossSF hVW hnorm hdist

/-- Non-degenerate intended-domain witness jointly satisfying `solveRearStandardFromLens_sound`
with tilted front standard `nL = lensNormal (1 / 10) (1 / 20)`. -/
theorem rearStandard_nondegenerate_witness :
    let f : ℝ := 1 / 20
    let nL := lensNormal (1 / 10) (1 / 20)
    let nSF := vec3 0 0 1
    let Y := vec3 0 0 1
    let nS := rearStandardNormalFromLens f nL nSF Y
    let S := minNormTwoPlaneSol nL nSF 0 (inner ℝ Y nSF)
    ‖nS‖ = 1 ∧
      sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL ∧
      ∀ X ∈ sharpFocusPlane Y nSF, X ∉ frontFocalPlane f nL →
        thinLensConjugate f nL X ∈ sensorPlane S nS := by
  intro f nL nSF Y
  have hsin10 : 0 < Real.sin (1 / 10 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have hcrossL : cross3 nL nSF ≠ 0 := by
    intro h0
    have h_zero := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [nL, nSF, cross3_apply_zero] at h_zero
    linarith
  have hY : inner ℝ Y nSF ≠ 0 := by rw [inner_vec3]; simp
  exact solveRearStandardFromLens_sound (by simp [f]) hcrossL hY

/-- Non-degenerate thick-lens fixed-point witness (`tL ≠ 0`, `dH ≠ 0`, `θs = arcsin (1 / 10) ≠ 0`)
jointly satisfying every hypothesis of `thickLensFixedPoint_sound`. -/
theorem thickLensFixedPoint_nondegenerate_witness :
    let f : ℝ := 1 / 20
    let θs := Real.arcsin (1 / 10)
    let φs : ℝ := 0
    let L : EuclideanSpace ℝ (Fin 3) := 0
    let tL := vec3 0 (1 / 100) (1 / 50)
    let dH : ℝ := 1 / 100
    let nS := vec3 0 0 1
    let nSF := vec3 0 (-1) 2
    let Y := frontNodalFront L θs φs tL dH + vec3 0 (-(1 / 2)) 0
    let H' := frontNodalRear L θs φs tL
    let H := frontNodalFront L θs φs tL dH
    let nL := lensNormal θs φs
    let W0 := thickLensHingeBase L tL dH nS nSF Y θs φs
    let U0 := scheimpflugBase nL nSF W0
    let S := vec3 0 0 (sensorCenterZ nS (H' + U0) 0 0)
    thickLensFixedPointNormal f L tL dH nS nSF Y θs φs = lensNormal θs φs ∧
      sharpFocusPlane Y nSF = thickConjugateFocusPlane f H' H S nS nL ∧
      ∀ X ∈ sharpFocusPlane Y nSF, inner ℝ (X - H) nL ≠ f →
        thickLensConjugate f H' H nL X ∈ sensorPlane S nS := by
  intro f θs φs L tL dH nS nSF Y H' H nL W0 U0 S
  have hsin : Real.sin θs = 1 / 10 :=
    Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have hcos : Real.cos θs = Real.sqrt (99 / 100) := by
    rw [show θs = Real.arcsin (1 / 10) from rfl, Real.cos_arcsin]; norm_num
  have hcrossSF : cross3 nSF nS ≠ 0 := by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [nS, nSF, cross3_apply_zero] at h0'
  have hW0_eq : W0 = vec3 0 (-(1 / 2)) 0 := by
    rw [show W0 = thickLensHingeBase L tL dH nS nSF Y θs φs from rfl, thickLensHingeBase_def,
      minNormTwoPlaneSol_def]
    have hY_sub : Y - frontNodalFront L θs φs tL dH = vec3 0 (-(1 / 2)) 0 := by
      dsimp only [Y]; abel
    have h1 : inner ℝ (Y - frontNodalFront L θs φs tL dH) nSF = 1 / 2 := by
      rw [hY_sub, inner_vec3]; simp
    have h2 : inner ℝ nS nSF = 2 := by rw [inner_vec3]; simp
    have h3 : ‖nS‖ ^ 2 = 1 := by rw [norm_vec3_sq]; norm_num
    have h4 : ‖cross3 nS nSF‖ ^ 2 = 1 := by
      rw [norm_sq_euclid3]; simp [nS, nSF, cross3_apply_zero, cross3_apply_one, cross3_apply_two]
    rw [h1, h2, h3, h4]
    ext i; fin_cases i <;> simp [nS, nSF]
  have hVW : cross3 (hingeLineDir nSF nS) W0 ≠ 0 := by
    rw [hingeLineDir_def, hW0_eq]
    intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    simp [nS, nSF, cross3_apply_two] at h2
  have hfix : thickLensFixedPointNormal f L tL dH nS nSF Y θs φs = lensNormal θs φs := by
    rw [thickLensFixedPointNormal_def]
    change (let W := W0; let V := hingeLineDir nSF nS; let Vtilde := minNormTwoPlaneSol W V f 0
      let Wtilde := cross3 V W; let t := Real.sqrt (1 - ‖Vtilde‖ ^ 2) / ‖Wtilde‖
      Vtilde + t • Wtilde) = lensNormal θs φs
    have hV : hingeLineDir nSF nS = vec3 (-1) 0 0 := by
      rw [hingeLineDir_def]; ext i; fin_cases i <;> simp [nS, nSF]
    have hVtilde : minNormTwoPlaneSol W0 (hingeLineDir nSF nS) f 0 = vec3 0 (-(1 / 10)) 0 := by
      rw [hW0_eq, hV, minNormTwoPlaneSol_def]
      have h1 : inner ℝ (vec3 0 (-(1 / 2)) 0) (vec3 (-1) 0 0) = 0 := by
        rw [inner_vec3]; norm_num
      have h2 : ‖vec3 (-1) 0 0‖ ^ 2 = 1 := by rw [norm_vec3_sq]; norm_num
      have h3 : ‖cross3 (vec3 0 (-(1 / 2)) 0) (vec3 (-1) 0 0)‖ ^ 2 = 1 / 4 := by
        rw [norm_sq_euclid3]; simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]
        norm_num
      rw [h1, h2, h3]
      ext i; fin_cases i <;> simp [f]; norm_num
    have hWtilde : cross3 (hingeLineDir nSF nS) W0 = vec3 0 0 (1 / 2) := by
      rw [hV, hW0_eq]; ext i; fin_cases i <;> simp
    have hnormVt : ‖minNormTwoPlaneSol W0 (hingeLineDir nSF nS) f 0‖ ^ 2 = 1 / 100 := by
      rw [hVtilde, norm_vec3_sq]; norm_num
    have hnormWt : ‖cross3 (hingeLineDir nSF nS) W0‖ = 1 / 2 := by
      have hsq : ‖cross3 (hingeLineDir nSF nS) W0‖ ^ 2 = 1 / 4 := by
        rw [hWtilde, norm_vec3_sq]; norm_num
      nlinarith [norm_nonneg (cross3 (hingeLineDir nSF nS) W0)]
    dsimp only
    rw [hnormVt, hnormWt, hVtilde, hWtilde]
    ext i; fin_cases i
    · simp [φs]
    · simp [hsin]
    · simp [φs, hcos]
      norm_num
  have hdist : |inner ℝ (Y - frontNodalFront L θs φs tL dH) nSF| ≠ ‖nSF‖ * |f| := by
    have hY_sub : Y - frontNodalFront L θs φs tL dH = vec3 0 (-(1 / 2)) 0 := by
      dsimp only [Y]; abel
    have hlhs : |inner ℝ (Y - frontNodalFront L θs φs tL dH) nSF| = 1 / 2 := by
      rw [hY_sub, inner_vec3]; simp
    have hnSF : ‖nSF‖ ^ 2 = 5 := by rw [norm_vec3_sq]; norm_num
    intro hEq
    have hsq := congrArg (· ^ 2) hEq
    rw [hlhs, mul_pow, hnSF, show |f| ^ 2 = 1 / 400 by rw [sq_abs]; simp [f]; norm_num] at hsq
    norm_num at hsq
  exact ⟨hfix, thickLensFixedPoint_sound (s₁ := 0) (s₂ := 0) (by simp [f]) (by simp [nS])
    hcrossSF hVW hfix hdist⟩

end PipelineWitnesses

end Papers.arxiv_1102_0048.ViewCamera.NumericalExamples

end
