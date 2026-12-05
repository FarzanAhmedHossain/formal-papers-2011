module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.TiltEnumeration2D

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Dimensional Numerical Examples and Benchmarks (Section 3.3.3)

Formalization of the 2D numerical experiments in Section 3.3.3 (`egpaper_for_review.tex`),
including Examples 1–3, Tables 1–2, Remark 7, exact global optimality certifications over the full
FFP domain, failure of Eq. (15) in Example 3, and discrepancy witnesses between the printed
Example 1 vertices (`X² = (0, 3, 1)`, `X³ = (0, 0, 1.5)`) and Table 1's swapped/transposed
vertices (`X² = (0, 0, 1.5)`, `X³ = (0, 1, 3)`) as well as the prose contact-label slips.

## Main declarations

* Optical parameters (`f = 0.05 m`, `c = 3 × 10⁻⁵ m`):
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.fExample`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.cExample`.
* Section 3.3.3, Example 1 and Table 1:
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1TableVertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1PrintedVertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1Table_joint_hypotheses`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1Table_candidateAngles_eval`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1Table_globalMin_unique`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex1Printed_discrepancy`.
* Section 3.3.3, Example 2 and Table 2:
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex2Vertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex2_joint_hypotheses`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex2_candidateAngles_eval`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex2_globalMin_unique`.
* Section 3.3.3, Example 3 and Remark 7 (failure of Eq. (15) and interior `V₁V₃` optimum):
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3Vertices`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3_h001_suboptimal_edge_contacts`,
  `Papers.arxiv_1102_0048.ViewCamera.NumericalExamples.ex3_h0005_no_edge_contacts`.

## Source correspondence

* Section 3.3.3, Example 1 and Table 1 (lines 491–546):
  `ex1Table_globalMin_unique`, `ex1Printed_discrepancy`.
* Section 3.3.3, Example 2 and Table 2 (lines 548–589):
  `ex2_candidateAngles_eval`, `ex2_globalMin_unique`.
* Section 3.3.3, Example 3 and Remark 7 (lines 591–616):
  `ex3_h001_suboptimal_edge_contacts`, `ex3_h0005_no_edge_contacts`.

## Formalization notes

* Line 511 prints `X¹ = (0, -1, 1)ᵀ`, `X² = (0, 3, 1)ᵀ`, `X³ = (0, 0, 1.5)ᵀ` (`ex1PrintedVertices`),
  which yield the Eq. (15) ratios `1`, `1.34`, `1.48` on lines 535–537 and have `n(0) = 1000 / 69`
  already globally optimal (`ex1Printed_discrepancy`). Table 1 (lines 520–532) and `n(0) = 28.74`
  (line 543) correspond to swapping indices 2 and 3 and transposing `(y, z)` to `X² = (0, 0, 1.5)ᵀ`,
  `X³ = (0, 1, 3)ᵀ` (`ex1TableVertices`).
* Line 541 names `E_{12}V_3` instead of `E_{13}V_2` as the minimal configuration for Example 1,
  and line 576 names `E_{13}V_2` instead of `E_{12}V_3` for Example 2 (`ex1Table_globalMin_unique`,
  `ex2_globalMin_unique`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.NumericalExamples

open Papers.arxiv_1102_0048.ViewCamera Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D
open scoped RealInnerProductSpace

/-! ### Common optical parameters and analytic bounding helpers -/

/-- Lens focal length `f = 0.05 m` (`50 mm`) used across Sections 3.3.3 and 3.4.3. -/
def fExample : ℝ := 1 / 20

/-- Definitional unfolding of `fExample`. -/
theorem fExample_def : fExample = 1 / 20 := rfl

/-- Circle of confusion diameter `c = 3 × 10⁻⁵ m` (`0.03 mm`) used across Sections 3.3.3
and 3.4.3. -/
def cExample : ℝ := 3 / 100000

/-- Definitional unfolding of `cExample`. -/
theorem cExample_def : cExample = 3 / 100000 := rfl

private lemma sin_lt_taylor5 {x : ℝ} (hx : 0 < x) :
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
    dsimp only [g] at hg0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, add_zero, Real.cos_zero, sub_self] at hg0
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
  dsimp only [h] at hh0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, Real.sin_zero, sub_self] at hh0
  linarith

private lemma arcsin_bounds_of_pos {s a b : ℝ} (hs1 : s ≤ 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hlo : a - a ^ 3 / 6 + a ^ 5 / 120 ≤ s) (hhi : s ≤ b - b ^ 3 / 6) :
    a < Real.arcsin s ∧ Real.arcsin s < b := by
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have ha_sq : a ^ 2 ≤ a := by nlinarith
  have ha_cb : a ^ 3 ≤ a := by nlinarith
  have ha5 : 0 ≤ a ^ 5 := by positivity
  have hs_ge : -1 ≤ s := by linarith
  have haIcc : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hbIcc : b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hsin_lt : Real.sin a < s := lt_of_lt_of_le (sin_lt_taylor5 ha0) hlo
  have hlt_sin : s < Real.sin b := lt_of_le_of_lt hhi (Real.sin_gt_sub_cube hb0)
  exact ⟨(Real.lt_arcsin_iff_sin_lt haIcc ⟨hs_ge, hs1⟩).mpr hsin_lt,
    (Real.arcsin_lt_iff_lt_sin ⟨hs_ge, hs1⟩ hbIcc).mpr hlt_sin⟩

private lemma sqrt_bounds_of_sq {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx0 : 0 ≤ x := le_trans (sq_nonneg a) h1.le
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  exact ⟨by nlinarith [Real.sqrt_nonneg x], by nlinarith [Real.sqrt_nonneg x]⟩

private lemma sep_gt_of_sq {f : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)} (_hf : 0 ≤ f)
    (hsq : f ^ 2 * ‖P - Q‖ ^ 2 < ‖cross3 P Q‖ ^ 2) : f < ‖cross3 P Q‖ / ‖P - Q‖ := by
  have hPQ : 0 < ‖P - Q‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hEq : P = Q := sub_eq_zero.mp h0
    subst hEq
    rw [cross3_self, norm_zero, zero_pow two_ne_zero] at hsq
    have : 0 ≤ f ^ 2 * ‖P - P‖ ^ 2 := by positivity
    linarith
  rw [lt_div_iff₀ hPQ]
  have hmul : (f * ‖P - Q‖) ^ 2 < ‖cross3 P Q‖ ^ 2 := by rw [mul_pow]; exact hsq
  nlinarith [norm_nonneg (P - Q), norm_nonneg (cross3 P Q)]

private lemma maxProjSlope_three {f θ : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (h0 : projSlope f θ (X 0) = a) (h1 : projSlope f θ (X 1) = b)
    (h2 : projSlope f θ (X 2) = c) :
    maxProjSlope f θ X = max a (max b c) := by
  rw [maxProjSlope_def]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> dsimp
    · rw [h0]; exact le_max_left _ _
    · rw [h1]; exact le_max_of_le_right (le_max_left _ _)
    · rw [h2]; exact le_max_of_le_right (le_max_right _ _)
  · refine max_le ?_ (max_le ?_ ?_)
    · rw [← h0]; exact Finset.le_sup' (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 0)
    · rw [← h1]; exact Finset.le_sup' (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 1)
    · rw [← h2]; exact Finset.le_sup' (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 2)

private lemma minProjSlope_three {f θ : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (h0 : projSlope f θ (X 0) = a) (h1 : projSlope f θ (X 1) = b)
    (h2 : projSlope f θ (X 2) = c) :
    minProjSlope f θ X = min a (min b c) := by
  rw [minProjSlope_def]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
  · refine le_min ?_ (le_min ?_ ?_)
    · rw [← h0]; exact Finset.inf'_le (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 0)
    · rw [← h1]; exact Finset.inf'_le (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 1)
    · rw [← h2]; exact Finset.inf'_le (fun i ↦ projSlope f θ (X i)) (Finset.mem_univ 2)
  · fin_cases i <;> dsimp
    · rw [h0]; exact min_le_left _ _
    · rw [h1]; exact min_le_of_right_le (min_le_left _ _)
    · rw [h2]; exact min_le_of_right_le (min_le_right _ _)

private lemma profileN_arcsin_bounds {f c s cLo cHi p₀ p₁ p₂ : ℝ} (nLo nHi : ℝ)
    {X : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hs_lo : -1 ≤ s) (hs_hi : s ≤ 1)
    (hcLo : 0 ≤ cLo) (hcHi : 0 ≤ cHi)
    (hsq1 : cLo ^ 2 < 1 - s ^ 2) (hsq2 : 1 - s ^ 2 < cHi ^ 2)
    (hz : ∀ i : Fin 3, 0 < X i 2)
    (hp₀ : (X 0 1 * s + f) / X 0 2 = p₀)
    (hp₁ : (X 1 1 * s + f) / X 1 2 = p₁)
    (hp₂ : (X 2 1 * s + f) / X 2 2 = p₂)
    (hden_lo : 0 < 2 * cLo - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂)))
    (hlo : nLo < (max p₀ (max p₁ p₂) - min p₀ (min p₁ p₂)) /
      (2 * cHi - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂))) * (f / c))
    (hhi : (max p₀ (max p₁ p₂) - min p₀ (min p₁ p₂)) /
      (2 * cLo - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂))) * (f / c) < nHi) :
    nLo < profileN f c X (Real.arcsin s) ∧ profileN f c X (Real.arcsin s) < nHi := by
  obtain ⟨hc1, hc2⟩ := sqrt_bounds_of_sq hcLo hcHi hsq1 hsq2
  have hcos : Real.cos (Real.arcsin s) = Real.sqrt (1 - s ^ 2) := Real.cos_arcsin s
  have hsin_eq : ∀ i : Fin 3, projSlope f (Real.arcsin s) (X i) = (X i 1 * s + f) / X i 2 :=
    fun i ↦ by rw [projSlope_def, Real.sin_arcsin hs_lo hs_hi]
  have hmax : maxProjSlope f (Real.arcsin s) X = max p₀ (max p₁ p₂) :=
    maxProjSlope_three ((hsin_eq 0).trans hp₀) ((hsin_eq 1).trans hp₁) ((hsin_eq 2).trans hp₂)
  have hmin : minProjSlope f (Real.arcsin s) X = min p₀ (min p₁ p₂) :=
    minProjSlope_three ((hsin_eq 0).trans hp₀) ((hsin_eq 1).trans hp₁) ((hsin_eq 2).trans hp₂)
  set uMax := max p₀ (max p₁ p₂)
  set uMin := min p₀ (min p₁ p₂)
  have hle : uMin ≤ uMax := le_trans (min_le_left _ _) (le_max_left _ _)
  have hprof : profileN f c X (Real.arcsin s) =
      (uMax - uMin) / (2 * Real.cos (Real.arcsin s) - (uMax + uMin)) * (f / c) := by
    rw [profileN_eq_reducedObj hf hz, hmax, hmin, reducedObj_def]
  have hden_mid : 0 < 2 * Real.cos (Real.arcsin s) - (uMax + uMin) := by linarith [hcos]
  have hdiff : 0 ≤ uMax - uMin := sub_nonneg.mpr hle
  have hfc : 0 < f / c := div_pos hf hc
  have hle_lo : (uMax - uMin) / (2 * cHi - (uMax + uMin)) ≤
      (uMax - uMin) / (2 * Real.cos (Real.arcsin s) - (uMax + uMin)) :=
    div_le_div_of_nonneg_left hdiff hden_mid (by linarith [hcos])
  have hle_hi : (uMax - uMin) / (2 * Real.cos (Real.arcsin s) - (uMax + uMin)) ≤
      (uMax - uMin) / (2 * cLo - (uMax + uMin)) :=
    div_le_div_of_nonneg_left hdiff hden_lo (by linarith [hcos])
  rw [hprof]
  exact ⟨lt_of_lt_of_le hlo (mul_le_mul_of_nonneg_right hle_lo hfc.le),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle_hi hfc.le) hhi⟩

private lemma ex_profileN_bounds (X : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hz : ∀ i : Fin 3, 0 < X i 2)
    (s cLo cHi p₀ p₁ p₂ nLo nHi : ℝ)
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (hc1 : 0 ≤ cLo) (hc2 : 0 ≤ cHi)
    (hsq1 : cLo ^ 2 < 1 - s ^ 2) (hsq2 : 1 - s ^ 2 < cHi ^ 2)
    (h0 : (X 0 1 * s + fExample) / X 0 2 = p₀)
    (h1 : (X 1 1 * s + fExample) / X 1 2 = p₁)
    (h2 : (X 2 1 * s + fExample) / X 2 2 = p₂)
    (hd : 0 < 2 * cLo - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂)))
    (hlo : nLo < (max p₀ (max p₁ p₂) - min p₀ (min p₁ p₂)) /
      (2 * cHi - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂))) * (fExample / cExample))
    (hhi : (max p₀ (max p₁ p₂) - min p₀ (min p₁ p₂)) /
      (2 * cLo - (max p₀ (max p₁ p₂) + min p₀ (min p₁ p₂))) * (fExample / cExample) < nHi) :
    nLo < profileN fExample cExample X (Real.arcsin s) ∧
      profileN fExample cExample X (Real.arcsin s) < nHi :=
  profileN_arcsin_bounds nLo nHi (by rw [fExample_def]; norm_num)
    (by rw [cExample_def]; norm_num) hs1 hs2 hc1 hc2 hsq1 hsq2 hz h0 h1 h2 hd hlo hhi

/-! ### Section 3.3.3 — Example 1 and Table 1 -/

section Example1

/-- Vertices `[(0, -1, 1), (0, 0, 1.5), (0, 1, 3)]` matching Table 1 and `n(0) = 28.74` of
Example 1 (lines 520–543). -/
def ex1TableVertices : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 0 (-1) 1, vec3 0 0 (3 / 2), vec3 0 1 3]

/-- Definitional unfolding of `ex1TableVertices`. -/
theorem ex1TableVertices_def :
    ex1TableVertices = ![vec3 0 (-1) 1, vec3 0 0 (3 / 2), vec3 0 1 3] := rfl

/-- Literally printed vertices `[(0, -1, 1), (0, 3, 1), (0, 0, 1.5)]` of Example 1 (line 511). -/
def ex1PrintedVertices : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 0 (-1) 1, vec3 0 3 1, vec3 0 0 (3 / 2)]

/-- Definitional unfolding of `ex1PrintedVertices`. -/
theorem ex1PrintedVertices_def :
    ex1PrintedVertices = ![vec3 0 (-1) 1, vec3 0 3 1, vec3 0 0 (3 / 2)] := rfl

private lemma ex1Table_isNonCollinear : IsNonCollinearYZ ex1TableVertices := by
  rw [isNonCollinearYZ_def, ex1TableVertices_def]; simp; norm_num

private lemma ex1Table_hsep :
    ∀ i j : Fin 3, i ≠ j →
      fExample < ‖cross3 (ex1TableVertices i) (ex1TableVertices j)‖ /
        ‖ex1TableVertices i - ex1TableVertices j‖ := by
  intro i j hij
  refine sep_gt_of_sq (by rw [fExample_def]; norm_num) ?_
  rw [norm_sq_euclid3, norm_sq_euclid3, fExample_def]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      (simp [ex1TableVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two];
        norm_num)

/-- Joint intended-domain satisfaction of all hypotheses of `exists_globalMin_profileN` and
`prop2_three_points_global` on `ex1TableVertices`, together with `n(0) = 2500 / 87 ≈ 28.74`. -/
theorem ex1Table_joint_hypotheses :
    0 < fExample ∧ 0 < cExample ∧
      (∀ i : Fin 3, ex1TableVertices i 0 = 0) ∧
      (∀ i : Fin 3, fExample < ex1TableVertices i 2) ∧
      IsNonCollinearYZ ex1TableVertices ∧
      (Pairwise fun i j ↦ ex1TableVertices i ≠ ex1TableVertices j) ∧
      (∀ i j : Fin 3, i ≠ j →
        fExample < ‖cross3 (ex1TableVertices i) (ex1TableVertices j)‖ /
          ‖ex1TableVertices i - ex1TableVertices j‖) ∧
      ((∃ i : Fin 3, -fExample ≤ ex1TableVertices i 1) ∧
        (∃ j : Fin 3, ex1TableVertices j 1 ≤ fExample)) ∧
      profileN fExample cExample ex1TableVertices 0 = 2500 / 87 ∧
      2873 / 100 < profileN fExample cExample ex1TableVertices 0 ∧
      profileN fExample cExample ex1TableVertices 0 < 2874 / 100 := by
  have hz : ∀ i : Fin 3, fExample < ex1TableVertices i 2 := fun i ↦ by
    fin_cases i <;> (simp [ex1TableVertices_def, fExample_def]; norm_num)
  have hn0 : profileN fExample cExample ex1TableVertices 0 = 2500 / 87 := by
    rw [profileN_zero_eq_fNumberZero (fun i ↦ lt_trans (by rw [fExample_def]; norm_num) (hz i))]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ex1TableVertices i 2) = 3 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> simp [ex1TableVertices_def]) ?_
      exact le_trans (by simp [ex1TableVertices_def])
        (Finset.le_sup' (fun i ↦ ex1TableVertices i 2) (Finset.mem_univ (2 : Fin 3)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ex1TableVertices i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [simp [ex1TableVertices_def];
          (simp [ex1TableVertices_def]; norm_num); simp [ex1TableVertices_def]])
      exact le_trans (Finset.inf'_le (fun i ↦ ex1TableVertices i 2) (Finset.mem_univ (0 : Fin 3)))
        (by simp [ex1TableVertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]
    norm_num
  refine ⟨by rw [fExample_def]; norm_num, by rw [cExample_def]; norm_num,
    fun i ↦ by fin_cases i <;> simp [ex1TableVertices_def],
    hz, ex1Table_isNonCollinear, pairwise_ne_of_isNonCollinearYZ ex1Table_isNonCollinear,
    ex1Table_hsep,
    ⟨⟨1, by simp [ex1TableVertices_def, fExample_def]⟩,
      ⟨1, by simp [ex1TableVertices_def, fExample_def]⟩⟩,
    hn0, by rw [hn0]; norm_num, by rw [hn0]; norm_num⟩

/-- Evaluation of all three Table 1 candidate angles (`E₁₂V₃`, `E₁₃V₂`, `E₂₃V₁`) on
`ex1TableVertices`. -/
theorem ex1Table_candidateAngles_eval :
    let θ₁₂ := Real.arcsin (1 / 60)
    let θ₁₃ := Real.arcsin (1 / 40)
    let θ₂₃ := Real.arcsin (1 / 20)
    candidateAngles fExample ex1TableVertices = {θ₁₂, θ₁₃, θ₂₃} ∧
      (1666 / 100000 < θ₁₂ ∧ θ₁₂ < 1667 / 100000) ∧
      (2500 / 100000 < θ₁₃ ∧ θ₁₃ < 2501 / 100000) ∧
      (5000 / 100000 < θ₂₃ ∧ θ₂₃ < 5003 / 100000) ∧
      (952 / 100 < profileN fExample cExample ex1TableVertices θ₁₂ ∧
        profileN fExample cExample ex1TableVertices θ₁₂ < 953 / 100) ∧
      (715 / 100 < profileN fExample cExample ex1TableVertices θ₁₃ ∧
        profileN fExample cExample ex1TableVertices θ₁₃ < 716 / 100) ∧
      (2828 / 100 < profileN fExample cExample ex1TableVertices θ₂₃ ∧
        profileN fExample cExample ex1TableVertices θ₂₃ < 2829 / 100) := by
  intro θ₁₂ θ₁₃ θ₂₃
  have hcand : candidateAngles fExample ex1TableVertices = {θ₁₂, θ₁₃, θ₂₃} := by
    rw [candidateAngles_def]
    ext x
    simp only [Finset.mem_image, edgePairFinset_def, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) |
          (left; rw [candidateAngle_def, ex1TableVertices_def, fExample_def];
            simp; norm_num; rfl) |
          (right; left; rw [candidateAngle_def, ex1TableVertices_def, fExample_def];
            simp; norm_num; rfl) |
          (right; right; rw [candidateAngle_def, ex1TableVertices_def, fExample_def];
            simp; norm_num; rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, 1, by decide, ?_⟩
        rw [candidateAngle_def, ex1TableVertices_def, fExample_def]; simp; norm_num; rfl
      · refine ⟨0, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex1TableVertices_def, fExample_def]; simp; norm_num; rfl
      · refine ⟨1, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex1TableVertices_def, fExample_def]; simp; norm_num; rfl
  have hpos : ∀ i : Fin 3, 0 < ex1TableVertices i 2 := fun i ↦ by
    fin_cases i <;> simp [ex1TableVertices_def]
  have hbn := ex_profileN_bounds ex1TableVertices hpos
  refine ⟨hcand,
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    hbn (1 / 60) (9998 / 10000) (9999 / 10000) (1 / 30) (1 / 30) (1 / 45) (952 / 100) (953 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num),
    hbn (1 / 40) (9996 / 10000) (9997 / 10000) (1 / 40) (1 / 30) (1 / 40) (715 / 100) (716 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num),
    hbn (1 / 20) (9987 / 10000) (9988 / 10000) 0 (1 / 30) (1 / 30) (2828 / 100) (2829 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1TableVertices_def, fExample_def])
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by simp [ex1TableVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)⟩

/-- Unique global optimality for Example 1 (`ex1TableVertices`, Table 1): over the entire
FFP-feasible interval `[-π / 2, π / 2]`, the unique global minimizer is
`θ* = Real.arcsin (1 / 40)` (`E₁₃V₂`, NOT line 541's prose label `E₁₂V₃`). -/
theorem ex1Table_globalMin_unique :
    ∃ θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      θs = Real.arcsin (1 / 40) ∧
      (∀ i : Fin 3, isStrictInFrontOfFFP fExample θs (ex1TableVertices i)) ∧
      (∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        (∀ i : Fin 3, isInFrontOfFFP fExample θ (ex1TableVertices i)) →
          profileN fExample cExample ex1TableVertices θs ≤
            profileN fExample cExample ex1TableVertices θ) ∧
      715 / 100 < profileN fExample cExample ex1TableVertices θs ∧
      profileN fExample cExample ex1TableVertices θs < 716 / 100 := by
  obtain ⟨hf, hc, hX0, hz, _, hdist, hsep, hstrad, _⟩ := ex1Table_joint_hypotheses
  obtain ⟨θs, hθs_Ioo, hθs_ffp, hθs_min, hcand⟩ :=
    exists_globalMin_profileN hf hc hX0 hz hdist hsep hstrad
  obtain ⟨hcand_eq, _, _, _, hn12, hn13, hn23⟩ := ex1Table_candidateAngles_eval
  have hθ₁₃_Icc : Real.arcsin (1 / 40) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin (1 / 40 : ℝ)],
      by linarith [Real.arcsin_le_pi_div_two (1 / 40 : ℝ)]⟩
  have hθ₁₃_ffp : ∀ i : Fin 3, isInFrontOfFFP fExample (Real.arcsin (1 / 40))
      (ex1TableVertices i) := fun i ↦ by
    have hcos_pos : 999 / 1000 < Real.cos (Real.arcsin (1 / 40)) := by
      rw [Real.cos_arcsin]
      exact (sqrt_bounds_of_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num) (by norm_num)).1
    rw [isInFrontOfFFP_def, inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
      Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1 / 40) (by norm_num : (1 / 40 : ℝ) ≤ 1)]
    fin_cases i <;> simp [ex1TableVertices_def, fExample_def] <;> nlinarith
  have hle_13 : profileN fExample cExample ex1TableVertices θs ≤
      profileN fExample cExample ex1TableVertices (Real.arcsin (1 / 40)) :=
    hθs_min (Real.arcsin (1 / 40)) hθ₁₃_Icc hθ₁₃_ffp
  rw [hcand_eq] at hcand
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
  have hθs_eq : θs = Real.arcsin (1 / 40) := by
    rcases hcand with rfl | rfl | rfl
    · linarith [hn12.1, hn13.2]
    · rfl
    · linarith [hn23.1, hn13.2]
  subst hθs_eq
  exact ⟨Real.arcsin (1 / 40), hθs_Ioo, rfl, hθs_ffp, hθs_min, hn13.1, hn13.2⟩

/-- Discrepancy witness for Example 1 (`ex1PrintedVertices`, line 511): the printed vertices
satisfy lines 535–537 (Eq. (15) ratios `1`, `√(9/5) ≈ 1.34`, `√(81/37) ≈ 1.48`), yet have
`n(0) = 1000 / 69 ≈ 14.49` and achieve their global minimum at `θ* = 0`, whereas at Table 1's
`θ₁₃ = Real.arcsin (1 / 40)` (`≈ 0.025002`) `profileN` exceeds `89` (not `7.16`). -/
theorem ex1Printed_discrepancy :
    ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 1)‖ /
        ‖ex1PrintedVertices 0 - ex1PrintedVertices 1‖ = 1 ∧
      (134 / 100 < ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
          ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ ∧
        ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
          ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ < 135 / 100) ∧
      (1479 / 1000 < ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
          ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ ∧
        ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
          ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ < 1480 / 1000) ∧
      profileN fExample cExample ex1PrintedVertices 0 = 1000 / 69 ∧
      89 < profileN fExample cExample ex1PrintedVertices (Real.arcsin (1 / 40)) ∧
      (∃ θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
        θs = 0 ∧
        ∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
          (∀ i : Fin 3, isInFrontOfFFP fExample θ (ex1PrintedVertices i)) →
            profileN fExample cExample ex1PrintedVertices θs ≤
              profileN fExample cExample ex1PrintedVertices θ) := by
  have hz : ∀ i : Fin 3, fExample < ex1PrintedVertices i 2 := fun i ↦ by
    fin_cases i <;> (simp [ex1PrintedVertices_def, fExample_def]; norm_num)
  have hpos : ∀ i : Fin 3, 0 < ex1PrintedVertices i 2 := fun i ↦
    lt_trans (by rw [fExample_def]; norm_num) (hz i)
  have hd01 : ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 1)‖ /
      ‖ex1PrintedVertices 0 - ex1PrintedVertices 1‖ = 1 := by
    have h1 : ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 1)‖ ^ 2 = 16 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]; norm_num
    have h2 : ‖ex1PrintedVertices 0 - ex1PrintedVertices 1‖ ^ 2 = 16 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def]; norm_num
    have h3 : ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 1)‖ = 4 := by
      nlinarith [norm_nonneg (cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 1))]
    have h4 : ‖ex1PrintedVertices 0 - ex1PrintedVertices 1‖ = 4 := by
      nlinarith [norm_nonneg (ex1PrintedVertices 0 - ex1PrintedVertices 1)]
    rw [h3, h4]; norm_num
  have hd02 : 134 / 100 < ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ ∧
      ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ < 135 / 100 := by
    have h1 : ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ ^ 2 = 9 / 4 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]; norm_num
    have h2 : ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ ^ 2 = 5 / 4 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def]; norm_num
    have hq_sq : (‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖) ^ 2 = 9 / 5 := by
      rw [div_pow, h1, h2]; norm_num
    have hnn : 0 ≤ ‖cross3 (ex1PrintedVertices 0) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 0 - ex1PrintedVertices 2‖ := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hd12 : 1479 / 1000 < ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ ∧
      ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ < 1480 / 1000 := by
    have h1 : ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ ^ 2 = 81 / 4 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]; norm_num
    have h2 : ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ ^ 2 = 37 / 4 := by
      rw [norm_sq_euclid3]; simp [ex1PrintedVertices_def]; norm_num
    have hq_sq : (‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖) ^ 2 = 81 / 37 := by
      rw [div_pow, h1, h2]; norm_num
    have hnn : 0 ≤ ‖cross3 (ex1PrintedVertices 1) (ex1PrintedVertices 2)‖ /
        ‖ex1PrintedVertices 1 - ex1PrintedVertices 2‖ := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hn0 : profileN fExample cExample ex1PrintedVertices 0 = 1000 / 69 := by
    rw [profileN_zero_eq_fNumberZero hpos]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ex1PrintedVertices i 2) = 3 / 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> [(simp [ex1PrintedVertices_def]; norm_num);
          (simp [ex1PrintedVertices_def]; norm_num); simp [ex1PrintedVertices_def]]) ?_
      exact le_trans (by simp [ex1PrintedVertices_def])
        (Finset.le_sup' (fun i ↦ ex1PrintedVertices i 2) (Finset.mem_univ (2 : Fin 3)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ex1PrintedVertices i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [simp [ex1PrintedVertices_def]; simp [ex1PrintedVertices_def];
          (simp [ex1PrintedVertices_def]; norm_num)])
      exact le_trans (Finset.inf'_le (fun i ↦ ex1PrintedVertices i 2) (Finset.mem_univ (0 : Fin 3)))
        (by simp [ex1PrintedVertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]
    norm_num
  have hf : 0 < fExample := by rw [fExample_def]; norm_num
  have hc : 0 < cExample := by rw [cExample_def]; norm_num
  have hbn := ex_profileN_bounds ex1PrintedVertices hpos
  have hn_tab : 89 < profileN fExample cExample ex1PrintedVertices (Real.arcsin (1 / 40)) :=
    (hbn (1 / 40) (9996 / 10000) (9997 / 10000) (1 / 40) (1 / 8) (1 / 30) 89 92
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  have hnc : IsNonCollinearYZ ex1PrintedVertices := by
    rw [isNonCollinearYZ_def, ex1PrintedVertices_def]; simp; norm_num
  have hsep : ∀ i j : Fin 3, i ≠ j →
      fExample < ‖cross3 (ex1PrintedVertices i) (ex1PrintedVertices j)‖ /
        ‖ex1PrintedVertices i - ex1PrintedVertices j‖ := fun i j hij ↦ by
    refine sep_gt_of_sq (by rw [fExample_def]; norm_num) ?_
    rw [norm_sq_euclid3, norm_sq_euclid3, fExample_def]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        (simp [ex1PrintedVertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two];
          norm_num)
  obtain ⟨θs, hθs_Ioo, _, hθs_min, hcand⟩ := exists_globalMin_profileN hf hc
    (fun i ↦ by fin_cases i <;> simp [ex1PrintedVertices_def])
    hz (pairwise_ne_of_isNonCollinearYZ hnc) hsep
    ⟨⟨2, by simp [ex1PrintedVertices_def, fExample_def]⟩,
      ⟨2, by simp [ex1PrintedVertices_def, fExample_def]⟩⟩
  have hn13 : 59 < profileN fExample cExample ex1PrintedVertices (Real.arcsin (1 / 60)) :=
    (hbn (1 / 60) (9998 / 10000) (9999 / 10000) (1 / 30) (1 / 10) (1 / 30) 59 61
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  have hn23 : 19 < profileN fExample cExample ex1PrintedVertices (Real.arcsin (-(1 / 180))) :=
    (hbn (-(1 / 180)) (9999 / 10000) 1 (1 / 18) (1 / 30) (1 / 30) 19 21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by simp [ex1PrintedVertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  have hcand_sub : candidateAngles fExample ex1PrintedVertices =
      {0, Real.arcsin (1 / 60), Real.arcsin (-(1 / 180))} := by
    rw [candidateAngles_def]; ext x
    simp only [Finset.mem_image, edgePairFinset_def, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) |
          (left; rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def];
            simp [Real.arcsin_zero]; done) |
          (right; left; rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def];
            simp; norm_num; done) |
          (right; right; rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def];
            simp; norm_num)
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, 1, by decide, ?_⟩
        rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def]
        simp [Real.arcsin_zero]
      · refine ⟨0, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def]; simp; norm_num
      · refine ⟨1, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex1PrintedVertices_def, fExample_def]; simp; norm_num
  have h0_le : profileN fExample cExample ex1PrintedVertices θs ≤ 1000 / 69 := by
    rw [← hn0]
    exact hθs_min 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ fun i ↦ by
      rw [isInFrontOfFFP_def, inner_euclid3]
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
        Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, zero_add, mul_one]
      exact (hz i).le
  rw [hcand_sub] at hcand
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
  have hθs_eq : θs = 0 := by
    rcases hcand with rfl | rfl | rfl
    · rfl
    · linarith
    · linarith
  exact ⟨hd01, hd02, hd12, hn0, hn_tab, θs, hθs_Ioo, hθs_eq, hθs_min⟩

end Example1

/-! ### Section 3.3.3 — Example 2 and Table 2 -/

section Example2

/-- Vertices `[(0, -0.1, 0.12), (0, 0, 0.19), (0, -0.0525, 0.17)]` of Example 2
(line 574, Table 2). -/
def ex2Vertices : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 0 (-(1 / 10)) (3 / 25), vec3 0 0 (19 / 100), vec3 0 (-(21 / 400)) (17 / 100)]

/-- Definitional unfolding of `ex2Vertices`. -/
theorem ex2Vertices_def :
    ex2Vertices =
      ![vec3 0 (-(1 / 10)) (3 / 25), vec3 0 0 (19 / 100), vec3 0 (-(21 / 400)) (17 / 100)] := rfl

private lemma ex2_isNonCollinear : IsNonCollinearYZ ex2Vertices := by
  rw [isNonCollinearYZ_def, ex2Vertices_def]; simp; norm_num

private lemma ex2_hsep :
    ∀ i j : Fin 3, i ≠ j →
      fExample < ‖cross3 (ex2Vertices i) (ex2Vertices j)‖ / ‖ex2Vertices i - ex2Vertices j‖ := by
  intro i j hij
  refine sep_gt_of_sq (by rw [fExample_def]; norm_num) ?_
  rw [norm_sq_euclid3, norm_sq_euclid3, fExample_def]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij |
      (simp [ex2Vertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num)

/-- Joint intended-domain satisfaction of all hypotheses of `exists_globalMin_profileN` on
`ex2Vertices`, together with `n(0) = 25000 / 129 ≈ 193.80`. -/
theorem ex2_joint_hypotheses :
    0 < fExample ∧ 0 < cExample ∧
      (∀ i : Fin 3, ex2Vertices i 0 = 0) ∧
      (∀ i : Fin 3, fExample < ex2Vertices i 2) ∧
      IsNonCollinearYZ ex2Vertices ∧
      (Pairwise fun i j ↦ ex2Vertices i ≠ ex2Vertices j) ∧
      (∀ i j : Fin 3, i ≠ j →
        fExample < ‖cross3 (ex2Vertices i) (ex2Vertices j)‖ /
          ‖ex2Vertices i - ex2Vertices j‖) ∧
      ((∃ i : Fin 3, -fExample ≤ ex2Vertices i 1) ∧
        (∃ j : Fin 3, ex2Vertices j 1 ≤ fExample)) ∧
      profileN fExample cExample ex2Vertices 0 = 25000 / 129 ∧
      19379 / 100 < profileN fExample cExample ex2Vertices 0 ∧
      profileN fExample cExample ex2Vertices 0 < 19380 / 100 := by
  have hz : ∀ i : Fin 3, fExample < ex2Vertices i 2 := fun i ↦ by
    fin_cases i <;> simp [ex2Vertices_def, fExample_def] <;> norm_num
  have hn0 : profileN fExample cExample ex2Vertices 0 = 25000 / 129 := by
    rw [profileN_zero_eq_fNumberZero (fun i ↦ lt_trans (by rw [fExample_def]; norm_num) (hz i))]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ex2Vertices i 2) = 19 / 100 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> [(simp [ex2Vertices_def]; norm_num); simp [ex2Vertices_def];
          (simp [ex2Vertices_def]; norm_num)]) ?_
      exact le_trans (by simp [ex2Vertices_def])
        (Finset.le_sup' (fun i ↦ ex2Vertices i 2) (Finset.mem_univ (1 : Fin 3)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ex2Vertices i 2) = 3 / 25 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> [simp [ex2Vertices_def]; (simp [ex2Vertices_def]; norm_num);
          (simp [ex2Vertices_def]; norm_num)])
      exact le_trans (Finset.inf'_le (fun i ↦ ex2Vertices i 2) (Finset.mem_univ (0 : Fin 3)))
        (by simp [ex2Vertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]
    norm_num
  refine ⟨by rw [fExample_def]; norm_num, by rw [cExample_def]; norm_num,
    fun i ↦ by fin_cases i <;> simp [ex2Vertices_def],
    hz, ex2_isNonCollinear, pairwise_ne_of_isNonCollinearYZ ex2_isNonCollinear, ex2_hsep,
    ⟨⟨1, by simp [ex2Vertices_def, fExample_def]⟩,
      ⟨1, by simp [ex2Vertices_def, fExample_def]⟩⟩,
    hn0, by rw [hn0]; norm_num, by rw [hn0]; norm_num⟩

/-- Evaluation of all three Table 2 candidate angles (`E₁₂V₃`, `E₁₃V₂`, `E₂₃V₁`) on
`ex2Vertices`. -/
theorem ex2_candidateAngles_eval :
    let θ₁₂ := Real.arcsin (7 / 38)
    let θ₁₃ := Real.arcsin (25 / 107)
    let θ₂₃ := Real.arcsin (40 / 399)
    candidateAngles fExample ex2Vertices = {θ₁₂, θ₁₃, θ₂₃} ∧
      (1852 / 10000 < θ₁₂ ∧ θ₁₂ < 1853 / 10000) ∧
      (2358 / 10000 < θ₁₃ ∧ θ₁₃ < 2359 / 10000) ∧
      (1004 / 10000 < θ₂₃ ∧ θ₂₃ < 1005 / 10000) ∧
      (2948 / 100 < profileN fExample cExample ex2Vertices θ₁₂ ∧
        profileN fExample cExample ex2Vertices θ₁₂ < 2950 / 100) ∧
      (4703 / 100 < profileN fExample cExample ex2Vertices θ₁₃ ∧
        profileN fExample cExample ex2Vertices θ₁₃ < 4705 / 100) ∧
      (8367 / 100 < profileN fExample cExample ex2Vertices θ₂₃ ∧
        profileN fExample cExample ex2Vertices θ₂₃ < 8368 / 100) := by
  intro θ₁₂ θ₁₃ θ₂₃
  have hcand : candidateAngles fExample ex2Vertices = {θ₁₂, θ₁₃, θ₂₃} := by
    rw [candidateAngles_def]; ext x
    simp only [Finset.mem_image, edgePairFinset_def, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) |
          (left; rw [candidateAngle_def, ex2Vertices_def, fExample_def]; simp; norm_num; rfl) |
          (right; left; rw [candidateAngle_def, ex2Vertices_def, fExample_def];
            simp; norm_num; rfl) |
          (right; right; rw [candidateAngle_def, ex2Vertices_def, fExample_def];
            simp; norm_num; rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨0, 1, by decide, ?_⟩
        rw [candidateAngle_def, ex2Vertices_def, fExample_def]; simp; norm_num; rfl
      · refine ⟨0, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex2Vertices_def, fExample_def]; simp; norm_num; rfl
      · refine ⟨1, 2, by decide, ?_⟩
        rw [candidateAngle_def, ex2Vertices_def, fExample_def]; simp; norm_num; rfl
  have hpos : ∀ i : Fin 3, 0 < ex2Vertices i 2 := fun i ↦ by
    fin_cases i <;> simp [ex2Vertices_def]
  have hbn := ex_profileN_bounds ex2Vertices hpos
  refine ⟨hcand,
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    arcsin_bounds_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    hbn (7 / 38) (9828 / 10000) (9830 / 10000) (5 / 19) (5 / 19) (613 / 2584)
      (2948 / 100) (2950 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num),
    hbn (25 / 107) (9723 / 10000) (9724 / 10000) (95 / 428) (5 / 19) (95 / 428)
      (4703 / 100) (4705 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num),
    hbn (40 / 399) (99495 / 100000) (99497 / 100000) (1595 / 4788) (5 / 19) (5 / 19)
      (8367 / 100) (8368 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by simp [ex2Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)⟩

/-- Unique global optimality for Example 2: over `[-π / 2, π / 2]`, the unique global minimizer
is `θ* = Real.arcsin (7 / 38)` (`E₁₂V₃`, resolving line 576's prose slip naming `E₁₃V₂`). -/
theorem ex2_globalMin_unique :
    ∃ θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      θs = Real.arcsin (7 / 38) ∧
      (∀ i : Fin 3, isStrictInFrontOfFFP fExample θs (ex2Vertices i)) ∧
      (∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        (∀ i : Fin 3, isInFrontOfFFP fExample θ (ex2Vertices i)) →
          profileN fExample cExample ex2Vertices θs ≤
            profileN fExample cExample ex2Vertices θ) ∧
      2948 / 100 < profileN fExample cExample ex2Vertices θs ∧
      profileN fExample cExample ex2Vertices θs < 2950 / 100 := by
  obtain ⟨hf, hc, hX0, hz, _, hdist, hsep, hstrad, _⟩ := ex2_joint_hypotheses
  obtain ⟨θs, hθs_Ioo, hθs_ffp, hθs_min, hcand⟩ :=
    exists_globalMin_profileN hf hc hX0 hz hdist hsep hstrad
  obtain ⟨hcand_eq, _, _, _, hn12, hn13, hn23⟩ := ex2_candidateAngles_eval
  have hθ₁₂_Icc : Real.arcsin (7 / 38) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.neg_pi_div_two_le_arcsin (7 / 38 : ℝ)],
      by linarith [Real.arcsin_le_pi_div_two (7 / 38 : ℝ)]⟩
  have hθ₁₂_ffp : ∀ i : Fin 3, isInFrontOfFFP fExample (Real.arcsin (7 / 38)) (ex2Vertices i) := by
    intro i
    have hcos_pos : 982 / 1000 < Real.cos (Real.arcsin (7 / 38)) := by
      rw [Real.cos_arcsin]
      exact (sqrt_bounds_of_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num) (by norm_num)).1
    rw [isInFrontOfFFP_def, inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
      Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 7 / 38) (by norm_num : (7 / 38 : ℝ) ≤ 1)]
    fin_cases i <;> simp [ex2Vertices_def, fExample_def] <;> nlinarith
  have hle_12 : profileN fExample cExample ex2Vertices θs ≤
      profileN fExample cExample ex2Vertices (Real.arcsin (7 / 38)) :=
    hθs_min (Real.arcsin (7 / 38)) hθ₁₂_Icc hθ₁₂_ffp
  rw [hcand_eq] at hcand
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcand
  have hθs_eq : θs = Real.arcsin (7 / 38) := by
    rcases hcand with rfl | rfl | rfl
    · rfl
    · linarith [hn13.1, hn12.2]
    · linarith [hn23.1, hn12.2]
  subst hθs_eq
  exact ⟨Real.arcsin (7 / 38), hθs_Ioo, rfl, hθs_ffp, hθs_min, hn12.1, hn12.2⟩

end Example2

/-! ### Section 3.3.3 — Example 3 (Violation of Eq. (15) and interior `V₁V₃` optimum) -/

section Example3

/-- Family of nearly origin-aligned triangles `[(0, 0, 1), (0, h, 1.5), (0, -h, 2)]` from
Example 3 (line 604) and Remark 7 (line 615). -/
def ex3Vertices (h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 0 0 1, vec3 0 h (3 / 2), vec3 0 (-h) 2]

/-- Definitional unfolding of `ex3Vertices`. -/
theorem ex3Vertices_def (h : ℝ) :
    ex3Vertices h = ![vec3 0 0 1, vec3 0 h (3 / 2), vec3 0 (-h) 2] := rfl

private lemma ex3_pair_eq_impossible {f a b d θ P_val Q_val k1 k2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdet : d ≠ 0)
    (h1 : P_val = (k1 * Real.sin θ + f) / a)
    (h2 : Q_val = (k2 * Real.sin θ + f) / b)
    (hrel : b * k1 - a * k2 = d) (habs : 1 < |f * (a - b) / d|) :
    P_val ≠ Q_val := by
  intro heq
  rw [h1, h2, div_eq_div_iff ha.ne' hb.ne'] at heq
  have hsin : d * Real.sin θ = f * (a - b) := by
    linear_combination heq - hrel * Real.sin θ
  have hsin_eq : Real.sin θ = f * (a - b) / d := eq_div_of_mul_eq hdet (by linarith)
  have hle : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  rw [hsin_eq] at hle
  linarith

/-- Example 3 with `h = 0.01`: Eq. (15) fails for pairs `(1, 2)` and `(1, 3)` (only `(2, 3)`
satisfies Eq. (15)), `(1, 2)` and `(1, 3)` have no edge-contact tilt angle, the unique edge
candidate `(2, 3)` at `θ = Real.arcsin (-(5 / 7))` gives `n > 27.03 > n(0) = 5000 / 231`, while
the strictly feasible interior `V₁V₃` tilt `θ_int = Real.arcsin (-(1 / 5))` achieves `n < 21.25`.
-/
theorem ex3_h001_suboptimal_edge_contacts :
    let X := ex3Vertices (1 / 100)
    let θ₂₃ := Real.arcsin (-(5 / 7))
    let θ_int := Real.arcsin (-(1 / 5))
    ‖cross3 (X 0) (X 1)‖ / ‖X 0 - X 1‖ < fExample ∧
      ‖cross3 (X 0) (X 2)‖ / ‖X 0 - X 2‖ < fExample ∧
      fExample < ‖cross3 (X 1) (X 2)‖ / ‖X 1 - X 2‖ ∧
      profileN fExample cExample X 0 = 5000 / 231 ∧
      (∀ θ : ℝ, projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 1)) ∧
      (∀ θ : ℝ, projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 2)) ∧
      (2703 / 100 < profileN fExample cExample X θ₂₃) ∧
      (∀ i : Fin 3, isStrictInFrontOfFFP fExample θ_int (X i)) ∧
      (projSlope fExample θ_int (X 2) < projSlope fExample θ_int (X 1) ∧
        projSlope fExample θ_int (X 1) < projSlope fExample θ_int (X 0)) ∧
      profileN fExample cExample X θ_int < 2125 / 100 := by
  intro X θ₂₃ θ_int
  have hpos : ∀ i : Fin 3, 0 < X i 2 := fun i ↦ by
    fin_cases i <;> simp [X, ex3Vertices_def]
  have hd01 : ‖cross3 (X 0) (X 1)‖ / ‖X 0 - X 1‖ < fExample := by
    have h1 : ‖cross3 (X 0) (X 1)‖ ^ 2 = 1 / 10000 := by
      rw [norm_sq_euclid3]; simp [X, ex3Vertices_def, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]; norm_num
    have h2 : ‖X 0 - X 1‖ ^ 2 = 2501 / 10000 := by
      rw [norm_sq_euclid3]; simp [X, ex3Vertices_def]; norm_num
    have hq_sq : (‖cross3 (X 0) (X 1)‖ / ‖X 0 - X 1‖) ^ 2 = 1 / 2501 := by
      rw [div_pow, h1, h2]; norm_num
    have hnn : 0 ≤ ‖cross3 (X 0) (X 1)‖ / ‖X 0 - X 1‖ := by positivity
    rw [fExample_def]; nlinarith
  have hd02 : ‖cross3 (X 0) (X 2)‖ / ‖X 0 - X 2‖ < fExample := by
    have h1 : ‖cross3 (X 0) (X 2)‖ ^ 2 = 1 / 10000 := by
      rw [norm_sq_euclid3]; simp [X, ex3Vertices_def, cross3_apply_zero, cross3_apply_one,
        cross3_apply_two]; norm_num
    have h2 : ‖X 0 - X 2‖ ^ 2 = 10001 / 10000 := by
      rw [norm_sq_euclid3]; simp [X, ex3Vertices_def]; norm_num
    have hq_sq : (‖cross3 (X 0) (X 2)‖ / ‖X 0 - X 2‖) ^ 2 = 1 / 10001 := by
      rw [div_pow, h1, h2]; norm_num
    have hnn : 0 ≤ ‖cross3 (X 0) (X 2)‖ / ‖X 0 - X 2‖ := by positivity
    rw [fExample_def]; nlinarith
  have hd12 : fExample < ‖cross3 (X 1) (X 2)‖ / ‖X 1 - X 2‖ := by
    refine sep_gt_of_sq (by rw [fExample_def]; norm_num) ?_
    rw [norm_sq_euclid3, norm_sq_euclid3, fExample_def]
    simp [X, ex3Vertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two]; norm_num
  have hn0 : profileN fExample cExample X 0 = 5000 / 231 := by
    rw [profileN_zero_eq_fNumberZero hpos]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2) = 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> (dsimp [X, ex3Vertices_def]; norm_num)) ?_
      exact le_trans (by simp [X, ex3Vertices_def])
        (Finset.le_sup' (fun i ↦ X i 2) (Finset.mem_univ (2 : Fin 3)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> (dsimp [X, ex3Vertices_def]; norm_num))
      exact le_trans (Finset.inf'_le (fun i ↦ X i 2) (Finset.mem_univ (0 : Fin 3)))
        (by simp [X, ex3Vertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]; norm_num
  have hneq01 : ∀ θ : ℝ, projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 1) := fun θ ↦
    ex3_pair_eq_impossible (f := fExample) (a := 1) (b := 3 / 2) (d := -(1 / 100)) (θ := θ)
      (k1 := 0) (k2 := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by rw [projSlope_def]; simp [X, ex3Vertices_def])
      (by rw [projSlope_def]; simp [X, ex3Vertices_def])
      (by ring) (by rw [fExample_def]; norm_num)
  have hneq02 : ∀ θ : ℝ, projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 2) := fun θ ↦
    ex3_pair_eq_impossible (f := fExample) (a := 1) (b := 2) (d := 1 / 100) (θ := θ)
      (k1 := 0) (k2 := -(1 / 100)) (by norm_num) (by norm_num) (by norm_num)
      (by rw [projSlope_def]; simp [X, ex3Vertices_def])
      (by rw [projSlope_def]; simp [X, ex3Vertices_def])
      (by ring) (by rw [fExample_def]; norm_num)
  have hf : 0 < fExample := by rw [fExample_def]; norm_num
  have hc : 0 < cExample := by rw [cExample_def]; norm_num
  have hn23 : 2703 / 100 < profileN fExample cExample X θ₂₃ :=
    (profileN_arcsin_bounds (p₀ := 1 / 20) (p₁ := 1 / 35) (p₂ := 1 / 35)
      (2703 / 100) 28 hf hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num : (69985 / 100000 : ℝ) ^ 2 < _)
      (by norm_num : _ < (69986 / 100000 : ℝ) ^ 2) hpos
      (by simp [X, ex3Vertices_def, fExample_def])
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).1
  have hffp_int : ∀ i : Fin 3, isStrictInFrontOfFFP fExample θ_int (X i) := fun i ↦ by
    have hcos_pos : 979 / 1000 < Real.cos θ_int := by
      dsimp only [θ_int]; rw [Real.cos_arcsin]
      exact (sqrt_bounds_of_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num) (by norm_num)).1
    rw [isStrictInFrontOfFFP_def, inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
      show Real.sin θ_int = -(1 / 5) from
        Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ -(1 / 5)) (by norm_num : (-(1 / 5) : ℝ) ≤ 1)]
    fin_cases i <;> simp [X, ex3Vertices_def, fExample_def] <;> nlinarith
  have hV1V3 : projSlope fExample θ_int (X 2) < projSlope fExample θ_int (X 1) ∧
      projSlope fExample θ_int (X 1) < projSlope fExample θ_int (X 0) := by
    rw [projSlope_def, projSlope_def, projSlope_def,
      show Real.sin θ_int = -(1 / 5) from
        Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ -(1 / 5)) (by norm_num : (-(1 / 5) : ℝ) ≤ 1)]
    simp [X, ex3Vertices_def, fExample_def]; norm_num
  have hn_int : profileN fExample cExample X θ_int < 2125 / 100 :=
    (profileN_arcsin_bounds (p₀ := 1 / 20) (p₁ := 4 / 125) (p₂ := 13 / 500)
      20 (2125 / 100) hf hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num : (9797 / 10000 : ℝ) ^ 2 < _)
      (by norm_num : _ < (9798 / 10000 : ℝ) ^ 2) hpos
      (by simp [X, ex3Vertices_def, fExample_def])
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).2
  exact ⟨hd01, hd02, hd12, hn0, hneq01, hneq02, hn23, hffp_int, hV1V3, hn_int⟩

/-- Example 3 / Remark 7 with `h = 0.005`: all three pairs violate Eq. (15), zero tilt angles
anywhere have any two vertices sharing the same `projSlope`, and the interior `V₁V₃` tilt
`θ_int = Real.arcsin (-(1 / 10))` satisfies strict `FFP` feasibility and achieves
`n(θ_int) < 21.55 < 21.64 < n(0) = 5000 / 231`. -/
theorem ex3_h0005_no_edge_contacts :
    let X := ex3Vertices (1 / 200)
    let θ_int := Real.arcsin (-(1 / 10))
    (∀ i j : Fin 3, i ≠ j → ‖cross3 (X i) (X j)‖ / ‖X i - X j‖ < fExample) ∧
      (∀ θ : ℝ, ∀ i j : Fin 3, i ≠ j → projSlope fExample θ (X i) ≠ projSlope fExample θ (X j)) ∧
      profileN fExample cExample X 0 = 5000 / 231 ∧
      (∀ i : Fin 3, isStrictInFrontOfFFP fExample θ_int (X i)) ∧
      (projSlope fExample θ_int (X 2) < projSlope fExample θ_int (X 1) ∧
        projSlope fExample θ_int (X 1) < projSlope fExample θ_int (X 0)) ∧
      profileN fExample cExample X θ_int < 2155 / 100 := by
  intro X θ_int
  have hpos : ∀ i : Fin 3, 0 < X i 2 := fun i ↦ by
    fin_cases i <;> simp [X, ex3Vertices_def]
  have hviol : ∀ i j : Fin 3, i ≠ j → ‖cross3 (X i) (X j)‖ / ‖X i - X j‖ < fExample := by
    intro i j hij
    have hlt : ‖cross3 (X i) (X j)‖ ^ 2 < fExample ^ 2 * ‖X i - X j‖ ^ 2 := by
      rw [norm_sq_euclid3, norm_sq_euclid3, fExample_def]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          (simp [X, ex3Vertices_def, cross3_apply_zero, cross3_apply_one, cross3_apply_two];
            norm_num)
    have hXY : 0 < ‖X i - X j‖ := norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at hlt
      linarith [sq_nonneg ‖cross3 (X i) (X j)‖]
    rw [div_lt_iff₀ hXY]
    have hmul : ‖cross3 (X i) (X j)‖ ^ 2 < (fExample * ‖X i - X j‖) ^ 2 := by
      rw [mul_pow]; exact hlt
    have hf0 : 0 ≤ fExample := by rw [fExample_def]; norm_num
    nlinarith [norm_nonneg (cross3 (X i) (X j)), mul_nonneg hf0 (norm_nonneg (X i - X j))]
  have hneq : ∀ θ : ℝ, ∀ i j : Fin 3, i ≠ j →
      projSlope fExample θ (X i) ≠ projSlope fExample θ (X j) := by
    intro θ i j hij
    have h01 : projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 1) :=
      ex3_pair_eq_impossible (f := fExample) (a := 1) (b := 3 / 2) (d := -(1 / 200)) (θ := θ)
        (k1 := 0) (k2 := 1 / 200) (by norm_num) (by norm_num) (by norm_num)
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by ring) (by rw [fExample_def]; norm_num)
    have h02 : projSlope fExample θ (X 0) ≠ projSlope fExample θ (X 2) :=
      ex3_pair_eq_impossible (f := fExample) (a := 1) (b := 2) (d := 1 / 200) (θ := θ)
        (k1 := 0) (k2 := -(1 / 200)) (by norm_num) (by norm_num) (by norm_num)
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by ring) (by rw [fExample_def]; norm_num)
    have h12 : projSlope fExample θ (X 1) ≠ projSlope fExample θ (X 2) :=
      ex3_pair_eq_impossible (f := fExample) (a := 3 / 2) (b := 2) (d := 7 / 400) (θ := θ)
        (k1 := 1 / 200) (k2 := -(1 / 200)) (by norm_num) (by norm_num) (by norm_num)
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by rw [projSlope_def]; simp [X, ex3Vertices_def])
        (by ring) (by rw [fExample_def]; norm_num)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h01 | exact h01.symm |
        exact h02 | exact h02.symm | exact h12 | exact h12.symm
  have hn0 : profileN fExample cExample X 0 = 5000 / 231 := by
    rw [profileN_zero_eq_fNumberZero hpos]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2) = 2 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        fin_cases i <;> (dsimp [X, ex3Vertices_def]; norm_num)) ?_
      exact le_trans (by simp [X, ex3Vertices_def])
        (Finset.le_sup' (fun i ↦ X i 2) (Finset.mem_univ (2 : Fin 3)))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2) = 1 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by
        fin_cases i <;> (dsimp [X, ex3Vertices_def]; norm_num))
      exact le_trans (Finset.inf'_le (fun i ↦ X i 2) (Finset.mem_univ (0 : Fin 3)))
        (by simp [X, ex3Vertices_def])
    rw [hsup, hinf, fNumberZero_def, fExample_def, cExample_def]; norm_num
  have hf : 0 < fExample := by rw [fExample_def]; norm_num
  have hc : 0 < cExample := by rw [cExample_def]; norm_num
  have hffp_int : ∀ i : Fin 3, isStrictInFrontOfFFP fExample θ_int (X i) := fun i ↦ by
    have hcos_pos : 994 / 1000 < Real.cos θ_int := by
      dsimp only [θ_int]; rw [Real.cos_arcsin]
      exact (sqrt_bounds_of_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num) (by norm_num)).1
    rw [isStrictInFrontOfFFP_def, inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
      show Real.sin θ_int = -(1 / 10) from
        Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ -(1 / 10)) (by norm_num : (-(1 / 10) : ℝ) ≤ 1)]
    fin_cases i <;> simp [X, ex3Vertices_def, fExample_def] <;> nlinarith
  have hV1V3 : projSlope fExample θ_int (X 2) < projSlope fExample θ_int (X 1) ∧
      projSlope fExample θ_int (X 1) < projSlope fExample θ_int (X 0) := by
    rw [projSlope_def, projSlope_def, projSlope_def,
      show Real.sin θ_int = -(1 / 10) from
        Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ -(1 / 10)) (by norm_num : (-(1 / 10) : ℝ) ≤ 1)]
    simp [X, ex3Vertices_def, fExample_def]; norm_num
  have hn_int : profileN fExample cExample X θ_int < 2155 / 100 :=
    (profileN_arcsin_bounds (p₀ := 1 / 20) (p₁ := 33 / 1000) (p₂ := 101 / 4000)
      20 (2155 / 100) hf hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num : (9949 / 10000 : ℝ) ^ 2 < _)
      (by norm_num : _ < (9950 / 10000 : ℝ) ^ 2) hpos
      (by simp [X, ex3Vertices_def, fExample_def])
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by simp [X, ex3Vertices_def, fExample_def]; norm_num)
      (by norm_num) (by rw [fExample_def, cExample_def]; norm_num)
      (by rw [fExample_def, cExample_def]; norm_num)).2
  exact ⟨hviol, hneq, hn0, hffp_int, hV1V3, hn_int⟩

end Example3

end Papers.arxiv_1102_0048.ViewCamera.NumericalExamples

end
