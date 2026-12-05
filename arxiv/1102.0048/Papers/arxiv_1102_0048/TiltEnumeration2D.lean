module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.TiltOptimization2D
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two-Dimensional Tilt-Only Three-Point Contact and Finite Enumeration

Formalization of Proposition 2 (contact of all three vertices with the limiting sharp-focus
planes under the separation condition), finite combinatorial enumeration of candidate tilt
angles for general convex polygons, and Remark 6 on Merklinger's small-angle approximation
$\tilde{N}$ and its weaker non-vanishing derivative criterion.

## Main declarations

* Pairwise objective and trigonometric polynomial (Appendix A.3):
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.pairN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.trigPoly`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.paperTrigPoly`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.paperTrigPoly_b1_note`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.paperTrigPoly_diff_witness`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.hasDerivAt_pairN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.trigPoly_ne_zero_of_dist_gt_f`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.deriv_pairN_ne_zero`.
* Proposition 2 and finite combinatorial enumeration (Section 3.3.2):
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop2_not_both_unique_extrema`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop2_all_three_in_contact`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop2_three_points_global`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.candidateAngles`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.card_candidateAngles_le`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.localMin_mem_candidateAngles`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.exists_globalMin_profileN`.
* Small-angle approximation (Remark 6):
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.approxObjN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.approxPairN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.approxProfileN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.deriv_approxPairN_ne_zero_of_cross3_pos`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.approxProfileN_prop2_three_points`.

## Source correspondence

* Section 3.3.2, Proposition 2, Eq. (15), Remark 6, Eqs. (16)–(17) (lines 455–474): Proposition 2,
  combinatorial enumeration of candidate tilt angles, and small-angle remark.
* Appendix A.3, Eqs. (24)–(26) (lines 855–881):
  pairwise objective `pairN`, trigonometric polynomial `trigPoly`, and Cauchy-Schwarz
  non-vanishing derivative criterion.

## Formalization notes

* In Appendix A.3 (`egpaper_for_review.tex`, line 876), the $\cos \theta$ coefficient $b_1$ in
  $p(\theta)$ is printed as $-f(X^{i_2}_2 - X^{i_1}_2)$ with opposite sign to line 869
  (`paperTrigPoly_b1_note`, `paperTrigPoly_diff_witness`), though $b_1^2 + b_2^2$ is unaffected.
* In `exists_globalMin_profileN`, the straddling guard `hstrad` ensures that neither endpoint
  `θ = ±π / 2` can place all vertices strictly in front of the front focal plane, guaranteeing an
  interior minimizer in `(-π / 2, π / 2)` belonging to `candidateAngles f X`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D

open Papers.arxiv_1102_0048.ViewCamera

/-! ### Section 3.3.2 & Appendix A.3 — Proposition 2 and finite combinatorial enumeration -/

section Prop2

private lemma sin_ne_zero_of_mem_Ioo_diff {θ : ℝ}
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0) : Real.sin θ ≠ 0 := by
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁)
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂)

/-- Pairwise profile objective `N(a(θ), θ)` when `P` touches `SFP₁` and `Q` touches `SFP₂`. -/
def pairN (f c : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  reducedObj f c θ (projSlope f θ P) (projSlope f θ Q)

/-- Definitional unfolding of `pairN`. -/
theorem pairN_def (f c : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    pairN f c P Q θ = reducedObj f c θ (projSlope f θ P) (projSlope f θ Q) := rfl

/-- Expanded formula for `pairN` matching Appendix A.3, Eq. (24). -/
theorem pairN_eq_paper {f c : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)} (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0)
    (θ : ℝ) :
    pairN f c P Q θ =
      ((P 1 / P 2 - Q 1 / Q 2) * Real.sin θ + (f / P 2 - f / Q 2)) /
        (2 * Real.cos θ - (P 1 / P 2 + Q 1 / Q 2) * Real.sin θ - (f / P 2 + f / Q 2)) *
        (f / c) := by
  rw [pairN_def, reducedObj_def, projSlope_def, projSlope_def]
  congr 2 <;> field_simp [hp, hq] <;> ring

/-- Trigonometric polynomial `p(θ)` proportional to `d/dθ pairN`. -/
def trigPoly (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  (P 1 * Q 2 - Q 1 * P 2) - f * (P 1 - Q 1) * Real.cos θ + f * (Q 2 - P 2) * Real.sin θ

/-- Definitional unfolding of `trigPoly`. -/
theorem trigPoly_def (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    trigPoly f P Q θ = (P 1 * Q 2 - Q 1 * P 2) -
      f * (P 1 - Q 1) * Real.cos θ + f * (Q 2 - P 2) * Real.sin θ := rfl

/-- Printed trigonometric polynomial in Appendix A.3 (`ptheta`) with negated `cos θ` term. -/
def paperTrigPoly (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  (P 1 * Q 2 - Q 1 * P 2) - f * (Q 1 - P 1) * Real.cos θ + f * (Q 2 - P 2) * Real.sin θ

/-- Definitional unfolding of `paperTrigPoly`. -/
theorem paperTrigPoly_def (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    paperTrigPoly f P Q θ = (P 1 * Q 2 - Q 1 * P 2) -
      f * (Q 1 - P 1) * Real.cos θ + f * (Q 2 - P 2) * Real.sin θ := rfl

/-- Formalization note for `ptheta`: printed `b₁` negates the `cos θ` term while `b₁² + b₂²`
is unchanged. -/
theorem paperTrigPoly_b1_note (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    paperTrigPoly f P Q θ - trigPoly f P Q θ = 2 * f * (P 1 - Q 1) * Real.cos θ ∧
      (-f * (Q 1 - P 1)) ^ 2 + (f * (Q 2 - P 2)) ^ 2 =
        (-f * (P 1 - Q 1)) ^ 2 + (f * (Q 2 - P 2)) ^ 2 :=
  ⟨by rw [paperTrigPoly_def, trigPoly_def]; ring, by ring⟩

/-- Exact derivative of `pairN f c P Q` with numerator proportional to `trigPoly f P Q θ`. -/
theorem hasDerivAt_pairN {f c θ : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0)
    (hd : 2 * Real.cos θ - (projSlope f θ P + projSlope f θ Q) ≠ 0) :
    HasDerivAt (pairN f c P Q)
      (2 * trigPoly f P Q θ /
        (P 2 * Q 2 * (2 * Real.cos θ - (projSlope f θ P + projSlope f θ Q)) ^ 2) * (f / c)) θ := by
  have hpq : P 2 * Q 2 ≠ 0 := mul_ne_zero hp hq
  let num : ℝ → ℝ := fun t ↦ (P 1 * Q 2 - Q 1 * P 2) * Real.sin t + f * (Q 2 - P 2)
  let den : ℝ → ℝ := fun t ↦
    2 * P 2 * Q 2 * Real.cos t - (P 1 * Q 2 + Q 1 * P 2) * Real.sin t - f * (P 2 + Q 2)
  have hden_rel : ∀ t, 2 * Real.cos t - (projSlope f t P + projSlope f t Q) = den t / (P 2 * Q 2) :=
    fun t ↦ by rw [projSlope_def, projSlope_def]; dsimp [den]; field_simp [hp, hq]; ring
  have hpair_eq : pairN f c P Q = fun t ↦ num t / den t * (f / c) := by
    funext t; rw [pairN_def, reducedObj_def, hden_rel t, projSlope_def, projSlope_def]
    rw [show (P 1 * Real.sin t + f) / P 2 - (Q 1 * Real.sin t + f) / Q 2 = num t / (P 2 * Q 2) by
      dsimp [num]; rw [div_sub_div _ _ hp hq]; ring, div_div_eq_mul_div, div_mul_cancel₀ _ hpq]
  have hd_den : den θ ≠ 0 := fun h0 ↦ hd (by rw [hden_rel θ, h0, zero_div])
  have hnum_d : HasDerivAt num ((P 1 * Q 2 - Q 1 * P 2) * Real.cos θ) θ := by
    simpa [num] using ((Real.hasDerivAt_sin θ).const_mul (P 1 * Q 2 - Q 1 * P 2)).add_const
      (f * (Q 2 - P 2))
  have hden_d : HasDerivAt den
      (2 * P 2 * Q 2 * (-Real.sin θ) - (P 1 * Q 2 + Q 1 * P 2) * Real.cos θ) θ := by
    simpa [den] using (((Real.hasDerivAt_cos θ).const_mul (2 * P 2 * Q 2)).fun_sub
      ((Real.hasDerivAt_sin θ).const_mul (P 1 * Q 2 + Q 1 * P 2))).sub_const (f * (P 2 + Q 2))
  have hq_d := (hnum_d.fun_div hden_d hd_den).mul_const (f / c)
  rw [← hpair_eq] at hq_d
  refine hq_d.congr_deriv ?_
  rw [hden_rel θ, trigPoly_def]
  have hnum_id :
      (P 1 * Q 2 - Q 1 * P 2) * Real.cos θ * den θ -
        num θ * (2 * P 2 * Q 2 * (-Real.sin θ) - (P 1 * Q 2 + Q 1 * P 2) * Real.cos θ) =
      2 * P 2 * Q 2 * ((P 1 * Q 2 - Q 1 * P 2) - f * (P 1 - Q 1) * Real.cos θ +
        f * (Q 2 - P 2) * Real.sin θ) := by
    dsimp [num, den]
    linear_combination 2 * P 2 * Q 2 * (P 1 * Q 2 - Q 1 * P 2) * (Real.sin_sq_add_cos_sq θ)
  rw [hnum_id]; field_simp [hpq, hd_den]

/-- Under `‖P × Q‖ / ‖P - Q‖ > f` (`P₁ = Q₁ = 0`, `P ≠ Q`, `0 ≤ f`), `trigPoly f P Q θ ≠ 0`. -/
theorem trigPoly_ne_zero_of_dist_gt_f {f : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hne : P ≠ Q) (hf : 0 ≤ f)
    (hsep : f < ‖cross3 P Q‖ / ‖P - Q‖) (θ : ℝ) : trigPoly f P Q θ ≠ 0 := by
  have hPQ_pos : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmul : f * ‖P - Q‖ < ‖cross3 P Q‖ := (lt_div_iff₀ hPQ_pos).mp hsep
  have hfn : 0 ≤ f * ‖P - Q‖ := mul_nonneg hf (norm_nonneg (P - Q))
  have hsq : (f * ‖P - Q‖) ^ 2 < ‖cross3 P Q‖ ^ 2 := by nlinarith [norm_nonneg (cross3 P Q)]
  have hcross : ‖cross3 P Q‖ ^ 2 = (P 1 * Q 2 - Q 1 * P 2) ^ 2 := by
    rw [norm_sq_euclid3, cross3_apply_zero, cross3_apply_one, cross3_apply_two, hP0, hQ0]; ring
  have hdist : ‖P - Q‖ ^ 2 = (P 1 - Q 1) ^ 2 + (Q 2 - P 2) ^ 2 := by
    rw [norm_sq_euclid3]; simp only [PiLp.sub_apply, hP0, hQ0]; ring
  set b₀ := P 1 * Q 2 - Q 1 * P 2; set b₁ := -f * (P 1 - Q 1); set b₂ := f * (Q 2 - P 2)
  have hpoly : b₁ ^ 2 + b₂ ^ 2 < b₀ ^ 2 := by
    have : b₁ ^ 2 + b₂ ^ 2 = f ^ 2 * ‖P - Q‖ ^ 2 := by rw [hdist]; dsimp [b₁, b₂]; ring
    rw [mul_pow] at hsq; linarith [hcross]
  have hcs : (b₁ * Real.cos θ + b₂ * Real.sin θ) ^ 2 ≤ b₁ ^ 2 + b₂ ^ 2 := by
    nlinarith [sq_nonneg (b₁ * Real.sin θ - b₂ * Real.cos θ), Real.sin_sq_add_cos_sq θ]
  rw [trigPoly_def]; intro h0
  have heq : (b₁ * Real.cos θ + b₂ * Real.sin θ) ^ 2 = b₀ ^ 2 := by
    rw [show b₁ * Real.cos θ + b₂ * Real.sin θ = -b₀ by dsimp [b₀, b₁, b₂] at *; linarith]; ring
  linarith

/-- Non-vanishing of `deriv (pairN f c P Q) θ` under `‖P × Q‖ / ‖P - Q‖ > f`. -/
theorem deriv_pairN_ne_zero {f c θ : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)} (hf : 0 < f)
    (hc : 0 < c) (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hP2 : 0 < P 2) (hQ2 : 0 < Q 2)
    (hne : P ≠ Q) (hsep : f < ‖cross3 P Q‖ / ‖P - Q‖)
    (hPffp : isStrictInFrontOfFFP f θ P) (hQffp : isStrictInFrontOfFFP f θ Q) :
    deriv (pairN f c P Q) θ ≠ 0 := by
  have hp := (isStrictInFrontOfFFP_iff_projSlope_lt_cos hP2).mp hPffp
  have hq := (isStrictInFrontOfFFP_iff_projSlope_lt_cos hQ2).mp hQffp
  have hd : 2 * Real.cos θ - (projSlope f θ P + projSlope f θ Q) ≠ 0 := by linarith
  rw [(hasDerivAt_pairN (ne_of_gt hP2) (ne_of_gt hQ2) hd).deriv]
  exact mul_ne_zero (div_ne_zero
    (mul_ne_zero two_ne_zero (trigPoly_ne_zero_of_dist_gt_f hP0 hQ0 hne (le_of_lt hf) hsep θ))
    (mul_ne_zero (mul_ne_zero (ne_of_gt hP2) (ne_of_gt hQ2)) (pow_ne_zero 2 hd)))
    (ne_of_gt (div_pos hf hc))

/-- The strict front-of-FFP feasible set `{ θ | ∀ i, isStrictInFrontOfFFP f θ (X i) }` is open. -/
theorem isOpen_strictInFrontOfFFP {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    IsOpen { θ : ℝ | ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i) } := by
  rw [show { θ : ℝ | ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i) } =
      ⋂ i : Fin m, { θ : ℝ | f < inner ℝ (X i) (normalLens θ) } by
    ext; simp [isStrictInFrontOfFFP_def]]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  rw [show (fun θ ↦ inner ℝ (X i) (normalLens θ)) =
      fun θ ↦ -(X i 1 * Real.sin θ) + X i 2 * Real.cos θ by
    funext θ; rw [inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]; ring]
  fun_prop

private lemma unique_extrema_ne {m : ℕ} [Nontrivial (Fin m)] {f θs : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} {i₁ i₂ : Fin m}
    (hi₁ : projSlope f θs (X i₁) = maxProjSlope f θs X)
    (huniq₁ : ∀ j : Fin m, projSlope f θs (X j) = maxProjSlope f θs X → j = i₁)
    (hi₂ : projSlope f θs (X i₂) = minProjSlope f θs X) : i₁ ≠ i₂ := by
  intro heq; subst heq; obtain ⟨j, hj⟩ := exists_ne i₁
  have hle : projSlope f θs (X j) ≤ projSlope f θs (X i₁) := by
    rw [hi₁, maxProjSlope_def]
    exact Finset.le_sup' (fun k ↦ projSlope f θs (X k)) (Finset.mem_univ j)
  have hlt : projSlope f θs (X j) < projSlope f θs (X i₁) :=
    lt_of_le_of_ne hle fun h ↦ hj (huniq₁ j (by rw [h, hi₁]))
  have hge : projSlope f θs (X i₁) ≤ projSlope f θs (X j) := by
    rw [hi₂, minProjSlope_def]
    exact Finset.inf'_le (fun k ↦ projSlope f θs (X k)) (Finset.mem_univ j)
  linarith

private lemma eventuallyEq_maxProjSlope {m : ℕ} [Nonempty (Fin m)] {f θs : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} {i₁ : Fin m}
    (hi₁ : projSlope f θs (X i₁) = maxProjSlope f θs X)
    (huniq₁ : ∀ j : Fin m, projSlope f θs (X j) = maxProjSlope f θs X → j = i₁) :
    ∀ᶠ t in nhds θs, maxProjSlope f t X = projSlope f t (X i₁) := by
  have hcont : ∀ k : Fin m, Continuous (fun t ↦ projSlope f t (X k)) := fun k ↦ by
    simp only [projSlope_def]; fun_prop
  have hle : ∀ j : Fin m, ∀ᶠ t in nhds θs, projSlope f t (X j) ≤ projSlope f t (X i₁) := fun j ↦ by
    by_cases hj : j = i₁
    · subst hj; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · have hle0 : projSlope f θs (X j) ≤ projSlope f θs (X i₁) := by
        rw [hi₁, maxProjSlope_def]
        exact Finset.le_sup' (fun k ↦ projSlope f θs (X k)) (Finset.mem_univ j)
      have h0 : projSlope f θs (X j) < projSlope f θs (X i₁) :=
        lt_of_le_of_ne hle0 fun h ↦ hj (huniq₁ j (by rw [h, hi₁]))
      exact (((hcont i₁).sub (hcont j)).continuousAt.eventually
        (eventually_gt_nhds (sub_pos.mpr h0))).mono fun t ht ↦ le_of_lt (sub_pos.mp ht)
  filter_upwards [Filter.eventually_all.mpr hle] with t ht
  rw [maxProjSlope_def]
  exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ht j)
    (Finset.le_sup' (fun j ↦ projSlope f t (X j)) (Finset.mem_univ i₁))

private lemma eventuallyEq_minProjSlope {m : ℕ} [Nonempty (Fin m)] {f θs : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} {i₂ : Fin m}
    (hi₂ : projSlope f θs (X i₂) = minProjSlope f θs X)
    (huniq₂ : ∀ j : Fin m, projSlope f θs (X j) = minProjSlope f θs X → j = i₂) :
    ∀ᶠ t in nhds θs, minProjSlope f t X = projSlope f t (X i₂) := by
  have hcont : ∀ k : Fin m, Continuous (fun t ↦ projSlope f t (X k)) := fun k ↦ by
    simp only [projSlope_def]; fun_prop
  have hle : ∀ j : Fin m, ∀ᶠ t in nhds θs, projSlope f t (X i₂) ≤ projSlope f t (X j) := fun j ↦ by
    by_cases hj : j = i₂
    · subst hj; exact Filter.Eventually.of_forall fun _ ↦ le_rfl
    · have hle0 : projSlope f θs (X i₂) ≤ projSlope f θs (X j) := by
        rw [hi₂, minProjSlope_def]
        exact Finset.inf'_le (fun k ↦ projSlope f θs (X k)) (Finset.mem_univ j)
      have h0 : projSlope f θs (X i₂) < projSlope f θs (X j) :=
        lt_of_le_of_ne hle0 fun h ↦ hj (huniq₂ j (by rw [← h, hi₂]))
      exact (((hcont j).sub (hcont i₂)).continuousAt.eventually
        (eventually_gt_nhds (sub_pos.mpr h0))).mono fun t ht ↦ le_of_lt (sub_pos.mp ht)
  filter_upwards [Filter.eventually_all.mpr hle] with t ht
  rw [minProjSlope_def]
  exact le_antisymm (Finset.inf'_le (fun j ↦ projSlope f t (X j)) (Finset.mem_univ i₂))
    (Finset.le_inf' _ _ fun j _ ↦ ht j)

/-- Proposition 2 (general finite point cloud): under `‖X^i × X^j‖ / ‖X^i - X^j‖ > f`, at any
local minimum `θ*` of `profileN f c X` inside the strict-FFP set, not both extrema of
`projSlope f θ* (X ·)` can be unique. -/
theorem prop2_not_both_unique_extrema {m : ℕ} [Nontrivial (Fin m)] {f c θs : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hX0 : ∀ i : Fin m, X i 0 = 0) (hz : ∀ i : Fin m, 0 < X i 2)
    (hdistinct : Pairwise fun i j ↦ X i ≠ X j)
    (hsep : ∀ i j : Fin m, i ≠ j → f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖)
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θs (X i))
    (hloc : IsLocalMin (profileN f c X) θs) :
    ¬ ((∃! i₁ : Fin m, projSlope f θs (X i₁) = maxProjSlope f θs X) ∧
       (∃! i₂ : Fin m, projSlope f θs (X i₂) = minProjSlope f θs X)) := by
  rintro ⟨⟨i₁, hi₁, huniq₁⟩, ⟨i₂, hi₂, huniq₂⟩⟩
  have hne := unique_extrema_ne hi₁ huniq₁ hi₂
  have hev : (fun t ↦ profileN f c X t) =ᶠ[nhds θs] (fun t ↦ pairN f c (X i₁) (X i₂) t) := by
    filter_upwards [eventuallyEq_maxProjSlope hi₁ huniq₁,
      eventuallyEq_minProjSlope hi₂ huniq₂] with t hmax hmin
    rw [profileN_eq_reducedObj hf hz t, pairN_def, hmax, hmin]
  have hev0 : profileN f c X θs = pairN f c (X i₁) (X i₂) θs := hev.self_of_nhds
  have hloc_pair : IsLocalMin (pairN f c (X i₁) (X i₂)) θs := by
    change ∀ᶠ t in nhds θs, pairN f c (X i₁) (X i₂) θs ≤ pairN f c (X i₁) (X i₂) t
    filter_upwards [hloc, hev] with t h1 h2; rw [← hev0, ← h2]; exact h1
  exact deriv_pairN_ne_zero hf hc (hX0 i₁) (hX0 i₂) (hz i₁) (hz i₂) (hdistinct hne)
    (hsep i₁ i₂ hne) (hffp i₁) (hffp i₂) hloc_pair.deriv_eq_zero

/-- Non-collinearity in the `(X₂, X₃)` plane implies the three points are pairwise distinct. -/
theorem pairwise_ne_of_isNonCollinearYZ {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hnc : IsNonCollinearYZ X) : Pairwise fun i j ↦ X i ≠ X j := by
  intro i j hij hEq
  rw [isNonCollinearYZ_def] at hnc
  refine hnc ?_
  fin_cases i <;> fin_cases j
  all_goals first
    | exact False.elim (hij rfl)
    | (dsimp at hEq; rw [hEq]; done)
    | (dsimp at hEq; rw [hEq]; ring)

private lemma three_points_all_on_extrema {f θs : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hz : ∀ i : Fin 3, X i 2 ≠ 0) (hnc : IsNonCollinearYZ X)
    (hnot : ¬ ((∃! i₁ : Fin 3, projSlope f θs (X i₁) = maxProjSlope f θs X) ∧
       (∃! i₂ : Fin 3, projSlope f θs (X i₂) = minProjSlope f θs X))) :
    ∀ i : Fin 3, projSlope f θs (X i) = maxProjSlope f θs X ∨
      projSlope f θs (X i) = minProjSlope f θs X := by
  classical
  by_contra hmiss; push Not at hmiss; obtain ⟨k, hk_max, hk_min⟩ := hmiss
  let S₁ : Finset (Fin 3) :=
    Finset.univ.filter fun i ↦ projSlope f θs (X i) = maxProjSlope f θs X
  let S₂ : Finset (Fin 3) :=
    Finset.univ.filter fun i ↦ projSlope f θs (X i) = minProjSlope f θs X
  obtain ⟨i₁, _, hi₁⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ projSlope f θs (X i))
  obtain ⟨i₂, _, hi₂⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ projSlope f θs (X i))
  have hS₁_pos : 0 < S₁.card :=
    Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [maxProjSlope_def]; exact hi₁.symm⟩⟩
  have hS₂_pos : 0 < S₂.card :=
    Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [minProjSlope_def]; exact hi₂.symm⟩⟩
  have hmin_lt_max : minProjSlope f θs X < maxProjSlope f θs X := by
    obtain ⟨j₁, j₂, hj⟩ := exists_projSlope_ne_of_nonCollinearYZ hf hz hnc θs
    have h1a := Finset.inf'_le (fun p ↦ projSlope f θs (X p)) (Finset.mem_univ j₁)
    have h1b := Finset.le_sup' (fun p ↦ projSlope f θs (X p)) (Finset.mem_univ j₁)
    have h2a := Finset.inf'_le (fun p ↦ projSlope f θs (X p)) (Finset.mem_univ j₂)
    have h2b := Finset.le_sup' (fun p ↦ projSlope f θs (X p)) (Finset.mem_univ j₂)
    rw [← minProjSlope_def] at h1a h2a; rw [← maxProjSlope_def] at h1b h2b
    rcases lt_or_gt_of_ne hj with hlt | hgt <;> linarith
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  have hssub : S₁ ∪ S₂ ⊂ (Finset.univ : Finset (Fin 3)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
      rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ k) with h1 | h2
      · exact hk_max (Finset.mem_filter.mp h1).2
      · exact hk_min (Finset.mem_filter.mp h2).2⟩
  have hcard_lt := Finset.card_lt_card hssub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_fin] at hcard_lt
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : S₁.card = 1)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (by omega : S₂.card = 1)
  have ha_mem : a ∈ S₁ := by rw [ha]; exact Finset.mem_singleton_self a
  have hb_mem : b ∈ S₂ := by rw [hb]; exact Finset.mem_singleton_self b
  refine hnot ⟨⟨a, (Finset.mem_filter.mp ha_mem).2, fun j hj ↦ ?_⟩,
    ⟨b, (Finset.mem_filter.mp hb_mem).2, fun j hj ↦ ?_⟩⟩
  · have hj_mem : j ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [ha] at hj_mem
    exact Finset.mem_singleton.mp hj_mem
  · have hj_mem : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hb] at hj_mem
    exact Finset.mem_singleton.mp hj_mem

/-- Proposition 2 (three-point local minimum): under `IsNonCollinearYZ X` and
`‖X^i × X^j‖ / ‖X^i - X^j‖ > f`, at any local minimum `θ*` of `profileN f c X` inside the
strict-FFP set, all three vertices lie on the extremal projected-slope boundary. -/
theorem prop2_all_three_in_contact {f c θs : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hX0 : ∀ i : Fin 3, X i 0 = 0) (hz : ∀ i : Fin 3, 0 < X i 2)
    (hnc : IsNonCollinearYZ X)
    (hsep : ∀ i j : Fin 3, i ≠ j → f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖)
    (hffp : ∀ i : Fin 3, isStrictInFrontOfFFP f θs (X i))
    (hloc : IsLocalMin (profileN f c X) θs) :
    ∀ i : Fin 3, projSlope f θs (X i) = maxProjSlope f θs X ∨
      projSlope f θs (X i) = minProjSlope f θs X :=
  three_points_all_on_extrema (ne_of_gt hf) (fun i ↦ ne_of_gt (hz i)) hnc
    (prop2_not_both_unique_extrema hf hc hX0 hz (pairwise_ne_of_isNonCollinearYZ hnc)
      hsep hffp hloc)

/-- Proposition 2 (global minimizer over `objN` and `wedgeAdmissibleSet`): at any global
minimizer `(θ*, a₁*, a₂*)` of `objN` for three non-collinear points in `X₁ = 0` with
`X^i_3 > f` and `‖X^i × X^j‖ / ‖X^i - X^j‖ > f`, all three vertices touch `SFP₁` or `SFP₂`. -/
theorem prop2_three_points_global {f c : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hX0 : ∀ i : Fin 3, X i 0 = 0) (hz : ∀ i : Fin 3, f < X i 2)
    (hnc : IsNonCollinearYZ X)
    (hsep : ∀ i j : Fin 3, i ≠ j → f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖)
    {θs a₁s a₂s : ℝ} (hθs_mem : θs ∈ Set.Ioo (-Real.pi) Real.pi \ {0})
    (has : (a₁s, a₂s) ∈ wedgeAdmissibleSet f X θs)
    (hmin : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi \ {0},
      ∀ a ∈ wedgeAdmissibleSet f X θ, objN f c θs a₁s a₂s ≤ objN f c θ a.1 a.2) :
    ∀ i : Fin 3, inner ℝ (X i - hingePt f θs) (normalSFP a₁s) = 0 ∨
      inner ℝ (X i - hingePt f θs) (normalSFP a₂s) = 0 := by
  have hz_pos : ∀ i : Fin 3, 0 < X i 2 := fun i ↦ lt_trans hf (hz i)
  obtain ⟨hffp, ha₁, ha₂, _⟩ := prop1_three_points hf hc hz hnc hθs_mem has hmin
  let S : Set ℝ := (Set.Ioo (-Real.pi) Real.pi \ {0}) ∩
    { θ : ℝ | ∀ i : Fin 3, isStrictInFrontOfFFP f θ (X i) }
  have hS_open : IsOpen S :=
    (isOpen_Ioo.sdiff isClosed_singleton).inter (isOpen_strictInFrontOfFFP f X)
  have hloc : IsLocalMin (profileN f c X) θs := by
    refine Filter.eventually_of_mem (hS_open.mem_nhds ⟨hθs_mem, hffp⟩) fun θ hθ ↦ ?_
    have hmem := maxSlope_minSlope_mem_wedgeAdmissibleSet hθ.1.1.1 hθ.1.1.2 hθ.1.2 hz_pos hθ.2
    have h1 := (profileN_eq_min_objN hf hc hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2 hz_pos hffp).1
    have h2 := (profileN_eq_min_objN hf hc hθ.1.1.1 hθ.1.1.2 hθ.1.2 hz_pos hθ.2).1
    have hopt := hmin θ hθ.1 (maxSlope f θ X, minSlope f θ X) hmem
    dsimp only at hopt; rw [ha₁, ha₂] at hopt; linarith [h1, h2, hopt]
  have hcontact := prop2_all_three_in_contact hf hc hX0 hz_pos hnc hsep hffp hloc
  have hsin := sin_ne_zero_of_mem_Ioo_diff hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2
  have htouch : ∀ i : Fin 3, ∀ a, a * Real.sin θs = projSlope f θs (X i) →
      inner ℝ (X i - hingePt f θs) (normalSFP a) = 0 := fun i a ha ↦ by
    rw [inner_sub_hingePt_normalSFP, eq_div_of_mul_eq hsin ha, ← slope_eq_projSlope_div_sin hsin,
      slope_def, div_mul_cancel₀ _ (ne_of_gt (hz_pos i)), sub_self]
  intro i; rcases hcontact i with hmax | hminp
  · rcases lt_or_gt_of_ne hθs_mem.2 with hneg | hpos
    · obtain ⟨_, h2⟩ := slope_mul_sin_eq_of_sin_neg (f := f) X
        (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθs_mem.1.1)
      exact Or.inr (htouch i a₂s (by rw [ha₂, h2, hmax]))
    · obtain ⟨h1, _⟩ := slope_mul_sin_eq_of_sin_pos (f := f) X
        (Real.sin_pos_of_pos_of_lt_pi hpos hθs_mem.1.2)
      exact Or.inl (htouch i a₁s (by rw [ha₁, h1, hmax]))
  · rcases lt_or_gt_of_ne hθs_mem.2 with hneg | hpos
    · obtain ⟨h1, _⟩ := slope_mul_sin_eq_of_sin_neg (f := f) X
        (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθs_mem.1.1)
      exact Or.inl (htouch i a₁s (by rw [ha₁, h1, hminp]))
    · obtain ⟨_, h2⟩ := slope_mul_sin_eq_of_sin_pos (f := f) X
        (Real.sin_pos_of_pos_of_lt_pi hpos hθs_mem.1.2)
      exact Or.inr (htouch i a₂s (by rw [ha₂, h2, hminp]))

/-- Ordered index pairs `(i, j)` with `i < j` indexing candidate edges of an `m`-point cloud. -/
def edgePairFinset (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2

/-- Definitional unfolding of `edgePairFinset`. -/
theorem edgePairFinset_def (m : ℕ) :
    edgePairFinset m = Finset.univ.filter fun p ↦ p.1 < p.2 := rfl

/-- Candidate tilt angle `arcsin (f (P₃ - Q₃) / (P₂ Q₃ - Q₂ P₃))` for edge `(P, Q)`. -/
def candidateAngle (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin (f * (P 2 - Q 2) / (P 1 * Q 2 - Q 1 * P 2))

/-- Definitional unfolding of `candidateAngle`. -/
theorem candidateAngle_def (f : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) :
    candidateAngle f P Q = Real.arcsin (f * (P 2 - Q 2) / (P 1 * Q 2 - Q 1 * P 2)) := rfl

/-- Finite set of all `≤ m.choose 2` candidate tilt angles generated by edges `(i, j)` (`i < j`). -/
def candidateAngles {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) : Finset ℝ :=
  (edgePairFinset m).image fun p ↦ candidateAngle f (X p.1) (X p.2)

/-- Definitional unfolding of `candidateAngles`. -/
theorem candidateAngles_def {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    candidateAngles f X = (edgePairFinset m).image fun p ↦ candidateAngle f (X p.1) (X p.2) := rfl

/-- Cardinality bound `(candidateAngles f X).card ≤ m.choose 2`. -/
theorem card_candidateAngles_le {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    (candidateAngles f X).card ≤ Nat.choose m 2 := by
  classical
  refine (Finset.card_image_le).trans ?_
  have hinj : Set.InjOn (fun p : Fin m × Fin m ↦ ({p.1, p.2} : Finset (Fin m)))
      (edgePairFinset m) := fun p hp q hq heq ↦ by
    rw [Finset.mem_coe, edgePairFinset_def, Finset.mem_filter] at hp hq; dsimp only at heq
    have hmem : ∀ a b c d : Fin m, ({a, b} : Finset (Fin m)) = {c, d} → a < b → c < d →
        a = c ∧ b = d := fun a b c d h hab hcd ↦ by
      have h1 : a ∈ ({c, d} : Finset (Fin m)) := by rw [← h]; exact Finset.mem_insert_self _ _
      have h2 : b ∈ ({c, d} : Finset (Fin m)) := by
        rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : c ∈ ({a, b} : Finset (Fin m)) := by rw [h]; exact Finset.mem_insert_self _ _
      have h4 : d ∈ ({a, b} : Finset (Fin m)) := by
        rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4; constructor <;> omega
    obtain ⟨h1, h2⟩ := hmem p.1 p.2 q.1 q.2 heq hp.2 hq.2; exact Prod.ext h1 h2
  have hmap : ∀ p ∈ edgePairFinset m,
      ({p.1, p.2} : Finset (Fin m)) ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) := by
    intro p hp; rw [edgePairFinset_def, Finset.mem_filter] at hp; rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
  calc (edgePairFinset m).card ≤ (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card :=
        Finset.card_le_card_of_injOn _ hmap hinj
    _ = Nat.choose m 2 := by rw [Finset.card_powersetCard, Finset.card_fin]

/-- Finite combinatorial enumeration (general `m ≥ 2`): every local minimizer
`θ* ∈ [-π / 2, π / 2]` of `profileN f c X` inside the strict-FFP feasible region belongs to
`candidateAngles f X` (and if `θ* = 0`, two vertices share the same `X₃`). -/
theorem localMin_mem_candidateAngles {m : ℕ} [Nontrivial (Fin m)] {f c θs : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hX0 : ∀ i : Fin m, X i 0 = 0) (hz : ∀ i : Fin m, 0 < X i 2)
    (hdistinct : Pairwise fun i j ↦ X i ≠ X j)
    (hsep : ∀ i j : Fin m, i ≠ j → f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖)
    (hθs : θs ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θs (X i))
    (hloc : IsLocalMin (profileN f c X) θs) :
    θs ∈ candidateAngles f X ∧ (θs = 0 → ∃ i j : Fin m, i ≠ j ∧ X i 2 = X j 2) := by
  have hnot := prop2_not_both_unique_extrema hf hc hX0 hz hdistinct hsep hffp hloc
  obtain ⟨i₁, _, hi₁⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ projSlope f θs (X i))
  obtain ⟨i₂, _, hi₂⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ projSlope f θs (X i))
  rw [← maxProjSlope_def] at hi₁; rw [← minProjSlope_def] at hi₂
  have hex : ∃ a b : Fin m, a ≠ b ∧ projSlope f θs (X a) = projSlope f θs (X b) := by
    by_contra hnone; push Not at hnone; apply hnot
    refine ⟨⟨i₁, hi₁.symm, fun j hj ↦ ?_⟩, ⟨i₂, hi₂.symm, fun j hj ↦ ?_⟩⟩
    · by_contra hne; exact hnone j i₁ hne (hj.trans hi₁)
    · by_contra hne; exact hnone j i₂ hne (hj.trans hi₂)
  obtain ⟨a, b, hab, hproj_eq⟩ := hex
  obtain ⟨i, j, hij, hij_eq⟩ :
      ∃ i j : Fin m, i < j ∧ projSlope f θs (X i) = projSlope f θs (X j) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hproj_eq⟩
    · exact ⟨b, a, hgt, hproj_eq.symm⟩
  have hcross_pos : 0 < ‖cross3 (X i) (X j)‖ := by
    have hPQ : 0 < ‖X i - X j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdistinct (ne_of_lt hij)))
    exact lt_trans (mul_pos hf hPQ) ((lt_div_iff₀ hPQ).mp (hsep i j (ne_of_lt hij)))
  have hdet_ne : X i 1 * X j 2 - X j 1 * X i 2 ≠ 0 := fun h0 ↦ by
    have hsq : ‖cross3 (X i) (X j)‖ ^ 2 = (X i 1 * X j 2 - X j 1 * X i 2) ^ 2 := by
      rw [norm_sq_euclid3, cross3_apply_zero, cross3_apply_one, cross3_apply_two, hX0 i, hX0 j]
      ring
    rw [h0, zero_pow two_ne_zero] at hsq
    exact (ne_of_gt hcross_pos) (sq_eq_zero_iff.mp hsq)
  have hsin_mul : (X i 1 * X j 2 - X j 1 * X i 2) * Real.sin θs = f * (X i 2 - X j 2) := by
    rw [projSlope_def, projSlope_def] at hij_eq
    field_simp [ne_of_gt (hz i), ne_of_gt (hz j)] at hij_eq; linarith
  have hsin_eq : Real.sin θs = f * (X i 2 - X j 2) / (X i 1 * X j 2 - X j 1 * X i 2) :=
    (eq_div_iff_mul_eq hdet_ne).mpr (by linarith)
  have hθ₁ : -(Real.pi / 2) ≤ θs := by linarith [hθs.1]
  refine ⟨by
      rw [candidateAngles_def]
      exact Finset.mem_image.mpr ⟨(i, j), by
        rw [edgePairFinset_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        by rw [candidateAngle_def, ← hsin_eq, Real.arcsin_sin hθ₁ hθs.2]⟩,
    fun h0 ↦ ⟨i, j, ne_of_lt hij, ?_⟩⟩
  rw [h0, Real.sin_zero, mul_zero] at hsin_mul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsin_mul.symm).resolve_left (ne_of_gt hf))

private lemma not_both_on_ffp_of_sep {f θ : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hne : P ≠ Q)
    (hsep : f < ‖cross3 P Q‖ / ‖P - Q‖) :
    ¬ (inner ℝ P (normalLens θ) = f ∧ inner ℝ Q (normalLens θ) = f) := by
  rintro ⟨hP, hQ⟩
  set n₁ := normalLens θ 1; set n₂ := normalLens θ 2
  have hn_sq : n₁ ^ 2 + n₂ ^ 2 = 1 := by
    have h := norm_sq_euclid3 (normalLens θ)
    rw [norm_normalLens, one_pow, normalLens_apply_zero, zero_pow two_ne_zero, zero_add] at h
    exact h.symm
  have hPf : P 1 * n₁ + P 2 * n₂ = f := by
    rw [inner_euclid3, hP0, zero_mul, zero_add] at hP; exact hP
  have hQf : Q 1 * n₁ + Q 2 * n₂ = f := by
    rw [inner_euclid3, hQ0, zero_mul, zero_add] at hQ; exact hQ
  have horth : (Q 1 - P 1) * n₁ + (Q 2 - P 2) * n₂ = 0 := by linarith
  have hcross_id : (Q 1 * P 2 - P 1 * Q 2) * (n₁ ^ 2 + n₂ ^ 2) =
      (P 1 * n₁ + P 2 * n₂) * (Q 1 * n₂ - Q 2 * n₁) -
      (Q 1 * n₁ + Q 2 * n₂) * (P 1 * n₂ - P 2 * n₁) := by ring
  rw [hn_sq, mul_one, hPf, hQf] at hcross_id
  have hdet_eq : Q 1 * P 2 - P 1 * Q 2 = f * ((Q 1 - P 1) * n₂ - (Q 2 - P 2) * n₁) := by
    linarith
  have hdist_sq : ‖P - Q‖ ^ 2 = (Q 1 - P 1) ^ 2 + (Q 2 - P 2) ^ 2 := by
    rw [norm_sq_euclid3]; simp only [PiLp.sub_apply, hP0, hQ0]; ring
  have hlag : ((Q 1 - P 1) * n₂ - (Q 2 - P 2) * n₁) ^ 2 +
      ((Q 1 - P 1) * n₁ + (Q 2 - P 2) * n₂) ^ 2 =
      ((Q 1 - P 1) ^ 2 + (Q 2 - P 2) ^ 2) * (n₁ ^ 2 + n₂ ^ 2) := by ring
  rw [horth, zero_pow two_ne_zero, add_zero, ← hdist_sq, hn_sq, mul_one] at hlag
  have hcross_sq : ‖cross3 P Q‖ ^ 2 = f ^ 2 * ‖P - Q‖ ^ 2 := by
    have hc0 : ‖cross3 P Q‖ ^ 2 = (Q 1 * P 2 - P 1 * Q 2) ^ 2 := by
      rw [norm_sq_euclid3, cross3_apply_zero, cross3_apply_one, cross3_apply_two, hP0, hQ0]; ring
    rw [hc0, hdet_eq, mul_pow, hlag]
  have hPQ : 0 < ‖P - Q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt := (lt_div_iff₀ hPQ).mp hsep
  nlinarith [norm_nonneg (cross3 P Q), mul_nonneg (le_of_lt hf) (norm_nonneg (P - Q))]

/-- Global existence and combinatorial reduction for 2D tilt optimization: on the compact
FFP-feasible interval `[-π / 2, π / 2]`, `profileN f c X` attains its global minimum at an
interior angle `θ* ∈ (-π / 2, π / 2)` satisfying strict `FFP` feasibility and belonging to
`candidateAngles f X`. -/
theorem exists_globalMin_profileN {m : ℕ} [Nontrivial (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hX0 : ∀ i : Fin m, X i 0 = 0) (hz : ∀ i : Fin m, f < X i 2)
    (hdistinct : Pairwise fun i j ↦ X i ≠ X j)
    (hsep : ∀ i j : Fin m, i ≠ j → f < ‖cross3 (X i) (X j)‖ / ‖X i - X j‖)
    (hstrad : (∃ i : Fin m, -f ≤ X i 1) ∧ (∃ j : Fin m, X j 1 ≤ f)) :
    ∃ θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      (∀ i : Fin m, isStrictInFrontOfFFP f θs (X i)) ∧
      (∀ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        (∀ i : Fin m, isInFrontOfFFP f θ (X i)) →
          profileN f c X θs ≤ profileN f c X θ) ∧
      θs ∈ candidateAngles f X := by
  have hz_pos : ∀ i : Fin m, 0 < X i 2 := fun i ↦ lt_trans hf (hz i)
  let F : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∩
    ⋂ i : Fin m, { θ : ℝ | f ≤ inner ℝ (X i) (normalLens θ) }
  have hF_closed : IsClosed F := by
    refine isClosed_Icc.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const ?_)
    rw [show (fun θ ↦ inner ℝ (X i) (normalLens θ)) =
        fun θ ↦ -(X i 1 * Real.sin θ) + X i 2 * Real.cos θ by
      funext θ; rw [inner_euclid3]
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]; ring]
    fun_prop
  have hF_comp : IsCompact F :=
    isCompact_Icc.of_isClosed_subset hF_closed Set.inter_subset_left
  have h0_mem : (0 : ℝ) ∈ F := by
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Set.mem_ofPred_eq, inner_euclid3]
    simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
      Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, zero_add, mul_one]
    exact le_of_lt (hz i)
  have hF_den : ∀ θ ∈ F,
      2 * Real.cos θ - (maxProjSlope f θ X + minProjSlope f θ X) ≠ 0 := by
    intro θ hθ h0
    have hffp : ∀ i : Fin m, isInFrontOfFFP f θ (X i) := fun i ↦ by
      rw [isInFrontOfFFP_def]; exact Set.mem_iInter.mp hθ.2 i
    have hmax_le : maxProjSlope f θ X ≤ Real.cos θ :=
      Finset.sup'_le _ _ fun i _ ↦ (isInFrontOfFFP_iff_projSlope_le_cos (hz_pos i)).mp (hffp i)
    have hmin_le_max : minProjSlope f θ X ≤ maxProjSlope f θ X := by
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ projSlope f θ (X k))
      rw [minProjSlope_def, hi]
      exact Finset.le_sup' (fun k ↦ projSlope f θ (X k)) (Finset.mem_univ i)
    have hmin_le : minProjSlope f θ X ≤ Real.cos θ := le_trans hmin_le_max hmax_le
    have hmax_eq : maxProjSlope f θ X = Real.cos θ := by linarith
    have hmin_eq : minProjSlope f θ X = Real.cos θ := by linarith
    obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne (Fin m)
    have hi₀_ffp : inner ℝ (X i₀) (normalLens θ) = f := by
      have h1 : projSlope f θ (X i₀) ≤ maxProjSlope f θ X :=
        Finset.le_sup' (fun k ↦ projSlope f θ (X k)) (Finset.mem_univ i₀)
      have h2 : minProjSlope f θ X ≤ projSlope f θ (X i₀) :=
        Finset.inf'_le (fun k ↦ projSlope f θ (X k)) (Finset.mem_univ i₀)
      have hp : projSlope f θ (X i₀) = Real.cos θ := by linarith
      rw [projSlope_def, div_eq_iff (ne_of_gt (hz_pos i₀))] at hp
      rw [inner_euclid3]
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
      linarith
    have hj₀_ffp : inner ℝ (X j₀) (normalLens θ) = f := by
      have h1 : projSlope f θ (X j₀) ≤ maxProjSlope f θ X :=
        Finset.le_sup' (fun k ↦ projSlope f θ (X k)) (Finset.mem_univ j₀)
      have h2 : minProjSlope f θ X ≤ projSlope f θ (X j₀) :=
        Finset.inf'_le (fun k ↦ projSlope f θ (X k)) (Finset.mem_univ j₀)
      have hp : projSlope f θ (X j₀) = Real.cos θ := by linarith
      rw [projSlope_def, div_eq_iff (ne_of_gt (hz_pos j₀))] at hp
      rw [inner_euclid3]
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
      linarith
    exact not_both_on_ffp_of_sep hf (hX0 i₀) (hX0 j₀) (hdistinct hij) (hsep i₀ j₀ hij)
      ⟨hi₀_ffp, hj₀_ffp⟩
  have hcont_proj : ∀ i : Fin m, Continuous (fun t ↦ projSlope f t (X i)) := fun i ↦ by
    simp only [projSlope_def]; fun_prop
  have hcont_sup : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun t ↦ s.sup' hs (fun i ↦ projSlope f t (X i))) := by
    classical
    intro s hs
    induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s' _ ih =>
      rcases s'.eq_empty_or_nonempty with rfl | hs'
      · simpa using hcont_proj a
      · rw [show (fun t ↦ (insert a s').sup' hs (fun i ↦ projSlope f t (X i))) =
            fun t ↦ max (projSlope f t (X a)) (s'.sup' hs' (fun i ↦ projSlope f t (X i))) from
          funext fun t ↦ Finset.sup'_insert hs' _]
        exact (hcont_proj a).max (ih hs')
  have hcont_inf : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
      Continuous (fun t ↦ s.inf' hs (fun i ↦ projSlope f t (X i))) := by
    classical
    intro s hs
    induction s using Finset.induction with
    | empty => exact False.elim (Finset.not_nonempty_empty hs)
    | @insert a s' _ ih =>
      rcases s'.eq_empty_or_nonempty with rfl | hs'
      · simpa using hcont_proj a
      · rw [show (fun t ↦ (insert a s').inf' hs (fun i ↦ projSlope f t (X i))) =
            fun t ↦ min (projSlope f t (X a)) (s'.inf' hs' (fun i ↦ projSlope f t (X i))) from
          funext fun t ↦ Finset.inf'_insert hs' _]
        exact (hcont_proj a).min (ih hs')
  have hcont_max : Continuous (fun t ↦ maxProjSlope f t X) :=
    hcont_sup Finset.univ Finset.univ_nonempty
  have hcont_min : Continuous (fun t ↦ minProjSlope f t X) :=
    hcont_inf Finset.univ Finset.univ_nonempty
  have hcont : ContinuousOn (profileN f c X) F := by
    rw [show profileN f c X = fun t ↦ reducedObj f c t (maxProjSlope f t X) (minProjSlope f t X)
      from funext (profileN_eq_reducedObj hf hz_pos)]
    intro θ hθ
    simp only [reducedObj_def]
    have h1 := (hcont_max.sub hcont_min).continuousAt (x := θ)
    have h2 := ((Real.continuous_cos.const_mul 2).sub
      (hcont_max.add hcont_min)).continuousAt (x := θ)
    exact ((h1.div h2 (hF_den θ hθ)).mul continuousAt_const).continuousWithinAt
  obtain ⟨θs, hθs_mem, hθs_min⟩ := hF_comp.exists_isMinOn ⟨0, h0_mem⟩ hcont
  have h0_lt : profileN f c X 0 < f / c := by
    rw [profileN_eq_reducedObj hf hz_pos 0]
    have hffp0 : ∀ i : Fin m, isStrictInFrontOfFFP f 0 (X i) := fun i ↦ by
      rw [isStrictInFrontOfFFP_def, inner_euclid3]
      simpa using hz i
    have hmax0 : maxProjSlope f 0 X < Real.cos 0 := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j ↦ projSlope f 0 (X j))
      change maxProjSlope f 0 X = projSlope f 0 (X i) at hi
      rw [hi]
      exact (isStrictInFrontOfFFP_iff_projSlope_lt_cos (hz_pos i)).mp (hffp0 i)
    have hmin_le : minProjSlope f 0 X ≤ maxProjSlope f 0 X := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ projSlope f 0 (X j))
      change minProjSlope f 0 X = projSlope f 0 (X i) at hi
      rw [hi]
      exact Finset.le_sup' (fun j ↦ projSlope f 0 (X j)) (Finset.mem_univ i)
    exact (reducedObj_lt_upper_bound_of_strict hf hc hmin_le hmax0).2
  have hθs_lt : profileN f c X θs < f / c :=
    lt_of_le_of_lt (hθs_min h0_mem) h0_lt
  have hθs_strict : ∀ i : Fin m, isStrictInFrontOfFFP f θs (X i) := by
    intro i
    by_contra hnot
    have hle := Set.mem_iInter.mp hθs_mem.2 i
    rw [Set.mem_ofPred_eq] at hle
    rw [isStrictInFrontOfFFP_def, not_lt] at hnot
    have heq_ffp : inner ℝ (X i) (normalLens θs) = f := le_antisymm hnot hle
    have hproj_cos : projSlope f θs (X i) = Real.cos θs := by
      rw [projSlope_def, div_eq_iff (ne_of_gt (hz_pos i))]
      rw [inner_euclid3] at heq_ffp
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two] at heq_ffp
      linarith
    have hmax_le : maxProjSlope f θs X ≤ Real.cos θs :=
      Finset.sup'_le _ _ fun j _ ↦
        (isInFrontOfFFP_iff_projSlope_le_cos (hz_pos j)).mp (Set.mem_iInter.mp hθs_mem.2 j)
    have hmax_eq : maxProjSlope f θs X = Real.cos θs := le_antisymm hmax_le
      (hproj_cos ▸ Finset.le_sup' (fun j ↦ projSlope f θs (X j)) (Finset.mem_univ i))
    have hmin_lt : minProjSlope f θs X < Real.cos θs := by
      have hmin_le : minProjSlope f θs X ≤ maxProjSlope f θs X := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun k ↦ projSlope f θs (X k))
        change minProjSlope f θs X = projSlope f θs (X j) at hj
        rw [hj]
        exact Finset.le_sup' (fun k ↦ projSlope f θs (X k)) (Finset.mem_univ j)
      refine lt_of_le_of_ne (le_trans hmin_le hmax_eq.le) fun hmin_eq ↦ ?_
      apply hF_den θs hθs_mem
      linarith
    have hfc : profileN f c X θs = f / c := by
      rw [profileN_eq_reducedObj hf hz_pos θs]
      exact reducedObj_eq_upper_bound_of_eq_cos hmax_eq hmin_lt
    linarith
  have hθs_Ioo : θs ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hne_pos : θs ≠ Real.pi / 2 := by
      intro heq
      obtain ⟨i, hi⟩ := hstrad.1
      have hstrict := hθs_strict i
      rw [heq, isStrictInFrontOfFFP_def, inner_euclid3] at hstrict
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
        Real.sin_pi_div_two, Real.cos_pi_div_two, zero_add, mul_zero, add_zero] at hstrict
      linarith
    have hne_neg : θs ≠ -(Real.pi / 2) := by
      intro heq
      obtain ⟨j, hj⟩ := hstrad.2
      have hstrict := hθs_strict j
      rw [heq, isStrictInFrontOfFFP_def, inner_euclid3] at hstrict
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two,
        Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two,
        zero_add, mul_one, mul_zero, add_zero, neg_neg] at hstrict
      linarith
    have hlo := hθs_mem.1.1
    have hhi := hθs_mem.1.2
    exact ⟨lt_of_le_of_ne hlo hne_neg.symm, lt_of_le_of_ne hhi hne_pos⟩
  have hloc : IsLocalMin (profileN f c X) θs := by
    have hopen : IsOpen (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∩
        { θ : ℝ | ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i) }) :=
      isOpen_Ioo.inter (isOpen_strictInFrontOfFFP f X)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hθs_Ioo, hθs_strict⟩) fun θ hθ ↦ ?_
    refine hθs_min ⟨⟨by linarith [hθ.1.1], le_of_lt hθ.1.2⟩,
      Set.mem_iInter.mpr fun i ↦ le_of_lt (hθ.2 i)⟩
  have hmem_cand := (localMin_mem_candidateAngles hf hc hX0 hz_pos hdistinct hsep
    ⟨by linarith [hθs_mem.1.1], hθs_mem.1.2⟩ hθs_strict hloc).1
  exact ⟨θs, hθs_Ioo, hθs_strict,
    fun θ hθ_Icc hθ_ffp ↦ hθs_min ⟨hθ_Icc, Set.mem_iInter.mpr fun i ↦ hθ_ffp i⟩, hmem_cand⟩

end Prop2

/-! ### Section 3.3.2 (Remark 6) — Small-angle approximation `Ñ` -/

section Remark6

/-- Small-angle approximate objective `Ñ(θ, a₁, a₂) = sign(θ) (a₁ - a₂) sin θ · (f / (2 c))`. -/
def approxObjN (f c θ a₁ a₂ : ℝ) : ℝ := tiltSign θ * ((a₁ - a₂) * Real.sin θ) * (f / (2 * c))
/-- Definitional unfolding of `approxObjN`. -/
theorem approxObjN_def (f c θ a₁ a₂ : ℝ) :
    approxObjN f c θ a₁ a₂ = tiltSign θ * ((a₁ - a₂) * Real.sin θ) * (f / (2 * c)) := rfl

/-- Pairwise small-angle objective `(projSlope f θ P - projSlope f θ Q) · (f / (2 c))`. -/
def approxPairN (f c : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  (projSlope f θ P - projSlope f θ Q) * (f / (2 * c))
/-- Definitional unfolding of `approxPairN`. -/
theorem approxPairN_def (f c : ℝ) (P Q : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    approxPairN f c P Q θ = (projSlope f θ P - projSlope f θ Q) * (f / (2 * c)) := rfl

/-- When `0 < θ` and `sin θ ≠ 0`, `approxObjN f c θ (slope f θ P) (slope f θ Q) = approxPairN`. -/
theorem approxObjN_slope_eq_approxPairN_of_pos {f c θ : ℝ} (hθ : 0 < θ) (hsin : Real.sin θ ≠ 0)
    (P Q : EuclideanSpace ℝ (Fin 3)) :
    approxObjN f c θ (slope f θ P) (slope f θ Q) = approxPairN f c P Q θ := by
  rw [approxObjN_def, approxPairN_def, tiltSign_of_pos hθ, one_mul, sub_mul,
    ← projSlope_eq_slope_mul_sin hsin, ← projSlope_eq_slope_mul_sin hsin]

/-- When `θ < 0` and `sin θ ≠ 0`, `approxObjN f c θ (slope f θ Q) (slope f θ P) = approxPairN`. -/
theorem approxObjN_slope_eq_approxPairN_of_neg {f c θ : ℝ} (hθ : θ < 0) (hsin : Real.sin θ ≠ 0)
    (P Q : EuclideanSpace ℝ (Fin 3)) :
    approxObjN f c θ (slope f θ Q) (slope f θ P) = approxPairN f c P Q θ := by
  rw [approxObjN_def, approxPairN_def, tiltSign_of_neg hθ, neg_one_mul, ← neg_mul, neg_sub,
    sub_mul, ← projSlope_eq_slope_mul_sin hsin, ← projSlope_eq_slope_mul_sin hsin]

/-- Exact derivative of the small-angle pairwise objective `approxPairN f c P Q`. -/
theorem hasDerivAt_approxPairN {f c θ : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0) :
    HasDerivAt (approxPairN f c P Q)
      ((P 1 * Q 2 - Q 1 * P 2) / (P 2 * Q 2) * Real.cos θ * (f / (2 * c))) θ := by
  have hu : HasDerivAt (fun t ↦ projSlope f t P) (P 1 * Real.cos θ / P 2) θ := by
    simp only [projSlope_def]
    exact (((Real.hasDerivAt_sin θ).const_mul (P 1)).add_const f).div_const (P 2)
  have hv : HasDerivAt (fun t ↦ projSlope f t Q) (Q 1 * Real.cos θ / Q 2) θ := by
    simp only [projSlope_def]
    exact (((Real.hasDerivAt_sin θ).const_mul (Q 1)).add_const f).div_const (Q 2)
  have happrox :
      approxPairN f c P Q = fun t ↦ (projSlope f t P - projSlope f t Q) * (f / (2 * c)) := rfl
  have hd := (hu.fun_sub hv).mul_const (f / (2 * c))
  rw [← happrox] at hd
  exact hd.congr_deriv (by rw [div_sub_div _ _ hp hq]; ring)

/-- Remark 6: on `(-π / 2, π / 2)`, `deriv (approxPairN f c P Q) θ` does not vanish under the
weaker condition `0 < ‖P × Q‖`. -/
theorem deriv_approxPairN_ne_zero_of_cross3_pos {f c θ : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) (hp : P 2 ≠ 0) (hq : Q 2 ≠ 0)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcross : 0 < ‖cross3 P Q‖) :
    deriv (approxPairN f c P Q) θ ≠ 0 := by
  rw [(hasDerivAt_approxPairN hp hq).deriv]
  have hdet : P 1 * Q 2 - Q 1 * P 2 ≠ 0 := fun h0 ↦ by
    have hsq : ‖cross3 P Q‖ ^ 2 = (P 1 * Q 2 - Q 1 * P 2) ^ 2 := by
      rw [norm_sq_euclid3, cross3_apply_zero, cross3_apply_one, cross3_apply_two, hP0, hQ0]; ring
    rw [h0, zero_pow two_ne_zero] at hsq
    exact (ne_of_gt hcross) (sq_eq_zero_iff.mp hsq)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hdet (mul_ne_zero hp hq)) (ne_of_gt hcos))
    (ne_of_gt (div_pos hf (by linarith)))

/-- Small-angle profile `ñ(θ) = (maxProjSlope f θ X - minProjSlope f θ X) (f / (2 c))`. -/
def approxProfileN {m : ℕ} [Nonempty (Fin m)] (f c : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  (maxProjSlope f θ X - minProjSlope f θ X) * (f / (2 * c))
/-- Definitional unfolding of `approxProfileN`. -/
theorem approxProfileN_def {m : ℕ} [Nonempty (Fin m)] (f c : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    approxProfileN f c X θ = (maxProjSlope f θ X - minProjSlope f θ X) * (f / (2 * c)) := rfl

/-- Remark 6 (three-point contact theorem for `Ñ`): under `IsNonCollinearYZ X` and
`0 < ‖X^i × X^j‖` for `i ≠ j`, every local minimizer `θ* ∈ (-π / 2, π / 2)` of
`approxProfileN f c X` puts all three vertices on the extremal projected-slope boundary. -/
theorem approxProfileN_prop2_three_points {f c θs : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hX0 : ∀ i : Fin 3, X i 0 = 0) (hz : ∀ i : Fin 3, 0 < X i 2)
    (hnc : IsNonCollinearYZ X) (hcross : ∀ i j : Fin 3, i ≠ j → 0 < ‖cross3 (X i) (X j)‖)
    (hθs : θs ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hloc : IsLocalMin (approxProfileN f c X) θs) :
    ∀ i : Fin 3, projSlope f θs (X i) = maxProjSlope f θs X ∨
      projSlope f θs (X i) = minProjSlope f θs X := by
  refine three_points_all_on_extrema (ne_of_gt hf) (fun i ↦ ne_of_gt (hz i)) hnc ?_
  rintro ⟨⟨i₁, hi₁, huniq₁⟩, ⟨i₂, hi₂, huniq₂⟩⟩
  have hne := unique_extrema_ne hi₁ huniq₁ hi₂
  have hev : (fun t ↦ approxProfileN f c X t) =ᶠ[nhds θs]
      (fun t ↦ approxPairN f c (X i₁) (X i₂) t) := by
    filter_upwards [eventuallyEq_maxProjSlope hi₁ huniq₁,
      eventuallyEq_minProjSlope hi₂ huniq₂] with t hmax hmin
    rw [approxProfileN_def, approxPairN_def, hmax, hmin]
  have hev0 : approxProfileN f c X θs = approxPairN f c (X i₁) (X i₂) θs := hev.self_of_nhds
  have hloc_pair : IsLocalMin (approxPairN f c (X i₁) (X i₂)) θs := by
    change ∀ᶠ t in nhds θs, approxPairN f c (X i₁) (X i₂) θs ≤ approxPairN f c (X i₁) (X i₂) t
    filter_upwards [hloc, hev] with t h1 h2; rw [← hev0, ← h2]; exact h1
  exact deriv_approxPairN_ne_zero_of_cross3_pos hf hc (hX0 i₁) (hX0 i₂)
    (ne_of_gt (hz i₁)) (ne_of_gt (hz i₂)) hθs (hcross i₁ i₂ hne) hloc_pair.deriv_eq_zero

end Remark6

/-- Witness at `f = 1 / 20`, `P = (0, 0, 1)`, `Q = (0, -1/100, 2)` showing `paperTrigPoly`
differs from `trigPoly` at `θ = 0` (`paperTrigPoly = 0.01 + 0.0005 ≠ 0.01 - 0.0005 = trigPoly`). -/
theorem paperTrigPoly_diff_witness :
    let f : ℝ := 1 / 20
    let P := vec3 0 0 1
    let Q := vec3 0 (-(1 / 100)) 2
    paperTrigPoly f P Q 0 ≠ trigPoly f P Q 0 ∧
      trigPoly f P Q 0 = 19 / 2000 ∧
      paperTrigPoly f P Q 0 = 21 / 2000 := by
  intro f P Q
  rw [paperTrigPoly_def, trigPoly_def]
  simp only [P, Q, f, vec3_apply_one, vec3_apply_two, Real.cos_zero, Real.sin_zero]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D

end
