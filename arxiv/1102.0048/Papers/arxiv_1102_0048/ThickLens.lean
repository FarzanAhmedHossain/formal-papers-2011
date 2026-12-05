module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.CameraGeometry

import Mathlib.Tactic.Positivity

/-!
# Thick-Lens Nodal Model, Iterative Hinge Scheme, and Rear-Standard Solver

Formalization of the thick-lens nodal-point model from Section 2.1 (`t^L`, `t^S`, `H`, `H'`),
Remark 1 on the iterative fixed-point scheme when `H, H'` do not coincide with `L`,
and Case 1(b) of Section 3 (solving for the rear-standard orientation `(θ_S, φ_S)` and sensor
position `S` given an arbitrary fixed front-standard orientation `(θ_L, φ_L)`).

## Main declarations

* Thick-lens nodal geometry and conjugation (Section 2.1):
  `Papers.arxiv_1102_0048.ViewCamera.frontNodalRear`,
  `Papers.arxiv_1102_0048.ViewCamera.frontNodalFront`,
  `Papers.arxiv_1102_0048.ViewCamera.sensorCenterOffset`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLensConjugate`,
  `Papers.arxiv_1102_0048.ViewCamera.thickConjugateFocusPlane`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLensConjugate_mem_sensorPlane_iff`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLens_algo1_soundness`.
* Iterative fixed-point scheme for non-coincident nodal points (Remark 1):
  `Papers.arxiv_1102_0048.ViewCamera.thickLensHingeBase`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLensFixedPointNormal`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLensFixedPointNormal_thin_const`,
  `Papers.arxiv_1102_0048.ViewCamera.thickLensFixedPoint_sound`.
* Rear-standard solver for fixed front standard (Section 3, Case 1(b)):
  `Papers.arxiv_1102_0048.ViewCamera.rearStandardNormalFromLens`,
  `Papers.arxiv_1102_0048.ViewCamera.solveRearStandardFromLens_sound`.

## Source correspondence

* Section 2.1 (`egpaper_for_review.tex`, lines 101–114): thick-lens nodal points `H, H'`
  and standard translations `t^L, t^S`.
* Section 3, item 1(b) (line 172): rear-standard orientation and translation solver for fixed
  front standard (`solveRearStandardFromLens_sound`).
* Section 3.1.2, Remark 1 (lines 278–291): iterative fixed-point scheme for
  non-coincident nodal points (`thickLensFixedPointNormal`, `thickLensFixedPoint_sound`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera

open scoped Matrix RealInnerProductSpace

/-! ### Section 2.1 & Remark 1 — Thick-lens nodal geometry and fixed-point scheme -/

section ThickLens

/-- Global position of the rear nodal point `H' = L + R(θ_L, φ_L) t^L`. -/
def frontNodalRear (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (tL : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  L + altAzimuthMulVec θL φL tL

/-- Definitional unfolding of `frontNodalRear`. -/
theorem frontNodalRear_def (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (tL : EuclideanSpace ℝ (Fin 3)) :
    frontNodalRear L θL φL tL = L + altAzimuthMulVec θL φL tL := rfl

/-- Global position of the front nodal point `H = H' + d_H n_L(θ_L, φ_L)`, with `H - H'`
orthogonal to the rear nodal plane. -/
def frontNodalFront (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  frontNodalRear L θL φL tL + dH • lensNormal θL φL

/-- Definitional unfolding of `frontNodalFront`. -/
theorem frontNodalFront_def (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ) :
    frontNodalFront L θL φL tL dH = frontNodalRear L θL φL tL + dH • lensNormal θL φL := rfl

/-- Global center of the sensor shifted by `t^S` from `S`: `S + R(θ_S, φ_S) t^S`. -/
def sensorCenterOffset (S : EuclideanSpace ℝ (Fin 3)) (θS φS : ℝ)
    (tS : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  S + altAzimuthMulVec θS φS tS

/-- Definitional unfolding of `sensorCenterOffset`. -/
theorem sensorCenterOffset_def (S : EuclideanSpace ℝ (Fin 3)) (θS φS : ℝ)
    (tS : EuclideanSpace ℝ (Fin 3)) :
    sensorCenterOffset S θS φS tS = S + altAzimuthMulVec θS φS tS := rfl

@[simp]
theorem frontNodalRear_zero (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) :
    frontNodalRear L θL φL 0 = L := by
  rw [frontNodalRear_def, altAzimuthMulVec_def]
  change L + WithLp.toLp 2 (altAzimuthMatrix θL φL *ᵥ 0) = L
  rw [Matrix.mulVec_zero]
  exact add_zero L

@[simp]
theorem frontNodalFront_zero (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ) :
    frontNodalFront L θL φL 0 0 = L := by
  rw [frontNodalFront_def, frontNodalRear_zero, zero_smul, add_zero]

@[simp]
theorem sensorCenterOffset_zero (S : EuclideanSpace ℝ (Fin 3)) (θS φS : ℝ) :
    sensorCenterOffset S θS φS 0 = S := by
  rw [sensorCenterOffset_def, altAzimuthMulVec_def]
  change S + WithLp.toLp 2 (altAzimuthMatrix θS φS *ᵥ 0) = S
  rw [Matrix.mulVec_zero]
  exact add_zero S

/-- `frontNodalFront - frontNodalRear` is orthogonal to the rear nodal plane (`⟨H - H', n_L⟩ = d_H`
and `(H - H') × n_L = 0`). -/
theorem frontNodalFront_sub_frontNodalRear_orth (L : EuclideanSpace ℝ (Fin 3)) (θL φL : ℝ)
    (tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ) :
    inner ℝ (frontNodalFront L θL φL tL dH - frontNodalRear L θL φL tL) (lensNormal θL φL) = dH ∧
      cross3 (frontNodalFront L θL φL tL dH - frontNodalRear L θL φL tL)
        (lensNormal θL φL) = 0 := by
  rw [frontNodalFront_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_lensNormal, one_pow, mul_one, cross3_smul_left, cross3_self, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Thick-lens conjugate image point of `X` relative to rear nodal point `H'` and front nodal
point `H`: `H' + thinLensConjugate f n_L (X - H)`. -/
def thickLensConjugate (f : ℝ) (H' H nL X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  H' + thinLensConjugate f nL (X - H)

/-- Definitional unfolding of `thickLensConjugate`. -/
theorem thickLensConjugate_def (f : ℝ) (H' H nL X : EuclideanSpace ℝ (Fin 3)) :
    thickLensConjugate f H' H nL X = H' + thinLensConjugate f nL (X - H) := rfl

/-- Thick-lens conjugate sharp focus plane for sensor plane `SP(S, n_S)` and nodal points
`(H', H)`: `{ X | f ⟨X - H, n_S⟩ + ⟨S - H', n_S⟩ (⟨X - H, n_L⟩ - f) = 0 }`. -/
def thickConjugateFocusPlane (f : ℝ) (H' H S nS nL : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  { X | f * inner ℝ (X - H) nS + inner ℝ (S - H') nS * (inner ℝ (X - H) nL - f) = 0 }

/-- Definitional unfolding of `thickConjugateFocusPlane`. -/
theorem thickConjugateFocusPlane_def (f : ℝ) (H' H S nS nL : EuclideanSpace ℝ (Fin 3)) :
    thickConjugateFocusPlane f H' H S nS nL =
      { X | f * inner ℝ (X - H) nS + inner ℝ (S - H') nS * (inner ℝ (X - H) nL - f) = 0 } :=
  rfl

@[simp]
theorem mem_thickConjugateFocusPlane_iff {f : ℝ} {H' H S nS nL X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ thickConjugateFocusPlane f H' H S nS nL ↔
      f * inner ℝ (X - H) nS + inner ℝ (S - H') nS * (inner ℝ (X - H) nL - f) = 0 := Iff.rfl

@[simp]
theorem thickConjugateFocusPlane_zero (f : ℝ) (S nS nL : EuclideanSpace ℝ (Fin 3)) :
    thickConjugateFocusPlane f 0 0 S nS nL = conjugateFocusPlane f S nS nL := by
  ext X
  rw [mem_thickConjugateFocusPlane_iff, mem_conjugateFocusPlane_iff, sub_zero, sub_zero]

/-- Exact thick-lens conjugation characterization: away from the front focal plane
`⟨X - H, n_L⟩ = f`, `thickLensConjugate f H' H n_L X` lies on `sensorPlane S n_S` if and only if
`X ∈ thickConjugateFocusPlane f H' H S n_S n_L`. -/
theorem thickLensConjugate_mem_sensorPlane_iff {f : ℝ}
    {H' H S nS nL X : EuclideanSpace ℝ (Fin 3)} (hffp : inner ℝ (X - H) nL ≠ f) :
    thickLensConjugate f H' H nL X ∈ sensorPlane S nS ↔
      X ∈ thickConjugateFocusPlane f H' H S nS nL := by
  have h1 : thickLensConjugate f H' H nL X ∈ sensorPlane S nS ↔
      thinLensConjugate f nL (X - H) ∈ sensorPlane (S - H') nS := by
    rw [mem_sensorPlane_iff, mem_sensorPlane_iff, thickLensConjugate_def]
    simp only [show H' + thinLensConjugate f nL (X - H) - S =
      thinLensConjugate f nL (X - H) - (S - H') by abel]
  rw [h1, thinLensConjugate_mem_sensorPlane_iff hffp, mem_conjugateFocusPlane_iff,
    mem_thickConjugateFocusPlane_iff]

/-- Thick-lens soundness of Algorithm 1: solving the Hinge/Scheimpflug linear system relative to
the nodal points `(H, H')` brings `sharpFocusPlane Y n_SF` into exact thick-lens conjugate focus
with `sensorPlane S n_S`. -/
theorem thickLens_algo1_soundness {f : ℝ}
    {H' H nS nSF Y W0 nL U0 S : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hcross : cross3 nSF nS ≠ 0)
    (hW0 : W0 ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane (Y - H) nSF)
    (hstep2_W : inner ℝ W0 nL = f) (hstep2_V : inner ℝ (cross3 nSF nS) nL = 0)
    (hU0 : U0 ∈ lensPlane nL ∩ sharpFocusPlane (Y - H) nSF)
    (hS : H' + U0 ∈ sensorPlane S nS) :
    sharpFocusPlane Y nSF = thickConjugateFocusPlane f H' H S nS nL ∧
    ∀ X ∈ sharpFocusPlane Y nSF, inner ℝ (X - H) nL ≠ f →
      thickLensConjugate f H' H nL X ∈ sensorPlane S nS := by
  have hS' : U0 ∈ sensorPlane (S - H') nS := by
    rw [mem_sensorPlane_iff] at hS ⊢
    simpa only [show U0 - (S - H') = H' + U0 - S by abel] using hS
  have hthin := algo1_soundness hf hcross hW0 rfl hstep2_W hstep2_V hU0 hS'
  have hplane : sharpFocusPlane Y nSF = thickConjugateFocusPlane f H' H S nS nL := by
    ext X
    have hX : X ∈ sharpFocusPlane Y nSF ↔ X - H ∈ sharpFocusPlane (Y - H) nSF := by
      simp only [mem_sharpFocusPlane_iff, show X - H - (Y - H) = X - Y by abel]
    rw [hX, hthin.1, mem_conjugateFocusPlane_iff, mem_thickConjugateFocusPlane_iff]
  refine ⟨hplane, fun X hX hffp ↦ ?_⟩
  rw [thickLensConjugate_mem_sensorPlane_iff hffp, ← hplane]
  exact hX

/-- Hinge-line base vector `W₀(θ, φ)` relative to front nodal point `H(θ, φ)` in Remark 1:
the minimum-norm solution of `⟨W₀, n_S⟩ = 0` and `⟨W₀, n_SF⟩ = ⟨Y - H(θ, φ), n_SF⟩`. -/
def thickLensHingeBase (L tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ)
    (nS nSF Y : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  minNormTwoPlaneSol nS nSF 0 (inner ℝ (Y - frontNodalFront L θ φ tL dH) nSF)

/-- Definitional unfolding of `thickLensHingeBase`. -/
theorem thickLensHingeBase_def (L tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ)
    (nS nSF Y : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    thickLensHingeBase L tL dH nS nSF Y θ φ =
      minNormTwoPlaneSol nS nSF 0 (inner ℝ (Y - frontNodalFront L θ φ tL dH) nSF) := rfl

/-- Single fixed-point update map `T(θ, φ) ↦ n_L'` of Remark 1: given current front
angles `(θ, φ)`, computes the shifted hinge base `W₀ = thickLensHingeBase ... θ φ` and updates
the lens normal via Algorithm 1, Step 2 (`Ṽ + t W̃` with positive sign on `W̃`). -/
def thickLensFixedPointNormal (f : ℝ) (L tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ)
    (nS nSF Y : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let W := thickLensHingeBase L tL dH nS nSF Y θ φ
  let V := hingeLineDir nSF nS
  let Vtilde := minNormTwoPlaneSol W V f 0
  let Wtilde := cross3 V W
  let t := Real.sqrt (1 - ‖Vtilde‖ ^ 2) / ‖Wtilde‖
  Vtilde + t • Wtilde

/-- Definitional unfolding of `thickLensFixedPointNormal`. -/
theorem thickLensFixedPointNormal_def (f : ℝ) (L tL : EuclideanSpace ℝ (Fin 3)) (dH : ℝ)
    (nS nSF Y : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    thickLensFixedPointNormal f L tL dH nS nSF Y θ φ =
      let W := thickLensHingeBase L tL dH nS nSF Y θ φ
      let V := hingeLineDir nSF nS
      let Vtilde := minNormTwoPlaneSol W V f 0
      let Wtilde := cross3 V W
      let t := Real.sqrt (1 - ‖Vtilde‖ ^ 2) / ‖Wtilde‖
      Vtilde + t • Wtilde := rfl

/-- Thin-lens degeneracy (Remark 1): when `t^L = 0` and `d_H = 0` (`H = H' = L`),
`thickLensFixedPointNormal` is independent of `(θ, φ)`, so the fixed-point iteration converges in
a single step. -/
theorem thickLensFixedPointNormal_thin_const (f : ℝ) (L nS nSF Y : EuclideanSpace ℝ (Fin 3))
    (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    thickLensFixedPointNormal f L 0 0 nS nSF Y θ₁ φ₁ =
      thickLensFixedPointNormal f L 0 0 nS nSF Y θ₂ φ₂ := by
  simp only [thickLensFixedPointNormal_def, thickLensHingeBase_def, frontNodalFront_zero]

/-- Fixed-point soundness of Remark 1: if `(θ*, φ*)` is a fixed point
`thickLensFixedPointNormal ... θ* φ* = lensNormal θ* φ*` satisfying Step-2 feasibility
`cross3 V W₀ ≠ 0`, then `n_L* = lensNormal θ* φ*` and `S` from Step 3–4 bring
`sharpFocusPlane Y n_SF` into exact thick-lens conjugate focus with `sensorPlane S n_S`. -/
theorem thickLensFixedPoint_sound {f s₁ s₂ θs φs dH : ℝ}
    {L tL nS nSF Y : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hnS2 : nS 2 ≠ 0) (hcrossSF : cross3 nSF nS ≠ 0)
    (hVW : cross3 (hingeLineDir nSF nS) (thickLensHingeBase L tL dH nS nSF Y θs φs) ≠ 0)
    (hfix : thickLensFixedPointNormal f L tL dH nS nSF Y θs φs = lensNormal θs φs)
    (hdist : |inner ℝ (Y - frontNodalFront L θs φs tL dH) nSF| ≠ ‖nSF‖ * |f|) :
    let H' := frontNodalRear L θs φs tL
    let H := frontNodalFront L θs φs tL dH
    let nL := lensNormal θs φs
    let W0 := thickLensHingeBase L tL dH nS nSF Y θs φs
    let U0 := scheimpflugBase nL nSF W0
    let S := vec3 s₁ s₂ (sensorCenterZ nS (H' + U0) s₁ s₂)
    sharpFocusPlane Y nSF = thickConjugateFocusPlane f H' H S nS nL ∧
    ∀ X ∈ sharpFocusPlane Y nSF, inner ℝ (X - H) nL ≠ f →
      thickLensConjugate f H' H nL X ∈ sensorPlane S nS := by
  set H' := frontNodalRear L θs φs tL
  set H := frontNodalFront L θs φs tL dH
  set nL := lensNormal θs φs
  set W0 := thickLensHingeBase L tL dH nS nSF Y θs φs
  set V := hingeLineDir nSF nS
  set Vtilde := minNormTwoPlaneSol W0 V f 0
  set Wtilde := cross3 V W0
  set t := Real.sqrt (1 - ‖Vtilde‖ ^ 2) / ‖Wtilde‖
  have hstep2 : inner ℝ (Vtilde + t • Wtilde) W0 = f ∧ inner ℝ (Vtilde + t • Wtilde) V = 0 :=
    (algo1_step2_param hVW).mpr ⟨t, rfl⟩
  have hfp_eq : Vtilde + t • Wtilde = nL := hfix
  rw [hfp_eq] at hstep2
  have hW_nL : inner ℝ W0 nL = f := by rw [real_inner_comm]; exact hstep2.1
  have hV_nL : inner ℝ V nL = 0 := by rw [real_inner_comm]; exact hstep2.2
  have hcrossSF' : cross3 nS nSF ≠ 0 := by rw [cross3_antisymm]; exact neg_ne_zero.mpr hcrossSF
  have hW0_mem : W0 ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane (Y - H) nSF := by
    refine ⟨?_, ?_⟩
    · rw [mem_parallelSensorLensPlane_iff, show W0 = thickLensHingeBase L tL dH nS nSF Y θs φs
        from rfl, thickLensHingeBase_def, inner_minNormTwoPlaneSol_left hcrossSF' 0 _]
    · rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero,
        show W0 = thickLensHingeBase L tL dH nS nSF Y θs φs from rfl, thickLensHingeBase_def,
        inner_minNormTwoPlaneSol_right hcrossSF' 0 _]
  have hcrossL : cross3 nL nSF ≠ 0 := by
    intro h0
    have hnL_ne : nL ≠ 0 := fun h ↦ by
      have hn : ‖nL‖ = 1 := norm_lensNormal θs φs
      rw [h, norm_zero] at hn; norm_num at hn
    obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero hnL_ne h0
    have hnSF_norm : ‖nSF‖ = |c| := by
      rw [hc, norm_smul, Real.norm_eq_abs, norm_lensNormal, mul_one]
    have hW_SFP : inner ℝ W0 nSF = inner ℝ (Y - H) nSF := by
      have hm := hW0_mem.2; rw [mem_sharpFocusPlane_iff, inner_sub_left, sub_eq_zero] at hm
      exact hm
    have hYeq : inner ℝ (Y - H) nSF = c * f := by
      rw [← hW_SFP, hc, real_inner_smul_right, hW_nL]
    apply hdist
    rw [hYeq, hnSF_norm, abs_mul]
  have hU0_mem := algo1_step3 hW0_mem.2 hcrossL
  have hS_mem := algo1_step4 (U := H' + scheimpflugBase nL nSF W0) (s₁ := s₁) (s₂ := s₂) hnS2
  exact thickLens_algo1_soundness hf hcrossSF hW0_mem hW_nL hV_nL hU0_mem hS_mem

end ThickLens

/-! ### Section 3, item 1(b) — Rear-standard solver for fixed front standard -/

section RearStandardSolver

/-- Unit rear-standard normal `n_S` determined by a fixed lens normal `n_L`, focal length `f`,
and sharp focus plane `sharpFocusPlane Y n_SF`: normalizes `V × W` where `V = n_L × n_SF` and
`W = minNormTwoPlaneSol n_L n_SF f ⟨Y, n_SF⟩` lies on `FFP ∩ SFP`. -/
def rearStandardNormalFromLens (f : ℝ) (nL nSF Y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let V := cross3 nL nSF
  let W := minNormTwoPlaneSol nL nSF f (inner ℝ Y nSF)
  (1 / ‖cross3 V W‖) • cross3 V W

/-- Definitional unfolding of `rearStandardNormalFromLens`. -/
theorem rearStandardNormalFromLens_def (f : ℝ) (nL nSF Y : EuclideanSpace ℝ (Fin 3)) :
    rearStandardNormalFromLens f nL nSF Y =
      let V := cross3 nL nSF
      let W := minNormTwoPlaneSol nL nSF f (inner ℝ Y nSF)
      (1 / ‖cross3 V W‖) • cross3 V W := rfl

/-- Soundness of Case 1(b) (Section 3, line 172): for an arbitrary fixed lens normal `n_L` with
`cross3 n_L n_SF ≠ 0`, `f ≠ 0`, and `⟨Y, n_SF⟩ ≠ 0` (`0 ∉ SFP`), `rearStandardNormalFromLens`
and `U = minNormTwoPlaneSol n_L n_SF 0 ⟨Y, n_SF⟩` produce a unit rear-standard normal `n_S` and
sensor center `S` bringing `sharpFocusPlane Y n_SF` into exact conjugate focus with
`sensorPlane S n_S`. -/
theorem solveRearStandardFromLens_sound {f : ℝ} {nL nSF Y : EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hcrossL : cross3 nL nSF ≠ 0) (hY : inner ℝ Y nSF ≠ 0) :
    let nS := rearStandardNormalFromLens f nL nSF Y
    let S := minNormTwoPlaneSol nL nSF 0 (inner ℝ Y nSF)
    ‖nS‖ = 1 ∧
      sharpFocusPlane Y nSF = conjugateFocusPlane f S nS nL ∧
      ∀ X ∈ sharpFocusPlane Y nSF, X ∉ frontFocalPlane f nL →
        thinLensConjugate f nL X ∈ sensorPlane S nS := by
  intro nS S
  set V := cross3 nL nSF
  set W := minNormTwoPlaneSol nL nSF f (inner ℝ Y nSF)
  have hWnL : inner ℝ W nL = f := inner_minNormTwoPlaneSol_left hcrossL f (inner ℝ Y nSF)
  have hWnSF : inner ℝ W nSF = inner ℝ Y nSF :=
    inner_minNormTwoPlaneSol_right hcrossL f (inner ℝ Y nSF)
  have hW_ne : W ≠ 0 := fun h0 ↦ hf (by rw [← hWnL, h0, inner_zero_left])
  have hVW_orth : inner ℝ V W = 0 := by
    rw [real_inner_comm]; exact inner_minNormTwoPlaneSol_cross3 nL nSF f (inner ℝ Y nSF)
  have hVW_ne : cross3 V W ≠ 0 := by
    have hsq : ‖cross3 V W‖ ^ 2 = ‖V‖ ^ 2 * ‖W‖ ^ 2 := by
      have hlag := norm_cross3_sq_add_inner_sq V W
      rw [hVW_orth, zero_pow two_ne_zero, add_zero] at hlag; exact hlag
    have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hcrossL
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith [sq_pos_of_pos hV_pos, sq_pos_of_pos hW_pos]
  have hnS_norm : ‖nS‖ = 1 := by
    have hpos : 0 < ‖cross3 V W‖ := norm_pos_iff.mpr hVW_ne
    rw [show nS = (1 / ‖cross3 V W‖) • cross3 V W from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']
  have hWnS : inner ℝ W nS = 0 := by
    rw [show nS = (1 / ‖cross3 V W‖) • cross3 V W from rfl, real_inner_smul_right,
      inner_cross3_right, mul_zero]
  have hVnS : inner ℝ V nS = 0 := by
    rw [show nS = (1 / ‖cross3 V W‖) • cross3 V W from rfl, real_inner_smul_right,
      inner_cross3_left, mul_zero]
  have hcrossSF : cross3 nSF nS ≠ 0 := by
    intro h0
    have hnS_ne : nS ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnS_norm; norm_num at hnS_norm
    obtain ⟨c, hc⟩ :=
      exists_smul_eq_of_cross3_eq_zero hnS_ne (by rw [cross3_antisymm, h0, neg_zero])
    rw [← hWnSF, hc, real_inner_smul_right, hWnS, mul_zero] at hY
    exact hY rfl
  have hW_mem : W ∈ parallelSensorLensPlane nS ∩ sharpFocusPlane Y nSF :=
    ⟨hWnS, by rw [mem_sharpFocusPlane_iff, inner_sub_left, hWnSF, sub_self]⟩
  have hU_mem : S ∈ lensPlane nL ∩ sharpFocusPlane Y nSF :=
    ⟨inner_minNormTwoPlaneSol_left hcrossL 0 (inner ℝ Y nSF),
      by rw [mem_sharpFocusPlane_iff, inner_sub_left,
        inner_minNormTwoPlaneSol_right hcrossL 0 (inner ℝ Y nSF), sub_self]⟩
  have hS_mem : S ∈ sensorPlane S nS := by rw [mem_sensorPlane_iff, sub_self, inner_zero_left]
  have hcross_rel : cross3 nSF nS = (inner ℝ Y nSF / ‖cross3 V W‖) • V := by
    have hnSF_W : inner ℝ nSF W = inner ℝ Y nSF := by rw [real_inner_comm]; exact hWnSF
    have hnSF_V : inner ℝ nSF V = 0 := inner_cross3_right nL nSF
    rw [show nS = (1 / ‖cross3 V W‖) • cross3 V W from rfl, cross3_smul_right,
      cross3_cross3, hnSF_W, hnSF_V, zero_smul, sub_zero, smul_smul, one_div_mul_eq_div]
  have hVnL : inner ℝ (cross3 nSF nS) nL = 0 := by
    rw [hcross_rel, real_inner_smul_left, show inner ℝ V nL = 0 from by
      rw [real_inner_comm]; exact inner_cross3_left nL nSF, mul_zero]
  exact ⟨hnS_norm, algo1_soundness hf hcrossSF hW_mem rfl hWnL hVnL hU_mem hS_mem⟩

end RearStandardSolver

end Papers.arxiv_1102_0048.ViewCamera

end
