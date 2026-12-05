module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stéphane Mottelet, Luc de Saint Germain, Olivier Mondin, "Smart depth of field optimization
applied to a robotised view camera", arXiv:1102.0048, https://arxiv.org/abs/1102.0048
(DOI: 10.1007/s10851-011-0306-y). Original paper copyright (c) 2011 the author(s), licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1102_0048.DepthOfField
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Dimensional Tilt-Only Depth of Field Objective, Contact, and Profile

Formalization of the two-dimensional (tilt-only, zero-swing) depth of field optimization
model, objective function, constraints, boundary properties, Proposition 1 (contact of at least
two object points with the limiting sharp-focus planes), KKT contact condition, and the
profile function $n(\theta)$ together with its continuity at $\theta = 0$.

## Main declarations

* Hinge geometry and admissible set $\mathcal{A}(\theta)$:
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.hingePt`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.normalSFP`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.normalLens`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.admissibleSet`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.wedgeAdmissibleSet`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.slope`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.projSlope`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.printed_c1_lhs_eq`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.printed_c1_counterexample`.
* Objectives, Remark 4, and gradient:
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objNAbs`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.reducedObj`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objN_eq_fNumber2D`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objN_eq_upper_bound_of_eq_cot_pos`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objN_eq_upper_bound_of_eq_cot_neg`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.objN_lt_upper_bound_of_strict`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.printed_objN_neg_in_admissibleSet_witness`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.hasDerivAt_objN_a₁`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.hasDerivAt_objN_a₂`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.hasDerivAt_objN_theta`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.printed_gradN_missing_fc_witness`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.printed_gradG_missing_f_witness`.
* Proposition 1, KKT check, and profile $n(\theta)$:
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop1_fixed_angle`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop1_fixed_angle_abs`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop1_contact`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.prop1_three_points`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.kkt_single_contact_forces_cot`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.profileN`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.profileN_zero_eq_fNumberZero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.paperN0_eq_neg_reducedObj`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.continuousAt_profileN_zero`,
  `Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D.continuousOn_profileN`.

## Source correspondence

* Section 3.3.1, Eqs. (8)–(9) (lines 354–408): 2D Hinge geometry, limiting sharp
  focus planes, and f-number objective `objN`, `objNAbs`, `reducedObj`.
* Section 3.3.2, Eqs. (11)–(14), Remark 4, Proposition 1 (lines 419–451): admissible set,
  gradient, and Proposition 1.
* Section 3.3.3 (lines 477–490): profile function `profileN` and continuity at $\theta = 0$.
* Appendix A.2 (lines 839–853): KKT single-contact check `kkt_single_contact_forces_cot`.

## Formalization notes

* In Section 3.3.2 (`egpaper_for_review.tex`, line 434), Eq. (14) prints
  $-(\mathbf{X}^i - \mathbf{W}(\theta))^\top \mathbf{n^L} + f \le 0$. Since
  $\mathbf{W}(\theta) \in \mathrm{FFP}$ satisfies $\mathbf{W}(\theta)^\top \mathbf{n^L} = f$,
  that literal expression equals $2f - (\mathbf{X}^i)^\top \mathbf{n^L}$, whereas the stated
  geometric condition that $\mathbf{X}^i$ lies in front of $\mathrm{FFP}$ is
  $f \le (\mathbf{X}^i)^\top \mathbf{n^L}$, equivalently
  $0 \le (\mathbf{X}^i - \mathbf{W}(\theta))^\top \mathbf{n^L}$ (`printed_c1_lhs_eq`,
  `printed_c1_counterexample`).
* In Section 3.3.1 / 3.3.3 (`egpaper_for_review.tex`, lines 415 and 483), $N_0(z_1, z_2)$ prints
  $\frac{1}{z_1} + \frac{1}{z_2} - \frac{2}{f}$ in the denominator instead of
  $\frac{2}{f} - \frac{1}{z_1} - \frac{1}{z_2}$ (`paperN0_eq_neg_reducedObj`).
* In Section 3.3.1 (`egpaper_for_review.tex`, line 406), the signed formula $N(\theta, \mathbf{a})$
  drops the absolute value from line 402, which requires both limiting planes to satisfy
  $a_k \sin \theta \le \cos \theta$ (`wedgeAdmissibleSet`) so that the denominator remains
  positive (`printed_objN_neg_in_admissibleSet_witness`).
* In Section 3.3.2 (`egpaper_for_review.tex`, line 443) and Appendix A.2 (line 851), the
  gradient $\nabla N(\mathbf{a}, \theta)$ omits the constant factor $f / c$, and $\nabla g$
  in line 851 omits the factor $f$ in its third component (`printed_gradN_missing_fc_witness`,
  `printed_gradG_missing_f_witness`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D

open Papers.arxiv_1102_0048.ViewCamera

/-! ### Section 3.3.1–3.3.2 — 2D Hinge geometry and admissible set -/

section Geometry2D

/-- Hinge-line base point `W(θ) = (0, -f / sin θ, 0)ᵀ` for tilt-only (`φ = 0`) configurations. -/
def hingePt (f θ : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 0 (-f / Real.sin θ) 0
/-- Definitional unfolding of `hingePt`. -/
theorem hingePt_def (f θ : ℝ) : hingePt f θ = vec3 0 (-f / Real.sin θ) 0 := rfl
@[simp] theorem hingePt_apply_zero (f θ : ℝ) : hingePt f θ 0 = 0 := rfl
@[simp] theorem hingePt_apply_one (f θ : ℝ) : hingePt f θ 1 = -f / Real.sin θ := rfl
@[simp] theorem hingePt_apply_two (f θ : ℝ) : hingePt f θ 2 = 0 := rfl

/-- Normal vector `n(a) = (0, -1, a)ᵀ` of a limiting sharp-focus plane passing through HL. -/
def normalSFP (a : ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 0 (-1) a
/-- Definitional unfolding of `normalSFP`. -/
theorem normalSFP_def (a : ℝ) : normalSFP a = vec3 0 (-1) a := rfl
@[simp] theorem normalSFP_apply_zero (a : ℝ) : normalSFP a 0 = 0 := rfl
@[simp] theorem normalSFP_apply_one (a : ℝ) : normalSFP a 1 = -1 := rfl
@[simp] theorem normalSFP_apply_two (a : ℝ) : normalSFP a 2 = a := rfl

/-- Tilt-only unit optical-axis normal `n_L(θ) = (0, -sin θ, cos θ)ᵀ`. -/
def normalLens (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := lensNormal θ 0
/-- Definitional unfolding of `normalLens`. -/
theorem normalLens_def (θ : ℝ) : normalLens θ = lensNormal θ 0 := rfl
@[simp] theorem normalLens_apply_zero (θ : ℝ) : normalLens θ 0 = 0 := by simp [normalLens_def]
@[simp] theorem normalLens_apply_one (θ : ℝ) : normalLens θ 1 = -Real.sin θ := by
  simp [normalLens_def]
@[simp] theorem normalLens_apply_two (θ : ℝ) : normalLens θ 2 = Real.cos θ := by
  simp [normalLens_def]

/-- `hingePt f θ` equals `hingePoint2D f θ`. -/
theorem hingePt_eq_hingePoint2D (f θ : ℝ) : hingePt f θ = hingePoint2D f θ := rfl

/-- `normalSFP a` equals `sfpNormal2D a`. -/
theorem normalSFP_eq_sfpNormal2D (a : ℝ) : normalSFP a = sfpNormal2D a := rfl

/-- `normalLens θ` equals `lensNormal2D θ`. -/
theorem normalLens_eq_lensNormal2D (θ : ℝ) : normalLens θ = lensNormal2D θ := by
  rw [normalLens_def, lensNormal2D_eq_lensNormal]

/-- `normalLens θ` has unit Euclidean norm for all `θ`. -/
theorem norm_normalLens (θ : ℝ) : ‖normalLens θ‖ = 1 := norm_lensNormal θ 0

/-- Lower sharp-focus plane constraint `0 ≤ ⟨P - W(θ), n(a₁)⟩`. -/
def isLowerSFP (f θ a₁ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 ≤ inner ℝ (P - hingePt f θ) (normalSFP a₁)
/-- Definitional unfolding of `isLowerSFP`. -/
theorem isLowerSFP_def (f θ a₁ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    isLowerSFP f θ a₁ P ↔ 0 ≤ inner ℝ (P - hingePt f θ) (normalSFP a₁) := Iff.rfl

/-- Upper sharp-focus plane constraint `⟨P - W(θ), n(a₂)⟩ ≤ 0`. -/
def isUpperSFP (f θ a₂ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  inner ℝ (P - hingePt f θ) (normalSFP a₂) ≤ 0
/-- Definitional unfolding of `isUpperSFP`. -/
theorem isUpperSFP_def (f θ a₂ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    isUpperSFP f θ a₂ P ↔ inner ℝ (P - hingePt f θ) (normalSFP a₂) ≤ 0 := Iff.rfl

/-- Geometric front-of-focal-plane condition `f ≤ ⟨P, n_L(θ)⟩`. -/
def isInFrontOfFFP (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : Prop := f ≤ inner ℝ P (normalLens θ)
/-- Definitional unfolding of `isInFrontOfFFP`. -/
theorem isInFrontOfFFP_def (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    isInFrontOfFFP f θ P ↔ f ≤ inner ℝ P (normalLens θ) := Iff.rfl

/-- Strict front-of-focal-plane condition `f < ⟨P, n_L(θ)⟩`. -/
def isStrictInFrontOfFFP (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  f < inner ℝ P (normalLens θ)
/-- Definitional unfolding of `isStrictInFrontOfFFP`. -/
theorem isStrictInFrontOfFFP_def (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    isStrictInFrontOfFFP f θ P ↔ f < inner ℝ P (normalLens θ) := Iff.rfl

/-- When `sin θ ≠ 0`, `hingePt f θ` lies on the front focal plane `⟨W(θ), n_L(θ)⟩ = f`. -/
theorem inner_hingePt_normalLens {f θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    inner ℝ (hingePt f θ) (normalLens θ) = f := by
  rw [inner_euclid3]
  simp only [hingePt_apply_zero, hingePt_apply_one, hingePt_apply_two,
    normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
  field_simp [hsin]; ring

/-- When `sin θ ≠ 0`, `isInFrontOfFFP f θ P ↔ 0 ≤ ⟨P - W(θ), n_L(θ)⟩`. -/
theorem isInFrontOfFFP_iff_inner_sub {f θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (P : EuclideanSpace ℝ (Fin 3)) :
    isInFrontOfFFP f θ P ↔ 0 ≤ inner ℝ (P - hingePt f θ) (normalLens θ) := by
  rw [isInFrontOfFFP_def, inner_sub_left, inner_hingePt_normalLens hsin]; exact sub_nonneg.symm

/-- Formalization note for eq. `c1`: `-⟨P - W(θ), n_L(θ)⟩ + f = 2 * f - ⟨P, n_L(θ)⟩`. -/
theorem printed_c1_lhs_eq {f θ : ℝ} (hsin : Real.sin θ ≠ 0) (P : EuclideanSpace ℝ (Fin 3)) :
    -inner ℝ (P - hingePt f θ) (normalLens θ) + f = 2 * f - inner ℝ P (normalLens θ) := by
  rw [inner_sub_left, inner_hingePt_normalLens hsin]; ring

/-- Witness satisfying `f < P 2` where `P` lies strictly in front of `FFP` yet fails the
literally printed inequality `-⟨P - W(θ), n_L(θ)⟩ + f ≤ 0`. -/
theorem printed_c1_counterexample :
    let P := vec3 0 0 (3 / 2 : ℝ)
    1 < P 2 ∧
      isStrictInFrontOfFFP 1 (Real.pi / 6) P ∧
      0 < -inner ℝ (P - hingePt 1 (Real.pi / 6)) (normalLens (Real.pi / 6)) + 1 := by
  intro P
  have hinner : inner ℝ P (normalLens (Real.pi / 6)) = 3 * Real.sqrt 3 / 4 := by
    rw [inner_euclid3]
    simp [P, Real.cos_pi_div_six]
    ring
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlo : 1 < 3 * Real.sqrt 3 / 4 := by nlinarith
  have hhi : 3 * Real.sqrt 3 / 4 < 2 := by nlinarith
  have hsin : Real.sin (Real.pi / 6) ≠ 0 := by simp [Real.sin_pi_div_six]
  refine ⟨by simp [P]; norm_num, by rw [isStrictInFrontOfFFP_def, hinner]; exact hlo, ?_⟩
  rw [printed_c1_lhs_eq hsin, hinner]
  linarith

/-- Admissible set `A(θ)` of slope pairs `(a₁, a₂)` enclosing `X` between `SFP₁` and `SFP₂`
with all points in front of `FFP`. -/
def admissibleSet {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : Set (ℝ × ℝ) :=
  { a | ∀ i : Fin m,
      isLowerSFP f θ a.1 (X i) ∧ isUpperSFP f θ a.2 (X i) ∧ isInFrontOfFFP f θ (X i) }

@[simp] theorem mem_admissibleSet_iff {m : ℕ} {f : ℝ} {X : Fin m → EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ} {a : ℝ × ℝ} : a ∈ admissibleSet f X θ ↔ ∀ i : Fin m,
      isLowerSFP f θ a.1 (X i) ∧ isUpperSFP f θ a.2 (X i) ∧ isInFrontOfFFP f θ (X i) := Iff.rfl

/-- Physical depth-of-field wedge condition `a_k sin θ ≤ cos θ` with strict sum `< 2 cos θ`. -/
def isPhysicalWedge (θ a₁ a₂ : ℝ) : Prop :=
  a₁ * Real.sin θ ≤ Real.cos θ ∧ a₂ * Real.sin θ ≤ Real.cos θ ∧
    a₁ * Real.sin θ + a₂ * Real.sin θ < 2 * Real.cos θ

/-- Definitional unfolding of `isPhysicalWedge`. -/
theorem isPhysicalWedge_def (θ a₁ a₂ : ℝ) : isPhysicalWedge θ a₁ a₂ ↔
    a₁ * Real.sin θ ≤ Real.cos θ ∧ a₂ * Real.sin θ ≤ Real.cos θ ∧
      a₁ * Real.sin θ + a₂ * Real.sin θ < 2 * Real.cos θ := Iff.rfl

/-- Physically admissible set combining `admissibleSet f X θ` with `isPhysicalWedge`. -/
def wedgeAdmissibleSet {m : ℕ} (f : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    Set (ℝ × ℝ) := { a ∈ admissibleSet f X θ | isPhysicalWedge θ a.1 a.2 }

@[simp] theorem mem_wedgeAdmissibleSet_iff {m : ℕ} {f : ℝ} {X : Fin m → EuclideanSpace ℝ (Fin 3)}
    {θ : ℝ} {a : ℝ × ℝ} :
    a ∈ wedgeAdmissibleSet f X θ ↔ a ∈ admissibleSet f X θ ∧ isPhysicalWedge θ a.1 a.2 := Iff.rfl

/-- Slope coordinate `(P₂ + f / sin θ) / P₃` of point `P` with respect to the 2D hinge line. -/
def slope (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ := (P 1 + f / Real.sin θ) / P 2
/-- Definitional unfolding of `slope`. -/
theorem slope_def (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    slope f θ P = (P 1 + f / Real.sin θ) / P 2 := rfl

/-- Regularized projected slope `(P₂ sin θ + f) / P₃`, well-defined for all `θ : ℝ`. -/
def projSlope (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : ℝ := (P 1 * Real.sin θ + f) / P 2
/-- Definitional unfolding of `projSlope`. -/
theorem projSlope_def (f θ : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    projSlope f θ P = (P 1 * Real.sin θ + f) / P 2 := rfl

/-- When `sin θ ≠ 0`, `projSlope f θ P = slope f θ P * sin θ`. -/
theorem projSlope_eq_slope_mul_sin {f θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (P : EuclideanSpace ℝ (Fin 3)) : projSlope f θ P = slope f θ P * Real.sin θ := by
  rw [projSlope_def, slope_def]; field_simp [hsin]

/-- When `sin θ ≠ 0`, `slope f θ P = projSlope f θ P / sin θ`. -/
theorem slope_eq_projSlope_div_sin {f θ : ℝ} (hsin : Real.sin θ ≠ 0)
    (P : EuclideanSpace ℝ (Fin 3)) : slope f θ P = projSlope f θ P / Real.sin θ := by
  rw [projSlope_eq_slope_mul_sin hsin, mul_div_cancel_right₀ _ hsin]

/-- Coordinate expansion of `⟨P - W(θ), n(a)⟩`. -/
theorem inner_sub_hingePt_normalSFP (f θ a : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (P - hingePt f θ) (normalSFP a) = a * P 2 - (P 1 + f / Real.sin θ) := by
  rw [inner_sub_left, inner_euclid3, inner_euclid3]
  simp only [hingePt_apply_zero, hingePt_apply_one, hingePt_apply_two,
    normalSFP_apply_zero, normalSFP_apply_one, normalSFP_apply_two]; ring

/-- For `0 < P 2`, `isLowerSFP f θ a₁ P ↔ slope f θ P ≤ a₁`. -/
theorem isLowerSFP_iff_slope_le {f θ a₁ : ℝ} {P : EuclideanSpace ℝ (Fin 3)} (hz : 0 < P 2) :
    isLowerSFP f θ a₁ P ↔ slope f θ P ≤ a₁ := by
  rw [isLowerSFP_def, inner_sub_hingePt_normalSFP, sub_nonneg, slope_def, div_le_iff₀ hz]

/-- For `0 < P 2`, `isUpperSFP f θ a₂ P ↔ a₂ ≤ slope f θ P`. -/
theorem isUpperSFP_iff_le_slope {f θ a₂ : ℝ} {P : EuclideanSpace ℝ (Fin 3)} (hz : 0 < P 2) :
    isUpperSFP f θ a₂ P ↔ a₂ ≤ slope f θ P := by
  rw [isUpperSFP_def, inner_sub_hingePt_normalSFP, sub_nonpos, slope_def, le_div_iff₀ hz]

/-- For `0 < P 2`, `isInFrontOfFFP f θ P ↔ projSlope f θ P ≤ cos θ`. -/
theorem isInFrontOfFFP_iff_projSlope_le_cos {f θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < P 2) : isInFrontOfFFP f θ P ↔ projSlope f θ P ≤ Real.cos θ := by
  rw [isInFrontOfFFP_def, inner_euclid3, projSlope_def, div_le_iff₀ hz]
  simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
  constructor <;> intro h <;> linarith

/-- For `0 < P 2`, `isStrictInFrontOfFFP f θ P ↔ projSlope f θ P < cos θ`. -/
theorem isStrictInFrontOfFFP_iff_projSlope_lt_cos {f θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < P 2) : isStrictInFrontOfFFP f θ P ↔ projSlope f θ P < Real.cos θ := by
  rw [isStrictInFrontOfFFP_def, inner_euclid3, projSlope_def, div_lt_iff₀ hz]
  simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
  constructor <;> intro h <;> linarith

/-- For `sin θ ≠ 0` and `0 < P 2`, `isInFrontOfFFP f θ P ↔ slope f θ P * sin θ ≤ cos θ`. -/
theorem isInFrontOfFFP_iff_slope_sin_le_cos {f θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hsin : Real.sin θ ≠ 0) (hz : 0 < P 2) :
    isInFrontOfFFP f θ P ↔ slope f θ P * Real.sin θ ≤ Real.cos θ := by
  rw [isInFrontOfFFP_iff_projSlope_le_cos hz, projSlope_eq_slope_mul_sin hsin]

/-- For `sin θ ≠ 0` and `0 < P 2`, `isStrictInFrontOfFFP f θ P ↔ slope f θ P * sin θ < cos θ`. -/
theorem isStrictInFrontOfFFP_iff_slope_sin_lt_cos {f θ : ℝ} {P : EuclideanSpace ℝ (Fin 3)}
    (hsin : Real.sin θ ≠ 0) (hz : 0 < P 2) :
    isStrictInFrontOfFFP f θ P ↔ slope f θ P * Real.sin θ < Real.cos θ := by
  rw [isStrictInFrontOfFFP_iff_projSlope_lt_cos hz, projSlope_eq_slope_mul_sin hsin]

end Geometry2D

/-! ### Section 3.3.1–3.3.2 — Objective function, Remark 4, and gradient -/

section ObjectivesAndGradient

/-- Real-valued sign function `1` for `0 < θ`, `-1` for `θ < 0`, and `0` at `θ = 0`. -/
def tiltSign (θ : ℝ) : ℝ := if 0 < θ then 1 else if θ < 0 then -1 else 0

/-- Definitional unfolding of `tiltSign`. -/
theorem tiltSign_def (θ : ℝ) :
    tiltSign θ = if 0 < θ then 1 else if θ < 0 then -1 else 0 := rfl

@[simp] theorem tiltSign_of_pos {θ : ℝ} (hθ : 0 < θ) : tiltSign θ = 1 := by
  simp [tiltSign_def, hθ]
@[simp] theorem tiltSign_of_neg {θ : ℝ} (hθ : θ < 0) : tiltSign θ = -1 := by
  simp [tiltSign_def, hθ, not_lt_of_gt hθ]
@[simp] theorem tiltSign_zero : tiltSign 0 = 0 := by simp [tiltSign_def]

/-- Signed 2D f-number objective `N(θ, a₁, a₂)` from Section 3.3.1. -/
def objN (f c θ a₁ a₂ : ℝ) : ℝ :=
  tiltSign θ * ((a₁ - a₂) * Real.sin θ) / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) * (f / c)

/-- Definitional unfolding of `objN`. -/
theorem objN_def (f c θ a₁ a₂ : ℝ) :
    objN f c θ a₁ a₂ = tiltSign θ * ((a₁ - a₂) * Real.sin θ) /
      (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) * (f / c) := rfl

/-- Unsigned (absolute-value) 2D f-number objective `|(t₁ - t₂) / (t₁ + t₂)| (f / c)`. -/
def objNAbs (f c θ a₁ a₂ : ℝ) : ℝ :=
  |(a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)| * (f / c)

/-- Definitional unfolding of `objNAbs`. -/
theorem objNAbs_def (f c θ a₁ a₂ : ℝ) :
    objNAbs f c θ a₁ a₂ =
      |(a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)| * (f / c) := rfl

/-- Conjugate sensor distance `t(a) = f / (a sin θ - cos θ)`. -/
def sensorDist (f θ a : ℝ) : ℝ := f / (a * Real.sin θ - Real.cos θ)

/-- Definitional unfolding of `sensorDist`. -/
theorem sensorDist_def (f θ a : ℝ) : sensorDist f θ a = f / (a * Real.sin θ - Real.cos θ) := rfl

/-- Equivalence between `objNAbs` and `|(t₁ - t₂) / (t₁ + t₂)| (f / c)` when `f ≠ 0` and
both sensor conjugates are finite (`a_k sin θ - cos θ ≠ 0`). -/
theorem objNAbs_eq_sensorDist {f c θ a₁ a₂ : ℝ} (hf : f ≠ 0)
    (h₁ : a₁ * Real.sin θ - Real.cos θ ≠ 0) (h₂ : a₂ * Real.sin θ - Real.cos θ ≠ 0) :
    objNAbs f c θ a₁ a₂ = |(sensorDist f θ a₁ - sensorDist f θ a₂) /
      (sensorDist f θ a₁ + sensorDist f θ a₂)| * (f / c) := by
  rw [objNAbs_def, sensorDist_def, sensorDist_def]; congr 2
  rw [show f / (a₁ * Real.sin θ - Real.cos θ) - f / (a₂ * Real.sin θ - Real.cos θ) =
      -f * ((a₁ - a₂) * Real.sin θ) /
        ((a₁ * Real.sin θ - Real.cos θ) * (a₂ * Real.sin θ - Real.cos θ)) by
      rw [div_sub_div _ _ h₁ h₂]; ring,
    show f / (a₁ * Real.sin θ - Real.cos θ) + f / (a₂ * Real.sin θ - Real.cos θ) =
      -f * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) /
        ((a₁ * Real.sin θ - Real.cos θ) * (a₂ * Real.sin θ - Real.cos θ)) by
      rw [div_add_div _ _ h₁ h₂]; ring,
    div_div_eq_mul_div, div_mul_cancel₀ _ (mul_ne_zero h₁ h₂),
    mul_div_mul_left _ _ (neg_ne_zero.mpr hf)]

/-- Unified sign-free reduced f-number objective `(u₁ - u₂) / (2 cos θ - (u₁ + u₂)) * (f / c)`. -/
def reducedObj (f c θ u₁ u₂ : ℝ) : ℝ := (u₁ - u₂) / (2 * Real.cos θ - (u₁ + u₂)) * (f / c)
/-- Definitional unfolding of `reducedObj`. -/
theorem reducedObj_def (f c θ u₁ u₂ : ℝ) :
    reducedObj f c θ u₁ u₂ = (u₁ - u₂) / (2 * Real.cos θ - (u₁ + u₂)) * (f / c) := rfl

/-- For `0 < θ`, `objN f c θ a₁ a₂ = reducedObj f c θ (a₁ * sin θ) (a₂ * sin θ)`. -/
theorem objN_eq_reducedObj_of_pos {f c θ a₁ a₂ : ℝ} (hθ : 0 < θ) :
    objN f c θ a₁ a₂ = reducedObj f c θ (a₁ * Real.sin θ) (a₂ * Real.sin θ) := by
  rw [objN_def, reducedObj_def, tiltSign_of_pos hθ]; ring

/-- For `θ < 0`, `objN f c θ a₁ a₂ = reducedObj f c θ (a₂ * sin θ) (a₁ * sin θ)`. -/
theorem objN_eq_reducedObj_of_neg {f c θ a₁ a₂ : ℝ} (hθ : θ < 0) :
    objN f c θ a₁ a₂ = reducedObj f c θ (a₂ * Real.sin θ) (a₁ * Real.sin θ) := by
  rw [objN_def, reducedObj_def, tiltSign_of_neg hθ]; ring

/-- On `0 < θ < π` with `a₂ ≤ a₁` and `2 cos θ - (a₁ + a₂) sin θ > 0`, `objNAbs = objN`. -/
theorem objNAbs_eq_objN_of_pos {f c θ a₁ a₂ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi)
    (ha : a₂ ≤ a₁) (hd : 0 < 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) :
    objNAbs f c θ a₁ a₂ = objN f c θ a₁ a₂ := by
  rw [objNAbs_def, objN_def, tiltSign_of_pos hθ₀, one_mul, abs_of_nonneg (div_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ)))
    (le_of_lt hd))]

/-- On `-π < θ < 0` with `a₂ ≤ a₁` and `2 cos θ - (a₁ + a₂) sin θ > 0`, `objNAbs = objN`. -/
theorem objNAbs_eq_objN_of_neg {f c θ a₁ a₂ : ℝ} (hθπ : -Real.pi < θ) (hθ₀ : θ < 0)
    (ha : a₂ ≤ a₁) (hd : 0 < 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) :
    objNAbs f c θ a₁ a₂ = objN f c θ a₁ a₂ := by
  rw [objNAbs_def, objN_def, tiltSign_of_neg hθ₀, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha)
      (le_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hθ₀ hθπ))) (le_of_lt hd))]; ring

/-- Exact difference identity for `reducedObj`. -/
theorem reducedObj_sub_eq {f c θ u₁ u₂ u₁' u₂' : ℝ}
    (hd : 2 * Real.cos θ - (u₁ + u₂) ≠ 0) (hd' : 2 * Real.cos θ - (u₁' + u₂') ≠ 0) :
    reducedObj f c θ u₁' u₂' - reducedObj f c θ u₁ u₂ =
      2 * ((u₁' - u₁) * (Real.cos θ - u₂) + (u₂ - u₂') * (Real.cos θ - u₁)) /
        ((2 * Real.cos θ - (u₁' + u₂')) * (2 * Real.cos θ - (u₁ + u₂))) * (f / c) := by
  rw [reducedObj_def, reducedObj_def]; field_simp [hd, hd']; ring

/-- Monotonicity of `reducedObj` on the physical region `u_k < cos θ`. -/
theorem reducedObj_le_of_le {f c θ u₁ u₂ u₁' u₂' : ℝ} (hf : 0 ≤ f) (hc : 0 < c)
    (hu₁ : u₁ < Real.cos θ) (hu₂ : u₂ < Real.cos θ) (hle₁ : u₁ ≤ u₁') (hle₂ : u₂' ≤ u₂)
    (hd' : u₁' + u₂' < 2 * Real.cos θ) : reducedObj f c θ u₁ u₂ ≤ reducedObj f c θ u₁' u₂' := by
  have hd : 0 < 2 * Real.cos θ - (u₁ + u₂) := by linarith
  have hd'p : 0 < 2 * Real.cos θ - (u₁' + u₂') := by linarith
  rw [← sub_nonneg, reducedObj_sub_eq (ne_of_gt hd) (ne_of_gt hd'p)]
  exact mul_nonneg (div_nonneg (by nlinarith [sub_nonneg.mpr hle₁, sub_nonneg.mpr hle₂])
    (mul_nonneg (le_of_lt hd'p) (le_of_lt hd))) (div_nonneg hf (le_of_lt hc))

/-- Strict monotonicity of `reducedObj` on the physical region `u_k < cos θ`. -/
theorem reducedObj_lt_of_lt {f c θ u₁ u₂ u₁' u₂' : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hu₁ : u₁ < Real.cos θ) (hu₂ : u₂ < Real.cos θ) (hle₁ : u₁ ≤ u₁') (hle₂ : u₂' ≤ u₂)
    (hd' : u₁' + u₂' < 2 * Real.cos θ) (hstrict : u₁ < u₁' ∨ u₂' < u₂) :
    reducedObj f c θ u₁ u₂ < reducedObj f c θ u₁' u₂' := by
  have hd : 0 < 2 * Real.cos θ - (u₁ + u₂) := by linarith
  have hd'p : 0 < 2 * Real.cos θ - (u₁' + u₂') := by linarith
  rw [← sub_pos, reducedObj_sub_eq (ne_of_gt hd) (ne_of_gt hd'p)]
  have hsum : 0 < (u₁' - u₁) * (Real.cos θ - u₂) + (u₂ - u₂') * (Real.cos θ - u₁) := by
    rcases hstrict with h | h <;> nlinarith [sub_pos.mpr h, sub_pos.mpr hu₁, sub_pos.mpr hu₂]
  exact mul_pos (div_pos (by linarith) (mul_pos hd'p hd)) (div_pos hf hc)

/-- Saturation at `FFP`: if `u₁ = cos θ` and `u₂ < cos θ`, then `reducedObj = f / c`. -/
theorem reducedObj_eq_upper_bound_of_eq_cos {f c θ u₁ u₂ : ℝ} (hu₁ : u₁ = Real.cos θ)
    (hu₂ : u₂ < Real.cos θ) : reducedObj f c θ u₁ u₂ = f / c := by
  rw [reducedObj_def, hu₁, show 2 * Real.cos θ - (Real.cos θ + u₂) = Real.cos θ - u₂ by ring,
    div_self (sub_ne_zero.mpr (ne_of_gt hu₂)), one_mul]

/-- Strict upper bound `0 ≤ reducedObj < f / c` when `u₂ ≤ u₁ < cos θ`. -/
theorem reducedObj_lt_upper_bound_of_strict {f c θ u₁ u₂ : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hle : u₂ ≤ u₁) (hu₁ : u₁ < Real.cos θ) :
    0 ≤ reducedObj f c θ u₁ u₂ ∧ reducedObj f c θ u₁ u₂ < f / c := by
  have hd : 0 < 2 * Real.cos θ - (u₁ + u₂) := by linarith
  have hfc : 0 < f / c := div_pos hf hc
  have hlt : (u₁ - u₂) / (2 * Real.cos θ - (u₁ + u₂)) < 1 := (div_lt_one hd).mpr (by linarith)
  rw [reducedObj_def]
  exact ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hle) (le_of_lt hd)) (le_of_lt hfc), by nlinarith⟩

/-- Crossing behind `FFP` (`u₂ < cos θ < u₁`) makes the unsigned ratio strictly exceed `f / c`
away from the pole `2 cos θ - (u₁ + u₂) = 0`. -/
theorem reducedObj_abs_gt_upper_bound_of_gt_cos {f c θ u₁ u₂ : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hu₂ : u₂ < Real.cos θ) (hu₁ : Real.cos θ < u₁) (hd : 2 * Real.cos θ - (u₁ + u₂) ≠ 0) :
    f / c < |(u₁ - u₂) / (2 * Real.cos θ - (u₁ + u₂))| * (f / c) := by
  set x := Real.cos θ - u₂; set y := u₁ - Real.cos θ
  have hden : 2 * Real.cos θ - (u₁ + u₂) = x - y := by dsimp [x, y]; ring
  have habs : 1 < |(x + y) / (x - y)| := by
    rw [abs_div, abs_of_pos (by dsimp [x, y]; linarith)]
    exact (one_lt_div (abs_pos.mpr (by rwa [← hden]))).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  rw [show u₁ - u₂ = x + y by dsimp [x, y]; ring, hden]
  have hfc : 0 < f / c := div_pos hf hc; nlinarith

/-- Remark 4 (positive tilt): if `0 < θ < π`, `a₂ < a₁`, and `a₁ = cot θ`, `objN = f / c`. -/
theorem objN_eq_upper_bound_of_eq_cot_pos {f c θ a₁ a₂ : ℝ} (hθ₀ : 0 < θ) (hθπ : θ < Real.pi)
    (ha : a₂ < a₁) (hcot : a₁ = Real.cos θ / Real.sin θ) : objN f c θ a₁ a₂ = f / c := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ; rw [objN_eq_reducedObj_of_pos hθ₀]
  refine reducedObj_eq_upper_bound_of_eq_cos (by rw [hcot, div_mul_cancel₀ _ (ne_of_gt hsin)]) ?_
  rw [hcot] at ha; exact (lt_div_iff₀ hsin).mp ha

/-- Remark 4 (negative tilt): if `-π < θ < 0`, `a₂ < a₁`, and `a₂ = cot θ`, `objN = f / c`. -/
theorem objN_eq_upper_bound_of_eq_cot_neg {f c θ a₁ a₂ : ℝ} (hθπ : -Real.pi < θ) (hθ₀ : θ < 0)
    (ha : a₂ < a₁) (hcot : a₂ = Real.cos θ / Real.sin θ) : objN f c θ a₁ a₂ = f / c := by
  have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hθ₀ hθπ; rw [objN_eq_reducedObj_of_neg hθ₀]
  refine reducedObj_eq_upper_bound_of_eq_cos (by rw [hcot, div_mul_cancel₀ _ (ne_of_lt hsin)]) ?_
  rw [hcot] at ha; exact (div_lt_iff_of_neg hsin).mp ha

/-- Strict upper bound `0 ≤ objN < f / c` when `0 < f`, `0 < c`, `θ ∈ (-π, π) \ {0}`,
`a₂ ≤ a₁`, and both limiting planes lie strictly on the object side of `FFP`. -/
theorem objN_lt_upper_bound_of_strict {f c θ a₁ a₂ : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0) (ha : a₂ ≤ a₁)
    (h₁ : a₁ * Real.sin θ < Real.cos θ) (h₂ : a₂ * Real.sin θ < Real.cos θ) :
    0 ≤ objN f c θ a₁ a₂ ∧ objN f c θ a₁ a₂ < f / c := by
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · rw [objN_eq_reducedObj_of_neg hneg]
    exact reducedObj_lt_upper_bound_of_strict hf hc
      (mul_le_mul_of_nonpos_right ha (le_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁))) h₂
  · rw [objN_eq_reducedObj_of_pos hpos]
    exact reducedObj_lt_upper_bound_of_strict hf hc
      (mul_le_mul_of_nonneg_right ha (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂))) h₁

/-- Partial derivative of `objN f c θ · a₂` with respect to `a₁`. -/
theorem hasDerivAt_objN_a₁ {f c θ a₁ a₂ : ℝ} (hd : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    HasDerivAt (fun x ↦ objN f c θ x a₂) (2 * tiltSign θ * Real.sin θ *
      (Real.cos θ - a₂ * Real.sin θ) / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 *
      (f / c)) a₁ := by
  have hn : HasDerivAt (fun x ↦ tiltSign θ * ((x - a₂) * Real.sin θ))
      (tiltSign θ * Real.sin θ) a₁ := by
    simpa using (((hasDerivAt_id a₁).sub_const a₂).mul_const (Real.sin θ)).const_mul (tiltSign θ)
  have hd1 : HasDerivAt (fun x ↦ 2 * Real.cos θ - (x + a₂) * Real.sin θ) (-Real.sin θ) a₁ := by
    simpa using (((hasDerivAt_id a₁).add_const a₂).mul_const (Real.sin θ)).const_sub
      (2 * Real.cos θ)
  have hq : HasDerivAt (fun x ↦ objN f c θ x a₂)
      ((tiltSign θ * Real.sin θ * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) -
        tiltSign θ * ((a₁ - a₂) * Real.sin θ) * (-Real.sin θ)) /
        (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c)) a₁ := by
    simpa only [objN_def] using (hn.fun_div hd1 hd).mul_const (f / c)
  exact hq.congr_deriv (by ring)

/-- Partial derivative of `objN f c θ a₁ ·` with respect to `a₂`. -/
theorem hasDerivAt_objN_a₂ {f c θ a₁ a₂ : ℝ} (hd : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    HasDerivAt (fun x ↦ objN f c θ a₁ x) (2 * tiltSign θ * Real.sin θ *
      (-Real.cos θ + a₁ * Real.sin θ) / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 *
      (f / c)) a₂ := by
  have hn : HasDerivAt (fun x ↦ tiltSign θ * ((a₁ - x) * Real.sin θ))
      (-tiltSign θ * Real.sin θ) a₂ := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (((hasDerivAt_id a₂).const_sub a₁).mul_const (Real.sin θ)).const_mul (tiltSign θ)
  have hd1 : HasDerivAt (fun x ↦ 2 * Real.cos θ - (a₁ + x) * Real.sin θ) (-Real.sin θ) a₂ := by
    simpa using (((hasDerivAt_id a₂).const_add a₁).mul_const (Real.sin θ)).const_sub
      (2 * Real.cos θ)
  have hq : HasDerivAt (fun x ↦ objN f c θ a₁ x)
      ((-tiltSign θ * Real.sin θ * (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) -
        tiltSign θ * ((a₁ - a₂) * Real.sin θ) * (-Real.sin θ)) /
        (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c)) a₂ := by
    simpa only [objN_def] using (hn.fun_div hd1 hd).mul_const (f / c)
  exact hq.congr_deriv (by ring)

/-- Partial derivative of `objN f c · a₁ a₂` with respect to `θ` away from `θ = 0`. -/
theorem hasDerivAt_objN_theta {f c θ a₁ a₂ : ℝ} (hθ : θ ≠ 0)
    (hd : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    HasDerivAt (fun t ↦ objN f c t a₁ a₂)
      (2 * tiltSign θ * (a₁ - a₂) / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c)) θ := by
  have hn := ((Real.hasDerivAt_sin θ).const_mul (a₁ - a₂)).const_mul (tiltSign θ)
  have hd1 := ((Real.hasDerivAt_cos θ).const_mul 2).fun_sub
    ((Real.hasDerivAt_sin θ).const_mul (a₁ + a₂))
  have heq : (fun t ↦ objN f c t a₁ a₂) =ᶠ[nhds θ]
      (fun t ↦ tiltSign θ * ((a₁ - a₂) * Real.sin t) /
        (2 * Real.cos t - (a₁ + a₂) * Real.sin t) * (f / c)) := by
    rcases lt_or_gt_of_ne hθ with hneg | hpos
    · filter_upwards [eventually_lt_nhds hneg] with t ht
      rw [objN_def, tiltSign_of_neg hneg, tiltSign_of_neg ht]
    · filter_upwards [eventually_gt_nhds hpos] with t ht
      rw [objN_def, tiltSign_of_pos hpos, tiltSign_of_pos ht]
  refine (((hn.fun_div hd1 hd).mul_const (f / c)).congr_of_eventuallyEq heq).congr_deriv ?_
  linear_combination 2 * tiltSign θ * (a₁ - a₂) * (f / c) * (Real.sin_sq_add_cos_sq θ) /
    (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2

/-- Equivalence between denominator-factored gradient entries and `cot θ` form (`sin θ ≠ 0`). -/
theorem gradient_cot_form {f c θ a₁ a₂ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (2 * tiltSign θ * Real.sin θ * (Real.cos θ - a₂ * Real.sin θ) /
      (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c) =
      2 * tiltSign θ * (Real.cos θ / Real.sin θ - a₂) /
        (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2 * (f / c)) ∧
    (2 * tiltSign θ * Real.sin θ * (-Real.cos θ + a₁ * Real.sin θ) /
      (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c) =
      2 * tiltSign θ * (-(Real.cos θ / Real.sin θ) + a₁) /
        (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2 * (f / c)) ∧
    (2 * tiltSign θ * (a₁ - a₂) /
      (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c) =
      2 * tiltSign θ * ((a₁ - a₂) / Real.sin θ ^ 2) /
        (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2 * (f / c)) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hsin]

end ObjectivesAndGradient

/-! ### Section 3.3.2 & Appendix A.2 — Proposition 1 and KKT contact conditions -/

section Prop1

/-- Non-collinearity of three points in `(X₂, X₃)` via nonvanishing triangle determinant. -/
def IsNonCollinearYZ (X : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (X 1 1 - X 0 1) * (X 2 2 - X 0 2) ≠ (X 2 1 - X 0 1) * (X 1 2 - X 0 2)

/-- Definitional unfolding of `IsNonCollinearYZ`. -/
theorem isNonCollinearYZ_def (X : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    IsNonCollinearYZ X ↔
      (X 1 1 - X 0 1) * (X 2 2 - X 0 2) ≠ (X 2 1 - X 0 1) * (X 1 2 - X 0 2) := Iff.rfl

/-- Non-collinearity in `(X₂, X₃)` implies distinct projected slopes for any `θ : ℝ`. -/
theorem exists_projSlope_ne_of_nonCollinearYZ {f : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hz : ∀ i : Fin 3, X i 2 ≠ 0) (hnc : IsNonCollinearYZ X) (θ : ℝ) :
    ∃ i j : Fin 3, projSlope f θ (X i) ≠ projSlope f θ (X j) := by
  by_contra hall; push Not at hall
  set u := projSlope f θ (X 0)
  have heq : ∀ i : Fin 3, X i 1 * Real.sin θ + f = u * X i 2 := fun i ↦ by
    have hi := hall i 0; dsimp [u] at hi ⊢; rw [← hi, projSlope_def, div_mul_cancel₀ _ (hz i)]
  have hd1 : (X 1 1 - X 0 1) * Real.sin θ = u * (X 1 2 - X 0 2) := by linarith [heq 0, heq 1]
  have hd2 : (X 2 1 - X 0 1) * Real.sin θ = u * (X 2 2 - X 0 2) := by linarith [heq 0, heq 2]
  apply hnc
  by_cases hsin : Real.sin θ = 0
  · have hu : u ≠ 0 := fun hu0 ↦ by
      have h0 := heq 0; rw [hsin, mul_zero, zero_add, hu0, zero_mul] at h0; exact hf h0
    rw [hsin, mul_zero] at hd1 hd2
    rw [(mul_eq_zero.mp hd1.symm).resolve_left hu,
      (mul_eq_zero.mp hd2.symm).resolve_left hu, mul_zero, mul_zero]
  · have hmul : ((X 1 1 - X 0 1) * (X 2 2 - X 0 2) - (X 2 1 - X 0 1) * (X 1 2 - X 0 2)) *
        Real.sin θ = 0 := by linear_combination (X 2 2 - X 0 2) * hd1 - (X 1 2 - X 0 2) * hd2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsin)

/-- When `sin θ ≠ 0`, `IsNonCollinearYZ X` guarantees two distinct slopes `slope f θ (X i)`. -/
theorem exists_slope_ne_of_nonCollinearYZ {f θ : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : f ≠ 0) (hsin : Real.sin θ ≠ 0) (hz : ∀ i : Fin 3, X i 2 ≠ 0)
    (hnc : IsNonCollinearYZ X) : ∃ i j : Fin 3, slope f θ (X i) ≠ slope f θ (X j) := by
  obtain ⟨i, j, hij⟩ := exists_projSlope_ne_of_nonCollinearYZ hf hz hnc θ
  exact ⟨i, j, fun hEq ↦ hij (by
    rw [projSlope_eq_slope_mul_sin hsin, projSlope_eq_slope_mul_sin hsin, hEq])⟩

/-- Maximum projected slope `sup_i projSlope f θ (X i)` over a nonempty finite point cloud. -/
def maxProjSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ projSlope f θ (X i))

/-- Definitional unfolding of `maxProjSlope`. -/
theorem maxProjSlope_def {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    maxProjSlope f θ X = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ projSlope f θ (X i)) := rfl

/-- Minimum projected slope `inf_i projSlope f θ (X i)` over a nonempty finite point cloud. -/
def minProjSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ projSlope f θ (X i))

/-- Definitional unfolding of `minProjSlope`. -/
theorem minProjSlope_def {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    minProjSlope f θ X = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ projSlope f θ (X i)) := rfl

/-- Maximum slope `sup_i slope f θ (X i)` over a nonempty finite point cloud. -/
def maxSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ slope f θ (X i))

/-- Definitional unfolding of `maxSlope`. -/
theorem maxSlope_def {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    maxSlope f θ X = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ slope f θ (X i)) := rfl

/-- Minimum slope `inf_i slope f θ (X i)` over a nonempty finite point cloud. -/
def minSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ slope f θ (X i))

/-- Definitional unfolding of `minSlope`. -/
theorem minSlope_def {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ) (X : Fin m → EuclideanSpace ℝ (Fin 3)) :
    minSlope f θ X = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ slope f θ (X i)) := rfl

private lemma maxProjSlope_lt_cos_of_strict {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hz : ∀ i : Fin m, 0 < X i 2)
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i)) : maxProjSlope f θ X < Real.cos θ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ projSlope f θ (X j))
  change maxProjSlope f θ X = projSlope f θ (X i) at hi
  rw [hi]; exact (isStrictInFrontOfFFP_iff_projSlope_lt_cos (hz i)).mp (hffp i)

private lemma minProjSlope_lt_cos_of_strict {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hz : ∀ i : Fin m, 0 < X i 2)
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i)) : minProjSlope f θ X < Real.cos θ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ projSlope f θ (X j))
  change minProjSlope f θ X = projSlope f θ (X i) at hi
  rw [hi]; exact (isStrictInFrontOfFFP_iff_projSlope_lt_cos (hz i)).mp (hffp i)

private lemma minSlope_le_maxSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : minSlope f θ X ≤ maxSlope f θ X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ slope f θ (X j))
  change minSlope f θ X = slope f θ (X i) at hi
  rw [hi]; exact Finset.le_sup' (fun j ↦ slope f θ (X j)) (Finset.mem_univ i)

private lemma minProjSlope_le_maxProjSlope {m : ℕ} [Nonempty (Fin m)] (f θ : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : minProjSlope f θ X ≤ maxProjSlope f θ X := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ projSlope f θ (X j))
  change minProjSlope f θ X = projSlope f θ (X i) at hi
  rw [hi]; exact Finset.le_sup' (fun j ↦ projSlope f θ (X j)) (Finset.mem_univ i)

private lemma sin_ne_zero_of_mem_Ioo_diff {θ : ℝ}
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0) : Real.sin θ ≠ 0 := by
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁)
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂)

private lemma sup'_mul_pos_eq {m : ℕ} [Nonempty (Fin m)] (g : Fin m → ℝ) {s : ℝ} (hs : 0 < s) :
    Finset.univ.sup' Finset.univ_nonempty g * s =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i * s) := by
  refine le_antisymm ((le_div_iff₀ hs).mp (Finset.sup'_le _ _ fun i _ ↦ (le_div_iff₀ hs).mpr
    (Finset.le_sup' (fun j ↦ g j * s) (Finset.mem_univ i)))) (Finset.sup'_le _ _ fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' g (Finset.mem_univ i)) (le_of_lt hs))

private lemma inf'_mul_pos_eq {m : ℕ} [Nonempty (Fin m)] (g : Fin m → ℝ) {s : ℝ} (hs : 0 < s) :
    Finset.univ.inf' Finset.univ_nonempty g * s =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ g i * s) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.inf'_le g (Finset.mem_univ i)) (le_of_lt hs)) ((div_le_iff₀ hs).mp
    (Finset.le_inf' _ _ fun i _ ↦ (div_le_iff₀ hs).mpr
      (Finset.inf'_le (fun j ↦ g j * s) (Finset.mem_univ i))))

private lemma sup'_mul_neg_eq {m : ℕ} [Nonempty (Fin m)] (g : Fin m → ℝ) {s : ℝ} (hs : s < 0) :
    Finset.univ.sup' Finset.univ_nonempty g * s =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ g i * s) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ mul_le_mul_of_nonpos_right
    (Finset.le_sup' g (Finset.mem_univ i)) (le_of_lt hs)) ((le_div_iff_of_neg hs).mp
    (Finset.sup'_le _ _ fun i _ ↦ (le_div_iff_of_neg hs).mpr
      (Finset.inf'_le (fun j ↦ g j * s) (Finset.mem_univ i))))

private lemma inf'_mul_neg_eq {m : ℕ} [Nonempty (Fin m)] (g : Fin m → ℝ) {s : ℝ} (hs : s < 0) :
    Finset.univ.inf' Finset.univ_nonempty g * s =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i * s) := by
  refine le_antisymm ((div_le_iff_of_neg hs).mp (Finset.le_inf' _ _ fun i _ ↦
    (div_le_iff_of_neg hs).mpr (Finset.le_sup' (fun j ↦ g j * s) (Finset.mem_univ i))))
    (Finset.sup'_le _ _ fun i _ ↦ mul_le_mul_of_nonpos_right
      (Finset.inf'_le g (Finset.mem_univ i)) (le_of_lt hs))

/-- For `0 < sin θ`, `maxSlope * sin θ = maxProjSlope` and `minSlope * sin θ = minProjSlope`. -/
theorem slope_mul_sin_eq_of_sin_pos {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (hsin : 0 < Real.sin θ) :
    maxSlope f θ X * Real.sin θ = maxProjSlope f θ X ∧
      minSlope f θ X * Real.sin θ = minProjSlope f θ X := by
  have h := fun i ↦ (projSlope_eq_slope_mul_sin (f := f) (ne_of_gt hsin) (X i)).symm
  exact ⟨(sup'_mul_pos_eq _ hsin).trans (by simp_rw [h]; rfl),
    (inf'_mul_pos_eq _ hsin).trans (by simp_rw [h]; rfl)⟩

/-- For `sin θ < 0`, `maxSlope * sin θ = minProjSlope` and `minSlope * sin θ = maxProjSlope`. -/
theorem slope_mul_sin_eq_of_sin_neg {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (hsin : Real.sin θ < 0) :
    maxSlope f θ X * Real.sin θ = minProjSlope f θ X ∧
      minSlope f θ X * Real.sin θ = maxProjSlope f θ X := by
  have h := fun i ↦ (projSlope_eq_slope_mul_sin (f := f) (ne_of_lt hsin) (X i)).symm
  exact ⟨(sup'_mul_neg_eq _ hsin).trans (by simp_rw [h]; rfl),
    (inf'_mul_neg_eq _ hsin).trans (by simp_rw [h]; rfl)⟩

/-- On `(-π, π) \ {0}`, `objN f c θ (maxSlope f θ X) (minSlope f θ X)` equals
`reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X)`. -/
theorem objN_maxSlope_minSlope_eq_reducedObj {m : ℕ} [Nonempty (Fin m)] {f c θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi)
    (hθ₀ : θ ≠ 0) :
    objN f c θ (maxSlope f θ X) (minSlope f θ X) =
      reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X) := by
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_neg X (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁)
    rw [objN_eq_reducedObj_of_neg hneg, h1, h2]
  · obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_pos X (Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂)
    rw [objN_eq_reducedObj_of_pos hpos, h1, h2]

/-- When all points lie strictly in front of `FFP` (`X i 2 > 0`),
`(maxSlope f θ X, minSlope f θ X) ∈ wedgeAdmissibleSet f X θ`. -/
theorem maxSlope_minSlope_mem_wedgeAdmissibleSet {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi)
    (hθ₀ : θ ≠ 0) (hz : ∀ i : Fin m, 0 < X i 2)
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i)) :
    (maxSlope f θ X, minSlope f θ X) ∈ wedgeAdmissibleSet f X θ := by
  refine ⟨fun i ↦ ⟨(isLowerSFP_iff_slope_le (hz i)).mpr
    (Finset.le_sup' (fun j ↦ slope f θ (X j)) (Finset.mem_univ i)),
    (isUpperSFP_iff_le_slope (hz i)).mpr
      (Finset.inf'_le (fun j ↦ slope f θ (X j)) (Finset.mem_univ i)),
    le_of_lt (hffp i)⟩, ?_⟩
  have hmax := maxProjSlope_lt_cos_of_strict hz hffp
  have hmin := minProjSlope_lt_cos_of_strict hz hffp
  rw [isPhysicalWedge_def]
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_neg X (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁)
    rw [h1, h2]; exact ⟨le_of_lt hmin, le_of_lt hmax, by linarith⟩
  · obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_pos X (Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂)
    rw [h1, h2]; exact ⟨le_of_lt hmax, le_of_lt hmin, by linarith⟩

private lemma prop1_core {f c θ u₁ u₂ v₁ v₂ : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hu₁ : u₁ < Real.cos θ) (hu₂ : u₂ < Real.cos θ) (hv₁ : u₁ ≤ v₁) (hv₂ : v₂ ≤ u₂)
    (hsum : v₁ + v₂ < 2 * Real.cos θ) :
    reducedObj f c θ u₁ u₂ ≤ reducedObj f c θ v₁ v₂ ∧
      (reducedObj f c θ v₁ v₂ = reducedObj f c θ u₁ u₂ ↔ v₁ = u₁ ∧ v₂ = u₂) := by
  refine ⟨reducedObj_le_of_le (le_of_lt hf) hc hu₁ hu₂ hv₁ hv₂ hsum, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hnot : ¬ (u₁ < v₁ ∨ v₂ < u₂) :=
      fun hs ↦ by linarith [reducedObj_lt_of_lt hf hc hu₁ hu₂ hv₁ hv₂ hsum hs]
    push Not at hnot; exact ⟨le_antisymm hnot.1 hv₁, le_antisymm hv₂ hnot.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma slope_to_proj_bounds {m : ℕ} [Nonempty (Fin m)] {f c θ a₁ a₂ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi)
    (hθ₀ : θ ≠ 0) (hz : ∀ i : Fin m, 0 < X i 2) (ha : (a₁, a₂) ∈ admissibleSet f X θ) :
    let u₁ := if 0 < θ then a₁ * Real.sin θ else a₂ * Real.sin θ
    let u₂ := if 0 < θ then a₂ * Real.sin θ else a₁ * Real.sin θ
    maxProjSlope f θ X ≤ u₁ ∧ u₂ ≤ minProjSlope f θ X ∧ u₁ + u₂ = (a₁ + a₂) * Real.sin θ ∧
      objN f c θ a₁ a₂ = reducedObj f c θ u₁ u₂ ∧
      |(a₁ - a₂) * Real.sin θ / (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ)| =
        |(u₁ - u₂) / (2 * Real.cos θ - (u₁ + u₂))| := by
  have hle_slopes : maxSlope f θ X ≤ a₁ ∧ a₂ ≤ minSlope f θ X :=
    ⟨Finset.sup'_le _ _ fun i _ ↦ (isLowerSFP_iff_slope_le (hz i)).mp (ha i).1,
     Finset.le_inf' _ _ fun i _ ↦ (isUpperSFP_iff_le_slope (hz i)).mp (ha i).2.1⟩
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁
    obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_neg X hsin
    simp only [not_lt_of_gt hneg, ↓reduceIte]
    refine ⟨by rw [← h2]; exact mul_le_mul_of_nonpos_right hle_slopes.2 (le_of_lt hsin),
      by rw [← h1]; exact mul_le_mul_of_nonpos_right hle_slopes.1 (le_of_lt hsin),
      by ring, objN_eq_reducedObj_of_neg hneg, ?_⟩
    rw [← abs_neg]; congr 1; rw [neg_div']; ring_nf
  · have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hθπ₂
    obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_pos X hsin
    simp only [hpos, ↓reduceIte]
    refine ⟨by rw [← h1]; exact mul_le_mul_of_nonneg_right hle_slopes.1 (le_of_lt hsin),
      by rw [← h2]; exact mul_le_mul_of_nonneg_right hle_slopes.2 (le_of_lt hsin),
      by ring, objN_eq_reducedObj_of_pos hpos, by congr 1; ring_nf⟩

/-- Fixed-angle optimality (Proposition 1 at fixed `θ`): `(maxSlope f θ X, minSlope f θ X)`
uniquely minimizes `objN` over `wedgeAdmissibleSet f X θ` under strict `FFP` feasibility. -/
theorem prop1_fixed_angle {m : ℕ} [Nonempty (Fin m)] {f c θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0)
    (hz : ∀ i : Fin m, 0 < X i 2) (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i))
    {a₁ a₂ : ℝ} (ha : (a₁, a₂) ∈ wedgeAdmissibleSet f X θ) :
    objN f c θ (maxSlope f θ X) (minSlope f θ X) ≤ objN f c θ a₁ a₂ ∧
      (objN f c θ a₁ a₂ = objN f c θ (maxSlope f θ X) (minSlope f θ X) ↔
        a₁ = maxSlope f θ X ∧ a₂ = minSlope f θ X) := by
  have hmax_lt := maxProjSlope_lt_cos_of_strict hz hffp
  have hmin_lt := minProjSlope_lt_cos_of_strict hz hffp
  have hsin := sin_ne_zero_of_mem_Ioo_diff hθπ₁ hθπ₂ hθ₀
  obtain ⟨hu₁, hu₂, _, hobj, _⟩ := slope_to_proj_bounds (c := c) hθπ₁ hθπ₂ hθ₀ hz ha.1
  have hw := ha.2; rw [isPhysicalWedge_def] at hw
  rw [objN_maxSlope_minSlope_eq_reducedObj hθπ₁ hθπ₂ hθ₀, hobj]
  obtain ⟨hle, heq⟩ := prop1_core hf hc hmax_lt hmin_lt hu₁ hu₂ (by linarith [hw.2.2])
  refine ⟨hle, heq.trans ?_⟩
  by_cases hp : 0 < θ
  · obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_pos (f := f) X
      (Real.sin_pos_of_pos_of_lt_pi hp hθπ₂)
    simp only [hp, ↓reduceIte, ← h1, ← h2]
    exact ⟨fun ⟨ha1, ha2⟩ ↦ ⟨mul_right_cancel₀ hsin ha1, mul_right_cancel₀ hsin ha2⟩,
      by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · have hneg := lt_of_le_of_ne (not_lt.mp hp) hθ₀
    obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_neg (f := f) X
      (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθπ₁)
    simp only [hp, ↓reduceIte, ← h1, ← h2]
    exact ⟨fun ⟨ha2, ha1⟩ ↦ ⟨mul_right_cancel₀ hsin ha1, mul_right_cancel₀ hsin ha2⟩,
      by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩

private lemma reducedObj_le_abs_pair {f c θ u₁ u₂ u₁' u₂' : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hu₂_le : u₂ ≤ u₁) (hu₁ : u₁ < Real.cos θ) (hu₁' : u₁ ≤ u₁') (hu₂' : u₂' ≤ u₂)
    (hden : 2 * Real.cos θ - (u₁' + u₂') ≠ 0) :
    reducedObj f c θ u₁ u₂ ≤ |(u₁' - u₂') / (2 * Real.cos θ - (u₁' + u₂'))| * (f / c) := by
  have hu₂ := lt_of_le_of_lt hu₂_le hu₁
  have hub := (reducedObj_lt_upper_bound_of_strict hf hc hu₂_le hu₁).2
  rcases lt_trichotomy u₁' (Real.cos θ) with hlt | heq | hgt
  · have hle := reducedObj_le_of_le (le_of_lt hf) hc hu₁ hu₂ hu₁' hu₂' (by linarith)
    rwa [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
  · rw [heq, show 2 * Real.cos θ - (Real.cos θ + u₂') = Real.cos θ - u₂' by ring,
      div_self (by linarith), abs_one, one_mul]; exact le_of_lt hub
  · exact le_of_lt (lt_trans hub (reducedObj_abs_gt_upper_bound_of_gt_cos hf hc (by linarith) hgt
      hden))

/-- Fixed-angle optimality for `objNAbs` over `admissibleSet f X θ` away from the pole. -/
theorem prop1_fixed_angle_abs {m : ℕ} [Nonempty (Fin m)] {f c θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0)
    (hz : ∀ i : Fin m, 0 < X i 2) (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i))
    {a₁ a₂ : ℝ} (ha : (a₁, a₂) ∈ admissibleSet f X θ)
    (hd : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0) :
    objNAbs f c θ (maxSlope f θ X) (minSlope f θ X) ≤ objNAbs f c θ a₁ a₂ := by
  have hmax_lt := maxProjSlope_lt_cos_of_strict hz hffp
  have hmin_le := minProjSlope_le_maxProjSlope f θ X
  have hmin_le_max := minSlope_le_maxSlope f θ X
  have hopt_mem := maxSlope_minSlope_mem_wedgeAdmissibleSet hθπ₁ hθπ₂ hθ₀ hz hffp
  have hopt_den : 0 < 2 * Real.cos θ - (maxSlope f θ X + minSlope f θ X) * Real.sin θ := by
    have hw := hopt_mem.2; rw [isPhysicalWedge_def] at hw; linarith [hw.2.2]
  have hopt_eq : objNAbs f c θ (maxSlope f θ X) (minSlope f θ X) =
      reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X) := by
    rw [← objN_maxSlope_minSlope_eq_reducedObj hθπ₁ hθπ₂ hθ₀]
    rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
    · exact objNAbs_eq_objN_of_neg hθπ₁ hneg hmin_le_max hopt_den
    · exact objNAbs_eq_objN_of_pos hpos hθπ₂ hmin_le_max hopt_den
  obtain ⟨hu₁, hu₂, hsum_eq, _, habs⟩ := slope_to_proj_bounds (c := c) hθπ₁ hθπ₂ hθ₀ hz ha
  rw [hopt_eq, objNAbs_def, habs]
  exact reducedObj_le_abs_pair hf hc hmin_le hmax_lt hu₁ hu₂ (by rw [hsum_eq]; exact hd)

/-- Whenever `∀ i, f < X i 2`, there exists `θ ∈ (0, π)` placing all `X i` strictly in front
of `FFP`. -/
theorem exists_strict_feasible_pos_angle {m : ℕ} {f : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : ∀ i : Fin m, f < X i 2) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i) := by
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin m, isStrictInFrontOfFFP f t (X i) := by
    rw [Filter.eventually_all]; intro i
    have hcont : ContinuousAt (fun t ↦ -(X i 1 * Real.sin t) + X i 2 * Real.cos t) 0 := by fun_prop
    have hexp : ∀ t, inner ℝ (X i) (normalLens t) = -(X i 1 * Real.sin t) + X i 2 * Real.cos t :=
      fun t ↦ by
        rw [inner_euclid3]
        simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two]
        ring
    have h0 : f < -(X i 1 * Real.sin 0) + X i 2 * Real.cos 0 := by simpa using hf i
    exact (hcont.eventually (eventually_gt_nhds h0)).mono fun t ht ↦ by
      rw [isStrictInFrontOfFFP_def, hexp t]; exact ht
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hev.and (eventually_lt_nhds Real.pi_pos))
  have hmem : dist (r / 2) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]; linarith
  exact ⟨r / 2, ⟨half_pos hr_pos, (hr hmem).2⟩, (hr hmem).1⟩

private lemma minSlope_lt_maxSlope_of_exists_ne {m : ℕ} [Nonempty (Fin m)] {f θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)}
    (hdiff : ∃ i j : Fin m, slope f θ (X i) ≠ slope f θ (X j)) :
    minSlope f θ X < maxSlope f θ X := by
  obtain ⟨j₁, j₂, hj⟩ := hdiff
  have h1a := Finset.inf'_le (fun k ↦ slope f θ (X k)) (Finset.mem_univ j₁)
  have h1b := Finset.le_sup' (fun k ↦ slope f θ (X k)) (Finset.mem_univ j₁)
  have h2a := Finset.inf'_le (fun k ↦ slope f θ (X k)) (Finset.mem_univ j₂)
  have h2b := Finset.le_sup' (fun k ↦ slope f θ (X k)) (Finset.mem_univ j₂)
  change minSlope f θ X ≤ _ at h1a h2a; change _ ≤ maxSlope f θ X at h1b h2b
  rcases lt_or_gt_of_ne hj with hlt | hgt <;> linarith

private lemma objN_ge_fc_of_active_ffp {m : ℕ} [Nonempty (Fin m)] {f c θs a₁s a₂s : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hθsπ₁ : -Real.pi < θs) (hθsπ₂ : θs < Real.pi)
    (hθs₀ : θs ≠ 0) (hz_pos : ∀ i : Fin m, 0 < X i 2)
    (has : (a₁s, a₂s) ∈ wedgeAdmissibleSet f X θs)
    (hdiff : ∃ i j : Fin m, slope f θs (X i) ≠ slope f θs (X j))
    {i : Fin m} (hnot : ¬ isStrictInFrontOfFFP f θs (X i)) : f / c ≤ objN f c θs a₁s a₂s := by
  have hproj : projSlope f θs (X i) = Real.cos θs := by
    have := (isInFrontOfFFP_iff_projSlope_le_cos (hz_pos i)).mp (has.1 i).2.2
    rw [isStrictInFrontOfFFP_iff_projSlope_lt_cos (hz_pos i)] at hnot; linarith
  have hmax_eq : maxProjSlope f θs X = Real.cos θs := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ (isInFrontOfFFP_iff_projSlope_le_cos (hz_pos j)).mp (has.1 j).2.2)
    (by rw [← hproj]; exact Finset.le_sup' (fun j ↦ projSlope f θs (X j)) (Finset.mem_univ i))
  have hmin_lt_max := minSlope_lt_maxSlope_of_exists_ne hdiff
  obtain ⟨hu₁, hu₂, _, hobj, _⟩ := slope_to_proj_bounds (c := c) hθsπ₁ hθsπ₂ hθs₀ hz_pos has.1
  have hmin_lt_max_proj : minProjSlope f θs X < maxProjSlope f θs X := by
    rcases lt_or_gt_of_ne hθs₀ with hneg | hpos
    · have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hneg hθsπ₁
      obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_neg X hsin
      rw [← h1, ← h2]; exact mul_lt_mul_of_neg_right hmin_lt_max hsin
    · have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hθsπ₂
      obtain ⟨h1, h2⟩ := slope_mul_sin_eq_of_sin_pos X hsin
      rw [← h1, ← h2]; exact mul_lt_mul_of_pos_right hmin_lt_max hsin
  have hw := has.2; rw [isPhysicalWedge_def] at hw
  have h_top_eq : (if 0 < θs then a₁s * Real.sin θs else a₂s * Real.sin θs) = Real.cos θs := by
    by_cases hp : 0 < θs
    · simp only [hp, ↓reduceIte] at hu₁ ⊢; linarith [hw.1, hmax_eq]
    · simp only [hp, ↓reduceIte] at hu₁ ⊢; linarith [hw.2.1, hmax_eq]
  rw [hobj, reducedObj_eq_upper_bound_of_eq_cos h_top_eq (by linarith)]

/-- Proposition 1 (general finite point cloud): any global minimizer `(θ*, a₁*, a₂*)` of
`objN` over `θ ∈ (-π, π) \ {0}` and `wedgeAdmissibleSet f X θ` satisfies strict `FFP`
feasibility for every point, `a₁* = maxSlope`, `a₂* = minSlope`, and touches two distinct points. -/
theorem prop1_contact {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hz : ∀ i : Fin m, f < X i 2) {θs a₁s a₂s : ℝ}
    (hθs_mem : θs ∈ Set.Ioo (-Real.pi) Real.pi \ {0})
    (has : (a₁s, a₂s) ∈ wedgeAdmissibleSet f X θs)
    (hmin : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi \ {0},
      ∀ a ∈ wedgeAdmissibleSet f X θ, objN f c θs a₁s a₂s ≤ objN f c θ a.1 a.2)
    (hdiff : ∃ i j : Fin m, slope f θs (X i) ≠ slope f θs (X j)) :
    (∀ i : Fin m, isStrictInFrontOfFFP f θs (X i)) ∧
      a₁s = maxSlope f θs X ∧ a₂s = minSlope f θs X ∧
      ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧
        inner ℝ (X i₁ - hingePt f θs) (normalSFP a₁s) = 0 ∧
        inner ℝ (X i₂ - hingePt f θs) (normalSFP a₂s) = 0 := by
  have hz_pos : ∀ i : Fin m, 0 < X i 2 := fun i ↦ lt_trans hf (hz i)
  obtain ⟨θ₀, hθ₀_Ioo, hθ₀_ffp⟩ := exists_strict_feasible_pos_angle hz
  have hθ₀_mem : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi \ {0} :=
    ⟨⟨lt_trans (neg_lt_zero.mpr Real.pi_pos) hθ₀_Ioo.1, hθ₀_Ioo.2⟩, ne_of_gt hθ₀_Ioo.1⟩
  have hopt_lt : objN f c θs a₁s a₂s < f / c := by
    have hle := hmin θ₀ hθ₀_mem (maxSlope f θ₀ X, minSlope f θ₀ X)
      (maxSlope_minSlope_mem_wedgeAdmissibleSet hθ₀_mem.1.1 hθ₀_mem.1.2 hθ₀_mem.2 hz_pos hθ₀_ffp)
    rw [objN_maxSlope_minSlope_eq_reducedObj hθ₀_mem.1.1 hθ₀_mem.1.2 hθ₀_mem.2] at hle
    linarith [(reducedObj_lt_upper_bound_of_strict hf hc
      (minProjSlope_le_maxProjSlope f θ₀ X) (maxProjSlope_lt_cos_of_strict hz_pos hθ₀_ffp)).2]
  have hstrict_ffp : ∀ i : Fin m, isStrictInFrontOfFFP f θs (X i) := fun i ↦ by
    by_contra hnot
    linarith [objN_ge_fc_of_active_ffp (c := c) hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2 hz_pos has hdiff
      hnot]
  have hmax_mem := maxSlope_minSlope_mem_wedgeAdmissibleSet hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2
    hz_pos hstrict_ffp
  obtain ⟨hle_f, heq_iff⟩ := prop1_fixed_angle hf hc hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2
    hz_pos hstrict_ffp has
  obtain ⟨ha₁, ha₂⟩ := heq_iff.mp
    (le_antisymm (hmin θs hθs_mem (maxSlope f θs X, minSlope f θs X) hmax_mem) hle_f)
  refine ⟨hstrict_ffp, ha₁, ha₂, ?_⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ slope f θs (X j))
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ slope f θs (X j))
  change maxSlope f θs X = slope f θs (X i₁) at hi₁
  change minSlope f θs X = slope f θs (X i₂) at hi₂
  have hne : i₁ ≠ i₂ := by
    intro heq_idx; subst heq_idx; linarith [minSlope_lt_maxSlope_of_exists_ne hdiff, hi₁, hi₂]
  refine ⟨i₁, i₂, hne, ?_, ?_⟩
  · rw [inner_sub_hingePt_normalSFP, ha₁, hi₁, slope_def,
      div_mul_cancel₀ _ (ne_of_gt (hz_pos i₁)), sub_self]
  · rw [inner_sub_hingePt_normalSFP, ha₂, hi₂, slope_def,
      div_mul_cancel₀ _ (ne_of_gt (hz_pos i₂)), sub_self]

/-- Proposition 1 (three-point specialization): for three non-collinear points in `(X₂, X₃)`
with `X i 2 > f`, any global minimizer `(θ*, a₁*, a₂*)` touches two distinct points. -/
theorem prop1_three_points {f c : ℝ} {X : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hf : 0 < f) (hc : 0 < c) (hz : ∀ i : Fin 3, f < X i 2) (hnc : IsNonCollinearYZ X)
    {θs a₁s a₂s : ℝ} (hθs_mem : θs ∈ Set.Ioo (-Real.pi) Real.pi \ {0})
    (has : (a₁s, a₂s) ∈ wedgeAdmissibleSet f X θs)
    (hmin : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi \ {0},
      ∀ a ∈ wedgeAdmissibleSet f X θ, objN f c θs a₁s a₂s ≤ objN f c θ a.1 a.2) :
    (∀ i : Fin 3, isStrictInFrontOfFFP f θs (X i)) ∧
      a₁s = maxSlope f θs X ∧ a₂s = minSlope f θs X ∧
      ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
        inner ℝ (X i₁ - hingePt f θs) (normalSFP a₁s) = 0 ∧
        inner ℝ (X i₂ - hingePt f θs) (normalSFP a₂s) = 0 :=
  prop1_contact hf hc hz hθs_mem has hmin (exists_slope_ne_of_nonCollinearYZ (ne_of_gt hf)
    (sin_ne_zero_of_mem_Ioo_diff hθs_mem.1.1 hθs_mem.1.2 hθs_mem.2)
    (fun i ↦ ne_of_gt (lt_trans hf (hz i))) hnc)

/-- KKT companion lemma (Appendix A.2): if `∇ N(a, θ) + λ₁ ∇ g₁(a, θ) = 0` holds for a
single lower constraint `g₁ = -⟨X - W(θ), n(a₁)⟩`, the second coordinate forces `a₁ = cot θ`. -/
theorem kkt_single_contact_forces_cot {f c θ a₁ a₂ lam : ℝ} (hf : 0 < f) (hc : 0 < c)
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0)
    (hd : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0)
    (hkkt_a₂ :
      2 * tiltSign θ * Real.sin θ * (-Real.cos θ + a₁ * Real.sin θ) /
        (2 * Real.cos θ - (a₁ + a₂) * Real.sin θ) ^ 2 * (f / c) + lam * 0 = 0) :
    a₁ = Real.cos θ / Real.sin θ := by
  have hsin := sin_ne_zero_of_mem_Ioo_diff hθπ₁ hθπ₂ hθ₀
  have hsgn : tiltSign θ ≠ 0 := by
    rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
    · rw [tiltSign_of_neg hneg]; norm_num
    · rw [tiltSign_of_pos hpos]; norm_num
  rw [mul_zero, add_zero, mul_eq_zero] at hkkt_a₂
  have hnum := (div_eq_zero_iff.mp (hkkt_a₂.resolve_right (ne_of_gt (div_pos hf hc)))).resolve_right
    (pow_ne_zero 2 hd)
  exact eq_div_of_mul_eq hsin (by
    linarith [(mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hsgn) hsin)])

end Prop1

/-! ### Section 3.3.3 — Profile function `n(θ)` and continuity at `θ = 0` -/

section ProfileN

/-- Optimal f-number profile `n(θ)` extended to `θ = 0` by
`N₀(z₁, z₂) = (1 / z₂ - 1 / z₁) / (2 / f - 1 / z₁ - 1 / z₂) * (f / c)`. -/
def profileN {m : ℕ} [Nonempty (Fin m)] (f c : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : ℝ :=
  if θ = 0 then
    let z₁ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2)
    let z₂ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2)
    (1 / z₂ - 1 / z₁) / (2 / f - 1 / z₁ - 1 / z₂) * (f / c)
  else reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X)

/-- Definitional unfolding of `profileN`. -/
theorem profileN_def {m : ℕ} [Nonempty (Fin m)] (f c : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    profileN f c X θ = if θ = 0 then
      let z₁ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2)
      let z₂ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2)
      (1 / z₂ - 1 / z₁) / (2 / f - 1 / z₁ - 1 / z₂) * (f / c)
    else reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X) := rfl

/-- Literal `N₀(z₁, z₂)` formula printed with denominator `1 / z₁ + 1 / z₂ - 2 / f`. -/
def paperN0 (f c z₁ z₂ : ℝ) : ℝ := |1 / z₂ - 1 / z₁| / (1 / z₁ + 1 / z₂ - 2 / f) * (f / c)
/-- Definitional unfolding of `paperN0`. -/
theorem paperN0_def (f c z₁ z₂ : ℝ) :
    paperN0 f c z₁ z₂ = |1 / z₂ - 1 / z₁| / (1 / z₁ + 1 / z₂ - 2 / f) * (f / c) := rfl

/-- Formalization note for `N₀(z₁, z₂)`: for `0 < f < z₂ ≤ z₁`, the printed denominator
`1 / z₁ + 1 / z₂ - 2 / f` negates `reducedObj f c 0 (f / z₂) (f / z₁)`. -/
theorem paperN0_eq_neg_reducedObj {f c z₁ z₂ : ℝ} (hf : 0 < f) (hz₂ : f < z₂) (hle : z₂ ≤ z₁) :
    paperN0 f c z₁ z₂ = -reducedObj f c 0 (f / z₂) (f / z₁) := by
  have hz₁_pos : 0 < z₁ := lt_of_lt_of_le (lt_trans hf hz₂) hle
  have hz₂_pos : 0 < z₂ := lt_trans hf hz₂
  have h1 : 1 / z₂ - 1 / z₁ = (f / z₂ - f / z₁) / f := by
    field_simp [ne_of_gt hf, ne_of_gt hz₁_pos, ne_of_gt hz₂_pos]
  have h2 : 1 / z₁ + 1 / z₂ - 2 / f = -(2 - (f / z₂ + f / z₁)) / f := by
    field_simp [ne_of_gt hf, ne_of_gt hz₁_pos, ne_of_gt hz₂_pos]; ring
  rw [paperN0_def, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hz₂_pos hle)),
    reducedObj_def, Real.cos_zero, h1, h2, div_div_eq_mul_div,
    div_mul_cancel₀ _ (ne_of_gt hf), div_neg, neg_mul]; ring

/-- For all `θ : ℝ` (including `θ = 0`), when `0 < f` and `∀ i, 0 < X i 2`, `profileN f c X θ`
equals `reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X)`. -/
theorem profileN_eq_reducedObj {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hz : ∀ i : Fin m, 0 < X i 2) (θ : ℝ) :
    profileN f c X θ = reducedObj f c θ (maxProjSlope f θ X) (minProjSlope f θ X) := by
  by_cases hθ : θ = 0
  · subst hθ; simp only [profileN_def, ↓reduceIte]
    set z₁ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2)
    set z₂ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2)
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ X i 2)
    obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ X i 2)
    have hz₁_pos : 0 < z₁ := by dsimp [z₁]; rw [hi₁]; exact hz i₁
    have hz₂_pos : 0 < z₂ := by dsimp [z₂]; rw [hi₂]; exact hz i₂
    have hmax0 : maxProjSlope f 0 X = f / z₂ := le_antisymm
      (Finset.sup'_le _ _ fun i _ ↦ by
        rw [projSlope_def, Real.sin_zero, mul_zero, zero_add]
        exact div_le_div_of_nonneg_left (le_of_lt hf) hz₂_pos
          (Finset.inf'_le (fun j ↦ X j 2) (Finset.mem_univ i)))
      (by rw [show f / z₂ = projSlope f 0 (X i₂) by
            dsimp [z₂]; rw [hi₂, projSlope_def, Real.sin_zero, mul_zero, zero_add]]
          exact Finset.le_sup' (fun j ↦ projSlope f 0 (X j)) (Finset.mem_univ i₂))
    have hmin0 : minProjSlope f 0 X = f / z₁ := le_antisymm
      (by rw [show f / z₁ = projSlope f 0 (X i₁) by
            dsimp [z₁]; rw [hi₁, projSlope_def, Real.sin_zero, mul_zero, zero_add]]
          exact Finset.inf'_le (fun j ↦ projSlope f 0 (X j)) (Finset.mem_univ i₁))
      (Finset.le_inf' _ _ fun i _ ↦ by
        rw [projSlope_def, Real.sin_zero, mul_zero, zero_add]
        exact div_le_div_of_nonneg_left (le_of_lt hf) (hz i)
          (Finset.le_sup' (fun j ↦ X j 2) (Finset.mem_univ i)))
    rw [hmax0, hmin0, reducedObj_def, Real.cos_zero]
    field_simp [ne_of_gt hf, ne_of_gt hz₁_pos, ne_of_gt hz₂_pos]; ring
  · simp [profileN_def, hθ]

/-- On `(-π, π) \ {0}`, `profileN f c X θ` equals `objN f c θ (maxSlope f θ X) (minSlope f θ X)`
and minimizes `objN` over `wedgeAdmissibleSet f X θ` under strict `FFP` feasibility. -/
theorem profileN_eq_min_objN {m : ℕ} [Nonempty (Fin m)] {f c θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hc : 0 < c)
    (hθπ₁ : -Real.pi < θ) (hθπ₂ : θ < Real.pi) (hθ₀ : θ ≠ 0)
    (hz : ∀ i : Fin m, 0 < X i 2) (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i)) :
    profileN f c X θ = objN f c θ (maxSlope f θ X) (minSlope f θ X) ∧
      ∀ a ∈ wedgeAdmissibleSet f X θ, profileN f c X θ ≤ objN f c θ a.1 a.2 := by
  have heq : profileN f c X θ = objN f c θ (maxSlope f θ X) (minSlope f θ X) := by
    rw [profileN_eq_reducedObj hf hz, objN_maxSlope_minSlope_eq_reducedObj hθπ₁ hθπ₂ hθ₀]
  exact ⟨heq, fun a ha ↦ by rw [heq]; exact (prop1_fixed_angle hf hc hθπ₁ hθπ₂ hθ₀ hz hffp ha).1⟩

private lemma continuous_finset_sup' {ι : Type*} :
    ∀ (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun t ↦ s.sup' hs (fun i ↦ g i t)) := by
  classical
  intro s hs g hg
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s' _ ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg a (Finset.mem_singleton_self a)
    · rw [show (fun t ↦ (insert a s').sup' hs (fun i ↦ g i t)) =
          fun t ↦ max (g a t) (s'.sup' hs' (fun i ↦ g i t)) from
        funext fun t ↦ Finset.sup'_insert hs' _]
      exact (hg a (Finset.mem_insert_self a s')).max
        (ih hs' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_inf' {ι : Type*} :
    ∀ (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun t ↦ s.inf' hs (fun i ↦ g i t)) := by
  classical
  intro s hs g hg
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert a s' _ ih =>
    rcases s'.eq_empty_or_nonempty with rfl | hs'
    · simpa using hg a (Finset.mem_singleton_self a)
    · rw [show (fun t ↦ (insert a s').inf' hs (fun i ↦ g i t)) =
          fun t ↦ min (g a t) (s'.inf' hs' (fun i ↦ g i t)) from
        funext fun t ↦ Finset.inf'_insert hs' _]
      exact (hg a (Finset.mem_insert_self a s')).min
        (ih hs' fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_maxProjSlope {m : ℕ} [Nonempty (Fin m)] (f : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : Continuous (fun θ ↦ maxProjSlope f θ X) :=
  continuous_finset_sup' Finset.univ Finset.univ_nonempty (fun i θ ↦ projSlope f θ (X i))
    fun i _ ↦ by simp only [projSlope_def]; fun_prop

private lemma continuous_minProjSlope {m : ℕ} [Nonempty (Fin m)] (f : ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin 3)) : Continuous (fun θ ↦ minProjSlope f θ X) :=
  continuous_finset_inf' Finset.univ Finset.univ_nonempty (fun i θ ↦ projSlope f θ (X i))
    fun i _ ↦ by simp only [projSlope_def]; fun_prop

/-- Continuity of `profileN f c X` at any `θ` where all points lie strictly in front of `FFP`. -/
theorem continuousAt_profileN_of_strict {m : ℕ} [Nonempty (Fin m)] {f c θ : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hz : ∀ i : Fin m, 0 < X i 2)
    (hffp : ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i)) :
    ContinuousAt (profileN f c X) θ := by
  rw [show profileN f c X = fun t ↦ reducedObj f c t (maxProjSlope f t X) (minProjSlope f t X)
    from funext (profileN_eq_reducedObj hf hz)]
  simp only [reducedObj_def]
  have hmax := maxProjSlope_lt_cos_of_strict hz hffp
  have hmin := minProjSlope_lt_cos_of_strict hz hffp
  have hden : 2 * Real.cos θ - (maxProjSlope f θ X + minProjSlope f θ X) ≠ 0 := by linarith
  have h1 := ((continuous_maxProjSlope f X).sub (continuous_minProjSlope f X)).continuousAt (x := θ)
  have h2 := ((Real.continuous_cos.const_mul 2).sub
    ((continuous_maxProjSlope f X).add (continuous_minProjSlope f X))).continuousAt (x := θ)
  exact (h1.div h2 hden).mul continuousAt_const

/-- Continuity of the extended profile `profileN f c X` at `θ = 0` when `∀ i, f < X i 2`. -/
theorem continuousAt_profileN_zero {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hz : ∀ i : Fin m, f < X i 2) :
    ContinuousAt (profileN f c X) 0 := by
  refine continuousAt_profileN_of_strict hf (fun i ↦ lt_trans hf (hz i)) fun i ↦ ?_
  rw [isStrictInFrontOfFFP_def, inner_euclid3]; simpa using hz i

/-- Continuity of `profileN f c X` on `{ θ | ∀ i, isStrictInFrontOfFFP f θ (X i) }`. -/
theorem continuousOn_profileN {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hf : 0 < f) (hz : ∀ i : Fin m, 0 < X i 2) :
    ContinuousOn (profileN f c X) { θ : ℝ | ∀ i : Fin m, isStrictInFrontOfFFP f θ (X i) } :=
  fun _ hθ ↦ (continuousAt_profileN_of_strict hf hz hθ).continuousWithinAt

/-- `objN f c θ a₁ a₂` coincides with `fNumber2D f c θ a₁ a₂` from `DepthOfField`. -/
theorem objN_eq_fNumber2D (f c θ a₁ a₂ : ℝ) : objN f c θ a₁ a₂ = fNumber2D f c θ a₁ a₂ := by
  rw [objN_def, fNumber2D_def]
  have hsgn : tiltSign θ = Real.sign θ := by
    rcases lt_trichotomy θ 0 with hneg | rfl | hpos
    · rw [tiltSign_of_neg hneg, Real.sign_of_neg hneg]
    · rw [tiltSign_zero, Real.sign_zero]
    · rw [tiltSign_of_pos hpos, Real.sign_of_pos hpos]
  rw [hsgn]
  ring

/-- At `θ = 0` with `∀ i, 0 < X i 2`, `profileN f c X 0` agrees with `fNumberZero` from
`DepthOfField`. -/
theorem profileN_zero_eq_fNumberZero {m : ℕ} [Nonempty (Fin m)] {f c : ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin 3)} (hz : ∀ i : Fin m, 0 < X i 2) :
    profileN f c X 0 =
      fNumberZero f c
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2))
        (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2)) := by
  set z₁ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i 2)
  set z₂ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i 2)
  obtain ⟨i₂, _, hi₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ X i 2)
  have hz₂_eq : z₂ = X i₂ 2 := hi₂
  have hz₂_pos : 0 < z₂ := by rw [hz₂_eq]; exact hz i₂
  have hle : z₂ ≤ z₁ := by
    rw [hz₂_eq]; exact Finset.le_sup' (fun i ↦ X i 2) (Finset.mem_univ i₂)
  rw [profileN_def]
  simp only [↓reduceIte, fNumberZero_def,
    abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hz₂_pos hle))]
  rfl

/-- Witness in `admissibleSet` (without `isPhysicalWedge`) where the signed formula `objN`
becomes negative because `a₁ * sin θ > cos θ` crosses behind `FFP`. -/
theorem printed_objN_neg_in_admissibleSet_witness :
    let f : ℝ := 1 / 20
    let c : ℝ := 3 / 100000
    let θ : ℝ := Real.pi / 4
    let X : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![vec3 0 0 1, vec3 0 0 2, vec3 0 (-(1 / 2)) 4]
    (∀ i : Fin 3, f < X i 2) ∧
      ((3 : ℝ), -(1 / 2 : ℝ)) ∈ admissibleSet f X θ ∧
      objN f c θ 3 (-(1 / 2)) < 0 := by
  intro f c θ X
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by nlinarith
  have hsin : Real.sin θ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos θ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin]; positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hsin_inv : (Real.sin θ)⁻¹ = Real.sqrt 2 := by
    rw [hsin, inv_div]
    field_simp [hsqrt_pos.ne']
    nlinarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [X, f] <;> norm_num
  · have hz_pos : 0 < X i 2 := by fin_cases i <;> simp [X]
    refine ⟨(isLowerSFP_iff_slope_le hz_pos).mpr ?_,
        (isUpperSFP_iff_le_slope hz_pos).mpr ?_, ?_⟩
    · rw [slope_def]
      fin_cases i <;> simp [X, f, div_eq_mul_inv, hsin_inv] <;> nlinarith
    · rw [slope_def]
      fin_cases i <;> simp [X, f, div_eq_mul_inv, hsin_inv] <;> nlinarith
    · rw [isInFrontOfFFP_def, inner_euclid3]
      simp only [normalLens_apply_zero, normalLens_apply_one, normalLens_apply_two, hsin, hcos]
      fin_cases i <;> simp [X, f] <;> nlinarith
  · rw [objN_def, tiltSign_of_pos hθ_pos, hsin, hcos]
    have hnum : 0 < 1 * ((3 - -(1 / 2 : ℝ)) * (Real.sqrt 2 / 2)) := by positivity
    have hden : 2 * (Real.sqrt 2 / 2) - (3 + -(1 / 2 : ℝ)) * (Real.sqrt 2 / 2) < 0 := by
      nlinarith
    have hfrac : 1 * ((3 - -(1 / 2 : ℝ)) * (Real.sqrt 2 / 2)) /
        (2 * (Real.sqrt 2 / 2) - (3 + -(1 / 2 : ℝ)) * (Real.sqrt 2 / 2)) < 0 :=
      div_neg_of_pos_of_neg hnum hden
    have hfc : 0 < f / c := by dsimp [f, c]; norm_num
    exact mul_neg_of_neg_of_pos hfrac hfc

/-- Witness showing that the printed gradient of `N(a, θ)` in `egpaper_for_review.tex` (line 443)
omits the constant factor `f / c`, differing from the true derivatives at physical parameters
`f = 1 / 20`, `c = 3 / 100000`. -/
theorem printed_gradN_missing_fc_witness :
    let f : ℝ := 1 / 20
    let c : ℝ := 3 / 100000
    let θ : ℝ := Real.pi / 4
    let a₁ : ℝ := 1 / 2
    let a₂ : ℝ := 0
    let printed_dN_da₁ := 2 * tiltSign θ * (Real.cos θ / Real.sin θ - a₂) /
      (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2
    let printed_dN_da₂ := 2 * tiltSign θ * (-(Real.cos θ / Real.sin θ) + a₁) /
      (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2
    let printed_dN_dθ := 2 * tiltSign θ * ((a₁ - a₂) / Real.sin θ ^ 2) /
      (2 * (Real.cos θ / Real.sin θ) - (a₁ + a₂)) ^ 2
    deriv (fun x ↦ objN f c θ x a₂) a₁ = (f / c) * printed_dN_da₁ ∧
      deriv (fun x ↦ objN f c θ a₁ x) a₂ = (f / c) * printed_dN_da₂ ∧
      deriv (fun t ↦ objN f c t a₁ a₂) θ = (f / c) * printed_dN_dθ ∧
      deriv (fun t ↦ objN f c t a₁ a₂) θ ≠ printed_dN_dθ := by
  intro f c θ a₁ a₂ printed_dN_da₁ printed_dN_da₂ printed_dN_dθ
  have hsin : Real.sin θ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos θ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin]; positivity
  have hθ_ne : θ ≠ 0 := by dsimp [θ]; positivity
  have hden : 2 * Real.cos θ - (a₁ + a₂) * Real.sin θ ≠ 0 := by
    rw [hsin, hcos]; dsimp [a₁, a₂]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  obtain ⟨hg₁, hg₂, hg₃⟩ := gradient_cot_form (f := f) (c := c) (a₁ := a₁) (a₂ := a₂) hsin_ne
  have hd₁ : deriv (fun x ↦ objN f c θ x a₂) a₁ = (f / c) * printed_dN_da₁ := by
    rw [(hasDerivAt_objN_a₁ hden).deriv, hg₁]; dsimp [printed_dN_da₁]; ring
  have hd₂ : deriv (fun x ↦ objN f c θ a₁ x) a₂ = (f / c) * printed_dN_da₂ := by
    rw [(hasDerivAt_objN_a₂ hden).deriv, hg₂]; dsimp [printed_dN_da₂]; ring
  have hd₃ : deriv (fun t ↦ objN f c t a₁ a₂) θ = (f / c) * printed_dN_dθ := by
    rw [(hasDerivAt_objN_theta hθ_ne hden).deriv, hg₃]; dsimp [printed_dN_dθ]; ring
  refine ⟨hd₁, hd₂, hd₃, ?_⟩
  rw [hd₃]
  have hpr_ne : printed_dN_dθ ≠ 0 := by
    dsimp [printed_dN_dθ]
    have hcot : Real.cos θ / Real.sin θ = 1 := by rw [hsin, hcos, div_self (by positivity)]
    rw [hcot, tiltSign_of_pos (by dsimp [θ]; positivity)]
    dsimp [a₁, a₂]
    rw [hsin]
    norm_num
  intro hEq
  have hfc_eq : f / c = 1 := by
    have hmul : (f / c) * printed_dN_dθ = 1 * printed_dN_dθ := by rw [one_mul]; exact hEq
    exact mul_right_cancel₀ hpr_ne hmul
  dsimp [f, c] at hfc_eq
  norm_num at hfc_eq

/-- Witness showing that the constraint derivative `∂g / ∂θ` in Appendix A.2 (line 851) omits the
focal-length factor `f`: for `g(t) = -⟨P - hingePt f t, normalSFP a₁⟩`, the true derivative at
`θ = π / 4` is `-f * cos θ / sin² θ` rather than `-cos θ / sin² θ`. -/
theorem printed_gradG_missing_f_witness :
    let f : ℝ := 1 / 20
    let a₁ : ℝ := 1 / 2
    let θ : ℝ := Real.pi / 4
    let P : EuclideanSpace ℝ (Fin 3) := vec3 0 (-1) 1
    let g : ℝ → ℝ := fun t ↦ -inner ℝ (P - hingePt f t) (normalSFP a₁)
    HasDerivAt g (-f * Real.cos θ / Real.sin θ ^ 2) θ ∧
      deriv g θ ≠ -Real.cos θ / Real.sin θ ^ 2 := by
  intro f a₁ θ P g
  have hsin : Real.sin θ = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos : Real.cos θ = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin]; positivity
  have hg_eq : g = fun t ↦ a₁ * (-P 2) + P 1 + f / Real.sin t := by
    funext t
    dsimp [g]
    rw [inner_sub_hingePt_normalSFP]
    ring
  have hsin_deriv : HasDerivAt (fun t ↦ f / Real.sin t)
      (-f * Real.cos θ / Real.sin θ ^ 2) θ := by
    have hdiv := (hasDerivAt_const θ f).div (Real.hasDerivAt_sin θ) hsin_ne
    refine hdiv.congr_deriv ?_
    ring
  have hg_deriv : HasDerivAt g (-f * Real.cos θ / Real.sin θ ^ 2) θ := by
    rw [hg_eq]
    have h0 := (hasDerivAt_const θ (a₁ * (-P 2) + P 1)).add hsin_deriv
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  refine ⟨hg_deriv, ?_⟩
  rw [hg_deriv.deriv]
  intro hEq
  have hsin2_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
  have hcos_ne : Real.cos θ ≠ 0 := by rw [hcos]; positivity
  have h1 := congrArg (· * Real.sin θ ^ 2) hEq
  field_simp [hsin2_ne, hcos_ne] at h1
  dsimp [f] at h1
  norm_num at h1

end ProfileN

end Papers.arxiv_1102_0048.ViewCamera.TiltOpt2D

end
