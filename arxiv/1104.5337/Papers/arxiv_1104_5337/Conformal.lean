module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Curvature

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal Transformations of Complex Connections (`arXiv:1104.5337v1` §4)

Formalizes Section 4 (`main.tex:630-727`) of Marta Teofilova, *"Complex connections on conformal
Kähler manifolds with Norden metric"* (`arXiv:1104.5337v1`):

- Conformal transformation formulas `(4.1)` and `(4.2)` for the Levi-Civita connection, Lee
  `1`-form `θ`, and Lee vector field `Ω` under `ḡ = e^{2u} g`.
- Lemma 4.1 (eq. `(4.3)`): conformal transformation of the Riemann `(0, 4)`-curvature tensor
  `R̄ = e^{2u} (R - ψ₁(g, V) - σ(Θ) π₁(g))`.
- Formula `(4.4)` (`canonConnection0_conformal_apply`, `canonConnection0_conformal_eq_addOneForm`)
  showing that on differentiable vector fields the canonical connection `∇̄⁰` differs from `∇⁰` by
  `conformalShiftOneForm u hu` (`(v, w) ↦ du(w) • v`), without requiring `𝒲₁`.
- Curvature invariance under adding `conformalShiftOneForm`
  (`curvatureTensor_addOneForm_conformalShift`, valid for any smooth connection) and Theorem 4.1
  (eq. `(4.5)`, `canonCurvTensor4_conformal_eq`: `R̄⁰ = e^{2u} R⁰`, generalized here to any smooth
  almost complex Norden manifold without requiring `𝒲₁`, `dθ* = 0`, or `1 ≤ S.halfDim`).
- Conformal Kähler specialization (`θ̄ = 0`, `main.tex:693-699`), Theorem 4.2 (eq. `(4.6)`,
  `main.tex:703-712`) on conformal invariance of the Bochner tensor
  (`bochnerTensor_complexCurvTensor4_conformal_eq` for `2n ≥ 6`, `λ₇ = -λ₅`, `λ₈ = -λ₆`), and
  Corollary 4.1 (`main.tex:720-726`) on conformal invariance `R̄' = e^{2u} R'` when
  `λ₅ = λ₆ = λ₇ = λ₈ = 0`, both proved for every pluriharmonic function `u`.

## Main declarations

- `Papers.arxiv_1104_5337.conformalLeviCivita_eq_apply`, `conformal_leeFormTheta_eq`,
  `conformal_leeVector_eq`, `conformal_curvTensor4_eq`.
- `Papers.arxiv_1104_5337.conformalShiftOneForm`, `conformalShiftOneForm_def`,
  `conformalShiftOneForm_apply`, `contMDiffOn_conformalShiftOneForm_apply`,
  `contMDiff_conformalShiftOneForm_apply`, `mdifferentiableAt_conformalShiftOneForm_apply`,
  `contMDiff_conformalShiftOneForm`, `contMDiffCovariantDerivative_addOneForm_conformalShift`,
  `canonConnection0_conformal_apply`, `canonConnection0_conformal_eq_addOneForm`.
- `Papers.arxiv_1104_5337.curvatureTensor_addOneForm_conformalShift`,
  `canonCurvTensor4_conformal_eq`.
- `Papers.arxiv_1104_5337.conformal_mvfderiv_eq_of_leeFormTheta_eq_zero`,
  `complexConnection_conformal_eq_leviCivita_of_leeFormTheta_eq_zero`,
  `complexCurvTensor4_conformal_eq_curvTensor4_of_leeFormTheta_eq_zero`,
  `complexCurvTensor4_conformal_eq_canon_of_leeFormTheta_eq_zero`,
  `bochnerTensor_complexCurvTensor4_conformal_eq`, `complexCurvTensor4_conformal_eq_of_zero`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

section ConformalSection4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Conformal Transformation of `∇`, `θ`, `Ω`, and `R` -/

/-- Conformal transformation law of the Levi-Civita connection under `ḡ = e^{2u} g`, with
`σ = mvfderiv I u` and `Θ = duVector S.metric u`:
`∇̄_v Y = ∇_v Y + σ(v) Y + σ(Y) v - g(v, Y) Θ`. -/
theorem conformalLeviCivita_eq_apply (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (conformalNordenStructure S u hu).cov Y x v =
      S.cov Y x v + mvfderiv I u x v • Y x + mvfderiv I u x (Y x) • v -
        S.metric x v (Y x) • duVector S.metric u x := by
  rw [AlmostComplexNordenStructure.cov_def, AlmostComplexNordenStructure.cov_def,
    conformalNordenStructure_metric]
  exact conformalLeviCivita_eq S.metric u hu hY v

/-- Conformal transformation of the Lee `1`-form `θ` under `ḡ = e^{2u} g`:
`θ̄ = θ + 2n (du ∘ J)`. -/
theorem conformal_leeFormTheta_eq (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) (z : TangentSpace I x) :
    (conformalNordenStructure S u hu).leeFormTheta x z =
      S.leeFormTheta x z + (2 * (S.halfDim : ℝ)) * mvfderiv I u x (S.J x z) :=
  conformalNordenStructure_leeFormTheta S u hu x z

/-- Conformal transformation of the Lee vector field `Ω` under `ḡ = e^{2u} g`:
`Ω̄ = e^{-2u} (Ω + 2n J Θ)`. -/
theorem conformal_leeVector_eq (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (conformalNordenStructure S u hu).leeVector x =
      Real.exp (-2 * u x) •
        (S.leeVector x + (2 * (S.halfDim : ℝ)) • S.J x (duVector S.metric u x)) :=
  conformalNordenStructure_leeVector S u hu x

/-- Conformal transformation of the Riemann `(0, 4)`-curvature tensor under `ḡ = e^{2u} g` for any
smooth function `u`: `R̄ = e^{2u} (R - ψ₁(g, V) - σ(Θ) π₁(g))` where
`V(x, y) = (∇_x (du)) y - du(x) du(y)`. -/
theorem conformal_curvTensor4_eq [T2Space M] (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) :
    (conformalNordenStructure S u hu).curvTensor4 p =
      Real.exp (2 * u p) •
        (S.curvTensor4 p -
          psi1 (S.metric p).toBilinForm (conformalCurvatureV S.metric u hu p) -
          mvfderiv I u p (duVector S.metric u p) • pi1 (S.metric p).toBilinForm) := by
  ext x y z w
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  exact conformalNordenStructure_curvTensor4 S u hu p x y z w

/-! ### 2. Conformal Shift `1`-Form and Transformation of `∇⁰` -/

/-- The `End(TM)`-valued `1`-form `(v, w) ↦ du(w) • v` governing the conformal transformation
`∇̄⁰_w v = ∇⁰_w v + du(w) v` of the canonical semi-symmetric metric connection. -/
def conformalShiftOneForm (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v
    map_add' := fun v₁ v₂ ↦ by
      ext w
      change (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight (v₁ + v₂) w =
        (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v₁ w +
          (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v₂ w
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smulRight_apply, smul_add]
    map_smul' := fun r v ↦ by
      ext w
      change (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight (r • v) w =
        r • (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v w
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, smul_comm]
  }

theorem conformalShiftOneForm_def (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    conformalShiftOneForm u hu x =
      LinearMap.toContinuousLinearMap {
        toFun := fun v ↦ (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v
        map_add' := fun v₁ v₂ ↦ by
          ext w
          change (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight (v₁ + v₂) w =
            (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v₁ w +
              (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v₂ w
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.smulRight_apply, smul_add]
        map_smul' := fun r v ↦ by
          ext w
          change (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight (r • v) w =
            r • (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v w
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, smul_comm]
      } := by rfl

@[simp, grind =] theorem conformalShiftOneForm_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (x : M) (v w : TangentSpace I x) :
    conformalShiftOneForm u hu x v w = mvfderiv I u x w • v := by
  change (SmoothForm.degreeOneEquiv (duForm u hu) x).smulRight v w = _
  rw [ContinuousLinearMap.smulRight_apply, degreeOneEquiv_duForm]

/-- Smoothness on any set `s` of `x ↦ conformalShiftOneForm u hu x (X x) (Y x)` for smooth
sections `X, Y`. -/
theorem contMDiffOn_conformalShiftOneForm_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {s : Set M} {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff[s] ∞ (T% X)) (hY : CMDiff[s] ∞ (T% Y)) :
    CMDiff[s] ∞ (T% fun x ↦ conformalShiftOneForm u hu x (X x) (Y x)) := by
  have hdu : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (duForm u hu) x))
      s :=
    (SmoothForm.degreeOneEquiv (duForm u hu)).contMDiff.contMDiffOn
  have hduY : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I u x (Y x)) s := fun x hx ↦ by
    simpa [degreeOneEquiv_duForm] using
      (contMDiffWithinAt_totalSpace_iff.mp ((hdu.clm_bundle_apply hY) x hx)).2
  exact (hduY.smul_section hX).congr fun x _ ↦
    congrArg (TotalSpace.mk' E x) (conformalShiftOneForm_apply u hu x (X x) (Y x))

/-- Global smoothness of `x ↦ conformalShiftOneForm u hu x (X x) (Y x)` for smooth sections
`X, Y`. -/
theorem contMDiff_conformalShiftOneForm_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun x ↦ conformalShiftOneForm u hu x (X x) (Y x)) :=
  contMDiffOn_univ.mp
    (contMDiffOn_conformalShiftOneForm_apply u hu hX.contMDiffOn hY.contMDiffOn)

/-- Pointwise differentiability of `x ↦ conformalShiftOneForm u hu x (X x) (Y x)` when `X` and `Y`
are differentiable at `x`. -/
theorem mdifferentiableAt_conformalShiftOneForm_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% fun y ↦ conformalShiftOneForm u hu y (X y) (Y y)) x := by
  have hdu : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (duForm u hu) y))
      x :=
    ((SmoothForm.degreeOneEquiv (duForm u hu)).contMDiff x).mdifferentiableAt (by simp)
  have hduY : MDiffAt (fun y ↦ mvfderiv I u y (Y y)) x := by
    have hclm := hdu.clm_bundle_apply hY
    rw [mdifferentiableAt_totalSpace] at hclm
    simpa [degreeOneEquiv_duForm] using hclm.2
  have heq : (fun y ↦ TotalSpace.mk' E y (conformalShiftOneForm u hu y (X y) (Y y))) =
      fun y ↦ TotalSpace.mk' E y (mvfderiv I u y (Y y) • X y) :=
    funext fun y ↦ congrArg (TotalSpace.mk' E y) (conformalShiftOneForm_apply u hu y (X y) (Y y))
  rw [heq]
  exact hduY.smul_section hX

/-- Smoothness of `conformalShiftOneForm u hu` as a section of `Hom(TM, End(TM))`. -/
theorem contMDiff_conformalShiftOneForm (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (conformalShiftOneForm u hu x)) := by
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt (E →L[ℝ] E)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x₀
  let b := Module.finBasis ℝ E
  let s := e.baseSet ∩ e'.baseSet
  have hs : IsOpen s := e.open_baseSet.inter e'.open_baseSet
  have hx₀ : x₀ ∈ s := ⟨mem_baseSet_trivializationAt E (TangentSpace I) x₀,
    mem_baseSet_trivializationAt (E →L[ℝ] E) _ x₀⟩
  have hL (j : Fin (Module.finrank ℝ E)) :
      CMDiff[e.baseSet] ∞ (T% (e.localFrame b j)) := e.contMDiffOn_localFrame_baseSet ∞ b j
  have hfirst (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
          y (conformalShiftOneForm u hu y (e.localFrame b i y))) e.baseSet :=
    contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) b contMDiffOn_id
      (fun y hy ↦ ⟨hy, hy⟩) (A := fun y ↦ conformalShiftOneForm u hu y (e.localFrame b i y))
      fun j ↦ contMDiffOn_conformalShiftOneForm_apply u hu (hL i) (hL j)
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (conformalShiftOneForm u hu y)) s :=
    contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e') b contMDiffOn_id
      (fun y hy ↦ hy) (A := conformalShiftOneForm u hu) fun i ↦
        (hfirst i).mono inter_subset_left
  exact (hhom.contMDiffAt (hs.mem_nhds hx₀)).contMDiffWithinAt

/-- Smoothness (`C^∞`) of `cov.addOneForm (conformalShiftOneForm u hu)` for any smooth connection
`cov`. -/
theorem contMDiffCovariantDerivative_addOneForm_conformalShift
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞]
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (cov.addOneForm (conformalShiftOneForm u hu)).ContMDiffCovariantDerivative ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hcov : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (cov σ x)) Set.univ :=
    (inferInstance : cov.ContMDiffCovariantDerivative ∞).contMDiff.contMDiff hσ
  have hshift : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        x (conformalShiftOneForm u hu x (σ x))) Set.univ :=
    (contMDiff_conformalShiftOneForm u hu).contMDiffOn.clm_bundle_apply
      (hσ.of_le (by simp))
  exact (hcov.add_section hshift).congr fun x _ ↦
    congrArg (TotalSpace.mk' (E →L[ℝ] E) x) (by
      rw [CovariantDerivative.addOneForm_apply]
      rfl)

scoped instance instContMDiffCovariantDerivativeAddOneFormConformalShift
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞]
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (cov.addOneForm (conformalShiftOneForm u hu)).ContMDiffCovariantDerivative ∞ :=
  contMDiffCovariantDerivative_addOneForm_conformalShift cov u hu

/-- Pointwise conformal transformation of the canonical semi-symmetric metric connection `∇⁰` under
`ḡ = e^{2u} g` on differentiable vector fields:
`∇̄⁰_v Y = ∇⁰_v Y + du(v) • Y`. -/
theorem canonConnection0_conformal_apply (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    canonConnection0 (conformalNordenStructure S u hu) Y x v =
      canonConnection0 S Y x v + mvfderiv I u x v • Y x := by
  by_cases hn : S.halfDim = 0
  · have : Nonempty M := ⟨x⟩
    have hmul := S.two_mul_halfDim
    have hfr : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp hfr
    exact Subsingleton.elim (α := E) _ _
  · have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast hn
    have hexp : Real.exp (2 * u x) * Real.exp (-2 * u x) = 1 := by
      rw [show (-2 * u x) = -(2 * u x) by ring, Real.exp_neg,
        mul_inv_cancel₀ (Real.exp_pos _).ne']
    rw [canonConnection0_apply, canonConnection0_apply, conformalNordenStructure_halfDim,
      conformalNordenStructure_J, conformalLeviCivita_eq_apply S u hu hY v,
      conformal_leeFormTheta_eq, conformal_leeVector_eq, conformalNordenStructure_metric,
      conformalMetric_apply, S.J_apply_J, map_neg, map_smul, map_add, map_smul, S.J_apply_J]
    simp only [smul_neg, smul_add, smul_sub, smul_smul]
    have hc1 :
        (1 / (2 * (S.halfDim : ℝ))) *
            (S.leeFormTheta x (S.J x (Y x)) + 2 * (S.halfDim : ℝ) * -mvfderiv I u x (Y x)) =
          (1 / (2 * (S.halfDim : ℝ))) * S.leeFormTheta x (S.J x (Y x)) -
            mvfderiv I u x (Y x) := by
      field_simp [hn0]
      ring
    have hc2 :
        (1 / (2 * (S.halfDim : ℝ))) *
            (Real.exp (2 * u x) * S.metric x v (Y x) * Real.exp (-2 * u x)) =
          (1 / (2 * (S.halfDim : ℝ))) * S.metric x v (Y x) := by
      calc (1 / (2 * (S.halfDim : ℝ))) *
              (Real.exp (2 * u x) * S.metric x v (Y x) * Real.exp (-2 * u x))
          = (1 / (2 * (S.halfDim : ℝ))) *
              ((Real.exp (2 * u x) * Real.exp (-2 * u x)) * S.metric x v (Y x)) := by ring
        _ = (1 / (2 * (S.halfDim : ℝ))) * S.metric x v (Y x) := by rw [hexp, one_mul]
    have hc3 :
        (1 / (2 * (S.halfDim : ℝ))) *
            (Real.exp (2 * u x) * S.metric x v (Y x) *
              (Real.exp (-2 * u x) * (2 * (S.halfDim : ℝ)))) =
          S.metric x v (Y x) := by
      have hc1' : (1 / (2 * (S.halfDim : ℝ))) * (2 * (S.halfDim : ℝ)) = 1 := by
        field_simp [hn0]
      calc (1 / (2 * (S.halfDim : ℝ))) *
              (Real.exp (2 * u x) * S.metric x v (Y x) *
                (Real.exp (-2 * u x) * (2 * (S.halfDim : ℝ))))
          = ((1 / (2 * (S.halfDim : ℝ))) * (2 * (S.halfDim : ℝ))) *
              ((Real.exp (2 * u x) * Real.exp (-2 * u x)) * S.metric x v (Y x)) := by ring
        _ = S.metric x v (Y x) := by rw [hc1', hexp, one_mul, one_mul]
    rw [hc1, hc2, hc3, sub_smul]
    abel

/-- On differentiable vector fields, the conformally transformed canonical connection `∇̄⁰` equals
`∇⁰ + conformalShiftOneForm u hu`. -/
theorem canonConnection0_conformal_eq_addOneForm (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    canonConnection0 (conformalNordenStructure S u hu) Y x =
      (canonConnection0 S).addOneForm (conformalShiftOneForm u hu) Y x := by
  ext v
  rw [CovariantDerivative.addOneForm_apply, add_apply, conformalShiftOneForm_apply]
  exact canonConnection0_conformal_apply S u hu hY v

/-! ### 3. Curvature Invariance under `conformalShiftOneForm` and `R̄⁰ = e^{2u} R⁰` -/

section Curvature
variable [T2Space M]
open scoped Papers.arxiv_1104_5337

/-- Adding `conformalShiftOneForm u hu` to any smooth connection `cov` (even with nonzero torsion)
preserves its `(1, 3)`-curvature tensor because `du` is closed (`d(du) = 0`). -/
theorem curvatureTensor_addOneForm_conformalShift
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞]
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    (cov.addOneForm (conformalShiftOneForm u hu)).curvatureTensor = cov.curvatureTensor := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  ext x a b w
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hX_md : MDiffAt (T% X) x := (hX.mdifferentiable (by simp)) x
  have hY_md : MDiffAt (T% Y) x := (hY.mdifferentiable (by simp)) x
  have hZ_md : MDiffAt (T% Z) x := (hZ.mdifferentiable (by simp)) x
  have hXZ_md : MDiffAt (T% (fun y ↦ cov Z y (X y))) x :=
    ((cov.contMDiff_apply hX hZ).mdifferentiable (by simp)) x
  have hYZ_md : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x :=
    ((cov.contMDiff_apply hY hZ).mdifferentiable (by simp)) x
  have hAX_md : MDiffAt (T% (fun y ↦ conformalShiftOneForm u hu y (Z y) (X y))) x :=
    mdifferentiableAt_conformalShiftOneForm_apply u hu hZ_md hX_md
  have hAY_md : MDiffAt (T% (fun y ↦ conformalShiftOneForm u hu y (Z y) (Y y))) x :=
    mdifferentiableAt_conformalShiftOneForm_apply u hu hZ_md hY_md
  have hdu (W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (fun y ↦ mvfderiv I u y (W y)) x := by
    have h1 : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (SmoothForm.degreeOneEquiv (duForm u hu) y)) x :=
      ((SmoothForm.degreeOneEquiv (duForm u hu)).contMDiff x).mdifferentiableAt (by simp)
    have hclm := h1.clm_bundle_apply ((hW.mdifferentiable (by simp)) x)
    rw [mdifferentiableAt_totalSpace] at hclm
    simpa [degreeOneEquiv_duForm] using hclm.2
  have hleib (W : Π y : M, TangentSpace I y) (hW : CMDiff ∞ (T% W)) (v : TangentSpace I x) :
      cov (fun y ↦ conformalShiftOneForm u hu y (Z y) (W y)) x v =
        mvfderiv I u x (W x) • cov Z x v +
          mvfderiv I (fun y ↦ mvfderiv I u y (W y)) x v • Z x := by
    have heq : (fun y ↦ conformalShiftOneForm u hu y (Z y) (W y)) =
        (fun y ↦ mvfderiv I u y (W y)) • Z := by
      ext y
      exact conformalShiftOneForm_apply u hu y (Z y) (W y)
    rw [heq, cov.isCovariantDerivativeOnUniv.leibniz hZ_md (hdu W hW) (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hd0 : mextDeriv (duForm u hu).1 x ![X x, Y x] = 0 := by
    rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero (duForm u hu)).mp
      (isClosed_duForm u hu) x]
    simp
  have hd1 := SmoothForm.mextDeriv_apply_one (φ := duForm u hu) hX_md hY_md
  simp only [duForm_apply, Matrix.cons_val_fin_one] at hd1
  have hclosed :
      mvfderiv I (fun y ↦ mvfderiv I u y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ mvfderiv I u y (X y)) x (Y x) -
        mvfderiv I u x (mlieBracket I X Y x) = 0 := by
    linarith [hd0, hd1]
  rw [CovariantDerivative.curvatureTensor_apply _ x hX hY hZ,
    CovariantDerivative.curvatureTensor_apply cov x hX hY hZ,
    CovariantDerivative.curvatureOperator_addOneForm cov (conformalShiftOneForm u hu)
      hXZ_md hYZ_md hAX_md hAY_md,
    hleib Y hY (X x), hleib X hX (Y x)]
  simp only [conformalShiftOneForm_apply, smul_smul]
  rw [mul_comm (mvfderiv I u x (X x)) (mvfderiv I u x (Y x))]
  calc cov.curvatureOperator X Y Z x +
          (mvfderiv I u x (Y x) • cov Z x (X x) +
              mvfderiv I (fun y ↦ mvfderiv I u y (Y y)) x (X x) • Z x -
            (mvfderiv I u x (X x) • cov Z x (Y x) +
              mvfderiv I (fun y ↦ mvfderiv I u y (X y)) x (Y x) • Z x) -
            mvfderiv I u x (mlieBracket I X Y x) • Z x) +
          (mvfderiv I u x (X x) • cov Z x (Y x) - mvfderiv I u x (Y x) • cov Z x (X x)) +
          ((mvfderiv I u x (Y x) * mvfderiv I u x (X x)) • Z x -
            (mvfderiv I u x (Y x) * mvfderiv I u x (X x)) • Z x)
      = cov.curvatureOperator X Y Z x +
          (mvfderiv I (fun y ↦ mvfderiv I u y (Y y)) x (X x) -
            mvfderiv I (fun y ↦ mvfderiv I u y (X y)) x (Y x) -
            mvfderiv I u x (mlieBracket I X Y x)) • Z x := by module
    _ = cov.curvatureOperator X Y Z x := by rw [hclosed, zero_smul, add_zero]

/-- Conformal invariance of the lowered `(0, 4)`-curvature tensor `R⁰` of `∇⁰` under
`ḡ = e^{2u} g`: `R̄⁰ = e^{2u} R⁰`. -/
theorem canonCurvTensor4_conformal_eq (S : AlmostComplexNordenStructure I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (p : M) :
    canonCurvTensor4 (conformalNordenStructure S u hu) p =
      Real.exp (2 * u p) • canonCurvTensor4 S p := by
  have hcurv :
      (canonConnection0 (conformalNordenStructure S u hu)).curvatureTensor p =
        (canonConnection0 S).curvatureTensor p := by
    calc (canonConnection0 (conformalNordenStructure S u hu)).curvatureTensor p
        = ((canonConnection0 S).addOneForm (conformalShiftOneForm u hu)).curvatureTensor p :=
          CovariantDerivative.curvatureTensor_congr _
            (fun σ hσ y ↦ canonConnection0_conformal_eq_addOneForm S u hu
              ((hσ.mdifferentiable (by simp)) y))
            p
      _ = (canonConnection0 S).curvatureTensor p := by
          rw [curvatureTensor_addOneForm_conformalShift (canonConnection0 S) u hu]
  ext x y z w
  simp only [canonCurvTensor4_apply, conformalNordenStructure_metric, conformalMetric_apply,
    LinearMap.smul_apply, smul_eq_mul, hcurv]

/-! ### 4. Conformal Kähler Specialization, Bochner Invariance, and Corollary -/

omit [T2Space M] in
/-- When the conformally transformed Lee `1`-form `θ̄` vanishes at `x` on a manifold of dimension
`2n ≥ 2`, the differential of the conformal factor satisfies `du = (1 / (2n)) (θ ∘ J)` at `x`. -/
theorem conformal_mvfderiv_eq_of_leeFormTheta_eq_zero (S : AlmostComplexNordenStructure I M)
    (hn : 1 ≤ S.halfDim) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) {x : M}
    (hθ : (conformalNordenStructure S u hu).leeFormTheta x = 0) (z : TangentSpace I x) :
    mvfderiv I u x z = (1 / (2 * (S.halfDim : ℝ))) * S.leeFormTheta x (S.J x z) := by
  have hn0 : (S.halfDim : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have h := conformal_leeFormTheta_eq S u hu x (S.J x z)
  rw [hθ, LinearMap.zero_apply, S.J_apply_J, map_neg] at h
  field_simp [hn0]
  linarith

omit [T2Space M] in
/-- When the conformally transformed Lee `1`-form `θ̄` vanishes identically, every connection `∇̄'`
in the eight-parameter family coincides with the Levi-Civita connection `∇̄` of `ḡ`. -/
theorem complexConnection_conformal_eq_leviCivita_of_leeFormTheta_eq_zero
    (S : AlmostComplexNordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hθ : (conformalNordenStructure S u hu).leeFormTheta = 0) (c : ComplexCoeff) :
    complexConnection (conformalNordenStructure S u hu) c =
      (conformalNordenStructure S u hu).metric.leviCivitaConnection := by
  let S' := conformalNordenStructure S u hu
  have hθx (x : M) : S'.leeFormTheta x = 0 := congrFun hθ x
  have hΩx (x : M) : S'.leeVector x = 0 :=
    (S'.metric.nondegenerate x).1 _ fun z ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, S'.metric_leeVector_apply, hθx x,
        LinearMap.zero_apply]
  ext Y x
  rw [complexConnection_apply, deformationTensor_apply, hθx x, hΩx x, S'.cov_def]
  dsimp only [S']
  simp only [conformalNordenStructure_metric, LinearMap.zero_apply, map_zero, zero_smul,
    smul_zero, sub_zero, add_zero]

/-- When the conformally transformed Lee `1`-form `θ̄` vanishes identically, the lowered
`(0, 4)`-curvature tensor `R̄'` of `∇̄'` coincides with the Riemann curvature tensor `R̄` of
`ḡ`. -/
theorem complexCurvTensor4_conformal_eq_curvTensor4_of_leeFormTheta_eq_zero
    (S : AlmostComplexNordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hθ : (conformalNordenStructure S u hu).leeFormTheta = 0) (c : ComplexCoeff) :
    complexCurvTensor4 (conformalNordenStructure S u hu) c =
      (conformalNordenStructure S u hu).curvTensor4 := by
  let S' := conformalNordenStructure S u hu
  have hcov := complexConnection_conformal_eq_leviCivita_of_leeFormTheta_eq_zero S u hu hθ c
  ext p x y z w
  rw [complexCurvTensor4_apply, AlmostComplexNordenStructure.curvTensor4_apply]
  have hcurv : (complexConnection S' c).curvatureTensor p = S'.cov.curvatureTensor p :=
    CovariantDerivative.curvatureTensor_congr _
      (fun σ _ q ↦ by rw [congrArg (fun D ↦ D σ q) hcov, S'.cov_def]) p
  rw [hcurv]

/-- When the conformally transformed Lee `1`-form `θ̄` vanishes identically, `R̄' = R̄⁰` for all
parameters `c`. -/
theorem complexCurvTensor4_conformal_eq_canon_of_leeFormTheta_eq_zero
    (S : AlmostComplexNordenStructure I M) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hθ : (conformalNordenStructure S u hu).leeFormTheta = 0) (c : ComplexCoeff) :
    complexCurvTensor4 (conformalNordenStructure S u hu) c =
      canonCurvTensor4 (conformalNordenStructure S u hu) := by
  ext p x y z w
  rw [canonCurvTensor4_def,
    complexCurvTensor4_conformal_eq_curvTensor4_of_leeFormTheta_eq_zero S u hu hθ c,
    complexCurvTensor4_conformal_eq_curvTensor4_of_leeFormTheta_eq_zero S u hu hθ canon0Coeff]

/-- On a conformal Kähler Norden manifold of dimension `2n ≥ 6`, the Bochner curvature tensor of
`∇'` with `λ₇ = -λ₅` and `λ₈ = -λ₆` is conformally invariant under `ḡ = e^{2u} g` for any
pluriharmonic function `u`: `B(R̄') = e^{2u} B(R')`. -/
theorem bochnerTensor_complexCurvTensor4_conformal_eq
    (S : AlmostComplexNordenStructure I M) (hCK : S.IsConformalKahlerNorden)
    (hn : 3 ≤ S.halfDim) {u : M → ℝ} (hph : IsPluriharmonicFunction S.toAlmostComplex u)
    {c : ComplexCoeff} (h75 : c.lam7 = -c.lam5) (h86 : c.lam8 = -c.lam6) (p : M) :
    bochnerTensor (S.toAlmostComplex.almostComplexStructureAt p)
        ((conformalNordenStructure S u hph.contMDiff).metric p).toBilinForm
        ((conformalNordenStructure S u hph.contMDiff).metric.nondegenerate p)
        (complexCurvTensor4 (conformalNordenStructure S u hph.contMDiff) c p) =
      Real.exp (2 * u p) •
        bochnerTensor (S.toAlmostComplex.almostComplexStructureAt p)
          (S.metric p).toBilinForm (S.metric.nondegenerate p)
          (complexCurvTensor4 S c p) := by
  let S' := conformalNordenStructure S u hph.contMDiff
  have hCK' : S'.IsConformalKahlerNorden :=
    hCK.conformal_of_isPluriharmonic hph.contMDiff hph
  have hn' : 3 ≤ S'.halfDim := by
    rw [conformalNordenStructure_halfDim]
    exact hn
  have hB' := bochnerTensor_complexCurvTensor4_eq S' hCK' hn' h75 h86 p
  have hB := bochnerTensor_complexCurvTensor4_eq S hCK hn h75 h86 p
  have hJ' : S'.toAlmostComplex.almostComplexStructureAt p =
      S.toAlmostComplex.almostComplexStructureAt p := by
    rw [conformalNordenStructure_toAlmostComplex]
  have hm' : (S'.metric p).toBilinForm = Real.exp (2 * u p) • (S.metric p).toBilinForm := by
    rw [conformalNordenStructure_metric, conformalMetric_toBilinForm]
  have hsmul : ∀ (g' : LinearMap.BilinForm ℝ (TangentSpace I p)) (hg' : g'.Nondegenerate),
      g' = Real.exp (2 * u p) • (S.metric p).toBilinForm →
      bochnerTensor (S.toAlmostComplex.almostComplexStructureAt p) g' hg'
          (Real.exp (2 * u p) • canonCurvTensor4 S p) =
        Real.exp (2 * u p) •
          bochnerTensor (S.toAlmostComplex.almostComplexStructureAt p)
            (S.metric p).toBilinForm (S.metric.nondegenerate p) (canonCurvTensor4 S p) := by
    rintro _ hnd' rfl
    exact bochnerTensor_smul_metric _ _ (S.metric.nondegenerate p) _ (Real.exp_pos _).ne' hnd'
  rw [← hJ', hB', hJ', canonCurvTensor4_conformal_eq S u hph.contMDiff p,
    hsmul (S'.metric p).toBilinForm (S'.metric.nondegenerate p) hm', hB]

/-- On a conformal Kähler Norden manifold of dimension `2n ≥ 2`, if `λ₅ = λ₆ = λ₇ = λ₈ = 0`, then
the `(0, 4)`-curvature tensor `R'` of `∇'` is conformally invariant under `ḡ = e^{2u} g` for any
pluriharmonic function `u`: `R̄' = e^{2u} R'`. -/
theorem complexCurvTensor4_conformal_eq_of_zero
    (S : AlmostComplexNordenStructure I M) (hCK : S.IsConformalKahlerNorden)
    (hn : 1 ≤ S.halfDim) {u : M → ℝ} (hph : IsPluriharmonicFunction S.toAlmostComplex u)
    {c : ComplexCoeff} (h5 : c.lam5 = 0) (h6 : c.lam6 = 0) (h7 : c.lam7 = 0)
    (h8 : c.lam8 = 0) (p : M) :
    complexCurvTensor4 (conformalNordenStructure S u hph.contMDiff) c p =
      Real.exp (2 * u p) • complexCurvTensor4 S c p := by
  let S' := conformalNordenStructure S u hph.contMDiff
  have hCK' : S'.IsConformalKahlerNorden :=
    hCK.conformal_of_isPluriharmonic hph.contMDiff hph
  have hn' : 1 ≤ S'.halfDim := by
    rw [conformalNordenStructure_halfDim]
    exact hn
  rw [congrFun (complexCurvTensor4_eq_canon_of_zero S' hCK' hn' h5 h6 h7 h8) p,
    congrFun (complexCurvTensor4_eq_canon_of_zero S hCK hn h5 h6 h7 h8) p,
    canonCurvTensor4_conformal_eq S u hph.contMDiff p]

end Curvature
end ConformalSection4
end Papers.arxiv_1104_5337
