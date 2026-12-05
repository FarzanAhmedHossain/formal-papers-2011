module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Parks, J. E. Gray, "Variance Control
   in Weak Value Measurement Pointers", arXiv:1104.3639 (v1), https://arxiv.org/abs/1104.3639,
   DOI: https://doi.org/10.1103/PhysRevA.84.012116. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_3639.WeakValues
public import Papers.arxiv_1104_3639.PointerVariance
public import Papers.arxiv_1104_3639.VarianceControlAndSensitivity
public import Papers.arxiv_1104_3639.SchwartzOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Concrete $L^2(\mathbb{R})$ Schwartz Realization and Joint Variance-Reduction Witness

Concrete $L^2(\mathbb{R}; \mathbb{C})$ realization of Sections 2–4 of Parks and Gray (*Variance
Control in Weak Value Measurement Pointers*, `arXiv:1104.3639v1`, Phys. Rev. A 84, 012116 (2011))
on `schwartzSubspace` and `QubitSpace 1` under standard Lean axioms.

## Main declarations

1. **Unconditional translation realization**: `schwartzPostSelectedState`, $L^2$ derivatives
   (`hasDerivAt_schwartzPostSelectedState`, `hasDerivAt_schwartzPosOp_postSelected`,
   `hasDerivAt_schwartzPosOpSq_postSelected`, `hasDerivAt_schwartzMomOp_postSelected`,
   `hasDerivAt_schwartzMomOpSq_postSelected`), and unconditional realizations of `Eqs. (3), (4),
   (9)` (`schwartz_postSelectedExpectation_pos_eq4`, `schwartz_postSelectedExpectation_mom_eq2A`,
   `schwartz_postSelectedVariance_pos_eq11`, `schwartz_postSelectedVariance_mom_eq11`).
2. **Hermite pointer trajectory**: `hermitePointerState`, Schrödinger evolution under
   `schwartzHarmonicOscOp 1 1 1 = pointerHamiltonian 1 (schwartzMomOp 1) ...`, exact
   moments/variances for `q` and `p`, and derivatives at $t_0 = \pi/6$.
3. **Joint witness**: `witnessPreState`, `witnessPostState`, `weakValue_pauliZOp_witness`, and
   `weakValue_schwartz_joint_witness`.

## Source correspondence

Instantiates `main.tex` (`arXiv:1104.3639v1`, Sections 2–4,
`L200–541`) concretely on `schwartzSubspace` and `QubitSpace 1`, verifying non-vacuity of the
standing hypotheses and fixed-state mass invariance for `Claim (iv)`.

## Formalization notes

Instantiates the fixed-state mass invariance characterization for `Claim (iv)`
(`main.tex:516–518`); see `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_1104_3639
open scoped InnerProductSpace
open QuantumInformation

section TranslationRealization

section StateFamily
variable {J : Type*} (s : Finset J) (c c' : J → ℂ) (a : J → ℝ) (φ : schwartzSubspace)

/-- Post-selected Schwartz pointer state family
$\Psi(\gamma) = \sum_{j \in s} c_j'^* c_j S(\gamma a_j)\phi$ on `schwartzSubspace`. -/
noncomputable def schwartzPostSelectedState (γ : ℝ) : schwartzSubspace :=
  ∑ j ∈ s, (star (c' j) * c j) • schwartzTranslate (γ * a j) φ
/-- Function-level definitional expansion of `schwartzPostSelectedState`. -/
lemma schwartzPostSelectedState_def : schwartzPostSelectedState s c c' a φ =
    fun γ ↦ ∑ j ∈ s, (star (c' j) * c j) • schwartzTranslate (γ * a j) φ := by rfl
/-- Evaluation lemma for `schwartzPostSelectedState`. -/
@[simp, grind =] lemma schwartzPostSelectedState_apply (γ : ℝ) : schwartzPostSelectedState
    s c c' a φ γ = ∑ j ∈ s, (star (c' j) * c j) • schwartzTranslate (γ * a j) φ := by rfl
/-- Evaluation of `schwartzPostSelectedState` at $\gamma = 0$. -/
lemma schwartzPostSelectedState_zero :
    schwartzPostSelectedState s c c' a φ 0 = (∑ j ∈ s, star (c' j) * c j) • φ := by
  simp [schwartzPostSelectedState_apply, Finset.sum_smul]

private lemma hasDerivAt_op_schwartzPostSelectedState
    (T : schwartzSubspace →ₗ[ℂ] schwartzSubspace) {ħ : ℝ} (hħ : ħ ≠ 0)
    (hT : HasDerivAt (fun t : ℝ ↦ T (schwartzTranslate t φ)) (T (-(schwartzDerivOp φ))) 0) :
    HasDerivAt (fun γ ↦ T (schwartzPostSelectedState s c c' a φ γ))
      ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) •
        T (schwartzMomOp ħ φ)) 0 := by
  have hder : T (-(schwartzDerivOp φ)) = (-Complex.I / (ħ : ℂ)) • T (schwartzMomOp ħ φ) := by
    rw [← map_smul]; congr 1
    exact (DFunLike.congr_fun (neg_smul_schwartzMomOp_eq_neg_schwartzDerivOp hħ) φ).symm
  refine ((HasDerivAt.sum (u := s) fun j _ ↦ (hasDerivAt_postSelectedState_of_generator
      (p := T ∘ₗ schwartzMomOp ħ) (S := fun t v ↦ T (schwartzTranslate t v))
      (hder ▸ hT) (a j)).const_smul (star (c' j) * c j)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun γ ↦ by
      simp [schwartzPostSelectedState_apply, map_sum, map_smul])).congr_deriv ?_
  simp only [smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  exact congrArg (· • T (schwartzMomOp ħ φ)) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Unconditional $L^2$-differentiability of `schwartzPostSelectedState` at $\gamma = 0$. -/
theorem hasDerivAt_schwartzPostSelectedState {ħ : ℝ} (hħ : ħ ≠ 0) :
    HasDerivAt (schwartzPostSelectedState s c c' a φ) ((-Complex.I / (ħ : ℂ) *
      (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) • schwartzMomOp ħ φ) 0 :=
  hasDerivAt_op_schwartzPostSelectedState s c c' a φ LinearMap.id hħ
    (hasDerivAt_schwartzTranslate φ)
/-- Unconditional $L^2$-differentiability of `q (Ψ γ)` at $\gamma = 0$. -/
theorem hasDerivAt_schwartzPosOp_postSelected {ħ : ℝ} (hħ : ħ ≠ 0) :
    HasDerivAt (fun γ ↦ schwartzPosOp (schwartzPostSelectedState s c c' a φ γ))
      ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) •
        schwartzPosOp (schwartzMomOp ħ φ)) 0 :=
  hasDerivAt_op_schwartzPostSelectedState s c c' a φ schwartzPosOp hħ
    (hasDerivAt_schwartzPosOp_translate φ)
/-- Unconditional $L^2$-differentiability of `(q ∘ₗ q) (Ψ γ)` at $\gamma = 0$. -/
theorem hasDerivAt_schwartzPosOpSq_postSelected {ħ : ℝ} (hħ : ħ ≠ 0) : HasDerivAt
    (fun γ ↦ (schwartzPosOp ∘ₗ schwartzPosOp) (schwartzPostSelectedState s c c' a φ γ))
    ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) •
      (schwartzPosOp ∘ₗ schwartzPosOp) (schwartzMomOp ħ φ)) 0 :=
  hasDerivAt_op_schwartzPostSelectedState s c c' a φ (schwartzPosOp ∘ₗ schwartzPosOp) hħ
    (hasDerivAt_schwartzPosOpSq_translate φ)
/-- Unconditional $L^2$-differentiability of `p (Ψ γ)` at $\gamma = 0$. -/
theorem hasDerivAt_schwartzMomOp_postSelected {ħ : ℝ} (hħ : ħ ≠ 0) :
    HasDerivAt (fun γ ↦ schwartzMomOp ħ (schwartzPostSelectedState s c c' a φ γ))
      ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) •
        schwartzMomOp ħ (schwartzMomOp ħ φ)) 0 :=
  hasDerivAt_op_schwartzPostSelectedState s c c' a φ (schwartzMomOp ħ) hħ
    (hasDerivAt_schwartzMomOp_translate ħ φ)
/-- Unconditional $L^2$-differentiability of `(p ∘ₗ p) (Ψ γ)` at $\gamma = 0$. -/
theorem hasDerivAt_schwartzMomOpSq_postSelected {ħ : ℝ} (hħ : ħ ≠ 0) : HasDerivAt
    (fun γ ↦ (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) (schwartzPostSelectedState s c c' a φ γ))
    ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) •
      (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) (schwartzMomOp ħ φ)) 0 :=
  hasDerivAt_op_schwartzPostSelectedState s c c' a φ (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) hħ
    (hasDerivAt_schwartzMomOpSq_translate ħ φ)
end StateFamily

private lemma postSelectedState_zero_and_deriv {H_S J : Type*} [SeminormedAddCommGroup H_S]
    [InnerProductSpace ℂ H_S] {e : J → H_S} (he : Orthonormal ℂ e) {A : H_S →ₗ[ℂ] H_S}
    {a : J → ℝ} (s : Finset J) (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j) {c c' : J → ℂ}
    {ψᵢ ψ_f : H_S} (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j) (hψf : ψ_f = ∑ j ∈ s, c' j • e j)
    (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) (φ : schwartzSubspace) {ħ : ℝ} (hħ : ħ ≠ 0) :
    schwartzPostSelectedState s c c' a φ 0 = ⟪ψ_f, ψᵢ⟫_ℂ • φ ∧
      ∀ T : schwartzSubspace →ₗ[ℂ] schwartzSubspace,
        HasDerivAt (fun t : ℝ ↦ T (schwartzTranslate t φ)) (T (-(schwartzDerivOp φ))) 0 →
        HasDerivAt (fun γ ↦ T (schwartzPostSelectedState s c c' a φ γ))
          ((-Complex.I / (ħ : ℂ) * ⟪ψ_f, ψᵢ⟫_ℂ * weakValue A ψᵢ ψ_f) •
            T (schwartzMomOp ħ φ)) 0 := by
  have hden : ⟪ψ_f, ψᵢ⟫_ℂ = ∑ j ∈ s, star (c' j) * c j := by
    rw [hψf, hψᵢ, he.inner_sum c' c s]; simp_rw [starRingEnd_apply]
  refine ⟨by rw [schwartzPostSelectedState_zero, hden], fun T hT ↦ ?_⟩
  have hnum : ⟪ψ_f, ψᵢ⟫_ℂ * weakValue A ψᵢ ψ_f = ∑ j ∈ s, star (c' j) * c j * (a j : ℂ) := by
    rw [weakValue_finset_eigenbasis he heig hψᵢ hψf h_overlap, hden,
      mul_div_cancel₀ _ (hden ▸ h_overlap)]
  simpa only [mul_assoc, hnum] using hasDerivAt_op_schwartzPostSelectedState s c c' a φ T hħ hT

section EigenbasisRealization
variable {H_S J : Type*} [SeminormedAddCommGroup H_S] [InnerProductSpace ℂ H_S] {e : J → H_S}
  (he : Orthonormal ℂ e) {A : H_S →ₗ[ℂ] H_S} {a : J → ℝ} (s : Finset J)
  (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j) {c c' : J → ℂ} {ψᵢ ψ_f : H_S}
  (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j) (hψf : ψ_f = ∑ j ∈ s, c' j • e j)
  (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) {φ : schwartzSubspace} (hφ : IsNormalizedState φ)
  {ħ : ℝ} (hħ : ħ ≠ 0)
include he heig hψᵢ hψf h_overlap hφ hħ

/-- Unconditional translation realization of Jozsa's `Eq. (4)` for `schwartzPosOp`. -/
theorem schwartz_postSelectedExpectation_pos_eq4 : HasDerivAt
    (fun γ ↦ postSelectedExpectation schwartzPosOp (schwartzPostSelectedState s c c' a φ γ))
    ((weakValue A ψᵢ ψ_f).re + ((weakValue A ψᵢ ψ_f).im / ħ) *
      (expectationValue (anticommutatorOp schwartzPosOp (schwartzMomOp ħ)) φ -
        2 * expectationValue schwartzPosOp φ * expectationValue (schwartzMomOp ħ) φ)) 0 := by
  obtain ⟨hΨ0, hd⟩ := postSelectedState_zero_and_deriv he s heig hψᵢ hψf h_overlap φ hħ
  have hj := hasDerivAt_postSelectedExpectation hφ schwartzPosOp_isSymmetric
    (schwartzMomOp_isSymmetric ħ) hħ h_overlap hΨ0
    (hd LinearMap.id (hasDerivAt_schwartzTranslate φ))
    (hd schwartzPosOp (hasDerivAt_schwartzPosOp_translate φ))
  have hc : (⟪φ, commutatorOp schwartzPosOp (schwartzMomOp ħ) φ⟫_ℂ).im = ħ := by
    rw [commutatorOp_schwartzPosOp_schwartzMomOp, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, hφ.inner_self_eq_one]
    simp
  rwa [hc, div_mul_cancel₀ _ hħ] at hj

/-- Unconditional translation realization of `Eq. (3)` for `schwartzMomOp ħ`. -/
theorem schwartz_postSelectedExpectation_mom_eq2A : HasDerivAt (fun γ ↦
    postSelectedExpectation (schwartzMomOp ħ) (schwartzPostSelectedState s c c' a φ γ))
    ((2 / ħ) * (weakValue A ψᵢ ψ_f).im * variance (schwartzMomOp ħ) φ) 0 := by
  obtain ⟨hΨ0, hd⟩ := postSelectedState_zero_and_deriv he s heig hψᵢ hψf h_overlap φ hħ
  exact hasDerivAt_postSelectedExpectation_momentum hφ (schwartzMomOp_isSymmetric ħ) hħ
    h_overlap hΨ0 (hd LinearMap.id (hasDerivAt_schwartzTranslate φ))
    (hd (schwartzMomOp ħ) (hasDerivAt_schwartzMomOp_translate ħ φ))

/-- Unconditional translation realization of `Eq. (9)` for position variance. -/
theorem schwartz_postSelectedVariance_pos_eq11 : HasDerivAt
    (fun γ ↦ postSelectedVariance schwartzPosOp (schwartzPostSelectedState s c c' a φ γ))
    (((weakValue A ψᵢ ψ_f).im / ħ) * mathcalG schwartzPosOp (schwartzMomOp ħ) φ) 0 := by
  obtain ⟨hΨ0, hd⟩ := postSelectedState_zero_and_deriv he s heig hψᵢ hψf h_overlap φ hħ
  exact hasDerivAt_postSelectedVariance_position hφ schwartzPosOp_isSymmetric
    (schwartzMomOp_isSymmetric ħ) hħ (commutatorOp_schwartzPosOp_schwartzMomOp ħ) h_overlap hΨ0
    (hd LinearMap.id (hasDerivAt_schwartzTranslate φ))
    (hd schwartzPosOp (hasDerivAt_schwartzPosOp_translate φ))
    (hd (schwartzPosOp ∘ₗ schwartzPosOp) (hasDerivAt_schwartzPosOpSq_translate φ))

/-- Unconditional translation realization of `Eq. (9)` for momentum variance. -/
theorem schwartz_postSelectedVariance_mom_eq11 : HasDerivAt
    (fun γ ↦ postSelectedVariance (schwartzMomOp ħ) (schwartzPostSelectedState s c c' a φ γ))
    ((2 / ħ) * (weakValue A ψᵢ ψ_f).im * thirdCentralMoment (schwartzMomOp ħ) φ) 0 := by
  obtain ⟨hΨ0, hd⟩ := postSelectedState_zero_and_deriv he s heig hψᵢ hψf h_overlap φ hħ
  exact hasDerivAt_postSelectedVariance_momentum_eq hφ (schwartzMomOp_isSymmetric ħ) hħ
    h_overlap hΨ0 (hd LinearMap.id (hasDerivAt_schwartzTranslate φ))
    (hd (schwartzMomOp ħ) (hasDerivAt_schwartzMomOp_translate ħ φ))
    (hd (schwartzMomOp ħ ∘ₗ schwartzMomOp ħ) (hasDerivAt_schwartzMomOpSq_translate ħ φ))
end EigenbasisRealization
end TranslationRealization

section HermitePointerTrajectory

/-- Concrete unit-scale harmonic-oscillator superposition trajectory
$\phi(t) = \frac{1}{\sqrt{2}}\bigl(e^{-it/2}\psi_0 + i e^{-3it/2}\psi_1\bigr)$. -/
noncomputable def hermitePointerState (t : ℝ) : schwartzSubspace :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Complex.exp (-Complex.I * (t : ℂ) / 2) • hermiteMode 0 +
    (Complex.I * Complex.exp (-3 * Complex.I * (t : ℂ) / 2)) • hermiteMode 1)
/-- Function-level definitional expansion of `hermitePointerState`. -/
lemma hermitePointerState_def : hermitePointerState = fun t : ℝ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    (Complex.exp (-Complex.I * (t : ℂ) / 2) • hermiteMode 0 +
      (Complex.I * Complex.exp (-3 * Complex.I * (t : ℂ) / 2)) • hermiteMode 1) := by rfl
/-- Evaluation lemma for `hermitePointerState`. -/
@[simp, grind =] lemma hermitePointerState_apply (t : ℝ) : hermitePointerState t =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Complex.exp (-Complex.I * (t : ℂ) / 2) • hermiteMode 0 +
      (Complex.I * Complex.exp (-3 * Complex.I * (t : ℂ) / 2)) • hermiteMode 1) := by rfl

private noncomputable abbrev s2c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
private noncomputable def hAlpha (t : ℝ) : ℂ := s2c * Complex.exp (-Complex.I * (t : ℂ) / 2)
private noncomputable def hBeta (t : ℝ) : ℂ :=
  s2c * (Complex.I * Complex.exp (-3 * Complex.I * (t : ℂ) / 2))
private lemma hermitePointerState_expanded (t : ℝ) : hermitePointerState t =
    hAlpha t • hermiteMode 0 + hBeta t • hermiteMode 1 +
      (0 : ℂ) • hermiteMode 2 + (0 : ℂ) • hermiteMode 3 := by
  simp only [hermitePointerState_apply, hAlpha, hBeta, smul_add, smul_smul, zero_smul, add_zero]
private lemma inner_hermiteMode_four (c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ) :
    ⟪c₀ • hermiteMode 0 + c₁ • hermiteMode 1 + c₂ • hermiteMode 2 + c₃ • hermiteMode 3,
      d₀ • hermiteMode 0 + d₁ • hermiteMode 1 + d₂ • hermiteMode 2 + d₃ • hermiteMode 3⟫_ℂ =
      star c₀ * d₀ + star c₁ * d₁ + star c₂ * d₂ + star c₃ * d₃ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_hermiteMode, starRingEnd_apply]; norm_num; ring
private lemma one_div_sqrt_two_sq : s2c * s2c = 1 / 2 := by
  rw [s2c, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma hermitePointerCoeffs (t : ℝ) :
    star (hAlpha t) * hAlpha t = 1 / 2 ∧ star (hBeta t) * hBeta t = 1 / 2 ∧
      star (hAlpha t) * hBeta t = ((Real.sin t : ℂ) + (Real.cos t : ℂ) * Complex.I) / 2 ∧
      star (hBeta t) * hAlpha t = ((Real.sin t : ℂ) - (Real.cos t : ℂ) * Complex.I) / 2 := by
  have hα : star (hAlpha t) = s2c * Complex.exp (Complex.I * (t : ℂ) / 2) := by
    simp [hAlpha, s2c, ← Complex.exp_conj, map_ofNat]
  have hβ : star (hBeta t) = s2c * (-Complex.I * Complex.exp (3 * Complex.I * (t : ℂ) / 2)) := by
    simp [hBeta, s2c, ← Complex.exp_conj, map_ofNat]
  have hαβ :
      star (hAlpha t) * hBeta t = ((Real.sin t : ℂ) + (Real.cos t : ℂ) * Complex.I) / 2 := by
    rw [hα, hBeta, mul_mul_mul_comm, one_div_sqrt_two_sq, mul_left_comm (Complex.exp _),
      ← Complex.exp_add, show Complex.I * (t : ℂ) / 2 + -3 * Complex.I * (t : ℂ) / 2 =
        ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    simp; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨?_, ?_, hαβ, ?_⟩
  · rw [hα, hAlpha, mul_mul_mul_comm, one_div_sqrt_two_sq, ← Complex.exp_add,
      show Complex.I * (t : ℂ) / 2 + -Complex.I * (t : ℂ) / 2 = 0 by ring]; simp
  · rw [hβ, hBeta, mul_mul_mul_comm, one_div_sqrt_two_sq, mul_mul_mul_comm (-Complex.I),
      neg_mul, Complex.I_mul_I, neg_neg, one_mul, ← Complex.exp_add,
      show 3 * Complex.I * (t : ℂ) / 2 + -3 * Complex.I * (t : ℂ) / 2 = 0 by ring]; simp
  · have h := congrArg star hαβ
    simp only [star_mul, star_star, star_div₀, star_add, star_ofNat] at h
    rw [h]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring

/-- The Hermite superposition trajectory `hermitePointerState t` is normalized for all `t`. -/
theorem isNormalizedState_hermitePointerState (t : ℝ) :
    IsNormalizedState (hermitePointerState t) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), hermitePointerState_expanded,
    inner_hermiteMode_four]
  obtain ⟨h0, h1, _, _⟩ := hermitePointerCoeffs t; rw [h0, h1]; norm_num

/-- Exact Schrödinger evolution for any linear operator `T` on `hermitePointerState`. -/
theorem hasDerivAt_op_hermitePointerState (T : schwartzSubspace →ₗ[ℂ] schwartzSubspace) (t : ℝ) :
    HasDerivAt (fun s ↦ T (hermitePointerState s))
      ((-Complex.I) • T (schwartzHarmonicOscOp 1 1 1 (hermitePointerState t))) t := by
  have hexp (c : ℂ) : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ) / 2))
      ((c / 2) * Complex.exp (c * (t : ℂ) / 2)) t := by
    simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp t
      (by simpa using (((hasDerivAt_id t).ofReal_comp.const_mul c).div_const 2))
  have he3 : HasDerivAt (fun s : ℝ ↦ Complex.I * Complex.exp (-3 * Complex.I * (s : ℂ) / 2))
      ((-Complex.I * (3 / 2 : ℂ)) * (Complex.I * Complex.exp (-3 * Complex.I * (t : ℂ) / 2)))
      t := ((hexp (-3 * Complex.I)).const_mul Complex.I).congr_deriv (by ring)
  refine ((((hexp (-Complex.I)).smul_const (T (hermiteMode 0))).add
    (he3.smul_const (T (hermiteMode 1)))).const_smul s2c |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp [hermitePointerState_apply, map_smul, map_add])).congr_deriv ?_
  simp only [hermitePointerState_apply, map_smul, map_add, schwartzHarmonicOscOp_hermiteMode_one,
    smul_add, smul_smul]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine congrArg (· • _) (by push_cast; ring)

/-- Schrödinger equation for `hermitePointerState` itself. -/
theorem hasDerivAt_hermitePointerState (t : ℝ) : HasDerivAt hermitePointerState
    ((-Complex.I) • schwartzHarmonicOscOp 1 1 1 (hermitePointerState t)) t :=
  hasDerivAt_op_hermitePointerState LinearMap.id t
/-- Time derivative of `schwartzPosOp (hermitePointerState t)`. -/
theorem hasDerivAt_schwartzPosOp_hermitePointerState (t : ℝ) :
    HasDerivAt (fun s ↦ schwartzPosOp (hermitePointerState s))
      ((-Complex.I) • schwartzPosOp (schwartzHarmonicOscOp 1 1 1 (hermitePointerState t))) t :=
  hasDerivAt_op_hermitePointerState schwartzPosOp t
/-- Time derivative of `(schwartzPosOp ^ 2) (hermitePointerState t)`. -/
theorem hasDerivAt_schwartzPosOpSq_hermitePointerState (t : ℝ) :
    HasDerivAt (fun s ↦ (schwartzPosOp ^ 2) (hermitePointerState s))
      ((-Complex.I) • (schwartzPosOp ^ 2) (schwartzHarmonicOscOp 1 1 1 (hermitePointerState t)))
      t := hasDerivAt_op_hermitePointerState (schwartzPosOp ^ 2) t
/-- Time derivative of `(schwartzPosOp ^ 3) (hermitePointerState t)`. -/
theorem hasDerivAt_schwartzPosOpCube_hermitePointerState (t : ℝ) :
    HasDerivAt (fun s ↦ (schwartzPosOp ^ 3) (hermitePointerState s))
      ((-Complex.I) • (schwartzPosOp ^ 3) (schwartzHarmonicOscOp 1 1 1 (hermitePointerState t)))
      t := hasDerivAt_op_hermitePointerState (schwartzPosOp ^ 3) t

private noncomputable abbrev hermiteV : schwartzSubspace →ₗ[ℂ] schwartzSubspace :=
  ((1 / 2 : ℝ) : ℂ) • (schwartzPosOp ∘ₗ schwartzPosOp)

private lemma isSymmetric_hermiteV : hermiteV.IsSymmetric := by
  have hq2 : (schwartzPosOp ∘ₗ schwartzPosOp).IsSymmetric := fun _ _ ↦
    (schwartzPosOp_isSymmetric _ _).trans (schwartzPosOp_isSymmetric _ _)
  exact hq2.smul (Complex.conj_ofReal _)

/-- Identification of the unit-parameter harmonic oscillator Hamiltonian with `pointerHamiltonian`
for mass $m = 1$ and harmonic potential $V = \frac{1}{2} q^2$. -/
lemma schwartzHarmonicOscOp_eq_pointerHamiltonian :
    schwartzHarmonicOscOp 1 1 1 =
      pointerHamiltonian 1 (schwartzMomOp 1)
        (((1 / 2 : ℝ) : ℂ) • (schwartzPosOp ∘ₗ schwartzPosOp)) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [schwartzHarmonicOscOp_apply, pointerHamiltonian_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Complex.ofReal_one, one_pow, mul_one]

private lemma hermite_moments_of_u (T : schwartzSubspace →ₗ[ℂ] schwartzSubspace)
    (hT : LinearMap.IsSymmetric T) (t : ℝ) (u : ℂ) (hu : star u * u = 1) (val : ℝ)
    (h0 : T (hermiteMode 0) = (u * s2c) • hermiteMode 1)
    (h1 : T (hermiteMode 1) = (star u * s2c) • hermiteMode 0 + u • hermiteMode 2)
    (h2 : T (hermiteMode 2) =
      star u • hermiteMode 1 + (u * (Real.sqrt (3 / 2) : ℂ)) • hermiteMode 3)
    (hcross : (star (hAlpha t) * hBeta t * star u + star (hBeta t) * hAlpha t * u) * s2c =
      ((val / Real.sqrt 2 : ℝ) : ℂ)) :
    expectationValue T (hermitePointerState t) = val / Real.sqrt 2 ∧
      expectationValue (T ^ 2) (hermitePointerState t) = 1 ∧
      expectationValue (T ^ 3) (hermitePointerState t) = 3 * val / (2 * Real.sqrt 2) ∧
      variance T (hermitePointerState t) = 1 - val ^ 2 / 2 ∧
      thirdCentralMoment T (hermitePointerState t) = (-3 * val / 2 + val ^ 3) / Real.sqrt 2 := by
  have hu' : u * star u = 1 := by rw [mul_comm, hu]
  have hs2c : star s2c = s2c := by rw [s2c, Complex.star_def, Complex.conj_ofReal]
  have hT1 : T (hermitePointerState t) = (hBeta t * (star u * s2c)) • hermiteMode 0 +
      (hAlpha t * (u * s2c)) • hermiteMode 1 + (hBeta t * u) • hermiteMode 2 +
      (0 : ℂ) • hermiteMode 3 := by
    rw [hermitePointerState_expanded, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, h0, h1]
    simp only [zero_smul, add_zero, smul_add, smul_smul]; module
  have hT2 : (T ^ 2) (hermitePointerState t) = (hAlpha t * (1 / 2 : ℂ)) • hermiteMode 0 +
      (hBeta t * (3 / 2 : ℂ)) • hermiteMode 1 + (hAlpha t * (u ^ 2 * s2c)) • hermiteMode 2 +
      (hBeta t * (u ^ 2 * (Real.sqrt (3 / 2) : ℂ))) • hermiteMode 3 := by
    rw [sq, mul_apply_eq_comp, hT1, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, h0, h1, h2]
    simp only [zero_smul, add_zero, smul_add, smul_smul]
    trans (hAlpha t * ((u * star u) * (s2c * s2c))) • hermiteMode 0 +
        (hBeta t * ((star u * u) * (s2c * s2c) + u * star u)) • hermiteMode 1 +
        (hAlpha t * (u ^ 2 * s2c)) • hermiteMode 2 +
        (hBeta t * (u ^ 2 * (Real.sqrt (3 / 2) : ℂ))) • hermiteMode 3
    · module
    · rw [hu', hu, one_div_sqrt_two_sq]; norm_num
  have hq1 : expectationValue T (hermitePointerState t) = val / Real.sqrt 2 := by
    rw [expectationValue_apply, hT1, hermitePointerState_expanded, inner_hermiteMode_four]
    simp only [star_zero, zero_mul, add_zero]
    rw [show star (hAlpha t) * (hBeta t * (star u * s2c)) +
        star (hBeta t) * (hAlpha t * (u * s2c)) =
        (star (hAlpha t) * hBeta t * star u + star (hBeta t) * hAlpha t * u) * s2c by ring,
      hcross, Complex.ofReal_re]
  have hq2 : expectationValue (T ^ 2) (hermitePointerState t) = 1 := by
    rw [expectationValue_apply, sq, mul_apply_eq_comp, ← hT _, hT1, inner_hermiteMode_four]
    obtain ⟨hc0, hc1, _, _⟩ := hermitePointerCoeffs t
    have hnsq (z c : ℂ) : star (z * c) * (z * c) = (star z * z) * (star c * c) := by
      rw [star_mul]; ring
    have hsu : star (star u) * star u = 1 := by rw [star_star, hu']
    have hs2 : star s2c * s2c = 1 / 2 := by rw [hs2c, one_div_sqrt_two_sq]
    simp only [hnsq, hsu, hu, hs2, star_zero, zero_mul, add_zero, mul_one, hc0, hc1]; norm_num
  have hq3 : expectationValue (T ^ 3) (hermitePointerState t) = 3 * val / (2 * Real.sqrt 2) := by
    rw [expectationValue_apply, pow_succ', mul_apply_eq_comp, ← hT _, hT1, hT2,
      inner_hermiteMode_four]
    have hsum : star (hBeta t * (star u * s2c)) * (hAlpha t * (1 / 2 : ℂ)) +
        star (hAlpha t * (u * s2c)) * (hBeta t * (3 / 2 : ℂ)) +
        star (hBeta t * u) * (hAlpha t * (u ^ 2 * s2c)) +
        star (0 : ℂ) * (hBeta t * (u ^ 2 * (Real.sqrt (3 / 2) : ℂ))) = (3 / 2 : ℂ) *
        ((star (hAlpha t) * hBeta t * star u + star (hBeta t) * hAlpha t * u) * s2c) := by
      simp only [star_mul, star_star, hs2c, star_zero, zero_mul, add_zero]
      linear_combination (star (hBeta t) * hAlpha t * u * s2c) * hu
    rw [hsum, hcross, show (3 / 2 : ℂ) * ((val / Real.sqrt 2 : ℝ) : ℂ) =
      ((3 * val / (2 * Real.sqrt 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hv : variance T (hermitePointerState t) = 1 - val ^ 2 / 2 := by
    rw [(isNormalizedState_hermitePointerState t).variance_eq_expectationValue_comp_self_sub_sq
      hT, show T ∘ₗ T = T ^ 2 by ext x; simp [sq, mul_apply_eq_comp], hq2, hq1, div_pow,
      Real.sq_sqrt (by norm_num)]
  have h3c : thirdCentralMoment T (hermitePointerState t) =
      (-3 * val / 2 + val ^ 3) / Real.sqrt 2 := by
    rw [thirdCentralMoment_eq_expanded _ (isNormalizedState_hermitePointerState t), hq3, hq2, hq1,
      div_pow, show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by
        rw [pow_succ, Real.sq_sqrt (by norm_num)]]
    ring
  exact ⟨hq1, hq2, hq3, hv, h3c⟩

private lemma hermite_q_moments (t : ℝ) :
    expectationValue schwartzPosOp (hermitePointerState t) = Real.sin t / Real.sqrt 2 ∧
      expectationValue (schwartzPosOp ^ 2) (hermitePointerState t) = 1 ∧
      expectationValue (schwartzPosOp ^ 3) (hermitePointerState t) =
        3 * Real.sin t / (2 * Real.sqrt 2) ∧
      variance schwartzPosOp (hermitePointerState t) = 1 - Real.sin t ^ 2 / 2 ∧
      thirdCentralMoment schwartzPosOp (hermitePointerState t) =
        (-3 * Real.sin t / 2 + Real.sin t ^ 3) / Real.sqrt 2 :=
  hermite_moments_of_u schwartzPosOp schwartzPosOp_isSymmetric t 1 (by simp) (Real.sin t)
    (by rw [schwartzPosOp_hermiteMode]; simp [s2c])
    (by rw [schwartzPosOp_hermiteMode]; norm_num [s2c, Real.sqrt_div zero_le_one, add_comm])
    (by rw [schwartzPosOp_hermiteMode]; norm_num [add_comm])
    (by obtain ⟨_, _, hαβ, hβα⟩ := hermitePointerCoeffs t
        simp only [star_one, mul_one]; rw [hαβ, hβα]; push_cast; ring)

private lemma hermite_p_moments (t : ℝ) :
    expectationValue (schwartzMomOp 1) (hermitePointerState t) = Real.cos t / Real.sqrt 2 ∧
      expectationValue (schwartzMomOp 1 ^ 2) (hermitePointerState t) = 1 ∧
      expectationValue (schwartzMomOp 1 ^ 3) (hermitePointerState t) =
        3 * Real.cos t / (2 * Real.sqrt 2) ∧
      variance (schwartzMomOp 1) (hermitePointerState t) = 1 - Real.cos t ^ 2 / 2 ∧
      thirdCentralMoment (schwartzMomOp 1) (hermitePointerState t) =
        (-3 * Real.cos t / 2 + Real.cos t ^ 3) / Real.sqrt 2 := by
  have hm (n : ℕ) : schwartzMomOp 1 (hermiteMode n) =
      (Complex.I * (Real.sqrt (((n : ℝ) + 1) / 2) : ℂ)) • hermiteMode (n + 1) +
        (star Complex.I * (Real.sqrt ((n : ℝ) / 2) : ℂ)) • hermiteMode (n - 1) := by
    rw [schwartzMomOp_hermiteMode, Complex.star_def, Complex.conj_I]
    simp only [Complex.ofReal_one, mul_one, smul_sub, smul_smul]; module
  refine hermite_moments_of_u (schwartzMomOp 1) (schwartzMomOp_isSymmetric 1) t Complex.I
    (by rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]) (Real.cos t)
    (by simpa [s2c] using hm 0)
    (by simpa [s2c, Real.sqrt_div zero_le_one, add_comm] using hm 1)
    (by rw [hm 2, add_comm]; norm_num)
    (by obtain ⟨_, _, hαβ, hβα⟩ := hermitePointerCoeffs t
        rw [hαβ, hβα, Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; push_cast
        ring)

/-- Exact mean position $\langle q \rangle_{\phi(t)} = \sin(t)/\sqrt{2}$. -/
theorem expectationValue_q_hermitePointerState (t : ℝ) :
    expectationValue schwartzPosOp (hermitePointerState t) = Real.sin t / Real.sqrt 2 :=
  (hermite_q_moments t).1
/-- Exact uncentered second moment $\langle q^2 \rangle_{\phi(t)} = 1$. -/
theorem expectationValue_qSq_hermitePointerState (t : ℝ) :
    expectationValue (schwartzPosOp ^ 2) (hermitePointerState t) = 1 := (hermite_q_moments t).2.1
/-- Exact uncentered third moment $\langle q^3 \rangle_{\phi(t)} = 3\sin(t)/(2\sqrt{2})$. -/
theorem expectationValue_qCube_hermitePointerState (t : ℝ) :
    expectationValue (schwartzPosOp ^ 3) (hermitePointerState t) =
      3 * Real.sin t / (2 * Real.sqrt 2) := (hermite_q_moments t).2.2.1
/-- Exact position variance $\Delta_{\phi(t)}^2 q = 1 - \sin^2(t)/2$. -/
theorem variance_q_hermitePointerState (t : ℝ) :
    variance schwartzPosOp (hermitePointerState t) = 1 - Real.sin t ^ 2 / 2 :=
  (hermite_q_moments t).2.2.2.1
/-- Exact third central moment $q_3(t) = (-3\sin(t)/2 + \sin^3(t))/\sqrt{2}$. -/
theorem thirdCentralMoment_q_hermitePointerState (t : ℝ) :
    thirdCentralMoment schwartzPosOp (hermitePointerState t) =
      (-3 * Real.sin t / 2 + Real.sin t ^ 3) / Real.sqrt 2 := (hermite_q_moments t).2.2.2.2

/-- Exact mean momentum $\langle p \rangle_{\phi(t)} = \cos(t)/\sqrt{2}$. -/
theorem expectationValue_p_hermitePointerState (t : ℝ) :
    expectationValue (schwartzMomOp 1) (hermitePointerState t) = Real.cos t / Real.sqrt 2 :=
  (hermite_p_moments t).1
/-- Exact uncentered second momentum moment $\langle p^2 \rangle_{\phi(t)} = 1$. -/
theorem expectationValue_pSq_hermitePointerState (t : ℝ) :
    expectationValue (schwartzMomOp 1 ^ 2) (hermitePointerState t) = 1 :=
  (hermite_p_moments t).2.1
/-- Exact third momentum moment $\langle p^3 \rangle_{\phi(t)} = 3\cos(t)/(2\sqrt{2})$. -/
theorem expectationValue_pCube_hermitePointerState (t : ℝ) :
    expectationValue (schwartzMomOp 1 ^ 3) (hermitePointerState t) =
      3 * Real.cos t / (2 * Real.sqrt 2) := (hermite_p_moments t).2.2.1
/-- Exact momentum variance $\Delta_{\phi(t)}^2 p = 1 - \cos^2(t)/2$. -/
theorem variance_p_hermitePointerState (t : ℝ) :
    variance (schwartzMomOp 1) (hermitePointerState t) = 1 - Real.cos t ^ 2 / 2 :=
  (hermite_p_moments t).2.2.2.1
/-- Exact third central moment $p_3(t) = (-3\cos(t)/2 + \cos^3(t))/\sqrt{2}$. -/
theorem thirdCentralMoment_p_hermitePointerState (t : ℝ) :
    thirdCentralMoment (schwartzMomOp 1) (hermitePointerState t) =
      (-3 * Real.cos t / 2 + Real.cos t ^ 3) / Real.sqrt 2 := (hermite_p_moments t).2.2.2.2

/-- Time derivative of position variance along `hermitePointerState t`. -/
theorem hasDerivAt_variance_q_hermitePointerState (t : ℝ) : HasDerivAt
    (fun s ↦ variance schwartzPosOp (hermitePointerState s)) (-Real.sin t * Real.cos t) t :=
  (((hasDerivAt_const t (1 : ℝ)).sub (((Real.hasDerivAt_sin t).pow 2).div_const 2)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall variance_q_hermitePointerState)

/-- Time derivative of third central moment of position along `hermitePointerState t`. -/
theorem hasDerivAt_thirdCentralMoment_q_hermitePointerState (t : ℝ) :
    HasDerivAt (fun s ↦ thirdCentralMoment schwartzPosOp (hermitePointerState s))
      (Real.cos t * (-3 / 2 + 3 * Real.sin t ^ 2) / Real.sqrt 2) t :=
  ((((((Real.hasDerivAt_sin t).const_mul (-3 : ℝ)).div_const 2).add
    ((Real.hasDerivAt_sin t).pow 3)).div_const (Real.sqrt 2)).congr_deriv
      (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall thirdCentralMoment_q_hermitePointerState)

end HermitePointerTrajectory

section JointWeakValueWitness

/-- Concrete normalized pre-selected qubit state
$|\psi_i\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ on `QubitSpace 1`. -/
noncomputable def witnessPreState : QubitSpace 1 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket (fun _ : Fin 1 ↦ false) +
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket (fun _ : Fin 1 ↦ true)
/-- Definitional expansion of `witnessPreState`. -/
lemma witnessPreState_def : witnessPreState =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket (fun _ : Fin 1 ↦ false) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket (fun _ : Fin 1 ↦ true) := by rfl
/-- Pointwise evaluation of `witnessPreState` on computational basis bits. -/
@[simp, grind =] lemma witnessPreState_apply (x : Fin 1 → Bool) :
    witnessPreState x = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [witnessPreState_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ket_apply,
    ket_apply, show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Fin.eq_zero i)]
  cases x 0 <;> simp [funext_iff]

/-- Concrete normalized post-selected qubit state on `QubitSpace 1` giving $Z_w = 1 + i$. -/
noncomputable def witnessPostState : QubitSpace 1 :=
  (star (2 + Complex.I) / (Real.sqrt 6 : ℂ)) • ket (fun _ : Fin 1 ↦ false) +
    (star (-Complex.I) / (Real.sqrt 6 : ℂ)) • ket (fun _ : Fin 1 ↦ true)
/-- Definitional expansion of `witnessPostState`. -/
lemma witnessPostState_def : witnessPostState =
    (star (2 + Complex.I) / (Real.sqrt 6 : ℂ)) • ket (fun _ : Fin 1 ↦ false) +
      (star (-Complex.I) / (Real.sqrt 6 : ℂ)) • ket (fun _ : Fin 1 ↦ true) := by rfl
/-- Pointwise evaluation of `witnessPostState` on computational basis bits. -/
@[simp, grind =] lemma witnessPostState_apply (x : Fin 1 → Bool) : witnessPostState x =
    if x 0 then Complex.I / (Real.sqrt 6 : ℂ) else (2 - Complex.I) / (Real.sqrt 6 : ℂ) := by
  rw [witnessPostState_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ket_apply,
    ket_apply, show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Fin.eq_zero i)]
  cases x 0 <;> simp [funext_iff, sub_eq_add_neg]

private lemma witness_ket_orthonormal :
    Orthonormal ℂ (fun b : Bool ↦ ket (fun _ : Fin 1 ↦ b)) :=
  orthonormal_iff_ite.mpr fun b₁ b₂ ↦ by
    rw [inner_ket_left, ket_apply]
    by_cases h : b₁ = b₂ <;> [subst h; skip] <;> simp [*, funext_iff]

private lemma witness_ket_pauliZ (b : Bool) : pauliZOp (0 : Fin 1) (ket (fun _ : Fin 1 ↦ b)) =
    (bitSpin b : ℂ) • ket (fun _ : Fin 1 ↦ b) := by
  ext y; simp only [pauliZOp_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h <;> [subst h; skip] <;> simp

private noncomputable abbrev witnessPostCoeff (b : Bool) : ℂ :=
  if b then star (-Complex.I) / (Real.sqrt 6 : ℂ) else star (2 + Complex.I) / (Real.sqrt 6 : ℂ)
private lemma witnessPreState_eq_sum : witnessPreState = ∑ b ∈ (Finset.univ : Finset Bool),
    s2c • ket (fun _ : Fin 1 ↦ b) := by
  rw [witnessPreState_def, Fintype.sum_bool, add_comm]
private lemma witnessPostState_eq_sum : witnessPostState = ∑ b ∈ (Finset.univ : Finset Bool),
    witnessPostCoeff b • ket (fun _ : Fin 1 ↦ b) := by
  rw [witnessPostState_def, Fintype.sum_bool, add_comm]; simp [witnessPostCoeff]
private lemma witnessPostCoeff_conj (b : Bool) : starRingEnd ℂ (witnessPostCoeff b) =
    if b then (-Complex.I) / (Real.sqrt 6 : ℂ) else (2 + Complex.I) / (Real.sqrt 6 : ℂ) := by
  cases b
  · change starRingEnd ℂ (star (2 + Complex.I) / (Real.sqrt 6 : ℂ)) =
      (2 + Complex.I) / (Real.sqrt 6 : ℂ)
    rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star]
  · change starRingEnd ℂ (star (-Complex.I) / (Real.sqrt 6 : ℂ)) =
      (-Complex.I) / (Real.sqrt 6 : ℂ)
    rw [map_div₀, Complex.conj_ofReal, ← Complex.star_def, star_star]
private lemma witness_coeff_sum :
    ∑ b : Bool, starRingEnd ℂ (witnessPostCoeff b) * s2c =
      (2 : ℂ) * s2c / (Real.sqrt 6 : ℂ) := by
  simp [witnessPostCoeff_conj]; ring
private lemma witness_den_ne_zero : (2 : ℂ) * s2c / (Real.sqrt 6 : ℂ) ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.ofReal_ne_zero.mpr (by positivity))

/-- `witnessPreState` is a normalized state in `QubitSpace 1`. -/
theorem isNormalizedState_witnessPreState : IsNormalizedState witnessPreState := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), witnessPreState_eq_sum,
    witness_ket_orthonormal.inner_sum]
  simp only [Fintype.sum_bool, Complex.conj_ofReal, one_div_sqrt_two_sq]; norm_num

/-- `witnessPostState` is a normalized state in `QubitSpace 1`. -/
theorem isNormalizedState_witnessPostState : IsNormalizedState witnessPostState := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), witnessPostState_eq_sum,
    witness_ket_orthonormal.inner_sum, Fintype.sum_bool, witnessPostCoeff_conj,
    witnessPostCoeff_conj]
  simp [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    witnessPostCoeff]
  ring_nf; rw [Complex.I_sq]; norm_num

/-- Non-orthogonality of `witnessPostState` and `witnessPreState`. -/
theorem inner_witnessPostState_witnessPreState_ne_zero :
    ⟪witnessPostState, witnessPreState⟫_ℂ ≠ 0 := by
  rw [witnessPreState_eq_sum, witnessPostState_eq_sum, witness_ket_orthonormal.inner_sum,
    witness_coeff_sum]
  exact witness_den_ne_zero

/-- Exact weak value $Z_w = 1 + i$ for `witnessPreState` and `witnessPostState`. -/
theorem weakValue_pauliZOp_witness :
    weakValue (pauliZOp (0 : Fin 1)) witnessPreState witnessPostState = 1 + Complex.I := by
  rw [weakValue_finset_eigenbasis witness_ket_orthonormal (fun b _ ↦ witness_ket_pauliZ b)
    witnessPreState_eq_sum witnessPostState_eq_sum inner_witnessPostState_witnessPreState_ne_zero]
  simp only [← starRingEnd_apply]
  rw [witness_coeff_sum, Fintype.sum_bool, witnessPostCoeff_conj true,
    witnessPostCoeff_conj false, div_eq_iff witness_den_ne_zero]
  simp [bitSpin_true, bitSpin_false]; ring

/-- **Joint Canonical Witness**: on `QubitSpace 1` (`witnessPreState`, `witnessPostState`,
`pauliZOp 0`) coupled to `hermitePointerState (π / 6)` with $\gamma = 1/10$,
$m = \omega = \hbar = 1$: weak value $A_w = 1 + i$, post-selected mean/variance `HasDerivAt`
for `q` and `p`, simultaneous strict variance reduction (`Eqs. (11)–(12)`), positive
sensitivities, and fixed-state mass invariance. -/
theorem weakValue_schwartz_joint_witness :
    let t₀ : ℝ := Real.pi / 6
    let γ : ℝ := 1 / 10
    let φ := hermitePointerState t₀
    let c : Bool → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let c' : Bool → ℂ := fun b ↦ if b then star (-Complex.I) / (Real.sqrt 6 : ℂ)
      else star (2 + Complex.I) / (Real.sqrt 6 : ℂ)
    let Ψ := schwartzPostSelectedState (Finset.univ : Finset Bool) c c' bitSpin φ
    let A_w := weakValue (pauliZOp (0 : Fin 1)) witnessPreState witnessPostState
    let Δ2q := variance schwartzPosOp φ
    let Δ2p := variance (schwartzMomOp 1) φ
    let dΔ2qdt := -Real.sqrt 3 / 4
    let dq3dt := -3 * Real.sqrt 3 / (8 * Real.sqrt 2)
    let p3 := thirdCentralMoment (schwartzMomOp 1) φ
    IsNormalizedState witnessPreState ∧ IsNormalizedState witnessPostState ∧
      ⟪witnessPostState, witnessPreState⟫_ℂ ≠ 0 ∧ A_w = 1 + Complex.I ∧
      IsNormalizedState φ ∧ Δ2q = 7 / 8 ∧ Δ2p = 5 / 8 ∧
      0 < Δ2q ∧ 0 < Δ2p ∧ dΔ2qdt ≠ 0 ∧ dq3dt < 0 ∧ p3 < 0 ∧
      HasDerivAt (fun s ↦ variance schwartzPosOp (hermitePointerState s)) dΔ2qdt t₀ ∧
      HasDerivAt (fun s ↦ thirdCentralMoment schwartzPosOp (hermitePointerState s)) dq3dt t₀ ∧
      HasDerivAt (fun g ↦ postSelectedExpectation schwartzPosOp (Ψ g))
        (A_w.re + A_w.im * dΔ2qdt) 0 ∧
      HasDerivAt (fun g ↦ postSelectedExpectation schwartzPosOp (Ψ g))
        (A_w.re + A_w.im *
          (expectationValue (anticommutatorOp schwartzPosOp (schwartzMomOp 1)) φ -
            2 * expectationValue schwartzPosOp φ * expectationValue (schwartzMomOp 1) φ)) 0 ∧
      HasDerivAt (fun g ↦ postSelectedExpectation (schwartzMomOp 1) (Ψ g)) (2 * A_w.im * Δ2p) 0 ∧
      HasDerivAt (fun g ↦ postSelectedVariance schwartzPosOp (Ψ g))
        ((2 / 3) * A_w.im * dq3dt) 0 ∧
      HasDerivAt (fun g ↦ postSelectedVariance schwartzPosOp (Ψ g))
        (A_w.im * mathcalG schwartzPosOp (schwartzMomOp 1) φ) 0 ∧
      HasDerivAt (fun g ↦ postSelectedVariance (schwartzMomOp 1) (Ψ g)) (2 * A_w.im * p3) 0 ∧
      (0 < firstOrderPosVariance Δ2q γ 1 1 A_w.im dq3dt ∧
        firstOrderPosVariance Δ2q γ 1 1 A_w.im dq3dt < Δ2q) ∧
      (0 < firstOrderMomVariance Δ2p γ 1 A_w.im p3 ∧
        firstOrderMomVariance Δ2p γ 1 A_w.im p3 < Δ2p) ∧
      0 < sensSqQRe Δ2q γ 1 1 A_w.im dq3dt ∧ 0 < sensSqQIm Δ2q γ 1 1 A_w.im dΔ2qdt dq3dt ∧
      0 < sensSqPIm Δ2p γ 1 A_w.im p3 ∧ ∀ m₂ : ℝ, m₂ ≠ 0 →
        sensSqQRe Δ2q γ 1 1 A_w.im dq3dt = sensSqQRe Δ2q γ m₂ 1 A_w.im (dq3dt / m₂) ∧
        sensSqQIm Δ2q γ 1 1 A_w.im dΔ2qdt dq3dt =
          sensSqQIm Δ2q γ m₂ 1 A_w.im (dΔ2qdt / m₂) (dq3dt / m₂) := by
  intro t₀ γ φ c c' Ψ A_w Δ2q Δ2p dΔ2qdt dq3dt p3
  have hφ := isNormalizedState_hermitePointerState t₀
  have hAw : A_w = 1 + Complex.I := weakValue_pauliZOp_witness
  have hIm : A_w.im = 1 := by simp [hAw]
  have hΔ2q : Δ2q = 7 / 8 := by
    dsimp only [Δ2q, φ, t₀]; rw [variance_q_hermitePointerState, Real.sin_pi_div_six]; norm_num
  have hΔ2p : Δ2p = 5 / 8 := by dsimp only [Δ2p, φ, t₀]; rw [variance_p_hermitePointerState,
    Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp3_eq : p3 = -3 * Real.sqrt 3 / (8 * Real.sqrt 2) := by
    dsimp only [p3, φ, t₀]; rw [thirdCentralMoment_p_hermitePointerState, Real.cos_pi_div_six,
      div_pow, pow_succ, Real.sq_sqrt (by norm_num)]; ring
  have hd1 : HasDerivAt (fun s ↦ variance schwartzPosOp (hermitePointerState s)) dΔ2qdt t₀ :=
    (hasDerivAt_variance_q_hermitePointerState t₀).congr_deriv (by
      dsimp only [dΔ2qdt, t₀]; rw [Real.sin_pi_div_six, Real.cos_pi_div_six]; ring)
  have hd2 : HasDerivAt (fun s ↦ thirdCentralMoment schwartzPosOp (hermitePointerState s))
      dq3dt t₀ :=
    (hasDerivAt_thirdCentralMoment_q_hermitePointerState t₀).congr_deriv (by
      dsimp only [dq3dt, t₀]; rw [Real.sin_pi_div_six, Real.cos_pi_div_six]; ring)
  have hs3 : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdΔ_ne : dΔ2qdt ≠ 0 := by dsimp only [dΔ2qdt]; linarith [hs3.1]
  have hdq3_neg : dq3dt < 0 := div_neg_of_neg_of_pos (by linarith [hs3.1]) (by positivity)
  have hq_red : 0 < firstOrderPosVariance Δ2q γ 1 1 A_w.im dq3dt ∧
      firstOrderPosVariance Δ2q γ 1 1 A_w.im dq3dt < Δ2q := by
    rw [firstOrderPosVariance_pos_and_lt_iff (by norm_num) one_pos one_pos, hIm, one_mul, hΔ2q]
    refine ⟨?_, hdq3_neg⟩
    dsimp only [γ, dq3dt]; rw [show -(3 * 1 / (2 * (1 / 10) * 1)) * (7 / 8 : ℝ) = -105 / 8 by
      norm_num, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hs3.2, hs2]
  have hp_red : 0 < firstOrderMomVariance Δ2p γ 1 A_w.im p3 ∧
      firstOrderMomVariance Δ2p γ 1 A_w.im p3 < Δ2p := by
    rw [firstOrderMomVariance_pos_and_lt_iff (by norm_num) one_pos, hIm, one_mul, hΔ2p, hp3_eq]
    refine ⟨?_, hdq3_neg⟩
    dsimp only [γ]; rw [show -(1 / (2 * (1 / 10))) * (5 / 8 : ℝ) = -25 / 8 by norm_num,
      div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [hs3.2, hs2]
  let eig : ∀ b ∈ (Finset.univ : Finset Bool), pauliZOp (0 : Fin 1) (ket fun _ : Fin 1 ↦ b) =
      (bitSpin b : ℂ) • ket (fun _ ↦ b) := fun b _ ↦ witness_ket_pauliZ b
  have hz := inner_witnessPostState_witnessPreState_ne_zero
  obtain ⟨hΨ0, hΨd⟩ := postSelectedState_zero_and_deriv witness_ket_orthonormal Finset.univ eig
    witnessPreState_eq_sum witnessPostState_eq_sum hz φ one_ne_zero
  have hS0 : HasDerivAt hermitePointerState
      ((-Complex.I / ((1 : ℝ) : ℂ)) • pointerHamiltonian 1 (schwartzMomOp 1) hermiteV φ) t₀ := by
    simpa only [schwartzHarmonicOscOp_eq_pointerHamiltonian, Complex.ofReal_one, div_one] using
      hasDerivAt_hermitePointerState t₀
  have hS1 : HasDerivAt (fun s ↦ schwartzPosOp (hermitePointerState s))
      ((-Complex.I / ((1 : ℝ) : ℂ)) •
        schwartzPosOp (pointerHamiltonian 1 (schwartzMomOp 1) hermiteV φ)) t₀ := by
    simpa only [schwartzHarmonicOscOp_eq_pointerHamiltonian, Complex.ofReal_one, div_one] using
      hasDerivAt_schwartzPosOp_hermitePointerState t₀
  have hS2 : HasDerivAt (fun s ↦ (schwartzPosOp ^ 2) (hermitePointerState s))
      ((-Complex.I / ((1 : ℝ) : ℂ)) •
        (schwartzPosOp ^ 2) (pointerHamiltonian 1 (schwartzMomOp 1) hermiteV φ)) t₀ := by
    simpa only [schwartzHarmonicOscOp_eq_pointerHamiltonian, Complex.ofReal_one, div_one] using
      hasDerivAt_schwartzPosOpSq_hermitePointerState t₀
  have hS3 : HasDerivAt (fun s ↦ (schwartzPosOp ^ 3) (hermitePointerState s))
      ((-Complex.I / ((1 : ℝ) : ℂ)) •
        (schwartzPosOp ^ 3) (pointerHamiltonian 1 (schwartzMomOp 1) hermiteV φ)) t₀ := by
    simpa only [schwartzHarmonicOscOp_eq_pointerHamiltonian, Complex.ofReal_one, div_one] using
      hasDerivAt_schwartzPosOpCube_hermitePointerState t₀
  have hEq2 : HasDerivAt (fun g ↦ postSelectedExpectation schwartzPosOp (Ψ g))
      (A_w.re + A_w.im * dΔ2qdt) 0 := by
    simpa only [div_one, one_mul] using hasDerivAt_postSelectedExpectation_position
      isNormalizedState_hermitePointerState one_ne_zero one_ne_zero schwartzPosOp_isSymmetric
      (schwartzMomOp_isSymmetric 1) isSymmetric_hermiteV
      (commutatorOp_schwartzPosOp_schwartzMomOp 1) (commutatorOp_schwartzPosOp_potential _)
      hS0 hS1 hS2 hd1 hz hΨ0 (hΨd LinearMap.id (hasDerivAt_schwartzTranslate φ))
      (hΨd schwartzPosOp (hasDerivAt_schwartzPosOp_translate φ))
  have hEqVarPos : HasDerivAt (fun g ↦ postSelectedVariance schwartzPosOp (Ψ g))
      ((2 / 3) * A_w.im * dq3dt) 0 := by
    have h := hasDerivAt_postSelectedVariance_position_eq isNormalizedState_hermitePointerState
      one_ne_zero one_ne_zero schwartzPosOp_isSymmetric (schwartzMomOp_isSymmetric 1)
      isSymmetric_hermiteV (commutatorOp_schwartzPosOp_schwartzMomOp 1)
      (commutatorOp_schwartzPosOp_potential _) hS0 hS1 hS2 hS3 hd2 hz hΨ0
      (hΨd LinearMap.id (hasDerivAt_schwartzTranslate φ))
      (hΨd schwartzPosOp (hasDerivAt_schwartzPosOp_translate φ))
      (hΨd (schwartzPosOp ∘ₗ schwartzPosOp) (hasDerivAt_schwartzPosOpSq_translate φ))
    convert h using 1; ring
  refine ⟨isNormalizedState_witnessPreState, isNormalizedState_witnessPostState, hz, hAw, hφ,
    hΔ2q, hΔ2p, by linarith [hΔ2q], by linarith [hΔ2p], hdΔ_ne, hdq3_neg, hp3_eq ▸ hdq3_neg,
    hd1, hd2, hEq2, ?_, ?_, hEqVarPos, ?_, ?_, hq_red, hp_red, ?_, ?_, ?_, fun m₂ hm₂ ↦
      sensSq_mass_invariant_of_fixed_state (by field_simp [hm₂]) (by field_simp [hm₂])⟩
  · simpa only [div_one] using schwartz_postSelectedExpectation_pos_eq4 witness_ket_orthonormal
      Finset.univ eig witnessPreState_eq_sum witnessPostState_eq_sum hz hφ one_ne_zero
  · simpa only [div_one] using schwartz_postSelectedExpectation_mom_eq2A witness_ket_orthonormal
      Finset.univ eig witnessPreState_eq_sum witnessPostState_eq_sum hz hφ one_ne_zero
  · simpa only [div_one] using schwartz_postSelectedVariance_pos_eq11 witness_ket_orthonormal
      Finset.univ eig witnessPreState_eq_sum witnessPostState_eq_sum hz hφ one_ne_zero
  · simpa only [div_one] using schwartz_postSelectedVariance_mom_eq11 witness_ket_orthonormal
      Finset.univ eig witnessPreState_eq_sum witnessPostState_eq_sum hz hφ one_ne_zero
  · rw [sensSqQRe_apply]; exact div_pos hq_red.1 (sq_pos_of_pos (abs_pos.mpr (by norm_num)))
  · rw [sensSqQIm_apply]; exact div_pos hq_red.1 (sq_pos_of_pos (abs_pos.mpr
      (mul_ne_zero (by dsimp only [γ]; norm_num) (mul_ne_zero one_ne_zero hdΔ_ne))))
  · rw [sensSqPIm_apply]; exact div_pos hp_red.1 (sq_pos_of_pos (abs_pos.mpr
      (mul_ne_zero (by dsimp only [γ]; norm_num) (by linarith [hΔ2p]))))

end JointWeakValueWitness

end Papers.arxiv_1104_3639
