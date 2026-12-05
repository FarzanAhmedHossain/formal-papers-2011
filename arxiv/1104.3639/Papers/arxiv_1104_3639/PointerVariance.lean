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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pointer Variance, Ehrenfest Equations of Motion, and Third Central Moments

Formalizes Section 3 of Parks and Gray, *Variance Control in Weak Value Measurement Pointers*
(`arXiv:1104.3639v1`, Phys. Rev. A 84, 012116 (2011)) under standard Lean axioms.

## Main declarations

1. **CCR algebra and pointer Hamiltonian**:
   `pointerHamiltonian`, `isSymmetric_pointerHamiltonian`, `commutatorOp_sq_left_of_ccr`,
   `commutatorOp_cube_left_of_ccr`, `commutatorOp_mul_sq_of_ccr`, `commutatorOp_sq_sq_of_ccr`,
   `commutatorOp_cube_sq_of_ccr`, and commutators with `pointerHamiltonian`.
2. **Ehrenfest equations of motion and mean position shift**:
   `hasDerivAt_ehrenfest`, `hasDerivAt_ehrenfest_continuous`, `hasDerivAt_expectationValue_q`,
   `hasDerivAt_expectationValue_q_sq_eq`, `hasDerivAt_expectationValue_qSq`,
   `hasDerivAt_variance_q`, `hasDerivAt_expectationValue_qCube`, and
   `hasDerivAt_postSelectedExpectation_position`.
3. **General first-order pointer variance**:
   `mathcalF`, `mathcalG`, `hasDerivAt_postSelectedVariance`,
   `hasDerivAt_postSelectedVariance_continuous`, `firstOrderVariance_eq_of_eq4`,
   `mathcalF_position_eq_zero`, `mathcalF_momentum_eq_zero`,
   `hasDerivAt_postSelectedVariance_position`, and `hasDerivAt_postSelectedVariance_momentum`.
4. **Third central moments**:
   `thirdCentralMoment`, `thirdCentralMoment_eq_expanded`,
   `mathcalG_momentum_eq_two_mul_thirdCentralMoment`, `hasDerivAt_thirdCentralMoment_q`,
   `mathcalG_position_eq_of_hasDerivAt`, `hasDerivAt_postSelectedVariance_position_eq`, and
   `hasDerivAt_postSelectedVariance_momentum_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1104.3639v1`): `Eq. (2)`
(`L283–288`), `Eqs. (5)–(6)` (`L325–335`), `Eqs. (7)–(9)` (`L344–390`), and `Eq. (10)`
through third central moments (`L396–448`).
-/

public section

namespace Papers.arxiv_1104_3639

open scoped InnerProductSpace
open QuantumInformation

section PointerAlgebra

private lemma end_sq_eq_comp {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) : A ^ 2 = A ∘ₗ A := by ext x; simp [sq, mul_apply_eq_comp]

private lemma end_pow_succ_eq_comp {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) (k : ℕ) : A ^ (k + 1) = (A ^ k) ∘ₗ A := by
  ext x; simp [pow_succ, mul_apply_eq_comp]

private lemma isSymmetric_comp_self {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) : (A ∘ₗ A).IsSymmetric := by
  intro x y; rw [LinearMap.comp_apply, LinearMap.comp_apply, hA (A x) y, hA x (A y)]

private lemma isSymmetric_pow {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) : ∀ k : ℕ, (A ^ k).IsSymmetric
  | 0 => by simp
  | k + 1 => by
      intro x y
      conv_lhs => rw [pow_succ', mul_apply_eq_comp]
      conv_rhs => rw [pow_succ, mul_apply_eq_comp]
      rw [hA ((A ^ k) x) y, isSymmetric_pow hA k x (A y)]

/-- The pointer Hamiltonian $\widehat{H} = \frac{1}{2m}\widehat{p}^2 + V(\widehat{q})$ for a
pointer of mass $m$, momentum operator $p$, and potential operator $V$. -/
noncomputable def pointerHamiltonian {H : Type*} [AddCommGroup H] [Module ℂ H]
    (m : ℝ) (p V : H →ₗ[ℂ] H) : H →ₗ[ℂ] H :=
  (1 / (2 * (m : ℂ))) • (p ∘ₗ p) + V

/-- Definitional expansion of `pointerHamiltonian`. -/
lemma pointerHamiltonian_def {H : Type*} [AddCommGroup H] [Module ℂ H]
    (m : ℝ) (p V : H →ₗ[ℂ] H) :
    pointerHamiltonian m p V = (1 / (2 * (m : ℂ))) • (p ∘ₗ p) + V := by rfl

/-- Evaluation lemma for `pointerHamiltonian`. -/
@[simp, grind =]
lemma pointerHamiltonian_apply {H : Type*} [AddCommGroup H] [Module ℂ H]
    (m : ℝ) (p V : H →ₗ[ℂ] H) (x : H) :
    pointerHamiltonian m p V x = (1 / (2 * (m : ℂ))) • p (p x) + V x := by rfl

/-- Symmetry (Hermiticity) of `pointerHamiltonian m p V` when $p$ and $V$ are symmetric. -/
lemma isSymmetric_pointerHamiltonian {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (m : ℝ) {p V : H →ₗ[ℂ] H}
    (hp : p.IsSymmetric) (hV : V.IsSymmetric) : (pointerHamiltonian m p V).IsSymmetric := by
  rw [pointerHamiltonian_def]
  have hreal : star (1 / (2 * (m : ℂ))) = 1 / (2 * (m : ℂ)) := by
    have hcoe : (1 / (2 * (m : ℂ))) = ((1 / (2 * m) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoe, ← starRingEnd_apply, Complex.conj_ofReal]
  exact ((isSymmetric_comp_self hp).smul hreal).add hV

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- CCR commutator $[q \circ q, p] = 2i\hbar\, q$. -/
lemma commutatorOp_comp_self_left_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp (q ∘ₗ q) p = (2 * Complex.I * (ħ : ℂ)) • q := by
  rw [commutatorOp_comp_left, hCCR, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_id, LinearMap.id_comp, ← add_smul]
  congr 1; ring

/-- CCR commutator $[q^2, p] = 2i\hbar\, q$. -/
lemma commutatorOp_sq_left_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp (q ^ 2) p = (2 * Complex.I * (ħ : ℂ)) • q := by
  rw [end_sq_eq_comp]; exact commutatorOp_comp_self_left_of_ccr hCCR

/-- CCR commutator $[q^3, p] = 3i\hbar\, q^2$. -/
lemma commutatorOp_cube_left_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp (q ^ 3) p = (3 * Complex.I * (ħ : ℂ)) • (q ^ 2) := by
  rw [end_pow_succ_eq_comp q 2, commutatorOp_comp_left, hCCR,
    commutatorOp_sq_left_of_ccr hCCR, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.comp_id, ← end_sq_eq_comp, ← add_smul]
  congr 1; ring

/-- CCR commutator $[q, p^2] = 2i\hbar\, p$. -/
lemma commutatorOp_mul_sq_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp q (p ^ 2) = (2 * Complex.I * (ħ : ℂ)) • p := by
  rw [end_sq_eq_comp, commutatorOp_comp_right, hCCR, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, LinearMap.comp_id, ← add_smul]
  congr 1; ring

/-- CCR commutator $[q^2, p^2] = 2i\hbar\,\{q, p\}$. -/
lemma commutatorOp_sq_sq_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp (q ^ 2) (p ^ 2) = (2 * Complex.I * (ħ : ℂ)) • anticommutatorOp q p := by
  rw [end_sq_eq_comp p, commutatorOp_comp_right, commutatorOp_sq_left_of_ccr hCCR,
    LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, ← anticommutatorOp_def]

/-- CCR commutator $[q^3, p^2] = 3i\hbar\,\{q^2, p\}$. -/
lemma commutatorOp_cube_sq_of_ccr {q p : H →ₗ[ℂ] H} {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    commutatorOp (q ^ 3) (p ^ 2) = (3 * Complex.I * (ħ : ℂ)) • anticommutatorOp (q ^ 2) p := by
  rw [end_sq_eq_comp p, commutatorOp_comp_right, commutatorOp_cube_left_of_ccr hCCR,
    LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add, ← anticommutatorOp_def]

/-- If $q$ commutes with $V$, then every power $q^k$ commutes with $V$. -/
lemma commutatorOp_pow_eq_zero {q V : H →ₗ[ℂ] H} (hVq : commutatorOp q V = 0) :
    ∀ k : ℕ, commutatorOp (q ^ k) V = 0
  | 0 => by rw [pow_zero]; exact commutatorOp_id_left V
  | k + 1 => by
      rw [end_pow_succ_eq_comp q k, commutatorOp_comp_left, hVq,
        commutatorOp_pow_eq_zero hVq k, LinearMap.comp_zero, LinearMap.zero_comp, add_zero]

private lemma one_div_two_mul_cancel {m ħ : ℝ} (hm : m ≠ 0) :
    (1 / (2 * (m : ℂ))) * (2 * Complex.I * (ħ : ℂ)) = (Complex.I * (ħ : ℂ)) / (m : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [eq_div_iff hm']; ring_nf; rw [mul_inv_cancel₀ hm', one_mul]

/-- Commutator $[q, \widehat{H}] = \frac{i\hbar}{m}\, p$ for $m \neq 0$. -/
lemma commutatorOp_q_pointerHamiltonian {q p V : H →ₗ[ℂ] H} {m ħ : ℝ} (hm : m ≠ 0)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0) :
    commutatorOp q (pointerHamiltonian m p V) = ((Complex.I * (ħ : ℂ)) / (m : ℂ)) • p := by
  rw [pointerHamiltonian_def, commutatorOp_add_right, commutatorOp_smul_right,
    ← end_sq_eq_comp, commutatorOp_mul_sq_of_ccr hCCR, hVq, add_zero, smul_smul,
    one_div_two_mul_cancel hm]

/-- Commutator $[q^2, \widehat{H}] = \frac{i\hbar}{m}\,\{q, p\}$ for $m \neq 0$. -/
lemma commutatorOp_qSq_pointerHamiltonian {q p V : H →ₗ[ℂ] H} {m ħ : ℝ} (hm : m ≠ 0)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0) :
    commutatorOp (q ^ 2) (pointerHamiltonian m p V) =
      ((Complex.I * (ħ : ℂ)) / (m : ℂ)) • anticommutatorOp q p := by
  rw [pointerHamiltonian_def, commutatorOp_add_right, commutatorOp_smul_right,
    ← end_sq_eq_comp p, commutatorOp_sq_sq_of_ccr hCCR, commutatorOp_pow_eq_zero hVq 2,
    add_zero, smul_smul, one_div_two_mul_cancel hm]

/-- Commutator $[q^3, \widehat{H}] = \frac{3i\hbar}{2m}\,\{q^2, p\}$ for $m \neq 0$. -/
lemma commutatorOp_qCube_pointerHamiltonian {q p V : H →ₗ[ℂ] H} {m ħ : ℝ} (hm : m ≠ 0)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0) :
    commutatorOp (q ^ 3) (pointerHamiltonian m p V) =
      (3 * Complex.I * (ħ : ℂ) / (2 * (m : ℂ))) • anticommutatorOp (q ^ 2) p := by
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hm2 : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hm'
  rw [pointerHamiltonian_def, commutatorOp_add_right, commutatorOp_smul_right,
    ← end_sq_eq_comp p, commutatorOp_cube_sq_of_ccr hCCR, commutatorOp_pow_eq_zero hVq 3,
    add_zero, smul_smul]
  congr 1; rw [eq_div_iff hm2]; ring_nf; rw [mul_inv_cancel₀ hm', one_mul]

end PointerAlgebra

section Ehrenfest

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Ehrenfest equation of motion**: if $t \mapsto \phi(t)$ solves the Schrödinger equation
$\phi'(t_0) = -\frac{i}{\hbar}\widehat{H}\phi(t_0)$ for a symmetric Hamiltonian $\widehat{H}$,
and $(X\phi)'(t_0) = -\frac{i}{\hbar}X(\widehat{H}\phi(t_0))$, then
$$\frac{d}{dt}\langle X \rangle_{\phi(t)}\Big|_{t=t_0}
  = \mathrm{Re}\!\left(-\frac{i}{\hbar}\langle \phi(t_0),
    [X, \widehat{H}]\phi(t_0)\rangle\right).$$ -/
theorem hasDerivAt_ehrenfest {φ : ℝ → H} {H_ptr X : H →ₗ[ℂ] H} {ħ t₀ : ℝ}
    (hH : H_ptr.IsSymmetric)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • H_ptr (φ t₀)) t₀)
    (hX_deriv : HasDerivAt (fun t ↦ X (φ t)) ((-Complex.I / (ħ : ℂ)) • X (H_ptr (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ expectationValue X (φ t))
      ((-Complex.I / (ħ : ℂ) * ⟪φ t₀, commutatorOp X H_ptr (φ t₀)⟫_ℂ).re) t₀ := by
  let c : ℂ := -Complex.I / (ħ : ℂ)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (HasDerivAt.inner ℂ hφ_deriv hX_deriv)
  have hfn : (Complex.reCLM ∘ fun t ↦ ⟪φ t, X (φ t)⟫_ℂ) = fun t ↦ expectationValue X (φ t) := by
    ext t; simp [Complex.reCLM_apply, expectationValue_apply]
  rw [hfn] at hre
  convert hre using 1
  have hstarc : star c = -c := by simp [c, neg_div]
  rw [Complex.reCLM_apply, inner_smul_right, inner_smul_left, starRingEnd_apply, hstarc,
    hH (φ t₀) (X (φ t₀))]
  congr 1; simp only [commutatorOp_apply, inner_sub_right]; ring

/-- Bounded-operator specialization of `hasDerivAt_ehrenfest`. -/
theorem hasDerivAt_ehrenfest_continuous {φ : ℝ → H} {H_ptr : H →ₗ[ℂ] H}
    (X : H →L[ℂ] H) {ħ t₀ : ℝ} (hH : H_ptr.IsSymmetric)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • H_ptr (φ t₀)) t₀) :
    HasDerivAt (fun t ↦ expectationValue (X : H →ₗ[ℂ] H) (φ t))
      ((-Complex.I / (ħ : ℂ) *
        ⟪φ t₀, commutatorOp (X : H →ₗ[ℂ] H) H_ptr (φ t₀)⟫_ℂ).re) t₀ := by
  have hX_deriv : HasDerivAt (fun t ↦ (X : H →ₗ[ℂ] H) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (X : H →ₗ[ℂ] H) (H_ptr (φ t₀))) t₀ := by
    simpa [Function.comp_def, map_smul] using
      (X.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t₀ hφ_deriv
  exact hasDerivAt_ehrenfest hH hφ_deriv hX_deriv

private lemma neg_I_div_mul_I_mul_div {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    (-Complex.I / (ħ : ℂ)) * (Complex.I * (ħ : ℂ) / (m : ℂ)) = ((1 / m : ℝ) : ℂ) := by
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  rw [Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hħc, hmc]; ring_nf; simp

/-- Time derivative of mean pointer position:
$\frac{d\langle q \rangle_\phi}{dt} = \frac{1}{m}\langle p \rangle_\phi$. -/
theorem hasDerivAt_expectationValue_q {φ : ℝ → H} {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ expectationValue q (φ t)) ((1 / m) * expectationValue p (φ t₀)) t₀ := by
  have heh := hasDerivAt_ehrenfest (isSymmetric_pointerHamiltonian m hp hV) hφ_deriv hq_deriv
  convert heh using 1
  rw [commutatorOp_q_pointerHamiltonian hm hCCR hVq, LinearMap.smul_apply, inner_smul_right,
    ← mul_assoc, neg_I_div_mul_I_mul_div hm hħ, Complex.re_ofReal_mul, expectationValue_apply]

/-- Time derivative of squared mean position (`Eq. (6)`):
$2\langle q \rangle_\phi \langle p \rangle_\phi = m \frac{d(\langle q \rangle_\phi)^2}{dt}$. -/
theorem hasDerivAt_expectationValue_q_sq_eq {φ : ℝ → H} {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ expectationValue q (φ t) ^ 2)
      ((2 / m) * expectationValue q (φ t₀) * expectationValue p (φ t₀)) t₀ := by
  have hpow := (hasDerivAt_expectationValue_q hm hħ hp hV hCCR hVq hφ_deriv hq_deriv).pow 2
  convert hpow using 1; ring

/-- Time derivative of the uncentered second moment of position (`Eq. (5)`):
$\langle \{q, p\} \rangle_\phi = m \frac{d\langle q^2 \rangle_\phi}{dt}$. -/
theorem hasDerivAt_expectationValue_qSq {φ : ℝ → H} {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq2_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ expectationValue (q ^ 2) (φ t))
      ((1 / m) * expectationValue (anticommutatorOp q p) (φ t₀)) t₀ := by
  have heh := hasDerivAt_ehrenfest (isSymmetric_pointerHamiltonian m hp hV) hφ_deriv hq2_deriv
  convert heh using 1
  rw [commutatorOp_qSq_pointerHamiltonian hm hCCR hVq, LinearMap.smul_apply, inner_smul_right,
    ← mul_assoc, neg_I_div_mul_I_mul_div hm hħ, Complex.re_ofReal_mul, expectationValue_apply]

/-- Time derivative of the initial pointer position variance:
$m \frac{d\Delta_\phi^2 q}{dt} = \langle \{q, p\} \rangle_\phi -
2\langle q \rangle_\phi \langle p \rangle_\phi$. -/
theorem hasDerivAt_variance_q {φ : ℝ → H} (hφ_norm : ∀ t, IsNormalizedState (φ t))
    {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hq : q.IsSymmetric) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq2_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ variance q (φ t))
      ((1 / m) * (expectationValue (anticommutatorOp q p) (φ t₀) -
        2 * expectationValue q (φ t₀) * expectationValue p (φ t₀))) t₀ := by
  have hsub :=
    (hasDerivAt_expectationValue_qSq hm hħ hp hV hCCR hVq hφ_deriv hq2_deriv).sub
      (hasDerivAt_expectationValue_q_sq_eq hm hħ hp hV hCCR hVq hφ_deriv hq_deriv)
  have hfn : ((fun t ↦ expectationValue (q ^ 2) (φ t)) -
      fun t ↦ expectationValue q (φ t) ^ 2) = fun t ↦ variance q (φ t) := by
    ext t
    rw [Pi.sub_apply, (hφ_norm t).variance_eq_expectationValue_comp_self_sub_sq hq,
      ← end_sq_eq_comp]
  rw [hfn] at hsub
  convert hsub using 1; ring

/-- **Jozsa's mean pointer position shift (`Eq. (2)`)**: combining `Eq. (4)` (`M = q`) with the
CCR $[q, p] = i\hbar$ and Eqs. `(5)–(6)` yields
$$\frac{d}{d\gamma}\langle q \rangle_{\Psi(\gamma)}^{\mathrm{norm}}\Big|_{\gamma=0}
  = \mathrm{Re} A_w + \frac{\mathrm{Im} A_w}{\hbar}\left(m\frac{d\Delta_\phi^2 q}{dt}\right).$$ -/
theorem hasDerivAt_postSelectedExpectation_position {φ : ℝ → H}
    (hφ_norm : ∀ t, IsNormalizedState (φ t))
    {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hq : q.IsSymmetric) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_t_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq2_t_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀)
    {dΔq2dt : ℝ} (hdΔq2dt : HasDerivAt (fun t ↦ variance q (φ t)) dΔq2dt t₀)
    {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → H} (hΨ0 : Ψ 0 = z • φ t₀)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p (φ t₀)) 0)
    (hq_γ_deriv : HasDerivAt (fun γ ↦ q (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • q (p (φ t₀))) 0) :
    HasDerivAt (fun γ ↦ postSelectedExpectation q (Ψ γ))
      (A_w.re + (A_w.im / ħ) * (m * dΔq2dt)) 0 := by
  have hj := hasDerivAt_postSelectedExpectation (hφ_norm t₀) hq hp hħ hz hΨ0 hΨderiv hq_γ_deriv
  have hcomm_im : (⟪φ t₀, commutatorOp q p (φ t₀)⟫_ℂ).im = ħ := by
    rw [hCCR, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      (hφ_norm t₀).inner_self_eq_one, mul_one, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have huniq := hdΔq2dt.unique
    (hasDerivAt_variance_q hφ_norm hm hħ hq hp hV hCCR hVq hφ_deriv hq_t_deriv hq2_t_deriv)
  convert hj using 1
  rw [hcomm_im, huniq]; field_simp [hm, hħ]

/-- Time derivative of the third moment of position (`L407–413`):
$\frac{d\langle q^3 \rangle_\phi}{dt} = \frac{3}{2m}\langle \{q^2, p\} \rangle_\phi$. -/
theorem hasDerivAt_expectationValue_qCube {φ : ℝ → H} {q p V : H →ₗ[ℂ] H} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq3_deriv : HasDerivAt (fun t ↦ (q ^ 3) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 3) (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ expectationValue (q ^ 3) (φ t))
      ((3 / (2 * m)) * expectationValue (anticommutatorOp (q ^ 2) p) (φ t₀)) t₀ := by
  have heh := hasDerivAt_ehrenfest (isSymmetric_pointerHamiltonian m hp hV) hφ_deriv hq3_deriv
  convert heh using 1
  have hcoeff : (-Complex.I / (ħ : ℂ)) * (3 * Complex.I * (ħ : ℂ) / (2 * (m : ℂ))) =
      ((3 / (2 * m) : ℝ) : ℂ) := by
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    push_cast; field_simp [hħc, hmc]; ring_nf; simp
  rw [commutatorOp_qCube_pointerHamiltonian hm hCCR hVq, LinearMap.smul_apply, inner_smul_right,
    ← mul_assoc, hcoeff, Complex.re_ofReal_mul, expectationValue_apply]

end Ehrenfest

section GeneralVariance

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex coefficient $\mathcal{F}(\widehat{M}) =
\langle \phi | [\widehat{M}^2, \widehat{p}] | \phi \rangle -
2 \langle \phi | \widehat{M} | \phi \rangle \langle \phi | [\widehat{M}, \widehat{p}] | \phi
\rangle$ appearing in the $\mathrm{Re} A_w$ term of `Eq. (7)`. -/
noncomputable def mathcalF (M p : H →ₗ[ℂ] H) (φ : H) : ℂ :=
  ⟪φ, commutatorOp (M ∘ₗ M) p φ⟫_ℂ - 2 * (expectationValue M φ : ℂ) * ⟪φ, commutatorOp M p φ⟫_ℂ

/-- Function-level definitional expansion of `mathcalF`. -/
lemma mathcalF_def :
    (mathcalF : (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → H → ℂ) = fun M p φ ↦
      ⟪φ, commutatorOp (M ∘ₗ M) p φ⟫_ℂ -
        2 * (expectationValue M φ : ℂ) * ⟪φ, commutatorOp M p φ⟫_ℂ := by rfl

/-- Evaluation lemma for `mathcalF`. -/
@[simp, grind =]
lemma mathcalF_apply (M p : H →ₗ[ℂ] H) (φ : H) :
    mathcalF M p φ =
      ⟪φ, commutatorOp (M ∘ₗ M) p φ⟫_ℂ -
        2 * (expectationValue M φ : ℂ) * ⟪φ, commutatorOp M p φ⟫_ℂ := by rfl

/-- The real coefficient $\mathcal{G}(\widehat{M})$ appearing in the $\mathrm{Im} A_w$ term of
`Eq. (7)` (`Eq. (8)`):
$$\mathcal{G}(\widehat{M}) = \langle \{\widehat{M}^2, \widehat{p}\} \rangle_\phi -
2\langle \widehat{M} \rangle_\phi \langle \{\widehat{M}, \widehat{p}\} \rangle_\phi -
2\langle \widehat{p} \rangle_\phi (\Delta_\phi^2 M - \langle \widehat{M} \rangle_\phi^2).$$ -/
noncomputable def mathcalG (M p : H →ₗ[ℂ] H) (φ : H) : ℝ :=
  expectationValue (anticommutatorOp (M ∘ₗ M) p) φ -
    2 * expectationValue M φ * expectationValue (anticommutatorOp M p) φ -
    2 * expectationValue p φ * (variance M φ - expectationValue M φ ^ 2)

/-- Function-level definitional expansion of `mathcalG`. -/
lemma mathcalG_def :
    (mathcalG : (H →ₗ[ℂ] H) → (H →ₗ[ℂ] H) → H → ℝ) = fun M p φ ↦
      expectationValue (anticommutatorOp (M ∘ₗ M) p) φ -
        2 * expectationValue M φ * expectationValue (anticommutatorOp M p) φ -
        2 * expectationValue p φ * (variance M φ - expectationValue M φ ^ 2) := by rfl

/-- Evaluation lemma for `mathcalG`. -/
@[simp, grind =]
lemma mathcalG_apply (M p : H →ₗ[ℂ] H) (φ : H) :
    mathcalG M p φ =
      expectationValue (anticommutatorOp (M ∘ₗ M) p) φ -
        2 * expectationValue M φ * expectationValue (anticommutatorOp M p) φ -
        2 * expectationValue p φ * (variance M φ - expectationValue M φ ^ 2) := by rfl

/-- For symmetric observables $M$ and $p$, $\mathcal{F}(\widehat{M})$ is purely imaginary. -/
lemma mathcalF_re_eq_zero {M p : H →ₗ[ℂ] H} (hM : M.IsSymmetric) (hp : p.IsSymmetric)
    (φ : H) : (mathcalF M p φ).re = 0 := by
  have h1 := re_inner_commutatorOp_eq_zero (isSymmetric_comp_self hM) hp φ
  have h2 := re_inner_commutatorOp_eq_zero hM hp φ
  have hc : (2 * (expectationValue M φ : ℂ)).im = 0 := by simp
  rw [mathcalF_apply, Complex.sub_re, h1, Complex.mul_re, hc, h2]; ring

/-- Equivalence between $-i\,\mathcal{F}(\widehat{M})$ and the real scalar
$\mathrm{Im}\,\mathcal{F}(\widehat{M})$ for symmetric $M$ and $p$. -/
lemma neg_I_mul_mathcalF_eq_im {M p : H →ₗ[ℂ] H} (hM : M.IsSymmetric) (hp : p.IsSymmetric)
    (φ : H) : -Complex.I * mathcalF M p φ = ((mathcalF M p φ).im : ℂ) := by
  have hre := mathcalF_re_eq_zero hM hp φ
  apply Complex.ext
  · rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re]; ring
  · rw [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_im, hre]; ring

/-- **General First-Order Pointer Variance Theorem (`Eq. (7)`, Sec. 3)**:
under the hypotheses of Jozsa's mean-value theorem for both $M$ and $M^2$, the normalized
post-selected variance $\gamma \mapsto \Delta_{\Psi(\gamma)}^2 M$ has derivative at $\gamma = 0$
equal to
$$\frac{\mathrm{Re} A_w}{\hbar}\mathrm{Im}\,\mathcal{F}(\widehat{M}) +
\frac{\mathrm{Im} A_w}{\hbar}\mathcal{G}(\widehat{M}).$$ -/
theorem hasDerivAt_postSelectedVariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {M p : E →ₗ[ℂ] E} (hM : M.IsSymmetric) (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hMderiv : HasDerivAt (fun γ ↦ M (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • M (p φ)) 0)
    (hM2deriv : HasDerivAt (fun γ ↦ (M ∘ₗ M) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (M ∘ₗ M) (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance M (Ψ γ))
      ((A_w.re / ħ) * (mathcalF M p φ).im + (A_w.im / ħ) * mathcalG M p φ) 0 := by
  have hΨ_ne0 : Ψ 0 ≠ 0 := by rw [hΨ0]; exact smul_ne_zero hz hφ.ne_zero
  have heq : (fun γ ↦ postSelectedVariance M (Ψ γ)) =ᶠ[nhds 0]
      fun γ ↦ postSelectedExpectation (M ∘ₗ M) (Ψ γ) - postSelectedExpectation M (Ψ γ) ^ 2 :=
    (hΨderiv.continuousAt.eventually_ne hΨ_ne0).mono fun γ hγ ↦
      postSelectedVariance_eq_expectation_sq_sub hM hγ
  have hM2 := hasDerivAt_postSelectedExpectation hφ (isSymmetric_comp_self hM) hp hħ hz hΨ0
    hΨderiv hM2deriv
  have hM1 := hasDerivAt_postSelectedExpectation hφ hM hp hħ hz hΨ0 hΨderiv hMderiv
  have h0val : postSelectedExpectation M (Ψ 0) = expectationValue M φ := by
    rw [hΨ0, postSelectedExpectation_smul M hz,
      postSelectedExpectation_of_isNormalizedState M hφ]
  have hdiff := (hM2.sub (hM1.pow 2)).congr_of_eventuallyEq heq
  convert hdiff using 1
  have hFim : (mathcalF M p φ).im =
      (⟪φ, commutatorOp (M ∘ₗ M) p φ⟫_ℂ).im -
        2 * expectationValue M φ * (⟪φ, commutatorOp M p φ⟫_ℂ).im := by
    rw [mathcalF_apply, Complex.sub_im, Complex.mul_im, Complex.mul_im]; simp
  have hvar := hφ.variance_eq_expectationValue_comp_self_sub_sq hM
  rw [h0val, hFim, mathcalG_apply, hvar]; ring

/-- Bounded-operator specialization of `hasDerivAt_postSelectedVariance` (`Eq. (7)`). -/
theorem hasDerivAt_postSelectedVariance_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {M : E →L[ℂ] E} (hM : (M : E →ₗ[ℂ] E).IsSymmetric)
    {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance (M : E →ₗ[ℂ] E) (Ψ γ))
      ((A_w.re / ħ) * (mathcalF (M : E →ₗ[ℂ] E) p φ).im +
        (A_w.im / ħ) * mathcalG (M : E →ₗ[ℂ] E) p φ) 0 := by
  have hMderiv : HasDerivAt (fun γ ↦ (M : E →ₗ[ℂ] E) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (M : E →ₗ[ℂ] E) (p φ)) 0 := by
    simpa [Function.comp_def, map_smul] using
      (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hΨderiv
  have hM2deriv : HasDerivAt (fun γ ↦ ((M : E →ₗ[ℂ] E) ∘ₗ (M : E →ₗ[ℂ] E)) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) •
        ((M : E →ₗ[ℂ] E) ∘ₗ (M : E →ₗ[ℂ] E)) (p φ)) 0 := by
    simpa [Function.comp_def, map_smul] using
      ((M * M).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hΨderiv
  exact hasDerivAt_postSelectedVariance hφ hM hp hħ hz hΨ0 hΨderiv hMderiv hM2deriv

/-- Algebraic derivation of `Eq. (7)` from `Eq. (4)` (`L339–348`): subtracting the square of the
first-order `Eq. (4)` expansion for $M$ from that for $M^2$ isolates the
linear-in-$(\gamma/\hbar)$ terms $-i(\gamma/\hbar)\mathrm{Re}A_w\,\mathcal{F}(\widehat{M}) +
(\gamma/\hbar)\mathrm{Im}A_w\,\mathcal{G}(\widehat{M})$ plus the second-order remainder. -/
theorem firstOrderVariance_eq_of_eq4 {φ : H} (hφ : IsNormalizedState φ)
    {M p : H →ₗ[ℂ] H} (hM : M.IsSymmetric) (γ ħ : ℝ) (A_w : ℂ) :
    let step : (H →ₗ[ℂ] H) → ℂ := fun T ↦
      -Complex.I * ((γ : ℂ) / (ħ : ℂ)) * (A_w.re : ℂ) * ⟪φ, commutatorOp T p φ⟫_ℂ +
        ((γ : ℂ) / (ħ : ℂ)) * (A_w.im : ℂ) *
          ((expectationValue (anticommutatorOp T p) φ -
            2 * expectationValue T φ * expectationValue p φ : ℝ) : ℂ)
    ((expectationValue (M ∘ₗ M) φ : ℂ) + step (M ∘ₗ M)) -
        ((expectationValue M φ : ℂ) + step M) ^ 2 =
      (variance M φ : ℂ) -
        Complex.I * ((γ : ℂ) / (ħ : ℂ)) * (A_w.re : ℂ) * mathcalF M p φ +
        ((γ : ℂ) / (ħ : ℂ)) * (A_w.im : ℂ) * (mathcalG M p φ : ℂ) -
        step M ^ 2 := by
  intro step
  have hvar := hφ.variance_eq_expectationValue_comp_self_sub_sq hM
  dsimp only [step]; rw [mathcalF_apply, mathcalG_apply, hvar]; push_cast; ring

/-- Vanishing of $\mathcal{F}(\widehat{q})$ under the CCR $[q, p] = i\hbar$. -/
lemma mathcalF_position_eq_zero {φ : H} (hφ : IsNormalizedState φ)
    {q p : H →ₗ[ℂ] H} (hq : q.IsSymmetric) {ħ : ℝ}
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id) :
    mathcalF q p φ = 0 := by
  rw [mathcalF_apply, commutatorOp_comp_self_left_of_ccr hCCR, hCCR, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, inner_smul_right,
    hφ.inner_self_eq_one, coe_expectationValue_of_isSymmetric hq φ]
  ring

/-- Vanishing of $\mathcal{F}(\widehat{p})$: momentum commutes with itself and with $p^2$. -/
lemma mathcalF_momentum_eq_zero (p : H →ₗ[ℂ] H) (φ : H) : mathcalF p p φ = 0 := by
  have hpp : commutatorOp (p ∘ₗ p) p = 0 := by
    rw [commutatorOp_comp_left, commutatorOp_self, LinearMap.comp_zero, LinearMap.zero_comp,
      add_zero]
  rw [mathcalF_apply, hpp, commutatorOp_self, LinearMap.zero_apply, inner_zero_right]; ring

/-- First-order pointer position variance (`Eq. (9)` for $M = q$): independent of
$\mathrm{Re} A_w$. -/
theorem hasDerivAt_postSelectedVariance_position {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {q p : E →ₗ[ℂ] E} (hq : q.IsSymmetric) (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E} (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hqderiv : HasDerivAt (fun γ ↦ q (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • q (p φ)) 0)
    (hq2deriv : HasDerivAt (fun γ ↦ (q ∘ₗ q) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (q ∘ₗ q) (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance q (Ψ γ)) ((A_w.im / ħ) * mathcalG q p φ) 0 := by
  have hv := hasDerivAt_postSelectedVariance hφ hq hp hħ hz hΨ0 hΨderiv hqderiv hq2deriv
  rwa [mathcalF_position_eq_zero hφ hq hCCR, Complex.zero_im, mul_zero, zero_add] at hv

/-- First-order pointer momentum variance (`Eq. (9)` for $M = p$): independent of
$\mathrm{Re} A_w$. -/
theorem hasDerivAt_postSelectedVariance_momentum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E} (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hpderiv : HasDerivAt (fun γ ↦ p (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • p (p φ)) 0)
    (hp2deriv : HasDerivAt (fun γ ↦ (p ∘ₗ p) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (p ∘ₗ p) (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance p (Ψ γ)) ((A_w.im / ħ) * mathcalG p p φ) 0 := by
  have hv := hasDerivAt_postSelectedVariance hφ hp hp hħ hz hΨ0 hΨderiv hpderiv hp2deriv
  rwa [mathcalF_momentum_eq_zero p φ, Complex.zero_im, mul_zero, zero_add] at hv

end GeneralVariance

section ThirdCentralMoments

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The third central moment $m_3 = \langle \phi | (\widehat{M} - \langle M \rangle_\phi
\mathrm{id})^3 | \phi \rangle$ of an observable $M$ in state $\phi$. -/
noncomputable def thirdCentralMoment (M : H →ₗ[ℂ] H) (φ : H) : ℝ :=
  expectationValue ((deviationOp M φ) ^ 3) φ

/-- Function-level definitional expansion of `thirdCentralMoment`. -/
lemma thirdCentralMoment_def :
    (thirdCentralMoment : (H →ₗ[ℂ] H) → H → ℝ) = fun M φ ↦
      expectationValue ((deviationOp M φ) ^ 3) φ := by rfl

/-- Evaluation lemma for `thirdCentralMoment`. -/
@[simp, grind =]
lemma thirdCentralMoment_apply (M : H →ₗ[ℂ] H) (φ : H) :
    thirdCentralMoment M φ = expectationValue ((deviationOp M φ) ^ 3) φ := by rfl

/-- Moment expansion of the third central moment in any normalized state $\phi$:
$$m_3 = \langle M^3 \rangle_\phi - 3 \langle M \rangle_\phi \langle M^2 \rangle_\phi +
2 \langle M \rangle_\phi^3.$$ -/
theorem thirdCentralMoment_eq_expanded (M : H →ₗ[ℂ] H) {φ : H} (hφ : IsNormalizedState φ) :
    thirdCentralMoment M φ =
      expectationValue (M ^ 3) φ - 3 * expectationValue M φ * expectationValue (M ^ 2) φ +
        2 * expectationValue M φ ^ 3 := by
  let μ : ℝ := expectationValue M φ
  have hpow : (deviationOp M φ) ^ 3 =
      M ^ 3 - (3 * μ : ℝ) • (M ^ 2) + (3 * μ ^ 2 : ℝ) • M - (μ ^ 3 : ℝ) • LinearMap.id := by
    ext x
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, deviationOp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_sub, smul_smul, ← Complex.coe_smul]
    push_cast; module
  rw [thirdCentralMoment_apply, hpow, expectationValue_sub, expectationValue_add,
    expectationValue_sub, expectationValue_smul, expectationValue_smul, expectationValue_smul,
    hφ.expectationValue_id]
  dsimp only [μ]; ring

/-- Momentum specialization of $\mathcal{G}$ (`L434–438`): for symmetric $p$ and normalized
$\phi$, $\mathcal{G}(\widehat{p}) = 2 p_3$. -/
theorem mathcalG_momentum_eq_two_mul_thirdCentralMoment {p : H →ₗ[ℂ] H} (hp : p.IsSymmetric)
    {φ : H} (hφ : IsNormalizedState φ) :
    mathcalG p p φ = 2 * thirdCentralMoment p φ := by
  have hp3 : anticommutatorOp (p ∘ₗ p) p = (2 : ℝ) • (p ^ 3) := by
    ext x; simp [anticommutatorOp_apply, end_pow_succ_eq_comp p 2, end_sq_eq_comp p, two_smul]
  have hp2 : anticommutatorOp p p = (2 : ℝ) • (p ^ 2) := by
    ext x; simp [anticommutatorOp_apply, end_sq_eq_comp p, two_smul]
  rw [mathcalG_apply, hp3, hp2, expectationValue_smul, expectationValue_smul,
    hφ.variance_eq_expectationValue_comp_self_sub_sq hp, ← end_sq_eq_comp p,
    thirdCentralMoment_eq_expanded p hφ]
  ring

/-- First-order post-selected momentum variance in terms of the third central moment $p_3$
(`L445–448`):
$$\frac{d}{d\gamma}\Delta_{\Psi(\gamma)}^2 p\Big|_{\gamma=0} =
\frac{2}{\hbar}\,\mathrm{Im} A_w\, p_3.$$ -/
theorem hasDerivAt_postSelectedVariance_momentum_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E} (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hpderiv : HasDerivAt (fun γ ↦ p (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • p (p φ)) 0)
    (hp2deriv : HasDerivAt (fun γ ↦ (p ∘ₗ p) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (p ∘ₗ p) (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance p (Ψ γ))
      ((2 / ħ) * A_w.im * thirdCentralMoment p φ) 0 := by
  have hv := hasDerivAt_postSelectedVariance_momentum hφ hp hħ hz hΨ0 hΨderiv hpderiv hp2deriv
  rw [mathcalG_momentum_eq_two_mul_thirdCentralMoment hp hφ] at hv
  convert hv using 1; ring

/-- Time derivative of the third central moment of position $q_3$ prior to $t_0$ (`L417–420`):
$$\frac{dq_3}{dt} = \frac{3}{2m}\mathcal{G}(\widehat{q}).$$ -/
theorem hasDerivAt_thirdCentralMoment_q {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : ℝ → E} (hφ_norm : ∀ t, IsNormalizedState (φ t))
    {q p V : E →ₗ[ℂ] E} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hq : q.IsSymmetric) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq2_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq3_deriv : HasDerivAt (fun t ↦ (q ^ 3) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 3) (pointerHamiltonian m p V (φ t₀))) t₀) :
    HasDerivAt (fun t ↦ thirdCentralMoment q (φ t))
      ((3 / (2 * m)) * mathcalG q p (φ t₀)) t₀ := by
  have hd1 := hasDerivAt_expectationValue_q hm hħ hp hV hCCR hVq hφ_deriv hq_deriv
  have hd2 := hasDerivAt_expectationValue_qSq hm hħ hp hV hCCR hVq hφ_deriv hq2_deriv
  have hd3 := hasDerivAt_expectationValue_qCube hm hħ hp hV hCCR hVq hφ_deriv hq3_deriv
  have hcomb := (hd3.sub ((hd1.const_mul (3 : ℝ)).mul hd2)).add ((hd1.pow 3).const_mul (2 : ℝ))
  have hfn : (((fun t ↦ expectationValue (q ^ 3) (φ t)) -
      (fun y ↦ 3 * expectationValue q (φ y)) * fun t ↦ expectationValue (q ^ 2) (φ t)) +
      fun y ↦ 2 * ((fun t ↦ expectationValue q (φ t)) ^ 3) y) =
      fun t ↦ thirdCentralMoment q (φ t) := by
    ext t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    exact (thirdCentralMoment_eq_expanded q (hφ_norm t)).symm
  rw [hfn] at hcomb
  convert hcomb using 1
  rw [mathcalG_apply, (hφ_norm t₀).variance_eq_expectationValue_comp_self_sub_sq hq,
    ← end_sq_eq_comp q]
  ring

/-- Expression of $\mathcal{G}(\widehat{q})$ in terms of $dq_3/dt$ (`L419`):
$\mathcal{G}(\widehat{q}) = \frac{2m}{3}\frac{dq_3}{dt}$. -/
theorem mathcalG_position_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : ℝ → E} (hφ_norm : ∀ t, IsNormalizedState (φ t))
    {q p V : E →ₗ[ℂ] E} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hq : q.IsSymmetric) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq2_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq3_deriv : HasDerivAt (fun t ↦ (q ^ 3) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 3) (pointerHamiltonian m p V (φ t₀))) t₀)
    {dq3dt : ℝ} (hdq3dt : HasDerivAt (fun t ↦ thirdCentralMoment q (φ t)) dq3dt t₀) :
    mathcalG q p (φ t₀) = (2 * m / 3) * dq3dt := by
  have huniq := hdq3dt.unique (hasDerivAt_thirdCentralMoment_q hφ_norm hm hħ hq hp hV hCCR hVq
    hφ_deriv hq_deriv hq2_deriv hq3_deriv)
  rw [huniq]; field_simp [hm]

/-- First-order post-selected position variance in terms of $dq_3/dt$ (`L423–424`):
$$\frac{d}{d\gamma}\Delta_{\Psi(\gamma)}^2 q\Big|_{\gamma=0} =
\frac{2m}{3\hbar}\,\mathrm{Im} A_w \left(\frac{dq_3}{dt}\right).$$ -/
theorem hasDerivAt_postSelectedVariance_position_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : ℝ → E} (hφ_norm : ∀ t, IsNormalizedState (φ t))
    {q p V : E →ₗ[ℂ] E} {m ħ t₀ : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hq : q.IsSymmetric) (hp : p.IsSymmetric) (hV : V.IsSymmetric)
    (hCCR : commutatorOp q p = (Complex.I * (ħ : ℂ)) • LinearMap.id)
    (hVq : commutatorOp q V = 0)
    (hφ_deriv : HasDerivAt φ ((-Complex.I / (ħ : ℂ)) • pointerHamiltonian m p V (φ t₀)) t₀)
    (hq_t_deriv : HasDerivAt (fun t ↦ q (φ t))
      ((-Complex.I / (ħ : ℂ)) • q (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq2_t_deriv : HasDerivAt (fun t ↦ (q ^ 2) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 2) (pointerHamiltonian m p V (φ t₀))) t₀)
    (hq3_t_deriv : HasDerivAt (fun t ↦ (q ^ 3) (φ t))
      ((-Complex.I / (ħ : ℂ)) • (q ^ 3) (pointerHamiltonian m p V (φ t₀))) t₀)
    {dq3dt : ℝ} (hdq3dt : HasDerivAt (fun t ↦ thirdCentralMoment q (φ t)) dq3dt t₀)
    {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E} (hΨ0 : Ψ 0 = z • φ t₀)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p (φ t₀)) 0)
    (hq_γ_deriv : HasDerivAt (fun γ ↦ q (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • q (p (φ t₀))) 0)
    (hq2_γ_deriv : HasDerivAt (fun γ ↦ (q ∘ₗ q) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (q ∘ₗ q) (p (φ t₀))) 0) :
    HasDerivAt (fun γ ↦ postSelectedVariance q (Ψ γ))
      ((2 * m / (3 * ħ)) * A_w.im * dq3dt) 0 := by
  have hv := hasDerivAt_postSelectedVariance_position (hφ_norm t₀) hq hp hħ hCCR hz hΨ0
    hΨderiv hq_γ_deriv hq2_γ_deriv
  rw [mathcalG_position_eq_of_hasDerivAt hφ_norm hm hħ hq hp hV hCCR hVq hφ_deriv hq_t_deriv
    hq2_t_deriv hq3_t_deriv hdq3dt] at hv
  convert hv using 1; ring

end ThirdCentralMoments

end Papers.arxiv_1104_3639
