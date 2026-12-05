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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Variance Control and Measurement Sensitivities for Weak Value Pointers

Formalizes Sections 3 and 4 of Parks and Gray, *Variance Control in Weak Value Measurement
Pointers* (`arXiv:1104.3639v1`, Phys. Rev. A 84, 012116 (2011)) under standard Lean axioms.

## Main declarations

1. **First-order variances and control inequalities**:
   `firstOrderPosVariance`, `firstOrderMomVariance`,
   `variance_add_mul_deriv_eq_firstOrderPosVariance`,
   `variance_add_mul_deriv_eq_firstOrderMomVariance`, `firstOrderPosVariance_pos_and_le_iff`,
   and `firstOrderMomVariance_pos_and_le_iff`.
2. **First-order means and measurement sensitivities**:
   `firstOrderMeanPos`, `firstOrderMeanMom`, `sensSqQRe`, `sensSqQIm`, `sensSqPIm`, `sensSqQRe_eq`,
   `sensSqQIm_eq`, `sensSqPIm_eq`, and the derivative-quotient equivalences `*_eq_div_deriv_sq`.
3. **Sensitivity properties `(i)–(iii)`**:
   vanishing of the control term (`*_of_dq3dt_zero`, `*_of_p3_zero`, `*_of_imAw_zero`), strict
   increase in accuracy with increasing $\gamma$ (`*_strictAnti_in_gamma`), and arbitrary
   sensitivity reduction (`sensSqQ_arbitrary_reduction`, `sensSqP_arbitrary_reduction`).
4. **Mass-dependence analysis**:
   `claim_iv_counterexample_fixed_rates`, `sensSqQRe_strictAnti_in_mass_of_neg`,
   `sensSqQRe_lt_iff_of_mass_lt`, `sensSq_mass_invariant_of_fixed_state`, and
   `sensSqQIm_strictAnti_in_mass`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1104.3639v1`): `Eqs. (11)–(12)`
(`L451–473`) and Section 4 (`Eqs. (13)–(15)` and properties `(i)–(iv)` at `L474–541`).

## Formalization notes

1. `Eq. (15)` (`L528`): typographical subscript $A_3$ is normalized to $A_w$ in `sensSqPIm` and
   `sensSqPIm_eq`.
2. `Claim (iv)` (`L516–518`): refuted at fixed $dq_3/dt$ in the variance-reduction regime
   (`claim_iv_counterexample_fixed_rates`, `sensSqQRe_strictAnti_in_mass_of_neg`), with sharp
   characterizations `sensSqQRe_lt_iff_of_mass_lt`, `sensSq_mass_invariant_of_fixed_state`, and
   `sensSqQIm_strictAnti_in_mass`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1104_3639

open QuantumInformation

section VarianceControl

/-- First-order post-selected position variance:
$\Delta_\Psi^2 q = \Delta_\phi^2 q + \frac{2\gamma m}{3\hbar}\,\mathrm{Im} A_w (dq_3/dt)$. -/
noncomputable def firstOrderPosVariance (Δ2q γ m ħ imAw dq3dt : ℝ) : ℝ :=
  Δ2q + (2 * γ * m / (3 * ħ)) * imAw * dq3dt

/-- Function-level definitional expansion of `firstOrderPosVariance`. -/
lemma firstOrderPosVariance_def :
    firstOrderPosVariance = fun Δ2q γ m ħ imAw dq3dt ↦
      Δ2q + (2 * γ * m / (3 * ħ)) * imAw * dq3dt := by rfl

/-- Evaluation lemma for `firstOrderPosVariance`. -/
@[simp, grind =]
lemma firstOrderPosVariance_apply (Δ2q γ m ħ imAw dq3dt : ℝ) :
    firstOrderPosVariance Δ2q γ m ħ imAw dq3dt =
      Δ2q + (2 * γ * m / (3 * ħ)) * imAw * dq3dt := by rfl

/-- First-order post-selected momentum variance:
$\Delta_\Psi^2 p = \Delta_\phi^2 p + 2(\gamma/\hbar)\,\mathrm{Im} A_w\, p_3$. -/
noncomputable def firstOrderMomVariance (Δ2p γ ħ imAw p3 : ℝ) : ℝ :=
  Δ2p + 2 * (γ / ħ) * imAw * p3

/-- Function-level definitional expansion of `firstOrderMomVariance`. -/
lemma firstOrderMomVariance_def :
    firstOrderMomVariance = fun Δ2p γ ħ imAw p3 ↦ Δ2p + 2 * (γ / ħ) * imAw * p3 := by rfl

/-- Evaluation lemma for `firstOrderMomVariance`. -/
@[simp, grind =]
lemma firstOrderMomVariance_apply (Δ2p γ ħ imAw p3 : ℝ) :
    firstOrderMomVariance Δ2p γ ħ imAw p3 = Δ2p + 2 * (γ / ħ) * imAw * p3 := by rfl

/-- Bridge from `hasDerivAt_postSelectedVariance_position_eq` to `firstOrderPosVariance`. -/
theorem variance_add_mul_deriv_eq_firstOrderPosVariance {E : Type*} [NormedAddCommGroup E]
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
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (q ∘ₗ q) (p (φ t₀))) 0)
    {dVarQ : ℝ} (hdVarQ : HasDerivAt (fun γ ↦ postSelectedVariance q (Ψ γ)) dVarQ 0) (γ : ℝ) :
    variance q (φ t₀) + γ * dVarQ =
      firstOrderPosVariance (variance q (φ t₀)) γ m ħ A_w.im dq3dt := by
  have huniq := hdVarQ.unique (hasDerivAt_postSelectedVariance_position_eq hφ_norm hm hħ hq hp hV
    hCCR hVq hφ_deriv hq_t_deriv hq2_t_deriv hq3_t_deriv hdq3dt hz hΨ0 hΨderiv hq_γ_deriv
    hq2_γ_deriv)
  rw [huniq, firstOrderPosVariance_apply]
  ring

/-- Bridge from `hasDerivAt_postSelectedVariance_momentum_eq` to `firstOrderMomVariance`. -/
theorem variance_add_mul_deriv_eq_firstOrderMomVariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E} (hφ : IsNormalizedState φ)
    {p : E →ₗ[ℂ] E} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → E} (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hpderiv : HasDerivAt (fun γ ↦ p (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • p (p φ)) 0)
    (hp2deriv : HasDerivAt (fun γ ↦ (p ∘ₗ p) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (p ∘ₗ p) (p φ)) 0)
    {dVarP : ℝ} (hdVarP : HasDerivAt (fun γ ↦ postSelectedVariance p (Ψ γ)) dVarP 0) (γ : ℝ) :
    variance p φ + γ * dVarP =
      firstOrderMomVariance (variance p φ) γ ħ A_w.im (thirdCentralMoment p φ) := by
  have huniq := hdVarP.unique (hasDerivAt_postSelectedVariance_momentum_eq hφ hp hħ hz hΨ0 hΨderiv
    hpderiv hp2deriv)
  rw [huniq, firstOrderMomVariance_apply]
  ring

/-- Fixed position skewness ($dq_3/dt = 0$) leaves the first-order position variance unchanged
(`L452–454`). -/
lemma firstOrderPosVariance_eq_of_dq3dt_zero (Δ2q γ m ħ imAw : ℝ) :
    firstOrderPosVariance Δ2q γ m ħ imAw 0 = Δ2q := by
  simp [firstOrderPosVariance_apply]

/-- A real weak value ($\mathrm{Im} A_w = 0$) leaves the first-order position variance
unchanged. -/
lemma firstOrderPosVariance_eq_of_imAw_zero (Δ2q γ m ħ dq3dt : ℝ) :
    firstOrderPosVariance Δ2q γ m ħ 0 dq3dt = Δ2q := by
  simp [firstOrderPosVariance_apply]

/-- Zero momentum third central moment ($p_3 = 0$) leaves the first-order momentum variance
unchanged. -/
lemma firstOrderMomVariance_eq_of_p3_zero (Δ2p γ ħ imAw : ℝ) :
    firstOrderMomVariance Δ2p γ ħ imAw 0 = Δ2p := by
  simp [firstOrderMomVariance_apply]

private lemma add_mul_pos_and_le_iff {a c x : ℝ} (hc : 0 < c) :
    (0 < a + c * x ∧ a + c * x ≤ a) ↔ (-c⁻¹ * a < x ∧ x ≤ 0) := by
  constructor
  · rintro ⟨hpos, hle⟩
    refine ⟨?_, nonpos_of_mul_nonpos_right (by linarith) hc⟩
    have hscaled := mul_lt_mul_of_pos_left (by linarith : -a < c * x) (inv_pos.mpr hc)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hscaled
    linarith
  · rintro ⟨hgt, hle⟩
    have hscaled := mul_lt_mul_of_pos_left hgt hc
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc.ne', neg_mul, one_mul] at hscaled
    exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hle]⟩

private lemma add_mul_pos_and_lt_iff {a c x : ℝ} (hc : 0 < c) :
    (0 < a + c * x ∧ a + c * x < a) ↔ (-c⁻¹ * a < x ∧ x < 0) := by
  constructor
  · rintro ⟨hpos, hlt⟩
    exact ⟨((add_mul_pos_and_le_iff hc).mp ⟨hpos, hlt.le⟩).1,
      neg_of_mul_neg_right (by linarith : c * x < 0) hc.le⟩
  · rintro ⟨hgt, hlt⟩
    exact ⟨((add_mul_pos_and_le_iff hc).mpr ⟨hgt, hlt.le⟩).1,
      by linarith [mul_neg_of_pos_of_neg hc hlt]⟩

/-- **Position variance control condition (`Eq. (11)`, L457–462)**: for $\gamma, m, \hbar > 0$,
$0 < \Delta_\Psi^2 q \le \Delta_\phi^2 q$ holds if and only if
$-\frac{3\hbar}{2\gamma m}\Delta_\phi^2 q < \mathrm{Im} A_w \frac{dq_3}{dt} \le 0$. -/
theorem firstOrderPosVariance_pos_and_le_iff {Δ2q γ m ħ imAw dq3dt : ℝ}
    (hγ : 0 < γ) (hm : 0 < m) (hħ : 0 < ħ) :
    (0 < firstOrderPosVariance Δ2q γ m ħ imAw dq3dt ∧
        firstOrderPosVariance Δ2q γ m ħ imAw dq3dt ≤ Δ2q) ↔
      (-(3 * ħ / (2 * γ * m)) * Δ2q < imAw * dq3dt ∧ imAw * dq3dt ≤ 0) := by
  have hc : 0 < 2 * γ * m / (3 * ħ) := by positivity
  have hinv : (2 * γ * m / (3 * ħ))⁻¹ = 3 * ħ / (2 * γ * m) := by field_simp
  rw [firstOrderPosVariance_apply, mul_assoc, add_mul_pos_and_le_iff hc, hinv]

/-- Strict position variance reduction characterization: for $\gamma, m, \hbar > 0$,
$0 < \Delta_\Psi^2 q < \Delta_\phi^2 q$ holds if and only if
$-\frac{3\hbar}{2\gamma m}\Delta_\phi^2 q < \mathrm{Im} A_w \frac{dq_3}{dt} < 0$. -/
theorem firstOrderPosVariance_pos_and_lt_iff {Δ2q γ m ħ imAw dq3dt : ℝ}
    (hγ : 0 < γ) (hm : 0 < m) (hħ : 0 < ħ) :
    (0 < firstOrderPosVariance Δ2q γ m ħ imAw dq3dt ∧
        firstOrderPosVariance Δ2q γ m ħ imAw dq3dt < Δ2q) ↔
      (-(3 * ħ / (2 * γ * m)) * Δ2q < imAw * dq3dt ∧ imAw * dq3dt < 0) := by
  have hc : 0 < 2 * γ * m / (3 * ħ) := by positivity
  have hinv : (2 * γ * m / (3 * ħ))⁻¹ = 3 * ħ / (2 * γ * m) := by field_simp
  rw [firstOrderPosVariance_apply, mul_assoc, add_mul_pos_and_lt_iff hc, hinv]

/-- **Momentum variance control condition (`Eq. (12)`, L465–468)**: for $\gamma, \hbar > 0$,
$0 < \Delta_\Psi^2 p \le \Delta_\phi^2 p$ holds if and only if
$-\frac{\hbar}{2\gamma}\Delta_\phi^2 p < \mathrm{Im} A_w\, p_3 \le 0$. -/
theorem firstOrderMomVariance_pos_and_le_iff {Δ2p γ ħ imAw p3 : ℝ}
    (hγ : 0 < γ) (hħ : 0 < ħ) :
    (0 < firstOrderMomVariance Δ2p γ ħ imAw p3 ∧
        firstOrderMomVariance Δ2p γ ħ imAw p3 ≤ Δ2p) ↔
      (-(ħ / (2 * γ)) * Δ2p < imAw * p3 ∧ imAw * p3 ≤ 0) := by
  have hc : 0 < 2 * (γ / ħ) := by positivity
  have hinv : (2 * (γ / ħ))⁻¹ = ħ / (2 * γ) := by field_simp
  rw [firstOrderMomVariance_apply, mul_assoc, add_mul_pos_and_le_iff hc, hinv]

/-- Strict momentum variance reduction characterization: for $\gamma, \hbar > 0$,
$0 < \Delta_\Psi^2 p < \Delta_\phi^2 p$ holds if and only if
$-\frac{\hbar}{2\gamma}\Delta_\phi^2 p < \mathrm{Im} A_w\, p_3 < 0$. -/
theorem firstOrderMomVariance_pos_and_lt_iff {Δ2p γ ħ imAw p3 : ℝ}
    (hγ : 0 < γ) (hħ : 0 < ħ) :
    (0 < firstOrderMomVariance Δ2p γ ħ imAw p3 ∧
        firstOrderMomVariance Δ2p γ ħ imAw p3 < Δ2p) ↔
      (-(ħ / (2 * γ)) * Δ2p < imAw * p3 ∧ imAw * p3 < 0) := by
  have hc : 0 < 2 * (γ / ħ) := by positivity
  have hinv : (2 * (γ / ħ))⁻¹ = ħ / (2 * γ) := by field_simp
  rw [firstOrderMomVariance_apply, mul_assoc, add_mul_pos_and_lt_iff hc, hinv]

end VarianceControl

section Sensitivities

/-- First-order post-selected mean pointer position (`Eq. (2)`):
$\langle q \rangle_\Psi = \langle q \rangle_\phi + \gamma \mathrm{Re} A_w +
\frac{\gamma}{\hbar}\mathrm{Im} A_w (m\,d\Delta_\phi^2 q/dt)$. -/
noncomputable def firstOrderMeanPos (qbar γ ħ reAw imAw m dΔ2qdt : ℝ) : ℝ :=
  qbar + γ * reAw + (γ / ħ) * imAw * (m * dΔ2qdt)

/-- Function-level definitional expansion of `firstOrderMeanPos`. -/
lemma firstOrderMeanPos_def :
    firstOrderMeanPos = fun qbar γ ħ reAw imAw m dΔ2qdt ↦
      qbar + γ * reAw + (γ / ħ) * imAw * (m * dΔ2qdt) := by rfl

/-- Evaluation lemma for `firstOrderMeanPos`. -/
@[simp, grind =]
lemma firstOrderMeanPos_apply (qbar γ ħ reAw imAw m dΔ2qdt : ℝ) :
    firstOrderMeanPos qbar γ ħ reAw imAw m dΔ2qdt =
      qbar + γ * reAw + (γ / ħ) * imAw * (m * dΔ2qdt) := by rfl

/-- First-order post-selected mean pointer momentum (`Eq. (3)`):
$\langle p \rangle_\Psi = \langle p \rangle_\phi +
2(\gamma/\hbar)\,\mathrm{Im} A_w\, \Delta_\phi^2 p$. -/
noncomputable def firstOrderMeanMom (pbar γ ħ imAw Δ2p : ℝ) : ℝ :=
  pbar + 2 * (γ / ħ) * imAw * Δ2p

/-- Function-level definitional expansion of `firstOrderMeanMom`. -/
lemma firstOrderMeanMom_def :
    firstOrderMeanMom = fun pbar γ ħ imAw Δ2p ↦ pbar + 2 * (γ / ħ) * imAw * Δ2p := by rfl

/-- Evaluation lemma for `firstOrderMeanMom`. -/
@[simp, grind =]
lemma firstOrderMeanMom_apply (pbar γ ħ imAw Δ2p : ℝ) :
    firstOrderMeanMom pbar γ ħ imAw Δ2p = pbar + 2 * (γ / ħ) * imAw * Δ2p := by rfl

/-- Partial derivative of `firstOrderMeanPos` with respect to $\mathrm{Re} A_w$ equals
$\gamma$. -/
lemma hasDerivAt_firstOrderMeanPos_reAw (qbar γ ħ imAw m dΔ2qdt reAw₀ : ℝ) :
    HasDerivAt (fun reAw ↦ firstOrderMeanPos qbar γ ħ reAw imAw m dΔ2qdt) γ reAw₀ := by
  have h1 := ((hasDerivAt_const reAw₀ qbar).add ((hasDerivAt_id' reAw₀).const_mul γ)).add
    (hasDerivAt_const reAw₀ ((γ / ħ) * imAw * (m * dΔ2qdt)))
  have hfn : ((fun _ ↦ qbar) + (fun x ↦ γ * x) + fun _ ↦ (γ / ħ) * imAw * (m * dΔ2qdt)) =
      fun reAw ↦ firstOrderMeanPos qbar γ ħ reAw imAw m dΔ2qdt := by
    ext x; simp [firstOrderMeanPos_apply]
  rw [hfn] at h1
  convert h1 using 1; ring

/-- Partial derivative of `firstOrderMeanPos` with respect to $\mathrm{Im} A_w$ equals
$(\gamma / \hbar)(m\,d\Delta_\phi^2 q/dt)$. -/
lemma hasDerivAt_firstOrderMeanPos_imAw (qbar γ ħ reAw m dΔ2qdt imAw₀ : ℝ) :
    HasDerivAt (fun imAw ↦ firstOrderMeanPos qbar γ ħ reAw imAw m dΔ2qdt)
      ((γ / ħ) * (m * dΔ2qdt)) imAw₀ := by
  have hlin := ((hasDerivAt_id' imAw₀).const_mul (γ / ħ)).mul_const (m * dΔ2qdt)
  have h1 := (hasDerivAt_const imAw₀ (qbar + γ * reAw)).add hlin
  have hfn : ((fun _ ↦ qbar + γ * reAw) + fun x ↦ (γ / ħ) * x * (m * dΔ2qdt)) =
      fun imAw ↦ firstOrderMeanPos qbar γ ħ reAw imAw m dΔ2qdt := by
    ext x; simp [firstOrderMeanPos_apply]
  rw [hfn] at h1
  convert h1 using 1; ring

/-- Partial derivative of `firstOrderMeanMom` with respect to $\mathrm{Im} A_w$ equals
$2(\gamma / \hbar)\,\Delta_\phi^2 p$. -/
lemma hasDerivAt_firstOrderMeanMom_imAw (pbar γ ħ Δ2p imAw₀ : ℝ) :
    HasDerivAt (fun imAw ↦ firstOrderMeanMom pbar γ ħ imAw Δ2p) (2 * (γ / ħ) * Δ2p) imAw₀ := by
  have hlin := ((hasDerivAt_id' imAw₀).const_mul (2 * (γ / ħ))).mul_const Δ2p
  have h1 := (hasDerivAt_const imAw₀ pbar).add hlin
  have hfn : ((fun _ ↦ pbar) + fun x ↦ 2 * (γ / ħ) * x * Δ2p) =
      fun imAw ↦ firstOrderMeanMom pbar γ ħ imAw Δ2p := by
    ext x; simp [firstOrderMeanMom_apply]
  rw [hfn] at h1
  convert h1 using 1; ring

/-- Squared sensitivity $\delta_q^2 \mathrm{Re} A_w \equiv
\Delta_\Psi^2 q / |\partial \langle q \rangle_\Psi / \partial \mathrm{Re} A_w|^2$
(`Eq. (13)`). -/
noncomputable def sensSqQRe (Δ2q γ m ħ imAw dq3dt : ℝ) : ℝ :=
  firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |γ| ^ 2

/-- Function-level definitional expansion of `sensSqQRe`. -/
lemma sensSqQRe_def :
    sensSqQRe = fun Δ2q γ m ħ imAw dq3dt ↦
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |γ| ^ 2 := by rfl

/-- Evaluation lemma for `sensSqQRe`. -/
@[simp, grind =]
lemma sensSqQRe_apply (Δ2q γ m ħ imAw dq3dt : ℝ) :
    sensSqQRe Δ2q γ m ħ imAw dq3dt =
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |γ| ^ 2 := by rfl

/-- Squared sensitivity $\delta_q^2 \mathrm{Im} A_w \equiv
\Delta_\Psi^2 q / |\partial \langle q \rangle_\Psi / \partial \mathrm{Im} A_w|^2$
(`Eq. (14)`). -/
noncomputable def sensSqQIm (Δ2q γ m ħ imAw dΔ2qdt dq3dt : ℝ) : ℝ :=
  firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |(γ / ħ) * (m * dΔ2qdt)| ^ 2

/-- Function-level definitional expansion of `sensSqQIm`. -/
lemma sensSqQIm_def :
    sensSqQIm = fun Δ2q γ m ħ imAw dΔ2qdt dq3dt ↦
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |(γ / ħ) * (m * dΔ2qdt)| ^ 2 := by rfl

/-- Evaluation lemma for `sensSqQIm`. -/
@[simp, grind =]
lemma sensSqQIm_apply (Δ2q γ m ħ imAw dΔ2qdt dq3dt : ℝ) :
    sensSqQIm Δ2q γ m ħ imAw dΔ2qdt dq3dt =
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |(γ / ħ) * (m * dΔ2qdt)| ^ 2 := by rfl

/-- Squared sensitivity $\delta_p^2 \mathrm{Im} A_w \equiv
\Delta_\Psi^2 p / |\partial \langle p \rangle_\Psi / \partial \mathrm{Im} A_w|^2$
(`Eq. (15)`). -/
noncomputable def sensSqPIm (Δ2p γ ħ imAw p3 : ℝ) : ℝ :=
  firstOrderMomVariance Δ2p γ ħ imAw p3 / |2 * (γ / ħ) * Δ2p| ^ 2

/-- Function-level definitional expansion of `sensSqPIm`. -/
lemma sensSqPIm_def :
    sensSqPIm = fun Δ2p γ ħ imAw p3 ↦
      firstOrderMomVariance Δ2p γ ħ imAw p3 / |2 * (γ / ħ) * Δ2p| ^ 2 := by rfl

/-- Evaluation lemma for `sensSqPIm`. -/
@[simp, grind =]
lemma sensSqPIm_apply (Δ2p γ ħ imAw p3 : ℝ) :
    sensSqPIm Δ2p γ ħ imAw p3 =
      firstOrderMomVariance Δ2p γ ħ imAw p3 / |2 * (γ / ħ) * Δ2p| ^ 2 := by rfl

/-- Closed-form identity for $\delta_q^2 \mathrm{Re} A_w$ (`Eq. (13)`). -/
theorem sensSqQRe_eq {Δ2q γ m ħ imAw dq3dt : ℝ} (hγ : γ ≠ 0) :
    sensSqQRe Δ2q γ m ħ imAw dq3dt =
      Δ2q / γ ^ 2 + (2 * m / (3 * γ * ħ)) * imAw * dq3dt := by
  rw [sensSqQRe_apply, firstOrderPosVariance_apply, sq_abs]
  field_simp [hγ]

/-- Closed-form identity for $\delta_q^2 \mathrm{Im} A_w$ (`Eq. (14)`). -/
theorem sensSqQIm_eq {Δ2q γ m ħ imAw dΔ2qdt dq3dt : ℝ}
    (hγ : γ ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hd : dΔ2qdt ≠ 0) :
    sensSqQIm Δ2q γ m ħ imAw dΔ2qdt dq3dt =
      (ħ / (γ * m)) ^ 2 * (Δ2q / |dΔ2qdt| ^ 2) +
        (2 / 3) * (ħ / (γ * m)) * imAw * (dq3dt / |dΔ2qdt| ^ 2) := by
  rw [sensSqQIm_apply, firstOrderPosVariance_apply, sq_abs, sq_abs]
  field_simp [hγ, hm, hħ, hd]

/-- Closed-form identity for $\delta_p^2 \mathrm{Im} A_w$ (`Eq. (15)`, with $A_3$ corrected to
$A_w$). -/
theorem sensSqPIm_eq {Δ2p γ ħ imAw p3 : ℝ} (hγ : γ ≠ 0) (hħ : ħ ≠ 0) (hΔ : Δ2p ≠ 0) :
    sensSqPIm Δ2p γ ħ imAw p3 =
      (ħ / (2 * γ)) ^ 2 * (1 / Δ2p) + (ħ / (2 * γ)) * imAw * (p3 / Δ2p ^ 2) := by
  rw [sensSqPIm_apply, firstOrderMomVariance_apply, sq_abs]
  field_simp [hγ, hħ, hΔ]

/-- Equivalence of `sensSqQRe` with the calculus-of-error-propagation quotient
$\Delta_\Psi^2 q / |\partial \langle q \rangle_\Psi / \partial \mathrm{Re} A_w|^2$ (`Eq. (13)`). -/
lemma sensSqQRe_eq_div_deriv_sq {Δ2q qbar γ m ħ imAw dq3dt dΔ2qdt reAw₀ d : ℝ}
    (hd : HasDerivAt (fun r ↦ firstOrderMeanPos qbar γ ħ r imAw m dΔ2qdt) d reAw₀) :
    sensSqQRe Δ2q γ m ħ imAw dq3dt =
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |d| ^ 2 := by
  rw [hd.unique (hasDerivAt_firstOrderMeanPos_reAw qbar γ ħ imAw m dΔ2qdt reAw₀),
    sensSqQRe_apply]

/-- Equivalence of `sensSqQIm` with the calculus-of-error-propagation quotient
$\Delta_\Psi^2 q / |\partial \langle q \rangle_\Psi / \partial \mathrm{Im} A_w|^2$ (`Eq. (14)`). -/
lemma sensSqQIm_eq_div_deriv_sq {Δ2q qbar γ m ħ reAw imAw imAw₀ dΔ2qdt dq3dt d : ℝ}
    (hd : HasDerivAt (fun x ↦ firstOrderMeanPos qbar γ ħ reAw x m dΔ2qdt) d imAw₀) :
    sensSqQIm Δ2q γ m ħ imAw dΔ2qdt dq3dt =
      firstOrderPosVariance Δ2q γ m ħ imAw dq3dt / |d| ^ 2 := by
  rw [hd.unique (hasDerivAt_firstOrderMeanPos_imAw qbar γ ħ reAw m dΔ2qdt imAw₀),
    sensSqQIm_apply]

/-- Equivalence of `sensSqPIm` with the calculus-of-error-propagation quotient
$\Delta_\Psi^2 p / |\partial \langle p \rangle_\Psi / \partial \mathrm{Im} A_w|^2$ (`Eq. (15)`). -/
lemma sensSqPIm_eq_div_deriv_sq {Δ2p pbar γ ħ imAw imAw₀ p3 d : ℝ}
    (hd : HasDerivAt (fun x ↦ firstOrderMeanMom pbar γ ħ x Δ2p) d imAw₀) :
    sensSqPIm Δ2p γ ħ imAw p3 =
      firstOrderMomVariance Δ2p γ ħ imAw p3 / |d| ^ 2 := by
  rw [hd.unique (hasDerivAt_firstOrderMeanMom_imAw pbar γ ħ Δ2p imAw₀), sensSqPIm_apply]

end Sensitivities

section Properties

/-- Property `(i)` for $\delta_q^2 \mathrm{Re} A_w$: vanishing of $dq_3/dt$ eliminates the
control term. -/
lemma sensSqQRe_of_dq3dt_zero {Δ2q γ m ħ imAw : ℝ} (hγ : γ ≠ 0) :
    sensSqQRe Δ2q γ m ħ imAw 0 = Δ2q / γ ^ 2 := by
  rw [sensSqQRe_eq hγ, mul_zero, add_zero]

/-- Property `(i)` for $\delta_q^2 \mathrm{Re} A_w$: a real weak value ($\mathrm{Im} A_w = 0$)
eliminates the control term. -/
lemma sensSqQRe_of_imAw_zero {Δ2q γ m ħ dq3dt : ℝ} (hγ : γ ≠ 0) :
    sensSqQRe Δ2q γ m ħ 0 dq3dt = Δ2q / γ ^ 2 := by
  rw [sensSqQRe_eq hγ, mul_zero, zero_mul, add_zero]

/-- Property `(i)` for $\delta_q^2 \mathrm{Im} A_w$: vanishing of $dq_3/dt$ eliminates the
control term. -/
lemma sensSqQIm_of_dq3dt_zero {Δ2q γ m ħ imAw dΔ2qdt : ℝ}
    (hγ : γ ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hd : dΔ2qdt ≠ 0) :
    sensSqQIm Δ2q γ m ħ imAw dΔ2qdt 0 = (ħ / (γ * m)) ^ 2 * (Δ2q / |dΔ2qdt| ^ 2) := by
  rw [sensSqQIm_eq hγ hm hħ hd, zero_div, mul_zero, add_zero]

/-- Property `(i)` for $\delta_p^2 \mathrm{Im} A_w$: vanishing of $p_3$ eliminates the control
term. -/
lemma sensSqPIm_of_p3_zero {Δ2p γ ħ imAw : ℝ} (hγ : γ ≠ 0) (hħ : ħ ≠ 0) (hΔ : Δ2p ≠ 0) :
    sensSqPIm Δ2p γ ħ imAw 0 = (ħ / (2 * γ)) ^ 2 * (1 / Δ2p) := by
  rw [sensSqPIm_eq hγ hħ hΔ, zero_div, mul_zero, add_zero]

/-- Property `(i)` for $\delta_q^2 \mathrm{Im} A_w$: a real weak value ($\mathrm{Im} A_w = 0$)
eliminates the control term. -/
lemma sensSqQIm_of_imAw_zero {Δ2q γ m ħ dΔ2qdt dq3dt : ℝ}
    (hγ : γ ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hd : dΔ2qdt ≠ 0) :
    sensSqQIm Δ2q γ m ħ 0 dΔ2qdt dq3dt = (ħ / (γ * m)) ^ 2 * (Δ2q / |dΔ2qdt| ^ 2) := by
  rw [sensSqQIm_eq hγ hm hħ hd, mul_zero, zero_mul, add_zero]

/-- Property `(i)` for $\delta_p^2 \mathrm{Im} A_w$: a real weak value ($\mathrm{Im} A_w = 0$)
eliminates the control term. -/
lemma sensSqPIm_of_imAw_zero {Δ2p γ ħ p3 : ℝ} (hγ : γ ≠ 0) (hħ : ħ ≠ 0) (hΔ : Δ2p ≠ 0) :
    sensSqPIm Δ2p γ ħ 0 p3 = (ħ / (2 * γ)) ^ 2 * (1 / Δ2p) := by
  rw [sensSqPIm_eq hγ hħ hΔ, mul_zero, zero_mul, add_zero]

private lemma div_sq_strictAnti {a b c γ₁ γ₂ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) (hpos₂ : 0 < a + b * γ₂) :
    (a + b * γ₂) / (c * γ₂ ^ 2) < (a + b * γ₁) / (c * γ₁ ^ 2) := by
  have hγ₂ : 0 < γ₂ := lt_trans hγ₁ hγ
  have hden₁ : 0 < c * γ₁ ^ 2 := by positivity
  have hden₂ : 0 < c * γ₂ ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hnum : 0 < (γ₂ - γ₁) * (a * γ₂ + γ₁ * (a + b * γ₂)) := by
    have h1 : 0 < γ₂ - γ₁ := sub_pos.mpr hγ
    have h2 : 0 < a * γ₂ + γ₁ * (a + b * γ₂) := by positivity
    exact mul_pos h1 h2
  nlinarith [mul_pos hc hnum]

/-- Property `(ii)` for $\delta_q^2 \mathrm{Re} A_w$: as coupling strength $\gamma$ increases
($0 < \gamma_1 < \gamma_2$) with positive initial and final variance, sensitivity strictly
decreases (accuracy strictly increases). -/
theorem sensSqQRe_strictAnti_in_gamma {Δ2q γ₁ γ₂ m ħ imAw dq3dt : ℝ}
    (hΔ : 0 < Δ2q) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    (hpos₂ : 0 < firstOrderPosVariance Δ2q γ₂ m ħ imAw dq3dt) :
    sensSqQRe Δ2q γ₂ m ħ imAw dq3dt < sensSqQRe Δ2q γ₁ m ħ imAw dq3dt := by
  have hrew (γ : ℝ) : firstOrderPosVariance Δ2q γ m ħ imAw dq3dt =
      Δ2q + ((2 * m / (3 * ħ)) * imAw * dq3dt) * γ := by
    rw [firstOrderPosVariance_apply]; ring
  have hden (γ : ℝ) : |γ| ^ 2 = 1 * γ ^ 2 := by rw [sq_abs, one_mul]
  rw [hrew] at hpos₂
  simp only [sensSqQRe_apply, hrew, hden]
  exact div_sq_strictAnti hΔ one_pos hγ₁ hγ hpos₂

/-- Property `(ii)` for $\delta_q^2 \mathrm{Im} A_w$: as coupling strength $\gamma$ increases
($0 < \gamma_1 < \gamma_2$) with positive initial and final variance, sensitivity strictly
decreases (accuracy strictly increases). -/
theorem sensSqQIm_strictAnti_in_gamma {Δ2q γ₁ γ₂ m ħ imAw dΔ2qdt dq3dt : ℝ}
    (hΔ : 0 < Δ2q) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hd : dΔ2qdt ≠ 0) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    (hpos₂ : 0 < firstOrderPosVariance Δ2q γ₂ m ħ imAw dq3dt) :
    sensSqQIm Δ2q γ₂ m ħ imAw dΔ2qdt dq3dt < sensSqQIm Δ2q γ₁ m ħ imAw dΔ2qdt dq3dt := by
  have hc : 0 < (m * dΔ2qdt / ħ) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hm hd) hħ)
  have hrew (γ : ℝ) : firstOrderPosVariance Δ2q γ m ħ imAw dq3dt =
      Δ2q + ((2 * m / (3 * ħ)) * imAw * dq3dt) * γ := by
    rw [firstOrderPosVariance_apply]; ring
  have hden (γ : ℝ) : |(γ / ħ) * (m * dΔ2qdt)| ^ 2 = (m * dΔ2qdt / ħ) ^ 2 * γ ^ 2 := by
    rw [sq_abs]; ring
  rw [hrew] at hpos₂
  simp only [sensSqQIm_apply, hrew, hden]
  exact div_sq_strictAnti hΔ hc hγ₁ hγ hpos₂

/-- Property `(ii)` for $\delta_p^2 \mathrm{Im} A_w$: as coupling strength $\gamma$ increases
($0 < \gamma_1 < \gamma_2$) with positive initial and final variance, sensitivity strictly
decreases (accuracy strictly increases). -/
theorem sensSqPIm_strictAnti_in_gamma {Δ2p γ₁ γ₂ ħ imAw p3 : ℝ}
    (hΔ : 0 < Δ2p) (hħ : ħ ≠ 0) (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    (hpos₂ : 0 < firstOrderMomVariance Δ2p γ₂ ħ imAw p3) :
    sensSqPIm Δ2p γ₂ ħ imAw p3 < sensSqPIm Δ2p γ₁ ħ imAw p3 := by
  have hc : 0 < (2 * Δ2p / ħ) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hΔ.ne') hħ)
  have hrew (γ : ℝ) : firstOrderMomVariance Δ2p γ ħ imAw p3 =
      Δ2p + ((2 / ħ) * imAw * p3) * γ := by
    rw [firstOrderMomVariance_apply]; ring
  have hden (γ : ℝ) : |2 * (γ / ħ) * Δ2p| ^ 2 = (2 * Δ2p / ħ) ^ 2 * γ ^ 2 := by
    rw [sq_abs]; ring
  rw [hrew] at hpos₂
  simp only [sensSqPIm_apply, hrew, hden]
  exact div_sq_strictAnti hΔ hc hγ₁ hγ hpos₂

/-- Property `(iii)` for position (`L511–516`): choosing
$\mathrm{Im} A_w (dq_3/dt) = -\frac{3\hbar}{2\gamma m}\Delta_\phi^2 q + \varepsilon$ with
$0 < \varepsilon \le \frac{3\hbar}{2\gamma m}\Delta_\phi^2 q$ satisfies `Eq. (11)` and makes both
$\delta_q^2 \mathrm{Re} A_w$ and $\delta_q^2 \mathrm{Im} A_w$ arbitrarily small. -/
theorem sensSqQ_arbitrary_reduction {Δ2q γ m ħ dΔ2qdt δ : ℝ}
    (hΔ : 0 < Δ2q) (hγ : 0 < γ) (hm : 0 < m) (hħ : 0 < ħ) (hd : dΔ2qdt ≠ 0) (hδ : 0 < δ) :
    ∃ imAw dq3dt : ℝ,
      (0 < firstOrderPosVariance Δ2q γ m ħ imAw dq3dt ∧
          firstOrderPosVariance Δ2q γ m ħ imAw dq3dt ≤ Δ2q) ∧
        sensSqQRe Δ2q γ m ħ imAw dq3dt < δ ∧
        sensSqQIm Δ2q γ m ħ imAw dΔ2qdt dq3dt < δ := by
  let k₁ : ℝ := 2 * m / (3 * γ * ħ)
  have hk₁ : 0 < k₁ := by positivity
  let k₂ : ℝ := 2 * ħ / (3 * γ * m * dΔ2qdt ^ 2)
  have hk₂ : 0 < k₂ := by positivity
  let ε : ℝ := min (3 * ħ / (2 * γ * m) * Δ2q) (min (δ / (2 * k₁)) (δ / (2 * k₂)))
  have hε_pos : 0 < ε := by positivity
  have hε_le_bound : ε ≤ 3 * ħ / (2 * γ * m) * Δ2q := min_le_left _ _
  have hε_lt_1 : ε < δ / k₁ := by
    have hmin : ε ≤ δ / (2 * k₁) := (min_le_right _ _).trans (min_le_left _ _)
    have hhalf : δ / (2 * k₁) < δ / k₁ := by
      rw [div_lt_div_iff₀ (by positivity) hk₁]; nlinarith
    exact lt_of_le_of_lt hmin hhalf
  have hε_lt_2 : ε < δ / k₂ := by
    have hmin : ε ≤ δ / (2 * k₂) := (min_le_right _ _).trans (min_le_right _ _)
    have hhalf : δ / (2 * k₂) < δ / k₂ := by
      rw [div_lt_div_iff₀ (by positivity) hk₂]; nlinarith
    exact lt_of_le_of_lt hmin hhalf
  refine ⟨1, -(3 * ħ / (2 * γ * m)) * Δ2q + ε, ?_, ?_, ?_⟩
  · rw [firstOrderPosVariance_pos_and_le_iff hγ hm hħ, one_mul]
    constructor <;> linarith
  · have hval : sensSqQRe Δ2q γ m ħ 1 (-(3 * ħ / (2 * γ * m)) * Δ2q + ε) = k₁ * ε := by
      rw [sensSqQRe_apply, firstOrderPosVariance_apply, sq_abs]
      dsimp only [k₁]; field_simp [hγ.ne', hm.ne', hħ.ne']; ring
    rw [hval, ← lt_div_iff₀' hk₁]
    exact hε_lt_1
  · have hval : sensSqQIm Δ2q γ m ħ 1 dΔ2qdt (-(3 * ħ / (2 * γ * m)) * Δ2q + ε) = k₂ * ε := by
      rw [sensSqQIm_apply, firstOrderPosVariance_apply, sq_abs]
      dsimp only [k₂]; field_simp [hγ.ne', hm.ne', hħ.ne', hd]; ring
    rw [hval, ← lt_div_iff₀' hk₂]
    exact hε_lt_2

/-- Property `(iii)` for momentum (`L536–540`): choosing
$\mathrm{Im} A_w\, p_3 = -\frac{\hbar}{2\gamma}\Delta_\phi^2 p + \varepsilon$ with
$0 < \varepsilon \le \frac{\hbar}{2\gamma}\Delta_\phi^2 p$ satisfies `Eq. (12)` and makes
$\delta_p^2 \mathrm{Im} A_w$ arbitrarily small. -/
theorem sensSqP_arbitrary_reduction {Δ2p γ ħ δ : ℝ}
    (hΔ : 0 < Δ2p) (hγ : 0 < γ) (hħ : 0 < ħ) (hδ : 0 < δ) :
    ∃ imAw p3 : ℝ,
      (0 < firstOrderMomVariance Δ2p γ ħ imAw p3 ∧
          firstOrderMomVariance Δ2p γ ħ imAw p3 ≤ Δ2p) ∧
        sensSqPIm Δ2p γ ħ imAw p3 < δ := by
  let k : ℝ := ħ / (2 * γ * Δ2p ^ 2)
  have hk : 0 < k := by positivity
  let ε : ℝ := min (ħ / (2 * γ) * Δ2p) (δ / (2 * k))
  have hε_pos : 0 < ε := by positivity
  have hε_le_bound : ε ≤ ħ / (2 * γ) * Δ2p := min_le_left _ _
  have hε_lt : ε < δ / k := by
    have hmin : ε ≤ δ / (2 * k) := min_le_right _ _
    have hhalf : δ / (2 * k) < δ / k := by
      rw [div_lt_div_iff₀ (by positivity) hk]; nlinarith
    exact lt_of_le_of_lt hmin hhalf
  refine ⟨1, -(ħ / (2 * γ)) * Δ2p + ε, ?_, ?_⟩
  · rw [firstOrderMomVariance_pos_and_le_iff hγ hħ, one_mul]
    constructor <;> linarith
  · have hval : sensSqPIm Δ2p γ ħ 1 (-(ħ / (2 * γ)) * Δ2p + ε) = k * ε := by
      rw [sensSqPIm_apply, firstOrderMomVariance_apply, sq_abs]
      dsimp only [k]; field_simp [hγ.ne', hħ.ne', hΔ.ne']; ring
    rw [hval, ← lt_div_iff₀' hk]
    exact hε_lt

end Properties

section ClaimIVRepair

/-- **Sharp monotonicity criterion for $\delta_q^2 \mathrm{Re} A_w$ in pointer mass $m$**:
for fixed $\gamma, \hbar > 0$ and fixed $dq_3/dt$, $\delta_q^2 \mathrm{Re} A_w$ strictly increases
with $m$ ($m_1 < m_2$) if and only if $\mathrm{Im} A_w (dq_3/dt) > 0$. -/
theorem sensSqQRe_lt_iff_of_mass_lt {Δ2q γ m₁ m₂ ħ imAw dq3dt : ℝ}
    (hγ : 0 < γ) (hħ : 0 < ħ) (hm : m₁ < m₂) :
    sensSqQRe Δ2q γ m₁ ħ imAw dq3dt < sensSqQRe Δ2q γ m₂ ħ imAw dq3dt ↔ 0 < imAw * dq3dt := by
  rw [sensSqQRe_eq hγ.ne', sensSqQRe_eq hγ.ne']
  have hdiff : (Δ2q / γ ^ 2 + 2 * m₂ / (3 * γ * ħ) * imAw * dq3dt) -
      (Δ2q / γ ^ 2 + 2 * m₁ / (3 * γ * ħ) * imAw * dq3dt) =
      (2 * (m₂ - m₁) / (3 * γ * ħ)) * (imAw * dq3dt) := by ring
  have hc : 0 < 2 * (m₂ - m₁) / (3 * γ * ħ) := by
    have hmd : 0 < m₂ - m₁ := sub_pos.mpr hm
    positivity
  rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hc]

/-- **Claim `(iv)` counterexample family**: in the variance-reduction regime
$\mathrm{Im} A_w (dq_3/dt) < 0$ of `Eq. (11)` with fixed rate $dq_3/dt$, increasing pointer mass
strictly *decreases* $\delta_q^2 \mathrm{Re} A_w$ (strictly *increases* measurement accuracy),
refuting Claim `(iv)`. -/
theorem sensSqQRe_strictAnti_in_mass_of_neg {Δ2q γ m₁ m₂ ħ imAw dq3dt : ℝ}
    (hγ : 0 < γ) (hħ : 0 < ħ) (hneg : imAw * dq3dt < 0) (hm : m₁ < m₂) :
    sensSqQRe Δ2q γ m₂ ħ imAw dq3dt < sensSqQRe Δ2q γ m₁ ħ imAw dq3dt := by
  rw [sensSqQRe_eq hγ.ne', sensSqQRe_eq hγ.ne']
  have hdiff : (Δ2q / γ ^ 2 + 2 * m₁ / (3 * γ * ħ) * imAw * dq3dt) -
      (Δ2q / γ ^ 2 + 2 * m₂ / (3 * γ * ħ) * imAw * dq3dt) =
      -(2 * (m₂ - m₁) / (3 * γ * ħ)) * (imAw * dq3dt) := by ring
  have hm_sub : 0 < m₂ - m₁ := sub_pos.mpr hm
  have hc : 0 < 2 * (m₂ - m₁) / (3 * γ * ħ) := by positivity
  linarith [mul_neg_of_pos_of_neg hc hneg]

/-- Concrete witness refuting Claim `(iv)` at fixed rates within the `Eq. (11)` regime: with
$\Delta_\phi^2 q = 1$, $\gamma = 1/10$, $\hbar = 1$, $\mathrm{Im} A_w = 1$, $dq_3/dt = -1$, and
$m_1 = 1 < m_2 = 2$, both masses satisfy `Eq. (11)` ($0 < \Delta_\Psi^2 q \le \Delta_\phi^2 q$),
yet $\delta_q^2 \mathrm{Re} A_w$ strictly decreases from $280/3$ to $260/3$. -/
theorem claim_iv_counterexample_fixed_rates :
    let Δ2q : ℝ := 1
    let γ : ℝ := 1 / 10
    let ħ : ℝ := 1
    let imAw : ℝ := 1
    let dq3dt : ℝ := -1
    let m₁ : ℝ := 1
    let m₂ : ℝ := 2
    m₁ < m₂ ∧
      (0 < firstOrderPosVariance Δ2q γ m₁ ħ imAw dq3dt ∧
        firstOrderPosVariance Δ2q γ m₁ ħ imAw dq3dt ≤ Δ2q) ∧
      (0 < firstOrderPosVariance Δ2q γ m₂ ħ imAw dq3dt ∧
        firstOrderPosVariance Δ2q γ m₂ ħ imAw dq3dt ≤ Δ2q) ∧
      sensSqQRe Δ2q γ m₂ ħ imAw dq3dt < sensSqQRe Δ2q γ m₁ ħ imAw dq3dt := by
  norm_num [firstOrderPosVariance_apply, sensSqQRe_apply]

/-- **Fixed-state mass invariance**: when $m \frac{d\Delta_\phi^2 q}{dt}$ and
$m \frac{dq_3}{dt}$ are fixed by the initial pointer state via Eqs. `(5)–(6)` and `L419`, both
$\delta_q^2 \mathrm{Re} A_w$ and $\delta_q^2 \mathrm{Im} A_w$ are independent of the pointer mass
$m$. -/
theorem sensSq_mass_invariant_of_fixed_state
    {Δ2q γ ħ imAw m₁ m₂ dΔ2qdt₁ dΔ2qdt₂ dq3dt₁ dq3dt₂ : ℝ}
    (hd : m₁ * dΔ2qdt₁ = m₂ * dΔ2qdt₂) (hq3 : m₁ * dq3dt₁ = m₂ * dq3dt₂) :
    sensSqQRe Δ2q γ m₁ ħ imAw dq3dt₁ = sensSqQRe Δ2q γ m₂ ħ imAw dq3dt₂ ∧
      sensSqQIm Δ2q γ m₁ ħ imAw dΔ2qdt₁ dq3dt₁ = sensSqQIm Δ2q γ m₂ ħ imAw dΔ2qdt₂ dq3dt₂ := by
  have hvar : firstOrderPosVariance Δ2q γ m₁ ħ imAw dq3dt₁ =
      firstOrderPosVariance Δ2q γ m₂ ħ imAw dq3dt₂ := by
    simp only [firstOrderPosVariance_apply]
    calc Δ2q + 2 * γ * m₁ / (3 * ħ) * imAw * dq3dt₁
      _ = Δ2q + 2 * γ / (3 * ħ) * imAw * (m₁ * dq3dt₁) := by ring
      _ = Δ2q + 2 * γ / (3 * ħ) * imAw * (m₂ * dq3dt₂) := by rw [hq3]
      _ = Δ2q + 2 * γ * m₂ / (3 * ħ) * imAw * dq3dt₂ := by ring
  refine ⟨?_, ?_⟩
  · simp only [sensSqQRe_apply, hvar]
  · simp only [sensSqQIm_apply, hvar, hd]

/-- **Sharp monotonicity for $\delta_q^2 \mathrm{Im} A_w$ in pointer mass $m$**: for fixed
$\gamma, \hbar > 0$, $d\Delta_\phi^2 q/dt \neq 0$, $0 < m_1 < m_2$, $\Delta_\phi^2 q > 0$, and
positive final variance at $m_2$, $\delta_q^2 \mathrm{Im} A_w$ strictly decreases (accuracy
increases) with $m$. -/
theorem sensSqQIm_strictAnti_in_mass {Δ2q γ m₁ m₂ ħ imAw dΔ2qdt dq3dt : ℝ}
    (hγ : 0 < γ) (hħ : 0 < ħ) (hd : dΔ2qdt ≠ 0) (hm₁ : 0 < m₁) (hm : m₁ < m₂)
    (hΔ : 0 < Δ2q) (hpos₂ : 0 < firstOrderPosVariance Δ2q γ m₂ ħ imAw dq3dt) :
    sensSqQIm Δ2q γ m₂ ħ imAw dΔ2qdt dq3dt < sensSqQIm Δ2q γ m₁ ħ imAw dΔ2qdt dq3dt := by
  have hc : 0 < (γ / ħ * dΔ2qdt) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hγ.ne' hħ.ne') hd)
  have hrew (m : ℝ) : firstOrderPosVariance Δ2q γ m ħ imAw dq3dt =
      Δ2q + ((2 * γ / (3 * ħ)) * imAw * dq3dt) * m := by
    rw [firstOrderPosVariance_apply]; ring
  have hden (m : ℝ) : |(γ / ħ) * (m * dΔ2qdt)| ^ 2 = (γ / ħ * dΔ2qdt) ^ 2 * m ^ 2 := by
    rw [sq_abs]; ring
  rw [hrew] at hpos₂
  simp only [sensSqQIm_apply, hrew, hden]
  exact div_sq_strictAnti hΔ hc hm₁ hm hpos₂

end ClaimIVRepair

end Papers.arxiv_1104_3639
