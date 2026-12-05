module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, Wei Yu, "On Noisy Network Coding
   for a Gaussian Relay Chain Network with Correlated Noises", arXiv:1110.5000 (v1),
   https://arxiv.org/abs/1110.5000v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1110_5000.ChannelModel

import Mathlib.Tactic.FinCases

/-!
# Suboptimality of Noisy Network Coding for the Four-Node Gaussian Relay Chain

This module formalizes the measure-theoretic Gaussian mutual information derivations of the noisy
network coding cut rates $R(\mathcal{S}_1)$, $R(\mathcal{S}_2)$, $R(\mathcal{S}_3)$, the special
correlated-noise scenario, the cut-set gaps $\Delta(\mathcal{S}_1)$, $\Delta(\mathcal{S}_2)$,
$\Delta(\mathcal{S}_3)$, and the unbounded-gap theorem from Section III of Lei Zhou and Wei Yu,
*"On Noisy Network Coding for a Gaussian Relay Chain Network with Correlated Noises"*
(`arXiv:1110.5000v1`).

## Main declarations

* `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS1JointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.matrixKalpha`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.det_matrixKalpha`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_nncS1JointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS1_eq_logb_det_ratio`.
* `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS2NoiseCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS2ForwardJointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_nncS2ForwardJointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.condVarZ1GivenYHat2Y3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS2PenaltyTrueJointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS2PenaltyLitJointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_nncS2_true_eq`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_nncS2_lit_eq`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2Lit_le_nncRateS2True`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2True_eq_nncRateS2Lit_iff`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2Lit_lt_nncRateS2True_of_ne`.
* `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS3CondNoiseCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncS3PenaltyJointCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.det_nncS3CondNoiseCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.posDef_nncS3CondNoiseCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_nncS3_eq`.
* `Papers.arxiv_1110_5000.FourNodeRelayChain.IsSpecialScenario`,
  `Papers.arxiv_1110_5000.specialScenarioChain`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS1_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2Lit_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2True_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS3_of_isSpecialScenario`.
* `Papers.arxiv_1110_5000.FourNodeRelayChain.gapS1`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.gapS2Lit`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.gapS2True`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.gapS3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.half_logb_one_add_inv_le_gapS2Lit`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.gapS2True_le_half_logb_six_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.half_logb_one_add_inv_q₁_le_gapS3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.half_logb_one_add_inv_q₂_le_gapS3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.le_gapS1_add_gapS3_of_isSpecialScenario`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.q₁_add_le_of_gapS1_le`,
  `Papers.arxiv_1110_5000.exists_delta_cutSetBound_sub_nncRate_gt`.

## Source correspondence

* Section III, Equations (7)–(12) (`cwit2011.tex`, lines 256–358):
  `nncS1JointCov`, `matrixKalpha`, `mutualInfoBits_nncS1JointCov`, `nncS2NoiseCov`,
  `nncS2ForwardJointCov`, `condVarZ1GivenYHat2Y3`, `nncS2PenaltyTrueJointCov`,
  `nncS2PenaltyLitJointCov`, `mutualInfoBits_nncS2_true_eq`, `mutualInfoBits_nncS2_lit_eq`,
  `nncS3CondNoiseCov`, `nncS3PenaltyJointCov`, `mutualInfoBits_nncS3_eq`.
* Section III, Equations (13)–(19) and special scenario (`cwit2011.tex`, lines 360–416):
  `IsSpecialScenario`, `specialScenarioChain`, `cutSetBoundS1_of_isSpecialScenario`,
  `cutSetBoundS2_of_isSpecialScenario`, `cutSetBoundS3_of_isSpecialScenario`,
  `cutSetBound_of_isSpecialScenario`, `nncRateS1_of_isSpecialScenario`,
  `nncRateS2Lit_of_isSpecialScenario`, `nncRateS2True_of_isSpecialScenario`,
  `nncRateS3_of_isSpecialScenario`, `gapS1`, `gapS2Lit`, `gapS2True`, `gapS3`,
  `half_logb_one_add_inv_le_gapS2Lit`, `half_logb_one_add_inv_q₁_le_gapS3`,
  `half_logb_one_add_inv_q₂_le_gapS3`, `max_gaps_le_cutSetBound_sub_nncRateLit`,
  `max_gaps_le_cutSetBound_sub_nncRateTrue`.
* Section III, unbounded gap analysis (`cwit2011.tex`, lines 417–442):
  `le_gapS1_add_gapS3_of_isSpecialScenario`, `le_max_gapS1_gapS3_of_isSpecialScenario`,
  `q₁_add_le_of_gapS1_le`, `exists_delta_cutSetBound_sub_nncRate_gt`.

## Formalization notes

* In Section III, Equation (10) (`cwit2011.tex`, lines 309–315), omitting $\hat{Y}_2$ from the
  conditioning in $I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3)$ strictly understates the
  achievable rate $R(\mathcal{S}_2)$ whenever $\rho_{12} \neq \rho_{13}\rho_{23}$
  (`nncRateS2Lit_lt_nncRateS2True_of_ne`). Consequently, in the special scenario
  $\rho_{13} = \rho_{23} = 0$, the lower bound
  $\Delta(\mathcal{S}_2) \ge \frac{1}{2}\log(1 + 1/q_1)$
  in Equation (17) (`cwit2011.tex`, lines 399–404) holds for the literal expression `gapS2Lit`
  (`half_logb_one_add_inv_le_gapS2Lit`) but fails for the exact Theorem 1 gap `gapS2True` along
  $q_1 = q_2 = 1 - \rho_{12}^2$, where both $\Delta(\mathcal{S}_1) \le \frac{1}{2}\log_2 3$ and
  $\Delta_{\mathrm{true}}(\mathcal{S}_2) \le \frac{1}{2}\log_2 6$ remain bounded as
  $\rho_{12}^2 \to 1$ (`gapS1_le_half_logb_three_of_isSpecialScenario`,
  `gapS2True_le_half_logb_six_of_isSpecialScenario`,
  `gapS2True_lt_half_logb_one_add_inv_of_isSpecialScenario`). However, the cut-$\mathcal{S}_3$ lower
  bound in Equation (18) (`cwit2011.tex`, lines 407–411) holds unconditionally for both $q_1$ and
  $q_2$ (`half_logb_one_add_inv_q₁_le_gapS3`, `half_logb_one_add_inv_q₂_le_gapS3`), so the main
  unbounded-gap conclusion of Section III remains valid for both `nncRateLit` and `nncRateTrue`
  (`exists_delta_cutSetBound_sub_nncRate_gt`). See `Papers/arxiv_1110_5000/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_1110_5000

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

private lemma posDef_unit_matrix {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ v).PosDef := by
  have hHerm : (Matrix.of fun _ _ : Unit ↦ v).IsHermitian := by ext _ _; rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, star_trivial,
    Matrix.of_apply]
  nlinarith [sq_pos_of_ne_zero hx0]

private lemma posDef_equicorr_fin_two {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    (Matrix.equicorr (Fin 2) ρ).PosDef := by
  have hmem : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    have habs : |ρ| < 1 := by rwa [← sq_lt_one_iff_abs_lt_one]
    rw [Fintype.card_fin]; norm_num; exact abs_lt.mp habs
  exact Matrix.posDef_equicorr_of_mem_Ioo (by simp) hmem

private lemma half_logb_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2⁻¹ * Real.logb 2 (1 + a) ≤ 2⁻¹ * Real.logb 2 (1 + b) :=
  mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) (by norm_num)

/-! ### 1. Gaussian Mutual Information Derivations of NNC Cut Rates -/

/-- Joint Gaussian covariance matrix of $(X, (h_1 X + Z_1 + \hat{Z}_1, Z_2 + \hat{Z}_2, Z_3))$ on
`Unit ⊕ Fin 3` for cut $\mathcal{S}_1$ under unit Gaussian input power and quantization variances
$(q_1, q_2)$. -/
def nncS1JointCov (q₁ q₂ : ℝ) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) (net.matrixKbeta q₁ q₂)
/-- Definitional unfolding of `nncS1JointCov`. -/
theorem nncS1JointCov_def (q₁ q₂ : ℝ) :
    net.nncS1JointCov q₁ q₂ =
      linearChannelJointCov (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) (net.matrixKbeta q₁ q₂) := (rfl)

/-- The $3 \times 3$ received-plus-quantization covariance matrix
$K_\alpha = K_\beta + \mathrm{diag}(h_1^2, 0, 0)$ of
$(h_1 X + Z_1 + \hat{Z}_1, Z_2 + \hat{Z}_2, Z_3)$ given $(X_1, X_2)$. -/
def matrixKalpha (q₁ q₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  net.matrixKbeta q₁ q₂ + Matrix.diagonal ![net.h₁ ^ 2, 0, 0]
/-- Definitional unfolding of `matrixKalpha`. -/
theorem matrixKalpha_def (q₁ q₂ : ℝ) :
    net.matrixKalpha q₁ q₂ =
      net.matrixKbeta q₁ q₂ + Matrix.diagonal ![net.h₁ ^ 2, 0, 0] := (rfl)

/-- Cofactor expansion of $\det K_\alpha$:
$\det K_\alpha = \det K_\beta + (1 + q_2 - \rho_{23}^2) h_1^2$. -/
theorem det_matrixKalpha (q₁ q₂ : ℝ) :
    (net.matrixKalpha q₁ q₂).det =
      (net.matrixKbeta q₁ q₂).det + (1 + q₂ - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three, matrixKalpha_def, matrixKbeta_def]
  simp; ring

/-- When $K_Z \succ 0$ and $q_1, q_2 \ge 0$, `net.nncS1JointCov q₁ q₂` is positive definite. -/
theorem posDef_nncS1JointCov {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    (net.nncS1JointCov q₁ q₂).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix zero_lt_one) _
    (net.posDef_matrixKbeta hK hq₁ hq₂)

/-- Measure-theoretic Gaussian block mutual information derivation of $R(\mathcal{S}_1)$: the
mutual information of `net.nncS1JointCov q₁ q₂` equals `net.nncRateS1 q₁ q₂`. -/
theorem mutualInfoBits_nncS1JointCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS1JointCov q₁ q₂)).map
        EuclideanSpace.sumEquivProd) = net.nncRateS1 q₁ q₂ := by
  have hKb := net.posDef_matrixKbeta hK hq₁ hq₂
  rw [nncS1JointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_matrix zero_lt_one) _ hKb]
  have hdet : ((Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 3) then net.h₁ else 0) *
      (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) *
      (Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 3) then net.h₁ else 0)ᵀ +
      net.matrixKbeta q₁ q₂).det =
      (net.matrixKbeta q₁ q₂).det + (1 + q₂ - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three, matrixKbeta_def]
    simp [Matrix.mul_apply]; ring
  rw [hdet, add_div, div_self hKb.det_pos.ne', nncRateS1_def]

/-- Determinant-ratio representation of $R(\mathcal{S}_1)$:
$R(\mathcal{S}_1) = \frac{1}{2}\log_2(\det K_\alpha / \det K_\beta)$. -/
theorem nncRateS1_eq_logb_det_ratio {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS1 q₁ q₂ =
      2⁻¹ * Real.logb 2 ((net.matrixKalpha q₁ q₂).det / (net.matrixKbeta q₁ q₂).det) := by
  rw [net.det_matrixKalpha, add_div, div_self (net.det_matrixKbeta_pos hK hq₁ hq₂).ne',
    nncRateS1_def]

/-- The $2 \times 2$ effective noise covariance matrix of $(Z_2 + \hat{Z}_2, Z_3)$ on cut
$\mathcal{S}_2$. -/
def nncS2NoiseCov (q₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + q₂, net.ρ₂₃], ![net.ρ₂₃, 1]]
/-- Definitional unfolding of `nncS2NoiseCov`. -/
theorem nncS2NoiseCov_def (q₂ : ℝ) :
    net.nncS2NoiseCov q₂ = Matrix.of ![![1 + q₂, net.ρ₂₃], ![net.ρ₂₃, 1]] := (rfl)

/-- Closed-form determinant of `nncS2NoiseCov`:
$\det(\mathrm{nncS2NoiseCov}(q_2)) = 1 + q_2 - \rho_{23}^2$. -/
theorem det_nncS2NoiseCov (q₂ : ℝ) :
    (net.nncS2NoiseCov q₂).det = 1 + q₂ - net.ρ₂₃ ^ 2 := by
  rw [Matrix.det_fin_two, nncS2NoiseCov_def]; simp; ring

/-- Decomposition of `nncS2NoiseCov` as equicorrelation matrix plus $\mathrm{diag}(q_2, 0)$. -/
theorem nncS2NoiseCov_eq_equicorr_add_diagonal (q₂ : ℝ) :
    net.nncS2NoiseCov q₂ = Matrix.equicorr (Fin 2) net.ρ₂₃ + Matrix.diagonal ![q₂, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nncS2NoiseCov_def, Matrix.equicorr_apply]

/-- When $\rho_{23}^2 < 1$ and $q_2 \ge 0$, `net.nncS2NoiseCov q₂` is positive definite. -/
theorem posDef_nncS2NoiseCov {net : FourNodeRelayChain} (hρ : net.ρ₂₃ ^ 2 < 1)
    {q₂ : ℝ} (hq₂ : 0 ≤ q₂) : (net.nncS2NoiseCov q₂).PosDef := by
  rw [net.nncS2NoiseCov_eq_equicorr_add_diagonal]
  refine (posDef_equicorr_fin_two hρ).add_posSemidef (Matrix.PosSemidef.diagonal fun i ↦ ?_)
  fin_cases i <;> simp [hq₂]

/-- Joint Gaussian covariance matrix of $(X_1, (h_2 X_1 + Z_2 + \hat{Z}_2, Z_3))$ on
`Unit ⊕ Fin 2` representing the forward term $I(X, X_1; \hat{Y}_2, Y_3 \mid X_2)$ on cut
$\mathcal{S}_2$. -/
def nncS2ForwardJointCov (q₂ : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun i _ ↦ if i = 0 then net.h₂ else 0) (net.nncS2NoiseCov q₂)
/-- Definitional unfolding of `nncS2ForwardJointCov`. -/
theorem nncS2ForwardJointCov_def (q₂ : ℝ) :
    net.nncS2ForwardJointCov q₂ =
      linearChannelJointCov (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun i _ ↦ if i = 0 then net.h₂ else 0) (net.nncS2NoiseCov q₂) := (rfl)

/-- When $\rho_{23}^2 < 1$ and $q_2 \ge 0$, `net.nncS2ForwardJointCov q₂` is positive definite. -/
theorem posDef_nncS2ForwardJointCov {net : FourNodeRelayChain} (hρ : net.ρ₂₃ ^ 2 < 1)
    {q₂ : ℝ} (hq₂ : 0 ≤ q₂) : (net.nncS2ForwardJointCov q₂).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix zero_lt_one) _
    (net.posDef_nncS2NoiseCov hρ hq₂)

/-- Gaussian block mutual information of the forward term on cut $\mathcal{S}_2$:
$I(X, X_1; \hat{Y}_2, Y_3 \mid X_2) = \frac{1}{2}\log_2(1 + \frac{h_2^2}{1 + q_2 - \rho_{23}^2})$.
-/
theorem mutualInfoBits_nncS2ForwardJointCov {net : FourNodeRelayChain} (hρ : net.ρ₂₃ ^ 2 < 1)
    {q₂ : ℝ} (hq₂ : 0 ≤ q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS2ForwardJointCov q₂)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2)) := by
  have hZ := net.posDef_nncS2NoiseCov hρ hq₂
  rw [nncS2ForwardJointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_matrix zero_lt_one) _ hZ]
  have hdet : ((Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₂ else 0) *
      (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) *
      (Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₂ else 0)ᵀ +
      net.nncS2NoiseCov q₂).det =
      (1 + q₂ - net.ρ₂₃ ^ 2) + net.h₂ ^ 2 := by
    rw [Matrix.det_fin_two, nncS2NoiseCov_def]
    simp [Matrix.mul_apply]; ring
  have hdenom : 1 + q₂ - net.ρ₂₃ ^ 2 ≠ 0 := by linarith [sub_pos.mpr hρ]
  rw [hdet, net.det_nncS2NoiseCov, add_div, div_self hdenom]

/-- Conditional variance $\mathrm{Var}(Z_1 \mid Z_2 + \hat{Z}_2, Z_3)$ of $Z_1$ given
$(\hat{Y}_2, Y_3)$ and $(X, X_1, X_2)$:
$\mathrm{Var}(Z_1 \mid Z_2 + \hat{Z}_2, Z_3) =
\frac{\det K_Z + q_2 (1 - \rho_{13}^2)}{1 + q_2 - \rho_{23}^2}$. -/
def condVarZ1GivenYHat2Y3 (q₂ : ℝ) : ℝ :=
  (net.noiseCorrMatrix.det + q₂ * (1 - net.ρ₁₃ ^ 2)) / (1 + q₂ - net.ρ₂₃ ^ 2)
/-- Definitional unfolding of `condVarZ1GivenYHat2Y3`. -/
theorem condVarZ1GivenYHat2Y3_def (q₂ : ℝ) :
    net.condVarZ1GivenYHat2Y3 q₂ =
      (net.noiseCorrMatrix.det + q₂ * (1 - net.ρ₁₃ ^ 2)) / (1 + q₂ - net.ρ₂₃ ^ 2) := (rfl)

/-- Schur-complement decomposition of `condVarZ1GivenYHat2Y3`:
$\mathrm{Var}(Z_1 \mid Z_2 + \hat{Z}_2, Z_3) =
1 - \rho_{13}^2 - \frac{(\rho_{12} - \rho_{13}\rho_{23})^2}{1 + q_2 - \rho_{23}^2}$. -/
theorem condVarZ1GivenYHat2Y3_eq_sub {q₂ : ℝ} (hdenom : 1 + q₂ - net.ρ₂₃ ^ 2 ≠ 0) :
    net.condVarZ1GivenYHat2Y3 q₂ =
      1 - net.ρ₁₃ ^ 2 - (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2) := by
  rw [condVarZ1GivenYHat2Y3_def, net.det_noiseCorrMatrix]
  field_simp
  ring

/-- When $K_Z \succ 0$ and $q_2 \ge 0$, the conditional variance `net.condVarZ1GivenYHat2Y3 q₂` is
strictly positive. -/
theorem condVarZ1GivenYHat2Y3_pos {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₂ : ℝ} (hq₂ : 0 ≤ q₂) :
    0 < net.condVarZ1GivenYHat2Y3 q₂ := by
  rw [condVarZ1GivenYHat2Y3_def]
  have h13 := net.one_sub_sq_ρ₁₃_pos hK
  have h23 := net.one_sub_sq_ρ₂₃_pos hK
  exact div_pos (by nlinarith [hK.det_pos]) (by linarith)

/-- Adding $q_1$ to `condVarZ1GivenYHat2Y3 q₂` yields $\det K_\beta / (1 + q_2 - \rho_{23}^2)$. -/
theorem condVarZ1GivenYHat2Y3_add_eq_det_matrixKbeta_div {q₁ q₂ : ℝ}
    (hdenom : 1 + q₂ - net.ρ₂₃ ^ 2 ≠ 0) :
    net.condVarZ1GivenYHat2Y3 q₂ + q₁ =
      (net.matrixKbeta q₁ q₂).det / (1 + q₂ - net.ρ₂₃ ^ 2) := by
  rw [condVarZ1GivenYHat2Y3_def, net.det_matrixKbeta]
  field_simp
  ring

/-- Joint Gaussian covariance matrix of $(Z_1, Z_1 + \hat{Z}_1)$ conditioned on
$(Z_2 + \hat{Z}_2, Z_3)$, representing the exact compression penalty
$I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3)$ on cut $\mathcal{S}_2$. -/
def nncS2PenaltyTrueJointCov (q₁ q₂ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ net.condVarZ1GivenYHat2Y3 q₂)
    (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ q₁)
/-- Definitional unfolding of `nncS2PenaltyTrueJointCov`. -/
theorem nncS2PenaltyTrueJointCov_def (q₁ q₂ : ℝ) :
    net.nncS2PenaltyTrueJointCov q₁ q₂ =
      linearChannelJointCov (Matrix.of fun _ _ ↦ net.condVarZ1GivenYHat2Y3 q₂)
        (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ q₁) := (rfl)

/-- When $K_Z \succ 0$, $q_1 > 0$, and $q_2 \ge 0$, `net.nncS2PenaltyTrueJointCov q₁ q₂` is
positive definite. -/
theorem posDef_nncS2PenaltyTrueJointCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    (net.nncS2PenaltyTrueJointCov q₁ q₂).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix (net.condVarZ1GivenYHat2Y3_pos hK hq₂)) _
    (posDef_unit_matrix hq₁)

/-- Gaussian block mutual information of the exact compression penalty on cut $\mathcal{S}_2$:
$I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3) =
\frac{1}{2}\log_2(\frac{\det K_\beta}{(1 + q_2 - \rho_{23}^2) q_1})$. -/
theorem mutualInfoBits_nncS2PenaltyTrueJointCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS2PenaltyTrueJointCov q₁ q₂)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 ((net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁)) := by
  have hc := net.condVarZ1GivenYHat2Y3_pos hK hq₂
  have hdenom : 1 + q₂ - net.ρ₂₃ ^ 2 ≠ 0 := by linarith [net.one_sub_sq_ρ₂₃_pos hK]
  rw [nncS2PenaltyTrueJointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_matrix hc) _ (posDef_unit_matrix hq₁),
    Matrix.det_unique, Matrix.det_unique]
  congr 2
  calc
    ((1 : Matrix Unit Unit ℝ) * (Matrix.of fun _ _ : Unit ↦ net.condVarZ1GivenYHat2Y3 q₂) *
          (1 : Matrix Unit Unit ℝ)ᵀ +
        Matrix.of fun _ _ : Unit ↦ q₁) () () /
        (Matrix.of fun _ _ : Unit ↦ q₁) () () =
      (net.condVarZ1GivenYHat2Y3 q₂ + q₁) / q₁ := by
      simp
    _ = (net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) := by
      rw [net.condVarZ1GivenYHat2Y3_add_eq_det_matrixKbeta_div hdenom, div_div]

/-- The difference between the forward Gaussian mutual information and the exact conditional
compression penalty on cut $\mathcal{S}_2$ equals `net.nncRateS2True q₁ q₂`. -/
theorem mutualInfoBits_nncS2_true_eq {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS2ForwardJointCov q₂)).map
        EuclideanSpace.sumEquivProd) -
      mutualInfoBits ((multivariateGaussian 0 (net.nncS2PenaltyTrueJointCov q₁ q₂)).map
        EuclideanSpace.sumEquivProd) =
      net.nncRateS2True q₁ q₂ := by
  rw [net.mutualInfoBits_nncS2ForwardJointCov (net.sq_ρ₂₃_lt_one hK) hq₂,
    net.mutualInfoBits_nncS2PenaltyTrueJointCov hK hq₁ hq₂, nncRateS2True_def]

/-- Joint Gaussian covariance matrix of $(Z_1, Z_1 + \hat{Z}_1)$ conditioned on $Z_3$ alone
(omitting $\hat{Y}_2$), corresponding to the literal paper penalty
$\frac{1}{2}\log_2(1 + \frac{1 - \rho_{13}^2}{q_1})$ on cut $\mathcal{S}_2$. -/
def nncS2PenaltyLitJointCov (q₁ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ 1 - net.ρ₁₃ ^ 2)
    (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ q₁)
/-- Definitional unfolding of `nncS2PenaltyLitJointCov`. -/
theorem nncS2PenaltyLitJointCov_def (q₁ : ℝ) :
    net.nncS2PenaltyLitJointCov q₁ =
      linearChannelJointCov (Matrix.of fun _ _ ↦ 1 - net.ρ₁₃ ^ 2)
        (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ q₁) := (rfl)

/-- When $\rho_{13}^2 < 1$ and $q_1 > 0$, `net.nncS2PenaltyLitJointCov q₁` is positive definite. -/
theorem posDef_nncS2PenaltyLitJointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) : (net.nncS2PenaltyLitJointCov q₁).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix (sub_pos.mpr hρ)) _ (posDef_unit_matrix hq₁)

/-- Gaussian block mutual information of `net.nncS2PenaltyLitJointCov q₁`:
$I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, Y_3) = \frac{1}{2}\log_2(1 + \frac{1 - \rho_{13}^2}{q_1})$. -/
theorem mutualInfoBits_nncS2PenaltyLitJointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS2PenaltyLitJointCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₃ ^ 2) / q₁) := by
  rw [nncS2PenaltyLitJointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_matrix (sub_pos.mpr hρ)) _
      (posDef_unit_matrix hq₁),
    Matrix.det_unique, Matrix.det_unique]
  congr 2
  simp [add_div, div_self hq₁.ne', add_comm]

/-- The difference between the forward Gaussian mutual information and the literal penalty
(conditioned only on $Y_3$) on cut $\mathcal{S}_2$ equals `net.nncRateS2Lit q₁ q₂`. -/
theorem mutualInfoBits_nncS2_lit_eq {net : FourNodeRelayChain}
    (hρ₁₃ : net.ρ₁₃ ^ 2 < 1) (hρ₂₃ : net.ρ₂₃ ^ 2 < 1) {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS2ForwardJointCov q₂)).map
        EuclideanSpace.sumEquivProd) -
      mutualInfoBits ((multivariateGaussian 0 (net.nncS2PenaltyLitJointCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      net.nncRateS2Lit q₁ q₂ := by
  rw [net.mutualInfoBits_nncS2ForwardJointCov hρ₂₃ hq₂,
    net.mutualInfoBits_nncS2PenaltyLitJointCov hρ₁₃ hq₁, nncRateS2Lit_def]

/-- Exact relationship between the true and literal penalty arguments on cut $\mathcal{S}_2$:
$\frac{\det K_\beta}{(1 + q_2 - \rho_{23}^2) q_1} =
1 + \frac{1 - \rho_{13}^2}{q_1} -
\frac{(\rho_{12} - \rho_{13}\rho_{23})^2}{(1 + q_2 - \rho_{23}^2) q_1}$. -/
theorem det_matrixKbeta_div_eq_one_add_sub {q₁ q₂ : ℝ}
    (hdenom : 1 + q₂ - net.ρ₂₃ ^ 2 ≠ 0) (hq₁ : q₁ ≠ 0) :
    (net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) =
      1 + (1 - net.ρ₁₃ ^ 2) / q₁ -
        (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) := by
  rw [net.det_matrixKbeta_eq_det_condCov]
  field_simp
  ring

/-- Because conditioning on $\hat{Y}_2$ reduces the conditional variance of $Y_1$, the literal rate
`net.nncRateS2Lit q₁ q₂` never exceeds the exact rate `net.nncRateS2True q₁ q₂`. -/
theorem nncRateS2Lit_le_nncRateS2True {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS2Lit q₁ q₂ ≤ net.nncRateS2True q₁ q₂ := by
  have h23 : 0 < 1 + q₂ - net.ρ₂₃ ^ 2 := by linarith [net.one_sub_sq_ρ₂₃_pos hK]
  have hKb : 0 < (net.matrixKbeta q₁ q₂).det := net.det_matrixKbeta_pos hK hq₁.le hq₂
  have hpos : 0 < (net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) :=
    div_pos hKb (mul_pos h23 hq₁)
  have hle : (net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) ≤
      1 + (1 - net.ρ₁₃ ^ 2) / q₁ := by
    rw [net.det_matrixKbeta_div_eq_one_add_sub h23.ne' hq₁.ne']
    have hnn : 0 ≤ (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) :=
      div_nonneg (sq_nonneg _) (mul_pos h23 hq₁).le
    linarith
  have hlog : Real.logb 2 ((net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁)) ≤
      Real.logb 2 (1 + (1 - net.ρ₁₃ ^ 2) / q₁) :=
    Real.logb_le_logb_of_le (by norm_num) hpos hle
  rw [nncRateS2Lit_def, nncRateS2True_def]
  linarith

/-- Consequently, the three-cut minimum `net.nncRateLit q₁ q₂` never exceeds
`net.nncRateTrue q₁ q₂`. -/
theorem nncRateLit_le_nncRateTrue {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateLit q₁ q₂ ≤ net.nncRateTrue q₁ q₂ := by
  rw [nncRateLit_def, nncRateTrue_def]
  exact min_le_min (min_le_min le_rfl (net.nncRateS2Lit_le_nncRateS2True hK hq₁ hq₂)) le_rfl

/-- The exact rate `net.nncRateS2True q₁ q₂` coincides with the literal formula
`net.nncRateS2Lit q₁ q₂` if and only if $Z_1$ and $Z_2$ are conditionally uncorrelated given $Z_3$
($\rho_{12} = \rho_{13} \rho_{23}$). -/
theorem nncRateS2True_eq_nncRateS2Lit_iff {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS2True q₁ q₂ = net.nncRateS2Lit q₁ q₂ ↔ net.ρ₁₂ = net.ρ₁₃ * net.ρ₂₃ := by
  have h23 : 0 < 1 + q₂ - net.ρ₂₃ ^ 2 := by linarith [net.one_sub_sq_ρ₂₃_pos hK]
  have h13 : 0 < 1 - net.ρ₁₃ ^ 2 := net.one_sub_sq_ρ₁₃_pos hK
  have hKb : 0 < (net.matrixKbeta q₁ q₂).det := net.det_matrixKbeta_pos hK hq₁.le hq₂
  have hpos₁ : 0 < (net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) :=
    div_pos hKb (mul_pos h23 hq₁)
  have hpos₂ : 0 < 1 + (1 - net.ρ₁₃ ^ 2) / q₁ := by positivity
  rw [nncRateS2True_def, nncRateS2Lit_def]
  constructor
  · intro h
    have hlog : Real.logb 2 ((net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁)) =
        Real.logb 2 (1 + (1 - net.ρ₁₃ ^ 2) / q₁) := by linarith
    have hinj := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn hpos₁ hpos₂ hlog
    rw [net.det_matrixKbeta_div_eq_one_add_sub h23.ne' hq₁.ne'] at hinj
    have hdiv : (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁) = 0 := by
      linarith
    have hsq : (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right (mul_pos h23 hq₁).ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · intro hρ
    have hsub : net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃ = 0 := sub_eq_zero.mpr hρ
    rw [net.det_matrixKbeta_div_eq_one_add_sub h23.ne' hq₁.ne', hsub]
    simp

/-- Whenever $\rho_{12} \neq \rho_{13}\rho_{23}$, the literal cut-$\mathcal{S}_2$ formula strictly
understates the exact noisy network coding rate:
`net.nncRateS2Lit q₁ q₂ < net.nncRateS2True q₁ q₂`. -/
theorem nncRateS2Lit_lt_nncRateS2True_of_ne {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂)
    (hne : net.ρ₁₂ ≠ net.ρ₁₃ * net.ρ₂₃) :
    net.nncRateS2Lit q₁ q₂ < net.nncRateS2True q₁ q₂ :=
  lt_of_le_of_ne (net.nncRateS2Lit_le_nncRateS2True hK hq₁ hq₂)
    (fun h ↦ hne ((net.nncRateS2True_eq_nncRateS2Lit_iff hK hq₁ hq₂).mp h.symm))

/-- The $2 \times 2$ conditional covariance matrix of $(Z_1, Z_2)$ given $Z_3$ on cut
$\mathcal{S}_3$. -/
def nncS3CondNoiseCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - net.ρ₁₃ ^ 2, net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃],
    ![net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃, 1 - net.ρ₂₃ ^ 2]]
/-- Definitional unfolding of `nncS3CondNoiseCov`. -/
theorem nncS3CondNoiseCov_def :
    net.nncS3CondNoiseCov =
      Matrix.of ![![1 - net.ρ₁₃ ^ 2, net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃],
        ![net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃, 1 - net.ρ₂₃ ^ 2]] := (rfl)

/-- The determinant of `nncS3CondNoiseCov` equals $\det K_Z$. -/
theorem det_nncS3CondNoiseCov : net.nncS3CondNoiseCov.det = net.noiseCorrMatrix.det := by
  rw [Matrix.det_fin_two, nncS3CondNoiseCov_def, net.det_noiseCorrMatrix]; simp; ring

/-- `net.nncS3CondNoiseCov` is symmetric. -/
theorem isSymm_nncS3CondNoiseCov : net.nncS3CondNoiseCov.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `net.nncS3CondNoiseCov` is Hermitian. -/
theorem isHermitian_nncS3CondNoiseCov : net.nncS3CondNoiseCov.IsHermitian :=
  net.isSymm_nncS3CondNoiseCov

/-- When $K_Z \succ 0$, the conditional covariance matrix `net.nncS3CondNoiseCov` of $(Z_1, Z_2)$
given $Z_3$ is positive definite. -/
theorem posDef_nncS3CondNoiseCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) : net.nncS3CondNoiseCov.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos net.isHermitian_nncS3CondNoiseCov fun x hx ↦ ?_
  let y : Fin 3 → ℝ := ![x 0, x 1, -(net.ρ₁₃ * x 0 + net.ρ₂₃ * x 1)]
  have hy : y ≠ 0 := by
    intro h0
    apply hx
    ext i
    fin_cases i
    · exact congrFun h0 0
    · exact congrFun h0 1
  have hquad : star x ⬝ᵥ (net.nncS3CondNoiseCov *ᵥ x) =
      star y ⬝ᵥ (net.noiseCorrMatrix *ᵥ y) := by
    simp [y, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
      nncS3CondNoiseCov_def, noiseCorrMatrix_def]
    ring
  rw [hquad]
  exact hK.dotProduct_mulVec_pos hy

/-- Joint Gaussian covariance matrix of $((Z_1, Z_2), (Z_1 + \hat{Z}_1, Z_2 + \hat{Z}_2))$
conditioned on $Z_3$, representing the compression penalty
$I(Y_1, Y_2; \hat{Y}_1, \hat{Y}_2 \mid X, X_1, X_2, Y_3)$ on cut $\mathcal{S}_3$. -/
def nncS3PenaltyJointCov (q₁ q₂ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  linearChannelJointCov net.nncS3CondNoiseCov 1 (Matrix.diagonal ![q₁, q₂])
/-- Definitional unfolding of `nncS3PenaltyJointCov`. -/
theorem nncS3PenaltyJointCov_def (q₁ q₂ : ℝ) :
    net.nncS3PenaltyJointCov q₁ q₂ =
      linearChannelJointCov net.nncS3CondNoiseCov 1 (Matrix.diagonal ![q₁, q₂]) := (rfl)

/-- When $K_Z \succ 0$ and $q_1, q_2 > 0$, `net.nncS3PenaltyJointCov q₁ q₂` is positive definite. -/
theorem posDef_nncS3PenaltyJointCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (net.nncS3PenaltyJointCov q₁ q₂).PosDef := by
  refine posDef_linearChannelJointCov (net.posDef_nncS3CondNoiseCov hK) _
    (Matrix.PosDef.diagonal fun i ↦ ?_)
  fin_cases i <;> simp [hq₁, hq₂]

/-- Gaussian block mutual information of the compression penalty on cut $\mathcal{S}_3$:
$I(Y_1, Y_2; \hat{Y}_1, \hat{Y}_2 \mid X, X_1, X_2, Y_3) =
\frac{1}{2}\log_2(\frac{(1 - \rho_{13}^2 + q_1)(1 - \rho_{23}^2 + q_2) -
(\rho_{12} - \rho_{13}\rho_{23})^2}{q_1 q_2})$. -/
theorem mutualInfoBits_nncS3PenaltyJointCov {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.nncS3PenaltyJointCov q₁ q₂)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2
        (((1 - net.ρ₁₃ ^ 2 + q₁) * (1 - net.ρ₂₃ ^ 2 + q₂) -
          (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2) / (q₁ * q₂)) := by
  have hQ : (Matrix.diagonal ![q₁, q₂]).PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [hq₁, hq₂]
  rw [nncS3PenaltyJointCov_def,
    mutualInfoBits_linearChannelJointCov (net.posDef_nncS3CondNoiseCov hK) _ hQ]
  congr 2
  have hdet₁ : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * net.nncS3CondNoiseCov *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + Matrix.diagonal ![q₁, q₂]).det =
      (1 - net.ρ₁₃ ^ 2 + q₁) * (1 - net.ρ₂₃ ^ 2 + q₂) -
        (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 := by
    rw [Matrix.det_fin_two, nncS3CondNoiseCov_def]
    simp; ring
  have hdet₂ : (Matrix.diagonal ![q₁, q₂]).det = q₁ * q₂ := by
    rw [Matrix.det_fin_two]; simp
  rw [hdet₁, hdet₂]

/-- The difference between the forward Gaussian mutual information $I(X, X_1, X_2; Y_3)$ and the
compression penalty $I(Y_1, Y_2; \hat{Y}_1, \hat{Y}_2 \mid X, X_1, X_2, Y_3)$ on cut
$\mathcal{S}_3$ equals `net.nncRateS3 q₁ q₂`. -/
theorem mutualInfoBits_nncS3_eq {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS3JointCov 1)).map
        EuclideanSpace.sumEquivProd) -
      mutualInfoBits ((multivariateGaussian 0 (net.nncS3PenaltyJointCov q₁ q₂)).map
        EuclideanSpace.sumEquivProd) =
      net.nncRateS3 q₁ q₂ := by
  rw [net.mutualInfoBits_cutS3JointCov_one, net.mutualInfoBits_nncS3PenaltyJointCov hK hq₁ hq₂,
    cutSetBoundS3_def, nncRateS3_def]

/-! ### 2. Special Correlated-Noise Scenario and Cut-Set Gaps -/

/-- The special four-node correlated-noise scenario in which $Z_3$ is independent of $(Z_1, Z_2)$
($\rho_{13} = \rho_{23} = 0$), $\rho_{12}^2 < 1$, and the hop gains satisfy
$h_2^2 = h_3^2 = \frac{h_1^2}{1 - \rho_{12}^2}$. -/
def IsSpecialScenario (net : FourNodeRelayChain) : Prop :=
  net.ρ₁₃ = 0 ∧ net.ρ₂₃ = 0 ∧
    net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
    net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
    net.ρ₁₂ ^ 2 < 1

/-- Definitional unfolding of `IsSpecialScenario`. -/
theorem isSpecialScenario_def :
    net.IsSpecialScenario =
      (net.ρ₁₃ = 0 ∧ net.ρ₂₃ = 0 ∧
        net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
        net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
        net.ρ₁₂ ^ 2 < 1) := (rfl)

/-- Equivalence characterization of `IsSpecialScenario`. -/
theorem isSpecialScenario_iff :
    net.IsSpecialScenario ↔
      net.ρ₁₃ = 0 ∧ net.ρ₂₃ = 0 ∧
        net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
        net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ∧
        net.ρ₁₂ ^ 2 < 1 := Iff.rfl

/-- In the special scenario, $\rho_{12}^2 < 1$. -/
theorem IsSpecialScenario.sq_ρ₁₂_lt_one {net : FourNodeRelayChain} (hS : net.IsSpecialScenario) :
    net.ρ₁₂ ^ 2 < 1 := hS.2.2.2.2

/-- Degenerate correlations with $\rho_{12}^2 \ge 1$ do not satisfy `IsSpecialScenario`. -/
theorem not_isSpecialScenario_of_sq_ρ₁₂_ge_one {net : FourNodeRelayChain}
    (h : 1 ≤ net.ρ₁₂ ^ 2) : ¬ net.IsSpecialScenario :=
  fun hS ↦ not_lt_of_ge h hS.2.2.2.2

end FourNodeRelayChain

/-- Canonical four-node relay chain instance realizing the special scenario with parameters
$(h_1, \rho_{12})$, where $h_2 = h_3 = h_1 / \sqrt{1 - \rho_{12}^2}$ and
$\rho_{13} = \rho_{23} = 0$. -/
def specialScenarioChain (h₁ ρ₁₂ : ℝ) : FourNodeRelayChain where
  h₁ := h₁
  h₂ := h₁ / Real.sqrt (1 - ρ₁₂ ^ 2)
  h₃ := h₁ / Real.sqrt (1 - ρ₁₂ ^ 2)
  ρ₁₂ := ρ₁₂
  ρ₁₃ := 0
  ρ₂₃ := 0
/-- Definitional unfolding of `specialScenarioChain`. -/
theorem specialScenarioChain_def (h₁ ρ₁₂ : ℝ) :
    specialScenarioChain h₁ ρ₁₂ =
      { h₁ := h₁
        h₂ := h₁ / Real.sqrt (1 - ρ₁₂ ^ 2)
        h₃ := h₁ / Real.sqrt (1 - ρ₁₂ ^ 2)
        ρ₁₂ := ρ₁₂
        ρ₁₃ := 0
        ρ₂₃ := 0 } := (rfl)

/-- First hop gain of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_h₁ (h₁ ρ₁₂ : ℝ) : (specialScenarioChain h₁ ρ₁₂).h₁ = h₁ := (rfl)
/-- Second hop gain of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_h₂ (h₁ ρ₁₂ : ℝ) :
    (specialScenarioChain h₁ ρ₁₂).h₂ = h₁ / Real.sqrt (1 - ρ₁₂ ^ 2) := (rfl)
/-- Third hop gain of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_h₃ (h₁ ρ₁₂ : ℝ) :
    (specialScenarioChain h₁ ρ₁₂).h₃ = h₁ / Real.sqrt (1 - ρ₁₂ ^ 2) := (rfl)
/-- Noise correlation $\rho_{12}$ of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_ρ₁₂ (h₁ ρ₁₂ : ℝ) : (specialScenarioChain h₁ ρ₁₂).ρ₁₂ = ρ₁₂ := (rfl)
/-- Noise correlation $\rho_{13} = 0$ of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_ρ₁₃ (h₁ ρ₁₂ : ℝ) : (specialScenarioChain h₁ ρ₁₂).ρ₁₃ = 0 := (rfl)
/-- Noise correlation $\rho_{23} = 0$ of `specialScenarioChain`. -/
@[simp, grind =]
theorem specialScenarioChain_ρ₂₃ (h₁ ρ₁₂ : ℝ) : (specialScenarioChain h₁ ρ₁₂).ρ₂₃ = 0 := (rfl)

/-- For $\rho_{12}^2 < 1$, `specialScenarioChain h₁ ρ₁₂` satisfies `IsSpecialScenario`. -/
theorem isSpecialScenario_specialScenarioChain (h₁ : ℝ) {ρ₁₂ : ℝ} (hρ : ρ₁₂ ^ 2 < 1) :
    (specialScenarioChain h₁ ρ₁₂).IsSpecialScenario := by
  have hpos : 0 ≤ 1 - ρ₁₂ ^ 2 := (sub_pos.mpr hρ).le
  refine ⟨rfl, rfl, ?_, ?_, hρ⟩ <;> simp [div_pow, Real.sq_sqrt hpos]

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-- In the special scenario, $\det K_Z = 1 - \rho_{12}^2$. -/
theorem det_noiseCorrMatrix_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.noiseCorrMatrix.det = 1 - net.ρ₁₂ ^ 2 := by
  rw [net.det_noiseCorrMatrix, hS.1, hS.2.1]; ring

/-- In the special scenario, the noise correlation matrix $K_Z$ is positive definite. -/
theorem posDef_noiseCorrMatrix_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.noiseCorrMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos net.isHermitian_noiseCorrMatrix fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (net.noiseCorrMatrix *ᵥ x) =
      (x 0 + net.ρ₁₂ * x 1) ^ 2 + (1 - net.ρ₁₂ ^ 2) * x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, noiseCorrMatrix_def, hS.1, hS.2.1]
    ring
  rw [hquad]
  have h1 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  by_cases hx1 : x 1 = 0
  · by_cases hx0 : x 0 = 0
    · have hx2 : x 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero hx2, sq_nonneg (x 0 + net.ρ₁₂ * x 1), sq_nonneg (x 1)]
    · have h0 : x 0 + net.ρ₁₂ * x 1 ≠ 0 := by simp [hx1, hx0]
      nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)]
  · nlinarith [mul_pos h1 (sq_pos_of_ne_zero hx1), sq_nonneg (x 0 + net.ρ₁₂ * x 1),
      sq_nonneg (x 2)]

end FourNodeRelayChain

/-- For $\rho_{12}^2 < 1$, the noise correlation matrix of `specialScenarioChain h₁ ρ₁₂` is
positive definite. -/
theorem posDef_noiseCorrMatrix_specialScenarioChain (h₁ : ℝ) {ρ₁₂ : ℝ} (hρ : ρ₁₂ ^ 2 < 1) :
    (specialScenarioChain h₁ ρ₁₂).noiseCorrMatrix.PosDef :=
  (specialScenarioChain h₁ ρ₁₂).posDef_noiseCorrMatrix_of_isSpecialScenario
    (isSpecialScenario_specialScenarioChain h₁ hρ)

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-- In the special scenario, $\overline{C}(\mathcal{S}_1) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBoundS1_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.cutSetBoundS1 = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [cutSetBoundS1_def, net.det_noiseCorrMatrix_of_isSpecialScenario hS, hS.2.1]
  simp

/-- In the special scenario, $\overline{C}(\mathcal{S}_2) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBoundS2_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.cutSetBoundS2 = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [cutSetBoundS2_def, hS.2.1, hS.2.2.1]
  simp

/-- In the special scenario, $\overline{C}(\mathcal{S}_3) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBoundS3_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.cutSetBoundS3 = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [cutSetBoundS3_def, hS.2.2.2.1]

/-- In the special scenario, all three active cut-set bounds coincide and
$\overline{C} = \frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBound_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.cutSetBound = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [cutSetBound_def, net.cutSetBoundS1_of_isSpecialScenario hS,
    net.cutSetBoundS2_of_isSpecialScenario hS,
    net.cutSetBoundS3_of_isSpecialScenario hS, min_self, min_self]

/-- In the special scenario, $\det K_\beta = (1 + q_1)(1 + q_2) - \rho_{12}^2$. -/
theorem det_matrixKbeta_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (q₁ q₂ : ℝ) :
    (net.matrixKbeta q₁ q₂).det = (1 + q₁) * (1 + q₂) - net.ρ₁₂ ^ 2 := by
  rw [net.det_matrixKbeta_eq_det_condCov, hS.1, hS.2.1]; ring

/-- Factored form of $\det K_\beta$ in the special scenario:
$\det K_\beta = (1 + q_2)(1 + q_1 - \frac{\rho_{12}^2}{1 + q_2})$. -/
theorem det_matrixKbeta_eq_mul_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) {q₁ q₂ : ℝ} (hq₂ : 1 + q₂ ≠ 0) :
    (net.matrixKbeta q₁ q₂).det =
      (1 + q₂) * (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) := by
  rw [net.det_matrixKbeta_of_isSpecialScenario hS]
  field_simp

/-- When $\rho_{12}^2 < 1$, $q_1 \ge 0$, and $q_2 \ge 0$, the effective noise variance
$1 + q_1 - \frac{\rho_{12}^2}{1 + q_2}$ on cut $\mathcal{S}_1$ is strictly positive (and bounded
below by $q_1 + (1 - \rho_{12}^2)$). -/
theorem one_add_sub_div_pos_of_sq_lt_one {net : FourNodeRelayChain}
    (hρ : net.ρ₁₂ ^ 2 < 1) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    0 < 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) := by
  have hq₂' : 0 < 1 + q₂ := by linarith
  have hdiv : net.ρ₁₂ ^ 2 / (1 + q₂) ≤ net.ρ₁₂ ^ 2 :=
    div_le_self (sq_nonneg net.ρ₁₂) (by linarith)
  linarith

/-- In the special scenario, the cut-$\mathcal{S}_1$ NNC rate simplifies to
$R(\mathcal{S}_1) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 + q_1 - \rho_{12}^2 / (1 + q_2)})$. -/
theorem nncRateS1_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS1 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂))) := by
  have hD_ne : 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) ≠ 0 :=
    (net.one_add_sub_div_pos_of_sq_lt_one hS.sq_ρ₁₂_lt_one hq₁ hq₂).ne'
  have hq₂_ne : 1 + q₂ ≠ 0 := by linarith
  rw [nncRateS1_def, hS.2.1, net.det_matrixKbeta_eq_mul_of_isSpecialScenario hS hq₂_ne]
  congr 3
  rw [div_eq_div_iff (mul_ne_zero hq₂_ne hD_ne) hD_ne]
  ring

/-- In the special scenario, the literal cut-$\mathcal{S}_2$ NNC rate simplifies to
$R_{\mathrm{lit}}(\mathcal{S}_2) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{(1 - \rho_{12}^2)(1 + q_2)}) -
\frac{1}{2}\log_2(1 + \frac{1}{q_1})$. -/
theorem nncRateS2Lit_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS2Lit q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / ((1 - net.ρ₁₂ ^ 2) * (1 + q₂))) -
        2⁻¹ * Real.logb 2 (1 + 1 / q₁) := by
  have h12_ne : 1 - net.ρ₁₂ ^ 2 ≠ 0 := (sub_pos.mpr hS.sq_ρ₁₂_lt_one).ne'
  have hq₂_ne : 1 + q₂ ≠ 0 := by linarith
  have hq₂_ne' : 1 + q₂ - 0 ^ 2 ≠ 0 := by linarith
  rw [nncRateS2Lit_def, hS.1, hS.2.1, hS.2.2.1, div_div]
  congr 4
  · rw [div_eq_div_iff (mul_ne_zero h12_ne hq₂_ne') (mul_ne_zero h12_ne hq₂_ne)]
    ring
  · rw [div_eq_div_iff hq₁.ne' hq₁.ne']
    ring

/-- In the special scenario, the exact cut-$\mathcal{S}_2$ NNC rate simplifies to
$R_{\mathrm{true}}(\mathcal{S}_2) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{(1 - \rho_{12}^2)(1 + q_2)}) -
\frac{1}{2}\log_2(1 + \frac{1 - \rho_{12}^2 / (1 + q_2)}{q_1})$. -/
theorem nncRateS2True_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.nncRateS2True q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / ((1 - net.ρ₁₂ ^ 2) * (1 + q₂))) -
        2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2 / (1 + q₂)) / q₁) := by
  have hq₂_ne : 1 + q₂ ≠ 0 := by linarith
  rw [nncRateS2True_def, hS.2.1, hS.2.2.1,
    net.det_matrixKbeta_eq_mul_of_isSpecialScenario hS hq₂_ne, div_div]
  congr 3
  · simp
  · simp only [sq, zero_mul, sub_zero]
    rw [mul_div_mul_left _ _ hq₂_ne]
    field_simp
    ring

/-- In the special scenario, the cut-$\mathcal{S}_3$ NNC rate simplifies to
$R(\mathcal{S}_3) =
\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2}) -
\frac{1}{2}\log_2(1 + \frac{q_1 + q_2 + 1 - \rho_{12}^2}{q_1 q_2})$. -/
theorem nncRateS3_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    net.nncRateS3 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂)) := by
  have hq12 : q₁ * q₂ ≠ 0 := (mul_pos hq₁ hq₂).ne'
  rw [nncRateS3_def, hS.1, hS.2.1, hS.2.2.2.1]
  congr 3
  field_simp
  ring

/-- Gap $\Delta(\mathcal{S}_1) = \overline{C}(\mathcal{S}_1) - R(\mathcal{S}_1)$ on cut
$\mathcal{S}_1$. -/
def gapS1 (q₁ q₂ : ℝ) : ℝ := net.cutSetBoundS1 - net.nncRateS1 q₁ q₂
/-- Definitional unfolding of `gapS1`. -/
theorem gapS1_def (q₁ q₂ : ℝ) :
    net.gapS1 q₁ q₂ = net.cutSetBoundS1 - net.nncRateS1 q₁ q₂ := (rfl)

/-- Literal gap $\Delta_{\mathrm{lit}}(\mathcal{S}_2) =
\overline{C}(\mathcal{S}_2) - R_{\mathrm{lit}}(\mathcal{S}_2)$ on cut $\mathcal{S}_2$. -/
def gapS2Lit (q₁ q₂ : ℝ) : ℝ := net.cutSetBoundS2 - net.nncRateS2Lit q₁ q₂
/-- Definitional unfolding of `gapS2Lit`. -/
theorem gapS2Lit_def (q₁ q₂ : ℝ) :
    net.gapS2Lit q₁ q₂ = net.cutSetBoundS2 - net.nncRateS2Lit q₁ q₂ := (rfl)

/-- Exact gap $\Delta_{\mathrm{true}}(\mathcal{S}_2) =
\overline{C}(\mathcal{S}_2) - R_{\mathrm{true}}(\mathcal{S}_2)$ on cut $\mathcal{S}_2$. -/
def gapS2True (q₁ q₂ : ℝ) : ℝ := net.cutSetBoundS2 - net.nncRateS2True q₁ q₂
/-- Definitional unfolding of `gapS2True`. -/
theorem gapS2True_def (q₁ q₂ : ℝ) :
    net.gapS2True q₁ q₂ = net.cutSetBoundS2 - net.nncRateS2True q₁ q₂ := (rfl)

/-- Gap $\Delta(\mathcal{S}_3) = \overline{C}(\mathcal{S}_3) - R(\mathcal{S}_3)$ on cut
$\mathcal{S}_3$. -/
def gapS3 (q₁ q₂ : ℝ) : ℝ := net.cutSetBoundS3 - net.nncRateS3 q₁ q₂
/-- Definitional unfolding of `gapS3`. -/
theorem gapS3_def (q₁ q₂ : ℝ) :
    net.gapS3 q₁ q₂ = net.cutSetBoundS3 - net.nncRateS3 q₁ q₂ := (rfl)

/-- Closed-form expression for $\Delta(\mathcal{S}_1)$ in the special scenario. -/
theorem gapS1_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    net.gapS1 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂))) := by
  rw [gapS1_def, net.cutSetBoundS1_of_isSpecialScenario hS,
    net.nncRateS1_of_isSpecialScenario hS hq₁ hq₂]

/-- Closed-form expression for $\Delta_{\mathrm{lit}}(\mathcal{S}_2)$ in the special scenario. -/
theorem gapS2Lit_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.gapS2Lit q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) +
        2⁻¹ * Real.logb 2 (1 + 1 / q₁) -
        2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / ((1 - net.ρ₁₂ ^ 2) * (1 + q₂))) := by
  rw [gapS2Lit_def, net.cutSetBoundS2_of_isSpecialScenario hS,
    net.nncRateS2Lit_of_isSpecialScenario hS hq₁ hq₂]
  ring

/-- Closed-form expression for $\Delta_{\mathrm{true}}(\mathcal{S}_2)$ in the special scenario. -/
theorem gapS2True_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    net.gapS2True q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) +
        2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2 / (1 + q₂)) / q₁) -
        2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / ((1 - net.ρ₁₂ ^ 2) * (1 + q₂))) := by
  rw [gapS2True_def, net.cutSetBoundS2_of_isSpecialScenario hS,
    net.nncRateS2True_of_isSpecialScenario hS hq₁ hq₂]
  ring

/-- Closed-form expression for $\Delta(\mathcal{S}_3)$ in the special scenario:
$\Delta(\mathcal{S}_3) =
\frac{1}{2}\log_2(1 + \frac{q_1 + q_2 + 1 - \rho_{12}^2}{q_1 q_2})$. -/
theorem gapS3_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    net.gapS3 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂)) := by
  rw [gapS3_def, net.cutSetBoundS3_of_isSpecialScenario hS,
    net.nncRateS3_of_isSpecialScenario hS hq₁ hq₂]
  ring

/-- Lower bound on the literal cut-$\mathcal{S}_2$ gap in the special scenario:
$\frac{1}{2}\log_2(1 + 1 / q_1) \le \Delta_{\mathrm{lit}}(\mathcal{S}_2)$. -/
theorem half_logb_one_add_inv_le_gapS2Lit {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 ≤ q₂) :
    2⁻¹ * Real.logb 2 (1 + 1 / q₁) ≤ net.gapS2Lit q₁ q₂ := by
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hq₂' : 0 < 1 + q₂ := by linarith
  have hdiv : net.h₁ ^ 2 / ((1 - net.ρ₁₂ ^ 2) * (1 + q₂)) ≤ net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) := by
    rw [← div_div]
    exact div_le_self (div_nonneg (sq_nonneg net.h₁) h12.le) (by linarith)
  have hlog := half_logb_one_add_le
    (div_nonneg (sq_nonneg net.h₁) (mul_pos h12 hq₂').le) hdiv
  rw [net.gapS2Lit_of_isSpecialScenario hS hq₁ hq₂]
  linarith

/-- Along the quantization noise trajectory $q_1 = q_2 = 1 - \rho_{12}^2$ in the special scenario,
the cut-$\mathcal{S}_1$ gap satisfies $\Delta(\mathcal{S}_1) \le \frac{1}{2}\log_2 3$. -/
theorem gapS1_le_half_logb_three_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.gapS1 (1 - net.ρ₁₂ ^ 2) (1 - net.ρ₁₂ ^ 2) ≤ 2⁻¹ * Real.logb 2 3 := by
  set δ : ℝ := 1 - net.ρ₁₂ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hδ1 : 0 < 1 + δ := by linarith
  rw [net.gapS1_of_isSpecialScenario hS hδ.le hδ.le]
  set D : ℝ := 1 + δ - net.ρ₁₂ ^ 2 / (1 + δ)
  have hD_eq : D = δ * (3 + δ) / (1 + δ) := by
    dsimp [D, δ]; field_simp; ring
  have hD_pos : 0 < D := by
    rw [hD_eq]; positivity
  have hD_le : D ≤ 3 * δ := by
    rw [hD_eq, div_le_iff₀ hδ1]
    nlinarith
  have hfrac : net.h₁ ^ 2 / (3 * δ) ≤ net.h₁ ^ 2 / D :=
    div_le_div_of_nonneg_left (sq_nonneg net.h₁) hD_pos hD_le
  have hmul : 1 + net.h₁ ^ 2 / δ ≤ 3 * (1 + net.h₁ ^ 2 / D) := by
    have h1 : 1 + net.h₁ ^ 2 / δ ≤ 3 * (1 + net.h₁ ^ 2 / (3 * δ)) := by
      have hne : δ ≠ 0 := hδ.ne'
      have : 3 * (1 + net.h₁ ^ 2 / (3 * δ)) = 3 + net.h₁ ^ 2 / δ := by field_simp
      linarith
    linarith
  have hpos1 : 0 < 1 + net.h₁ ^ 2 / δ := by positivity
  have hpos2 : 0 < 1 + net.h₁ ^ 2 / D := by positivity
  have hlog : Real.logb 2 (1 + net.h₁ ^ 2 / δ) ≤
      Real.logb 2 3 + Real.logb 2 (1 + net.h₁ ^ 2 / D) := by
    rw [← Real.logb_mul (by norm_num) hpos2.ne']
    exact Real.logb_le_logb_of_le (by norm_num) hpos1 hmul
  linarith

/-- Along the quantization noise trajectory $q_1 = q_2 = 1 - \rho_{12}^2$ in the special scenario,
the exact cut-$\mathcal{S}_2$ gap satisfies
$\Delta_{\mathrm{true}}(\mathcal{S}_2) \le \frac{1}{2}\log_2 6$. -/
theorem gapS2True_le_half_logb_six_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) :
    net.gapS2True (1 - net.ρ₁₂ ^ 2) (1 - net.ρ₁₂ ^ 2) ≤ 2⁻¹ * Real.logb 2 6 := by
  set δ : ℝ := 1 - net.ρ₁₂ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hδ_le_one : δ ≤ 1 := by dsimp [δ]; linarith [sq_nonneg net.ρ₁₂]
  have hδ1 : 0 < 1 + δ := by linarith
  rw [net.gapS2True_of_isSpecialScenario hS hδ hδ.le]
  have hpen : 1 + (1 - net.ρ₁₂ ^ 2 / (1 + δ)) / δ = (3 + δ) / (1 + δ) := by
    have hρ_eq : net.ρ₁₂ ^ 2 = 1 - δ := by dsimp [δ]; ring
    rw [hρ_eq]
    field_simp
    ring
  rw [hpen]
  have hpen_le : (3 + δ) / (1 + δ) ≤ 3 := by
    rw [div_le_iff₀ hδ1]; linarith
  have hpen_pos : 0 < (3 + δ) / (1 + δ) := by positivity
  have hlog_pen : Real.logb 2 ((3 + δ) / (1 + δ)) ≤ Real.logb 2 3 :=
    Real.logb_le_logb_of_le (by norm_num) hpen_pos hpen_le
  have hfwd_pos : 0 < 1 + net.h₁ ^ 2 / (δ * (1 + δ)) := by positivity
  have hcut_pos : 0 < 1 + net.h₁ ^ 2 / δ := by positivity
  have hcut_le : 1 + net.h₁ ^ 2 / δ ≤ 2 * (1 + net.h₁ ^ 2 / (δ * (1 + δ))) := by
    have h1 : 1 + net.h₁ ^ 2 / δ ≤ (1 + δ) * (1 + net.h₁ ^ 2 / (δ * (1 + δ))) := by
      have : (1 + δ) * (1 + net.h₁ ^ 2 / (δ * (1 + δ))) = 1 + δ + net.h₁ ^ 2 / δ := by
        field_simp
      linarith
    have h2 : (1 + δ) * (1 + net.h₁ ^ 2 / (δ * (1 + δ))) ≤
        2 * (1 + net.h₁ ^ 2 / (δ * (1 + δ))) :=
      mul_le_mul_of_nonneg_right (by linarith) hfwd_pos.le
    exact h1.trans h2
  have hlog_cut : Real.logb 2 (1 + net.h₁ ^ 2 / δ) ≤
      Real.logb 2 2 + Real.logb 2 (1 + net.h₁ ^ 2 / (δ * (1 + δ))) := by
    rw [← Real.logb_mul (by norm_num) hfwd_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) hcut_pos hcut_le
  have hlog6 : Real.logb 2 2 + Real.logb 2 3 = Real.logb 2 6 := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  linarith

/-- **Counterexample to the literal lower bound for the exact cut-$\mathcal{S}_2$ gap**: in the
special scenario with $1 - \rho_{12}^2 < 1 / 5$ (for example $\rho_{12} = 9 / 10$) and
$q_1 = q_2 = 1 - \rho_{12}^2$, the exact gap $\Delta_{\mathrm{true}}(\mathcal{S}_2)$ is strictly
smaller than $\frac{1}{2}\log_2(1 + 1 / q_1)$. -/
theorem gapS2True_lt_half_logb_one_add_inv_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (hsmall : 1 - net.ρ₁₂ ^ 2 < 1 / 5) :
    net.gapS2True (1 - net.ρ₁₂ ^ 2) (1 - net.ρ₁₂ ^ 2) <
      2⁻¹ * Real.logb 2 (1 + 1 / (1 - net.ρ₁₂ ^ 2)) := by
  have hδ : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hle := net.gapS2True_le_half_logb_six_of_isSpecialScenario hS
  have hgt : (6 : ℝ) < 1 + 1 / (1 - net.ρ₁₂ ^ 2) := by
    have : (5 : ℝ) < 1 / (1 - net.ρ₁₂ ^ 2) := by
      rw [lt_div_iff₀ hδ]; linarith
    linarith
  have hlog : Real.logb 2 6 < Real.logb 2 (1 + 1 / (1 - net.ρ₁₂ ^ 2)) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) hgt
  linarith

/-- Concrete numerical witness for the cut-$\mathcal{S}_2$ gap discrepancy: on
`specialScenarioChain 1 (9 / 10)` with $q_1 = q_2 = 19 / 100$, all standing hypotheses hold
($K_Z \succ 0$, $q_1 > 0$, $q_2 > 0$, `IsSpecialScenario`), yet
$\Delta_{\mathrm{true}}(\mathcal{S}_2) < \frac{1}{2}\log_2(1 + 1 / q_1)$. -/
theorem gapS2True_lt_half_logb_one_add_inv_example :
    (specialScenarioChain 1 (9 / 10)).noiseCorrMatrix.PosDef ∧
      (specialScenarioChain 1 (9 / 10)).IsSpecialScenario ∧
      (specialScenarioChain 1 (9 / 10)).gapS2True (19 / 100) (19 / 100) <
        2⁻¹ * Real.logb 2 (1 + 1 / (19 / 100 : ℝ)) := by
  have hρ : ((9 : ℝ) / 10) ^ 2 < 1 := by norm_num
  have hS := isSpecialScenario_specialScenarioChain 1 hρ
  refine ⟨posDef_noiseCorrMatrix_specialScenarioChain 1 hρ, hS, ?_⟩
  have hq : (19 : ℝ) / 100 = 1 - (specialScenarioChain 1 (9 / 10)).ρ₁₂ ^ 2 := by
    simp; norm_num
  rw [hq]
  exact (specialScenarioChain 1 (9 / 10)).gapS2True_lt_half_logb_one_add_inv_of_isSpecialScenario
    hS (by rw [specialScenarioChain_ρ₁₂]; norm_num)

/-- Lower bound on the cut-$\mathcal{S}_3$ gap in terms of $q_1$ in the special scenario:
$\frac{1}{2}\log_2(1 + 1 / q_1) \le \Delta(\mathcal{S}_3)$. -/
theorem half_logb_one_add_inv_q₁_le_gapS3 {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    2⁻¹ * Real.logb 2 (1 + 1 / q₁) ≤ net.gapS3 q₁ q₂ := by
  rw [net.gapS3_of_isSpecialScenario hS hq₁ hq₂]
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hle : 1 / q₁ ≤ (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂) := by
    rw [div_le_div_iff₀ hq₁ (mul_pos hq₁ hq₂)]
    nlinarith
  exact half_logb_one_add_le (by positivity) hle

/-- Lower bound on the cut-$\mathcal{S}_3$ gap in terms of $q_2$ in the special scenario:
$\frac{1}{2}\log_2(1 + 1 / q_2) \le \Delta(\mathcal{S}_3)$. -/
theorem half_logb_one_add_inv_q₂_le_gapS3 {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    2⁻¹ * Real.logb 2 (1 + 1 / q₂) ≤ net.gapS3 q₁ q₂ := by
  rw [net.gapS3_of_isSpecialScenario hS hq₁ hq₂]
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hle : 1 / q₂ ≤ (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂) := by
    rw [div_le_div_iff₀ hq₂ (mul_pos hq₁ hq₂)]
    nlinarith
  exact half_logb_one_add_le (by positivity) hle

private lemma sub_min_eq_max (c a b : ℝ) : c - min a b = max (c - a) (c - b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (by linarith)]
  · rw [min_eq_right hba, max_eq_right (by linarith)]

private lemma sub_min_three_eq_max (c r₁ r₂ r₃ : ℝ) :
    c - min (min r₁ r₂) r₃ = max (max (c - r₁) (c - r₂)) (c - r₃) := by
  rw [sub_min_eq_max, sub_min_eq_max]

/-- In the special scenario, $\overline{C} - R_{\mathrm{lit}}$ equals the maximum of the three cut
gaps $\max\{\Delta(\mathcal{S}_1), \Delta_{\mathrm{lit}}(\mathcal{S}_2), \Delta(\mathcal{S}_3)\}$.
-/
theorem cutSetBound_sub_nncRateLit_eq_max_gaps {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (q₁ q₂ : ℝ) :
    net.cutSetBound - net.nncRateLit q₁ q₂ =
      max (max (net.gapS1 q₁ q₂) (net.gapS2Lit q₁ q₂)) (net.gapS3 q₁ q₂) := by
  have hc1 : net.cutSetBound = net.cutSetBoundS1 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS1_of_isSpecialScenario hS]
  have hc2 : net.cutSetBound = net.cutSetBoundS2 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS2_of_isSpecialScenario hS]
  have hc3 : net.cutSetBound = net.cutSetBoundS3 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS3_of_isSpecialScenario hS]
  rw [nncRateLit_def, sub_min_three_eq_max, gapS1_def, gapS2Lit_def, gapS3_def, ← hc1, ← hc2, ← hc3]

/-- In the special scenario, $\overline{C} - R_{\mathrm{lit}}$ is bounded below by
$\max\{\Delta(\mathcal{S}_1), \Delta_{\mathrm{lit}}(\mathcal{S}_2), \Delta(\mathcal{S}_3)\}$. -/
theorem max_gaps_le_cutSetBound_sub_nncRateLit {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (q₁ q₂ : ℝ) :
    max (max (net.gapS1 q₁ q₂) (net.gapS2Lit q₁ q₂)) (net.gapS3 q₁ q₂) ≤
      net.cutSetBound - net.nncRateLit q₁ q₂ :=
  (net.cutSetBound_sub_nncRateLit_eq_max_gaps hS q₁ q₂).symm.le

/-- In the special scenario, $\overline{C} - R_{\mathrm{true}}$ equals the maximum of the three cut
gaps $\max\{\Delta(\mathcal{S}_1), \Delta_{\mathrm{true}}(\mathcal{S}_2), \Delta(\mathcal{S}_3)\}$.
-/
theorem cutSetBound_sub_nncRateTrue_eq_max_gaps {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (q₁ q₂ : ℝ) :
    net.cutSetBound - net.nncRateTrue q₁ q₂ =
      max (max (net.gapS1 q₁ q₂) (net.gapS2True q₁ q₂)) (net.gapS3 q₁ q₂) := by
  have hc1 : net.cutSetBound = net.cutSetBoundS1 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS1_of_isSpecialScenario hS]
  have hc2 : net.cutSetBound = net.cutSetBoundS2 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS2_of_isSpecialScenario hS]
  have hc3 : net.cutSetBound = net.cutSetBoundS3 := by
    rw [net.cutSetBound_of_isSpecialScenario hS, net.cutSetBoundS3_of_isSpecialScenario hS]
  rw [nncRateTrue_def, sub_min_three_eq_max, gapS1_def, gapS2True_def, gapS3_def,
    ← hc1, ← hc2, ← hc3]

/-- In the special scenario, $\overline{C} - R_{\mathrm{true}}$ is bounded below by
$\max\{\Delta(\mathcal{S}_1), \Delta_{\mathrm{true}}(\mathcal{S}_2), \Delta(\mathcal{S}_3)\}$. -/
theorem max_gaps_le_cutSetBound_sub_nncRateTrue {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (q₁ q₂ : ℝ) :
    max (max (net.gapS1 q₁ q₂) (net.gapS2True q₁ q₂)) (net.gapS3 q₁ q₂) ≤
      net.cutSetBound - net.nncRateTrue q₁ q₂ :=
  (net.cutSetBound_sub_nncRateTrue_eq_max_gaps hS q₁ q₂).symm.le

/-! ### 3. Unbounded Gap to the Cut-Set Bound as $\rho_{12}^2 \to 1$ -/

/-- If $\Delta(\mathcal{S}_1) \le \frac{1}{2}\log_2 M$ in the special scenario, then
$1 + \frac{h_1^2}{1 - \rho_{12}^2} \le
M (1 + \frac{h_1^2}{1 + q_1 - \rho_{12}^2 / (1 + q_2)})$. -/
theorem one_add_div_le_mul_of_gapS1_le {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ M : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hM : 0 < M)
    (hgap : net.gapS1 q₁ q₂ ≤ 2⁻¹ * Real.logb 2 M) :
    1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) ≤
      M * (1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂))) := by
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hD : 0 < 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) :=
    net.one_add_sub_div_pos_of_sq_lt_one hS.sq_ρ₁₂_lt_one hq₁ hq₂
  have hpos1 : 0 < 1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) := by positivity
  have hpos2 : 0 < 1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) := by positivity
  rw [net.gapS1_of_isSpecialScenario hS hq₁ hq₂] at hgap
  have hlog : Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) ≤
      Real.logb 2 (M * (1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)))) := by
    rw [Real.logb_mul hM.ne' hpos2.ne']
    linarith
  exact (Real.logb_le_logb (by norm_num) hpos1 (mul_pos hM hpos2)).mp hlog

/-- Quantitative vanishing of $(q_1, q_2)$ under a bounded cut-$\mathcal{S}_1$ gap: whenever
$\Delta(\mathcal{S}_1) \le \frac{1}{2}\log_2 M$ with $M > 1$ and
$2(M - 1)(1 - \rho_{12}^2) \le h_1^2$ ($h_1 \neq 0$), the quantization noise variances satisfy
$q_1 + \frac{\rho_{12}^2 q_2}{1 + q_2} \le 2 M (1 - \rho_{12}^2)$, forcing both $q_1 \to 0$ and
$q_2 \to 0$ as $\rho_{12}^2 \to 1$. -/
theorem q₁_add_le_of_gapS1_le {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario) (hh₁ : net.h₁ ≠ 0)
    {q₁ q₂ M : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hM : 1 < M)
    (hgap : net.gapS1 q₁ q₂ ≤ 2⁻¹ * Real.logb 2 M)
    (hregime : 2 * (M - 1) * (1 - net.ρ₁₂ ^ 2) ≤ net.h₁ ^ 2) :
    q₁ + net.ρ₁₂ ^ 2 * q₂ / (1 + q₂) ≤ 2 * M * (1 - net.ρ₁₂ ^ 2) := by
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hD : 0 < 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) :=
    net.one_add_sub_div_pos_of_sq_lt_one hS.sq_ρ₁₂_lt_one hq₁ hq₂
  have hh₁_pos : 0 < net.h₁ ^ 2 := sq_pos_of_ne_zero hh₁
  have hmul := net.one_add_div_le_mul_of_gapS1_le hS hq₁ hq₂ (by linarith) hgap
  have hsub : (net.h₁ ^ 2 - (M - 1) * (1 - net.ρ₁₂ ^ 2)) / (1 - net.ρ₁₂ ^ 2) ≤
      M * net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) := by
    have hlhs : (net.h₁ ^ 2 - (M - 1) * (1 - net.ρ₁₂ ^ 2)) / (1 - net.ρ₁₂ ^ 2) =
        1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) - M := by
      field_simp; ring
    have hrhs : M * (1 + net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂))) - M =
        M * net.h₁ ^ 2 / (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) := by ring
    linarith
  have hcross : (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) *
      (net.h₁ ^ 2 - (M - 1) * (1 - net.ρ₁₂ ^ 2)) ≤
      M * net.h₁ ^ 2 * (1 - net.ρ₁₂ ^ 2) := by
    have := (div_le_div_iff₀ h12 hD).mp hsub
    linarith
  have hhalf : (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) * (net.h₁ ^ 2 / 2) ≤
      M * net.h₁ ^ 2 * (1 - net.ρ₁₂ ^ 2) := by
    have : net.h₁ ^ 2 / 2 ≤ net.h₁ ^ 2 - (M - 1) * (1 - net.ρ₁₂ ^ 2) := by linarith
    exact (mul_le_mul_of_nonneg_left this hD.le).trans hcross
  have hD_le : 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) ≤ 2 * M * (1 - net.ρ₁₂ ^ 2) := by
    have h1 : (1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)) * net.h₁ ^ 2 ≤
        (2 * M * (1 - net.ρ₁₂ ^ 2)) * net.h₁ ^ 2 := by linarith
    exact le_of_mul_le_mul_right h1 hh₁_pos
  have hdecomp : 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂) =
      (1 - net.ρ₁₂ ^ 2) + (q₁ + net.ρ₁₂ ^ 2 * q₂ / (1 + q₂)) := by
    have : 1 + q₂ ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- **Universal quantization-independent lower bound on $\Delta(\mathcal{S}_1) +
\Delta(\mathcal{S}_3)$**: in the special scenario, for all quantization variances $q_1 > 0$,
$q_2 > 0$,
$\frac{1}{2}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2}) - \frac{1}{2}\log_2(1 + h_1^2) \le
\Delta(\mathcal{S}_1) + \Delta(\mathcal{S}_3)$. -/
theorem le_gapS1_add_gapS3_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2) ≤
      net.gapS1 q₁ q₂ + net.gapS3 q₁ q₂ := by
  set D : ℝ := 1 + q₁ - net.ρ₁₂ ^ 2 / (1 + q₂)
  set R₃ : ℝ := 1 + (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂)
  have h12 : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hS.sq_ρ₁₂_lt_one
  have hq₁_lt_D : q₁ < D := by
    dsimp [D]
    have : net.ρ₁₂ ^ 2 / (1 + q₂) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hD_pos : 0 < D := hq₁.trans hq₁_lt_D
  have hR₃_ge : 1 + 1 / q₁ ≤ R₃ := by
    dsimp [R₃]
    have : 1 / q₁ ≤ (q₁ + q₂ + 1 - net.ρ₁₂ ^ 2) / (q₁ * q₂) := by
      rw [div_le_div_iff₀ hq₁ (mul_pos hq₁ hq₂)]; nlinarith
    linarith
  have h1_le_R₃ : 1 ≤ R₃ := by
    have : 0 ≤ 1 / q₁ := by positivity
    linarith
  have hR₃_pos : 0 < R₃ := by linarith
  have hinv_D_le_R₃ : 1 / D ≤ R₃ := by
    have h1 : 1 / D ≤ 1 / q₁ := one_div_le_one_div_of_le hq₁ hq₁_lt_D.le
    linarith
  have hprod : 1 + net.h₁ ^ 2 / D ≤ (1 + net.h₁ ^ 2) * R₃ := by
    have hmul : net.h₁ ^ 2 * (1 / D) ≤ net.h₁ ^ 2 * R₃ :=
      mul_le_mul_of_nonneg_left hinv_D_le_R₃ (sq_nonneg net.h₁)
    linarith [div_eq_mul_one_div (net.h₁ ^ 2) D]
  have hpos_D : 0 < 1 + net.h₁ ^ 2 / D := by positivity
  have hpos_h₁ : 0 < 1 + net.h₁ ^ 2 := by positivity
  have hlog : Real.logb 2 (1 + net.h₁ ^ 2 / D) ≤
      Real.logb 2 (1 + net.h₁ ^ 2) + Real.logb 2 R₃ := by
    rw [← Real.logb_mul hpos_h₁.ne' hR₃_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) hpos_D hprod
  rw [net.gapS1_of_isSpecialScenario hS hq₁.le hq₂.le,
    net.gapS3_of_isSpecialScenario hS hq₁ hq₂]
  change 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2) ≤
    (2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / D)) +
      2⁻¹ * Real.logb 2 R₃
  linarith

/-- Consequently, $\max\{\Delta(\mathcal{S}_1), \Delta(\mathcal{S}_3)\}$ is universally bounded
below by $\frac{1}{4}\log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2}) - \frac{1}{4}\log_2(1 + h_1^2)$
uniformly over all $q_1 > 0$ and $q_2 > 0$. -/
theorem le_max_gapS1_gapS3_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2) ≤
      max (net.gapS1 q₁ q₂) (net.gapS3 q₁ q₂) := by
  have hsum := net.le_gapS1_add_gapS3_of_isSpecialScenario hS hq₁ hq₂
  have h1 : net.gapS1 q₁ q₂ ≤ max (net.gapS1 q₁ q₂) (net.gapS3 q₁ q₂) := le_max_left _ _
  have h3 : net.gapS3 q₁ q₂ ≤ max (net.gapS1 q₁ q₂) (net.gapS3 q₁ q₂) := le_max_right _ _
  linarith

/-- Universal quantization-independent lower bound on the gap $\overline{C} - R_{\mathrm{true}}$
in the special scenario. -/
theorem le_cutSetBound_sub_nncRateTrue_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2) ≤
      net.cutSetBound - net.nncRateTrue q₁ q₂ := by
  refine (net.le_max_gapS1_gapS3_of_isSpecialScenario hS hq₁ hq₂).trans ?_
  rw [net.cutSetBound_sub_nncRateTrue_eq_max_gaps hS q₁ q₂]
  exact max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

/-- Universal quantization-independent lower bound on the gap $\overline{C} - R_{\mathrm{lit}}$
in the special scenario. -/
theorem le_cutSetBound_sub_nncRateLit_of_isSpecialScenario {net : FourNodeRelayChain}
    (hS : net.IsSpecialScenario)
    {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        4⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2) ≤
      net.cutSetBound - net.nncRateLit q₁ q₂ := by
  refine (net.le_max_gapS1_gapS3_of_isSpecialScenario hS hq₁ hq₂).trans ?_
  rw [net.cutSetBound_sub_nncRateLit_eq_max_gaps hS q₁ q₂]
  exact max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)

end FourNodeRelayChain

/-- **Unbounded Gap of Noisy Network Coding to the Cut-Set Upper Bound**: for every nonzero source
channel gain $h_1 \neq 0$ and every finite bound $B \in \mathbb{R}$, there exists $\delta > 0$ such
that for every noise correlation $\rho_{12}$ with $\rho_{12}^2 < 1$ and $1 - \rho_{12}^2 < \delta$,
and for all positive quantization noise variances $q_1 > 0$ and $q_2 > 0$, both the exact NNC rate
`nncRateTrue` and the literal NNC rate `nncRateLit` on `specialScenarioChain h₁ ρ₁₂` have a gap to
`cutSetBound` strictly exceeding $B$. -/
theorem exists_delta_cutSetBound_sub_nncRate_gt {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (B : ℝ) :
    ∃ δ > 0, ∀ ρ₁₂ : ℝ, ρ₁₂ ^ 2 < 1 → 1 - ρ₁₂ ^ 2 < δ →
      ∀ q₁ > 0, ∀ q₂ > 0,
        B < (specialScenarioChain h₁ ρ₁₂).cutSetBound -
            (specialScenarioChain h₁ ρ₁₂).nncRateTrue q₁ q₂ ∧
          B < (specialScenarioChain h₁ ρ₁₂).cutSetBound -
            (specialScenarioChain h₁ ρ₁₂).nncRateLit q₁ q₂ := by
  let E : ℝ := 4 * B + Real.logb 2 (1 + h₁ ^ 2)
  have hh₁_pos : 0 < h₁ ^ 2 := sq_pos_of_ne_zero hh₁
  have hpow_pos : 0 < (2 : ℝ) ^ E := Real.rpow_pos_of_pos (by norm_num) E
  refine ⟨h₁ ^ 2 / (2 : ℝ) ^ E, div_pos hh₁_pos hpow_pos, ?_⟩
  intro ρ₁₂ hρ hδ q₁ hq₁ q₂ hq₂
  have h12 : 0 < 1 - ρ₁₂ ^ 2 := sub_pos.mpr hρ
  have hpow_lt : (2 : ℝ) ^ E < 1 + h₁ ^ 2 / (1 - ρ₁₂ ^ 2) := by
    have hlt : (2 : ℝ) ^ E < h₁ ^ 2 / (1 - ρ₁₂ ^ 2) :=
      (lt_div_iff₀ h12).mpr (by linarith [(lt_div_iff₀ hpow_pos).mp hδ])
    linarith
  have hlog : E < Real.logb 2 (1 + h₁ ^ 2 / (1 - ρ₁₂ ^ 2)) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpow_pos hpow_lt
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hB : B < 4⁻¹ * Real.logb 2 (1 + h₁ ^ 2 / (1 - ρ₁₂ ^ 2)) -
      4⁻¹ * Real.logb 2 (1 + h₁ ^ 2) := by
    dsimp [E] at hlog
    linarith
  have hS := isSpecialScenario_specialScenarioChain h₁ hρ
  exact ⟨hB.trans_le
      ((specialScenarioChain h₁ ρ₁₂).le_cutSetBound_sub_nncRateTrue_of_isSpecialScenario
        hS hq₁ hq₂),
    hB.trans_le
      ((specialScenarioChain h₁ ρ₁₂).le_cutSetBound_sub_nncRateLit_of_isSpecialScenario
        hS hq₁ hq₂)⟩

end Papers.arxiv_1110_5000
end
