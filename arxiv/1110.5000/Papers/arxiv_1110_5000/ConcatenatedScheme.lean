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
# An Optimal Concatenated Scheme for the Four-Node Gaussian Relay Chain Network

This module formalizes Section IV and Figure 2 of Lei Zhou and Wei Yu, *"On Noisy Network Coding
for a Gaussian Relay Chain Network with Correlated Noises"* (`arXiv:1110.5000v1`, lines 443–557).
When the destination noise $Z_3$ is independent of the relay noises $(Z_1, Z_2)$
($\rho_{13} = \rho_{23} = 0$), concatenating a correlation-aware noisy network coding (NNC) first
stage across the three-node Gaussian relay channel $X \to Y_1 : X_1 \to Y_2$ with a
decode-and-forward (DF) second stage across $X_2 \to Y_3$ achieves the cut-set capacity upper bound
$\overline{C}$ to within half a bit ($1/2$ bit), whereas full four-node noisy network coding remains
uniformly bounded as $\rho_{12} \to \pm 1$.

## Main declarations

* First relaying stage (three-node Gaussian relay channel $X \to Y_1 : X_1 \to Y_2$):
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut2ForwardCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.posDef_firstStageCut2ForwardCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_firstStageCut2ForwardCov`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut2PenaltyCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.posDef_firstStageCut2PenaltyCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_firstStageCut2PenaltyCov`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut2Rate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_firstStageCut2_eq`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageNoiseCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.det_firstStageNoiseCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.posDef_firstStageNoiseCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut1JointCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.posDef_firstStageCut1JointCov`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_firstStageCut1JointCov`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut1ExactRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut1Rate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut1ExactRate_eq_sub`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageCut1Rate_le_firstStageCut1ExactRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageExactRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.firstStageRate_le_firstStageExactRate`.
* Second relaying stage (decode-and-forward) and concatenated rate:
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.secondStageRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.secondStageRate_eq_cutSetBoundS3`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.mutualInfoBits_cutS3_eq_secondStageRate`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.concatRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatExactRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatRate_eq_min_firstStageRate`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatRate_le_concatExactRate`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound_of_independent_third_noise`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatGapBound`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound_sub_concatRate_le_concatGapBound`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound_sub_concatExactRate_le_concatGapBound`.
* Optimal correlation-aware quantization level $\mathsf{q}_1^* = 1 - \rho_{12}^2$ and Half-Bit Gap
  Theorem:
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.optimalQuantLevel`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.optimalQuantLevel_pos`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.strictMonoOn_concatPenalty1`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.strictAntiOn_concatPenalty2`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatPenalty_eq_iff_optimalQuantLevel`.
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.concatGapBound_optimalQuantLevel`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.half_le_concatGapBound`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.concatGapBound_eq_half_iff`.
  * `FourNodeRelayChain.cutSetBound_sub_concatRate_optimalQuantLevel_le_half`,
    `FourNodeRelayChain.cutSetBound_sub_concatExactRate_optimalQuantLevel_le_half`,
    `FourNodeRelayChain.cutSetBound_sub_concatRate_optimalQuantLevel_eq_half`,
    `FourNodeRelayChain.cutSetBound_sub_concatExactRate_optimalQuantLevel_eq_half`,
    `FourNodeRelayChain.half_le_cutSetBound_sub_of_le_concatExactRate`,
    `FourNodeRelayChain.not_cutSetBound_sub_lt_half_of_le_concatExactRate`.
* Figure 2 numerical and asymptotic separation benchmark:
  * `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS1_optimalQuantLevel_one`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS1_optimalQuantLevel_one_le`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateLit_optimalQuantLevel_one_le`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateTrue_optimalQuantLevel_one_le`,
    `Papers.arxiv_1110_5000.FourNodeRelayChain.fig2_asymptotic_separation`.

## Source correspondence

* Section IV, Equations (20)–(21) (`cwit2011.tex`, lines 476–494):
  `firstStageCut2ForwardCov`, `firstStageCut2PenaltyCov`, `firstStageCut2Rate`,
  `firstStageNoiseCov`, `firstStageCut1JointCov`, `firstStageCut1ExactRate`,
  `firstStageCut1Rate`, `firstStageRate`, `firstStageExactRate`.
* Section IV, Equations (22)–(25) (`cwit2011.tex`, lines 495–522):
  `secondStageRate`, `concatRate`, `concatExactRate`, `cutSetBound_of_independent_third_noise`,
  `concatGapBound`, `cutSetBound_sub_concatRate_le_concatGapBound`,
  `cutSetBound_sub_concatExactRate_le_concatGapBound`.
* Section IV, Equation (26) and lines 523–534 (`cwit2011.tex`, lines 523–534):
  `optimalQuantLevel`, `strictMonoOn_concatPenalty1`, `strictAntiOn_concatPenalty2`,
  `concatPenalty_eq_iff_optimalQuantLevel`, `concatGapBound_optimalQuantLevel`,
  `half_le_concatGapBound`, `concatGapBound_eq_half_iff`,
  `cutSetBound_sub_concatRate_optimalQuantLevel_le_half`,
  `cutSetBound_sub_concatExactRate_optimalQuantLevel_le_half`,
  `cutSetBound_sub_concatRate_optimalQuantLevel_eq_half`,
  `cutSetBound_sub_concatExactRate_optimalQuantLevel_eq_half`.
* Section IV, Figure 2 (`cwit2011.tex`, lines 536–549):
  `nncRateS1_optimalQuantLevel_one`, `nncRateS1_optimalQuantLevel_one_le`,
  `nncRateLit_optimalQuantLevel_one_le`, `nncRateTrue_optimalQuantLevel_one_le`,
  `fig2_asymptotic_separation`.

## Formalization notes

* In Section IV, line 529 (`cwit2011.tex`, line 529), substituting the optimal quantization level
  $\mathsf{q}_1^* = 1 - \rho_{12}^2$ into Equation (25) is written as
  the strict inequality $\overline{C} - R < \frac{1}{2}$, whereas the adjacent prose (lines 44, 99,
  454, and 556) and Figure 2 state "within half a bit". In base-$2$ bits ($\log = \log_2$, as
  used in Figure 2), $\frac{1}{2} \log_2(1 + 1) = \frac{1}{2}$ holds with equality, and under the
  balanced channel parameterization $h_2^2 = h_3^2 = h_1^2 / (1 - \rho_{12}^2)$, the gap
  $\overline{C} - R$ at $\mathsf{q}_1^*$ is identically $\frac{1}{2}$ bit (so
  $\overline{C} - R \le \frac{1}{2}$ in bits, while in natural-log nats
  $\frac{1}{2} \ln 2 < \frac{1}{2}$). Both the non-strict half-bit bound and the exact half-bit
  equality in the balanced regime are formalized here. See `Papers/arxiv_1110_5000/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_1110_5000

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-! ### 1. First Relaying Stage: Three-Node Gaussian Relay Channel $X \to Y_1 : X_1 \to Y_2$ -/

private lemma posDef_unit_scalar {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ v).PosDef := by
  have hHerm : (Matrix.of fun _ _ : Unit ↦ v).IsHermitian := by ext _ _; rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, star_trivial,
    Matrix.of_apply]
  nlinarith [sq_pos_of_ne_zero hx0]

/-- Joint Gaussian covariance matrix of $(X_1, h_2 X_1 + Z_2)$ on `Unit ⊕ Unit` for the forward
mutual information $I(X, X_1; Y_2) = I(X_1; Y_2)$ in the first-stage cut $\{X, X_1\}$. -/
def firstStageCut2ForwardCov : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1)
    (Matrix.of fun _ _ : Unit ↦ net.h₂) (1 : Matrix Unit Unit ℝ)

/-- Definitional unfolding of `firstStageCut2ForwardCov`. -/
theorem firstStageCut2ForwardCov_def :
    net.firstStageCut2ForwardCov =
      linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1)
        (Matrix.of fun _ _ : Unit ↦ net.h₂) (1 : Matrix Unit Unit ℝ) := (rfl)

/-- `net.firstStageCut2ForwardCov` is positive definite. -/
theorem posDef_firstStageCut2ForwardCov : net.firstStageCut2ForwardCov.PosDef :=
  posDef_linearChannelJointCov (posDef_unit_scalar zero_lt_one) _ Matrix.PosDef.one

/-- The Gaussian block mutual information of `net.firstStageCut2ForwardCov` equals
$\frac{1}{2} \log_2(1 + h_2^2)$. -/
theorem mutualInfoBits_firstStageCut2ForwardCov :
    mutualInfoBits ((multivariateGaussian 0 net.firstStageCut2ForwardCov).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2) := by
  rw [firstStageCut2ForwardCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_scalar zero_lt_one) _ Matrix.PosDef.one,
    Matrix.det_one, div_one, Matrix.det_unique]
  congr 2; simp [Matrix.mul_apply]; ring

/-- Joint Gaussian covariance matrix on `Unit ⊕ Unit` of the conditional compression pair
$(Z_1 \mid Z_2, Z_1 + \hat{Z}_1 \mid Z_2)$ with conditional noise variance
$\mathrm{Var}(Z_1 \mid Z_2) = 1 - \rho_{12}^2$ and quantization variance $q_1$, representing the
compression penalty $I(Y_1; \hat{Y}_1 \mid X, X_1, Y_2)$ on the first-stage cut $\{X, X_1\}$. -/
def firstStageCut2PenaltyCov (q₁ : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1 - net.ρ₁₂ ^ 2)
    (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ : Unit ↦ q₁)

/-- Definitional unfolding of `firstStageCut2PenaltyCov`. -/
theorem firstStageCut2PenaltyCov_def (q₁ : ℝ) :
    net.firstStageCut2PenaltyCov q₁ =
      linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1 - net.ρ₁₂ ^ 2)
        (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ : Unit ↦ q₁) := (rfl)

/-- When $\rho_{12}^2 < 1$ and $0 < q_1$, `net.firstStageCut2PenaltyCov q₁` is positive definite. -/
theorem posDef_firstStageCut2PenaltyCov {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) : (net.firstStageCut2PenaltyCov q₁).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_scalar (sub_pos.mpr hρ)) _ (posDef_unit_scalar hq₁)

/-- For $\rho_{12}^2 < 1$ and $0 < q_1$, the Gaussian block mutual information of
`net.firstStageCut2PenaltyCov q₁` equals $\frac{1}{2} \log_2(1 + \frac{1 - \rho_{12}^2}{q_1})$. -/
theorem mutualInfoBits_firstStageCut2PenaltyCov {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    mutualInfoBits ((multivariateGaussian 0 (net.firstStageCut2PenaltyCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) := by
  rw [firstStageCut2PenaltyCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_scalar (sub_pos.mpr hρ)) _
      (posDef_unit_scalar hq₁),
    Matrix.det_unique, Matrix.det_unique]
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply,
    Matrix.of_apply]
  rw [add_comm (1 - net.ρ₁₂ ^ 2) q₁, add_div, div_self hq₁.ne']

/-- First-stage noisy network coding rate constraint on the relay cut $\{X, X_1\}$:
$\frac{1}{2} \log_2(1 + h_2^2) - \frac{1}{2} \log_2(1 + \frac{1 - \rho_{12}^2}{q_1})$. -/
def firstStageCut2Rate (q₁ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2) - 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁)

/-- Definitional unfolding of `firstStageCut2Rate`. -/
theorem firstStageCut2Rate_def (q₁ : ℝ) :
    net.firstStageCut2Rate q₁ =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2) - 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) := (rfl)

/-- The difference between the forward Gaussian mutual information $I(X, X_1; Y_2)$ and the
conditional compression penalty $I(Y_1; \hat{Y}_1 \mid X, X_1, Y_2)$ equals
`net.firstStageCut2Rate q₁`. -/
theorem mutualInfoBits_firstStageCut2_eq {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    mutualInfoBits ((multivariateGaussian 0 net.firstStageCut2ForwardCov).map
        EuclideanSpace.sumEquivProd) -
      mutualInfoBits ((multivariateGaussian 0 (net.firstStageCut2PenaltyCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      net.firstStageCut2Rate q₁ := by
  rw [net.mutualInfoBits_firstStageCut2ForwardCov,
    net.mutualInfoBits_firstStageCut2PenaltyCov hρ hq₁, firstStageCut2Rate_def]

/-- The $2 \times 2$ effective noise-plus-quantization covariance matrix of
$(Z_1 + \hat{Z}_1, Z_2)$ in the first relaying stage $X \to Y_1 : X_1 \to Y_2$. -/
def firstStageNoiseCov (q₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + q₁, net.ρ₁₂], ![net.ρ₁₂, 1]]

/-- Definitional unfolding of `firstStageNoiseCov`. -/
theorem firstStageNoiseCov_def (q₁ : ℝ) :
    net.firstStageNoiseCov q₁ = Matrix.of ![![1 + q₁, net.ρ₁₂], ![net.ρ₁₂, 1]] := (rfl)

/-- `net.firstStageNoiseCov q₁` is symmetric. -/
theorem isSymm_firstStageNoiseCov (q₁ : ℝ) : (net.firstStageNoiseCov q₁).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `net.firstStageNoiseCov q₁` is Hermitian. -/
theorem isHermitian_firstStageNoiseCov (q₁ : ℝ) : (net.firstStageNoiseCov q₁).IsHermitian :=
  net.isSymm_firstStageNoiseCov q₁

/-- Closed-form determinant of `net.firstStageNoiseCov q₁`:
$\det(\mathrm{firstStageNoiseCov}(q_1)) = 1 - \rho_{12}^2 + q_1$. -/
theorem det_firstStageNoiseCov (q₁ : ℝ) :
    (net.firstStageNoiseCov q₁).det = 1 - net.ρ₁₂ ^ 2 + q₁ := by
  rw [Matrix.det_fin_two, firstStageNoiseCov_def]; simp; ring

/-- When $\rho_{12}^2 < 1$ and $0 \le q_1$, `net.firstStageNoiseCov q₁` is positive definite. -/
theorem posDef_firstStageNoiseCov {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) : (net.firstStageNoiseCov q₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (net.isHermitian_firstStageNoiseCov q₁)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (net.firstStageNoiseCov q₁ *ᵥ x) =
      (1 - net.ρ₁₂ ^ 2 + q₁) * x 0 ^ 2 + (net.ρ₁₂ * x 0 + x 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, firstStageNoiseCov_def]; ring
  rw [hquad]
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 + q₁ := by linarith
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    have hsq : 0 < (net.ρ₁₂ * x 0 + x 1) ^ 2 := by rw [hx0, mul_zero, zero_add]; positivity
    nlinarith [sq_nonneg (x 0)]
  · nlinarith [mul_pos hd (sq_pos_of_ne_zero hx0), sq_nonneg (net.ρ₁₂ * x 0 + x 1)]

/-- Joint Gaussian covariance matrix of $(X, (h_1 X + Z_1 + \hat{Z}_1, Z_2))$ on `Unit ⊕ Fin 2`
representing the conditional mutual information $I(X; Y_2, \hat{Y}_1 \mid X_1)$ on the first-stage
source cut $\{X\}$. -/
def firstStageCut1JointCov (q₁ : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1)
    (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) (net.firstStageNoiseCov q₁)

/-- Definitional unfolding of `firstStageCut1JointCov`. -/
theorem firstStageCut1JointCov_def (q₁ : ℝ) :
    net.firstStageCut1JointCov q₁ =
      linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ 1)
        (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) (net.firstStageNoiseCov q₁) := (rfl)

/-- When $\rho_{12}^2 < 1$ and $0 \le q_1$, `net.firstStageCut1JointCov q₁` is positive definite. -/
theorem posDef_firstStageCut1JointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) : (net.firstStageCut1JointCov q₁).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_scalar zero_lt_one) _
    (net.posDef_firstStageNoiseCov hρ hq₁)

/-- For $\rho_{12}^2 < 1$ and $0 \le q_1$, the Gaussian block mutual information
$I(X; Y_2, \hat{Y}_1 \mid X_1)$ equals
$\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2 + q_1})$. -/
theorem mutualInfoBits_firstStageCut1JointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    mutualInfoBits ((multivariateGaussian 0 (net.firstStageCut1JointCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2 + q₁)) := by
  have hN := net.posDef_firstStageNoiseCov hρ hq₁
  rw [firstStageCut1JointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_scalar zero_lt_one) _ hN]
  have hdet : ((Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₁ else 0) *
      (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) *
      (Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₁ else 0)ᵀ +
      net.firstStageNoiseCov q₁).det =
      (1 - net.ρ₁₂ ^ 2 + q₁) + net.h₁ ^ 2 := by
    rw [Matrix.det_fin_two, firstStageNoiseCov_def]; simp [Matrix.mul_apply]; ring
  have hd : 1 - net.ρ₁₂ ^ 2 + q₁ ≠ 0 := by linarith
  rw [hdet, net.det_firstStageNoiseCov, add_div, div_self hd]

/-- Exact Gaussian mutual information rate $I(X; Y_2, \hat{Y}_1 \mid X_1) =
\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2 + q_1})$ on the first-stage source cut $\{X\}$.
-/
def firstStageCut1ExactRate (q₁ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2 + q₁))

/-- Definitional unfolding of `firstStageCut1ExactRate`. -/
theorem firstStageCut1ExactRate_def (q₁ : ℝ) :
    net.firstStageCut1ExactRate q₁ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2 + q₁)) := (rfl)

/-- The Gaussian block mutual information of `net.firstStageCut1JointCov q₁` equals
`net.firstStageCut1ExactRate q₁`. -/
theorem mutualInfoBits_firstStageCut1_eq {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    mutualInfoBits ((multivariateGaussian 0 (net.firstStageCut1JointCov q₁)).map
        EuclideanSpace.sumEquivProd) =
      net.firstStageCut1ExactRate q₁ :=
  net.mutualInfoBits_firstStageCut1JointCov hρ hq₁

/-- Separated lower-bound rate expression on the first-stage source cut $\{X\}$:
$\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2}) -
\frac{1}{2} \log_2(1 + \frac{q_1}{1 - \rho_{12}^2})$. -/
def firstStageCut1Rate (q₁ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
    2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2))

/-- Definitional unfolding of `firstStageCut1Rate`. -/
theorem firstStageCut1Rate_def (q₁ : ℝ) :
    net.firstStageCut1Rate q₁ =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) := (rfl)

/-- Exact difference-of-logarithms decomposition of `firstStageCut1ExactRate`:
$\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2 + q_1}) =
\frac{1}{2} \log_2(1 + \frac{h_1^2 + q_1}{1 - \rho_{12}^2}) -
\frac{1}{2} \log_2(1 + \frac{q_1}{1 - \rho_{12}^2})$. -/
theorem firstStageCut1ExactRate_eq_sub {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    net.firstStageCut1ExactRate q₁ =
      2⁻¹ * Real.logb 2 (1 + (net.h₁ ^ 2 + q₁) / (1 - net.ρ₁₂ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) := by
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  have hdq : 0 < 1 - net.ρ₁₂ ^ 2 + q₁ := by linarith
  have hnum : 0 < 1 + (net.h₁ ^ 2 + q₁) / (1 - net.ρ₁₂ ^ 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (add_nonneg (sq_nonneg net.h₁) hq₁) hd.le)
  have hden : 0 < 1 + q₁ / (1 - net.ρ₁₂ ^ 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hq₁ hd.le)
  have hrat : 1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2 + q₁) =
      (1 + (net.h₁ ^ 2 + q₁) / (1 - net.ρ₁₂ ^ 2)) / (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) := by
    field_simp [hd.ne', hdq.ne']; ring
  rw [firstStageCut1ExactRate_def, hrat, Real.logb_div hnum.ne' hden.ne', mul_sub]

/-- The separated first-cut rate `net.firstStageCut1Rate q₁` is a sound achievable lower bound on
the exact first-cut mutual information `net.firstStageCut1ExactRate q₁`. -/
theorem firstStageCut1Rate_le_firstStageCut1ExactRate {net : FourNodeRelayChain}
    (hρ : net.ρ₁₂ ^ 2 < 1) {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    net.firstStageCut1Rate q₁ ≤ net.firstStageCut1ExactRate q₁ := by
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  rw [net.firstStageCut1ExactRate_eq_sub hρ hq₁, firstStageCut1Rate_def]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _
  refine Real.logb_le_logb_of_le (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg net.h₁) hd.le)) ?_
  linarith [div_le_div_of_nonneg_right (le_add_of_nonneg_right hq₁ : net.h₁ ^ 2 ≤ net.h₁ ^ 2 + q₁)
    hd.le]

/-- First-stage achievable rate $\min\{\mathrm{firstStageCut1Rate}(q_1),
\mathrm{firstStageCut2Rate}(q_1)\}$ for decoding at the second relay node $Y_2$. -/
def firstStageRate (q₁ : ℝ) : ℝ :=
  min (net.firstStageCut1Rate q₁) (net.firstStageCut2Rate q₁)

/-- Definitional unfolding of `firstStageRate`. -/
theorem firstStageRate_def (q₁ : ℝ) :
    net.firstStageRate q₁ = min (net.firstStageCut1Rate q₁) (net.firstStageCut2Rate q₁) := (rfl)

/-- Exact first-stage noisy network coding rate $\min\{I(X; Y_2, \hat{Y}_1 \mid X_1),
I(X, X_1; Y_2) - I(Y_1; \hat{Y}_1 \mid X, X_1, Y_2)\}$ for decoding at $Y_2$. -/
def firstStageExactRate (q₁ : ℝ) : ℝ :=
  min (net.firstStageCut1ExactRate q₁) (net.firstStageCut2Rate q₁)

/-- Definitional unfolding of `firstStageExactRate`. -/
theorem firstStageExactRate_def (q₁ : ℝ) :
    net.firstStageExactRate q₁ =
      min (net.firstStageCut1ExactRate q₁) (net.firstStageCut2Rate q₁) := (rfl)

/-- For $\rho_{12}^2 < 1$ and $0 \le q_1$, `net.firstStageRate q₁ ≤ net.firstStageExactRate q₁`. -/
theorem firstStageRate_le_firstStageExactRate {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    net.firstStageRate q₁ ≤ net.firstStageExactRate q₁ :=
  min_le_min_right _ (net.firstStageCut1Rate_le_firstStageCut1ExactRate hρ hq₁)

/-! ### 2. Second Relaying Stage (Decode-and-Forward) & Concatenated Rate -/

/-- Second-stage decode-and-forward rate $\frac{1}{2} \log_2(1 + h_3^2)$ from the second relay node
$X_2$ to the destination $Y_3$. -/
def secondStageRate : ℝ := 2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2)

/-- Definitional unfolding of `secondStageRate`. -/
theorem secondStageRate_def : net.secondStageRate = 2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) := (rfl)

/-- The second-stage decode-and-forward rate coincides with the third cut-set bound
$\overline{C}(\mathcal{S}_3)$. -/
theorem secondStageRate_eq_cutSetBoundS3 : net.secondStageRate = net.cutSetBoundS3 := by
  rw [secondStageRate_def, cutSetBoundS3_def]

/-- The Gaussian mutual information $I(X_2; Y_3)$ at unit transmit power equals
`net.secondStageRate`. -/
theorem mutualInfoBits_cutS3_eq_secondStageRate :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS3JointCov 1)).map
        EuclideanSpace.sumEquivProd) = net.secondStageRate := by
  rw [net.mutualInfoBits_cutS3JointCov_one, net.secondStageRate_eq_cutSetBoundS3]

/-- Achievable rate of the concatenated NNC-plus-DF scheme with separated first-cut rate expression:
$\min\{\mathrm{firstStageCut1Rate}(q_1), \mathrm{firstStageCut2Rate}(q_1),
\mathrm{secondStageRate}\}$. -/
def concatRate (q₁ : ℝ) : ℝ :=
  min (min (net.firstStageCut1Rate q₁) (net.firstStageCut2Rate q₁)) net.secondStageRate

/-- Definitional unfolding of `concatRate`. -/
theorem concatRate_def (q₁ : ℝ) :
    net.concatRate q₁ =
      min (min (net.firstStageCut1Rate q₁) (net.firstStageCut2Rate q₁)) net.secondStageRate := (rfl)

/-- `net.concatRate q₁` is the minimum of the first-stage rate `net.firstStageRate q₁` and the
second-stage rate `net.secondStageRate`. -/
theorem concatRate_eq_min_firstStageRate (q₁ : ℝ) :
    net.concatRate q₁ = min (net.firstStageRate q₁) net.secondStageRate := (rfl)

/-- Exact mutual-information rate of the concatenated NNC-plus-DF scheme:
$\min\{\mathrm{firstStageCut1ExactRate}(q_1), \mathrm{firstStageCut2Rate}(q_1),
\mathrm{secondStageRate}\}$. -/
def concatExactRate (q₁ : ℝ) : ℝ :=
  min (min (net.firstStageCut1ExactRate q₁) (net.firstStageCut2Rate q₁)) net.secondStageRate

/-- Definitional unfolding of `concatExactRate`. -/
theorem concatExactRate_def (q₁ : ℝ) :
    net.concatExactRate q₁ =
      min (min (net.firstStageCut1ExactRate q₁) (net.firstStageCut2Rate q₁)) net.secondStageRate :=
  (rfl)

/-- `net.concatExactRate q₁` is the minimum of `net.firstStageExactRate q₁` and
`net.secondStageRate`. -/
theorem concatExactRate_eq_min_firstStageExactRate (q₁ : ℝ) :
    net.concatExactRate q₁ = min (net.firstStageExactRate q₁) net.secondStageRate := (rfl)

/-- For $\rho_{12}^2 < 1$ and $0 \le q_1$, `net.concatRate q₁ ≤ net.concatExactRate q₁`. -/
theorem concatRate_le_concatExactRate {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    net.concatRate q₁ ≤ net.concatExactRate q₁ :=
  min_le_min_right _ (net.firstStageRate_le_firstStageExactRate hρ hq₁)

/-- When $\rho_{13} = 0$ and $\rho_{23} = 0$, the first cut-set upper bound simplifies to
$\overline{C}(\mathcal{S}_1) = \frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBoundS1_of_independent_third_noise {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) :
    net.cutSetBoundS1 = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [cutSetBoundS1_def, net.det_noiseCorrMatrix, h₁₃, h₂₃]
  congr 3; ring

/-- When $\rho_{23} = 0$, the second cut-set upper bound simplifies to
$\overline{C}(\mathcal{S}_2) = \frac{1}{2} \log_2(1 + h_2^2)$. -/
theorem cutSetBoundS2_of_independent_third_noise {net : FourNodeRelayChain}
    (h₂₃ : net.ρ₂₃ = 0) :
    net.cutSetBoundS2 = 2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2) := by
  rw [cutSetBoundS2_def, h₂₃]
  congr 3; ring

/-- When the third receiver noise $Z_3$ is independent of $(Z_1, Z_2)$
($\rho_{13} = \rho_{23} = 0$), the cut-set capacity upper bound simplifies to
$\overline{C} = \min\{\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2}),
\frac{1}{2} \log_2(1 + h_2^2), \frac{1}{2} \log_2(1 + h_3^2)\}$. -/
theorem cutSetBound_of_independent_third_noise {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) :
    net.cutSetBound =
      min (min (2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)))
        (2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2)))
        (2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2)) := by
  rw [cutSetBound_def, net.cutSetBoundS1_of_independent_third_noise h₁₃ h₂₃,
    net.cutSetBoundS2_of_independent_third_noise h₂₃, cutSetBoundS3_def]

/-- Upper bound on the rate gap $\overline{C} - R$ of the concatenated scheme:
$\max\{\frac{1}{2} \log_2(1 + \frac{q_1}{1 - \rho_{12}^2}),
\frac{1}{2} \log_2(1 + \frac{1 - \rho_{12}^2}{q_1})\}$. -/
def concatGapBound (q₁ : ℝ) : ℝ :=
  max (2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)))
    (2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁))

/-- Definitional unfolding of `concatGapBound`. -/
theorem concatGapBound_def (q₁ : ℝ) :
    net.concatGapBound q₁ =
      max (2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)))
        (2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁)) := (rfl)

/-- For $\rho_{12}^2 < 1$ and $0 < q_1$, `net.concatGapBound q₁` is nonnegative. -/
theorem concatGapBound_nonneg {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) : 0 ≤ net.concatGapBound q₁ := by
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  have h1 : 0 ≤ 2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) :=
    mul_nonneg (by norm_num)
      (Real.logb_nonneg (by norm_num) (by linarith [div_pos hq₁ hd]))
  exact h1.trans (le_max_left _ _)

/-- **Concatenated Scheme Gap Upper Bound**: when $\rho_{13} = \rho_{23} = 0$, $\rho_{12}^2 < 1$,
and $0 < q_1$, the rate gap between the cut-set bound $\overline{C}$ and the concatenated rate
`net.concatRate q₁` is at most `net.concatGapBound q₁`. -/
theorem cutSetBound_sub_concatRate_le_concatGapBound {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    net.cutSetBound - net.concatRate q₁ ≤ net.concatGapBound q₁ := by
  have hG1 : 2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) ≤ net.concatGapBound q₁ :=
    le_max_left _ _
  have hG2 : 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) ≤ net.concatGapBound q₁ :=
    le_max_right _ _
  have hG0 : 0 ≤ net.concatGapBound q₁ := net.concatGapBound_nonneg hρ hq₁
  have hC1 : net.cutSetBound ≤ 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
    rw [net.cutSetBound_of_independent_third_noise h₁₃ h₂₃]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hC2 : net.cutSetBound ≤ 2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2) := by
    rw [net.cutSetBound_of_independent_third_noise h₁₃ h₂₃]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hC3 : net.cutSetBound ≤ 2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) := by
    rw [net.cutSetBound_of_independent_third_noise h₁₃ h₂₃]
    exact min_le_right _ _
  have hle : net.cutSetBound - net.concatGapBound q₁ ≤ net.concatRate q₁ := by
    rw [concatRate_def, firstStageCut1Rate_def, firstStageCut2Rate_def, secondStageRate_def]
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  linarith

/-- **Exact Concatenated Scheme Gap Upper Bound**: when $\rho_{13} = \rho_{23} = 0$,
$\rho_{12}^2 < 1$, and $0 < q_1$, the rate gap between the cut-set bound $\overline{C}$ and
`net.concatExactRate q₁` is at most `net.concatGapBound q₁`. -/
theorem cutSetBound_sub_concatExactRate_le_concatGapBound {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    net.cutSetBound - net.concatExactRate q₁ ≤ net.concatGapBound q₁ :=
  (sub_le_sub_left (net.concatRate_le_concatExactRate hρ hq₁.le) _).trans
    (net.cutSetBound_sub_concatRate_le_concatGapBound h₁₃ h₂₃ hρ hq₁)

/-! ### 3. Optimal Correlation-Aware Quantization Level $\mathsf{q}_1^* = 1 - \rho_{12}^2$ &
Half-Bit Gap Theorem -/

/-- Optimal correlation-aware quantization variance $\mathsf{q}_1^* = 1 - \rho_{12}^2$ at the first
relay node $Y_1$. -/
def optimalQuantLevel : ℝ := 1 - net.ρ₁₂ ^ 2

/-- Definitional unfolding of `optimalQuantLevel`. -/
theorem optimalQuantLevel_def : net.optimalQuantLevel = 1 - net.ρ₁₂ ^ 2 := (rfl)

/-- When $\rho_{12}^2 < 1$, the optimal quantization level $\mathsf{q}_1^* = 1 - \rho_{12}^2$ is
strictly positive. -/
theorem optimalQuantLevel_pos {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    0 < net.optimalQuantLevel :=
  sub_pos.mpr hρ

/-- For $\rho_{12}^2 < 1$, the first-cut quantization penalty
$q_1 \mapsto \frac{1}{2} \log_2(1 + \frac{q_1}{1 - \rho_{12}^2})$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_concatPenalty1 {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    StrictMonoOn (fun q₁ : ℝ ↦ 2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2))) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (_ : 0 < b) hab
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact Real.logb_lt_logb (by norm_num) (by linarith [div_pos ha hd])
    (by linarith [div_lt_div_of_pos_right hab hd])

/-- For $\rho_{12}^2 < 1$, the second-cut quantization penalty
$q_1 \mapsto \frac{1}{2} \log_2(1 + \frac{1 - \rho_{12}^2}{q_1})$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_concatPenalty2 {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    StrictAntiOn (fun q₁ : ℝ ↦ 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁)) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hd : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact Real.logb_lt_logb (by norm_num) (by linarith [div_pos hd hb])
    (by linarith [div_lt_div_of_pos_left hd ha hab])

private lemma concatPenalty1_optimalQuantLevel {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    2⁻¹ * Real.logb 2 (1 + net.optimalQuantLevel / (1 - net.ρ₁₂ ^ 2)) = 2⁻¹ := by
  have hd : 1 - net.ρ₁₂ ^ 2 ≠ 0 := (sub_pos.mpr hρ).ne'
  rw [optimalQuantLevel_def, div_self hd, show (1 : ℝ) + 1 = 2 by ring,
    Real.logb, div_self (Real.log_pos (by norm_num)).ne', mul_one]

private lemma concatPenalty2_optimalQuantLevel {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / net.optimalQuantLevel) = 2⁻¹ := by
  have hd : 1 - net.ρ₁₂ ^ 2 ≠ 0 := (sub_pos.mpr hρ).ne'
  rw [optimalQuantLevel_def, div_self hd, show (1 : ℝ) + 1 = 2 by ring,
    Real.logb, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-- For $\rho_{12}^2 < 1$ and $0 < q_1$, the two quantization penalty terms are equal if and only if
$q_1 = \mathsf{q}_1^* = 1 - \rho_{12}^2$. -/
theorem concatPenalty_eq_iff_optimalQuantLevel {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) =
        2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) ↔
      q₁ = net.optimalQuantLevel := by
  have hopt : net.optimalQuantLevel ∈ Set.Ioi (0 : ℝ) := net.optimalQuantLevel_pos hρ
  have hq_mem : q₁ ∈ Set.Ioi (0 : ℝ) := hq₁
  constructor
  · intro heq
    rcases lt_trichotomy q₁ net.optimalQuantLevel with hlt | rfl | hgt
    · have h1 := net.strictMonoOn_concatPenalty1 hρ hq_mem hopt hlt
      have h2 := net.strictAntiOn_concatPenalty2 hρ hq_mem hopt hlt
      linarith [net.concatPenalty1_optimalQuantLevel hρ, net.concatPenalty2_optimalQuantLevel hρ]
    · rfl
    · have h1 := net.strictMonoOn_concatPenalty1 hρ hopt hq_mem hgt
      have h2 := net.strictAntiOn_concatPenalty2 hρ hopt hq_mem hgt
      linarith [net.concatPenalty1_optimalQuantLevel hρ, net.concatPenalty2_optimalQuantLevel hρ]
  · rintro rfl
    rw [net.concatPenalty1_optimalQuantLevel hρ, net.concatPenalty2_optimalQuantLevel hρ]

/-- At the optimal correlation-aware quantization level $\mathsf{q}_1^* = 1 - \rho_{12}^2$, the
concatenated scheme gap bound equals exactly $1/2$ bit. -/
theorem concatGapBound_optimalQuantLevel {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.concatGapBound net.optimalQuantLevel = 2⁻¹ := by
  rw [concatGapBound_def, net.concatPenalty1_optimalQuantLevel hρ,
    net.concatPenalty2_optimalQuantLevel hρ, max_self]

/-- For $\rho_{12}^2 < 1$ and every $q_1 > 0$, the concatenated gap bound is at least $1/2$ bit. -/
theorem half_le_concatGapBound {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    (2⁻¹ : ℝ) ≤ net.concatGapBound q₁ := by
  have hopt : net.optimalQuantLevel ∈ Set.Ioi (0 : ℝ) := net.optimalQuantLevel_pos hρ
  have hq_mem : q₁ ∈ Set.Ioi (0 : ℝ) := hq₁
  rw [concatGapBound_def]
  rcases le_total net.optimalQuantLevel q₁ with hle | hle
  · have hmono := (net.strictMonoOn_concatPenalty1 hρ).monotoneOn hopt hq_mem hle
    have h1 : (2⁻¹ : ℝ) ≤ 2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) := by
      linarith [net.concatPenalty1_optimalQuantLevel hρ]
    exact h1.trans (le_max_left _ _)
  · have hanti := (net.strictAntiOn_concatPenalty2 hρ).antitoneOn hq_mem hopt hle
    have h2 : (2⁻¹ : ℝ) ≤ 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) := by
      linarith [net.concatPenalty2_optimalQuantLevel hρ]
    exact h2.trans (le_max_right _ _)

/-- For $\rho_{12}^2 < 1$ and $0 < q_1$, `net.concatGapBound q₁` achieves its minimum value $1/2$
if and only if $q_1 = \mathsf{q}_1^* = 1 - \rho_{12}^2$. -/
theorem concatGapBound_eq_half_iff {net : FourNodeRelayChain} (hρ : net.ρ₁₂ ^ 2 < 1)
    {q₁ : ℝ} (hq₁ : 0 < q₁) :
    net.concatGapBound q₁ = 2⁻¹ ↔ q₁ = net.optimalQuantLevel := by
  have hopt : net.optimalQuantLevel ∈ Set.Ioi (0 : ℝ) := net.optimalQuantLevel_pos hρ
  have hq_mem : q₁ ∈ Set.Ioi (0 : ℝ) := hq₁
  constructor
  · intro heq
    rw [concatGapBound_def] at heq
    rcases lt_trichotomy q₁ net.optimalQuantLevel with hlt | rfl | hgt
    · have hanti := net.strictAntiOn_concatPenalty2 hρ hq_mem hopt hlt
      have h2 : (2⁻¹ : ℝ) < 2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁) := by
        linarith [net.concatPenalty2_optimalQuantLevel hρ]
      linarith [le_max_right (2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)))
        (2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁))]
    · rfl
    · have hmono := net.strictMonoOn_concatPenalty1 hρ hopt hq_mem hgt
      have h1 : (2⁻¹ : ℝ) < 2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)) := by
        linarith [net.concatPenalty1_optimalQuantLevel hρ]
      linarith [le_max_left (2⁻¹ * Real.logb 2 (1 + q₁ / (1 - net.ρ₁₂ ^ 2)))
        (2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₂ ^ 2) / q₁))]
  · rintro rfl
    exact net.concatGapBound_optimalQuantLevel hρ

/-- **Half-Bit Gap Theorem** (separated first-cut rate): when $\rho_{13} = \rho_{23} = 0$ and
$\rho_{12}^2 < 1$, the concatenated NNC-plus-DF scheme at the optimal correlation-aware quantization
level $\mathsf{q}_1^* = 1 - \rho_{12}^2$ achieves the cut-set upper bound $\overline{C}$ to within
$1/2$ bit. -/
theorem cutSetBound_sub_concatRate_optimalQuantLevel_le_half {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.cutSetBound - net.concatRate net.optimalQuantLevel ≤ 2⁻¹ := by
  rw [← net.concatGapBound_optimalQuantLevel hρ]
  exact net.cutSetBound_sub_concatRate_le_concatGapBound h₁₃ h₂₃ hρ (net.optimalQuantLevel_pos hρ)

/-- **Half-Bit Gap Theorem** (exact first-cut mutual information rate): when
$\rho_{13} = \rho_{23} = 0$ and $\rho_{12}^2 < 1$, the exact concatenated mutual-information rate
`net.concatExactRate net.optimalQuantLevel` achieves the cut-set upper bound $\overline{C}$ to
within $1/2$ bit. -/
theorem cutSetBound_sub_concatExactRate_optimalQuantLevel_le_half {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.cutSetBound - net.concatExactRate net.optimalQuantLevel ≤ 2⁻¹ := by
  rw [← net.concatGapBound_optimalQuantLevel hρ]
  exact net.cutSetBound_sub_concatExactRate_le_concatGapBound h₁₃ h₂₃ hρ
    (net.optimalQuantLevel_pos hρ)

/-- Under the balanced channel parameterization $\rho_{13} = \rho_{23} = 0$ and
$h_2^2 = h_3^2 = h_1^2 / (1 - \rho_{12}^2)$, the cut-set upper bound $\overline{C}$ equals
$\frac{1}{2} \log_2(1 + \frac{h_1^2}{1 - \rho_{12}^2})$. -/
theorem cutSetBound_of_balanced {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0)
    (hh₂ : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    (hh₃ : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) :
    net.cutSetBound = 2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
  rw [net.cutSetBound_of_independent_third_noise h₁₃ h₂₃, hh₂, hh₃, min_self, min_self]

/-- **Exact Half-Bit Gap in the Balanced Regime** (`concatRate`): when $\rho_{13} = \rho_{23} = 0$,
$\rho_{12}^2 < 1$, and $h_2^2 = h_3^2 = h_1^2 / (1 - \rho_{12}^2)$, the gap
$\overline{C} - \mathrm{concatRate}(\mathsf{q}_1^*)$ equals $1/2$ bit identically. -/
theorem cutSetBound_sub_concatRate_optimalQuantLevel_eq_half {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    (hh₂ : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    (hh₃ : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) :
    net.cutSetBound - net.concatRate net.optimalQuantLevel = 2⁻¹ := by
  have hC := net.cutSetBound_of_balanced h₁₃ h₂₃ hh₂ hh₃
  have h1 : net.firstStageCut1Rate net.optimalQuantLevel = net.cutSetBound - 2⁻¹ := by
    rw [firstStageCut1Rate_def, net.concatPenalty1_optimalQuantLevel hρ, hC]
  have h2 : net.firstStageCut2Rate net.optimalQuantLevel = net.cutSetBound - 2⁻¹ := by
    rw [firstStageCut2Rate_def, hh₂, net.concatPenalty2_optimalQuantLevel hρ, hC]
  have h3 : net.secondStageRate = net.cutSetBound := by
    rw [secondStageRate_def, hh₃, hC]
  have hconcat : net.concatRate net.optimalQuantLevel = net.cutSetBound - 2⁻¹ := by
    rw [concatRate_def, h1, h2, h3, min_self, min_eq_left (by linarith)]
  linarith

/-- **Exact Half-Bit Gap in the Balanced Regime** (`concatExactRate`): when
$\rho_{13} = \rho_{23} = 0$, $\rho_{12}^2 < 1$, and $h_2^2 = h_3^2 = h_1^2 / (1 - \rho_{12}^2)$,
the gap $\overline{C} - \mathrm{concatExactRate}(\mathsf{q}_1^*)$ also equals $1/2$ bit identically
because the second cut $\{X, X_1\}$ attains $\overline{C} - 1/2$. -/
theorem cutSetBound_sub_concatExactRate_optimalQuantLevel_eq_half {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    (hh₂ : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    (hh₃ : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) :
    net.cutSetBound - net.concatExactRate net.optimalQuantLevel = 2⁻¹ := by
  refine le_antisymm
    (net.cutSetBound_sub_concatExactRate_optimalQuantLevel_le_half h₁₃ h₂₃ hρ) ?_
  have hC := net.cutSetBound_of_balanced h₁₃ h₂₃ hh₂ hh₃
  have h2 : net.firstStageCut2Rate net.optimalQuantLevel = net.cutSetBound - 2⁻¹ := by
    rw [firstStageCut2Rate_def, hh₂, net.concatPenalty2_optimalQuantLevel hρ, hC]
  have hex : net.concatExactRate net.optimalQuantLevel ≤ net.cutSetBound - 2⁻¹ := by
    rw [concatExactRate_def, ← h2]
    exact (min_le_left _ _).trans (min_le_right _ _)
  linarith

/-- In the balanced regime, every achievable rate $R \le \mathrm{concatExactRate}(\mathsf{q}_1^*)$
satisfies $\frac{1}{2} \le \overline{C} - R$. -/
theorem half_le_cutSetBound_sub_of_le_concatExactRate {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    (hh₂ : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    (hh₃ : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    {R : ℝ} (hR : R ≤ net.concatExactRate net.optimalQuantLevel) :
    (2⁻¹ : ℝ) ≤ net.cutSetBound - R := by
  linarith [net.cutSetBound_sub_concatExactRate_optimalQuantLevel_eq_half h₁₃ h₂₃ hρ hh₂ hh₃]

/-- Counterexample witness to the strict inequality $\overline{C} - R < \frac{1}{2}$ in base-$2$
bits: in the balanced regime, no rate $R \le \mathrm{concatExactRate}(\mathsf{q}_1^*)$ can satisfy
$\overline{C} - R < \frac{1}{2}$. -/
theorem not_cutSetBound_sub_lt_half_of_le_concatExactRate {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1)
    (hh₂ : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    (hh₃ : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2))
    {R : ℝ} (hR : R ≤ net.concatExactRate net.optimalQuantLevel) :
    ¬ (net.cutSetBound - R < 2⁻¹) :=
  not_lt.mpr (net.half_le_cutSetBound_sub_of_le_concatExactRate h₁₃ h₂₃ hρ hh₂ hh₃ hR)

/-- In natural-logarithm nats, the optimal concatenated gap bound equals $\frac{1}{2} \ln 2$. -/
theorem log_two_mul_concatGapBound_optimalQuantLevel {net : FourNodeRelayChain}
    (hρ : net.ρ₁₂ ^ 2 < 1) :
    Real.log 2 * net.concatGapBound net.optimalQuantLevel = 2⁻¹ * Real.log 2 := by
  rw [net.concatGapBound_optimalQuantLevel hρ, mul_comm]

/-- In natural-logarithm nats, $\frac{1}{2} \ln 2 < \frac{1}{2}$ holds strictly because
$\ln 2 < 1$. -/
theorem half_mul_log_two_lt_half : 2⁻¹ * Real.log 2 < (2⁻¹ : ℝ) := by
  have hlog : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  linarith

/-! ### 4. Figure 2 Numerical & Asymptotic Separation Benchmark -/

/-- Under $\rho_{13} = \rho_{23} = 0$, the determinant of $K_\beta$ at the Figure 2 quantization
parameters $(\mathsf{q}_1, \mathsf{q}_2) = (1 - \rho_{12}^2, 1)$ simplifies to
$4 - 3 \rho_{12}^2$. -/
theorem det_matrixKbeta_optimalQuantLevel_one {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) :
    (net.matrixKbeta net.optimalQuantLevel 1).det = 4 - 3 * net.ρ₁₂ ^ 2 := by
  rw [net.det_matrixKbeta_eq_det_condCov, optimalQuantLevel_def, h₁₃, h₂₃]; ring

/-- Closed-form expression for the first-cut four-node NNC rate $R(\mathcal{S}_1)$ at the Figure 2
quantization parameters $(\mathsf{q}_1, \mathsf{q}_2) = (1 - \rho_{12}^2, 1)$ when
$\rho_{13} = \rho_{23} = 0$:
$R(\mathcal{S}_1) = \frac{1}{2} \log_2(1 + \frac{h_1^2}{2 - \frac{3}{2} \rho_{12}^2})$. -/
theorem nncRateS1_optimalQuantLevel_one {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) :
    net.nncRateS1 net.optimalQuantLevel 1 =
      2⁻¹ * Real.logb 2 (1 + net.h₁ ^ 2 / (2 - 3 / 2 * net.ρ₁₂ ^ 2)) := by
  rw [nncRateS1_def, net.det_matrixKbeta_optimalQuantLevel_one h₁₃ h₂₃, h₂₃]
  congr 2
  have hrew : (1 + 1 - (0 : ℝ) ^ 2) * net.h₁ ^ 2 / (4 - 3 * net.ρ₁₂ ^ 2) =
      (2 * net.h₁ ^ 2) / (2 * (2 - 3 / 2 * net.ρ₁₂ ^ 2)) := by ring
  rw [hrew, mul_div_mul_left _ _ (by norm_num)]

/-- Uniform upper bound on the first-cut four-node NNC rate $R(\mathcal{S}_1)$ at the Figure 2
quantization parameters $(\mathsf{q}_1, \mathsf{q}_2) = (1 - \rho_{12}^2, 1)$ across all
$\rho_{12} \in (-1, 1)$:
$R(\mathcal{S}_1) \le \frac{1}{2} \log_2(1 + 2 h_1^2)$. -/
theorem nncRateS1_optimalQuantLevel_one_le {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.nncRateS1 net.optimalQuantLevel 1 ≤ 2⁻¹ * Real.logb 2 (1 + 2 * net.h₁ ^ 2) := by
  rw [net.nncRateS1_optimalQuantLevel_one h₁₃ h₂₃]
  have hden : 2⁻¹ < 2 - 3 / 2 * net.ρ₁₂ ^ 2 := by linarith
  have hdiv : net.h₁ ^ 2 / (2 - 3 / 2 * net.ρ₁₂ ^ 2) ≤ 2 * net.h₁ ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg net.h₁]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Real.logb_le_logb_of_le (by norm_num) ?_ (by linarith)
  exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg net.h₁) (by linarith))

/-- Uniform upper bound on the literal four-node NNC rate `net.nncRateLit net.optimalQuantLevel 1`
at the Figure 2 quantization parameters across all $\rho_{12} \in (-1, 1)$. -/
theorem nncRateLit_optimalQuantLevel_one_le {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.nncRateLit net.optimalQuantLevel 1 ≤ 2⁻¹ * Real.logb 2 (1 + 2 * net.h₁ ^ 2) := by
  rw [nncRateLit_def]
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans
    (net.nncRateS1_optimalQuantLevel_one_le h₁₃ h₂₃ hρ)

/-- Uniform upper bound on the exact four-node NNC rate `net.nncRateTrue net.optimalQuantLevel 1`
at the Figure 2 quantization parameters across all $\rho_{12} \in (-1, 1)$. -/
theorem nncRateTrue_optimalQuantLevel_one_le {net : FourNodeRelayChain}
    (h₁₃ : net.ρ₁₃ = 0) (h₂₃ : net.ρ₂₃ = 0) (hρ : net.ρ₁₂ ^ 2 < 1) :
    net.nncRateTrue net.optimalQuantLevel 1 ≤ 2⁻¹ * Real.logb 2 (1 + 2 * net.h₁ ^ 2) := by
  rw [nncRateTrue_def]
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans
    (net.nncRateS1_optimalQuantLevel_one_le h₁₃ h₂₃ hρ)

/-- **Figure 2 Asymptotic Separation Theorem**: for every nonzero first-hop channel gain
$h_1 \neq 0$ and every rate threshold $M \in \mathbb{R}$, as $\rho_{12} \to \pm 1$
($1 - \rho_{12}^2 < \delta$) under the Figure 2 parameterization ($\rho_{13} = \rho_{23} = 0$,
$h_2^2 = h_3^2 = h_1^2 / (1 - \rho_{12}^2)$, $\mathsf{q}_1 = \mathsf{q}_1^* = 1 - \rho_{12}^2$,
$\mathsf{q}_2 = 1$), both the cut-set upper bound $\overline{C}$ and the concatenated scheme rate
exceed $M$ with exact constant gap $1/2$ bit, while the four-node NNC rate remains uniformly bounded
by $\frac{1}{2} \log_2(1 + 2 h_1^2)$ and its gap to $\overline{C}$ exceeds $M$. -/
theorem fig2_asymptotic_separation {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (M : ℝ) :
    ∃ δ > 0, ∀ net : FourNodeRelayChain,
      net.ρ₁₃ = 0 → net.ρ₂₃ = 0 → net.h₁ = h₁ →
      net.h₂ ^ 2 = h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) →
      net.h₃ ^ 2 = h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) →
      net.ρ₁₂ ^ 2 < 1 → 1 - net.ρ₁₂ ^ 2 < δ →
        M < net.cutSetBound ∧
        M < net.concatRate net.optimalQuantLevel ∧
        net.cutSetBound - net.concatRate net.optimalQuantLevel = 2⁻¹ ∧
        net.nncRateTrue net.optimalQuantLevel 1 ≤ 2⁻¹ * Real.logb 2 (1 + 2 * h₁ ^ 2) ∧
        M < net.cutSetBound - net.nncRateTrue net.optimalQuantLevel 1 := by
  let B : ℝ := max (M + 2⁻¹) (M + 2⁻¹ * Real.logb 2 (1 + 2 * h₁ ^ 2))
  have hh₁_pos : 0 < h₁ ^ 2 := sq_pos_of_ne_zero hh₁
  have hrpow_pos : 0 < (2 : ℝ) ^ (2 * B) := Real.rpow_pos_of_pos zero_lt_two (2 * B)
  refine ⟨h₁ ^ 2 / (2 : ℝ) ^ (2 * B), div_pos hh₁_pos hrpow_pos,
    fun net h₁₃ h₂₃ hh₁_eq hh₂ hh₃ hρ hdδ ↦ ?_⟩
  have hd_pos : 0 < 1 - net.ρ₁₂ ^ 2 := sub_pos.mpr hρ
  have hh₂' : net.h₂ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) := by rw [hh₁_eq, hh₂]
  have hh₃' : net.h₃ ^ 2 = net.h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) := by rw [hh₁_eq, hh₃]
  have hC : net.cutSetBound = 2⁻¹ * Real.logb 2 (1 + h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
    rw [net.cutSetBound_of_balanced h₁₃ h₂₃ hh₂' hh₃', hh₁_eq]
  have hdiv : (2 : ℝ) ^ (2 * B) < h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2) := by
    have h1 := div_lt_div_of_pos_left hh₁_pos hd_pos hdδ
    rwa [div_div_cancel₀ hh₁_pos.ne'] at h1
  have hlog : 2 * B < Real.logb 2 (1 + h₁ ^ 2 / (1 - net.ρ₁₂ ^ 2)) := by
    have h2B : 2 * B = Real.logb 2 ((2 : ℝ) ^ (2 * B)) :=
      (Real.logb_rpow zero_lt_two (by norm_num)).symm
    rw [h2B]
    exact Real.logb_lt_logb (by norm_num) hrpow_pos (by linarith)
  have hB_lt_C : B < net.cutSetBound := by
    rw [hC]; linarith
  have hBM1 : M + 2⁻¹ ≤ B := le_max_left _ _
  have hBM2 : M + 2⁻¹ * Real.logb 2 (1 + 2 * h₁ ^ 2) ≤ B := le_max_right _ _
  have hgap := net.cutSetBound_sub_concatRate_optimalQuantLevel_eq_half h₁₃ h₂₃ hρ hh₂' hh₃'
  have hnnc : net.nncRateTrue net.optimalQuantLevel 1 ≤ 2⁻¹ * Real.logb 2 (1 + 2 * h₁ ^ 2) := by
    simpa [hh₁_eq] using net.nncRateTrue_optimalQuantLevel_one_le h₁₃ h₂₃ hρ
  refine ⟨by linarith, by linarith, hgap, hnnc, by linarith⟩

end FourNodeRelayChain

end Papers.arxiv_1110_5000
end
