module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Zhou, Wei Yu, "On Noisy Network Coding
   for a Gaussian Relay Chain Network with Correlated Noises", arXiv:1110.5000 (v2),
   https://arxiv.org/abs/1110.5000v2. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Four-Node Gaussian Relay Chain Network, Cut-Set Upper Bounds, and Noisy Network Coding Model

This module formalizes the channel model, Gaussian block mutual information formulas, cut-set
capacity upper bounds, and discrete/Gaussian noisy network coding rate definitions from Sections II
and III of Lei Zhou and Wei Yu, *"On Noisy Network Coding for a Gaussian Relay Chain Network with
Correlated Noises"* (`arXiv:1110.5000v2`).

## Main declarations

* `Papers.arxiv_1110_5000.mutualInfoBits`, `Papers.arxiv_1110_5000.linearChannelJointCov`,
  `Papers.arxiv_1110_5000.toReal_mutualInfo_multivariateGaussian_sumEquivProd`,
  `Papers.arxiv_1110_5000.mutualInfoBits_multivariateGaussian_sumEquivProd`,
  `Papers.arxiv_1110_5000.det_eq_det_submatrix_inr_mul_det_gaussianCondCov`,
  `Papers.arxiv_1110_5000.mutualInfoBits_multivariateGaussian_sumEquivProd_eq_gaussianCondCov`,
  `Papers.arxiv_1110_5000.mutualInfoBits_gaussianCondKernel_sumEquivProd`,
  `Papers.arxiv_1110_5000.mutualInfoBits_linearChannelJointCov`.
* `Papers.arxiv_1110_5000.FourNodeRelayChain`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.noiseCorrMatrix`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.det_noiseCorrMatrix`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.noiseLaw`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.channelOutput`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.channelKernel`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.map_channelOutput_noiseLaw`.
* `Papers.arxiv_1110_5000.cutSetS1`, `Papers.arxiv_1110_5000.cutSetS2`,
  `Papers.arxiv_1110_5000.cutSetS3`, `Papers.arxiv_1110_5000.cutSetS4`,
  `Papers.arxiv_1110_5000.mem_fourNodeCuts_iff`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBoundS1`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBoundS2`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBoundS3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBoundS4`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound4`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBoundS3_le_cutSetBoundS4`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.cutSetBound4_eq_cutSetBound`.
* `Papers.arxiv_1110_5000.DiscreteMemorylessNetwork`, `Papers.arxiv_1110_5000.nncJointPMF`,
  `Papers.arxiv_1110_5000.nncCutDestRate`, `Papers.arxiv_1110_5000.IsNNCAchievableRate`,
  `Papers.arxiv_1110_5000.isAchievableMaxRate_of_pointToPoint_nnc`,
  `Papers.arxiv_1110_5000.isNNCAchievableRate_pointToPointDMN_of_lt_channelMutualInfo`,
  `Papers.arxiv_1110_5000.exists_pointToPoint_nnc_witness`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.matrixKbeta`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.det_matrixKbeta`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.det_matrixKbeta_eq_det_condCov`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS1`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2Lit`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS2True`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateS3`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateLit`,
  `Papers.arxiv_1110_5000.FourNodeRelayChain.nncRateTrue`.

## Source correspondence

* Section II (`cwit2011.tex`, lines 102–145, Figure 1 `\label{line_relay}`):
  `FourNodeRelayChain`, `noiseCorrMatrix`, `det_noiseCorrMatrix`, `noiseLaw`, `gainMatrix`,
  `channelOutput`, `channelKernel`, `map_channelOutput_noiseLaw`.
* Section III, Equations (1)–(5) (`cwit2011.tex`, lines 163–227):
  `cutSetS1`, `cutSetS2`, `cutSetS3`, `cutSetS4`, `mem_fourNodeCuts_iff`,
  `cutSetBoundS1`, `cutSetBoundS2`, `cutSetBoundS3`, `cutSetBoundS4`, `cutSetBound4`,
  `cutSetBound`, `mutualInfoBits_cutS1JointCov`, `mutualInfoBits_cutS2JointCov`,
  `mutualInfoBits_cutS3JointCov`, `mutualInfoBits_cutS4JointCov`,
  `cutSetBoundS3_le_cutSetBoundS4`, `cutSetBound4_eq_cutSetBound`.
* Section III, Theorem 1 and Equations (6)–(12) (`cwit2011.tex`, lines 235–359):
  `DiscreteMemorylessNetwork`, `nncJointPMF`, `nncCutDestRate`, `IsNNCAchievableRate`,
  `isAchievableMaxRate_of_pointToPoint_nnc`, `matrixKbeta`, `nncRateS1`, `nncRateS2Lit`,
  `nncRateS2True`, `nncRateS3`, `nncRateLit`, `nncRateTrue`.

## Formalization notes

* In Section III, Equation (10) (`cwit2011.tex`, lines 309–315), the compression penalty term on
  cut-set $\mathcal{S}_2$ is written as
  $I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3) =
  \frac{1}{2}\log(1 + \frac{1-\rho_{13}^2}{q_1})$, which omits the conditioning on
  $\hat{Y}_2 = h_2 X_1 + Z_2 + \hat{Z}_2$ when $\rho_{12} - \rho_{13}\rho_{23} \neq 0$; the exact
  conditional mutual information from Theorem 1 is
  $\frac{1}{2}\log(\frac{|K_\beta|}{(1 + q_2 - \rho_{23}^2) q_1})$. Both the literal paper
  expression `nncRateS2Lit` and the exact Theorem 1 expression `nncRateS2True` are formalized here.
  See `Papers/arxiv_1110_5000/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_1110_5000

/-! ### 1. Gaussian Block Mutual Information on `ProbabilityTheory.multivariateGaussian` -/

section GaussianBlockMutualInfo
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Base-$2$ mutual information (in bits) of a joint measure $\rho$ on $\alpha \times \beta$. -/
def mutualInfoBits (ρ : Measure (α × β)) : ℝ :=
  (Real.log 2)⁻¹ * (InformationTheory.mutualInfo ρ).toReal
/-- Definitional unfolding of `mutualInfoBits`. -/
theorem mutualInfoBits_def (ρ : Measure (α × β)) :
    mutualInfoBits ρ = (Real.log 2)⁻¹ * (InformationTheory.mutualInfo ρ).toReal := (rfl)
/-- Base-$2$ mutual information of the zero measure vanishes. -/
@[simp, grind =]
theorem mutualInfoBits_zero : mutualInfoBits (0 : Measure (α × β)) = 0 := by
  simp [mutualInfoBits_def]
/-- Base-$2$ mutual information of an independent product of probability measures vanishes. -/
@[simp, grind =]
theorem mutualInfoBits_prod (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : mutualInfoBits (μ.prod ν) = 0 := by
  simp [mutualInfoBits_def]
/-- Base-$2$ mutual information is always nonnegative. -/
theorem mutualInfoBits_nonneg (ρ : Measure (α × β)) : 0 ≤ mutualInfoBits ρ :=
  mul_nonneg (inv_nonneg.mpr (Real.log_pos (by norm_num)).le) ENNReal.toReal_nonneg

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The first marginal of `(multivariateGaussian m S).map EuclideanSpace.sumEquivProd` is the
multivariate Gaussian with mean `(EuclideanSpace.sumEquivProd m).1` and covariance block
`S.submatrix Sum.inl Sum.inl`. -/
theorem fst_map_sumEquivProd_multivariateGaussian (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd).fst =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl) := by
  rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  change (multivariateGaussian m S).map (fun x ↦ WithLp.toLp 2 fun i : ι ↦ x (Sum.inl i)) =
    multivariateGaussian (WithLp.toLp 2 fun i : ι ↦ m (Sum.inl i)) (S.submatrix Sum.inl Sum.inl)
  exact map_comp_multivariateGaussian m hS Sum.inl

/-- The second marginal of `(multivariateGaussian m S).map EuclideanSpace.sumEquivProd` is the
multivariate Gaussian with mean `(EuclideanSpace.sumEquivProd m).2` and covariance block
`S.submatrix Sum.inr Sum.inr`. -/
theorem snd_map_sumEquivProd_multivariateGaussian (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd).snd =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) := by
  rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
  change (multivariateGaussian m S).map (fun x ↦ WithLp.toLp 2 fun k : κ ↦ x (Sum.inr k)) =
    multivariateGaussian (WithLp.toLp 2 fun k : κ ↦ m (Sum.inr k)) (S.submatrix Sum.inr Sum.inr)
  exact map_comp_multivariateGaussian m hS Sum.inr

/-- When the cross-covariance block `S.submatrix Sum.inl Sum.inr` vanishes, pushing
`multivariateGaussian m S` forward along `EuclideanSpace.sumEquivProd` yields the product of the
two block Gaussian marginals. -/
theorem map_sumEquivProd_multivariateGaussian_of_submatrix_eq_zero
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hzero : S.submatrix Sum.inl Sum.inr = 0) :
    (multivariateGaussian m S).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl)).prod
        (multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr)) := by
  have hind := (indepFun_sumEquivProd_multivariateGaussian_iff m hS).mpr hzero
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind
  have hfst : (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).1 (S.submatrix Sum.inl Sum.inl) := by
    rw [← fst_map_sumEquivProd_multivariateGaussian m hS, Measure.fst,
      Measure.map_map measurable_fst (by fun_prop)]; rfl
  have hsnd : (multivariateGaussian m S).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian (EuclideanSpace.sumEquivProd m).2 (S.submatrix Sum.inr Sum.inr) := by
    rw [← snd_map_sumEquivProd_multivariateGaussian m hS, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop)]; rfl
  rw [← hfst, ← hsnd, ← hprod]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma posDef_fromBlocks_zero [Finite ι] [Finite κ]
    {S₁₁ : Matrix ι ι ℝ} {S₂₂ : Matrix κ κ ℝ} (h₁ : S₁₁.PosDef) (h₂ : S₂₂.PosDef) :
    (Matrix.fromBlocks S₁₁ 0 0 S₂₂).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι; let _ : Fintype κ := Fintype.ofFinite κ
  have hHerm : (Matrix.fromBlocks S₁₁ 0 0 S₂₂).IsHermitian := by
    ext (i | i) (j | j)
    · exact h₁.isHermitian.apply i j
    · simp
    · simp
    · exact h₂.isHermitian.apply i j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx_split : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | k) <;> rfl
  have hquad : star x ⬝ᵥ (Matrix.fromBlocks S₁₁ 0 0 S₂₂ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (S₁₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (S₂₂ *ᵥ (x ∘ Sum.inr)) := by
    conv_lhs => rw [hx_split]
    rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]; simp
  rw [hquad]
  have h1_nn := h₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2_nn := h₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  by_cases hx₁ : x ∘ Sum.inl = 0
  · have hx₂ : x ∘ Sum.inr ≠ 0 := fun h ↦ hx (by rw [hx_split, hx₁, h]; ext (_ | _) <;> rfl)
    linarith [h₂.dotProduct_mulVec_pos hx₂]
  · linarith [h₁.dotProduct_mulVec_pos hx₁]

private lemma inv_fromBlocks_zero {S₁₁ : Matrix ι ι ℝ} {S₂₂ : Matrix κ κ ℝ}
    (h₁ : S₁₁.PosDef) (h₂ : S₂₂.PosDef) :
    (Matrix.fromBlocks S₁₁ 0 0 S₂₂)⁻¹ = Matrix.fromBlocks S₁₁⁻¹ 0 0 S₂₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv S₁₁ (isUnit_iff_ne_zero.mpr h₁.det_pos.ne'),
    Matrix.mul_nonsing_inv S₂₂ (isUnit_iff_ne_zero.mpr h₂.det_pos.ne'), Matrix.fromBlocks_one]

private lemma trace_inv_fromBlocks_zero_mul {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    ((Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) 0 0
        (S.submatrix Sum.inr Sum.inr))⁻¹ * S).trace = (Fintype.card (ι ⊕ κ) : ℝ) := by
  let S₁₁ := S.submatrix Sum.inl Sum.inl; let S₂₂ := S.submatrix Sum.inr Sum.inr
  have h₁ : S₁₁.PosDef := hS.submatrix Sum.inl_injective
  have h₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  have hS_blocks : S = Matrix.fromBlocks S₁₁ (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inr Sum.inl) S₂₂ := by ext (i | i) (j | j) <;> rfl
  rw [inv_fromBlocks_zero h₁ h₂]
  conv_lhs => rw [hS_blocks]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.nonsing_inv_mul S₁₁ (isUnit_iff_ne_zero.mpr h₁.det_pos.ne'),
    Matrix.nonsing_inv_mul S₂₂ (isUnit_iff_ne_zero.mpr h₂.det_pos.ne'),
    Matrix.zero_mul, add_zero, zero_add]
  simp [Matrix.trace, Matrix.diag, Fintype.card_sum]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma mutualInfo_multivariateGaussian_sumEquivProd_eq_klDiv
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    InformationTheory.mutualInfo
      ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd) =
      InformationTheory.klDiv (multivariateGaussian m S)
        (multivariateGaussian m
          (Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) 0 0
            (S.submatrix Sum.inr Sum.inr))) := by
  let S₀ := Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) 0 0 (S.submatrix Sum.inr Sum.inr)
  have hS₀ : S₀.PosDef :=
    posDef_fromBlocks_zero (hS.submatrix Sum.inl_injective) (hS.submatrix Sum.inr_injective)
  have hprod : ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd).fst.prod
      ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd).snd =
      (multivariateGaussian m S₀).map EuclideanSpace.sumEquivProd := by
    rw [fst_map_sumEquivProd_multivariateGaussian m hS.posSemidef,
      snd_map_sumEquivProd_multivariateGaussian m hS.posSemidef,
      map_sumEquivProd_multivariateGaussian_of_submatrix_eq_zero m hS₀.posSemidef (by rfl)]; rfl
  rw [InformationTheory.mutualInfo_def, hprod]
  exact klDiv_map_measurableEquiv (multivariateGaussian m S) (multivariateGaussian m S₀)
    EuclideanSpace.sumEquivProd.toHomeomorph.toMeasurableEquiv

/-- The mutual information between the two coordinate blocks of a nondegenerate multivariate
Gaussian is finite. -/
theorem mutualInfo_multivariateGaussian_sumEquivProd_ne_top
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    InformationTheory.mutualInfo
      ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd) ≠ ∞ := by
  rw [mutualInfo_multivariateGaussian_sumEquivProd_eq_klDiv m hS]
  exact InformationTheory.klDiv_multivariateGaussian_ne_top hS
    (posDef_fromBlocks_zero (hS.submatrix Sum.inl_injective) (hS.submatrix Sum.inr_injective))

/-- Closed-form natural-logarithm mutual information between the two blocks of a nondegenerate
partitioned multivariate Gaussian `multivariateGaussian m S`:
$(I((\mathcal{N}(m, S))_{\mathrm{sumEquivProd}}))_{\mathbb{R}} =
\frac{1}{2} \log(\frac{\det S_{11} \det S_{22}}{\det S})$. -/
theorem toReal_mutualInfo_multivariateGaussian_sumEquivProd
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    (InformationTheory.mutualInfo
      ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd)).toReal =
      2⁻¹ * Real.log
        ((S.submatrix Sum.inl Sum.inl).det * (S.submatrix Sum.inr Sum.inr).det / S.det) := by
  have hS₀ :=
    posDef_fromBlocks_zero (hS.submatrix Sum.inl_injective) (hS.submatrix Sum.inr_injective)
  rw [mutualInfo_multivariateGaussian_sumEquivProd_eq_klDiv m hS,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean m hS hS₀,
    Matrix.det_fromBlocks_zero₁₂, trace_inv_fromBlocks_zero_mul hS]; ring

/-- Closed-form base-$2$ mutual information (in bits) between the two blocks of a nondegenerate
partitioned multivariate Gaussian `multivariateGaussian m S`. -/
theorem mutualInfoBits_multivariateGaussian_sumEquivProd
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    mutualInfoBits ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2
        ((S.submatrix Sum.inl Sum.inl).det * (S.submatrix Sum.inr Sum.inr).det / S.det) := by
  rw [mutualInfoBits_def, toReal_mutualInfo_multivariateGaussian_sumEquivProd m hS, Real.logb]; ring

/-- **Schur-complement determinant factorization** for a positive-definite block matrix:
$\det S = \det(S_{22}) \det(S.\mathrm{gaussianCondCov})$. -/
theorem det_eq_det_submatrix_inr_mul_det_gaussianCondCov
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    S.det = (S.submatrix Sum.inr Sum.inr).det * (S.gaussianCondCov).det := by
  let S₂₂ := S.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS.submatrix Sum.inr_injective
  let _ : Invertible S₂₂ := hS₂₂.isUnit.invertible
  have hblocks : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inr Sum.inl) S₂₂ = S := by ext (i | i) (j | j) <;> rfl
  have hdet := Matrix.det_fromBlocks₂₂ (S.submatrix Sum.inl Sum.inl)
    (S.submatrix Sum.inl Sum.inr) (S.submatrix Sum.inr Sum.inl) S₂₂
  rw [hblocks, Matrix.invOf_eq_nonsing_inv] at hdet
  rw [hdet, Matrix.gaussianCondCov_of_posDef hS₂₂]

/-- Schur-complement form of Gaussian block mutual information (in bits). -/
theorem mutualInfoBits_multivariateGaussian_sumEquivProd_eq_gaussianCondCov
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    mutualInfoBits ((multivariateGaussian m S).map EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 ((S.submatrix Sum.inl Sum.inl).det / (S.gaussianCondCov).det) := by
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  rw [mutualInfoBits_multivariateGaussian_sumEquivProd m hS,
    det_eq_det_submatrix_inr_mul_det_gaussianCondCov hS,
    mul_comm (S.submatrix Sum.inr Sum.inr).det (S.gaussianCondCov).det,
    mul_div_mul_right _ _ hS₂₂.det_pos.ne']

/-- **Conditional Gaussian block mutual information** on `m.gaussianCondKernel S x₂`. -/
theorem mutualInfoBits_gaussianCondKernel_sumEquivProd
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (m : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ κ))
    {S : Matrix ((ι₁ ⊕ ι₂) ⊕ κ) ((ι₁ ⊕ ι₂) ⊕ κ) ℝ} (hS : S.PosDef) (x₂ : EuclideanSpace ℝ κ) :
    mutualInfoBits ((m.gaussianCondKernel S x₂).map EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2
        (((S.gaussianCondCov).submatrix Sum.inl Sum.inl).det *
          ((S.gaussianCondCov).submatrix Sum.inr Sum.inr).det /
          (S.gaussianCondCov).det) := by
  rw [EuclideanSpace.gaussianCondKernel_apply]
  exact mutualInfoBits_multivariateGaussian_sumEquivProd (m.gaussianCondMean S x₂)
    hS.gaussianCondCov

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Joint covariance matrix of $(X, A X + Z)$ on `ι ⊕ κ` for independent zero-mean Gaussian input
$X \sim \mathcal{N}(0, S_X)$ and noise $Z \sim \mathcal{N}(0, S_Z)$. -/
def linearChannelJointCov (SX : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (SZ : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks SX (SX * Aᵀ) (A * SX) (A * SX * Aᵀ + SZ)
omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Definitional unfolding of `linearChannelJointCov`. -/
theorem linearChannelJointCov_def (SX : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (SZ : Matrix κ κ ℝ) :
    linearChannelJointCov SX A SZ =
      Matrix.fromBlocks SX (SX * Aᵀ) (A * SX) (A * SX * Aᵀ + SZ) := (rfl)

private lemma linearChannelJointCov_eq_mul_fromBlocks_zero
    (SX : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (SZ : Matrix κ κ ℝ) :
    linearChannelJointCov SX A SZ =
      Matrix.fromBlocks 1 0 A 1 * Matrix.fromBlocks SX 0 0 SZ *
        (Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 A (1 : Matrix κ κ ℝ))ᵀ := by
  rw [linearChannelJointCov_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]; simp [Matrix.mul_assoc]

/-- The determinant of `linearChannelJointCov SX A SZ` factors as `SX.det * SZ.det`. -/
theorem det_linearChannelJointCov (SX : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (SZ : Matrix κ κ ℝ) :
    (linearChannelJointCov SX A SZ).det = SX.det * SZ.det := by
  rw [linearChannelJointCov_eq_mul_fromBlocks_zero, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]; simp

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- If `SX` and `SZ` are positive definite, then `linearChannelJointCov SX A SZ` is positive
definite. -/
theorem posDef_linearChannelJointCov [Finite κ] {SX : Matrix ι ι ℝ} {SZ : Matrix κ κ ℝ}
    (hX : SX.PosDef) (A : Matrix κ ι ℝ) (hZ : SZ.PosDef) :
    (linearChannelJointCov SX A SZ).PosDef := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  have hdiag : (Matrix.fromBlocks SX 0 0 SZ).PosDef := posDef_fromBlocks_zero hX hZ
  let L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 A (1 : Matrix κ κ ℝ)
  let Linv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 (-A) (1 : Matrix κ κ ℝ)
  have hLinv : L * Linv = 1 := by
    dsimp [L, Linv]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hL_inj : Function.Injective (fun v : ι ⊕ κ → ℝ ↦ v ᵥ* L) := by
    intro u v huv
    have h1 := congrArg (fun w ↦ w ᵥ* Linv) huv
    rwa [Matrix.vecMul_vecMul, hLinv, Matrix.vecMul_one,
      Matrix.vecMul_vecMul, hLinv, Matrix.vecMul_one] at h1
  rw [linearChannelJointCov_eq_mul_fromBlocks_zero]
  change (L * Matrix.fromBlocks SX 0 0 SZ * Lᴴ).PosDef
  exact hdiag.mul_mul_conjTranspose_same hL_inj

/-- Closed-form mutual information (in bits) of a linear Gaussian channel $Y = A X + Z$. -/
theorem mutualInfoBits_linearChannelJointCov {SX : Matrix ι ι ℝ} {SZ : Matrix κ κ ℝ}
    (hX : SX.PosDef) (A : Matrix κ ι ℝ) (hZ : SZ.PosDef) :
    mutualInfoBits ((multivariateGaussian 0 (linearChannelJointCov SX A SZ)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 ((A * SX * Aᵀ + SZ).det / SZ.det) := by
  rw [mutualInfoBits_multivariateGaussian_sumEquivProd 0 (posDef_linearChannelJointCov hX A hZ),
    det_linearChannelJointCov]
  change 2⁻¹ * Real.logb 2 (SX.det * (A * SX * Aᵀ + SZ).det / (SX.det * SZ.det)) = _
  rw [mul_div_mul_left _ _ hX.det_pos.ne']

end GaussianBlockMutualInfo

/-! ### 2. Section II: Four-Node Gaussian Relay Chain Network -/

/-- Parameters of the four-node Gaussian relay chain network: channel gains `h₁, h₂, h₃ : ℝ` and
receiver noise correlation coefficients `ρ₁₂, ρ₁₃, ρ₂₃ : ℝ`. -/
@[ext]
structure FourNodeRelayChain where
  /-- Channel gain $h_1$ from the source node to relay 1 ($Y_1 = h_1 X + Z_1$). -/
  h₁ : ℝ
  /-- Channel gain $h_2$ from relay 1 to relay 2 ($Y_2 = h_2 X_1 + Z_2$). -/
  h₂ : ℝ
  /-- Channel gain $h_3$ from relay 2 to the destination ($Y_3 = h_3 X_2 + Z_3$). -/
  h₃ : ℝ
  /-- Noise correlation coefficient $\rho_{12} = \mathbb{E}[Z_1 Z_2]$. -/
  ρ₁₂ : ℝ
  /-- Noise correlation coefficient $\rho_{13} = \mathbb{E}[Z_1 Z_3]$. -/
  ρ₁₃ : ℝ
  /-- Noise correlation coefficient $\rho_{23} = \mathbb{E}[Z_2 Z_3]$. -/
  ρ₂₃ : ℝ

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-- The $3 \times 3$ noise correlation matrix $K_Z$ of $[Z_1, Z_2, Z_3]$. -/
def noiseCorrMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, net.ρ₁₂, net.ρ₁₃], ![net.ρ₁₂, 1, net.ρ₂₃], ![net.ρ₁₃, net.ρ₂₃, 1]]
/-- Definitional unfolding of `noiseCorrMatrix`. -/
theorem noiseCorrMatrix_def :
    net.noiseCorrMatrix =
      Matrix.of ![![1, net.ρ₁₂, net.ρ₁₃], ![net.ρ₁₂, 1, net.ρ₂₃], ![net.ρ₁₃, net.ρ₂₃, 1]] := (rfl)
/-- `net.noiseCorrMatrix` is symmetric. -/
theorem isSymm_noiseCorrMatrix : net.noiseCorrMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `net.noiseCorrMatrix` is Hermitian. -/
theorem isHermitian_noiseCorrMatrix : net.noiseCorrMatrix.IsHermitian := net.isSymm_noiseCorrMatrix

/-- Closed-form determinant of $K_Z$:
$\det K_Z = 1 + 2 \rho_{12} \rho_{13} \rho_{23} - \rho_{12}^2 - \rho_{13}^2 - \rho_{23}^2$. -/
theorem det_noiseCorrMatrix :
    net.noiseCorrMatrix.det =
      1 + 2 * net.ρ₁₂ * net.ρ₁₃ * net.ρ₂₃ - net.ρ₁₂ ^ 2 - net.ρ₁₃ ^ 2 - net.ρ₂₃ ^ 2 := by
  rw [Matrix.det_fin_three, noiseCorrMatrix_def]; simp; ring
/-- When $K_Z$ is positive definite, $\det K_Z > 0$. -/
theorem det_noiseCorrMatrix_pos {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) : 0 < net.noiseCorrMatrix.det := hK.det_pos
/-- When $K_Z$ is positive semidefinite, $\det K_Z \ge 0$. -/
theorem det_noiseCorrMatrix_nonneg {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosSemidef) : 0 ≤ net.noiseCorrMatrix.det := hK.det_nonneg

private lemma quad_noiseCorrMatrix_01 :
    star ![-net.ρ₁₂, 1, (0 : ℝ)] ⬝ᵥ (net.noiseCorrMatrix *ᵥ ![-net.ρ₁₂, 1, 0]) =
      1 - net.ρ₁₂ ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, noiseCorrMatrix_def]; ring

private lemma quad_noiseCorrMatrix_02 :
    star ![-net.ρ₁₃, (0 : ℝ), 1] ⬝ᵥ (net.noiseCorrMatrix *ᵥ ![-net.ρ₁₃, 0, 1]) =
      1 - net.ρ₁₃ ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, noiseCorrMatrix_def]; ring

private lemma quad_noiseCorrMatrix_12 :
    star ![(0 : ℝ), -net.ρ₂₃, 1] ⬝ᵥ (net.noiseCorrMatrix *ᵥ ![0, -net.ρ₂₃, 1]) =
      1 - net.ρ₂₃ ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, noiseCorrMatrix_def]; ring

/-- Under $K_Z \succ 0$, $0 < 1 - \rho_{12}^2$. -/
theorem one_sub_sq_ρ₁₂_pos {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    0 < 1 - net.ρ₁₂ ^ 2 := by
  have hv : ![-net.ρ₁₂, 1, (0 : ℝ)] ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  linarith [hK.dotProduct_mulVec_pos hv, net.quad_noiseCorrMatrix_01]
/-- Under $K_Z \succ 0$, $\rho_{12}^2 < 1$. -/
theorem sq_ρ₁₂_lt_one {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    net.ρ₁₂ ^ 2 < 1 := by linarith [net.one_sub_sq_ρ₁₂_pos hK]
/-- Under $K_Z \succ 0$, $0 < 1 - \rho_{13}^2$. -/
theorem one_sub_sq_ρ₁₃_pos {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    0 < 1 - net.ρ₁₃ ^ 2 := by
  have hv : ![-net.ρ₁₃, (0 : ℝ), 1] ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  linarith [hK.dotProduct_mulVec_pos hv, net.quad_noiseCorrMatrix_02]
/-- Under $K_Z \succ 0$, $\rho_{13}^2 < 1$. -/
theorem sq_ρ₁₃_lt_one {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    net.ρ₁₃ ^ 2 < 1 := by linarith [net.one_sub_sq_ρ₁₃_pos hK]
/-- Under $K_Z \succ 0$, $0 < 1 - \rho_{23}^2$. -/
theorem one_sub_sq_ρ₂₃_pos {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    0 < 1 - net.ρ₂₃ ^ 2 := by
  have hv : ![(0 : ℝ), -net.ρ₂₃, 1] ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  linarith [hK.dotProduct_mulVec_pos hv, net.quad_noiseCorrMatrix_12]
/-- Under $K_Z \succ 0$, $\rho_{23}^2 < 1$. -/
theorem sq_ρ₂₃_lt_one {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef) :
    net.ρ₂₃ ^ 2 < 1 := by linarith [net.one_sub_sq_ρ₂₃_pos hK]
/-- Under $K_Z \succeq 0$, $0 \le 1 - \rho_{12}^2$. -/
theorem one_sub_sq_ρ₁₂_nonneg {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosSemidef) :
    0 ≤ 1 - net.ρ₁₂ ^ 2 := by
  linarith [hK.dotProduct_mulVec_nonneg ![-net.ρ₁₂, 1, 0], net.quad_noiseCorrMatrix_01]
/-- Under $K_Z \succeq 0$, $0 \le 1 - \rho_{13}^2$. -/
theorem one_sub_sq_ρ₁₃_nonneg {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosSemidef) :
    0 ≤ 1 - net.ρ₁₃ ^ 2 := by
  linarith [hK.dotProduct_mulVec_nonneg ![-net.ρ₁₃, 0, 1], net.quad_noiseCorrMatrix_02]
/-- Under $K_Z \succeq 0$, $0 \le 1 - \rho_{23}^2$. -/
theorem one_sub_sq_ρ₂₃_nonneg {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosSemidef) :
    0 ≤ 1 - net.ρ₂₃ ^ 2 := by
  linarith [hK.dotProduct_mulVec_nonneg ![0, -net.ρ₂₃, 1], net.quad_noiseCorrMatrix_12]

/-- Receiver noise distribution $\mathcal{N}(0, K_Z)$ on `EuclideanSpace ℝ (Fin 3)`. -/
def noiseLaw : Measure (EuclideanSpace ℝ (Fin 3)) := multivariateGaussian 0 net.noiseCorrMatrix
/-- Definitional unfolding of `noiseLaw`. -/
theorem noiseLaw_def : net.noiseLaw = multivariateGaussian 0 net.noiseCorrMatrix := (rfl)
/-- Diagonal channel gain matrix $\mathrm{diag}(h_1, h_2, h_3)$. -/
def gainMatrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![net.h₁, net.h₂, net.h₃]
/-- Definitional unfolding of `gainMatrix`. -/
theorem gainMatrix_def : net.gainMatrix = Matrix.diagonal ![net.h₁, net.h₂, net.h₃] := (rfl)
/-- Four-node relay chain input-output map $Y = \mathrm{diag}(h_1, h_2, h_3) X + Z$. -/
def channelOutput (x z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  net.gainMatrix.toEuclideanLin x + z
/-- Definitional unfolding of `channelOutput`. -/
theorem channelOutput_def (x z : EuclideanSpace ℝ (Fin 3)) :
    net.channelOutput x z = net.gainMatrix.toEuclideanLin x + z := (rfl)

private lemma gainMatrix_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (net.gainMatrix.toEuclideanLin x) i = ![net.h₁, net.h₂, net.h₃] i * x i := by
  have hmul : (net.gainMatrix.toEuclideanLin x).ofLp = net.gainMatrix.mulVec x.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) net.gainMatrix x
  change (net.gainMatrix.toEuclideanLin x).ofLp i = ![net.h₁, net.h₂, net.h₃] i * x.ofLp i
  rw [hmul, gainMatrix_def, Matrix.mulVec_diagonal]

/-- Relay 1 received signal: $Y_1 = h_1 X + Z_1$. -/
@[simp, grind =]
theorem channelOutput_apply_zero (x z : EuclideanSpace ℝ (Fin 3)) :
    net.channelOutput x z 0 = net.h₁ * x 0 + z 0 := by
  rw [channelOutput_def, PiLp.add_apply, net.gainMatrix_toEuclideanLin_apply x 0]; rfl
/-- Relay 2 received signal: $Y_2 = h_2 X_1 + Z_2$. -/
@[simp, grind =]
theorem channelOutput_apply_one (x z : EuclideanSpace ℝ (Fin 3)) :
    net.channelOutput x z 1 = net.h₂ * x 1 + z 1 := by
  rw [channelOutput_def, PiLp.add_apply, net.gainMatrix_toEuclideanLin_apply x 1]; rfl
/-- Destination received signal: $Y_3 = h_3 X_2 + Z_3$. -/
@[simp, grind =]
theorem channelOutput_apply_two (x z : EuclideanSpace ℝ (Fin 3)) :
    net.channelOutput x z 2 = net.h₃ * x 2 + z 2 := by
  rw [channelOutput_def, PiLp.add_apply, net.gainMatrix_toEuclideanLin_apply x 2]; rfl

/-- Conditional channel output distribution $\mathcal{N}(\mathrm{diag}(h_1, h_2, h_3) x, K_Z)$
given input vector $x = (X, X_1, X_2)$. -/
def channelKernel (x : EuclideanSpace ℝ (Fin 3)) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  multivariateGaussian (net.gainMatrix.toEuclideanLin x) net.noiseCorrMatrix
/-- Definitional unfolding of `channelKernel`. -/
theorem channelKernel_def (x : EuclideanSpace ℝ (Fin 3)) :
    net.channelKernel x =
      multivariateGaussian (net.gainMatrix.toEuclideanLin x) net.noiseCorrMatrix := (rfl)

/-- Pushing the noise distribution `net.noiseLaw` forward under `net.channelOutput x` yields
`net.channelKernel x` whenever $K_Z \succeq 0$. -/
theorem map_channelOutput_noiseLaw {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosSemidef) (x : EuclideanSpace ℝ (Fin 3)) :
    net.noiseLaw.map (net.channelOutput x) = net.channelKernel x := by
  have hfun : net.channelOutput x =
      fun z : EuclideanSpace ℝ (Fin 3) ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin z + net.gainMatrix.toEuclideanLin x := by
    funext z; simp [channelOutput_def, add_comm]
  rw [noiseLaw_def, hfun, map_affine_multivariateGaussian 0 hK 1 (net.gainMatrix.toEuclideanLin x)]
  simp [channelKernel_def]

end FourNodeRelayChain

/-! ### 3. Section III: Cut-Set Upper Bounds (Equations (1)–(5)) -/

/-- Cut-set $\mathcal{S}_1 = \{0\}$ (source node $X$ only) in the four-node relay chain. -/
def cutSetS1 : Finset (Fin 4) := {0}
/-- Cut-set $\mathcal{S}_2 = \{0, 1\}$ (source $X$ and relay 1 $X_1$). -/
def cutSetS2 : Finset (Fin 4) := {0, 1}
/-- Cut-set $\mathcal{S}_3 = \{0, 1, 2\}$ (source $X$, relay 1 $X_1$, and relay 2 $X_2$). -/
def cutSetS3 : Finset (Fin 4) := {0, 1, 2}
/-- Cut-set $\mathcal{S}_4 = \{0, 2\}$ (source $X$ and relay 2 $X_2$). -/
def cutSetS4 : Finset (Fin 4) := {0, 2}
/-- Definitional unfolding of `cutSetS1`. -/
theorem cutSetS1_def : cutSetS1 = ({0} : Finset (Fin 4)) := (rfl)
/-- Definitional unfolding of `cutSetS2`. -/
theorem cutSetS2_def : cutSetS2 = ({0, 1} : Finset (Fin 4)) := (rfl)
/-- Definitional unfolding of `cutSetS3`. -/
theorem cutSetS3_def : cutSetS3 = ({0, 1, 2} : Finset (Fin 4)) := (rfl)
/-- Definitional unfolding of `cutSetS4`. -/
theorem cutSetS4_def : cutSetS4 = ({0, 2} : Finset (Fin 4)) := (rfl)

/-- Exhaustive classification of all source-destination cuts $\mathcal{S} \subseteq \mathrm{Fin}\,4$
separating source `0` from destination `3`. -/
theorem mem_fourNodeCuts_iff (S : Finset (Fin 4)) :
    (0 : Fin 4) ∈ S ∧ (3 : Fin 4) ∉ S ↔
      S = cutSetS1 ∨ S = cutSetS2 ∨ S = cutSetS3 ∨ S = cutSetS4 := by
  revert S; decide

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-- Cut-set upper bound $\overline{C}(\mathcal{S}_1)$ on cut $\mathcal{S}_1 = \{X\}$. -/
def cutSetBoundS1 : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 / net.noiseCorrMatrix.det)
/-- Definitional unfolding of `cutSetBoundS1`. -/
theorem cutSetBoundS1_def :
    net.cutSetBoundS1 =
      2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 / net.noiseCorrMatrix.det) := (rfl)
/-- Cut-set upper bound $\overline{C}(\mathcal{S}_2)$ on cut $\mathcal{S}_2 = \{X, X_1\}$. -/
def cutSetBoundS2 : ℝ := 2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 - net.ρ₂₃ ^ 2))
/-- Definitional unfolding of `cutSetBoundS2`. -/
theorem cutSetBoundS2_def :
    net.cutSetBoundS2 = 2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 - net.ρ₂₃ ^ 2)) := (rfl)
/-- Cut-set upper bound $\overline{C}(\mathcal{S}_3)$ on cut $\mathcal{S}_3 = \{X, X_1, X_2\}$. -/
def cutSetBoundS3 : ℝ := 2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2)
/-- Definitional unfolding of `cutSetBoundS3`. -/
theorem cutSetBoundS3_def : net.cutSetBoundS3 = 2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) := (rfl)
/-- Cut-set upper bound $\overline{C}(\mathcal{S}_4)$ on cut $\mathcal{S}_4 = \{X, X_2\}$. -/
def cutSetBoundS4 : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (net.h₁ ^ 2 + net.h₃ ^ 2 + net.h₁ ^ 2 * net.h₃ ^ 2) / (1 - net.ρ₁₃ ^ 2))
/-- Definitional unfolding of `cutSetBoundS4`. -/
theorem cutSetBoundS4_def :
    net.cutSetBoundS4 =
      2⁻¹ * Real.logb 2
        (1 + (net.h₁ ^ 2 + net.h₃ ^ 2 + net.h₁ ^ 2 * net.h₃ ^ 2) / (1 - net.ρ₁₃ ^ 2)) := (rfl)
/-- Four-cut upper bound $\min\{\overline{C}(\mathcal{S}_1), \overline{C}(\mathcal{S}_2),
\overline{C}(\mathcal{S}_3), \overline{C}(\mathcal{S}_4)\}$. -/
def cutSetBound4 : ℝ :=
  min (min net.cutSetBoundS1 net.cutSetBoundS2) (min net.cutSetBoundS3 net.cutSetBoundS4)
/-- Definitional unfolding of `cutSetBound4`. -/
theorem cutSetBound4_def :
    net.cutSetBound4 =
      min (min net.cutSetBoundS1 net.cutSetBoundS2) (min net.cutSetBoundS3 net.cutSetBoundS4) :=
  (rfl)
/-- Active three-cut upper bound $\overline{C} = \min\{\overline{C}(\mathcal{S}_1),
\overline{C}(\mathcal{S}_2), \overline{C}(\mathcal{S}_3)\}$. -/
def cutSetBound : ℝ := min (min net.cutSetBoundS1 net.cutSetBoundS2) net.cutSetBoundS3
/-- Definitional unfolding of `cutSetBound`. -/
theorem cutSetBound_def :
    net.cutSetBound = min (min net.cutSetBoundS1 net.cutSetBoundS2) net.cutSetBoundS3 := (rfl)

/-- Joint Gaussian covariance matrix of $(X, (h_1 X + Z_1, Z_2, Z_3))$ on `Unit ⊕ Fin 3` for
conditional input variance $\mathrm{Var}(X \mid X_1, X_2) = v$. -/
def cutS1JointCov (v : ℝ) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ v)
    (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) net.noiseCorrMatrix
/-- Definitional unfolding of `cutS1JointCov`. -/
theorem cutS1JointCov_def (v : ℝ) :
    net.cutS1JointCov v =
      linearChannelJointCov (Matrix.of fun _ _ ↦ v)
        (Matrix.of fun i _ ↦ if i = 0 then net.h₁ else 0) net.noiseCorrMatrix := (rfl)

private lemma posDef_unit_matrix {v : ℝ} (hv : 0 < v) :
    (Matrix.of fun _ _ : Unit ↦ v).PosDef := by
  have hHerm : (Matrix.of fun _ _ : Unit ↦ v).IsHermitian := by ext _ _; rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun ⟨⟩ ↦ h)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Pi.star_apply, star_trivial,
    Matrix.of_apply]
  nlinarith [sq_pos_of_ne_zero hx0]

/-- When $0 < v$ and $K_Z \succ 0$, `net.cutS1JointCov v` is positive definite. -/
theorem posDef_cutS1JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v)
    (hK : net.noiseCorrMatrix.PosDef) : (net.cutS1JointCov v).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix hv) _ hK
/-- For conditional input variance $v > 0$ and $K_Z \succ 0$, the Gaussian block mutual information
of $(X, (h_1 X + Z_1, Z_2, Z_3))$ equals
$\frac{1}{2} \log_2(1 + \frac{(1 - \rho_{23}^2) h_1^2 v}{|K_Z|})$. -/
theorem mutualInfoBits_cutS1JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v)
    (hK : net.noiseCorrMatrix.PosDef) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS1JointCov v)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 * v / net.noiseCorrMatrix.det) := by
  rw [cutS1JointCov_def, mutualInfoBits_linearChannelJointCov (posDef_unit_matrix hv) _ hK]
  have hdet : ((Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 3) then net.h₁ else 0) *
      (Matrix.of fun _ _ : Unit ↦ v) *
      (Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 3) then net.h₁ else 0)ᵀ +
      net.noiseCorrMatrix).det =
      net.noiseCorrMatrix.det + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 * v := by
    rw [Matrix.det_fin_three, net.det_noiseCorrMatrix, noiseCorrMatrix_def]
    simp [Matrix.mul_apply]; ring
  rw [hdet, add_div, div_self hK.det_pos.ne']
/-- At unit input power $v = 1$, the Gaussian mutual information on cut $\mathcal{S}_1$ equals
$\overline{C}(\mathcal{S}_1)$. -/
theorem mutualInfoBits_cutS1JointCov_one {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS1JointCov 1)).map
        EuclideanSpace.sumEquivProd) = net.cutSetBoundS1 := by
  rw [net.mutualInfoBits_cutS1JointCov zero_lt_one hK, mul_one, cutSetBoundS1_def]

private lemma half_logb_one_add_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    2⁻¹ * Real.logb 2 (1 + a) ≤ 2⁻¹ * Real.logb 2 (1 + b) :=
  mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) (by norm_num)

/-- For every conditional input variance $v \in [0, 1]$ and $K_Z \succ 0$, the cut-$\mathcal{S}_1$
Gaussian mutual information is bounded above by $\overline{C}(\mathcal{S}_1)$. -/
theorem cutS1Rate_le_cutSetBoundS1 {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosDef) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 * v / net.noiseCorrMatrix.det) ≤
      net.cutSetBoundS1 := by
  have hdet : 0 ≤ net.noiseCorrMatrix.det := hK.det_pos.le
  have hnum : 0 ≤ (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 :=
    mul_nonneg (net.one_sub_sq_ρ₂₃_pos hK).le (sq_nonneg net.h₁)
  exact half_logb_one_add_le (div_nonneg (mul_nonneg hnum hv.1) hdet)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hnum hv.2) hdet)

private lemma posDef_equicorr_fin_two {ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    (Matrix.equicorr (Fin 2) ρ).PosDef := by
  have hmem : ρ ∈ Set.Ioo (-1 / ((Fintype.card (Fin 2) : ℝ) - 1)) 1 := by
    have habs : |ρ| < 1 := by rwa [← sq_lt_one_iff_abs_lt_one]
    rw [Fintype.card_fin]; norm_num; exact abs_lt.mp habs
  exact Matrix.posDef_equicorr_of_mem_Ioo (by simp) hmem

private lemma det_equicorr_fin_two (ρ : ℝ) : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_equicorr, Fintype.card_fin]; ring

/-- Joint Gaussian covariance matrix of $(X_1, (h_2 X_1 + Z_2, Z_3))$ on `Unit ⊕ Fin 2` for
conditional input variance $\mathrm{Var}(X_1 \mid X_2) = v$. -/
def cutS2JointCov (v : ℝ) : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ ↦ v)
    (Matrix.of fun i _ ↦ if i = 0 then net.h₂ else 0) (Matrix.equicorr (Fin 2) net.ρ₂₃)
/-- Definitional unfolding of `cutS2JointCov`. -/
theorem cutS2JointCov_def (v : ℝ) :
    net.cutS2JointCov v =
      linearChannelJointCov (Matrix.of fun _ _ ↦ v)
        (Matrix.of fun i _ ↦ if i = 0 then net.h₂ else 0) (Matrix.equicorr (Fin 2) net.ρ₂₃) :=
  (rfl)
/-- When $0 < v$ and $\rho_{23}^2 < 1$, `net.cutS2JointCov v` is positive definite. -/
theorem posDef_cutS2JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v)
    (hρ : net.ρ₂₃ ^ 2 < 1) : (net.cutS2JointCov v).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix hv) _ (posDef_equicorr_fin_two hρ)
/-- For conditional input variance $v > 0$ and $\rho_{23}^2 < 1$, the Gaussian block mutual
information of $(X_1, (h_2 X_1 + Z_2, Z_3))$ equals
$\frac{1}{2} \log_2(1 + \frac{h_2^2 v}{1 - \rho_{23}^2})$. -/
theorem mutualInfoBits_cutS2JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v)
    (hρ : net.ρ₂₃ ^ 2 < 1) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS2JointCov v)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 * v / (1 - net.ρ₂₃ ^ 2)) := by
  have hpd := posDef_equicorr_fin_two hρ
  rw [cutS2JointCov_def, mutualInfoBits_linearChannelJointCov (posDef_unit_matrix hv) _ hpd]
  have hdet : ((Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₂ else 0) *
      (Matrix.of fun _ _ : Unit ↦ v) *
      (Matrix.of fun i (_ : Unit) ↦ if i = (0 : Fin 2) then net.h₂ else 0)ᵀ +
      Matrix.equicorr (Fin 2) net.ρ₂₃).det =
      (1 - net.ρ₂₃ ^ 2) + net.h₂ ^ 2 * v := by
    rw [Matrix.det_fin_two]; simp [Matrix.mul_apply, Matrix.equicorr_apply]; ring
  rw [hdet, det_equicorr_fin_two, add_div, div_self (sub_pos.mpr hρ).ne']
/-- At unit input power $v = 1$, the Gaussian mutual information on cut $\mathcal{S}_2$ equals
$\overline{C}(\mathcal{S}_2)$. -/
theorem mutualInfoBits_cutS2JointCov_one {net : FourNodeRelayChain} (hρ : net.ρ₂₃ ^ 2 < 1) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS2JointCov 1)).map
        EuclideanSpace.sumEquivProd) = net.cutSetBoundS2 := by
  rw [net.mutualInfoBits_cutS2JointCov zero_lt_one hρ, mul_one, cutSetBoundS2_def]
/-- For every conditional input variance $v \in [0, 1]$ and $\rho_{23}^2 < 1$, the
cut-$\mathcal{S}_2$ Gaussian mutual information is bounded above by $\overline{C}(\mathcal{S}_2)$.
-/
theorem cutS2Rate_le_cutSetBoundS2 {net : FourNodeRelayChain} (hρ : net.ρ₂₃ ^ 2 < 1)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 * v / (1 - net.ρ₂₃ ^ 2)) ≤ net.cutSetBoundS2 := by
  have hρ_nn : 0 ≤ 1 - net.ρ₂₃ ^ 2 := (sub_pos.mpr hρ).le
  exact half_logb_one_add_le (div_nonneg (mul_nonneg (sq_nonneg net.h₂) hv.1) hρ_nn)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg net.h₂) hv.2) hρ_nn)

/-- Joint Gaussian covariance matrix of $(X_2, h_3 X_2 + Z_3)$ on `Unit ⊕ Unit` for input variance
$\mathrm{Var}(X_2) = v$. -/
def cutS3JointCov (v : ℝ) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
  linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ v)
    (Matrix.of fun _ _ : Unit ↦ net.h₃) (1 : Matrix Unit Unit ℝ)
/-- Definitional unfolding of `cutS3JointCov`. -/
theorem cutS3JointCov_def (v : ℝ) :
    net.cutS3JointCov v =
      linearChannelJointCov (Matrix.of fun _ _ : Unit ↦ v)
        (Matrix.of fun _ _ : Unit ↦ net.h₃) (1 : Matrix Unit Unit ℝ) := (rfl)
/-- When $0 < v$, `net.cutS3JointCov v` is positive definite. -/
theorem posDef_cutS3JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v) :
    (net.cutS3JointCov v).PosDef :=
  posDef_linearChannelJointCov (posDef_unit_matrix hv) _ Matrix.PosDef.one
/-- For input variance $v > 0$, the Gaussian block mutual information of $(X_2, h_3 X_2 + Z_3)$
equals $\frac{1}{2} \log_2(1 + h_3^2 v)$. -/
theorem mutualInfoBits_cutS3JointCov {net : FourNodeRelayChain} {v : ℝ} (hv : 0 < v) :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS3JointCov v)).map
        EuclideanSpace.sumEquivProd) =
      2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2 * v) := by
  rw [cutS3JointCov_def,
    mutualInfoBits_linearChannelJointCov (posDef_unit_matrix hv) _ Matrix.PosDef.one,
    Matrix.det_one, div_one, Matrix.det_unique]
  congr 2; simp [Matrix.mul_apply]; ring
/-- At unit input power $v = 1$, the Gaussian mutual information on cut $\mathcal{S}_3$ equals
$\overline{C}(\mathcal{S}_3)$. -/
theorem mutualInfoBits_cutS3JointCov_one :
    mutualInfoBits ((multivariateGaussian 0 (net.cutS3JointCov 1)).map
        EuclideanSpace.sumEquivProd) = net.cutSetBoundS3 := by
  rw [net.mutualInfoBits_cutS3JointCov zero_lt_one, mul_one, cutSetBoundS3_def]
/-- For every input variance $v \in [0, 1]$, the cut-$\mathcal{S}_3$ Gaussian mutual information is
bounded above by $\overline{C}(\mathcal{S}_3)$. -/
theorem cutS3Rate_le_cutSetBoundS3 {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2 * v) ≤ net.cutSetBoundS3 :=
  half_logb_one_add_le (mul_nonneg (sq_nonneg net.h₃) hv.1)
    (mul_le_of_le_one_right (sq_nonneg net.h₃) hv.2)

/-- Joint Gaussian covariance matrix of $((X, X_2), (h_1 X + Z_1, h_3 X_2 + Z_3))$ on
`Fin 2 ⊕ Fin 2` for independent unit-variance Gaussian inputs $X, X_2 \sim \mathcal{N}(0, 1)$. -/
def cutS4JointCov : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  linearChannelJointCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (Matrix.diagonal ![net.h₁, net.h₃]) (Matrix.equicorr (Fin 2) net.ρ₁₃)
/-- Definitional unfolding of `cutS4JointCov`. -/
theorem cutS4JointCov_def :
    net.cutS4JointCov =
      linearChannelJointCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.diagonal ![net.h₁, net.h₃]) (Matrix.equicorr (Fin 2) net.ρ₁₃) := (rfl)
/-- When $\rho_{13}^2 < 1$, `net.cutS4JointCov` is positive definite. -/
theorem posDef_cutS4JointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1) :
    net.cutS4JointCov.PosDef :=
  posDef_linearChannelJointCov Matrix.PosDef.one _ (posDef_equicorr_fin_two hρ)
/-- For $\rho_{13}^2 < 1$, the Gaussian block mutual information of
$((X, X_2), (h_1 X + Z_1, h_3 X_2 + Z_3))$ equals $\overline{C}(\mathcal{S}_4)$. -/
theorem mutualInfoBits_cutS4JointCov {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1) :
    mutualInfoBits ((multivariateGaussian 0 net.cutS4JointCov).map
        EuclideanSpace.sumEquivProd) = net.cutSetBoundS4 := by
  have hpd := posDef_equicorr_fin_two hρ
  rw [cutS4JointCov_def, mutualInfoBits_linearChannelJointCov Matrix.PosDef.one _ hpd]
  have hdet : (Matrix.diagonal ![net.h₁, net.h₃] * 1 * (Matrix.diagonal ![net.h₁, net.h₃])ᵀ +
      Matrix.equicorr (Fin 2) net.ρ₁₃).det =
      (1 - net.ρ₁₃ ^ 2) + (net.h₁ ^ 2 + net.h₃ ^ 2 + net.h₁ ^ 2 * net.h₃ ^ 2) := by
    rw [Matrix.det_fin_two]; simp [Matrix.equicorr_apply]; ring
  rw [hdet, det_equicorr_fin_two, add_div, div_self (sub_pos.mpr hρ).ne', cutSetBoundS4_def]
/-- Redundancy of cut-set $\mathcal{S}_4$: when $\rho_{13}^2 < 1$,
$\overline{C}(\mathcal{S}_3) \le \overline{C}(\mathcal{S}_4)$. -/
theorem cutSetBoundS3_le_cutSetBoundS4 {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1) :
    net.cutSetBoundS3 ≤ net.cutSetBoundS4 := by
  have hnum : net.h₃ ^ 2 * (1 - net.ρ₁₃ ^ 2) ≤
      net.h₁ ^ 2 + net.h₃ ^ 2 + net.h₁ ^ 2 * net.h₃ ^ 2 := by
    nlinarith [sq_nonneg net.h₁, sq_nonneg net.h₃, sq_nonneg net.ρ₁₃]
  exact half_logb_one_add_le (sq_nonneg net.h₃) ((le_div_iff₀ (sub_pos.mpr hρ)).mpr hnum)
/-- Because $\overline{C}(\mathcal{S}_3) \le \overline{C}(\mathcal{S}_4)$, the four-cut minimum
`cutSetBound4` equals the three-cut minimum `cutSetBound`. -/
theorem cutSetBound4_eq_cutSetBound {net : FourNodeRelayChain} (hρ : net.ρ₁₃ ^ 2 < 1) :
    net.cutSetBound4 = net.cutSetBound := by
  rw [cutSetBound4_def, cutSetBound_def, min_eq_left (net.cutSetBoundS3_le_cutSetBoundS4 hρ)]
/-- Minimax cut-set upper bound: for any conditional variance tuple $(v_1, v_2, v_3) \in [0, 1]^3$
and $K_Z \succ 0$, the minimum of the four Gaussian cut-set mutual informations is bounded above by
`net.cutSetBound`. -/
theorem min_fourCuts_le_cutSetBound {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef)
    {v₁ v₂ v₃ : ℝ} (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1)
    (hv₃ : v₃ ∈ Set.Icc (0 : ℝ) 1) {I₄ : ℝ} (hI₄ : I₄ ≤ net.cutSetBoundS4) :
    min
      (min (2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 * v₁ / net.noiseCorrMatrix.det))
        (2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 * v₂ / (1 - net.ρ₂₃ ^ 2))))
      (min (2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2 * v₃)) I₄) ≤
      net.cutSetBound := by
  rw [← net.cutSetBound4_eq_cutSetBound (net.sq_ρ₁₃_lt_one hK), cutSetBound4_def]
  exact min_le_min
    (min_le_min (net.cutS1Rate_le_cutSetBoundS1 hK hv₁)
      (net.cutS2Rate_le_cutSetBoundS2 (net.sq_ρ₂₃_lt_one hK) hv₂))
    (min_le_min (net.cutS3Rate_le_cutSetBoundS3 hv₃) hI₄)

end FourNodeRelayChain

/-! ### 4. Section III: Theorem 1 (Noisy Network Coding Theorem) & Closed-Form NNC Rates -/

/-- An $N$-node discrete memoryless network (DMN) with node input alphabets `X : Fin N → Type*`,
node output alphabets `Y : Fin N → Type*`, transition probability kernel $p(y^N \mid x^N)$
(`channel`), and common multicast destination set $\mathcal{D}$ (`dest`). -/
structure DiscreteMemorylessNetwork (N : ℕ) (X Y : Fin N → Type*) where
  /-- Memoryless network channel transition law $p(y^N \mid x^N)$. -/
  channel : (∀ k, X k) → PMF (∀ k, Y k)
  /-- Multicast destination node set $\mathcal{D} \subseteq [1:N]$. -/
  dest : Finset (Fin N)

section NoisyNetworkCodingDMN
variable {N : ℕ} {Q : Type*} {X Y YHat : Fin N → Type*}

/-- The factored noisy network coding joint probability mass function on
$Q \times (\prod_k X_k) \times (\prod_k Y_k) \times (\prod_k \hat{Y}_k)$ corresponding to
$p(q) \prod_{k=1}^N p(x_k \mid q)\, p(y^N \mid x^N) \prod_{k=1}^N p(\hat{y}_k \mid y_k, x_k, q)$.
-/
def nncJointPMF (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k)) :
    PMF (Q × (∀ k, X k) × (∀ k, Y k) × (∀ k, YHat k)) :=
  pQ.bind fun q ↦
    (PMF.pi fun k ↦ pX k q).bind fun x ↦
      (dmn.channel x).bind fun y ↦
        (PMF.pi fun k ↦ pYHat k (y k) (x k) q).map fun yHat ↦ (q, x, y, yHat)
/-- Definitional unfolding of `nncJointPMF`. -/
theorem nncJointPMF_def (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k)) :
    nncJointPMF dmn pQ pX pYHat =
      pQ.bind fun q ↦
        (PMF.pi fun k ↦ pX k q).bind fun x ↦
          (dmn.channel x).bind fun y ↦
            (PMF.pi fun k ↦ pYHat k (y k) (x k) q).map fun yHat ↦ (q, x, y, yHat) := (rfl)

/-- Pointwise evaluation of `nncJointPMF`. -/
@[simp, grind =]
theorem nncJointPMF_apply (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k))
    (q : Q) (x : ∀ k, X k) (y : ∀ k, Y k) (yHat : ∀ k, YHat k) :
    nncJointPMF dmn pQ pX pYHat (q, x, y, yHat) =
      pQ q * (∏ k : Fin N, pX k q (x k)) * dmn.channel x y *
        (∏ k : Fin N, pYHat k (y k) (x k) q (yHat k)) := by
  classical
  rw [nncJointPMF_def, PMF.bind_apply, tsum_eq_single q]
  · rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.bind_apply, tsum_eq_single y]
      · rw [PMF.map_apply, tsum_eq_single yHat]
        · simp [PMF.pi_apply, mul_assoc]
        · intro yHat' hyHat'; simp [hyHat'.symm]
      · intro y' hy'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hy'.symm], mul_zero]
    · intro x' hx'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hx'.symm], mul_zero], mul_zero]
  · intro q' hq'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hq'.symm], mul_zero], mul_zero],
      mul_zero]

/-- Coordinate restriction $v(\mathcal{S})$ of a tuple $v : \forall k, \alpha_k$ to
$\mathcal{S} \subseteq \mathrm{Fin}\,N$. -/
def restrictFinset {α : Fin N → Type*} (S : Finset (Fin N)) (v : ∀ k, α k) :
    ∀ k : ↥S, α k.1 := fun k ↦ v k.1
/-- Definitional unfolding of `restrictFinset`. -/
theorem restrictFinset_def {α : Fin N → Type*} (S : Finset (Fin N)) (v : ∀ k, α k) :
    restrictFinset S v = fun k : ↥S ↦ v k.1 := (rfl)
/-- Pointwise evaluation of `restrictFinset`. -/
@[simp, grind =]
theorem restrictFinset_apply {α : Fin N → Type*} (S : Finset (Fin N)) (v : ∀ k, α k) (k : ↥S) :
    restrictFinset S v k = v k.1 := (rfl)

/-- Cut sum-rate $R(\mathcal{S}) = \sum_{k \in \mathcal{S}} R_k$. -/
def cutRateSum (R : Fin N → ℝ) (S : Finset (Fin N)) : ℝ := ∑ k ∈ S, R k
/-- Definitional unfolding of `cutRateSum`. -/
theorem cutRateSum_def (R : Fin N → ℝ) (S : Finset (Fin N)) :
    cutRateSum R S = ∑ k ∈ S, R k := (rfl)

variable [Fintype Q] [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)] [∀ k, Fintype (YHat k)]

/-- The single-letter noisy network coding rate expression (in base-$2$ bits) for cut
$\mathcal{S} \subseteq \mathrm{Fin}\,N$ and destination node $d \in \mathrm{Fin}\,N$,
evaluated under the canonical discrete $\sigma$-algebra `⊤` on the finite alphabets. -/
def nncCutDestRate (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k))
    (S : Finset (Fin N)) (d : Fin N) : ℝ :=
  let _ : MeasurableSpace Q := ⊤
  let _ : ∀ k, MeasurableSpace (X k) := fun _ ↦ ⊤
  let _ : ∀ k, MeasurableSpace (Y k) := fun _ ↦ ⊤
  let _ : ∀ k, MeasurableSpace (YHat k) := fun _ ↦ ⊤
  let P := (nncJointPMF dmn pQ pX pYHat).toMeasure
  (Real.log 2)⁻¹ *
    (InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.1)
        (fun ω ↦ (restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d))
        (fun ω ↦ (restrictFinset Sᶜ ω.2.1, ω.1)) P -
      InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.2.1)
        (fun ω ↦ restrictFinset S ω.2.2.2)
        (fun ω ↦ (ω.2.1, restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d, ω.1)) P)

/-- Definitional unfolding of `nncCutDestRate` under any discrete measurable space instances. -/
theorem nncCutDestRate_def [mQ : MeasurableSpace Q] [hmQ : DiscreteMeasurableSpace Q]
    [mX : ∀ k, MeasurableSpace (X k)] [hmX : ∀ k, DiscreteMeasurableSpace (X k)]
    [mY : ∀ k, MeasurableSpace (Y k)] [hmY : ∀ k, DiscreteMeasurableSpace (Y k)]
    [mYHat : ∀ k, MeasurableSpace (YHat k)] [hmYHat : ∀ k, DiscreteMeasurableSpace (YHat k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k))
    (S : Finset (Fin N)) (d : Fin N) :
    nncCutDestRate dmn pQ pX pYHat S d =
      (Real.log 2)⁻¹ *
        (InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.1)
            (fun ω ↦ (restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d))
            (fun ω ↦ (restrictFinset Sᶜ ω.2.1, ω.1)) (nncJointPMF dmn pQ pX pYHat).toMeasure -
          InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.2.1)
            (fun ω ↦ restrictFinset S ω.2.2.2)
            (fun ω ↦ (ω.2.1, restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d, ω.1))
            (nncJointPMF dmn pQ pX pYHat).toMeasure) := by
  have eQ : mQ = ⊤ := le_antisymm le_top fun _ _ ↦ MeasurableSet.of_discrete
  have eX : mX = fun _ ↦ ⊤ := funext fun k ↦
    le_antisymm le_top fun _ _ ↦ @MeasurableSet.of_discrete _ _ (hmX k) _
  have eY : mY = fun _ ↦ ⊤ := funext fun k ↦
    le_antisymm le_top fun _ _ ↦ @MeasurableSet.of_discrete _ _ (hmY k) _
  have eYHat : mYHat = fun _ ↦ ⊤ := funext fun k ↦
    le_antisymm le_top fun _ _ ↦ @MeasurableSet.of_discrete _ _ (hmYHat k) _
  clear hmQ hmX hmY hmYHat
  subst eQ eX eY eYHat
  rfl

/-- Because the conditional mutual information compression penalty is nonnegative,
`nncCutDestRate` never exceeds the forward conditional mutual information. -/
theorem nncCutDestRate_le_forwardInfo
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    [∀ k, MeasurableSpace (X k)] [∀ k, DiscreteMeasurableSpace (X k)]
    [∀ k, MeasurableSpace (Y k)] [∀ k, DiscreteMeasurableSpace (Y k)]
    [∀ k, MeasurableSpace (YHat k)] [∀ k, DiscreteMeasurableSpace (YHat k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k))
    (S : Finset (Fin N)) (d : Fin N) :
    nncCutDestRate dmn pQ pX pYHat S d ≤
      (Real.log 2)⁻¹ *
        InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.1)
          (fun ω ↦ (restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d))
          (fun ω ↦ (restrictFinset Sᶜ ω.2.1, ω.1)) (nncJointPMF dmn pQ pX pYHat).toMeasure := by
  have hpen : 0 ≤ InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.2.1)
      (fun ω ↦ restrictFinset S ω.2.2.2)
      (fun ω ↦ (ω.2.1, restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d, ω.1))
      (nncJointPMF dmn pQ pX pYHat).toMeasure :=
    InformationTheory.condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [nncCutDestRate_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.log_pos (by norm_num)).le)

private lemma condMutualInfoRVReal_eq_zero_of_subsingleton_left
    {Ω A B C : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Subsingleton A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {U : Ω → A} {V : Ω → B} {W : Ω → C} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    InformationTheory.condMutualInfoRVReal U V W P = 0 := by
  have hne : Nonempty Ω := by
    by_contra h
    have : IsEmpty Ω := not_nonempty_iff.mp h
    exact IsProbabilityMeasure.ne_zero P (Subsingleton.elim P 0)
  obtain ⟨ω₀⟩ := hne
  have hU_const : U = fun _ ↦ U ω₀ := funext fun ω ↦ Subsingleton.elim (U ω) (U ω₀)
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub hU hV hW, hU_const,
    InformationTheory.condEntropyRVReal_const_left (U ω₀) hW,
    InformationTheory.condEntropyRVReal_const_left (U ω₀) (hV.prodMk hW), sub_self]

/-- When all node output alphabets inside $\mathcal{S}$ are subsingleton, the compression penalty
vanishes and `nncCutDestRate` reduces to the forward conditional mutual information. -/
theorem nncCutDestRate_eq_forwardInfo_of_subsingleton
    [MeasurableSpace Q] [DiscreteMeasurableSpace Q]
    [∀ k, MeasurableSpace (X k)] [∀ k, DiscreteMeasurableSpace (X k)]
    [∀ k, MeasurableSpace (Y k)] [∀ k, DiscreteMeasurableSpace (Y k)]
    [∀ k, MeasurableSpace (YHat k)] [∀ k, DiscreteMeasurableSpace (YHat k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (pQ : PMF Q)
    (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k))
    (S : Finset (Fin N)) (d : Fin N) [Subsingleton (∀ k : ↥S, Y k.1)] :
    nncCutDestRate dmn pQ pX pYHat S d =
      (Real.log 2)⁻¹ *
        InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.1)
          (fun ω ↦ (restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d))
          (fun ω ↦ (restrictFinset Sᶜ ω.2.1, ω.1)) (nncJointPMF dmn pQ pX pYHat).toMeasure := by
  have h0 : InformationTheory.condMutualInfoRVReal (fun ω ↦ restrictFinset S ω.2.2.1)
      (fun ω ↦ restrictFinset S ω.2.2.2)
      (fun ω ↦ (ω.2.1, restrictFinset Sᶜ ω.2.2.2, ω.2.2.1 d, ω.1))
      (nncJointPMF dmn pQ pX pYHat).toMeasure = 0 :=
    condMutualInfoRVReal_eq_zero_of_subsingleton_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [nncCutDestRate_def, h0, sub_zero]

end NoisyNetworkCodingDMN

/-- Noisy network coding achievable rate condition for auxiliary time-sharing alphabet `Q` and
quantization alphabets `YHat` (over all nonempty cut-sets $\mathcal{S}$ separating a destination
$d \in \mathcal{S}^c \cap \mathcal{D}$). -/
def IsNNCAchievableRate {N : ℕ} {X Y : Fin N → Type*}
    [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (Q : Type*) [Fintype Q]
    (YHat : Fin N → Type*) [∀ k, Fintype (YHat k)] (R : Fin N → ℝ) : Prop :=
  ∃ (pQ : PMF Q) (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k)),
    ∀ S : Finset (Fin N), S.Nonempty → ∀ d ∈ Sᶜ ∩ dmn.dest,
      cutRateSum R S < nncCutDestRate dmn pQ pX pYHat S d
/-- Definitional unfolding of `IsNNCAchievableRate`. -/
theorem isNNCAchievableRate_def {N : ℕ} {X Y : Fin N → Type*}
    [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (Q : Type*) [Fintype Q]
    (YHat : Fin N → Type*) [∀ k, Fintype (YHat k)] (R : Fin N → ℝ) :
    IsNNCAchievableRate dmn Q YHat R =
      ∃ (pQ : PMF Q) (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k)),
        ∀ S : Finset (Fin N), S.Nonempty → ∀ d ∈ Sᶜ ∩ dmn.dest,
          cutRateSum R S < nncCutDestRate dmn pQ pX pYHat S d := (rfl)
/-- Equivalence characterization of `IsNNCAchievableRate`. -/
theorem isNNCAchievableRate_iff {N : ℕ} {X Y : Fin N → Type*}
    [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
    (dmn : DiscreteMemorylessNetwork N X Y) (Q : Type*) [Fintype Q]
    (YHat : Fin N → Type*) [∀ k, Fintype (YHat k)] {R : Fin N → ℝ} :
    IsNNCAchievableRate dmn Q YHat R ↔
      ∃ (pQ : PMF Q) (pX : ∀ k, Q → PMF (X k)) (pYHat : ∀ k, Y k → X k → Q → PMF (YHat k)),
        ∀ S : Finset (Fin N), S.Nonempty → ∀ d ∈ Sᶜ ∩ dmn.dest,
          cutRateSum R S < nncCutDestRate dmn pQ pX pYHat S d := Iff.rfl

/-! #### Operational point-to-point specialization of Theorem 1 via Shannon's coding theorem -/

section PointToPointSpecialization

/-- Node input family for a $2$-node point-to-point channel (`0` = source `X₀`, `1` = `Unit`). -/
abbrev ptpInput (X₀ : Type) : Fin 2 → Type := Fin.cases X₀ (fun _ ↦ Unit)
/-- Node output family for a $2$-node point-to-point channel (`0` = `Unit`, `1` = destination `Y₁`).
-/
abbrev ptpOutput (Y₁ : Type) : Fin 2 → Type := Fin.cases Unit (fun _ ↦ Y₁)

/-- Local `Fintype` instance on `ptpInput X₀ k`. -/
local instance instFintypePtpInput {X₀ : Type} [Fintype X₀] (k : Fin 2) :
    Fintype (ptpInput X₀ k) :=
  Fin.cases (inferInstanceAs (Fintype X₀)) (fun _ ↦ inferInstanceAs (Fintype Unit)) k
/-- Local `Fintype` instance on `ptpOutput Y₁ k`. -/
local instance instFintypePtpOutput {Y₁ : Type} [Fintype Y₁] (k : Fin 2) :
    Fintype (ptpOutput Y₁ k) :=
  Fin.cases (inferInstanceAs (Fintype Unit)) (fun _ ↦ inferInstanceAs (Fintype Y₁)) k

/-- Embedding of a point-to-point discrete memoryless channel `W : DiscreteChannel X₀ Y₁` as a
$2$-node `DiscreteMemorylessNetwork` with source `0` and destination $\mathcal{D} = \{1\}$. -/
def pointToPointDMN {X₀ Y₁ : Type} (W : InformationTheory.DiscreteChannel X₀ Y₁) :
    DiscreteMemorylessNetwork 2 (ptpInput X₀) (ptpOutput Y₁) where
  channel x := (W (x 0)).map fun y₁ : Y₁ ↦ Fin.cases () (fun _ ↦ y₁)
  dest := {1}

/-- Source input distribution `pX 0 () : PMF X₀` at node `0` of `pointToPointDMN`. -/
def ptpSourcePMF {X₀ : Type} (pX : ∀ k, Unit → PMF (ptpInput X₀ k)) : PMF X₀ := pX 0 ()
/-- Definitional unfolding of `ptpSourcePMF`. -/
theorem ptpSourcePMF_def {X₀ : Type} (pX : ∀ k, Unit → PMF (ptpInput X₀ k)) :
    ptpSourcePMF pX = pX 0 () := (rfl)

private lemma condMutualInfoRVReal_of_unique_cond
    {Ω A B C : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Unique C]
    {U : Ω → A} {V : Ω → B} {W : Ω → C} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    InformationTheory.condMutualInfoRVReal U V W P =
      (InformationTheory.mutualInfoRV U V P).toReal := by
  have hW_const : W = fun _ ↦ (default : C) := funext fun ω ↦ Unique.eq_default (W ω)
  rw [InformationTheory.condMutualInfoRVReal_def, hW_const,
    InformationTheory.condEntropyRVReal_const_right default hU,
    InformationTheory.condEntropyRVReal_const_right default hV,
    InformationTheory.condEntropyRVReal_const_right default (hU.prodMk hV),
    ← InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hU hV]

private lemma toReal_mutualInfoRV_comp_equiv
    {Ω A B A' B' : Type*} [MeasurableSpace Ω]
    [Finite A] [Finite B] [Finite A'] [Finite B']
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace A'] [MeasurableSingletonClass A']
    [MeasurableSpace B'] [MeasurableSingletonClass B']
    (eA : A ≃ᵐ A') (eB : B ≃ᵐ B')
    {U : Ω → A} {V : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    (InformationTheory.mutualInfoRV (eA ∘ U) (eB ∘ V) P).toReal =
      (InformationTheory.mutualInfoRV U V P).toReal := by
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype A' := Fintype.ofFinite A'; let _ : Fintype B' := Fintype.ofFinite B'
  rw [InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint
      (eA.measurable.comp_aemeasurable hU) (eB.measurable.comp_aemeasurable hV),
    InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hU hV,
    InformationTheory.shannonEntropyRVReal_comp_equiv eA hU,
    InformationTheory.shannonEntropyRVReal_comp_equiv eB hV,
    show (fun ω ↦ ((eA ∘ U) ω, (eB ∘ V) ω)) = (eA.prodCongr eB) ∘ fun ω ↦ (U ω, V ω) from rfl,
    InformationTheory.shannonEntropyRVReal_comp_equiv (eA.prodCongr eB) (hU.prodMk hV)]

/-- Local `Unique` instance on `ptpInput X₀ 1`. -/
local instance instUniquePtpInputOne {X₀ : Type} : Unique (ptpInput X₀ 1) :=
  inferInstanceAs (Unique Unit)

private local instance instSubsingletonPtpOutputZero {Y₁ : Type} :
    Subsingleton (∀ k : ↥({0} : Finset (Fin 2)), ptpOutput Y₁ k.1) :=
  ⟨fun f g ↦ funext fun ⟨k, hk⟩ ↦ by
    have hk0 : k = 0 := Finset.mem_singleton.mp hk
    subst hk0; change (f ⟨0, hk⟩ : Unit) = (g ⟨0, hk⟩ : Unit); rfl⟩

private local instance instUniquePtpInputComplZero {X₀ : Type} :
    Unique ((∀ k : ↥({0}ᶜ : Finset (Fin 2)), ptpInput X₀ k.1) × Unit) where
  default := (fun ⟨k, hk⟩ ↦
    Fin.cases
      (fun h : (0 : Fin 2) ∈ ({0}ᶜ : Finset (Fin 2)) ↦ False.elim (by simp at h))
      (fun _ _ ↦ ()) k hk, ())
  uniq p := Prod.ext (funext fun ⟨k, hk⟩ ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · exact False.elim (by simp at hk)
    · rfl) rfl

private lemma pmf_apply_unique {α : Type*} [Unique α] (p : PMF α) (a : α) : p a = 1 := by
  have h := p.tsum_coe; rwa [tsum_fintype, Fintype.sum_unique, ← Unique.eq_default a] at h

/-- On the $2$-node point-to-point channel `pointToPointDMN W` with deterministic time-sharing
`Q = Unit` and trivial quantization `YHat = fun _ ↦ Unit`, the NNC cut rate `nncCutDestRate` on
cut $\mathcal{S} = \{0\}$ and destination $d = 1$ equals `InformationTheory.channelMutualInfo`
of the source input distribution `ptpSourcePMF pX` across `W`. -/
theorem nncCutDestRate_pointToPointDMN {X₀ Y₁ : Type} [Fintype X₀] [Fintype Y₁]
    (W : InformationTheory.DiscreteChannel X₀ Y₁)
    (pQ : PMF Unit) (pX : ∀ k, Unit → PMF (ptpInput X₀ k))
    (pYHat : ∀ k, ptpOutput Y₁ k → ptpInput X₀ k → Unit → PMF Unit) :
    nncCutDestRate (pointToPointDMN W) pQ pX pYHat {0} 1 =
      InformationTheory.channelMutualInfo (ptpSourcePMF pX) W := by
  let _ : MeasurableSpace X₀ := ⊤
  let _ : MeasurableSpace Y₁ := ⊤
  let _ : ∀ k, MeasurableSpace (ptpInput X₀ k) := fun _ ↦ ⊤
  let _ : ∀ k, MeasurableSpace (ptpOutput Y₁ k) := fun _ ↦ ⊤
  rw [nncCutDestRate_eq_forwardInfo_of_subsingleton,
    condMutualInfoRVReal_of_unique_cond
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  let eA : (∀ k : ↥({0} : Finset (Fin 2)), ptpInput X₀ k.1) ≃ᵐ X₀ :=
    { toFun := fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun x ⟨k, hk⟩ ↦ by have hk0 := Finset.mem_singleton.mp hk; subst hk0; exact x
      left_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        have hk0 := Finset.mem_singleton.mp hk; subst hk0; rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  let eB : ((∀ k : ↥({0}ᶜ : Finset (Fin 2)), Unit) × ptpOutput Y₁ 1) ≃ᵐ Y₁ :=
    { toFun := Prod.snd, invFun := fun y₁ ↦ (fun _ ↦ (), y₁)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ rfl) rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
  let J := nncJointPMF (pointToPointDMN W) pQ pX pYHat
  have hcomp := toReal_mutualInfoRV_comp_equiv eA eB
    (U := fun ω ↦ restrictFinset {0} ω.2.1)
    (V := fun ω ↦ (restrictFinset {0}ᶜ ω.2.2.2, ω.2.2.1 1))
    (P := J.toMeasure)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [← hcomp]
  let proj : (Unit × (∀ k, ptpInput X₀ k) × (∀ k, ptpOutput Y₁ k) × (Fin 2 → Unit)) → X₀ × Y₁ :=
    fun ω ↦ (ω.2.1 0, ω.2.2.1 1)
  have hmap_pmf : J.map proj = InformationTheory.channelJointPMF (ptpSourcePMF pX) W := by
    ext ⟨x₀, y₁⟩
    let mkY : Y₁ → ∀ k, ptpOutput Y₁ k := fun y ↦ Fin.cases () (fun _ ↦ y)
    let ω₀ : Unit × (∀ k, ptpInput X₀ k) × (∀ k, ptpOutput Y₁ k) × (Fin 2 → Unit) :=
      ((), Fin.cases x₀ (fun _ ↦ ()), mkY y₁, fun _ ↦ ())
    rw [PMF.map_apply, tsum_eq_single ω₀]
    · have hπ : (x₀, y₁) = proj ω₀ := rfl
      rw [ite_eq_left hπ]; dsimp only [J, ω₀]; rw [nncJointPMF_apply]
      have hch : (pointToPointDMN W).channel (Fin.cases x₀ (fun _ ↦ ())) (mkY y₁) = W x₀ y₁ := by
        dsimp [pointToPointDMN]; rw [PMF.map_apply, tsum_eq_single y₁]
        · simp [mkY]; rfl
        · intro y' hy'
          have hne : mkY y₁ ≠ mkY y' := fun h ↦ hy' (congrFun h 1).symm
          simp [mkY, hne]
      change pQ () * (∏ k : Fin 2, pX k () (Fin.cases x₀ (fun _ ↦ ()) k)) *
        (pointToPointDMN W).channel (Fin.cases x₀ (fun _ ↦ ())) (mkY y₁) *
        (∏ k : Fin 2, pYHat k (mkY y₁ k) (Fin.cases x₀ (fun _ ↦ ()) k) () ()) = _
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      change pQ () * (ptpSourcePMF pX x₀ * pX 1 () ()) *
        (pointToPointDMN W).channel (Fin.cases x₀ (fun _ ↦ ())) (mkY y₁) *
        (pYHat 0 () x₀ () () * pYHat 1 y₁ () () ()) = _
      rw [pmf_apply_unique pQ (), pmf_apply_unique (pX 1 ()) (),
        pmf_apply_unique (pYHat 0 () x₀ ()) (), pmf_apply_unique (pYHat 1 y₁ () ()) (),
        hch, InformationTheory.channelJointPMF_apply]; simp
    · rintro ⟨⟨⟩, x, y, yHat⟩ hne
      by_cases hxy : (x₀, y₁) = (x 0, y 1)
      · exfalso; apply hne
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hxy
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (funext fun _ ↦ rfl)))
        · ext k; fin_cases k <;> rfl
        · ext k
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · rfl
          · exact Subsingleton.elim j 0 ▸ rfl
      · exact ite_eq_right hxy
  have hmeas : J.toMeasure.map (fun ω ↦ ((eA ∘ fun ω ↦ restrictFinset {0} ω.2.1) ω,
      (eB ∘ fun ω ↦ (restrictFinset {0}ᶜ ω.2.2.2, ω.2.2.1 1)) ω)) =
      (InformationTheory.channelJointPMF (ptpSourcePMF pX) W).toMeasure := by
    change J.toMeasure.map proj = _
    rw [← hmap_pmf, PMF.toMeasure_map _ _ Measurable.of_discrete]
  rw [InformationTheory.mutualInfoRV_def, hmeas,
    ← InformationTheory.toReal_mutualInfo_channelJointPMF (ptpSourcePMF pX) W, div_eq_inv_mul]

/-- **Operational achievability of NNC rates on a $2$-node point-to-point channel**: any
nonnegative source rate `0 ≤ R 0` satisfying `IsNNCAchievableRate` on `pointToPointDMN W` with
`Q = Unit` and `YHat = fun _ ↦ Unit` satisfies `R 0 < infoCapacity W` and is operationally
achievable by deterministic block codes with vanishing maximum block error
(`InformationTheory.IsAchievableMaxRate W (R 0)`). This operational bridge is specialized to the
$2$-node point-to-point channel (`pointToPointDMN W` with `Q = Unit`, `YHat = fun _ ↦ Unit`), not
general $N$-node DMN noisy network coding achievability. -/
theorem isAchievableMaxRate_of_pointToPoint_nnc {X₀ Y₁ : Type}
    [Fintype X₀] [Nonempty X₀] [Fintype Y₁]
    (W : InformationTheory.DiscreteChannel X₀ Y₁) {R : Fin 2 → ℝ} (hR0 : 0 ≤ R 0)
    (hNNC : IsNNCAchievableRate (pointToPointDMN W) Unit (fun _ ↦ Unit) R) :
    R 0 < InformationTheory.infoCapacity W ∧
      InformationTheory.IsAchievableMaxRate W (R 0) := by
  obtain ⟨pQ, pX, pYHat, hcuts⟩ := hNNC
  have hd : (1 : Fin 2) ∈ ({0} : Finset (Fin 2))ᶜ ∩ (pointToPointDMN W).dest := by
    dsimp [pointToPointDMN]; decide
  have hlt := hcuts {0} (Finset.singleton_nonempty 0) 1 hd
  rw [cutRateSum_def, Finset.sum_singleton, nncCutDestRate_pointToPointDMN] at hlt
  have hcap : R 0 < InformationTheory.infoCapacity W :=
    hlt.trans_le (InformationTheory.channelMutualInfo_le_infoCapacity (ptpSourcePMF pX) W)
  exact ⟨hcap, InformationTheory.isAchievableMaxRate_of_lt_infoCapacity hR0 hcap⟩

/-- Point-to-point sufficiency for `IsNNCAchievableRate`: any rate vector `R : Fin 2 → ℝ` with
`R 0 < InformationTheory.channelMutualInfo pX₀ W` satisfies `IsNNCAchievableRate` on
`pointToPointDMN W` with `Q = Unit` and `YHat = fun _ ↦ Unit`. -/
theorem isNNCAchievableRate_pointToPointDMN_of_lt_channelMutualInfo {X₀ Y₁ : Type}
    [Fintype X₀] [Fintype Y₁]
    (W : InformationTheory.DiscreteChannel X₀ Y₁) (pX₀ : PMF X₀) {R : Fin 2 → ℝ}
    (hR : R 0 < InformationTheory.channelMutualInfo pX₀ W) :
    IsNNCAchievableRate (pointToPointDMN W) Unit (fun _ ↦ Unit) R := by
  refine ⟨PMF.pure (), Fin.cases (fun _ ↦ pX₀) (fun _ _ ↦ PMF.pure ()),
    fun _ _ _ _ ↦ PMF.pure (), fun S hS d hd ↦ ?_⟩
  have hd1 : d = 1 := Finset.mem_singleton.mp (Finset.mem_inter.mp hd).2
  have h1notS : (1 : Fin 2) ∉ S := by
    have hmem := (Finset.mem_inter.mp hd).1
    rw [hd1, Finset.mem_compl] at hmem
    exact hmem
  have hS0 : S = {0} := by
    ext k
    fin_cases k
    · have h0 : (0 : Fin 2) ∈ S := by
        obtain ⟨j, hj⟩ := hS
        fin_cases j
        · exact hj
        · exact (h1notS hj).elim
      simp [h0]
    · simp [h1notS]
  subst hd1; subst hS0
  rw [cutRateSum_def, Finset.sum_singleton, nncCutDestRate_pointToPointDMN]
  exact hR

/-- Non-vacuity witness for `IsNNCAchievableRate` and `isAchievableMaxRate_of_pointToPoint_nnc`:
on the $2$-node noiseless binary channel `W = PMF.pure : DiscreteChannel Bool Bool`, the rate
vector `R = ![1 / 2, 0]` has strictly positive source rate `0 < R 0`, satisfies
`IsNNCAchievableRate (pointToPointDMN W) Unit (fun _ ↦ Unit) R`, lies strictly below
`infoCapacity W`, and is operationally achievable (`IsAchievableMaxRate W (R 0)`). -/
theorem exists_pointToPoint_nnc_witness :
    ∃ (W : InformationTheory.DiscreteChannel Bool Bool) (R : Fin 2 → ℝ),
      0 < R 0 ∧
        IsNNCAchievableRate (pointToPointDMN W) Unit (fun _ ↦ Unit) R ∧
        R 0 < InformationTheory.infoCapacity W ∧
        InformationTheory.IsAchievableMaxRate W (R 0) := by
  let W : InformationTheory.DiscreteChannel Bool Bool := fun b ↦ PMF.pure b
  let R : Fin 2 → ℝ := ![1 / 2, 0]
  have hmi : InformationTheory.channelMutualInfo (PMF.uniformFintype Bool) W = 1 := by
    rw [InformationTheory.channelMutualInfo_def, InformationTheory.channelOutputPMF_def]
    have hbind : (PMF.uniformFintype Bool).bind W = PMF.uniformFintype Bool := PMF.bind_pure _
    rw [hbind, (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
      (PMF.uniformFintype Bool)).mpr rfl]
    simp only [W, InformationTheory.pmfShannonEntropyReal_pure, mul_zero, Finset.sum_const_zero,
      sub_zero, Fintype.card_bool, Nat.cast_ofNat]
    exact div_self (Real.log_pos (by norm_num)).ne'
  have hNNC : IsNNCAchievableRate (pointToPointDMN W) Unit (fun _ ↦ Unit) R :=
    isNNCAchievableRate_pointToPointDMN_of_lt_channelMutualInfo W (PMF.uniformFintype Bool)
      (by rw [hmi]; norm_num [R])
  have hop := isAchievableMaxRate_of_pointToPoint_nnc W (by norm_num [R]) hNNC
  exact ⟨W, R, by norm_num [R], hNNC, hop.1, hop.2⟩

end PointToPointSpecialization

/-! #### Closed-form 4-node Gaussian NNC matrices and rate functions (Equations (8)–(12)) -/

namespace FourNodeRelayChain
variable (net : FourNodeRelayChain)

/-- The $3 \times 3$ effective noise-plus-quantization covariance matrix $K_\beta$ of
$(Z_1 + \hat{Z}_1, Z_2 + \hat{Z}_2, Z_3)$. -/
def matrixKbeta (q₁ q₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + q₁, net.ρ₁₂, net.ρ₁₃], ![net.ρ₁₂, 1 + q₂, net.ρ₂₃], ![net.ρ₁₃, net.ρ₂₃, 1]]
/-- Definitional unfolding of `matrixKbeta`. -/
theorem matrixKbeta_def (q₁ q₂ : ℝ) :
    net.matrixKbeta q₁ q₂ =
      Matrix.of
        ![![1 + q₁, net.ρ₁₂, net.ρ₁₃], ![net.ρ₁₂, 1 + q₂, net.ρ₂₃], ![net.ρ₁₃, net.ρ₂₃, 1]] :=
  (rfl)
/-- Decomposition $K_\beta = K_Z + \mathrm{diag}(q_1, q_2, 0)$. -/
theorem matrixKbeta_eq_add_diagonal (q₁ q₂ : ℝ) :
    net.matrixKbeta q₁ q₂ = net.noiseCorrMatrix + Matrix.diagonal ![q₁, q₂, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrixKbeta_def, noiseCorrMatrix_def]
/-- `net.matrixKbeta q₁ q₂` is symmetric. -/
theorem isSymm_matrixKbeta (q₁ q₂ : ℝ) : (net.matrixKbeta q₁ q₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
/-- `net.matrixKbeta q₁ q₂` is Hermitian. -/
theorem isHermitian_matrixKbeta (q₁ q₂ : ℝ) : (net.matrixKbeta q₁ q₂).IsHermitian :=
  net.isSymm_matrixKbeta q₁ q₂
/-- Expansion of $\det K_\beta$ in terms of $\det K_Z$ and quantization variances $(q_1, q_2)$:
$\det K_\beta = \det K_Z + q_1 (1 - \rho_{23}^2) + q_2 (1 - \rho_{13}^2) + q_1 q_2$. -/
theorem det_matrixKbeta (q₁ q₂ : ℝ) :
    (net.matrixKbeta q₁ q₂).det =
      net.noiseCorrMatrix.det + q₁ * (1 - net.ρ₂₃ ^ 2) + q₂ * (1 - net.ρ₁₃ ^ 2) + q₁ * q₂ := by
  rw [Matrix.det_fin_three, matrixKbeta_def, net.det_noiseCorrMatrix]; simp; ring
/-- Schur-complement identity equating $\det K_\beta$ with the determinant of the $2 \times 2$
conditional covariance matrix of $(Z_1 + \hat{Z}_1, Z_2 + \hat{Z}_2)$ given $Z_3$. -/
theorem det_matrixKbeta_eq_det_condCov (q₁ q₂ : ℝ) :
    (net.matrixKbeta q₁ q₂).det =
      (1 - net.ρ₁₃ ^ 2 + q₁) * (1 - net.ρ₂₃ ^ 2 + q₂) - (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2 := by
  rw [net.det_matrixKbeta q₁ q₂, net.det_noiseCorrMatrix]; ring
/-- When $K_Z \succ 0$ and $q_1, q_2 \ge 0$, $K_\beta$ is positive definite. -/
theorem posDef_matrixKbeta {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    (net.matrixKbeta q₁ q₂).PosDef := by
  rw [net.matrixKbeta_eq_add_diagonal]
  refine hK.add_posSemidef (Matrix.PosSemidef.diagonal fun i ↦ ?_)
  fin_cases i <;> simp [hq₁, hq₂]
/-- When $K_Z \succeq 0$ and $q_1, q_2 > 0$, $K_\beta$ is positive definite. -/
theorem posDef_matrixKbeta_of_posSemidef {net : FourNodeRelayChain}
    (hK : net.noiseCorrMatrix.PosSemidef) {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    (net.matrixKbeta q₁ q₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (net.isHermitian_matrixKbeta q₁ q₂) fun x hx ↦ ?_
  have hsplit : star x ⬝ᵥ (net.matrixKbeta q₁ q₂ *ᵥ x) =
      star x ⬝ᵥ (net.noiseCorrMatrix *ᵥ x) + (q₁ * x 0 ^ 2 + q₂ * x 1 ^ 2) := by
    rw [net.matrixKbeta_eq_add_diagonal, Matrix.add_mulVec, dotProduct_add]
    congr 1; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  rw [hsplit]
  have hK_nn : 0 ≤ star x ⬝ᵥ (net.noiseCorrMatrix *ᵥ x) := hK.dotProduct_mulVec_nonneg x
  by_cases hx0 : x 0 = 0
  · by_cases hx1 : x 1 = 0
    · have hx2 : x 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hK_x : star x ⬝ᵥ (net.noiseCorrMatrix *ᵥ x) = x 2 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, noiseCorrMatrix_def, hx0, hx1]; ring
      nlinarith [sq_pos_of_ne_zero hx2]
    · nlinarith [mul_pos hq₂ (sq_pos_of_ne_zero hx1), sq_nonneg (x 0)]
  · nlinarith [mul_pos hq₁ (sq_pos_of_ne_zero hx0), sq_nonneg (x 1)]
/-- When $K_Z \succ 0$ and $q_1, q_2 \ge 0$, $\det K_\beta > 0$. -/
theorem det_matrixKbeta_pos {net : FourNodeRelayChain} (hK : net.noiseCorrMatrix.PosDef)
    {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    0 < (net.matrixKbeta q₁ q₂).det :=
  (net.posDef_matrixKbeta hK hq₁ hq₂).det_pos

/-- Closed-form NNC rate $R(\mathcal{S}_1)$ on cut $\mathcal{S}_1$. -/
def nncRateS1 (q₁ q₂ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + (1 + q₂ - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 / (net.matrixKbeta q₁ q₂).det)
/-- Definitional unfolding of `nncRateS1`. -/
theorem nncRateS1_def (q₁ q₂ : ℝ) :
    net.nncRateS1 q₁ q₂ =
      2⁻¹ * Real.logb 2
        (1 + (1 + q₂ - net.ρ₂₃ ^ 2) * net.h₁ ^ 2 / (net.matrixKbeta q₁ q₂).det) := (rfl)
/-- Literal paper formula for NNC rate $R(\mathcal{S}_2)$ on cut $\mathcal{S}_2$. -/
def nncRateS2Lit (q₁ q₂ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2)) -
    2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₃ ^ 2) / q₁)
/-- Definitional unfolding of `nncRateS2Lit`. -/
theorem nncRateS2Lit_def (q₁ q₂ : ℝ) :
    net.nncRateS2Lit q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2)) -
        2⁻¹ * Real.logb 2 (1 + (1 - net.ρ₁₃ ^ 2) / q₁) := (rfl)
/-- Exact conditional-mutual-information formula for NNC rate $R(\mathcal{S}_2)$ on cut
$\mathcal{S}_2$, retaining the conditioning on $\hat{Y}_2$. -/
def nncRateS2True (q₁ q₂ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2)) -
    2⁻¹ * Real.logb 2 ((net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁))
/-- Definitional unfolding of `nncRateS2True`. -/
theorem nncRateS2True_def (q₁ q₂ : ℝ) :
    net.nncRateS2True q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₂ ^ 2 / (1 + q₂ - net.ρ₂₃ ^ 2)) -
        2⁻¹ * Real.logb 2 ((net.matrixKbeta q₁ q₂).det / ((1 + q₂ - net.ρ₂₃ ^ 2) * q₁)) := (rfl)
/-- Closed-form NNC rate $R(\mathcal{S}_3)$ on cut $\mathcal{S}_3$. -/
def nncRateS3 (q₁ q₂ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) -
    2⁻¹ * Real.logb 2
      (((1 - net.ρ₁₃ ^ 2 + q₁) * (1 - net.ρ₂₃ ^ 2 + q₂) -
        (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2) / (q₁ * q₂))
/-- Definitional unfolding of `nncRateS3`. -/
theorem nncRateS3_def (q₁ q₂ : ℝ) :
    net.nncRateS3 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) -
        2⁻¹ * Real.logb 2
          (((1 - net.ρ₁₃ ^ 2 + q₁) * (1 - net.ρ₂₃ ^ 2 + q₂) -
            (net.ρ₁₂ - net.ρ₁₃ * net.ρ₂₃) ^ 2) / (q₁ * q₂)) := (rfl)
/-- Equivalent form of `nncRateS3` in terms of $\det K_\beta$. -/
theorem nncRateS3_eq_det_matrixKbeta (q₁ q₂ : ℝ) :
    net.nncRateS3 q₁ q₂ =
      2⁻¹ * Real.logb 2 (1 + net.h₃ ^ 2) -
        2⁻¹ * Real.logb 2 ((net.matrixKbeta q₁ q₂).det / (q₁ * q₂)) := by
  rw [nncRateS3_def, net.det_matrixKbeta_eq_det_condCov]
/-- NNC rate $\min\{R(\mathcal{S}_1), R_{\mathrm{lit}}(\mathcal{S}_2), R(\mathcal{S}_3)\}$. -/
def nncRateLit (q₁ q₂ : ℝ) : ℝ :=
  min (min (net.nncRateS1 q₁ q₂) (net.nncRateS2Lit q₁ q₂)) (net.nncRateS3 q₁ q₂)
/-- Definitional unfolding of `nncRateLit`. -/
theorem nncRateLit_def (q₁ q₂ : ℝ) :
    net.nncRateLit q₁ q₂ =
      min (min (net.nncRateS1 q₁ q₂) (net.nncRateS2Lit q₁ q₂)) (net.nncRateS3 q₁ q₂) := (rfl)
/-- Exact NNC rate $\min\{R(\mathcal{S}_1), R_{\mathrm{true}}(\mathcal{S}_2), R(\mathcal{S}_3)\}$.
-/
def nncRateTrue (q₁ q₂ : ℝ) : ℝ :=
  min (min (net.nncRateS1 q₁ q₂) (net.nncRateS2True q₁ q₂)) (net.nncRateS3 q₁ q₂)
/-- Definitional unfolding of `nncRateTrue`. -/
theorem nncRateTrue_def (q₁ q₂ : ℝ) :
    net.nncRateTrue q₁ q₂ =
      min (min (net.nncRateS1 q₁ q₂) (net.nncRateS2True q₁ q₂)) (net.nncRateS3 q₁ q₂) := (rfl)

end FourNodeRelayChain
end Papers.arxiv_1110_5000
end
