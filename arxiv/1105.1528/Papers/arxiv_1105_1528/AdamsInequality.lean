module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Yang, "Adams type inequalities and
   related elliptic partial differential equations in dimension four", arXiv:1105.1528 (v1),
   https://arxiv.org/abs/1105.1528. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.AdamsBessel
public import PaperLib.MeasureTheory.Function.OneilConvolution
public import Papers.arxiv_1105_1528.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.Analysis.Sobolev.Wkp.Zero
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Weighted Sobolev Energy, Lemma 2.1, and Adams Test Functions in Dimension Four

Formalizes the weighted second-order Sobolev energy, `Lemma 2.1`, and the smooth radial
truncated-log test sequence `\widetilde{\phi}_n` in support of Section 2 (`Theorem 1.2`,
`Theorem A`, `Theorem 1.1`) and Section 3 (`Lemma 3.4`) of Yunyan Yang, *Adams type inequalities
and related elliptic partial differential equations in dimension four* (`arXiv:1105.1528v1`).

## Main declarations
- `sobolevWeightedEnergy`, `sobolevWeightedEnergy_eq_norm_sq`, `norm_sq_negLaplacianAddConstCLM`:
  weighted quadratic energy `∫ (|Δu|² + τ |∇u|² + σ u²) dx` on `H²(ℝ⁴)`.
- `lemma_2_1_rpow`, `lemma_2_1_exp`: elementary power-exponential inequalities
  `(t - 1)^p ≤ t^p - 1` (`t ≥ 1, p ≥ 1`) and `(e^{s²} - 1)^p ≤ e^{p s²} - 1` (`Lemma 2.1`).
- `adamsUnnormTestFunc` and properties: smooth radial truncated-log test sequence supported in
  `Metric.closedBall (0 : R4) 2` with `sobolevWeightedEnergy τ σ ≤ 1 + C / log n` and
  convergence `sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n) → 1`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 174–181,
373–377, 495–503, and 741–770: `Lemma 2.1` and `\widetilde{\phi}_n`).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Real
open scoped SchwartzMap Topology

/-! ### Weighted quadratic energy on `H²(ℝ⁴)` -/

/-- Weighted quadratic energy `∫_{ℝ⁴} (|Δu|² + τ |∇u|² + σ u²) dx` on `H²(ℝ⁴)`. -/
def sobolevWeightedEnergy (τ σ : ℝ) (u : H2R4) : ℝ :=
  ∫ x, ((u.laplacianCLM x) ^ 2 + τ * ‖(weakGrad u : R4 → R4) x‖ ^ 2 +
    σ * (u.toL2CLM x) ^ 2)

/-- Defining formula for `sobolevWeightedEnergy`. -/
theorem sobolevWeightedEnergy_def (τ σ : ℝ) (u : H2R4) :
    sobolevWeightedEnergy τ σ u =
      ∫ x, ((u.laplacianCLM x) ^ 2 + τ * ‖(weakGrad u : R4 → R4) x‖ ^ 2 +
        σ * (u.toL2CLM x) ^ 2) := by rfl

private theorem volume_restrict_top_eq :
    (volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [volume_restrict_top_eq] at h

private theorem integrable_of_restrict_top {f : R4 → ℝ}
    (h : Integrable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    Integrable f volume := by rwa [volume_restrict_top_eq] at h

private theorem denseRange_ofTestFunction_H2R4 :
    DenseRange fun φ : 𝓓((⊤ : Opens R4), ℝ) ↦
      (⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : H2R4) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let e := TauCeti.LaplacianH2Space.toWkpCLE (E := R4)
  have hsurj : Function.Surjective fun w : TauCeti.Wkp (volume : Measure R4) ⊤ 2 2 ↦
      (⟨w⟩ : H2R4) := fun w ↦ ⟨w.toWkp, rfl⟩
  have hcont : Continuous fun w : TauCeti.Wkp (volume : Measure R4) ⊤ 2 2 ↦ (⟨w⟩ : H2R4) :=
    e.continuous_invFun.congr fun w ↦ TauCeti.LaplacianH2Space.toWkpCLE_symm_apply w
  have hd : DenseRange
      (TauCeti.Wkp.ofTestFunctionₗ
        (mu := (volume : Measure R4)) (Omega := ⊤) (p := (2 : ℝ≥0∞)) 2) :=
    TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top 2
  exact hsurj.denseRange.comp hd hcont

private theorem norm_weakGrad_sq_eq_neg_inner (u : H2R4) :
    ‖weakGrad u‖ ^ 2 = -⟪u.laplacianCLM, u.toL2CLM⟫_ℝ := by
  let gradL : H2R4 →L[ℝ] Lp R4 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4)) :=
    ((TauCeti.Wkp.iteratedGradientL 0).comp (TauCeti.Wkp.lowerOrderL 1)).comp
      TauCeti.LaplacianH2Space.toWkpCLE.toContinuousLinearMap
  have hgradL : ∀ v : H2R4, gradL v = weakGrad v := fun v ↦ by
    change TauCeti.Wkp.iteratedGradientL 0
      (TauCeti.Wkp.lowerOrderL 1 (TauCeti.LaplacianH2Space.toWkpCLE v)) = _
    rw [TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradient_zero,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.LaplacianH2Space.toWkpCLE_apply, weakGrad_def]
  have hcl : IsClosed {v : H2R4 | ‖weakGrad v‖ ^ 2 = -⟪v.laplacianCLM, v.toL2CLM⟫_ℝ} := by
    have hL : Continuous fun v : H2R4 ↦ ‖weakGrad v‖ ^ 2 := by
      have h1 : (fun v : H2R4 ↦ ‖weakGrad v‖ ^ 2) = fun v ↦ ‖gradL v‖ ^ 2 := by
        ext v; rw [hgradL]
      rw [h1]
      exact (gradL.continuous.norm).pow 2
    have hR : Continuous fun v : H2R4 ↦ -⟪v.laplacianCLM, v.toL2CLM⟫_ℝ :=
      (TauCeti.LaplacianH2Space.laplacianCLM.continuous.inner
        TauCeti.LaplacianH2Space.toL2CLM.continuous).neg
    exact isClosed_eq hL hR
  refine denseRange_ofTestFunction_H2R4.induction_on u hcl fun φ ↦ ?_
  let v : H2R4 := ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩
  let s : 𝓢(R4, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have hs : (s : R4 → ℝ) = φ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hv_val : (v.toL2CLM : R4 → ℝ) =ᵐ[volume] (φ : R4 → ℝ) := by
    refine ae_of_restrict_top ?_
    rw [TauCeti.LaplacianH2Space.toL2CLM_apply]
    change (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
      R4 → ℝ) =ᵐ[_] (φ : R4 → ℝ)
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]; exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
  have hv_lap : (v.laplacianCLM : R4 → ℝ) =ᵐ[volume] Δ (φ : R4 → ℝ) := by
    rw [TauCeti.LaplacianH2Space.laplacianCLM_apply]
    have hv_val' : (TauCeti.Wkp.value 2 v.toWkp : R4 → ℝ) =ᵐ[volume] (φ : R4 → ℝ) := by
      simpa only [TauCeti.LaplacianH2Space.toL2CLM_apply] using hv_val
    exact TauCeti.Wkp.laplacianL2_of_contDiff v.toWkp (φ.contDiff.of_le (by decide)) hv_val'
  have hv_grad : (weakGrad v : R4 → R4) =ᵐ[volume] gradient (φ : R4 → ℝ) := by
    refine ae_of_restrict_top ?_
    rw [weakGrad_def]
    have h1 : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.toWkp) =
        TauCeti.gradientTestFunctionLp 2 φ := by
      have hlo : TauCeti.Wkp.lowerOrder 1 v.toWkp =
          TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ :=
        TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ
      rw [hlo, TauCeti.Wkp.ofTestFunctionₗ_one]; exact TauCeti.W1p.gradient_ofTestFunctionₗ φ
    exact (Lp.ext_iff.1 h1).trans (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)
  have hLHS : ‖weakGrad v‖ ^ 2 = ∫ x, ‖gradient (φ : R4 → ℝ) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae (hv_grad.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, real_inner_self_eq_norm_sq]
  have hRHS : -⟪v.laplacianCLM, v.toL2CLM⟫_ℝ = -∫ x, (φ : R4 → ℝ) x * Δ (φ : R4 → ℝ) x := by
    rw [L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hv_lap, hv_val] with x hl hv
    simp only [RCLike.inner_apply, conj_trivial, hl, hv]
  set b := stdOrthonormalBasis ℝ R4
  have hibp : ∫ x, (φ : R4 → ℝ) x * Δ (φ : R4 → ℝ) x =
      -∑ i, ∫ x, ‖LineDeriv.lineDerivOp (b i) s x‖ ^ 2 := by
    have h := SchwartzMap.integral_inner_laplacian_right_self_eq_neg_sum (μ := volume) b s
    simpa only [hs, SchwartzMap.laplacian_apply, RCLike.inner_apply, conj_trivial,
      mul_comm (Δ (φ : R4 → ℝ) _)] using h
  have hparseval : ∑ i, ∫ x, ‖LineDeriv.lineDerivOp (b i) s x‖ ^ 2 =
      ∫ x, ‖gradient (φ : R4 → ℝ) x‖ ^ 2 := by
    have hint : ∀ i ∈ Finset.univ,
        Integrable (fun x : R4 ↦ ‖LineDeriv.lineDerivOp (b i) s x‖ ^ 2) volume := fun i _ ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((LineDeriv.lineDerivOp (b i) s).memLp 2 volume).integrable_sq
    rw [← integral_finsetSum Finset.univ hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← b.sum_sq_inner_left (∇ (φ : R4 → ℝ) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hld : LineDeriv.lineDerivOp (b i) s x = ⟪∇ (φ : R4 → ℝ) x, b i⟫_ℝ := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hs, inner_gradient_left]
    rw [hld, Real.norm_eq_abs, sq_abs]
  rw [hLHS, hRHS, hibp, neg_neg, hparseval]

/-- Norm-squared decomposition of `sobolevWeightedEnergy τ σ u` on `H²(ℝ⁴)`. -/
theorem sobolevWeightedEnergy_eq_norm_sq (τ σ : ℝ) (u : H2R4) :
    sobolevWeightedEnergy τ σ u =
      ‖u.laplacianCLM‖ ^ 2 + τ * ‖weakGrad u‖ ^ 2 + σ * ‖u.toL2CLM‖ ^ 2 := by
  rw [sobolevWeightedEnergy_def]
  have h1 : Integrable (fun x : R4 ↦ (u.laplacianCLM x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_of_restrict_top (Lp.memLp u.laplacianCLM).integrable_sq
  have h2 : Integrable (fun x : R4 ↦ τ * ‖(weakGrad u : R4 → R4) x‖ ^ 2) volume :=
    (integrable_of_restrict_top (Lp.memLp (weakGrad u)).norm.integrable_sq).const_mul τ
  have h3 : Integrable (fun x : R4 ↦ σ * (u.toL2CLM x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_of_restrict_top (Lp.memLp u.toL2CLM).integrable_sq).const_mul σ
  have h12 : Integrable
      (fun x : R4 ↦ (u.laplacianCLM x) ^ 2 + τ * ‖(weakGrad u : R4 → R4) x‖ ^ 2) volume :=
    h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hn1 : ∫ x : R4, (u.laplacianCLM x) ^ 2 = ‖u.laplacianCLM‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hn2 : ∫ x : R4, ‖(weakGrad u : R4 → R4) x‖ ^ 2 = ‖weakGrad u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq]
  have hn3 : ∫ x : R4, (u.toL2CLM x) ^ 2 = ‖u.toL2CLM‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Opens.coe_top, setIntegral_univ]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hn1, hn2, hn3]

/-- Identity `‖-Δu + c u‖_{L²}² = sobolevWeightedEnergy (2 * c) (c ^ 2) u` on `H²(ℝ⁴)`. -/
theorem norm_sq_negLaplacianAddConstCLM (c : ℝ) (u : H2R4) :
    ‖u.negLaplacianAddConstCLM c‖ ^ 2 = sobolevWeightedEnergy (2 * c) (c ^ 2) u := by
  rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
    @norm_add_sq ℝ, norm_neg, norm_smul, Real.norm_eq_abs,
    inner_neg_left, inner_smul_right, RCLike.re_to_real, sobolevWeightedEnergy_eq_norm_sq,
    norm_weakGrad_sq_eq_neg_inner]
  have habs : (|c| * ‖u.toL2CLM‖) ^ 2 = c ^ 2 * ‖u.toL2CLM‖ ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [habs]
  ring

private theorem integral_sq_negLaplacianAddConstCLM (c : ℝ) (u : H2R4) :
    ∫ x : R4, ((-u.laplacianCLM + c • u.toL2CLM) x) ^ 2 =
      sobolevWeightedEnergy (2 * c) (c ^ 2) u := by
  rw [← norm_sq_negLaplacianAddConstCLM, TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-! ### Elementary power-exponential inequalities (`Lemma 2.1`) -/

/-- **Lemma 2.1 (power form)**: for all `p ≥ 1` and `t ≥ 1`, `(t - 1)^p ≤ t^p - 1`. -/
theorem lemma_2_1_rpow {p t : ℝ} (hp : 1 ≤ p) (ht : 1 ≤ t) :
    (t - 1) ^ p ≤ t ^ p - 1 := by
  let φ : ℝ → ℝ := fun x ↦ x ^ p - (x - 1) ^ p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcont : ContinuousOn φ (Ici 1) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).sub
      ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn
  have hderiv : ∀ x ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt φ (p * x ^ (p - 1) - p * (x - 1) ^ (p - 1)) (interior (Ici 1)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hx1 : 0 < x - 1 := sub_pos.2 hx
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hd2 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ p) (p * (x - 1) ^ (p - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).rpow_const (Or.inl hx1.ne')
    exact (hd1.sub hd2).hasDerivWithinAt
  have hmono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont hderiv fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx1 : 0 ≤ x - 1 := sub_nonneg.2 hx.le
    have hle : (x - 1) ^ (p - 1) ≤ x ^ (p - 1) :=
      Real.rpow_le_rpow hx1 (sub_le_self x zero_le_one) (sub_nonneg.2 hp)
    nlinarith
  have h1t : φ 1 ≤ φ t := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [φ, Real.one_rpow, sub_self, Real.zero_rpow hp0.ne', sub_zero] at h1t
  linarith

/-- **Lemma 2.1 (exponential form)**: for all `p ≥ 1` and `s : ℝ`,
`(e^{s²} - 1)^p ≤ e^{p s²} - 1`. -/
theorem lemma_2_1_exp {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    (Real.exp (s ^ 2) - 1) ^ p ≤ Real.exp (p * s ^ 2) - 1 := by
  have h := lemma_2_1_rpow hp (Real.one_le_exp (sq_nonneg s))
  rwa [← Real.exp_mul, mul_comm (s ^ 2) p] at h

/-! ### Four-dimensional radial integration and differential identities -/

private theorem volume_ball_R4 {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : R4) r) = ENNReal.ofReal (π ^ 2 / 2 * r ^ 4) := by
  rw [EuclideanSpace.volume_ball (Fin 4) 0 r, Fintype.card_fin,
    show (↑(4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_two]
  have hpi4 : √π ^ (4 : ℕ) = π ^ 2 := by
    calc √π ^ (4 : ℕ) = (√π ^ 2) ^ 2 := by ring
      _ = π ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hpi4, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

private theorem volume_real_ball_R4 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : R4) r) = π ^ 2 / 2 * r ^ 4 := by
  rw [Measure.real, volume_ball_R4 hr, ENNReal.toReal_ofReal (by positivity)]

private theorem integral_radial_sq (F : ℝ → ℝ) :
    ∫ x : R4, F (‖x‖ ^ 2) = π ^ 2 * ∫ s in Ioi (0 : ℝ), s * F s := by
  have hsph := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure R4))
    (fun y : ℝ ↦ F (y ^ 2))
  have hdim : Module.finrank ℝ R4 = 4 := finrank_euclideanSpace_fin
  have hvol : volume.real (Metric.ball (0 : R4) 1) = π ^ 2 / 2 := by
    simpa using volume_real_ball_R4 zero_le_one
  have himg : (fun y : ℝ ↦ y ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    refine ⟨?_, fun hs ↦ ⟨Real.sqrt s, Real.sqrt_pos.2 hs, Real.sq_sqrt hs.le⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact sq_pos_of_pos hy
  have hinj : InjOn (fun y : ℝ ↦ y ^ 2) (Ioi (0 : ℝ)) := fun x hx y hy hxy ↦ by
    nlinarith [show 0 < x from hx, show 0 < y from hy]
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * y) (Ioi 0) y := by
    intro y _
    simpa using (hasDerivAt_pow 2 y).hasDerivWithinAt
  have hcov : ∫ s in Ioi (0 : ℝ), s * F s = 2 * ∫ y in Ioi (0 : ℝ), y ^ 3 * F (y ^ 2) := by
    have h1 : ∫ s in (fun y : ℝ ↦ y ^ 2) '' Ioi (0 : ℝ), s * F s =
        2 * ∫ y in Ioi (0 : ℝ), y ^ 3 * F (y ^ 2) := by
      rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (f := fun t : ℝ ↦ t ^ 2) (g := fun s : ℝ ↦ s * F s) measurableSet_Ioi hderiv hinj,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [abs_of_pos (by positivity), smul_eq_mul]
      ring
    rwa [himg] at h1
  rw [hsph, hdim, hvol, hcov]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

private theorem gradient_comp_norm_sq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : R4) :
    gradient (fun y : R4 ↦ g (‖y‖ ^ 2)) x = (2 * deriv g (‖x‖ ^ 2)) • x := by
  have hdg : HasDerivAt g (deriv g (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    (hg.differentiable (by norm_num) _).hasDerivAt
  have hsq : HasFDerivAt (fun y : R4 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    have heq : (fun y : R4 ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := funext fun y ↦
      (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    refine ((hasFDerivAt_id (𝕜 := ℝ) x).inner (𝕜 := ℝ) (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    ext v
    simp [two_nsmul, real_inner_comm]
  have hcomp : HasFDerivAt (fun y : R4 ↦ g (‖y‖ ^ 2))
      (deriv g (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    hdg.comp_hasFDerivAt x hsq
  rw [gradient, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ R4).injective
  ext v
  simp [mul_assoc, mul_left_comm]

private theorem laplacian_comp_norm_sq_R4 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : R4) :
    Δ (fun y : R4 ↦ g (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv g) (‖x‖ ^ 2) + 8 * deriv g (‖x‖ ^ 2) := by
  rw [hg.laplacian_comp_norm_sq x, finrank_euclideanSpace_fin]
  norm_num

/-! ### Smooth radial truncated-log Adams test functions -/

private def radialBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private def smoothStep (y : ℝ) : ℝ := 1 - radialBump y

private theorem smoothStep_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothStep :=
  contDiff_const.sub radialBump.contDiff

private theorem smoothStep_nonneg (y : ℝ) : 0 ≤ smoothStep y :=
  sub_nonneg.2 radialBump.le_one

private theorem smoothStep_le_one (y : ℝ) : smoothStep y ≤ 1 :=
  sub_le_self 1 radialBump.nonneg

private theorem radialBump_eq_zero_of_nmem_ball {y : ℝ} (hy : y ∉ Metric.ball (0 : ℝ) 2) :
    radialBump y = 0 :=
  Function.notMem_support.1 fun h ↦ hy (radialBump.support_eq ▸ h)

private theorem smoothStep_eq_zero {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : smoothStep y = 0 := by
  have hm : y ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hy0]; exact hy1
  simp [smoothStep, radialBump.one_of_mem_closedBall hm]

private theorem smoothStep_eq_one {y : ℝ} (hy2 : 2 ≤ y) : smoothStep y = 1 := by
  have hm : y ∉ Metric.ball (0 : ℝ) 2 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (zero_le_two.trans hy2)]
    exact not_lt.2 hy2
  simp [smoothStep, radialBump_eq_zero_of_nmem_ball hm]

private theorem exists_deriv_smoothStep_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, |deriv smoothStep y| ≤ K := by
  have hcont : Continuous (deriv smoothStep) :=
    (smoothStep_contDiff.of_le (by decide) : ContDiff ℝ (1 + 1) smoothStep).deriv'.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 2).bddAbove_image hcont.norm.continuousOn
  refine ⟨max M 1, le_max_right M 1, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : ℝ) 2
  · exact (hM ⟨y, hy, rfl⟩).trans (le_max_left M 1)
  · have hev : smoothStep =ᶠ[𝓝 y] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hy] with z hz
      have hzb : z ∉ Metric.ball (0 : ℝ) 2 := fun h ↦ hz (ball_subset_closedBall h)
      simp [smoothStep, radialBump_eq_zero_of_nmem_ball hzb]
    rw [hev.deriv_eq, deriv_const]
    simp

private def radialScale (n : ℕ) : ℝ := (Real.sqrt (32 * π ^ 2 * Real.log n))⁻¹

private def radialCut (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private theorem radialCut_pos {n : ℕ} (hn : 2 ≤ n) : 0 < radialCut n := by
  have : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn)
  dsimp only [radialCut]; positivity

private theorem two_mul_radialCut_le_half {n : ℕ} (hn : 2 ≤ n) : 2 * radialCut n ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  dsimp only [radialCut]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]
  linarith

private theorem radialScale_nonneg (n : ℕ) : 0 ≤ radialScale n :=
  inv_nonneg.2 (Real.sqrt_nonneg _)

private theorem radialScale_sq {n : ℕ} (hn : 2 ≤ n) :
    (radialScale n) ^ 2 = (32 * π ^ 2 * Real.log n)⁻¹ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  dsimp only [radialScale]
  rw [inv_pow, Real.sq_sqrt (by positivity)]

private def radialSlope (n : ℕ) (t : ℝ) : ℝ :=
  radialScale n *
    ((1 - smoothStep (t / radialCut n)) * (n : ℝ) ^ 2 +
      smoothStep (t / radialCut n) * (1 - smoothStep t) * t⁻¹)

private theorem radialSlope_contDiff {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (radialSlope n) := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦ (1 - smoothStep (t / radialCut n)) * (n : ℝ) ^ 2 :=
    (contDiff_const.sub (smoothStep_contDiff.comp (contDiff_id.div_const _))).mul contDiff_const
  suffices h2 : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ ↦
      smoothStep (t / radialCut n) * (1 - smoothStep t) * t⁻¹ by
    exact contDiff_const.mul (h1.add h2)
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge |t| (radialCut n / 2) with ht | ht
  · have hmem : t ∈ Metric.ball (0 : ℝ) (radialCut n / 2) := by
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have hev : (fun s : ℝ ↦ smoothStep (s / radialCut n) * (1 - smoothStep s) * s⁻¹) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have hm : s / radialCut n ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos ha, div_le_one ha]
        linarith
      have hstep : smoothStep (s / radialCut n) = 0 := by
        simp [smoothStep, radialBump.one_of_mem_closedBall hm]
      simp [hstep]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at ht; linarith
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s⁻¹) t := contDiffAt_inv ℝ ht0
    exact ((smoothStep_contDiff.comp (contDiff_id.div_const _)).contDiffAt.mul
      (contDiff_const.sub smoothStep_contDiff).contDiffAt).mul hinv

private theorem radialSlope_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ radialSlope n t := by
  dsimp only [radialSlope]
  have h1 : 0 ≤ 1 - smoothStep (t / radialCut n) := sub_nonneg.2 (smoothStep_le_one _)
  have h2 : 0 ≤ smoothStep (t / radialCut n) := smoothStep_nonneg _
  have h3 : 0 ≤ 1 - smoothStep t := sub_nonneg.2 (smoothStep_le_one _)
  have h4 : 0 ≤ t⁻¹ := inv_nonneg.2 ht
  exact mul_nonneg (radialScale_nonneg n) (add_nonneg (by positivity) (by positivity))

private theorem radialSlope_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 ≤ t) :
    radialSlope n t = 0 := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have hcut_le : radialCut n ≤ 1 := by
    have : 2 * radialCut n ≤ 1 / 2 := two_mul_radialCut_le_half hn
    linarith
  have ht_div : 2 ≤ t / radialCut n := by
    rw [le_div_iff₀ ha]; nlinarith
  simp [radialSlope, smoothStep_eq_one ht_div, smoothStep_eq_one ht]

private theorem radialSlope_eq_mid {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht1 : 2 * radialCut n ≤ t) (ht2 : t ≤ 1) :
    radialSlope n t = radialScale n * t⁻¹ := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have ht0 : 0 ≤ t := by linarith
  have ht_div : 2 ≤ t / radialCut n := by
    rw [le_div_iff₀ ha]; linarith
  simp [radialSlope, smoothStep_eq_one ht_div, smoothStep_eq_zero ht0 ht2]

private def radialProfile (n : ℕ) (s : ℝ) : ℝ :=
  if n < 2 then 0 else ∫ t in s..2, radialSlope n t

private theorem radialProfile_hasDerivAt {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (radialProfile n) (-radialSlope n s) s := by
  have heq : radialProfile n = fun u : ℝ ↦ ∫ t in u..2, radialSlope n t := by
    ext u; simp [radialProfile, not_lt.2 hn]
  rw [heq]
  exact intervalIntegral.integral_hasDerivAt_left
    ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
    ((radialSlope_contDiff hn).continuous.stronglyMeasurableAtFilter _ _)
    ((radialSlope_contDiff hn).continuous.continuousAt)

private theorem radialProfile_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radialProfile n) := by
  by_cases hn : n < 2
  · have heq : radialProfile n = 0 := by ext s; simp [radialProfile, hn]
    rw [heq]; exact contDiff_const
  · push Not at hn
    refine contDiff_infty_iff_deriv.2
      ⟨fun s ↦ (radialProfile_hasDerivAt hn s).differentiableAt, ?_⟩
    have hderiv : deriv (radialProfile n) = fun s ↦ -radialSlope n s := funext fun s ↦
      (radialProfile_hasDerivAt hn s).deriv
    rw [hderiv]
    exact (radialSlope_contDiff hn).neg

private theorem radialProfile_eq_zero_of_two_le (n : ℕ) {s : ℝ} (hs : 2 ≤ s) :
    radialProfile n s = 0 := by
  by_cases hn : n < 2
  · simp [radialProfile, hn]
  · push Not at hn
    simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
    rw [intervalIntegral.integral_of_ge hs, setIntegral_congr_fun measurableSet_Ioc
      fun t ht ↦ radialSlope_eq_zero_of_two_le hn ht.1.le,
      integral_zero, neg_zero]

private theorem radialProfile_nonneg (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radialProfile n s := by
  by_cases hn : n < 2
  · simp [radialProfile, hn]
  · push Not at hn
    rcases le_or_gt 2 s with hs2 | hs2
    · rw [radialProfile_eq_zero_of_two_le n hs2]
    · simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
      exact intervalIntegral.integral_nonneg hs2.le fun t ht ↦ radialSlope_nonneg (hs.trans ht.1)

private def adamsTestFunction (n : ℕ) : 𝓓((⊤ : Opens R4), ℝ) where
  toFun := fun x : R4 ↦ radialProfile n (‖x‖ ^ 2)
  contDiff' := (radialProfile_contDiff n).comp (contDiff_norm_sq (𝕜 := ℝ) (E := R4))
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) 2)
      fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hsq : (2 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
    exact hx (radialProfile_eq_zero_of_two_le n hsq)
  tsupport_subset' := Set.subset_univ _

/-- Smooth radial truncated-log test sequence `\widetilde{\phi}_n ∈ H²(ℝ⁴)` supported in
`Metric.closedBall (0 : R4) 2` (`dim4-2.tex`, lines 741–770). -/
def adamsUnnormTestFunc (n : ℕ) : H2R4 :=
  ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (adamsTestFunction n)⟩

private theorem adamsUnnormTestFunc_toL2CLM_ae (n : ℕ) :
    ((adamsUnnormTestFunc n).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ radialProfile n (‖x‖ ^ 2) := by
  refine ae_of_restrict_top ?_
  rw [TauCeti.LaplacianH2Space.toL2CLM_apply]
  change (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2
    (adamsTestFunction n)) : R4 → ℝ) =ᵐ[_] (adamsTestFunction n : R4 → ℝ)
  rw [TauCeti.Wkp.value_ofTestFunctionₗ]
  exact TauCeti.testFunctionLp_apply_ae (E := R4) (mu := volume) 2 (adamsTestFunction n)

private theorem adamsUnnormTestFunc_weakGrad_ae (n : ℕ) :
    (weakGrad (adamsUnnormTestFunc n) : R4 → R4) =ᵐ[volume]
      gradient (fun x : R4 ↦ radialProfile n (‖x‖ ^ 2)) := by
  refine ae_of_restrict_top ?_
  rw [weakGrad_def]
  have h1 : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (adamsUnnormTestFunc n).toWkp) =
      TauCeti.gradientTestFunctionLp 2 (adamsTestFunction n) := by
    have hlo : TauCeti.Wkp.lowerOrder 1 (adamsUnnormTestFunc n).toWkp =
        TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 (adamsTestFunction n) :=
      TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 (adamsTestFunction n)
    rw [hlo, TauCeti.Wkp.ofTestFunctionₗ_one]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ (adamsTestFunction n)
  exact ((Lp.ext_iff.1 h1).trans
    (TauCeti.gradientTestFunctionLp_apply_ae (E := R4) (mu := volume) 2
      (adamsTestFunction n))).trans (Eventually.of_forall fun _ ↦ rfl)

private theorem adamsUnnormTestFunc_laplacian_ae (n : ℕ) :
    ((adamsUnnormTestFunc n).laplacianCLM : R4 → ℝ) =ᵐ[volume]
      Δ (fun x : R4 ↦ radialProfile n (‖x‖ ^ 2)) := by
  rw [TauCeti.LaplacianH2Space.laplacianCLM_apply]
  have hval : (TauCeti.Wkp.value 2 (adamsUnnormTestFunc n).toWkp : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ radialProfile n (‖x‖ ^ 2) := by
    simpa only [TauCeti.LaplacianH2Space.toL2CLM_apply] using adamsUnnormTestFunc_toL2CLM_ae n
  exact TauCeti.Wkp.laplacianL2_of_contDiff (adamsUnnormTestFunc n).toWkp
    (((radialProfile_contDiff n).comp (contDiff_norm_sq ℝ)).of_le (by decide)) hval

/-- Outside `Metric.closedBall (0 : R4) 2`, `adamsUnnormTestFunc n` and its first and second
derivatives vanish almost everywhere. -/
theorem adamsUnnormTestFunc_support_closedBall (n : ℕ) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R4) 2 →
      (adamsUnnormTestFunc n).toL2CLM x = 0 ∧
        (weakGrad (adamsUnnormTestFunc n) : R4 → R4) x = 0 ∧
        (adamsUnnormTestFunc n).laplacianCLM x = 0 := by
  filter_upwards [adamsUnnormTestFunc_toL2CLM_ae n, adamsUnnormTestFunc_weakGrad_ae n,
    adamsUnnormTestFunc_laplacian_ae n] with x hv hg hl hx
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hsq : (2 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  have hd1 : deriv (radialProfile n) (‖x‖ ^ 2) = 0 := by
    have hev : radialProfile n =ᶠ[𝓝 (‖x‖ ^ 2)] 0 := by
      filter_upwards [Ioi_mem_nhds (by nlinarith : (2 : ℝ) < ‖x‖ ^ 2)] with s (hs : 2 < s)
      exact radialProfile_eq_zero_of_two_le n hs.le
    rw [hev.deriv_eq]; simp
  have hd2 : deriv (deriv (radialProfile n)) (‖x‖ ^ 2) = 0 := by
    have hev : deriv (radialProfile n) =ᶠ[𝓝 (‖x‖ ^ 2)] 0 := by
      filter_upwards [Ioi_mem_nhds (by nlinarith : (2 : ℝ) < ‖x‖ ^ 2)] with s (hs : 2 < s)
      have hev' : radialProfile n =ᶠ[𝓝 s] 0 := by
        filter_upwards [Ioi_mem_nhds hs] with t (ht : 2 < t)
        exact radialProfile_eq_zero_of_two_le n ht.le
      rw [hev'.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  refine ⟨hv.trans (radialProfile_eq_zero_of_two_le n hsq), ?_, ?_⟩
  · rw [hg, gradient_comp_norm_sq ((radialProfile_contDiff n).of_le (by decide)) x, hd1]; simp
  · rw [hl, laplacian_comp_norm_sq_R4 ((radialProfile_contDiff n).of_le (by decide)) x,
      hd1, hd2]; ring

/-- `adamsUnnormTestFunc n` is almost everywhere nonnegative on `ℝ⁴`. -/
theorem adamsUnnormTestFunc_nonneg_ae (n : ℕ) :
    ∀ᵐ x ∂volume, 0 ≤ (adamsUnnormTestFunc n).toL2CLM x := by
  filter_upwards [adamsUnnormTestFunc_toL2CLM_ae n] with x hx
  rw [hx]
  exact radialProfile_nonneg n (sq_nonneg _)

/-- On `Metric.closedBall (0 : R4) (1 / n)`, `(adamsUnnormTestFunc n)² ≥ log n / (8π²) - C₀`. -/
theorem adamsUnnormTestFunc_inner_ball_lower :
    ∃ C₀ : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : R4) (1 / (n : ℝ)) →
      Real.log n / (8 * π ^ 2) - C₀ ≤ ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 := by
  refine ⟨Real.log 2 / (8 * π ^ 2), fun n hn ↦ ?_⟩
  filter_upwards [adamsUnnormTestFunc_toL2CLM_ae n] with x hx hmem
  rw [hx]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnorm : ‖x‖ ≤ 1 / (n : ℝ) := by simpa [dist_zero_right] using hmem
  have hs_le : ‖x‖ ^ 2 ≤ radialCut n := by
    have h1 : ‖x‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    simpa [radialCut, inv_pow] using h1
  have ha : 0 < radialCut n := radialCut_pos hn
  have h2a_le : 2 * radialCut n ≤ 1 := by linarith [two_mul_radialCut_le_half hn]
  have hprof : radialScale n * (2 * Real.log n - Real.log 2) ≤ radialProfile n (‖x‖ ^ 2) := by
    simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
    have hsplit1 : ∫ t in (‖x‖ ^ 2)..2, radialSlope n t =
        (∫ t in (‖x‖ ^ 2)..(2 * radialCut n), radialSlope n t) +
          ∫ t in (2 * radialCut n)..2, radialSlope n t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
        ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ t in (2 * radialCut n)..2, radialSlope n t =
        (∫ t in (2 * radialCut n)..1, radialSlope n t) +
          ∫ t in (1 : ℝ)..2, radialSlope n t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
        ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)).symm
    have hnn1 : 0 ≤ ∫ t in (‖x‖ ^ 2)..(2 * radialCut n), radialSlope n t :=
      intervalIntegral.integral_nonneg (by linarith [sq_nonneg ‖x‖]) fun t ht ↦
        radialSlope_nonneg ((sq_nonneg ‖x‖).trans ht.1)
    have hnn2 : 0 ≤ ∫ t in (1 : ℝ)..2, radialSlope n t :=
      intervalIntegral.integral_nonneg one_le_two fun t ht ↦
        radialSlope_nonneg (zero_le_one.trans ht.1)
    have hmid : ∫ t in (2 * radialCut n)..1, radialSlope n t =
        radialScale n * (2 * Real.log n - Real.log 2) := by
      have hcongr : ∫ t in (2 * radialCut n)..1, radialSlope n t =
          ∫ t in (2 * radialCut n)..1, radialScale n * t⁻¹ :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le h2a_le] at ht; exact radialSlope_eq_mid hn ht.1 ht.2
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity) zero_lt_one, Real.log_div one_ne_zero (by positivity),
        Real.log_one, zero_sub]
      congr 1
      dsimp only [radialCut]
      rw [Real.log_mul two_ne_zero (inv_ne_zero (pow_ne_zero 2 hn0.ne')),
        Real.log_inv, Real.log_pow]
      push_cast; ring
    linarith
  have hlog2 : Real.log 2 ≤ 2 * Real.log n := by
    have : Real.log 2 ≤ Real.log (n ^ 2) :=
      Real.log_le_log zero_lt_two (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hsq : (radialScale n * (2 * Real.log n - Real.log 2)) ^ 2 ≤
      (radialProfile n (‖x‖ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (radialScale_nonneg n) (sub_nonneg.2 hlog2)) hprof 2
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hpi : 0 < 8 * π ^ 2 := by positivity
  calc Real.log n / (8 * π ^ 2) - Real.log 2 / (8 * π ^ 2)
      ≤ (4 * (Real.log n) ^ 2 - 4 * Real.log 2 * Real.log n + (Real.log 2) ^ 2) /
          (32 * π ^ 2 * Real.log n) := by
        rw [div_sub_div_same, div_le_div_iff₀ hpi (by positivity)]
        nlinarith [sq_nonneg (Real.log 2)]
    _ = (radialScale n * (2 * Real.log n - Real.log 2)) ^ 2 := by
        rw [mul_pow, radialScale_sq hn, inv_mul_eq_div]
        congr 1; ring
    _ ≤ (radialProfile n (‖x‖ ^ 2)) ^ 2 := hsq

/-- On the unit ball `Metric.closedBall (0 : R4) 1`, `adamsUnnormTestFunc n ≥ c₁ / √(log n)`. -/
theorem adamsUnnormTestFunc_unit_ball_pos :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n → ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : R4) 1 →
      c₁ / Real.sqrt (Real.log n) ≤ (adamsUnnormTestFunc n).toL2CLM x := by
  let g_out : ℝ → ℝ := fun t ↦ (1 - smoothStep t) * t⁻¹
  have hg_cont : ContinuousOn g_out (Icc 1 2) := by
    refine ((contDiff_const.sub smoothStep_contDiff).continuous.continuousOn).mul ?_
    exact continuousOn_inv₀.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hg_nn : ∀ t ∈ Icc (1 : ℝ) 2, 0 ≤ g_out t := fun t ht ↦
    mul_nonneg (sub_nonneg.2 (smoothStep_le_one t)) (inv_nonneg.2 (zero_le_one.trans ht.1))
  have hg_one : 0 < g_out 1 := by
    dsimp only [g_out]
    rw [smoothStep_eq_zero zero_le_one le_rfl]
    norm_num
  have hI_pos : 0 < ∫ t in (1 : ℝ)..2, g_out t :=
    intervalIntegral.integral_pos one_lt_two hg_cont (fun t ht ↦ hg_nn t (Ioc_subset_Icc_self ht))
      ⟨1, ⟨le_rfl, one_le_two⟩, hg_one⟩
  refine ⟨(∫ t in (1 : ℝ)..2, g_out t) / Real.sqrt (32 * π ^ 2), by positivity, fun n hn ↦ ?_⟩
  filter_upwards [adamsUnnormTestFunc_toL2CLM_ae n] with x hx hmem
  rw [hx]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hnorm : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hmem
  have hs_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
  have hsplit : ∫ t in (‖x‖ ^ 2)..2, radialSlope n t =
      (∫ t in (‖x‖ ^ 2)..1, radialSlope n t) + ∫ t in (1 : ℝ)..2, radialSlope n t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
      ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)).symm
  have hnn : 0 ≤ ∫ t in (‖x‖ ^ 2)..1, radialSlope n t :=
    intervalIntegral.integral_nonneg hs_le fun t ht ↦
      radialSlope_nonneg ((sq_nonneg ‖x‖).trans ht.1)
  have hout : ∫ t in (1 : ℝ)..2, radialSlope n t =
      radialScale n * ∫ t in (1 : ℝ)..2, g_out t := by
    have ha : 0 < radialCut n := radialCut_pos hn
    have hcut_le : 2 * radialCut n ≤ 1 := by linarith [two_mul_radialCut_le_half hn]
    have hcongr : ∫ t in (1 : ℝ)..2, radialSlope n t =
        ∫ t in (1 : ℝ)..2, radialScale n * g_out t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le one_le_two] at ht
      have ht_div : 2 ≤ t / radialCut n := by
        rw [le_div_iff₀ ha]; linarith [ht.1]
      simp [radialSlope, g_out, smoothStep_eq_one ht_div]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hscale : radialScale n * (∫ t in (1 : ℝ)..2, g_out t) =
      ((∫ t in (1 : ℝ)..2, g_out t) / Real.sqrt (32 * π ^ 2)) / Real.sqrt (Real.log n) := by
    dsimp only [radialScale]
    rw [Real.sqrt_mul (by positivity), mul_inv]
    ring
  linarith

private theorem integral_interval_le_const {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Icc a b, f x ≤ c) :
    ∫ x in a..b, f x ≤ c * (b - a) :=
  (intervalIntegral.integral_mono_on hab hf intervalIntegrable_const h).trans_eq
    (by simp [smul_eq_mul, mul_comm])

private theorem radialSlope_le_inner {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * radialCut n) :
    radialSlope n t ≤ radialScale n * (n : ℝ) ^ 2 := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have ht1 : t ≤ 1 := by linarith [two_mul_radialCut_le_half hn]
  have hst : smoothStep t = 0 := smoothStep_eq_zero ht0 ht1
  have h1 : 0 ≤ 1 - smoothStep (t / radialCut n) := sub_nonneg.2 (smoothStep_le_one _)
  have h2 : 0 ≤ smoothStep (t / radialCut n) := smoothStep_nonneg _
  dsimp only [radialSlope]
  rw [hst, sub_zero, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (radialScale_nonneg n)
  rcases lt_or_ge t (radialCut n) with hlt | hge
  · have hdiv : t / radialCut n ≤ 1 := (div_le_one ha).2 hlt.le
    rw [smoothStep_eq_zero (div_nonneg ht0 ha.le) hdiv]
    simp
  · have hinv : t⁻¹ ≤ (n : ℝ) ^ 2 := by
      have h1' : (radialCut n)⁻¹ = (n : ℝ) ^ 2 := inv_inv ((n : ℝ) ^ 2)
      rw [← h1']
      exact inv_anti₀ ha hge
    calc (1 - smoothStep (t / radialCut n)) * (n : ℝ) ^ 2 +
          smoothStep (t / radialCut n) * t⁻¹
        ≤ (1 - smoothStep (t / radialCut n)) * (n : ℝ) ^ 2 +
          smoothStep (t / radialCut n) * (n : ℝ) ^ 2 := by gcongr
      _ = (n : ℝ) ^ 2 := by ring

private theorem radialSlope_le_outer {n : ℕ} (hn : 2 ≤ n) {t : ℝ}
    (ht1 : 2 * radialCut n ≤ t) :
    radialSlope n t ≤ radialScale n * t⁻¹ := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have ht0 : 0 < t := by linarith
  have hdiv : 2 ≤ t / radialCut n := (le_div_iff₀ ha).2 ht1
  dsimp only [radialSlope]
  rw [smoothStep_eq_one hdiv, sub_self, zero_mul, zero_add, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (radialScale_nonneg n)
  exact mul_le_of_le_one_left (inv_nonneg.2 ht0.le) (sub_le_self 1 (smoothStep_nonneg t))

private theorem integral_Ioi_eq_intervalIntegral_two {f : ℝ → ℝ} (hf : Continuous f)
    (hzero : EqOn f (fun _ ↦ 0) (Ioi 2)) :
    ∫ s in Ioi (0 : ℝ), f s = ∫ s in (0 : ℝ)..2, f s := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_two,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn_Ioc
      ((integrableOn_congr_fun hzero measurableSet_Ioi).2 integrableOn_zero),
    setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero,
    intervalIntegral.integral_of_le zero_le_two]

private theorem deriv_radialSlope_inner_bound {K : ℝ} (hK : ∀ y : ℝ, |deriv smoothStep y| ≤ K)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * radialCut n) :
    |deriv (radialSlope n) t| ≤ radialScale n * (2 * K + 1) * (n : ℝ) ^ 4 := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hcut_inv : (radialCut n)⁻¹ = (n : ℝ) ^ 2 := inv_inv _
  rcases lt_or_ge t (radialCut n) with hlt | hge
  · have hmem : t ∈ Metric.ball (0 : ℝ) (radialCut n) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht0]; exact hlt
    have hev : radialSlope n =ᶠ[𝓝 t] fun _ : ℝ ↦ radialScale n * (n : ℝ) ^ 2 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      have hm1 : s / radialCut n ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos ha, div_le_one ha]
        exact hs.le
      have hm2 : s ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        linarith [two_mul_radialCut_le_half hn]
      have hs1 : smoothStep (s / radialCut n) = 0 := by
        simp [smoothStep, radialBump.one_of_mem_closedBall hm1]
      have hs2 : smoothStep s = 0 := by
        simp [smoothStep, radialBump.one_of_mem_closedBall hm2]
      simp [radialSlope, hs1, hs2]
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact mul_nonneg (mul_nonneg (radialScale_nonneg n) (by positivity)) (by positivity)
  · have ht_pos : 0 < t := ha.trans_le hge
    have ht_lt1 : t < 1 := by linarith [two_mul_radialCut_le_half hn]
    have hev' : radialSlope n =ᶠ[𝓝 t] fun s : ℝ ↦
        radialScale n * ((1 - smoothStep (s / radialCut n)) * (n : ℝ) ^ 2 +
          smoothStep (s / radialCut n) * s⁻¹) := by
      filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with s ⟨hs0, hs1⟩
      simp [radialSlope, smoothStep_eq_zero hs0.le hs1.le]
    let d_step : ℝ := deriv smoothStep (t / radialCut n) * (radialCut n)⁻¹
    have hd_step : HasDerivAt (fun s : ℝ ↦ smoothStep (s / radialCut n)) d_step t := by
      have h1 : HasDerivAt smoothStep (deriv smoothStep (t / radialCut n)) (t / radialCut n) :=
        ((smoothStep_contDiff.of_le (by decide) : ContDiff ℝ 1 smoothStep).differentiable
          one_ne_zero _).hasDerivAt
      simpa [d_step, div_eq_mul_inv, Function.comp_def] using
        h1.comp t ((hasDerivAt_id t).div_const (radialCut n))
    have hd_all : HasDerivAt
        (fun s : ℝ ↦ radialScale n * ((1 - smoothStep (s / radialCut n)) * (n : ℝ) ^ 2 +
          smoothStep (s / radialCut n) * s⁻¹))
        (radialScale n * ((-d_step) * (n : ℝ) ^ 2 +
          (d_step * t⁻¹ + smoothStep (t / radialCut n) * (-(t ^ 2)⁻¹)))) t :=
      (((hd_step.const_sub 1).mul_const ((n : ℝ) ^ 2)).add
        (hd_step.mul (hasDerivAt_inv ht_pos.ne'))).const_mul (radialScale n)
    rw [hev'.deriv_eq, hd_all.deriv, abs_mul, abs_of_nonneg (radialScale_nonneg n)]
    have hd_abs : |d_step| ≤ K * (n : ℝ) ^ 2 := by
      dsimp only [d_step]
      rw [abs_mul, abs_of_pos (inv_pos.2 ha), hcut_inv]
      exact mul_le_mul_of_nonneg_right (hK _) (sq_nonneg _)
    have htinv : t⁻¹ ≤ (n : ℝ) ^ 2 := by rw [← hcut_inv]; exact inv_anti₀ ha hge
    have htsq : (t ^ 2)⁻¹ ≤ (n : ℝ) ^ 4 := by
      have h1 : (t ^ 2)⁻¹ = (t⁻¹) ^ 2 := (inv_pow t 2).symm
      rw [h1]
      calc (t⁻¹) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 ht_pos.le) htinv 2
        _ = (n : ℝ) ^ 4 := by ring
    have htri : |(-d_step) * (n : ℝ) ^ 2 +
        (d_step * t⁻¹ + smoothStep (t / radialCut n) * (-(t ^ 2)⁻¹))| ≤
        (2 * K + 1) * (n : ℝ) ^ 4 := by
      generalize hd_eq : d_step = d at hd_abs ⊢
      calc |(-d) * (n : ℝ) ^ 2 +
            (d * t⁻¹ + smoothStep (t / radialCut n) * (-(t ^ 2)⁻¹))|
          ≤ |(-d) * (n : ℝ) ^ 2| +
              (|d * t⁻¹| + |smoothStep (t / radialCut n) * (-(t ^ 2)⁻¹)|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ = |d| * (n : ℝ) ^ 2 +
              (|d| * t⁻¹ + smoothStep (t / radialCut n) * (t ^ 2)⁻¹) := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (n : ℝ)),
              abs_mul, abs_of_nonneg (inv_nonneg.2 ht_pos.le),
              abs_mul, abs_of_nonneg (smoothStep_nonneg _), abs_neg,
              abs_of_nonneg (inv_nonneg.2 (sq_nonneg t))]
        _ ≤ (K * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 +
              ((K * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 + 1 * (n : ℝ) ^ 4) := by
            gcongr
            exact smoothStep_le_one _
        _ = (2 * K + 1) * (n : ℝ) ^ 4 := by ring
    calc radialScale n * |(-d_step) * (n : ℝ) ^ 2 +
          (d_step * t⁻¹ + smoothStep (t / radialCut n) * (-(t ^ 2)⁻¹))|
        ≤ radialScale n * ((2 * K + 1) * (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left htri (radialScale_nonneg n)
      _ = radialScale n * (2 * K + 1) * (n : ℝ) ^ 4 := by ring

private theorem deriv_radialSlope_outer_bound {K : ℝ} (hK : ∀ y : ℝ, |deriv smoothStep y| ≤ K)
    {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht1 : 1 ≤ t) :
    |deriv (radialSlope n) t| ≤ radialScale n * (K + 1) := by
  have ha : 0 < radialCut n := radialCut_pos hn
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hhalf : 1 / 2 < t := by linarith
  have hev : radialSlope n =ᶠ[𝓝 t] fun s : ℝ ↦ radialScale n * (1 - smoothStep s) * s⁻¹ := by
    filter_upwards [Ioi_mem_nhds hhalf] with s (hs : 1 / 2 < s)
    have hdiv : 2 ≤ s / radialCut n :=
      (le_div_iff₀ ha).2 (by linarith [two_mul_radialCut_le_half hn])
    simp [radialSlope, smoothStep_eq_one hdiv, mul_assoc]
  have hd_step : HasDerivAt smoothStep (deriv smoothStep t) t :=
    ((smoothStep_contDiff.of_le (by decide) : ContDiff ℝ 1 smoothStep).differentiable
      one_ne_zero _).hasDerivAt
  have hd_all : HasDerivAt (fun s : ℝ ↦ radialScale n * (1 - smoothStep s) * s⁻¹)
      ((radialScale n * (-deriv smoothStep t)) * t⁻¹ +
        (radialScale n * (1 - smoothStep t)) * (-(t ^ 2)⁻¹)) t :=
    ((hd_step.const_sub 1).const_mul (radialScale n)).mul (hasDerivAt_inv ht_pos.ne')
  rw [hev.deriv_eq, hd_all.deriv]
  have htinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  have htsq : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  calc |(radialScale n * (-deriv smoothStep t)) * t⁻¹ +
        (radialScale n * (1 - smoothStep t)) * (-(t ^ 2)⁻¹)|
      ≤ |(radialScale n * (-deriv smoothStep t)) * t⁻¹| +
          |(radialScale n * (1 - smoothStep t)) * (-(t ^ 2)⁻¹)| := abs_add_le _ _
    _ = radialScale n * |deriv smoothStep t| * t⁻¹ +
          radialScale n * (1 - smoothStep t) * (t ^ 2)⁻¹ := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (radialScale_nonneg n),
          abs_of_nonneg (inv_nonneg.2 ht_pos.le), abs_mul, abs_mul,
          abs_of_nonneg (radialScale_nonneg n),
          abs_of_nonneg (sub_nonneg.2 (smoothStep_le_one t)), abs_neg,
          abs_of_nonneg (inv_nonneg.2 (sq_nonneg t))]
    _ ≤ radialScale n * K * 1 + radialScale n * 1 * 1 := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left (hK t) (radialScale_nonneg n)) htinv
            (inv_nonneg.2 ht_pos.le) (mul_nonneg (radialScale_nonneg n) hK0)
        · exact mul_le_mul
            (mul_le_mul_of_nonneg_left (sub_le_self 1 (smoothStep_nonneg t)) (radialScale_nonneg n))
            htsq (inv_nonneg.2 (sq_nonneg t)) (mul_nonneg (radialScale_nonneg n) zero_le_one)
    _ = radialScale n * (K + 1) := by ring

private theorem tendsto_inv_log_nat : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem exists_adamsUnnormTestFunc_energy_bounds :
    ∃ (I0 I1 I2 : ℕ → ℝ) (C₀ C₁ C₂ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (τ σ : ℝ) (n : ℕ), 2 ≤ n →
        sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n) = I2 n + τ * I1 n + σ * I0 n) ∧
      (∀ n : ℕ, 2 ≤ n → 0 ≤ I0 n ∧ I0 n ≤ C₀ * (Real.log n)⁻¹) ∧
      (∀ n : ℕ, 2 ≤ n → 0 ≤ I1 n ∧ I1 n ≤ C₁ * (Real.log n)⁻¹) ∧
      (∀ n : ℕ, 2 ≤ n → 1 - (Real.log 2 / 2) * (Real.log n)⁻¹ ≤ I2 n ∧
        I2 n ≤ 1 + C₂ * (Real.log n)⁻¹) := by
  obtain ⟨K, hK1, hK⟩ := exists_deriv_smoothStep_bound
  let I0 : ℕ → ℝ := fun n ↦ π ^ 2 * ∫ s in (0 : ℝ)..2, s * (radialProfile n s) ^ 2
  let I1 : ℕ → ℝ := fun n ↦ 4 * π ^ 2 * ∫ s in (0 : ℝ)..2, s ^ 2 * (radialSlope n s) ^ 2
  let I2 : ℕ → ℝ := fun n ↦
    16 * π ^ 2 * ∫ s in (0 : ℝ)..2, s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2
  let C_err : ℝ := 2 * (4 * K + 4) ^ 2 + (2 * K + 4) ^ 2 + Real.log 2 / 2
  have hC_err_pos : 0 < C_err := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [C_err]; positivity
  refine ⟨I0, I1, I2, π ^ 2 + 1 / 2, 1, C_err, by positivity, zero_lt_one, hC_err_pos,
    ?_, ?_, ?_, ?_⟩
  · intro τ σ n hn
    have hcont_p : ContDiff ℝ 2 (radialProfile n) := (radialProfile_contDiff n).of_le (by decide)
    have hcont_s : ContDiff ℝ (0 + 1) (radialSlope n) := (radialSlope_contDiff hn).of_le (by decide)
    have hdp : deriv (radialProfile n) = fun s ↦ -radialSlope n s := funext fun s ↦
      (radialProfile_hasDerivAt hn s).deriv
    have hddp : deriv (deriv (radialProfile n)) = fun s ↦ -deriv (radialSlope n) s := by
      rw [hdp]; ext s; exact deriv.neg
    have hrad_val : ∫ x : R4, ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 = I0 n := by
      have h1 : ∫ x : R4, ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 =
          ∫ x : R4, (radialProfile n (‖x‖ ^ 2)) ^ 2 :=
        integral_congr_ae ((adamsUnnormTestFunc_toL2CLM_ae n).mono fun x hx ↦ by dsimp; rw [hx])
      rw [h1, integral_radial_sq (fun s ↦ (radialProfile n s) ^ 2)]
      dsimp only [I0]; congr 1
      exact integral_Ioi_eq_intervalIntegral_two
        (continuous_id.mul ((radialProfile_contDiff n).continuous.pow 2))
        fun s (hs : 2 < s) ↦ by simp [radialProfile_eq_zero_of_two_le n hs.le]
    have hrad_grad : ∫ x : R4, ‖(weakGrad (adamsUnnormTestFunc n) : R4 → R4) x‖ ^ 2 = I1 n := by
      have h1 : ∫ x : R4, ‖(weakGrad (adamsUnnormTestFunc n) : R4 → R4) x‖ ^ 2 =
          ∫ x : R4, 4 * ‖x‖ ^ 2 * (radialSlope n (‖x‖ ^ 2)) ^ 2 := by
        refine integral_congr_ae ((adamsUnnormTestFunc_weakGrad_ae n).mono fun x hx ↦ ?_)
        dsimp only
        rw [hx, gradient_comp_norm_sq hcont_p x, hdp, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        ring
      rw [h1, integral_radial_sq (fun s ↦ 4 * s * (radialSlope n s) ^ 2)]
      dsimp only [I1]
      have hf1 : Continuous fun s : ℝ ↦ s * (4 * s * (radialSlope n s) ^ 2) :=
        continuous_id.mul ((continuous_const.mul continuous_id).mul
          ((radialSlope_contDiff hn).continuous.pow 2))
      have h2 : ∫ s in Ioi (0 : ℝ), s * (4 * s * (radialSlope n s) ^ 2) =
          4 * ∫ s in (0 : ℝ)..2, s ^ 2 * (radialSlope n s) ^ 2 := by
        rw [integral_Ioi_eq_intervalIntegral_two hf1
          (fun s (hs : 2 < s) ↦ by simp [radialSlope_eq_zero_of_two_le hn hs.le]),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h2]; ring
    have hrad_lap : ∫ x : R4, ((adamsUnnormTestFunc n).laplacianCLM x) ^ 2 = I2 n := by
      have h1 : ∫ x : R4, ((adamsUnnormTestFunc n).laplacianCLM x) ^ 2 =
          ∫ x : R4, 16 * (‖x‖ ^ 2 * deriv (radialSlope n) (‖x‖ ^ 2) +
            2 * radialSlope n (‖x‖ ^ 2)) ^ 2 := by
        refine integral_congr_ae ((adamsUnnormTestFunc_laplacian_ae n).mono fun x hx ↦ ?_)
        dsimp only
        rw [hx, laplacian_comp_norm_sq_R4 hcont_p x, hddp, hdp]
        ring
      rw [h1, integral_radial_sq
        (fun s ↦ 16 * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2)]
      dsimp only [I2]
      have hcont_f : Continuous fun s : ℝ ↦
          s * (16 * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2) :=
        continuous_id.mul (continuous_const.mul
          (((continuous_id.mul hcont_s.deriv'.continuous).add
            (continuous_const.mul (radialSlope_contDiff hn).continuous)).pow 2))
      have h2 : ∫ s in Ioi (0 : ℝ),
          s * (16 * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2) =
          16 * ∫ s in (0 : ℝ)..2, s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 := by
        rw [integral_Ioi_eq_intervalIntegral_two hcont_f (fun s (hs : 2 < s) ↦ by
            have hev : radialSlope n =ᶠ[𝓝 s] 0 := by
              filter_upwards [Ioi_mem_nhds hs] with t (ht : 2 < t)
              exact radialSlope_eq_zero_of_two_le hn ht.le
            simp [hev.deriv_eq, radialSlope_eq_zero_of_two_le hn hs.le]),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [h2]; ring
    rw [sobolevWeightedEnergy_eq_norm_sq, ← hrad_val, ← hrad_grad, ← hrad_lap]
    have hn1 : ∫ x : R4, ((adamsUnnormTestFunc n).laplacianCLM x) ^ 2 =
        ‖(adamsUnnormTestFunc n).laplacianCLM‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; ring
    have hn2 : ∫ x : R4, ‖(weakGrad (adamsUnnormTestFunc n) : R4 → R4) x‖ ^ 2 =
        ‖weakGrad (adamsUnnormTestFunc n)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [real_inner_self_eq_norm_sq]
    have hn3 : ∫ x : R4, ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 =
        ‖(adamsUnnormTestFunc n).toL2CLM‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [Opens.coe_top, setIntegral_univ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hn1, hn2, hn3]
  · intro n hn
    let B0 : ℝ := π ^ 2 * (4 * (n : ℝ) ^ (-4 : ℝ) * (radialScale n) ^ 2 *
      (2 + 2 * Real.log n) ^ 2 + 16 * (radialScale n) ^ 2)
    have ha : 0 < radialCut n := radialCut_pos hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have h2a_le : 2 * radialCut n ≤ 2 := by linarith [two_mul_radialCut_le_half hn]
    have hcont : Continuous fun s : ℝ ↦ s * (radialProfile n s) ^ 2 :=
      continuous_id.mul ((radialProfile_contDiff n).continuous.pow 2)
    have hB0_le : B0 ≤ (π ^ 2 + 1 / 2) * (Real.log n)⁻¹ := by
      have hlog_le : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
      have hpi4 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
      have hpow : (n : ℝ) ^ (-4 : ℝ) = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
          Real.rpow_natCast]
      have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr; nlinarith
          _ = (n : ℝ) ^ 4 := by ring
      have ht1 : 4 * (n : ℝ) ^ (-4 : ℝ) * (radialScale n) ^ 2 * (2 + 2 * Real.log n) ^ 2 ≤
          (Real.log n)⁻¹ := by
        rw [radialScale_sq hn, hpow]
        have hnum : (2 + 2 * Real.log n) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
        have hnum2 : 4 * (16 * (n : ℝ) ^ 2) ≤ 32 * π ^ 2 * (n : ℝ) ^ 4 := by
          nlinarith [sq_nonneg (n : ℝ)]
        calc 4 * ((n : ℝ) ^ 4)⁻¹ * (32 * π ^ 2 * Real.log n)⁻¹ * (2 + 2 * Real.log n) ^ 2
            = (4 * (2 + 2 * Real.log n) ^ 2) / (32 * π ^ 2 * (n : ℝ) ^ 4) *
                (Real.log n)⁻¹ := by ring
          _ ≤ (4 * (16 * (n : ℝ) ^ 2)) / (32 * π ^ 2 * (n : ℝ) ^ 4) * (Real.log n)⁻¹ := by
                gcongr
          _ ≤ 1 * (Real.log n)⁻¹ := by
                gcongr; rwa [div_le_one (by positivity)]
          _ = (Real.log n)⁻¹ := one_mul _
      have ht2 : 16 * (radialScale n) ^ 2 = (2 * π ^ 2)⁻¹ * (Real.log n)⁻¹ := by
        rw [radialScale_sq hn]; ring
      dsimp only [B0]
      have hle_sum : 4 * (n : ℝ) ^ (-4 : ℝ) * (radialScale n) ^ 2 * (2 + 2 * Real.log n) ^ 2 +
          16 * (radialScale n) ^ 2 ≤ (1 + (2 * π ^ 2)⁻¹) * (Real.log n)⁻¹ := by
        rw [ht2]; linarith
      calc π ^ 2 * (4 * (n : ℝ) ^ (-4 : ℝ) * (radialScale n) ^ 2 * (2 + 2 * Real.log n) ^ 2 +
            16 * (radialScale n) ^ 2)
          ≤ π ^ 2 * ((1 + (2 * π ^ 2)⁻¹) * (Real.log n)⁻¹) :=
            mul_le_mul_of_nonneg_left hle_sum (sq_nonneg π)
        _ = (π ^ 2 + 1 / 2) * (Real.log n)⁻¹ := by
            have hpi0 : π ≠ 0 := Real.pi_ne_zero
            field_simp
    refine ⟨mul_nonneg (sq_nonneg π) (intervalIntegral.integral_nonneg zero_le_two fun s hs ↦
      mul_nonneg hs.1 (sq_nonneg _)), le_trans ?_ hB0_le⟩
    dsimp only [I0, B0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg π)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * radialCut n))
      (hcont.intervalIntegrable (2 * radialCut n) 2)]
    have h_in_prof : ∀ s ∈ Icc (0 : ℝ) (2 * radialCut n),
        radialProfile n s ≤ radialScale n * (2 + 2 * Real.log n) := by
      intro s ⟨hs0, hs1⟩
      simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
      have h1 : ∫ t in s..2, radialSlope n t ≤ ∫ t in (0 : ℝ)..2, radialSlope n t :=
        intervalIntegral.integral_mono_interval hs0 (hs1.trans h2a_le) le_rfl
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ radialSlope_nonneg ht.1.le)
          ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((radialSlope_contDiff hn).continuous.intervalIntegrable 0 (2 * radialCut n))
        ((radialSlope_contDiff hn).continuous.intervalIntegrable (2 * radialCut n) 2)] at h1
      have hp1 : ∫ t in (0 : ℝ)..(2 * radialCut n), radialSlope n t ≤
          (radialScale n * (n : ℝ) ^ 2) * (2 * radialCut n - 0) :=
        integral_interval_le_const (by positivity)
          ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
          fun t ht ↦ radialSlope_le_inner hn ht.1 ht.2
      have hp1_eq : (radialScale n * (n : ℝ) ^ 2) * (2 * radialCut n - 0) =
          2 * radialScale n := by
        dsimp only [radialCut]; field_simp; ring
      have hp2 : ∫ t in (2 * radialCut n)..2, radialSlope n t ≤
          radialScale n * (2 * Real.log n) := by
        have hinv_cont : ContinuousOn (fun t : ℝ ↦ radialScale n * t⁻¹)
            (Icc (2 * radialCut n) 2) :=
          continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦
            (show 0 < t by linarith [ht.1]).ne')
        have hcongr : ∫ t in (2 * radialCut n)..2, radialSlope n t ≤
            ∫ t in (2 * radialCut n)..2, radialScale n * t⁻¹ :=
          intervalIntegral.integral_mono_on h2a_le
            ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
            (hinv_cont.intervalIntegrable_of_Icc h2a_le)
            fun t ht ↦ radialSlope_le_outer hn ht.1
        rw [intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by positivity) zero_lt_two] at hcongr
        have hlog_eq : Real.log (2 / (2 * radialCut n)) = 2 * Real.log n := by
          have hdiv : 2 / (2 * radialCut n) = (n : ℝ) ^ 2 := by
            dsimp only [radialCut]; field_simp
          rw [hdiv, Real.log_pow]; push_cast; ring
        rw [hlog_eq] at hcongr
        exact hcongr
      linarith
    have h_in : ∫ s in (0 : ℝ)..(2 * radialCut n), s * (radialProfile n s) ^ 2 ≤
        4 * (n : ℝ) ^ (-4 : ℝ) * (radialScale n) ^ 2 * (2 + 2 * Real.log n) ^ 2 := by
      have hbd : ∫ s in (0 : ℝ)..(2 * radialCut n), s * (radialProfile n s) ^ 2 ≤
          ((2 * radialCut n) * (radialScale n * (2 + 2 * Real.log n)) ^ 2) *
            (2 * radialCut n - 0) := by
        refine integral_interval_le_const (by positivity)
          (hcont.intervalIntegrable _ _) fun s ⟨hs0, hs1⟩ ↦ ?_
        have hprof0 : 0 ≤ radialProfile n s := radialProfile_nonneg n hs0
        have hprof_bd := h_in_prof s ⟨hs0, hs1⟩
        exact mul_le_mul hs1 (pow_le_pow_left₀ hprof0 hprof_bd 2) (sq_nonneg _) (by positivity)
      have hpow : (n : ℝ) ^ (-4 : ℝ) = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg n),
          Real.rpow_natCast]
      refine hbd.trans_eq ?_
      rw [hpow]; dsimp only [radialCut]; ring
    have h_out : ∫ s in (2 * radialCut n)..2, s * (radialProfile n s) ^ 2 ≤
        16 * (radialScale n) ^ 2 := by
      have hbd : ∫ s in (2 * radialCut n)..2, s * (radialProfile n s) ^ 2 ≤
          (8 * (radialScale n) ^ 2) * (2 - 2 * radialCut n) := by
        refine integral_interval_le_const h2a_le (hcont.intervalIntegrable _ _) fun s hs ↦ ?_
        have hs_pos : 0 < s := by linarith [hs.1]
        have hprof_le : radialProfile n s ≤ radialScale n * Real.log (2 / s) := by
          simp only [radialProfile, not_lt.2 hn, ↓reduceIte]
          have hinv_cont : ContinuousOn (fun t : ℝ ↦ radialScale n * t⁻¹) (Icc s 2) :=
            continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦
              (hs_pos.trans_le ht.1).ne')
          have hcongr : ∫ t in s..2, radialSlope n t ≤ ∫ t in s..2, radialScale n * t⁻¹ :=
            intervalIntegral.integral_mono_on hs.2
              ((radialSlope_contDiff hn).continuous.intervalIntegrable _ _)
              (hinv_cont.intervalIntegrable_of_Icc hs.2)
              fun t ht ↦ radialSlope_le_outer hn (hs.1.trans ht.1)
          rwa [intervalIntegral.integral_const_mul,
            integral_inv_of_pos hs_pos zero_lt_two] at hcongr
        have hlog_sq : (Real.log (2 / s)) ^ 2 ≤ 8 / s := by
          have hu1 : 1 ≤ 2 / s := (one_le_div hs_pos).2 hs.2
          have hrt : 0 < Real.sqrt (2 / s) := Real.sqrt_pos.2 (by positivity)
          have hlog_rt : Real.log (2 / s) ≤ 2 * Real.sqrt (2 / s) := by
            have h1 : Real.log (2 / s) = 2 * Real.log (Real.sqrt (2 / s)) := by
              calc Real.log (2 / s) = Real.log (Real.sqrt (2 / s) ^ (2 : ℕ)) := by
                    rw [Real.sq_sqrt (by positivity)]
                _ = 2 * Real.log (Real.sqrt (2 / s)) := by rw [Real.log_pow]; norm_num
            have h2 : Real.log (Real.sqrt (2 / s)) ≤ Real.sqrt (2 / s) :=
              (Real.log_le_sub_one_of_pos hrt).trans (by linarith)
            linarith
          have hlog_nn : 0 ≤ Real.log (2 / s) := Real.log_nonneg hu1
          calc (Real.log (2 / s)) ^ 2 ≤ (2 * Real.sqrt (2 / s)) ^ 2 :=
                pow_le_pow_left₀ hlog_nn hlog_rt 2
            _ = 4 * (Real.sqrt (2 / s) ^ 2) := by ring
            _ = 8 / s := by rw [Real.sq_sqrt (by positivity)]; ring
        calc s * (radialProfile n s) ^ 2
            ≤ s * (radialScale n * Real.log (2 / s)) ^ 2 := by
              gcongr; exact radialProfile_nonneg n hs_pos.le
          _ = s * (radialScale n) ^ 2 * (Real.log (2 / s)) ^ 2 := by ring
          _ ≤ s * (radialScale n) ^ 2 * (8 / s) := by gcongr
          _ = 8 * (radialScale n) ^ 2 := by field_simp
      nlinarith [sq_nonneg (radialScale n), ha.le]
    linarith
  · intro n hn
    have ha : 0 < radialCut n := radialCut_pos hn
    have h2a_le : 2 * radialCut n ≤ 2 := by linarith [two_mul_radialCut_le_half hn]
    have hcont : Continuous fun s : ℝ ↦ s ^ 2 * (radialSlope n s) ^ 2 :=
      (continuous_pow 2).mul ((radialSlope_contDiff hn).continuous.pow 2)
    refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_two fun s _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
    dsimp only [I1]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * radialCut n))
      (hcont.intervalIntegrable (2 * radialCut n) 2)]
    have h_in : ∫ s in (0 : ℝ)..(2 * radialCut n), s ^ 2 * (radialSlope n s) ^ 2 ≤
        (4 * (radialScale n) ^ 2) * (2 * radialCut n - 0) := by
      refine integral_interval_le_const (by positivity)
        (hcont.intervalIntegrable _ _) fun s ⟨hs0, hs1⟩ ↦ ?_
      have hsl0 : 0 ≤ radialSlope n s := radialSlope_nonneg hs0
      have hsl_le : radialSlope n s ≤ radialScale n * (n : ℝ) ^ 2 :=
        radialSlope_le_inner hn hs0 hs1
      calc s ^ 2 * (radialSlope n s) ^ 2
          ≤ (2 * radialCut n) ^ 2 * (radialScale n * (n : ℝ) ^ 2) ^ 2 := by gcongr
        _ = 4 * (radialScale n) ^ 2 := by dsimp only [radialCut]; field_simp; ring
    have h_out : ∫ s in (2 * radialCut n)..2, s ^ 2 * (radialSlope n s) ^ 2 ≤
        (4 * (radialScale n) ^ 2) * (2 - 2 * radialCut n) := by
      refine integral_interval_le_const h2a_le
        (hcont.intervalIntegrable _ _) fun s ⟨hs0, hs1⟩ ↦ ?_
      have hs_pos : 0 < s := by linarith
      have hsl0 : 0 ≤ radialSlope n s := radialSlope_nonneg hs_pos.le
      have hsl_le : radialSlope n s ≤ radialScale n * s⁻¹ := radialSlope_le_outer hn hs0
      calc s ^ 2 * (radialSlope n s) ^ 2
          ≤ s ^ 2 * (radialScale n * s⁻¹) ^ 2 := by gcongr
        _ = (radialScale n) ^ 2 := by field_simp
        _ ≤ 4 * (radialScale n) ^ 2 := by linarith [sq_nonneg (radialScale n)]
    have htot : (∫ s in (0 : ℝ)..(2 * radialCut n), s ^ 2 * (radialSlope n s) ^ 2) +
        ∫ s in (2 * radialCut n)..2, s ^ 2 * (radialSlope n s) ^ 2 ≤
        8 * (radialScale n) ^ 2 := by
      nlinarith [sq_nonneg (radialScale n), ha.le]
    calc 4 * π ^ 2 * ((∫ s in (0 : ℝ)..(2 * radialCut n), s ^ 2 * (radialSlope n s) ^ 2) +
          ∫ s in (2 * radialCut n)..2, s ^ 2 * (radialSlope n s) ^ 2)
        ≤ 4 * π ^ 2 * (8 * (radialScale n) ^ 2) := by gcongr
      _ = 1 * (Real.log n)⁻¹ := by rw [radialScale_sq hn]; field_simp; ring
  · intro n hn
    have ha : 0 < radialCut n := radialCut_pos hn
    have h2a_le : 2 * radialCut n ≤ 1 := by linarith [two_mul_radialCut_le_half hn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    have hcont_s : ContDiff ℝ (0 + 1) (radialSlope n) :=
      (radialSlope_contDiff hn).of_le (by decide)
    have hcont : Continuous fun s : ℝ ↦
        s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 :=
      continuous_id.mul (((continuous_id.mul hcont_s.deriv'.continuous).add
        (continuous_const.mul (radialSlope_contDiff hn).continuous)).pow 2)
    dsimp only [I2]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * radialCut n))
      (hcont.intervalIntegrable (2 * radialCut n) 2),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (2 * radialCut n) 1)
        (hcont.intervalIntegrable 1 2)]
    have h_mid : 16 * π ^ 2 * ∫ s in (2 * radialCut n)..1,
        s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 =
        1 - (Real.log 2 / 2) * (Real.log n)⁻¹ := by
      have hcongr : ∫ s in (2 * radialCut n)..1,
          s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 =
          ∫ s in (2 * radialCut n)..1, (radialScale n) ^ 2 * s⁻¹ := by
        rw [intervalIntegral.integral_of_le h2a_le, intervalIntegral.integral_of_le h2a_le]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne] with s hs1 ⟨hs_lo, hs_hi⟩
        have hs_lt1 : s < 1 := lt_of_le_of_ne hs_hi hs1
        have hs_pos : 0 < s := by linarith
        have hev : radialSlope n =ᶠ[𝓝 s] fun t : ℝ ↦ radialScale n * t⁻¹ := by
          filter_upwards [Ioo_mem_nhds hs_lo hs_lt1] with t ⟨ht1, ht2⟩
          have hdiv : 2 ≤ t / radialCut n := (le_div_iff₀ ha).2 ht1.le
          have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ 2 * radialCut n).trans ht1.le
          simp [radialSlope, smoothStep_eq_one hdiv, smoothStep_eq_zero ht0 ht2.le]
        have hd : deriv (radialSlope n) s = radialScale n * (-(s ^ 2)⁻¹) := by
          rw [hev.deriv_eq]
          exact ((hasDerivAt_inv hs_pos.ne').const_mul (radialScale n)).deriv
        have hv : radialSlope n s = radialScale n * s⁻¹ :=
          radialSlope_eq_mid hn hs_lo.le hs_hi
        rw [hd, hv]
        have hsimp : s * (radialScale n * (-(s ^ 2)⁻¹)) + 2 * (radialScale n * s⁻¹) =
            radialScale n * s⁻¹ := by field_simp; ring
        rw [hsimp]; field_simp
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity) zero_lt_one, Real.log_div one_ne_zero (by positivity),
        Real.log_one, zero_sub, radialScale_sq hn]
      dsimp only [radialCut]
      rw [Real.log_mul two_ne_zero (inv_ne_zero (pow_ne_zero 2 hn0.ne')),
        Real.log_inv, Real.log_pow]
      push_cast
      have hpi : 32 * π ^ 2 * Real.log n ≠ 0 := by positivity
      field_simp; ring
    have h_in : 0 ≤ 16 * π ^ 2 * ∫ s in (0 : ℝ)..(2 * radialCut n),
        s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ∧
        16 * π ^ 2 * ∫ s in (0 : ℝ)..(2 * radialCut n),
          s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
          (2 * (4 * K + 4) ^ 2) * (Real.log n)⁻¹ := by
      refine ⟨mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by positivity) fun s hs ↦
          mul_nonneg hs.1 (sq_nonneg _)), ?_⟩
      have hbd : ∫ s in (0 : ℝ)..(2 * radialCut n),
          s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
          ((2 * radialCut n) * ((4 * K + 4) * radialScale n * (n : ℝ) ^ 2) ^ 2) *
            (2 * radialCut n - 0) := by
        refine integral_interval_le_const (by positivity)
          (hcont.intervalIntegrable _ _) fun s ⟨hs0, hs1⟩ ↦ ?_
        have hd_abs := deriv_radialSlope_inner_bound hK hn hs0 hs1
        have hv_abs : |radialSlope n s| ≤ radialScale n * (n : ℝ) ^ 2 := by
          rw [abs_of_nonneg (radialSlope_nonneg hs0)]
          exact radialSlope_le_inner hn hs0 hs1
        have h_lin : |s * deriv (radialSlope n) s + 2 * radialSlope n s| ≤
            (4 * K + 4) * radialScale n * (n : ℝ) ^ 2 := by
          calc |s * deriv (radialSlope n) s + 2 * radialSlope n s|
              ≤ |s * deriv (radialSlope n) s| + |2 * radialSlope n s| := abs_add_le _ _
            _ = s * |deriv (radialSlope n) s| + 2 * |radialSlope n s| := by
                  rw [abs_mul, abs_of_nonneg hs0, abs_mul,
                    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
            _ ≤ (2 * radialCut n) * (radialScale n * (2 * K + 1) * (n : ℝ) ^ 4) +
                  2 * (radialScale n * (n : ℝ) ^ 2) := by gcongr
            _ = (4 * K + 4) * radialScale n * (n : ℝ) ^ 2 := by
                  dsimp only [radialCut]; field_simp; ring
        have h_sq : (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
            ((4 * K + 4) * radialScale n * (n : ℝ) ^ 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h_lin 2
        exact mul_le_mul hs1 h_sq (sq_nonneg _) (by positivity)
      calc 16 * π ^ 2 * ∫ s in (0 : ℝ)..(2 * radialCut n),
            s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2
          ≤ 16 * π ^ 2 * (((2 * radialCut n) *
              ((4 * K + 4) * radialScale n * (n : ℝ) ^ 2) ^ 2) * (2 * radialCut n - 0)) := by
            gcongr
        _ = 16 * π ^ 2 * ((2 * radialCut n) *
              ((4 * K + 4) ^ 2 * (radialScale n) ^ 2 * (n : ℝ) ^ 4) *
                (2 * radialCut n - 0)) := by ring
        _ = (2 * (4 * K + 4) ^ 2) * (Real.log n)⁻¹ := by
            rw [radialScale_sq hn]; dsimp only [radialCut]; field_simp; ring
    have h_out : 0 ≤ 16 * π ^ 2 * ∫ s in (1 : ℝ)..2,
        s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ∧
        16 * π ^ 2 * ∫ s in (1 : ℝ)..2,
          s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
          (2 * K + 4) ^ 2 * (Real.log n)⁻¹ := by
      refine ⟨mul_nonneg (by positivity) (intervalIntegral.integral_nonneg one_le_two fun s hs ↦
        mul_nonneg (zero_le_one.trans hs.1) (sq_nonneg _)), ?_⟩
      have hbd : ∫ s in (1 : ℝ)..2,
          s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
          (2 * ((2 * K + 4) * radialScale n) ^ 2) * (2 - 1) := by
        refine integral_interval_le_const one_le_two
          (hcont.intervalIntegrable _ _) fun s ⟨hs0, hs1⟩ ↦ ?_
        have hs_pos : 0 < s := zero_lt_one.trans_le hs0
        have hd_abs := deriv_radialSlope_outer_bound hK hn hs0
        have hv_abs : |radialSlope n s| ≤ radialScale n := by
          rw [abs_of_nonneg (radialSlope_nonneg hs_pos.le)]
          have hle : radialSlope n s ≤ radialScale n * s⁻¹ :=
            radialSlope_le_outer hn (h2a_le.trans hs0)
          have hinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs0
          calc radialSlope n s ≤ radialScale n * s⁻¹ := hle
            _ ≤ radialScale n * 1 := mul_le_mul_of_nonneg_left hinv (radialScale_nonneg n)
            _ = radialScale n := mul_one _
        have h_lin : |s * deriv (radialSlope n) s + 2 * radialSlope n s| ≤
            (2 * K + 4) * radialScale n := by
          calc |s * deriv (radialSlope n) s + 2 * radialSlope n s|
              ≤ |s * deriv (radialSlope n) s| + |2 * radialSlope n s| := abs_add_le _ _
            _ = s * |deriv (radialSlope n) s| + 2 * |radialSlope n s| := by
                  rw [abs_mul, abs_of_nonneg hs_pos.le, abs_mul,
                    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
            _ ≤ 2 * (radialScale n * (K + 1)) + 2 * radialScale n := by gcongr
            _ = (2 * K + 4) * radialScale n := by ring
        have h_sq : (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2 ≤
            ((2 * K + 4) * radialScale n) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h_lin 2
        exact mul_le_mul hs1 h_sq (sq_nonneg _) (by positivity)
      calc 16 * π ^ 2 * ∫ s in (1 : ℝ)..2,
            s * (s * deriv (radialSlope n) s + 2 * radialSlope n s) ^ 2
          ≤ 16 * π ^ 2 * ((2 * ((2 * K + 4) * radialScale n) ^ 2) * (2 - 1)) := by gcongr
        _ = 16 * π ^ 2 * (2 * ((2 * K + 4) ^ 2 * (radialScale n) ^ 2) * (2 - 1)) := by ring
        _ = (2 * K + 4) ^ 2 * (Real.log n)⁻¹ := by
            rw [radialScale_sq hn]; field_simp; ring
    dsimp only [C_err]
    refine ⟨by linarith [h_in.1, h_out.1, h_mid], ?_⟩
    have hlog_inv : 0 ≤ (Real.log n)⁻¹ := inv_nonneg.2 hlog.le
    have hlog2_nn : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg one_le_two) zero_le_two
    linarith [h_in.2, h_out.2, h_mid, mul_nonneg hlog2_nn hlog_inv]

/-- Explicit `1 + O(1 / log n)` upper bound on the weighted quadratic energy of
`adamsUnnormTestFunc n` for all `n ≥ 2` (`dim4-2.tex`, line 763). -/
theorem adamsUnnormTestFunc_sobolevWeightedEnergy_le_one_add (τ σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n) ≤ 1 + C / Real.log n := by
  obtain ⟨I0, I1, I2, C₀, C₁, C₂, hC₀, hC₁, hC₂, hsplit, hI0, hI1, hI2⟩ :=
    exists_adamsUnnormTestFunc_energy_bounds
  refine ⟨C₂ + max τ 0 * C₁ + max σ 0 * C₀, by positivity, fun n hn ↦ ?_⟩
  rw [hsplit τ σ n hn, div_eq_mul_inv]
  have ht1 : τ * I1 n ≤ max τ 0 * (C₁ * (Real.log n)⁻¹) :=
    calc τ * I1 n ≤ max τ 0 * I1 n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hI1 n hn).1
      _ ≤ max τ 0 * (C₁ * (Real.log n)⁻¹) :=
          mul_le_mul_of_nonneg_left (hI1 n hn).2 (le_max_right _ _)
  have ht0 : σ * I0 n ≤ max σ 0 * (C₀ * (Real.log n)⁻¹) :=
    calc σ * I0 n ≤ max σ 0 * I0 n :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hI0 n hn).1
      _ ≤ max σ 0 * (C₀ * (Real.log n)⁻¹) :=
          mul_le_mul_of_nonneg_left (hI0 n hn).2 (le_max_right _ _)
  linarith [(hI2 n hn).2]

/-- As `n → ∞`, the weighted quadratic energy of `adamsUnnormTestFunc n` converges to `1`
(`dim4-2.tex`, line 763). -/
theorem adamsUnnormTestFunc_tendsto_sobolevWeightedEnergy (τ σ : ℝ) :
    Tendsto (fun n : ℕ ↦ sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n)) atTop (𝓝 1) := by
  obtain ⟨I0, I1, I2, C₀, C₁, C₂, _, _, _, hsplit, hI0, hI1, hI2⟩ :=
    exists_adamsUnnormTestFunc_energy_bounds
  have hI0_lim : Tendsto I0 atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_log_nat.const_mul C₀)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI0 n hn).1)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI0 n hn).2)
  have hI1_lim : Tendsto I1 atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_log_nat.const_mul C₁)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI1 n hn).1)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI1 n hn).2)
  have hI2_lim : Tendsto I2 atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (tendsto_inv_log_nat.const_mul (Real.log 2 / 2)))
      (by simpa using tendsto_const_nhds.add (tendsto_inv_log_nat.const_mul C₂))
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI2 n hn).1)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ (hI2 n hn).2)
  rw [tendsto_congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ hsplit τ σ n hn)]
  simpa using (hI2_lim.add (hI1_lim.const_mul τ)).add (hI0_lim.const_mul σ)

end Papers.arxiv_1105_1528

end
