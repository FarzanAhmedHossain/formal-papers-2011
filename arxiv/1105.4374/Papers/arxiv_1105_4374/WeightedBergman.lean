/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v1,
https://arxiv.org/abs/1105.4374v1. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman
public import Papers.arxiv_1105_4374.HardyGeometry

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Normalized Weighted Bergman Spaces on the Polydisc and $H^p \subseteq A^p_{\mathbf{q}}$

Formalizes normalized weighted Bergman probability measures, spaces
`PolydiscWeightedBergman p q` (`p > 0`, `q > -1`), exact monomial Gamma norms,
and the contractive inclusion `PolydiscHardy p n → PolydiscWeightedBergman p q`
from Marković's `arXiv:1105.4374v1`.

## Main declarations

* `normWeightedDiskMeasure`,
  `polydiscBergmanMeasure`,
  `integral_polydiscBergmanMeasure_const_weight`.
* `PolydiscWeightedBergman`,
  `PolydiscWeightedBergman.norm_monomial_rpow`,
  `toWeightedBergman`,
  `toWeightedBergmanCLM`,
  `norm_toWeightedBergmanCLM`.

## Source correspondence

* `main.tex` (Section 1.1, `Notations`).

## Formalization notes

* None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 5: Normalized Weighted Bergman Spaces $A^p_{\mathbf{q}}(\mathbf{U}^n)$ -/

section WeightedBergmanPolydisc

/-- The normalized weighted Bergman probability measure
$d\mu_q(z) = \frac{q + 1}{\pi} (1 - |z|^2)^q \, dx\,dy$ on `ℂ` (for `q > -1`). -/
def normWeightedDiskMeasure (q : ℝ) : Measure ℂ :=
  ENNReal.ofReal (q + 1) • Complex.weightedDiskAreaMeasure q

theorem normWeightedDiskMeasure_def (q : ℝ) :
    normWeightedDiskMeasure q = ENNReal.ofReal (q + 1) • Complex.weightedDiskAreaMeasure q := rfl

@[simp]
theorem normWeightedDiskMeasure_zero : normWeightedDiskMeasure 0 = Complex.diskAreaMeasure := by
  rw [normWeightedDiskMeasure_def, zero_add, ENNReal.ofReal_one, one_smul,
    Complex.weightedDiskAreaMeasure_def]
  simp [Complex.diskAreaMeasure_def]

theorem normWeightedDiskMeasure_univ {q : ℝ} (hq : -1 < q) :
    normWeightedDiskMeasure q Set.univ = 1 := by
  have : Fact (-1 < q) := ⟨hq⟩
  rw [normWeightedDiskMeasure_def, smul_apply, smul_eq_mul, Complex.weightedDiskAreaMeasure_univ,
    ← ENNReal.ofReal_mul (by linarith), one_div, mul_inv_cancel₀ (by linarith), ENNReal.ofReal_one]

instance instIsProbabilityMeasureNormWeightedDiskMeasure (q : ℝ) [Fact (-1 < q)] :
    IsProbabilityMeasure (normWeightedDiskMeasure q) :=
  ⟨normWeightedDiskMeasure_univ Fact.out⟩

theorem ae_mem_ball_normWeightedDiskMeasure (q : ℝ) :
    ∀ᵐ z ∂normWeightedDiskMeasure q, z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [ae_iff, normWeightedDiskMeasure_def, smul_apply, smul_eq_mul]
  have h0 : Complex.weightedDiskAreaMeasure q {z : ℂ | ¬ z ∈ Metric.ball (0 : ℂ) 1} = 0 :=
    ae_iff.mp (Complex.ae_mem_ball_weightedDiskAreaMeasure q)
  rw [h0, mul_zero]

theorem integral_normWeightedDiskMeasure_eq_setIntegral_ball {q : ℝ} (hq : -1 < q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ z, g z ∂normWeightedDiskMeasure q =
      ((q + 1) / Real.pi) • ∫ z in Metric.ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) ^ q) • g z := by
  rw [normWeightedDiskMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), Complex.integral_weightedDiskAreaMeasure_eq,
    Complex.integral_diskAreaMeasure_eq, smul_smul, ← div_eq_mul_inv]

theorem integral_normWeightedDiskMeasure_eq_polar_circleAverage {q : ℝ} (hq : -1 < q)
    {g : ℂ → ℝ} (hg : Integrable g (normWeightedDiskMeasure q)) :
    ∫ z, g z ∂normWeightedDiskMeasure q =
      ∫ r in Set.Ioo (0 : ℝ) 1,
        (2 * (q + 1) * r * (1 - r ^ 2) ^ q) *
          ∫ θ : AddCircle (1 : ℝ), g ((r : ℂ) * PolydiscHardyCore.circleChar θ)
            ∂PolydiscHardyCore.unitCircleMeasure := by
  have : Fact (-1 < q) := ⟨hq⟩
  have hg' : Integrable g (Complex.weightedDiskAreaMeasure q) := by
    rw [normWeightedDiskMeasure_def] at hg
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top).mp hg
  rw [normWeightedDiskMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by linarith),
    Complex.integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hg',
    smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  have hca := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r
  simp only [add_zero] at hca
  rw [← hca, ← PolydiscHardyCore.unitCircleMeasure_def]
  have hcc : ∀ θ : AddCircle (1 : ℝ),
      (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := fun θ ↦ by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  simp_rw [hcc]; ring

/-- The normalized product weighted Bergman probability measure $d\mu_{\mathbf{q}}(z) =
\prod_{k=1}^n d\mu_{q_k}(z_k)$ on `Fin n → ℂ`. -/
def polydiscBergmanMeasure {n : ℕ} (q : Fin n → ℝ) : Measure (Fin n → ℂ) :=
  Measure.pi fun k ↦ normWeightedDiskMeasure (q k)

theorem polydiscBergmanMeasure_def {n : ℕ} (q : Fin n → ℝ) :
    polydiscBergmanMeasure q = Measure.pi fun k ↦ normWeightedDiskMeasure (q k) := rfl

theorem isProbabilityMeasure_polydiscBergmanMeasure {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ k, -1 < q k) : IsProbabilityMeasure (polydiscBergmanMeasure q) := by
  have hprob : ∀ k, IsProbabilityMeasure (normWeightedDiskMeasure (q k)) := fun k ↦
    ⟨normWeightedDiskMeasure_univ (hq k)⟩
  rw [polydiscBergmanMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

instance instIsProbabilityMeasurePolydiscBergmanMeasure {n : ℕ} (q : Fin n → ℝ)
    [Fact (∀ k, -1 < q k)] : IsProbabilityMeasure (polydiscBergmanMeasure q) :=
  isProbabilityMeasure_polydiscBergmanMeasure Fact.out

theorem ae_mem_unitPolydisc_polydiscBergmanMeasure {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ k, -1 < q k) :
    ∀ᵐ z ∂polydiscBergmanMeasure q, z ∈ unitPolydisc n := by
  have _ : ∀ k, IsProbabilityMeasure (normWeightedDiskMeasure (q k)) := fun k ↦
    ⟨normWeightedDiskMeasure_univ (hq k)⟩
  have hcoord : ∀ k : Fin n, ∀ᵐ z ∂polydiscBergmanMeasure q, z k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ by
      rw [polydiscBergmanMeasure_def]
      exact (MeasureTheory.measurePreserving_eval (fun i ↦ normWeightedDiskMeasure (q i))
        k).quasiMeasurePreserving.ae (ae_mem_ball_normWeightedDiskMeasure (q k))
  exact (ae_all_iff.mpr hcoord).mono fun z hz ↦ mem_unitPolydisc_iff.mpr fun k ↦
    mem_ball_zero_iff.mp (hz k)

theorem integral_polydiscBergmanMeasure_succ_left {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq : ∀ k, -1 < q k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin (n + 1) → ℂ) → E} (hg : Integrable g (polydiscBergmanMeasure q)) :
    ∫ z, g z ∂polydiscBergmanMeasure q =
      ∫ w : ℂ, ∫ z' : Fin n → ℂ, g (Fin.cons w z')
        ∂polydiscBergmanMeasure (Fin.tail q) ∂normWeightedDiskMeasure (q 0) := by
  have _ : ∀ k, SigmaFinite (normWeightedDiskMeasure (q k)) := fun k ↦
    have : IsProbabilityMeasure (normWeightedDiskMeasure (q k)) :=
      ⟨normWeightedDiskMeasure_univ (hq k)⟩
    inferInstance
  have _ : IsProbabilityMeasure (polydiscBergmanMeasure (Fin.tail q)) :=
    isProbabilityMeasure_polydiscBergmanMeasure (fun k ↦ hq k.succ)
  let μ : Fin (n + 1) → Measure ℂ := fun k ↦ normWeightedDiskMeasure (q k)
  have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hcast : ∀ p : ℂ × (Fin n → ℂ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 :=
    fun p ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hpi : (Measure.pi fun j : Fin n ↦ normWeightedDiskMeasure (q (Fin.succAbove 0 j))) =
      polydiscBergmanMeasure (Fin.tail q) := by
    rw [polydiscBergmanMeasure_def]; congr 1
  have hcomp : ∫ z, g z ∂polydiscBergmanMeasure q =
      ∫ p : ℂ × (Fin n → ℂ), g (Fin.cons p.1 p.2)
        ∂((normWeightedDiskMeasure (q 0)).prod (polydiscBergmanMeasure (Fin.tail q))) := by
    rw [polydiscBergmanMeasure_def]
    simpa only [μ, hcast, hpi] using (hmp.integral_comp' g).symm
  rw [hcomp, ← hpi]
  exact integral_prod _ ((hmp.integrable_comp_of_integrable
    (by simpa [polydiscBergmanMeasure_def] using hg)).congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_def]; rw [hcast]))

private lemma measurable_ennreal_weight_bergman (r : ℝ) :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ r)) :=
  ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const r).ennreal_ofReal

/-- Explicit density formula for constant Bergman weight `q = fun _ ↦ m - 2` (`1 < m`), matching
$d\mu_{\mathbf{m-2}}(z) = \frac{(m-1)^n}{\pi^n} \prod_{k=1}^n (1 - |z_k|^2)^{m-2} dx_k dy_k$. -/
private lemma normWeightedDiskMeasure_eq_withDensity {r : ℝ} (hr : -1 < r) :
    normWeightedDiskMeasure r =
      ((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1)).withDensity
        (fun w ↦ ENNReal.ofReal (((r + 1) / Real.pi) * (1 - ‖w‖ ^ 2) ^ r)) := by
  ext s hs
  rw [normWeightedDiskMeasure_def, smul_apply, smul_eq_mul,
    Complex.weightedDiskAreaMeasure_def, withDensity_apply _ hs,
    Complex.diskAreaMeasure_def, withDensity_apply _ hs]
  change ENNReal.ofReal (r + 1) * ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ r)
      ∂((ENNReal.ofReal Real.pi⁻¹ •
          (volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1)).restrict s) =
    ∫⁻ w, ENNReal.ofReal ((r + 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ r)
      ∂(((volume : Measure ℂ).restrict (Metric.ball (0 : ℂ) 1)).restrict s)
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, Measure.restrict_restrict hs,
    ← lintegral_const_mul _ (measurable_ennreal_weight_bergman r),
    ← lintegral_const_mul _ ((measurable_ennreal_weight_bergman r).const_mul _)]
  refine setLIntegral_congr_fun (hs.inter measurableSet_ball) fun w hw ↦ ?_
  have h1 : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (_root_.norm_nonneg w)).mpr (mem_ball_zero_iff.mp hw.2))
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

private lemma polydiscBergmanMeasure_eq_withDensity {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, -1 < q k) :
    polydiscBergmanMeasure q =
      ((Measure.pi (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict (unitPolydisc n)).withDensity
        (fun z ↦ ∏ k : Fin n,
          ENNReal.ofReal (((q k + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (q k))) := by
  have _ : ∀ k, SigmaFinite (normWeightedDiskMeasure (q k)) := fun k ↦
    have : IsProbabilityMeasure (normWeightedDiskMeasure (q k)) :=
      ⟨normWeightedDiskMeasure_univ (hq k)⟩
    inferInstance
  rw [polydiscBergmanMeasure_def]
  refine Measure.pi_eq
    (μ := fun k ↦ normWeightedDiskMeasure (q k))
    (μ' := ((Measure.pi (fun _ : Fin n ↦ (volume : Measure ℂ))).restrict
      (unitPolydisc n)).withDensity
      (fun z ↦ ∏ k : Fin n, ENNReal.ofReal (((q k + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (q k))))
    fun s hs ↦ ?_
  have hmeas_dens : ∀ {m : ℕ} (qm : Fin m → ℝ),
      Measurable (fun z : Fin m → ℂ ↦
        ∏ k : Fin m, ENNReal.ofReal (((qm k + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (qm k))) :=
    fun qm ↦ Finset.measurable_prod Finset.univ fun k _ ↦
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((measurable_const.sub ((continuous_norm.comp (continuous_apply k)).measurable.pow_const
          2))).pow_const _))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_restrict (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ unitPolydisc n =
      Set.univ.pi (fun k ↦ s k ∩ Metric.ball (0 : ℂ) 1) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_unitPolydisc_iff, mem_ball_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hinter]
  have hprod : ∀ {m : ℕ} (qm : Fin m → ℝ) (_ : ∀ k, -1 < qm k)
      (sm : Fin m → Set ℂ) (_ : ∀ k, MeasurableSet (sm k)),
      ∫⁻ z in Set.univ.pi (fun k ↦ sm k ∩ Metric.ball (0 : ℂ) 1),
          (∏ k : Fin m, ENNReal.ofReal (((qm k + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (qm k)))
          ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure ℂ)) =
        ∏ k : Fin m, normWeightedDiskMeasure (qm k) (sm k) := by
    intro m
    induction m with
    | zero => intro qm _ sm _; simp
    | succ m ih =>
      intro qm hqm sm hsm
      let ν : Fin (m + 1) → Measure ℂ := fun _ ↦ volume
      have hmpν := (measurePreserving_piFinSuccAbove ν 0).symm
      have hcast : ∀ p : ℂ × (Fin m → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 :=
        fun p ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      let A : Set (Fin (m + 1) → ℂ) := Set.univ.pi fun k ↦ sm k ∩ Metric.ball (0 : ℂ) 1
      let A0 : Set ℂ := sm 0 ∩ Metric.ball (0 : ℂ) 1
      let At : Set (Fin m → ℂ) := Set.univ.pi fun k ↦ sm k.succ ∩ Metric.ball (0 : ℂ) 1
      have hA_meas : MeasurableSet A :=
        MeasurableSet.univ_pi fun k ↦ (hsm k).inter measurableSet_ball
      have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm ⁻¹' A =
          A0 ×ˢ At := by
        ext ⟨w, z'⟩
        simp only [A, A0, At, Set.mem_preimage, hcast, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_prod, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← lintegral_indicator hA_meas,
        ← hmpν.lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm.measurableEmbedding]
      have hfun_eq : (fun p : ℂ × (Fin m → ℂ) ↦ A.indicator
            (fun z ↦ ∏ k : Fin (m + 1),
              ENNReal.ofReal (((qm k + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (qm k)))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm p)) =
          fun p ↦
            (A0.indicator (fun w ↦
              ENNReal.ofReal (((qm 0 + 1) / Real.pi) * (1 - ‖w‖ ^ 2) ^ (qm 0))) p.1) *
            (At.indicator (fun z' ↦ ∏ k : Fin m,
              ENNReal.ofReal
                (((Fin.tail qm k + 1) / Real.pi) * (1 - ‖z' k‖ ^ 2) ^ (Fin.tail qm k))) p.2) := by
        funext ⟨w, z'⟩
        by_cases hp : (w, z') ∈ A0 ×ˢ At
        · have hpA : Fin.cons w z' ∈ A := by
            rw [← hcast (w, z'), ← Set.mem_preimage, hpre]; exact hp
          rw [hcast (w, z'), Set.indicator_of_mem hpA, Set.indicator_of_mem hp.1,
            Set.indicator_of_mem hp.2, Fin.prod_univ_succ]
          rfl
        · have hpA :
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm (w, z') ∉ A := by
            rw [← Set.mem_preimage, hpre]; exact hp
          rw [Set.indicator_of_notMem hpA]
          rcases not_and_or.mp hp with h1 | h2
          · simp [Set.indicator_of_notMem h1]
          · simp [Set.indicator_of_notMem h2]
      simp_rw [hfun_eq]
      have hA0_meas : MeasurableSet A0 := (hsm 0).inter measurableSet_ball
      have hAt_meas : MeasurableSet At :=
        MeasurableSet.univ_pi fun k ↦ (hsm k.succ).inter measurableSet_ball
      have hf0_meas : AEMeasurable
          (A0.indicator fun w : ℂ ↦
            ENNReal.ofReal (((qm 0 + 1) / Real.pi) * (1 - ‖w‖ ^ 2) ^ (qm 0)))
          (volume : Measure ℂ) :=
        ((ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.sub
          (continuous_norm.measurable.pow_const 2)).pow_const (qm 0)))).indicator
          hA0_meas).aemeasurable
      have hft_meas : AEMeasurable
          (At.indicator fun z' : Fin m → ℂ ↦ ∏ k : Fin m,
            ENNReal.ofReal (((Fin.tail qm k + 1) / Real.pi) * (1 - ‖z' k‖ ^ 2) ^ (Fin.tail qm k)))
          (Measure.pi fun j : Fin m ↦ ν (Fin.succAbove 0 j)) :=
        ((hmeas_dens (Fin.tail qm)).indicator hAt_meas).aemeasurable
      rw [lintegral_prod_mul hf0_meas hft_meas, lintegral_indicator hA0_meas,
        lintegral_indicator hAt_meas]
      have htail_eq : (∫⁻ z' in At, ∏ k : Fin m,
            ENNReal.ofReal (((Fin.tail qm k + 1) / Real.pi) * (1 - ‖z' k‖ ^ 2) ^ (Fin.tail qm k))
            ∂Measure.pi fun j : Fin m ↦ ν (Fin.succAbove 0 j)) =
          ∏ k : Fin m, normWeightedDiskMeasure (Fin.tail qm k) (sm k.succ) :=
        ih (Fin.tail qm) (fun k ↦ hqm k.succ) (fun k ↦ sm k.succ) (fun k ↦ hsm k.succ)
      rw [htail_eq, Fin.prod_univ_succ]
      congr 1
      rw [normWeightedDiskMeasure_eq_withDensity (hqm 0), withDensity_apply _ (hsm 0),
        Measure.restrict_restrict (hsm 0),
        show A0 = Metric.ball (0 : ℂ) 1 ∩ sm 0 from Set.inter_comm _ _, Set.inter_comm]
  exact hprod q hq s hs

/-- Explicit density formula for constant Bergman weight `q = fun _ ↦ m - 2` (`1 < m`), matching
$d\mu_{\mathbf{m-2}}(z) = \frac{(m-1)^n}{\pi^n} \prod_{k=1}^n (1 - |z_k|^2)^{m-2} dx_k dy_k$. -/
theorem integral_polydiscBergmanMeasure_const_weight {n : ℕ} {m : ℝ} (hm : 1 < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℂ) → E) :
    ∫ z, g z ∂polydiscBergmanMeasure (fun _ ↦ m - 2) =
      (((m - 1) / Real.pi) ^ n) •
        ∫ z in unitPolydisc n, (∏ k : Fin n, (1 - ‖z k‖ ^ 2) ^ (m - 2)) • g z
          ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℂ)) := by
  have hq : ∀ _ : Fin n, -1 < m - 2 := fun _ ↦ by linarith
  have hm1 : 0 ≤ (m - 1) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
  rw [polydiscBergmanMeasure_eq_withDensity (fun _ ↦ m - 2) hq]
  let wNN : (Fin n → ℂ) → ℝ≥0 := fun z ↦
    ∏ k : Fin n, Real.toNNReal (((m - 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (m - 2))
  have hw_meas : Measurable wNN := Finset.measurable_prod Finset.univ fun k _ ↦
    measurable_real_toNNReal.comp (measurable_const.mul
      ((measurable_const.sub ((continuous_norm.comp (continuous_apply k)).measurable.pow_const
        2)).pow_const _))
  have hcoe : (fun z ↦ ∏ k : Fin n,
        ENNReal.ofReal (((m - 2 + 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (m - 2))) =
      fun z ↦ (wNN z : ℝ≥0∞) := funext fun z ↦ by
    dsimp only [wNN]
    have hprod_coe : ∀ s : Finset (Fin n),
        (↑(∏ k ∈ s, Real.toNNReal (((m - 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (m - 2))) : ℝ≥0∞) =
        ∏ k ∈ s, (Real.toNNReal (((m - 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (m - 2)) : ℝ≥0∞) :=
      fun s ↦ map_prod ENNReal.ofNNRealHom _ s
    rw [hprod_coe Finset.univ]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show m - 2 + 1 = m - 1 by ring]; rfl
  rw [hcoe, integral_withDensity_eq_integral_smul hw_meas]
  have hcongr : Set.EqOn (fun z ↦ (wNN z) • g z)
      (fun z ↦ (((m - 1) / Real.pi) ^ n) • ((∏ k : Fin n, (1 - ‖z k‖ ^ 2) ^ (m - 2)) • g z))
      (unitPolydisc n) := fun z hz ↦ by
    have hnonneg : ∀ k : Fin n, 0 ≤ ((m - 1) / Real.pi) * (1 - ‖z k‖ ^ 2) ^ (m - 2) := fun k ↦
      mul_nonneg hm1 (Real.rpow_nonneg (sub_pos.mpr
        ((sq_lt_one_iff₀ (_root_.norm_nonneg (z k))).mpr (mem_unitPolydisc_iff.mp hz k))).le _)
    have hw_val : (wNN z : ℝ) =
        ((m - 1) / Real.pi) ^ n * ∏ k : Fin n, (1 - ‖z k‖ ^ 2) ^ (m - 2) := by
      simp only [wNN, NNReal.coe_prod, Real.coe_toNNReal']
      simp_rw [fun k ↦ max_eq_left (hnonneg k)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    change (wNN z : ℝ) • g z = _
    rw [hw_val, mul_smul]
  rw [setIntegral_congr_fun (isOpen_unitPolydisc n).measurableSet hcongr,
    integral_smul]

/-- The weighted Bergman space $A^p_{\mathbf{q}}(\mathbf{U}^n)$ (`0 < p < ∞`, `q > -1`) of
holomorphic functions on `unitPolydisc n` (normalized to `0` outside `unitPolydisc n`)
belonging to $L^p(\mathbf{U}^n, d\mu_{\mathbf{q}})$. -/
structure PolydiscWeightedBergman (p : ℝ) {n : ℕ} (q : Fin n → ℝ) where
  /-- The underlying complex-valued function on `Fin n → ℂ`. -/
  toFun : (Fin n → ℂ) → ℂ
  /-- Holomorphicity on `unitPolydisc n`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (unitPolydisc n)
  /-- $L^p(\mu_{\mathbf{q}})$ integrability. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) (polydiscBergmanMeasure q)
  /-- Canonical normalization to `0` outside `unitPolydisc n`. -/
  eq_zero_of_notMem' : ∀ z, z ∉ unitPolydisc n → toFun z = 0

namespace PolydiscWeightedBergman

section BasicAPI

variable {p : ℝ} {n : ℕ} {q : Fin n → ℝ}

instance instFunLike : FunLike (PolydiscWeightedBergman p q) (Fin n → ℂ) ℂ where
  coe := PolydiscWeightedBergman.toFun
  coe_injective f g h := by cases f; cases g; congr

theorem differentiableOn (f : PolydiscWeightedBergman p q) :
    DifferentiableOn ℂ f (unitPolydisc n) := f.differentiableOn'

theorem continuousOn (f : PolydiscWeightedBergman p q) : ContinuousOn f (unitPolydisc n) :=
  f.differentiableOn.continuousOn

theorem memLp (f : PolydiscWeightedBergman p q) :
    MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q) := f.memLp'

@[simp, grind =]
theorem eq_zero_of_notMem (f : PolydiscWeightedBergman p q) {z : Fin n → ℂ}
    (hz : z ∉ unitPolydisc n) : f z = 0 := f.eq_zero_of_notMem' z hz

@[ext]
theorem ext {f g : PolydiscWeightedBergman p q} (h : ∀ z ∈ unitPolydisc n, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ unitPolydisc n
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Construct an element of `PolydiscWeightedBergman p q` from a function holomorphic on
`unitPolydisc n` and `L^p`-integrable against `polydiscBergmanMeasure q`, extending by `0` outside
`unitPolydisc n`. -/
def mkOfDifferentiableOn (p : ℝ) {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, -1 < q k)
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hm : MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q)) :
    PolydiscWeightedBergman p q where
  toFun := (unitPolydisc n).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <|
    (ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f

@[simp, grind =]
theorem mkOfDifferentiableOn_apply_of_mem (p : ℝ) {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, -1 < q k) (f : (Fin n → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (unitPolydisc n))
    (hm : MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q))
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    mkOfDifferentiableOn p q hq f hf hm z = f z := indicator_of_mem hz f

instance instZero : Zero (PolydiscWeightedBergman p q) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩

instance instAdd : Add (PolydiscWeightedBergman p q) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

instance instNeg : Neg (PolydiscWeightedBergman p q) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

instance instSub : Sub (PolydiscWeightedBergman p q) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]⟩

instance instSMulComplex : SMul ℂ (PolydiscWeightedBergman p q) where
  smul c f := ⟨c • (f : (Fin n → ℂ) → ℂ), f.differentiableOn.const_smul c,
    f.memLp.const_smul c, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

instance instSMulReal : SMul ℝ (PolydiscWeightedBergman p q) where
  smul c f := ⟨c • (f : (Fin n → ℂ) → ℂ),
    by simpa [Complex.real_smul] using f.differentiableOn.const_smul (c : ℂ),
    f.memLp.const_smul c, fun _ hz ↦ by simp [f.eq_zero_of_notMem hz]⟩

@[simp, grind =] theorem zero_apply (z : Fin n → ℂ) : (0 : PolydiscWeightedBergman p q) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : PolydiscWeightedBergman p q) (z : Fin n → ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : PolydiscWeightedBergman p q) (z : Fin n → ℂ) :
    (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : PolydiscWeightedBergman p q) (z : Fin n → ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : PolydiscWeightedBergman p q) (z : Fin n → ℂ) :
    (c • f) z = c * f z := rfl
@[simp, grind =] theorem real_smul_apply (c : ℝ) (f : PolydiscWeightedBergman p q)
    (z : Fin n → ℂ) : (c • f) z = (c : ℂ) * f z := by
  change c • f z = _; rw [Complex.real_smul]

instance instAddCommGroup : AddCommGroup (PolydiscWeightedBergman p q) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ (PolydiscWeightedBergman p q) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instModuleReal : Module ℝ (PolydiscWeightedBergman p q) where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp; ring
  zero_smul _ := by ext z _; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PolydiscWeightedBergman p q) where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

/-- The canonical $A^p_{\mathbf{q}}(\mathbf{U}^n)$ quasi-norm (norm for `1 ≤ p`) defined by
`‖f‖ = (eLpNorm f (ENNReal.ofReal p) (polydiscBergmanMeasure q)).toReal`. -/
instance instNorm : Norm (PolydiscWeightedBergman p q) where
  norm f := (eLpNorm (f : (Fin n → ℂ) → ℂ) (ENNReal.ofReal p) (polydiscBergmanMeasure q)).toReal

theorem norm_def (f : PolydiscWeightedBergman p q) :
    ‖f‖ = (eLpNorm (f : (Fin n → ℂ) → ℂ) (ENNReal.ofReal p) (polydiscBergmanMeasure q)).toReal :=
  rfl

theorem norm_nonneg (f : PolydiscWeightedBergman p q) : 0 ≤ ‖f‖ := ENNReal.toReal_nonneg

theorem integrable_norm_rpow (hp : 0 < p) (f : PolydiscWeightedBergman p q) :
    Integrable (fun z ↦ ‖f z‖ ^ p) (polydiscBergmanMeasure q) := by
  simpa [ENNReal.toReal_ofReal hp.le] using
    f.memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem norm_rpow_eq_integral (hp : 0 < p) (f : PolydiscWeightedBergman p q) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂polydiscBergmanMeasure q := by
  rw [norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top f.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) _)
      (f.integrable_norm_rpow hp).aestronglyMeasurable]
  congr 1; exact lintegral_congr fun z ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]

private lemma eq_zero_of_ae_zero_bergman : ∀ {m : ℕ} (q : Fin m → ℝ) (_ : ∀ k, -1 < q k)
    (g : (Fin m → ℂ) → ℂ) (_ : ContinuousOn g (unitPolydisc m)),
    g =ᵐ[polydiscBergmanMeasure q] 0 → ∀ z ∈ unitPolydisc m, g z = 0 := by
  intro m
  induction m with
  | zero =>
    intro q _ g _ hae z _
    have h0 : g 0 = 0 := by
      have hprob := isProbabilityMeasure_polydiscBergmanMeasure (q := q) (fun k ↦ Fin.elim0 k)
      by_contra hne
      have : ∀ᵐ w ∂polydiscBergmanMeasure q, w = 0 :=
        Eventually.of_forall fun w ↦ Subsingleton.elim w 0
      obtain ⟨w, hwg, hw0⟩ := (hae.and this).exists
      rw [hw0] at hwg; exact hne hwg
    rwa [Subsingleton.elim z 0]
  | succ m ih =>
    intro q hq g hg hae z hz
    have _ : ∀ k, SigmaFinite (normWeightedDiskMeasure (q k)) := fun k ↦
      have : IsProbabilityMeasure (normWeightedDiskMeasure (q k)) :=
        ⟨normWeightedDiskMeasure_univ (hq k)⟩
      inferInstance
    have _ : IsProbabilityMeasure (polydiscBergmanMeasure (Fin.tail q)) :=
      isProbabilityMeasure_polydiscBergmanMeasure (fun k ↦ hq k.succ)
    let μ : Fin (m + 1) → Measure ℂ := fun k ↦ normWeightedDiskMeasure (q k)
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hcast : ∀ p : ℂ × (Fin m → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 :=
      fun p ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hpi : (Measure.pi fun j : Fin m ↦ normWeightedDiskMeasure (q (Fin.succAbove 0 j))) =
        polydiscBergmanMeasure (Fin.tail q) := by
      rw [polydiscBergmanMeasure_def]; congr 1
    have hae' : g =ᵐ[Measure.pi μ] 0 := by simpa only [polydiscBergmanMeasure_def] using hae
    have hae_prod : (fun p : ℂ × (Fin m → ℂ) ↦ g (Fin.cons p.1 p.2)) =ᵐ[
        (normWeightedDiskMeasure (q 0)).prod (polydiscBergmanMeasure (Fin.tail q))] 0 := by
      rw [← hpi]
      filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with p hp
      dsimp only [Function.comp_def, Pi.zero_apply] at hp ⊢
      rw [hcast] at hp; exact hp
    have hae_slice : ∀ᵐ w ∂normWeightedDiskMeasure (q 0),
        (fun z' : Fin m → ℂ ↦ g (Fin.cons w z')) =ᵐ[polydiscBergmanMeasure (Fin.tail q)] 0 :=
      Measure.ae_ae_of_ae_prod hae_prod
    have hball_ae : ∀ᵐ w ∂Complex.diskAreaMeasure,
        w ∈ Metric.ball (0 : ℂ) 1 →
        (fun z' : Fin m → ℂ ↦ g (Fin.cons w z')) =ᵐ[polydiscBergmanMeasure (Fin.tail q)] 0 := by
      have hae1 : ∀ᵐ w ∂Complex.weightedDiskAreaMeasure (q 0),
          (fun z' : Fin m → ℂ ↦ g (Fin.cons w z')) =ᵐ[polydiscBergmanMeasure (Fin.tail q)] 0 := by
        rw [normWeightedDiskMeasure_def] at hae_slice
        exact (Measure.absolutelyContinuous_smul
          (ENNReal.ofReal_pos.mpr (by linarith [hq 0])).ne') hae_slice
      rw [Complex.weightedDiskAreaMeasure_def] at hae1
      filter_upwards [(ae_withDensity_iff (measurable_ennreal_weight_bergman (q 0))).mp hae1,
        Complex.ae_mem_ball_diskAreaMeasure] with w hw _ hwB
      exact hw (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
        (sub_pos.mpr ((sq_lt_one_iff₀ (_root_.norm_nonneg w)).mpr (mem_ball_zero_iff.mp hwB)))
        (q 0))).ne'
    let z0 := z 0
    let z' := Fin.tail z
    have hz0 : z0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hz' : z' ∈ unitPolydisc m := mem_unitPolydisc_iff.mpr fun j ↦
      mem_unitPolydisc_iff.mp hz j.succ
    have hcont_w : ContinuousOn (fun w : ℂ ↦ g (Fin.cons w z')) (Metric.ball (0 : ℂ) 1) :=
      hg.comp
        (continuous_pi fun i ↦ Fin.cases continuous_id (fun j ↦ continuous_const) i).continuousOn
        fun w hw ↦ mem_unitPolydisc_iff.mpr (Fin.cases (mem_ball_zero_iff.mp hw)
          (fun j ↦ mem_unitPolydisc_iff.mp hz' j))
    have hae_w : (fun w : ℂ ↦ g (Fin.cons w z')) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)] 0 := by
      have hae_d : (fun w : ℂ ↦ g (Fin.cons w z')) =ᵐ[Complex.diskAreaMeasure] 0 := by
        filter_upwards [hball_ae, Complex.ae_mem_ball_diskAreaMeasure] with w hw hwB
        have hcont_z' : ContinuousOn (fun u : Fin m → ℂ ↦ g (Fin.cons w u)) (unitPolydisc m) :=
          hg.comp (continuous_pi fun i ↦ Fin.cases continuous_const
            (fun j ↦ continuous_apply j) i).continuousOn fun u hu ↦ mem_unitPolydisc_iff.mpr
            (Fin.cases (mem_ball_zero_iff.mp hwB) (fun j ↦ mem_unitPolydisc_iff.mp hu j))
        exact ih (Fin.tail q) (fun j ↦ hq j.succ) _ hcont_z' (hw hwB) z' hz'
      rw [Complex.diskAreaMeasure_def] at hae_d
      exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr
        (inv_pos.mpr Real.pi_pos)).ne') hae_d
    have hzero_z0 := Measure.eqOn_open_of_ae_eq hae_w isOpen_ball hcont_w continuousOn_const hz0
    simpa [z0, z', Fin.cons_self_tail] using hzero_z0

@[simp]
theorem norm_eq_zero (hp : 0 < p) (hq : ∀ k, -1 < q k) {f : PolydiscWeightedBergman p q} :
    ‖f‖ = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hpow : ∫ z, ‖f z‖ ^ p ∂polydiscBergmanMeasure q = 0 := by
      rw [← norm_rpow_eq_integral hp f, hf, Real.zero_rpow hp.ne']
    have hae_rpow : (fun z ↦ ‖f z‖ ^ p) =ᵐ[polydiscBergmanMeasure q] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
        (f.integrable_norm_rpow hp)).mp hpow
    have hae : (f : (Fin n → ℂ) → ℂ) =ᵐ[polydiscBergmanMeasure q] 0 := hae_rpow.mono fun z hz ↦ by
      have h1 : ‖f z‖ ^ p = 0 := hz
      rw [Real.rpow_eq_zero (_root_.norm_nonneg _) hp.ne', _root_.norm_eq_zero] at h1; exact h1
    exact ext (eq_zero_of_ae_zero_bergman q hq f f.continuousOn hae)
  · rintro rfl
    rw [norm_def, show ((0 : PolydiscWeightedBergman p q) : (Fin n → ℂ) → ℂ) = 0 from rfl,
      eLpNorm_zero, ENNReal.toReal_zero]

@[simp]
theorem norm_smul (c : ℂ) (f : PolydiscWeightedBergman p q) : ‖c • f‖ = ‖c‖ * ‖f‖ := by
  change (eLpNorm (c • (f : (Fin n → ℂ) → ℂ)) (ENNReal.ofReal p)
    (polydiscBergmanMeasure q)).toReal = _
  rw [eLpNorm_const_smul, ← ofReal_norm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (_root_.norm_nonneg c), norm_def]

@[simp]
theorem norm_neg (f : PolydiscWeightedBergman p q) : ‖-f‖ = ‖f‖ := by
  rw [norm_def, norm_def, show ((-f : PolydiscWeightedBergman p q) : (Fin n → ℂ) → ℂ) = -f from rfl,
    eLpNorm_neg]

theorem norm_add_rpow_le (hp : 0 < p) (hp1 : p ≤ 1) (f g : PolydiscWeightedBergman p q) :
    ‖f + g‖ ^ p ≤ ‖f‖ ^ p + ‖g‖ ^ p := by
  rw [norm_rpow_eq_integral hp, norm_rpow_eq_integral hp, norm_rpow_eq_integral hp,
    ← integral_add (f.integrable_norm_rpow hp) (g.integrable_norm_rpow hp)]
  refine integral_mono ((f + g).integrable_norm_rpow hp)
    ((f.integrable_norm_rpow hp).add (g.integrable_norm_rpow hp)) fun z ↦ ?_
  exact (Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_add_le _ _) hp.le).trans
    (Real.rpow_add_le_add_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _) hp.le hp1)

theorem norm_add_le_of_one_le (hp1 : 1 ≤ p) (f g : PolydiscWeightedBergman p q) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  rw [norm_def, norm_def, norm_def,
    ← ENNReal.toReal_add f.memLp.eLpNorm_ne_top g.memLp.eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨f.memLp.eLpNorm_ne_top, g.memLp.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hq1)

/-- Diamond-free `NormedAddCommGroup` structure on `PolydiscWeightedBergman p q` for `1 ≤ p`
and `∀ k, -1 < q k`. -/
instance instNormedAddCommGroup (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    [Fact (∀ k, -1 < q k)] :
    NormedAddCommGroup (PolydiscWeightedBergman p q) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_nonneg := norm_nonneg
      norm_eq_zero_iff := fun _ ↦ norm_eq_zero Fact.out Fact.out
      norm_smul := norm_smul
      norm_triangle := norm_add_le_of_one_le Fact.out }

instance instNormedSpaceComplex (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    [Fact (∀ k, -1 < q k)] :
    NormedSpace ℂ (PolydiscWeightedBergman p q) where
  toModule := instModuleComplex
  norm_smul_le c f := by change ‖c • f‖ ≤ _; exact (norm_smul c f).le

instance instNormedSpaceReal (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    [Fact (∀ k, -1 < q k)] :
    NormedSpace ℝ (PolydiscWeightedBergman p q) :=
  NormedSpace.restrictScalars ℝ ℂ (PolydiscWeightedBergman p q)

/-- Monomial `z ↦ ∏ k, z k ^ α k` in `PolydiscWeightedBergman p q`. -/
def monomial (p : ℝ) {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, -1 < q k) (α : Fin n → ℕ) :
    PolydiscWeightedBergman p q :=
  have _ : IsProbabilityMeasure (polydiscBergmanMeasure q) :=
    isProbabilityMeasure_polydiscBergmanMeasure hq
  mkOfDifferentiableOn p q hq (fun z ↦ ∏ k : Fin n, z k ^ α k)
    (by fun_prop : Differentiable ℂ fun z : Fin n → ℂ ↦ ∏ k : Fin n, z k ^ α k).differentiableOn
    (MemLp.of_bound (continuous_finsetProd Finset.univ fun k _ ↦
        (continuous_apply k).pow (α k)).aestronglyMeasurable 1
      ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun k _ ↦ _root_.norm_nonneg (z k ^ α k)) fun k _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (_root_.norm_nonneg (z k))
            (mem_unitPolydisc_iff.mp hz k).le))

@[simp, grind =]
theorem monomial_apply_of_mem (p : ℝ) {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, -1 < q k)
    (α : Fin n → ℕ) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    monomial p q hq α z = ∏ k : Fin n, z k ^ α k := by
  dsimp [monomial]
  exact mkOfDifferentiableOn_apply_of_mem p q hq _ _ _ hz

/-- Exact $A^p_{\mathbf{q}}$-norm of monomials in terms of `Real.Gamma` for all `0 < p` and
`∀ k, -1 < q k`:
`‖monomial p q hq α‖ ^ p =
  ∏ k, Real.Gamma (α k * p / 2 + 1) * Real.Gamma (q k + 2) / Real.Gamma (α k * p / 2 + q k + 2)`. -/
theorem norm_monomial_rpow {p : ℝ} (hp : 0 < p) {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, -1 < q k)
    (α : Fin n → ℕ) :
    ‖monomial p q hq α‖ ^ p =
      ∏ k : Fin n, Real.Gamma ((α k : ℝ) * p / 2 + 1) * Real.Gamma (q k + 2) /
        Real.Gamma ((α k : ℝ) * p / 2 + q k + 2) := by
  have h1d : ∀ (a : ℕ) (r : ℝ) (hr : -1 < r),
      ∫ w : ℂ, ‖w ^ a‖ ^ p ∂normWeightedDiskMeasure r =
        Real.Gamma ((a : ℝ) * p / 2 + 1) * Real.Gamma (r + 2) /
          Real.Gamma ((a : ℝ) * p / 2 + r + 2) := fun a r hr ↦ by
    have hr1 : 0 < r + 1 := by linarith
    have : Fact (-1 < r) := ⟨hr⟩
    have hint_w : Integrable (fun w : ℂ ↦ ‖w ^ a‖ ^ p) (normWeightedDiskMeasure r) := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_mem_ball_normWeightedDiskMeasure r] with w hw
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p), norm_pow]
      exact Real.rpow_le_one (pow_nonneg (_root_.norm_nonneg w) _)
        (pow_le_one₀ (_root_.norm_nonneg w) (mem_ball_zero_iff.mp hw).le) hp.le
    rw [integral_normWeightedDiskMeasure_eq_polar_circleAverage hr hint_w]
    have havg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        2 * (r + 1) * t * (1 - t ^ 2) ^ r *
          (∫ θ : AddCircle (1 : ℝ), ‖((t : ℂ) * PolydiscHardyCore.circleChar θ) ^ a‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) =
        (r + 1) * ((1 - t ^ 2) ^ r * (t ^ 2) ^ ((a : ℝ) * p / 2) * (2 * t)) := fun t ⟨ht0, ht1⟩ ↦ by
      have hcongr : ∀ θ : AddCircle (1 : ℝ),
          ‖((t : ℂ) * PolydiscHardyCore.circleChar θ) ^ a‖ ^ p = t ^ ((a : ℝ) * p) := fun θ ↦ by
        rw [norm_pow, norm_mul, Complex.norm_of_nonneg ht0.le, PolydiscHardyCore.norm_circleChar,
          mul_one, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      simp_rw [hcongr, integral_const, probReal_univ, one_smul]
      rw [show (t ^ (2 : ℕ)) ^ ((a : ℝ) * p / 2) = (t ^ (2 : ℝ)) ^ ((a : ℝ) * p / 2) by norm_cast,
        ← Real.rpow_mul ht0.le, show (2 : ℝ) * ((a : ℝ) * p / 2) = (a : ℝ) * p by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo havg,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
      (g := fun u : ℝ ↦ (1 - u) ^ r * u ^ ((a : ℝ) * p / 2))
      (continuous_pow 2).continuousOn (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      fun x hx ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx; linarith [hx.1]
    simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      one_pow] at hsub
    rw [hsub]
    let u : ℂ := ((a : ℝ) * p / 2 + 1 : ℝ)
    let v : ℂ := (r + 1 : ℝ)
    have hu : 0 < u.re := by simp [u]; linarith [mul_nonneg (Nat.cast_nonneg a) hp.le]
    have hv : 0 < v.re := by simp [v]; linarith
    have hbeta_re : (Complex.betaIntegral u v).re =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ r * t ^ ((a : ℝ) * p / 2) := by
      rw [Complex.betaIntegral, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm (Complex.betaIntegral_convergent hu hv),
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
      rw [show u - 1 = ((a : ℝ) * p / 2 : ℝ) by simp [u], show v - 1 = (r : ℝ) by simp [v],
        ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_pos.mpr ht1).le, ← Complex.ofReal_mul, Complex.reCLM_apply,
        Complex.ofReal_re, mul_comm]
    have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
    have huv_eq : u + v = ((a : ℝ) * p / 2 + r + 2 : ℝ) := by simp [u, v]; ring
    have hGc_uv : Complex.Gamma (u + v) ≠ 0 := by
      rw [huv_eq, Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by
        linarith [mul_nonneg (Nat.cast_nonneg a) hp.le])).ne'
    have hbeta_eq : Complex.betaIntegral u v =
        Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
      field_simp [hGc_uv]; rw [mul_comm (Complex.betaIntegral u v)]; exact hgamma.symm
    have hreal_beta : ∫ t in (0 : ℝ)..1, (1 - t) ^ r * t ^ ((a : ℝ) * p / 2) =
        Real.Gamma ((a : ℝ) * p / 2 + 1) * Real.Gamma (r + 1) /
          Real.Gamma ((a : ℝ) * p / 2 + r + 2) := by
      rw [← hbeta_re, hbeta_eq, huv_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal]
      norm_cast
    rw [hreal_beta, show r + 2 = (r + 1) + 1 by ring, Real.Gamma_add_one hr1.ne']
    ring
  rw [norm_rpow_eq_integral hp]
  have hprod : ∀ {m : ℕ} (qm : Fin m → ℝ) (_ : ∀ k, -1 < qm k) (αm : Fin m → ℕ),
      ∫ z : Fin m → ℂ, ‖∏ k : Fin m, z k ^ αm k‖ ^ p ∂polydiscBergmanMeasure qm =
        ∏ k : Fin m, Real.Gamma ((αm k : ℝ) * p / 2 + 1) * Real.Gamma (qm k + 2) /
          Real.Gamma ((αm k : ℝ) * p / 2 + qm k + 2) := by
    intro m
    induction m with
    | zero =>
      intro qm _ αm
      have _ : IsProbabilityMeasure (polydiscBergmanMeasure qm) :=
        isProbabilityMeasure_polydiscBergmanMeasure (fun k ↦ Fin.elim0 k)
      simp
    | succ m ih =>
      intro qm hqm αm
      have hint_m : Integrable (fun z : Fin (m + 1) → ℂ ↦ ‖∏ k : Fin (m + 1), z k ^ αm k‖ ^ p)
          (polydiscBergmanMeasure qm) := by
        have _ : IsProbabilityMeasure (polydiscBergmanMeasure qm) :=
          isProbabilityMeasure_polydiscBergmanMeasure hqm
        refine Integrable.of_bound
          (((continuous_finsetProd Finset.univ fun k _ ↦
            (continuous_apply k).pow (αm k)).norm.rpow_const
              fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
          1 ?_
        filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hqm] with z hz
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p), norm_prod]
        exact Real.rpow_le_one (Finset.prod_nonneg fun _ _ ↦ _root_.norm_nonneg _)
          (Finset.prod_le_one₀ (fun k _ ↦ _root_.norm_nonneg (z k ^ αm k)) fun k _ ↦ by
            rw [norm_pow]; exact pow_le_one₀ (_root_.norm_nonneg (z k))
              (mem_unitPolydisc_iff.mp hz k).le) hp.le
      rw [integral_polydiscBergmanMeasure_succ_left hqm hint_m]
      have hsplit : ∀ w : ℂ,
          (∫ z' : Fin m → ℂ, ‖∏ k : Fin (m + 1), (Fin.cons w z' : Fin (m + 1) → ℂ) k ^ αm k‖ ^ p
            ∂polydiscBergmanMeasure (Fin.tail qm)) =
          ‖w ^ αm 0‖ ^ p *
            ∏ k : Fin m, Real.Gamma ((Fin.tail αm k : ℝ) * p / 2 + 1) *
              Real.Gamma (Fin.tail qm k + 2) /
              Real.Gamma ((Fin.tail αm k : ℝ) * p / 2 + Fin.tail qm k + 2) := fun w ↦ by
        have hcongr : ∀ z' : Fin m → ℂ,
            ‖∏ k : Fin (m + 1), (Fin.cons w z' : Fin (m + 1) → ℂ) k ^ αm k‖ ^ p =
            ‖w ^ αm 0‖ ^ p * ‖∏ k : Fin m, z' k ^ Fin.tail αm k‖ ^ p := fun z' ↦ by
          rw [show (∏ k : Fin (m + 1), (Fin.cons w z' : Fin (m + 1) → ℂ) k ^ αm k) =
              w ^ αm 0 * ∏ k : Fin m, z' k ^ Fin.tail αm k from by
            rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rfl,
            norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _)]
        simp_rw [hcongr, integral_const_mul, ih (Fin.tail qm) (fun k ↦ hqm k.succ) (Fin.tail αm)]
      simp_rw [hsplit, integral_mul_const, h1d (αm 0) (qm 0) (hqm 0), Fin.prod_univ_succ]
      rfl
  calc
    ∫ z, ‖monomial p q hq α z‖ ^ p ∂polydiscBergmanMeasure q
        = ∫ z, ‖∏ k : Fin n, z k ^ α k‖ ^ p ∂polydiscBergmanMeasure q :=
          integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
            dsimp only; rw [monomial_apply_of_mem p q hq α hz])
    _ = _ := hprod q hq α

end BasicAPI

end PolydiscWeightedBergman

private lemma integral_polydiscBergmanMeasure_le_of_bounded :
    ∀ {n : ℕ} (q : Fin n → ℝ) (_ : ∀ k, -1 < q k) (G : (Fin n → ℂ) → ℝ)
      (_ : ContinuousOn G (unitPolydisc n)) (_ : ∀ z ∈ unitPolydisc n, 0 ≤ G z)
      {C B : ℝ} (_ : ∀ z, |G z| ≤ C)
      (_ : ∀ r : Fin n → ℝ, (∀ k, r k ∈ Set.Ioo (0 : ℝ) 1) →
        ∫ θ, G (polydiscRadialPoint r θ) ∂polydiscTorusMeasure n ≤ B),
      ∫ z, G z ∂polydiscBergmanMeasure q ≤ B := by
  intro n
  induction n with
  | zero =>
    intro q _ G _ _ C B _ hB
    have _ : IsProbabilityMeasure (polydiscBergmanMeasure q) :=
      isProbabilityMeasure_polydiscBergmanMeasure (fun k ↦ Fin.elim0 k)
    have h0 : G = fun _ ↦ G 0 := funext fun z ↦ by rw [Subsingleton.elim z 0]
    have hB0 := hB 0 (fun k ↦ Fin.elim0 k)
    rw [integral_polydiscTorusMeasure_zero,
      show (polydiscRadialPoint (0 : Fin 0 → ℝ) (0 : Fin 0 → AddCircle (1 : ℝ))) = 0 from
        Subsingleton.elim _ _] at hB0
    rw [h0, integral_const, probReal_univ, one_smul]
    exact hB0
  | succ n ih =>
    intro q hq G hG_cont hG_nn C B hC hB
    have _ : IsProbabilityMeasure (polydiscBergmanMeasure q) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq
    have _ : IsProbabilityMeasure (normWeightedDiskMeasure (q 0)) :=
      ⟨normWeightedDiskMeasure_univ (hq 0)⟩
    have _ : IsProbabilityMeasure (polydiscBergmanMeasure (Fin.tail q)) :=
      isProbabilityMeasure_polydiscBergmanMeasure (fun k ↦ hq k.succ)
    have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hG_meas : AEStronglyMeasurable G (polydiscBergmanMeasure q) := by
      have hm := hG_cont.aestronglyMeasurable (μ := polydiscBergmanMeasure q)
        (isOpen_unitPolydisc (n + 1)).measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitPolydisc_polydiscBergmanMeasure hq)] at hm
    have hG_int : Integrable G (polydiscBergmanMeasure q) :=
      Integrable.of_bound hG_meas C (Eventually.of_forall hC)
    rw [integral_polydiscBergmanMeasure_succ_left hq hG_int]
    let g1 : ℂ → ℝ := fun w ↦ ∫ z' : Fin n → ℂ, G (Fin.cons w z')
      ∂polydiscBergmanMeasure (Fin.tail q)
    have hg1_int : Integrable g1 (normWeightedDiskMeasure (q 0)) := by
      let μ : Fin (n + 1) → Measure ℂ := fun k ↦ normWeightedDiskMeasure (q k)
      have _ : ∀ k, SigmaFinite (μ k) := fun k ↦
        have : IsProbabilityMeasure (μ k) := ⟨normWeightedDiskMeasure_univ (hq k)⟩
        inferInstance
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      have hcast : ∀ p : ℂ × (Fin n → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm p = Fin.cons p.1 p.2 :=
        fun p ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hpi : (Measure.pi fun j : Fin n ↦ normWeightedDiskMeasure (q (Fin.succAbove 0 j))) =
          polydiscBergmanMeasure (Fin.tail q) := by
        rw [polydiscBergmanMeasure_def]; congr 1
      have h1 : Integrable (fun p : ℂ × (Fin n → ℂ) ↦ G (Fin.cons p.1 p.2))
          ((normWeightedDiskMeasure (q 0)).prod (polydiscBergmanMeasure (Fin.tail q))) := by
        rw [← hpi]
        exact (hmp.integrable_comp_of_integrable
          (by simpa only [polydiscBergmanMeasure_def] using hG_int)).congr
          (Eventually.of_forall fun p ↦ by dsimp only [Function.comp_def]; rw [hcast])
      exact h1.integral_prod_left
    rw [integral_normWeightedDiskMeasure_eq_polar_circleAverage (hq 0) hg1_int]
    have hg1_bound : ∀ r₀ ∈ Set.Ioo (0 : ℝ) 1,
        (2 * (q 0 + 1) * r₀ * (1 - r₀ ^ 2) ^ (q 0)) *
          ∫ θ₀ : AddCircle (1 : ℝ), g1 ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀)
            ∂PolydiscHardyCore.unitCircleMeasure ≤
        (2 * (q 0 + 1) * r₀ * (1 - r₀ ^ 2) ^ (q 0)) * B := fun r₀ ⟨hr0, hr1⟩ ↦ by
      have hcoef_nn : 0 ≤ 2 * (q 0 + 1) * r₀ * (1 - r₀ ^ 2) ^ (q 0) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith [hq 0])) hr0.le)
          (Real.rpow_nonneg (sub_pos.mpr ((sq_lt_one_iff₀ hr0.le).mpr hr1)).le _)
      refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
      let K : AddCircle (1 : ℝ) × (Fin n → ℂ) → ℝ := fun p ↦
        G (Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar p.1) p.2)
      have hK_meas : AEStronglyMeasurable K
          (PolydiscHardyCore.unitCircleMeasure.prod (polydiscBergmanMeasure (Fin.tail q))) := by
        have hopen : IsOpen (Set.univ ×ˢ unitPolydisc n : Set (AddCircle (1 : ℝ) × (Fin n → ℂ))) :=
          isOpen_univ.prod (isOpen_unitPolydisc n)
        have hK_cont : ContinuousOn K (Set.univ ×ˢ unitPolydisc n) :=
          hG_cont.comp (continuous_pi fun i ↦ Fin.cases
            ((continuous_const.mul PolydiscHardyCore.continuous_circleChar).comp continuous_fst)
            (fun j ↦ (continuous_apply j).comp continuous_snd) i).continuousOn
            fun p hp ↦ mem_unitPolydisc_iff.mpr (Fin.cases (by
              simp only [Fin.cons_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                PolydiscHardyCore.norm_circleChar, mul_one]
              exact hr1) (fun j ↦ by
              simp only [Fin.cons_succ]; exact mem_unitPolydisc_iff.mp hp.2 j))
        have hm := hK_cont.aestronglyMeasurable
          (μ := PolydiscHardyCore.unitCircleMeasure.prod (polydiscBergmanMeasure (Fin.tail q)))
          hopen.measurableSet
        have hae_univ : ∀ᵐ p ∂(PolydiscHardyCore.unitCircleMeasure.prod
            (polydiscBergmanMeasure (Fin.tail q))), p ∈ (Set.univ ×ˢ unitPolydisc n) :=
          (Measure.ae_prod_mem_iff_ae_ae_mem hopen.measurableSet).mpr
            (Eventually.of_forall fun _ ↦
              (ae_mem_unitPolydisc_polydiscBergmanMeasure (fun k ↦ hq k.succ)).mono fun _ hz ↦
                ⟨Set.mem_univ _, hz⟩)
        rwa [Measure.restrict_eq_self_of_ae_mem hae_univ] at hm
      have hK_int : Integrable K
          (PolydiscHardyCore.unitCircleMeasure.prod (polydiscBergmanMeasure (Fin.tail q))) :=
        Integrable.of_bound hK_meas C (Eventually.of_forall fun _ ↦ hC _)
      rw [show (∫ θ₀, g1 ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀)
          ∂PolydiscHardyCore.unitCircleMeasure) =
          ∫ θ₀, ∫ z' : Fin n → ℂ, K (θ₀, z') ∂polydiscBergmanMeasure (Fin.tail q)
            ∂PolydiscHardyCore.unitCircleMeasure from rfl,
        integral_integral_swap hK_int]
      let H : (Fin n → ℂ) → ℝ := (unitPolydisc n).indicator fun z' ↦
        ∫ θ₀ : AddCircle (1 : ℝ), G (Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) z')
          ∂PolydiscHardyCore.unitCircleMeasure
      have hH_ae : (fun z' : Fin n → ℂ ↦
          ∫ θ₀ : AddCircle (1 : ℝ), K (θ₀, z') ∂PolydiscHardyCore.unitCircleMeasure) =ᵐ[
          polydiscBergmanMeasure (Fin.tail q)] H :=
        (ae_mem_unitPolydisc_polydiscBergmanMeasure (fun k ↦ hq k.succ)).mono fun z' hz' ↦ by
          dsimp only [H, K]; rw [Set.indicator_of_mem hz']
      rw [integral_congr_ae hH_ae]
      refine ih (Fin.tail q) (fun k ↦ hq k.succ) H ?_ ?_ (C := C) ?_ ?_
      · intro z' hz'
        have hlim : ∀ {y₀ : Fin n → ℂ}, y₀ ∈ unitPolydisc n →
            Tendsto (fun y : Fin n → ℂ ↦ ∫ θ₀ : AddCircle (1 : ℝ),
              G (Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) y)
              ∂PolydiscHardyCore.unitCircleMeasure)
              (𝓝[unitPolydisc n] y₀) (𝓝 (H y₀)) := fun {y₀} hy₀ ↦ by
          dsimp only [H]; rw [Set.indicator_of_mem hy₀]
          refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_
            (integrable_const C) ?_
          · filter_upwards [nhdsWithin_le_nhds (isOpen_unitPolydisc n |>.mem_nhds hy₀)]
              with y hy
            exact (hG_cont.comp_continuous (continuous_pi fun i ↦ Fin.cases
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
              (fun j ↦ continuous_const) i) fun θ₀ ↦ mem_unitPolydisc_iff.mpr (Fin.cases (by
                simp only [Fin.cons_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1) (fun j ↦ by
                simp only [Fin.cons_succ]
                exact mem_unitPolydisc_iff.mp hy j))).aestronglyMeasurable
          · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun θ₀ ↦ hC _
          · refine Eventually.of_forall fun θ₀ ↦ ?_
            have hmap : ContinuousAt (fun y : Fin n → ℂ ↦
                (Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) y : Fin (n + 1) → ℂ)) y₀ :=
              (continuous_pi fun i ↦ by
                refine Fin.cases ?_ (fun j ↦ ?_) i
                · simpa only [Fin.cons_zero] using continuous_const
                · simpa only [Fin.cons_succ] using continuous_apply j).continuousAt
            have hy0_mem : Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) y₀ ∈
                unitPolydisc (n + 1) := mem_unitPolydisc_iff.mpr (Fin.cases (by
              simp only [Fin.cons_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1) (fun j ↦ by
              simp only [Fin.cons_succ]; exact mem_unitPolydisc_iff.mp hy₀ j))
            exact (hG_cont.continuousAt ((isOpen_unitPolydisc (n + 1)).mem_nhds
              hy0_mem)).tendsto.comp (hmap.tendsto.mono_left nhdsWithin_le_nhds)
        exact (hlim hz').congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
          dsimp only [H]; rw [Set.indicator_of_mem hy])
      · intro z' hz'
        dsimp only [H]; rw [Set.indicator_of_mem hz']
        refine integral_nonneg fun θ₀ ↦ hG_nn _ (mem_unitPolydisc_iff.mpr (Fin.cases (by
          simp only [Fin.cons_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1) (fun j ↦ by
          simp only [Fin.cons_succ]; exact mem_unitPolydisc_iff.mp hz' j)))
      · intro z'
        by_cases hz' : z' ∈ unitPolydisc n
        · dsimp only [H]; rw [Set.indicator_of_mem hz']
          have hint_θ : Integrable (fun θ₀ : AddCircle (1 : ℝ) ↦
              G (Fin.cons ((r₀ : ℂ) * PolydiscHardyCore.circleChar θ₀) z'))
              PolydiscHardyCore.unitCircleMeasure :=
            (hG_cont.comp_continuous (continuous_pi fun i ↦ Fin.cases
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
              (fun j ↦ continuous_const) i) fun θ₀ ↦ mem_unitPolydisc_iff.mpr (Fin.cases (by
                simp only [Fin.cons_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                  PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1) (fun j ↦ by
                simp only [Fin.cons_succ]
                exact mem_unitPolydisc_iff.mp hz' j))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact (norm_integral_le_integral_norm _).trans <|
            (integral_mono hint_θ.norm (integrable_const C) fun θ₀ ↦ hC _).trans (by
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl)
        · dsimp only [H]; rw [Set.indicator_of_notMem hz', abs_zero]
          exact (abs_nonneg (G 0)).trans (hC 0)
      · intro r' hr'
        have hcont_r' : Continuous (fun θ : Fin (n + 1) → AddCircle (1 : ℝ) ↦
            G (polydiscRadialPoint (Fin.cons r₀ r') θ)) :=
          hG_cont.comp_continuous (continuous_polydiscRadialPoint (Fin.cons r₀ r'))
            (polydiscRadialPoint_mem_unitPolydisc (Fin.cases ⟨hr0.le, hr1⟩ fun j ↦
              ⟨(hr' j).1.le, (hr' j).2⟩))
        have htor := PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont_r'
        have hFub_swap : (∫ θ' : Fin n → AddCircle (1 : ℝ),
            H (polydiscRadialPoint r' θ') ∂polydiscTorusMeasure n) =
            ∫ θ : Fin (n + 1) → AddCircle (1 : ℝ),
              G (polydiscRadialPoint (Fin.cons r₀ r') θ) ∂polydiscTorusMeasure (n + 1) := by
          rw [htor, integral_integral_swap]
          · refine integral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
            have hr'_mem : polydiscRadialPoint r' θ' ∈ unitPolydisc n :=
              polydiscRadialPoint_mem_unitPolydisc (fun j ↦ ⟨(hr' j).1.le, (hr' j).2⟩) θ'
            dsimp only [H]; rw [Set.indicator_of_mem hr'_mem]
            refine integral_congr_ae (Eventually.of_forall fun θ₀ ↦ ?_)
            refine congrArg G (funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)
            · simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
            · simp [polydiscRadialPoint_apply]
          · have hcont_p : Continuous (fun p : AddCircle (1 : ℝ) × (Fin n → AddCircle (1 : ℝ)) ↦
                G (polydiscRadialPoint (Fin.cons r₀ r') (Fin.cons p.1 p.2))) :=
              hcont_r'.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i)
            exact hcont_p.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [hFub_swap]
        exact hB (Fin.cons r₀ r') (Fin.cases ⟨hr0, hr1⟩ hr')
    have h1_int : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (normWeightedDiskMeasure (q 0)) :=
      integrable_const 1
    have h1_pol := integral_normWeightedDiskMeasure_eq_polar_circleAverage (hq 0) h1_int
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1_pol
    have hB_pol : ∫ r₀ in Set.Ioo (0 : ℝ) 1,
        (2 * (q 0 + 1) * r₀ * (1 - r₀ ^ 2) ^ (q 0)) * B = B := by
      rw [integral_mul_const, ← h1_pol, one_mul]
    rw [← hB_pol]
    have hcc : ∀ θ : AddCircle (1 : ℝ),
        (AddCircle.toCircle θ : ℂ) = PolydiscHardyCore.circleChar θ := fun θ ↦ by
      rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
    have hg1' : Integrable g1 (Complex.weightedDiskAreaMeasure (q 0)) := by
      rw [normWeightedDiskMeasure_def] at hg1_int
      exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by linarith [hq 0])).ne'
        ENNReal.ofReal_ne_top).mp hg1_int
    have h1_int' : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (Complex.weightedDiskAreaMeasure (q 0)) := by
      rw [normWeightedDiskMeasure_def] at h1_int
      exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by linarith [hq 0])).ne'
        ENNReal.ofReal_ne_top).mp h1_int
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo hg1_bound
    · refine ((Complex.integrableOn_radial_circleAverage_weighted hg1').const_mul
        (q 0 + 1)).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun r₀ _ ↦ ?_)
      have hca := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g1 0 r₀
      simp only [add_zero] at hca
      dsimp only
      rw [← hca, ← PolydiscHardyCore.unitCircleMeasure_def]
      simp_rw [hcc]; ring
    · refine ((Complex.integrableOn_radial_circleAverage_weighted h1_int').const_mul
        ((q 0 + 1) * B)).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun r₀ _ ↦ ?_)
      simp only [Real.circleAverage_const]; ring

/-- Every `f : PolydiscHardy p n` belongs to `MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q)`
with `∫ z, ‖f z‖ ^ p ∂polydiscBergmanMeasure q ≤ ‖f‖ ^ p` for all `p > 0` and `∀ k, -1 < q k`. -/
theorem memLp_polydiscBergmanMeasure {p : ℝ} [Fact (0 < p)] {n : ℕ} (q : Fin n → ℝ)
    (hq : ∀ k, -1 < q k) (f : PolydiscHardy p n) :
    MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q) ∧
      ∫ z, ‖f z‖ ^ p ∂polydiscBergmanMeasure q ≤ ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have _ : IsProbabilityMeasure (polydiscBergmanMeasure q) :=
    isProbabilityMeasure_polydiscBergmanMeasure hq
  have hf_meas : AEStronglyMeasurable (f : (Fin n → ℂ) → ℂ) (polydiscBergmanMeasure q) := by
    have hm := f.continuousOn.aestronglyMeasurable (μ := polydiscBergmanMeasure q)
      (isOpen_unitPolydisc n).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_mem_unitPolydisc_polydiscBergmanMeasure hq)] at hm
  have htrunc : ∀ k : ℕ, ∫ z, min (‖f z‖ ^ p) (k : ℝ) ∂polydiscBergmanMeasure q ≤ ‖f‖ ^ p :=
    fun k ↦ integral_polydiscBergmanMeasure_le_of_bounded q hq
      (fun z ↦ min (‖f z‖ ^ p) (k : ℝ))
      (fun z hz ↦ ((f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le) z hz).min
        (continuousOn_const z hz))
      (fun z _ ↦ le_min (Real.rpow_nonneg (_root_.norm_nonneg _) p) (Nat.cast_nonneg k))
      (C := k) (fun z ↦ by
        have h0 : 0 ≤ min (‖f z‖ ^ p) (k : ℝ) :=
          le_min (Real.rpow_nonneg (_root_.norm_nonneg _) p) (Nat.cast_nonneg k)
        exact abs_le.mpr ⟨by linarith, min_le_right _ _⟩)
      fun r hr ↦ by
        calc ∫ θ, min (‖f (polydiscRadialPoint r θ)‖ ^ p) (k : ℝ) ∂polydiscTorusMeasure n
            ≤ ∫ θ, ‖f (polydiscRadialPoint r θ)‖ ^ p ∂polydiscTorusMeasure n :=
              integral_mono
                ((((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
                  (polydiscRadialPoint_mem_unitPolydisc
                    fun i ↦ ⟨(hr i).1.le, (hr i).2⟩)).norm.rpow_const
                  fun _ ↦ Or.inr hp.le).min continuous_const).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
                  (polydiscRadialPoint_mem_unitPolydisc
                    fun i ↦ ⟨(hr i).1.le, (hr i).2⟩)).norm.rpow_const
                  fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun θ ↦ min_le_left _ _
          _ = polydiscRadialMean p f r := (polydiscRadialMean_def _ _ _).symm
          _ ≤ ‖f‖ ^ p := f.polydiscRadialMean_le_norm_rpow (fun i ↦ ⟨(hr i).1.le, (hr i).2⟩)
  have hsup_lint : ∫⁻ z, ‖f z‖ₑ ^ p ∂polydiscBergmanMeasure q ≤ ENNReal.ofReal (‖f‖ ^ p) := by
    have hmon : Monotone (fun k : ℕ ↦ fun z ↦ ENNReal.ofReal (min (‖f z‖ ^ p) (k : ℝ))) :=
      fun a b hab z ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab))
    have hsup_eq : (fun z ↦ ‖f z‖ₑ ^ p) =
        fun z ↦ ⨆ k : ℕ, ENNReal.ofReal (min (‖f z‖ ^ p) (k : ℝ)) := funext fun z ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg (f z)) hp.le]
      refine le_antisymm ?_ (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
      obtain ⟨k, hk⟩ := exists_nat_ge (‖f z‖ ^ p)
      exact le_iSup_of_le k (ENNReal.ofReal_le_ofReal (le_min le_rfl hk))
    have haemeas_k : ∀ k : ℕ, AEMeasurable (fun z ↦ ENNReal.ofReal (min (‖f z‖ ^ p) (k : ℝ)))
        (polydiscBergmanMeasure q) := fun k ↦
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hf_meas.norm.aemeasurable.pow_const p).min aemeasurable_const))
    have hmin_int : ∀ k : ℕ,
        ∫⁻ z, ENNReal.ofReal (min (‖f z‖ ^ p) (k : ℝ)) ∂polydiscBergmanMeasure q =
          ENNReal.ofReal (∫ z, min (‖f z‖ ^ p) (k : ℝ) ∂polydiscBergmanMeasure q) := fun k ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound
          ((hf_meas.norm.aemeasurable.pow_const p).min aemeasurable_const).aestronglyMeasurable k
          (Eventually.of_forall fun z ↦ by
            have h0 : 0 ≤ min (‖f z‖ ^ p) (k : ℝ) :=
              le_min (Real.rpow_nonneg (_root_.norm_nonneg _) p) (Nat.cast_nonneg k)
            exact abs_le.mpr ⟨by linarith, min_le_right _ _⟩))
        (Eventually.of_forall fun z ↦
          le_min (Real.rpow_nonneg (_root_.norm_nonneg (f z)) p) (Nat.cast_nonneg k))]
    rw [hsup_eq, lintegral_iSup' haemeas_k (Eventually.of_forall fun z a b hab ↦ hmon hab z)]
    exact iSup_le fun k ↦ (hmin_int k).symm ▸ ENNReal.ofReal_le_ofReal (htrunc k)
  have hf_memLp : MemLp f (ENNReal.ofReal p) (polydiscBergmanMeasure q) := by
    rw [MemLp, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_meas,
      eLpNorm', ENNReal.toReal_ofReal hp.le]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hsup_lint.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hf_memLp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
      (by simpa [ENNReal.toReal_ofReal hp.le] using
        (hf_memLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
          ENNReal.ofReal_ne_top).aestronglyMeasurable)]
  have hlint_eq : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p) ∂polydiscBergmanMeasure q =
      ∫⁻ z, ‖f z‖ₑ ^ p ∂polydiscBergmanMeasure q :=
    lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
  rw [hlint_eq]
  exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg (PolydiscHardy.norm_nonneg f) p) hsup_lint

/-- Canonical linear inclusion $H^p(\mathbf{U}^n) \hookrightarrow A^p_{\mathbf{q}}(\mathbf{U}^n)$
for all `p > 0` and `∀ k, -1 < q k`. -/
def toWeightedBergman (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] (hq : ∀ k, -1 < q k) :
    PolydiscHardy p n →ₗ[ℂ] PolydiscWeightedBergman p q where
  toFun f := PolydiscWeightedBergman.mkOfDifferentiableOn p q hq f f.differentiableOn
    (memLp_polydiscBergmanMeasure q hq f).1
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]

@[simp, grind =]
theorem toWeightedBergman_apply_of_mem {p : ℝ} {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)]
    (hq : ∀ k, -1 < q k) (f : PolydiscHardy p n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    toWeightedBergman p q hq f z = f z := by
  dsimp [toWeightedBergman]
  exact PolydiscWeightedBergman.mkOfDifferentiableOn_apply_of_mem p q hq _ _ _ hz

theorem norm_toWeightedBergman_le {p : ℝ} {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)]
    (hq : ∀ k, -1 < q k) (f : PolydiscHardy p n) :
    ‖toWeightedBergman p q hq f‖ ≤ ‖f‖ := by
  have hp : 0 < p := Fact.out
  refine (Real.rpow_le_rpow_iff (PolydiscWeightedBergman.norm_nonneg _)
    (PolydiscHardy.norm_nonneg f) hp).mp ?_
  rw [PolydiscWeightedBergman.norm_rpow_eq_integral hp]
  calc ∫ z, ‖toWeightedBergman p q hq f z‖ ^ p ∂polydiscBergmanMeasure q
      = ∫ z, ‖f z‖ ^ p ∂polydiscBergmanMeasure q :=
        integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
          dsimp only; rw [toWeightedBergman_apply_of_mem q hq f hz])
    _ ≤ ‖f‖ ^ p := (memLp_polydiscBergmanMeasure q hq f).2

/-- Continuous linear inclusion `PolydiscHardy p n →L[ℂ] PolydiscWeightedBergman p q`
of operator norm `1` for `1 ≤ p`. -/
def toWeightedBergmanCLM (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    [Fact (∀ k, -1 < q k)] :
    PolydiscHardy p n →L[ℂ] PolydiscWeightedBergman p q :=
  LinearMap.mkContinuous (toWeightedBergman p q Fact.out) 1 fun f ↦ by
    simpa using norm_toWeightedBergman_le q Fact.out f

theorem norm_toWeightedBergmanCLM (p : ℝ) {n : ℕ} (q : Fin n → ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    [Fact (∀ k, -1 < q k)] :
    ‖toWeightedBergmanCLM p q‖ = 1 := by
  have hp : 0 < p := Fact.out
  have hq : ∀ k, -1 < q k := Fact.out
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 : ‖toWeightedBergmanCLM p q (PolydiscHardy.monomial p n 0)‖ ≤
      ‖toWeightedBergmanCLM p q‖ * ‖PolydiscHardy.monomial p n 0‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hnorm_m : ‖toWeightedBergmanCLM p q (PolydiscHardy.monomial p n 0)‖ = 1 := by
    have heq : toWeightedBergmanCLM p q (PolydiscHardy.monomial p n 0) =
        PolydiscWeightedBergman.monomial p q hq 0 := by
      ext z hz; dsimp [toWeightedBergmanCLM]
      rw [toWeightedBergman_apply_of_mem q Fact.out _ hz,
        PolydiscHardy.monomial_apply_of_mem _ hz,
        PolydiscWeightedBergman.monomial_apply_of_mem _ _ _ _ hz]
    rw [heq]
    have hpow := PolydiscWeightedBergman.norm_monomial_rpow hp q hq 0
    simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_mul, zero_div, zero_add] at hpow
    have hprod : (∏ k : Fin n, Real.Gamma 1 * Real.Gamma (q k + 2) / Real.Gamma (q k + 2)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [Real.Gamma_one, one_mul, div_self (Real.Gamma_pos_of_pos (by linarith [hq k])).ne']
    rw [hprod] at hpow
    nth_rw 1 [← Real.rpow_one ‖PolydiscWeightedBergman.monomial p q hq 0‖,
      ← mul_inv_cancel₀ hp.ne']
    rw [Real.rpow_mul (PolydiscWeightedBergman.norm_nonneg _), hpow, Real.one_rpow]
  rw [hnorm_m, PolydiscHardy.norm_monomial, mul_one] at h1
  exact h1

end WeightedBergmanPolydisc


end Papers.arxiv_1105_4374

