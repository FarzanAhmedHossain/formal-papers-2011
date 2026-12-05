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

public import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyMaximal
public import Papers.arxiv_1105_4374.HardyGeometry

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Rudin Radial Boundary Values on Polydisc Hardy Spaces

Formalizes Rudin's radial boundary value theorem, $L^p(\mathbf{T}^n, m_n)$
convergence, boundary-norm identity, strong radial dilation convergence, and
isometric boundary embedding for `PolydiscHardy p n` (`p > 0`, `n : ℕ`) from
Marković's `arXiv:1105.4374v1`.

## Main declarations

* `diagRadialMaximalE`,
  `lintegral_diagRadialMaximalE_rpow_le`.
* `HasRadialLimit`, `radialBoundaryValue`,
  `ae_hasRadialLimit`,
  `tendsto_integral_norm_sub_radialBoundaryValue_rpow`,
  `integral_norm_radialBoundaryValue_rpow_eq_norm_rpow`,
  `tendsto_radDil`, `radialBoundaryLp`.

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

/-! ### Section 3: Rudin Radial Boundary Values of `PolydiscHardy p n` (`p > 0`, `n : ℕ`) -/

section RudinRadialBoundary

private lemma tendsto_one_sub_div_add_two {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hm : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hk],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hk)]⟩
  refine ⟨hm, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hm k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

private lemma exists_rat_seq_Ico {a b : ℝ} (hab : a < b) :
    ∃ q : ℕ → ℚ, (∀ k : ℕ, a < (q k : ℝ) ∧ (q k : ℝ) < b) ∧
      Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 a) := by
  have hrat : ∀ k : ℕ, ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < min (a + ((k : ℝ) + 1)⁻¹) b :=
    fun k ↦ exists_rat_btwn (lt_min (lt_add_of_pos_right a (by positivity)) hab)
  choose q hlo hhi using hrat
  have h0 : Tendsto (fun k : ℕ ↦ a + ((k : ℝ) + 1)⁻¹) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  exact ⟨q, fun k ↦ ⟨hlo k, (hhi k).trans_le (min_le_right _ _)⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun k ↦ (hlo k).le) (fun k ↦ (hhi k).le.trans (min_le_left _ _))⟩

/-- The diagonal radial maximal function
$N_{\mathrm{diag}}(f)(\theta) = \sup_{0 \le r < 1} |f(r e^{2\pi i \theta})|$ in `ℝ≥0∞`. -/
def diagRadialMaximalE {p : ℝ} {n : ℕ} (f : PolydiscHardy p n)
    (θ : Fin n → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ₑ

theorem diagRadialMaximalE_def {p : ℝ} {n : ℕ} (f : PolydiscHardy p n)
    (θ : Fin n → AddCircle (1 : ℝ)) :
    diagRadialMaximalE f θ =
      ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ₑ := rfl

theorem enorm_apply_diag_le_diagRadialMaximalE {p : ℝ} {n : ℕ} (f : PolydiscHardy p n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : Fin n → AddCircle (1 : ℝ)) :
    ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ₑ ≤ diagRadialMaximalE f θ :=
  le_iSup_of_le r (le_iSup_of_le hr0 (le_iSup_of_le hr1 le_rfl))

private lemma iSup_rat_eq_diag {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : ContinuousOn g (unitPolydisc n)) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (θ : Fin n → AddCircle (1 : ℝ)) :
    (⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖g (polydiscRadialPoint (fun _ ↦ s * r) θ)‖ₑ) =
      ⨆ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1},
        ‖g (polydiscRadialPoint (fun _ ↦ s * (q.1 : ℝ)) θ)‖ₑ := by
  refine le_antisymm (iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ ?_)
    (iSup_le fun q ↦ le_iSup_of_le (q.1 : ℝ) (le_iSup_of_le q.2.1 (le_iSup_of_le q.2.2 le_rfl)))
  obtain ⟨q, hq_mem, hq_tend⟩ := exists_rat_seq_Ico hr1
  have hmap : Continuous fun t : ℝ ↦ polydiscRadialPoint (fun _ ↦ s * t) θ :=
    continuous_pi fun i ↦ by
      have hc : Continuous fun t : ℝ ↦ ((s * t : ℝ) : ℂ) * PolydiscHardyCore.circleChar (θ i) := by
        fun_prop
      simpa only [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def] using hc
  have hcont_t : ContinuousOn
      (fun t : ℝ ↦ ‖g (polydiscRadialPoint (fun _ ↦ s * t) θ)‖ₑ) (Set.Ico 0 1) :=
    (hg.comp hmap.continuousOn fun t (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦
      polydiscRadialPoint_mem_unitPolydisc (fun _ ↦
        ⟨mul_nonneg hs0 ht.1, (mul_le_of_le_one_left ht.1 hs1).trans_lt ht.2⟩) θ).eNorm
  have hlim := (hcont_t.continuousWithinAt ⟨hr0, hr1⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
      (Eventually.of_forall fun k ↦ ⟨hr0.trans (hq_mem k).1.le, (hq_mem k).2⟩))
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ le_iSup (fun x :
    {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1} ↦
      ‖g (polydiscRadialPoint (fun _ ↦ s * (x.1 : ℝ)) θ)‖ₑ)
    ⟨q k, hr0.trans (hq_mem k).1.le, (hq_mem k).2⟩)

private lemma measurable_sup_diag_scaled {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : ContinuousOn g (unitPolydisc n)) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Measurable fun θ : Fin n → AddCircle (1 : ℝ) ↦
      ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖g (polydiscRadialPoint (fun _ ↦ s * r) θ)‖ₑ := by
  rw [funext (iSup_rat_eq_diag hg s hs0 hs1)]
  exact Measurable.iSup fun q ↦ ((hg.comp_continuous
    (continuous_polydiscRadialPoint (fun _ ↦ s * (q.1 : ℝ)))
    (polydiscRadialPoint_mem_unitPolydisc fun _ ↦
      ⟨mul_nonneg hs0 q.2.1, (mul_le_of_le_one_left q.2.1 hs1).trans_lt q.2.2⟩)).eNorm).measurable

/-- `diagRadialMaximalE f` is measurable on `Fin n → AddCircle (1 : ℝ)`. -/
theorem measurable_diagRadialMaximalE {p : ℝ} {n : ℕ} (f : PolydiscHardy p n) :
    Measurable (diagRadialMaximalE f) := by
  unfold diagRadialMaximalE
  simpa only [one_mul] using measurable_sup_diag_scaled f.continuousOn 1 zero_le_one le_rfl

/-- **Multidimensional diagonal Hardy–Littlewood radial maximal inequality** for all `p > 0`
and all `n : ℕ`:
$\int_{\mathbf{T}^n} (N_{\mathrm{diag}} f)^p \, dm_n \le 131072 \, \|f\|_{H^p}^p$. -/
theorem lintegral_diagRadialMaximalE_rpow_le {p : ℝ} {n : ℕ} [Fact (0 < p)]
    (f : PolydiscHardy p n) :
    ∫⁻ θ, diagRadialMaximalE f θ ^ p ∂polydiscTorusMeasure n ≤
      131072 * ENNReal.ofReal (‖f‖ ^ p) := by
  have hp : 0 < p := Fact.out
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let Ms : ℝ → (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun s θ ↦
    ⨆ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1), ‖f (polydiscRadialPoint (fun _ ↦ s * r) θ)‖ₑ
  have hMs_le : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ θ, Ms s θ ^ p ∂polydiscTorusMeasure n ≤ 131072 * ENNReal.ofReal (‖f‖ ^ p) := by
    intro s ⟨hs0, hs1⟩
    have hMs_meas := measurable_sup_diag_scaled f.continuousOn s hs0.le hs1.le
    have h1d : ∀ θ : Fin n → AddCircle (1 : ℝ),
        ∫⁻ t : AddCircle (1 : ℝ), Ms s (θ + fun _ ↦ t) ^ p ∂PolydiscHardyCore.unitCircleMeasure ≤
          131072 * ∫⁻ t : AddCircle (1 : ℝ),
            ‖f (polydiscRadialPoint (fun _ ↦ s) (θ + fun _ ↦ t))‖ₑ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure := fun θ ↦ by
      let Fθ : ℂ → ℂ := fun w ↦ f (fun i ↦ (s : ℂ) * w * PolydiscHardyCore.circleChar (θ i))
      have hmem_F : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
          (fun i ↦ (s : ℂ) * w * PolydiscHardyCore.circleChar (θ i)) ∈ unitPolydisc n :=
        fun w hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
            PolydiscHardyCore.norm_circleChar, mul_one]
          exact (mul_le_of_le_one_right hs0.le (mem_closedBall_zero_iff.mp hw)).trans_lt hs1
      have hF_diff : DifferentiableOn ℂ Fθ (Metric.ball (0 : ℂ) 1) :=
        f.differentiableOn.comp
          (differentiable_pi.mpr fun _ ↦
            ((differentiable_const _).mul differentiable_id).mul
              (differentiable_const _)).differentiableOn
          fun w hw ↦ hmem_F w (ball_subset_closedBall hw)
      have hF_cont : ContinuousOn Fθ (Metric.closedBall (0 : ℂ) 1) :=
        f.continuousOn.comp (continuous_pi fun _ ↦
          (continuous_const.mul continuous_id).mul continuous_const).continuousOn hmem_F
      have hpt_rad : ∀ (r : ℝ) (t : AddCircle (1 : ℝ)),
          f (polydiscRadialPoint (fun _ ↦ s * r) (θ + fun _ ↦ t)) =
            Fθ ((r : ℂ) * PolydiscHardyCore.circleChar t) := fun r t ↦ by
        congr 1; ext i; rw [polydiscRadialPoint_apply, Pi.add_apply,
          ← PolydiscHardyCore.circleChar_def, PolydiscHardyCore.circleChar_add]; push_cast; ring
      calc
        ∫⁻ t, Ms s (θ + fun _ ↦ t) ^ p ∂PolydiscHardyCore.unitCircleMeasure
            ≤ ∫⁻ t, PolydiscHardyMaximal.radialMaximalE Fθ t ^ p
                ∂PolydiscHardyCore.unitCircleMeasure := lintegral_mono fun t ↦
              ENNReal.rpow_le_rpow (iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ by
                rw [hpt_rad r t]
                exact PolydiscHardyMaximal.enorm_apply_le_radialMaximalE Fθ hr0 hr1 t) hp.le
        _ ≤ 131072 * ∫⁻ t, ‖Fθ (PolydiscHardyCore.circleChar t)‖ₑ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure :=
              PolydiscHardyMaximal.lintegral_radialMaximalE_rpow_le hF_diff hF_cont hp
        _ = 131072 * ∫⁻ t, ‖f (polydiscRadialPoint (fun _ ↦ s) (θ + fun _ ↦ t))‖ₑ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure := by
            congr 1; refine lintegral_congr fun t ↦ ?_
            have h1 := hpt_rad 1 t
            simpa [mul_one, Complex.ofReal_one, one_mul] using congrArg (‖·‖ₑ ^ p) h1.symm
    have hswap : ∀ {Φ : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞}, Measurable Φ →
        ∫⁻ θ, (∫⁻ t : AddCircle (1 : ℝ), Φ (θ + fun _ ↦ t) ∂PolydiscHardyCore.unitCircleMeasure)
          ∂polydiscTorusMeasure n = ∫⁻ θ, Φ θ ∂polydiscTorusMeasure n := fun {Φ} hΦ ↦ by
      have hm : AEMeasurable (Function.uncurry fun θ (t : AddCircle (1 : ℝ)) ↦ Φ (θ + fun _ ↦ t))
          ((polydiscTorusMeasure n).prod PolydiscHardyCore.unitCircleMeasure) :=
        (hΦ.comp (measurable_fst.add (measurable_pi_iff.mpr fun _ ↦ measurable_snd))).aemeasurable
      rw [lintegral_lintegral_swap hm]
      simp_rw [fun t ↦ (measurePreserving_add_polydiscTorusMeasure (fun _ ↦ t)).lintegral_comp_emb
        (Homeomorph.addRight (fun _ ↦ t)).measurableEmbedding Φ, lintegral_const, measure_univ,
        mul_one]
    have hcont_s : Continuous (fun θ : Fin n → AddCircle (1 : ℝ) ↦
        f (polydiscRadialPoint (fun _ ↦ s) θ)) :=
      f.continuousOn.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ s))
        (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ ⟨hs0.le, hs1⟩)
    have hmean_eq : ENNReal.ofReal (polydiscRadialMean p f (fun _ ↦ s)) =
        ∫⁻ θ, ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖ₑ ^ p ∂polydiscTorusMeasure n := by
      rw [polydiscRadialMean_def, ofReal_integral_eq_lintegral_ofReal
        ((hcont_s.norm.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact lintegral_congr fun θ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
    have hmean_s : ∫⁻ θ, ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖ₑ ^ p ∂polydiscTorusMeasure n ≤
        ENNReal.ofReal (‖f‖ ^ p) :=
      hmean_eq ▸ ENNReal.ofReal_le_ofReal (polydiscRadialMean_diag_le_norm_rpow f hs0.le hs1)
    calc
      ∫⁻ θ, Ms s θ ^ p ∂polydiscTorusMeasure n
          = ∫⁻ θ, ∫⁻ t, Ms s (θ + fun _ ↦ t) ^ p ∂PolydiscHardyCore.unitCircleMeasure
              ∂polydiscTorusMeasure n := (hswap (hMs_meas.pow_const p)).symm
      _ ≤ ∫⁻ θ, 131072 * ∫⁻ t, ‖f (polydiscRadialPoint (fun _ ↦ s) (θ + fun _ ↦ t))‖ₑ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure ∂polydiscTorusMeasure n := lintegral_mono h1d
      _ = 131072 * ∫⁻ θ, ‖f (polydiscRadialPoint (fun _ ↦ s) θ)‖ₑ ^ p ∂polydiscTorusMeasure n := by
            rw [lintegral_const_mul' _ _ (by simp), hswap (hcont_s.eNorm.measurable.pow_const p)]
      _ ≤ 131072 * ENNReal.ofReal (‖f‖ ^ p) := mul_le_mul_right hmean_s _
  obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two (a := (0 : ℝ)) zero_lt_one
  let s : ℕ → ℝ := fun k ↦ 1 - (1 - 0) / ((k : ℝ) + 2)
  have hs_mono : Monotone s := fun a b hab ↦ by
    have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
    have hle : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
    have hinv := inv_anti₀ ha hle
    simp only [s, sub_zero, div_eq_mul_inv, one_mul]; linarith
  have hMs_mono_base : ∀ θ, Monotone (fun k : ℕ ↦ Ms (s k) θ) := fun θ a b hab ↦
    iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ by
      have hsb := (hs_mem b).1
      rw [show s a * r = s b * ((s a / s b) * r) by rw [← mul_assoc, mul_div_cancel₀ _ hsb.ne']]
      exact le_iSup_of_le ((s a / s b) * r) (le_iSup_of_le (mul_nonneg (div_nonneg (hs_mem a).1.le
        hsb.le) hr0) (le_iSup_of_le ((mul_le_of_le_one_left hr0 ((div_le_one hsb).mpr
        (hs_mono hab))).trans_lt hr1) le_rfl))
  have hMs_mono : Monotone (fun k : ℕ ↦ fun θ ↦ Ms (s k) θ ^ p) := fun a b hab θ ↦
    ENNReal.rpow_le_rpow (hMs_mono_base θ hab) hp.le
  have hMs_sup : ∀ θ, (⨆ k : ℕ, Ms (s k) θ ^ p) = diagRadialMaximalE f θ ^ p := fun θ ↦ by
    have hbase : (⨆ k : ℕ, Ms (s k) θ) = diagRadialMaximalE f θ := le_antisymm
      (iSup_le fun k ↦ iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦
        enorm_apply_diag_le_diagRadialMaximalE f (mul_nonneg (hs_mem k).1.le hr0)
          ((mul_lt_of_lt_one_right (hs_mem k).1 hr1).trans (hs_mem k).2) θ)
      (diagRadialMaximalE_def f θ ▸ iSup_le fun r ↦ iSup_le fun hr0 ↦ iSup_le fun hr1 ↦ by
        obtain ⟨k, hk⟩ :=
          ((tendsto_order.mp (hs_tend.mono_right nhdsWithin_le_nhds)).1 r hr1).exists
        refine le_iSup_of_le k (le_iSup_of_le (r / s k) (le_iSup_of_le (div_nonneg hr0
          (hs_mem k).1.le) (le_iSup_of_le ((div_lt_one (hs_mem k).1).mpr hk) ?_)))
        rw [mul_div_cancel₀ r (hs_mem k).1.ne'])
    have ht1 : Tendsto (fun k : ℕ ↦ Ms (s k) θ ^ p) atTop (𝓝 (diagRadialMaximalE f θ ^ p)) :=
      hbase ▸ ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
        (tendsto_atTop_iSup (hMs_mono_base θ))
    have ht2 : Tendsto (fun k : ℕ ↦ Ms (s k) θ ^ p) atTop (𝓝 (⨆ k : ℕ, Ms (s k) θ ^ p)) :=
      tendsto_atTop_iSup (fun a b hab ↦ hMs_mono hab θ)
    exact tendsto_nhds_unique ht2 ht1
  rw [show (fun θ ↦ diagRadialMaximalE f θ ^ p) = fun θ ↦ ⨆ k : ℕ, Ms (s k) θ ^ p from
    funext fun θ ↦ (hMs_sup θ).symm, lintegral_iSup (fun k ↦
      (measurable_sup_diag_scaled f.continuousOn (s k) (hs_mem k).1.le
        (hs_mem k).2.le).pow_const p) hMs_mono]
  exact iSup_le fun k ↦ hMs_le (s k) (hs_mem k)

/-- Radial boundary limit predicate for `f : (Fin n → ℂ) → ℂ` at `θ : Fin n → AddCircle (1 : ℝ)`. -/
def HasRadialLimit {n : ℕ} (f : (Fin n → ℂ) → ℂ) (θ : Fin n → AddCircle (1 : ℝ))
    (L : ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] (1 : ℝ)) (𝓝 L)

theorem hasRadialLimit_iff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (θ : Fin n → AddCircle (1 : ℝ))
    (L : ℂ) :
    HasRadialLimit f θ L ↔
      Tendsto (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) :=
  Iff.rfl

private def cauchyOscND {n : ℕ} (g : (Fin n → ℂ) → ℂ) (θ : Fin n → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ⨅ m : ℕ, ⨆ (q₁ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1})
    (q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1}),
    ‖g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
      g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ

private lemma measurable_cauchyOscND {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : ContinuousOn g (unitPolydisc n)) : Measurable (cauchyOscND g) := by
  refine Measurable.iInf fun m ↦ Measurable.iSup fun q₁ ↦ Measurable.iSup fun q₂ ↦ ?_
  have hmem : ∀ q : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
      ∀ θ : Fin n → AddCircle (1 : ℝ),
        polydiscRadialPoint (fun _ ↦ (q.1 : ℝ)) θ ∈ unitPolydisc n := fun q θ ↦ by
    have : ((m : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity])
    exact polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨by linarith [q.2.1], q.2.2⟩) θ
  exact ((hg.comp_continuous (continuous_polydiscRadialPoint _) (hmem q₁)).sub
    (hg.comp_continuous (continuous_polydiscRadialPoint _) (hmem q₂))).eNorm.measurable

private lemma cauchyOscND_eq_zero_iff {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : ContinuousOn g (unitPolydisc n)) (θ : Fin n → AddCircle (1 : ℝ)) :
    cauchyOscND g θ = 0 ↔ ∃ L : ℂ, HasRadialLimit g θ L := by
  constructor
  · intro hosc
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨m, hm_top⟩ : ∃ m : ℕ,
        (⨆ (q₁ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1})
          (q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1}),
          ‖g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ) < ENNReal.ofReal (ε / 2) := by
      by_contra! hall
      have hle : ENNReal.ofReal (ε / 2) ≤ cauchyOscND g θ := le_iInf hall
      rw [hosc] at hle; exact (ENNReal.ofReal_pos.mpr (half_pos hε)).not_ge hle
    set a : ℝ := max 0 (1 - ((m : ℝ) + 2)⁻¹)
    have ha1 : a < 1 := max_lt zero_lt_one (sub_lt_self 1 (by positivity))
    have hmap : Continuous fun t : ℝ ↦ polydiscRadialPoint (fun _ ↦ t) θ :=
      continuous_pi fun i ↦ by
        have hc : Continuous fun t : ℝ ↦ (t : ℂ) * PolydiscHardyCore.circleChar (θ i) := by
          fun_prop
        simpa only [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def] using hc
    have hcont_t : ContinuousOn (fun t : ℝ ↦ g (polydiscRadialPoint (fun _ ↦ t) θ)) (Set.Ico 0 1) :=
      hg.comp hmap.continuousOn fun t ht ↦ polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ
    have hf_st : ContinuousOn (fun p : ℝ × ℝ ↦ g (polydiscRadialPoint (fun _ ↦ p.1) θ))
        (Set.Ico 0 1 ×ˢ Set.Ico 0 1) :=
      hcont_t.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hs_nd : ContinuousOn (fun p : ℝ × ℝ ↦ g (polydiscRadialPoint (fun _ ↦ p.2) θ))
        (Set.Ico 0 1 ×ˢ Set.Ico 0 1) :=
      hcont_t.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    have hcont_prod := (hf_st.sub hs_nd).norm
    refine ⟨g ∘ (fun r ↦ polydiscRadialPoint (fun _ ↦ r) θ) '' Set.Ioo a 1,
      Filter.image_mem_map (Ioo_mem_nhdsLT ha1), ?_⟩
    rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
    obtain ⟨q₁, hq₁_mem, hq₁_lim⟩ := exists_rat_seq_Ico hr₁.2
    obtain ⟨q₂, hq₂_mem, hq₂_lim⟩ := exists_rat_seq_Ico hr₂.2
    have hprod_lim : Tendsto (fun k : ℕ ↦ ((q₁ k : ℝ), (q₂ k : ℝ))) atTop
        (𝓝[Set.Ico 0 1 ×ˢ Set.Ico 0 1] (r₁, r₂)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · rw [nhds_prod_eq]; exact hq₁_lim.prodMk hq₂_lim
      · exact Eventually.of_forall fun k ↦
          ⟨⟨(le_max_left _ _).trans (hr₁.1.trans (hq₁_mem k).1).le, (hq₁_mem k).2⟩,
            ⟨(le_max_left _ _).trans (hr₂.1.trans (hq₂_mem k).1).le, (hq₂_mem k).2⟩⟩
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm]
    refine (le_of_tendsto ((hcont_prod.continuousWithinAt
        ⟨⟨(le_max_left _ _).trans hr₁.1.le, hr₁.2⟩,
          ⟨(le_max_left _ _).trans hr₂.1.le, hr₂.2⟩⟩).tendsto.comp hprod_lim)
      (Eventually.of_forall fun k ↦ ?_)).trans_lt (half_lt_self hε)
    let p₁ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1} :=
      ⟨q₁ k, (le_max_right _ _).trans_lt (hr₁.1.trans (hq₁_mem k).1), (hq₁_mem k).2⟩
    let p₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1} :=
      ⟨q₂ k, (le_max_right _ _).trans_lt (hr₂.1.trans (hq₂_mem k).1), (hq₂_mem k).2⟩
    have hle1 : ‖g (polydiscRadialPoint (fun _ ↦ (p₁.1 : ℝ)) θ) -
          g (polydiscRadialPoint (fun _ ↦ (p₂.1 : ℝ)) θ)‖ₑ ≤
        ⨆ q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
          ‖g (polydiscRadialPoint (fun _ ↦ (p₁.1 : ℝ)) θ) -
            g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ :=
      le_iSup (fun q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1} ↦
        ‖g (polydiscRadialPoint (fun _ ↦ (p₁.1 : ℝ)) θ) -
          g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ) p₂
    have hle2 : (⨆ q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
          ‖g (polydiscRadialPoint (fun _ ↦ (p₁.1 : ℝ)) θ) -
            g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ) ≤
        ⨆ q₁ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
        ⨆ q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
          ‖g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ :=
      le_iSup (fun q₁ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1} ↦
        ⨆ q₂ : {q : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < q ∧ (q : ℝ) < 1},
          ‖g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ) p₁
    have hlt := (hle1.trans hle2).trans_lt hm_top
    rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at hlt
    exact hlt.le
  · rintro ⟨L, hL⟩
    refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    obtain ⟨a, ha1, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (1 : ℝ))).mp
      (Metric.tendsto_nhds.mp hL (ε / 2) (half_pos hε))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
    have hm' : a < 1 - ((m : ℝ) + 2)⁻¹ := by
      have : ((m : ℝ) + 2)⁻¹ ≤ 1 / ((m : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      linarith
    refine iInf_le_of_le m (iSup_le fun q₁ ↦ iSup_le fun q₂ ↦ ?_)
    rw [← ofReal_norm, ← dist_eq_norm, zero_add, ← ENNReal.ofReal_coe_nnreal]
    have hq₁ : dist (g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)) L < (ε : ℝ) / 2 :=
      ha ⟨hm'.trans q₁.2.1, q₁.2.2⟩
    have hq₂ : dist (g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) L < (ε : ℝ) / 2 :=
      ha ⟨hm'.trans q₂.2.1, q₂.2.2⟩
    have htri := dist_triangle_right (g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ))
      (g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) L
    have hsum_lt : dist (g (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)) L +
        dist (g (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) L < (ε : ℝ) := by linarith
    exact ENNReal.ofReal_le_ofReal (htri.trans_lt hsum_lt).le

private lemma ae_exists_hasRadialLimit_1d_of_one_le {p : ℝ} [Fact (0 < p)] [Fact (1 ≤ p)]
    (f : PolydiscHardy p 1) :
    ∀ᵐ θ ∂polydiscTorusMeasure 1, ∃ L : ℂ, HasRadialLimit f θ L := by
  have hp : 0 < p := Fact.out
  let g : Complex.DiskHardySpace p := ⟨f⟩
  have hpoly_lim : ∀ q ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)),
      ∀ θ : Fin 1 → AddCircle (1 : ℝ), ∃ L : ℂ, HasRadialLimit q.toPolydisc θ L := fun q hq θ ↦ by
    induction hq using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      refine ⟨PolydiscHardyCore.circleChar (θ 0) ^ k, ?_⟩
      have hc : Continuous fun r : ℝ ↦ ((r : ℂ) * PolydiscHardyCore.circleChar (θ 0)) ^ k := by
        fun_prop
      have hlim : Tendsto (fun r : ℝ ↦ ((r : ℂ) * PolydiscHardyCore.circleChar (θ 0)) ^ k)
          (𝓝[<] (1 : ℝ)) (𝓝 (PolydiscHardyCore.circleChar (θ 0) ^ k)) := by
        simpa [Complex.ofReal_one, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hpt : polydiscRadialPoint (fun _ ↦ r) θ =
          fun _ : Fin 1 ↦ (r : ℂ) * PolydiscHardyCore.circleChar (θ 0) :=
        funext fun i ↦ by
          rw [Fin.eq_zero i, polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      rw [hpt]
      exact (Complex.DiskHardySpace.monomial_apply_of_mem k (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2)).symm
    | zero =>
      refine ⟨0, ?_⟩
      have h0 : (0 : Complex.DiskHardySpace p).toPolydisc = 0 := rfl
      rw [h0]; simp [HasRadialLimit]
    | add _ _ _ _ ihx ihy =>
      rcases ihx with ⟨Lx, hLx⟩; rcases ihy with ⟨Ly, hLy⟩; exact ⟨Lx + Ly, hLx.add hLy⟩
    | smul c _ _ ihx =>
      rcases ihx with ⟨Lx, hLx⟩; exact ⟨c * Lx, tendsto_const_nhds.mul hLx⟩
  have hmeas_zero : ∀ k : ℕ, polydiscTorusMeasure 1
      {θ : Fin 1 → AddCircle (1 : ℝ) | ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≤ cauchyOscND f θ} = 0 := by
    intro k
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add]
    set η : ℝ := ((k : ℝ) + 1)⁻¹
    have hη : 0 < η := inv_pos.mpr (by positivity)
    set ε0 : ℝ := (δ / (131072 * (2 / η) ^ p + 1)) ^ (1 / p)
    obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
      (Complex.DiskHardySpace.dense_span_monomial p g) ε0
      (Real.rpow_pos_of_pos (div_pos hδ (by positivity)) _)
    have hnorm_lt : ‖f - q.toPolydisc‖ < ε0 := by
      have hsub : (g - q).toPolydisc = f - q.toPolydisc := PolydiscHardy.ext fun _ _ ↦ rfl
      rwa [dist_eq_norm, Complex.DiskHardySpace.norm_eq_toPolydisc, hsub] at hq_dist
    have hosc_le : ∀ θ : Fin 1 → AddCircle (1 : ℝ),
        cauchyOscND f θ ≤ 2 * diagRadialMaximalE (f - q.toPolydisc) θ := fun θ ↦ by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨Lq, hLq⟩ := hpoly_lim q hq_mem θ
      obtain ⟨a, ha1, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (1 : ℝ))).mp
        (Metric.tendsto_nhds.mp hLq (ε / 2) (half_pos hε))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha1)
      have hm' : a < 1 - ((m : ℝ) + 2)⁻¹ := by
        have : ((m : ℝ) + 2)⁻¹ ≤ 1 / ((m : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
        linarith
      refine iInf_le_of_le m (iSup_le fun q₁ ↦ iSup_le fun q₂ ↦ ?_)
      have hq0 : ∀ x : {x : ℚ // 1 - ((m : ℝ) + 2)⁻¹ < x ∧ (x : ℝ) < 1}, 0 ≤ (x.1 : ℝ) := fun x ↦
        (sub_nonneg.mpr
          (inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity]))).trans
          x.2.1.le
      have htri_q : ‖q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
          q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ ≤ (ε : ℝ≥0∞) := by
        rw [← ofReal_norm, ← dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
        have hq₁ : dist (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)) Lq <
            (ε : ℝ) / 2 := ha ⟨hm'.trans q₁.2.1, q₁.2.2⟩
        have hq₂ : dist (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) Lq <
            (ε : ℝ) / 2 := ha ⟨hm'.trans q₂.2.1, q₂.2.2⟩
        have htri := dist_triangle_right (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ))
          (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) Lq
        have hsum_lt : dist (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)) Lq +
            dist (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) Lq < (ε : ℝ) := by
          linarith
        exact ENNReal.ofReal_le_ofReal (htri.trans_lt hsum_lt).le
      have hsub1 : f (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
          f (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ) =
          ((f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            (f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) +
          (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) := by
        simp only [PolydiscHardy.sub_apply]; ring
      rw [hsub1]
      calc ‖((f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            (f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)) +
            (q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ) -
            q.toPolydisc (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ))‖ₑ
          ≤ (‖(f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)‖ₑ +
              ‖(f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ) +
            (ε : ℝ≥0∞) := (eNorm_add_le _ _).trans (add_le_add eNorm_sub_le htri_q)
        _ ≤ 2 * diagRadialMaximalE (f - q.toPolydisc) θ + (ε : ℝ≥0∞) := by
              gcongr
              calc ‖(f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₁.1 : ℝ)) θ)‖ₑ +
                    ‖(f - q.toPolydisc) (polydiscRadialPoint (fun _ ↦ (q₂.1 : ℝ)) θ)‖ₑ
                  ≤ diagRadialMaximalE (f - q.toPolydisc) θ +
                      diagRadialMaximalE (f - q.toPolydisc) θ := add_le_add
                    (enorm_apply_diag_le_diagRadialMaximalE _ (hq0 q₁) q₁.2.2 θ)
                    (enorm_apply_diag_le_diagRadialMaximalE _ (hq0 q₂) q₂.2.2 θ)
                _ = 2 * diagRadialMaximalE (f - q.toPolydisc) θ := (two_mul _).symm
    have hsub : {θ | ENNReal.ofReal η ≤ cauchyOscND f θ} ⊆
        {θ | ENNReal.ofReal (η / 2) ^ p ≤ diagRadialMaximalE (f - q.toPolydisc) θ ^ p} :=
      fun θ hθ ↦ ENNReal.rpow_le_rpow (by
        rw [show ENNReal.ofReal (η / 2) = ENNReal.ofReal η / 2 by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul hη.le, ENNReal.ofReal_inv_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat, div_eq_mul_inv]]
        exact ENNReal.div_le_of_le_mul' (by simpa [mul_comm] using hθ.trans (hosc_le θ))) hp.le
    have hpos_pow : 0 < ENNReal.ofReal (η / 2) ^ p :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hη)) ENNReal.ofReal_ne_top
    have hmeas_le : polydiscTorusMeasure 1
        {θ | ENNReal.ofReal (η / 2) ^ p ≤ diagRadialMaximalE (f - q.toPolydisc) θ ^ p} ≤
        (ENNReal.ofReal (η / 2) ^ p)⁻¹ * (131072 * ENNReal.ofReal (‖f - q.toPolydisc‖ ^ p)) := by
      rw [← ENNReal.div_eq_inv_mul]
      refine (ENNReal.le_div_iff_mul_le (Or.inl hpos_pow.ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))).mpr ?_
      rw [mul_comm]
      exact (mul_meas_ge_le_lintegral₀
        ((measurable_diagRadialMaximalE (f - q.toPolydisc)).pow_const p).aemeasurable
        (ENNReal.ofReal (η / 2) ^ p)).trans
        (lintegral_diagRadialMaximalE_rpow_le (f - q.toPolydisc))
    refine ((measure_mono hsub).trans hmeas_le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (half_pos hη).le hp.le,
      ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (half_pos hη) p),
      ← Real.inv_rpow (half_pos hη).le, inv_div, ← ENNReal.ofReal_ofNat 131072,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hε0p : ε0 ^ p = (δ : ℝ) / (131072 * (2 / η) ^ p + 1) := by
      dsimp [ε0]; rw [← Real.rpow_mul (div_pos (NNReal.coe_pos.mpr hδ) (by positivity)).le,
        one_div_mul_cancel hp.ne', Real.rpow_one]
    calc (2 / η) ^ p * (131072 * ‖f - q.toPolydisc‖ ^ p)
        ≤ (2 / η) ^ p * (131072 * ((δ : ℝ) / (131072 * (2 / η) ^ p + 1))) := by
          gcongr
          exact (Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) hnorm_lt.le hp.le).trans_eq hε0p
      _ = (δ : ℝ) * ((131072 * (2 / η) ^ p) / (131072 * (2 / η) ^ p + 1)) := by ring
      _ ≤ (δ : ℝ) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = (δ : ℝ) := mul_one (δ : ℝ)
  have hae_k : ∀ k : ℕ, ∀ᵐ θ ∂polydiscTorusMeasure 1,
      cauchyOscND f θ < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    simpa [ae_iff, not_lt] using hmeas_zero k
  have hae_zero : ∀ᵐ θ ∂polydiscTorusMeasure 1, cauchyOscND f θ = 0 :=
    (ae_all_iff.mpr hae_k).mono fun θ hθ ↦
      le_zero_iff.mp <| ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
        exact (hθ k).le.trans (ENNReal.ofReal_le_ofReal (by rw [← one_div]; exact hk.le))
  exact hae_zero.mono fun θ hθ ↦ (cauchyOscND_eq_zero_iff f.continuousOn θ).mp hθ

open Complex in
private lemma riesz_dilate_step_1d {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1)
    {z₀ : ℂ} (_hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hfz₀ : f (fun _ ↦ z₀) ≠ 0)
    {ρ : ℝ} (hρ0 : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    let _h2p : Fact (0 < 2 * p) := ⟨by linarith [(Fact.out : 0 < p)]⟩
    ∃ h₁ h₂ : PolydiscHardy (2 * p) 1,
      ‖h₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖h₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f (fun _ ↦ (ρ : ℂ) * z) = h₁ (fun _ ↦ z) * h₂ (fun _ ↦ z) := by
  have hp0 : 0 < p := Fact.out
  have h2p_pos : 0 < 2 * p := by positivity
  have : Fact (0 < 2 * p) := ⟨h2p_pos⟩
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z₀) hρ0
  let f1D : ℂ → ℂ := fun w ↦ f (fun _ ↦ w)
  have hf1D_diff : DifferentiableOn ℂ f1D (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
  have hmean_1d : ∀ {q : ℝ} (g : (Fin 1 → ℂ) → ℂ) (r : ℝ),
      polydiscRadialMean q g (fun _ ↦ r) =
        ∫ θ : AddCircle (1 : ℝ), ‖g (fun _ ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure := fun {q} g r ↦ by
    rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
    congr 1; funext θ; congr 1; congr 1
    exact congrArg g (funext fun i ↦ by
      fin_cases i; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def])
  have hFn_bh : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (fun z ↦ f1D ((ρ : ℂ) * z)) := by
    refine isBoundedHolomorphicOn_iff.mpr ⟨hf1D_diff.comp
      ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact (mul_le_of_le_one_right hρ_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hρ1,
      (2 / (1 - ρ)) ^ (1 / p) * ‖f‖,
      mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hρ1).le) _)
        (PolydiscHardy.norm_nonneg f), fun z hz ↦ ?_⟩
    have hρz : ‖(ρ : ℂ) * z‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact mul_le_of_le_one_right hρ_pos.le (mem_ball_zero_iff.mp hz).le
    have hpt := PolydiscHardy.norm_apply_le f (z := fun _ ↦ (ρ : ℂ) * z)
      (mem_unitPolydisc_iff.mpr fun _ ↦ hρz.trans_lt hρ1)
    simp only [Fin.prod_univ_one] at hpt
    have hpos1 : 0 < 1 - ‖(ρ : ℂ) * z‖ := sub_pos.mpr (hρz.trans_lt hρ1)
    exact hpt.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (div_nonneg (by positivity) hpos1.le)
      (div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hρ1) (by linarith))
      (by positivity)) (PolydiscHardy.norm_nonneg f))
  let Fn := toHInftyBanachAlg hFn_bh
  have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
    have hw : z₀ / (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact (div_lt_one hρ_pos).mpr hρ0
    have hev : Fn.1 ⟨z₀ / (ρ : ℂ), hw⟩ = 0 := by rw [h0]; rfl
    rw [coe_toHInftyBanachAlg_apply,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')] at hev
    exact hfz₀ hev
  obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
  have hBn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Bn).1
  have hGn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
  have hcc : ∀ t : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) :=
    fun t ↦ by rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  have hGn_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫ θ, ‖bcfZeroExtend Gn.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := fun r hr ↦ by
    have hvol_eq :
        (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
      rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
        ENNReal.ofReal_one, one_smul]
    have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
    have hae_G := fatouRadialLimitProperty Gn
    rw [hvol_eq] at hae_B hae_G
    obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two hr.2
    let sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
    have hae_lim : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure, Tendsto (fun k ↦
        ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ p) atTop
        (𝓝 (‖f1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ p)) := by
      filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
      have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
      have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
      have hFn_cont : ContinuousAt (fun z : ℂ ↦ f1D ((ρ : ℂ) * z)) (AddCircle.toCircle t : ℂ) :=
        (hf1D_diff.differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Circle.norm_coe, mul_one]; exact hρ1))).continuousAt.comp
          (continuous_const.mul continuous_id).continuousAt
      have htF := (continuous_norm.tendsto _).comp
        ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp hs_tend)
      have hprod' : Tendsto
          (fun k ↦ ‖bcfZeroExtend Fn.1 ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
        have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hr.1.trans (hs_mem k).1.le), Circle.norm_coe, mul_one]
          exact (hs_mem k).2
        dsimp only [Function.comp_def]
        rw [← norm_mul, bcfZeroExtend_of_mem Bn.1 hm, bcfZeroExtend_of_mem Gn.1 hm,
          bcfZeroExtend_of_mem Fn.1 hm, hFn_eq]; rfl
      have hLG_eq : ‖LG‖ = ‖f1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ := by
        rw [hcc]; exact tendsto_nhds_unique hprod' htF
      have htG_norm : Tendsto (fun k : ℕ ↦
          ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar t)‖) atTop
          (𝓝 ‖f1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖) := by
        simpa [Function.comp_def, ← hcc, hLG_eq, sSeq] using htG'
      exact ((Real.continuous_rpow_const hp0.le).tendsto _).comp htG_norm
    have hdct : Tendsto (fun k ↦
        ∫ θ, ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) atTop
        (𝓝 (∫ θ, ‖f1D ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p)
        (fun k ↦ (((hGn_diff.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
            rw [Metric.mem_ball, dist_zero_right, Pi.mul_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hr.1.trans (hs_mem k).1.le),
              PolydiscHardyCore.norm_circleChar, mul_one]; exact (hs_mem k).2).norm).rpow_const
          fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
          exact Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_bcfZeroExtend_le_norm Gn _) hp0.le)
        hae_lim
    refine (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
      PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hGn_diff hp0
        hr.1 (hs_mem k).1.le (hs_mem k).2)).trans ?_
    rw [← hmean_1d f ρ]; exact polydiscRadialMean_diag_le_norm_rpow f hρ_pos.le hρ1
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨g_sq, hg_sq_diff, hg_sq_eq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc
    isOpen_ball hGn_diff (by
      rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem Gn.1 hz] at hz0; exact hGn_nz ⟨z, hz⟩ hz0)
    two_ne_zero
  have h_mean_sq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫ θ, ‖g_sq ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := fun r hr ↦ by
    have heq : (fun θ ↦ ‖g_sq ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)) =
        fun θ ↦ ‖bcfZeroExtend Gn.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p :=
      funext fun θ ↦ by
        have hm : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
        have hsub := hg_sq_eq hm
        rw [← hsub, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (_root_.norm_nonneg _),
          Nat.cast_ofNat]
    rw [heq]; exact hGn_mean r hr
  have h_mean_Bsq : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫ θ, ‖bcfZeroExtend Bn.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
          g_sq ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := fun r hr ↦ by
    have hm : ∀ θ, (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
    refine (integral_mono
      ((((hBn_diff.mul hg_sq_diff).continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hm).norm.rpow_const
        fun _ ↦ Or.inr h2p_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hg_sq_diff.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hm).norm.rpow_const
        fun _ ↦ Or.inr h2p_pos.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun θ ↦ by
        dsimp only [Function.comp_def]; rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
        exact Real.rpow_le_rpow (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _))
          (mul_le_of_le_one_left (_root_.norm_nonneg _)
            ((norm_bcfZeroExtend_le_norm Bn _).trans hBn_bl.isInnerElement.norm_le_one))
          h2p_pos.le).trans (h_mean_sq r hr)
  have hmk_h : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        ∫ θ, ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
          ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p) →
      ∃ h : PolydiscHardy (2 * p) 1,
        (∀ z ∈ Metric.ball (0 : ℂ) 1, h (fun _ ↦ z) = g z) ∧ ‖h‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) :=
    fun g hg hb ↦ by
      let G : (Fin 1 → ℂ) → ℂ := fun z ↦ g (z 0)
      have hG_diff : DifferentiableOn ℂ G (unitPolydisc 1) :=
        hg.comp (differentiable_apply 0).differentiableOn fun z hz ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
      have hG_bd : SatisfiesPolydiscHardyBound (2 * p) 1 G :=
        (satisfiesPolydiscHardyBound_iff_diag h2p_pos 1 hG_diff).mpr ⟨‖f‖ ^ p, fun t ht ↦ by
          rw [hmean_1d]; exact hb t ht⟩
      let h := PolydiscHardy.mkOfDifferentiableOn G hG_diff hG_bd
      have hv : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (fun _ ↦ z) = g z := fun z hz ↦
        PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hG_diff hG_bd
          (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz)
      refine ⟨h, hv, norm_le_of_forall_diag_radialMean_le h
        (Real.rpow_nonneg (PolydiscHardy.norm_nonneg f) _) fun r hr ↦ ?_⟩
      rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg f), show (1 / 2 : ℝ) * (2 * p) = p by ring,
        hmean_1d]
      exact (le_of_eq (by congr 1; funext θ; rw [hv _ (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2)])).trans (hb r hr)
  obtain ⟨h₁, hh₁_val, hh₁_norm⟩ :=
    hmk_h (fun z ↦ bcfZeroExtend Bn.1 z * g_sq z) (hBn_diff.mul hg_sq_diff) h_mean_Bsq
  obtain ⟨h₂, hh₂_val, hh₂_norm⟩ := hmk_h g_sq hg_sq_diff h_mean_sq
  refine ⟨h₁, h₂, hh₁_norm, hh₂_norm, fun z hz ↦ ?_⟩
  have hsq := hg_sq_eq hz; dsimp only at hsq
  rw [hh₁_val z hz, hh₂_val z hz, mul_assoc, ← sq, hsq,
    bcfZeroExtend_of_mem Bn.1 hz, bcfZeroExtend_of_mem Gn.1 hz]
  have hmul : (Fn.1 ⟨z, hz⟩ : ℂ) = Bn.1 ⟨z, hz⟩ * Gn.1 ⟨z, hz⟩ := by rw [hFn_eq]; rfl
  rw [← hmul, coe_toHInftyBanachAlg_apply]

private lemma exists_riesz_sqrt_factorization_1d {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 1) (hf0 : f ≠ 0) :
    ∃ u₁ u₂ : PolydiscHardy (2 * p) 1, ∀ z ∈ unitPolydisc 1, f z = u₁ z * u₂ z := by
  have hp0 : 0 < p := Fact.out
  have h2p_pos : 0 < 2 * p := by positivity
  have : Fact (0 < 2 * p) := ⟨h2p_pos⟩
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let f1D : ℂ → ℂ := fun w ↦ f (fun _ ↦ w)
  have hf1D_diff : DifferentiableOn ℂ f1D (Metric.ball (0 : ℂ) 1) :=
    f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
  have hf1D_le : ∀ (g : PolydiscHardy (2 * p) 1), ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖g (fun _ ↦ w)‖ ≤ (2 / (1 - ‖w‖)) ^ (1 / (2 * p)) * ‖g‖ := fun g w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hpt := PolydiscHardy.norm_apply_le g (z := fun _ ↦ w)
      (mem_unitPolydisc_iff.mpr fun _ ↦ hw1)
    simp only [Fin.prod_univ_one] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (div_nonneg (by positivity) (sub_pos.mpr hw1).le)
      (div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hw1) le_rfl)
      (by positivity)) (PolydiscHardy.norm_nonneg g))
  obtain ⟨z₀, hz₀, hfz₀⟩ : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, f1D z₀ ≠ 0 := by
    by_contra! hall; apply hf0; apply PolydiscHardy.ext; intro z hz
    simpa [f1D, show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl] using
      hall (z 0) (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
  obtain ⟨hρ_mem, hρ_tend⟩ := tendsto_one_sub_div_add_two (mem_ball_zero_iff.mp hz₀)
  set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
  have hstep : ∀ n : ℕ, ∃ h₁ h₂ : PolydiscHardy (2 * p) 1,
      ‖h₁‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧ ‖h₂‖ ≤ ‖f‖ ^ (1 / 2 : ℝ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f1D ((ρ n : ℂ) * z) = h₁ (fun _ ↦ z) * h₂ (fun _ ↦ z) :=
    fun n ↦ riesz_dilate_step_1d f hz₀ hfz₀ (hρ_mem n).1 (hρ_mem n).2
  choose h₁ h₂ hh₁_norm hh₂_norm hh_prod using hstep
  have hlb : ∀ H : ℕ → PolydiscHardy (2 * p) 1, (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) →
      TauCeti.IsLocallyBoundedOn (fun n z ↦ H n (fun _ ↦ z)) (Metric.ball (0 : ℂ) 1) :=
    fun H hH ↦ by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
      refine ⟨(2 / (1 - ‖w₀‖)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ), fun n z hz ↦ ?_⟩
      have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
      exact (hf1D_le (H n) z (hK hz)).trans (mul_le_mul (Real.rpow_le_rpow
        (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))).le)
        (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hw₀_lt) (by linarith))
        (by positivity)) (hH n) (PolydiscHardy.norm_nonneg _)
        (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hw₀_lt).le) _))
  have hdiff1D : ∀ H : ℕ → PolydiscHardy (2 * p) 1, ∀ n : ℕ,
      DifferentiableOn ℂ (fun z : ℂ ↦ H n (fun _ ↦ z)) (Metric.ball (0 : ℂ) 1) := fun H n ↦
    (H n).differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
  obtain ⟨φ₁, g₁, hφ₁, hg₁_diff, hg₁_lim⟩ :=
    TauCeti.montel isOpen_ball (hdiff1D h₁) (hlb h₁ hh₁_norm)
  obtain ⟨φ₂, g₂, hφ₂, hg₂_diff, hg₂_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ hdiff1D h₂ (φ₁ n)) ((hlb h₂ hh₂_norm).comp φ₁)
  have hg₁_lim' : TendstoLocallyUniformlyOn (fun n z ↦ h₁ (φ₁ (φ₂ n)) (fun _ ↦ z)) g₁ atTop
      (Metric.ball (0 : ℂ) 1) := fun u hu x hx ↦
    let ⟨t, ht, hev⟩ := hg₁_lim u hu x hx; ⟨t, ht, hφ₂.tendsto_atTop.eventually hev⟩
  have hmk_lim : ∀ (H : ℕ → PolydiscHardy (2 * p) 1) (g : ℂ → ℂ),
      (∀ n, ‖H n‖ ≤ ‖f‖ ^ (1 / 2 : ℝ)) → DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
      TendstoLocallyUniformlyOn (fun n z ↦ H n (fun _ ↦ z)) g atTop (Metric.ball (0 : ℂ) 1) →
      ∃ u : PolydiscHardy (2 * p) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1, u (fun _ ↦ z) = g z :=
    fun H g hH hg_diff hg_lim ↦ by
      let G : (Fin 1 → ℂ) → ℂ := fun z ↦ g (z 0)
      have hG_diff : DifferentiableOn ℂ G (unitPolydisc 1) :=
        hg_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
      have hG_bd : SatisfiesPolydiscHardyBound (2 * p) 1 G :=
        (satisfiesPolydiscHardyBound_iff_diag h2p_pos 1 hG_diff).mpr ⟨‖f‖ ^ p, fun r hr ↦ by
          set B : ℝ := ((2 / (1 - r)) ^ (1 / (2 * p)) * ‖f‖ ^ (1 / 2 : ℝ)) ^ (2 * p)
          have hm : ∀ θ : AddCircle (1 : ℝ),
              (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
          have hdct := tendsto_integral_of_dominated_convergence
            (μ := PolydiscHardyCore.unitCircleMeasure) (fun _ ↦ B)
            (fun n ↦ ((((hdiff1D H n).continuousOn.comp_continuous
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hm).norm).rpow_const
              fun _ ↦ Or.inr h2p_pos.le).aestronglyMeasurable)
            (integrable_const B) (fun n ↦ Eventually.of_forall fun θ ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
              have h1 := hf1D_le (H n) _ (hm θ)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                PolydiscHardyCore.norm_circleChar, mul_one] at h1
              exact Real.rpow_le_rpow (_root_.norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left
                (hH n) (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hr.2).le) _)))
                h2p_pos.le)
            (Eventually.of_forall fun θ ↦ ((Real.continuous_rpow_const h2p_pos.le).tendsto _).comp
              (hg_lim.tendsto_at (hm θ)).norm)
          have hlim_eq : ∫ θ : AddCircle (1 : ℝ),
              ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
                ∂PolydiscHardyCore.unitCircleMeasure =
              polydiscRadialMean (2 * p) G (fun _ ↦ r) := by
            rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
            refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
            dsimp [G]; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
          rw [← hlim_eq]
          refine le_of_tendsto hdct (Eventually.of_forall fun n ↦ ?_)
          have hn_eq : ∫ θ : AddCircle (1 : ℝ),
              ‖H n (fun _ ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
                ∂PolydiscHardyCore.unitCircleMeasure =
              polydiscRadialMean (2 * p) (H n) (fun _ ↦ r) := by
            rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
            have hpt : ∀ θ : AddCircle (1 : ℝ),
                polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ θ) =
                  fun _ : Fin 1 ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ := fun θ ↦
              funext fun i ↦ by
                rw [Fin.eq_zero i, polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
            simp_rw [hpt]
          have hle_hn : ∫ θ : AddCircle (1 : ℝ),
              ‖H n (fun _ ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 * p)
                ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := by
            rw [hn_eq]
            exact (polydiscRadialMean_diag_le_norm_rpow (H n) hr.1 hr.2).trans <|
              (Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) (hH n) h2p_pos.le).trans_eq <| by
                rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg f),
                  show (1 / 2 : ℝ) * (2 * p) = p by ring]
          exact hle_hn.trans_eq' (by rfl)⟩
      exact ⟨PolydiscHardy.mkOfDifferentiableOn G hG_diff hG_bd, fun z hz ↦
        PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hG_diff hG_bd
          (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz)⟩
  obtain ⟨u₁, hu₁⟩ := hmk_lim (fun n ↦ h₁ (φ₁ (φ₂ n))) g₁ (fun _ ↦ hh₁_norm _) hg₁_diff hg₁_lim'
  obtain ⟨u₂, hu₂⟩ := hmk_lim (fun n ↦ h₂ (φ₁ (φ₂ n))) g₂ (fun _ ↦ hh₂_norm _) hg₂_diff hg₂_lim
  refine ⟨u₁, u₂, fun z hz ↦ ?_⟩
  have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
  rw [show z = fun _ : Fin 1 ↦ z 0 from funext fun i ↦ by fin_cases i; rfl, hu₁ _ hz0, hu₂ _ hz0]
  have hc : ContinuousAt (fun t : ℝ ↦ f1D ((t : ℂ) * z 0)) 1 :=
    (hf1D_diff.differentiableAt (isOpen_ball.mem_nhds hz0)).continuousAt.comp_of_eq
      (Continuous.continuousAt (by fun_prop)) (one_mul (z 0))
  have hl : Tendsto (fun n ↦ f1D ((ρ (φ₁ (φ₂ n)) : ℂ) * z 0)) atTop (𝓝 (f fun _ ↦ z 0)) := by
    simpa [f1D, Function.comp_def, Complex.ofReal_one, one_mul] using
      hc.tendsto.comp ((hρ_tend.mono_right nhdsWithin_le_nhds).comp
        (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop))
  exact tendsto_nhds_unique (hl.congr fun n ↦ hh_prod _ (z 0) hz0)
    ((hg₁_lim'.tendsto_at hz0).mul (hg₂_lim.tendsto_at hz0))

private lemma ae_exists_hasRadialLimit_1d_aux :
    ∀ (k : ℕ) {p : ℝ}, Fact (0 < p) → ∀ f : PolydiscHardy p 1, 1 ≤ (2 : ℝ) ^ k * p →
      ∀ᵐ θ ∂polydiscTorusMeasure 1, ∃ L : ℂ, HasRadialLimit f θ L := by
  intro k
  induction k with
  | zero =>
    intro p _ f hk
    have hp1 : Fact (1 ≤ p) := ⟨by simpa using hk⟩
    exact ae_exists_hasRadialLimit_1d_of_one_le f
  | succ k ih =>
    intro p hp f hk
    have hp0 : 0 < p := hp.out
    by_cases hf0 : f = 0
    · subst hf0; exact Eventually.of_forall fun _ ↦ ⟨0, by simp [HasRadialLimit]⟩
    · have h2p_pos : Fact (0 < 2 * p) := ⟨by positivity⟩
      obtain ⟨u₁, u₂, hu⟩ := exists_riesz_sqrt_factorization_1d f hf0
      filter_upwards [ih h2p_pos u₁ (by simpa [pow_succ, mul_assoc] using hk),
        ih h2p_pos u₂ (by simpa [pow_succ, mul_assoc] using hk)] with θ ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩
      refine ⟨L₁ * L₂, (hL₁.mul hL₂).congr' ?_⟩
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact (hu (polydiscRadialPoint (fun _ ↦ r) θ)
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)).symm

private lemma ae_exists_hasRadialLimit_1d {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ∀ᵐ θ ∂polydiscTorusMeasure 1, ∃ L : ℂ, HasRadialLimit f θ L := by
  have hp : 0 < p := Fact.out
  obtain ⟨n, hn⟩ := exists_nat_gt p⁻¹
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      _ = (2 : ℝ) ^ n := by push_cast; rfl
  exact ae_exists_hasRadialLimit_1d_aux n inferInstance f
    ((inv_le_iff_one_le_mul₀ hp).mp (hn.le.trans hn2))

private lemma ae_exists_hasRadialLimit {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n) :
    ∀ᵐ θ ∂polydiscTorusMeasure n, ∃ L : ℂ, HasRadialLimit f θ L := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · exact Eventually.of_forall fun θ ↦ ⟨f 0, by
      rw [HasRadialLimit, show (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ)) = fun _ ↦ f 0
        from funext fun r ↦ by rw [Subsingleton.elim (polydiscRadialPoint (fun _ ↦ r) θ) 0]]
      exact tendsto_const_nhds⟩
  · have hp : 0 < p := Fact.out
    have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hM_fin : ∀ᵐ θ ∂polydiscTorusMeasure n,
        ∫⁻ t : AddCircle (1 : ℝ), diagRadialMaximalE f (θ + fun _ ↦ t) ^ p
          ∂PolydiscHardyCore.unitCircleMeasure < ⊤ := by
      have hmeas : AEMeasurable (Function.uncurry fun θ (t : AddCircle (1 : ℝ)) ↦
          diagRadialMaximalE f (θ + fun _ ↦ t) ^ p)
          ((polydiscTorusMeasure n).prod PolydiscHardyCore.unitCircleMeasure) :=
        (((measurable_diagRadialMaximalE f).comp
          (measurable_fst.add (measurable_pi_iff.mpr fun _ ↦ measurable_snd))).pow_const
          p).aemeasurable
      have htot : ∫⁻ θ, (∫⁻ t : AddCircle (1 : ℝ), diagRadialMaximalE f (θ + fun _ ↦ t) ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure n < ⊤ := by
        rw [lintegral_lintegral_swap hmeas]
        simp_rw [fun t ↦ (measurePreserving_add_polydiscTorusMeasure (fun _ ↦ t)).lintegral_comp_emb
          (Homeomorph.addRight (fun _ ↦ t)).measurableEmbedding
          (fun θ ↦ diagRadialMaximalE f θ ^ p), lintegral_const, measure_univ, mul_one]
        exact (lintegral_diagRadialMaximalE_rpow_le f).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      exact ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas) htot.ne
    have hset_meas : MeasurableSet {ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0} :=
      measurable_cauchyOscND f.continuousOn (measurableSet_singleton 0).compl
    have hind_meas : AEMeasurable (Function.uncurry fun θ (t : AddCircle (1 : ℝ)) ↦
        ({ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0}).indicator
          (1 : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞) (θ + fun _ ↦ t))
        ((polydiscTorusMeasure n).prod PolydiscHardyCore.unitCircleMeasure) :=
      ((measurable_one.indicator hset_meas).comp
        (measurable_fst.add (measurable_pi_iff.mpr fun _ ↦ measurable_snd))).aemeasurable
    have hslice_zero : ∀ᵐ θ ∂polydiscTorusMeasure n,
        ∫⁻ t : AddCircle (1 : ℝ),
          ({ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0}).indicator
            (1 : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞) (θ + fun _ ↦ t)
          ∂PolydiscHardyCore.unitCircleMeasure = 0 := hM_fin.mono fun θ hθ ↦ by
      let gθ : (Fin 1 → ℂ) → ℂ := fun z ↦ f (fun i ↦ z 0 * PolydiscHardyCore.circleChar (θ i))
      have hgθ_diff : DifferentiableOn ℂ gθ (unitPolydisc 1) :=
        f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦
          (differentiable_apply 0).mul (differentiable_const _)).differentiableOn
          fun z hz ↦ mem_unitPolydisc_iff.mpr fun _ ↦ by
            rw [norm_mul, PolydiscHardyCore.norm_circleChar, mul_one]
            exact mem_unitPolydisc_iff.mp hz 0
      have hgθ_bd : SatisfiesPolydiscHardyBound p 1 gθ :=
        (satisfiesPolydiscHardyBound_iff_diag hp 1 hgθ_diff).mpr
          ⟨(∫⁻ t : AddCircle (1 : ℝ), diagRadialMaximalE f (θ + fun _ ↦ t) ^ p
            ∂PolydiscHardyCore.unitCircleMeasure).toReal, fun r hr ↦ by
            rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
            have hmap_t : Continuous fun t : AddCircle (1 : ℝ) ↦
                polydiscRadialPoint (d := 1) (fun _ ↦ r) (fun _ ↦ t) :=
              continuous_pi fun _ ↦ by
                have hc : Continuous fun t : AddCircle (1 : ℝ) ↦
                    (r : ℂ) * PolydiscHardyCore.circleChar t :=
                  continuous_const.mul PolydiscHardyCore.continuous_circleChar
                simpa only [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def] using hc
            have hcont : Continuous (fun t : AddCircle (1 : ℝ) ↦
                ‖gθ (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ t))‖ ^ p) :=
              ((hgθ_diff.continuousOn.comp_continuous hmap_t
                (fun t ↦ polydiscRadialPoint_mem_unitPolydisc
                  (fun _ ↦ hr) (fun _ ↦ t))).norm).rpow_const
                fun _ ↦ Or.inr hp.le
            refine (ENNReal.ofReal_le_iff_le_toReal hθ.ne).mp ?_
            rw [ofReal_integral_eq_lintegral_ofReal
              (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
            refine lintegral_mono fun t ↦ ?_
            rw [← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
            refine ENNReal.rpow_le_rpow ?_ hp.le
            rw [show gθ (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ t)) =
                f (polydiscRadialPoint (fun _ ↦ r) (θ + fun _ ↦ t)) from by
              dsimp [gθ]; congr 1; ext i
              rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, Pi.add_apply,
                ← PolydiscHardyCore.circleChar_def, ← PolydiscHardyCore.circleChar_def,
                PolydiscHardyCore.circleChar_add]; ring]
            exact enorm_apply_diag_le_diagRadialMaximalE f hr.1 hr.2 (θ + fun _ ↦ t)⟩
      let hθ_hardy := PolydiscHardy.mkOfDifferentiableOn gθ hgθ_diff hgθ_bd
      have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
          (polydiscTorusMeasure 1) PolydiscHardyCore.unitCircleMeasure := by
        rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
        exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
      have hae_t : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure,
          ∃ L : ℂ, HasRadialLimit f (θ + fun _ ↦ t) L := by
        filter_upwards [(hmp1.symm.quasiMeasurePreserving.tendsto_ae).eventually
          (ae_exists_hasRadialLimit_1d hθ_hardy)] with t ⟨L, hL⟩
        refine ⟨L, hL.congr' ?_⟩
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        change hθ_hardy (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ t)) =
          f (polydiscRadialPoint (fun _ ↦ r) (θ + fun _ ↦ t))
        rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hgθ_diff hgθ_bd
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) _)]
        dsimp [gθ]; congr 1; ext i
        rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, Pi.add_apply,
          ← PolydiscHardyCore.circleChar_def, ← PolydiscHardyCore.circleChar_def,
          PolydiscHardyCore.circleChar_add]; ring
      exact (lintegral_eq_zero_iff' ((measurable_one.indicator hset_meas).comp
        (measurable_const.add (measurable_pi_iff.mpr fun _ ↦ measurable_id))).aemeasurable).mpr
        (hae_t.mono fun t ht ↦ by
          simp [Set.indicator_of_notMem, (cauchyOscND_eq_zero_iff f.continuousOn _).mpr ht])
    have htot_zero : polydiscTorusMeasure n
        {ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0} = 0 := by
      have h1 : ∫⁻ θ, (∫⁻ t : AddCircle (1 : ℝ),
          ({ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0}).indicator
            (1 : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞) (θ + fun _ ↦ t)
          ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure n = 0 :=
        (lintegral_eq_zero_iff' (AEMeasurable.lintegral_prod_right' hind_meas)).mpr hslice_zero
      rw [lintegral_lintegral_swap hind_meas] at h1
      simp_rw [fun t ↦ (measurePreserving_add_polydiscTorusMeasure (fun _ ↦ t)).lintegral_comp_emb
        (Homeomorph.addRight (fun _ ↦ t)).measurableEmbedding
        (fun ψ ↦ ({ψ : Fin n → AddCircle (1 : ℝ) | cauchyOscND f ψ ≠ 0}).indicator
          (1 : (Fin n → AddCircle (1 : ℝ)) → ℝ≥0∞) ψ), lintegral_indicator hset_meas] at h1
      simpa using h1
    exact (by simpa [ae_iff] using htot_zero :
      ∀ᵐ ψ ∂polydiscTorusMeasure n, cauchyOscND f ψ = 0).mono fun ψ hψ ↦
        (cauchyOscND_eq_zero_iff f.continuousOn ψ).mp hψ

/-- The radial boundary value $f^*(\theta) = \lim_{r \to 1^-} f(r \omega(\theta))$ of
`f : PolydiscHardy p n` on `Fin n → AddCircle (1 : ℝ)`. -/
def radialBoundaryValue {p : ℝ} {n : ℕ} (f : PolydiscHardy p n)
    (θ : Fin n → AddCircle (1 : ℝ)) : ℂ :=
  by classical exact if h : ∃ L : ℂ, HasRadialLimit f θ L then h.choose else 0

theorem HasRadialLimit.radialBoundaryValue_eq {p : ℝ} {n : ℕ} {f : PolydiscHardy p n}
    {θ : Fin n → AddCircle (1 : ℝ)} {L : ℂ} (hL : HasRadialLimit f θ L) :
    radialBoundaryValue f θ = L := by
  classical
  have hex : ∃ L' : ℂ, HasRadialLimit f θ L' := ⟨L, hL⟩
  rw [radialBoundaryValue, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec hL

/-- **Rudin's Radial Limit Theorem** for `PolydiscHardy p n` (`0 < p`, `n : ℕ`):
for `m_n`-a.e. `θ`, `f (r ω(θ)) → radialBoundaryValue f θ` as `r → 1⁻`. -/
theorem ae_hasRadialLimit {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n) :
    ∀ᵐ θ ∂polydiscTorusMeasure n, HasRadialLimit f θ (radialBoundaryValue f θ) := by
  classical
  refine (ae_exists_hasRadialLimit f).mono fun θ hθ ↦ ?_
  rw [HasRadialLimit.radialBoundaryValue_eq hθ.choose_spec]; exact hθ.choose_spec

/-- `radialBoundaryValue f` is `AEStronglyMeasurable` with respect to `polydiscTorusMeasure n`. -/
theorem aestronglyMeasurable_radialBoundaryValue {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    AEStronglyMeasurable (radialBoundaryValue f) (polydiscTorusMeasure n) := by
  obtain ⟨hr_mem, hr_tend⟩ := tendsto_one_sub_div_add_two (a := (0 : ℝ)) zero_lt_one
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k : ℕ ↦
    (f.continuousOn.comp_continuous
      (continuous_polydiscRadialPoint (fun _ ↦ 1 - (1 - 0) / ((k : ℝ) + 2)))
      (polydiscRadialPoint_mem_unitPolydisc
        (fun _ ↦ ⟨(hr_mem k).1.le, (hr_mem k).2⟩))).aestronglyMeasurable)
    ((ae_hasRadialLimit f).mono fun θ hθ ↦ hθ.comp hr_tend)

/-- Pointwise a.e. domination `‖radialBoundaryValue f θ‖ₑ ≤ diagRadialMaximalE f θ`. -/
theorem enorm_radialBoundaryValue_le_diagRadialMaximalE_ae {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    ∀ᵐ θ ∂polydiscTorusMeasure n, ‖radialBoundaryValue f θ‖ₑ ≤ diagRadialMaximalE f θ := by
  obtain ⟨hr_mem, hr_tend⟩ := tendsto_one_sub_div_add_two (a := (0 : ℝ)) zero_lt_one
  exact (ae_hasRadialLimit f).mono fun θ hθ ↦
    le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp (hθ.comp hr_tend))
      (Eventually.of_forall fun k ↦
        enorm_apply_diag_le_diagRadialMaximalE f (hr_mem k).1.le (hr_mem k).2 θ)

private lemma ae_diagRadialMaximalE_lt_top {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n) :
    ∀ᵐ θ ∂polydiscTorusMeasure n, diagRadialMaximalE f θ < ⊤ := by
  have hp : 0 < p := Fact.out
  have htop : ∫⁻ θ, diagRadialMaximalE f θ ^ p ∂polydiscTorusMeasure n ≠ ⊤ :=
    ((lintegral_diagRadialMaximalE_rpow_le f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
  exact (ae_lt_top ((measurable_diagRadialMaximalE f).pow_const p) htop).mono fun θ hθ ↦ by
    by_contra! htop_eq; rw [top_le_iff.mp htop_eq, ENNReal.top_rpow_of_pos hp] at hθ
    exact lt_irrefl ⊤ hθ

private lemma integrable_diagRadialMaximalE_toReal_rpow {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    Integrable (fun θ ↦ (diagRadialMaximalE f θ).toReal ^ p) (polydiscTorusMeasure n) := by
  have hp : 0 < p := Fact.out
  have htop : ∫⁻ θ, diagRadialMaximalE f θ ^ p ∂polydiscTorusMeasure n ≠ ⊤ :=
    ((lintegral_diagRadialMaximalE_rpow_le f).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
  refine ⟨((measurable_diagRadialMaximalE f).ennreal_toReal.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg ENNReal.toReal_nonneg p)]
  refine (lintegral_mono_ae ((ae_diagRadialMaximalE_lt_top f).mono fun θ hθ ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal hθ.ne])).trans_lt (lt_top_iff_ne_top.mpr htop)

/-- Integrability of `θ ↦ ‖radialBoundaryValue f θ‖ ^ p` for all `p > 0` and `n : ℕ`. -/
theorem integrable_norm_rpow_radialBoundaryValue {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    Integrable (fun θ ↦ ‖radialBoundaryValue f θ‖ ^ p) (polydiscTorusMeasure n) := by
  have hp : 0 < p := Fact.out
  refine ⟨((aestronglyMeasurable_radialBoundaryValue f).norm.aemeasurable.pow_const
    p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (_root_.norm_nonneg _) p)]
  calc
    ∫⁻ θ, ENNReal.ofReal (‖radialBoundaryValue f θ‖ ^ p) ∂polydiscTorusMeasure n
        = ∫⁻ θ, ‖radialBoundaryValue f θ‖ₑ ^ p ∂polydiscTorusMeasure n :=
          lintegral_congr fun θ ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
    _ ≤ ∫⁻ θ, diagRadialMaximalE f θ ^ p ∂polydiscTorusMeasure n :=
          lintegral_mono_ae ((enorm_radialBoundaryValue_le_diagRadialMaximalE_ae f).mono
            fun θ hθ ↦ ENNReal.rpow_le_rpow hθ hp.le)
    _ ≤ 131072 * ENNReal.ofReal (‖f‖ ^ p) := lintegral_diagRadialMaximalE_rpow_le f
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

/-- `radialBoundaryValue f` belongs to `MemLp _ (ENNReal.ofReal p) (polydiscTorusMeasure n)`. -/
theorem memLp_radialBoundaryValue {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n) :
    MemLp (radialBoundaryValue f) (ENNReal.ofReal p) (polydiscTorusMeasure n) := by
  have hp : 0 < p := Fact.out
  rw [MemLp, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_radialBoundaryValue f), eLpNorm', ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_mono_ae ((enorm_radialBoundaryValue_le_diagRadialMaximalE_ae f).mono
      fun θ hθ ↦ ENNReal.rpow_le_rpow hθ hp.le)).trans_lt
      ((lintegral_diagRadialMaximalE_rpow_le f).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top))).ne

theorem radialBoundaryValue_add_ae {p : ℝ} [Fact (0 < p)] {n : ℕ} (f g : PolydiscHardy p n) :
    (fun θ ↦ radialBoundaryValue (f + g) θ) =ᵐ[polydiscTorusMeasure n]
      fun θ ↦ radialBoundaryValue f θ + radialBoundaryValue g θ := by
  filter_upwards [ae_hasRadialLimit f, ae_hasRadialLimit g, ae_hasRadialLimit (f + g)]
    with θ hf hg hfg
  exact hfg.radialBoundaryValue_eq.symm.trans (HasRadialLimit.radialBoundaryValue_eq (hf.add hg))

theorem radialBoundaryValue_smul_ae {p : ℝ} [Fact (0 < p)] {n : ℕ} (c : ℂ)
    (f : PolydiscHardy p n) :
    (fun θ ↦ radialBoundaryValue (c • f) θ) =ᵐ[polydiscTorusMeasure n]
      fun θ ↦ c * radialBoundaryValue f θ := by
  filter_upwards [ae_hasRadialLimit f, ae_hasRadialLimit (c • f)] with θ hf hcf
  exact hcf.radialBoundaryValue_eq.symm.trans
    (HasRadialLimit.radialBoundaryValue_eq (tendsto_const_nhds.mul hf))

theorem radialBoundaryValue_monomial {p : ℝ} [Fact (0 < p)] (n : ℕ) (α : Fin n → ℕ)
    (θ : Fin n → AddCircle (1 : ℝ)) :
    radialBoundaryValue (PolydiscHardy.monomial p n α) θ = ∏ i : Fin n, torusPoint θ i ^ α i := by
  refine HasRadialLimit.radialBoundaryValue_eq ?_
  have hlim : Tendsto (fun r : ℝ ↦ ∏ i : Fin n, ((r : ℂ) * torusPoint θ i) ^ α i)
      (𝓝[<] (1 : ℝ)) (𝓝 (∏ i : Fin n, torusPoint θ i ^ α i)) := by
    have hc : Continuous fun r : ℝ ↦ ∏ i : Fin n, ((r : ℂ) * torusPoint θ i) ^ α i :=
      continuous_finsetProd Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.mul continuous_const).pow (α i)
    simpa [Complex.ofReal_one, one_mul] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [PolydiscHardy.monomial_apply_of_mem α (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [polydiscRadialPoint_apply, torusPoint_apply, PolydiscHardyCore.circleChar_def]

/-- **$L^p(\mathbf{T}^n, m_n)$ radial convergence** for all `0 < p` and `n : ℕ`:
`∫ θ, ‖f(r ω(θ)) - f*(θ)‖ ^ p dm_n(θ) → 0` as `r → 1⁻`. -/
theorem tendsto_integral_norm_sub_radialBoundaryValue_rpow {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    Tendsto (fun r : ℝ ↦
        ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ‖ ^ p
          ∂polydiscTorusMeasure n)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp : 0 < p := Fact.out
  let M : (Fin n → AddCircle (1 : ℝ)) → ℝ := fun θ ↦ (diagRadialMaximalE f θ).toReal
  have h0 : (0 : ℝ) = ∫ _ : Fin n → AddCircle (1 : ℝ), (0 : ℝ) ∂polydiscTorusMeasure n := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ 2 ^ p * M θ ^ p)
    ?_ ?_ ((integrable_diagRadialMaximalE_toReal_rpow f).const_mul (2 ^ p)) ?_
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    have hc := f.continuousOn.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ r))
      (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr))
    exact ((hc.aestronglyMeasurable.sub
      (aestronglyMeasurable_radialBoundaryValue f)).norm.aemeasurable.pow_const
        p).aestronglyMeasurable
  · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    filter_upwards [enorm_radialBoundaryValue_le_diagRadialMaximalE_ae f,
      ae_diagRadialMaximalE_lt_top f] with θ hbdy hlt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    have hfr : ‖f (polydiscRadialPoint (fun _ ↦ r) θ)‖ ≤ M θ :=
      ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp
        (by simpa [ofReal_norm] using enorm_apply_diag_le_diagRadialMaximalE f hr.1 hr.2 θ)
    have hfb : ‖radialBoundaryValue f θ‖ ≤ M θ :=
      ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp (by simpa [ofReal_norm] using hbdy)
    calc ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ‖ ^ p
        ≤ (2 * M θ) ^ p := Real.rpow_le_rpow (_root_.norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith)) hp.le
      _ = 2 ^ p * M θ ^ p := Real.mul_rpow zero_le_two ENNReal.toReal_nonneg
  · filter_upwards [ae_hasRadialLimit f] with θ hθ
    have hsub : Tendsto
        (fun r : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hθ.sub (tendsto_const_nhds (x := radialBoundaryValue f θ))
    have hnorm_lim : Tendsto
        (fun r : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ‖)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by simpa using hsub.norm
    have hpow_lim : Tendsto
        (fun r : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ‖ ^ p)
        (𝓝[<] (1 : ℝ)) (𝓝 ((0 : ℝ) ^ p)) :=
      ((Real.continuous_rpow_const hp.le).tendsto 0).comp hnorm_lim
    simpa [Real.zero_rpow hp.ne'] using hpow_lim

/-- **Rudin's boundary-norm identity** for all `p > 0` and `n : ℕ`:
$\int_{\mathbf{T}^n} |f^*(\omega)|^p \, dm_n(\omega) = \|f\|_{H^p(\mathbf{U}^n)}^p$. -/
theorem integral_norm_radialBoundaryValue_rpow_eq_norm_rpow {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) :
    ∫ θ, ‖radialBoundaryValue f θ‖ ^ p ∂polydiscTorusMeasure n = ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  let M : (Fin n → AddCircle (1 : ℝ)) → ℝ := fun θ ↦ (diagRadialMaximalE f θ).toReal
  have hlim : Tendsto (fun r : ℝ ↦ polydiscRadialMean p f (fun _ ↦ r)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ, ‖radialBoundaryValue f θ‖ ^ p ∂polydiscTorusMeasure n)) := by
    simp_rw [polydiscRadialMean_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ M θ ^ p) ?_ ?_
      (integrable_diagRadialMaximalE_toReal_rpow f) ?_
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      exact (((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint (fun _ ↦ r))
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr))).norm).rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
    · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      filter_upwards [ae_diagRadialMaximalE_lt_top f] with θ hlt
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact Real.rpow_le_rpow (_root_.norm_nonneg _) (ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp
        (by simpa [ofReal_norm] using enorm_apply_diag_le_diagRadialMaximalE f hr.1 hr.2 θ)) hp.le
    · filter_upwards [ae_hasRadialLimit f] with θ hθ
      exact ((Real.continuous_rpow_const hp.le).tendsto _).comp hθ.norm
  exact tendsto_nhds_unique hlim (PolydiscHardy.tendsto_polydiscRadialMean_diag f)

/-- Strong radial dilation convergence in `PolydiscHardy p n` for ALL `p > 0` and `n : ℕ`. -/
theorem tendsto_radDil {p : ℝ} [Fact (0 < p)] {n : ℕ} (f : PolydiscHardy p n) :
    Tendsto (fun r : ℝ ↦ if hr : r ∈ Set.Ico (0 : ℝ) 1 then
        PolydiscHardy.radDil hr.1 hr.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  have hp : 0 < p := Fact.out
  rw [(PolydiscHardy.nhds_hasBasis f).tendsto_right_iff]
  intro ε hε
  have hnorm_rad : ∀ r : ℝ, ∀ hr : r ∈ Set.Ico (0 : ℝ) 1,
      ‖f - PolydiscHardy.radDil hr.1 hr.2 f‖ ^ p =
        ∫ θ, ‖f (polydiscRadialPoint (fun _ ↦ r) θ) - radialBoundaryValue f θ‖ ^ p
          ∂polydiscTorusMeasure n := fun r hr ↦ by
    rw [← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow
      (f - PolydiscHardy.radDil hr.1 hr.2 f)]
    refine integral_congr_ae ?_
    filter_upwards [ae_hasRadialLimit f, ae_hasRadialLimit (PolydiscHardy.radDil hr.1 hr.2 f)]
      with θ htf htd
    have htd' : HasRadialLimit (PolydiscHardy.radDil hr.1 hr.2 f) θ
        (f (polydiscRadialPoint (fun _ ↦ r) θ)) := by
      have hcont_at : Tendsto (fun s : ℝ ↦ f (polydiscRadialPoint (fun _ ↦ r * s) θ))
          (𝓝[<] (1 : ℝ)) (𝓝 (f (polydiscRadialPoint (fun _ ↦ r) θ))) := by
        refine (f.continuousOn.continuousAt ((isOpen_unitPolydisc n).mem_nhds
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ))).tendsto.comp
          (tendsto_pi_nhds.mpr fun i ↦ ?_)
        have hc : Continuous fun s : ℝ ↦
            ((r : ℂ) * (s : ℂ)) * (AddCircle.toCircle (θ i) : ℂ) := by fun_prop
        simpa [polydiscRadialPoint_apply, Complex.ofReal_mul] using
          (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine hcont_at.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with s hs
      rw [PolydiscHardy.radDil_apply_of_mem hr.1 hr.2 f
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) θ)]
      congr 1; ext i
      rw [polydiscRadialPoint_apply, polydiscRadialPoint_apply, Complex.ofReal_mul, mul_assoc]
    have hsub : HasRadialLimit (⇑(f - PolydiscHardy.radDil hr.1 hr.2 f)) θ
        (radialBoundaryValue f θ - f (polydiscRadialPoint (fun _ ↦ r) θ)) := htf.sub htd'
    have hsub_eq := hsub.radialBoundaryValue_eq
    rw [hsub_eq, norm_sub_rev]
  filter_upwards [Ico_mem_nhdsLT zero_lt_one,
    (tendsto_integral_norm_sub_radialBoundaryValue_rpow f).eventually
      (gt_mem_nhds (Real.rpow_pos_of_pos hε p))] with r hr hr_lt
  rw [dite_eq_left hr]; change ‖f - PolydiscHardy.radDil hr.1 hr.2 f‖ < ε
  rw [← hnorm_rad r hr] at hr_lt
  exact (Real.rpow_lt_rpow_iff (PolydiscHardy.norm_nonneg _) hε.le hp).mp hr_lt

/-- Isometric boundary embedding
`PolydiscHardy p n →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (polydiscTorusMeasure n)` for `1 ≤ p`. -/
def radialBoundaryLp (p : ℝ) (n : ℕ) [Fact (0 < p)] [Fact (1 ≤ p)] :
    PolydiscHardy p n →ₗᵢ[ℂ] Lp ℂ (ENNReal.ofReal p) (polydiscTorusMeasure n) where
  toFun f := (memLp_radialBoundaryValue f).toLp (radialBoundaryValue f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_radialBoundaryValue (f + g)),
      Lp.coeFn_add ((memLp_radialBoundaryValue f).toLp (radialBoundaryValue f))
        ((memLp_radialBoundaryValue g).toLp (radialBoundaryValue g)),
      MemLp.coeFn_toLp (memLp_radialBoundaryValue f),
      MemLp.coeFn_toLp (memLp_radialBoundaryValue g),
      radialBoundaryValue_add_ae f g] with θ hfg hadd hf hg hae
    rw [hfg, hadd, Pi.add_apply, hf, hg, hae]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_radialBoundaryValue (c • f)),
      Lp.coeFn_smul c ((memLp_radialBoundaryValue f).toLp (radialBoundaryValue f)),
      MemLp.coeFn_toLp (memLp_radialBoundaryValue f),
      radialBoundaryValue_smul_ae c f] with θ hcf hsmul hf hae
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hae, smul_eq_mul]
  norm_map' f := by
    have hp : 0 < p := Fact.out
    change ‖(memLp_radialBoundaryValue f).toLp (radialBoundaryValue f)‖ = ‖f‖
    rw [Lp.norm_toLp (radialBoundaryValue f) (memLp_radialBoundaryValue f),
      eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
        (aestronglyMeasurable_radialBoundaryValue f), eLpNorm', ENNReal.toReal_ofReal hp.le]
    have hlint : ∫⁻ θ, ‖radialBoundaryValue f θ‖ₑ ^ p ∂polydiscTorusMeasure n =
        ENNReal.ofReal (‖f‖ ^ p) := by
      rw [← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow f,
        ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_radialBoundaryValue f)
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
    rw [hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (PolydiscHardy.norm_nonneg f) p),
      ← Real.rpow_mul (PolydiscHardy.norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem radialBoundaryLp_ae_eq {p : ℝ} {n : ℕ} [Fact (0 < p)] [Fact (1 ≤ p)]
    (f : PolydiscHardy p n) :
    (radialBoundaryLp p n f : (Fin n → AddCircle (1 : ℝ)) → ℂ) =ᵐ[polydiscTorusMeasure n]
      radialBoundaryValue f :=
  (memLp_radialBoundaryValue f).coeFn_toLp

theorem norm_radialBoundaryLp {p : ℝ} {n : ℕ} [Fact (0 < p)] [Fact (1 ≤ p)]
    (f : PolydiscHardy p n) : ‖radialBoundaryLp p n f‖ = ‖f‖ :=
  (radialBoundaryLp p n).norm_map f

end RudinRadialBoundary


end Papers.arxiv_1105_4374

