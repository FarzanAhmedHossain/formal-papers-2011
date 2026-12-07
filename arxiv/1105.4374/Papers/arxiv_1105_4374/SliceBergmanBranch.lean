/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v3,
https://arxiv.org/abs/1105.4374v3. Original paper copyright (c) 2011 Marijan
Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_1105_4374.BurbeaDisc
public import Papers.arxiv_1105_4374.HardySlice

import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Bergman Slice Continuity and Zero-Free Power Branches on the Polydisc

Splits Sections 4–5 of `HardySlice` into a dedicated module:

1. Continuity of the weighted Bergman slice integral
   `z ↦ ∫ w, ∏ j, ‖f j (Fin.cons z w)‖ ^ p j ∂polydiscBergmanMeasure (fun _ ↦ m - 2)`
   on `Metric.ball (0 : ℂ) 1` (`continuousOn_bergmanSliceIntegral`,
   `continuousOn_bergmanSliceIntegral_one`, `continuousOn_bergmanSliceIntegral_two`).
2. Simple connectedness of `unitPolydisc n`, holomorphic logarithms of zero-free functions
   (`exists_differentiableOn_eq_exp_unitPolydisc`), zero-free `H^p → H^2` power branches
   (`exists_polydiscHardyTwo_power_branch`), and Szegő power branch matching
   (`eq_smul_polydiscSzegoPowerVec_of_power_branch`).

## Main declarations

* `continuousOn_bergmanSliceIntegral`, `continuousOn_bergmanSliceIntegral_one`,
  `continuousOn_bergmanSliceIntegral_two`.
* `convex_unitPolydisc`, `isSimplyConnected_unitPolydisc`,
  `exists_differentiableOn_eq_exp_unitPolydisc`,
  `exists_polydiscHardyTwo_power_branch`,
  `eq_smul_polydiscSzegoPowerVec_of_power_branch`.

## Source correspondence

* `main.tex` lines 738–744 (continuity of the Bergman slice
  integral `ψ`).
* `main.tex` lines 753–759 (zero-free `H^p(U^n) → H^2(U^n)`
  holomorphic power branches and Szegő kernel matching).

## Formalization notes

None for the results in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

/-! ### Section 1: Continuity of the Weighted Bergman Slice Integral -/

section BergmanSliceContinuity

private lemma differentiable_cons_left_polydisc {d : ℕ} (w : Fin d → ℂ) :
    Differentiable ℂ (fun ζ : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) ζ w) :=
  differentiable_pi.mpr fun i ↦ Fin.cases differentiable_id (fun j ↦ differentiable_const (w j)) i

private lemma cons_mem_unitPolydisc {d : ℕ} {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {w : Fin d → ℂ} (hw : w ∈ unitPolydisc d) :
    Fin.cons (α := fun _ ↦ ℂ) z w ∈ unitPolydisc (d + 1) :=
  mem_unitPolydisc_iff.mpr fun i ↦
    Fin.cases (mem_ball_zero_iff.mp hz) (fun j ↦ mem_unitPolydisc_iff.mp hw j) i

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1

private lemma oneDim_norm_rpow_le_circleIntegral {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1)) {z : ℂ} {R : ℝ}
    (hzR : ‖z‖ < R) (hR1 : R < 1) :
    ‖g z‖ ^ p ≤ ((R + ‖z‖) / (R - ‖z‖)) *
      ∫ θ₀ : AddCircle (1 : ℝ), ‖g ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
  let G : (Fin 1 → ℂ) → ℂ := fun ζ ↦ g (ζ 0)
  have hG : DifferentiableOn ℂ G (unitPolydisc 1) :=
    hg.comp (differentiable_apply 0).differentiableOn fun ζ hζ ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hζ 0)
  have hb := PolydiscHardy.norm_rpow_apply_le_polydiscRadialMean hp hG
    (z := fun _ : Fin 1 ↦ z) (R := fun _ : Fin 1 ↦ R) (fun _ ↦ hzR) (fun _ ↦ hR1)
  simp only [Fin.prod_univ_one] at hb
  refine hb.trans_eq (congrArg (((R + ‖z‖) / (R - ‖z‖)) * ·) ?_)
  rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
  refine integral_congr_ae (Eventually.of_forall fun θ₀ ↦ ?_)
  dsimp only [G]; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]

private lemma measurable_of_continuousOn_open_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {g : X → ℂ}
    (hcont : ContinuousOn g U) (hzero : ∀ x, x ∉ U → g x = 0) : Measurable g := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : MeasurableSet (U ∩ g ⁻¹' V) := (hcont.isOpen_inter_preimage hU hV).measurableSet
  by_cases h0 : (0 : ℂ) ∈ V
  · rw [show g ⁻¹' V = Uᶜ ∪ (U ∩ g ⁻¹' V) by
      ext x; simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff]
      by_cases hx : x ∈ U; · simp [hx]
      · simp [hx, hzero x hx, h0]]
    exact hU.measurableSet.compl.union h1
  · rw [show g ⁻¹' V = U ∩ g ⁻¹' V by
      ext x; simp only [mem_preimage, mem_inter_iff]
      exact ⟨fun hxV ↦ ⟨by by_contra hx; exact h0 (hzero x hx ▸ hxV), hxV⟩, And.right⟩]
    exact h1

private lemma integral_polydiscTorusMeasure_prod :
    ∀ {m : ℕ} (g : Fin m → AddCircle (1 : ℝ) → ℝ), (∀ j, Continuous (g j)) →
      (∫ θ : Fin m → AddCircle (1 : ℝ), (∏ j : Fin m, g j (θ j)) ∂polydiscTorusMeasure m) =
        ∏ j : Fin m, ∫ θ₀ : AddCircle (1 : ℝ), g j θ₀ ∂PolydiscHardyCore.unitCircleMeasure
  | 0, _, _ => by rw [integral_polydiscTorusMeasure_zero]; simp
  | m + 1, g, hg => by
    have hc : Continuous fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦ ∏ j, g j (θ j) :=
      continuous_finsetProd _ fun j _ ↦ (hg j).comp (continuous_apply j)
    rw [PolydiscHardy.integral_polydiscTorusMeasure_succ_left hc, Fin.prod_univ_succ]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, integral_const_mul,
      integral_polydiscTorusMeasure_prod (fun j ↦ g j.succ) (fun j ↦ hg j.succ),
      integral_mul_const]

/-- Continuity of the weighted Bergman slice integral
`z ↦ ∫ w, (∏ j, ‖f j (Fin.cons z w)‖ ^ p j) ∂polydiscBergmanMeasure (fun _ ↦ m - 2)` on
`Metric.ball (0 : ℂ) 1`, given `d`-dimensional slice integrability and the `d`-dimensional
Hardy-norm bound. -/
theorem continuousOn_bergmanSliceIntegral {m d : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) (d + 1))
    (hburbea : ∀ g : (j : Fin m) → PolydiscHardy (p j) d,
      Integrable (fun w : Fin d → ℂ ↦ ∏ j : Fin m, ‖g j w‖ ^ p j)
        (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) ∧
      (∫ w : Fin d → ℂ, (∏ j : Fin m, ‖g j w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) ≤
        ∏ j : Fin m, ‖g j‖ ^ p j) :
    ContinuousOn
      (fun z : ℂ ↦ ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))
      (Metric.ball (0 : ℂ) 1) := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hq : ∀ _ : Fin d, -1 < (m : ℝ) - 2 := fun _ ↦ by
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  let μB : Measure (Fin d → ℂ) := polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)
  have : IsProbabilityMeasure μB := isProbabilityMeasure_polydiscBergmanMeasure hq
  let F : ℂ → (Fin d → ℂ) → ℝ := fun z w ↦ ∏ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j
  have hF_meas : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → Measurable (F z) := fun {z} hz ↦
    Finset.measurable_prod Finset.univ fun j _ ↦
      (continuous_norm.measurable.comp
        (measurable_of_continuousOn_open_zero (isOpen_unitPolydisc d)
          (differentiableOn_cons_slice (f j) hz).continuousOn fun w hw ↦
          (f j).eq_zero_of_notMem fun hc ↦
            hw (mem_unitPolydisc_iff.mpr fun i ↦ mem_unitPolydisc_iff.mp hc i.succ))).pow_const
        (p j)
  intro z₀ hz₀; refine ContinuousAt.continuousWithinAt ?_
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let r₀ : ℝ := (1 + ‖z₀‖) / 2
  let R : ℝ := (1 + r₀) / 2
  have hr₀0 : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hz₀_r₀ : ‖z₀‖ < r₀ := by dsimp [r₀]; linarith
  have hrR : r₀ < R := by dsimp [R, r₀]; linarith
  have hR1 : R < 1 := by dsimp [R, r₀]; linarith
  have hR0 : 0 ≤ R := hr₀0.trans hrR.le
  let hR : AddCircle (1 : ℝ) → ℂ := fun θ₀ ↦ (R : ℂ) * PolydiscHardyCore.circleChar θ₀
  have hhR : ∀ θ₀, hR θ₀ ∈ Metric.ball (0 : ℂ) 1 := mul_circleChar_mem_ball hR0 hR1
  let H : (Fin m → AddCircle (1 : ℝ)) × (Fin d → ℂ) → ℝ := fun q ↦
    ∏ j : Fin m, ‖hardySliceLeft (f j) (hhR (q.1 j)) q.2‖ ^ p j
  have hH_meas : Measurable H :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (continuous_norm.measurable.comp
        (measurable_of_continuousOn_open_zero (isOpen_univ.prod (isOpen_unitPolydisc d))
          (((f j).continuousOn.comp
            (continuous_pi fun i ↦ Fin.cases
              (continuous_const.mul (PolydiscHardyCore.continuous_circleChar.comp
                ((continuous_apply j).comp continuous_fst)))
              (fun k ↦ (continuous_apply k).comp continuous_snd) i).continuousOn
            fun (q : (Fin m → AddCircle (1 : ℝ)) × (Fin d → ℂ))
                (hqU : q ∈ Set.univ ×ˢ unitPolydisc d) ↦
              cons_mem_unitPolydisc (hhR (q.1 j)) hqU.2).congr fun q hqU ↦
              hardySliceLeft_apply_of_mem (f j) (hhR (q.1 j)) hqU.2)
          fun q hqU ↦ hardySliceLeft_apply_of_notMem (f j) (hhR (q.1 j)) fun hw ↦
            hqU ⟨trivial, hw⟩)).pow_const (p j)
  have hH_int : Integrable H ((polydiscTorusMeasure m).prod μB) := by
    refine (integrable_prod_iff hH_meas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun θ ↦ (hburbea fun j ↦ hardySliceLeft (f j) (hhR (θ j))).1, ?_⟩
    refine (integrable_const (∏ j : Fin m, (((1 + R) / (1 - R)) * ‖f j‖ ^ p j))).mono'
      hH_meas.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ ↦ ?_)
    have hpos : ∀ w, 0 ≤ H (θ, w) := fun w ↦
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)
    rw [integral_congr_ae (Eventually.of_forall fun w ↦ Real.norm_of_nonneg (hpos w)),
      Real.norm_of_nonneg (integral_nonneg hpos)]
    refine (hburbea fun j ↦ hardySliceLeft (f j) (hhR (θ j))).2.trans
      (Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) (p j))
        fun j _ ↦ ?_)
    have hnorm_θ : ‖hR (θ j)‖ = R := by
      simp [hR, Complex.norm_real, Real.norm_of_nonneg hR0, PolydiscHardyCore.norm_circleChar]
    simpa only [hnorm_θ] using norm_hardySliceLeft_rpow_le (f j) (hhR (θ j))
  let κ : ℝ := (R + r₀) / (R - r₀)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun w ↦ κ ^ m * ∫ θ, H (θ, w) ∂polydiscTorusMeasure m)
    (eventually_of_mem (isOpen_ball.mem_nhds hz₀) fun z hz ↦ (hF_meas hz).aestronglyMeasurable)
    (?_) (hH_int.integral_prod_right.const_mul (κ ^ m)) (?_)
  · refine eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_r₀)) fun z hz ↦ ?_
    have hzr₀ : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
    filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq] with w hw
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hfac_le : ∀ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j ≤
        κ * ∫ θ₀, ‖hardySliceLeft (f j) (hhR θ₀) w‖ ^ p j ∂PolydiscHardyCore.unitCircleMeasure :=
      fun j ↦ by
        have h1d := oneDim_norm_rpow_le_circleIntegral (Fact.out : 0 < p j)
          (g := fun ζ ↦ f j (Fin.cons ζ w))
          ((f j).differentiableOn.comp (differentiable_cons_left_polydisc w).differentiableOn
            fun ζ hζ ↦ cons_mem_unitPolydisc hζ hw) (hzr₀.trans hrR) hR1
        have hint_eq :
            (∫ θ₀, ‖f j (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀) w)‖ ^ p j
              ∂PolydiscHardyCore.unitCircleMeasure) =
            ∫ θ₀, ‖hardySliceLeft (f j) (hhR θ₀) w‖ ^ p j ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_congr_ae (Eventually.of_forall fun θ₀ ↦ by
            dsimp only; rw [hardySliceLeft_apply_of_mem (f j) (hhR θ₀) hw])
        have hκ_le : (R + ‖z‖) / (R - ‖z‖) ≤ κ := by
          dsimp only [κ]
          exact div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hrR)
            (by linarith [norm_nonneg z])
        rw [← hint_eq]
        exact h1d.trans (mul_le_mul_of_nonneg_right hκ_le
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)))
    have hprod_le : (∏ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j) ≤
        ∏ j : Fin m, (κ *
          ∫ θ₀, ‖hardySliceLeft (f j) (hhR θ₀) w‖ ^ p j ∂PolydiscHardyCore.unitCircleMeasure) :=
      Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) (p j)) fun j _ ↦ hfac_le j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      at hprod_le
    exact hprod_le.trans_eq (congrArg (κ ^ m * ·)
      (integral_polydiscTorusMeasure_prod
        (fun j θ₀ ↦ ‖hardySliceLeft (f j) (hhR θ₀) w‖ ^ p j) fun j ↦
          ((((f j).continuousOn.comp_continuous
            (continuous_pi fun i ↦ Fin.cases
              (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
              (fun _ ↦ continuous_const) i)
            fun θ₀ ↦ cons_mem_unitPolydisc (hhR θ₀) hw).norm).rpow_const
            fun _ ↦ Or.inr (Fact.out : 0 < p j).le).congr fun θ₀ ↦ by
            dsimp only [Function.comp_apply]
            rw [hardySliceLeft_apply_of_mem (f j) (hhR θ₀) hw]).symm)
  · filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq] with w hw
    have hprod_tendsto : ∀ s : Finset (Fin m),
        Tendsto (fun z : ℂ ↦ ∏ j ∈ s, ‖f j (Fin.cons z w)‖ ^ p j) (𝓝 z₀)
          (𝓝 (∏ j ∈ s, ‖f j (Fin.cons z₀ w)‖ ^ p j)) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert j s hj ih =>
        simp_rw [Finset.prod_insert hj]
        exact (((Real.continuous_rpow_const (Fact.out : 0 < p j).le).tendsto _).comp
          ((((f j).continuousOn.comp (differentiable_cons_left_polydisc w).continuous.continuousOn
            fun z hz ↦ cons_mem_unitPolydisc hz hw).continuousAt
            (isOpen_ball.mem_nhds hz₀)).tendsto.norm)).mul ih
    exact hprod_tendsto Finset.univ

/-- Unconditional bidisc (`n = 2`, `d = 1`) Bergman slice continuity on
`polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2)`. -/
theorem continuousOn_bergmanSliceIntegral_one {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 2) :
    ContinuousOn (fun z : ℂ ↦ ∫ w : Fin 1 → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j)
      ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2)) (Metric.ball (0 : ℂ) 1) :=
  continuousOn_bergmanSliceIntegral hm f fun g ↦
    ⟨integrable_prod_norm_rpow_burbea_disc hm g, burbea_disc_le_norm hm g⟩

/-- Unconditional bidisc (`n = 2`) Bergman slice continuity on
`normWeightedDiskMeasure ((m : ℝ) - 2)`. -/
theorem continuousOn_bergmanSliceIntegral_two {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 2) :
    ContinuousOn
      (fun z : ℂ ↦ ∫ w : ℂ, (∏ j : Fin m, ‖f j (Fin.cons z (fun _ : Fin 1 ↦ w))‖ ^ p j)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2)) (Metric.ball (0 : ℂ) 1) := by
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  exact (continuousOn_bergmanSliceIntegral_one hm f).congr fun z _ ↦
    (integral_polydiscBergmanMeasure_one hq fun w : Fin 1 → ℂ ↦
      ∏ j : Fin m, ‖f j (Fin.cons z w)‖ ^ p j).symm

end BergmanSliceContinuity

/-! ### Section 2: Zero-Free Holomorphic Power Branches and Szegő Kernel Matching -/

section ZeroFreePowerBranch

/-- The open unit polydisc `unitPolydisc n` is convex over `ℝ`. -/
theorem convex_unitPolydisc (n : ℕ) : Convex ℝ (unitPolydisc n) := by
  rw [show unitPolydisc n = Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) 1 by
    ext z; simp [mem_unitPolydisc_iff]]
  exact convex_pi fun _ _ ↦ convex_ball 0 1

/-- The open unit polydisc `unitPolydisc n` is simply connected. -/
theorem isSimplyConnected_unitPolydisc (n : ℕ) : IsSimplyConnected (unitPolydisc n) := by
  have : ContractibleSpace (unitPolydisc n) :=
    Convex.contractibleSpace (convex_unitPolydisc n) ⟨0, zero_mem_unitPolydisc n⟩
  exact SimplyConnectedSpace.ofContractible _

/-- Any zero-free holomorphic function on `unitPolydisc n` admits a holomorphic logarithm on
`unitPolydisc n`. -/
theorem exists_differentiableOn_eq_exp_unitPolydisc {n : ℕ} {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (unitPolydisc n)) (hnz : ∀ z ∈ unitPolydisc n, g z ≠ 0) :
    ∃ L : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ L (unitPolydisc n) ∧
      ∀ z ∈ unitPolydisc n, Complex.exp (L z) = g z := by
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (isSimplyConnected_unitPolydisc n) (isOpen_unitPolydisc n) hg.continuousOn
    (by rintro ⟨z, hz, hz0⟩; exact hnz z hz hz0)
  refine ⟨L, fun z₀ hz₀ ↦ ?_, fun z hz ↦ hLeq hz⟩
  have hU0 := (isOpen_unitPolydisc n).mem_nhds hz₀
  let q : (Fin n → ℂ) → ℂ := fun z ↦ g z * (Complex.exp (L z₀))⁻¹
  have h1 : q z₀ ∈ Complex.slitPlane := by
    dsimp only [q]
    rw [← hLeq hz₀, Function.comp_apply, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have hq_diff : DifferentiableAt ℂ q z₀ :=
    ((hg z₀ hz₀).differentiableAt hU0).mul_const (Complex.exp (L z₀))⁻¹
  have hloc_diff : DifferentiableAt ℂ (fun z ↦ L z₀ + Complex.log (q z)) z₀ :=
    (differentiableAt_const (L z₀)).add
      (DifferentiableAt.comp z₀ (Complex.differentiableAt_log h1) hq_diff)
  have hstrip : ∀ᶠ z in 𝓝 z₀, |(L z - L z₀).im| < Real.pi := by
    have h0 : ContinuousAt (fun z ↦ |(L z - L z₀).im|) z₀ :=
      ((continuous_abs.comp Complex.continuous_im).continuousAt.comp
        ((hLc.continuousAt hU0).sub continuousAt_const))
    exact h0.eventually (Iio_mem_nhds (by simp [Real.pi_pos]))
  have hev : (fun z ↦ L z₀ + Complex.log (q z)) =ᶠ[𝓝 z₀] L := by
    filter_upwards [hU0, hstrip] with z hz hst
    dsimp only [q]; rw [← hLeq hz, Function.comp_apply, ← div_eq_mul_inv, ← Complex.exp_sub,
      Complex.log_exp (by linarith [(abs_lt.mp hst).1]) (abs_lt.mp hst).2.le, add_sub_cancel]
  exact (hloc_diff.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- Zero-free `PolydiscHardy p n → PolydiscHardy 2 n` holomorphic power branch: if `f` has no
zeros in `unitPolydisc n`, then `f = exp ∘ L` for a holomorphic `L` on `unitPolydisc n` and
`g = exp ((p / 2) * L)` belongs to `PolydiscHardy 2 n` with `‖g z‖ ^ 2 = ‖f z‖ ^ p` on
`unitPolydisc n` and `‖g‖ ^ 2 = ‖f‖ ^ p`. -/
theorem exists_polydiscHardyTwo_power_branch {p : ℝ} [Fact (0 < p)] {n : ℕ}
    (f : PolydiscHardy p n) (hnz : ∀ z ∈ unitPolydisc n, f z ≠ 0) :
    ∃ (g : PolydiscHardy 2 n) (L : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ L (unitPolydisc n) ∧
      (∀ z ∈ unitPolydisc n,
        Complex.exp (L z) = f z ∧ g z = Complex.exp (((p / 2 : ℝ) : ℂ) * L z) ∧
          ‖g z‖ ^ 2 = ‖f z‖ ^ p) ∧ ‖g‖ ^ 2 = ‖f‖ ^ p := by
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    exists_differentiableOn_eq_exp_unitPolydisc f.differentiableOn hnz
  let G : (Fin n → ℂ) → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * L z)
  have hG_diff : DifferentiableOn ℂ G (unitPolydisc n) :=
    fun z hz ↦ ((hL_diff z hz).const_mul _).cexp
  have hG_norm : ∀ z ∈ unitPolydisc n, ‖G z‖ ^ 2 = ‖f z‖ ^ p := fun z hz ↦ by
    rw [← hL_exp z hz]; dsimp [G]
    rw [Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_nat_mul,
      ← Real.exp_mul, Nat.cast_ofNat]
    congr 1; ring
  have hmean_G : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      polydiscRadialMean 2 G (fun _ ↦ r) = polydiscRadialMean p f (fun _ ↦ r) := fun r hr ↦ by
    simp only [polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [Real.rpow_two, hG_norm _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
  have hG_bd : SatisfiesPolydiscHardyBound 2 n G :=
    (satisfiesPolydiscHardyBound_iff_diag zero_lt_two n hG_diff).mpr
      ⟨‖f‖ ^ p, fun r hr ↦
        (hmean_G r hr).trans_le (polydiscRadialMean_diag_le_norm_rpow f hr.1 hr.2)⟩
  let g : PolydiscHardy 2 n := PolydiscHardy.mkOfDifferentiableOn G hG_diff hG_bd
  have hg_val : ∀ z ∈ unitPolydisc n, g z = G z :=
    fun _ hz ↦ PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hG_diff hG_bd hz
  refine ⟨g, L, hL_diff, fun z hz ↦ ⟨hL_exp z hz, hg_val z hz, by rw [hg_val z hz, hG_norm z hz]⟩,
    ?_⟩
  have hcongr : (fun r : ℝ ↦ polydiscRadialMean 2 g (fun _ ↦ r)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r : ℝ ↦ polydiscRadialMean p f (fun _ ↦ r) :=
    Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun r hr ↦ by
      dsimp only
      rw [← hmean_G r hr, polydiscRadialMean_def, polydiscRadialMean_def]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only; rw [hg_val _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)])
  simpa [Real.rpow_two] using tendsto_nhds_unique
    ((PolydiscHardy.tendsto_polydiscRadialMean_diag g).congr' hcongr)
    (PolydiscHardy.tendsto_polydiscRadialMean_diag f)

/-- If `f = exp ∘ L` on `unitPolydisc n` and `g = exp ((p / 2) * L)` satisfies
`g = C' • polydiscSzegoKernelVec n hζ` with `C' ≠ 0`, then `f = C • polydiscSzegoPowerVec p n hζ`
for some `C ≠ 0`. -/
theorem eq_smul_polydiscSzegoPowerVec_of_power_branch {p : ℝ} [Fact (0 < p)] {n : ℕ}
    {f : PolydiscHardy p n} {g : PolydiscHardy 2 n} {L : (Fin n → ℂ) → ℂ}
    (hL_diff : DifferentiableOn ℂ L (unitPolydisc n))
    (hL_exp : ∀ z ∈ unitPolydisc n, Complex.exp (L z) = f z)
    (hg_exp : ∀ z ∈ unitPolydisc n, g z = Complex.exp (((p / 2 : ℝ) : ℂ) * L z))
    {ζ : Fin n → ℂ} (hζ : ζ ∈ unitPolydisc n) {C' : ℂ} (hC' : C' ≠ 0)
    (hg_eq : g = C' • polydiscSzegoKernelVec n hζ) :
    ∃ C : ℂ, C ≠ 0 ∧ f = C • polydiscSzegoPowerVec p n hζ := by
  have hp : 0 < p := Fact.out
  have hp_c : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hre_pos : ∀ z ∈ unitPolydisc n, ∀ k : Fin n,
      0 < (1 - z k * starRingEnd ℂ (ζ k)).re := fun z hz k ↦ by
    have hmul : ‖z k * starRingEnd ℂ (ζ k)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (z k), norm_nonneg (ζ k),
        mem_unitPolydisc_iff.mp hz k, mem_unitPolydisc_iff.mp hζ k]
    have hlt : (z k * starRingEnd ℂ (ζ k)).re < 1 := (Complex.re_le_norm _).trans_lt hmul
    simp only [Complex.sub_re, Complex.one_re]; linarith
  let M : (Fin n → ℂ) → ℂ := fun z ↦
    Complex.log C' - ∑ k : Fin n, Complex.log (1 - z k * starRingEnd ℂ (ζ k))
  have hsum_cont : ∀ s : Finset (Fin n),
      ContinuousOn (fun z : Fin n → ℂ ↦ ∑ k ∈ s, Complex.log (1 - z k * starRingEnd ℂ (ζ k)))
        (unitPolydisc n) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine ContinuousOn.add (fun z hz ↦ ?_) ih
      let q : (Fin n → ℂ) → ℂ := fun w ↦ 1 - w a * starRingEnd ℂ (ζ a)
      have hq_cont : ContinuousAt q z :=
        (continuous_const.sub ((continuous_apply a).mul continuous_const)).continuousAt
      have hlog_cont : ContinuousAt Complex.log (q z) :=
        (Complex.differentiableAt_log
          (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos z hz a)))).continuousAt
      exact (ContinuousAt.comp hlog_cont hq_cont).continuousWithinAt
  have hM_exp : ∀ z ∈ unitPolydisc n, Complex.exp (M z) = g z := fun z hz ↦ by
    dsimp only [M]
    rw [Complex.exp_sub, Complex.exp_log hC', Complex.exp_sum, div_eq_mul_inv,
      ← Finset.prod_inv_distrib, hg_eq, PolydiscHardy.smul_apply,
      polydiscSzegoKernelVec_apply_of_mem n hζ hz, polydiscSzegoKernel_def]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Complex.exp_log fun h0 ↦ (hre_pos z hz k).ne' (by rw [h0, Complex.zero_re])]
  let D : (Fin n → ℂ) → ℂ := fun z ↦ ((p : ℂ) / 2) * L z - M z
  have hD_cont : ContinuousOn D (unitPolydisc n) :=
    (continuousOn_const.mul hL_diff.continuousOn).sub (continuousOn_const.sub (hsum_cont _))
  have hD_exp : ∀ z ∈ unitPolydisc n, Complex.exp (D z) = 1 := fun z hz ↦ by
    have hpcast : ((p : ℂ) / 2) = (((p / 2 : ℝ) : ℂ)) := by push_cast; rfl
    dsimp only [D]
    rw [hpcast, Complex.exp_sub, ← hg_exp z hz, hM_exp z hz,
      div_self (by rw [hg_exp z hz]; exact Complex.exp_ne_zero _)]
  let Dsub : unitPolydisc n → ℂ := fun z ↦ D z.1
  have hDsub_cont : Continuous Dsub := hD_cont.comp_continuous continuous_subtype_val fun z ↦ z.2
  have hD_loc : IsLocallyConstant Dsub :=
    (IsLocallyConstant.iff_eventually_eq Dsub).mpr fun z₀ ↦ by
      have hcont_im : Continuous fun z : unitPolydisc n ↦ |(Dsub z - Dsub z₀).im| :=
        continuous_abs.comp (Complex.continuous_im.comp (hDsub_cont.sub continuous_const))
      have hnear : ∀ᶠ z : unitPolydisc n in 𝓝 z₀, |(Dsub z - Dsub z₀).im| < Real.pi :=
        (hcont_im.continuousAt (x := z₀)).eventually
          (Iio_mem_nhds (by
            dsimp only; rw [sub_self, Complex.zero_im, abs_zero]; exact Real.pi_pos))
      refine hnear.mono fun z hz ↦ sub_eq_zero.mp ?_
      have hexp : Complex.exp (Dsub z - Dsub z₀) = 1 := by
        dsimp only [Dsub]; rw [Complex.exp_sub, hD_exp z.1 z.2, hD_exp z₀.1 z₀.2, div_one]
      have hlog := Complex.log_exp (by linarith [(abs_lt.mp hz).1]) (abs_lt.mp hz).2.le
      rwa [hexp, Complex.log_one, eq_comm] at hlog
  have : PreconnectedSpace (unitPolydisc n) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_unitPolydisc n).isPreconnected
  let C : ℂ := Complex.exp ((2 / (p : ℂ)) * (D 0 + Complex.log C'))
  refine ⟨C, Complex.exp_ne_zero _, PolydiscHardy.ext fun z hz ↦ ?_⟩
  have hd : D z = D 0 := hD_loc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨0, zero_mem_unitPolydisc n⟩
  have hd' : ((p : ℂ) / 2) * L z -
      (Complex.log C' - ∑ k : Fin n, Complex.log (1 - z k * starRingEnd ℂ (ζ k))) = D 0 := hd
  have hLz : L z = (2 / (p : ℂ)) * (D 0 + Complex.log C') +
      ∑ k : Fin n, Complex.log (1 - z k * starRingEnd ℂ (ζ k)) * (-(2 / (p : ℂ))) := by
    rw [← Finset.sum_mul]
    calc L z = (2 / (p : ℂ)) * (((p : ℂ) / 2) * L z) := by field_simp [hp_c]
      _ = (2 / (p : ℂ)) * (D 0 + (Complex.log C' -
            ∑ k : Fin n, Complex.log (1 - z k * starRingEnd ℂ (ζ k)))) := by
          congr 1; linear_combination hd'
      _ = (2 / (p : ℂ)) * (D 0 + Complex.log C') +
            (∑ k : Fin n, Complex.log (1 - z k * starRingEnd ℂ (ζ k))) * (-(2 / (p : ℂ))) := by
          ring
  rw [PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem p n hζ hz,
    ← hL_exp z hz, hLz, Complex.exp_add, Complex.exp_sum, polydiscSzegoPower_def]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (Complex.cpow_def_of_ne_zero
    (fun h0 ↦ (hre_pos z hz k).ne' (by rw [h0, Complex.zero_re])) _).symm

end ZeroFreePowerBranch

/-! ### Section 3: Non-Vacuity Sanity Checks -/

section SanityChecks

example {ζ : Fin 2 → ℂ} (hζ : ζ ∈ unitPolydisc 2) :
    ContinuousOn (fun z : ℂ ↦ ∫ w : ℂ, ∏ _ : Fin 2,
        ‖polydiscSzegoPowerVec 1 2 hζ (Fin.cons z (fun _ : Fin 1 ↦ w))‖ ^ (1 : ℝ)
      ∂normWeightedDiskMeasure ((2 : ℝ) - 2)) (Metric.ball (0 : ℂ) 1) :=
  continuousOn_bergmanSliceIntegral_two (m := 2) (p := fun _ ↦ 1) le_rfl
    (fun _ ↦ polydiscSzegoPowerVec 1 2 hζ)

example {ζ : Fin 2 → ℂ} (hζ : ζ ∈ unitPolydisc 2) :
    ∃ (g : PolydiscHardy 2 2) (L : (Fin 2 → ℂ) → ℂ),
      DifferentiableOn ℂ L (unitPolydisc 2) ∧
      (∀ z ∈ unitPolydisc 2, Complex.exp (L z) = polydiscSzegoPowerVec 1 2 hζ z ∧
        g z = Complex.exp ((((1 : ℝ) / 2 : ℝ) : ℂ) * L z) ∧
        ‖g z‖ ^ 2 = ‖polydiscSzegoPowerVec 1 2 hζ z‖ ^ (1 : ℝ)) ∧
      ‖g‖ ^ 2 = ‖polydiscSzegoPowerVec 1 2 hζ‖ ^ (1 : ℝ) :=
  exists_polydiscHardyTwo_power_branch (polydiscSzegoPowerVec 1 2 hζ) fun z hz ↦ by
    rw [polydiscSzegoPowerVec_apply_of_mem 1 2 hζ hz]
    exact polydiscSzegoPower_ne_zero_of_mem zero_lt_one hz hζ

end SanityChecks

end Papers.arxiv_1105_4374

end
