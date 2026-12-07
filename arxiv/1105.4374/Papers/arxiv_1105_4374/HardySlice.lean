/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v3, https://arxiv.org/abs/1105.4374v3. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1105_4374.Defs
public import Papers.arxiv_1105_4374.LogSubharmonic
public import Papers.arxiv_1105_4374.RonkinVitali

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Polydisc Hardy Coordinate Slices and Zygmund–Vitali Log-Subharmonicity

Formalizes coordinate slices of multivariable Hardy functions on the unit polydisc, explicit
Hardy–Littlewood slice estimates, slice continuity via both quantitative `dslope` estimates and
Zygmund locally uniform holomorphic boundary slices paired with Vitali convergence, and logarithmic
subharmonicity and radial-mean properties of the slice boundary integral.

## Main declarations

* `differentiableOn_cons_slice`, `polydiscRadialMean_cons_slice_le`,
  `satisfiesPolydiscHardyBound_cons_slice`, `hardySliceLeft`, `hardySliceLeft_def`,
  `hardySliceLeft_apply_of_mem`, `hardySliceLeft_apply_of_notMem`,
  `norm_hardySliceLeft_rpow_le`, `norm_hardySliceLeft_rpow_le_two_div`, `norm_hardySliceLeft_le`.
* `hardySliceMean`, `hardySliceMean_def`, `hardySliceMean_of_mem`, `hardySliceMean_of_notMem`,
  `hardySliceMean_eq_norm_rpow`, `hardySliceMeanTwo`, `hardySliceMeanTwo_eq_hardySliceMean`.
* `norm_hardySliceLeft_sub_rpow_le`, `tendsto_hardySliceLeft`, `continuousOn_hardySliceMean`,
  `continuousOn_hardySliceMeanTwo`.
* `ae_tendstoLocallyUniformlyOn_hardySlice`,
  `unifIntegrable_norm_radialBoundaryValue_hardySliceLeft_rpow`,
  `ae_tendsto_norm_radialBoundaryValue_hardySliceLeft_rpow`, `tendsto_hardySliceMean_of_vitali`.
* `hardySliceMeanApprox`, `isLogSubharmonicOn_hardySliceMeanApprox`,
  `isLogSubharmonicOn_hardySliceMean`, `integral_circle_hardySliceMean_le_norm_rpow`,
  `tendsto_integral_circle_hardySliceMean`, `iSup_integral_circle_hardySliceMean`.

## Source correspondence

* `main.tex` lines 666–711 (Lemma 2.5, Eq. (2.3),
  Zygmund XVII 5.16, and Vitali continuity of `φ`).

## Formalization notes

None for the results in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

/-! ### Section 1: Coordinate Slices and Hardy–Littlewood Slice Bounds -/

section CoordinateSlices

private lemma differentiable_cons_right_polydisc {d : ℕ} (z : ℂ) :
    Differentiable ℂ (fun w : Fin d → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) z w) :=
  differentiable_pi.mpr fun i ↦
    Fin.cases (differentiable_const z) (fun j ↦ differentiable_apply j) i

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

private lemma tendsto_one_sub_inv_add_two :
    (∀ k : ℕ, 1 - ((k : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝[<] (1 : ℝ)) := by
  have hm : ∀ k : ℕ, 1 - ((k : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
    exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hk), sub_lt_self 1 (inv_pos.mpr (by positivity))⟩
  refine ⟨hm, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hm k).2⟩⟩
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))

private lemma continuous_joint_cons_norm_rpow {p : ℝ} (hp : 0 < p) {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
        ‖f (polydiscRadialPoint (Fin.cons (α := fun _ ↦ ℝ) r (fun _ ↦ s)) θ)‖ ^ p) ∧
      Integrable (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
        ‖f (Fin.cons ((r : ℂ) * PolydiscHardyCore.circleChar q.1)
          (polydiscRadialPoint (fun _ ↦ s) q.2))‖ ^ p)
        (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure d)) := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hc : Continuous fun θ : Fin (d + 1) → AddCircle (1 : ℝ) ↦
      ‖f (polydiscRadialPoint (Fin.cons (α := fun _ ↦ ℝ) r (fun _ ↦ s)) θ)‖ ^ p :=
    ((f.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun i ↦
        Fin.cases hr (fun _ ↦ hs) i)).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hint : Integrable (fun q : AddCircle (1 : ℝ) × (Fin d → AddCircle (1 : ℝ)) ↦
      ‖f (polydiscRadialPoint (Fin.cons (α := fun _ ↦ ℝ) r (fun _ ↦ s))
        (Fin.cons (α := fun _ ↦ AddCircle (1 : ℝ)) q.1 q.2))‖ ^ p)
      (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure d)) :=
    (hc.comp (continuous_pi fun i ↦ Fin.cases continuous_fst
      (fun j ↦ (continuous_apply j).comp continuous_snd) i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa only [PolydiscHardy.polydiscRadialPoint_cons] using And.intro hc hint

/-- Fixing the first coordinate `z ∈ ball 0 1` of `f : PolydiscHardy p (d + 1)` yields a
holomorphic function on `unitPolydisc d`. -/
theorem differentiableOn_cons_slice {p : ℝ} {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) (unitPolydisc d) :=
  f.differentiableOn.comp (differentiable_cons_right_polydisc z).differentiableOn
    fun _ hw ↦ cons_mem_unitPolydisc hz hw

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

/-- Diagonal radial-mean bound for a coordinate slice `w ↦ f (Fin.cons z w)` of
`f : PolydiscHardy p (d + 1)`. -/
theorem polydiscRadialMean_cons_slice_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) (fun _ ↦ s) ≤
      ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hR_step : ∀ R ∈ Set.Ioo ‖z‖ 1,
      polydiscRadialMean p (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) (fun _ ↦ s) ≤
        ((R + ‖z‖) / (R - ‖z‖)) * ‖f‖ ^ p := fun R ⟨hzR, hR1⟩ ↦ by
    have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR.le
    obtain ⟨hcont_joint, hprod⟩ := continuous_joint_cons_norm_rpow hp f ⟨hR0, hR1⟩ hs
    have hcont_lhs : Continuous fun η : Fin d → AddCircle (1 : ℝ) ↦
        ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p :=
      (((differentiableOn_cons_slice f hz).continuousOn.comp_continuous
        (continuous_polydiscRadialPoint _)
        (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ hs)).norm).rpow_const fun _ ↦ Or.inr hp.le
    calc polydiscRadialMean p (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) (fun _ ↦ s)
        ≤ ∫ η, ((R + ‖z‖) / (R - ‖z‖)) *
            (∫ θ₀, ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
              (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p
              ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure d := by
          rw [polydiscRadialMean_def]
          exact integral_mono (hcont_lhs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
            (hprod.integral_prod_right.const_mul _) fun η ↦
            oneDim_norm_rpow_le_circleIntegral hp
              (g := fun ζ ↦ f (Fin.cons ζ (polydiscRadialPoint (fun _ ↦ s) η)))
              (f.differentiableOn.comp (differentiable_cons_left_polydisc _).differentiableOn
                fun ζ hζ ↦ cons_mem_unitPolydisc hζ
                  (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)) hzR hR1
      _ = ((R + ‖z‖) / (R - ‖z‖)) *
            polydiscRadialMean p f (Fin.cons (α := fun _ ↦ ℝ) R (fun _ ↦ s)) := by
          rw [integral_const_mul, polydiscRadialMean_def,
            PolydiscHardy.integral_polydiscTorusMeasure_succ_right hcont_joint]
          simp only [PolydiscHardy.polydiscRadialPoint_cons]
      _ ≤ ((R + ‖z‖) / (R - ‖z‖)) * ‖f‖ ^ p :=
          mul_le_mul_of_nonneg_left
            (f.polydiscRadialMean_le_norm_rpow fun i ↦ Fin.cases ⟨hR0, hR1⟩ (fun _ ↦ hs) i)
            (div_nonneg (by positivity) (sub_pos.mpr hzR).le)
  have hc : ContinuousAt (fun R : ℝ ↦ ((R + ‖z‖) / (R - ‖z‖)) * ‖f‖ ^ p) 1 :=
    (((continuousAt_id.add continuousAt_const).div
      (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hz1).ne').mul continuousAt_const)
  have hmem : Set.Ioo ‖z‖ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hz1
  exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Eventually.mono hmem fun R hR ↦ hR_step R hR)

/-- For `f : PolydiscHardy p (d + 1)` and `z ∈ ball 0 1`, the coordinate slice
`w ↦ f (Fin.cons z w)` satisfies `SatisfiesPolydiscHardyBound p d`. -/
theorem satisfiesPolydiscHardyBound_cons_slice {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    SatisfiesPolydiscHardyBound p d (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) :=
  (satisfiesPolydiscHardyBound_iff_diag Fact.out d (differentiableOn_cons_slice f hz)).mpr
    ⟨((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p, fun _ hs ↦ polydiscRadialMean_cons_slice_le f hz hs⟩

/-- Coordinate slice `w ↦ f (Fin.cons z w)` of `f : PolydiscHardy p (d + 1)` at
`z ∈ Metric.ball (0 : ℂ) 1`, bundled as an element of `PolydiscHardy p d`. -/
def hardySliceLeft {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : PolydiscHardy p d :=
  PolydiscHardy.mkOfDifferentiableOn (fun w : Fin d → ℂ ↦ f (Fin.cons z w))
    (differentiableOn_cons_slice f hz) (satisfiesPolydiscHardyBound_cons_slice f hz)

/-- Unapplied definitional equation for `hardySliceLeft`. -/
theorem hardySliceLeft_def {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceLeft f hz =
      PolydiscHardy.mkOfDifferentiableOn (fun w : Fin d → ℂ ↦ f (Fin.cons z w))
        (differentiableOn_cons_slice f hz) (satisfiesPolydiscHardyBound_cons_slice f hz) := by
  rfl

@[simp, grind =]
theorem hardySliceLeft_apply_of_mem {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {w : Fin d → ℂ} (hw : w ∈ unitPolydisc d) :
    hardySliceLeft f hz w = f (Fin.cons z w) := by
  exact PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hw

@[simp, grind =]
theorem hardySliceLeft_apply_of_notMem {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {w : Fin d → ℂ} (hw : w ∉ unitPolydisc d) :
    hardySliceLeft f hz w = 0 :=
  (hardySliceLeft f hz).eq_zero_of_notMem hw

@[simp] theorem hardySliceLeft_zero {p : ℝ} [Fact (0 < p)] {d : ℕ}
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceLeft (0 : PolydiscHardy p (d + 1)) hz = 0 := by ext w hw; simp [hw]

@[simp] theorem hardySliceLeft_add {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f g : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceLeft (f + g) hz = hardySliceLeft f hz + hardySliceLeft g hz := by ext w hw; simp [hw]

@[simp] theorem hardySliceLeft_sub {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f g : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceLeft (f - g) hz = hardySliceLeft f hz - hardySliceLeft g hz := by
  ext w hw; simp [hw, PolydiscHardy.sub_apply]

@[simp] theorem hardySliceLeft_smul {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (c : ℂ) (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceLeft (c • f) hz = c • hardySliceLeft f hz := by ext w hw; simp [hw]

private lemma polydiscRadialMean_hardySliceLeft {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : Fin d → ℝ} (hr : ∀ i, r i ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p (hardySliceLeft f hz) r =
      polydiscRadialMean p (fun w : Fin d → ℂ ↦ f (Fin.cons z w)) r := by
  rw [polydiscRadialMean_def, polydiscRadialMean_def]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  dsimp only; rw [hardySliceLeft_apply_of_mem f hz (polydiscRadialPoint_mem_unitPolydisc hr η)]

/-- Sharp Poisson–Hardy–Littlewood slice norm bound:
`‖hardySliceLeft f hz‖ ^ p ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p`. -/
theorem norm_hardySliceLeft_rpow_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖hardySliceLeft f hz‖ ^ p ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p := by
  rw [norm_rpow_eq_iSup_diag (hardySliceLeft f hz)]
  refine ciSup_le fun s ↦ ?_
  rw [polydiscRadialMean_hardySliceLeft f hz fun _ ↦ s.2]
  exact polydiscRadialMean_cons_slice_le f hz s.2

/-- Hardy–Littlewood slice `p`-th power growth bound:
`‖hardySliceLeft f hz‖ ^ p ≤ 2 * (1 - ‖z‖)⁻¹ * ‖f‖ ^ p`. -/
theorem norm_hardySliceLeft_rpow_le_two_div {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖hardySliceLeft f hz‖ ^ p ≤ 2 * (1 - ‖z‖)⁻¹ * ‖f‖ ^ p := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine (norm_hardySliceLeft_rpow_le f hz).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (PolydiscHardy.norm_nonneg f) p))
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (sub_pos.mpr hz1).le)

/-- Hardy–Littlewood slice norm bound:
`‖hardySliceLeft f hz‖ ≤ 2 ^ (1 / p) * (1 - ‖z‖) ^ (-(1 / p)) * ‖f‖`. -/
theorem norm_hardySliceLeft_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖hardySliceLeft f hz‖ ≤ (2 : ℝ) ^ (1 / p) * (1 - ‖z‖) ^ (-(1 / p)) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hle := Real.rpow_le_rpow
    (Real.rpow_nonneg (PolydiscHardy.norm_nonneg (hardySliceLeft f hz)) p)
    (norm_hardySliceLeft_rpow_le_two_div f hz) (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg zero_le_two (inv_nonneg.mpr h1z.le))
      (Real.rpow_nonneg (PolydiscHardy.norm_nonneg f) p),
    Real.mul_rpow zero_le_two (inv_nonneg.mpr h1z.le), Real.inv_rpow h1z.le,
    ← Real.rpow_neg h1z.le, ← Real.rpow_mul (PolydiscHardy.norm_nonneg f),
    mul_one_div_cancel hp.ne', Real.rpow_one] at hle

end CoordinateSlices

/-! ### Section 2: Slice Mean, Quantitative Continuity, and Blaschke Factorization -/

section SliceMeanAndContinuity

/-- Boundary `L^p` mean `φ(z) = ∫_{T^d} |f(z, ω)|^p dm_d(ω)` of `hardySliceLeft f hz` for
`z ∈ ball 0 1`, extended by `0` outside `ball 0 1`. -/
def hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1)) (z : ℂ) : ℝ :=
  if hz : ‖z‖ < 1 then
    ∫ η, ‖radialBoundaryValue (hardySliceLeft f (mem_ball_zero_iff.mpr hz)) η‖ ^ p
      ∂polydiscTorusMeasure d
  else 0

/-- Unapplied definitional equation for `hardySliceMean`. -/
theorem hardySliceMean_def {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1)) :
    hardySliceMean f = fun z ↦
      if hz : ‖z‖ < 1 then
        ∫ η, ‖radialBoundaryValue (hardySliceLeft f (mem_ball_zero_iff.mpr hz)) η‖ ^ p
          ∂polydiscTorusMeasure d
      else 0 := by rfl

@[simp, grind =]
theorem hardySliceMean_of_mem {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMean f z =
      ∫ η, ‖radialBoundaryValue (hardySliceLeft f hz) η‖ ^ p ∂polydiscTorusMeasure d := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [hardySliceMean, hz', ↓reduceDIte]

@[simp, grind =]
theorem hardySliceMean_of_notMem {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : hardySliceMean f z = 0 := by
  have hz' : ¬ ‖z‖ < 1 := mt mem_ball_zero_iff.mpr hz
  simp only [hardySliceMean, hz', ↓reduceDIte]

/-- `hardySliceMean f z` is nonnegative everywhere on `ℂ`. -/
theorem hardySliceMean_nonneg {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    (z : ℂ) : 0 ≤ hardySliceMean f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [hardySliceMean_of_mem f hz]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  · rw [hardySliceMean_of_notMem f hz]

/-- Inside `ball 0 1`, `hardySliceMean f z` equals `‖hardySliceLeft f hz‖ ^ p`. -/
theorem hardySliceMean_eq_norm_rpow {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMean f z = ‖hardySliceLeft f hz‖ ^ p := by
  rw [hardySliceMean_of_mem f hz,
    integral_norm_radialBoundaryValue_rpow_eq_norm_rpow (hardySliceLeft f hz)]

/-- Poisson–Hardy–Littlewood upper bound on `hardySliceMean f z` inside `ball 0 1`. -/
theorem hardySliceMean_le {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMean f z ≤ ((1 + ‖z‖) / (1 - ‖z‖)) * ‖f‖ ^ p :=
  (hardySliceMean_eq_norm_rpow f hz).trans_le (norm_hardySliceLeft_rpow_le f hz)

/-- Growth bound `hardySliceMean f z ≤ 2 * (1 - ‖z‖)⁻¹ * ‖f‖ ^ p` inside `ball 0 1`. -/
theorem hardySliceMean_le_two_div {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMean f z ≤ 2 * (1 - ‖z‖)⁻¹ * ‖f‖ ^ p :=
  (hardySliceMean_eq_norm_rpow f hz).trans_le (norm_hardySliceLeft_rpow_le_two_div f hz)

/-- Bidisc slice boundary integral `φ(z) = ∫_{AddCircle 1} |f(z, e^{2πiη})|^p dη` on
`PolydiscHardyCore.unitCircleMeasure`, extended by `0` outside `ball 0 1`. -/
def hardySliceMeanTwo {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2) (z : ℂ) : ℝ :=
  if hz : ‖z‖ < 1 then
    ∫ η : AddCircle (1 : ℝ),
      ‖radialBoundaryValue (hardySliceLeft f (mem_ball_zero_iff.mpr hz)) (fun _ : Fin 1 ↦ η)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure
  else 0

/-- Unapplied definitional equation for `hardySliceMeanTwo`. -/
theorem hardySliceMeanTwo_def {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2) :
    hardySliceMeanTwo f = fun z ↦
      if hz : ‖z‖ < 1 then
        ∫ η : AddCircle (1 : ℝ),
          ‖radialBoundaryValue (hardySliceLeft f (mem_ball_zero_iff.mpr hz))
            (fun _ : Fin 1 ↦ η)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure
      else 0 := by rfl

@[simp, grind =]
theorem hardySliceMeanTwo_of_mem {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMeanTwo f z =
      ∫ η : AddCircle (1 : ℝ),
        ‖radialBoundaryValue (hardySliceLeft f hz) (fun _ : Fin 1 ↦ η)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  simp only [hardySliceMeanTwo, hz', ↓reduceDIte]

@[simp, grind =]
theorem hardySliceMeanTwo_of_notMem {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : hardySliceMeanTwo f z = 0 := by
  have hz' : ¬ ‖z‖ < 1 := mt mem_ball_zero_iff.mpr hz
  simp only [hardySliceMeanTwo, hz', ↓reduceDIte]

/-- `hardySliceMeanTwo` coincides with `hardySliceMean` (`d = 1`). -/
theorem hardySliceMeanTwo_eq_hardySliceMean {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2)
    (z : ℂ) : hardySliceMeanTwo f z = hardySliceMean f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [hardySliceMeanTwo_of_mem f hz, hardySliceMean_of_mem f hz,
      integral_polydiscTorusMeasure_one]
  · rw [hardySliceMeanTwo_of_notMem f hz, hardySliceMean_of_notMem f hz]

private lemma rpow_add_le_mul_add {p : ℝ} (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb)
          (by linarith [le_max_left a b, le_max_right a b]) hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
      · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]

private lemma oneDim_sub_norm_rpow_le_circleIntegral {p : ℝ} (hp : 0 < p)
    {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) (hR1 : R < 1)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {z z₀ : ℂ} (hz : ‖z‖ ≤ r₀) (hz₀ : ‖z₀‖ ≤ r₀) :
    ‖g z - g z₀‖ ^ p ≤
      (((R - r₀)⁻¹ ^ p * ((R + r₀) / (R - r₀)) *
          ((2 : ℝ) ^ p * (1 + (R + r₀) / (R - r₀))))) * ‖z - z₀‖ ^ p *
        ∫ θ₀ : AddCircle (1 : ℝ), ‖g ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hR_pos : 0 < R := lt_of_le_of_lt hr₀ hrR
  have hd_pos : 0 < R - r₀ := sub_pos.mpr hrR
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz₀.trans_lt (hrR.trans hR1))
  let cR : AddCircle (1 : ℝ) → ℂ := fun θ₀ ↦ (R : ℂ) * PolydiscHardyCore.circleChar θ₀
  let κ : ℝ := (R + r₀) / (R - r₀)
  let Q : ℂ → ℂ := dslope g z₀
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz₀_ball)).mpr hg
  have hR_mem : ∀ θ₀, cR θ₀ ∈ Metric.ball (0 : ℂ) 1 := mul_circleChar_mem_ball hR_pos.le hR1
  have hint_cR : ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1) →
      Integrable (fun θ₀ ↦ ‖u (cR θ₀)‖ ^ p) PolydiscHardyCore.unitCircleMeasure := fun {u} hu ↦
    (((hu.continuousOn.comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hR_mem).norm).rpow_const
      fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt_le : ∀ {u : ℂ → ℂ}, DifferentiableOn ℂ u (Metric.ball (0 : ℂ) 1) →
      ∀ {w : ℂ}, ‖w‖ ≤ r₀ → ‖u w‖ ^ p ≤ κ * ∫ θ₀, ‖u (cR θ₀)‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := fun {u} hu {w} hw ↦
    (oneDim_norm_rpow_le_circleIntegral hp hu (hw.trans_lt hrR) hR1).trans
      (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (by linarith) hd_pos (by linarith))
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
  have hQ_sphere : ∀ θ₀, ‖Q (cR θ₀)‖ ^ p ≤
      (R - r₀)⁻¹ ^ p * ((2 : ℝ) ^ p * (‖g (cR θ₀)‖ ^ p + ‖g z₀‖ ^ p)) := fun θ₀ ↦ by
    have hnorm_cR : ‖cR θ₀‖ = R := by
      simp [cR, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, PolydiscHardyCore.norm_circleChar]
    have hsub_ge : R - r₀ ≤ ‖cR θ₀ - z₀‖ := by
      linarith [norm_sub_norm_le (cR θ₀) z₀]
    have hid := congrArg norm (sub_smul_dslope g z₀ (cR θ₀))
    rw [smul_eq_mul, norm_mul] at hid
    have hQ_le : ‖Q (cR θ₀)‖ ≤ (R - r₀)⁻¹ * (‖g (cR θ₀)‖ + ‖g z₀‖) := by
      rw [inv_mul_eq_div, le_div_iff₀ hd_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hsub_ge (norm_nonneg _)).trans
        (hid.trans_le (norm_sub_le _ _))
    calc ‖Q (cR θ₀)‖ ^ p ≤ ((R - r₀)⁻¹ * (‖g (cR θ₀)‖ + ‖g z₀‖)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hQ_le hp.le
      _ = (R - r₀)⁻¹ ^ p * (‖g (cR θ₀)‖ + ‖g z₀‖) ^ p :=
          Real.mul_rpow (inv_nonneg.mpr hd_pos.le) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (R - r₀)⁻¹ ^ p * ((2 : ℝ) ^ p * (‖g (cR θ₀)‖ ^ p + ‖g z₀‖ ^ p)) :=
          mul_le_mul_of_nonneg_left (rpow_add_le_mul_add hp (norm_nonneg _) (norm_nonneg _))
            (Real.rpow_nonneg (inv_nonneg.mpr hd_pos.le) p)
  have hint_Q_le : (∫ θ₀, ‖Q (cR θ₀)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) ≤
      ((R - r₀)⁻¹ ^ p * ((2 : ℝ) ^ p * (1 + κ))) *
        ∫ θ₀, ‖g (cR θ₀)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
    calc ∫ θ₀, ‖Q (cR θ₀)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure
        ≤ ∫ θ₀, ((R - r₀)⁻¹ ^ p * (2 : ℝ) ^ p) * (‖g (cR θ₀)‖ ^ p + ‖g z₀‖ ^ p)
            ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_mono (hint_cR hQ_diff)
            (((hint_cR hg).add (integrable_const _)).const_mul _) fun θ₀ ↦ by
              simpa [mul_assoc] using hQ_sphere θ₀
      _ = ((R - r₀)⁻¹ ^ p * (2 : ℝ) ^ p) *
            ((∫ θ₀, ‖g (cR θ₀)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) + ‖g z₀‖ ^ p) := by
          rw [integral_const_mul, integral_add (hint_cR hg) (integrable_const _), integral_const,
            probReal_univ, one_smul]
      _ ≤ ((R - r₀)⁻¹ ^ p * ((2 : ℝ) ^ p * (1 + κ))) *
            ∫ θ₀, ‖g (cR θ₀)‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure := by
          have : 0 ≤ (R - r₀)⁻¹ ^ p * (2 : ℝ) ^ p := by positivity
          nlinarith [hpt_le hg hz₀]
  have hid_z : ‖g z - g z₀‖ ^ p = ‖z - z₀‖ ^ p * ‖Q z‖ ^ p := by
    rw [← sub_smul_dslope g z₀ z, smul_eq_mul, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hQ_comb := (hpt_le hQ_diff hz).trans
    (mul_le_mul_of_nonneg_left hint_Q_le (div_nonneg (by positivity) hd_pos.le))
  rw [hid_z]
  nlinarith [mul_le_mul_of_nonneg_left hQ_comb (Real.rpow_nonneg (norm_nonneg (z - z₀)) p)]

/-- Quantitative local slice continuity in `PolydiscHardy p d`: on any closed disc
`closedBall 0 r₀` (`0 ≤ r₀ < 1`), `z ↦ hardySliceLeft f hz` satisfies
`‖hardySliceLeft f hz - hardySliceLeft f hz₀‖ ^ p ≤ C * ‖z - z₀‖ ^ p * ‖f‖ ^ p`. -/
theorem norm_hardySliceLeft_sub_rpow_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    {r₀ : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : PolydiscHardy p (d + 1)) {z z₀ : ℂ}
      (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1),
      z ∈ Metric.closedBall (0 : ℂ) r₀ → z₀ ∈ Metric.closedBall (0 : ℂ) r₀ →
      ‖hardySliceLeft f hz - hardySliceLeft f hz₀‖ ^ p ≤ C * ‖z - z₀‖ ^ p * ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  let R : ℝ := (1 + r₀) / 2
  have hrR : r₀ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := hr₀0.trans hrR.le
  let C : ℝ := (R - r₀)⁻¹ ^ p * ((R + r₀) / (R - r₀)) *
    ((2 : ℝ) ^ p * (1 + (R + r₀) / (R - r₀)))
  have hC_nn : 0 ≤ C := by
    have : 0 < R - r₀ := sub_pos.mpr hrR
    have : 0 ≤ (R + r₀) / (R - r₀) := div_nonneg (by positivity) this.le
    dsimp [C]; positivity
  refine ⟨C, hC_nn, fun f {z z₀} hz hz₀ hzr hz₀r ↦ ?_⟩
  rw [norm_rpow_eq_iSup_diag (hardySliceLeft f hz - hardySliceLeft f hz₀)]
  refine ciSup_le fun s ↦ ?_
  have hs := s.2
  obtain ⟨hcont_joint, hprod⟩ := continuous_joint_cons_norm_rpow hp f ⟨hR0, hR1⟩ hs
  have hcont_lhs : Continuous fun η : Fin d → AddCircle (1 : ℝ) ↦
      ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s.1) η)) -
        f (Fin.cons z₀ (polydiscRadialPoint (fun _ ↦ s.1) η))‖ ^ p :=
    ((((differentiableOn_cons_slice f hz).continuousOn.comp_continuous
      (continuous_polydiscRadialPoint _) (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ hs)).sub
      ((differentiableOn_cons_slice f hz₀).continuousOn.comp_continuous
        (continuous_polydiscRadialPoint _)
        (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ hs))).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hmean_eq : polydiscRadialMean p (hardySliceLeft f hz - hardySliceLeft f hz₀)
      (fun _ ↦ s.1) = ∫ η, ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s.1) η)) -
        f (Fin.cons z₀ (polydiscRadialPoint (fun _ ↦ s.1) η))‖ ^ p ∂polydiscTorusMeasure d := by
    rw [polydiscRadialMean_def]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by
      simp [PolydiscHardy.sub_apply, polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η])
  rw [hmean_eq]
  calc ∫ η, ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s.1) η)) -
          f (Fin.cons z₀ (polydiscRadialPoint (fun _ ↦ s.1) η))‖ ^ p ∂polydiscTorusMeasure d
      ≤ ∫ η, (C * ‖z - z₀‖ ^ p) *
          (∫ θ₀, ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
            (polydiscRadialPoint (fun _ ↦ s.1) η))‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure d :=
        integral_mono (hcont_lhs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          (hprod.integral_prod_right.const_mul (C * ‖z - z₀‖ ^ p)) fun η ↦
          oneDim_sub_norm_rpow_le_circleIntegral hp hr₀0 hrR hR1
            (f.differentiableOn.comp (differentiable_cons_left_polydisc _).differentiableOn
              fun ζ hζ ↦ cons_mem_unitPolydisc hζ
                (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η))
            (mem_closedBall_zero_iff.mp hzr) (mem_closedBall_zero_iff.mp hz₀r)
    _ = (C * ‖z - z₀‖ ^ p) *
          polydiscRadialMean p f (Fin.cons (α := fun _ ↦ ℝ) R (fun _ ↦ s.1)) := by
        rw [integral_const_mul, polydiscRadialMean_def,
          PolydiscHardy.integral_polydiscTorusMeasure_succ_right hcont_joint]
        simp only [PolydiscHardy.polydiscRadialPoint_cons]
    _ ≤ C * ‖z - z₀‖ ^ p * ‖f‖ ^ p :=
        mul_le_mul_of_nonneg_left
          (f.polydiscRadialMean_le_norm_rpow fun i ↦ Fin.cases ⟨hR0, hR1⟩ (fun _ ↦ hs) i)
          (mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) p))

/-- As `z k → z₀` in `Metric.ball (0 : ℂ) 1`, the slices `hardySliceLeft f (hz k)` converge in
`PolydiscHardy p d` to `hardySliceLeft f hz₀`. -/
theorem tendsto_hardySliceLeft {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (htend : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun k ↦ hardySliceLeft f (hz k)) atTop (𝓝 (hardySliceLeft f hz₀)) := by
  have hp : 0 < p := Fact.out
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let r₀ : ℝ := (1 + ‖z₀‖) / 2
  obtain ⟨C, _, hC⟩ := norm_hardySliceLeft_sub_rpow_le (p := p) (d := d)
    (show 0 ≤ r₀ by dsimp [r₀]; positivity) (show r₀ < 1 by dsimp [r₀]; linarith)
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff]; dsimp [r₀]; linarith
  have hev_cb : ∀ᶠ k in atTop, z k ∈ Metric.closedBall (0 : ℂ) r₀ :=
    (htend.eventually (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]; dsimp [r₀]; linarith))).mono fun _ hk ↦ ball_subset_closedBall hk
  have h0 : Tendsto (fun k ↦ ‖z k - z₀‖ ^ p) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
      ((Real.continuous_rpow_const hp.le).tendsto 0).comp
        (tendsto_iff_norm_sub_tendsto_zero.mp htend)
  have hrpow := squeeze_zero' (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p)
    (hev_cb.mono fun k hk ↦ hC f (hz k) hz₀ hk hz₀_cb)
    (by simpa using (h0.const_mul C).mul_const (‖f‖ ^ p))
  have hcomp := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp hrpow
  rw [Real.zero_rpow (one_div_pos.mpr hp).ne'] at hcomp
  have hnorm_zero : Tendsto (fun k ↦ ‖hardySliceLeft f (hz k) - hardySliceLeft f hz₀‖)
      atTop (𝓝 0) := hcomp.congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [(PolydiscHardy.nhds_hasBasis (hardySliceLeft f hz₀)).tendsto_right_iff]
  intro ε hε
  exact (hnorm_zero.eventually (Iio_mem_nhds hε)).mono fun k hk ↦ by
    change ‖hardySliceLeft f hz₀ - hardySliceLeft f (hz k)‖ < ε
    rwa [PolydiscHardy.norm_sub_rev]

end SliceMeanAndContinuity

/-! ### Section 3: Zygmund Holomorphic Boundary Slices, Vitali Continuity, and Log-Subharmonicity -/

section ZygmundVitaliAndLogSubharmonic

private def sliceCircleMaximalE {p : ℝ} {d : ℕ} (f : PolydiscHardy p (d + 1)) (R : ℝ)
    (η : Fin d → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ∫⁻ θ₀ : AddCircle (1 : ℝ),
    (⨆ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1},
      ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (polydiscRadialPoint (fun _ ↦ (q.1 : ℝ)) η))‖ₑ) ^ p
      ∂PolydiscHardyCore.unitCircleMeasure

private lemma measurable_sliceCircleMaximal_uncurry {p : ℝ} {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Measurable (Function.uncurry fun (η : Fin d → AddCircle (1 : ℝ)) (θ₀ : AddCircle (1 : ℝ)) ↦
      (⨆ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1},
        ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
          (polydiscRadialPoint (fun _ ↦ (q.1 : ℝ)) η))‖ₑ) ^ p) := by
  refine (Measurable.iSup fun q ↦ ?_).pow_const p
  have hcont_map : Continuous fun x : (Fin d → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) ↦
      Fin.cons (α := fun _ ↦ ℂ) ((R : ℂ) * PolydiscHardyCore.circleChar x.2)
        (polydiscRadialPoint (fun _ ↦ (q.1 : ℝ)) x.1) :=
    continuous_pi fun i ↦ Fin.cases
      (continuous_const.mul (PolydiscHardyCore.continuous_circleChar.comp continuous_snd))
      (fun j ↦ (continuous_apply j).comp
        ((continuous_polydiscRadialPoint _).comp continuous_fst)) i
  exact ((f.continuousOn.comp_continuous hcont_map fun x ↦
    cons_mem_unitPolydisc (mul_circleChar_mem_ball hR0 hR1 x.2)
      (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ q.2) x.1)).eNorm).measurable

private lemma lintegral_sliceCircleMaximalE_le {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    ∫⁻ η, sliceCircleMaximalE f R η ∂polydiscTorusMeasure d ≤
      131072 * ENNReal.ofReal (((1 + R) / (1 - R)) * ‖f‖ ^ p) := by
  have hp : 0 < p := Fact.out
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  change ∫⁻ η, (∫⁻ θ₀, _ ∂PolydiscHardyCore.unitCircleMeasure) ∂polydiscTorusMeasure d ≤ _
  rw [lintegral_lintegral_swap (measurable_sliceCircleMaximal_uncurry f hR0 hR1).aemeasurable]
  refine (lintegral_mono
    (g := fun _ ↦ 131072 * ENNReal.ofReal (((1 + R) / (1 - R)) * ‖f‖ ^ p)) fun θ₀ ↦ ?_).trans_eq
    (by simp)
  have hzθ := mul_circleChar_mem_ball hR0 hR1 θ₀
  calc ∫⁻ η, (⨆ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1},
          ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
            (polydiscRadialPoint (fun _ ↦ (q.1 : ℝ)) η))‖ₑ) ^ p ∂polydiscTorusMeasure d
      ≤ ∫⁻ η, diagRadialMaximalE (hardySliceLeft f hzθ) η ^ p ∂polydiscTorusMeasure d :=
        lintegral_mono fun η ↦ ENNReal.rpow_le_rpow (iSup_le fun q ↦ by
          rw [← hardySliceLeft_apply_of_mem f hzθ
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ q.2) η)]
          exact enorm_apply_diag_le_diagRadialMaximalE (hardySliceLeft f hzθ) q.2.1 q.2.2 η) hp.le
    _ ≤ 131072 * ENNReal.ofReal (‖hardySliceLeft f hzθ‖ ^ p) :=
        lintegral_diagRadialMaximalE_rpow_le (hardySliceLeft f hzθ)
    _ ≤ 131072 * ENNReal.ofReal (((1 + R) / (1 - R)) * ‖f‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
        have hnorm_θ : ‖(R : ℂ) * PolydiscHardyCore.circleChar θ₀‖ = R := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0,
            PolydiscHardyCore.norm_circleChar, mul_one]
        simpa only [hnorm_θ] using norm_hardySliceLeft_rpow_le f hzθ

private lemma circleIntegral_le_sliceCircleMaximalE {p : ℝ} (hp : 0 < p) {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (η : Fin d → AddCircle (1 : ℝ)) :
    ENNReal.ofReal (∫ θ₀ : AddCircle (1 : ℝ),
        ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
          (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) ≤
      sliceCircleMaximalE f R η := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  choose q hq_lo hq_hi using fun k : ℕ ↦
    exists_rat_btwn (lt_min (lt_add_of_pos_right s (inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)))
      hs.2)
  have hq_tend : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
      (fun k ↦ (hq_lo k).le) (fun k ↦ (hq_hi k).le.trans (min_le_left _ _))
  have hcont_θ : Continuous fun θ₀ : AddCircle (1 : ℝ) ↦
      ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p :=
    (((f.continuousOn.comp_continuous
      (continuous_pi fun i ↦ Fin.cases
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
        (fun _ ↦ continuous_const) i)
      fun θ₀ ↦ cons_mem_unitPolydisc (mul_circleChar_mem_ball hR0 hR1 θ₀)
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)).norm).rpow_const
      fun _ ↦ Or.inr hp.le)
  rw [ofReal_integral_eq_lintegral_ofReal
    (hcont_θ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine lintegral_mono fun θ₀ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  refine ENNReal.rpow_le_rpow ?_ hp.le
  have hmap : Continuous fun t : ℝ ↦
      Fin.cons (α := fun _ ↦ ℂ) ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (polydiscRadialPoint (fun _ ↦ t) η) :=
    continuous_pi fun i ↦ Fin.cases continuous_const
      (fun j ↦ by
        have hc : Continuous fun t : ℝ ↦ (t : ℂ) * PolydiscHardyCore.circleChar (η j) := by
          fun_prop
        simpa only [Fin.cons_succ, polydiscRadialPoint_apply,
          PolydiscHardyCore.circleChar_def] using hc) i
  have hcont_t : ContinuousOn (fun t : ℝ ↦
      ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (polydiscRadialPoint (fun _ ↦ t) η))‖ₑ) (Set.Ico 0 1) :=
    (f.continuousOn.comp hmap.continuousOn fun t (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦
      cons_mem_unitPolydisc (mul_circleChar_mem_ball hR0 hR1 θ₀)
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) η)).eNorm
  have hlim := (hcont_t.continuousWithinAt hs).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
      (Eventually.of_forall fun k ↦
        ⟨hs.1.trans (hq_lo k).le, (hq_hi k).trans_le (min_le_right _ _)⟩))
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦
    le_iSup (fun x : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1} ↦
      ‖f (Fin.cons ((R : ℂ) * PolydiscHardyCore.circleChar θ₀)
        (polydiscRadialPoint (fun _ ↦ (x.1 : ℝ)) η))‖ₑ)
      ⟨q k, hs.1.trans (hq_lo k).le, (hq_hi k).trans_le (min_le_right _ _)⟩)

private lemma norm_cons_rpow_le_sliceCircleMaximal {p : ℝ} (hp : 0 < p) {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {r₀ R s : ℝ} {z : ℂ} {η : Fin d → AddCircle (1 : ℝ)}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) (hR1 : R < 1) (hz : ‖z‖ ≤ r₀) (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (htop : sliceCircleMaximalE f R η < ⊤) :
    ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p ≤
      ((R + r₀) / (R - r₀)) * (sliceCircleMaximalE f R η).toReal := by
  have hR0 : 0 ≤ R := hr₀.trans hrR.le
  have h1d := oneDim_norm_rpow_le_circleIntegral hp
    (g := fun ζ ↦ f (Fin.cons ζ (polydiscRadialPoint (fun _ ↦ s) η)))
    (f.differentiableOn.comp (differentiable_cons_left_polydisc _).differentiableOn
      fun ζ hζ ↦ cons_mem_unitPolydisc hζ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η))
    (hz.trans_lt hrR) hR1
  have hint_le := (ENNReal.ofReal_le_iff_le_toReal htop.ne).mp
    (circleIntegral_le_sliceCircleMaximalE hp f hR0 hR1 hs η)
  exact h1d.trans (mul_le_mul
    (div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hrR) (by linarith)) hint_le
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (div_nonneg (by positivity) (sub_pos.mpr hrR).le))

private lemma integrable_sliceCircleMaximal_toReal {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    (∀ᵐ η ∂polydiscTorusMeasure d, sliceCircleMaximalE f R η < ⊤) ∧
      Integrable (fun η ↦ (sliceCircleMaximalE f R η).toReal) (polydiscTorusMeasure d) := by
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hlt : ∫⁻ η, sliceCircleMaximalE f R η ∂polydiscTorusMeasure d < ⊤ :=
    (lintegral_sliceCircleMaximalE_le f hR0 hR1).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hm : Measurable (sliceCircleMaximalE f R) :=
    (measurable_sliceCircleMaximal_uncurry f hR0 hR1).lintegral_prod_right'
  have hae := ae_lt_top hm hlt.ne
  refine ⟨hae, hm.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact (lintegral_mono_ae (hae.mono fun η hη ↦ by rw [ENNReal.ofReal_toReal hη.ne])).trans_lt hlt

private def invAddTwoC (k : ℕ) : ℂ := Complex.ofReal (((k : ℝ) + 2)⁻¹)

private lemma norm_invAddTwoC (k : ℕ) : ‖invAddTwoC k‖ = ((k : ℝ) + 2)⁻¹ := by
  rw [invAddTwoC, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma invAddTwoC_mem_ball (k : ℕ) : invAddTwoC k ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_invAddTwoC]
  exact inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ k by positivity])

private lemma accPt_zero_invAddTwoC_range : AccPt (0 : ℂ) (𝓟 (Set.range invAddTwoC)) := by
  rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := mem_nhdsWithin_iff.mp hU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hw_ne : invAddTwoC N ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity : (0 : ℝ) < (N : ℝ) + 2).ne')
  have hw_lt : ‖invAddTwoC N‖ < ε := by
    rw [norm_invAddTwoC]
    exact (inv_strictAnti₀ (by positivity) (by linarith : (N : ℝ) + 1 < (N : ℝ) + 2)).trans
      (by simpa [one_div] using hN)
  exact ⟨invAddTwoC N, hball ⟨mem_ball_zero_iff.mpr hw_lt, hw_ne⟩, ⟨N, rfl⟩⟩

/-- For `polydiscTorusMeasure d`-almost every `η`, the radial dilations
`s ↦ (fun z ↦ f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η)))` converge locally uniformly
on `Metric.ball (0 : ℂ) 1` as `s → 1⁻` to a holomorphic function on `Metric.ball (0 : ℂ) 1`. -/
theorem ae_tendstoLocallyUniformlyOn_hardySlice {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    ∀ᵐ η ∂polydiscTorusMeasure d,
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
        TendstoLocallyUniformlyOn
          (fun s z ↦ f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η)))
          G (𝓝[<] (1 : ℝ)) (Metric.ball (0 : ℂ) 1) := by
  have hp : 0 < p := Fact.out
  obtain ⟨hRm_mem, hs₀_tend⟩ := tendsto_one_sub_inv_add_two
  let Rm : ℕ → ℝ := fun m ↦ 1 - ((m : ℝ) + 2)⁻¹
  have hae_max : ∀ᵐ η ∂polydiscTorusMeasure d, ∀ m : ℕ, sliceCircleMaximalE f (Rm m) η < ⊤ :=
    ae_all_iff.mpr fun m ↦ (integrable_sliceCircleMaximal_toReal f (hRm_mem m).1.le (hRm_mem m).2).1
  have hae_lim : ∀ᵐ η ∂polydiscTorusMeasure d, ∀ k : ℕ,
      HasRadialLimit (hardySliceLeft f (invAddTwoC_mem_ball k)) η
        (radialBoundaryValue (hardySliceLeft f (invAddTwoC_mem_ball k)) η) :=
    ae_all_iff.mpr fun k ↦ ae_hasRadialLimit (hardySliceLeft f (invAddTwoC_mem_ball k))
  filter_upwards [hae_max, hae_lim] with η hη_max hη_lim
  let F : ℝ → ℂ → ℂ := fun s z ↦
    if s ∈ Set.Ico (0 : ℝ) 1 then f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η)) else 0
  have hF_diff : ∀ s : ℝ, DifferentiableOn ℂ (F s) (Metric.ball (0 : ℂ) 1) := fun s ↦ by
    by_cases hs : s ∈ Set.Ico (0 : ℝ) 1
    · rw [show F s = fun z ↦ f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η)) from
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
      exact f.differentiableOn.comp (differentiable_cons_left_polydisc _).differentiableOn
        fun z hz ↦ cons_mem_unitPolydisc hz (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)
    · rw [show F s = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
      exact differentiableOn_const 0
  have hF_bound : ∀ K : Set ℂ, K ⊆ Metric.ball (0 : ℂ) 1 → IsCompact K →
      ∃ B : ℝ, ∀ s : ℝ, ∀ z ∈ K, ‖F s z‖ ≤ B := fun K hK_sub hKc ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨zₘ, hzₘ, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp (hK_sub hzₘ)))
      have hrRm : ‖zₘ‖ < Rm m := by
        have hm' : ((m : ℝ) + 2)⁻¹ < 1 - ‖zₘ‖ :=
          (inv_strictAnti₀ (by positivity) (by linarith : (m : ℝ) + 1 < (m : ℝ) + 2)).trans
            (by simpa [one_div] using hm)
        dsimp [Rm]; linarith
      set B : ℝ := (((Rm m + ‖zₘ‖) / (Rm m - ‖zₘ‖)) *
        (sliceCircleMaximalE f (Rm m) η).toReal) ^ (1 / p)
      refine ⟨max B 0, fun s z hzK ↦ ?_⟩
      by_cases hs : s ∈ Set.Ico (0 : ℝ) 1
      · rw [show F s z = f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η)) from
          ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
        have hrpow := norm_cons_rpow_le_sliceCircleMaximal hp f (norm_nonneg zₘ) hrRm
          (hRm_mem m).2 (isMaxOn_iff.mp hmax z hzK) hs (hη_max m)
        have hle := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrpow
          (one_div_nonneg.mpr hp.le)
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hle
        exact hle.trans (le_max_left _ _)
      · rw [show F s z = 0 from ite_eq_right_iff.mpr fun h ↦ (hs h).elim, norm_zero]
        exact le_max_right _ _
  have hA_sub : Set.range invAddTwoC ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro _ ⟨k, rfl⟩; exact invAddTwoC_mem_ball k
  have hF_wk_tend : ∀ k : ℕ, Tendsto (fun s : ℝ ↦ F s (invAddTwoC k)) (𝓝[<] (1 : ℝ))
      (𝓝 (radialBoundaryValue (hardySliceLeft f (invAddTwoC_mem_ball k)) η)) := fun k ↦
    (hη_lim k).congr' (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one)
      fun s (hs : s ∈ Set.Ico (0 : ℝ) 1) ↦ by
        dsimp only [F]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim,
          hardySliceLeft_apply_of_mem f (invAddTwoC_mem_ball k)
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)])
  have hlb_seq : ∀ t : ℕ → ℝ,
      TauCeti.IsLocallyBoundedOn (fun n ↦ F (t n)) (Metric.ball (0 : ℂ) 1) := fun t ↦ by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
    obtain ⟨B, hB⟩ := hF_bound K hK hKc; exact ⟨B, fun n z hz ↦ hB (t n) z hz⟩
  obtain ⟨G, hG_diff, hG_seq0⟩ := TauCeti.vitali isOpen_ball (convex_ball 0 1).isPreconnected
    (fun n ↦ hF_diff (Rm n)) (hlb_seq Rm) hA_sub (mem_ball_self zero_lt_one)
    accPt_zero_invAddTwoC_range (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hF_wk_tend k).comp hs₀_tend⟩)
  have hG_wk : ∀ k : ℕ, G (invAddTwoC k) =
      radialBoundaryValue (hardySliceLeft f (invAddTwoC_mem_ball k)) η :=
    fun k ↦ tendsto_nhds_unique (hG_seq0.tendsto_at (invAddTwoC_mem_ball k))
      ((hF_wk_tend k).comp hs₀_tend)
  have hseq_all : ∀ (t : ℕ → ℝ), Tendsto t atTop (𝓝[<] (1 : ℝ)) →
      TendstoLocallyUniformlyOn (fun n ↦ F (t n)) G atTop (Metric.ball (0 : ℂ) 1) := fun t ht ↦ by
    obtain ⟨G', hG'_diff, hG'_conv⟩ := TauCeti.vitali isOpen_ball
      (convex_ball 0 1).isPreconnected (fun n ↦ hF_diff (t n)) (hlb_seq t) hA_sub
      (mem_ball_self zero_lt_one) accPt_zero_invAddTwoC_range
      (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hF_wk_tend k).comp ht⟩)
    exact hG'_conv.congr_right
      ((hG'_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        (hG_diff.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected
        (mem_ball_self zero_lt_one)
        ((accPt_iff_frequently_nhdsNE.mp accPt_zero_invAddTwoC_range).mono (by
          rintro _ ⟨k, rfl⟩; rw [hG_wk k]
          exact tendsto_nhds_unique (hG'_conv.tendsto_at (invAddTwoC_mem_ball k))
            ((hF_wk_tend k).comp ht))))
  refine ⟨G, hG_diff, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr
    fun K hK_sub hKc ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  by_contra hnot
  have hfreq : ∀ m : ℕ, ∃ s ∈ Set.Ioo (Rm m) 1, ∃ z ∈ K,
      ε ≤ dist (G z) (f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))) := fun m ↦ by
    by_contra! hall; apply hnot
    filter_upwards [Ioo_mem_nhdsLT (hRm_mem m).2] with s hs z hz using hall s hs z hz
  choose t ht_mem zk hzk_mem hdist_ge using hfreq
  have ht_tend : Tendsto t atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_nhdsWithin_iff.mp hs₀_tend).1 tendsto_const_nhds
      (fun m ↦ (ht_mem m).1.le) (fun m ↦ (ht_mem m).2.le),
      Eventually.of_forall fun m ↦ (ht_mem m).2⟩
  have hunif_t := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    (hseq_all t ht_tend) K hK_sub hKc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_t ε hε)
  have htN_ico : t N ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(hRm_mem N).1.le.trans (ht_mem N).1.le, (ht_mem N).2⟩
  have hlt := hN N le_rfl (zk N) (hzk_mem N)
  rw [show F (t N) (zk N) = f (Fin.cons (zk N) (polydiscRadialPoint (fun _ ↦ t N) η)) from
    ite_eq_left_iff.mpr fun h ↦ (h htN_ico).elim] at hlt
  exact hlt.not_ge (hdist_ge N)

/-- For any sequence `z k → z₀` in `Metric.ball (0 : ℂ) 1`, the boundary `p`-th powers
`η ↦ ‖radialBoundaryValue (hardySliceLeft f (hz k)) η‖ ^ p` are uniformly integrable on
`polydiscTorusMeasure d`. -/
theorem unifIntegrable_norm_radialBoundaryValue_hardySliceLeft_rpow
    {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (htend : Tendsto z atTop (𝓝 z₀)) :
    UnifIntegrable
      (fun k η ↦ ‖radialBoundaryValue (hardySliceLeft f (hz k)) η‖ ^ p)
      1 (polydiscTorusMeasure d) := by
  have hp : 0 < p := Fact.out
  have hK_sub : insert z₀ (Set.range z) ⊆ Metric.ball (0 : ℂ) 1 :=
    insert_subset hz₀ (range_subset_iff.mpr hz)
  obtain ⟨zₘ, hzₘ, hmax⟩ := htend.isCompact_insert_range.exists_isMaxOn ⟨z₀, mem_insert z₀ _⟩
    continuous_norm.continuousOn
  let r₀ : ℝ := ‖zₘ‖
  have hr₀0 : 0 ≤ r₀ := norm_nonneg zₘ
  have hr₀1 : r₀ < 1 := mem_ball_zero_iff.mp (hK_sub hzₘ)
  let R : ℝ := (1 + r₀) / 2
  have hrR : r₀ < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  obtain ⟨hae_max, hint_max⟩ := integrable_sliceCircleMaximal_toReal f (hr₀0.trans hrR.le) hR1
  obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_inv_add_two
  let sSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  refine unifIntegrable_of_dominated
    (fun k ↦ (integrable_norm_rpow_radialBoundaryValue
      (hardySliceLeft f (hz k))).aestronglyMeasurable)
    (hint_max.const_mul ((R + r₀) / (R - r₀))) fun k ↦ ?_
  filter_upwards [ae_hasRadialLimit (hardySliceLeft f (hz k)), hae_max] with η hlim hmax_top
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  have hlim_rpow : Tendsto
      (fun n : ℕ ↦ ‖f (Fin.cons (z k) (polydiscRadialPoint (fun _ ↦ sSeq n) η))‖ ^ p) atTop
      (𝓝 (‖radialBoundaryValue (hardySliceLeft f (hz k)) η‖ ^ p)) :=
    (((Real.continuous_rpow_const hp.le).tendsto _).comp
      (continuous_norm.continuousAt.tendsto.comp (hlim.comp hs_tend))).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [hardySliceLeft_apply_of_mem f (hz k)
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨(hs_mem n).1.le, (hs_mem n).2⟩) η)]
  exact le_of_tendsto hlim_rpow (Eventually.of_forall fun n ↦
    norm_cons_rpow_le_sliceCircleMaximal hp f hr₀0 hrR hR1
      (isMaxOn_iff.mp hmax (z k) (Or.inr ⟨k, rfl⟩)) ⟨(hs_mem n).1.le, (hs_mem n).2⟩ hmax_top)

/-- For any sequence `z k → z₀` in `Metric.ball (0 : ℂ) 1`, the boundary `p`-th powers
`‖radialBoundaryValue (hardySliceLeft f (hz k)) η‖ ^ p` converge `polydiscTorusMeasure d`-a.e.
to `‖radialBoundaryValue (hardySliceLeft f hz₀) η‖ ^ p` via Zygmund's holomorphic slice limit. -/
theorem ae_tendsto_norm_radialBoundaryValue_hardySliceLeft_rpow
    {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1)
    (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (htend : Tendsto z atTop (𝓝 z₀)) :
    ∀ᵐ η ∂polydiscTorusMeasure d,
      Tendsto (fun k ↦ ‖radialBoundaryValue (hardySliceLeft f (hz k)) η‖ ^ p) atTop
        (𝓝 (‖radialBoundaryValue (hardySliceLeft f hz₀) η‖ ^ p)) := by
  have hp : 0 < p := Fact.out
  have hae_k : ∀ᵐ η ∂polydiscTorusMeasure d, ∀ k : ℕ,
      HasRadialLimit (hardySliceLeft f (hz k)) η
        (radialBoundaryValue (hardySliceLeft f (hz k)) η) :=
    ae_all_iff.mpr fun k ↦ ae_hasRadialLimit (hardySliceLeft f (hz k))
  filter_upwards [ae_tendstoLocallyUniformlyOn_hardySlice f,
    ae_hasRadialLimit (hardySliceLeft f hz₀), hae_k] with η ⟨G, hG_diff, hG_unif⟩ hlim₀ hlim_k
  have hid_pt : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1),
      HasRadialLimit (hardySliceLeft f hw) η (radialBoundaryValue (hardySliceLeft f hw) η) →
      radialBoundaryValue (hardySliceLeft f hw) η = G w := fun {w} hw hlim ↦
    tendsto_nhds_unique hlim ((hG_unif.tendsto_at hw).congr'
      (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun s hs ↦
        (hardySliceLeft_apply_of_mem f hw
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)).symm))
  have hval_tend : Tendsto (fun k ↦ radialBoundaryValue (hardySliceLeft f (hz k)) η) atTop
      (𝓝 (radialBoundaryValue (hardySliceLeft f hz₀) η)) := by
    rw [hid_pt hz₀ hlim₀]
    exact (((hG_diff.continuousOn).continuousAt (isOpen_ball.mem_nhds hz₀)).tendsto.comp
      htend).congr fun k ↦ (hid_pt (hz k) (hlim_k k)).symm
  exact ((Real.continuous_rpow_const hp.le).tendsto _).comp hval_tend.norm

/-- Vitali-convergence proof that `hardySliceMean f (z k) → hardySliceMean f z₀` whenever
`z k → z₀` inside `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_hardySliceMean_of_vitali {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℕ → ℂ} {z₀ : ℂ}
    (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (htend : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun k ↦ hardySliceMean f (z k)) atTop (𝓝 (hardySliceMean f z₀)) := by
  have hv := vitali_tendsto_integral_norm
    (fun k ↦ integrable_norm_rpow_radialBoundaryValue (hardySliceLeft f (hz k)))
    (unifIntegrable_norm_radialBoundaryValue_hardySliceLeft_rpow f hz hz₀ htend)
    (ae_tendsto_norm_radialBoundaryValue_hardySliceLeft_rpow f hz hz₀ htend)
  have hsimp : ∀ {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1),
      (∫ η, ‖‖radialBoundaryValue (hardySliceLeft f hw) η‖ ^ p‖ ∂polydiscTorusMeasure d) =
        hardySliceMean f w := fun {w} hw ↦ by
    rw [hardySliceMean_of_mem f hw]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p))
  rw [hsimp hz₀] at hv; exact hv.congr fun k ↦ hsimp (hz k)

/-- `hardySliceMean f` is continuous on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    ContinuousOn (hardySliceMean f) (Metric.ball (0 : ℂ) 1) := fun z₀ hz₀ ↦
  ContinuousAt.continuousWithinAt <| Filter.tendsto_iff_seq_tendsto.mpr fun z htend ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend.eventually (isOpen_ball.mem_nhds hz₀))
    let z' : ℕ → ℂ := fun k ↦ if k < K then z₀ else z k
    have hz'_ball : ∀ k, z' k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦ by
      dsimp [z']; split_ifs with hk; exacts [hz₀, hK k (not_lt.mp hk)]
    have hz'_tend : Tendsto z' atTop (𝓝 z₀) :=
      htend.congr' ((eventually_ge_atTop K).mono fun k hk ↦ by
        dsimp [z']; exact (ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hk).elim).symm)
    exact (tendsto_hardySliceMean_of_vitali f hz'_ball hz₀ hz'_tend).congr'
      ((eventually_ge_atTop K).mono fun k hk ↦ by
        dsimp [z']; rw [ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hk).elim])

/-- `hardySliceMeanTwo f` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn_hardySliceMeanTwo {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2) :
    ContinuousOn (hardySliceMeanTwo f) (Metric.ball (0 : ℂ) 1) :=
  (continuousOn_hardySliceMean f).congr fun z _ ↦ hardySliceMeanTwo_eq_hardySliceMean f z

/-- Radial slice approximation `φ_s(z) = ∫_{T^d} |f(z, s ω)|^p dm_d(ω)`. -/
def hardySliceMeanApprox (p : ℝ) {d : ℕ} (f : PolydiscHardy p (d + 1)) (s : ℝ) (z : ℂ) : ℝ :=
  ∫ η, ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p ∂polydiscTorusMeasure d

/-- Unapplied definitional equation for `hardySliceMeanApprox`. -/
theorem hardySliceMeanApprox_def (p : ℝ) {d : ℕ} (f : PolydiscHardy p (d + 1)) (s : ℝ) :
    hardySliceMeanApprox p f s = fun z ↦
      ∫ η, ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p ∂polydiscTorusMeasure d := by
  rfl

@[simp, grind =]
theorem hardySliceMeanApprox_apply (p : ℝ) {d : ℕ} (f : PolydiscHardy p (d + 1))
    (s : ℝ) (z : ℂ) :
    hardySliceMeanApprox p f s z =
      ∫ η, ‖f (Fin.cons z (polydiscRadialPoint (fun _ ↦ s) η))‖ ^ p ∂polydiscTorusMeasure d := by
  rfl

/-- Inside `ball 0 1` and for `s ∈ Ico 0 1`, `hardySliceMeanApprox p f s z` coincides with the
diagonal radial mean of `hardySliceLeft f hz`. -/
theorem hardySliceMeanApprox_eq_polydiscRadialMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    hardySliceMeanApprox p f s z = polydiscRadialMean p (hardySliceLeft f hz) (fun _ ↦ s) := by
  rw [hardySliceMeanApprox_apply, polydiscRadialMean_hardySliceLeft f hz fun _ ↦ hs,
    polydiscRadialMean_def]

/-- Monotonicity of `s ↦ hardySliceMeanApprox p f s z` on `Set.Ico (0 : ℝ) 1` for `z ∈ ball 0 1`. -/
theorem monotoneOn_hardySliceMeanApprox {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    MonotoneOn (fun s : ℝ ↦ hardySliceMeanApprox p f s z) (Set.Ico 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂; dsimp only
  rw [hardySliceMeanApprox_eq_polydiscRadialMean f hz hs₁,
    hardySliceMeanApprox_eq_polydiscRadialMean f hz hs₂]
  exact PolydiscHardy.polydiscRadialMean_mono Fact.out (hardySliceLeft f hz).differentiableOn
    (fun _ ↦ hs₁.1) (fun _ ↦ hs₁₂) (fun _ ↦ hs₂.2)

/-- Pointwise convergence `hardySliceMeanApprox p f s z → hardySliceMean f z` as `s → 1⁻` for
every `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_hardySliceMeanApprox {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun s : ℝ ↦ hardySliceMeanApprox p f s z) (𝓝[<] (1 : ℝ))
      (𝓝 (hardySliceMean f z)) := by
  rw [hardySliceMean_eq_norm_rpow f hz]
  exact (PolydiscHardy.tendsto_polydiscRadialMean_diag (hardySliceLeft f hz)).congr'
    (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun _ hs ↦
      (hardySliceMeanApprox_eq_polydiscRadialMean f hz hs).symm)

/-- Supremum representation `hardySliceMean f z = ⨆ s : Ico 0 1, hardySliceMeanApprox p f s.1 z`
on `Metric.ball (0 : ℂ) 1`. -/
theorem hardySliceMean_eq_iSup_approx {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardySliceMean f z =
      ⨆ s : {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1}, hardySliceMeanApprox p f s.1 z := by
  rw [hardySliceMean_eq_norm_rpow f hz, norm_rpow_eq_iSup_diag (hardySliceLeft f hz)]
  exact iSup_congr fun s ↦ (hardySliceMeanApprox_eq_polydiscRadialMean f hz s.2).symm

/-- Each radial approximation `hardySliceMeanApprox p f s` (`s ∈ Ico 0 1`) is logarithmically
subharmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_hardySliceMeanApprox {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    IsLogSubharmonicOn (hardySliceMeanApprox p f s) (Metric.ball (0 : ℂ) 1) := by
  have hp : 0 < p := Fact.out
  let g : ℂ × (Fin d → AddCircle (1 : ℝ)) → ℝ := fun q ↦
    ‖f (Fin.cons q.1 (polydiscRadialPoint (fun _ ↦ s) q.2))‖ ^ p
  have hmap : Continuous fun q : ℂ × (Fin d → AddCircle (1 : ℝ)) ↦
      Fin.cons (α := fun _ ↦ ℂ) q.1 (polydiscRadialPoint (fun _ ↦ s) q.2) :=
    continuous_pi fun i ↦ Fin.cases continuous_fst
      (fun j ↦ (continuous_apply j).comp
        ((continuous_polydiscRadialPoint _).comp continuous_snd)) i
  have hg_cont : ContinuousOn g (Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) :=
    ((f.continuousOn.comp hmap.continuousOn
      fun (q : ℂ × (Fin d → AddCircle (1 : ℝ)))
          (hq : q ∈ Metric.ball (0 : ℂ) 1 ×ˢ Set.univ) ↦
        cons_mem_unitPolydisc hq.1
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) q.2)).norm).rpow_const
      fun _ _ ↦ Or.inr hp.le
  exact (ronkin_parametric_logSubharmonic_of_isCompact
    (μ := polydiscTorusMeasure d) (f := g) (Ω := Metric.ball (0 : ℂ) 1)
    (D := Set.univ) (S := Set.univ) isOpen_ball Subset.rfl isCompact_univ MeasurableSet.univ
    (by simp) hg_cont.upperSemicontinuousOn
    (fun η _ ↦ isLogSubharmonicOn_norm_rpow_holomorphic isOpen_ball
      (f.differentiableOn.comp (differentiable_cons_left_polydisc _).differentiableOn
        fun z hz ↦ cons_mem_unitPolydisc hz
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hs) η)) hp)
    fun z hz ↦ ((((differentiableOn_cons_slice f hz).continuousOn.comp_continuous
      (continuous_polydiscRadialPoint _)
      (polydiscRadialPoint_mem_unitPolydisc fun _ ↦ hs)).norm).rpow_const
      fun _ ↦ Or.inr hp.le).aestronglyMeasurable.restrict).congr fun z _ ↦ by
    dsimp only [g]; rw [Measure.restrict_univ, hardySliceMeanApprox_apply]

/-- `hardySliceMean f` is logarithmically subharmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    IsLogSubharmonicOn (hardySliceMean f) (Metric.ball (0 : ℂ) 1) := by
  have husc_sup : UpperSemicontinuousOn
      (fun z ↦ ⨆ s : {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1}, hardySliceMeanApprox p f s.1 z)
      (Metric.ball (0 : ℂ) 1) :=
    ((continuousOn_hardySliceMean f).congr fun _ hz ↦
      (hardySliceMean_eq_iSup_approx f hz).symm).upperSemicontinuousOn
  exact (isLogSubharmonicOn_iSup
    (fun s : {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1} ↦ isLogSubharmonicOn_hardySliceMeanApprox f s.2)
    (fun z hz ↦ ⟨hardySliceMean f z, by
      rintro _ ⟨s, rfl⟩; dsimp only
      rw [hardySliceMeanApprox_eq_polydiscRadialMean f hz s.2, hardySliceMean_eq_norm_rpow f hz]
      exact polydiscRadialMean_diag_le_norm_rpow (hardySliceLeft f hz) s.2.1 s.2.2⟩)
    husc_sup).congr fun _ hz ↦ (hardySliceMean_eq_iSup_approx f hz).symm

/-- `hardySliceMeanTwo f` is logarithmically subharmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem isLogSubharmonicOn_hardySliceMeanTwo {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2) :
    IsLogSubharmonicOn (hardySliceMeanTwo f) (Metric.ball (0 : ℂ) 1) :=
  (isLogSubharmonicOn_hardySliceMean f).congr fun z _ ↦
    (hardySliceMeanTwo_eq_hardySliceMean f z).symm

/-- For every `r ∈ Set.Ico (0 : ℝ) 1`, the circle mean of `hardySliceMean f` at radius `r` is
bounded above by `‖f‖ ^ p`. -/
theorem integral_circle_hardySliceMean_le_norm_rpow {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∫ θ : AddCircle (1 : ℝ),
        hardySliceMean f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_inv_add_two
  let sSeq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hs_ico : ∀ k : ℕ, sSeq k ∈ Set.Ico (0 : ℝ) 1 := fun k ↦ ⟨(hs_mem k).1.le, (hs_mem k).2⟩
  have hr_ball := mul_circleChar_mem_ball hr.1 hr.2
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ ((1 + r) / (1 - r)) * ‖f‖ ^ p)
    (F := fun k θ ↦ hardySliceMeanApprox p f (sSeq k) ((r : ℂ) * PolydiscHardyCore.circleChar θ))
    (f := fun θ ↦ hardySliceMean f ((r : ℂ) * PolydiscHardyCore.circleChar θ))
    (μ := PolydiscHardyCore.unitCircleMeasure)
    (fun k ↦ by
      simpa only [hardySliceMeanApprox_apply] using
        (continuous_joint_cons_norm_rpow hp f hr
          (hs_ico k)).2.integral_prod_left.aestronglyMeasurable)
    (integrable_const _) (fun k ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (by
          rw [hardySliceMeanApprox_apply]
          exact integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        hardySliceMeanApprox_eq_polydiscRadialMean f (hr_ball θ) (hs_ico k)]
      refine (polydiscRadialMean_diag_le_norm_rpow (hardySliceLeft f (hr_ball θ))
        (hs_ico k).1 (hs_ico k).2).trans ?_
      have hnorm_θ : ‖(r : ℂ) * PolydiscHardyCore.circleChar θ‖ = r := by
        simp [Complex.norm_real, Real.norm_of_nonneg hr.1, PolydiscHardyCore.norm_circleChar]
      simpa only [hnorm_θ] using norm_hardySliceLeft_rpow_le f (hr_ball θ))
    (Eventually.of_forall fun θ ↦ (tendsto_hardySliceMeanApprox f (hr_ball θ)).comp hs_tend)
  refine le_of_tendsto hdct (Eventually.of_forall fun k ↦ ?_)
  obtain ⟨hcont_joint, _⟩ := continuous_joint_cons_norm_rpow hp f hr (hs_ico k)
  rw [show (∫ θ, hardySliceMeanApprox p f (sSeq k) ((r : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure) =
      polydiscRadialMean p f (Fin.cons (α := fun _ ↦ ℝ) r (fun _ ↦ sSeq k)) by
    rw [polydiscRadialMean_def, PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont_joint]
    simp only [hardySliceMeanApprox_apply, PolydiscHardy.polydiscRadialPoint_cons]]
  exact f.polydiscRadialMean_le_norm_rpow fun i ↦ Fin.cases hr (fun _ ↦ hs_ico k) i

/-- For every `r ∈ Set.Ico (0 : ℝ) 1`, the diagonal radial mean of `f` at radius `r` is bounded
above by the circle mean of `hardySliceMean f` at radius `r`. -/
theorem polydiscRadialMean_diag_le_integral_circle_hardySliceMean
    {p : ℝ} [Fact (0 < p)] {d : ℕ} (f : PolydiscHardy p (d + 1))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    polydiscRadialMean p f (fun _ ↦ r) ≤
      ∫ θ : AddCircle (1 : ℝ),
        hardySliceMean f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure := by
  have hp : 0 < p := Fact.out
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hr_ball := mul_circleChar_mem_ball hr.1 hr.2
  obtain ⟨hcont_joint, hprod⟩ := continuous_joint_cons_norm_rpow hp f hr hr
  have hcons_r : Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) r (fun _ ↦ r) = fun _ ↦ r :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  rw [← hcons_r, polydiscRadialMean_def,
    PolydiscHardy.integral_polydiscTorusMeasure_succ_left hcont_joint]
  simp only [PolydiscHardy.polydiscRadialPoint_cons]
  refine integral_mono hprod.integral_prod_left
    (((continuousOn_hardySliceMean f).comp_continuous
      (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
      hr_ball).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun θ ↦ ?_
  rw [← hardySliceMeanApprox_apply, hardySliceMeanApprox_eq_polydiscRadialMean f (hr_ball θ) hr,
    hardySliceMean_eq_norm_rpow f (hr_ball θ)]
  exact polydiscRadialMean_diag_le_norm_rpow (hardySliceLeft f (hr_ball θ)) hr.1 hr.2

/-- As `r → 1⁻`, the circle mean of `hardySliceMean f` at radius `r` converges to `‖f‖ ^ p`. -/
theorem tendsto_integral_circle_hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    Tendsto (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
        hardySliceMean f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (PolydiscHardy.tendsto_polydiscRadialMean_diag f) tendsto_const_nhds
    (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun _ hr ↦
      polydiscRadialMean_diag_le_integral_circle_hardySliceMean f hr)
    (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun _ hr ↦
      integral_circle_hardySliceMean_le_norm_rpow f hr)

/-- The supremum over `r ∈ Ico 0 1` of the circle mean of `hardySliceMean f` equals `‖f‖ ^ p`. -/
theorem iSup_integral_circle_hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    (⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1},
      ∫ θ : AddCircle (1 : ℝ),
        hardySliceMean f ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure) = ‖f‖ ^ p := by
  have hne : Nonempty {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} := ⟨⟨0, le_rfl, zero_lt_one⟩⟩
  have hbdd : BddAbove (Set.range fun r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} ↦
      ∫ θ, hardySliceMean f ((r.1 : ℂ) * PolydiscHardyCore.circleChar θ)
        ∂PolydiscHardyCore.unitCircleMeasure) :=
    ⟨‖f‖ ^ p, by rintro _ ⟨r, rfl⟩; exact integral_circle_hardySliceMean_le_norm_rpow f r.2⟩
  refine le_antisymm (ciSup_le fun r ↦ integral_circle_hardySliceMean_le_norm_rpow f r.2)
    (le_of_tendsto (tendsto_integral_circle_hardySliceMean f)
      (Filter.Eventually.mono (Ico_mem_nhdsLT zero_lt_one) fun r hr ↦ le_ciSup hbdd ⟨r, hr⟩))

/-- Bidisc (`n = 2`) specialization of `integral_circle_hardySliceMean_le_norm_rpow`. -/
theorem integral_circle_hardySliceMeanTwo_le_norm_rpow {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 2) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∫ θ : AddCircle (1 : ℝ),
        hardySliceMeanTwo f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖f‖ ^ p := by
  simp_rw [hardySliceMeanTwo_eq_hardySliceMean]
  exact integral_circle_hardySliceMean_le_norm_rpow f hr

/-- Bidisc (`n = 2`) specialization of `tendsto_integral_circle_hardySliceMean`. -/
theorem tendsto_integral_circle_hardySliceMeanTwo {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 2) :
    Tendsto (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
        hardySliceMeanTwo f ((r : ℂ) * PolydiscHardyCore.circleChar θ)
          ∂PolydiscHardyCore.unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  simp_rw [hardySliceMeanTwo_eq_hardySliceMean]
  exact tendsto_integral_circle_hardySliceMean f

end ZygmundVitaliAndLogSubharmonic

/-! ### Section 4: Non-Vacuity Sanity Checks -/

section SanityChecks

example {ζ : Fin 2 → ℂ} (hζ : ζ ∈ unitPolydisc 2) :
    IsLogSubharmonicOn (hardySliceMeanTwo (polydiscSzegoPowerVec 1 2 hζ)) (Metric.ball 0 1) :=
  isLogSubharmonicOn_hardySliceMeanTwo (polydiscSzegoPowerVec 1 2 hζ)

end SanityChecks

end Papers.arxiv_1105_4374

end
