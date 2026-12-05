/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v1, https://arxiv.org/abs/1105.4374v1. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_1105_4374.BurbeaDisc
public import Papers.arxiv_1105_4374.HardySlice
public import Papers.arxiv_1105_4374.LittlewoodRadial

import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# Privalov Spaces $h^p_{PL}$, Szegő Outer Majorants, and Lemma 2.1

Formalizes Section 2 (`main.tex` lines 570–712) of Marković's `arXiv:1105.4374v1`:

* The Privalov spaces `IsPrivalov p u` / `PrivalovSpace p` (`h^p_{PL}`, `main.tex:575-579`),
  radial boundary value `privalovBoundaryValue`, radial a.e. convergence, and radial $L^p$
  convergence (`main.tex:580-585`);
* Construction of the Szegő outer majorant `f ∈ PolydiscHardy p 1` satisfying `u(z) ≤ ‖f(z)‖`
  on `ball (0 : ℂ) 1` and `‖f*(e^{2πiθ})‖ = u*(e^{2πiθ})` almost everywhere (`main.tex:600-620`);
* **Lemma 2.1** (`main.tex:588-632`): Burbea's weighted Bergman inequality on
  the unit disc for tuples in `h^{p_j}_{PL}` (`burbea_privalov_disc_le`) and its complete equality
  characterization for continuous functions (`burbea_privalov_disc_eq_iff`);
* **Lemma 2.5** (`main.tex:666-711`): slice means of `H^p(𝐔^{d+1})` (and in
  particular `H^p(𝐔²)`) are continuous on `ball (0 : ℂ) 1` and belong to `h^1_{PL}`.

## Source correspondence

* `main.tex` lines 570–632 (`h^p_{PL}` and Lemma 2.1) and
  lines 666–711 (Lemma 2.5).

## Formalization notes

None for Lemma 2.1 or Lemma 2.5 (the local repairs to Proposition 2.2 and Theorem 2.4 are
formalized in `RonkinVitali.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar norm_circleChar continuous_circleChar)
open scoped ENNReal NNReal Real ComplexConjugate

private instance instFactPosOneRealPS : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma mul_circleChar_mem_ball_ps {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hrR

private lemma measurePreserving_funUnique_torus_one_ps :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) unitCircleMeasure := by
  rw [polydiscTorusMeasure_def, PolydiscHardyCore.unitCircleMeasure_def]
  exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)

private lemma funUnique_symm_eq_ps (θ : AddCircle (1 : ℝ)) :
    (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ = fun _ ↦ θ := by
  ext i; fin_cases i; rfl

/-! ### Section 1: Privalov Spaces $h^p_{PL}$ and Radial Boundary Values -/

section PrivalovDefs

/-- Membership in the Privalov space $h^p_{PL}$ on the unit disc (`main.tex:575-579`,
Eq. (2.1)): `u` is logarithmically subharmonic on `ball (0 : ℂ) 1` and its radial $L^p$
means are uniformly bounded for `0 ≤ r < 1`. -/
def IsPrivalov (p : ℝ) (u : ℂ → ℝ) : Prop :=
  IsLogSubharmonicOn u (ball (0 : ℂ) 1) ∧
    ∃ C : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ θ, |u ((r : ℂ) * circleChar θ)| ^ p ∂unitCircleMeasure ≤ C

theorem isPrivalov_def (p : ℝ) (u : ℂ → ℝ) :
    IsPrivalov p u ↔ IsLogSubharmonicOn u (ball (0 : ℂ) 1) ∧
      ∃ C : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
        ∫ θ, |u ((r : ℂ) * circleChar θ)| ^ p ∂unitCircleMeasure ≤ C := Iff.rfl

/-- Bundled Privalov space $h^p_{PL}$ of functions supported on `ball (0 : ℂ) 1` satisfying
`IsPrivalov p`. -/
structure PrivalovSpace (p : ℝ) where
  /-- Underlying real-valued function on `ℂ`, supported on `ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℝ
  /-- Canonical extension by zero outside the open unit disc `ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ z ∉ ball (0 : ℂ) 1, toFun z = 0
  /-- Proof that `toFun` belongs to the Privalov class `IsPrivalov p`. -/
  isPrivalov' : IsPrivalov p toFun

instance (p : ℝ) : CoeFun (PrivalovSpace p) (fun _ ↦ ℂ → ℝ) := ⟨PrivalovSpace.toFun⟩

theorem PrivalovSpace.isPrivalov {p : ℝ} (u : PrivalovSpace p) : IsPrivalov p u := u.isPrivalov'

theorem PrivalovSpace.isLogSubharmonicOn {p : ℝ} (u : PrivalovSpace p) :
    IsLogSubharmonicOn u (ball (0 : ℂ) 1) := u.isPrivalov'.1

theorem continuousOn_finset_prod {ι X R : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → X → R} {U : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
      have heq : (fun x ↦ ∏ i ∈ insert a t, f i x) = fun x ↦ f a x * ∏ i ∈ t, f i x :=
        funext fun _ ↦ Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem finset_prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a t)
      have hale := hfg a (Finset.mem_insert_self a t)
      have ht0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hale
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        ht0 (ha0.trans hale)

theorem measurable_indicator_of_isLogSubharmonicOn {u : ℂ → ℝ}
    (hu : IsLogSubharmonicOn u (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator u) := by
  refine measurable_of_Iio fun c ↦ ?_
  have hopen : IsOpen {z ∈ ball (0 : ℂ) 1 | u z < c} :=
    isOpen_iff_mem_nhds.mpr fun z ⟨hz, hzc⟩ ↦ by
      rcases mem_nhdsWithin.mp (hu.upperSemicontinuousOn z hz c hzc) with ⟨U, hU, hzU, hsub⟩
      exact mem_of_superset (isOpen_ball.inter hU |>.mem_nhds ⟨hz, hzU⟩) fun ζ hζ ↦
        ⟨hζ.1, hsub ⟨hζ.2, hζ.1⟩⟩
  have hpre : (ball (0 : ℂ) 1).indicator u ⁻¹' Iio c =
      {z ∈ ball (0 : ℂ) 1 | u z < c} ∪ (if 0 < c then (ball (0 : ℂ) 1)ᶜ else ∅) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [mem_preimage, indicator_of_mem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
        true_and]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h2 ↦ by
        split_ifs at h2 with hc
        · exact absurd hz h2
        · exact False.elim h2⟩
    · simp only [mem_preimage, indicator_of_notMem hz, mem_Iio, mem_union, mem_ofPred_eq, hz,
        false_and, false_or]
      by_cases hc : 0 < c <;> simp [hc, hz]
  rw [hpre]; refine hopen.measurableSet.union ?_
  split_ifs <;> [exact measurableSet_ball.compl; exact MeasurableSet.empty]

theorem measurable_radial_of_isLogSubharmonicOn {u : ℂ → ℝ}
    (hu : IsLogSubharmonicOn u (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Measurable (fun θ : AddCircle (1 : ℝ) ↦ u ((r : ℂ) * circleChar θ)) := by
  have heq : (fun θ : AddCircle (1 : ℝ) ↦ u ((r : ℂ) * circleChar θ)) =
      fun θ ↦ (ball (0 : ℂ) 1).indicator u ((r : ℂ) * circleChar θ) :=
    funext fun θ ↦ (indicator_of_mem (mul_circleChar_mem_ball_ps hr.1 hr.2 θ) u).symm
  rw [heq]
  exact (measurable_indicator_of_isLogSubharmonicOn hu).comp
    (continuous_const.mul continuous_circleChar).measurable

theorem integrable_radial_rpow_of_isLogSubharmonicOn {u : ℂ → ℝ}
    (hu : IsLogSubharmonicOn u (ball (0 : ℂ) 1)) {p : ℝ} (hp : 0 < p) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦ u ((r : ℂ) * circleChar θ) ^ p) unitCircleMeasure := by
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2
  have husc_coe : UpperSemicontinuousOn (fun z ↦ (u z : EReal)) (closedBall (0 : ℂ) r) :=
    fun z hz c hc ↦ by
      induction c using EReal.rec with
      | bot => simp at hc
      | coe b =>
          exact ((hu.upperSemicontinuousOn.mono hcb_sub) z hz b (EReal.coe_lt_coe_iff.mp hc)).mono
            fun w hw ↦ EReal.coe_lt_coe_iff.mpr hw
      | top => exact Filter.univ_mem' fun _ ↦ EReal.coe_lt_top _
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall (0 : ℂ) r)
    (fun _ _ ↦ EReal.coe_lt_top _) husc_coe
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  refine (integrable_const ((max M 0) ^ p)).mono'
    (((measurable_radial_of_isLogSubharmonicOn hu hr).pow_const p).aestronglyMeasurable)
    (Eventually.of_forall fun θ ↦ ?_)
  have hz_cb : (r : ℂ) * circleChar θ ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
      norm_circleChar, mul_one]
  have hu_nn := hu.nonneg (hcb_sub hz_cb)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_nn p)]
  exact Real.rpow_le_rpow hu_nn ((EReal.coe_le_coe_iff.mp (hM _ hz_cb)).trans (le_max_left _ _))
    hp.le

/-- Explicit radial boundary value `u*(e^{2πiθ})` of `u : ℂ → ℝ` on `AddCircle (1 : ℝ)` along
`rn n = 1 - (n + 2)⁻¹` (`main.tex:580-582`). -/
def privalovBoundaryValue (u : ℂ → ℝ) (θ : AddCircle (1 : ℝ)) : ℝ :=
  (liminf (fun n : ℕ ↦
    ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))) atTop).toReal

theorem privalovBoundaryValue_def (u : ℂ → ℝ) :
    privalovBoundaryValue u = fun θ ↦
      (liminf (fun n : ℕ ↦
        ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))) atTop).toReal := by
  rfl

@[simp, grind =] theorem privalovBoundaryValue_apply (u : ℂ → ℝ) (θ : AddCircle (1 : ℝ)) :
    privalovBoundaryValue u θ =
      (liminf (fun n : ℕ ↦
        ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))) atTop).toReal := by
  rfl

theorem privalovBoundaryValue_nonneg (u : ℂ → ℝ) (θ : AddCircle (1 : ℝ)) :
    0 ≤ privalovBoundaryValue u θ := ENNReal.toReal_nonneg

theorem measurable_privalovBoundaryValue {u : ℂ → ℝ}
    (hu : IsLogSubharmonicOn u (ball (0 : ℂ) 1)) :
    Measurable (privalovBoundaryValue u) := by
  have hm : ∀ n : ℕ, Measurable (fun θ : AddCircle (1 : ℝ) ↦
      ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))) := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ENNReal.measurable_ofReal.comp (measurable_radial_of_isLogSubharmonicOn hu
      ⟨by linarith [inv_lt_one_of_one_lt₀ h2], by linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩)
  exact (Measurable.liminf hm).ennreal_toReal

theorem privalovBoundaryValue_eq_zero_of_eq_zero {u : ℂ → ℝ}
    (hu0 : ∀ z ∈ ball (0 : ℂ) 1, u z = 0) (θ : AddCircle (1 : ℝ)) :
    privalovBoundaryValue u θ = 0 := by
  have heq : (fun n : ℕ ↦ ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ))) =
      fun _ ↦ 0 := funext fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hu0 _ (mul_circleChar_mem_ball_ps (by linarith [inv_lt_one_of_one_lt₀ h2])
      (by linarith [inv_pos.mpr (zero_lt_one.trans h2)]) θ), ENNReal.ofReal_zero]
  rw [privalovBoundaryValue_apply, heq, liminf_const, ENNReal.toReal_zero]

end PrivalovDefs

/-! ### Section 2: Szegő Outer Majorant and Radial $L^p$ Convergence (`main.tex:580-620`) -/

section SzegoOuter

private lemma max_erealLog_toReal_le_rpow {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    max ((erealLog t).toReal) 0 ≤ q⁻¹ * t ^ q := by
  have hrhs_nn : 0 ≤ q⁻¹ * t ^ q := mul_nonneg (inv_nonneg.mpr hq.le) (Real.rpow_nonneg ht q)
  rcases le_or_gt t 1 with hle1 | hgt1
  · have hnp : (erealLog t).toReal ≤ 0 := by
      rcases ht.eq_or_lt with rfl | hpos
      · simp
      · rw [erealLog_of_pos hpos, EReal.toReal_coe]
        exact Real.log_nonpos hpos.le hle1
    rw [max_eq_right hnp]; exact hrhs_nn
  · have hpos : 0 < t := zero_lt_one.trans hgt1
    rw [erealLog_of_pos hpos, EReal.toReal_coe,
      max_eq_left (Real.log_nonneg hgt1.le)]
    have hlog_pow : Real.log (t ^ q) = q * Real.log t := Real.log_rpow hpos q
    have h1 : Real.log (t ^ q) ≤ t ^ q :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos q)).trans (by linarith)
    calc Real.log t = q⁻¹ * Real.log (t ^ q) := by rw [hlog_pow, inv_mul_cancel_left₀ hq.ne']
      _ ≤ q⁻¹ * t ^ q := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hq.le)

private lemma exp_diskPoissonIntegral_le {φ : AddCircle (1 : ℝ) → ℝ}
    (hφ_int : Integrable φ unitCircleMeasure)
    (hexp_int : Integrable (fun θ ↦ Real.exp (φ θ)) unitCircleMeasure)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Real.exp (diskPoissonIntegral φ w) ≤ diskPoissonIntegral (fun θ ↦ Real.exp (φ θ)) w := by
  set m : ℝ := diskPoissonIntegral φ w
  let P : AddCircle (1 : ℝ) → ℝ := fun θ ↦ poissonKernel 0 w (circleChar θ)
  have hP_nn : ∀ θ, 0 ≤ P θ := poissonKernel_circleChar_nonneg (mem_ball_zero_iff.mp hw).le
  have hP_int1 : ∫ θ, P θ ∂unitCircleMeasure = 1 := integral_poissonKernel_circleChar_eq_one hw
  have hP_int : Integrable P unitCircleMeasure :=
    (continuous_poissonKernel_circleChar fun hs ↦
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPφ_int : Integrable (fun θ ↦ P θ * φ θ) unitCircleMeasure :=
    integrable_poissonKernel_mul_of_integrable hφ_int hw
  have hPexp_int : Integrable (fun θ ↦ P θ * Real.exp (φ θ)) unitCircleMeasure :=
    integrable_poissonKernel_mul_of_integrable hexp_int hw
  have hpt : ∀ θ, P θ * (1 - m) + P θ * φ θ ≤
      Real.exp (-m) * (P θ * Real.exp (φ θ)) := fun θ ↦ by
    have h1 := Real.add_one_le_exp (φ θ - m)
    have h2 : Real.exp (φ θ - m) = Real.exp (-m) * Real.exp (φ θ) := by
      rw [sub_eq_neg_add, Real.exp_add]
    have hm_le := mul_le_mul_of_nonneg_left h1 (hP_nn θ)
    rw [h2] at hm_le; linarith
  have hint_le : (∫ θ, P θ * (1 - m) + P θ * φ θ ∂unitCircleMeasure) ≤
      ∫ θ, Real.exp (-m) * (P θ * Real.exp (φ θ)) ∂unitCircleMeasure :=
    integral_mono ((hP_int.mul_const (1 - m)).add hPφ_int)
      (hPexp_int.const_mul (Real.exp (-m))) hpt
  rw [integral_add (hP_int.mul_const (1 - m)) hPφ_int, integral_mul_const, hP_int1, one_mul,
    show ∫ θ, P θ * φ θ ∂unitCircleMeasure = m from (diskPoissonIntegral_apply φ w).symm,
    sub_add_cancel,
    integral_const_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (Real.exp_pos m).le
  rw [diskPoissonIntegral_apply]
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

/-- **Szegő Outer Majorant Theorem for $h^p_{PL}$** (`main.tex:600-620`): every non-identically-zero
`u` satisfying `IsPrivalov p u` (`0 < p`) has positive radial boundary value almost everywhere,
integrable `log (privalovBoundaryValue u)` and `privalovBoundaryValue u ^ p`, and admits an outer
majorant `f : PolydiscHardy p 1` with `u w ≤ ‖f (fun _ ↦ w)‖` on `ball (0 : ℂ) 1` and
`‖radialBoundaryValue f (fun _ ↦ θ)‖ = privalovBoundaryValue u θ` almost everywhere. -/
theorem exists_szego_outer_majorant {p : ℝ} (hp : 0 < p) {u : ℂ → ℝ} (hu : IsPrivalov p u)
    (hne0 : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) :
    (∀ᵐ θ ∂unitCircleMeasure,
      0 < privalovBoundaryValue u θ ∧
        Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
          (𝓝 (privalovBoundaryValue u θ))) ∧
    Integrable (fun θ ↦ Real.log (privalovBoundaryValue u θ)) unitCircleMeasure ∧
    Integrable (fun θ ↦ privalovBoundaryValue u θ ^ p) unitCircleMeasure ∧
    ∃ f : PolydiscHardy p 1,
      (∀ w ∈ ball (0 : ℂ) 1, u w ≤ ‖f (fun _ ↦ w)‖) ∧
      (∀ᵐ θ ∂unitCircleMeasure,
        ‖radialBoundaryValue f (fun _ ↦ θ)‖ = privalovBoundaryValue u θ) ∧
      ‖f‖ ^ p = ∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure := by
  have : Fact (0 < p) := ⟨hp⟩
  obtain ⟨z₀, hz₀, huz₀_ne⟩ := hne0
  obtain ⟨C₀, hC₀⟩ := hu.2
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hu_mean_le : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ θ, u ((r : ℂ) * circleChar θ) ^ p ∂unitCircleMeasure ≤ C := fun r hr ↦ by
    have heq : (fun θ ↦ u ((r : ℂ) * circleChar θ) ^ p) =
        fun θ ↦ |u ((r : ℂ) * circleChar θ)| ^ p := funext fun θ ↦ by
      rw [abs_of_nonneg (hu.1.nonneg (mul_circleChar_mem_ball_ps hr.1 hr.2 θ))]
    rw [heq]; exact (hC₀ r hr).trans (le_max_left _ _)
  let v : ℂ → EReal := fun z ↦ erealLog (u z)
  have hv : IsSubharmonicERealOn v (ball (0 : ℂ) 1) := hu.1.isSubharmonicERealOn_erealLog
  have hv_ne : ∃ z₁ ∈ ball (0 : ℂ) 1, v z₁ ≠ ⊥ := ⟨z₀, hz₀, by
    have hpos : 0 < u z₀ := (hu.1.nonneg hz₀).lt_of_ne' huz₀_ne
    dsimp [v]; rw [erealLog_of_pos hpos]; exact EReal.coe_ne_bot _⟩
  have hhalf_pos : 0 < p / 2 := half_pos hp
  have hv_pt : ∀ z ∈ ball (0 : ℂ) 1,
      max ((v z).toReal) 0 ≤ (2 / p) * u z ^ (p / 2) := fun z hz ↦ by
    have h1 := max_erealLog_toReal_le_rpow hhalf_pos (hu.1.nonneg hz)
    rwa [inv_div] at h1
  have hv_bdd : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure ≤
        (2 / p) * (1 + C) := fun r hr ↦ by
    have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    have hv_int := (integrable_toReal_radial_of_isSubharmonicERealOn hv hv_ne hr).sup
      (integrable_const 0)
    have hu_int := integrable_radial_rpow_of_isLogSubharmonicOn hu.1 hp hr_ico
    have hdom_int : Integrable (fun θ ↦ (2 / p) * (1 + u ((r : ℂ) * circleChar θ) ^ p))
        unitCircleMeasure := ((integrable_const 1).add hu_int).const_mul (2 / p)
    have hdom_pt : ∀ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ≤
        (2 / p) * (1 + u ((r : ℂ) * circleChar θ) ^ p) := fun θ ↦ by
      have hz_θ := mul_circleChar_mem_ball_ps hr.1.le hr.2 θ
      have hu_nn := hu.1.nonneg hz_θ
      refine (hv_pt _ hz_θ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rcases le_or_gt (u ((r : ℂ) * circleChar θ)) 1 with hle1 | hgt1
      · have h1 : u ((r : ℂ) * circleChar θ) ^ (p / 2) ≤ 1 :=
          Real.rpow_le_one hu_nn hle1 hhalf_pos.le
        linarith [Real.rpow_nonneg hu_nn p]
      · have h1 : u ((r : ℂ) * circleChar θ) ^ (p / 2) ≤ u ((r : ℂ) * circleChar θ) ^ p :=
          Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
        linarith
    calc ∫ θ, max ((v ((r : ℂ) * circleChar θ)).toReal) 0 ∂unitCircleMeasure
        ≤ ∫ θ, (2 / p) * (1 + u ((r : ℂ) * circleChar θ) ^ p) ∂unitCircleMeasure :=
          integral_mono hv_int hdom_int hdom_pt
      _ = (2 / p) * (1 + ∫ θ, u ((r : ℂ) * circleChar θ) ^ p ∂unitCircleMeasure) := by
          rw [integral_const_mul, integral_add (integrable_const 1) hu_int, integral_const,
            probReal_univ, one_smul]
      _ ≤ (2 / p) * (1 + C) :=
          mul_le_mul_of_nonneg_left (add_le_add_right (hu_mean_le r hr_ico) 1) (by positivity)
  let rn : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hrn : ∀ n, rn n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by dsimp [rn]; linarith [inv_lt_one_of_one_lt₀ h2],
      by dsimp [rn]; linarith [inv_pos.mpr (zero_lt_one.trans h2)]⟩
  have hrn_tend : Tendsto rn atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)),
    Eventually.of_forall fun n ↦ (hrn n).2⟩
  have hv_ui : UnifIntegrable
      (fun n : ℕ ↦ fun θ ↦ max ((v ((rn n : ℂ) * circleChar θ)).toReal) 0)
      1 unitCircleMeasure := by
    refine unifIntegrable_of_lintegral_rpow_le (p := 2)
      (M := ENNReal.ofReal ((2 / p) ^ 2 * C)) one_lt_two ENNReal.ofReal_lt_top
      (fun n ↦ ((integrable_toReal_radial_of_isSubharmonicERealOn hv hv_ne (hrn n)).sup
        (integrable_const 0)).aestronglyMeasurable) fun n ↦ ?_
    have hr_ico : rn n ∈ Ico (0 : ℝ) 1 := ⟨(hrn n).1.le, (hrn n).2⟩
    have hu_int := integrable_radial_rpow_of_isLogSubharmonicOn hu.1 hp hr_ico
    calc ∫⁻ θ, ‖max ((v ((rn n : ℂ) * circleChar θ)).toReal) 0‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure
        ≤ ∫⁻ θ, ENNReal.ofReal ((2 / p) ^ 2 * u ((rn n : ℂ) * circleChar θ) ^ p)
            ∂unitCircleMeasure := lintegral_mono fun θ ↦ by
          have hz_θ := mul_circleChar_mem_ball_ps (hrn n).1.le (hrn n).2 θ
          have hu_nn := hu.1.nonneg hz_θ
          have hsq : (max ((v ((rn n : ℂ) * circleChar θ)).toReal) 0) ^ 2 ≤
              (2 / p) ^ 2 * u ((rn n : ℂ) * circleChar θ) ^ p := by
            have h1 := pow_le_pow_left₀ (le_max_right _ _) (hv_pt _ hz_θ) 2
            rwa [mul_pow, ← Real.rpow_natCast (u _ ^ (p / 2)) 2,
              ← Real.rpow_mul hu_nn, show (p / 2) * ((2 : ℕ) : ℝ) = p by push_cast; ring] at h1
          rw [Real.eNorm_eq_ofReal (le_max_right _ _),
            ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) zero_le_two,
            Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (∫ θ, (2 / p) ^ 2 * u ((rn n : ℂ) * circleChar θ) ^ p
            ∂unitCircleMeasure) :=
          (ofReal_integral_eq_lintegral_ofReal (hu_int.const_mul _)
            (Eventually.of_forall fun θ ↦ mul_nonneg (sq_nonneg _)
              (Real.rpow_nonneg (hu.1.nonneg
                (mul_circleChar_mem_ball_ps (hrn n).1.le (hrn n).2 θ)) p))).symm
      _ ≤ ENNReal.ofReal ((2 / p) ^ 2 * C) := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hu_mean_le _ hr_ico)
            (sq_nonneg _))
  -- Radial boundary convergence of `u` via `exp (subharmonicRadialBoundaryValue v)`:
  have hae_u : ∀ᵐ θ ∂unitCircleMeasure,
      0 < privalovBoundaryValue u θ ∧
        privalovBoundaryValue u θ = Real.exp (subharmonicRadialBoundaryValue v θ) ∧
        Real.log (privalovBoundaryValue u θ) = subharmonicRadialBoundaryValue v θ ∧
        Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
          (𝓝 (privalovBoundaryValue u θ)) := by
    filter_upwards [ae_tendsto_radial_subharmonicEReal hv hv_ne hv_bdd] with θ ⟨hv_er, hv_re⟩
    set L : ℝ := subharmonicRadialBoundaryValue v θ
    have hu_tend : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (Real.exp L)) := by
      refine ((Real.continuous_exp.tendsto L).comp hv_re).congr' ?_
      filter_upwards [hv_er.eventually
        (Ioi_mem_nhds (EReal.coe_lt_coe_iff.mpr (sub_one_lt L))),
        Ioo_mem_nhdsLT zero_lt_one] with r hgt hr
      have hu_pos : 0 < u ((r : ℂ) * circleChar θ) := by
        by_contra hle; rw [not_lt] at hle
        have hbot : v ((r : ℂ) * circleChar θ) = ⊥ := erealLog_of_nonpos hle
        rw [hbot] at hgt; exact not_lt_bot hgt
      dsimp [v]; rw [erealLog_of_pos hu_pos, EReal.toReal_coe, Real.exp_log hu_pos]
    have hpb_eq : privalovBoundaryValue u θ = Real.exp L := by
      have hseq : liminf
          (fun n : ℕ ↦ ENNReal.ofReal (u (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) * circleChar θ)))
          atTop = ENNReal.ofReal (Real.exp L) :=
        (((ENNReal.continuous_ofReal.tendsto (Real.exp L)).comp
          (hu_tend.comp hrn_tend)).congr fun _ ↦ rfl).liminf_eq
      rw [privalovBoundaryValue_apply, hseq, ENNReal.toReal_ofReal (Real.exp_pos L).le]
    exact ⟨hpb_eq ▸ Real.exp_pos L, hpb_eq, by rw [hpb_eq, Real.log_exp], hpb_eq ▸ hu_tend⟩
  have hlog_int : Integrable (fun θ ↦ Real.log (privalovBoundaryValue u θ)) unitCircleMeasure :=
    (integrable_subharmonicRadialBoundaryValue hv hv_ne hv_bdd).congr
      (hae_u.mono fun θ hθ ↦ hθ.2.2.1.symm)
  have hrpow_int : Integrable (fun θ ↦ privalovBoundaryValue u θ ^ p) unitCircleMeasure := by
    refine ⟨((measurable_privalovBoundaryValue hu.1).pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun θ ↦
      Real.rpow_nonneg (privalovBoundaryValue_nonneg u θ) p)]
    have hm_n : ∀ n, Measurable (fun θ ↦
        ENNReal.ofReal (u ((rn n : ℂ) * circleChar θ) ^ p)) := fun n ↦
      ENNReal.measurable_ofReal.comp
        ((measurable_radial_of_isLogSubharmonicOn hu.1 ⟨(hrn n).1.le, (hrn n).2⟩).pow_const p)
    have hae_lim : (fun θ ↦ ENNReal.ofReal (privalovBoundaryValue u θ ^ p)) =ᵐ[unitCircleMeasure]
        fun θ ↦ liminf (fun n ↦ ENNReal.ofReal (u ((rn n : ℂ) * circleChar θ) ^ p)) atTop :=
      hae_u.mono fun θ hθ ↦ (((ENNReal.continuous_ofReal.tendsto _).comp
        (((Real.continuous_rpow_const hp.le).tendsto _).comp
          (hθ.2.2.2.comp hrn_tend))).liminf_eq).symm
    have hn_le : ∀ n, ∫⁻ θ, ENNReal.ofReal (u ((rn n : ℂ) * circleChar θ) ^ p)
        ∂unitCircleMeasure ≤ ENNReal.ofReal C := fun n ↦ by
      have hr_ico : rn n ∈ Ico (0 : ℝ) 1 := ⟨(hrn n).1.le, (hrn n).2⟩
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_radial_rpow_of_isLogSubharmonicOn hu.1 hp hr_ico)
        (Eventually.of_forall fun θ ↦
          Real.rpow_nonneg (hu.1.nonneg (mul_circleChar_mem_ball_ps hr_ico.1 hr_ico.2 θ)) p)]
      exact ENNReal.ofReal_le_ofReal (hu_mean_le _ hr_ico)
    rw [lintegral_congr_ae hae_lim]
    exact (lintegral_liminf_le hm_n).trans_lt
      ((liminf_le_of_frequently_le' (Frequently.of_forall hn_le)).trans_lt ENNReal.ofReal_lt_top)
  -- Construct the Szegő outer function `f`:
  let g : AddCircle (1 : ℝ) → ℝ := fun θ ↦ Real.log (privalovBoundaryValue u θ)
  let F₀ : ℂ → ℂ := fun w ↦ Complex.exp (diskHerglotzIntegral g w)
  let Ffun : (Fin 1 → ℂ) → ℂ := fun z ↦ F₀ (z 0)
  have hF₀_diff : DifferentiableOn ℂ F₀ (ball (0 : ℂ) 1) :=
    Complex.differentiable_exp.comp_differentiableOn
      (differentiableOn_diskHerglotzIntegral hlog_int)
  have hFfun_diff : DifferentiableOn ℂ Ffun (unitPolydisc 1) :=
    hF₀_diff.comp (differentiable_apply 0).differentiableOn fun z hz ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
  have hF₀_norm : ∀ w ∈ ball (0 : ℂ) 1, ‖F₀ w‖ = Real.exp (diskPoissonIntegral g w) :=
    fun w hw ↦ by
      dsimp [F₀]; rw [Complex.norm_exp, re_diskHerglotzIntegral_eq_diskPoissonIntegral hlog_int hw]
  have hu_le_F₀ : ∀ w ∈ ball (0 : ℂ) 1, u w ≤ ‖F₀ w‖ := fun w hw ↦ by
    rw [hF₀_norm w hw]
    rcases (hu.1.nonneg hw).eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · have hmaj := subharmonicEReal_le_diskPoissonIntegral_of_unifIntegrable_pos hv hv_ne hv_bdd
        hv_ui hw
      have hpoiss_eq : diskPoissonIntegral (subharmonicRadialBoundaryValue v) w =
          diskPoissonIntegral g w := by
        rw [diskPoissonIntegral_apply, diskPoissonIntegral_apply]
        exact integral_congr_ae (hae_u.mono fun θ hθ ↦ by dsimp only [g]; rw [hθ.2.2.1])
      dsimp [v] at hmaj
      rw [erealLog_of_pos hpos, hpoiss_eq, EReal.coe_le_coe_iff] at hmaj
      simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hmaj
  have hF₀_rpow_le : ∀ w ∈ ball (0 : ℂ) 1,
      ‖F₀ w‖ ^ p ≤ diskPoissonIntegral (fun θ ↦ privalovBoundaryValue u θ ^ p) w := fun w hw ↦ by
    rw [hF₀_norm w hw, ← Real.exp_mul, mul_comm]
    have hmul_poiss : p * diskPoissonIntegral g w =
        diskPoissonIntegral (fun θ ↦ p * g θ) w := by
      rw [diskPoissonIntegral_apply, diskPoissonIntegral_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hexp_eq : (fun θ ↦ Real.exp (p * g θ)) =ᵐ[unitCircleMeasure]
        fun θ ↦ privalovBoundaryValue u θ ^ p := hae_u.mono fun θ hθ ↦ by
      dsimp [g]; rw [mul_comm, ← Real.rpow_def_of_pos hθ.1]
    have hexp_int : Integrable (fun θ ↦ Real.exp (p * g θ)) unitCircleMeasure :=
      hrpow_int.congr hexp_eq.symm
    rw [hmul_poiss]
    refine (exp_diskPoissonIntegral_le (hlog_int.const_mul p) hexp_int hw).trans_eq ?_
    rw [diskPoissonIntegral_apply, diskPoissonIntegral_apply]
    exact integral_congr_ae (hexp_eq.mono fun θ hθ ↦ by dsimp only [g] at hθ ⊢; rw [hθ])
  have hFfun_mean : ∀ r ∈ Ico (0 : ℝ) 1,
      polydiscRadialMean p Ffun (fun _ ↦ r) ≤
        ∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure := fun r hr ↦ by
    have hm_eq : polydiscRadialMean p Ffun (fun _ ↦ r) =
        ∫ θ, ‖F₀ ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp [Ffun]; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
    rw [hm_eq]
    have hpoiss_harm := harmonicOnNhd_diskPoissonIntegral hrpow_int
    have hpoiss_mean : ∫ θ, diskPoissonIntegral (fun ψ ↦ privalovBoundaryValue u ψ ^ p)
        ((r : ℂ) * circleChar θ) ∂unitCircleMeasure =
        ∫ ψ, privalovBoundaryValue u ψ ^ p ∂unitCircleMeasure := by
      rcases hr.1.eq_or_lt with rfl | hr_pos
      · simp only [Complex.ofReal_zero, zero_mul, diskPoissonIntegral_zero_right,
          integral_const, probReal_univ, one_smul]
      · have hm := (show HarmonicOnNhd
            (diskPoissonIntegral (fun ψ ↦ privalovBoundaryValue u ψ ^ p))
            (closedBall (0 : ℂ) |r|) by
          rw [abs_of_pos hr_pos]; exact hpoiss_harm.mono (closedBall_subset_ball hr.2)
          ).circleAverage_eq
        rwa [circleAverage_eq_integral_unitCircleMeasure, diskPoissonIntegral_zero_right] at hm
    have hF_r_int : Integrable (fun θ ↦ ‖F₀ ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
      ((hF₀_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        fun θ ↦ mul_circleChar_mem_ball_ps hr.1 hr.2 θ).norm.rpow_const
        fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP_r_int : Integrable (fun θ ↦
        diskPoissonIntegral (fun ψ ↦ privalovBoundaryValue u ψ ^ p) ((r : ℂ) * circleChar θ))
        unitCircleMeasure :=
      (hpoiss_harm.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
        fun θ ↦ mul_circleChar_mem_ball_ps hr.1 hr.2 θ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (integral_mono hF_r_int hP_r_int fun θ ↦
      hF₀_rpow_le _ (mul_circleChar_mem_ball_ps hr.1 hr.2 θ)).trans_eq hpoiss_mean
  have hFfun_bd : SatisfiesPolydiscHardyBound p 1 Ffun :=
    (satisfiesPolydiscHardyBound_iff_diag hp 1 hFfun_diff).mpr
      ⟨∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure, hFfun_mean⟩
  let f : PolydiscHardy p 1 := PolydiscHardy.mkOfDifferentiableOn Ffun hFfun_diff hFfun_bd
  have hf_val : ∀ w ∈ ball (0 : ℂ) 1, f (fun _ ↦ w) = F₀ w := fun w hw ↦
    PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hFfun_diff hFfun_bd
      (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw)
  have hf_bdy : ∀ᵐ θ ∂unitCircleMeasure,
      ‖radialBoundaryValue f (fun _ ↦ θ)‖ = privalovBoundaryValue u θ := by
    have hmp := measurePreserving_funUnique_torus_one_ps
    have hae_rad : ∀ᵐ θ ∂unitCircleMeasure,
        HasRadialLimit f (fun _ ↦ θ) (radialBoundaryValue f (fun _ ↦ θ)) :=
      (hmp.symm.quasiMeasurePreserving.ae (ae_hasRadialLimit f)).mono fun θ hθ ↦ by
        change HasRadialLimit f ((MeasurableEquiv.funUnique _ _).symm θ)
          (radialBoundaryValue f ((MeasurableEquiv.funUnique _ _).symm θ)) at hθ
        rwa [funUnique_symm_eq_ps] at hθ
    filter_upwards [hae_rad, ae_tendsto_diskPoissonIntegral_radial hlog_int, hae_u]
      with θ hrad hpoiss ⟨hu_pos, _, _, _⟩
    have ht1 : Tendsto (fun r : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ θ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖radialBoundaryValue f (fun _ ↦ θ)‖) := hrad.norm
    have ht2 : Tendsto (fun r : ℝ ↦ ‖f (polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ θ))‖)
        (𝓝[<] (1 : ℝ)) (𝓝 (privalovBoundaryValue u θ)) := by
      have hexp_t : Tendsto (fun r : ℝ ↦ Real.exp (diskPoissonIntegral g ((r : ℂ) * circleChar θ)))
          (𝓝[<] (1 : ℝ)) (𝓝 (privalovBoundaryValue u θ)) := by
        simpa only [Function.comp_def, g, Real.exp_log hu_pos] using
          (Real.continuous_exp.tendsto (g θ)).comp hpoiss
      refine hexp_t.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have harg : polydiscRadialPoint (fun _ : Fin 1 ↦ r) (fun _ ↦ θ) =
          fun _ ↦ (r : ℂ) * circleChar θ := by
        ext _; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      dsimp only [g]
      rw [harg, hf_val _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ),
        hF₀_norm _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ)]
    exact tendsto_nhds_unique ht1 ht2
  have hf_norm : ‖f‖ ^ p = ∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure := by
    rw [← integral_norm_radialBoundaryValue_rpow_eq_norm_rpow f,
      integral_polydiscTorusMeasure_one]
    exact integral_congr_ae (hf_bdy.mono fun θ hθ ↦ by dsimp; rw [hθ])
  exact ⟨hae_u.mono fun θ hθ ↦ ⟨hθ.1, hθ.2.2.2⟩, hlog_int, hrpow_int, f,
    fun w hw ↦ (hu_le_F₀ w hw).trans_eq (by rw [hf_val w hw]), hf_bdy, hf_norm⟩

/-- Radial convergence almost everywhere and in $L^p(\mathbf{T})$ for every `u ∈ h^p_{PL}` (`0 < p`,
`main.tex:580-585`). -/
theorem radial_convergence_isPrivalov {p : ℝ} (hp : 0 < p) {u : ℂ → ℝ} (hu : IsPrivalov p u) :
    (∀ᵐ θ ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
        (𝓝 (privalovBoundaryValue u θ))) ∧
    Integrable (fun θ ↦ privalovBoundaryValue u θ ^ p) unitCircleMeasure ∧
    Tendsto (fun r : ℝ ↦ ∫ θ, |u ((r : ℂ) * circleChar θ) - privalovBoundaryValue u θ| ^ p
        ∂unitCircleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ ∫ θ, u ((r : ℂ) * circleChar θ) ^ p ∂unitCircleMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure)) := by
  have : Fact (0 < p) := ⟨hp⟩
  by_cases hne0 : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0
  · obtain ⟨hae_pos, _, hrpow_int, f, hu_le_f, _, _⟩ := exists_szego_outer_majorant hp hu hne0
    have hae_tend : ∀ᵐ θ ∂unitCircleMeasure,
        Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ)) (𝓝[<] (1 : ℝ))
          (𝓝 (privalovBoundaryValue u θ)) := hae_pos.mono fun _ h ↦ h.2
    have hmp := measurePreserving_funUnique_torus_one_ps
    have htop : ∫⁻ v, diagRadialMaximalE f v ^ p ∂polydiscTorusMeasure 1 ≠ ⊤ :=
      ((lintegral_diagRadialMaximalE_rpow_le f).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne
    have hae_fin0 : ∀ᵐ v ∂polydiscTorusMeasure 1, diagRadialMaximalE f v < ⊤ :=
      (ae_lt_top ((measurable_diagRadialMaximalE f).pow_const p) htop).mono fun v hv ↦ by
        by_contra! heq
        rw [top_le_iff.mp heq, ENNReal.top_rpow_of_pos hp] at hv; exact lt_irrefl ⊤ hv
    have hM_int0 : Integrable (fun v ↦ (diagRadialMaximalE f v).toReal ^ p)
        (polydiscTorusMeasure 1) := by
      refine ⟨((measurable_diagRadialMaximalE f).ennreal_toReal.pow_const p).aestronglyMeasurable,
        ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        Real.rpow_nonneg ENNReal.toReal_nonneg p)]
      exact (lintegral_mono_ae (hae_fin0.mono fun v hv ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
          ENNReal.ofReal_toReal hv.ne])).trans_lt (lt_top_iff_ne_top.mpr htop)
    let M : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (diagRadialMaximalE f (fun _ ↦ θ)).toReal
    have hMp_int : Integrable (fun θ ↦ M θ ^ p) unitCircleMeasure :=
      (hmp.symm.integrable_comp_of_integrable
        (g := fun v ↦ (diagRadialMaximalE f v).toReal ^ p) hM_int0).congr
        (Eventually.of_forall fun θ ↦ by dsimp [M]; rw [funUnique_symm_eq_ps])
    have hae_fin : ∀ᵐ θ ∂unitCircleMeasure, diagRadialMaximalE f (fun _ ↦ θ) < ⊤ :=
      (hmp.symm.quasiMeasurePreserving.ae hae_fin0).mono fun θ hθ ↦ by
        change diagRadialMaximalE f ((MeasurableEquiv.funUnique _ _).symm θ) < ⊤ at hθ
        rwa [funUnique_symm_eq_ps] at hθ
    have hae_dom : ∀ᵐ θ ∂unitCircleMeasure,
        (∀ r ∈ Ico (0 : ℝ) 1, u ((r : ℂ) * circleChar θ) ≤ M θ) ∧
          privalovBoundaryValue u θ ≤ M θ := by
      filter_upwards [hae_fin, hae_tend] with θ hfin htend
      have hbd : ∀ r ∈ Ico (0 : ℝ) 1, u ((r : ℂ) * circleChar θ) ≤ M θ := fun r hr ↦ by
        have h1 := hu_le_f _ (mul_circleChar_mem_ball_ps hr.1 hr.2 θ)
        have harg : (fun _ : Fin 1 ↦ (r : ℂ) * circleChar θ) =
            polydiscRadialPoint (fun _ ↦ r) (fun _ ↦ θ) := by
          ext _; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
        rw [harg] at h1
        have h0 := enorm_apply_diag_le_diagRadialMaximalE f hr.1 hr.2 (fun _ ↦ θ)
        rw [← ofReal_norm] at h0
        exact h1.trans ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp h0)
      exact ⟨hbd, le_of_tendsto htend (by
        filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr; exact hbd r hr)⟩
    have hdiff_tend : Tendsto
        (fun r : ℝ ↦ ∫ θ, |u ((r : ℂ) * circleChar θ) - privalovBoundaryValue u θ| ^ p
          ∂unitCircleMeasure) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : AddCircle (1 : ℝ), (0 : ℝ) ∂unitCircleMeasure := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ M θ ^ p) ?_ ?_ hMp_int ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact ((continuous_abs.measurable.comp
          ((measurable_radial_of_isLogSubharmonicOn hu.1 hr).sub
            (measurable_privalovBoundaryValue hu.1))).pow_const p).aestronglyMeasurable
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        filter_upwards [hae_dom] with θ ⟨hbd, hpb⟩
        have hu_nn := hu.1.nonneg (mul_circleChar_mem_ball_ps hr.1 hr.2 θ)
        have hpb_nn := privalovBoundaryValue_nonneg u θ
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        refine Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) hp.le
        · linarith [hbd r hr]
        · linarith [hbd r hr]
      · filter_upwards [hae_tend] with θ hθ
        have hsub0 : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * circleChar θ) - privalovBoundaryValue u θ)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa only [sub_self] using hθ.sub_const (privalovBoundaryValue u θ)
        have habs0 : Tendsto
            (fun r : ℝ ↦ |u ((r : ℂ) * circleChar θ) - privalovBoundaryValue u θ|)
            (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub0
        simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using
          ((Real.continuous_rpow_const hp.le).tendsto 0).comp habs0
    have hmean_tend : Tendsto
        (fun r : ℝ ↦ ∫ θ, u ((r : ℂ) * circleChar θ) ^ p ∂unitCircleMeasure)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ M θ ^ p) ?_ ?_ hMp_int ?_
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        exact ((measurable_radial_of_isLogSubharmonicOn hu.1 hr).pow_const p).aestronglyMeasurable
      · filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
        filter_upwards [hae_dom] with θ ⟨hbd, _⟩
        have hu_nn := hu.1.nonneg (mul_circleChar_mem_ball_ps hr.1 hr.2 θ)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_nn p)]
        exact Real.rpow_le_rpow hu_nn (hbd r hr) hp.le
      · filter_upwards [hae_tend] with θ hθ
        exact ((Real.continuous_rpow_const hp.le).tendsto _).comp hθ
    exact ⟨hae_tend, hrpow_int, hdiff_tend, hmean_tend⟩
  · push Not at hne0
    have hpb0 : ∀ θ, privalovBoundaryValue u θ = 0 := privalovBoundaryValue_eq_zero_of_eq_zero hne0
    refine ⟨Eventually.of_forall fun θ ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [hpb0 θ, hne0 _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ)]),
      (integrable_zero _ _ _).congr (Eventually.of_forall fun θ ↦ by
        simp only [Pi.zero_apply, hpb0 θ, Real.zero_rpow hp.ne']),
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        symm
        exact integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ by
          simp only [Pi.zero_apply, hpb0 θ, hne0 _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ),
            sub_self, abs_zero, Real.zero_rpow hp.ne'])),
      by
        have h0 : (∫ θ, privalovBoundaryValue u θ ^ p ∂unitCircleMeasure) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ by
            simp only [Pi.zero_apply, hpb0 θ, Real.zero_rpow hp.ne'])
        rw [h0]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          symm
          exact integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ by
            simp only [Pi.zero_apply, hne0 _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ),
              Real.zero_rpow hp.ne']))⟩

end SzegoOuter

/-! ### Section 3: Lemma 2.1 and Lemma 2.5 -/

section Lemma21And25

/-- Integrability of `z ↦ ∏ j, u j z ^ p j` on `normWeightedDiskMeasure ((m : ℝ) - 2)` for tuples in
$h^{p_j}_{PL}$ (`2 ≤ m`, `0 < p j`). -/
theorem integrable_prod_rpow_privalov_disc {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) {u : Fin m → ℂ → ℝ}
    (hu : ∀ j : Fin m, IsPrivalov (p j) (u j)) :
    Integrable (fun z : ℂ ↦ ∏ j : Fin m, u j z ^ p j)
      (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
  by_cases hzero : ∃ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1, u j z = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)] with z hz
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj₀ z hz, Real.zero_rpow (hp j₀).ne'])
  · push Not at hzero
    choose hae hlog hrpow f hle hbdy hnorm
      using fun j ↦ exists_szego_outer_majorant (hp j) (hu j) (hzero j)
    have hdom_int := integrable_prod_norm_rpow_normWeightedDiskMeasure hm hp f
    have hm_ind : Measurable (fun z : ℂ ↦
        ∏ j : Fin m, ((ball (0 : ℂ) 1).indicator (u j) z) ^ p j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (measurable_indicator_of_isLogSubharmonicOn (hu j).1).pow_const (p j)
    have haesm : AEStronglyMeasurable (fun z : ℂ ↦ ∏ j : Fin m, u j z ^ p j)
        (normWeightedDiskMeasure ((m : ℝ) - 2)) :=
      hm_ind.aestronglyMeasurable.congr
        ((ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)).mono fun z hz ↦ by
          dsimp only; exact Finset.prod_congr rfl fun j _ ↦ by rw [indicator_of_mem hz])
    refine hdom_int.mono' haesm
      ((ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)).mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦
      Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))]
    exact finset_prod_le_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))
      fun j _ ↦ Real.rpow_le_rpow ((hu j).1.nonneg hz) (hle j z hz) (hp j).le

/-- **Lemma 2.1 (Inequality, `main.tex:588-592`)**: for `2 ≤ m` and
`u j ∈ h^{p_j}_{PL}` (`0 < p j`),
`∫_{𝐔} ∏_{j=1}^m u_j^{p_j} dμ_{m-2} ≤ ∏_{j=1}^m ∫_{𝐓} (u_j*)^{p_j} dm_1`. -/
theorem burbea_privalov_disc_le {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) {u : Fin m → ℂ → ℝ}
    (hu : ∀ j : Fin m, IsPrivalov (p j) (u j)) :
    ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j) ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
      ∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure := by
  by_cases hzero : ∃ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1, u j z = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hlhs0 : ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)] with z hz
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [hj₀ z hz, Real.zero_rpow (hp j₀).ne'])
    rw [hlhs0]
    exact Finset.prod_nonneg fun j _ ↦
      integral_nonneg fun θ ↦ Real.rpow_nonneg (privalovBoundaryValue_nonneg (u j) θ) (p j)
  · push Not at hzero
    choose _ _ _ f hle hbdy _
      using fun j ↦ exists_szego_outer_majorant (hp j) (hu j) (hzero j)
    calc ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j) ∂normWeightedDiskMeasure ((m : ℝ) - 2)
        ≤ ∫ z : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j)
            ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
          integral_mono_ae (integrable_prod_rpow_privalov_disc hm hp hu)
            (integrable_prod_norm_rpow_normWeightedDiskMeasure hm hp f)
            ((ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)).mono fun z hz ↦
              finset_prod_le_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))
                fun j _ ↦ Real.rpow_le_rpow ((hu j).1.nonneg hz) (hle j z hz) (hp j).le)
      _ ≤ ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j ∂unitCircleMeasure :=
          burbea_disc_complex_le hm hp f
      _ = ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure :=
          Finset.prod_congr rfl fun j _ ↦
            integral_congr_ae ((hbdy j).mono fun θ hθ ↦ by dsimp; rw [hθ])

theorem eq_zero_on_ball_of_integral_normWeightedDiskMeasure_eq_zero {q : ℝ} (hq : -1 < q)
    {D : ℂ → ℝ} (hD_cont : ContinuousOn D (ball (0 : ℂ) 1))
    (hD_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ D z)
    (hD_int : Integrable D (normWeightedDiskMeasure q))
    (hD_zero : ∫ z, D z ∂normWeightedDiskMeasure q = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, D z = 0 := by
  have hae0 : D =ᵐ[normWeightedDiskMeasure q] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_mem_ball_normWeightedDiskMeasure q).mono fun z hz ↦
        show (0 : ℂ → ℝ) z ≤ D z from hD_nn z hz)
      hD_int).mp hD_zero
  have hae1 : D =ᵐ[Complex.weightedDiskAreaMeasure q] 0 := by
    rw [normWeightedDiskMeasure_def] at hae0
    exact (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (by linarith)).ne') hae0
  have hae2 : D =ᵐ[Complex.diskAreaMeasure] 0 := by
    rw [Complex.weightedDiskAreaMeasure_def] at hae1
    filter_upwards [(ae_withDensity_iff
      ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const q).ennreal_ofReal).mp
        hae1, Complex.ae_mem_ball_diskAreaMeasure] with w hw hwB
    exact hw (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr (mem_ball_zero_iff.mp hwB))) q)).ne'
  have hae3 : D =ᵐ[volume.restrict (ball (0 : ℂ) 1)] 0 := by
    rw [Complex.diskAreaMeasure_def] at hae2
    exact (Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne') hae2
  exact fun z hz ↦ Measure.eqOn_open_of_ae_eq hae3 isOpen_ball hD_cont continuousOn_const hz

/-- **Lemma 2.1 (Continuous Equality Characterization, `main.tex:594-632`)**:
for continuous `u j ∈ h^{p_j}_{PL}` on `ball (0 : ℂ) 1` (`2 ≤ m`, `0 < p j`), equality in
`burbea_privalov_disc_le` holds if and only if either some `u j` vanishes identically on
`ball (0 : ℂ) 1`, or there exist `ζ ∈ ball (0 : ℂ) 1` and constants `lam j > 0` such that
`u j z = lam j * ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j)` for all
`z ∈ ball (0 : ℂ) 1`. -/
theorem burbea_privalov_disc_eq_iff {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) {u : Fin m → ℂ → ℝ}
    (hu : ∀ j : Fin m, IsPrivalov (p j) (u j))
    (hcont : ∀ j : Fin m, ContinuousOn (u j) (ball (0 : ℂ) 1)) :
    (∫ z : ℂ, (∏ j : Fin m, u j z ^ p j) ∂normWeightedDiskMeasure ((m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure) ↔
      (∃ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1, u j z = 0) ∨
        ∃ ζ ∈ ball (0 : ℂ) 1, ∃ lam : Fin m → ℝ,
          (∀ j : Fin m, 0 < lam j) ∧
            ∀ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1,
              u j z = lam j * ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j) := by
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  constructor
  · intro heq
    by_cases hzero : ∃ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1, u j z = 0
    · exact Or.inl hzero
    · refine Or.inr ?_
      push Not at hzero
      choose _ _ _ f hle hbdy _
        using fun j ↦ exists_szego_outer_majorant (hp j) (hu j) (hzero j)
      have hbdy_prod : (∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j ∂unitCircleMeasure) =
          ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure :=
        Finset.prod_congr rfl fun j _ ↦
          integral_congr_ae ((hbdy j).mono fun θ hθ ↦ by dsimp; rw [hθ])
      have hu_int := integrable_prod_rpow_privalov_disc hm hp hu
      have hf_int := integrable_prod_norm_rpow_normWeightedDiskMeasure hm hp f
      have hint_le : ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j)
          ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
          ∫ z : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j)
            ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
        integral_mono_ae hu_int hf_int
          ((ae_mem_ball_normWeightedDiskMeasure ((m : ℝ) - 2)).mono fun z hz ↦
            finset_prod_le_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))
              fun j _ ↦ Real.rpow_le_rpow ((hu j).1.nonneg hz) (hle j z hz) (hp j).le)
      have hf_burb := burbea_disc_complex_le hm hp f
      have hf_eq : ∫ z : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j)
          ∂normWeightedDiskMeasure ((m : ℝ) - 2) =
          ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j ∂unitCircleMeasure :=
        le_antisymm hf_burb (by linarith [hbdy_prod])
      have hdiff_zero : ∫ z : ℂ,
          ((∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j) - ∏ j : Fin m, u j z ^ p j)
          ∂normWeightedDiskMeasure ((m : ℝ) - 2) = 0 := by
        rw [integral_sub hf_int hu_int]; linarith [hbdy_prod]
      have hf_not_zero : ¬ ∃ j : Fin m, ∀ w ∈ ball (0 : ℂ) 1, f j (fun _ ↦ w) = 0 := by
        rintro ⟨j, hj⟩
        obtain ⟨z₀, hz₀, huz₀⟩ := hzero j
        have hpos : 0 < u j z₀ := ((hu j).1.nonneg hz₀).lt_of_ne' huz₀
        have hle0 := hle j z₀ hz₀
        rw [hj z₀ hz₀, norm_zero] at hle0
        exact hpos.not_ge hle0
      obtain ⟨ζ, hζ, C, hC, hfC⟩ :=
        ((burbea_disc_complex_eq_iff hm hp f).mp hf_eq).resolve_left hf_not_zero
      have hD_cont : ContinuousOn
          (fun z : ℂ ↦ (∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j) - ∏ j : Fin m, u j z ^ p j)
          (ball (0 : ℂ) 1) :=
        (continuousOn_finset_prod Finset.univ fun j _ ↦
          (((f j).continuousOn.comp (continuous_pi fun _ ↦ continuous_id).continuousOn
            fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw).norm).rpow_const
            fun _ _ ↦ Or.inr (hp j).le).sub
          (continuousOn_finset_prod Finset.univ fun j _ ↦
            ((hcont j).rpow_const fun _ _ ↦ Or.inr (hp j).le))
      have hprod_eq := eq_zero_on_ball_of_integral_normWeightedDiskMeasure_eq_zero hq hD_cont
        (fun z hz ↦ sub_nonneg.mpr (finset_prod_le_prod_of_nonneg
          (fun j _ ↦ Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))
          fun j _ ↦ Real.rpow_le_rpow ((hu j).1.nonneg hz) (hle j z hz) (hp j).le))
        (hf_int.sub hu_int) hdiff_zero
      refine ⟨ζ, hζ, fun j ↦ ‖C j‖, fun j ↦ norm_pos_iff.mpr (hC j), fun j₀ z hz ↦ ?_⟩
      have hnorm_fj : ∀ j : Fin m,
          ‖f j (fun _ ↦ z)‖ =
            ‖C j‖ * ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j) := fun j ↦ by
        have hsz := norm_polydiscSzegoPower_rpow (hp j) 1 (fun _ ↦ z) (fun _ ↦ ζ)
        have h1 : ‖(1 - z * starRingEnd ℂ ζ) ^ (-(2 / p j : ℂ))‖ =
            ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j) := by
          have hp_eq : polydiscSzegoPower (p j) 1 (fun _ ↦ z) (fun _ ↦ ζ) =
              (1 - z * starRingEnd ℂ ζ) ^ (-(2 / p j : ℂ)) := by
            rw [polydiscSzegoPower_def, Fin.prod_univ_one]
          rw [← hp_eq]
          calc ‖polydiscSzegoPower (p j) 1 (fun _ ↦ z) (fun _ ↦ ζ)‖
              = (‖polydiscSzegoPower (p j) 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ p j) ^ (1 / p j) := by
                rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp j).ne', Real.rpow_one]
            _ = (‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ 2) ^ (1 / p j) := by rw [hsz]
            _ = ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
                congr 1; push_cast; ring
        rw [hfC j z hz, norm_mul, h1]
      have hfj_pos : ∀ j : Fin m, 0 < ‖f j (fun _ ↦ z)‖ ^ p j := fun j ↦ by
        refine Real.rpow_pos_of_pos ?_ (p j)
        rw [hnorm_fj j]
        exact mul_pos (norm_pos_iff.mpr (hC j)) (Real.rpow_pos_of_pos (norm_pos_iff.mpr
          (polydiscSzegoKernel_ne_zero_of_mem
            (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz)
            (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hζ))) _)
      have hpt_eq : u j₀ z = ‖f j₀ (fun _ ↦ z)‖ := by
        by_contra hlt_ne
        have hlt : u j₀ z < ‖f j₀ (fun _ ↦ z)‖ := (hle j₀ z hz).lt_of_ne hlt_ne
        have hrp_lt : u j₀ z ^ p j₀ < ‖f j₀ (fun _ ↦ z)‖ ^ p j₀ :=
          Real.rpow_lt_rpow ((hu j₀).1.nonneg hz) hlt (hp j₀)
        have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, ‖f j (fun _ ↦ z)‖ ^ p j :=
          Finset.prod_pos fun j _ ↦ hfj_pos j
        have hrest_le : (∏ j ∈ Finset.univ.erase j₀, u j z ^ p j) ≤
            ∏ j ∈ Finset.univ.erase j₀, ‖f j (fun _ ↦ z)‖ ^ p j :=
          finset_prod_le_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg ((hu j).1.nonneg hz) (p j))
            fun j _ ↦ Real.rpow_le_rpow ((hu j).1.nonneg hz) (hle j z hz) (hp j).le
        have hprod_lt : (∏ j : Fin m, u j z ^ p j) < ∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase Finset.univ (fun j ↦ ‖f j (fun _ ↦ z)‖ ^ p j)
              (Finset.mem_univ j₀)]
          calc u j₀ z ^ p j₀ * ∏ j ∈ Finset.univ.erase j₀, u j z ^ p j
              ≤ u j₀ z ^ p j₀ * ∏ j ∈ Finset.univ.erase j₀, ‖f j (fun _ ↦ z)‖ ^ p j :=
                mul_le_mul_of_nonneg_left hrest_le (Real.rpow_nonneg ((hu j₀).1.nonneg hz) _)
            _ < ‖f j₀ (fun _ ↦ z)‖ ^ p j₀ *
                  ∏ j ∈ Finset.univ.erase j₀, ‖f j (fun _ ↦ z)‖ ^ p j :=
                mul_lt_mul_of_pos_right hrp_lt hrest_pos
        linarith [hprod_eq z hz]
      rw [hpt_eq, hnorm_fj j₀]
  · rintro (⟨j₀, hj₀⟩ | ⟨ζ, hζ, lam, hlam, hu_eq⟩)
    · have hlhs0 : ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j)
          ∂normWeightedDiskMeasure ((m : ℝ) - 2) = 0 :=
        integral_eq_zero_of_ae ((ae_mem_ball_normWeightedDiskMeasure _).mono fun z hz ↦
          Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by rw [hj₀ z hz, Real.zero_rpow (hp j₀).ne']))
      have hrhs0 : (∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
          privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ by
            simp only [Pi.zero_apply, privalovBoundaryValue_eq_zero_of_eq_zero hj₀ θ,
              Real.zero_rpow (hp j₀).ne']))
      rw [hlhs0, hrhs0]
    · have : ∀ j : Fin m, Fact (0 < p j) := fun j ↦ ⟨hp j⟩
      have hζ_mem : (fun _ : Fin 1 ↦ ζ) ∈ unitPolydisc 1 :=
        mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hζ
      let f : (j : Fin m) → PolydiscHardy (p j) 1 := fun j ↦
        lam j • polydiscSzegoPowerVec (p j) 1 hζ_mem
      have huf_eq : ∀ j : Fin m, ∀ z ∈ ball (0 : ℂ) 1, u j z = ‖f j (fun _ ↦ z)‖ := fun j z hz ↦ by
        have hz_mem : (fun _ : Fin 1 ↦ z) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz
        dsimp [f]
        rw [PolydiscHardy.real_smul_apply, polydiscSzegoPowerVec_apply_of_mem _ _ hζ_mem hz_mem,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam j).le, hu_eq j z hz]
        congr 1
        have hsz := norm_polydiscSzegoPower_rpow (hp j) 1 (fun _ ↦ z) (fun _ ↦ ζ)
        symm
        calc ‖polydiscSzegoPower (p j) 1 (fun _ ↦ z) (fun _ ↦ ζ)‖
            = (‖polydiscSzegoPower (p j) 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ p j) ^ (1 / p j) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hp j).ne', Real.rpow_one]
          _ = (‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ 2) ^ (1 / p j) := by rw [hsz]
          _ = ‖polydiscSzegoKernel 1 (fun _ ↦ z) (fun _ ↦ ζ)‖ ^ (2 / p j) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
              congr 1; push_cast; ring
      have hbdy_eq : ∀ j : Fin m, ∀ᵐ θ ∂unitCircleMeasure,
          privalovBoundaryValue (u j) θ = ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ := fun j ↦ by
        have hmp := measurePreserving_funUnique_torus_one_ps
        have hae_rad : ∀ᵐ θ ∂unitCircleMeasure,
            HasRadialLimit (f j) (fun _ ↦ θ) (radialBoundaryValue (f j) (fun _ ↦ θ)) :=
          (hmp.symm.quasiMeasurePreserving.ae (ae_hasRadialLimit (f j))).mono fun θ hθ ↦ by
            change HasRadialLimit (f j) ((MeasurableEquiv.funUnique _ _).symm θ)
              (radialBoundaryValue (f j) ((MeasurableEquiv.funUnique _ _).symm θ)) at hθ
            rwa [funUnique_symm_eq_ps] at hθ
        filter_upwards [(radial_convergence_isPrivalov (hp j) (hu j)).1, hae_rad]
          with θ hu_rad hf_rad
        refine tendsto_nhds_unique hu_rad (hf_rad.norm.congr' ?_)
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have harg : polydiscRadialPoint (fun _ : Fin 1 ↦ r) (fun _ ↦ θ) =
            fun _ ↦ (r : ℂ) * circleChar θ := by
          ext _; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
        rw [harg, ← huf_eq j _ (mul_circleChar_mem_ball_ps hr.1.le hr.2 θ)]
      have hlhs_eq : ∫ z : ℂ, (∏ j : Fin m, u j z ^ p j)
          ∂normWeightedDiskMeasure ((m : ℝ) - 2) =
          ∫ z : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ z)‖ ^ p j)
            ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
        integral_congr_ae ((ae_mem_ball_normWeightedDiskMeasure _).mono fun z hz ↦
          Finset.prod_congr rfl fun j _ ↦ by rw [huf_eq j z hz])
      have hrhs_eq : (∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
          privalovBoundaryValue (u j) θ ^ p j ∂unitCircleMeasure) =
          ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
            ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j ∂unitCircleMeasure :=
        Finset.prod_congr rfl fun j _ ↦
          integral_congr_ae ((hbdy_eq j).mono fun θ hθ ↦ by dsimp; rw [hθ])
      rw [hlhs_eq, hrhs_eq, burbea_disc_complex_eq_iff hm hp f]
      refine Or.inr ⟨ζ, hζ, fun j ↦ (lam j : ℂ),
        fun j ↦ Complex.ofReal_ne_zero.mpr (hlam j).ne', fun j w hw ↦ ?_⟩
      have hw_mem : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
        mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
      dsimp [f]
      rw [PolydiscHardy.real_smul_apply, polydiscSzegoPowerVec_apply_of_mem _ _ hζ_mem hw_mem,
        polydiscSzegoPower_def, Fin.prod_univ_one]

/-- **Lemma 2.5 (General Polydisc Form)**: for every `f : PolydiscHardy p (d + 1)`
(`0 < p`), the torus slice mean `hardySliceMean f` is continuous on `ball (0 : ℂ) 1`, belongs to
`IsPrivalov 1`, and satisfies `∫ θ, privalovBoundaryValue (hardySliceMean f) θ = ‖f‖ ^ p`. -/
theorem isPrivalov_one_hardySliceMean {p : ℝ} [Fact (0 < p)] {d : ℕ}
    (f : PolydiscHardy p (d + 1)) :
    ContinuousOn (hardySliceMean f) (ball (0 : ℂ) 1) ∧
      IsPrivalov 1 (hardySliceMean f) ∧
      ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (hardySliceMean f) θ ∂unitCircleMeasure =
        ‖f‖ ^ p := by
  have hp : 0 < p := Fact.out
  have hpriv : IsPrivalov 1 (hardySliceMean f) := ⟨isLogSubharmonicOn_hardySliceMean f,
    ‖f‖ ^ p, fun r hr ↦ by
      have heq : (fun θ ↦ |hardySliceMean f ((r : ℂ) * circleChar θ)| ^ (1 : ℝ)) =
          fun θ ↦ hardySliceMean f ((r : ℂ) * circleChar θ) := funext fun θ ↦ by
        rw [Real.rpow_one, abs_of_nonneg (hardySliceMean_nonneg f _)]
      rw [heq]; exact integral_circle_hardySliceMean_le_norm_rpow f hr⟩
  obtain ⟨_, _, _, htend_bdy⟩ := radial_convergence_isPrivalov zero_lt_one hpriv
  have htend_norm := tendsto_integral_circle_hardySliceMean f
  have heq_mean : (fun r : ℝ ↦
      ∫ θ, hardySliceMean f ((r : ℂ) * circleChar θ) ^ (1 : ℝ) ∂unitCircleMeasure) =
      fun r : ℝ ↦ ∫ θ, hardySliceMean f ((r : ℂ) * circleChar θ) ∂unitCircleMeasure :=
    funext fun r ↦ integral_congr_ae (Eventually.of_forall fun _ ↦ Real.rpow_one _)
  rw [heq_mean] at htend_bdy
  have heq_bdy : ∫ θ, privalovBoundaryValue (hardySliceMean f) θ ∂unitCircleMeasure = ‖f‖ ^ p := by
    have h := tendsto_nhds_unique htend_bdy htend_norm
    have h1 : (fun θ ↦ privalovBoundaryValue (hardySliceMean f) θ ^ (1 : ℝ)) =
        privalovBoundaryValue (hardySliceMean f) := funext fun _ ↦ Real.rpow_one _
    rwa [h1] at h
  exact ⟨continuousOn_hardySliceMean f, hpriv, heq_bdy⟩

/-- **Lemma 2.5 (Bidisc Statement, `main.tex:666-670`)**: for `f ∈ H^p(𝐔²)`,
`hardySliceMeanTwo f` is continuous on `ball (0 : ℂ) 1`, logarithmically subharmonic, belongs to
`h^1_{PL}`, and its boundary integral on `𝐓` equals `‖f‖ ^ p`. -/
theorem lemma_2_5_hardySliceMeanTwo {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 2) :
    ContinuousOn (hardySliceMeanTwo f) (ball (0 : ℂ) 1) ∧
      IsLogSubharmonicOn (hardySliceMeanTwo f) (ball (0 : ℂ) 1) ∧
      IsPrivalov 1 (hardySliceMeanTwo f) ∧
      ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (hardySliceMeanTwo f) θ ∂unitCircleMeasure =
        ‖f‖ ^ p := by
  have heq : hardySliceMeanTwo f = hardySliceMean f := by
    ext z; rw [hardySliceMeanTwo_def, hardySliceMean_def]
    by_cases hz : ‖z‖ < 1
    · simp only [hz, ↓reduceDIte]
      exact (integral_polydiscTorusMeasure_one
        (fun η ↦ ‖radialBoundaryValue (hardySliceLeft f (mem_ball_zero_iff.mpr hz)) η‖ ^ p)).symm
    · simp only [hz, ↓reduceDIte]
  obtain ⟨hc, hp1, hb⟩ := isPrivalov_one_hardySliceMean f
  rw [heq]; exact ⟨hc, hp1.1, hp1, hb⟩

end Lemma21And25

end Papers.arxiv_1105_4374
end
