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

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Extended-Real Subharmonic Functions, Harmonic Dominance, and Bridges

Extended-real subharmonic functions (`IsSubharmonicERealOn`) on finite-dimensional
real inner product spaces, cone/lattice closure, Proposition 2.3, exponential
composition, compact boundary maximum principle, harmonic dominance characterization, and bridges
to `TauCeti.SubharmonicOn` and `Complex.IsPlurisubharmonicOn`.

## Main declarations

* `IsSubharmonicERealOn`, `isSubharmonicERealOn_def`,
  `isSubharmonicERealOn_iff`, `isSubharmonicERealOn_coe_iff`,
  `IsSubharmonicERealOn.add`, `IsSubharmonicERealOn.const_mul`,
  `IsSubharmonicERealOn.sup`, `IsSubharmonicERealOn.max`,
  `isSubharmonicERealOn_iInf_of_antitone`,
  `isSubharmonicERealOn_iSup`, `isSubharmonicERealOn_iSup_real`,
  `isSubharmonicERealOn_sSup_real`, `IsSubharmonicERealOn.exp_mul`.
* `IsSubharmonicERealOn.exists_mem_frontier_forall_le`,
  `IsSubharmonicERealOn.sub_harmonicOnNhd`,
  `isSubharmonicERealOn_iff_harmonic_dominance`,
  `isSubharmonicERealOn_coe_iff_tauceti`,
  `isSubharmonicERealOn_iff_isPlurisubharmonicOn`,
  `IsSubharmonicERealOn.le_circleAverage_of_pos`.
* Reusable measure/deficit helpers exported for downstream submodules:
  `exists_real_upper_bound_of_usc`,
  `forall_ball_deficit_le_of_exists_bound`,
  `measurable_upperSemicontinuousOn_set`,
  `ball_deficit_coe_eq_ofReal`.

## Source correspondence

* `main.tex` lines 647–652 (Proposition 2.3).

## Formalization notes

None for the results in this module.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1105_4374
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section IsSubharmonicERealOn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-real subharmonicity on `Ω : Set E`. -/
def IsSubharmonicERealOn (u : E → EReal) (Ω : Set E) : Prop :=
  (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → ∀ M : ℝ, (∀ y ∈ ball x r, u y ≤ (M : EReal)) →
      (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - u y).toENNReal) ≤
        ((M : EReal) - u x).toENNReal

theorem isSubharmonicERealOn_def (u : E → EReal) (Ω : Set E) : IsSubharmonicERealOn u Ω ↔
    (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → ∀ M : ℝ, (∀ y ∈ ball x r, u y ≤ (M : EReal)) →
        (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - u y).toENNReal) ≤
          ((M : EReal) - u x).toENNReal := Iff.rfl

@[simp, grind =] theorem isSubharmonicERealOn_iff (u : E → EReal) (Ω : Set E) :
    IsSubharmonicERealOn u Ω ↔ (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → ∀ M : ℝ, (∀ y ∈ ball x r, u y ≤ (M : EReal)) →
        (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - u y).toENNReal) ≤
          ((M : EReal) - u x).toENNReal := Iff.rfl

theorem IsSubharmonicERealOn.lt_top {u : E → EReal} {Ω : Set E} (hu : IsSubharmonicERealOn u Ω)
    {x : E} (hx : x ∈ Ω) : u x < ⊤ := hu.1 x hx
theorem IsSubharmonicERealOn.ne_top {u : E → EReal} {Ω : Set E} (hu : IsSubharmonicERealOn u Ω)
    {x : E} (hx : x ∈ Ω) : u x ≠ ⊤ := (hu.lt_top hx).ne
theorem IsSubharmonicERealOn.upperSemicontinuousOn {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicERealOn u Ω) : UpperSemicontinuousOn u Ω := hu.2.1
theorem IsSubharmonicERealOn.deficit_lintegral_le {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicERealOn u Ω) {x : E} (hx : x ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hball : closedBall x r ⊆ Ω) {M : ℝ} (hM : ∀ y ∈ ball x r, u y ≤ (M : EReal)) :
    (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - u y).toENNReal) ≤
      ((M : EReal) - u x).toENNReal := hu.2.2 x hx r hr hball M hM
theorem IsSubharmonicERealOn.mono {u : E → EReal} {Ω Ω' : Set E}
    (hu : IsSubharmonicERealOn u Ω) (hsub : Ω' ⊆ Ω) : IsSubharmonicERealOn u Ω' :=
  ⟨fun _ hx ↦ hu.lt_top (hsub hx), hu.upperSemicontinuousOn.mono hsub,
    fun _ hx _ hr hball _ hM ↦ hu.deficit_lintegral_le (hsub hx) hr (hball.trans hsub) hM⟩

private lemma uscOn_congr {X : Type*} [TopologicalSpace X] {u₁ u₂ : X → EReal} {Ω : Set X}
    (hu : UpperSemicontinuousOn u₁ Ω) (h : EqOn u₁ u₂ Ω) : UpperSemicontinuousOn u₂ Ω :=
  fun x hx b hb ↦ by
    filter_upwards [hu x hx b (by simpa only [h hx] using hb), self_mem_nhdsWithin] with y hy hyΩ
    simpa only [← h hyΩ] using hy

theorem IsSubharmonicERealOn.congr {u₁ u₂ : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicERealOn u₁ Ω) (h : EqOn u₁ u₂ Ω) : IsSubharmonicERealOn u₂ Ω := by
  refine ⟨fun _ hx ↦ h hx ▸ hu.lt_top hx, uscOn_congr hu.upperSemicontinuousOn h,
    fun x hx r hr hball M hM ↦ ?_⟩
  rw [setLIntegral_congr_fun measurableSet_ball (fun y hy ↦
    congrArg (fun a ↦ ((M : EReal) - a).toENNReal)
      (h (hball (ball_subset_closedBall hy))).symm), ← h hx]
  exact hu.deficit_lintegral_le hx hr hball
    fun y hy ↦ (h (hball (ball_subset_closedBall hy))).symm ▸ hM y hy

theorem isSubharmonicERealOn_empty (u : E → EReal) : IsSubharmonicERealOn u ∅ :=
  ⟨fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

private lemma volume_ball_pos_and_ne_top (x : E) {r : ℝ} (hr : 0 < r) :
    0 < volume (ball x r) ∧ volume (ball x r) ≠ ⊤ :=
  ⟨measure_ball_pos volume x hr, measure_ball_lt_top.ne⟩

/-- An upper semicontinuous `EReal`-valued function `< ⊤` on a compact set is bounded above. -/
theorem exists_real_upper_bound_of_usc {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {u : X → EReal} (hu_top : ∀ x ∈ K, u x < ⊤)
    (hu_usc : UpperSemicontinuousOn u K) : ∃ M : ℝ, ∀ x ∈ K, u x ≤ (M : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hne; · exact ⟨0, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
  rcases eq_or_ne (u x₀) ⊥ with hbot | hbot
  · exact ⟨0, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans (hbot ▸ bot_le)⟩
  · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot⟩ with r hr
    exact ⟨r, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans_eq hr.symm⟩

private lemma ereal_sub_coe_nonneg {M : ℝ} {a : EReal} (ha : a ≤ (M : EReal)) :
    0 ≤ (M : EReal) - a :=
  (EReal.sub_nonneg (.inl (EReal.coe_ne_top M)) (.inl (EReal.coe_ne_bot M))).2 ha

private lemma ereal_sub_toENNReal_add_coe {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) {a : EReal}
    (ha : a ≤ (M₁ : EReal)) :
    ((M₂ : EReal) - a).toENNReal = ((M₁ : EReal) - a).toENNReal + ENNReal.ofReal (M₂ - M₁) := by
  have heq : (M₂ : EReal) - a = ((M₁ : EReal) - a) + ((M₂ - M₁ : ℝ) : EReal) := by
    induction a <;> [rw [EReal.sub_bot (EReal.coe_ne_bot _), EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; (norm_cast; ring); simp at ha]
  rw [heq, EReal.toENNReal_add (ereal_sub_coe_nonneg ha) (EReal.coe_nonneg.2 (sub_nonneg.2 hM)),
    EReal.real_coe_toENNReal]

/-- Shifting the upper bound `M` in the ball deficit inequality preserves the inequality. -/
theorem forall_ball_deficit_le_of_exists_bound {x : E} {r : ℝ} (hr : 0 < r)
    {u : E → EReal} {M₀ : ℝ} (hu_ball : ∀ y ∈ ball x r, u y ≤ (M₀ : EReal))
    (hineq : (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M₀ : EReal) - u y).toENNReal) ≤
      ((M₀ : EReal) - u x).toENNReal) : ∀ M : ℝ, (∀ y ∈ ball x r, u y ≤ (M : EReal)) →
    (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - u y).toENNReal) ≤
      ((M : EReal) - u x).toENNReal := fun M hM ↦ by
  obtain ⟨hpos, hne_top⟩ := volume_ball_pos_and_ne_top x hr
  have hsh : ∀ A B : ℝ, A ≤ B → (∀ y ∈ ball x r, u y ≤ (A : EReal)) →
      (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((B : EReal) - u y).toENNReal) =
        (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((A : EReal) - u y).toENNReal) +
          ENNReal.ofReal (B - A) ∧
      ((B : EReal) - u x).toENNReal = ((A : EReal) - u x).toENNReal + ENNReal.ofReal (B - A) :=
    fun A B hAB hA ↦ ⟨by rw [setLIntegral_congr_fun measurableSet_ball (fun y hy ↦
        ereal_sub_toENNReal_add_coe hAB (hA y hy)), lintegral_add_right _ measurable_const,
      setLIntegral_const, mul_add, mul_comm (ENNReal.ofReal (B - A)), ← mul_assoc,
      ENNReal.inv_mul_cancel hpos.ne' hne_top, one_mul],
      ereal_sub_toENNReal_add_coe hAB (hA x (mem_ball_self hr))⟩
  rcases le_total M₀ M with hle | hle
  · obtain ⟨hl, hr'⟩ := hsh M₀ M hle hu_ball; rw [hl, hr']; exact add_le_add hineq le_rfl
  · obtain ⟨hl, hr'⟩ := hsh M M₀ hle hM
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (hl ▸ hr' ▸ hineq)

theorem isSubharmonicERealOn_const {c : EReal} (hc : c < ⊤) (Ω : Set E) :
    IsSubharmonicERealOn (fun _ ↦ c) Ω := by
  refine ⟨fun _ _ ↦ hc, continuousOn_const.upperSemicontinuousOn, fun x _ r hr _ M _ ↦ ?_⟩
  obtain ⟨hpos, hne_top⟩ := volume_ball_pos_and_ne_top x hr
  rw [setLIntegral_const, mul_comm, mul_assoc, ENNReal.mul_inv_cancel hpos.ne' hne_top, mul_one]
theorem isSubharmonicERealOn_bot (Ω : Set E) : IsSubharmonicERealOn (fun _ ↦ (⊥ : EReal)) Ω :=
  isSubharmonicERealOn_const bot_lt_top Ω
theorem isSubharmonicERealOn_coe_const (c : ℝ) (Ω : Set E) :
    IsSubharmonicERealOn (fun _ ↦ (c : EReal)) Ω :=
  isSubharmonicERealOn_const (EReal.coe_lt_top c) Ω

/-- Extending an upper semicontinuous `EReal` function on a measurable set `S` by `⊥` outside `S`
is measurable. -/
theorem measurable_upperSemicontinuousOn_set {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {u : α → EReal} {S : Set α}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (hu : UpperSemicontinuousOn u S) :
    Measurable (fun x ↦ if x ∈ S then u x else ⊥) := by
  refine measurable_of_Iio fun b ↦ ?_; by_cases hb : b = ⊥; · subst hb; simp
  obtain ⟨U, hU, hU_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hu b
  rw [show (fun x ↦ if x ∈ S then u x else (⊥ : EReal)) ⁻¹' Iio b = Sᶜ ∪ (S ∩ U) from by
    rw [← hU_eq]; ext x; by_cases hx : x ∈ S <;> simp [hx, bot_lt_iff_ne_bot.2 hb]]
  exact hS.compl.union (hS.inter hU.measurableSet)

private lemma aemeasurable_deficit_on_ball {u : E → EReal} {Ω : Set E}
    (hu : UpperSemicontinuousOn u Ω) {x : E} {r : ℝ} (hball : ball x r ⊆ Ω) (M : ℝ) :
    AEMeasurable (fun y ↦ ((M : EReal) - u y).toENNReal) (volume.restrict (ball x r)) := by
  classical
  exact (((measurable_const (a := (M : EReal))).sub (measurable_upperSemicontinuousOn_set
    measurableSet_ball (hu.mono hball))).ereal_toENNReal).aemeasurable.congr
    (ae_restrict_of_forall_mem measurableSet_ball
      fun y hy ↦ by simp only [Pi.sub_apply, hy, ↓reduceIte])

/-- Normalized ball deficit `ENNReal` integral for an integrable real function bounded above. -/
theorem ball_deficit_coe_eq_ofReal {φ : E → ℝ} {x : E} {r M : ℝ} (hr : 0 < r)
    (hφ : IntegrableOn φ (ball x r)) (hM : ∀ y ∈ ball x r, φ y ≤ M) :
    (volume (ball x r))⁻¹ * (∫⁻ y in ball x r, ((M : EReal) - (φ y : EReal)).toENNReal) =
      ENNReal.ofReal (M - ⨍ y in ball x r, φ y) := by
  obtain ⟨hpos, hne_top⟩ := volume_ball_pos_and_ne_top x hr
  have hV : 0 < volume.real (ball x r) := ENNReal.toReal_pos hpos.ne' hne_top
  rw [setLIntegral_congr_fun measurableSet_ball (fun y _ ↦ show
      ((M : EReal) - (φ y : EReal)).toENNReal = ENNReal.ofReal (((fun _ : E ↦ M) - φ) y) from by
        change ((M : EReal) - (φ y : EReal)).toENNReal = ENNReal.ofReal (M - φ y)
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal]),
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_const hne_top).sub hφ)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ sub_nonneg.2 (hM y hy)),
    ← ENNReal.ofReal_toReal hne_top, ← measureReal_def, ← ENNReal.ofReal_inv_of_pos hV,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hV.le)]
  congr 1; change (volume.real (ball x r))⁻¹ * ∫ y in ball x r, (M - φ y) = _
  rw [integral_sub (integrableOn_const hne_top) hφ, setIntegral_const, smul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul, setAverage_eq, smul_eq_mul]

/-- **Continuous real-valued ball-average characterization.** -/
theorem isSubharmonicERealOn_coe_iff {φ : E → ℝ} {Ω : Set E} (hφ : ContinuousOn φ Ω) :
    IsSubharmonicERealOn (fun x ↦ (φ x : EReal)) Ω ↔
      ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → φ x ≤ ⨍ y in ball x r, φ y := by
  refine ⟨fun h x hx r hr hball ↦ ?_, fun havg ↦ ⟨fun _ _ ↦ EReal.coe_lt_top _,
    (continuous_coe_real_ereal.comp_continuousOn hφ).upperSemicontinuousOn,
    fun x hx r hr hball M hM ↦ ?_⟩⟩
  · obtain ⟨y₀, _, hy₀⟩ := (hφ.mono hball).upperSemicontinuousOn.exists_isMaxOn
      ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r)
    have hM : ∀ y ∈ ball x r, φ y ≤ φ y₀ :=
      fun y hy ↦ isMaxOn_iff.1 hy₀ y (ball_subset_closedBall hy)
    have hdef := h.deficit_lintegral_le hx hr hball fun y hy ↦ EReal.coe_le_coe_iff.2 (hM y hy)
    rw [ball_deficit_coe_eq_ofReal hr (((hφ.mono hball).integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall) hM, ← EReal.coe_sub,
      EReal.real_coe_toENNReal,
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hM x (mem_ball_self hr)))] at hdef; linarith
  · rw [ball_deficit_coe_eq_ofReal hr (((hφ.mono hball).integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
        fun y hy ↦ EReal.coe_le_coe_iff.1 (hM y hy), ← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (havg x hx r hr hball) M)

theorem IsSubharmonicERealOn.le_setAverage_ball {φ : E → ℝ} {Ω : Set E}
    (hφ : ContinuousOn φ Ω) (hsub : IsSubharmonicERealOn (fun x ↦ (φ x : EReal)) Ω)
    {x : E} (hx : x ∈ Ω) {r : ℝ} (hr : 0 < r) (hball : closedBall x r ⊆ Ω) :
    φ x ≤ ⨍ y in ball x r, φ y := (isSubharmonicERealOn_coe_iff hφ).1 hsub x hx r hr hball

theorem IsSubharmonicERealOn.add {u₁ u₂ : E → EReal} {Ω : Set E}
    (hu₁ : IsSubharmonicERealOn u₁ Ω) (hu₂ : IsSubharmonicERealOn u₂ Ω) :
    IsSubharmonicERealOn (fun x ↦ u₁ x + u₂ x) Ω := by
  refine ⟨fun _ hx ↦ (EReal.add_ne_top (hu₁.ne_top hx) (hu₂.ne_top hx)).lt_top,
    hu₁.upperSemicontinuousOn.add' hu₂.upperSemicontinuousOn (fun _ hx ↦
      EReal.continuousAt_add (.inl (hu₁.ne_top hx)) (.inr (hu₂.ne_top hx))),
    fun x hx r hr hball ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall x r)
    (fun z hz ↦ hu₁.lt_top (hball hz)) (hu₁.upperSemicontinuousOn.mono hball)
  obtain ⟨M₂, hM₂⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall x r)
    (fun z hz ↦ hu₂.lt_top (hball hz)) (hu₂.upperSemicontinuousOn.mono hball)
  have hb1 : ∀ y ∈ ball x r, u₁ y ≤ (M₁ : EReal) := fun y hy ↦ hM₁ y (ball_subset_closedBall hy)
  have hb2 : ∀ y ∈ ball x r, u₂ y ≤ (M₂ : EReal) := fun y hy ↦ hM₂ y (ball_subset_closedBall hy)
  refine forall_ball_deficit_le_of_exists_bound hr (fun y hy ↦
    (add_le_add (hb1 y hy) (hb2 y hy)).trans_eq (EReal.coe_add M₁ M₂).symm) ?_
  have hpt : ∀ y ∈ ball x r, (((M₁ + M₂ : ℝ) : EReal) - (u₁ y + u₂ y)).toENNReal =
      ((M₁ : EReal) - u₁ y).toENNReal + ((M₂ : EReal) - u₂ y).toENNReal := fun y hy ↦ by
    rw [← EReal.toENNReal_add (ereal_sub_coe_nonneg (hb1 y hy)) (ereal_sub_coe_nonneg (hb2 y hy))]
    congr 1; cases h1 : u₁ y with
    | bot => rw [EReal.bot_add, EReal.sub_bot (EReal.coe_ne_bot _),
        EReal.sub_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot
          (lt_of_lt_of_le (EReal.bot_lt_coe 0) (ereal_sub_coe_nonneg (hb2 y hy))).ne']
    | coe _ =>
      cases h2 : u₂ y with
      | bot => rw [EReal.add_bot, EReal.sub_bot (EReal.coe_ne_bot _),
          EReal.sub_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot
            (by rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _)]
      | coe _ => norm_cast; ring
      | top => exact False.elim (by have := hb2 y hy; simp [h2] at this)
    | top => exact False.elim (by have := hb1 y hy; simp [h1] at this)
  rw [setLIntegral_congr_fun measurableSet_ball hpt, lintegral_add_left'
      (aemeasurable_deficit_on_ball hu₁.upperSemicontinuousOn
        (ball_subset_closedBall.trans hball) M₁), mul_add, hpt x (mem_ball_self hr)]
  exact add_le_add (hu₁.deficit_lintegral_le hx hr hball hb1)
    (hu₂.deficit_lintegral_le hx hr hball hb2)

private lemma toENNReal_coe_sub_mul_of_pos {M c : ℝ} (hc : 0 < c) {a : EReal}
    (ha_top : a < ⊤) (ha : (c : EReal) * a ≤ (M : EReal)) :
    ((M : EReal) - (c : EReal) * a).toENNReal =
      ENNReal.ofReal c * (((M / c : ℝ) : EReal) - a).toENNReal := by
  rcases eq_or_ne a ⊥ with rfl | ha_bot
  · rw [EReal.coe_mul_bot_of_pos hc, EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.sub_bot (EReal.coe_ne_bot _)]; simp [(ENNReal.ofReal_pos.2 hc).ne']
  · lift a to ℝ using ⟨ha_top.ne, ha_bot⟩ with ra
    rw [← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul hc.le]; congr 1; field_simp [hc.ne']

theorem IsSubharmonicERealOn.const_mul {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicERealOn u Ω) {c : ℝ} (hc : 0 ≤ c) :
    IsSubharmonicERealOn (fun x ↦ (c : EReal) * u x) Ω := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact (isSubharmonicERealOn_coe_const 0 Ω).congr fun _ _ ↦ by simp
  · refine ⟨fun x hx ↦ ((EReal.mul_ne_top (c : EReal) (u x)).2 ⟨.inl (EReal.coe_ne_bot c),
        .inl (EReal.coe_nonneg.2 hc), .inl (EReal.coe_ne_top c), .inr (hu.ne_top hx)⟩).lt_top,
      (continuous_iff_continuousAt.2 fun _ ↦ EReal.Tendsto.const_mul tendsto_id
        (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).comp_upperSemicontinuousOn
        hu.upperSemicontinuousOn (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hc)),
      fun x hx r hr hball M hM ↦ ?_⟩
    rw [setLIntegral_congr_fun measurableSet_ball (fun y hy ↦ toENNReal_coe_sub_mul_of_pos hc_pos
          (hu.lt_top (hball (ball_subset_closedBall hy))) (hM y hy)),
      lintegral_const_mul'' _ (aemeasurable_deficit_on_ball hu.upperSemicontinuousOn
        (ball_subset_closedBall.trans hball) (M / c)), ← mul_assoc, mul_comm _ (ENNReal.ofReal c),
      mul_assoc, toENNReal_coe_sub_mul_of_pos hc_pos (hu.lt_top hx) (hM x (mem_ball_self hr))]
    exact mul_le_mul_of_nonneg_left (hu.deficit_lintegral_le hx hr hball fun y hy ↦
      (EReal.coe_mul_le_coe_mul_iff hc_pos _ _).1
        ((hM y hy).trans_eq (by rw [← EReal.coe_mul, mul_div_cancel₀ M hc_pos.ne']))) zero_le

theorem IsSubharmonicERealOn.sup {u₁ u₂ : E → EReal} {Ω : Set E}
    (hu₁ : IsSubharmonicERealOn u₁ Ω) (hu₂ : IsSubharmonicERealOn u₂ Ω) :
    IsSubharmonicERealOn (u₁ ⊔ u₂) Ω := by
  refine ⟨fun _ hx ↦ sup_lt_iff.2 ⟨hu₁.lt_top hx, hu₂.lt_top hx⟩,
    hu₁.upperSemicontinuousOn.sup hu₂.upperSemicontinuousOn, fun x hx r hr hball M hM ↦ ?_⟩
  rcases le_total (u₂ x) (u₁ x) with hle | hle
  · rw [Pi.sup_apply, sup_eq_left.2 hle]
    exact (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun _ _ ↦
      EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl le_sup_left)) zero_le).trans
        (hu₁.deficit_lintegral_le hx hr hball fun y hy ↦ le_sup_left.trans (hM y hy))
  · rw [Pi.sup_apply, sup_eq_right.2 hle]
    exact (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun _ _ ↦
      EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl le_sup_right)) zero_le).trans
        (hu₂.deficit_lintegral_le hx hr hball fun y hy ↦ le_sup_right.trans (hM y hy))

theorem IsSubharmonicERealOn.max {u₁ u₂ : E → EReal} {Ω : Set E}
    (hu₁ : IsSubharmonicERealOn u₁ Ω) (hu₂ : IsSubharmonicERealOn u₂ Ω) :
    IsSubharmonicERealOn (fun x ↦ max (u₁ x) (u₂ x)) Ω := hu₁.sup hu₂

theorem isSubharmonicERealOn_iInf_of_antitone {u : ℕ → E → EReal} {Ω : Set E}
    (hu : ∀ k, IsSubharmonicERealOn (u k) Ω) (hanti : ∀ k, ∀ x ∈ Ω, u (k + 1) x ≤ u k x) :
    IsSubharmonicERealOn (fun x ↦ ⨅ k, u k x) Ω := by
  have ha : ∀ x ∈ Ω, Antitone fun k ↦ u k x :=
    fun x hx ↦ antitone_nat_of_succ_le fun k ↦ hanti k x hx
  refine ⟨fun _ hx ↦ (iInf_le _ 0).trans_lt ((hu 0).lt_top hx),
    upperSemicontinuousOn_iInf fun k ↦ (hu k).upperSemicontinuousOn, fun x hx r hr hball M hM ↦ ?_⟩
  obtain ⟨B₀, hB₀⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall x r)
    (fun z hz ↦ (hu 0).lt_top (hball hz)) ((hu 0).upperSemicontinuousOn.mono hball)
  let M' : ℝ := max M B₀
  have hMk : ∀ k, ∀ y ∈ ball x r, u k y ≤ (M' : EReal) := fun k y hy ↦
    (ha y (hball (ball_subset_closedBall hy)) (Nat.zero_le k)).trans
      ((hB₀ y (ball_subset_closedBall hy)).trans (EReal.coe_le_coe_iff.2 (le_max_right M B₀)))
  refine forall_ball_deficit_le_of_exists_bound hr
    (fun y hy ↦ (iInf_le _ 0).trans (hMk 0 y hy)) ?_ M hM
  simp_rw [fun y ↦ show ((M' : EReal) - ⨅ k, u k y).toENNReal =
    ⨆ k, ((M' : EReal) - u k y).toENNReal from by rw [EReal.coe_sub_iInf, EReal.toENNReal_iSup]]
  rw [lintegral_iSup' (fun k ↦ aemeasurable_deficit_on_ball (hu k).upperSemicontinuousOn
        (ball_subset_closedBall.trans hball) M')
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy _ _ hij ↦
        EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl
          (ha y (hball (ball_subset_closedBall hy)) hij))), ENNReal.mul_iSup]
  exact iSup_le fun k ↦ ((hu k).deficit_lintegral_le hx hr hball (hMk k)).trans
    (le_iSup (fun j ↦ ((M' : EReal) - u j x).toENNReal) k)

/-- **Proposition 2.3 (`EReal`, `ℝ`, and `sSup` versions).** -/
theorem isSubharmonicERealOn_iSup {ι : Sort*} {u : ι → E → EReal} {Ω : Set E}
    (hu : ∀ i, IsSubharmonicERealOn (u i) Ω) (htop : ∀ x ∈ Ω, (⨆ i, u i x) < ⊤)
    (husc : UpperSemicontinuousOn (fun x ↦ ⨆ i, u i x) Ω) :
    IsSubharmonicERealOn (fun x ↦ ⨆ i, u i x) Ω :=
  ⟨htop, husc, fun x hx r hr hball M hM ↦ (le_iInf fun i ↦
    (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun _ _ ↦
      EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (le_iSup (fun j ↦ u j _) i)))
      zero_le).trans ((hu i).deficit_lintegral_le hx hr hball fun y hy ↦
        (le_iSup (fun j ↦ u j y) i).trans (hM y hy))).trans_eq
    (by rw [← EReal.toENNReal_iInf, EReal.coe_sub_iSup])⟩

private lemma ereal_coe_iSup_of_bddAbove {ι : Sort*} [Nonempty ι] {f : ι → ℝ}
    (hf : BddAbove (Set.range f)) : (⨆ i, (f i : EReal)) = ((⨆ i, f i : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun i ↦ EReal.coe_le_coe_iff.2 (le_ciSup hf i)) ?_
  by_contra! hlt; obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨i, hi⟩ := (lt_ciSup_iff hf).1 (EReal.coe_lt_coe_iff.1 hr2)
  exact ((EReal.coe_lt_coe_iff.2 hi).trans_le (le_iSup (fun j ↦ (f j : EReal)) i)).not_gt hr1

theorem isSubharmonicERealOn_iSup_real {ι : Sort*} {u : ι → E → ℝ} {Ω : Set E}
    (hu : ∀ i, IsSubharmonicERealOn (fun x ↦ (u i x : EReal)) Ω)
    (hbdd : ∀ x ∈ Ω, BddAbove (Set.range fun i ↦ u i x))
    (husc : UpperSemicontinuousOn (fun x ↦ ⨆ i, u i x) Ω) :
    IsSubharmonicERealOn (fun x ↦ ((⨆ i, u i x : ℝ) : EReal)) Ω := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (isSubharmonicERealOn_coe_const 0 Ω).congr fun _ _ ↦ by simp
  · have heq : EqOn (fun x ↦ ⨆ i, (u i x : EReal)) (fun x ↦ ((⨆ i, u i x : ℝ) : EReal)) Ω :=
      fun x hx ↦ ereal_coe_iSup_of_bddAbove (hbdd x hx)
    refine (isSubharmonicERealOn_iSup hu (fun x hx ↦ ?_)
      (uscOn_congr (continuous_coe_real_ereal.comp_upperSemicontinuousOn husc
        fun _ _ h ↦ EReal.coe_le_coe_iff.2 h) fun x hx ↦ (heq hx).symm)).congr heq
    have hx' := heq hx; dsimp only at hx'; rw [hx']; exact EReal.coe_lt_top _

theorem isSubharmonicERealOn_sSup_real {F : Set (E → ℝ)} {Ω : Set E}
    (hF : ∀ u ∈ F, IsSubharmonicERealOn (fun x ↦ (u x : EReal)) Ω)
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun u : E → ℝ ↦ u x) '' F))
    (husc : UpperSemicontinuousOn (fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' F)) Ω) :
    IsSubharmonicERealOn (fun x ↦ ((sSup ((fun u : E → ℝ ↦ u x) '' F) : ℝ) : EReal)) Ω := by
  have heq : ∀ x, sSup ((fun u : E → ℝ ↦ u x) '' F) = ⨆ u : ↥F, u.1 x :=
    fun x ↦ by rw [Set.image_eq_range, sSup_range]
  simp_rw [heq] at husc
  exact (isSubharmonicERealOn_iSup_real (fun u : ↥F ↦ hF u.1 u.2)
    (fun x hx ↦ by simpa [Set.image_eq_range] using hbdd x hx) husc).congr
    fun x _ ↦ by dsimp only; rw [heq x]

private lemma ereal_exp_mul_tangent {c t : ℝ} (hc : 0 < c) {v : EReal} (hv : v < ⊤) :
    ((Real.exp (c * t) * (1 - c * t) : ℝ) : EReal) +
        ((c * Real.exp (c * t) : ℝ) : EReal) * v ≤
      ((EReal.exp ((c : EReal) * v)).toReal : EReal) := by
  induction v with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (mul_pos hc (Real.exp_pos (c * t))), EReal.add_bot]; exact bot_le
  | coe s =>
    rw [← EReal.coe_mul c s, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    calc Real.exp (c * t) * (1 - c * t) + c * Real.exp (c * t) * s
        = Real.exp (c * t) * (1 + c * (s - t)) := by ring
      _ ≤ Real.exp (c * t) * Real.exp (c * (s - t)) := mul_le_mul_of_nonneg_left
          ((add_comm 1 _).le.trans (Real.add_one_le_exp _)) (Real.exp_pos _).le
      _ = Real.exp (c * s) := by rw [← Real.exp_add]; congr 1; ring
  | top => simp at hv

/-- Exponential composition `x ↦ exp(c * u x)` (`c ≥ 0`) of a subharmonic function. -/
theorem IsSubharmonicERealOn.exp_mul {u : E → EReal} {Ω : Set E}
    (hu : IsSubharmonicERealOn u Ω) {c : ℝ} (hc : 0 ≤ c) :
    IsSubharmonicERealOn (fun x ↦ ((EReal.exp ((c : EReal) * u x)).toReal : EReal)) Ω := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact (isSubharmonicERealOn_coe_const 1 Ω).congr fun _ _ ↦ by simp
  · let F : Option ℝ → E → EReal := fun o x ↦ match o with
      | none => (0 : EReal)
      | some t => ((Real.exp (c * t) * (1 - c * t) : ℝ) : EReal) +
          ((c * Real.exp (c * t) : ℝ) : EReal) * u x
    have hF_sub : ∀ o : Option ℝ, IsSubharmonicERealOn (F o) Ω := fun o ↦ match o with
      | none => isSubharmonicERealOn_coe_const 0 Ω
      | some t => (isSubharmonicERealOn_coe_const _ Ω).add
          (hu.const_mul (mul_nonneg hc (Real.exp_pos _).le))
    have hsup : EqOn (fun x ↦ ⨆ o : Option ℝ, F o x)
        (fun x ↦ ((EReal.exp ((c : EReal) * u x)).toReal : EReal)) Ω := fun x hx ↦ by
      refine le_antisymm (iSup_le fun o ↦ match o with
        | none => EReal.coe_nonneg.2 ENNReal.toReal_nonneg
        | some t => ereal_exp_mul_tangent hc_pos (hu.lt_top hx)) ?_
      rcases eq_or_ne (u x) ⊥ with hbot | hbot
      · simpa [hbot, EReal.coe_mul_bot_of_pos hc_pos] using le_iSup (fun o ↦ F o x) none
      · set s := (u x).toReal
        have hs : u x = (s : EReal) := (EReal.coe_toReal (hu.ne_top hx) hbot).symm
        have heq : F (some s) x = ((EReal.exp ((c : EReal) * u x)).toReal : EReal) := by
          change ((Real.exp (c * s) * (1 - c * s) : ℝ) : EReal) +
              ((c * Real.exp (c * s) : ℝ) : EReal) * u x = _
          rw [hs, ← EReal.coe_mul c s, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
            ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
        dsimp only; rw [← heq]; exact le_iSup (fun o ↦ F o x) (some s)
    have husc : UpperSemicontinuousOn
        (fun x ↦ ((EReal.exp ((c : EReal) * u x)).toReal : EReal)) Ω := fun x hx b hb ↦ by
      cases b with
      | bot => exfalso; exact ((EReal.bot_lt_coe _).trans_le
          (EReal.coe_nonneg.2 ENNReal.toReal_nonneg)).not_gt hb
      | top => filter_upwards [self_mem_nhdsWithin] with _ _; exact EReal.coe_lt_top _
      | coe rb =>
        have hrb_pos : 0 < rb :=
          EReal.coe_pos.1 ((EReal.coe_nonneg.2 ENNReal.toReal_nonneg).trans_lt hb)
        have hux_lt : u x < ((Real.log rb / c : ℝ) : EReal) := by
          rcases eq_or_ne (u x) ⊥ with hbot | hbot; · rw [hbot]; exact EReal.bot_lt_coe _
          · set rx := (u x).toReal
            have hrx : u x = (rx : EReal) := (EReal.coe_toReal (hu.ne_top hx) hbot).symm
            dsimp only at hb; rw [hrx, ← EReal.coe_mul c rx, EReal.exp_coe,
              ENNReal.toReal_ofReal (Real.exp_pos _).le, EReal.coe_lt_coe_iff] at hb
            rw [hrx, EReal.coe_lt_coe_iff, lt_div_iff₀ hc_pos, mul_comm]
            exact (Real.lt_log_iff_exp_lt hrb_pos).2 hb
        filter_upwards [hu.upperSemicontinuousOn x hx _ hux_lt] with y hy
        rcases eq_or_ne (u y) ⊥ with hbot | hbot
        · simpa [hbot, EReal.coe_mul_bot_of_pos hc_pos] using hrb_pos
        · set ry := (u y).toReal
          have hry : u y = (ry : EReal) :=
            (EReal.coe_toReal (hy.trans (EReal.coe_lt_top _)).ne hbot).symm
          rw [hry, ← EReal.coe_mul c ry, EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
            EReal.coe_lt_coe_iff]
          rw [hry, EReal.coe_lt_coe_iff, lt_div_iff₀ hc_pos, mul_comm] at hy
          exact (Real.lt_log_iff_exp_lt hrb_pos).1 hy
    refine (isSubharmonicERealOn_iSup hF_sub (fun x hx ↦ ?_)
      (uscOn_congr husc fun x hx ↦ (hsup hx).symm)).congr hsup
    have hx' := hsup hx; dsimp only at hx'; rw [hx']; exact EReal.coe_lt_top _

/-- **Compact boundary maximum principle.** -/
theorem IsSubharmonicERealOn.exists_mem_frontier_forall_le [Nontrivial E] {u : E → EReal}
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hu_top : ∀ x ∈ K, u x < ⊤)
    (hu_usc : UpperSemicontinuousOn u K) (hu : IsSubharmonicERealOn u (interior K)) :
    ∃ z₀ ∈ frontier K, ∀ x ∈ K, u x ≤ u z₀ := by
  classical
  obtain ⟨x₀, hx₀, hxmax⟩ := hu_usc.exists_isMaxOn hne hK
  have hmax_le : ∀ x ∈ K, u x ≤ u x₀ := isMaxOn_iff.1 hxmax
  rcases eq_or_ne (u x₀) ⊥ with hbot | hbot
  · obtain ⟨z₀, hz₀⟩ : (frontier K).Nonempty := by_contra fun h ↦ NormedSpace.unbounded_univ ℝ E
      ((isClopen_iff.1 (isClopen_iff_frontier_eq_empty.2
        (Set.not_nonempty_iff_eq_empty.1 h))).resolve_left hne.ne_empty ▸ hK.isBounded)
    exact ⟨z₀, hz₀, fun x hx ↦ (hmax_le x hx).trans (hbot ▸ bot_le)⟩
  · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot⟩ with m hm
    let A : Set E := {y ∈ K | u y = (m : EReal)}
    have hA_closed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy ↦ by
      by_cases hyK : y ∈ K
      · rcases mem_nhdsWithin.1 (hu_usc y hyK (m : EReal)
          (lt_of_le_of_ne (hmax_le y hyK) fun heq ↦ hy ⟨hyK, heq⟩)) with ⟨U, hU, hyU, hsub⟩
        exact mem_of_superset (hU.mem_nhds hyU) fun _ hw hA ↦ (hsub ⟨hw, hA.1⟩).ne hA.2
      · exact mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hyK) fun _ hw hA ↦ hw hA.1)
    obtain ⟨z, hzA, hz_dist⟩ := (hK.of_isClosed_subset hA_closed fun _ hy ↦ hy.1).exists_isMaxOn
      ⟨x₀, hx₀, hm.symm⟩ (continuous_id.dist continuous_const).continuousOn
    refine ⟨z, hK.isClosed.frontier_eq.symm ▸ ⟨hzA.1, fun hz_int ↦ ?_⟩,
      fun x hx ↦ (hmax_le x hx).trans hzA.2.ge⟩
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 isOpen_interior z hz_int
    have hcb : closedBall z (ρ / 2) ⊆ interior K :=
      (closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub
    have hM : ∀ y ∈ ball z (ρ / 2), u y ≤ (m : EReal) :=
      fun y hy ↦ hmax_le y (interior_subset (hcb (ball_subset_closedBall hy)))
    have hdef := hu.deficit_lintegral_le hz_int (half_pos hρ) hcb hM
    rw [hzA.2, ← EReal.coe_sub, sub_self, EReal.coe_zero, EReal.toENNReal_zero] at hdef
    have hzero : ∫⁻ y in ball z (ρ / 2), ((m : EReal) - u y).toENNReal = 0 := (mul_eq_zero.1
      (nonpos_iff_eq_zero.1 hdef)).resolve_left
      (ENNReal.inv_ne_zero.2 (volume_ball_pos_and_ne_top z (half_pos hρ)).2)
    have hball_A : ∀ y ∈ ball z (ρ / 2), u y = (m : EReal) := fun y hy ↦ by
      by_contra hne
      obtain ⟨c : ℝ, hcy, hcm⟩ := EReal.exists_between_coe_real (lt_of_le_of_ne (hM y hy) hne)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
      rcases mem_nhdsWithin.1 (hu.upperSemicontinuousOn y (hcb (ball_subset_closedBall hy))
        (c : EReal) hcy) with ⟨U, hU, hyU, hU_sub⟩
      obtain ⟨δ', hδ', hδ'_mem⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter hU) y
        ⟨hcb (ball_subset_closedBall hy), hyU⟩
      have hconst_le : ENNReal.ofReal (m - c) * volume (ball y (min δ δ')) ≤
          ∫⁻ w in ball z (ρ / 2), ((m : EReal) - u w).toENNReal := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_).trans
          (lintegral_mono_set ((ball_subset_ball (min_le_left δ δ')).trans hδ_sub))
        have hw' := hδ'_mem (ball_subset_ball (min_le_right δ δ') hw)
        rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
        exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hU_sub ⟨hw'.2, hw'.1⟩).le)
      rw [hzero] at hconst_le
      exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 (EReal.coe_lt_coe_iff.1 hcm))).ne'
        (measure_ball_pos volume y (lt_min hδ hδ')).ne').not_ge hconst_le
    let v : E := if z = x₀ then Classical.choose (exists_ne (0 : E)) else z - x₀
    have hv_ne : v ≠ 0 := by
      dsimp [v]; split_ifs with h
      exacts [Classical.choose_spec (exists_ne (0 : E)), sub_ne_zero.2 h]
    let w : E := z + (ρ / (4 * ‖v‖)) • v
    have hw_ball : w ∈ ball z (ρ / 2) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity),
        show ρ / (4 * ‖v‖) * ‖v‖ = ρ / 4 from by field_simp [(norm_pos_iff.2 hv_ne).ne']]
      linarith
    have hw_gt : dist z x₀ < dist w x₀ := by
      by_cases hzx : z = x₀
      · rw [hzx, dist_self, dist_eq_norm, show w - x₀ = (ρ / (4 * ‖v‖)) • v by simp [w, hzx],
          norm_pos_iff]; exact smul_ne_zero (by positivity) hv_ne
      · have hv_eq : v = z - x₀ := by dsimp [v]; split_ifs; rfl
        have hnz : 0 < ‖z - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
        rw [dist_eq_norm, dist_eq_norm, show w - x₀ = (1 + ρ / (4 * ‖z - x₀‖)) • (z - x₀) by
            simp [w, hv_eq, add_smul, one_smul]; abel,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        nlinarith [div_pos hρ (mul_pos (by norm_num : (0 : ℝ) < 4) hnz)]
    exact hw_gt.not_ge (isMaxOn_iff.1 hz_dist w
      ⟨interior_subset (hcb (ball_subset_closedBall hw_ball)), hball_A w hw_ball⟩)

private lemma ereal_sub_coe_lt_top {a : EReal} (ha : a < ⊤) (r : ℝ) : a - (r : EReal) < ⊤ := by
  induction a <;> [simp; exact (by rw [← EReal.coe_sub]; exact EReal.coe_lt_top _); simp at ha]

/-- Subtracting a harmonic function preserves `IsSubharmonicERealOn`. -/
theorem IsSubharmonicERealOn.sub_harmonicOnNhd {u : E → EReal} {h : E → ℝ} {Ω : Set E}
    (hu : IsSubharmonicERealOn u Ω) (hh : HarmonicOnNhd h Ω) :
    IsSubharmonicERealOn (fun x ↦ u x - (h x : EReal)) Ω := by
  have hcont : ContinuousOn h Ω := hh.continuousOn
  refine ⟨fun x hx ↦ ereal_sub_coe_lt_top (hu.lt_top hx) (h x),
    hu.upperSemicontinuousOn.add'
      (continuous_coe_real_ereal.comp_continuousOn hcont.neg).upperSemicontinuousOn
      (fun x hx ↦ EReal.continuousAt_add (.inl (hu.ne_top hx)) (.inr (EReal.coe_ne_top _))),
    fun x hx r hr hball ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall x r)
    (fun z hz ↦ hu.lt_top (hball hz)) (hu.upperSemicontinuousOn.mono hball)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hcont.mono hball)
  have hball_u : ∀ y ∈ ball x r, u y ≤ (M₁ : EReal) := fun y hy ↦ hM₁ y (ball_subset_closedBall hy)
  refine forall_ball_deficit_le_of_exists_bound hr (fun y hy ↦ (EReal.sub_le_sub (hball_u y hy)
    (EReal.coe_le_coe_iff.2 (abs_le.1 (hB y (ball_subset_closedBall hy))).1)).trans_eq
    (by rw [← EReal.coe_sub, sub_neg_eq_add])) ?_
  have hpt : ∀ y ∈ ball x r, (((M₁ + B : ℝ) : EReal) - (u y - (h y : EReal))).toENNReal =
      ((M₁ : EReal) - u y).toENNReal + ENNReal.ofReal (B + h y) := fun y hy ↦ by
    have heq : ((M₁ + B : ℝ) : EReal) - (u y - (h y : EReal)) =
        ((M₁ : EReal) - u y) + ((B + h y : ℝ) : EReal) := by
      induction hu_y : u y with
      | bot => simp [EReal.sub_bot (EReal.coe_ne_bot _)]
      | coe _ => norm_cast; ring
      | top => exact False.elim ((hu.ne_top (hball (ball_subset_closedBall hy))) hu_y)
    rw [heq, EReal.toENNReal_add (ereal_sub_coe_nonneg (hball_u y hy))
      (EReal.coe_nonneg.2 (by linarith [(abs_le.1 (hB y (ball_subset_closedBall hy))).1])),
      EReal.real_coe_toENNReal]
  have hint_neg : IntegrableOn (-h) (ball x r) := ((hcont.mono hball).neg.integrableOn_compact
    (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hdef := ball_deficit_coe_eq_ofReal hr hint_neg (M := B) fun y hy ↦ by
    change -h y ≤ B; linarith [(abs_le.1 (hB y (ball_subset_closedBall hy))).1]
  rw [setLIntegral_congr_fun measurableSet_ball (fun y _ ↦ show
      ((B : EReal) - ((-h) y : EReal)).toENNReal = ENNReal.ofReal (B + h y) from by
        change ((B : EReal) - ((-h y : ℝ) : EReal)).toENNReal = _
        rw [← EReal.coe_sub, sub_neg_eq_add, EReal.real_coe_toENNReal])] at hdef
  rw [show (⨍ y in ball x r, (-h) y) = -h x by
    change (⨍ y in ball x r, -h y) = -h x
    rw [setAverage_eq, integral_neg, smul_neg, ← setAverage_eq,
      (hh.mono hball).setAverage_ball_eq hr], sub_neg_eq_add] at hdef
  rw [setLIntegral_congr_fun measurableSet_ball hpt, lintegral_add_left'
      (aemeasurable_deficit_on_ball hu.upperSemicontinuousOn
        (ball_subset_closedBall.trans hball) M₁), mul_add, hdef, hpt x (mem_ball_self hr)]
  exact add_le_add (hu.deficit_lintegral_le hx hr hball hball_u) le_rfl

private def baireInfConv (u : E → EReal) (K : Set E) (M : ℝ) (k : ℕ) (y : E) : ℝ :=
  min M (sSup ((fun z ↦ (max (u z) (-(k : EReal))).toReal - (k : ℝ) * dist y z) '' K))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma clamp_coe_le {a : EReal} {c : ℝ} (ha : a ≤ (c : EReal)) (k : ℕ) (hk : -(k : ℝ) ≤ c) :
    (max a (-(k : EReal))).toReal ≤ c := by
  have hmax : max a (-(k : EReal)) ≤ (c : EReal) := max_le ha (EReal.coe_le_coe_iff.2 hk)
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hmax.trans_lt (EReal.coe_lt_top c)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe (-(k : ℝ))) (by rw [EReal.coe_neg]; exact le_sup_right)).ne']
  exact hmax

omit [MeasurableSpace E] [BorelSpace E] in
private lemma le_clamp_coe {a : EReal} {M : ℝ} (ha : a ≤ (M : EReal)) (k : ℕ) :
    a ≤ ((max a (-(k : EReal))).toReal : EReal) := by
  have htop : max a (-(k : EReal)) ≠ ⊤ :=
    (max_lt (ha.trans_lt (EReal.coe_lt_top M)) (EReal.coe_lt_top _)).ne
  have hbot : max a (-(k : EReal)) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe (-(k : ℝ))) (by rw [EReal.coe_neg]; exact le_sup_right)).ne'
  rw [EReal.coe_toReal htop hbot]; exact le_sup_left

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma baireInfConv_props {u : E → EReal} {K : Set E} (hK_ne : K.Nonempty)
    {M : ℝ} (hu_le : ∀ z ∈ K, u z ≤ (M : EReal)) :
    (∀ k, Continuous (baireInfConv u K M k)) ∧
      (∀ k, ∀ y ∈ K, u y ≤ (baireInfConv u K M k y : EReal) ∧ baireInfConv u K M k y ≤ M) ∧
      (∀ k y, baireInfConv u K M (k + 1) y ≤ baireInfConv u K M k y) ∧
      (∀ y ∈ K, UpperSemicontinuousAt u y → (⨅ k, (baireInfConv u K M k y : EReal)) = u y) := by
  let clamp : ℕ → E → ℝ := fun k z ↦ (max (u z) (-(k : EReal))).toReal
  have hclamp_le : ∀ k, ∀ z ∈ K, clamp k z ≤ max M 0 := fun k z hz ↦ clamp_coe_le
    ((hu_le z hz).trans (EReal.coe_le_coe_iff.2 (le_max_left M 0))) k
    (by linarith [le_max_right M 0, Nat.cast_nonneg (α := ℝ) k])
  have hclamp_anti : ∀ k, ∀ z ∈ K, clamp (k + 1) z ≤ clamp k z := fun k z hz ↦ by
    refine clamp_coe_le (le_clamp_coe (hu_le z hz) k) (k + 1) ?_
    have htop : max (u z) (-(k : EReal)) ≠ ⊤ :=
      (max_lt ((hu_le z hz).trans_lt (EReal.coe_lt_top M)) (EReal.coe_lt_top _)).ne
    have hbot : max (u z) (-(k : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe (-(k : ℝ))) (by rw [EReal.coe_neg]; exact le_sup_right)).ne'
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact (by rw [← EReal.coe_natCast, ← EReal.coe_neg, EReal.coe_le_coe_iff]; push_cast; linarith :
      ((-(k + 1 : ℕ) : ℝ) : EReal) ≤ -((k : ℕ) : EReal)).trans le_sup_right
  have hbdd : ∀ k y, BddAbove ((fun z ↦ clamp k z - (k : ℝ) * dist y z) '' K) := fun k y ↦
    ⟨max M 0, fun _ ⟨z, hz, hy_eq⟩ ↦ hy_eq ▸
      (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) dist_nonneg)).trans (hclamp_le k z hz)⟩
  have hcont : ∀ k, Continuous (baireInfConv u K M k) := fun k ↦ by
    have h_lip : ∀ y₁ y₂ : E, sSup ((fun z ↦ clamp k z - (k : ℝ) * dist y₁ z) '' K) -
        sSup ((fun z ↦ clamp k z - (k : ℝ) * dist y₂ z) '' K) ≤ (k : ℝ) * dist y₁ y₂ :=
      fun y₁ y₂ ↦ sub_le_iff_le_add.2 (csSup_le (hK_ne.image _) fun _ ⟨z, hz, hy_eq⟩ ↦ by
        have htri : (k : ℝ) * dist y₂ z ≤ (k : ℝ) * dist y₁ z + (k : ℝ) * dist y₁ y₂ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left
            (by rw [add_comm, dist_comm y₁ y₂]; exact dist_triangle y₂ y₁ z) (Nat.cast_nonneg k)
        linarith [hy_eq, le_csSup (hbdd k y₂) (mem_image_of_mem _ hz)])
    refine continuous_const.min (LipschitzWith.continuous (K := k) fun y₁ y₂ ↦ ?_)
    rw [edist_dist, Real.dist_eq]; have h2 := h_lip y₂ y₁; rw [dist_comm] at h2
    exact (ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, h_lip y₁ y₂⟩)).trans_eq (by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast, edist_dist]; rfl)
  refine ⟨hcont, fun k y hy ↦ ⟨?_, min_le_left _ _⟩, fun k y ↦ ?_, fun y hy hy_usc ↦ ?_⟩
  · have h_ge : clamp k y ≤ sSup ((fun z ↦ clamp k z - (k : ℝ) * dist y z) '' K) := by
      simpa using le_csSup (hbdd k y) (mem_image_of_mem _ hy)
    exact le_min (hu_le y hy) ((le_clamp_coe (hu_le y hy) k).trans (EReal.coe_le_coe_iff.2 h_ge))
  · refine min_le_min le_rfl (csSup_le (hK_ne.image _) fun _ ⟨z, hz, hy_eq⟩ ↦ ?_)
    have := hclamp_anti k z hz
    exact hy_eq ▸ (by push_cast; nlinarith [dist_nonneg (x := y) (y := z)] :
      clamp (k + 1) z - ((k + 1 : ℕ) : ℝ) * dist y z ≤ clamp k z - (k : ℝ) * dist y z).trans
      (le_csSup (hbdd k y) (mem_image_of_mem _ hz))
  · refine le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_) (le_iInf fun k ↦ ?_)
    · obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.1 (hy_usc (c : EReal) hc)
      let N : ℕ := Nat.ceil (max (-(c : ℝ)) ((max M 0 - c) / δ)) + 1
      have h1 : -c ≤ (N : ℝ) :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
      have h2 : max M 0 - c ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).1
        ((le_max_right _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
      refine (iInf_le _ N).trans (EReal.coe_le_coe_iff.2 ((min_le_right _ _).trans
        (csSup_le (hK_ne.image _) fun _ ⟨z, hz, hy_eq⟩ ↦ ?_)))
      rw [← hy_eq]; by_cases hdyz : dist z y < δ
      · linarith [clamp_coe_le (hδ_lt hdyz).le N (by linarith),
          mul_nonneg (Nat.cast_nonneg N) (dist_nonneg (x := y) (y := z))]
      · have hm1 : (N : ℝ) * δ ≤ (N : ℝ) * dist y z :=
          mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact not_lt.1 hdyz) (Nat.cast_nonneg N)
        linarith [hclamp_le N z hz]
    · have h_ge : clamp k y ≤ sSup ((fun z ↦ clamp k z - (k : ℝ) * dist y z) '' K) := by
        simpa using le_csSup (hbdd k y) (mem_image_of_mem _ hy)
      exact le_min (hu_le y hy) ((le_clamp_coe (hu_le y hy) k).trans (EReal.coe_le_coe_iff.2 h_ge))

private lemma deficit_le_of_antitone_approx {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) {V : ℝ≥0∞} {u : α → EReal} {ux : EReal} {M : ℝ}
    {φ : ℕ → α → ℝ}
    (hφ_m : ∀ k, AEMeasurable (fun y ↦ ((M : EReal) - (φ k y : EReal)).toENNReal) (μ.restrict S))
    (hφ_anti : ∀ k y, φ (k + 1) y ≤ φ k y) (h_lim : ∀ y ∈ S, (⨅ k, (φ k y : EReal)) = u y)
    (h_ineq : ∀ k, V⁻¹ * ∫⁻ y in S, ((M : EReal) - (φ k y : EReal)).toENNReal ∂μ ≤
      ((M : EReal) - ux).toENNReal) :
    V⁻¹ * ∫⁻ y in S, ((M : EReal) - u y).toENNReal ∂μ ≤ ((M : EReal) - ux).toENNReal := by
  rw [setLIntegral_congr_fun hS (fun y hy ↦ by
      rw [← h_lim y hy, EReal.coe_sub_iInf, EReal.toENNReal_iSup]),
    lintegral_iSup' hφ_m (ae_restrict_of_forall_mem hS fun y _ ↦ monotone_nat_of_le_succ fun k ↦
      EReal.toENNReal_le_toENNReal
        (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (hφ_anti k y)))),
    ENNReal.mul_iSup]
  exact iSup_le h_ineq

private lemma harmonic_dom_ball_deficit [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hΩ : IsOpen Ω) (htop : ∀ x ∈ Ω, u x < ⊤) (husc : UpperSemicontinuousOn u Ω)
    (hdom : ∀ x₀ ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x₀ r ⊆ Ω → ∀ h : E → ℝ,
      ContinuousOn h (closedBall x₀ r) → HarmonicOnNhd h (ball x₀ r) →
        (∀ y ∈ sphere x₀ r, u y ≤ (h y : EReal)) → ∀ x ∈ ball x₀ r, u x ≤ (h x : EReal))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {r ρ : ℝ} (hball : closedBall x₀ r ⊆ Ω)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < r) {M : ℝ} (hM : ∀ y ∈ ball x₀ r, u y ≤ (M : EReal)) :
    (volume (ball x₀ ρ))⁻¹ * (∫⁻ y in ball x₀ ρ, ((M : EReal) - u y).toENNReal) ≤
      ((M : EReal) - u x₀).toENNReal := by
  let K : Set E := closedBall x₀ ρ
  have hK_sub : K ⊆ ball x₀ r := closedBall_subset_ball hρ_lt
  have hK_Ω : K ⊆ Ω := (hK_sub.trans ball_subset_closedBall).trans hball
  obtain ⟨hg_cont, hg_bounds, hg_anti, hg_inf⟩ := baireInfConv_props
    ⟨x₀, mem_closedBall_self hρ_pos.le⟩ fun z hz ↦ hM z (hK_sub hz)
  let g := baireInfConv u K M
  refine deficit_le_of_antitone_approx measurableSet_ball
    (fun k ↦ (measurable_const.sub (continuous_coe_real_ereal.comp
      (hg_cont k)).measurable).ereal_toENNReal.aemeasurable)
    hg_anti (fun y hy ↦ hg_inf y (ball_subset_closedBall hy) fun b hb ↦ by
      have hw := husc y (hK_Ω (ball_subset_closedBall hy)) b hb
      rwa [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds (hK_Ω (ball_subset_closedBall hy)))] at hw) fun k ↦ ?_
  rcases eq_or_ne (u x₀) ⊥ with hux_bot | hux_bot; · simp [hux_bot]
  lift u x₀ to ℝ using ⟨(htop x₀ hx₀).ne, hux_bot⟩ with ux hux
  have hsph_real : ∀ s ∈ Ioo (0 : ℝ) ρ, (volume : Measure E).toSphere.real univ * ux ≤
      ∫ θ : sphere (0 : E) 1, g k (x₀ + s • (θ : E)) ∂(volume : Measure E).toSphere := fun s hs ↦ by
    have hs_sub : closedBall x₀ s ⊆ K := closedBall_subset_closedBall hs.2.le
    obtain ⟨H, hH, hHc, hHg⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        ((hg_cont k).continuousOn : ContinuousOn (g k) (sphere x₀ s))
    have hux_H : (ux : EReal) ≤ (H x₀ : EReal) := hux ▸ hdom x₀ hx₀ s hs.1 (hs_sub.trans hK_Ω)
      H hHc hH (fun y hy ↦ hHg hy ▸ (hg_bounds k y (hs_sub (sphere_subset_closedBall hy))).1)
      x₀ (mem_ball_self hs.1)
    have hcongr : ∀ θ : sphere (0 : E) 1, g k (x₀ + s • (θ : E)) = H (x₀ + s • (θ : E)) :=
      fun θ ↦ (hHg (by simp [norm_smul, abs_of_pos hs.1])).symm
    have hΦc : ContinuousOn (fun t ↦ ∫ θ : sphere (0 : E) 1, H (x₀ + t • (θ : E))
        ∂(volume : Measure E).toSphere) (Icc 0 s) := (hHc.comp (continuous_const.add
          continuous_id).continuousOn fun y hy ↦ by
            simpa [mem_closedBall, dist_eq_norm] using hy).integral_toSphere_smul
    have hΦ_eq : EqOn (fun t ↦ ∫ θ : sphere (0 : E) 1, H (x₀ + t • (θ : E))
        ∂(volume : Measure E).toSphere) (fun _ ↦ (volume : Measure E).toSphere.real univ • H x₀)
        (Ioo 0 s) := fun t ht ↦ (hH.mono (closedBall_subset_ball ht.2)).integral_toSphere_eq ht.1.le
    have hsph_H := (hΦ_eq.of_subset_closure hΦc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hs.1.ne])) ⟨hs.1.le, le_rfl⟩
    simp_rw [hcongr, hsph_H, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hux_H) measureReal_nonneg
  have hball_int : volume.real (ball x₀ ρ) * ux ≤ ∫ y in ball x₀ ρ, g k y := by
    have hshift : ∫ y in ball x₀ ρ, g k y = ∫ y in ball (0 : E) ρ, g k (x₀ + y) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self (μ := volume) (fun y ↦ (ball x₀ ρ).indicator (g k) y) x₀]
      congr 1; ext y; by_cases hy : y ∈ ball (0 : E) ρ <;>
        simp [hy, show x₀ + y ∈ ball x₀ ρ ↔ y ∈ ball (0 : E) ρ by simp [mem_ball, dist_eq_norm]]
    rw [Measure.addHaar_real_ball_center volume x₀ ρ, hshift,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo (f := fun y ↦ g k (x₀ + y))
        (((hg_cont k).comp (continuous_const_add x₀)).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ρ) |>.mono_set ball_subset_closedBall),
      ← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ (μ := volume) (R := ρ), mul_assoc,
      ← integral_mul_const]
    refine setIntegral_mono_on ((((continuous_pow (Module.finrank ℝ E - 1)).integrableOn_Icc
        (a := 0) (b := ρ)).mono_set Ioo_subset_Icc_self).mul_const _)
      ((((continuousOn_pow _).mul (((hg_cont k).comp
        (continuous_const_add x₀)).continuousOn.integral_toSphere_smul)).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs ↦ by
      simpa [add_comm] using mul_le_mul_of_nonneg_left (hsph_real s hs) (pow_nonneg hs.1.le _)
  rw [ball_deficit_coe_eq_ofReal hρ_pos (((hg_cont k).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ ρ)).mono_set ball_subset_closedBall)
      fun y hy ↦ (hg_bounds k y (ball_subset_closedBall hy)).2, ← EReal.coe_sub,
    EReal.real_coe_toENNReal]
  obtain ⟨hpos, hne_top⟩ := volume_ball_pos_and_ne_top x₀ hρ_pos
  rw [measureReal_def] at hball_int; refine ENNReal.ofReal_le_ofReal ?_
  rw [setAverage_eq, smul_eq_mul, measureReal_def, sub_le_sub_iff_left,
    le_inv_mul_iff₀ (ENNReal.toReal_pos hpos.ne' hne_top)]; linarith [hball_int]

/-- **Harmonic dominance characterization.** -/
theorem isSubharmonicERealOn_iff_harmonic_dominance [Nontrivial E] {u : E → EReal} {Ω : Set E}
    (hΩ : IsOpen Ω) :
    IsSubharmonicERealOn u Ω ↔ (∀ x ∈ Ω, u x < ⊤) ∧ UpperSemicontinuousOn u Ω ∧
      ∀ x₀ ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x₀ r ⊆ Ω → ∀ h : E → ℝ,
        ContinuousOn h (closedBall x₀ r) → HarmonicOnNhd h (ball x₀ r) →
          (∀ y ∈ sphere x₀ r, u y ≤ (h y : EReal)) → ∀ x ∈ ball x₀ r, u x ≤ (h x : EReal) := by
  constructor
  · refine fun hu ↦ ⟨hu.1, hu.upperSemicontinuousOn, fun x₀ _ r hr hball h hhc hh hsphere x hx ↦ ?_⟩
    have hw_usc : UpperSemicontinuousOn (fun z ↦ u z - (h z : EReal)) (closedBall x₀ r) :=
      (hu.upperSemicontinuousOn.mono hball).add'
        (continuous_coe_real_ereal.comp_continuousOn hhc.neg).upperSemicontinuousOn
        (fun z hz ↦ EReal.continuousAt_add (.inl (hu.ne_top (hball hz)))
          (.inr (EReal.coe_ne_top _)))
    have hw_int : IsSubharmonicERealOn (fun z ↦ u z - (h z : EReal))
        (interior (closedBall x₀ r)) := by
      rw [interior_closedBall x₀ hr.ne']
      exact (hu.mono (ball_subset_closedBall.trans hball)).sub_harmonicOnNhd hh
    obtain ⟨z₀, hz₀_fr, hz₀_max⟩ := hw_int.exists_mem_frontier_forall_le
      (isCompact_closedBall x₀ r) ⟨x₀, mem_closedBall_self hr.le⟩
      (fun z hz ↦ ereal_sub_coe_lt_top (hu.lt_top (hball hz)) (h z)) hw_usc
    rw [frontier_closedBall x₀ hr.ne'] at hz₀_fr
    exact EReal.sub_nonpos.1 ((hz₀_max x (ball_subset_closedBall hx)).trans
      (EReal.sub_nonpos.2 (hsphere z₀ hz₀_fr)))
  · rintro ⟨htop, husc, hdom⟩; refine ⟨htop, husc, fun x₀ hx₀ r hr hball M hM ↦ ?_⟩
    let ρseq : ℕ → ℝ := fun n ↦ r * (1 - ((n : ℝ) + 2)⁻¹)
    have hρ_pos : ∀ n, 0 < ρseq n := fun n ↦ mul_pos hr (by
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [inv_anti₀ (by norm_num) h2])
    have hρ_lt : ∀ n, ρseq n < r := fun n ↦
      mul_lt_of_lt_one_right hr (by linarith [show (0 : ℝ) < ((n : ℝ) + 2)⁻¹ by positivity])
    have hρ_mono : Monotone ρseq := fun _ _ hij ↦ mul_le_mul_of_nonneg_left (by gcongr) hr.le
    have hρ_tend : Tendsto ρseq atTop (𝓝 r) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
      simpa [ρseq] using (tendsto_const_nhds (x := r)).mul h1
    have hunion : (⋃ n, ball x₀ (ρseq n)) = ball x₀ r := by
      ext y; simp only [mem_iUnion, mem_ball]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans (hρ_lt n),
        fun hy ↦ (hρ_tend.eventually (lt_mem_nhds hy)).exists⟩
    classical
    let f₀ : E → ℝ≥0∞ := fun y ↦ ((M : EReal) - if y ∈ ball x₀ r then u y else ⊥).toENNReal
    have hm_f₀ : Measurable f₀ := (measurable_const.sub (measurable_upperSemicontinuousOn_set
      measurableSet_ball (husc.mono (ball_subset_closedBall.trans hball)))).ereal_toENNReal
    have hsup_lint : ∫⁻ y in ball x₀ r, ((M : EReal) - u y).toENNReal =
        ⨆ n, ∫⁻ y in ball x₀ (ρseq n), ((M : EReal) - u y).toENNReal := by
      have h1 : ∀ n, ∫⁻ y in ball x₀ (ρseq n), ((M : EReal) - u y).toENNReal =
          ∫⁻ y, (ball x₀ (ρseq n)).indicator f₀ y := fun n ↦ by
        rw [lintegral_indicator measurableSet_ball]; exact setLIntegral_congr_fun measurableSet_ball
          fun y hy ↦ by dsimp only [f₀]; rw [ite_eq_left_iff.2 fun h ↦
            (h (ball_subset_ball (hρ_lt n).le hy)).elim]
      have h2 : ∫⁻ y in ball x₀ r, ((M : EReal) - u y).toENNReal =
          ∫⁻ y, (ball x₀ r).indicator f₀ y := by
        rw [lintegral_indicator measurableSet_ball]
        exact setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by dsimp only [f₀]; simp [hy]
      rw [h2]; simp_rw [h1]
      have hsup_ind : (ball x₀ r).indicator f₀ = ⨆ n, (ball x₀ (ρseq n)).indicator f₀ := by
        ext y; by_cases hy : y ∈ ball x₀ r
        · obtain ⟨n₀, hn₀⟩ : ∃ n, y ∈ ball x₀ (ρseq n) := by rwa [← mem_iUnion, hunion]
          rw [indicator_of_mem hy, iSup_apply]
          exact le_antisymm (le_iSup_of_le n₀ (by rw [indicator_of_mem hn₀]))
            (iSup_le fun n ↦ (indicator_le_indicator_of_subset (ball_subset_ball (hρ_lt n).le)
              (fun _ ↦ bot_le) y).trans_eq (indicator_of_mem hy f₀))
        · have hnot : ∀ n, y ∉ ball x₀ (ρseq n) := fun n h ↦ hy (ball_subset_ball (hρ_lt n).le h)
          rw [indicator_of_notMem hy]; simp [hnot]
      rw [hsup_ind]; simp_rw [iSup_apply]
      refine lintegral_iSup (fun n ↦ hm_f₀.indicator measurableSet_ball) fun a b hab y ↦ ?_
      by_cases hy : y ∈ ball x₀ (ρseq a)
      · rw [indicator_of_mem hy, indicator_of_mem (ball_subset_ball (hρ_mono hab) hy)]
      · rw [indicator_of_notMem hy]; exact bot_le
    rw [hsup_lint, ENNReal.mul_iSup]; refine iSup_le fun n ↦ ?_
    exact (mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.2
        (measure_mono (ball_subset_ball (hρ_lt n).le))) zero_le).trans
      (harmonic_dom_ball_deficit hΩ htop husc hdom hx₀ hball (hρ_pos n) (hρ_lt n) hM)

/-- **Bridge to `TauCeti.SubharmonicOn` on finite-dimensional real inner product spaces.** -/
theorem isSubharmonicERealOn_coe_iff_tauceti [Nontrivial E] {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (huc : ContinuousOn u Ω) :
    IsSubharmonicERealOn (fun x ↦ (u x : EReal)) Ω ↔ TauCeti.SubharmonicOn u Ω := by
  refine ⟨fun hu ↦ ⟨huc, fun x hx ↦ ?_⟩, fun hu ↦ (isSubharmonicERealOn_iff_harmonic_dominance hΩ).2
    ⟨fun _ _ ↦ EReal.coe_lt_top _,
      (continuous_coe_real_ereal.comp_continuousOn huc).upperSemicontinuousOn,
      fun x₀ _ r _ hball h hhc hh hsphere x hx ↦ EReal.coe_le_coe_iff.2
        ((hu.mono (ball_subset_closedBall.trans hball)).le_of_le_sphere (huc.mono hball) hh hhc
          (fun y hy ↦ EReal.coe_le_coe_iff.1 (hsphere y hy)) x (ball_subset_closedBall hx))⟩⟩
  obtain ⟨ε, hε, hεΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  exact (eventually_of_mem (Ioo_mem_nhdsGT hε) fun r hr ↦ hu.le_setAverage_ball
    huc hx hr.1 ((closedBall_subset_closedBall hr.2.le).trans hεΩ)).frequently

private lemma circleAverage_comp_smul_eq (f : ℂ → ℝ) (z v : ℂ) :
    Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1 = Real.circleAverage f z ‖v‖ := by
  have h_eq : ∀ θ : ℝ, f (z + circleMap 0 1 θ * v) =
      f (z + (‖v‖ : ℂ) * Complex.exp ((θ + Complex.arg v) * Complex.I)) := fun θ ↦ by
    congr 2; rw [circleMap, zero_add, Complex.ofReal_one, one_mul, add_mul, Complex.exp_add]
    calc Complex.exp (θ * Complex.I) * v
        = Complex.exp (θ * Complex.I) *
            ((‖v‖ : ℂ) * Complex.exp (Complex.arg v * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖v‖ : ℂ) * (Complex.exp (θ * Complex.I) * Complex.exp (Complex.arg v * Complex.I)) := by
          ring
  simp_rw [Real.circleAverage_def, smul_eq_mul, h_eq, circleMap]
  have hper : Function.Periodic (fun t : ℝ ↦ f (z + (‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (2 * Real.pi) := fun t ↦ by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  congr 1
  rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (z + (‖v‖ : ℂ) * Complex.exp ((θ + Complex.arg v) * Complex.I))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (z + (‖v‖ : ℂ) * Complex.exp (((θ + Complex.arg v : ℝ) : ℂ) * Complex.I)) by
      simp only [Complex.ofReal_add],
    intervalIntegral.integral_comp_add_right (f := fun t : ℝ ↦
      f (z + (‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) (Complex.arg v), zero_add,
    add_comm (2 * Real.pi)]
  simpa [zero_add] using (hper.intervalIntegral_add_eq 0 (Complex.arg v)).symm

private lemma exists_circleMap_smul_eq {z v y : ℂ} (hv : v ≠ 0) (hy : y ∈ sphere z ‖v‖) :
    ∃ θ ∈ Ioc 0 (2 * Real.pi), z + circleMap 0 1 θ • v = y := by
  have hy_mem : ‖(y - z) / v‖ = 1 :=
    by rw [norm_div, mem_sphere_iff_norm.1 hy, div_self (norm_pos_iff.2 hv).ne']
  let α := Complex.arg ((y - z) / v)
  refine ⟨if 0 < α then α else α + 2 * Real.pi, ?_, ?_⟩
  · split_ifs with hα
    · exact ⟨hα, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · have := Complex.neg_pi_lt_arg ((y - z) / v); exact ⟨by linarith, by linarith⟩
  · have hm : Complex.exp ((α : ℂ) * Complex.I) * v = y - z := by
      calc Complex.exp ((α : ℂ) * Complex.I) * v
          = (‖(y - z) / v‖ : ℂ) *
              Complex.exp (Complex.arg ((y - z) / v) * Complex.I) * v := by
            rw [hy_mem, Complex.ofReal_one, one_mul]
        _ = ((y - z) / v) * v := by rw [Complex.norm_mul_exp_arg_mul_I]
        _ = y - z := div_mul_cancel₀ _ hv
    split_ifs
    · simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul, hm, add_sub_cancel]
    · simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]; push_cast
      rw [add_mul, Complex.exp_add, show ((2 : ℂ) * (Real.pi : ℂ)) * Complex.I =
        2 * Real.pi * Complex.I from rfl, Complex.exp_two_pi_mul_I, mul_one, hm, add_sub_cancel]

/-- **Bridge to `Complex.IsPlurisubharmonicOn` on `ℂ`.** -/
theorem isSubharmonicERealOn_iff_isPlurisubharmonicOn {u : ℂ → EReal} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) : IsSubharmonicERealOn u Ω ↔ Complex.IsPlurisubharmonicOn u Ω := by
  constructor
  · intro hu; refine ⟨hu.1, hu.upperSemicontinuousOn, fun z hz v hD M hM ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · have hconst : EqOn (fun θ : ℝ ↦ ((M : EReal) - u (z + circleMap 0 1 θ • (0 : ℂ))).toENNReal)
          (fun _ ↦ ((M : EReal) - u z).toENNReal) (Ioc 0 (2 * Real.pi)) :=
        fun _ _ ↦ by dsimp only; rw [smul_zero, add_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioc hconst, setLIntegral_const, Real.volume_Ioc,
        sub_zero, mul_comm ((M : EReal) - u z).toENNReal, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
        one_mul]
    · let r : ℝ := ‖v‖; have hr : 0 < r := norm_pos_iff.2 hv
      have hcb_eq : closedBall z r = (fun ζ : ℂ ↦ z + ζ • v) '' closedBall 0 1 := by
        ext w; simp only [mem_closedBall, dist_eq_norm, mem_image]
        exact ⟨fun hw ↦ ⟨(w - z) / v, by simpa [norm_div] using div_le_one_of_le₀ hw hr.le,
          by simp [hv]⟩, fun ⟨ζ, hζ, hw⟩ ↦ by
          rw [← hw, add_sub_cancel_left, smul_eq_mul, norm_mul]
          exact mul_le_of_le_one_left hr.le (by simpa using hζ)⟩
      have hcb_Ω : closedBall z r ⊆ Ω := hcb_eq ▸ hD
      obtain ⟨M_cl, hM_cl⟩ := exists_real_upper_bound_of_usc (isCompact_closedBall z r)
        (fun w hw ↦ hu.lt_top (hcb_Ω hw)) (hu.upperSemicontinuousOn.mono hcb_Ω)
      obtain ⟨hg_cont, hg_bounds, hg_anti, hg_inf⟩ := baireInfConv_props
        ⟨z, mem_closedBall_self hr.le⟩ hM_cl
      let φ : ℕ → ℂ → ℝ := fun k w ↦ min (baireInfConv u (closedBall z r) M_cl k w) M
      refine deficit_le_of_antitone_approx measurableSet_Ioc
        (φ := fun k θ ↦ φ k (z + circleMap 0 1 θ • v))
        (fun k ↦ (measurable_const.sub (continuous_coe_real_ereal.comp
          (((hg_cont k).min continuous_const).comp (continuous_const.add
            ((continuous_circleMap 0 1).smul continuous_const)))).measurable).ereal_toENNReal
            |>.aemeasurable)
        (fun k _ ↦ min_le_min (hg_anti k _) le_rfl) (fun θ hθ ↦ ?_) fun k ↦ ?_
      · let w := z + circleMap 0 1 θ • v
        have hw_sph : w ∈ closedBall z r := hcb_eq ▸ mem_image_of_mem _
          (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ))
        have hw_usc : UpperSemicontinuousAt u w := fun b hb ↦ by
          have hw' := hu.upperSemicontinuousOn w (hcb_Ω hw_sph) b hb
          rwa [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds (hcb_Ω hw_sph))] at hw'
        have h_min : ∀ k, (φ k w : EReal) =
            min (baireInfConv u (closedBall z r) M_cl k w : EReal) (M : EReal) :=
          fun k ↦ EReal.coe_strictMono.monotone.map_min
        have hmin_eq : (⨅ k, min (baireInfConv u (closedBall z r) M_cl k w : EReal) (M : EReal)) =
            min (⨅ k, (baireInfConv u (closedBall z r) M_cl k w : EReal)) (M : EReal) :=
          le_antisymm
            (le_min (iInf_mono fun _ ↦ min_le_left _ _) (iInf_le_of_le 0 (min_le_right _ _)))
            (le_iInf fun k ↦ min_le_min (iInf_le _ k) le_rfl)
        change (⨅ k, (φ k w : EReal)) = u w
        simp_rw [h_min]; rw [hmin_eq, hg_inf w hw_sph hw_usc, min_eq_left (hM θ hθ)]
      · obtain ⟨H, hH, hHc, hHφ⟩ :=
          TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
            (((hg_cont k).min continuous_const).continuousOn : ContinuousOn (φ k) (sphere z r))
        have hsphere : ∀ y ∈ sphere z r, u y ≤ (H y : EReal) := fun y hy ↦ by
          rw [hHφ hy]; dsimp only [φ]; rw [EReal.coe_strictMono.monotone.map_min]
          refine le_min (hg_bounds k y (sphere_subset_closedBall hy)).1 ?_
          obtain ⟨θ, hθ, hθ_eq⟩ := exists_circleMap_smul_eq hv hy; rw [← hθ_eq]; exact hM θ hθ
        have huz_H : u z ≤ (H z : EReal) :=
          ((isSubharmonicERealOn_iff_harmonic_dominance hΩ).1 hu).2.2 z hz r hr hcb_Ω H hHc hH
            hsphere z (mem_ball_self hr)
        have hH_avg : H z = Real.circleAverage (fun ζ ↦ φ k (z + ζ • v)) 0 1 := by
          have hH_cl : HarmonicContOnCl H (ball z |r|) := ⟨by rw [abs_of_pos hr]; exact hH,
            by simpa [abs_of_pos hr, closure_ball z hr.ne'] using hHc⟩
          rw [circleAverage_comp_smul_eq (φ k) z v, ← hH_cl.circleAverage_eq]
          exact Real.circleAverage_congr_sphere fun y hy ↦ hHφ (by simpa [abs_of_pos hr] using hy)
        have hγ_cont : Continuous fun θ : ℝ ↦ φ k (z + circleMap 0 1 θ • v) :=
          ((hg_cont k).min continuous_const).comp
            (continuous_const.add ((continuous_circleMap 0 1).smul continuous_const))
        have hcongr : EqOn (fun θ ↦ ((M : EReal) -
            (φ k (z + circleMap 0 1 θ • v) : EReal)).toENNReal)
            (fun θ ↦ ENNReal.ofReal (M - φ k (z + circleMap 0 1 θ • v))) (Ioc 0 (2 * Real.pi)) :=
          fun θ _ ↦ by dsimp only; rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
        have hint_γ := ((continuous_const : Continuous fun _ : ℝ ↦ M).sub hγ_cont)
          |>.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
        have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint_γ.1 (ae_restrict_of_forall_mem
          measurableSet_Ioc fun θ _ ↦ show (0 : ℝ) ≤ ((fun _ : ℝ ↦ M) - fun θ ↦
            φ k (z + circleMap 0 1 θ • v)) θ from sub_nonneg.2 (min_le_right _ _))
        rw [setLIntegral_congr_fun measurableSet_Ioc hcongr,
          show ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (M - φ k (z + circleMap 0 1 θ • v)) =
            ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (((fun _ : ℝ ↦ M) - fun θ ↦
              φ k (z + circleMap 0 1 θ • v)) θ) from rfl,
          ← h_ofReal, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
          ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)]
        have h_eq_avg : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((fun _ : ℝ ↦ M) - fun t ↦ φ k (z + circleMap 0 1 t • v)) θ) = M - H z := by
          have h_ca : Real.circleAverage (fun ζ ↦ φ k (z + ζ • v)) 0 1 =
              (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), φ k (z + circleMap 0 1 x • v) := by
            rw [Real.circleAverage_def, smul_eq_mul]
          change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (M - φ k (z + circleMap 0 1 θ • v)) = M - H z
          rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hγ_cont.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne',
            one_mul, ← h_ca, ← hH_avg]
        rw [h_eq_avg, ← EReal.real_coe_toENNReal, EReal.coe_sub]
        exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl huz_H)
  · intro hpsh; rw [isSubharmonicERealOn_iff_harmonic_dominance hΩ]
    refine ⟨hpsh.1, hpsh.upperSemicontinuousOn, fun z₀ _ r hr hball h hhc hh hsphere z hz ↦ ?_⟩
    have hpsh_neg_h : Complex.IsPlurisubharmonicOn (fun w ↦ (-h w : EReal)) (ball z₀ r) := by
      refine (Complex.isPlurisubharmonicOn_coe_iff (hhc.neg.mono ball_subset_closedBall)).2
        fun w _ v hD ↦ ?_
      rcases eq_or_ne v 0 with rfl | hv; · simp [Real.circleAverage_const]
      have hcb : closedBall w ‖v‖ ⊆ ball z₀ r := fun y hy ↦ hD ⟨(y - w) / v, by
        rw [mem_closedBall_zero_iff, norm_div, ← dist_eq_norm]
        exact div_le_one_of_le₀ (mem_closedBall.1 hy) (norm_pos_iff.2 hv).le, by simp [hv]⟩
      rw [circleAverage_comp_smul_eq (-h) w v]
      have hh_neg : HarmonicOnNhd (-h) (closedBall w |‖v‖|) := by
        rw [abs_of_nonneg (norm_nonneg v)]; exact hh.neg.mono hcb
      simpa using hh_neg.circleAverage_eq.ge
    have hw_usc : UpperSemicontinuousOn (fun w ↦ u w + (-h w : EReal)) (closedBall z₀ r) :=
      (hpsh.upperSemicontinuousOn.mono hball).add'
        (continuous_coe_real_ereal.comp_continuousOn hhc.neg).upperSemicontinuousOn
        (fun w hw ↦ EReal.continuousAt_add (.inl (hpsh.ne_top (hball hw)))
          (.inr (EReal.coe_ne_top _)))
    obtain ⟨y, hy_fr, hy_max⟩ := Complex.IsPlurisubharmonicOn.exists_mem_frontier_forall_le
      (isCompact_closedBall z₀ r) ⟨z₀, mem_closedBall_self hr.le⟩ hw_usc (by
        rw [interior_closedBall z₀ hr.ne']
        exact (hpsh.mono (ball_subset_closedBall.trans hball)).add hpsh_neg_h)
    rw [frontier_closedBall z₀ hr.ne'] at hy_fr
    have hs_y : u y + ((-h y : ℝ) : EReal) ≤ 0 := by
      rw [EReal.coe_neg, ← sub_eq_add_neg]; exact EReal.sub_nonpos.2 (hsphere y hy_fr)
    have hle : u z + ((-h z : ℝ) : EReal) ≤ 0 := (hy_max z (ball_subset_closedBall hz)).trans hs_y
    rwa [EReal.coe_neg, ← sub_eq_add_neg, EReal.sub_nonpos] at hle

/-- Positive-radius circle-average inequality for continuous complex subharmonic functions. -/
theorem IsSubharmonicERealOn.le_circleAverage_of_pos {φ : ℂ → ℝ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hφ : ContinuousOn φ Ω) (hsub : IsSubharmonicERealOn (fun z ↦ (φ z : EReal)) Ω)
    {z : ℂ} (hz : z ∈ Ω) {r : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ Ω) :
    φ z ≤ Real.circleAverage φ z r := by
  have hD : (fun ζ : ℂ ↦ z + ζ • (1 : ℂ)) '' closedBall (0 : ℂ) r ⊆ Ω := by
    rintro w ⟨ζ, hζ, rfl⟩; exact hball (by simpa [mem_closedBall, dist_eq_norm] using hζ)
  have hle := ((isSubharmonicERealOn_iff_isPlurisubharmonicOn hΩ).1 hsub).le_circleAverage_of_pos
    hφ hz hr hD
  rw [Real.circleAverage_eq_circleAverage_zero_one] at hle ⊢
  simp only [add_zero, smul_eq_mul, mul_one] at hle; simpa only [add_comm] using hle

end IsSubharmonicERealOn
end Papers.arxiv_1105_4374
end
