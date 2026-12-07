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

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_1105_4374.SubharmonicEReal

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Laplacian Bridges, Logarithmic Subharmonicity, and Hörmander Radó Criterion

Establishes the `C²` Laplacian sign criterion for `IsSubharmonicERealOn`, defines `erealLog` and
`IsLogSubharmonicOn`, proves the Hörmander Radó exponential-inner-product characterization, and
derives Remark 2.6 (sum and finite-sum closure), Proposition 2.3 (`iSup`/`sSup` closure for
log-subharmonic functions), and vector-valued holomorphic norm log-subharmonicity.

## Main declarations

* `IsSubharmonicERealOn.nonneg_laplacian`,
  `isSubharmonicERealOn_of_laplacian_nonneg`.
* `erealLog`, `erealLog_def`, `erealLog_eq_ennrealLog`,
  `erealLog_of_pos`, `erealLog_of_nonpos`,
  `erealLog_zero`, `erealLog_one`, `erealLog_lt_top`,
  `erealLog_monotone`, `continuous_erealLog`,
  `erealLog_mul`, `erealLog_rpow`, `exp_erealLog`.
* `IsLogSubharmonicOn`, `isLogSubharmonicOn_def`,
  `isLogSubharmonicOn_iff`,
  `isLogSubharmonicOn_iff_isSubharmonicERealOn`,
  `IsLogSubharmonicOn.add`, `IsLogSubharmonicOn.sum`,
  `isLogSubharmonicOn_iff_forall_exp_inner_subharmonic`,
  `isLogSubharmonicOn_iSup`, `isLogSubharmonicOn_sSup`,
  `isLogSubharmonicOn_norm_holomorphic`,
  `isLogSubharmonicOn_norm_rpow_holomorphic`,
  `isLogSubharmonicOn_norm_holomorphic_vec`,
  `isLogSubharmonicOn_norm_rpow_holomorphic_vec`.

## Source correspondence

* `main.tex` lines 647–652 (Prop. 2.3) and
  lines 799–809 (Remark 2.6, sums and vector-valued holomorphic norms).

## Formalization notes

None for the results in this module.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1105_4374
open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_const_mul_norm_sq (c : ℝ) (x₀ y : E) :
    Δ (fun w : E ↦ c * ‖w - x₀‖ ^ 2) y = 2 * c * Module.finrank ℝ E := by
  have hcomp := congrFun (TauCeti.laplacian_comp_add_right (fun w : E ↦ ‖w‖ ^ 2) (-x₀)) y
  simp only [← sub_eq_add_neg] at hcomp
  have h_sq_at : ContDiffAt ℝ 2 (fun w : E ↦ ‖w - x₀‖ ^ 2) y :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub (contDiff_const (c := x₀)))).contDiffAt
  change Δ (c • fun w : E ↦ ‖w - x₀‖ ^ 2) y = _
  rw [laplacian_smul c h_sq_at, hcomp, TauCeti.laplacian_norm_sq, smul_eq_mul]; ring

private lemma setAverage_ball_lt_of_laplacian_neg [Nontrivial E] {g : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {z : E} (hz : z ∈ U) (hlt : Δ g z < 0) :
    ∃ ρ > 0, closedBall z ρ ⊆ U ∧ ⨍ y in ball z ρ, g y < g z := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1
    ((hg.continuousOn_laplacian hU).continuousAt (hU.mem_nhds hz)) ((-Δ g z) / 2)
    (half_pos (neg_pos.2 hlt))
  let R : ℝ := min (r / 2) (δ / 2); have hR_pos : 0 < R := lt_min (half_pos hr) (half_pos hδ)
  have hR_ball : closedBall z R ⊆ U :=
    (closedBall_subset_closedBall ((min_le_left _ _).trans (half_lt_self hr).le)).trans hball
  let c : ℝ := (-Δ g z) / (4 * Module.finrank ℝ E)
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hc_pos : 0 < c := div_pos (neg_pos.2 hlt) (mul_pos (by norm_num) hd_pos)
  let ψ : E → ℝ := fun y ↦ -g y - c * ‖y - z‖ ^ 2
  have hψ_cont : ContDiffOn ℝ 2 ψ (ball z R) :=
    (hg.mono (ball_subset_closedBall.trans hR_ball)).neg.sub
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffOn
  have hψ_c : ContinuousOn ψ (closedBall z R) := (hg.continuousOn.mono hR_ball).neg.sub
    (continuous_const.mul ((continuous_norm.comp
      (continuous_id.sub continuous_const)).pow 2)).continuousOn
  have hψ_Δ : ∀ y ∈ ball z R, 0 ≤ Δ ψ y := fun y hy ↦ by
    have hΔy : Δ g y ≤ Δ g z / 2 := by
      have hd := hδ_lt ((mem_ball.1 hy).trans_le ((min_le_right _ _).trans (half_lt_self hδ).le))
      rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd).2]
    have h1 : ContDiffAt ℝ 2 (fun w ↦ -g w) y :=
      (hg.contDiffAt (hU.mem_nhds (hR_ball (ball_subset_closedBall hy)))).neg
    have h2 : ContDiffAt ℝ 2 (fun w ↦ c * ‖w - z‖ ^ 2) y :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
        (contDiff_id.sub (contDiff_const (c := z))))).contDiffAt
    rw [show ψ = (fun w ↦ -g w) - fun w ↦ c * ‖w - z‖ ^ 2 from rfl, h1.laplacian_sub h2,
      show (fun w ↦ -g w) = -g from rfl, laplacian_neg, Pi.neg_apply, laplacian_const_mul_norm_sq]
    have : 2 * c * (Module.finrank ℝ E : ℝ) = (-Δ g z) / 2 := by
      dsimp [c]; field_simp [hd_pos.ne']; ring
    linarith
  have hψ_avg :=
    TauCeti.le_setAverage_ball_of_laplacian_nonneg (μ := volume) hψ_cont hψ_c hψ_Δ hR_pos
  have hint_g : IntegrableOn g (ball z R) := ((hg.continuousOn.mono hR_ball).integrableOn_compact
    (isCompact_closedBall z R)).mono_set ball_subset_closedBall
  have hint_sq : IntegrableOn (fun y : E ↦ ‖y - z‖ ^ 2) (ball z R) :=
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall z R)).mono_set ball_subset_closedBall
  have hsq_pos : 0 < ∫ y in ball z R, ‖y - z‖ ^ 2 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E); let y₀ : E := z + (R / (2 * ‖v‖)) • v
    have hy₀_mem : y₀ ∈ ball z R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity),
        show R / (2 * ‖v‖) * ‖v‖ = R / 2 from by field_simp [(norm_pos_iff.2 hv).ne']]; linarith
    have hy₀_pos : 0 < ‖y₀ - z‖ ^ 2 := sq_pos_of_pos (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_pos (div_pos hR_pos (mul_pos (by norm_num) (norm_pos_iff.2 hv)))
        (norm_pos_iff.2 hv))
    have hopen : IsOpen (Function.support (fun y : E ↦ ‖y - z‖ ^ 2) ∩ ball z R) :=
      ((isClosed_eq ((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2) continuous_const).isOpen_compl).inter
        isOpen_ball
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_ball fun _ _ ↦ sq_nonneg _) hint_sq).2
      (hopen.measure_pos volume ⟨y₀, hy₀_pos.ne', hy₀_mem⟩)
  have havg_sq_pos : 0 < ⨍ y in ball z R, ‖y - z‖ ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_pos (inv_pos.2 (ENNReal.toReal_pos (measure_ball_pos volume z hR_pos).ne'
      measure_ball_lt_top.ne)) hsq_pos
  have hψ_exp : ⨍ y in ball z R, ψ y =
      -(⨍ y in ball z R, g y) - c * ⨍ y in ball z R, ‖y - z‖ ^ 2 := by
    have hsub_avg := setAverage_sub hint_g.neg (hint_sq.const_mul c)
    simpa [ψ, setAverage_eq, integral_neg, integral_const_mul, smul_neg, smul_eq_mul,
      mul_left_comm] using hsub_avg
  dsimp [ψ] at hψ_avg
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hψ_exp] at hψ_avg
  exact ⟨R, hR_pos, hR_ball, by linarith [mul_pos hc_pos havg_sq_pos]⟩

/-- A `C²` subharmonic function on an open set has nonnegative Laplacian everywhere. -/
theorem IsSubharmonicERealOn.nonneg_laplacian [Nontrivial E] {φ : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hφ : ContDiffOn ℝ 2 φ Ω)
    (hsub : IsSubharmonicERealOn (fun x ↦ (φ x : EReal)) Ω) : ∀ x ∈ Ω, 0 ≤ Δ φ x := fun x hx ↦ by
  by_contra! hlt
  obtain ⟨ρ, hρ, hball, hlt_avg⟩ := setAverage_ball_lt_of_laplacian_neg hΩ hφ hx hlt
  linarith [hsub.le_setAverage_ball hφ.continuousOn hx hρ hball]

/-- A `C²` function with nonnegative Laplacian is subharmonic. -/
theorem isSubharmonicERealOn_of_laplacian_nonneg {φ : E → ℝ} {Ω : Set E}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hΔ : ∀ x ∈ Ω, 0 ≤ Δ φ x) :
    IsSubharmonicERealOn (fun x ↦ (φ x : EReal)) Ω :=
  (isSubharmonicERealOn_coe_iff hφ.continuousOn).2 fun _ _ _ hr hball ↦
    TauCeti.le_setAverage_ball_of_laplacian_nonneg (hφ.mono (ball_subset_closedBall.trans hball))
      (hφ.continuousOn.mono hball) (fun y hy ↦ hΔ y (hball (ball_subset_closedBall hy))) hr

end Laplacian

section LogSubharmonic

private lemma laplacian_linear_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] ℝ) (x : E) :
    Δ (fun y ↦ L y) x = 0 := by
  have hL : fderiv ℝ (fderiv ℝ (fun y ↦ L y)) x = 0 := by
    rw [show fderiv ℝ (fun y ↦ L y) = fun _ ↦ L from funext fun _ ↦ L.hasFDerivAt.fderiv]; simp
  rw [TauCeti.laplacian_eq_traceL, hL, map_zero]

private lemma ereal_sub_coe_lt_top {a : EReal} (ha : a < ⊤) (r : ℝ) : a - (r : EReal) < ⊤ := by
  induction a <;> [simp; exact (by rw [← EReal.coe_sub]; exact EReal.coe_lt_top _); simp at ha]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-real logarithm sending `t ≤ 0` to `⊥` and `0 < t` to `(Real.log t : EReal)`. -/
def erealLog (t : ℝ) : EReal := if t ≤ 0 then ⊥ else (Real.log t : EReal)
theorem erealLog_def (t : ℝ) : erealLog t = if t ≤ 0 then ⊥ else (Real.log t : EReal) := rfl
theorem erealLog_eq_ennrealLog (t : ℝ) :
    erealLog t = ENNReal.log (ENNReal.ofReal t) := by
  by_cases ht : t ≤ 0 <;> simp [erealLog, ht, ENNReal.ofReal_of_nonpos]
theorem erealLog_of_pos {t : ℝ} (ht : 0 < t) : erealLog t = (Real.log t : EReal) := by
  simp [erealLog, ht.not_ge]
theorem erealLog_of_nonpos {t : ℝ} (ht : t ≤ 0) : erealLog t = ⊥ := by simp [erealLog, ht]
@[simp] theorem erealLog_zero : erealLog 0 = ⊥ := erealLog_of_nonpos le_rfl
@[simp] theorem erealLog_one : erealLog 1 = 0 := by simp [erealLog]
theorem erealLog_lt_top (t : ℝ) : erealLog t < ⊤ := by
  by_cases ht : t ≤ 0 <;> simp [erealLog, ht, EReal.coe_lt_top]
theorem erealLog_monotone : Monotone erealLog := fun _ _ hab ↦ by
  simp_rw [erealLog_eq_ennrealLog]; exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal hab)
theorem continuous_erealLog : Continuous erealLog := by
  rw [show erealLog = fun t ↦ ENNReal.log (ENNReal.ofReal t) from funext erealLog_eq_ennrealLog]
  exact ENNReal.continuous_log.comp ENNReal.continuous_ofReal
theorem erealLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    erealLog (a * b) = erealLog a + erealLog b := by
  rcases ha.eq_or_lt with rfl | ha_p; · simp
  rcases hb.eq_or_lt with rfl | hb_p; · simp
  rw [erealLog_of_pos ha_p, erealLog_of_pos hb_p, erealLog_of_pos (mul_pos ha_p hb_p),
    Real.log_mul ha_p.ne' hb_p.ne', EReal.coe_add]
theorem erealLog_rpow {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    erealLog (a ^ p) = (p : EReal) * erealLog a := by
  rcases ha.eq_or_lt with rfl | ha_p
  · simp [Real.zero_rpow hp.ne', EReal.coe_mul_bot_of_pos hp]
  · rw [erealLog_of_pos ha_p, erealLog_of_pos (Real.rpow_pos_of_pos ha_p p),
      Real.log_rpow ha_p, EReal.coe_mul]
theorem exp_erealLog {t : ℝ} (ht : 0 ≤ t) : (EReal.exp (erealLog t)).toReal = t := by
  rw [erealLog_eq_ennrealLog, ENNReal.exp_log, ENNReal.toReal_ofReal ht]

/-- Beckenbach–Radó **logarithmic subharmonicity** on `Ω : Set E`. -/
def IsLogSubharmonicOn (u : E → ℝ) (Ω : Set E) : Prop :=
  (∀ x ∈ Ω, 0 ≤ u x) ∧ ((∀ x ∈ Ω, u x = 0) ∨ IsSubharmonicERealOn (fun x ↦ erealLog (u x)) Ω)
theorem isLogSubharmonicOn_def (u : E → ℝ) (Ω : Set E) : IsLogSubharmonicOn u Ω ↔
    (∀ x ∈ Ω, 0 ≤ u x) ∧ ((∀ x ∈ Ω, u x = 0) ∨ IsSubharmonicERealOn (fun x ↦ erealLog (u x)) Ω) :=
  Iff.rfl
@[simp, grind =] theorem isLogSubharmonicOn_iff (u : E → ℝ) (Ω : Set E) : IsLogSubharmonicOn u Ω ↔
    (∀ x ∈ Ω, 0 ≤ u x) ∧ ((∀ x ∈ Ω, u x = 0) ∨ IsSubharmonicERealOn (fun x ↦ erealLog (u x)) Ω) :=
  Iff.rfl
theorem isLogSubharmonicOn_iff_isSubharmonicERealOn (u : E → ℝ) (Ω : Set E) :
    IsLogSubharmonicOn u Ω ↔ (∀ x ∈ Ω, 0 ≤ u x) ∧ IsSubharmonicERealOn (fun x ↦ erealLog (u x)) Ω :=
  ⟨fun ⟨hnn, h⟩ ↦ ⟨hnn, h.elim (fun h0 ↦ (isSubharmonicERealOn_bot Ω).congr fun x hx ↦ by
    simp [h0 x hx]) id⟩, fun ⟨hnn, hsub⟩ ↦ ⟨hnn, Or.inr hsub⟩⟩
theorem IsLogSubharmonicOn.nonneg {u : E → ℝ} {Ω : Set E} (hu : IsLogSubharmonicOn u Ω)
    {x : E} (hx : x ∈ Ω) : 0 ≤ u x := hu.1 x hx
theorem IsLogSubharmonicOn.isSubharmonicERealOn_erealLog {u : E → ℝ} {Ω : Set E}
    (hu : IsLogSubharmonicOn u Ω) : IsSubharmonicERealOn (fun x ↦ erealLog (u x)) Ω :=
  ((isLogSubharmonicOn_iff_isSubharmonicERealOn u Ω).1 hu).2
theorem IsLogSubharmonicOn.mono {u : E → ℝ} {Ω Ω' : Set E} (hu : IsLogSubharmonicOn u Ω)
    (hsub : Ω' ⊆ Ω) : IsLogSubharmonicOn u Ω' :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn u Ω').2
    ⟨fun _ hx ↦ hu.nonneg (hsub hx), hu.isSubharmonicERealOn_erealLog.mono hsub⟩
theorem IsLogSubharmonicOn.congr {u₁ u₂ : E → ℝ} {Ω : Set E} (hu : IsLogSubharmonicOn u₁ Ω)
    (h : EqOn u₁ u₂ Ω) : IsLogSubharmonicOn u₂ Ω :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn u₂ Ω).2 ⟨fun _ hx ↦ h hx ▸ hu.nonneg hx,
    hu.isSubharmonicERealOn_erealLog.congr fun _ hx ↦ by dsimp only; rw [h hx]⟩
theorem isLogSubharmonicOn_zero (Ω : Set E) : IsLogSubharmonicOn (fun _ ↦ 0) Ω :=
  ⟨fun _ _ ↦ le_rfl, Or.inl fun _ _ ↦ rfl⟩
theorem isLogSubharmonicOn_const {c : ℝ} (hc : 0 ≤ c) (Ω : Set E) :
    IsLogSubharmonicOn (fun _ ↦ c) Ω :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn _ Ω).2
    ⟨fun _ _ ↦ hc, isSubharmonicERealOn_const (erealLog_lt_top c) Ω⟩
theorem IsLogSubharmonicOn.isSubharmonicERealOn {u : E → ℝ} {Ω : Set E}
    (hu : IsLogSubharmonicOn u Ω) : IsSubharmonicERealOn (fun x ↦ (u x : EReal)) Ω :=
  (hu.isSubharmonicERealOn_erealLog.exp_mul zero_le_one).congr fun _ hx ↦ by
    simp only [EReal.coe_one, one_mul, exp_erealLog (hu.nonneg hx)]
theorem IsLogSubharmonicOn.upperSemicontinuousOn {u : E → ℝ} {Ω : Set E}
    (hu : IsLogSubharmonicOn u Ω) : UpperSemicontinuousOn u Ω := fun x hx b hb ↦ by
  filter_upwards [hu.isSubharmonicERealOn.upperSemicontinuousOn x hx (b : EReal)
    (EReal.coe_lt_coe_iff.2 hb)] with y hy; exact EReal.coe_lt_coe_iff.1 hy
theorem IsLogSubharmonicOn.rpow {u : E → ℝ} {Ω : Set E} (hu : IsLogSubharmonicOn u Ω)
    {p : ℝ} (hp : 0 < p) : IsLogSubharmonicOn (fun x ↦ u x ^ p) Ω :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn _ Ω).2 ⟨fun _ hx ↦ Real.rpow_nonneg (hu.nonneg hx) p,
    (hu.isSubharmonicERealOn_erealLog.const_mul hp.le).congr fun _ hx ↦
      (erealLog_rpow (hu.nonneg hx) hp).symm⟩
theorem IsLogSubharmonicOn.mul {u₁ u₂ : E → ℝ} {Ω : Set E} (hu₁ : IsLogSubharmonicOn u₁ Ω)
    (hu₂ : IsLogSubharmonicOn u₂ Ω) : IsLogSubharmonicOn (fun x ↦ u₁ x * u₂ x) Ω :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn _ Ω).2
    ⟨fun _ hx ↦ mul_nonneg (hu₁.nonneg hx) (hu₂.nonneg hx),
      (hu₁.isSubharmonicERealOn_erealLog.add hu₂.isSubharmonicERealOn_erealLog).congr fun _ hx ↦
        (erealLog_mul (hu₁.nonneg hx) (hu₂.nonneg hx)).symm⟩
theorem IsLogSubharmonicOn.const_mul {u : E → ℝ} {Ω : Set E} (hu : IsLogSubharmonicOn u Ω)
    {c : ℝ} (hc : 0 ≤ c) : IsLogSubharmonicOn (fun x ↦ c * u x) Ω :=
  (isLogSubharmonicOn_const hc Ω).mul hu

private lemma erealLog_harmonic_dominance_of_exp_inner [Nontrivial E] {u : E → ℝ} {Ω : Set E}
    (hu_nn : ∀ x ∈ Ω, 0 ≤ u x) (hu_usc : UpperSemicontinuousOn u Ω)
    (hexp : ∀ a : E, IsSubharmonicERealOn (fun x ↦ ((Real.exp ⟪a, x⟫_ℝ * u x : ℝ) : EReal)) Ω)
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω) {h : E → ℝ}
    (hhc : ContinuousOn h (closedBall x₀ r)) (hh : HarmonicOnNhd h (ball x₀ r))
    (hsphere : ∀ y ∈ sphere x₀ r, erealLog (u y) ≤ (h y : EReal)) :
    ∀ x ∈ ball x₀ r, erealLog (u x) ≤ (h x : EReal) := by
  by_contra! hcontra; obtain ⟨x, hx_ball, hlt⟩ := hcontra
  have hwx_pos : (0 : EReal) < erealLog (u x) - (h x : EReal) := EReal.sub_pos.2 hlt
  have hwx_lt : erealLog (u x) - (h x : EReal) < ⊤ := ereal_sub_coe_lt_top (erealLog_lt_top _) (h x)
  let wx : ℝ := (erealLog (u x) - (h x : EReal)).toReal; let ε : ℝ := wx / (2 * r ^ 2)
  have hε_pos : 0 < ε :=
    div_pos (EReal.toReal_pos hwx_pos hwx_lt.ne) (mul_pos two_pos (sq_pos_of_pos hr))
  let w : E → EReal :=
    fun y ↦ erealLog (u y) - (h y : EReal) + ((ε * (‖y - x₀‖ ^ 2 - r ^ 2) : ℝ) : EReal)
  have hw_usc : UpperSemicontinuousOn w (closedBall x₀ r) :=
    ((continuous_erealLog.comp_upperSemicontinuousOn (hu_usc.mono hball) fun _ _ h ↦
      erealLog_monotone h).add' (continuous_coe_real_ereal.comp_continuousOn
        hhc.neg).upperSemicontinuousOn fun _ _ ↦ EReal.continuousAt_add
          (.inl (erealLog_lt_top _).ne) (.inr (EReal.coe_ne_top _))).add'
      ((continuous_coe_real_ereal.comp (continuous_const.mul (((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2).sub
          continuous_const))).continuousOn).upperSemicontinuousOn fun _ _ ↦
        EReal.continuousAt_add (.inl (ereal_sub_coe_lt_top (erealLog_lt_top _) _).ne)
          (.inr (EReal.coe_ne_top _))
  obtain ⟨z, hz_cb, hz_max⟩ := hw_usc.exists_isMaxOn ⟨x, ball_subset_closedBall hx_ball⟩
    (isCompact_closedBall x₀ r)
  have hwx_val : 0 < w x := by
    have hx_eq := EReal.coe_toReal hwx_lt.ne (lt_trans (EReal.bot_lt_coe 0) hwx_pos).ne'
    have hlt_r2 : ‖x - x₀‖ ^ 2 < r ^ 2 := by
      simpa [mem_ball, dist_eq_norm, sq_lt_sq₀ (norm_nonneg _) hr.le] using hx_ball
    have heps : ε * r ^ 2 = wx / 2 := by dsimp [ε]; field_simp [hr.ne']
    change (0 : EReal) <
      erealLog (u x) - (h x : EReal) + ((ε * (‖x - x₀‖ ^ 2 - r ^ 2) : ℝ) : EReal)
    rw [← hx_eq, ← EReal.coe_add, EReal.coe_pos]; nlinarith [sq_nonneg ‖x - x₀‖]
  have hz_pos : 0 < w z :=
    hwx_val.trans_le (isMaxOn_iff.1 hz_max x (ball_subset_closedBall hx_ball))
  have hz_lt : w z < ⊤ := (EReal.add_ne_top (ereal_sub_coe_lt_top (erealLog_lt_top (u z))
    (h z)).ne (EReal.coe_ne_top _)).lt_top
  have hz_ball : z ∈ ball x₀ r := lt_of_le_of_ne (mem_closedBall.1 hz_cb) fun heq ↦ by
    have hfr : z ∈ sphere x₀ r := mem_sphere.2 heq
    have hwz : w z = erealLog (u z) - (h z : EReal) := by
      change erealLog (u z) - (h z : EReal) + ((ε * (‖z - x₀‖ ^ 2 - r ^ 2) : ℝ) : EReal) = _
      rw [show ε * (‖z - x₀‖ ^ 2 - r ^ 2) = 0 from by
        rw [mem_sphere_iff_norm.1 hfr, sub_self, mul_zero], EReal.coe_zero, add_zero]
    exact (hwz ▸ EReal.sub_nonpos.2 (hsphere z hfr)).not_gt hz_pos
  lift w z to ℝ using ⟨hz_lt.ne, (lt_trans (EReal.bot_lt_coe 0) hz_pos).ne'⟩ with m hm
  let H : E → ℝ := fun y ↦ h y - ε * (‖y - x₀‖ ^ 2 - r ^ 2)
  have hH_c2 : ContDiffOn ℝ 2 H (ball x₀ r) := hh.contDiffOn.sub (contDiff_const.mul
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).contDiffOn
  have hHz_eq : erealLog (u z) - (H z : EReal) = (m : EReal) := by
    have hm' : erealLog (u z) - (h z : EReal) + ((ε * (‖z - x₀‖ ^ 2 - r ^ 2) : ℝ) : EReal) =
        (m : EReal) := hm.symm
    cases hu_z : erealLog (u z) with
    | bot => rw [hu_z] at hm'; simp at hm'
    | coe rz => rw [hu_z, ← EReal.coe_sub rz (h z), ← EReal.coe_add, EReal.coe_eq_coe_iff] at hm'
                rw [← EReal.coe_sub rz (H z), EReal.coe_eq_coe_iff]; dsimp [H]; linarith
    | top => exact False.elim ((erealLog_lt_top (u z)).ne hu_z)
  have huz_pos : 0 < u z := by by_contra! hle; rw [erealLog_of_nonpos hle] at hHz_eq; simp at hHz_eq
  have h_ub : ∀ y ∈ closedBall x₀ r, u y ≤ Real.exp (m + H y) := fun y hy ↦ by
    rcases (hu_nn y (hball hy)).eq_or_lt with hu0 | hu_p; · rw [← hu0]; exact (Real.exp_pos _).le
    · have hwy' : erealLog (u y) - (h y : EReal) + ((ε * (‖y - x₀‖ ^ 2 - r ^ 2) : ℝ) : EReal) ≤
          (m : EReal) := hm ▸ isMaxOn_iff.1 hz_max y hy
      rw [erealLog_of_pos hu_p, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at hwy'
      exact (Real.log_le_iff_le_exp hu_p).1 (by dsimp [H]; linarith)
  have huz_eq : u z = Real.exp (m + H z) := by
    rw [← Real.exp_log huz_pos]; congr 1
    rw [erealLog_of_pos huz_pos, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hHz_eq; linarith
  let a : E := -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H z)
  let ψ : E → ℝ := fun y ↦ m + H y + ⟪a, y⟫_ℝ; let g : E → ℝ := fun y ↦ Real.exp (ψ y)
  have hvg_le : ∀ y ∈ closedBall x₀ r, Real.exp ⟪a, y⟫_ℝ * u y ≤ g y := fun y hy ↦
    (mul_le_mul_of_nonneg_left (h_ub y hy) (Real.exp_pos _).le).trans_eq
      (by dsimp [g, ψ]; rw [← Real.exp_add, add_comm ⟪a, y⟫_ℝ])
  have hvg_eq : Real.exp ⟪a, z⟫_ℝ * u z = g z := by
    rw [huz_eq]; dsimp [g, ψ]; rw [← Real.exp_add, add_comm ⟪a, z⟫_ℝ]
  have hψ_c2 : ContDiffOn ℝ 2 ψ (ball x₀ r) :=
    (contDiffOn_const.add hH_c2).add (innerSL ℝ a).contDiff.contDiffOn
  have hg_c2 : ContDiffOn ℝ 2 g (ball x₀ r) := Real.contDiff_exp.comp_contDiffOn hψ_c2
  have hψ_grad : fderiv ℝ ψ z = 0 := by
    have h1 := ((hH_c2.contDiffAt (isOpen_ball.mem_nhds hz_ball)).differentiableAt
      (by norm_num)).hasFDerivAt.const_add m
    rw [show ψ = (fun y ↦ m + H y) + (innerSL ℝ a : E → ℝ) from rfl,
      (h1.add (innerSL ℝ a).hasFDerivAt).fderiv]; ext y; simp [a]
  have hψ_Δ : Δ ψ z = -2 * ε * Module.finrank ℝ E := by
    have hh_at := hh z hz_ball
    have hq : ContDiffAt ℝ 2 (fun y : E ↦ ε * ‖y - x₀‖ ^ 2) z :=
      ((contDiff_const (c := ε)).mul
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).contDiffAt
    have hΔH : Δ H z = -2 * ε * Module.finrank ℝ E := by
      have hq_sub : ContDiffAt ℝ 2 (fun y : E ↦ ε * ‖y - x₀‖ ^ 2 - ε * r ^ 2) z :=
        hq.sub contDiffAt_const
      have hH_eq : H = h - fun y ↦ ε * ‖y - x₀‖ ^ 2 - ε * r ^ 2 :=
        funext fun _ ↦ by dsimp [H]; ring
      rw [hH_eq, hh_at.1.laplacian_sub hq_sub, hh_at.2.eq_of_nhds,
        show (fun y ↦ ε * ‖y - x₀‖ ^ 2 - ε * r ^ 2) =
          (fun y ↦ ε * ‖y - x₀‖ ^ 2) - fun _ ↦ ε * r ^ 2 from rfl,
        hq.laplacian_sub contDiffAt_const, laplacian_const_mul_norm_sq, laplacian_const]; simp
    have hmH := (contDiffAt_const (c := m)).add (hH_c2.contDiffAt (isOpen_ball.mem_nhds hz_ball))
    rw [show ψ = (fun y ↦ m + H y) + fun y ↦ (innerSL ℝ a) y from rfl,
      hmH.laplacian_add (innerSL ℝ a).contDiff.contDiffAt, laplacian_linear_eq_zero, add_zero,
      show (fun y ↦ m + H y) = (fun _ ↦ m) + H from rfl,
      (contDiffAt_const (c := m)).laplacian_add (hH_c2.contDiffAt (isOpen_ball.mem_nhds hz_ball)),
      laplacian_const, Pi.zero_apply, zero_add, hΔH]
  have hg_Δ_neg : Δ g z < 0 := by
    have hgrad0 : ‖gradient ψ z‖ ^ 2 = 0 := by
      rw [gradient, hψ_grad, map_zero, norm_zero, sq, mul_zero]
    rw [show g = Real.exp ∘ ψ from rfl, Real.contDiff_exp.contDiffAt.laplacian_comp
        (hψ_c2.contDiffAt (isOpen_ball.mem_nhds hz_ball)),
      Real.deriv_exp, Real.deriv_exp, hgrad0, mul_zero, zero_add, hψ_Δ]
    have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    nlinarith [mul_pos (Real.exp_pos (ψ z)) (mul_pos hε_pos hd_pos)]
  obtain ⟨ρ, hρ, hρ_ball, h_avg_lt⟩ := setAverage_ball_lt_of_laplacian_neg isOpen_ball hg_c2
    hz_ball hg_Δ_neg
  obtain ⟨yₘ, _, hyₘ⟩ := (hg_c2.continuousOn.mono hρ_ball).upperSemicontinuousOn.exists_isMaxOn
    ⟨z, mem_closedBall_self hρ.le⟩ (isCompact_closedBall z ρ)
  have hMg : ∀ y ∈ ball z ρ, g y ≤ g yₘ :=
    fun y hy ↦ isMaxOn_iff.1 hyₘ y (ball_subset_closedBall hy)
  have hdef_g := (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball fun y hy ↦
    EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2
      (hvg_le y (ball_subset_closedBall (hρ_ball (ball_subset_closedBall hy))))))) zero_le).trans
    ((hexp a).deficit_lintegral_le (hball (ball_subset_closedBall hz_ball)) hρ
      (hρ_ball.trans (ball_subset_closedBall.trans hball)) fun y hy ↦ EReal.coe_le_coe_iff.2
        ((hvg_le y (ball_subset_closedBall (hρ_ball (ball_subset_closedBall hy)))).trans
          (hMg y hy)))
  rw [ball_deficit_coe_eq_ofReal hρ (((hg_c2.continuousOn.mono hρ_ball).integrableOn_compact
        (isCompact_closedBall z ρ)).mono_set (ball_subset_closedBall (x := z) (ε := ρ))) hMg,
    hvg_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hMg z (mem_ball_self hρ)))] at hdef_g
  linarith

/-- **Hörmander Radó criterion.** -/
theorem isLogSubharmonicOn_iff_forall_exp_inner_subharmonic {u : E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) :
    IsLogSubharmonicOn u Ω ↔ (∀ x ∈ Ω, 0 ≤ u x) ∧ UpperSemicontinuousOn u Ω ∧
      ∀ a : E, IsSubharmonicERealOn (fun x ↦ ((Real.exp ⟪a, x⟫_ℝ * u x : ℝ) : EReal)) Ω := by
  constructor
  · intro hu; refine ⟨hu.1, hu.upperSemicontinuousOn, fun a ↦ ?_⟩
    have ha_harm : IsSubharmonicERealOn (fun x ↦ (⟪a, x⟫_ℝ : EReal)) Ω :=
      isSubharmonicERealOn_of_laplacian_nonneg (innerSL ℝ a).contDiff.contDiffOn fun x _ ↦ by
        rw [show (inner ℝ a : E → ℝ) = fun y ↦ (innerSL ℝ a) y from rfl, laplacian_linear_eq_zero]
    exact ((ha_harm.add hu.isSubharmonicERealOn_erealLog).exp_mul zero_le_one).congr fun x hx ↦ by
      rcases (hu.nonneg hx).eq_or_lt with hu0 | hu_p; · simp [← hu0]
      · dsimp only; rw [EReal.coe_one, one_mul, erealLog_of_pos hu_p, ← EReal.coe_add,
          EReal.exp_coe, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_add, Real.exp_log hu_p]
  · rintro ⟨hu_nn, hu_usc, hexp⟩
    refine (isLogSubharmonicOn_iff_isSubharmonicERealOn u Ω).2 ⟨hu_nn, ?_⟩
    rcases subsingleton_or_nontrivial E with _ | _
    · refine ⟨fun _ _ ↦ erealLog_lt_top _, fun x _ _ _ ↦ by
        filter_upwards [self_mem_nhdsWithin] with y _; rwa [Subsingleton.elim y x],
        fun x _ r hr _ M _ ↦ ?_⟩
      rw [setLIntegral_congr_fun measurableSet_ball (fun y _ ↦ by rw [Subsingleton.elim y x] :
          EqOn (fun y ↦ ((M : EReal) - erealLog (u y)).toENNReal)
            (fun _ ↦ ((M : EReal) - erealLog (u x)).toENNReal) (ball x r)),
        setLIntegral_const, mul_comm, mul_assoc,
        ENNReal.mul_inv_cancel (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne, mul_one]
    · rw [isSubharmonicERealOn_iff_harmonic_dominance hΩ]
      exact ⟨fun _ _ ↦ erealLog_lt_top _,
        continuous_erealLog.comp_upperSemicontinuousOn hu_usc fun _ _ h ↦ erealLog_monotone h,
        fun _ _ _ hr hball _ hhc hh hsphere ↦
          erealLog_harmonic_dominance_of_exp_inner hu_nn hu_usc hexp hr hball hhc hh hsphere⟩

/-- **Remark 2.6 (sums and finite sums of log-subharmonic functions).** -/
theorem IsLogSubharmonicOn.add {u₁ u₂ : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hu₁ : IsLogSubharmonicOn u₁ Ω) (hu₂ : IsLogSubharmonicOn u₂ Ω) :
    IsLogSubharmonicOn (fun x ↦ u₁ x + u₂ x) Ω := by
  rw [isLogSubharmonicOn_iff_forall_exp_inner_subharmonic hΩ] at hu₁ hu₂ ⊢
  exact ⟨fun x hx ↦ add_nonneg (hu₁.1 x hx) (hu₂.1 x hx), hu₁.2.1.add hu₂.2.1, fun a ↦
    ((hu₁.2.2 a).add (hu₂.2.2 a)).congr fun x _ ↦ by dsimp only; rw [← EReal.coe_add, mul_add]⟩

theorem IsLogSubharmonicOn.sum {ι : Type*} (s : Finset ι) {u : ι → E → ℝ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hu : ∀ i ∈ s, IsLogSubharmonicOn (u i) Ω) :
    IsLogSubharmonicOn (fun x ↦ ∑ i ∈ s, u i x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isLogSubharmonicOn_zero Ω
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, u i x) = fun x ↦ u a x + ∑ i ∈ s, u i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add hΩ
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- **Proposition 2.3 (log-subharmonic `iSup` and `sSup` versions).** -/
theorem isLogSubharmonicOn_iSup {ι : Sort*} {u : ι → E → ℝ} {Ω : Set E}
    (hu : ∀ i, IsLogSubharmonicOn (u i) Ω) (hbdd : ∀ x ∈ Ω, BddAbove (Set.range fun i ↦ u i x))
    (husc : UpperSemicontinuousOn (fun x ↦ ⨆ i, u i x) Ω) :
    IsLogSubharmonicOn (fun x ↦ ⨆ i, u i x) Ω := by
  refine (isLogSubharmonicOn_iff_isSubharmonicERealOn _ Ω).2 ⟨fun x hx ↦ ?_, ?_⟩
  · rcases isEmpty_or_nonempty ι with _ | _; · simp
    exact ((hu (Classical.arbitrary ι)).nonneg hx).trans (le_ciSup (hbdd x hx) _)
  · rcases isEmpty_or_nonempty ι with _ | _
    · exact (isSubharmonicERealOn_bot Ω).congr fun _ _ ↦ by simp
    · have heq : EqOn (fun x ↦ ⨆ i, erealLog (u i x)) (fun x ↦ erealLog (⨆ i, u i x)) Ω :=
        fun x hx ↦ le_antisymm (iSup_le fun i ↦ erealLog_monotone (le_ciSup (hbdd x hx) i)) (by
          dsimp only; by_cases hpos : 0 < ⨆ i, u i x
          · rw [erealLog_of_pos hpos]; by_contra! hlt
            obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hlt
            obtain ⟨i, hi⟩ := (lt_ciSup_iff (hbdd x hx)).1
              ((Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 hc2)).trans_eq (Real.exp_log hpos))
            have hc_lt : (c : EReal) < erealLog (u i x) := by
              rw [erealLog_of_pos (lt_trans (Real.exp_pos c) hi), EReal.coe_lt_coe_iff]
              exact (Real.log_exp c).symm.trans_lt (Real.log_lt_log (Real.exp_pos c) hi)
            exact (hc_lt.trans_le (le_iSup (fun j ↦ erealLog (u j x)) i)).not_gt hc1
          · rw [erealLog_of_nonpos (not_lt.1 hpos)]; exact bot_le)
      refine (isSubharmonicERealOn_iSup (fun i ↦ (hu i).isSubharmonicERealOn_erealLog)
        (fun x hx ↦ ?_) fun x hx b hb ↦ by
          have hx_eq : (⨆ i, erealLog (u i x)) = erealLog (⨆ i, u i x) := heq hx
          filter_upwards [(continuous_erealLog.comp_upperSemicontinuousOn husc
            fun _ _ h ↦ erealLog_monotone h) x hx b
              (by dsimp only [Function.comp_apply]; rwa [← hx_eq]),
            self_mem_nhdsWithin] with y hy hyΩ
          have hy_eq : (⨆ i, erealLog (u i y)) = erealLog (⨆ i, u i y) := heq hyΩ
          dsimp only [Function.comp_apply] at hy; rwa [hy_eq]).congr heq
      have hx' := heq hx; dsimp only at hx'; rw [hx']; exact erealLog_lt_top _

theorem isLogSubharmonicOn_sSup {F : Set (E → ℝ)} {Ω : Set E}
    (hF : ∀ u ∈ F, IsLogSubharmonicOn u Ω) (hbdd : ∀ x ∈ Ω, BddAbove ((fun u : E → ℝ ↦ u x) '' F))
    (husc : UpperSemicontinuousOn (fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' F)) Ω) :
    IsLogSubharmonicOn (fun x ↦ sSup ((fun u : E → ℝ ↦ u x) '' F)) Ω := by
  have heq : ∀ x, sSup ((fun u : E → ℝ ↦ u x) '' F) = ⨆ u : F, (u : E → ℝ) x :=
    fun x ↦ by rw [Set.image_eq_range, sSup_range]
  simp_rw [heq] at husc ⊢
  exact isLogSubharmonicOn_iSup (fun u ↦ hF u.1 u.2)
    (fun x hx ↦ by simpa [Set.image_eq_range] using hbdd x hx) husc

/-- `z ↦ ‖f z‖` and `‖f z‖ ^ p` are log-subharmonic for scalar/vector holomorphic functions. -/
theorem isLogSubharmonicOn_norm_holomorphic {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) : IsLogSubharmonicOn (fun z ↦ ‖f z‖) Ω :=
  (isLogSubharmonicOn_iff_isSubharmonicERealOn _ Ω).2 ⟨fun _ _ ↦ norm_nonneg _,
    ((isSubharmonicERealOn_iff_isPlurisubharmonicOn hΩ).2
      (Complex.isPlurisubharmonicOn_log_ofReal_norm hΩ hf)).congr fun z _ ↦
        (erealLog_eq_ennrealLog ‖f z‖).symm⟩

theorem isLogSubharmonicOn_norm_rpow_holomorphic {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {p : ℝ} (hp : 0 < p) :
    IsLogSubharmonicOn (fun z ↦ ‖f z‖ ^ p) Ω := (isLogSubharmonicOn_norm_holomorphic hΩ hf).rpow hp

theorem isLogSubharmonicOn_norm_holomorphic_vec {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {f : ℂ → G} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) : IsLogSubharmonicOn (fun z ↦ ‖f z‖) Ω := by
  let b := stdOrthonormalBasis ℂ G
  have hsq : IsLogSubharmonicOn (fun z ↦ ∑ i, ‖⟪b i, f z⟫_ℂ‖ ^ (2 : ℝ)) Ω :=
    IsLogSubharmonicOn.sum Finset.univ hΩ fun i _ ↦ isLogSubharmonicOn_norm_rpow_holomorphic hΩ
      ((innerSL ℂ (b i)).differentiable.comp_differentiableOn hf) (by norm_num)
  exact (hsq.rpow (by norm_num : (0 : ℝ) < 1 / 2)).congr fun z _ ↦ by
    dsimp only; rw [show ∑ i, ‖⟪b i, f z⟫_ℂ‖ ^ (2 : ℝ) = ‖f z‖ ^ 2 from by
      simp_rw [Real.rpow_two]; exact b.sum_sq_norm_inner_right (f z),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem isLogSubharmonicOn_norm_rpow_holomorphic_vec {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {f : ℂ → G} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {p : ℝ} (hp : 0 < p) :
    IsLogSubharmonicOn (fun z ↦ ‖f z‖ ^ p) Ω :=
  (isLogSubharmonicOn_norm_holomorphic_vec hΩ hf).rpow hp

end LogSubharmonic
end Papers.arxiv_1105_4374
end
