module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5480.IntervalApproximation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic `W^{1,2}` Regularity and Nodal `P₁` Interpolation Stability

This module formalizes periodic `C⁰(ℝ) ∩ W^{1,2}_{loc}(ℝ)` functions, periodic nodal piecewise-
affine (`P₁`) interpolation on strictly monotone periodic partitions, exact trapezoidal quadrature
and piecewise-constant `L²` derivative identities on periodic meshes, and the `L²` derivative
stability estimate of Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum
Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Section 2.2 Eq. (2.12) and Appendix B
Lemma 11).

## Main declarations

* `periodicWrap`: periodic wrapping of `ℝ` into `[a, a + P)` with period `P`.
* `integral_subdivision_eq_sum`: additive decomposition of an interval integral across a finite
  partition.
* `IsH1Periodic`, `isH1Periodic_of_period_interval`, `isH1Periodic_of_periodic_piecewiseAffine`:
  `(b - a)`-periodic `C⁰(ℝ) ∩ W^{1,2}_{loc}(ℝ)` regularity predicate and constructors.
* `periodicCellIndex`, `periodicP1ShiftInterp`, `periodicP1ShiftDeriv`: periodic nodal `P₁`
  interpolant shifted by an additive constant `C` and its piecewise-constant weak derivative.
* `integral_periodicP1ShiftInterp_eq_sum`, `integral_periodicP1ShiftDeriv_sq_eq_sum`: exact
  trapezoidal integral formula and discrete `ℓ²` slope-norm identity (Eq. (2.12)) for periodic `P₁`
  interpolants.
* `integral_periodicP1ShiftDeriv_sq_le`, `sqrt_integral_periodicP1ShiftDeriv_sq_le`: `L²` derivative
  stability of periodic nodal `P₁` interpolation (Lemma 11).

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`):
  * Section 2.2, Eq. (2.12) (line 467): `integral_periodicP1ShiftDeriv_sq_eq_sum`.
  * Appendix B, Lemma 11 (lines 2373–2421): `periodicP1ShiftInterp`, `periodicP1ShiftDeriv`,
    `isH1Periodic_periodicP1ShiftInterp`, `integral_periodicP1ShiftDeriv_sq_le`,
    `sqrt_integral_periodicP1ShiftDeriv_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Interval Topology

/-! ### 0. Periodic Coordinate Wrapping -/

/-- Periodic wrapping of `ℝ` into `[a, a + P)` with period `P`. -/
def periodicWrap (a P x : ℝ) : ℝ :=
  x - (⌊(x - a) / P⌋ : ℝ) * P

/-- Definitional unfolding of `periodicWrap`. -/
theorem periodicWrap_def (a P x : ℝ) :
    periodicWrap a P x = x - (⌊(x - a) / P⌋ : ℝ) * P := by rfl

@[simp]
theorem periodicWrap_apply (a P x : ℝ) :
    periodicWrap a P x = x - (⌊(x - a) / P⌋ : ℝ) * P := by rfl

/-- Shifting by the period `P` leaves `periodicWrap a P` invariant whenever `P ≠ 0`. -/
theorem periodic_periodicWrap {a P : ℝ} (hP : P ≠ 0) :
    Function.Periodic (periodicWrap a P) P := by
  intro x
  simp only [periodicWrap_apply]
  have hdiv : (x + P - a) / P = (x - a) / P + 1 := by
    field_simp [hP]
    ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

/-- For `P > 0`, `periodicWrap a P x` lies in `[a, a + P)` for every `x ∈ ℝ`. -/
theorem periodicWrap_mem_Ico (a : ℝ) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    periodicWrap a P x ∈ Ico a (a + P) := by
  simp only [periodicWrap_apply, mem_Ico]
  have h1 : (⌊(x - a) / P⌋ : ℝ) ≤ (x - a) / P := Int.floor_le _
  have h2 : (x - a) / P < (⌊(x - a) / P⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 : (⌊(x - a) / P⌋ : ℝ) * P ≤ x - a := by
    simpa [div_mul_cancel₀ _ hP.ne'] using mul_le_mul_of_nonneg_right h1 hP.le
  have hm2 : x - a < ((⌊(x - a) / P⌋ : ℝ) + 1) * P := by
    simpa [div_mul_cancel₀ _ hP.ne'] using mul_lt_mul_of_pos_right h2 hP
  exact ⟨by linarith, by linarith⟩

/-- On `[a, a + P)`, `periodicWrap a P` is the identity map. -/
theorem periodicWrap_eq_self {a P x : ℝ} (hP : 0 < P) (hx : x ∈ Ico a (a + P)) :
    periodicWrap a P x = x := by
  simp only [periodicWrap_apply]
  have hfl : ⌊(x - a) / P⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by rw [Int.cast_zero]; exact div_nonneg (sub_nonneg.2 hx.1) hP.le,
      by rw [Int.cast_zero, zero_add, div_lt_one hP]; linarith [hx.2]⟩
  simp [hfl]

/-- Evaluating `periodicWrap a P` at `a + P` wraps back to `a`. -/
theorem periodicWrap_add_period_eq {a P : ℝ} (hP : 0 < P) :
    periodicWrap a P (a + P) = a := by
  rw [periodic_periodicWrap hP.ne' a, periodicWrap_eq_self hP ⟨le_rfl, by linarith⟩]

/-! ### 1. Subdivision Integral Decomposition & Periodic `W^{1,2}` (`IsH1Periodic`) -/

/-- Decomposition of an interval integral across adjacent nodes `y : Fin (N + 2) → ℝ`. -/
theorem integral_subdivision_eq_sum {N : ℕ} {y : Fin (N + 2) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ k : Fin (N + 1), IntervalIntegrable f volume (y k.castSucc) (y k.succ)) :
    (∫ t in y 0..y (Fin.last (N + 1)), f t) =
      ∑ k : Fin (N + 1), ∫ t in y k.castSucc..y k.succ, f t := by
  let a : ℕ → ℝ := fun k ↦ if h : k < N + 2 then y ⟨k, h⟩ else y (Fin.last (N + 1))
  have ha : ∀ k (hk : k < N + 2), a k = y ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := f) (n := N + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact hf ⟨k, hk⟩
  rw [ha 0 (by omega), ha (N + 1) (by omega)] at hsum
  change (∫ t in y ⟨0, by omega⟩..y ⟨N + 1, by omega⟩, f t) = _
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [ha e.val (by omega), ha (e.val + 1) (by omega)]
    rfl

/-- Genuine `(b - a)`-periodic `C⁰(ℝ) ∩ W^{1,2}_{loc}(ℝ)` predicate pairing `v : ℝ → ℝ` with its
weak derivative `v' : ℝ → ℝ` on period `[a, b]` (`a < b`): both `v` and `v'` are `(b - a)`-periodic
and `IsH1OnInterval c d v v'` holds on every bounded interval `[c, d]` (`c ≤ d`). -/
structure IsH1Periodic (a b : ℝ) (v v' : ℝ → ℝ) : Prop where
  /-- Non-degeneracy of the fundamental period `[a, b]`. -/
  lt : a < b
  /-- Periodicity of `v` with period `b - a`. -/
  periodic : Function.Periodic v (b - a)
  /-- Periodicity of `v'` with period `b - a`. -/
  periodic_deriv : Function.Periodic v' (b - a)
  /-- Bounded-interval `W^{1,2}` regularity on every closed interval `[c, d]` with `c ≤ d`. -/
  isH1OnInterval : ∀ ⦃c d : ℝ⦄, c ≤ d → IsH1OnInterval c d v v'

/-- Definitional characterization of `IsH1Periodic`. -/
theorem isH1Periodic_def (a b : ℝ) (v v' : ℝ → ℝ) :
    IsH1Periodic a b v v' ↔
      a < b ∧ Function.Periodic v (b - a) ∧ Function.Periodic v' (b - a) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → IsH1OnInterval c d v v' := by
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp]
theorem isH1Periodic_iff {a b : ℝ} {v v' : ℝ → ℝ} :
    IsH1Periodic a b v v' ↔
      a < b ∧ Function.Periodic v (b - a) ∧ Function.Periodic v' (b - a) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → IsH1OnInterval c d v v' := by
  exact isH1Periodic_def a b v v'

/-- Global continuity of `v` on `ℝ` from `IsH1Periodic a b v v'`. -/
theorem IsH1Periodic.continuous {a b : ℝ} {v v' : ℝ → ℝ} (hv : IsH1Periodic a b v v') :
    Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (hv.isH1OnInterval (by linarith : x - 1 ≤ x + 1)).continuousOn.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

/-- Shifting `v` by an additive constant `C` preserves `IsH1Periodic` with the same weak
derivative `v'`. -/
theorem IsH1Periodic.add_const {a b : ℝ} {v v' : ℝ → ℝ}
    (hv : IsH1Periodic a b v v') (C : ℝ) :
    IsH1Periodic a b (fun x ↦ v x + C) v' :=
  ⟨hv.lt, fun x ↦ by simp [hv.periodic x], hv.periodic_deriv,
    fun _ _ hcd ↦ (hv.isH1OnInterval hcd).add_const C⟩

/-- Periodic integral shift identity: for any `(b - a)`-periodic function `f : ℝ → ℝ` and any base
point `x₀ : ℝ`, `∫ t in a..b, f t = ∫ t in x₀..(x₀ + (b - a)), f t`. -/
theorem intervalIntegral_periodic_eq_shift {a b : ℝ} {f : ℝ → ℝ}
    (hf : Function.Periodic f (b - a)) (x₀ : ℝ) :
    (∫ t in a..b, f t) = ∫ t in x₀..(x₀ + (b - a)), f t := by
  have h := hf.intervalIntegral_add_eq a x₀
  have hab : a + (b - a) = b := by ring
  rwa [hab] at h

private lemma isH1OnInterval_shift_int_mul {c d P : ℝ} {v v' : ℝ → ℝ}
    (hper : Function.Periodic v P) (hper' : Function.Periodic v' P) (m : ℤ)
    (h : IsH1OnInterval c d v v') :
    IsH1OnInterval (c + m * P) (d + m * P) v v' := by
  have hv_shift : ∀ t, v (t - m * P) = v t := fun t ↦ by
    have hs := hper.int_mul m (t - m * P)
    have harg : t - m * P + m * P = t := by ring
    simpa [harg] using hs.symm
  have hv'_shift : ∀ t, v' (t - m * P) = v' t := fun t ↦ by
    have hs := hper'.int_mul m (t - m * P)
    have harg : t - m * P + m * P = t := by ring
    simpa [harg] using hs.symm
  have hcont : ContinuousOn v (Icc (c + m * P) (d + m * P)) := by
    have hc : ContinuousOn (fun t ↦ v (t - m * P)) (Icc (c + m * P) (d + m * P)) :=
      h.continuousOn.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hc.congr fun t _ ↦ (hv_shift t).symm
  have hlp : MemLp v' 2 (volume.restrict (Ioo (c + m * P) (d + m * P))) := by
    have hm0 := h.memLp
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - m * P)
        (volume.restrict (Ioo (c + m * P) (d + m * P))) (volume.restrict (Ioo c d)) := by
      have hm_fun : Measurable (fun t : ℝ ↦ t - m * P) := by fun_prop
      refine ⟨hm_fun, ?_⟩
      have hmp_global : MeasurePreserving (fun t : ℝ ↦ t - m * P) volume volume :=
        measurePreserving_sub_right volume (m * P)
      ext s hs
      rw [Measure.map_apply hm_fun hs, Measure.restrict_apply (hm_fun hs),
        Measure.restrict_apply hs]
      have hset : (fun t : ℝ ↦ t - m * P) ⁻¹' s ∩ Ioo (c + m * P) (d + m * P) =
          (fun t : ℝ ↦ t - m * P) ⁻¹' (s ∩ Ioo c d) := by
        ext t
        simp only [mem_inter_iff, mem_preimage, mem_Ioo]
        constructor
        · rintro ⟨hs_t, ht1, ht2⟩
          exact ⟨hs_t, by linarith, by linarith⟩
        · rintro ⟨hs_t, ht1, ht2⟩
          exact ⟨hs_t, by linarith, by linarith⟩
      rw [hset, hmp_global.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet]
    exact (hm0.comp_measurePreserving hmp).ae_eq (Eventually.of_forall hv'_shift)
  refine ⟨hcont, hlp, fun x y hx hy ↦ ?_⟩
  have hx' : x - m * P ∈ Icc c d := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - m * P ∈ Icc c d := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hftc := h.sub_eq_integral hx' hy'
  rw [hv_shift x, hv_shift y] at hftc
  rw [hftc, ← intervalIntegral.integral_comp_sub_right v' (m * P)]
  exact intervalIntegral.integral_congr fun t _ ↦ hv'_shift t

private lemma isH1OnInterval_trans {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {v v' : ℝ → ℝ}
    (h1 : IsH1OnInterval a b v v') (h2 : IsH1OnInterval b c v v') :
    IsH1OnInterval a c v v' := by
  have hcont : ContinuousOn v (Icc a c) := by
    have hu : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc hab hbc
    rw [← hu]
    exact h1.continuousOn.union_of_isClosed h2.continuousOn isClosed_Icc isClosed_Icc
  have hlp : MemLp v' 2 (volume.restrict (Ioo a c)) := by
    have hsub : Ioo a c ⊆ Ioc a b ∪ Ioc b c := by
      rw [Ioc_union_Ioc_eq_Ioc hab hbc]
      exact Ioo_subset_Ioc_self
    have h1' : MemLp v' 2 (volume.restrict (Ioc a b)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact h1.memLp
    have h2' : MemLp v' 2 (volume.restrict (Ioc b c)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact h2.memLp
    have hu : MemLp v' 2 (volume.restrict (Ioc a b ∪ Ioc b c)) := by
      have hm := (h1'.aestronglyMeasurable.add_measure h2'.aestronglyMeasurable).mono_measure
        (Measure.restrict_union_le _ _)
      exact (memLp_two_iff_integrable_sq hm).2
        (IntegrableOn.union ((memLp_two_iff_integrable_sq h1'.aestronglyMeasurable).1 h1')
          ((memLp_two_iff_integrable_sq h2'.aestronglyMeasurable).1 h2'))
    exact hu.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hftc_from_a : ∀ z ∈ Icc a c, v z - v a = ∫ t in a..z, v' t := fun z hz ↦ by
    rcases le_or_gt z b with hzb | hbz
    · exact h1.sub_eq_integral ⟨le_rfl, hab⟩ ⟨hz.1, hzb⟩
    · have h_ab := h1.sub_eq_integral ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      have h_bz := h2.sub_eq_integral ⟨le_rfl, hbc⟩ ⟨hbz.le, hz.2⟩
      have hint_ab := h1.intervalIntegrable hab
      have hint_bz := (h2.mono le_rfl hz.2).intervalIntegrable hbz.le
      rw [← integral_add_adjacent_intervals hint_ab hint_bz, ← h_ab, ← h_bz]
      ring
  refine ⟨hcont, hlp, fun x y hx hy ↦ ?_⟩
  have hx0 := hftc_from_a x hx
  have hy0 := hftc_from_a y hy
  have hint_ac : IntervalIntegrable v' volume a c := by
    have : IsFiniteMeasure (volume.restrict (Ioo a c)) := ⟨by simp⟩
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab.trans hbc)).2
      (hlp.integrable one_le_two)
  have hint_ax : IntervalIntegrable v' volume a x := by
    refine hint_ac.mono_set ?_
    rw [uIcc_of_le hx.1, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc_right hx.2
  have hint_ay : IntervalIntegrable v' volume a y := by
    refine hint_ac.mono_set ?_
    rw [uIcc_of_le hy.1, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc_right hy.2
  rw [← integral_interval_sub_left hint_ay hint_ax]
  linarith

/-- Constructor for `IsH1Periodic`: if `a < b`, `v` and `v'` are `(b - a)`-periodic, and
`IsH1OnInterval x₀ (x₀ + (b - a)) v v'` holds on a single fundamental period `[x₀, x₀ + (b - a)]`,
then `IsH1Periodic a b v v'` holds globally on all bounded intervals. -/
theorem isH1Periodic_of_period_interval {a b : ℝ} (hab : a < b) {v v' : ℝ → ℝ}
    (hper : Function.Periodic v (b - a)) (hper' : Function.Periodic v' (b - a))
    (x₀ : ℝ) (hfund : IsH1OnInterval x₀ (x₀ + (b - a)) v v') :
    IsH1Periodic a b v v' := by
  let P : ℝ := b - a
  have hP : 0 < P := sub_pos.mpr hab
  have hblock : ∀ (k : ℤ) (n : ℕ),
      IsH1OnInterval (x₀ + k * P) (x₀ + (k + n : ℤ) * P) v v' := by
    intro k n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      refine ⟨by rw [Icc_self]; exact continuousOn_singleton v _, by simp, fun x y hx hy ↦ ?_⟩
      have hx_eq : x = x₀ + k * P := le_antisymm hx.2 hx.1
      have hy_eq : y = x₀ + k * P := le_antisymm hy.2 hy.1
      rw [hx_eq, hy_eq, sub_self, integral_same]
    | succ n ih =>
      have hnext : IsH1OnInterval (x₀ + (k + n : ℤ) * P) (x₀ + (k + (n + 1 : ℕ) : ℤ) * P) v v' := by
        have hs := isH1OnInterval_shift_int_mul hper hper' (k + n) hfund
        have h1 : x₀ + (b - a) + ((k + n : ℤ) : ℝ) * (b - a) =
            x₀ + ((k + (n + 1 : ℕ) : ℤ) : ℝ) * P := by
          dsimp only [P]
          push_cast
          ring
        have h0 : x₀ + ((k + n : ℤ) : ℝ) * (b - a) = x₀ + ((k + n : ℤ) : ℝ) * P := rfl
        rwa [h0, h1] at hs
      have hle1 : x₀ + (k : ℝ) * P ≤ x₀ + ((k + n : ℤ) : ℝ) * P := by
        have : (0 : ℝ) ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP.le
        push_cast; linarith
      have hle2 : x₀ + ((k + n : ℤ) : ℝ) * P ≤ x₀ + ((k + (n + 1 : ℕ) : ℤ) * P) := by
        push_cast; linarith
      exact isH1OnInterval_trans hle1 hle2 ih hnext
  refine ⟨hab, hper, hper', fun c d hcd ↦ ?_⟩
  let k : ℤ := ⌊(c - x₀) / P⌋
  have hk_le : x₀ + k * P ≤ c := by
    have h1 : (k : ℝ) ≤ (c - x₀) / P := Int.floor_le _
    have hm : (k : ℝ) * P ≤ c - x₀ := by
      simpa [div_mul_cancel₀ _ hP.ne'] using mul_le_mul_of_nonneg_right h1 hP.le
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((d - (x₀ + k * P)) / P)
  have hd_le : d ≤ x₀ + (k + n : ℤ) * P := by
    have hm : d - (x₀ + k * P) ≤ (n : ℝ) * P := by
      simpa [div_mul_cancel₀ _ hP.ne'] using mul_le_mul_of_nonneg_right hn hP.le
    push_cast
    linarith
  exact (hblock k n).mono hk_le hd_le

/-! ### 2. Periodic Nodal `P₁` Interpolation -/

/-- Unique cell index `k : Fin (n + 1)` locating the wrapped point
`periodicWrap (x 0) (b - a) t ∈ [x 0, x 0 + (b - a))` inside the half-open mesh
cell `[x k.castSucc, x k.succ)` for `a < b`, `StrictMono x`, and
`x (Fin.last (n + 1)) = x 0 + (b - a)` (defaulting to `0` when `b ≤ a`). -/
def periodicCellIndex {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (t : ℝ) : Fin (n + 1) :=
  if hab : a < b then
    let hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
      isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
    let hw : periodicWrap (x 0) (b - a) t ∈ Ico (x 0) (x 0 + (b - a)) :=
      periodicWrap_mem_Ico (x 0) (sub_pos.mpr hab) t
    (hs.isIntervalSubdivision.existsUnique_mem_Ico hw).choose
  else 0

/-- Specification of `periodicCellIndex`: when `a < b`, the wrapped coordinate lies in the half-open
subinterval `[x k.castSucc, x k.succ)` for `k = periodicCellIndex a b x hx hper t`. -/
theorem periodicWrap_mem_Ico_periodicCellIndex {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (t : ℝ) :
    periodicWrap (x 0) (b - a) t ∈
      Ico (x (periodicCellIndex a b x hx hper t).castSucc)
        (x (periodicCellIndex a b x hx hper t).succ) := by
  dsimp only [periodicCellIndex]
  rw [dite_eq_left hab]
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  exact (hs.isIntervalSubdivision.existsUnique_mem_Ico
    (periodicWrap_mem_Ico (x 0) (sub_pos.mpr hab) t)).choose_spec.1

/-- Uniqueness characterization of `periodicCellIndex`: if the wrapped coordinate belongs to
`[x k.castSucc, x k.succ)` and `a < b`, then `periodicCellIndex a b x hx hper t = k`. -/
theorem periodicCellIndex_eq_of_periodicWrap_mem_Ico {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {t : ℝ} {k : Fin (n + 1)}
    (ht : periodicWrap (x 0) (b - a) t ∈ Ico (x k.castSucc) (x k.succ)) :
    periodicCellIndex a b x hx hper t = k := by
  have hmem := periodicWrap_mem_Ico_periodicCellIndex hab x hx hper t
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  have hex := hs.isIntervalSubdivision.existsUnique_mem_Ico
    (periodicWrap_mem_Ico (x 0) (sub_pos.mpr hab) t)
  exact hex.unique hmem ht

/-- Periodic invariance of `periodicCellIndex` under shifting by `b - a` (`a < b`). -/
theorem periodic_periodicCellIndex {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) :
    Function.Periodic (periodicCellIndex a b x hx hper) (b - a) := by
  intro t
  have hP : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine periodicCellIndex_eq_of_periodicWrap_mem_Ico hab hx hper ?_
  rw [periodic_periodicWrap hP t]
  exact periodicWrap_mem_Ico_periodicCellIndex hab x hx hper t

/-- Genuine `(b - a)`-periodic continuous piecewise-affine (`P₁`) nodal interpolant of `v` shifted
by constant `C`: on each cell `[x k.castSucc, x k.succ]` of `[x 0, x 0 + (b - a))`, it interpolates
`t ↦ v t + C` affinely between `x k.castSucc` and `x k.succ`, and extends periodically with period
`b - a` across `ℝ`. -/
def periodicP1ShiftInterp {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ) (t : ℝ) : ℝ :=
  let w := periodicWrap (x 0) (b - a) t
  let k := periodicCellIndex a b x hx hper t
  endpointAffineInterp (x k.castSucc) (x k.succ) v w + C

/-- Definitional unfolding of `periodicP1ShiftInterp`. -/
theorem periodicP1ShiftInterp_def {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ) (t : ℝ) :
    periodicP1ShiftInterp a b x hx hper v C t =
      endpointAffineInterp
        (x (periodicCellIndex a b x hx hper t).castSucc)
        (x (periodicCellIndex a b x hx hper t).succ)
        v (periodicWrap (x 0) (b - a) t) + C := by rfl

@[simp]
theorem periodicP1ShiftInterp_apply {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ) (t : ℝ) :
    periodicP1ShiftInterp a b x hx hper v C t =
      endpointAffineInterp
        (x (periodicCellIndex a b x hx hper t).castSucc)
        (x (periodicCellIndex a b x hx hper t).succ)
        v (periodicWrap (x 0) (b - a) t) + C := by rfl

/-- Piecewise-constant `(b - a)`-periodic weak derivative of `periodicP1ShiftInterp`: on each
half-open cell `[x k.castSucc, x k.succ)` of `[x 0, x 0 + (b - a))`, it takes the constant slope
`(v (x k.succ) - v (x k.castSucc)) / (x k.succ - x k.castSucc)`. -/
def periodicP1ShiftDeriv {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  let k := periodicCellIndex a b x hx hper t
  endpointSlope (x k.castSucc) (x k.succ) v

/-- Definitional unfolding of `periodicP1ShiftDeriv`. -/
theorem periodicP1ShiftDeriv_def {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (t : ℝ) :
    periodicP1ShiftDeriv a b x hx hper v t =
      endpointSlope
        (x (periodicCellIndex a b x hx hper t).castSucc)
        (x (periodicCellIndex a b x hx hper t).succ) v := by rfl

@[simp]
theorem periodicP1ShiftDeriv_apply {n : ℕ} (a b : ℝ) (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (t : ℝ) :
    periodicP1ShiftDeriv a b x hx hper v t =
      endpointSlope
        (x (periodicCellIndex a b x hx hper t).castSucc)
        (x (periodicCellIndex a b x hx hper t).succ) v := by rfl

/-- `(b - a)`-periodicity of `periodicP1ShiftInterp` (`a < b`). -/
theorem periodic_periodicP1ShiftInterp {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ) :
    Function.Periodic (periodicP1ShiftInterp a b x hx hper v C) (b - a) := by
  intro t
  have hP : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [periodicP1ShiftInterp_def, periodicP1ShiftInterp_def,
    periodic_periodicCellIndex hab x hx hper t,
    periodic_periodicWrap hP t]

/-- `(b - a)`-periodicity of `periodicP1ShiftDeriv` (`a < b`). -/
theorem periodic_periodicP1ShiftDeriv {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) :
    Function.Periodic (periodicP1ShiftDeriv a b x hx hper v) (b - a) := by
  intro t
  rw [periodicP1ShiftDeriv_def, periodicP1ShiftDeriv_def,
    periodic_periodicCellIndex hab x hx hper t]

/-- On each half-open cell `[x k.castSucc, x k.succ)`, `periodicP1ShiftInterp` agrees with
`t ↦ endpointAffineInterp (x k.castSucc) (x k.succ) v t + C`. -/
theorem periodicP1ShiftInterp_eq_on_Ico {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ)
    (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Ico (x k.castSucc) (x k.succ)) :
    periodicP1ShiftInterp a b x hx hper v C t =
      endpointAffineInterp (x k.castSucc) (x k.succ) v t + C := by
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  have htIco : t ∈ Ico (x 0) (x 0 + (b - a)) := by
    rw [← hs.isIntervalSubdivision.iUnion_Ico_castSucc_succ]
    exact mem_iUnion.mpr ⟨k, ht⟩
  have hw : periodicWrap (x 0) (b - a) t = t :=
    periodicWrap_eq_self (sub_pos.mpr hab) htIco
  have hk : periodicCellIndex a b x hx hper t = k := by
    refine periodicCellIndex_eq_of_periodicWrap_mem_Ico hab hx hper ?_
    rwa [hw]
  rw [periodicP1ShiftInterp_def, hw, hk]

/-- On each half-open cell `[x k.castSucc, x k.succ)`, `periodicP1ShiftDeriv` equals the constant
cell slope `endpointSlope (x k.castSucc) (x k.succ) v`. -/
theorem periodicP1ShiftDeriv_eq_on_Ico {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ)
    (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Ico (x k.castSucc) (x k.succ)) :
    periodicP1ShiftDeriv a b x hx hper v t =
      endpointSlope (x k.castSucc) (x k.succ) v := by
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  have htIco : t ∈ Ico (x 0) (x 0 + (b - a)) := by
    rw [← hs.isIntervalSubdivision.iUnion_Ico_castSucc_succ]
    exact mem_iUnion.mpr ⟨k, ht⟩
  have hw : periodicWrap (x 0) (b - a) t = t :=
    periodicWrap_eq_self (sub_pos.mpr hab) htIco
  have hk : periodicCellIndex a b x hx hper t = k := by
    refine periodicCellIndex_eq_of_periodicWrap_mem_Ico hab hx hper ?_
    rwa [hw]
  rw [periodicP1ShiftDeriv_def, hk]

/-- Nodal interpolation property: when `v` is `(b - a)`-periodic (`a < b`),
`periodicP1ShiftInterp a b x hx hper v C (x j) = v (x j) + C` at every node `j : Fin (n + 2)`
(including both endpoints `x 0` and `x (Fin.last (n + 1))`). -/
theorem periodicP1ShiftInterp_node {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (b - a)) (C : ℝ) (j : Fin (n + 2)) :
    periodicP1ShiftInterp a b x hx hper v C (x j) = v (x j) + C := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · rw [hper, periodic_periodicP1ShiftInterp hab x hx hper v C (x 0), hv_per (x 0)]
    have hlt0 : (0 : Fin (n + 1)).castSucc < (0 : Fin (n + 1)).succ := Fin.castSucc_lt_succ
    have h0 : x (0 : Fin (n + 1)).castSucc ∈
        Ico (x (0 : Fin (n + 1)).castSucc) (x (0 : Fin (n + 1)).succ) :=
      ⟨le_rfl, hx hlt0⟩
    have heq := periodicP1ShiftInterp_eq_on_Ico hab hx hper v C 0 h0
    simpa using heq
  · have hk : x k.castSucc ∈ Ico (x k.castSucc) (x k.succ) :=
      ⟨le_rfl, hx Fin.castSucc_lt_succ⟩
    rw [periodicP1ShiftInterp_eq_on_Ico hab hx hper v C k hk, endpointAffineInterp_left]

/-- On every closed cell `[x k.castSucc, x k.succ]` (`k : Fin (n + 1)`), when `v` is
`(b - a)`-periodic (`a < b`), `periodicP1ShiftInterp` agrees identically with
`t ↦ endpointAffineInterp (x k.castSucc) (x k.succ) v t + C`. -/
theorem periodicP1ShiftInterp_eq_on_Icc {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (b - a)) (C : ℝ)
    (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (x k.castSucc) (x k.succ)) :
    periodicP1ShiftInterp a b x hx hper v C t =
      endpointAffineInterp (x k.castSucc) (x k.succ) v t + C := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact periodicP1ShiftInterp_eq_on_Ico hab hx hper v C k ⟨ht.1, hlt⟩
  · rw [periodicP1ShiftInterp_node hab hx hper hv_per C k.succ,
      endpointAffineInterp_right (hx Fin.castSucc_lt_succ).ne v]

private lemma continuousOn_iUnion_Icc_subdivision {N : ℕ} {a b : ℝ} {s : Fin (N + 2) → ℝ}
    (hs : IsStrictIntervalSubdivision s a b) {f : ℝ → ℝ}
    (hf : ∀ k : Fin (N + 1), ContinuousOn f (Icc (s k.castSucc) (s k.succ))) :
    ContinuousOn f (Icc a b) := by
  induction N generalizing b with
  | zero =>
    have h0 : s (0 : Fin 1).castSucc = a := hs.isIntervalSubdivision.apply_zero
    have h1 : s (0 : Fin 1).succ = b := hs.isIntervalSubdivision.apply_last
    have hcell := hf 0
    rwa [h0, h1] at hcell
  | succ N ih =>
    let s' : Fin (N + 2) → ℝ := fun k ↦ s k.castSucc
    have hs' : IsStrictIntervalSubdivision s' a (s (Fin.last (N + 1)).castSucc) :=
      isStrictIntervalSubdivision_iff.mpr
        ⟨hs.strictMono.comp (fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.2 h),
          hs.isIntervalSubdivision.apply_zero, rfl⟩
    have hf' : ∀ k : Fin (N + 1), ContinuousOn f (Icc (s' k.castSucc) (s' k.succ)) := fun k ↦ by
      have hc := hf k.castSucc
      dsimp only [s']
      rwa [← Fin.succ_castSucc]
    have hleft : ContinuousOn f (Icc a (s (Fin.last (N + 1)).castSucc)) := ih hs' hf'
    have hright : ContinuousOn f (Icc (s (Fin.last (N + 1)).castSucc) b) := by
      have hc := hf (Fin.last (N + 1))
      rwa [Fin.succ_last, hs.isIntervalSubdivision.apply_last] at hc
    have hu : Icc a (s (Fin.last (N + 1)).castSucc) ∪ Icc (s (Fin.last (N + 1)).castSucc) b =
        Icc a b :=
      Icc_union_Icc_eq_Icc hs'.isIntervalSubdivision.le
        (hs.isIntervalSubdivision.apply_last ▸
          hs.isIntervalSubdivision.apply_castSucc_le_succ (Fin.last (N + 1)))
    rw [← hu]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- Global continuity on `ℝ` of the periodic nodal `P₁` interpolant `periodicP1ShiftInterp` when
`a < b` and `v` is `(b - a)`-periodic. -/
theorem continuous_periodicP1ShiftInterp {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (b - a)) (C : ℝ) :
    Continuous (periodicP1ShiftInterp a b x hx hper v C) := by
  let P : ℝ := b - a
  have hP : 0 < P := sub_pos.mpr hab
  let vh := periodicP1ShiftInterp a b x hx hper v C
  have hper_vh : Function.Periodic vh P := periodic_periodicP1ShiftInterp hab x hx hper v C
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + P) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  have hcont_fund : ContinuousOn vh (Icc (x 0) (x 0 + P)) := by
    refine continuousOn_iUnion_Icc_subdivision hs fun k ↦ ?_
    have hc_aff : Continuous (fun t ↦ endpointAffineInterp (x k.castSucc) (x k.succ) v t + C) :=
      (continuous_endpointAffineInterp (x k.castSucc) (x k.succ) v).add continuous_const
    exact hc_aff.continuousOn.congr fun t ht ↦
      periodicP1ShiftInterp_eq_on_Icc hab hx hper hv_per C k ht
  have hcont_left : ContinuousOn vh (Icc (x 0 - P) (x 0)) := by
    have hc : ContinuousOn (fun t ↦ vh (t + P)) (Icc (x 0 - P) (x 0)) :=
      hcont_fund.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hc.congr fun t _ ↦ (hper_vh t).symm
  have hcont_two : ContinuousOn vh (Icc (x 0 - P) (x 0 + P)) := by
    have hu : Icc (x 0 - P) (x 0) ∪ Icc (x 0) (x 0 + P) = Icc (x 0 - P) (x 0 + P) :=
      Icc_union_Icc_eq_Icc (by linarith) (by linarith)
    rw [← hu]
    exact hcont_left.union_of_isClosed hcont_fund isClosed_Icc isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro t
  let m : ℤ := ⌊(t - x 0) / P⌋
  let y : ℝ := t - m * P
  have hy_Ico : y ∈ Ico (x 0) (x 0 + P) := periodicWrap_mem_Ico (x 0) hP t
  have hy_mem : Icc (x 0 - P) (x 0 + P) ∈ 𝓝 y :=
    Icc_mem_nhds (by linarith [hy_Ico.1]) hy_Ico.2
  have hy_cont : ContinuousAt vh y := hcont_two.continuousAt hy_mem
  have hsub_cont : ContinuousAt (fun z : ℝ ↦ z - m * P) t := by fun_prop
  have hcomp : ContinuousAt (fun z ↦ vh (z - m * P)) t :=
    ContinuousAt.comp (g := vh) (f := fun z : ℝ ↦ z - m * P) hy_cont hsub_cont
  refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
  have hs_z := hper_vh.int_mul m (z - m * P)
  have harg : z - m * P + m * P = z := by ring
  rw [harg] at hs_z
  exact hs_z.symm

/-- On each open cell `(x k.castSucc, x k.succ)`, `periodicP1ShiftInterp` has classical derivative
`periodicP1ShiftDeriv` (`= endpointSlope (x k.castSucc) (x k.succ) v`). -/
theorem hasDerivAt_periodicP1ShiftInterp_on_Ioo {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ)
    (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) :
    HasDerivAt (periodicP1ShiftInterp a b x hx hper v C)
      (periodicP1ShiftDeriv a b x hx hper v t) t := by
  rw [periodicP1ShiftDeriv_eq_on_Ico hab hx hper v k ⟨ht.1.le, ht.2⟩]
  have hd : HasDerivAt
      (fun z ↦ endpointAffineInterp (x k.castSucc) (x k.succ) v z + C)
      (endpointSlope (x k.castSucc) (x k.succ) v) t :=
    (hasDerivAt_endpointAffineInterp (x k.castSucc) (x k.succ) v t).add_const C
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
  exact periodicP1ShiftInterp_eq_on_Ico hab hx hper v C k ⟨hz.1.le, hz.2⟩

/-- On each open cell `(x k.castSucc, x k.succ)`, the classical `deriv` of `periodicP1ShiftInterp`
agrees with `periodicP1ShiftDeriv` (`= endpointSlope (x k.castSucc) (x k.succ) v`). -/
theorem deriv_periodicP1ShiftInterp_eq_on_Ioo {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) (C : ℝ)
    (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Ioo (x k.castSucc) (x k.succ)) :
    deriv (periodicP1ShiftInterp a b x hx hper v C) t =
      periodicP1ShiftDeriv a b x hx hper v t :=
  (hasDerivAt_periodicP1ShiftInterp_on_Ioo hab hx hper v C k ht).deriv

/-- General periodic piecewise-affine `W^{1,2}` regularity: any `(b - a)`-periodic function `w`
continuous on `ℝ` whose classical derivative on each open cell `(x k.castSucc, x k.succ)` of a
periodic partition `x : Fin (n + 2) → ℝ` (`StrictMono x`, `x_last = x 0 + (b - a)`) agrees with a
`(b - a)`-periodic function `w'` constant on each cell satisfies `IsH1Periodic a b w w'`. -/
theorem isH1Periodic_of_periodic_piecewiseAffine {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : Fin (n + 2) → ℝ} (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a))
    {w w' : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w (b - a)) (hw'_per : Function.Periodic w' (b - a))
    (hcell : ∀ k : Fin (n + 1), ∃ s : ℝ,
      ∀ t ∈ Ioo (x k.castSucc) (x k.succ), HasDerivAt w s t ∧ w' t = s) :
    IsH1Periodic a b w w' := by
  have hs : IsStrictIntervalSubdivision x (x 0) (x 0 + (b - a)) :=
    isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, hper⟩
  have hfund : IsH1OnInterval (x 0) (x 0 + (b - a)) w w' := by
    refine isH1OnInterval_of_subdivision hs hw_cont.continuousOn (fun k t ht ↦ ?_) (fun k ↦ ?_)
    · obtain ⟨s, hsk⟩ := hcell k
      obtain ⟨hd, hws⟩ := hsk t ht
      rwa [hws]
    · obtain ⟨s, hsk⟩ := hcell k
      have hconst : MemLp (fun _ : ℝ ↦ s) 2 (volume.restrict (Ioo (x k.castSucc) (x k.succ))) :=
        memLp_two_of_continuousOn_Icc continuousOn_const
      refine hconst.ae_eq ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ (hsk t ht).2.symm
  exact isH1Periodic_of_period_interval hab hw_per hw'_per (x 0) hfund

/-- For any `(b - a)`-periodic function `v : ℝ → ℝ` (`a < b`), the periodic nodal `P₁` interpolant
`periodicP1ShiftInterp a b x hx hper v C` and its piecewise-constant slope `periodicP1ShiftDeriv`
satisfy `IsH1Periodic a b`. -/
theorem isH1Periodic_periodicP1ShiftInterp {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (b - a)) (C : ℝ) :
    IsH1Periodic a b
      (periodicP1ShiftInterp a b x hx hper v C)
      (periodicP1ShiftDeriv a b x hx hper v) := by
  refine isH1Periodic_of_periodic_piecewiseAffine hab hx hper
    (continuous_periodicP1ShiftInterp hab hx hper hv_per C)
    (periodic_periodicP1ShiftInterp hab x hx hper v C)
    (periodic_periodicP1ShiftDeriv hab x hx hper v) fun k ↦ ?_
  refine ⟨endpointSlope (x k.castSucc) (x k.succ) v, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hd := hasDerivAt_periodicP1ShiftInterp_on_Ioo hab hx hper v C k ht
    rwa [periodicP1ShiftDeriv_eq_on_Ico hab hx hper v k ⟨ht.1.le, ht.2⟩] at hd
  · exact periodicP1ShiftDeriv_eq_on_Ico hab hx hper v k ⟨ht.1.le, ht.2⟩

/-! ### 3. Trapezoidal Quadrature, Discrete `ℓ²` Slope Identity & Lemma A1 -/

/-- Exact trapezoidal evaluation of the period integral of `periodicP1ShiftInterp` when `v` is
`(b - a)`-periodic (`a < b`). -/
theorem integral_periodicP1ShiftInterp_eq_sum {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v (b - a)) (C : ℝ) :
    (∫ t in a..b, periodicP1ShiftInterp a b x hx hper v C t) =
      ∑ k : Fin (n + 1),
        (x k.succ - x k.castSucc) * ((v (x k.castSucc) + C) + (v (x k.succ) + C)) / 2 := by
  let vh := periodicP1ShiftInterp a b x hx hper v C
  have hcont := continuous_periodicP1ShiftInterp hab hx hper hv_per C
  have hper_vh := periodic_periodicP1ShiftInterp hab x hx hper v C
  rw [intervalIntegral_periodic_eq_shift hper_vh (x 0), ← hper,
    integral_subdivision_eq_sum (fun k ↦ hcont.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hcongr : (∫ t in x k.castSucc..x k.succ, vh t) =
      ∫ t in x k.castSucc..x k.succ,
        endpointAffineInterp (x k.castSucc) (x k.succ) (fun z ↦ v z + C) t := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [endpointAffineInterp_add_const]
    exact periodicP1ShiftInterp_eq_on_Ico hab hx hper v C k ⟨ht.1.le, ht.2⟩
  rw [hcongr, integral_endpointAffineInterp hlt.le (fun z ↦ v z + C)]

/-- Exact weighted `ℓ²` slope-norm identity (`\label{Eq:FirstDerivativeL2Identity}` for `p = 2`):
the squared `L²([a, b])` norm of `periodicP1ShiftDeriv` equals the weighted sum of squared cell
slopes across one period. -/
theorem integral_periodicP1ShiftDeriv_sq_eq_sum {n : ℕ} {a b : ℝ} (hab : a < b)
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) (v : ℝ → ℝ) :
    (∫ t in a..b, (periodicP1ShiftDeriv a b x hx hper v t) ^ 2) =
      ∑ k : Fin (n + 1),
        (x k.succ - x k.castSucc) * (endpointSlope (x k.castSucc) (x k.succ) v) ^ 2 := by
  let vh' := periodicP1ShiftDeriv a b x hx hper v
  have hper_sq : Function.Periodic (fun t ↦ vh' t ^ 2) (b - a) := fun t ↦ by
    dsimp only [vh']
    rw [periodic_periodicP1ShiftDeriv hab x hx hper v t]
  rw [intervalIntegral_periodic_eq_shift hper_sq (x 0), ← hper]
  have hint : ∀ k : Fin (n + 1),
      IntervalIntegrable (fun t ↦ vh' t ^ 2) volume (x k.castSucc) (x k.succ) := fun k ↦ by
    have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le]
    have hc : IntegrableOn
        (fun _ : ℝ ↦ (endpointSlope (x k.castSucc) (x k.succ) v) ^ 2)
        (Ioo (x k.castSucc) (x k.succ)) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only [vh']
    rw [periodicP1ShiftDeriv_eq_on_Ico hab hx hper v k ⟨ht.1.le, ht.2⟩]
  rw [integral_subdivision_eq_sum hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have hcongr : (∫ t in x k.castSucc..x k.succ, vh' t ^ 2) =
      ∫ _ in x k.castSucc..x k.succ, (endpointSlope (x k.castSucc) (x k.succ) v) ^ 2 := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    dsimp only [vh']
    rw [periodicP1ShiftDeriv_eq_on_Ico hab hx hper v k ⟨ht.1.le, ht.2⟩]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]

/-- Squared `L²` stability of periodic nodal `P₁` interpolation (up to an additive constant `C`) on
the period `[a, b]` (`\label{lemmaA1}`): for any `v, v'` satisfying `IsH1Periodic a b v v'`, any
strictly monotone periodic partition `x : Fin (n + 2) → ℝ` with
`x (Fin.last (n + 1)) = x 0 + (b - a)`, and any constant shift `C : ℝ` (which leaves
`periodicP1ShiftDeriv` unchanged),
`∫ t in a..b, (periodicP1ShiftDeriv a b x hx hper v t) ^ 2 ≤ ∫ t in a..b, v' t ^ 2`. -/
theorem integral_periodicP1ShiftDeriv_sq_le {n : ℕ} {a b : ℝ}
    {v v' : ℝ → ℝ} (hv : IsH1Periodic a b v v')
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) :
    (∫ t in a..b, (periodicP1ShiftDeriv a b x hx hper v t) ^ 2) ≤
      ∫ t in a..b, v' t ^ 2 := by
  have hab : a < b := hv.lt
  have hper_v'_sq : Function.Periodic (fun t ↦ v' t ^ 2) (b - a) :=
    fun t ↦ by simp [hv.periodic_deriv t]
  rw [integral_periodicP1ShiftDeriv_sq_eq_sum hab x hx hper v,
    intervalIntegral_periodic_eq_shift hper_v'_sq (x 0), ← hper]
  have hint_v' : ∀ k : Fin (n + 1),
      IntervalIntegrable (fun t ↦ v' t ^ 2) volume (x k.castSucc) (x k.succ) :=
    fun k ↦ (hv.isH1OnInterval (hx Fin.castSucc_lt_succ).le).intervalIntegrable_sq
      (hx Fin.castSucc_lt_succ).le
  rw [integral_subdivision_eq_sum hint_v']
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlt_k : x k.castSucc < x k.succ := hx Fin.castSucc_lt_succ
  have heq := intervalIntegral.integral_const (a := x k.castSucc) (b := x k.succ)
    ((endpointSlope (x k.castSucc) (x k.succ) v) ^ 2)
  rw [smul_eq_mul] at heq
  rw [← heq]
  exact integral_endpointSlope_sq_le hlt_k (hv.isH1OnInterval hlt_k.le)

/-- `L²`-norm stability of periodic nodal `P₁` interpolation (up to an additive constant `C`) on
`[a, b]` (`\label{lemmaA1}`): for any `v, v'` satisfying `IsH1Periodic a b v v'` and any strictly
monotone periodic node tuple `x : Fin (n + 2) → ℝ` with `x (Fin.last (n + 1)) = x 0 + (b - a)`, the
`L²` norm of `periodicP1ShiftDeriv` over `[a, b]` is bounded by that of `v'`. -/
theorem sqrt_integral_periodicP1ShiftDeriv_sq_le {n : ℕ} {a b : ℝ}
    {v v' : ℝ → ℝ} (hv : IsH1Periodic a b v v')
    (x : Fin (n + 2) → ℝ) (hx : StrictMono x)
    (hper : x (Fin.last (n + 1)) = x 0 + (b - a)) :
    Real.sqrt (∫ t in a..b, (periodicP1ShiftDeriv a b x hx hper v t) ^ 2) ≤
      Real.sqrt (∫ t in a..b, v' t ^ 2) :=
  Real.sqrt_le_sqrt (integral_periodicP1ShiftDeriv_sq_le hv x hx hper)

end Papers.arxiv_1112_5480

end
