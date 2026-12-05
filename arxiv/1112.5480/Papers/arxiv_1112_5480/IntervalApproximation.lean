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

public import Mathlib.Order.SetNotation
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Bounded-Interval Piecewise-Affine Interpolation and `W^{1,2}` Best `P₀` Approximation

This module formalizes the bounded-interval `C⁰([a, b]) ∩ W^{1,2}([a, b])` regularity theory and
endpoint piecewise-affine (`P₁`) derivative approximation estimate of Hao Wang, *A Posteriori Error
Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`,
Appendix B, Lemma 12).

## Main declarations

* `IsIntervalSubdivision`, `IsStrictIntervalSubdivision`, `sum_sub_apply_of_endpoints`: finite
  interval subdivisions on `Fin (N + 1) → α`, cell covering/uniqueness, and telescoping endpoint
  sums.
* `endpointSlope`, `endpointAffineInterp`: one-dimensional `P₁` endpoint slope and affine
  interpolant matching `v` at `a` and `b`.
* `IsH1OnInterval`, `isH1OnInterval_iff_hasWeakLineDerivOn`: bounded-interval
  `C⁰([a, b]) ∩ W^{1,2}([a, b])` predicate and equivalence with `TauCeti.HasWeakLineDerivOn`.
* `isH1OnInterval_of_subdivision`: piecewise-`W^{1,2}` gluing across a strict interval subdivision
  `IsStrictIntervalSubdivision`.
* `endpointSlope_sq_div_le_integral_sq`, `integral_endpointSlope_sq_le`: Jensen / Cauchy–Schwarz
  slope energy bound `(v b - v a)^2 / (b - a) ≤ ∫ x in a..b, v' x ^ 2`.
* `integral_sub_deriv_endpointAffineInterp_sq_le_const`,
  `integral_sub_deriv_endpointAffineInterp_sq_le`, `lpNorm_sub_deriv_endpointAffineInterp_le`,
  `eLpNorm_sub_deriv_endpointAffineInterp_le`: best `P₀` `L²`-projection identity and `P₁`
  derivative error stability (Lemma 12).

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Appendix B:
  * Lemma 12 (lines 2423–2452): `endpointAffineInterp`, `endpointSlope`,
    `integral_sub_deriv_endpointAffineInterp_eq_zero`,
    `integral_sub_deriv_endpointAffineInterp_sq_le_const`,
    `integral_sub_deriv_endpointAffineInterp_sq_le`,
    `sqrt_integral_sub_deriv_endpointAffineInterp_sq_le`,
    `lpNorm_sub_deriv_endpointAffineInterp_le`,
    `eLpNorm_sub_deriv_endpointAffineInterp_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Interval Topology

/-! ### 0. Finite Interval Subdivisions -/

section Subdivisions

/-- A finite family `s : Fin (N + 1) → α` is an interval subdivision of `[a, b]` if `s` is
monotone, starts at `s 0 = a`, and ends at `s (Fin.last N) = b`. -/
def IsIntervalSubdivision {α : Type*} [Preorder α] {N : ℕ}
    (s : Fin (N + 1) → α) (a b : α) : Prop :=
  Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b

/-- A finite family `s : Fin (N + 1) → α` is a strict interval subdivision of `[a, b]` if `s` is
strictly monotone, starts at `s 0 = a`, and ends at `s (Fin.last N) = b`. -/
def IsStrictIntervalSubdivision {α : Type*} [Preorder α] {N : ℕ}
    (s : Fin (N + 1) → α) (a b : α) : Prop :=
  StrictMono s ∧ s 0 = a ∧ s (Fin.last N) = b

/-- Characterization of `IsIntervalSubdivision` by monotonicity and endpoint values. -/
theorem isIntervalSubdivision_iff {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} :
    IsIntervalSubdivision s a b ↔ Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b :=
  Iff.rfl

/-- Characterization of `IsStrictIntervalSubdivision` by strict monotonicity and endpoint values. -/
theorem isStrictIntervalSubdivision_iff {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} :
    IsStrictIntervalSubdivision s a b ↔ StrictMono s ∧ s 0 = a ∧ s (Fin.last N) = b :=
  Iff.rfl

theorem IsStrictIntervalSubdivision.isIntervalSubdivision {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsStrictIntervalSubdivision s a b) :
    IsIntervalSubdivision s a b :=
  ⟨hs.1.monotone, hs.2.1, hs.2.2⟩

theorem IsStrictIntervalSubdivision.strictMono {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsStrictIntervalSubdivision s a b) :
    StrictMono s :=
  hs.1

theorem IsIntervalSubdivision.monotone {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    Monotone s :=
  hs.1

theorem IsIntervalSubdivision.apply_zero {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    s 0 = a :=
  hs.2.1

theorem IsIntervalSubdivision.apply_last {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    s (Fin.last N) = b :=
  hs.2.2

theorem IsIntervalSubdivision.le {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    a ≤ b :=
  hs.apply_zero ▸ hs.apply_last ▸ hs.monotone (Fin.zero_le _)

theorem IsIntervalSubdivision.mem_Icc {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) (i : Fin (N + 1)) :
    s i ∈ Set.Icc a b :=
  hs.monotone.mem_Icc_of_map_zero_of_map_last hs.apply_zero hs.apply_last i

theorem IsIntervalSubdivision.apply_castSucc_le_succ {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) (i : Fin N) :
    s i.castSucc ≤ s i.succ :=
  hs.monotone (Fin.castSucc_le_succ i)

private lemma disjoint_Ioc_of_lt {α : Type*} [Preorder α] {N : ℕ} {s : Fin (N + 1) → α}
    (hs : Monotone s) {i j : Fin N} (hij : i < j) :
    Disjoint (Set.Ioc (s i.castSucc) (s i.succ)) (Set.Ioc (s j.castSucc) (s j.succ)) := by
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def] at hij
    omega
  exact Set.disjoint_left.2 fun x hxi hxj ↦ lt_irrefl x ((hxi.2.trans (hs hle)).trans_lt hxj.1)

private lemma disjoint_Ico_of_lt {α : Type*} [Preorder α] {N : ℕ} {s : Fin (N + 1) → α}
    (hs : Monotone s) {i j : Fin N} (hij : i < j) :
    Disjoint (Set.Ico (s i.castSucc) (s i.succ)) (Set.Ico (s j.castSucc) (s j.succ)) := by
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def] at hij
    omega
  exact Set.disjoint_left.2 fun x hxi hxj ↦ lt_irrefl x ((hxi.2.trans_le (hs hle)).trans_le hxj.1)

private lemma pairwiseDisjoint_Ioc_castSucc_succ {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} (hs : Monotone s) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint
      fun i : Fin N ↦ Set.Ioc (s i.castSucc) (s i.succ) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_Ioc_of_lt hs hlt
  · exact (disjoint_Ioc_of_lt hs hgt).symm

private lemma pairwiseDisjoint_Ico_castSucc_succ {α : Type*} [Preorder α] {N : ℕ}
    {s : Fin (N + 1) → α} (hs : Monotone s) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint
      fun i : Fin N ↦ Set.Ico (s i.castSucc) (s i.succ) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_Ico_of_lt hs hlt
  · exact (disjoint_Ico_of_lt hs hgt).symm

private lemma iUnion_fin_castSucc {β : Type*} {n : ℕ} (g : Fin (n + 1) → Set β) :
    (⋃ i : Fin (n + 1), g i) = (⋃ i : Fin n, g i.castSucc) ∪ g (Fin.last n) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.lastCases (fun h ↦ Or.inr h) (fun k hk ↦ Or.inl ⟨k, hk⟩) i hi
  · rintro (⟨k, hk⟩ | hl)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last n, hl⟩

theorem IsIntervalSubdivision.iUnion_Ioc_castSucc_succ {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    (⋃ i : Fin N, Set.Ioc (s i.castSucc) (s i.succ)) = Set.Ioc a b := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := hs.apply_zero.symm.trans hs.apply_last
    simp [hab]
  | succ N ih =>
    let s' : Fin (N + 1) → α := fun k ↦ s k.castSucc
    have hs' : IsIntervalSubdivision s' a (s (Fin.last N).castSucc) :=
      ⟨hs.monotone.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.2 h, hs.apply_zero, rfl⟩
    rw [iUnion_fin_castSucc]
    have hcongr : (⋃ i : Fin N, Set.Ioc (s i.castSucc.castSucc) (s i.castSucc.succ)) =
        ⋃ i : Fin N, Set.Ioc (s' i.castSucc) (s' i.succ) :=
      Set.iUnion_congr fun i ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih hs', Fin.succ_last, hs.apply_last]
    exact Set.Ioc_union_Ioc_eq_Ioc hs'.le
      (hs.apply_last ▸ hs.apply_castSucc_le_succ (Fin.last N))

theorem IsIntervalSubdivision.iUnion_Ico_castSucc_succ {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    (⋃ i : Fin N, Set.Ico (s i.castSucc) (s i.succ)) = Set.Ico a b := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := hs.apply_zero.symm.trans hs.apply_last
    simp [hab]
  | succ N ih =>
    let s' : Fin (N + 1) → α := fun k ↦ s k.castSucc
    have hs' : IsIntervalSubdivision s' a (s (Fin.last N).castSucc) :=
      ⟨hs.monotone.comp fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.2 h, hs.apply_zero, rfl⟩
    rw [iUnion_fin_castSucc]
    have hcongr : (⋃ i : Fin N, Set.Ico (s i.castSucc.castSucc) (s i.castSucc.succ)) =
        ⋃ i : Fin N, Set.Ico (s' i.castSucc) (s' i.succ) :=
      Set.iUnion_congr fun i ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih hs', Fin.succ_last, hs.apply_last]
    exact Set.Ico_union_Ico_eq_Ico hs'.le
      (hs.apply_last ▸ hs.apply_castSucc_le_succ (Fin.last N))

theorem IsIntervalSubdivision.existsUnique_mem_Ioc {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b x : α} (hs : IsIntervalSubdivision s a b) (hx : x ∈ Set.Ioc a b) :
    ∃! i : Fin N, x ∈ Set.Ioc (s i.castSucc) (s i.succ) := by
  rw [← hs.iUnion_Ioc_castSucc_succ, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.1
    (pairwiseDisjoint_Ioc_castSucc_succ hs.monotone trivial trivial hji) hj hi

theorem IsIntervalSubdivision.existsUnique_mem_Ico {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {a b x : α} (hs : IsIntervalSubdivision s a b) (hx : x ∈ Set.Ico a b) :
    ∃! i : Fin N, x ∈ Set.Ico (s i.castSucc) (s i.succ) := by
  rw [← hs.iUnion_Ico_castSucc_succ, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.1
    (pairwiseDisjoint_Ico_castSucc_succ hs.monotone trivial trivial hji) hj hi

/-- Telescoping sum of increments `f (s i.succ) - f (s i.castSucc)` along `s : Fin (N + 1) → α`. -/
theorem sum_sub_apply_succ_castSucc {α G : Type*} [AddCommGroup G] {N : ℕ}
    (f : α → G) (s : Fin (N + 1) → α) :
    (∑ i : Fin N, (f (s i.succ) - f (s i.castSucc))) = f (s (Fin.last N)) - f (s 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin N, (f (s i.castSucc.succ) - f (s i.castSucc.castSucc))) =
        ∑ i : Fin N, (f ((s ∘ Fin.castSucc) i.succ) - f ((s ∘ Fin.castSucc) i.castSucc)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]
    rw [hcongr, ih (s ∘ Fin.castSucc), Function.comp_apply, Function.comp_apply,
      Fin.castSucc_zero, Fin.succ_last, add_comm, sub_add_sub_cancel]

/-- Telescoping sum of increments when `s 0 = a` and `s (Fin.last N) = b`. -/
theorem sum_sub_apply_of_endpoints {α G : Type*} [AddCommGroup G] {N : ℕ}
    (f : α → G) {s : Fin (N + 1) → α} {a b : α} (ha : s 0 = a) (hb : s (Fin.last N) = b) :
    (∑ i : Fin N, (f (s i.succ) - f (s i.castSucc))) = f b - f a := by
  rw [sum_sub_apply_succ_castSucc, ha, hb]

end Subdivisions

/-! ### 1. Local Endpoint `P₁` Interpolation -/

/-- Constant slope `(v b - v a) / (b - a)` of the endpoint affine interpolant of `v` on `[a, b]`. -/
def endpointSlope (a b : ℝ) (v : ℝ → ℝ) : ℝ :=
  (v b - v a) / (b - a)

/-- Definitional unfolding of `endpointSlope`. -/
theorem endpointSlope_def (a b : ℝ) (v : ℝ → ℝ) :
    endpointSlope a b v = (v b - v a) / (b - a) := by rfl

@[simp]
theorem endpointSlope_apply (a b : ℝ) (v : ℝ → ℝ) :
    endpointSlope a b v = (v b - v a) / (b - a) := by rfl

/-- One-dimensional `P₁` affine interpolant of `v` matching `v` at `a` and `b`. -/
def endpointAffineInterp (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  v a + ((x - a) / (b - a)) * (v b - v a)

/-- Definitional unfolding of `endpointAffineInterp`. -/
theorem endpointAffineInterp_def (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    endpointAffineInterp a b v x = v a + ((x - a) / (b - a)) * (v b - v a) := by rfl

@[simp]
theorem endpointAffineInterp_apply (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    endpointAffineInterp a b v x = v a + ((x - a) / (b - a)) * (v b - v a) := by rfl

/-- Rewrite `endpointAffineInterp` in slope-intercept form `v a + endpointSlope a b v * (x - a)`. -/
theorem endpointAffineInterp_eq_add_endpointSlope_mul (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    endpointAffineInterp a b v x = v a + endpointSlope a b v * (x - a) := by
  simp only [endpointAffineInterp_apply, endpointSlope_apply]
  ring

/-- The endpoint affine interpolant evaluates to `v a` at the left endpoint `a`. -/
theorem endpointAffineInterp_left (a b : ℝ) (v : ℝ → ℝ) :
    endpointAffineInterp a b v a = v a := by
  simp

/-- The endpoint affine interpolant evaluates to `v b` at the right endpoint `b` when `a ≠ b`. -/
theorem endpointAffineInterp_right {a b : ℝ} (hab : a ≠ b) (v : ℝ → ℝ) :
    endpointAffineInterp a b v b = v b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp [div_self hba]

/-- Continuity of `endpointAffineInterp a b v` on all of `ℝ`. -/
@[fun_prop]
theorem continuous_endpointAffineInterp (a b : ℝ) (v : ℝ → ℝ) :
    Continuous (endpointAffineInterp a b v) := by
  unfold endpointAffineInterp
  fun_prop

/-- Every point `x : ℝ` has classical derivative `endpointSlope a b v` for
`endpointAffineInterp a b v`. -/
theorem hasDerivAt_endpointAffineInterp (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (endpointAffineInterp a b v) (endpointSlope a b v) x := by
  have h : endpointAffineInterp a b v = fun t ↦ v a + endpointSlope a b v * (t - a) :=
    funext (endpointAffineInterp_eq_add_endpointSlope_mul a b v)
  rw [h]
  have hd := (((hasDerivAt_id x).sub_const a).const_mul (endpointSlope a b v)).const_add (v a)
  exact hd.congr_deriv (by ring)

/-- Classical derivative of `endpointAffineInterp a b v` at any `x : ℝ`. -/
@[simp]
theorem deriv_endpointAffineInterp (a b : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    deriv (endpointAffineInterp a b v) x = endpointSlope a b v :=
  (hasDerivAt_endpointAffineInterp a b v x).deriv

/-- Affine reproduction: if `a ≠ b`, `endpointAffineInterp a b` reproduces every affine function
`x ↦ m * x + c` identically on `ℝ`. -/
theorem endpointAffineInterp_affine {a b : ℝ} (hab : a ≠ b) (m c x : ℝ) :
    endpointAffineInterp a b (fun t ↦ m * t + c) x = m * x + c := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [endpointAffineInterp_apply]
  field_simp [hba]
  ring

/-- Constant-shift invariance of the endpoint slope. -/
theorem endpointSlope_add_const (a b : ℝ) (v : ℝ → ℝ) (C : ℝ) :
    endpointSlope a b (fun x ↦ v x + C) = endpointSlope a b v := by
  simp [endpointSlope_apply]

/-- Constant-shift equivariance of `endpointAffineInterp`. -/
theorem endpointAffineInterp_add_const (a b : ℝ) (v : ℝ → ℝ) (C x : ℝ) :
    endpointAffineInterp a b (fun t ↦ v t + C) x = endpointAffineInterp a b v x + C := by
  simp only [endpointAffineInterp_apply]
  ring

/-- Exact interval integral of an endpoint affine interpolant over `[a, b]` (`a ≤ b`): trapezoidal
formula `(b - a) * (v a + v b) / 2`. -/
theorem integral_endpointAffineInterp {a b : ℝ} (hab : a ≤ b) (v : ℝ → ℝ) :
    (∫ x in a..b, endpointAffineInterp a b v x) = (b - a) * (v a + v b) / 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    let F : ℝ → ℝ := fun x ↦ v a * (x - a) + endpointSlope a b v * ((x - a) * (x - a)) / 2
    have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (endpointAffineInterp a b v x) x := fun x _ ↦ by
      have hsub : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
      have hd1 : HasDerivAt (fun t ↦ v a * (t - a)) (v a * 1) x := hsub.const_mul (v a)
      have hd2 : HasDerivAt (fun t ↦ endpointSlope a b v * ((t - a) * (t - a)) / 2)
          (endpointSlope a b v * (1 * (x - a) + (x - a) * 1) / 2) x :=
        ((hsub.mul hsub).const_mul (endpointSlope a b v)).div_const 2
      refine (hd1.add hd2).congr_deriv ?_
      rw [endpointAffineInterp_eq_add_endpointSlope_mul]
      ring
    rw [integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_endpointAffineInterp a b v).intervalIntegrable a b)]
    dsimp only [F]
    rw [endpointSlope_apply]
    field_simp [hba]
    ring

/-! ### 2. Bounded-Interval `W^{1,2}` (`IsH1OnInterval`) & Best `P₀` Approximation -/

/-- Any function continuous on `[a, b]` belongs to `L²((a, b))`. -/
theorem memLp_two_of_continuousOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    MemLp g 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_two_iff_integrable_sq
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hg.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma memLp_restrict_iUnion_fin_real {N : ℕ} {g : ℝ → ℝ} {S : Fin N → Set ℝ}
    (hS : ∀ i : Fin N, MemLp g 2 (volume.restrict (S i))) :
    MemLp g 2 (volume.restrict (⋃ i : Fin N, S i)) := by
  have hm : ∀ s : Finset (Fin N),
      AEStronglyMeasurable g (volume.restrict (⋃ i ∈ s, S i)) ∧
        IntegrableOn (fun y ↦ g y ^ 2) (⋃ i ∈ s, S i) volume := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Measure.restrict_empty]
      exact ⟨aestronglyMeasurable_zero_measure g, integrableOn_empty⟩
    | insert i s _ ih =>
      rw [Finset.set_biUnion_insert]
      have hmi := (hS i).aestronglyMeasurable
      exact ⟨(hmi.add_measure ih.1).mono_measure (Measure.restrict_union_le _ _),
        IntegrableOn.union ((memLp_two_iff_integrable_sq hmi).1 (hS i)) ih.2⟩
  obtain ⟨hmeas, hint⟩ := hm Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hmeas hint
  exact (memLp_two_iff_integrable_sq hmeas).2 hint

/-- Genuine bounded-interval `C⁰([a, b]) ∩ W^{1,2}([a, b])` predicate pairing a function
`v : ℝ → ℝ` with a weak derivative `v' : ℝ → ℝ`: `v` is continuous on `Set.Icc a b`, `v'` belongs
to `L²((a, b))`, and `v` satisfies the fundamental theorem of calculus
`v y - v x = ∫ t in x..y, v' t` for all `x, y ∈ Set.Icc a b`. -/
structure IsH1OnInterval (a b : ℝ) (v v' : ℝ → ℝ) : Prop where
  /-- Continuity of `v` on the closed interval `[a, b]`. -/
  continuousOn : ContinuousOn v (Icc a b)
  /-- Square-integrability of `v'` on `(a, b)`. -/
  memLp : MemLp v' 2 (volume.restrict (Ioo a b))
  /-- Fundamental theorem of calculus for `v` and `v'` across all subintervals of `[a, b]`. -/
  sub_eq_integral : ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → v y - v x = ∫ t in x..y, v' t

/-- Definitional characterization of `IsH1OnInterval`. -/
theorem isH1OnInterval_def (a b : ℝ) (v v' : ℝ → ℝ) :
    IsH1OnInterval a b v v' ↔
      ContinuousOn v (Icc a b) ∧ MemLp v' 2 (volume.restrict (Ioo a b)) ∧
        ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → v y - v x = ∫ t in x..y, v' t := by
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

@[simp]
theorem isH1OnInterval_iff {a b : ℝ} {v v' : ℝ → ℝ} :
    IsH1OnInterval a b v v' ↔
      ContinuousOn v (Icc a b) ∧ MemLp v' 2 (volume.restrict (Ioo a b)) ∧
        ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → v y - v x = ∫ t in x..y, v' t := by
  exact isH1OnInterval_def a b v v'

/-- Integrability of `v'` on `(a, b)` for `IsH1OnInterval a b v v'`. -/
theorem IsH1OnInterval.integrableOn {a b : ℝ} {v v' : ℝ → ℝ} (h : IsH1OnInterval a b v v') :
    IntegrableOn v' (Ioo a b) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  exact h.memLp.integrable one_le_two

/-- Integrability of `v' ^ 2` on `(a, b)` for `IsH1OnInterval a b v v'`. -/
theorem IsH1OnInterval.integrableOn_sq {a b : ℝ} {v v' : ℝ → ℝ} (h : IsH1OnInterval a b v v') :
    IntegrableOn (fun t ↦ v' t ^ 2) (Ioo a b) volume :=
  h.memLp.integrable_sq

/-- Interval integrability of `v'` on `a..b` when `a ≤ b`. -/
theorem IsH1OnInterval.intervalIntegrable {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (h : IsH1OnInterval a b v v') :
    IntervalIntegrable v' volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 h.integrableOn

/-- Interval integrability of `v' ^ 2` on `a..b` when `a ≤ b`. -/
theorem IsH1OnInterval.intervalIntegrable_sq {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (h : IsH1OnInterval a b v v') :
    IntervalIntegrable (fun t ↦ v' t ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 h.integrableOn_sq

/-- Monotonicity of `IsH1OnInterval` with respect to closed subintervals `[c, d] ⊆ [a, b]`. -/
theorem IsH1OnInterval.mono {a b c d : ℝ} {v v' : ℝ → ℝ}
    (h : IsH1OnInterval a b v v') (hac : a ≤ c) (hdb : d ≤ b) :
    IsH1OnInterval c d v v' := by
  refine ⟨h.continuousOn.mono (Icc_subset_Icc hac hdb),
    h.memLp.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl),
    fun x y hx hy ↦ h.sub_eq_integral (Icc_subset_Icc hac hdb hx) (Icc_subset_Icc hac hdb hy)⟩

/-- Adding an additive constant to `v` preserves `IsH1OnInterval` with the same weak derivative. -/
theorem IsH1OnInterval.add_const {a b : ℝ} {v v' : ℝ → ℝ} (h : IsH1OnInterval a b v v') (C : ℝ) :
    IsH1OnInterval a b (fun x ↦ v x + C) v' := by
  refine ⟨h.continuousOn.add continuousOn_const, h.memLp, fun x y hx hy ↦ ?_⟩
  simpa using h.sub_eq_integral hx hy

/-- Equivalence between `IsH1OnInterval a b v v'` and distributional weak differentiability
`TauCeti.HasWeakLineDerivOn` on `(a, b)` with `ContinuousOn v (Icc a b)` and `v' ∈ L²((a, b))`. -/
theorem isH1OnInterval_iff_hasWeakLineDerivOn {a b : ℝ} {v v' : ℝ → ℝ} :
    IsH1OnInterval a b v v' ↔
      ContinuousOn v (Icc a b) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v v' 1 ∧
        MemLp v' 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  constructor
  · intro h
    refine ⟨h.continuousOn, ?_, h.memLp⟩
    rcases le_or_gt b a with hba | hab
    · have h0 : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty_of_le hba]
      exact (TauCeti.hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
        (by simp [h0, EventuallyEq])
    · have hweak := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
        (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) (v a)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left h.integrableOn)
      refine (hweak.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add v'))
      change ((fun _ ↦ v a) + fun t ↦ ∫ s in a..t, v' s) =ᵐ[volume.restrict (Ioo a b)] v
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hftc := h.sub_eq_integral (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self ht)
      dsimp only [Pi.add_apply]
      linarith
  · rintro ⟨hcont, hweak, hlp⟩
    refine ⟨hcont, hlp, fun x y hx hy ↦ ?_⟩
    exact (hweak.integral_eq_sub (hlp.integrable one_le_two) hcont EventuallyEq.rfl hx hy).symm

/-- Countable-exception constructor for `IsH1OnInterval`: if `v` is continuous on `Icc a b`, has
classical derivative `v' t` outside a countable set `s`, and `v' ∈ L²((a, b))`, then
`IsH1OnInterval a b v v'`. -/
theorem isH1OnInterval_of_hasDerivAt_off_countable {a b : ℝ} {v v' : ℝ → ℝ} {s : Set ℝ}
    (hv : ContinuousOn v (Icc a b)) (hs : s.Countable)
    (hd : ∀ t ∈ Ioo a b \ s, HasDerivAt v (v' t) t)
    (hlp : MemLp v' 2 (volume.restrict (Ioo a b))) :
    IsH1OnInterval a b v v' := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  rcases le_or_gt b a with hba | hab
  · refine ⟨hv, hlp, fun x y hx hy ↦ ?_⟩
    rw [subsingleton_Icc_of_ge hba hx hy, sub_self, integral_same]
  · rw [isH1OnInterval_iff_hasWeakLineDerivOn]
    refine ⟨hv, ?_, hlp⟩
    have hint : IntervalIntegrable v' volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 (hlp.integrable one_le_two)
    have hweak := (TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1) (v a)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hlp.integrable one_le_two))
    refine (hweak.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add v'))
    change ((fun _ ↦ v a) + fun t ↦ ∫ s in a..t, v' s) =ᵐ[volume.restrict (Ioo a b)] v
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_right ht.2.le
    have hftc : ∫ r in a..t, v' r = v t - v a :=
      integral_eq_of_hasDerivAt_off_countable v v' hs (hv.mono hsub)
        (fun r hr ↦ hd r ⟨⟨by simpa [min_eq_left ht.1.le] using hr.1.1,
          (by simpa [max_eq_right ht.1.le] using hr.1.2 : r < t).trans ht.2⟩, hr.2⟩)
        (hint.mono_set (by rw [uIcc_of_le hab.le]; exact hsub))
    dsimp only [Pi.add_apply]
    linarith

/-- Piecewise-`W^{1,2}` gluing across a strict interval subdivision: if `y` is a strict interval
subdivision of `[a, b]`, `v` is continuous on `Icc a b`, and on every open cell
`Ioo (y k.castSucc) (y k.succ)`, `v` has classical derivative `v'` with `v' ∈ L²` on that cell,
then `IsH1OnInterval a b v v'`. -/
theorem isH1OnInterval_of_subdivision {N : ℕ} {a b : ℝ} {y : Fin (N + 1) → ℝ}
    {v v' : ℝ → ℝ} (hy : IsStrictIntervalSubdivision y a b)
    (hv : ContinuousOn v (Icc a b))
    (hd : ∀ k : Fin N, ∀ t ∈ Ioo (y k.castSucc) (y k.succ), HasDerivAt v (v' t) t)
    (hlp : ∀ k : Fin N, MemLp v' 2 (volume.restrict (Ioo (y k.castSucc) (y k.succ)))) :
    IsH1OnInterval a b v v' := by
  have hlp_all : MemLp v' 2 (volume.restrict (Ioo a b)) :=
    (by
      rw [← hy.isIntervalSubdivision.iUnion_Ioc_castSucc_succ]
      exact memLp_restrict_iUnion_fin_real fun k ↦ by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hlp k :
      MemLp v' 2 (volume.restrict (Ioc a b))).mono_measure
      (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)
  refine isH1OnInterval_of_hasDerivAt_off_countable hv (Set.countable_range y) ?_ hlp_all
  intro t ⟨htIoo, htRange⟩
  obtain ⟨k, hk, -⟩ := hy.isIntervalSubdivision.existsUnique_mem_Ioc (Ioo_subset_Ioc_self htIoo)
  exact hd k t ⟨hk.1, lt_of_le_of_ne hk.2 fun hEq ↦ htRange ⟨k.succ, hEq.symm⟩⟩

/-- Every endpoint affine interpolant `endpointAffineInterp a b v` satisfies `IsH1OnInterval` on
any interval `[c, d]` with constant weak derivative `endpointSlope a b v`. -/
theorem isH1OnInterval_endpointAffineInterp (a b c d : ℝ) (v : ℝ → ℝ) :
    IsH1OnInterval c d (endpointAffineInterp a b v) (fun _ ↦ endpointSlope a b v) :=
  isH1OnInterval_of_hasDerivAt_off_countable
    (continuous_endpointAffineInterp a b v).continuousOn countable_empty
    (fun t _ ↦ hasDerivAt_endpointAffineInterp a b v t)
    (memLp_two_of_continuousOn_Icc continuousOn_const)

/-- Exact evaluation of the squared `L²` norm of `endpointSlope a b v` over `[a, b]` (`a < b`). -/
theorem integral_endpointSlope_sq {a b : ℝ} (hab : a < b) (v : ℝ → ℝ) :
    (∫ _ in a..b, (endpointSlope a b v) ^ 2) = (v b - v a) ^ 2 / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [intervalIntegral.integral_const, smul_eq_mul, endpointSlope_apply]
  field_simp [hba]

/-- Jensen / Cauchy–Schwarz slope energy inequality on `[a, b]` (`a < b`): for `v, v'` satisfying
`IsH1OnInterval a b v v'`, `(v b - v a) ^ 2 / (b - a) ≤ ∫ x in a..b, v' x ^ 2`. -/
theorem endpointSlope_sq_div_le_integral_sq {a b : ℝ} (hab : a < b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    (v b - v a) ^ 2 / (b - a) ≤ ∫ x in a..b, v' x ^ 2 := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  let s : ℝ := endpointSlope a b v
  have hftc : ∫ x in a..b, v' x = v b - v a :=
    (hv.sub_eq_integral (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)).symm
  have hint1 : IntervalIntegrable v' volume a b := hv.intervalIntegrable hab.le
  have hint2 : IntervalIntegrable (fun x ↦ v' x ^ 2) volume a b := hv.intervalIntegrable_sq hab.le
  have hnonneg : 0 ≤ ∫ x in a..b, (v' x - s) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hexpand : (fun x ↦ (v' x - s) ^ 2) =
      fun x ↦ v' x ^ 2 - (2 * s * v' x - s ^ 2) := by
    ext x; ring
  have hint_lin : IntervalIntegrable (fun x ↦ 2 * s * v' x - s ^ 2) volume a b :=
    (hint1.const_mul (2 * s)).sub intervalIntegrable_const
  rw [hexpand, intervalIntegral.integral_sub hint2 hint_lin,
    intervalIntegral.integral_sub (hint1.const_mul (2 * s)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hftc]
    at hnonneg
  have hlin : 2 * s * (v b - v a) - (b - a) * s ^ 2 = (v b - v a) ^ 2 / (b - a) := by
    dsimp only [s, endpointSlope]
    field_simp [hba_ne]
    ring
  linarith

/-- Slope energy bound on `[a, b]` (`a < b`): the `L²` energy of the constant slope
`endpointSlope a b v` is bounded by the `L²` energy of the weak derivative `v'`. -/
theorem integral_endpointSlope_sq_le {a b : ℝ} (hab : a < b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    (∫ _ in a..b, (endpointSlope a b v) ^ 2) ≤ ∫ x in a..b, v' x ^ 2 := by
  rw [integral_endpointSlope_sq hab v]
  exact endpointSlope_sq_div_le_integral_sq hab hv

/-- `L²`-orthogonality of the interpolation derivative error `v' - (I_h v)'` to constants on
`[a, b]` (`a ≤ b`). -/
theorem integral_sub_deriv_endpointAffineInterp_eq_zero {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    (∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x)) = 0 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    simp_rw [deriv_endpointAffineInterp]
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable hab) intervalIntegrable_const,
      ← hv.sub_eq_integral (left_mem_Icc.2 hab) (right_mem_Icc.2 hab),
      intervalIntegral.integral_const, smul_eq_mul, endpointSlope_apply, mul_div_cancel₀ _ hba,
      sub_self]

/-- Exact Pythagorean identity for the constant `L²`-projection `(I_h v)'` of `v'` on `[a, b]`
(`a ≤ b`) against any constant `C : ℝ`. -/
theorem integral_sub_const_sq_eq_add_endpointSlope {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') (C : ℝ) :
    (∫ x in a..b, (v' x - C) ^ 2) =
      (∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x) ^ 2) +
        (b - a) * (endpointSlope a b v - C) ^ 2 := by
  let s : ℝ := endpointSlope a b v
  have hint1 : IntervalIntegrable v' volume a b := hv.intervalIntegrable hab
  have hint_err : IntervalIntegrable (fun x ↦ v' x - s) volume a b :=
    hint1.sub intervalIntegrable_const
  have hint_err_sq : IntervalIntegrable (fun x ↦ (v' x - s) ^ 2) volume a b := by
    have heq : (fun x ↦ (v' x - s) ^ 2) = fun x ↦ v' x ^ 2 - (2 * s * v' x - s ^ 2) := by
      ext x; ring
    rw [heq]
    exact (hv.intervalIntegrable_sq hab).sub
      ((hint1.const_mul (2 * s)).sub intervalIntegrable_const)
  have horth : ∫ x in a..b, (v' x - s) = 0 := by
    simpa [s, deriv_endpointAffineInterp] using
      integral_sub_deriv_endpointAffineInterp_eq_zero hab hv
  have hsplit : (fun x ↦ (v' x - C) ^ 2) =
      fun x ↦ (v' x - s) ^ 2 + (2 * (s - C) * (v' x - s) + (s - C) ^ 2) := by
    ext x; ring
  have hint_rem : IntervalIntegrable
      (fun x ↦ 2 * (s - C) * (v' x - s) + (s - C) ^ 2) volume a b :=
    (hint_err.const_mul (2 * (s - C))).add intervalIntegrable_const
  simp_rw [deriv_endpointAffineInterp]
  change (∫ x in a..b, (v' x - C) ^ 2) = (∫ x in a..b, (v' x - s) ^ 2) + (b - a) * (s - C) ^ 2
  rw [hsplit, intervalIntegral.integral_add hint_err_sq hint_rem,
    intervalIntegral.integral_add (hint_err.const_mul (2 * (s - C))) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, horth, mul_zero, zero_add,
    intervalIntegral.integral_const, smul_eq_mul]

/-- Best `P₀` `L²`-approximation property of `(I_h v)'` on `[a, b]` (`a ≤ b`): for every constant
`C : ℝ`, `(I_h v)'` minimizes the squared `L²` distance to `v'` among constants. -/
theorem integral_sub_deriv_endpointAffineInterp_sq_le_const {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') (C : ℝ) :
    (∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x) ^ 2) ≤
      ∫ x in a..b, (v' x - C) ^ 2 := by
  rw [integral_sub_const_sq_eq_add_endpointSlope hab hv C]
  have hnonneg : 0 ≤ (b - a) * (endpointSlope a b v - C) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
  linarith

/-- Squared `L²` stability of the `P₁` interpolation derivative error on `[a, b]` (`a ≤ b`):
`∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x) ^ 2 ≤ ∫ x in a..b, v' x ^ 2`
(`\label{lemmaA2}`). -/
theorem integral_sub_deriv_endpointAffineInterp_sq_le {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    (∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x) ^ 2) ≤
      ∫ x in a..b, v' x ^ 2 := by
  simpa using integral_sub_deriv_endpointAffineInterp_sq_le_const hab hv 0

/-- Square-root `L²`-norm stability of the `P₁` interpolation derivative error on `[a, b]`
(`a ≤ b`). -/
theorem sqrt_integral_sub_deriv_endpointAffineInterp_sq_le {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    Real.sqrt (∫ x in a..b, (v' x - deriv (endpointAffineInterp a b v) x) ^ 2) ≤
      Real.sqrt (∫ x in a..b, v' x ^ 2) :=
  Real.sqrt_le_sqrt (integral_sub_deriv_endpointAffineInterp_sq_le hab hv)

/-- Equivalence between `MeasureTheory.lpNorm g 2 (volume.restrict (Ioo a b))` and
`Real.sqrt (∫ x in a..b, g x ^ 2)` for `g ∈ L²((a, b))` when `a ≤ b`. -/
theorem lpNorm_two_restrict_Ioo_eq_sqrt_integral_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    lpNorm g 2 (volume.restrict (Ioo a b)) = Real.sqrt (∫ x in a..b, g x ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_eq_rpow, one_div, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

private lemma memLp_sub_deriv_endpointAffineInterp {a b : ℝ} {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    MemLp (fun x ↦ v' x - deriv (endpointAffineInterp a b v) x) 2 (volume.restrict (Ioo a b)) := by
  have hc : MemLp (fun x ↦ deriv (endpointAffineInterp a b v) x) 2 (volume.restrict (Ioo a b)) := by
    simp_rw [deriv_endpointAffineInterp]
    exact memLp_two_of_continuousOn_Icc continuousOn_const
  exact hv.memLp.sub hc

/-- Real `L²((a, b))` norm (`MeasureTheory.lpNorm`) formulation of the endpoint `P₁` derivative
error bound (`\label{lemmaA2}`) for `IsH1OnInterval a b v v'`. -/
theorem lpNorm_sub_deriv_endpointAffineInterp_le {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    lpNorm (fun x ↦ v' x - deriv (endpointAffineInterp a b v) x) 2 (volume.restrict (Ioo a b)) ≤
      lpNorm v' 2 (volume.restrict (Ioo a b)) := by
  rw [lpNorm_two_restrict_Ioo_eq_sqrt_integral_sq hab (memLp_sub_deriv_endpointAffineInterp hv),
    lpNorm_two_restrict_Ioo_eq_sqrt_integral_sq hab hv.memLp]
  exact sqrt_integral_sub_deriv_endpointAffineInterp_sq_le hab hv

/-- Extended `L²((a, b))` seminorm (`MeasureTheory.eLpNorm`) formulation of the endpoint `P₁`
derivative error bound (`\label{lemmaA2}`) for `IsH1OnInterval a b v v'`. -/
theorem eLpNorm_sub_deriv_endpointAffineInterp_le {a b : ℝ} (hab : a ≤ b) {v v' : ℝ → ℝ}
    (hv : IsH1OnInterval a b v v') :
    eLpNorm (fun x ↦ v' x - deriv (endpointAffineInterp a b v) x) 2 (volume.restrict (Ioo a b)) ≤
      eLpNorm v' 2 (volume.restrict (Ioo a b)) := by
  rw [← ofReal_lpNorm (memLp_sub_deriv_endpointAffineInterp hv), ← ofReal_lpNorm hv.memLp]
  exact ENNReal.ofReal_le_ofReal (lpNorm_sub_deriv_endpointAffineInterp_le hab hv)

end Papers.arxiv_1112_5480

end
