module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sariel Har-Peled, "On the Expected
   Complexity of Random Convex Hulls", arXiv:1111.5340, https://arxiv.org/abs/1111.5340.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_5340.DirectionStaircase

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Line Arrangements and Polygonal Boundary Decomposition

This module proves that finite convex hulls and generalized `D`-convex hulls (with
`directionDensity D < π`) are determined by finite planar line arrangements (`IsDeterminedByLines`),
and that every closed bounded arrangement-determined planar set is a polygonal set
(`IsPolygonalSet`) with finite vertex set, zero boundary area, and locally conical neighborhoods.

## Main results

* `lineOf`, `IsDeterminedByLines`, `exists_lines_convexHull`, `exists_lines_dConvexHull`.
* `arrangementVertices`, `finite_arrangementVertices`, `local_cone_of_isDeterminedByLines`.
* `frontier_subset_lines_of_isDeterminedByLines`, `volume_lineOf_eq_zero`.
* `isFlatBoundaryPoint_of_not_arrangementVertex`, `isPolygonalSet_of_isDeterminedByLines`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-! ### Finite line arrangements and polygonal boundary decomposition -/

/-- The affine line `{x ∈ ℝ² | det2 l.1 x = l.2}` determined by `l = (u, c)`. -/
def lineOf (l : Plane × ℝ) : Set Plane := {x : Plane | det2 l.1 x = l.2}

/-- Membership in `lineOf`. -/
theorem mem_lineOf_iff {l : Plane × ℝ} {x : Plane} : x ∈ lineOf l ↔ det2 l.1 x = l.2 := by rfl

/-- A set `C ⊆ ℝ²` is determined by a finite line arrangement `ℒ` if membership in `C` depends only
on the strict-sign / zero pattern of `det2 l.1 x - l.2` over `l ∈ ℒ`. -/
def IsDeterminedByLines (ℒ : Finset (Plane × ℝ)) (C : Set Plane) : Prop :=
  ∀ x y : Plane,
    (∀ l ∈ ℒ, (det2 l.1 x < l.2 ↔ det2 l.1 y < l.2) ∧ (det2 l.1 x = l.2 ↔ det2 l.1 y = l.2)) →
    (x ∈ C ↔ y ∈ C)

/-- Enlarging the line arrangement preserves `IsDeterminedByLines`. -/
theorem IsDeterminedByLines.mono {ℒ₁ ℒ₂ : Finset (Plane × ℝ)} {C : Set Plane}
    (hsub : ℒ₁ ⊆ ℒ₂) (hC : IsDeterminedByLines ℒ₁ C) : IsDeterminedByLines ℒ₂ C :=
  fun x y h ↦ hC x y fun l hl ↦ h l (hsub hl)

/-- Closed half-plane `{x | det2 l.1 x ≤ l.2}` is determined by any arrangement containing `l`. -/
theorem isDeterminedByLines_le {ℒ : Finset (Plane × ℝ)} {l : Plane × ℝ} (hl : l ∈ ℒ) :
    IsDeterminedByLines ℒ {x : Plane | det2 l.1 x ≤ l.2} := fun x y h ↦ by
  have ⟨h1, h2⟩ := h l hl
  simp only [mem_ofPred_eq, le_iff_lt_or_eq, h1, h2]

/-- Closed half-plane `{x | l.2 ≤ det2 l.1 x}` is determined by any arrangement containing `l`. -/
theorem isDeterminedByLines_ge {ℒ : Finset (Plane × ℝ)} {l : Plane × ℝ} (hl : l ∈ ℒ) :
    IsDeterminedByLines ℒ {x : Plane | l.2 ≤ det2 l.1 x} := fun x y h ↦ by
  have ⟨h1, _⟩ := h l hl
  simp only [mem_ofPred_eq, ← not_lt, h1]

/-- `IsDeterminedByLines` is closed under intersections. -/
theorem IsDeterminedByLines.inter {ℒ : Finset (Plane × ℝ)} {A B : Set Plane}
    (hA : IsDeterminedByLines ℒ A) (hB : IsDeterminedByLines ℒ B) :
    IsDeterminedByLines ℒ (A ∩ B) := fun x y h ↦ by
  simp only [mem_inter_iff, hA x y h, hB x y h]

/-- `IsDeterminedByLines` is closed under indexed intersections. -/
theorem IsDeterminedByLines.iInter {ι : Sort*} {ℒ : Finset (Plane × ℝ)} {A : ι → Set Plane}
    (hA : ∀ i, IsDeterminedByLines ℒ (A i)) :
    IsDeterminedByLines ℒ (⋂ i, A i) := fun x y h ↦ by
  simp only [mem_iInter]
  exact forall_congr' fun i ↦ hA i x y h

/-- `IsDeterminedByLines` is closed under indexed unions. -/
theorem IsDeterminedByLines.iUnion {ι : Sort*} {ℒ : Finset (Plane × ℝ)} {A : ι → Set Plane}
    (hA : ∀ i, IsDeterminedByLines ℒ (A i)) :
    IsDeterminedByLines ℒ (⋃ i, A i) := fun x y h ↦ by
  simp only [mem_iUnion]
  exact exists_congr fun i ↦ hA i x y h

/-- Two unit vectors with vanishing determinant are equal or opposite. -/
theorem eq_or_eq_neg_of_det2_eq_zero {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hdet : det2 u v = 0) : v = u ∨ v = -u := by
  have hsin : Real.sin (ccwAngle u v) = 0 := by rw [← det2_eq_sin_ccwAngle hu hv, hdet]
  have hpos := ccwAngle_pos u v
  have hle := ccwAngle_le_two_pi u v
  by_cases hlt : ccwAngle u v < Real.pi
  · exact absurd (Real.sin_pos_of_pos_of_lt_pi hpos hlt) (by linarith)
  by_cases heq : ccwAngle u v = Real.pi
  · right
    have h1 := planarRot_ccwAngle_eq hu hv
    have h2 := planarRot_ccwAngle_eq hu (show ‖-u‖ = 1 by rw [norm_neg]; exact hu)
    rw [ccwAngle_neg_self hu, ← heq, h1] at h2
    exact h2
  · have hgt : Real.pi < ccwAngle u v := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    by_cases h2pi : ccwAngle u v = 2 * Real.pi
    · left
      have h1 := planarRot_ccwAngle_eq hu hv
      rw [h2pi] at h1
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
      rw [hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at h1
      exact h1.symm
    · have hlt2 : ccwAngle u v < 2 * Real.pi := lt_of_le_of_ne hle h2pi
      have hneg : Real.sin (ccwAngle u v) < 0 := by
        rw [show ccwAngle u v = (ccwAngle u v - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := ccwAngle u v - Real.pi)
          (by linarith) (by linarith)]
      linarith

/-- If `det2 u x = 0` with `‖u‖ = 1`, then `x = (inner ℝ u x) • u`. -/
theorem eq_inner_smul_of_det2_eq_zero {u x : Plane} (hu : ‖u‖ = 1) (hdet : det2 u x = 0) :
    x = (inner ℝ u x) • u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hinner : inner ℝ u x = u 0 * x 0 + u 1 * x 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [det2_eq] at hdet
  ext k; fin_cases k
  · change x 0 = ((inner ℝ u x) • u) 0
    rw [PiLp.smul_apply, smul_eq_mul, hinner]
    linear_combination -x 0 * hsq - u 1 * hdet
  · change x 1 = ((inner ℝ u x) • u) 1
    rw [PiLp.smul_apply, smul_eq_mul, hinner]
    linear_combination -x 1 * hsq + u 0 * hdet

/-- A unit-direction line `(u, c)` is a *canonical hull line* for `(D, S)` if it passes through
some `s ∈ S` with direction equal to an axis vector, a normalized pairwise difference
`±(s₂ - s₁) / ‖s₂ - s₁‖` or its `π / 2` rotation, or a vector of a `D`-pair. -/
def IsCanonicalHullLine (D S : Set Plane) (l : Plane × ℝ) : Prop :=
  ∃ s ∈ S, l.2 = det2 l.1 s ∧
    (l.1 = unitDir 0 ∨ l.1 = unitDir (Real.pi / 2) ∨
      (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
        let u := (‖s₂ - s₁‖)⁻¹ • (s₂ - s₁)
        l.1 = u ∨ l.1 = -u ∨ l.1 = EuclideanGeometry.planarRot (Real.pi / 2) u) ∨
      (∃ v₁ v₂, IsDPair D v₁ v₂ ∧ (l.1 = v₁ ∨ l.1 = v₂)))

/-- Characterization of `IsCanonicalHullLine`. -/
theorem isCanonicalHullLine_iff {D S : Set Plane} {l : Plane × ℝ} :
    IsCanonicalHullLine D S l ↔
      ∃ s ∈ S, l.2 = det2 l.1 s ∧
        (l.1 = unitDir 0 ∨ l.1 = unitDir (Real.pi / 2) ∨
          (∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
            let u := (‖s₂ - s₁‖)⁻¹ • (s₂ - s₁)
            l.1 = u ∨ l.1 = -u ∨ l.1 = EuclideanGeometry.planarRot (Real.pi / 2) u) ∨
          (∃ v₁ v₂, IsDPair D v₁ v₂ ∧ (l.1 = v₁ ∨ l.1 = v₂))) := by rfl

/-- Every finite planar convex hull `convexHull ℝ S` is determined by a finite arrangement of
canonical unit-direction lines. -/
theorem exists_lines_convexHull {S : Set Plane} (hS : S.Finite) :
    ∃ ℒ : Finset (Plane × ℝ), (∀ l ∈ ℒ, ‖l.1‖ = 1) ∧
      (∀ l ∈ ℒ, IsCanonicalHullLine ∅ S l) ∧ IsDeterminedByLines ℒ (convexHull ℝ S) := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    refine ⟨∅, by simp, by simp, fun x y _ ↦ by simp [hSne]⟩
  let Sf : Finset Plane := hS.toFinset
  let axisLines : Finset (Plane × ℝ) :=
    Sf.image (fun s ↦ (unitDir 0, det2 (unitDir 0) s)) ∪
    Sf.image (fun s ↦ (unitDir (Real.pi / 2), det2 (unitDir (Real.pi / 2)) s))
  let pairDirs : Finset Plane :=
    (Sf ×ˢ Sf).filter (fun p ↦ p.1 ≠ p.2) |>.image
      (fun p ↦ (‖p.2 - p.1‖)⁻¹ • (p.2 - p.1))
  let allDirs : Finset Plane :=
    pairDirs ∪ pairDirs.image (fun u ↦ -u) ∪
      pairDirs.image (fun u ↦ EuclideanGeometry.planarRot (Real.pi / 2) u)
  let pairLines : Finset (Plane × ℝ) :=
    (allDirs ×ˢ Sf).image (fun p ↦ (p.1, det2 p.1 p.2))
  let ℒ : Finset (Plane × ℝ) := axisLines ∪ pairLines
  have hnorm_pair : ∀ u ∈ pairDirs, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨s₁, s₂⟩, hmem, rfl⟩
    have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hmem).2)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hnorm_all : ∀ u ∈ allDirs, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hnorm_pair u h1
      · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
        rw [norm_neg]; exact hnorm_pair v hv
    · rcases Finset.mem_image.mp h3 with ⟨v, hv, rfl⟩
      obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one (hnorm_pair v hv)
      rw [planarRot_unitDir]; exact norm_unitDir _
  have hℒ_norm : ∀ l ∈ ℒ, ‖l.1‖ = 1 := by
    intro l hl
    rcases Finset.mem_union.mp hl with hax | hpr
    · rcases Finset.mem_union.mp hax with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩; exact norm_unitDir 0
      · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; exact norm_unitDir (Real.pi / 2)
    · rcases Finset.mem_image.mp hpr with ⟨⟨u, s⟩, hmem, rfl⟩
      exact hnorm_all u (Finset.mem_product.mp hmem).1
  have hℒ_canon : ∀ l ∈ ℒ, IsCanonicalHullLine ∅ S l := by
    intro l hl
    rcases Finset.mem_union.mp hl with hax | hpr
    · rcases Finset.mem_union.mp hax with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨s, hs, rfl⟩
        exact ⟨s, hS.mem_toFinset.mp hs, rfl, Or.inl rfl⟩
      · rcases Finset.mem_image.mp h1 with ⟨s, hs, rfl⟩
        exact ⟨s, hS.mem_toFinset.mp hs, rfl, Or.inr (Or.inl rfl)⟩
    · rcases Finset.mem_image.mp hpr with ⟨⟨u, s⟩, hmem, rfl⟩
      obtain ⟨hu, hs⟩ := Finset.mem_product.mp hmem
      refine ⟨s, hS.mem_toFinset.mp hs, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
      rcases Finset.mem_union.mp hu with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨⟨s₁, s₂⟩, hp, rfl⟩
          obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hp
          obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp hp'
          exact ⟨s₁, hS.mem_toFinset.mp hs₁, s₂, hS.mem_toFinset.mp hs₂, hne, Or.inl rfl⟩
        · rcases Finset.mem_image.mp h2 with ⟨v, hv, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨⟨s₁, s₂⟩, hp, rfl⟩
          obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hp
          obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp hp'
          exact ⟨s₁, hS.mem_toFinset.mp hs₁, s₂, hS.mem_toFinset.mp hs₂, hne, Or.inr (Or.inl rfl)⟩
      · rcases Finset.mem_image.mp h3 with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨⟨s₁, s₂⟩, hp, rfl⟩
        obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hs₁, hs₂⟩ := Finset.mem_product.mp hp'
        exact ⟨s₁, hS.mem_toFinset.mp hs₁, s₂, hS.mem_toFinset.mp hs₂, hne,
          Or.inr (Or.inr rfl)⟩
  refine ⟨ℒ, hℒ_norm, hℒ_canon, ?_⟩
  -- Case 1: `S` is a singleton `{s₀}`
  by_cases hsing : ∃ s₀ ∈ S, ∀ s ∈ S, s = s₀
  · obtain ⟨s₀, hs₀, hall⟩ := hsing
    have hSeq : S = {s₀} := by
      ext s; exact ⟨fun hs ↦ hall s hs, fun hs ↦ hs ▸ hs₀⟩
    rw [hSeq, convexHull_singleton]
    have hl0 : (unitDir 0, det2 (unitDir 0) s₀) ∈ ℒ :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hs₀)))
    have hl1 : (unitDir (Real.pi / 2), det2 (unitDir (Real.pi / 2)) s₀) ∈ ℒ :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hs₀)))
    intro x y hxy
    have h0 := (hxy _ hl0).2
    have h1 := (hxy _ hl1).2
    have hcoord : ∀ z : Plane, z = s₀ ↔
        det2 (unitDir 0) z = det2 (unitDir 0) s₀ ∧
        det2 (unitDir (Real.pi / 2)) z = det2 (unitDir (Real.pi / 2)) s₀ := fun z ↦ by
      simp only [det2_eq, unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul, zero_mul, sub_zero, zero_sub, neg_inj]
      constructor
      · intro hz; subst hz; exact ⟨rfl, rfl⟩
      · rintro ⟨hz1, hz0⟩; ext k; fin_cases k <;> assumption
    simp only [mem_singleton_iff, hcoord, h0, h1]
  -- Otherwise `S` contains at least two distinct points `s₁ ≠ s₂`
  obtain ⟨s₁, hs₁⟩ := hSne
  have hex2 : ∃ s₂ ∈ S, s₁ ≠ s₂ := by
    by_contra hno; push Not at hno
    exact hsing ⟨s₁, hs₁, fun s hs ↦ (hno s hs).symm⟩
  obtain ⟨s₂, hs₂, hs12⟩ := hex2
  let u₀ : Plane := (‖s₂ - s₁‖)⁻¹ • (s₂ - s₁)
  have hu₀_mem : u₀ ∈ pairDirs := Finset.mem_image.mpr
    ⟨(s₁, s₂), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr hs₁, hS.mem_toFinset.mpr hs₂⟩, hs12⟩, rfl⟩
  have hu₀_n : ‖u₀‖ = 1 := hnorm_pair u₀ hu₀_mem
  -- Case 2: `S` is collinear along the line through `s₁, s₂`
  by_cases hcoll : ∀ s ∈ S, det2 u₀ (s - s₁) = 0
  · let u₀p : Plane := EuclideanGeometry.planarRot (Real.pi / 2) u₀
    have hu₀p_mem : u₀p ∈ allDirs := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu₀_mem)
    have hdet_u₀ : det2 u₀ u₀p = 1 := by
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₀_n
      dsimp only [u₀p]
      rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
      simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
    have hSf_ne : Sf.Nonempty := ⟨s₁, hS.mem_toFinset.mpr hs₁⟩
    obtain ⟨smin, hsmin_f, hsmin_le⟩ := Sf.exists_min_image (fun s ↦ det2 u₀p s) hSf_ne
    obtain ⟨smax, hsmax_f, hsmax_ge⟩ := Sf.exists_max_image (fun s ↦ det2 u₀p s) hSf_ne
    have hsminS : smin ∈ S := hS.mem_toFinset.mp hsmin_f
    have hsmaxS : smax ∈ S := hS.mem_toFinset.mp hsmax_f
    have hCH_eq : convexHull ℝ S =
        {x : Plane | det2 u₀ x = det2 u₀ s₁} ∩
        {x : Plane | det2 u₀p smin ≤ det2 u₀p x} ∩
        {x : Plane | det2 u₀p x ≤ det2 u₀p smax} := by
      apply Subset.antisymm
      · refine convexHull_min (fun s hs ↦ ?_) ?_
        · have h0 : det2 u₀ s = det2 u₀ s₁ := by
            have := hcoll s hs; rw [det2_sub_right] at this; linarith
          exact ⟨⟨h0, hsmin_le s (hS.mem_toFinset.mpr hs)⟩, hsmax_ge s (hS.mem_toFinset.mpr hs)⟩
        · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · change det2 u₀ (a • z₁ + b • z₂) = det2 u₀ s₁
            rw [det2_add_right, det2_smul_right', det2_smul_right', hz₁.1.1, hz₂.1.1]
            linear_combination (det2 u₀ s₁) * hab
          · change det2 u₀p smin ≤ det2 u₀p (a • z₁ + b • z₂)
            rw [det2_add_right, det2_smul_right', det2_smul_right']
            have h1 : det2 u₀p smin ≤ det2 u₀p z₁ := hz₁.1.2
            have h2 : det2 u₀p smin ≤ det2 u₀p z₂ := hz₂.1.2
            have hm1 := mul_le_mul_of_nonneg_left h1 ha
            have hm2 := mul_le_mul_of_nonneg_left h2 hb
            have hsum : a * det2 u₀p smin + b * det2 u₀p smin = det2 u₀p smin := by
              rw [← add_mul, hab, one_mul]
            linarith
          · change det2 u₀p (a • z₁ + b • z₂) ≤ det2 u₀p smax
            rw [det2_add_right, det2_smul_right', det2_smul_right']
            have h1 : det2 u₀p z₁ ≤ det2 u₀p smax := hz₁.2
            have h2 : det2 u₀p z₂ ≤ det2 u₀p smax := hz₂.2
            have hm1 := mul_le_mul_of_nonneg_left h1 ha
            have hm2 := mul_le_mul_of_nonneg_left h2 hb
            have hsum : a * det2 u₀p smax + b * det2 u₀p smax = det2 u₀p smax := by
              rw [← add_mul, hab, one_mul]
            linarith
      · rintro x ⟨⟨hx0, hxmin⟩, hxmax⟩
        change det2 u₀ x = det2 u₀ s₁ at hx0
        change det2 u₀p smin ≤ det2 u₀p x at hxmin
        change det2 u₀p x ≤ det2 u₀p smax at hxmax
        have hinj : ∀ y z : Plane, det2 u₀ y = det2 u₀ z → det2 u₀p y = det2 u₀p z → y = z := by
          intro y z h1 h2
          have hsub1 : det2 u₀ (y - z) = 0 := by rw [det2_sub_right, h1, sub_self]
          have hsub2 : det2 u₀p (y - z) = 0 := by rw [det2_sub_right, h2, sub_self]
          have hcr := det2_plucker u₀ u₀p (y - z)
          rw [hdet_u₀, one_smul, det2_comm u₀ (y - z), hsub1, neg_zero, zero_smul,
            hsub2, zero_smul, zero_add, zero_add] at hcr
          exact sub_eq_zero.mp hcr
        have hsmin0 : det2 u₀ smin = det2 u₀ s₁ := by
          have := hcoll smin hsminS; rw [det2_sub_right] at this; linarith
        have hsmax0 : det2 u₀ smax = det2 u₀ s₁ := by
          have := hcoll smax hsmaxS; rw [det2_sub_right] at this; linarith
        by_cases hdegen : det2 u₀p smin = det2 u₀p smax
        · have hx_eq : x = smin := hinj x smin (by linarith) (by linarith)
          rw [hx_eq]; exact subset_convexHull ℝ S hsminS
        · have hdiff_pos : 0 < det2 u₀p smax - det2 u₀p smin := by
            have := hsmin_le smax hsmax_f
            exact lt_of_le_of_ne (by linarith) (fun h ↦ hdegen (by linarith))
          let t : ℝ := (det2 u₀p x - det2 u₀p smin) / (det2 u₀p smax - det2 u₀p smin)
          have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff_pos.le
          have ht1 : t ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
          have hx_eq : x = (1 - t) • smin + t • smax := by
            refine hinj x ((1 - t) • smin + t • smax) ?_ ?_
            · rw [det2_add_right, det2_smul_right', det2_smul_right', hsmin0, hsmax0]
              linarith
            · rw [det2_add_right, det2_smul_right', det2_smul_right']
              dsimp only [t]; field_simp [hdiff_pos.ne']; ring
          rw [hx_eq]
          exact convex_convexHull ℝ S (subset_convexHull ℝ S hsminS)
            (subset_convexHull ℝ S hsmaxS) (by linarith) ht0 (by ring)
    rw [hCH_eq]
    have hl1 : (u₀, det2 u₀ s₁) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(u₀, s₁), Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu₀_mem),
        hS.mem_toFinset.mpr hs₁⟩, rfl⟩)
    have hl2 : (u₀p, det2 u₀p smin) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(u₀p, smin), Finset.mem_product.mpr ⟨hu₀p_mem, hsmin_f⟩, rfl⟩)
    have hl3 : (u₀p, det2 u₀p smax) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(u₀p, smax), Finset.mem_product.mpr ⟨hu₀p_mem, hsmax_f⟩, rfl⟩)
    have hEq_det : IsDeterminedByLines ℒ {x : Plane | det2 u₀ x = det2 u₀ s₁} :=
      fun x y hxy ↦ (hxy _ hl1).2
    exact (hEq_det.inter (isDeterminedByLines_ge hl2)).inter (isDeterminedByLines_le hl3)
  -- Case 3: `S` is non-collinear (full-dimensional): `convexHull ℝ S` is the intersection of
  -- supporting closed half-planes from `ℒ`
  push Not at hcoll
  obtain ⟨s₃, hs₃, hs3_ne⟩ := hcoll
  let H : Set Plane := ⋂ l ∈ ℒ, ⋂ (_ : ∀ s ∈ S, det2 l.1 s ≤ l.2), {x : Plane | det2 l.1 x ≤ l.2}
  have hH_det : IsDeterminedByLines ℒ H :=
    IsDeterminedByLines.iInter fun l ↦ IsDeterminedByLines.iInter fun hl ↦
      IsDeterminedByLines.iInter fun _ ↦ isDeterminedByLines_le hl
  suffices hEq : convexHull ℝ S = H by rwa [hEq]
  apply Subset.antisymm
  · refine subset_iInter fun l ↦ subset_iInter fun _ ↦ subset_iInter fun hle ↦ ?_
    refine convexHull_min hle ?_
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change det2 l.1 z₁ ≤ l.2 at hz₁
    change det2 l.1 z₂ ≤ l.2 at hz₂
    change det2 l.1 (a • z₁ + b • z₂) ≤ l.2
    rw [det2_add_right, det2_smul_right', det2_smul_right']
    have hm1 := mul_le_mul_of_nonneg_left hz₁ ha
    have hm2 := mul_le_mul_of_nonneg_left hz₂ hb
    have hsum : a * l.2 + b * l.2 = l.2 := by rw [← add_mul, hab, one_mul]
    linarith
  · intro x hxH
    by_contra hxnot
    have hxH' : ∀ l ∈ ℒ, (∀ s ∈ S, det2 l.1 s ≤ l.2) → det2 l.1 x ≤ l.2 := fun l hl hle ↦
      mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hxH l) hl) hle
    have hCH_closed : IsClosed (convexHull ℝ S) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS).isClosed
    obtain ⟨f, u_sep, hf_lt, hfx⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ S) hCH_closed hxnot
    let w : Plane := EuclideanGeometry.planarPoint
      (f (unitDir (Real.pi / 2))) (-f (unitDir 0))
    have hfw : ∀ y : Plane, det2 w y = f y := by
      intro y
      have hy : y = y 0 • unitDir 0 + y 1 • unitDir (Real.pi / 2) := by
        ext k; fin_cases k <;> simp [unitDir_apply_zero, unitDir_apply_one]
      conv_rhs => rw [hy]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, det2_eq]
      simp [w, EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
      ring
    have hw_ne : w ≠ 0 := by
      intro hz
      have h1 : det2 w s₁ = 0 := by rw [hz, det2_eq]; simp
      have h2 : det2 w x = 0 := by rw [hz, det2_eq]; simp
      linarith [hfw s₁, hfw x, hf_lt s₁ (subset_convexHull ℝ S hs₁)]
    let w₀ : Plane := (‖w‖)⁻¹ • w
    have hw₀_n : ‖w₀‖ = 1 := by
      dsimp only [w₀]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hw₀_sep : ∀ s ∈ S, det2 w₀ s < det2 w₀ x := fun s hs ↦ by
      dsimp only [w₀]; rw [det2_smul_left', det2_smul_left', hfw s, hfw x]
      exact mul_lt_mul_of_pos_left ((hf_lt s (subset_convexHull ℝ S hs)).trans hfx)
        (inv_pos.mpr (norm_pos_iff.mpr hw_ne))
    have hSf_ne : Sf.Nonempty := ⟨s₁, hS.mem_toFinset.mpr hs₁⟩
    obtain ⟨p₁, hp₁_f, hp₁_max⟩ := Sf.exists_max_image (fun s ↦ det2 w₀ s) hSf_ne
    have hp₁S : p₁ ∈ S := hS.mem_toFinset.mp hp₁_f
    let T : Finset Plane := Sf.erase p₁
    have hT_ne : T.Nonempty := by
      by_cases h1 : s₁ = p₁
      · exact ⟨s₂, Finset.mem_erase.mpr ⟨h1 ▸ hs12.symm, hS.mem_toFinset.mpr hs₂⟩⟩
      · exact ⟨s₁, Finset.mem_erase.mpr ⟨h1, hS.mem_toFinset.mpr hs₁⟩⟩
    let dirOf : Plane → Plane := fun s ↦ (‖s - p₁‖)⁻¹ • (s - p₁)
    have hdir_n : ∀ s ∈ T, ‖dirOf s‖ = 1 := fun s hs ↦ by
      have hne : s - p₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1
      dsimp only [dirOf]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hdir_ang_ge : ∀ s ∈ T, Real.pi ≤ ccwAngle w₀ (dirOf s) := fun s hs ↦ by
      have hsS : s ∈ S := hS.mem_toFinset.mp (Finset.mem_erase.mp hs).2
      have hle : det2 w₀ (dirOf s) ≤ 0 := by
        dsimp only [dirOf]; rw [det2_smul_right', det2_sub_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (by linarith [hp₁_max s (hS.mem_toFinset.mpr hsS)])
      rw [det2_eq_sin_ccwAngle hw₀_n (hdir_n s hs)] at hle
      by_contra hlt
      linarith [Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos w₀ (dirOf s)) (not_le.mp hlt)]
    obtain ⟨sL, hsL_T, hsL_min⟩ := T.exists_min_image (fun s ↦ ccwAngle w₀ (dirOf s)) hT_ne
    obtain ⟨sR, hsR_T, hsR_max⟩ := T.exists_max_image (fun s ↦ ccwAngle w₀ (dirOf s)) hT_ne
    have hsL_S : sL ∈ S := hS.mem_toFinset.mp (Finset.mem_erase.mp hsL_T).2
    have hsR_S : sR ∈ S := hS.mem_toFinset.mp (Finset.mem_erase.mp hsR_T).2
    have hθ_lt : ccwAngle w₀ (dirOf sL) < ccwAngle w₀ (dirOf sR) := by
      refine lt_of_le_of_ne (hsL_min sR hsR_T) fun heq ↦ ?_
      -- If all points of `T` share an angle from `p₁`, `S` is collinear, contradicting `s₃`
      have hcol_p : ∀ s ∈ S, det2 (dirOf sL) (s - p₁) = 0 := by
        intro s hs
        by_cases hsp : s = p₁
        · rw [hsp, sub_self, det2_eq]; simp
        · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsp, hS.mem_toFinset.mpr hs⟩
          have hang_eq : ccwAngle w₀ (dirOf s) = ccwAngle w₀ (dirOf sL) :=
            le_antisymm (heq ▸ hsR_max s hsT) (hsL_min s hsT)
          have hdir_eq : dirOf s = dirOf sL := by
            have h1 := planarRot_ccwAngle_eq hw₀_n (hdir_n s hsT)
            have h2 := planarRot_ccwAngle_eq hw₀_n (hdir_n sL hsL_T)
            rw [← h1, ← h2, hang_eq]
          have hsmul : s - p₁ = ‖s - p₁‖ • dirOf sL := by
            rw [← hdir_eq]; dsimp only [dirOf]
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsp)), one_smul]
          rw [hsmul, det2_smul_right', det2_self, mul_zero]
      have hd12 : det2 (dirOf sL) (s₂ - s₁) = 0 := by
        rw [show s₂ - s₁ = (s₂ - p₁) - (s₁ - p₁) by abel, det2_sub_right, hcol_p s₂ hs₂,
          hcol_p s₁ hs₁, sub_zero]
      have hd13 : det2 (dirOf sL) (s₃ - s₁) = 0 := by
        rw [show s₃ - s₁ = (s₃ - p₁) - (s₁ - p₁) by abel, det2_sub_right, hcol_p s₃ hs₃,
          hcol_p s₁ hs₁, sub_zero]
      have hu₀_eq := eq_or_eq_neg_of_det2_eq_zero (hdir_n sL hsL_T) hu₀_n
        (by dsimp only [u₀]; rw [det2_smul_right', hd12, mul_zero])
      rcases hu₀_eq with h1 | h1
      · exact hs3_ne (h1 ▸ hd13)
      · exact hs3_ne (by rw [h1, det2_neg_left, hd13, neg_zero])
    obtain ⟨φ₀, _, hφ₀⟩ := exists_unitDir_of_norm_eq_one hw₀_n
    have hdir_eq_u : ∀ s ∈ T, dirOf s = unitDir (φ₀ + ccwAngle w₀ (dirOf s)) := fun s hs ↦ by
      have hrot : EuclideanGeometry.planarRot (ccwAngle w₀ (dirOf s)) (unitDir φ₀) = dirOf s := by
        rw [← hφ₀]; exact planarRot_ccwAngle_eq hw₀_n (hdir_n s hs)
      rw [planarRot_unitDir, add_comm] at hrot
      exact hrot.symm
    let uL : Plane := -dirOf sL
    let uR : Plane := dirOf sR
    have huL_mem : (uL, det2 uL p₁) ∈ ℒ := by
      have hd : dirOf sL ∈ pairDirs := Finset.mem_image.mpr
        ⟨(p₁, sL), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp₁_f, hS.mem_toFinset.mpr hsL_S⟩,
            (Finset.mem_erase.mp hsL_T).1.symm⟩, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(uL, p₁), Finset.mem_product.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)),
            hp₁_f⟩, rfl⟩)
    have huR_mem : (uR, det2 uR p₁) ∈ ℒ := by
      have hd : dirOf sR ∈ pairDirs := Finset.mem_image.mpr
        ⟨(p₁, sR), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp₁_f, hS.mem_toFinset.mpr hsR_S⟩,
            (Finset.mem_erase.mp hsR_T).1.symm⟩, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(uR, p₁), Finset.mem_product.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hd), hp₁_f⟩, rfl⟩)
    have huL_le : ∀ s ∈ S, det2 uL s ≤ det2 uL p₁ := by
      intro s hs
      by_cases hsp : s = p₁
      · rw [hsp]
      · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsp, hS.mem_toFinset.mpr hs⟩
        have hsub : det2 uL (s - p₁) ≤ 0 := by
          have hs_eq : s - p₁ = ‖s - p₁‖ • dirOf s := by
            dsimp only [dirOf]
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsp)), one_smul]
          rw [hs_eq, det2_smul_right']
          refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
          dsimp only [uL]
          rw [det2_neg_left, hdir_eq_u sL hsL_T, hdir_eq_u s hsT, det2_unitDir_unitDir]
          have hlo : 0 ≤ ccwAngle w₀ (dirOf s) - ccwAngle w₀ (dirOf sL) := by
            linarith [hsL_min s hsT]
          have hhi : ccwAngle w₀ (dirOf s) - ccwAngle w₀ (dirOf sL) ≤ Real.pi := by
            linarith [ccwAngle_le_two_pi w₀ (dirOf s), hdir_ang_ge sL hsL_T]
          have hrew : φ₀ + ccwAngle w₀ (dirOf s) - (φ₀ + ccwAngle w₀ (dirOf sL)) =
              ccwAngle w₀ (dirOf s) - ccwAngle w₀ (dirOf sL) := by ring
          rw [hrew]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi]
        rw [det2_sub_right] at hsub; linarith
    have huR_le : ∀ s ∈ S, det2 uR s ≤ det2 uR p₁ := by
      intro s hs
      by_cases hsp : s = p₁
      · rw [hsp]
      · have hsT : s ∈ T := Finset.mem_erase.mpr ⟨hsp, hS.mem_toFinset.mpr hs⟩
        have hsub : det2 uR (s - p₁) ≤ 0 := by
          have hs_eq : s - p₁ = ‖s - p₁‖ • dirOf s := by
            dsimp only [dirOf]
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsp)), one_smul]
          rw [hs_eq, det2_smul_right']
          refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
          dsimp only [uR]
          rw [hdir_eq_u sR hsR_T, hdir_eq_u s hsT, det2_unitDir_unitDir]
          have hlo : 0 ≤ ccwAngle w₀ (dirOf sR) - ccwAngle w₀ (dirOf s) := by
            linarith [hsR_max s hsT]
          have hhi : ccwAngle w₀ (dirOf sR) - ccwAngle w₀ (dirOf s) ≤ Real.pi := by
            linarith [ccwAngle_le_two_pi w₀ (dirOf sR), hdir_ang_ge s hsT]
          rw [show φ₀ + ccwAngle w₀ (dirOf s) - (φ₀ + ccwAngle w₀ (dirOf sR)) =
              -(ccwAngle w₀ (dirOf sR) - ccwAngle w₀ (dirOf s)) by ring, Real.sin_neg]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi hlo hhi]
        rw [det2_sub_right] at hsub; linarith
    have hx_ne : x - p₁ ≠ 0 := by
      intro hz; have := hw₀_sep p₁ hp₁S; rw [sub_eq_zero.mp hz] at this; exact lt_irrefl _ this
    let dx : Plane := (‖x - p₁‖)⁻¹ • (x - p₁)
    have hdx_n : ‖dx‖ = 1 := by
      dsimp only [dx]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    have hdx_pos : 0 < det2 w₀ dx := by
      dsimp only [dx]; rw [det2_smul_right', det2_sub_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)) (by linarith [hw₀_sep p₁ hp₁S])
    have hθx_lt : ccwAngle w₀ dx < Real.pi := by
      rw [det2_eq_sin_ccwAngle hw₀_n hdx_n] at hdx_pos
      by_contra hge
      have hge' : Real.pi ≤ ccwAngle w₀ dx := not_lt.mp hge
      have hsin_le : Real.sin (ccwAngle w₀ dx) ≤ 0 := by
        rw [show ccwAngle w₀ dx = (ccwAngle w₀ dx - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle w₀ dx - Real.pi)
          (by linarith) (by linarith [ccwAngle_le_two_pi w₀ dx])]
      linarith
    have hdx_eq : dx = unitDir (φ₀ + ccwAngle w₀ dx) := by
      have hrot : EuclideanGeometry.planarRot (ccwAngle w₀ dx) (unitDir φ₀) = dx := by
        rw [← hφ₀]; exact planarRot_ccwAngle_eq hw₀_n hdx_n
      rw [planarRot_unitDir, add_comm] at hrot
      exact hrot.symm
    have hx_le_L : det2 uL x ≤ det2 uL p₁ := hxH' _ huL_mem huL_le
    have hx_le_R : det2 uR x ≤ det2 uR p₁ := hxH' _ huR_mem huR_le
    have hx_sub_L : det2 uL dx ≤ 0 := by
      dsimp only [dx]; rw [det2_smul_right', det2_sub_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
    have hx_sub_R : det2 uR dx ≤ 0 := by
      dsimp only [dx]; rw [det2_smul_right', det2_sub_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
    by_cases hcase : ccwAngle w₀ (dirOf sL) - Real.pi < ccwAngle w₀ dx
    · have hposL : 0 < det2 uL dx := by
        dsimp only [uL]
        rw [det2_neg_left, hdir_eq_u sL hsL_T, hdx_eq, det2_unitDir_unitDir]
        have hrew : φ₀ + ccwAngle w₀ dx - (φ₀ + ccwAngle w₀ (dirOf sL)) =
            (ccwAngle w₀ dx - (ccwAngle w₀ (dirOf sL) - Real.pi)) - Real.pi := by ring
        rw [hrew, Real.sin_sub_pi, neg_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [hdir_ang_ge sL hsL_T, hθx_lt])
      linarith
    · have hposR : 0 < det2 uR dx := by
        dsimp only [uR]
        rw [hdir_eq_u sR hsR_T, hdx_eq, det2_unitDir_unitDir]
        have hrew : φ₀ + ccwAngle w₀ dx - (φ₀ + ccwAngle w₀ (dirOf sR)) =
            (2 * Real.pi - (ccwAngle w₀ (dirOf sR) - ccwAngle w₀ dx)) - 2 * Real.pi := by ring
        rw [hrew, Real.sin_sub_two_pi]
        have hrew2 : 2 * Real.pi - (ccwAngle w₀ (dirOf sR) - ccwAngle w₀ dx) =
            Real.pi - (ccwAngle w₀ (dirOf sR) - ccwAngle w₀ dx - Real.pi) := by ring
        rw [hrew2, Real.sin_pi_sub]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
          (by linarith [ccwAngle_le_two_pi w₀ (dirOf sR), ccwAngle_pos w₀ dx])
      linarith

/-- For a closed nonempty direction set `D` with `directionDensity D < π` and finite `S ⊆ ℝ²`,
`dConvexHull D S` is determined by a finite arrangement of canonical unit-direction lines. -/
theorem exists_lines_dConvexHull {D S : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hne : D.Nonempty) (hα : directionDensity D < Real.pi) (hS : S.Finite) :
    ∃ ℒ : Finset (Plane × ℝ),
      (∀ l ∈ ℒ, ‖l.1‖ = 1) ∧ (∀ l ∈ ℒ, IsCanonicalHullLine D S l) ∧
        IsDeterminedByLines ℒ (dConvexHull D S) := by
  classical
  by_cases hSne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hemp : dConvexHull D ∅ = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      obtain ⟨v, hv⟩ := hne
      rw [mem_dConvexHull_iff]; push Not
      refine ⟨(fun y ↦ y + (x - EuclideanGeometry.planarRot (Real.pi / 2) v)) '' leftHalfPlane v,
        mem_directionTranslates_iff'.mpr ⟨leftHalfPlane v,
          mem_directionQuadrants_iff.mpr (Or.inl ⟨v, hv, Or.inl rfl⟩), _, rfl⟩,
        ⟨EuclideanGeometry.planarRot (Real.pi / 2) v, ?_, add_sub_cancel _ _⟩, by simp⟩
      rw [mem_leftHalfPlane_iff]
      obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
      rw [planarRot_unitDir, det2_unitDir_unitDir]
      simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
    refine ⟨∅, by simp, by simp, fun x y _ ↦ by simp [hSne, hemp]⟩
  obtain ⟨ℒ₀, hℒ₀_norm, hℒ₀_canon, hℒ₀_ch⟩ := exists_lines_convexHull hS
  have hact_fin := activeDPairs_finite hD hS
  let Af : Finset (Plane × Plane) := hact_fin.toFinset
  let Sf : Finset Plane := hS.toFinset
  let stairLines : Finset (Plane × ℝ) :=
    (Af ×ˢ Sf).image (fun q ↦ (q.1.1, det2 q.1.1 q.2)) ∪
    (Af ×ˢ Sf).image (fun q ↦ (q.1.2, det2 q.1.2 q.2))
  let ℒ : Finset (Plane × ℝ) := ℒ₀ ∪ stairLines
  have hℒ_norm : ∀ l ∈ ℒ, ‖l.1‖ = 1 := by
    intro l hl
    rcases Finset.mem_union.mp hl with h0 | hs
    · exact hℒ₀_norm l h0
    · rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨p, _⟩, hmem, rfl⟩
        have hp := (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp
          (Finset.mem_product.mp hmem).1)).1
        exact norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
      · rcases Finset.mem_image.mp h2 with ⟨⟨p, _⟩, hmem, rfl⟩
        have hp := (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp
          (Finset.mem_product.mp hmem).1)).1
        exact norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
  have hℒ_canon : ∀ l ∈ ℒ, IsCanonicalHullLine D S l := by
    intro l hl
    rcases Finset.mem_union.mp hl with h0 | hs
    · obtain ⟨s, hsS, hl2, hdir⟩ := hℒ₀_canon l h0
      refine ⟨s, hsS, hl2, ?_⟩
      rcases hdir with h | h | h | ⟨v₁, v₂, hp, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact False.elim (isDPair_iff.mp hp).1
    · rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨p, s⟩, hmem, rfl⟩
        obtain ⟨hp_m, hs_m⟩ := Finset.mem_product.mp hmem
        have hp := (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hp_m)).1
        exact ⟨s, hS.mem_toFinset.mp hs_m, rfl,
          Or.inr (Or.inr (Or.inr ⟨p.1, p.2, hp, Or.inl rfl⟩))⟩
      · rcases Finset.mem_image.mp h2 with ⟨⟨p, s⟩, hmem, rfl⟩
        obtain ⟨hp_m, hs_m⟩ := Finset.mem_product.mp hmem
        have hp := (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hp_m)).1
        exact ⟨s, hS.mem_toFinset.mp hs_m, rfl,
          Or.inr (Or.inr (Or.inr ⟨p.1, p.2, hp, Or.inr rfl⟩))⟩
  refine ⟨ℒ, hℒ_norm, hℒ_canon, ?_⟩
  have hEq : dConvexHull D S =
      convexHull ℝ S ∩
      (⋂ p : {p : Plane × Plane // p ∈ Af},
        ((⋃ s : {s : Plane // s ∈ Sf},
            {x : Plane | det2 p.1.1 s.1 ≤ det2 p.1.1 x} ∩
            {x : Plane | det2 p.1.2 s.1 ≤ det2 p.1.2 x}) ∩
         (⋃ s : {s : Plane // s ∈ Sf},
            {x : Plane | det2 p.1.1 x ≤ det2 p.1.1 s.1} ∩
            {x : Plane | det2 p.1.2 x ≤ det2 p.1.2 s.1}))) := by
    ext x
    rw [mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨hxCH, hact⟩
      refine ⟨hxCH, fun p ↦ ?_⟩
      have hp' := hact_fin.mem_toFinset.mp p.2
      obtain ⟨⟨s₁, hs₁, h11, h12⟩, ⟨s₂, hs₂, h21, h22⟩⟩ := hact p.1 hp'
      exact ⟨⟨s₁, hS.mem_toFinset.mpr hs₁, h11, h12⟩, ⟨s₂, hS.mem_toFinset.mpr hs₂, h21, h22⟩⟩
    · rintro ⟨hxCH, hact⟩
      refine ⟨hxCH, fun p hp ↦ ?_⟩
      obtain ⟨⟨s₁, hs₁, h11, h12⟩, ⟨s₂, hs₂, h21, h22⟩⟩ := hact ⟨p, hact_fin.mem_toFinset.mpr hp⟩
      exact ⟨⟨s₁, hS.mem_toFinset.mp hs₁, h11, h12⟩, ⟨s₂, hS.mem_toFinset.mp hs₂, h21, h22⟩⟩
  rw [hEq]
  refine (hℒ₀_ch.mono Finset.subset_union_left).inter
    (IsDeterminedByLines.iInter fun p ↦ (IsDeterminedByLines.iUnion fun s ↦ ?_).inter
      (IsDeterminedByLines.iUnion fun s ↦ ?_))
  · have hl1 : (p.1.1, det2 p.1.1 s.1) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(p.1, s.1), Finset.mem_product.mpr ⟨p.2, s.2⟩, rfl⟩))
    have hl2 : (p.1.2, det2 p.1.2 s.1) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p.1, s.1), Finset.mem_product.mpr ⟨p.2, s.2⟩, rfl⟩))
    exact (isDeterminedByLines_ge hl1).inter (isDeterminedByLines_ge hl2)
  · have hl1 : (p.1.1, det2 p.1.1 s.1) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(p.1, s.1), Finset.mem_product.mpr ⟨p.2, s.2⟩, rfl⟩))
    have hl2 : (p.1.2, det2 p.1.2 s.1) ∈ ℒ := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p.1, s.1), Finset.mem_product.mpr ⟨p.2, s.2⟩, rfl⟩))
    exact (isDeterminedByLines_le hl1).inter (isDeterminedByLines_le hl2)

/-- The finite set of intersection points of all non-parallel pairs of lines in `ℒ`. -/
noncomputable def arrangementVertices (ℒ : Finset (Plane × ℝ)) : Set Plane :=
  {v : Plane | ∃ l₁ ∈ ℒ, ∃ l₂ ∈ ℒ, det2 l₁.1 l₂.1 ≠ 0 ∧ v ∈ lineOf l₁ ∧ v ∈ lineOf l₂}

/-- Membership characterization of `arrangementVertices`. -/
theorem mem_arrangementVertices_iff {ℒ : Finset (Plane × ℝ)} {v : Plane} :
    v ∈ arrangementVertices ℒ ↔
      ∃ l₁ ∈ ℒ, ∃ l₂ ∈ ℒ, det2 l₁.1 l₂.1 ≠ 0 ∧ v ∈ lineOf l₁ ∧ v ∈ lineOf l₂ := by rfl

/-- `arrangementVertices ℒ` is finite for every finite line set `ℒ`. -/
theorem finite_arrangementVertices (ℒ : Finset (Plane × ℝ)) :
    (arrangementVertices ℒ).Finite := by
  classical
  let nonPar : Finset ((Plane × ℝ) × (Plane × ℝ)) :=
    (ℒ ×ˢ ℒ).filter fun q ↦ det2 q.1.1 q.2.1 ≠ 0
  let interPt : ((Plane × ℝ) × (Plane × ℝ)) → Plane := fun q ↦
    (-q.2.2 / det2 q.1.1 q.2.1) • q.1.1 + (q.1.2 / det2 q.1.1 q.2.1) • q.2.1
  refine (nonPar.image interPt).finite_toSet.subset ?_
  rintro v ⟨l₁, hl₁, l₂, hl₂, hdet, hv1, hv2⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(l₁, l₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hl₁, hl₂⟩, hdet⟩, ?_⟩)
  have hcr := det2_plucker l₁.1 l₂.1 v
  rw [det2_comm l₁.1 v, mem_lineOf_iff.mp hv1, mem_lineOf_iff.mp hv2] at hcr
  have hlin : det2 l₁.1 l₂.1 • v = (-l₂.2) • l₁.1 + l₁.2 • l₂.1 := by
    have h1 : det2 l₁.1 l₂.1 • v + (l₂.2 • l₁.1 + (-l₁.2) • l₂.1) = 0 := by
      calc det2 l₁.1 l₂.1 • v + (l₂.2 • l₁.1 + (-l₁.2) • l₂.1)
          = l₂.2 • l₁.1 + (-l₁.2) • l₂.1 + det2 l₁.1 l₂.1 • v := by abel
        _ = 0 := hcr
    have h2 := eq_neg_of_add_eq_zero_left h1
    rw [h2, neg_add, ← neg_smul, ← neg_smul, neg_neg]
  calc interPt (l₁, l₂)
      = (det2 l₁.1 l₂.1)⁻¹ • ((-l₂.2) • l₁.1 + l₁.2 • l₂.1) := by
          dsimp only [interPt]
          simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 l₁.1 l₂.1)⁻¹]
    _ = (det2 l₁.1 l₂.1)⁻¹ • (det2 l₁.1 l₂.1 • v) := by rw [← hlin]
    _ = v := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Around any point `v`, an arrangement-determined set `C` is radially conical inside a small
ball `Metric.ball v r` avoiding all lines of `ℒ` not passing through `v`. -/
theorem local_cone_of_isDeterminedByLines {ℒ : Finset (Plane × ℝ)} {C : Set Plane}
    (hnorm : ∀ l ∈ ℒ, ‖l.1‖ = 1) (hC : IsDeterminedByLines ℒ C) (v : Plane) :
    ∃ r > (0 : ℝ),
      (∀ l ∈ ℒ, det2 l.1 v ≠ l.2 → ∀ y ∈ Metric.ball v r,
        (det2 l.1 y < l.2 ↔ det2 l.1 v < l.2) ∧ det2 l.1 y ≠ l.2) ∧
      (∀ y ∈ Metric.ball v r, ∀ t : ℝ, 0 < t → v + t • (y - v) ∈ Metric.ball v r →
        (y ∈ C ↔ v + t • (y - v) ∈ C)) := by
  classical
  let off : Finset (Plane × ℝ) := ℒ.filter fun l ↦ det2 l.1 v ≠ l.2
  let dists : Finset ℝ := off.image fun l ↦ |det2 l.1 v - l.2|
  let r : ℝ := if hne : dists.Nonempty then (dists.min' hne) / 2 else 1
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with hne
    · obtain ⟨l, hl, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne)
      rw [← hmin_eq]
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hl).2))
    · exact zero_lt_one
  have hr_lt : ∀ l ∈ ℒ, det2 l.1 v ≠ l.2 → r < |det2 l.1 v - l.2| := by
    intro l hl hne_l
    have hmem : |det2 l.1 v - l.2| ∈ dists :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, hne_l⟩)
    have hne : dists.Nonempty := ⟨_, hmem⟩
    dsimp only [r]
    simp only [hne, ↓reduceDIte]
    have hle := Finset.min'_le dists _ hmem
    have hpos : 0 < dists.min' hne := by
      obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne)
      rw [← heq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hl').2)
    linarith
  have hoff_same : ∀ l ∈ ℒ, det2 l.1 v ≠ l.2 → ∀ y ∈ Metric.ball v r,
      (det2 l.1 y < l.2 ↔ det2 l.1 v < l.2) ∧ det2 l.1 y ≠ l.2 := by
    intro l hl hne_l y hy
    have hdiff : |det2 l.1 y - det2 l.1 v| < |det2 l.1 v - l.2| := by
      rw [← det2_sub_right]
      have h1 : |det2 l.1 (y - v)| ≤ ‖y - v‖ := by
        simpa [hnorm l hl] using abs_det2_le l.1 (y - v)
      have h2 : ‖y - v‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      exact h1.trans_lt (h2.trans (hr_lt l hl hne_l))
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · have habs : |det2 l.1 v - l.2| = l.2 - det2 l.1 v := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs, abs_lt] at hdiff
      exact ⟨by simp [hlt, show det2 l.1 y < l.2 by linarith], by linarith⟩
    · have habs : |det2 l.1 v - l.2| = det2 l.1 v - l.2 := abs_of_pos (by linarith)
      rw [habs, abs_lt] at hdiff
      have hnot : ¬ (det2 l.1 v < l.2) := by linarith
      have hnoty : ¬ (det2 l.1 y < l.2) := by linarith
      exact ⟨by simp [hnot, hnoty], by linarith⟩
  refine ⟨r, hr_pos, hoff_same, fun y hy t ht hyt ↦ hC y (v + t • (y - v)) fun l hl ↦ ?_⟩
  by_cases hon : det2 l.1 v = l.2
  · have hlin : det2 l.1 (v + t • (y - v)) - l.2 = t * (det2 l.1 y - l.2) := by
      rw [det2_add_right, det2_smul_right', det2_sub_right, hon]; ring
    constructor
    · rw [← sub_lt_zero, ← sub_lt_zero (a := det2 l.1 (v + t • (y - v))), hlin,
        mul_neg_iff]
      constructor
      · intro h; exact Or.inl ⟨ht, h⟩
      · rintro (⟨_, h⟩ | ⟨hneg, _⟩)
        · exact h
        · linarith
    · rw [← sub_eq_zero, ← sub_eq_zero (a := det2 l.1 (v + t • (y - v))), hlin,
        mul_eq_zero]
      simp [ht.ne']
  · have hy1 := hoff_same l hl hon y hy
    have hy2 := hoff_same l hl hon (v + t • (y - v)) hyt
    exact ⟨hy1.1.trans hy2.1.symm, by simp [hy1.2, hy2.2]⟩

/-- The frontier of an arrangement-determined set is contained in the union of its lines, and
therefore has zero Lebesgue measure. -/
theorem frontier_subset_lines_of_isDeterminedByLines {ℒ : Finset (Plane × ℝ)} {C : Set Plane}
    (hnorm : ∀ l ∈ ℒ, ‖l.1‖ = 1) (hC : IsDeterminedByLines ℒ C) :
    frontier C ⊆ ⋃ l ∈ ℒ, lineOf l := by
  intro v hv
  by_contra hnot
  simp only [mem_iUnion, mem_lineOf_iff, not_exists] at hnot
  obtain ⟨r, hr_pos, hoff, _⟩ := local_cone_of_isDeterminedByLines hnorm hC v
  have hconst : ∀ y ∈ Metric.ball v r, y ∈ C ↔ v ∈ C := fun y hy ↦
    hC y v fun l hl ↦ by
      have hne := hnot l hl
      have hy_s := hoff l hl hne y hy
      exact ⟨hy_s.1, by simp [hy_s.2, hne]⟩
  by_cases hvC : v ∈ C
  · have hball : Metric.ball v r ⊆ C := fun y hy ↦ (hconst y hy).mpr hvC
    have hint : v ∈ interior C := mem_interior.mpr ⟨Metric.ball v r, hball, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
    exact hv.2 hint
  · have hball : Metric.ball v r ⊆ Cᶜ := fun y hy hyC ↦ hvC ((hconst y hy).mp hyC)
    have hnot_cl : v ∉ closure C := by
      rw [mem_closure_iff]; push Not
      refine ⟨Metric.ball v r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, ?_⟩
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun hy hyC ↦ hball hy hyC
    exact hnot_cl hv.1

/-- Zero Lebesgue area of any single affine line `lineOf l` (`‖l.1‖ = 1`). -/
theorem volume_lineOf_eq_zero {l : Plane × ℝ} (hl : ‖l.1‖ = 1) : volume (lineOf l) = 0 := by
  let W : Submodule ℝ Plane :=
    { carrier := {x : Plane | det2 l.1 x = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change det2 l.1 a = 0 at ha; change det2 l.1 b = 0 at hb
        change det2 l.1 (a + b) = 0; rw [det2_add_right, ha, hb, add_zero]
      zero_mem' := by change det2 l.1 0 = 0; rw [det2_eq]; simp
      smul_mem' := fun c {a} ha ↦ by
        change det2 l.1 a = 0 at ha; change det2 l.1 (c • a) = 0
        rw [det2_smul_right', ha, mul_zero] }
  have hW_ne : W ≠ ⊤ := by
    intro htop
    let p : Plane := EuclideanGeometry.planarRot (Real.pi / 2) l.1
    have hmem : p ∈ W := by rw [htop]; trivial
    change det2 l.1 p = 0 at hmem
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hl
    dsimp only [p] at hmem
    rw [hθ, planarRot_unitDir, det2_unitDir_unitDir] at hmem
    simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring] at hmem
  let p₀ : Plane := l.2 • EuclideanGeometry.planarRot (Real.pi / 2) l.1
  have hp₀ : det2 l.1 p₀ = l.2 := by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hl
    dsimp only [p₀]
    rw [det2_smul_right', hθ, planarRot_unitDir, det2_unitDir_unitDir]
    simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
  have heq : lineOf l = (fun x ↦ x + p₀) '' (W : Set Plane) := by
    ext x; constructor
    · intro hx
      refine ⟨x - p₀, ?_, sub_add_cancel x p₀⟩
      change det2 l.1 (x - p₀) = 0
      rw [det2_sub_right, mem_lineOf_iff.mp hx, hp₀, sub_self]
    · rintro ⟨y, hy, rfl⟩
      rw [mem_lineOf_iff, det2_add_right, (hy : det2 l.1 y = 0), hp₀, zero_add]
  rw [heq, Set.image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume W hW_ne

/-- A boundary point `v ∈ frontier C` of a closed arrangement-determined set `C` that does not lie
in `arrangementVertices ℒ` is a flat boundary point. -/
theorem isFlatBoundaryPoint_of_not_arrangementVertex {ℒ : Finset (Plane × ℝ)} {C : Set Plane}
    (hnorm : ∀ l ∈ ℒ, ‖l.1‖ = 1) (hclosed : IsClosed C) (hC : IsDeterminedByLines ℒ C)
    {v : Plane} (hv : v ∈ frontier C) (hnotV : v ∉ arrangementVertices ℒ) :
    IsFlatBoundaryPoint C v := by
  have hmem_u := frontier_subset_lines_of_isDeterminedByLines hnorm hC hv
  simp only [mem_iUnion] at hmem_u
  obtain ⟨l₀, hl₀, hv_l₀⟩ := hmem_u
  have hl₀_n : ‖l₀.1‖ = 1 := hnorm l₀ hl₀
  obtain ⟨r, hr_pos, hoff, _⟩ := local_cone_of_isDeterminedByLines hnorm hC v
  -- On `Metric.ball v r`, membership in `C` depends only on the sign/zero of `det2 l₀.1 (y - v)`
  have hsign_det : ∀ y₁ y₂ : Plane, y₁ ∈ Metric.ball v r → y₂ ∈ Metric.ball v r →
      (det2 l₀.1 (y₁ - v) < 0 ↔ det2 l₀.1 (y₂ - v) < 0) →
      (det2 l₀.1 (y₁ - v) = 0 ↔ det2 l₀.1 (y₂ - v) = 0) → (y₁ ∈ C ↔ y₂ ∈ C) := by
    intro y₁ y₂ hy₁ hy₂ hlt hzero
    refine hC y₁ y₂ fun l hl ↦ ?_
    by_cases hon : det2 l.1 v = l.2
    · have hpar : det2 l₀.1 l.1 = 0 := by
        by_contra hne
        exact hnotV ⟨l₀, hl₀, l, hl, hne, hv_l₀, hon⟩
      have heq_pm := eq_or_eq_neg_of_det2_eq_zero hl₀_n (hnorm l hl) hpar
      have hgt : 0 < det2 l₀.1 (y₁ - v) ↔ 0 < det2 l₀.1 (y₂ - v) := by
        constructor <;> intro h <;> by_contra hle <;> push Not at hle
        · rcases lt_or_eq_of_le hle with h1 | h1
          · linarith [hlt.mpr h1]
          · linarith [hzero.mpr h1]
        · rcases lt_or_eq_of_le hle with h1 | h1
          · linarith [hlt.mp h1]
          · linarith [hzero.mp h1]
      rcases heq_pm with hl_eq | hl_eq
      · have hd1 : det2 l.1 y₁ - l.2 = det2 l₀.1 (y₁ - v) := by
          rw [hl_eq, det2_sub_right, ← hon, hl_eq]
        have hd2 : det2 l.1 y₂ - l.2 = det2 l₀.1 (y₂ - v) := by
          rw [hl_eq, det2_sub_right, ← hon, hl_eq]
        rw [← sub_lt_zero, ← sub_lt_zero (a := det2 l.1 y₂), ← sub_eq_zero,
          ← sub_eq_zero (a := det2 l.1 y₂), hd1, hd2]
        exact ⟨hlt, hzero⟩
      · have hd1 : det2 l.1 y₁ - l.2 = -det2 l₀.1 (y₁ - v) := by
          rw [hl_eq, det2_neg_left, ← hon, hl_eq, det2_neg_left, det2_sub_right]; ring
        have hd2 : det2 l.1 y₂ - l.2 = -det2 l₀.1 (y₂ - v) := by
          rw [hl_eq, det2_neg_left, ← hon, hl_eq, det2_neg_left, det2_sub_right]; ring
        rw [← sub_lt_zero, ← sub_lt_zero (a := det2 l.1 y₂), ← sub_eq_zero,
          ← sub_eq_zero (a := det2 l.1 y₂), hd1, hd2, neg_lt_zero, neg_lt_zero, neg_eq_zero,
          neg_eq_zero]
        exact ⟨hgt, hzero⟩
    · have hs1 := hoff l hl hon y₁ hy₁
      have hs2 := hoff l hl hon y₂ hy₂
      exact ⟨hs1.1.trans hs2.1.symm, by simp [hs1.2, hs2.2]⟩
  let up : Plane := EuclideanGeometry.planarRot (Real.pi / 2) l₀.1
  have hup_n : ‖up‖ = 1 := by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hl₀_n
    dsimp only [up]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
  have hdet_up : det2 l₀.1 up = 1 := by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hl₀_n
    dsimp only [up]; rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
    simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
  let yP : Plane := v + (r / 2) • up
  let yN : Plane := v - (r / 2) • up
  have hyP_ball : yP ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show yP - v = (r / 2) • up by dsimp only [yP]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hup_n, mul_one]; linarith
  have hyN_ball : yN ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show yN - v = -((r / 2) • up) by dsimp only [yN]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), hup_n, mul_one]; linarith
  have hyP_det : 0 < det2 l₀.1 (yP - v) := by
    rw [show yP - v = (r / 2) • up by dsimp only [yP]; abel, det2_smul_right', hdet_up, mul_one]
    positivity
  have hyN_det : det2 l₀.1 (yN - v) < 0 := by
    rw [show yN - v = -(r / 2) • up by dsimp only [yN]; module, det2_smul_right', hdet_up, mul_one]
    linarith
  have hnot_both_in : ¬ (yP ∈ C ∧ yN ∈ C) := by
    rintro ⟨hP, hN⟩
    have hball_sub : Metric.ball v r ⊆ C := by
      intro z hz
      by_cases hz0 : det2 l₀.1 (z - v) = 0
      · have hseq :
            Filter.Tendsto (fun k : ℕ ↦ z + (r / (2 * ((k : ℝ) + 1))) • up) atTop (𝓝 z) := by
          have h0 : Filter.Tendsto (fun k : ℕ ↦ r / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) := by
            have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have h2 := tendsto_const_nhds (x := r / 2).div_atTop h1
            simpa [div_div] using h2
          simpa using (tendsto_const_nhds (x := z)).add (h0.smul (tendsto_const_nhds (x := up)))
        have hev : ∀ᶠ k : ℕ in atTop, z + (r / (2 * ((k : ℝ) + 1))) • up ∈ C := by
          filter_upwards [hseq.eventually (Metric.isOpen_ball.mem_nhds hz)] with k hk
          refine (hsign_det _ yP hk hyP_ball ?_ ?_).mpr hP
          · have hpos : 0 < det2 l₀.1 (z + (r / (2 * ((k : ℝ) + 1))) • up - v) := by
              rw [show z + (r / (2 * ((k : ℝ) + 1))) • up - v =
                  (z - v) + (r / (2 * ((k : ℝ) + 1))) • up by abel,
                det2_add_right, hz0, zero_add, det2_smul_right', hdet_up, mul_one]
              positivity
            simp [not_lt.mpr hpos.le, not_lt.mpr hyP_det.le]
          · have hpos : 0 < det2 l₀.1 (z + (r / (2 * ((k : ℝ) + 1))) • up - v) := by
              rw [show z + (r / (2 * ((k : ℝ) + 1))) • up - v =
                  (z - v) + (r / (2 * ((k : ℝ) + 1))) • up by abel,
                det2_add_right, hz0, zero_add, det2_smul_right', hdet_up, mul_one]
              positivity
            simp [hpos.ne', hyP_det.ne']
        exact hclosed.mem_of_tendsto hseq hev
      · rcases lt_or_gt_of_ne hz0 with hlt | hgt
        · exact (hsign_det z yN hz hyN_ball (by simp [hlt, hyN_det])
            (by simp [hlt.ne, hyN_det.ne])).mpr hN
        · exact (hsign_det z yP hz hyP_ball (by simp [not_lt.mpr hgt.le, not_lt.mpr hyP_det.le])
            (by simp [hgt.ne', hyP_det.ne'])).mpr hP
    exact hv.2 (mem_interior.mpr ⟨Metric.ball v r, hball_sub, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩)
  have hvC : v ∈ C := hclosed.closure_eq ▸ hv.1
  refine isFlatBoundaryPoint_iff.mpr ⟨hv, r, hr_pos, l₀.1, hl₀_n, ?_⟩
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hp_fr, hp_ball⟩
    have hp0 : det2 l₀.1 (p - v) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let U : Set Plane := Metric.ball v r ∩ {z : Plane | det2 l₀.1 (z - v) < 0}
        have hU_open : IsOpen U := Metric.isOpen_ball.inter
          (isOpen_lt ((continuous_det2_right l₀.1).comp (continuous_id.sub continuous_const))
            continuous_const)
        have hpU : p ∈ U := ⟨hp_ball, hlt⟩
        have hU_const : ∀ z ∈ U, z ∈ C ↔ p ∈ C := fun z hz ↦ by
          have hz2 : det2 l₀.1 (z - v) < 0 := hz.2
          exact hsign_det z p hz.1 hp_ball (by simp [hz2, hlt]) (by simp [hz2.ne, hlt.ne])
        by_cases hpC : p ∈ C
        · exact hp_fr.2 (mem_interior.mpr ⟨U, fun z hz ↦ (hU_const z hz).mpr hpC, hU_open, hpU⟩)
        · have : p ∉ closure C := by
            rw [mem_closure_iff]; push Not
            exact ⟨U, hU_open, hpU, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzC⟩ ↦
              hpC ((hU_const z hzU).mp hzC)⟩
          exact this hp_fr.1
      · let U : Set Plane := Metric.ball v r ∩ {z : Plane | 0 < det2 l₀.1 (z - v)}
        have hU_open : IsOpen U := Metric.isOpen_ball.inter
          (isOpen_lt continuous_const
            ((continuous_det2_right l₀.1).comp (continuous_id.sub continuous_const)))
        have hpU : p ∈ U := ⟨hp_ball, hgt⟩
        have hU_const : ∀ z ∈ U, z ∈ C ↔ p ∈ C := fun z hz ↦ by
          have hz2 : 0 < det2 l₀.1 (z - v) := hz.2
          exact hsign_det z p hz.1 hp_ball
            (by simp [not_lt.mpr hz2.le, not_lt.mpr hgt.le]) (by simp [hz2.ne', hgt.ne'])
        by_cases hpC : p ∈ C
        · exact hp_fr.2 (mem_interior.mpr ⟨U, fun z hz ↦ (hU_const z hz).mpr hpC, hU_open, hpU⟩)
        · have : p ∉ closure C := by
            rw [mem_closure_iff]; push Not
            exact ⟨U, hU_open, hpU, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzC⟩ ↦
              hpC ((hU_const z hzU).mp hzC)⟩
          exact this hp_fr.1
    have hp_eq : p - v = (inner ℝ l₀.1 (p - v)) • l₀.1 := eq_inner_smul_of_det2_eq_zero hl₀_n hp0
    refine ⟨inner ℝ l₀.1 (p - v), ?_, by rw [← hp_eq]; abel⟩
    rw [Metric.mem_ball, dist_eq_norm, hp_eq, norm_smul, Real.norm_eq_abs, hl₀_n,
      mul_one] at hp_ball
    exact abs_lt.mp hp_ball
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hp_ball : v + t • l₀.1 ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hl₀_n,
        mul_one]
      exact abs_lt.mpr ⟨ht1, ht2⟩
    have hp0 : det2 l₀.1 (v + t • l₀.1 - v) = 0 := by
      rw [add_sub_cancel_left, det2_smul_right', det2_self, mul_zero]
    have hzero0 : det2 l₀.1 (v - v) = 0 := by rw [sub_self, det2_eq]; simp
    have hpC : v + t • l₀.1 ∈ C :=
      (hsign_det _ v hp_ball (Metric.mem_ball_self hr_pos)
        (by rw [hp0, hzero0]) (by rw [hp0, hzero0])).mpr hvC
    refine ⟨⟨subset_closure hpC, ?_⟩, hp_ball⟩
    intro hint
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let η : ℝ := min (δ / 2) ((r - |t|) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by
      have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩; linarith)
    have hηP_in : v + t • l₀.1 + η • up ∈ C := hδ_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hηN_in : v + t • l₀.1 - η • up ∈ C := hδ_ball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hηP_ball : v + t • l₀.1 + η • up ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show v + t • l₀.1 + η • up - v = t • l₀.1 + η • up by abel]
      calc ‖t • l₀.1 + η • up‖ ≤ ‖t • l₀.1‖ + ‖η • up‖ := norm_add_le _ _
        _ = |t| + η := by
            rw [norm_smul, Real.norm_eq_abs, hl₀_n, mul_one, norm_smul,
              Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        _ < r := by
            have hle := min_le_right (δ / 2) ((r - |t|) / 2)
            have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩
            linarith
    have hηN_ball : v + t • l₀.1 - η • up ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show v + t • l₀.1 - η • up - v = t • l₀.1 + -(η • up) by abel]
      calc ‖t • l₀.1 + -(η • up)‖ ≤ ‖t • l₀.1‖ + ‖-(η • up)‖ := norm_add_le _ _
        _ = |t| + η := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, hl₀_n, mul_one, norm_smul,
              Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        _ < r := by
            have hle := min_le_right (δ / 2) ((r - |t|) / 2)
            have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩
            linarith
    have hdetP : 0 < det2 l₀.1 (v + t • l₀.1 + η • up - v) := by
      rw [show v + t • l₀.1 + η • up - v = t • l₀.1 + η • up by abel, det2_add_right,
        det2_smul_right', det2_self, mul_zero, zero_add, det2_smul_right', hdet_up, mul_one]
      exact hη_pos
    have hdetN : det2 l₀.1 (v + t • l₀.1 - η • up - v) < 0 := by
      rw [show v + t • l₀.1 - η • up - v = t • l₀.1 - η • up by abel, det2_sub_right,
        det2_smul_right', det2_self, mul_zero, zero_sub, det2_smul_right', hdet_up, mul_one]
      linarith
    have hyP_in : yP ∈ C := (hsign_det _ yP hηP_ball hyP_ball
      (by simp [not_lt.mpr hdetP.le, not_lt.mpr hyP_det.le])
      (by simp [hdetP.ne', hyP_det.ne'])).mp hηP_in
    have hyN_in : yN ∈ C := (hsign_det _ yN hηN_ball hyN_ball
      (by simp [hdetN, hyN_det]) (by simp [hdetN.ne, hyN_det.ne])).mp hηN_in
    exact hnot_both_in ⟨hyP_in, hyN_in⟩

/-- **Polygonal decomposition theorem**: every closed bounded planar set `C` determined by a finite
arrangement `ℒ` of unit-direction lines is a polygonal set (`IsPolygonalSet C`), with
`polygonalVertices C ⊆ arrangementVertices ℒ` (hence finite) and `volume (frontier C) = 0`. -/
theorem isPolygonalSet_of_isDeterminedByLines {ℒ : Finset (Plane × ℝ)} {C : Set Plane}
    (hnorm : ∀ l ∈ ℒ, ‖l.1‖ = 1) (hclosed : IsClosed C) (hbdd : Bornology.IsBounded C)
    (hC : IsDeterminedByLines ℒ C) :
    IsPolygonalSet C ∧ polygonalVertices C ⊆ arrangementVertices ℒ ∧
      (polygonalVertices C).Finite ∧ volume (frontier C) = 0 := by
  classical
  have hV_sub : polygonalVertices C ⊆ arrangementVertices ℒ := fun v hv ↦ by
    by_contra hnotV
    exact (mem_polygonalVertices_iff.mp hv).2
      (isFlatBoundaryPoint_of_not_arrangementVertex hnorm hclosed hC
        (mem_polygonalVertices_iff.mp hv).1 hnotV)
  have hV_fin : (polygonalVertices C).Finite := (finite_arrangementVertices ℒ).subset hV_sub
  have hvol0 : volume (frontier C) = 0 := by
    refine measure_mono_null (frontier_subset_lines_of_isDeterminedByLines hnorm hC) ?_
    exact (measure_biUnion_null_iff (Finset.countable_toSet ℒ)).mpr
      fun l hl ↦ volume_lineOf_eq_zero (hnorm l hl)
  refine ⟨?_, hV_sub, hV_fin, hvol0⟩
  -- Build a bounding box strictly containing `C` so every line in `ℒ'` hits
  -- `arrangementVertices ℒ'` on both sides of `C`
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : Plane)
  let R : ℝ := max R₀ 1 + 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R₀ (1 : ℝ)]
  have hC_ball : ∀ x ∈ C, ‖x‖ ≤ R - 1 := fun x hx ↦ by
    have h1 : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at h1
    dsimp only [R]; linarith [le_max_left R₀ (1 : ℝ)]
  let box : Finset (Plane × ℝ) :=
    {(unitDir 0, R), (unitDir 0, -R), (unitDir (Real.pi / 2), R), (unitDir (Real.pi / 2), -R)}
  let ℒ' : Finset (Plane × ℝ) := ℒ ∪ box
  have hnorm' : ∀ l ∈ ℒ', ‖l.1‖ = 1 := fun l hl ↦ by
    rcases Finset.mem_union.mp hl with h1 | h2
    · exact hnorm l h1
    · simp only [box, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> exact norm_unitDir _
  have hC' : IsDeterminedByLines ℒ' C := hC.mono Finset.subset_union_left
  have hV'_fin := finite_arrangementVertices ℒ'
  let Vf : Finset Plane := hV'_fin.toFinset
  -- On each line `l = (u, c) ∈ ℒ'`, sort the vertex parameters `T l` and collect active segments
  let basePt : Plane × ℝ → Plane := fun l ↦ l.2 • EuclideanGeometry.planarRot (Real.pi / 2) l.1
  have hbase_mem : ∀ l ∈ ℒ', det2 l.1 (basePt l) = l.2 := fun l hl ↦ by
    obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one (hnorm' l hl)
    dsimp only [basePt]
    rw [det2_smul_right', hθ, planarRot_unitDir, det2_unitDir_unitDir]
    simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
  let lineParam : (Plane × ℝ) → Plane → ℝ := fun l x ↦ inner ℝ l.1 (x - basePt l)
  have hline_repr : ∀ l ∈ ℒ', ∀ x : Plane, det2 l.1 x = l.2 →
      x = basePt l + lineParam l x • l.1 := fun l hl x hx ↦ by
    have h0 : det2 l.1 (x - basePt l) = 0 := by rw [det2_sub_right, hx, hbase_mem l hl, sub_self]
    have h1 := eq_inner_smul_of_det2_eq_zero (hnorm' l hl) h0
    dsimp only [lineParam]; rw [← h1]; abel
  let T : (Plane × ℝ) → Finset ℝ := fun l ↦
    (Vf.filter (fun w ↦ det2 l.1 w = l.2)).image (lineParam l)
  -- Active segment endpoints from line `l`: consecutive pairs `(t₁, t₂)` in `T l` whose midpoint
  -- lies in `frontier C`
  let segsOfLine : (Plane × ℝ) → Finset (Plane × Plane) := fun l ↦
    ((T l ×ˢ T l).filter fun q ↦
        q.1 < q.2 ∧ (∀ t ∈ T l, ¬ (q.1 < t ∧ t < q.2)) ∧
        basePt l + ((q.1 + q.2) / 2) • l.1 ∈ frontier C).image
      fun q ↦ (basePt l + q.1 • l.1, basePt l + q.2 • l.1)
  let vtxSegs : Finset (Plane × Plane) :=
    (Vf.filter fun w ↦ w ∈ frontier C).image fun w ↦ (w, w)
  let segs : Finset (Plane × Plane) := vtxSegs ∪ ℒ'.biUnion segsOfLine
  -- Helper: on any open interval `(q₁, q₂)` of `lineOf l` containing no vertex of `Vf`,
  -- membership in `frontier C` is constant!
  have hinterval_const : ∀ l ∈ ℒ', ∀ q₁ q₂ : ℝ, q₁ < q₂ →
      (∀ t ∈ T l, ¬ (q₁ < t ∧ t < q₂)) →
      ∀ t₁ t₂ : ℝ, q₁ < t₁ → t₁ < q₂ → q₁ < t₂ → t₂ < q₂ →
        (basePt l + t₁ • l.1 ∈ frontier C ↔ basePt l + t₂ • l.1 ∈ frontier C) := by
    intro l hl q₁ q₂ _ hno t₁ t₂ ht1a ht1b ht2a ht2b
    -- First show `basePt l + t • l.1 ∉ arrangementVertices ℒ'` for all `t ∈ (q₁, q₂)`
    have hnot_vtx : ∀ t : ℝ, q₁ < t → t < q₂ →
        basePt l + t • l.1 ∉ arrangementVertices ℒ' := by
      intro t hta htb hv
      have hdet_t : det2 l.1 (basePt l + t • l.1) = l.2 := by
        rw [det2_add_right, hbase_mem l hl, det2_smul_right', det2_self, mul_zero, add_zero]
      have hpar_t : lineParam l (basePt l + t • l.1) = t := by
        dsimp only [lineParam]
        rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hnorm' l hl,
          one_pow, mul_one]
      have ht_mem : t ∈ T l := by
        rw [← hpar_t]
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨hV'_fin.mem_toFinset.mpr hv, hdet_t⟩)
      exact hno t ht_mem ⟨hta, htb⟩
    -- Next show that for any `l' ∈ ℒ'` not parallel to `l`, `det2 l'.1 (basePt l + t • l.1) - l'.2`
    -- has constant strict sign on `(q₁, q₂)`
    have hsame_signs : ∀ s₁ s₂ : ℝ, q₁ < s₁ → s₁ < q₂ → q₁ < s₂ → s₂ < q₂ →
        ∀ l' ∈ ℒ',
          (det2 l'.1 (basePt l + s₁ • l.1) < l'.2 ↔ det2 l'.1 (basePt l + s₂ • l.1) < l'.2) ∧
          (det2 l'.1 (basePt l + s₁ • l.1) = l'.2 ↔ det2 l'.1 (basePt l + s₂ • l.1) = l'.2) := by
      intro s₁ s₂ hs1a hs1b hs2a hs2b l' hl'
      by_cases hpar : det2 l.1 l'.1 = 0
      · have heq_pm := eq_or_eq_neg_of_det2_eq_zero (hnorm' l hl) (hnorm' l' hl') hpar
        have hval : det2 l'.1 (basePt l + s₁ • l.1) = det2 l'.1 (basePt l + s₂ • l.1) := by
          rcases heq_pm with h1 | h1 <;>
            simp [h1, det2_add_right, det2_smul_right', det2_neg_left, det2_self]
        rw [hval]; exact ⟨Iff.rfl, Iff.rfl⟩
      · -- Unique crossing parameter `t*` of `l'` on `l` lies outside `(q₁, q₂)`
        have hslope : det2 l'.1 l.1 ≠ 0 := by rw [det2_comm]; exact neg_ne_zero.mpr hpar
        let f : ℝ → ℝ := fun s ↦ det2 l'.1 (basePt l + s • l.1) - l'.2
        have hf_eq : ∀ s : ℝ, f s = (det2 l'.1 (basePt l) - l'.2) + s * det2 l'.1 l.1 := fun s ↦ by
          dsimp only [f]; rw [det2_add_right, det2_smul_right' (c := s)]; ring
        let tstar : ℝ := -(det2 l'.1 (basePt l) - l'.2) / det2 l'.1 l.1
        have hf_zero : ∀ s : ℝ, f s = 0 ↔ s = tstar := fun s ↦ by
          rw [hf_eq]
          constructor
          · intro hz
            dsimp only [tstar]
            rw [eq_div_iff hslope]; linarith
          · intro hs; rw [hs]; dsimp only [tstar]; field_simp [hslope]; ring
        have htstar_out : ¬ (q₁ < tstar ∧ tstar < q₂) := by
          intro hbt
          apply hnot_vtx tstar hbt.1 hbt.2
          refine ⟨l, hl, l', hl', hpar, ?_, ?_⟩
          · rw [mem_lineOf_iff, det2_add_right, hbase_mem l hl, det2_smul_right', det2_self,
              mul_zero, add_zero]
          · have hz := (hf_zero tstar).mpr rfl
            dsimp only [f] at hz
            rw [mem_lineOf_iff]; linarith
        have hf_fact : ∀ s : ℝ, f s = (s - tstar) * det2 l'.1 l.1 := fun s ↦ by
          rw [hf_eq]; dsimp only [tstar]; field_simp [hslope]; ring
        have hsign_s : (s₁ - tstar < 0 ↔ s₂ - tstar < 0) ∧ s₁ ≠ tstar ∧ s₂ ≠ tstar := by
          by_cases hle : tstar ≤ q₁
          · exact ⟨by simp [show ¬ (s₁ - tstar < 0) by linarith,
              show ¬ (s₂ - tstar < 0) by linarith], by linarith, by linarith⟩
          · have hge : q₂ ≤ tstar := by
              by_contra hlt; exact htstar_out ⟨not_le.mp hle, not_le.mp hlt⟩
            exact ⟨by simp [show s₁ - tstar < 0 by linarith, show s₂ - tstar < 0 by linarith],
              by linarith, by linarith⟩
        have hlt_iff : f s₁ < 0 ↔ f s₂ < 0 := by
          rw [hf_fact s₁, hf_fact s₂]
          rcases lt_or_gt_of_ne hslope with hs_neg | hs_pos
          · rw [mul_neg_iff, mul_neg_iff]
            have h1 : ∀ s : ℝ, s ≠ tstar → (0 < s - tstar ↔ ¬ (s - tstar < 0)) := fun s hs ↦ by
              constructor
              · intro h; exact not_lt.mpr h.le
              · intro h; exact lt_of_le_of_ne (not_lt.mp h) (sub_ne_zero.mpr hs).symm
            simp [not_lt.mpr hs_neg.le, hs_neg, h1 s₁ hsign_s.2.1, h1 s₂ hsign_s.2.2, hsign_s.1]
          · rw [mul_neg_iff, mul_neg_iff]
            simp [hs_pos, not_lt.mpr hs_pos.le, hsign_s.1]
        have hne1 : f s₁ ≠ 0 := fun h ↦ hsign_s.2.1 ((hf_zero s₁).mp h)
        have hne2 : f s₂ ≠ 0 := fun h ↦ hsign_s.2.2 ((hf_zero s₂).mp h)
        rw [← sub_lt_zero, ← sub_lt_zero (a := det2 l'.1 (basePt l + s₂ • l.1)),
          ← sub_eq_zero, ← sub_eq_zero (a := det2 l'.1 (basePt l + s₂ • l.1))]
        exact ⟨hlt_iff, by change f s₁ = 0 ↔ f s₂ = 0; simp [hne1, hne2]⟩
    -- Prove one direction and apply symmetrically!
    have hdir : ∀ s₁ s₂ : ℝ, q₁ < s₁ → s₁ < q₂ → q₁ < s₂ → s₂ < q₂ →
        basePt l + s₁ • l.1 ∈ frontier C → basePt l + s₂ • l.1 ∈ frontier C := by
      intro s₁ s₂ hs1a hs1b hs2a hs2b hfr1
      let x₁ : Plane := basePt l + s₁ • l.1
      let x₂ : Plane := basePt l + s₂ • l.1
      have hx2C : x₂ ∈ C := (hC' x₁ x₂ (hsame_signs s₁ s₂ hs1a hs1b hs2a hs2b)).mp
        (hclosed.closure_eq ▸ hfr1.1)
      refine ⟨subset_closure hx2C, fun hint2 ↦ ?_⟩
      obtain ⟨r₁, hr₁_pos, hoff₁, _⟩ := local_cone_of_isDeterminedByLines hnorm' hC' x₁
      obtain ⟨r₂, hr₂_pos, hoff₂, _⟩ := local_cone_of_isDeterminedByLines hnorm' hC' x₂
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint2)
      let ρ : ℝ := min r₁ (min r₂ δ)
      have hρ_pos : 0 < ρ := lt_min hr₁_pos (lt_min hr₂_pos hδ_pos)
      -- Translation `y ↦ y + (x₂ - x₁)` maps `Metric.ball x₁ ρ` into `Metric.ball x₂ ρ ⊆ C` and
      -- preserves all line signs!
      have hball1 : Metric.ball x₁ ρ ⊆ C := by
        intro y hy
        have hy_r1 : y ∈ Metric.ball x₁ r₁ :=
          Metric.ball_subset_ball (min_le_left _ _) hy
        let y' : Plane := y + (x₂ - x₁)
        have hy'_rho : y' ∈ Metric.ball x₂ ρ := by
          rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
          simpa [y', show y + (x₂ - x₁) - x₂ = y - x₁ by abel] using hy
        have hy'_r2 : y' ∈ Metric.ball x₂ r₂ :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy'_rho
        have hy'_C : y' ∈ C :=
          hδ_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hy'_rho)
        refine (hC' y y' fun l' hl' ↦ ?_).mpr hy'_C
        have hxs := hsame_signs s₁ s₂ hs1a hs1b hs2a hs2b l' hl'
        by_cases hon : det2 l'.1 x₁ = l'.2
        · have hon2 : det2 l'.1 x₂ = l'.2 := hxs.2.mp hon
          have hpar : det2 l.1 l'.1 = 0 := by
            by_contra hne
            have hx1_l : x₁ ∈ lineOf l := by
              rw [mem_lineOf_iff]; dsimp only [x₁]
              rw [det2_add_right, hbase_mem l hl, det2_smul_right', det2_self, mul_zero, add_zero]
            exact hnot_vtx s₁ hs1a hs1b ⟨l, hl, l', hl', hne, hx1_l, hon⟩
          have hshift : det2 l'.1 (x₂ - x₁) = 0 := by
            rw [show x₂ - x₁ = (s₂ - s₁) • l.1 by dsimp only [x₁, x₂]; module, det2_smul_right',
              det2_comm, hpar, neg_zero, mul_zero]
          have heq_y : det2 l'.1 y' = det2 l'.1 y := by
            dsimp only [y']; rw [det2_add_right, hshift, add_zero]
          rw [heq_y]; exact ⟨Iff.rfl, Iff.rfl⟩
        · have hon2 : det2 l'.1 x₂ ≠ l'.2 := fun h ↦ hon (hxs.2.mpr h)
          have h1 := hoff₁ l' hl' hon y hy_r1
          have h2 := hoff₂ l' hl' hon2 y' hy'_r2
          exact ⟨h1.1.trans (hxs.1.trans h2.1.symm), by simp [h1.2, h2.2]⟩
      exact hfr1.2 (mem_interior.mpr ⟨Metric.ball x₁ ρ, hball1, Metric.isOpen_ball,
        Metric.mem_ball_self hρ_pos⟩)
    exact ⟨hdir t₁ t₂ ht1a ht1b ht2a ht2b, hdir t₂ t₁ ht2a ht2b ht1a ht1b⟩
  -- Prove `frontier C = ⋃ e ∈ segs, segment ℝ e.1 e.2`
  refine isPolygonalSet_iff.mpr ⟨segs, ?_⟩
  apply Subset.antisymm
  · intro x hx
    by_cases hxV : x ∈ arrangementVertices ℒ'
    · refine mem_iUnion.mpr ⟨(x, x), mem_iUnion.mpr ⟨?_, left_mem_segment ℝ x x⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨hV'_fin.mem_toFinset.mpr hxV, hx⟩))
    · have hmem_u := frontier_subset_lines_of_isDeterminedByLines hnorm' hC' hx
      simp only [mem_iUnion] at hmem_u
      obtain ⟨l, hl, hx_l⟩ := hmem_u
      have hx_eq : x = basePt l + lineParam l x • l.1 := hline_repr l hl x (mem_lineOf_iff.mp hx_l)
      let tx : ℝ := lineParam l x
      -- Show `T l` has elements strictly below `tx` and strictly above `tx` via the bounding box
      have hx_norm : ‖x‖ ≤ R - 1 := hC_ball x (hclosed.closure_eq ▸ hx.1)
      have hbox_hits : (∃ t ∈ T l, t < tx) ∧ (∃ t ∈ T l, tx < t) := by
        -- Pick a non-parallel axis direction `e ∈ {unitDir 0, unitDir (π/2)}`
        have hex_e : ∃ e : Plane, ‖e‖ = 1 ∧ det2 l.1 e ≠ 0 ∧ (e, R) ∈ box ∧ (e, -R) ∈ box := by
          by_cases h0 : det2 l.1 (unitDir 0) ≠ 0
          · exact ⟨unitDir 0, norm_unitDir 0, h0, by simp [box], by simp [box]⟩
          · push Not at h0
            have hpm := eq_or_eq_neg_of_det2_eq_zero (hnorm' l hl) (norm_unitDir 0) h0
            refine ⟨unitDir (Real.pi / 2), norm_unitDir _, ?_, by simp [box], by simp [box]⟩
            rcases hpm with h1 | h1
            · rw [← h1, det2_unitDir_unitDir]; simp
            · have : l.1 = -unitDir 0 := by rw [← neg_neg l.1, ← h1]
              rw [this, det2_neg_left, det2_unitDir_unitDir]; simp
        obtain ⟨e, he_n, hdet_le, hboxP, hboxN⟩ := hex_e
        have hlP : (e, R) ∈ ℒ' := Finset.mem_union_right _ hboxP
        have hlN : (e, -R) ∈ ℒ' := Finset.mem_union_right _ hboxN
        have hslope : det2 e l.1 ≠ 0 := by rw [det2_comm]; exact neg_ne_zero.mpr hdet_le
        let tP : ℝ := (R - det2 e (basePt l)) / det2 e l.1
        let tN : ℝ := (-R - det2 e (basePt l)) / det2 e l.1
        have hmem_T : ∀ c : ℝ, (e, c) ∈ ℒ' →
            ((c - det2 e (basePt l)) / det2 e l.1) ∈ T l := fun c hc ↦ by
          let t : ℝ := (c - det2 e (basePt l)) / det2 e l.1
          let w : Plane := basePt l + t • l.1
          have hw_l : det2 l.1 w = l.2 := by
            dsimp only [w]
            rw [det2_add_right, hbase_mem l hl, det2_smul_right', det2_self, mul_zero, add_zero]
          have hw_e : det2 e w = c := by
            dsimp only [w]
            rw [det2_add_right, det2_smul_right' (c := t)]
            dsimp only [t]
            rw [div_mul_cancel₀ _ hslope]; ring
          have hw_V : w ∈ arrangementVertices ℒ' :=
            ⟨l, hl, (e, c), hc, hdet_le, hw_l, hw_e⟩
          have hw_par : lineParam l w = t := by
            dsimp only [lineParam, w]
            rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hnorm' l hl,
              one_pow, mul_one]
          change t ∈ T l
          rw [← hw_par]
          exact Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hV'_fin.mem_toFinset.mpr hw_V, hw_l⟩)
        have hdet_x_abs : |det2 e x| ≤ R - 1 := by
          have := abs_det2_le e x; rw [he_n, one_mul] at this; exact this.trans hx_norm
        have hdet_x_eq : det2 e x = det2 e (basePt l) + tx * det2 e l.1 := by
          conv_lhs => rw [hx_eq]
          rw [det2_add_right, det2_smul_right' (c := lineParam l x)]
        have hlo_x : -R < det2 e (basePt l) + tx * det2 e l.1 := by
          linarith [(abs_le.mp hdet_x_abs).1]
        have hhi_x : det2 e (basePt l) + tx * det2 e l.1 < R := by
          linarith [(abs_le.mp hdet_x_abs).2]
        rcases lt_or_gt_of_ne hslope with hneg | hpos
        · exact ⟨⟨tP, hmem_T R hlP, by dsimp only [tP]; rw [div_lt_iff_of_neg hneg]; linarith⟩,
            ⟨tN, hmem_T (-R) hlN, by dsimp only [tN]; rw [lt_div_iff_of_neg hneg]; linarith⟩⟩
        · exact ⟨⟨tN, hmem_T (-R) hlN, by dsimp only [tN]; rw [div_lt_iff₀ hpos]; linarith⟩,
            ⟨tP, hmem_T R hlP, by dsimp only [tP]; rw [lt_div_iff₀ hpos]; linarith⟩⟩
      let below : Finset ℝ := (T l).filter fun t ↦ t < tx
      let above : Finset ℝ := (T l).filter fun t ↦ tx < t
      have hbelow_ne : below.Nonempty := by
        obtain ⟨t, ht, hlt⟩ := hbox_hits.1; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
      have habove_ne : above.Nonempty := by
        obtain ⟨t, ht, hgt⟩ := hbox_hits.2; exact ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
      let q₁ : ℝ := below.max' hbelow_ne
      let q₂ : ℝ := above.min' habove_ne
      have hq₁_mem : q₁ ∈ T l := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).1
      have hq₁_lt : q₁ < tx := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
      have hq₂_mem : q₂ ∈ T l := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).1
      have hq₂_gt : tx < q₂ := (Finset.mem_filter.mp (Finset.min'_mem above habove_ne)).2
      have hno_btwn : ∀ t ∈ T l, ¬ (q₁ < t ∧ t < q₂) := by
        intro t ht ⟨ht1, ht2⟩
        rcases lt_trichotomy t tx with hlt | heq | hgt
        · exact absurd (Finset.le_max' below t (Finset.mem_filter.mpr ⟨ht, hlt⟩)) (not_le.mpr ht1)
        · rcases Finset.mem_image.mp ht with ⟨w, hw_f, hw_eq⟩
          have hw_l := (Finset.mem_filter.mp hw_f).2
          have hw_V := hV'_fin.mem_toFinset.mp (Finset.mem_filter.mp hw_f).1
          have hwx : w = x := by rw [hline_repr l hl w hw_l, hw_eq, heq, ← hx_eq]
          exact hxV (hwx ▸ hw_V)
        · exact absurd (Finset.min'_le above t (Finset.mem_filter.mpr ⟨ht, hgt⟩)) (not_le.mpr ht2)
      have hmid_fr : basePt l + ((q₁ + q₂) / 2) • l.1 ∈ frontier C :=
        (hinterval_const l hl q₁ q₂ (hq₁_lt.trans hq₂_gt) hno_btwn tx ((q₁ + q₂) / 2)
          hq₁_lt hq₂_gt (by linarith) (by linarith)).mp (hx_eq ▸ hx)
      have he_mem : (basePt l + q₁ • l.1, basePt l + q₂ • l.1) ∈ segs :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr
          ⟨(q₁, q₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁_mem, hq₂_mem⟩,
            hq₁_lt.trans hq₂_gt, hno_btwn, hmid_fr⟩, rfl⟩⟩)
      refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨he_mem, ?_⟩⟩
      let s : ℝ := (tx - q₁) / (q₂ - q₁)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
      rw [hx_eq]
      have hcomb : (1 - s) • (basePt l + q₁ • l.1) + s • (basePt l + q₂ • l.1) =
          basePt l + ((1 - s) * q₁ + s * q₂) • l.1 := by module
      rw [hcomb]; congr 2
      dsimp only [s]; field_simp [(show q₂ - q₁ ≠ 0 by linarith)]; ring
  · refine iUnion_subset fun e ↦ iUnion_subset fun he ↦ ?_
    rcases Finset.mem_union.mp he with hvtx | hseg
    · rcases Finset.mem_image.mp hvtx with ⟨w, hw, rfl⟩
      rw [segment_same]
      exact singleton_subset_iff.mpr (Finset.mem_filter.mp hw).2
    · rcases Finset.mem_biUnion.mp hseg with ⟨l, hl, hseg_l⟩
      rcases Finset.mem_image.mp hseg_l with ⟨⟨q₁, q₂⟩, hq_f, rfl⟩
      obtain ⟨_, hlt, hno, hmid⟩ := Finset.mem_filter.mp hq_f
      dsimp only at hlt hno hmid
      intro p hp
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      have hp_eq : a • (basePt l + q₁ • l.1) + b • (basePt l + q₂ • l.1) =
          basePt l + (a * q₁ + b * q₂) • l.1 := by
        calc a • (basePt l + q₁ • l.1) + b • (basePt l + q₂ • l.1)
            = (a + b) • basePt l + (a * q₁ + b * q₂) • l.1 := by module
          _ = basePt l + (a * q₁ + b * q₂) • l.1 := by rw [hab, one_smul]
      rw [hp_eq]
      let t : ℝ := a * q₁ + b * q₂
      have ht_ge : q₁ ≤ t := by
        dsimp only [t]
        have h1 : a * q₁ + b * q₁ = q₁ := by rw [← add_mul, hab, one_mul]
        have h2 : b * q₁ ≤ b * q₂ := mul_le_mul_of_nonneg_left hlt.le hb
        linarith
      have ht_le : t ≤ q₂ := by
        dsimp only [t]
        have h1 : a * q₂ + b * q₂ = q₂ := by rw [← add_mul, hab, one_mul]
        have h2 : a * q₁ ≤ a * q₂ := mul_le_mul_of_nonneg_left hlt.le ha
        linarith
      -- Approximate `t ∈ [q₁, q₂]` by points strictly inside `(q₁, q₂)` and use `isClosed_frontier`
      let seq : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * t + (1 / ((k : ℝ) + 2)) * ((q₁ + q₂) / 2)
      have hseq_lim : Filter.Tendsto (fun k ↦ basePt l + seq k • l.1) atTop
          (𝓝 (basePt l + t • l.1)) := by
        have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hseq_t : Filter.Tendsto seq atTop (𝓝 t) := by
          have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul
            (tendsto_const_nhds (x := t))).add
            (hinv.mul (tendsto_const_nhds (x := (q₁ + q₂) / 2)))
          simpa [seq] using h
        exact (tendsto_const_nhds (x := basePt l)).add
          (hseq_t.smul (tendsto_const_nhds (x := l.1)))
      have hseq_mem : ∀ k : ℕ, basePt l + seq k • l.1 ∈ frontier C := fun k ↦ by
        have hε_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
        have hε_lt1 : 1 / ((k : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hs_gt : q₁ < seq k := by dsimp only [seq]; nlinarith
        have hs_lt : seq k < q₂ := by dsimp only [seq]; nlinarith
        exact (hinterval_const l hl q₁ q₂ hlt hno ((q₁ + q₂) / 2) (seq k)
          (by linarith) (by linarith) hs_gt hs_lt).mp hmid
      exact isClosed_frontier.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)

end Papers.arxiv_1111_5340
