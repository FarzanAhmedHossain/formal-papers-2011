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

public import Papers.arxiv_1111_5340.DirectionConvexity

import TauCeti.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit Behavior and Sharp Counterexamples for Corollary 3.6 (Section 3.1)

This module completes **Corollary 3.6** (`main.tex:816-843`) from `DirectionConvexity.lean`:

* **Corollary 3.6, item 4** (`dConvexHull_tendsto_convexHull` and
  `dConvexHull_tendsto_convexHull_compact`, `main.tex:829-834`): monotone convergence of
  `𝒟ᵢ-𝒞ℋ(S)` as `α(𝒟ᵢ) → 0`.
* **Counterexamples** (`corollary3_6_item3_counterexample_nonclosed` and
  `corollary3_6_item4_counterexample_nonclosed_set`): proving that closedness of `𝒟₁` in item 3
  and closedness/compactness of `S` in item 4 are mathematically necessary.

## Main results

* `dConvexHull_tendsto_convexHull`, `dConvexHull_tendsto_convexHull_compact`.
* `corollary3_6_item3_counterexample_nonclosed`,
  `corollary3_6_item4_counterexample_nonclosed_set`.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-- For a compact set `S ⊆ ℝ²`, `convexHull ℝ S` is closed (since it is compact by
Carathéodory's theorem, `IsCompact.convexHull`). -/
theorem isClosed_convexHull_of_isCompact {S : Set Plane} (hS : IsCompact S) :
    IsClosed (convexHull ℝ S) :=
  hS.convexHull.isClosed

/-- **Corollary 3.6, item 4** (`main.tex:829-834`, sharp form for bounded `S`):
If `S ⊆ ℝ²` is bounded and `D : ℕ → Set Plane` is a monotone sequence of closed nonempty direction
sets with `directionDensity (D i) → 0`, then:
1. the sequence `i ↦ dConvexHull (D i) S` is monotone increasing (so its set-theoretic limit
   exists and equals `⋃ i, dConvexHull (D i) S`),
2. every point of `interior (convexHull ℝ S)` belongs to `dConvexHull (D i) S` for all
   sufficiently large `i` (hence `interior (convexHull ℝ S) ⊆ ⋃ i, dConvexHull (D i) S`), and
3. `⋃ i, dConvexHull (D i) S ⊆ closure (convexHull ℝ S)`.
(See `corollary3_6_item4_counterexample_nonclosed_set` for why `closure` cannot be dropped for
non-closed bounded `S`, and `dConvexHull_tendsto_convexHull_compact` for compact `S`.) -/
theorem dConvexHull_tendsto_convexHull {S : Set Plane} (hS : Bornology.IsBounded S)
    {D : ℕ → Set Plane} (hD : ∀ i, IsDirectionSet (D i))
    (hclosed : ∀ i, IsClosed (D i)) (hne : ∀ i, (D i).Nonempty)
    (hmono : Monotone D)
    (htend : Tendsto (fun i ↦ directionDensity (D i)) atTop (𝓝 0)) :
    Monotone (fun i ↦ dConvexHull (D i) S) ∧
    (∀ x ∈ interior (convexHull ℝ S), ∀ᶠ i in atTop, x ∈ dConvexHull (D i) S) ∧
    interior (convexHull ℝ S) ⊆ ⋃ i, dConvexHull (D i) S ∧
    (⋃ i, dConvexHull (D i) S) ⊆ closure (convexHull ℝ S) := by
  have hmono_hull : Monotone (fun i ↦ dConvexHull (D i) S) := fun i j hij ↦
    dConvexHull_mono_directions (hD i) (hD j) (hclosed i) (hne i) (hmono hij) S
  have hupper : (⋃ i, dConvexHull (D i) S) ⊆ closure (convexHull ℝ S) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hsub : D i ⊆ allDirections := fun v hv ↦
      mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet (hD i) hv)
    rw [← dConvexHull_allDirections_eq_closure_convexHull]
    exact dConvexHull_mono_directions (hD i) isDirectionSet_allDirections
      (hclosed i) (hne i) hsub S hi
  have hevent : ∀ x ∈ interior (convexHull ℝ S), ∀ᶠ i in atTop, x ∈ dConvexHull (D i) S := by
    intro x hx_int
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    obtain ⟨R₀, hR₀⟩ := hS.subset_closedBall x
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hS_ball : ∀ s ∈ S, ‖s - x‖ ≤ R := fun s hs ↦ by
      have h1 : dist s x ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hs)
      rw [dist_eq_norm] at h1
      exact h1.trans (le_max_left R₀ 1)
    let ε : ℝ := min (Real.pi / 2) (r / (2 * R))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hev : ∀ᶠ i in atTop, directionDensity (D i) < ε := by
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε_pos
      refine ⟨N, fun i hi ↦ ?_⟩
      have hdist := hN i hi
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (directionDensity_nonneg (D i))] at hdist
    refine hev.mono fun i hi ↦ ?_
    have hα_lt_pi2 : directionDensity (D i) < Real.pi / 2 := lt_of_lt_of_le hi (min_le_left _ _)
    have hα_lt_rR : directionDensity (D i) < r / (2 * R) := lt_of_lt_of_le hi (min_le_right _ _)
    by_contra hxnot
    rw [mem_dConvexHull_iff] at hxnot
    push Not at hxnot
    obtain ⟨I, hI, hxI, hemp⟩ := hxnot
    rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
    have hright_contra : ∀ (v₁ v₂ : Plane), IsDPair (D i) v₁ v₂ →
        x ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ →
        (fun y ↦ y + p) '' rightQuadrant v₁ v₂ ∩ S = ∅ → False := by
      intro v₁ v₂ hp hxR hempR
      obtain ⟨hv₁, hv₂, _, _⟩ := isDPair_iff.mp hp
      have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet (hD i) hv₁
      have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet (hD i) hv₂
      let θ : ℝ := ccwAngle v₁ v₂
      have hθ_pos : 0 < θ := ccwAngle_pos v₁ v₂
      have hθ_le : θ ≤ directionDensity (D i) := ccwAngle_le_directionDensity hp
      have hθ_lt_pi2 : θ < Real.pi / 2 := hθ_le.trans_lt hα_lt_pi2
      have hdet : 0 < det2 v₁ v₂ := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
      rcases hxR with ⟨q₀, hq₀, hq₀_eq⟩
      have hxQ_empty : ∀ s ∈ S, s - x ∉ rightQuadrant v₁ v₂ := by
        intro s hs hmem
        rw [rightQuadrant_eq_inter_rightHalfPlane hdet] at hq₀ hmem
        have hsum : q₀ + (s - x) ∈ rightQuadrant v₁ v₂ := by
          rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff,
            mem_rightHalfPlane_iff, mem_rightHalfPlane_iff]
          rw [mem_inter_iff, mem_rightHalfPlane_iff, mem_rightHalfPlane_iff] at hq₀ hmem
          rw [det2_add_right, det2_add_right]
          exact ⟨by linarith, by linarith⟩
        have hs_in : s ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ :=
          ⟨q₀ + (s - x), hsum, by
            change q₀ + (s - x) + p = s
            have hx_eq : q₀ + p = x := hq₀_eq
            rw [← hx_eq]; abel⟩
        exact Set.eq_empty_iff_forall_notMem.mp hempR s ⟨hs_in, hs⟩
      obtain ⟨θ₁, _, hθ₁⟩ := exists_unitDir_of_norm_eq_one hv₁_n
      let φ : ℝ := θ / 2
      have hφ_pos : 0 < φ := by positivity
      have hφ_lt : φ < Real.pi / 4 := by dsimp only [φ]; linarith
      let u₀ : Plane := unitDir (θ₁ + φ)
      let u₀p : Plane := unitDir (θ₁ + φ + Real.pi / 2)
      have hv₁_decomp : v₁ = Real.cos φ • u₀ - Real.sin φ • u₀p := by
        ext k; fin_cases k
        · change v₁ 0 = (Real.cos φ • u₀ - Real.sin φ • u₀p) 0
          rw [hθ₁]
          simp only [u₀, u₀p, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            unitDir_apply_zero, Real.cos_add_pi_div_two]
          conv_lhs => rw [show θ₁ = (θ₁ + φ) - φ by ring, Real.cos_sub]
          ring
        · change v₁ 1 = (Real.cos φ • u₀ - Real.sin φ • u₀p) 1
          rw [hθ₁]
          simp only [u₀, u₀p, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            unitDir_apply_one, Real.sin_add_pi_div_two]
          conv_lhs => rw [show θ₁ = (θ₁ + φ) - φ by ring, Real.sin_sub]
          ring
      have hv₂_decomp : v₂ = Real.cos φ • u₀ + Real.sin φ • u₀p := by
        have hv₂_eq : v₂ = unitDir (θ₁ + θ) := by
          have hrot : EuclideanGeometry.planarRot θ (unitDir θ₁) = v₂ := by
            rw [← hθ₁]; exact planarRot_ccwAngle_eq hv₁_n hv₂_n
          rw [planarRot_unitDir, add_comm] at hrot
          exact hrot.symm
        ext k; fin_cases k
        · change v₂ 0 = (Real.cos φ • u₀ + Real.sin φ • u₀p) 0
          rw [hv₂_eq]
          simp only [u₀, u₀p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            unitDir_apply_zero, Real.cos_add_pi_div_two]
          rw [show θ₁ + θ = (θ₁ + φ) + φ by dsimp only [φ]; ring, Real.cos_add]; ring
        · change v₂ 1 = (Real.cos φ • u₀ + Real.sin φ • u₀p) 1
          rw [hv₂_eq]
          simp only [u₀, u₀p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            unitDir_apply_one, Real.sin_add_pi_div_two]
          rw [show θ₁ + θ = (θ₁ + φ) + φ by dsimp only [φ]; ring, Real.sin_add]; ring
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos φ := by
        have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
        rw [← hcos_pi3]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hφ_pos.le (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
      have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ_pos.le
      have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ_pos.le
        (by linarith [Real.pi_pos])
      have hS_half : ∀ s ∈ S, -Real.sin φ * R ≤ Real.cos φ * det2 u₀ (s - x) := by
        intro s hs
        have hnotR := hxQ_empty s hs
        rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff,
          mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, not_and_or, not_lt, not_lt] at hnotR
        have habs : |det2 u₀p (s - x)| ≤ R :=
          (abs_det2_le u₀p (s - x)).trans (by rw [norm_unitDir, one_mul]; exact hS_ball s hs)
        have hlo : -R ≤ det2 u₀p (s - x) := (abs_le.mp habs).1
        have hhi : det2 u₀p (s - x) ≤ R := (abs_le.mp habs).2
        rcases hnotR with h1 | h2
        · rw [hv₁_decomp, det2_sub_left, det2_smul_left', det2_smul_left'] at h1
          nlinarith
        · rw [hv₂_decomp, det2_add_left, det2_smul_left', det2_smul_left'] at h2
          nlinarith
      have hconv_half : Convex ℝ {z : Plane | -Real.sin φ * R ≤ Real.cos φ * det2 u₀ (z - x)} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
        have hlin : a • z₁ + b • z₂ - x = a • (z₁ - x) + b • (z₂ - x) := by
          calc a • z₁ + b • z₂ - x = a • z₁ + b • z₂ - (a + b) • x := by rw [hab, one_smul]
            _ = a • (z₁ - x) + b • (z₂ - x) := by module
        rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
        have hmul := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
          (mul_le_mul_of_nonneg_left hz₂ hb)
        have hlhs : a * (-Real.sin φ * R) + b * (-Real.sin φ * R) = -Real.sin φ * R := by
          linear_combination (-Real.sin φ * R) * hab
        linarith
      have hCH_half : convexHull ℝ S ⊆
          {z : Plane | -Real.sin φ * R ≤ Real.cos φ * det2 u₀ (z - x)} :=
        convexHull_min hS_half hconv_half
      let y : Plane := x - (r / 2) • u₀p
      have hy_ball : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm, show y - x = -((r / 2) • u₀p) by dsimp only [y]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]
        linarith
      have hy_in : -Real.sin φ * R ≤ Real.cos φ * det2 u₀ (y - x) := hCH_half (hball hy_ball)
      have hdet_y : det2 u₀ (y - x) = -(r / 2) := by
        rw [show y - x = -(r / 2) • u₀p by dsimp only [y]; module, det2_smul_right',
          det2_unitDir_unitDir]
        simp [show θ₁ + φ + Real.pi / 2 - (θ₁ + φ) = Real.pi / 2 by ring]
      rw [hdet_y] at hy_in
      have h1 : Real.cos φ * (r / 2) ≤ Real.sin φ * R := by linarith
      have h2 : (1 / 2) * (r / 2) ≤ Real.cos φ * (r / 2) :=
        mul_le_mul_of_nonneg_right hcos_ge (by positivity)
      have h3 : Real.sin φ * R ≤ φ * R := mul_le_mul_of_nonneg_right hsin_le hR_pos.le
      have h4 : θ * R < r / 2 := by
        have hlt : θ < r / (2 * R) := hθ_le.trans_lt hα_lt_rR
        have := (lt_div_iff₀ (show (0 : ℝ) < 2 * R by positivity)).mp hlt
        linarith
      dsimp only [φ] at h3
      linarith
    rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
    · have hS_half : S ⊆ {z : Plane | det2 v (z - p) ≤ 0} := by
        intro s hs
        change det2 v (s - p) ≤ 0
        by_contra hlt
        push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp s
          ⟨⟨s - p, mem_leftHalfPlane_iff.mpr hlt, sub_add_cancel s p⟩, hs⟩
      have hconv_half : Convex ℝ {z : Plane | det2 v (z - p) ≤ 0} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
        have hlin : a • z₁ + b • z₂ - p = a • (z₁ - p) + b • (z₂ - p) := by
          calc a • z₁ + b • z₂ - p = a • z₁ + b • z₂ - (a + b) • p := by rw [hab, one_smul]
            _ = a • (z₁ - p) + b • (z₂ - p) := by module
        rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
        nlinarith
      have hx_le : det2 v (x - p) ≤ 0 := convexHull_min hS_half hconv_half (interior_subset hx_int)
      rcases hxI with ⟨w, hw, rfl⟩
      rw [add_sub_cancel_right] at hx_le
      linarith [mem_leftHalfPlane_iff.mp hw]
    · have hS_half : S ⊆ {z : Plane | 0 ≤ det2 v (z - p)} := by
        intro s hs
        change 0 ≤ det2 v (s - p)
        by_contra hlt
        push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp s
          ⟨⟨s - p, mem_rightHalfPlane_iff.mpr hlt, sub_add_cancel s p⟩, hs⟩
      have hconv_half : Convex ℝ {z : Plane | 0 ≤ det2 v (z - p)} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
        have hlin : a • z₁ + b • z₂ - p = a • (z₁ - p) + b • (z₂ - p) := by
          calc a • z₁ + b • z₂ - p = a • z₁ + b • z₂ - (a + b) • p := by rw [hab, one_smul]
            _ = a • (z₁ - p) + b • (z₂ - p) := by module
        rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
        nlinarith
      have hx_ge : 0 ≤ det2 v (x - p) := convexHull_min hS_half hconv_half (interior_subset hx_int)
      rcases hxI with ⟨w, hw, rfl⟩
      rw [add_sub_cancel_right] at hx_ge
      linarith [mem_rightHalfPlane_iff.mp hw]
    · exact hright_contra v₁ v₂ hp hxI hemp
    · rw [leftQuadrant_eq_rightQuadrant_neg] at hxI hemp
      exact hright_contra (-v₁) (-v₂) (isDPair_neg (hD i) hp) hxI hemp
  refine ⟨hmono_hull, hevent, fun x hx ↦ ?_, hupper⟩
  obtain ⟨i, hi⟩ := (hevent x hx).exists
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- **Corollary 3.6, item 4** (`main.tex:829-834`, compact-set form):
When `S ⊆ ℝ²` is compact, `convexHull ℝ S` is closed, so the monotone limit satisfies the exact
sandwich `interior (convexHull ℝ S) ⊆ ⋃ i, dConvexHull (D i) S ⊆ convexHull ℝ S`. -/
theorem dConvexHull_tendsto_convexHull_compact {S : Set Plane} (hS : IsCompact S)
    {D : ℕ → Set Plane} (hD : ∀ i, IsDirectionSet (D i))
    (hclosed : ∀ i, IsClosed (D i)) (hne : ∀ i, (D i).Nonempty)
    (hmono : Monotone D)
    (htend : Tendsto (fun i ↦ directionDensity (D i)) atTop (𝓝 0)) :
    Monotone (fun i ↦ dConvexHull (D i) S) ∧
    interior (convexHull ℝ S) ⊆ ⋃ i, dConvexHull (D i) S ∧
    (⋃ i, dConvexHull (D i) S) ⊆ convexHull ℝ S := by
  have hmain := dConvexHull_tendsto_convexHull hS.isBounded hD hclosed hne hmono htend
  refine ⟨hmain.1, hmain.2.2.1, ?_⟩
  have hcl : closure (convexHull ℝ S) = convexHull ℝ S :=
    (isClosed_convexHull_of_isCompact hS).closure_eq
  exact hcl ▸ hmain.2.2.2

/-! ### Counterexamples for Corollary 3.6 (`main.tex:825-834`) -/

/-- **Counterexample to Corollary 3.6, item 3** (`main.tex:825-827`) without closedness of
`D₁`: taking `D₁` to be the open double arc `±{unitDir θ | θ ∈ (π/4, 3π/4)}`, `D₂ = allDirections`,
and `S = {(-1, 0), (1, 0)}`, we have `D₁ ⊆ D₂` with `D₁` nonempty, yet
`(0, 1) ∈ dConvexHull D₁ S \ dConvexHull D₂ S`. -/
theorem corollary3_6_item3_counterexample_nonclosed :
    ∃ (D₁ D₂ S : Set Plane), IsDirectionSet D₁ ∧ IsDirectionSet D₂ ∧ D₁.Nonempty ∧
      D₁ ⊆ D₂ ∧ ¬ (dConvexHull D₁ S ⊆ dConvexHull D₂ S) := by
  let D₁ : Set Plane :=
    {v : Plane | ∃ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4), v = unitDir θ ∨ v = -unitDir θ}
  let S : Set Plane := {EuclideanGeometry.planarPoint (-1) 0, EuclideanGeometry.planarPoint 1 0}
  refine ⟨D₁, allDirections, S, ?_, isDirectionSet_allDirections, ?_, ?_, ?_⟩
  · refine isDirectionSet_iff.mpr ⟨?_, ?_⟩
    · rintro v ⟨θ, _, rfl | rfl⟩
      · exact norm_unitDir θ
      · rw [norm_neg]; exact norm_unitDir θ
    · rintro v ⟨θ, hθ, rfl | rfl⟩
      · exact ⟨θ, hθ, Or.inr rfl⟩
      · exact ⟨θ, hθ, Or.inl (neg_neg _)⟩
  · exact ⟨unitDir (Real.pi / 2), Real.pi / 2,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Or.inl rfl⟩
  · rintro v ⟨θ, _, rfl | rfl⟩
    · exact mem_allDirections_iff.mpr (norm_unitDir θ)
    · exact mem_allDirections_iff.mpr (by rw [norm_neg]; exact norm_unitDir θ)
  · intro hsub
    let x : Plane := EuclideanGeometry.planarPoint 0 1
    have hx_not : x ∉ dConvexHull allDirections S := by
      rw [dConvexHull_allDirections_eq_closure_convexHull]
      have hS_sub : S ⊆ {p : Plane | p 1 = 0} := by
        intro p hp; rcases hp with rfl | rfl <;> simp [EuclideanGeometry.planarPoint_apply_one]
      have hconv_line : Convex ℝ {p : Plane | p 1 = 0} := by
        intro p hp q hq a b _ _ _
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
        rw [hp, hq]; ring
      have hclosed_line : IsClosed {p : Plane | p 1 = 0} :=
        isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
      intro hx_cl
      have hx0 : x 1 = 0 := closure_minimal (convexHull_min hS_sub hconv_line) hclosed_line hx_cl
      simp [x, EuclideanGeometry.planarPoint_apply_one] at hx0
    have hno_pair : ∀ v₁ v₂ : Plane, ¬ IsDPair D₁ v₁ v₂ := by
      intro v₁ v₂ hp
      obtain ⟨hv₁, _, _, hno⟩ := isDPair_iff.mp hp
      have hα_pos : 0 < ccwAngle v₁ v₂ := ccwAngle_pos v₁ v₂
      rcases hv₁ with ⟨θ, hθ, rfl | rfl⟩
      · let δ : ℝ := min ((3 * Real.pi / 4 - θ) / 2) (ccwAngle (unitDir θ) v₂ / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith [hθ.2]) (by positivity)
        have hδ_le1 : δ ≤ (3 * Real.pi / 4 - θ) / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ ccwAngle (unitDir θ) v₂ / 2 := min_le_right _ _
        have hwD₁ : unitDir (θ + δ) ∈ D₁ :=
          ⟨θ + δ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, Or.inl rfl⟩
        have hang : ccwAngle (unitDir θ) (unitDir (θ + δ)) = δ := by
          rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith [Real.pi_pos, hθ.1, hθ.2])]; ring
        exact hno (unitDir (θ + δ)) hwD₁ (by rw [hang]; linarith)
      · let δ : ℝ := min ((3 * Real.pi / 4 - θ) / 2) (ccwAngle (-unitDir θ) v₂ / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith [hθ.2]) (by positivity)
        have hδ_le1 : δ ≤ (3 * Real.pi / 4 - θ) / 2 := min_le_left _ _
        have hδ_le2 : δ ≤ ccwAngle (-unitDir θ) v₂ / 2 := min_le_right _ _
        have hwD₁ : -unitDir (θ + δ) ∈ D₁ :=
          ⟨θ + δ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, Or.inr rfl⟩
        have hang : ccwAngle (-unitDir θ) (-unitDir (θ + δ)) = δ := by
          rw [ccwAngle_neg_neg,
            ccwAngle_unitDir_unitDir (by linarith) (by linarith [Real.pi_pos, hθ.1, hθ.2])]
          ring
        exact hno (-unitDir (θ + δ)) hwD₁ (by rw [hang]; linarith)
    have htrig : ∀ θ ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4),
        |Real.cos θ| < Real.sin θ := by
      intro θ hθ
      rw [abs_lt]
      constructor
      · have h1 : Real.cos θ + Real.sin θ = Real.sqrt 2 * Real.sin (θ + Real.pi / 4) := by
          rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
          have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
            have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
          calc Real.cos θ + Real.sin θ
              = Real.sin θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) +
                Real.cos θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by rw [hsq]; ring
            _ = Real.sqrt 2 * (Real.sin θ * (Real.sqrt 2 / 2) +
                Real.cos θ * (Real.sqrt 2 / 2)) := by ring
        have hpos : 0 < Real.sin (θ + Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])
        have : 0 < Real.cos θ + Real.sin θ := by rw [h1]; positivity
        linarith
      · have h1 : Real.sin θ - Real.cos θ = Real.sqrt 2 * Real.sin (θ - Real.pi / 4) := by
          rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
          have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
            have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
          calc Real.sin θ - Real.cos θ
              = Real.sin θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) -
                Real.cos θ * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by rw [hsq]; ring
            _ = Real.sqrt 2 * (Real.sin θ * (Real.sqrt 2 / 2) -
                Real.cos θ * (Real.sqrt 2 / 2)) := by ring
        have hpos : 0 < Real.sin (θ - Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
        have : 0 < Real.sin θ - Real.cos θ := by rw [h1]; positivity
        linarith
    have hx_in : x ∈ dConvexHull D₁ S := by
      rw [mem_dConvexHull_iff]
      intro I hI hxI
      rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, p, rfl⟩
      rcases mem_directionQuadrants_iff.mp hQ with ⟨v, hvD₁, rfl | rfl⟩ | ⟨v₁, v₂, hp, _⟩
      · rcases hxI with ⟨w, hw, hwp⟩
        have hwx : det2 v (x - p) > 0 := by
          have : x - p = w := by rw [← hwp, add_sub_cancel_right]
          rw [this]; exact mem_leftHalfPlane_iff.mp hw
        rcases hvD₁ with ⟨θ, hθ, rfl | rfl⟩
        · have hsin_gt : Real.cos θ < Real.sin θ := (abs_lt.mp (htrig θ hθ)).2
          refine ⟨EuclideanGeometry.planarPoint (-1) 0,
            ⟨EuclideanGeometry.planarPoint (-1) 0 - p, ?_, sub_add_cancel _ p⟩, Or.inl rfl⟩
          rw [mem_leftHalfPlane_iff, show EuclideanGeometry.planarPoint (-1) 0 - p =
            (x - p) + (EuclideanGeometry.planarPoint (-1) 0 - x) by abel, det2_add_right]
          have hd : det2 (unitDir θ) (EuclideanGeometry.planarPoint (-1) 0 - x) =
              Real.sin θ - Real.cos θ := by
            rw [det2_eq]; simp [x, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
              EuclideanGeometry.planarPoint_apply_one]; ring
          linarith
        · have hsin_gt : -Real.sin θ < Real.cos θ := (abs_lt.mp (htrig θ hθ)).1
          refine ⟨EuclideanGeometry.planarPoint 1 0,
            ⟨EuclideanGeometry.planarPoint 1 0 - p, ?_, sub_add_cancel _ p⟩, Or.inr rfl⟩
          rw [mem_leftHalfPlane_iff, show EuclideanGeometry.planarPoint 1 0 - p =
            (x - p) + (EuclideanGeometry.planarPoint 1 0 - x) by abel, det2_add_right]
          have hd : det2 (-unitDir θ) (EuclideanGeometry.planarPoint 1 0 - x) =
              Real.sin θ + Real.cos θ := by
            rw [det2_neg_left, det2_eq]; simp [x, PiLp.sub_apply,
              EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          linarith
      · rcases hxI with ⟨w, hw, hwp⟩
        have hwx : det2 v (x - p) < 0 := by
          have : x - p = w := by rw [← hwp, add_sub_cancel_right]
          rw [this]; exact mem_rightHalfPlane_iff.mp hw
        rcases hvD₁ with ⟨θ, hθ, rfl | rfl⟩
        · have hsin_gt : -Real.sin θ < Real.cos θ := (abs_lt.mp (htrig θ hθ)).1
          refine ⟨EuclideanGeometry.planarPoint 1 0,
            ⟨EuclideanGeometry.planarPoint 1 0 - p, ?_, sub_add_cancel _ p⟩, Or.inr rfl⟩
          rw [mem_rightHalfPlane_iff, show EuclideanGeometry.planarPoint 1 0 - p =
            (x - p) + (EuclideanGeometry.planarPoint 1 0 - x) by abel, det2_add_right]
          have hd : det2 (unitDir θ) (EuclideanGeometry.planarPoint 1 0 - x) =
              -(Real.sin θ + Real.cos θ) := by
            rw [det2_eq]; simp [x, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
              EuclideanGeometry.planarPoint_apply_one]; ring
          linarith
        · have hsin_gt : Real.cos θ < Real.sin θ := (abs_lt.mp (htrig θ hθ)).2
          refine ⟨EuclideanGeometry.planarPoint (-1) 0,
            ⟨EuclideanGeometry.planarPoint (-1) 0 - p, ?_, sub_add_cancel _ p⟩, Or.inl rfl⟩
          rw [mem_rightHalfPlane_iff, show EuclideanGeometry.planarPoint (-1) 0 - p =
            (x - p) + (EuclideanGeometry.planarPoint (-1) 0 - x) by abel, det2_add_right]
          have hd : det2 (-unitDir θ) (EuclideanGeometry.planarPoint (-1) 0 - x) =
              -(Real.sin θ - Real.cos θ) := by
            rw [det2_neg_left, det2_eq]; simp [x, PiLp.sub_apply,
              EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
            ring
          linarith
      · exact absurd hp (hno_pair v₁ v₂)
    exact hx_not (hsub hx_in)

/-- **Counterexample to Corollary 3.6, item 4** (`main.tex:829-834`) without closedness of
`S`: for the open unit disk `S = Metric.ball 0 1` (bounded and convex) and the constant sequence
`D i = allDirections` (closed, nonempty, monotone, `directionDensity (D i) = 0 → 0`), every
`dConvexHull (D i) S` equals the closed unit disk `Metric.closedBall 0 1`, so
`(1, 0) ∈ (⋃ i, dConvexHull (D i) S) \ convexHull ℝ S`. -/
theorem corollary3_6_item4_counterexample_nonclosed_set :
    ∃ (S : Set Plane) (D : ℕ → Set Plane),
      Bornology.IsBounded S ∧ (∀ i, IsDirectionSet (D i)) ∧ (∀ i, IsClosed (D i)) ∧
      (∀ i, (D i).Nonempty) ∧ Monotone D ∧
      Tendsto (fun i ↦ directionDensity (D i)) atTop (𝓝 0) ∧
      ¬ ((⋃ i, dConvexHull (D i) S) ⊆ convexHull ℝ S) := by
  let S : Set Plane := Metric.ball (0 : Plane) 1
  let D : ℕ → Set Plane := fun _ ↦ allDirections
  refine ⟨S, D, Metric.isBounded_ball, fun _ ↦ isDirectionSet_allDirections,
    fun _ ↦ isClosed_allDirections,
    fun _ ↦ ⟨unitDir 0, mem_allDirections_iff.mpr (norm_unitDir 0)⟩,
    fun _ _ _ ↦ Subset.rfl, ?_, ?_⟩
  · simp only [D, directionDensity_allDirections]
    exact tendsto_const_nhds
  · intro hsub
    have hch : convexHull ℝ S = S := (convex_ball (0 : Plane) 1).convexHull_eq
    have hmem_union : unitDir 0 ∈ ⋃ i, dConvexHull (D i) S := by
      refine mem_iUnion.mpr ⟨0, ?_⟩
      rw [dConvexHull_allDirections_eq_closure_convexHull, hch,
        closure_ball (0 : Plane) one_ne_zero, Metric.mem_closedBall, dist_zero_right, norm_unitDir]
    have hmem_S : unitDir 0 ∈ S := by rw [← hch]; exact hsub hmem_union
    rw [Metric.mem_ball, dist_zero_right, norm_unitDir] at hmem_S
    exact lt_irrefl 1 hmem_S

end Papers.arxiv_1111_5340
