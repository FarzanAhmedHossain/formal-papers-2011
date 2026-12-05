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

public import Papers.arxiv_1111_5340.DirectionLimits

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active `D`-Pairs and the Exact Finite Staircase Theorem

This module establishes the combinatorial structure of `D`-pairs and the exact finite staircase
characterization of `dConvexHull D S` for finite planar point sets `S`:

* Uniqueness and disjoint open counterclockwise arcs of distinct `D`-pairs, implying countability
  of the set of `D`-pairs (`countable_dpairs`).
* Finiteness of active `D`-pairs `activeDPairs D S` when `directionDensity D < π` and `S` is
  finite (`activeDPairs_finite`).
* The exact finite staircase characterization (`mem_dConvexHull_iff_staircase`).

## Main results

* `isDPair_right_unique`, `dpair_openArc_disjoint`, `countable_dpairs`.
* `activeDPairs`, `activeDPairs_finite`, `exists_det2_eq`, `forall_rightQuadrant_hit_iff`,
  `mem_dConvexHull_iff_staircase`.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-! ### Uniqueness, disjoint open arcs, and countability of `D`-pairs -/

/-- A `D`-pair `(v₁, v₂)` is uniquely determined by its first vector `v₁`. -/
theorem isDPair_right_unique {D : Set Plane} (hD : IsDirectionSet D)
    {v₁ v₂ v₂' : Plane} (hp : IsDPair D v₁ v₂) (hp' : IsDPair D v₁ v₂') :
    v₂ = v₂' := by
  obtain ⟨hv₁, hv₂, _, hno⟩ := isDPair_iff.mp hp
  obtain ⟨_, hv₂', _, hno'⟩ := isDPair_iff.mp hp'
  have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₁
  have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₂
  have hv₂'_n : ‖v₂'‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₂'
  have heq : ccwAngle v₁ v₂ = ccwAngle v₁ v₂' :=
    le_antisymm (not_lt.mp (hno v₂' hv₂')) (not_lt.mp (hno' v₂ hv₂))
  have h1 := planarRot_ccwAngle_eq hv₁_n hv₂_n
  have h2 := planarRot_ccwAngle_eq hv₁_n hv₂'_n
  rw [← h1, ← h2, heq]

/-- Distinct `D`-pairs have disjoint open counterclockwise arcs on the unit circle. -/
theorem dpair_openArc_disjoint {D : Set Plane} (hD : IsDirectionSet D)
    {v₁ v₂ w₁ w₂ u : Plane} (hp : IsDPair D v₁ v₂) (hq : IsDPair D w₁ w₂)
    (hne : (v₁, v₂) ≠ (w₁, w₂)) (hu : ‖u‖ = 1)
    (h1 : ccwAngle v₁ u < ccwAngle v₁ v₂) :
    ¬ (ccwAngle w₁ u < ccwAngle w₁ w₂) := by
  intro h2
  have hv₁w₁ : v₁ ≠ w₁ := fun heq ↦ hne (Prod.ext heq (isDPair_right_unique hD hp (heq ▸ hq)))
  obtain ⟨hv₁, _, _, hno_v⟩ := isDPair_iff.mp hp
  obtain ⟨hw₁, _, _, hno_w⟩ := isDPair_iff.mp hq
  have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₁
  have hw₁_n : ‖w₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hw₁
  have hle_vw : ccwAngle v₁ v₂ ≤ ccwAngle v₁ w₁ := not_lt.mp (hno_v w₁ hw₁)
  have hle_wv : ccwAngle w₁ w₂ ≤ ccwAngle w₁ v₁ := not_lt.mp (hno_w v₁ hv₁)
  have hlt1 : ccwAngle v₁ u < ccwAngle v₁ w₁ := lt_of_lt_of_le h1 hle_vw
  have hlt2 : ccwAngle w₁ u < ccwAngle w₁ v₁ := lt_of_lt_of_le h2 hle_wv
  have hadd1 := ccwAngle_add_of_lt hv₁_n hu hw₁_n hlt1
  have hadd2 := ccwAngle_add_of_lt hw₁_n hu hv₁_n hlt2
  have huv₁ : v₁ ≠ u := by
    intro heq
    have hself := ccwAngle_self_of_norm_eq_one hv₁_n
    have hle_pi := ccwAngle_le_pi_of_isDPair hD hp
    rw [← heq, hself] at h1
    linarith [Real.pi_pos]
  have huw₁ : w₁ ≠ u := by
    intro heq
    have hself := ccwAngle_self_of_norm_eq_one hw₁_n
    have hle_pi := ccwAngle_le_pi_of_isDPair hD hq
    rw [← heq, hself] at h2
    linarith [Real.pi_pos]
  have hsym1 := ccwAngle_add_symm hv₁_n hu huv₁
  have hsym2 := ccwAngle_add_symm hw₁_n hu huw₁
  have hsym3 := ccwAngle_add_symm hv₁_n hw₁_n hv₁w₁
  linarith [Real.pi_pos]

/-- The set of all `D`-pairs of any direction set `D` is countable. -/
theorem countable_dpairs {D : Set Plane} (hD : IsDirectionSet D) :
    ({p : Plane × Plane | IsDPair D p.1 p.2}).Countable := by
  have hex_rat : ∀ p : {p : Plane × Plane // IsDPair D p.1 p.2},
      ∃ q : ℚ, ccwAngle p.1.1 (unitDir (q : ℝ)) < ccwAngle p.1.1 p.1.2 := by
    intro ⟨⟨v₁, v₂⟩, hp⟩
    have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
    obtain ⟨θ₁, _, hθ₁⟩ := exists_unitDir_of_norm_eq_one hv₁_n
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show θ₁ < θ₁ + ccwAngle v₁ v₂ by linarith [ccwAngle_pos v₁ v₂])
    refine ⟨q, ?_⟩
    change ccwAngle v₁ (unitDir (q : ℝ)) < ccwAngle v₁ v₂
    have hle_pi := ccwAngle_le_pi_of_isDPair hD hp
    conv_lhs => rw [hθ₁]
    rw [ccwAngle_unitDir_unitDir (by linarith) (by linarith [Real.pi_pos])]
    linarith
  let f : {p : Plane × Plane // IsDPair D p.1 p.2} → ℚ := fun p ↦ Classical.choose (hex_rat p)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hfeq
    by_contra hne
    have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 := Classical.choose_spec (hex_rat p₁)
    have h2 := Classical.choose_spec (hex_rat p₂)
    change ccwAngle p₁.1.1 (unitDir (f p₁ : ℝ)) < ccwAngle p₁.1.1 p₁.1.2 at h1
    change ccwAngle p₂.1.1 (unitDir (f p₂ : ℝ)) < ccwAngle p₂.1.1 p₂.1.2 at h2
    rw [← hfeq] at h2
    exact dpair_openArc_disjoint hD p₁.2 p₂.2 hne' (norm_unitDir _) h1 h2
  exact Set.countable_coe_iff.mp hf_inj.countable

/-! ### Active `D`-pairs and the exact finite staircase theorem -/

/-- The set of `D`-pairs `(v₁, v₂)` whose open counterclockwise arc contains at least one
difference direction `s₂ - s₁` between points `s₁, s₂ ∈ S`. -/
def activeDPairs (D S : Set Plane) : Set (Plane × Plane) :=
  {p | IsDPair D p.1 p.2 ∧
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, 0 < det2 p.1 (s₂ - s₁) ∧ det2 p.2 (s₂ - s₁) < 0}

/-- Membership characterization for `activeDPairs`. -/
theorem mem_activeDPairs_iff {D S : Set Plane} {p : Plane × Plane} :
    p ∈ activeDPairs D S ↔
      IsDPair D p.1 p.2 ∧
        ∃ s₁ ∈ S, ∃ s₂ ∈ S, 0 < det2 p.1 (s₂ - s₁) ∧ det2 p.2 (s₂ - s₁) < 0 := by rfl

/-- If `0 < det2 v₁ w` and `det2 v₂ w < 0` for unit vectors `v₁, v₂`, then `w / ‖w‖` lies strictly
inside the open counterclockwise arc from `v₁` to `v₂`. -/
theorem ccwAngle_lt_of_det2_pos_neg {v₁ v₂ w : Plane}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (h1 : 0 < det2 v₁ w) (h2 : det2 v₂ w < 0) :
    ccwAngle v₁ ((‖w‖)⁻¹ • w) < ccwAngle v₁ v₂ := by
  have hw_ne : w ≠ 0 := by
    intro h; rw [h, show det2 v₁ 0 = 0 by rw [det2_eq]; simp] at h1; exact lt_irrefl 0 h1
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : Plane := (‖w‖)⁻¹ • w
  have hu_n : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hwn.le, inv_mul_cancel₀ hwn.ne']
  have hd1 : 0 < det2 v₁ u := by
    dsimp only [u]; rw [det2_smul_right']; exact mul_pos (inv_pos.mpr hwn) h1
  have hd2 : det2 v₂ u < 0 := by
    dsimp only [u]; rw [det2_smul_right']; exact mul_neg_of_pos_of_neg (inv_pos.mpr hwn) h2
  have hsin1 : 0 < Real.sin (ccwAngle v₁ u) := by rwa [← det2_eq_sin_ccwAngle hv₁ hu_n]
  have hlt_pi : ccwAngle v₁ u < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ ccwAngle v₁ u := not_lt.mp hge
    have hsin_le : Real.sin (ccwAngle v₁ u) ≤ 0 := by
      rw [show ccwAngle v₁ u = (ccwAngle v₁ u - Real.pi) + Real.pi by ring, Real.sin_add_pi]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle v₁ u - Real.pi)
        (by linarith) (by linarith [ccwAngle_le_two_pi v₁ u])]
    linarith
  by_contra hge
  have hle : ccwAngle v₁ v₂ ≤ ccwAngle v₁ u := not_lt.mp hge
  by_cases heq : ccwAngle v₁ v₂ = ccwAngle v₁ u
  · have hueq : u = v₂ := by
      have ha := planarRot_ccwAngle_eq hv₁ hv₂
      have hb := planarRot_ccwAngle_eq hv₁ hu_n
      rw [← ha, ← hb, heq]
    rw [hueq, det2_self] at hd2
    exact lt_irrefl 0 hd2
  · have hlt : ccwAngle v₁ v₂ < ccwAngle v₁ u := lt_of_le_of_ne hle heq
    have hadd := ccwAngle_add_of_lt hv₁ hv₂ hu_n hlt
    have hsin2 : 0 < Real.sin (ccwAngle v₂ u) :=
      Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos v₂ u) (by linarith [ccwAngle_pos v₁ v₂])
    rw [← det2_eq_sin_ccwAngle hv₂ hu_n] at hsin2
    linarith

/-- For a finite planar point set `S` and direction set `D`, there are only finitely many
active `D`-pairs. -/
theorem activeDPairs_finite {D S : Set Plane} (hD : IsDirectionSet D) (hS : S.Finite) :
    (activeDPairs D S).Finite := by
  have hex : ∀ p : {p : Plane × Plane // p ∈ activeDPairs D S},
      ∃ q : {q : Plane × Plane // q ∈ S ×ˢ S},
        0 < det2 p.1.1 (q.1.2 - q.1.1) ∧ det2 p.1.2 (q.1.2 - q.1.1) < 0 := by
    intro ⟨p, hp⟩
    obtain ⟨_, s₁, hs₁, s₂, hs₂, h1, h2⟩ := mem_activeDPairs_iff.mp hp
    exact ⟨⟨(s₁, s₂), ⟨hs₁, hs₂⟩⟩, h1, h2⟩
  let g : {p : Plane × Plane // p ∈ activeDPairs D S} → {q : Plane × Plane // q ∈ S ×ˢ S} :=
    fun p ↦ Classical.choose (hex p)
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ heq
    by_contra hne
    have hne' : p₁.1 ≠ p₂.1 := fun h ↦ hne (Subtype.ext h)
    have h1 := Classical.choose_spec (hex p₁)
    have h2 := Classical.choose_spec (hex p₂)
    change 0 < det2 p₁.1.1 ((g p₁).1.2 - (g p₁).1.1) ∧
      det2 p₁.1.2 ((g p₁).1.2 - (g p₁).1.1) < 0 at h1
    change 0 < det2 p₂.1.1 ((g p₂).1.2 - (g p₂).1.1) ∧
      det2 p₂.1.2 ((g p₂).1.2 - (g p₂).1.1) < 0 at h2
    rw [← heq] at h2
    have hp₁ := (mem_activeDPairs_iff.mp p₁.2).1
    have hp₂ := (mem_activeDPairs_iff.mp p₂.2).1
    have hv₁_n : ‖p₁.1.1‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp₁).1
    have hv₂_n : ‖p₁.1.2‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp₁).2.1
    have hw₁_n : ‖p₂.1.1‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp₂).1
    have hw₂_n : ‖p₂.1.2‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp₂).2.1
    let w : Plane := (g p₁).1.2 - (g p₁).1.1
    have hw_ne : w ≠ 0 := by
      intro hz
      have h0 : det2 p₁.1.1 w = 0 := by rw [hz, det2_eq]; simp
      linarith [h1.1]
    have hu_n : ‖(‖w‖)⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have ha1 := ccwAngle_lt_of_det2_pos_neg hv₁_n hv₂_n h1.1 h1.2
    have ha2 := ccwAngle_lt_of_det2_pos_neg hw₁_n hw₂_n h2.1 h2.2
    exact dpair_openArc_disjoint hD hp₁ hp₂ hne' hu_n ha1 ha2
  have : Finite {q : Plane × Plane // q ∈ S ×ˢ S} := (hS.prod hS).to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)

/-- Surjectivity of `q ↦ (det2 v₁ q, det2 v₂ q)` when `det2 v₁ v₂ ≠ 0`. -/
theorem exists_det2_eq {v₁ v₂ : Plane} (hdet : det2 v₁ v₂ ≠ 0) (a b : ℝ) :
    ∃ q : Plane, det2 v₁ q = a ∧ det2 v₂ q = b := by
  refine ⟨(-b / det2 v₁ v₂) • v₁ + (a / det2 v₁ v₂) • v₂, ?_, ?_⟩
  · rw [det2_add_right, det2_smul_right', det2_smul_right', det2_self, mul_zero, zero_add,
      div_mul_cancel₀ _ hdet]
  · rw [det2_add_right, det2_smul_right', det2_smul_right', det2_self, mul_zero, add_zero,
      det2_comm v₁ v₂]
    field_simp [hdet]

/-- For a finite set `S` and `0 < det2 v₁ v₂`, avoiding all empty translates of
`rightQuadrant v₁ v₂` is equivalent to weak domination by some `s ∈ S`. -/
theorem forall_rightQuadrant_hit_iff {v₁ v₂ : Plane} (hdet : 0 < det2 v₁ v₂)
    {S : Set Plane} (hS : S.Finite) {x : Plane} :
    (∀ p : Plane, x ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ →
      ((fun y ↦ y + p) '' rightQuadrant v₁ v₂ ∩ S).Nonempty) ↔
      ∃ s ∈ S, det2 v₁ s ≤ det2 v₁ x ∧ det2 v₂ s ≤ det2 v₂ x := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    classical
    let Sf : Finset Plane := hS.toFinset
    let gaps : Finset ℝ :=
      (Sf.image (fun s ↦ det2 v₁ s - det2 v₁ x) ∪ Sf.image (fun s ↦ det2 v₂ s - det2 v₂ x)).filter
        (fun t : ℝ ↦ 0 < t)
    let δ : ℝ := if hne : gaps.Nonempty then (gaps.min' hne) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · exact half_pos (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2
      · exact zero_lt_one
    have hδ_lt : ∀ t ∈ gaps, δ < t := by
      intro t ht
      dsimp only [δ]
      have hne : gaps.Nonempty := ⟨t, ht⟩
      simp only [hne, ↓reduceDIte]
      have hmin_le : gaps.min' hne ≤ t := Finset.min'_le gaps t ht
      have hmin_pos : 0 < gaps.min' hne := (Finset.mem_filter.mp (Finset.min'_mem gaps hne)).2
      linarith
    obtain ⟨p, hp1, hp2⟩ := exists_det2_eq hdet.ne' (det2 v₁ x + δ) (det2 v₂ x + δ)
    have hx_in : x ∈ (fun y ↦ y + p) '' rightQuadrant v₁ v₂ := by
      refine ⟨x - p, ?_, sub_add_cancel x p⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff, mem_rightHalfPlane_iff,
        mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right, hp1, hp2]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨s, ⟨w, hw, hws⟩, hsS⟩ := hall p hx_in
    have hw_eq : w = s - p := eq_sub_of_add_eq hws
    rw [hw_eq, rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff, mem_rightHalfPlane_iff,
      mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right, hp1, hp2] at hw
    by_cases h1 : det2 v₁ s ≤ det2 v₁ x
    · have h2 : det2 v₂ x < det2 v₂ s := hnot s hsS h1
      have hmem : det2 v₂ s - det2 v₂ x ∈ gaps := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hsS)),
          by linarith⟩
      linarith [hδ_lt _ hmem, hw.2]
    · push Not at h1
      have hmem : det2 v₁ s - det2 v₁ x ∈ gaps := Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr hsS)),
          by linarith⟩
      linarith [hδ_lt _ hmem, hw.1]
  · rintro ⟨s, hsS, hs1, hs2⟩ p ⟨w, hw, hwx⟩
    have hw_eq : w = x - p := eq_sub_of_add_eq hwx
    rw [hw_eq, rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff, mem_rightHalfPlane_iff,
      mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right] at hw
    refine ⟨s, ⟨s - p, ?_, sub_add_cancel s p⟩, hsS⟩
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff, mem_rightHalfPlane_iff,
      mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right]
    exact ⟨by linarith, by linarith⟩

/-- **Exact finite staircase theorem**: for a closed nonempty direction set `D` with
`directionDensity D < π` and a finite nonempty point set `S ⊆ ℝ²`, membership in `dConvexHull D S`
is equivalent to membership in `convexHull ℝ S` together with the finite list of staircase
inequalities for the active `D`-pairs `activeDPairs D S`. -/
theorem mem_dConvexHull_iff_staircase {D S : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hne : D.Nonempty) (hα : directionDensity D < Real.pi)
    (hS : S.Finite) (hSne : S.Nonempty) {x : Plane} :
    x ∈ dConvexHull D S ↔
      x ∈ convexHull ℝ S ∧
        ∀ p ∈ activeDPairs D S,
          (∃ s ∈ S, det2 p.1 s ≤ det2 p.1 x ∧ det2 p.2 s ≤ det2 p.2 x) ∧
          (∃ s ∈ S, det2 p.1 x ≤ det2 p.1 s ∧ det2 p.2 x ≤ det2 p.2 s) := by
  have hsub_ch : dConvexHull D S ⊆ convexHull ℝ S := by
    have hDsub : D ⊆ allDirections := fun v hv ↦
      mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hv)
    have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hne hDsub S
    rw [dConvexHull_allDirections_eq_closure_convexHull,
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS).isClosed.closure_eq] at h1
    exact h1
  constructor
  · intro hx
    refine ⟨hsub_ch hx, fun p hp ↦ ?_⟩
    have hpair : IsDPair D p.1 p.2 := (mem_activeDPairs_iff.mp hp).1
    have hv₁_n : ‖p.1‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair).1
    have hv₂_n : ‖p.2‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair).2.1
    have hdet : 0 < det2 p.1 p.2 := by
      rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
      exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
        ((ccwAngle_le_directionDensity hpair).trans_lt hα)
    rw [mem_dConvexHull_iff] at hx
    constructor
    · rw [← forall_rightQuadrant_hit_iff hdet hS]
      intro q hxq
      exact hx _ (mem_directionTranslates_iff'.mpr
        ⟨rightQuadrant p.1 p.2, mem_directionQuadrants_iff.mpr (Or.inr ⟨p.1, p.2, hpair,
          Or.inl rfl⟩), q, rfl⟩) hxq
    · have hdet_neg : 0 < det2 (-p.1) (-p.2) := by
        rw [det2_neg_left, det2_neg_right, neg_neg]; exact hdet
      have hdom := (forall_rightQuadrant_hit_iff hdet_neg hS).mp (fun q hxq ↦ by
        rw [← leftQuadrant_eq_rightQuadrant_neg] at hxq ⊢
        exact hx _ (mem_directionTranslates_iff'.mpr
          ⟨leftQuadrant p.1 p.2, mem_directionQuadrants_iff.mpr (Or.inr ⟨p.1, p.2, hpair,
            Or.inr rfl⟩), q, rfl⟩) hxq)
      obtain ⟨s, hsS, hs1, hs2⟩ := hdom
      rw [det2_neg_left, det2_neg_left] at hs1
      rw [det2_neg_left, det2_neg_left] at hs2
      exact ⟨s, hsS, by linarith, by linarith⟩
  · rintro ⟨hxCH, hact⟩
    rw [mem_dConvexHull_iff]
    intro I hI hxI
    rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, q, rfl⟩
    -- Half-planes always hit `S` because `x ∈ convexHull ℝ S`
    have hhalf_hit : ∀ v : Plane, x ∈ (fun y ↦ y + q) '' leftHalfPlane v →
        ((fun y ↦ y + q) '' leftHalfPlane v ∩ S).Nonempty := by
      intro v ⟨w, hw, hwx⟩
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hS_sub : S ⊆ {z : Plane | det2 v (z - q) ≤ 0} := by
        intro s hs
        change det2 v (s - q) ≤ 0
        by_contra hlt
        push Not at hlt
        exact Set.eq_empty_iff_forall_notMem.mp hemp s
          ⟨⟨s - q, mem_leftHalfPlane_iff.mpr hlt, sub_add_cancel s q⟩, hs⟩
      have hconv : Convex ℝ {z : Plane | det2 v (z - q) ≤ 0} := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        change det2 v (a • z₁ + b • z₂ - q) ≤ 0
        have hlin : a • z₁ + b • z₂ - q = a • (z₁ - q) + b • (z₂ - q) := by
          calc a • z₁ + b • z₂ - q = a • z₁ + b • z₂ - (a + b) • q := by rw [hab, one_smul]
            _ = a • (z₁ - q) + b • (z₂ - q) := by module
        rw [hlin, det2_add_right, det2_smul_right', det2_smul_right']
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hz₁)
          (mul_nonpos_of_nonneg_of_nonpos hb hz₂)
      have hxle : det2 v (x - q) ≤ 0 := convexHull_min hS_sub hconv hxCH
      have hw_eq : w = x - q := eq_sub_of_add_eq hwx
      rw [hw_eq, mem_leftHalfPlane_iff] at hw
      linarith
    -- Non-active `D`-pairs are dominated by the joint minimizer of `det2 v₁ + det2 v₂`
    have hright_dom : ∀ v₁ v₂ : Plane, IsDPair D v₁ v₂ →
        ∃ s ∈ S, det2 v₁ s ≤ det2 v₁ x ∧ det2 v₂ s ≤ det2 v₂ x := by
      intro v₁ v₂ hp
      by_cases hmem : (v₁, v₂) ∈ activeDPairs D S
      · exact (hact (v₁, v₂) hmem).1
      · have hno : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
            ¬ (0 < det2 v₁ (s₂ - s₁) ∧ det2 v₂ (s₂ - s₁) < 0) := by
          intro s₁ hs₁ s₂ hs₂ h12
          exact hmem ⟨hp, s₁, hs₁, s₂, hs₂, h12⟩
        classical
        let Sf : Finset Plane := hS.toFinset
        have hSf_ne : Sf.Nonempty := by
          obtain ⟨s₀, hs₀⟩ := hSne; exact ⟨s₀, hS.mem_toFinset.mpr hs₀⟩
        obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
          Sf.exists_min_image (fun s ↦ det2 v₁ s + det2 v₂ s) hSf_ne
        have hs₀S : s₀ ∈ S := hS.mem_toFinset.mp hs₀_mem
        have hmin_both : ∀ s ∈ S, det2 v₁ s₀ ≤ det2 v₁ s ∧ det2 v₂ s₀ ≤ det2 v₂ s := by
          intro s hs
          have hsum_le : det2 v₁ s₀ + det2 v₂ s₀ ≤ det2 v₁ s + det2 v₂ s :=
            hs₀_min s (hS.mem_toFinset.mpr hs)
          constructor
          · by_contra hlt
            push Not at hlt
            have h2 : 0 ≤ det2 v₂ (s₀ - s) := by
              by_contra hneg; push Not at hneg
              exact hno s hs s₀ hs₀S ⟨by rw [det2_sub_right]; linarith, hneg⟩
            rw [det2_sub_right] at h2; linarith
          · by_contra hlt
            push Not at hlt
            have h1 : det2 v₁ (s - s₀) ≤ 0 := by
              by_contra hpos; push Not at hpos
              exact hno s₀ hs₀S s hs ⟨hpos, by rw [det2_sub_right]; linarith⟩
            rw [det2_sub_right] at h1; linarith
        refine ⟨s₀, hs₀S, ?_, ?_⟩
        · have hconv : Convex ℝ {z : Plane | det2 v₁ s₀ ≤ det2 v₁ z} := by
            intro z₁ hz₁ z₂ hz₂ a b ha hb hab
            change det2 v₁ s₀ ≤ det2 v₁ z₁ at hz₁
            change det2 v₁ s₀ ≤ det2 v₁ z₂ at hz₂
            change det2 v₁ s₀ ≤ det2 v₁ (a • z₁ + b • z₂)
            rw [det2_add_right, det2_smul_right', det2_smul_right']
            have h1 := mul_le_mul_of_nonneg_left hz₁ ha
            have h2 := mul_le_mul_of_nonneg_left hz₂ hb
            have hsum : a * det2 v₁ s₀ + b * det2 v₁ s₀ = det2 v₁ s₀ := by
              rw [← add_mul, hab, one_mul]
            linarith
          exact convexHull_min (fun s hs ↦ (hmin_both s hs).1) hconv hxCH
        · have hconv : Convex ℝ {z : Plane | det2 v₂ s₀ ≤ det2 v₂ z} := by
            intro z₁ hz₁ z₂ hz₂ a b ha hb hab
            change det2 v₂ s₀ ≤ det2 v₂ z₁ at hz₁
            change det2 v₂ s₀ ≤ det2 v₂ z₂ at hz₂
            change det2 v₂ s₀ ≤ det2 v₂ (a • z₁ + b • z₂)
            rw [det2_add_right, det2_smul_right', det2_smul_right']
            have h1 := mul_le_mul_of_nonneg_left hz₁ ha
            have h2 := mul_le_mul_of_nonneg_left hz₂ hb
            have hsum : a * det2 v₂ s₀ + b * det2 v₂ s₀ = det2 v₂ s₀ := by
              rw [← add_mul, hab, one_mul]
            linarith
          exact convexHull_min (fun s hs ↦ (hmin_both s hs).2) hconv hxCH
    rcases mem_directionQuadrants_iff.mp hQ with ⟨v, _, rfl | rfl⟩ | ⟨v₁, v₂, hp, rfl | rfl⟩
    · exact hhalf_hit v hxI
    · have hrew : rightHalfPlane v = leftHalfPlane (-v) := by
        ext z; simp [mem_rightHalfPlane_iff, mem_leftHalfPlane_iff, det2_neg_left]
      rw [hrew] at hxI ⊢
      exact hhalf_hit (-v) hxI
    · have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
      have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
      have hdet : 0 < det2 v₁ v₂ := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
          ((ccwAngle_le_directionDensity hp).trans_lt hα)
      exact (forall_rightQuadrant_hit_iff hdet hS).mpr (hright_dom v₁ v₂ hp) q hxI
    · rw [leftQuadrant_eq_rightQuadrant_neg] at hxI ⊢
      have hp' := isDPair_neg hD hp
      have hv₁_n : ‖-v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp').1
      have hv₂_n : ‖-v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp').2.1
      have hdet : 0 < det2 (-v₁) (-v₂) := by
        rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
        exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
          ((ccwAngle_le_directionDensity hp').trans_lt hα)
      exact (forall_rightQuadrant_hit_iff hdet hS).mpr (hright_dom (-v₁) (-v₂) hp') q hxI

end Papers.arxiv_1111_5340
