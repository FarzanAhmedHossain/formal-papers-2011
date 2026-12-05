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

public import Papers.arxiv_1111_5340.LineArrangement

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Cone Geometry and Extremal Direction Sets (Section 3.1)

This module establishes the supporting geometry for **Lemma 3.7** (`lemma:on:boundary`,
`main.tex:845-851`):

* Classification of the extremal density case `directionDensity D = π` (`D = {v₀, -v₀}`) and
  explicit polygonal structure of `dConvexHull {v₀, -v₀} S`.
* Non-isolation of points in `dConvexHull D S \ S`, the supporting-direction theorem, and
  interiority in `convexHull ℝ S` when the local cone lacks antipodal pairs.

## Main results

* `unitDir_add_pi`, `segment_subset_dConvexHull_of_dir`.
* `exists_eq_pair_of_directionDensity_eq_pi`, `dConvexHull_pair_structure`.
* `no_isolated_outside_S`, `supporting_dir_mem_of_mem_dConvexHull_sdiff`,
  `mem_interior_convexHull_of_no_antipodal`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-- Rotating a unit direction by `π` negates it. -/
theorem unitDir_add_pi (θ : ℝ) : unitDir (θ + Real.pi) = -unitDir θ := by
  ext k; fin_cases k
  · simp [unitDir_apply_zero, Real.cos_add_pi]
  · simp [unitDir_apply_one, Real.sin_add_pi]

/-- If `v₁, v₂ ∈ dConvexHull D S` differ along a direction `u ∈ D`, then the whole closed segment
`segment ℝ v₁ v₂` lies in `dConvexHull D S`. -/
theorem segment_subset_dConvexHull_of_dir {D S : Set Plane} (hD : IsDirectionSet D)
    {x y u : Plane} (hx : x ∈ dConvexHull D S) (hy : y ∈ dConvexHull D S) (hu : u ∈ D)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hxy : y = x + t₁ • u) :
    segment ℝ x y ⊆ dConvexHull D S := by
  have hord := isPreconnected_iff_ordConnected.mp
    ((isDConvex_iff_preconnected D (dConvexHull D S)).mp (dConvexHull_isDConvex hD S) x u hu)
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  have hp_eq : a • x + b • y = x + (b * t₁) • u := by
    rw [hxy]
    calc a • x + b • (x + t₁ • u) = (a + b) • x + (b * t₁) • u := by module
      _ = x + (b * t₁) • u := by rw [hab, one_smul]
  rw [hp_eq]
  have h0 : (0 : ℝ) ∈ {t : ℝ | x + t • u ∈ dConvexHull D S} := by simpa using hx
  have h1 : t₁ ∈ {t : ℝ | x + t • u ∈ dConvexHull D S} := by simpa [← hxy] using hy
  exact hord.out h0 h1 ⟨mul_nonneg hb ht₁, by nlinarith⟩

/-- If `directionDensity D = π`, then `D = {v₀, -v₀}` for some unit vector `v₀ ∈ D`. -/
theorem exists_eq_pair_of_directionDensity_eq_pi {D : Set Plane} (hD : IsDirectionSet D)
    (hα : directionDensity D = Real.pi) :
    ∃ v₀ ∈ D, D = {v₀, -v₀} := by
  let A : Set ℝ := ({p : Plane × Plane | IsDPair D p.1 p.2}).image (fun p ↦ ccwAngle p.1 p.2)
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [directionDensity_eq] at hα
    change sSup A = Real.pi at hα
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hα
    linarith [Real.pi_pos]
  have hAbdd : BddAbove A := ⟨Real.pi, by
    rintro _ ⟨⟨v₁, v₂⟩, hp, rfl⟩; exact ccwAngle_le_pi_of_isDPair hD hp⟩
  have hlt_sup : 3 * Real.pi / 4 < sSup A := by
    rw [← directionDensity_eq, hα]; linarith [Real.pi_pos]
  obtain ⟨_, ⟨⟨v₁, v₂⟩, hp, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hAne hlt_sup
  have hv₁ : v₁ ∈ D := (isDPair_iff.mp hp).1
  have hv₂ : v₂ ∈ D := (isDPair_iff.mp hp).2.1
  have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₁
  have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₂
  have hle_pi : ccwAngle v₁ v₂ ≤ Real.pi := ccwAngle_le_pi_of_isDPair hD hp
  by_cases heq_pi : ccwAngle v₁ v₂ = Real.pi
  · refine ⟨v₁, hv₁, ?_⟩
    ext w
    constructor
    · intro hw
      have hw_n : ‖w‖ = 1 := norm_eq_one_of_mem_directionSet hD hw
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      have hne_pi : ccwAngle v₁ w ≠ Real.pi := fun hpi ↦ by
        have h1 := planarRot_ccwAngle_eq hv₁_n hw_n
        have h2 := planarRot_ccwAngle_eq hv₁_n (by rw [norm_neg]; exact hv₁_n)
        rw [ccwAngle_neg_self hv₁_n, ← hpi, h1] at h2
        exact hnot.2 h2
      rcases lt_or_gt_of_ne hne_pi with hlt | hgt'
      · exact (isDPair_iff.mp hp).2.2.2 w hw (heq_pi ▸ hlt)
      · have hadd := ccwAngle_add_of_lt hv₁_n (by rw [norm_neg]; exact hv₁_n) hw_n
          (by rw [ccwAngle_neg_self hv₁_n]; exact hgt')
        rw [ccwAngle_neg_self hv₁_n, ← ccwAngle_neg_neg (-v₁) w, neg_neg] at hadd
        have hlt2 : ccwAngle v₁ w < 2 * Real.pi := by
          by_contra hge
          have h2pi : ccwAngle v₁ w = 2 * Real.pi :=
            le_antisymm (ccwAngle_le_two_pi v₁ w) (not_lt.mp hge)
          have hrot := planarRot_ccwAngle_eq hv₁_n hw_n
          rw [h2pi] at hrot
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hv₁_n
          rw [hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
          exact hnot.1 hrot.symm
        exact (isDPair_iff.mp hp).2.2.2 (-w) (neg_mem_of_mem_directionSet hD hw)
          (by rw [heq_pi]; linarith)
    · rintro (rfl | rfl)
      · exact hv₁
      · exact neg_mem_of_mem_directionSet hD hv₁
  · exfalso
    have hlt_pi : ccwAngle v₁ v₂ < Real.pi := lt_of_le_of_ne hle_pi heq_pi
    have hsup_le : sSup A ≤ ccwAngle v₁ v₂ := by
      refine csSup_le hAne ?_
      rintro _ ⟨⟨w₁, w₂⟩, hq, rfl⟩
      have hw₁ : w₁ ∈ D := (isDPair_iff.mp hq).1
      have hw₁_n : ‖w₁‖ = 1 := norm_eq_one_of_mem_directionSet hD hw₁
      by_cases h1 : w₁ = v₁
      · subst h1
        have heq : w₂ = v₂ := isDPair_right_unique hD hq hp
        dsimp only; rw [heq]
      by_cases h2 : w₁ = -v₁
      · subst h2
        have hneg_p : IsDPair D (-v₁) (-v₂) := isDPair_neg hD hp
        have heq : w₂ = -v₂ := isDPair_right_unique hD hq hneg_p
        dsimp only; rw [heq, ccwAngle_neg_neg]
      have hge1 : ccwAngle v₁ v₂ ≤ ccwAngle v₁ w₁ := not_lt.mp ((isDPair_iff.mp hp).2.2.2 w₁ hw₁)
      have hne_pi : ccwAngle v₁ w₁ ≠ Real.pi := fun hpi ↦ by
        have ha := planarRot_ccwAngle_eq hv₁_n hw₁_n
        have hb := planarRot_ccwAngle_eq hv₁_n (by rw [norm_neg]; exact hv₁_n)
        rw [ccwAngle_neg_self hv₁_n, ← hpi, ha] at hb
        exact h2 hb
      rcases lt_or_gt_of_ne hne_pi with hlt_w | hgt_w
      · have hle_neg : ccwAngle w₁ w₂ ≤ ccwAngle w₁ (-v₁) :=
          not_lt.mp ((isDPair_iff.mp hq).2.2.2 (-v₁) (neg_mem_of_mem_directionSet hD hv₁))
        have hadd := ccwAngle_add_of_lt hv₁_n hw₁_n (by rw [norm_neg]; exact hv₁_n)
          (by rw [ccwAngle_neg_self hv₁_n]; exact hlt_w)
        rw [ccwAngle_neg_self hv₁_n] at hadd
        linarith
      · have hneg_p := isDPair_neg hD hp
        have hge2 : ccwAngle (-v₁) (-v₂) ≤ ccwAngle (-v₁) w₁ :=
          not_lt.mp ((isDPair_iff.mp hneg_p).2.2.2 w₁ hw₁)
        rw [ccwAngle_neg_neg] at hge2
        have hadd1 := ccwAngle_add_of_lt hv₁_n (by rw [norm_neg]; exact hv₁_n) hw₁_n
          (by rw [ccwAngle_neg_self hv₁_n]; exact hgt_w)
        rw [ccwAngle_neg_self hv₁_n] at hadd1
        have hle_v1 : ccwAngle w₁ w₂ ≤ ccwAngle w₁ v₁ :=
          not_lt.mp ((isDPair_iff.mp hq).2.2.2 v₁ hv₁)
        have hsym := ccwAngle_add_symm hv₁_n hw₁_n (Ne.symm h1)
        linarith
    rw [← directionDensity_eq, hα] at hsup_le
    linarith

/-- Explicit structure of `dConvexHull {v₀, -v₀} S` for finite `S ⊆ ℝ²`: it is a finite union of
closed segments parallel to `v₀`, with empty interior, polygonal boundary, zero area, and
`polygonalVertices C ⊆ S ∩ frontier C`. -/
theorem dConvexHull_pair_structure {v₀ : Plane} (hv₀ : ‖v₀‖ = 1)
    {S : Set Plane} (hS : S.Finite) :
    let C := dConvexHull ({v₀, -v₀} : Set Plane) S
    IsPolygonalSet C ∧ (polygonalVertices C).Finite ∧ volume (frontier C) = 0 ∧
      polygonalVertices C ⊆ S ∩ frontier C := by
  classical
  let D : Set Plane := {v₀, -v₀}
  have hD : IsDirectionSet D := by
    rw [isDirectionSet_iff]
    refine ⟨?_, ?_⟩
    · rintro v (rfl | rfl)
      · exact hv₀
      · rw [norm_neg]; exact hv₀
    · rintro v (rfl | rfl)
      · exact Or.inr rfl
      · simp [D]
  have hpair_pos : IsDPair D v₀ (-v₀) := by
    refine isDPair_iff.mpr ⟨Or.inl rfl, Or.inr rfl, ?_, fun w hw hlt ↦ ?_⟩
    · intro h
      have h0 : v₀ = 0 := by
        have h2 : (2 : ℝ) • v₀ = 0 := by
          calc (2 : ℝ) • v₀ = v₀ + v₀ := two_smul ℝ v₀
            _ = v₀ + (-v₀) := by nth_rw 2 [h]
            _ = 0 := add_neg_cancel v₀
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, norm_zero] at hv₀; norm_num at hv₀
    · rw [ccwAngle_neg_self hv₀] at hlt
      rcases hw with rfl | rfl
      · rw [ccwAngle_self_of_norm_eq_one hv₀] at hlt; linarith [Real.pi_pos]
      · rw [ccwAngle_neg_self hv₀] at hlt; exact lt_irrefl _ hlt
  let Sf : Finset Plane := hS.toFinset
  let C : Set Plane := dConvexHull D S
  have hC_char : ∀ x : Plane, x ∈ C ↔
      ∃ s₁ ∈ S, ∃ s₂ ∈ S, det2 v₀ s₁ = det2 v₀ x ∧ det2 v₀ s₂ = det2 v₀ x ∧
        inner ℝ v₀ s₁ ≤ inner ℝ v₀ x ∧ inner ℝ v₀ x ≤ inner ℝ v₀ s₂ := by
    intro x
    constructor
    · intro hx
      have hray : ∀ dir : Plane, dir = v₀ ∨ dir = -v₀ →
          ∃ s ∈ S, det2 v₀ s = det2 v₀ x ∧ inner ℝ dir x ≤ inner ℝ dir s := by
        intro dir hdir
        by_contra hno
        push Not at hno
        let gaps : Finset ℝ :=
          (Sf.filter fun s ↦ det2 v₀ s = det2 v₀ x).image (fun s ↦ inner ℝ dir x - inner ℝ dir s)
        let δ : ℝ := if hne : gaps.Nonempty then (gaps.min' hne) / 2 else 1
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          split_ifs with hne
          · obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
            have hs' := Finset.mem_filter.mp hs
            have hlt := hno s (hS.mem_toFinset.mp hs'.1) hs'.2
            linarith
          · exact zero_lt_one
        have hδ_lt : ∀ s ∈ S, det2 v₀ s = det2 v₀ x → δ < inner ℝ dir x - inner ℝ dir s := by
          intro s hs hdet
          have hmem : inner ℝ dir x - inner ℝ dir s ∈ gaps :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hs, hdet⟩)
          have hne : gaps.Nonempty := ⟨_, hmem⟩
          dsimp only [δ]
          simp only [hne, ↓reduceDIte]
          have hle := Finset.min'_le gaps _ hmem
          obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne)
          have hs'' := Finset.mem_filter.mp hs'
          have hlt := hno s' (hS.mem_toFinset.mp hs''.1) hs''.2
          linarith
        have hdir_n : ‖dir‖ = 1 := by
          rcases hdir with hdir_eq | hdir_eq
          · rw [hdir_eq]; exact hv₀
          · rw [hdir_eq, norm_neg]; exact hv₀
        have hQ_mem : pspan dir dir ∈ directionQuadrants D := by
          rcases hdir with hdir_eq | hdir_eq
          · rw [hdir_eq]
            exact mem_directionQuadrants_iff.mpr
              (Or.inr ⟨v₀, -v₀, hpair_pos, Or.inl (by rw [rightQuadrant_eq, neg_neg])⟩)
          · rw [hdir_eq]
            exact mem_directionQuadrants_iff.mpr
              (Or.inr ⟨v₀, -v₀, hpair_pos, Or.inr (by rw [leftQuadrant_eq])⟩)
        let p : Plane := x - δ • dir
        have hxI : x ∈ (fun y ↦ y + p) '' pspan dir dir := by
          refine ⟨δ • dir, ?_, by dsimp only [p]; abel⟩
          rw [mem_pspan_iff]
          exact ⟨δ / 2, by positivity, δ / 2, by positivity, by module⟩
        obtain ⟨s, ⟨w, hw, hws⟩, hsS⟩ := mem_dConvexHull_iff.mp hx _
          (mem_directionTranslates_iff'.mpr ⟨pspan dir dir, hQ_mem, p, rfl⟩) hxI
        rw [mem_pspan_iff] at hw
        obtain ⟨a, ha, b, hb, rfl⟩ := hw
        have hs_eq : s = x + (a + b - δ) • dir := by
          have hws' : a • dir + b • dir + p = s := hws
          rw [← hws']; dsimp only [p]; module
        have hdet_s : det2 v₀ s = det2 v₀ x := by
          rw [hs_eq, det2_add_right, det2_smul_right']
          rcases hdir with rfl | rfl
          · rw [det2_self, mul_zero, add_zero]
          · rw [det2_neg_right, det2_self, neg_zero, mul_zero, add_zero]
        have hinn_s : inner ℝ dir s = inner ℝ dir x + (a + b - δ) := by
          rw [hs_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hdir_n,
            one_pow, mul_one]
        linarith [hδ_lt s hsS hdet_s]
      obtain ⟨s₂, hs₂, hdet₂, hin₂⟩ := hray v₀ (Or.inl rfl)
      obtain ⟨s₁, hs₁, hdet₁, hin₁⟩ := hray (-v₀) (Or.inr rfl)
      rw [inner_neg_left, inner_neg_left] at hin₁
      exact ⟨s₁, hs₁, s₂, hs₂, hdet₁, hdet₂, by linarith, hin₂⟩
    · rintro ⟨s₁, hs₁, s₂, hs₂, hdet₁, hdet₂, hin₁, hin₂⟩
      have hseg : x ∈ segment ℝ s₁ s₂ := by
        have hs12_eq : ∀ y : Plane, det2 v₀ y = det2 v₀ x →
            y - x = (inner ℝ v₀ (y - x)) • v₀ := fun y hy ↦
          eq_inner_smul_of_det2_eq_zero hv₀ (by rw [det2_sub_right, hy, sub_self])
        have h1 := hs12_eq s₁ hdet₁
        have h2 := hs12_eq s₂ hdet₂
        by_cases hdegen : inner ℝ v₀ s₁ = inner ℝ v₀ s₂
        · have hx1 : s₁ = x := by
            have : inner ℝ v₀ (s₁ - x) = 0 := by rw [inner_sub_right]; linarith
            rw [this, zero_smul] at h1; exact sub_eq_zero.mp h1
          rw [← hx1]; exact left_mem_segment ℝ s₁ s₂
        · have hpos : 0 < inner ℝ v₀ s₂ - inner ℝ v₀ s₁ :=
            lt_of_le_of_ne (by linarith) (fun h ↦ hdegen (by linarith))
          let t : ℝ := (inner ℝ v₀ x - inner ℝ v₀ s₁) / (inner ℝ v₀ s₂ - inner ℝ v₀ s₁)
          refine ⟨1 - t, t, ?_, div_nonneg (by linarith) hpos.le, by ring, ?_⟩
          · have : t ≤ 1 := (div_le_one hpos).mpr (by linarith); linarith
          · have hs₁_e : s₁ = x + (inner ℝ v₀ s₁ - inner ℝ v₀ x) • v₀ := by
              rw [inner_sub_right] at h1; rw [← h1]; abel
            have hs₂_e : s₂ = x + (inner ℝ v₀ s₂ - inner ℝ v₀ x) • v₀ := by
              rw [inner_sub_right] at h2; rw [← h2]; abel
            rw [hs₁_e, hs₂_e]
            have hcoeff : (1 - t) * (inner ℝ v₀ s₁ - inner ℝ v₀ x) +
                t * (inner ℝ v₀ s₂ - inner ℝ v₀ x) = 0 := by
              dsimp only [t]; field_simp [hpos.ne']; ring
            calc (1 - t) • (x + (inner ℝ v₀ s₁ - inner ℝ v₀ x) • v₀) +
                  t • (x + (inner ℝ v₀ s₂ - inner ℝ v₀ x) • v₀)
                = ((1 - t) + t) • x + ((1 - t) * (inner ℝ v₀ s₁ - inner ℝ v₀ x) +
                    t * (inner ℝ v₀ s₂ - inner ℝ v₀ x)) • v₀ := by module
              _ = x := by rw [hcoeff, zero_smul, add_zero, show (1 - t) + t = 1 by ring, one_smul]
      have hs1_eq : s₂ = s₁ + (inner ℝ v₀ (s₂ - s₁)) • v₀ := by
        have h0 : det2 v₀ (s₂ - s₁) = 0 := by rw [det2_sub_right, hdet₁, hdet₂, sub_self]
        have := eq_inner_smul_of_det2_eq_zero hv₀ h0
        rw [← this]; abel
      exact segment_subset_dConvexHull_of_dir hD (subset_dConvexHull D S hs₁)
        (subset_dConvexHull D S hs₂) (Or.inl rfl)
        (by rw [inner_sub_right]; linarith) hs1_eq hseg
  -- Partition `Sf` by values `c ∈ Sf.image (det2 v₀)`
  let vals : Finset ℝ := Sf.image (det2 v₀)
  let slice : ℝ → Finset Plane := fun c ↦ Sf.filter fun s ↦ det2 v₀ s = c
  have hslice_ne : ∀ c ∈ vals, (slice c).Nonempty := fun c hc ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
  let smin : ∀ c, c ∈ vals → Plane := fun c hc ↦
    Classical.choose ((slice c).exists_min_image (fun s ↦ inner ℝ v₀ s) (hslice_ne c hc))
  let smax : ∀ c, c ∈ vals → Plane := fun c hc ↦
    Classical.choose ((slice c).exists_max_image (fun s ↦ inner ℝ v₀ s) (hslice_ne c hc))
  have hsmin_spec : ∀ c (hc : c ∈ vals), smin c hc ∈ slice c ∧
      ∀ s ∈ slice c, inner ℝ v₀ (smin c hc) ≤ inner ℝ v₀ s := fun c hc ↦
    Classical.choose_spec ((slice c).exists_min_image (fun s ↦ inner ℝ v₀ s) (hslice_ne c hc))
  have hsmax_spec : ∀ c (hc : c ∈ vals), smax c hc ∈ slice c ∧
      ∀ s ∈ slice c, inner ℝ v₀ s ≤ inner ℝ v₀ (smax c hc) := fun c hc ↦
    Classical.choose_spec ((slice c).exists_max_image (fun s ↦ inner ℝ v₀ s) (hslice_ne c hc))
  let segs : Finset (Plane × Plane) := vals.attach.image fun c ↦ (smin c.1 c.2, smax c.1 c.2)
  have hC_eq : C = ⋃ e ∈ segs, segment ℝ e.1 e.2 := by
    ext x
    rw [hC_char]
    simp only [mem_iUnion, segs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨s₁, hs₁, s₂, hs₂, hdet₁, hdet₂, hin₁, hin₂⟩
      have hc : det2 v₀ x ∈ vals := Finset.mem_image.mpr ⟨s₁, hS.mem_toFinset.mpr hs₁, hdet₁⟩
      refine ⟨(smin _ hc, smax _ hc), ⟨det2 v₀ x, hc, rfl⟩, ?_⟩
      have hmin_sl := Finset.mem_filter.mp (hsmin_spec _ hc).1
      have hmax_sl := Finset.mem_filter.mp (hsmax_spec _ hc).1
      have hmin_le : inner ℝ v₀ (smin _ hc) ≤ inner ℝ v₀ x :=
        ((hsmin_spec _ hc).2 s₁ (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hs₁, hdet₁⟩)).trans hin₁
      have hmax_ge : inner ℝ v₀ x ≤ inner ℝ v₀ (smax _ hc) :=
        hin₂.trans ((hsmax_spec _ hc).2 s₂ (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hs₂, hdet₂⟩))
      have h1 := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hmin_sl.2, sub_self] : det2 v₀ (smin _ hc - x) = 0)
      have h2 := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hmax_sl.2, sub_self] : det2 v₀ (smax _ hc - x) = 0)
      by_cases hdegen : inner ℝ v₀ (smin _ hc) = inner ℝ v₀ (smax _ hc)
      · have hx1 : smin _ hc = x := by
          have : inner ℝ v₀ (smin _ hc - x) = 0 := by rw [inner_sub_right]; linarith
          rw [this, zero_smul] at h1; exact sub_eq_zero.mp h1
        exact ⟨1, 0, zero_le_one, le_rfl, by ring,
          by dsimp only; rw [one_smul, zero_smul, add_zero, hx1]⟩
      · have hpos : 0 < inner ℝ v₀ (smax _ hc) - inner ℝ v₀ (smin _ hc) :=
          lt_of_le_of_ne (by linarith) (fun h ↦ hdegen (by linarith))
        let t : ℝ :=
          (inner ℝ v₀ x - inner ℝ v₀ (smin _ hc)) /
            (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ (smin _ hc))
        refine ⟨1 - t, t, ?_, div_nonneg (by linarith) hpos.le, by ring, ?_⟩
        · have : t ≤ 1 := (div_le_one hpos).mpr (by linarith); linarith
        · have ha_e : smin _ hc = x + (inner ℝ v₀ (smin _ hc) - inner ℝ v₀ x) • v₀ := by
            rw [inner_sub_right] at h1; rw [← h1]; abel
          have hb_e : smax _ hc = x + (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ x) • v₀ := by
            rw [inner_sub_right] at h2; rw [← h2]; abel
          rw [ha_e, hb_e]
          have hcoeff : (1 - t) * (inner ℝ v₀ (smin _ hc) - inner ℝ v₀ x) +
              t * (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ x) = 0 := by
            dsimp only [t]; field_simp [hpos.ne']; ring
          calc (1 - t) • (x + (inner ℝ v₀ (smin _ hc) - inner ℝ v₀ x) • v₀) +
                t • (x + (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ x) • v₀)
              = ((1 - t) + t) • x + ((1 - t) * (inner ℝ v₀ (smin _ hc) - inner ℝ v₀ x) +
                  t * (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ x)) • v₀ := by module
            _ = x := by rw [hcoeff, zero_smul, add_zero, show (1 - t) + t = 1 by ring, one_smul]
    · rintro ⟨_, ⟨c, hc, rfl⟩, a, b, ha, hb, hab, rfl⟩
      have hmin_sl := Finset.mem_filter.mp (hsmin_spec c hc).1
      have hmax_sl := Finset.mem_filter.mp (hsmax_spec c hc).1
      have hdet_x : det2 v₀ (a • smin c hc + b • smax c hc) = c := by
        rw [det2_add_right, det2_smul_right', det2_smul_right', hmin_sl.2, hmax_sl.2]
        linear_combination c * hab
      have hle_minmax : inner ℝ v₀ (smin c hc) ≤ inner ℝ v₀ (smax c hc) :=
        (hsmin_spec c hc).2 _ (hsmax_spec c hc).1
      refine ⟨smin c hc, hS.mem_toFinset.mp hmin_sl.1, smax c hc, hS.mem_toFinset.mp hmax_sl.1,
        by rw [hmin_sl.2, hdet_x], by rw [hmax_sl.2, hdet_x], ?_, ?_⟩
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h1 : a * inner ℝ v₀ (smin c hc) + b * inner ℝ v₀ (smin c hc) =
            inner ℝ v₀ (smin c hc) := by rw [← add_mul, hab, one_mul]
        have h2 := mul_le_mul_of_nonneg_left hle_minmax hb
        linarith
      · rw [inner_add_right, inner_smul_right, inner_smul_right]
        have h1 : a * inner ℝ v₀ (smax c hc) + b * inner ℝ v₀ (smax c hc) =
            inner ℝ v₀ (smax c hc) := by rw [← add_mul, hab, one_mul]
        have h2 := mul_le_mul_of_nonneg_left hle_minmax ha
        linarith
  have hC_closed : IsClosed C := by
    rw [hC_eq]
    refine segs.finite_toSet.isClosed_biUnion fun e _ ↦ ?_
    have hseg_img : segment ℝ e.1 e.2 =
        (fun t : ℝ ↦ (1 - t) • e.1 + t • e.2) '' Icc (0 : ℝ) 1 := by
      ext p; constructor
      · rintro ⟨a, b, ha, hb, hab, rfl⟩
        exact ⟨b, ⟨hb, by linarith⟩, by dsimp only; rw [show 1 - b = a by linarith]⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    rw [hseg_img]
    exact (isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))).isClosed
  have hC_sub_lines : C ⊆ ⋃ c ∈ vals, lineOf (v₀, c) := by
    intro x hx
    obtain ⟨s₁, hs₁, _, _, hdet₁, _, _, _⟩ := (hC_char x).mp hx
    exact mem_iUnion.mpr ⟨det2 v₀ x, mem_iUnion.mpr
      ⟨Finset.mem_image.mpr ⟨s₁, hS.mem_toFinset.mpr hs₁, hdet₁⟩, mem_lineOf_iff.mpr rfl⟩⟩
  have hvolC : volume C = 0 :=
    measure_mono_null hC_sub_lines
      ((measure_biUnion_null_iff vals.countable_toSet).mpr fun _ _ ↦ volume_lineOf_eq_zero hv₀)
  have hint_emp : interior C = ∅ := by
    ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hpos : (0 : ENNReal) < volume (Metric.ball x δ) := Metric.measure_ball_pos volume x hδ_pos
    exact hpos.ne' (le_antisymm ((measure_mono hball).trans hvolC.le) (by positivity))
  have hfr_eq : frontier C = C := by rw [frontier, hC_closed.closure_eq, hint_emp, sdiff_empty]
  have hV_sub : polygonalVertices C ⊆ S ∩ frontier C := by
    intro v hv
    have hvC : v ∈ C := hfr_eq ▸ (mem_polygonalVertices_iff.mp hv).1
    have hnot_flat : ¬ IsFlatBoundaryPoint C v := (mem_polygonalVertices_iff.mp hv).2
    refine ⟨?_, hfr_eq.symm ▸ hvC⟩
    by_contra hv_notS
    obtain ⟨s₁, hs₁, s₂, hs₂, hdet₁, hdet₂, hin₁, hin₂⟩ := (hC_char v).mp hvC
    have hc : det2 v₀ v ∈ vals := Finset.mem_image.mpr ⟨s₁, hS.mem_toFinset.mpr hs₁, hdet₁⟩
    have hmin_sl := Finset.mem_filter.mp (hsmin_spec _ hc).1
    have hmax_sl := Finset.mem_filter.mp (hsmax_spec _ hc).1
    have hmin_lt : inner ℝ v₀ (smin _ hc) < inner ℝ v₀ v := by
      have hle := ((hsmin_spec _ hc).2 s₁
        (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hs₁, hdet₁⟩)).trans hin₁
      refine lt_of_le_of_ne hle fun heq ↦ hv_notS ?_
      have h0 := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hmin_sl.2, sub_self] : det2 v₀ (smin _ hc - v) = 0)
      rw [inner_sub_right, heq, sub_self, zero_smul] at h0
      rw [← sub_eq_zero.mp h0]; exact hS.mem_toFinset.mp hmin_sl.1
    have hmax_gt : inner ℝ v₀ v < inner ℝ v₀ (smax _ hc) := by
      have hle := hin₂.trans ((hsmax_spec _ hc).2 s₂
        (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hs₂, hdet₂⟩))
      refine lt_of_le_of_ne hle fun heq ↦ hv_notS ?_
      have h0 := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hmax_sl.2, sub_self] : det2 v₀ (smax _ hc - v) = 0)
      rw [inner_sub_right, heq, sub_self, zero_smul] at h0
      rw [← sub_eq_zero.mp h0]; exact hS.mem_toFinset.mp hmax_sl.1
    let otherVals : Finset ℝ := vals.filter fun c' ↦ c' ≠ det2 v₀ v
    let dists : Finset ℝ := otherVals.image fun c' ↦ |c' - det2 v₀ v|
    let d_off : ℝ := if hne : dists.Nonempty then (dists.min' hne) / 2 else 1
    have hd_off_pos : 0 < d_off := by
      dsimp only [d_off]
      split_ifs with hne
      · obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hne)
        rw [← heq]; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2))
      · exact zero_lt_one
    let ε : ℝ := min d_off (min (inner ℝ v₀ v - inner ℝ v₀ (smin _ hc))
      (inner ℝ v₀ (smax _ hc) - inner ℝ v₀ v))
    have hε_pos : 0 < ε := lt_min hd_off_pos (lt_min (by linarith) (by linarith))
    apply hnot_flat
    refine isFlatBoundaryPoint_iff.mpr ⟨hfr_eq.symm ▸ hvC, ε, hε_pos, v₀, hv₀, ?_⟩
    rw [hfr_eq]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hpC, hp_ball⟩
      obtain ⟨s₁', hs₁', _, _, hdet₁', _, _, _⟩ := (hC_char p).mp hpC
      have hp_val : det2 v₀ p ∈ vals := Finset.mem_image.mpr ⟨s₁', hS.mem_toFinset.mpr hs₁', hdet₁'⟩
      have hdet_eq : det2 v₀ p = det2 v₀ v := by
        by_contra hne
        have hmem : |det2 v₀ p - det2 v₀ v| ∈ dists :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp_val, hne⟩)
        have hd_ne : dists.Nonempty := ⟨_, hmem⟩
        have hε_le : ε < |det2 v₀ p - det2 v₀ v| := by
          have h1 : ε ≤ d_off := min_le_left _ _
          have h2 : d_off = (dists.min' hd_ne) / 2 := by dsimp only [d_off]; simp [hd_ne]
          have h3 := Finset.min'_le dists _ hmem
          have h4 : 0 < dists.min' hd_ne := by
            obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
            rw [← heq]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hc').2)
          linarith
        have h5 : |det2 v₀ p - det2 v₀ v| ≤ ‖p - v‖ := by
          rw [← det2_sub_right]; simpa [hv₀] using abs_det2_le v₀ (p - v)
        rw [Metric.mem_ball, dist_eq_norm] at hp_ball
        linarith
      have hlin := eq_inner_smul_of_det2_eq_zero hv₀
        (by rw [det2_sub_right, hdet_eq, sub_self] : det2 v₀ (p - v) = 0)
      refine ⟨inner ℝ v₀ (p - v), ?_, by rw [← hlin]; abel⟩
      rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hv₀, mul_one] at hp_ball
      exact abs_lt.mp hp_ball
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨(hC_char _).mpr ⟨smin _ hc, hS.mem_toFinset.mp hmin_sl.1, smax _ hc,
          hS.mem_toFinset.mp hmax_sl.1, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero, hmin_sl.2]
      · rw [det2_add_right, det2_smul_right', det2_self, mul_zero, add_zero, hmax_sl.2]
      · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one]
        have : ε ≤ inner ℝ v₀ v - inner ℝ v₀ (smin _ hc) :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      · rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one]
        have : ε ≤ inner ℝ v₀ (smax _ hc) - inner ℝ v₀ v :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv₀,
          mul_one]
        exact abs_lt.mpr ⟨ht1, ht2⟩
  exact ⟨isPolygonalSet_iff.mpr ⟨segs, by rw [hfr_eq, hC_eq]⟩,
    (hS.subset inter_subset_left).subset hV_sub, by rw [hfr_eq]; exact hvolC, hV_sub⟩

/-! ### Local radial cone lemmas for `directionDensity D < π` -/

/-- If `v ∈ dConvexHull D S \ S` (for closed nonempty `D` with `α(D) < π` and finite nonempty `S`),
then `v` is not isolated in `dConvexHull D S`: some unit ray from `v` enters `dConvexHull D S`. -/
theorem no_isolated_outside_S {D S : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hne : D.Nonempty) (hα : directionDensity D < Real.pi)
    (hS : S.Finite) (hSne : S.Nonempty) {v : Plane} (hvC : v ∈ dConvexHull D S) (hvS : v ∉ S)
    {r : ℝ} (hr_pos : 0 < r)
    (hcone : ∀ y ∈ Metric.ball v r, ∀ t : ℝ, 0 < t → v + t • (y - v) ∈ Metric.ball v r →
      (y ∈ dConvexHull D S ↔ v + t • (y - v) ∈ dConvexHull D S)) :
    ∃ u : Plane, ‖u‖ = 1 ∧ v + (r / 2) • u ∈ dConvexHull D S := by
  classical
  let C : Set Plane := dConvexHull D S
  by_cases halign : ∃ s ∈ S, ∃ u ∈ D, det2 u (s - v) = 0
  · obtain ⟨s, hsS, u, huD, hdet⟩ := halign
    have hsv : s - v ≠ 0 := sub_ne_zero.mpr fun h ↦ hvS (h ▸ hsS)
    have hu_n : ‖u‖ = 1 := norm_eq_one_of_mem_directionSet hD huD
    have hlin := eq_inner_smul_of_det2_eq_zero hu_n hdet
    have hinn_ne : inner ℝ u (s - v) ≠ 0 := fun h ↦ hsv (by rw [hlin, h, zero_smul])
    let dir : Plane := if 0 < inner ℝ u (s - v) then u else -u
    have hdir_D : dir ∈ D := by
      dsimp only [dir]
      split_ifs
      · exact huD
      · exact neg_mem_of_mem_directionSet hD huD
    have hdir_n : ‖dir‖ = 1 := norm_eq_one_of_mem_directionSet hD hdir_D
    let t₁ : ℝ := |inner ℝ u (s - v)|
    have ht₁_pos : 0 < t₁ := abs_pos.mpr hinn_ne
    have hs_eq : s = v + t₁ • dir := by
      dsimp only [dir, t₁]
      split_ifs with hp
      · rw [abs_of_pos hp, ← hlin]; abel
      · have hneg : inner ℝ u (s - v) < 0 := lt_of_le_of_ne (not_lt.mp hp) hinn_ne
        rw [abs_of_neg hneg, smul_neg, neg_smul, neg_neg, ← hlin]; abel
    have hseg : segment ℝ v s ⊆ C :=
      segment_subset_dConvexHull_of_dir hD hvC (subset_dConvexHull D S hsS) hdir_D ht₁_pos.le hs_eq
    let t₀ : ℝ := min (r / 2) t₁
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) ht₁_pos
    have ht₀_ball : v + t₀ • dir ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht₀_pos.le, hdir_n, mul_one]
      exact (min_le_left _ _).trans_lt (by linarith)
    have ht₀_C : v + t₀ • dir ∈ C := hseg (by
      refine ⟨1 - t₀ / t₁, t₀ / t₁, ?_, div_nonneg ht₀_pos.le ht₁_pos.le, by ring, ?_⟩
      · have : t₀ / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr (min_le_right _ _); linarith
      · rw [hs_eq]
        calc (1 - t₀ / t₁) • v + (t₀ / t₁) • (v + t₁ • dir)
            = ((1 - t₀ / t₁) + t₀ / t₁) • v + ((t₀ / t₁) * t₁) • dir := by module
          _ = v + t₀ • dir := by rw [div_mul_cancel₀ _ ht₁_pos.ne',
              show (1 - t₀ / t₁) + t₀ / t₁ = 1 by ring, one_smul])
    refine ⟨dir, hdir_n, ?_⟩
    have hscale := hcone (v + t₀ • dir) ht₀_ball ((r / 2) / t₀) (by positivity)
    have hrew : v + ((r / 2) / t₀) • (v + t₀ • dir - v) = v + (r / 2) • dir := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
    rw [hrew] at hscale
    exact (hscale (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hdir_n, mul_one]; linarith)).mp ht₀_C
  · push Not at halign
    have hst := (mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne).mp hvC
    have hact_fin := activeDPairs_finite hD hS
    let Af : Finset (Plane × Plane) := hact_fin.toFinset
    let Sf : Finset Plane := hS.toFinset
    let activeDirs : Finset Plane := Af.image Prod.fst ∪ Af.image Prod.snd
    let gaps : Finset ℝ := (activeDirs ×ˢ Sf).image fun q ↦ |det2 q.1 (q.2 - v)|
    let δ : ℝ := min (r / 2) (if hne' : gaps.Nonempty then (gaps.min' hne') / 2 else 1)
    have hδ_pos : 0 < δ := by
      refine lt_min (by positivity) ?_
      split_ifs with hne'
      · obtain ⟨⟨a, s⟩, hmem, heq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne')
        rw [← heq]
        have haD : a ∈ D := by
          rcases Finset.mem_union.mp (Finset.mem_product.mp hmem).1 with h1 | h2
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
            exact (isDPair_iff.mp (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hp)).1).1
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
            exact (isDPair_iff.mp (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hp)).1).2.1
        have hsS : s ∈ S := hS.mem_toFinset.mp (Finset.mem_product.mp hmem).2
        exact half_pos (abs_pos.mpr (halign s hsS a haD))
      · exact zero_lt_one
    have hδ_lt : ∀ p ∈ activeDPairs D S, ∀ s ∈ S,
        δ < |det2 p.1 (s - v)| ∧ δ < |det2 p.2 (s - v)| := by
      intro p hp s hs
      have hlt_one : ∀ a ∈ activeDirs, a ∈ D → δ < |det2 a (s - v)| := fun a ha haD ↦ by
        have hmem : |det2 a (s - v)| ∈ gaps :=
          Finset.mem_image.mpr ⟨(a, s), Finset.mem_product.mpr ⟨ha, hS.mem_toFinset.mpr hs⟩, rfl⟩
        have hne' : gaps.Nonempty := ⟨_, hmem⟩
        have hle1 : δ ≤ (gaps.min' hne') / 2 := by
          calc δ ≤ if hne'' : gaps.Nonempty then (gaps.min' hne'') / 2 else 1 := min_le_right _ _
            _ = (gaps.min' hne') / 2 := by simp [hne']
        have hle2 := Finset.min'_le gaps _ hmem
        have hpos : 0 < gaps.min' hne' := by
          obtain ⟨⟨a', s'⟩, hmem', heq'⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hne')
          rw [← heq']
          have ha'D : a' ∈ D := by
            rcases Finset.mem_union.mp (Finset.mem_product.mp hmem').1 with h1 | h2
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
              exact (isDPair_iff.mp (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hq)).1).1
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
              exact (isDPair_iff.mp (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hq)).1).2.1
          exact abs_pos.mpr (halign s' (hS.mem_toFinset.mp (Finset.mem_product.mp hmem').2) a' ha'D)
        linarith
      have hp' := (mem_activeDPairs_iff.mp hp).1
      exact ⟨hlt_one p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (hact_fin.mem_toFinset.mpr hp))) (isDPair_iff.mp hp').1,
        hlt_one p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (hact_fin.mem_toFinset.mpr hp))) (isDPair_iff.mp hp').2.1⟩
    have ⟨s₀, hs₀⟩ := hSne
    have hsv : s₀ - v ≠ 0 := sub_ne_zero.mpr fun h ↦ hvS (h ▸ hs₀)
    let d0 : ℝ := ‖s₀ - v‖
    have hd0_pos : 0 < d0 := norm_pos_iff.mpr hsv
    let u : Plane := d0⁻¹ • (s₀ - v)
    have hu_n : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0_pos.le, inv_mul_cancel₀ hd0_pos.ne']
    let t₀ : ℝ := min (δ / 2) d0
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) hd0_pos
    have hy_CH : v + t₀ • u ∈ convexHull ℝ S := by
      have hs_eq : s₀ = v + d0 • u := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hd0_pos.ne', one_smul]; abel
      have hlam_le : t₀ / d0 ≤ 1 := (div_le_one hd0_pos).mpr (min_le_right _ _)
      have hcomb : v + t₀ • u = (1 - t₀ / d0) • v + (t₀ / d0) • s₀ := by
        rw [hs_eq]
        calc v + t₀ • u
            = ((1 - t₀ / d0) + t₀ / d0) • v + ((t₀ / d0) * d0) • u := by
              rw [div_mul_cancel₀ _ hd0_pos.ne',
                show (1 - t₀ / d0) + t₀ / d0 = 1 by ring, one_smul]
          _ = (1 - t₀ / d0) • v + (t₀ / d0) • (v + d0 • u) := by module
      rw [hcomb]
      exact convex_convexHull ℝ S hst.1 (subset_convexHull ℝ S hs₀) (by linarith)
        (div_nonneg ht₀_pos.le hd0_pos.le) (by ring)
    have hy_C : v + t₀ • u ∈ C := by
      rw [mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne]
      refine ⟨hy_CH, fun p hp ↦ ?_⟩
      obtain ⟨⟨s₁, hs₁, h11, h12⟩, ⟨s₂, hs₂, h21, h22⟩⟩ := hst.2 p hp
      have hp' := (mem_activeDPairs_iff.mp hp).1
      have h1n : ‖p.1‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp').1
      have h2n : ‖p.2‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp').2.1
      have hd1 : |det2 p.1 (t₀ • u)| ≤ δ / 2 := by
        have h := abs_det2_le p.1 (t₀ • u)
        rw [h1n, one_mul, norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_n, mul_one] at h
        exact h.trans (min_le_left _ _)
      have hd2 : |det2 p.2 (t₀ • u)| ≤ δ / 2 := by
        have h := abs_det2_le p.2 (t₀ • u)
        rw [h2n, one_mul, norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_n, mul_one] at h
        exact h.trans (min_le_left _ _)
      have hg1 := hδ_lt p hp s₁ hs₁
      have hg2 := hδ_lt p hp s₂ hs₂
      rw [det2_sub_right, det2_sub_right] at hg1 hg2
      refine ⟨⟨s₁, hs₁, ?_, ?_⟩, ⟨s₂, hs₂, ?_, ?_⟩⟩
      · rw [det2_add_right]
        have : det2 p.1 v - det2 p.1 s₁ > δ := by
          have hne0 : det2 p.1 s₁ - det2 p.1 v ≠ 0 := by
            rw [← det2_sub_right]; exact halign s₁ hs₁ p.1 (isDPair_iff.mp hp').1
          rw [abs_of_neg (lt_of_le_of_ne (by linarith) hne0)] at hg1
          linarith
        linarith [(abs_le.mp hd1).1]
      · rw [det2_add_right]
        have : det2 p.2 v - det2 p.2 s₁ > δ := by
          have hne0 : det2 p.2 s₁ - det2 p.2 v ≠ 0 := by
            rw [← det2_sub_right]; exact halign s₁ hs₁ p.2 (isDPair_iff.mp hp').2.1
          rw [abs_of_neg (lt_of_le_of_ne (by linarith) hne0)] at hg1
          linarith
        linarith [(abs_le.mp hd2).1]
      · rw [det2_add_right]
        have : det2 p.1 s₂ - det2 p.1 v > δ := by
          have hne0 : det2 p.1 s₂ - det2 p.1 v ≠ 0 := by
            rw [← det2_sub_right]; exact halign s₂ hs₂ p.1 (isDPair_iff.mp hp').1
          rw [abs_of_pos (lt_of_le_of_ne (by linarith) hne0.symm)] at hg2
          linarith
        linarith [(abs_le.mp hd1).2]
      · rw [det2_add_right]
        have : det2 p.2 s₂ - det2 p.2 v > δ := by
          have hne0 : det2 p.2 s₂ - det2 p.2 v ≠ 0 := by
            rw [← det2_sub_right]; exact halign s₂ hs₂ p.2 (isDPair_iff.mp hp').2.1
          rw [abs_of_pos (lt_of_le_of_ne (by linarith) hne0.symm)] at hg2
          linarith
        linarith [(abs_le.mp hd2).2]
    have hy_ball : v + t₀ • u ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht₀_pos.le, hu_n, mul_one]
      have : t₀ ≤ δ / 2 := min_le_left _ _
      have : δ ≤ r / 2 := min_le_left _ _
      linarith
    refine ⟨u, hu_n, ?_⟩
    have hscale := hcone (v + t₀ • u) hy_ball ((r / 2) / t₀) (by positivity)
    have hrew : v + ((r / 2) / t₀) • (v + t₀ • u - v) = v + (r / 2) • u := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
    rw [hrew] at hscale
    exact (hscale (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu_n, mul_one]; linarith)).mp hy_C

/-- **Supporting direction theorem**: if `v ∈ dConvexHull D S \ S` (`D` closed nonempty,
`α(D) < π`, `S` finite) admits a supporting unit direction `w` with `∀ s ∈ S, det2 w (s - v) ≤ 0`,
then `w ∈ D`. -/
theorem supporting_dir_mem_of_mem_dConvexHull_sdiff {D S : Set Plane}
    (hD : IsDirectionSet D) (hclosed : IsClosed D) (hne : D.Nonempty)
    (hα : directionDensity D < Real.pi) (hS : S.Finite) {v w : Plane}
    (hvC : v ∈ dConvexHull D S) (hvS : v ∉ S) (hw_n : ‖w‖ = 1)
    (hsupp : ∀ s ∈ S, det2 w (s - v) ≤ 0) : w ∈ D := by
  by_contra hwD
  obtain ⟨v₁, v₂, hp, hlt⟩ := exists_isDPair_containing hD hclosed hne hw_n hwD
  have hv₁_n : ‖v₁‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).1
  have hv₂_n : ‖v₂‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hp).2.1
  have h12_lt : ccwAngle v₁ v₂ < Real.pi := (ccwAngle_le_directionDensity hp).trans_lt hα
  have hdet12 : 0 < det2 v₁ v₂ := by
    rw [det2_eq_sin_ccwAngle hv₁_n hv₂_n]
    exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) h12_lt
  have hdet1w : 0 < det2 v₁ w := by
    rw [det2_eq_sin_ccwAngle hv₁_n hw_n]
    exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (hlt.trans h12_lt)
  have hdetw2 : 0 < det2 w v₂ := by
    have hadd := ccwAngle_add_of_lt hv₁_n hw_n hv₂_n hlt
    rw [det2_eq_sin_ccwAngle hw_n hv₂_n]
    exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _) (by linarith [ccwAngle_pos v₁ w])
  have hdet_neg : 0 < det2 (-v₁) (-v₂) := by
    rw [det2_neg_left, det2_neg_right, neg_neg]; exact hdet12
  have hdom := (forall_rightQuadrant_hit_iff hdet_neg hS).mp (fun q hxq ↦ by
    rw [← leftQuadrant_eq_rightQuadrant_neg] at hxq ⊢
    exact mem_dConvexHull_iff.mp hvC _ (mem_directionTranslates_iff'.mpr
      ⟨leftQuadrant v₁ v₂, mem_directionQuadrants_iff.mpr (Or.inr ⟨v₁, v₂, hp, Or.inr rfl⟩),
        q, rfl⟩) hxq)
  obtain ⟨s, hsS, hs1, hs2⟩ := hdom
  rw [det2_neg_left, det2_neg_left] at hs1 hs2
  have hd1 : 0 ≤ det2 v₁ (s - v) := by rw [det2_sub_right]; linarith
  have hd2 : 0 ≤ det2 v₂ (s - v) := by rw [det2_sub_right]; linarith
  have hpl := det2_plucker v₁ v₂ w
  have hpl_det : det2 (det2 v₂ w • v₁ + det2 w v₁ • v₂ + det2 v₁ v₂ • w) (s - v) = 0 := by
    rw [hpl, det2_eq]; simp
  rw [det2_add_left, det2_add_left, det2_smul_left', det2_smul_left', det2_smul_left',
    det2_comm w v₂, det2_comm v₁ w] at hpl_det
  have hkey : det2 v₁ v₂ * det2 w (s - v) =
      det2 w v₂ * det2 v₁ (s - v) + det2 v₁ w * det2 v₂ (s - v) := by linarith
  have hlhs : det2 v₁ v₂ * det2 w (s - v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdet12.le (hsupp s hsS)
  have ht1 : 0 ≤ det2 w v₂ * det2 v₁ (s - v) := mul_nonneg hdetw2.le hd1
  have ht2 : 0 ≤ det2 v₁ w * det2 v₂ (s - v) := mul_nonneg hdet1w.le hd2
  have hz1 : det2 v₁ (s - v) = 0 := by
    have : det2 w v₂ * det2 v₁ (s - v) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hdetw2.ne'
  have hz2 : det2 v₂ (s - v) = 0 := by
    have : det2 v₁ w * det2 v₂ (s - v) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hdet1w.ne'
  have hcr := det2_plucker v₁ v₂ (s - v)
  rw [hz2, zero_smul, zero_add, det2_comm v₁ (s - v), hz1, neg_zero, zero_smul, zero_add] at hcr
  have hsv : s - v = 0 := (smul_eq_zero.mp hcr).resolve_left hdet12.ne'
  exact hvS (sub_eq_zero.mp hsv ▸ hsS)

/-- If `v ∈ dConvexHull D S \ S` (`D` closed nonempty, `α(D) < π`, `S` finite) has no antipodal
pair `{w, -w}` in its local radial cone `K_v`, then `v ∈ interior (convexHull ℝ S)`. -/
theorem mem_interior_convexHull_of_no_antipodal {D S : Set Plane}
    (hD : IsDirectionSet D) (hclosed : IsClosed D) (hne : D.Nonempty)
    (hα : directionDensity D < Real.pi) (hS : S.Finite) {v : Plane}
    (hvC : v ∈ dConvexHull D S) (hvS : v ∉ S) {r : ℝ} (hr_pos : 0 < r)
    (hcone : ∀ y ∈ Metric.ball v r, ∀ t : ℝ, 0 < t → v + t • (y - v) ∈ Metric.ball v r →
      (y ∈ dConvexHull D S ↔ v + t • (y - v) ∈ dConvexHull D S))
    (hno_anti : ∀ w : Plane, ‖w‖ = 1 →
      ¬ (v + (r / 2) • w ∈ dConvexHull D S ∧ v + (r / 2) • (-w) ∈ dConvexHull D S)) :
    v ∈ interior (convexHull ℝ S) := by
  classical
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨u, hu⟩ := hne
    have hI : (fun y ↦ y + (v - EuclideanGeometry.planarRot (Real.pi / 2) u)) ''
        leftHalfPlane u ∈ directionTranslates D :=
      mem_directionTranslates_iff'.mpr ⟨leftHalfPlane u,
        mem_directionQuadrants_iff.mpr (Or.inl ⟨u, hu, Or.inl rfl⟩), _, rfl⟩
    have hvI : v ∈ (fun y ↦ y + (v - EuclideanGeometry.planarRot (Real.pi / 2) u)) ''
        leftHalfPlane u := by
      refine ⟨EuclideanGeometry.planarRot (Real.pi / 2) u, ?_, add_sub_cancel _ _⟩
      rw [mem_leftHalfPlane_iff]
      obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hu)
      rw [planarRot_unitDir, det2_unitDir_unitDir]
      simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
    obtain ⟨y, _, hyS⟩ := mem_dConvexHull_iff.mp hvC _ hI hvI
    rw [hemp] at hyS; exact hyS
  have hvCH : v ∈ convexHull ℝ S :=
    ((mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne).mp hvC).1
  by_contra hnot_int
  -- Helper: a supporting direction `w` (`∀ s ∈ S, det2 w (s - v) ≤ 0`) yields `{w, -w} ⊆ K_v`
  have hfrom_supp : ∀ w : Plane, ‖w‖ = 1 → (∀ s ∈ S, det2 w (s - v) ≤ 0) → False := by
    intro w hw_n hsupp
    have hwD : w ∈ D := supporting_dir_mem_of_mem_dConvexHull_sdiff hD hclosed hne hα hS
      hvC hvS hw_n hsupp
    -- Write `v` as a convex combination of points in `S` via `convexHull_eq`
    rw [convexHull_eq] at hvCH
    obtain ⟨ι, t, c, z, hc_nonneg, hc_sum, hzS, hv_eq⟩ := hvCH
    let S₀ : Set Plane := {s ∈ S | det2 w (s - v) = 0}
    have hz_in_S₀ : ∀ i ∈ t, 0 < c i → z i ∈ S₀ := by
      intro i hi hci
      refine ⟨hzS i hi, ?_⟩
      by_contra hne0
      have hlt0 : det2 w (z i - v) < 0 := lt_of_le_of_ne (hsupp (z i) (hzS i hi)) hne0
      have hsum_zero : ∑ j ∈ t, c j * det2 w (z j - v) = 0 := by
        have hlin : ∑ j ∈ t, c j • (z j - v) = 0 := by
          rw [Finset.centerMass_eq_of_sum_1 t z hc_sum] at hv_eq
          calc ∑ j ∈ t, c j • (z j - v)
              = (∑ j ∈ t, c j • z j) - (∑ j ∈ t, c j) • v := by
                simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
            _ = v - v := by rw [hv_eq, hc_sum, one_smul]
            _ = 0 := sub_self v
        have hdet_sum : ∀ u : Finset ι,
            det2 w (∑ j ∈ u, c j • (z j - v)) = ∑ j ∈ u, c j * det2 w (z j - v) := by
          intro u; induction u using Finset.induction_on with
          | empty => simp [det2_eq]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, det2_add_right, det2_smul_right', ih, Finset.sum_insert ha]
        rw [← hdet_sum t, hlin, det2_eq]; simp
      have hsum_neg : ∑ j ∈ t, c j * det2 w (z j - v) < 0 := by
        rw [← Finset.sum_const_zero (s := t)]
        exact Finset.sum_lt_sum (fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j hj)
          (hsupp (z j) (hzS j hj))) ⟨i, hi, mul_neg_of_pos_of_neg hci hlt0⟩
      linarith
    have hinner_sum : ∑ j ∈ t, c j * inner ℝ w (z j - v) = 0 := by
      rw [Finset.centerMass_eq_of_sum_1 t z hc_sum] at hv_eq
      have hlin : ∑ j ∈ t, c j • (z j - v) = 0 := by
        calc ∑ j ∈ t, c j • (z j - v)
            = (∑ j ∈ t, c j • z j) - (∑ j ∈ t, c j) • v := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          _ = v - v := by rw [hv_eq, hc_sum, one_smul]
          _ = 0 := sub_self v
      have h0 : inner ℝ w (∑ j ∈ t, c j • (z j - v)) = 0 := by rw [hlin, inner_zero_right]
      simpa [inner_sum, inner_smul_right] using h0
    have hex_pos : ∃ s₁ ∈ S₀, 0 < inner ℝ w (s₁ - v) := by
      by_contra hno
      push Not at hno
      have hpos_i : ∃ i ∈ t, 0 < c i := by
        by_contra hall0; push Not at hall0
        have : ∑ i ∈ t, c i = 0 := Finset.sum_eq_zero fun i hi ↦
          le_antisymm (hall0 i hi) (hc_nonneg i hi)
        linarith
      obtain ⟨i₀, hi₀, hc₀⟩ := hpos_i
      have hmem₀ := hz_in_S₀ i₀ hi₀ hc₀
      have hlt₀ : inner ℝ w (z i₀ - v) < 0 := by
        refine lt_of_le_of_ne (hno (z i₀) hmem₀) fun heq0 ↦ hvS ?_
        have hlin := eq_inner_smul_of_det2_eq_zero hw_n hmem₀.2
        rw [heq0, zero_smul] at hlin
        exact sub_eq_zero.mp hlin ▸ hmem₀.1
      have hsum_neg : ∑ j ∈ t, c j * inner ℝ w (z j - v) < 0 := by
        rw [show (0 : ℝ) = ∑ _j ∈ t, (0 : ℝ) by simp]
        refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨i₀, hi₀, mul_neg_of_pos_of_neg hc₀ hlt₀⟩
        by_cases hcj : c j = 0
        · rw [hcj, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j hj)
            (hno (z j) (hz_in_S₀ j hj (lt_of_le_of_ne (hc_nonneg j hj) (Ne.symm hcj))))
      linarith
    have hex_neg : ∃ s₂ ∈ S₀, inner ℝ w (s₂ - v) < 0 := by
      by_contra hno
      push Not at hno
      have hpos_i : ∃ i ∈ t, 0 < c i := by
        by_contra hall0; push Not at hall0
        have : ∑ i ∈ t, c i = 0 := Finset.sum_eq_zero fun i hi ↦
          le_antisymm (hall0 i hi) (hc_nonneg i hi)
        linarith
      obtain ⟨i₀, hi₀, hc₀⟩ := hpos_i
      have hmem₀ := hz_in_S₀ i₀ hi₀ hc₀
      have hgt₀ : 0 < inner ℝ w (z i₀ - v) := by
        refine lt_of_le_of_ne (hno (z i₀) hmem₀) fun heq0 ↦ hvS ?_
        have hlin := eq_inner_smul_of_det2_eq_zero hw_n hmem₀.2
        rw [← heq0, zero_smul] at hlin
        exact sub_eq_zero.mp hlin ▸ hmem₀.1
      have hsum_pos : 0 < ∑ j ∈ t, c j * inner ℝ w (z j - v) := by
        refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨i₀, hi₀, mul_pos hc₀ hgt₀⟩
        by_cases hcj : c j = 0
        · rw [hcj, zero_mul]
        · exact mul_nonneg (hc_nonneg j hj)
            (hno (z j) (hz_in_S₀ j hj (lt_of_le_of_ne (hc_nonneg j hj) (Ne.symm hcj))))
      linarith
    obtain ⟨s₁, hs₁, hin₁⟩ := hex_pos
    obtain ⟨s₂, hs₂, hin₂⟩ := hex_neg
    have hs₁_eq : s₁ = v + (inner ℝ w (s₁ - v)) • w := by
      have h := eq_inner_smul_of_det2_eq_zero hw_n hs₁.2; rw [← h]; abel
    have hs₂_eq : s₂ = v + (-inner ℝ w (s₂ - v)) • (-w) := by
      have h := eq_inner_smul_of_det2_eq_zero hw_n hs₂.2
      rw [neg_smul, smul_neg, neg_neg, ← h]; abel
    have hseg1 := segment_subset_dConvexHull_of_dir hD hvC (subset_dConvexHull D S hs₁.1) hwD
      hin₁.le hs₁_eq
    have hseg2 := segment_subset_dConvexHull_of_dir hD hvC (subset_dConvexHull D S hs₂.1)
      (neg_mem_of_mem_directionSet hD hwD) (by linarith) hs₂_eq
    have hray_in : ∀ (d s : Plane) (t₁ : ℝ), ‖d‖ = 1 → 0 < t₁ → s = v + t₁ • d →
        segment ℝ v s ⊆ dConvexHull D S → v + (r / 2) • d ∈ dConvexHull D S := by
      intro d s t₁ hd_n ht₁ hs_e hseg
      let t₀ : ℝ := min (r / 2) t₁
      have ht₀_pos : 0 < t₀ := lt_min (by positivity) ht₁
      have ht₀_C : v + t₀ • d ∈ dConvexHull D S := hseg (by
        refine ⟨1 - t₀ / t₁, t₀ / t₁, ?_, div_nonneg ht₀_pos.le ht₁.le, by ring, ?_⟩
        · have : t₀ / t₁ ≤ 1 := (div_le_one ht₁).mpr (min_le_right _ _); linarith
        · rw [hs_e]
          calc (1 - t₀ / t₁) • v + (t₀ / t₁) • (v + t₁ • d)
              = ((1 - t₀ / t₁) + t₀ / t₁) • v + ((t₀ / t₁) * t₁) • d := by module
            _ = v + t₀ • d := by rw [div_mul_cancel₀ _ ht₁.ne',
                show (1 - t₀ / t₁) + t₀ / t₁ = 1 by ring, one_smul])
      have ht₀_ball : v + t₀ • d ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht₀_pos.le, hd_n, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith)
      have hsc := hcone (v + t₀ • d) ht₀_ball ((r / 2) / t₀) (by positivity)
      have hrew : v + ((r / 2) / t₀) • (v + t₀ • d - v) = v + (r / 2) • d := by
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht₀_pos.ne']
      rw [hrew] at hsc
      exact (hsc (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), hd_n, mul_one]; linarith)).mp ht₀_C
    exact hno_anti w hw_n ⟨hray_in w s₁ _ hw_n hin₁ hs₁_eq hseg1,
      hray_in (-w) s₂ _ (by rw [norm_neg]; exact hw_n) (by linarith) hs₂_eq hseg2⟩
  -- Now construct a supporting unit direction `w` depending on whether `interior (convexHull ℝ S)`
  -- is empty or nonempty
  by_cases hint_ne : (interior (convexHull ℝ S)).Nonempty
  · obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ S).interior
      isOpen_interior hnot_int
    have hf_le : ∀ s ∈ S, f s ≤ f v := by
      intro s hs
      obtain ⟨x₀, hx₀_int⟩ := hint_ne
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
      have hseq_int : ∀ k : ℕ,
          (1 - 1 / ((k : ℝ) + 2)) • s + (1 / ((k : ℝ) + 2)) • x₀ ∈ interior (convexHull ℝ S) := by
        intro k
        let t : ℝ := 1 / ((k : ℝ) + 2)
        have ht_pos : 0 < t := by positivity
        have ht_lt1 : t < 1 := by
          dsimp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        refine mem_interior.mpr ⟨Metric.ball ((1 - t) • s + t • x₀) (t * δ₀), ?_,
          Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        let y : Plane := x₀ + t⁻¹ • (z - ((1 - t) • s + t • x₀))
        have hy_ball : y ∈ Metric.ball x₀ δ₀ := by
          rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = t⁻¹ • (z - ((1 - t) • s + t • x₀)) by
            dsimp only [y]; abel, norm_smul, norm_inv, Real.norm_of_nonneg ht_pos.le,
            inv_mul_lt_iff₀ ht_pos]
          exact hz
        have hz_eq : (1 - t) • s + t • y = z := by
          dsimp only [y]
          calc (1 - t) • s + t • (x₀ + t⁻¹ • (z - ((1 - t) • s + t • x₀)))
              = (1 - t) • s + t • x₀ + (t * t⁻¹) • (z - ((1 - t) • s + t • x₀)) := by module
            _ = z := by rw [mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
        rw [← hz_eq]
        exact convex_convexHull ℝ S (subset_convexHull ℝ S hs) (hδ₀_ball hy_ball)
          (by linarith) ht_pos.le (by ring)
      have hinv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Filter.Tendsto
          (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) • s + (1 / ((k : ℝ) + 2)) • x₀) atTop (𝓝 s) := by
        have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul
          (tendsto_const_nhds (x := s))).add (hinv.smul (tendsto_const_nhds (x := x₀)))
        simpa using h
      exact le_of_tendsto (f.continuous.tendsto s |>.comp hlim)
        (Eventually.of_forall fun k ↦ (hf_lt _ (hseq_int k)).le)
    let g : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
    have hg_ne : g ≠ 0 := by
      intro hg0
      obtain ⟨y, hy⟩ := hint_ne
      have hfy : f y = 0 := by
        have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane) (y := f) (x := y)
        rw [← this]; simp [g, hg0]
      have hfv : f v = 0 := by
        have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Plane) (y := f) (x := v)
        rw [← this]; simp [g, hg0]
      linarith [hf_lt y hy]
    let w : Plane := (‖g‖)⁻¹ • EuclideanGeometry.planarRot (-Real.pi / 2) g
    have hw_n : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
        (EuclideanGeometry.planarRot (-Real.pi / 2)).norm_map,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
    have hdet_eq_f : ∀ z : Plane, det2 w z = (‖g‖)⁻¹ * f z := fun z ↦ by
      have hf_inner : f z = inner ℝ g z := by simp [g]
      rw [hf_inner]
      dsimp only [w]
      rw [det2_smul_left', det2_eq, PiLp.inner_apply, Fin.sum_univ_two]
      have hrot : ∀ x : Plane,
          (EuclideanGeometry.planarRot (-Real.pi / 2) x) 0 = x 1 ∧
          (EuclideanGeometry.planarRot (-Real.pi / 2) x) 1 = -x 0 := fun x ↦ by
        simp [EuclideanGeometry.planarRot_apply_zero, EuclideanGeometry.planarRot_apply_one,
          neg_div, Real.cos_neg, Real.sin_neg]
      rw [(hrot g).1, (hrot g).2]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    refine hfrom_supp w hw_n fun s hs ↦ ?_
    rw [det2_sub_right, hdet_eq_f, hdet_eq_f]
    have hle := hf_le s hs
    have hinv : 0 ≤ (‖g‖)⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    nlinarith
  · -- `interior (convexHull ℝ S) = ∅`: `S` is collinear!
    obtain ⟨s₁, hs₁⟩ := hSne
    by_cases hsing : ∀ s ∈ S, s = s₁
    · have hSeq : S = {s₁} := by ext s; exact ⟨fun h ↦ hsing s h, fun h ↦ h ▸ hs₁⟩
      rw [hSeq, convexHull_singleton] at hvCH
      exact hvS (hvCH.symm ▸ hs₁)
    · push Not at hsing
      obtain ⟨s₂, hs₂, hs21⟩ := hsing
      let w : Plane := (‖s₂ - s₁‖)⁻¹ • (s₂ - s₁)
      have hw_n : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs21))]
      have hcoll : ∀ s ∈ S, det2 w (s - s₁) = 0 := by
        intro s hs
        by_contra hne0
        have hdir_top : (affineSpan ℝ S).direction = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          refine le_antisymm (Submodule.finrank_le _) ?_
          have hmem1 : s₂ - s₁ ∈ (affineSpan ℝ S).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs₂)
              (subset_affineSpan ℝ S hs₁)
          have hmem2 : s - s₁ ∈ (affineSpan ℝ S).direction :=
            AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hs)
              (subset_affineSpan ℝ S hs₁)
          have hli : LinearIndependent ℝ ![s₂ - s₁, s - s₁] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have h0 : g 0 • (s₂ - s₁) + g 1 • (s - s₁) = 0 := by
              simpa [Fin.sum_univ_two] using hg
            have hg1 : g 1 = 0 := by
              have hd : det2 w (g 0 • (s₂ - s₁) + g 1 • (s - s₁)) = 0 := by
                rw [h0, det2_eq]; simp
              have hdw : det2 w (s₂ - s₁) = 0 := by
                dsimp only [w]; rw [det2_smul_left', det2_self, mul_zero]
              rw [det2_add_right, det2_smul_right', det2_smul_right', hdw, mul_zero, zero_add] at hd
              exact (mul_eq_zero.mp hd).resolve_right hne0
            have hg0 : g 0 = 0 := by
              rw [hg1, zero_smul, add_zero] at h0
              exact (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hs21)
            intro i; fin_cases i
            · exact hg0
            · exact hg1
          have hli_sub : LinearIndependent ℝ
              (fun i : Fin 2 ↦ (⟨![s₂ - s₁, s - s₁] i, by
                fin_cases i
                · exact hmem1
                · exact hmem2⟩ : (affineSpan ℝ S).direction)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            exact Fintype.linearIndependent_iff.mp hli g (by
              simpa [Fin.sum_univ_two] using congrArg Subtype.val hg)
          simpa [finrank_euclideanSpace_fin] using hli_sub.fintype_card_le_finrank
        have haff : affineSpan ℝ S = ⊤ := by
          ext x; simp only [AffineSubspace.mem_top, iff_true]
          have h1 : x -ᵥ s₁ ∈ (affineSpan ℝ S).direction := by rw [hdir_top]; trivial
          simpa [vsub_vadd] using
            AffineSubspace.vadd_mem_of_mem_direction h1 (subset_affineSpan ℝ S hs₁)
        have hne_int := ((convex_convexHull ℝ S).interior_nonempty_iff_affineSpan_eq_top).mpr
          (by rw [affineSpan_convexHull]; exact haff)
        exact hint_ne hne_int
      have hv_col : det2 w (v - s₁) = 0 := by
        have hconv : Convex ℝ {x : Plane | det2 w (x - s₁) = 0} := by
          intro z₁ hz₁ z₂ hz₂ a b _ _ hab
          change det2 w (z₁ - s₁) = 0 at hz₁
          change det2 w (z₂ - s₁) = 0 at hz₂
          change det2 w (a • z₁ + b • z₂ - s₁) = 0
          have hlin : a • z₁ + b • z₂ - s₁ = a • (z₁ - s₁) + b • (z₂ - s₁) := by
            calc a • z₁ + b • z₂ - s₁ = a • z₁ + b • z₂ - (a + b) • s₁ := by rw [hab, one_smul]
              _ = a • (z₁ - s₁) + b • (z₂ - s₁) := by module
          rw [hlin, det2_add_right, det2_smul_right', det2_smul_right', hz₁, hz₂]; ring
        exact convexHull_min (fun s hs ↦ hcoll s hs) hconv hvCH
      refine hfrom_supp w hw_n fun s hs ↦ ?_
      have h0 : det2 w (s - v) = 0 := by
        rw [show s - v = (s - s₁) - (v - s₁) by abel, det2_sub_right, hcoll s hs, hv_col, sub_self]
      linarith


end Papers.arxiv_1111_5340
