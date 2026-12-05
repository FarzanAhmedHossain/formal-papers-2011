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

public import Papers.arxiv_1111_5340.DirectionBoundaryCone

import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Complexity of Generalized `D`-Convex Hulls (Lemma 3.7)

This module proves **Lemma 3.7** (`lemma:on:boundary`, `main.tex:845-851`): for every closed
direction set `D` and every finite planar point set `S ⊆ ℝ²`, the generalized convex hull
`C = dConvexHull D S` is a polygonal set with finite vertex set, zero boundary area, and
`|polygonalVertices C| ≤ 5 * |S ∩ frontier C|`.

## Main results

* `volume_frontier_dConvexHull_eq_zero`: `volume (frontier (dConvexHull D S)) = 0`.
* `lemma_on_boundary`: **Lemma 3.7** (`main.tex:845-851`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_1111_5340

/-- Extracting a maximal open counterclockwise gap `(u₁, β)` with `β ≠ π` in the local radial
cone `K_v` at a polygonal vertex `v ∈ polygonalVertices C \ S`. -/
private theorem exists_nonpi_gap_in_cone {C : Set Plane} (hclosed : IsClosed C) {v : Plane}
    (hvV : v ∈ polygonalVertices C) {r : ℝ} (hr_pos : 0 < r)
    (hcone : ∀ y ∈ Metric.ball v r, ∀ t : ℝ, 0 < t → v + t • (y - v) ∈ Metric.ball v r →
      (y ∈ C ↔ v + t • (y - v) ∈ C))
    (hKne : ∃ u : Plane, ‖u‖ = 1 ∧ v + (r / 2) • u ∈ C) :
    ∃ u₁ : Plane, ∃ β : ℝ, ‖u₁‖ = 1 ∧ 0 < β ∧ β ≤ 2 * Real.pi ∧ β ≠ Real.pi ∧
      v + (r / 2) • u₁ ∈ C ∧
      v + (r / 2) • EuclideanGeometry.planarRot β u₁ ∈ C ∧
      ∀ φ ∈ Ioo 0 β, v + (r / 2) • EuclideanGeometry.planarRot φ u₁ ∉ C := by
  let K : Set Plane := {u : Plane | ‖u‖ = 1 ∧ v + (r / 2) • u ∈ C}
  have hK_closed : IsClosed K := by
    change IsClosed ({u : Plane | ‖u‖ = 1} ∩ (fun u : Plane ↦ v + (r / 2) • u) ⁻¹' C)
    have hcont_ray : Continuous (fun u : Plane ↦ v + (r / 2) • u) :=
      (continuous_const_add v).comp (continuous_const_smul (r / 2))
    exact (isClosed_eq continuous_norm continuous_const).inter (hclosed.preimage hcont_ray)
  have hv_fr : v ∈ frontier C := (mem_polygonalVertices_iff.mp hvV).1
  have hnot_flat : ¬ IsFlatBoundaryPoint C v := (mem_polygonalVertices_iff.mp hvV).2
  have hvC : v ∈ C := hclosed.closure_eq ▸ hv_fr.1
  -- Helper: from any `w₀ ∉ K` with `‖w₀‖ = 1`, construct the maximal open gap containing `w₀`
  have hgap_from : ∀ w₀ : Plane, ‖w₀‖ = 1 → w₀ ∉ K →
      ∃ u₁ : Plane, ∃ β : ℝ, ‖u₁‖ = 1 ∧ 0 < β ∧ β ≤ 2 * Real.pi ∧
        u₁ ∈ K ∧ EuclideanGeometry.planarRot β u₁ ∈ K ∧
        (∀ φ ∈ Ioo 0 β, EuclideanGeometry.planarRot φ u₁ ∉ K) ∧
        ∃ φ₀ ∈ Ioo 0 β, w₀ = EuclideanGeometry.planarRot φ₀ u₁ := by
    intro w₀ hw₀_n hw₀K
    obtain ⟨θ₀, _, hθ₀⟩ := exists_unitDir_of_norm_eq_one hw₀_n
    let A : Set ℝ := {t ∈ Ioo 0 (2 * Real.pi) | unitDir (θ₀ + t) ∈ K}
    have hAne : A.Nonempty := by
      obtain ⟨u, hu_n, huC⟩ := hKne
      have huK : u ∈ K := ⟨hu_n, huC⟩
      have hu_ne : u ≠ w₀ := fun h ↦ hw₀K (h ▸ huK)
      have hang_lt : ccwAngle w₀ u < 2 * Real.pi := by
        by_contra hge
        have h2pi : ccwAngle w₀ u = 2 * Real.pi :=
          le_antisymm (ccwAngle_le_two_pi w₀ u) (not_lt.mp hge)
        have hrot := planarRot_ccwAngle_eq hw₀_n hu_n
        rw [h2pi, hθ₀, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ₀] at hrot
        exact hu_ne hrot.symm
      refine ⟨ccwAngle w₀ u, ⟨ccwAngle_pos w₀ u, hang_lt⟩, ?_⟩
      have hrot := planarRot_ccwAngle_eq hw₀_n hu_n
      conv_lhs at hrot => arg 2; rw [hθ₀]
      rw [planarRot_unitDir, add_comm] at hrot
      rwa [hrot]
    have hAbdd_below : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1.le⟩
    have hAbdd_above : BddAbove A := ⟨2 * Real.pi, fun _ ht ↦ ht.1.2.le⟩
    let tP : ℝ := sInf A
    let tM : ℝ := sSup A
    -- `w₀ ∉ K` and `K` closed gives a neighborhood `(-ε, ε)` around `0` and `2π` outside `K`
    have hcont_ud : Continuous unitDir := by
      have heq : unitDir = fun θ : ℝ ↦ WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
        funext θ; ext k; fin_cases k
        · exact unitDir_apply_zero θ
        · exact unitDir_apply_one θ
      rw [heq]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact Real.continuous_cos
        · exact Real.continuous_sin)
    have hcont : Continuous (fun t : ℝ ↦ unitDir (θ₀ + t)) :=
      hcont_ud.comp (continuous_const.add continuous_id)
    have hopen : IsOpen {t : ℝ | unitDir (θ₀ + t) ∉ K} :=
      hK_closed.isOpen_compl.preimage hcont
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | unitDir (θ₀ + t) ∉ K} := by simpa [← hθ₀] using hw₀K
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0_mem)
    have hε_small : ∀ t : ℝ, |t| < ε → unitDir (θ₀ + t) ∉ K := fun t ht ↦
      hε_ball (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
    have htP_ge : ε ≤ tP := by
      refine le_csInf hAne fun t ht ↦ ?_
      by_contra hlt
      exact hε_small t (by rw [abs_of_pos ht.1.1]; linarith) ht.2
    have htM_le : tM ≤ 2 * Real.pi - ε := by
      refine csSup_le hAne fun t ht ↦ ?_
      by_contra hgt
      have h2pi_eq : unitDir (θ₀ + (t - 2 * Real.pi)) = unitDir (θ₀ + t) := by
        rw [show θ₀ + t = (θ₀ + (t - 2 * Real.pi)) + 2 * Real.pi by ring, unitDir_add_two_pi]
      have habs : |t - 2 * Real.pi| < ε := by
        rw [abs_of_neg (by linarith [ht.1.2])]; linarith
      exact hε_small (t - 2 * Real.pi) habs (h2pi_eq.symm ▸ ht.2)
    have htP_le_tM : tP ≤ tM := by
      obtain ⟨t, ht⟩ := hAne
      exact (csInf_le hAbdd_below ht).trans (le_csSup hAbdd_above ht)
    have htP_mem : unitDir (θ₀ + tP) ∈ K := by
      have hcl_A : tP ∈ closure A := csInf_mem_closure hAne hAbdd_below
      have hcl_pre : closure A ⊆ {t : ℝ | unitDir (θ₀ + t) ∈ K} :=
        (hK_closed.preimage hcont).closure_subset_iff.mpr fun _ ht ↦ ht.2
      exact hcl_pre hcl_A
    have htM_mem : unitDir (θ₀ + tM) ∈ K := by
      have hcl_A : tM ∈ closure A := csSup_mem_closure hAne hAbdd_above
      have hcl_pre : closure A ⊆ {t : ℝ | unitDir (θ₀ + t) ∈ K} :=
        (hK_closed.preimage hcont).closure_subset_iff.mpr fun _ ht ↦ ht.2
      exact hcl_pre hcl_A
    let β : ℝ := 2 * Real.pi - (tM - tP)
    refine ⟨unitDir (θ₀ + tM), β, norm_unitDir _, by linarith, by linarith, htM_mem, ?_, ?_, ?_⟩
    · rw [planarRot_unitDir]
      have heq : β + (θ₀ + tM) = (θ₀ + tP) + 2 * Real.pi := by dsimp only [β]; ring
      rw [heq, unitDir_add_two_pi]; exact htP_mem
    · intro φ ⟨hφ1, hφ2⟩ hmem
      rw [planarRot_unitDir] at hmem
      by_cases hwrap : tM + φ < 2 * Real.pi
      · have hA : tM + φ ∈ A := ⟨⟨by linarith, hwrap⟩, by
          simpa [show θ₀ + (tM + φ) = φ + (θ₀ + tM) by ring] using hmem⟩
        linarith [le_csSup hAbdd_above hA]
      · by_cases heq2 : tM + φ = 2 * Real.pi
        · have heq' : φ + (θ₀ + tM) = θ₀ + 2 * Real.pi := by linarith
          rw [heq', unitDir_add_two_pi, ← hθ₀] at hmem
          exact hw₀K hmem
        · have hgt2 : 2 * Real.pi < tM + φ := lt_of_le_of_ne (not_lt.mp hwrap) (Ne.symm heq2)
          have hA : tM + φ - 2 * Real.pi ∈ A := ⟨⟨by linarith, by linarith⟩, by
            have heq' : φ + (θ₀ + tM) = (θ₀ + (tM + φ - 2 * Real.pi)) + 2 * Real.pi := by ring
            rw [heq', unitDir_add_two_pi] at hmem; exact hmem⟩
          linarith [csInf_le hAbdd_below hA]
    · refine ⟨2 * Real.pi - tM, ⟨by linarith, by linarith⟩, ?_⟩
      rw [planarRot_unitDir, show 2 * Real.pi - tM + (θ₀ + tM) = θ₀ + 2 * Real.pi by ring,
        unitDir_add_two_pi, hθ₀]
  -- Helper: show `K` is neither a closed half-circle nor a pair of opposite directions `{u, -u}`
  have hnot_half : ∀ u : Plane, ‖u‖ = 1 →
      K ≠ {w : Plane | ‖w‖ = 1 ∧ det2 u w ≤ 0} := by
    intro u hu_n hKeq
    apply hnot_flat
    refine isFlatBoundaryPoint_iff.mpr ⟨hv_fr, r, hr_pos, u, hu_n, ?_⟩
    have hball_char : ∀ y ∈ Metric.ball v r, y ∈ C ↔ det2 u (y - v) ≤ 0 := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv; simp [hvC, det2_eq]
      · have hne : y - v ≠ 0 := sub_ne_zero.mpr hyv
        let w : Plane := (‖y - v‖)⁻¹ • (y - v)
        have hw_n : ‖w‖ = 1 := by
          dsimp only [w]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hsc := hcone y hy ((r / 2) / ‖y - v‖) (div_pos (by positivity) (norm_pos_iff.mpr hne))
        have hrew : v + ((r / 2) / ‖y - v‖) • (y - v) = v + (r / 2) • w := by
          dsimp only [w]; rw [smul_smul, div_eq_mul_inv]
        rw [hrew] at hsc
        have hball_w : v + (r / 2) • w ∈ Metric.ball v r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), hw_n, mul_one]; linarith
        rw [hsc hball_w]
        have hiff : v + (r / 2) • w ∈ C ↔ w ∈ K := ⟨fun h ↦ ⟨hw_n, h⟩, fun h ↦ h.2⟩
        rw [hiff, hKeq]
        simp only [mem_ofPred_eq, hw_n, true_and]
        dsimp only [w]
        rw [det2_smul_right', mul_nonpos_iff]
        have hinv : 0 < (‖y - v‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hne)
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact h2
          · linarith
        · intro h; exact Or.inl ⟨hinv.le, h⟩
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp_fr, hp_ball⟩
      have hp0 : det2 u (p - v) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let U : Set Plane := Metric.ball v r ∩ {z : Plane | det2 u (z - v) < 0}
          have hU_open : IsOpen U := Metric.isOpen_ball.inter
            (isOpen_lt ((continuous_det2_right u).comp (continuous_id.sub continuous_const))
              continuous_const)
          exact hp_fr.2 (mem_interior.mpr ⟨U, fun z hz ↦ (hball_char z hz.1).mpr
            (le_of_lt hz.2), hU_open, ⟨hp_ball, hlt⟩⟩)
        · let U : Set Plane := Metric.ball v r ∩ {z : Plane | 0 < det2 u (z - v)}
          have hU_open : IsOpen U := Metric.isOpen_ball.inter
            (isOpen_lt continuous_const
              ((continuous_det2_right u).comp (continuous_id.sub continuous_const)))
          have : p ∉ closure C := by
            rw [mem_closure_iff]; push Not
            exact ⟨U, hU_open, ⟨hp_ball, hgt⟩, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzU, hzC⟩ ↦
              not_lt.mpr ((hball_char z hzU.1).mp hzC) hzU.2⟩
          exact this hp_fr.1
      have hlin := eq_inner_smul_of_det2_eq_zero hu_n hp0
      refine ⟨inner ℝ u (p - v), ?_, by rw [← hlin]; abel⟩
      rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hu_n,
        mul_one] at hp_ball
      exact abs_lt.mp hp_ball
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hp_ball : v + t • u ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_n,
          mul_one]
        exact abs_lt.mpr ⟨ht1, ht2⟩
      have hpC : v + t • u ∈ C := (hball_char _ hp_ball).mpr (by
        rw [add_sub_cancel_left, det2_smul_right', det2_self, mul_zero])
      refine ⟨⟨subset_closure hpC, fun hint ↦ ?_⟩, hp_ball⟩
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let up : Plane := EuclideanGeometry.planarRot (Real.pi / 2) u
      have hup_n : ‖up‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [up]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      have hdet_up : det2 u up = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [up]; rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
        simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
      let η : ℝ := min (δ / 2) ((r - |t|) / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by
        have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩; linarith)
      have hzC : v + t • u + η • up ∈ C := hδ_ball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hz_ball : v + t • u + η • up ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, show v + t • u + η • up - v = t • u + η • up by abel]
        calc ‖t • u + η • up‖ ≤ ‖t • u‖ + ‖η • up‖ := norm_add_le _ _
          _ = |t| + η := by
            rw [norm_smul, Real.norm_eq_abs, hu_n, mul_one, norm_smul,
              Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
          _ < r := by have := min_le_right (δ / 2) ((r - |t|) / 2); linarith [abs_lt.mpr ⟨ht1, ht2⟩]
      have hle := (hball_char _ hz_ball).mp hzC
      rw [show v + t • u + η • up - v = t • u + η • up by abel, det2_add_right, det2_smul_right',
        det2_self, mul_zero, zero_add, det2_smul_right', hdet_up, mul_one] at hle
      linarith
  have hnot_pair : ∀ u : Plane, ‖u‖ = 1 → K ≠ {u, -u} := by
    intro u hu_n hKeq
    apply hnot_flat
    refine isFlatBoundaryPoint_iff.mpr ⟨hv_fr, r, hr_pos, u, hu_n, ?_⟩
    have hball_char : ∀ y ∈ Metric.ball v r, y ∈ C ↔ det2 u (y - v) = 0 := by
      intro y hy
      by_cases hyv : y = v
      · subst hyv; simp [hvC, det2_eq]
      · have hne : y - v ≠ 0 := sub_ne_zero.mpr hyv
        let w : Plane := (‖y - v‖)⁻¹ • (y - v)
        have hw_n : ‖w‖ = 1 := by
          dsimp only [w]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hsc := hcone y hy ((r / 2) / ‖y - v‖) (div_pos (by positivity) (norm_pos_iff.mpr hne))
        have hrew : v + ((r / 2) / ‖y - v‖) • (y - v) = v + (r / 2) • w := by
          dsimp only [w]; rw [smul_smul, div_eq_mul_inv]
        rw [hrew] at hsc
        have hball_w : v + (r / 2) • w ∈ Metric.ball v r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), hw_n, mul_one]; linarith
        rw [hsc hball_w]
        have hiff : v + (r / 2) • w ∈ C ↔ w ∈ K := ⟨fun h ↦ ⟨hw_n, h⟩, fun h ↦ h.2⟩
        rw [hiff, hKeq]
        simp only [mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro (h1 | h1)
          · have : y - v = ‖y - v‖ • w := by
              dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
            rw [this, h1, det2_smul_right', det2_self, mul_zero]
          · have : y - v = ‖y - v‖ • w := by
              dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]
            rw [this, h1, det2_smul_right', det2_neg_right, det2_self, neg_zero, mul_zero]
        · intro h0
          have hdw : det2 u w = 0 := by dsimp only [w]; rw [det2_smul_right', h0, mul_zero]
          exact eq_or_eq_neg_of_det2_eq_zero hu_n hw_n hdw
    ext p; simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hp_fr, hp_ball⟩
      have hp0 : det2 u (p - v) = 0 := (hball_char p hp_ball).mp (hclosed.closure_eq ▸ hp_fr.1)
      have hlin := eq_inner_smul_of_det2_eq_zero hu_n hp0
      refine ⟨inner ℝ u (p - v), ?_, by rw [← hlin]; abel⟩
      rw [Metric.mem_ball, dist_eq_norm, hlin, norm_smul, Real.norm_eq_abs, hu_n,
        mul_one] at hp_ball
      exact abs_lt.mp hp_ball
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hp_ball : v + t • u ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu_n,
          mul_one]
        exact abs_lt.mpr ⟨ht1, ht2⟩
      have hpC : v + t • u ∈ C := (hball_char _ hp_ball).mpr (by
        rw [add_sub_cancel_left, det2_smul_right', det2_self, mul_zero])
      refine ⟨⟨subset_closure hpC, fun hint ↦ ?_⟩, hp_ball⟩
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let up : Plane := EuclideanGeometry.planarRot (Real.pi / 2) u
      have hup_n : ‖up‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [up]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      have hdet_up : det2 u up = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [up]; rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
        simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
      let η : ℝ := min (δ / 2) ((r - |t|) / 2)
      have hη_pos : 0 < η := lt_min (by positivity) (by
        have : |t| < r := abs_lt.mpr ⟨ht1, ht2⟩; linarith)
      have hzC : v + t • u + η • up ∈ C := hδ_ball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
        exact (min_le_left _ _).trans_lt (by linarith))
      have hz_ball : v + t • u + η • up ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, show v + t • u + η • up - v = t • u + η • up by abel]
        calc ‖t • u + η • up‖ ≤ ‖t • u‖ + ‖η • up‖ := norm_add_le _ _
          _ = |t| + η := by
            rw [norm_smul, Real.norm_eq_abs, hu_n, mul_one, norm_smul,
              Real.norm_of_nonneg hη_pos.le, hup_n, mul_one]
          _ < r := by have := min_le_right (δ / 2) ((r - |t|) / 2); linarith [abs_lt.mpr ⟨ht1, ht2⟩]
      have h0 := (hball_char _ hz_ball).mp hzC
      rw [show v + t • u + η • up - v = t • u + η • up by abel, det2_add_right, det2_smul_right',
        det2_self, mul_zero, zero_add, det2_smul_right', hdet_up, mul_one] at h0
      linarith
  -- Find a first direction `w₀ ∉ K`
  have hex_out : ∃ w₀ : Plane, ‖w₀‖ = 1 ∧ w₀ ∉ K := by
    by_contra hall
    push Not at hall
    have hball_sub : Metric.ball v r ⊆ C := by
      intro y hy
      by_cases hyv : y = v
      · exact hyv ▸ hvC
      · have hne : y - v ≠ 0 := sub_ne_zero.mpr hyv
        let w : Plane := (‖y - v‖)⁻¹ • (y - v)
        have hw_n : ‖w‖ = 1 := by
          dsimp only [w]
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
        have hsc := hcone y hy ((r / 2) / ‖y - v‖) (div_pos (by positivity) (norm_pos_iff.mpr hne))
        have hrew : v + ((r / 2) / ‖y - v‖) • (y - v) = v + (r / 2) • w := by
          dsimp only [w]; rw [smul_smul, div_eq_mul_inv]
        rw [hrew] at hsc
        exact (hsc (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity), hw_n, mul_one]; linarith)).mpr (hall w hw_n).2
    exact hv_fr.2 (mem_interior.mpr ⟨Metric.ball v r, hball_sub, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩)
  obtain ⟨w₀, hw₀_n, hw₀K⟩ := hex_out
  obtain ⟨u₁, β, hu₁_n, hβ_pos, hβ_le, hu₁K, hu₂K, hgap, _⟩ := hgap_from w₀ hw₀_n hw₀K
  by_cases hβ_pi : β ≠ Real.pi
  · exact ⟨u₁, β, hu₁_n, hβ_pos, hβ_le, hβ_pi, hu₁K.2, hu₂K.2, fun φ hφ hC ↦
      hgap φ hφ ⟨by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir]; exact norm_unitDir _, hC⟩⟩
  · push Not at hβ_pi
    -- `β = π`, so the open semicircle `{det2 u₁ w > 0}` misses `K`. Since `K` is not a closed
    -- half-circle, there is `w₁` in `{det2 u₁ w < 0} \ K`.
    have hK_sub_half : K ⊆ {w : Plane | ‖w‖ = 1 ∧ det2 u₁ w ≤ 0} := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      by_contra hpos
      push Not at hpos
      have hsin : 0 < Real.sin (ccwAngle u₁ w) := by rwa [← det2_eq_sin_ccwAngle hu₁_n hw.1]
      have hlt_pi : ccwAngle u₁ w < Real.pi := by
        by_contra hge
        have hsin_le : Real.sin (ccwAngle u₁ w) ≤ 0 := by
          rw [show ccwAngle u₁ w = (ccwAngle u₁ w - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle u₁ w - Real.pi)
            (by linarith [not_lt.mp hge]) (by linarith [ccwAngle_le_two_pi u₁ w])]
        linarith
      have hrot := planarRot_ccwAngle_eq hu₁_n hw.1
      exact hgap (ccwAngle u₁ w) ⟨ccwAngle_pos _ _, hβ_pi ▸ hlt_pi⟩ (hrot.symm ▸ hw)
    have hex_w1 : ∃ w₁ : Plane, ‖w₁‖ = 1 ∧ det2 u₁ w₁ < 0 ∧ w₁ ∉ K := by
      by_contra hall
      push Not at hall
      apply hnot_half u₁ hu₁_n
      apply Subset.antisymm hK_sub_half
      intro w ⟨hw_n, hle⟩
      by_cases h0 : det2 u₁ w = 0
      · rcases eq_or_eq_neg_of_det2_eq_zero hu₁_n hw_n h0 with rfl | rfl
        · exact hu₁K
        · have hneg : EuclideanGeometry.planarRot Real.pi u₁ = -u₁ := by
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
            rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi]
          rw [← hneg, ← hβ_pi]; exact hu₂K
      · exact hall w hw_n (lt_of_le_of_ne hle h0)
    obtain ⟨w₁, hw₁_n, hw₁_neg, hw₁K⟩ := hex_w1
    obtain ⟨u₁', β', hu₁'_n, hβ'_pos, hβ'_le, hu₁'K, hu₂'K, hgap', φ₁, hφ₁, hw₁_eq⟩ :=
      hgap_from w₁ hw₁_n hw₁K
    -- Both `u₁` and `-u₁` belong to `K`, so the open gap `(u₁', β')` containing `w₁` cannot cross
    -- either `u₁` or `-u₁`; hence `β' ≤ π`, and `β' = π` would force `K = {u₁, -u₁}`.
    have hnegu₁K : -u₁ ∈ K := by
      have hneg : EuclideanGeometry.planarRot Real.pi u₁ = -u₁ := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi]
      rw [← hneg, ← hβ_pi]; exact hu₂K
    have hβ'_le_pi : β' ≤ Real.pi := by
      by_contra hgt
      have hgt' : Real.pi < β' := not_le.mp hgt
      have hne_u1 : u₁ ≠ u₁' → ccwAngle u₁' u₁ < Real.pi ∨ ccwAngle u₁' (-u₁) < Real.pi := by
        intro hne1
        by_cases hne2 : -u₁ = u₁'
        · rw [← hne2]; right; exfalso; exact hgap' Real.pi ⟨Real.pi_pos, hgt'⟩ (by
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
            rw [← hne2]; convert hu₁K using 1
            rw [hθ, show -unitDir θ = unitDir (θ + Real.pi) from (unitDir_add_pi θ).symm,
              planarRot_unitDir, show Real.pi + (θ + Real.pi) = θ + 2 * Real.pi by ring,
              unitDir_add_two_pi])
        have hlt_pi_or : ccwAngle u₁' u₁ < Real.pi ∨ Real.pi < ccwAngle u₁' u₁ := by
          refine lt_or_gt_of_ne fun hpi ↦ hne2 ?_
          have h1 := planarRot_ccwAngle_eq hu₁'_n hu₁_n
          have h2 := planarRot_ccwAngle_eq hu₁'_n (by rw [norm_neg]; exact hu₁'_n)
          rw [ccwAngle_neg_self hu₁'_n, ← hpi, h1] at h2
          rw [h2, neg_neg]
        rcases hlt_pi_or with hlt | hgt1
        · exact Or.inl hlt
        · right
          have hadd := ccwAngle_add_of_lt hu₁'_n (by rw [norm_neg]; exact hu₁'_n) hu₁_n
            (by rw [ccwAngle_neg_self hu₁'_n]; exact hgt1)
          rw [ccwAngle_neg_self hu₁'_n, ← ccwAngle_neg_neg (-u₁') u₁, neg_neg] at hadd
          have hlt2 : ccwAngle u₁' u₁ < 2 * Real.pi := by
            by_contra hge
            have h2pi := le_antisymm (ccwAngle_le_two_pi u₁' u₁) (not_lt.mp hge)
            have hrot := planarRot_ccwAngle_eq hu₁'_n hu₁_n
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁'_n
            rw [h2pi, hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
            exact hne1 hrot.symm
          linarith
      by_cases h1 : u₁ = u₁'
      · subst h1
        have hneg : EuclideanGeometry.planarRot Real.pi u₁ = -u₁ := by
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
          rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi]
        exact hgap' Real.pi ⟨Real.pi_pos, hgt'⟩ (hneg.symm ▸ hnegu₁K)
      · rcases hne_u1 h1 with hlt | hlt
        · exact hgap' (ccwAngle u₁' u₁) ⟨ccwAngle_pos _ _, hlt.trans hgt'⟩
            ((planarRot_ccwAngle_eq hu₁'_n hu₁_n).symm ▸ hu₁K)
        · exact hgap' (ccwAngle u₁' (-u₁)) ⟨ccwAngle_pos _ _, hlt.trans hgt'⟩
            ((planarRot_ccwAngle_eq hu₁'_n (by rw [norm_neg]; exact hu₁_n)).symm ▸ hnegu₁K)
    have hβ'_ne_pi : β' ≠ Real.pi := by
      intro hpi
      -- If `β' = π`, the open semicircle `{det2 u₁' w > 0}` misses `K`. Since `u₁, -u₁ ∈ K`,
      -- `det2 u₁' u₁ = 0`, so `u₁' = -u₁` (as `w₁` has `det2 u₁ w₁ < 0` and `det2 u₁' w₁ > 0`).
      have hK_sub' : K ⊆ {w : Plane | ‖w‖ = 1 ∧ det2 u₁' w ≤ 0} := by
        intro w hw
        refine ⟨hw.1, ?_⟩
        by_contra hpos; push Not at hpos
        have hsin : 0 < Real.sin (ccwAngle u₁' w) := by rwa [← det2_eq_sin_ccwAngle hu₁'_n hw.1]
        have hlt_pi : ccwAngle u₁' w < Real.pi := by
          by_contra hge
          have hsin_le : Real.sin (ccwAngle u₁' w) ≤ 0 := by
            rw [show ccwAngle u₁' w = (ccwAngle u₁' w - Real.pi) + Real.pi by ring, Real.sin_add_pi]
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := ccwAngle u₁' w - Real.pi)
              (by linarith [not_lt.mp hge]) (by linarith [ccwAngle_le_two_pi u₁' w])]
          linarith
        exact hgap' (ccwAngle u₁' w) ⟨ccwAngle_pos _ _, hpi ▸ hlt_pi⟩
          ((planarRot_ccwAngle_eq hu₁'_n hw.1).symm ▸ hw)
      have hdet0 : det2 u₁' u₁ = 0 := by
        have h1 := (hK_sub' hu₁K).2
        have h2 := (hK_sub' hnegu₁K).2
        rw [det2_neg_right] at h2; linarith
      have hu1'_neg : u₁' = -u₁ := by
        rcases eq_or_eq_neg_of_det2_eq_zero hu₁'_n hu₁_n hdet0 with hsame | hopp
        · exfalso
          have hpos : 0 < det2 u₁' w₁ := by
            rw [hw₁_eq]
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁'_n
            rw [hθ, planarRot_unitDir, det2_unitDir_unitDir, show φ₁ + θ - θ = φ₁ by ring]
            exact Real.sin_pos_of_pos_of_lt_pi hφ₁.1 (hpi ▸ hφ₁.2)
          rw [hsame] at hw₁_neg; linarith
        · rw [hopp, neg_neg]
      apply hnot_pair u₁ hu₁_n
      apply Subset.antisymm
      · intro w hw
        have h1 := (hK_sub_half hw).2
        have h2 := (hK_sub' hw).2
        rw [hu1'_neg, det2_neg_left] at h2
        have h0 : det2 u₁ w = 0 := by linarith
        exact eq_or_eq_neg_of_det2_eq_zero hu₁_n hw.1 h0
      · rintro w (rfl | rfl)
        · exact hu₁K
        · exact hnegu₁K
    exact ⟨u₁', β', hu₁'_n, hβ'_pos, hβ'_le, hβ'_ne_pi, hu₁'K.2, hu₂'K.2, fun φ hφ hC ↦
      hgap' φ hφ ⟨by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁'_n
        rw [hθ, planarRot_unitDir]; exact norm_unitDir _, hC⟩⟩

/-! ### Class A / Class B vertex charging and Lemma 3.7 (`lemma:on:boundary`) -/

/-- A non-`S` vertex `v` is charged in Class A to `(s₁, u)` if `s₁ = v + t₁ • u ∈ S ∩ frontier C`,
`segment ℝ v s₁ ⊆ C`, `u = -a₂` for an empty `D`-quadrant `(v + rightQuadrant a₁ a₂) ∩ C = ∅`,
and `v` either has a direction in `K_v` strictly CCW of `u` (`< π`) or misses `-u` in `K_v`. -/
private def IsClassA (D S : Set Plane) (v s₁ u : Plane) : Prop :=
  let C := dConvexHull D S
  s₁ ∈ S ∩ frontier C ∧ ‖u‖ = 1 ∧
    (∃ t₁ > (0 : ℝ), s₁ = v + t₁ • u) ∧ segment ℝ v s₁ ⊆ C ∧
    (∃ a₁ a₂ : Plane, IsDPair D a₁ a₂ ∧ 0 < det2 a₁ a₂ ∧ u = -a₂ ∧
      (fun y ↦ y + v) '' rightQuadrant a₁ a₂ ∩ C = ∅) ∧
    ((∃ β ∈ Ioo 0 Real.pi, ∃ r > (0 : ℝ),
        ∀ t ∈ Ioo 0 r, v + t • EuclideanGeometry.planarRot β u ∈ C) ∨
     (∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, v + t • (-u) ∉ C))

/-- A non-`S` vertex `v` is charged in Class B to `(s₁, d)` if `s₁ = v + t₁ • d ∈ S ∩ frontier C`,
`segment ℝ v s₁ ⊆ C`, `d = a₁` for an empty `D`-quadrant `(v + rightQuadrant a₁ a₂) ∩ C = ∅`,
and `v` has a direction in `K_v` strictly CCW of `-d` (angle `< π`). -/
private def IsClassB (D S : Set Plane) (v s₁ d : Plane) : Prop :=
  let C := dConvexHull D S
  s₁ ∈ S ∩ frontier C ∧ ‖d‖ = 1 ∧
    (∃ t₁ > (0 : ℝ), s₁ = v + t₁ • d) ∧ segment ℝ v s₁ ⊆ C ∧
    (∃ a₁ a₂ : Plane, IsDPair D a₁ a₂ ∧ 0 < det2 a₁ a₂ ∧ d = a₁ ∧
      (fun y ↦ y + v) '' rightQuadrant a₁ a₂ ∩ C = ∅) ∧
    (∃ β ∈ Ioo 0 Real.pi, ∃ r > (0 : ℝ),
        ∀ t ∈ Ioo 0 r, v + t • EuclideanGeometry.planarRot β (-d) ∈ C)

/-- Every vertex `v ∈ polygonalVertices (dConvexHull D S) \ S` (for `α(D) < π`) belongs to
Class A or Class B for some `(s₁, u)`. -/
private theorem mem_classA_or_classB_of_vertex_sdiff {D S : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hne : D.Nonempty) (hα : directionDensity D < Real.pi)
    (hS : S.Finite) (hSne : S.Nonempty) {v : Plane}
    (hvV : v ∈ polygonalVertices (dConvexHull D S)) (hvS : v ∉ S) :
    (∃ s₁ u, IsClassA D S v s₁ u) ∨ (∃ s₁ d, IsClassB D S v s₁ d) := by
  classical
  let C : Set Plane := dConvexHull D S
  have hC_closed : IsClosed C := isClosed_dConvexHull hD hα S
  have hvC : v ∈ C := hC_closed.closure_eq ▸ (mem_polygonalVertices_iff.mp hvV).1.1
  obtain ⟨ℒ, hℒ_n, _, hℒ_C⟩ := exists_lines_dConvexHull hD hclosed hne hα hS
  obtain ⟨r, hr_pos, _, hcone⟩ := local_cone_of_isDeterminedByLines hℒ_n hℒ_C v
  have hKne := no_isolated_outside_S hD hclosed hne hα hS hSne hvC hvS hr_pos hcone
  obtain ⟨u₁, β, hu₁_n, hβ_pos, hβ_le, hβ_ne_pi, hu₁C, hu₂C, hgap⟩ :=
    exists_nonpi_gap_in_cone hC_closed hvV hr_pos hcone hKne
  have hcone_ray : ∀ (u : Plane) (t : ℝ), ‖u‖ = 1 → 0 < t → t < r →
      (v + t • u ∈ C ↔ v + (r / 2) • u ∈ C) := fun u t hu_n ht1 ht2 ↦ by
    have hball1 : v + t • u ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht1.le, hu_n, mul_one]; exact ht2
    have hball2 : v + (r / 2) • u ∈ Metric.ball v r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hu_n, mul_one]; linarith
    have hsc := hcone (v + t • u) hball1 ((r / 2) / t) (by positivity)
    have hrew : v + ((r / 2) / t) • (v + t • u - v) = v + (r / 2) • u := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht1.ne']
    rw [hrew] at hsc; exact hsc hball2
  -- Show that for every small `φ ∈ (0, min β π)`, there is `t_φ > 0` such that
  -- `v + t • planarRot φ u₁ ∈ convexHull ℝ S \ C` for all `t ∈ (0, t_φ]`.
  have hch_in_gap : ∀ φ : ℝ, 0 < φ → φ < min β Real.pi →
      ∃ tφ > (0 : ℝ), tφ < r ∧
        ∀ t ∈ Ioc 0 tφ, v + t • EuclideanGeometry.planarRot φ u₁ ∈ convexHull ℝ S ∧
          v + t • EuclideanGeometry.planarRot φ u₁ ∉ C := by
    intro φ hφ1 hφ2
    have hφ_lt_β : φ < β := hφ2.trans_le (min_le_left _ _)
    have hφ_lt_pi : φ < Real.pi := hφ2.trans_le (min_le_right _ _)
    let w : Plane := EuclideanGeometry.planarRot φ u₁
    have hw_n : ‖w‖ = 1 := by
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
      dsimp only [w]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
    have hw_notC : ∀ t : ℝ, 0 < t → t < r → v + t • w ∉ C := fun t ht1 ht2 hmem ↦
      hgap φ ⟨hφ1, hφ_lt_β⟩ ((hcone_ray w t hw_n ht1 ht2).mp hmem)
    have hvCH : v ∈ convexHull ℝ S :=
      ((mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne).mp hvC).1
    rcases lt_or_gt_of_ne hβ_ne_pi with hβ_lt | hβ_gt
    · -- Type I (`β < π`): `w` is a positive linear combination of `u₁` and `u₂ = planarRot β u₁`
      let a : ℝ := Real.sin (β - φ) / Real.sin β
      let b : ℝ := Real.sin φ / Real.sin β
      have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
      have ha_pos : 0 < a :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsinβ
      have hb_pos : 0 < b := div_pos (Real.sin_pos_of_pos_of_lt_pi hφ1 hφ_lt_pi) hsinβ
      have hw_comb : w = a • u₁ + b • EuclideanGeometry.planarRot β u₁ := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        dsimp only [w, a, b]
        rw [hθ, planarRot_unitDir, planarRot_unitDir]
        ext k; fin_cases k
        · have h0 : ∀ α : ℝ, (unitDir α).ofLp ⟨0, by omega⟩ = Real.cos α := unitDir_apply_zero
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0]
          field_simp [hsinβ.ne']
          rw [Real.sin_sub, Real.cos_add, Real.cos_add]; ring
        · have h1 : ∀ α : ℝ, (unitDir α).ofLp ⟨1, by omega⟩ = Real.sin α := unitDir_apply_one
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1]
          field_simp [hsinβ.ne']
          rw [Real.sin_sub, Real.sin_add, Real.sin_add]; ring
      let t_max : ℝ := (r / 2) / (a + b)
      have htmax_pos : 0 < t_max := by positivity
      have htmax_CH : v + t_max • w ∈ convexHull ℝ S := by
        have h1CH : v + (r / 2) • u₁ ∈ convexHull ℝ S :=
          ((mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne).mp hu₁C).1
        have h2CH : v + (r / 2) • EuclideanGeometry.planarRot β u₁ ∈ convexHull ℝ S :=
          ((mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne).mp hu₂C).1
        have hrew : v + t_max • w = (a / (a + b)) • (v + (r / 2) • u₁) +
            (b / (a + b)) • (v + (r / 2) • EuclideanGeometry.planarRot β u₁) := by
          rw [hw_comb]
          have hsum1 : a / (a + b) + b / (a + b) = 1 := by field_simp [(by positivity : a + b ≠ 0)]
          have hmulA : t_max * a = (a / (a + b)) * (r / 2) := by
            dsimp only [t_max]; ring
          have hmulB : t_max * b = (b / (a + b)) * (r / 2) := by
            dsimp only [t_max]; ring
          calc v + t_max • (a • u₁ + b • EuclideanGeometry.planarRot β u₁)
              = (a / (a + b) + b / (a + b)) • v + ((a / (a + b)) * (r / 2)) • u₁ +
                  ((b / (a + b)) * (r / 2)) • EuclideanGeometry.planarRot β u₁ := by
                rw [hsum1, one_smul, ← hmulA, ← hmulB]; module
            _ = (a / (a + b)) • (v + (r / 2) • u₁) +
                  (b / (a + b)) • (v + (r / 2) • EuclideanGeometry.planarRot β u₁) := by module
        rw [hrew]
        exact convex_convexHull ℝ S h1CH h2CH (by positivity) (by positivity)
          (by field_simp [(by positivity : a + b ≠ 0)])
      let tφ : ℝ := min (r / 2) t_max
      refine ⟨tφ, lt_min (by positivity) htmax_pos, (min_le_left _ _).trans_lt (by linarith),
        fun t ⟨ht1, ht2⟩ ↦ ⟨?_, hw_notC t ht1 (ht2.trans_lt ((min_le_left _ _).trans_lt
          (by linarith)))⟩⟩
      have hlam : t / t_max ≤ 1 := (div_le_one htmax_pos).mpr (ht2.trans (min_le_right _ _))
      have hrew : v + t • w = (1 - t / t_max) • v + (t / t_max) • (v + t_max • w) := by
        calc v + t • w = ((1 - t / t_max) + t / t_max) • v + ((t / t_max) * t_max) • w := by
              rw [div_mul_cancel₀ _ htmax_pos.ne',
                show (1 - t / t_max) + t / t_max = 1 by ring, one_smul]
          _ = (1 - t / t_max) • v + (t / t_max) • (v + t_max • w) := by module
      rw [hrew]
      exact convex_convexHull ℝ S hvCH htmax_CH (by linarith) (div_nonneg ht1.le htmax_pos.le)
        (by ring)
    · -- Type II (`β > π`): `K_v` has no antipodal pair, so `v ∈ interior (convexHull ℝ S)`!
      have hno_anti : ∀ u : Plane, ‖u‖ = 1 → ¬ (v + (r / 2) • u ∈ C ∧ v + (r / 2) • (-u) ∈ C) := by
        rintro u hu_n ⟨hu1, hu2⟩
        by_cases h1 : u = u₁
        · subst h1
          have hneg : EuclideanGeometry.planarRot Real.pi u = -u := by
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
            rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi]
          exact hgap Real.pi ⟨Real.pi_pos, hβ_gt⟩ (hneg.symm ▸ hu2)
        by_cases h2 : -u = u₁
        · have hneg : EuclideanGeometry.planarRot Real.pi u₁ = u := by
            obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
            rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi, ← hθ, ← h2, neg_neg]
          exact hgap Real.pi ⟨Real.pi_pos, hβ_gt⟩ (hneg.symm ▸ hu1)
        have hlt_or : ccwAngle u₁ u < β ∨ ccwAngle u₁ (-u) < β := by
          by_cases hle : ccwAngle u₁ u ≤ Real.pi
          · exact Or.inl (hle.trans_lt hβ_gt)
          · right
            have hadd := ccwAngle_add_of_lt hu₁_n (by rw [norm_neg]; exact hu₁_n) hu_n
              (by rw [ccwAngle_neg_self hu₁_n]; exact not_le.mp hle)
            rw [ccwAngle_neg_self hu₁_n, ← ccwAngle_neg_neg (-u₁) u, neg_neg] at hadd
            have hlt2 : ccwAngle u₁ u < 2 * Real.pi := by
              by_contra hge
              have h2pi := le_antisymm (ccwAngle_le_two_pi u₁ u) (not_lt.mp hge)
              have hrot := planarRot_ccwAngle_eq hu₁_n hu_n
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
              rw [h2pi, hθ, planarRot_unitDir, add_comm, unitDir_add_two_pi, ← hθ] at hrot
              exact h1 hrot.symm
            linarith
        rcases hlt_or with hlt | hlt
        · exact hgap (ccwAngle u₁ u) ⟨ccwAngle_pos _ _, hlt⟩
            ((planarRot_ccwAngle_eq hu₁_n hu_n).symm ▸ hu1)
        · exact hgap (ccwAngle u₁ (-u)) ⟨ccwAngle_pos _ _, hlt⟩
            ((planarRot_ccwAngle_eq hu₁_n (by rw [norm_neg]; exact hu_n)).symm ▸ hu2)
      have hv_int := mem_interior_convexHull_of_no_antipodal hD hclosed hne hα hS hvC hvS
        hr_pos hcone hno_anti
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
      let tφ : ℝ := min (r / 2) (δ / 2)
      refine ⟨tφ, lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith),
        fun t ⟨ht1, ht2⟩ ↦ ⟨hδ_ball ?_, hw_notC t ht1 (ht2.trans_lt ((min_le_left _ _).trans_lt
          (by linarith)))⟩⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht1.le, hw_n, mul_one]
      exact ht2.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  -- Build the finite signed set of active `D`-pairs and minimal nonzero gap `δ_gap > 0`
  have hact_fin := activeDPairs_finite hD hS
  let Af : Finset (Plane × Plane) := hact_fin.toFinset
  let Sf : Finset Plane := hS.toFinset
  let signedPairs : Finset (Plane × Plane) := Af ∪ Af.image (fun p ↦ (-p.1, -p.2))
  let allDirs : Finset Plane := signedPairs.image Prod.fst ∪ signedPairs.image Prod.snd
  let nzGaps : Finset ℝ :=
    ((allDirs ×ˢ Sf).image fun q ↦ |det2 q.1 (q.2 - v)|).filter fun t : ℝ ↦ 0 < t
  let δ_gap : ℝ := if hne' : nzGaps.Nonempty then (nzGaps.min' hne') / 2 else 1
  have hδ_gap_pos : 0 < δ_gap := by
    dsimp only [δ_gap]
    split_ifs with hne'
    · exact half_pos (Finset.mem_filter.mp (Finset.min'_mem nzGaps hne')).2
    · exact zero_lt_one
  have hδ_gap_lt : ∀ p ∈ signedPairs, ∀ s ∈ S,
      (det2 p.1 (s - v) ≠ 0 → δ_gap < |det2 p.1 (s - v)|) ∧
      (det2 p.2 (s - v) ≠ 0 → δ_gap < |det2 p.2 (s - v)|) := by
    intro p hp s hs
    have h1 : ∀ a ∈ allDirs, det2 a (s - v) ≠ 0 → δ_gap < |det2 a (s - v)| := fun a ha hne0 ↦ by
      have hmem : |det2 a (s - v)| ∈ nzGaps := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(a, s), Finset.mem_product.mpr ⟨ha, hS.mem_toFinset.mpr hs⟩, rfl⟩,
          abs_pos.mpr hne0⟩
      have hne' : nzGaps.Nonempty := ⟨_, hmem⟩
      dsimp only [δ_gap]; simp only [hne', ↓reduceDIte]
      have hle := Finset.min'_le nzGaps _ hmem
      have hpos := (Finset.mem_filter.mp (Finset.min'_mem nzGaps hne')).2
      linarith
    exact ⟨h1 p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
      h1 p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
  -- Construct sequence `φ_k → 0⁺` and `z_k = v + s_k • planarRot φ_k u₁ ∈ convexHull ℝ S \ C`
  let φ0 : ℝ := min (min β Real.pi / 2) (Real.pi / 4)
  have hφ0_pos : 0 < φ0 := lt_min (by positivity [lt_min hβ_pos Real.pi_pos]) (by positivity)
  let φ : ℕ → ℝ := fun k ↦ φ0 / ((k : ℝ) + 1)
  have hφ_mem : ∀ k : ℕ, 0 < φ k ∧ φ k < min β Real.pi := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨by positivity, ?_⟩
    have h1 : φ k ≤ φ0 := div_le_self hφ0_pos.le hk
    have h2 : φ0 ≤ min β Real.pi / 2 := min_le_left _ _
    linarith [lt_min hβ_pos Real.pi_pos]
  have hbad_ex : ∀ k : ℕ, ∃ p ∈ signedPairs, ∃ sk ∈ Ioc 0 (δ_gap / 2),
      ∀ s ∈ S, ¬ (det2 p.1 s ≤ det2 p.1 (v + sk • EuclideanGeometry.planarRot (φ k) u₁) ∧
        det2 p.2 s ≤ det2 p.2 (v + sk • EuclideanGeometry.planarRot (φ k) u₁)) := by
    intro k
    obtain ⟨tφ, htφ_pos, _, hzk⟩ := hch_in_gap (φ k) (hφ_mem k).1 (hφ_mem k).2
    let sk : ℝ := min tφ (δ_gap / 2)
    have hsk_pos : 0 < sk := lt_min htφ_pos (by positivity)
    have hsk_mem : sk ∈ Ioc 0 (δ_gap / 2) := ⟨hsk_pos, min_le_right _ _⟩
    have ⟨hzCH, hz_notC⟩ := hzk sk ⟨hsk_pos, min_le_left _ _⟩
    rw [mem_dConvexHull_iff_staircase hD hclosed hne hα hS hSne] at hz_notC
    push Not at hz_notC
    obtain ⟨p, hp_act, hfail⟩ := hz_notC hzCH
    by_cases hok1 : ∃ s ∈ S, det2 p.1 s ≤ det2 p.1 (v + sk • EuclideanGeometry.planarRot (φ k) u₁) ∧
        det2 p.2 s ≤ det2 p.2 (v + sk • EuclideanGeometry.planarRot (φ k) u₁)
    · have hfail2 := hfail hok1
      refine ⟨(-p.1, -p.2), Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (hact_fin.mem_toFinset.mpr hp_act)), sk, hsk_mem,
        fun s hs ⟨h1, h2⟩ ↦ ?_⟩
      dsimp only at h1 h2
      rw [det2_neg_left, det2_neg_left] at h1 h2
      linarith [hfail2 s hs (by linarith)]
    · refine ⟨p, Finset.mem_union_left _ (hact_fin.mem_toFinset.mpr hp_act), sk, hsk_mem,
        fun s hs h12 ↦ hok1 ⟨s, hs, h12⟩⟩
  -- Pigeonhole on finite `signedPairs`!
  let pick : ℕ → {p : Plane × Plane // p ∈ signedPairs} := fun k ↦
    ⟨Classical.choose (hbad_ex k), (Classical.choose_spec (hbad_ex k)).1⟩
  obtain ⟨⟨⟨a₁, a₂⟩, ha_mem⟩, hinf⟩ := Finite.exists_infinite_fiber pick
  have hpair_a : IsDPair D a₁ a₂ := by
    rcases Finset.mem_union.mp ha_mem with h1 | h2
    · exact (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp h1)).1
    · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h2
      have hq' := (mem_activeDPairs_iff.mp (hact_fin.mem_toFinset.mp hq)).1
      have h1 : a₁ = -q.1 := (congrArg Prod.fst heq).symm
      have h2 : a₂ = -q.2 := (congrArg Prod.snd heq).symm
      rw [h1, h2]; exact isDPair_neg hD hq'
  have ha₁_n : ‖a₁‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair_a).1
  have ha₂_n : ‖a₂‖ = 1 := norm_eq_one_of_mem_directionSet hD (isDPair_iff.mp hpair_a).2.1
  have hdet_a : 0 < det2 a₁ a₂ := by
    rw [det2_eq_sin_ccwAngle ha₁_n ha₂_n]
    exact Real.sin_pos_of_pos_of_lt_pi (ccwAngle_pos _ _)
      ((ccwAngle_le_directionDensity hpair_a).trans_lt hα)
  have hinf_fail : ∀ N : ℕ, ∃ k ≥ N, ∃ sk ∈ Ioc 0 (δ_gap / 2),
      ∀ s ∈ S, ¬ (det2 a₁ s ≤ det2 a₁ (v + sk • EuclideanGeometry.planarRot (φ k) u₁) ∧
        det2 a₂ s ≤ det2 a₂ (v + sk • EuclideanGeometry.planarRot (φ k) u₁)) := by
    intro N
    have hinf_set : (pick ⁻¹' {⟨(a₁, a₂), ha_mem⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    obtain ⟨k, hk_fib, hk_not⟩ := hinf_set.exists_notMem_finset (Finset.range N)
    have hk_ge : N ≤ k := not_lt.mp (by simpa using hk_not)
    have hpk : pick k = ⟨(a₁, a₂), ha_mem⟩ := hk_fib
    have hval : Classical.choose (hbad_ex k) = (a₁, a₂) := congrArg Subtype.val hpk
    have hspec := (Classical.choose_spec (hbad_ex k)).2
    rw [hval] at hspec
    exact ⟨k, hk_ge, hspec⟩
  -- Deduce `(v + rightQuadrant a₁ a₂) ∩ S = ∅` and hence `(v + rightQuadrant a₁ a₂) ∩ C = ∅`
  have hquad_S : (fun y ↦ y + v) '' rightQuadrant a₁ a₂ ∩ S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro s ⟨⟨w, hw, hws⟩, hsS⟩
    have hw_eq : w = s - v := eq_sub_of_add_eq hws
    rw [hw_eq, rightQuadrant_eq_inter_rightHalfPlane hdet_a, mem_inter_iff,
      mem_rightHalfPlane_iff, mem_rightHalfPlane_iff] at hw
    obtain ⟨k, _, sk, ⟨hsk1, hsk2⟩, hfail⟩ := hinf_fail 0
    have hg := hδ_gap_lt (a₁, a₂) ha_mem s hsS
    have h1 : δ_gap < -det2 a₁ (s - v) := by
      have := hg.1 hw.1.ne; rwa [abs_of_neg hw.1] at this
    have h2 : δ_gap < -det2 a₂ (s - v) := by
      have := hg.2 hw.2.ne; rwa [abs_of_neg hw.2] at this
    have hwn : ‖EuclideanGeometry.planarRot (φ k) u₁‖ = 1 := by
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
      rw [hθ, planarRot_unitDir]; exact norm_unitDir _
    have hb1 : |det2 a₁ (sk • EuclideanGeometry.planarRot (φ k) u₁)| ≤ δ_gap / 2 := by
      have h := abs_det2_le a₁ (sk • EuclideanGeometry.planarRot (φ k) u₁)
      rw [ha₁_n, one_mul, norm_smul, Real.norm_of_nonneg hsk1.le, hwn, mul_one] at h
      exact h.trans hsk2
    have hb2 : |det2 a₂ (sk • EuclideanGeometry.planarRot (φ k) u₁)| ≤ δ_gap / 2 := by
      have h := abs_det2_le a₂ (sk • EuclideanGeometry.planarRot (φ k) u₁)
      rw [ha₂_n, one_mul, norm_smul, Real.norm_of_nonneg hsk1.le, hwn, mul_one] at h
      exact h.trans hsk2
    rw [det2_sub_right] at h1 h2
    refine hfail s hsS ⟨?_, ?_⟩
    · rw [det2_add_right]; linarith [(abs_le.mp hb1).1]
    · rw [det2_add_right]; linarith [(abs_le.mp hb2).1]
  have hquad_C : (fun y ↦ y + v) '' rightQuadrant a₁ a₂ ∩ C = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxQ, hxC⟩
    obtain ⟨s, hsQ, hsS⟩ := mem_dConvexHull_iff.mp hxC _ (mem_directionTranslates_iff'.mpr
      ⟨rightQuadrant a₁ a₂, mem_directionQuadrants_iff.mpr (Or.inr ⟨a₁, a₂, hpair_a, Or.inl rfl⟩),
        v, rfl⟩) hxQ
    exact Set.eq_empty_iff_forall_notMem.mp hquad_S s ⟨hsQ, hsS⟩
  -- Apply `forall_rightQuadrant_hit_iff` to `v + s' • u₁ ∈ C` with `s' = min (r / 2) (δ_gap / 2)`
  let s' : ℝ := min (r / 2) (δ_gap / 2)
  have hs'_pos : 0 < s' := lt_min (by positivity) (by positivity)
  have hs'_C : v + s' • u₁ ∈ C :=
    (hcone_ray u₁ s' hu₁_n hs'_pos ((min_le_left _ _).trans_lt (by linarith))).mpr hu₁C
  obtain ⟨s₁, hs₁S, hs₁_a1, hs₁_a2⟩ := (forall_rightQuadrant_hit_iff hdet_a hS).mp (fun q hxq ↦
    mem_dConvexHull_iff.mp hs'_C _ (mem_directionTranslates_iff'.mpr
      ⟨rightQuadrant a₁ a₂, mem_directionQuadrants_iff.mpr (Or.inr ⟨a₁, a₂, hpair_a, Or.inl rfl⟩),
        q, rfl⟩) hxq)
  have hbu1 : |det2 a₁ (s' • u₁)| ≤ δ_gap / 2 := by
    have h := abs_det2_le a₁ (s' • u₁)
    rw [ha₁_n, one_mul, norm_smul, Real.norm_of_nonneg hs'_pos.le, hu₁_n, mul_one] at h
    exact h.trans (min_le_right _ _)
  have hbu2 : |det2 a₂ (s' • u₁)| ≤ δ_gap / 2 := by
    have h := abs_det2_le a₂ (s' • u₁)
    rw [ha₂_n, one_mul, norm_smul, Real.norm_of_nonneg hs'_pos.le, hu₁_n, mul_one] at h
    exact h.trans (min_le_right _ _)
  rw [det2_add_right] at hs₁_a1 hs₁_a2
  have hs1_le1 : det2 a₁ (s₁ - v) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hg := (hδ_gap_lt (a₁, a₂) ha_mem s₁ hs₁S).1 hgt.ne'
    rw [abs_of_pos hgt, det2_sub_right] at hg
    linarith [(abs_le.mp hbu1).2]
  have hs1_le2 : det2 a₂ (s₁ - v) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hg := (hδ_gap_lt (a₁, a₂) ha_mem s₁ hs₁S).2 hgt.ne'
    rw [abs_of_pos hgt, det2_sub_right] at hg
    linarith [(abs_le.mp hbu2).2]
  have hnot_both_lt : ¬ (det2 a₁ (s₁ - v) < 0 ∧ det2 a₂ (s₁ - v) < 0) := by
    rintro ⟨h1, h2⟩
    refine Set.eq_empty_iff_forall_notMem.mp hquad_S s₁ ⟨⟨s₁ - v, ?_, sub_add_cancel s₁ v⟩, hs₁S⟩
    rw [rightQuadrant_eq_inter_rightHalfPlane hdet_a]
    exact ⟨mem_rightHalfPlane_iff.mpr h1, mem_rightHalfPlane_iff.mpr h2⟩
  have hnot_both_zero : ¬ (det2 a₁ (s₁ - v) = 0 ∧ det2 a₂ (s₁ - v) = 0) := by
    rintro ⟨h1, h2⟩
    have hcr := det2_plucker a₁ a₂ (s₁ - v)
    rw [h2, zero_smul, zero_add, det2_comm a₁ (s₁ - v), h1, neg_zero, zero_smul, zero_add] at hcr
    exact hvS (sub_eq_zero.mp ((smul_eq_zero.mp hcr).resolve_left hdet_a.ne') ▸ hs₁S)
  -- Helper: if `det2 a u₁ ≥ 0` and for infinitely many `k`, `det2 a (planarRot (φ k) u₁) < 0`,
  -- then `u₁ = -a`.
  have hdir_neg : ∀ a : Plane, ‖a‖ = 1 → 0 ≤ det2 a u₁ →
      (∀ N : ℕ, ∃ k ≥ N, det2 a (EuclideanGeometry.planarRot (φ k) u₁) < 0) →
      u₁ = -a := by
    intro a ha_n hge hinf_neg
    have h0 : det2 a u₁ = 0 := by
      refine le_antisymm ?_ hge
      by_contra hpos; push Not at hpos
      obtain ⟨θa, _, hθa⟩ := exists_unitDir_of_norm_eq_one ha_n
      obtain ⟨θ1, _, hθ1⟩ := exists_unitDir_of_norm_eq_one hu₁_n
      have hcont : Continuous (fun t : ℝ ↦ Real.sin (t + θ1 - θa)) :=
        Real.continuous_sin.comp ((continuous_id.add continuous_const).sub continuous_const)
      have h0_pos : 0 < Real.sin (0 + θ1 - θa) := by
        simpa [hθa, hθ1, det2_unitDir_unitDir] using hpos
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt continuous_const hcont).mem_nhds h0_pos)
      obtain ⟨N, hN⟩ := exists_nat_gt (φ0 / δ)
      obtain ⟨k, hk_ge, hk_neg⟩ := hinf_neg N
      have hφ_lt : φ k < δ := by
        dsimp only [φ]
        rw [div_lt_iff₀ (by positivity)]
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
        have h1 : φ0 < δ * N := by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hN
        nlinarith
      have hmem : φ k ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (hφ_mem k).1.le]; exact hφ_lt
      have hsin_pos : 0 < Real.sin (φ k + θ1 - θa) := hδ_ball hmem
      rw [hθa, hθ1, planarRot_unitDir, det2_unitDir_unitDir] at hk_neg
      linarith
    rcases eq_or_eq_neg_of_det2_eq_zero ha_n hu₁_n h0 with rfl | rfl
    · exfalso
      obtain ⟨k, _, hk_neg⟩ := hinf_neg 0
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one ha_n
      rw [hθ, planarRot_unitDir, det2_unitDir_unitDir, show φ k + θ - θ = φ k by ring] at hk_neg
      have hlt_pi : φ k < Real.pi := (hφ_mem k).2.trans_le (min_le_right _ _)
      linarith [Real.sin_pos_of_pos_of_lt_pi (hφ_mem k).1 hlt_pi]
    · rfl
  -- Helper: `s₁ ∈ S ∩ frontier C` whenever `s₁ + rightQuadrant a₁ a₂ ⊆ v + rightQuadrant a₁ a₂`
  have hs1_fr : s₁ ∈ S ∩ frontier C := by
    refine ⟨hs₁S, subset_closure (subset_dConvexHull D S hs₁S), fun hint ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let q₀ : Plane := a₁ + (-a₂)
    have hq0_Q : q₀ ∈ rightQuadrant a₁ a₂ := by
      rw [rightQuadrant_eq, mem_pspan_iff]
      exact ⟨1, zero_lt_one, 1, zero_lt_one, by simp [q₀]⟩
    have hq0_ne : q₀ ≠ 0 := by
      intro hz
      have h1 : det2 a₁ q₀ = 0 := by rw [hz, det2_eq]; simp
      have h2 : q₀ ∈ rightHalfPlane a₁ := ((rightQuadrant_eq_inter_rightHalfPlane hdet_a) ▸ hq0_Q).1
      rw [mem_rightHalfPlane_iff] at h2; linarith
    let ε : ℝ := (δ / 2) / ‖q₀‖
    have hε_pos : 0 < ε := div_pos (by positivity) (norm_pos_iff.mpr hq0_ne)
    have hzC : s₁ + ε • q₀ ∈ C := hδ_ball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      dsimp only [ε]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq0_ne)]; linarith)
    have hzQ : s₁ + ε • q₀ ∈ (fun y ↦ y + v) '' rightQuadrant a₁ a₂ := by
      refine ⟨(s₁ - v) + ε • q₀, ?_, by abel⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet_a, mem_inter_iff,
        mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, det2_add_right, det2_add_right,
        det2_smul_right', det2_smul_right']
      have hq_mem := (rightQuadrant_eq_inter_rightHalfPlane hdet_a) ▸ hq0_Q
      exact ⟨by nlinarith [mem_rightHalfPlane_iff.mp hq_mem.1],
        by nlinarith [mem_rightHalfPlane_iff.mp hq_mem.2]⟩
    exact Set.eq_empty_iff_forall_notMem.mp hquad_C _ ⟨hzQ, hzC⟩
  -- Split into Case A (`det2 a₂ (s₁ - v) = 0`, `det2 a₁ (s₁ - v) < 0`) vs
  -- Case B (`det2 a₁ (s₁ - v) = 0`, `det2 a₂ (s₁ - v) < 0`)
  by_cases hcaseA : det2 a₂ (s₁ - v) = 0
  · left
    have hs1_lt1 : det2 a₁ (s₁ - v) < 0 :=
      lt_of_le_of_ne hs1_le1 fun h0 ↦ hnot_both_zero ⟨h0, hcaseA⟩
    have hu1_ge : 0 ≤ det2 a₂ u₁ := by
      rw [det2_sub_right] at hcaseA
      rw [det2_smul_right'] at hs₁_a2
      nlinarith
    have hinf_neg : ∀ N : ℕ, ∃ k ≥ N, det2 a₂ (EuclideanGeometry.planarRot (φ k) u₁) < 0 := by
      intro N
      obtain ⟨k, hk_ge, sk, ⟨hsk1, hsk2⟩, hfail⟩ := hinf_fail N
      refine ⟨k, hk_ge, ?_⟩
      have hwn : ‖EuclideanGeometry.planarRot (φ k) u₁‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      have hg1 : δ_gap < -det2 a₁ (s₁ - v) := by
        have := (hδ_gap_lt (a₁, a₂) ha_mem s₁ hs₁S).1 hs1_lt1.ne
        rwa [abs_of_neg hs1_lt1] at this
      have hb1 : |det2 a₁ (sk • EuclideanGeometry.planarRot (φ k) u₁)| ≤ δ_gap / 2 := by
        have h := abs_det2_le a₁ (sk • EuclideanGeometry.planarRot (φ k) u₁)
        rw [ha₁_n, one_mul, norm_smul, Real.norm_of_nonneg hsk1.le, hwn, mul_one] at h
        exact h.trans hsk2
      have hok1 : det2 a₁ s₁ ≤ det2 a₁ (v + sk • EuclideanGeometry.planarRot (φ k) u₁) := by
        rw [det2_add_right]; rw [det2_sub_right] at hg1; linarith [(abs_le.mp hb1).1]
      have hgt2 : det2 a₂ (v + sk • EuclideanGeometry.planarRot (φ k) u₁) < det2 a₂ s₁ :=
        not_le.mp fun h2 ↦ hfail s₁ hs₁S ⟨hok1, h2⟩
      rw [det2_add_right, det2_smul_right'] at hgt2
      rw [det2_sub_right] at hcaseA
      nlinarith
    have hu1_eq : u₁ = -a₂ := hdir_neg a₂ ha₂_n hu1_ge hinf_neg
    have hlin := eq_inner_smul_of_det2_eq_zero hu₁_n (by
      rw [hu1_eq, det2_neg_left, hcaseA, neg_zero])
    let t₁ : ℝ := inner ℝ u₁ (s₁ - v)
    have ht₁_pos : 0 < t₁ := by
      have h1 : det2 a₁ (s₁ - v) = -t₁ * det2 a₁ a₂ := by
        conv_lhs => rw [hlin]
        rw [det2_smul_right', hu1_eq, det2_neg_right]
        dsimp only [t₁]; rw [hu1_eq]; ring
      nlinarith
    have hs1_eq : s₁ = v + t₁ • u₁ := by rw [← hlin]; abel
    have hu1_D : u₁ ∈ D := hu1_eq ▸ neg_mem_of_mem_directionSet hD (isDPair_iff.mp hpair_a).2.1
    have hseg := segment_subset_dConvexHull_of_dir hD hvC (subset_dConvexHull D S hs₁S) hu1_D
      ht₁_pos.le hs1_eq
    refine ⟨s₁, u₁, hs1_fr, hu₁_n, ⟨t₁, ht₁_pos, hs1_eq⟩, hseg,
      ⟨a₁, a₂, hpair_a, hdet_a, hu1_eq, hquad_C⟩, ?_⟩
    rcases lt_or_gt_of_ne hβ_ne_pi with hβ_lt | hβ_gt
    · left
      refine ⟨β, ⟨hβ_pos, hβ_lt⟩, r, hr_pos, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
      have hrot_n : ‖EuclideanGeometry.planarRot β u₁‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      exact (hcone_ray _ t hrot_n ht1 ht2).mpr hu₂C
    · right
      refine ⟨r, hr_pos, fun t ⟨ht1, ht2⟩ hmem ↦ ?_⟩
      have hneg_eq : EuclideanGeometry.planarRot Real.pi u₁ = -u₁ := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi]
      exact hgap Real.pi ⟨Real.pi_pos, hβ_gt⟩
        (hneg_eq.symm ▸ (hcone_ray (-u₁) t (by rw [norm_neg]; exact hu₁_n) ht1 ht2).mp hmem)
  · right
    have hs1_lt2 : det2 a₂ (s₁ - v) < 0 := lt_of_le_of_ne hs1_le2 hcaseA
    have hcaseB : det2 a₁ (s₁ - v) = 0 := by
      by_contra hne0
      exact hnot_both_lt ⟨lt_of_le_of_ne hs1_le1 hne0, hs1_lt2⟩
    have hu1_ge : 0 ≤ det2 a₁ u₁ := by
      rw [det2_sub_right] at hcaseB
      rw [det2_smul_right'] at hs₁_a1
      nlinarith
    have hinf_neg : ∀ N : ℕ, ∃ k ≥ N, det2 a₁ (EuclideanGeometry.planarRot (φ k) u₁) < 0 := by
      intro N
      obtain ⟨k, hk_ge, sk, ⟨hsk1, hsk2⟩, hfail⟩ := hinf_fail N
      refine ⟨k, hk_ge, ?_⟩
      have hwn : ‖EuclideanGeometry.planarRot (φ k) u₁‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
        rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      have hg2 : δ_gap < -det2 a₂ (s₁ - v) := by
        have := (hδ_gap_lt (a₁, a₂) ha_mem s₁ hs₁S).2 hs1_lt2.ne
        rwa [abs_of_neg hs1_lt2] at this
      have hb2 : |det2 a₂ (sk • EuclideanGeometry.planarRot (φ k) u₁)| ≤ δ_gap / 2 := by
        have h := abs_det2_le a₂ (sk • EuclideanGeometry.planarRot (φ k) u₁)
        rw [ha₂_n, one_mul, norm_smul, Real.norm_of_nonneg hsk1.le, hwn, mul_one] at h
        exact h.trans hsk2
      have hok2 : det2 a₂ s₁ ≤ det2 a₂ (v + sk • EuclideanGeometry.planarRot (φ k) u₁) := by
        rw [det2_add_right]; rw [det2_sub_right] at hg2; linarith [(abs_le.mp hb2).1]
      have hgt1 : det2 a₁ (v + sk • EuclideanGeometry.planarRot (φ k) u₁) < det2 a₁ s₁ :=
        not_le.mp fun h1 ↦ hfail s₁ hs₁S ⟨h1, hok2⟩
      rw [det2_add_right, det2_smul_right'] at hgt1
      rw [det2_sub_right] at hcaseB
      nlinarith
    have hu1_eq : u₁ = -a₁ := hdir_neg a₁ ha₁_n hu1_ge hinf_neg
    have hlin := eq_inner_smul_of_det2_eq_zero ha₁_n hcaseB
    let t₁ : ℝ := inner ℝ a₁ (s₁ - v)
    have ht₁_pos : 0 < t₁ := by
      have h1 : det2 a₂ (s₁ - v) = -t₁ * det2 a₁ a₂ := by
        rw [hlin, det2_smul_right', det2_comm a₁ a₂]; ring
      nlinarith
    have hs1_eq : s₁ = v + t₁ • a₁ := by rw [← hlin]; abel
    have hseg := segment_subset_dConvexHull_of_dir hD hvC (subset_dConvexHull D S hs₁S)
      (isDPair_iff.mp hpair_a).1 ht₁_pos.le hs1_eq
    -- `a₁ = -u₁` enters `C` from `v`, which rules out `β > π`!
    have hβ_lt : β < Real.pi := by
      rcases lt_or_gt_of_ne hβ_ne_pi with hlt | hgt
      · exact hlt
      · exfalso
        let t₀ : ℝ := min (r / 2) t₁
        have ht₀_pos : 0 < t₀ := lt_min (by positivity) ht₁_pos
        have ht₀_C : v + t₀ • a₁ ∈ C := hseg (by
          refine ⟨1 - t₀ / t₁, t₀ / t₁, ?_, div_nonneg ht₀_pos.le ht₁_pos.le, by ring, ?_⟩
          · have : t₀ / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr (min_le_right _ _); linarith
          · rw [hs1_eq]
            calc (1 - t₀ / t₁) • v + (t₀ / t₁) • (v + t₁ • a₁)
                = ((1 - t₀ / t₁) + t₀ / t₁) • v + ((t₀ / t₁) * t₁) • a₁ := by module
              _ = v + t₀ • a₁ := by rw [div_mul_cancel₀ _ ht₁_pos.ne',
                  show (1 - t₀ / t₁) + t₀ / t₁ = 1 by ring, one_smul])
        have ha1_C : v + (r / 2) • a₁ ∈ C :=
          (hcone_ray a₁ t₀ ha₁_n ht₀_pos ((min_le_left _ _).trans_lt (by linarith))).mp ht₀_C
        have hneg_eq : EuclideanGeometry.planarRot Real.pi u₁ = a₁ := by
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu₁_n
          rw [hθ, planarRot_unitDir, add_comm, unitDir_add_pi, ← hθ, hu1_eq, neg_neg]
        exact hgap Real.pi ⟨Real.pi_pos, hgt⟩ (hneg_eq.symm ▸ ha1_C)
    refine ⟨s₁, a₁, hs1_fr, ha₁_n, ⟨t₁, ht₁_pos, hs1_eq⟩, hseg,
      ⟨a₁, a₂, hpair_a, hdet_a, rfl, hquad_C⟩, β, ⟨hβ_pos, hβ_lt⟩, r, hr_pos,
      fun t ⟨ht1, ht2⟩ ↦ ?_⟩
    have hrot_n : ‖EuclideanGeometry.planarRot β (-a₁)‖ = 1 := by
      have hneg_n : ‖-a₁‖ = 1 := by rw [norm_neg]; exact ha₁_n
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hneg_n
      rw [hθ, planarRot_unitDir]; exact norm_unitDir _
    rw [← hu1_eq]
    exact (hcone_ray _ t (hu1_eq ▸ hrot_n) ht1 ht2).mpr hu₂C

/-- Uniqueness of the Class A vertex for a fixed `(s₁, u)`. -/
private theorem classA_unique_vertex {D S : Set Plane} {v v' s₁ u : Plane}
    (hv : IsClassA D S v s₁ u) (hv' : IsClassA D S v' s₁ u) : v = v' := by
  have hlt_contra : ∀ (v₁ v₂ : Plane), IsClassA D S v₁ s₁ u → IsClassA D S v₂ s₁ u →
      ∀ (t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ → t₂ < t₁ → s₁ = v₁ + t₁ • u → s₁ = v₂ + t₂ • u → False := by
    intro v₁ v₂ h1 h2 t₁ t₂ ht₁ ht₂ hlt hs1 hs2
    obtain ⟨_, hu_n, _, hseg1, ⟨a₁, a₂, _, hdet, hu_eq, hemp1⟩, _⟩ := h1
    obtain ⟨_, _, _, _, _, htype2⟩ := h2
    have hδ : 0 < t₁ - t₂ := by linarith
    have hv2_eq : v₂ = v₁ + (t₁ - t₂) • u := by
      have : v₁ + t₁ • u = v₂ + t₂ • u := hs1.symm.trans hs2
      calc v₂ = v₂ + t₂ • u - t₂ • u := by abel
        _ = v₁ + t₁ • u - t₂ • u := by rw [this]
        _ = v₁ + (t₁ - t₂) • u := by module
    rcases htype2 with ⟨β, ⟨hβ1, hβ2⟩, r, hr_pos, hray⟩ | ⟨r, hr_pos, hno⟩
    · let w : Plane := EuclideanGeometry.planarRot β u
      have hw_n : ‖w‖ = 1 := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [w]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
      have hdet_uw : 0 < det2 u w := by
        obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
        dsimp only [w]
        rw [hθ, planarRot_unitDir, det2_unitDir_unitDir, show β + θ - θ = β by ring]
        exact Real.sin_pos_of_pos_of_lt_pi hβ1 hβ2
      let ε : ℝ := min (r / 2) ((t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₁ w| + 1)))
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hzC : v₂ + ε • w ∈ dConvexHull D S :=
        hray ε ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩
      have hzQ : v₂ + ε • w ∈ (fun y ↦ y + v₁) '' rightQuadrant a₁ a₂ := by
        refine ⟨(t₁ - t₂) • u + ε • w, ?_, by rw [hv2_eq]; abel⟩
        rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff,
          mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, det2_add_right, det2_add_right,
          det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right']
        refine ⟨?_, ?_⟩
        · rw [hu_eq, det2_neg_right, mul_neg]
          have h1 : ε * |det2 a₁ w| ≤ (t₁ - t₂) * det2 a₁ a₂ / 2 := by
            have hle1 : ε ≤ (t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₁ w| + 1)) := min_le_right _ _
            have hpos_d : 0 < |det2 a₁ w| + 1 := by positivity
            calc ε * |det2 a₁ w| ≤ ε * (|det2 a₁ w| + 1) := by nlinarith
              _ ≤ ((t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₁ w| + 1))) * (|det2 a₁ w| + 1) :=
                mul_le_mul_of_nonneg_right hle1 hpos_d.le
              _ = (t₁ - t₂) * det2 a₁ a₂ / 2 := by field_simp [hpos_d.ne']
          have h2 : det2 a₁ w ≤ |det2 a₁ w| := le_abs_self _
          have h3 : ε * det2 a₁ w ≤ ε * |det2 a₁ w| := by nlinarith
          have hpos_m : 0 < (t₁ - t₂) * det2 a₁ a₂ := mul_pos hδ hdet
          linarith
        · rw [hu_eq, det2_neg_right, det2_self, neg_zero, mul_zero, zero_add]
          have hrew : det2 a₂ w = -det2 u w := by
            rw [show a₂ = -u by rw [hu_eq, neg_neg], det2_neg_left]
          rw [hrew]; nlinarith
      exact Set.eq_empty_iff_forall_notMem.mp hemp1 _ ⟨hzQ, hzC⟩
    · let ε : ℝ := min (r / 2) (t₁ - t₂)
      have hε_pos : 0 < ε := lt_min (by positivity) hδ
      have hzC : v₂ + ε • (-u) ∈ dConvexHull D S := hseg1 (by
        let s : ℝ := (t₁ - t₂ - ε) / t₁
        have hs0 : 0 ≤ s := div_nonneg (by have := min_le_right (r / 2) (t₁ - t₂); linarith) ht₁.le
        have hs1' : s ≤ 1 := (div_le_one ht₁).mpr (by linarith)
        refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
        rw [hs1, hv2_eq]
        calc (1 - s) • v₁ + s • (v₁ + t₁ • u)
            = ((1 - s) + s) • v₁ + (s * t₁) • u := by module
          _ = v₁ + (t₁ - t₂ - ε) • u := by
            dsimp only [s]; rw [div_mul_cancel₀ _ ht₁.ne', show (1 - s) + s = 1 by ring, one_smul]
          _ = v₁ + (t₁ - t₂) • u + ε • (-u) := by module)
      exact hno ε ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩ hzC
  have ⟨_, _, ⟨t₁, ht₁, hs1⟩, _, _, _⟩ := hv
  have ⟨_, _, ⟨t₂, ht₂, hs2⟩, _, _, _⟩ := hv'
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd (hlt_contra v' v hv' hv t₂ t₁ ht₂ ht₁ hlt hs2 hs1) id
  · have : v + t₁ • u = v' + t₁ • u := hs1.symm.trans (heq ▸ hs2)
    exact add_right_cancel this
  · exact absurd (hlt_contra v v' hv hv' t₁ t₂ ht₁ ht₂ hgt hs1 hs2) id

/-- Any two Class A directions at the same boundary point `s₁` are equal or antipodal. -/
private theorem classA_dir_eq_or_neg {D S : Set Plane} {v v' s₁ u u' : Plane}
    (hv : IsClassA D S v s₁ u) (hv' : IsClassA D S v' s₁ u') : u' = u ∨ u' = -u := by
  have hcontra : ∀ (v₁ v₂ u₁ u₂ : Plane), IsClassA D S v₁ s₁ u₁ → IsClassA D S v₂ s₁ u₂ →
      0 < det2 u₁ u₂ → False := by
    intro v₁ v₂ u₁ u₂ h1 h2 hpos
    obtain ⟨_, _, ⟨t₁, ht₁, hs1⟩, hseg1, _, _⟩ := h1
    obtain ⟨_, _, ⟨t₂, ht₂, hs2⟩, _, ⟨a₁', a₂', _, hdet', hu2_eq, hemp2⟩, _⟩ := h2
    let ε : ℝ := min (t₁ / 2) (t₂ * det2 a₁' a₂' / (2 * (|det2 a₁' u₁| + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hpC : s₁ - ε • u₁ ∈ dConvexHull D S := hseg1 (by
      refine ⟨ε / t₁, 1 - ε / t₁, div_nonneg hε_pos.le ht₁.le, ?_, by ring, ?_⟩
      · have : ε / t₁ ≤ 1 := (div_le_one ht₁).mpr ((min_le_left _ _).trans (by linarith)); linarith
      · rw [hs1]
        calc (ε / t₁) • v₁ + (1 - ε / t₁) • (v₁ + t₁ • u₁)
            = (ε / t₁ + (1 - ε / t₁)) • v₁ + ((1 - ε / t₁) * t₁) • u₁ := by module
          _ = v₁ + t₁ • u₁ - ε • u₁ := by
            have hmul : (1 - ε / t₁) * t₁ = t₁ - ε := by field_simp [ht₁.ne']
            rw [hmul, show ε / t₁ + (1 - ε / t₁) = 1 by ring, one_smul]; module)
    have hpQ : s₁ - ε • u₁ ∈ (fun y ↦ y + v₂) '' rightQuadrant a₁' a₂' := by
      refine ⟨t₂ • u₂ - ε • u₁, ?_, by rw [hs2]; abel⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet', mem_inter_iff,
        mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right,
        det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right']
      refine ⟨?_, ?_⟩
      · rw [hu2_eq, det2_neg_right, mul_neg]
        have h1 : ε * |det2 a₁' u₁| ≤ t₂ * det2 a₁' a₂' / 2 := by
          have hle1 : ε ≤ t₂ * det2 a₁' a₂' / (2 * (|det2 a₁' u₁| + 1)) := min_le_right _ _
          have hpos_d : 0 < |det2 a₁' u₁| + 1 := by positivity
          calc ε * |det2 a₁' u₁| ≤ ε * (|det2 a₁' u₁| + 1) := by nlinarith
            _ ≤ (t₂ * det2 a₁' a₂' / (2 * (|det2 a₁' u₁| + 1))) * (|det2 a₁' u₁| + 1) :=
              mul_le_mul_of_nonneg_right hle1 hpos_d.le
            _ = t₂ * det2 a₁' a₂' / 2 := by field_simp [hpos_d.ne']
        have h2 : -|det2 a₁' u₁| ≤ det2 a₁' u₁ := neg_abs_le _
        have h3 : -ε * |det2 a₁' u₁| ≤ ε * det2 a₁' u₁ := by nlinarith
        have hpos_m : 0 < t₂ * det2 a₁' a₂' := mul_pos ht₂ hdet'
        linarith
      · rw [hu2_eq, det2_neg_right, det2_self, neg_zero, mul_zero, zero_sub]
        have hrew : det2 a₂' u₁ = det2 u₁ u₂ := by
          rw [show a₂' = -u₂ by rw [hu2_eq, neg_neg], det2_neg_left, det2_comm u₁ u₂, neg_neg]
        rw [hrew]; nlinarith
    exact Set.eq_empty_iff_forall_notMem.mp hemp2 _ ⟨hpQ, hpC⟩
  have h0 : det2 u u' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra v' v u' u hv' hv (by rw [det2_comm u u']; linarith)
    · exact hcontra v v' u u' hv hv' hgt
  exact eq_or_eq_neg_of_det2_eq_zero hv.2.1 hv'.2.1 h0

/-- Uniqueness of the Class B vertex for a fixed `(s₁, d)`. -/
private theorem classB_unique_vertex {D S : Set Plane} {v v' s₁ d : Plane}
    (hv : IsClassB D S v s₁ d) (hv' : IsClassB D S v' s₁ d) : v = v' := by
  have hlt_contra : ∀ (v₁ v₂ : Plane), IsClassB D S v₁ s₁ d → IsClassB D S v₂ s₁ d →
      ∀ (t₁ t₂ : ℝ), 0 < t₁ → 0 < t₂ → t₂ < t₁ → s₁ = v₁ + t₁ • d → s₁ = v₂ + t₂ • d → False := by
    intro v₁ v₂ h1 h2 t₁ t₂ ht₁ ht₂ hlt hs1 hs2
    obtain ⟨_, hd_n, _, _, ⟨a₁, a₂, _, hdet, hd_eq, hemp1⟩, _⟩ := h1
    obtain ⟨_, _, _, _, _, ⟨β, ⟨hβ1, hβ2⟩, r, hr_pos, hray⟩⟩ := h2
    have hδ : 0 < t₁ - t₂ := by linarith
    have hv2_eq : v₂ = v₁ + (t₁ - t₂) • d := by
      have : v₁ + t₁ • d = v₂ + t₂ • d := hs1.symm.trans hs2
      calc v₂ = v₂ + t₂ • d - t₂ • d := by abel
        _ = v₁ + t₁ • d - t₂ • d := by rw [this]
        _ = v₁ + (t₁ - t₂) • d := by module
    let w : Plane := EuclideanGeometry.planarRot β (-d)
    have hdet_dw : det2 d w < 0 := by
      have hnd : ‖-d‖ = 1 := by rw [norm_neg]; exact hd_n
      obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hnd
      have hpos : 0 < det2 (-d) w := by
        dsimp only [w]
        rw [hθ, planarRot_unitDir, det2_unitDir_unitDir, show β + θ - θ = β by ring]
        exact Real.sin_pos_of_pos_of_lt_pi hβ1 hβ2
      rw [det2_neg_left] at hpos; linarith
    let ε : ℝ := min (r / 2) ((t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₂ w| + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hzC : v₂ + ε • w ∈ dConvexHull D S :=
      hray ε ⟨hε_pos, (min_le_left _ _).trans_lt (by linarith)⟩
    have hzQ : v₂ + ε • w ∈ (fun y ↦ y + v₁) '' rightQuadrant a₁ a₂ := by
      refine ⟨(t₁ - t₂) • d + ε • w, ?_, by rw [hv2_eq]; abel⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff,
        mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, det2_add_right, det2_add_right,
        det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right']
      refine ⟨?_, ?_⟩
      · rw [← hd_eq, det2_self, mul_zero, zero_add]; nlinarith
      · rw [hd_eq, det2_comm a₁ a₂, mul_neg]
        have h1 : ε * |det2 a₂ w| ≤ (t₁ - t₂) * det2 a₁ a₂ / 2 := by
          have hle1 : ε ≤ (t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₂ w| + 1)) := min_le_right _ _
          have hpos_d : 0 < |det2 a₂ w| + 1 := by positivity
          calc ε * |det2 a₂ w| ≤ ε * (|det2 a₂ w| + 1) := by nlinarith
            _ ≤ ((t₁ - t₂) * det2 a₁ a₂ / (2 * (|det2 a₂ w| + 1))) * (|det2 a₂ w| + 1) :=
              mul_le_mul_of_nonneg_right hle1 hpos_d.le
            _ = (t₁ - t₂) * det2 a₁ a₂ / 2 := by field_simp [hpos_d.ne']
        have h2 : det2 a₂ w ≤ |det2 a₂ w| := le_abs_self _
        have h3 : ε * det2 a₂ w ≤ ε * |det2 a₂ w| := by nlinarith
        have hpos_m : 0 < (t₁ - t₂) * det2 a₁ a₂ := mul_pos hδ hdet
        linarith
    exact Set.eq_empty_iff_forall_notMem.mp hemp1 _ ⟨hzQ, hzC⟩
  have ⟨_, _, ⟨t₁, ht₁, hs1⟩, _, _, _⟩ := hv
  have ⟨_, _, ⟨t₂, ht₂, hs2⟩, _, _, _⟩ := hv'
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact absurd (hlt_contra v' v hv' hv t₂ t₁ ht₂ ht₁ hlt hs2 hs1) id
  · have : v + t₁ • d = v' + t₁ • d := hs1.symm.trans (heq ▸ hs2)
    exact add_right_cancel this
  · exact absurd (hlt_contra v v' hv hv' t₁ t₂ ht₁ ht₂ hgt hs1 hs2) id

/-- Any two Class B directions at the same boundary point `s₁` are equal or antipodal. -/
private theorem classB_dir_eq_or_neg {D S : Set Plane} {v v' s₁ d d' : Plane}
    (hv : IsClassB D S v s₁ d) (hv' : IsClassB D S v' s₁ d') : d' = d ∨ d' = -d := by
  have hcontra : ∀ (v₁ v₂ d₁ d₂ : Plane), IsClassB D S v₁ s₁ d₁ → IsClassB D S v₂ s₁ d₂ →
      0 < det2 d₁ d₂ → False := by
    intro v₁ v₂ d₁ d₂ h1 h2 hpos
    obtain ⟨_, _, ⟨t₁, ht₁, hs1⟩, _, ⟨a₁, a₂, _, hdet, hd1_eq, hemp1⟩, _⟩ := h1
    obtain ⟨_, _, ⟨t₂, ht₂, hs2⟩, hseg2, _, _⟩ := h2
    let ε : ℝ := min (t₂ / 2) (t₁ * det2 a₁ a₂ / (2 * (|det2 a₂ d₂| + 1)))
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hpC : s₁ - ε • d₂ ∈ dConvexHull D S := hseg2 (by
      refine ⟨ε / t₂, 1 - ε / t₂, div_nonneg hε_pos.le ht₂.le, ?_, by ring, ?_⟩
      · have : ε / t₂ ≤ 1 := (div_le_one ht₂).mpr ((min_le_left _ _).trans (by linarith)); linarith
      · rw [hs2]
        calc (ε / t₂) • v₂ + (1 - ε / t₂) • (v₂ + t₂ • d₂)
            = (ε / t₂ + (1 - ε / t₂)) • v₂ + ((1 - ε / t₂) * t₂) • d₂ := by module
          _ = v₂ + t₂ • d₂ - ε • d₂ := by
            have hmul : (1 - ε / t₂) * t₂ = t₂ - ε := by field_simp [ht₂.ne']
            rw [hmul, show ε / t₂ + (1 - ε / t₂) = 1 by ring, one_smul]; module)
    have hpQ : s₁ - ε • d₂ ∈ (fun y ↦ y + v₁) '' rightQuadrant a₁ a₂ := by
      refine ⟨t₁ • d₁ - ε • d₂, ?_, by rw [hs1]; abel⟩
      rw [rightQuadrant_eq_inter_rightHalfPlane hdet, mem_inter_iff,
        mem_rightHalfPlane_iff, mem_rightHalfPlane_iff, det2_sub_right, det2_sub_right,
        det2_smul_right', det2_smul_right', det2_smul_right', det2_smul_right']
      refine ⟨?_, ?_⟩
      · rw [← hd1_eq, det2_self, mul_zero, zero_sub]; nlinarith
      · rw [hd1_eq, det2_comm a₁ a₂, mul_neg]
        have h1 : ε * |det2 a₂ d₂| ≤ t₁ * det2 a₁ a₂ / 2 := by
          have hle1 : ε ≤ t₁ * det2 a₁ a₂ / (2 * (|det2 a₂ d₂| + 1)) := min_le_right _ _
          have hpos_d : 0 < |det2 a₂ d₂| + 1 := by positivity
          calc ε * |det2 a₂ d₂| ≤ ε * (|det2 a₂ d₂| + 1) := by nlinarith
            _ ≤ (t₁ * det2 a₁ a₂ / (2 * (|det2 a₂ d₂| + 1))) * (|det2 a₂ d₂| + 1) :=
              mul_le_mul_of_nonneg_right hle1 hpos_d.le
            _ = t₁ * det2 a₁ a₂ / 2 := by field_simp [hpos_d.ne']
        have h2 : -|det2 a₂ d₂| ≤ det2 a₂ d₂ := neg_abs_le _
        have h3 : -ε * |det2 a₂ d₂| ≤ ε * det2 a₂ d₂ := by nlinarith
        have hpos_m : 0 < t₁ * det2 a₁ a₂ := mul_pos ht₁ hdet
        linarith
    exact Set.eq_empty_iff_forall_notMem.mp hemp1 _ ⟨hpQ, hpC⟩
  have h0 : det2 d d' = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra v' v d' d hv' hv (by rw [det2_comm d d']; linarith)
    · exact hcontra v v' d d' hv hv' hgt
  exact eq_or_eq_neg_of_det2_eq_zero hv.2.1 hv'.2.1 h0

/-- Counting helper: if a finite set `V` injects into pairs `(s, u)` with `s ∈ S'` and at most 2
directions `u` (equal or antipodal) per `s ∈ S'`, then `V.ncard ≤ 2 * S'.ncard`. -/
private theorem ncard_le_two_mul_of_antipodal_fiber {V S' : Set Plane} (hV : V.Finite)
    (hS' : S'.Finite) (fS : Plane → Plane) (fU : Plane → Plane)
    (hfS : ∀ v ∈ V, fS v ∈ S')
    (hinj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, fS v₁ = fS v₂ → fU v₁ = fU v₂ → v₁ = v₂)
    (hanti : ∀ v₁ ∈ V, ∀ v₂ ∈ V, fS v₁ = fS v₂ → fU v₂ = fU v₁ ∨ fU v₂ = -fU v₁) :
    V.ncard ≤ 2 * S'.ncard := by
  classical
  let Vf : Finset Plane := hV.toFinset
  let Sf' : Finset Plane := hS'.toFinset
  rw [Set.ncard_eq_toFinset_card V hV, Set.ncard_eq_toFinset_card S' hS']
  have hcard_eq : Vf.card = ∑ s ∈ Sf', (Vf.filter fun v ↦ fS v = s).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Vf, Sf']
      constructor
      · intro hv
        exact ⟨fS v, hS'.mem_toFinset.mpr (hfS v (hV.mem_toFinset.mp hv)), hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  rw [hcard_eq]
  calc ∑ s ∈ Sf', (Vf.filter fun v ↦ fS v = s).card
      ≤ ∑ _s ∈ Sf', 2 := Finset.sum_le_sum fun s _ ↦ ?_
    _ = 2 * Sf'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let F : Finset Plane := Vf.filter fun v ↦ fS v = s
  by_cases hFne : F.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hFne
    have hv₀V : v₀ ∈ V := hV.mem_toFinset.mp (Finset.mem_filter.mp hv₀).1
    have hv₀s : fS v₀ = s := (Finset.mem_filter.mp hv₀).2
    have hinj_F : Set.InjOn fU (F : Set Plane) := fun v₁ hv₁ v₂ hv₂ heq ↦
      hinj v₁ (hV.mem_toFinset.mp (Finset.mem_filter.mp hv₁).1)
        v₂ (hV.mem_toFinset.mp (Finset.mem_filter.mp hv₂).1)
        ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) heq
    have hsub : F.image fU ⊆ ({fU v₀, -fU v₀} : Finset Plane) := by
      intro u hu
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hu
      have hvV : v ∈ V := hV.mem_toFinset.mp (Finset.mem_filter.mp hvF).1
      have hvs : fS v = s := (Finset.mem_filter.mp hvF).2
      rcases hanti v₀ hv₀V v hvV (hv₀s.trans hvs.symm) with h1 | h2
      · simp [h1]
      · simp [h2]
    calc F.card = (F.image fU).card := (Finset.card_image_of_injOn hinj_F).symm
      _ ≤ ({fU v₀, -fU v₀} : Finset Plane).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · change F.card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; exact Nat.zero_le 2

/-- For every closed direction set `D` and every finite planar point set `S`, the boundary
`frontier (dConvexHull D S)` has Lebesgue measure zero. -/
theorem volume_frontier_dConvexHull_eq_zero {D S : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hS : S.Finite) :
    volume (frontier (dConvexHull D S)) = 0 := by
  by_cases hDne : D.Nonempty
  · by_cases hα : directionDensity D < Real.pi
    · obtain ⟨ℒ, hℒ_n, _, hℒ_C⟩ := exists_lines_dConvexHull hD hclosed hDne hα hS
      exact measure_mono_null (frontier_subset_lines_of_isDeterminedByLines hℒ_n hℒ_C)
        ((measure_biUnion_null_iff ℒ.countable_toSet).mpr
          fun l hl ↦ volume_lineOf_eq_zero (hℒ_n l hl))
    · have hα_eq : directionDensity D = Real.pi :=
        le_antisymm (directionDensity_le_pi hD) (not_lt.mp hα)
      obtain ⟨v₀, hv₀D, rfl⟩ := exists_eq_pair_of_directionDensity_eq_pi hD hα_eq
      exact (dConvexHull_pair_structure (norm_eq_one_of_mem_directionSet hD hv₀D) hS).2.2.1
  · rw [Set.not_nonempty_iff_eq_empty] at hDne
    have huniv : dConvexHull D S = Set.univ := by
      ext x; simp only [mem_univ, iff_true, mem_dConvexHull_iff]
      intro I hI _
      rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, _, _⟩
      rcases mem_directionQuadrants_iff.mp hQ with ⟨v, hv, _⟩ | ⟨v₁, _, hp, _⟩
      · rw [hDne] at hv; exact False.elim hv
      · have hv := (isDPair_iff.mp hp).1; rw [hDne] at hv; exact False.elim hv
    rw [huniv, frontier_univ, measure_empty]

/-- **Lemma 3.7** (`lemma:on:boundary`, `main.tex:845-851`):
For every closed direction set `D` and every finite planar point set `S ⊆ ℝ²`, `C = dConvexHull D S`
is a polygonal set whose geometric vertex set is finite and satisfies
`|polygonalVertices C| ≤ 5 * |S ∩ frontier C|`. -/
theorem lemma_on_boundary {D S : Set Plane} (hD : IsDirectionSet D) (hclosed : IsClosed D)
    (hS : S.Finite) :
    IsPolygonalSet (dConvexHull D S) ∧
      (polygonalVertices (dConvexHull D S)).Finite ∧
      (polygonalVertices (dConvexHull D S)).ncard ≤ 5 * (S ∩ frontier (dConvexHull D S)).ncard := by
  classical
  -- Case A: `D = ∅` (`dConvexHull ∅ S = Set.univ`, empty frontier)
  by_cases hDne : D.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hDne
    have huniv : dConvexHull D S = Set.univ := by
      ext x; simp only [mem_univ, iff_true, mem_dConvexHull_iff]
      intro I hI _
      rcases mem_directionTranslates_iff'.mp hI with ⟨Q, hQ, _, _⟩
      rcases mem_directionQuadrants_iff.mp hQ with ⟨v, hv, _⟩ | ⟨v₁, _, hp, _⟩
      · rw [hDne] at hv; exact False.elim hv
      · have hv := (isDPair_iff.mp hp).1; rw [hDne] at hv; exact False.elim hv
    have hVemp : polygonalVertices (dConvexHull D S) = ∅ := by
      ext v; simp [mem_polygonalVertices_iff, huniv]
    refine ⟨isPolygonalSet_iff.mpr ⟨∅, by simp [huniv]⟩, by simp [hVemp], by simp [hVemp]⟩
  -- Case B: `S = ∅` (`dConvexHull D ∅ = ∅`, empty frontier)
  by_cases hSne : S.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    have hemp : dConvexHull D S = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      obtain ⟨v, hv⟩ := hDne
      rw [mem_dConvexHull_iff]; push Not
      refine ⟨(fun y ↦ y + (x - EuclideanGeometry.planarRot (Real.pi / 2) v)) '' leftHalfPlane v,
        mem_directionTranslates_iff'.mpr ⟨leftHalfPlane v,
          mem_directionQuadrants_iff.mpr (Or.inl ⟨v, hv, Or.inl rfl⟩), _, rfl⟩,
        ⟨EuclideanGeometry.planarRot (Real.pi / 2) v, ?_, add_sub_cancel _ _⟩, by simp [hSne]⟩
      rw [mem_leftHalfPlane_iff]
      obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
      rw [planarRot_unitDir, det2_unitDir_unitDir]
      simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
    have hVemp : polygonalVertices (dConvexHull D S) = ∅ := by
      ext v; simp [mem_polygonalVertices_iff, hemp]
    refine ⟨isPolygonalSet_iff.mpr ⟨∅, by simp [hemp]⟩, by simp [hVemp], by simp [hVemp]⟩
  -- Case C: `directionDensity D = π` (`D = {v₀, -v₀}`)
  by_cases hα : directionDensity D < Real.pi
  swap
  · have hα_eq : directionDensity D = Real.pi :=
      le_antisymm (directionDensity_le_pi hD) (not_lt.mp hα)
    obtain ⟨v₀, hv₀D, hDeq⟩ := exists_eq_pair_of_directionDensity_eq_pi hD hα_eq
    have hv₀_n : ‖v₀‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₀D
    rw [hDeq]
    obtain ⟨hpoly, hVfin, _, hVsub⟩ := dConvexHull_pair_structure hv₀_n hS
    have hS'fin : (S ∩ frontier (dConvexHull ({v₀, -v₀} : Set Plane) S)).Finite :=
      hS.subset inter_subset_left
    exact ⟨hpoly, hVfin, (Set.ncard_le_ncard hVsub hS'fin).trans (by omega)⟩
  -- Case D: `directionDensity D < π`, `D.Nonempty`, `S.Nonempty`
  let C : Set Plane := dConvexHull D S
  obtain ⟨ℒ, hℒ_n, _, hℒ_C⟩ := exists_lines_dConvexHull hD hclosed hDne hα hS
  have hC_closed : IsClosed C := isClosed_dConvexHull hD hα S
  have hC_sub_CH : C ⊆ convexHull ℝ S := by
    have hDsub : D ⊆ allDirections := fun v hv ↦
      mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hv)
    have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hDne hDsub S
    rw [dConvexHull_allDirections_eq_closure_convexHull,
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS).isClosed.closure_eq] at h1
    exact h1
  have hC_bdd : Bornology.IsBounded C :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS).isBounded.subset hC_sub_CH
  obtain ⟨hpoly, _, hVfin, _⟩ :=
    isPolygonalSet_of_isDeterminedByLines hℒ_n hC_closed hC_bdd hℒ_C
  refine ⟨hpoly, hVfin, ?_⟩
  let S' : Set Plane := S ∩ frontier C
  have hS'fin : S'.Finite := hS.subset inter_subset_left
  let VA : Set Plane := {v ∈ polygonalVertices C \ S | ∃ s₁ u, IsClassA D S v s₁ u}
  let VB : Set Plane := {v ∈ polygonalVertices C \ S | ∃ s₁ d, IsClassB D S v s₁ d}
  have hVA_fin : VA.Finite := hVfin.subset fun _ h ↦ h.1.1
  have hVB_fin : VB.Finite := hVfin.subset fun _ h ↦ h.1.1
  have hV_cover : polygonalVertices C ⊆ S' ∪ VA ∪ VB := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact Or.inl (Or.inl ⟨hvS, (mem_polygonalVertices_iff.mp hv).1⟩)
    · rcases mem_classA_or_classB_of_vertex_sdiff hD hclosed hDne hα hS hSne hv hvS with hA | hB
      · exact Or.inl (Or.inr ⟨⟨hv, hvS⟩, hA⟩)
      · exact Or.inr ⟨⟨hv, hvS⟩, hB⟩
  have hVA_card : VA.ncard ≤ 2 * S'.ncard := by
    let fS : Plane → Plane := fun v ↦
      if h : ∃ s₁ u, IsClassA D S v s₁ u then Classical.choose h else 0
    let fU : Plane → Plane := fun v ↦
      if h : ∃ s₁ u, IsClassA D S v s₁ u then Classical.choose (Classical.choose_spec h) else 0
    have hf_spec : ∀ v ∈ VA, IsClassA D S v (fS v) (fU v) := fun v hv ↦ by
      dsimp only [fS, fU]
      simp only [hv.2, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec hv.2)
    exact ncard_le_two_mul_of_antipodal_fiber hVA_fin hS'fin fS fU
      (fun v hv ↦ (hf_spec v hv).1)
      (fun v₁ hv₁ v₂ hv₂ hS_eq hU_eq ↦
        classA_unique_vertex (hf_spec v₁ hv₁) (hS_eq ▸ hU_eq ▸ hf_spec v₂ hv₂))
      (fun v₁ hv₁ v₂ hv₂ hS_eq ↦
        classA_dir_eq_or_neg (hf_spec v₁ hv₁) (hS_eq ▸ hf_spec v₂ hv₂))
  have hVB_card : VB.ncard ≤ 2 * S'.ncard := by
    let fS : Plane → Plane := fun v ↦
      if h : ∃ s₁ d, IsClassB D S v s₁ d then Classical.choose h else 0
    let fU : Plane → Plane := fun v ↦
      if h : ∃ s₁ d, IsClassB D S v s₁ d then Classical.choose (Classical.choose_spec h) else 0
    have hf_spec : ∀ v ∈ VB, IsClassB D S v (fS v) (fU v) := fun v hv ↦ by
      dsimp only [fS, fU]
      simp only [hv.2, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec hv.2)
    exact ncard_le_two_mul_of_antipodal_fiber hVB_fin hS'fin fS fU
      (fun v hv ↦ (hf_spec v hv).1)
      (fun v₁ hv₁ v₂ hv₂ hS_eq hU_eq ↦
        classB_unique_vertex (hf_spec v₁ hv₁) (hS_eq ▸ hU_eq ▸ hf_spec v₂ hv₂))
      (fun v₁ hv₁ v₂ hv₂ hS_eq ↦
        classB_dir_eq_or_neg (hf_spec v₁ hv₁) (hS_eq ▸ hf_spec v₂ hv₂))
  calc (polygonalVertices C).ncard
      ≤ (S' ∪ VA ∪ VB).ncard := Set.ncard_le_ncard hV_cover ((hS'fin.union hVA_fin).union hVB_fin)
    _ ≤ (S' ∪ VA).ncard + VB.ncard := Set.ncard_union_le (S' ∪ VA) VB
    _ ≤ S'.ncard + VA.ncard + VB.ncard := by linarith [Set.ncard_union_le S' VA]
    _ ≤ S'.ncard + 2 * S'.ncard + 2 * S'.ncard := by linarith
    _ = 5 * S'.ncard := by ring

end Papers.arxiv_1111_5340
