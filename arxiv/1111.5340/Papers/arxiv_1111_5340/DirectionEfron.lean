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

public import Papers.arxiv_1111_5340.DirectionEfronMeas

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Efron Inequality for `D`-Convex Hulls (Lemma 3.8)

This module establishes Borel measurability of the geometric vertex count of `dConvexHull D N`
and proves **Lemma 3.8** (`main.tex:890-900`) by combining `efron_abstract_bound` (`Efron.lean`)
with **Lemma 3.7** (`lemma_on_boundary`, `DirectionBoundary.lean`).

## Main results

* `measurable_polygonalVertices_dConvexHull_ncard`: Borel measurability of the polygonal vertex
  count of `dConvexHull D (Set.range ω)`.
* `lemma_area_to_vertices_ext`: **Lemma 3.8** (`main.tex:890-900`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1111_5340

/-- For closed nonempty `D` with `directionDensity D < π`, the geometric vertex count
`ω ↦ ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)` is Borel measurable. -/
theorem measurable_polygonalVertices_dConvexHull_ncard {D : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hDne : D.Nonempty) (hα : directionDensity D < Real.pi) (n : ℕ) :
    Measurable (fun ω : Fin n → Plane ↦
      ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)) := by
  classical
  cases n with
  | zero =>
    have hconst : (fun ω : Fin 0 → Plane ↦
        ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)) = fun _ ↦ 0 := by
      funext ω
      have hemp : Set.range ω = ∅ := Set.range_eq_empty _
      have hC : dConvexHull D ∅ = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]
        obtain ⟨v, hv⟩ := hDne
        rw [mem_dConvexHull_iff]; push Not
        refine ⟨(fun y ↦ y + (x - EuclideanGeometry.planarRot (Real.pi / 2) v)) '' leftHalfPlane v,
          mem_directionTranslates_iff'.mpr ⟨leftHalfPlane v,
            mem_directionQuadrants_iff.mpr (Or.inl ⟨v, hv, Or.inl rfl⟩), _, rfl⟩,
          ⟨EuclideanGeometry.planarRot (Real.pi / 2) v, ?_, add_sub_cancel _ _⟩, by simp⟩
        rw [mem_leftHalfPlane_iff]
        obtain ⟨θ, _, rfl⟩ := exists_unitDir_of_norm_eq_one (norm_eq_one_of_mem_directionSet hD hv)
        rw [planarRot_unitDir, det2_unitDir_unitDir]
        simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
      have hpv : polygonalVertices ∅ = ∅ := by ext x; simp [mem_polygonalVertices_iff]
      simp [hemp, hC, hpv]
    rw [hconst]; exact measurable_const
  | succ m =>
    let N : ℕ := m + 1
    have : Nonempty (Fin N) := ⟨0⟩
    have : Countable (CandLineIdx D N) := countable_candLineIdx hD N
    let GraphC : Set ((Fin N → Plane) × Plane) :=
      {p | p.2 ∈ dConvexHull D (Set.range p.1)}
    have hGraphC_cl : IsClosed GraphC := isClosed_graph_dConvexHull hD hα N
    -- Candidate intersection vertices indexed by `(b, c) : CandLineIdx D N × CandLineIdx D N`
    let vtxDom : CandLineIdx D N × CandLineIdx D N → Set (Fin N → Plane) := fun bc ↦
      candLineDom bc.1 ∩ candLineDom bc.2 ∩
        {ω | det2 (candLine bc.1 ω).1 (candLine bc.2 ω).1 ≠ 0}
    let vtxVal : CandLineIdx D N × CandLineIdx D N → (Fin N → Plane) → Plane := fun bc ω ↦
      let l₁ := candLine bc.1 ω
      let l₂ := candLine bc.2 ω
      (-l₂.2 / det2 l₁.1 l₂.1) • l₁.1 + (l₁.2 / det2 l₁.1 l₂.1) • l₂.1
    have hdet_cont : Continuous (fun q : Plane × Plane ↦ det2 q.1 q.2) := by
      have heq : (fun q : Plane × Plane ↦ det2 q.1 q.2) =
          fun q ↦ q.1 0 * q.2 1 - q.1 1 * q.2 0 := by funext q; exact det2_eq q.1 q.2
      rw [heq]
      exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).sub
        (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
    have hvtxDom_open : ∀ bc, IsOpen (vtxDom bc) := fun bc ↦ by
      have h12 : IsOpen (candLineDom bc.1 ∩ candLineDom bc.2) :=
        (isOpen_candLineDom bc.1).inter (isOpen_candLineDom bc.2)
      have hcont : ContinuousOn (fun ω ↦ det2 (candLine bc.1 ω).1 (candLine bc.2 ω).1)
          (candLineDom bc.1 ∩ candLineDom bc.2) :=
        hdet_cont.comp_continuousOn
          (((continuousOn_candLine bc.1).mono inter_subset_left |>.fst).prodMk
            ((continuousOn_candLine bc.2).mono inter_subset_right |>.fst))
      exact hcont.isOpen_inter_preimage h12 isOpen_ne
    have hvtxVal_cont : ∀ bc, ContinuousOn (vtxVal bc) (vtxDom bc) := fun bc ↦ by
      have h1 : ContinuousOn (candLine bc.1) (vtxDom bc) :=
        (continuousOn_candLine bc.1).mono (inter_subset_left.trans inter_subset_left)
      have h2 : ContinuousOn (candLine bc.2) (vtxDom bc) :=
        (continuousOn_candLine bc.2).mono (inter_subset_left.trans inter_subset_right)
      have hd : ContinuousOn (fun ω ↦ det2 (candLine bc.1 ω).1 (candLine bc.2 ω).1) (vtxDom bc) :=
        hdet_cont.comp_continuousOn (h1.fst.prodMk h2.fst)
      have hne : ∀ ω ∈ vtxDom bc, det2 (candLine bc.1 ω).1 (candLine bc.2 ω).1 ≠ 0 :=
        fun _ hω ↦ hω.2
      exact ((h2.snd.neg.div hd hne).smul h1.fst).add ((h1.snd.div hd hne).smul h2.fst)
    -- Every polygonal vertex of `dConvexHull D (Set.range ω)` is `vtxVal bc ω` for some `bc`
    have hvtx_cover : ∀ (ω : Fin N → Plane) (v : Plane),
        v ∈ polygonalVertices (dConvexHull D (Set.range ω)) →
          ∃ bc, ω ∈ vtxDom bc ∧ vtxVal bc ω = v := by
      intro ω v hv
      obtain ⟨ℒ, hℒ_n, hℒ_canon, hℒ_C⟩ :=
        exists_lines_dConvexHull hD hclosed hDne hα (Set.finite_range ω)
      have hC_sub_CH : dConvexHull D (Set.range ω) ⊆ convexHull ℝ (Set.range ω) := by
        have hDsub : D ⊆ allDirections := fun u hu ↦
          mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hu)
        have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hDne hDsub
          (Set.range ω)
        rw [dConvexHull_allDirections_eq_closure_convexHull,
          (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range ω)).isClosed.closure_eq] at h1
        exact h1
      have hC_bdd :=
        (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range ω)).isBounded.subset hC_sub_CH
      have hv_arr := (isPolygonalSet_of_isDeterminedByLines hℒ_n
        (isClosed_dConvexHull hD hα _) hC_bdd hℒ_C).2.1 hv
      obtain ⟨l₁, hl₁, l₂, hl₂, hdet, hv1, hv2⟩ := mem_arrangementVertices_iff.mp hv_arr
      obtain ⟨b, hb_dom, hb_eq⟩ := exists_candLine_of_isCanonicalHullLine (hℒ_canon l₁ hl₁)
      obtain ⟨c, hc_dom, hc_eq⟩ := exists_candLine_of_isCanonicalHullLine (hℒ_canon l₂ hl₂)
      refine ⟨(b, c), ⟨⟨hb_dom, hc_dom⟩, ?_⟩, ?_⟩
      · change det2 (candLine b ω).1 (candLine c ω).1 ≠ 0
        rw [hb_eq, hc_eq]; exact hdet
      dsimp only [vtxVal]
      rw [hb_eq, hc_eq]
      have hcr := det2_plucker l₁.1 l₂.1 v
      rw [det2_comm l₁.1 v, mem_lineOf_iff.mp hv1, mem_lineOf_iff.mp hv2] at hcr
      have hlin : det2 l₁.1 l₂.1 • v = (-l₂.2) • l₁.1 + l₁.2 • l₂.1 := by
        have h1 : det2 l₁.1 l₂.1 • v + (l₂.2 • l₁.1 + (-l₁.2) • l₂.1) = 0 := by
          calc det2 l₁.1 l₂.1 • v + (l₂.2 • l₁.1 + (-l₁.2) • l₂.1)
              = l₂.2 • l₁.1 + (-l₁.2) • l₂.1 + det2 l₁.1 l₂.1 • v := by abel
            _ = 0 := hcr
        have h2 := eq_neg_of_add_eq_zero_left h1
        rw [h2, neg_add, ← neg_smul, ← neg_smul, neg_neg]
      calc (-l₂.2 / det2 l₁.1 l₂.1) • l₁.1 + (l₁.2 / det2 l₁.1 l₂.1) • l₂.1
          = (det2 l₁.1 l₂.1)⁻¹ • ((-l₂.2) • l₁.1 + l₁.2 • l₂.1) := by
              simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 l₁.1 l₂.1)⁻¹]
        _ = (det2 l₁.1 l₂.1)⁻¹ • (det2 l₁.1 l₂.1 • v) := by rw [← hlin]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    -- Step 1: For fixed `bc`, `{ω ∈ vtxDom bc | vtxVal bc ω ∈ frontier (C ω)}` is measurable
    have hfr_meas : ∀ bc, MeasurableSet
        {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
          vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω))} := by
      intro bc
      have heq : {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
            vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω))} =
          (vtxDom bc ∩ {ω | vtxVal bc ω ∈ dConvexHull D (Set.range ω)}) ∩
          ⋂ k : ℕ, ⋃ q : ℚ × ℚ,
            (vtxDom bc ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < 1 / ((k : ℝ) + 1)}) ∩
            {ω | ratPt q ∉ dConvexHull D (Set.range ω)} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
        constructor
        · rintro ⟨hdom, hfr⟩
          have hclC := isClosed_dConvexHull hD hα (Set.range ω)
          refine ⟨⟨hdom, hclC.closure_eq ▸ hfr.1⟩, fun k ↦ ?_⟩
          have hnot : ¬ Metric.ball (vtxVal bc ω) (1 / ((k : ℝ) + 1)) ⊆
              dConvexHull D (Set.range ω) := fun hsub ↦
            hfr.2 (mem_interior.mpr ⟨Metric.ball (vtxVal bc ω) (1 / ((k : ℝ) + 1)), hsub,
              Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩)
          rw [Set.not_subset] at hnot
          obtain ⟨y, hy_b, hy_not⟩ := hnot
          have hopen : IsOpen (Metric.ball (vtxVal bc ω) (1 / ((k : ℝ) + 1)) ∩
              (dConvexHull D (Set.range ω))ᶜ) := Metric.isOpen_ball.inter hclC.isOpen_compl
          obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hy_b, hy_not⟩)
          obtain ⟨q, hq_b⟩ := exists_ratPt_mem_ball y hδ_pos
          have hqm := hδ_b hq_b
          exact ⟨q, ⟨hdom, by simpa [Metric.mem_ball, dist_eq_norm] using hqm.1⟩, hqm.2⟩
        · rintro ⟨⟨hdom, hvC⟩, hall⟩
          refine ⟨hdom, subset_closure hvC, fun hint ↦ ?_⟩
          obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
          obtain ⟨q, ⟨_, hq_d⟩, hq_not⟩ := hall k
          have hlt : 1 / ((k : ℝ) + 1) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 < δ * k := by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hk
            nlinarith
          exact hq_not (hδ_b (by rw [Metric.mem_ball, dist_eq_norm]; exact hq_d.trans hlt))
      rw [heq]
      have h1 : MeasurableSet (vtxDom bc ∩ {ω | vtxVal bc ω ∈ dConvexHull D (Set.range ω)}) := by
        have hcont : ContinuousOn (fun ω ↦ (ω, vtxVal bc ω)) (vtxDom bc) :=
          continuousOn_id.prodMk (hvtxVal_cont bc)
        have hsub : vtxDom bc ∩ {ω | vtxVal bc ω ∈ dConvexHull D (Set.range ω)} =
            vtxDom bc ∩ (fun ω ↦ (ω, vtxVal bc ω)) ⁻¹' GraphC := rfl
        rw [hsub]
        have hcl_sub : IsClosed ((Subtype.val : vtxDom bc → Fin N → Plane) ⁻¹'
            ((fun ω ↦ (ω, vtxVal bc ω)) ⁻¹' GraphC)) :=
          hGraphC_cl.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
        rw [isClosed_induced_iff] at hcl_sub
        obtain ⟨F, hF_cl, hF_eq⟩ := hcl_sub
        have hEqF : vtxDom bc ∩ (fun ω ↦ (ω, vtxVal bc ω)) ⁻¹' GraphC = vtxDom bc ∩ F := by
          ext ω; constructor
          · rintro ⟨hdom, hmem⟩
            have : (⟨ω, hdom⟩ : vtxDom bc) ∈ Subtype.val ⁻¹' F := by rw [hF_eq]; exact hmem
            exact ⟨hdom, this⟩
          · rintro ⟨hdom, hmem⟩
            have : (⟨ω, hdom⟩ : vtxDom bc) ∈ Subtype.val ⁻¹'
                ((fun ω ↦ (ω, vtxVal bc ω)) ⁻¹' GraphC) := by rw [← hF_eq]; exact hmem
            exact ⟨hdom, this⟩
        rw [hEqF]
        exact (hvtxDom_open bc).measurableSet.inter hF_cl.measurableSet
      refine h1.inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_)
      have hopen_d : IsOpen (vtxDom bc ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < 1 / ((k : ℝ) + 1)}) :=
        ((continuousOn_const.sub (hvtxVal_cont bc)).norm).isOpen_inter_preimage
          (hvtxDom_open bc) isOpen_Iio
      exact hopen_d.measurableSet.inter
        (hGraphC_cl.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).measurableSet
    -- Step 2: For fixed `bc`, `{ω ∈ vtxDom bc | vtxVal bc ω ∈ frontier (C ω) ∧ flat}` is measurable
    -- is measurable via `frontier_ball_eq_diameter_iff` and compact-fiber closed projection!
    have hflat_meas : ∀ bc, MeasurableSet
        {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
          vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω)) ∧
          IsFlatBoundaryPoint (dConvexHull D (Set.range ω)) (vtxVal bc ω)} := by
      intro bc
      -- Compact-fiber projection helper: for open `W`, continuous `v, u` on `W`, and compact `K0`,
      -- `{ω ∈ W | ∃ y ∈ K0, (ω, v ω + y 0 • u ω + y 1 • planarRot (π/2) (u ω)) ∈ GraphC}` is
      -- `W ∩ F` for a closed `F`, hence measurable!
      have hproj_meas : ∀ (W : Set (Fin N → Plane)) (v u : (Fin N → Plane) → Plane)
          (K0 : Set Plane), IsOpen W → ContinuousOn v W → ContinuousOn u W → IsCompact K0 →
          MeasurableSet (W ∩ {ω | ∃ y ∈ K0,
            (ω, v ω + y 0 • u ω + y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (u ω)) ∈
              GraphC}) := by
        intro W v u K0 hW hv hu hK0
        have : CompactSpace K0 := isCompact_iff_compactSpace.mp hK0
        let Φ : W × K0 → (Fin N → Plane) × Plane := fun q ↦
          (q.1.1, v q.1.1 + q.2.1 0 • u q.1.1 +
            q.2.1 1 • EuclideanGeometry.planarRot (Real.pi / 2) (u q.1.1))
        have hΦ_cont : Continuous Φ := by
          have hv' : Continuous (fun q : W × K0 ↦ v q.1.1) :=
            (continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_fst
          have hu' : Continuous (fun q : W × K0 ↦ u q.1.1) :=
            (continuousOn_iff_continuous_domRestrict.mp hu).comp continuous_fst
          have hy0 : Continuous (fun q : W × K0 ↦ q.2.1 0) :=
            (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
          have hy1 : Continuous (fun q : W × K0 ↦ q.2.1 1) :=
            (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)
          exact (continuous_subtype_val.comp continuous_fst).prodMk
            ((hv'.add (hy0.smul hu')).add
              (hy1.smul ((EuclideanGeometry.planarRot (Real.pi / 2)).continuous.comp hu')))
        have hcl_prod : IsClosed (Φ ⁻¹' GraphC) := hGraphC_cl.preimage hΦ_cont
        have hcl_W : IsClosed (Prod.fst '' (Φ ⁻¹' GraphC)) :=
          isClosedMap_fst_of_compactSpace _ hcl_prod
        rw [isClosed_induced_iff] at hcl_W
        obtain ⟨F, hF_cl, hF_eq⟩ := hcl_W
        have hEqF : W ∩ {ω | ∃ y ∈ K0,
            (ω, v ω + y 0 • u ω + y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (u ω)) ∈
              GraphC} = W ∩ F := by
          ext ω; constructor
          · rintro ⟨hωW, y, hyK, hmem⟩
            have h1 : (⟨ω, hωW⟩ : W) ∈ Prod.fst '' (Φ ⁻¹' GraphC) :=
              ⟨(⟨ω, hωW⟩, ⟨y, hyK⟩), hmem, rfl⟩
            rw [← hF_eq] at h1; exact ⟨hωW, h1⟩
          · rintro ⟨hωW, hωF⟩
            have h1 : (⟨ω, hωW⟩ : W) ∈ Prod.fst '' (Φ ⁻¹' GraphC) := by rw [← hF_eq]; exact hωF
            obtain ⟨⟨ω', ⟨y, hyK⟩⟩, hmem, hfst⟩ := h1
            have hωeq : ω' = ⟨ω, hωW⟩ := hfst
            subst hωeq
            exact ⟨hωW, y, hyK, hmem⟩
        rw [hEqF]
        exact hW.measurableSet.inter hF_cl.measurableSet
      -- Characterize `IsFlatBoundaryPoint` using countable `m : ℕ` (`r = 1 / (m + 1)`) and
      -- countable `a : CandLineIdx D N` (`u = candLineDir a ω`)
      have heq_flat : {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
            vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω)) ∧
            IsFlatBoundaryPoint (dConvexHull D (Set.range ω)) (vtxVal bc ω)} =
          {ω | ω ∈ vtxDom bc ∧ vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω))} ∩
          ⋃ (k : ℕ) (a : CandLineIdx D N),
            let W := vtxDom bc ∩ candLineDom a
            let r : ℝ := 1 / ((k : ℝ) + 1)
            let Hp := fun ω ↦ Metric.ball (vtxVal bc ω) r ∩
              {z : Plane | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}
            let Hn := fun ω ↦ Metric.ball (vtxVal bc ω) r ∩
              {z : Plane | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}
            let J := fun ω ↦ {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω}
            {ω ∈ W |
              (Hp ω ⊆ dConvexHull D (Set.range ω) ∨ Hp ω ∩ dConvexHull D (Set.range ω) = ∅) ∧
              (Hn ω ⊆ dConvexHull D (Set.range ω) ∨ Hn ω ∩ dConvexHull D (Set.range ω) = ∅) ∧
              ¬ (Hp ω ⊆ dConvexHull D (Set.range ω) ∧ Hn ω ⊆ dConvexHull D (Set.range ω)) ∧
              J ω ⊆ dConvexHull D (Set.range ω)} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨hdom, hfr, hflat⟩
          refine ⟨⟨hdom, hfr⟩, ?_⟩
          obtain ⟨_, ε, hε_pos, u, hu_n, hseg_eq⟩ := isFlatBoundaryPoint_iff.mp hflat
          obtain ⟨ℒ, hℒ_n, hℒ_canon, hℒ_C⟩ :=
            exists_lines_dConvexHull hD hclosed hDne hα (Set.finite_range ω)
          obtain ⟨rc, hrc_pos, hoff, _⟩ := local_cone_of_isDeterminedByLines hℒ_n hℒ_C (vtxVal bc ω)
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / min ε rc)
          have hr_lt : 1 / ((k : ℝ) + 1) < min ε rc := by
            have hmin_pos : 0 < min ε rc := lt_min hε_pos hrc_pos
            rw [div_lt_iff₀ (by positivity)]
            have h1 : 1 < min ε rc * k := by rwa [div_lt_iff₀ hmin_pos, mul_comm] at hk
            nlinarith
          let r : ℝ := 1 / ((k : ℝ) + 1)
          have hr_pos : 0 < r := by positivity
          have hr_lt_ε : r < ε := hr_lt.trans_le (min_le_left _ _)
          have hr_lt_rc : r < rc := hr_lt.trans_le (min_le_right _ _)
          -- Pick a point `p = v + (r / 2) • u` on `frontier C ∩ B(v, rc)` to find `l ∈ ℒ`
          have hp_fr : vtxVal bc ω + (r / 2) • u ∈ frontier (dConvexHull D (Set.range ω)) := by
            have hp_mem : vtxVal bc ω + (r / 2) • u ∈
                frontier (dConvexHull D (Set.range ω)) ∩ Metric.ball (vtxVal bc ω) ε := by
              rw [hseg_eq]; exact ⟨r / 2, ⟨by linarith, by linarith⟩, rfl⟩
            exact hp_mem.1
          have hmem_u := frontier_subset_lines_of_isDeterminedByLines hℒ_n hℒ_C hp_fr
          simp only [mem_iUnion] at hmem_u
          obtain ⟨l, hl, hp_l⟩ := hmem_u
          have hv_l : det2 l.1 (vtxVal bc ω) = l.2 := by
            by_contra hne
            have hp_ball_rc : vtxVal bc ω + (r / 2) • u ∈ Metric.ball (vtxVal bc ω) rc := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg (by positivity), hu_n, mul_one]; linarith
            exact (hoff l hl hne _ hp_ball_rc).2 (mem_lineOf_iff.mp hp_l)
          have hdet_lu : det2 l.1 u = 0 := by
            have h1 : det2 l.1 (vtxVal bc ω + (r / 2) • u) = l.2 := mem_lineOf_iff.mp hp_l
            rw [det2_add_right, hv_l, det2_smul_right'] at h1
            have : (r / 2) * det2 l.1 u = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (by positivity)
          obtain ⟨a, ha_dom, ha_eq⟩ := exists_candLine_of_isCanonicalHullLine (hℒ_canon l hl)
          have hdir_eq : candLineDir a ω = l.1 := by
            rw [← candLine_fst a ω, ha_eq]
          have hu_pm : u = candLineDir a ω ∨ u = -candLineDir a ω := by
            rw [hdir_eq]; exact eq_or_eq_neg_of_det2_eq_zero (hℒ_n l hl) hu_n hdet_lu
          have hball_r : frontier (dConvexHull D (Set.range ω)) ∩ Metric.ball (vtxVal bc ω) r =
              {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω} := by
            ext p; constructor
            · rintro ⟨hp1, hp2⟩
              have hp_eps : p ∈ frontier (dConvexHull D (Set.range ω)) ∩
                  Metric.ball (vtxVal bc ω) ε := ⟨hp1, Metric.ball_subset_ball hr_lt_ε.le hp2⟩
              rw [hseg_eq] at hp_eps
              obtain ⟨t, _, rfl⟩ := hp_eps
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                hu_n, mul_one] at hp2
              have ht := abs_lt.mp hp2
              rcases hu_pm with h1 | h1
              · exact ⟨t, ht, by rw [h1]⟩
              · exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [h1, smul_neg, neg_smul]⟩
            · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
              have hp_in : vtxVal bc ω + t • candLineDir a ω ∈
                  frontier (dConvexHull D (Set.range ω)) ∩ Metric.ball (vtxVal bc ω) ε := by
                rw [hseg_eq]
                rcases hu_pm with h1 | h1
                · exact ⟨t, ⟨by linarith, by linarith⟩, by rw [h1]⟩
                · exact ⟨-t, ⟨by linarith, by linarith⟩, by rw [h1, smul_neg, neg_smul, neg_neg]⟩
              refine ⟨hp_in.1, ?_⟩
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                norm_candLineDir hD a ha_dom, mul_one]
              exact abs_lt.mpr ⟨ht1, ht2⟩
          refine ⟨k, a, ⟨hdom, ha_dom⟩, ?_⟩
          exact (frontier_ball_eq_diameter_iff (isClosed_dConvexHull hD hα _) hfr
            (norm_candLineDir hD a ha_dom) hr_pos).mp hball_r
        · rintro ⟨⟨hdom, hfr⟩, k, a, ⟨_, ha_dom⟩, hcond⟩
          have hr_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
          have hball_r := (frontier_ball_eq_diameter_iff (isClosed_dConvexHull hD hα _) hfr
            (norm_candLineDir hD a ha_dom) hr_pos).mpr hcond
          exact ⟨hdom, hfr, isFlatBoundaryPoint_iff.mpr
            ⟨hfr, 1 / ((k : ℝ) + 1), hr_pos, candLineDir a ω,
              norm_candLineDir hD a ha_dom, hball_r⟩⟩
      rw [heq_flat]
      refine (hfr_meas bc).inter (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦ ?_)
      let W : Set (Fin N → Plane) := vtxDom bc ∩ candLineDom a
      let r : ℝ := 1 / ((k : ℝ) + 1)
      have hW_open : IsOpen W := (hvtxDom_open bc).inter (isOpen_candLineDom a)
      have hv_cont : ContinuousOn (vtxVal bc) W := (hvtxVal_cont bc).mono inter_subset_left
      have hu_cont : ContinuousOn (candLineDir a) W :=
        (continuousOn_candLineDir a).mono inter_subset_right
      -- Measurability of `W ∩ {ω | Hp ω ⊆ C ω}` via countable `ℚ × ℚ`
      have hHp_sub_meas : MeasurableSet (W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
            {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)} ⊆
              dConvexHull D (Set.range ω)}) := by
        have hEq : W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
              {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)} ⊆
                dConvexHull D (Set.range ω)} =
            W ∩ ⋂ q : ℚ × ℚ,
              ({ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
                  0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)}ᶜ ∪
               {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) := by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
          constructor
          · rintro ⟨hW, hsub⟩
            refine ⟨hW, fun q ↦ ?_⟩
            by_cases hq : ‖ratPt q - vtxVal bc ω‖ < r ∧
                0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)
            · exact Or.inr (hsub ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq.1, hq.2⟩)
            · exact Or.inl hq
          · rintro ⟨hW, hall⟩
            refine ⟨hW, fun z ⟨hz_b, hz_pos⟩ ↦ ?_⟩
            have hopen : IsOpen (Metric.ball (vtxVal bc ω) r ∩
                {z : Plane | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}) :=
              Metric.isOpen_ball.inter (isOpen_lt continuous_const
                ((continuous_det2_right _).comp (continuous_id.sub continuous_const)))
            have hclC := isClosed_dConvexHull hD hα (Set.range ω)
            by_contra hz_not
            obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.mem_nhds_iff.mp
              ((hopen.inter hclC.isOpen_compl).mem_nhds ⟨⟨hz_b, hz_pos⟩, hz_not⟩)
            obtain ⟨q, hq_b⟩ := exists_ratPt_mem_ball z hδ_pos
            have hqm := hδ_b hq_b
            rcases hall q with hno | hC
            · exact hno ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hqm.1.1, hqm.1.2⟩
            · exact hqm.2 hC
        rw [hEq, Set.inter_iInter]
        refine MeasurableSet.iInter fun q ↦ ?_
        have hopen_q : IsOpen (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
            0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)}) := by
          have h1 : IsOpen (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r}) :=
            ((continuousOn_const.sub hv_cont).norm).isOpen_inter_preimage hW_open isOpen_Iio
          have h2 : IsOpen (W ∩ {ω | 0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)}) :=
            (hdet_cont.comp_continuousOn
              (hu_cont.prodMk (continuousOn_const.sub hv_cont))).isOpen_inter_preimage hW_open
              isOpen_Ioi
          have : W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)} =
              (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r}) ∩
              (W ∩ {ω | 0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)}) := by
            ext ω; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
          rw [this]; exact h1.inter h2
        have hrew : W ∩ ({ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)}ᶜ ∪
              {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) =
            (W \ (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              0 < det2 (candLineDir a ω) (ratPt q - vtxVal bc ω)})) ∪
            (W ∩ {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) := by
          ext ω
          simp only [mem_inter_iff, mem_union, mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq]
          tauto
        rw [hrew]
        exact (hW_open.measurableSet.diff hopen_q.measurableSet).union
          (hW_open.measurableSet.inter
            (hGraphC_cl.preimage (continuous_id.prodMk continuous_const)).measurableSet)
      -- Measurability of `W ∩ {ω | Hn ω ⊆ C ω}` via countable `ℚ × ℚ`
      have hHn_sub_meas : MeasurableSet (W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
            {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0} ⊆
              dConvexHull D (Set.range ω)}) := by
        have hEq : W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
              {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0} ⊆
                dConvexHull D (Set.range ω)} =
            W ∩ ⋂ q : ℚ × ℚ,
              ({ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
                  det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0}ᶜ ∪
               {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) := by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
          constructor
          · rintro ⟨hW, hsub⟩
            refine ⟨hW, fun q ↦ ?_⟩
            by_cases hq : ‖ratPt q - vtxVal bc ω‖ < r ∧
                det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0
            · exact Or.inr (hsub ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq.1, hq.2⟩)
            · exact Or.inl hq
          · rintro ⟨hW, hall⟩
            refine ⟨hW, fun z ⟨hz_b, hz_neg⟩ ↦ ?_⟩
            have hopen : IsOpen (Metric.ball (vtxVal bc ω) r ∩
                {z : Plane | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}) :=
              Metric.isOpen_ball.inter (isOpen_lt
                ((continuous_det2_right _).comp (continuous_id.sub continuous_const))
                continuous_const)
            have hclC := isClosed_dConvexHull hD hα (Set.range ω)
            by_contra hz_not
            obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.mem_nhds_iff.mp
              ((hopen.inter hclC.isOpen_compl).mem_nhds ⟨⟨hz_b, hz_neg⟩, hz_not⟩)
            obtain ⟨q, hq_b⟩ := exists_ratPt_mem_ball z hδ_pos
            have hqm := hδ_b hq_b
            rcases hall q with hno | hC
            · exact hno ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hqm.1.1, hqm.1.2⟩
            · exact hqm.2 hC
        rw [hEq, Set.inter_iInter]
        refine MeasurableSet.iInter fun q ↦ ?_
        have hopen_q : IsOpen (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
            det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0}) := by
          have h1 : IsOpen (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r}) :=
            ((continuousOn_const.sub hv_cont).norm).isOpen_inter_preimage hW_open isOpen_Iio
          have h2 : IsOpen (W ∩ {ω | det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0}) :=
            (hdet_cont.comp_continuousOn
              (hu_cont.prodMk (continuousOn_const.sub hv_cont))).isOpen_inter_preimage hW_open
              isOpen_Iio
          have : W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0} =
              (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r}) ∩
              (W ∩ {ω | det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0}) := by
            ext ω; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
          rw [this]; exact h1.inter h2
        have hrew : W ∩ ({ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0}ᶜ ∪
              {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) =
            (W \ (W ∩ {ω | ‖ratPt q - vtxVal bc ω‖ < r ∧
              det2 (candLineDir a ω) (ratPt q - vtxVal bc ω) < 0})) ∪
            (W ∩ {ω | ratPt q ∈ dConvexHull D (Set.range ω)}) := by
          ext ω
          simp only [mem_inter_iff, mem_union, mem_compl_iff, Set.mem_sdiff, mem_ofPred_eq]
          tauto
        rw [hrew]
        exact (hW_open.measurableSet.diff hopen_q.measurableSet).union
          (hW_open.measurableSet.inter
            (hGraphC_cl.preimage (continuous_id.prodMk continuous_const)).measurableSet)
      -- Measurability of `W ∩ {ω | Hp ω ∩ C ω = ∅}` and `W ∩ {ω | Hn ω ∩ C ω = ∅}` via `hproj_meas`
      have hframe : ∀ (u z : Plane), ‖u‖ = 1 →
          let up := EuclideanGeometry.planarRot (Real.pi / 2) u
          z = (inner ℝ u z) • u + (det2 u z) • up ∧
            ‖WithLp.toLp 2 ![inner ℝ u z, det2 u z]‖ = ‖z‖ := by
        intro u z hu
        let up : Plane := EuclideanGeometry.planarRot (Real.pi / 2) u
        have hup_n : ‖up‖ = 1 := by
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
          dsimp only [up]; rw [hθ, planarRot_unitDir]; exact norm_unitDir _
        have hdet_up : det2 u up = 1 := by
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
          dsimp only [up]; rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
          simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
        have hinn_up : inner ℝ u up = 0 := by
          obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu
          dsimp only [up]
          rw [hθ, planarRot_unitDir, PiLp.inner_apply, Fin.sum_univ_two]
          simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add]; ring
        have h0 : det2 u (z - (det2 u z) • up) = 0 := by
          rw [det2_sub_right, det2_smul_right', hdet_up, mul_one, sub_self]
        have h1 := eq_inner_smul_of_det2_eq_zero hu h0
        rw [inner_sub_right, inner_smul_right, hinn_up, mul_zero, sub_zero] at h1
        have hdecomp : z = (inner ℝ u z) • u + (det2 u z) • up := by rw [← h1]; abel
        refine ⟨hdecomp, ?_⟩
        have hsq : ‖WithLp.toLp 2 ![inner ℝ u z, det2 u z]‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change ‖inner ℝ u z‖ ^ 2 + ‖det2 u z‖ ^ 2 = ‖z‖ ^ 2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          conv_rhs => rw [hdecomp]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hu, hup_n, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
            hinn_up]
          simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![inner ℝ u z, det2 u z]), norm_nonneg z]
      have hHp_emp_meas : MeasurableSet (W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
            {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}) ∩
              dConvexHull D (Set.range ω) = ∅}) := by
        let Kpos : ℕ → Set Plane := fun j ↦
          Metric.closedBall (0 : Plane) (r - 1 / ((j : ℝ) + 1)) ∩
            {y : Plane | 1 / ((j : ℝ) + 1) ≤ y 1}
        have hKpos_comp : ∀ j, IsCompact (Kpos j) := fun j ↦
          (isCompact_closedBall (0 : Plane) _).inter_right
            (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))
        have hEq : W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
              {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}) ∩
                dConvexHull D (Set.range ω) = ∅} =
            W \ ⋃ j : ℕ, (W ∩ {ω | ∃ y ∈ Kpos j,
              (ω, vtxVal bc ω + y 0 • candLineDir a ω +
                y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) ∈ GraphC}) := by
          ext ω
          simp only [mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_and]
          constructor
          · rintro ⟨hW, hemp⟩
            refine ⟨hW, fun j _ y ⟨hy_b, hy_1⟩ hmem ↦ ?_⟩
            have hu_n := norm_candLineDir hD a hW.2
            have hup_n : ‖EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)‖ = 1 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir]; exact norm_unitDir _
            have hdet_up : det2 (candLineDir a ω)
                (EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) = 1 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
              simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
            have hinn_up : inner ℝ (candLineDir a ω)
                (EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) = 0 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir, PiLp.inner_apply, Fin.sum_univ_two]
              simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add]; ring
            let z : Plane := vtxVal bc ω + y 0 • candLineDir a ω +
              y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)
            have hz_norm : ‖z - vtxVal bc ω‖ = ‖y‖ := by
              have hsq : ‖z - vtxVal bc ω‖ ^ 2 = ‖y‖ ^ 2 := by
                have hdiff : z - vtxVal bc ω = y 0 • candLineDir a ω +
                    y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) := by
                  dsimp only [z]; abel
                rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
                  Real.norm_eq_abs, hu_n, hup_n, mul_one, mul_one, sq_abs, sq_abs,
                  inner_smul_left, inner_smul_right, hinn_up, EuclideanSpace.norm_sq_eq,
                  Fin.sum_univ_two]
                simp [Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (z - vtxVal bc ω), norm_nonneg y]
            have hz_ball : z ∈ Metric.ball (vtxVal bc ω) r := by
              rw [Metric.mem_ball, dist_eq_norm, hz_norm]
              rw [Metric.mem_closedBall, dist_zero_right] at hy_b
              have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
              linarith
            have hz_pos : 0 < det2 (candLineDir a ω) (z - vtxVal bc ω) := by
              have hdiff : z - vtxVal bc ω = y 0 • candLineDir a ω +
                  y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) := by
                dsimp only [z]; abel
              rw [hdiff, det2_add_right, det2_smul_right', det2_self, mul_zero, zero_add,
                det2_smul_right', hdet_up, mul_one]
              exact lt_of_lt_of_le (by positivity) hy_1
            exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨⟨hz_ball, hz_pos⟩, hmem⟩
          · rintro ⟨hW, hno⟩
            refine ⟨hW, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hz_b, hz_pos⟩, hzC⟩ ↦ ?_⟩
            rw [Metric.mem_ball, dist_eq_norm] at hz_b
            have hmin_pos : 0 < min (r - ‖z - vtxVal bc ω‖)
                (det2 (candLineDir a ω) (z - vtxVal bc ω)) :=
              lt_min (by linarith) hz_pos
            obtain ⟨j, hj⟩ := exists_nat_gt (1 / min (r - ‖z - vtxVal bc ω‖)
              (det2 (candLineDir a ω) (z - vtxVal bc ω)))
            have hinv_lt : 1 / ((j : ℝ) + 1) < min (r - ‖z - vtxVal bc ω‖)
                (det2 (candLineDir a ω) (z - vtxVal bc ω)) := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : 1 < min (r - ‖z - vtxVal bc ω‖)
                  (det2 (candLineDir a ω) (z - vtxVal bc ω)) * j := by
                rwa [div_lt_iff₀ hmin_pos, mul_comm] at hj
              nlinarith
            have hfr' := hframe (candLineDir a ω) (z - vtxVal bc ω) (norm_candLineDir hD a hW.2)
            let y : Plane := WithLp.toLp 2 ![inner ℝ (candLineDir a ω) (z - vtxVal bc ω),
              det2 (candLineDir a ω) (z - vtxVal bc ω)]
            refine hno j hW y ⟨?_, ?_⟩ ?_
            · rw [Metric.mem_closedBall, dist_zero_right, hfr'.2]
              linarith [hinv_lt.trans_le (min_le_left _ _)]
            · change 1 / ((j : ℝ) + 1) ≤ det2 (candLineDir a ω) (z - vtxVal bc ω)
              exact (hinv_lt.trans_le (min_le_right _ _)).le
            · have hz_eq : vtxVal bc ω + y 0 • candLineDir a ω +
                  y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) = z := by
                have hy0 : y 0 = inner ℝ (candLineDir a ω) (z - vtxVal bc ω) := rfl
                have hy1 : y 1 = det2 (candLineDir a ω) (z - vtxVal bc ω) := rfl
                rw [hy0, hy1, add_assoc, ← hfr'.1]; abel
              rw [hz_eq]; exact hzC
        rw [hEq]
        exact hW_open.measurableSet.diff
          (MeasurableSet.iUnion fun j ↦ hproj_meas W (vtxVal bc) (candLineDir a) (Kpos j)
            hW_open hv_cont hu_cont (hKpos_comp j))
      have hHn_emp_meas : MeasurableSet (W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
            {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}) ∩
              dConvexHull D (Set.range ω) = ∅}) := by
        let Kneg : ℕ → Set Plane := fun j ↦
          Metric.closedBall (0 : Plane) (r - 1 / ((j : ℝ) + 1)) ∩
            {y : Plane | y 1 ≤ -(1 / ((j : ℝ) + 1))}
        have hKneg_comp : ∀ j, IsCompact (Kneg j) := fun j ↦
          (isCompact_closedBall (0 : Plane) _).inter_right
            (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
        have hEq : W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
              {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}) ∩
                dConvexHull D (Set.range ω) = ∅} =
            W \ ⋃ j : ℕ, (W ∩ {ω | ∃ y ∈ Kneg j,
              (ω, vtxVal bc ω + y 0 • candLineDir a ω +
                y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) ∈ GraphC}) := by
          ext ω
          simp only [mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_and]
          constructor
          · rintro ⟨hW, hemp⟩
            refine ⟨hW, fun j _ y ⟨hy_b, hy_1⟩ hmem ↦ ?_⟩
            have hu_n := norm_candLineDir hD a hW.2
            have hup_n : ‖EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)‖ = 1 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir]; exact norm_unitDir _
            have hdet_up : det2 (candLineDir a ω)
                (EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) = 1 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir, det2_unitDir_unitDir]
              simp [show Real.pi / 2 + θ - θ = Real.pi / 2 by ring]
            have hinn_up : inner ℝ (candLineDir a ω)
                (EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)) = 0 := by
              obtain ⟨θ, _, hθ⟩ := exists_unitDir_of_norm_eq_one hu_n
              rw [hθ, planarRot_unitDir, PiLp.inner_apply, Fin.sum_univ_two]
              simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_add, Real.sin_add]; ring
            let z : Plane := vtxVal bc ω + y 0 • candLineDir a ω +
              y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω)
            have hz_norm : ‖z - vtxVal bc ω‖ = ‖y‖ := by
              have hsq : ‖z - vtxVal bc ω‖ ^ 2 = ‖y‖ ^ 2 := by
                have hdiff : z - vtxVal bc ω = y 0 • candLineDir a ω +
                    y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) := by
                  dsimp only [z]; abel
                rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
                  Real.norm_eq_abs, hu_n, hup_n, mul_one, mul_one, sq_abs, sq_abs,
                  inner_smul_left, inner_smul_right, hinn_up, EuclideanSpace.norm_sq_eq,
                  Fin.sum_univ_two]
                simp [Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg (z - vtxVal bc ω), norm_nonneg y]
            have hz_ball : z ∈ Metric.ball (vtxVal bc ω) r := by
              rw [Metric.mem_ball, dist_eq_norm, hz_norm]
              rw [Metric.mem_closedBall, dist_zero_right] at hy_b
              have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
              linarith
            have hz_neg : det2 (candLineDir a ω) (z - vtxVal bc ω) < 0 := by
              have hdiff : z - vtxVal bc ω = y 0 • candLineDir a ω +
                  y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) := by
                dsimp only [z]; abel
              rw [hdiff, det2_add_right, det2_smul_right', det2_self, mul_zero, zero_add,
                det2_smul_right', hdet_up, mul_one]
              have hy1' : y 1 ≤ -(1 / ((j : ℝ) + 1)) := hy_1
              have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
              linarith
            exact Set.eq_empty_iff_forall_notMem.mp hemp z ⟨⟨hz_ball, hz_neg⟩, hmem⟩
          · rintro ⟨hW, hno⟩
            refine ⟨hW, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hz_b, hz_neg⟩, hzC⟩ ↦ ?_⟩
            rw [Metric.mem_ball, dist_eq_norm] at hz_b
            change det2 (candLineDir a ω) (z - vtxVal bc ω) < 0 at hz_neg
            have hmin_pos : 0 < min (r - ‖z - vtxVal bc ω‖)
                (-det2 (candLineDir a ω) (z - vtxVal bc ω)) :=
              lt_min (by linarith) (by linarith)
            obtain ⟨j, hj⟩ := exists_nat_gt (1 / min (r - ‖z - vtxVal bc ω‖)
              (-det2 (candLineDir a ω) (z - vtxVal bc ω)))
            have hinv_lt : 1 / ((j : ℝ) + 1) < min (r - ‖z - vtxVal bc ω‖)
                (-det2 (candLineDir a ω) (z - vtxVal bc ω)) := by
              rw [div_lt_iff₀ (by positivity)]
              have h1 : 1 < min (r - ‖z - vtxVal bc ω‖)
                  (-det2 (candLineDir a ω) (z - vtxVal bc ω)) * j := by
                rwa [div_lt_iff₀ hmin_pos, mul_comm] at hj
              nlinarith
            have hfr' := hframe (candLineDir a ω) (z - vtxVal bc ω) (norm_candLineDir hD a hW.2)
            let y : Plane := WithLp.toLp 2 ![inner ℝ (candLineDir a ω) (z - vtxVal bc ω),
              det2 (candLineDir a ω) (z - vtxVal bc ω)]
            refine hno j hW y ⟨?_, ?_⟩ ?_
            · rw [Metric.mem_closedBall, dist_zero_right, hfr'.2]
              linarith [hinv_lt.trans_le (min_le_left _ _)]
            · change det2 (candLineDir a ω) (z - vtxVal bc ω) ≤ -(1 / ((j : ℝ) + 1))
              linarith [hinv_lt.trans_le (min_le_right _ _)]
            · have hz_eq : vtxVal bc ω + y 0 • candLineDir a ω +
                  y 1 • EuclideanGeometry.planarRot (Real.pi / 2) (candLineDir a ω) = z := by
                have hy0 : y 0 = inner ℝ (candLineDir a ω) (z - vtxVal bc ω) := rfl
                have hy1 : y 1 = det2 (candLineDir a ω) (z - vtxVal bc ω) := rfl
                rw [hy0, hy1, add_assoc, ← hfr'.1]; abel
              rw [hz_eq]; exact hzC
        rw [hEq]
        exact hW_open.measurableSet.diff
          (MeasurableSet.iUnion fun j ↦ hproj_meas W (vtxVal bc) (candLineDir a) (Kneg j)
            hW_open hv_cont hu_cont (hKneg_comp j))
      -- Measurability of `W ∩ {ω | J ω ⊆ C ω}` via countable `q : ℚ`
      have hJ_sub_meas : MeasurableSet (W ∩ {ω |
          {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω} ⊆
            dConvexHull D (Set.range ω)}) := by
        have hEq : W ∩ {ω | {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω} ⊆
              dConvexHull D (Set.range ω)} =
            ⋂ q : {q : ℚ // (q : ℝ) ∈ Ioo (-r) r},
              (W ∩ {ω | vtxVal bc ω + (q.1 : ℝ) • candLineDir a ω ∈
                dConvexHull D (Set.range ω)}) := by
          ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
          constructor
          · rintro ⟨hW, hsub⟩ ⟨q, hq⟩
            exact ⟨hW, hsub ⟨q, hq, rfl⟩⟩
          · intro hall
            have hr_pos' : (0 : ℝ) < r := by positivity
            have hq0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos'⟩
            refine ⟨(hall ⟨0, by simpa using hq0⟩).1, ?_⟩
            rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
            have hclC := isClosed_dConvexHull hD hα (Set.range ω)
            have hcont_t : Continuous (fun s : ℝ ↦ vtxVal bc ω + s • candLineDir a ω) :=
              continuous_const.add (continuous_id.smul continuous_const)
            by_contra hnot
            obtain ⟨δ, hδ_pos, hδ_b⟩ := Metric.mem_nhds_iff.mp
              ((hclC.isOpen_compl.preimage hcont_t).mem_nhds hnot)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
              (show max (-r) (t - δ) < min r (t + δ) by
                simp only [max_lt_iff, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩,
                  ⟨by linarith, by linarith⟩⟩)
            have hq_Ioo : (q : ℝ) ∈ Ioo (-r) r :=
              ⟨(le_max_left _ _).trans_lt hq1, hq2.trans_le (min_le_left _ _)⟩
            have hq_b : (q : ℝ) ∈ Metric.ball t δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [(le_max_right _ _).trans_lt hq1],
                by linarith [hq2.trans_le (min_le_right _ _)]⟩
            exact hδ_b hq_b (hall ⟨q, hq_Ioo⟩).2
        rw [hEq]
        refine MeasurableSet.iInter fun q ↦ ?_
        have hcont_q : ContinuousOn (fun ω ↦ (ω, vtxVal bc ω + (q.1 : ℝ) • candLineDir a ω)) W :=
          continuousOn_id.prodMk (hv_cont.add (hu_cont.const_smul (q.1 : ℝ)))
        have hcl_sub : IsClosed ((Subtype.val : W → Fin N → Plane) ⁻¹'
            ((fun ω ↦ (ω, vtxVal bc ω + (q.1 : ℝ) • candLineDir a ω)) ⁻¹' GraphC)) :=
          hGraphC_cl.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_q)
        rw [isClosed_induced_iff] at hcl_sub
        obtain ⟨F, hF_cl, hF_eq⟩ := hcl_sub
        have hEqF : W ∩ {ω | vtxVal bc ω + (q.1 : ℝ) • candLineDir a ω ∈
            dConvexHull D (Set.range ω)} = W ∩ F := by
          ext ω; constructor
          · rintro ⟨hW, hmem⟩
            have : (⟨ω, hW⟩ : W) ∈ Subtype.val ⁻¹' F := by rw [hF_eq]; exact hmem
            exact ⟨hW, this⟩
          · rintro ⟨hW, hmem⟩
            have : (⟨ω, hW⟩ : W) ∈ Subtype.val ⁻¹'
                ((fun ω ↦ (ω, vtxVal bc ω + (q.1 : ℝ) • candLineDir a ω)) ⁻¹' GraphC) := by
              rw [← hF_eq]; exact hmem
            exact ⟨hW, this⟩
        rw [hEqF]
        exact hW_open.measurableSet.inter hF_cl.measurableSet
      -- Combine the 4 measurable sets inside `W`
      let S_Hp_sub : Set (Fin N → Plane) := W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
          {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)} ⊆ dConvexHull D (Set.range ω)}
      let S_Hn_sub : Set (Fin N → Plane) := W ∩ {ω | Metric.ball (vtxVal bc ω) r ∩
          {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0} ⊆ dConvexHull D (Set.range ω)}
      let S_Hp_emp : Set (Fin N → Plane) := W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
          {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}) ∩ dConvexHull D (Set.range ω) = ∅}
      let S_Hn_emp : Set (Fin N → Plane) := W ∩ {ω | (Metric.ball (vtxVal bc ω) r ∩
          {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}) ∩ dConvexHull D (Set.range ω) = ∅}
      let S_J_sub : Set (Fin N → Plane) := W ∩ {ω |
          {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω} ⊆
            dConvexHull D (Set.range ω)}
      have hcomb : {ω ∈ W |
            (Metric.ball (vtxVal bc ω) r ∩ {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)} ⊆
              dConvexHull D (Set.range ω) ∨
             (Metric.ball (vtxVal bc ω) r ∩ {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)}) ∩
              dConvexHull D (Set.range ω) = ∅) ∧
            (Metric.ball (vtxVal bc ω) r ∩ {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0} ⊆
              dConvexHull D (Set.range ω) ∨
             (Metric.ball (vtxVal bc ω) r ∩ {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0}) ∩
              dConvexHull D (Set.range ω) = ∅) ∧
            ¬ (Metric.ball (vtxVal bc ω) r ∩ {z | 0 < det2 (candLineDir a ω) (z - vtxVal bc ω)} ⊆
                dConvexHull D (Set.range ω) ∧
               Metric.ball (vtxVal bc ω) r ∩ {z | det2 (candLineDir a ω) (z - vtxVal bc ω) < 0} ⊆
                dConvexHull D (Set.range ω)) ∧
            {p : Plane | ∃ t ∈ Ioo (-r) r, p = vtxVal bc ω + t • candLineDir a ω} ⊆
              dConvexHull D (Set.range ω)} =
          (S_Hp_sub ∪ S_Hp_emp) ∩ (S_Hn_sub ∪ S_Hn_emp) ∩
            (W \ (S_Hp_sub ∩ S_Hn_sub)) ∩ S_J_sub := by
        ext ω
        simp only [S_Hp_sub, S_Hn_sub, S_Hp_emp, S_Hn_emp, S_J_sub, mem_inter_iff, mem_union,
          Set.mem_sdiff, mem_ofPred_eq]
        tauto
      rw [hcomb]
      exact (((hHp_sub_meas.union hHp_emp_meas).inter (hHn_sub_meas.union hHn_emp_meas)).inter
        (hW_open.measurableSet.diff (hHp_sub_meas.inter hHn_sub_meas))).inter hJ_sub_meas
    -- Step 3: Enumerate `CandLineIdx D N × CandLineIdx D N` by `ℕ` and sum indicator functions!
    have hPV_meas : ∀ bc, MeasurableSet
        {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
          vtxVal bc ω ∈ polygonalVertices (dConvexHull D (Set.range ω))} := fun bc ↦ by
      have hEq : {ω : Fin N → Plane | ω ∈ vtxDom bc ∧
            vtxVal bc ω ∈ polygonalVertices (dConvexHull D (Set.range ω))} =
          {ω | ω ∈ vtxDom bc ∧ vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω))} \
          {ω | ω ∈ vtxDom bc ∧ vtxVal bc ω ∈ frontier (dConvexHull D (Set.range ω)) ∧
            IsFlatBoundaryPoint (dConvexHull D (Set.range ω)) (vtxVal bc ω)} := by
        ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_polygonalVertices_iff]; tauto
      rw [hEq]; exact (hfr_meas bc).diff (hflat_meas bc)
    have : Nonempty (CandLineIdx D N × CandLineIdx D N) := ⟨(.axis false 0, .axis true 0)⟩
    obtain ⟨enum, henum_surj⟩ := exists_surjective_nat (CandLineIdx D N × CandLineIdx D N)
    let P : ℕ → Set (Fin N → Plane) := fun j ↦
      {ω | ω ∈ vtxDom (enum j) ∧
        vtxVal (enum j) ω ∈ polygonalVertices (dConvexHull D (Set.range ω))}
    let A : ℕ → Set (Fin N → Plane) := fun j ↦
      P j \ ⋃ i : Fin j, (P i ∩ P j ∩ {ω | vtxVal (enum i) ω = vtxVal (enum j) ω})
    have hA_meas : ∀ j, MeasurableSet (A j) := fun j ↦ by
      refine (hPV_meas (enum j)).diff (MeasurableSet.iUnion fun i ↦ ?_)
      have hcont_ij : ContinuousOn (fun ω ↦ (vtxVal (enum i) ω, vtxVal (enum j) ω))
          (vtxDom (enum i) ∩ vtxDom (enum j)) :=
        ((hvtxVal_cont (enum i)).mono inter_subset_left).prodMk
          ((hvtxVal_cont (enum j)).mono inter_subset_right)
      have hcl_eq : IsClosed ((Subtype.val : (vtxDom (enum i) ∩ vtxDom (enum j) : Set _) →
            Fin N → Plane) ⁻¹' {ω | vtxVal (enum i) ω = vtxVal (enum j) ω}) :=
        isClosed_diagonal.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_ij)
      rw [isClosed_induced_iff] at hcl_eq
      obtain ⟨F, hF_cl, hF_eq⟩ := hcl_eq
      have hEqF : P i ∩ P j ∩ {ω | vtxVal (enum i) ω = vtxVal (enum j) ω} = (P i ∩ P j) ∩ F := by
        ext ω; constructor
        · rintro ⟨⟨hPi, hPj⟩, heq⟩
          have hdom : ω ∈ vtxDom (enum i) ∩ vtxDom (enum j) := ⟨hPi.1, hPj.1⟩
          have : (⟨ω, hdom⟩ : (vtxDom (enum i) ∩ vtxDom (enum j) : Set _)) ∈ Subtype.val ⁻¹' F := by
            rw [hF_eq]; exact heq
          exact ⟨⟨hPi, hPj⟩, this⟩
        · rintro ⟨⟨hPi, hPj⟩, hF⟩
          have hdom : ω ∈ vtxDom (enum i) ∩ vtxDom (enum j) := ⟨hPi.1, hPj.1⟩
          have : (⟨ω, hdom⟩ : (vtxDom (enum i) ∩ vtxDom (enum j) : Set _)) ∈
              Subtype.val ⁻¹' {ω' | vtxVal (enum i) ω' = vtxVal (enum j) ω'} := by
            rw [← hF_eq]; exact hF
          exact ⟨⟨hPi, hPj⟩, this⟩
      rw [hEqF]
      exact ((hPV_meas (enum i)).inter (hPV_meas (enum j))).inter hF_cl.measurableSet
    have htsum_eq : (fun ω : Fin N → Plane ↦
        ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)) =
        fun ω ↦ (∑' j : ℕ, Set.indicator (A j) (fun _ ↦ (1 : ℝ≥0∞)) ω).toReal := by
      funext ω
      let I : Set ℕ := {j : ℕ | ω ∈ A j}
      let f : ℕ → Plane := fun j ↦ vtxVal (enum j) ω
      have hinj : Set.InjOn f I := by
        intro j₁ hj₁ j₂ hj₂ heq
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · exfalso
          exact hj₂.2 (mem_iUnion.mpr ⟨⟨j₁, hlt⟩, ⟨⟨hj₁.1, hj₂.1⟩, heq⟩⟩)
        · rfl
        · exfalso
          exact hj₁.2 (mem_iUnion.mpr ⟨⟨j₂, hgt⟩, ⟨⟨hj₂.1, hj₁.1⟩, heq.symm⟩⟩)
      have himg : f '' I = polygonalVertices (dConvexHull D (Set.range ω)) := by
        ext v; constructor
        · rintro ⟨j, hj, rfl⟩; exact hj.1.2
        · intro hv
          obtain ⟨bc, hdom, hval⟩ := hvtx_cover ω v hv
          obtain ⟨j₀, hj₀⟩ := henum_surj bc
          have hex : ∃ j : ℕ, ω ∈ P j ∧ f j = v :=
            ⟨j₀, ⟨by rwa [hj₀], by simpa [hj₀, hval] using hv⟩, by simp [f, hj₀, hval]⟩
          let j : ℕ := Nat.find hex
          have hj_spec := Nat.find_spec hex
          refine ⟨j, ⟨hj_spec.1, fun hmem ↦ ?_⟩, hj_spec.2⟩
          obtain ⟨i, ⟨⟨hPi, _⟩, heq⟩⟩ := mem_iUnion.mp hmem
          exact Nat.find_min hex i.2 ⟨hPi, heq.trans hj_spec.2⟩
      have hVfin : (polygonalVertices (dConvexHull D (Set.range ω))).Finite :=
        (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.1
      have hIfin : I.Finite := Set.Finite.of_finite_image (himg.symm ▸ hVfin) hinj
      have hncard_eq : (polygonalVertices (dConvexHull D (Set.range ω))).ncard = I.ncard := by
        rw [← himg, hinj.ncard_image]
      have htsum : (∑' j : ℕ, Set.indicator (A j) (fun _ ↦ (1 : ℝ≥0∞)) ω) = (I.ncard : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := hIfin.toFinset) (fun j hj ↦ by
          have : ω ∉ A j := fun h ↦ hj (hIfin.mem_toFinset.mpr h)
          simp [this])]
        have hsum1 : ∑ j ∈ hIfin.toFinset, Set.indicator (A j) (fun _ ↦ (1 : ℝ≥0∞)) ω =
            ∑ _j ∈ hIfin.toFinset, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have : ω ∈ A j := hIfin.mem_toFinset.mp hj
            simp [this]
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card I hIfin]
      rw [htsum, hncard_eq, ENNReal.toReal_natCast]
    rw [htsum_eq]
    have hmeas_sum : Measurable (fun ω : Fin N → Plane ↦
        ∑' j : ℕ, Set.indicator (A j) (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
      simp_rw [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup fun k ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.indicator (hA_meas j)
    exact ENNReal.measurable_toReal.comp hmeas_sum

/-- **Lemma 3.8** (`main.tex:890-900`):
Let `D` be a closed nonempty set of directions and `C` a bounded measurable convex body in the
plane of positive area, such that for all `k : ℕ`, the expected area of `dConvexHull D N` of `k`
i.i.d. uniform points from `C` is at least `(1 - f k) * volume.real C`. Then for every `n : ℕ`,
the expected number of vertices of `dConvexHull D N` is at most `5 * n * f (n / 2)`. -/
theorem lemma_area_to_vertices_ext {D C : Set Plane} (hD : IsDirectionSet D)
    (hclosed : IsClosed D) (hDne : D.Nonempty)
    (hconv : Convex ℝ C) (hbdd : Bornology.IsBounded C) (hmeas : MeasurableSet C)
    (hpos : 0 < volume C) {f : ℕ → ℝ}
    (harea : ∀ k : ℕ, (1 - f k) * volume.real C ≤ expectedDConvexHullArea D C k) (n : ℕ) :
    expectedDConvexHullVertices D C n ≤ 5 * (n : ℝ) * f (n / 2) := by
  have h0 : volume C ≠ 0 := hpos.ne'
  have htop : volume C ≠ ∞ := hbdd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real C := ENNReal.toReal_pos h0 htop
  have : IsProbabilityMeasure (iidUniformMeasure C n) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop n
  -- Handle `directionDensity D = π` (`D = {v₀, -v₀}`): hull area is 0, so `f (n / 2) ≥ 1`,
  -- while `|polygonalVertices| ≤ 5 * n` everywhere.
  by_cases hα : directionDensity D < Real.pi
  swap
  · have hα_eq : directionDensity D = Real.pi :=
      le_antisymm (directionDensity_le_pi hD) (not_lt.mp hα)
    obtain ⟨v₀, hv₀D, hDeq⟩ := exists_eq_pair_of_directionDensity_eq_pi hD hα_eq
    have hv₀_n : ‖v₀‖ = 1 := norm_eq_one_of_mem_directionSet hD hv₀D
    have harea0 : expectedDConvexHullArea D C (n / 2) = 0 := by
      rw [expectedDConvexHullArea_eq]
      refine integral_eq_zero_of_ae (ae_of_all _ fun η ↦ ?_)
      change volume.real (dConvexHull D (Set.range η)) = 0
      rw [hDeq, measureReal_def, volume_dConvexHull_pair_eq_zero hv₀_n (Set.finite_range η),
        ENNReal.toReal_zero]
    have hf_ge1 : 1 ≤ f (n / 2) := by
      have h1 := harea (n / 2)
      rw [harea0] at h1
      nlinarith
    have hint_pair : Integrable
        (fun ω : Fin n → Plane ↦ ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ))
        (iidUniformMeasure C n) := by
      have hmeas_vtx : Measurable (fun ω : Fin n → Plane ↦
          ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)) := by
        rw [hDeq]
        exact measurable_polygonalVertices_dConvexHull_pair_ncard hv₀_n n
      refine Integrable.of_bound hmeas_vtx.aestronglyMeasurable (5 * (n : ℝ))
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h37 := (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.2
      have hle_n : (Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard ≤ n :=
        (Set.ncard_le_ncard inter_subset_left (Set.finite_range ω)).trans
          (ncard_range_fin_le ω)
      have hnat : (polygonalVertices (dConvexHull D (Set.range ω))).ncard ≤ 5 * n :=
        h37.trans (Nat.mul_le_mul_left 5 hle_n)
      exact_mod_cast hnat
    rw [expectedDConvexHullVertices_eq]
    calc ∫ ω, ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)
          ∂(iidUniformMeasure C n)
        ≤ ∫ _ω, (5 * (n : ℝ)) ∂(iidUniformMeasure C n) := by
          refine integral_mono hint_pair (integrable_const _) fun ω ↦ ?_
          have h37 := (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.2
          have hle_n : (Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard ≤ n :=
            (Set.ncard_le_ncard inter_subset_left (Set.finite_range ω)).trans
              (ncard_range_fin_le ω)
          have hnat : (polygonalVertices (dConvexHull D (Set.range ω))).ncard ≤ 5 * n :=
            h37.trans (Nat.mul_le_mul_left 5 hle_n)
          exact_mod_cast hnat
      _ = 5 * (n : ℝ) := by
          rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ 5 * (n : ℝ) * f (n / 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- Main case: `directionDensity D < π`
  cases n with
  | zero =>
    rw [expectedDConvexHullVertices_eq, Nat.cast_zero, mul_zero, zero_mul]
    have hzero : ∀ ω : Fin 0 → Plane,
        ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ) = 0 := by
      intro ω
      have h1 : Set.range ω = ∅ := Set.range_eq_empty _
      have h37 := (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.2
      rw [h1, empty_inter, Set.ncard_empty, mul_zero] at h37
      simp [Nat.eq_zero_of_le_zero h37]
    rw [integral_eq_zero_of_ae (ae_of_all _ hzero)]
  | succ m =>
    classical
    have hk : (m + 1) / 2 ≤ m := by omega
    let K := (m + 1) / 2
    -- Countable union of all candidate lines of `η` forms the measure-zero exceptional set `Exc η`
    let Exc : (Fin K → Plane) → Set Plane := fun η ↦
      ⋃ a : CandLineIdx D K, if η ∈ candLineDom a then lineOf (candLine a η) else ∅
    have : Countable (CandLineIdx D K) := countable_candLineIdx hD K
    have hgraphE : MeasurableSet {p : (Fin K → Plane) × Plane | p.2 ∈ Exc p.1} := by
      have hEq : {p : (Fin K → Plane) × Plane | p.2 ∈ Exc p.1} =
          ⋃ a : CandLineIdx D K,
            ((candLineDom a ×ˢ (Set.univ : Set Plane)) ∩
              {p : (Fin K → Plane) × Plane |
                det2 (candLine a p.1).1 p.2 = (candLine a p.1).2}) := by
        ext ⟨η, x⟩
        simp only [Exc, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, and_true]
        constructor
        · rintro ⟨a, ha⟩
          split_ifs at ha with hdom
          · exact ⟨a, hdom, mem_lineOf_iff.mp ha⟩
          · exact False.elim ha
        · rintro ⟨a, hdom, hdet⟩
          exact ⟨a, by simp [hdom, mem_lineOf_iff, hdet]⟩
      rw [hEq]
      refine MeasurableSet.iUnion fun a ↦ ?_
      have hW_open : IsOpen (candLineDom a ×ˢ (Set.univ : Set Plane)) :=
        (isOpen_candLineDom a).prod isOpen_univ
      have hdet_cont : Continuous (fun q : Plane × Plane ↦ det2 q.1 q.2) := by
        have heq : (fun q : Plane × Plane ↦ det2 q.1 q.2) =
            fun q ↦ q.1 0 * q.2 1 - q.1 1 * q.2 0 := by funext q; exact det2_eq q.1 q.2
        rw [heq]
        exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)).sub
          (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).mul
            ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
      have hcont : ContinuousOn (fun p : (Fin K → Plane) × Plane ↦
          det2 (candLine a p.1).1 p.2 - (candLine a p.1).2)
          (candLineDom a ×ˢ (Set.univ : Set Plane)) := by
        have h1 : ContinuousOn (fun p : (Fin K → Plane) × Plane ↦ candLine a p.1)
            (candLineDom a ×ˢ (Set.univ : Set Plane)) :=
          (continuousOn_candLine a).comp continuousOn_fst (fun _ hp ↦ hp.1)
        exact (hdet_cont.comp_continuousOn (h1.fst.prodMk continuousOn_snd)).sub h1.snd
      have hcl_sub : IsClosed ((Subtype.val :
            (candLineDom a ×ˢ (Set.univ : Set Plane) : Set _) → (Fin K → Plane) × Plane) ⁻¹'
          {p | det2 (candLine a p.1).1 p.2 = (candLine a p.1).2}) := by
        have hrew : {p : (Fin K → Plane) × Plane |
              det2 (candLine a p.1).1 p.2 = (candLine a p.1).2} =
            (fun p ↦ det2 (candLine a p.1).1 p.2 - (candLine a p.1).2) ⁻¹' {0} := by
          ext p; simp [sub_eq_zero]
        rw [hrew]
        exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont)
      rw [isClosed_induced_iff] at hcl_sub
      obtain ⟨F, hF_cl, hF_eq⟩ := hcl_sub
      have hEqF : (candLineDom a ×ˢ (Set.univ : Set Plane)) ∩
          {p | det2 (candLine a p.1).1 p.2 = (candLine a p.1).2} =
          (candLineDom a ×ˢ (Set.univ : Set Plane)) ∩ F := by
        ext p; constructor
        · rintro ⟨hdom, hmem⟩
          have : (⟨p, hdom⟩ : (candLineDom a ×ˢ (Set.univ : Set Plane) : Set _)) ∈
              Subtype.val ⁻¹' F := by rw [hF_eq]; exact hmem
          exact ⟨hdom, this⟩
        · rintro ⟨hdom, hmem⟩
          have : (⟨p, hdom⟩ : (candLineDom a ×ˢ (Set.univ : Set Plane) : Set _)) ∈
              Subtype.val ⁻¹' {p' | det2 (candLine a p'.1).1 p'.2 = (candLine a p'.1).2} := by
            rw [← hF_eq]; exact hmem
          exact ⟨hdom, this⟩
      rw [hEqF]
      exact hW_open.measurableSet.inter hF_cl.measurableSet
    have hExc_zero : ∀ η : Fin K → Plane, volume (Exc η) = 0 := fun η ↦ by
      refine measure_iUnion_null fun a ↦ ?_
      split_ifs with hdom
      · have hnorm : ‖(candLine a η).1‖ = 1 := by
          rw [candLine_fst]
          exact norm_candLineDir hD a hdom
        exact volume_lineOf_eq_zero hnorm
      · exact measure_empty
    have hB_out : ∀ (ω : Fin (m + 1) → Plane) (i : Fin (m + 1)),
        ω i ∈ Set.range ω ∩ frontier (dConvexHull D (Set.range ω)) →
          ω i ∉ dConvexHull D (Set.range (subSample i hk ω)) ∨
          ω i ∈ Exc (subSample i hk ω) := by
      intro ω i hi
      by_cases hmem : ω i ∈ dConvexHull D (Set.range (subSample i hk ω))
      · right
        have hsub : dConvexHull D (Set.range (subSample i hk ω)) ⊆
            dConvexHull D (Set.range ω) :=
          dConvexHull_mono D (range_subSample_subset i hk ω)
        have hfr_sub : ω i ∈ frontier (dConvexHull D (Set.range (subSample i hk ω))) :=
          ⟨subset_closure hmem, fun hint ↦ hi.2.2 (interior_mono hsub hint)⟩
        obtain ⟨ℒ, hℒ_n, hℒ_canon, hℒ_C⟩ :=
          exists_lines_dConvexHull hD hclosed hDne hα (Set.finite_range (subSample i hk ω))
        have hmem_u := frontier_subset_lines_of_isDeterminedByLines hℒ_n hℒ_C hfr_sub
        simp only [mem_iUnion] at hmem_u
        obtain ⟨l, hl, hxl⟩ := hmem_u
        obtain ⟨a, ha_dom, ha_eq⟩ := exists_candLine_of_isCanonicalHullLine (hℒ_canon l hl)
        refine mem_iUnion.mpr ⟨a, ?_⟩
        simp only [ha_dom, ↓reduceIte, ha_eq]
        exact hxl
      · exact Or.inl hmem
    have habs := efron_abstract_bound hmeas h0 htop hk (fun S ↦ dConvexHull D S)
      (fun ω ↦ Set.range ω ∩ frontier (dConvexHull D (Set.range ω))) Exc
      (isClosed_graph_dConvexHull hD hα K).measurableSet hgraphE hExc_zero
      (fun _ ↦ inter_subset_left) (measurable_dConvexHull_boundary_ncard hD hα (m + 1)) hB_out
    have harea_eq : ∫ η, volume.real (C ∩ dConvexHull D (Set.range η))
        ∂(iidUniformMeasure C K) = expectedDConvexHullArea D C K := by
      rw [expectedDConvexHullArea_eq]
      refine integral_congr_ae ?_
      filter_upwards [ae_range_subset_iidUniformMeasure hmeas h0 htop K] with η hη
      have hsub : dConvexHull D (Set.range η) ⊆ C := by
        have hDsub : D ⊆ allDirections := fun v hv ↦
          mem_allDirections_iff.mpr (norm_eq_one_of_mem_directionSet hD hv)
        have h1 := dConvexHull_mono_directions hD isDirectionSet_allDirections hclosed hDne hDsub
          (Set.range η)
        rw [dConvexHull_allDirections_eq_closure_convexHull,
          (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range η)).isClosed.closure_eq] at h1
        exact h1.trans (convexHull_min hη hconv)
      rw [Set.inter_eq_right.mpr hsub]
    rw [harea_eq] at habs
    have h1 : 1 - expectedDConvexHullArea D C K / volume.real C ≤ f K := by
      have hdiv : 1 - f K ≤ expectedDConvexHullArea D C K / volume.real C := by
        rw [le_div_iff₀ hvol_pos]
        exact harea K
      linarith
    have hbd_le : ∫ ω, ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)
        ∂(iidUniformMeasure C (m + 1)) ≤ ((m + 1 : ℕ) : ℝ) * f K :=
      habs.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    have hint_V : Integrable
        (fun ω : Fin (m + 1) → Plane ↦
          ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ))
        (iidUniformMeasure C (m + 1)) := by
      refine Integrable.of_bound
        (measurable_polygonalVertices_dConvexHull_ncard hD hclosed hDne hα
          (m + 1)).aestronglyMeasurable
        (5 * ((m + 1 : ℕ) : ℝ)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h37 := (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.2
      have hle_n : (Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard ≤ m + 1 :=
        (Set.ncard_le_ncard inter_subset_left (Set.finite_range ω)).trans (ncard_range_fin_le ω)
      have hnat : (polygonalVertices (dConvexHull D (Set.range ω))).ncard ≤ 5 * (m + 1) :=
        h37.trans (Nat.mul_le_mul_left 5 hle_n)
      exact_mod_cast hnat
    have hint_S' : Integrable
        (fun ω : Fin (m + 1) → Plane ↦
          ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ))
        (iidUniformMeasure C (m + 1)) := by
      refine Integrable.of_bound
        (measurable_dConvexHull_boundary_ncard hD hα (m + 1)).aestronglyMeasurable
        ((m + 1 : ℕ) : ℝ) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hle_n : (Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard ≤ m + 1 :=
        (Set.ncard_le_ncard inter_subset_left (Set.finite_range ω)).trans (ncard_range_fin_le ω)
      exact_mod_cast hle_n
    rw [expectedDConvexHullVertices_eq]
    calc ∫ ω, ((polygonalVertices (dConvexHull D (Set.range ω))).ncard : ℝ)
          ∂(iidUniformMeasure C (m + 1))
        ≤ ∫ ω, 5 * ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)
          ∂(iidUniformMeasure C (m + 1)) := by
          refine integral_mono hint_V (hint_S'.const_mul 5) fun ω ↦ ?_
          have h37 := (lemma_on_boundary hD hclosed (Set.finite_range ω)).2.2
          exact_mod_cast h37
      _ = 5 * ∫ ω, ((Set.range ω ∩ frontier (dConvexHull D (Set.range ω))).ncard : ℝ)
          ∂(iidUniformMeasure C (m + 1)) := integral_const_mul 5 _
      _ ≤ 5 * (((m + 1 : ℕ) : ℝ) * f K) := mul_le_mul_of_nonneg_left hbd_le (by positivity)
      _ = 5 * ((m + 1 : ℕ) : ℝ) * f ((m + 1) / 2) := by ring

end Papers.arxiv_1111_5340
