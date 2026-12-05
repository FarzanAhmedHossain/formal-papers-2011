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

public import Papers.arxiv_1111_5340.RandomConvexHullTriangle

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Complexity of the Random Convex Hull in a Polygon (Theorem 2.6)

This module proves **Theorem 2.6** (`main.tex:639-643`): the expected number of vertices of the
convex hull of `n` points chosen uniformly and independently from a polygon `P` having `k` sides
is `O(k log n)`.

We establish two forms with a single universal constant `C = 63`:

1. `theorem_triangulated_polygon_vertices`: applies to any measurable polygon `P` covered by `k`
   non-degenerate triangles `T_1, ..., T_k` (covering arbitrary simple or non-convex triangulated
   polygons).
2. `theorem_polygon_vertices`: applies directly to any positive-area convex `k`-gon
   `P = convexHull ℝ (Set.range v)` (`v : Fin k → Plane`) by constructing an explicit triangulation
   into `m ≤ k` triangles radiating from an interior point `p₀ ∈ interior P`.

## Main results

* `theorem_triangulated_polygon_vertices`: `O(k log n)` bound for any `k`-triangle polygon.
* `theorem_polygon_vertices`: **Theorem 2.6** (`main.tex:639-643`) for any positive-area convex
  `k`-gon.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Conditioning on the sample subset falling inside a sub-region -/

/-- Scaling each factor of a finite product measure by a finite constant `c`. -/
private theorem measure_pi_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun i ↦ c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  have : ∀ i, IsFiniteMeasure (c • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hc.lt_top⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- Restricting `uniformMeasure P` to a positive-measure measurable subset `T ⊆ P` equals
`(uniformMeasure P T) • uniformMeasure T`. -/
private theorem uniformMeasure_restrict_subset {P T : Set Plane}
    (hP : MeasurableSet P) (hT : MeasurableSet T) (hTP : T ⊆ P)
    (hT0 : volume T ≠ 0) (hPtop : volume P ≠ ∞) :
    (uniformMeasure P).restrict T = (uniformMeasure P T) • uniformMeasure T := by
  have hTtop : volume T ≠ ∞ := ne_top_of_le_ne_top hPtop (measure_mono hTP)
  ext A hA
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul,
    uniformMeasure_apply hP, uniformMeasure_apply hP, uniformMeasure_apply hT,
    Set.inter_eq_right.mpr hTP]
  have hinter : P ∩ (A ∩ T) = T ∩ A := by
    ext x; constructor
    · rintro ⟨_, hxA, hxT⟩; exact ⟨hxT, hxA⟩
    · rintro ⟨hxT, hxA⟩; exact ⟨hTP hxT, hxA, hxT⟩
  rw [hinter, mul_assoc, ← mul_assoc (volume T) (volume T)⁻¹,
    ENNReal.mul_inv_cancel hT0 hTtop, one_mul]

/-- Conditioning bound: for a measurable sub-region `T ⊆ P` of positive area whose convex-hull
expected vertex count is bounded by `B` for all sample sizes `1 ≤ m ≤ n`, the expected number of
vertices of `CH(N ∩ T)` under `N ~ iidUniformMeasure P n` is at most `B`. -/
private theorem expected_vertices_inter_subset_le {P T : Set Plane}
    (hP : MeasurableSet P) (hP0 : volume P ≠ 0) (hPtop : volume P ≠ ∞)
    (hT : MeasurableSet T) (hTP : T ⊆ P) (hT0 : volume T ≠ 0)
    {n : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∀ m : ℕ, 1 ≤ m → m ≤ n → expectedConvexHullVertices T m ≤ B) :
    ∫ ω, ((convexHullVertices (Set.range ω ∩ T)).ncard : ℝ) ∂(iidUniformMeasure P n) ≤ B := by
  have : IsProbabilityMeasure (uniformMeasure P) := isProbabilityMeasure_uniformMeasure hP0 hPtop
  have : IsProbabilityMeasure (iidUniformMeasure P n) :=
    isProbabilityMeasure_iidUniformMeasure hP0 hPtop n
  have hTtop : volume T ≠ ∞ := ne_top_of_le_ne_top hPtop (measure_mono hTP)
  have : IsProbabilityMeasure (uniformMeasure T) := isProbabilityMeasure_uniformMeasure hT0 hTtop
  let E : Finset (Fin n) → Set (Fin n → Plane) := fun I ↦
    Set.univ.pi (fun j : Fin n ↦ if j ∈ I then T else Tᶜ)
  have hE_meas : ∀ I : Finset (Fin n), MeasurableSet (E I) := fun I ↦
    MeasurableSet.univ_pi fun j ↦ by split_ifs <;> [exact hT; exact hT.compl]
  have hE_disj : Pairwise (fun I₁ I₂ : Finset (Fin n) ↦ Disjoint (E I₁) (E I₂)) := by
    intro I₁ I₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext j
    have hj1 := h1 j (mem_univ j)
    have hj2 := h2 j (mem_univ j)
    by_cases h : j ∈ I₁ <;> by_cases h' : j ∈ I₂ <;> simp_all
  have hE_univ : (⋃ I : Finset (Fin n), E I) = Set.univ := by
    classical
    ext ω; simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨Finset.univ.filter (fun j : Fin n ↦ ω j ∈ T), fun j _ ↦ ?_⟩
    by_cases h : ω j ∈ T <;> simp [h]
  -- Pointwise on `E I`, `Set.range ω ∩ T` equals `Set.range (fun j : I ↦ ω j)`
  have hrange_on : ∀ (I : Finset (Fin n)) (ω : Fin n → Plane), ω ∈ E I →
      Set.range ω ∩ T = Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1) := by
    intro I ω hω
    ext x
    constructor
    · rintro ⟨⟨j, rfl⟩, hxT⟩
      have hjI : j ∈ I := by
        by_contra hnot
        have := hω j (mem_univ j)
        simp only [hnot, ↓reduceIte] at this
        exact this hxT
      exact ⟨⟨j, hjI⟩, rfl⟩
    · rintro ⟨⟨j, hjI⟩, rfl⟩
      have := hω j (mem_univ j)
      simp only [hjI, ↓reduceIte] at this
      exact ⟨⟨j, rfl⟩, this⟩
  -- Measurability & integrability of the integrand on each `E I` and globally
  let g : (Fin n → Plane) → ℝ := fun ω ↦ ((convexHullVertices (Set.range ω ∩ T)).ncard : ℝ)
  have hg_meas_on : ∀ I : Finset (Fin n),
      Measurable (fun ω : Fin n → Plane ↦
        ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)) := by
    intro I
    let eCard : Fin I.card ≃ {j : Fin n // j ∈ I} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    have heq : (fun ω : Fin n → Plane ↦
        ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)) =
        (fun η : Fin I.card → Plane ↦ ((convexHullVertices (Set.range η)).ncard : ℝ)) ∘
        (fun ω k ↦ ω (eCard k).1) := by
      funext ω; congr 3
      exact (Function.Surjective.range_comp eCard.surjective
        (fun j : {j : Fin n // j ∈ I} ↦ ω j.1)).symm
    rw [heq]
    exact (measurable_convexHullVertices_ncard 2 I.card).comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (eCard k).1)
  have hg_meas : Measurable g := by
    classical
    have hsum : g = fun ω ↦ ∑ I : Finset (Fin n),
        Set.indicator (E I)
          (fun ω ↦
            ((convexHullVertices
              (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ))
          ω := by
      funext ω
      obtain ⟨I₀, hI₀⟩ : ∃ I₀ : Finset (Fin n), ω ∈ E I₀ := by
        have : ω ∈ ⋃ I : Finset (Fin n), E I := by rw [hE_univ]; trivial
        exact mem_iUnion.mp this
      rw [Finset.sum_eq_single I₀]
      · rw [Set.indicator_of_mem hI₀]; dsimp only [g]; rw [hrange_on I₀ ω hI₀]
      · intro I _ hne
        have hnot : ω ∉ E I := Set.disjoint_left.mp (hE_disj hne.symm) hI₀
        rw [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ I₀) h
    rw [hsum]
    exact Finset.measurable_sum _ fun I _ ↦ (hg_meas_on I).indicator (hE_meas I)
  have hg_int : Integrable g (iidUniformMeasure P n) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsub : convexHullVertices (Set.range ω ∩ T) ⊆ Set.range ω := by
      rw [convexHullVertices_eq]
      exact extremePoints_convexHull_subset.trans Set.inter_subset_left
    have hle : (convexHullVertices (Set.range ω ∩ T)).ncard ≤ n :=
      (Set.ncard_le_ncard hsub (Set.finite_range ω)).trans (ncard_range_fin_le ω)
    exact_mod_cast hle
  -- Decompose the integral over the finite partition `{E I}`
  have hdecomp : ∫ ω, g ω ∂(iidUniformMeasure P n) =
      ∑ I : Finset (Fin n), ∫ ω in E I, g ω ∂(iidUniformMeasure P n) := by
    have hsum_g : g = fun ω ↦ ∑ I : Finset (Fin n), Set.indicator (E I) g ω := by
      funext ω
      obtain ⟨I₀, hI₀⟩ : ∃ I₀ : Finset (Fin n), ω ∈ E I₀ := by
        have : ω ∈ ⋃ I : Finset (Fin n), E I := by rw [hE_univ]; trivial
        exact mem_iUnion.mp this
      rw [Finset.sum_eq_single I₀]
      · rw [Set.indicator_of_mem hI₀]
      · intro I _ hne
        rw [Set.indicator_of_notMem (Set.disjoint_left.mp (hE_disj hne.symm) hI₀)]
      · intro h; exact absurd (Finset.mem_univ I₀) h
    conv_lhs => rw [hsum_g]
    rw [integral_finsetSum _ fun I _ ↦ hg_int.indicator (hE_meas I)]
    exact Finset.sum_congr rfl fun I _ ↦ integral_indicator (hE_meas I)
  -- Evaluate each piece `∫ ω in E I, g ω` via `piEquivPiSubtypeProd`
  have hpiece : ∀ I : Finset (Fin n),
      ∫ ω in E I, g ω ∂(iidUniformMeasure P n) ≤
        (iidUniformMeasure P n).real (E I) * B := by
    intro I
    have hcong : ∫ ω in E I, g ω ∂(iidUniformMeasure P n) =
        ∫ ω in E I,
          ((convexHullVertices
            (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)
          ∂(iidUniformMeasure P n) := by
      refine setIntegral_congr_fun (hE_meas I) fun ω hω ↦ ?_
      dsimp only [g]; rw [hrange_on I ω hω]
    rw [hcong]
    by_cases hI0 : I.card = 0
    · have hzero : ∀ ω : Fin n → Plane,
          ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ) =
            0 := by
        intro ω
        have hIemp : I = ∅ := Finset.card_eq_zero.mp hI0
        have hr : Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1) = ∅ := by
          ext x; simp [hIemp]
        simp [convexHullVertices_eq, hr]
      rw [integral_eq_zero_of_ae (ae_of_all _ hzero)]
      exact mul_nonneg measureReal_nonneg hB0
    · have hIpos : 1 ≤ I.card := Nat.pos_of_ne_zero hI0
      have hIle : I.card ≤ n := by simpa using I.card_le_univ
      let p : Fin n → Prop := fun j ↦ j ∈ I
      let eI := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Plane) p
      have hcard_p : Fintype.card {j : Fin n // p j} = I.card := by
        rw [Fintype.card_subtype]; simp [p]
      let eCard : Fin I.card ≃ {j : Fin n // p j} :=
        (Fintype.equivFinOfCardEq hcard_p).symm
      let μ_fac : Fin n → Measure Plane := fun j ↦
        (uniformMeasure P).restrict (if j ∈ I then T else Tᶜ)
      have : ∀ j, IsFiniteMeasure (μ_fac j) := fun j ↦
        ⟨by dsimp only [μ_fac]; exact measure_lt_top _ _⟩
      have hres_eq : (iidUniformMeasure P n).restrict (E I) = Measure.pi μ_fac := by
        rw [iidUniformMeasure_eq_pi, Measure.restrict_pi_pi]
      let ν₁ : Measure ({j : Fin n // p j} → Plane) := Measure.pi (fun j ↦ μ_fac j.1)
      let ν₂ : Measure ({j : Fin n // ¬ p j} → Plane) := Measure.pi (fun j ↦ μ_fac j.1)
      have hmp_prod : MeasurePreserving eI (Measure.pi μ_fac) (ν₁.prod ν₂) := by
        dsimp only [eI, ν₁, ν₂]
        convert measurePreserving_piEquivPiSubtypeProd μ_fac p
      have hν₁_eq : ν₁ = (uniformMeasure P T) ^ I.card •
          Measure.pi (fun _ : {j : Fin n // p j} ↦ uniformMeasure T) := by
        have hfac : (fun j : {j : Fin n // p j} ↦ μ_fac j.1) =
            fun _ ↦ (uniformMeasure P T) • uniformMeasure T := by
          funext j
          dsimp only [μ_fac]
          have hj : j.1 ∈ I := j.2
          simp only [hj, ↓reduceIte]
          exact uniformMeasure_restrict_subset hP hT hTP hT0 hPtop
        dsimp only [ν₁]
        rw [hfac, measure_pi_smul_const _ (measure_ne_top _ _), hcard_p]
      have hν₂_univ : ν₂ Set.univ = (uniformMeasure P Tᶜ) ^ (n - I.card) := by
        dsimp only [ν₂]
        have huniv : (Set.univ : Set ({j : Fin n // ¬ p j} → Plane)) =
            Set.univ.pi (fun _ ↦ Set.univ) := by ext; simp
        rw [huniv, Measure.pi_pi]
        have hfac : ∀ j : {j : Fin n // ¬ p j}, μ_fac j.1 Set.univ = uniformMeasure P Tᶜ := by
          intro j; dsimp only [μ_fac]; have hj : j.1 ∉ I := j.2; simp [hj]
        simp only [hfac, Finset.prod_const, Finset.card_univ]
        congr 1
        have hcard : Fintype.card {j : Fin n // ¬ p j} = (Finset.univ \ I).card := by
          rw [Fintype.card_subtype]
          congr 1; ext j; simp [p]
        rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      let φ : ({j : Fin n // p j} → Plane) → (Fin I.card → Plane) := fun x k ↦ x (eCard k)
      have hφ_meas : Measurable φ :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (eCard k)
      have hmp_card : MeasurePreserving φ
          (Measure.pi (fun _ : {j : Fin n // p j} ↦ uniformMeasure T))
          (iidUniformMeasure T I.card) := by
        refine ⟨hφ_meas, ?_⟩
        symm
        rw [iidUniformMeasure_eq_pi]
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs)]
        have hpre : φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun j ↦ s (eCard.symm j)) := by
          ext x
          simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, φ]
          exact ⟨fun h j ↦ by simpa using h (eCard.symm j), fun h k ↦ by simpa using h (eCard k)⟩
        rw [hpre, Measure.pi_pi]
        exact Fintype.prod_equiv eCard.symm _ _ fun j ↦ rfl
      let F : ({j : Fin n // p j} → Plane) → ℝ := fun x ↦
        ((convexHullVertices (Set.range x)).ncard : ℝ)
      have hF_eq : F = (fun η : Fin I.card → Plane ↦
          ((convexHullVertices (Set.range η)).ncard : ℝ)) ∘ φ := by
        funext x; dsimp only [F, Function.comp_apply, φ]
        congr 3; exact (Function.Surjective.range_comp eCard.surjective x).symm
      have hF_meas : Measurable F := by
        rw [hF_eq]; exact (measurable_convexHullVertices_ncard 2 I.card).comp hφ_meas
      have hI_int_eq : ∫ x, F x ∂(Measure.pi (fun _ : {j : Fin n // p j} ↦ uniformMeasure T)) =
          expectedConvexHullVertices T I.card := by
        have hm := integral_map hφ_meas.aemeasurable
          (by rw [hmp_card.map_eq]; exact
            (measurable_convexHullVertices_ncard 2 I.card).aestronglyMeasurable)
        rw [hmp_card.map_eq, ← expectedConvexHullVertices_eq] at hm
        rw [hF_eq]
        exact hm.symm
      have hE_meas_eq : (iidUniformMeasure P n) (E I) =
          (uniformMeasure P T) ^ I.card * (uniformMeasure P Tᶜ) ^ (n - I.card) := by
        rw [iidUniformMeasure_eq_pi, Measure.pi_pi]
        have hsplit : (Finset.univ : Finset (Fin n)) = I ∪ (Finset.univ \ I) := by
          ext j; simp
        rw [hsplit, Finset.prod_union disjoint_sdiff_self_right]
        have h1 : ∏ j ∈ I, uniformMeasure P (if j ∈ I then T else Tᶜ) =
            (uniformMeasure P T) ^ I.card := by
          calc ∏ j ∈ I, uniformMeasure P (if j ∈ I then T else Tᶜ)
              = ∏ _j ∈ I, uniformMeasure P T := Finset.prod_congr rfl fun j hj ↦ by simp [hj]
            _ = (uniformMeasure P T) ^ I.card := Finset.prod_const _
        have h2 : ∏ j ∈ Finset.univ \ I, uniformMeasure P (if j ∈ I then T else Tᶜ) =
            (uniformMeasure P Tᶜ) ^ (n - I.card) := by
          calc ∏ j ∈ Finset.univ \ I, uniformMeasure P (if j ∈ I then T else Tᶜ)
              = ∏ _j ∈ Finset.univ \ I, uniformMeasure P Tᶜ :=
                  Finset.prod_congr rfl fun j hj ↦ by
                    have : j ∉ I := (Finset.mem_sdiff.mp hj).2
                    simp [this]
            _ = (uniformMeasure P Tᶜ) ^ (Finset.univ \ I).card := Finset.prod_const _
            _ = (uniformMeasure P Tᶜ) ^ (n - I.card) := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2]
      have hI_eval : ∫ ω in E I,
          ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)
          ∂(iidUniformMeasure P n) =
          (iidUniformMeasure P n).real (E I) * expectedConvexHullVertices T I.card := by
        rw [hres_eq]
        have hrew : (fun ω : Fin n → Plane ↦
            ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)) =
            fun ω ↦ (F ∘ Prod.fst) (eI ω) := by
          funext ω; rfl
        have hm := integral_map hmp_prod.measurable.aemeasurable
          (by rw [hmp_prod.map_eq]; exact (hF_meas.comp measurable_fst).aestronglyMeasurable)
        rw [hmp_prod.map_eq] at hm
        rw [hrew, ← hm]
        have : IsFiniteMeasure ν₁ := ⟨by
          rw [hν₁_eq, smul_apply, smul_eq_mul, measure_univ, mul_one]
          exact ENNReal.pow_lt_top (measure_lt_top _ _)⟩
        have : IsFiniteMeasure ν₂ := ⟨by
          rw [hν₂_univ]; exact ENNReal.pow_lt_top (measure_lt_top _ _)⟩
        have hprod_mul : ∫ z : ({j : Fin n // p j} → Plane) × ({j : Fin n // ¬ p j} → Plane),
            (F ∘ Prod.fst) z ∂(ν₁.prod ν₂) = (∫ x, F x ∂ν₁) * (∫ _y, (1 : ℝ) ∂ν₂) := by
          simpa [Function.comp] using integral_prod_mul (μ := ν₁) (ν := ν₂) F (fun _ ↦ (1 : ℝ))
        rw [hprod_mul, integral_const, smul_eq_mul, mul_one, hν₁_eq, integral_smul_measure,
          smul_eq_mul, hI_int_eq, Measure.real, hν₂_univ, Measure.real,
          hE_meas_eq, ENNReal.toReal_mul]
        ring
      rw [hI_eval]
      exact mul_le_mul_of_nonneg_left (hbound I.card hIpos hIle) measureReal_nonneg
  calc ∫ ω, g ω ∂(iidUniformMeasure P n)
      = ∑ I : Finset (Fin n), ∫ ω in E I, g ω ∂(iidUniformMeasure P n) := hdecomp
    _ ≤ ∑ I : Finset (Fin n), (iidUniformMeasure P n).real (E I) * B :=
        Finset.sum_le_sum fun I _ ↦ hpiece I
    _ = (∑ I : Finset (Fin n), (iidUniformMeasure P n).real (E I)) * B := (Finset.sum_mul ..).symm
    _ = (iidUniformMeasure P n).real (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), E I) * B := by
        rw [measureReal_biUnion_finset (fun I₁ _ I₂ _ h ↦ hE_disj h) (fun I _ ↦ hE_meas I)]
    _ = B := by
        have hunion : (⋃ I ∈ (Finset.univ : Finset (Finset (Fin n))), E I) = Set.univ := by
          simpa using hE_univ
        rw [hunion, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]

/-- Every extreme point of `CH(S)` for a finite set `S ⊆ ⋃ i, T i` is an extreme point of
`CH(S ∩ T i)` for some `i`. -/
private theorem convexHullVertices_subset_iUnion_inter {k : ℕ} {T : Fin k → Set Plane}
    {S : Set Plane} (hS : S ⊆ ⋃ i : Fin k, T i) :
    convexHullVertices S ⊆ ⋃ i : Fin k, convexHullVertices (S ∩ T i) := by
  intro x hx
  have hxS : x ∈ S := by
    rw [convexHullVertices_eq] at hx
    exact extremePoints_convexHull_subset hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hS hxS)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [convexHullVertices_eq, mem_extremePoints] at hx ⊢
  have hsub : convexHull ℝ (S ∩ T i) ⊆ convexHull ℝ S := convexHull_mono Set.inter_subset_left
  exact ⟨subset_convexHull ℝ _ ⟨hxS, hi⟩,
    fun y hy z hz hopen ↦ hx.2 y (hsub hy) z (hsub hz) hopen⟩

/-- **Theorem 2.6 (triangulated polygon form, `main.tex:639-643`)**:
There exists a universal constant `C > 0` such that if a planar region `P` is a union of `k`
non-degenerate triangles `T_1, ..., T_k` (`0 < volume (T i)`), then for every `n ≥ 1`, the expected
number of vertices of the convex hull of `n` i.i.d. uniform points in `P` is at most
`C * k * (log n + 1)`. -/
theorem theorem_triangulated_polygon_vertices :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (a b c : Fin k → Plane) (P : Set Plane),
      P = ⋃ i : Fin k, convexHull ℝ ({a i, b i, c i} : Set Plane) →
      (∀ i : Fin k, 0 < volume (convexHull ℝ ({a i, b i, c i} : Set Plane))) →
      ∀ n : ℕ, 1 ≤ n →
        expectedConvexHullVertices P n ≤ C * (k : ℝ) * (Real.log (n : ℝ) + 1) := by
  obtain ⟨C, hC_pos, htri⟩ := lemma_triangle
  refine ⟨C, hC_pos, fun k a b c P hP hpos n hn ↦ ?_⟩
  cases k with
  | zero =>
    have hPemp : P = ∅ := by simpa using hP
    rw [hPemp, expectedConvexHullVertices_eq]
    have hmu : uniformMeasure (∅ : Set Plane) = 0 := by
      ext s _; rw [uniformMeasure_apply MeasurableSet.empty]; simp
    have hpi : iidUniformMeasure (∅ : Set Plane) n = 0 := by
      rw [iidUniformMeasure_eq_pi, hmu]
      refine Measure.pi_eq (μ := fun _ : Fin n ↦ (0 : Measure Plane)) fun s _ ↦ ?_
      simp only [FunLike.coe_zero, Pi.zero_apply]
      exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) rfl).symm
    rw [hpi, integral_zero_measure]
    simp
  | succ k' =>
    let T : Fin (k' + 1) → Set Plane := fun i ↦ convexHull ℝ ({a i, b i, c i} : Set Plane)
    have hT_comp : ∀ i, IsCompact (T i) := fun i ↦
      Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite ({a i, b i, c i} : Set Plane))
    have hT_meas : ∀ i, MeasurableSet (T i) := fun i ↦ (hT_comp i).isClosed.measurableSet
    have hP_meas : MeasurableSet P := by rw [hP]; exact MeasurableSet.iUnion hT_meas
    have hP_comp : IsCompact P := by rw [hP]; exact isCompact_iUnion hT_comp
    have hP0 : volume P ≠ 0 := by
      have h0 : 0 < volume (T 0) := hpos 0
      have hle : volume (T 0) ≤ volume P := measure_mono (by rw [hP]; exact subset_iUnion T 0)
      exact (lt_of_lt_of_le h0 hle).ne'
    have hPtop : volume P ≠ ∞ := hP_comp.measure_lt_top.ne
    have : IsProbabilityMeasure (iidUniformMeasure P n) :=
      isProbabilityMeasure_iidUniformMeasure hP0 hPtop n
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hB0 : 0 ≤ C * (Real.log (n : ℝ) + 1) := by positivity
    -- Bound each triangle contribution
    have hsub_bound : ∀ i : Fin (k' + 1),
        ∫ ω, ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ) ∂(iidUniformMeasure P n) ≤
          C * (Real.log (n : ℝ) + 1) := by
      intro i
      refine expected_vertices_inter_subset_le hP_meas hP0 hPtop (hT_meas i)
        (by rw [hP]; exact subset_iUnion T i) (hpos i).ne' hB0 fun m hm1 hmn ↦ ?_
      have h1 := htri (a i) (b i) (c i) (hpos i) m hm1
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hmn)
      nlinarith
    -- Integrability of each term and the sum
    have hint_i : ∀ i : Fin (k' + 1),
        Integrable (fun ω : Fin n → Plane ↦
          ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ))
          (iidUniformMeasure P n) := by
      intro i
      -- Reuse measurability by decomposing over Finset (Fin n)
      have hmeas_i : Measurable (fun ω : Fin n → Plane ↦
          ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ)) := by
        classical
        let E : Finset (Fin n) → Set (Fin n → Plane) := fun I ↦
          Set.univ.pi (fun j : Fin n ↦ if j ∈ I then T i else (T i)ᶜ)
        have hE_meas : ∀ I : Finset (Fin n), MeasurableSet (E I) := fun I ↦
          MeasurableSet.univ_pi fun j ↦ by split_ifs <;> [exact hT_meas i; exact (hT_meas i).compl]
        have hsum : (fun ω : Fin n → Plane ↦
            ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ)) =
            fun ω ↦ ∑ I : Finset (Fin n), Set.indicator (E I)
              (fun ω ↦
                ((convexHullVertices
                  (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ))
              ω := by
          funext ω
          let I₀ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ω j ∈ T i)
          have hI₀ : ω ∈ E I₀ := fun j _ ↦ by by_cases h : ω j ∈ T i <;> simp [I₀, h]
          rw [Finset.sum_eq_single I₀]
          · rw [Set.indicator_of_mem hI₀]
            congr 3; ext x; constructor
            · rintro ⟨⟨j, rfl⟩, hxT⟩; exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxT⟩⟩,
              rfl⟩
            · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨⟨j, rfl⟩, (Finset.mem_filter.mp hj).2⟩
          · intro I _ hne
            have hnot : ω ∉ E I := by
              intro hωI; apply hne; ext j
              have h1 := hI₀ j (mem_univ j); have h2 := hωI j (mem_univ j)
              by_cases a : j ∈ I <;> by_cases b : j ∈ I₀ <;> simp_all
            rw [Set.indicator_of_notMem hnot]
          · intro h; exact absurd (Finset.mem_univ I₀) h
        rw [hsum]
        refine Finset.measurable_sum _ fun I _ ↦ Measurable.indicator ?_ (hE_meas I)
        let eCard : Fin I.card ≃ {j : Fin n // j ∈ I} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        have heq : (fun ω : Fin n → Plane ↦
            ((convexHullVertices (Set.range (fun j : {j : Fin n // j ∈ I} ↦ ω j.1))).ncard : ℝ)) =
            (fun η : Fin I.card → Plane ↦ ((convexHullVertices (Set.range η)).ncard : ℝ)) ∘
            (fun ω j ↦ ω (eCard j).1) := by
          funext ω; congr 3
          exact (Function.Surjective.range_comp eCard.surjective
            (fun j : {j : Fin n // j ∈ I} ↦ ω j.1)).symm
        rw [heq]
        exact (measurable_convexHullVertices_ncard 2 I.card).comp
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eCard j).1)
      refine Integrable.of_bound hmeas_i.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hsub : convexHullVertices (Set.range ω ∩ T i) ⊆ Set.range ω := by
        rw [convexHullVertices_eq]
        exact extremePoints_convexHull_subset.trans Set.inter_subset_left
      exact_mod_cast (Set.ncard_le_ncard hsub (Set.finite_range ω)).trans (ncard_range_fin_le ω)
    have hpt : ∀ ω : Fin n → Plane, Set.range ω ⊆ P →
        ((convexHullVertices (Set.range ω)).ncard : ℝ) ≤
          ∑ i : Fin (k' + 1), ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ) := by
      intro ω hω
      have hcov : convexHullVertices (Set.range ω) ⊆
          ⋃ i : Fin (k' + 1), convexHullVertices (Set.range ω ∩ T i) :=
        convexHullVertices_subset_iUnion_inter (by rwa [← hP])
      have hfin : ∀ i, (convexHullVertices (Set.range ω ∩ T i)).Finite := fun i ↦
        (Set.finite_range ω).subset (by
          rw [convexHullVertices_eq]
          exact extremePoints_convexHull_subset.trans Set.inter_subset_left)
      have hle_nat : (convexHullVertices (Set.range ω)).ncard ≤
          ∑ i : Fin (k' + 1), (convexHullVertices (Set.range ω ∩ T i)).ncard := by
        have h1 : (convexHullVertices (Set.range ω)).ncard ≤
            (⋃ i : Fin (k' + 1), convexHullVertices (Set.range ω ∩ T i)).ncard :=
          Set.ncard_le_ncard hcov (Set.finite_iUnion hfin)
        have hbiUnion : ∀ s : Finset (Fin (k' + 1)),
            (⋃ i ∈ s, convexHullVertices (Set.range ω ∩ T i)).ncard ≤
              ∑ i ∈ s, (convexHullVertices (Set.range ω ∩ T i)).ncard := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
        have h2 : (⋃ i : Fin (k' + 1), convexHullVertices (Set.range ω ∩ T i)).ncard ≤
            ∑ i : Fin (k' + 1), (convexHullVertices (Set.range ω ∩ T i)).ncard := by
          simpa using hbiUnion Finset.univ
        exact h1.trans h2
      exact_mod_cast hle_nat
    rw [expectedConvexHullVertices_eq]
    have hint_lhs := integrable_convexHullVertices_ncard hP0 hPtop n
    have hmono := integral_mono_ae hint_lhs (integrable_finsetSum _ fun i _ ↦ hint_i i)
      ((ae_range_subset_iidUniformMeasure hP_meas hP0 hPtop n).mono hpt)
    rw [integral_finsetSum _ fun i _ ↦ hint_i i] at hmono
    calc ∫ ω, ((convexHullVertices (Set.range ω)).ncard : ℝ) ∂(iidUniformMeasure P n)
        ≤ ∑ i : Fin (k' + 1), ∫ ω, ((convexHullVertices (Set.range ω ∩ T i)).ncard : ℝ)
            ∂(iidUniformMeasure P n) := hmono
      _ ≤ ∑ _i : Fin (k' + 1), (C * (Real.log (n : ℝ) + 1)) :=
          Finset.sum_le_sum fun i _ ↦ hsub_bound i
      _ = C * ((k' + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### Triangulation of an arbitrary positive-area convex `k`-gon -/

/-- Plücker-Cramer identity in `ℝ²`: `(det2 b c) • a + (det2 c a) • b + (det2 a b) • c = 0`. -/
private theorem det2_cramer_zero (a b c : Plane) :
    det2 b c • a + det2 c a • b + det2 a b • c = 0 := by
  ext i; fin_cases i
  · change (det2 b c • a + det2 c a • b + det2 a b • c) 0 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_eq]; ring
  · change (det2 b c • a + det2 c a • b + det2 a b • c) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2_eq]; ring

/-- Determinant identity for edge-offset `det2 (b - a) (c - a) = det2 b c + det2 a b - det2 a c`. -/
private theorem det2_sub_sub (a b c : Plane) :
    det2 (b - a) (c - a) = det2 b c + det2 a b - det2 a c := by
  simp only [det2_eq, PiLp.sub_apply]; ring

/-- Determinant antisymmetry `det2 b a = -det2 a b`. -/
private theorem det2_swap (a b : Plane) : det2 b a = -det2 a b := by
  simp only [det2_eq]; ring

/-- Angle of a planar vector `v` in `(-π, π]` via `Complex.arg`. -/
private noncomputable def vecArg (v : Plane) : ℝ :=
  Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)

private theorem vec_eq_norm_smul_unitDir_vecArg {v : Plane} (hv : v ≠ 0) :
    v = ‖v‖ • unitDir (vecArg v) := by
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hz_norm : ‖z‖ = ‖v‖ := by
    have hsq : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
      simp [z, Fin.sum_univ_two, pow_two]
    nlinarith [norm_nonneg z, norm_nonneg v]
  have hz_ne : z ≠ 0 := by
    intro h; apply hv; rw [← norm_eq_zero, ← hz_norm, h, norm_zero]
  ext i; fin_cases i
  · change v 0 = (‖v‖ • unitDir (vecArg v)) 0
    rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, vecArg, Complex.cos_arg hz_ne]
    have hre : z.re = v 0 := by simp [z]
    rw [hre, hz_norm]; field_simp [norm_ne_zero_iff.mpr hv]
  · change v 1 = (‖v‖ • unitDir (vecArg v)) 1
    rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, vecArg, Complex.sin_arg z]
    have him : z.im = v 1 := by simp [z]
    rw [him, hz_norm]; field_simp [norm_ne_zero_iff.mpr hv]

private theorem det2_smul_left (r : ℝ) (u v : Plane) : det2 (r • u) v = r * det2 u v := by
  simp only [det2_eq, PiLp.smul_apply, smul_eq_mul]; ring

private theorem det2_smul_right (r : ℝ) (u v : Plane) : det2 u (r • v) = r * det2 u v := by
  simp only [det2_eq, PiLp.smul_apply, smul_eq_mul]; ring

/-- Every positive-area convex `k`-gon `P = convexHull ℝ (Set.range v)` is a union of `m ≤ k`
non-degenerate triangles radiating from an interior point `p₀ ∈ interior P`. -/
private theorem exists_convex_polygon_triangulation {k : ℕ} (v : Fin k → Plane)
    (hpos : 0 < volume (convexHull ℝ (Set.range v))) :
    ∃ (m : ℕ), m ≤ k ∧ ∃ (a b c : Fin m → Plane),
      convexHull ℝ (Set.range v) = ⋃ i : Fin m, convexHull ℝ ({a i, b i, c i} : Set Plane) ∧
      ∀ i : Fin m, 0 < volume (convexHull ℝ ({a i, b i, c i} : Set Plane)) := by
  classical
  let P : Set Plane := convexHull ℝ (Set.range v)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hP_comp : IsCompact P := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    change 0 < volume P at hpos
    rw [hemp, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  -- Interior of `P` is nonempty since `0 < volume P`
  have haff_top : affineSpan ℝ P = ⊤ := by
    by_contra hne
    obtain ⟨q₀, hq₀⟩ := hP_ne
    have hdir_ne : (affineSpan ℝ P).direction ≠ ⊤ := by
      intro hdir
      apply hne
      ext x
      simp only [AffineSubspace.mem_top, iff_true]
      have h1 : x -ᵥ q₀ ∈ (affineSpan ℝ P).direction := by rw [hdir]; trivial
      simpa [vsub_vadd] using
        AffineSubspace.vadd_mem_of_mem_direction h1 (subset_affineSpan ℝ P hq₀)
    have hsub : P ⊆ (fun x ↦ x + q₀) '' ((affineSpan ℝ P).direction : Set Plane) := by
      intro x hx
      refine ⟨x - q₀, ?_, sub_add_cancel x q₀⟩
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hx)
        (subset_affineSpan ℝ P hq₀)
    have hvol0 : volume ((fun x ↦ x + q₀) '' ((affineSpan ℝ P).direction : Set Plane)) = 0 := by
      rw [Set.image_add_right, measure_preimage_add_right]
      exact Measure.addHaar_submodule volume (affineSpan ℝ P).direction hdir_ne
    exact hpos.ne' (measure_mono_null hsub hvol0)
  obtain ⟨p₀, hp₀_int⟩ := (hP_conv.interior_nonempty_iff_affineSpan_eq_top).mpr haff_top
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀_int)
  have hp₀P : p₀ ∈ P := interior_subset hp₀_int
  -- Extreme points `E ⊆ range v`, finite of card `m ≤ k`, with `P = convexHull ℝ E`
  let E : Set Plane := P.extremePoints ℝ
  have hE_sub : E ⊆ Set.range v := extremePoints_convexHull_subset
  have hE_fin : E.Finite := (Set.finite_range v).subset hE_sub
  have hP_eq_E : P = convexHull ℝ E := by
    have hkm := closure_convexHull_extremePoints hP_comp hP_conv
    have hcl : IsClosed (convexHull ℝ E) :=
      (Set.Finite.isCompact_convexHull (𝕜 := ℝ) hE_fin).isClosed
    rw [hcl.closure_eq] at hkm
    exact hkm.symm
  -- No extreme point equals `p₀`, and `vecArg (u - p₀)` is injective on `E`
  have hE_ne_p₀ : ∀ u ∈ E, u ≠ p₀ := by
    intro u hu heq
    subst heq
    have h1 : u + (ε / 2) • unitDir 0 ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]; linarith)
    have h2 : u - (ε / 2) • unitDir 0 ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]; linarith)
    have hopen : u ∈ openSegment ℝ (u + (ε / 2) • unitDir 0) (u - (ε / 2) • unitDir 0) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have hEq := (mem_extremePoints.mp hu).2 _ h1 _ h2 hopen
    have h0 : (ε / 2) • unitDir 0 = 0 := by
      have := congrArg (· - u) hEq.1
      simpa using this
    have := congrArg norm h0
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one, norm_zero] at this
    linarith
  have hE_arg_inj : Set.InjOn (fun u ↦ vecArg (u - p₀)) E := by
    intro u₁ hu₁ u₂ hu₂ harg
    dsimp only at harg
    have hne1 : u₁ - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ u₁ hu₁)
    have hne2 : u₂ - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ u₂ hu₂)
    have heq1 := vec_eq_norm_smul_unitDir_vecArg hne1
    have heq2 := vec_eq_norm_smul_unitDir_vecArg hne2
    rw [harg] at heq1
    have hr1 : 0 < ‖u₁ - p₀‖ := norm_pos_iff.mpr hne1
    have hr2 : 0 < ‖u₂ - p₀‖ := norm_pos_iff.mpr hne2
    by_cases hlt : ‖u₁ - p₀‖ < ‖u₂ - p₀‖
    · exfalso
      let t : ℝ := ‖u₁ - p₀‖ / ‖u₂ - p₀‖
      have ht0 : 0 < t := div_pos hr1 hr2
      have ht1 : t < 1 := (div_lt_one hr2).mpr hlt
      have hcomb : (1 - t) • p₀ + t • u₂ = u₁ := by
        have hsub : t • (u₂ - p₀) = u₁ - p₀ := by
          rw [heq2, heq1, smul_smul]; dsimp only [t]; rw [div_mul_cancel₀ _ hr2.ne']
        calc (1 - t) • p₀ + t • u₂ = p₀ + t • (u₂ - p₀) := by module
          _ = p₀ + (u₁ - p₀) := by rw [hsub]
          _ = u₁ := add_sub_cancel p₀ u₁
      have hEq := (mem_extremePoints.mp hu₁).2 p₀ hp₀P u₂ (mem_extremePoints.mp hu₂).1
        ⟨1 - t, t, by linarith, ht0, by ring, hcomb⟩
      exact hE_ne_p₀ u₁ hu₁ hEq.1.symm
    by_cases hgt : ‖u₂ - p₀‖ < ‖u₁ - p₀‖
    · exfalso
      let t : ℝ := ‖u₂ - p₀‖ / ‖u₁ - p₀‖
      have ht0 : 0 < t := div_pos hr2 hr1
      have ht1 : t < 1 := (div_lt_one hr1).mpr hgt
      have hcomb : (1 - t) • p₀ + t • u₁ = u₂ := by
        have hsub : t • (u₁ - p₀) = u₂ - p₀ := by
          calc t • (u₁ - p₀)
              = t • (‖u₁ - p₀‖ • unitDir (vecArg (u₂ - p₀))) := by conv_lhs => arg 2; rw [heq1]
            _ = (t * ‖u₁ - p₀‖) • unitDir (vecArg (u₂ - p₀)) := by rw [smul_smul]
            _ = ‖u₂ - p₀‖ • unitDir (vecArg (u₂ - p₀)) := by
                dsimp only [t]; rw [div_mul_cancel₀ _ hr1.ne']
            _ = u₂ - p₀ := heq2.symm
        calc (1 - t) • p₀ + t • u₁ = p₀ + t • (u₁ - p₀) := by module
          _ = p₀ + (u₂ - p₀) := by rw [hsub]
          _ = u₂ := add_sub_cancel p₀ u₂
      have hEq := (mem_extremePoints.mp hu₂).2 p₀ hp₀P u₁ (mem_extremePoints.mp hu₁).1
        ⟨1 - t, t, by linarith, ht0, by ring, hcomb⟩
      exact hE_ne_p₀ u₂ hu₂ hEq.1.symm
    · have hnorm_eq : ‖u₁ - p₀‖ = ‖u₂ - p₀‖ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      exact sub_left_inj.mp (heq1.trans (hnorm_eq ▸ heq2.symm))
  -- Enumerate `E` sorted strictly by `vecArg (u - p₀)`
  let Ef : Finset Plane := hE_fin.toFinset
  let Angs : Finset ℝ := Ef.image (fun u ↦ vecArg (u - p₀))
  let m : ℕ := Angs.card
  have hm_eq : m = Ef.card :=
    Finset.card_image_of_injOn (fun x hx y hy h ↦
      hE_arg_inj (hE_fin.mem_toFinset.mp hx) (hE_fin.mem_toFinset.mp hy) h)
  have hm_le_k : m ≤ k := by
    rw [hm_eq]
    have hsubf : Ef ⊆ Finset.univ.image v := fun x hx ↦ by
      rcases hE_sub (hE_fin.mem_toFinset.mp hx) with ⟨j, rfl⟩
      exact Finset.mem_image_of_mem v (Finset.mem_univ j)
    exact (Finset.card_le_card hsubf).trans
      ((Finset.card_image_le).trans (by simp))
  let emb : Fin m ↪o ℝ := Angs.orderEmbOfFin rfl
  have hex_u : ∀ i : Fin m, ∃ u ∈ Ef, vecArg (u - p₀) = emb i := by
    intro i
    have hmem : emb i ∈ Angs := Finset.orderEmbOfFin_mem Angs rfl i
    exact Finset.mem_image.mp hmem
  let u : Fin m → Plane := fun i ↦ Classical.choose (hex_u i)
  have hu_mem : ∀ i : Fin m, u i ∈ E := fun i ↦
    hE_fin.mem_toFinset.mp (Classical.choose_spec (hex_u i)).1
  have hu_arg : ∀ i : Fin m, vecArg (u i - p₀) = emb i := fun i ↦
    (Classical.choose_spec (hex_u i)).2
  have hu_range : Set.range u = E := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact hu_mem i
    · intro hx
      have hmem : vecArg (x - p₀) ∈ Angs :=
        Finset.mem_image_of_mem _ (hE_fin.mem_toFinset.mpr hx)
      obtain ⟨i, hi⟩ :=
        (Finset.range_orderEmbOfFin Angs rfl ▸ hmem : vecArg (x - p₀) ∈ Set.range emb)
      refine ⟨i, hE_arg_inj (hu_mem i) hx ?_⟩
      dsimp only
      rw [hu_arg i, hi]
  -- `m > 0` because `P = convexHull ℝ E` is nonempty
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    have hEemp : E = ∅ := by
      rw [← hu_range]; ext x; simp only [mem_range, mem_empty_iff_false, iff_false, not_exists]
      intro i; exact absurd i.2 (by omega)
    rw [hEemp, convexHull_empty] at hP_eq_E
    exact hP_ne.ne_empty hP_eq_E
  have : NeZero m := ⟨hm_pos.ne'⟩
  let nextI : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  -- For any `i : Fin m`, the cyclic angular gap from `u i` to `u (nextI i)` is strictly in `(0, π)`
  have harg_Ioc : ∀ i : Fin m, emb i ∈ Set.Ioc (-Real.pi) Real.pi := fun i ↦ by
    rw [← hu_arg i]; exact Complex.arg_mem_Ioc _
  let gap : Fin m → ℝ := fun i ↦
    if i.1 + 1 < m then emb (nextI i) - emb i else emb 0 + 2 * Real.pi - emb i
  have hgap_pos : ∀ i : Fin m, 0 < gap i := by
    intro i
    dsimp only [gap]
    split_ifs with hlt
    · have : i < nextI i := by
        change i.1 < (i.1 + 1) % m
        rw [Nat.mod_eq_of_lt hlt]; omega
      linarith [emb.strictMono this]
    · have h1 := (harg_Ioc 0).1
      have h2 := (harg_Ioc i).2
      linarith
  have hgap_lt_pi : ∀ i : Fin m, gap i < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    -- All `u j` lie in the closed half-plane `{y | inner ℝ w (y - p₀) ≤ 0}` for `w = unitDir (emb i
    -- + gap i / 2)`
    let w : Plane := unitDir (emb i + gap i / 2)
    have hhalf : ∀ j : Fin m, inner ℝ w (u j - p₀) ≤ 0 := by
      intro j
      have hne : u j - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u j) (hu_mem j))
      rw [vec_eq_norm_smul_unitDir_vecArg hne, hu_arg j, inner_smul_right,
        inner_unitDir_unitDir]
      refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
      -- Show `cos ((emb i + gap i / 2) - emb j) ≤ 0` by checking angular distance ≥ π / 2
      have hle_2pi : gap i ≤ 2 * Real.pi := by
        dsimp only [gap]
        split_ifs with hlt
        · linarith [(harg_Ioc i).1, (harg_Ioc (nextI i)).2]
        · have hi0 : (0 : Fin m) ≤ i := Fin.zero_le i
          have h0le : emb 0 ≤ emb i := emb.monotone hi0
          linarith
      -- `emb j` cannot lie in the open arc `(emb i, emb i + gap i)` (mod 2π)
      have hcos_nonpos : ∀ φ : ℝ, Real.pi / 2 ≤ φ → φ ≤ 3 * Real.pi / 2 → Real.cos φ ≤ 0 := by
        intro φ h1 h2
        by_cases hpi : φ ≤ Real.pi
        · rw [← Real.cos_pi_div_two]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
            ⟨by linarith, hpi⟩ h1
        · push Not at hpi
          have h1' : 2 * Real.pi - φ ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨by linarith, by linarith⟩
          rw [← Real.cos_two_pi_sub, ← Real.cos_pi_div_two]
          exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
            ⟨by linarith [h1'.1], h1'.2⟩ h1'.1
      dsimp only [gap] at hge hle_2pi ⊢
      split_ifs at hge hle_2pi ⊢ with hlt
      · have hnext_val : (nextI i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
        by_cases hj : j ≤ i
        · have hj_le : emb j ≤ emb i := emb.monotone hj
          have hd_lo : Real.pi / 2 ≤ (emb i + (emb (nextI i) - emb i) / 2) - emb j := by linarith
          have hgap_hi : emb (nextI i) - emb j < 2 * Real.pi := by
            linarith [(harg_Ioc j).1, (harg_Ioc (nextI i)).2]
          by_cases hd_hi : (emb i + (emb (nextI i) - emb i) / 2) - emb j ≤ 3 * Real.pi / 2
          · exact hcos_nonpos _ hd_lo hd_hi
          · push Not at hd_hi
            exfalso
            linarith
        · push Not at hj
          have hj_ge : nextI i ≤ j := by
            change (nextI i).1 ≤ j.1; rw [hnext_val]; exact Nat.succ_le_of_lt hj
          have hge_next : emb (nextI i) ≤ emb j := emb.monotone hj_ge
          have hshift : Real.cos ((emb i + (emb (nextI i) - emb i) / 2) - emb j) =
              Real.cos (emb j - (emb i + (emb (nextI i) - emb i) / 2)) := by
            rw [← Real.cos_neg]; congr 1; ring
          rw [hshift]
          have hlo : Real.pi / 2 ≤ emb j - (emb i + (emb (nextI i) - emb i) / 2) := by linarith
          have hhi : emb j - (emb i + (emb (nextI i) - emb i) / 2) ≤ 3 * Real.pi / 2 := by
            have h1 := (harg_Ioc j).2
            have h2 := (harg_Ioc i).1
            linarith
          exact hcos_nonpos _ hlo hhi
      · have hj_le : emb j ≤ emb i := emb.monotone (show j ≤ i from by
          change j.1 ≤ i.1; omega)
        have hj_ge : emb 0 ≤ emb j := emb.monotone (Fin.zero_le j)
        have hlo : Real.pi / 2 ≤ (emb i + (emb 0 + 2 * Real.pi - emb i) / 2) - emb j := by
          linarith
        have hhi : (emb i + (emb 0 + 2 * Real.pi - emb i) / 2) - emb j ≤ 3 * Real.pi / 2 := by
          linarith
        exact hcos_nonpos _ hlo hhi
    -- Contradiction with `p₀ + (ε/2) • w ∈ P`
    have hP_half : P ⊆ {y : Plane | inner ℝ w (y - p₀) ≤ 0} := by
      rw [hP_eq_E, ← hu_range]
      refine convexHull_min (by rintro _ ⟨j, rfl⟩; exact hhalf j) ?_
      intro x hx y hy a b ha hb hab
      change inner ℝ w (a • x + b • y - p₀) ≤ 0
      have hrew : a • x + b • y - p₀ = a • (x - p₀) + b • (y - p₀) := by
        calc a • x + b • y - p₀ = a • x + b • y - (a + b) • p₀ := by rw [hab, one_smul]
          _ = a • (x - p₀) + b • (y - p₀) := by module
      rw [hrew, inner_add_right, inner_smul_right, inner_smul_right]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
        (mul_nonpos_of_nonneg_of_nonpos hb hy)
    have hpt_in : p₀ + (ε / 2) • w ∈ P := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_unitDir, mul_one]; linarith)
    have hle0 := hP_half hpt_in
    change inner ℝ w (p₀ + (ε / 2) • w - p₀) ≤ 0 at hle0
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitDir,
      one_pow, mul_one] at hle0
    linarith
  -- Consecutive determinants `det2 (u i - p₀) (u (nextI i) - p₀) > 0`
  have hdet_pos : ∀ i : Fin m, 0 < det2 (u i - p₀) (u (nextI i) - p₀) := by
    intro i
    have hne1 : u i - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u i) (hu_mem i))
    have hne2 : u (nextI i) - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u (nextI i)) (hu_mem (nextI i)))
    rw [vec_eq_norm_smul_unitDir_vecArg hne1, vec_eq_norm_smul_unitDir_vecArg hne2,
      det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg i, hu_arg (nextI i)]
    have hsin_eq : Real.sin (emb (nextI i) - emb i) = Real.sin (gap i) := by
      dsimp only [gap]
      split_ifs with hlt
      · rfl
      · have h0 : nextI i = 0 := by
          ext; change (i.1 + 1) % m = 0
          have : i.1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [h0, show emb 0 + 2 * Real.pi - emb i = (emb 0 - emb i) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
    rw [hsin_eq]
    exact mul_pos (norm_pos_iff.mpr hne1)
      (mul_pos (norm_pos_iff.mpr hne2) (Real.sin_pos_of_pos_of_lt_pi (hgap_pos i) (hgap_lt_pi i)))
  -- Edge-supporting property (Plücker-Cramer lemma): for every `i j : Fin m`,
  -- `0 ≤ det2 ((u (nextI i) - p₀) - (u i - p₀)) ((u j - p₀) - (u i - p₀))`
  have hedge_ge : ∀ i j : Fin m,
      0 ≤ det2 ((u (nextI i) - p₀) - (u i - p₀)) ((u j - p₀) - (u i - p₀)) := by
    intro i j
    set a := u i - p₀
    set b := u (nextI i) - p₀
    set c := u j - p₀
    have hab : 0 < det2 a b := hdet_pos i
    by_cases hji : j = i
    · subst hji; simp [a, c, det2_eq]
    by_cases hjnext : j = nextI i
    · subst hjnext; simp only [b, c, det2_eq]; linarith
    by_contra hlt
    push Not at hlt
    rw [det2_sub_sub] at hlt
    -- `c` cannot lie in the closed cone `det2 a c ≥ 0 ∧ det2 c b ≥ 0`
    have hnot_cone : ¬ (0 ≤ det2 a c ∧ 0 ≤ det2 c b) := by
      rintro ⟨hac, hcb⟩
      have hne_a : a ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u i) (hu_mem i))
      have hne_b : b ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u (nextI i)) (hu_mem (nextI i)))
      have hne_c : c ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u j) (hu_mem j))
      rw [vec_eq_norm_smul_unitDir_vecArg hne_a, vec_eq_norm_smul_unitDir_vecArg hne_c,
        det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg i, hu_arg j] at hac
      rw [vec_eq_norm_smul_unitDir_vecArg hne_c, vec_eq_norm_smul_unitDir_vecArg hne_b,
        det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg j, hu_arg (nextI i)] at hcb
      have hsin1 : 0 ≤ Real.sin (emb j - emb i) :=
        nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hac (norm_pos_iff.mpr hne_a))
          (norm_pos_iff.mpr hne_c)
      have hsin2 : 0 ≤ Real.sin (emb (nextI i) - emb j) :=
        nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hcb (norm_pos_iff.mpr hne_c))
          (norm_pos_iff.mpr hne_b)
      -- Neither `sin (emb j - emb i) ≥ 0` nor `sin (emb (nextI i) - emb j) ≥ 0` can hold together
      -- when `j ≠ i, nextI i` and `gap i < π`!
      have hgap_i := hgap_lt_pi i
      dsimp only [gap] at hgap_i
      split_ifs at hgap_i with hlt_m
      · have hnext_val : (nextI i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt_m
        have hord : j < i ∨ nextI i < j := by
          have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
          have : j.1 ≠ i.1 + 1 := fun h ↦ hjnext (Fin.ext (by rw [hnext_val]; exact h))
          change j.1 < i.1 ∨ (nextI i).1 < j.1
          rw [hnext_val]; omega
        rcases hord with hjlt | hjgt
        · have hd1 : emb j < emb i := emb.strictMono hjlt
          have h1 : emb i - emb j < 2 * Real.pi := by linarith [(harg_Ioc j).1, (harg_Ioc i).2]
          by_cases hpi : emb i - emb j ≤ Real.pi
          · have : Real.sin (emb j - emb i) < 0 := by
              rw [show emb j - emb i = -(emb i - emb j) by ring, Real.sin_neg]
              have hne_pi : emb i - emb j < Real.pi := by
                by_contra heq_pi
                have hpi_eq : emb i - emb j = Real.pi := le_antisymm hpi (not_lt.mp heq_pi)
                -- Then `emb (nextI i) - emb j = π + gap i ∈ (π, 2π)`, so `sin < 0`!
                have hpos_g : 0 < emb (nextI i) - emb i := by
                  have : i < nextI i := by change i.1 < (nextI i).1; rw [hnext_val]; omega
                  linarith [emb.strictMono this]
                have hneg2 : Real.sin (emb (nextI i) - emb j) < 0 := by
                  rw [show emb (nextI i) - emb j = (emb (nextI i) - emb i) + Real.pi by linarith,
                    Real.sin_add_pi]
                  linarith [Real.sin_pos_of_pos_of_lt_pi hpos_g hgap_i]
                linarith
              linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) hne_pi]
            linarith
          · push Not at hpi
            have hlt2pi : emb (nextI i) - emb j < 2 * Real.pi := by
              linarith [(harg_Ioc j).1, (harg_Ioc (nextI i)).2]
            have hpos_g : 0 < emb (nextI i) - emb i := by
              have : i < nextI i := by change i.1 < (nextI i).1; rw [hnext_val]; omega
              linarith [emb.strictMono this]
            have hneg2 : Real.sin (emb (nextI i) - emb j) < 0 := by
              have : Real.sin (emb (nextI i) - emb j) =
                -Real.sin (emb (nextI i) - emb j - Real.pi) := by
                rw [← Real.sin_add_pi (emb (nextI i) - emb j - Real.pi)]; ring_nf
              rw [this]
              linarith [Real.sin_pos_of_pos_of_lt_pi (x := emb (nextI i) - emb j - Real.pi)
                (by linarith) (by linarith)]
            linarith
        · have hd2 : emb (nextI i) < emb j := emb.strictMono hjgt
          by_cases hpi : emb j - emb (nextI i) ≤ Real.pi
          · have : Real.sin (emb (nextI i) - emb j) < 0 := by
              rw [show emb (nextI i) - emb j = -(emb j - emb (nextI i)) by ring, Real.sin_neg]
              have hne_pi : emb j - emb (nextI i) < Real.pi := by
                by_contra heq_pi
                have hpi_eq : emb j - emb (nextI i) = Real.pi := le_antisymm hpi (not_lt.mp heq_pi)
                have hpos_g : 0 < emb (nextI i) - emb i := by
                  have : i < nextI i := by change i.1 < (nextI i).1; rw [hnext_val]; omega
                  linarith [emb.strictMono this]
                have hneg1 : Real.sin (emb j - emb i) < 0 := by
                  rw [show emb j - emb i = (emb (nextI i) - emb i) + Real.pi by linarith,
                    Real.sin_add_pi]
                  linarith [Real.sin_pos_of_pos_of_lt_pi hpos_g hgap_i]
                linarith
              linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) hne_pi]
            linarith
          · push Not at hpi
            have hlt2pi : emb j - emb i < 2 * Real.pi := by
              linarith [(harg_Ioc j).2, (harg_Ioc i).1]
            have hpos_g : 0 < emb (nextI i) - emb i := by
              have : i < nextI i := by change i.1 < (nextI i).1; rw [hnext_val]; omega
              linarith [emb.strictMono this]
            have hneg1 : Real.sin (emb j - emb i) < 0 := by
              have : Real.sin (emb j - emb i) = -Real.sin (emb j - emb i - Real.pi) := by
                rw [← Real.sin_add_pi (emb j - emb i - Real.pi)]; ring_nf
              rw [this]
              linarith [Real.sin_pos_of_pos_of_lt_pi (x := emb j - emb i - Real.pi)
                (by linarith) (by linarith)]
            linarith
      · -- Wrap-around case: `i.1 + 1 = m`, `nextI i = 0`, so `0 < j < i`
        have hnext0 : nextI i = 0 := by
          ext; change (i.1 + 1) % m = 0
          have : i.1 + 1 = m := by omega
          rw [this, Nat.mod_self]
        rw [hnext0] at hjnext hsin2
        have hj0 : (0 : Fin m) < j := by
          change 0 < j.1; have : j.1 ≠ 0 := fun h ↦ hjnext (Fin.ext h); omega
        have hji_lt : j < i := by
          change j.1 < i.1; have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega
        have hd0 : emb 0 < emb j := emb.strictMono hj0
        have hdi : emb j < emb i := emb.strictMono hji_lt
        by_cases hpi : emb i - emb j ≤ Real.pi
        · have : Real.sin (emb j - emb i) < 0 := by
            rw [show emb j - emb i = -(emb i - emb j) by ring, Real.sin_neg]
            have hne_pi : emb i - emb j < Real.pi := by
              by_contra heq_pi
              have hpi_eq : emb i - emb j = Real.pi := le_antisymm hpi (not_lt.mp heq_pi)
              have hneg2 : Real.sin (emb 0 - emb j) < 0 := by
                have hpos_g : 0 < emb 0 + 2 * Real.pi - emb i := by
                  linarith [(harg_Ioc 0).1, (harg_Ioc i).2]
                rw [show emb 0 - emb j = (emb 0 + 2 * Real.pi - emb i) - Real.pi by linarith,
                  Real.sin_sub_pi]
                linarith [Real.sin_pos_of_pos_of_lt_pi hpos_g hgap_i]
              linarith
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) hne_pi]
          linarith
        · push Not at hpi
          have hlt_pi2 : emb j - emb 0 < Real.pi := by linarith [(harg_Ioc 0).1, (harg_Ioc i).2]
          have hneg2 : Real.sin (emb 0 - emb j) < 0 := by
            rw [show emb 0 - emb j = -(emb j - emb 0) by ring, Real.sin_neg]
            linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi2]
          linarith
    -- From `hnot_cone`, either `det2 a c < 0` (putting `u i` strictly inside `conv{p₀, u (nextI i),
    -- u j}`)
    -- or `det2 b c > 0` (putting `u (nextI i)` strictly inside `conv{p₀, u i, u j}`).
    rw [not_and_or, not_le, not_le] at hnot_cone
    rcases hnot_cone with hac_neg | hcb_neg
    · have hbc_neg : det2 b c < 0 := by linarith
      have hden : 0 < -det2 b c := by linarith
      have hca_pos : 0 < det2 c a := by rw [det2_swap]; linarith
      have ht1 : 0 < det2 c a / (-det2 b c) := div_pos hca_pos hden
      have ht2 : 0 < det2 a b / (-det2 b c) := div_pos hab hden
      let s := det2 c a / (-det2 b c) + det2 a b / (-det2 b c)
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_lt1 : s < 1 := by
        dsimp only [s]; rw [← add_div, div_lt_one hden, det2_swap a c]; linarith
      let w : Plane := ((det2 c a / (-det2 b c)) / s) • u (nextI i) +
          ((det2 a b / (-det2 b c)) / s) • u j
      have hwP : w ∈ P := hP_conv (mem_extremePoints.mp (hu_mem (nextI i))).1
        (mem_extremePoints.mp (hu_mem j)).1 (div_nonneg ht1.le hs_pos.le)
        (div_nonneg ht2.le hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
      have hcomb : (1 - s) • p₀ + s • w = u i := by
        have hcram := det2_cramer_zero a b c
        have hsub : (-det2 b c) • a = det2 c a • b + det2 a b • c := by
          have : det2 b c • a + (det2 c a • b + det2 a b • c) = 0 := by
            rw [← add_assoc]; exact hcram
          calc (-det2 b c) • a = -(det2 b c • a) := by rw [neg_smul]
            _ = det2 c a • b + det2 a b • c := (eq_neg_of_add_eq_zero_right this).symm
        have ha_eq : a = (det2 c a / (-det2 b c)) • b + (det2 a b / (-det2 b c)) • c := by
          calc a = (-det2 b c)⁻¹ • ((-det2 b c) • a) := by
                rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
            _ = (-det2 b c)⁻¹ • (det2 c a • b + det2 a b • c) := by rw [hsub]
            _ = (det2 c a / (-det2 b c)) • b + (det2 a b / (-det2 b c)) • c := by
                simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (-det2 b c)⁻¹]
        have hsw : s • w = (det2 c a / (-det2 b c)) • u (nextI i) +
            (det2 a b / (-det2 b c)) • u j := by
          dsimp only [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
            mul_div_cancel₀ _ hs_pos.ne']
        rw [hsw]
        have h1 : (1 - s) • p₀ + ((det2 c a / (-det2 b c)) • u (nextI i) +
            (det2 a b / (-det2 b c)) • u j) =
            p₀ + ((det2 c a / (-det2 b c)) • b + (det2 a b / (-det2 b c)) • c) := by
          dsimp only [s, b, c]; module
        rw [h1, ← ha_eq]; dsimp only [a]; exact add_sub_cancel p₀ (u i)
      have hEq := (mem_extremePoints.mp (hu_mem i)).2 p₀ hp₀P w hwP
        ⟨1 - s, s, by linarith, hs_pos, by ring, hcomb⟩
      exact hE_ne_p₀ (u i) (hu_mem i) hEq.1.symm
    · have hbc_pos : 0 < det2 b c := by rw [det2_swap]; linarith
      have hac_pos : 0 < det2 a c := by linarith
      have ht1 : 0 < det2 b c / det2 a c := div_pos hbc_pos hac_pos
      have ht2 : 0 < det2 a b / det2 a c := div_pos hab hac_pos
      let s := det2 b c / det2 a c + det2 a b / det2 a c
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_lt1 : s < 1 := by
        dsimp only [s]; rw [← add_div, div_lt_one hac_pos]; linarith
      let w : Plane := ((det2 b c / det2 a c) / s) • u i +
          ((det2 a b / det2 a c) / s) • u j
      have hwP : w ∈ P := hP_conv (mem_extremePoints.mp (hu_mem i)).1
        (mem_extremePoints.mp (hu_mem j)).1 (div_nonneg ht1.le hs_pos.le)
        (div_nonneg ht2.le hs_pos.le) (by rw [← add_div, div_self hs_pos.ne'])
      have hcomb : (1 - s) • p₀ + s • w = u (nextI i) := by
        have hcram := det2_cramer_zero a b c
        have hsub : det2 a c • b = det2 b c • a + det2 a b • c := by
          have : (-det2 a c) • b + (det2 b c • a + det2 a b • c) = 0 := by
            rw [← det2_swap a c]; convert hcram using 1; abel
          calc det2 a c • b = -((-det2 a c) • b) := by rw [neg_smul, neg_neg]
            _ = det2 b c • a + det2 a b • c := (eq_neg_of_add_eq_zero_right this).symm
        have hb_eq : b = (det2 b c / det2 a c) • a + (det2 a b / det2 a c) • c := by
          calc b = (det2 a c)⁻¹ • (det2 a c • b) := by
                rw [smul_smul, inv_mul_cancel₀ hac_pos.ne', one_smul]
            _ = (det2 a c)⁻¹ • (det2 b c • a + det2 a b • c) := by rw [hsub]
            _ = (det2 b c / det2 a c) • a + (det2 a b / det2 a c) • c := by
                simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 a c)⁻¹]
        have hsw : s • w = (det2 b c / det2 a c) • u i + (det2 a b / det2 a c) • u j := by
          dsimp only [w]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
            mul_div_cancel₀ _ hs_pos.ne']
        rw [hsw]
        have h1 : (1 - s) • p₀ + ((det2 b c / det2 a c) • u i + (det2 a b / det2 a c) • u j) =
            p₀ + ((det2 b c / det2 a c) • a + (det2 a b / det2 a c) • c) := by
          dsimp only [s, a, c]; module
        rw [h1, ← hb_eq]; dsimp only [b]; exact add_sub_cancel p₀ (u (nextI i))
      have hEq := (mem_extremePoints.mp (hu_mem (nextI i))).2 p₀ hp₀P w hwP
        ⟨1 - s, s, by linarith, hs_pos, by ring, hcomb⟩
      exact hE_ne_p₀ (u (nextI i)) (hu_mem (nextI i)) hEq.1.symm
  -- Therefore `P` equals the union of the `m` triangles `conv {p₀, u i, u (nextI i)}`
  refine ⟨m, hm_le_k, fun _ ↦ p₀, u, fun i ↦ u (nextI i), ?_, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      by_cases hxp : x = p₀
      · subst hxp
        exact mem_iUnion.mpr ⟨⟨0, hm_pos⟩, subset_convexHull ℝ _ (by simp)⟩
      -- Find the cyclic sector `i : Fin m` containing `vecArg (x - p₀)`
      let θ : ℝ := vecArg (x - p₀)
      have hθ_Ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
      have hsector : ∃ i : Fin m,
          0 ≤ det2 (u i - p₀) (x - p₀) ∧ 0 ≤ det2 (x - p₀) (u (nextI i) - p₀) := by
        have hne_x : x - p₀ ≠ 0 := sub_ne_zero.mpr hxp
        by_cases hbelow : θ < emb 0 ∨ emb ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ ≤ θ
        · let i : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
          have hnext0 : nextI i = 0 := by
            ext; change ((m - 1) + 1) % m = 0
            rw [Nat.sub_add_cancel hm_pos, Nat.mod_self]
          refine ⟨i, ?_, ?_⟩
          · have hne_a : u i - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u i) (hu_mem i))
            rw [vec_eq_norm_smul_unitDir_vecArg hne_a, vec_eq_norm_smul_unitDir_vecArg hne_x,
              det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg i]
            refine mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ?_)
            have hgi := hgap_lt_pi i
            have hi_not : ¬ (i.1 + 1 < m) := by dsimp only [i]; omega
            simp only [gap, hi_not, ↓reduceIte] at hgi
            rcases hbelow with hlt0 | hge_last
            · rw [show θ - emb i = (θ + 2 * Real.pi - emb i) - 2 * Real.pi by ring,
                Real.sin_sub_two_pi]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_Ioc.1, (harg_Ioc i).2])
                (by linarith)
            · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
                (by linarith [hθ_Ioc.2, (harg_Ioc 0).1])
          · have hne_b : u (nextI i) - p₀ ≠ 0 :=
              sub_ne_zero.mpr (hE_ne_p₀ (u (nextI i)) (hu_mem (nextI i)))
            rw [vec_eq_norm_smul_unitDir_vecArg hne_x, vec_eq_norm_smul_unitDir_vecArg hne_b,
              det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg (nextI i), hnext0]
            refine mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ?_)
            have hgi := hgap_lt_pi i
            have hi_not : ¬ (i.1 + 1 < m) := by dsimp only [i]; omega
            simp only [gap, hi_not, ↓reduceIte] at hgi
            rcases hbelow with hlt0 | hge_last
            · exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
                (by linarith [hθ_Ioc.1, (harg_Ioc i).2])
            · rw [show emb 0 - θ = (emb 0 + 2 * Real.pi - θ) - 2 * Real.pi by ring,
                Real.sin_sub_two_pi]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ_Ioc.2, (harg_Ioc 0).1])
                (by linarith)
        · push Not at hbelow
          let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ emb j ≤ θ)
          have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbelow.1⟩⟩
          let i : Fin m := S.max' hSne
          have hi_le : emb i ≤ θ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hi_lt_last : i.1 + 1 < m := by
            by_contra hnot
            have hi_eq : i = ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ :=
              Fin.ext (by have := i.2; dsimp only; omega)
            rw [hi_eq] at hi_le
            linarith [hbelow.2]
          have hnext_val : (nextI i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi_lt_last
          have hle_next : θ < emb (nextI i) := by
            by_contra hge
            push Not at hge
            have hmem : nextI i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
            have hle_max : nextI i ≤ i := Finset.le_max' S (nextI i) hmem
            have : i.1 + 1 ≤ i.1 := by rw [← hnext_val]; exact hle_max
            omega
          have hgi := hgap_lt_pi i
          simp only [gap, hi_lt_last, ↓reduceIte] at hgi
          refine ⟨i, ?_, ?_⟩
          · have hne_a : u i - p₀ ≠ 0 := sub_ne_zero.mpr (hE_ne_p₀ (u i) (hu_mem i))
            rw [vec_eq_norm_smul_unitDir_vecArg hne_a, vec_eq_norm_smul_unitDir_vecArg hne_x,
              det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg i]
            exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
              (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
          · have hne_b : u (nextI i) - p₀ ≠ 0 :=
              sub_ne_zero.mpr (hE_ne_p₀ (u (nextI i)) (hu_mem (nextI i)))
            rw [vec_eq_norm_smul_unitDir_vecArg hne_x, vec_eq_norm_smul_unitDir_vecArg hne_b,
              det2_smul_left, det2_smul_right, det2_unitDir_unitDir, hu_arg (nextI i)]
            exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _)
              (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
      obtain ⟨i, hax, hxb⟩ := hsector
      refine mem_iUnion.mpr ⟨i, ?_⟩
      set a := u i - p₀
      set b := u (nextI i) - p₀
      have hab : 0 < det2 a b := hdet_pos i
      -- `x` satisfies the supporting edge inequality since `E` does and `P = convexHull ℝ E`
      have hx_edge : 0 ≤ det2 (b - a) ((x - p₀) - a) := by
        have hhalf : P ⊆ {y : Plane | 0 ≤ det2 (b - a) ((y - p₀) - a)} := by
          rw [hP_eq_E, ← hu_range]
          refine convexHull_min (by rintro _ ⟨j, rfl⟩; exact hedge_ge i j) ?_
          intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
          change 0 ≤ det2 (b - a) (((t₁ • y₁ + t₂ • y₂) - p₀) - a)
          have hrew : ((t₁ • y₁ + t₂ • y₂) - p₀) - a =
              t₁ • ((y₁ - p₀) - a) + t₂ • ((y₂ - p₀) - a) := by
            calc ((t₁ • y₁ + t₂ • y₂) - p₀) - a
                = (t₁ • y₁ + t₂ • y₂) - (t₁ + t₂) • (p₀ + a) := by rw [ht12, one_smul]; abel
              _ = t₁ • ((y₁ - p₀) - a) + t₂ • ((y₂ - p₀) - a) := by module
          have hlin : det2 (b - a) (t₁ • ((y₁ - p₀) - a) + t₂ • ((y₂ - p₀) - a)) =
              t₁ * det2 (b - a) ((y₁ - p₀) - a) + t₂ * det2 (b - a) ((y₂ - p₀) - a) := by
            simp only [det2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hrew, hlin]
          exact add_nonneg (mul_nonneg ht₁ hy₁) (mul_nonneg ht₂ hy₂)
        exact hhalf hx
      -- Express `x` as convex combination of `{p₀, u i, u (nextI i)}` via Cramer's rule
      let t₁ : ℝ := det2 (x - p₀) b / det2 a b
      let t₂ : ℝ := det2 a (x - p₀) / det2 a b
      let t₀ : ℝ := 1 - t₁ - t₂
      have ht₁ : 0 ≤ t₁ := div_nonneg hxb hab.le
      have ht₂ : 0 ≤ t₂ := div_nonneg hax hab.le
      have ht₀ : 0 ≤ t₀ := by
        dsimp only [t₀, t₁, t₂]
        rw [sub_sub, ← add_div, sub_nonneg, div_le_one hab]
        rw [det2_sub_sub, det2_swap (x - p₀) b] at hx_edge
        linarith
      have hx_eq : x = t₀ • p₀ + t₁ • u i + t₂ • u (nextI i) := by
        have hcram := det2_cramer_zero a b (x - p₀)
        have hx_sub : det2 a b • (x - p₀) = det2 (x - p₀) b • a + det2 a (x - p₀) • b := by
          have : -(det2 a b • (x - p₀)) = det2 b (x - p₀) • a + det2 (x - p₀) a • b :=
            (eq_neg_of_add_eq_zero_left hcram).symm
          calc det2 a b • (x - p₀) = -(det2 b (x - p₀) • a + det2 (x - p₀) a • b) := by
                rw [← this, neg_neg]
            _ = (-det2 b (x - p₀)) • a + (-det2 (x - p₀) a) • b := by
              rw [neg_add, neg_smul, neg_smul]
            _ = det2 (x - p₀) b • a + det2 a (x - p₀) • b := by
                rw [det2_swap (x - p₀) b, det2_swap a (x - p₀), neg_neg, neg_neg]
        have hx_lin : x - p₀ = t₁ • a + t₂ • b := by
          calc x - p₀ = (det2 a b)⁻¹ • (det2 a b • (x - p₀)) := by
                rw [smul_smul, inv_mul_cancel₀ hab.ne', one_smul]
            _ = (det2 a b)⁻¹ • (det2 (x - p₀) b • a + det2 a (x - p₀) • b) := by rw [hx_sub]
            _ = t₁ • a + t₂ • b := by
                simp only [t₁, t₂, smul_add, smul_smul, div_eq_inv_mul, mul_comm (det2 a b)⁻¹]
        calc x = p₀ + (x - p₀) := (add_sub_cancel p₀ x).symm
          _ = p₀ + (t₁ • a + t₂ • b) := by rw [hx_lin]
          _ = t₀ • p₀ + t₁ • u i + t₂ • u (nextI i) := by dsimp only [t₀, a, b]; module
      have hconvT := convex_convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane)
      have hp0T : p₀ ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have huiT : u i ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have hunT : u (nextI i) ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      rw [hx_eq]
      by_cases h12 : t₁ + t₂ = 0
      · have h1 : t₁ = 0 := by linarith
        have h2 : t₂ = 0 := by linarith
        have h0 : t₀ = 1 := by dsimp only [t₀]; linarith
        simpa [h0, h1, h2] using hp0T
      · have h12_pos : 0 < t₁ + t₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hmid : (t₁ / (t₁ + t₂)) • u i + (t₂ / (t₁ + t₂)) • u (nextI i) ∈
            convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
          hconvT huiT hunT (div_nonneg ht₁ h12_pos.le) (div_nonneg ht₂ h12_pos.le)
            (by field_simp [h12_pos.ne'])
        have hfull := hconvT hp0T hmid ht₀ h12_pos.le (by dsimp only [t₀]; ring)
        have hrew : t₀ • p₀ + (t₁ + t₂) •
            ((t₁ / (t₁ + t₂)) • u i + (t₂ / (t₁ + t₂)) • u (nextI i)) =
            t₀ • p₀ + t₁ • u i + t₂ • u (nextI i) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
            mul_div_cancel₀ _ h12_pos.ne', add_assoc]
        rwa [hrew] at hfull
    · refine iUnion_subset fun i ↦ convexHull_min ?_ hP_conv
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hp₀P
      · exact (mem_extremePoints.mp (hu_mem i)).1
      · exact (mem_extremePoints.mp (hu_mem (nextI i))).1
  · intro i
    have hdet_ne : det2 (u i - p₀) (u (nextI i) - p₀) ≠ 0 := (hdet_pos i).ne'
    -- `convexHull ℝ {p₀, u i, u (nextI i)}` has positive area via an affine equivalence from
    -- `stdTriangle`
    let e : Plane ≃ᵃ[ℝ] Plane :=
      let u₁ : Plane := u i - p₀
      let u₂ : Plane := u (nextI i) - p₀
      let D : ℝ := det2 u₁ u₂
      have hD_ne : D ≠ 0 := hdet_ne
      let L : Plane ≃ₗ[ℝ] Plane :=
        { toFun := fun x ↦ x 0 • u₁ + x 1 • u₂
          invFun := fun y ↦ EuclideanGeometry.planarPoint
            ((y 0 * u₂ 1 - y 1 * u₂ 0) / D) ((u₁ 0 * y 1 - u₁ 1 * y 0) / D)
          left_inv := fun x ↦ by
            ext l; fin_cases l
            · change EuclideanGeometry.planarPoint _ _ 0 = x 0
              rw [EuclideanGeometry.planarPoint_apply_zero]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              rw [div_eq_iff hD_ne]; dsimp only [D]; rw [det2_eq]; ring
            · change EuclideanGeometry.planarPoint _ _ 1 = x 1
              rw [EuclideanGeometry.planarPoint_apply_one]
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              rw [div_eq_iff hD_ne]; dsimp only [D]; rw [det2_eq]; ring
          right_inv := fun y ↦ by
            ext l; fin_cases l
            · change (_ • u₁ + _ • u₂) 0 = y 0
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              field_simp [hD_ne]; dsimp only [D]; rw [det2_eq]; ring
            · change (_ • u₁ + _ • u₂) 1 = y 1
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
              field_simp [hD_ne]; dsimp only [D]; rw [det2_eq]; ring
          map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun r x ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
      { toFun := fun x ↦ p₀ + L x
        invFun := fun y ↦ L.symm (y - p₀)
        left_inv := fun x ↦ by simp
        right_inv := fun y ↦ by simp
        linear := L
        map_vadd' := fun p w ↦ by
          simp only [vadd_eq_add]
          change p₀ + L (w + p) = L w + (p₀ + L p)
          rw [map_add]; abel }
    have himg : e '' stdTriangle ⊆ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_stdTriangle_iff] at hq
      have hconvT := convex_convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane)
      have hp0T : p₀ ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have huiT : u i ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have hunT : u (nextI i) ∈ convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have heq : e q = (1 - q 0 - q 1) • p₀ + q 0 • u i + q 1 • u (nextI i) := by
        change p₀ + (q 0 • (u i - p₀) + q 1 • (u (nextI i) - p₀)) = _
        module
      rw [heq]
      by_cases h01 : q 0 + q 1 = 0
      · have h0 : q 0 = 0 := by linarith
        have h1 : q 1 = 0 := by linarith
        simpa [h0, h1] using hp0T
      · have h01_pos : 0 < q 0 + q 1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
        have hmid : (q 0 / (q 0 + q 1)) • u i + (q 1 / (q 0 + q 1)) • u (nextI i) ∈
            convexHull ℝ ({p₀, u i, u (nextI i)} : Set Plane) :=
          hconvT huiT hunT (div_nonneg hq.1 h01_pos.le) (div_nonneg hq.2.1 h01_pos.le)
            (by field_simp [h01_pos.ne'])
        have hfull := hconvT hp0T hmid (by linarith : 0 ≤ 1 - q 0 - q 1) h01_pos.le (by ring)
        have hrew : (1 - q 0 - q 1) • p₀ + (q 0 + q 1) •
            ((q 0 / (q 0 + q 1)) • u i + (q 1 / (q 0 + q 1)) • u (nextI i)) =
            (1 - q 0 - q 1) • p₀ + q 0 • u i + q 1 • u (nextI i) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01_pos.ne',
            mul_div_cancel₀ _ h01_pos.ne', add_assoc]
        rwa [hrew] at hfull
    have hdet_e_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
      intro hz
      have hmul : LinearMap.det (e.linear.toLinearMap.comp e.symm.linear.toLinearMap) = 1 := by
        have : e.linear.toLinearMap.comp e.symm.linear.toLinearMap = LinearMap.id := by
          ext x; simp
        rw [this, LinearMap.det_id]
      rw [LinearMap.det_comp, hz, zero_mul] at hmul
      exact zero_ne_one hmul
    have hpos_img : 0 < volume (e '' stdTriangle) := by
      rw [volume_image_affineEquiv, volume_stdTriangle]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_e_ne)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    exact lt_of_lt_of_le hpos_img (measure_mono himg)

/-- **Theorem 2.6** (`main.tex:639-643`):
There exists a universal constant `C > 0` such that for every positive-area convex polygon
`P = convexHull ℝ (Set.range v)` with at most `k` vertices (`v : Fin k → Plane`, `0 < volume P`)
and every `n ≥ 1`, the expected number of vertices of the convex hull of `n` points chosen
uniformly and independently from `P` is at most `C * k * (log n + 1)`. -/
theorem theorem_polygon_vertices :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (v : Fin k → Plane),
      0 < volume (convexHull ℝ (Set.range v)) →
      ∀ n : ℕ, 1 ≤ n →
        expectedConvexHullVertices (convexHull ℝ (Set.range v)) n ≤
          C * (k : ℝ) * (Real.log (n : ℝ) + 1) := by
  obtain ⟨C, hC_pos, htri_poly⟩ := theorem_triangulated_polygon_vertices
  refine ⟨C, hC_pos, fun k v hpos n hn ↦ ?_⟩
  obtain ⟨m, hmk, a, b, c, hP, hvol⟩ := exists_convex_polygon_triangulation v hpos
  have h1 := htri_poly m a b c (convexHull ℝ (Set.range v)) hP hvol n hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hmkR : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
  have hfac_nn : 0 ≤ C * (Real.log (n : ℝ) + 1) := by positivity
  nlinarith

end Papers.arxiv_1111_5340
