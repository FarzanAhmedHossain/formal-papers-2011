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

public import Papers.arxiv_1111_5340.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Measurability, Integrability, and Efron's Theorem (Lemma 2.1)

This module establishes Borel measurability and integrability of the random hull areas and
vertex/boundary counts appearing in Har-Peled (`arXiv:1111.5340`), proves a unified product-measure
splitting lemma and abstract Efron inequality, and deduces **Lemma 2.1**
(`lemma:area:to:vertices`, `main.tex:341-350`, Efron's Theorem).

## Main results

* `isClosed_graph_convexHull`, `measurable_volume_real_convexHull`,
  `integrable_volume_real_convexHull`, `integrable_convexHullVertices_ncard`.
* `measurePreserving_eval_subSample`: independence of a single sample point `ω i` from a disjoint
  `k`-point subsample of `ω`.
* `efron_abstract_bound`: unified Efron inequality linking expected hull volume to expected
  boundary/vertex count.
* `lemma_area_to_vertices`: **Lemma 2.1** (`lemma:area:to:vertices`, `main.tex:341-350`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_1111_5340

/-! ### Product-measure subsampling and independence -/

/-- Drop coordinate `i` from an `(m + 1)`-tuple and keep the first `k ≤ m` remaining points. -/
def subSample {α : Type*} {m k : ℕ} (i : Fin (m + 1)) (hk : k ≤ m)
    (ω : Fin (m + 1) → α) : Fin k → α :=
  fun j ↦ ω (i.succAbove (Fin.castLE hk j))

/-- The range of a subsample is contained in the range of the full sample. -/
theorem range_subSample_subset {α : Type*} {m k : ℕ} (i : Fin (m + 1)) (hk : k ≤ m)
    (ω : Fin (m + 1) → α) :
    Set.range (subSample i hk ω) ⊆ Set.range ω := by
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove (Fin.castLE hk j), rfl⟩

/-- Prefix projection from `Fin m → α` to `Fin k → α` for `k ≤ m`. -/
def prefixSample {α : Type*} {m k : ℕ} (hk : k ≤ m) (η : Fin m → α) : Fin k → α :=
  fun j ↦ η (Fin.castLE hk j)

/-- The range of a prefix sample is contained in the range of the full sample. -/
theorem range_prefixSample_subset {α : Type*} {m k : ℕ} (hk : k ≤ m) (η : Fin m → α) :
    Set.range (prefixSample hk η) ⊆ Set.range η := by
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE hk j, rfl⟩

/-- Taking a prefix of `k ≤ m` i.i.d. uniform points is measure-preserving. -/
theorem measurePreserving_prefixSample {d m k : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (hk : k ≤ m) :
    MeasurePreserving (prefixSample hk) (iidUniformMeasure C m) (iidUniformMeasure C k) := by
  have hprob : IsProbabilityMeasure (uniformMeasure C) :=
    isProbabilityMeasure_uniformMeasure h0 htop
  let p : Fin m → Prop := fun j ↦ j.1 < k
  let e1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin m ↦ uniformMeasure C) p
  let e2 := MeasureTheory.measurePreserving_fst
    (μ := Measure.pi (fun _ : {j : Fin m // p j} ↦ uniformMeasure C))
    (ν := Measure.pi (fun _ : {j : Fin m // ¬ p j} ↦ uniformMeasure C))
  let equivIdx : {j : Fin m // p j} ≃ Fin k :=
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun j ↦ ⟨Fin.castLE hk j, j.2⟩
      left_inv := fun j ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  let e3 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin k ↦ uniformMeasure C) equivIdx
  have hcomp : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) equivIdx) ∘
        Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) p))
      (iidUniformMeasure C m) (iidUniformMeasure C k) := by
    rw [iidUniformMeasure_eq_pi, iidUniformMeasure_eq_pi]
    exact e3.comp (e2.comp e1)
  have hfun : ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) equivIdx) ∘
      Prod.fst ∘ (MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) p)) = prefixSample hk := by
    funext η j
    change (Equiv.piCongrLeft (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) equivIdx)
      (fun x : {j : Fin m // p j} ↦ η x.1) j = η (Fin.castLE hk j)
    simpa [equivIdx] using Equiv.piCongrLeft_apply_apply
      (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) equivIdx
      (fun x : {j : Fin m // p j} ↦ η x.1) (equivIdx.symm j)
  rwa [hfun] at hcomp

/-- In an `(m + 1)`-point i.i.d. uniform sample, coordinate `ω i` and a disjoint `k`-point
subsample (`k ≤ m`) are independent with product law `(uniformMeasure C).prod
(iidUniformMeasure C k)`. -/
theorem measurePreserving_eval_subSample {d m k : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (i : Fin (m + 1)) (hk : k ≤ m) :
    MeasurePreserving (fun ω ↦ (ω i, subSample i hk ω))
      (iidUniformMeasure C (m + 1)) ((uniformMeasure C).prod (iidUniformMeasure C k)) := by
  have hprob : IsProbabilityMeasure (uniformMeasure C) :=
    isProbabilityMeasure_uniformMeasure h0 htop
  have hprobM : IsProbabilityMeasure (iidUniformMeasure C m) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop m
  have hprobK : IsProbabilityMeasure (iidUniformMeasure C k) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop k
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) i)
      (iidUniformMeasure C (m + 1))
      ((uniformMeasure C).prod (iidUniformMeasure C m)) := by
    rw [iidUniformMeasure_eq_pi, iidUniformMeasure_eq_pi]
    exact MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ uniformMeasure C) i
  have h2 : MeasurePreserving (Prod.map id (prefixSample hk))
      ((uniformMeasure C).prod (iidUniformMeasure C m))
      ((uniformMeasure C).prod (iidUniformMeasure C k)) :=
    (MeasurePreserving.id (uniformMeasure C)).prod (measurePreserving_prefixSample h0 htop hk)
  have hcomp := h2.comp h1
  have hfun : (Prod.map id (prefixSample hk) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) i) =
      (fun ω ↦ (ω i, subSample i hk ω)) := by
    funext ω
    rfl
  rwa [hfun] at hcomp

/-! ### Convex-hull measurability and integrability -/

/-- The standard probability simplex in `ℝⁿ` is compact. -/
private theorem isCompact_stdSimplex (n : ℕ) :
    IsCompact {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  have hsub : {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ⊆
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
    intro w ⟨h0, hsum⟩ i _
    refine ⟨h0 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin n, w j :=
      Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
    linarith
  have hclosed : IsClosed {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    have h1 : IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
      have : {w : Fin n → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i} := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).of_isClosed_subset hclosed hsub

/-- Characterization of `x ∈ convexHull ℝ (Set.range ω)` via weights in the standard simplex. -/
theorem mem_convexHull_range_iff {d n : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (Set.range ω) ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • ω i = x := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hwsum, rfl⟩
    classical
    refine ⟨fun i ↦ if i ∈ s then w i else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hw0 i hi
      · exact le_rfl
    · simpa [Finset.sum_ite, Finset.filter_mem_eq_inter] using hwsum
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum]
      simp only [ite_smul, zero_smul, Finset.sum_ite, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const_zero, add_zero]
  · rintro ⟨w, hw0, hwsum, rfl⟩
    refine ⟨Finset.univ, w, fun i _ ↦ hw0 i, hwsum, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwsum]

/-- The incidence graph `{(ω, x) | x ∈ convexHull ℝ (Set.range ω)}` is closed. -/
theorem isClosed_graph_convexHull (d n : ℕ) :
    IsClosed {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ convexHull ℝ (Set.range p.1)} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  have hw : ∀ k, ∃ w : Fin n → ℝ, ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧
      ∑ i, w i • (u k).1 i = (u k).2 := by
    intro k
    obtain ⟨w, h0, hsum, heq⟩ := (mem_convexHull_range_iff (u k).1 (u k).2).mp (hu k)
    exact ⟨w, ⟨h0, hsum⟩, heq⟩
  choose w hwmem hweq using hw
  obtain ⟨w₀, hw₀mem, φ, hφmono, hφlim⟩ := (isCompact_stdSimplex n).tendsto_subseq hwmem
  have h1 : Tendsto (fun k ↦ ∑ i, w (φ k) i • (u (φ k)).1 i) atTop
      (𝓝 (∑ i, w₀ i • p.1 i)) := by
    have hcont : Continuous (fun q : (Fin n → ℝ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ∑ i, q.1 i • q.2 i) := by fun_prop
    have hpair : Tendsto (fun k ↦ (w (φ k), (u (φ k)).1)) atTop (𝓝 (w₀, p.1)) :=
      hφlim.prodMk_nhds ((continuous_fst.tendsto p).comp (hlim.comp hφmono.tendsto_atTop))
    exact (hcont.tendsto (w₀, p.1)).comp hpair
  have h2 : Tendsto (fun k ↦ ∑ i, w (φ k) i • (u (φ k)).1 i) atTop (𝓝 p.2) := by
    have heq' : (fun k ↦ ∑ i, w (φ k) i • (u (φ k)).1 i) = (fun k ↦ (u (φ k)).2) := by
      funext k; exact hweq (φ k)
    rw [heq']
    exact (continuous_snd.tendsto p).comp (hlim.comp hφmono.tendsto_atTop)
  have heq0 : ∑ i, w₀ i • p.1 i = p.2 := tendsto_nhds_unique h1 h2
  exact (mem_convexHull_range_iff p.1 p.2).mpr ⟨w₀, hw₀mem.1, hw₀mem.2, heq0⟩

/-- If `{(ω, x) | x ∈ H (Set.range ω)}` is measurable, then `ω ↦ volume (H (Set.range ω))`
is measurable. -/
theorem measurable_volume_of_measurable_graph {d n : ℕ}
    {H : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    (hgraph : MeasurableSet {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ H (Set.range p.1)}) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ volume (H (Set.range ω))) := by
  have hind : Measurable (Set.indicator
      {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ H (Set.range p.1)} (fun _ ↦ (1 : ℝ≥0∞))) :=
    measurable_const.indicator hgraph
  have hl := hind.lintegral_prod_right' (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have heq : (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ x, Set.indicator {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        p.2 ∈ H (Set.range p.1)} (fun _ ↦ (1 : ℝ≥0∞)) (ω, x) ∂volume) =
      (fun ω ↦ volume (H (Set.range ω))) := by
    funext ω
    have hslice : MeasurableSet (H (Set.range ω)) :=
      hgraph.preimage (measurable_const.prodMk measurable_id)
    have hpt : (fun x ↦ Set.indicator
        {p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
          p.2 ∈ H (Set.range p.1)} (fun _ ↦ (1 : ℝ≥0∞)) (ω, x)) =
        Set.indicator (H (Set.range ω)) (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ H (Set.range ω) <;> simp [hx]
    rw [hpt, lintegral_indicator_const hslice, one_mul]
  rwa [heq] at hl

/-- `ω ↦ volume.real (convexHull ℝ (Set.range ω))` is measurable. -/
theorem measurable_volume_real_convexHull (d n : ℕ) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      volume.real (convexHull ℝ (Set.range ω))) :=
  ENNReal.measurable_toReal.comp
    (measurable_volume_of_measurable_graph (isClosed_graph_convexHull d n).measurableSet)

/-- `ω ↦ volume.real (convexHull ℝ (Set.range ω))` is integrable on any bounded measurable convex
set `C` of positive volume. -/
theorem integrable_volume_real_convexHull {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hconv : Convex ℝ C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞)
    (n : ℕ) :
    Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      volume.real (convexHull ℝ (Set.range ω))) (iidUniformMeasure C n) := by
  have hprob : IsProbabilityMeasure (iidUniformMeasure C n) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop n
  refine Integrable.of_bound (measurable_volume_real_convexHull d n).aestronglyMeasurable
    (volume.real C) ?_
  filter_upwards [ae_range_subset_iidUniformMeasure hC h0 htop n] with ω hω
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (convexHull_min hω hconv) htop

/-- Upper bound `(Set.range ω).ncard ≤ n` for `ω : Fin n → α`. -/
theorem ncard_range_fin_le {α : Type*} {n : ℕ} (ω : Fin n → α) :
    (Set.range ω).ncard ≤ n := by
  classical
  have hreq : Set.range ω = ((Finset.univ.image ω : Finset α) : Set α) := by
    ext x; simp
  rw [hreq, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

/-- For a finite point set `range ω`, `ω i` is NOT an extreme point of `convexHull ℝ (range ω)`
iff `ω i` lies in the convex hull of `{ω j | ω j ≠ ω i}`. -/
private theorem not_mem_extremePoints_convexHull_range_iff {d n : ℕ}
    (ω : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    ω i ∉ convexHullVertices (Set.range ω) ↔
      ω i ∈ convexHull ℝ (ω '' {j : Fin n | ω j ≠ ω i}) := by
  classical
  constructor
  · intro hnot
    rw [convexHullVertices_eq, mem_extremePoints] at hnot
    push Not at hnot
    have hmem : ω i ∈ convexHull ℝ (Set.range ω) := subset_convexHull ℝ _ ⟨i, rfl⟩
    obtain ⟨y, hy, z, hz, hopen, hne⟩ := hnot hmem
    obtain ⟨wy, hwy0, hwysum, rfl⟩ := (mem_convexHull_range_iff ω y).mp hy
    obtain ⟨wz, hwz0, hwzsum, rfl⟩ := (mem_convexHull_range_iff ω z).mp hz
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
    let J : Finset (Fin n) := Finset.univ.filter (fun j ↦ ω j ≠ ω i)
    let K : Finset (Fin n) := Finset.univ.filter (fun j ↦ ω j = ω i)
    have hJK : Disjoint J K := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hJKu : J ∪ K = Finset.univ := by
      ext j
      by_cases hj : ω j = ω i <;> simp [J, K, hj]
    let c : Fin n → ℝ := fun j ↦ a * wy j + b * wz j
    have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by
      dsimp only [c]; nlinarith [hwy0 j, hwz0 j]
    have hcsum : ∑ j : Fin n, c j = 1 := by
      simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum, hwysum, hwzsum]
      linarith
    have hceq : ∑ j : Fin n, c j • ω j = ω i := by
      have : ∑ j : Fin n, c j • ω j =
          a • (∑ j : Fin n, wy j • ω j) + b • (∑ j : Fin n, wz j • ω j) := by
        simp only [c, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, hcomb]
    have hKsum_lt : ∑ j ∈ K, c j < 1 := by
      by_contra hge
      push Not at hge
      have hJzero : ∑ j ∈ J, c j = 0 := by
        have hsplit : ∑ j ∈ J, c j + ∑ j ∈ K, c j = 1 := by
          rw [← Finset.sum_union hJK, hJKu, hcsum]
        have hJnn : 0 ≤ ∑ j ∈ J, c j := Finset.sum_nonneg fun j _ ↦ hc0 j
        linarith
      have hcz : ∀ j ∈ J, c j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hc0 j)).mp hJzero
      have hwyz : ∀ j ∈ J, wy j = 0 := by
        intro j hj
        have := hcz j hj
        dsimp only [c] at this
        nlinarith [hwy0 j, hwz0 j]
      have hwzz : ∀ j ∈ J, wz j = 0 := by
        intro j hj
        have := hcz j hj
        dsimp only [c] at this
        nlinarith [hwy0 j, hwz0 j]
      have hysumK : ∑ j ∈ K, wy j = 1 := by
        have hsplit : ∑ j ∈ J, wy j + ∑ j ∈ K, wy j = 1 := by
          rw [← Finset.sum_union hJK, hJKu, hwysum]
        have hJz : ∑ j ∈ J, wy j = 0 := Finset.sum_eq_zero hwyz
        linarith
      have hzsumK : ∑ j ∈ K, wz j = 1 := by
        have hsplit : ∑ j ∈ J, wz j + ∑ j ∈ K, wz j = 1 := by
          rw [← Finset.sum_union hJK, hJKu, hwzsum]
        have hJz : ∑ j ∈ J, wz j = 0 := Finset.sum_eq_zero hwzz
        linarith
      have hy_eq : ∑ j : Fin n, wy j • ω j = ω i := by
        rw [← hJKu, Finset.sum_union hJK]
        have h1 : ∑ j ∈ J, wy j • ω j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hwyz j hj, zero_smul]
        have h2 : ∑ j ∈ K, wy j • ω j = (∑ j ∈ K, wy j) • ω i := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        rw [h1, zero_add, h2, hysumK, one_smul]
      have hz_eq : ∑ j : Fin n, wz j • ω j = ω i := by
        rw [← hJKu, Finset.sum_union hJK]
        have h1 : ∑ j ∈ J, wz j • ω j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hwzz j hj, zero_smul]
        have h2 : ∑ j ∈ K, wz j • ω j = (∑ j ∈ K, wz j) • ω i := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        rw [h1, zero_add, h2, hzsumK, one_smul]
      exact hne hy_eq hz_eq
    have hJpos : 0 < ∑ j ∈ J, c j := by
      have hsplit : ∑ j ∈ J, c j + ∑ j ∈ K, c j = 1 := by
        rw [← Finset.sum_union hJK, hJKu, hcsum]
      linarith
    have hcombJ : ∑ j ∈ J, (c j / ∑ k ∈ J, c k) • ω j = ω i := by
      have hsplit : ∑ j ∈ J, c j • ω j + ∑ j ∈ K, c j • ω j = ω i := by
        rw [← Finset.sum_union hJK, hJKu, hceq]
      have hKterm : ∑ j ∈ K, c j • ω j = (∑ j ∈ K, c j) • ω i := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [(Finset.mem_filter.mp hj).2]
      have hJeq : ∑ j ∈ J, c j • ω j = (∑ k ∈ J, c k) • ω i := by
        have hsumsplit : ∑ j ∈ J, c j + ∑ j ∈ K, c j = 1 := by
          rw [← Finset.sum_union hJK, hJKu, hcsum]
        have h1 : ∑ j ∈ J, c j • ω j = ω i - (∑ j ∈ K, c j) • ω i := by
          rw [← hKterm]; exact eq_sub_of_add_eq hsplit
        calc ∑ j ∈ J, c j • ω j
            = (1 : ℝ) • ω i - (∑ j ∈ K, c j) • ω i := by rw [one_smul]; exact h1
          _ = (1 - ∑ j ∈ K, c j) • ω i := (sub_smul _ _ _).symm
          _ = (∑ k ∈ J, c k) • ω i := by congr 1; linarith
      calc ∑ j ∈ J, (c j / ∑ k ∈ J, c k) • ω j
          = (∑ k ∈ J, c k)⁻¹ • ∑ j ∈ J, c j • ω j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_eq_inv_mul, mul_smul]
        _ = (∑ k ∈ J, c k)⁻¹ • ((∑ k ∈ J, c k) • ω i) := by rw [hJeq]
        _ = ω i := by rw [smul_smul, inv_mul_cancel₀ hJpos.ne', one_smul]
    have hres : ∑ j ∈ J, (c j / ∑ k ∈ J, c k) • ω j ∈
        convexHull ℝ (ω '' {j : Fin n | ω j ≠ ω i}) := by
      refine Convex.sum_mem (convex_convexHull ℝ _) (fun j _ ↦ div_nonneg (hc0 j) hJpos.le) ?_ ?_
      · rw [← Finset.sum_div, div_self hJpos.ne']
      · intro j hj
        exact subset_convexHull ℝ _ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
    rwa [hcombJ] at hres
  · intro hmem hext
    have hsub : ω '' {j : Fin n | ω j ≠ ω i} ⊆ Set.range ω := by
      rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    have hconv_sub : convexHull ℝ (ω '' {j : Fin n | ω j ≠ ω i}) ⊆ convexHull ℝ (Set.range ω) :=
      convexHull_mono hsub
    have hext2 : ω i ∈ (convexHull ℝ (ω '' {j : Fin n | ω j ≠ ω i})).extremePoints ℝ := by
      rw [convexHullVertices_eq, mem_extremePoints] at hext
      rw [mem_extremePoints]
      refine ⟨hmem, fun y hy z hz hopen ↦ hext.2 y (hconv_sub hy) z (hconv_sub hz) hopen⟩
    have hmem2 := extremePoints_convexHull_subset hext2
    rcases hmem2 with ⟨j, hj, hjeq⟩
    exact hj hjeq

/-- For each `i : Fin n`, the event `{ω | ω i ∈ convexHullVertices (Set.range ω)}` is measurable. -/
theorem measurableSet_mem_convexHullVertices (d n : ℕ) (i : Fin n) :
    MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin d) |
      ω i ∈ convexHullVertices (Set.range ω)} := by
  rw [← MeasurableSet.compl_iff]
  have hcompl : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
      ω i ∈ convexHullVertices (Set.range ω)}ᶜ =
      ⋃ J : Finset (Fin n),
        ({ω : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j ∈ J, ω j ≠ ω i} ∩
         {ω : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j ∉ J, ω j = ω i} ∩
         {ω : Fin n → EuclideanSpace ℝ (Fin d) |
            ω i ∈ convexHull ℝ (Set.range (fun j : J ↦ ω j.1))}) := by
    classical
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, not_mem_extremePoints_convexHull_range_iff,
      mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      refine ⟨Finset.univ.filter (fun j ↦ ω j ≠ ω i), ⟨?_, ?_⟩, ?_⟩
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj
      · convert h using 2
        ext x
        simp [Finset.mem_filter]
    · rintro ⟨J, ⟨hne, heq⟩, hmem⟩
      convert hmem using 2
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hjJ : j ∈ J := by
          by_contra hnot
          exact hj (heq j hnot)
        exact ⟨⟨j, hjJ⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        exact ⟨j, hne j hj, rfl⟩
  rw [hcompl]
  refine MeasurableSet.iUnion fun J ↦ ?_
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · have : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j ∈ J, ω j ≠ ω i} =
        ⋂ j ∈ J, {ω | ω j ≠ ω i} := by ext ω; simp
    rw [this]
    exact MeasurableSet.biInter J.countable_toSet fun j _ ↦
      (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet
  · have : {ω : Fin n → EuclideanSpace ℝ (Fin d) | ∀ j ∉ J, ω j = ω i} =
        ⋂ j ∈ (Finset.univ \ J), {ω | ω j = ω i} := by ext ω; simp
    rw [this]
    exact MeasurableSet.biInter (Finset.univ \ J).countable_toSet fun j _ ↦
      (isClosed_eq (continuous_apply j) (continuous_apply i)).measurableSet
  · let e : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    have hset : {ω : Fin n → EuclideanSpace ℝ (Fin d) |
        ω i ∈ convexHull ℝ (Set.range (fun j : J ↦ ω j.1))} =
        (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦ (fun k : Fin J.card ↦ ω (e k).1, ω i)) ⁻¹'
          {p : (Fin J.card → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
            p.2 ∈ convexHull ℝ (Set.range p.1)} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq]
      have hrange : Set.range (fun k : Fin J.card ↦ ω (e k).1) =
          Set.range (fun j : J ↦ ω j.1) := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨e k, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨e.symm j, by simp⟩
      rw [hrange]
    rw [hset]
    refine (isClosed_graph_convexHull d J.card).measurableSet.preimage ?_
    exact (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k).1).prodMk
      (measurable_pi_apply i)

/-- The cardinality `(convexHullVertices (Set.range ω)).ncard` is measurable in `ω`. -/
theorem measurable_convexHullVertices_ncard (d n : ℕ) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((convexHullVertices (Set.range ω)).ncard : ℝ)) := by
  have heq : (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((convexHullVertices (Set.range ω)).ncard : ℝ)) =
      fun ω ↦ ∑ i : Fin n,
        Set.indicator ({ω | ω i ∈ convexHullVertices (Set.range ω)} ∩
          ⋂ j : Fin n, if j < i then {ω | ω j ≠ ω i} else Set.univ) (fun _ ↦ (1 : ℝ)) ω := by
    classical
    funext ω
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦
      ω i ∈ convexHullVertices (Set.range ω) ∧ ∀ j : Fin n, j < i → ω j ≠ ω i)
    have hsum' : ∑ i : Fin n,
        Set.indicator ({ω | ω i ∈ convexHullVertices (Set.range ω)} ∩
          ⋂ j : Fin n, if j < i then {ω | ω j ≠ ω i} else Set.univ) (fun _ ↦ (1 : ℝ)) ω =
        (S.card : ℝ) := by
      have : ∀ i : Fin n,
          Set.indicator ({ω | ω i ∈ convexHullVertices (Set.range ω)} ∩
            ⋂ j : Fin n, if j < i then {ω | ω j ≠ ω i} else Set.univ) (fun _ ↦ (1 : ℝ)) ω =
          if i ∈ S then (1 : ℝ) else 0 := by
        intro i
        simp only [Set.indicator_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
        congr 1
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, propext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j hj ↦ ?_⟩
          have h2j := h2 j
          simp only [hj, ↓reduceIte, mem_ofPred_eq] at h2j
          exact h2j
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun j ↦ ?_⟩
          split_ifs with hj
          · exact h2 j hj
          · trivial
      simp_rw [this, Finset.sum_boole]
      simp
    rw [hsum']
    congr 1
    have hbij : (S.image ω : Set (EuclideanSpace ℝ (Fin d))) =
        convexHullVertices (Set.range ω) := by
      ext x
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨hi, _⟩, rfl⟩; exact hi
      · intro hx
        have hxrange : x ∈ Set.range ω := by
          rw [convexHullVertices_eq] at hx
          exact extremePoints_convexHull_subset hx
        have hne : (Finset.univ.filter (fun j : Fin n ↦ ω j = x)).Nonempty := by
          rcases hxrange with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        let i := (Finset.univ.filter (fun j : Fin n ↦ ω j = x)).min' hne
        have hi_mem : ω i = x := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        refine ⟨i, ⟨hi_mem.symm ▸ hx, fun j hj hjeq ↦ ?_⟩, hi_mem⟩
        have hj_in : j ∈ Finset.univ.filter (fun j : Fin n ↦ ω j = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjeq.trans hi_mem⟩
        exact not_le_of_gt hj (Finset.min'_le _ _ hj_in)
    have hinj : Set.InjOn ω (S : Set (Fin n)) := by
      intro i hi j hj hEq
      have hi' := (Finset.mem_filter.mp hi).2.2
      have hj' := (Finset.mem_filter.mp hj).2.2
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hj' i hlt hEq)
      · rfl
      · exact False.elim (hi' j hgt hEq.symm)
    rw [← hbij, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator ?_
  refine (measurableSet_mem_convexHullVertices d n i).inter ?_
  refine MeasurableSet.iInter fun j ↦ ?_
  split_ifs
  · exact (isClosed_eq (continuous_apply j) (continuous_apply i)).isOpen_compl.measurableSet
  · exact MeasurableSet.univ

/-- `(convexHullVertices (Set.range ω)).ncard` is integrable under `iidUniformMeasure C n`. -/
theorem integrable_convexHullVertices_ncard {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (n : ℕ) :
    Integrable (fun ω : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((convexHullVertices (Set.range ω)).ncard : ℝ)) (iidUniformMeasure C n) := by
  have hprob : IsProbabilityMeasure (iidUniformMeasure C n) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop n
  refine Integrable.of_bound (measurable_convexHullVertices_ncard d n).aestronglyMeasurable
    (n : ℝ) ?_
  refine ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hsub : convexHullVertices (Set.range ω) ⊆ Set.range ω := by
    rw [convexHullVertices_eq]; exact extremePoints_convexHull_subset
  have hle : (convexHullVertices (Set.range ω)).ncard ≤ (Set.range ω).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_range ω)
  exact_mod_cast hle.trans (ncard_range_fin_le ω)

/-! ### Abstract Efron inequality and Lemma 2.1 -/

/-- Unified Efron inequality: for any measurable set `C ⊆ ℝᵈ` with `0 < volume C < ∞`, any
monotone hull `H` with measurable incidence graph, and any boundary/vertex selection
`B ω ⊆ Set.range ω` whose membership implies `x ∉ H (subSample)` up to a volume-zero
exceptional set, the expected size of `B ω` is at most
`n * (1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂μ_k) / volume.real C)` for any `k ≤ n - 1`. -/
theorem efron_abstract_bound {d m k : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (hk : k ≤ m)
    (H : Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (B : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (Exc : (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (hgraphH : MeasurableSet {p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ H (Set.range p.1)})
    (hgraphE : MeasurableSet {p : (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ Exc p.1})
    (hExc_zero : ∀ η : Fin k → EuclideanSpace ℝ (Fin d), volume (Exc η) = 0)
    (hB_sub : ∀ ω, B ω ⊆ Set.range ω)
    (hB_meas : Measurable (fun ω ↦ ((B ω).ncard : ℝ)))
    (hB_out : ∀ ω (i : Fin (m + 1)),
      ω i ∈ B ω → ω i ∉ H (Set.range (subSample i hk ω)) ∨ ω i ∈ Exc (subSample i hk ω)) :
    ∫ ω, ((B ω).ncard : ℝ) ∂(iidUniformMeasure C (m + 1)) ≤
      ((m + 1 : ℕ) : ℝ) *
        (1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂(iidUniformMeasure C k)) /
          volume.real C) := by
  have hprobU : IsProbabilityMeasure (uniformMeasure C) :=
    isProbabilityMeasure_uniformMeasure h0 htop
  have hprobN : IsProbabilityMeasure (iidUniformMeasure C (m + 1)) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop (m + 1)
  have hprobK : IsProbabilityMeasure (iidUniformMeasure C k) :=
    isProbabilityMeasure_iidUniformMeasure h0 htop k
  let μN := iidUniformMeasure C (m + 1)
  let μK := iidUniformMeasure C k
  let Bad : Set ((Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∉ H (Set.range p.1)} ∪ {p | p.2 ∈ Exc p.1}
  have hBad_meas : MeasurableSet Bad := hgraphH.compl.union hgraphE
  let A : Fin (m + 1) → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ (fun ω ↦ (subSample i hk ω, ω i)) ⁻¹' Bad
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hBad_meas.preimage ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _).prodMk
      (measurable_pi_apply i))
  have hpt_le : ∀ ω, ((B ω).ncard : ℝ) ≤
      ∑ i : Fin (m + 1), Set.indicator (A i) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    classical
    let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ ω i ∈ B ω)
    have hB_le_S : (B ω).ncard ≤ S.card := by
      have hsub : B ω ⊆ (S.image ω : Set (EuclideanSpace ℝ (Fin d))) := by
        intro x hx
        obtain ⟨i, rfl⟩ := hB_sub ω hx
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩)
      exact (Set.ncard_le_ncard hsub (S.image ω).finite_toSet).trans
        (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)
    have hS_le : (S.card : ℝ) ≤
        ∑ i : Fin (m + 1), Set.indicator (A i) (fun _ ↦ (1 : ℝ)) ω := by
      have hcard_eq : (S.card : ℝ) = ∑ i : Fin (m + 1), if i ∈ S then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]; simp
      rw [hcard_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · have hBi : ω i ∈ B ω := (Finset.mem_filter.mp hi).2
        have hAi : ω ∈ A i := hB_out ω i hBi
        simp [hi, hAi]
      · simp only [hi, ↓reduceIte]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    exact (Nat.cast_le.mpr hB_le_S).trans hS_le
  have hB_int : Integrable (fun ω ↦ ((B ω).ncard : ℝ)) μN := by
    refine Integrable.of_bound hB_meas.aestronglyMeasurable (m + 1 : ℕ) ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 : (B ω).ncard ≤ (Set.range ω).ncard :=
      Set.ncard_le_ncard (hB_sub ω) (Set.finite_range ω)
    exact_mod_cast h1.trans (ncard_range_fin_le ω)
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin (m + 1),
      Set.indicator (A i) (fun _ ↦ (1 : ℝ)) ω) μN :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hA_meas i)
  have hstep1 : ∫ ω, ((B ω).ncard : ℝ) ∂μN ≤
      ∑ i : Fin (m + 1), μN.real (A i) := by
    calc ∫ ω, ((B ω).ncard : ℝ) ∂μN
        ≤ ∫ ω, ∑ i : Fin (m + 1), Set.indicator (A i) (fun _ ↦ (1 : ℝ)) ω ∂μN :=
          integral_mono hB_int hsum_int hpt_le
      _ = ∑ i : Fin (m + 1), ∫ ω, Set.indicator (A i) (fun _ ↦ (1 : ℝ)) ω ∂μN :=
          integral_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hA_meas i)
      _ = ∑ i : Fin (m + 1), μN.real (A i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_indicator_const (1 : ℝ) (hA_meas i), smul_eq_mul, mul_one]
  have hAi_bound : ∀ i : Fin (m + 1),
      μN.real (A i) ≤
        1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂μK) / volume.real C := by
    intro i
    have hmp0 := measurePreserving_eval_subSample h0 htop i hk
    have hmp : MeasurePreserving (fun ω ↦ (subSample i hk ω, ω i)) μN
        (μK.prod (uniformMeasure C)) :=
      (Measure.measurePreserving_swap (μ := uniformMeasure C) (ν := μK)).comp hmp0
    have hmeasA : μN (A i) = (μK.prod (uniformMeasure C)) Bad :=
      hmp.measure_preimage hBad_meas.nullMeasurableSet
    have hBad_eq : (μK.prod (uniformMeasure C)) Bad =
        ∫⁻ η, (uniformMeasure C) ((H (Set.range η))ᶜ ∪ Exc η) ∂μK := by
      rw [Measure.prod_apply hBad_meas]
      rfl
    have hslice_le : ∀ η, (uniformMeasure C) ((H (Set.range η))ᶜ ∪ Exc η) ≤
        (uniformMeasure C) (H (Set.range η))ᶜ := by
      intro η
      have hExc_u : uniformMeasure C (Exc η) = 0 := by
        rw [uniformMeasure_apply hC]
        have : volume (C ∩ Exc η) = 0 := measure_mono_null Set.inter_subset_right (hExc_zero η)
        simp [this]
      calc (uniformMeasure C) ((H (Set.range η))ᶜ ∪ Exc η)
          ≤ (uniformMeasure C) (H (Set.range η))ᶜ + (uniformMeasure C) (Exc η) :=
            measure_union_le _ _
        _ = (uniformMeasure C) (H (Set.range η))ᶜ := by rw [hExc_u, add_zero]
    have hslice_real : ∀ η : Fin k → EuclideanSpace ℝ (Fin d),
        ((uniformMeasure C) (H (Set.range η))ᶜ).toReal =
          1 - volume.real (C ∩ H (Set.range η)) / volume.real C := by
      intro η
      have hHη : MeasurableSet (H (Set.range η)) :=
        hgraphH.preimage (measurable_const.prodMk measurable_id)
      rw [measure_compl hHη (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      exact congrArg (1 - ·) (uniformMeasure_real_apply hC)
    have hCH_meas : Measurable (fun η : Fin k → EuclideanSpace ℝ (Fin d) ↦
        volume.real (C ∩ H (Set.range η))) := by
      have hgraphCH : MeasurableSet {p : (Fin k → EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) | p.2 ∈ C ∩ H (Set.range p.1)} :=
        (hC.preimage measurable_snd).inter hgraphH
      have h := measurable_volume_of_measurable_graph (H := fun S ↦ C ∩ H S) hgraphCH
      exact ENNReal.measurable_toReal.comp h
    have hCH_int : Integrable (fun η ↦ volume.real (C ∩ H (Set.range η))) μK := by
      refine Integrable.of_bound hCH_meas.aestronglyMeasurable (volume.real C) ?_
      refine ae_of_all _ fun η ↦ ?_
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono Set.inter_subset_left htop
    have hcompl_meas : Measurable (fun η : Fin k → EuclideanSpace ℝ (Fin d) ↦
        (uniformMeasure C) (H (Set.range η))ᶜ) := by
      let Scompl : Set ((Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
        {p | p.2 ∉ H (Set.range p.1)}
      have h : MeasurableSet Scompl := hgraphH.compl
      have hind : Measurable (Set.indicator Scompl (fun _ ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator h
      have hl := hind.lintegral_prod_right' (ν := uniformMeasure C)
      have heq : (fun η ↦ ∫⁻ x, Set.indicator Scompl (fun _ ↦ (1 : ℝ≥0∞)) (η, x)
          ∂(uniformMeasure C)) = fun η ↦ (uniformMeasure C) (H (Set.range η))ᶜ := by
        funext η
        have hHη : MeasurableSet (H (Set.range η))ᶜ :=
          h.preimage (measurable_const.prodMk measurable_id)
        have hpt : (fun x ↦ Set.indicator Scompl (fun _ ↦ (1 : ℝ≥0∞)) (η, x)) =
            Set.indicator (H (Set.range η))ᶜ (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext x; by_cases hx : x ∈ H (Set.range η) <;> simp [Scompl, hx]
        rw [hpt, lintegral_indicator_const hHη, one_mul]
      rwa [heq] at hl
    have hlint_le : μN (A i) ≤ ∫⁻ η, (uniformMeasure C) (H (Set.range η))ᶜ ∂μK := by
      rw [hmeasA, hBad_eq]
      exact lintegral_mono hslice_le
    have hlint_ne_top : ∫⁻ η, (uniformMeasure C) (H (Set.range η))ᶜ ∂μK ≠ ∞ := by
      refine ne_top_of_le_ne_top (by simp) (lintegral_mono (fun η ↦ prob_le_one))
    have hreal_le : μN.real (A i) ≤
        (∫⁻ η, (uniformMeasure C) (H (Set.range η))ᶜ ∂μK).toReal :=
      ENNReal.toReal_mono hlint_ne_top hlint_le
    have htoReal_eq : (∫⁻ η, (uniformMeasure C) (H (Set.range η))ᶜ ∂μK).toReal =
        ∫ η, ((uniformMeasure C) (H (Set.range η))ᶜ).toReal ∂μK := by
      rw [← integral_toReal hcompl_meas.aemeasurable (ae_of_all _ fun η ↦ measure_lt_top _ _)]
    calc μN.real (A i)
        ≤ ∫ η, ((uniformMeasure C) (H (Set.range η))ᶜ).toReal ∂μK := by
          rwa [htoReal_eq] at hreal_le
      _ = ∫ η, (1 - volume.real (C ∩ H (Set.range η)) / volume.real C) ∂μK := by
          refine integral_congr_ae (ae_of_all _ hslice_real)
      _ = 1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂μK) / volume.real C := by
          rw [integral_sub (integrable_const 1) (hCH_int.div_const _), integral_const,
            Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_div]
  calc ∫ ω, ((B ω).ncard : ℝ) ∂μN
      ≤ ∑ i : Fin (m + 1), μN.real (A i) := hstep1
    _ ≤ ∑ _i : Fin (m + 1),
          (1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂μK) / volume.real C) :=
        Finset.sum_le_sum fun i _ ↦ hAi_bound i
    _ = ((m + 1 : ℕ) : ℝ) *
          (1 - (∫ η, volume.real (C ∩ H (Set.range η)) ∂μK) / volume.real C) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 2.1** (`lemma:area:to:vertices`, `main.tex:341-350`, Efron's Theorem):
Let `C` be a bounded measurable convex set in the plane of positive area, such that the expected
area of the convex hull of `k` i.i.d. uniform points from `C` is at least
`(1 - f k) * volume.real C` for all `k : ℕ`. Then for every `n : ℕ`, the expected number of
vertices of the convex hull of `n` i.i.d. uniform points from `C` is at most `n * f (n / 2)`. -/
theorem lemma_area_to_vertices {C : Set Plane} (hconv : Convex ℝ C)
    (hbdd : Bornology.IsBounded C) (hmeas : MeasurableSet C) (hpos : 0 < volume C)
    {f : ℕ → ℝ}
    (harea : ∀ k : ℕ, (1 - f k) * volume.real C ≤ expectedConvexHullArea C k) (n : ℕ) :
    expectedConvexHullVertices C n ≤ (n : ℝ) * f (n / 2) := by
  have h0 : volume C ≠ 0 := hpos.ne'
  have htop : volume C ≠ ∞ := hbdd.measure_lt_top.ne
  have hvol_pos : 0 < volume.real C := ENNReal.toReal_pos h0 htop
  cases n with
  | zero =>
    rw [expectedConvexHullVertices_eq, Nat.cast_zero, zero_mul]
    have hzero : ∀ ω : Fin 0 → Plane, ((convexHullVertices (Set.range ω)).ncard : ℝ) = 0 := by
      intro ω
      have h1 : Set.range ω = ∅ := Set.range_eq_empty _
      simp [convexHullVertices_eq, h1]
    rw [integral_eq_zero_of_ae (ae_of_all _ hzero)]
  | succ m =>
    have hk : (m + 1) / 2 ≤ m := by omega
    have hgraphE : MeasurableSet {p : (Fin ((m + 1) / 2) → Plane) × Plane |
        p.2 ∈ Set.range p.1} := by
      have : {p : (Fin ((m + 1) / 2) → Plane) × Plane | p.2 ∈ Set.range p.1} =
          ⋃ j : Fin ((m + 1) / 2), {p | p.1 j = p.2} := by
        ext ⟨η, x⟩; simp [Set.mem_range]
      rw [this]
      exact MeasurableSet.iUnion fun j ↦
        (isClosed_eq ((continuous_apply j).comp continuous_fst) continuous_snd).measurableSet
    have hExc_zero : ∀ η : Fin ((m + 1) / 2) → Plane, volume (Set.range η) = 0 := fun η ↦
      (Set.finite_range η).measure_zero volume
    have hB_out : ∀ (ω : Fin (m + 1) → Plane) (i : Fin (m + 1)),
        ω i ∈ convexHullVertices (Set.range ω) →
          ω i ∉ convexHull ℝ (Set.range (subSample i hk ω)) ∨
          ω i ∈ Set.range (subSample i hk ω) := by
      intro ω i hi
      by_cases hmem : ω i ∈ convexHull ℝ (Set.range (subSample i hk ω))
      · right
        have hsub : convexHull ℝ (Set.range (subSample i hk ω)) ⊆ convexHull ℝ (Set.range ω) :=
          convexHull_mono (range_subSample_subset i hk ω)
        have hext : ω i ∈ (convexHull ℝ (Set.range (subSample i hk ω))).extremePoints ℝ := by
          rw [convexHullVertices_eq, mem_extremePoints] at hi
          exact mem_extremePoints.mpr ⟨hmem, fun y hy z hz hopen ↦
            hi.2 y (hsub hy) z (hsub hz) hopen⟩
        exact extremePoints_convexHull_subset hext
      · exact Or.inl hmem
    have habs := efron_abstract_bound hmeas h0 htop hk (fun S ↦ convexHull ℝ S)
      (fun ω ↦ convexHullVertices (Set.range ω)) (fun η ↦ Set.range η)
      (isClosed_graph_convexHull 2 ((m + 1) / 2)).measurableSet hgraphE hExc_zero
      (fun ω ↦ by rw [convexHullVertices_eq]; exact extremePoints_convexHull_subset)
      (measurable_convexHullVertices_ncard 2 (m + 1)) hB_out
    have harea_eq : ∫ η, volume.real (C ∩ convexHull ℝ (Set.range η))
        ∂(iidUniformMeasure C ((m + 1) / 2)) = expectedConvexHullArea C ((m + 1) / 2) := by
      rw [expectedConvexHullArea_eq]
      refine integral_congr_ae ?_
      filter_upwards [ae_range_subset_iidUniformMeasure hmeas h0 htop ((m + 1) / 2)] with η hη
      rw [Set.inter_eq_right.mpr (convexHull_min hη hconv)]
    rw [expectedConvexHullVertices_eq]
    rw [harea_eq] at habs
    have h1 : 1 - expectedConvexHullArea C ((m + 1) / 2) / volume.real C ≤ f ((m + 1) / 2) := by
      have hdiv : 1 - f ((m + 1) / 2) ≤ expectedConvexHullArea C ((m + 1) / 2) / volume.real C := by
        rw [le_div_iff₀ hvol_pos]
        exact harea ((m + 1) / 2)
      linarith
    exact habs.trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))

end Papers.arxiv_1111_5340
