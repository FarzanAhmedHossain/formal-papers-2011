module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Olaru, "A note about the relation
   between fixed point theory on cone metric spaces and fixed point theory on metric spaces",
   arXiv:1111.3356, https://arxiv.org/abs/1111.3356. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SetOptimization.Gerstewitz
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic

/-!
# Preliminaries: Cones, Gerstewitz Scalarization in TVSs, and Du's Metric

This module formalizes Section 1 of Ion Marian Olaru, *A note about the relation between fixed
point theory on cone metric spaces and fixed point theory on metric spaces* (`arXiv:1111.3356`),
stated in arbitrary real topological vector spaces (generalizing locally convex Hausdorff spaces)
on canonical `Mathlib` and `PaperLib` carriers (`ProperCone`, `ProperCone.IsSalient`,
`ProperCone.gerstewitz`, `ConeMetric.IsConeMetric`, `ConeMetric.IsComplete`):

1. **Cones in topological vector spaces (Definition 1.1)**: `IsTVSCone` and its exact bridges to
   salient nontrivial `ProperCone ℝ E` and (in normed spaces) `ConeMetric.IsCone`.
2. **Interior cone algebra and TVS Gerstewitz scalarization (Lemma 1.1)**: nonemptiness,
   lower boundedness, sublevel and strict-sublevel characterizations, positive homogeneity,
   continuity, cone monotonicity, and subadditivity of `ProperCone.gerstewitz K e` in any real
   topological vector space.
3. **Du's scalarized metric and completeness equivalence (Theorem 1.1)**: `scalarizedDist`,
   `scalarizedMetric`, and exact equivalences between TVS-cone convergence, Cauchyness, and
   completeness (`ConeMetric.ConvergesTo`, `ConeMetric.IsCauchySeq`, `ConeMetric.IsComplete`) and
   their metric counterparts for `scalarizedMetric`.

## Main declarations

- `Papers.arxiv_1111_3356.IsTVSCone`,
  `Papers.arxiv_1111_3356.isTVSCone_iff_exists_properCone`,
  `Papers.arxiv_1111_3356.isTVSCone_iff_isCone`.
- `Papers.arxiv_1111_3356.coneLl_of_coneLl_of_coneLe`,
  `Papers.arxiv_1111_3356.coneLl_of_coneLe_of_coneLl`.
- `Papers.arxiv_1111_3356.gerstewitz_le_iff_tvs`,
  `Papers.arxiv_1111_3356.lt_gerstewitz_iff_tvs`,
  `Papers.arxiv_1111_3356.le_gerstewitz_iff_tvs`,
  `Papers.arxiv_1111_3356.gerstewitz_lt_iff_tvs`,
  `Papers.arxiv_1111_3356.gerstewitz_smul_of_nonneg_tvs`,
  `Papers.arxiv_1111_3356.continuous_gerstewitz_tvs`,
  `Papers.arxiv_1111_3356.gerstewitz_mono_tvs`,
  `Papers.arxiv_1111_3356.gerstewitz_add_le_tvs`,
  `Papers.arxiv_1111_3356.lemma1_1`.
- `Papers.arxiv_1111_3356.scalarizedDist`,
  `Papers.arxiv_1111_3356.scalarizedMetric`,
  `Papers.arxiv_1111_3356.convergesTo_iff_tendsto_scalarizedMetric`,
  `Papers.arxiv_1111_3356.isCauchySeq_iff_cauchySeq_scalarizedMetric`,
  `Papers.arxiv_1111_3356.isComplete_iff_completeSpace_scalarizedMetric`.
-/

public section

open Filter Set PaperLib
open scoped Pointwise Topology

namespace Papers.arxiv_1111_3356

/-! ### Definition 1.1: Cones in Topological Vector Spaces -/

section TVSCone

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A subset `K` of a real topological vector space `E` is a *cone* (Definition 1.1 of
`arXiv:1111.3356`) if it is closed, nonempty, distinct from `{0}`, closed under nonnegative
real linear combinations, and pointed (`K ∩ -K = {0}`). -/
def IsTVSCone (K : Set E) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ K ≠ {(0 : E)} ∧
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ K, ∀ y ∈ K, a • x + b • y ∈ K) ∧
    (K ∩ -K = {(0 : E)})

/-- Definitional equality for `IsTVSCone`. -/
lemma isTVSCone_def (K : Set E) :
    IsTVSCone K = (IsClosed K ∧ K.Nonempty ∧ K ≠ {(0 : E)} ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ K, ∀ y ∈ K, a • x + b • y ∈ K) ∧
      (K ∩ -K = {(0 : E)})) := by rfl

/-- Characterization of `IsTVSCone`. -/
@[grind =]
lemma isTVSCone_iff {K : Set E} :
    IsTVSCone K ↔ IsClosed K ∧ K.Nonempty ∧ K ≠ {(0 : E)} ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ K, ∀ y ∈ K, a • x + b • y ∈ K) ∧
      (K ∩ -K = {(0 : E)}) := by rfl

/-- Every TVS cone is closed. -/
lemma IsTVSCone.isClosed {K : Set E} (hK : IsTVSCone K) : IsClosed K := hK.1

/-- Every TVS cone is nonempty. -/
lemma IsTVSCone.nonempty {K : Set E} (hK : IsTVSCone K) : K.Nonempty := hK.2.1

/-- Every TVS cone is distinct from `{0}`. -/
lemma IsTVSCone.ne_singleton_zero {K : Set E} (hK : IsTVSCone K) : K ≠ {(0 : E)} := hK.2.2.1

/-- Every TVS cone contains `0`. -/
lemma IsTVSCone.zero_mem {K : Set E} (hK : IsTVSCone K) : (0 : E) ∈ K := by
  obtain ⟨x, hx⟩ := hK.nonempty
  simpa using hK.2.2.2.1 0 0 le_rfl le_rfl x hx x hx

/-- Every TVS cone is closed under vector addition. -/
lemma IsTVSCone.add_mem {K : Set E} (hK : IsTVSCone K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    x + y ∈ K := by
  simpa using hK.2.2.2.1 1 1 zero_le_one zero_le_one x hx y hy

/-- Every TVS cone is closed under nonnegative real scalar multiplication. -/
lemma IsTVSCone.smul_mem {K : Set E} (hK : IsTVSCone K) {a : ℝ} (ha : 0 ≤ a) {x : E}
    (hx : x ∈ K) : a • x ∈ K := by
  simpa using hK.2.2.2.1 a 0 ha le_rfl x hx 0 hK.zero_mem

/-- Pointedness of a TVS cone: `x ∈ K` and `-x ∈ K` imply `x = 0`. -/
lemma IsTVSCone.eq_zero_of_neg_mem {K : Set E} (hK : IsTVSCone K) {x : E}
    (hx : x ∈ K) (hnx : -x ∈ K) : x = 0 := by
  have hmem : x ∈ K ∩ -K := ⟨hx, by simpa using hnx⟩
  rw [hK.2.2.2.2, Set.mem_singleton_iff] at hmem
  exact hmem

/-- Canonical `ProperCone ℝ E` associated to a TVS cone `K`. -/
def IsTVSCone.toProperCone {K : Set E} (hK : IsTVSCone K) : ProperCone ℝ E where
  carrier := K
  add_mem' := hK.add_mem
  zero_mem' := hK.zero_mem
  smul_mem' c _ hx := hK.smul_mem c.2 hx
  isClosed' := hK.isClosed

/-- The underlying carrier of `hK.toProperCone` is `K`. -/
@[simp]
lemma IsTVSCone.coe_toProperCone {K : Set E} (hK : IsTVSCone K) :
    (hK.toProperCone : Set E) = K := by rfl

/-- `hK.toProperCone` is salient. -/
lemma IsTVSCone.isSalient_toProperCone {K : Set E} (hK : IsTVSCone K) :
    hK.toProperCone.IsSalient :=
  fun _ hx hnx ↦ hK.eq_zero_of_neg_mem hx hnx

/-- Exact bridge between Definition 1.1 (`IsTVSCone`) and canonical `ProperCone ℝ E`: a subset
`K ⊆ E` is a TVS cone if and only if it is the carrier of a salient proper cone distinct from
`{0}`. -/
theorem isTVSCone_iff_exists_properCone {K : Set E} :
    IsTVSCone K ↔
      ∃ C : ProperCone ℝ E, (C : Set E) = K ∧ (C : Set E) ≠ {(0 : E)} ∧ C.IsSalient := by
  refine ⟨fun hK ↦ ⟨hK.toProperCone, rfl, hK.ne_singleton_zero, hK.isSalient_toProperCone⟩, ?_⟩
  rintro ⟨C, rfl, hne, hsal⟩
  refine ⟨C.isClosed, ⟨0, C.zero_mem⟩, hne, ?_,
    ProperCone.isSalient_iff_inter_neg_eq_singleton.mp hsal⟩
  intro a b ha hb x hx y hy
  exact C.add_mem (C.smul_mem hx ha) (C.smul_mem hy hb)

/-- Every nontrivial salient proper cone `K` (meaning `(K : Set E) ≠ {0}`) lives in a nontrivial
vector space and satisfies `K ≠ ⊤`. -/
theorem properCone_ne_top_of_salient_ne_zero {K : ProperCone ℝ E}
    (hK_ne : (K : Set E) ≠ {(0 : E)}) (hK_sal : K.IsSalient) : K ≠ ⊤ := by
  have hnt : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hK_ne
    ext x
    simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ hx ▸ K.zero_mem⟩
  exact ProperCone.ne_top_of_isSalient hK_sal

end TVSCone

/-- In any real normed space, `IsTVSCone` coincides with the canonical `ConeMetric.IsCone`. -/
theorem isTVSCone_iff_isCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} :
    IsTVSCone P ↔ ConeMetric.IsCone P := by
  rw [isTVSCone_iff, ConeMetric.isCone_iff]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun x hx hnx ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩⟩
  · have hmem : x ∈ P ∩ -P := ⟨hx, by simpa using hnx⟩
    rwa [h5, Set.mem_singleton_iff] at hmem
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx, hnx⟩ ↦ h5 x hx hnx, fun hx ↦ ?_⟩
    subst hx
    obtain ⟨y, hy⟩ := h2
    have h0 : (0 : E) ∈ P := by simpa using h4 0 0 le_rfl le_rfl y hy y hy
    exact ⟨h0, by simpa using h0⟩

/-! ### Interior Cone Algebra and TVS Gerstewitz Scalarization (Lemma 1.1) -/

private lemma mem_singleton_sub_iff {Y : Type*} [AddCommGroup Y] {a x : Y} {S : Set Y} :
    x ∈ ({a} - S) ↔ a - x ∈ S := by
  rw [Set.mem_sub]
  refine ⟨?_, fun h ↦ ⟨a, rfl, a - x, h, sub_sub_cancel a x⟩⟩
  rintro ⟨_, rfl, k, hk, rfl⟩
  rw [sub_sub_cancel]
  exact hk

private lemma mem_singleton_add_iff {Y : Type*} [AddCommGroup Y] {a x : Y} {S : Set Y} :
    x ∈ ({a} + S) ↔ x - a ∈ S := by
  rw [Set.mem_add]
  refine ⟨?_, fun h ↦ ⟨a, rfl, x - a, h, add_sub_cancel a x⟩⟩
  rintro ⟨_, rfl, k, hk, rfl⟩
  rw [add_sub_cancel_left]
  exact hk

/-- Positive real scaling preserves the interior of a proper cone in any real TVS. -/
theorem smul_mem_interior_of_pos {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousSMul ℝ Y] {K : ProperCone ℝ Y} {u : Y}
    (hu : u ∈ interior (K : Set Y)) {c : ℝ} (hc : 0 < c) :
    c • u ∈ interior (K : Set Y) := by
  have hsub : c • (K : Set Y) ⊆ (K : Set Y) := by
    rintro _ ⟨y, hy, rfl⟩
    exact K.smul_mem hy hc.le
  have hsmul : c • interior (K : Set Y) = interior (c • (K : Set Y)) :=
    (Homeomorph.smulOfNeZero c hc.ne').image_interior (K : Set Y)
  exact interior_mono hsub (hsmul ▸ Set.smul_mem_smul_set hu)

/-- Adding a cone element on the right to an interior point stays in the interior of the cone
in any real TVS. -/
theorem add_mem_interior_of_mem_interior_of_mem {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {K : ProperCone ℝ Y} {u v : Y}
    (hu : u ∈ interior (K : Set Y)) (hv : v ∈ K) :
    u + v ∈ interior (K : Set Y) := by
  have hsub : (K : Set Y) + (K : Set Y) ⊆ (K : Set Y) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact K.add_mem ha hb
  exact interior_mono hsub (subset_interior_add_left (Set.add_mem_add hu hv))

/-- Adding a cone element on the left to an interior point stays in the interior of the cone
in any real TVS. -/
theorem add_mem_interior_of_mem_of_mem_interior {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {K : ProperCone ℝ Y} {u v : Y}
    (hu : u ∈ K) (hv : v ∈ interior (K : Set Y)) :
    u + v ∈ interior (K : Set Y) := by
  rw [add_comm]
  exact add_mem_interior_of_mem_interior_of_mem hv hu

section TVSConeLl

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- Mixed transitivity `y₁ ≪ y₂ ≤_K y₃ → y₁ ≪ y₃` in any real TVS (Radenović–Kadelburg
Remark 1.3, used in the proof of Lemma 2.2(v)). -/
theorem coneLl_of_coneLl_of_coneLe {K : ProperCone ℝ Y} {y₁ y₂ y₃ : Y}
    (h12 : ConeMetric.coneLl (K : Set Y) y₁ y₂) (h23 : ConeMetric.coneLe (K : Set Y) y₂ y₃) :
    ConeMetric.coneLl (K : Set Y) y₁ y₃ := by
  rw [ConeMetric.coneLl_iff] at h12 ⊢
  rw [ConeMetric.coneLe_iff] at h23
  rw [show y₃ - y₁ = (y₂ - y₁) + (y₃ - y₂) by abel]
  exact add_mem_interior_of_mem_interior_of_mem h12 h23

/-- Mixed transitivity `y₁ ≤_K y₂ ≪ y₃ → y₁ ≪ y₃` in any real TVS. -/
theorem coneLl_of_coneLe_of_coneLl {K : ProperCone ℝ Y} {y₁ y₂ y₃ : Y}
    (h12 : ConeMetric.coneLe (K : Set Y) y₁ y₂) (h23 : ConeMetric.coneLl (K : Set Y) y₂ y₃) :
    ConeMetric.coneLl (K : Set Y) y₁ y₃ := by
  rw [ConeMetric.coneLl_iff] at h23 ⊢
  rw [ConeMetric.coneLe_iff] at h12
  rw [show y₃ - y₁ = (y₂ - y₁) + (y₃ - y₂) by abel]
  exact add_mem_interior_of_mem_of_mem_interior h12 h23

/-- Transitivity of the interior order `≪` in any real TVS. -/
theorem coneLl_trans {K : ProperCone ℝ Y} {y₁ y₂ y₃ : Y}
    (h12 : ConeMetric.coneLl (K : Set Y) y₁ y₂) (h23 : ConeMetric.coneLl (K : Set Y) y₂ y₃) :
    ConeMetric.coneLl (K : Set Y) y₁ y₃ :=
  coneLl_of_coneLl_of_coneLe h12 (ConeMetric.coneLl_imp_coneLe h23)

end TVSConeLl

section TVSGerstewitz

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

private lemma exists_pos_smul_sub_mem {K : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (K : Set Y)) (x : Y) :
    ∃ t : ℝ, 0 < t ∧ t • e - x ∈ K := by
  have hcont : Continuous (fun s : ℝ ↦ e - s • x) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hmem0 : (K : Set Y) ∈ 𝓝 (e - (0 : ℝ) • x) := by
    simpa using mem_interior_iff_mem_nhds.mp he
  have hnhds : (fun s : ℝ ↦ e - s • x) ⁻¹' (K : Set Y) ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds hmem0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hs_pos : 0 < δ / 2 := half_pos hδ
  have hs_mem : e - (δ / 2) • x ∈ K := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs_pos.le]
    exact half_lt_self hδ)
  refine ⟨(δ / 2)⁻¹, inv_pos.mpr hs_pos, ?_⟩
  have hscaled := K.smul_mem hs_mem (inv_nonneg.mpr hs_pos.le)
  rwa [smul_sub, inv_smul_smul₀ hs_pos.ne'] at hscaled

/-- Nonemptiness of `K.gerstewitzSet e x` in any real TVS when `e ∈ interior K`. -/
theorem nonempty_gerstewitzSet_tvs {K : ProperCone ℝ Y} {e : Y}
    (he : e ∈ interior (K : Set Y)) (x : Y) : (K.gerstewitzSet e x).Nonempty := by
  obtain ⟨t, _, ht⟩ := exists_pos_smul_sub_mem he x
  exact ⟨t, ht⟩

/-- In any real TVS, if `K ≠ ⊤` and `e ∈ interior K`, then `-e ∉ K`. -/
theorem neg_notMem_of_mem_interior_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) : -e ∉ K := by
  intro hneg
  apply hK
  ext z
  simp only [ClosedSubmodule.mem_top, iff_true]
  obtain ⟨t, ht, h1⟩ := exists_pos_smul_sub_mem he (-z)
  have h2 : t • (-e) ∈ K := K.smul_mem hneg ht.le
  have hsum := K.add_mem h1 h2
  rwa [show (t • e - (-z)) + t • (-e) = z by module] at hsum

/-- Lower boundedness of `K.gerstewitzSet e x` in any real TVS when `K ≠ ⊤` and
`e ∈ interior K`. -/
theorem bddBelow_gerstewitzSet_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) (x : Y) : BddBelow (K.gerstewitzSet e x) := by
  obtain ⟨s, _, hs⟩ := exists_pos_smul_sub_mem he (-x)
  rw [sub_neg_eq_add] at hs
  refine ⟨-s, fun t ht ↦ ?_⟩
  by_contra! hlt
  have hsum : (t + s) • e ∈ K := by
    have hmem := K.add_mem ht hs
    rwa [show (t • e - x) + (s • e + x) = (t + s) • e by module] at hmem
  have hpos : 0 < -(t + s) := by linarith
  have hneg : -e ∈ K := by
    have hscaled := K.smul_mem hsum (inv_nonneg.mpr hpos.le)
    rwa [smul_smul, inv_mul_eq_div, div_neg, div_self (by linarith : t + s ≠ 0),
      neg_one_smul] at hscaled
  exact neg_notMem_of_mem_interior_tvs hK he hneg

/-- Lemma 1.1(i): `ξ_e(y) ≤ r ↔ r • e - y ∈ K`. -/
theorem gerstewitz_le_iff_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    K.gerstewitz e y ≤ r ↔ r • e - y ∈ K := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ csInf_le (bddBelow_gerstewitzSet_tvs hK he y) hmem⟩
  have hmin : K.gerstewitz e y ∈ K.gerstewitzSet e y :=
    (ProperCone.isClosed_gerstewitzSet K e y).csInf_mem (nonempty_gerstewitzSet_tvs he y)
      (bddBelow_gerstewitzSet_tvs hK he y)
  have hdiff : (r - K.gerstewitz e y) • e ∈ K :=
    K.smul_mem (interior_subset he) (sub_nonneg.mpr hle)
  have hsum := K.add_mem hmin hdiff
  rwa [show (K.gerstewitz e y • e - y) + (r - K.gerstewitz e y) • e = r • e - y by module] at hsum

/-- Lemma 1.1(i) in set-difference form: `ξ_e(y) ≤ r ↔ y ∈ {r • e} - K`. -/
theorem gerstewitz_le_iff_mem_sub_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    K.gerstewitz e y ≤ r ↔ y ∈ ({r • e} - (K : Set Y)) := by
  rw [gerstewitz_le_iff_tvs hK he, ← SetLike.mem_coe, mem_singleton_sub_iff]

/-- Lemma 1.1(ii): `r < ξ_e(y) ↔ y ∉ {r • e} - K`. -/
theorem lt_gerstewitz_iff_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    r < K.gerstewitz e y ↔ y ∉ ({r • e} - (K : Set Y)) := by
  rw [← not_le, gerstewitz_le_iff_mem_sub_tvs hK he]

/-- Lemma 1.1(iv): `ξ_e(y) < r ↔ r • e - y ∈ interior K`. -/
theorem gerstewitz_lt_iff_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    K.gerstewitz e y < r ↔ r • e - y ∈ interior (K : Set Y) := by
  refine ⟨fun hlt ↦ ?_, fun hint ↦ ?_⟩
  · obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt (nonempty_gerstewitzSet_tvs he y) hlt
    have h1 : (r - t) • e ∈ interior (K : Set Y) := smul_mem_interior_of_pos he (sub_pos.mpr htr)
    have hsum := add_mem_interior_of_mem_interior_of_mem h1 ht
    rwa [show (r - t) • e + (t • e - y) = r • e - y by module] at hsum
  · have hcont : Continuous (fun t : ℝ ↦ t • e - y) :=
      (continuous_id.smul continuous_const).sub continuous_const
    have hnhds : (fun t : ℝ ↦ t • e - y) ⁻¹' (K : Set Y) ∈ 𝓝 r :=
      hcont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hint)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : (r - δ / 2) • e - y ∈ K := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show (r - δ / 2) - r = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    exact (csInf_le (bddBelow_gerstewitzSet_tvs hK he y) hmem).trans_lt
      (sub_lt_self r (half_pos hδ))

/-- Lemma 1.1(iv) in set-difference form: `ξ_e(y) < r ↔ y ∈ {r • e} - interior K`. -/
theorem gerstewitz_lt_iff_mem_sub_interior_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    K.gerstewitz e y < r ↔ y ∈ ({r • e} - interior (K : Set Y)) := by
  rw [gerstewitz_lt_iff_tvs hK he, mem_singleton_sub_iff]

/-- Lemma 1.1(iii): `r ≤ ξ_e(y) ↔ y ∉ {r • e} - interior K`. -/
theorem le_gerstewitz_iff_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} {r : ℝ} :
    r ≤ K.gerstewitz e y ↔ y ∉ ({r • e} - interior (K : Set Y)) := by
  rw [← not_lt, gerstewitz_lt_iff_mem_sub_interior_tvs hK he]

/-- Normalization at the origin in any real TVS: `ξ_e(0) = 0`. -/
theorem gerstewitz_zero_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) : K.gerstewitz e 0 = 0 := by
  refine le_antisymm ((gerstewitz_le_iff_tvs hK he).mpr (by simp))
    (le_csInf (nonempty_gerstewitzSet_tvs he 0) fun t ht ↦ ?_)
  by_contra! hlt
  have hneg : -e ∈ K := by
    have hmem := K.smul_mem ht (inv_nonneg.mpr (neg_pos.mpr hlt).le)
    rwa [sub_zero, smul_smul, inv_mul_eq_div, div_neg, div_self hlt.ne, neg_one_smul] at hmem
  exact neg_notMem_of_mem_interior_tvs hK he hneg

/-- Lemma 1.1(vi), positive homogeneity: `ξ_e(c • y) = c * ξ_e(y)` for all `c ≥ 0`. -/
theorem gerstewitz_smul_of_nonneg_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {c : ℝ} (hc : 0 ≤ c) (y : Y) :
    K.gerstewitz e (c • y) = c * K.gerstewitz e y := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [gerstewitz_zero_tvs hK he]
  · refine le_antisymm ((gerstewitz_le_iff_tvs hK he).mpr ?_) ?_
    · have h := K.smul_mem ((gerstewitz_le_iff_tvs hK he).mp
        (le_rfl : K.gerstewitz e y ≤ _)) hcpos.le
      rwa [smul_sub, smul_smul] at h
    · refine (le_div_iff₀' hcpos).mp ?_
      rw [div_eq_inv_mul, gerstewitz_le_iff_tvs hK he]
      have h := K.smul_mem
        ((gerstewitz_le_iff_tvs hK he).mp (le_rfl : K.gerstewitz e (c • y) ≤ _))
        (inv_nonneg.mpr hcpos.le)
      rwa [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hcpos.ne', one_smul] at h

/-- Lemma 1.1(vi), continuity: `ξ_e : Y → ℝ` is continuous on any real TVS. -/
theorem continuous_gerstewitz_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) : Continuous (K.gerstewitz e) := by
  refine continuous_iff_continuousAt.mpr fun y ↦
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {z : Y | a < K.gerstewitz e z} := by
      have heq : {z : Y | a < K.gerstewitz e z} =
          (fun z : Y ↦ a • e - z) ⁻¹' (K : Set Y)ᶜ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe,
          ← not_le, gerstewitz_le_iff_tvs hK he]
      rw [heq]
      exact K.isClosed.isOpen_compl.preimage (continuous_const.sub continuous_id)
    exact Filter.eventually_of_mem (hopen.mem_nhds ha) fun _ hz ↦ hz
  · have hopen : IsOpen {z : Y | K.gerstewitz e z < b} := by
      have heq : {z : Y | K.gerstewitz e z < b} =
          (fun z : Y ↦ b • e - z) ⁻¹' interior (K : Set Y) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, gerstewitz_lt_iff_tvs hK he]
      rw [heq]
      exact isOpen_interior.preimage (continuous_const.sub continuous_id)
    exact Filter.eventually_of_mem (hopen.mem_nhds hb) fun _ hz ↦ hz

/-- Lemma 1.1(vii) in cone-order form: if `y₂ ≤_K y₁`, then `ξ_e(y₂) ≤ ξ_e(y₁)`. -/
theorem gerstewitz_mono_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y₁ y₂ : Y}
    (h : ConeMetric.coneLe (K : Set Y) y₂ y₁) :
    K.gerstewitz e y₂ ≤ K.gerstewitz e y₁ := by
  refine (gerstewitz_le_iff_tvs hK he).mpr ?_
  have hy₁ := (gerstewitz_le_iff_tvs hK he).mp (le_rfl : K.gerstewitz e y₁ ≤ K.gerstewitz e y₁)
  have hsum := K.add_mem hy₁ h
  rwa [show (K.gerstewitz e y₁ • e - y₁) + (y₁ - y₂) = K.gerstewitz e y₁ • e - y₂ by module] at hsum

/-- Lemma 1.1(vii) in set-sum form: if `y₁ ∈ {y₂} + K`, then `ξ_e(y₂) ≤ ξ_e(y₁)`. -/
theorem gerstewitz_mono_of_mem_add_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y₁ y₂ : Y}
    (h : y₁ ∈ ({y₂} + (K : Set Y))) :
    K.gerstewitz e y₂ ≤ K.gerstewitz e y₁ :=
  gerstewitz_mono_tvs hK he (mem_singleton_add_iff.mp h)

/-- Lemma 1.1(viii): subadditivity `ξ_e(y₁ + y₂) ≤ ξ_e(y₁) + ξ_e(y₂)`. -/
theorem gerstewitz_add_le_tvs {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) (y₁ y₂ : Y) :
    K.gerstewitz e (y₁ + y₂) ≤ K.gerstewitz e y₁ + K.gerstewitz e y₂ := by
  refine (gerstewitz_le_iff_tvs hK he).mpr ?_
  have h1 := (gerstewitz_le_iff_tvs hK he).mp (le_rfl : K.gerstewitz e y₁ ≤ K.gerstewitz e y₁)
  have h2 := (gerstewitz_le_iff_tvs hK he).mp (le_rfl : K.gerstewitz e y₂ ≤ K.gerstewitz e y₂)
  have hsum := K.add_mem h1 h2
  rwa [show (K.gerstewitz e y₁ • e - y₁) + (K.gerstewitz e y₂ • e - y₂) =
    (K.gerstewitz e y₁ + K.gerstewitz e y₂) • e - (y₁ + y₂) by module] at hsum

/-- Combined statement of Lemma 1.1 (`\label{l1}`, citing Chen–Huang–Yang) for a salient
nontrivial cone `K` and interior point `e ∈ interior K` in any real topological vector space. -/
theorem lemma1_1 {K : ProperCone ℝ Y} (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) :
    (∀ (r : ℝ) (y : Y), K.gerstewitz e y ≤ r ↔ y ∈ ({r • e} - (K : Set Y))) ∧
    (∀ (r : ℝ) (y : Y), r < K.gerstewitz e y ↔ y ∉ ({r • e} - (K : Set Y))) ∧
    (∀ (r : ℝ) (y : Y), r ≤ K.gerstewitz e y ↔ y ∉ ({r • e} - interior (K : Set Y))) ∧
    (∀ (r : ℝ) (y : Y), K.gerstewitz e y < r ↔ y ∈ ({r • e} - interior (K : Set Y))) ∧
    ((∀ (c : ℝ), 0 ≤ c → ∀ y : Y, K.gerstewitz e (c • y) = c * K.gerstewitz e y) ∧
      Continuous (K.gerstewitz e)) ∧
    (∀ y₁ y₂ : Y, y₁ ∈ ({y₂} + (K : Set Y)) → K.gerstewitz e y₂ ≤ K.gerstewitz e y₁) ∧
    (∀ y₁ y₂ : Y, K.gerstewitz e (y₁ + y₂) ≤ K.gerstewitz e y₁ + K.gerstewitz e y₂) := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  exact ⟨fun _ _ ↦ gerstewitz_le_iff_mem_sub_tvs hK he,
    fun _ _ ↦ lt_gerstewitz_iff_tvs hK he,
    fun _ _ ↦ le_gerstewitz_iff_tvs hK he,
    fun _ _ ↦ gerstewitz_lt_iff_mem_sub_interior_tvs hK he,
    ⟨fun _ hc y ↦ gerstewitz_smul_of_nonneg_tvs hK he hc y, continuous_gerstewitz_tvs hK he⟩,
    fun _ _ h ↦ gerstewitz_mono_of_mem_add_tvs hK he h,
    fun y₁ y₂ ↦ gerstewitz_add_le_tvs hK he y₁ y₂⟩

/-- Every element of `K` has nonnegative Gerstewitz scalarization `0 ≤ ξ_e(y)`. -/
theorem gerstewitz_nonneg_of_mem {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y : Y} (hy : y ∈ K) :
    0 ≤ K.gerstewitz e y := by
  rw [← gerstewitz_zero_tvs hK he]
  exact gerstewitz_mono_tvs hK he (by simpa [ConeMetric.coneLe_iff] using hy)

/-- For a salient cone `K` and `y ∈ K`, `ξ_e(y) = 0` if and only if `y = 0`. -/
theorem gerstewitz_eq_zero_iff_of_mem {K : ProperCone ℝ Y} (hK_ne : (K : Set Y) ≠ {(0 : Y)})
    (hK_sal : K.IsSalient) {e : Y} (he : e ∈ interior (K : Set Y)) {y : Y} (hy : y ∈ K) :
    K.gerstewitz e y = 0 ↔ y = 0 := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ gerstewitz_zero_tvs hK he⟩
  have hneg : -y ∈ K := by
    have hle := (gerstewitz_le_iff_tvs hK he).mp h0.le
    simpa using hle
  exact hK_sal hy hneg

end TVSGerstewitz

/-! ### Theorem 1.1: Du's Scalarized Metric and Completeness Equivalence -/

section ScalarizedDistDef

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The scalarized distance `d_p(x, y) = ξ_e(p(x, y))` associated with a TVS-cone metric `p`. -/
noncomputable def scalarizedDist {X : Type*} (K : ProperCone ℝ Y) (e : Y) (p : X → X → Y)
    (x y : X) : ℝ :=
  K.gerstewitz e (p x y)

/-- Definitional equality for `scalarizedDist`. -/
lemma scalarizedDist_def {X : Type*} (K : ProperCone ℝ Y) (e : Y) (p : X → X → Y) :
    scalarizedDist K e p = fun x y ↦ K.gerstewitz e (p x y) := by rfl

/-- Pointwise evaluation of `scalarizedDist`. -/
@[simp]
lemma scalarizedDist_apply {X : Type*} (K : ProperCone ℝ Y) (e : Y) (p : X → X → Y) (x y : X) :
    scalarizedDist K e p x y = K.gerstewitz e (p x y) := by rfl

end ScalarizedDistDef

section ScalarizedMetric

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

/-- Nonnegativity of `scalarizedDist K e p`. -/
theorem scalarizedDist_nonneg {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) (x y : X) :
    0 ≤ scalarizedDist K e p x y :=
  gerstewitz_nonneg_of_mem (properCone_ne_top_of_salient_ne_zero hK_ne hK_sal) he (hp.mem_cone x y)

/-- Theorem 1.1 (citing Du, 2010): for any TVS-cone metric space `(X, p)` over a salient cone
`K` with interior point `e ∈ interior K`, `d_p(x, y) = ξ_e(p(x, y))` defines a `MetricSpace`
structure on `X`. -/
@[instance_reducible]
noncomputable def scalarizedMetric {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) : MetricSpace X where
  dist := scalarizedDist K e p
  dist_self x := by
    have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
    simp [hp.self x, gerstewitz_zero_tvs hK he]
  dist_comm x y := by simp [hp.symm x y]
  dist_triangle x y z :=
    have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
    (gerstewitz_mono_tvs hK he (hp.triangle x z y)).trans
      (gerstewitz_add_le_tvs hK he (p x y) (p y z))
  eq_of_dist_eq_zero {x y} h0 :=
    hp.eq_zero_iff.mp ((gerstewitz_eq_zero_iff_of_mem hK_ne hK_sal he (hp.mem_cone x y)).mp h0)

/-- The distance of `scalarizedMetric` is `scalarizedDist K e p`. -/
@[simp]
lemma scalarizedMetric_dist {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) (x y : X) :
    @dist X (scalarizedMetric hK_ne hK_sal he hp).toDist x y = scalarizedDist K e p x y := by rfl

private lemma exists_pos_smul_coneLl {K : ProperCone ℝ Y} {e c : Y}
    (hc : c ∈ interior (K : Set Y)) :
    ∃ ε : ℝ, 0 < ε ∧ ConeMetric.coneLl (K : Set Y) (ε • e) c := by
  have hcont : Continuous (fun t : ℝ ↦ c - t • e) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hmem0 : interior (K : Set Y) ∈ 𝓝 (c - (0 : ℝ) • e) := by
    simpa using isOpen_interior.mem_nhds hc
  have hnhds : (fun t : ℝ ↦ c - t • e) ⁻¹' interior (K : Set Y) ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds hmem0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ).le]
  exact half_lt_self hδ

/-- TVS-cone convergence `ConeMetric.ConvergesTo (K : Set Y) p u x` is equivalent to convergence
of `u` to `x` in Du's scalarized metric space `scalarizedMetric`. -/
theorem convergesTo_iff_tendsto_scalarizedMetric {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {u : ℕ → X} {x : X} :
    ConeMetric.ConvergesTo (K : Set Y) p u x ↔
      Tendsto u atTop
        (@nhds X (scalarizedMetric hK_ne hK_sal he hp).toUniformSpace.toTopologicalSpace x) := by
  let _ : MetricSpace X := scalarizedMetric hK_ne hK_sal he hp
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  rw [ConeMetric.convergesTo_iff_ge, Metric.tendsto_atTop]
  refine ⟨fun hconv ε hε ↦ ?_, fun htend c hc ↦ ?_⟩
  · have hεe : ConeMetric.coneLl (K : Set Y) 0 (ε • e) :=
      ConeMetric.coneLl_zero_left.mpr (smul_mem_interior_of_pos he hε)
    obtain ⟨N, hN⟩ := hconv (ε • e) hεe
    refine ⟨N, fun n hn ↦ ?_⟩
    exact (gerstewitz_lt_iff_tvs hK he).mpr (hN n hn)
  · obtain ⟨ε, hε, hεc⟩ := exists_pos_smul_coneLl (K := K) (e := e)
      (ConeMetric.coneLl_zero_left.mp hc)
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : ConeMetric.coneLl (K : Set Y) (p (u n) x) (ε • e) :=
      (gerstewitz_lt_iff_tvs hK he).mp (hN n hn)
    exact coneLl_trans hlt hεc

/-- TVS-cone Cauchyness `ConeMetric.IsCauchySeq (K : Set Y) p u` is equivalent to Cauchyness of
`u` in Du's scalarized metric space `scalarizedMetric`. -/
theorem isCauchySeq_iff_cauchySeq_scalarizedMetric {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {u : ℕ → X} :
    ConeMetric.IsCauchySeq (K : Set Y) p u ↔
      @CauchySeq X ℕ (scalarizedMetric hK_ne hK_sal he hp).toUniformSpace _ u := by
  let _ : MetricSpace X := scalarizedMetric hK_ne hK_sal he hp
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  rw [ConeMetric.isCauchySeq_iff, Metric.cauchySeq_iff]
  refine ⟨fun hcauchy ε hε ↦ ?_, fun hcauchy c hc ↦ ?_⟩
  · have hεe : ConeMetric.coneLl (K : Set Y) 0 (ε • e) :=
      ConeMetric.coneLl_zero_left.mpr (smul_mem_interior_of_pos he hε)
    obtain ⟨N, hN⟩ := hcauchy (ε • e) hεe
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    exact (gerstewitz_lt_iff_tvs hK he).mpr (hN i hi j hj)
  · obtain ⟨ε, hε, hεc⟩ := exists_pos_smul_coneLl (K := K) (e := e)
      (ConeMetric.coneLl_zero_left.mp hc)
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hlt : ConeMetric.coneLl (K : Set Y) (p (u i) (u j)) (ε • e) :=
      (gerstewitz_lt_iff_tvs hK he).mp (hN i hi j hj)
    exact coneLl_trans hlt hεc

/-- A TVS-cone metric space `(X, p)` is complete (`ConeMetric.IsComplete`) if and only if its
scalarized metric space `scalarizedMetric` is a `CompleteSpace`. -/
theorem isComplete_iff_completeSpace_scalarizedMetric {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) :
    ConeMetric.IsComplete (K : Set Y) p ↔
      @CompleteSpace X (scalarizedMetric hK_ne hK_sal he hp).toUniformSpace := by
  let _ : MetricSpace X := scalarizedMetric hK_ne hK_sal he hp
  rw [ConeMetric.isComplete_iff]
  refine ⟨fun hcomp ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_,
    fun hcomp u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hcomp u
      ((isCauchySeq_iff_cauchySeq_scalarizedMetric hK_ne hK_sal he hp).mpr hu)
    exact ⟨x, (convergesTo_iff_tendsto_scalarizedMetric hK_ne hK_sal he hp).mp hx⟩
  · have : CompleteSpace X := hcomp
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      ((isCauchySeq_iff_cauchySeq_scalarizedMetric hK_ne hK_sal he hp).mp hu)
    exact ⟨x, (convergesTo_iff_tendsto_scalarizedMetric hK_ne hK_sal he hp).mpr hx⟩

end ScalarizedMetric

end Papers.arxiv_1111_3356
