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

public import Papers.arxiv_1111_3356.Preliminaries
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Analysis.FixedPoint.BoydWong

/-!
# Vectorial and Scalar Comparison Functions, Examples, and Ray Scalarization

This module formalizes the definitions, examples, and auxiliary lemmas of Section 2 of Ion Marian
Olaru, *A note about the relation between fixed point theory on cone metric spaces and fixed point
theory on metric spaces* (`arXiv:1111.3356`):

1. **Vectorial comparison functions (Definition 2.1)**: `IsVectorialComparison` on a cone `K`
   with interior point `e`, together with its API and order consequences.
2. **Examples (Example 1)**:
   - Example 1(i): linear scaling `k ↦ λ • k` for `λ ∈ (0, 1)` in any real TVS (and in particular
     any normed/Banach space with `ConeMetric.IsCone`), plus `not_isVectorialComparison_zero`
     showing `λ = 0` fails the strict positivity condition of Definition 2.1(ii).
   - Example 1(ii): coordinatewise maps `(x, y) ↦ (φ₁ x, φ₂ y)` on the nonnegative quadrant
     `nonnegQuadrant ⊆ ℝ × ℝ`, including explicit counterexamples (`example1_ii_counterexample`,
     `example1_ii_counterexample_single_zero`) to the literal statement in `arXiv:1111.3356` and
     the exact necessary-and-sufficient repair (`example1_ii_iff`, `example1_ii_repaired`).
3. **Rus's scalar comparison lemma (Lemma 2.1)**: exact equivalence between `φ^[n] t → 0` for all
   `t > 0` and `φ t < t` for all `t > 0` for monotone right upper semicontinuous self-maps of
   `[0, ∞)`.
4. **The ray embedding `M(r) = r • e` (Lemma 2.2)**: `rayMap` and all five assertions of
   Lemma 2.2, including strict monotonicity of `ProperCone.gerstewitz` with respect to `≪`.

## Main declarations

- `Papers.arxiv_1111_3356.IsVectorialComparison`,
  `Papers.arxiv_1111_3356.isVectorialComparison_def`,
  `Papers.arxiv_1111_3356.isVectorialComparison_iff`.
- `Papers.arxiv_1111_3356.example1_i`, `Papers.arxiv_1111_3356.example1_i_banach`,
  `Papers.arxiv_1111_3356.not_isVectorialComparison_zero`.
- `Papers.arxiv_1111_3356.nonnegQuadrant`, `Papers.arxiv_1111_3356.nonnegQuadrantCone`,
  `Papers.arxiv_1111_3356.example1_ii_counterexample`,
  `Papers.arxiv_1111_3356.example1_ii_counterexample_single_zero`,
  `Papers.arxiv_1111_3356.example1_ii_iff`, `Papers.arxiv_1111_3356.example1_ii_repaired`.
- `Papers.arxiv_1111_3356.lemma2_1`,
  `Papers.arxiv_1111_3356.isComparisonFunction_of_rightUSC_lt`.
- `Papers.arxiv_1111_3356.rayMap`, `Papers.arxiv_1111_3356.rayMap_zero`,
  `Papers.arxiv_1111_3356.rayMap_mono`, `Papers.arxiv_1111_3356.coneLe_rayMap_gerstewitz`,
  `Papers.arxiv_1111_3356.gerstewitz_rayMap_le`,
  `Papers.arxiv_1111_3356.gerstewitz_rayMap_eq`,
  `Papers.arxiv_1111_3356.gerstewitz_strictMono_coneLl`,
  `Papers.arxiv_1111_3356.lemma2_2`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1111_3356

/-! ### Definition 2.1: Vectorial Comparison Functions -/

section VectorialComparison

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A function `φ : Y → Y` is a *vectorial comparison function* on a cone `K ⊆ Y` relative to
`e : Y` (Definition 2.1, `\label{def2}` of `arXiv:1111.3356`) if it maps `K` into `K` and
satisfies:
1. monotonicity on `K` with respect to `≤_K`;
2. `φ 0 = 0` and `0 <_K φ k <_K k` for all `k ∈ K \ {0}`;
3. `k ∈ interior K → k - φ k ∈ interior K`;
4. right continuity along the ray `t ↦ t • e` at every `t₀ ≥ 0`. -/
def IsVectorialComparison (K : Set Y) (e : Y) (φ : Y → Y) : Prop :=
  MapsTo φ K K ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ConeMetric.coneLe K k₁ k₂ → ConeMetric.coneLe K (φ k₁) (φ k₂)) ∧
    (φ 0 = 0 ∧ ∀ k ∈ K, k ≠ 0 → ConeMetric.coneLt K 0 (φ k) ∧ ConeMetric.coneLt K (φ k) k) ∧
    (∀ k ∈ interior K, k - φ k ∈ interior K) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t : ℝ ↦ φ (t • e)) (𝓝[>] t₀) (𝓝 (φ (t₀ • e))))

/-- Definitional equality for `IsVectorialComparison`. -/
lemma isVectorialComparison_def (K : Set Y) (e : Y) (φ : Y → Y) :
    IsVectorialComparison K e φ =
      (MapsTo φ K K ∧
        (∀ k₁ ∈ K, ∀ k₂ ∈ K, ConeMetric.coneLe K k₁ k₂ → ConeMetric.coneLe K (φ k₁) (φ k₂)) ∧
        (φ 0 = 0 ∧ ∀ k ∈ K, k ≠ 0 → ConeMetric.coneLt K 0 (φ k) ∧ ConeMetric.coneLt K (φ k) k) ∧
        (∀ k ∈ interior K, k - φ k ∈ interior K) ∧
        (∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t : ℝ ↦ φ (t • e)) (𝓝[>] t₀) (𝓝 (φ (t₀ • e))))) :=
  by rfl

/-- Characterization of `IsVectorialComparison`. -/
@[grind =]
lemma isVectorialComparison_iff {K : Set Y} {e : Y} {φ : Y → Y} :
    IsVectorialComparison K e φ ↔
      MapsTo φ K K ∧
        (∀ k₁ ∈ K, ∀ k₂ ∈ K, ConeMetric.coneLe K k₁ k₂ → ConeMetric.coneLe K (φ k₁) (φ k₂)) ∧
        (φ 0 = 0 ∧ ∀ k ∈ K, k ≠ 0 → ConeMetric.coneLt K 0 (φ k) ∧ ConeMetric.coneLt K (φ k) k) ∧
        (∀ k ∈ interior K, k - φ k ∈ interior K) ∧
        (∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t : ℝ ↦ φ (t • e)) (𝓝[>] t₀) (𝓝 (φ (t₀ • e)))) :=
  by exact Iff.rfl

/-- A vectorial comparison function maps `K` into `K`. -/
lemma IsVectorialComparison.mapsTo {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) : MapsTo φ K K := hφ.1

/-- Monotonicity of a vectorial comparison function on `K`. -/
lemma IsVectorialComparison.mono {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) {k₁ k₂ : Y} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (hle : ConeMetric.coneLe K k₁ k₂) : ConeMetric.coneLe K (φ k₁) (φ k₂) :=
  hφ.2.1 k₁ hk₁ k₂ hk₂ hle

/-- Every vectorial comparison function fixes `0`. -/
lemma IsVectorialComparison.map_zero {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) : φ 0 = 0 := hφ.2.2.1.1

/-- For `k ∈ K \ {0}`, a vectorial comparison function satisfies `0 <_K φ k <_K k`. -/
lemma IsVectorialComparison.coneLt_of_ne_zero {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) {k : Y} (hk : k ∈ K) (hk0 : k ≠ 0) :
    ConeMetric.coneLt K 0 (φ k) ∧ ConeMetric.coneLt K (φ k) k :=
  hφ.2.2.1.2 k hk hk0

/-- For every `k ∈ K`, `φ k ≤_K k` provided `0 ∈ K`. -/
lemma IsVectorialComparison.coneLe_self {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) (h0 : (0 : Y) ∈ K) {k : Y} (hk : k ∈ K) :
    ConeMetric.coneLe K (φ k) k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [hφ.map_zero, ConeMetric.coneLe_iff, sub_self]
    exact h0
  · exact (hφ.coneLt_of_ne_zero hk hk0).2.1

/-- Interior contraction property: `k ∈ interior K` implies `φ k ≪ k`. -/
lemma IsVectorialComparison.coneLl_of_mem_interior {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) {k : Y} (hk : k ∈ interior K) :
    ConeMetric.coneLl K (φ k) k :=
  hφ.2.2.2.1 k hk

/-- Right continuity along `t ↦ t • e` on `𝓝[>] t₀` for `t₀ ≥ 0`. -/
lemma IsVectorialComparison.tendsto_nhdsWithin_Ioi {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t : ℝ ↦ φ (t • e)) (𝓝[>] t₀) (𝓝 (φ (t₀ • e))) :=
  hφ.2.2.2.2 t₀ ht₀

/-- Right continuity along `t ↦ t • e` on `𝓝[≥] t₀` for `t₀ ≥ 0`. -/
lemma IsVectorialComparison.continuousWithinAt_ray {K : Set Y} {e : Y} {φ : Y → Y}
    (hφ : IsVectorialComparison K e φ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (fun t : ℝ ↦ φ (t • e)) (Ici t₀) t₀ :=
  continuousWithinAt_Ioi_iff_Ici.mp (hφ.tendsto_nhdsWithin_Ioi ht₀)

end VectorialComparison

/-! ### Example 1(i): Positive Linear Scaling `k ↦ λ • k` -/

section Example1i

/-- Example 1(i) in any real TVS: for a TVS cone `K`, any direction `e : E`, and `λ ∈ (0, 1)`,
the linear contraction `k ↦ λ • k` is a vectorial comparison function on `K`. -/
theorem example1_i {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsTVSCone K) (e : E) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsVectorialComparison K e (fun k ↦ lam • k) := by
  refine ⟨fun k hk ↦ hK.smul_mem hlam0.le hk, ?_, ⟨smul_zero lam, fun k hk hk0 ↦ ?_⟩, ?_, ?_⟩
  · intro k₁ _ k₂ _ hle
    rw [ConeMetric.coneLe_iff] at hle ⊢
    rw [← smul_sub]
    exact hK.smul_mem hlam0.le hle
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [ConeMetric.coneLe_iff, sub_zero]
      exact hK.smul_mem hlam0.le hk
    · exact fun h ↦ hk0 ((smul_eq_zero.mp h.symm).resolve_left hlam0.ne')
    · rw [ConeMetric.coneLe_iff, show k - lam • k = (1 - lam) • k by module]
      exact hK.smul_mem (sub_nonneg.mpr hlam1.le) hk
    · intro h
      dsimp only at h
      have hsub : (1 - lam) • k = 0 := by
        rw [show (1 - lam) • k = k - lam • k by module, h, sub_self]
      exact hk0 ((smul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hlam1).ne')
  · intro k hk
    rw [show k - lam • k = (1 - lam) • k by module]
    have hk' : k ∈ interior (hK.toProperCone : Set E) := by rwa [hK.coe_toProperCone]
    have hmem := smul_mem_interior_of_pos (K := hK.toProperCone) hk' (sub_pos.mpr hlam1)
    rwa [hK.coe_toProperCone] at hmem
  · intro t₀ _
    have hcont : Continuous (fun t : ℝ ↦ lam • (t • e)) :=
      continuous_const.smul (continuous_id.smul continuous_const)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Example 1(i) stated explicitly in a real normed (in particular Banach) space on the canonical
`ConeMetric.IsCone` carrier. -/
theorem example1_i_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : ConeMetric.IsCone K) (e : E) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsVectorialComparison K e (fun k ↦ lam • k) :=
  example1_i (isTVSCone_iff_isCone.mpr hK) e hlam0 hlam1

/-- The zero map `k ↦ 0` (`λ = 0`) is never a vectorial comparison function on a TVS cone `K`,
because `K ≠ {0}` provides a nonzero `k ∈ K` violating `0 <_K φ k` in Definition 2.1(ii). -/
theorem not_isVectorialComparison_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {K : Set E} (hK : IsTVSCone K) (e : E) :
    ¬ IsVectorialComparison K e (fun _ : E ↦ (0 : E)) := by
  intro hφ
  have hex : ∃ k ∈ K, k ≠ 0 := by
    by_contra! hall
    apply hK.ne_singleton_zero
    ext x
    simp only [mem_singleton_iff]
    exact ⟨hall x, fun hx ↦ hx ▸ hK.zero_mem⟩
  obtain ⟨k, hk, hk0⟩ := hex
  exact (hφ.coneLt_of_ne_zero hk hk0).1.2 rfl

end Example1i

/-! ### Example 1(ii): Nonnegative Quadrant in `ℝ × ℝ`, Counterexample, and Sharp Repair -/

section Example1ii

/-- The nonnegative quadrant `{(x, y) ∈ ℝ × ℝ | 0 ≤ x ∧ 0 ≤ y}` of Example 1(ii). -/
def nonnegQuadrant : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- Definitional equality for `nonnegQuadrant`. -/
lemma nonnegQuadrant_def : nonnegQuadrant = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by rfl

/-- Membership characterization for `nonnegQuadrant`. -/
@[simp, grind =]
lemma mem_nonnegQuadrant_iff {p : ℝ × ℝ} : p ∈ nonnegQuadrant ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  exact Iff.rfl

/-- `nonnegQuadrant` is a TVS cone in `ℝ × ℝ`. -/
theorem isTVSCone_nonnegQuadrant : IsTVSCone nonnegQuadrant := by
  rw [isTVSCone_iff]
  refine ⟨?_, ⟨(0, 0), le_rfl, le_rfl⟩, ?_, ?_, ?_⟩
  · have heq : nonnegQuadrant = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
      ext ⟨a, b⟩
      simp [mem_nonnegQuadrant_iff]
    rw [heq]
    exact isClosed_Ici.prod isClosed_Ici
  · intro heq
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ nonnegQuadrant := ⟨zero_le_one, le_rfl⟩
    rw [heq, mem_singleton_iff] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · intro a b ha hb x hx y hy
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_nonnegQuadrant_iff, Set.mem_neg, Prod.fst_neg, Prod.snd_neg,
      Left.nonneg_neg_iff, mem_singleton_iff, Prod.mk_eq_zero]
    constructor
    · rintro ⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩
      exact ⟨le_antisymm hx2 hx1, le_antisymm hy2 hy1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

/-- Canonical `ProperCone ℝ (ℝ × ℝ)` for the nonnegative quadrant. -/
def nonnegQuadrantCone : ProperCone ℝ (ℝ × ℝ) :=
  isTVSCone_nonnegQuadrant.toProperCone

/-- Underlying set of `nonnegQuadrantCone`. -/
@[simp]
lemma coe_nonnegQuadrantCone : (nonnegQuadrantCone : Set (ℝ × ℝ)) = nonnegQuadrant := by
  exact isTVSCone_nonnegQuadrant.coe_toProperCone

/-- `nonnegQuadrantCone` is salient. -/
theorem isSalient_nonnegQuadrantCone : nonnegQuadrantCone.IsSalient :=
  isTVSCone_nonnegQuadrant.isSalient_toProperCone

/-- `nonnegQuadrantCone` is distinct from `{0}`. -/
theorem nonnegQuadrantCone_ne_singleton_zero :
    (nonnegQuadrantCone : Set (ℝ × ℝ)) ≠ {(0 : ℝ × ℝ)} := by
  rw [coe_nonnegQuadrantCone]
  exact isTVSCone_nonnegQuadrant.ne_singleton_zero

/-- Exact interior of `nonnegQuadrant`: strictly positive coordinates. -/
theorem mem_interior_nonnegQuadrant_iff {p : ℝ × ℝ} :
    p ∈ interior nonnegQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := by
  have heq : nonnegQuadrant = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    ext ⟨a, b⟩
    simp [mem_nonnegQuadrant_iff]
  rw [heq, interior_prod_eq, interior_Ici, mem_prod, mem_Ioi, mem_Ioi]

/-- `(1, 1)` lies in the interior of `nonnegQuadrant`. -/
theorem one_one_mem_interior_nonnegQuadrant : ((1 : ℝ), (1 : ℝ)) ∈ interior nonnegQuadrant :=
  mem_interior_nonnegQuadrant_iff.mpr ⟨zero_lt_one, zero_lt_one⟩

/-- Counterexample to the literal statement of Example 1(ii) in `arXiv:1111.3356` (`main.tex:170`):
the constant-zero functions `φ₁ = φ₂ = 0` map `[0, ∞)` into `[0, ∞)` and satisfy (a) monotonicity,
(b) `φᵢ t < t` for all `t > 0`, and (c) right continuity, yet `(x, y) ↦ (φ₁ x, φ₂ y)` fails
`IsVectorialComparison` on `nonnegQuadrant` for every `e : ℝ × ℝ`. -/
theorem example1_ii_counterexample (e : ℝ × ℝ) :
    let φ₁ : ℝ → ℝ := fun _ ↦ 0
    let φ₂ : ℝ → ℝ := fun _ ↦ 0
    MapsTo φ₁ (Ici 0) (Ici 0) ∧ MapsTo φ₂ (Ici 0) (Ici 0) ∧
      MonotoneOn φ₁ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧
      (∀ t : ℝ, 0 < t → φ₁ t < t) ∧ (∀ t : ℝ, 0 < t → φ₂ t < t) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₁ (Ici t) t) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₂ (Ici t) t) ∧
      ¬ IsVectorialComparison nonnegQuadrant e (fun p : ℝ × ℝ ↦ (φ₁ p.1, φ₂ p.2)) := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun _ ht ↦ ht, fun _ ht ↦ ht, fun _ _ ↦ continuousWithinAt_const,
    fun _ _ ↦ continuousWithinAt_const, ?_⟩
  exact not_isVectorialComparison_zero isTVSCone_nonnegQuadrant e

/-- A second counterexample to Example 1(ii) where only one coordinate vanishes (`φ₁ = 0`,
`φ₂ t = t / 2`), showing that strict positivity on `(0, ∞)` is required of *both* `φ₁` and `φ₂`
because boundary points `(t, 0) ∈ K \ {0}` test `φ₁` alone. -/
theorem example1_ii_counterexample_single_zero (e : ℝ × ℝ) :
    let φ₁ : ℝ → ℝ := fun _ ↦ 0
    let φ₂ : ℝ → ℝ := fun t ↦ t / 2
    MapsTo φ₁ (Ici 0) (Ici 0) ∧ MapsTo φ₂ (Ici 0) (Ici 0) ∧
      MonotoneOn φ₁ (Ici 0) ∧ MonotoneOn φ₂ (Ici 0) ∧
      (∀ t : ℝ, 0 < t → φ₁ t < t) ∧ (∀ t : ℝ, 0 < t → φ₂ t < t) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₁ (Ici t) t) ∧
      (∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₂ (Ici t) t) ∧
      ¬ IsVectorialComparison nonnegQuadrant e (fun p : ℝ × ℝ ↦ (φ₁ p.1, φ₂ p.2)) := by
  refine ⟨fun _ _ ↦ le_rfl, fun t ht ↦ div_nonneg ht (by norm_num),
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ h ↦ by linarith,
    fun _ ht ↦ ht, fun _ ht ↦ by linarith,
    fun _ _ ↦ continuousWithinAt_const,
    fun _ _ ↦ (continuous_id.div_const (2 : ℝ)).continuousWithinAt, ?_⟩
  intro hφ
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ nonnegQuadrant := ⟨zero_le_one, le_rfl⟩
  have hne : ((1 : ℝ), (0 : ℝ)) ≠ (0 : ℝ × ℝ) := by simp
  have hpos := (hφ.coneLt_of_ne_zero hmem hne).1.2
  exact hpos (by ext <;> simp)

private lemma map_zero_of_monotoneOn_lt {g : ℝ → ℝ}
    (hmaps : MapsTo g (Ici 0) (Ici 0)) (hmono : MonotoneOn g (Ici 0))
    (hlt : ∀ t : ℝ, 0 < t → g t < t) : g 0 = 0 := by
  refine le_antisymm ?_ (hmaps (le_rfl : (0 : ℝ) ∈ Ici 0))
  by_contra! hpos
  have hlt' : g (g 0) < g 0 := hlt (g 0) hpos
  have hle' : g 0 ≤ g (g 0) := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hpos.le hpos.le
  linarith

/-- Sharp necessary-and-sufficient characterization for Example 1(ii): under hypotheses (a)–(c)
and `e ∈ interior nonnegQuadrant`, `(x, y) ↦ (φ₁ x, φ₂ y)` is a vectorial comparison function if
and only if `0 < φ₁ t` and `0 < φ₂ t` for every `t > 0`. -/
theorem example1_ii_iff {e : ℝ × ℝ} (he : e ∈ interior nonnegQuadrant) {φ₁ φ₂ : ℝ → ℝ}
    (hmaps₁ : MapsTo φ₁ (Ici 0) (Ici 0)) (hmaps₂ : MapsTo φ₂ (Ici 0) (Ici 0))
    (hmono₁ : MonotoneOn φ₁ (Ici 0)) (hmono₂ : MonotoneOn φ₂ (Ici 0))
    (hlt₁ : ∀ t : ℝ, 0 < t → φ₁ t < t) (hlt₂ : ∀ t : ℝ, 0 < t → φ₂ t < t)
    (hrc₁ : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₁ (Ici t) t)
    (hrc₂ : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₂ (Ici t) t) :
    IsVectorialComparison nonnegQuadrant e (fun p : ℝ × ℝ ↦ (φ₁ p.1, φ₂ p.2)) ↔
      (∀ t : ℝ, 0 < t → 0 < φ₁ t) ∧ (∀ t : ℝ, 0 < t → 0 < φ₂ t) := by
  have hφ₁0 : φ₁ 0 = 0 := map_zero_of_monotoneOn_lt hmaps₁ hmono₁ hlt₁
  have hφ₂0 : φ₂ 0 = 0 := map_zero_of_monotoneOn_lt hmaps₂ hmono₂ hlt₂
  constructor
  · intro hφ
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hne : (t, (0 : ℝ)) ≠ (0 : ℝ × ℝ) := fun h ↦ ht.ne' (congrArg Prod.fst h)
      have h0ne := (hφ.coneLt_of_ne_zero ⟨ht.le, le_rfl⟩ hne).1.2
      have hφt_ne : φ₁ t ≠ 0 := by
        intro h0
        apply h0ne
        ext <;> simp [h0, hφ₂0]
      exact lt_of_le_of_ne (hmaps₁ ht.le) hφt_ne.symm
    · have hne : ((0 : ℝ), t) ≠ (0 : ℝ × ℝ) := fun h ↦ ht.ne' (congrArg Prod.snd h)
      have h0ne := (hφ.coneLt_of_ne_zero ⟨le_rfl, ht.le⟩ hne).1.2
      have hφt_ne : φ₂ t ≠ 0 := by
        intro h0
        apply h0ne
        ext <;> simp [h0, hφ₁0]
      exact lt_of_le_of_ne (hmaps₂ ht.le) hφt_ne.symm
  · rintro ⟨hpos₁, hpos₂⟩
    have hle₁ : ∀ t : ℝ, 0 ≤ t → φ₁ t ≤ t := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | htpos
      · exact hφ₁0.le
      · exact (hlt₁ t htpos).le
    have hle₂ : ∀ t : ℝ, 0 ≤ t → φ₂ t ≤ t := fun t ht ↦ by
      rcases ht.eq_or_lt with rfl | htpos
      · exact hφ₂0.le
      · exact (hlt₂ t htpos).le
    refine ⟨fun p hp ↦ ⟨hmaps₁ hp.1, hmaps₂ hp.2⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro k₁ hk₁ k₂ hk₂ hle
      rw [ConeMetric.coneLe_iff, mem_nonnegQuadrant_iff] at hle ⊢
      exact ⟨sub_nonneg.mpr (hmono₁ hk₁.1 hk₂.1 (sub_nonneg.mp hle.1)),
        sub_nonneg.mpr (hmono₂ hk₁.2 hk₂.2 (sub_nonneg.mp hle.2))⟩
    · ext <;> simp [hφ₁0, hφ₂0]
    · intro k hk hk0
      have hcoord : 0 < k.1 ∨ 0 < k.2 := by
        rcases hk.1.eq_or_lt with h1 | h1
        · rcases hk.2.eq_or_lt with h2 | h2
          · exfalso; exact hk0 (Prod.ext h1.symm h2.symm)
          · exact Or.inr h2
        · exact Or.inl h1
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [ConeMetric.coneLe_iff, sub_zero]
        exact ⟨hmaps₁ hk.1, hmaps₂ hk.2⟩
      · intro h0
        rcases hcoord with h1 | h2
        · exact (hpos₁ k.1 h1).ne (congrArg Prod.fst h0)
        · exact (hpos₂ k.2 h2).ne (congrArg Prod.snd h0)
      · rw [ConeMetric.coneLe_iff, mem_nonnegQuadrant_iff]
        exact ⟨sub_nonneg.mpr (hle₁ k.1 hk.1), sub_nonneg.mpr (hle₂ k.2 hk.2)⟩
      · intro heq
        rcases hcoord with h1 | h2
        · exact (hlt₁ k.1 h1).ne (congrArg Prod.fst heq)
        · exact (hlt₂ k.2 h2).ne (congrArg Prod.snd heq)
    · intro k hk
      rw [mem_interior_nonnegQuadrant_iff] at hk ⊢
      exact ⟨sub_pos.mpr (hlt₁ k.1 hk.1), sub_pos.mpr (hlt₂ k.2 hk.2)⟩
    · intro t₀ ht₀
      obtain ⟨he1, he2⟩ := mem_interior_nonnegQuadrant_iff.mp he
      have ht1 : Tendsto (fun t : ℝ ↦ t * e.1) (𝓝[>] t₀) (𝓝[≥] (t₀ * e.1)) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩
        exact mul_le_mul_of_nonneg_right (le_of_lt ht) he1.le
      have ht2 : Tendsto (fun t : ℝ ↦ t * e.2) (𝓝[>] t₀) (𝓝[≥] (t₀ * e.2)) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨(continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun t ht ↦ ?_⟩
        exact mul_le_mul_of_nonneg_right (le_of_lt ht) he2.le
      have hc1 : Tendsto (fun t : ℝ ↦ φ₁ (t * e.1)) (𝓝[>] t₀) (𝓝 (φ₁ (t₀ * e.1))) :=
        (hrc₁ (t₀ * e.1) (mul_nonneg ht₀ he1.le)).tendsto.comp ht1
      have hc2 : Tendsto (fun t : ℝ ↦ φ₂ (t * e.2)) (𝓝[>] t₀) (𝓝 (φ₂ (t₀ * e.2))) :=
        (hrc₂ (t₀ * e.2) (mul_nonneg ht₀ he2.le)).tendsto.comp ht2
      exact hc1.prodMk_nhds hc2

/-- Repaired sufficiency direction of Example 1(ii). -/
theorem example1_ii_repaired {e : ℝ × ℝ} (he : e ∈ interior nonnegQuadrant) {φ₁ φ₂ : ℝ → ℝ}
    (hmaps₁ : MapsTo φ₁ (Ici 0) (Ici 0)) (hmaps₂ : MapsTo φ₂ (Ici 0) (Ici 0))
    (hmono₁ : MonotoneOn φ₁ (Ici 0)) (hmono₂ : MonotoneOn φ₂ (Ici 0))
    (hpos₁ : ∀ t : ℝ, 0 < t → 0 < φ₁ t) (hpos₂ : ∀ t : ℝ, 0 < t → 0 < φ₂ t)
    (hlt₁ : ∀ t : ℝ, 0 < t → φ₁ t < t) (hlt₂ : ∀ t : ℝ, 0 < t → φ₂ t < t)
    (hrc₁ : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₁ (Ici t) t)
    (hrc₂ : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt φ₂ (Ici t) t) :
    IsVectorialComparison nonnegQuadrant e (fun p : ℝ × ℝ ↦ (φ₁ p.1, φ₂ p.2)) :=
  (example1_ii_iff he hmaps₁ hmaps₂ hmono₁ hmono₂ hlt₁ hlt₂ hrc₁ hrc₂).mpr ⟨hpos₁, hpos₂⟩

end Example1ii

/-! ### Lemma 2.1 (Rus): Equivalence for Monotone Right Upper Semicontinuous Functions -/

section Lemma21

/-- Strengthened version of Lemma 2.1 requiring right upper semicontinuity only on `(0, ∞)`. -/
theorem tendsto_iterate_zero_iff_lt_self_of_rightUSC {φ : ℝ → ℝ}
    (hmaps : MapsTo φ (Ici 0) (Ici 0)) (hmono : MonotoneOn φ (Ici 0))
    (husc : ∀ t : ℝ, 0 < t → UpperSemicontinuousWithinAt φ (Ici t) t) :
    (∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ ↦ (φ^[n]) t) atTop (𝓝 0)) ↔
      (∀ t : ℝ, 0 < t → φ t < t) := by
  constructor
  · intro htend t ht
    exact IsComparisonFunction.apply_lt_self ⟨hmaps, hmono, htend⟩ ht
  · intro hlt t ht
    have hφ0 : φ 0 = 0 := map_zero_of_monotoneOn_lt hmaps hmono hlt
    have hle_self : ∀ s : ℝ, 0 ≤ s → φ s ≤ s := fun s hs ↦ by
      rcases hs.eq_or_lt with rfl | hspos
      · exact hφ0.le
      · exact (hlt s hspos).le
    have hnonneg : ∀ n : ℕ, 0 ≤ (φ^[n]) t := by
      intro n
      induction n with
      | zero => exact ht.le
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hmaps ih
    have hanti : Antitone (fun n : ℕ ↦ (φ^[n]) t) :=
      antitone_nat_of_succ_le fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact hle_self ((φ^[n]) t) (hnonneg n)
    have hbdd : BddBelow (range (fun n : ℕ ↦ (φ^[n]) t)) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
    set L : ℝ := ⨅ n : ℕ, (φ^[n]) t
    have htendL : Tendsto (fun n : ℕ ↦ (φ^[n]) t) atTop (𝓝 L) :=
      tendsto_atTop_ciInf hanti hbdd
    have hL_nonneg : 0 ≤ L := le_ciInf hnonneg
    have hL_le : ∀ n : ℕ, L ≤ (φ^[n]) t := fun n ↦ ciInf_le hbdd n
    have hL_eq : L = 0 := by
      by_contra hLne
      have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hLne)
      set η : ℝ := (φ L + L) / 2 with hη_def
      have hφL_lt_η : φ L < η := by rw [hη_def]; linarith [hlt L hLpos]
      have hη_lt_L : η < L := by rw [hη_def]; linarith [hlt L hLpos]
      have hev_nhds : ∀ᶠ s in 𝓝[Ici L] L, φ s < η := husc L hLpos η hφL_lt_η
      have htend_within : Tendsto (fun n : ℕ ↦ (φ^[n]) t) atTop (𝓝[Ici L] L) :=
        tendsto_nhdsWithin_iff.mpr ⟨htendL, Eventually.of_forall hL_le⟩
      have hev_nat : ∀ᶠ n : ℕ in atTop, φ ((φ^[n]) t) < η :=
        htend_within.eventually hev_nhds
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_nat
      have hlt_L : (φ^[N + 1]) t < L := by
        rw [Function.iterate_succ_apply']
        exact (hN N le_rfl).trans hη_lt_L
      exact not_lt_of_ge (hL_le (N + 1)) hlt_L
    rwa [hL_eq] at htendL

/-- Lemma 2.1 (`\label{l3}`, citing Rus, 1983): if `φ : [0, ∞) → [0, ∞)` is increasing and right
upper semicontinuous on `[0, ∞)`, then `φ^[n] t → 0` for all `t > 0` if and only if `φ t < t` for
all `t > 0`. -/
theorem lemma2_1 {φ : ℝ → ℝ}
    (hmaps : MapsTo φ (Ici 0) (Ici 0)) (hmono : MonotoneOn φ (Ici 0))
    (husc : ∀ t : ℝ, 0 ≤ t → UpperSemicontinuousWithinAt φ (Ici t) t) :
    (∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ ↦ (φ^[n]) t) atTop (𝓝 0)) ↔
      (∀ t : ℝ, 0 < t → φ t < t) :=
  tendsto_iterate_zero_iff_lt_self_of_rightUSC hmaps hmono fun t ht ↦ husc t ht.le

/-- Any increasing right upper semicontinuous self-map `φ` of `[0, ∞)` satisfying `φ t < t` for
all `t > 0` is a canonical `IsComparisonFunction`. -/
theorem isComparisonFunction_of_rightUSC_lt {φ : ℝ → ℝ}
    (hmaps : MapsTo φ (Ici 0) (Ici 0)) (hmono : MonotoneOn φ (Ici 0))
    (husc : ∀ t : ℝ, 0 ≤ t → UpperSemicontinuousWithinAt φ (Ici t) t)
    (hlt : ∀ t : ℝ, 0 < t → φ t < t) :
    IsComparisonFunction φ :=
  ⟨hmaps, hmono, (lemma2_1 hmaps hmono husc).mpr hlt⟩

end Lemma21

/-! ### Lemma 2.2: The Ray Map `M(r) = r • e` -/

section RayMapDef

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- The ray embedding `M(r) = r • e` of Lemma 2.2. -/
def rayMap (e : Y) (r : ℝ) : Y := r • e

/-- Definitional equality for `rayMap`. -/
lemma rayMap_def (e : Y) : rayMap e = fun r : ℝ ↦ r • e := by rfl

/-- Pointwise evaluation of `rayMap`. -/
@[simp]
lemma rayMap_apply (e : Y) (r : ℝ) : rayMap e r = r • e := by rfl

/-- Lemma 2.2(i): `M(0) = 0`. -/
theorem rayMap_zero (e : Y) : rayMap e 0 = 0 := by
  rw [rayMap_apply, zero_smul]

end RayMapDef

section Lemma22

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Lemma 2.2(ii): if `r₁ ≤ r₂`, then `M(r₁) ≤_K M(r₂)` whenever `e ∈ K`. -/
theorem rayMap_mono {K : ProperCone ℝ Y} {e : Y} (he : e ∈ K) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ConeMetric.coneLe (K : Set Y) (rayMap e r₁) (rayMap e r₂) := by
  rw [ConeMetric.coneLe_iff, rayMap_apply, rayMap_apply, ← sub_smul]
  exact K.smul_mem he (sub_nonneg.mpr hr)

/-- For `0 ≤ t` and `e ∈ K`, `M(t) ∈ K`. -/
theorem rayMap_mem_of_nonneg {K : ProperCone ℝ Y} {e : Y} (he : e ∈ K) {t : ℝ} (ht : 0 ≤ t) :
    rayMap e t ∈ K := by
  rw [rayMap_apply]
  exact K.smul_mem he ht

section TVSRay

variable [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

/-- Lemma 2.2(iii): `y ≤_K M(ξ_e(y))` for all `y ∈ Y`. -/
theorem coneLe_rayMap_gerstewitz {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) (y : Y) :
    ConeMetric.coneLe (K : Set Y) y (rayMap e (K.gerstewitz e y)) := by
  rw [ConeMetric.coneLe_iff, rayMap_apply]
  exact (gerstewitz_le_iff_tvs hK he).mp le_rfl

/-- Lemma 2.2(iv): `ξ_e(M(r)) ≤ r` for all `r ∈ ℝ`. -/
theorem gerstewitz_rayMap_le {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) (r : ℝ) :
    K.gerstewitz e (rayMap e r) ≤ r := by
  rw [gerstewitz_le_iff_tvs hK he, rayMap_apply, sub_self]
  exact K.zero_mem

/-- Exact evaluation on the ray: `ξ_e(r • e) = r` for all `r ∈ ℝ`. -/
theorem gerstewitz_rayMap_eq {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) (r : ℝ) :
    K.gerstewitz e (rayMap e r) = r := by
  refine le_antisymm (gerstewitz_rayMap_le hK he r) ?_
  by_contra! hlt
  have hmem := (gerstewitz_le_iff_tvs hK he).mp
    (le_rfl : K.gerstewitz e (rayMap e r) ≤ K.gerstewitz e (rayMap e r))
  rw [rayMap_apply, ← sub_smul] at hmem
  have hpos : 0 < r - K.gerstewitz e (r • e) := sub_pos.mpr hlt
  have hneg : -e ∈ K := by
    have hscaled := K.smul_mem hmem (inv_nonneg.mpr hpos.le)
    rw [smul_smul, show (r - K.gerstewitz e (r • e))⁻¹ * (K.gerstewitz e (r • e) - r) = -1 by
      field_simp [hpos.ne']; ring, neg_one_smul] at hscaled
    exact hscaled
  exact neg_notMem_of_mem_interior_tvs hK he hneg

/-- Lemma 2.2(v): if `y₁ ≪ y₂`, then `ξ_e(y₁) < ξ_e(y₂)`. -/
theorem gerstewitz_strictMono_coneLl {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {y₁ y₂ : Y}
    (hll : ConeMetric.coneLl (K : Set Y) y₁ y₂) :
    K.gerstewitz e y₁ < K.gerstewitz e y₂ := by
  have hle : ConeMetric.coneLe (K : Set Y) y₂ (rayMap e (K.gerstewitz e y₂)) :=
    coneLe_rayMap_gerstewitz hK he y₂
  have hll' : ConeMetric.coneLl (K : Set Y) y₁ (rayMap e (K.gerstewitz e y₂)) :=
    coneLl_of_coneLl_of_coneLe hll hle
  exact (gerstewitz_lt_iff_tvs hK he).mpr hll'

/-- Combined statement of Lemma 2.2 for a salient nontrivial cone `K` and
interior direction `e ∈ interior K` in any real topological vector space. -/
theorem lemma2_2 {K : ProperCone ℝ Y} (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) :
    rayMap e 0 = 0 ∧
      (∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → ConeMetric.coneLe (K : Set Y) (rayMap e r₁) (rayMap e r₂)) ∧
      (∀ y : Y, ConeMetric.coneLe (K : Set Y) y (rayMap e (K.gerstewitz e y))) ∧
      (∀ r : ℝ, K.gerstewitz e (rayMap e r) ≤ r) ∧
      (∀ y₁ y₂ : Y, ConeMetric.coneLl (K : Set Y) y₁ y₂ →
        K.gerstewitz e y₁ < K.gerstewitz e y₂) := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  exact ⟨rayMap_zero e,
    fun _ _ hr ↦ rayMap_mono (interior_subset he) hr,
    fun y ↦ coneLe_rayMap_gerstewitz hK he y,
    fun r ↦ gerstewitz_rayMap_le hK he r,
    fun _ _ hll ↦ gerstewitz_strictMono_coneLl hK he hll⟩

end TVSRay

end Lemma22

end Papers.arxiv_1111_3356
