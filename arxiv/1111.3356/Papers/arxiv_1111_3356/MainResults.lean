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

public import Papers.arxiv_1111_3356.Comparison

/-!
# Main Results: Scalarization of Vectorial Contractions, Fixed Points, and Remarks

This module formalizes the main theorems and remarks of Section 2 of Ion Marian Olaru, *A note
about the relation between fixed point theory on cone metric spaces and fixed point theory on
metric spaces* (`arXiv:1111.3356`):

1. **Scalarized comparison function (`scalarizedComparison`) and Theorem 2.1**:
   given a vectorial comparison function `φ` on a solid salient cone `K` with interior point `e`,
   `ψ(t) = ξ_e(φ(t • e))` is both a canonical scalar comparison function (`IsComparisonFunction`)
   and a Boyd–Wong gauge (`Metric.IsBoydWongGauge`), and any `φ`-contraction on `(X, p)` satisfies
   `d_p(f x, f y) ≤ ψ (d_p x y)`.
2. **Corollary 2.1**: every `φ`-contraction on a nonempty complete TVS-cone metric
   space has a unique fixed point, obtained via Theorem 2.1 and the Boyd–Wong fixed point theorem
   (`Metric.IsBoydWongGauge.existsUnique_fixedPoint`), with TVS-cone convergence of all Picard
   iterates.
3. **Remarks 2.1 and 2.2**: recovery of W.-S. Du's (2010) linear
   TVS-cone contraction theorem and L.-G. Huang–X. Zhang's (2007) Banach cone-metric contraction
   theorem for all `λ ∈ [0, 1)`.
4. **Remark 2.3**: implication `ConditionC → ConditionC1` for generalized pairs
   `(f, g)` of self-mappings.
5. **Joint non-vacuity witness**: explicit 2D nonlinear contraction on `(ℝ × ℝ, nonnegQuadrant)`
   inhabiting all standing and local hypotheses of Theorem 2.1, Corollary 2.1, and Remark 2.3.

## Main declarations

- `Papers.arxiv_1111_3356.scalarizedComparison`,
  `Papers.arxiv_1111_3356.isBoydWongGauge_scalarizedComparison`,
  `Papers.arxiv_1111_3356.isComparisonFunction_scalarizedComparison`,
  `Papers.arxiv_1111_3356.scalarizedDist_le_scalarizedComparison`,
  `Papers.arxiv_1111_3356.theorem2_1`.
- `Papers.arxiv_1111_3356.corollary2_1`,
  `Papers.arxiv_1111_3356.corollary2_1_tendsto_iterate`.
- `Papers.arxiv_1111_3356.remark2_1_du_contraction`,
  `Papers.arxiv_1111_3356.remark2_1_du_fixedPoint`,
  `Papers.arxiv_1111_3356.remark2_2_huang_zhang`.
- `Papers.arxiv_1111_3356.ConditionC`, `Papers.arxiv_1111_3356.ConditionC1`,
  `Papers.arxiv_1111_3356.remark2_3`, `Papers.arxiv_1111_3356.remark2_3_exists`.
- `Papers.arxiv_1111_3356.quadrantConeMetric`,
  `Papers.arxiv_1111_3356.mainResults_nonvacuity_witness`.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1111_3356

/-! ### Scalarized Comparison Function and Theorem 2.1 -/

section ScalarizedComparisonDef

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The scalarized comparison function `ψ(t) = ξ_e(φ(M(t))) = ξ_e(φ(t • e))` constructed in the
proof of Theorem 2.1. -/
noncomputable def scalarizedComparison (K : ProperCone ℝ Y) (e : Y) (φ : Y → Y) (t : ℝ) : ℝ :=
  K.gerstewitz e (φ (rayMap e t))

/-- Definitional equality for `scalarizedComparison`. -/
lemma scalarizedComparison_def (K : ProperCone ℝ Y) (e : Y) (φ : Y → Y) :
    scalarizedComparison K e φ = fun t : ℝ ↦ K.gerstewitz e (φ (rayMap e t)) := by rfl

/-- Pointwise evaluation of `scalarizedComparison`. -/
@[simp]
lemma scalarizedComparison_apply (K : ProperCone ℝ Y) (e : Y) (φ : Y → Y) (t : ℝ) :
    scalarizedComparison K e φ t = K.gerstewitz e (φ (rayMap e t)) := by rfl

end ScalarizedComparisonDef

section Theorem21

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]

/-- Nonnegativity of `scalarizedComparison` on `[0, ∞)`. -/
theorem scalarizedComparison_nonneg {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ scalarizedComparison K e φ t := by
  rw [scalarizedComparison_apply]
  have hmem : φ (rayMap e t) ∈ K := hφ.mapsTo (rayMap_mem_of_nonneg (interior_subset he) ht)
  exact gerstewitz_nonneg_of_mem hK he hmem

/-- Upper bound `ψ(t) ≤ ξ_e(M(t)) ≤ t` on `[0, ∞)` from the proof of Theorem 2.1. -/
theorem scalarizedComparison_le_self {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {t : ℝ} (ht : 0 ≤ t) :
    scalarizedComparison K e φ t ≤ t := by
  rw [scalarizedComparison_apply]
  have hMt : rayMap e t ∈ (K : Set Y) := rayMap_mem_of_nonneg (interior_subset he) ht
  have hle : ConeMetric.coneLe (K : Set Y) (φ (rayMap e t)) (rayMap e t) :=
    hφ.coneLe_self K.zero_mem hMt
  exact (gerstewitz_mono_tvs hK he hle).trans (gerstewitz_rayMap_le hK he t)

/-- `scalarizedComparison K e φ` maps `[0, ∞)` into `[0, ∞)`. -/
theorem scalarizedComparison_mapsTo {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) :
    MapsTo (scalarizedComparison K e φ) (Ici 0) (Ici 0) :=
  fun _ ht ↦ scalarizedComparison_nonneg hK he hφ ht

/-- `scalarizedComparison K e φ` is monotone on `[0, ∞)`. -/
theorem scalarizedComparison_monoOn {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) :
    MonotoneOn (scalarizedComparison K e φ) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [scalarizedComparison_apply, scalarizedComparison_apply]
  have hM₁ : rayMap e t₁ ∈ (K : Set Y) := rayMap_mem_of_nonneg (interior_subset he) ht₁
  have hM₂ : rayMap e t₂ ∈ (K : Set Y) := rayMap_mem_of_nonneg (interior_subset he) ht₂
  have hMle : ConeMetric.coneLe (K : Set Y) (rayMap e t₁) (rayMap e t₂) :=
    rayMap_mono (interior_subset he) hle
  exact gerstewitz_mono_tvs hK he (hφ.mono hM₁ hM₂ hMle)

/-- Strict contraction on `(0, ∞)`: `ψ(t) < t` for all `t > 0`. -/
theorem scalarizedComparison_lt_self {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {t : ℝ} (ht : 0 < t) :
    scalarizedComparison K e φ t < t := by
  rw [scalarizedComparison_apply]
  have hint : rayMap e t ∈ interior (K : Set Y) := by
    rw [rayMap_apply]
    exact smul_mem_interior_of_pos he ht
  have hll : ConeMetric.coneLl (K : Set Y) (φ (rayMap e t)) (rayMap e t) :=
    hφ.coneLl_of_mem_interior hint
  exact (gerstewitz_strictMono_coneLl hK he hll).trans_le (gerstewitz_rayMap_le hK he t)

/-- Right continuity of `scalarizedComparison K e φ` at every `t₀ ≥ 0`. -/
theorem continuousWithinAt_scalarizedComparison_Ici {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousWithinAt (scalarizedComparison K e φ) (Ici t₀) t₀ := by
  have hcont : ContinuousAt (K.gerstewitz e) (φ (t₀ • e)) :=
    (continuous_gerstewitz_tvs hK he).continuousAt
  have hray : ContinuousWithinAt (fun t : ℝ ↦ φ (t • e)) (Ici t₀) t₀ :=
    hφ.continuousWithinAt_ray ht₀
  have hcomp : ContinuousWithinAt (fun t : ℝ ↦ K.gerstewitz e (φ (t • e))) (Ici t₀) t₀ :=
    hcont.tendsto.comp hray.tendsto
  simpa [scalarizedComparison_def, rayMap_def] using hcomp

/-- `scalarizedComparison K e φ` is a Boyd–Wong gauge (`Metric.IsBoydWongGauge`). -/
theorem isBoydWongGauge_scalarizedComparison {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) :
    Metric.IsBoydWongGauge (scalarizedComparison K e φ) :=
  Metric.isBoydWongGauge_iff.mpr fun _ ht ↦
    ⟨scalarizedComparison_lt_self hK he hφ ht,
      (continuousWithinAt_scalarizedComparison_Ici hK he hφ ht.le).upperSemicontinuousWithinAt⟩

/-- `scalarizedComparison K e φ` is a canonical scalar comparison function (`IsComparisonFunction`),
proved via Rus's Lemma 2.1 (`lemma2_1`) as in the paper. -/
theorem isComparisonFunction_scalarizedComparison {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) :
    IsComparisonFunction (scalarizedComparison K e φ) :=
  isComparisonFunction_of_rightUSC_lt
    (scalarizedComparison_mapsTo hK he hφ)
    (scalarizedComparison_monoOn hK he hφ)
    (fun _ ht ↦
      (continuousWithinAt_scalarizedComparison_Ici hK he hφ ht).upperSemicontinuousWithinAt)
    (fun _ ht ↦ scalarizedComparison_lt_self hK he hφ ht)

/-- Pointwise scalarization bound: any `φ`-contraction `p (f x) (f y) ≤_K φ (p x y)` satisfies
`d_p(f x, f y) ≤ ψ (d_p x y)` for `ψ = scalarizedComparison K e φ`. -/
theorem scalarizedDist_le_scalarizedComparison {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (φ (p x y)))
    (x y : X) :
    scalarizedDist K e p (f x) (f y) ≤ scalarizedComparison K e φ (scalarizedDist K e p x y) := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  rw [scalarizedDist_apply, scalarizedComparison_apply, scalarizedDist_apply]
  have h1 : K.gerstewitz e (p (f x) (f y)) ≤ K.gerstewitz e (φ (p x y)) :=
    gerstewitz_mono_tvs hK he (hf x y)
  have hpxy_mem : p x y ∈ (K : Set Y) := hp.mem_cone x y
  have hray_mem : rayMap e (K.gerstewitz e (p x y)) ∈ (K : Set Y) :=
    rayMap_mem_of_nonneg (interior_subset he) (gerstewitz_nonneg_of_mem hK he hpxy_mem)
  have h2 : K.gerstewitz e (φ (p x y)) ≤ K.gerstewitz e (φ (rayMap e (K.gerstewitz e (p x y)))) :=
    gerstewitz_mono_tvs hK he
      (hφ.mono hpxy_mem hray_mem (coneLe_rayMap_gerstewitz hK he (p x y)))
  exact h1.trans h2

/-- Theorem 2.1: if `(X, p)` is a TVS-cone metric space, `φ : K → K` is a vectorial
comparison function, and `p(f x, f y) ≤_K φ(p(x, y))` for all `x, y ∈ X`, then there exists a
scalar comparison function `ψ : [0, ∞) → [0, ∞)` such that `d_p(f x, f y) ≤ ψ(d_p(x, y))` for
all `x, y ∈ X`. -/
theorem theorem2_1 {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (φ (p x y))) :
    ∃ ψ : ℝ → ℝ, IsComparisonFunction ψ ∧
      ∀ x y : X, scalarizedDist K e p (f x) (f y) ≤ ψ (scalarizedDist K e p x y) :=
  ⟨scalarizedComparison K e φ,
    isComparisonFunction_scalarizedComparison (properCone_ne_top_of_salient_ne_zero hK_ne hK_sal)
      he hφ,
    scalarizedDist_le_scalarizedComparison hK_ne hK_sal he hp hφ hf⟩

/-! ### Corollary 2.1: Fixed Point Existence, Uniqueness, and Picard Convergence -/

/-- Corollary 2.1: every `φ`-contraction on a nonempty complete TVS-cone metric
space has a unique fixed point, obtained via Theorem 2.1 and the Boyd–Wong fixed point theorem. -/
theorem corollary2_1 {X : Type*} [Nonempty X] {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) (hcomp : ConeMetric.IsComplete (K : Set Y) p)
    {φ : Y → Y} (hφ : IsVectorialComparison (K : Set Y) e φ) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (φ (p x y))) :
    ∃! x₀ : X, Function.IsFixedPt f x₀ := by
  let _ : MetricSpace X := scalarizedMetric hK_ne hK_sal he hp
  have : CompleteSpace X :=
    (isComplete_iff_completeSpace_scalarizedMetric hK_ne hK_sal he hp).mp hcomp
  have hgauge : Metric.IsBoydWongGauge (scalarizedComparison K e φ) :=
    isBoydWongGauge_scalarizedComparison (properCone_ne_top_of_salient_ne_zero hK_ne hK_sal) he hφ
  exact hgauge.existsUnique_fixedPoint fun x y ↦ by
    simpa [scalarizedMetric_dist] using
      scalarizedDist_le_scalarizedComparison hK_ne hK_sal he hp hφ hf x y

/-- Strengthened Corollary 2.1: the unique fixed point `x₀` is also the TVS-cone limit of every
Picard iteration sequence `n ↦ f^[n] x`. -/
theorem corollary2_1_tendsto_iterate {X : Type*} [Nonempty X] {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) (hcomp : ConeMetric.IsComplete (K : Set Y) p)
    {φ : Y → Y} (hφ : IsVectorialComparison (K : Set Y) e φ) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (φ (p x y))) :
    ∃ x₀ : X, Function.IsFixedPt f x₀ ∧ (∀ y : X, Function.IsFixedPt f y → y = x₀) ∧
      ∀ x : X, ConeMetric.ConvergesTo (K : Set Y) p (fun n : ℕ ↦ (f^[n]) x) x₀ := by
  let _ : MetricSpace X := scalarizedMetric hK_ne hK_sal he hp
  have : CompleteSpace X :=
    (isComplete_iff_completeSpace_scalarizedMetric hK_ne hK_sal he hp).mp hcomp
  have hgauge : Metric.IsBoydWongGauge (scalarizedComparison K e φ) :=
    isBoydWongGauge_scalarizedComparison (properCone_ne_top_of_salient_ne_zero hK_ne hK_sal) he hφ
  obtain ⟨x₀, hfix, huniq, hconv⟩ := hgauge.tendsto_iterate_fixedPoint (T := f) fun x y ↦ by
    simpa [scalarizedMetric_dist] using
      scalarizedDist_le_scalarizedComparison hK_ne hK_sal he hp hφ hf x y
  exact ⟨x₀, hfix, huniq, fun x ↦
    (convergesTo_iff_tendsto_scalarizedMetric hK_ne hK_sal he hp).mpr (hconv x)⟩

/-! ### Remarks 2.1 and 2.2: Linear Contractions (Du, 2010; Huang–Zhang, 2007) -/

/-- Exact evaluation of `scalarizedComparison` for linear scaling `k ↦ λ • k` with `0 ≤ λ`:
`ψ(t) = λ * t` for all `t ∈ ℝ`. -/
theorem scalarizedComparison_smul {K : ProperCone ℝ Y} {e : Y}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set Y)) {lam : ℝ} (hlam0 : 0 ≤ lam) (t : ℝ) :
    scalarizedComparison K e (fun k ↦ lam • k) t = lam * t := by
  rw [scalarizedComparison_apply, gerstewitz_smul_of_nonneg_tvs hK he hlam0,
    gerstewitz_rayMap_eq hK he]

/-- Remark 2.1, scalarization part (W.-S. Du, 2010): for any `λ ≥ 0` and any
linear TVS-cone contraction `p(f x, f y) ≤_K λ • p(x, y)`, the scalarized distance satisfies
`d_p(f x, f y) ≤ λ * d_p(x, y)`. -/
theorem remark2_1_du_contraction {X : Type*} {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    {lam : ℝ} (hlam0 : 0 ≤ lam) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (lam • p x y))
    (x y : X) :
    scalarizedDist K e p (f x) (f y) ≤ lam * scalarizedDist K e p x y := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  rw [scalarizedDist_apply, scalarizedDist_apply]
  calc
    K.gerstewitz e (p (f x) (f y)) ≤ K.gerstewitz e (lam • p x y) :=
      gerstewitz_mono_tvs hK he (hf x y)
    _ = lam * K.gerstewitz e (p x y) :=
      gerstewitz_smul_of_nonneg_tvs hK he hlam0 (p x y)

/-- Remark 2.1, fixed point part (W.-S. Du, 2010): every linear TVS-cone
contraction with constant `λ ∈ [0, 1)` on a nonempty complete TVS-cone metric space has a unique
fixed point. For `λ ∈ (0, 1)` this applies Corollary 2.1 directly to `k ↦ λ • k`; for `λ = 0`
it majorizes `0 ≤_K (1 / 2) • p(x, y)` and applies Corollary 2.1. -/
theorem remark2_1_du_fixedPoint {X : Type*} [Nonempty X] {K : ProperCone ℝ Y}
    (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) (hcomp : ConeMetric.IsComplete (K : Set Y) p)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe (K : Set Y) (p (f x) (f y)) (lam • p x y)) :
    ∃! x₀ : X, Function.IsFixedPt f x₀ := by
  have htvs : IsTVSCone (K : Set Y) :=
    isTVSCone_iff_exists_properCone.mpr ⟨K, rfl, hK_ne, hK_sal⟩
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · have hφ : IsVectorialComparison (K : Set Y) e (fun k ↦ (1 / 2 : ℝ) • k) :=
      example1_i htvs e (by norm_num) (by norm_num)
    refine corollary2_1 hK_ne hK_sal he hp hcomp hφ fun x y ↦ ?_
    have h0 := hf x y
    rw [ConeMetric.coneLe_iff, zero_smul] at h0
    rw [ConeMetric.coneLe_iff]
    have hsum := K.add_mem h0 (K.smul_mem (hp.mem_cone x y) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rwa [show (0 - p (f x) (f y)) + (1 / 2 : ℝ) • p x y = (1 / 2 : ℝ) • p x y - p (f x) (f y)
      by abel] at hsum
  · exact corollary2_1 hK_ne hK_sal he hp hcomp (example1_i htvs e hlam_pos hlam1) hf

end Theorem21

/-- Remark 2.2 (`\label{r2}`, L.-G. Huang and X. Zhang, 2007): every linear contraction with
constant `λ ∈ [0, 1)` on a nonempty complete cone metric space over a solid cone `P` in a real
normed (in particular Banach) space has a unique fixed point. -/
theorem remark2_2_huang_zhang {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [Nonempty X] {P : Set E} (hP : ConeMetric.IsCone P)
    {e : E} (he : e ∈ interior P) {p : X → X → E}
    (hp : ConeMetric.IsConeMetric P p) (hcomp : ConeMetric.IsComplete P p)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {f : X → X}
    (hf : ∀ x y : X, ConeMetric.coneLe P (p (f x) (f y)) (lam • p x y)) :
    ∃! x₀ : X, Function.IsFixedPt f x₀ := by
  have htvs : IsTVSCone P := isTVSCone_iff_isCone.mpr hP
  have hne : (htvs.toProperCone : Set E) ≠ {(0 : E)} := by
    rw [htvs.coe_toProperCone]
    exact htvs.ne_singleton_zero
  have he' : e ∈ interior (htvs.toProperCone : Set E) := by rwa [htvs.coe_toProperCone]
  have hp' : ConeMetric.IsConeMetric (htvs.toProperCone : Set E) p := by
    rwa [htvs.coe_toProperCone]
  have hcomp' : ConeMetric.IsComplete (htvs.toProperCone : Set E) p := by
    rwa [htvs.coe_toProperCone]
  have hf' : ∀ x y : X,
      ConeMetric.coneLe (htvs.toProperCone : Set E) (p (f x) (f y)) (lam • p x y) := by
    simpa [htvs.coe_toProperCone] using hf
  exact remark2_1_du_fixedPoint hne htvs.isSalient_toProperCone he' hp' hcomp' hlam0 hlam1 hf'

/-! ### Remark 2.3: Conditions `(C)` and `(C₁)` for Pairs of Self-Mappings -/

section ConditionCDef

variable {Y : Type*} [AddCommGroup Y]

/-- Condition `(C)` (`main.tex:311-313`) for a pair `(f, g)` of self-mappings on `(X, p)`:
for all `x, y ∈ X`, there exists `u ∈ {p(g x, g y), p(g x, f x), p(g y, f y)}` such that
`p(f x, f y) ≤_K φ(u)`. -/
def ConditionC {X : Type*} (K : Set Y) (p : X → X → Y) (φ : Y → Y) (f g : X → X) : Prop :=
  ∀ x y : X, ∃ u ∈ ({p (g x) (g y), p (g x) (f x), p (g y) (f y)} : Set Y),
    ConeMetric.coneLe K (p (f x) (f y)) (φ u)

/-- Definitional equality for `ConditionC`. -/
lemma conditionC_def {X : Type*} (K : Set Y) (p : X → X → Y) (φ : Y → Y) (f g : X → X) :
    ConditionC K p φ f g =
      (∀ x y : X, ∃ u ∈ ({p (g x) (g y), p (g x) (f x), p (g y) (f y)} : Set Y),
        ConeMetric.coneLe K (p (f x) (f y)) (φ u)) := by rfl

/-- Characterization of `ConditionC`. -/
@[grind =]
lemma conditionC_iff {X : Type*} {K : Set Y} {p : X → X → Y} {φ : Y → Y} {f g : X → X} :
    ConditionC K p φ f g ↔
      ∀ x y : X, ∃ u ∈ ({p (g x) (g y), p (g x) (f x), p (g y) (f y)} : Set Y),
        ConeMetric.coneLe K (p (f x) (f y)) (φ u) := by exact Iff.rfl

end ConditionCDef

section Remark23

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Condition `(C₁)` (`main.tex:315-317`) for a pair `(f, g)` of self-mappings on `(X, d_p)`:
for all `x, y ∈ X`, there exists `w ∈ {d_p(g x, g y), d_p(g x, f x), d_p(g y, f y)}` such that
`d_p(f x, f y) ≤ ψ(w)`. -/
def ConditionC1 {X : Type*} (K : ProperCone ℝ Y) (e : Y) (p : X → X → Y) (ψ : ℝ → ℝ)
    (f g : X → X) : Prop :=
  ∀ x y : X, ∃ w ∈ ({scalarizedDist K e p (g x) (g y), scalarizedDist K e p (g x) (f x),
    scalarizedDist K e p (g y) (f y)} : Set ℝ),
    scalarizedDist K e p (f x) (f y) ≤ ψ w

/-- Definitional equality for `ConditionC1`. -/
lemma conditionC1_def {X : Type*} (K : ProperCone ℝ Y) (e : Y) (p : X → X → Y) (ψ : ℝ → ℝ)
    (f g : X → X) :
    ConditionC1 K e p ψ f g =
      (∀ x y : X, ∃ w ∈ ({scalarizedDist K e p (g x) (g y), scalarizedDist K e p (g x) (f x),
        scalarizedDist K e p (g y) (f y)} : Set ℝ),
        scalarizedDist K e p (f x) (f y) ≤ ψ w) := by rfl

/-- Characterization of `ConditionC1`. -/
@[grind =]
lemma conditionC1_iff {X : Type*} {K : ProperCone ℝ Y} {e : Y} {p : X → X → Y} {ψ : ℝ → ℝ}
    {f g : X → X} :
    ConditionC1 K e p ψ f g ↔
      ∀ x y : X, ∃ w ∈ ({scalarizedDist K e p (g x) (g y), scalarizedDist K e p (g x) (f x),
        scalarizedDist K e p (g y) (f y)} : Set ℝ),
        scalarizedDist K e p (f x) (f y) ≤ ψ w := by exact Iff.rfl

/-- Remark 2.3: Condition `(C)` implies Condition `(C₁)` with
`ψ = scalarizedComparison K e φ`. -/
theorem remark2_3 [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {X : Type*}
    {K : ProperCone ℝ Y} (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {f g : X → X}
    (hC : ConditionC (K : Set Y) p φ f g) :
    ConditionC1 K e p (scalarizedComparison K e φ) f g := by
  have hK : K ≠ ⊤ := properCone_ne_top_of_salient_ne_zero hK_ne hK_sal
  intro x y
  obtain ⟨u, hu_mem, hle⟩ := hC x y
  have hu_cone : u ∈ (K : Set Y) := by
    rcases hu_mem with rfl | rfl | rfl
    · exact hp.mem_cone (g x) (g y)
    · exact hp.mem_cone (g x) (f x)
    · exact hp.mem_cone (g y) (f y)
  have hstep : scalarizedDist K e p (f x) (f y) ≤
      scalarizedComparison K e φ (K.gerstewitz e u) := by
    rw [scalarizedDist_apply, scalarizedComparison_apply]
    have h1 : K.gerstewitz e (p (f x) (f y)) ≤ K.gerstewitz e (φ u) :=
      gerstewitz_mono_tvs hK he hle
    have hray : rayMap e (K.gerstewitz e u) ∈ (K : Set Y) :=
      rayMap_mem_of_nonneg (interior_subset he) (gerstewitz_nonneg_of_mem hK he hu_cone)
    have h2 : K.gerstewitz e (φ u) ≤ K.gerstewitz e (φ (rayMap e (K.gerstewitz e u))) :=
      gerstewitz_mono_tvs hK he (hφ.mono hu_cone hray (coneLe_rayMap_gerstewitz hK he u))
    exact h1.trans h2
  rcases hu_mem with rfl | rfl | rfl
  · exact ⟨scalarizedDist K e p (g x) (g y), by simp,
      by simpa only [scalarizedDist_apply] using hstep⟩
  · exact ⟨scalarizedDist K e p (g x) (f x), by simp,
      by simpa only [scalarizedDist_apply] using hstep⟩
  · exact ⟨scalarizedDist K e p (g y) (f y), by simp,
      by simpa only [scalarizedDist_apply] using hstep⟩

/-- Existential form of Remark 2.3: Condition `(C)` implies there exists a scalar comparison
function `ψ` satisfying Condition `(C₁)`. -/
theorem remark2_3_exists [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {X : Type*}
    {K : ProperCone ℝ Y} (hK_ne : (K : Set Y) ≠ {(0 : Y)}) (hK_sal : K.IsSalient)
    {e : Y} (he : e ∈ interior (K : Set Y)) {p : X → X → Y}
    (hp : ConeMetric.IsConeMetric (K : Set Y) p) {φ : Y → Y}
    (hφ : IsVectorialComparison (K : Set Y) e φ) {f g : X → X}
    (hC : ConditionC (K : Set Y) p φ f g) :
    ∃ ψ : ℝ → ℝ, IsComparisonFunction ψ ∧ ConditionC1 K e p ψ f g :=
  ⟨scalarizedComparison K e φ,
    isComparisonFunction_scalarizedComparison (properCone_ne_top_of_salient_ne_zero hK_ne hK_sal)
      he hφ,
    remark2_3 hK_ne hK_sal he hp hφ hC⟩

end Remark23

/-! ### Joint Non-Vacuity Witness on `(ℝ × ℝ, nonnegQuadrant)` -/

section NonVacuityWitness

/-- Coordinatewise `ℝ × ℝ`-valued cone metric on `ℝ × ℝ`. -/
def quadrantConeMetric (x y : ℝ × ℝ) : ℝ × ℝ := (|x.1 - y.1|, |x.2 - y.2|)

/-- Definitional equality for `quadrantConeMetric`. -/
lemma quadrantConeMetric_def :
    quadrantConeMetric = fun x y : ℝ × ℝ ↦ (|x.1 - y.1|, |x.2 - y.2|) := by rfl

/-- Pointwise evaluation of `quadrantConeMetric`. -/
@[simp]
lemma quadrantConeMetric_apply (x y : ℝ × ℝ) :
    quadrantConeMetric x y = (|x.1 - y.1|, |x.2 - y.2|) := by rfl

/-- `quadrantConeMetric` is a TVS-cone metric with respect to `nonnegQuadrant`. -/
theorem isConeMetric_quadrantConeMetric :
    ConeMetric.IsConeMetric nonnegQuadrant quadrantConeMetric := by
  rw [ConeMetric.isConeMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ConeMetric.coneLe_iff, sub_zero, quadrantConeMetric_apply, mem_nonnegQuadrant_iff]
    exact ⟨abs_nonneg _, abs_nonneg _⟩
  · rw [quadrantConeMetric_apply, Prod.mk_eq_zero, abs_eq_zero, abs_eq_zero, sub_eq_zero,
      sub_eq_zero, Prod.ext_iff]
  · rw [quadrantConeMetric_apply, quadrantConeMetric_apply, abs_sub_comm x.1 y.1,
      abs_sub_comm x.2 y.2]
  · rw [ConeMetric.coneLe_iff, mem_nonnegQuadrant_iff, quadrantConeMetric_apply,
      quadrantConeMetric_apply, quadrantConeMetric_apply]
    exact ⟨sub_nonneg.mpr (abs_sub_le x.1 z.1 y.1), sub_nonneg.mpr (abs_sub_le x.2 z.2 y.2)⟩

private lemma gerstewitz_nonnegQuadrantCone_one_one (z : ℝ × ℝ) :
    nonnegQuadrantCone.gerstewitz (1, 1) z = max z.1 z.2 := by
  have hK : nonnegQuadrantCone ≠ ⊤ :=
    properCone_ne_top_of_salient_ne_zero nonnegQuadrantCone_ne_singleton_zero
      isSalient_nonnegQuadrantCone
  have he : ((1 : ℝ), (1 : ℝ)) ∈ interior (nonnegQuadrantCone : Set (ℝ × ℝ)) := by
    rw [coe_nonnegQuadrantCone]
    exact one_one_mem_interior_nonnegQuadrant
  refine le_antisymm ?_ ?_
  · rw [gerstewitz_le_iff_tvs hK he, ← SetLike.mem_coe, coe_nonnegQuadrantCone,
      mem_nonnegQuadrant_iff]
    simp
  · have hmem := (gerstewitz_le_iff_tvs hK he).mp
      (le_rfl : nonnegQuadrantCone.gerstewitz (1, 1) z ≤ nonnegQuadrantCone.gerstewitz (1, 1) z)
    rw [← SetLike.mem_coe, coe_nonnegQuadrantCone, mem_nonnegQuadrant_iff] at hmem
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, Prod.fst_sub, Prod.snd_sub,
      sub_nonneg] at hmem
    exact max_le hmem.1 hmem.2

/-- The scalarized distance of `quadrantConeMetric` along `e = (1, 1)` equals the standard
product metric `dist` on `ℝ × ℝ`. -/
theorem scalarizedDist_quadrantConeMetric (x y : ℝ × ℝ) :
    scalarizedDist nonnegQuadrantCone (1, 1) quadrantConeMetric x y = dist x y := by
  rw [scalarizedDist_apply, quadrantConeMetric_apply, gerstewitz_nonnegQuadrantCone_one_one,
    Prod.dist_eq, Real.dist_eq, Real.dist_eq]

/-- `(ℝ × ℝ, quadrantConeMetric)` is a complete TVS-cone metric space over `nonnegQuadrant`. -/
theorem isComplete_quadrantConeMetric :
    ConeMetric.IsComplete nonnegQuadrant quadrantConeMetric := by
  have he : ((1 : ℝ), (1 : ℝ)) ∈ interior (nonnegQuadrantCone : Set (ℝ × ℝ)) := by
    rw [coe_nonnegQuadrantCone]
    exact one_one_mem_interior_nonnegQuadrant
  have hp : ConeMetric.IsConeMetric (nonnegQuadrantCone : Set (ℝ × ℝ)) quadrantConeMetric := by
    rw [coe_nonnegQuadrantCone]
    exact isConeMetric_quadrantConeMetric
  rw [← coe_nonnegQuadrantCone]
  rw [isComplete_iff_completeSpace_scalarizedMetric nonnegQuadrantCone_ne_singleton_zero
    isSalient_nonnegQuadrantCone he hp]
  let m : MetricSpace (ℝ × ℝ) :=
    scalarizedMetric nonnegQuadrantCone_ne_singleton_zero isSalient_nonnegQuadrantCone he hp
  refine @Metric.complete_of_cauchySeq_tendsto (ℝ × ℝ) m.toPseudoMetricSpace fun u hu ↦ ?_
  have hu_std : CauchySeq u := by
    rw [@Metric.cauchySeq_iff (ℝ × ℝ) ℕ m.toPseudoMetricSpace _] at hu
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
    have hlt := hN m₁ hm₁ n₁ hn₁
    rw [scalarizedMetric_dist, scalarizedDist_quadrantConeMetric] at hlt
    exact hlt
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hu_std
  refine ⟨a, ?_⟩
  rw [@Metric.tendsto_atTop (ℝ × ℝ) ℕ m.toPseudoMetricSpace]
  rw [Metric.tendsto_atTop] at ha
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [scalarizedMetric_dist, scalarizedDist_quadrantConeMetric]
  exact hN n hn

/-- Joint non-vacuity witness for Theorem 2.1, Corollary 2.1, and Remark 2.3 on the genuine
2-dimensional nonlinear cone metric space `(ℝ × ℝ, nonnegQuadrant, quadrantConeMetric)` with
nonlinear vectorial comparison function `(u, v) ↦ (u / (u + 1), v / (v + 1))` and nonlinear
contraction `(x, y) ↦ (|x| / (|x| + 1), |y| / (|y| + 1))`. -/
theorem mainResults_nonvacuity_witness :
    let K := nonnegQuadrantCone
    let e : ℝ × ℝ := (1, 1)
    let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (ratComparison p.1, ratComparison p.2)
    let f : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (absDivMap p.1, absDivMap p.2)
    (K : Set (ℝ × ℝ)) ≠ {(0 : ℝ × ℝ)} ∧
      K.IsSalient ∧
      e ∈ interior (K : Set (ℝ × ℝ)) ∧
      ConeMetric.IsConeMetric (K : Set (ℝ × ℝ)) quadrantConeMetric ∧
      ConeMetric.IsComplete (K : Set (ℝ × ℝ)) quadrantConeMetric ∧
      IsVectorialComparison (K : Set (ℝ × ℝ)) e φ ∧
      (∀ x y : ℝ × ℝ,
        ConeMetric.coneLe (K : Set (ℝ × ℝ)) (quadrantConeMetric (f x) (f y))
          (φ (quadrantConeMetric x y))) ∧
      ConditionC (K : Set (ℝ × ℝ)) quadrantConeMetric φ f id := by
  have hmaps : MapsTo ratComparison (Ici 0) (Ici 0) := isComparisonFunction_ratComparison.mapsTo
  have hmono : MonotoneOn ratComparison (Ici 0) := isComparisonFunction_ratComparison.monotoneOn
  have hpos : ∀ t : ℝ, 0 < t → 0 < ratComparison t := fun t ht ↦ by
    rw [ratComparison_apply]
    exact div_pos ht (by linarith)
  have hlt : ∀ t : ℝ, 0 < t → ratComparison t < t := fun t ht ↦
    isComparisonFunction_ratComparison.apply_lt_self ht
  have hrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt ratComparison (Ici t) t := fun t ht ↦ by
    have hcont : ContinuousAt (fun s : ℝ ↦ s / (s + 1)) t :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)
    simpa [ratComparison_def] using hcont.continuousWithinAt
  have hφ : IsVectorialComparison nonnegQuadrant (1, 1)
      (fun p : ℝ × ℝ ↦ (ratComparison p.1, ratComparison p.2)) :=
    example1_ii_repaired one_one_mem_interior_nonnegQuadrant hmaps hmaps hmono hmono
      hpos hpos hlt hlt hrc hrc
  have hf : ∀ x y : ℝ × ℝ,
      ConeMetric.coneLe nonnegQuadrant
        (quadrantConeMetric (absDivMap x.1, absDivMap x.2) (absDivMap y.1, absDivMap y.2))
        (ratComparison (quadrantConeMetric x y).1, ratComparison (quadrantConeMetric x y).2) := by
    intro x y
    rw [ConeMetric.coneLe_iff, mem_nonnegQuadrant_iff, quadrantConeMetric_apply,
      quadrantConeMetric_apply, ratComparison_apply, ratComparison_apply]
    have h1 := dist_absDivMap_le x.1 y.1
    have h2 := dist_absDivMap_le x.2 y.2
    rw [Real.dist_eq, Real.dist_eq] at h1 h2
    exact ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2⟩
  refine ⟨nonnegQuadrantCone_ne_singleton_zero, isSalient_nonnegQuadrantCone, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [coe_nonnegQuadrantCone]; exact one_one_mem_interior_nonnegQuadrant
  · rw [coe_nonnegQuadrantCone]; exact isConeMetric_quadrantConeMetric
  · rw [coe_nonnegQuadrantCone]; exact isComplete_quadrantConeMetric
  · rw [coe_nonnegQuadrantCone]; exact hφ
  · rw [coe_nonnegQuadrantCone]; exact hf
  · rw [coe_nonnegQuadrantCone]; exact fun x y ↦ ⟨quadrantConeMetric x y, by simp, hf x y⟩

end NonVacuityWitness

end Papers.arxiv_1111_3356
