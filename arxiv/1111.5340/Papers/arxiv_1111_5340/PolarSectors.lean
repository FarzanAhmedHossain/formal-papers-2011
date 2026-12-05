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

public import Papers.arxiv_1111_5340.Efron

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Tail Bounds and Planar Annular Sectors

Shared analytic inequalities (exponential, geometric, and harmonic sum bounds), monotonicity of
expected convex-hull area, and planar annular-sector geometry (exact Lebesgue area via polar
coordinates, polar representation, and adjacent-sector triangle containment).

## Main results

* `one_sub_le_exp_neg`, `one_sub_pow_le_exp_neg`, `sum_exp_neg_mul_le`, `sum_exp_neg_succ_le`,
  `sum_inv_le_log_add_one`.
* `expectedConvexHullArea_mono`: monotonicity of `expectedConvexHullArea` in sample size.
* `annularSector`, `openAnnularSector`, `volume_annularSector`, `volume_openAnnularSector`.
* `mem_annularSector_zero_polar`, `mem_convexHull_sector_triangle`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Elementary exponential, geometric, and harmonic sum bounds -/

/-- Standard inequality `1 - x ≤ exp (-x)` for all real `x`. -/
theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Exponential tail bound `(1 - x) ^ n ≤ exp (-(n : ℝ) * x)` for `x ≤ 1`. -/
theorem one_sub_pow_le_exp_neg {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
    pow_le_pow_left₀ h1 (one_sub_le_exp_neg x) n
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_neg, neg_mul] using h2

/-- Finite geometric sum bound `∑_{k < N} exp (-k * r) ≤ 1 + 1 / r` for `r > 0`. -/
theorem sum_exp_neg_mul_le {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(k : ℝ) * r) ≤ 1 + 1 / r := by
  let q : ℝ := Real.exp (-r)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have h1q : 0 < 1 - q := by linarith
  have hgeom : ∑ k ∈ Finset.range N, Real.exp (-(k : ℝ) * r) =
      ∑ k ∈ Finset.range N, q ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [q]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hgeom, geom_sum_eq hq1.ne]
  have hnum : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hnum]
  have hstep1 : (1 - q ^ N) / (1 - q) ≤ 1 / (1 - q) := by
    refine div_le_div_of_nonneg_right ?_ h1q.le
    linarith [pow_nonneg hq0 N]
  have hstep2 : 1 / (1 - q) ≤ 1 + 1 / r := by
    rw [div_le_iff₀ h1q]
    have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hmul : q * Real.exp r = 1 := by
      dsimp only [q]; rw [← Real.exp_add]; simp
    have hqle : q * (1 + r) ≤ 1 := by
      calc q * (1 + r) ≤ q * Real.exp r := mul_le_mul_of_nonneg_left hexp hq0
        _ = 1 := hmul
    have hrne : r ≠ 0 := hr.ne'
    have hkey : (1 + 1 / r) * (1 - q) - 1 = (1 - q * (1 + r)) / r := by
      field_simp [hrne]; ring
    have hnonneg : 0 ≤ (1 - q * (1 + r)) / r := div_nonneg (by linarith) hr.le
    linarith
  exact hstep1.trans hstep2

/-- Tail sum bound `∑_{k < N} exp (-(k + 1)) ≤ 1`. -/
theorem sum_exp_neg_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-((k + 1 : ℕ) : ℝ)) ≤ 1 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by positivity)).mpr (by linarith)
  have hgeom : ∑ k ∈ Finset.range N, Real.exp (-((k + 1 : ℕ) : ℝ)) =
      Real.exp (-1) * ∑ k ∈ Finset.range N, (Real.exp (-1)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hgeom, geom_sum_eq (by linarith)]
  have hpos : 0 < 1 - Real.exp (-1) := by linarith
  have hnum : (Real.exp (-1) ^ N - 1) / (Real.exp (-1) - 1) =
      (1 - Real.exp (-1) ^ N) / (1 - Real.exp (-1)) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hnum]
  have hle1 : (1 - Real.exp (-1) ^ N) / (1 - Real.exp (-1)) ≤ 1 / (1 - Real.exp (-1)) := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    linarith [pow_nonneg (Real.exp_nonneg (-1)) N]
  have hle2 : Real.exp (-1) * (1 / (1 - Real.exp (-1))) ≤ 1 := by
    rw [mul_one_div, div_le_one hpos]; linarith
  exact (mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)).trans hle2

/-- Elementary harmonic sum bound `∑_{k < N} 1 / (k + 1) ≤ Real.log N + 1` for all `N : ℕ`. -/
theorem sum_inv_le_log_add_one (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
        have h1 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
            1 - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          field_simp [hpos2.ne']; push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
            Real.exp (-((1 : ℝ) / ((k + 2 : ℕ) : ℝ))) := by
          rw [h1]; exact one_sub_le_exp_neg _
        have hlog := Real.log_le_log (div_pos hpos1 hpos2) h2
        rw [Real.log_div hpos1.ne' hpos2.ne', Real.log_exp] at hlog
        linarith
      linarith

/-- Monotonicity of `expectedConvexHullArea` in sample size `k ≤ n`. -/
theorem expectedConvexHullArea_mono {C : Set Plane}
    (hC : MeasurableSet C) (hconv : Convex ℝ C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞)
    {k n : ℕ} (hkn : k ≤ n) :
    expectedConvexHullArea C k ≤ expectedConvexHullArea C n := by
  rw [expectedConvexHullArea_eq, expectedConvexHullArea_eq]
  have hmp := measurePreserving_prefixSample (d := 2) h0 htop hkn
  have hcomp : ∫ ω, volume.real (convexHull ℝ (Set.range (prefixSample hkn ω)))
      ∂(iidUniformMeasure C n) =
      ∫ η, volume.real (convexHull ℝ (Set.range η)) ∂(iidUniformMeasure C k) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_volume_real_convexHull 2 k).aestronglyMeasurable]
  rw [← hcomp]
  have hint_n := integrable_volume_real_convexHull hC hconv h0 htop n
  have hint_k : Integrable (fun ω ↦ volume.real (convexHull ℝ (Set.range (prefixSample hkn ω))))
      (iidUniformMeasure C n) := by
    have : IsProbabilityMeasure (iidUniformMeasure C n) :=
      isProbabilityMeasure_iidUniformMeasure h0 htop n
    refine Integrable.of_bound
      ((measurable_volume_real_convexHull 2 k).comp hmp.measurable).aestronglyMeasurable
      (volume.real C) ?_
    filter_upwards [ae_range_subset_iidUniformMeasure hC h0 htop n] with ω hω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono
      (convexHull_min ((range_prefixSample_subset hkn ω).trans hω) hconv) htop
  refine integral_mono_ae hint_k hint_n ?_
  filter_upwards [ae_range_subset_iidUniformMeasure hC h0 htop n] with ω hω
  exact measureReal_mono (convexHull_mono (range_prefixSample_subset hkn ω))
    (ne_top_of_le_ne_top htop (measure_mono (convexHull_min hω hconv)))

/-! ### Planar annular sectors and exact polar Lebesgue area -/

/-- Closed annular sector centered at `s` with radial bounds `[r, R]`, central angle `o`, and
angular width `θ`. -/
noncomputable def annularSector (s : Plane) (r R o θ : ℝ) : Set Plane :=
  {p | r ≤ dist p s ∧ dist p s ≤ R ∧
    ‖p - s‖ * Real.cos (θ / 2) ≤ inner ℝ (unitDir o) (p - s)}

/-- Open annular sector centered at `s` with radial bounds `(r, R)`, central angle `o`, and
angular width `θ`. -/
noncomputable def openAnnularSector (s : Plane) (r R o θ : ℝ) : Set Plane :=
  {p | r < dist p s ∧ dist p s < R ∧
    ‖p - s‖ * Real.cos (θ / 2) < inner ℝ (unitDir o) (p - s)}

/-- Membership in `annularSector`. -/
theorem mem_annularSector_iff {s p : Plane} {r R o θ : ℝ} :
    p ∈ annularSector s r R o θ ↔
      r ≤ dist p s ∧ dist p s ≤ R ∧
        ‖p - s‖ * Real.cos (θ / 2) ≤ inner ℝ (unitDir o) (p - s) := by rfl

/-- Membership in `openAnnularSector`. -/
theorem mem_openAnnularSector_iff {s p : Plane} {r R o θ : ℝ} :
    p ∈ openAnnularSector s r R o θ ↔
      r < dist p s ∧ dist p s < R ∧
        ‖p - s‖ * Real.cos (θ / 2) < inner ℝ (unitDir o) (p - s) := by rfl

/-- `annularSector` is closed. -/
theorem isClosed_annularSector (s : Plane) (r R o θ : ℝ) :
    IsClosed (annularSector s r R o θ) := by
  have h1 : IsClosed {p : Plane | r ≤ dist p s} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have h2 : IsClosed {p : Plane | dist p s ≤ R} :=
    isClosed_le (continuous_id.dist continuous_const) continuous_const
  have h3 : IsClosed {p : Plane | ‖p - s‖ * Real.cos (θ / 2) ≤ inner ℝ (unitDir o) (p - s)} :=
    isClosed_le ((continuous_id.sub continuous_const).norm.mul continuous_const)
      (continuous_const.inner (continuous_id.sub continuous_const))
  exact h1.inter (h2.inter h3)

/-- `annularSector` is measurable. -/
theorem measurableSet_annularSector (s : Plane) (r R o θ : ℝ) :
    MeasurableSet (annularSector s r R o θ) :=
  (isClosed_annularSector s r R o θ).measurableSet

/-- `openAnnularSector` is open. -/
theorem isOpen_openAnnularSector (s : Plane) (r R o θ : ℝ) :
    IsOpen (openAnnularSector s r R o θ) := by
  have h1 : IsOpen {p : Plane | r < dist p s} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have h2 : IsOpen {p : Plane | dist p s < R} :=
    isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have h3 : IsOpen {p : Plane | ‖p - s‖ * Real.cos (θ / 2) < inner ℝ (unitDir o) (p - s)} :=
    isOpen_lt ((continuous_id.sub continuous_const).norm.mul continuous_const)
      (continuous_const.inner (continuous_id.sub continuous_const))
  exact h1.inter (h2.inter h3)

/-- `openAnnularSector` is measurable. -/
theorem measurableSet_openAnnularSector (s : Plane) (r R o θ : ℝ) :
    MeasurableSet (openAnnularSector s r R o θ) :=
  (isOpen_openAnnularSector s r R o θ).measurableSet

/-- `planarRot α` sends `unitDir θ` to `unitDir (α + θ)`. -/
theorem planarRot_unitDir (α θ : ℝ) :
    EuclideanGeometry.planarRot α (unitDir θ) = unitDir (α + θ) := by
  ext i
  fin_cases i
  · change EuclideanGeometry.planarRot α (unitDir θ) 0 = unitDir (α + θ) 0
    simp [EuclideanGeometry.planarRot_apply_zero, unitDir_apply_zero, unitDir_apply_one,
      Real.cos_add]
  · change EuclideanGeometry.planarRot α (unitDir θ) 1 = unitDir (α + θ) 1
    simp [EuclideanGeometry.planarRot_apply_one, unitDir_apply_zero, unitDir_apply_one,
      Real.sin_add]

/-- Cosine characterization of membership in `[-θ / 2, θ / 2]` for `φ ∈ (-π, π]`. -/
private theorem cos_half_le_cos_iff {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.cos (θ / 2) ≤ Real.cos φ ↔ φ ∈ Set.Icc (-θ / 2) (θ / 2) := by
  have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have habs : |φ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg φ, abs_le.mpr ⟨hφ.1.le, hφ.2⟩⟩
  rw [← Real.cos_abs φ, Real.strictAntiOn_cos.le_iff_ge hhalf habs, abs_le, Set.mem_Icc, neg_div]

/-- Strict cosine characterization of membership in `(-θ / 2, θ / 2)` for `φ ∈ (-π, π]`. -/
private theorem cos_half_lt_cos_iff {θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.cos (θ / 2) < Real.cos φ ↔ φ ∈ Set.Ioo (-θ / 2) (θ / 2) := by
  have hhalf : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have habs : |φ| ∈ Set.Icc 0 Real.pi := ⟨abs_nonneg φ, abs_le.mpr ⟨hφ.1.le, hφ.2⟩⟩
  rw [← Real.cos_abs φ, Real.strictAntiOn_cos.lt_iff_gt hhalf habs, abs_lt, Set.mem_Ioo, neg_div]

/-- Rotation equivariance of `annularSector` around `0`. -/
private theorem planarRot_preimage_annularSector_zero (r R o θ : ℝ) :
    EuclideanGeometry.planarRot o ⁻¹' annularSector 0 r R o θ = annularSector 0 r R 0 θ := by
  ext p
  simp only [mem_preimage, mem_annularSector_iff, dist_zero_right, sub_zero,
    LinearIsometryEquiv.norm_map]
  have hinner : inner ℝ (unitDir o) (EuclideanGeometry.planarRot o p) =
      inner ℝ (unitDir 0) p := by
    have h1 : unitDir o = EuclideanGeometry.planarRot o (unitDir 0) := by
      rw [planarRot_unitDir, add_zero]
    rw [h1, LinearIsometryEquiv.inner_map_map]
  rw [hinner]

/-- Rotation equivariance of `openAnnularSector` around `0`. -/
private theorem planarRot_preimage_openAnnularSector_zero (r R o θ : ℝ) :
    EuclideanGeometry.planarRot o ⁻¹' openAnnularSector 0 r R o θ =
      openAnnularSector 0 r R 0 θ := by
  ext p
  simp only [mem_preimage, mem_openAnnularSector_iff, dist_zero_right, sub_zero,
    LinearIsometryEquiv.norm_map]
  have hinner : inner ℝ (unitDir o) (EuclideanGeometry.planarRot o p) =
      inner ℝ (unitDir 0) p := by
    have h1 : unitDir o = EuclideanGeometry.planarRot o (unitDir 0) := by
      rw [planarRot_unitDir, add_zero]
    rw [h1, LinearIsometryEquiv.inner_map_map]
  rw [hinner]

/-- Translation of `annularSector` to the origin. -/
private theorem annularSector_eq_vadd (s : Plane) (r R o θ : ℝ) :
    annularSector s r R o θ = (fun x ↦ x + s) '' annularSector 0 r R o θ := by
  ext p
  constructor
  · intro hp
    refine ⟨p - s, ?_, sub_add_cancel p s⟩
    simpa [mem_annularSector_iff, dist_eq_norm] using hp
  · rintro ⟨q, hq, rfl⟩
    simpa [mem_annularSector_iff, dist_eq_norm] using hq

/-- Translation of `openAnnularSector` to the origin. -/
private theorem openAnnularSector_eq_vadd (s : Plane) (r R o θ : ℝ) :
    openAnnularSector s r R o θ = (fun x ↦ x + s) '' openAnnularSector 0 r R o θ := by
  ext p
  constructor
  · intro hp
    refine ⟨p - s, ?_, sub_add_cancel p s⟩
    simpa [mem_openAnnularSector_iff, dist_eq_norm] using hp
  · rintro ⟨q, hq, rfl⟩
    simpa [mem_openAnnularSector_iff, dist_eq_norm] using hq

/-- Polar-coordinate integral formula for any measurable subset of `Plane` whose polar
representation factors as `ρ ∈ S₁ ∧ φ ∈ S₂`. -/
private theorem volume_of_polar_rect {A : Set Plane} (hA : MeasurableSet A)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hiff : ∀ ρ φ, 0 < ρ → φ ∈ Set.Ioo (-Real.pi) Real.pi →
      (ρ • unitDir φ ∈ A ↔ ρ ∈ S₁ ∧ φ ∈ S₂)) :
    volume A =
      (∫⁻ ρ in Set.Ioi 0 ∩ S₁, ENNReal.ofReal ρ) * volume (Set.Ioo (-Real.pi) Real.pi ∩ S₂) := by
  let B : Set (ℝ × ℝ) := EuclideanGeometry.planarMeasurableEquiv.symm ⁻¹' A
  have hB : MeasurableSet B := hA.preimage EuclideanGeometry.planarMeasurableEquiv.symm.measurable
  have hvolAB : volume A = (volume.prod volume) B := by
    have hmp := EuclideanGeometry.volume_preserving_planarMeasurableEquiv.symm
    exact (hmp.measure_preimage hA.nullMeasurableSet).symm
  rw [hvolAB, ← one_mul ((volume.prod volume) B), ← lintegral_indicator_const hB,
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
  let T₁ : Set ℝ := Set.Ioi 0 ∩ S₁
  let T₂ : Set ℝ := Set.Ioo (-Real.pi) Real.pi ∩ S₂
  have hT₁ : MeasurableSet T₁ := measurableSet_Ioi.inter hS₁
  have hT₂ : MeasurableSet T₂ := measurableSet_Ioo.inter hS₂
  let f₁ : ℝ → ℝ≥0∞ := T₁.indicator (fun ρ ↦ ENNReal.ofReal ρ)
  let f₂ : ℝ → ℝ≥0∞ := T₂.indicator (fun _ ↦ 1)
  have hf₁ : Measurable f₁ := ENNReal.measurable_ofReal.indicator hT₁
  have hf₂ : Measurable f₂ := measurable_const.indicator hT₂
  have htarget : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  have hpolar_eq : ∀ p : ℝ × ℝ,
      EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm p) =
        p.1 • unitDir p.2 := by
    intro ⟨ρ, φ⟩
    ext i
    fin_cases i
    · change EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm (ρ, φ)) 0 =
        (ρ • unitDir φ) 0
      simp [EuclideanGeometry.planarMeasurableEquiv_symm_apply, polarCoord_symm_apply,
        EuclideanGeometry.planarPoint_apply_zero, unitDir_apply_zero]
    · change EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm (ρ, φ)) 1 =
        (ρ • unitDir φ) 1
      simp [EuclideanGeometry.planarMeasurableEquiv_symm_apply, polarCoord_symm_apply,
        EuclideanGeometry.planarPoint_apply_one, unitDir_apply_one]
  have hind : polarCoord.target.indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (polarCoord.symm p)) =
      fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    funext ⟨ρ, φ⟩
    by_cases hp : (ρ, φ) ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      rw [polarCoord_target, Set.mem_prod] at hp
      have hmemB : polarCoord.symm (ρ, φ) ∈ B ↔ ρ ∈ S₁ ∧ φ ∈ S₂ := by
        change EuclideanGeometry.planarMeasurableEquiv.symm (polarCoord.symm (ρ, φ)) ∈ A ↔ _
        rw [hpolar_eq]
        exact hiff ρ φ hp.1 hp.2
      by_cases h1 : ρ ∈ S₁ <;> by_cases h2 : φ ∈ S₂
      · have hB' : polarCoord.symm (ρ, φ) ∈ B := hmemB.mpr ⟨h1, h2⟩
        rw [Set.indicator_of_mem hB']
        simp [f₁, f₂, T₁, T₂, hp.1, hp.2, h1, h2]
      · have hB' : polarCoord.symm (ρ, φ) ∉ B := fun h ↦ h2 (hmemB.mp h).2
        rw [Set.indicator_of_notMem hB']
        simp [f₁, f₂, T₁, T₂, h2]
      · have hB' : polarCoord.symm (ρ, φ) ∉ B := fun h ↦ h1 (hmemB.mp h).1
        rw [Set.indicator_of_notMem hB']
        simp [f₁, f₂, T₁, T₂, h1]
      · have hB' : polarCoord.symm (ρ, φ) ∉ B := fun h ↦ h1 (hmemB.mp h).1
        rw [Set.indicator_of_notMem hB']
        simp [f₁, f₂, T₁, T₂, h1]
    · rw [Set.indicator_of_notMem hp]
      rw [polarCoord_target, Set.mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · have : ρ ∉ T₁ := fun h ↦ h1 h.1
        simp [f₁, this]
      · have : φ ∉ T₂ := fun h ↦ h2 h.1
        simp [f₂, this]
  rw [← lintegral_indicator htarget, hind]
  change (∫⁻ p : ℝ × ℝ, f₁ p.1 * f₂ p.2 ∂(volume.prod volume)) = _
  rw [lintegral_prod_mul hf₁.aemeasurable hf₂.aemeasurable]
  rw [show ∫⁻ ρ, f₁ ρ = ∫⁻ ρ in T₁, ENNReal.ofReal ρ from lintegral_indicator hT₁ _,
    show ∫⁻ φ, f₂ φ = volume T₂ from by rw [lintegral_indicator_const hT₂, one_mul]]

/-- Helper radial integral `∫⁻ ρ in Icc r R, ofReal ρ = ofReal ((R ^ 2 - r ^ 2) / 2)`. -/
private theorem lintegral_Icc_ofReal_id {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    ∫⁻ ρ in Set.Icc r R, ENNReal.ofReal ρ = ENNReal.ofReal ((R ^ 2 - r ^ 2) / 2) := by
  have hnn : ∀ᵐ ρ ∂volume.restrict (Set.Icc r R), 0 ≤ ρ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun ρ hρ ↦ hr.trans hρ.1
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x)
    continuous_id.integrableOn_Icc hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrR,
    integral_id]

/-- Exact Lebesgue area of a closed annular sector. -/
theorem volume_annularSector (s : Plane) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume (annularSector s r R o θ) = ENNReal.ofReal (θ / 2 * (R ^ 2 - r ^ 2)) := by
  have htrans : volume (annularSector s r R o θ) = volume (annularSector 0 r R o θ) := by
    rw [annularSector_eq_vadd]
    simp [Set.image_add_right]
  have hrot : volume (annularSector 0 r R o θ) = volume (annularSector 0 r R 0 θ) := by
    rw [← planarRot_preimage_annularSector_zero r R o θ,
      (EuclideanGeometry.planarRot o).measurePreserving.measure_preimage
        (measurableSet_annularSector 0 r R o θ).nullMeasurableSet]
  rw [htrans, hrot]
  rw [volume_of_polar_rect (measurableSet_annularSector 0 r R 0 θ) measurableSet_Icc
    measurableSet_Icc]
  · have hT₂ : volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-θ / 2) (θ / 2)) =
        ENNReal.ofReal θ := by
      refine le_antisymm ?_ ?_
      · calc volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-θ / 2) (θ / 2))
            ≤ volume (Set.Icc (-θ / 2) (θ / 2)) := measure_mono Set.inter_subset_right
          _ = ENNReal.ofReal (θ / 2 - (-θ / 2)) := Real.volume_Icc
          _ = ENNReal.ofReal θ := by ring_nf
      · have hsub : Set.Ioo (-θ / 2) (θ / 2) ⊆
            Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-θ / 2) (θ / 2) := fun φ hφ ↦
          ⟨⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ⟨hφ.1.le, hφ.2.le⟩⟩
        calc ENNReal.ofReal θ = ENNReal.ofReal (θ / 2 - (-θ / 2)) := by ring_nf
          _ = volume (Set.Ioo (-θ / 2) (θ / 2)) := Real.volume_Ioo.symm
          _ ≤ volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Icc (-θ / 2) (θ / 2)) := measure_mono hsub
    have hT₁ : ∫⁻ ρ in Set.Ioi 0 ∩ Set.Icc r R, ENNReal.ofReal ρ =
        ENNReal.ofReal ((R ^ 2 - r ^ 2) / 2) := by
      have hsub1 : Set.Ioo r R ⊆ Set.Ioi 0 ∩ Set.Icc r R := fun ρ hρ ↦
        ⟨lt_of_le_of_lt hr hρ.1, ⟨hρ.1.le, hρ.2.le⟩⟩
      have heq : ∫⁻ ρ in Set.Ioi 0 ∩ Set.Icc r R, ENNReal.ofReal ρ =
          ∫⁻ ρ in Set.Icc r R, ENNReal.ofReal ρ := by
        refine le_antisymm
          (lintegral_mono' (Measure.restrict_mono Set.inter_subset_right le_rfl) le_rfl) ?_
        rw [← setLIntegral_congr Ioo_ae_eq_Icc]
        exact lintegral_mono' (Measure.restrict_mono hsub1 le_rfl) le_rfl
      rw [heq, lintegral_Icc_ofReal_id hr hrR]
    rw [hT₁, hT₂, ← ENNReal.ofReal_mul (by nlinarith [hr, hrR])]
    congr 1; ring
  · intro ρ φ hρ hφ
    have hdist : dist (ρ • unitDir φ) 0 = ρ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le, norm_unitDir, mul_one]
    rw [mem_annularSector_iff, hdist, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le,
      norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir, zero_sub, Real.cos_neg,
      mul_le_mul_iff_right₀ hρ, cos_half_le_cos_iff hθ0 hθ2 (Set.Ioo_subset_Ioc_self hφ)]
    exact and_assoc.symm

/-- Exact Lebesgue area of an open annular sector. -/
theorem volume_openAnnularSector (s : Plane) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume (openAnnularSector s r R o θ) = ENNReal.ofReal (θ / 2 * (R ^ 2 - r ^ 2)) := by
  have htrans : volume (openAnnularSector s r R o θ) = volume (openAnnularSector 0 r R o θ) := by
    rw [openAnnularSector_eq_vadd]
    simp [Set.image_add_right]
  have hrot : volume (openAnnularSector 0 r R o θ) = volume (openAnnularSector 0 r R 0 θ) := by
    rw [← planarRot_preimage_openAnnularSector_zero r R o θ,
      (EuclideanGeometry.planarRot o).measurePreserving.measure_preimage
        (measurableSet_openAnnularSector 0 r R o θ).nullMeasurableSet]
  rw [htrans, hrot]
  rw [volume_of_polar_rect (measurableSet_openAnnularSector 0 r R 0 θ) measurableSet_Ioo
    measurableSet_Ioo]
  · have hT₂ : volume (Set.Ioo (-Real.pi) Real.pi ∩ Set.Ioo (-θ / 2) (θ / 2)) =
        ENNReal.ofReal θ := by
      have heq : Set.Ioo (-Real.pi) Real.pi ∩ Set.Ioo (-θ / 2) (θ / 2) =
          Set.Ioo (-θ / 2) (θ / 2) :=
        Set.inter_eq_right.mpr fun φ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      rw [heq, Real.volume_Ioo]
      congr 1; ring
    have hT₁ : ∫⁻ ρ in Set.Ioi 0 ∩ Set.Ioo r R, ENNReal.ofReal ρ =
        ENNReal.ofReal ((R ^ 2 - r ^ 2) / 2) := by
      have heq : Set.Ioi 0 ∩ Set.Ioo r R = Set.Ioo r R :=
        Set.inter_eq_right.mpr fun ρ hρ ↦ lt_of_le_of_lt hr hρ.1
      rw [heq, setLIntegral_congr Ioo_ae_eq_Icc, lintegral_Icc_ofReal_id hr hrR]
    rw [hT₁, hT₂, ← ENNReal.ofReal_mul (by nlinarith [hr, hrR])]
    congr 1; ring
  · intro ρ φ hρ hφ
    have hdist : dist (ρ • unitDir φ) 0 = ρ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le, norm_unitDir, mul_one]
    rw [mem_openAnnularSector_iff, hdist, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le,
      norm_unitDir, mul_one, inner_smul_right, inner_unitDir_unitDir, zero_sub, Real.cos_neg,
      mul_lt_mul_iff_right₀ hρ, cos_half_lt_cos_iff hθ0 hθ2 (Set.Ioo_subset_Ioc_self hφ)]
    exact and_assoc.symm

/-- Real Lebesgue area of a closed annular sector. -/
theorem volume_real_annularSector (s : Plane) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (annularSector s r R o θ) = θ / 2 * (R ^ 2 - r ^ 2) := by
  rw [Measure.real, volume_annularSector s hr hrR hθ0 hθ2,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by nlinarith [hr, hrR]))]

/-- Real Lebesgue area of an open annular sector. -/
theorem volume_real_openAnnularSector (s : Plane) {r R o θ : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    volume.real (openAnnularSector s r R o θ) = θ / 2 * (R ^ 2 - r ^ 2) := by
  rw [Measure.real, volume_openAnnularSector s hr hrR hθ0 hθ2,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by nlinarith [hr, hrR]))]

/-- Polar representation of any point in `annularSector 0 r R o θ` for `0 ≤ r`, `0 ≤ θ ≤ 2π`. -/
theorem mem_annularSector_zero_polar {p : Plane} {r R o θ : ℝ}
    (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi)
    (hp : p ∈ annularSector 0 r R o θ) :
    ∃ ρ ∈ Set.Icc r R, ∃ φ ∈ Set.Icc (o - θ / 2) (o + θ / 2), p = ρ • unitDir φ := by
  rw [mem_annularSector_iff, dist_zero_right, sub_zero] at hp
  by_cases hp0 : p = 0
  · refine ⟨0, ⟨by simpa [hp0] using hp.1, by simpa [hp0] using hp.2.1⟩,
      o, ⟨by linarith, by linarith⟩, by simp [hp0]⟩
  · let q : Plane := EuclideanGeometry.planarRot (-o) p
    have hq_norm : ‖q‖ = ‖p‖ := (EuclideanGeometry.planarRot (-o)).norm_map p
    have hq_ne : q ≠ 0 := by
      intro hq0; apply hp0; rw [← norm_eq_zero, ← hq_norm, hq0, norm_zero]
    let z : ℂ := (q 0 : ℂ) + (q 1 : ℂ) * Complex.I
    have hz_norm : ‖z‖ = ‖q‖ := by
      have hsq : ‖z‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
        simp [z, Fin.sum_univ_two, pow_two]
      nlinarith [norm_nonneg z, norm_nonneg q]
    have hz_ne : z ≠ 0 := by
      intro hz0; apply hq_ne; rw [← norm_eq_zero, ← hz_norm, hz0, norm_zero]
    let ψ : ℝ := Complex.arg z
    have hψ_mem : ψ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
    have hq_eq : q = ‖q‖ • unitDir ψ := by
      ext i
      fin_cases i
      · change q 0 = (‖q‖ • unitDir ψ) 0
        rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero]
        have hre : Real.cos ψ = z.re / ‖z‖ := Complex.cos_arg hz_ne
        have hzre : z.re = q 0 := by simp [z]
        rw [hre, hzre, hz_norm]
        field_simp [norm_ne_zero_iff.mpr hq_ne]
      · change q 1 = (‖q‖ • unitDir ψ) 1
        rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one]
        have him : Real.sin ψ = z.im / ‖z‖ := Complex.sin_arg z
        have hzim : z.im = q 1 := by simp [z]
        rw [him, hzim, hz_norm]
        field_simp [norm_ne_zero_iff.mpr hq_ne]
    have hp_eq : p = ‖p‖ • unitDir (o + ψ) := by
      have hrot : EuclideanGeometry.planarRot o q = p := by
        dsimp only [q]
        rw [← EuclideanGeometry.planarRot_add, add_neg_cancel, EuclideanGeometry.planarRot_zero]
        rfl
      calc p = EuclideanGeometry.planarRot o q := hrot.symm
        _ = EuclideanGeometry.planarRot o (‖q‖ • unitDir ψ) := by conv_lhs => rw [hq_eq]
        _ = ‖p‖ • unitDir (o + ψ) := by rw [map_smul, planarRot_unitDir, hq_norm]
    have hcos : Real.cos (θ / 2) ≤ Real.cos ψ := by
      have hinner : inner ℝ (unitDir o) p = ‖p‖ * Real.cos ψ := by
        conv_lhs => rw [hp_eq]
        rw [inner_smul_right, inner_unitDir_unitDir,
          show o - (o + ψ) = -ψ by ring, Real.cos_neg]
      have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hle := hp.2.2
      rw [hinner] at hle
      exact (mul_le_mul_iff_right₀ hpos).mp hle
    have hψ_Icc : ψ ∈ Set.Icc (-θ / 2) (θ / 2) := (cos_half_le_cos_iff hθ0 hθ2 hψ_mem).mp hcos
    refine ⟨‖p‖, ⟨hp.1, hp.2.1⟩, o + ψ, ⟨by linarith [hψ_Icc.1], by linarith [hψ_Icc.2]⟩, hp_eq⟩

/-! ### Sector triangle containment -/

/-- Trigonometric triangle containment lemma: if `p'` and `q'` lie in the two sectors adjacent to
sector `o` of angular width `2π / m` (`m ≥ 7`) at radius at least `R > 0`, then every point in
sector `o` of radius at most `R * cos (3π / m)` lies in `convexHull ℝ {0, p', q'}`. -/
theorem mem_convexHull_sector_triangle {m : ℕ} (hm : 7 ≤ m) {R o : ℝ} (hR : 0 < R)
    {p' q' x : Plane}
    (hp' : p' ∈ annularSector 0 R 1 (o - 2 * Real.pi / m) (2 * Real.pi / m))
    (hq' : q' ∈ annularSector 0 R 1 (o + 2 * Real.pi / m) (2 * Real.pi / m))
    (hx : x ∈ annularSector 0 0 (R * Real.cos (3 * Real.pi / m)) o (2 * Real.pi / m)) :
    x ∈ convexHull ℝ ({0, p', q'} : Set Plane) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ0 : 0 ≤ 2 * Real.pi / m := by positivity
  have hθ2 : 2 * Real.pi / m ≤ 2 * Real.pi := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    exact div_le_self (by positivity) hm1
  obtain ⟨ρp, hρp, φp, hφp, hp_eq⟩ := mem_annularSector_zero_polar hR.le hθ0 hθ2 hp'
  obtain ⟨ρq, hρq, φq, hφq, hq_eq⟩ := mem_annularSector_zero_polar hR.le hθ0 hθ2 hq'
  obtain ⟨ρx, hρx, φx, hφx, hx_eq⟩ := mem_annularSector_zero_polar le_rfl hθ0 hθ2 hx
  have hρp_pos : 0 < ρp := lt_of_lt_of_le hR hρp.1
  have hρq_pos : 0 < ρq := lt_of_lt_of_le hR hρq.1
  have hhalf_eq : 2 * Real.pi / (m : ℝ) / 2 = Real.pi / (m : ℝ) := by ring
  have h2_eq : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
  have h3_eq : 3 * Real.pi / (m : ℝ) = 3 * (Real.pi / (m : ℝ)) := by ring
  have h6_eq : 6 * Real.pi / (m : ℝ) = 6 * (Real.pi / (m : ℝ)) := by ring
  have hgap_lo : 2 * Real.pi / m ≤ φq - φp := by linarith [hφp.2, hφq.1, hhalf_eq, h2_eq]
  have hgap_hi : φq - φp ≤ 6 * Real.pi / m := by linarith [hφp.1, hφq.2, hhalf_eq, h2_eq, h6_eq]
  have h6lt : 6 * Real.pi / m < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have hm6 : (6 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 6 < m)
    nlinarith [Real.pi_pos]
  have h3lt : 3 * Real.pi / m < Real.pi / 2 := by linarith [h3_eq, h6_eq]
  have hgap_pos : 0 < φq - φp := lt_of_lt_of_le (by positivity) hgap_lo
  have hgap_lt_pi : φq - φp < Real.pi := lt_of_le_of_lt hgap_hi h6lt
  have hsin_gap_pos : 0 < Real.sin (φq - φp) := Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt_pi
  have hφp_le_x : φp ≤ φx := by linarith [hφp.2, hφx.1, hhalf_eq, h2_eq]
  have hφx_le_q : φx ≤ φq := by linarith [hφx.2, hφq.1, hhalf_eq, h2_eq]
  let a : ℝ := Real.sin (φq - φx) / Real.sin (φq - φp)
  let b : ℝ := Real.sin (φx - φp) / Real.sin (φq - φp)
  have ha0 : 0 ≤ a := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_gap_pos.le
  have hb0 : 0 ≤ b := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsin_gap_pos.le
  have hdecomp : unitDir φx = a • unitDir φp + b • unitDir φq := by
    ext i
    fin_cases i
    · change unitDir φx 0 = (a • unitDir φp + b • unitDir φq) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, a, b]
      field_simp [hsin_gap_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    · change unitDir φx 1 = (a • unitDir φp + b • unitDir φq) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, a, b]
      field_simp [hsin_gap_pos.ne']
      rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
  have hcos_half_pos : 0 < Real.cos ((φq - φp) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_3_pos : 0 < Real.cos (3 * Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm_pos], h3lt⟩
  have hsin_half_pos : 0 < Real.sin ((φq - φp) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hab_eq : a + b = Real.cos (φx - (φp + φq) / 2) / Real.cos ((φq - φp) / 2) := by
    dsimp only [a, b]
    rw [← add_div, Real.sin_add_sin,
      show φq - φp = 2 * ((φq - φp) / 2) by ring, Real.sin_two_mul]
    have h1 : (φq - φx + (φx - φp)) / 2 = (φq - φp) / 2 := by ring
    have h2 : (φq - φx - (φx - φp)) / 2 = -(φx - (φp + φq) / 2) := by ring
    rw [h1, h2, Real.cos_neg]
    field_simp [hsin_half_pos.ne', hcos_half_pos.ne']
  have hab_le : a + b ≤ 1 / Real.cos (3 * Real.pi / m) := by
    rw [hab_eq]
    have hcos_le : Real.cos (3 * Real.pi / m) ≤ Real.cos ((φq - φp) / 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
        ⟨by positivity, by linarith⟩ (by linarith [h3_eq, h6_eq])
    calc Real.cos (φx - (φp + φq) / 2) / Real.cos ((φq - φp) / 2)
        ≤ 1 / Real.cos ((φq - φp) / 2) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) hcos_half_pos.le
      _ ≤ 1 / Real.cos (3 * Real.pi / m) :=
          one_div_le_one_div_of_le hcos_3_pos hcos_le
  let wp : ℝ := ρx * a / ρp
  let wq : ℝ := ρx * b / ρq
  let w0 : ℝ := 1 - wp - wq
  have hwp0 : 0 ≤ wp := div_nonneg (mul_nonneg hρx.1 ha0) hρp_pos.le
  have hwq0 : 0 ≤ wq := div_nonneg (mul_nonneg hρx.1 hb0) hρq_pos.le
  have hsum_le : wp + wq ≤ 1 := by
    have h1 : wp ≤ ρx * a / R :=
      div_le_div_of_nonneg_left (mul_nonneg hρx.1 ha0) hR hρp.1
    have h2 : wq ≤ ρx * b / R :=
      div_le_div_of_nonneg_left (mul_nonneg hρx.1 hb0) hR hρq.1
    calc wp + wq ≤ ρx * a / R + ρx * b / R := add_le_add h1 h2
      _ = (ρx / R) * (a + b) := by ring
      _ ≤ Real.cos (3 * Real.pi / m) * (1 / Real.cos (3 * Real.pi / m)) := by
          refine mul_le_mul ?_ hab_le (by linarith) hcos_3_pos.le
          rw [div_le_iff₀ hR]
          simpa [mul_comm] using hρx.2
      _ = 1 := by field_simp [hcos_3_pos.ne']
  have hw00 : 0 ≤ w0 := by dsimp only [w0]; linarith
  have hx_comb : x = w0 • (0 : Plane) + wp • p' + wq • q' := by
    rw [smul_zero, zero_add, hp_eq, hq_eq, hx_eq, hdecomp, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1
    · congr 1; dsimp only [wp]; field_simp [hρp_pos.ne']
    · congr 1; dsimp only [wq]; field_simp [hρq_pos.ne']
  rw [hx_comb]
  have hmem0 : (0 : Plane) ∈ convexHull ℝ ({0, p', q'} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hmemp : p' ∈ convexHull ℝ ({0, p', q'} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hmemq : q' ∈ convexHull ℝ ({0, p', q'} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({0, p', q'} : Set Plane)
  by_cases hwpq : wp + wq = 0
  · have hwpz : wp = 0 := by linarith
    have hwqz : wq = 0 := by linarith
    simp [hwpz, hwqz, hmem0]
  · have hwpq_pos : 0 < wp + wq := lt_of_le_of_ne (by linarith) (Ne.symm hwpq)
    have hmid : (wp / (wp + wq)) • p' + (wq / (wp + wq)) • q' ∈
        convexHull ℝ ({0, p', q'} : Set Plane) :=
      hconv hmemp hmemq (div_nonneg hwp0 hwpq_pos.le) (div_nonneg hwq0 hwpq_pos.le)
        (by field_simp [hwpq_pos.ne'])
    have hfull := hconv hmem0 hmid hw00 hwpq_pos.le (by dsimp only [w0]; ring)
    have heq : w0 • (0 : Plane) + (wp + wq) • ((wp / (wp + wq)) • p' + (wq / (wp + wq)) • q') =
        w0 • (0 : Plane) + wp • p' + wq • q' := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwpq_pos.ne',
        mul_div_cancel₀ _ hwpq_pos.ne', add_assoc]
    rwa [heq] at hfull

end Papers.arxiv_1111_5340
