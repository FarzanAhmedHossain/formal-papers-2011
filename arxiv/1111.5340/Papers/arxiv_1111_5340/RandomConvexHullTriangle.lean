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

public import Papers.arxiv_1111_5340.RandomConvexHullSquare

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Complexity of the Random Convex Hull in a Triangle (Lemma 2.5)

This module proves the equal-area trapezoid tiling bound for the standard right triangle
`stdTriangle` and **Lemma 2.5** (`lemma:triangle`, `main.tex:595-601`): the expected number of
vertices of the convex hull of `n` i.i.d. uniform points in any non-degenerate triangle is
`O(log n)` with a universal constant.

## Main results

* `stdTriangle`, `volume_stdTriangle`, `expectedConvexHullArea_stdTriangle_ge`.
* `lemma_triangle`: Lemma 2.5 (`main.tex:595-601`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-- The standard right triangle `T₀ = {(x, y) | 0 ≤ x, 0 ≤ y, x + y ≤ 1}` in `Plane`. -/
def stdTriangle : Set Plane :=
  {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

/-- Membership characterization of `stdTriangle`. -/
theorem mem_stdTriangle_iff {p : Plane} :
    p ∈ stdTriangle ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 := by rfl

/-- `stdTriangle` is closed. -/
theorem isClosed_stdTriangle : IsClosed stdTriangle := by
  have h1 : IsClosed {p : Plane | 0 ≤ p 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have h2 : IsClosed {p : Plane | 0 ≤ p 1} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  have h3 : IsClosed {p : Plane | p 0 + p 1 ≤ 1} :=
    isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
  exact h1.inter (h2.inter h3)

/-- `stdTriangle` is measurable. -/
theorem measurableSet_stdTriangle : MeasurableSet stdTriangle :=
  isClosed_stdTriangle.measurableSet

/-- `stdTriangle` is convex. -/
theorem convex_stdTriangle : Convex ℝ stdTriangle := by
  intro x hx y hy a b ha hb hab
  rw [mem_stdTriangle_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- `stdTriangle` is bounded. -/
theorem isBounded_stdTriangle : Bornology.IsBounded stdTriangle :=
  isBounded_unitSquare.subset fun p hp ↦ by
    rw [mem_stdTriangle_iff] at hp
    rw [mem_unitSquare_iff]
    exact ⟨⟨hp.1, by linarith⟩, ⟨hp.2.1, by linarith⟩⟩

/-- Exact area of the trapezoid `{(x, y) | y ∈ [y₁, y₂], a(1 - y) ≤ x ≤ b(1 - y)}` in `Plane`. -/
private theorem volume_trapezoid {a b y₁ y₂ : ℝ} (hab : a ≤ b)
    (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    volume {p : Plane | p 1 ∈ Icc y₁ y₂ ∧ a * (1 - p 1) ≤ p 0 ∧ p 0 ≤ b * (1 - p 1)} =
      ENNReal.ofReal ((b - a) * ((1 - y₁) ^ 2 - (1 - y₂) ^ 2) / 2) := by
  let S : Set Plane := {p : Plane | p 1 ∈ Icc y₁ y₂ ∧ a * (1 - p 1) ≤ p 0 ∧ p 0 ≤ b * (1 - p 1)}
  let B : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Icc y₁ y₂ ∧ a * (1 - q.2) ≤ q.1 ∧ q.1 ≤ b * (1 - q.2)}
  have hB_closed : IsClosed B := by
    have h1 : IsClosed {q : ℝ × ℝ | q.2 ∈ Icc y₁ y₂} := isClosed_Icc.preimage continuous_snd
    have h2 : IsClosed {q : ℝ × ℝ | a * (1 - q.2) ≤ q.1} :=
      isClosed_le (continuous_const.mul (continuous_const.sub continuous_snd)) continuous_fst
    have h3 : IsClosed {q : ℝ × ℝ | q.1 ≤ b * (1 - q.2)} :=
      isClosed_le continuous_fst (continuous_const.mul (continuous_const.sub continuous_snd))
    exact h1.inter (h2.inter h3)
  have hS_eq : S = EuclideanGeometry.planarMeasurableEquiv ⁻¹' B := by
    ext p; simp [S, B, EuclideanGeometry.planarMeasurableEquiv_apply]
  have hvol : volume S = (volume.prod volume) B := by
    rw [hS_eq]
    exact EuclideanGeometry.volume_preserving_planarMeasurableEquiv.measure_preimage
      hB_closed.measurableSet.nullMeasurableSet
  rw [hvol, Measure.prod_apply_symm hB_closed.measurableSet]
  have hslice : ∀ y : ℝ, volume ((fun x ↦ (x, y)) ⁻¹' B) =
      (Icc y₁ y₂).indicator (fun t ↦ ENNReal.ofReal ((b - a) * (1 - t))) y := by
    intro y
    by_cases hy_mem : y ∈ Icc y₁ y₂
    · rw [Set.indicator_of_mem hy_mem]
      have hpre : (fun x ↦ (x, y)) ⁻¹' B = Icc (a * (1 - y)) (b * (1 - y)) := by
        ext x; simp [B, mem_Icc, hy_mem.1, hy_mem.2]
      rw [hpre, Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hy_mem]
      have hpre : (fun x ↦ (x, y)) ⁻¹' B = ∅ := by
        ext x; simp only [mem_preimage, B, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hy_mem h.1
      rw [hpre, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hnn : ∀ᵐ y ∂volume.restrict (Icc y₁ y₂), 0 ≤ (b - a) * (1 - y) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun y hy' ↦ mul_nonneg (sub_nonneg.mpr hab) (by linarith [hy'.2])
  have hcont : Continuous (fun y : ℝ ↦ (b - a) * (1 - y)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable y₁ y₂),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  congr 1; ring

/-- Exact Lebesgue area of `stdTriangle`. -/
theorem volume_stdTriangle : volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  have heq : stdTriangle =
      {p : Plane | p 1 ∈ Icc 0 1 ∧ 0 * (1 - p 1) ≤ p 0 ∧ p 0 ≤ 1 * (1 - p 1)} := by
    ext p
    rw [mem_stdTriangle_iff]
    simp only [mem_ofPred_eq, mem_Icc, zero_mul, one_mul]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h1, by linarith⟩, h0, by linarith⟩
    · rintro ⟨⟨h1, _⟩, h0, h2⟩; exact ⟨h0, h1, by linarith⟩
  rw [heq, volume_trapezoid zero_le_one zero_le_one le_rfl]
  congr 1; norm_num

/-- Real Lebesgue area of `stdTriangle`. -/
theorem volume_real_stdTriangle : volume.real stdTriangle = 1 / 2 := by
  rw [Measure.real, volume_stdTriangle, ENNReal.toReal_ofReal (by norm_num)]

/-- Cyclic area-preserving affine symmetry of `stdTriangle`: `(x, y) ↦ (y, 1 - x - y)`. -/
private noncomputable def triCycle : Plane ≃ᵃ[ℝ] Plane where
  toFun p := EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1)
  invFun p := EuclideanGeometry.planarPoint (1 - p 0 - p 1) (p 0)
  left_inv p := by
    ext i; fin_cases i
    · change EuclideanGeometry.planarPoint _ _ 0 = p 0
      simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    · change EuclideanGeometry.planarPoint _ _ 1 = p 1
      simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  right_inv p := by
    ext i; fin_cases i
    · change EuclideanGeometry.planarPoint _ _ 0 = p 0
      simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    · change EuclideanGeometry.planarPoint _ _ 1 = p 1
      simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]; ring
  linear :=
    { toFun := fun v ↦ EuclideanGeometry.planarPoint (v 1) (-v 0 - v 1)
      invFun := fun v ↦ EuclideanGeometry.planarPoint (-v 0 - v 1) (v 0)
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · change EuclideanGeometry.planarPoint _ _ 0 = v 0
          simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          ring
        · change EuclideanGeometry.planarPoint _ _ 1 = v 1
          simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
      right_inv := fun v ↦ by
        ext i; fin_cases i
        · change EuclideanGeometry.planarPoint _ _ 0 = v 0
          simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
        · change EuclideanGeometry.planarPoint _ _ 1 = v 1
          simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · change EuclideanGeometry.planarPoint _ _ 0 = _
          simp [EuclideanGeometry.planarPoint_apply_zero, PiLp.add_apply]
        · change EuclideanGeometry.planarPoint _ _ 1 = _
          simp [EuclideanGeometry.planarPoint_apply_one, PiLp.add_apply]; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · change EuclideanGeometry.planarPoint _ _ 0 = _
          simp [EuclideanGeometry.planarPoint_apply_zero, PiLp.smul_apply]
        · change EuclideanGeometry.planarPoint _ _ 1 = _
          simp [EuclideanGeometry.planarPoint_apply_one, PiLp.smul_apply]; ring }
  map_vadd' p v := by
    ext i; fin_cases i
    · change EuclideanGeometry.planarPoint _ _ 0 = _
      simp [EuclideanGeometry.planarPoint_apply_zero, vadd_eq_add, PiLp.add_apply]
    · change EuclideanGeometry.planarPoint _ _ 1 = _
      simp [EuclideanGeometry.planarPoint_apply_one, vadd_eq_add, PiLp.add_apply]; ring

private theorem triCycle_image_stdTriangle : triCycle '' stdTriangle = stdTriangle := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_stdTriangle_iff] at hq ⊢
    change 0 ≤ EuclideanGeometry.planarPoint (q 1) (1 - q 0 - q 1) 0 ∧
      0 ≤ EuclideanGeometry.planarPoint (q 1) (1 - q 0 - q 1) 1 ∧
      EuclideanGeometry.planarPoint (q 1) (1 - q 0 - q 1) 0 +
        EuclideanGeometry.planarPoint (q 1) (1 - q 0 - q 1) 1 ≤ 1
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨hq.2.1, by linarith, by linarith⟩
  · intro hp
    refine ⟨triCycle.symm p, ?_, triCycle.apply_symm_apply p⟩
    rw [mem_stdTriangle_iff] at hp ⊢
    change 0 ≤ EuclideanGeometry.planarPoint (1 - p 0 - p 1) (p 0) 0 ∧
      0 ≤ EuclideanGeometry.planarPoint (1 - p 0 - p 1) (p 0) 1 ∧
      EuclideanGeometry.planarPoint (1 - p 0 - p 1) (p 0) 0 +
        EuclideanGeometry.planarPoint (1 - p 0 - p 1) (p 0) 1 ≤ 1
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
    exact ⟨by linarith, hp.1, by linarith⟩

private theorem det_triCycle : LinearMap.det triCycle.linear.toLinearMap = 1 := by
  have h1 := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    triCycle.linear.toLinearMap
  rw [← h1, Matrix.det_fin_two]
  have h00 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis triCycle.linear.toLinearMap) 0 0 = 0 := by
    simp [LinearMap.toMatrix_apply, triCycle, EuclideanGeometry.planarPoint_apply_zero]
  have h01 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis triCycle.linear.toLinearMap) 0 1 = 1 := by
    simp [LinearMap.toMatrix_apply, triCycle, EuclideanGeometry.planarPoint_apply_zero]
  have h10 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis triCycle.linear.toLinearMap) 1 0 = -1 := by
    simp [LinearMap.toMatrix_apply, triCycle, EuclideanGeometry.planarPoint_apply_one]
  have h11 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis triCycle.linear.toLinearMap) 1 1 = -1 := by
    simp [LinearMap.toMatrix_apply, triCycle, EuclideanGeometry.planarPoint_apply_one]
  rw [h00, h01, h10, h11]; norm_num

private theorem measurePreserving_triCycle_volume :
    MeasurePreserving triCycle volume volume := by
  refine ⟨triCycle.continuous_of_finiteDimensional.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply triCycle.continuous_of_finiteDimensional.measurable hS]
  have hpre : triCycle '' (triCycle ⁻¹' S) = S := triCycle.surjective.image_preimage S
  have hvol := volume_image_affineEquiv triCycle (triCycle ⁻¹' S)
  rw [hpre, det_triCycle, abs_one, ENNReal.ofReal_one, one_mul] at hvol
  exact hvol.symm

/-- Five-line barycentric 3-ray lemma: if `p` lies strictly inside `stdTriangle` and a convex set
`K` contains points `w₀, w₁, w₂` beyond `p` on the rays from the three vertices of `stdTriangle`,
then `p ∈ K`. -/
private theorem mem_of_three_rays_stdTriangle {K : Set Plane} (hK : Convex ℝ K) {p : Plane}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hp01 : p 0 + p 1 < 1)
    {w₀ w₁ w₂ : Plane} (hw₀ : w₀ ∈ K) (hw₁ : w₁ ∈ K) (hw₂ : w₂ ∈ K)
    {t₀ t₁ t₂ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hray₀ : w₀ - p = t₀ • (p - (0 : Plane)))
    (hray₁ : w₁ - p = t₁ • (p - EuclideanGeometry.planarPoint 1 0))
    (hray₂ : w₂ - p = t₂ • (p - EuclideanGeometry.planarPoint 0 1)) :
    p ∈ K := by
  by_cases h0 : t₀ = 0
  · have : w₀ = p := sub_eq_zero.mp (by simpa [h0] using hray₀)
    rwa [← this]
  by_cases h1 : t₁ = 0
  · have : w₁ = p := sub_eq_zero.mp (by simpa [h1] using hray₁)
    rwa [← this]
  by_cases h2 : t₂ = 0
  · have : w₂ = p := sub_eq_zero.mp (by simpa [h2] using hray₂)
    rwa [← this]
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm h0)
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm h1)
  have ht₂_pos : 0 < t₂ := lt_of_le_of_ne ht₂ (Ne.symm h2)
  let α₀ : ℝ := (1 - p 0 - p 1) / t₀
  let α₁ : ℝ := p 0 / t₁
  let α₂ : ℝ := p 1 / t₂
  have hα₀ : 0 < α₀ := div_pos (by linarith) ht₀_pos
  have hα₁ : 0 < α₁ := div_pos hp0 ht₁_pos
  have hα₂ : 0 < α₂ := div_pos hp1 ht₂_pos
  let S : ℝ := α₀ + α₁ + α₂
  have hS : 0 < S := by dsimp only [S]; linarith
  have hbal : α₀ • (w₀ - p) + α₁ • (w₁ - p) + α₂ • (w₂ - p) = 0 := by
    rw [hray₀, hray₁, hray₂, smul_smul, smul_smul, smul_smul]
    have hc₀ : α₀ * t₀ = 1 - p 0 - p 1 := div_mul_cancel₀ _ ht₀_pos.ne'
    have hc₁ : α₁ * t₁ = p 0 := div_mul_cancel₀ _ ht₁_pos.ne'
    have hc₂ : α₂ * t₂ = p 1 := div_mul_cancel₀ _ ht₂_pos.ne'
    rw [hc₀, hc₁, hc₂]
    ext k; fin_cases k
    · change ((1 - p 0 - p 1) • (p - 0) + p 0 • (p - EuclideanGeometry.planarPoint 1 0) +
        p 1 • (p - EuclideanGeometry.planarPoint 0 1)) 0 = 0
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        EuclideanGeometry.planarPoint_apply_zero]; ring
    · change ((1 - p 0 - p 1) • (p - 0) + p 0 • (p - EuclideanGeometry.planarPoint 1 0) +
        p 1 • (p - EuclideanGeometry.planarPoint 0 1)) 1 = 0
      simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        EuclideanGeometry.planarPoint_apply_one]; ring
  have hp_eq : p = (α₀ / S) • w₀ + (α₁ / S) • w₁ + (α₂ / S) • w₂ := by
    have hsum : S • p = α₀ • w₀ + α₁ • w₁ + α₂ • w₂ := by
      have h1 : α₀ • w₀ + α₁ • w₁ + α₂ • w₂ - S • p = 0 := by
        calc α₀ • w₀ + α₁ • w₁ + α₂ • w₂ - S • p
            = α₀ • (w₀ - p) + α₁ • (w₁ - p) + α₂ • (w₂ - p) := by
              dsimp only [S]; module
          _ = 0 := hbal
      exact (sub_eq_zero.mp h1).symm
    calc p = S⁻¹ • (S • p) := by rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
      _ = S⁻¹ • (α₀ • w₀ + α₁ • w₁ + α₂ • w₂) := by rw [hsum]
      _ = (α₀ / S) • w₀ + (α₁ / S) • w₁ + (α₂ / S) • w₂ := by
          simp only [smul_add, smul_smul, div_eq_inv_mul, mul_comm S⁻¹]
  have h12 : (α₁ / (α₁ + α₂)) • w₁ + (α₂ / (α₁ + α₂)) • w₂ ∈ K :=
    hK hw₁ hw₂ (div_nonneg hα₁.le (by linarith)) (div_nonneg hα₂.le (by linarith))
      (by field_simp [(show (0 : ℝ) < α₁ + α₂ by linarith).ne'])
  have hfull := hK hw₀ h12 (div_nonneg hα₀.le hS.le)
    (div_nonneg (show 0 ≤ α₁ + α₂ by linarith) hS.le)
    (by dsimp only [S]; field_simp [hS.ne']; ring)
  have hmatch : (α₀ / S) • w₀ + ((α₁ + α₂) / S) •
      ((α₁ / (α₁ + α₂)) • w₁ + (α₂ / (α₁ + α₂)) • w₂) = p := by
    rw [hp_eq, smul_add, smul_smul, smul_smul, add_assoc]
    congr 1; congr 1
    · congr 1; field_simp [(show (0 : ℝ) < α₁ + α₂ by linarith).ne', hS.ne']
    · congr 1; field_simp [(show (0 : ℝ) < α₁ + α₂ by linarith).ne', hS.ne']
  rwa [hmatch] at hfull

/-- Row height `yRow n i = 1 - √(1 - i / n)` for equal-area trapezoid tiling of `stdTriangle`. -/
private noncomputable def triYRow (n i : ℕ) : ℝ :=
  1 - Real.sqrt (max 0 (1 - (i : ℝ) / (n : ℝ)))

private theorem triYRow_mem_Icc {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    triYRow n i ∈ Icc (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : (i : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hi)
  have h1 : 0 ≤ 1 - (i : ℝ) / n := sub_nonneg.mpr hle
  have h2 : 1 - (i : ℝ) / n ≤ 1 := by linarith [show 0 ≤ (i : ℝ) / n by positivity]
  dsimp only [triYRow]
  rw [max_eq_right h1]
  have hsq_le : Real.sqrt (1 - (i : ℝ) / n) ≤ 1 := Real.sqrt_le_one.mpr h2
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - (i : ℝ) / n)]⟩

private theorem one_sub_triYRow_sq {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (1 - triYRow n i) ^ 2 = 1 - (i : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : 0 ≤ 1 - (i : ℝ) / n := sub_nonneg.mpr ((div_le_one hnR).mpr (by exact_mod_cast hi))
  dsimp only [triYRow]
  rw [sub_sub_cancel, max_eq_right h1, Real.sq_sqrt h1]

private theorem triYRow_mono {n i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    triYRow n i₁ ≤ triYRow n i₂ := by
  dsimp only [triYRow]
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hdiv : (i₁ : ℝ) / n ≤ (i₂ : ℝ) / n := div_le_div_of_nonneg_right (by exact_mod_cast h) hnR
  have hsq : Real.sqrt (max 0 (1 - (i₂ : ℝ) / n)) ≤ Real.sqrt (max 0 (1 - (i₁ : ℝ) / n)) :=
    Real.sqrt_le_sqrt (max_le_max_left 0 (by linarith))
  linarith

/-- Equal-area trapezoid cell `(j, i)` in `stdTriangle` viewed from vertex `v₂ = (0, 1)`. -/
private noncomputable def trapCell (n : ℕ) (j i : Fin n) : Set Plane :=
  {p : Plane | p 1 ∈ Icc (triYRow n i.1) (triYRow n (i.1 + 1)) ∧
    ((j.1 : ℝ) / n) * (1 - p 1) ≤ p 0 ∧ p 0 ≤ (((j.1 : ℝ) + 1) / n) * (1 - p 1)}

private noncomputable def triLeftTrap (n : ℕ) (j i : Fin n) : Set Plane :=
  {p : Plane | p 1 ∈ Icc (0 : ℝ) (triYRow n i.1) ∧
    0 * (1 - p 1) ≤ p 0 ∧ p 0 ≤ ((j.1 : ℝ) / n) * (1 - p 1)}

private noncomputable def triRightTrap (n : ℕ) (j i : Fin n) : Set Plane :=
  {p : Plane | p 1 ∈ Icc (0 : ℝ) (triYRow n i.1) ∧
    (((j.1 : ℝ) + 1) / n) * (1 - p 1) ≤ p 0 ∧ p 0 ≤ 1 * (1 - p 1)}

private def triIsInt (n : ℕ) (j i : Fin n) : Prop :=
  1 ≤ j.1 ∧ j.1 + 1 < n ∧ 1 ≤ i.1

private instance instDecidableTriIsInt (n : ℕ) (j i : Fin n) : Decidable (triIsInt n j i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private noncomputable def triBadEvent (n : ℕ) (j i : Fin n) : Set (Fin n → Plane) :=
  if triIsInt n j i then
    {ω | Set.range ω ∩ triLeftTrap n j i = ∅} ∪ {ω | Set.range ω ∩ triRightTrap n j i = ∅}
  else Set.univ

private theorem measurableSet_trapezoid (a b y₁ y₂ : ℝ) :
    MeasurableSet {p : Plane | p 1 ∈ Icc y₁ y₂ ∧ a * (1 - p 1) ≤ p 0 ∧ p 0 ≤ b * (1 - p 1)} := by
  have h1 : IsClosed {p : Plane | p 1 ∈ Icc y₁ y₂} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)
  have h2 : IsClosed {p : Plane | a * (1 - p 1) ≤ p 0} :=
    isClosed_le (continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 _ 1)))
      (PiLp.continuous_apply 2 _ 0)
  have h3 : IsClosed {p : Plane | p 0 ≤ b * (1 - p 1)} :=
    isClosed_le (PiLp.continuous_apply 2 _ 0)
      (continuous_const.mul (continuous_const.sub (PiLp.continuous_apply 2 _ 1)))
  exact (h1.inter (h2.inter h3)).measurableSet

private theorem trapezoid_subset_stdTriangle {a b y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hy₁ : 0 ≤ y₁) (hy₂ : y₂ ≤ 1) :
    {p : Plane | p 1 ∈ Icc y₁ y₂ ∧ a * (1 - p 1) ≤ p 0 ∧ p 0 ≤ b * (1 - p 1)} ⊆ stdTriangle := by
  intro p hp
  rw [mem_stdTriangle_iff]
  have h1y : 0 ≤ 1 - p 1 := by linarith [hp.1.2]
  exact ⟨le_trans (mul_nonneg ha h1y) hp.2.1, hy₁.trans hp.1.1, by nlinarith [hp.2.2]⟩

private theorem measurableSet_triBadEvent (n : ℕ) (j i : Fin n) :
    MeasurableSet (triBadEvent n j i) := by
  have havoid : ∀ A : Set Plane, MeasurableSet A →
      MeasurableSet {ω : Fin n → Plane | Set.range ω ∩ A = ∅} := by
    intro A hA
    have : {ω : Fin n → Plane | Set.range ω ∩ A = ∅} = Set.univ.pi (fun _ : Fin n ↦ Aᶜ) := by
      ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
    rw [this]; exact MeasurableSet.univ_pi fun _ ↦ hA.compl
  dsimp only [triBadEvent]
  split_ifs
  · exact (havoid _ (measurableSet_trapezoid _ _ _ _)).union
      (havoid _ (measurableSet_trapezoid _ _ _ _))
  · exact MeasurableSet.univ

private theorem sum_triBadEvent_prob_le {n : ℕ} (hn3 : 3 ≤ n) :
    ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure stdTriangle n).real (triBadEvent n j i) ≤
      7 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
  have hn : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hvol0 : volume stdTriangle ≠ 0 := by
    rw [volume_stdTriangle]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hvoltop : volume stdTriangle ≠ ∞ := by
    rw [volume_stdTriangle]; exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (iidUniformMeasure stdTriangle n) :=
    isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  have hterm : ∀ j i : Fin n,
      (iidUniformMeasure stdTriangle n).real (triBadEvent n j i) ≤
        (if triIsInt n j i then
          Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ))
        else 0) +
        (if j.1 = 0 then (1 : ℝ) else 0) + (if j.1 = n - 1 then (1 : ℝ) else 0) +
        (if i.1 = 0 then (1 : ℝ) else 0) := by
    intro j i
    dsimp only [triBadEvent]
    by_cases h : triIsInt n j i
    · simp only [h, ↓reduceIte]
      have hvolL : volume.real (triLeftTrap n j i) = (j.1 : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) := by
        dsimp only [triLeftTrap]
        rw [Measure.real, volume_trapezoid (by positivity)
          (triYRow_mem_Icc (by omega) i.2.le).1 (triYRow_mem_Icc (by omega) i.2.le).2,
          one_sub_triYRow_sq (by omega) i.2.le]
        have : ((j.1 : ℝ) / n - 0) * ((1 - 0) ^ 2 - (1 - (i.1 : ℝ) / n)) / 2 =
            (j.1 : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) := by field_simp [hnR.ne']; ring
        rw [this, ENNReal.toReal_ofReal (by positivity)]
      have hvolR : volume.real (triRightTrap n j i) =
          ((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) := by
        dsimp only [triRightTrap]
        rw [Measure.real, volume_trapezoid
          ((div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2))
          (triYRow_mem_Icc (by omega) i.2.le).1 (triYRow_mem_Icc (by omega) i.2.le).2,
          one_sub_triYRow_sq (by omega) i.2.le]
        have hcomp : ((n - 1 - j.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (j.1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        have : (1 - ((j.1 : ℝ) + 1) / n) * ((1 - 0) ^ 2 - (1 - (i.1 : ℝ) / n)) / 2 =
            ((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) := by
          rw [hcomp]; field_simp [hnR.ne']; ring
        rw [this, ENNReal.toReal_ofReal (by positivity)]
      have hL_sub : triLeftTrap n j i ⊆ stdTriangle := trapezoid_subset_stdTriangle le_rfl
        ((div_le_one hnR).mpr (by exact_mod_cast j.2.le)) le_rfl
        (triYRow_mem_Icc (by omega) i.2.le).2
      have hR_sub : triRightTrap n j i ⊆ stdTriangle := trapezoid_subset_stdTriangle (by positivity)
        le_rfl le_rfl (triYRow_mem_Icc (by omega) i.2.le).2
      have hL_meas : MeasurableSet (triLeftTrap n j i) := measurableSet_trapezoid _ _ _ _
      have hR_meas : MeasurableSet (triRightTrap n j i) := measurableSet_trapezoid _ _ _ _
      have hPL : (iidUniformMeasure stdTriangle n).real {ω | Set.range ω ∩ triLeftTrap n j i = ∅} ≤
          Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) := by
        rw [prob_avoid_subset measurableSet_stdTriangle hvol0 hvoltop hL_meas hL_sub n,
          hvolL, volume_real_stdTriangle]
        have hrat : (j.1 : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) / (1 / 2) =
            (j.1 : ℝ) * (i.1 : ℝ) / (n : ℝ) ^ 2 := by field_simp [hnR.ne']
        rw [hrat]
        have hle1 : (j.1 : ℝ) * (i.1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hj : (j.1 : ℝ) ≤ n := by exact_mod_cast j.2.le
          have hi : (i.1 : ℝ) ≤ n := by exact_mod_cast i.2.le
          nlinarith
        have h1 := one_sub_pow_le_exp_neg hle1 n
        convert h1 using 2; field_simp [hnR.ne']
      have hPR : (iidUniformMeasure stdTriangle n).real {ω | Set.range ω ∩ triRightTrap n j i = ∅} ≤
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ)) := by
        rw [prob_avoid_subset measurableSet_stdTriangle hvol0 hvoltop hR_meas hR_sub n,
          hvolR, volume_real_stdTriangle]
        have hrat : ((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ) / (2 * (n : ℝ) ^ 2) / (1 / 2) =
            ((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ) / (n : ℝ) ^ 2 := by field_simp [hnR.ne']
        rw [hrat]
        have hle1 : ((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hj : ((n - 1 - j.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - j.1 ≤ n)
          have hi : (i.1 : ℝ) ≤ n := by exact_mod_cast i.2.le
          nlinarith
        have h1 := one_sub_pow_le_exp_neg hle1 n
        convert h1 using 2; field_simp [hnR.ne']
      have hu := measureReal_union_le (μ := iidUniformMeasure stdTriangle n)
        {ω | Set.range ω ∩ triLeftTrap n j i = ∅} {ω | Set.range ω ∩ triRightTrap n j i = ∅}
      have hb1 : (0 : ℝ) ≤ if j.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
      have hb2 : (0 : ℝ) ≤ if j.1 = n - 1 then 1 else 0 := by split_ifs <;> norm_num
      have hb3 : (0 : ℝ) ≤ if i.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · simp only [h, ↓reduceIte, zero_add, Measure.real, measure_univ, ENNReal.toReal_one]
      have hbd : j.1 = 0 ∨ j.1 = n - 1 ∨ i.1 = 0 := by dsimp only [triIsInt] at h; omega
      split_ifs <;> (try omega) <;> linarith
  let g0 : ℕ → ℕ → ℝ := fun a b ↦ Real.exp (-((a : ℝ) * (b : ℝ)) / (n : ℝ))
  have hg0_le : ∑ j : Fin n, ∑ i : Fin n, (if triIsInt n j i then g0 j.1 i.1 else 0) ≤
      (n : ℝ) * (Real.log (n : ℝ) + 2) := by
    have hfin : ∑ j : Fin n, ∑ i : Fin n, (if triIsInt n j i then g0 j.1 i.1 else 0) =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
          (if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i then g0 j i else 0) := by
      have hpt : ∀ j i : Fin n, (if triIsInt n j i then g0 j.1 i.1 else 0) =
          if 1 ≤ j.1 ∧ j.1 + 1 < n ∧ 1 ≤ i.1 then g0 j.1 i.1 else 0 := fun j i ↦ by
        by_cases h1 : triIsInt n j i
        · have h2 : 1 ≤ j.1 ∧ j.1 + 1 < n ∧ 1 ≤ i.1 := h1
          simp only [h1, h2.1, h2.2.1, h2.2.2, and_self, ↓reduceIte]
        · have h2 : ¬ (1 ≤ j.1 ∧ j.1 + 1 < n ∧ 1 ≤ i.1) := h1
          simp only [h1, h2, ↓reduceIte]
      simp_rw [hpt]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : Fin n,
        if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i.1 then g0 j i.1 else 0)]
      refine Finset.sum_congr rfl fun j _ ↦
        Fin.sum_univ_eq_sum_range (fun i ↦ if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i then g0 j i else 0) n
    rw [hfin]
    calc ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
          (if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i then g0 j i else 0)
        ≤ ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico 1 n, g0 j i := by
          have h1 : ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
              (if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i then g0 j i else 0) ≤
              ∑ j ∈ Finset.range n, (if 1 ≤ j then ∑ i ∈ Finset.Ico 1 n, g0 j i else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj1 : 1 ≤ j
            · simp only [hj1, true_and, ↓reduceIte]
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
                (fun i _ _ ↦ (Real.exp_pos _).le)
              rw [Finset.mem_filter, Finset.mem_range] at hi
              exact Finset.mem_Ico.mpr ⟨hi.2.2, hi.1⟩
            · simp only [hj1, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
          refine h1.trans_eq ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
      _ ≤ (n : ℝ) * (Real.log (n : ℝ) + 2) := sum_exp_grid_bound hn
  have hsym : ∑ j : Fin n, ∑ i : Fin n, (if triIsInt n j i then g0 (n - 1 - j.1) i.1 else 0) =
      ∑ j : Fin n, ∑ i : Fin n, (if triIsInt n j i then g0 j.1 i.1 else 0) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hrev : (Fin.revPerm j).1 = n - 1 - j.1 := by
      change j.rev.1 = n - 1 - j.1; rw [Fin.val_rev]; omega
    have hiff : triIsInt n (Fin.revPerm j) i ↔ triIsInt n j i := by
      dsimp only [triIsInt]; rw [hrev]; omega
    simp only [hrev, hiff]
  have hbd_j0 : ∑ j : Fin n, ∑ _i : Fin n, (if j.1 = 0 then (1 : ℝ) else 0) = (n : ℝ) := by
    have h1 : ∀ j : Fin n, ∑ _i : Fin n, (if j.1 = 0 then (1 : ℝ) else 0) =
        if j = ⟨0, by omega⟩ then (n : ℝ) else 0 := by
      intro j; by_cases hj : j.1 = 0
      · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj; simp [hj']
      · simp [hj, show j ≠ ⟨0, by omega⟩ from fun h ↦ hj (congrArg Fin.val h)]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbd_jn : ∑ j : Fin n, ∑ _i : Fin n, (if j.1 = n - 1 then (1 : ℝ) else 0) = (n : ℝ) := by
    have h1 : ∀ j : Fin n, ∑ _i : Fin n, (if j.1 = n - 1 then (1 : ℝ) else 0) =
        if j = ⟨n - 1, by omega⟩ then (n : ℝ) else 0 := by
      intro j; by_cases hj : j.1 = n - 1
      · have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj; simp [hj']
      · simp [hj, show j ≠ ⟨n - 1, by omega⟩ from fun h ↦ hj (congrArg Fin.val h)]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbd_i0 : ∑ _j : Fin n, ∑ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) = (n : ℝ) := by
    have h1 : ∑ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) = (1 : ℝ) := by
      have : ∀ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) =
          if i = ⟨0, by omega⟩ then (1 : ℝ) else 0 := by
        intro i; by_cases hi : i.1 = 0
        · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi; simp [hi']
        · simp [hi, show i ≠ ⟨0, by omega⟩ from fun h ↦ hi (congrArg Fin.val h)]
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [h1]
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm j i
  simp only [Finset.sum_add_distrib] at hsum_le
  have h2 : ∑ j : Fin n, ∑ i : Fin n,
      (if triIsInt n j i then g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 else 0) =
      2 * ∑ j : Fin n, ∑ i : Fin n, (if triIsInt n j i then g0 j.1 i.1 else 0) := by
    have hpt : ∀ j i : Fin n,
        (if triIsInt n j i then g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 else 0) =
        (if triIsInt n j i then g0 j.1 i.1 else 0) +
        (if triIsInt n j i then g0 (n - 1 - j.1) i.1 else 0) := by intro j i; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]; linarith
  have h2' : ∑ j : Fin n, ∑ i : Fin n,
      (if triIsInt n j i then
        Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
        Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ))
      else 0) ≤ 2 * ((n : ℝ) * (Real.log (n : ℝ) + 2)) := by
    change ∑ j : Fin n, ∑ i : Fin n,
      (if triIsInt n j i then g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 else 0) ≤ _
    rw [h2]; linarith
  have h7 : 2 * ((n : ℝ) * (Real.log (n : ℝ) + 2)) + 3 * (n : ℝ) ≤
      7 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
    nlinarith
  linarith [hsum_le, h2', hbd_j0, hbd_jn, hbd_i0, h7]

/-- Expected area lower bound for `n` i.i.d. uniform points in `stdTriangle`:
`E[Area(CH(N))] ≥ (1 - 21 * (log n + 1) / n) * Area(stdTriangle)` for `n ≥ 1`. -/
theorem expectedConvexHullArea_stdTriangle_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 - 21 * (Real.log (n : ℝ) + 1) / (n : ℝ)) * volume.real stdTriangle ≤
      expectedConvexHullArea stdTriangle n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hvol0 : volume stdTriangle ≠ 0 := by
    rw [volume_stdTriangle]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hvoltop : volume stdTriangle ≠ ∞ := by
    rw [volume_stdTriangle]; exact ENNReal.ofReal_ne_top
  by_cases hn3 : n < 3
  · have hle0 : (1 - 21 * (Real.log (n : ℝ) + 1) / (n : ℝ)) * volume.real stdTriangle ≤ 0 := by
      have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      have hge1 : 1 ≤ 21 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by
        rw [one_le_div hnR]; linarith
      rw [volume_real_stdTriangle]; nlinarith
    have hnn : 0 ≤ expectedConvexHullArea stdTriangle n := by
      rw [expectedConvexHullArea_eq]; exact integral_nonneg fun _ ↦ measureReal_nonneg
    exact hle0.trans hnn
  have hn3 : 3 ≤ n := by omega
  have hprob : IsProbabilityMeasure (iidUniformMeasure stdTriangle n) :=
    isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  have hE_meas : ∀ j i : Fin n, MeasurableSet (triBadEvent n j i) := measurableSet_triBadEvent n
  have hcell_area : ∀ j i : Fin n, volume.real (trapCell n j i) = 1 / (2 * (n : ℝ) ^ 2) := by
    intro j i
    dsimp only [trapCell]
    rw [Measure.real, volume_trapezoid (div_le_div_of_nonneg_right (by linarith) hnR.le)
      (triYRow_mono (Nat.le_succ _))
      (triYRow_mem_Icc (by omega) (Nat.succ_le_of_lt i.2)).2,
      one_sub_triYRow_sq (by omega) i.2.le, one_sub_triYRow_sq (by omega) (Nat.succ_le_of_lt i.2)]
    have hval : (((j.1 : ℝ) + 1) / n - (j.1 : ℝ) / n) *
        (1 - (i.1 : ℝ) / n - (1 - ((i.1 + 1 : ℕ) : ℝ) / n)) / 2 = 1 / (2 * (n : ℝ) ^ 2) := by
      push_cast; field_simp [hnR.ne']; ring
    rw [hval, ENNReal.toReal_ofReal (by positivity)]
  have hcell_sub : ∀ j i : Fin n, trapCell n j i ⊆ stdTriangle := fun j i ↦
    trapezoid_subset_stdTriangle (by positivity)
      ((div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2))
      (triYRow_mem_Icc (by omega) i.2.le).1
      (triYRow_mem_Icc (by omega) (Nat.succ_le_of_lt i.2)).2
  -- Cover `stdTriangle \ {p | p 1 = 1}` by the `n × n` trapezoid cells
  have hcover_cells : ∀ p ∈ stdTriangle, p 1 < 1 →
      ∃ j i : Fin n, p ∈ trapCell n j i := by
    intro p hp hp1
    rw [mem_stdTriangle_iff] at hp
    have h1y_pos : 0 < 1 - p 1 := sub_pos.mpr hp1
    let s : ℝ := 1 - (1 - p 1) ^ 2
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hp.2.1], by nlinarith⟩
    let u : ℝ := p 0 / (1 - p 1)
    have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hp.1 h1y_pos.le, (div_le_one h1y_pos).mpr (by linarith)⟩
    have hbin : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
        ∃ k : Fin n, x ∈ Icc ((k.1 : ℝ) / n) (((k.1 : ℝ) + 1) / n) := by
      intro x hx
      let k : ℕ := min (Nat.floor ((n : ℝ) * x)) (n - 1)
      have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) zero_lt_one)
      refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hnR]
        have hle : (k : ℝ) ≤ (Nat.floor ((n : ℝ) * x) : ℝ) := by exact_mod_cast min_le_left _ _
        exact (hle.trans (Nat.floor_le (mul_nonneg hnR.le hx.1))).trans (by ring_nf; rfl)
      · rw [le_div_iff₀ hnR]
        change x * (n : ℝ) ≤ (k : ℝ) + 1
        dsimp only [k]
        by_cases hfl : Nat.floor ((n : ℝ) * x) < n - 1
        · rw [min_eq_left hfl.le]; linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
        · rw [min_eq_right (by omega), Nat.cast_sub (by omega)]
          simp only [Nat.cast_one]; nlinarith [hx.2]
    obtain ⟨j, hj⟩ := hbin u hu_mem
    obtain ⟨i, hi⟩ := hbin s hs_mem
    refine ⟨j, i, ⟨?_, ?_⟩, ?_, ?_⟩
    · have hsq1 : (1 - p 1) ^ 2 ≤ (1 - triYRow n i.1) ^ 2 := by
        rw [one_sub_triYRow_sq (by omega) i.2.le]; linarith [hi.1]
      have hy_le1 : triYRow n i.1 ≤ 1 := (triYRow_mem_Icc (by omega) i.2.le).2
      nlinarith [h1y_pos]
    · have hsq2 : (1 - triYRow n (i.1 + 1)) ^ 2 ≤ (1 - p 1) ^ 2 := by
        rw [one_sub_triYRow_sq (by omega) (Nat.succ_le_of_lt i.2)]
        push_cast; linarith [hi.2]
      have hy_le1 : triYRow n (i.1 + 1) ≤ 1 :=
        (triYRow_mem_Icc (by omega) (Nat.succ_le_of_lt i.2)).2
      nlinarith [h1y_pos]
    · exact (le_div_iff₀ h1y_pos).mp hj.1
    · exact (div_le_iff₀ h1y_pos).mp hj.2
  -- Bad set for vertex v₂ = (0, 1)
  classical
  let E : Fin n → Fin n → Set (Fin n → Plane) := triBadEvent n
  let BadV2 : (Fin n → Plane) → Set Plane := fun ω ↦
    ⋃ j : Fin n, ⋃ i : Fin n, if ω ∈ E j i then trapCell n j i else ∅
  -- If `p ∈ interior stdTriangle` and `p ∉ BadV2 ω`, then `CH(range ω)` hits the ray from `v₂`
  -- through `p` beyond `p`.
  have hray_v2 : ∀ (ω : Fin n → Plane) (p : Plane),
      0 < p 0 → 0 < p 1 → p 0 + p 1 < 1 → p ∉ BadV2 ω →
      ∃ w ∈ convexHull ℝ (Set.range ω), ∃ t : ℝ, 0 ≤ t ∧
        w - p = t • (p - EuclideanGeometry.planarPoint 0 1) := by
    intro ω p hp0 hp1 hp01 hpBad
    have hpT : p ∈ stdTriangle := ⟨hp0.le, hp1.le, hp01.le⟩
    obtain ⟨j, i, hpcell⟩ := hcover_cells p hpT (by linarith)
    have hωnotE : ω ∉ E j i := by
      intro hmem
      apply hpBad
      refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, ?_⟩⟩
      simp only [hmem, ↓reduceIte]; exact hpcell
    dsimp only [E, triBadEvent] at hωnotE
    have hint : triIsInt n j i := by
      by_contra hnot; simp [hnot] at hωnotE
    simp only [hint, ↓reduceIte, mem_union, mem_ofPred_eq, not_or] at hωnotE
    obtain ⟨aL, haLS, haL⟩ := Set.nonempty_iff_ne_empty.mpr hωnotE.1
    obtain ⟨aR, haRS, haR⟩ := Set.nonempty_iff_ne_empty.mpr hωnotE.2
    have h1p : 0 < 1 - p 1 := by linarith
    have h1L : 0 ≤ 1 - aL 1 := by linarith [(triYRow_mem_Icc (by omega) i.2.le).2, haL.1.2]
    have h1R : 0 ≤ 1 - aR 1 := by linarith [(triYRow_mem_Icc (by omega) i.2.le).2, haR.1.2]
    let L : Plane → ℝ := fun q ↦ q 0 * (1 - p 1) - p 0 * (1 - q 1)
    have hLL : L aL ≤ 0 := by
      dsimp only [L]
      have h1 : aL 0 * (1 - p 1) ≤ ((j.1 : ℝ) / n) * (1 - aL 1) * (1 - p 1) :=
        mul_le_mul_of_nonneg_right haL.2.2 h1p.le
      have h2 : ((j.1 : ℝ) / n) * (1 - p 1) * (1 - aL 1) ≤ p 0 * (1 - aL 1) :=
        mul_le_mul_of_nonneg_right hpcell.2.1 h1L
      nlinarith
    have hLR : 0 ≤ L aR := by
      dsimp only [L]
      have h1 : (((j.1 : ℝ) + 1) / n) * (1 - aR 1) * (1 - p 1) ≤ aR 0 * (1 - p 1) :=
        mul_le_mul_of_nonneg_right haR.2.1 h1p.le
      have h2 : p 0 * (1 - aR 1) ≤ (((j.1 : ℝ) + 1) / n) * (1 - p 1) * (1 - aR 1) :=
        mul_le_mul_of_nonneg_right hpcell.2.2 h1R
      nlinarith
    have hmk_ray : ∀ w : Plane, w ∈ convexHull ℝ (Set.range ω) → L w = 0 → w 1 ≤ p 1 →
        ∃ t : ℝ, 0 ≤ t ∧ w - p = t • (p - EuclideanGeometry.planarPoint 0 1) := by
      intro w _ hLw hwy
      refine ⟨(p 1 - w 1) / (1 - p 1), div_nonneg (sub_nonneg.mpr hwy) h1p.le, ?_⟩
      ext k; fin_cases k
      · change (w - p) 0 = (((p 1 - w 1) / (1 - p 1)) • (p - EuclideanGeometry.planarPoint 0 1)) 0
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanGeometry.planarPoint_apply_zero, sub_zero]
        dsimp only [L] at hLw
        field_simp [h1p.ne']; linarith
      · change (w - p) 1 = (((p 1 - w 1) / (1 - p 1)) • (p - EuclideanGeometry.planarPoint 0 1)) 1
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanGeometry.planarPoint_apply_one]
        field_simp [h1p.ne']; ring
    by_cases hd : L aR - L aL = 0
    · have hL0 : L aL = 0 := by linarith
      exact ⟨aL, subset_convexHull ℝ _ haLS,
        hmk_ray aL (subset_convexHull ℝ _ haLS) hL0 (haL.1.2.trans hpcell.1.1)⟩
    · have hd_pos : 0 < L aR - L aL := lt_of_le_of_ne (by linarith) (Ne.symm hd)
      let s : ℝ := -L aL / (L aR - L aL)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hd_pos.le
      have hs1 : s ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      let w : Plane := (1 - s) • aL + s • aR
      have hw_mem : w ∈ convexHull ℝ (Set.range ω) :=
        convex_convexHull ℝ _ (subset_convexHull ℝ _ haLS) (subset_convexHull ℝ _ haRS)
          (by linarith) hs0 (by ring)
      have hLw : L w = 0 := by
        have hlin : L w = (1 - s) * L aL + s * L aR := by
          dsimp only [L, w]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hlin]; dsimp only [s]; field_simp [hd_pos.ne']; ring
      have hwy : w 1 ≤ p 1 := by
        simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [haL.1.2, haR.1.2, hpcell.1.1, hs0, hs1]
      exact ⟨w, hw_mem, hmk_ray w hw_mem hLw hwy⟩
  -- For any `ω` with `range ω ⊆ stdTriangle`, bound `volume.real (stdTriangle \ CH(range ω))`
  -- by `BadV2 ω + BadV2 (triCycle ∘ ω) + BadV2 (triCycle ∘ triCycle ∘ ω)`.
  have hopen_diff_zero : volume (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧
    p 0 + p 1 < 1}) = 0 := by
    have hsub : stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} ⊆
        {p : Plane | p 0 = 0} ∪ {p : Plane | p 1 = 0} ∪
          (triCycle ⁻¹' {p : Plane | p 1 = 0}) := by
      intro p ⟨hpT, hpnot⟩
      rw [mem_stdTriangle_iff] at hpT
      by_cases h0 : p 0 = 0
      · exact Or.inl (Or.inl h0)
      by_cases h1 : p 1 = 0
      · exact Or.inl (Or.inr h1)
      right
      change (EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1)) 1 = 0
      rw [EuclideanGeometry.planarPoint_apply_one]
      have h0' : 0 < p 0 := lt_of_le_of_ne hpT.1 (Ne.symm h0)
      have h1' : 0 < p 1 := lt_of_le_of_ne hpT.2.1 (Ne.symm h1)
      have h2' : ¬ p 0 + p 1 < 1 := fun hlt ↦ hpnot ⟨h0', h1', hlt⟩
      linarith [hpT.2.2]
    refine measure_mono_null hsub ?_
    have h3 : volume (triCycle ⁻¹' {p : Plane | p 1 = 0}) = 0 := by
      have hm : MeasurableSet {p : Plane | p 1 = 0} :=
        (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet
      rw [measurePreserving_triCycle_volume.measure_preimage hm.nullMeasurableSet]
      exact EuclideanGeometry.volume_horizontal_line 0
    exact measure_union_null (measure_union_null (EuclideanGeometry.volume_vertical_line 0)
      (EuclideanGeometry.volume_horizontal_line 0)) h3
  have hBadV2_le : ∀ ω : Fin n → Plane,
      volume.real (BadV2 ω) ≤
        ∑ j : Fin n, ∑ i : Fin n,
          (1 / (2 * (n : ℝ) ^ 2)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    classical
    calc volume.real (BadV2 ω)
        ≤ ∑ j : Fin n, volume.real (⋃ i : Fin n, if ω ∈ E j i then trapCell n j i else ∅) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, volume.real (if ω ∈ E j i then trapCell n j i else ∅) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _
      _ = ∑ j : Fin n, ∑ i : Fin n,
            (1 / (2 * (n : ℝ) ^ 2)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : ω ∈ E j i
          · simp only [h, ↓reduceIte, Set.indicator_of_mem h, mul_one, hcell_area j i]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem h, mul_zero, measureReal_empty]
  have hBadV2_sub : ∀ ω : Fin n → Plane, BadV2 ω ⊆ stdTriangle := by
    intro ω p hp
    simp only [BadV2, mem_iUnion] at hp
    obtain ⟨j, i, hp'⟩ := hp
    by_cases h : ω ∈ E j i
    · simp only [h, ↓reduceIte] at hp'; exact hcell_sub j i hp'
    · simp only [h, ↓reduceIte] at hp'; exact False.elim hp'
  have hBadV2_meas : ∀ ω : Fin n → Plane, MeasurableSet (BadV2 ω) := fun ω ↦
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun i ↦ by
      by_cases h : ω ∈ E j i
      · simp only [h, ↓reduceIte]; exact measurableSet_trapezoid _ _ _ _
      · simp only [h, ↓reduceIte]; exact MeasurableSet.empty
  let T1 : (Fin n → Plane) → (Fin n → Plane) := fun ω k ↦ triCycle (ω k)
  let T2 : (Fin n → Plane) → (Fin n → Plane) := fun ω k ↦ triCycle (triCycle (ω k))
  have hmiss_pt : ∀ ω : Fin n → Plane, Set.range ω ⊆ stdTriangle →
      volume.real stdTriangle - volume.real (convexHull ℝ (Set.range ω)) ≤
        volume.real (BadV2 ω) + volume.real (BadV2 (T1 ω)) + volume.real (BadV2 (T2 ω)) := by
    intro ω hω
    have hK_sub : convexHull ℝ (Set.range ω) ⊆ stdTriangle := convexHull_min hω convex_stdTriangle
    have hK_meas : MeasurableSet (convexHull ℝ (Set.range ω)) :=
      (isClosed_graph_convexHull 2 n).measurableSet.preimage
        (measurable_const.prodMk measurable_id)
    rw [← measureReal_sdiff (μ := volume) hK_sub hK_meas hvoltop]
    let B : Set Plane :=
      (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) ∪
      BadV2 ω ∪ (triCycle ⁻¹' BadV2 (T1 ω)) ∪ ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω))
    have hcov : stdTriangle \ convexHull ℝ (Set.range ω) ⊆ B := by
      intro p ⟨hpT, hpK⟩
      by_cases hpint : 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1
      · by_cases h0 : p ∈ BadV2 ω
        · exact Or.inl (Or.inl (Or.inr h0))
        by_cases h1 : triCycle p ∈ BadV2 (T1 ω)
        · exact Or.inl (Or.inr h1)
        by_cases h2 : triCycle (triCycle p) ∈ BadV2 (T2 ω)
        · exact Or.inr h2
        exfalso; apply hpK
        obtain ⟨w₂, hw₂, t₂, ht₂, hray₂⟩ := hray_v2 ω p hpint.1 hpint.2.1 hpint.2.2 h0
        have hp1_int : 0 < (triCycle p) 0 ∧ 0 < (triCycle p) 1 ∧
            (triCycle p) 0 + (triCycle p) 1 < 1 := by
          change 0 < EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1) 0 ∧
            0 < EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1) 1 ∧
            EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1) 0 +
              EuclideanGeometry.planarPoint (p 1) (1 - p 0 - p 1) 1 < 1
          simp only [EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          exact ⟨hpint.2.1, by linarith, by linarith⟩
        obtain ⟨w₀', hw₀', t₀, ht₀, hray₀'⟩ :=
          hray_v2 (T1 ω) (triCycle p) hp1_int.1 hp1_int.2.1 hp1_int.2.2 h1
        have hw₀'_img : w₀' ∈ triCycle '' convexHull ℝ (Set.range ω) := by
          change w₀' ∈ triCycle.toAffineMap '' convexHull ℝ (Set.range ω)
          rw [AffineMap.image_convexHull triCycle.toAffineMap]
          convert hw₀' using 2; ext x; simp [T1]
        obtain ⟨w₀, hw₀, rfl⟩ := hw₀'_img
        have hray₀ : w₀ - p = t₀ • (p - (0 : Plane)) := by
          have hv0 : triCycle 0 = EuclideanGeometry.planarPoint 0 1 := by
            ext k; fin_cases k <;>
              simp [triCycle, EuclideanGeometry.planarPoint_apply_zero,
                EuclideanGeometry.planarPoint_apply_one]
          rw [← hv0] at hray₀'
          change triCycle.toAffineMap w₀ -ᵥ triCycle.toAffineMap p =
            t₀ • (triCycle.toAffineMap p -ᵥ triCycle.toAffineMap (0 : Plane)) at hray₀'
          rw [← triCycle.toAffineMap.linear_apply_vsub,
            ← triCycle.toAffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub,
            ← map_smul] at hray₀'
          exact triCycle.linear.injective hray₀'
        have hp2_int : 0 < (triCycle (triCycle p)) 0 ∧ 0 < (triCycle (triCycle p)) 1 ∧
            (triCycle (triCycle p)) 0 + (triCycle (triCycle p)) 1 < 1 := by
          change 0 < EuclideanGeometry.planarPoint (triCycle p 1)
              (1 - triCycle p 0 - triCycle p 1) 0 ∧
            0 < EuclideanGeometry.planarPoint (triCycle p 1)
              (1 - triCycle p 0 - triCycle p 1) 1 ∧
            EuclideanGeometry.planarPoint (triCycle p 1) (1 - triCycle p 0 - triCycle p 1) 0 +
              EuclideanGeometry.planarPoint (triCycle p 1) (1 - triCycle p 0 - triCycle p 1) 1 < 1
          simp only [EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          exact ⟨hp1_int.2.1, by linarith [hp1_int.2.2], by linarith [hp1_int.1]⟩
        obtain ⟨w₁', hw₁', t₁, ht₁, hray₁'⟩ :=
          hray_v2 (T2 ω) (triCycle (triCycle p)) hp2_int.1 hp2_int.2.1 hp2_int.2.2 h2
        have hw₁'_img : w₁' ∈ (triCycle.trans triCycle) '' convexHull ℝ (Set.range ω) := by
          change w₁' ∈ (triCycle.trans triCycle).toAffineMap '' convexHull ℝ (Set.range ω)
          rw [AffineMap.image_convexHull (triCycle.trans triCycle).toAffineMap]
          convert hw₁' using 2; ext x; simp [T2]
        obtain ⟨w₁, hw₁, rfl⟩ := hw₁'_img
        have hray₁ : w₁ - p = t₁ • (p - EuclideanGeometry.planarPoint 1 0) := by
          have hv1 : (triCycle.trans triCycle) (EuclideanGeometry.planarPoint 1 0) =
              EuclideanGeometry.planarPoint 0 1 := by
            ext k; fin_cases k <;>
              simp [triCycle, EuclideanGeometry.planarPoint_apply_zero,
                EuclideanGeometry.planarPoint_apply_one]
          change (triCycle.trans triCycle).toAffineMap w₁ -ᵥ
              (triCycle.trans triCycle).toAffineMap p =
            t₁ • ((triCycle.trans triCycle).toAffineMap p -ᵥ
              EuclideanGeometry.planarPoint 0 1) at hray₁'
          rw [← hv1] at hray₁'
          change (triCycle.trans triCycle).toAffineMap w₁ -ᵥ
              (triCycle.trans triCycle).toAffineMap p =
            t₁ • ((triCycle.trans triCycle).toAffineMap p -ᵥ
              (triCycle.trans triCycle).toAffineMap (EuclideanGeometry.planarPoint 1 0)) at hray₁'
          rw [← (triCycle.trans triCycle).toAffineMap.linear_apply_vsub,
            ← (triCycle.trans triCycle).toAffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub,
            ← map_smul] at hray₁'
          exact (triCycle.trans triCycle).linear.injective hray₁'
        exact mem_of_three_rays_stdTriangle (convex_convexHull ℝ _) hpint.1 hpint.2.1 hpint.2.2
          hw₀ hw₁ hw₂ ht₀ ht₁ ht₂ hray₀ hray₁ hray₂
      · exact Or.inl (Or.inl (Or.inl ⟨hpT, hpint⟩))
    have hvol_t1 : volume (triCycle ⁻¹' BadV2 (T1 ω)) = volume (BadV2 (T1 ω)) :=
      measurePreserving_triCycle_volume.measure_preimage (hBadV2_meas _).nullMeasurableSet
    have hvol_t2 : volume ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) = volume (BadV2 (T2 ω)) :=
      (measurePreserving_triCycle_volume.comp measurePreserving_triCycle_volume).measure_preimage
        (hBadV2_meas _).nullMeasurableSet
    have hB_ne_top : volume B ≠ ∞ := by
      have h1 : volume (BadV2 ω) ≠ ∞ :=
        ne_top_of_le_ne_top hvoltop (measure_mono (hBadV2_sub _))
      have h2 : volume (BadV2 (T1 ω)) ≠ ∞ :=
        ne_top_of_le_ne_top hvoltop (measure_mono (hBadV2_sub _))
      have h3 : volume (BadV2 (T2 ω)) ≠ ∞ :=
        ne_top_of_le_ne_top hvoltop (measure_mono (hBadV2_sub _))
      have hle : volume B ≤
          volume (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) +
          volume (BadV2 ω) + volume (triCycle ⁻¹' BadV2 (T1 ω)) +
          volume ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) := by
        calc volume B
            ≤ volume ((stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) ∪ BadV2 ω ∪
                (triCycle ⁻¹' BadV2 (T1 ω))) +
              volume ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) := measure_union_le _ _
          _ ≤ (volume ((stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) ∪ BadV2 ω) +
                volume (triCycle ⁻¹' BadV2 (T1 ω))) +
              volume ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) :=
              add_le_add (measure_union_le _ _) le_rfl
          _ ≤ (volume (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) +
                volume (BadV2 ω) + volume (triCycle ⁻¹' BadV2 (T1 ω))) +
              volume ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) :=
              add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      refine ne_top_of_le_ne_top ?_ hle
      rw [hopen_diff_zero, hvol_t1, hvol_t2]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.zero_ne_top, h1⟩, h2⟩, h3⟩
    calc volume.real (stdTriangle \ convexHull ℝ (Set.range ω))
        ≤ volume.real B := measureReal_mono hcov hB_ne_top
      _ ≤ volume.real (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) +
            volume.real (BadV2 ω) + volume.real (triCycle ⁻¹' BadV2 (T1 ω)) +
            volume.real ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω)) := by
          have u1 := measureReal_union_le (μ := volume)
            ((stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) ∪ BadV2 ω ∪
              triCycle ⁻¹' BadV2 (T1 ω)) ((triCycle ∘ triCycle) ⁻¹' BadV2 (T2 ω))
          have u2 := measureReal_union_le (μ := volume)
            ((stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) ∪ BadV2 ω)
            (triCycle ⁻¹' BadV2 (T1 ω))
          have u3 := measureReal_union_le (μ := volume)
            (stdTriangle \ {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) (BadV2 ω)
          linarith
      _ = volume.real (BadV2 ω) + volume.real (BadV2 (T1 ω)) + volume.real (BadV2 (T2 ω)) := by
          simp only [Measure.real, hopen_diff_zero, hvol_t1, hvol_t2, ENNReal.toReal_zero, zero_add]
  -- Measure-preserving of `T1` and `T2` on `iidUniformMeasure stdTriangle n`
  have hmp_u1 : MeasurePreserving triCycle (uniformMeasure stdTriangle)
      (uniformMeasure stdTriangle) := by
    have h := measurePreserving_uniformMeasure_affineEquiv triCycle measurableSet_stdTriangle
    rwa [triCycle_image_stdTriangle] at h
  have hmp_T1 : MeasurePreserving T1 (iidUniformMeasure stdTriangle n)
      (iidUniformMeasure stdTriangle n) := by
    have hprobU := isProbabilityMeasure_uniformMeasure hvol0 hvoltop
    have hT1_meas : Measurable T1 :=
      measurable_pi_iff.mpr fun k ↦
        triCycle.continuous_of_finiteDimensional.measurable.comp (measurable_pi_apply k)
    refine ⟨hT1_meas, ?_⟩
    symm
    rw [iidUniformMeasure_eq_pi]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hT1_meas (MeasurableSet.univ_pi hs)]
    have hpre : T1 ⁻¹' Set.univ.pi s = Set.univ.pi (fun k ↦ triCycle ⁻¹' s k) := by
      ext ω; simp [T1, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun k _ ↦ hmp_u1.measure_preimage (hs k).nullMeasurableSet
  have hmp_T2 : MeasurePreserving T2 (iidUniformMeasure stdTriangle n)
      (iidUniformMeasure stdTriangle n) := hmp_T1.comp hmp_T1
  -- Integrate the upper bound via the indicator sum
  let G : (Fin n → Plane) → ℝ := fun ω ↦
    ∑ j : Fin n, ∑ i : Fin n,
      (1 / (2 * (n : ℝ) ^ 2)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω
  have hint_E : ∀ j i, Integrable (fun ω : Fin n → Plane ↦
      (1 / (2 * (n : ℝ) ^ 2)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure stdTriangle n) := fun j i ↦
    (Integrable.indicator (integrable_const (1 : ℝ)) (hE_meas j i)).const_mul _
  have hint_G : Integrable G (iidUniformMeasure stdTriangle n) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i
  have hG_comp1 : Integrable (fun ω ↦ G (T1 ω)) (iidUniformMeasure stdTriangle n) := by
    refine Integrable.of_bound (hint_G.aestronglyMeasurable.comp_measurePreserving hmp_T1)
      ((n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    calc G (T1 ω) ≤ ∑ _j : Fin n, ∑ _i : Fin n, (1 / (2 * (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
            have hle1 : Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) (T1 ω) ≤ 1 := by
              by_cases h : T1 ω ∈ E j i <;> simp [h]
            have hnn : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
            nlinarith
      _ = (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hG_comp2 : Integrable (fun ω ↦ G (T2 ω)) (iidUniformMeasure stdTriangle n) := by
    refine Integrable.of_bound (hint_G.aestronglyMeasurable.comp_measurePreserving hmp_T2)
      ((n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    calc G (T2 ω) ≤ ∑ _j : Fin n, ∑ _i : Fin n, (1 / (2 * (n : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ by
            have hle1 : Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) (T2 ω) ≤ 1 := by
              by_cases h : T2 ω ∈ E j i <;> simp [h]
            have hnn : 0 ≤ 1 / (2 * (n : ℝ) ^ 2) := by positivity
            nlinarith
      _ = (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hint_area := integrable_volume_real_convexHull measurableSet_stdTriangle convex_stdTriangle
    hvol0 hvoltop n
  have hint_le : volume.real stdTriangle - expectedConvexHullArea stdTriangle n ≤
      3 * ∫ ω, G ω ∂(iidUniformMeasure stdTriangle n) := by
    have hpt_G : ∀ ω : Fin n → Plane, Set.range ω ⊆ stdTriangle →
        volume.real stdTriangle - volume.real (convexHull ℝ (Set.range ω)) ≤
          G ω + G (T1 ω) + G (T2 ω) := fun ω hω ↦
      (hmiss_pt ω hω).trans (add_le_add (add_le_add (hBadV2_le ω) (hBadV2_le (T1 ω)))
        (hBadV2_le (T2 ω)))
    have hint_sum1 : Integrable (fun ω ↦ G ω + G (T1 ω)) (iidUniformMeasure stdTriangle n) :=
      hint_G.add hG_comp1
    have h1 := integral_mono_ae ((integrable_const (volume.real stdTriangle)).sub hint_area)
      (hint_sum1.add hG_comp2)
      ((ae_range_subset_iidUniformMeasure measurableSet_stdTriangle hvol0 hvoltop n).mono hpt_G)
    change ∫ ω, (volume.real stdTriangle - volume.real (convexHull ℝ (Set.range ω)))
        ∂(iidUniformMeasure stdTriangle n) ≤
      ∫ ω, ((G ω + G (T1 ω)) + G (T2 ω)) ∂(iidUniformMeasure stdTriangle n) at h1
    rw [integral_sub (integrable_const _) hint_area, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, ← expectedConvexHullArea_eq,
      integral_add hint_sum1 hG_comp2, integral_add hint_G hG_comp1] at h1
    have heq1 : ∫ ω, G (T1 ω) ∂(iidUniformMeasure stdTriangle n) =
        ∫ ω, G ω ∂(iidUniformMeasure stdTriangle n) := by
      have hm := integral_map hmp_T1.measurable.aemeasurable
        (by rw [hmp_T1.map_eq]; exact hint_G.aestronglyMeasurable)
      rw [hmp_T1.map_eq] at hm
      exact hm.symm
    have heq2 : ∫ ω, G (T2 ω) ∂(iidUniformMeasure stdTriangle n) =
        ∫ ω, G ω ∂(iidUniformMeasure stdTriangle n) := by
      have hm := integral_map hmp_T2.measurable.aemeasurable
        (by rw [hmp_T2.map_eq]; exact hint_G.aestronglyMeasurable)
      rw [hmp_T2.map_eq] at hm
      exact hm.symm
    linarith
  have hG_int : ∫ ω, G ω ∂(iidUniformMeasure stdTriangle n) =
      (1 / (2 * (n : ℝ) ^ 2)) *
        ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure stdTriangle n).real (E j i) := by
    dsimp only [G]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hint_E j i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hE_meas j i), smul_eq_mul, mul_one]
  have hsum_E : ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure stdTriangle n).real (E j i) ≤
      7 * (n : ℝ) * (Real.log (n : ℝ) + 1) := sum_triBadEvent_prob_le hn3
  rw [hG_int] at hint_le
  rw [volume_real_stdTriangle] at hint_le ⊢
  have hfinal : 3 * ((1 / (2 * (n : ℝ) ^ 2)) *
      ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure stdTriangle n).real (E j i)) ≤
      21 * (Real.log (n : ℝ) + 1) / (n : ℝ) * (1 / 2) := by
    calc 3 * ((1 / (2 * (n : ℝ) ^ 2)) *
          ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure stdTriangle n).real (E j i))
        ≤ 3 * ((1 / (2 * (n : ℝ) ^ 2)) * (7 * (n : ℝ) * (Real.log (n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_E (by positivity)) (by norm_num)
      _ = 21 * (Real.log (n : ℝ) + 1) / (n : ℝ) * (1 / 2) := by field_simp [hnR.ne']; ring
  linarith

/-- `stdTriangle` equals the convex hull of `{(0, 0), (1, 0), (0, 1)}`. -/
private theorem stdTriangle_eq_convexHull :
    stdTriangle = convexHull ℝ ({0, EuclideanGeometry.planarPoint 1 0,
      EuclideanGeometry.planarPoint 0 1} : Set Plane) := by
  apply Subset.antisymm
  · intro p hp
    rw [mem_stdTriangle_iff] at hp
    have h0 : (0 : Plane) ∈ convexHull ℝ ({0, EuclideanGeometry.planarPoint 1 0,
        EuclideanGeometry.planarPoint 0 1} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have h1 : EuclideanGeometry.planarPoint 1 0 ∈ convexHull ℝ ({0,
        EuclideanGeometry.planarPoint 1 0, EuclideanGeometry.planarPoint 0 1} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have h2 : EuclideanGeometry.planarPoint 0 1 ∈ convexHull ℝ ({0,
        EuclideanGeometry.planarPoint 1 0, EuclideanGeometry.planarPoint 0 1} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ ({0, EuclideanGeometry.planarPoint 1 0,
      EuclideanGeometry.planarPoint 0 1} : Set Plane)
    by_cases hsum : p 0 + p 1 = 0
    · have hx : p 0 = 0 := by linarith
      have hy : p 1 = 0 := by linarith
      have hp0 : p = 0 := by
        ext i; fin_cases i <;> simp [hx, hy]
      rwa [hp0]
    · have hsum_pos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      have hmid : (p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
          (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1 ∈
          convexHull ℝ ({0, EuclideanGeometry.planarPoint 1 0,
            EuclideanGeometry.planarPoint 0 1} : Set Plane) :=
        hconv h1 h2 (div_nonneg hp.1 hsum_pos.le) (div_nonneg hp.2.1 hsum_pos.le)
          (by field_simp [hsum_pos.ne'])
      have hfull := hconv h0 hmid (by linarith : 0 ≤ 1 - (p 0 + p 1)) hsum_pos.le (by ring)
      have heq : (1 - (p 0 + p 1)) • (0 : Plane) + (p 0 + p 1) •
          ((p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
            (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1) = p := by
        ext i; fin_cases i
        · change ((1 - (p 0 + p 1)) • (0 : Plane) + (p 0 + p 1) •
            ((p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
              (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1)) 0 = p 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            EuclideanGeometry.planarPoint_apply_zero]
          field_simp [hsum_pos.ne']; ring
        · change ((1 - (p 0 + p 1)) • (0 : Plane) + (p 0 + p 1) •
            ((p 0 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 1 0 +
              (p 1 / (p 0 + p 1)) • EuclideanGeometry.planarPoint 0 1)) 1 = p 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            EuclideanGeometry.planarPoint_apply_one]
          field_simp [hsum_pos.ne']; ring
      rwa [heq] at hfull
  · refine convexHull_min ?_ convex_stdTriangle
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [mem_stdTriangle_iff]; simp
    · rw [mem_stdTriangle_iff]; simp [EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
    · rw [mem_stdTriangle_iff]; simp [EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]

/-- Explicit invertible affine equivalence mapping `stdTriangle` onto `convexHull ℝ {a, b, c}`
whenever `det2 (b - a) (c - a) ≠ 0`. -/
private noncomputable def triangleAffineEquiv {a b c : Plane}
    (hdet : det2 (b - a) (c - a) ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  let u : Plane := b - a
  let v : Plane := c - a
  let D : ℝ := det2 u v
  let L : Plane ≃ₗ[ℝ] Plane :=
    { toFun := fun x ↦ x 0 • u + x 1 • v
      invFun := fun y ↦ EuclideanGeometry.planarPoint
        ((y 0 * v 1 - y 1 * v 0) / D) ((u 0 * y 1 - u 1 * y 0) / D)
      left_inv := fun x ↦ by
        have hD : D ≠ 0 := hdet
        ext i; fin_cases i
        · change EuclideanGeometry.planarPoint _ _ 0 = x 0
          rw [EuclideanGeometry.planarPoint_apply_zero]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hD]; dsimp only [D]; rw [det2_eq]; ring
        · change EuclideanGeometry.planarPoint _ _ 1 = x 1
          rw [EuclideanGeometry.planarPoint_apply_one]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hD]; dsimp only [D]; rw [det2_eq]; ring
      right_inv := fun y ↦ by
        have hD : D ≠ 0 := hdet
        ext i; fin_cases i
        · change (_ • u + _ • v) 0 = y 0
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          field_simp [hD]; dsimp only [D]; rw [det2_eq]; ring
        · change (_ • u + _ • v) 1 = y 1
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
          field_simp [hD]; dsimp only [D]; rw [det2_eq]; ring
      map_add' := fun x y ↦ by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  { toFun := fun x ↦ a + L x
    invFun := fun y ↦ L.symm (y - a)
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp
    linear := L
    map_vadd' := fun p w ↦ by
      change a + L (w + p) = L w + (a + L p)
      rw [map_add]; abel }

private theorem triangleAffineEquiv_image_stdTriangle {a b c : Plane}
    (hdet : det2 (b - a) (c - a) ≠ 0) :
    triangleAffineEquiv hdet '' stdTriangle = convexHull ℝ ({a, b, c} : Set Plane) := by
  rw [stdTriangle_eq_convexHull]
  change (triangleAffineEquiv hdet).toAffineMap '' _ = _
  rw [AffineMap.image_convexHull (triangleAffineEquiv hdet).toAffineMap]
  congr 1
  ext y
  have h0 : triangleAffineEquiv hdet 0 = a := by
    change a + ((0 : Plane) 0 • (b - a) + (0 : Plane) 1 • (c - a)) = a
    simp
  have h1 : triangleAffineEquiv hdet (EuclideanGeometry.planarPoint 1 0) = b := by
    change a + (EuclideanGeometry.planarPoint 1 0 0 • (b - a) +
      EuclideanGeometry.planarPoint 1 0 1 • (c - a)) = b
    simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  have h2 : triangleAffineEquiv hdet (EuclideanGeometry.planarPoint 0 1) = c := by
    change a + (EuclideanGeometry.planarPoint 0 1 0 • (b - a) +
      EuclideanGeometry.planarPoint 0 1 1 • (c - a)) = c
    simp [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one]
  simp [h0, h1, h2]

/-- A triangle of positive planar area has nonzero edge determinant. -/
private theorem det2_ne_zero_of_volume_triangle_pos {a b c : Plane}
    (hpos : 0 < volume (convexHull ℝ ({a, b, c} : Set Plane))) :
    det2 (b - a) (c - a) ≠ 0 := by
  intro hdet
  let u : Plane := b - a
  let v : Plane := c - a
  let w : Plane := if u = 0 then v else u
  let W : Submodule ℝ Plane := Submodule.span ℝ {w}
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    by_cases hw0 : w = 0
    · have hmem : EuclideanGeometry.planarPoint 1 0 ∈ W := by rw [htop]; trivial
      rw [show W = Submodule.span ℝ {(0 : Plane)} by simp [W, hw0],
        Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have h0 : (0 : Plane) 0 = EuclideanGeometry.planarPoint 1 0 0 := by
        simpa using congrArg (fun p : Plane ↦ p 0) hc
      simp [EuclideanGeometry.planarPoint_apply_zero] at h0
    · let wp : Plane := EuclideanGeometry.planarPoint (-w 1) (w 0)
      have hmem : wp ∈ W := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have h0 := congrArg (fun p : Plane ↦ p 0) hc
      have h1 := congrArg (fun p : Plane ↦ p 1) hc
      simp only [wp, PiLp.smul_apply, smul_eq_mul, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one] at h0 h1
      have hsq : w 0 ^ 2 + w 1 ^ 2 = 0 := by
        have h0' : c * w 0 * w 1 = -(w 1 ^ 2) := by
          have := congrArg (· * w 1) h0; linarith
        have h1' : c * w 1 * w 0 = w 0 ^ 2 := by
          have := congrArg (· * w 0) h1; linarith
        linarith
      apply hw0
      ext i; fin_cases i
      · change w 0 = 0; nlinarith
      · change w 1 = 0; nlinarith
  have huW : u ∈ W := by
    by_cases hu : u = 0
    · rw [hu]; exact W.zero_mem
    · have hw : w = u := by simp only [w, hu, ↓reduceIte]
      rw [show W = Submodule.span ℝ {u} by rw [← hw]]
      exact Submodule.subset_span (mem_singleton u)
  have hvW : v ∈ W := by
    by_cases hu : u = 0
    · have hw : w = v := by simp only [w, hu, ↓reduceIte]
      rw [show W = Submodule.span ℝ {v} by rw [← hw]]
      exact Submodule.subset_span (mem_singleton v)
    · have hw : w = u := by simp only [w, hu, ↓reduceIte]
      rw [show W = Submodule.span ℝ {u} by rw [← hw]]
      have hcoord : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hu
        ext i; fin_cases i
        · exact hboth.1
        · exact hboth.2
      have h0 : u 0 * v 1 - u 1 * v 0 = 0 := by rwa [← det2_eq]
      rcases hcoord with hu0 | hu1
      · have hveq : v = (v 0 / u 0) • u := by
          ext i; fin_cases i
          · change v 0 = (v 0 / u 0) * u 0; field_simp [hu0]
          · change v 1 = (v 0 / u 0) * u 1; field_simp [hu0]; linarith
        rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton u))
      · have hveq : v = (v 1 / u 1) • u := by
          ext i; fin_cases i
          · change v 0 = (v 1 / u 1) * u 0; field_simp [hu1]; linarith
          · change v 1 = (v 1 / u 1) * u 1; field_simp [hu1]
        rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton u))
  have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ (fun x ↦ x + a) '' (W : Set Plane) := by
    have hconvW : Convex ℝ ((fun x ↦ x + a) '' (W : Set Plane)) := by
      have heq : (fun x ↦ x + a) '' (W : Set Plane) = (fun x ↦ a + x) '' (W : Set Plane) := by
        ext x; simp [add_comm]
      rw [heq]; exact W.convex.translate a
    refine convexHull_min ?_ hconvW
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with hxa | hxb | hxc
    · rw [hxa]; exact ⟨0, W.zero_mem, zero_add a⟩
    · rw [hxb]; exact ⟨u, huW, sub_add_cancel b a⟩
    · rw [hxc]; exact ⟨v, hvW, sub_add_cancel c a⟩
  have hvol0 : volume ((fun x ↦ x + a) '' (W : Set Plane)) = 0 := by
    rw [Set.image_add_right, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume W hW_ne_top
  exact hpos.ne' (measure_mono_null hsub hvol0)

/-- Vertex-count bound on `stdTriangle`: `E[|ext(CH(N))|] ≤ 63 * (log n + 1)` for `n ≥ 1`. -/
theorem expectedConvexHullVertices_stdTriangle_le {n : ℕ} (hn : 1 ≤ n) :
    expectedConvexHullVertices stdTriangle n ≤ 63 * (Real.log (n : ℝ) + 1) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 21 * (Real.log (k : ℝ) + 1) / (k : ℝ)
  have harea : ∀ k : ℕ, (1 - f k) * volume.real stdTriangle ≤
      expectedConvexHullArea stdTriangle k := by
    intro k
    cases k with
    | zero =>
      simp only [f, ↓reduceIte, sub_self, zero_mul]
      rw [expectedConvexHullArea_eq]
      exact integral_nonneg fun _ ↦ measureReal_nonneg
    | succ m =>
      simp only [f, Nat.succ_ne_zero, ↓reduceIte]
      exact expectedConvexHullArea_stdTriangle_ge (Nat.succ_pos m)
  have hvol_pos : 0 < volume stdTriangle := by
    rw [volume_stdTriangle]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hefron := lemma_area_to_vertices convex_stdTriangle isBounded_stdTriangle
    measurableSet_stdTriangle hvol_pos harea n
  by_cases hn1 : n = 1
  · subst hn1
    simp only [f, Nat.reduceDiv, ↓reduceIte, Nat.cast_one, mul_one] at hefron
    simp only [Nat.cast_one, Real.log_one, zero_add, mul_one]
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hhalf_pos : 1 ≤ n / 2 := by omega
    have hhalf_ne : n / 2 ≠ 0 := by omega
    have hhalf_R : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by positivity
    have hratio : (n : ℝ) / ((n / 2 : ℕ) : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hhalf_R]
      have : n ≤ 3 * (n / 2) := by omega
      exact_mod_cast this
    have hlog_le : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hhalf_R (by exact_mod_cast Nat.div_le_self n 2)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    simp only [f, hhalf_ne, ↓reduceIte] at hefron
    calc expectedConvexHullVertices stdTriangle n
        ≤ (n : ℝ) * (21 * (Real.log ((n / 2 : ℕ) : ℝ) + 1) / ((n / 2 : ℕ) : ℝ)) := hefron
      _ = 21 * ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) * (Real.log ((n / 2 : ℕ) : ℝ) + 1) := by ring
      _ ≤ 21 * 3 * (Real.log (n : ℝ) + 1) := by
          have h1 : 21 * ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) ≤ 21 * 3 := by linarith
          have h2 : 0 ≤ Real.log ((n / 2 : ℕ) : ℝ) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) by exact_mod_cast hhalf_pos)
            linarith
          nlinarith
      _ = 63 * (Real.log (n : ℝ) + 1) := by ring

/-- **Lemma 2.5** (`lemma:triangle`, `main.tex:595-601`):
There exists a universal constant `C > 0` such that for every non-degenerate triangle
`T = convexHull ℝ {a, b, c}` in the plane (`0 < volume T`) and every `n ≥ 1`, the expected number
of vertices of the convex hull of `n` points chosen uniformly and independently from `T` is at most
`C * (log n + 1)`. -/
theorem lemma_triangle :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b c : Plane),
      0 < volume (convexHull ℝ ({a, b, c} : Set Plane)) →
      ∀ n : ℕ, 1 ≤ n →
        expectedConvexHullVertices (convexHull ℝ ({a, b, c} : Set Plane)) n ≤
          C * (Real.log (n : ℝ) + 1) := by
  refine ⟨63, by norm_num, fun a b c hpos n hn ↦ ?_⟩
  have hdet := det2_ne_zero_of_volume_triangle_pos hpos
  have hvol0 : volume stdTriangle ≠ 0 := by
    rw [volume_stdTriangle]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hvoltop : volume stdTriangle ≠ ∞ := by
    rw [volume_stdTriangle]; exact ENNReal.ofReal_ne_top
  rw [← triangleAffineEquiv_image_stdTriangle hdet,
    expectedConvexHullVertices_image_affineEquiv (triangleAffineEquiv hdet)
      measurableSet_stdTriangle hvol0 hvoltop n]
  exact expectedConvexHullVertices_stdTriangle_le hn

end Papers.arxiv_1111_5340
