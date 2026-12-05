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

public import Papers.arxiv_1111_5340.PolarSectors

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Complexity of the Random Convex Hull in a Unit Disk (Theorem 2.3)

This module proves the origin-inclusion probability bound, the concentric-ring sector tiling of
the unit disk, the expected area lower bound `π - O(n^{-2/3})`, and **Theorem 2.3**
(`theorem:area`, `main.tex:387-393`): the expected number of vertices of the convex hull of `n`
points chosen uniformly and independently from the unit disk is `O(n^{1/3})`.

## Main results

* `prob_zero_not_mem_convexHull_unitDisk`: the probability that `0 ∉ CH(N)` is at most
  `4 * (3 / 4) ^ n`.
* `ringRadius`, `unitDisk_subset_iUnion_tiles`: equal-area concentric-ring sector tiling of
  `unitDisk`.
* `expectedConvexHullArea_unitDisk_ge`: expected area of `CH(N)` is at least
  `(1 - 1500 * n ^ (-2 / 3)) * π`.
* `theorem_area`: **Theorem 2.3** (`theorem:area`, `main.tex:387-393`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Origin-in-hull probability bound -/

/-- If a set `S ⊆ ℝ²` meets all four open coordinate quadrants, then `0 ∈ convexHull ℝ S`. -/
private theorem zero_mem_convexHull_of_four_quadrants {S : Set Plane}
    {p0 p1 p2 p3 : Plane} (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (h0 : 0 < p0 0 ∧ 0 < p0 1) (h1 : p1 0 < 0 ∧ 0 < p1 1)
    (h2 : p2 0 < 0 ∧ p2 1 < 0) (h3 : 0 < p3 0 ∧ p3 1 < 0) :
    (0 : Plane) ∈ convexHull ℝ S := by
  have hconv := convex_convexHull ℝ S
  have hd1 : 0 < p0 0 - p1 0 := by linarith
  let t1 : ℝ := (-p1 0) / (p0 0 - p1 0)
  have ht1_0 : 0 ≤ t1 := div_nonneg (by linarith) hd1.le
  have ht1_1 : 0 ≤ 1 - t1 := by
    dsimp only [t1]; rw [sub_nonneg, div_le_one hd1]; linarith
  let y1 : Plane := t1 • p0 + (1 - t1) • p1
  have hy1_mem : y1 ∈ convexHull ℝ S :=
    hconv (subset_convexHull ℝ S hp0) (subset_convexHull ℝ S hp1) ht1_0 ht1_1 (by ring)
  have hy1_0 : y1 0 = 0 := by
    simp only [y1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t1]
    field_simp [hd1.ne']; ring
  have hy1_pos : 0 < y1 1 := by
    simp only [y1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ht1_pos : 0 < t1 := div_pos (by linarith) hd1
    nlinarith [h0.2, h1.2, ht1_pos, ht1_1]
  have hd2 : 0 < p3 0 - p2 0 := by linarith
  let t2 : ℝ := (-p2 0) / (p3 0 - p2 0)
  have ht2_0 : 0 ≤ t2 := div_nonneg (by linarith) hd2.le
  have ht2_1 : 0 ≤ 1 - t2 := by
    dsimp only [t2]; rw [sub_nonneg, div_le_one hd2]; linarith
  let y2 : Plane := t2 • p3 + (1 - t2) • p2
  have hy2_mem : y2 ∈ convexHull ℝ S :=
    hconv (subset_convexHull ℝ S hp3) (subset_convexHull ℝ S hp2) ht2_0 ht2_1 (by ring)
  have hy2_0 : y2 0 = 0 := by
    simp only [y2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t2]
    field_simp [hd2.ne']; ring
  have hy2_neg : y2 1 < 0 := by
    simp only [y2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ht2_pos : 0 < t2 := div_pos (by linarith) hd2
    nlinarith [h3.2, h2.2, ht2_pos, ht2_1]
  have hd3 : 0 < y1 1 - y2 1 := by linarith
  let s : ℝ := (-y2 1) / (y1 1 - y2 1)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hd3.le
  have hs1 : 0 ≤ 1 - s := by
    dsimp only [s]; rw [sub_nonneg, div_le_one hd3]; linarith
  have hcomb := hconv hy1_mem hy2_mem hs0 hs1 (by ring)
  have hzero : s • y1 + (1 - s) • y2 = (0 : Plane) := by
    ext i
    fin_cases i
    · change (s • y1 + (1 - s) • y2) 0 = 0
      simp [hy1_0, hy2_0]
    · change (s • y1 + (1 - s) • y2) 1 = 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
      field_simp [hd3.ne']; ring
  rwa [hzero] at hcomb

/-- Probability that the origin lies outside the convex hull of `n` i.i.d. uniform points in
`unitDisk` is at most `4 * (3 / 4) ^ n`. -/
theorem prob_zero_not_mem_convexHull_unitDisk (n : ℕ) :
    (iidUniformMeasure unitDisk n).real {ω | (0 : Plane) ∉ convexHull ℝ (Set.range ω)} ≤
      4 * (3 / 4 : ℝ) ^ n := by
  let Q : Fin 4 → Set Plane := fun k ↦
    openAnnularSector 0 0 1 ((2 * (k : ℝ) + 1) * Real.pi / 4) (Real.pi / 2)
  have hQ_sub : ∀ k, Q k ⊆ unitDisk := fun k p hp ↦ by
    rw [mem_unitDisk_iff]
    rw [mem_openAnnularSector_iff, dist_zero_right] at hp
    exact hp.2.1.le
  have hQ_meas : ∀ k, MeasurableSet (Q k) := fun k ↦ measurableSet_openAnnularSector _ _ _ _ _
  have hQ_vol : ∀ k, volume.real (unitDisk ∩ Q k) = Real.pi / 4 := fun k ↦ by
    rw [Set.inter_eq_right.mpr (hQ_sub k),
      volume_real_openAnnularSector 0 le_rfl zero_le_one (by positivity)
        (by linarith [Real.pi_pos])]
    ring
  have hQ_quad : ∀ p,
      (p ∈ Q 0 → 0 < p 0 ∧ 0 < p 1) ∧
      (p ∈ Q 1 → p 0 < 0 ∧ 0 < p 1) ∧
      (p ∈ Q 2 → p 0 < 0 ∧ p 1 < 0) ∧
      (p ∈ Q 3 → 0 < p 0 ∧ p 1 < 0) := by
    intro p
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hnorm_sq : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have haux : ∀ s0 s1 : ℝ, s0 ^ 2 = 1 → s1 ^ 2 = 1 →
        ‖p‖ * (Real.sqrt 2 / 2) < s0 * (Real.sqrt 2 / 2) * p 0 + s1 * (Real.sqrt 2 / 2) * p 1 →
        0 < s0 * p 0 ∧ 0 < s1 * p 1 := by
      intro s0 s1 hs0 hs1 hlt
      have h1 : ‖p‖ < s0 * p 0 + s1 * p 1 := by nlinarith
      have hpos : 0 < s0 * p 0 + s1 * p 1 := lt_of_le_of_lt (norm_nonneg p) h1
      have hsq : ‖p‖ ^ 2 < (s0 * p 0 + s1 * p 1) ^ 2 := by nlinarith [norm_nonneg p]
      have hprod : 0 < (s0 * p 0) * (s1 * p 1) := by
        have : (s0 * p 0) ^ 2 + (s1 * p 1) ^ 2 = ‖p‖ ^ 2 := by
          rw [← hnorm_sq, mul_pow, mul_pow, hs0, hs1]; ring
        nlinarith
      constructor <;> by_contra hle <;> push Not at hle <;> nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp
      rw [mem_openAnnularSector_iff, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] at hp
      have hlt : ‖p‖ * (Real.sqrt 2 / 2) <
          1 * (Real.sqrt 2 / 2) * p 0 + 1 * (Real.sqrt 2 / 2) * p 1 := by
        have := hp.2.2
        simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos, unitDir_apply_zero,
          unitDir_apply_one, hsin, star_trivial] at this
        linarith
      have ⟨a, b⟩ := haux 1 1 (by norm_num) (by norm_num) hlt
      exact ⟨by linarith, by linarith⟩
    · intro hp
      rw [mem_openAnnularSector_iff, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] at hp
      have hlt : ‖p‖ * (Real.sqrt 2 / 2) <
          (-1) * (Real.sqrt 2 / 2) * p 0 + 1 * (Real.sqrt 2 / 2) * p 1 := by
        have := hp.2.2
        have h3c : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, hcos]
        have h3s : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
          rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, hsin]
        simp only [Fin.val_one, Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos, unitDir_apply_zero,
          unitDir_apply_one, h3c, h3s, star_trivial] at this
        linarith
      have ⟨a, b⟩ := haux (-1) 1 (by norm_num) (by norm_num) hlt
      exact ⟨by linarith, by linarith⟩
    · intro hp
      rw [mem_openAnnularSector_iff, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] at hp
      have hlt : ‖p‖ * (Real.sqrt 2 / 2) <
          (-1) * (Real.sqrt 2 / 2) * p 0 + (-1) * (Real.sqrt 2 / 2) * p 1 := by
        have := hp.2.2
        have h5c : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, hcos]
        have h5s : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi, hsin]
        simp only [Fin.val_two, Nat.cast_ofNat, show (2 : ℝ) * 2 + 1 = 5 by norm_num,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos, unitDir_apply_zero,
          unitDir_apply_one, h5c, h5s, star_trivial] at this
        linarith
      have ⟨a, b⟩ := haux (-1) (-1) (by norm_num) (by norm_num) hlt
      exact ⟨by linarith, by linarith⟩
    · intro hp
      rw [mem_openAnnularSector_iff, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two] at hp
      have hlt : ‖p‖ * (Real.sqrt 2 / 2) <
          1 * (Real.sqrt 2 / 2) * p 0 + (-1) * (Real.sqrt 2 / 2) * p 1 := by
        have := hp.2.2
        have h7c : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
          rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
            Real.cos_two_pi_sub, hcos]
        have h7s : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
          rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring,
            Real.sin_two_pi_sub, hsin]
        have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [h3v, Nat.cast_ofNat, show (2 : ℝ) * 3 + 1 = 7 by norm_num,
          show Real.pi / 2 / 2 = Real.pi / 4 by ring, hcos, unitDir_apply_zero,
          unitDir_apply_one, h7c, h7s, star_trivial] at this
        linarith
      have ⟨a, b⟩ := haux 1 (-1) (by norm_num) (by norm_num) hlt
      exact ⟨by linarith, by linarith⟩
  have hsub : {ω : Fin n → Plane | (0 : Plane) ∉ convexHull ℝ (Set.range ω)} ⊆
      ⋃ k : Fin 4, {ω | Set.range ω ∩ Q k = ∅} := by
    intro ω hω
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
    have hne : ∀ k : Fin 4, (Set.range ω ∩ Q k).Nonempty := fun k ↦
      Set.nonempty_iff_ne_empty.mpr (hnot k)
    obtain ⟨p0, hp0S, hp0Q⟩ := hne 0
    obtain ⟨p1, hp1S, hp1Q⟩ := hne 1
    obtain ⟨p2, hp2S, hp2Q⟩ := hne 2
    obtain ⟨p3, hp3S, hp3Q⟩ := hne 3
    exact hω (zero_mem_convexHull_of_four_quadrants hp0S hp1S hp2S hp3S
      ((hQ_quad p0).1 hp0Q) ((hQ_quad p1).2.1 hp1Q)
      ((hQ_quad p2).2.2.1 hp2Q) ((hQ_quad p3).2.2.2 hp3Q))
  have hprob : IsProbabilityMeasure (iidUniformMeasure unitDisk n) :=
    isProbabilityMeasure_iidUniformMeasure volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  calc (iidUniformMeasure unitDisk n).real {ω | (0 : Plane) ∉ convexHull ℝ (Set.range ω)}
      ≤ (iidUniformMeasure unitDisk n).real (⋃ k : Fin 4, {ω | Set.range ω ∩ Q k = ∅}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k : Fin 4, (iidUniformMeasure unitDisk n).real {ω | Set.range ω ∩ Q k = ∅} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _k : Fin 4, (3 / 4 : ℝ) ^ n := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [iidUniformMeasure_disjoint_range measurableSet_unitDisk (hQ_meas k)
          volume_unitDisk_ne_zero volume_unitDisk_ne_top n, hQ_vol k, volume_real_unitDisk]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        congr 1; field_simp [hpi]; ring
    _ = 4 * (3 / 4 : ℝ) ^ n := by simp

/-! ### Equal-area concentric-ring sector tiling -/

/-- Radius of the `i`-th concentric disk in an equal-area `μ`-ring partition of `unitDisk`. -/
noncomputable def ringRadius (μ i : ℕ) : ℝ :=
  Real.sqrt (max 0 (1 - (i : ℝ) / (μ : ℝ)))

/-- `ringRadius` is nonnegative. -/
theorem ringRadius_nonneg (μ i : ℕ) : 0 ≤ ringRadius μ i := Real.sqrt_nonneg _

/-- Square of `ringRadius μ i` when `i ≤ μ` and `μ > 0`. -/
theorem ringRadius_sq {μ i : ℕ} (hμ : 0 < μ) (hi : i ≤ μ) :
    ringRadius μ i ^ 2 = 1 - (i : ℝ) / (μ : ℝ) := by
  have hnn : 0 ≤ 1 - (i : ℝ) / (μ : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast hi
  rw [ringRadius, max_eq_right hnn, Real.sq_sqrt hnn]

/-- `ringRadius μ (i + 1) ≤ ringRadius μ i`. -/
theorem ringRadius_succ_le (μ i : ℕ) : ringRadius μ (i + 1) ≤ ringRadius μ i := by
  refine Real.sqrt_le_sqrt (max_le_max_left 0 ?_)
  have hle : (i : ℝ) / (μ : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (μ : ℝ) := by
    by_cases hμ : μ = 0
    · simp [hμ]
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)
  linarith

/-- Covering of `unitDisk` by `m` sectors and `μ` concentric rings (`m > 0`, `μ > 0`). -/
theorem unitDisk_subset_iUnion_tiles {m μ : ℕ} (hm : 0 < m) (hμ : 0 < μ) :
    unitDisk ⊆ ⋃ (j : Fin m) (i : Fin μ),
      annularSector 0 (ringRadius μ (i.1 + 1)) (ringRadius μ i.1)
        (2 * Real.pi * (j.1 : ℝ) / (m : ℝ)) (2 * Real.pi / (m : ℝ)) := by
  intro p hp
  rw [mem_unitDisk_iff] at hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by positivity
  have hi_exists : ∃ i : Fin μ,
      ringRadius μ (i.1 + 1) ≤ ‖p‖ ∧ ‖p‖ ≤ ringRadius μ i.1 := by
    let t : ℝ := (1 - ‖p‖ ^ 2) * (μ : ℝ)
    have ht0 : 0 ≤ t := by
      have : ‖p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p]
      exact mul_nonneg (by linarith) hμ_pos.le
    by_cases hfull : ‖p‖ = 0
    · refine ⟨⟨μ - 1, Nat.sub_lt hμ zero_lt_one⟩, ?_, ?_⟩
      · have h1 : μ - 1 + 1 = μ := Nat.sub_add_cancel hμ
        rw [h1, hfull, ringRadius, div_self hμ_pos.ne', sub_self, max_self, Real.sqrt_zero]
      · rw [hfull]; exact ringRadius_nonneg _ _
    · have hlt : t < (μ : ℝ) := by
        have hpos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
          intro hp0; exact hfull (by simp [hp0])))
        dsimp only [t]; nlinarith
      let idx : ℕ := Nat.floor t
      have hidx_lt : idx < μ := (Nat.floor_lt ht0).mpr hlt
      refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · have hle_sq : ringRadius μ (idx + 1) ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [ringRadius_sq hμ (Nat.succ_le_of_lt hidx_lt)]
          have h1 : t < ((idx + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one t
          have h2 : 1 - ‖p‖ ^ 2 ≤ ((idx + 1 : ℕ) : ℝ) / (μ : ℝ) := by
            rw [le_div_iff₀ hμ_pos]; exact h1.le
          linarith
        nlinarith [ringRadius_nonneg μ (idx + 1), norm_nonneg p]
      · have hge_sq : ‖p‖ ^ 2 ≤ ringRadius μ idx ^ 2 := by
          rw [ringRadius_sq hμ hidx_lt.le]
          have h1 : (idx : ℝ) ≤ t := Nat.floor_le ht0
          have h2 : (idx : ℝ) / (μ : ℝ) ≤ 1 - ‖p‖ ^ 2 := by
            rw [div_le_iff₀ hμ_pos]; exact h1
          linarith
        nlinarith [ringRadius_nonneg μ idx, norm_nonneg p]
  obtain ⟨i, hi_lo, hi_hi⟩ := hi_exists
  have hj_exists : ∃ j : Fin m,
      ‖p‖ * Real.cos (2 * Real.pi / (m : ℝ) / 2) ≤
        inner ℝ (unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) p := by
    by_cases hp0 : p = 0
    · refine ⟨⟨0, hm⟩, by simp [hp0]⟩
    · let z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
      have hz_norm : ‖z‖ = ‖p‖ := by
        have hsq : ‖z‖ ^ 2 = ‖p‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
          simp [z, Fin.sum_univ_two, pow_two]
        nlinarith [norm_nonneg z, norm_nonneg p]
      have hz_ne : z ≠ 0 := by
        intro h; apply hp0; rw [← norm_eq_zero, ← hz_norm, h, norm_zero]
      let φ : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
      have hφ0 : 0 ≤ φ := by
        dsimp only [φ]; split_ifs with h
        · exact h
        · linarith [Complex.neg_pi_lt_arg z]
      have hφ2 : φ < 2 * Real.pi := by
        dsimp only [φ]; split_ifs with h
        · linarith [Complex.arg_le_pi z, Real.pi_pos]
        · linarith
      have hp_polar : p = ‖p‖ • unitDir φ := by
        have hcos_eq : Real.cos φ = p 0 / ‖p‖ := by
          have h1 := Complex.cos_arg hz_ne
          have hre : z.re = p 0 := by simp [z]
          rw [hre, hz_norm] at h1
          dsimp only [φ]; split_ifs
          · exact h1
          · rw [Real.cos_add_two_pi]; exact h1
        have hsin_eq : Real.sin φ = p 1 / ‖p‖ := by
          have h1 := Complex.sin_arg z
          have him : z.im = p 1 := by simp [z]
          rw [him, hz_norm] at h1
          dsimp only [φ]; split_ifs
          · exact h1
          · rw [Real.sin_add_two_pi]; exact h1
        ext k
        fin_cases k
        · change p 0 = (‖p‖ • unitDir φ) 0
          rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, hcos_eq]
          field_simp [norm_ne_zero_iff.mpr hp0]
        · change p 1 = (‖p‖ • unitDir φ) 1
          rw [PiLp.smul_apply, smul_eq_mul, unitDir_apply_one, hsin_eq]
          field_simp [norm_ne_zero_iff.mpr hp0]
      let u : ℝ := φ * (m : ℝ) / (2 * Real.pi) + 1 / 2
      have hu0 : 0 ≤ u := by dsimp only [u]; positivity
      have hu_lt : u < (m : ℝ) + 1 / 2 := by
        dsimp only [u]
        have : φ * (m : ℝ) / (2 * Real.pi) < (m : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [hφ2]
        linarith
      let k : ℕ := Nat.floor u
      let j : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
      refine ⟨j, ?_⟩
      have hinner : inner ℝ (unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ))) p =
          ‖p‖ * Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - φ) := by
        conv_lhs => rw [hp_polar]
        rw [inner_smul_right, inner_unitDir_unitDir]
      rw [hinner]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
      have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu0
      have hk_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
      have hk_le_m : k ≤ m := by
        by_contra hgt
        push Not at hgt
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        push_cast at h1
        linarith
      have hdiff_cos : Real.cos (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - φ) =
          Real.cos (2 * Real.pi * (k : ℝ) / (m : ℝ) - φ) := by
        by_cases hkm : k = m
        · have hj0 : j.1 = 0 := by simp [j, hkm]
          rw [hj0, hkm]
          simp only [Nat.cast_zero, mul_zero, zero_div, zero_sub, Real.cos_neg]
          rw [mul_div_cancel_right₀ _ hm_pos.ne', Real.cos_two_pi_sub]
        · have hklt : k < m := lt_of_le_of_ne hk_le_m hkm
          have hjeq : j.1 = k := Nat.mod_eq_of_lt hklt
          rw [hjeq]
      rw [hdiff_cos]
      have habs : |2 * Real.pi * (k : ℝ) / (m : ℝ) - φ| ≤ Real.pi / (m : ℝ) := by
        rw [abs_le]
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        have h1 : (k : ℝ) - 1 / 2 ≤ φ * (m : ℝ) / (2 * Real.pi) := by
          dsimp only [u] at hk_le; linarith
        have h2 : φ * (m : ℝ) / (2 * Real.pi) < (k : ℝ) + 1 / 2 := by
          dsimp only [u] at hk_gt; linarith
        have h1' : ((k : ℝ) - 1 / 2) * (2 * Real.pi) ≤ φ * (m : ℝ) :=
          (le_div_iff₀ h2pi).mp h1
        have h2' : φ * (m : ℝ) < ((k : ℝ) + 1 / 2) * (2 * Real.pi) :=
          (div_lt_iff₀ h2pi).mp h2
        have hmul_k : (2 * Real.pi * (k : ℝ) / (m : ℝ)) * (m : ℝ) = 2 * Real.pi * (k : ℝ) := by
          field_simp [hm_pos.ne']
        have hmul_pi : (Real.pi / (m : ℝ)) * (m : ℝ) = Real.pi := by
          field_simp [hm_pos.ne']
        constructor
        · rw [le_sub_iff_add_le]
          have : (φ - Real.pi / (m : ℝ)) * (m : ℝ) ≤
              (2 * Real.pi * (k : ℝ) / (m : ℝ)) * (m : ℝ) := by
            nlinarith [h2', hmul_k, hmul_pi]
          have := le_of_mul_le_mul_right this hm_pos
          linarith
        · rw [sub_le_iff_le_add]
          have : (2 * Real.pi * (k : ℝ) / (m : ℝ)) * (m : ℝ) ≤
              (φ + Real.pi / (m : ℝ)) * (m : ℝ) := by
            nlinarith [h1', hmul_k, hmul_pi]
          have := le_of_mul_le_mul_right this hm_pos
          linarith
      rw [← Real.cos_abs (2 * Real.pi * (k : ℝ) / (m : ℝ) - φ),
        show 2 * Real.pi / (m : ℝ) / 2 = Real.pi / (m : ℝ) by ring]
      have hpi_le : Real.pi / (m : ℝ) ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast hm)
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hpi_le⟩
        ⟨by positivity, hpi_le⟩ habs
  obtain ⟨j, hj⟩ := hj_exists
  refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, ?_⟩⟩
  rw [mem_annularSector_iff, dist_zero_right, sub_zero]
  exact ⟨hi_lo, hi_hi, hj⟩

/-! ### Expected area bound and Theorem 2.3 -/

/-- Expected area of the convex hull of `m ^ 3` i.i.d. uniform points in `unitDisk` (`m ≥ 7`). -/
private theorem expectedConvexHullArea_unitDisk_cube {m : ℕ} (hm : 7 ≤ m) :
    (1 - (95 / (m : ℝ) ^ 2 + 4 * (3 / 4 : ℝ) ^ (m ^ 3))) * Real.pi ≤
      expectedConvexHullArea unitDisk (m ^ 3) := by
  let μ : ℕ := m ^ 2
  let n : ℕ := m ^ 3
  have hm_pos : 0 < m := by omega
  have hμ_pos : 0 < μ := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  have hμR : (0 : ℝ) < (μ : ℝ) := by positivity
  have hn_eq : n = m * μ := by dsimp only [n, μ]; ring
  let θ : Fin m → ℝ := fun j ↦ 2 * Real.pi * (j.1 : ℝ) / (m : ℝ)
  let tile : Fin m → Fin μ → Set Plane := fun j i ↦
    annularSector 0 (ringRadius μ (i.1 + 1)) (ringRadius μ i.1) (θ j) (2 * Real.pi / (m : ℝ))
  have htile_area : ∀ j i, volume.real (tile j i) = Real.pi / (n : ℝ) := by
    intro j i
    dsimp only [tile]
    have hθ2 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
      div_le_self (by positivity) (by exact_mod_cast hm_pos)
    rw [volume_real_annularSector 0 (ringRadius_nonneg _ _) (ringRadius_succ_le _ _)
      (by positivity) hθ2, ringRadius_sq hμ_pos i.2.le,
      ringRadius_sq hμ_pos (Nat.succ_le_of_lt i.2)]
    have hneq : (n : ℝ) = (m : ℝ) * (μ : ℝ) := by exact_mod_cast hn_eq
    rw [hneq]
    field_simp [hμR.ne', hmR.ne']
    push_cast
    ring
  have hprob : IsProbabilityMeasure (iidUniformMeasure unitDisk n) :=
    isProbabilityMeasure_iidUniformMeasure volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  let band : Fin m → ℕ → Set Plane := fun j w ↦
    annularSector 0 (ringRadius μ w) 1 (θ j) (2 * Real.pi / (m : ℝ))
  have hband_sub : ∀ j w, band j w ⊆ unitDisk := fun j w p hp ↦ by
    rw [mem_unitDisk_iff]; rw [mem_annularSector_iff, dist_zero_right] at hp; exact hp.2.1
  have hband_meas : ∀ j w, MeasurableSet (band j w) := fun j w ↦
    measurableSet_annularSector _ _ _ _ _
  have hband_area : ∀ j w, w ≤ μ → volume.real (unitDisk ∩ band j w) =
      (w : ℝ) * Real.pi / (n : ℝ) := by
    intro j w hw
    rw [Set.inter_eq_right.mpr (hband_sub j w)]
    dsimp only [band]
    have hθ2 : 2 * Real.pi / (m : ℝ) ≤ 2 * Real.pi :=
      div_le_self (by positivity) (by exact_mod_cast hm_pos)
    have hr1 : ringRadius μ w ≤ 1 := by
      have : ringRadius μ w ^ 2 ≤ 1 ^ 2 := by
        rw [ringRadius_sq hμ_pos hw]
        have : (0 : ℝ) ≤ (w : ℝ) / (μ : ℝ) := by positivity
        linarith
      nlinarith [ringRadius_nonneg μ w]
    rw [volume_real_annularSector 0 (ringRadius_nonneg _ _) hr1 (by positivity) hθ2,
      ringRadius_sq hμ_pos hw]
    have hneq : (n : ℝ) = (m : ℝ) * (μ : ℝ) := by exact_mod_cast hn_eq
    rw [hneq]
    field_simp [hμR.ne', hmR.ne']
    ring
  let prevJ : Fin m → Fin m := fun j ↦ ⟨(j.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  let nextJ : Fin m → Fin m := fun j ↦ ⟨(j.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hband_prev : ∀ j w, band (prevJ j) w =
      annularSector 0 (ringRadius μ w) 1 (θ j - 2 * Real.pi / (m : ℝ)) (2 * Real.pi / (m : ℝ)) := by
    intro j w
    ext p
    simp only [band, mem_annularSector_iff, θ, prevJ]
    have hunit : unitDir (2 * Real.pi * (((j.1 + m - 1) % m : ℕ) : ℝ) / (m : ℝ)) =
        unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) := by
      by_cases hj0 : j.1 = 0
      · have hmod : (j.1 + m - 1) % m = m - 1 := by
          rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, hj0]
        have hsub : 2 * Real.pi * (((m - 1 : ℕ) : ℝ)) / (m : ℝ) =
            (2 * Real.pi * (0 : ℝ) / (m : ℝ) - 2 * Real.pi / (m : ℝ)) + 2 * Real.pi := by
          have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; simp
          rw [hm1]; field_simp [hmR.ne']; ring
        rw [hsub]
        ext k; fin_cases k
        · change unitDir _ 0 = unitDir _ 0; simp [Real.cos_add_two_pi]
        · change unitDir _ 1 = unitDir _ 1; simp [Real.sin_add_two_pi]
      · have hjpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
        have hmod : (j.1 + m - 1) % m = j.1 - 1 := by
          have h1 : j.1 + m - 1 = (j.1 - 1) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        congr 1
        have hj1 : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub hjpos]; simp
        rw [hj1]; field_simp [hmR.ne']
    rw [hunit]
  have hband_next : ∀ j w, band (nextJ j) w =
      annularSector 0 (ringRadius μ w) 1 (θ j + 2 * Real.pi / (m : ℝ)) (2 * Real.pi / (m : ℝ)) := by
    intro j w
    ext p
    simp only [band, mem_annularSector_iff, θ, nextJ]
    have hunit : unitDir (2 * Real.pi * (((j.1 + 1) % m : ℕ) : ℝ) / (m : ℝ)) =
        unitDir (2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ)) := by
      by_cases hj : j.1 + 1 = m
      · have hmod : (j.1 + 1) % m = 0 := by rw [hj, Nat.mod_self]
        rw [hmod]
        have hadd : 2 * Real.pi * (j.1 : ℝ) / (m : ℝ) + 2 * Real.pi / (m : ℝ) =
            2 * Real.pi * (0 : ℝ) / (m : ℝ) + 2 * Real.pi := by
          have hjm : (j.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hj
          field_simp [hmR.ne']; nlinarith
        rw [hadd]
        ext k; fin_cases k
        · change unitDir _ 0 = unitDir _ 0; simp
        · change unitDir _ 1 = unitDir _ 1; simp
      · have hmod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        congr 1
        push_cast; field_simp [hmR.ne']
    rw [hunit]
  let E : Fin m → Fin μ → Set (Fin n → Plane) := fun j i ↦
    if 91 ≤ i.1 then
      {ω | Set.range ω ∩ band (prevJ j) (i.1 - 90) = ∅} ∪
      {ω | Set.range ω ∩ band (nextJ j) (i.1 - 90) = ∅}
    else Set.univ
  have hE_meas : ∀ j i, MeasurableSet (E j i) := by
    intro j i
    dsimp only [E]
    split_ifs
    · refine MeasurableSet.union ?_ ?_
      · have : {ω : Fin n → Plane | Set.range ω ∩ band (prevJ j) (i.1 - 90) = ∅} =
            Set.univ.pi (fun _ : Fin n ↦ (band (prevJ j) (i.1 - 90))ᶜ) := by
          ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
        rw [this]
        exact MeasurableSet.univ_pi fun _ ↦ (hband_meas _ _).compl
      · have : {ω : Fin n → Plane | Set.range ω ∩ band (nextJ j) (i.1 - 90) = ∅} =
            Set.univ.pi (fun _ : Fin n ↦ (band (nextJ j) (i.1 - 90))ᶜ) := by
          ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
        rw [this]
        exact MeasurableSet.univ_pi fun _ ↦ (hband_meas _ _).compl
    · exact MeasurableSet.univ
  let E0 : Set (Fin n → Plane) := {ω | (0 : Plane) ∉ convexHull ℝ (Set.range ω)}
  have hE0_meas : MeasurableSet E0 :=
    ((isClosed_graph_convexHull 2 n).measurableSet.preimage
      (measurable_id.prodMk measurable_const)).compl
  have hmiss_pt : ∀ ω : Fin n → Plane, Set.range ω ⊆ unitDisk →
      Real.pi - volume.real (convexHull ℝ (Set.range ω)) ≤
        Real.pi * Set.indicator E0 (fun _ ↦ (1 : ℝ)) ω +
          ∑ j : Fin m, ∑ i : Fin μ,
            (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω hω
    classical
    by_cases h0in : ω ∈ E0
    · have hsum_nn : 0 ≤ ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Set.indicator_of_mem h0in, mul_one]
      linarith [measureReal_nonneg (μ := volume) (s := convexHull ℝ (Set.range ω))]
    · have h0mem : (0 : Plane) ∈ convexHull ℝ (Set.range ω) := by
        simpa [E0] using h0in
      rw [Set.indicator_of_notMem h0in, mul_zero, zero_add]
      have hcov : unitDisk \ convexHull ℝ (Set.range ω) ⊆
          ⋃ j : Fin m, ⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅ := by
        intro x ⟨hxD, hxK⟩
        have hxtile := unitDisk_subset_iUnion_tiles hm_pos hμ_pos hxD
        simp only [mem_iUnion] at hxtile ⊢
        obtain ⟨j, i, hxji⟩ := hxtile
        refine ⟨j, i, ?_⟩
        by_cases hωE : ω ∈ E j i
        · simp only [hωE, ↓reduceIte]; exact hxji
        · exfalso
          apply hxK
          dsimp only [E] at hωE
          have hi91 : 91 ≤ i.1 := by
            by_contra hlt; simp [hlt] at hωE
          simp only [hi91, ↓reduceIte, mem_union, mem_ofPred_eq, not_or] at hωE
          obtain ⟨p', hp'S, hp'B⟩ := Set.nonempty_iff_ne_empty.mpr hωE.1
          obtain ⟨q', hq'S, hq'B⟩ := Set.nonempty_iff_ne_empty.mpr hωE.2
          rw [hband_prev] at hp'B
          rw [hband_next] at hq'B
          let w : ℕ := i.1 - 90
          have hw_lt : w < μ := by omega
          have hRw_pos : 0 < ringRadius μ w := by
            apply Real.sqrt_pos.mpr
            rw [lt_max_iff]; right
            rw [sub_pos, div_lt_one hμR]
            exact_mod_cast hw_lt
          have hrad_le : ringRadius μ i.1 ≤ ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ)) := by
            have hcos_pos : 0 < Real.cos (3 * Real.pi / (m : ℝ)) := by
              refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
              · have : 0 < 3 * Real.pi / (m : ℝ) := by positivity
                linarith [Real.pi_pos]
              · rw [div_lt_iff₀ hmR]
                have hm6 : (6 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 6 < m)
                nlinarith [Real.pi_pos]
            have hsq_le : ringRadius μ i.1 ^ 2 ≤
                (ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ))) ^ 2 := by
              rw [mul_pow, ringRadius_sq hμ_pos i.2.le, ringRadius_sq hμ_pos hw_lt.le]
              have hsin_le : Real.sin (3 * Real.pi / (m : ℝ)) ^ 2 ≤
                  (3 * Real.pi / (m : ℝ)) ^ 2 := by
                have h1 := Real.sin_le (show 0 ≤ 3 * Real.pi / (m : ℝ) by positivity)
                have h2 : 0 ≤ Real.sin (3 * Real.pi / (m : ℝ)) := by
                  refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
                  rw [div_le_iff₀ hmR]
                  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
                  nlinarith [Real.pi_pos]
                nlinarith
              have hcos_sq : Real.cos (3 * Real.pi / (m : ℝ)) ^ 2 =
                  1 - Real.sin (3 * Real.pi / (m : ℝ)) ^ 2 := by
                linarith [Real.sin_sq_add_cos_sq (3 * Real.pi / (m : ℝ))]
              rw [hcos_sq]
              have h9pi : 9 * Real.pi ^ 2 < 90 := by
                have := Real.pi_lt_d2
                nlinarith [Real.pi_pos]
              have hw_eq : (w : ℝ) = (i.1 : ℝ) - 90 := by
                dsimp only [w]; exact Nat.cast_sub (by omega)
              have h1w_le : 1 - (w : ℝ) / (μ : ℝ) ≤ 1 := by
                have : 0 ≤ (w : ℝ) / (μ : ℝ) := by positivity
                linarith
              have hsin_bound : (1 - (w : ℝ) / (μ : ℝ)) * Real.sin (3 * Real.pi / (m : ℝ)) ^ 2 ≤
                  90 / (μ : ℝ) := by
                calc (1 - (w : ℝ) / (μ : ℝ)) * Real.sin (3 * Real.pi / (m : ℝ)) ^ 2
                    ≤ 1 * (3 * Real.pi / (m : ℝ)) ^ 2 :=
                      mul_le_mul h1w_le hsin_le (sq_nonneg _) zero_le_one
                  _ = 9 * Real.pi ^ 2 / (μ : ℝ) := by
                      have hμeq : (μ : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast rfl
                      rw [hμeq]; ring
                  _ ≤ 90 / (μ : ℝ) := div_le_div_of_nonneg_right h9pi.le hμR.le
              have hdiff : (1 - (w : ℝ) / (μ : ℝ)) - (1 - (i.1 : ℝ) / (μ : ℝ)) = 90 / (μ : ℝ) := by
                rw [hw_eq]; field_simp [hμR.ne']; ring
              nlinarith
            nlinarith [ringRadius_nonneg μ i.1, mul_nonneg hRw_pos.le hcos_pos.le]
          have hx_sec : x ∈ annularSector 0 0 (ringRadius μ w * Real.cos (3 * Real.pi / (m : ℝ)))
              (θ j) (2 * Real.pi / (m : ℝ)) := by
            rw [mem_annularSector_iff] at hxji ⊢
            exact ⟨dist_nonneg, hxji.2.1.trans hrad_le, hxji.2.2⟩
          have hx_tri := mem_convexHull_sector_triangle hm hRw_pos hp'B hq'B hx_sec
          have hsub_tri : convexHull ℝ ({0, p', q'} : Set Plane) ⊆ convexHull ℝ (Set.range ω) := by
            refine convexHull_min ?_ (convex_convexHull ℝ _)
            intro y hy
            simp only [mem_insert_iff, mem_singleton_iff] at hy
            rcases hy with rfl | rfl | rfl
            · exact h0mem
            · exact subset_convexHull ℝ _ hp'S
            · exact subset_convexHull ℝ _ hq'S
          exact hsub_tri hx_tri
      have hK_sub : convexHull ℝ (Set.range ω) ⊆ unitDisk :=
        convexHull_min hω convex_unitDisk
      have hK_meas : MeasurableSet (convexHull ℝ (Set.range ω)) :=
        (isClosed_graph_convexHull 2 n).measurableSet.preimage
          (measurable_const.prodMk measurable_id)
      have hdiff_vol : Real.pi - volume.real (convexHull ℝ (Set.range ω)) =
          volume.real (unitDisk \ convexHull ℝ (Set.range ω)) := by
        rw [← volume_real_unitDisk]
        exact (measureReal_sdiff (μ := volume) hK_sub hK_meas
          volume_unitDisk_ne_top).symm
      rw [hdiff_vol]
      calc volume.real (unitDisk \ convexHull ℝ (Set.range ω))
          ≤ volume.real (⋃ j : Fin m, ⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅) :=
            measureReal_mono hcov (by
              refine ne_top_of_le_ne_top volume_unitDisk_ne_top (measure_mono ?_)
              intro y hy
              simp only [mem_iUnion] at hy
              obtain ⟨j, i, hy'⟩ := hy
              by_cases hωE : ω ∈ E j i
              · simp only [hωE, ↓reduceIte] at hy'
                rw [mem_unitDisk_iff]
                rw [mem_annularSector_iff, dist_zero_right] at hy'
                have hr1 : ringRadius μ i.1 ≤ 1 := by
                  have : ringRadius μ i.1 ^ 2 ≤ 1 := by
                    rw [ringRadius_sq hμ_pos i.2.le]
                    have : (0 : ℝ) ≤ (i.1 : ℝ) / (μ : ℝ) := by positivity
                    linarith
                  nlinarith [ringRadius_nonneg μ i.1]
                exact hy'.2.1.trans hr1
              · simp only [hωE, ↓reduceIte] at hy'; exact False.elim hy')
        _ ≤ ∑ j : Fin m, volume.real (⋃ i : Fin μ, if ω ∈ E j i then tile j i else ∅) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ j : Fin m, ∑ i : Fin μ, volume.real (if ω ∈ E j i then tile j i else ∅) :=
            Finset.sum_le_sum fun j _ ↦ measureReal_iUnion_fintype_le _
        _ = ∑ j : Fin m, ∑ i : Fin μ,
              (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases h : ω ∈ E j i
            · simp only [h, ↓reduceIte, Set.indicator_of_mem h, mul_one, htile_area j i]
            · simp only [h, ↓reduceIte, Set.indicator_of_notMem h, mul_zero, measureReal_empty]
  have hint_area := integrable_volume_real_convexHull measurableSet_unitDisk convex_unitDisk
    volume_unitDisk_ne_zero volume_unitDisk_ne_top n
  have hint_lhs : Integrable (fun ω : Fin n → Plane ↦
      Real.pi - volume.real (convexHull ℝ (Set.range ω))) (iidUniformMeasure unitDisk n) :=
    (integrable_const Real.pi).sub hint_area
  have hint_E0 : Integrable (fun ω : Fin n → Plane ↦
      Real.pi * Set.indicator E0 (fun _ ↦ (1 : ℝ)) ω) (iidUniformMeasure unitDisk n) :=
    (Integrable.indicator (integrable_const (1 : ℝ)) hE0_meas).const_mul Real.pi
  have hint_E : ∀ j i, Integrable (fun ω : Fin n → Plane ↦
      (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitDisk n) := fun j i ↦
    (Integrable.indicator (integrable_const (1 : ℝ)) (hE_meas j i)).const_mul _
  have hint_rhs : Integrable (fun ω : Fin n → Plane ↦
      Real.pi * Set.indicator E0 (fun _ ↦ (1 : ℝ)) ω +
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitDisk n) :=
    hint_E0.add (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i)
  have hint_le : Real.pi - expectedConvexHullArea unitDisk n ≤
      Real.pi * (iidUniformMeasure unitDisk n).real E0 +
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / (n : ℝ)) * (iidUniformMeasure unitDisk n).real (E j i) := by
    have h1 := integral_mono_ae hint_lhs hint_rhs
      ((ae_range_subset_iidUniformMeasure measurableSet_unitDisk volume_unitDisk_ne_zero
        volume_unitDisk_ne_top n).mono hmiss_pt)
    rw [integral_sub (integrable_const Real.pi) hint_area, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, ← expectedConvexHullArea_eq] at h1
    rw [integral_add hint_E0 (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun i _ ↦ hint_E j i)] at h1
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) hE0_meas, smul_eq_mul, mul_one] at h1
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i] at h1
    have hsum_eq : ∑ j : Fin m, ∫ ω, ∑ i : Fin μ,
        (Real.pi / (n : ℝ)) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω
        ∂(iidUniformMeasure unitDisk n) =
        ∑ j : Fin m, ∑ i : Fin μ,
          (Real.pi / (n : ℝ)) * (iidUniformMeasure unitDisk n).real (E j i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hint_E j i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hE_meas j i), smul_eq_mul, mul_one]
    rwa [hsum_eq] at h1
  have hsec_bound : ∀ j : Fin m,
      ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i) ≤ 95 := by
    intro j
    have hterm : ∀ i : Fin μ,
        (iidUniformMeasure unitDisk n).real (E j i) ≤
          if 91 ≤ i.1 then 2 * Real.exp (-((i.1 - 90 : ℕ) : ℝ)) else 1 := by
      intro i
      dsimp only [E]
      split_ifs with hi
      · have hle := measureReal_union_le (μ := iidUniformMeasure unitDisk n)
          {ω | Set.range ω ∩ band (prevJ j) (i.1 - 90) = ∅}
          {ω | Set.range ω ∩ band (nextJ j) (i.1 - 90) = ∅}
        rw [iidUniformMeasure_disjoint_range measurableSet_unitDisk (hband_meas _ _)
            volume_unitDisk_ne_zero volume_unitDisk_ne_top n,
          iidUniformMeasure_disjoint_range measurableSet_unitDisk (hband_meas _ _)
            volume_unitDisk_ne_zero volume_unitDisk_ne_top n,
          hband_area _ _ (by omega), hband_area _ _ (by omega), volume_real_unitDisk] at hle
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hdiv : ((i.1 - 90 : ℕ) : ℝ) * Real.pi / (n : ℝ) / Real.pi =
            ((i.1 - 90 : ℕ) : ℝ) / (n : ℝ) := by field_simp [hpi]
        rw [hdiv] at hle
        have hx1 : ((i.1 - 90 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : i.1 - 90 ≤ n := by
            have h1 : μ ≤ n := by rw [hn_eq]; exact Nat.le_mul_of_pos_left μ hm_pos
            omega
          exact_mod_cast this
        have hexp := one_sub_pow_le_exp_neg hx1 n
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hmul : -((n : ℝ)) * (((i.1 - 90 : ℕ) : ℝ) / (n : ℝ)) = -((i.1 - 90 : ℕ) : ℝ) := by
          field_simp [hn_pos.ne']
        rw [hmul] at hexp
        linarith
      · exact measureReal_le_one
    calc ∑ i : Fin μ, (iidUniformMeasure unitDisk n).real (E j i)
        ≤ ∑ i : Fin μ, (if 91 ≤ i.1 then 2 * Real.exp (-((i.1 - 90 : ℕ) : ℝ)) else 1) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ∑ k ∈ Finset.range μ, (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 1) :=
          Fin.sum_univ_eq_sum_range
            (fun k ↦ if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 1) μ
      _ ≤ 91 + 2 * ∑ t ∈ Finset.range μ, Real.exp (-((t + 1 : ℕ) : ℝ)) := by
          have hsplit : ∑ k ∈ Finset.range μ,
              (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 1) ≤
              ∑ k ∈ Finset.range μ, (if k < 91 then (1 : ℝ) else 0) +
              ∑ k ∈ Finset.range μ,
                (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hk : 91 ≤ k
            · have hk' : ¬ k < 91 := by omega
              simp [hk, hk']
            · have hk' : k < 91 := by omega
              simp [hk, hk']
          have hfirst : ∑ k ∈ Finset.range μ, (if k < 91 then (1 : ℝ) else 0) ≤ 91 := by
            calc ∑ k ∈ Finset.range μ, (if k < 91 then (1 : ℝ) else 0)
                = ((Finset.range μ).filter (· < 91)).card := by simp [Finset.sum_boole]
              _ ≤ (Finset.range 91).card := by
                  exact_mod_cast Finset.card_le_card fun k hk ↦ by
                    rw [Finset.mem_range]; exact (Finset.mem_filter.mp hk).2
              _ = 91 := by simp
          have hsecond : ∑ k ∈ Finset.range μ,
              (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) ≤
              2 * ∑ t ∈ Finset.range μ, Real.exp (-((t + 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            have hle_ext : ∑ k ∈ Finset.range μ,
                (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) ≤
                ∑ k ∈ Finset.range (μ + 91),
                  (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun k _ _ ↦ ?_
              split_ifs <;> positivity
            have heq_shift : ∑ k ∈ Finset.range (μ + 91),
                (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) =
                ∑ t ∈ Finset.range μ, 2 * Real.exp (-((t + 1 : ℕ) : ℝ)) := by
              rw [add_comm, Finset.sum_range_add]
              have h0 : ∑ k ∈ Finset.range 91,
                  (if 91 ≤ k then 2 * Real.exp (-((k - 90 : ℕ) : ℝ)) else 0) = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have : ¬ 91 ≤ k := by rw [Finset.mem_range] at hk; omega
                simp [this]
              rw [h0, zero_add]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              have h1 : 91 ≤ 91 + t := by omega
              have h2 : 91 + t - 90 = t + 1 := by omega
              simp [h1, h2]
            exact hle_ext.trans_eq heq_shift
          linarith
      _ ≤ 91 + 2 * 1 := by linarith [sum_exp_neg_succ_le μ]
      _ ≤ 95 := by norm_num
  have hsum_total : ∑ j : Fin m, ∑ i : Fin μ,
      (Real.pi / (n : ℝ)) * (iidUniformMeasure unitDisk n).real (E j i) ≤
      95 / (m : ℝ) ^ 2 * Real.pi := by
    have hfactor : ∀ j : Fin m, ∑ i : Fin μ,
        (Real.pi / (n : ℝ)) * (iidUniformMeasure unitDisk n).real (E j i) ≤
        (Real.pi / (n : ℝ)) * 95 := fun j ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsec_bound j) (by positivity)
    calc ∑ j : Fin m, ∑ i : Fin μ,
            (Real.pi / (n : ℝ)) * (iidUniformMeasure unitDisk n).real (E j i)
        ≤ ∑ _j : Fin m, (Real.pi / (n : ℝ)) * 95 := Finset.sum_le_sum fun j _ ↦ hfactor j
      _ = (m : ℝ) * ((Real.pi / (n : ℝ)) * 95) := by simp
      _ = 95 / (m : ℝ) ^ 2 * Real.pi := by
          have hneq : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
          rw [hneq]; field_simp [hmR.ne']
  have hE0_le : Real.pi * (iidUniformMeasure unitDisk n).real E0 ≤
      4 * (3 / 4 : ℝ) ^ n * Real.pi := by
    have := prob_zero_not_mem_convexHull_unitDisk n
    nlinarith [Real.pi_pos]
  linarith

/-- Elementary exponential-vs-polynomial bound `(3 / 4) ^ n ≤ 64 / n` for all `n ≥ 1`. -/
private theorem three_fourths_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (3 / 4 : ℝ) ^ n ≤ 64 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (3 / 4 : ℝ) ^ n = (1 - (1 / 4 : ℝ)) ^ n := by norm_num
  rw [h1]
  have h2 := one_sub_pow_le_exp_neg (x := (1 / 4 : ℝ)) (by norm_num) n
  have h3 : Real.exp (-(n : ℝ) * (1 / 4)) ≤ 4 / (n : ℝ) := by
    have hexp : (n : ℝ) / 4 ≤ Real.exp ((n : ℝ) / 4) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / 4)]
    rw [show -(n : ℝ) * (1 / 4) = -((n : ℝ) / 4) by ring, Real.exp_neg,
      inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    simpa [one_div] using hexp
  have h4 : 4 / (n : ℝ) ≤ 64 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  exact h2.trans (h3.trans h4)

/-- Expected area bound for the convex hull of `n` i.i.d. uniform points in `unitDisk`:
`expectedConvexHullArea unitDisk n ≥ (1 - 1500 * n ^ (-2 / 3)) * π` for all `n ≥ 1`. -/
theorem expectedConvexHullArea_unitDisk_ge (n : ℕ) :
    (1 - (if n = 0 then (1 : ℝ) else 1500 * (n : ℝ) ^ (-(2 : ℝ) / 3))) * Real.pi ≤
      expectedConvexHullArea unitDisk n := by
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte, sub_self, zero_mul]
    rw [expectedConvexHullArea_eq]
    exact integral_nonneg fun _ ↦ measureReal_nonneg
  · simp only [hn0, ↓reduceIte]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    by_cases hsmall : n < 343
    · have hle1 : (1 : ℝ) ≤ 1500 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        have h1 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ 1500 := by
          have hn_le : (n : ℝ) ≤ 343 := by exact_mod_cast hsmall.le
          have hpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (343 : ℝ) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hnR.le hn_le (by norm_num)
          have h343 : (343 : ℝ) ^ ((2 : ℝ) / 3) ≤ 343 := by
            calc (343 : ℝ) ^ ((2 : ℝ) / 3) ≤ (343 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 343 := Real.rpow_one 343
          linarith
        rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hnR.le]
        rw [← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hnR _)]
        exact h1
      have hnonpos : (1 - 1500 * (n : ℝ) ^ (-(2 : ℝ) / 3)) * Real.pi ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le
      have hnn : 0 ≤ expectedConvexHullArea unitDisk n := by
        rw [expectedConvexHullArea_eq]
        exact integral_nonneg fun _ ↦ measureReal_nonneg
      exact hnonpos.trans hnn
    · push Not at hsmall
      let m : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 3))
      have hm7 : 7 ≤ m := by
        refine Nat.le_floor ?_
        have h7 : (7 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by
          norm_num; exact_mod_cast hsmall
        calc (7 : ℝ) = ((7 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h7 (by norm_num)
      have hm_cube_le : m ^ 3 ≤ n := by
        have h1 : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
        have h2 : (m : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) h1 3
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le] at h2
        norm_num at h2
        exact_mod_cast h2
      have hm_ge : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ (m : ℝ) := by
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        linarith
      have harea_mono := expectedConvexHullArea_mono measurableSet_unitDisk convex_unitDisk
        volume_unitDisk_ne_zero volume_unitDisk_ne_top hm_cube_le
      have hcube := expectedConvexHullArea_unitDisk_cube hm7
      have hterm1 : 95 / (m : ℝ) ^ 2 ≤ 380 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        have hpos1 : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) / 2 := by positivity
        have hsq : ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 2 ≤ (m : ℝ) ^ 2 :=
          pow_le_pow_left₀ hpos1.le hm_ge 2
        have hsq_eq : ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) / 4 := by
          rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
          norm_num
        rw [hsq_eq] at hsq
        have hpos2 : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) / 4 := by positivity
        have hdiv : 95 / (m : ℝ) ^ 2 ≤ 95 / ((n : ℝ) ^ ((2 : ℝ) / 3) / 4) :=
          div_le_div_of_nonneg_left (by norm_num) hpos2 hsq
        have heq : 95 / ((n : ℝ) ^ ((2 : ℝ) / 3) / 4) = 380 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hnR.le]
          ring
        linarith
      have hterm2 : 4 * (3 / 4 : ℝ) ^ (m ^ 3) ≤ 1120 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
        have hmc1 : 1 ≤ m ^ 3 := by
          have : 1 ≤ m := by omega
          exact one_le_pow₀ this
        have h1 := three_fourths_pow_le hmc1
        have hmc_ge : (n : ℝ) / 8 ≤ (m ^ 3 : ℕ) := by
          have hpow : ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 3 ≤ (m : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hm_ge 3
          have heq : ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ 3 = (n : ℝ) / 8 := by
            rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR.le]
            norm_num
          rw [heq] at hpow
          exact_mod_cast hpow
        have h2 : 64 / ((m ^ 3 : ℕ) : ℝ) ≤ 512 / (n : ℝ) := by
          have h3 : 64 / ((m ^ 3 : ℕ) : ℝ) ≤ 64 / ((n : ℝ) / 8) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmc_ge
          linarith
        have h3 : 512 / (n : ℝ) ≤ 280 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
          have hn2 : (n : ℝ) ^ ((1 : ℝ) / 3) ≥ 7 := by
            have h7 : (7 : ℝ) ^ (3 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hsmall
            calc (7 : ℝ) = ((7 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
                  rw [← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h7 (by norm_num)
          have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
            rw [← Real.rpow_add hnR]; norm_num
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hnR.le, ← div_eq_mul_inv,
            div_le_div_iff₀ hnR (Real.rpow_pos_of_pos hnR _)]
          nlinarith [Real.rpow_pos_of_pos hnR ((2 : ℝ) / 3)]
        linarith
      have hcomb : 95 / (m : ℝ) ^ 2 + 4 * (3 / 4 : ℝ) ^ (m ^ 3) ≤
          1500 * (n : ℝ) ^ (-(2 : ℝ) / 3) := by linarith
      have hfinal : (1 - 1500 * (n : ℝ) ^ (-(2 : ℝ) / 3)) * Real.pi ≤
          (1 - (95 / (m : ℝ) ^ 2 + 4 * (3 / 4 : ℝ) ^ (m ^ 3))) * Real.pi :=
        mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
      exact hfinal.trans (hcube.trans harea_mono)

/-- **Theorem 2.3** (`theorem:area`, `main.tex:387-393`):
The expected number of vertices of the convex hull of `n` points chosen uniformly and independently
from the unit disk is `O(n^{1/3})`. -/
theorem theorem_area :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      expectedConvexHullVertices unitDisk n ≤ C * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  refine ⟨4500, by norm_num, fun n ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1500 * (k : ℝ) ^ (-(2 : ℝ) / 3)
  have harea : ∀ k : ℕ, (1 - f k) * volume.real unitDisk ≤ expectedConvexHullArea unitDisk k := by
    intro k
    rw [volume_real_unitDisk]
    exact expectedConvexHullArea_unitDisk_ge k
  have hefron := lemma_area_to_vertices convex_unitDisk isBounded_unitDisk
    measurableSet_unitDisk (by rw [volume_unitDisk]; exact ENNReal.ofReal_pos.mpr Real.pi_pos)
    harea n
  cases n with
  | zero =>
    simpa [f] using hefron
  | succ m =>
    cases m with
    | zero =>
      change expectedConvexHullVertices unitDisk 1 ≤ 4500 * ((1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
      change expectedConvexHullVertices unitDisk 1 ≤ ((1 : ℕ) : ℝ) * f (1 / 2) at hefron
      simp only [f, Nat.reduceDiv, ↓reduceIte, Nat.cast_one, mul_one] at hefron
      rw [Nat.cast_one, Real.one_rpow, mul_one]
      linarith
    | succ k =>
      have hhalf_ne : (k + 2) / 2 ≠ 0 := by omega
      have hhalf_ge : ((k + 2 : ℕ) : ℝ) / 3 ≤ (((k + 2) / 2 : ℕ) : ℝ) := by
        have h1 : k + 2 ≤ 3 * ((k + 2) / 2) := by omega
        have h2 : ((k + 2 : ℕ) : ℝ) ≤ 3 * (((k + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hhalf_pos : (0 : ℝ) < (((k + 2) / 2 : ℕ) : ℝ) := by positivity
      have hf_le : f ((k + 2) / 2) ≤ 4500 * ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
        simp only [f, hhalf_ne, ↓reduceIte]
        have hpow : (((k + 2 : ℕ) : ℝ) / 3) ^ ((2 : ℝ) / 3) ≤
            (((k + 2) / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hhalf_ge (by norm_num)
        have hdiv_pow : (((k + 2 : ℕ) : ℝ) / 3) ^ ((2 : ℝ) / 3) =
            ((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((2 : ℝ) / 3) :=
          Real.div_rpow hn_pos.le (by norm_num) _
        have h3le : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
          calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        have hinv : (((k + 2) / 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) ≤
            3 * ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hhalf_pos.le,
            Real.rpow_neg hn_pos.le]
          have hpos_den : 0 < ((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / 3 := by positivity
          have hstep : ((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / 3 ≤
              (((k + 2) / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
            calc ((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / 3
                ≤ ((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / (3 : ℝ) ^ ((2 : ℝ) / 3) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) h3le
              _ ≤ (((k + 2) / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by rwa [← hdiv_pow]
          calc ((((k + 2) / 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))⁻¹
              ≤ (((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) / 3)⁻¹ :=
                inv_anti₀ hpos_den hstep
            _ = 3 * (((k + 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))⁻¹ := by ring
        linarith
      calc expectedConvexHullVertices unitDisk (k + 2)
          ≤ ((k + 2 : ℕ) : ℝ) * f ((k + 2) / 2) := hefron
        _ ≤ ((k + 2 : ℕ) : ℝ) * (4500 * ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hf_le hn_pos.le
        _ = 4500 * ((k + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
            have h1 : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) =
                ((k + 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
              conv_lhs => arg 1; rw [← Real.rpow_one ((k + 2 : ℕ) : ℝ)]
              rw [← Real.rpow_add hn_pos]
              norm_num
            linarith

end Papers.arxiv_1111_5340
