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

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Complexity of the Random Convex Hull in a Unit Square (Lemma 2.4)

This module proves **Lemma 2.4** (`lemma:vertices:square`, `main.tex:508-514`)—the expected number
of vertices of the convex hull of `n` i.i.d. uniform points in the unit square is `O(log n)`—and
establishes affine invariance of `expectedConvexHullVertices` in the plane.

## Main results

* `prob_avoid_subset`, `sum_exp_grid_bound`: shared uniform-avoidance and grid-sum helpers.
* `expectedConvexHullArea_unitSquare_ge` and `lemma_vertices_square`: Lemma 2.4.
* `volume_image_affineEquiv`, `measurePreserving_uniformMeasure_affineEquiv`,
  `expectedConvexHullVertices_image_affineEquiv`: affine invariance of `expectedConvexHullVertices`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_1111_5340

/-! ### Part 1: Unit square tiling and Lemma 2.4 -/

/-- Closed axis-aligned box `[a, b] × [c, d]` in `Plane`. -/
private def planeBox (a b c d : ℝ) : Set Plane :=
  {p : Plane | p 0 ∈ Icc a b ∧ p 1 ∈ Icc c d}

private theorem isClosed_planeBox (a b c d : ℝ) : IsClosed (planeBox a b c d) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

private theorem measurableSet_planeBox (a b c d : ℝ) : MeasurableSet (planeBox a b c d) :=
  (isClosed_planeBox a b c d).measurableSet

private theorem volume_planeBox (a b c d : ℝ) :
    volume (planeBox a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) :=
  EuclideanGeometry.volume_box a b c d

private theorem volume_real_planeBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (planeBox a b c d) = (b - a) * (d - c) := by
  rw [Measure.real, volume_planeBox, ← ENNReal.ofReal_mul (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

private theorem planeBox_subset_unitSquare {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 1) :
    planeBox a b c d ⊆ unitSquare := by
  intro p hp
  rw [mem_unitSquare_iff]
  exact ⟨⟨ha.trans hp.1.1, hp.1.2.trans hb⟩, ⟨hc.trans hp.2.1, hp.2.2.trans hd⟩⟩

/-- The `(j, i)`-th cell of the `n × n` grid tiling of `unitSquare`. -/
private noncomputable def sqCell (n : ℕ) (j i : Fin n) : Set Plane :=
  planeBox ((j.1 : ℝ) / n) (((j.1 : ℝ) + 1) / n) ((i.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n)

private theorem unitSquare_subset_iUnion_sqCell {n : ℕ} (hn : 0 < n) :
    unitSquare ⊆ ⋃ j : Fin n, ⋃ i : Fin n, sqCell n j i := by
  intro p hp
  rw [mem_unitSquare_iff] at hp
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hcoord : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
      ∃ k : Fin n, x ∈ Icc ((k.1 : ℝ) / n) (((k.1 : ℝ) + 1) / n) := by
    intro x hx
    let k : ℕ := min (Nat.floor ((n : ℝ) * x)) (n - 1)
    have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hnR]
      have hle : (k : ℝ) ≤ (Nat.floor ((n : ℝ) * x) : ℝ) := by
        exact_mod_cast min_le_left _ _
      exact (hle.trans (Nat.floor_le (mul_nonneg hnR.le hx.1))).trans (by ring_nf; rfl)
    · rw [le_div_iff₀ hnR]
      change x * (n : ℝ) ≤ (k : ℝ) + 1
      by_cases hfl : Nat.floor ((n : ℝ) * x) < n - 1
      · have hk_eq : k = Nat.floor ((n : ℝ) * x) := min_eq_left hfl.le
        rw [hk_eq]
        have hlt := Nat.lt_floor_add_one ((n : ℝ) * x)
        linarith
      · have hk_eq : k = n - 1 := min_eq_right (by omega)
        have hkn : ((k : ℝ) + 1) = (n : ℝ) := by
          rw [hk_eq, Nat.cast_sub hn]; simp
        rw [hkn]
        nlinarith [hx.2]
  obtain ⟨j, hj⟩ := hcoord (p 0) hp.1
  obtain ⟨i, hi⟩ := hcoord (p 1) hp.2
  exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hj, hi⟩⟩

/-- Four-quadrant capture lemma: if `S` hits all four corner boxes around `sqCell n j i`, then the
entire cell lies in `convexHull ℝ S`. -/
private theorem sqCell_subset_convexHull_of_four {n : ℕ} (hn : 0 < n) {j i : Fin n}
    {S : Set Plane}
    (hBL : (S ∩ planeBox 0 ((j.1 : ℝ) / n) 0 ((i.1 : ℝ) / n)).Nonempty)
    (hBR : (S ∩ planeBox (((j.1 : ℝ) + 1) / n) 1 0 ((i.1 : ℝ) / n)).Nonempty)
    (hTL : (S ∩ planeBox 0 ((j.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n) 1).Nonempty)
    (hTR : (S ∩ planeBox (((j.1 : ℝ) + 1) / n) 1 (((i.1 : ℝ) + 1) / n) 1).Nonempty) :
    sqCell n j i ⊆ convexHull ℝ S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨aBL, haBLS, haBL⟩ := hBL
  obtain ⟨aBR, haBRS, haBR⟩ := hBR
  obtain ⟨aTL, haTLS, haTL⟩ := hTL
  obtain ⟨aTR, haTRS, haTR⟩ := hTR
  have hconv := convex_convexHull ℝ S
  intro p hp
  have hx_lt : (j.1 : ℝ) / n < ((j.1 : ℝ) + 1) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hy_lt : (i.1 : ℝ) / n < ((i.1 : ℝ) + 1) / n :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hB_dx : 0 < aBR 0 - aBL 0 := by linarith [haBL.1.2, haBR.1.1]
  have hT_dx : 0 < aTR 0 - aTL 0 := by linarith [haTL.1.2, haTR.1.1]
  let tB : ℝ := (p 0 - aBL 0) / (aBR 0 - aBL 0)
  have htB0 : 0 ≤ tB := div_nonneg (by linarith [haBL.1.2, hp.1.1]) hB_dx.le
  have htB1 : tB ≤ 1 := (div_le_one hB_dx).mpr (by linarith [haBR.1.1, hp.1.2])
  let qB : Plane := (1 - tB) • aBL + tB • aBR
  have hqB_mem : qB ∈ convexHull ℝ S :=
    hconv (subset_convexHull ℝ S haBLS) (subset_convexHull ℝ S haBRS)
      (by linarith) htB0 (by ring)
  have hqB0 : qB 0 = p 0 := by
    simp only [qB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tB]
    field_simp [hB_dx.ne']; ring
  have hqB1 : qB 1 ≤ (i.1 : ℝ) / n := by
    simp only [qB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [haBL.2.2, haBR.2.2, htB0, htB1]
  let tT : ℝ := (p 0 - aTL 0) / (aTR 0 - aTL 0)
  have htT0 : 0 ≤ tT := div_nonneg (by linarith [haTL.1.2, hp.1.1]) hT_dx.le
  have htT1 : tT ≤ 1 := (div_le_one hT_dx).mpr (by linarith [haTR.1.1, hp.1.2])
  let qT : Plane := (1 - tT) • aTL + tT • aTR
  have hqT_mem : qT ∈ convexHull ℝ S :=
    hconv (subset_convexHull ℝ S haTLS) (subset_convexHull ℝ S haTRS)
      (by linarith) htT0 (by ring)
  have hqT0 : qT 0 = p 0 := by
    simp only [qT, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tT]
    field_simp [hT_dx.ne']; ring
  have hqT1 : ((i.1 : ℝ) + 1) / n ≤ qT 1 := by
    simp only [qT, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [haTL.2.1, haTR.2.1, htT0, htT1]
  have hdy : 0 < qT 1 - qB 1 := by linarith
  let s : ℝ := (p 1 - qB 1) / (qT 1 - qB 1)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hp.2.1]) hdy.le
  have hs1 : s ≤ 1 := (div_le_one hdy).mpr (by linarith [hp.2.2])
  have hp_eq : p = (1 - s) • qB + s • qT := by
    ext k
    fin_cases k
    · change p 0 = ((1 - s) • qB + s • qT) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqB0, hqT0]; ring
    · change p 1 = ((1 - s) • qB + s • qT) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
      field_simp [hdy.ne']; ring
  rw [hp_eq]
  exact hconv hqB_mem hqT_mem (by linarith) hs0 (by ring)

/-- Probability that an i.i.d. uniform sample of `n` points in a measurable set `C` avoids a
measurable subset `A ⊆ C`. -/
theorem prob_avoid_subset {d : ℕ} {C A : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞)
    (hA : MeasurableSet A) (hAC : A ⊆ C) (n : ℕ) :
    (iidUniformMeasure C n).real {ω | Set.range ω ∩ A = ∅} =
      (1 - volume.real A / volume.real C) ^ n := by
  have hvolC_pos : 0 < volume.real C := ENNReal.toReal_pos h0 htop
  have hvolA_ne_top : volume A ≠ ∞ := ne_top_of_le_ne_top htop (measure_mono hAC)
  have hvolA_le : volume.real A ≤ volume.real C := measureReal_mono hAC htop
  have hev : {ω : Fin n → EuclideanSpace ℝ (Fin d) | Set.range ω ∩ A = ∅} =
      Set.univ.pi (fun _ : Fin n ↦ Aᶜ) := by
    ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
  have : IsProbabilityMeasure (uniformMeasure C) := isProbabilityMeasure_uniformMeasure h0 htop
  have h1 : uniformMeasure C Aᶜ = ENNReal.ofReal (1 - volume.real A / volume.real C) := by
    rw [uniformMeasure_apply hC, Set.inter_comm,
      show Aᶜ ∩ C = C \ A by ext x; simp [and_comm],
      measure_sdiff hAC hA.nullMeasurableSet hvolA_ne_top]
    have hsub : volume C - volume A = ENNReal.ofReal (volume.real C - volume.real A) := by
      rw [Measure.real, Measure.real, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal htop, ENNReal.ofReal_toReal hvolA_ne_top]
    rw [hsub, ← ENNReal.ofReal_toReal htop, ← Measure.real,
      ← ENNReal.ofReal_inv_of_pos hvolC_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hvolC_pos.le)]
    congr 1; field_simp [hvolC_pos.ne']
  rw [Measure.real, hev, iidUniformMeasure_eq_pi, Measure.pi_pi]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnn : 0 ≤ 1 - volume.real A / volume.real C := by
    rw [sub_nonneg, div_le_one hvolC_pos]; exact hvolA_le
  rw [← ENNReal.ofReal_pow hnn, ENNReal.toReal_ofReal (pow_nonneg hnn n)]

/-- Harmonic-exponential double sum bound:
`∑_{j=1}^{n-1} ∑_{i=1}^{n-1} exp(-j*i/n) ≤ n * (log n + 2)`. -/
theorem sum_exp_grid_bound {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico 1 n,
      Real.exp (-((j : ℝ) * (i : ℝ)) / (n : ℝ)) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hinner : ∀ j ∈ Finset.Ico 1 n,
      ∑ i ∈ Finset.Ico 1 n, Real.exp (-((j : ℝ) * (i : ℝ)) / (n : ℝ)) ≤
        1 + (n : ℝ) / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      positivity
    have hr : 0 < (j : ℝ) / (n : ℝ) := div_pos hj_pos hnR
    have hsub : Finset.Ico 1 n ⊆ Finset.range n := fun i hi ↦
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    calc ∑ i ∈ Finset.Ico 1 n, Real.exp (-((j : ℝ) * (i : ℝ)) / (n : ℝ))
        = ∑ i ∈ Finset.Ico 1 n, Real.exp (-(i : ℝ) * ((j : ℝ) / (n : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; ring
      _ ≤ ∑ i ∈ Finset.range n, Real.exp (-(i : ℝ) * ((j : ℝ) / (n : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      _ ≤ 1 + 1 / ((j : ℝ) / (n : ℝ)) := sum_exp_neg_mul_le hr n
      _ = 1 + (n : ℝ) / (j : ℝ) := by field_simp [hj_pos.ne', hnR.ne']
  calc ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico 1 n,
        Real.exp (-((j : ℝ) * (i : ℝ)) / (n : ℝ))
      ≤ ∑ j ∈ Finset.Ico 1 n, (1 + (n : ℝ) / (j : ℝ)) := Finset.sum_le_sum hinner
    _ = ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) + (n : ℝ) * ∑ j ∈ Finset.Ico 1 n, (1 / (j : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ (n : ℝ) + (n : ℝ) * (Real.log (n : ℝ) + 1) := by
        have h1 : ∑ _j ∈ Finset.Ico 1 n, (1 : ℝ) ≤ (n : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le n 1
        have h2 : ∑ j ∈ Finset.Ico 1 n, (1 / (j : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
          have heq : ∑ j ∈ Finset.Ico 1 n, (1 / (j : ℝ)) =
              ∑ k ∈ Finset.range (n - 1), (1 / ((k : ℝ) + 1)) := by
            refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Ico] at hj
              rw [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ h
              simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
              dsimp only at h; omega
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_range] at hk
              refine ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
              dsimp only; omega
            · intro j hj
              rw [Finset.mem_Ico] at hj
              have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
                rw [Nat.cast_sub hj.1]; simp
              rw [hcast]
          rw [heq]
          have hsub : Finset.range (n - 1) ⊆ Finset.range n :=
            Finset.range_mono (Nat.sub_le n 1)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (by simpa [Nat.cast_add, Nat.cast_one] using sum_inv_le_log_add_one n)
        nlinarith
    _ = (n : ℝ) * (Real.log (n : ℝ) + 2) := by ring

/-- Expected area lower bound for the convex hull of `n` i.i.d. uniform points in `unitSquare`:
`E[Area(CH(N))] ≥ 1 - 12 * (log n + 1) / n` for all `n ≥ 1`. -/
theorem expectedConvexHullArea_unitSquare_ge {n : ℕ} (hn : 1 ≤ n) :
    1 - 12 * (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ expectedConvexHullArea unitSquare n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hvol0 : volume unitSquare ≠ 0 := by rw [volume_unitSquare]; exact one_ne_zero
  have hvoltop : volume unitSquare ≠ ∞ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
  by_cases hn3 : n < 3
  · have hle0 : 1 - 12 * (Real.log (n : ℝ) + 1) / (n : ℝ) ≤ 0 := by
      have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      have hge1 : 1 ≤ 12 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by
        rw [one_le_div hnR]; linarith
      linarith
    have hnn : 0 ≤ expectedConvexHullArea unitSquare n := by
      rw [expectedConvexHullArea_eq]
      exact integral_nonneg fun _ ↦ measureReal_nonneg
    exact hle0.trans hnn
  have hn3 : 3 ≤ n := by omega
  have hprob : IsProbabilityMeasure (iidUniformMeasure unitSquare n) :=
    isProbabilityMeasure_iidUniformMeasure hvol0 hvoltop n
  let BL : Fin n → Fin n → Set Plane := fun j i ↦
    planeBox 0 ((j.1 : ℝ) / n) 0 ((i.1 : ℝ) / n)
  let BR : Fin n → Fin n → Set Plane := fun j i ↦
    planeBox (((j.1 : ℝ) + 1) / n) 1 0 ((i.1 : ℝ) / n)
  let TL : Fin n → Fin n → Set Plane := fun j i ↦
    planeBox 0 ((j.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n) 1
  let TR : Fin n → Fin n → Set Plane := fun j i ↦
    planeBox (((j.1 : ℝ) + 1) / n) 1 (((i.1 : ℝ) + 1) / n) 1
  let isInt : Fin n → Fin n → Prop := fun j i ↦
    1 ≤ j.1 ∧ j.1 + 1 < n ∧ 1 ≤ i.1 ∧ i.1 + 1 < n
  let _ : ∀ j i, Decidable (isInt j i) := fun j i ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  let E : Fin n → Fin n → Set (Fin n → Plane) := fun j i ↦
    if isInt j i then
      {ω | Set.range ω ∩ BL j i = ∅} ∪ {ω | Set.range ω ∩ BR j i = ∅} ∪
      {ω | Set.range ω ∩ TL j i = ∅} ∪ {ω | Set.range ω ∩ TR j i = ∅}
    else Set.univ
  have havoid_meas : ∀ A : Set Plane, MeasurableSet A →
      MeasurableSet {ω : Fin n → Plane | Set.range ω ∩ A = ∅} := by
    intro A hA
    have : {ω : Fin n → Plane | Set.range ω ∩ A = ∅} = Set.univ.pi (fun _ : Fin n ↦ Aᶜ) := by
      ext ω; simp [Set.eq_empty_iff_forall_notMem, Set.mem_pi]
    rw [this]
    exact MeasurableSet.univ_pi fun _ ↦ hA.compl
  have hE_meas : ∀ j i, MeasurableSet (E j i) := by
    intro j i
    dsimp only [E]
    split_ifs
    · exact (((havoid_meas _ (measurableSet_planeBox _ _ _ _)).union
        (havoid_meas _ (measurableSet_planeBox _ _ _ _))).union
        (havoid_meas _ (measurableSet_planeBox _ _ _ _))).union
        (havoid_meas _ (measurableSet_planeBox _ _ _ _))
    · exact MeasurableSet.univ
  have hcell_area : ∀ j i : Fin n, volume.real (sqCell n j i) = 1 / (n : ℝ) ^ 2 := by
    intro j i
    dsimp only [sqCell]
    rw [volume_real_planeBox (div_le_div_of_nonneg_right (by linarith) hnR.le)
      (div_le_div_of_nonneg_right (by linarith) hnR.le)]
    field_simp [hnR.ne']; ring
  have hcell_sub : ∀ j i : Fin n, sqCell n j i ⊆ unitSquare := by
    intro j i
    refine planeBox_subset_unitSquare (by positivity) ?_ (by positivity) ?_
    · rw [div_le_one hnR]; exact_mod_cast Nat.succ_le_of_lt j.2
    · rw [div_le_one hnR]; exact_mod_cast Nat.succ_le_of_lt i.2
  have hmiss_pt : ∀ ω : Fin n → Plane, Set.range ω ⊆ unitSquare →
      1 - volume.real (convexHull ℝ (Set.range ω)) ≤
        ∑ j : Fin n, ∑ i : Fin n,
          (1 / (n : ℝ) ^ 2) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
    intro ω hω
    classical
    have hK_sub : convexHull ℝ (Set.range ω) ⊆ unitSquare :=
      convexHull_min hω convex_unitSquare
    have hK_meas : MeasurableSet (convexHull ℝ (Set.range ω)) :=
      (isClosed_graph_convexHull 2 n).measurableSet.preimage
        (measurable_const.prodMk measurable_id)
    have hcov : unitSquare \ convexHull ℝ (Set.range ω) ⊆
        ⋃ j : Fin n, ⋃ i : Fin n, if ω ∈ E j i then sqCell n j i else ∅ := by
      intro x ⟨hxS, hxK⟩
      have hxcell := unitSquare_subset_iUnion_sqCell (n := n) (by omega) hxS
      simp only [mem_iUnion] at hxcell ⊢
      obtain ⟨j, i, hxji⟩ := hxcell
      refine ⟨j, i, ?_⟩
      by_cases hωE : ω ∈ E j i
      · simp only [hωE, ↓reduceIte]; exact hxji
      · exfalso
        apply hxK
        dsimp only [E] at hωE
        have hint : isInt j i := by
          by_contra hnot; simp [hnot] at hωE
        simp only [hint, ↓reduceIte, mem_union, mem_ofPred_eq, not_or] at hωE
        exact sqCell_subset_convexHull_of_four (by omega)
          (Set.nonempty_iff_ne_empty.mpr hωE.1.1.1)
          (Set.nonempty_iff_ne_empty.mpr hωE.1.1.2)
          (Set.nonempty_iff_ne_empty.mpr hωE.1.2)
          (Set.nonempty_iff_ne_empty.mpr hωE.2) hxji
    have hdiff : 1 - volume.real (convexHull ℝ (Set.range ω)) =
        volume.real (unitSquare \ convexHull ℝ (Set.range ω)) := by
      rw [← volume_real_unitSquare]
      exact (measureReal_sdiff (μ := volume) hK_sub hK_meas hvoltop).symm
    rw [hdiff]
    calc volume.real (unitSquare \ convexHull ℝ (Set.range ω))
        ≤ volume.real (⋃ j : Fin n, ⋃ i : Fin n, if ω ∈ E j i then sqCell n j i else ∅) :=
          measureReal_mono hcov (ne_top_of_le_ne_top hvoltop (measure_mono (by
            intro y hy
            simp only [mem_iUnion] at hy
            obtain ⟨j, i, hy'⟩ := hy
            by_cases h : ω ∈ E j i
            · simp only [h, ↓reduceIte] at hy'; exact hcell_sub j i hy'
            · simp only [h, ↓reduceIte] at hy'; exact False.elim hy')))
      _ ≤ ∑ j : Fin n, volume.real (⋃ i : Fin n, if ω ∈ E j i then sqCell n j i else ∅) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin n, ∑ i : Fin n, volume.real (if ω ∈ E j i then sqCell n j i else ∅) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _
      _ = ∑ j : Fin n, ∑ i : Fin n,
            (1 / (n : ℝ) ^ 2) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : ω ∈ E j i
          · simp only [h, ↓reduceIte, Set.indicator_of_mem h, mul_one, hcell_area j i]
          · simp only [h, ↓reduceIte, Set.indicator_of_notMem h, mul_zero, measureReal_empty]
  have hint_area := integrable_volume_real_convexHull measurableSet_unitSquare convex_unitSquare
    hvol0 hvoltop n
  have hint_E : ∀ j i, Integrable (fun ω : Fin n → Plane ↦
      (1 / (n : ℝ) ^ 2) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω)
      (iidUniformMeasure unitSquare n) := fun j i ↦
    (Integrable.indicator (integrable_const (1 : ℝ)) (hE_meas j i)).const_mul _
  have hint_le : 1 - expectedConvexHullArea unitSquare n ≤
      ∑ j : Fin n, ∑ i : Fin n,
        (1 / (n : ℝ) ^ 2) * (iidUniformMeasure unitSquare n).real (E j i) := by
    have h1 := integral_mono_ae ((integrable_const (1 : ℝ)).sub hint_area)
      (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i)
      ((ae_range_subset_iidUniformMeasure measurableSet_unitSquare hvol0 hvoltop n).mono hmiss_pt)
    change ∫ ω, ((1 : ℝ) - volume.real (convexHull ℝ (Set.range ω)))
        ∂(iidUniformMeasure unitSquare n) ≤ _ at h1
    rw [integral_sub (integrable_const (1 : ℝ)) hint_area, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, ← expectedConvexHullArea_eq,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint_E j i] at h1
    have hsum_eq : ∑ j : Fin n, ∫ ω, ∑ i : Fin n,
        (1 / (n : ℝ) ^ 2) * Set.indicator (E j i) (fun _ ↦ (1 : ℝ)) ω
        ∂(iidUniformMeasure unitSquare n) =
        ∑ j : Fin n, ∑ i : Fin n,
          (1 / (n : ℝ) ^ 2) * (iidUniformMeasure unitSquare n).real (E j i) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hint_E j i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hE_meas j i), smul_eq_mul, mul_one]
    rwa [hsum_eq] at h1
  -- Bound each term (iidUniformMeasure unitSquare n).real (E j i)
  have hbox_prob : ∀ (a b c d : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
      (iidUniformMeasure unitSquare n).real {ω | Set.range ω ∩ planeBox a b c d = ∅} ≤
        Real.exp (-(n : ℝ) * ((b - a) * (d - c))) := by
    intro a b c d ha hab hb hc hcd hd
    rw [prob_avoid_subset measurableSet_unitSquare hvol0 hvoltop (measurableSet_planeBox _ _ _ _)
      (planeBox_subset_unitSquare ha hb hc hd) n, volume_real_unitSquare, div_one,
      volume_real_planeBox hab hcd]
    exact one_sub_pow_le_exp_neg (by nlinarith) n
  have hterm : ∀ j i : Fin n,
      (iidUniformMeasure unitSquare n).real (E j i) ≤
        (if isInt j i then
          Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
          Real.exp (-((j.1 : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ)) +
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ))
        else 1) := by
    intro j i
    dsimp only [E]
    split_ifs with h
    · have hj_le : (j.1 : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast j.2.le)
      have hj1_le : ((j.1 : ℝ) + 1) / n ≤ 1 :=
        (div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt j.2)
      have hi_le : (i.1 : ℝ) / n ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast i.2.le)
      have hi1_le : ((i.1 : ℝ) + 1) / n ≤ 1 :=
        (div_le_one hnR).mpr (by exact_mod_cast Nat.succ_le_of_lt i.2)
      have hcomp_j : 1 - ((j.1 : ℝ) + 1) / n = ((n - 1 - j.1 : ℕ) : ℝ) / n := by
        have h1 : j.1 + 1 ≤ n := Nat.succ_le_of_lt j.2
        have h2 : ((n - 1 - j.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (j.1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [h2]; field_simp [hnR.ne']; ring
      have hcomp_i : 1 - ((i.1 : ℝ) + 1) / n = ((n - 1 - i.1 : ℕ) : ℝ) / n := by
        have h2 : ((n - 1 - i.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [h2]; field_simp [hnR.ne']; ring
      have hu1 := measureReal_union_le (μ := iidUniformMeasure unitSquare n)
        ({ω | Set.range ω ∩ BL j i = ∅} ∪ {ω | Set.range ω ∩ BR j i = ∅} ∪
          {ω | Set.range ω ∩ TL j i = ∅}) {ω | Set.range ω ∩ TR j i = ∅}
      have hu2 := measureReal_union_le (μ := iidUniformMeasure unitSquare n)
        ({ω | Set.range ω ∩ BL j i = ∅} ∪ {ω | Set.range ω ∩ BR j i = ∅})
        {ω | Set.range ω ∩ TL j i = ∅}
      have hu3 := measureReal_union_le (μ := iidUniformMeasure unitSquare n)
        {ω | Set.range ω ∩ BL j i = ∅} {ω | Set.range ω ∩ BR j i = ∅}
      have hBL := hbox_prob 0 ((j.1 : ℝ) / n) 0 ((i.1 : ℝ) / n)
        le_rfl (by positivity) hj_le le_rfl (by positivity) hi_le
      have hBR := hbox_prob (((j.1 : ℝ) + 1) / n) 1 0 ((i.1 : ℝ) / n)
        (by positivity) hj1_le le_rfl le_rfl (by positivity) hi_le
      have hTL := hbox_prob 0 ((j.1 : ℝ) / n) (((i.1 : ℝ) + 1) / n) 1
        le_rfl (by positivity) hj_le (by positivity) hi1_le le_rfl
      have hTR := hbox_prob (((j.1 : ℝ) + 1) / n) 1 (((i.1 : ℝ) + 1) / n) 1
        (by positivity) hj1_le le_rfl (by positivity) hi1_le le_rfl
      have he1 : -(n : ℝ) * (((j.1 : ℝ) / n - 0) * ((i.1 : ℝ) / n - 0)) =
          -((j.1 : ℝ) * (i.1 : ℝ)) / n := by field_simp [hnR.ne']; ring
      have he2 : -(n : ℝ) * ((1 - ((j.1 : ℝ) + 1) / n) * ((i.1 : ℝ) / n - 0)) =
          -(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / n := by
        rw [hcomp_j]; field_simp [hnR.ne']; ring
      have he3 : -(n : ℝ) * (((j.1 : ℝ) / n - 0) * (1 - ((i.1 : ℝ) + 1) / n)) =
          -((j.1 : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / n := by
        rw [hcomp_i]; field_simp [hnR.ne']; ring
      have he4 : -(n : ℝ) * ((1 - ((j.1 : ℝ) + 1) / n) * (1 - ((i.1 : ℝ) + 1) / n)) =
          -(((n - 1 - j.1 : ℕ) : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / n := by
        rw [hcomp_j, hcomp_i]; field_simp [hnR.ne']
      rw [he1] at hBL; rw [he2] at hBR; rw [he3] at hTL; rw [he4] at hTR
      linarith
    · rw [Measure.real, measure_univ, ENNReal.toReal_one]
  -- Bound the double sum of the RHS
  have hsum_total : ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure unitSquare n).real (E j i) ≤
      12 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
    have hsplit : ∀ j i : Fin n,
        (iidUniformMeasure unitSquare n).real (E j i) ≤
          (if isInt j i then
            Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
            Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
            Real.exp (-((j.1 : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ)) +
            Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ))
          else 0) +
          (if j.1 = 0 then (1 : ℝ) else 0) + (if j.1 = n - 1 then (1 : ℝ) else 0) +
          (if i.1 = 0 then (1 : ℝ) else 0) + (if i.1 = n - 1 then (1 : ℝ) else 0) := by
      intro j i
      have ht := hterm j i
      by_cases h : isInt j i
      · simp only [h, ↓reduceIte] at ht ⊢
        have hb1 : (0 : ℝ) ≤ if j.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
        have hb2 : (0 : ℝ) ≤ if j.1 = n - 1 then 1 else 0 := by split_ifs <;> norm_num
        have hb3 : (0 : ℝ) ≤ if i.1 = 0 then 1 else 0 := by split_ifs <;> norm_num
        have hb4 : (0 : ℝ) ≤ if i.1 = n - 1 then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · simp only [h, ↓reduceIte, zero_add] at ht ⊢
        have hbd : j.1 = 0 ∨ j.1 = n - 1 ∨ i.1 = 0 ∨ i.1 = n - 1 := by
          dsimp only [isInt] at h; omega
        split_ifs <;> (try omega) <;> linarith
    have hflip : ∀ f : ℕ → ℕ → ℝ,
        (∀ a b, 0 ≤ f a b) →
        ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then f j.1 i.1 else 0) ≤
          ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico 1 n, f j i := by
      intro f hf
      have hfin : ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then f j.1 i.1 else 0) =
          ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
            (if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i ∧ i + 1 < n then f j i else 0) := by
        dsimp only [isInt]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i : Fin n,
          if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i.1 ∧ i.1 + 1 < n then f j i.1 else 0)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Fin.sum_univ_eq_sum_range
          (fun i ↦ if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i ∧ i + 1 < n then f j i else 0) n
      rw [hfin]
      calc ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
            (if 1 ≤ j ∧ j + 1 < n ∧ 1 ≤ i ∧ i + 1 < n then f j i else 0)
          ≤ ∑ j ∈ Finset.range n, (if 1 ≤ j then ∑ i ∈ Finset.Ico 1 n, f j i else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj1 : 1 ≤ j
            · simp only [hj1, true_and, ↓reduceIte]
              have hsub : Finset.Ico 1 n ⊆ Finset.range n := fun i hi ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ hf j i)
              rw [Finset.mem_filter, Finset.mem_range] at hi
              exact Finset.mem_Ico.mpr ⟨hi.2.2.1, hi.1⟩
            · simp only [hj1, false_and, ↓reduceIte, Finset.sum_const_zero, le_rfl]
        _ = ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico 1 n, f j i := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp [Finset.mem_Ico, Finset.mem_range, and_comm]
    have hsym_j : ∀ g : ℕ → ℕ → ℝ,
        ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g (n - 1 - j.1) i.1 else 0) =
          ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g j.1 i.1 else 0) := by
      intro g
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrev : (Fin.revPerm j).1 = n - 1 - j.1 := by
        change j.rev.1 = n - 1 - j.1; rw [Fin.val_rev]; omega
      have hiff : isInt (Fin.revPerm j) i ↔ isInt j i := by
        dsimp only [isInt]; rw [hrev]; omega
      simp only [hrev, hiff]
    have hsym_i : ∀ g : ℕ → ℕ → ℝ,
        ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g j.1 (n - 1 - i.1) else 0) =
          ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g j.1 i.1 else 0) := by
      intro g
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i ↦ ?_
      have hrev : (Fin.revPerm i).1 = n - 1 - i.1 := by
        change i.rev.1 = n - 1 - i.1; rw [Fin.val_rev]; omega
      have hiff : isInt j (Fin.revPerm i) ↔ isInt j i := by
        dsimp only [isInt]; rw [hrev]; omega
      simp only [hrev, hiff]
    let g0 : ℕ → ℕ → ℝ := fun a b ↦ Real.exp (-((a : ℝ) * (b : ℝ)) / (n : ℝ))
    have hg0_bound : ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g0 j.1 i.1 else 0) ≤
        (n : ℝ) * (Real.log (n : ℝ) + 2) :=
      (hflip g0 fun _ _ ↦ (Real.exp_pos _).le).trans (sum_exp_grid_bound hn)
    have hbd_j0 : ∑ j : Fin n, ∑ _i : Fin n, (if j.1 = 0 then (1 : ℝ) else 0) = (n : ℝ) := by
      have h1 : ∀ j : Fin n, ∑ _i : Fin n, (if j.1 = 0 then (1 : ℝ) else 0) =
          if j = ⟨0, by omega⟩ then (n : ℝ) else 0 := by
        intro j
        by_cases hj : j.1 = 0
        · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
          simp [hj']
        · have hj' : j ≠ ⟨0, by omega⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp [hj, hj']
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbd_jn : ∑ j : Fin n, ∑ _i : Fin n, (if j.1 = n - 1 then (1 : ℝ) else 0) = (n : ℝ) := by
      have h1 : ∀ j : Fin n, ∑ _i : Fin n, (if j.1 = n - 1 then (1 : ℝ) else 0) =
          if j = ⟨n - 1, by omega⟩ then (n : ℝ) else 0 := by
        intro j
        by_cases hj : j.1 = n - 1
        · have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hj
          simp [hj']
        · have hj' : j ≠ ⟨n - 1, by omega⟩ := fun h ↦ hj (congrArg Fin.val h)
          simp [hj, hj']
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbd_i0 : ∑ _j : Fin n, ∑ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) = (n : ℝ) := by
      have h1 : ∑ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) = (1 : ℝ) := by
        have : ∀ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) =
            if i = ⟨0, by omega⟩ then (1 : ℝ) else 0 := by
          intro i; by_cases hi : i.1 = 0
          · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
            simp [hi']
          · simp [hi, show i ≠ ⟨0, by omega⟩ from fun h ↦ hi (congrArg Fin.val h)]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [h1]
    have hbd_in : ∑ _j : Fin n, ∑ i : Fin n, (if i.1 = n - 1 then (1 : ℝ) else 0) = (n : ℝ) := by
      have h1 : ∑ i : Fin n, (if i.1 = n - 1 then (1 : ℝ) else 0) = (1 : ℝ) := by
        have : ∀ i : Fin n, (if i.1 = n - 1 then (1 : ℝ) else 0) =
            if i = ⟨n - 1, by omega⟩ then (1 : ℝ) else 0 := by
          intro i; by_cases hi : i.1 = n - 1
          · have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext hi
            simp [hi']
          · simp [hi, show i ≠ ⟨n - 1, by omega⟩ from fun h ↦ hi (congrArg Fin.val h)]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [h1]
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsplit j i
    simp only [Finset.sum_add_distrib] at hsum_le
    have h4 : ∑ j : Fin n, ∑ i : Fin n,
        (if isInt j i then
          g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 + g0 j.1 (n - 1 - i.1) +
            g0 (n - 1 - j.1) (n - 1 - i.1)
        else 0) =
        4 * ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g0 j.1 i.1 else 0) := by
      have hpt : ∀ j i : Fin n,
          (if isInt j i then
            g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 + g0 j.1 (n - 1 - i.1) +
              g0 (n - 1 - j.1) (n - 1 - i.1)
          else 0) =
          (if isInt j i then g0 j.1 i.1 else 0) +
          (if isInt j i then g0 (n - 1 - j.1) i.1 else 0) +
          (if isInt j i then g0 j.1 (n - 1 - i.1) else 0) +
          (if isInt j i then g0 (n - 1 - j.1) (n - 1 - i.1) else 0) := by
        intro j i; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 := hsym_j g0
      have h2 := hsym_i g0
      have h3 : ∑ j : Fin n, ∑ i : Fin n,
          (if isInt j i then g0 (n - 1 - j.1) (n - 1 - i.1) else 0) =
          ∑ j : Fin n, ∑ i : Fin n, (if isInt j i then g0 j.1 i.1 else 0) := by
        rw [hsym_j (fun a b ↦ g0 a (n - 1 - b)), hsym_i g0]
      linarith
    have h4' : ∑ j : Fin n, ∑ i : Fin n,
        (if isInt j i then
          Real.exp (-((j.1 : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * (i.1 : ℝ)) / (n : ℝ)) +
          Real.exp (-((j.1 : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ)) +
          Real.exp (-(((n - 1 - j.1 : ℕ) : ℝ) * ((n - 1 - i.1 : ℕ) : ℝ)) / (n : ℝ))
        else 0) ≤ 4 * ((n : ℝ) * (Real.log (n : ℝ) + 2)) := by
      change ∑ j : Fin n, ∑ i : Fin n,
        (if isInt j i then
          g0 j.1 i.1 + g0 (n - 1 - j.1) i.1 + g0 j.1 (n - 1 - i.1) +
            g0 (n - 1 - j.1) (n - 1 - i.1)
        else 0) ≤ _
      rw [h4]; linarith
    nlinarith [hsum_le, h4', hbd_j0, hbd_jn, hbd_i0, hbd_in]
  have hfactor : ∑ j : Fin n, ∑ i : Fin n,
      (1 / (n : ℝ) ^ 2) * (iidUniformMeasure unitSquare n).real (E j i) =
      (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, ∑ i : Fin n,
        (iidUniformMeasure unitSquare n).real (E j i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  rw [hfactor] at hint_le
  have hbound : (1 / (n : ℝ) ^ 2) *
      ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure unitSquare n).real (E j i) ≤
      12 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by
    calc (1 / (n : ℝ) ^ 2) *
          ∑ j : Fin n, ∑ i : Fin n, (iidUniformMeasure unitSquare n).real (E j i)
        ≤ (1 / (n : ℝ) ^ 2) * (12 * (n : ℝ) * (Real.log (n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_total (by positivity)
      _ = 12 * (Real.log (n : ℝ) + 1) / (n : ℝ) := by field_simp [hnR.ne']
  linarith

/-- **Lemma 2.4** (`lemma:vertices:square`, `main.tex:508-514`):
The expected number of vertices of the convex hull of `n` points chosen uniformly and
independently from the unit square is `O(log n)`. -/
theorem lemma_vertices_square :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      expectedConvexHullVertices unitSquare n ≤ C * (Real.log (n : ℝ) + 1) := by
  refine ⟨36, by norm_num, fun n hn ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 12 * (Real.log (k : ℝ) + 1) / (k : ℝ)
  have harea : ∀ k : ℕ,
      (1 - f k) * volume.real unitSquare ≤ expectedConvexHullArea unitSquare k := by
    intro k
    rw [volume_real_unitSquare, mul_one]
    cases k with
    | zero =>
      simp only [f, ↓reduceIte, sub_self]
      rw [expectedConvexHullArea_eq]
      exact integral_nonneg fun _ ↦ measureReal_nonneg
    | succ m =>
      simp only [f, Nat.succ_ne_zero, ↓reduceIte]
      exact expectedConvexHullArea_unitSquare_ge (Nat.succ_pos m)
  have hefron := lemma_area_to_vertices convex_unitSquare isBounded_unitSquare
    measurableSet_unitSquare (by rw [volume_unitSquare]; exact zero_lt_one) harea n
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
    calc expectedConvexHullVertices unitSquare n
        ≤ (n : ℝ) * (12 * (Real.log ((n / 2 : ℕ) : ℝ) + 1) / ((n / 2 : ℕ) : ℝ)) := hefron
      _ = 12 * ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) * (Real.log ((n / 2 : ℕ) : ℝ) + 1) := by ring
      _ ≤ 12 * 3 * (Real.log (n : ℝ) + 1) := by
          have h1 : 12 * ((n : ℝ) / ((n / 2 : ℕ) : ℝ)) ≤ 12 * 3 := by linarith
          have h2 : 0 ≤ Real.log ((n / 2 : ℕ) : ℝ) + 1 := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) by exact_mod_cast hhalf_pos)
            linarith
          nlinarith
      _ = 36 * (Real.log (n : ℝ) + 1) := by ring

/-! ### Part 2: Affine invariance, standard triangle tiling, and Lemma 2.5 -/

/-- Any invertible affine map `e : Plane ≃ᵃ[ℝ] Plane` preserves `extremePoints` under image. -/
private theorem affineEquiv_image_extremePoints (e : Plane ≃ᵃ[ℝ] Plane) (S : Set Plane) :
    e '' (S.extremePoints ℝ) = (e '' S).extremePoints ℝ := by
  have hcomb_map : ∀ (a b : Plane) {u v : ℝ}, u + v = 1 →
      e (u • a + v • b) = u • e a + v • e b := by
    intro a b u v huv
    have h1 : u • a + v • b = v • (b - a) +ᵥ a := by
      rw [vadd_eq_add]
      have hu : u = 1 - v := by linarith
      rw [hu]; module
    have h2 : e (v • (b - a) +ᵥ a) = v • (e b - e a) + e a := by
      rw [e.map_vadd, map_smul, vadd_eq_add]
      have hlin : e.linear (b - a) = e b - e a := by
        simpa [vsub_eq_sub] using e.toAffineMap.linear_apply_vsub b a
      rw [hlin]
    rw [h1, h2]
    calc v • (e b - e a) + e a = (1 - v) • e a + v • e b := by module
      _ = u • e a + v • e b := by rw [show 1 - v = u by linarith]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_extremePoints] at hx ⊢
    refine ⟨⟨x, hx.1, rfl⟩, fun a ha b hb hopen ↦ ?_⟩
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    have hopen' : x ∈ openSegment ℝ a' b' := by
      rcases hopen with ⟨u, v, hu, hv, huv, hcomb⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      apply e.injective
      rw [hcomb_map a' b' huv]
      exact hcomb
    rcases hx.2 a' ha' b' hb' hopen' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · intro hy
    rw [mem_extremePoints] at hy
    rcases hy.1 with ⟨x, hxS, rfl⟩
    refine ⟨x, mem_extremePoints.mpr ⟨hxS, fun a ha b hb hopen ↦ ?_⟩, rfl⟩
    have hopen' : e x ∈ openSegment ℝ (e a) (e b) := by
      rcases hopen with ⟨u, v, hu, hv, huv, hcomb⟩
      refine ⟨u, v, hu, hv, huv, ?_⟩
      rw [← hcomb_map a b huv, hcomb]
    have hEq := hy.2 (e a) ⟨a, ha, rfl⟩ (e b) ⟨b, hb, rfl⟩ hopen'
    exact ⟨e.injective hEq.1, e.injective hEq.2⟩

/-- Volume scaling of an invertible affine equivalence on `Plane`. -/
theorem volume_image_affineEquiv (e : Plane ≃ᵃ[ℝ] Plane) (S : Set Plane) :
    volume (e '' S) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume S := by
  have heq : e '' S = (fun x ↦ x + e 0) '' (e.linear.toLinearMap '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩
      have h1 := e.map_vadd 0 x
      simpa [vadd_eq_add, add_comm] using h1.symm
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have h1 := e.map_vadd 0 x
      simpa [vadd_eq_add, add_comm] using h1
  rw [heq, Set.image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_image_linearMap volume e.linear.toLinearMap S

/-- Invertible affine equivalences push `uniformMeasure C` forward to `uniformMeasure (e '' C)`. -/
theorem measurePreserving_uniformMeasure_affineEquiv (e : Plane ≃ᵃ[ℝ] Plane)
    {C : Set Plane} (hC : MeasurableSet C) :
    MeasurePreserving e (uniformMeasure C) (uniformMeasure (e '' C)) := by
  have hcont : Continuous e := e.continuous_of_finiteDimensional
  have hcont_symm : Continuous e.symm := e.symm.continuous_of_finiteDimensional
  have hdet_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
    intro hzero
    have hmul : LinearMap.det (e.linear.toLinearMap.comp e.symm.linear.toLinearMap) = 1 := by
      have : e.linear.toLinearMap.comp e.symm.linear.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, hzero, zero_mul] at hmul
    exact zero_ne_one hmul
  have hc_pos : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr hdet_ne
  let c : ℝ≥0∞ := ENNReal.ofReal |LinearMap.det e.linear.toLinearMap|
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have heC_meas : MeasurableSet (e '' C) := by
    have : e '' C = e.symm ⁻¹' C := by ext y; simp
    rw [this]; exact hC.preimage hcont_symm.measurable
  refine ⟨hcont.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hcont.measurable hA, uniformMeasure_apply hC, uniformMeasure_apply heC_meas]
  have hinter : e '' (C ∩ e ⁻¹' A) = e '' C ∩ A := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxC, hxA⟩, rfl⟩; exact ⟨⟨x, hxC, rfl⟩, hxA⟩
    · rintro ⟨⟨x, hxC, rfl⟩, hxA⟩; exact ⟨x, ⟨hxC, hxA⟩, rfl⟩
  rw [← hinter, volume_image_affineEquiv e C, volume_image_affineEquiv e (C ∩ e ⁻¹' A)]
  change (volume C)⁻¹ * volume (C ∩ e ⁻¹' A) = (c * volume C)⁻¹ * (c * volume (C ∩ e ⁻¹' A))
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_comm c⁻¹ (volume C)⁻¹, mul_assoc,
    ← mul_assoc c⁻¹ c, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Affine invariance of `expectedConvexHullVertices` on `Plane`: any invertible affine equivalence
`e : Plane ≃ᵃ[ℝ] Plane` preserves `expectedConvexHullVertices`. -/
theorem expectedConvexHullVertices_image_affineEquiv (e : Plane ≃ᵃ[ℝ] Plane)
    {C : Set Plane} (hC : MeasurableSet C) (h0 : volume C ≠ 0) (htop : volume C ≠ ∞) (n : ℕ) :
    expectedConvexHullVertices (e '' C) n = expectedConvexHullVertices C n := by
  have hmp1 := measurePreserving_uniformMeasure_affineEquiv e hC
  have hprobC : IsProbabilityMeasure (uniformMeasure C) :=
    isProbabilityMeasure_uniformMeasure h0 htop
  have hdet_ne : LinearMap.det e.linear.toLinearMap ≠ 0 := by
    intro hzero
    have hmul : LinearMap.det (e.linear.toLinearMap.comp e.symm.linear.toLinearMap) = 1 := by
      have : e.linear.toLinearMap.comp e.symm.linear.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, hzero, zero_mul] at hmul
    exact zero_ne_one hmul
  have heC0 : volume (e '' C) ≠ 0 := by
    rw [volume_image_affineEquiv]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)).ne' h0
  have heCtop : volume (e '' C) ≠ ∞ := by
    rw [volume_image_affineEquiv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hprobEC : IsProbabilityMeasure (uniformMeasure (e '' C)) :=
    isProbabilityMeasure_uniformMeasure heC0 heCtop
  let Φ : (Fin n → Plane) → (Fin n → Plane) := fun ω k ↦ e (ω k)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun k ↦
      e.continuous_of_finiteDimensional.measurable.comp (measurable_pi_apply k)
  have hmp_pi : MeasurePreserving Φ (iidUniformMeasure C n) (iidUniformMeasure (e '' C) n) := by
    refine ⟨hΦ_meas, ?_⟩
    symm
    rw [iidUniformMeasure_eq_pi]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    have hpre : Φ ⁻¹' Set.univ.pi s = Set.univ.pi (fun k ↦ e ⁻¹' s k) := by
      ext ω; simp [Φ, Set.mem_pi]
    rw [hpre, iidUniformMeasure_eq_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact hmp1.measure_preimage (hs k).nullMeasurableSet
  rw [expectedConvexHullVertices_eq, expectedConvexHullVertices_eq, ← hmp_pi.map_eq,
    integral_map hΦ_meas.aemeasurable
      (measurable_convexHullVertices_ncard 2 n).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hrange : Set.range (Φ ω) = e '' Set.range ω := by
    ext y; simp [Φ]
  have hverts : convexHullVertices (Set.range (Φ ω)) = e '' convexHullVertices (Set.range ω) := by
    rw [convexHullVertices_eq, convexHullVertices_eq, hrange]
    have himg : e '' Set.range ω = e.toAffineMap '' Set.range ω := rfl
    rw [himg, ← AffineMap.image_convexHull e.toAffineMap]
    exact (affineEquiv_image_extremePoints e (convexHull ℝ (Set.range ω))).symm
  dsimp only
  rw [hverts, Set.ncard_image_of_injective _ e.injective]


end Papers.arxiv_1111_5340
