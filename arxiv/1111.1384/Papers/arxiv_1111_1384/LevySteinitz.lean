module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1111_1384.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The Lévy–Steinitz Theorem in $\mathbb{R}^n$

Complete formalization under standard Lean axioms of the Lévy–Steinitz theorem for vector series
in `EuclideanSpace ℝ (Fin n)` and its absolute-convergence characterization for Grahl and Nevo,
*On Riemann's Theorem About Conditionally Convergent Series* (`arXiv:1111.1384v1`).

We prove Steinitz's polygonal rearrangement lemma via the Grinberg–Sevastyanov linear-dependence
reduction, combine Hahn–Banach separation with finite-dimensional weight rounding to approximate
elements of the orthogonal complement of the absolutely-summable-functional subspace by arbitrarily
late finite subsums, and assemble disjoint ordered finite blocks of `ℕ` to realize every point of
the affine translate as the sequential sum of a rearrangement.

## Main declarations

* `steinitz_polygonal_rearrangement`: Steinitz's polygonal rearrangement lemma bounding prefix sums
  of zero-sum vectors in `EuclideanSpace ℝ (Fin n)` of norm at most `C` by `n * C`.
* `rearrangementSumSet_eq_singleton_of_isSeqAbsSummable`: an absolutely sequentially summable
  series in a complete normed group has singleton rearrangement sum set `{∑' m, a m}`.
* `levy_steinitz`: the rearrangement sum set of `a : ℕ → EuclideanSpace ℝ (Fin n)` is either empty
  or an affine translate `(v +ᵥ ·) '' M` of a linear subspace `M`.
* `levy_steinitz_subspace_eq_bot_iff`: when `rearrangementSumSet a = (v +ᵥ ·) '' M`, `M = ⊥` holds
  if and only if `IsSeqAbsSummable a`.
* `pairedAltHarmonicPlane`, `exists_nontrivial_proper_subspace_pairedAltHarmonicPlane`: concrete
  planar vector series benchmark whose rearrangement sum set is a proper 1-dimensional affine line
  in `EuclideanSpace ℝ (Fin 2)` (`M ≠ ⊥` and `M ≠ ⊤`).

## Source correspondence

* Section 1 (`main.tex`, lines 220–225): `levy_steinitz`.
* Section 1 (`main.tex`, lines 227–228): `levy_steinitz_subspace_eq_bot_iff` and
  `rearrangementSumSet_eq_singleton_of_isSeqAbsSummable`.

## Formalization Notes

None in the statements formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Linear-dependence rounding of unit-interval weights -/

private lemma exists_unitInterval_weights_step
    {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : Finset ι) (f : ι → V) (c : ι → ℝ) (hc : ∀ i ∈ A, 0 ≤ c i ∧ c i ≤ 1)
    (hgt : Module.finrank ℝ V < (A.filter fun i ↦ 0 < c i ∧ c i < 1).card) :
    ∃ c' : ι → ℝ, (∀ i ∈ A, 0 ≤ c' i ∧ c' i ≤ 1) ∧
      (∑ i ∈ A, c' i • f i = ∑ i ∈ A, c i • f i) ∧
      (A.filter fun i ↦ 0 < c' i ∧ c' i < 1).card <
        (A.filter fun i ↦ 0 < c i ∧ c i < 1).card := by
  classical
  let B := A.filter fun i ↦ 0 < c i ∧ c i < 1
  have hnot_li : ¬ LinearIndependent ℝ (fun x : B ↦ f x.1) := fun hli ↦
    not_le_of_gt hgt (by simpa [B] using hli.fintype_card_le_finrank)
  obtain ⟨g, hg_sum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let d : ι → ℝ := fun i ↦ if hi : i ∈ B then g ⟨i, hi⟩ else 0
  have hd_outside : ∀ i, i ∉ B → d i = 0 := fun i hi ↦ dite_eq_right hi
  have hd_sum : ∑ i ∈ A, d i • f i = 0 := by
    have hsub : ∑ i ∈ B, d i • f i = ∑ i ∈ A, d i • f i :=
      Finset.sum_subset (Finset.filter_subset _ A) fun i _ hiB ↦ by simp [hd_outside i hiB]
    rw [← hsub, ← Finset.sum_coe_sort B (fun i ↦ d i • f i)]
    have heq : (fun x : B ↦ d x.1 • f x.1) = fun x : B ↦ g x • f x.1 :=
      funext fun x ↦ by simp only [d, dite_eq_left x.2]
    rwa [heq]
  let S := B.filter fun i ↦ d i ≠ 0
  have hx₀S : x₀.1 ∈ S := Finset.mem_filter.mpr ⟨x₀.2, by simpa [d, dite_eq_left x₀.2] using hx₀⟩
  let ratio : ι → ℝ := fun i ↦ if 0 < d i then (1 - c i) / d i else c i / (-d i)
  obtain ⟨i_min, hi_min_S, hmin⟩ := Finset.exists_min_image S ratio ⟨x₀.1, hx₀S⟩
  let t : ℝ := ratio i_min
  have ht_pos : 0 < t := by
    obtain ⟨hi_min_B, hd_min_ne⟩ := Finset.mem_filter.mp hi_min_S
    obtain ⟨hc_pos, hc_lt⟩ := (Finset.mem_filter.mp hi_min_B).2
    change 0 < if 0 < d i_min then (1 - c i_min) / d i_min else c i_min / (-d i_min)
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hd_neg : d i_min < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd_min_ne
      exact div_pos hc_pos (neg_pos.mpr hd_neg)
  let c' : ι → ℝ := fun i ↦ c i + t * d i
  refine ⟨c', fun i hiA ↦ ?_, ?_, ?_⟩
  · by_cases hd : d i = 0
    · simpa [c', hd] using hc i hiA
    · have hiB : i ∈ B := Classical.byContradiction fun hiB ↦ hd (hd_outside i hiB)
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hiB, hd⟩
      have htle : t ≤ ratio i := hmin i hiS
      obtain ⟨hc_pos, hc_lt⟩ := (Finset.mem_filter.mp hiB).2
      simp only [ratio] at htle
      split_ifs at htle with hpos
      · have hmul : t * d i ≤ 1 - c i := by
          have := mul_le_mul_of_nonneg_right htle hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at this
        exact ⟨by dsimp [c']; nlinarith [ht_pos.le, hpos.le], by dsimp [c']; linarith⟩
      · have hd_neg : d i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
        have hnd_pos : 0 < -d i := neg_pos.mpr hd_neg
        have hmul : t * (-d i) ≤ c i := by
          have := mul_le_mul_of_nonneg_right htle hnd_pos.le
          rwa [div_mul_cancel₀ _ hnd_pos.ne'] at this
        exact ⟨by dsimp [c']; linarith, by dsimp [c']; nlinarith [ht_pos.le, hd_neg.le]⟩
  · have hlin : ∀ i ∈ A, c' i • f i = c i • f i + t • (d i • f i) := fun i _ ↦ by
      rw [add_smul, mul_smul]
    rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.smul_sum, hd_sum, smul_zero,
      add_zero]
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
    · obtain ⟨hiA, hc'_pos, hc'_lt⟩ := Finset.mem_filter.mp hi
      by_contra hiB
      have hci : c' i = c i := by simp [c', hd_outside i hiB]
      exact hiB (Finset.mem_filter.mpr ⟨hiA, hci ▸ hc'_pos, hci ▸ hc'_lt⟩)
    · obtain ⟨hi_min_B, hd_min_ne⟩ := Finset.mem_filter.mp hi_min_S
      have hi_in : i_min ∈ A.filter fun i ↦ 0 < c' i ∧ c' i < 1 := heq ▸ hi_min_B
      obtain ⟨_, hc'_pos, hc'_lt⟩ := Finset.mem_filter.mp hi_in
      have ht_def : t = if 0 < d i_min then (1 - c i_min) / d i_min else c i_min / (-d i_min) := rfl
      split_ifs at ht_def with hpos
      · have hc'_eq : c' i_min = 1 := by
          dsimp [c']; rw [ht_def, div_mul_cancel₀ _ hpos.ne']; ring
        linarith
      · have hd_neg : d i_min < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd_min_ne
        have hnd_ne : -d i_min ≠ 0 := neg_ne_zero.mpr hd_min_ne
        have hc'_eq : c' i_min = 0 := by
          dsimp [c']
          have hmul : (c i_min / -d i_min) * d i_min = -c i_min := by
            calc (c i_min / -d i_min) * d i_min
              _ = -((c i_min / -d i_min) * -d i_min) := by ring
              _ = -c i_min := by rw [div_mul_cancel₀ _ hnd_ne]
          rw [ht_def, hmul]; ring
        linarith

private lemma exists_unitInterval_weights_card_open_le_finrank
    {ι V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : Finset ι) (f : ι → V) (c : ι → ℝ) (hc : ∀ i ∈ A, 0 ≤ c i ∧ c i ≤ 1) :
    ∃ c' : ι → ℝ, (∀ i ∈ A, 0 ≤ c' i ∧ c' i ≤ 1) ∧
      (∑ i ∈ A, c' i • f i = ∑ i ∈ A, c i • f i) ∧
      (A.filter fun i ↦ 0 < c' i ∧ c' i < 1).card ≤ Module.finrank ℝ V := by
  suffices ∀ (k : ℕ) (w : ι → ℝ), (∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) →
      (A.filter fun i ↦ 0 < w i ∧ w i < 1).card ≤ k →
      ∃ c' : ι → ℝ, (∀ i ∈ A, 0 ≤ c' i ∧ c' i ≤ 1) ∧
        (∑ i ∈ A, c' i • f i = ∑ i ∈ A, w i • f i) ∧
        (A.filter fun i ↦ 0 < c' i ∧ c' i < 1).card ≤ Module.finrank ℝ V from
    this _ c hc le_rfl
  intro k
  induction k with
  | zero =>
    intro w hw hcard
    exact ⟨w, hw, rfl, hcard.trans (Nat.zero_le _)⟩
  | succ k ih =>
    intro w hw hcard
    by_cases hle : (A.filter fun i ↦ 0 < w i ∧ w i < 1).card ≤ Module.finrank ℝ V
    · exact ⟨w, hw, rfl, hle⟩
    · obtain ⟨w₁, hw₁, hsum₁, hlt₁⟩ :=
        exists_unitInterval_weights_step A f w hw (not_le.mp hle)
      obtain ⟨c', hc', hsum', hle'⟩ := ih w₁ hw₁ (by omega)
      exact ⟨c', hc', hsum'.trans hsum₁, hle'⟩

/-! ### 2. Steinitz polygonal rearrangement lemma and finite-block ordering -/

private def SteinitzGoodSet {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (A : Finset (Fin m)) (k : ℕ) : Prop :=
  A.card = k ∧ (n < k → ∃ c : Fin m → ℝ, (∀ i ∈ A, 0 ≤ c i ∧ c i ≤ 1) ∧
    (∑ i ∈ A, c i • v i = 0) ∧ (∑ i ∈ A, c i = (k : ℝ) - (n : ℝ)))

private lemma steinitzGoodSet_univ {n m : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    (hsum : ∑ i, v i = 0) : SteinitzGoodSet v Finset.univ m := by
  refine ⟨by simp, fun hnm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := ((m : ℝ) - (n : ℝ)) / (m : ℝ)
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm.le)) hm_pos.le
  have hα1 : α ≤ 1 := (div_le_one hm_pos).mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine ⟨fun _ ↦ α, fun _ _ ↦ ⟨hα0, hα1⟩, ?_, ?_⟩
  · rw [← Finset.smul_sum, hsum, smul_zero]
  · simp [α, mul_div_cancel₀ _ hm_pos.ne']

private lemma steinitzGoodSet_step {n m k : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    {A : Finset (Fin m)} (hA : SteinitzGoodSet v A (k + 1)) :
    ∃ i₀ ∈ A, SteinitzGoodSet v (A.erase i₀) k := by
  obtain ⟨hcard, hweights⟩ := hA
  by_cases hnk : n < k
  · obtain ⟨c₀, hc₀_01, hc₀_v, hc₀_s⟩ := hweights (by omega)
    have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hnk
      push_cast; linarith
    let α : ℝ := ((k : ℝ) - (n : ℝ)) / (((k + 1 : ℕ) : ℝ) - (n : ℝ))
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnk.le)) hden_pos.le
    have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by push_cast; linarith)
    let c₁ : Fin m → ℝ := fun i ↦ α * c₀ i
    have hc₁_01 : ∀ i ∈ A, 0 ≤ c₁ i ∧ c₁ i ≤ 1 := fun i hi ↦
      ⟨mul_nonneg hα0 (hc₀_01 i hi).1,
        by dsimp [c₁]; nlinarith [hα0, hα1, (hc₀_01 i hi).1, (hc₀_01 i hi).2]⟩
    have hc₁_v : ∑ i ∈ A, c₁ i • v i = 0 := by
      simp_rw [c₁, mul_smul, ← Finset.smul_sum, hc₀_v, smul_zero]
    have hc₁_s : ∑ i ∈ A, c₁ i = (k : ℝ) - (n : ℝ) := by
      dsimp [c₁]; rw [← Finset.mul_sum, hc₀_s]
      dsimp [α]; exact div_mul_cancel₀ _ hden_pos.ne'
    obtain ⟨c', hc'_01, hc'_f, hc'_card⟩ :=
      exists_unitInterval_weights_card_open_le_finrank A
        (fun i : Fin m ↦ (v i, (1 : ℝ))) c₁ hc₁_01
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = n + 1 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    rw [hfinrank] at hc'_card
    have hc'_v : ∑ i ∈ A, c' i • v i = 0 := by
      have h1 := congr_arg Prod.fst hc'_f
      simpa only [Prod.smul_mk, Prod.fst_sum, hc₁_v] using h1
    have hc'_s : ∑ i ∈ A, c' i = (k : ℝ) - (n : ℝ) := by
      have h2 := congr_arg Prod.snd hc'_f
      simpa only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.snd_sum, hc₁_s] using h2
    have hex_zero : ∃ i₀ ∈ A, c' i₀ = 0 := by
      by_contra hno
      push Not at hno
      let B := A.filter fun i ↦ 0 < c' i ∧ c' i < 1
      have hB_sub : B ⊆ A := Finset.filter_subset _ A
      have hpos_all : ∀ i ∈ A, 0 < c' i := fun i hi ↦
        lt_of_le_of_ne (hc'_01 i hi).1 (hno i hi).symm
      have hone_sdiff : ∀ i ∈ A \ B, c' i = 1 := fun i hi ↦ by
        obtain ⟨hiA, hiB⟩ := Finset.mem_sdiff.mp hi
        have hle1 := (hc'_01 i hiA).2
        have hpos := hpos_all i hiA
        by_contra hne1
        exact hiB (Finset.mem_filter.mpr ⟨hiA, hpos, lt_of_le_of_ne hle1 hne1⟩)
      have hsplit : ∑ i ∈ A, c' i = ∑ i ∈ A \ B, c' i + ∑ i ∈ B, c' i := by
        rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hB_sub]
      have hsdiff_sum : ∑ i ∈ A \ B, c' i = ((k + 1 : ℕ) : ℝ) - (B.card : ℝ) := by
        rw [Finset.sum_congr rfl hone_sdiff, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub, hcard,
          Nat.cast_sub ((Finset.card_le_card hB_sub).trans_eq hcard)]
      rcases B.eq_empty_or_nonempty with hB_emp | hB_ne
      · simp only [hB_emp, Finset.card_empty, Nat.cast_zero, sub_zero] at hsdiff_sum
        simp only [hB_emp, Finset.sum_empty, add_zero, hsdiff_sum, hc'_s] at hsplit
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hsplit; linarith
      · have hB_pos : 0 < ∑ i ∈ B, c' i :=
          Finset.sum_pos (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) hB_ne
        have hB_le : (B.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hc'_card
        rw [hc'_s, hsdiff_sum] at hsplit
        push_cast at hsplit hB_le; linarith
    obtain ⟨i₀, hi₀A, hi₀_zero⟩ := hex_zero
    refine ⟨i₀, hi₀A, ?_, fun _ ↦ ⟨c', fun i hi ↦ hc'_01 i (Finset.mem_of_mem_erase hi), ?_, ?_⟩⟩
    · rw [Finset.card_erase_of_mem hi₀A, hcard, Nat.add_sub_cancel]
    · rw [Finset.sum_erase_eq_sub hi₀A, hc'_v, hi₀_zero, zero_smul, sub_zero]
    · rw [Finset.sum_erase_eq_sub hi₀A, hc'_s, hi₀_zero, sub_zero]
  · obtain ⟨i₀, hi₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    refine ⟨i₀, hi₀A, ?_, fun hlt ↦ absurd hlt hnk⟩
    rw [Finset.card_erase_of_mem hi₀A, hcard, Nat.add_sub_cancel]

private lemma steinitzGoodSet_norm_le {n m k : ℕ} {v : Fin m → EuclideanSpace ℝ (Fin n)}
    (hnorm : ∀ i, ‖v i‖ ≤ 1) {A : Finset (Fin m)} (hA : SteinitzGoodSet v A k) :
    ‖∑ i ∈ A, v i‖ ≤ (n : ℝ) := by
  obtain ⟨hcard, hweights⟩ := hA
  by_cases hnk : n < k
  · obtain ⟨c, hc01, hcv, hcs⟩ := hweights hnk
    have heq : ∑ i ∈ A, v i = ∑ i ∈ A, (1 - c i) • v i := by
      have hsub : ∀ i ∈ A, (1 - c i) • v i = v i - c i • v i := fun i _ ↦ by
        rw [sub_smul, one_smul]
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, hcv, sub_zero]
    rw [heq]
    calc ‖∑ i ∈ A, (1 - c i) • v i‖
      _ ≤ ∑ i ∈ A, ‖(1 - c i) • v i‖ := norm_sum_le A _
      _ ≤ ∑ i ∈ A, (1 - c i) := Finset.sum_le_sum fun i hi ↦ by
        have h1 : 0 ≤ 1 - c i := sub_nonneg.mpr (hc01 i hi).2
        rw [norm_smul, Real.norm_of_nonneg h1]
        exact mul_le_of_le_one_right h1 (hnorm i)
      _ = (n : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hcs]
        ring
  · calc ‖∑ i ∈ A, v i‖
      _ ≤ ∑ i ∈ A, ‖v i‖ := norm_sum_le A _
      _ ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hnorm i
      _ = (k : ℝ) := by simp [hcard]
      _ ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hnk)

private lemma steinitz_polygonal_unit {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hsum : ∑ i, v i = 0) (hnorm : ∀ i, ‖v i‖ ≤ 1) :
    ∃ π : Equiv.Perm (Fin m), ∀ k ≤ m,
      ‖∑ i ∈ Finset.univ.filter (·.val < k), v (π i)‖ ≤ (n : ℝ) := by
  classical
  let chainStep : ℕ → Finset (Fin m) → Finset (Fin m) := fun j S ↦
    if h : SteinitzGoodSet v S (m - (j + 1) + 1) then
      S.erase (Classical.choose (steinitzGoodSet_step h))
    else S
  let chain : ℕ → Finset (Fin m) := Nat.rec Finset.univ chainStep
  have hchain_good : ∀ j ≤ m, SteinitzGoodSet v (chain j) (m - j) := by
    intro j
    induction j with
    | zero => intro _; simpa [chain] using steinitzGoodSet_univ hsum
    | succ j ih =>
      intro hj
      have hprev : SteinitzGoodSet v (chain j) (m - (j + 1) + 1) := by
        have h := ih (Nat.le_of_succ_le hj)
        rwa [(by omega : m - j = m - (j + 1) + 1)] at h
      have hnext : chain (j + 1) =
          (chain j).erase (Classical.choose (steinitzGoodSet_step hprev)) :=
        dite_eq_left hprev
      rw [hnext]
      exact (Classical.choose_spec (steinitzGoodSet_step hprev)).2
  let A : ℕ → Finset (Fin m) := fun k ↦ chain (m - k)
  have hA_good : ∀ k ≤ m, SteinitzGoodSet v (A k) k := fun k hk ↦ by
    have h := hchain_good (m - k) (by omega)
    dsimp [A]
    rwa [(by omega : m - (m - k) = k)] at h
  have hstep_A : ∀ k < m, ∃ x ∈ A (k + 1), A k = (A (k + 1)).erase x := fun k hk ↦ by
    let j := m - (k + 1)
    have hprev : SteinitzGoodSet v (chain j) (m - (j + 1) + 1) := by
      have h := hchain_good j (by omega)
      rwa [(by omega : m - j = m - (j + 1) + 1)] at h
    have hA1 : A (k + 1) = chain j := rfl
    have hA0 : A k = chain (j + 1) := congr_arg chain (by omega : m - k = j + 1)
    have hnext : chain (j + 1) =
        (chain j).erase (Classical.choose (steinitzGoodSet_step hprev)) :=
      dite_eq_left hprev
    exact ⟨Classical.choose (steinitzGoodSet_step hprev),
      by rw [hA1]; exact (Classical.choose_spec (steinitzGoodSet_step hprev)).1,
      by rw [hA0, hnext, hA1]⟩
  let elem : Fin m → Fin m := fun idx ↦ Classical.choose (hstep_A idx.val idx.isLt)
  have helem_mem : ∀ idx : Fin m, elem idx ∈ A (idx.val + 1) :=
    fun idx ↦ (Classical.choose_spec (hstep_A idx.val idx.isLt)).1
  have helem_erase : ∀ idx : Fin m, A idx.val = (A (idx.val + 1)).erase (elem idx) :=
    fun idx ↦ (Classical.choose_spec (hstep_A idx.val idx.isLt)).2
  have hA_mono : ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ k₂ → k₂ ≤ m → A k₁ ⊆ A k₂ := by
    intro k₁ k₂ hk₁
    induction hk₁ with
    | refl => intro _; exact Finset.Subset.refl _
    | @step r hkr ih =>
      intro hr1
      have hsub : A r ⊆ A (r + 1) := by
        rw [helem_erase ⟨r, hr1⟩]; exact Finset.erase_subset _ _
      exact (ih (Nat.le_of_succ_le hr1)).trans hsub
  have helem_inj : Function.Injective elem := by
    intro i₁ i₂ heq
    by_contra hne
    wlog hlt : i₁.val < i₂.val generalizing i₁ i₂
    · exact this heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
    have hmem : elem i₁ ∈ A i₂.val :=
      hA_mono (by omega : i₁.val + 1 ≤ i₂.val) i₂.isLt.le (helem_mem i₁)
    rw [helem_erase i₂, heq] at hmem
    exact Finset.notMem_erase _ _ hmem
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective elem (Finite.injective_iff_bijective.mp helem_inj)
  have hπ_apply : ∀ idx : Fin m, π idx = elem idx := fun _ ↦ rfl
  have himg : ∀ k ≤ m,
      Finset.image π (Finset.univ.filter (fun i : Fin m ↦ i.val < k)) = A k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hcard0 : (A 0).card = 0 := (hA_good 0 hk).1
      simp [Finset.card_eq_zero.mp hcard0]
    | succ k ih =>
      intro hk
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.val < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.image_insert, ih (Nat.le_of_succ_le hk), hπ_apply ⟨k, hk⟩,
        helem_erase ⟨k, hk⟩, Finset.insert_erase (helem_mem ⟨k, hk⟩)]
  refine ⟨π, fun k hk ↦ ?_⟩
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v (π i) =
      ∑ x ∈ A k, v x := by
    rw [← himg k hk, Finset.sum_image fun _ _ _ _ h ↦ π.injective h]
  rw [hsum_eq]
  exact steinitzGoodSet_norm_le hnorm (hA_good k hk)

/-- **Steinitz Polygonal Rearrangement Lemma**: if `m` vectors in `EuclideanSpace ℝ (Fin n)` have
zero sum and norms at most `C` (`0 ≤ C`), they can be permuted so that every prefix sum has norm
at most `n * C`. -/
theorem steinitz_polygonal_rearrangement {n m : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∑ i, v i = 0) (hnorm : ∀ i, ‖v i‖ ≤ C) :
    ∃ π : Equiv.Perm (Fin m), ∀ k ≤ m,
      ‖∑ i ∈ Finset.univ.filter (·.val < k), v (π i)‖ ≤ (n : ℝ) * C := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · refine ⟨Equiv.refl (Fin m), fun k _ ↦ ?_⟩
    have hv0 : ∀ i, v i = 0 := fun i ↦ norm_le_zero_iff.mp (hnorm i)
    simp [hv0]
  · let v' : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ C⁻¹ • v i
    have hsum' : ∑ i, v' i = 0 := by simp [v', ← Finset.smul_sum, hsum]
    have hnorm' : ∀ i, ‖v' i‖ ≤ 1 := fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
      exact inv_mul_le_one_of_le₀ (hnorm i) hC_pos.le
    obtain ⟨π, hπ⟩ := steinitz_polygonal_unit v' hsum' hnorm'
    refine ⟨π, fun k hk ↦ ?_⟩
    have hv_eq : ∀ i, v (π i) = C • v' (π i) := fun i ↦ (smul_inv_smul₀ hC_pos.ne' _).symm
    simp_rw [hv_eq, ← Finset.smul_sum, norm_smul, Real.norm_of_nonneg hC_pos.le, mul_comm C]
    exact mul_le_mul_of_nonneg_right (hπ k hk) hC_pos.le

private lemma exists_finset_ordering_bound {n : ℕ} (E : Finset ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnorm : ∀ x ∈ E, ‖u x‖ ≤ δ) (hsum : ‖∑ x ∈ E, u x‖ ≤ δ) :
    ∃ e : Fin E.card ≃ E, ∀ k ≤ E.card,
      ‖∑ i ∈ Finset.univ.filter (·.val < k), u (e i).1‖ ≤ ((n : ℝ) + 1) * δ := by
  let m := E.card
  let e₀ : Fin m ≃ E := E.equivFin.symm
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.snoc (fun i : Fin m ↦ u (e₀ i).1) (-∑ x ∈ E, u x)
  have hsum_v : ∑ j : Fin (m + 1), v j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    have he₀_sum : ∑ i : Fin m, u (e₀ i).1 = ∑ x ∈ E, u x := by
      rw [e₀.sum_comp (fun x : E ↦ u x.1), Finset.sum_coe_sort E u]
    rw [he₀_sum, add_neg_cancel]
  have hnorm_v : ∀ j : Fin (m + 1), ‖v j‖ ≤ δ := fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [v, Fin.snoc_last, norm_neg]; exact hsum
    · simp only [v, Fin.snoc_castSucc]; exact hnorm (e₀ i).1 (e₀ i).2
  obtain ⟨π, hπ⟩ := steinitz_polygonal_rearrangement v hδ hsum_v hnorm_v
  let j₀ : Fin (m + 1) := π.symm (Fin.last m)
  have hπj₀ : π j₀ = Fin.last m := π.apply_symm_apply _
  have h_ne : ∀ i : Fin m, π (j₀.succAbove i) ≠ Fin.last m := fun i h ↦
    j₀.succAbove_ne i (π.injective (h.trans hπj₀.symm))
  let φ : Fin m → Fin m := fun i ↦ (π (j₀.succAbove i)).castPred (h_ne i)
  have hφ_cast : ∀ i : Fin m, (φ i).castSucc = π (j₀.succAbove i) :=
    fun i ↦ Fin.castSucc_castPred _ _
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
    have h1 := congr_arg Fin.castSucc h
    rw [hφ_cast, hφ_cast] at h1
    exact j₀.succAbove_right_injective (π.injective h1)
  let e : Fin m ≃ E := (Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)).trans e₀
  have hue : ∀ i : Fin m, u (e i).1 = v (π (j₀.succAbove i)) := fun i ↦ by
    change u (e₀ (φ i)).1 = v (π (j₀.succAbove i))
    rw [← hφ_cast i]; simp [v]
  refine ⟨e, fun k hk ↦ ?_⟩
  have hkm : k ≤ m := hk
  simp_rw [hue]
  let S := Finset.image j₀.succAbove (Finset.univ.filter (fun i : Fin m ↦ i.val < k))
  have hS_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val < k), v (π (j₀.succAbove i)) =
      ∑ j ∈ S, v (π j) :=
    (Finset.sum_image (f := fun j ↦ v (π j)) fun _ _ _ _ h ↦ j₀.succAbove_right_injective h).symm
  rw [hS_sum]
  by_cases hkj₀ : k ≤ j₀.val
  · have hS_eq : S = Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k) := by
      ext j
      have hjm : j.val < m + 1 := j.isLt
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hlt : i.castSucc < j₀ := Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]; exact hi
      · intro hj
        have hj_lt_m : j.val < m := by omega
        refine ⟨⟨j.val, hj_lt_m⟩, hj, ?_⟩
        have hlt : (⟨j.val, hj_lt_m⟩ : Fin m).castSucc < j₀ :=
          Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    rw [hS_eq]
    exact (hπ k (by omega)).trans (by nlinarith)
  · have hj₀_lt : j₀.val < k := not_le.mp hkj₀
    have hj₀_notMem : j₀ ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨i, _, hi⟩; exact j₀.succAbove_ne i hi
    have hS_ins : insert j₀ S = Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k + 1) := by
      ext j
      have hjm : j.val < m + 1 := j.isLt
      simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · omega
        · by_cases hlt : i.castSucc < j₀
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), Fin.val_succ]; omega
      · intro hj
        rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
        · right
          have hj_lt_m : j.val < m := by omega
          refine ⟨⟨j.val, hj_lt_m⟩, by dsimp; omega, ?_⟩
          have hlt' : (⟨j.val, hj_lt_m⟩ : Fin m).castSucc < j₀ :=
            Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; exact hlt)
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
        · left; exact Fin.ext heq
        · right
          have hj1_lt_m : j.val - 1 < m := by omega
          refine ⟨⟨j.val - 1, hj1_lt_m⟩, by dsimp; omega, ?_⟩
          have hle' : j₀ ≤ (⟨j.val - 1, hj1_lt_m⟩ : Fin m).castSucc :=
            Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
          rw [Fin.succAbove_of_le_castSucc _ _ hle']
          ext; simp; omega
    have hsplit : ∑ j ∈ S, v (π j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k + 1), v (π j)) - v (π j₀) := by
      rw [← hS_ins, Finset.sum_insert hj₀_notMem, add_sub_cancel_left]
    rw [hsplit]
    calc ‖(∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k + 1), v (π j)) - v (π j₀)‖
      _ ≤ ‖∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.val < k + 1), v (π j)‖ +
          ‖v (π j₀)‖ := norm_sub_le _ _
      _ ≤ (n : ℝ) * δ + δ := add_le_add (hπ (k + 1) (by omega)) (hnorm_v (π j₀))
      _ = ((n : ℝ) + 1) * δ := by ring

/-! ### 3. Absolutely summable functionals, Hahn–Banach approximation, and block concatenation -/

private def absInnerSubmodule {n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {u | Summable fun m ↦ |inner ℝ u (a m)|}
  zero_mem' := by simp only [Set.mem_ofPred_eq, inner_zero_left, abs_zero]; exact summable_zero
  add_mem' {u w} hu hw := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) (hu.add hw)
    rw [inner_add_left]
    exact abs_add_le _ _
  smul_mem' r {u} hu := by
    have heq : (fun m ↦ |inner ℝ (r • u) (a m)|) = fun m ↦ |r| * |inner ℝ u (a m)| :=
      funext fun m ↦ by rw [real_inner_smul_left, abs_mul]
    rw [Set.mem_ofPred_eq, heq]
    exact hu.mul_left |r|

private lemma hasSeqSum_inner_right {n : ℕ} (u : EuclideanSpace ℝ (Fin n))
    {c : ℕ → EuclideanSpace ℝ (Fin n)} {s : EuclideanSpace ℝ (Fin n)} (hc : HasSeqSum c s) :
    HasSeqSum (fun m ↦ inner ℝ u (c m)) (inner ℝ u s) := by
  rw [hasSeqSum_iff] at hc ⊢
  refine (((innerSL ℝ u).continuous.tendsto s).comp hc).congr fun k ↦ ?_
  simp only [Function.comp_apply, innerSL_apply_apply, seqPartialSum_def, map_sum]

private lemma rearrangementSumSet_subset_vadd_orthogonal {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin n)} (ha : HasSeqSum a v₀) :
    rearrangementSumSet a ⊆
      (v₀ +ᵥ ·) '' ((absInnerSubmodule a)ᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro s hs
  obtain ⟨σ, hσ⟩ := mem_rearrangementSumSet_iff.mp hs
  refine ⟨s - v₀, ?_, by simp [vadd_eq_add]⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro u hu
  change Summable fun m ↦ |inner ℝ u (a m)| at hu
  have hu_abs : Summable fun m ↦ ‖inner ℝ u (a m)‖ := by
    simpa only [Real.norm_eq_abs] using hu
  have hu_sum : Summable fun m ↦ inner ℝ u (a m) := hu_abs.of_norm
  have h1 : inner ℝ u v₀ = ∑' m, inner ℝ u (a m) :=
    (hasSeqSum_inner_right u ha).unique (HasSeqSum.of_hasSum hu_sum.hasSum)
  have hu_σ : HasSum (fun m ↦ inner ℝ u (a (σ m))) (∑' m, inner ℝ u (a m)) :=
    σ.hasSum_iff.mpr hu_sum.hasSum
  have h2 : inner ℝ u s = ∑' m, inner ℝ u (a m) :=
    (hasSeqSum_inner_right u hσ).unique (HasSeqSum.of_hasSum hu_σ)
  rw [inner_sub_right, h2, h1, sub_self]

private lemma summable_norm_proj_absInnerSubmodule {n : ℕ}
    (a : ℕ → EuclideanSpace ℝ (Fin n)) :
    Summable fun m ↦ ‖(absInnerSubmodule a).starProjection (a m)‖ := by
  let G := absInnerSubmodule a
  let eb := stdOrthonormalBasis ℝ G
  have hproj : ∀ m, G.starProjection (a m) =
      ∑ i : Fin (Module.finrank ℝ G), inner ℝ (eb i : EuclideanSpace ℝ (Fin n)) (a m) •
        (eb i : EuclideanSpace ℝ (Fin n)) := fun m ↦ by
    rw [Submodule.starProjection_apply, eb.orthogonalProjectionOnto_apply_eq_sum (a m),
      Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Submodule.coe_smul _ _
  have hsum_each : ∀ i : Fin (Module.finrank ℝ G),
      Summable fun m ↦ |inner ℝ (eb i : EuclideanSpace ℝ (Fin n)) (a m)| :=
    fun i ↦ (eb i).2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (summable_sum (s := Finset.univ) fun i _ ↦ hsum_each i)
  rw [hproj m]
  calc ‖∑ i, inner ℝ (eb i : EuclideanSpace ℝ (Fin n)) (a m) •
        (eb i : EuclideanSpace ℝ (Fin n))‖
    _ ≤ ∑ i, ‖inner ℝ (eb i : EuclideanSpace ℝ (Fin n)) (a m) •
        (eb i : EuclideanSpace ℝ (Fin n))‖ := norm_sum_le _ _
    _ = ∑ i, |inner ℝ (eb i : EuclideanSpace ℝ (Fin n)) (a m)| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, Submodule.norm_coe, eb.orthonormal.1 i, mul_one]

private def tailUnitSubsumSet {n : ℕ} (b : ℕ → EuclideanSpace ℝ (Fin n)) (N₀ : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ (F : Finset ℕ) (c : ℕ → ℝ),
    (∀ m ∈ F, N₀ ≤ m) ∧ (∀ m ∈ F, 0 ≤ c m ∧ c m ≤ 1) ∧ y = ∑ m ∈ F, c m • b m}

private lemma convex_tailUnitSubsumSet {n : ℕ} (b : ℕ → EuclideanSpace ℝ (Fin n)) (N₀ : ℕ) :
    Convex ℝ (tailUnitSubsumSet b N₀) := by
  rintro y₁ ⟨F₁, c₁, hF₁, hc₁, rfl⟩ y₂ ⟨F₂, c₂, hF₂, hc₂, rfl⟩ r₁ r₂ hr₁ hr₂ hr12
  classical
  let F := F₁ ∪ F₂
  let c₁' : ℕ → ℝ := fun m ↦ if m ∈ F₁ then c₁ m else 0
  let c₂' : ℕ → ℝ := fun m ↦ if m ∈ F₂ then c₂ m else 0
  let c : ℕ → ℝ := fun m ↦ r₁ * c₁' m + r₂ * c₂' m
  have hc₁'_01 : ∀ m ∈ F, 0 ≤ c₁' m ∧ c₁' m ≤ 1 := fun m _ ↦ by
    dsimp [c₁']; split_ifs with hm
    · exact hc₁ m hm
    · exact ⟨le_rfl, zero_le_one⟩
  have hc₂'_01 : ∀ m ∈ F, 0 ≤ c₂' m ∧ c₂' m ≤ 1 := fun m _ ↦ by
    dsimp [c₂']; split_ifs with hm
    · exact hc₂ m hm
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨F, c, fun m hm ↦ ?_, fun m hm ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · exact hF₁ m hm₁
    · exact hF₂ m hm₂
  · exact ⟨add_nonneg (mul_nonneg hr₁ (hc₁'_01 m hm).1) (mul_nonneg hr₂ (hc₂'_01 m hm).1),
      calc r₁ * c₁' m + r₂ * c₂' m
        _ ≤ r₁ * 1 + r₂ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hc₁'_01 m hm).2 hr₁)
            (mul_le_mul_of_nonneg_left (hc₂'_01 m hm).2 hr₂)
        _ = 1 := by linarith⟩
  · have hs₁ : ∑ m ∈ F, c₁' m • b m = ∑ m ∈ F₁, c₁ m • b m := by
      rw [← Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by simp [c₁', hm]]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [c₁', hm]
    have hs₂ : ∑ m ∈ F, c₂' m • b m = ∑ m ∈ F₂, c₂ m • b m := by
      rw [← Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by simp [c₂', hm]]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [c₂', hm]
    have hlin : ∀ m ∈ F, c m • b m = r₁ • (c₁' m • b m) + r₂ • (c₂' m • b m) := fun m _ ↦ by
      simp [c, add_smul, mul_smul]
    rw [Finset.sum_congr rfl hlin, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      hs₁, hs₂]

private lemma mem_closure_tailUnitSubsumSet {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hb_sum : HasSeqSum (fun m ↦ (absInnerSubmodule a)ᗮ.starProjection (a m)) b₀)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (absInnerSubmodule a)ᗮ) (N₀ : ℕ) :
    w ∈ closure (tailUnitSubsumSet (fun m ↦ (absInnerSubmodule a)ᗮ.starProjection (a m)) N₀) := by
  let G := absInnerSubmodule a
  let M := Gᗮ
  let b : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ M.starProjection (a m)
  let K := tailUnitSubsumSet b N₀
  by_contra hnot_cl
  obtain ⟨φ, α, hφ_lt, hα_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_tailUnitSubsumSet b N₀).closure isClosed_closure
      hnot_cl
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := ⟨∅, fun _ ↦ 0, by simp, by simp, by simp⟩
  have hα_pos : 0 < α := by simpa using hφ_lt 0 (subset_closure h0K)
  let u₀ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
  let u := M.starProjection u₀
  have huM : u ∈ M := M.starProjection_apply_mem u₀
  have hu_eq_φ : ∀ y ∈ M, inner ℝ u y = φ y := fun y hy ↦ by
    have horth : inner ℝ (u₀ - u) y = 0 := Submodule.starProjection_inner_eq_zero u₀ y hy
    calc inner ℝ u y
      _ = inner ℝ u₀ y - inner ℝ (u₀ - u) y := by rw [inner_sub_left, sub_sub_cancel]
      _ = φ y := by rw [horth, sub_zero, InnerProductSpace.toDual_symm_apply]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h0 := hu_eq_φ w hw
    rw [hu0, inner_zero_left] at h0
    linarith
  have hnot_abs : ¬ Summable (fun m ↦ |inner ℝ u (b m)|) := by
    intro hsum_b
    have heq_ab : (fun m ↦ |inner ℝ u (a m)|) = fun m ↦ |inner ℝ u (b m)| := funext fun m ↦ by
      have hb_val : b m = a m - G.starProjection (a m) :=
        Submodule.starProjection_orthogonal_val (a m)
      have hp_mem : G.starProjection (a m) ∈ G := G.starProjection_apply_mem (a m)
      have hup : inner ℝ u (G.starProjection (a m)) = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal G u).mp huM _ hp_mem
      rw [hb_val, inner_sub_right, hup, sub_zero]
    have huG : u ∈ G := by change Summable fun m ↦ |inner ℝ u (a m)|; rwa [heq_ab]
    have hubot : u ∈ G ⊓ Gᗮ := ⟨huG, huM⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hubot
    exact hu_ne hubot
  have hf_cc : IsConditionallyConvergent (fun m ↦ inner ℝ u (b m)) := by
    rw [isConditionallyConvergent_iff, isSeqAbsSummable_iff_summable_norm]
    refine ⟨(hasSeqSum_inner_right u hb_sum).isSeqSummable, ?_⟩
    simpa only [Real.norm_eq_abs] using hnot_abs
  have hpos_top : Filter.Tendsto (seqPartialSum (posTerms fun m ↦ inner ℝ u (b m)))
      Filter.atTop Filter.atTop :=
    hasExtendedSeqSum_top_iff.mp hf_cc.isConditionallyConvergable.2.1
  obtain ⟨N₁, hN₁_top⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hpos_top
      (seqPartialSum (posTerms fun m ↦ inner ℝ u (b m)) N₀ + α + 1))
  let N₂ := max N₀ N₁
  have hN₀₂ : N₀ ≤ N₂ := le_max_left N₀ N₁
  have hgt : α < seqPartialSum (posTerms fun m ↦ inner ℝ u (b m)) N₂ -
      seqPartialSum (posTerms fun m ↦ inner ℝ u (b m)) N₀ := by
    linarith [hN₁_top N₂ (le_max_right N₀ N₁)]
  rw [seqPartialSum_def, seqPartialSum_def, ← Finset.sum_Ico_eq_sub _ hN₀₂] at hgt
  let F := (Finset.Ico N₀ N₂).filter fun m ↦ 0 < inner ℝ u (b m)
  have hF_sum : ∑ m ∈ F, inner ℝ u (b m) =
      ∑ m ∈ Finset.Ico N₀ N₂, posTerms (fun m ↦ inner ℝ u (b m)) m := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ (posTerms_def (fun k ↦ inner ℝ u (b k)) m).symm
  let y := ∑ m ∈ F, b m
  have hyK : y ∈ K := ⟨F, fun _ ↦ 1,
    fun m hm ↦ (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, by simp [y]⟩
  have hφy_lt : φ y < α := hφ_lt y (subset_closure hyK)
  have hφy_eq : φ y = ∑ m ∈ F, inner ℝ u (b m) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (hu_eq_φ (b m) (M.starProjection_apply_mem (a m))).symm
  linarith [hF_sum, hφy_eq]

private lemma exists_finset_subsum_approx {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n)} {b₀ : EuclideanSpace ℝ (Fin n)}
    (hb_sum : HasSeqSum (fun m ↦ (absInnerSubmodule a)ᗮ.starProjection (a m)) b₀)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ (absInnerSubmodule a)ᗮ)
    (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (∀ m ∈ F, N₀ ≤ m) ∧
      ‖(∑ m ∈ F, (absInnerSubmodule a)ᗮ.starProjection (a m)) - w‖ < ε := by
  let b : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (absInnerSubmodule a)ᗮ.starProjection (a m)
  have hden_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hb_zero := hb_sum.tendsto_zero
  obtain ⟨B₁, hB₁⟩ := Metric.tendsto_atTop.mp hb_zero (ε / (2 * ((n : ℝ) + 1)))
    (div_pos hε hden_pos)
  let N₁ := max N₀ B₁
  have hcl := mem_closure_tailUnitSubsumSet hb_sum hw N₁
  obtain ⟨y, ⟨F, c, hF_ge, hc01, rfl⟩, hy_dist⟩ :=
    Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  rw [dist_eq_norm_sub'] at hy_dist
  obtain ⟨c', hc'01, hc'_sum, hc'_card⟩ :=
    exists_unitInterval_weights_card_open_le_finrank F b c hc01
  rw [finrank_euclideanSpace_fin] at hc'_card
  classical
  let F' := F.filter fun m ↦ c' m = 1
  let B := F.filter fun m ↦ 0 < c' m ∧ c' m < 1
  refine ⟨F', fun m hm ↦ (le_max_left N₀ B₁).trans (hF_ge m (Finset.mem_filter.mp hm).1), ?_⟩
  let ind : ℕ → ℝ := fun m ↦ if c' m = 1 then 1 else 0
  have hF'_sum : ∑ m ∈ F', b m = ∑ m ∈ F, ind m • b m := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp [ind]; split_ifs <;> simp
  have hdiff_eq : (∑ m ∈ F', b m) - ∑ m ∈ F, c m • b m = ∑ m ∈ B, (-c' m) • b m := by
    rw [← hc'_sum, hF'_sum, ← Finset.sum_sub_distrib]
    have hsub_term : ∀ m ∈ F, ind m • b m - c' m • b m = (ind m - c' m) • b m :=
      fun m _ ↦ (sub_smul _ _ _).symm
    rw [Finset.sum_congr rfl hsub_term]
    rw [← Finset.sum_subset (s₁ := B) (s₂ := F) (Finset.filter_subset _ F)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hne1 : c' m ≠ 1 := (Finset.mem_filter.mp hm).2.2.ne
      simp [ind, hne1]
    · intro m hmF hmB
      obtain ⟨h0, h1⟩ := hc'01 m hmF
      rcases eq_or_lt_of_le h0 with h0_eq | h0_lt
      · have hc0 : c' m = 0 := h0_eq.symm
        simp [ind, hc0]
      · rcases eq_or_lt_of_le h1 with h1_eq | h1_lt
        · simp [ind, h1_eq]
        · exact absurd (Finset.mem_filter.mpr ⟨hmF, h0_lt, h1_lt⟩) hmB
  have hround_lt : ‖(∑ m ∈ F', b m) - ∑ m ∈ F, c m • b m‖ < ε / 2 := by
    rw [hdiff_eq]
    calc ‖∑ m ∈ B, (-c' m) • b m‖
      _ ≤ ∑ m ∈ B, ‖(-c' m) • b m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ B, (ε / (2 * ((n : ℝ) + 1))) := Finset.sum_le_sum fun m hm ↦ by
        obtain ⟨hmF, hc'_pos, hc'_lt⟩ := Finset.mem_filter.mp hm
        have hm_norm : ‖b m‖ ≤ ε / (2 * ((n : ℝ) + 1)) := by
          have h := hB₁ m ((le_max_right N₀ B₁).trans (hF_ge m hmF))
          rw [dist_zero_right] at h; exact h.le
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hc'_pos.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc'_lt.le).trans hm_norm
      _ = (B.card : ℝ) * (ε / (2 * ((n : ℝ) + 1))) := by simp
      _ ≤ (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc'_card) (div_nonneg hε.le hden_pos.le)
      _ < ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden_pos)
      _ = ε / 2 := by field_simp
  calc ‖(∑ m ∈ F', b m) - w‖
    _ = ‖((∑ m ∈ F', b m) - ∑ m ∈ F, c m • b m) + ((∑ m ∈ F, c m • b m) - w)‖ := by abel_nf
    _ ≤ ‖(∑ m ∈ F', b m) - ∑ m ∈ F, c m • b m‖ + ‖(∑ m ∈ F, c m • b m) - w‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hround_lt hy_dist
    _ = ε := add_halves ε

private lemma exists_disjoint_block_equiv
    {E : ℕ → Finset ℕ}
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂))
    (hcov : ∀ m : ℕ, ∃ k : ℕ, m ∈ E k)
    (e : ∀ k : ℕ, Fin (E k).card ≃ E k) :
    ∃ (σ : ℕ ≃ ℕ) (blk : ℕ → ℕ),
      (∀ i, ∑ j ∈ Finset.range (blk i), (E j).card ≤ i) ∧
      (∀ i, i < ∑ j ∈ Finset.range (blk i + 1), (E j).card) ∧
      Filter.Tendsto blk Filter.atTop Filter.atTop ∧
      (∀ (k : ℕ) (idx : Fin (E k).card),
        σ ((∑ j ∈ Finset.range k, (E j).card) + idx.val) = (e k idx).1) ∧
      (∀ k : ℕ, Finset.image σ (Finset.range (∑ j ∈ Finset.range k, (E j).card)) =
        (Finset.range k).biUnion E) := by
  classical
  let C : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, (E j).card
  have hC_zero : C 0 = 0 := by simp [C]
  have hC_succ : ∀ k, C (k + 1) = C k + (E k).card := fun k ↦ Finset.sum_range_succ _ k
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun k ↦ by rw [hC_succ]; omega
  have hC_unbdd : ∀ i : ℕ, ∃ k : ℕ, i < C (k + 1) := fun i ↦ by
    let idxOf : ℕ → ℕ := fun m ↦ Nat.find (hcov m)
    let K := (Finset.range (i + 1)).sup idxOf + 1
    have hsub : Finset.range (i + 1) ⊆ (Finset.range K).biUnion E := fun m hm ↦ by
      refine Finset.mem_biUnion.mpr ⟨idxOf m, Finset.mem_range.mpr ?_, Nat.find_spec (hcov m)⟩
      have hle : idxOf m ≤ (Finset.range (i + 1)).sup idxOf := Finset.le_sup hm
      omega
    have hcard_le : i + 1 ≤ ((Finset.range K).biUnion E).card := by
      simpa using Finset.card_le_card hsub
    have hbi_card : ((Finset.range K).biUnion E).card = C K :=
      Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hdisj hne
    rw [hbi_card] at hcard_le
    exact ⟨K, lt_of_lt_of_le (Nat.lt_succ_self i) (hcard_le.trans (hC_mono (Nat.le_succ K)))⟩
  let blk : ℕ → ℕ := fun i ↦ Nat.find (hC_unbdd i)
  have hblk_lt : ∀ i, i < C (blk i + 1) := fun i ↦ Nat.find_spec (hC_unbdd i)
  have hblk_ge : ∀ i, C (blk i) ≤ i := fun i ↦ by
    rcases Nat.eq_zero_or_pos (blk i) with h0 | hpos
    · simp [h0, hC_zero]
    · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hmin := Nat.find_min (hC_unbdd i) (by omega : k' < blk i)
      rw [hk']
      exact not_lt.mp hmin
  have hblk_eq_iff : ∀ i k, blk i = k ↔ C k ≤ i ∧ i < C (k + 1) := fun i k ↦ by
    refine ⟨fun h ↦ h ▸ ⟨hblk_ge i, hblk_lt i⟩, fun ⟨hge, hlt⟩ ↦ ?_⟩
    rw [Nat.find_eq_iff]
    refine ⟨hlt, fun j hj ↦ not_lt.mpr ((hC_mono (by omega : j + 1 ≤ k)).trans hge)⟩
  let kOf : ℕ → ℕ := fun m ↦ Nat.find (hcov m)
  have hkOf_mem : ∀ m, m ∈ E (kOf m) := fun m ↦ Nat.find_spec (hcov m)
  have hkOf_unique : ∀ m k, m ∈ E k → kOf m = k := fun m k hm ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hkOf_mem m) hm
  have hblk_sub_lt : ∀ i, i - C (blk i) < (E (blk i)).card := fun i ↦ by
    have h1 := hblk_ge i
    have h2 := hblk_lt i
    rw [hC_succ] at h2
    omega
  have he_congr : ∀ {k₁ k₂ i : ℕ} (hk : k₁ = k₂) (h₁ : i - C k₁ < (E k₁).card)
      (h₂ : i - C k₂ < (E k₂).card),
      (e k₁ ⟨i - C k₁, h₁⟩).1 = (e k₂ ⟨i - C k₂, h₂⟩).1 := by
    rintro k₁ _ i rfl h₁ h₂; rfl
  have he_symm_congr : ∀ {k₁ k₂ m : ℕ} (hk : k₁ = k₂) (h₁ : m ∈ E k₁) (h₂ : m ∈ E k₂),
      C k₁ + ((e k₁).symm ⟨m, h₁⟩).val = C k₂ + ((e k₂).symm ⟨m, h₂⟩).val := by
    rintro k₁ _ m rfl h₁ h₂; rfl
  let σ : ℕ ≃ ℕ :=
    { toFun := fun i ↦ (e (blk i) ⟨i - C (blk i), hblk_sub_lt i⟩).1
      invFun := fun m ↦ C (kOf m) + ((e (kOf m)).symm ⟨m, hkOf_mem m⟩).val
      left_inv := fun i ↦ by
        let r : Fin (E (blk i)).card := ⟨i - C (blk i), hblk_sub_lt i⟩
        let m := (e (blk i) r).1
        have hk_eq : kOf m = blk i := hkOf_unique m (blk i) (e (blk i) r).2
        refine (he_symm_congr hk_eq (hkOf_mem m) (e (blk i) r).2).trans ?_
        rw [(e (blk i)).symm_apply_apply r]
        exact Nat.add_sub_of_le (hblk_ge i)
      right_inv := fun m ↦ by
        let k := kOf m
        let r := (e k).symm ⟨m, hkOf_mem m⟩
        let i := C k + r.val
        have hi_blk : blk i = k :=
          (hblk_eq_iff i k).mpr ⟨Nat.le_add_right _ _, by rw [hC_succ]; omega⟩
        have hlt_k : i - C k < (E k).card := by dsimp [i]; omega
        refine (he_congr hi_blk (hblk_sub_lt i) hlt_k).trans ?_
        have hr_eq : (⟨i - C k, hlt_k⟩ : Fin (E k).card) = r := by ext; dsimp [i]; omega
        rw [hr_eq]
        exact congr_arg Subtype.val ((e k).apply_symm_apply ⟨m, hkOf_mem m⟩) }
  have hσ_add : ∀ (k : ℕ) (idx : Fin (E k).card), σ (C k + idx.val) = (e k idx).1 := by
    intro k idx
    have hi_blk : blk (C k + idx.val) = k :=
      (hblk_eq_iff (C k + idx.val) k).mpr ⟨Nat.le_add_right _ _, by rw [hC_succ]; omega⟩
    have hlt_k : (C k + idx.val) - C k < (E k).card := by simp
    refine (he_congr hi_blk (hblk_sub_lt (C k + idx.val)) hlt_k).trans ?_
    have hidx : (⟨(C k + idx.val) - C k, hlt_k⟩ : Fin (E k).card) = idx := by ext; simp
    rw [hidx]
  have himg_range_C : ∀ k : ℕ,
      Finset.image σ (Finset.range (C k)) = (Finset.range k).biUnion E := by
    intro k
    induction k with
    | zero => simp [hC_zero]
    | succ k ih =>
      have hsplit : Finset.range (C (k + 1)) =
          Finset.range (C k) ∪ Finset.Ico (C k) (C (k + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := hC_mono (Nat.le_add_right k 1); omega
      have himg_Ico : Finset.image σ (Finset.Ico (C k) (C (k + 1))) = E k := by
        ext m
        simp only [Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨i, ⟨hge, hlt⟩, rfl⟩
          rw [hC_succ] at hlt
          let idx : Fin (E k).card := ⟨i - C k, by omega⟩
          have hi : i = C k + idx.val := by dsimp [idx]; omega
          rw [hi, hσ_add k idx]
          exact (e k idx).2
        · intro hm
          let idx := (e k).symm ⟨m, hm⟩
          refine ⟨C k + idx.val, ⟨Nat.le_add_right _ _, by rw [hC_succ]; omega⟩, ?_⟩
          rw [hσ_add k idx]
          exact congr_arg Subtype.val ((e k).apply_symm_apply ⟨m, hm⟩)
      rw [hsplit, Finset.image_union, ih, himg_Ico, Finset.range_add_one, Finset.biUnion_insert,
        Finset.union_comm]
  have hblk_top : Filter.Tendsto blk Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨C K, fun M' hM' ↦ by
      by_contra hlt
      have hle : C (blk M' + 1) ≤ C K := hC_mono (by omega)
      exact not_lt_of_ge (hle.trans hM') (hblk_lt M')⟩
  exact ⟨σ, blk, hblk_ge, hblk_lt, hblk_top, hσ_add, himg_range_C⟩

private lemma hasSeqSum_of_disjoint_blocks {n : ℕ}
    (b : ℕ → EuclideanSpace ℝ (Fin n)) (target : EuclideanSpace ℝ (Fin n))
    (E : ℕ → Finset ℕ)
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂))
    (hcov : ∀ m : ℕ, ∃ k : ℕ, m ∈ E k)
    (hcumul : Filter.Tendsto (fun k : ℕ ↦ ∑ m ∈ (Finset.range (k + 1)).biUnion E, b m)
      Filter.atTop (nhds target))
    (δ : ℕ → ℝ) (hδ_nonneg : ∀ k, 0 ≤ δ k)
    (hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hnorm_E : ∀ k, ∀ m ∈ E k, ‖b m‖ ≤ δ k)
    (hsum_E : ∀ k, ‖∑ m ∈ E k, b m‖ ≤ δ k) :
    ∃ σ : ℕ ≃ ℕ, HasSeqSum (b ∘ σ) target := by
  classical
  let e : ∀ k : ℕ, Fin (E k).card ≃ E k := fun k ↦
    Classical.choose (exists_finset_ordering_bound (E k) b (hδ_nonneg k) (hnorm_E k) (hsum_E k))
  have he_bound : ∀ (k r : ℕ), r ≤ (E k).card →
      ‖∑ idx ∈ Finset.univ.filter (fun idx : Fin (E k).card ↦ idx.val < r), b (e k idx).1‖ ≤
        ((n : ℝ) + 1) * δ k :=
    fun k ↦ Classical.choose_spec
      (exists_finset_ordering_bound (E k) b (hδ_nonneg k) (hnorm_E k) (hsum_E k))
  let C : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, (E j).card
  have hC_succ : ∀ k, C (k + 1) = C k + (E k).card := fun k ↦ Finset.sum_range_succ _ k
  obtain ⟨σ, blk, hblk_ge', hblk_lt', hblk_top, hσ_add, himg_range_C⟩ :=
    exists_disjoint_block_equiv hdisj hcov e
  have hblk_ge : ∀ i, C (blk i) ≤ i := hblk_ge'
  have hblk_lt : ∀ i, i < C (blk i + 1) := hblk_lt'
  have hsum_Ico : ∀ (k M' : ℕ), C k ≤ M' → M' ≤ C (k + 1) →
      ∑ i ∈ Finset.Ico (C k) M', b (σ i) =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin (E k).card ↦ idx.val < M' - C k),
          b (e k idx).1 := by
    intro k M' hge hle
    rw [hC_succ] at hle
    have hIco_eq : Finset.Ico (C k) M' =
        Finset.image (fun idx : Fin (E k).card ↦ C k + idx.val)
          (Finset.univ.filter (fun idx : Fin (E k).card ↦ idx.val < M' - C k)) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨i - C k, by omega⟩, by simp; omega, by simp; omega⟩
      · rintro ⟨idx, hlt, rfl⟩; omega
    rw [hIco_eq, Finset.sum_image fun idx₁ _ idx₂ _ h ↦ Fin.ext (Nat.add_left_cancel h)]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [hσ_add k idx]
  refine ⟨σ, ?_⟩
  rw [hasSeqSum_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hcumul (ε / 2) (half_pos hε)
  have hscale_zero : Filter.Tendsto (fun k ↦ ((n : ℝ) + 1) * δ k) Filter.atTop (nhds 0) := by
    simpa using hδ_zero.const_mul ((n : ℝ) + 1)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hscale_zero (ε / 2) (half_pos hε)
  let K := max (K₁ + 1) K₂
  obtain ⟨M₀, hM₀⟩ := (Filter.tendsto_atTop.mp hblk_top K).exists_forall_of_atTop
  refine ⟨M₀, fun M' hM' ↦ ?_⟩
  have hblk_ge_K : K ≤ blk M' := hM₀ M' hM'
  have hblk_pos : 1 ≤ blk M' := (Nat.le_add_left 1 K₁).trans ((le_max_left _ _).trans hblk_ge_K)
  let j := blk M' - 1
  have hblk_j : blk M' = j + 1 := (Nat.sub_add_cancel hblk_pos).symm
  have hj_ge_K₁ : K₁ ≤ j := by have := le_max_left (K₁ + 1) K₂; omega
  have hblk_ge_K₂ : K₂ ≤ blk M' := (le_max_right _ _).trans hblk_ge_K
  have hsplit_M' : seqPartialSum (b ∘ σ) M' =
      (∑ m ∈ (Finset.range (j + 1)).biUnion E, b m) +
        ∑ i ∈ Finset.Ico (C (blk M')) M', b (σ i) := by
    rw [seqPartialSum_def]
    simp only [Function.comp_apply]
    have hrng : Finset.range M' = Finset.range (C (blk M')) ∪ Finset.Ico (C (blk M')) M' := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have := hblk_ge M'; omega
    have hdisj_rng : Disjoint (Finset.range (C (blk M'))) (Finset.Ico (C (blk M')) M') := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂; exact absurd (Finset.mem_Ico.mp hi₂).1 (not_le.mpr (Finset.mem_range.mp hi₁))
    rw [hrng, Finset.sum_union hdisj_rng]
    congr 1
    have himg_sum : ∑ i ∈ Finset.range (C (blk M')), b (σ i) =
        ∑ m ∈ Finset.image σ (Finset.range (C (blk M'))), b m :=
      (Finset.sum_image fun _ _ _ _ h ↦ σ.injective h).symm
    rw [himg_sum, himg_range_C (blk M'), hblk_j]
  have hintra_le : ‖∑ i ∈ Finset.Ico (C (blk M')) M', b (σ i)‖ < ε / 2 := by
    rw [hsum_Ico (blk M') M' (hblk_ge M') (hblk_lt M').le]
    have h1 := he_bound (blk M') (M' - C (blk M'))
      (by have := hblk_lt M'; rw [hC_succ] at this; omega)
    have h2 := hK₂ (blk M') hblk_ge_K₂
    rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (hδ_nonneg _))] at h2
    exact h1.trans_lt h2
  have hcum_lt : dist (∑ m ∈ (Finset.range (j + 1)).biUnion E, b m) target < ε / 2 :=
    hK₁ j hj_ge_K₁
  rw [dist_eq_norm_sub] at hcum_lt ⊢
  rw [hsplit_M']
  calc ‖(∑ m ∈ (Finset.range (j + 1)).biUnion E, b m) +
        (∑ i ∈ Finset.Ico (C (blk M')) M', b (σ i)) - target‖
    _ = ‖((∑ m ∈ (Finset.range (j + 1)).biUnion E, b m) - target) +
        (∑ i ∈ Finset.Ico (C (blk M')) M', b (σ i))‖ := by abel_nf
    _ ≤ ‖(∑ m ∈ (Finset.range (j + 1)).biUnion E, b m) - target‖ +
        ‖∑ i ∈ Finset.Ico (C (blk M')) M', b (σ i)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hcum_lt hintra_le
    _ = ε := add_halves ε

private lemma exists_equiv_hasSeqSum_of_approx_chains {n : ℕ}
    (b : ℕ → EuclideanSpace ℝ (Fin n)) (b₀ w : EuclideanSpace ℝ (Fin n))
    (hb_sum : HasSeqSum b b₀)
    (N : ℕ → ℕ) (F : ℕ → Finset ℕ)
    (hN_zero : N 0 = 0)
    (hN_lt : ∀ k, N k < N (k + 1))
    (hF_ge : ∀ k, ∀ m ∈ F k, N k ≤ m)
    (hF_lt : ∀ k, ∀ m ∈ F k, m < N (k + 1))
    (hF_approx : ∀ k, ‖(∑ m ∈ F k, b m) - w‖ < 1 / ((k : ℝ) + 1))
    (hb_tail : ∀ k m, N (k + 1) ≤ m → ‖b m‖ < 1 / ((k : ℝ) + 1)) :
    ∃ σ : ℕ ≃ ℕ, HasSeqSum (b ∘ σ) (b₀ + w) := by
  classical
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hF_sub : ∀ k, F k ⊆ Finset.Ico (N k) (N (k + 1)) :=
    fun k m hm ↦ Finset.mem_Ico.mpr ⟨hF_ge k m hm, hF_lt k m hm⟩
  let E : ℕ → Finset ℕ := fun k ↦ match k with
    | 0 => F 0
    | k + 1 => (Finset.Ico (N k) (N (k + 1)) \ F k) ∪ F (k + 1)
  have hdisj_step : ∀ k, Disjoint (Finset.range (N k) ∪ F k) (E (k + 1)) := fun k ↦ by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have hm_lt : m < N (k + 1) := by
      rcases Finset.mem_union.mp hm₁ with hr | hFk
      · exact (Finset.mem_range.mp hr).trans (hN_lt k)
      · exact hF_lt k m hFk
    rcases Finset.mem_union.mp hm₂ with hsdiff | hFk1
    · obtain ⟨hIco, hnotFk⟩ := Finset.mem_sdiff.mp hsdiff
      rcases Finset.mem_union.mp hm₁ with hr | hFk
      · exact absurd (Finset.mem_Ico.mp hIco).1 (not_le.mpr (Finset.mem_range.mp hr))
      · exact hnotFk hFk
    · exact absurd (hF_ge (k + 1) m hFk1) (not_le.mpr hm_lt)
  have hunion_step : ∀ k, (Finset.range (N k) ∪ F k) ∪ E (k + 1) =
      Finset.range (N (k + 1)) ∪ F (k + 1) := fun k ↦ by
    change (Finset.range (N k) ∪ F k) ∪ ((Finset.Ico (N k) (N (k + 1)) \ F k) ∪ F (k + 1)) = _
    rw [← Finset.union_assoc, Finset.union_assoc (Finset.range (N k)),
      Finset.union_sdiff_of_subset (hF_sub k)]
    have hrng : Finset.range (N k) ∪ Finset.Ico (N k) (N (k + 1)) = Finset.range (N (k + 1)) := by
      ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      have := hN_lt k; omega
    rw [hrng]
  have hbiUnion_eq : ∀ k, (Finset.range (k + 1)).biUnion E = Finset.range (N k) ∪ F k := by
    intro k; induction k with
    | zero => simp [E, hN_zero]
    | succ k ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ih, hunion_step k]
  have hE_disj : Pairwise fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₂ ≠ 0)
    have hsub : E j₁ ⊆ (Finset.range (k + 1)).biUnion E :=
      Finset.subset_biUnion_of_mem E (Finset.mem_range.mpr hlt)
    rw [hbiUnion_eq k] at hsub
    exact Disjoint.mono_left hsub (hdisj_step k)
  have hE_cov : ∀ m : ℕ, ∃ k : ℕ, m ∈ E k := fun m ↦ by
    have hm_lt : m < N (m + 1) := (Nat.lt_succ_self m).trans_le (hN_mono.id_le (m + 1))
    have hm_in : m ∈ (Finset.range (m + 2)).biUnion E := by
      rw [hbiUnion_eq (m + 1)]
      exact Finset.mem_union_left _ (Finset.mem_range.mpr hm_lt)
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hm_in
    exact ⟨k, hk⟩
  have hcumul_eq : ∀ k, ∑ m ∈ (Finset.range (k + 1)).biUnion E, b m =
      seqPartialSum b (N k) + ∑ m ∈ F k, b m := fun k ↦ by
    have hdisj_rf : Disjoint (Finset.range (N k)) (F k) := by
      rw [Finset.disjoint_left]
      intro m hr hFk; exact absurd (hF_ge k m hFk) (not_le.mpr (Finset.mem_range.mp hr))
    rw [hbiUnion_eq k, Finset.sum_union hdisj_rf, seqPartialSum_def]
  have hF_tendsto : Filter.Tendsto (fun k ↦ ∑ m ∈ F k, b m) Filter.atTop (nhds w) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 := hF_approx k
    have h2 := hK k hk
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h2
    rw [dist_eq_norm_sub]
    exact h1.trans h2
  have hcumul_tendsto : Filter.Tendsto (fun k ↦ ∑ m ∈ (Finset.range (k + 1)).biUnion E, b m)
      Filter.atTop (nhds (b₀ + w)) := by
    simp_rw [hcumul_eq]
    exact (hb_sum.comp hN_mono.tendsto_atTop).add hF_tendsto
  have hblock_sum_zero : Filter.Tendsto (fun k ↦ ‖∑ m ∈ E k, b m‖) Filter.atTop (nhds 0) := by
    have hsucc : Filter.Tendsto (fun k ↦ ‖∑ m ∈ E (k + 1), b m‖) Filter.atTop (nhds 0) := by
      have heq : ∀ k, ∑ m ∈ E (k + 1), b m =
          (∑ m ∈ (Finset.range (k + 2)).biUnion E, b m) -
            (∑ m ∈ (Finset.range (k + 1)).biUnion E, b m) := fun k ↦ by
        have h1 : (Finset.range (k + 2)).biUnion E =
            (Finset.range (k + 1)).biUnion E ∪ E (k + 1) := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        have hd : Disjoint ((Finset.range (k + 1)).biUnion E) (E (k + 1)) := by
          rw [hbiUnion_eq k]; exact hdisj_step k
        rw [h1, Finset.sum_union hd, add_sub_cancel_left]
      have hdiff : Filter.Tendsto (fun k ↦ ∑ m ∈ E (k + 1), b m) Filter.atTop (nhds 0) := by
        simp_rw [heq, ← sub_self (b₀ + w)]
        exact (hcumul_tendsto.comp (Filter.tendsto_add_atTop_nat 1)).sub hcumul_tendsto
      exact hdiff.norm.trans (by simp)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc
  let supNN : ℕ → NNReal := fun k ↦ (E k).sup fun m ↦ ‖b m‖₊
  let supNorm : ℕ → ℝ := fun k ↦ (supNN k : ℝ)
  have hsup_zero : Filter.Tendsto supNorm Filter.atTop (nhds 0) := by
    have hsucc2 : Filter.Tendsto (fun k ↦ supNorm (k + 2)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ NNReal.coe_nonneg (supNN (k + 2))) (fun k ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      let bound : NNReal := ⟨1 / ((k : ℝ) + 1), by positivity⟩
      change (supNN (k + 2) : ℝ) ≤ (bound : ℝ)
      exact NNReal.coe_le_coe.mpr <| Finset.sup_le fun m hm ↦ by
        have hm_ge : N (k + 1) ≤ m := by
          rcases Finset.mem_union.mp hm with hsdiff | hFk2
          · exact (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hsdiff).1).1
          · exact (hN_lt (k + 1)).le.trans (hF_ge (k + 2) m hFk2)
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hb_tail k m hm_ge).le
    exact (Filter.tendsto_add_atTop_iff_nat 2).mp hsucc2
  let δ : ℕ → ℝ := fun k ↦ max (supNorm k) ‖∑ m ∈ E k, b m‖
  have hδ_nonneg : ∀ k, 0 ≤ δ k := fun k ↦ le_max_of_le_right (norm_nonneg _)
  have hδ_zero : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    simpa only [max_self] using hsup_zero.max hblock_sum_zero
  have hnorm_E : ∀ k, ∀ m ∈ E k, ‖b m‖ ≤ δ k := fun k m hm ↦ by
    have hle : ‖b m‖ ≤ supNorm k := by
      rw [← coe_nnNorm]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun x ↦ ‖b x‖₊) hm)
    exact hle.trans (le_max_left _ _)
  have hsum_E : ∀ k, ‖∑ m ∈ E k, b m‖ ≤ δ k := fun k ↦ le_max_right _ _
  exact hasSeqSum_of_disjoint_blocks b (b₀ + w) E hE_disj hE_cov
    hcumul_tendsto δ hδ_nonneg hδ_zero hnorm_E hsum_E

private lemma vadd_orthogonal_subset_rearrangementSumSet {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin n)} (ha : HasSeqSum a v₀) :
    (v₀ +ᵥ ·) '' ((absInnerSubmodule a)ᗮ : Set (EuclideanSpace ℝ (Fin n))) ⊆
      rearrangementSumSet a := by
  rintro _ ⟨w, hw, rfl⟩
  dsimp only
  rw [vadd_eq_add, mem_rearrangementSumSet_iff]
  let G := absInnerSubmodule a
  let M := Gᗮ
  let p : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ G.starProjection (a m)
  let b : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ M.starProjection (a m)
  have hp_abs : Summable fun m ↦ ‖p m‖ := summable_norm_proj_absInnerSubmodule a
  have hp_sum : Summable p := hp_abs.of_norm
  let p₀ := ∑' m, p m
  let b₀ := v₀ - p₀
  have hab_eq : ∀ m, a m = p m + b m := fun m ↦ by
    change a m = G.starProjection (a m) + Gᗮ.starProjection (a m)
    rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
  have hb_eq : b = fun m ↦ a m - p m := funext fun m ↦
    Submodule.starProjection_orthogonal_val (a m)
  have hb_sum : HasSeqSum b b₀ := by rw [hb_eq]; exact ha.sub (HasSeqSum.of_hasSum hp_sum.hasSum)
  have hb_zero := hb_sum.tendsto_zero
  have happrox : ∀ (N₀ : ℕ) {ε : ℝ}, 0 < ε → ∃ F : Finset ℕ,
      (∀ m ∈ F, N₀ ≤ m) ∧ ‖(∑ m ∈ F, b m) - w‖ < ε :=
    fun N₀ {_} hε ↦ exists_finset_subsum_approx hb_sum hw N₀ hε
  let F₀ : Finset ℕ := Classical.choose (happrox 0 (by positivity : (0 : ℝ) < 1))
  have hF₀_spec := Classical.choose_spec (happrox 0 (by positivity : (0 : ℝ) < 1))
  let stepNF : ℕ → ℕ × Finset ℕ → ℕ × Finset ℕ := fun k prev ↦
    let N_prev := prev.1
    let F_prev := prev.2
    let B₁ := Classical.choose (Metric.tendsto_atTop.mp hb_zero (1 / ((k : ℝ) + 1)) (by positivity))
    let N_next := max (max (N_prev + 1) (F_prev.sup id + 1)) B₁
    let F_next := Classical.choose (happrox N_next (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))
    (N_next, F_next)
  let seqNF : ℕ → ℕ × Finset ℕ := Nat.rec (0, F₀) stepNF
  let N : ℕ → ℕ := fun k ↦ (seqNF k).1
  let F : ℕ → Finset ℕ := fun k ↦ (seqNF k).2
  have hN_lt : ∀ k, N k < N (k + 1) := fun k ↦ by
    change N k < max (max (N k + 1) ((F k).sup id + 1)) _
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_left _ _).trans (le_max_left _ _))
  have hF_ge : ∀ k, ∀ m ∈ F k, N k ≤ m := by
    intro k; cases k with
    | zero => exact hF₀_spec.1
    | succ k =>
      exact (Classical.choose_spec
        (happrox (N (k + 1)) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))).1
  have hF_lt : ∀ k, ∀ m ∈ F k, m < N (k + 1) := fun k m hm ↦ by
    have hsup : m ≤ (F k).sup id := Finset.le_sup (f := id) hm
    have h1 : (F k).sup id + 1 ≤ N (k + 1) :=
      (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hF_approx : ∀ k, ‖(∑ m ∈ F k, b m) - w‖ < 1 / ((k : ℝ) + 1) := by
    intro k; cases k with
    | zero =>
      rw [Nat.cast_zero, zero_add, div_one]
      exact hF₀_spec.2
    | succ k =>
      have hrhs : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 2) := by push_cast; ring
      rw [hrhs]
      exact (Classical.choose_spec
        (happrox (N (k + 1)) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)))).2
  have hb_tail : ∀ k m, N (k + 1) ≤ m → ‖b m‖ < 1 / ((k : ℝ) + 1) := fun k m hm ↦ by
    let hex := Metric.tendsto_atTop.mp hb_zero (1 / ((k : ℝ) + 1)) (by positivity)
    have hB₁ : Classical.choose hex ≤ N (k + 1) := le_max_right _ _
    have h := Classical.choose_spec hex m (hB₁.trans hm)
    rwa [dist_zero_right] at h
  obtain ⟨σ, hσ_b⟩ := exists_equiv_hasSeqSum_of_approx_chains b b₀ w hb_sum N F rfl hN_lt
    hF_ge hF_lt hF_approx hb_tail
  have hσ_p : HasSeqSum (p ∘ σ) p₀ := HasSeqSum.of_hasSum (σ.hasSum_iff.mpr hp_sum.hasSum)
  have haσ_eq : a ∘ σ = fun m ↦ (p ∘ σ) m + (b ∘ σ) m := funext fun m ↦ hab_eq (σ m)
  have hv_eq : p₀ + (b₀ + w) = v₀ + w := by dsimp [b₀]; abel
  refine ⟨σ, ?_⟩
  rw [haσ_eq, ← hv_eq]
  exact hσ_p.add hσ_b

private lemma levy_steinitz_of_hasSeqSum {n : ℕ}
    {a : ℕ → EuclideanSpace ℝ (Fin n)} {v₀ : EuclideanSpace ℝ (Fin n)} (ha : HasSeqSum a v₀) :
    rearrangementSumSet a =
      (v₀ +ᵥ ·) '' ((absInnerSubmodule a)ᗮ : Set (EuclideanSpace ℝ (Fin n))) :=
  Set.Subset.antisymm (rearrangementSumSet_subset_vadd_orthogonal ha)
    (vadd_orthogonal_subset_rearrangementSumSet ha)

/-! ### 4. Main Lévy–Steinitz theorems -/

/-- Every rearrangement of an absolutely sequentially summable series in a complete normed group
converges sequentially to `∑' m, a m`, so its rearrangement sum set is the singleton
`{∑' m, a m}`. -/
theorem rearrangementSumSet_eq_singleton_of_isSeqAbsSummable
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] {a : ℕ → X}
    (ha : IsSeqAbsSummable a) :
    rearrangementSumSet a = {∑' m, a m} := by
  have hsum : HasSum a (∑' m, a m) := ha.summable.hasSum
  ext s
  rw [mem_rearrangementSumSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ.unique (HasSeqSum.of_hasSum (σ.hasSum_iff.mpr hsum)), fun hs ↦ ?_⟩
  subst hs
  exact ⟨Equiv.refl ℕ, HasSeqSum.of_hasSum hsum⟩

/-- **Lévy–Steinitz Theorem**: the set of sequential sums of all rearrangements of a vector series
`a : ℕ → EuclideanSpace ℝ (Fin n)` is either the empty set or a translate `(v +ᵥ ·) '' M` of a
linear subspace `M` of `EuclideanSpace ℝ (Fin n)`. -/
theorem levy_steinitz {n : ℕ} (a : ℕ → EuclideanSpace ℝ (Fin n)) :
    rearrangementSumSet a = ∅ ∨
      ∃ (v : EuclideanSpace ℝ (Fin n)) (M : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
        rearrangementSumSet a = (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases (rearrangementSumSet a).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
  · exact Or.inl hemp
  · obtain ⟨σ₀, hσ₀⟩ := mem_rearrangementSumSet_iff.mp hv₀
    have heq := rearrangementSumSet_eq_of_isRearrangement (isRearrangement_comp_equiv a σ₀)
    exact Or.inr ⟨v₀, (absInnerSubmodule (a ∘ σ₀))ᗮ,
      heq.trans (levy_steinitz_of_hasSeqSum hσ₀)⟩

/-- When the rearrangement sum set of `a : ℕ → EuclideanSpace ℝ (Fin n)` equals the affine
translate `(v +ᵥ ·) '' M` of a linear subspace `M`, `M` is the zero subspace if and only if `a` is
absolutely sequentially summable. -/
theorem levy_steinitz_subspace_eq_bot_iff {n : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {M : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : rearrangementSumSet a = (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin n)))) :
    M = ⊥ ↔ IsSeqAbsSummable a := by
  constructor
  · intro hM
    have hsing : rearrangementSumSet a = {v} := by
      rw [h, hM]
      ext x
      simp [vadd_eq_add]
    have hv_mem : v ∈ rearrangementSumSet a := by rw [hsing]; exact Set.mem_singleton v
    obtain ⟨σ₀, hσ₀⟩ := mem_rearrangementSumSet_iff.mp hv_mem
    let G' := absInnerSubmodule (a ∘ σ₀)
    have hG' : (v +ᵥ ·) '' (G'ᗮ : Set (EuclideanSpace ℝ (Fin n))) = {v} := by
      rw [← levy_steinitz_of_hasSeqSum hσ₀,
        ← rearrangementSumSet_eq_of_isRearrangement (isRearrangement_comp_equiv a σ₀), hsing]
    have hG'_orth_bot : G'ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hvx : v + x ∈ ({v} : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [← hG']; exact ⟨x, hx, by simp [vadd_eq_add]⟩
      exact add_left_cancel (by simpa using hvx : v + x = v + 0)
    have hG'_top : G' = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal G', hG'_orth_bot]
      ext x
      simp
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    have hcoord_sum : ∀ i : Fin n, Summable fun m ↦ |inner ℝ (eb i) (a m)| := fun i ↦ by
      have hi_mem : eb i ∈ G' := by rw [hG'_top]; trivial
      exact σ₀.summable_iff.mp hi_mem
    rw [isSeqAbsSummable_iff_summable_norm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_sum (s := Finset.univ) fun i _ ↦ hcoord_sum i)
    have hrepr : a m = ∑ i : Fin n, inner ℝ (eb i) (a m) • eb i := (eb.sum_repr' (a m)).symm
    conv_lhs => rw [hrepr]
    calc ‖∑ i : Fin n, inner ℝ (eb i) (a m) • eb i‖
      _ ≤ ∑ i : Fin n, ‖inner ℝ (eb i) (a m) • eb i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |inner ℝ (eb i) (a m)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, eb.orthonormal.1 i, mul_one]
  · intro ha
    have hsing : (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin n))) = {∑' m, a m} := by
      rw [← h, rearrangementSumSet_eq_singleton_of_isSeqAbsSummable ha]
    have hv_eq : v = ∑' m, a m := by
      have hv0 : v ∈ (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨0, M.zero_mem, by simp [vadd_eq_add]⟩
      rw [hsing, Set.mem_singleton_iff] at hv0
      exact hv0
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hvx : v + x = v + 0 := by
      have hmem : v + x ∈ (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨x, hx, by simp [vadd_eq_add]⟩
      rw [hsing, ← hv_eq, Set.mem_singleton_iff] at hmem
      simpa using hmem
    exact add_left_cancel hvx

/-! ### 5. Two-dimensional proper affine-line benchmark -/

/-- Planar vector series `(pairedAltHarmonic m, (1 / 2) ^ m)` in `EuclideanSpace ℝ (Fin 2)`,
combining a conditionally convergent first coordinate with an absolutely summable geometric second
coordinate. -/
def pairedAltHarmonicPlane (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![pairedAltHarmonic m, (1 / 2 : ℝ) ^ m]

/-- Unfolding lemma for `pairedAltHarmonicPlane`. -/
theorem pairedAltHarmonicPlane_def (m : ℕ) :
    pairedAltHarmonicPlane m = WithLp.toLp 2 ![pairedAltHarmonic m, (1 / 2 : ℝ) ^ m] := by rfl

/-- First coordinate of `pairedAltHarmonicPlane`. -/
@[simp, grind =]
theorem pairedAltHarmonicPlane_zero (m : ℕ) :
    pairedAltHarmonicPlane m 0 = pairedAltHarmonic m := by rfl

/-- Second coordinate of `pairedAltHarmonicPlane`. -/
@[simp, grind =]
theorem pairedAltHarmonicPlane_one (m : ℕ) :
    pairedAltHarmonicPlane m 1 = (1 / 2 : ℝ) ^ m := by rfl

/-- Concrete two-dimensional benchmark for `levy_steinitz` and `levy_steinitz_subspace_eq_bot_iff`:
the rearrangement sum set of `pairedAltHarmonicPlane` is a translate `(v +ᵥ ·) '' M` of a proper,
nonzero 1-dimensional subspace `M` (`M ≠ ⊥` and `M ≠ ⊤`) of `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_proper_subspace_pairedAltHarmonicPlane :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (M : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      rearrangementSumSet pairedAltHarmonicPlane =
        (v +ᵥ ·) '' (M : Set (EuclideanSpace ℝ (Fin 2))) ∧
      M ≠ ⊥ ∧ M ≠ ⊤ := by
  have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
    simpa only [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 by norm_num] using
      hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let pr := fun i : Fin 2 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i
  have hproj_sum : ∀ (i : Fin 2) (k : ℕ),
      (seqPartialSum pairedAltHarmonicPlane k) i =
        seqPartialSum (fun m ↦ pairedAltHarmonicPlane m i) k := fun i k ↦ by
    rw [seqPartialSum_def, seqPartialSum_def]
    exact map_sum (pr i) _ _
  have hv₀_seq : HasSeqSum pairedAltHarmonicPlane v₀ := by
    rw [hasSeqSum_iff]
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    have hpi : Filter.Tendsto (fun k : ℕ ↦ e (seqPartialSum pairedAltHarmonicPlane k))
        Filter.atTop (nhds (e v₀)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ k.elim0) j) i
      · change Filter.Tendsto (fun k : ℕ ↦ (seqPartialSum pairedAltHarmonicPlane k) 0)
            Filter.atTop (nhds 0)
        simp_rw [hproj_sum 0, pairedAltHarmonicPlane_zero]
        exact hasSeqSum_iff.mp hasSeqSum_pairedAltHarmonic
      · change Filter.Tendsto (fun k : ℕ ↦ (seqPartialSum pairedAltHarmonicPlane k) 1)
            Filter.atTop (nhds 2)
        simp_rw [hproj_sum 1, pairedAltHarmonicPlane_one]
        exact hasSeqSum_iff.mp (HasSeqSum.of_hasSum hgeom)
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto (e v₀)).comp hpi
  have hv₀_mem : v₀ ∈ rearrangementSumSet pairedAltHarmonicPlane :=
    mem_rearrangementSumSet_iff.mpr ⟨Equiv.refl ℕ, hv₀_seq⟩
  obtain ⟨v, M, hM_eq⟩ := (levy_steinitz pairedAltHarmonicPlane).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨v₀, hv₀_mem⟩)
  refine ⟨v, M, hM_eq, ?_, ?_⟩
  · intro hbot
    have habs : IsSeqAbsSummable pairedAltHarmonicPlane :=
      (levy_steinitz_subspace_eq_bot_iff hM_eq).mp hbot
    have hsum_norm : Summable (fun m ↦ ‖pairedAltHarmonicPlane m‖) :=
      isSeqAbsSummable_iff_summable_norm.mp habs
    have hsum_harm : Summable (fun m ↦ ‖pairedAltHarmonic m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by simpa using PiLp.norm_apply_le (pairedAltHarmonicPlane m) 0) hsum_norm
    exact (isConditionallyConvergent_iff.mp isConditionallyConvergent_pairedAltHarmonic).2
      (isSeqAbsSummable_iff_summable_norm.mpr hsum_harm)
  · have hcoord1 : ∀ s ∈ rearrangementSumSet pairedAltHarmonicPlane, s 1 = 2 := by
      intro s hs
      obtain ⟨σ, hσ⟩ := mem_rearrangementSumSet_iff.mp hs
      have hσ_coord1 : HasSeqSum (fun m ↦ (1 / 2 : ℝ) ^ (σ m)) (s 1) := by
        rw [hasSeqSum_iff]
        refine (((pr 1).continuous.tendsto s).comp (hasSeqSum_iff.mp hσ)).congr fun k ↦ ?_
        simp [pr, seqPartialSum_def]
      exact hσ_coord1.unique (HasSeqSum.of_hasSum (σ.hasSum_iff.mpr hgeom))
    intro htop
    have hv_mem : v ∈ rearrangementSumSet pairedAltHarmonicPlane := by
      rw [hM_eq]
      exact ⟨0, M.zero_mem, by simp [vadd_eq_add]⟩
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hve₁_mem : v + e₁ ∈ rearrangementSumSet pairedAltHarmonicPlane := by
      rw [hM_eq]
      exact ⟨e₁, htop.symm ▸ Submodule.mem_top, by simp [vadd_eq_add]⟩
    have h1 := hcoord1 v hv_mem
    have h2 := hcoord1 (v + e₁) hve₁_mem
    have he₁ : (v + e₁) 1 = v 1 + 1 := by simp [e₁]
    linarith

end Papers.arxiv_1111_1384

end
