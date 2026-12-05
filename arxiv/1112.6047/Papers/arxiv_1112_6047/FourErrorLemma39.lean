module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqin Zhou, Jun Liu, Wanquan Liu,
   "Characterization of $2^n$-periodic binary sequences with fixed 3-error or 4-error linear
   complexity", arXiv:1112.6047, https://arxiv.org/abs/1112.6047. Original paper copyright (c)
   2011 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1112_6047.Defs
public import Papers.arxiv_1112_6047.FourErrorLemma39Algebra
public import Mathlib.Data.Rat.Defs
import Papers.arxiv_1112_6047.Preliminaries
import Papers.arxiv_1112_6047.QuotientFramework
import Papers.arxiv_1112_6047.DyadicMaps
import Papers.arxiv_1112_6047.FourErrorLemma39WeightTwo
import Papers.arxiv_1112_6047.FourErrorLemma39WeightFour
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.9: Main Theorem, Concrete Example, and Joint Non-Vacuity Witnesses

This module combines the weight-$0$, weight-$2$, and weight-$4$ fiber evaluations with
`lem39Coeff_eq_dyadic` to prove **Lemma 3.9** (`main.tex:789-819`), verifies the concrete numerical
example `lemma_3_9_example_n5_m4_j5` ($N_4(13) = 46845952$, `main.tex:822-823`), and provides
non-degenerate ground witnesses (`nonvacuity_witnesses`) for the core predicates and hypotheses.
-/

namespace Papers.arxiv_1112_6047

public section

/-- **Lemma 3.9** (`main.tex:789-819`): For `3 < n`, `2 < m`, `m < j`, `j ≤ n`, the number of
$2^n$-periodic binary sequences with linear complexity $< 2^n$ and 4-error linear complexity
$2^{n-1} - (2^{n-m} + 2^{n-j})$ is
`lem39Coeff n m j * 2 ^ (2 ^ (n - 1) - (2 ^ (n - m) + 2 ^ (n - j)) - 1)`. -/
theorem lemma_3_9 {n m j : ℕ} (hn : 3 < n) (hm : 2 < m) (hmj : m < j) (hjn : j ≤ n) :
    (countKErrorLinearComplexityLt n 4 (2 ^ (n - 1) - (2 ^ (n - m) + 2 ^ (n - j))) : ℚ) =
      lem39Coeff n m j *
        (2 ^ (2 ^ (n - 1) - (2 ^ (n - m) + 2 ^ (n - j)) - 1) : ℚ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set t₁ : ℕ := k + 1 - m
  set t₂ : ℕ := k + 1 - j
  have ht₂ : t₂ < t₁ := by omega
  have ht₁ : t₁ + 2 ≤ k := by omega
  have hsum_lt : 2 ^ t₁ + 2 ^ t₂ < 2 ^ k := by
    have h1 : 2 ^ t₂ < 2 ^ t₁ := Nat.pow_lt_pow_right (by norm_num) ht₂
    have h2 : 2 * 2 ^ t₁ = 2 ^ (t₁ + 1) := by rw [pow_succ']
    have h3 : 2 ^ (t₁ + 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have h1_pos : 0 < 2 ^ t₁ := by positivity
  have h2_pos : 0 < 2 ^ t₂ := by positivity
  have hc1 : 1 ≤ 2 ^ k - (2 ^ t₁ + 2 ^ t₂) := by omega
  have hc2 : 2 ^ k - (2 ^ t₁ + 2 ^ t₂) < 2 ^ k := by omega
  rw [countKErrorLinearComplexityLt_fiber_split hc1 hc2]
  have hd : 2 ^ k - (2 ^ k - (2 ^ t₁ + 2 ^ t₂)) = 2 ^ t₁ + 2 ^ t₂ := by omega
  rw [hd]
  have hball : ballEven k 4 = insert 0 (weightShell k 2 ∪ weightShell k 4) := by
    ext w
    simp only [mem_ballEven, Finset.mem_insert, Finset.mem_union, mem_weightShell]
    constructor
    · rintro ⟨hle, hev⟩
      rcases hev with ⟨r, hr⟩
      rcases (by omega : hammingNorm w = 0 ∨ hammingNorm w = 2 ∨ hammingNorm w = 4) with
        h0 | h2 | h4
      · exact Or.inl (hammingNorm_eq_zero.mp h0)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h4)
    · rintro (rfl | h2 | h4)
      · exact ⟨by simp, ⟨0, by simp⟩⟩
      · exact ⟨by omega, ⟨1, h2⟩⟩
      · exact ⟨by omega, ⟨2, h4⟩⟩
  have h0not : (0 : Fin (2 ^ k) → ZMod 2) ∉ weightShell k 2 ∪ weightShell k 4 := by
    simp only [Finset.mem_union, mem_weightShell, hammingNorm_zero]; omega
  have hdisj24 : Disjoint (weightShell k 2) (weightShell k 4) := by
    rw [Finset.disjoint_left]; intro w h2 h4
    rw [mem_weightShell] at h2 h4; omega
  have hsum_nat :
      ∑ w ∈ ballEven k 4,
          goodCosetCard (halfFiber k 4 w) (polyMod (2 ^ t₁ + 2 ^ t₂))
            (polyMod (2 ^ t₁ + 2 ^ t₂ + 1)) =
        (1 + 2 * 2 ^ t₁ + 4 * (2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 +
          2 * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2)) +
        (4 * 2 ^ t₁ * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 2) +
          (8 * 2 ^ t₁ - 6 * 2 ^ (t₁ - t₂)) * (2 ^ t₁ * (2 ^ (k - t₁ - 1)) ^ 2) +
          (8 * 2 ^ t₁ - 4) * ((2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 * (2 ^ (k - t₁)) ^ 2) +
          (8 * 2 ^ t₁ - 8) * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2 * (2 ^ (k - t₁)) ^ 2) +
          (8 * 2 ^ t₁ - 12) * (2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)) ^ 2 * (2 ^ (k - t₁)) ^ 2)) +
        (16 * (2 ^ t₁).choose 4 * (2 ^ (k - t₁)) ^ 4 +
          (8 * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 2) +
            16 * (2 ^ t₁ * (2 ^ (k - t₁ - 1)) ^ 2)) * (2 ^ t₁ - 1).choose 2 * (2 ^ (k - t₁)) ^ 2 +
          (4 * (2 ^ t₁).choose 2 * (2 * (2 ^ (k - t₁ - 1)).choose 2) ^ 2 +
            8 * (2 ^ t₁).choose 2 * (2 * (2 * (2 ^ (k - t₁ - 1)).choose 2) *
              (2 ^ (k - t₁ - 1)) ^ 2) +
            16 * (2 ^ t₂).choose 2 * (2 ^ (t₁ - t₂)) ^ 2 * (2 ^ (k - t₁ - 1)) ^ 4 +
            8 * (2 * 2 ^ t₂ * (2 ^ (t₁ - t₂ - 1)).choose 2) * (2 ^ (k - t₁ - 1)) ^ 4) +
          (4 * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 3) +
            8 * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 2 * 2 ^ (k - t₁ - 1))) *
            (2 ^ t₁ - 1) * 2 ^ (k - t₁) +
          (2 * (2 * 2 ^ t₁ * (2 ^ (k - t₁ - 1)).choose 4) +
            4 * 2 ^ t₁ * ((2 ^ (k - t₁)).choose 4 - 2 * (2 ^ (k - t₁ - 1)).choose 4))) := by
    rw [hball, Finset.sum_insert h0not, Finset.sum_union hdisj24,
      goodCosetCard_lem39_zero ht₂ ht₁, sum_goodCosetCard_lem39_two ht₂ ht₁,
      sum_goodCosetCard_lem39_four ht₂ ht₁]
    ring
  rw [Nat.cast_mul, hsum_nat, lem39Coeff_eq_dyadic ht₂ ht₁,
    show k + 1 - t₁ = m by omega, show k + 1 - t₂ = j by omega]
  push_cast
  ring

/-- Concrete numerical verification from `main.tex:822-823`: for $n = 5, m = 4, j = 5$,
$N_4(13) = 46845952$. -/
theorem lemma_3_9_example_n5_m4_j5 :
    countKErrorLinearComplexityLt 5 4 13 = 46845952 := by
  have hq := lemma_3_9 (n := 5) (m := 4) (j := 5) (by omega) (by omega) (by omega) (by omega)
  have h13 : 2 ^ (5 - 1) - (2 ^ (5 - 4) + 2 ^ (5 - 5)) = 13 := by norm_num
  rw [h13] at hq
  have hdy := lem39Coeff_eq_dyadic (k := 4) (t₁ := 1) (t₂ := 0) (by omega) (by omega)
  dsimp only at hdy
  have hval : lem39Coeff 5 4 5 = 11437 := by
    have hnat :
        1 + 2 * 2 ^ 1 + 4 * (2 ^ 0).choose 2 * (2 ^ (1 - 0)) ^ 2 +
            2 * (2 * 2 ^ 0 * (2 ^ (1 - 0 - 1)).choose 2) +
          (4 * 2 ^ 1 * (2 * 2 ^ 1 * (2 ^ (4 - 1 - 1)).choose 2) +
            (8 * 2 ^ 1 - 6 * 2 ^ (1 - 0)) * (2 ^ 1 * (2 ^ (4 - 1 - 1)) ^ 2) +
            (8 * 2 ^ 1 - 4) * ((2 ^ 0).choose 2 * (2 ^ (1 - 0)) ^ 2 * (2 ^ (4 - 1)) ^ 2) +
            (8 * 2 ^ 1 - 8) * (2 * 2 ^ 0 * (2 ^ (1 - 0 - 1)).choose 2 * (2 ^ (4 - 1)) ^ 2) +
            (8 * 2 ^ 1 - 12) * (2 ^ 0 * (2 ^ (1 - 0 - 1)) ^ 2 * (2 ^ (4 - 1)) ^ 2)) +
          (16 * (2 ^ 1).choose 4 * (2 ^ (4 - 1)) ^ 4 +
            (8 * (2 * 2 ^ 1 * (2 ^ (4 - 1 - 1)).choose 2) +
              16 * (2 ^ 1 * (2 ^ (4 - 1 - 1)) ^ 2)) *
              (2 ^ 1 - 1).choose 2 * (2 ^ (4 - 1)) ^ 2 +
            (4 * (2 ^ 1).choose 2 * (2 * (2 ^ (4 - 1 - 1)).choose 2) ^ 2 +
              8 * (2 ^ 1).choose 2 * (2 * (2 * (2 ^ (4 - 1 - 1)).choose 2) *
                (2 ^ (4 - 1 - 1)) ^ 2) +
              16 * (2 ^ 0).choose 2 * (2 ^ (1 - 0)) ^ 2 * (2 ^ (4 - 1 - 1)) ^ 4 +
              8 * (2 * 2 ^ 0 * (2 ^ (1 - 0 - 1)).choose 2) * (2 ^ (4 - 1 - 1)) ^ 4) +
            (4 * (2 * 2 ^ 1 * (2 ^ (4 - 1 - 1)).choose 3) +
              8 * (2 * 2 ^ 1 * (2 ^ (4 - 1 - 1)).choose 2 * 2 ^ (4 - 1 - 1))) *
              (2 ^ 1 - 1) * 2 ^ (4 - 1) +
            (2 * (2 * 2 ^ 1 * (2 ^ (4 - 1 - 1)).choose 4) +
              4 * 2 ^ 1 * ((2 ^ (4 - 1)).choose 4 - 2 * (2 ^ (4 - 1 - 1)).choose 4))) =
          11437 := by decide
    rw [← hdy, hnat]
    norm_num
  rw [hval] at hq
  norm_num at hq
  exact_mod_cast hq

/-! ### Non-degenerate joint witnesses for main predicates and hypotheses -/

/-- Non-degenerate ground witness showing that `GeneratesLFSR`, `linearComplexity`,
`kErrorLinearComplexity`, and the joint hypotheses of Lemmas 2.1, 2.2, and 2.3 are simultaneously
realized on non-trivial period-$8$ binary sequences. -/
theorem nonvacuity_witnesses :
    ∃ (s₁ s₂ s₃ : Fin (2 ^ 3) → ZMod 2),
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ ≠ s₂ ∧
      0 < linearComplexity s₁ ∧ linearComplexity s₁ < 2 ^ 3 ∧
      linearComplexity s₁ = linearComplexity s₂ ∧
      linearComplexity (s₁ + s₂) < linearComplexity s₁ ∧
      (∃ f : Polynomial (ZMod 2), f.natDegree = linearComplexity s₁ ∧
        GeneratesLFSR f (periodicExtend s₁)) ∧
      kErrorLinearComplexity 2 s₁ < linearComplexity s₁ ∧
      kErrorLinearComplexity 1 s₃ < linearComplexity s₃ := by
  let s₁ : Fin (2 ^ 3) → ZMod 2 := unitSeq ⟨0, by decide⟩ + unitSeq ⟨4, by decide⟩
  let s₂ : Fin (2 ^ 3) → ZMod 2 := unitSeq ⟨1, by decide⟩ + unitSeq ⟨5, by decide⟩
  let s₃ : Fin (2 ^ 3) → ZMod 2 := s₁ + unitSeq ⟨1, by decide⟩
  have hs1_ne0 : s₁ ≠ 0 := fun h ↦ by
    have := congr_fun h ⟨0, by decide⟩; simp [s₁, unitSeq_apply] at this
  have hs2_ne0 : s₂ ≠ 0 := fun h ↦ by
    have := congr_fun h ⟨1, by decide⟩; simp [s₂, unitSeq_apply] at this
  have hs12_ne : s₁ ≠ s₂ := fun h ↦ by
    have := congr_fun h ⟨0, by decide⟩; simp [s₁, s₂, unitSeq_apply] at this
  have hleft1 : leftHalf s₁ = unitSeq ⟨0, by decide⟩ := by
    ext ⟨i, hi⟩
    simp only [s₁, leftHalf_apply, Pi.add_apply, unitSeq_apply, Fin.ext_iff]
    interval_cases i <;> decide
  have hright1 : rightHalf s₁ = unitSeq ⟨0, by decide⟩ := by
    ext ⟨i, hi⟩
    simp only [s₁, rightHalf_apply, Pi.add_apply, unitSeq_apply, Fin.ext_iff]
    interval_cases i <;> decide
  have hL1 : linearComplexity s₁ = 4 := by
    rw [linearComplexity_of_leftHalf_eq_rightHalf (hleft1.trans hright1.symm), hleft1]
    exact (lemma_2_1 _).mpr (by rw [hammingNorm_unitSeq]; exact ⟨0, rfl⟩)
  have hleft2 : leftHalf s₂ = unitSeq ⟨1, by decide⟩ := by
    ext ⟨i, hi⟩
    simp only [s₂, leftHalf_apply, Pi.add_apply, unitSeq_apply, Fin.ext_iff]
    interval_cases i <;> decide
  have hright2 : rightHalf s₂ = unitSeq ⟨1, by decide⟩ := by
    ext ⟨i, hi⟩
    simp only [s₂, rightHalf_apply, Pi.add_apply, unitSeq_apply, Fin.ext_iff]
    interval_cases i <;> decide
  have hL2 : linearComplexity s₂ = 4 := by
    rw [linearComplexity_of_leftHalf_eq_rightHalf (hleft2.trans hright2.symm), hleft2]
    exact (lemma_2_1 _).mpr (by rw [hammingNorm_unitSeq]; exact ⟨0, rfl⟩)
  have hL12 : linearComplexity (s₁ + s₂) < linearComplexity s₁ :=
    lemma_2_2_eq (hL1.trans hL2.symm) (by omega)
  have hlfsr : ∃ f : Polynomial (ZMod 2), f.natDegree = linearComplexity s₁ ∧
      GeneratesLFSR f (periodicExtend s₁) :=
    ⟨minimalPoly s₁, (linearComplexity_eq_natDegree_minimalPoly s₁).symm,
      generatesLFSR_minimalPoly s₁⟩
  have hw1 : hammingNorm s₁ ≤ 2 :=
    (hammingNorm_add_le_add _ _).trans (by rw [hammingNorm_unitSeq, hammingNorm_unitSeq])
  have hk2 : kErrorLinearComplexity 2 s₁ < linearComplexity s₁ := by
    have hle : kErrorLinearComplexity 2 s₁ ≤ 0 :=
      kErrorLinearComplexity_le_iff.mpr ⟨s₁, hw1, by rw [add_self_zmod2, linearComplexity_zero]⟩
    omega
  have hL3 : linearComplexity s₃ = 8 := by
    refine (lemma_2_1 s₃).mpr ?_
    have hS3 : seqSupport s₃ = {⟨0, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩} := by
      ext ⟨i, hi⟩
      simp only [s₃, s₁, mem_seqSupport, Pi.add_apply, unitSeq_apply, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      interval_cases i <;> decide
    rw [← card_seqSupport_eq_hammingNorm, hS3]; decide
  have hk1 : kErrorLinearComplexity 1 s₃ < linearComplexity s₃ := by
    have hcancel : s₃ + unitSeq ⟨1, by decide⟩ = s₁ := by
      dsimp only [s₃]; rw [add_assoc, add_self_zmod2, add_zero]
    have hle : kErrorLinearComplexity 1 s₃ ≤ 4 :=
      kErrorLinearComplexity_le_iff.mpr
        ⟨unitSeq ⟨1, by decide⟩, by rw [hammingNorm_unitSeq], by rw [hcancel, hL1]⟩
    omega
  exact ⟨s₁, s₂, s₃, hs1_ne0, hs2_ne0, hs12_ne, by omega, by omega, hL1.trans hL2.symm, hL12,
    hlfsr, hk2, hk1⟩

end

end Papers.arxiv_1112_6047
