module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Karapinar, "Quartet fixed point for
   nonlinear contraction", arXiv:1106.5472v1, https://arxiv.org/abs/1106.5472. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1106_5472.QuartetDefs
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity Counterexample for Branch (a) of `arXiv:1106.5472v1`

Counterexample showing that continuity of `g` is indispensable in branch `(a)` (`Continuous F`) of
Theorem 16 of Erdal Karapinar, *Quartet fixed point theorems for nonlinear contractions
in partially ordered metric spaces* (`arXiv:1106.5472v1`), under standard Lean axioms.

## Main declarations

- `DiscontCounterSet`, `DiscontCounterSpace`, `isClosed_discontCounterSet`, `discontG`,
  `discontF1`, `discontF4`, `discontF4_continuous`, `not_continuous_discontG`,
  `monotone_discontG`: closed metric-poset space in `ℝ` with branchwise partial order where `F`
  is continuous and `g` is monotone yet discontinuous.
- `counterexample_main_without_continuous_g`: refutes branch `(a)` of Theorem 16 (even with
  `Monotone g`, both the literal and `g`-RHS contractions, and both cyclic and 2-by-2 swap
  seedings) when continuity of `g` is omitted.

## Source correspondence

- `main.tex`: Theorem 16 (lines 359–398) and proof line
  696 invoking continuity of `g`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1106_5472

section DiscontinuousGContinuousF

private noncomputable def dAPtVec (n : ℕ) : ℝ := 2 - (1 / 10 : ℝ) ^ (n + 1)
private def dXStarVec : ℝ := 2
private def dSwapAVec : ℝ := 10
private noncomputable def dBPtVec (n : ℕ) : ℝ := 3 + (1 / 10 : ℝ) ^ (n + 1)
private def dYStarVec : ℝ := 3
private def dSwapBVec : ℝ := 11

/-- Closed subset of `ℝ` consisting of two convergent sequences `dAPtVec n → 2`,
`dBPtVec n → 3`, their limits `2, 3`, and two isolated swap points `10, 11`. -/
noncomputable def DiscontCounterSet : Set ℝ :=
  (range dAPtVec ∪ {dXStarVec}) ∪ {dSwapAVec} ∪ (range dBPtVec ∪ {dYStarVec}) ∪ {dSwapBVec}

private theorem mem_discontCounterSet_iff {x : ℝ} :
    x ∈ DiscontCounterSet ↔ (x ∈ range dAPtVec ∨ x = dXStarVec) ∨ x = dSwapAVec ∨
      (x ∈ range dBPtVec ∨ x = dYStarVec) ∨ x = dSwapBVec := by
  simp only [DiscontCounterSet, mem_union, mem_singleton_iff]; tauto

private theorem dPow_pos (n : ℕ) : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := by positivity

private theorem dPow_le_tenth (n : ℕ) : (1 / 10 : ℝ) ^ (n + 1) ≤ 1 / 10 := by
  simpa only [pow_one] using
    pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1) (Nat.succ_pos n)

private theorem dPow_strictAnti : StrictAnti (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_; rw [pow_succ]; linarith [dPow_pos n]

private theorem dPow_inj {m n : ℕ}
    (h : (1 / 10 : ℝ) ^ (m + 1) = (1 / 10 : ℝ) ^ (n + 1)) : m = n :=
  dPow_strictAnti.injective h

private theorem tendsto_dPow : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- `DiscontCounterSet` is closed in `ℝ`. -/
theorem isClosed_discontCounterSet : IsClosed DiscontCounterSet := by
  have hA : IsClosed (range dAPtVec ∪ {dXStarVec}) := by
    have htA : Tendsto dAPtVec atTop (𝓝 dXStarVec) := by
      change Tendsto (fun n : ℕ ↦ 2 - (1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 2)
      simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_dPow
    simpa [Set.union_singleton] using htA.isCompact_insert_range.isClosed
  have hB : IsClosed (range dBPtVec ∪ {dYStarVec}) := by
    have htB : Tendsto dBPtVec atTop (𝓝 dYStarVec) := by
      change Tendsto (fun n : ℕ ↦ 3 + (1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 3)
      simpa only [add_zero] using tendsto_const_nhds.add tendsto_dPow
    simpa [Set.union_singleton] using htB.isCompact_insert_range.isClosed
  exact ((hA.union isClosed_singleton).union hB).union isClosed_singleton

/-- Subtype wrapper on `DiscontCounterSet` carrying the Euclidean metric and a branchwise partial
order keeping limit and swap points incomparable to the approximating sequences. -/
@[ext]
structure DiscontCounterSpace : Type where
  /-- Underlying point in `DiscontCounterSet`. -/
  toSub : DiscontCounterSet

/-- Euclidean metric on `DiscontCounterSpace` induced from `ℝ`. -/
instance instMetricSpaceDiscontCounterSpace : MetricSpace DiscontCounterSpace :=
  MetricSpace.induced (fun x : DiscontCounterSpace ↦ (x.toSub : ℝ))
    (fun _ _ h ↦ DiscontCounterSpace.ext (Subtype.ext h)) inferInstance

private theorem dist_discont_eq (x y : DiscontCounterSpace) :
    dist x y = |(x.toSub : ℝ) - (y.toSub : ℝ)| :=
  rfl

/-- Completeness of `DiscontCounterSpace` inherited from closedness of `DiscontCounterSet`. -/
instance instCompleteSpaceDiscontCounterSpace : CompleteSpace DiscontCounterSpace :=
  Metric.complete_of_cauchySeq_tendsto fun {u} hu ↦ by
    have hcu : CauchySeq (fun n ↦ (u n).toSub) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    have : CompleteSpace DiscontCounterSet := isClosed_discontCounterSet.completeSpace_coe
    rcases cauchySeq_tendsto_of_complete hcu with ⟨L, hL⟩
    have hdt : Tendsto (fun n ↦ dist (u n).toSub L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hL
    exact ⟨⟨L⟩, tendsto_iff_dist_tendsto_zero.mpr hdt⟩

/-- Point `2 - (1 / 10)^(n + 1)` in `DiscontCounterSpace`. -/
noncomputable def dAPt (n : ℕ) : DiscontCounterSpace :=
  ⟨⟨dAPtVec n, mem_discontCounterSet_iff.mpr (Or.inl (Or.inl ⟨n, rfl⟩))⟩⟩
/-- Limit point `2` in `DiscontCounterSpace`. -/
noncomputable def dXStar : DiscontCounterSpace :=
  ⟨⟨dXStarVec, mem_discontCounterSet_iff.mpr (Or.inl (Or.inr rfl))⟩⟩
/-- Isolated swap point `10` in `DiscontCounterSpace`. -/
noncomputable def dSwapA : DiscontCounterSpace :=
  ⟨⟨dSwapAVec, mem_discontCounterSet_iff.mpr (Or.inr (Or.inl rfl))⟩⟩
/-- Point `3 + (1 / 10)^(n + 1)` in `DiscontCounterSpace`. -/
noncomputable def dBPt (n : ℕ) : DiscontCounterSpace :=
  ⟨⟨dBPtVec n, mem_discontCounterSet_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inl ⟨n, rfl⟩))))⟩⟩
/-- Limit point `3` in `DiscontCounterSpace`. -/
noncomputable def dYStar : DiscontCounterSpace :=
  ⟨⟨dYStarVec, mem_discontCounterSet_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))⟩⟩
/-- Isolated swap point `11` in `DiscontCounterSpace`. -/
noncomputable def dSwapB : DiscontCounterSpace :=
  ⟨⟨dSwapBVec, mem_discontCounterSet_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩

@[simp] private theorem dAPt_val (n : ℕ) : (dAPt n).toSub.1 = dAPtVec n := rfl
@[simp] private theorem dXStar_val : dXStar.toSub.1 = dXStarVec := rfl
@[simp] private theorem dSwapA_val : dSwapA.toSub.1 = dSwapAVec := rfl
@[simp] private theorem dBPt_val (n : ℕ) : (dBPt n).toSub.1 = dBPtVec n := rfl
@[simp] private theorem dYStar_val : dYStar.toSub.1 = dYStarVec := rfl
@[simp] private theorem dSwapB_val : dSwapB.toSub.1 = dSwapBVec := rfl

private theorem dAPtVec_bounds (n : ℕ) : 1.9 ≤ dAPtVec n ∧ dAPtVec n < 2 := by
  simp only [dAPtVec]; exact ⟨by linarith [dPow_le_tenth n], by linarith [dPow_pos n]⟩

private theorem dBPtVec_bounds (n : ℕ) : 3 < dBPtVec n ∧ dBPtVec n ≤ 3.1 := by
  simp only [dBPtVec]; exact ⟨by linarith [dPow_pos n], by linarith [dPow_le_tenth n]⟩

private theorem dAPt_inj {m n : ℕ} (h : dAPt m = dAPt n) : m = n := dPow_inj (by
  have h1 := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
  simp only [dAPt_val, dAPtVec] at h1; linarith)

private theorem dBPt_inj {m n : ℕ} (h : dBPt m = dBPt n) : m = n := dPow_inj (by
  have h1 := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
  simp only [dBPt_val, dBPtVec] at h1; linarith)

private theorem dAPt_ne_dBPt (m n : ℕ) : dAPt m ≠ dBPt n := fun h ↦ by
  have h1 := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
  simp only [dAPt_val, dBPt_val] at h1
  linarith [dAPtVec_bounds m, dBPtVec_bounds n]

/-- Branchwise partial order on `DiscontCounterSpace` keeping limit and swap points incomparable to
the approximating sequences `dAPt` and `dBPt`. -/
instance instPartialOrderDiscontCounterSpace : PartialOrder DiscontCounterSpace where
  le x y := x = y ∨ (∃ m n : ℕ, x = dAPt m ∧ y = dAPt n ∧ m ≤ n) ∨
    (∃ m n : ℕ, x = dBPt m ∧ y = dBPt n ∧ n ≤ m)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, n, rfl, rfl, hnm⟩
    · exact hyz
    · rcases hyz with rfl | ⟨n', k, hn, rfl, hnk⟩ | ⟨n', _, hn, _, _⟩
      · exact Or.inr (Or.inl ⟨m, n, rfl, rfl, hmn⟩)
      · exact Or.inr (Or.inl ⟨m, k, rfl, rfl, hmn.trans (by rw [dAPt_inj hn]; exact hnk)⟩)
      · exact (dAPt_ne_dBPt n n' hn).elim
    · rcases hyz with rfl | ⟨n', _, hn, _, _⟩ | ⟨n', k, hn, rfl, hkn⟩
      · exact Or.inr (Or.inr ⟨m, n, rfl, rfl, hnm⟩)
      · exact (dAPt_ne_dBPt n' n hn.symm).elim
      · exact Or.inr (Or.inr ⟨m, k, rfl, rfl, (by rw [dBPt_inj hn] at hnm; exact hkn.trans hnm)⟩)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, n, rfl, rfl, hnm⟩
    · rfl
    · rcases hyx with heq | ⟨n', m', hn, hm, hnm'⟩ | ⟨n', _, hn, _, _⟩
      · exact heq.symm
      · rw [← dAPt_inj hn, ← dAPt_inj hm] at hnm'; rw [Nat.le_antisymm hmn hnm']
      · exact (dAPt_ne_dBPt n n' hn).elim
    · rcases hyx with heq | ⟨n', _, hn, _, _⟩ | ⟨n', m', hn, hm, hmn'⟩
      · exact heq.symm
      · exact (dAPt_ne_dBPt n' n hn.symm).elim
      · rw [← dBPt_inj hn, ← dBPt_inj hm] at hmn'; rw [Nat.le_antisymm hmn' hnm]

private theorem discontSpace_cases (x : DiscontCounterSpace) :
    (∃ n, x = dAPt n) ∨ x = dXStar ∨ x = dSwapA ∨ (∃ n, x = dBPt n) ∨ x = dYStar ∨ x = dSwapB := by
  rcases mem_discontCounterSet_iff.mp x.toSub.2 with
    (⟨n, hn⟩ | hn) | hn | (⟨n, hn⟩ | hn) | hn
  · exact Or.inl ⟨n, DiscontCounterSpace.ext (Subtype.ext hn.symm)⟩
  · exact Or.inr (Or.inl (DiscontCounterSpace.ext (Subtype.ext hn)))
  · exact Or.inr (Or.inr (Or.inl (DiscontCounterSpace.ext (Subtype.ext hn))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, DiscontCounterSpace.ext (Subtype.ext hn.symm)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (DiscontCounterSpace.ext (Subtype.ext hn))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (DiscontCounterSpace.ext (Subtype.ext hn))))))

private inductive DiscontCode : Type
  | a (n : ℕ) | xStar | swapA | b (n : ℕ) | yStar | swapB

private theorem branch_dA_of_lt {x : DiscontCounterSpace} (h : (x.toSub : ℝ) < 2) :
    ∃ n, x = dAPt n := by
  rcases discontSpace_cases x with hx | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · exact hx
  · exfalso; norm_num [dXStarVec] at h
  · exfalso; norm_num [dSwapAVec] at h
  · exfalso; simp only [dBPt_val] at h; linarith [dBPtVec_bounds n]
  · exfalso; norm_num [dYStarVec] at h
  · exfalso; norm_num [dSwapBVec] at h

private theorem branch_dB_of_bounds {x : DiscontCounterSpace}
    (h1 : 3 < (x.toSub : ℝ)) (h2 : (x.toSub : ℝ) < 4) : ∃ n, x = dBPt n := by
  rcases discontSpace_cases x with ⟨n, rfl⟩ | rfl | rfl | hx | rfl | rfl
  · exfalso; simp only [dAPt_val] at h1; linarith [dAPtVec_bounds n]
  · exfalso; norm_num [dXStarVec] at h1
  · exfalso; norm_num [dSwapAVec] at h2
  · exact hx
  · exfalso; norm_num [dYStarVec] at h1
  · exfalso; norm_num [dSwapBVec] at h2

private noncomputable def encodeDiscont (x : DiscontCounterSpace) : DiscontCode := by
  classical
  exact if ha : (x.toSub : ℝ) < 2 then .a (branch_dA_of_lt ha).choose
  else if hx : x = dXStar then .xStar
  else if hbp : 3 < (x.toSub : ℝ) ∧ (x.toSub : ℝ) < 4 then
    .b (branch_dB_of_bounds hbp.1 hbp.2).choose
  else if hy : x = dYStar then .yStar
  else if hsa : x = dSwapA then .swapA
  else .swapB

private theorem encodeDiscont_dAPt (n : ℕ) : encodeDiscont (dAPt n) = .a n := by
  classical
  have ha : ((dAPt n).toSub : ℝ) < 2 := (dAPtVec_bounds n).2
  simp only [encodeDiscont, ha, ↓reduceDIte]
  exact congrArg DiscontCode.a (dAPt_inj (branch_dA_of_lt ha).choose_spec.symm)

private theorem encodeDiscont_dXStar : encodeDiscont dXStar = .xStar := by
  classical
  simp only [encodeDiscont, show ¬ (dXStar.toSub : ℝ) < 2 by norm_num [dXStarVec], ↓reduceDIte]

private theorem encodeDiscont_dSwapA : encodeDiscont dSwapA = .swapA := by
  classical
  have h1 : ¬ (dSwapA.toSub : ℝ) < 2 := by norm_num [dSwapAVec]
  have h2 : dSwapA ≠ dXStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dSwapAVec, dXStarVec] at hv
  have h3 : ¬ (3 < (dSwapA.toSub : ℝ) ∧ (dSwapA.toSub : ℝ) < 4) := by
    intro h; norm_num [dSwapAVec] at h
  have h4 : dSwapA ≠ dYStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dSwapAVec, dYStarVec] at hv
  simp only [encodeDiscont, h1, h2, h3, h4, ↓reduceDIte]

private theorem encodeDiscont_dBPt (n : ℕ) : encodeDiscont (dBPt n) = .b n := by
  classical
  have h1 : ¬ ((dBPt n).toSub : ℝ) < 2 := by simp only [dBPt_val]; linarith [dBPtVec_bounds n]
  have h2 : dBPt n ≠ dXStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    simp only [dBPt_val, dXStar_val, dXStarVec] at hv; linarith [dBPtVec_bounds n]
  have hbp : 3 < ((dBPt n).toSub : ℝ) ∧ ((dBPt n).toSub : ℝ) < 4 :=
    ⟨(dBPtVec_bounds n).1, (dBPtVec_bounds n).2.trans_lt (by norm_num)⟩
  simp only [encodeDiscont, h1, h2, hbp, ↓reduceDIte]
  exact congrArg DiscontCode.b (dBPt_inj (branch_dB_of_bounds hbp.1 hbp.2).choose_spec.symm)

private theorem encodeDiscont_dYStar : encodeDiscont dYStar = .yStar := by
  classical
  have h1 : ¬ (dYStar.toSub : ℝ) < 2 := by norm_num [dYStarVec]
  have h2 : dYStar ≠ dXStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dYStarVec, dXStarVec] at hv
  have h3 : ¬ (3 < (dYStar.toSub : ℝ) ∧ (dYStar.toSub : ℝ) < 4) := by
    intro h; norm_num [dYStarVec] at h
  simp only [encodeDiscont, h1, h2, h3, ↓reduceDIte]

private theorem encodeDiscont_dSwapB : encodeDiscont dSwapB = .swapB := by
  classical
  have h1 : ¬ (dSwapB.toSub : ℝ) < 2 := by norm_num [dSwapBVec]
  have h2 : dSwapB ≠ dXStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dSwapBVec, dXStarVec] at hv
  have h3 : ¬ (3 < (dSwapB.toSub : ℝ) ∧ (dSwapB.toSub : ℝ) < 4) := by
    intro h; norm_num [dSwapBVec] at h
  have h4 : dSwapB ≠ dYStar := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dSwapBVec, dYStarVec] at hv
  have h5 : dSwapB ≠ dSwapA := fun h ↦ by
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dSwapBVec, dSwapAVec] at hv
  simp only [encodeDiscont, h1, h2, h3, h4, h5, ↓reduceDIte]

/-- Monotone discontinuous self-map `discontG` fixing `dAPt n`, `dBPt n` and swapping
`dXStar ↔ dSwapA`, `dYStar ↔ dSwapB`. -/
noncomputable def discontG (x : DiscontCounterSpace) : DiscontCounterSpace :=
  match encodeDiscont x with
  | .a n => dAPt n
  | .xStar => dSwapA
  | .swapA => dXStar
  | .b n => dBPt n
  | .yStar => dSwapB
  | .swapB => dYStar

/-- Continuous single-variable shift `discontF1` on `DiscontCounterSpace`. -/
noncomputable def discontF1 (x : DiscontCounterSpace) : DiscontCounterSpace :=
  match encodeDiscont x with
  | .a n => dAPt (n + 1)
  | .xStar => dXStar
  | .swapA => dSwapA
  | .b n => dBPt (n + 1)
  | .yStar => dYStar
  | .swapB => dSwapB

/-- Continuous quartet map `discontF4 (x, y, z, w) := discontF1 x` on `DiscontCounterSpace^4`. -/
@[expose] noncomputable def discontF4
    (p : DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace) :
    DiscontCounterSpace :=
  discontF1 p.1

@[simp] theorem discontG_dAPt (n : ℕ) : discontG (dAPt n) = dAPt n := by
  simp [discontG, encodeDiscont_dAPt]
@[simp] theorem discontG_dXStar : discontG dXStar = dSwapA := by
  simp [discontG, encodeDiscont_dXStar]
@[simp] theorem discontG_dSwapA : discontG dSwapA = dXStar := by
  simp [discontG, encodeDiscont_dSwapA]
@[simp] theorem discontG_dBPt (n : ℕ) : discontG (dBPt n) = dBPt n := by
  simp [discontG, encodeDiscont_dBPt]
@[simp] theorem discontG_dYStar : discontG dYStar = dSwapB := by
  simp [discontG, encodeDiscont_dYStar]
@[simp] theorem discontG_dSwapB : discontG dSwapB = dYStar := by
  simp [discontG, encodeDiscont_dSwapB]

@[simp] theorem discontF1_dAPt (n : ℕ) : discontF1 (dAPt n) = dAPt (n + 1) := by
  simp [discontF1, encodeDiscont_dAPt]
@[simp] theorem discontF1_dXStar : discontF1 dXStar = dXStar := by
  simp [discontF1, encodeDiscont_dXStar]
@[simp] theorem discontF1_dSwapA : discontF1 dSwapA = dSwapA := by
  simp [discontF1, encodeDiscont_dSwapA]
@[simp] theorem discontF1_dBPt (n : ℕ) : discontF1 (dBPt n) = dBPt (n + 1) := by
  simp [discontF1, encodeDiscont_dBPt]
@[simp] theorem discontF1_dYStar : discontF1 dYStar = dYStar := by
  simp [discontF1, encodeDiscont_dYStar]
@[simp] theorem discontF1_dSwapB : discontF1 dSwapB = dSwapB := by
  simp [discontF1, encodeDiscont_dSwapB]

/-- Evaluation formula for `discontF4`. -/
@[simp, grind =]
theorem discontF4_apply
    (p : DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace) :
    discontF4 p = discontF1 p.1 :=
  rfl

private theorem dPow_gap {m n : ℕ} (hmn : m ≠ n) :
    (1 / 10 : ℝ) ^ (n + 2) < |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  have hp := dPow_pos n
  have h2 : (1 / 10 : ℝ) ^ (n + 2) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (n + 1) := by rw [pow_succ']
  rcases lt_trichotomy m n with hm | rfl | hn
  · have hpow : (1 / 10 : ℝ) ^ n ≤ (1 / 10 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have h1 : (1 / 10 : ℝ) ^ (n + 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ n := by rw [pow_succ']
    exact (show (1 / 10 : ℝ) ^ (n + 2) < (1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1) by
      linarith).trans_le (le_abs_self _)
  · exact (hmn rfl).elim
  · have hpow : (1 / 10 : ℝ) ^ (m + 1) ≤ (1 / 10 : ℝ) ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hn 1)
    rw [abs_sub_comm]
    exact (show (1 / 10 : ℝ) ^ (n + 2) < (1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ (m + 1) by
      linarith).trans_le (le_abs_self _)

private theorem dist_dAPt_dAPt (m n : ℕ) :
    dist (dAPt m) (dAPt n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  rw [dist_discont_eq, dAPt_val, dAPt_val, dAPtVec, dAPtVec]
  rw [show 2 - (1 / 10 : ℝ) ^ (m + 1) - (2 - (1 / 10 : ℝ) ^ (n + 1)) =
    -((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by ring, abs_neg]

private theorem dist_dBPt_dBPt (m n : ℕ) :
    dist (dBPt m) (dBPt n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  rw [dist_discont_eq, dBPt_val, dBPt_val, dBPtVec, dBPtVec]
  rw [show 3 + (1 / 10 : ℝ) ^ (m + 1) - (3 + (1 / 10 : ℝ) ^ (n + 1)) =
    (1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1) by ring]

private theorem dist_dAPt_dXStar (n : ℕ) : dist (dAPt n) dXStar = (1 / 10 : ℝ) ^ (n + 1) := by
  rw [dist_discont_eq, dAPt_val, dXStar_val, dAPtVec, dXStarVec]
  rw [show 2 - (1 / 10 : ℝ) ^ (n + 1) - 2 = -((1 / 10 : ℝ) ^ (n + 1)) by ring,
    abs_neg, abs_of_pos (dPow_pos n)]

private theorem dist_dBPt_dYStar (n : ℕ) : dist (dBPt n) dYStar = (1 / 10 : ℝ) ^ (n + 1) := by
  rw [dist_discont_eq, dBPt_val, dYStar_val, dBPtVec, dYStarVec]
  rw [show 3 + (1 / 10 : ℝ) ^ (n + 1) - 3 = (1 / 10 : ℝ) ^ (n + 1) by ring,
    abs_of_pos (dPow_pos n)]

private theorem eq_of_dist_lt_dAPt (n : ℕ) {y : DiscontCounterSpace}
    (hy : dist y (dAPt n) < (1 / 10 : ℝ) ^ (n + 2)) : y = dAPt n := by
  have hy_sub := hy
  rw [dist_discont_eq, dAPt_val] at hy_sub
  have hyb := abs_lt.mp hy_sub
  have hsucc : (1 / 10 : ℝ) ^ (n + 2) ≤ (1 / 10 : ℝ) ^ (n + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hylt2 : (y.toSub : ℝ) < 2 := by
    have ha : dAPtVec n = 2 - (1 / 10 : ℝ) ^ (n + 1) := rfl
    linarith [hyb.2]
  obtain ⟨m, rfl⟩ := branch_dA_of_lt hylt2
  by_cases hmn : m = n
  · simp only [hmn]
  · exfalso; rw [dist_dAPt_dAPt] at hy; exact (dPow_gap hmn).not_gt hy

private theorem eq_of_dist_lt_dBPt (n : ℕ) {y : DiscontCounterSpace}
    (hy : dist y (dBPt n) < (1 / 10 : ℝ) ^ (n + 2)) : y = dBPt n := by
  have hy_sub := hy
  rw [dist_discont_eq, dBPt_val] at hy_sub
  have hyb := abs_lt.mp hy_sub
  have hsucc : (1 / 10 : ℝ) ^ (n + 2) ≤ (1 / 10 : ℝ) ^ (n + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have h100 : (1 / 10 : ℝ) ^ (n + 2) ≤ 1 / 100 := by
    simpa only [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num] using
      pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1) (by omega)
  have hygt3 : 3 < (y.toSub : ℝ) ∧ (y.toSub : ℝ) < 4 := by
    have hb : dBPtVec n = 3 + (1 / 10 : ℝ) ^ (n + 1) := rfl
    have hbu := dBPtVec_bounds n
    exact ⟨by linarith [hyb.1], by linarith [hyb.2]⟩
  obtain ⟨m, rfl⟩ := branch_dB_of_bounds hygt3.1 hygt3.2
  by_cases hmn : m = n
  · simp only [hmn]
  · exfalso; rw [dist_dBPt_dBPt] at hy; exact (dPow_gap hmn).not_gt hy

private theorem eq_of_dist_lt_dSwapA {y : DiscontCounterSpace} (hy : dist y dSwapA < 1 / 2) :
    y = dSwapA := by
  rw [dist_discont_eq, dSwapA_val, dSwapAVec] at hy
  have hyb := abs_lt.mp hy
  rcases discontSpace_cases y with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · exfalso; simp only [dAPt_val] at hyb; linarith [dAPtVec_bounds n]
  · exfalso; norm_num [dXStarVec] at hyb
  · rfl
  · exfalso; simp only [dBPt_val] at hyb; linarith [dBPtVec_bounds n]
  · exfalso; norm_num [dYStarVec] at hyb
  · exfalso; norm_num [dSwapBVec] at hyb

private theorem eq_of_dist_lt_dSwapB {y : DiscontCounterSpace} (hy : dist y dSwapB < 1 / 2) :
    y = dSwapB := by
  rw [dist_discont_eq, dSwapB_val, dSwapBVec] at hy
  have hyb := abs_lt.mp hy
  rcases discontSpace_cases y with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · exfalso; simp only [dAPt_val] at hyb; linarith [dAPtVec_bounds n]
  · exfalso; norm_num [dXStarVec] at hyb
  · exfalso; norm_num [dSwapAVec] at hyb
  · exfalso; simp only [dBPt_val] at hyb; linarith [dBPtVec_bounds n]
  · exfalso; norm_num [dYStarVec] at hyb
  · rfl

private theorem dist_discontF1_near_dXStar {y : DiscontCounterSpace} (hy : dist y dXStar < 1 / 2) :
    dist (discontF1 y) (discontF1 dXStar) ≤ dist y dXStar := by
  rw [dist_discont_eq, dXStar_val, dXStarVec] at hy
  have hyb := abs_lt.mp hy
  rcases discontSpace_cases y with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · rw [discontF1_dAPt, discontF1_dXStar, dist_dAPt_dXStar, dist_dAPt_dXStar, pow_succ']
    linarith [dPow_pos n]
  · simp only [dist_self, le_refl]
  · exfalso; norm_num [dSwapAVec] at hyb
  · exfalso; simp only [dBPt_val] at hyb; linarith [dBPtVec_bounds n]
  · exfalso; norm_num [dYStarVec] at hyb
  · exfalso; norm_num [dSwapBVec] at hyb

private theorem dist_discontF1_near_dYStar {y : DiscontCounterSpace} (hy : dist y dYStar < 1 / 2) :
    dist (discontF1 y) (discontF1 dYStar) ≤ dist y dYStar := by
  rw [dist_discont_eq, dYStar_val, dYStarVec] at hy
  have hyb := abs_lt.mp hy
  rcases discontSpace_cases y with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · exfalso; simp only [dAPt_val] at hyb; linarith [dAPtVec_bounds n]
  · exfalso; norm_num [dXStarVec] at hyb
  · exfalso; norm_num [dSwapAVec] at hyb
  · rw [discontF1_dBPt, discontF1_dYStar, dist_dBPt_dYStar, dist_dBPt_dYStar, pow_succ']
    linarith [dPow_pos n]
  · simp only [dist_self, le_refl]
  · exfalso; norm_num [dSwapBVec] at hyb

/-- `discontF4` is continuous on `DiscontCounterSpace^4`. -/
theorem discontF4_continuous : Continuous discontF4 := by
  have hf1 : Continuous discontF1 := by
    rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
    rcases discontSpace_cases x with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
    · exact ⟨(1 / 10 : ℝ) ^ (n + 2), by positivity, fun {y} hy ↦ by
        rw [eq_of_dist_lt_dAPt n hy, dist_self]; exact hε⟩
    · exact ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {y} hy ↦
        (dist_discontF1_near_dXStar (hy.trans_le (min_le_right _ _))).trans_lt
          (hy.trans_le (min_le_left _ _))⟩
    · exact ⟨1 / 2, by norm_num, fun {y} hy ↦ by
        rw [eq_of_dist_lt_dSwapA hy, dist_self]; exact hε⟩
    · exact ⟨(1 / 10 : ℝ) ^ (n + 2), by positivity, fun {y} hy ↦ by
        rw [eq_of_dist_lt_dBPt n hy, dist_self]; exact hε⟩
    · exact ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {y} hy ↦
        (dist_discontF1_near_dYStar (hy.trans_le (min_le_right _ _))).trans_lt
          (hy.trans_le (min_le_left _ _))⟩
    · exact ⟨1 / 2, by norm_num, fun {y} hy ↦ by
        rw [eq_of_dist_lt_dSwapB hy, dist_self]; exact hε⟩
  exact hf1.comp continuous_fst

/-- `discontG` is not continuous (not even sequentially continuous) at `dXStar`. -/
theorem not_continuous_discontG : ¬ Continuous discontG ∧ ¬ SeqContinuous discontG := by
  have hlim : Tendsto dAPt atTop (𝓝 dXStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_dAPt_dXStar] using tendsto_dPow
  have hnot : ¬ Tendsto (fun n ↦ discontG (dAPt n)) atTop (𝓝 (discontG dXStar)) := by
    intro h
    have hdist : Tendsto (fun n ↦ dist (discontG (dAPt n)) (discontG dXStar)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h
    have hge : ∀ n, (8 : ℝ) ≤ dist (discontG (dAPt n)) (discontG dXStar) := fun n ↦ by
      rw [discontG_dAPt, discontG_dXStar, dist_discont_eq, dAPt_val, dSwapA_val,
        dAPtVec, dSwapAVec]
      have h1 : (8 : ℝ) ≤ 10 - (2 - (1 / 10 : ℝ) ^ (n + 1)) := by linarith [dPow_pos n]
      exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdist (Eventually.of_forall hge)
    norm_num at h0
  exact ⟨fun hc ↦ hnot ((hc.tendsto dXStar).comp hlim), fun hsc ↦ hnot (hsc hlim)⟩

private theorem dAPt_le_dAPt_iff {m n : ℕ} : dAPt m ≤ dAPt n ↔ m ≤ n := by
  constructor
  · rintro (heq | ⟨m', n', hm, hn, hmn⟩ | ⟨m', _, hm, _, _⟩)
    · rw [dAPt_inj heq]
    · rw [dAPt_inj hm, dAPt_inj hn]; exact hmn
    · exact (dAPt_ne_dBPt m m' hm).elim
  · intro hmn
    exact Or.inr (Or.inl ⟨m, n, rfl, rfl, hmn⟩)

private theorem dBPt_le_dBPt_iff {m n : ℕ} : dBPt m ≤ dBPt n ↔ n ≤ m := by
  constructor
  · rintro (heq | ⟨m', _, hm, _, _⟩ | ⟨m', n', hm, hn, hnm⟩)
    · rw [dBPt_inj heq]
    · exact (dAPt_ne_dBPt m' m hm.symm).elim
    · rw [dBPt_inj hm, dBPt_inj hn]; exact hnm
  · intro hnm
    exact Or.inr (Or.inr ⟨m, n, rfl, rfl, hnm⟩)

/-- `discontG` is monotone on `DiscontCounterSpace`. -/
theorem monotone_discontG : Monotone discontG := by
  intro u v huv
  rcases huv with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, n, rfl, rfl, hnm⟩
  · exact le_rfl
  · rw [discontG_dAPt, discontG_dAPt]; exact dAPt_le_dAPt_iff.mpr hmn
  · rw [discontG_dBPt, discontG_dBPt]; exact dBPt_le_dBPt_iff.mpr hnm

private theorem discontG_le_cases {u v : DiscontCounterSpace} (h : discontG u ≤ discontG v) :
    u = v ∨ (∃ m n, u = dAPt m ∧ v = dAPt n ∧ m ≤ n) ∨
      (∃ m n, u = dBPt m ∧ v = dBPt n ∧ n ≤ m) := by
  have hdAPt_ne : ∀ k (y : DiscontCounterSpace), discontG y = dAPt k → y = dAPt k := by
    intro k y hy
    rcases discontSpace_cases y with ⟨m, rfl⟩ | rfl | rfl | ⟨m, rfl⟩ | rfl | rfl
    · rw [discontG_dAPt] at hy; rw [dAPt_inj hy]
    · exfalso; rw [discontG_dXStar] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dSwapA_val, dAPt_val, dSwapAVec] at hv; linarith [dAPtVec_bounds k]
    · exfalso; rw [discontG_dSwapA] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dXStar_val, dAPt_val, dXStarVec] at hv; linarith [dAPtVec_bounds k]
    · exfalso; rw [discontG_dBPt] at hy; exact dAPt_ne_dBPt k m hy.symm
    · exfalso; rw [discontG_dYStar] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dSwapB_val, dAPt_val, dSwapBVec] at hv; linarith [dAPtVec_bounds k]
    · exfalso; rw [discontG_dSwapB] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dYStar_val, dAPt_val, dYStarVec] at hv; linarith [dAPtVec_bounds k]
  have hdBPt_ne : ∀ k (y : DiscontCounterSpace), discontG y = dBPt k → y = dBPt k := by
    intro k y hy
    rcases discontSpace_cases y with ⟨m, rfl⟩ | rfl | rfl | ⟨m, rfl⟩ | rfl | rfl
    · exfalso; rw [discontG_dAPt] at hy; exact dAPt_ne_dBPt m k hy
    · exfalso; rw [discontG_dXStar] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dSwapA_val, dBPt_val, dSwapAVec] at hv; linarith [dBPtVec_bounds k]
    · exfalso; rw [discontG_dSwapA] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dXStar_val, dBPt_val, dXStarVec] at hv; linarith [dBPtVec_bounds k]
    · rw [discontG_dBPt] at hy; rw [dBPt_inj hy]
    · exfalso; rw [discontG_dYStar] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dSwapB_val, dBPt_val, dSwapBVec] at hv; linarith [dBPtVec_bounds k]
    · exfalso; rw [discontG_dSwapB] at hy
      have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hy
      simp only [dYStar_val, dBPt_val, dYStarVec] at hv; linarith [dBPtVec_bounds k]
  have hg_inj : Function.Injective discontG := by
    intro a b hab
    rcases discontSpace_cases a with ⟨m, rfl⟩ | rfl | rfl | ⟨m, rfl⟩ | rfl | rfl <;>
      rcases discontSpace_cases b with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl <;>
      simp only [discontG_dAPt, discontG_dXStar, discontG_dSwapA, discontG_dBPt,
        discontG_dYStar, discontG_dSwapB] at hab <;>
      first
      | rfl
      | exact congrArg dAPt (dAPt_inj hab)
      | exact congrArg dBPt (dBPt_inj hab)
      | exact False.elim (dAPt_ne_dBPt _ _ hab)
      | exact False.elim (dAPt_ne_dBPt _ _ hab.symm)
      | (exfalso
         have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) hab
         simp only [dAPt_val, dXStar_val, dSwapA_val, dBPt_val, dYStar_val, dSwapB_val,
           dXStarVec, dSwapAVec, dYStarVec, dSwapBVec] at hv
         first | (norm_num at hv; done) | linarith [dAPtVec_bounds m] |
           linarith [dAPtVec_bounds n] | linarith [dBPtVec_bounds m] | linarith [dBPtVec_bounds n])
  rcases h with heq | ⟨m, n, hgu, hgv, hmn⟩ | ⟨m, n, hgu, hgv, hnm⟩
  · exact Or.inl (hg_inj heq)
  · exact Or.inr (Or.inl ⟨m, n, hdAPt_ne m u hgu, hdAPt_ne n v hgv, hmn⟩)
  · exact Or.inr (Or.inr ⟨m, n, hdBPt_ne m u hgu, hdBPt_ne n v hgv, hnm⟩)

private theorem discontF1_le_of_discontG_le {u v : DiscontCounterSpace}
    (h : discontG u ≤ discontG v) : discontF1 u ≤ discontF1 v := by
  rcases discontG_le_cases h with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, n, rfl, rfl, hnm⟩
  · exact le_rfl
  · rw [discontF1_dAPt, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontF1_dBPt, discontF1_dBPt]; exact dBPt_le_dBPt_iff.mpr (by omega)

private theorem dist_discontF1_le_of_discontG_le {u v : DiscontCounterSpace}
    (h : discontG u ≤ discontG v) :
    dist (discontF1 u) (discontF1 v) ≤ (1 / 8 : ℝ) * dist u v ∧
      dist (discontF1 u) (discontF1 v) ≤ (1 / 8 : ℝ) * dist (discontG u) (discontG v) := by
  rcases discontG_le_cases h with rfl | ⟨m, n, rfl, rfl, _⟩ | ⟨m, n, rfl, rfl, _⟩
  · simp only [dist_self, mul_zero, le_refl, and_self]
  · rw [discontF1_dAPt, discontF1_dAPt, discontG_dAPt, discontG_dAPt, dist_dAPt_dAPt,
      dist_dAPt_dAPt,
      show (1 / 10 : ℝ) ^ (m + 1 + 1) - (1 / 10 : ℝ) ^ (n + 1 + 1) =
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by
        rw [pow_succ', pow_succ']; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hnn := abs_nonneg ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1))
    exact ⟨by linarith, by linarith⟩
  · rw [discontF1_dBPt, discontF1_dBPt, discontG_dBPt, discontG_dBPt, dist_dBPt_dBPt,
      dist_dBPt_dBPt,
      show (1 / 10 : ℝ) ^ (m + 1 + 1) - (1 / 10 : ℝ) ^ (n + 1 + 1) =
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by
        rw [pow_succ', pow_succ']; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hnn := abs_nonneg ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1))
    exact ⟨by linarith, by linarith⟩

private theorem discontG_commutes_discontF1 (x : DiscontCounterSpace) :
    discontG (discontF1 x) = discontF1 (discontG x) := by
  rcases discontSpace_cases x with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl <;> simp

private theorem range_discontF1_subset_range_discontG :
    range discontF1 ⊆ range discontG := by
  rintro _ ⟨x, rfl⟩
  rcases discontSpace_cases x with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · exact ⟨dAPt (n + 1), by simp⟩
  · exact ⟨dSwapA, by simp⟩
  · exact ⟨dXStar, by simp⟩
  · exact ⟨dBPt (n + 1), by simp⟩
  · exact ⟨dSwapB, by simp⟩
  · exact ⟨dYStar, by simp⟩

private theorem discontF1_ne_discontG (x : DiscontCounterSpace) :
    discontF1 x ≠ discontG x := by
  rcases discontSpace_cases x with ⟨n, rfl⟩ | rfl | rfl | ⟨n, rfl⟩ | rfl | rfl
  · intro h; simp only [discontF1_dAPt, discontG_dAPt] at h; exact Nat.succ_ne_self n (dAPt_inj h)
  · intro h; simp only [discontF1_dXStar, discontG_dXStar] at h
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dXStarVec, dSwapAVec] at hv
  · intro h; simp only [discontF1_dSwapA, discontG_dSwapA] at h
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dXStarVec, dSwapAVec] at hv
  · intro h; simp only [discontF1_dBPt, discontG_dBPt] at h; exact Nat.succ_ne_self n (dBPt_inj h)
  · intro h; simp only [discontF1_dYStar, discontG_dYStar] at h
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dYStarVec, dSwapBVec] at hv
  · intro h; simp only [discontF1_dSwapB, discontG_dSwapB] at h
    have hv := congrArg (fun p : DiscontCounterSpace ↦ p.toSub.1) h
    norm_num [dYStarVec, dSwapBVec] at hv

/-- Counterexample showing that the continuous-`F` quartet coincidence theorem fails when
continuity of `g` is omitted, even with `Monotone g`, both the literal and `g`-RHS contractions
for `φ t = t / 2`, and both cyclic and 2-by-2 swap seedings on `DiscontCounterSpace`. -/
theorem counterexample_main_without_continuous_g :
    Continuous discontF4 ∧
      Monotone discontG ∧
      ¬ Continuous discontG ∧
      ¬ SeqContinuous discontG ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedGMonotone discontG discontF4 ∧
      (∀ ⦃x y z w u v r t : DiscontCounterSpace⦄,
        discontG x ≤ discontG u → discontG v ≤ discontG y →
        discontG z ≤ discontG r → discontG t ≤ discontG w →
        dist (discontF4 (x, y, z, w)) (discontF4 (u, v, r, t)) ≤
          ((dist x u + dist y v + dist z r + dist w t) / 4) / 2) ∧
      (∀ ⦃x y z w u v r t : DiscontCounterSpace⦄,
        discontG x ≤ discontG u → discontG v ≤ discontG y →
        discontG z ≤ discontG r → discontG t ≤ discontG w →
        dist (discontF4 (x, y, z, w)) (discontF4 (u, v, r, t)) ≤
          ((dist (discontG x) (discontG u) + dist (discontG y) (discontG v) +
            dist (discontG z) (discontG r) + dist (discontG t) (discontG w)) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : DiscontCounterSpace,
        discontG x₀ ≤ discontF4 (x₀, y₀, z₀, w₀) ∧
        discontF4 (y₀, z₀, w₀, x₀) ≤ discontG y₀ ∧
        discontG z₀ ≤ discontF4 (z₀, w₀, x₀, y₀) ∧
        discontF4 (w₀, x₀, y₀, z₀) ≤ discontG w₀) ∧
      (∃ x₀ y₀ z₀ w₀ : DiscontCounterSpace,
        discontG x₀ ≤ discontF4 (x₀, y₀, z₀, w₀) ∧
        discontF4 (x₀, w₀, z₀, y₀) ≤ discontG y₀ ∧
        discontG z₀ ≤ discontF4 (z₀, y₀, x₀, w₀) ∧
        discontF4 (z₀, w₀, x₀, y₀) ≤ discontG w₀) ∧
      range discontF4 ⊆ range discontG ∧
      QuartetCommutes discontG discontF4 ∧
      (¬ ∃ p : DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace ×
          DiscontCounterSpace,
        IsQuartetCoincidencePoint discontG discontF4 p) ∧
      ¬ ∃ p : DiscontCounterSpace × DiscontCounterSpace × DiscontCounterSpace ×
          DiscontCounterSpace,
        IsCyclicQuartetCoincidencePoint discontG discontF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨discontF4_continuous, monotone_discontG, not_continuous_discontG.1,
    not_continuous_discontG.2, hphi,
    ⟨fun _ _ _ _ _ h ↦ discontF1_le_of_discontG_le h, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩,
    ?_, ?_,
    ⟨dAPt 0, dBPt 0, dAPt 0, dBPt 0, ?_, ?_, ?_, ?_⟩,
    ⟨dAPt 0, dAPt 2, dAPt 0, dAPt 2, ?_, ?_, ?_, ?_⟩,
    ?_, fun _ _ _ _ ↦ discontG_commutes_discontF1 _,
    fun ⟨⟨x, _⟩, hp⟩ ↦ discontF1_ne_discontG x hp.1,
    fun ⟨⟨x, _⟩, hp⟩ ↦ discontF1_ne_discontG x hp.1⟩
  · intro x y z w u v r t hxu _ _ _
    rw [discontF4_apply, discontF4_apply]
    linarith [(dist_discontF1_le_of_discontG_le hxu).1,
      dist_nonneg (x := y) (y := v), dist_nonneg (x := z) (y := r), dist_nonneg (x := w) (y := t)]
  · intro x y z w u v r t hxu _ _ _
    rw [discontF4_apply, discontF4_apply]
    linarith [(dist_discontF1_le_of_discontG_le hxu).2,
      dist_nonneg (x := discontG y) (y := discontG v),
      dist_nonneg (x := discontG z) (y := discontG r),
      dist_nonneg (x := discontG t) (y := discontG w)]
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontG_dBPt, discontF4_apply, discontF1_dBPt]; exact dBPt_le_dBPt_iff.mpr (by omega)
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontG_dBPt, discontF4_apply, discontF1_dBPt]; exact dBPt_le_dBPt_iff.mpr (by omega)
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rw [discontG_dAPt, discontF4_apply, discontF1_dAPt]; exact dAPt_le_dAPt_iff.mpr (by omega)
  · rintro _ ⟨⟨x, _⟩, rfl⟩; exact range_discontF1_subset_range_discontG ⟨x, rfl⟩

end DiscontinuousGContinuousF

end Papers.arxiv_1106_5472
