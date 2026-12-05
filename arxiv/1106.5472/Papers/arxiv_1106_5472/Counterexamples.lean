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

public import Papers.arxiv_1106_5472.Preliminaries
public import Papers.arxiv_1106_5472.QuartetDefs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Compiled-Source Discrepancies in `arXiv:1106.5472v1`

Closed metric-poset counterexamples in `ℝ × ℝ` (supremum metric, coordinatewise order) for
compiled-source discrepancies in Erdal Karapinar, *Quartet fixed point theorems for nonlinear
contractions in partially ordered metric spaces* (`arXiv:1106.5472v1`), under standard Lean axioms.

## Main declarations

- `CounterSet`, `CounterSpace`, `isClosed_counterSet`, `counterG`, `counterF1`, `counterF2`,
  `counterF4`, `counterG_continuous`, `not_monotone_counterG`: base closed space and maps.
- `counterexample_thm_cor_LC21_without_monotone_g`: refutes literal branch `(b)` of
  Theorem 8 (`g y₀ ≤ F (y₀, x₀)`) without `Monotone g`.
- `SymCounterSet`, `SymCounterSpace`, `isClosed_symCounterSet`, `symG`, `symF1`, `symF2`, `symF4`,
  `symG_continuous`, `counterexample_lakshmikanthamCiric_without_monotone_g`,
  `counterexample_cyclic_main_without_monotone_g`: refutes the order-regular coupled and cyclic
  quartet coincidence theorems with `F (y₀, ...) ≤ g y₀` when `Monotone g` is omitted.
- `counterexample_main_without_monotone_g`: refutes branch `(b)` of Theorem 16 without
  `Monotone g` (satisfying both the literal and `g`-RHS contractions).
- `not_exists_literal_phi_of_nonneg`: refutes `∀ t ≥ 0, φ t < t` for `φ : [0, ∞) → [0, ∞)`.

## Source correspondence

- `main.tex`: Theorem 8 (lines 188–210), class `\Phi`
  condition `(i)` (lines 348–353), Theorem 16 (lines 359–398).
-/

public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_1106_5472

section CounterSpaceConstruction

private noncomputable def cPtVec (n : ℕ) : ℝ × ℝ := (10 + (n : ℝ), -5)
private noncomputable def aPtVec (n : ℕ) : ℝ × ℝ := (2 - (1 / 10 : ℝ) ^ (n + 1), 0)
private def xStarVec : ℝ × ℝ := (2, 0)
private noncomputable def bPtVec (n : ℕ) : ℝ × ℝ :=
  (-(1 / 10 : ℝ) ^ (n + 1), 2 + (1 / 10 : ℝ) ^ (n + 1))
private def yStarVec : ℝ × ℝ := (0, 2)
private noncomputable def dPtVec (n : ℕ) : ℝ × ℝ :=
  (3 - (1 / 10 : ℝ) ^ (n + 1), -2 + (1 / 10 : ℝ) ^ (n + 1))
private def zStarVec : ℝ × ℝ := (3, -2)

/-- Closed subset of `ℝ × ℝ` consisting of four separated branches (`C`, `A`, `B`, `D`) used to
witness that the order-regular coincidence theorems require monotonicity of `g`. -/
noncomputable def CounterSet : Set (ℝ × ℝ) :=
  range cPtVec ∪ (range aPtVec ∪ {xStarVec}) ∪ (range bPtVec ∪ {yStarVec}) ∪
    (range dPtVec ∪ {zStarVec})

private theorem mem_counterSet_iff {p : ℝ × ℝ} :
    p ∈ CounterSet ↔ p ∈ range cPtVec ∨ (p ∈ range aPtVec ∨ p = xStarVec) ∨
      (p ∈ range bPtVec ∨ p = yStarVec) ∨ (p ∈ range dPtVec ∨ p = zStarVec) := by
  simp only [CounterSet, mem_union, mem_singleton_iff]; tauto

/-- The induced metric-poset subtype corresponding to `CounterSet`. -/
abbrev CounterSpace : Type := CounterSet

private theorem pow_ten_pos (n : ℕ) : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := by positivity

private theorem pow_ten_le_tenth (n : ℕ) : (1 / 10 : ℝ) ^ (n + 1) ≤ 1 / 10 := by
  simpa only [pow_one] using
    pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1) (Nat.succ_pos n)

private theorem pow_ten_strictAnti : StrictAnti (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_; rw [pow_succ]; linarith [pow_ten_pos n]

private theorem pow_ten_inj {m n : ℕ}
    (h : (1 / 10 : ℝ) ^ (m + 1) = (1 / 10 : ℝ) ^ (n + 1)) : m = n :=
  pow_ten_strictAnti.injective h

private theorem tendsto_pow_ten : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private theorem dist_cPtVec_eq (m n : ℕ) : dist (cPtVec m) (cPtVec n) = |(m : ℝ) - n| := by
  rw [Prod.dist_eq, cPtVec, cPtVec, Real.dist_eq, Real.dist_eq]; simp only [sub_self, abs_zero]
  rw [show 10 + (m : ℝ) - (10 + (n : ℝ)) = (m : ℝ) - n by ring, max_eq_left (abs_nonneg _)]

/-- `CounterSet` is closed in `ℝ × ℝ`, hence `CounterSpace` is a complete metric space. -/
theorem isClosed_counterSet : IsClosed CounterSet := by
  have hC : IsClosed (range cPtVec) := by
    refine (Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one
      fun m n hmn ↦ ?_).isClosed_range
    dsimp only; rw [dist_cPtVec_eq, ← Real.dist_eq, Nat.dist_cast_real]
    exact Nat.pairwise_one_le_dist hmn
  have hA : IsClosed (range aPtVec ∪ {xStarVec}) := by
    have htA : Tendsto aPtVec atTop (𝓝 xStarVec) := Tendsto.prodMk_nhds
      (by simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_pow_ten)
      (tendsto_const_nhds (x := (0 : ℝ)))
    simpa [Set.union_singleton] using htA.isCompact_insert_range.isClosed
  have hB : IsClosed (range bPtVec ∪ {yStarVec}) := by
    have htB : Tendsto bPtVec atTop (𝓝 yStarVec) := Tendsto.prodMk_nhds
      (by simpa only [neg_zero] using tendsto_pow_ten.neg)
      (by simpa only [add_zero] using tendsto_const_nhds.add tendsto_pow_ten)
    simpa [Set.union_singleton] using htB.isCompact_insert_range.isClosed
  have hD : IsClosed (range dPtVec ∪ {zStarVec}) := by
    have htD : Tendsto dPtVec atTop (𝓝 zStarVec) := Tendsto.prodMk_nhds
      (by simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_pow_ten)
      (by simpa only [add_zero] using tendsto_const_nhds.add tendsto_pow_ten)
    simpa [Set.union_singleton] using htD.isCompact_insert_range.isClosed
  exact ((hC.union hA).union hB).union hD

/-- Completeness of `CounterSpace` induced from closedness of `CounterSet` in `ℝ × ℝ`. -/
instance instCompleteSpaceCounterSpace : CompleteSpace CounterSpace :=
  isClosed_counterSet.completeSpace_coe

/-- Point `cPt n = (10 + n, -5)` in `CounterSpace`. -/
noncomputable def cPt (n : ℕ) : CounterSpace := ⟨cPtVec n, mem_counterSet_iff.mpr (Or.inl ⟨n, rfl⟩)⟩
/-- Point `aPt n = (2 - (1 / 10)^(n + 1), 0)` in `CounterSpace`. -/
noncomputable def aPt (n : ℕ) : CounterSpace :=
  ⟨aPtVec n, mem_counterSet_iff.mpr (Or.inr (Or.inl (Or.inl ⟨n, rfl⟩)))⟩
/-- Limit point `xStar = (2, 0)` in `CounterSpace`. -/
noncomputable def xStar : CounterSpace :=
  ⟨xStarVec, mem_counterSet_iff.mpr (Or.inr (Or.inl (Or.inr rfl)))⟩
/-- Point `bPt n = (-(1 / 10)^(n + 1), 2 + (1 / 10)^(n + 1))` in `CounterSpace`. -/
noncomputable def bPt (n : ℕ) : CounterSpace :=
  ⟨bPtVec n, mem_counterSet_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inl ⟨n, rfl⟩))))⟩
/-- Limit point `yStar = (0, 2)` in `CounterSpace`. -/
noncomputable def yStar : CounterSpace :=
  ⟨yStarVec, mem_counterSet_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))⟩
/-- Point `dPt n = (3 - (1 / 10)^(n + 1), -2 + (1 / 10)^(n + 1))` in `CounterSpace`. -/
noncomputable def dPt (n : ℕ) : CounterSpace :=
  ⟨dPtVec n, mem_counterSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl⟩))))⟩
/-- Limit point `zStar = (3, -2)` in `CounterSpace`. -/
noncomputable def zStar : CounterSpace :=
  ⟨zStarVec, mem_counterSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

@[simp] private theorem cPt_val (n : ℕ) : (cPt n : ℝ × ℝ) = cPtVec n := rfl
@[simp] private theorem aPt_val (n : ℕ) : (aPt n : ℝ × ℝ) = aPtVec n := rfl
@[simp] private theorem xStar_val : (xStar : ℝ × ℝ) = xStarVec := rfl
@[simp] private theorem bPt_val (n : ℕ) : (bPt n : ℝ × ℝ) = bPtVec n := rfl
@[simp] private theorem yStar_val : (yStar : ℝ × ℝ) = yStarVec := rfl
@[simp] private theorem dPt_val (n : ℕ) : (dPt n : ℝ × ℝ) = dPtVec n := rfl
@[simp] private theorem zStar_val : (zStar : ℝ × ℝ) = zStarVec := rfl

private theorem counterSpace_cases (x : CounterSpace) :
    (∃ n, x = cPt n) ∨ (∃ n, x = aPt n) ∨ x = xStar ∨
      (∃ n, x = bPt n) ∨ x = yStar ∨ (∃ n, x = dPt n) ∨ x = zStar := by
  rcases mem_counterSet_iff.mp x.2 with
    ⟨n, hn⟩ | (⟨n, hn⟩ | hn) | (⟨n, hn⟩ | hn) | (⟨n, hn⟩ | hn)
  · exact Or.inl ⟨n, Subtype.ext hn.symm⟩
  · exact Or.inr (Or.inl ⟨n, Subtype.ext hn.symm⟩)
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext hn)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, Subtype.ext hn.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext hn)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, Subtype.ext hn.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext hn))))))

private theorem cPt_inj {m n : ℕ} (h : cPt m = cPt n) : m = n :=
  Nat.cast_injective <| add_left_cancel (by
    simpa only [cPt_val, cPtVec] using congrArg (fun p : CounterSpace ↦ p.1.1) h)

private theorem aPt_inj {m n : ℕ} (h : aPt m = aPt n) : m = n := pow_ten_inj (by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h; simp only [aPt_val, aPtVec] at h1; linarith)

private theorem bPt_inj {m n : ℕ} (h : bPt m = bPt n) : m = n := pow_ten_inj (by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h; simp only [bPt_val, bPtVec] at h1; linarith)

private theorem dPt_inj {m n : ℕ} (h : dPt m = dPt n) : m = n := pow_ten_inj (by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h; simp only [dPt_val, dPtVec] at h1; linarith)

private theorem aPt_ne_xStar (n : ℕ) : aPt n ≠ xStar := fun h ↦ by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h
  simp only [aPt_val, xStar_val, aPtVec, xStarVec] at h1; linarith [pow_ten_pos n]

private theorem bPt_ne_yStar (n : ℕ) : bPt n ≠ yStar := fun h ↦ by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h
  simp only [bPt_val, yStar_val, bPtVec, yStarVec] at h1; linarith [pow_ten_pos n]

private theorem dPt_ne_zStar (n : ℕ) : dPt n ≠ zStar := fun h ↦ by
  have h1 := congrArg (fun p : CounterSpace ↦ p.1.1) h
  simp only [dPt_val, zStar_val, dPtVec, zStarVec] at h1; linarith [pow_ten_pos n]

private theorem snd_bounds_c (n : ℕ) : (cPt n : ℝ × ℝ).2 = -5 := rfl
private theorem snd_bounds_a (n : ℕ) : (aPt n : ℝ × ℝ).2 = 0 := rfl
private theorem snd_bounds_xStar : (xStar : ℝ × ℝ).2 = 0 := rfl
private theorem snd_bounds_yStar : (yStar : ℝ × ℝ).2 = 2 := rfl
private theorem snd_bounds_zStar : (zStar : ℝ × ℝ).2 = -2 := rfl

private theorem snd_bounds_b (n : ℕ) :
    2 < (bPt n : ℝ × ℝ).2 ∧ (bPt n : ℝ × ℝ).2 ≤ 2 + 1 / 10 := by
  simp only [bPt_val, bPtVec]
  exact ⟨by linarith [pow_ten_pos n], by linarith [pow_ten_le_tenth n]⟩

private theorem snd_bounds_d (n : ℕ) :
    -2 < (dPt n : ℝ × ℝ).2 ∧ (dPt n : ℝ × ℝ).2 ≤ -2 + 1 / 10 := by
  simp only [dPt_val, dPtVec]
  exact ⟨by linarith [pow_ten_pos n], by linarith [pow_ten_le_tenth n]⟩

private theorem counterSpace_snd_branch (x : CounterSpace) :
    ((∃ n, x = cPt n) ∧ (x : ℝ × ℝ).2 = -5) ∨
      (((∃ n, x = aPt n) ∨ x = xStar) ∧ (x : ℝ × ℝ).2 = 0) ∨
      (((∃ n, x = bPt n) ∨ x = yStar) ∧ 2 ≤ (x : ℝ × ℝ).2) ∨
      (((∃ n, x = dPt n) ∨ x = zStar) ∧ -2 ≤ (x : ℝ × ℝ).2 ∧ (x : ℝ × ℝ).2 ≤ -1.9) := by
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · exact Or.inl ⟨⟨n, rfl⟩, snd_bounds_c n⟩
  · exact Or.inr (Or.inl ⟨Or.inl ⟨n, rfl⟩, snd_bounds_a n⟩)
  · exact Or.inr (Or.inl ⟨Or.inr rfl, snd_bounds_xStar⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inl ⟨n, rfl⟩, (snd_bounds_b n).1.le⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, snd_bounds_yStar.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨n, rfl⟩, (snd_bounds_d n).1.le,
      (snd_bounds_d n).2.trans (by norm_num)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, snd_bounds_zStar.le, by linarith [snd_bounds_zStar]⟩))

private theorem branch_C_of_snd (x : CounterSpace) (h : (x : ℝ × ℝ).2 < -3) : ∃ n, x = cPt n := by
  rcases counterSpace_snd_branch x with ⟨hx, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2, _⟩ <;>
    first | exact hx | linarith

private theorem branch_A_of_snd (x : CounterSpace) (h1 : -1 < (x : ℝ × ℝ).2)
    (h2 : (x : ℝ × ℝ).2 < 1) : (∃ n, x = aPt n) ∨ x = xStar := by
  rcases counterSpace_snd_branch x with ⟨_, h0⟩ | ⟨hx, _⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;>
    first | exact hx | linarith

private theorem branch_B_of_snd (x : CounterSpace) (h : 1 < (x : ℝ × ℝ).2) :
    (∃ n, x = bPt n) ∨ x = yStar := by
  rcases counterSpace_snd_branch x with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx, _⟩ | ⟨_, _, h0⟩ <;>
    first | exact hx | linarith

private theorem branch_D_of_snd (x : CounterSpace) (h1 : -3 < (x : ℝ × ℝ).2)
    (h2 : (x : ℝ × ℝ).2 < -1) : (∃ n, x = dPt n) ∨ x = zStar := by
  rcases counterSpace_snd_branch x with ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ | ⟨hx, _⟩ <;>
    first | exact hx | linarith

private theorem snd_ne_imp {x y : CounterSpace} (h : (x : ℝ × ℝ).2 ≠ (y : ℝ × ℝ).2) : x ≠ y :=
  fun hxy ↦ h (congrArg (fun p : CounterSpace ↦ p.1.2) hxy)

private inductive BranchCode : Type
  | c (n : ℕ) | a (n : ℕ) | xStar | b (n : ℕ) | yStar | d (n : ℕ) | zStar

private noncomputable def encodeCounter (x : CounterSpace) : BranchCode := by
  classical
  exact if hc : (x : ℝ × ℝ).2 < -3 then .c (branch_C_of_snd x hc).choose
  else if ha : -1 < (x : ℝ × ℝ).2 ∧ (x : ℝ × ℝ).2 < 1 then
    if hx : x = xStar then .xStar else .a ((branch_A_of_snd x ha.1 ha.2).resolve_right hx).choose
  else if hb : 1 < (x : ℝ × ℝ).2 then
    if hy : x = yStar then .yStar else .b ((branch_B_of_snd x hb).resolve_right hy).choose
  else if hd : ∃ n, x = dPt n then .d hd.choose
  else .zStar

private theorem encode_cPt (n : ℕ) : encodeCounter (cPt n) = .c n := by
  classical have hc : (cPt n : ℝ × ℝ).2 < -3 := by linarith [snd_bounds_c n]
  simp only [encodeCounter, hc, ↓reduceDIte]
  exact congrArg BranchCode.c (cPt_inj (branch_C_of_snd (cPt n) hc).choose_spec.symm)

private theorem encode_aPt (n : ℕ) : encodeCounter (aPt n) = .a n := by
  classical
  have h1 : ¬ (aPt n : ℝ × ℝ).2 < -3 := by linarith [snd_bounds_a n]
  have h2 : -1 < (aPt n : ℝ × ℝ).2 ∧ (aPt n : ℝ × ℝ).2 < 1 := by
    constructor <;> linarith [snd_bounds_a n]
  simp only [encodeCounter, h1, h2, aPt_ne_xStar n, ↓reduceDIte]
  exact congrArg BranchCode.a
    (aPt_inj ((branch_A_of_snd (aPt n) h2.1 h2.2).resolve_right (aPt_ne_xStar n)).choose_spec.symm)

private theorem encode_xStar : encodeCounter xStar = .xStar := by
  classical
  simp only [encodeCounter, show ¬ (xStar : ℝ × ℝ).2 < -3 by linarith [snd_bounds_xStar],
    show -1 < (xStar : ℝ × ℝ).2 by linarith [snd_bounds_xStar],
    show (xStar : ℝ × ℝ).2 < 1 by linarith [snd_bounds_xStar], and_self, ↓reduceDIte]

private theorem encode_bPt (n : ℕ) : encodeCounter (bPt n) = .b n := by
  classical
  have h3 : 1 < (bPt n : ℝ × ℝ).2 := by linarith [snd_bounds_b n]
  simp only [encodeCounter, show ¬ (bPt n : ℝ × ℝ).2 < -3 by linarith [snd_bounds_b n],
    show ¬ (-1 < (bPt n : ℝ × ℝ).2 ∧ (bPt n : ℝ × ℝ).2 < 1) from
      fun h ↦ by linarith [h.2, snd_bounds_b n], h3, bPt_ne_yStar n, ↓reduceDIte]
  exact congrArg BranchCode.b
    (bPt_inj ((branch_B_of_snd (bPt n) h3).resolve_right (bPt_ne_yStar n)).choose_spec.symm)

private theorem encode_yStar : encodeCounter yStar = .yStar := by
  classical
  simp only [encodeCounter, show ¬ (yStar : ℝ × ℝ).2 < -3 by linarith [snd_bounds_yStar],
    show ¬ (-1 < (yStar : ℝ × ℝ).2 ∧ (yStar : ℝ × ℝ).2 < 1) from
      fun h ↦ by linarith [h.2, snd_bounds_yStar],
    show 1 < (yStar : ℝ × ℝ).2 by linarith [snd_bounds_yStar], ↓reduceDIte]

private theorem encode_dPt (n : ℕ) : encodeCounter (dPt n) = .d n := by
  classical
  have h4 : ∃ k, dPt n = dPt k := ⟨n, rfl⟩
  simp only [encodeCounter, show ¬ (dPt n : ℝ × ℝ).2 < -3 by linarith [snd_bounds_d n],
    show ¬ (-1 < (dPt n : ℝ × ℝ).2 ∧ (dPt n : ℝ × ℝ).2 < 1) from
      fun h ↦ by linarith [h.1, snd_bounds_d n],
    show ¬ 1 < (dPt n : ℝ × ℝ).2 by linarith [snd_bounds_d n], h4, ↓reduceDIte]
  exact congrArg BranchCode.d (dPt_inj h4.choose_spec.symm)

private theorem encode_zStar : encodeCounter zStar = .zStar := by
  classical
  have h4 : ¬ ∃ k, zStar = dPt k := fun ⟨k, hk⟩ ↦ dPt_ne_zStar k hk.symm
  simp only [encodeCounter, show ¬ (zStar : ℝ × ℝ).2 < -3 by linarith [snd_bounds_zStar],
    show ¬ (-1 < (zStar : ℝ × ℝ).2 ∧ (zStar : ℝ × ℝ).2 < 1) from
      fun h ↦ by linarith [h.1, snd_bounds_zStar],
    show ¬ 1 < (zStar : ℝ × ℝ).2 by linarith [snd_bounds_zStar], h4, ↓reduceDIte]

end CounterSpaceConstruction

section CounterMapsAndProperties

/-- Continuous non-monotone self-map `g : CounterSpace → CounterSpace` rotating branches
`C → A → B ↔ D`. -/
noncomputable def counterG (x : CounterSpace) : CounterSpace :=
  match encodeCounter x with
  | .c n => aPt n
  | .a n => bPt n
  | .xStar => yStar
  | .b n => dPt n
  | .yStar => zStar
  | .d n => bPt n
  | .zStar => yStar

/-- Base single-variable map `f : CounterSpace → CounterSpace` shifting indices `n ↦ n + 1` and
swapping the limit points `xStar ↦ zStar`, `yStar ↦ yStar`, `zStar ↦ zStar`. -/
noncomputable def counterF1 (x : CounterSpace) : CounterSpace :=
  match encodeCounter x with
  | .c n => aPt (n + 1)
  | .a n => bPt (n + 1)
  | .xStar => zStar
  | .b n => dPt (n + 1)
  | .yStar => yStar
  | .d n => bPt (n + 1)
  | .zStar => zStar

/-- Coupled map `counterF2 (x, y) := counterF1 x` on `CounterSpace × CounterSpace`. -/
@[expose] noncomputable def counterF2 (p : CounterSpace × CounterSpace) : CounterSpace :=
  counterF1 p.1

/-- Quartet map `counterF4 (x, y, z, w) := counterF1 x` on `CounterSpace^4`. -/
@[expose] noncomputable def counterF4
    (p : CounterSpace × CounterSpace × CounterSpace × CounterSpace) : CounterSpace :=
  counterF1 p.1

@[simp] theorem counterG_cPt (n : ℕ) : counterG (cPt n) = aPt n := by simp [counterG, encode_cPt]
@[simp] theorem counterG_aPt (n : ℕ) : counterG (aPt n) = bPt n := by simp [counterG, encode_aPt]
@[simp] theorem counterG_xStar : counterG xStar = yStar := by simp [counterG, encode_xStar]
@[simp] theorem counterG_bPt (n : ℕ) : counterG (bPt n) = dPt n := by simp [counterG, encode_bPt]
@[simp] theorem counterG_yStar : counterG yStar = zStar := by simp [counterG, encode_yStar]
@[simp] theorem counterG_dPt (n : ℕ) : counterG (dPt n) = bPt n := by simp [counterG, encode_dPt]
@[simp] theorem counterG_zStar : counterG zStar = yStar := by simp [counterG, encode_zStar]

@[simp] theorem counterF1_cPt (n : ℕ) : counterF1 (cPt n) = aPt (n + 1) := by
  simp [counterF1, encode_cPt]
@[simp] theorem counterF1_aPt (n : ℕ) : counterF1 (aPt n) = bPt (n + 1) := by
  simp [counterF1, encode_aPt]
@[simp] theorem counterF1_xStar : counterF1 xStar = zStar := by simp [counterF1, encode_xStar]
@[simp] theorem counterF1_bPt (n : ℕ) : counterF1 (bPt n) = dPt (n + 1) := by
  simp [counterF1, encode_bPt]
@[simp] theorem counterF1_yStar : counterF1 yStar = yStar := by simp [counterF1, encode_yStar]
@[simp] theorem counterF1_dPt (n : ℕ) : counterF1 (dPt n) = bPt (n + 1) := by
  simp [counterF1, encode_dPt]
@[simp] theorem counterF1_zStar : counterF1 zStar = zStar := by simp [counterF1, encode_zStar]

@[simp, grind =]
theorem counterF2_apply (p : CounterSpace × CounterSpace) :
    counterF2 p = counterF1 p.1 :=
  rfl

@[simp, grind =]
theorem counterF4_apply (p : CounterSpace × CounterSpace × CounterSpace × CounterSpace) :
    counterF4 p = counterF1 p.1 :=
  rfl

private theorem pow_ten_gap {m n : ℕ} (hmn : m ≠ n) :
    (1 / 10 : ℝ) ^ (n + 2) < |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  have hp := pow_ten_pos n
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

private theorem dist_aPt_aPt (m n : ℕ) :
    dist (aPt m) (aPt n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  change dist (aPtVec m) (aPtVec n) = _
  rw [Prod.dist_eq, aPtVec, aPtVec, Real.dist_eq, Real.dist_eq]
  simp only [sub_self, abs_zero]
  rw [show 2 - (1 / 10 : ℝ) ^ (m + 1) - (2 - (1 / 10 : ℝ) ^ (n + 1)) =
      -((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by ring,
    abs_neg, max_eq_left (abs_nonneg _)]

private theorem dist_bPt_bPt (m n : ℕ) :
    dist (bPt m) (bPt n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  change dist (bPtVec m) (bPtVec n) = _
  rw [Prod.dist_eq, bPtVec, bPtVec, Real.dist_eq, Real.dist_eq]
  rw [show -(1 / 10 : ℝ) ^ (m + 1) - -(1 / 10 : ℝ) ^ (n + 1) =
      -((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by ring,
    show 2 + (1 / 10 : ℝ) ^ (m + 1) - (2 + (1 / 10 : ℝ) ^ (n + 1)) =
      (1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1) by ring, abs_neg, max_self]

private theorem dist_dPt_dPt (m n : ℕ) :
    dist (dPt m) (dPt n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  change dist (dPtVec m) (dPtVec n) = _
  rw [Prod.dist_eq, dPtVec, dPtVec, Real.dist_eq, Real.dist_eq]
  rw [show 3 - (1 / 10 : ℝ) ^ (m + 1) - (3 - (1 / 10 : ℝ) ^ (n + 1)) =
      -((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by ring,
    show -2 + (1 / 10 : ℝ) ^ (m + 1) - (-2 + (1 / 10 : ℝ) ^ (n + 1)) =
      (1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1) by ring, abs_neg, max_self]

private theorem dist_aPt_xStar (n : ℕ) : dist (aPt n) xStar = (1 / 10 : ℝ) ^ (n + 1) := by
  change dist (aPtVec n) xStarVec = _
  rw [Prod.dist_eq, aPtVec, xStarVec, Real.dist_eq, Real.dist_eq]
  simp only [sub_self, abs_zero]
  rw [show 2 - (1 / 10 : ℝ) ^ (n + 1) - 2 = -((1 / 10 : ℝ) ^ (n + 1)) by ring,
    abs_neg, abs_of_pos (pow_ten_pos n), max_eq_left (pow_ten_pos n).le]

private theorem dist_bPt_yStar (n : ℕ) : dist (bPt n) yStar = (1 / 10 : ℝ) ^ (n + 1) := by
  change dist (bPtVec n) yStarVec = _
  rw [Prod.dist_eq, bPtVec, yStarVec, Real.dist_eq, Real.dist_eq]
  rw [show -(1 / 10 : ℝ) ^ (n + 1) - 0 = -((1 / 10 : ℝ) ^ (n + 1)) by ring,
    show 2 + (1 / 10 : ℝ) ^ (n + 1) - 2 = (1 / 10 : ℝ) ^ (n + 1) by ring,
    abs_neg, abs_of_pos (pow_ten_pos n), max_self]

private theorem dist_dPt_zStar (n : ℕ) : dist (dPt n) zStar = (1 / 10 : ℝ) ^ (n + 1) := by
  change dist (dPtVec n) zStarVec = _
  rw [Prod.dist_eq, dPtVec, zStarVec, Real.dist_eq, Real.dist_eq]
  rw [show 3 - (1 / 10 : ℝ) ^ (n + 1) - 3 = -((1 / 10 : ℝ) ^ (n + 1)) by ring,
    show -2 + (1 / 10 : ℝ) ^ (n + 1) - (-2) = (1 / 10 : ℝ) ^ (n + 1) by ring,
    abs_neg, abs_of_pos (pow_ten_pos n), max_self]

private theorem abs_snd_sub_lt {x y : CounterSpace} {r : ℝ} (h : dist x y < r) :
    |(x : ℝ × ℝ).2 - (y : ℝ × ℝ).2| < r := by
  simpa only [Real.dist_eq] using
    (le_max_right (dist (x : ℝ × ℝ).1 (y : ℝ × ℝ).1) (dist (x : ℝ × ℝ).2 (y : ℝ × ℝ).2)).trans_lt h

private theorem eq_of_dist_lt_cPt (n : ℕ) {y : CounterSpace} (hy : dist y (cPt n) < 1) :
    y = cPt n := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt hy)
  obtain ⟨m, rfl⟩ := branch_C_of_snd y (by linarith [snd_bounds_c n])
  by_cases hmn : m = n
  · simp only [hmn]
  · exfalso
    have h1 : (1 : ℝ) ≤ dist (cPt m) (cPt n) := by
      change (1 : ℝ) ≤ dist (cPtVec m) (cPtVec n)
      rw [dist_cPtVec_eq, ← Real.dist_eq, Nat.dist_cast_real]
      exact Nat.pairwise_one_le_dist hmn
    linarith

private theorem pow_ten_add_two_le (n : ℕ) : (1 / 10 : ℝ) ^ (n + 2) ≤ 1 / 100 := by
  simpa only [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num] using
    pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1) (by omega)

private theorem pow_ten_add_two_le_succ (n : ℕ) :
    (1 / 10 : ℝ) ^ (n + 2) ≤ (1 / 10 : ℝ) ^ (n + 1) :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)

private theorem eq_of_dist_lt_aPt (n : ℕ) {y : CounterSpace}
    (hy : dist y (aPt n) < (1 / 10 : ℝ) ^ (n + 2)) : y = aPt n := by
  have hy2 := abs_lt.mp
    (abs_snd_sub_lt (hy.trans_le ((pow_ten_add_two_le n).trans (by norm_num : (1 / 100 : ℝ) ≤ 1))))
  rcases branch_A_of_snd y (by linarith [snd_bounds_a n]) (by linarith [snd_bounds_a n]) with
    ⟨m, rfl⟩ | rfl
  · by_cases hmn : m = n
    · simp only [hmn]
    · exfalso; rw [dist_aPt_aPt] at hy; exact (pow_ten_gap hmn).not_gt hy
  · exfalso; rw [dist_comm, dist_aPt_xStar] at hy; linarith [pow_ten_add_two_le_succ n]

private theorem eq_of_dist_lt_bPt (n : ℕ) {y : CounterSpace}
    (hy : dist y (bPt n) < (1 / 10 : ℝ) ^ (n + 2)) : y = bPt n := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt (hy.trans_le (pow_ten_add_two_le n)))
  rcases branch_B_of_snd y (by linarith [snd_bounds_b n]) with ⟨m, rfl⟩ | rfl
  · by_cases hmn : m = n
    · simp only [hmn]
    · exfalso; rw [dist_bPt_bPt] at hy; exact (pow_ten_gap hmn).not_gt hy
  · exfalso; rw [dist_comm, dist_bPt_yStar] at hy; linarith [pow_ten_add_two_le_succ n]

private theorem eq_of_dist_lt_dPt (n : ℕ) {y : CounterSpace}
    (hy : dist y (dPt n) < (1 / 10 : ℝ) ^ (n + 2)) : y = dPt n := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt (hy.trans_le (pow_ten_add_two_le n)))
  rcases branch_D_of_snd y (by linarith [snd_bounds_d n]) (by linarith [snd_bounds_d n]) with
    ⟨m, rfl⟩ | rfl
  · by_cases hmn : m = n
    · simp only [hmn]
    · exfalso; rw [dist_dPt_dPt] at hy; exact (pow_ten_gap hmn).not_gt hy
  · exfalso; rw [dist_comm, dist_dPt_zStar] at hy; linarith [pow_ten_add_two_le_succ n]

private theorem dist_counterG_eq_near_xStar {y : CounterSpace} (hy : dist y xStar < 1) :
    dist (counterG y) (counterG xStar) = dist y xStar := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt hy)
  rcases branch_A_of_snd y (by linarith [snd_bounds_xStar]) (by linarith [snd_bounds_xStar]) with
    ⟨m, rfl⟩ | rfl
  · rw [counterG_aPt, counterG_xStar, dist_bPt_yStar, dist_aPt_xStar]
  · simp only [dist_self]

private theorem dist_counterG_eq_near_yStar {y : CounterSpace} (hy : dist y yStar < 1) :
    dist (counterG y) (counterG yStar) = dist y yStar := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt hy)
  rcases branch_B_of_snd y (by linarith [snd_bounds_yStar]) with ⟨m, rfl⟩ | rfl
  · rw [counterG_bPt, counterG_yStar, dist_dPt_zStar, dist_bPt_yStar]
  · simp only [dist_self]

private theorem dist_counterG_eq_near_zStar {y : CounterSpace} (hy : dist y zStar < 1) :
    dist (counterG y) (counterG zStar) = dist y zStar := by
  have hy2 := abs_lt.mp (abs_snd_sub_lt hy)
  rcases branch_D_of_snd y (by linarith [snd_bounds_zStar]) (by linarith [snd_bounds_zStar]) with
    ⟨m, rfl⟩ | rfl
  · rw [counterG_dPt, counterG_zStar, dist_bPt_yStar, dist_dPt_zStar]
  · simp only [dist_self]

/-- `counterG` is continuous on `CounterSpace` (hence sequentially continuous). -/
theorem counterG_continuous : Continuous counterG := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · exact ⟨1, zero_lt_one, fun {y} hy ↦ by rw [eq_of_dist_lt_cPt n hy, dist_self]; exact hε⟩
  · exact ⟨(1 / 10 : ℝ) ^ (n + 2), by positivity, fun {y} hy ↦ by
      rw [eq_of_dist_lt_aPt n hy, dist_self]; exact hε⟩
  · exact ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ by
      rw [dist_counterG_eq_near_xStar (hy.trans_le (min_le_right _ _))]
      exact hy.trans_le (min_le_left _ _)⟩
  · exact ⟨(1 / 10 : ℝ) ^ (n + 2), by positivity, fun {y} hy ↦ by
      rw [eq_of_dist_lt_bPt n hy, dist_self]; exact hε⟩
  · exact ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ by
      rw [dist_counterG_eq_near_yStar (hy.trans_le (min_le_right _ _))]
      exact hy.trans_le (min_le_left _ _)⟩
  · exact ⟨(1 / 10 : ℝ) ^ (n + 2), by positivity, fun {y} hy ↦ by
      rw [eq_of_dist_lt_dPt n hy, dist_self]; exact hε⟩
  · exact ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ by
      rw [dist_counterG_eq_near_zStar (hy.trans_le (min_le_right _ _))]
      exact hy.trans_le (min_le_left _ _)⟩

/-- `counterG` is not monotone on `CounterSpace`, because `aPt 0 ≤ xStar` whereas
`counterG (aPt 0) = bPt 0 ≰ yStar = counterG xStar`. -/
theorem not_monotone_counterG : ¬ Monotone counterG := by
  intro hmono
  have hgle := hmono (show aPt 0 ≤ xStar by
    change aPtVec 0 ≤ xStarVec; constructor <;> norm_num [aPtVec, xStarVec])
  rw [counterG_aPt, counterG_xStar] at hgle
  have h2 : (bPt 0 : ℝ × ℝ).2 ≤ (yStar : ℝ × ℝ).2 := hgle.2
  norm_num [bPtVec, yStarVec] at h2

end CounterMapsAndProperties

section OrderAndContractionLemmas

private theorem aPt_le_aPt_iff {m n : ℕ} : aPt m ≤ aPt n ↔ m ≤ n := by
  change aPtVec m ≤ aPtVec n ↔ m ≤ n
  simp only [Prod.le_def, aPtVec, le_refl, and_true, sub_le_sub_iff_left]
  refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)⟩
  by_contra hlt; exact absurd h (not_le_of_gt (pow_ten_strictAnti (Nat.lt_of_not_ge hlt)))

private theorem eq_of_b_le {u v : CounterSpace}
    (hu : (∃ n, u = bPt n) ∨ u = yStar) (huv : u ≤ v) : u = v := by
  have hv2 : 1 < (v : ℝ × ℝ).2 := lt_of_lt_of_le (by
    rcases hu with ⟨n, rfl⟩ | rfl
    · linarith [snd_bounds_b n]
    · linarith [snd_bounds_yStar]) huv.2
  rcases branch_B_of_snd v hv2 with ⟨m, rfl⟩ | rfl
  · rcases hu with ⟨n, rfl⟩ | rfl
    · have h1 : (bPtVec n).1 ≤ (bPtVec m).1 := huv.1
      have h2 : (bPtVec n).2 ≤ (bPtVec m).2 := huv.2
      simp only [bPtVec] at h1 h2
      rw [pow_ten_inj (show (1 / 10 : ℝ) ^ (m + 1) = (1 / 10 : ℝ) ^ (n + 1) by linarith)]
    · exfalso; have h1 : (yStarVec).1 ≤ (bPtVec m).1 := huv.1
      simp only [yStarVec, bPtVec] at h1; linarith [pow_ten_pos m]
  · rcases hu with ⟨n, rfl⟩ | rfl
    · exfalso; have h2 : (bPtVec n).2 ≤ (yStarVec).2 := huv.2
      simp only [bPtVec, yStarVec] at h2; linarith [pow_ten_pos n]
    · rfl

private theorem counterSpace_fst_le_two_of_snd_gt_neg_one {x : CounterSpace}
    (h : -1 ≤ (x : ℝ × ℝ).2) : (x : ℝ × ℝ).1 ≤ 2 := by
  rcases counterSpace_cases x with ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | ⟨m, rfl⟩ | rfl | ⟨m, rfl⟩ | rfl
  · exfalso; linarith [snd_bounds_c m]
  · simp only [aPt_val, aPtVec]; linarith [pow_ten_pos m]
  · norm_num [xStarVec]
  · simp only [bPt_val, bPtVec]; linarith [pow_ten_pos m]
  · norm_num [yStarVec]
  · exfalso; linarith [snd_bounds_d m]
  · exfalso; linarith [snd_bounds_zStar]

private theorem eq_of_d_le {u v : CounterSpace}
    (hu : (∃ n, u = dPt n) ∨ u = zStar) (huv : u ≤ v) : u = v := by
  have hv1 : (2.9 : ℝ) ≤ (v : ℝ × ℝ).1 := le_trans (by
    rcases hu with ⟨n, rfl⟩ | rfl
    · simp only [dPt_val, dPtVec]; linarith [pow_ten_le_tenth n]
    · norm_num [zStarVec]) huv.1
  have hv2 : (-2 : ℝ) ≤ (v : ℝ × ℝ).2 := le_trans (by
    rcases hu with ⟨n, rfl⟩ | rfl
    · exact (snd_bounds_d n).1.le
    · norm_num [zStarVec]) huv.2
  have hv_lt : (v : ℝ × ℝ).2 < -1 := by
    by_contra hge
    linarith [counterSpace_fst_le_two_of_snd_gt_neg_one (by linarith : -1 ≤ (v : ℝ × ℝ).2)]
  rcases branch_D_of_snd v (by linarith) hv_lt with ⟨m, rfl⟩ | rfl
  · rcases hu with ⟨n, rfl⟩ | rfl
    · have h1 : (dPtVec n).1 ≤ (dPtVec m).1 := huv.1
      have h2 : (dPtVec n).2 ≤ (dPtVec m).2 := huv.2
      simp only [dPtVec] at h1 h2
      rw [pow_ten_inj (show (1 / 10 : ℝ) ^ (m + 1) = (1 / 10 : ℝ) ^ (n + 1) by linarith)]
    · exfalso; have h1 : (zStarVec).1 ≤ (dPtVec m).1 := huv.1
      simp only [zStarVec, dPtVec] at h1; linarith [pow_ten_pos m]
  · rcases hu with ⟨n, rfl⟩ | rfl
    · exfalso; have h2 : (dPtVec n).2 ≤ (zStarVec).2 := huv.2
      simp only [dPtVec, zStarVec] at h2; linarith [pow_ten_pos n]
    · rfl

private theorem le_of_counterG_le {u v : CounterSpace} (h : counterG u ≤ counterG v) :
    (∃ n m, u = cPt n ∧ v = cPt m ∧ n ≤ m) ∨ counterG u = counterG v := by
  rcases counterSpace_cases u with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · left; rw [counterG_cPt] at h
    have hv1 : (1.5 : ℝ) < (counterG v : ℝ × ℝ).1 :=
      lt_of_lt_of_le (by simp only [aPt_val, aPtVec]; linarith [pow_ten_le_tenth n]) h.1
    have hv2 : (-1 : ℝ) < (counterG v : ℝ × ℝ).2 := by
      have ha2 : (aPt n : ℝ × ℝ).2 = 0 := snd_bounds_a n; linarith [h.2]
    rcases counterSpace_cases v with ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | ⟨m, rfl⟩ | rfl | ⟨m, rfl⟩ | rfl
    · rw [counterG_cPt] at h; exact ⟨n, m, rfl, rfl, aPt_le_aPt_iff.mp h⟩
    · exfalso; rw [counterG_aPt] at hv1
      simp only [bPt_val, bPtVec] at hv1; linarith [pow_ten_pos m]
    · exfalso; rw [counterG_xStar] at hv1; norm_num [yStarVec] at hv1
    · exfalso; rw [counterG_bPt] at hv2; linarith [snd_bounds_d m]
    · exfalso; rw [counterG_yStar] at hv2; linarith [snd_bounds_zStar]
    · exfalso; rw [counterG_dPt] at hv1
      simp only [bPt_val, bPtVec] at hv1; linarith [pow_ten_pos m]
    · exfalso; rw [counterG_zStar] at hv1; norm_num [yStarVec] at hv1
  · right; exact eq_of_b_le (Or.inl ⟨n, by simp⟩) h
  · right; exact eq_of_b_le (Or.inr (by simp)) h
  · right; exact eq_of_d_le (Or.inl ⟨n, by simp⟩) h
  · right; exact eq_of_d_le (Or.inr (by simp)) h
  · right; exact eq_of_b_le (Or.inl ⟨n, by simp⟩) h
  · right; exact eq_of_b_le (Or.inr (by simp)) h

private noncomputable def counterShift (y : CounterSpace) : CounterSpace :=
  match encodeCounter y with
  | .c n => aPt (n + 1) | .a n => aPt (n + 1) | .xStar => xStar
  | .b n => bPt (n + 1) | .yStar => zStar | .d n => dPt (n + 1) | .zStar => yStar

private theorem counterF1_eq_counterShift_comp (u : CounterSpace) :
    counterF1 u = counterShift (counterG u) := by
  rcases counterSpace_cases u with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl <;>
    simp [counterShift, encode_aPt, encode_bPt, encode_yStar, encode_dPt, encode_zStar]

private theorem counterF1_eq_of_counterG_eq {u v : CounterSpace}
    (h : counterG u = counterG v) : counterF1 u = counterF1 v := by
  rw [counterF1_eq_counterShift_comp, counterF1_eq_counterShift_comp, h]

private theorem counterF1_le_of_counterG_le {u v : CounterSpace}
    (h : counterG u ≤ counterG v) : counterF1 u ≤ counterF1 v := by
  rcases le_of_counterG_le h with ⟨n, m, rfl, rfl, hnm⟩ | heq
  · rw [counterF1_cPt, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (Nat.add_le_add_right hnm 1)
  · rw [counterF1_eq_of_counterG_eq heq]

private theorem dist_counterF1_le_of_counterG_le_g {u v : CounterSpace}
    (h : counterG u ≤ counterG v) :
    dist (counterF1 u) (counterF1 v) ≤ (1 / 8 : ℝ) * dist (counterG u) (counterG v) := by
  rcases le_of_counterG_le h with ⟨n, m, rfl, rfl, _⟩ | heq
  · rw [counterF1_cPt, counterF1_cPt, counterG_cPt, counterG_cPt, dist_aPt_aPt, dist_aPt_aPt,
      show (1 / 10 : ℝ) ^ (n + 1 + 1) - (1 / 10 : ℝ) ^ (m + 1 + 1) =
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ (m + 1)) by
        rw [pow_succ', pow_succ']; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [abs_nonneg ((1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ (m + 1))]
  · rw [counterF1_eq_of_counterG_eq heq, dist_self]; positivity

private theorem dist_counterF1_le_of_counterG_le_x {u v : CounterSpace}
    (h : counterG u ≤ counterG v) :
    dist (counterF1 u) (counterF1 v) ≤ (1 / 8 : ℝ) * dist u v := by
  rcases le_of_counterG_le h with ⟨n, m, rfl, rfl, _⟩ | heq
  · by_cases hmn : n = m
    · subst hmn; simp
    · rw [counterF1_cPt, counterF1_cPt, dist_aPt_aPt]
      have h1 : (1 / 10 : ℝ) ^ (n + 1 + 1) ≤ 1 / 100 := pow_ten_add_two_le n
      have h2 : (1 / 10 : ℝ) ^ (m + 1 + 1) ≤ 1 / 100 := pow_ten_add_two_le m
      have hp1 : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1 + 1) := by positivity
      have hp2 : (0 : ℝ) < (1 / 10 : ℝ) ^ (m + 1 + 1) := by positivity
      have hbd : |(1 / 10 : ℝ) ^ (n + 1 + 1) - (1 / 10 : ℝ) ^ (m + 1 + 1)| ≤ 1 / 100 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hdc : (1 : ℝ) ≤ dist (cPt n) (cPt m) := by
        change (1 : ℝ) ≤ dist (cPtVec n) (cPtVec m)
        rw [dist_cPtVec_eq, ← Real.dist_eq, Nat.dist_cast_real]
        exact Nat.pairwise_one_le_dist hmn
      linarith
  · rw [counterF1_eq_of_counterG_eq heq, dist_self]; positivity

private theorem counterG_commutes_counterF1 (x : CounterSpace) :
    counterG (counterF1 x) = counterF1 (counterG x) := by
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl <;>
    simp

private theorem range_counterF1_subset_range_counterG : range counterF1 ⊆ range counterG := by
  rintro _ ⟨x, rfl⟩
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · exact ⟨cPt (n + 1), by simp⟩
  · exact ⟨aPt (n + 1), by simp⟩
  · exact ⟨yStar, by simp⟩
  · exact ⟨bPt (n + 1), by simp⟩
  · exact ⟨xStar, by simp⟩
  · exact ⟨dPt (n + 1), by simp⟩
  · exact ⟨yStar, by simp⟩

private theorem counterF1_ne_counterG (x : CounterSpace) : counterF1 x ≠ counterG x := by
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · exact fun h ↦ absurd (aPt_inj (by simpa only [counterF1_cPt, counterG_cPt] using h))
      (Nat.succ_ne_self n)
  · exact fun h ↦ absurd (bPt_inj (by simpa only [counterF1_aPt, counterG_aPt] using h))
      (Nat.succ_ne_self n)
  · intro h; simp only [counterF1_xStar, counterG_xStar] at h
    exact snd_ne_imp (by linarith [snd_bounds_zStar, snd_bounds_yStar]) h
  · exact fun h ↦ absurd (dPt_inj (by simpa only [counterF1_bPt, counterG_bPt] using h))
      (Nat.succ_ne_self n)
  · intro h; simp only [counterF1_yStar, counterG_yStar] at h
    exact snd_ne_imp (by linarith [snd_bounds_yStar, snd_bounds_zStar]) h
  · exact fun h ↦ absurd (bPt_inj (by simpa only [counterF1_dPt, counterG_dPt] using h))
      (Nat.succ_ne_self n)
  · intro h; simp only [counterF1_zStar, counterG_zStar] at h
    exact snd_ne_imp (by linarith [snd_bounds_zStar, snd_bounds_yStar]) h

end OrderAndContractionLemmas

section CounterexampleTheorems

/-- Counterexample showing that the literal order-regular branch of the coupled coincidence
theorem (with `g y₀ ≤ F (y₀, x₀)` and without `Monotone g`) fails: `(CounterSpace, counterG,
counterF2, 1 / 2)` satisfies all hypotheses of that branch (including `SeqContinuous counterG`,
`IsCoupledOrderRegular CounterSpace`, `IsCoupledMixedGMonotone`, `Set.range ⊆ Set.range`,
`CoupledCommutes`, contraction with `k = 1 / 2`, and seeding via `(cPt 0, cPt 2)`), yet `counterG`
and `counterF2` have no coupled coincidence point. -/
theorem counterexample_thm_cor_LC21_without_monotone_g :
    IsCoupledMixedGMonotone counterG counterF2 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ ⦃x y u v : CounterSpace⦄, counterG x ≤ counterG u → counterG v ≤ counterG y →
        dist (counterF2 (x, y)) (counterF2 (u, v)) ≤
          (1 / 2 : ℝ) / 2 *
            ((dist (counterG x) (counterG u) + dist (counterG y) (counterG v)) / 2)) ∧
      range counterF2 ⊆ range counterG ∧
      SeqContinuous counterG ∧
      CoupledCommutes counterG counterF2 ∧
      CoupledMixedMonotone.IsCoupledOrderRegular CounterSpace ∧
      (∃ x₀ y₀ : CounterSpace,
        counterG x₀ ≤ counterF2 (x₀, y₀) ∧ counterG y₀ ≤ counterF2 (y₀, x₀)) ∧
      ¬ ∃ p : CounterSpace × CounterSpace,
        IsCoupledCoincidencePoint counterG counterF2 p := by
  refine ⟨⟨fun _ _ _ h ↦ counterF1_le_of_counterG_le h, fun _ _ _ _ ↦ le_rfl⟩,
    by norm_num, by norm_num, ?_, ?_, fun _ _ hx ↦ (counterG_continuous.tendsto _).comp hx,
    fun _ _ ↦ counterG_commutes_counterF1 _,
    CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular CounterSpace,
    ⟨cPt 0, cPt 2, ?_, ?_⟩, fun ⟨⟨x, _⟩, hp⟩ ↦ counterF1_ne_counterG x hp.1⟩
  · intro x y u v hxu _
    rw [counterF2_apply, counterF2_apply]
    have h1 := dist_counterF1_le_of_counterG_le_g hxu
    have hd : 0 ≤ dist (counterG y) (counterG v) := dist_nonneg
    linarith
  · rintro _ ⟨⟨x, _⟩, rfl⟩; exact range_counterF1_subset_range_counterG ⟨x, rfl⟩
  all_goals rw [counterG_cPt, counterF2_apply, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (by omega)

/-- Counterexample showing that the order-regular branch of the main quartet theorem fails when
`Monotone g` is omitted: `(CounterSpace, counterG, counterF4, fun t ↦ t / 2)` satisfies
`Continuous counterG`, `IsQuartetPhi`, `IsQuartetMixedGMonotone`, both the literal contraction
without `g` on the right-hand side and the `g`-right-hand-side contraction, seeding via
`(cPt 0, cPt 2, cPt 0, cPt 2)`, `Set.range counterF4 ⊆ Set.range counterG`, `QuartetCommutes`, and
`IsCoupledOrderRegular CounterSpace`, yet admits neither a 2-by-2 swap nor a cyclic quartet
coincidence point. -/
theorem counterexample_main_without_monotone_g :
    Continuous counterG ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedGMonotone counterG counterF4 ∧
      (∀ ⦃x y z w u v r t : CounterSpace⦄,
        counterG x ≤ counterG u → counterG v ≤ counterG y →
        counterG z ≤ counterG r → counterG t ≤ counterG w →
        dist (counterF4 (x, y, z, w)) (counterF4 (u, v, r, t)) ≤
          ((dist x u + dist y v + dist z r + dist w t) / 4) / 2) ∧
      (∀ ⦃x y z w u v r t : CounterSpace⦄,
        counterG x ≤ counterG u → counterG v ≤ counterG y →
        counterG z ≤ counterG r → counterG t ≤ counterG w →
        dist (counterF4 (x, y, z, w)) (counterF4 (u, v, r, t)) ≤
          ((dist (counterG x) (counterG u) + dist (counterG y) (counterG v) +
            dist (counterG z) (counterG r) + dist (counterG t) (counterG w)) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : CounterSpace,
        counterG x₀ ≤ counterF4 (x₀, y₀, z₀, w₀) ∧
        counterF4 (x₀, w₀, z₀, y₀) ≤ counterG y₀ ∧
        counterG z₀ ≤ counterF4 (z₀, y₀, x₀, w₀) ∧
        counterF4 (z₀, w₀, x₀, y₀) ≤ counterG w₀) ∧
      range counterF4 ⊆ range counterG ∧
      QuartetCommutes counterG counterF4 ∧
      CoupledMixedMonotone.IsCoupledOrderRegular CounterSpace ∧
      (¬ ∃ p : CounterSpace × CounterSpace × CounterSpace × CounterSpace,
        IsQuartetCoincidencePoint counterG counterF4 p) ∧
      ¬ ∃ p : CounterSpace × CounterSpace × CounterSpace × CounterSpace,
        IsCyclicQuartetCoincidencePoint counterG counterF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨counterG_continuous, hphi,
    ⟨fun _ _ _ _ _ h ↦ counterF1_le_of_counterG_le h, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩,
    ?_, ?_, ⟨cPt 0, cPt 2, cPt 0, cPt 2, ?_, ?_, ?_, ?_⟩, ?_,
    fun _ _ _ _ ↦ counterG_commutes_counterF1 _,
    CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular CounterSpace,
    fun ⟨⟨x, _⟩, hp⟩ ↦ counterF1_ne_counterG x hp.1,
    fun ⟨⟨x, _⟩, hp⟩ ↦ counterF1_ne_counterG x hp.1⟩
  · intro x y z w u v r t hxu _ _ _
    rw [counterF4_apply, counterF4_apply]
    linarith [dist_counterF1_le_of_counterG_le_x hxu,
      dist_nonneg (x := y) (y := v), dist_nonneg (x := z) (y := r), dist_nonneg (x := w) (y := t)]
  · intro x y z w u v r t hxu _ _ _
    rw [counterF4_apply, counterF4_apply]
    linarith [dist_counterF1_le_of_counterG_le_g hxu,
      dist_nonneg (x := counterG y) (y := counterG v),
      dist_nonneg (x := counterG z) (y := counterG r),
      dist_nonneg (x := counterG t) (y := counterG w)]
  · rw [counterG_cPt, counterF4_apply, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (by omega)
  · rw [counterG_cPt, counterF4_apply, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (by omega)
  · rw [counterG_cPt, counterF4_apply, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (by omega)
  · rw [counterG_cPt, counterF4_apply, counterF1_cPt]; exact aPt_le_aPt_iff.mpr (by omega)
  · rintro _ ⟨⟨x, _⟩, rfl⟩; exact range_counterF1_subset_range_counterG ⟨x, rfl⟩

/-- Literal condition `(i)` of class `Φ` (`φ t < t` for all `t ≥ 0`) cannot be satisfied by any
mapping `φ : [0, ∞) → [0, ∞)` because at `t = 0` it requires `0 ≤ φ 0 < 0`. -/
theorem not_exists_literal_phi_of_nonneg :
    ¬ ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ ∀ t ≥ 0, φ t < t := by
  rintro ⟨φ, hmaps, hlt⟩
  have h0 : 0 ≤ φ 0 := hmaps (mem_Ici.mpr le_rfl)
  have hlt0 : φ 0 < 0 := hlt 0 le_rfl
  linarith

end CounterexampleTheorems

section SymmetricCounterSpace

private def reflShift (p : ℝ × ℝ) : ℝ × ℝ := (-100 - p.1, 100 - p.2)

private theorem reflShift_involutive : Function.Involutive reflShift := fun p ↦ by
  ext <;> simp only [reflShift] <;> ring

private theorem dist_reflShift (p q : ℝ × ℝ) : dist (reflShift p) (reflShift q) = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq, reflShift, reflShift, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, Real.dist_eq,
    show -100 - p.1 - (-100 - q.1) = -(p.1 - q.1) by ring,
    show 100 - p.2 - (100 - q.2) = -(p.2 - q.2) by ring, abs_neg, abs_neg]

private theorem reflShift_le_iff {p q : ℝ × ℝ} : reflShift p ≤ reflShift q ↔ q ≤ p := by
  constructor <;> rintro ⟨h1, h2⟩ <;> dsimp [reflShift] at * <;> exact ⟨by linarith, by linarith⟩

/-- Symmetric closed subset `CounterSet ∪ reflShift '' CounterSet` of `ℝ × ℝ`, showing that the
Lakshmikantham–Ćirić order-regular coupled coincidence theorem (with `F (y₀, x₀) ≤ g y₀`) still
fails when `Monotone g` is omitted. -/
noncomputable def SymCounterSet : Set (ℝ × ℝ) := CounterSet ∪ reflShift '' CounterSet

/-- Induced metric-poset subtype corresponding to `SymCounterSet`. -/
abbrev SymCounterSpace : Type := SymCounterSet

/-- `SymCounterSet` is closed in `ℝ × ℝ`, hence `SymCounterSpace` is a complete metric space. -/
theorem isClosed_symCounterSet : IsClosed SymCounterSet := by
  rw [SymCounterSet, Set.image_eq_preimage_of_inverse reflShift_involutive reflShift_involutive]
  exact isClosed_counterSet.union (isClosed_counterSet.preimage
    ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))

/-- Completeness of `SymCounterSpace` induced from closedness of `SymCounterSet` in `ℝ × ℝ`. -/
instance instCompleteSpaceSymCounterSpace : CompleteSpace SymCounterSpace :=
  isClosed_symCounterSet.completeSpace_coe

private theorem counterSpace_bounds (x : CounterSpace) :
    -1 ≤ (x : ℝ × ℝ).1 ∧ (x : ℝ × ℝ).2 ≤ 3 := by
  rcases counterSpace_cases x with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ | rfl
  · simp only [cPt_val, cPtVec]; exact ⟨by linarith, by linarith⟩
  · simp only [aPt_val, aPtVec]; exact ⟨by linarith [pow_ten_le_tenth n], by linarith⟩
  · norm_num [xStarVec]
  · simp only [bPt_val, bPtVec]
    exact ⟨by linarith [pow_ten_le_tenth n], by linarith [pow_ten_le_tenth n]⟩
  · norm_num [yStarVec]
  · simp only [dPt_val, dPtVec]
    exact ⟨by linarith [pow_ten_le_tenth n], by linarith [pow_ten_le_tenth n]⟩
  · norm_num [zStarVec]

private noncomputable def toPos (x : CounterSpace) : SymCounterSpace := ⟨x.1, Or.inl x.2⟩
private noncomputable def toNeg (x : CounterSpace) : SymCounterSpace :=
  ⟨reflShift x.1, Or.inr ⟨x.1, x.2, rfl⟩⟩

private theorem symCases (x : SymCounterSpace) : (∃ a, x = toPos a) ∨ (∃ a, x = toNeg a) := by
  rcases x.2 with hx | ⟨r, hr, hrx⟩
  · exact Or.inl ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  · exact Or.inr ⟨⟨r, hr⟩, Subtype.ext hrx.symm⟩

private theorem pos_neg_sep (a b : CounterSpace) :
    toPos a ≠ toNeg b ∧ ¬ (toPos a ≤ toNeg b) ∧ ¬ (toNeg b ≤ toPos a) ∧
      1 ≤ dist (toPos a) (toNeg b) := by
  have ha := counterSpace_bounds a; have hb := counterSpace_bounds b
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : SymCounterSpace ↦ p.1.2) h
    dsimp [toPos, toNeg, reflShift] at h2; linarith
  · have h1 : (a : ℝ × ℝ).1 ≤ -100 - (b : ℝ × ℝ).1 := h.1; linarith
  · have h2 : 100 - (b : ℝ × ℝ).2 ≤ (a : ℝ × ℝ).2 := h.2; linarith
  · have h2 : (94 : ℝ) ≤ |(a : ℝ × ℝ).2 - (100 - (b : ℝ × ℝ).2)| := by
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    exact le_trans (by linarith) (h2.trans <| by
      simpa only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, toPos, toNeg, reflShift] using
        le_max_right (|(a : ℝ × ℝ).1 - (-100 - (b : ℝ × ℝ).1)|)
          (|(a : ℝ × ℝ).2 - (100 - (b : ℝ × ℝ).2)|))

private noncomputable def symLift (h : CounterSpace → CounterSpace)
    (x : SymCounterSpace) : SymCounterSpace := by
  classical
  exact if hx : x.1 ∈ CounterSet then toPos (h ⟨x.1, hx⟩)
  else toNeg (h ⟨reflShift x.1, by
    rcases x.2 with hx' | ⟨r, hr, hrx⟩
    · exact False.elim (hx hx')
    · rw [← hrx, reflShift_involutive]; exact hr⟩)

@[simp] private theorem symLift_pos (h : CounterSpace → CounterSpace) (a : CounterSpace) :
    symLift h (toPos a) = toPos (h a) := by
  classical simp only [symLift, toPos, a.2, ↓reduceDIte]

@[simp] private theorem symLift_neg (h : CounterSpace → CounterSpace) (a : CounterSpace) :
    symLift h (toNeg a) = toNeg (h a) := by
  classical
  have hnot : (toNeg a : ℝ × ℝ) ∉ CounterSet :=
    fun hb ↦ (pos_neg_sep ⟨reflShift a.1, hb⟩ a).1 (Subtype.ext rfl)
  simp only [symLift, hnot, ↓reduceDIte]
  exact congrArg (fun x ↦ toNeg (h x)) (Subtype.ext (reflShift_involutive a.1))

/-- Continuous non-monotone self-map `symG` on `SymCounterSpace`. -/
noncomputable def symG : SymCounterSpace → SymCounterSpace := symLift counterG
/-- Single-variable shifted map `symF1` on `SymCounterSpace`. -/
noncomputable def symF1 : SymCounterSpace → SymCounterSpace := symLift counterF1
/-- Coupled map `symF2 (x, y) := symF1 x` on `SymCounterSpace × SymCounterSpace`. -/
@[expose] noncomputable def symF2 (p : SymCounterSpace × SymCounterSpace) : SymCounterSpace :=
  symF1 p.1

@[simp] theorem symF2_apply (p : SymCounterSpace × SymCounterSpace) : symF2 p = symF1 p.1 := rfl
private theorem dist_toPos (a b : CounterSpace) : dist (toPos a) (toPos b) = dist a b :=
  rfl

private theorem dist_toNeg (a b : CounterSpace) : dist (toNeg a) (toNeg b) = dist a b :=
  dist_reflShift a.1 b.1

private theorem toPos_le_iff {a b : CounterSpace} : toPos a ≤ toPos b ↔ a ≤ b :=
  Iff.rfl

/-- `symG` is continuous on `SymCounterSpace`. -/
theorem symG_continuous : Continuous symG := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousAt_iff.mp (counterG_continuous.continuousAt (x := a)) ε hε <;>
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun {y} hy ↦ ?_⟩ <;>
    rcases symCases y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [symG, symLift_pos, symLift_pos, dist_toPos]
    exact hball (by rw [← dist_toPos]; exact hy.trans_le (min_le_left _ _))
  · rw [dist_comm] at hy
    exact absurd (hy.trans_le (min_le_right _ _)) (not_lt_of_ge (pos_neg_sep a b).2.2.2)
  · exact absurd (hy.trans_le (min_le_right _ _)) (not_lt_of_ge (pos_neg_sep b a).2.2.2)
  · rw [symG, symLift_neg, symLift_neg, dist_toNeg]
    exact hball (by rw [← dist_toNeg]; exact hy.trans_le (min_le_left _ _))

/-- Counterexample showing that even with the Lakshmikantham–Ćirić seeding inequality
`F (y₀, x₀) ≤ g y₀`, omitting `Monotone g` still falsifies the order-regular coupled
coincidence theorem on `(SymCounterSpace, symG, symF2, 1 / 2)`. -/
theorem counterexample_lakshmikanthamCiric_without_monotone_g :
    IsCoupledMixedGMonotone symG symF2 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ ⦃x y u v : SymCounterSpace⦄, symG x ≤ symG u → symG v ≤ symG y →
        dist (symF2 (x, y)) (symF2 (u, v)) ≤
          (1 / 2 : ℝ) / 2 * ((dist (symG x) (symG u) + dist (symG y) (symG v)) / 2)) ∧
      range symF2 ⊆ range symG ∧ SeqContinuous symG ∧ CoupledCommutes symG symF2 ∧
      CoupledMixedMonotone.IsCoupledOrderRegular SymCounterSpace ∧
      (∃ x₀ y₀ : SymCounterSpace, symG x₀ ≤ symF2 (x₀, y₀) ∧ symF2 (y₀, x₀) ≤ symG y₀) ∧
      ¬ ∃ p : SymCounterSpace × SymCounterSpace, IsCoupledCoincidencePoint symG symF2 p := by
  refine ⟨⟨fun _ {x u} h ↦ ?_, fun _ _ _ _ ↦ le_rfl⟩, by norm_num, by norm_num, ?_, ?_,
    fun _ _ hx ↦ (symG_continuous.tendsto _).comp hx, fun x _ ↦ ?_,
    CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular SymCounterSpace,
    ⟨toPos (cPt 0), toNeg (cPt 0), ?_, ?_⟩, ?_⟩
  · rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases symCases u with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [symG, symF2_apply, symF1, symLift_pos] at h ⊢
      exact counterF1_le_of_counterG_le (toPos_le_iff.mp h)
    · exact absurd h (by simp only [symG, symLift_pos, symLift_neg]; exact (pos_neg_sep _ _).2.1)
    · exact absurd h (by simp only [symG, symLift_neg, symLift_pos]; exact (pos_neg_sep _ _).2.2.1)
    · simp only [symG, symF2_apply, symF1, symLift_neg] at h ⊢
      exact reflShift_le_iff.mpr (counterF1_le_of_counterG_le (reflShift_le_iff.mp h))
  · intro x y u v hxu _
    have h1 : dist (symF1 x) (symF1 u) ≤ (1 / 8 : ℝ) * dist (symG x) (symG u) := by
      rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases symCases u with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simp only [symF1, symG, symLift_pos] at hxu ⊢
        rw [dist_toPos, dist_toPos]
        exact dist_counterF1_le_of_counterG_le_g (toPos_le_iff.mp hxu)
      · exact absurd hxu
          (by simp only [symG, symLift_pos, symLift_neg]; exact (pos_neg_sep _ _).2.1)
      · exact absurd hxu
          (by simp only [symG, symLift_neg, symLift_pos]; exact (pos_neg_sep _ _).2.2.1)
      · simp only [symF1, symG, symLift_neg] at hxu ⊢
        rw [dist_toNeg, dist_toNeg, dist_comm (counterF1 a), dist_comm (counterG a)]
        exact dist_counterF1_le_of_counterG_le_g (reflShift_le_iff.mp hxu)
    rw [symF2_apply, symF2_apply]; linarith [dist_nonneg (x := symG y) (y := symG v)]
  · rintro _ ⟨⟨x, _⟩, rfl⟩
    rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      obtain ⟨b, hb⟩ := range_counterF1_subset_range_counterG ⟨a, rfl⟩
    · exact ⟨toPos b, by simp only [symG, symF2_apply, symF1, symLift_pos, hb]⟩
    · exact ⟨toNeg b, by simp only [symG, symF2_apply, symF1, symLift_neg, hb]⟩
  · rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      simp only [symG, symF2_apply, symF1, symLift_pos, symLift_neg, counterG_commutes_counterF1]
  · simp only [symG, symF2_apply, symF1, symLift_pos, counterG_cPt, counterF1_cPt]
    exact aPt_le_aPt_iff.mpr (by omega)
  · simp only [symG, symF2_apply, symF1, symLift_neg, counterG_cPt, counterF1_cPt]
    exact reflShift_le_iff.mpr (aPt_le_aPt_iff.mpr (by omega))
  · rintro ⟨⟨x, _⟩, hp⟩
    have h1 := hp.1; rw [symF2_apply] at h1
    rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp only [symF1, symG, symLift_pos] at h1
      exact counterF1_ne_counterG a (Subtype.ext (congrArg (fun p : SymCounterSpace ↦ p.1) h1))
    · simp only [symF1, symG, symLift_neg] at h1
      exact counterF1_ne_counterG a (Subtype.ext
        (reflShift_involutive.injective (congrArg (fun p : SymCounterSpace ↦ p.1) h1)))

/-- Quartet map `symF4 (x, y, z, w) := symF1 x` on `SymCounterSpace^4`. -/
@[expose] noncomputable def symF4
    (p : SymCounterSpace × SymCounterSpace × SymCounterSpace × SymCounterSpace) :
    SymCounterSpace :=
  symF1 p.1

/-- Evaluation formula for `symF4`. -/
@[simp, grind =]
theorem symF4_apply
    (p : SymCounterSpace × SymCounterSpace × SymCounterSpace × SymCounterSpace) :
    symF4 p = symF1 p.1 :=
  rfl

/-- Counterexample showing that even with the repaired cyclic seeding inequalities, the
order-regular quartet coincidence theorem fails when `Monotone g` is omitted:
`(SymCounterSpace, symG, symF4, fun t ↦ t / 2)` satisfies `Continuous symG`, `IsQuartetPhi`,
`IsQuartetMixedGMonotone`, both the literal and `g`-RHS contractions, cyclic seeding,
`range symF4 ⊆ range symG`, `QuartetCommutes`, and `IsCoupledOrderRegular SymCounterSpace`, yet
admits neither a 2-by-2 swap nor a cyclic quartet coincidence point. -/
theorem counterexample_cyclic_main_without_monotone_g :
    Continuous symG ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedGMonotone symG symF4 ∧
      (∀ ⦃x y z w u v r t : SymCounterSpace⦄,
        symG x ≤ symG u → symG v ≤ symG y →
        symG z ≤ symG r → symG t ≤ symG w →
        dist (symF4 (x, y, z, w)) (symF4 (u, v, r, t)) ≤
          ((dist x u + dist y v + dist z r + dist w t) / 4) / 2) ∧
      (∀ ⦃x y z w u v r t : SymCounterSpace⦄,
        symG x ≤ symG u → symG v ≤ symG y →
        symG z ≤ symG r → symG t ≤ symG w →
        dist (symF4 (x, y, z, w)) (symF4 (u, v, r, t)) ≤
          ((dist (symG x) (symG u) + dist (symG y) (symG v) +
            dist (symG z) (symG r) + dist (symG t) (symG w)) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : SymCounterSpace,
        symG x₀ ≤ symF4 (x₀, y₀, z₀, w₀) ∧
        symF4 (y₀, z₀, w₀, x₀) ≤ symG y₀ ∧
        symG z₀ ≤ symF4 (z₀, w₀, x₀, y₀) ∧
        symF4 (w₀, x₀, y₀, z₀) ≤ symG w₀) ∧
      range symF4 ⊆ range symG ∧
      QuartetCommutes symG symF4 ∧
      CoupledMixedMonotone.IsCoupledOrderRegular SymCounterSpace ∧
      (¬ ∃ p : SymCounterSpace × SymCounterSpace × SymCounterSpace × SymCounterSpace,
        IsQuartetCoincidencePoint symG symF4 p) ∧
      ¬ ∃ p : SymCounterSpace × SymCounterSpace × SymCounterSpace × SymCounterSpace,
        IsCyclicQuartetCoincidencePoint symG symF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hmono : IsQuartetMixedGMonotone symG symF4 := by
    refine ⟨fun _ _ _ x u h ↦ ?_, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩
    rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases symCases u with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp only [symG, symF4_apply, symF1, symLift_pos] at h ⊢
      exact counterF1_le_of_counterG_le (toPos_le_iff.mp h)
    · exact absurd h (by simp only [symG, symLift_pos, symLift_neg]; exact (pos_neg_sep _ _).2.1)
    · exact absurd h (by simp only [symG, symLift_neg, symLift_pos]; exact (pos_neg_sep _ _).2.2.1)
    · simp only [symG, symF4_apply, symF1, symLift_neg] at h ⊢
      exact reflShift_le_iff.mpr (counterF1_le_of_counterG_le (reflShift_le_iff.mp h))
  have hnocoin : ∀ x : SymCounterSpace, symF1 x ≠ symG x := by
    intro x h1
    rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp only [symF1, symG, symLift_pos] at h1
      exact counterF1_ne_counterG a (Subtype.ext (congrArg (fun p : SymCounterSpace ↦ p.1) h1))
    · simp only [symF1, symG, symLift_neg] at h1
      exact counterF1_ne_counterG a (Subtype.ext
        (reflShift_involutive.injective (congrArg (fun p : SymCounterSpace ↦ p.1) h1)))
  refine ⟨symG_continuous, hphi, hmono, ?_, ?_,
    ⟨toPos (cPt 0), toNeg (cPt 0), toPos (cPt 0), toNeg (cPt 0), ?_, ?_, ?_, ?_⟩, ?_,
    fun x _ _ _ ↦ ?_,
    CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular SymCounterSpace,
    fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1, fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1⟩
  · intro x y z w u v r t hxu _ _ _
    have h1 : dist (symF1 x) (symF1 u) ≤ (1 / 8 : ℝ) * dist x u := by
      rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases symCases u with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simp only [symF1, symG, symLift_pos] at hxu ⊢
        rw [dist_toPos, dist_toPos]
        exact dist_counterF1_le_of_counterG_le_x (toPos_le_iff.mp hxu)
      · exact absurd hxu
          (by simp only [symG, symLift_pos, symLift_neg]; exact (pos_neg_sep _ _).2.1)
      · exact absurd hxu
          (by simp only [symG, symLift_neg, symLift_pos]; exact (pos_neg_sep _ _).2.2.1)
      · simp only [symF1, symG, symLift_neg] at hxu ⊢
        rw [dist_toNeg, dist_toNeg, dist_comm (counterF1 a), dist_comm a b]
        exact dist_counterF1_le_of_counterG_le_x (reflShift_le_iff.mp hxu)
    rw [symF4_apply, symF4_apply]
    linarith [dist_nonneg (x := y) (y := v), dist_nonneg (x := z) (y := r),
      dist_nonneg (x := w) (y := t)]
  · intro x y z w u v r t hxu _ _ _
    have h1 : dist (symF1 x) (symF1 u) ≤ (1 / 8 : ℝ) * dist (symG x) (symG u) := by
      rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases symCases u with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simp only [symF1, symG, symLift_pos] at hxu ⊢
        rw [dist_toPos, dist_toPos]
        exact dist_counterF1_le_of_counterG_le_g (toPos_le_iff.mp hxu)
      · exact absurd hxu
          (by simp only [symG, symLift_pos, symLift_neg]; exact (pos_neg_sep _ _).2.1)
      · exact absurd hxu
          (by simp only [symG, symLift_neg, symLift_pos]; exact (pos_neg_sep _ _).2.2.1)
      · simp only [symF1, symG, symLift_neg] at hxu ⊢
        rw [dist_toNeg, dist_toNeg, dist_comm (counterF1 a), dist_comm (counterG a)]
        exact dist_counterF1_le_of_counterG_le_g (reflShift_le_iff.mp hxu)
    rw [symF4_apply, symF4_apply]
    linarith [dist_nonneg (x := symG y) (y := symG v), dist_nonneg (x := symG z) (y := symG r),
      dist_nonneg (x := symG t) (y := symG w)]
  · simp only [symG, symF4_apply, symF1, symLift_pos, counterG_cPt, counterF1_cPt]
    exact aPt_le_aPt_iff.mpr (by omega)
  · simp only [symG, symF4_apply, symF1, symLift_neg, counterG_cPt, counterF1_cPt]
    exact reflShift_le_iff.mpr (aPt_le_aPt_iff.mpr (by omega))
  · simp only [symG, symF4_apply, symF1, symLift_pos, counterG_cPt, counterF1_cPt]
    exact aPt_le_aPt_iff.mpr (by omega)
  · simp only [symG, symF4_apply, symF1, symLift_neg, counterG_cPt, counterF1_cPt]
    exact reflShift_le_iff.mpr (aPt_le_aPt_iff.mpr (by omega))
  · rintro _ ⟨⟨x, _⟩, rfl⟩
    rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      obtain ⟨b, hb⟩ := range_counterF1_subset_range_counterG ⟨a, rfl⟩
    · exact ⟨toPos b, by simp only [symG, symF4_apply, symF1, symLift_pos, hb]⟩
    · exact ⟨toNeg b, by simp only [symG, symF4_apply, symF1, symLift_neg, hb]⟩
  · rcases symCases x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      simp only [symG, symF4_apply, symF1, symLift_pos, symLift_neg, counterG_commutes_counterF1]

end SymmetricCounterSpace

end Papers.arxiv_1106_5472
