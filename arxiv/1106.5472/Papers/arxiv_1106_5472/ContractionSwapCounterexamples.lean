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
# Literal-Contraction and Swap-Seeding Counterexamples for `arXiv:1106.5472v1`

Complete metric-poset counterexamples for the remaining compiled-source discrepancies in Erdal
Karapinar, *Quartet fixed point theorems for nonlinear contractions in partially ordered metric
spaces* (`arXiv:1106.5472v1`), formalized under standard Lean axioms:

1. **Omitted `g` on the right-hand side of Eq. (2.6)**:
   `counterexample_main_literal_contraction_without_g_rhs` constructs a closed metric poset
   `LitContrSpace ⊂ ℝ × ℝ × ℝ × ℝ` with continuous monotone `litG`, continuous `litF4`,
   `IsCoupledOrderRegular LitContrSpace`, `IsQuartetMixedGMonotone litG litF4`, range inclusion,
   commutativity, both cyclic and 2-by-2 swap seedings, and the literal contraction Eq. (2.6)
   (without `g` on the right-hand side) for `φ t = t / 2`, yet with neither a 2-by-2 swap nor a
   cyclic quartet coincidence point.
2. **Same-direction coupled seeding and 2-by-2 swap quartet seeding in the order-regular branch
   even for `g = id`**: on the compact zig-zag fence metric poset `ZigZagSpace` (where every
   monotone or antitone sequence is eventually constant, hence `IsCoupledOrderRegular ZigZagSpace`
   holds), `counterexample_thm_cor_LC21_with_monotone_g_same_dir_seed` refutes branch `(b)` of
   Theorem 8 with `g = id` (`Monotone id`, `SeqContinuous id`) under the literal line
   207 seeding `g x₀ ≤ F (x₀, y₀) ∧ g y₀ ≤ F (y₀, x₀)`, and
   `counterexample_main_orderRegular_swap_seed_with_id` refutes branch `(b)` of Theorem 16 with
   `g = id` (`Continuous id`, `Monotone id`) under the 2-by-2 swap seeding Eq. (2.7).

## Main declarations

- `LitContrSet`, `LitContrSpace`, `isClosed_litContrSet`, `litG`, `litF1`, `litF4`,
  `litG_continuous`, `litF4_continuous`, `monotone_litG`,
  `counterexample_main_literal_contraction_without_g_rhs`.
- `ZigZagSet`, `ZigZagSpace`, `isClosed_zigZagSet`, `isCoupledOrderRegular_zigZagSpace`,
  `zigPsi`, `zigZagF2`, `zigZagF4`,
  `counterexample_thm_cor_LC21_with_monotone_g_same_dir_seed`,
  `counterexample_main_orderRegular_swap_seed_with_id`.

## Source correspondence

- `main.tex`: Theorem 8 line 207, Theorem 16 Eq. (2.6) and Eq. (2.7) (lines 371–395).
-/

public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_1106_5472

section LiteralContractionCounterexample

private noncomputable def litPosVec (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (t, (1 / 16 : ℝ) ^ k, (k : ℝ) + 1, -((k : ℝ) + 1))

private noncomputable def litNegVec (k : ℕ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (t, -((1 / 16 : ℝ) ^ k), -((k : ℝ) + 1), (k : ℝ) + 1)

/-- Closed subset of `ℝ × ℝ × ℝ × ℝ` consisting of countable parallel lines indexed by `(k, ±)`
along which `litG` and `litF1` shift `k ↦ k + 1` with parallel vertical offset `±(1 / 16)^k`. -/
noncomputable def LitContrSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | ∃ k : ℕ, p = litPosVec k p.1 ∨ p = litNegVec k p.1}

/-- Induced complete metric-poset subtype corresponding to `LitContrSet`. -/
abbrev LitContrSpace : Type := LitContrSet

private theorem lit_third_gap {p q : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ LitContrSet)
    (hq : q ∈ LitContrSet) (hdist : |p.2.2.1 - q.2.2.1| < 1) :
    p.2.1 = q.2.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 := by
  rcases hp with ⟨k₁, hp₁ | hp₁⟩ <;> rcases hq with ⟨k₂, hq₂ | hq₂⟩
  · have h3p : p.2.2.1 = (k₁ : ℝ) + 1 := congrArg (fun r ↦ r.2.2.1) hp₁
    have h3q : q.2.2.1 = (k₂ : ℝ) + 1 := congrArg (fun r ↦ r.2.2.1) hq₂
    rw [h3p, h3q, show (k₁ : ℝ) + 1 - ((k₂ : ℝ) + 1) = (k₁ : ℝ) - k₂ by ring] at hdist
    have hk : k₁ = k₂ := by
      by_contra hne
      have hge : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
        rw [← Real.dist_eq, Nat.dist_cast_real]
        exact Nat.pairwise_one_le_dist hne
      linarith
    subst hk
    exact ⟨(congrArg (fun r ↦ r.2.1) hp₁).trans (congrArg (fun r ↦ r.2.1) hq₂).symm,
      h3p.trans h3q.symm,
      (congrArg (fun r ↦ r.2.2.2) hp₁).trans (congrArg (fun r ↦ r.2.2.2) hq₂).symm⟩
  · exfalso
    have h3p : p.2.2.1 = (k₁ : ℝ) + 1 := congrArg (fun r ↦ r.2.2.1) hp₁
    have h3q : q.2.2.1 = -((k₂ : ℝ) + 1) := congrArg (fun r ↦ r.2.2.1) hq₂
    rw [h3p, h3q] at hdist
    have hpos1 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
    have hpos2 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
    have hb := abs_lt.mp hdist
    linarith
  · exfalso
    have h3p : p.2.2.1 = -((k₁ : ℝ) + 1) := congrArg (fun r ↦ r.2.2.1) hp₁
    have h3q : q.2.2.1 = (k₂ : ℝ) + 1 := congrArg (fun r ↦ r.2.2.1) hq₂
    rw [h3p, h3q] at hdist
    have hpos1 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
    have hpos2 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
    have hb := abs_lt.mp hdist
    linarith
  · have h3p : p.2.2.1 = -((k₁ : ℝ) + 1) := congrArg (fun r ↦ r.2.2.1) hp₁
    have h3q : q.2.2.1 = -((k₂ : ℝ) + 1) := congrArg (fun r ↦ r.2.2.1) hq₂
    rw [h3p, h3q, show -((k₁ : ℝ) + 1) - -((k₂ : ℝ) + 1) = -((k₁ : ℝ) - k₂) by ring,
      abs_neg] at hdist
    have hk : k₁ = k₂ := by
      by_contra hne
      have hge : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
        rw [← Real.dist_eq, Nat.dist_cast_real]
        exact Nat.pairwise_one_le_dist hne
      linarith
    subst hk
    exact ⟨(congrArg (fun r ↦ r.2.1) hp₁).trans (congrArg (fun r ↦ r.2.1) hq₂).symm,
      h3p.trans h3q.symm,
      (congrArg (fun r ↦ r.2.2.2) hp₁).trans (congrArg (fun r ↦ r.2.2.2) hq₂).symm⟩

private theorem abs_coord_le_dist4 (x y : ℝ × ℝ × ℝ × ℝ) :
    |x.1 - y.1| ≤ dist x y ∧ |x.2.1 - y.2.1| ≤ dist x y ∧
      |x.2.2.1 - y.2.2.1| ≤ dist x y ∧ |x.2.2.2 - y.2.2.2| ≤ dist x y := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- `LitContrSet` is closed in `ℝ × ℝ × ℝ × ℝ`. -/
theorem isClosed_litContrSet : IsClosed LitContrSet := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  obtain ⟨y₀, hy₀, hxy₀⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
  have heq2 : x.2 = y₀.2 := by
    by_contra hne
    have hpos : 0 < dist x.2 y₀.2 := dist_pos.mpr hne
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx
      (min (dist x.2 y₀.2) (1 / 2)) (lt_min hpos (by norm_num))
    have htri := dist_triangle y x y₀
    rw [dist_comm y x] at htri
    have hd : dist y y₀ < 1 := by
      linarith [hxy.trans_le (min_le_right _ _), hxy₀]
    have hg := lit_third_gap hy hy₀ ((abs_coord_le_dist4 y y₀).2.2.1.trans_lt hd)
    have hyy₀ : y.2 = y₀.2 := Prod.ext hg.1 (Prod.ext hg.2.1 hg.2.2)
    have hle : dist x.2 y.2 ≤ dist x y := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [hyy₀] at hle
    linarith [hxy.trans_le (min_le_left _ _)]
  rcases hy₀ with ⟨k, h | h⟩
  · exact ⟨k, Or.inl (Prod.ext rfl (by rw [heq2, congrArg Prod.snd h]; rfl))⟩
  · exact ⟨k, Or.inr (Prod.ext rfl (by rw [heq2, congrArg Prod.snd h]; rfl))⟩

/-- Completeness of `LitContrSpace` inherited from closedness of `LitContrSet`. -/
instance instCompleteSpaceLitContrSpace : CompleteSpace LitContrSpace :=
  isClosed_litContrSet.completeSpace_coe

private noncomputable def litPos (k : ℕ) (t : ℝ) : LitContrSpace :=
  ⟨litPosVec k t, ⟨k, Or.inl rfl⟩⟩

private noncomputable def litNeg (k : ℕ) (t : ℝ) : LitContrSpace :=
  ⟨litNegVec k t, ⟨k, Or.inr rfl⟩⟩

private noncomputable def litGVec (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if 0 ≤ p.2.2.1 then
    (p.1 / 16, p.2.1 / 16, p.2.2.1 + 1, p.2.2.2 - 1)
  else
    (p.1 / 16, p.2.1 / 16, p.2.2.1 - 1, p.2.2.2 + 1)

private noncomputable def litFVec (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  if 0 ≤ p.2.2.1 then
    (p.1 / 16 + p.2.1, p.2.1 / 16, p.2.2.1 + 1, p.2.2.2 - 1)
  else
    (p.1 / 16 + p.2.1, p.2.1 / 16, p.2.2.1 - 1, p.2.2.2 + 1)

private theorem lit_pos_third_ge_one (k : ℕ) (t : ℝ) :
    (1 : ℝ) ≤ (litPosVec k t).2.2.1 := by
  dsimp only [litPosVec]; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem lit_neg_third_le_neg_one (k : ℕ) (t : ℝ) :
    (litNegVec k t).2.2.1 ≤ -1 := by
  dsimp only [litNegVec]; linarith [Nat.cast_nonneg (α := ℝ) k]

private theorem litGVec_mem {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ LitContrSet) :
    litGVec p ∈ LitContrSet := by
  rcases hp with ⟨k, h | h⟩
  · refine ⟨k + 1, Or.inl ?_⟩
    have hpos : (0 : ℝ) ≤ p.2.2.1 := by
      rw [congrArg (fun r ↦ r.2.2.1) h]; linarith [lit_pos_third_ge_one k p.1]
    simp only [litGVec, hpos, ↓reduceIte]
    rw [h]
    simp only [litPosVec, Nat.cast_add, Nat.cast_one, pow_succ]
    ext <;> simp <;> ring
  · refine ⟨k + 1, Or.inr ?_⟩
    have hneg : ¬ (0 : ℝ) ≤ p.2.2.1 := by
      rw [congrArg (fun r ↦ r.2.2.1) h]; linarith [lit_neg_third_le_neg_one k p.1]
    simp only [litGVec, hneg, ↓reduceIte]
    rw [h]
    simp only [litNegVec, Nat.cast_add, Nat.cast_one, pow_succ]
    ext <;> simp <;> ring

private theorem litFVec_mem {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ LitContrSet) :
    litFVec p ∈ LitContrSet := by
  rcases hp with ⟨k, h | h⟩
  · refine ⟨k + 1, Or.inl ?_⟩
    have hpos : (0 : ℝ) ≤ p.2.2.1 := by
      rw [congrArg (fun r ↦ r.2.2.1) h]; linarith [lit_pos_third_ge_one k p.1]
    simp only [litFVec, hpos, ↓reduceIte]
    rw [h]
    simp only [litPosVec, Nat.cast_add, Nat.cast_one, pow_succ]
    ext <;> simp <;> ring
  · refine ⟨k + 1, Or.inr ?_⟩
    have hneg : ¬ (0 : ℝ) ≤ p.2.2.1 := by
      rw [congrArg (fun r ↦ r.2.2.1) h]; linarith [lit_neg_third_le_neg_one k p.1]
    simp only [litFVec, hneg, ↓reduceIte]
    rw [h]
    simp only [litNegVec, Nat.cast_add, Nat.cast_one, pow_succ]
    ext <;> simp <;> ring

/-- Continuous monotone self-map `litG` on `LitContrSpace`. -/
noncomputable def litG (x : LitContrSpace) : LitContrSpace :=
  ⟨litGVec x.1, litGVec_mem x.2⟩

/-- Continuous shifted self-map `litF1` on `LitContrSpace`. -/
noncomputable def litF1 (x : LitContrSpace) : LitContrSpace :=
  ⟨litFVec x.1, litFVec_mem x.2⟩

/-- Continuous quartet map `litF4 (x, y, z, w) := litF1 x` on `LitContrSpace^4`. -/
@[expose] noncomputable def litF4
    (p : LitContrSpace × LitContrSpace × LitContrSpace × LitContrSpace) : LitContrSpace :=
  litF1 p.1

/-- Evaluation formula for `litF4`. -/
@[simp, grind =]
theorem litF4_apply (p : LitContrSpace × LitContrSpace × LitContrSpace × LitContrSpace) :
    litF4 p = litF1 p.1 :=
  rfl

private theorem lit_fourth_eq_neg_third (x : LitContrSpace) :
    x.1.2.2.2 = -x.1.2.2.1 := by
  rcases x.2 with ⟨k, h | h⟩
  · rw [congrArg (fun r ↦ r.2.2.2) h, congrArg (fun r ↦ r.2.2.1) h]
    dsimp only [litPosVec]
  · rw [congrArg (fun r ↦ r.2.2.2) h, congrArg (fun r ↦ r.2.2.1) h]
    dsimp only [litNegVec]; ring

private theorem lit_second_ne_zero (x : LitContrSpace) : x.1.2.1 ≠ 0 := by
  rcases x.2 with ⟨k, h | h⟩
  · rw [congrArg (fun r ↦ r.2.1) h]
    dsimp only [litPosVec]
    exact ne_of_gt (by positivity)
  · rw [congrArg (fun r ↦ r.2.1) h]
    dsimp only [litNegVec]
    have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ k := by positivity
    linarith

private theorem lit_same_level_of_le {x y : LitContrSpace} (h : x ≤ y) :
    x.1.1 ≤ y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.1.2.2.1 = y.1.2.2.1 ∧ x.1.2.2.2 = y.1.2.2.2 := by
  have h1 : x.1.1 ≤ y.1.1 := h.1
  have h3 : x.1.2.2.1 ≤ y.1.2.2.1 := h.2.2.1
  have h4 : x.1.2.2.2 ≤ y.1.2.2.2 := h.2.2.2
  rw [lit_fourth_eq_neg_third x, lit_fourth_eq_neg_third y] at h4
  have heq3 : x.1.2.2.1 = y.1.2.2.1 := by linarith
  have hsame := lit_third_gap x.2 y.2 (by rw [heq3, sub_self, abs_zero]; norm_num)
  exact ⟨h1, hsame.1, hsame.2.1, hsame.2.2⟩

private theorem lit_dist_same_level {x y : LitContrSpace}
    (h21 : x.1.2.1 = y.1.2.1) (h3 : x.1.2.2.1 = y.1.2.2.1) (h4 : x.1.2.2.2 = y.1.2.2.2) :
    dist x y = |x.1.1 - y.1.1| := by
  rw [Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq, h21, h3, h4, sub_self, abs_zero, max_self]
  exact max_eq_left (abs_nonneg (x.1.1 - y.1.1))

/-- `litG` is continuous on `LitContrSpace`. -/
theorem litG_continuous : Continuous litG := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : dist y x < 1 := hy.trans_le (min_le_right _ _)
  have hsame := lit_third_gap y.2 x.2 ((abs_coord_le_dist4 y.1 x.1).2.2.1.trans_lt hy1)
  have hd : dist (litG y) (litG x) = |y.1.1 - x.1.1| / 16 := by
    have hcond : (0 ≤ y.1.2.2.1) ↔ (0 ≤ x.1.2.2.1) := by rw [hsame.2.1]
    by_cases hp : 0 ≤ x.1.2.2.1
    · have hyp : 0 ≤ y.1.2.2.1 := hcond.mpr hp
      rw [lit_dist_same_level]
      · simp only [litG, litGVec, hp, hyp, ↓reduceIte]
        rw [show y.1.1 / 16 - x.1.1 / 16 = (y.1.1 - x.1.1) / 16 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      · simp [litG, litGVec, hp, hyp, hsame.1]
      · simp [litG, litGVec, hp, hsame.2.1]
      · simp [litG, litGVec, hp, hyp, hsame.2.2]
    · have hyn : ¬ 0 ≤ y.1.2.2.1 := fun h ↦ hp (hcond.mp h)
      rw [lit_dist_same_level]
      · simp only [litG, litGVec, hp, hyn, ↓reduceIte]
        rw [show y.1.1 / 16 - x.1.1 / 16 = (y.1.1 - x.1.1) / 16 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      · simp [litG, litGVec, hp, hyn, hsame.1]
      · simp [litG, litGVec, hp, hsame.2.1]
      · simp [litG, litGVec, hp, hyn, hsame.2.2]
  have hle : |y.1.1 - x.1.1| ≤ dist y x := (abs_coord_le_dist4 y.1 x.1).1
  have hyε : dist y x < ε := hy.trans_le (min_le_left _ _)
  linarith [abs_nonneg (y.1.1 - x.1.1)]

/-- `litF4` is continuous on `LitContrSpace^4`. -/
theorem litF4_continuous : Continuous litF4 := by
  have hf1 : Continuous litF1 := by
    rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min ε 1, lt_min hε zero_lt_one, fun {y} hy ↦ ?_⟩
    have hy1 : dist y x < 1 := hy.trans_le (min_le_right _ _)
    have hsame := lit_third_gap y.2 x.2 ((abs_coord_le_dist4 y.1 x.1).2.2.1.trans_lt hy1)
    have hd : dist (litF1 y) (litF1 x) = |y.1.1 - x.1.1| / 16 := by
      have hcond : (0 ≤ y.1.2.2.1) ↔ (0 ≤ x.1.2.2.1) := by rw [hsame.2.1]
      by_cases hp : 0 ≤ x.1.2.2.1
      · have hyp : 0 ≤ y.1.2.2.1 := hcond.mpr hp
        rw [lit_dist_same_level]
        · simp only [litF1, litFVec, hp, hyp, hsame.1, ↓reduceIte]
          rw [show y.1.1 / 16 + x.1.2.1 - (x.1.1 / 16 + x.1.2.1) = (y.1.1 - x.1.1) / 16 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        · simp [litF1, litFVec, hp, hyp, hsame.1]
        · simp [litF1, litFVec, hp, hsame.2.1]
        · simp [litF1, litFVec, hp, hyp, hsame.2.2]
      · have hyn : ¬ 0 ≤ y.1.2.2.1 := fun h ↦ hp (hcond.mp h)
        rw [lit_dist_same_level]
        · simp only [litF1, litFVec, hp, hyn, hsame.1, ↓reduceIte]
          rw [show y.1.1 / 16 + x.1.2.1 - (x.1.1 / 16 + x.1.2.1) = (y.1.1 - x.1.1) / 16 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        · simp [litF1, litFVec, hp, hyn, hsame.1]
        · simp [litF1, litFVec, hp, hsame.2.1]
        · simp [litF1, litFVec, hp, hyn, hsame.2.2]
    have hle : |y.1.1 - x.1.1| ≤ dist y x := (abs_coord_le_dist4 y.1 x.1).1
    have hyε : dist y x < ε := hy.trans_le (min_le_left _ _)
    linarith [abs_nonneg (y.1.1 - x.1.1)]
  exact hf1.comp continuous_fst

/-- `litG` is monotone on `LitContrSpace`. -/
theorem monotone_litG : Monotone litG := by
  intro x y hxy
  obtain ⟨h1, h21, h3, h4⟩ := lit_same_level_of_le hxy
  by_cases hp : 0 ≤ x.1.2.2.1
  · have hyp : 0 ≤ y.1.2.2.1 := h3 ▸ hp
    change litGVec x.1 ≤ litGVec y.1
    simp only [litGVec, hyp, h21, h3, h4, ↓reduceIte, Prod.le_def, le_refl, and_true]
    linarith
  · have hyn : ¬ 0 ≤ y.1.2.2.1 := h3 ▸ hp
    change litGVec x.1 ≤ litGVec y.1
    simp only [litGVec, hyn, h21, h3, h4, ↓reduceIte, Prod.le_def, le_refl, and_true]
    linarith

private theorem lit_le_of_litG_le {x y : LitContrSpace} (h : litG x ≤ litG y) :
    x.1.1 ≤ y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.1.2.2.1 = y.1.2.2.1 ∧ x.1.2.2.2 = y.1.2.2.2 := by
  obtain ⟨h1, _, h3, _⟩ := lit_same_level_of_le h
  have hx0 : x.1.2.2.1 ≤ -1 ∨ 1 ≤ x.1.2.2.1 := by
    rcases x.2 with ⟨k, hx | hx⟩
    · right; rw [congrArg (fun r ↦ r.2.2.1) hx]; exact lit_pos_third_ge_one k x.1.1
    · left; rw [congrArg (fun r ↦ r.2.2.1) hx]; exact lit_neg_third_le_neg_one k x.1.1
  have hy0 : y.1.2.2.1 ≤ -1 ∨ 1 ≤ y.1.2.2.1 := by
    rcases y.2 with ⟨k, hy | hy⟩
    · right; rw [congrArg (fun r ↦ r.2.2.1) hy]; exact lit_pos_third_ge_one k y.1.1
    · left; rw [congrArg (fun r ↦ r.2.2.1) hy]; exact lit_neg_third_le_neg_one k y.1.1
  have heq3 : x.1.2.2.1 = y.1.2.2.1 := by
    rcases hx0 with hxn | hxp <;> rcases hy0 with hyn | hyp
    · have hp1 : ¬ (0 : ℝ) ≤ x.1.2.2.1 := by linarith
      have hp2 : ¬ (0 : ℝ) ≤ y.1.2.2.1 := by linarith
      simp only [litG, litGVec, hp1, hp2, ↓reduceIte] at h3; linarith
    · exfalso
      have hp1 : ¬ (0 : ℝ) ≤ x.1.2.2.1 := by linarith
      have hp2 : (0 : ℝ) ≤ y.1.2.2.1 := by linarith
      simp only [litG, litGVec, hp1, hp2, ↓reduceIte] at h3; linarith
    · exfalso
      have hp1 : (0 : ℝ) ≤ x.1.2.2.1 := by linarith
      have hp2 : ¬ (0 : ℝ) ≤ y.1.2.2.1 := by linarith
      simp only [litG, litGVec, hp1, hp2, ↓reduceIte] at h3; linarith
    · have hp1 : (0 : ℝ) ≤ x.1.2.2.1 := by linarith
      have hp2 : (0 : ℝ) ≤ y.1.2.2.1 := by linarith
      simp only [litG, litGVec, hp1, hp2, ↓reduceIte] at h3; linarith
  have hsame := lit_third_gap x.2 y.2 (by rw [heq3, sub_self, abs_zero]; norm_num)
  have ht : x.1.1 ≤ y.1.1 := by
    by_cases hp : 0 ≤ x.1.2.2.1
    · have hyp : 0 ≤ y.1.2.2.1 := heq3 ▸ hp
      simp only [litG, litGVec, hp, hyp, ↓reduceIte] at h1; linarith
    · have hyn : ¬ 0 ≤ y.1.2.2.1 := heq3 ▸ hp
      simp only [litG, litGVec, hp, hyn, ↓reduceIte] at h1; linarith
  exact ⟨ht, hsame.1, hsame.2.1, hsame.2.2⟩

/-- Counterexample showing that omitting `g` on the right-hand side of the quartet contraction
falsifies the quartet coincidence theorem even when `Continuous F`, `Continuous g`, `Monotone g`,
`IsCoupledOrderRegular`, `Set.range F ⊆ Set.range g`, `QuartetCommutes g F`, and both cyclic and
2-by-2 swap seedings all hold simultaneously. -/
theorem counterexample_main_literal_contraction_without_g_rhs :
    Continuous litF4 ∧
      Continuous litG ∧
      Monotone litG ∧
      CoupledMixedMonotone.IsCoupledOrderRegular LitContrSpace ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedGMonotone litG litF4 ∧
      (∀ ⦃x y z w u v r t : LitContrSpace⦄,
        litG x ≤ litG u → litG v ≤ litG y →
        litG z ≤ litG r → litG t ≤ litG w →
        dist (litF4 (x, y, z, w)) (litF4 (u, v, r, t)) ≤
          ((dist x u + dist y v + dist z r + dist w t) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : LitContrSpace,
        litG x₀ ≤ litF4 (x₀, y₀, z₀, w₀) ∧
        litF4 (y₀, z₀, w₀, x₀) ≤ litG y₀ ∧
        litG z₀ ≤ litF4 (z₀, w₀, x₀, y₀) ∧
        litF4 (w₀, x₀, y₀, z₀) ≤ litG w₀) ∧
      (∃ x₀ y₀ z₀ w₀ : LitContrSpace,
        litG x₀ ≤ litF4 (x₀, y₀, z₀, w₀) ∧
        litF4 (x₀, w₀, z₀, y₀) ≤ litG y₀ ∧
        litG z₀ ≤ litF4 (z₀, y₀, x₀, w₀) ∧
        litF4 (z₀, w₀, x₀, y₀) ≤ litG w₀) ∧
      range litF4 ⊆ range litG ∧
      QuartetCommutes litG litF4 ∧
      (¬ ∃ p : LitContrSpace × LitContrSpace × LitContrSpace × LitContrSpace,
        IsQuartetCoincidencePoint litG litF4 p) ∧
      ¬ ∃ p : LitContrSpace × LitContrSpace × LitContrSpace × LitContrSpace,
        IsCyclicQuartetCoincidencePoint litG litF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hnocoin : ∀ x : LitContrSpace, litF1 x ≠ litG x := by
    intro x h
    have hv := congrArg (fun q : LitContrSpace ↦ q.1.1) h
    by_cases hp : 0 ≤ x.1.2.2.1
    · simp only [litF1, litG, litFVec, litGVec, hp, ↓reduceIte] at hv
      exact lit_second_ne_zero x (by linarith)
    · simp only [litF1, litG, litFVec, litGVec, hp, ↓reduceIte] at hv
      exact lit_second_ne_zero x (by linarith)
  refine ⟨litF4_continuous, litG_continuous, monotone_litG,
    CoupledMixedMonotone.OrderClosedTopology.isCoupledOrderRegular LitContrSpace, hphi,
    ⟨fun _ _ _ x u h ↦ ?_, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩,
    ?_,
    ⟨litPos 0 0, litNeg 0 0, litPos 0 0, litNeg 0 0, ?_, ?_, ?_, ?_⟩,
    ⟨litPos 0 0, litPos 0 16, litPos 0 0, litPos 0 16, ?_, ?_, ?_, ?_⟩,
    ?_, fun x _ _ _ ↦ ?_,
    fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1,
    fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1⟩
  · obtain ⟨ht, h21, h3, h4⟩ := lit_le_of_litG_le h
    by_cases hp : 0 ≤ x.1.2.2.1
    · have hup : 0 ≤ u.1.2.2.1 := h3 ▸ hp
      change litFVec x.1 ≤ litFVec u.1
      simp only [litFVec, hup, h21, h3, h4, ↓reduceIte, Prod.le_def, le_refl, and_true]
      linarith
    · have hun : ¬ 0 ≤ u.1.2.2.1 := h3 ▸ hp
      change litFVec x.1 ≤ litFVec u.1
      simp only [litFVec, hun, h21, h3, h4, ↓reduceIte, Prod.le_def, le_refl, and_true]
      linarith
  · intro x y z w u v r t hxu _ _ _
    obtain ⟨_, h21, h3, h4⟩ := lit_le_of_litG_le hxu
    have hdxu : dist x u = |x.1.1 - u.1.1| := lit_dist_same_level h21 h3 h4
    have hdf : dist (litF1 x) (litF1 u) = |x.1.1 - u.1.1| / 16 := by
      by_cases hp : 0 ≤ x.1.2.2.1
      · have hup : 0 ≤ u.1.2.2.1 := h3 ▸ hp
        rw [lit_dist_same_level]
        · simp only [litF1, litFVec, hp, hup, h21, ↓reduceIte]
          rw [show x.1.1 / 16 + u.1.2.1 - (u.1.1 / 16 + u.1.2.1) = (x.1.1 - u.1.1) / 16 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        · simp [litF1, litFVec, hp, hup, h21]
        · simp [litF1, litFVec, hup, h3]
        · simp [litF1, litFVec, hp, hup, h4]
      · have hun : ¬ 0 ≤ u.1.2.2.1 := h3 ▸ hp
        rw [lit_dist_same_level]
        · simp only [litF1, litFVec, hp, hun, h21, ↓reduceIte]
          rw [show x.1.1 / 16 + u.1.2.1 - (u.1.1 / 16 + u.1.2.1) = (x.1.1 - u.1.1) / 16 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        · simp [litF1, litFVec, hp, hun, h21]
        · simp [litF1, litFVec, hun, h3]
        · simp [litF1, litFVec, hp, hun, h4]
    rw [litF4_apply, litF4_apply, hdf, ← hdxu]
    linarith [dist_nonneg (x := x) (y := u), dist_nonneg (x := y) (y := v),
      dist_nonneg (x := z) (y := r), dist_nonneg (x := w) (y := t)]
  · change litGVec (litPosVec 0 0) ≤ litFVec (litPosVec 0 0)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · change litFVec (litNegVec 0 0) ≤ litGVec (litNegVec 0 0)
    simp only [litGVec, litFVec, litNegVec, Prod.le_def]; norm_num
  · change litGVec (litPosVec 0 0) ≤ litFVec (litPosVec 0 0)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · change litFVec (litNegVec 0 0) ≤ litGVec (litNegVec 0 0)
    simp only [litGVec, litFVec, litNegVec, Prod.le_def]; norm_num
  · change litGVec (litPosVec 0 0) ≤ litFVec (litPosVec 0 0)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · change litFVec (litPosVec 0 0) ≤ litGVec (litPosVec 0 16)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · change litGVec (litPosVec 0 0) ≤ litFVec (litPosVec 0 0)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · change litFVec (litPosVec 0 0) ≤ litGVec (litPosVec 0 16)
    simp only [litGVec, litFVec, litPosVec, Prod.le_def]; norm_num
  · rintro _ ⟨⟨x, _⟩, rfl⟩
    rcases x.2 with ⟨k, hx | hx⟩
    · refine ⟨litPos k (x.1.1 + 16 * x.1.2.1), Subtype.ext ?_⟩
      have hp1 : (0 : ℝ) ≤ (litPosVec k (x.1.1 + 16 * x.1.2.1)).2.2.1 :=
        (by norm_num : (0 : ℝ) ≤ 1).trans (lit_pos_third_ge_one k _)
      have hp2 : (0 : ℝ) ≤ x.1.2.2.1 := by
        rw [congrArg (fun r ↦ r.2.2.1) hx]; linarith [lit_pos_third_ge_one k x.1.1]
      simp only [litG, litF4_apply, litF1, litPos, litGVec, litFVec, hp1, hp2, ↓reduceIte]
      rw [hx]; simp only [litPosVec]; ext <;> simp; ring
    · refine ⟨litNeg k (x.1.1 + 16 * x.1.2.1), Subtype.ext ?_⟩
      have hn1 : ¬ (0 : ℝ) ≤ (litNegVec k (x.1.1 + 16 * x.1.2.1)).2.2.1 := by
        linarith [lit_neg_third_le_neg_one k (x.1.1 + 16 * x.1.2.1)]
      have hn2 : ¬ (0 : ℝ) ≤ x.1.2.2.1 := by
        rw [congrArg (fun r ↦ r.2.2.1) hx]; linarith [lit_neg_third_le_neg_one k x.1.1]
      simp only [litG, litF4_apply, litF1, litNeg, litGVec, litFVec, hn1, hn2, ↓reduceIte]
      rw [hx]; simp only [litNegVec]; ext <;> simp; ring
  · apply Subtype.ext
    rcases x.2 with ⟨k, hx | hx⟩
    · have hp1 : (0 : ℝ) ≤ x.1.2.2.1 := by
        rw [congrArg (fun r ↦ r.2.2.1) hx]; linarith [lit_pos_third_ge_one k x.1.1]
      have hp2 : (0 : ℝ) ≤ x.1.2.2.1 + 1 := by linarith
      simp only [litG, litF4_apply, litF1, litGVec, litFVec, hp1, hp2, ↓reduceIte]
      ext <;> simp; ring
    · have hn1 : ¬ (0 : ℝ) ≤ x.1.2.2.1 := by
        rw [congrArg (fun r ↦ r.2.2.1) hx]; linarith [lit_neg_third_le_neg_one k x.1.1]
      have hn2 : ¬ (0 : ℝ) ≤ x.1.2.2.1 - 1 := by linarith
      simp only [litG, litF4_apply, litF1, litGVec, litFVec, hn1, hn2, ↓reduceIte]
      ext <;> simp; ring

end LiteralContractionCounterexample

section ZigZagFenceCounterexample

private noncomputable def zigVec (n : ℕ) : ℝ := (1 / 10 : ℝ) ^ (n + 1)

/-- Compact subset `{10^{-(n+1)} : n ∈ ℕ} ∪ {0}` of `ℝ` underlying `ZigZagSpace`. -/
noncomputable def ZigZagSet : Set ℝ := range zigVec ∪ {0}

private theorem zigPow_pos (n : ℕ) : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := by positivity

private theorem zigPow_strictAnti : StrictAnti zigVec :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hp : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := zigPow_pos n
    rw [zigVec, zigVec, pow_succ (1 / 10 : ℝ) (n + 1)]
    linarith

/-- `ZigZagSet` is closed in `ℝ`. -/
theorem isClosed_zigZagSet : IsClosed ZigZagSet := by
  have ht : Tendsto zigVec atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa [ZigZagSet, Set.union_singleton] using ht.isCompact_insert_range.isClosed

/-- Complete metric poset on `ZigZagSet` equipped with the zig-zag fence order
`zPt 0 < zPt 1 > zPt 2 < zPt 3 > ...` and isolated limit point `0`. -/
@[ext]
structure ZigZagSpace : Type where
  /-- Underlying point in `ZigZagSet`. -/
  toSub : ZigZagSet

/-- Euclidean metric on `ZigZagSpace` induced from `ℝ`. -/
instance instMetricSpaceZigZagSpace : MetricSpace ZigZagSpace :=
  MetricSpace.induced (fun x : ZigZagSpace ↦ (x.toSub : ℝ))
    (fun _ _ h ↦ ZigZagSpace.ext (Subtype.ext h)) inferInstance

private theorem dist_zigZag_eq (x y : ZigZagSpace) :
    dist x y = |(x.toSub : ℝ) - (y.toSub : ℝ)| :=
  rfl

/-- Completeness of `ZigZagSpace` inherited from closedness of `ZigZagSet`. -/
instance instCompleteSpaceZigZagSpace : CompleteSpace ZigZagSpace :=
  Metric.complete_of_cauchySeq_tendsto fun {u} hu ↦ by
    have hcu : CauchySeq (fun n ↦ (u n).toSub) := by
      rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
    have : CompleteSpace ZigZagSet := isClosed_zigZagSet.completeSpace_coe
    rcases cauchySeq_tendsto_of_complete hcu with ⟨L, hL⟩
    have hdt : Tendsto (fun n ↦ dist (u n).toSub L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hL
    exact ⟨⟨L⟩, tendsto_iff_dist_tendsto_zero.mpr hdt⟩

/-- Sequence element `10^{-(n+1)}` in `ZigZagSpace`. -/
noncomputable def zPt (n : ℕ) : ZigZagSpace :=
  ⟨⟨zigVec n, Or.inl ⟨n, rfl⟩⟩⟩

/-- Limit point `0` in `ZigZagSpace`. -/
noncomputable def zZero : ZigZagSpace :=
  ⟨⟨0, Or.inr rfl⟩⟩

private theorem zPt_inj {m n : ℕ} (h : zPt m = zPt n) : m = n :=
  zigPow_strictAnti.injective (congrArg (fun x : ZigZagSpace ↦ (x.toSub : ℝ)) h)

private theorem zPt_ne_zZero (n : ℕ) : zPt n ≠ zZero := fun h ↦ by
  have hv := congrArg (fun x : ZigZagSpace ↦ (x.toSub : ℝ)) h
  simp only [zPt, zZero, zigVec] at hv
  linarith [zigPow_pos n]

private theorem zigZag_cases (x : ZigZagSpace) : (∃ n, x = zPt n) ∨ x = zZero := by
  rcases x.toSub.2 with ⟨n, hn⟩ | hn
  · exact Or.inl ⟨n, ZigZagSpace.ext (Subtype.ext hn.symm)⟩
  · exact Or.inr (ZigZagSpace.ext (Subtype.ext hn))

/-- Zig-zag fence order on `ZigZagSpace`: `zPt (2k) < zPt (2k+1)` and `zPt (2k+2) < zPt (2k+1)`. -/
instance instLEZigZagSpace : LE ZigZagSpace where
  le x y := x = y ∨ (∃ k : ℕ, x = zPt (2 * k) ∧ y = zPt (2 * k + 1)) ∨
    (∃ k : ℕ, x = zPt (2 * k + 2) ∧ y = zPt (2 * k + 1))

/-- Partial-order instance on `ZigZagSpace`: every strict inequality steps from an even index to an
adjacent odd index, so chains have length at most `2`. -/
instance instPartialOrderZigZagSpace : PartialOrder ZigZagSpace where
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
      · exact Or.inr (Or.inl ⟨k, rfl, rfl⟩)
      · exfalso; have := zPt_inj hm; omega
      · exfalso; have := zPt_inj hm; omega
    · rcases hyz with rfl | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
      · exact Or.inr (Or.inr ⟨k, rfl, rfl⟩)
      · exfalso; have := zPt_inj hm; omega
      · exfalso; have := zPt_inj hm; omega
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
    · rfl
    · rcases hyx with heq | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
      · exact heq.symm
      · exfalso; have := zPt_inj hm; omega
      · exfalso; have := zPt_inj hm; omega
    · rcases hyx with heq | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
      · exact heq.symm
      · exfalso; have := zPt_inj hm; omega
      · exfalso; have := zPt_inj hm; omega

/-- Every monotone or antitone sequence in `ZigZagSpace` is eventually constant, so
`IsCoupledOrderRegular ZigZagSpace` holds. -/
theorem isCoupledOrderRegular_zigZagSpace :
    CoupledMixedMonotone.IsCoupledOrderRegular ZigZagSpace := by
  refine ⟨fun u hu L hlim n ↦ ?_, fun v hv L hlim n ↦ ?_⟩
  · by_cases hconst : ∀ j, u j = u 0
    · have hL : L = u 0 := tendsto_nhds_unique hlim
        (tendsto_atTop_of_eventually_const (i₀ := 0) fun j _ ↦ hconst j)
      rw [hconst n, hL]
    · push Not at hconst
      rcases hconst with ⟨n₀, hn₀⟩
      have hodd : ∃ k : ℕ, u n₀ = zPt (2 * k + 1) := by
        rcases hu (Nat.zero_le n₀) with heq | ⟨k, _, hy⟩ | ⟨k, _, hy⟩
        · exact (hn₀ heq.symm).elim
        · exact ⟨k, hy⟩
        · exact ⟨k, hy⟩
      rcases hodd with ⟨k, hk⟩
      have hev : ∀ j ≥ n₀, u j = u n₀ := by
        intro j hj
        rcases hu hj with heq | ⟨m, hm, _⟩ | ⟨m, hm, _⟩
        · exact heq.symm
        · exfalso; have := zPt_inj (hk.symm.trans hm); omega
        · exfalso; have := zPt_inj (hk.symm.trans hm); omega
      have hL : L = u n₀ := tendsto_nhds_unique hlim (tendsto_atTop_of_eventually_const hev)
      rw [hL, ← hev (max n n₀) (le_max_right n n₀)]
      exact hu (le_max_left n n₀)
  · by_cases hconst : ∀ j, v j = v 0
    · have hL : L = v 0 := tendsto_nhds_unique hlim
        (tendsto_atTop_of_eventually_const (i₀ := 0) fun j _ ↦ hconst j)
      rw [hconst n, hL]
    · push Not at hconst
      rcases hconst with ⟨n₀, hn₀⟩
      have heven : ∃ m : ℕ, v n₀ = zPt (2 * m) := by
        rcases hv (Nat.zero_le n₀) with heq | ⟨k, hx, _⟩ | ⟨k, hx, _⟩
        · exact (hn₀ heq).elim
        · exact ⟨k, hx⟩
        · exact ⟨k + 1, hx⟩
      rcases heven with ⟨m, hm⟩
      have hev : ∀ j ≥ n₀, v j = v n₀ := by
        intro j hj
        rcases hv hj with heq | ⟨k, _, hy⟩ | ⟨k, _, hy⟩
        · exact heq
        · exfalso; have := zPt_inj (hm.symm.trans hy); omega
        · exfalso; have := zPt_inj (hm.symm.trans hy); omega
      have hL : L = v n₀ := tendsto_nhds_unique hlim (tendsto_atTop_of_eventually_const hev)
      rw [hL, ← hev (max n n₀) (le_max_right n n₀)]
      exact hv (le_max_left n n₀)

private theorem div_ten_mem_zigZagSet {x : ℝ} (hx : x ∈ ZigZagSet) (hne : x ≠ 0) :
    x / 10 ∈ ZigZagSet := by
  rcases hx with ⟨n, rfl⟩ | h0
  · refine Or.inl ⟨n + 1, ?_⟩
    simp only [zigVec, pow_succ]
    ring
  · exact (hne h0).elim

/-- Antitone shift map `zigPsi` on `ZigZagSpace` sending `zPt n ↦ zPt (n + 1)` and `zZero ↦ zPt 0`.
-/
noncomputable def zigPsi (x : ZigZagSpace) : ZigZagSpace :=
  if h : (x.toSub : ℝ) = 0 then zPt 0
  else ⟨⟨(x.toSub : ℝ) / 10, div_ten_mem_zigZagSet x.toSub.2 h⟩⟩

@[simp] private theorem zigPsi_zZero : zigPsi zZero = zPt 0 := by
  simp [zigPsi, zZero]

@[simp] private theorem zigPsi_zPt (n : ℕ) : zigPsi (zPt n) = zPt (n + 1) := by
  have hne : ((zPt n).toSub : ℝ) ≠ 0 := ne_of_gt (zigPow_pos n)
  simp only [zigPsi, hne, ↓reduceDIte]
  refine ZigZagSpace.ext (Subtype.ext ?_)
  simp only [zPt, zigVec, pow_succ]
  ring

private theorem antitone_zigPsi : Antitone zigPsi := by
  intro x y hxy
  rcases hxy with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · exact le_rfl
  · rw [zigPsi_zPt, zigPsi_zPt]
    exact Or.inr (Or.inr ⟨k, rfl, rfl⟩)
  · rw [zigPsi_zPt, zigPsi_zPt]
    exact Or.inr (Or.inl ⟨k + 1, by ring_nf, by ring_nf⟩)

private theorem dist_zigPsi_le_of_le {v y : ZigZagSpace} (hvy : v ≤ y) :
    dist (zigPsi y) (zigPsi v) ≤ (1 / 8 : ℝ) * dist y v := by
  have hd_zPt : ∀ m n : ℕ, dist (zPt (m + 1)) (zPt (n + 1)) ≤ (1 / 8 : ℝ) * dist (zPt m) (zPt n) :=
    fun m n ↦ by
      rw [dist_zigZag_eq, dist_zigZag_eq]
      simp only [zPt, zigVec]
      rw [show (1 / 10 : ℝ) ^ (m + 1 + 1) - (1 / 10 : ℝ) ^ (n + 1 + 1) =
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by
          rw [pow_succ', pow_succ']; ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      linarith [abs_nonneg ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1))]
  rcases hvy with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · simp
  · rw [zigPsi_zPt, zigPsi_zPt]; exact hd_zPt _ _
  · rw [zigPsi_zPt, zigPsi_zPt]; exact hd_zPt _ _

private theorem zigPsi_ne_self (x : ZigZagSpace) : zigPsi x ≠ x := by
  rcases zigZag_cases x with ⟨n, rfl⟩ | rfl
  · rw [zigPsi_zPt]; exact fun h ↦ by have := zPt_inj h; omega
  · rw [zigPsi_zZero]; exact zPt_ne_zZero 0

private theorem zigPsi_iter2_ne_self (x : ZigZagSpace) : zigPsi (zigPsi x) ≠ x := by
  rcases zigZag_cases x with ⟨n, rfl⟩ | rfl
  · rw [zigPsi_zPt, zigPsi_zPt]; exact fun h ↦ by have := zPt_inj h; omega
  · rw [zigPsi_zZero, zigPsi_zPt]; exact zPt_ne_zZero 1

private theorem zigPsi_iter4_ne_self (x : ZigZagSpace) :
    zigPsi (zigPsi (zigPsi (zigPsi x))) ≠ x := by
  rcases zigZag_cases x with ⟨n, rfl⟩ | rfl
  · simp only [zigPsi_zPt]; exact fun h ↦ by have := zPt_inj h; omega
  · simp only [zigPsi_zZero, zigPsi_zPt]; exact zPt_ne_zZero 3

/-- Coupled map `zigZagF2 (x, y) := zigPsi y` on `ZigZagSpace × ZigZagSpace`. -/
@[expose] noncomputable def zigZagF2 (p : ZigZagSpace × ZigZagSpace) : ZigZagSpace :=
  zigPsi p.2

/-- Quartet map `zigZagF4 (x, y, z, w) := zigPsi y` on `ZigZagSpace^4`. -/
@[expose] noncomputable def zigZagF4
    (p : ZigZagSpace × ZigZagSpace × ZigZagSpace × ZigZagSpace) : ZigZagSpace :=
  zigPsi p.2.1

/-- Evaluation formula for `zigZagF2`. -/
@[simp, grind =]
theorem zigZagF2_apply (p : ZigZagSpace × ZigZagSpace) : zigZagF2 p = zigPsi p.2 := rfl

/-- Evaluation formula for `zigZagF4`. -/
@[simp, grind =]
theorem zigZagF4_apply (p : ZigZagSpace × ZigZagSpace × ZigZagSpace × ZigZagSpace) :
    zigZagF4 p = zigPsi p.2.1 :=
  rfl

/-- Counterexample showing that in the order-regular coupled coincidence theorem, even when
`g = id` (`Monotone id`, `SeqContinuous id`), replacing the opposite-direction seeding inequality
`F (y₀, x₀) ≤ g y₀` by the same-direction inequality `g y₀ ≤ F (y₀, x₀)` falsifies existence of a
coupled coincidence point. -/
theorem counterexample_thm_cor_LC21_with_monotone_g_same_dir_seed :
    Monotone (id : ZigZagSpace → ZigZagSpace) ∧
      IsCoupledMixedGMonotone id zigZagF2 ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ ⦃x y u v : ZigZagSpace⦄, id x ≤ id u → id v ≤ id y →
        dist (zigZagF2 (x, y)) (zigZagF2 (u, v)) ≤
          (1 / 2 : ℝ) / 2 * ((dist (id x) (id u) + dist (id y) (id v)) / 2)) ∧
      range zigZagF2 ⊆ range (id : ZigZagSpace → ZigZagSpace) ∧
      SeqContinuous (id : ZigZagSpace → ZigZagSpace) ∧
      CoupledCommutes id zigZagF2 ∧
      CoupledMixedMonotone.IsCoupledOrderRegular ZigZagSpace ∧
      (∃ x₀ y₀ : ZigZagSpace,
        id x₀ ≤ zigZagF2 (x₀, y₀) ∧ id y₀ ≤ zigZagF2 (y₀, x₀)) ∧
      ¬ ∃ p : ZigZagSpace × ZigZagSpace, IsCoupledCoincidencePoint id zigZagF2 p := by
  refine ⟨monotone_id,
    ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ h ↦ antitone_zigPsi h⟩,
    by norm_num, by norm_num, ?_,
    fun _ hy ↦ ⟨_, hy.choose_spec⟩,
    fun _ _ hx ↦ hx,
    fun _ _ ↦ rfl,
    isCoupledOrderRegular_zigZagSpace,
    ⟨zPt 0, zPt 0, ?_, ?_⟩, ?_⟩
  · intro x y u v _ hvy
    dsimp only [id_eq] at hvy ⊢
    rw [zigZagF2_apply, zigZagF2_apply]
    have hd1 : 0 ≤ dist x u := dist_nonneg
    linarith [dist_zigPsi_le_of_le hvy]
  · simp only [zigZagF2_apply, zigPsi_zPt, id_eq]
    exact Or.inr (Or.inl ⟨0, rfl, rfl⟩)
  · simp only [zigZagF2_apply, zigPsi_zPt, id_eq]
    exact Or.inr (Or.inl ⟨0, rfl, rfl⟩)
  · rintro ⟨⟨x, y⟩, h1, h2⟩
    simp only [zigZagF2_apply, id_eq, Prod.swap_prod_mk] at h1 h2
    rw [← h2] at h1
    exact zigPsi_iter2_ne_self x h1

/-- Counterexample showing that in the order-regular quartet fixed point / coincidence theorem,
even when `g = id` (`Continuous id`, `Monotone id`), using the 2-by-2 swap seeding inequalities
falsifies existence of both 2-by-2 swap and cyclic quartet fixed points. -/
theorem counterexample_main_orderRegular_swap_seed_with_id :
    Continuous (id : ZigZagSpace → ZigZagSpace) ∧
      Monotone (id : ZigZagSpace → ZigZagSpace) ∧
      CoupledMixedMonotone.IsCoupledOrderRegular ZigZagSpace ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedMonotone zigZagF4 ∧
      (∀ ⦃x y z w u v r t : ZigZagSpace⦄,
        x ≤ u → v ≤ y → z ≤ r → t ≤ w →
        dist (zigZagF4 (x, y, z, w)) (zigZagF4 (u, v, r, t)) ≤
          ((dist x u + dist y v + dist z r + dist w t) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : ZigZagSpace,
        x₀ ≤ zigZagF4 (x₀, y₀, z₀, w₀) ∧
        zigZagF4 (x₀, w₀, z₀, y₀) ≤ y₀ ∧
        z₀ ≤ zigZagF4 (z₀, y₀, x₀, w₀) ∧
        zigZagF4 (z₀, w₀, x₀, y₀) ≤ w₀) ∧
      (¬ ∃ p : ZigZagSpace × ZigZagSpace × ZigZagSpace × ZigZagSpace,
        IsQuartetFixedPoint zigZagF4 p) ∧
      ¬ ∃ p : ZigZagSpace × ZigZagSpace × ZigZagSpace × ZigZagSpace,
        IsCyclicQuartetCoincidencePoint id zigZagF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨continuous_id, monotone_id, isCoupledOrderRegular_zigZagSpace, hphi,
    ⟨fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ h ↦ antitone_zigPsi h,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩,
    ?_, ⟨zPt 2, zPt 1, zPt 2, zPt 1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y z w u v r t _ hvy _ _
    rw [zigZagF4_apply, zigZagF4_apply]
    have hd1 : 0 ≤ dist x u := dist_nonneg
    have hd3 : 0 ≤ dist z r := dist_nonneg
    have hd4 : 0 ≤ dist w t := dist_nonneg
    linarith [dist_zigPsi_le_of_le hvy]
  · simp only [zigZagF4_apply, zigPsi_zPt]; exact le_rfl
  · simp only [zigZagF4_apply, zigPsi_zPt]; exact Or.inr (Or.inr ⟨0, rfl, rfl⟩)
  · simp only [zigZagF4_apply, zigPsi_zPt]; exact le_rfl
  · simp only [zigZagF4_apply, zigPsi_zPt]; exact Or.inr (Or.inr ⟨0, rfl, rfl⟩)
  · rintro ⟨⟨x, y, z, w⟩, _, _, _, hw⟩
    simp only [zigZagF4_apply] at hw
    exact zigPsi_ne_self w hw
  · rintro ⟨⟨x, y, z, w⟩, h1, h2, h3, h4⟩
    simp only [zigZagF4_apply, id_eq] at h1 h2 h3 h4
    rw [← h2, ← h3, ← h4] at h1
    exact zigPsi_iter4_ne_self x h1

end ZigZagFenceCounterexample

end Papers.arxiv_1106_5472
