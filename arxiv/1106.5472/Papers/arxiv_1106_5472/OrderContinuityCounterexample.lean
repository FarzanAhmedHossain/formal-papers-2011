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
# Order-Regular Continuity Counterexample for Branch (b) of `arXiv:1106.5472v1`

Counterexample showing that continuity of `g` is indispensable in branch `(b)`
(`IsCoupledOrderRegular X`) of Theorem 16 — even when `Monotone g` holds — of Erdal
Karapinar, *Quartet fixed point theorems for nonlinear contractions in partially ordered metric
spaces* (`arXiv:1106.5472v1`), under standard Lean axioms.

## Main declarations

- `OrderRegHalf`: closed subset of `ℝ` consisting of `{oA n}`, `oXStar`, and `{oQ k}` with chain
  order `oA 0 < oA 1 < ... < oXStar` and `oA n < oQ k` (while `oXStar` and `oQ k` are maximal and
  mutually incomparable), together with `halfG` and `halfF`.
- `isCoupledOrderRegular_orderRegHalf`: proves both monotone-limit and antitone-limit order
  regularity on `OrderRegHalf`.
- `OrderRegDiscontSpace`: two-copy disjoint union (`Bool × OrderRegHalf` embedded in `ℝ` with
  order reversed on `true`) equipped with `CompleteSpace`, `PartialOrder`, `IsCoupledOrderRegular`,
  `ordRegG`, `ordRegF1`, and `ordRegF4`.
- `counterexample_main_orderRegular_without_continuous_g`: refutes branch `(b)` of Theorem 16
  (with `IsCoupledOrderRegular` and `Monotone g`, both cyclic and 2-by-2 swap seedings) when
  continuity of `g` is omitted.

## Source correspondence

- `main.tex`: Theorem 16 (lines 359–398) and proof line
  696 invoking continuity of `g`.
-/

public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_1106_5472

section OrderRegularHalfSpace

private noncomputable def oAVec (n : ℕ) : ℝ := -(1 / 10 : ℝ) ^ (n + 1)
private def oXStarVec : ℝ := 0
private noncomputable def oQVec (k : ℕ) : ℝ := (1 / 10 : ℝ) ^ k

/-- Closed subset of `ℝ` forming one half of the order-regular discontinuity counterexample. -/
noncomputable def OrderRegHalfSet : Set ℝ :=
  (range oAVec ∪ {oXStarVec}) ∪ (range oQVec ∪ {oXStarVec})

private theorem mem_orderRegHalfSet_iff {x : ℝ} :
    x ∈ OrderRegHalfSet ↔ x ∈ range oAVec ∨ x = oXStarVec ∨ x ∈ range oQVec := by
  simp only [OrderRegHalfSet, mem_union, mem_singleton_iff]; tauto

private theorem oPow_pos (n : ℕ) : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := by positivity

private theorem oPow_strictAnti : StrictAnti (fun n : ℕ ↦ (1 / 10 : ℝ) ^ n) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    have hp : (0 : ℝ) < (1 / 10 : ℝ) ^ n := by positivity
    rw [pow_succ]; linarith

private theorem oPowSucc_strictAnti : StrictAnti (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) :=
  fun _ _ h ↦ oPow_strictAnti (Nat.add_lt_add_right h 1)

private theorem tendsto_oPow : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- `OrderRegHalfSet` is closed in `ℝ`. -/
theorem isClosed_orderRegHalfSet : IsClosed OrderRegHalfSet := by
  have hA : IsClosed (range oAVec ∪ {oXStarVec}) := by
    have htA : Tendsto oAVec atTop (𝓝 oXStarVec) := by
      change Tendsto (fun n : ℕ ↦ -(1 / 10 : ℝ) ^ (n + 1)) atTop (𝓝 0)
      simpa only [Function.comp_def, neg_zero] using
        (tendsto_oPow.comp (tendsto_add_atTop_nat 1)).neg
    simpa [Set.union_singleton] using htA.isCompact_insert_range.isClosed
  have hQ : IsClosed (range oQVec ∪ {oXStarVec}) := by
    have htQ : Tendsto oQVec atTop (𝓝 oXStarVec) := by
      change Tendsto (fun k : ℕ ↦ (1 / 10 : ℝ) ^ k) atTop (𝓝 0)
      exact tendsto_oPow
    simpa [Set.union_singleton] using htQ.isCompact_insert_range.isClosed
  exact hA.union hQ

/-- Carrier of one half of the order-regular continuity counterexample. -/
@[ext]
structure OrderRegHalf : Type where
  /-- Underlying point in `OrderRegHalfSet`. -/
  toSub : OrderRegHalfSet

/-- Euclidean metric on `OrderRegHalf` induced from `ℝ`. -/
instance instMetricSpaceOrderRegHalf : MetricSpace OrderRegHalf :=
  MetricSpace.induced (fun x : OrderRegHalf ↦ (x.toSub : ℝ))
    (fun _ _ h ↦ OrderRegHalf.ext (Subtype.ext h)) inferInstance

private theorem dist_orderRegHalf_eq (x y : OrderRegHalf) :
    dist x y = |(x.toSub : ℝ) - (y.toSub : ℝ)| :=
  rfl

/-- Completeness of `OrderRegHalf` inherited from closedness of `OrderRegHalfSet`. -/
instance instCompleteSpaceOrderRegHalf : CompleteSpace OrderRegHalf :=
  Metric.complete_of_cauchySeq_tendsto fun {u} hu ↦ by
    have hcu : CauchySeq (fun n ↦ (u n).toSub) := by
      rw [Metric.cauchySeq_iff] at hu ⊢; exact hu
    have : CompleteSpace OrderRegHalfSet := isClosed_orderRegHalfSet.completeSpace_coe
    rcases cauchySeq_tendsto_of_complete hcu with ⟨L, hL⟩
    have hdt : Tendsto (fun n ↦ dist (u n).toSub L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hL
    exact ⟨⟨L⟩, tendsto_iff_dist_tendsto_zero.mpr hdt⟩

/-- Approximating point `-(1/10)^(n+1)` in `OrderRegHalf`. -/
noncomputable def oA (n : ℕ) : OrderRegHalf :=
  ⟨⟨oAVec n, mem_orderRegHalfSet_iff.mpr (Or.inl ⟨n, rfl⟩)⟩⟩

/-- Limit point `0` in `OrderRegHalf`. -/
noncomputable def oXStar : OrderRegHalf :=
  ⟨⟨oXStarVec, mem_orderRegHalfSet_iff.mpr (Or.inr (Or.inl rfl))⟩⟩

/-- Positive branch point `(1/10)^k` in `OrderRegHalf`. -/
noncomputable def oQ (k : ℕ) : OrderRegHalf :=
  ⟨⟨oQVec k, mem_orderRegHalfSet_iff.mpr (Or.inr (Or.inr ⟨k, rfl⟩))⟩⟩

@[simp] private theorem oA_val (n : ℕ) : (oA n).toSub.1 = oAVec n := rfl
@[simp] private theorem oXStar_val : oXStar.toSub.1 = oXStarVec := rfl
@[simp] private theorem oQ_val (k : ℕ) : (oQ k).toSub.1 = oQVec k := rfl

private theorem oA_lt_zero (n : ℕ) : (oA n).toSub.1 < 0 := by
  simp only [oA_val, oAVec]; linarith [oPow_pos n]

private theorem oQ_pos (k : ℕ) : (0 : ℝ) < (oQ k).toSub.1 := by
  simp only [oQ_val, oQVec]; positivity

private theorem oA_le_one (n : ℕ) : -(1 / 10 : ℝ) ≤ (oA n).toSub.1 ∧ (oA n).toSub.1 < 0 := by
  have hle : (1 / 10 : ℝ) ^ (n + 1) ≤ 1 / 10 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1) (Nat.succ_pos n)
  simp only [oA_val, oAVec]
  exact ⟨by linarith, by linarith [oPow_pos n]⟩

private theorem oQ_le_one (k : ℕ) : (0 : ℝ) < (oQ k).toSub.1 ∧ (oQ k).toSub.1 ≤ 1 := by
  simp only [oQ_val, oQVec]
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem orderRegHalf_bounds (x : OrderRegHalf) :
    -(1 / 10 : ℝ) ≤ (x.toSub : ℝ) ∧ (x.toSub : ℝ) ≤ 1 := by
  rcases mem_orderRegHalfSet_iff.mp x.toSub.2 with ⟨n, hn⟩ | hn | ⟨k, hk⟩
  · have h1 := oA_le_one n
    have heq : (x.toSub : ℝ) = oAVec n := hn.symm
    rw [heq]; exact ⟨h1.1, h1.2.le.trans zero_le_one⟩
  · have heq : (x.toSub : ℝ) = oXStarVec := hn
    rw [heq, oXStarVec]; norm_num
  · have h1 := oQ_le_one k
    rw [oQ_val] at h1
    have heq : (x.toSub : ℝ) = oQVec k := hk.symm
    rw [heq]; exact ⟨by linarith [h1.1], h1.2⟩

private theorem oA_inj {m n : ℕ} (h : oA m = oA n) : m = n := oPowSucc_strictAnti.injective (by
  have hv := congrArg (fun p : OrderRegHalf ↦ p.toSub.1) h
  simp only [oA_val, oAVec] at hv; linarith)

private theorem oQ_inj {m n : ℕ} (h : oQ m = oQ n) : m = n := oPow_strictAnti.injective (by
  have hv := congrArg (fun p : OrderRegHalf ↦ p.toSub.1) h
  simp only [oQ_val, oQVec] at hv; exact hv)

private theorem oA_ne_oXStar (n : ℕ) : oA n ≠ oXStar := fun h ↦ by
  have hv := congrArg (fun p : OrderRegHalf ↦ p.toSub.1) h
  have h1 := oA_lt_zero n
  rw [hv, oXStar_val, oXStarVec] at h1
  linarith

private theorem oA_ne_oQ (n k : ℕ) : oA n ≠ oQ k := fun h ↦ by
  have hv := congrArg (fun p : OrderRegHalf ↦ p.toSub.1) h
  have h1 := oA_lt_zero n
  have h2 := oQ_pos k
  linarith

private theorem oXStar_ne_oQ (k : ℕ) : oXStar ≠ oQ k := fun h ↦ by
  have hv := congrArg (fun p : OrderRegHalf ↦ p.toSub.1) h
  have h2 := oQ_pos k
  rw [← hv, oXStar_val, oXStarVec] at h2
  linarith

private theorem halfCases (x : OrderRegHalf) :
    (∃ n, x = oA n) ∨ x = oXStar ∨ (∃ k, x = oQ k) := by
  rcases mem_orderRegHalfSet_iff.mp x.toSub.2 with ⟨n, hn⟩ | hn | ⟨k, hk⟩
  · exact Or.inl ⟨n, OrderRegHalf.ext (Subtype.ext hn.symm)⟩
  · exact Or.inr (Or.inl (OrderRegHalf.ext (Subtype.ext hn)))
  · exact Or.inr (Or.inr ⟨k, OrderRegHalf.ext (Subtype.ext hk.symm)⟩)

private inductive HalfCode : Type
  | a (n : ℕ) | xStar | q (k : ℕ)

private theorem branch_oA {x : OrderRegHalf} (h : (x.toSub : ℝ) < 0) : ∃ n, x = oA n := by
  rcases halfCases x with hx | rfl | ⟨k, rfl⟩
  · exact hx
  · exfalso; norm_num [oXStarVec] at h
  · exfalso; linarith [oQ_pos k]

private theorem branch_oQ {x : OrderRegHalf} (h : (0 : ℝ) < x.toSub) : ∃ k, x = oQ k := by
  rcases halfCases x with ⟨n, rfl⟩ | rfl | hx
  · exfalso; linarith [oA_lt_zero n]
  · exfalso; norm_num [oXStarVec] at h
  · exact hx

private noncomputable def encodeHalf (x : OrderRegHalf) : HalfCode := by
  classical
  exact if ha : (x.toSub : ℝ) < 0 then .a (branch_oA ha).choose
  else if hq : (0 : ℝ) < x.toSub then .q (branch_oQ hq).choose
  else .xStar

@[simp] private theorem encodeHalf_oA (n : ℕ) : encodeHalf (oA n) = .a n := by
  classical
  have ha : ((oA n).toSub : ℝ) < 0 := oA_lt_zero n
  simp only [encodeHalf, ha, ↓reduceDIte]
  exact congrArg HalfCode.a (oA_inj (branch_oA ha).choose_spec.symm)

@[simp] private theorem encodeHalf_oXStar : encodeHalf oXStar = .xStar := by
  classical
  simp only [encodeHalf, show ¬ (oXStar.toSub : ℝ) < 0 by norm_num [oXStarVec],
    show ¬ (0 : ℝ) < oXStar.toSub by norm_num [oXStarVec], ↓reduceDIte]

@[simp] private theorem encodeHalf_oQ (k : ℕ) : encodeHalf (oQ k) = .q k := by
  classical
  have ha : ¬ ((oQ k).toSub : ℝ) < 0 := by linarith [oQ_pos k]
  have hq : (0 : ℝ) < (oQ k).toSub := oQ_pos k
  simp only [encodeHalf, ha, hq, ↓reduceDIte]
  exact congrArg HalfCode.q (oQ_inj (branch_oQ hq).choose_spec.symm)

/-- Monotone discontinuous self-map `halfG` on `OrderRegHalf`. -/
noncomputable def halfG (x : OrderRegHalf) : OrderRegHalf :=
  match encodeHalf x with
  | .a n => oA n
  | .xStar => oQ 0
  | .q k => oQ (k + 1)

/-- Discontinuous self-map `halfF` on `OrderRegHalf`. -/
noncomputable def halfF (x : OrderRegHalf) : OrderRegHalf :=
  match encodeHalf x with
  | .a n => oA (n + 1)
  | .xStar => oQ 1
  | .q k => oQ (k + 2)

@[simp] theorem halfG_oA (n : ℕ) : halfG (oA n) = oA n := by simp [halfG]
@[simp] theorem halfG_oXStar : halfG oXStar = oQ 0 := by simp [halfG]
@[simp] theorem halfG_oQ (k : ℕ) : halfG (oQ k) = oQ (k + 1) := by simp [halfG]

@[simp] theorem halfF_oA (n : ℕ) : halfF (oA n) = oA (n + 1) := by simp [halfF]
@[simp] theorem halfF_oXStar : halfF oXStar = oQ 1 := by simp [halfF]
@[simp] theorem halfF_oQ (k : ℕ) : halfF (oQ k) = oQ (k + 2) := by simp [halfF]

/-- Chain-below-antichain order relation on `OrderRegHalf`: `oA 0 < oA 1 < ...` lies strictly below
`oXStar` and every `oQ k`, while `oXStar` and all `oQ k` are mutually incomparable. -/
instance instLEOrderRegHalf : LE OrderRegHalf where
  le x y := x = y ∨ (∃ m n : ℕ, x = oA m ∧ y = oA n ∧ m ≤ n) ∨
    ((∃ m : ℕ, x = oA m) ∧ (y = oXStar ∨ ∃ k : ℕ, y = oQ k))

/-- Partial-order instance on `OrderRegHalf`. -/
instance instPartialOrderOrderRegHalf : PartialOrder OrderRegHalf where
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨⟨m, rfl⟩, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨n', p, hn, rfl, hnp⟩ | ⟨⟨n', _⟩, hz⟩
      · exact Or.inr (Or.inl ⟨m, n, rfl, rfl, hmn⟩)
      · exact Or.inr (Or.inl ⟨m, p, rfl, rfl, hmn.trans (by rw [oA_inj hn]; exact hnp)⟩)
      · exact Or.inr (Or.inr ⟨⟨m, rfl⟩, hz⟩)
    · rcases hyz with rfl | ⟨n', p, hn, _, _⟩ | ⟨⟨n', hn⟩, _⟩
      · exact Or.inr (Or.inr ⟨⟨m, rfl⟩, hy⟩)
      · rcases hy with rfl | ⟨k, rfl⟩
        · exact (oA_ne_oXStar n' hn.symm).elim
        · exact (oA_ne_oQ n' k hn.symm).elim
      · rcases hy with rfl | ⟨k, rfl⟩
        · exact (oA_ne_oXStar n' hn.symm).elim
        · exact (oA_ne_oQ n' k hn.symm).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨⟨m, rfl⟩, hy⟩
    · rfl
    · rcases hyx with heq | ⟨n', m', hn, hm, hnm'⟩ | ⟨_, hx⟩
      · exact heq.symm
      · rw [← oA_inj hn, ← oA_inj hm] at hnm'; rw [Nat.le_antisymm hmn hnm']
      · rcases hx with hx | ⟨k, hx⟩
        · exact (oA_ne_oXStar m hx).elim
        · exact (oA_ne_oQ m k hx).elim
    · rcases hyx with heq | ⟨n', _, hn', _, _⟩ | ⟨⟨n', hn⟩, _⟩
      · exact heq.symm
      · rcases hy with rfl | ⟨k, rfl⟩
        · exact (oA_ne_oXStar n' hn'.symm).elim
        · exact (oA_ne_oQ n' k hn'.symm).elim
      · rcases hy with rfl | ⟨k, rfl⟩
        · exact (oA_ne_oXStar n' hn.symm).elim
        · exact (oA_ne_oQ n' k hn.symm).elim

private theorem oA_le_oA_iff {m n : ℕ} : oA m ≤ oA n ↔ m ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨m, n, rfl, rfl, h⟩)⟩
  rcases h with heq | ⟨m', n', hm, hn, hmn⟩ | ⟨_, hx⟩
  · rw [oA_inj heq]
  · rw [oA_inj hm, oA_inj hn]; exact hmn
  · rcases hx with hx | ⟨k, hx⟩
    · exact (oA_ne_oXStar n hx).elim
    · exact (oA_ne_oQ n k hx).elim

private theorem oA_le_oXStar (m : ℕ) : oA m ≤ oXStar :=
  Or.inr (Or.inr ⟨⟨m, rfl⟩, Or.inl rfl⟩)

private theorem oA_le_oQ (m k : ℕ) : oA m ≤ oQ k :=
  Or.inr (Or.inr ⟨⟨m, rfl⟩, Or.inr ⟨k, rfl⟩⟩)

private theorem le_oQ_iff {x : OrderRegHalf} {k : ℕ} :
    x ≤ oQ k ↔ x = oQ k ∨ ∃ m : ℕ, x = oA m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | ⟨m, _, rfl, hq, _⟩ | ⟨hx, _⟩
    · exact Or.inl rfl
    · exact (oA_ne_oQ _ k hq.symm).elim
    · exact Or.inr hx
  · rcases h with rfl | ⟨m, rfl⟩
    · exact le_rfl
    · exact oA_le_oQ m k

private theorem oQ_le_iff {k : ℕ} {x : OrderRegHalf} : oQ k ≤ x ↔ x = oQ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rcases h with rfl | ⟨m, _, hm, _, _⟩ | ⟨⟨m, hm⟩, _⟩
  · rfl
  · exact (oA_ne_oQ m k hm.symm).elim
  · exact (oA_ne_oQ m k hm.symm).elim

private theorem oXStar_le_iff {x : OrderRegHalf} : oXStar ≤ x ↔ x = oXStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rcases h with rfl | ⟨m, _, hm, _, _⟩ | ⟨⟨m, hm⟩, _⟩
  · rfl
  · exact (oA_ne_oXStar m hm.symm).elim
  · exact (oA_ne_oXStar m hm.symm).elim

private theorem monotone_halfG : Monotone halfG := by
  rintro x y (rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨⟨m, rfl⟩, hy⟩)
  · exact le_rfl
  · rw [halfG_oA, halfG_oA]; exact oA_le_oA_iff.mpr hmn
  · rw [halfG_oA]
    rcases hy with rfl | ⟨k, rfl⟩
    · rw [halfG_oXStar]; exact oA_le_oQ m 0
    · rw [halfG_oQ]; exact oA_le_oQ m (k + 1)

private theorem halfG_commutes_halfF (x : OrderRegHalf) : halfG (halfF x) = halfF (halfG x) := by
  rcases halfCases x with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩ <;> simp

private theorem range_halfF_subset_range_halfG : range halfF ⊆ range halfG := by
  rintro _ ⟨x, rfl⟩
  rcases halfCases x with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩
  · exact ⟨oA (n + 1), by simp⟩
  · exact ⟨oQ 0, by simp⟩
  · exact ⟨oQ (k + 1), by simp⟩

private theorem halfF_ne_halfG (x : OrderRegHalf) : halfF x ≠ halfG x := by
  rcases halfCases x with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩
  · intro h; simp only [halfF_oA, halfG_oA] at h; exact Nat.succ_ne_self n (oA_inj h)
  · intro h; simp only [halfF_oXStar, halfG_oXStar] at h; exact absurd (oQ_inj h) (by omega)
  · intro h; simp only [halfF_oQ, halfG_oQ] at h; exact absurd (oQ_inj h) (by omega)

private theorem dist_oA_oA (m n : ℕ) :
    dist (oA m) (oA n) = |(1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)| := by
  rw [dist_orderRegHalf_eq, oA_val, oA_val, oAVec, oAVec]
  rw [show -(1 / 10 : ℝ) ^ (m + 1) - -(1 / 10 : ℝ) ^ (n + 1) =
    -((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by ring, abs_neg]

private theorem dist_oA_oXStar (n : ℕ) : dist (oA n) oXStar = (1 / 10 : ℝ) ^ (n + 1) := by
  rw [dist_orderRegHalf_eq, oA_val, oXStar_val, oAVec, oXStarVec, sub_zero, abs_neg,
    abs_of_pos (oPow_pos n)]

private theorem dist_oA_oQ (n k : ℕ) :
    dist (oA n) (oQ k) = (1 / 10 : ℝ) ^ (n + 1) + (1 / 10 : ℝ) ^ k := by
  have hp1 : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := oPow_pos n
  have hp2 : (0 : ℝ) < (1 / 10 : ℝ) ^ k := by positivity
  rw [dist_orderRegHalf_eq, oA_val, oQ_val, oAVec, oQVec,
    show -(1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ k =
      -((1 / 10 : ℝ) ^ (n + 1) + (1 / 10 : ℝ) ^ k) by ring,
    abs_neg, abs_of_pos (by linarith)]

private theorem dist_oQ_oQ (m n : ℕ) :
    dist (oQ m) (oQ n) = |(1 / 10 : ℝ) ^ m - (1 / 10 : ℝ) ^ n| := by
  rw [dist_orderRegHalf_eq, oQ_val, oQ_val, oQVec, oQVec]

private theorem dist_oXStar_oQ (k : ℕ) : dist oXStar (oQ k) = (1 / 10 : ℝ) ^ k := by
  have hp : (0 : ℝ) < (1 / 10 : ℝ) ^ k := by positivity
  rw [dist_orderRegHalf_eq, oXStar_val, oQ_val, oXStarVec, oQVec, zero_sub, abs_neg,
    abs_of_pos hp]

private theorem not_continuous_halfG : ¬ Continuous halfG ∧ ¬ SeqContinuous halfG := by
  have hlim : Tendsto oA atTop (𝓝 oXStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_def, dist_oA_oXStar] using
      tendsto_oPow.comp (tendsto_add_atTop_nat 1)
  have hnot : ¬ Tendsto (fun n ↦ halfG (oA n)) atTop (𝓝 (halfG oXStar)) := by
    intro h
    have hdist : Tendsto (fun n ↦ dist (halfG (oA n)) (halfG oXStar)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h
    have hge : ∀ n, (1 : ℝ) ≤ dist (halfG (oA n)) (halfG oXStar) := fun n ↦ by
      rw [halfG_oA, halfG_oXStar, dist_oA_oQ, pow_zero]
      linarith [oPow_pos n]
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdist (Eventually.of_forall hge)
    norm_num at h0
  exact ⟨fun hc ↦ hnot ((hc.tendsto oXStar).comp hlim), fun hsc ↦ hnot (hsc hlim)⟩

private theorem halfG_inj : Function.Injective halfG := by
  intro a b hab
  rcases halfCases a with ⟨m, rfl⟩ | rfl | ⟨m, rfl⟩ <;>
    rcases halfCases b with ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩ <;>
    simp only [halfG_oA, halfG_oXStar, halfG_oQ] at hab
  · rw [oA_inj hab]
  · exact (oA_ne_oQ m 0 hab).elim
  · exact (oA_ne_oQ m (n + 1) hab).elim
  · exact (oA_ne_oQ n 0 hab.symm).elim
  · rfl
  · exfalso; have h0 := oQ_inj hab; omega
  · exact (oA_ne_oQ n (m + 1) hab.symm).elim
  · exfalso; have h0 := oQ_inj hab; omega
  · have h0 := oQ_inj hab; rw [show m = n by omega]

private theorem halfG_le_cases {u v : OrderRegHalf} (h : halfG u ≤ halfG v) :
    u = v ∨ (∃ m n : ℕ, u = oA m ∧ v = oA n ∧ m ≤ n) ∨
      (∃ m : ℕ, u = oA m ∧ (v = oXStar ∨ ∃ k : ℕ, v = oQ k)) := by
  have hgu_oA : ∀ m (w : OrderRegHalf), halfG w = oA m → w = oA m := by
    intro m w hw
    rcases halfCases w with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩
    · rw [halfG_oA] at hw; rw [oA_inj hw]
    · rw [halfG_oXStar] at hw; exact (oA_ne_oQ m 0 hw.symm).elim
    · rw [halfG_oQ] at hw; exact (oA_ne_oQ m (k + 1) hw.symm).elim
  have hgv_not_xStar : ∀ (w : OrderRegHalf), halfG w ≠ oXStar := by
    intro w hw
    rcases halfCases w with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩
    · rw [halfG_oA] at hw; exact oA_ne_oXStar n hw
    · rw [halfG_oXStar] at hw; exact oXStar_ne_oQ 0 hw.symm
    · rw [halfG_oQ] at hw; exact oXStar_ne_oQ (k + 1) hw.symm
  have hgv_oQ : ∀ k (w : OrderRegHalf), halfG w = oQ k → w = oXStar ∨ ∃ j : ℕ, w = oQ j := by
    intro k w hw
    rcases halfCases w with ⟨n, rfl⟩ | rfl | ⟨j, rfl⟩
    · rw [halfG_oA] at hw; exact (oA_ne_oQ n k hw).elim
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  rcases h with heq | ⟨m, n, hgu, hgv, hmn⟩ | ⟨⟨m, hgu⟩, hgv⟩
  · exact Or.inl (halfG_inj heq)
  · exact Or.inr (Or.inl ⟨m, n, hgu_oA m u hgu, hgu_oA n v hgv, hmn⟩)
  · rcases hgv with hx | ⟨k, hk⟩
    · exact (hgv_not_xStar v hx).elim
    · exact Or.inr (Or.inr ⟨m, hgu_oA m u hgu, hgv_oQ k v hk⟩)

private theorem halfF_le_of_halfG_le {u v : OrderRegHalf} (h : halfG u ≤ halfG v) :
    halfF u ≤ halfF v := by
  rcases halfG_le_cases h with rfl | ⟨m, n, rfl, rfl, hmn⟩ | ⟨m, rfl, hv⟩
  · exact le_rfl
  · rw [halfF_oA, halfF_oA]; exact oA_le_oA_iff.mpr (by omega)
  · rw [halfF_oA]
    rcases hv with rfl | ⟨k, rfl⟩
    · rw [halfF_oXStar]; exact oA_le_oQ (m + 1) 1
    · rw [halfF_oQ]; exact oA_le_oQ (m + 1) (k + 2)

private theorem dist_halfF_le_of_halfG_le {u v : OrderRegHalf} (h : halfG u ≤ halfG v) :
    dist (halfF u) (halfF v) ≤ (1 / 8 : ℝ) * dist (halfG u) (halfG v) := by
  rcases halfG_le_cases h with rfl | ⟨m, n, rfl, rfl, _⟩ | ⟨m, rfl, hv⟩
  · simp only [dist_self, mul_zero, le_refl]
  · rw [halfF_oA, halfF_oA, halfG_oA, halfG_oA, dist_oA_oA, dist_oA_oA,
      show (1 / 10 : ℝ) ^ (m + 1 + 1) - (1 / 10 : ℝ) ^ (n + 1 + 1) =
        (1 / 10 : ℝ) * ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1)) by
        rw [pow_succ', pow_succ']; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith [abs_nonneg ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1))]
  · rcases hv with rfl | ⟨k, rfl⟩
    · rw [halfF_oA, halfF_oXStar, halfG_oA, halfG_oXStar, dist_oA_oQ, dist_oA_oQ]
      have hpow : (1 / 10 : ℝ) ^ (m + 1 + 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1) := by
        rw [pow_succ']
      have h10 : (1 / 10 : ℝ) ^ 1 = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ 0 := by norm_num
      have hnn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (m + 1) + (1 / 10 : ℝ) ^ 0 := by positivity
      linarith
    · rw [halfF_oA, halfF_oQ, halfG_oA, halfG_oQ, dist_oA_oQ, dist_oA_oQ]
      have h1 : (1 / 10 : ℝ) ^ (m + 1 + 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1) := by
        rw [pow_succ']
      have h2 : (1 / 10 : ℝ) ^ (k + 2) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) := by
        rw [pow_succ']
      have hnn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (m + 1) + (1 / 10 : ℝ) ^ (k + 1) := by positivity
      linarith

private theorem eq_oA_of_dist_lt (m : ℕ) {y : OrderRegHalf}
    (hy : dist y (oA m) < (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1)) : y = oA m := by
  have hp : (0 : ℝ) < (1 / 10 : ℝ) ^ (m + 1) := oPow_pos m
  rcases halfCases y with ⟨n, rfl⟩ | rfl | ⟨k, rfl⟩
  · by_cases hmn : n = m
    · rw [hmn]
    · exfalso; rw [dist_oA_oA] at hy
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hle : (1 / 10 : ℝ) ^ m ≤ (1 / 10 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
        have h10 : (1 / 10 : ℝ) ^ (m + 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ m := by rw [pow_succ']
        have hgap : (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1) ≤
            (1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ (m + 1) := by linarith
        linarith [le_abs_self ((1 / 10 : ℝ) ^ (n + 1) - (1 / 10 : ℝ) ^ (m + 1))]
      · have hle : (1 / 10 : ℝ) ^ (n + 1) ≤ (1 / 10 : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hgt 1)
        have h10 : (1 / 10 : ℝ) ^ (m + 2) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1) := by
          rw [pow_succ']
        have hgap : (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1) ≤
            (1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1) := by linarith
        rw [abs_sub_comm] at hy
        linarith [le_abs_self ((1 / 10 : ℝ) ^ (m + 1) - (1 / 10 : ℝ) ^ (n + 1))]
  · exfalso; rw [dist_comm, dist_oA_oXStar] at hy; linarith
  · exfalso; rw [dist_comm, dist_oA_oQ] at hy
    have hq : (0 : ℝ) < (1 / 10 : ℝ) ^ k := by positivity
    linarith

private theorem eq_oQ_of_dist_lt (k : ℕ) {y : OrderRegHalf}
    (hy : dist y (oQ k) < (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) : y = oQ k := by
  have hp : (0 : ℝ) < (1 / 10 : ℝ) ^ k := by positivity
  have h10k : (1 / 10 : ℝ) ^ (k + 1) = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ k := by rw [pow_succ']
  rcases halfCases y with ⟨n, rfl⟩ | rfl | ⟨j, rfl⟩
  · exfalso; rw [dist_oA_oQ] at hy
    have ha : (0 : ℝ) < (1 / 10 : ℝ) ^ (n + 1) := oPow_pos n
    linarith
  · exfalso; rw [dist_oXStar_oQ] at hy; linarith
  · by_cases hjk : j = k
    · rw [hjk]
    · exfalso; rw [dist_oQ_oQ] at hy
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : (1 / 10 : ℝ) ^ (k - 1) ≤ (1 / 10 : ℝ) ^ j :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h10k' : (1 / 10 : ℝ) ^ k = (1 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hgap : (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) ≤
            (1 / 10 : ℝ) ^ j - (1 / 10 : ℝ) ^ k := by linarith
        linarith [le_abs_self ((1 / 10 : ℝ) ^ j - (1 / 10 : ℝ) ^ k)]
      · have hle : (1 / 10 : ℝ) ^ j ≤ (1 / 10 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt
        have hgap : (9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1) ≤
            (1 / 10 : ℝ) ^ k - (1 / 10 : ℝ) ^ j := by linarith
        rw [abs_sub_comm] at hy
        linarith [le_abs_self ((1 / 10 : ℝ) ^ k - (1 / 10 : ℝ) ^ j)]

/-- `OrderRegHalf` satisfies `IsCoupledOrderRegular`. -/
theorem isCoupledOrderRegular_orderRegHalf :
    CoupledMixedMonotone.IsCoupledOrderRegular OrderRegHalf := by
  refine ⟨fun u hu L hlim n ↦ ?_, fun v hv L hlim n ↦ ?_⟩
  · rcases halfCases L with ⟨m, rfl⟩ | rfl | ⟨k, rfl⟩
    · have hev : ∃ N, ∀ j ≥ N, u j = oA m := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim)
          ((9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1)) (by positivity)
        exact ⟨N, fun j hj ↦ eq_oA_of_dist_lt m (hN j hj)⟩
      rcases hev with ⟨N, hN⟩
      exact (hu (le_max_left n N)).trans_eq (hN (max n N) (le_max_right n N))
    · rcases halfCases (u n) with ⟨m, hm⟩ | hm | ⟨k, hk⟩
      · rw [hm]; exact oA_le_oXStar m
      · rw [hm]
      · exfalso
        have hconst : ∀ j ≥ n, u j = oQ k := fun j hj ↦
          oQ_le_iff.mp (hk ▸ hu hj)
        have hlimQ : Tendsto u atTop (𝓝 (oQ k)) :=
          tendsto_atTop_of_eventually_const hconst
        exact oXStar_ne_oQ k (tendsto_nhds_unique hlim hlimQ)
    · have hev : ∃ N, ∀ j ≥ N, u j = oQ k := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim)
          ((9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) (by positivity)
        exact ⟨N, fun j hj ↦ eq_oQ_of_dist_lt k (hN j hj)⟩
      rcases hev with ⟨N, hN⟩
      exact (hu (le_max_left n N)).trans_eq (hN (max n N) (le_max_right n N))
  · rcases halfCases L with ⟨m, rfl⟩ | rfl | ⟨k, rfl⟩
    · have hev : ∃ N, ∀ j ≥ N, v j = oA m := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim)
          ((9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (m + 1)) (by positivity)
        exact ⟨N, fun j hj ↦ eq_oA_of_dist_lt m (hN j hj)⟩
      rcases hev with ⟨N, hN⟩
      exact (hN (max n N) (le_max_right n N)).symm.trans_le (hv (le_max_left n N))
    · have hnotA : ∀ j m, v j ≠ oA m := by
        intro j m hjm
        have hge : ∀ i ≥ j, (1 / 10 : ℝ) ^ (m + 1) ≤ dist (v i) oXStar := by
          intro i hi
          have hle : v i ≤ oA m := hjm ▸ hv hi
          rcases hle with heq | ⟨m', n', hm', hn', hmn'⟩ | ⟨_, hx⟩
          · rw [heq, dist_oA_oXStar]
          · rw [hm', dist_oA_oXStar]
            have hle_m : m' ≤ m := by rw [← oA_inj hn'] at hmn'; exact hmn'
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hle_m 1)
          · rcases hx with hx | ⟨k, hx⟩
            · exact (oA_ne_oXStar m hx).elim
            · exact (oA_ne_oQ m k hx).elim
        have hdist : Tendsto (fun i ↦ dist (v i) oXStar) atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hlim
        have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdist
          (Filter.eventually_atTop.mpr ⟨j, hge⟩)
        linarith [oPow_pos m]
      rcases halfCases (v n) with ⟨m, hm⟩ | hm | ⟨k, hk⟩
      · exact (hnotA n m hm).elim
      · rw [hm]
      · exfalso
        have hconst : ∀ j ≥ n, v j = oQ k := by
          intro j hj
          rcases le_oQ_iff.mp (hk ▸ hv hj) with hq | ⟨m, hm⟩
          · exact hq
          · exact (hnotA j m hm).elim
        have hlimQ : Tendsto v atTop (𝓝 (oQ k)) :=
          tendsto_atTop_of_eventually_const hconst
        exact oXStar_ne_oQ k (tendsto_nhds_unique hlim hlimQ)
    · have hev : ∃ N, ∀ j ≥ N, v j = oQ k := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim)
          ((9 / 10 : ℝ) * (1 / 10 : ℝ) ^ (k + 1)) (by positivity)
        exact ⟨N, fun j hj ↦ eq_oQ_of_dist_lt k (hN j hj)⟩
      rcases hev with ⟨N, hN⟩
      exact (hN (max n N) (le_max_right n N)).symm.trans_le (hv (le_max_left n N))

end OrderRegularHalfSpace

section OrderRegDiscontSpaceConstruction

/-- Two-copy disjoint union of `OrderRegHalf`: the `false` copy preserves the partial order of
`OrderRegHalf`, while the `true` copy reverses it and translates the metric embedding by `100`. -/
@[ext]
structure OrderRegDiscontSpace : Type where
  /-- Component selector (`false` for original order, `true` for reversed order). -/
  side : Bool
  /-- Point in `OrderRegHalf`. -/
  pt : OrderRegHalf

/-- Injectivity of the real-line embedding on `OrderRegDiscontSpace`. -/
theorem ordRegToReal_inj {x y : OrderRegDiscontSpace}
    (h : (if x.side then (x.pt.toSub : ℝ) + 100 else (x.pt.toSub : ℝ)) =
      if y.side then (y.pt.toSub : ℝ) + 100 else (y.pt.toSub : ℝ)) : x = y := by
  rcases x with ⟨s₁, p₁⟩
  rcases y with ⟨s₂, p₂⟩
  have h1 := orderRegHalf_bounds p₁
  have h2 := orderRegHalf_bounds p₂
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact OrderRegDiscontSpace.ext rfl (OrderRegHalf.ext (Subtype.ext h))
  · exfalso; linarith
  · exfalso; linarith
  · exact OrderRegDiscontSpace.ext rfl (OrderRegHalf.ext (Subtype.ext (by linarith)))

/-- Metric on `OrderRegDiscontSpace` induced by embedding the two copies of `OrderRegHalf` into `ℝ`
separated by translation by `100`. -/
instance instMetricSpaceOrderRegDiscontSpace : MetricSpace OrderRegDiscontSpace :=
  MetricSpace.induced
    (fun x : OrderRegDiscontSpace ↦ if x.side then (x.pt.toSub : ℝ) + 100 else (x.pt.toSub : ℝ))
    (fun _ _ h ↦ ordRegToReal_inj h) inferInstance

private theorem dist_ordReg_same (s : Bool) (a b : OrderRegHalf) :
    dist (⟨s, a⟩ : OrderRegDiscontSpace) ⟨s, b⟩ = dist a b := by
  cases s
  · rfl
  · change dist ((a.toSub : ℝ) + 100) ((b.toSub : ℝ) + 100) = dist (a.toSub : ℝ) (b.toSub : ℝ)
    rw [Real.dist_eq, Real.dist_eq,
      show (a.toSub : ℝ) + 100 - ((b.toSub : ℝ) + 100) = (a.toSub : ℝ) - (b.toSub : ℝ) by ring]

private theorem dist_ordReg_diff {x y : OrderRegDiscontSpace} (hne : x.side ≠ y.side) :
    (98 : ℝ) ≤ dist x y := by
  rcases x with ⟨sx, px⟩
  rcases y with ⟨sy, py⟩
  dsimp only at hne
  have hx := orderRegHalf_bounds px
  have hy := orderRegHalf_bounds py
  cases sx <;> cases sy
  · exact (hne rfl).elim
  · change (98 : ℝ) ≤ dist (px.toSub : ℝ) ((py.toSub : ℝ) + 100)
    rw [Real.dist_eq, abs_sub_comm]
    exact (show (98 : ℝ) ≤ (py.toSub : ℝ) + 100 - (px.toSub : ℝ) by linarith).trans
      (le_abs_self _)
  · change (98 : ℝ) ≤ dist ((px.toSub : ℝ) + 100) (py.toSub : ℝ)
    rw [Real.dist_eq]
    exact (show (98 : ℝ) ≤ (px.toSub : ℝ) + 100 - (py.toSub : ℝ) by linarith).trans
      (le_abs_self _)
  · exact (hne rfl).elim

/-- Completeness of `OrderRegDiscontSpace` inherited from completeness of `OrderRegHalf` and the
separation between its two components. -/
instance instCompleteSpaceOrderRegDiscontSpace : CompleteSpace OrderRegDiscontSpace :=
  Metric.complete_of_cauchySeq_tendsto fun {u} hu ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hside : ∀ n ≥ N, (u n).side = (u N).side := by
      intro n hn
      by_contra hne
      linarith [hN n hn N le_rfl, dist_ordReg_diff hne]
    have hcu : CauchySeq (fun k ↦ (u (k + N)).pt) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hm_eq : u (m + N) = ⟨(u N).side, (u (m + N)).pt⟩ :=
        OrderRegDiscontSpace.ext (hside _ (Nat.le_add_left N m)) rfl
      have hn_eq : u (n + N) = ⟨(u N).side, (u (n + N)).pt⟩ :=
        OrderRegDiscontSpace.ext (hside _ (Nat.le_add_left N n)) rfl
      have hd := hM (m + N) (by omega) (n + N) (by omega)
      rwa [hm_eq, hn_eq, dist_ordReg_same] at hd
    rcases cauchySeq_tendsto_of_complete hcu with ⟨L, hL⟩
    refine ⟨⟨(u N).side, L⟩, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    rw [← tendsto_add_atTop_iff_nat N]
    have hdt : Tendsto (fun k ↦ dist (u (k + N)).pt L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hL
    refine hdt.congr fun k ↦ ?_
    have hk_eq : u (k + N) = ⟨(u N).side, (u (k + N)).pt⟩ :=
      OrderRegDiscontSpace.ext (hside _ (Nat.le_add_left N k)) rfl
    rw [hk_eq, dist_ordReg_same]

/-- Componentwise order on `OrderRegDiscontSpace`, preserving order on `false` and reversing order
on `true`. -/
instance instLEOrderRegDiscontSpace : LE OrderRegDiscontSpace where
  le x y := (x.side = false ∧ y.side = false ∧ x.pt ≤ y.pt) ∨
    (x.side = true ∧ y.side = true ∧ y.pt ≤ x.pt)

/-- Partial-order instance on `OrderRegDiscontSpace`. -/
instance instPartialOrderOrderRegDiscontSpace : PartialOrder OrderRegDiscontSpace where
  le_refl x := by
    cases h : x.side
    · exact Or.inl ⟨h, h, le_rfl⟩
    · exact Or.inr ⟨h, h, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨hx, hy1, h1⟩ | ⟨hx, hy1, h1⟩ <;>
      rcases hyz with ⟨hy2, hz, h2⟩ | ⟨hy2, hz, h2⟩
    · exact Or.inl ⟨hx, hz, h1.trans h2⟩
    · simp only [hy1] at hy2; contradiction
    · simp only [hy1] at hy2; contradiction
    · exact Or.inr ⟨hx, hz, h2.trans h1⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨hx, hy1, h1⟩ | ⟨hx, hy1, h1⟩ <;>
      rcases hyx with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
    · exact OrderRegDiscontSpace.ext (hx.trans hy1.symm) (le_antisymm h1 h2)
    · simp only [hy1] at *; contradiction
    · simp only [hy1] at *; contradiction
    · exact OrderRegDiscontSpace.ext (hx.trans hy1.symm) (le_antisymm h2 h1)

/-- `OrderRegDiscontSpace` satisfies `IsCoupledOrderRegular`. -/
theorem isCoupledOrderRegular_orderRegDiscontSpace :
    CoupledMixedMonotone.IsCoupledOrderRegular OrderRegDiscontSpace := by
  have hside_lim : ∀ {seq : ℕ → OrderRegDiscontSpace} {L : OrderRegDiscontSpace},
      (∀ n, (seq n).side = (seq 0).side) → Tendsto seq atTop (𝓝 L) → L.side = (seq 0).side := by
    intro seq L hs hlim
    by_contra hne
    have hge : ∀ n, (98 : ℝ) ≤ dist (seq n) L := fun n ↦
      dist_ordReg_diff (fun h ↦ hne ((hs n).symm.trans h).symm)
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_iff_dist_tendsto_zero.mp hlim)
      (Eventually.of_forall hge)
    norm_num at h0
  refine ⟨fun u hu L hlim n ↦ ?_, fun v hv L hlim n ↦ ?_⟩
  · have hus : ∀ k, (u k).side = (u 0).side := fun k ↦ by
      rcases hu (Nat.zero_le k) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact h2.trans h1.symm
    have hLs : L.side = (u 0).side := hside_lim hus hlim
    have hpt_lim : Tendsto (fun k ↦ (u k).pt) atTop (𝓝 L.pt) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdt := tendsto_iff_dist_tendsto_zero.mp hlim
      refine hdt.congr fun k ↦ ?_
      have hk_eq : u k = ⟨(u 0).side, (u k).pt⟩ := OrderRegDiscontSpace.ext (hus k) rfl
      have hL_eq : L = ⟨(u 0).side, L.pt⟩ := OrderRegDiscontSpace.ext hLs rfl
      rw [hk_eq, hL_eq, dist_ordReg_same]
    cases hs0 : (u 0).side
    · have hmono_pt : Monotone (fun k ↦ (u k).pt) := fun i j hij ↦ by
        rcases hu hij with ⟨_, _, h⟩ | ⟨hi, _, _⟩
        · exact h
        · have := (hus i).trans hs0; rw [hi] at this; contradiction
      exact Or.inl ⟨(hus n).trans hs0, hLs.trans hs0,
        isCoupledOrderRegular_orderRegHalf.1 hmono_pt hpt_lim n⟩
    · have hanti_pt : Antitone (fun k ↦ (u k).pt) := fun i j hij ↦ by
        rcases hu hij with ⟨hi, _, _⟩ | ⟨_, _, h⟩
        · have := (hus i).trans hs0; rw [hi] at this; contradiction
        · exact h
      exact Or.inr ⟨(hus n).trans hs0, hLs.trans hs0,
        isCoupledOrderRegular_orderRegHalf.2 hanti_pt hpt_lim n⟩
  · have hvs : ∀ k, (v k).side = (v 0).side := fun k ↦ by
      rcases hv (Nat.zero_le k) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact h1.trans h2.symm
    have hLs : L.side = (v 0).side := hside_lim hvs hlim
    have hpt_lim : Tendsto (fun k ↦ (v k).pt) atTop (𝓝 L.pt) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hdt := tendsto_iff_dist_tendsto_zero.mp hlim
      refine hdt.congr fun k ↦ ?_
      have hk_eq : v k = ⟨(v 0).side, (v k).pt⟩ := OrderRegDiscontSpace.ext (hvs k) rfl
      have hL_eq : L = ⟨(v 0).side, L.pt⟩ := OrderRegDiscontSpace.ext hLs rfl
      rw [hk_eq, hL_eq, dist_ordReg_same]
    cases hs0 : (v 0).side
    · have hanti_pt : Antitone (fun k ↦ (v k).pt) := fun i j hij ↦ by
        rcases hv hij with ⟨_, _, h⟩ | ⟨_, hi, _⟩
        · exact h
        · have := (hvs i).trans hs0; rw [hi] at this; contradiction
      exact Or.inl ⟨hLs.trans hs0, (hvs n).trans hs0,
        isCoupledOrderRegular_orderRegHalf.2 hanti_pt hpt_lim n⟩
    · have hmono_pt : Monotone (fun k ↦ (v k).pt) := fun i j hij ↦ by
        rcases hv hij with ⟨_, hi, _⟩ | ⟨_, _, h⟩
        · have := (hvs i).trans hs0; rw [hi] at this; contradiction
        · exact h
      exact Or.inr ⟨hLs.trans hs0, (hvs n).trans hs0,
        isCoupledOrderRegular_orderRegHalf.1 hmono_pt hpt_lim n⟩

/-- Monotone discontinuous self-map `ordRegG` on `OrderRegDiscontSpace`. -/
noncomputable def ordRegG (x : OrderRegDiscontSpace) : OrderRegDiscontSpace :=
  ⟨x.side, halfG x.pt⟩

/-- Single-variable self-map `ordRegF1` on `OrderRegDiscontSpace`. -/
noncomputable def ordRegF1 (x : OrderRegDiscontSpace) : OrderRegDiscontSpace :=
  ⟨x.side, halfF x.pt⟩

/-- Quartet map `ordRegF4 (x, y, z, w) := ordRegF1 x` on `OrderRegDiscontSpace^4`. -/
@[expose] noncomputable def ordRegF4
    (p : OrderRegDiscontSpace × OrderRegDiscontSpace × OrderRegDiscontSpace ×
      OrderRegDiscontSpace) : OrderRegDiscontSpace :=
  ordRegF1 p.1

/-- Evaluation formula for `ordRegF4`. -/
@[simp, grind =]
theorem ordRegF4_apply
    (p : OrderRegDiscontSpace × OrderRegDiscontSpace × OrderRegDiscontSpace ×
      OrderRegDiscontSpace) :
    ordRegF4 p = ordRegF1 p.1 :=
  rfl

/-- `ordRegG` is monotone on `OrderRegDiscontSpace`. -/
theorem monotone_ordRegG : Monotone ordRegG := by
  rintro ⟨sx, px⟩ ⟨sy, py⟩ (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
  · exact Or.inl ⟨hx, hy, monotone_halfG h⟩
  · exact Or.inr ⟨hx, hy, monotone_halfG h⟩

/-- `ordRegG` is not continuous (and not sequentially continuous) on `OrderRegDiscontSpace`. -/
theorem not_continuous_ordRegG : ¬ Continuous ordRegG ∧ ¬ SeqContinuous ordRegG := by
  have hlim : Tendsto (fun n : ℕ ↦ (⟨false, oA n⟩ : OrderRegDiscontSpace)) atTop
      (𝓝 ⟨false, oXStar⟩) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_ordReg_same, dist_oA_oXStar, Function.comp_def] using
      tendsto_oPow.comp (tendsto_add_atTop_nat 1)
  have hnot : ¬ Tendsto (fun n ↦ ordRegG ⟨false, oA n⟩) atTop
      (𝓝 (ordRegG ⟨false, oXStar⟩)) := by
    intro h
    have hdist : Tendsto (fun n ↦ dist (ordRegG ⟨false, oA n⟩) (ordRegG ⟨false, oXStar⟩))
        atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h
    have hge : ∀ n, (1 : ℝ) ≤ dist (ordRegG ⟨false, oA n⟩) (ordRegG ⟨false, oXStar⟩) :=
      fun n ↦ by
        rw [ordRegG, ordRegG, dist_ordReg_same, halfG_oA, halfG_oXStar, dist_oA_oQ, pow_zero]
        linarith [oPow_pos n]
    have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds hdist (Eventually.of_forall hge)
    norm_num at h0
  exact ⟨fun hc ↦ hnot ((hc.tendsto _).comp hlim), fun hsc ↦ hnot (hsc hlim)⟩

/-- Counterexample showing that the order-regular quartet coincidence theorem
(`IsCoupledOrderRegular X`) fails when continuity of `g` is omitted, even with `Monotone g`, the
`g`-RHS contraction for `φ t = t / 2`, and both cyclic and 2-by-2 swap seedings on
`OrderRegDiscontSpace`. -/
theorem counterexample_main_orderRegular_without_continuous_g :
    CoupledMixedMonotone.IsCoupledOrderRegular OrderRegDiscontSpace ∧
      Monotone ordRegG ∧
      ¬ Continuous ordRegG ∧
      ¬ SeqContinuous ordRegG ∧
      IsQuartetPhi (fun t : ℝ ↦ t / 2) ∧
      IsQuartetMixedGMonotone ordRegG ordRegF4 ∧
      (∀ ⦃x y z w u v r t : OrderRegDiscontSpace⦄,
        ordRegG x ≤ ordRegG u → ordRegG v ≤ ordRegG y →
        ordRegG z ≤ ordRegG r → ordRegG t ≤ ordRegG w →
        dist (ordRegF4 (x, y, z, w)) (ordRegF4 (u, v, r, t)) ≤
          ((dist (ordRegG x) (ordRegG u) + dist (ordRegG y) (ordRegG v) +
            dist (ordRegG z) (ordRegG r) + dist (ordRegG t) (ordRegG w)) / 4) / 2) ∧
      (∃ x₀ y₀ z₀ w₀ : OrderRegDiscontSpace,
        ordRegG x₀ ≤ ordRegF4 (x₀, y₀, z₀, w₀) ∧
        ordRegF4 (y₀, z₀, w₀, x₀) ≤ ordRegG y₀ ∧
        ordRegG z₀ ≤ ordRegF4 (z₀, w₀, x₀, y₀) ∧
        ordRegF4 (w₀, x₀, y₀, z₀) ≤ ordRegG w₀) ∧
      (∃ x₀ y₀ z₀ w₀ : OrderRegDiscontSpace,
        ordRegG x₀ ≤ ordRegF4 (x₀, y₀, z₀, w₀) ∧
        ordRegF4 (x₀, w₀, z₀, y₀) ≤ ordRegG y₀ ∧
        ordRegG z₀ ≤ ordRegF4 (z₀, y₀, x₀, w₀) ∧
        ordRegF4 (z₀, w₀, x₀, y₀) ≤ ordRegG w₀) ∧
      range ordRegF4 ⊆ range ordRegG ∧
      QuartetCommutes ordRegG ordRegF4 ∧
      (¬ ∃ p : OrderRegDiscontSpace × OrderRegDiscontSpace × OrderRegDiscontSpace ×
          OrderRegDiscontSpace,
        IsQuartetCoincidencePoint ordRegG ordRegF4 p) ∧
      ¬ ∃ p : OrderRegDiscontSpace × OrderRegDiscontSpace × OrderRegDiscontSpace ×
          OrderRegDiscontSpace,
        IsCyclicQuartetCoincidencePoint ordRegG ordRegF4 p := by
  have hphi : IsQuartetPhi (fun t : ℝ ↦ t / 2) := by
    simpa only [one_div, inv_mul_eq_div] using
      isQuartetPhi_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hnocoin : ∀ x : OrderRegDiscontSpace, ordRegF1 x ≠ ordRegG x := fun ⟨sx, px⟩ h ↦
    halfF_ne_halfG px (congrArg OrderRegDiscontSpace.pt h)
  refine ⟨isCoupledOrderRegular_orderRegDiscontSpace, monotone_ordRegG,
    not_continuous_ordRegG.1, not_continuous_ordRegG.2, hphi,
    ⟨fun _ _ _ ⟨sx, px⟩ ⟨sy, py⟩ h ↦ ?_, fun _ _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩,
    ?_,
    ⟨⟨false, oA 0⟩, ⟨true, oA 0⟩, ⟨false, oA 0⟩, ⟨true, oA 0⟩, ?_, ?_, ?_, ?_⟩,
    ⟨⟨false, oA 0⟩, ⟨false, oA 2⟩, ⟨false, oA 0⟩, ⟨false, oA 2⟩, ?_, ?_, ?_, ?_⟩,
    ?_, fun ⟨sx, px⟩ _ _ _ ↦ OrderRegDiscontSpace.ext rfl (halfG_commutes_halfF px),
    fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1,
    fun ⟨⟨x, _⟩, hp⟩ ↦ hnocoin x hp.1⟩
  · rcases h with ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩
    · exact Or.inl ⟨hx, hy, halfF_le_of_halfG_le h1⟩
    · exact Or.inr ⟨hx, hy, halfF_le_of_halfG_le h1⟩
  · intro x y z w u v r t hxu _ _ _
    rcases x with ⟨sx, px⟩
    rcases u with ⟨su, pu⟩
    have h1 : dist (ordRegF1 ⟨sx, px⟩) (ordRegF1 ⟨su, pu⟩) ≤
        (1 / 8 : ℝ) * dist (ordRegG ⟨sx, px⟩) (ordRegG ⟨su, pu⟩) := by
      rcases hxu with ⟨hx, hu, h⟩ | ⟨hx, hu, h⟩
      · have hs : sx = su := hx.trans hu.symm; subst hs
        simp only [ordRegF1, ordRegG, dist_ordReg_same] at h ⊢
        exact dist_halfF_le_of_halfG_le h
      · have hs : sx = su := hx.trans hu.symm; subst hs
        simp only [ordRegF1, ordRegG, dist_ordReg_same] at h ⊢
        rw [dist_comm (halfF px), dist_comm (halfG px)]
        exact dist_halfF_le_of_halfG_le h
    rw [ordRegF4_apply, ordRegF4_apply]
    linarith [dist_nonneg (x := ordRegG y) (y := ordRegG v),
      dist_nonneg (x := ordRegG z) (y := ordRegG r),
      dist_nonneg (x := ordRegG t) (y := ordRegG w)]
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inr ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · refine Or.inl ⟨rfl, rfl, ?_⟩
    simp only [ordRegG, ordRegF4_apply, ordRegF1, halfG_oA, halfF_oA]
    exact oA_le_oA_iff.mpr (by omega)
  · rintro _ ⟨⟨⟨sx, px⟩, _⟩, rfl⟩
    obtain ⟨py, hpy⟩ := range_halfF_subset_range_halfG ⟨px, rfl⟩
    exact ⟨⟨sx, py⟩, OrderRegDiscontSpace.ext rfl hpy⟩

end OrderRegDiscontSpaceConstruction

end Papers.arxiv_1106_5472
