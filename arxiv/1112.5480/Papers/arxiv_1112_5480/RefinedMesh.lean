module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, "A Posteriori Error Estimates for
   Energy-Based Quasicontinuum Approximations of a Periodic Chain", arXiv:1112.5480 (v1),
   https://arxiv.org/abs/1112.5480. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_5480.DiscreteSobolev
public import Papers.arxiv_1112_5480.Variational

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Common Refinement Partition `T^r` and External-Force Residual Splitting

Formalizes the `1`-periodic common refinement partition `T^r` of the atomistic lattice `T^ε` and
the QC mesh `T^h`, its nodal `P₁` interpolant `I_r` and discrete inner product `⟨·, ·⟩_r`, and the
three-part external-force residual splitting from Hao Wang, *A Posteriori Error Estimates for
Energy-Based Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Section 3.3,
`\label{rInnerproduct}` and `\label{Eq:ResGraExEnSplit}`, lines 1009–1053), under standard Lean
axioms.

## Main declarations

* `refinedCount`, `refinedNodes`, `refinedStep`, `qcNodeRefinedIdx`, `refinedNextNode`,
  `refinedDualStep`, `refinedNextEdge`, `refinedFirstDeriv`, `refinedSecondDeriv`.
* `refinedInterp`, `refinedInterpDeriv`, `integral_refinedInterp_eq_nodal_sum`,
  `refinedPairing`, `refinedPairing_eq_nodal_sum`, `qcExtPairing_sub_atomExtPairing_eq_split`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  `\label{rInnerproduct}` (line 1037) and `\label{Eq:ResGraExEnSplit}` (line 1052).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private lemma integral_subdivision_fin_eq_sum {m : ℕ} (hm : 0 < m) {y : Fin (m + 1) → ℝ}
    {f : ℝ → ℝ} (hf : ∀ k : Fin m, IntervalIntegrable f volume (y k.castSucc) (y k.succ)) :
    (∫ t in y 0..y (Fin.last m), f t) = ∑ k : Fin m, ∫ t in y k.castSucc..y k.succ, f t := by
  let ys : Fin (m - 1 + 2) → ℝ := fun j ↦ y (j.cast (by omega))
  have h0 : ys 0 = y 0 := rfl
  have hl : ys (Fin.last (m - 1 + 1)) = y (Fin.last m) := by
    simp only [ys]; congr 1; ext; simp
  have hys : ∀ k : Fin (m - 1 + 1), IntervalIntegrable f volume (ys k.castSucc) (ys k.succ) :=
    fun k ↦ by
      have hk0 : (k.castSucc.cast (by omega : m - 1 + 2 = m + 1)) =
          (⟨k.val, by omega⟩ : Fin m).castSucc := by ext; rfl
      have hk1 : (k.succ.cast (by omega : m - 1 + 2 = m + 1)) =
          (⟨k.val, by omega⟩ : Fin m).succ := by ext; simp
      simpa only [ys, hk0, hk1] using hf ⟨k.val, by omega⟩
  rw [← h0, ← hl, integral_subdivision_eq_sum hys]
  refine Finset.sum_bij (fun (k : Fin (m - 1 + 1)) _ ↦ ⟨k.val, by omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
    (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun k _ ↦ ?_
  have hk0 : (k.castSucc.cast (by omega : m - 1 + 2 = m + 1)) =
      (⟨k.val, by omega⟩ : Fin m).castSucc := by ext; rfl
  have hk1 : (k.succ.cast (by omega : m - 1 + 2 = m + 1)) =
      (⟨k.val, by omega⟩ : Fin m).succ := by ext; simp
  simp only [ys, hk0, hk1]

/-- Decomposition of a periodic unit-interval integral across the QC mesh cells of `M`. -/
theorem integral_period_eq_sum_qcCells {N : ℕ} (M : QCMesh N) {H : ℝ → ℝ}
    (hHp : Function.Periodic H 1)
    (hHi : ∀ k : Fin M.K, IntervalIntegrable H volume (M.nodes k.castSucc) (M.nodes k.succ)) :
    (∫ x in (0 : ℝ)..1, H x) = ∑ k : Fin M.K, ∫ x in M.nodes k.castSucc..M.nodes k.succ, H x := by
  rw [intervalIntegral_periodic_eq_shift (a := 0) (b := 1) (by simpa [sub_zero] using hHp)
    (M.nodes 0), sub_zero, ← M.period_eq]
  exact integral_subdivision_fin_eq_sum M.hK hHi

private def atomNodesInPeriod {N : ℕ} (M : QCMesh N) : Finset ℝ :=
  (Finset.Icc (⌊M.nodes 0 / atomSpacing N⌋ + 1) (⌊M.nodes 0 / atomSpacing N⌋ + (N : ℤ))).image
    (fun ℓ : ℤ ↦ (ℓ : ℝ) * atomSpacing N)

private def qcNodesInPeriod {N : ℕ} (M : QCMesh N) : Finset ℝ :=
  Finset.univ.image (fun k : Fin M.K ↦ M.nodes k.succ)

private def refinedUpperFinset {N : ℕ} (M : QCMesh N) : Finset ℝ :=
  atomNodesInPeriod M ∪ qcNodesInPeriod M

private def refinedNodeFinset {N : ℕ} (M : QCMesh N) : Finset ℝ :=
  insert (M.nodes 0) (refinedUpperFinset M)

private lemma mem_refinedUpperFinset_bounds {N : ℕ} (M : QCMesh N) {x : ℝ}
    (hx : x ∈ refinedUpperFinset M) : M.nodes 0 < x ∧ x ≤ M.nodes 0 + 1 := by
  have hε := atomSpacing_pos M.hN
  rcases Finset.mem_union.mp hx with ha | hq
  · rcases Finset.mem_image.mp ha with ⟨ℓ, hℓ, rfl⟩; rw [Finset.mem_Icc] at hℓ
    have hgt : M.nodes 0 / atomSpacing N < (ℓ : ℝ) :=
      lt_of_lt_of_le (Int.lt_floor_add_one _) (by exact_mod_cast hℓ.1)
    have hle : (ℓ : ℝ) ≤ M.nodes 0 / atomSpacing N + (N : ℝ) := by
      have : (ℓ : ℝ) ≤ (⌊M.nodes 0 / atomSpacing N⌋ : ℝ) + (N : ℝ) := by exact_mod_cast hℓ.2
      linarith [Int.floor_le (M.nodes 0 / atomSpacing N)]
    refine ⟨(div_lt_iff₀ hε).mp hgt, ?_⟩
    calc (ℓ : ℝ) * atomSpacing N ≤ (M.nodes 0 / atomSpacing N + (N : ℝ)) * atomSpacing N :=
          mul_le_mul_of_nonneg_right hle hε.le
      _ = M.nodes 0 + 1 := by rw [add_mul, div_mul_cancel₀ _ hε.ne', mul_atomSpacing_cancel M.hN]
  · rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    exact ⟨M.strictMono k.succ_pos, M.period_eq ▸ M.strictMono.monotone (Fin.le_last k.succ)⟩

private lemma nodes_zero_notMem_refinedUpperFinset {N : ℕ} (M : QCMesh N) :
    M.nodes 0 ∉ refinedUpperFinset M := fun hx ↦ (mem_refinedUpperFinset_bounds M hx).1.false

private lemma card_atomNodesInPeriod {N : ℕ} (M : QCMesh N) : (atomNodesInPeriod M).card = N := by
  have hinj : Function.Injective (fun ℓ : ℤ ↦ (ℓ : ℝ) * atomSpacing N) := fun _ _ h ↦
    Int.cast_injective (mul_right_cancel₀ (atomSpacing_pos M.hN).ne' h)
  rw [atomNodesInPeriod, Finset.card_image_of_injective _ hinj, Int.card_Icc]; omega

private lemma card_qcNodesInPeriod {N : ℕ} (M : QCMesh N) : (qcNodesInPeriod M).card = M.K := by
  have hinj : Function.Injective (fun k : Fin M.K ↦ M.nodes k.succ) :=
    M.strictMono.injective.comp (Fin.succ_injective M.K)
  rw [qcNodesInPeriod, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Number `n` of refined mesh subcells per fundamental period in the common refinement `T^r` of
`T^ε` and `T^h` (`APosteriori.tex` line 1027). -/
def refinedCount {N : ℕ} (M : QCMesh N) : ℕ := (refinedUpperFinset M).card

/-- Lower bound `N ≤ refinedCount M` (`n ≥ N`). -/
theorem le_refinedCount_atom {N : ℕ} (M : QCMesh N) : N ≤ refinedCount M := by
  have hc : (atomNodesInPeriod M).card ≤ (refinedUpperFinset M).card :=
    Finset.card_le_card Finset.subset_union_left
  rwa [card_atomNodesInPeriod M] at hc

/-- Lower bound `M.K ≤ refinedCount M` (`n ≥ K`). -/
theorem le_refinedCount_qc {N : ℕ} (M : QCMesh N) : M.K ≤ refinedCount M := by
  have hc : (qcNodesInPeriod M).card ≤ (refinedUpperFinset M).card :=
    Finset.card_le_card Finset.subset_union_right
  rwa [card_qcNodesInPeriod M] at hc

/-- Upper bound `refinedCount M ≤ N + M.K` (`n ≤ N + K`). -/
theorem refinedCount_le_add {N : ℕ} (M : QCMesh N) : refinedCount M ≤ N + M.K := by
  have hc := Finset.card_union_le (atomNodesInPeriod M) (qcNodesInPeriod M)
  rwa [card_atomNodesInPeriod M, card_qcNodesInPeriod M] at hc

/-- Positivity `0 < refinedCount M` (`n > 0`). -/
theorem refinedCount_pos {N : ℕ} (M : QCMesh N) : 0 < refinedCount M :=
  lt_of_lt_of_le M.hN (le_refinedCount_atom M)

private lemma card_refinedNodeFinset {N : ℕ} (M : QCMesh N) :
    (refinedNodeFinset M).card = refinedCount M + 1 :=
  Finset.card_insert_of_notMem (nodes_zero_notMem_refinedUpperFinset M)

/-- Strictly increasing refined node coordinates `x^r_0 < ... < x^r_n = x^h_0 + 1` of the common
refinement partition `T^r` on `[M.nodes 0, M.nodes 0 + 1]`. -/
def refinedNodes {N : ℕ} (M : QCMesh N) : Fin (refinedCount M + 1) → ℝ :=
  (refinedNodeFinset M).orderEmbOfFin (card_refinedNodeFinset M)

/-- Strict monotonicity of `refinedNodes M`. -/
theorem strictMono_refinedNodes {N : ℕ} (M : QCMesh N) : StrictMono (refinedNodes M) :=
  ((refinedNodeFinset M).orderEmbOfFin (card_refinedNodeFinset M)).strictMono

private lemma range_refinedNodes_eq {N : ℕ} (M : QCMesh N) :
    Set.range (refinedNodes M) = (refinedNodeFinset M : Set ℝ) :=
  Finset.range_orderEmbOfFin (refinedNodeFinset M) (card_refinedNodeFinset M)

private lemma qcNode_mem_refinedNodeFinset {N : ℕ} (M : QCMesh N) (j : Fin (M.K + 1)) :
    M.nodes j ∈ refinedNodeFinset M :=
  Fin.cases (Finset.mem_insert_self _ _) (fun k ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))) j

private lemma atom_mem_refinedNodeFinset_of_mem_Icc {N : ℕ} (M : QCMesh N) (ℓ : ℤ)
    (hx : (ℓ : ℝ) * atomSpacing N ∈ Icc (M.nodes 0) (M.nodes 0 + 1)) :
    (ℓ : ℝ) * atomSpacing N ∈ refinedNodeFinset M := by
  rcases eq_or_lt_of_le hx.1 with heq | hgt
  · rw [← heq]; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ, ?_, rfl⟩))
    have hε := atomSpacing_pos M.hN; rw [Finset.mem_Icc]
    have h1 : ⌊M.nodes 0 / atomSpacing N⌋ < ℓ := Int.floor_lt.mpr ((div_lt_iff₀ hε).mpr hgt)
    have h2 : ℓ ≤ ⌊(M.nodes 0 + 1) / atomSpacing N⌋ := Int.le_floor.mpr ((le_div_iff₀ hε).mpr hx.2)
    have hfl : ⌊(M.nodes 0 + 1) / atomSpacing N⌋ = ⌊M.nodes 0 / atomSpacing N⌋ + (N : ℤ) := by
      rw [show (M.nodes 0 + 1) / atomSpacing N = M.nodes 0 / atomSpacing N + (N : ℤ) by
          rw [atomSpacing_def, div_inv_eq_mul, div_inv_eq_mul]; push_cast; ring,
        Int.floor_add_intCast]
    omega

/-- Left endpoint identity `refinedNodes M 0 = M.nodes 0`. -/
@[simp] theorem refinedNodes_zero {N : ℕ} (M : QCMesh N) : refinedNodes M 0 = M.nodes 0 := by
  have ha : M.nodes 0 ∈ refinedNodeFinset M := Finset.mem_insert_self _ _
  refine (Finset.orderEmbOfFin_zero (card_refinedNodeFinset M) (Nat.succ_pos _)).trans
    (le_antisymm (Finset.min'_le _ _ ha) (Finset.le_min' _ _ _ fun q hq ↦ ?_))
  rcases Finset.mem_insert.mp hq with rfl | hqu
  · exact le_rfl
  · exact (mem_refinedUpperFinset_bounds M hqu).1.le

/-- Right endpoint identity `refinedNodes M (Fin.last (refinedCount M)) = M.nodes 0 + 1`. -/
theorem refinedNodes_last {N : ℕ} (M : QCMesh N) :
    refinedNodes M (Fin.last (refinedCount M)) = M.nodes 0 + 1 := by
  have hb : M.nodes 0 + 1 ∈ refinedNodeFinset M := by
    rw [← M.period_eq]; exact qcNode_mem_refinedNodeFinset M (Fin.last M.K)
  have hl : refinedNodes M ⟨(refinedCount M + 1) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ =
      (refinedNodeFinset M).max' ⟨M.nodes 0 + 1, hb⟩ :=
    Finset.orderEmbOfFin_last (card_refinedNodeFinset M) (Nat.succ_pos _)
  refine hl.trans (le_antisymm (Finset.max'_le _ _ _ fun q hq ↦ ?_) (Finset.le_max' _ _ hb))
  rcases Finset.mem_insert.mp hq with rfl | hqu
  · linarith
  · exact (mem_refinedUpperFinset_bounds M hqu).2

/-- Periodic endpoint identity
`refinedNodes M (Fin.last (refinedCount M)) = refinedNodes M 0 + 1`. -/
theorem refinedNodes_period {N : ℕ} (M : QCMesh N) :
    refinedNodes M (Fin.last (refinedCount M)) = refinedNodes M 0 + 1 := by
  rw [refinedNodes_last, refinedNodes_zero]

/-- `refinedNodes M` forms a strict interval subdivision of `[M.nodes 0, M.nodes 0 + 1]`. -/
theorem isStrictIntervalSubdivision_refinedNodes {N : ℕ} (M : QCMesh N) :
    IsStrictIntervalSubdivision (refinedNodes M) (M.nodes 0) (M.nodes 0 + 1) :=
  isStrictIntervalSubdivision_iff.mpr
    ⟨strictMono_refinedNodes M, refinedNodes_zero M, refinedNodes_last M⟩

/-- Every QC node `M.nodes j` occurs in `refinedNodes M`. -/
theorem qcNode_mem_range_refinedNodes {N : ℕ} (M : QCMesh N) (j : Fin (M.K + 1)) :
    M.nodes j ∈ Set.range (refinedNodes M) := by
  rw [range_refinedNodes_eq]; exact qcNode_mem_refinedNodeFinset M j

/-- Every atom `(ℓ : ℝ) * atomSpacing N` in `[M.nodes 0, M.nodes 0 + 1]` occurs in
`refinedNodes M`. -/
theorem atom_mem_range_refinedNodes {N : ℕ} (M : QCMesh N) (ℓ : ℤ)
    (hx : (ℓ : ℝ) * atomSpacing N ∈ Icc (M.nodes 0) (M.nodes 0 + 1)) :
    (ℓ : ℝ) * atomSpacing N ∈ Set.range (refinedNodes M) := by
  rw [range_refinedNodes_eq]; exact atom_mem_refinedNodeFinset_of_mem_Icc M ℓ hx

/-- Membership characterization for `Set.range (refinedNodes M)` as the union of QC nodes
`M.nodes k` and atomistic nodes `(ℓ : ℝ) * atomSpacing N` lying in `[M.nodes 0, M.nodes 0 + 1]`. -/
theorem mem_range_refinedNodes_iff {N : ℕ} (M : QCMesh N) (x : ℝ) :
    x ∈ Set.range (refinedNodes M) ↔
      (∃ k : Fin (M.K + 1), M.nodes k = x) ∨
        (∃ ℓ : ℤ, (ℓ : ℝ) * atomSpacing N = x ∧ x ∈ Icc (M.nodes 0) (M.nodes 0 + 1)) := by
  constructor
  · intro hx; rw [range_refinedNodes_eq] at hx
    rcases Finset.mem_insert.mp hx with h0 | hu
    · left; exact ⟨0, h0.symm⟩
    · have hb := mem_refinedUpperFinset_bounds M hu
      rcases Finset.mem_union.mp hu with ha | hq
      · rcases Finset.mem_image.mp ha with ⟨ℓ, _, rfl⟩
        right; exact ⟨ℓ, rfl, hb.1.le, hb.2⟩
      · rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩; left; exact ⟨k.succ, rfl⟩
  · rintro (⟨k, rfl⟩ | ⟨ℓ, rfl, hx⟩)
    · exact qcNode_mem_range_refinedNodes M k
    · exact atom_mem_range_refinedNodes M ℓ hx

/-- Exact node identification when `Set.range (refinedNodes M) = Set.range s` for a strictly
monotone finite sequence `s : Fin (m + 1) → ℝ`. -/
theorem refinedCount_and_refinedNodes_eq_of_range_eq {N m : ℕ} (M : QCMesh N)
    {s : Fin (m + 1) → ℝ} (hs : StrictMono s)
    (hr : Set.range (refinedNodes M) = Set.range s) :
    ∃ h : refinedCount M = m,
      ∀ p : Fin (refinedCount M + 1), refinedNodes M p = s ⟨p.val, by omega⟩ := by
  have him_eq : Finset.univ.image (refinedNodes M) = Finset.univ.image s := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hr
  have hcard : refinedCount M + 1 = m + 1 := by
    have h1 := Finset.card_image_of_injective Finset.univ (strictMono_refinedNodes M).injective
    have h2 := Finset.card_image_of_injective Finset.univ hs.injective
    rw [Finset.card_fin] at h1 h2; rw [← h1, him_eq, h2]
  have hm : refinedCount M = m := Nat.succ.inj hcard
  let r_emb : Fin (m + 1) ↪o ℝ := ⟨⟨s, hs.injective⟩, hs.le_iff_le⟩
  have hset : refinedNodeFinset M = Finset.univ.image r_emb := by
    apply Finset.coe_injective
    rw [← range_refinedNodes_eq, hr]; simp [r_emb]
  have hcard_f : (refinedNodeFinset M).card = m + 1 := by
    rw [card_refinedNodeFinset, hm]
  have hemb : (refinedNodeFinset M).orderEmbOfFin hcard_f = r_emb :=
    (Finset.orderEmbOfFin_unique' hcard_f fun i ↦ by
      rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm
  refine ⟨hm, fun p ↦ ?_⟩
  have hcast := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := refinedNodeFinset M)
    (h := card_refinedNodeFinset M) (h' := hcard_f) (i := p) (j := ⟨p.val, by omega⟩)
  have hrr : refinedNodes M p = (refinedNodeFinset M).orderEmbOfFin hcard_f ⟨p.val, by omega⟩ :=
    hcast.mpr rfl
  rw [hrr, hemb]; rfl

/-- Unique refined node index `j_k` corresponding to QC mesh node `M.nodes k`. -/
def qcNodeRefinedIdx {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) : Fin (refinedCount M + 1) :=
  (qcNode_mem_range_refinedNodes M k).choose

/-- Specification `refinedNodes M (qcNodeRefinedIdx M k) = M.nodes k`. -/
@[simp] theorem refinedNodes_qcNodeRefinedIdx {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    refinedNodes M (qcNodeRefinedIdx M k) = M.nodes k :=
  (qcNode_mem_range_refinedNodes M k).choose_spec

/-- Strict monotonicity of `qcNodeRefinedIdx M`. -/
theorem strictMono_qcNodeRefinedIdx {N : ℕ} (M : QCMesh N) : StrictMono (qcNodeRefinedIdx M) :=
  fun _ _ hij ↦ (strictMono_refinedNodes M).lt_iff_lt.mp (by simp [M.strictMono hij])

/-- Left endpoint preservation `qcNodeRefinedIdx M 0 = 0`. -/
@[simp] theorem qcNodeRefinedIdx_zero {N : ℕ} (M : QCMesh N) : qcNodeRefinedIdx M 0 = 0 :=
  (strictMono_refinedNodes M).injective (by rw [refinedNodes_qcNodeRefinedIdx, refinedNodes_zero])

/-- Right endpoint preservation `qcNodeRefinedIdx M (Fin.last M.K) = Fin.last (refinedCount M)`. -/
@[simp] theorem qcNodeRefinedIdx_last {N : ℕ} (M : QCMesh N) :
    qcNodeRefinedIdx M (Fin.last M.K) = Fin.last (refinedCount M) :=
  (strictMono_refinedNodes M).injective
    (by rw [refinedNodes_qcNodeRefinedIdx, M.period_eq, refinedNodes_last])

/-- `qcNodeRefinedIdx M` is a strict interval subdivision of `0 .. Fin.last (refinedCount M)`. -/
theorem isStrictIntervalSubdivision_qcNodeRefinedIdx {N : ℕ} (M : QCMesh N) :
    IsStrictIntervalSubdivision (qcNodeRefinedIdx M) 0 (Fin.last (refinedCount M)) :=
  isStrictIntervalSubdivision_iff.mpr
    ⟨strictMono_qcNodeRefinedIdx M, qcNodeRefinedIdx_zero M, qcNodeRefinedIdx_last M⟩

/-- Refined cell length `ε^r_e = x^r_{e+1} - x^r_e` (`e : Fin (refinedCount M)`). -/
def refinedStep {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M)) : ℝ :=
  refinedNodes M e.succ - refinedNodes M e.castSucc

/-- Definitional expansion of `refinedStep`. -/
theorem refinedStep_def {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M)) :
    refinedStep M e = refinedNodes M e.succ - refinedNodes M e.castSucc := by rfl

@[simp] theorem refinedStep_apply {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M)) :
    refinedStep M e = refinedNodes M e.succ - refinedNodes M e.castSucc := by rfl

/-- Positivity `0 < refinedStep M e`. -/
theorem refinedStep_pos {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M)) :
    0 < refinedStep M e := sub_pos.mpr (strictMono_refinedNodes M e.castSucc_lt_succ)

private lemma not_atom_mem_refinedCell_Ioo {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M))
    (ℓ : ℤ) : (ℓ : ℝ) * atomSpacing N ∉ Ioo (refinedNodes M e.castSucc) (refinedNodes M e.succ) :=
  fun hmem ↦ by
    have hsub := (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision
    obtain ⟨p, hp⟩ := atom_mem_range_refinedNodes M ℓ
      ⟨(hsub.mem_Icc e.castSucc).1.trans hmem.1.le, hmem.2.le.trans (hsub.mem_Icc e.succ).2⟩
    rw [← hp] at hmem
    have h1 := (strictMono_refinedNodes M).lt_iff_lt.mp hmem.1
    have h2 := (strictMono_refinedNodes M).lt_iff_lt.mp hmem.2
    rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega

/-- Upper bound `refinedStep M e ≤ atomSpacing N` (`ε^r_e ≤ ε`). -/
theorem refinedStep_le_atomSpacing {N : ℕ} (M : QCMesh N) (e : Fin (refinedCount M)) :
    refinedStep M e ≤ atomSpacing N := by
  have hε := atomSpacing_pos M.hN; let ℓ : ℤ := ⌊refinedNodes M e.castSucc / atomSpacing N⌋
  have hlo : (ℓ : ℝ) * atomSpacing N ≤ refinedNodes M e.castSucc :=
    (le_div_iff₀ hε).mp (Int.floor_le _)
  have hlt : refinedNodes M e.castSucc < ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N := by
    simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
  have hhi : refinedNodes M e.succ ≤ ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N :=
    le_of_not_gt fun hgt ↦ not_atom_mem_refinedCell_Ioo M e (ℓ + 1) ⟨hlt, hgt⟩
  rw [refinedStep_apply]; calc refinedNodes M e.succ - refinedNodes M e.castSucc
      ≤ ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N - (ℓ : ℝ) * atomSpacing N := sub_le_sub hhi hlo
    _ = atomSpacing N := by push_cast; ring

/-- Right-adjacent periodic refined node `x^r_{j+2}` for `j : Fin (refinedCount M)` (representing
node `refinedNodes M j.succ`). -/
def refinedNextNode {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) : ℝ :=
  if _ : j.val + 1 < refinedCount M then refinedNodes M ⟨j.val + 2, by omega⟩
  else refinedNodes M ⟨1, by have := refinedCount_pos M; omega⟩ + 1

/-- Definitional expansion of `refinedNextNode`. -/
theorem refinedNextNode_def {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedNextNode M j = if _ : j.val + 1 < refinedCount M
      then refinedNodes M ⟨j.val + 2, by omega⟩
      else refinedNodes M ⟨1, by have := refinedCount_pos M; omega⟩ + 1 := by rfl

/-- Periodic dual trapezoidal step `ε̄^r_j = (1 / 2) * (x^r_{j+1} - x^r_{j-1})` at refined node
`refinedNodes M j.succ`. -/
def refinedDualStep {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) : ℝ :=
  (1 / 2) * (refinedNextNode M j - refinedNodes M j.castSucc)

/-- Definitional expansion of `refinedDualStep`. -/
theorem refinedDualStep_def {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedDualStep M j = (1 / 2) * (refinedNextNode M j - refinedNodes M j.castSucc) := by rfl

@[simp] theorem refinedDualStep_apply {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedDualStep M j = (1 / 2) * (refinedNextNode M j - refinedNodes M j.castSucc) := by rfl

/-- Right-adjacent periodic refined cell index `(j + 1) mod n` for `j : Fin (refinedCount M)`. -/
def refinedNextEdge {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) : Fin (refinedCount M) :=
  if h : j.val + 1 < refinedCount M then ⟨j.val + 1, h⟩ else ⟨0, refinedCount_pos M⟩

/-- Definitional expansion of `refinedNextEdge`. -/
theorem refinedNextEdge_def {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedNextEdge M j = if h : j.val + 1 < refinedCount M then ⟨j.val + 1, h⟩
      else ⟨0, refinedCount_pos M⟩ := by rfl

/-- Identity `refinedDualStep M j = (refinedStep M j + refinedStep M (refinedNextEdge M j)) / 2`. -/
theorem refinedDualStep_eq_avg_refinedStep {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedDualStep M j = (refinedStep M j + refinedStep M (refinedNextEdge M j)) / 2 := by
  rw [refinedDualStep_apply, refinedNextNode_def, refinedNextEdge_def]; split_ifs with h <;>
    simp only [refinedStep_apply]
  · rw [show (⟨j.val + 1, h⟩ : Fin (refinedCount M)).castSucc = j.succ by ext; simp,
      show (⟨j.val + 1, h⟩ : Fin (refinedCount M)).succ = ⟨j.val + 2, by omega⟩ by ext; simp]; ring
  · rw [show j.succ = Fin.last (refinedCount M) by ext; simp; omega,
      show (⟨0, refinedCount_pos M⟩ : Fin (refinedCount M)).castSucc = 0 by ext; simp,
      show (⟨0, refinedCount_pos M⟩ : Fin (refinedCount M)).succ =
        ⟨1, by have := refinedCount_pos M; omega⟩ by ext; simp,
      refinedNodes_last, refinedNodes_zero]; ring

/-- Positivity `0 < refinedDualStep M j`. -/
theorem refinedDualStep_pos {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    0 < refinedDualStep M j := by
  rw [refinedDualStep_eq_avg_refinedStep]
  linarith [refinedStep_pos M j, refinedStep_pos M (refinedNextEdge M j)]

/-- Upper bound `refinedDualStep M j ≤ atomSpacing N` (`ε̄^r_j ≤ ε`). -/
theorem refinedDualStep_le_atomSpacing {N : ℕ} (M : QCMesh N) (j : Fin (refinedCount M)) :
    refinedDualStep M j ≤ atomSpacing N := by
  rw [refinedDualStep_eq_avg_refinedStep]
  linarith [refinedStep_le_atomSpacing M j, refinedStep_le_atomSpacing M (refinedNextEdge M j)]

/-- First discrete derivative `(g^r)'_e` on refined cell `e : Fin (refinedCount M)`. -/
def refinedFirstDeriv {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (e : Fin (refinedCount M)) : ℝ :=
  endpointSlope (refinedNodes M e.castSucc) (refinedNodes M e.succ) g

/-- Definitional expansion of `refinedFirstDeriv`. -/
theorem refinedFirstDeriv_def {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (e : Fin (refinedCount M)) :
    refinedFirstDeriv M g e =
      endpointSlope (refinedNodes M e.castSucc) (refinedNodes M e.succ) g := by rfl

@[simp] theorem refinedFirstDeriv_apply {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ)
    (e : Fin (refinedCount M)) : refinedFirstDeriv M g e =
      endpointSlope (refinedNodes M e.castSucc) (refinedNodes M e.succ) g := by rfl

/-- Second discrete derivative `(g^r)''_j` at refined node `refinedNodes M j.succ`. -/
def refinedSecondDeriv {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (j : Fin (refinedCount M)) : ℝ :=
  (refinedFirstDeriv M g (refinedNextEdge M j) - refinedFirstDeriv M g j) / refinedDualStep M j

/-- Definitional expansion of `refinedSecondDeriv`. -/
theorem refinedSecondDeriv_def {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (j : Fin (refinedCount M)) :
    refinedSecondDeriv M g j =
      (refinedFirstDeriv M g (refinedNextEdge M j) - refinedFirstDeriv M g j) /
        refinedDualStep M j := by rfl

@[simp] theorem refinedSecondDeriv_apply {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ)
    (j : Fin (refinedCount M)) : refinedSecondDeriv M g j =
      (refinedFirstDeriv M g (refinedNextEdge M j) - refinedFirstDeriv M g j) /
        refinedDualStep M j := by rfl

/-- Nodal `P₁` interpolation operator `I_r g` on the `1`-periodic common refinement `T^r`. -/
def refinedInterp {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) : ℝ → ℝ :=
  periodicP1ShiftInterp 0 1 (shiftNodes (refinedCount_pos M) (refinedNodes M))
    (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
    (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) g 0

/-- Definitional expansion of `refinedInterp`. -/
theorem refinedInterp_def {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) :
    refinedInterp M g = periodicP1ShiftInterp 0 1
      (shiftNodes (refinedCount_pos M) (refinedNodes M))
      (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
      (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) g 0 := by rfl

/-- Piecewise-constant weak derivative `(I_r g)'` on the `1`-periodic common refinement `T^r`. -/
def refinedInterpDeriv {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) : ℝ → ℝ :=
  periodicP1ShiftDeriv 0 1 (shiftNodes (refinedCount_pos M) (refinedNodes M))
    (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
    (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) g

/-- Definitional expansion of `refinedInterpDeriv`. -/
theorem refinedInterpDeriv_def {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) :
    refinedInterpDeriv M g = periodicP1ShiftDeriv 0 1
      (shiftNodes (refinedCount_pos M) (refinedNodes M))
      (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
      (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) g := by rfl

/-- `1`-periodicity of `refinedInterp M g`. -/
theorem periodic_refinedInterp {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) :
    Function.Periodic (refinedInterp M g) 1 := by
  rw [refinedInterp_def]
  simpa [sub_zero] using periodic_periodicP1ShiftInterp zero_lt_one
    (shiftNodes (refinedCount_pos M) (refinedNodes M))
    (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
    (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) g 0

/-- Continuity of `refinedInterp M g` for `1`-periodic `g`. -/
theorem continuous_refinedInterp {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Continuous (refinedInterp M g) := by
  rw [refinedInterp_def]
  exact continuous_periodicP1ShiftInterp zero_lt_one
    (strictMono_shiftNodes (refinedCount_pos M) (strictMono_refinedNodes M))
    (shiftNodes_period (refinedCount_pos M) (refinedNodes_period M)) (by rwa [sub_zero]) 0

/-- Exact cell-wise affine interpolation formula for `refinedInterp M g` on shifted refined cell
`[x^r_e + m, x^r_{e+1} + m]`. -/
theorem refinedInterp_eq_endpointAffine_on_cell {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) (e : Fin (refinedCount M)) (m : ℤ) {x : ℝ}
    (hx : x ∈ Icc (refinedNodes M e.castSucc + (m : ℝ)) (refinedNodes M e.succ + (m : ℝ))) :
    refinedInterp M g x = endpointAffineInterp
      (refinedNodes M e.castSucc + (m : ℝ)) (refinedNodes M e.succ + (m : ℝ)) g x := by
  have hper := (periodic_refinedInterp M g).int_mul m (x - (m : ℝ))
  simp only [mul_one, sub_add_cancel] at hper; rw [hper, refinedInterp_def]
  let e' : Fin (refinedCount M - 1 + 1) := ⟨e.val, by have := refinedCount_pos M; omega⟩
  have he0 : shiftNodes (refinedCount_pos M) (refinedNodes M) e'.castSucc =
      refinedNodes M e.castSucc := by simp only [shiftNodes_apply, e']; congr 1
  have he1 : shiftNodes (refinedCount_pos M) (refinedNodes M) e'.succ =
      refinedNodes M e.succ := by simp only [shiftNodes_apply, e']; congr 1
  have hxm : x - (m : ℝ) ∈ Icc (shiftNodes (refinedCount_pos M) (refinedNodes M) e'.castSucc)
      (shiftNodes (refinedCount_pos M) (refinedNodes M) e'.succ) := by
    rw [he0, he1]; constructor <;> linarith [hx.1, hx.2]
  have hpa := hg.int_mul m (refinedNodes M e.castSucc)
  have hpb := hg.int_mul m (refinedNodes M e.succ)
  simp only [mul_one] at hpa hpb
  rw [periodicP1ShiftInterp_eq_on_Icc zero_lt_one _ _ (by rwa [sub_zero]) 0 e' hxm, add_zero, he0,
    he1, endpointAffineInterp_apply, endpointAffineInterp_apply, hpa, hpb]
  congr 1; ring_nf

/-- Exact trapezoidal nodal sum formula for `∫_0^1 I_r g` for `1`-periodic `g`
(`\label{rInnerproduct}`, eq. 3.16). -/
theorem integral_refinedInterp_eq_nodal_sum {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    (∫ x in (0 : ℝ)..1, refinedInterp M g x) =
      ∑ j : Fin (refinedCount M), refinedDualStep M j * g (refinedNodes M j.succ) := by
  have hn := refinedCount_pos M
  rw [refinedInterp_def,
    integral_periodicP1ShiftInterp_eq_sum zero_lt_one _ _ _ (by rwa [sub_zero]) 0]
  have hcast : (∑ k : Fin (refinedCount M - 1 + 1),
      (shiftNodes hn (refinedNodes M) k.succ - shiftNodes hn (refinedNodes M) k.castSucc) *
        ((g (shiftNodes hn (refinedNodes M) k.castSucc) + 0) +
          (g (shiftNodes hn (refinedNodes M) k.succ) + 0)) / 2) =
      (∑ j : Fin (refinedCount M), (1 / 2) * refinedStep M j * g (refinedNodes M j.castSucc)) +
      (∑ j : Fin (refinedCount M), (1 / 2) * refinedStep M j * g (refinedNodes M j.succ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun k _ ↦ ?_
    have h0 : shiftNodes hn (refinedNodes M) k.castSucc =
        refinedNodes M (⟨k.val, by omega⟩ : Fin (refinedCount M)).castSucc := by
      simp only [shiftNodes_apply]; congr 1
    have h1 : shiftNodes hn (refinedNodes M) k.succ =
        refinedNodes M (⟨k.val, by omega⟩ : Fin (refinedCount M)).succ := by
      simp only [shiftNodes_apply]; congr 1
    rw [h0, h1, refinedStep_apply]; ring
  have hshift : (∑ j : Fin (refinedCount M),
      (1 / 2) * refinedStep M j * g (refinedNodes M j.castSucc)) =
      ∑ p : Fin (refinedCount M),
        (1 / 2) * refinedStep M (refinedNextEdge M p) * g (refinedNodes M p.succ) := by
    refine (Finset.sum_bij (fun p _ ↦ refinedNextEdge M p) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ by
        rw [refinedNextEdge_def, refinedNextEdge_def] at hab
        split_ifs at hab <;> (have := congrArg Fin.val hab; ext; dsimp only at this; omega))
      (fun j _ ↦ by
        by_cases hj : j.val = 0
        · refine ⟨⟨refinedCount M - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [refinedNextEdge_def, dite_eq_right (by dsimp only; omega)]; ext; dsimp only; omega
        · refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [refinedNextEdge_def, dite_eq_left (by dsimp only; omega)]; ext; dsimp only; omega)
      fun p _ ↦ ?_).symm
    by_cases hp : p.val + 1 < refinedCount M
    · have he : refinedNextEdge M p = ⟨p.val + 1, hp⟩ := by
        rw [refinedNextEdge_def, dite_eq_left hp]
      rw [he, show (⟨p.val + 1, hp⟩ : Fin (refinedCount M)).castSucc = p.succ by ext; simp]
    · have he : refinedNextEdge M p = ⟨0, hn⟩ := by
        rw [refinedNextEdge_def, dite_eq_right hp]
      rw [he, show (⟨0, hn⟩ : Fin (refinedCount M)).castSucc = 0 by ext; rfl,
        show p.succ = Fin.last (refinedCount M) by ext; simp; omega,
        refinedNodes_zero, refinedNodes_last, hg (M.nodes 0)]
  rw [hcast, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [refinedDualStep_eq_avg_refinedStep]; ring

/-- Common-refinement discrete inner product `⟨f, g⟩_r = ∫_0^1 I_r (f * g)`
(`\label{rInnerproduct}`, eq. 3.16). -/
def refinedPairing {N : ℕ} (M : QCMesh N) (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, refinedInterp M (fun x ↦ f x * g x) x

/-- Definitional expansion of `refinedPairing`. -/
theorem refinedPairing_def {N : ℕ} (M : QCMesh N) (f g : ℝ → ℝ) :
    refinedPairing M f g = ∫ x in (0 : ℝ)..1, refinedInterp M (fun x ↦ f x * g x) x := by rfl

/-- Exact trapezoidal nodal sum representation of `refinedPairing` (`\label{rInnerproduct}`). -/
theorem refinedPairing_eq_nodal_sum {N : ℕ} (M : QCMesh N) {f g : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hg : Function.Periodic g 1) :
    refinedPairing M f g = ∑ j : Fin (refinedCount M),
      refinedDualStep M j * f (refinedNodes M j.succ) * g (refinedNodes M j.succ) := by
  rw [refinedPairing_def, integral_refinedInterp_eq_nodal_sum M (fun x ↦ by simp [hf x, hg x])]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact three-part decomposition of `⟨f, v_h⟩_h - ⟨f, v⟩_ε` across `T^r`
(`\label{Eq:ResGraExEnSplit}`, eq. 3.17). -/
theorem qcExtPairing_sub_atomExtPairing_eq_split {N : ℕ} (M : QCMesh N) (f v v_h : ℝ → ℝ) :
    qcExtPairing M f v_h - atomExtPairing N f v =
      (refinedPairing M f v - atomExtPairing N f v) +
        (refinedPairing M f v_h - refinedPairing M f v) +
        (qcExtPairing M f v_h - refinedPairing M f v_h) := by ring

end Papers.arxiv_1112_5480

end
