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

public import Papers.arxiv_1112_5480.RefinedMesh

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Continuum-Element Interpolation Projection Estimate (Lemma 3)

Formalizes the continuum element subset `K_c`, common-refinement element subcell, edge, and
interior node index sets `D¹_k, D²_k`, element mesh-size `\tilde{h}_k`, and Lemma 3
bounding `|⟨f, I_h v⟩_r - ⟨f, v⟩_r|` from Hao Wang, *A Posteriori
Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 3.3, lines 1132–1201), under standard Lean axioms.

## Main declarations

* `continuumElements`, `elemRefinedSubcells`, `elemRefinedEdges`, `elemInteriorRefinedNodes`,
  `tildeH`, `elemNodeIdx`, `elemEdgeIdx`, `qcInterp_eq_endpointAffine_on_cell`,
  `sum_refined_qcInterp_deriv_sq_le`.
* `abs_refinedPairing_qcInterp_sub_le`, `refinedPairing_qcInterp_sub_le`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  Lemma 3 (lines 1124–1201).

## Formalization Notes

* `APosteriori.tex` (`arXiv:1112.5480v1`) line 1133 prints `k = K_c` in place of `k ∈ K_c`, and
  lines 1137–1138 print `(j_{k+1} - j_k)` and `D²_k = {j_k + 1, ..., j_{k+1} - 1}` (shifted by
  one element index relative to the proof at lines 1147–1189, which uses `j_{k-1}..j_k`).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private lemma sum_weighted_abs_mul_le {ι : Type*} (S : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ S, 0 ≤ w i) (a b : ι → ℝ) :
    ∑ i ∈ S, w i * |a i| * |b i| ≤
      Real.sqrt (∑ i ∈ S, w i * a i ^ 2) * Real.sqrt (∑ i ∈ S, w i * b i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))]
  refine (Real.sqrt_sq (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (mul_nonneg (hw i hi) (abs_nonneg _)) (abs_nonneg _))).symm.trans_le
    (Real.sqrt_le_sqrt ?_)
  have hraw := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i ↦ Real.sqrt (w i) * |a i|) (fun i ↦ Real.sqrt (w i) * |b i|)
  have hl : (∑ i ∈ S, (Real.sqrt (w i) * |a i|) * (Real.sqrt (w i) * |b i|)) =
      ∑ i ∈ S, w i * |a i| * |b i| := Finset.sum_congr rfl fun i hi ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi), mul_assoc]
  have hr : ∀ q : ι → ℝ, (∑ i ∈ S, (Real.sqrt (w i) * |q i|) ^ 2) = ∑ i ∈ S, w i * q i ^ 2 :=
    fun q ↦ Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  rwa [hl, hr a, hr b] at hraw

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (S : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    ∑ i ∈ S, a i * b i ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  have h := sum_weighted_abs_mul_le S (fun _ _ ↦ zero_le_one) a b
  have hL : (∑ i ∈ S, (1 : ℝ) * |a i| * |b i|) = ∑ i ∈ S, a i * b i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [one_mul, abs_of_nonneg (ha i hi), abs_of_nonneg (hb i hi)]
  rw [hL] at h; simpa only [one_mul] using h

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

private lemma isH1OnInterval_sub {a b : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsH1OnInterval a b u u') (hv : IsH1OnInterval a b v v') :
    IsH1OnInterval a b (fun x ↦ u x - v x) (fun x ↦ u' x - v' x) :=
  ⟨hu.continuousOn.sub hv.continuousOn, hu.memLp.sub hv.memLp, fun x y hx hy ↦ by
    have h1 := (hu.sub_eq_integral hx hy).symm
    have h2 := (hv.sub_eq_integral hx hy).symm
    have hiu : IntervalIntegrable u' volume x y := by
      rcases le_total x y with hle | hle
      · exact (hu.mono hx.1 hy.2).intervalIntegrable hle
      · exact ((hu.mono hy.1 hx.2).intervalIntegrable hle).symm
    have hiv : IntervalIntegrable v' volume x y := by
      rcases le_total x y with hle | hle
      · exact (hv.mono hx.1 hy.2).intervalIntegrable hle
      · exact ((hv.mono hy.1 hx.2).intervalIntegrable hle).symm
    rw [intervalIntegral.integral_sub hiu hiv, h1, h2]; ring⟩

/-- Set `K_c` of continuum element indices `k : Fin M.K` (`M.isContinuumElem k`). -/
def continuumElements {N : ℕ} (M : QCMesh N) : Finset (Fin M.K) :=
  @Finset.filter (Fin M.K) M.isContinuumElem (Classical.decPred _) Finset.univ

/-- Membership characterization for `continuumElements`. -/
@[simp] theorem mem_continuumElements_iff {N : ℕ} {M : QCMesh N} {k : Fin M.K} :
    k ∈ continuumElements M ↔ M.isContinuumElem k := by simp [continuumElements]

/-- Number `j_k - j_{k-1}` of common-refinement subcells inside QC element `k : Fin M.K`. -/
def elemRefinedSubcells {N : ℕ} (M : QCMesh N) (k : Fin M.K) : ℕ :=
  (qcNodeRefinedIdx M k.succ).val - (qcNodeRefinedIdx M k.castSucc).val

/-- Definitional unfolding of `elemRefinedSubcells`. -/
theorem elemRefinedSubcells_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    elemRefinedSubcells M k =
      (qcNodeRefinedIdx M k.succ).val - (qcNodeRefinedIdx M k.castSucc).val := by rfl

/-- Endpoint index sum `(qcNodeRefinedIdx M k.castSucc).val + elemRefinedSubcells M k`. -/
theorem qcNodeRefinedIdx_castSucc_add_subcells {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    (qcNodeRefinedIdx M k.castSucc).val + elemRefinedSubcells M k =
      (qcNodeRefinedIdx M k.succ).val := by
  have hle := (strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ).le
  rw [Fin.le_def] at hle; rw [elemRefinedSubcells_def]; omega

/-- Positivity `0 < elemRefinedSubcells M k`. -/
theorem elemRefinedSubcells_pos {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    0 < elemRefinedSubcells M k :=
  Nat.sub_pos_of_lt (strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ)

/-- Refined edge subset `D¹_k` of edges `[x^r_e, x^r_{e+1}]` lying inside QC element `T_k`. -/
def elemRefinedEdges {N : ℕ} (M : QCMesh N) (k : Fin M.K) : Finset (Fin (refinedCount M)) :=
  Finset.univ.filter fun e ↦
    (qcNodeRefinedIdx M k.castSucc).val ≤ e.val ∧ e.val < (qcNodeRefinedIdx M k.succ).val

/-- Membership characterization for `elemRefinedEdges`. -/
@[simp] theorem mem_elemRefinedEdges_iff {N : ℕ} {M : QCMesh N} {k : Fin M.K}
    {e : Fin (refinedCount M)} : e ∈ elemRefinedEdges M k ↔
      (qcNodeRefinedIdx M k.castSucc).val ≤ e.val ∧ e.val < (qcNodeRefinedIdx M k.succ).val := by
  simp [elemRefinedEdges]

/-- Interior refined node subset `D²_k` (`j_k + 1 ≤ j.succ ≤ j_{k+1} - 1`) inside element `T_k`. -/
def elemInteriorRefinedNodes {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    Finset (Fin (refinedCount M)) :=
  Finset.univ.filter fun j ↦
    (qcNodeRefinedIdx M k.castSucc).val < j.succ.val ∧
      j.succ.val < (qcNodeRefinedIdx M k.succ).val

/-- Membership characterization for `elemInteriorRefinedNodes`. -/
@[simp] theorem mem_elemInteriorRefinedNodes_iff {N : ℕ} {M : QCMesh N} {k : Fin M.K}
    {j : Fin (refinedCount M)} : j ∈ elemInteriorRefinedNodes M k ↔
      (qcNodeRefinedIdx M k.castSucc).val < j.succ.val ∧
        j.succ.val < (qcNodeRefinedIdx M k.succ).val := by
  simp [elemInteriorRefinedNodes]

/-- Element mesh-size parameter `\tilde{h}_k = (1 / 2) * (j_{k+1} - j_k) * ε` on `T_k`. -/
def tildeH {N : ℕ} (M : QCMesh N) (k : Fin M.K) : ℝ :=
  (1 / 2) * (elemRefinedSubcells M k : ℝ) * atomSpacing N

/-- Definitional expansion of `tildeH`. -/
theorem tildeH_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    tildeH M k = (1 / 2) * (elemRefinedSubcells M k : ℝ) * atomSpacing N := by rfl

/-- Nonnegativity `0 ≤ tildeH M k`. -/
theorem tildeH_nonneg {N : ℕ} (M : QCMesh N) (k : Fin M.K) : 0 ≤ tildeH M k := by
  rw [tildeH_def]; exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (atomSpacing_nonneg N)

/-- Global refined node index of the `i`-th refined node inside QC element `k`. -/
def elemNodeIdx {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (i : Fin (elemRefinedSubcells M k + 1)) : Fin (refinedCount M + 1) :=
  ⟨(qcNodeRefinedIdx M k.castSucc).val + i.val, by
    have := (qcNodeRefinedIdx M k.succ).isLt
    have hlt := strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ
    dsimp only [elemRefinedSubcells] at *; omega⟩

/-- Value formula `(elemNodeIdx M k i).val = (qcNodeRefinedIdx M k.castSucc).val + i.val`. -/
@[simp] theorem elemNodeIdx_val {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (i : Fin (elemRefinedSubcells M k + 1)) :
    (elemNodeIdx M k i).val = (qcNodeRefinedIdx M k.castSucc).val + i.val := by rfl

/-- Global refined edge index of the `e`-th refined subcell inside QC element `k`. -/
def elemEdgeIdx {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (e : Fin (elemRefinedSubcells M k)) : Fin (refinedCount M) :=
  ⟨(qcNodeRefinedIdx M k.castSucc).val + e.val, by
    have := (qcNodeRefinedIdx M k.succ).isLt
    have hlt := strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ
    dsimp only [elemRefinedSubcells] at *; omega⟩

/-- Value formula `(elemEdgeIdx M k e).val = (qcNodeRefinedIdx M k.castSucc).val + e.val`. -/
@[simp] theorem elemEdgeIdx_val {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (e : Fin (elemRefinedSubcells M k)) :
    (elemEdgeIdx M k e).val = (qcNodeRefinedIdx M k.castSucc).val + e.val := by rfl

/-- Inclusion of every refined node of element `k` inside `[M.nodes k.castSucc, M.nodes k.succ]`. -/
theorem elemNodeIdx_mem_Icc {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (i : Fin (elemRefinedSubcells M k + 1)) :
    refinedNodes M (elemNodeIdx M k i) ∈ Icc (M.nodes k.castSucc) (M.nodes k.succ) := by
  have h1 : qcNodeRefinedIdx M k.castSucc ≤ elemNodeIdx M k i :=
    Fin.le_def.mpr (by simp [elemNodeIdx])
  have h2 : elemNodeIdx M k i ≤ qcNodeRefinedIdx M k.succ := by
    rw [Fin.le_def]; simp only [elemNodeIdx, elemRefinedSubcells]
    have := (strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ).le
    rw [Fin.le_def] at this; omega
  rw [← refinedNodes_qcNodeRefinedIdx M k.castSucc, ← refinedNodes_qcNodeRefinedIdx M k.succ]
  exact ⟨(strictMono_refinedNodes M).monotone h1, (strictMono_refinedNodes M).monotone h2⟩

/-- Left endpoint index identity `(elemEdgeIdx M k e).castSucc = elemNodeIdx M k e.castSucc`. -/
theorem elemEdgeIdx_castSucc {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (e : Fin (elemRefinedSubcells M k)) :
    (elemEdgeIdx M k e).castSucc = elemNodeIdx M k e.castSucc := by
  ext; simp [elemEdgeIdx, elemNodeIdx]

/-- Right endpoint index identity `(elemEdgeIdx M k e).succ = elemNodeIdx M k e.succ`. -/
theorem elemEdgeIdx_succ {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (e : Fin (elemRefinedSubcells M k)) :
    (elemEdgeIdx M k e).succ = elemNodeIdx M k e.succ := by
  ext; simp only [elemEdgeIdx, elemNodeIdx, Fin.val_succ]; omega

/-- Cell step length of `elemEdgeIdx M k e` as a difference of `elemNodeIdx` coordinates. -/
theorem refinedStep_elemEdgeIdx {N : ℕ} (M : QCMesh N) (k : Fin M.K)
    (e : Fin (elemRefinedSubcells M k)) :
    refinedStep M (elemEdgeIdx M k e) =
      refinedNodes M (elemNodeIdx M k e.succ) - refinedNodes M (elemNodeIdx M k e.castSucc) := by
  rw [refinedStep_apply, elemEdgeIdx_castSucc, elemEdgeIdx_succ]

/-- Every non-continuum (atomistic) QC element contains exactly one refined subcell. -/
theorem atomElem_subcells_one {N : ℕ} (M : QCMesh N) {k : Fin M.K}
    (ha : ¬ M.isContinuumElem k) : elemRefinedSubcells M k = 1 := by
  rw [M.isContinuumElem_def, not_not, M.isAtomElem_def] at ha
  rcases ha with ⟨i, hi1, hi2⟩
  have hlt := strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ
  by_contra hne
  have hlt2 : (qcNodeRefinedIdx M k.castSucc).val + 1 < (qcNodeRefinedIdx M k.succ).val := by
    dsimp only [elemRefinedSubcells] at hne; rw [Fin.lt_def] at hlt; omega
  let p : Fin (refinedCount M + 1) := ⟨(qcNodeRefinedIdx M k.castSucc).val + 1, by
    have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩
  have hp_lo : M.nodes k.castSucc < refinedNodes M p := by
    rw [← refinedNodes_qcNodeRefinedIdx]
    exact strictMono_refinedNodes M (Fin.lt_def.mpr (by simp [p]))
  have hp_hi : refinedNodes M p < M.nodes k.succ := by
    rw [← refinedNodes_qcNodeRefinedIdx]
    exact strictMono_refinedNodes M (Fin.lt_def.mpr hlt2)
  have hmem := (mem_range_refinedNodes_iff M (refinedNodes M p)).mp ⟨p, rfl⟩
  have hq : ∃ q : Fin (M.K + 1), M.nodes q = refinedNodes M p := by
    rcases hmem with hq_mem | ⟨ℓ, hℓ, _⟩
    · exact hq_mem
    · have hla_le : M.nodes (M.La i) ≤ M.nodes k.castSucc :=
        M.strictMono.monotone (Fin.le_def.mpr (by simp [hi1]))
      have hle_ra : M.nodes k.succ ≤ M.nodes (M.Ra i) :=
        M.strictMono.monotone (Fin.le_def.mpr (by simp [hi2]))
      obtain ⟨q, hq⟩ := M.atom_mem_nodes i ℓ ⟨by linarith, by linarith⟩
      exact ⟨q, hq.trans hℓ⟩
  rcases hq with ⟨q, hq⟩; rw [← hq] at hp_lo hp_hi
  have h1 := M.strictMono.lt_iff_lt.mp hp_lo; have h2 := M.strictMono.lt_iff_lt.mp hp_hi
  rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega

/-- Element-wise affine representation of `qcInterp M g` on `[M.nodes k.castSucc, M.nodes k.succ]`.
-/
theorem qcInterp_eq_endpointAffine_on_cell {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) (k : Fin M.K) {x : ℝ}
    (hx : x ∈ Icc (M.nodes k.castSucc) (M.nodes k.succ)) :
    qcInterp M g x = endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g x := by
  let k' : Fin (M.K - 1 + 1) := ⟨k.val, by have := M.hK; omega⟩
  have h0 : shiftNodes M.hK M.nodes k'.castSucc = M.nodes k.castSucc := by
    simp only [shiftNodes_apply, k']; congr 1
  have h1 : shiftNodes M.hK M.nodes k'.succ = M.nodes k.succ := by
    simp only [shiftNodes_apply, k']; congr 1
  rw [(qcInterp_eq_periodicP1ShiftInterp M hg).1,
    periodicP1ShiftInterp_eq_on_Icc zero_lt_one _ _ (by rwa [sub_zero]) 0 k'
      (by rwa [h0, h1]), add_zero, h0, h1]

/-- Pairwise disjointness of interior refined node sets `elemInteriorRefinedNodes M k` across
distinct QC elements. -/
theorem elemInteriorRefinedNodes_disj {N : ℕ} (M : QCMesh N) :
    ((Finset.univ : Finset (Fin M.K)) : Set (Fin M.K)).Pairwise
      (Function.onFun Disjoint (elemInteriorRefinedNodes M)) := fun k₁ _ k₂ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]; intro j hj₁ hj₂
  rw [mem_elemInteriorRefinedNodes_iff] at hj₁ hj₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (qcNodeRefinedIdx M k₁.succ).val ≤ (qcNodeRefinedIdx M k₂.castSucc).val :=
      Fin.le_def.mp ((strictMono_qcNodeRefinedIdx M).monotone (Fin.le_def.mpr (by
        rw [Fin.lt_def] at hlt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
    omega
  · have hle : (qcNodeRefinedIdx M k₂.succ).val ≤ (qcNodeRefinedIdx M k₁.castSucc).val :=
      Fin.le_def.mp ((strictMono_qcNodeRefinedIdx M).monotone (Fin.le_def.mpr (by
        rw [Fin.lt_def] at hgt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
    omega

/-- Pairwise disjointness of refined edge sets `elemRefinedEdges M k` across distinct QC
elements. -/
theorem elemRefinedEdges_disj {N : ℕ} (M : QCMesh N) :
    ((Finset.univ : Finset (Fin M.K)) : Set (Fin M.K)).Pairwise
      (Function.onFun Disjoint (elemRefinedEdges M)) := fun k₁ _ k₂ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
  rw [mem_elemRefinedEdges_iff] at he₁ he₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (qcNodeRefinedIdx M k₁.succ).val ≤ (qcNodeRefinedIdx M k₂.castSucc).val :=
      Fin.le_def.mp ((strictMono_qcNodeRefinedIdx M).monotone (Fin.le_def.mpr (by
        rw [Fin.lt_def] at hlt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
    omega
  · have hle : (qcNodeRefinedIdx M k₂.succ).val ≤ (qcNodeRefinedIdx M k₁.castSucc).val :=
      Fin.le_def.mp ((strictMono_qcNodeRefinedIdx M).monotone (Fin.le_def.mpr (by
        rw [Fin.lt_def] at hgt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
    omega

/-- Left endpoint index identity `elemNodeIdx M k 0 = qcNodeRefinedIdx M k.castSucc`. -/
theorem elemNodeIdx_zero {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    elemNodeIdx M k 0 = qcNodeRefinedIdx M k.castSucc := by
  ext; simp [elemNodeIdx]

/-- Right endpoint index identity
`elemNodeIdx M k (Fin.last (elemRefinedSubcells M k)) = qcNodeRefinedIdx M k.succ`. -/
theorem elemNodeIdx_last {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    elemNodeIdx M k (Fin.last (elemRefinedSubcells M k)) = qcNodeRefinedIdx M k.succ := by
  ext; simp only [elemNodeIdx, Fin.val_last, elemRefinedSubcells]
  have := (strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ).le
  rw [Fin.le_def] at this; omega

/-- Refined-grid `ℓ²` slope stability of `qcInterp M v` (`‖((I_h v)^r)'‖_{ℓ²_{ε^r}}^2 ≤`
`‖v'‖_{ℓ²_ε}^2`). -/
theorem sum_refined_qcInterp_deriv_sq_le {N : ℕ} (M : QCMesh N) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v 1) (hv_p1 : atomInterp N v = v) :
    (∑ e' : Fin (refinedCount M),
        refinedStep M e' * (refinedFirstDeriv M (qcInterp M v) e') ^ 2) ≤
      atomL2NormSq N (atomStrain N (atomVec N v)) := by
  have hn := refinedCount_pos M; have hvh_h1 := isH1Periodic_qcInterp M hv_per
  have hcell : ∀ e' : Fin (refinedCount M),
      refinedStep M e' * (refinedFirstDeriv M (qcInterp M v) e') ^ 2 ≤
        ∫ x in refinedNodes M e'.castSucc..refinedNodes M e'.succ,
          (qcInterpDeriv M v x) ^ 2 := fun e' ↦ by
    have hab : refinedNodes M e'.castSucc < refinedNodes M e'.succ :=
      strictMono_refinedNodes M e'.castSucc_lt_succ
    rw [refinedFirstDeriv_apply, refinedStep_apply, endpointSlope_apply, div_pow,
      ← mul_div_assoc, sq (refinedNodes M e'.succ - refinedNodes M e'.castSucc),
      mul_div_mul_left _ _ (sub_pos.mpr hab).ne']
    exact endpointSlope_sq_div_le_integral_sq hab (hvh_h1.isH1OnInterval hab.le)
  refine (Finset.sum_le_sum fun e' _ ↦ hcell e').trans ?_
  have htot : (∑ e' : Fin (refinedCount M),
      ∫ x in refinedNodes M e'.castSucc..refinedNodes M e'.succ, (qcInterpDeriv M v x) ^ 2) =
      ∫ x in (0 : ℝ)..1, (qcInterpDeriv M v x) ^ 2 := by
    have hper_q : Function.Periodic (fun x ↦ (qcInterpDeriv M v x) ^ 2) 1 := fun x ↦ by
      have hp := hvh_h1.periodic_deriv x; rw [sub_zero] at hp; dsimp only; rw [hp]
    rw [intervalIntegral_periodic_eq_shift (a := 0) (b := 1) (by simpa [sub_zero] using hper_q)
      (refinedNodes M 0), sub_zero, ← refinedNodes_period M]
    exact (integral_subdivision_fin_eq_sum hn fun e' ↦
      (hvh_h1.isH1OnInterval
        (strictMono_refinedNodes M e'.castSucc_lt_succ).le).intervalIntegrable_sq
        (strictMono_refinedNodes M e'.castSucc_lt_succ).le).symm
  rw [htot, ← integral_atomInterpDeriv_sq_eq_atomL2NormSq M.hN v]
  have hh_a := isH1Periodic_atomInterp M.hN hv_per; rw [hv_p1] at hh_a
  rw [(qcInterp_eq_periodicP1ShiftInterp M hv_per).2]
  exact integral_periodicP1ShiftDeriv_sq_le hh_a (shiftNodes M.hK M.nodes)
    (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq)

/-- **Lemma 3 (`APosteriori.tex`, line 1132)**:
`|⟨f, v_h⟩_r - ⟨f, v⟩_r| ≤`
`(∑_{k ∈ K_c} \tilde{h}_k^2 ‖f^r‖²_{ℓ²_{ε̄^r}(D²_k)})^{1/2} ‖v'‖_{ℓ²_ε}`. -/
theorem abs_refinedPairing_qcInterp_sub_le {N : ℕ} (M : QCMesh N) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1)
    (hv_p1 : atomInterp N v = v) :
    |refinedPairing M f (qcInterp M v) - refinedPairing M f v| ≤
      Real.sqrt (∑ k ∈ continuumElements M, (tildeH M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  let vh := qcInterp M v
  have hvh_per : Function.Periodic vh 1 := periodic_qcInterp M hv_per
  rw [refinedPairing_eq_nodal_sum M hf_per hvh_per, refinedPairing_eq_nodal_sum M hf_per hv_per,
    ← Finset.sum_sub_distrib]
  let term : Fin (refinedCount M) → ℝ := fun j ↦
    refinedDualStep M j * f (refinedNodes M j.succ) *
      (vh (refinedNodes M j.succ) - v (refinedNodes M j.succ))
  have hterm_eq : ∀ j : Fin (refinedCount M),
      refinedDualStep M j * f (refinedNodes M j.succ) * vh (refinedNodes M j.succ) -
        refinedDualStep M j * f (refinedNodes M j.succ) * v (refinedNodes M j.succ) = term j :=
    fun j ↦ by dsimp only [term]; ring
  simp_rw [hterm_eq]
  have hzero_out : ∀ j : Fin (refinedCount M),
      j ∉ (continuumElements M).biUnion (elemInteriorRefinedNodes M) → term j = 0 := fun j hj ↦ by
    have hidx := (isStrictIntervalSubdivision_qcNodeRefinedIdx M).isIntervalSubdivision
    have hj_ico : (j.castSucc : Fin (refinedCount M + 1)) ∈
        Ico (0 : Fin (refinedCount M + 1)) (Fin.last (refinedCount M)) :=
      ⟨Fin.zero_le _, Fin.castSucc_lt_last j⟩
    obtain ⟨k, hk, -⟩ := hidx.existsUnique_mem_Ico hj_ico
    have hlo : (qcNodeRefinedIdx M k.castSucc).val ≤ j.val := Fin.le_def.mp hk.1
    have hhi : j.val < (qcNodeRefinedIdx M k.succ).val := Fin.lt_def.mp hk.2
    by_cases hright : j.val + 1 = (qcNodeRefinedIdx M k.succ).val
    · have hp : refinedNodes M j.succ = M.nodes k.succ := by
        rw [show j.succ = qcNodeRefinedIdx M k.succ from Fin.ext (by simp [hright]),
          refinedNodes_qcNodeRefinedIdx]
      simp [term, vh, hp, qcInterp_node_periodic M hv_per k.succ]
    · have hk_int : j ∈ elemInteriorRefinedNodes M k :=
        mem_elemInteriorRefinedNodes_iff.mpr ⟨by simp; omega, by simp; omega⟩
      have hk_cont : k ∈ continuumElements M :=
        mem_continuumElements_iff.mpr (by_contra fun ha ↦ by
          have h1 := atomElem_subcells_one M ha; dsimp only [elemRefinedSubcells] at h1; omega)
      exact absurd (Finset.mem_biUnion.mpr ⟨k, hk_cont, hk_int⟩) hj
  rw [← Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hzero_out j hj,
    Finset.sum_biUnion (fun k₁ _ k₂ _ h ↦ elemInteriorRefinedNodes_disj M (by simp) (by simp) h)]
  have helem_bound : ∀ k ∈ continuumElements M,
      |∑ j ∈ elemInteriorRefinedNodes M k, term j| ≤
        tildeH M k *
          Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) *
          Real.sqrt (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2) :=
    fun k _ ↦ by
      let m := elemRefinedSubcells M k
      have hmk := elemRefinedSubcells_pos M k
      have hm_le : (qcNodeRefinedIdx M k.castSucc).val ≤ (qcNodeRefinedIdx M k.succ).val :=
        Fin.le_def.mp (strictMono_qcNodeRefinedIdx M k.castSucc_lt_succ).le
      let jOf : ∀ i : Fin (m + 1), 0 < i.val → Fin (refinedCount M) := fun i hi ↦
        ⟨(qcNodeRefinedIdx M k.castSucc).val + i.val - 1, by
          have := (qcNodeRefinedIdx M k.succ).isLt; dsimp only [m, elemRefinedSubcells] at *; omega⟩
      have hjOf_succ : ∀ i (hi : 0 < i.val), (jOf i hi).succ = elemNodeIdx M k i := fun i hi ↦ by
        ext; simp only [jOf, elemNodeIdx, Fin.val_succ]; omega
      let g : Fin (m + 1) → ℝ := fun i ↦
        vh (refinedNodes M (elemNodeIdx M k i)) - v (refinedNodes M (elemNodeIdx M k i))
      let ε₁ : Fin m → ℝ := fun e ↦ refinedStep M (elemEdgeIdx M k e)
      let ε₀ : Fin (m + 1) → ℝ := fun i ↦ if h : 0 < i.val then refinedDualStep M (jOf i h) else 1
      have hε₁_pos : ∀ e : Fin m, 0 < ε₁ e := fun e ↦ refinedStep_pos M _
      have hε₁_le : ∀ e : Fin m, ε₁ e ≤ atomSpacing N := fun e ↦ refinedStep_le_atomSpacing M _
      have hε₀_le : ∀ i ∈ interiorNodes m, ε₀ i ≤ atomSpacing N := fun i hi ↦ by
        rw [mem_interiorNodes_iff] at hi; simp only [ε₀, dite_eq_left hi.1]
        exact refinedDualStep_le_atomSpacing M _
      have hg0 : g 0 = 0 := by
        simp [g, elemNodeIdx_zero, vh, qcInterp_node_periodic M hv_per k.castSucc]
      have hgl : g (Fin.last m) = 0 := by
        dsimp only [g]; rw [elemNodeIdx_last, refinedNodes_qcNodeRefinedIdx]
        simp [vh, qcInterp_node_periodic M hv_per k.succ]
      have hfried := discreteFriedrichs_l2_uniform_bound ε₀ hε₁_pos hε.le hε₀_le hε₁_le hg0 hgl
      have hbij : ∀ (F : Fin (refinedCount M) → ℝ),
          (∑ j ∈ elemInteriorRefinedNodes M k, F j) =
            ∑ i ∈ interiorNodes m, if h : 0 < i.val then F (jOf i h) else 0 := fun F ↦
        (Finset.sum_bij (fun i hi ↦ jOf i (mem_interiorNodes_iff.mp hi).1)
          (fun i hi ↦ by
            rw [mem_interiorNodes_iff] at hi; rw [mem_elemInteriorRefinedNodes_iff]
            dsimp only [jOf, m, elemRefinedSubcells] at *; simp; omega)
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by
            rw [mem_interiorNodes_iff] at hi₁ hi₂
            have hv := congrArg Fin.val heq; dsimp only [jOf] at hv; ext; omega)
          (fun j hj ↦ by
            rw [mem_elemInteriorRefinedNodes_iff] at hj
            have hjs : j.succ.val = j.val + 1 := Fin.val_succ j
            have hi_lt : j.succ.val - (qcNodeRefinedIdx M k.castSucc).val < m + 1 := by
              dsimp only [m, elemRefinedSubcells]; omega
            have hi_mem : (⟨j.succ.val - (qcNodeRefinedIdx M k.castSucc).val, hi_lt⟩ :
                Fin (m + 1)) ∈ interiorNodes m := by
              rw [mem_interiorNodes_iff]; dsimp only [m, elemRefinedSubcells]; simp; omega
            refine ⟨_, hi_mem, by ext; simp only [jOf]; omega⟩)
          fun i hi ↦ by rw [dite_eq_left (mem_interiorNodes_iff.mp hi).1]).symm
      have hsum_int : (∑ j ∈ elemInteriorRefinedNodes M k, term j) =
          ∑ i ∈ interiorNodes m, ε₀ i * f (refinedNodes M (elemNodeIdx M k i)) * g i := by
        rw [hbij term]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 := (mem_interiorNodes_iff.mp hi).1
        simp only [ε₀, dite_eq_left hi0, term, g, hjOf_succ i hi0]
      have hmap_f : (∑ i ∈ interiorNodes m, ε₀ i * (f (refinedNodes M (elemNodeIdx M k i))) ^ 2) =
          ∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2 := by
        rw [hbij (fun j ↦ refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 := (mem_interiorNodes_iff.mp hi).1
        simp only [ε₀, dite_eq_left hi0, hjOf_succ i hi0]
      have hmap_g : discreteLpNorm2 ε₀ g =
          Real.sqrt (∑ i ∈ interiorNodes m, ε₀ i * g i ^ 2) := by
        rw [discreteLpNorm2_apply, ← Finset.sum_subset (Finset.subset_univ (interiorNodes m))
          fun i _ hi ↦ by
            rw [mem_interiorNodes_iff] at hi
            rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
            · rw [show i = 0 from Fin.ext h0.symm, hg0]; ring
            · have hl : i = Fin.last m := Fin.ext (by simp; have := i.isLt; omega)
              rw [hl, hgl]; ring]
      have htri : |∑ j ∈ elemInteriorRefinedNodes M k, term j| ≤
          Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) *
            discreteLpNorm2 ε₀ g := by
        rw [hsum_int]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hcs := sum_weighted_abs_mul_le (interiorNodes m) (w := ε₀) (fun i hi ↦ by
          have hi0 := (mem_interiorNodes_iff.mp hi).1
          rw [show ε₀ i = refinedDualStep M (jOf i hi0) from dite_eq_left hi0]
          exact (refinedDualStep_pos M _).le)
          (fun i ↦ f (refinedNodes M (elemNodeIdx M k i))) g
        rw [hmap_f] at hcs; rw [hmap_g]
        refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hcs
        have hi0 := (mem_interiorNodes_iff.mp hi).1
        rw [show ε₀ i = refinedDualStep M (jOf i hi0) from dite_eq_left hi0,
          abs_mul, abs_mul, abs_of_pos (refinedDualStep_pos M (jOf i hi0))]
      have hh1 : IsH1OnInterval (M.nodes k.castSucc) (M.nodes k.succ) v (atomInterpDeriv N v) := by
        have h := (isH1Periodic_atomInterp hN hv_per).isH1OnInterval
          (M.strictMono (Fin.castSucc_lt_succ (i := k))).le
        rwa [hv_p1] at h
      let wk := endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) v
      have hwk_eq : ∀ x ∈ Icc (M.nodes k.castSucc) (M.nodes k.succ), vh x = wk x := fun x hx ↦
        qcInterp_eq_endpointAffine_on_cell M hv_per k hx
      have hd_wk : (fun _ : ℝ ↦ endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v) =
          fun x ↦ deriv wk x := funext fun x ↦ (deriv_endpointAffineInterp _ _ _ x).symm
      have hwk_h1 :
          IsH1OnInterval (M.nodes k.castSucc) (M.nodes k.succ) wk (fun x ↦ deriv wk x) := by
        rw [← hd_wk]
        exact isH1OnInterval_endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ)
          (M.nodes k.castSucc) (M.nodes k.succ) v
      have hh_diff : IsH1OnInterval (M.nodes k.castSucc) (M.nodes k.succ)
          (fun x ↦ wk x - v x) (fun x ↦ deriv wk x - atomInterpDeriv N v x) :=
        isH1OnInterval_sub hwk_h1 hh1
      have hslope_bound : discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ g) ≤
          Real.sqrt (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2) := by
        rw [discreteLpNorm2_apply]; refine Real.sqrt_le_sqrt ?_
        have hle_sum : (∑ e : Fin m, ε₁ e * (discreteFirstDeriv ε₁ g e) ^ 2) ≤
            ∑ e : Fin m, ∫ x in refinedNodes M (elemNodeIdx M k e.castSucc)..
              refinedNodes M (elemNodeIdx M k e.succ),
              (deriv wk x - atomInterpDeriv N v x) ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          let a := refinedNodes M (elemNodeIdx M k e.castSucc)
          let b := refinedNodes M (elemNodeIdx M k e.succ)
          have hab : a < b := strictMono_refinedNodes M (Fin.lt_def.mpr (by simp [elemNodeIdx]))
          have hε₁_eq : ε₁ e = b - a := refinedStep_elemEdgeIdx M k e
          have hga : g e.castSucc = wk a - v a := by
            dsimp only [g, a]; rw [hwk_eq _ (elemNodeIdx_mem_Icc M k e.castSucc)]
          have hgb : g e.succ = wk b - v b := by
            dsimp only [g, b]; rw [hwk_eq _ (elemNodeIdx_mem_Icc M k e.succ)]
          have hsub_diff : discreteFirstDeriv ε₁ g e = (wk b - v b - (wk a - v a)) / (b - a) := by
            rw [discreteFirstDeriv_apply, hε₁_eq, hga, hgb]
          rw [hε₁_eq, hsub_diff, div_pow, ← mul_div_assoc, sq (b - a),
            mul_div_mul_left _ _ (sub_pos.mpr hab).ne']
          exact endpointSlope_sq_div_le_integral_sq hab (hh_diff.mono
            (elemNodeIdx_mem_Icc M k e.castSucc).1 (elemNodeIdx_mem_Icc M k e.succ).2)
        have hnode0 : refinedNodes M (elemNodeIdx M k 0) = M.nodes k.castSucc := by
          rw [elemNodeIdx_zero, refinedNodes_qcNodeRefinedIdx]
        have hnodel : refinedNodes M (elemNodeIdx M k (Fin.last m)) = M.nodes k.succ := by
          rw [elemNodeIdx_last, refinedNodes_qcNodeRefinedIdx]
        have hint_e : ∀ e : Fin m, IntervalIntegrable
            (fun x ↦ (deriv wk x - atomInterpDeriv N v x) ^ 2) volume
            (refinedNodes M (elemNodeIdx M k e.castSucc))
            (refinedNodes M (elemNodeIdx M k e.succ)) := fun e ↦
          (hh_diff.mono (elemNodeIdx_mem_Icc M k e.castSucc).1
            (elemNodeIdx_mem_Icc M k e.succ).2).intervalIntegrable_sq
            (strictMono_refinedNodes M (Fin.lt_def.mpr (by simp [elemNodeIdx]))).le
        have hint_sub : (∑ e : Fin m, ∫ x in refinedNodes M (elemNodeIdx M k e.castSucc)..
              refinedNodes M (elemNodeIdx M k e.succ),
              (deriv wk x - atomInterpDeriv N v x) ^ 2) =
            ∫ x in M.nodes k.castSucc..M.nodes k.succ,
              (atomInterpDeriv N v x - deriv wk x) ^ 2 := by
          have hdiv := integral_subdivision_fin_eq_sum hmk
            (y := fun i ↦ refinedNodes M (elemNodeIdx M k i)) hint_e
          rw [← hdiv, hnode0, hnodel]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
        refine hle_sum.trans (hint_sub ▸ integral_sub_deriv_endpointAffineInterp_sq_le
          (M.strictMono (Fin.castSucc_lt_succ (i := k))).le hh1)
      have htilde : (1 / 2) * (m : ℝ) * atomSpacing N = tildeH M k := by dsimp only [m, tildeH]
      calc |∑ j ∈ elemInteriorRefinedNodes M k, term j|
          ≤ Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) * discreteLpNorm2 ε₀ g := htri
        _ ≤ Real.sqrt _ * (tildeH M k * discreteLpNorm2 ε₁ (discreteFirstDeriv ε₁ g)) :=
            mul_le_mul_of_nonneg_left (htilde ▸ hfried) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt _ * (tildeH M k * Real.sqrt
              (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hslope_bound (tildeH_nonneg M k))
              (Real.sqrt_nonneg _)
        _ = _ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
    helem_bound k hk).trans ?_)
  have hcs_k := sum_mul_le_sqrt_mul_sqrt (continuumElements M)
    (a := fun k ↦ tildeH M k * Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
      refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2))
    (b := fun k ↦ Real.sqrt
      (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2))
    (fun k _ ↦ mul_nonneg (tildeH_nonneg M k) (Real.sqrt_nonneg _))
    (fun _ _ ↦ Real.sqrt_nonneg _)
  have hleft_sq : (∑ k ∈ continuumElements M, (tildeH M k *
      Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2)) ^ 2) =
      ∑ k ∈ continuumElements M, (tildeH M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _))]
  have hright_sq : (∑ k ∈ continuumElements M, (Real.sqrt
      (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2)) ^ 2) ≤
      atomL2NormSq N (atomStrain N (atomVec N v)) := by
    have hsq : ∀ k : Fin M.K, (Real.sqrt
        (∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2)) ^ 2 =
        ∫ x in M.nodes k.castSucc..M.nodes k.succ, (atomInterpDeriv N v x) ^ 2 := fun k ↦
      Real.sq_sqrt (intervalIntegral.integral_nonneg
        (M.strictMono (Fin.castSucc_lt_succ (i := k))).le fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_congr rfl fun k _ ↦ hsq k]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (continuumElements M))
      fun k _ _ ↦ intervalIntegral.integral_nonneg
        (M.strictMono (Fin.castSucc_lt_succ (i := k))).le fun _ _ ↦ sq_nonneg _).trans_eq ?_
    rw [← integral_atomInterpDeriv_sq_eq_atomL2NormSq hN v]
    have hper' : Function.Periodic (fun x ↦ (atomInterpDeriv N v x) ^ 2) 1 := fun x ↦ by
      dsimp only
      rw [periodic_atomInterpDeriv N (F := 0) (fun t ↦ by rw [hv_per t, add_zero]) x]
    exact (integral_period_eq_sum_qcCells M hper' fun k ↦
      ((isH1Periodic_atomInterp hN hv_per).isH1OnInterval
        (M.strictMono (Fin.castSucc_lt_succ (i := k))).le).intervalIntegrable_sq
        (M.strictMono (Fin.castSucc_lt_succ (i := k))).le).symm
  rw [← hleft_sq, atomL2Norm_def]
  exact hcs_k.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hright_sq) (Real.sqrt_nonneg _))

/-- Signed corollary of `abs_refinedPairing_qcInterp_sub_le` (`\label{Lemma:ResGraExEn-2}`). -/
theorem refinedPairing_qcInterp_sub_le {N : ℕ} (M : QCMesh N) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1)
    (hv_p1 : atomInterp N v = v) :
    refinedPairing M f (qcInterp M v) - refinedPairing M f v ≤
      Real.sqrt (∑ k ∈ continuumElements M, (tildeH M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) *
        atomL2Norm N (atomStrain N (atomVec N v)) :=
  (le_abs_self _).trans (abs_refinedPairing_qcInterp_sub_le M hf_per hv_per hv_p1)

end Papers.arxiv_1112_5480

end
