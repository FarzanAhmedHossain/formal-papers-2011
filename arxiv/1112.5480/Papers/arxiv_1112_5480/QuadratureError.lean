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

public import Papers.arxiv_1112_5480.QCInterpError

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Common-Refinement vs. QC Quadrature Error Estimate (Lemma 4)

Formalizes the quadrature mesh parameter `\hat{h}_k^2`, the discrete product second-difference
identity on affine cells, trapezoidal weight reduction, element-wise quadrature bounds, and
Lemma 4 bounding `|⟨f, v_h⟩_h - ⟨f, v_h⟩_r|` from Hao Wang,
*A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 3.3, lines 1195–1321), under standard Lean axioms.

## Main declarations

* `hatHSq`, `hatHSq_nonneg`, `discreteSecondDeriv_mul_of_affine`,
  `abs_qcExtPairing_sub_refinedPairing_le`, `qcExtPairing_sub_refinedPairing_le`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  Lemma 4 (lines 1195–1321).

## Formalization Notes

* `APosteriori.tex` (`arXiv:1112.5480v1`) lines 1202–1208 print `k = K_c`, `\hat{h}_{k+1}^4` in
  place of `\hat{h}_k^4` (refuted inside `externalResidual_paperFormula_counterexample`), and
  `D¹_k = {j_k + 1, ..., j_{k+1}}` (shifted by one element index relative to the proof at lines
  1255–1309, which sums over `j_{k-1} + 1..j_k`).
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

/-- Squared quadrature-error mesh parameter `\hat{h}_k^2` on QC element `T_k`
(`APosteriori.tex`, line 1260). -/
def hatHSq {N : ℕ} (M : QCMesh N) (k : Fin M.K) : ℝ :=
  ((elemRefinedSubcells M k : ℝ) * atomSpacing N) *
    (((elemRefinedSubcells M k + 1 : ℕ) : ℝ) * atomSpacing N) ^ 2 /
    (M.nodes k.succ - M.nodes k.castSucc)

/-- Definitional expansion of `hatHSq`. -/
theorem hatHSq_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    hatHSq M k = ((elemRefinedSubcells M k : ℝ) * atomSpacing N) *
      (((elemRefinedSubcells M k + 1 : ℕ) : ℝ) * atomSpacing N) ^ 2 /
      (M.nodes k.succ - M.nodes k.castSucc) := by rfl

/-- Nonnegativity `0 ≤ hatHSq M k`. -/
theorem hatHSq_nonneg {N : ℕ} (M : QCMesh N) (k : Fin M.K) : 0 ≤ hatHSq M k := by
  rw [hatHSq_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (atomSpacing_nonneg N)) (sq_nonneg _))
    (sub_nonneg.mpr (M.strictMono (Fin.castSucc_lt_succ (i := k))).le)

/-- Discrete product second-difference identity (`APosteriori.tex`, line 1255) when `g` has
constant first discrete derivative `s` (i.e. `g'' = 0`). -/
theorem discreteSecondDeriv_mul_of_affine {m : ℕ} {ε₁ : Fin (m + 2) → ℝ} {ε₂ : Fin (m + 1) → ℝ}
    (hε₁ : ∀ e, ε₁ e ≠ 0) (hε₂ : ∀ j, ε₂ j = (ε₁ j.castSucc + ε₁ j.succ) / 2)
    (hε₂_ne : ∀ j, ε₂ j ≠ 0) (f g : Fin (m + 3) → ℝ) {s : ℝ}
    (hg : ∀ e : Fin (m + 2), discreteFirstDeriv ε₁ g e = s) (j : Fin (m + 1)) :
    discreteSecondDeriv ε₁ ε₂ (fun i ↦ f i * g i) j =
      discreteSecondDeriv ε₁ ε₂ f j * g j.castSucc.succ +
        (ε₁ j.castSucc / ε₂ j) * discreteFirstDeriv ε₁ f j.castSucc * s +
        (ε₁ j.succ / ε₂ j) * discreteFirstDeriv ε₁ f j.succ * s := by
  have hg0 := hg j.castSucc; have hg1 := hg j.succ
  rw [discreteFirstDeriv_apply] at hg0 hg1
  have hgv0 : g j.castSucc.castSucc = g j.castSucc.succ - ε₁ j.castSucc * s := by
    have h0 := congrArg (· * ε₁ j.castSucc) hg0
    rw [div_mul_cancel₀ _ (hε₁ _)] at h0; linarith
  have hgv2 : g j.succ.succ = g j.castSucc.succ + ε₁ j.succ * s := by
    have h1 := congrArg (· * ε₁ j.succ) hg1
    rw [show j.succ.castSucc = j.castSucc.succ from rfl, div_mul_cancel₀ _ (hε₁ _)] at h1; linarith
  simp only [discreteSecondDeriv_apply, discreteFirstDeriv_apply,
    show j.succ.castSucc = j.castSucc.succ from rfl]
  rw [hgv0, hgv2, hε₂ j]
  have hε₂_ne' : (ε₁ j.castSucc + ε₁ j.succ) / 2 ≠ 0 := hε₂ j ▸ hε₂_ne j
  field_simp [hε₁ j.castSucc, hε₁ j.succ, hε₂_ne']; ring

private def trapWeight {m : ℕ} (ε₁ : Fin (m + 1) → ℝ) (i : Fin (m + 2)) : ℝ :=
  (if h0 : 0 < i.val then ε₁ ⟨i.val - 1, by omega⟩ / 2 else 0) +
    (if h1 : i.val < m + 1 then ε₁ ⟨i.val, h1⟩ / 2 else 0)

private lemma trapWeight_nonneg {m : ℕ} {ε₁ : Fin (m + 1) → ℝ} (hε₁ : ∀ e, 0 ≤ ε₁ e)
    (i : Fin (m + 2)) : 0 ≤ trapWeight ε₁ i := by
  rw [trapWeight]; apply add_nonneg <;> split_ifs
  · exact div_nonneg (hε₁ _) zero_le_two
  · rfl
  · exact div_nonneg (hε₁ _) zero_le_two
  · rfl

private lemma sum_trapezoidal_eq_sum_trapWeight {m : ℕ} (ε₁ : Fin (m + 1) → ℝ)
    (d : Fin (m + 2) → ℝ) :
    (∑ e : Fin (m + 1), ε₁ e * (d e.castSucc + d e.succ) / 2) =
      ∑ i : Fin (m + 2), trapWeight ε₁ i * d i := by
  have hsplit : (∑ e : Fin (m + 1), ε₁ e * (d e.castSucc + d e.succ) / 2) =
      (∑ e : Fin (m + 1), (ε₁ e / 2) * d e.castSucc) +
        (∑ e : Fin (m + 1), (ε₁ e / 2) * d e.succ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let SL := Finset.univ.filter fun i : Fin (m + 2) ↦ i.val < m + 1
  have hL : (∑ e : Fin (m + 1), (ε₁ e / 2) * d e.castSucc) =
      ∑ i : Fin (m + 2), (if h1 : i.val < m + 1 then ε₁ ⟨i.val, h1⟩ / 2 else 0) * d i := by
    rw [← Finset.sum_subset (Finset.subset_univ SL) (fun i _ hi ↦ by
      have hni : ¬ i.val < m + 1 := fun hc ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      rw [dite_eq_right hni, zero_mul])]
    exact Finset.sum_bij (fun (e : Fin (m + 1)) _ ↦ e.castSucc)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, by ext; rfl⟩)
      fun e _ ↦ by
        rw [dite_eq_left (Fin.val_castSucc e ▸ e.isLt)]
        congr 2
  let SR := Finset.univ.filter fun i : Fin (m + 2) ↦ 0 < i.val
  have hR : (∑ e : Fin (m + 1), (ε₁ e / 2) * d e.succ) =
      ∑ i : Fin (m + 2), (if h0 : 0 < i.val then ε₁ ⟨i.val - 1, by omega⟩ / 2 else 0) * d i := by
    rw [← Finset.sum_subset (Finset.subset_univ SR) (fun i _ hi ↦ by
      have hni : ¬ 0 < i.val := fun hc ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      rw [dite_eq_right hni, zero_mul])]
    exact Finset.sum_bij (fun (e : Fin (m + 1)) _ ↦ e.succ)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.val_succ e ▸ Nat.succ_pos e.val⟩)
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun i hi ↦ ⟨⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩,
        Finset.mem_univ _, by ext; dsimp; have := (Finset.mem_filter.mp hi).2; omega⟩)
      fun e _ ↦ by
        rw [dite_eq_left (Fin.val_succ e ▸ Nat.succ_pos e.val)]
        congr 2
  rw [hsplit, hL, hR, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [trapWeight]; ring

private lemma refinedInterp_qcInterp_eq_self {N : ℕ} (M : QCMesh N) {v : ℝ → ℝ}
    (hv_per : Function.Periodic v 1) : refinedInterp M (qcInterp M v) = qcInterp M v := by
  ext x; let vh := qcInterp M v
  have hvh_per : Function.Periodic vh 1 := periodic_qcInterp M hv_per
  let m : ℤ := ⌊x - M.nodes 0⌋
  have hx_ico : x - (m : ℝ) ∈ Ico (M.nodes 0) (M.nodes 0 + 1) :=
    ⟨by linarith [Int.floor_le (x - M.nodes 0)], by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
  obtain ⟨e, he, -⟩ :=
    (isStrictIntervalSubdivision_refinedNodes M).isIntervalSubdivision.existsUnique_mem_Ico hx_ico
  obtain ⟨k, hk, -⟩ :=
    (isStrictIntervalSubdivision_qcNodeRefinedIdx M).isIntervalSubdivision.existsUnique_mem_Ico
      (⟨Fin.zero_le _, Fin.castSucc_lt_last e⟩ :
        (e.castSucc : Fin (refinedCount M + 1)) ∈ Ico 0 (Fin.last (refinedCount M)))
  have hk_lt : (e.succ : Fin (refinedCount M + 1)) ≤ qcNodeRefinedIdx M k.succ :=
    Fin.le_def.mpr (by simpa [Fin.val_succ] using Fin.lt_def.mp hk.2)
  have hlo : M.nodes k.castSucc ≤ refinedNodes M e.castSucc := by
    rw [← refinedNodes_qcNodeRefinedIdx]; exact (strictMono_refinedNodes M).monotone hk.1
  have hhi : refinedNodes M e.succ ≤ M.nodes k.succ := by
    rw [← refinedNodes_qcNodeRefinedIdx]; exact (strictMono_refinedNodes M).monotone hk_lt
  have hxm_k : x - (m : ℝ) ∈ Icc (M.nodes k.castSucc) (M.nodes k.succ) :=
    ⟨hlo.trans he.1, he.2.le.trans hhi⟩
  have hper_r := (periodic_refinedInterp M vh).int_mul m (x - (m : ℝ))
  have hper_h := hvh_per.int_mul m (x - (m : ℝ))
  simp only [mul_one, sub_add_cancel] at hper_r hper_h
  have he_0 : x - (m : ℝ) ∈ Icc (refinedNodes M e.castSucc + ((0 : ℤ) : ℝ))
      (refinedNodes M e.succ + ((0 : ℤ) : ℝ)) := by
    rw [Int.cast_zero, add_zero, add_zero]; exact ⟨he.1, he.2.le⟩
  change refinedInterp M vh x = vh x
  rw [hper_r, hper_h, refinedInterp_eq_endpointAffine_on_cell M hvh_per e 0 he_0,
    Int.cast_zero, add_zero, add_zero]
  change endpointAffineInterp (refinedNodes M e.castSucc) (refinedNodes M e.succ) vh (x - (m : ℝ)) =
    qcInterp M v (x - (m : ℝ))
  have ha0 : vh (refinedNodes M e.castSucc) =
      endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) v (refinedNodes M e.castSucc) :=
    qcInterp_eq_endpointAffine_on_cell M hv_per k
      ⟨hlo, (strictMono_refinedNodes M e.castSucc_lt_succ).le.trans hhi⟩
  have ha1 : vh (refinedNodes M e.succ) =
      endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) v (refinedNodes M e.succ) :=
    qcInterp_eq_endpointAffine_on_cell M hv_per k
      ⟨hlo.trans (strictMono_refinedNodes M e.castSucc_lt_succ).le, hhi⟩
  rw [qcInterp_eq_endpointAffine_on_cell M hv_per k hxm_k, endpointAffineInterp_apply, ha0, ha1,
    endpointAffineInterp_eq_add_endpointSlope_mul (M.nodes k.castSucc),
    endpointAffineInterp_eq_add_endpointSlope_mul (M.nodes k.castSucc),
    endpointAffineInterp_eq_add_endpointSlope_mul (M.nodes k.castSucc)]
  have hne := (sub_pos.mpr (strictMono_refinedNodes M e.castSucc_lt_succ)).ne'
  field_simp [hne]; ring

private lemma qcInterp_eq_endpointAffine_integral_sub {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g 1) (k : Fin M.K) :
    (∫ x in M.nodes k.castSucc..M.nodes k.succ, qcInterp M g x) =
      (M.nodes k.succ - M.nodes k.castSucc) *
        (g (M.nodes k.castSucc) + g (M.nodes k.succ)) / 2 := by
  have hlt := M.strictMono (Fin.castSucc_lt_succ (i := k))
  rw [← integral_endpointAffineInterp hlt.le g]
  exact intervalIntegral.integral_congr fun x hx ↦
    qcInterp_eq_endpointAffine_on_cell M hg_per k (uIcc_of_le hlt.le ▸ hx)

private lemma refinedInterp_integral_on_qcCell {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g 1) (k : Fin M.K) :
    (∫ x in M.nodes k.castSucc..M.nodes k.succ, refinedInterp M g x) =
      ∑ e : Fin (elemRefinedSubcells M k),
        refinedStep M (elemEdgeIdx M k e) *
          (g (refinedNodes M (elemNodeIdx M k e.castSucc)) +
            g (refinedNodes M (elemNodeIdx M k e.succ))) / 2 := by
  have hcont := continuous_refinedInterp M hg_per
  rw [← refinedNodes_qcNodeRefinedIdx M k.castSucc, ← refinedNodes_qcNodeRefinedIdx M k.succ,
    ← elemNodeIdx_zero, ← elemNodeIdx_last, integral_subdivision_fin_eq_sum
      (y := fun i ↦ refinedNodes M (elemNodeIdx M k i))
      (elemRefinedSubcells_pos M k) (fun _ ↦ hcont.intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hlt := strictMono_refinedNodes M (Fin.lt_def.mpr (by simp) :
    elemNodeIdx M k e.castSucc < elemNodeIdx M k e.succ)
  rw [refinedStep_elemEdgeIdx M k e, ← integral_endpointAffineInterp hlt.le g]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    have hx' : x ∈ Icc (refinedNodes M (elemEdgeIdx M k e).castSucc + ((0 : ℤ) : ℝ))
        (refinedNodes M (elemEdgeIdx M k e).succ + ((0 : ℤ) : ℝ)) := by
      rw [elemEdgeIdx_castSucc M k e, elemEdgeIdx_succ M k e, Int.cast_zero, add_zero, add_zero]
      exact uIcc_of_le hlt.le ▸ hx
    rw [refinedInterp_eq_endpointAffine_on_cell M hg_per (elemEdgeIdx M k e) 0 hx',
      Int.cast_zero, add_zero, add_zero, elemEdgeIdx_castSucc, elemEdgeIdx_succ]

private lemma elem_one_subcell_diff_zero {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg_per : Function.Periodic g 1) {k : Fin M.K} (h1 : elemRefinedSubcells M k = 1) :
    (∫ x in M.nodes k.castSucc..M.nodes k.succ, qcInterp M g x) -
      (∫ x in M.nodes k.castSucc..M.nodes k.succ, refinedInterp M g x) = 0 := by
  let e0 : Fin (elemRefinedSubcells M k) := ⟨0, elemRefinedSubcells_pos M k⟩
  have huniv : (Finset.univ : Finset (Fin (elemRefinedSubcells M k))) = {e0} := by
    ext e; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, e0]; omega
  have he0 : (elemEdgeIdx M k e0).castSucc = qcNodeRefinedIdx M k.castSucc := by
    ext; simp [e0]
  have he1 : (elemEdgeIdx M k e0).succ = qcNodeRefinedIdx M k.succ := by
    ext; simp only [elemEdgeIdx_val, Fin.val_succ, e0]
    have := qcNodeRefinedIdx_castSucc_add_subcells M k; omega
  rw [qcInterp_eq_endpointAffine_integral_sub M hg_per k,
    refinedInterp_integral_on_qcCell M hg_per k, huniv, Finset.sum_singleton, refinedStep_apply,
    ← elemEdgeIdx_castSucc, ← elemEdgeIdx_succ, he0, he1, refinedNodes_qcNodeRefinedIdx,
    refinedNodes_qcNodeRefinedIdx, sub_self]

private lemma elem_continuum_quadrature_bound {N : ℕ} (M : QCMesh N) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1) (k : Fin M.K) :
    |(∫ x in M.nodes k.castSucc..M.nodes k.succ,
          qcInterp M (fun x ↦ f x * qcInterp M v x) x) -
        (∫ x in M.nodes k.castSucc..M.nodes k.succ,
          refinedInterp M (fun x ↦ f x * qcInterp M v x) x)| ≤
      (1 / 4) * hatHSq M k *
        (Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) *
          Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (qcInterp M v (refinedNodes M j.succ)) ^ 2) +
         4 * Real.sqrt (∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M f e) ^ 2) *
          Real.sqrt (∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M (qcInterp M v) e) ^ 2)) := by
  let vh := qcInterp M v
  have hvh_per : Function.Periodic vh 1 := periodic_qcInterp M hv_per
  let g : ℝ → ℝ := fun x ↦ f x * vh x
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g, hf_per x, hvh_per x]
  have hε := atomSpacing_pos M.hN
  let mk := elemRefinedSubcells M k
  have hmk : 0 < mk := elemRefinedSubcells_pos M k
  rcases Nat.eq_or_lt_of_le hmk with h1 | hm2
  · rw [elem_one_subcell_diff_zero M hg_per h1.symm, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (hatHSq_nonneg M k))
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  · let mp := mk - 2
    have hcast_e : mp + 2 = mk := by dsimp only [mp]; omega
    have hcast_n : mp + 3 = mk + 1 := by dsimp only [mp]; omega
    have hm_sub : elemRefinedSubcells M k = mp + 2 := hcast_e.symm
    have hm_sub_val : (qcNodeRefinedIdx M k.castSucc).val + (mp + 2) =
        (qcNodeRefinedIdx M k.succ).val := by
      have := qcNodeRefinedIdx_castSucc_add_subcells M k; omega
    let ε₁ : Fin (mp + 2) → ℝ := fun e ↦ refinedStep M (elemEdgeIdx M k (e.cast hcast_e))
    let ε₂ : Fin (mp + 1) → ℝ := fun j ↦
      refinedDualStep M ⟨(qcNodeRefinedIdx M k.castSucc).val + j.val, by
        have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩
    let g_loc : Fin (mp + 3) → ℝ := fun i ↦
      g (refinedNodes M (elemNodeIdx M k (i.cast hcast_n)))
    let f_loc : Fin (mp + 3) → ℝ := fun i ↦
      f (refinedNodes M (elemNodeIdx M k (i.cast hcast_n)))
    let vh_loc : Fin (mp + 3) → ℝ := fun i ↦
      vh (refinedNodes M (elemNodeIdx M k (i.cast hcast_n)))
    have hε₁_pos : ∀ e : Fin (mp + 2), 0 < ε₁ e := fun e ↦ refinedStep_pos M _
    have hε₂_pos : ∀ j : Fin (mp + 1), 0 < ε₂ j := fun j ↦ refinedDualStep_pos M _
    have hε₁_le : ∀ e : Fin (mp + 2), ε₁ e ≤ atomSpacing N :=
      fun e ↦ refinedStep_le_atomSpacing M _
    let ε₀ : Fin (mp + 3) → ℝ := trapWeight ε₁
    have hε₀_nn : ∀ i : Fin (mp + 3), 0 ≤ ε₀ i := trapWeight_nonneg fun e ↦ (hε₁_pos e).le
    have hε₀_le : ∀ i ∈ interiorNodes (mp + 2), ε₀ i ≤ atomSpacing N := fun i hi ↦ by
      rw [mem_interiorNodes_iff] at hi
      simp only [ε₀, trapWeight, dite_eq_left hi.1, dite_eq_left hi.2]
      linarith [hε₁_le ⟨i.val - 1, by omega⟩, hε₁_le ⟨i.val, hi.2⟩]
    have hε₁_sum : (∑ e : Fin (mp + 2), ε₁ e) = M.nodes k.succ - M.nodes k.castSucc := by
      let y_loc : Fin (mp + 3) → ℝ := fun i ↦ refinedNodes M (elemNodeIdx M k (i.cast hcast_n))
      have htel := sum_sub_apply_of_endpoints (fun x : ℝ ↦ x) (s := y_loc)
        (a := M.nodes k.castSucc) (b := M.nodes k.succ)
        (by dsimp only [y_loc]; rw [show (0 : Fin (mp + 3)).cast hcast_n = 0 from rfl,
              elemNodeIdx_zero, refinedNodes_qcNodeRefinedIdx])
        (by dsimp only [y_loc]; rw [show (Fin.last (mp + 2)).cast hcast_n = Fin.last mk from
              Fin.ext (by simp), elemNodeIdx_last, refinedNodes_qcNodeRefinedIdx])
      exact (Finset.sum_congr rfl fun e _ ↦ refinedStep_elemEdgeIdx M k (e.cast hcast_e)).trans htel
    have hG_eq : ∀ i : Fin (mp + 3),
        endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g
          (refinedNodes M (elemNodeIdx M k (i.cast hcast_n))) =
        discreteAffineInterp ε₁ g_loc i := fun i ↦ by
      have hi_sum : (∑ e ∈ Finset.univ.filter (fun e : Fin (mp + 2) ↦ e.val < i.val), ε₁ e) =
          refinedNodes M (elemNodeIdx M k (i.cast hcast_n)) - M.nodes k.castSucc := by
        let G : ℕ → ℝ := fun r ↦ if hr : r < mp + 3 then
          refinedNodes M (elemNodeIdx M k ⟨r, by omega⟩) else 0
        have hG : ∀ r (hr : r < mp + 3), G r = refinedNodes M (elemNodeIdx M k ⟨r, by omega⟩) :=
          fun r hr ↦ dite_eq_left hr
        have hbij : (∑ e ∈ Finset.univ.filter (fun e : Fin (mp + 2) ↦ e.val < i.val), ε₁ e) =
            ∑ r ∈ Finset.range i.val, (G (r + 1) - G r) :=
          Finset.sum_bij (fun e _ ↦ e.val)
            (fun e he ↦ Finset.mem_range.mpr (Finset.mem_filter.mp he).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; have := i.isLt; omega⟩,
              by simp [Finset.mem_range.mp hr], rfl⟩)
            fun e he ↦ by
              have hlt := (Finset.mem_filter.mp he).2; have hi_lt := i.isLt
              rw [hG (e.val + 1) (by omega), hG e.val (by omega)]
              exact refinedStep_elemEdgeIdx M k (e.cast hcast_e)
        rw [hbij, Finset.sum_range_sub G i.val, hG i.val i.isLt, hG 0 (Nat.zero_lt_succ _),
          show (⟨0, by omega⟩ : Fin (mk + 1)) = 0 from rfl, elemNodeIdx_zero,
          refinedNodes_qcNodeRefinedIdx, show (⟨i.val, _⟩ : Fin (mk + 1)) = i.cast hcast_n from rfl]
      rw [endpointAffineInterp_apply, discreteAffineInterp_apply, hε₁_sum, hi_sum,
        (show g_loc 0 = g (M.nodes k.castSucc) by
          dsimp only [g_loc]
          rw [show (0 : Fin (mp + 3)).cast hcast_n = 0 from rfl,
            elemNodeIdx_zero, refinedNodes_qcNodeRefinedIdx]),
        (show g_loc (Fin.last (mp + 2)) = g (M.nodes k.succ) by
          dsimp only [g_loc]
          rw [show (Fin.last (mp + 2)).cast hcast_n = Fin.last mk from Fin.ext (by simp),
            elemNodeIdx_last, refinedNodes_qcNodeRefinedIdx])]
    have hqc_sum : (∫ x in M.nodes k.castSucc..M.nodes k.succ, qcInterp M g x) =
        ∑ i : Fin (mp + 3), ε₀ i * discreteAffineInterp ε₁ g_loc i := by
      have hcell : ∀ e : Fin (mp + 2), ε₁ e *
          (endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g
            (refinedNodes M (elemNodeIdx M k (e.castSucc.cast hcast_n))) +
           endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g
            (refinedNodes M (elemNodeIdx M k (e.succ.cast hcast_n)))) / 2 =
          ∫ x in refinedNodes M (elemNodeIdx M k (e.castSucc.cast hcast_n))..
            refinedNodes M (elemNodeIdx M k (e.succ.cast hcast_n)),
            endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g x := fun e ↦ by
        have hlt_n : elemNodeIdx M k (e.castSucc.cast hcast_n) <
            elemNodeIdx M k (e.succ.cast hcast_n) := Fin.lt_def.mpr (by simp)
        have hcast0 : (elemEdgeIdx M k (e.cast hcast_e)).castSucc =
            elemNodeIdx M k (e.castSucc.cast hcast_n) := elemEdgeIdx_castSucc M k (e.cast hcast_e)
        have hcast1 : (elemEdgeIdx M k (e.cast hcast_e)).succ =
            elemNodeIdx M k (e.succ.cast hcast_n) := elemEdgeIdx_succ M k (e.cast hcast_e)
        dsimp only [ε₁]
        rw [refinedStep_apply, hcast0, hcast1,
          ← integral_endpointAffineInterp (strictMono_refinedNodes M hlt_n).le
            (endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g)]
        exact intervalIntegral.integral_congr fun x _ ↦ by
          have hba : refinedNodes M (elemNodeIdx M k (e.succ.cast hcast_n)) -
              refinedNodes M (elemNodeIdx M k (e.castSucc.cast hcast_n)) ≠ 0 :=
            (sub_pos.mpr (strictMono_refinedNodes M hlt_n)).ne'
          have hdc : M.nodes k.succ - M.nodes k.castSucc ≠ 0 :=
            (sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := k)))).ne'
          simp only [endpointAffineInterp_apply]; field_simp [hba, hdc]; ring
      let yn : Fin (mp + 3) → ℝ := fun i ↦ refinedNodes M (elemNodeIdx M k (i.cast hcast_n))
      have hdiv := integral_subdivision_fin_eq_sum (by omega : 0 < mp + 2) (y := yn)
        (f := endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g)
        (fun _ ↦ (continuous_endpointAffineInterp _ _ g).intervalIntegrable _ _)
      have h0 : yn 0 = M.nodes k.castSucc := by
        dsimp only [yn]; rw [show (0 : Fin (mp + 3)).cast hcast_n = 0 from rfl,
          elemNodeIdx_zero, refinedNodes_qcNodeRefinedIdx]
      have hl : yn (Fin.last (mp + 2)) = M.nodes k.succ := by
        dsimp only [yn]; rw [show (Fin.last (mp + 2)).cast hcast_n = Fin.last mk from
          Fin.ext (by simp), elemNodeIdx_last, refinedNodes_qcNodeRefinedIdx]
      rw [qcInterp_eq_endpointAffine_integral_sub M hg_per k,
        ← integral_endpointAffineInterp (M.strictMono (Fin.castSucc_lt_succ (i := k))).le g]
      rw [h0, hl] at hdiv
      rw [hdiv, (show (∑ e : Fin (mp + 2), ∫ x in yn e.castSucc..yn e.succ,
          endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) g x) =
          ∑ e : Fin (mp + 2), ε₁ e * (discreteAffineInterp ε₁ g_loc e.castSucc +
            discreteAffineInterp ε₁ g_loc e.succ) / 2 from
        Finset.sum_congr rfl fun e _ ↦ by rw [← hcell e, hG_eq, hG_eq])]
      exact sum_trapezoidal_eq_sum_trapWeight ε₁ (discreteAffineInterp ε₁ g_loc)
    have href_sum : (∫ x in M.nodes k.castSucc..M.nodes k.succ, refinedInterp M g x) =
        ∑ i : Fin (mp + 3), ε₀ i * g_loc i := by
      rw [refinedInterp_integral_on_qcCell M hg_per k, ← sum_trapezoidal_eq_sum_trapWeight ε₁ g_loc]
      exact Finset.sum_bij (fun (e : Fin mk) _ ↦ e.cast hcast_e.symm)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
        (fun e _ ↦ ⟨e.cast hcast_e, Finset.mem_univ _, by ext; rfl⟩)
        fun e _ ↦ by
          dsimp only [ε₁, g_loc]
          rw [show (e.cast hcast_e.symm).cast hcast_e = e from by ext; rfl,
            show (e.cast hcast_e.symm).castSucc.cast hcast_n = e.castSucc from by ext; rfl,
            show (e.cast hcast_e.symm).succ.cast hcast_n = e.succ from by ext; simp]
    have htrap := boundOnIntErr_trapezoidal_l1 hε₀_nn hε₁_pos hε₂_pos hε.le hε₀_le hε₁_le g_loc
    have hcoeff_eq : (1 / 4 : ℝ) * (((mp + 2 : ℝ) * atomSpacing N) *
        (((mp + 3 : ℝ) * atomSpacing N) ^ 2) / ∑ e : Fin (mp + 2), ε₁ e) =
        (1 / 4) * hatHSq M k := by
      rw [hε₁_sum, hatHSq_def,
        show (mp + 2 : ℝ) = (mk : ℝ) by exact_mod_cast hcast_e,
        show (mp + 3 : ℝ) = ((mk + 1 : ℕ) : ℝ) by exact_mod_cast hcast_n]
    have h_vh_const : ∀ e : Fin (mp + 2),
        discreteFirstDeriv ε₁ vh_loc e =
          endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v := fun e ↦ by
      have he0 := elemNodeIdx_mem_Icc M k (e.castSucc.cast hcast_n)
      have he1 := elemNodeIdx_mem_Icc M k (e.succ.cast hcast_n)
      simp only [discreteFirstDeriv_apply, vh_loc, vh,
        qcInterp_eq_endpointAffine_on_cell M hv_per k he0,
        qcInterp_eq_endpointAffine_on_cell M hv_per k he1,
        endpointAffineInterp_eq_add_endpointSlope_mul]
      have hstep := refinedStep_elemEdgeIdx M k (e.cast hcast_e)
      have hnum : (v (M.nodes k.castSucc) + endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v *
          (refinedNodes M (elemNodeIdx M k (e.succ.cast hcast_n)) - M.nodes k.castSucc)) -
          (v (M.nodes k.castSucc) + endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v *
          (refinedNodes M (elemNodeIdx M k (e.castSucc.cast hcast_n)) - M.nodes k.castSucc)) =
          endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v * ε₁ e := by
        dsimp only [ε₁]; rw [hstep]
        rw [show elemNodeIdx M k (e.castSucc.cast hcast_n) =
              elemNodeIdx M k (e.cast hcast_e).castSucc from rfl,
            show elemNodeIdx M k (e.succ.cast hcast_n) =
              elemNodeIdx M k (e.cast hcast_e).succ from rfl]; ring
      rw [hnum, mul_div_cancel_right₀ _ (hε₁_pos e).ne']
    have hε₂_avg : ∀ j : Fin (mp + 1), ε₂ j = (ε₁ j.castSucc + ε₁ j.succ) / 2 := fun j ↦ by
      have hj_eq : (⟨(qcNodeRefinedIdx M k.castSucc).val + j.val, by
          have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩ :
          Fin (refinedCount M)) = elemEdgeIdx M k (j.castSucc.cast hcast_e) := by
        ext; simp
      have hj_next : refinedNextEdge M (elemEdgeIdx M k (j.castSucc.cast hcast_e)) =
          elemEdgeIdx M k (j.succ.cast hcast_e) := by
        rw [refinedNextEdge_def, dite_eq_left (by
          have := (qcNodeRefinedIdx M k.succ).isLt; simp; omega)]
        ext; simp; omega
      simp only [ε₂]; rw [hj_eq, refinedDualStep_eq_avg_refinedStep, hj_next]
    have hg_prod : ∀ j : Fin (mp + 1), discreteSecondDeriv ε₁ ε₂ g_loc j =
        discreteSecondDeriv ε₁ ε₂ f_loc j * vh_loc j.castSucc.succ +
          (ε₁ j.castSucc / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.castSucc *
            endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v +
          (ε₁ j.succ / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.succ *
            endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v := fun j ↦
      discreteSecondDeriv_mul_of_affine (fun e ↦ (hε₁_pos e).ne') hε₂_avg
        (fun i ↦ (hε₂_pos i).ne') f_loc vh_loc h_vh_const j
    have hl1_le : discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ g_loc) ≤
        Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) *
          Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2) +
         4 * Real.sqrt (∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M f e) ^ 2) *
          Real.sqrt (∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M vh e) ^ 2) := by
      rw [discreteLpNorm1_apply]
      have hpt : ∀ j : Fin (mp + 1), ε₂ j * |discreteSecondDeriv ε₁ ε₂ g_loc j| ≤
          ε₂ j * |discreteSecondDeriv ε₁ ε₂ f_loc j| * |vh_loc j.castSucc.succ| +
            2 * (ε₁ j.castSucc * |discreteFirstDeriv ε₁ f_loc j.castSucc| *
              |discreteFirstDeriv ε₁ vh_loc j.castSucc| +
              ε₁ j.succ * |discreteFirstDeriv ε₁ f_loc j.succ| *
                |discreteFirstDeriv ε₁ vh_loc j.succ|) := fun j ↦ by
        have hvc0 : endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v =
            discreteFirstDeriv ε₁ vh_loc j.castSucc := (h_vh_const j.castSucc).symm
        have hvc1 : discreteFirstDeriv ε₁ vh_loc j.castSucc =
            discreteFirstDeriv ε₁ vh_loc j.succ :=
          (h_vh_const j.castSucc).trans (h_vh_const j.succ).symm
        rw [hg_prod j, hvc0]
        have h1 := abs_add_le (discreteSecondDeriv ε₁ ε₂ f_loc j * vh_loc j.castSucc.succ +
            (ε₁ j.castSucc / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.castSucc *
              discreteFirstDeriv ε₁ vh_loc j.castSucc)
          ((ε₁ j.succ / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.succ *
            discreteFirstDeriv ε₁ vh_loc j.castSucc)
        have h2 := abs_add_le (discreteSecondDeriv ε₁ ε₂ f_loc j * vh_loc j.castSucc.succ)
          ((ε₁ j.castSucc / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.castSucc *
            discreteFirstDeriv ε₁ vh_loc j.castSucc)
        have hle2_0 : ε₁ j.castSucc / ε₂ j ≤ 2 := by
          rw [div_le_iff₀ (hε₂_pos j), hε₂_avg j]; linarith [hε₁_pos j.succ]
        have hle2_1 : ε₁ j.succ / ε₂ j ≤ 2 := by
          rw [div_le_iff₀ (hε₂_pos j), hε₂_avg j]; linarith [hε₁_pos j.castSucc]
        have hle_a : ε₂ j * |(ε₁ j.castSucc / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.castSucc *
            discreteFirstDeriv ε₁ vh_loc j.castSucc| ≤
            2 * (ε₁ j.castSucc * |discreteFirstDeriv ε₁ f_loc j.castSucc| *
              |discreteFirstDeriv ε₁ vh_loc j.castSucc|) := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos (hε₁_pos _) (hε₂_pos _)),
            show ε₂ j * (ε₁ j.castSucc / ε₂ j * |discreteFirstDeriv ε₁ f_loc j.castSucc| *
              |discreteFirstDeriv ε₁ vh_loc j.castSucc|) =
              (ε₁ j.castSucc * |discreteFirstDeriv ε₁ f_loc j.castSucc| *
                |discreteFirstDeriv ε₁ vh_loc j.castSucc|) * (ε₂ j / ε₂ j) by ring,
            div_self (hε₂_pos j).ne', mul_one]
          linarith [mul_nonneg (hε₁_pos j.castSucc).le
            (mul_nonneg (abs_nonneg (discreteFirstDeriv ε₁ f_loc j.castSucc))
              (abs_nonneg (discreteFirstDeriv ε₁ vh_loc j.castSucc)))]
        have hle_b : ε₂ j * |(ε₁ j.succ / ε₂ j) * discreteFirstDeriv ε₁ f_loc j.succ *
            discreteFirstDeriv ε₁ vh_loc j.castSucc| ≤
            2 * (ε₁ j.succ * |discreteFirstDeriv ε₁ f_loc j.succ| *
              |discreteFirstDeriv ε₁ vh_loc j.succ|) := by
          rw [hvc1, abs_mul, abs_mul, abs_of_pos (div_pos (hε₁_pos _) (hε₂_pos _)),
            show ε₂ j * (ε₁ j.succ / ε₂ j * |discreteFirstDeriv ε₁ f_loc j.succ| *
              |discreteFirstDeriv ε₁ vh_loc j.succ|) =
              (ε₁ j.succ * |discreteFirstDeriv ε₁ f_loc j.succ| *
                |discreteFirstDeriv ε₁ vh_loc j.succ|) * (ε₂ j / ε₂ j) by ring,
            div_self (hε₂_pos j).ne', mul_one]
          linarith [mul_nonneg (hε₁_pos j.succ).le
            (mul_nonneg (abs_nonneg (discreteFirstDeriv ε₁ f_loc j.succ))
              (abs_nonneg (discreteFirstDeriv ε₁ vh_loc j.succ)))]
        nlinarith [abs_mul (discreteSecondDeriv ε₁ ε₂ f_loc j) (vh_loc j.castSucc.succ),
          hε₂_pos j, hle_a, hle_b]
      have hsum_pt : (∑ j : Fin (mp + 1), ε₂ j * |discreteSecondDeriv ε₁ ε₂ g_loc j|) ≤
          (∑ j : Fin (mp + 1), ε₂ j * |discreteSecondDeriv ε₁ ε₂ f_loc j| *
              |vh_loc j.castSucc.succ|) +
            4 * ∑ e : Fin (mp + 2), ε₁ e * |discreteFirstDeriv ε₁ f_loc e| *
              |discreteFirstDeriv ε₁ vh_loc e| := by
        refine (Finset.sum_le_sum fun j _ ↦ hpt j).trans ?_
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        let T : Fin (mp + 2) → ℝ := fun e ↦
          ε₁ e * |discreteFirstDeriv ε₁ f_loc e| * |discreteFirstDeriv ε₁ vh_loc e|
        have hT : ∀ e, 0 ≤ T e := fun e ↦
          mul_nonneg (mul_nonneg (hε₁_pos e).le (abs_nonneg _)) (abs_nonneg _)
        have hl1 : (∑ j : Fin (mp + 1), T j.castSucc) ≤ ∑ e : Fin (mp + 2), T e := by
          rw [← Finset.sum_image (Fin.castSucc_injective (mp + 1)).injOn]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hT e
        have hr1 : (∑ j : Fin (mp + 1), T j.succ) ≤ ∑ e : Fin (mp + 2), T e := by
          rw [← Finset.sum_image (Fin.succ_injective (mp + 1)).injOn]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hT e
        have he_sum : 2 * ∑ j : Fin (mp + 1), (T j.castSucc + T j.succ) ≤
            4 * ∑ e : Fin (mp + 2), T e := by rw [Finset.sum_add_distrib]; linarith
        dsimp only [T] at he_sum; linarith
      have hcs1 := sum_weighted_abs_mul_le (Finset.univ : Finset (Fin (mp + 1)))
        (fun j _ ↦ (hε₂_pos j).le) (discreteSecondDeriv ε₁ ε₂ f_loc)
        (fun j ↦ vh_loc j.castSucc.succ)
      have hcs2 := sum_weighted_abs_mul_le (Finset.univ : Finset (Fin (mp + 2)))
        (fun e _ ↦ (hε₁_pos e).le) (discreteFirstDeriv ε₁ f_loc) (discreteFirstDeriv ε₁ vh_loc)
      have hbij2 : ∀ (F : Fin (refinedCount M) → ℝ) (G : Fin (mp + 1) → ℝ),
          (∀ j : Fin (mp + 1), G j = F ⟨(qcNodeRefinedIdx M k.castSucc).val + j.val, by
            have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩) →
          (∑ j : Fin (mp + 1), G j) = ∑ j ∈ elemInteriorRefinedNodes M k, F j := fun F G hG ↦
        Finset.sum_bij (fun (j : Fin (mp + 1)) _ ↦ ⟨(qcNodeRefinedIdx M k.castSucc).val + j.val,
            by have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩)
          (fun j _ ↦ mem_elemInteriorRefinedNodes_iff.mpr ⟨by simp, by simp; omega⟩)
          (fun _ _ _ _ h ↦ by ext; have := congrArg Fin.val h; dsimp only at this; omega)
          (fun j hj ↦ by
            rw [mem_elemInteriorRefinedNodes_iff] at hj
            exact ⟨⟨j.val - (qcNodeRefinedIdx M k.castSucc).val, by
              simp only [Fin.val_succ] at hj; omega⟩,
              Finset.mem_univ _, by ext; simp only [Fin.val_succ] at hj ⊢; omega⟩)
          fun j _ ↦ hG j
      have hmap2_f := hbij2 (fun j ↦ refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2)
        (fun j ↦ ε₂ j * (discreteSecondDeriv ε₁ ε₂ f_loc j) ^ 2) fun j ↦ by
          let rj : Fin (refinedCount M) :=
            ⟨(qcNodeRefinedIdx M k.castSucc).val + j.val, by
              have := (qcNodeRefinedIdx M k.succ).isLt; omega⟩
          have hj0 : elemEdgeIdx M k (j.castSucc.cast hcast_e) = rj := by
            ext; simp [rj]
          have hj1 : elemEdgeIdx M k (j.succ.cast hcast_e) = refinedNextEdge M rj := by
            rw [refinedNextEdge_def, dite_eq_left (by
              have := (qcNodeRefinedIdx M k.succ).isLt; dsimp only [rj]; omega)]
            ext; simp [rj]; omega
          have hd2 : discreteSecondDeriv ε₁ ε₂ f_loc j = refinedSecondDeriv M f rj := by
            simp only [discreteSecondDeriv_apply, discreteFirstDeriv_apply,
              refinedSecondDeriv_apply, refinedFirstDeriv_apply, endpointSlope_apply, f_loc]
            have hc1 : elemNodeIdx M k (j.castSucc.castSucc.cast hcast_n) = rj.castSucc :=
              hj0 ▸ (elemEdgeIdx_castSucc M k (j.castSucc.cast hcast_e)).symm
            have hc2 : elemNodeIdx M k (j.castSucc.succ.cast hcast_n) = rj.succ :=
              hj0 ▸ (elemEdgeIdx_succ M k (j.castSucc.cast hcast_e)).symm
            have hc3 : elemNodeIdx M k (j.succ.castSucc.cast hcast_n) =
                (refinedNextEdge M rj).castSucc :=
              hj1 ▸ (elemEdgeIdx_castSucc M k (j.succ.cast hcast_e)).symm
            have hc4 : elemNodeIdx M k (j.succ.succ.cast hcast_n) =
                (refinedNextEdge M rj).succ :=
              hj1 ▸ (elemEdgeIdx_succ M k (j.succ.cast hcast_e)).symm
            rw [show ε₁ j.castSucc = refinedStep M rj by dsimp only [ε₁]; rw [hj0],
              show ε₁ j.succ = refinedStep M (refinedNextEdge M rj) by dsimp only [ε₁]; rw [hj1],
              hc1, hc2, hc3, hc4, refinedStep_apply, refinedStep_apply]
          rw [hd2]
      have hmap2_v := hbij2 (fun j ↦ refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2)
        (fun j ↦ ε₂ j * (vh_loc j.castSucc.succ) ^ 2) fun j ↦ by
          simp only [ε₂, vh_loc]
          exact congrArg (fun p ↦ refinedDualStep M _ * (vh (refinedNodes M p)) ^ 2)
            (Fin.ext (by simp; omega))
      have hmap1 : ∀ (q : ℝ → ℝ),
          (∑ e : Fin (mp + 2), ε₁ e * (discreteFirstDeriv ε₁
            (fun i ↦ q (refinedNodes M (elemNodeIdx M k (i.cast hcast_n)))) e) ^ 2) =
          ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M q e) ^ 2 := fun q ↦
        Finset.sum_bij (fun (e : Fin (mp + 2)) _ ↦ elemEdgeIdx M k (e.cast hcast_e))
          (fun e _ ↦ mem_elemRefinedEdges_iff.mpr ⟨by simp, by simp; omega⟩)
          (fun _ _ _ _ h ↦ by ext; have := congrArg Fin.val h; simp at this; omega)
          (fun e he ↦ by
            rw [mem_elemRefinedEdges_iff] at he
            exact ⟨⟨e.val - (qcNodeRefinedIdx M k.castSucc).val, by omega⟩, Finset.mem_univ _,
              by ext; simp; omega⟩)
          fun e _ ↦ by
            simp only [ε₁, discreteFirstDeriv_apply, refinedFirstDeriv_apply, endpointSlope_apply,
              refinedStep_apply]
            rw [show elemNodeIdx M k (e.castSucc.cast hcast_n) =
                  (elemEdgeIdx M k (e.cast hcast_e)).castSucc from
                (congrArg (elemNodeIdx M k) (Fin.ext rfl)).trans
                  (elemEdgeIdx_castSucc M k (e.cast hcast_e)).symm,
              show elemNodeIdx M k (e.succ.cast hcast_n) =
                  (elemEdgeIdx M k (e.cast hcast_e)).succ from
                (congrArg (elemNodeIdx M k) (Fin.ext (by simp))).trans
                  (elemEdgeIdx_succ M k (e.cast hcast_e)).symm]
      rw [hmap2_f, hmap2_v] at hcs1
      rw [show (∑ e : Fin (mp + 2), ε₁ e * (discreteFirstDeriv ε₁ f_loc e) ^ 2) =
          ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2 from hmap1 f,
        show (∑ e : Fin (mp + 2), ε₁ e * (discreteFirstDeriv ε₁ vh_loc e) ^ 2) =
          ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M vh e) ^ 2
          from hmap1 vh] at hcs2
      linarith
    rw [hqc_sum, href_sum, ← abs_neg, neg_sub]
    have hsub_eq : (∑ i : Fin (mp + 3), ε₀ i * g_loc i) -
        ∑ i : Fin (mp + 3), ε₀ i * discreteAffineInterp ε₁ g_loc i =
        ∑ i : Fin (mp + 3), ε₀ i * (g_loc i - discreteAffineInterp ε₁ g_loc i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub_eq]
    calc |∑ i : Fin (mp + 3), ε₀ i * (g_loc i - discreteAffineInterp ε₁ g_loc i)|
        ≤ (1 / 4) * (((mp + 2 : ℝ) * atomSpacing N * ((mp + 3 : ℝ) * atomSpacing N) ^ 2) /
            ∑ e : Fin (mp + 2), ε₁ e) *
            discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ g_loc) := by
          have htrap' := htrap
          rw [show ((mp + 1 : ℕ) : ℝ) + 1 = (mp + 2 : ℝ) by push_cast; ring,
            show ((mp + 1 : ℕ) : ℝ) + 2 = (mp + 3 : ℝ) by push_cast; ring] at htrap'
          exact htrap'
      _ = (1 / 4) * hatHSq M k * discreteLpNorm1 ε₂ (discreteSecondDeriv ε₁ ε₂ g_loc) := by
          rw [show (1 / 4 : ℝ) * (((mp + 2 : ℝ) * atomSpacing N *
              ((mp + 3 : ℝ) * atomSpacing N) ^ 2) / ∑ e : Fin (mp + 2), ε₁ e) =
              (1 / 4) * hatHSq M k by simpa [mul_assoc] using hcoeff_eq]
      _ ≤ (1 / 4) * hatHSq M k * _ := mul_le_mul_of_nonneg_left hl1_le
          (mul_nonneg (by norm_num) (hatHSq_nonneg M k))

/-- **Lemma 4 (`APosteriori.tex`, line 1202)**:
`|\langle f, v_h\rangle_h - \langle f, v_h\rangle_r| ≤`
`((1/8) * ((n ε)^4 ∑_{k ∈ K_c} \hat{h}_k^4 ‖f''‖²_{D²_k})^{1/2}`
`+ (∑_{k ∈ K_c} \hat{h}_k^4 ‖f'‖²_{D¹_k})^{1/2}) ‖v'‖_{ℓ²_ε}`. -/
theorem abs_qcExtPairing_sub_refinedPairing_le {N : ℕ} (M : QCMesh N) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1)
    (hv_p1 : atomInterp N v = v) (hv_h_mean : (∫ x in (0 : ℝ)..1, qcInterp M v x) = 0) :
    |qcExtPairing M f (qcInterp M v) - refinedPairing M f (qcInterp M v)| ≤
      ((1 / 8) * Real.sqrt (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
          ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
            ∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
        Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
          ∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M f e) ^ 2)) *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
  have hN := M.hN; have hε := atomSpacing_pos hN; have hn := refinedCount_pos M
  let vh := qcInterp M v
  have hvh_per : Function.Periodic vh 1 := periodic_qcInterp M hv_per
  let g : ℝ → ℝ := fun x ↦ f x * vh x
  have hg_per : Function.Periodic g 1 := fun x ↦ by simp [g, hf_per x, hvh_per x]
  have hqc_c := (isH1Periodic_qcInterp M hg_per).continuous
  have href_c := continuous_refinedInterp M hg_per
  rw [qcExtPairing_def, refinedPairing_def,
    integral_period_eq_sum_qcCells M (periodic_qcInterp M hg_per)
      (fun _ ↦ hqc_c.intervalIntegrable _ _),
    integral_period_eq_sum_qcCells M (periodic_refinedInterp M g)
      (fun _ ↦ href_c.intervalIntegrable _ _),
    ← Finset.sum_sub_distrib]
  have hvh_deriv_bound := sum_refined_qcInterp_deriv_sq_le M hv_per hv_p1
  have hvh_l2 : Real.sqrt (∑ j : Fin (refinedCount M),
      refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2) ≤
      (1 / 2) * ((refinedCount M : ℝ) * atomSpacing N) ^ 2 *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
    let mp := refinedCount M - 1
    have hcast_r : mp + 1 = refinedCount M := Nat.sub_add_cancel hn
    let g_p : Fin (mp + 1) → ℝ := fun i ↦ vh (refinedNodes M (i.cast hcast_r).succ)
    let ε₀p : Fin (mp + 1) → ℝ := fun i ↦ refinedDualStep M (i.cast hcast_r)
    let ε₁p : Fin mp → ℝ := fun e ↦ refinedStep M ⟨e.val + 1, by omega⟩
    have hε₀p_pos : ∀ i, 0 < ε₀p i := fun i ↦ refinedDualStep_pos M _
    have hε₁p_pos : ∀ e, 0 < ε₁p e := fun e ↦ refinedStep_pos M _
    have hsum_one : (∑ i : Fin (mp + 1), ε₀p i) = 1 := by
      have h1 : (∑ j : Fin (refinedCount M), refinedDualStep M j * (1 : ℝ)) =
          ∫ x in (0 : ℝ)..1, refinedInterp M (fun _ ↦ 1) x :=
        (integral_refinedInterp_eq_nodal_sum M (g := fun _ ↦ 1) (fun _ ↦ rfl)).symm
      have hr1 : refinedInterp M (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := funext fun x ↦ by
        rw [refinedInterp_def, periodicP1ShiftInterp_apply]; simp [endpointAffineInterp_apply]
      rw [hr1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
      exact (Finset.sum_bij (fun (i : Fin (mp + 1)) _ ↦ (i.cast hcast_r : Fin (refinedCount M)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
        (fun j _ ↦ ⟨j.cast hcast_r.symm, Finset.mem_univ _, by ext; rfl⟩)
        fun _ _ ↦ by simp [ε₀p]).trans h1
    have hmean : ∑ i : Fin (mp + 1), ε₀p i * g_p i = 0 := by
      have h := integral_refinedInterp_eq_nodal_sum M hvh_per
      rw [refinedInterp_qcInterp_eq_self M hv_per, hv_h_mean] at h
      exact (Finset.sum_bij (fun (i : Fin (mp + 1)) _ ↦ (i.cast hcast_r : Fin (refinedCount M)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ by ext; simpa using congrArg Fin.val h')
        (fun j _ ↦ ⟨j.cast hcast_r.symm, Finset.mem_univ _, by ext; rfl⟩)
        fun _ _ ↦ rfl).trans h.symm
    have hpoinc := discretePoincare_l2 hε₀p_pos hε₁p_pos hmean
    have hmax_le : max (finMax ε₀p) (finMax ε₁p) ≤ atomSpacing N :=
      max_le (finMax_le_iff.mpr ⟨hε.le, fun i ↦ refinedDualStep_le_atomSpacing M _⟩)
        (finMax_le_iff.mpr ⟨hε.le, fun e ↦ refinedStep_le_atomSpacing M _⟩)
    have hderiv_le : discreteLpNorm2 ε₁p (discreteFirstDeriv ε₁p g_p) ≤
        atomL2Norm N (atomStrain N (atomVec N v)) := by
      rw [discreteLpNorm2_apply, atomL2Norm_def]
      refine Real.sqrt_le_sqrt (le_trans ?_ hvh_deriv_bound)
      have hcell_eq : ∀ e : Fin mp, ε₁p e * (discreteFirstDeriv ε₁p g_p e) ^ 2 =
          refinedStep M ⟨e.val + 1, by omega⟩ *
            (refinedFirstDeriv M vh ⟨e.val + 1, by omega⟩) ^ 2 := fun e ↦ by
        simp only [ε₁p, discreteFirstDeriv_apply, refinedFirstDeriv_apply, endpointSlope_apply,
          refinedStep_apply, g_p]
        rw [show (e.castSucc.cast hcast_r).succ =
              (⟨e.val + 1, by omega⟩ : Fin (refinedCount M)).castSucc by ext; simp,
          show (e.succ.cast hcast_r).succ =
              (⟨e.val + 1, by omega⟩ : Fin (refinedCount M)).succ by ext; simp]
      simp_rw [hcell_eq]
      let f_idx : Fin mp → Fin (refinedCount M) := fun e ↦ ⟨e.val + 1, by omega⟩
      have hf_inj : Set.InjOn f_idx (Finset.univ : Finset (Fin mp)) := fun e₁ _ e₂ _ h ↦ by
        ext; have := congrArg Fin.val h; dsimp only [f_idx] at this; omega
      rw [show (∑ x : Fin mp, refinedStep M ⟨x.val + 1, by omega⟩ *
          (refinedFirstDeriv M vh ⟨x.val + 1, by omega⟩) ^ 2) =
          ∑ e' ∈ Finset.univ.image f_idx,
            refinedStep M e' * (refinedFirstDeriv M vh e') ^ 2 from
        (Finset.sum_image (f := fun e' ↦ refinedStep M e' * (refinedFirstDeriv M vh e') ^ 2)
          hf_inj).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e' _ _ ↦
        mul_nonneg (refinedStep_pos M e').le (sq_nonneg _)
    have hcoeff : (1 / 2) * (((mp + 1 : ℝ) ^ 2 * max (finMax ε₀p) (finMax ε₁p) ^ 2) /
        ∑ i : Fin (mp + 1), ε₀p i) ≤ (1 / 2) * ((refinedCount M : ℝ) * atomSpacing N) ^ 2 := by
      rw [hsum_one, div_one, show (mp + 1 : ℝ) = (refinedCount M : ℝ) by exact_mod_cast hcast_r,
        ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left (finMax_nonneg _)))
        (mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)) 2) (by norm_num)
    have hleft_eq : Real.sqrt (∑ j : Fin (refinedCount M),
        refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2) = discreteLpNorm2 ε₀p g_p := by
      rw [discreteLpNorm2_apply]; congr 1
      exact (Finset.sum_bij (fun (i : Fin (mp + 1)) _ ↦ (i.cast hcast_r : Fin (refinedCount M)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
        (fun j _ ↦ ⟨j.cast hcast_r.symm, Finset.mem_univ _, by ext; rfl⟩) fun _ _ ↦ rfl).symm
    rw [hleft_eq]
    exact hpoinc.trans (mul_le_mul hcoeff hderiv_le (discreteLpNorm2_apply _ _ ▸ Real.sqrt_nonneg _)
      (by positivity))
  rw [← Finset.sum_subset (Finset.subset_univ (continuumElements M)) fun k _ hk ↦
    elem_one_subcell_diff_zero M hg_per
      (atomElem_subcells_one M (fun h ↦ hk (mem_continuumElements_iff.mpr h)))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
    elem_continuum_quadrature_bound M hf_per hv_per k).trans ?_)
  have hsum_split : (∑ k ∈ continuumElements M, (1 / 4) * hatHSq M k *
      (Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) *
        Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2) +
       4 * Real.sqrt (∑ e ∈ elemRefinedEdges M k,
          refinedStep M e * (refinedFirstDeriv M f e) ^ 2) *
        Real.sqrt (∑ e ∈ elemRefinedEdges M k,
          refinedStep M e * (refinedFirstDeriv M vh e) ^ 2))) =
      (1 / 4) * (∑ k ∈ continuumElements M,
        (hatHSq M k * Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2)) *
        Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2)) +
      ∑ k ∈ continuumElements M,
        (hatHSq M k * Real.sqrt (∑ e ∈ elemRefinedEdges M k,
          refinedStep M e * (refinedFirstDeriv M f e) ^ 2)) *
        Real.sqrt (∑ e ∈ elemRefinedEdges M k,
          refinedStep M e * (refinedFirstDeriv M vh e) ^ 2) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split]
  have hcs_a := sum_mul_le_sqrt_mul_sqrt (continuumElements M)
    (a := fun k ↦ hatHSq M k * Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
      refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2))
    (b := fun k ↦ Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
      refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2))
    (fun k _ ↦ mul_nonneg (hatHSq_nonneg M k) (Real.sqrt_nonneg _)) (fun _ _ ↦ Real.sqrt_nonneg _)
  have hcs_b := sum_mul_le_sqrt_mul_sqrt (continuumElements M)
    (a := fun k ↦ hatHSq M k * Real.sqrt (∑ e ∈ elemRefinedEdges M k,
      refinedStep M e * (refinedFirstDeriv M f e) ^ 2))
    (b := fun k ↦ Real.sqrt (∑ e ∈ elemRefinedEdges M k,
      refinedStep M e * (refinedFirstDeriv M vh e) ^ 2))
    (fun k _ ↦ mul_nonneg (hatHSq_nonneg M k) (Real.sqrt_nonneg _)) (fun _ _ ↦ Real.sqrt_nonneg _)
  have hsq_a1 : (∑ k ∈ continuumElements M, (hatHSq M k * Real.sqrt
      (∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2)) ^ 2) =
      ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _))]
  have hsq_a2 : Real.sqrt (∑ k ∈ continuumElements M, (Real.sqrt
      (∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2)) ^ 2) ≤
      (1 / 2) * ((refinedCount M : ℝ) * atomSpacing N) ^ 2 *
        atomL2Norm N (atomStrain N (atomVec N v)) := by
    refine (Real.sqrt_le_sqrt ?_).trans hvh_l2
    have hsq : ∀ k, (Real.sqrt (∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2)) ^ 2 =
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (vh (refinedNodes M j.succ)) ^ 2 :=
      fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _))
    rw [Finset.sum_congr rfl fun k _ ↦ hsq k, ← Finset.sum_biUnion
      (fun k₁ _ k₂ _ h ↦ elemInteriorRefinedNodes_disj M (by simp) (by simp) h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
      mul_nonneg (refinedDualStep_pos M j).le (sq_nonneg _)
  have hsq_b1 : (∑ k ∈ continuumElements M, (hatHSq M k * Real.sqrt
      (∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2)) ^ 2) =
      ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (refinedStep_pos M e).le (sq_nonneg _))]
  have hsq_b2 : Real.sqrt (∑ k ∈ continuumElements M, (Real.sqrt
      (∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M vh e) ^ 2)) ^ 2) ≤
      atomL2Norm N (atomStrain N (atomVec N v)) := by
    rw [atomL2Norm_def]; refine Real.sqrt_le_sqrt (le_trans ?_ hvh_deriv_bound)
    have hsq : ∀ k, (Real.sqrt (∑ e ∈ elemRefinedEdges M k,
        refinedStep M e * (refinedFirstDeriv M vh e) ^ 2)) ^ 2 =
        ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M vh e) ^ 2 :=
      fun _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (refinedStep_pos M e).le (sq_nonneg _))
    rw [Finset.sum_congr rfl fun k _ ↦ hsq k, ← Finset.sum_biUnion
      (fun k₁ _ k₂ _ h ↦ elemRefinedEdges_disj M (by simp) (by simp) h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
      mul_nonneg (refinedStep_pos M e).le (sq_nonneg _)
  rw [hsq_a1] at hcs_a; rw [hsq_b1] at hcs_b
  have hA := hcs_a.trans (mul_le_mul_of_nonneg_left hsq_a2 (Real.sqrt_nonneg _))
  have hB := hcs_b.trans (mul_le_mul_of_nonneg_left hsq_b2 (Real.sqrt_nonneg _))
  have hS : Real.sqrt (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
      ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) =
      ((refinedCount M : ℝ) * atomSpacing N) ^ 2 * Real.sqrt
      (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) := by
    rw [show ((refinedCount M : ℝ) * atomSpacing N) ^ 4 =
      (((refinedCount M : ℝ) * atomSpacing N) ^ 2) ^ 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  have hS_mul := congrArg (· * atomL2Norm N (atomStrain N (atomVec N v))) hS
  have h_eq1 : (1 / 8 : ℝ) * (((refinedCount M : ℝ) * atomSpacing N) ^ 2 *
      Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2)) *
      atomL2Norm N (atomStrain N (atomVec N v)) =
      (1 / 4 : ℝ) * (Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) *
        ((1 / 2 : ℝ) * ((refinedCount M : ℝ) * atomSpacing N) ^ 2 *
          atomL2Norm N (atomStrain N (atomVec N v)))) := by ring
  linarith [hA, hB, hS_mul, h_eq1]

/-- Signed corollary of `abs_qcExtPairing_sub_refinedPairing_le` (`\label{Lemma:ResGraExEn-3}`). -/
theorem qcExtPairing_sub_refinedPairing_le {N : ℕ} (M : QCMesh N) {f v : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hv_per : Function.Periodic v 1)
    (hv_p1 : atomInterp N v = v) (hv_h_mean : (∫ x in (0 : ℝ)..1, qcInterp M v x) = 0) :
    qcExtPairing M f (qcInterp M v) - refinedPairing M f (qcInterp M v) ≤
      ((1 / 8) * Real.sqrt (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
          ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
            ∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
        Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
          ∑ e ∈ elemRefinedEdges M k,
            refinedStep M e * (refinedFirstDeriv M f e) ^ 2)) *
        atomL2Norm N (atomStrain N (atomVec N v)) :=
  (le_abs_self _).trans (abs_qcExtPairing_sub_refinedPairing_le M hf_per hv_per hv_p1 hv_h_mean)

end Papers.arxiv_1112_5480

end
