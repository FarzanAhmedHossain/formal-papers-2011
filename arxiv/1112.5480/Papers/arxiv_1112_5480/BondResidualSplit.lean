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

public import Papers.arxiv_1112_5480.Variational

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Three-Group Stored-Energy Residual Decomposition and Bond Vanishing

Formalizes the element-slope notation, shifted region cell inclusion lemmas, three-group
stored-energy residual reduction (`\label{ResidualStore2}`), and exact vanishing/equivalence of
single-bond residuals and energies on purely atomistic bonds and single-element continuum bonds
from Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a
Periodic Chain* (`arXiv:1112.5480v1`, Section 3.2, lines 803–925), under standard Lean axioms.

## Main declarations

* `qcElemSlope`, `bondStoredResidual`, `bondDiffQuot_projDeformQCToAtom`,
  `storedEnergyResidual_eq_sum_bondStoredResidual`.
* `QCMesh.cell_subset_atomRegion`, `QCMesh.cell_subset_contRegion`,
  `hasDerivAt_qcDeform_on_cell`, `atomSubinterval_shift_subset_atomRegion`,
  `qcDeform_sub_eq_of_mem_Icc`, `endpoints_le_of_Ioo_subset`, `eq_endpoints_of_Ioo_eq`.
* `bondStoredResidual_eq_zero_of_subset_atomRegion`,
  `bondStoredResidual_eq_zero_of_subset_contElem`,
  `qcBondEnergy_eq_atom_of_subset_atomRegion`, `qcBondEnergy_eq_atom_of_subset_contElem`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-- Element slope `(y(x^h_k) - y(x^h_{k-1})) / (x^h_k - x^h_{k-1})` on QC element `k : Fin M.K`. -/
def qcElemSlope {N : ℕ} (M : QCMesh N) (y : ℝ → ℝ) (k : Fin M.K) : ℝ :=
  endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) y

/-- Definitional unfolding of `qcElemSlope`. -/
theorem qcElemSlope_def {N : ℕ} (M : QCMesh N) (y : ℝ → ℝ) (k : Fin M.K) :
    qcElemSlope M y k = endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) y := by rfl

@[simp]
theorem qcElemSlope_apply {N : ℕ} (M : QCMesh N) (y : ℝ → ℝ) (k : Fin M.K) :
    qcElemSlope M y k = endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) y := by rfl

/-- Single-bond stored-energy residual contribution (`\label{ResidualStore2-1}`, line 911). -/
def bondStoredResidual {N : ℕ} (M : QCMesh N) (φ y_h v : ℝ → ℝ) (b : Bond N) : ℝ :=
  atomSpacing N * deriv φ ((b.range : ℝ) * bondDiffQuot b y_h) *
      ((b.range : ℝ) * bondDiffQuot b v) -
    (bondAtomRight M b - bondAtomLeft M b) *
      deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_h) *
      intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v -
    (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
      deriv φ ((b.range : ℝ) * deriv y_h x) * ((b.range : ℝ) * deriv v x)

/-- Definitional unfolding of `bondStoredResidual`. -/
theorem bondStoredResidual_def {N : ℕ} (M : QCMesh N) (φ y_h v : ℝ → ℝ) (b : Bond N) :
    bondStoredResidual M φ y_h v b =
      atomSpacing N * deriv φ ((b.range : ℝ) * bondDiffQuot b y_h) *
          ((b.range : ℝ) * bondDiffQuot b v) -
        (bondAtomRight M b - bondAtomLeft M b) *
          deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_h) *
          intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v -
        (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
          deriv φ ((b.range : ℝ) * deriv y_h x) * ((b.range : ℝ) * deriv v x) := by rfl

private lemma qcShift_cast_eq {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    let k' : Fin (M.K - 1 + 1) := ⟨k.val, by have := M.hK; omega⟩
    shiftNodes M.hK M.nodes k'.castSucc = M.nodes k.castSucc ∧
      shiftNodes M.hK M.nodes k'.succ = M.nodes k.succ :=
  ⟨by simp [shiftNodes_apply]; congr 1, by simp [shiftNodes_apply]; congr 1⟩

/-- Every subinterval inside a shifted atomistic block `[x^h_{La_i} + m, x^h_{Ra_i} + m]` lies in
`M.atomRegion`. -/
theorem atomSubinterval_shift_subset_atomRegion {N : ℕ} (M : QCMesh N) (i : Fin M.M)
    (m : ℤ) {a b : ℝ} (ha : M.nodes (M.La i) + (m : ℝ) ≤ a)
    (hb : b ≤ M.nodes (M.Ra i) + (m : ℝ)) : Ioo a b ⊆ M.atomRegion := fun z hz ↦ by
  have hz0 : z - (m : ℝ) ∈ Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) :=
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h01 := M.atomSubinterval_subset_Ioo i hz0
  have hmem0 : z - (m : ℝ) ∈ M.atomRegion := by
    rw [M.atomRegion_def, Set.mem_ofPred_eq, periodicWrap_eq_self zero_lt_one
      ⟨by linarith [M.δ_pos, h01.1], by linarith [M.δ_pos, h01.2]⟩, M.atomRegion01_def]
    exact mem_iUnion.mpr ⟨i, hz0⟩
  have hper_a : Function.Periodic (· ∈ M.atomRegion) 1 :=
    fun w ↦ propext (M.mem_atomRegion_add_one w)
  have hs := hper_a.int_mul m (z - (m : ℝ))
  simp only [mul_one, sub_add_cancel, eq_iff_iff] at hs
  exact hs.mpr hmem0

private lemma qcDeform_eq_on_Icc {N : ℕ} (M : QCMesh N) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (m : ℤ) (k : Fin M.K) :
    ∀ z ∈ Icc (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)),
      y_h z = F * z + endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ)
        (fun t ↦ y_h t - F * t) (z - (m : ℝ)) := by
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  have hu_eq : (fun t ↦ y_h t - F * t) = u := funext fun t ↦ by rw [hy_eq t]; ring
  rw [hu_eq]; obtain ⟨h0, h1⟩ := qcShift_cast_eq M k; intro z hz; rw [hy_eq z]; congr 1
  conv_lhs => rw [show u z = u (z - (m : ℝ)) by
    simpa [sub_add_cancel] using hu.periodic.int_mul m (z - (m : ℝ)),
    ← hu.interp_eq, (qcInterp_eq_periodicP1ShiftInterp M hu.periodic).1]
  rw [periodicP1ShiftInterp_eq_on_Icc zero_lt_one _ _ (by simpa [sub_zero] using hu.periodic) 0
    ⟨k.val, by have := M.hK; omega⟩
    (by rw [h0, h1]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩), add_zero, h0, h1]

private lemma add_endpointSlope_eq_qcElemSlope {N : ℕ} (M : QCMesh N) (F : ℝ) (y_h : ℝ → ℝ)
    (k : Fin M.K) :
    F + endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun t ↦ y_h t - F * t) =
      qcElemSlope M y_h k := by
  have hne := (sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := k)))).ne'
  rw [qcElemSlope_apply, endpointSlope_apply, endpointSlope_apply]; field_simp [hne]; ring

/-- Every shifted open atomistic element `(x^h_k + m, x^h_{k+1} + m)` lies in `M.atomRegion`. -/
theorem QCMesh.cell_subset_atomRegion {N : ℕ} (M : QCMesh N) {k : Fin M.K}
    (hk : M.isAtomElem k) (m : ℤ) :
    Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) ⊆ M.atomRegion := by
  obtain ⟨i, h1, h2⟩ := (M.isAtomElem_def k).mp hk
  exact atomSubinterval_shift_subset_atomRegion M i m
    (add_le_add_left (M.strictMono.monotone (Fin.le_iff_val_le_val.mpr h1)) (m : ℝ))
    (add_le_add_left (M.strictMono.monotone (Fin.le_iff_val_le_val.mpr h2)) (m : ℝ))

/-- Every shifted open continuum element `(x^h_k + m, x^h_{k+1} + m)` lies in `M.contRegion`. -/
theorem QCMesh.cell_subset_contRegion {N : ℕ} (M : QCMesh N) {k : Fin M.K}
    (hk : M.isContinuumElem k) (m : ℤ) :
    Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) ⊆ M.contRegion := by
  intro x hx; rw [M.contRegion_def, mem_compl_iff]; intro hmem
  have hper_a : Function.Periodic (· ∈ M.atomRegion) 1 :=
    fun z ↦ propext (M.mem_atomRegion_add_one z)
  have hs := hper_a.int_mul m (x - (m : ℝ))
  simp only [mul_one, sub_add_cancel, eq_iff_iff] at hs
  have hmem0 : x - (m : ℝ) ∈ M.atomRegion := hs.mp hmem
  rw [M.atomRegion_def, Set.mem_ofPred_eq] at hmem0
  have hx0 : x - (m : ℝ) ∈ Ioo (M.nodes k.castSucc) (M.nodes k.succ) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlt1 : x - (m : ℝ) < 1 := by
    linarith [hx0.2, M.strictMono.monotone (Fin.le_last k.succ), M.period_eq, M.nodes_zero_le_zero]
  rcases lt_or_ge (x - (m : ℝ)) 0 with hneg | hnonneg
  · have hle0 := M.strictMono.monotone (Fin.zero_le k.castSucc)
    have hgt1 : -1 < x - (m : ℝ) := by linarith [hx0.1, M.neg_one_lt_nodes_zero]
    have hw : periodicWrap 0 1 (x - (m : ℝ)) = x - (m : ℝ) + 1 := by
      rw [← periodic_periodicWrap (a := 0) one_ne_zero (x - (m : ℝ))]
      exact periodicWrap_eq_self zero_lt_one ⟨by linarith, by linarith⟩
    rw [hw, M.atomRegion01_def, mem_iUnion] at hmem0; obtain ⟨i, hi⟩ := hmem0
    linarith [M.nodes_Ra_le_one_sub_δ i, M.δ_pos, hi.2, M.neg_δ_lt_nodes_zero, hle0, hx0.1]
  · rw [periodicWrap_eq_self zero_lt_one ⟨hnonneg, by linarith⟩,
      M.atomRegion01_def, mem_iUnion] at hmem0
    obtain ⟨i, hi⟩ := hmem0
    have h1 := M.strictMono.lt_iff_lt.mp (lt_trans hi.1 hx0.2)
    have h2 := M.strictMono.lt_iff_lt.mp (lt_trans hx0.1 hi.2)
    rw [Fin.lt_def, Fin.val_succ] at h1; rw [Fin.lt_def, Fin.val_castSucc] at h2
    exact (M.isContinuumElem_def k).mp hk ((M.isAtomElem_def k).mpr ⟨i, by omega, by omega⟩)

/-- Almost-everywhere derivative of an atomistic `P₁` displacement `v` equals
`atomInterpDeriv N v`. -/
theorem deriv_atomDisp_ae {N : ℕ} {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    deriv v =ᵐ[volume] atomInterpDeriv N v := by
  have hN := hv.pos; have hε := atomSpacing_pos hN
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
    (fun ℓ : ℤ ↦ (ℓ : ℝ) * atomSpacing N)).measure_zero volume)
  by_contra hmem; let ℓ : ℤ := ⌊x / atomSpacing N⌋
  have hlo : (ℓ : ℝ) * atomSpacing N < x := lt_of_le_of_ne
    ((le_div_iff₀ hε).mp (Int.floor_le _)) fun heq ↦ hmem ⟨ℓ, heq⟩
  have hhi : x < ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N := by
    simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
  have hd : HasDerivAt v (endpointSlope ((ℓ : ℝ) * atomSpacing N)
      (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) v) x :=
    (hasDerivAt_endpointAffineInterp _ _ v x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hlo hhi) fun z hz ↦ by
        conv_lhs => rw [← hv.interp_eq]
        exact atomInterp_eq_on_Ico hN v ℓ ⟨hz.1.le, hz.2⟩)
  exact hx (hd.deriv.trans (atomInterpDeriv_eq_on_Ico hN v ℓ ⟨hlo.le, hhi⟩).symm)

/-- Classical derivative of `y_h` (`IsQCDeform M F y_h`) on `(x^h_k + m, x^h_{k+1} + m)`. -/
theorem hasDerivAt_qcDeform_on_cell {N : ℕ} (M : QCMesh N) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (m : ℤ) (k : Fin M.K) {x : ℝ}
    (hx : x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    HasDerivAt y_h (qcElemSlope M y_h k) x := by
  have hd_u : HasDerivAt (fun z ↦ endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ)
      (fun t ↦ y_h t - F * t) (z - (m : ℝ)))
      (endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun t ↦ y_h t - F * t)) x := by
    simpa [Function.comp_def] using (hasDerivAt_endpointAffineInterp (M.nodes k.castSucc)
      (M.nodes k.succ) (fun t ↦ y_h t - F * t) (x - (m : ℝ))).comp x
      ((hasDerivAt_id x).sub_const (m : ℝ))
  have hd_sum := ((hasDerivAt_id x).const_mul F).add hd_u
  rw [mul_one, add_endpointSlope_eq_qcElemSlope M F y_h k] at hd_sum
  exact hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2)
    fun z hz ↦ qcDeform_eq_on_Icc M hy m k z ⟨hz.1.le, hz.2.le⟩)

/-- Every real point `x` lies in a unique shifted half-open QC cell `[x^h_k + m, x^h_{k+1} + m)`. -/
theorem exists_cell_mem_Ico {N : ℕ} (M : QCMesh N) (x : ℝ) :
    ∃ (k : Fin M.K) (m : ℤ),
      x ∈ Ico (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) := by
  let m : ℤ := ⌊x - M.nodes 0⌋
  have hsub := isStrictIntervalSubdivision_iff.mpr
    ⟨strictMono_shiftNodes M.hK M.strictMono, rfl, shiftNodes_period M.hK M.period_eq⟩
  have hxm : x - (m : ℝ) ∈ Ico (shiftNodes M.hK M.nodes 0)
      (shiftNodes M.hK M.nodes 0 + (1 - 0)) := by
    rw [show shiftNodes M.hK M.nodes 0 = M.nodes 0 by simp, sub_zero]
    exact ⟨by linarith [Int.floor_le (x - M.nodes 0)],
      by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
  obtain ⟨k', hk', -⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ico hxm
  let k : Fin M.K := ⟨k'.val, by have := M.hK; omega⟩
  obtain ⟨h0, h1⟩ := qcShift_cast_eq M k; rw [h0, h1] at hk'
  exact ⟨k, m, by linarith [hk'.1], by linarith [hk'.2]⟩

private lemma deriv_qcDeform_ae {N : ℕ} (M : QCMesh N) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) :
    deriv y_h =ᵐ[volume] fun x ↦ F + qcInterpDeriv M (fun t ↦ y_h t - F * t) x := by
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  have hu_eq : (fun t ↦ y_h t - F * t) = u := funext fun t ↦ by rw [hy_eq t]; ring
  rw [hu_eq, EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
    (fun p : Fin (M.K + 1) × ℤ ↦ M.nodes p.1 + (p.2 : ℝ))).measure_zero volume)
  by_contra hmem; obtain ⟨k, m, hk'⟩ := exists_cell_mem_Ico M x
  have hd := (hasDerivAt_qcDeform_on_cell M hy m k
    ⟨lt_of_le_of_ne hk'.1 fun heq ↦ hmem ⟨(k.castSucc, m), heq⟩, hk'.2⟩).deriv
  obtain ⟨h0, h1⟩ := qcShift_cast_eq M k
  have hq : F + qcInterpDeriv M u x = qcElemSlope M y_h k := by
    rw [(qcInterp_eq_periodicP1ShiftInterp M hu.periodic).2]
    have hp := (periodic_periodicP1ShiftDeriv zero_lt_one (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) u).int_mul
      m (x - (m : ℝ))
    simp only [sub_zero, mul_one, sub_add_cancel] at hp
    rw [hp, periodicP1ShiftDeriv_eq_on_Ico zero_lt_one _ _ u ⟨k.val, by have := M.hK; omega⟩
      (by rw [h0, h1]; exact ⟨by linarith [hk'.1], by linarith [hk'.2]⟩), h0, h1, ← hu_eq]
    exact add_endpointSlope_eq_qcElemSlope M F y_h k
  exact hx (hd.trans hq.symm)

private lemma sum_contRegion_bond_eq_nodal {N : ℕ} (M : QCMesh N)
    [DecidablePred M.isContinuumElem] (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h)
    {v w w' : ℝ → ℝ} (hw : IsH1Periodic 0 1 w w')
    (hnodes : ∀ j : Fin (M.K + 1), w (M.nodes j) = v (M.nodes j))
    (hdw : deriv w =ᵐ[volume] w') (isNext : Bool) :
    (∑ i : Fin N, (1 / ((Bond.mk i isNext).range : ℝ)) *
      ∫ x in bondIoo ⟨i, isNext⟩ ∩ M.contRegion,
        deriv φ (((Bond.mk i isNext).range : ℝ) * deriv y_h x) *
          (((Bond.mk i isNext).range : ℝ) * deriv w x)) =
      ∑ k : Fin M.K, if M.isContinuumElem k then
        ((Bond.mk ⟨0, M.hN⟩ isNext).range : ℝ) *
          deriv φ (((Bond.mk ⟨0, M.hN⟩ isNext).range : ℝ) * qcElemSlope M y_h k) *
          (v (M.nodes k.succ) - v (M.nodes k.castSucc)) else 0 := by
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  have hu_eq : (fun t ↦ y_h t - F * t) = u := funext fun t ↦ by rw [hy_eq t]; ring
  let r : ℝ := ((Bond.mk ⟨0, M.hN⟩ isNext).range : ℝ)
  have hr_eq : ∀ i : Fin N, ((Bond.mk i isNext).range : ℝ) = r := fun _ ↦ by
    cases isNext <;> simp [r]
  let Dy : ℝ → ℝ := fun x ↦ F + qcInterpDeriv M u x
  let G : ℝ → ℝ := M.contRegion.indicator fun x ↦ deriv φ (r * Dy x) * (r * w' x)
  have hDy_ae : deriv y_h =ᵐ[volume] Dy := by have h := deriv_qcDeform_ae M hy; rwa [hu_eq] at h
  have hper_Dy : Function.Periodic Dy 1 := fun x ↦ by
    dsimp only [Dy]; rw [(qcInterp_eq_periodicP1ShiftInterp M hu.periodic).2]; congr 1
    simpa [sub_zero] using periodic_periodicP1ShiftDeriv zero_lt_one (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) u x
  have hper_G : Function.Periodic G 1 := fun x ↦ by
    have hw'p : Function.Periodic w' 1 := by simpa [sub_zero] using hw.periodic_deriv
    by_cases hx : x ∈ M.contRegion
    · simp only [G, indicator_of_mem ((M.mem_contRegion_add_one x).mpr hx),
        indicator_of_mem hx, hper_Dy x, hw'p x]
    · simp only [G, indicator_of_notMem (fun h ↦ hx ((M.mem_contRegion_add_one x).mp h)),
        indicator_of_notMem hx]
  have hcell_G : ∀ k : Fin M.K, IntervalIntegrable G volume (M.nodes k.castSucc) (M.nodes k.succ) ∧
      (∫ x in M.nodes k.castSucc..M.nodes k.succ, G x) =
        if M.isContinuumElem k then r * deriv φ (r * qcElemSlope M y_h k) *
          (v (M.nodes k.succ) - v (M.nodes k.castSucc)) else 0 := fun k ↦ by
    have hlt := M.strictMono (Fin.castSucc_lt_succ (i := k))
    by_cases hck : M.isContinuumElem k
    · obtain ⟨h0, h1⟩ := qcShift_cast_eq M k
      let k' : Fin (M.K - 1 + 1) := ⟨k.val, by have := M.hK; omega⟩
      have hG_on : ∀ x ∈ Ioo (M.nodes k.castSucc) (M.nodes k.succ),
          G x = (deriv φ (r * qcElemSlope M y_h k) * r) * w' x := fun x hx ↦ by
        have hx0 : x ∈ Ioo (M.nodes k.castSucc + ((0 : ℤ) : ℝ))
            (M.nodes k.succ + ((0 : ℤ) : ℝ)) := by simpa using hx
        have hmemc : x ∈ M.contRegion := M.cell_subset_contRegion hck 0 hx0
        have hk'_eq : Dy x = qcElemSlope M y_h k := by
          dsimp only [Dy]
          rw [(qcInterp_eq_periodicP1ShiftInterp M hu.periodic).2,
            periodicP1ShiftDeriv_eq_on_Ico zero_lt_one _ _ u k'
              (by rw [h0, h1]; exact ⟨hx.1.le, hx.2⟩), h0, h1, ← hu_eq,
            add_endpointSlope_eq_qcElemSlope M F y_h k]
        simp only [G, indicator_of_mem hmemc, hk'_eq]; ring
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
        (MeasureTheory.IntegrableOn.congr_fun
          ((hw.isH1OnInterval hlt.le).integrableOn.const_mul _)
          (fun x hx ↦ (hG_on x hx).symm) measurableSet_Ioo), ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hck h, intervalIntegral.integral_of_le hlt.le,
        integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hG_on,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
        intervalIntegral.integral_const_mul,
        ← (hw.isH1OnInterval hlt.le).sub_eq_integral ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩,
        hnodes k.succ, hnodes k.castSucc]; ring
    · have hak : M.isAtomElem k := by rw [M.isContinuumElem_def] at hck; exact not_not.mp hck
      have hG_on : ∀ x ∈ Ioo (M.nodes k.castSucc) (M.nodes k.succ), G x = 0 := fun x hx ↦
        indicator_of_notMem (fun hc ↦ (M.contRegion_def ▸ hc)
          (M.cell_subset_atomRegion hak 0 (by simpa using hx))) _
      refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr
        (integrableOn_zero.congr_fun (fun x hx ↦ (hG_on x hx).symm) measurableSet_Ioo), ?_⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hck, intervalIntegral.integral_of_le hlt.le,
        integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hG_on]; simp
  let y := shiftNodes M.hK M.nodes
  have hyl : y (Fin.last (M.K - 1 + 1)) = M.nodes 0 + 1 := by
    have h := shiftNodes_period M.hK M.period_eq; simpa [y] using h
  have hsub_int : ∀ j : Fin (M.K - 1 + 1), IntervalIntegrable G volume (y j.castSucc) (y j.succ) :=
    fun j ↦ by
      let k : Fin M.K := ⟨j.val, by have := M.hK; omega⟩
      obtain ⟨h0, h1⟩ := qcShift_cast_eq M k; dsimp only [y]; rw [h0, h1]; exact (hcell_G k).1
  have hint_shift : IntervalIntegrable G volume (M.nodes 0) (M.nodes 0 + 1) := by
    let a : ℕ → ℝ := fun j ↦ if h : j < M.K - 1 + 2 then y ⟨j, h⟩ else y (Fin.last (M.K - 1 + 1))
    have ha : ∀ j (hj : j < M.K - 1 + 2), a j = y ⟨j, hj⟩ := fun j hj ↦ dite_eq_left hj
    have hKpos := M.hK
    rw [← hyl, show M.nodes 0 = y 0 by simp [y],
      show (0 : Fin (M.K - 1 + 2)) = ⟨0, by omega⟩ from rfl,
      show Fin.last (M.K - 1 + 1) = ⟨M.K - 1 + 1, by omega⟩ from by ext; simp]
    simpa [ha 0 (by omega), ha (M.K - 1 + 1) (by omega)] using
      IntervalIntegrable.trans_iterate_Ico (a := a) (μ := volume) (f := G)
        (Nat.zero_le (M.K - 1 + 1)) fun j hj ↦ by
          have hj2 : j < M.K - 1 + 1 := hj.2
          rw [ha j (by omega), ha (j + 1) (by omega)]; exact hsub_int ⟨j, hj2⟩
  have hbond_eq : ∀ i : Fin N, (1 / ((Bond.mk i isNext).range : ℝ)) *
      (∫ x in bondIoo ⟨i, isNext⟩ ∩ M.contRegion,
        deriv φ (((Bond.mk i isNext).range : ℝ) * deriv y_h x) *
          (((Bond.mk i isNext).range : ℝ) * deriv w x)) =
      (1 / ((Bond.mk i isNext).range : ℝ)) *
        ∫ x in bondLeft ⟨i, isNext⟩..bondRight ⟨i, isNext⟩, G x := fun i ↦ by
    congr 1; have hlt := bondLeft_lt_bondRight ⟨i, isNext⟩
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo, ← bondIoo_def,
      setIntegral_indicator M.measurableSet_contRegion, inter_comm]
    refine setIntegral_congr_ae
      (by rw [bondIoo_def]; exact M.measurableSet_contRegion.inter measurableSet_Ioo)
      ?_
    filter_upwards [hDy_ae, hdw] with x h1 h2 _; rw [hr_eq i, h1, h2]
  simp_rw [hbond_eq]
  rw [sum_bond_integral_periodic_eq M.hN (by simpa using hper_G)
    ((hper_G.intervalIntegrable one_ne_zero hint_shift) 0 1) isNext]
  have hsh := intervalIntegral_periodic_eq_shift (a := 0) (b := 1)
    (by simpa [sub_zero] using hper_G) (M.nodes 0)
  rw [sub_zero] at hsh
  rw [hsh, ← hyl, show M.nodes 0 = y 0 by simp [y], integral_subdivision_eq_sum hsub_int]
  refine Finset.sum_bij (fun (j : Fin (M.K - 1 + 1)) _ ↦ ⟨j.val, by have := M.hK; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
    (fun k _ ↦ ⟨⟨k.val, by have := M.hK; omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun j _ ↦ ?_
  let k : Fin M.K := ⟨j.val, by have := M.hK; omega⟩
  obtain ⟨h0, h1⟩ := qcShift_cast_eq M k; dsimp only [y]; rw [h0, h1, (hcell_G k).2]

/-- Invariance of `bondDiffQuot b` under `projDeformQCToAtom N F`
(`D_b (J_{U_qc} y_h) = D_b y_h`). -/
theorem bondDiffQuot_projDeformQCToAtom {N : ℕ} (hN : 0 < N) (F : ℝ) (y_h : ℝ → ℝ) (b : Bond N) :
    bondDiffQuot b (projDeformQCToAtom N F y_h) = bondDiffQuot b y_h := by
  have hlt := bondLeft_lt_bondRight b
  let C := -(atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
    (y_h ((ℓ : ℝ) * atomSpacing N) - F * ((ℓ : ℝ) * atomSpacing N)))
  have hfn : projDeformQCToAtom N F y_h = fun x ↦ atomInterp N y_h x + C :=
    funext fun x ↦ by rw [projDeformQCToAtom_eq_atomInterp_sub]; ring
  rw [hfn, bondDiffQuot_def, bondDiffQuot_def, intervalDiffQuot_add_const,
    intervalDiffQuot_of_lt hlt, intervalDiffQuot_of_lt hlt, bondLeft_def, bondRight_def]
  have hl : atomInterp N y_h ((b.idx.val : ℝ) * atomSpacing N) =
      y_h ((b.idx.val : ℝ) * atomSpacing N) := by simpa using atomInterp_atom hN y_h b.idx.val
  have hr : atomInterp N y_h (((b.idx.val : ℝ) + (b.range : ℝ)) * atomSpacing N) =
      y_h (((b.idx.val : ℝ) + (b.range : ℝ)) * atomSpacing N) := by
    simpa [Int.cast_add, Int.cast_natCast] using atomInterp_atom hN y_h (b.idx.val + b.range)
  rw [hl, hr]

/-- **Three-Group Stored-Energy Residual Decomposition** (`\label{ResidualStore2}`, lines 803–908):
Groups 2 and 3 vanish identically, reducing `storedEnergyResidual` to the sum of single-bond
residuals `bondStoredResidual`. -/
theorem storedEnergyResidual_eq_sum_bondStoredResidual {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ}
    {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v) :
    storedEnergyResidual M φ F y_h v = ∑ b : Bond N, bondStoredResidual M φ y_h v b := by
  classical
  have hd_jy : ∀ b : Bond N, bondDiffQuot b (projDeformQCToAtom N F y_h) = bondDiffQuot b y_h :=
    bondDiffQuot_projDeformQCToAtom M.hN F y_h
  have hgrp2 : ∀ b : Bond N,
      (bondAtomRight M b - bondAtomLeft M b) *
        deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_h) *
        intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) (projAtomToQC M v) =
      (bondAtomRight M b - bondAtomLeft M b) *
        deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_h) *
        intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v := fun b ↦ by
    rcases lt_or_eq_of_le (bondAtomLeft_le_bondAtomRight M b) with hlt | heq
    · obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := bondAtomEndpoints_mem_range_nodes M b hlt
      congr 1
      let C := -(∑ j : Fin M.K,
        (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * v (M.nodes j.succ))
      rw [show projAtomToQC M v = fun x ↦ qcInterp M v x + C from
          funext fun x ↦ by rw [projAtomToQC_apply]; ring,
        intervalDiffQuot_add_const, intervalDiffQuot_of_lt hlt, intervalDiffQuot_of_lt hlt,
        ← hj₁, ← hj₂, qcInterp_node_periodic M hv.periodic j₁,
        qcInterp_node_periodic M hv.periodic j₂]
    · rw [← heq]; ring
  have hjv_disp : IsQCDisp M (projAtomToQC M v) := isQCDisp_projAtomToQC M hv
  have hjv_deform : IsQCDeform M 0 (projAtomToQC M v) :=
    (isQCDeform_def M 0 _).mpr ⟨projAtomToQC M v, hjv_disp, fun x ↦ by ring⟩
  let C_jv := ∑ p : Fin M.K, (1 / 2) * (qcNextNode M p - M.nodes p.castSucc) * v (M.nodes p.succ)
  have hnodes_jv : ∀ j : Fin (M.K + 1), projAtomToQC M v (M.nodes j) =
      (fun x ↦ v x - C_jv) (M.nodes j) := fun j ↦ by
    simp [projAtomToQC_apply, qcInterp_node_periodic M hv.periodic j, C_jv]
  have hgrp3 : ∀ isNext : Bool,
      (∑ i : Fin N, (1 / ((Bond.mk i isNext).range : ℝ)) *
        ∫ x in bondIoo ⟨i, isNext⟩ ∩ M.contRegion,
          deriv φ (((Bond.mk i isNext).range : ℝ) * deriv y_h x) *
            (((Bond.mk i isNext).range : ℝ) * deriv (projAtomToQC M v) x)) =
      (∑ i : Fin N, (1 / ((Bond.mk i isNext).range : ℝ)) *
        ∫ x in bondIoo ⟨i, isNext⟩ ∩ M.contRegion,
          deriv φ (((Bond.mk i isNext).range : ℝ) * deriv y_h x) *
            (((Bond.mk i isNext).range : ℝ) * deriv v x)) := fun isNext ↦ by
    have h1 := sum_contRegion_bond_eq_nodal M φ hy (v := fun x ↦ v x - C_jv)
      hjv_disp.isH1Periodic hnodes_jv (by
        filter_upwards [deriv_qcDeform_ae M hjv_deform] with x hx
        simpa [sub_zero, mul_zero, zero_add] using hx) isNext
    have h2 := sum_contRegion_bond_eq_nodal M φ hy (v := v) hv.isH1Periodic (fun _ ↦ rfl)
      (deriv_atomDisp_ae hv) isNext
    rw [h1, h2]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [storedEnergyResidual_def, atomStoredEnergyDeriv_def, qcStoredEnergyDeriv_def]
  simp_rw [hd_jy, Finset.sum_add_distrib, hgrp2, bondStoredResidual_def, Finset.sum_sub_distrib]
  rw [sum_bond_eq (fun b ↦ (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
      deriv φ ((b.range : ℝ) * deriv y_h x) * ((b.range : ℝ) * deriv (projAtomToQC M v) x)),
    sum_bond_eq (fun b ↦ (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
      deriv φ ((b.range : ℝ) * deriv y_h x) * ((b.range : ℝ) * deriv v x)),
    hgrp3 false, hgrp3 true]; ring

/-- Endpoint monotonicity from inclusion of nonempty open intervals `Ioo a b ⊆ Ioo c d`. -/
theorem endpoints_le_of_Ioo_subset {a b c d : ℝ} (hab : a < b)
    (h : Ioo a b ⊆ Ioo c d) : c ≤ a ∧ b ≤ d :=
  ⟨le_of_not_gt fun hc ↦ by
      have hm : (a + min b c) / 2 ∈ Ioo a b := ⟨by linarith [lt_min hab hc],
        by linarith [min_le_left b c]⟩
      linarith [(h hm).1, min_le_right b c],
   le_of_not_gt fun hd ↦ by
      have hm : (max a d + b) / 2 ∈ Ioo a b := ⟨by linarith [le_max_left a d],
        by linarith [max_lt hab hd]⟩
      linarith [(h hm).2, le_max_right a d]⟩

/-- Endpoint equality from equality of nonempty open intervals `Ioo a b = Ioo c d`. -/
theorem eq_endpoints_of_Ioo_eq {a b c d : ℝ} (hab : a < b) (h : Ioo a b = Ioo c d) :
    a = c ∧ b = d := by
  have hmid : (a + b) / 2 ∈ Ioo c d := h ▸ ⟨by linarith, by linarith⟩
  have h1 := endpoints_le_of_Ioo_subset hab h.subset
  have h2 := endpoints_le_of_Ioo_subset (lt_trans hmid.1 hmid.2) h.symm.subset
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

/-- Exact increment `y_h B - y_h A = (B - A) * qcElemSlope M y_h k` inside a closed shifted QC
element. -/
theorem qcDeform_sub_eq_of_mem_Icc {N : ℕ} (M : QCMesh N) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (m : ℤ) (k : Fin M.K) {A B : ℝ}
    (hA : A ∈ Icc (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)))
    (hB : B ∈ Icc (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    y_h B - y_h A = (B - A) * qcElemSlope M y_h k := by
  have heval := qcDeform_eq_on_Icc M hy m k
  rw [heval B hB, heval A hA, endpointAffineInterp_eq_add_endpointSlope_mul,
    endpointAffineInterp_eq_add_endpointSlope_mul, qcElemSlope_apply, endpointSlope_apply,
    endpointSlope_apply]
  field_simp [(sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := k)))).ne']; ring

private lemma setIntegral_cont_piece {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ} {y_h v : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v) (r : ℝ) {k : Fin M.K} (m : ℤ)
    {A B : ℝ} (hAB : A < B)
    (hsub : Ioo A B ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    (∫ x in Ioo A B, deriv φ (r * deriv y_h x) * (r * deriv v x)) =
      r * deriv φ (r * qcElemSlope M y_h k) * (v B - v A) := by
  have hae : ∀ᵐ x ∂volume, x ∈ Ioo A B →
      deriv φ (r * deriv y_h x) * (r * deriv v x) =
      (r * deriv φ (r * qcElemSlope M y_h k)) * atomInterpDeriv N v x := by
    filter_upwards [deriv_atomDisp_ae hv] with x hxv hx
    rw [(hasDerivAt_qcDeform_on_cell M hy m k (hsub hx)).deriv, hxv]; ring
  rw [setIntegral_congr_ae measurableSet_Ioo hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hAB.le, intervalIntegral.integral_const_mul,
    ← (hv.isH1Periodic.isH1OnInterval hAB.le).sub_eq_integral ⟨le_rfl, hAB.le⟩ ⟨hAB.le, le_rfl⟩]

private lemma bondAtom_endpoints_of_subset_atomRegion {N : ℕ} (M : QCMesh N) (b : Bond N)
    (hsub : bondIoo b ⊆ M.atomRegion) :
    bondAtomLeft M b = bondLeft b ∧ bondAtomRight M b = bondRight b ∧
      bondIoo b ∩ M.contRegion = ∅ := by
  have h1 : Ioo (bondLeft b) (bondRight b) = Ioo (bondAtomLeft M b) (bondAtomRight M b) := by
    rw [← bondIoo_def, ← bondIoo_inter_atomRegion, inter_eq_left.mpr hsub]
  obtain ⟨hl, hr⟩ := eq_endpoints_of_Ioo_eq (bondLeft_lt_bondRight b) h1
  exact ⟨hl.symm, hr.symm, eq_empty_iff_forall_notMem.mpr fun x ⟨hxb, hxc⟩ ↦
    (M.contRegion_def ▸ hxc) (hsub hxb)⟩

private lemma bondAtom_endpoints_of_subset_contElem {N : ℕ} (M : QCMesh N) (b : Bond N)
    {k : Fin M.K} (hk : M.isContinuumElem k) (m : ℤ)
    (hsub : bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    bondAtomLeft M b = bondAtomRight M b ∧ bondIoo b ∩ M.contRegion = bondIoo b := by
  have hcont : bondIoo b ⊆ M.contRegion := hsub.trans (M.cell_subset_contRegion hk m)
  have hempty : Ioo (bondAtomLeft M b) (bondAtomRight M b) = ∅ := by
    rw [← bondIoo_inter_atomRegion]
    exact eq_empty_iff_forall_notMem.mpr fun x ⟨hxb, hxa⟩ ↦ (M.contRegion_def ▸ hcont hxb) hxa
  exact ⟨le_antisymm (bondAtomLeft_le_bondAtomRight M b) (not_lt.mp fun h ↦
      nonempty_Ioo.mpr h |>.ne_empty hempty), inter_eq_left.mpr hcont⟩

/-- Purely atomistic bonds (`bondIoo b ⊆ M.atomRegion`) contribute zero to `bondStoredResidual`
(Section 3.2, lines 919–920). -/
theorem bondStoredResidual_eq_zero_of_subset_atomRegion {N : ℕ} (M : QCMesh N) (φ y_h v : ℝ → ℝ)
    (b : Bond N) (hsub : bondIoo b ⊆ M.atomRegion) :
    bondStoredResidual M φ y_h v b = 0 := by
  obtain ⟨hl, hr, hce⟩ := bondAtom_endpoints_of_subset_atomRegion M b hsub
  rw [bondStoredResidual_def, hl, hr, hce, setIntegral_empty, mul_zero, sub_zero,
    bondDiffQuot_def, bondDiffQuot_def,
    show bondRight b - bondLeft b = (b.range : ℝ) * atomSpacing N by
      rw [bondLeft_def, bondRight_def]; ring]; ring

/-- On purely atomistic bonds, QC bond energy equals atomistic bond energy (`Lemma 10` support). -/
theorem qcBondEnergy_eq_atom_of_subset_atomRegion {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ)
    (b : Bond N) (hsub : bondIoo b ⊆ M.atomRegion) :
    qcAtomBondEnergy M φ y_h b + qcContBondEnergy M φ y_h b =
      atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y_h) := by
  obtain ⟨hl, hr, hce⟩ := bondAtom_endpoints_of_subset_atomRegion M b hsub
  rw [qcAtomBondEnergy_def, qcContBondEnergy_def, hl, hr, hce, setIntegral_empty, mul_zero,
    add_zero, show bondRight b - bondLeft b = (b.range : ℝ) * atomSpacing N by
      rw [bondLeft_def, bondRight_def]; ring,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr b.range_pos.ne'), bondDiffQuot_def]

/-- Single-element continuum bonds contribute zero to `bondStoredResidual` (lines 922–925). -/
theorem bondStoredResidual_eq_zero_of_subset_contElem {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ}
    {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v) (b : Bond N)
    {k : Fin M.K} (hk : M.isContinuumElem k) (m : ℤ)
    (hsub : bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    bondStoredResidual M φ y_h v b = 0 := by
  have hlt := bondLeft_lt_bondRight b
  obtain ⟨ha, hc⟩ := bondAtom_endpoints_of_subset_contElem M b hk m hsub
  obtain ⟨hlo, hhi⟩ := endpoints_le_of_Ioo_subset hlt (bondIoo_def b ▸ hsub)
  have hdq_y : bondDiffQuot b y_h = qcElemSlope M y_h k := by
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt hlt,
      qcDeform_sub_eq_of_mem_Icc M hy m k ⟨hlo, by linarith⟩ ⟨by linarith, hhi⟩]
    field_simp [(sub_pos.mpr hlt).ne']
  rw [bondStoredResidual_def, ← ha, sub_self, zero_mul, zero_mul, sub_zero, hc, bondIoo_def,
    setIntegral_cont_piece M φ hy hv (b.range : ℝ) m hlt (bondIoo_def b ▸ hsub), hdq_y,
    bondDiffQuot_def, intervalDiffQuot_of_lt hlt,
    show bondRight b - bondLeft b = (b.range : ℝ) * atomSpacing N by
      rw [bondLeft_def, bondRight_def]; ring]
  field_simp [Nat.cast_ne_zero.mpr b.range_pos.ne', (atomSpacing_pos M.hN).ne']; ring

/-- On single-element continuum bonds, QC bond energy equals atomistic bond energy
(`Lemma 10` support). -/
theorem qcBondEnergy_eq_atom_of_subset_contElem {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ}
    {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (b : Bond N) {k : Fin M.K}
    (hk : M.isContinuumElem k) (m : ℤ)
    (hsub : bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    qcAtomBondEnergy M φ y_h b + qcContBondEnergy M φ y_h b =
      atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y_h) := by
  have hlt := bondLeft_lt_bondRight b
  obtain ⟨ha, hc⟩ := bondAtom_endpoints_of_subset_contElem M b hk m hsub
  obtain ⟨hlo, hhi⟩ := endpoints_le_of_Ioo_subset hlt (bondIoo_def b ▸ hsub)
  have hdq_y : bondDiffQuot b y_h = qcElemSlope M y_h k := by
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt hlt,
      qcDeform_sub_eq_of_mem_Icc M hy m k ⟨hlo, by linarith⟩ ⟨by linarith, hhi⟩]
    field_simp [(sub_pos.mpr hlt).ne']
  have hfx : ∀ x ∈ Ioo (bondLeft b) (bondRight b),
      φ ((b.range : ℝ) * deriv y_h x) = φ ((b.range : ℝ) * qcElemSlope M y_h k) := fun x hx ↦ by
    rw [(hasDerivAt_qcDeform_on_cell M hy m k (bondIoo_def b ▸ hsub <| hx)).deriv]
  rw [qcAtomBondEnergy_def, qcContBondEnergy_def, ← ha, sub_self, zero_div, zero_mul, zero_add,
    hc, bondIoo_def, setIntegral_congr_fun measurableSet_Ioo hfx, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hlt.le, hdq_y,
    show bondRight b - bondLeft b = (b.range : ℝ) * atomSpacing N by
      rw [bondLeft_def, bondRight_def]; ring]
  field_simp [Nat.cast_ne_zero.mpr b.range_pos.ne']

end Papers.arxiv_1112_5480
end
