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


public import Papers.arxiv_1112_5480.QCModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# QC Variational Optimality, Inter-Space Transfer Operators, Residual Splitting, and Dual Norm

Formalizes the QC external and total energies, first-order QC variational optimality condition,
the mean-preserving transfer operators `J_U : U → U_{qc}` and `J_{U_{qc}} : U_{qc} → U`, the total
residual splitting into stored-energy and external-force residuals, and the negative Sobolev dual
norm `‖·‖_{U^{-1,2}}` from Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum
Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Sections 2.3 and 3.1), under standard
Lean axioms.

## Main declarations

* `qcNextNode`, `integral_qcInterp_eq_nodal_sum`, `qcExtPairing`, `qcTotalEnergy`, `qcLinfSlope`,
  `IsQCSolution`, `qcVariationalEq`.
* `projAtomToQC`, `projDeformAtomToQC`, `projQCToAtom`, `projDeformQCToAtom`,
  `isQCDisp_projAtomToQC`, `isAtomisticDisp_projQCToAtom`.
* `totalResidual`, `storedEnergyResidual`, `externalForceResidual`, `totalResidual_eq_add`.
* `atomH1Norm`, `dualH1Norm`, `dualH1Norm_le_of_bound`, `abs_apply_le_dualH1Norm_mul`,
  `dualH1Norm_eq_sSup_unitSphere`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 2.3 (lines
  615–635) and Section 3.1 (lines 638–744).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 4. QC Variational Optimality, Space Transfer Operators, Residual & Dual Norm -/

/-- Right-adjacent periodic QC node `x^h_{k+1}` for `j : Fin M.K` (representing node `j.succ`). -/
def qcNextNode {N : ℕ} (M : QCMesh N) (j : Fin M.K) : ℝ :=
  if h : j.val + 1 < M.K then M.nodes ⟨j.val + 2, by omega⟩
  else M.nodes ⟨1, by have := M.hK; omega⟩ + 1
theorem qcNextNode_def {N : ℕ} (M : QCMesh N) (j : Fin M.K) :
    qcNextNode M j = if h : j.val + 1 < M.K then M.nodes ⟨j.val + 2, by omega⟩
      else M.nodes ⟨1, by have := M.hK; omega⟩ + 1 := by rfl

/-- Exact trapezoidal nodal sum formula for `∫_0^1 I_h g` for `1`-periodic `g`. -/
theorem integral_qcInterp_eq_nodal_sum {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    (∫ x in (0 : ℝ)..1, qcInterp M g x) =
      ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * g (M.nodes j.succ) := by
  rw [(qcInterp_eq_periodicP1ShiftInterp M hg).1,
    integral_periodicP1ShiftInterp_eq_sum zero_lt_one _ _ _ (by rwa [sub_zero]) 0]
  have hcast : (∑ k : Fin (M.K - 1 + 1),
      (shiftNodes M.hK M.nodes k.succ - shiftNodes M.hK M.nodes k.castSucc) *
        ((g (shiftNodes M.hK M.nodes k.castSucc) + 0) +
          (g (shiftNodes M.hK M.nodes k.succ) + 0)) / 2) =
      (∑ j : Fin M.K, (1 / 2) * (M.nodes j.succ - M.nodes j.castSucc) * g (M.nodes j.castSucc)) +
        ∑ j : Fin M.K, (1 / 2) * (M.nodes j.succ - M.nodes j.castSucc) * g (M.nodes j.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun k _ ↦ ⟨k.val, by have := M.hK; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j _ ↦ ⟨⟨j.val, by have := M.hK; omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun k _ ↦ ?_
    have h0 : shiftNodes M.hK M.nodes k.castSucc =
        M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).castSucc := by
      simp only [shiftNodes_apply]; congr 1
    have h1 : shiftNodes M.hK M.nodes k.succ =
        M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).succ := by
      simp only [shiftNodes_apply]; congr 1
    rw [h0, h1]; ring
  rw [hcast]
  have hshift : (∑ j : Fin M.K,
      (1 / 2) * (M.nodes j.succ - M.nodes j.castSucc) * g (M.nodes j.castSucc)) =
      ∑ p : Fin M.K, (1 / 2) * (qcNextNode M p - M.nodes p.succ) * g (M.nodes p.succ) :=
    Finset.sum_bij (fun (j : Fin M.K) _ ↦ if h : j.val = 0 then ⟨M.K - 1, by have := M.hK; omega⟩
        else ⟨j.val - 1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq ↦ by
        ext; split_ifs at heq <;> (have := congrArg Fin.val heq; dsimp only at this; omega))
      (fun p _ ↦ by
        by_cases hp : p.val + 1 = M.K
        · refine ⟨⟨0, M.hK⟩, Finset.mem_univ _, ?_⟩; simp only [↓reduceDIte]; ext; dsimp only; omega
        · refine ⟨⟨p.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
          rw [dite_eq_right (show p.val + 1 ≠ 0 by omega)]; ext; dsimp only; omega)
      fun j _ ↦ by
        split_ifs with hj0
        · have hj : j = ⟨0, M.hK⟩ := Fin.ext hj0; subst hj
          have hlast : (⟨M.K - 1, by have := M.hK; omega⟩ : Fin M.K).succ = Fin.last M.K := by
            ext; simp [Fin.val_last]; have := M.hK; omega
          have hn : qcNextNode M ⟨M.K - 1, by have := M.hK; omega⟩ =
              M.nodes ⟨1, by have := M.hK; omega⟩ + 1 := by
            rw [qcNextNode_def, dite_eq_right (by dsimp only; omega)]
          rw [hlast, hn, show (⟨0, M.hK⟩ : Fin M.K).succ = ⟨1, by have := M.hK; omega⟩ by ext; rfl,
            show (⟨0, M.hK⟩ : Fin M.K).castSucc = 0 by ext; rfl, M.period_eq, hg (M.nodes 0)]; ring
        · rw [show qcNextNode M ⟨j.val - 1, by omega⟩ = M.nodes j.succ by
              rw [qcNextNode_def, dite_eq_left (by dsimp only; omega)]; congr 1; ext; simp; omega,
            show (⟨j.val - 1, by omega⟩ : Fin M.K).succ = j.castSucc by ext; simp; omega]
  rw [hshift, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quasicontinuum external force pairing `⟨f, u_h⟩_h = ∫_0^1 I_h (f * u_h)`. -/
def qcExtPairing {N : ℕ} (M : QCMesh N) (f u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, qcInterp M (fun t ↦ f t * u t) x
theorem qcExtPairing_def {N : ℕ} (M : QCMesh N) (f u : ℝ → ℝ) :
    qcExtPairing M f u = ∫ x in (0 : ℝ)..1, qcInterp M (fun t ↦ f t * u t) x := by rfl
theorem qcExtPairing_eq_sum {N : ℕ} (M : QCMesh N) {f u : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hu : Function.Periodic u 1) :
    qcExtPairing M f u = ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) *
      f (M.nodes j.succ) * u (M.nodes j.succ) := by
  rw [qcExtPairing_def, integral_qcInterp_eq_nodal_sum M (fun t ↦ by simp [hf t, hu t])]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Total quasicontinuum energy functional `E_qc(y; F)`. -/
def qcTotalEnergy {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y : ℝ → ℝ) : ℝ :=
  qcStoredEnergy M φ y - qcExtPairing M f (fun x ↦ y x - F * x)
theorem qcTotalEnergy_def {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y : ℝ → ℝ) :
    qcTotalEnergy M φ F f y = qcStoredEnergy M φ y - qcExtPairing M f (fun x ↦ y x - F * x) := by
  rfl
/-- Maximum element slope `max_k |(g(x^h_k) - g(x^h_{k-1})) / h_k|` on `M`. -/
def qcLinfSlope {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup fun k : Fin M.K ↦
    ‖endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) g‖₊)
theorem qcLinfSlope_def {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) :
    qcLinfSlope M g = NNReal.toReal (Finset.univ.sup fun k : Fin M.K ↦
      ‖endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) g‖₊) := by rfl
theorem qcLinfSlope_nonneg {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) : 0 ≤ qcLinfSlope M g :=
  NNReal.coe_nonneg _
theorem abs_endpointSlope_le_qcLinfSlope {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (k : Fin M.K) :
    |endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) g| ≤ qcLinfSlope M g := by
  rw [qcLinfSlope_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin M.K ↦
    ‖endpointSlope (M.nodes j.castSucc) (M.nodes j.succ) g‖₊) (Finset.mem_univ k))

/-- Local minimizer of the QC total energy on `Y_qc` (`\label{LocalMinimumQC}`). -/
structure IsQCSolution {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y_qc : ℝ → ℝ) : Prop where
  deform : IsQCDeform M F y_qc
  local_min : ∃ δ > 0, ∀ v_h : ℝ → ℝ, IsQCDisp M v_h → qcLinfSlope M v_h < δ →
    qcTotalEnergy M φ F f y_qc ≤ qcTotalEnergy M φ F f (fun x ↦ y_qc x + v_h x)
theorem isQCSolution_def {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (f y_qc : ℝ → ℝ) :
    IsQCSolution M φ F f y_qc ↔ IsQCDeform M F y_qc ∧
      ∃ δ > 0, ∀ v_h : ℝ → ℝ, IsQCDisp M v_h → qcLinfSlope M v_h < δ →
        qcTotalEnergy M φ F f y_qc ≤ qcTotalEnergy M φ F f (fun x ↦ y_qc x + v_h x) := by
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

private lemma hasDerivAt_qcAffine_on_cell {N : ℕ} (M : QCMesh N) {c : ℝ} {u : ℝ → ℝ}
    (hu : IsQCDisp M u) (m : ℤ) (k : Fin M.K) {x : ℝ}
    (hx : x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    HasDerivAt (fun z ↦ c * z + u z)
      (endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun z ↦ c * z + u z)) x := by
  have hlt := M.strictMono (Fin.castSucc_lt_succ (i := k))
  have heq_on : ∀ z ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)),
      c * z + u z = c * z + endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) u
        (z - (m : ℝ)) := fun z hz ↦ by
    congr 1
    conv_lhs => rw [show u z = u (z - (m : ℝ)) by
      simpa [sub_add_cancel] using hu.periodic.int_mul m (z - (m : ℝ)),
      ← hu.interp_eq, (qcInterp_eq_periodicP1ShiftInterp M hu.periodic).1]
    let k' : Fin (M.K - 1 + 1) := ⟨k.val, by have := M.hK; omega⟩
    have h0 : shiftNodes M.hK M.nodes k'.castSucc = M.nodes k.castSucc := by
      simp only [shiftNodes_apply, k']; congr 1
    have h1 : shiftNodes M.hK M.nodes k'.succ = M.nodes k.succ := by
      simp only [shiftNodes_apply, k']; congr 1
    rw [periodicP1ShiftInterp_eq_on_Ico zero_lt_one _ _ u 0 k'
      (by rw [h0, h1]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩), add_zero, h0, h1]
  have hd_u : HasDerivAt (fun z ↦ endpointAffineInterp (M.nodes k.castSucc) (M.nodes k.succ) u
      (z - (m : ℝ))) (endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) u) x := by
    simpa [Function.comp_def] using (hasDerivAt_endpointAffineInterp (M.nodes k.castSucc)
      (M.nodes k.succ) u (x - (m : ℝ))).comp x ((hasDerivAt_id x).sub_const (m : ℝ))
  have hd_sum := ((hasDerivAt_id x).const_mul c).add hd_u
  rw [show c * 1 + endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) u =
      endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun z ↦ c * z + u z) by
    simp only [endpointSlope_apply]; field_simp [(sub_pos.mpr hlt).ne']; ring] at hd_sum
  exact hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) heq_on)

/-- Cell-wise decomposition of a continuum-bond integral for a piecewise-constant integrand. -/
theorem setIntegral_bondCont_cell_sum {N : ℕ} (M : QCMesh N) (b : Bond N)
    (g : ℝ → ℝ) (c : Fin M.K → ℝ)
    (hconst : ∀ m ∈ ({-1, 0, 1, 2} : Finset ℤ), ∀ k : Fin M.K,
      ∀ x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)), g x = c k) :
    (∫ x in bondIoo b ∩ M.contRegion, g x) =
      ∑ m ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ k : Fin M.K,
        c k * volume.real (bondIoo b ∩ M.contRegion ∩
          Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) := by
  let S := bondIoo b ∩ M.contRegion
  let I : Finset (ℤ × Fin M.K) := ({-1, 0, 1, 2} : Finset ℤ) ×ˢ (Finset.univ : Finset (Fin M.K))
  let cell : ℤ × Fin M.K → Set ℝ := fun p ↦
    S ∩ Ico (M.nodes p.2.castSucc + (p.1 : ℝ)) (M.nodes p.2.succ + (p.1 : ℝ))
  have hS_meas : MeasurableSet S := by
    rw [show S = bondIoo b ∩ M.contRegion from rfl, bondIoo_def]
    exact measurableSet_Ioo.inter M.measurableSet_contRegion
  have hS_eq : S = ⋃ p ∈ I, cell p := by
    ext x; simp only [mem_iUnion, exists_prop, cell, mem_inter_iff, I, Finset.mem_product,
      Finset.mem_univ, and_true]
    refine ⟨fun hx ↦ ?_, fun ⟨_, _, h, _⟩ ↦ h⟩
    have h0 : 0 ≤ bondLeft b := by
      rw [bondLeft_def]; exact mul_nonneg (Nat.cast_nonneg _) (atomSpacing_nonneg N)
    have hε1 : atomSpacing N ≤ 1 := by
      rw [atomSpacing_def]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr M.hN)
    have hhi := bondRight_le_one_add_atomSpacing M.hN b
    have hxb : x ∈ Ioo (bondLeft b) (bondRight b) := by rw [← bondIoo_def]; exact hx.1
    let m : ℤ := ⌊x - M.nodes 0⌋
    have hm_lo : -1 ≤ m := Int.le_floor.mpr (by push_cast; linarith [M.nodes_zero_le_zero, hxb.1])
    have hm_hi : m < 3 := Int.floor_lt.mpr (by push_cast; linarith [M.neg_one_lt_nodes_zero, hxb.2])
    have hm_mem : m ∈ ({-1, 0, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hsub := isStrictIntervalSubdivision_iff.mpr
      ⟨strictMono_shiftNodes M.hK M.strictMono, rfl, shiftNodes_period M.hK M.period_eq⟩
    have hxm : x - (m : ℝ) ∈ Ico (shiftNodes M.hK M.nodes 0)
        (shiftNodes M.hK M.nodes 0 + (1 - 0)) := by
      rw [show shiftNodes M.hK M.nodes 0 = M.nodes 0 by simp, sub_zero]
      exact ⟨by linarith [Int.floor_le (x - M.nodes 0)],
        by linarith [Int.lt_floor_add_one (x - M.nodes 0)]⟩
    obtain ⟨k', hk', -⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ico hxm
    let k : Fin M.K := ⟨k'.val, by have := M.hK; omega⟩
    have h0k : shiftNodes M.hK M.nodes k'.castSucc = M.nodes k.castSucc := by
      simp only [shiftNodes_apply, k]; congr 1
    have h1k : shiftNodes M.hK M.nodes k'.succ = M.nodes k.succ := by
      simp only [shiftNodes_apply, k]; congr 1
    rw [h0k, h1k] at hk'
    exact ⟨(m, k), hm_mem, hx, by linarith [hk'.1], by linarith [hk'.2]⟩
  have hdisj : Set.Pairwise (I : Set (ℤ × Fin M.K)) (Function.onFun Disjoint cell) := by
    intro p _ q _ hpq; rw [Function.onFun, disjoint_left]; rintro x ⟨_, hxp⟩ ⟨_, hxq⟩
    have hlt_per : ∀ r : ℤ × Fin M.K, M.nodes 0 + (r.1 : ℝ) ≤ M.nodes r.2.castSucc + (r.1 : ℝ) ∧
        M.nodes r.2.succ + (r.1 : ℝ) ≤ M.nodes 0 + ((r.1 + 1 : ℤ) : ℝ) := fun r ↦
      ⟨add_le_add_left (M.strictMono.monotone (Nat.zero_le _)) _, by
        push_cast; linarith [M.strictMono.monotone (Fin.le_last r.2.succ), M.period_eq]⟩
    rcases ne_or_eq p.1 q.1 with hne | heq
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((p.1 + 1 : ℤ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hlt
        linarith [hxp.2, hxq.1, (hlt_per p).2, (hlt_per q).1]
      · have hle : ((q.1 + 1 : ℤ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hgt
        linarith [hxq.2, hxp.1, (hlt_per q).2, (hlt_per p).1]
    · have hkne : p.2 ≠ q.2 := fun hk ↦ hpq (Prod.ext heq hk)
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : M.nodes p.2.succ ≤ M.nodes q.2.castSucc :=
          M.strictMono.monotone (Fin.le_iff_val_le_val.mpr hlt)
        rw [heq] at hxp; linarith [hxp.2, hxq.1]
      · have hle : M.nodes q.2.succ ≤ M.nodes p.2.castSucc :=
          M.strictMono.monotone (Fin.le_iff_val_le_val.mpr hgt)
        rw [heq] at hxp; linarith [hxq.2, hxp.1]
  have hae : ∀ p ∈ I, cell p =ᵐ[volume]
      S ∩ Ioo (M.nodes p.2.castSucc + (p.1 : ℝ)) (M.nodes p.2.succ + (p.1 : ℝ)) := fun p _ ↦
    ae_eq_set_inter .rfl Ioo_ae_eq_Ico.symm
  have hcell_eq : ∀ p ∈ I, IntegrableOn g (cell p) volume ∧
      (∫ x in cell p, g x) = c p.2 * volume.real
        (S ∩ Ioo (M.nodes p.2.castSucc + (p.1 : ℝ)) (M.nodes p.2.succ + (p.1 : ℝ))) := fun p hp ↦ by
    have hm : p.1 ∈ ({-1, 0, 1, 2} : Finset ℤ) := (Finset.mem_product.mp hp).1
    let U := S ∩ Ioo (M.nodes p.2.castSucc + (p.1 : ℝ)) (M.nodes p.2.succ + (p.1 : ℝ))
    have hfin : volume U ≠ ⊤ := ne_top_of_le_ne_top measure_Ioo_lt_top.ne
      (measure_mono inter_subset_right)
    have hintU : IntegrableOn g U volume :=
      (integrableOn_const (hs := hfin) (C := c p.2)).congr_fun
        (fun x hx ↦ (hconst p.1 hm p.2 x hx.2).symm) (hS_meas.inter measurableSet_Ioo)
    refine ⟨hintU.congr_set_ae (hae p hp), ?_⟩
    rw [setIntegral_congr_set (hae p hp),
      setIntegral_congr_fun (hS_meas.inter measurableSet_Ioo) (fun x hx ↦ hconst p.1 hm p.2 x hx.2),
      setIntegral_const, smul_eq_mul, mul_comm]
  change (∫ x in S, g x) = _
  rw [hS_eq, integral_biUnion_finset I (fun p _ ↦ hS_meas.inter measurableSet_Ico) hdisj
    (fun p hp ↦ (hcell_eq p hp).1), Finset.sum_congr rfl (fun p hp ↦ (hcell_eq p hp).2),
    Finset.sum_product]

/-- First-order variational optimality equation for a QC local minimizer with positive element
slopes (`\label{VariationalQC}`). -/
theorem qcVariationalEq {N : ℕ} {M : QCMesh N} {φ : ℝ → ℝ} {rStar F : ℝ} {f y_qc : ℝ → ℝ}
    (hφ : IsInteractionPotential φ rStar) (hy : IsQCSolution M φ F f y_qc)
    (hpos : ∀ x : ℝ, 0 < qcInterpDeriv M y_qc x) (hf : Function.Periodic f 1)
    {v_h : ℝ → ℝ} (hv : IsQCDisp M v_h) :
    qcStoredEnergyDeriv M φ y_qc v_h = qcExtPairing M f v_h := by
  obtain ⟨u_qc, hu_qc, hy_eq⟩ := (isQCDeform_def M F y_qc).mp hy.deform
  obtain ⟨δ, hδ, hmin⟩ := hy.local_min
  have hloc : IsLocalMin (fun t ↦ qcTotalEnergy M φ F f (fun x ↦ y_qc x + t * v_h x)) 0 := by
    let Mv := qcLinfSlope M v_h + 1
    have hMv : 0 < Mv := add_pos_of_nonneg_of_pos (qcLinfSlope_nonneg M v_h) zero_lt_one
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (div_pos hδ hMv)) (div_pos hδ hMv)] with t ht
    have hle : qcLinfSlope M (fun x ↦ t * v_h x) ≤ |t| * Mv := by
      rw [qcLinfSlope_def, ← Real.coe_toNNReal (|t| * Mv) (mul_nonneg (abs_nonneg t) hMv.le)]
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun k _ ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg t) hMv.le),
        show endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun x ↦ t * v_h x) =
          t * endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v_h by
          simp only [endpointSlope_apply]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_trans (abs_endpointSlope_le_qcLinfSlope M v_h k)
          (le_add_of_nonneg_right zero_le_one)) (abs_nonneg t)
    simpa using hmin (fun x ↦ t * v_h x) (hv.smul t)
      (lt_of_le_of_lt hle ((lt_div_iff₀ hMv).mp (abs_lt.mpr ht)))
  have hslope_pos : ∀ k : Fin M.K,
      0 < endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) y_qc := fun k ↦ by
    have hk_pos := hpos (M.nodes k.castSucc)
    have hy_lin : y_qc = fun z ↦ F * z + u_qc z := funext hy_eq
    rw [hy_lin, qcInterpDeriv_add_linear, (qcInterp_eq_periodicP1ShiftInterp M hu_qc.periodic).2]
      at hk_pos
    let k' : Fin (M.K - 1 + 1) := ⟨k.val, by have := M.hK; omega⟩
    have h0 : shiftNodes M.hK M.nodes k'.castSucc = M.nodes k.castSucc := by
      simp only [shiftNodes_apply, k']; congr 1
    have h1 : shiftNodes M.hK M.nodes k'.succ = M.nodes k.succ := by
      simp only [shiftNodes_apply, k']; congr 1
    have hlt := M.strictMono (Fin.castSucc_lt_succ (i := k))
    rw [periodicP1ShiftDeriv_eq_on_Ico zero_lt_one _ _ u_qc k'
      (by rw [h0, h1]; exact ⟨le_rfl, hlt⟩), h0, h1] at hk_pos
    rw [hy_lin, ← show F + endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) u_qc =
      endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) (fun z ↦ F * z + u_qc z) by
        simp only [endpointSlope_apply]; field_simp [(sub_pos.mpr hlt).ne']; ring]
    exact hk_pos
  have hmono_nodes : StrictMono (fun j : Fin (M.K + 1) ↦ y_qc (M.nodes j)) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      have hs := hslope_pos k
      rw [endpointSlope_apply, div_pos_iff_of_pos_right
        (sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := k))))] at hs
      linarith
  have hderiv_stored : HasDerivAt (fun t ↦ qcStoredEnergy M φ (fun x ↦ y_qc x + t * v_h x))
      (qcStoredEnergyDeriv M φ y_qc v_h) 0 := by
    simp only [qcStoredEnergy_def, qcStoredEnergyDeriv_def]
    refine HasDerivAt.fun_sum fun b _ ↦ HasDerivAt.add ?_ ?_
    · simp only [qcAtomBondEnergy_def]
      rcases lt_or_eq_of_le (bondAtomLeft_le_bondAtomRight M b) with hlt | heq
      · obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := bondAtomEndpoints_mem_range_nodes M b hlt
        have hy12 : y_qc (bondAtomLeft M b) < y_qc (bondAtomRight M b) := by
          rw [← hj₁, ← hj₂]; exact hmono_nodes (M.strictMono.lt_iff_lt.mp (by rwa [hj₁, hj₂]))
        have hpos_dq : 0 < (b.range : ℝ) *
            intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_qc :=
          mul_pos (Nat.cast_pos.mpr b.range_pos)
            (by rw [intervalDiffQuot_of_lt hlt]; exact div_pos (sub_pos.mpr hy12) (sub_pos.mpr hlt))
        simp_rw [show ∀ t, (b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b)
            (fun x ↦ y_qc x + t * v_h x) =
          (b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y_qc +
            t * ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h)
          from fun _ ↦ by simp only [intervalDiffQuot_of_lt hlt]; ring]
        refine ((hasDerivAt_comp_affine hφ hpos_dq).const_mul
          ((bondAtomRight M b - bondAtomLeft M b) / (b.range : ℝ))).congr_deriv ?_
        field_simp [Nat.cast_ne_zero.mpr b.range_pos.ne']
      · simp_rw [← heq, sub_self, zero_div, zero_mul]; exact hasDerivAt_const 0 0
    · simp only [qcContBondEnergy_def]
      let S : Fin M.K → ℝ := fun k ↦ endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) y_qc
      let D : Fin M.K → ℝ := fun k ↦ endpointSlope (M.nodes k.castSucc) (M.nodes k.succ) v_h
      have hval : ∀ t : ℝ, (∫ x in bondIoo b ∩ M.contRegion,
          φ ((b.range : ℝ) * deriv (fun z ↦ y_qc z + t * v_h z) x)) =
          ∑ m ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ k : Fin M.K,
            φ ((b.range : ℝ) * S k + t * ((b.range : ℝ) * D k)) * volume.real (bondIoo b ∩
              M.contRegion ∩ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :=
        fun t ↦ by
          have hut : IsQCDisp M (fun z ↦ u_qc z + t * v_h z) :=
            ⟨fun x ↦ by simp [hu_qc.periodic x, hv.periodic x],
              funext fun x ↦ by rw [qcInterp_add, qcInterp_smul, congrFun hu_qc.interp_eq x,
                congrFun hv.interp_eq x],
              by rw [intervalIntegral.integral_add
                (hu_qc.isH1Periodic.continuous.intervalIntegrable 0 1)
                ((hv.isH1Periodic.continuous.const_mul t).intervalIntegrable 0 1),
                intervalIntegral.integral_const_mul, hu_qc.integral_zero, hv.integral_zero]; ring⟩
          exact setIntegral_bondCont_cell_sum M b _ _ fun m _ k x hx ↦ by
            rw [show (fun z ↦ y_qc z + t * v_h z) = fun z ↦ F * z + (u_qc z + t * v_h z) from
                funext fun z ↦ by rw [hy_eq z]; ring,
              (hasDerivAt_qcAffine_on_cell M hut m k hx).deriv]
            congr 1; simp only [S, D, hy_eq, endpointSlope_apply]; ring
      have hdval : (∫ x in bondIoo b ∩ M.contRegion,
          deriv φ ((b.range : ℝ) * deriv y_qc x) * ((b.range : ℝ) * deriv v_h x)) =
          ∑ m ∈ ({-1, 0, 1, 2} : Finset ℤ), ∑ k : Fin M.K,
            (deriv φ ((b.range : ℝ) * S k) * ((b.range : ℝ) * D k)) * volume.real (bondIoo b ∩
              M.contRegion ∩ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :=
        setIntegral_bondCont_cell_sum M b _ _ fun m _ k x hx ↦ by
          have hy_fn : y_qc = fun z ↦ F * z + u_qc z := funext hy_eq
          have hv_fn : v_h = fun z ↦ (0 : ℝ) * z + v_h z := funext fun _ ↦ by ring
          have hdy : deriv y_qc x = S k := by
            have h := (hasDerivAt_qcAffine_on_cell M (c := F) hu_qc m k hx).deriv
            rwa [← hy_fn] at h
          have hdv : deriv v_h x = D k := by
            have h := (hasDerivAt_qcAffine_on_cell M (c := 0) hv m k hx).deriv; rwa [← hv_fn] at h
          rw [hdy, hdv]
      simp_rw [hval, hdval]
      refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_).const_mul _
      have hrS : 0 < (b.range : ℝ) * S k := mul_pos (Nat.cast_pos.mpr b.range_pos) (hslope_pos k)
      exact (hasDerivAt_comp_affine hφ hrS).mul_const _
  have hderiv_ext : HasDerivAt (fun t ↦ qcExtPairing M f (fun x ↦ (y_qc x + t * v_h x) - F * x))
      (qcExtPairing M f v_h) 0 := by
    have hpfu : Function.Periodic (fun z ↦ f z * u_qc z) 1 := fun z ↦ by
      simp [hf z, hu_qc.periodic z]
    have hpfv : Function.Periodic (fun z ↦ f z * v_h z) 1 := fun z ↦ by simp [hf z, hv.periodic z]
    have heq : ∀ t, qcExtPairing M f (fun x ↦ (y_qc x + t * v_h x) - F * x) =
        qcExtPairing M f u_qc + t * qcExtPairing M f v_h := fun t ↦ by
      rw [qcExtPairing_def, qcExtPairing_def, qcExtPairing_def]
      have hfun : (fun x ↦ qcInterp M (fun z ↦ f z * ((y_qc z + t * v_h z) - F * z)) x) =
          fun x ↦ qcInterp M (fun z ↦ f z * u_qc z) x +
            t * qcInterp M (fun z ↦ f z * v_h z) x := funext fun x ↦ by
        rw [show (fun z ↦ f z * ((y_qc z + t * v_h z) - F * z)) =
          fun z ↦ f z * u_qc z + t * (f z * v_h z) from funext fun z ↦ by rw [hy_eq z]; ring,
          qcInterp_add, qcInterp_smul]
      rw [hfun, intervalIntegral.integral_add
        ((isH1Periodic_qcInterp M hpfu).continuous.intervalIntegrable 0 1)
        (((isH1Periodic_qcInterp M hpfv).continuous.const_mul t).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    simp_rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (qcExtPairing M f v_h)).const_add
      (qcExtPairing M f u_qc)
  linarith [hloc.hasDerivAt_eq_zero (hderiv_stored.sub hderiv_ext)]

/-- Zero-mean space transfer operator `J_U : U → U_qc` (`\label{definitionJv}`). -/
def projAtomToQC {N : ℕ} (M : QCMesh N) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  qcInterp M u x -
    ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * u (M.nodes j.succ)
/-- Deformation transfer operator `J_U : Y → Y_qc` (`\label{definitionJy}`). -/
def projDeformAtomToQC {N : ℕ} (M : QCMesh N) (F : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  F * x + projAtomToQC M (fun t ↦ y t - F * t) x
/-- Zero-mean space transfer operator `J_{U_qc} : U_qc → U` (`\label{definitionJvh}`). -/
def projQCToAtom (N : ℕ) (u_h : ℝ → ℝ) (x : ℝ) : ℝ :=
  atomInterp N u_h x -
    atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), u_h ((ℓ : ℝ) * atomSpacing N)
/-- Deformation transfer operator `J_{U_qc} : Y_qc → Y` (`\label{definitionJhy}`). -/
def projDeformQCToAtom (N : ℕ) (F : ℝ) (y_h : ℝ → ℝ) (x : ℝ) : ℝ :=
  F * x + projQCToAtom N (fun t ↦ y_h t - F * t) x
theorem projAtomToQC_apply {N : ℕ} (M : QCMesh N) (u : ℝ → ℝ) (x : ℝ) :
    projAtomToQC M u x = qcInterp M u x -
      ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * u (M.nodes j.succ) := by rfl
theorem projDeformAtomToQC_apply {N : ℕ} (M : QCMesh N) (F : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    projDeformAtomToQC M F y x = F * x + projAtomToQC M (fun t ↦ y t - F * t) x := by rfl
theorem projDeformAtomToQC_eq_qcInterp_sub {N : ℕ} (M : QCMesh N) (F : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    projDeformAtomToQC M F y x = qcInterp M y x -
      ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) *
        (y (M.nodes j.succ) - F * M.nodes j.succ) := by
  have hq : qcInterp M y x = F * x + qcInterp M (fun t ↦ y t - F * t) x := by
    conv_lhs => rw [show y = fun t ↦ F * t + (y t - F * t) from funext fun _ ↦ by ring]
    exact qcInterp_add_linear M F _ x
  rw [hq, projDeformAtomToQC_apply, projAtomToQC_apply]; ring
theorem projQCToAtom_apply (N : ℕ) (u_h : ℝ → ℝ) (x : ℝ) :
    projQCToAtom N u_h x = atomInterp N u_h x -
      atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), u_h ((ℓ : ℝ) * atomSpacing N) := by rfl
theorem projDeformQCToAtom_apply (N : ℕ) (F : ℝ) (y_h : ℝ → ℝ) (x : ℝ) :
    projDeformQCToAtom N F y_h x = F * x + projQCToAtom N (fun t ↦ y_h t - F * t) x := by rfl
theorem projDeformQCToAtom_eq_atomInterp_sub (N : ℕ) (F : ℝ) (y_h : ℝ → ℝ) (x : ℝ) :
    projDeformQCToAtom N F y_h x = atomInterp N y_h x -
      atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (y_h ((ℓ : ℝ) * atomSpacing N) - F * ((ℓ : ℝ) * atomSpacing N)) := by
  have ha : atomInterp N y_h x = F * x + atomInterp N (fun t ↦ y_h t - F * t) x := by
    conv_lhs => rw [show y_h = fun t ↦ F * t + (y_h t - F * t) from funext fun _ ↦ by ring]
    exact atomInterp_add_linear N F _ x
  rw [ha, projDeformQCToAtom_apply, projQCToAtom_apply]; ring

/-- Space preservation: `J_U` maps `U` into `U_qc`. -/
theorem isQCDisp_projAtomToQC {N : ℕ} (M : QCMesh N) {u : ℝ → ℝ} (hu : IsAtomisticDisp N u) :
    IsQCDisp M (projAtomToQC M u) := by
  let C := ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * u (M.nodes j.succ)
  refine ⟨fun x ↦ by simp [projAtomToQC_apply, periodic_qcInterp M hu.periodic x], ?_, ?_⟩
  · ext x
    have hidem : qcInterp M (qcInterp M u) x = qcInterp M u x := by
      rw [(qcInterp_eq_periodicP1ShiftInterp M (periodic_qcInterp M hu.periodic)).1,
        periodicP1ShiftInterp_apply, add_zero]
      conv_rhs => rw [(qcInterp_eq_periodicP1ShiftInterp M hu.periodic).1,
        periodicP1ShiftInterp_apply, add_zero]
      let k := periodicCellIndex 0 1 (shiftNodes M.hK M.nodes)
        (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) x
      have hn0 : qcInterp M u (shiftNodes M.hK M.nodes k.castSucc) =
          u (shiftNodes M.hK M.nodes k.castSucc) := by
        rw [shiftNodes_apply]
        exact qcInterp_node_periodic M hu.periodic (k.castSucc.cast (by have := M.hK; omega))
      have hn1 : qcInterp M u (shiftNodes M.hK M.nodes k.succ) =
          u (shiftNodes M.hK M.nodes k.succ) := by
        rw [shiftNodes_apply]
        exact qcInterp_node_periodic M hu.periodic (k.succ.cast (by have := M.hK; omega))
      simp only [endpointAffineInterp_apply]; rw [hn0, hn1]
    rw [show projAtomToQC M u = fun z ↦ qcInterp M u z + (-C) from
      funext fun z ↦ by simp [projAtomToQC_apply, C, sub_eq_add_neg], qcInterp_add_const, hidem]
  · simp only [projAtomToQC_apply]
    rw [intervalIntegral.integral_sub
        ((isH1Periodic_qcInterp M hu.periodic).continuous.intervalIntegrable 0 1)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul,
      integral_qcInterp_eq_nodal_sum M hu.periodic, sub_self]

/-- Space preservation: `projDeformAtomToQC` maps `Y` into `Y_qc`. -/
theorem isQCDeform_projDeformAtomToQC {N : ℕ} (M : QCMesh N) {F : ℝ} {y : ℝ → ℝ}
    (hy : IsAtomisticDeform N F y) : IsQCDeform M F (projDeformAtomToQC M F y) :=
  (isQCDeform_def M F _).mpr ⟨projAtomToQC M (fun t ↦ y t - F * t),
    isQCDisp_projAtomToQC M (isAtomisticDeform_iff.mp hy),
    fun _ ↦ by simp [projDeformAtomToQC_apply]⟩

/-- Space preservation: `J_{U_qc}` maps `U_qc` into `U`. -/
theorem isAtomisticDisp_projQCToAtom {N : ℕ} {M : QCMesh N} {u_h : ℝ → ℝ} (hu : IsQCDisp M u_h) :
    IsAtomisticDisp N (projQCToAtom N u_h) := by
  let C := atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), u_h ((ℓ : ℝ) * atomSpacing N)
  refine ⟨M.hN, fun x ↦ by simp [projQCToAtom_apply, periodic_atomInterp N hu.periodic x], ?_, ?_⟩
  · ext x
    have hidem : atomInterp N (atomInterp N u_h) x = atomInterp N u_h x := by
      rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h M.hN.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h M.hN.ne', endpointAffineInterp_apply,
        endpointAffineInterp_apply, atomInterp_atom M.hN, atomInterp_atom M.hN]
    rw [show projQCToAtom N u_h = fun z ↦ atomInterp N u_h z + (-C) from
      funext fun z ↦ by simp [projQCToAtom_apply, C, sub_eq_add_neg], atomInterp_add_const, hidem]
  · simp only [projQCToAtom_apply]
    rw [intervalIntegral.integral_sub ((continuous_atomInterp M.hN u_h).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, one_smul,
      integral_atomInterp_eq_sum M.hN hu.periodic, sub_self]

/-- Space preservation: `projDeformQCToAtom` maps `Y_qc` into `Y`. -/
theorem isAtomisticDeform_projDeformQCToAtom {N : ℕ} {M : QCMesh N} {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) : IsAtomisticDeform N F (projDeformQCToAtom N F y_h) :=
  (isAtomisticDeform_def N F _).mpr ⟨projQCToAtom N (fun t ↦ y_h t - F * t),
    isAtomisticDisp_projQCToAtom (isQCDeform_iff.mp hy),
    fun _ ↦ by simp [projDeformQCToAtom_apply]⟩

/-- Total variational residual `R[v] = E'_a(J_{U_qc} y_qc)[v] - ⟨f, v⟩_ε`. -/
def totalResidual (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y_qc v : ℝ → ℝ) : ℝ :=
  atomStoredEnergyDeriv N φ (projDeformQCToAtom N F y_qc) v - atomExtPairing N f v
/-- Stored-energy modelling residual `E'_a(J_{U_qc} y_qc)[v] - E'_{qc}(y_qc)[J_U v]`. -/
def storedEnergyResidual {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (y_qc v : ℝ → ℝ) : ℝ :=
  atomStoredEnergyDeriv N φ (projDeformQCToAtom N F y_qc) v -
    qcStoredEnergyDeriv M φ y_qc (projAtomToQC M v)
/-- External-force discretization residual `⟨f, J_U v⟩_h - ⟨f, v⟩_ε`. -/
def externalForceResidual {N : ℕ} (M : QCMesh N) (f v : ℝ → ℝ) : ℝ :=
  qcExtPairing M f (projAtomToQC M v) - atomExtPairing N f v
theorem totalResidual_def (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y_qc v : ℝ → ℝ) :
    totalResidual N φ F f y_qc v =
      atomStoredEnergyDeriv N φ (projDeformQCToAtom N F y_qc) v - atomExtPairing N f v := by rfl
theorem storedEnergyResidual_def {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ) (y_qc v : ℝ → ℝ) :
    storedEnergyResidual M φ F y_qc v = atomStoredEnergyDeriv N φ (projDeformQCToAtom N F y_qc) v -
      qcStoredEnergyDeriv M φ y_qc (projAtomToQC M v) := by rfl
theorem externalForceResidual_def {N : ℕ} (M : QCMesh N) (f v : ℝ → ℝ) :
    externalForceResidual M f v = qcExtPairing M f (projAtomToQC M v) - atomExtPairing N f v := by
  rfl

/-- Exact residual decomposition `R[v] = storedEnergyResidual + externalForceResidual` at any QC
solution `y_qc` with positive slopes (`\label{definitionTotalResidual}`). -/
theorem totalResidual_eq_add {N : ℕ} {M : QCMesh N} {φ : ℝ → ℝ} {rStar F : ℝ} {f y_qc : ℝ → ℝ}
    (hφ : IsInteractionPotential φ rStar) (hy : IsQCSolution M φ F f y_qc)
    (hpos : ∀ x : ℝ, 0 < qcInterpDeriv M y_qc x) (hf : Function.Periodic f 1)
    {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    totalResidual N φ F f y_qc v =
      storedEnergyResidual M φ F y_qc v + externalForceResidual M f v := by
  rw [totalResidual_def, storedEnergyResidual_def, externalForceResidual_def,
    qcVariationalEq hφ hy hpos hf (isQCDisp_projAtomToQC M hv)]; ring

/-- `U^{1,2}` Sobolev norm `‖v'‖_{L²([0, 1])}` on `U`. -/
def atomH1Norm (N : ℕ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (atomInterpDeriv N v x) ^ 2)
/-- Dual Sobolev norm `‖T‖_{U^{-1,2}}` defined on the closed unit ball `{v ∈ U | ‖v‖_{U^{1,2}} ≤ 1}`
(agrees with the unit-sphere supremum for `2 ≤ N` and equals `0` for `N = 1`). -/
def dualH1Norm (N : ℕ) (T : (ℝ → ℝ) → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v ≤ 1 ∧ T v = r }
theorem atomH1Norm_def (N : ℕ) (v : ℝ → ℝ) :
    atomH1Norm N v = Real.sqrt (∫ x in (0 : ℝ)..1, (atomInterpDeriv N v x) ^ 2) := by rfl
theorem dualH1Norm_def (N : ℕ) (T : (ℝ → ℝ) → ℝ) : dualH1Norm N T =
    sSup { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v ≤ 1 ∧ T v = r } := by rfl
theorem atomH1Norm_nonneg (N : ℕ) (v : ℝ → ℝ) : 0 ≤ atomH1Norm N v := Real.sqrt_nonneg _
theorem atomH1Norm_eq_atomL2Norm {N : ℕ} (hN : 0 < N) (v : ℝ → ℝ) :
    atomH1Norm N v = atomL2Norm N (atomStrain N (atomVec N v)) := by
  rw [atomH1Norm_def, atomL2Norm_def, integral_atomInterpDeriv_sq_eq_atomL2NormSq hN v]
theorem isAtomisticDisp_zero {N : ℕ} (hN : 0 < N) : IsAtomisticDisp N (fun _ ↦ 0) :=
  ⟨hN, fun _ ↦ rfl, funext fun x ↦ by simpa using atomInterp_smul N 0 (fun _ ↦ (1 : ℝ)) x, by simp⟩

private lemma atomH1Norm_smul {N : ℕ} (hN : 0 < N) (c : ℝ) (v : ℝ → ℝ) :
    atomH1Norm N (fun x ↦ c * v x) = |c| * atomH1Norm N v := by
  rw [atomH1Norm_eq_atomL2Norm hN, atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, atomL2Norm_def,
    atomL2NormSq_def, atomL2NormSq_def]
  simp_rw [show ∀ ℓ, atomSpacing N * (atomStrain N (atomVec N (fun x ↦ c * v x)) ℓ) ^ 2 =
      c ^ 2 * (atomSpacing N * (atomStrain N (atomVec N v) ℓ) ^ 2) from fun _ ↦ by
    simp only [atomStrain_apply, atomVec_apply]; ring,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma eq_zero_of_atomH1Norm_eq_zero {N : ℕ} {v : ℝ → ℝ} (hv : IsAtomisticDisp N v)
    (h0 : atomH1Norm N v = 0) : v = fun _ ↦ 0 := by
  have hN := hv.pos
  have hsq0 : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      atomSpacing N * (atomStrain N (atomVec N v) ℓ) ^ 2) = 0 := by
    rw [atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, atomL2NormSq_def] at h0
    exact (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _))).mp h0
  have hdiff : ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomVec N v ℓ = atomVec N v (ℓ - 1) :=
    fun ℓ hℓ ↦ by
      have hst : atomStrain N (atomVec N v) ℓ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (atomSpacing_nonneg N)
          (sq_nonneg (atomStrain N (atomVec N v) j))).mp hsq0 ℓ hℓ)).resolve_left
        (atomSpacing_pos hN).ne')
      rw [atomStrain_apply, div_eq_zero_iff] at hst
      linarith [hst.resolve_right (atomSpacing_pos hN).ne']
  have hnat : ∀ n : ℕ, n ≤ N → v ((n : ℝ) * atomSpacing N) = v 0 := by
    intro n hn; induction n with
    | zero => simp
    | succ k ih =>
      have hk := hdiff ((k : ℤ) + 1) (by simp only [Finset.mem_Icc]; omega)
      simp only [atomVec_apply, add_sub_cancel_right] at hk
      rw [← ih (by omega)]; simpa [Int.cast_add, Nat.cast_add] using hk
  have hv01 : ∀ x ∈ Ico (0 : ℝ) 1, v x = v 0 := fun x hx ↦ by
    have hε := atomSpacing_pos hN
    let ℓ : ℤ := ⌊x / atomSpacing N⌋
    have hℓ0 : 0 ≤ ℓ := Int.floor_nonneg.mpr (div_nonneg hx.1 hε.le)
    have hℓN : ℓ < (N : ℤ) := Int.floor_lt.mpr (by
      rw [div_lt_iff₀ hε, Int.cast_natCast, mul_atomSpacing_cancel hN]; exact hx.2)
    have hℓ_eq : (ℓ.toNat : ℤ) = ℓ := Int.toNat_of_nonneg hℓ0
    have h1 : v ((ℓ : ℝ) * atomSpacing N) = v 0 := by
      rw [← hℓ_eq, Int.cast_natCast]; exact hnat ℓ.toNat (by omega)
    have h2 : v (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) = v 0 := by
      rw [show ((ℓ + 1 : ℤ) : ℝ) = ((ℓ.toNat + 1 : ℕ) : ℝ) by
        rw [← hℓ_eq]; push_cast; rfl]
      exact hnat (ℓ.toNat + 1) (by omega)
    conv_lhs => rw [← hv.interp_eq]
    rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne', endpointAffineInterp_apply]
    change v ((ℓ : ℝ) * atomSpacing N) + _ = _; rw [h1, h2]; ring
  have hv_all : ∀ x : ℝ, v x = v 0 := fun x ↦ by
    have hp := hv.periodic.int_mul ⌊x⌋ (x - ⌊x⌋); simp only [mul_one, sub_add_cancel] at hp
    rw [hp]
    exact hv01 _ ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hint0 := hv.integral_zero
  rw [show v = fun _ ↦ v 0 from funext hv_all, intervalIntegral.integral_const, sub_zero,
    one_smul] at hint0
  exact funext fun x ↦ (hv_all x).trans hint0

theorem dualH1Norm_le_of_bound {N : ℕ} (hN : 0 < N) {T : (ℝ → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : ℝ → ℝ, IsAtomisticDisp N v → T v ≤ C * atomH1Norm N v) :
    dualH1Norm N T ≤ C := by
  rw [dualH1Norm_def]
  refine csSup_le ⟨T (fun _ ↦ 0), fun _ ↦ 0, isAtomisticDisp_zero hN, ?_, rfl⟩
    fun _ ⟨v, hv, hle1, hTv⟩ ↦ hTv ▸ le_trans (hbound v hv) (mul_le_of_le_one_right hC hle1)
  rw [atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, atomL2NormSq_def]
  simp [atomStrain_apply, atomVec_apply]

/-- Operator bound `|T v| ≤ dualH1Norm N T * atomH1Norm N v` for bounded scalar-homogeneous `T`. -/
theorem abs_apply_le_dualH1Norm_mul {N : ℕ} {T : (ℝ → ℝ) → ℝ}
    (hT : ∀ (c : ℝ) (v : ℝ → ℝ), T (fun x ↦ c * v x) = c * T v)
    (hbdd : BddAbove { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v ≤ 1 ∧ T v = r })
    {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    |T v| ≤ dualH1Norm N T * atomH1Norm N v := by
  have hN := hv.pos
  rcases eq_or_lt_of_le (atomH1Norm_nonneg N v) with hn0 | hpos
  · have hv0 := eq_zero_of_atomH1Norm_eq_zero hv hn0.symm
    rw [← hn0, mul_zero, hv0, show T (fun _ ↦ 0) = 0 by simpa using hT 0 (fun _ ↦ 0), abs_zero]
  · have hside : ∀ s : ℝ, |s| = 1 → T (fun x ↦ s * v x) ≤ dualH1Norm N T * atomH1Norm N v := by
      intro s hs; let w := fun x ↦ (s * (atomH1Norm N v)⁻¹) * v x
      have hnw : atomH1Norm N w ≤ 1 := by
        dsimp only [w]
        rw [atomH1Norm_smul hN, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      have hTw : T w ≤ dualH1Norm N T := by
        rw [dualH1Norm_def]; exact le_csSup hbdd ⟨w, hv.smul _, hnw, rfl⟩
      rw [show T (fun x ↦ s * v x) = atomH1Norm N v * T w by
        dsimp only [w]; rw [hT, hT]; field_simp [hpos.ne'], mul_comm]
      exact mul_le_mul_of_nonneg_right hTw hpos.le
    rw [abs_le]; refine ⟨?_, by simpa using hside 1 (by simp)⟩
    have hneg := hside (-1) (by simp); rw [hT (-1) v] at hneg; linarith

/-- Unit-sphere equivalence `dualH1Norm N T = sup_{v ∈ U, ‖v‖_{U^{1,2}} = 1} T[v]` (`2 ≤ N`). -/
theorem dualH1Norm_eq_sSup_unitSphere {N : ℕ} (hN2 : 2 ≤ N) {T : (ℝ → ℝ) → ℝ}
    (hT : ∀ (c : ℝ) (v : ℝ → ℝ), T (fun x ↦ c * v x) = c * T v) :
    dualH1Norm N T =
      sSup { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v = 1 ∧ T v = r } := by
  have hN : 0 < N := by omega
  let S_ball := { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v ≤ 1 ∧ T v = r }
  let S_sph := { r : ℝ | ∃ v : ℝ → ℝ, IsAtomisticDisp N v ∧ atomH1Norm N v = 1 ∧ T v = r }
  have hsub : S_sph ⊆ S_ball := fun _ ⟨v, hv, heq, hTv⟩ ↦ ⟨v, hv, heq.le, hTv⟩
  have hex_unit : ∃ w₀ : ℝ → ℝ, IsAtomisticDisp N w₀ ∧ atomH1Norm N w₀ = 1 := by
    let ub : ℤ → ℝ := fun ℓ ↦ if ℓ % (N : ℤ) = 0 then 1 else if ℓ % (N : ℤ) = 1 then -1 else 0
    let v₀ : ℝ → ℝ := atomInterp N (fun x ↦ ub ⌊x / atomSpacing N⌋)
    have hv₀_vec : atomVec N v₀ = ub := funext fun ℓ ↦ by
      rw [atomVec_apply]
      change atomInterp N (fun x ↦ ub ⌊x / atomSpacing N⌋) ((ℓ : ℝ) * atomSpacing N) = ub ℓ
      rw [atomInterp_atom hN, mul_div_cancel_right₀ _ (atomSpacing_pos hN).ne', Int.floor_intCast]
    have hv₀_p1 : atomInterp N v₀ = v₀ := funext fun x ↦ by
      change atomInterp N (atomInterp N (fun x ↦ ub ⌊x / atomSpacing N⌋)) x =
        atomInterp N (fun x ↦ ub ⌊x / atomSpacing N⌋) x
      rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne', endpointAffineInterp_apply,
        endpointAffineInterp_apply, atomInterp_atom hN, atomInterp_atom hN]
    have h1m : (1 : ℤ) % (N : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one (by omega)
    have hub1 : ub 1 = -1 := by simp only [ub, h1m, one_ne_zero, ↓reduceIte]
    have hub_disp : IsDiscreteAtomDisp N ub := by
      refine ⟨hN, fun ℓ ↦ by simp [ub, Int.add_emod_right], ?_⟩
      rw [show Finset.Icc (1 : ℤ) (N : ℤ) =
            insert (1 : ℤ) (insert (N : ℤ) (Finset.Ioo (1 : ℤ) (N : ℤ)))
          by ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_eq_zero]
      · have hubN : ub N = 1 := by simp only [ub, Int.emod_self, ↓reduceIte]
        rw [hub1, hubN]; ring
      · intro m hm; simp only [Finset.mem_Ioo] at hm
        have hm_mod : m % (N : ℤ) = m := Int.emod_eq_of_lt (by omega) hm.2
        simp only [ub, hm_mod, show m ≠ 0 by omega, show m ≠ 1 by omega, ↓reduceIte]
    have hv₀ := (isAtomisticDisp_iff_isDiscreteAtomDisp hv₀_p1).mpr (hv₀_vec.symm ▸ hub_disp)
    have hpos_v₀ : 0 < atomH1Norm N v₀ := by
      rw [atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, Real.sqrt_pos, atomL2NormSq_def, hv₀_vec]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _))
        (show (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) by simp; omega))
      have hub0 : ub 0 = 1 := by simp only [ub, Int.zero_emod, ↓reduceIte]
      rw [show atomStrain N ub 1 = (-2 : ℝ) / atomSpacing N by
        rw [atomStrain_apply, sub_self, hub1, hub0]; ring]
      exact mul_pos (atomSpacing_pos hN)
        (sq_pos_of_ne_zero (div_ne_zero (by norm_num) (atomSpacing_pos hN).ne'))
    exact ⟨_, hv₀.smul _, by
      rw [atomH1Norm_smul hN, abs_of_pos (inv_pos.mpr hpos_v₀), inv_mul_cancel₀ hpos_v₀.ne']⟩
  obtain ⟨w₀, hw₀, hnw₀⟩ := hex_unit
  have hball_le : ∀ B : ℝ, (∀ r ∈ S_sph, r ≤ B) → ∀ r ∈ S_ball, r ≤ B := by
    intro B hB r ⟨v, hv, hle1, hr⟩; subst hr
    have hB0 : 0 ≤ B := by
      have h1 := hB (T w₀) ⟨w₀, hw₀, hnw₀, rfl⟩
      have h2 := hB (T (fun x ↦ (-1 : ℝ) * w₀ x))
        ⟨_, hw₀.smul (-1), by rw [atomH1Norm_smul hN]; simp [hnw₀], rfl⟩
      rw [hT (-1) w₀] at h2; linarith
    rcases eq_or_lt_of_le (atomH1Norm_nonneg N v) with hn0 | hpos
    · rw [eq_zero_of_atomH1Norm_eq_zero hv hn0.symm,
        show T (fun _ ↦ 0) = 0 by simpa using hT 0 (fun _ ↦ 0)]; exact hB0
    · let w := fun x ↦ (atomH1Norm N v)⁻¹ * v x
      have hTw : T w ≤ B := hB (T w) ⟨w, hv.smul _, by
        dsimp only [w]; rw [atomH1Norm_smul hN, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne'], rfl⟩
      rw [show v = fun x ↦ atomH1Norm N v * w x from
        funext fun x ↦ by dsimp only [w]; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul],
        hT (atomH1Norm N v) w]
      rcases le_or_gt (T w) 0 with hneg | hgt
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hpos.le hneg) hB0
      · exact le_trans (mul_le_of_le_one_left hgt.le hle1) hTw
  rw [dualH1Norm_def]
  by_cases hbdd : BddAbove S_sph
  · obtain ⟨B, hB⟩ := hbdd; have hne_sph : S_sph.Nonempty := ⟨T w₀, w₀, hw₀, hnw₀, rfl⟩
    exact le_antisymm
      (csSup_le (hne_sph.mono hsub) (hball_le (sSup S_sph) fun r hr ↦ le_csSup ⟨B, hB⟩ hr))
      (csSup_le_csSup ⟨B, hball_le B hB⟩ hne_sph hsub)
  · rw [Real.sSup_of_not_bddAbove (fun hb ↦ hbdd (hb.mono hsub)), Real.sSup_of_not_bddAbove hbdd]

end Papers.arxiv_1112_5480

end
