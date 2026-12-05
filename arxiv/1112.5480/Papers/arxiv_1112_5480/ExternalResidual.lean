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

public import Papers.arxiv_1112_5480.QuadratureError
public import Papers.arxiv_1112_5480.RefinedPairingError

/-!
# A Posteriori Estimate of the External-Force Discretization Residual

Formalizes Theorem 5 (Section 3.3, Eq. (3.51)) bounding the external-force
discretization residual `‖⟨f, J_U ·⟩_h - ⟨f, ·⟩_ε‖_{U^{-1,2}}` in terms of the four-term
additive bound and the repaired element-wise `ℓ²` estimator `externalResidualEstimator` from Hao
Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic
Chain* (`arXiv:1112.5480v1`, Section 3.3, lines 1317–1363), under standard Lean axioms.

## Main declarations

* `extResidualTerm1`, `extResidualTerm2`, `extResidualTerm3`, `extResidualTerm4`,
  `externalForceResidual_le_sum`, `dualH1Norm_externalForceResidual_le_sum`.
* `extEndpointWeight`, `externalElemIndicatorSq`, `externalResidualEstimator`,
  `dualH1Norm_externalForceResidual_le`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  Theorem 5 (lines 1317–1363).

## Formalization Notes

* Refuted in `ExternalCounterexample.lean`: `APosteriori.tex` lines 1322–1333 omits the 4-term
  Cauchy–Schwarz scaling factor `2` (`√4`), writes a non-homogeneous degree-4 boundary term
  `(1/128)[ε^3 (f')^2 + ...]^2`, and indexes `\hat{h}_{k+1}` instead of `\hat{h}_k`.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-- First additive term in the external-force residual bound (`Lemma 2` contribution):
`(1 / 8) * ε^2 * (∑_{k ∈ K_U} ε (f'_{ℓ_k + 1})^2)^{1/2}`. -/
def extResidualTerm1 {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) : ℝ :=
  (1 / 8) * (atomSpacing N) ^ 2 * Real.sqrt (∑ k ∈ nonAlignedQCNodes M,
    atomSpacing N * (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2)

/-- Definitional expansion of `extResidualTerm1`. -/
theorem extResidualTerm1_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    extResidualTerm1 M f = (1 / 8) * (atomSpacing N) ^ 2 * Real.sqrt (∑ k ∈ nonAlignedQCNodes M,
      atomSpacing N * (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ extResidualTerm1 M f`. -/
theorem extResidualTerm1_nonneg {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    0 ≤ extResidualTerm1 M f := by
  rw [extResidualTerm1_def]; positivity

/-- Second additive term in the external-force residual bound (`Lemma 3` contribution):
`(∑_{k ∈ K_c} \tilde{h}_k^2 ‖f^r‖²_{ℓ²_{ε̄^r}(D²_k)})^{1/2}`. -/
def extResidualTerm2 {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ continuumElements M, (tildeH M k) ^ 2 *
    ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2)

/-- Definitional expansion of `extResidualTerm2`. -/
theorem extResidualTerm2_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    extResidualTerm2 M f = Real.sqrt (∑ k ∈ continuumElements M, (tildeH M k) ^ 2 *
      ∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ extResidualTerm2 M f`. -/
theorem extResidualTerm2_nonneg {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    0 ≤ extResidualTerm2 M f := Real.sqrt_nonneg _

/-- Third additive term in the external-force residual bound (`Lemma 4`, second-difference part):
`(1 / 8) * ((n ε)^4 ∑_{k ∈ K_c} \hat{h}_k^4 ‖(f^r)''‖²_{ℓ²_{ε̄^r}(D²_k)})^{1/2}`. -/
def extResidualTerm3 {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) : ℝ :=
  (1 / 8) * Real.sqrt (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
    ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
      ∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2)

/-- Definitional expansion of `extResidualTerm3`. -/
theorem extResidualTerm3_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    extResidualTerm3 M f = (1 / 8) * Real.sqrt (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
      ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
        ∑ j ∈ elemInteriorRefinedNodes M k,
          refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ extResidualTerm3 M f`. -/
theorem extResidualTerm3_nonneg {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    0 ≤ extResidualTerm3 M f := by
  rw [extResidualTerm3_def]; positivity

/-- Fourth additive term in the external-force residual bound (`Lemma 4`, first-difference part):
`(∑_{k ∈ K_c} \hat{h}_k^4 ‖(f^r)'‖²_{ℓ²_{ε^r}(D¹_k)})^{1/2}`. -/
def extResidualTerm4 {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
    ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2)

/-- Definitional expansion of `extResidualTerm4`. -/
theorem extResidualTerm4_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    extResidualTerm4 M f = Real.sqrt (∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
      ∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2) := by rfl

/-- Nonnegativity `0 ≤ extResidualTerm4 M f`. -/
theorem extResidualTerm4_nonneg {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    0 ≤ extResidualTerm4 M f := Real.sqrt_nonneg _

/-- Pointwise test-function bound for `externalForceResidual M f v` in terms of the four
additive terms and `atomH1Norm N v`. -/
theorem externalForceResidual_le_sum {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {f v : ℝ → ℝ} (hf : IsAtomisticDisp N f) (hv : IsAtomisticDisp N v) :
    externalForceResidual M f v ≤
      (extResidualTerm1 M f + extResidualTerm2 M f + extResidualTerm3 M f +
        extResidualTerm4 M f) * atomH1Norm N v := by
  have hN := M.hN
  let C : ℝ := ∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * v (M.nodes j.succ)
  let w : ℝ → ℝ := fun x ↦ v x - C
  have hw_per : Function.Periodic w 1 := fun x ↦ by simp [w, hv.periodic x]
  have hw_p1 : atomInterp N w = w := funext fun x ↦ by
    simp only [w, sub_eq_add_neg, atomInterp_add_const, congrFun hv.interp_eq x]
  have hqw_eq : qcInterp M w = projAtomToQC M v := funext fun x ↦ by
    simp only [w, sub_eq_add_neg, qcInterp_add_const, projAtomToQC_apply, C]
  have hw_h_mean : (∫ x in (0 : ℝ)..1, qcInterp M w x) = 0 := by
    rw [hqw_eq]; exact (isQCDisp_projAtomToQC M hv).integral_zero
  have hpairing_w : atomExtPairing N f w = atomExtPairing N f v := by
    have hf_disc := (isAtomisticDisp_iff_isDiscreteAtomDisp hf.interp_eq).mp hf
    rw [atomExtPairing_eq_sum hN hf.periodic hw_per,
      atomExtPairing_eq_sum hN hf.periodic hv.periodic]
    have hdiff : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        atomSpacing N * atomVec N f ℓ * atomVec N w ℓ) -
        ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        atomSpacing N * atomVec N f ℓ * atomVec N v ℓ =
        (-C) * (atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomVec N f ℓ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [atomVec_apply, w]; ring
    rw [hf_disc.sum_zero, mul_zero] at hdiff; linarith
  have hw_norm : atomL2Norm N (atomStrain N (atomVec N w)) = atomH1Norm N v := by
    rw [atomH1Norm_eq_atomL2Norm hN v]; congr 1; ext ℓ
    simp only [atomStrain_apply, atomVec_apply, w]; ring
  have hsplit : externalForceResidual M f v =
      (refinedPairing M f w - atomExtPairing N f w) +
        (refinedPairing M f (qcInterp M w) - refinedPairing M f w) +
        (qcExtPairing M f (qcInterp M w) - refinedPairing M f (qcInterp M w)) := by
    rw [externalForceResidual_def, ← hqw_eq, ← hpairing_w]
    exact qcExtPairing_sub_atomExtPairing_eq_split M f w (qcInterp M w)
  have h1 := (le_abs_self _).trans
    (abs_refinedPairing_sub_atomExtPairing_le M halign hf.periodic hf.interp_eq hw_per hw_p1)
  have h2 := (le_abs_self _).trans (abs_refinedPairing_qcInterp_sub_le M hf.periodic hw_per hw_p1)
  have h3 := qcExtPairing_sub_refinedPairing_le M hf.periodic hw_per hw_p1 hw_h_mean
  rw [← extResidualTerm1_def, hw_norm] at h1
  rw [← extResidualTerm2_def, hw_norm] at h2
  rw [← extResidualTerm3_def, ← extResidualTerm4_def, hw_norm] at h3
  rw [hsplit]; linarith

/-- Sharp four-term additive bound for the external-force discretization residual in `U^{-1,2}`
(`\label{Theo:RisidualExternalForce}`): under `M.AtomInteriorAligned` and `IsAtomisticDisp N f`,
`‖⟨f, J_U ·⟩_h - ⟨f, ·⟩_ε‖_{U^{-1,2}} ≤ extResidualTerm1 M f + extResidualTerm2 M f +`
`extResidualTerm3 M f + extResidualTerm4 M f`. -/
theorem dualH1Norm_externalForceResidual_le_sum {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) {f : ℝ → ℝ} (hf : IsAtomisticDisp N f) :
    dualH1Norm N (externalForceResidual M f) ≤
      extResidualTerm1 M f + extResidualTerm2 M f + extResidualTerm3 M f +
        extResidualTerm4 M f := by
  have hsum_nn : 0 ≤ extResidualTerm1 M f + extResidualTerm2 M f +
      extResidualTerm3 M f + extResidualTerm4 M f :=
    add_nonneg (add_nonneg (add_nonneg (extResidualTerm1_nonneg M f)
      (extResidualTerm2_nonneg M f)) (extResidualTerm3_nonneg M f)) (extResidualTerm4_nonneg M f)
  exact dualH1Norm_le_of_bound M.hN hsum_nn fun _ hv ↦
    externalForceResidual_le_sum M halign hf hv

private lemma nonAligned_nonContinuum_succ_mem_continuum {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) {p : Fin M.K}
    (hp : p ∈ nonAlignedQCNodes M) (hnc : ¬ M.isContinuumElem p) :
    ∃ (k : Fin M.K), k ∈ continuumElements M ∧ 0 < k.val ∧ k.val = p.val + 1 := by
  rw [M.isContinuumElem_def, not_not, M.isAtomElem_def] at hnc
  rcases hnc with ⟨i, hi1, hi2⟩
  have hna := mem_nonAlignedQCNodes_iff.mp hp
  have hp_eq_ra : p.succ = M.Ra i := by
    rcases lt_or_eq_of_le (show p.succ.val ≤ (M.Ra i).val by simp only [Fin.val_succ]; exact hi2)
      with hlt | heq
    · exact absurd ((QCMesh.isNodeAtomAligned_def M p.succ).mpr
        ((QCMesh.atomInteriorAligned_def M).mp halign i p.succ
          (by simp only [Fin.val_succ]; omega) hlt)) hna
    · exact Fin.ext heq
  have hpk_lt : p.val + 1 < M.K := by
    have := M.Ra_lt_K i; rw [← hp_eq_ra] at this; simpa only [Fin.val_succ] using this
  let k : Fin M.K := ⟨p.val + 1, hpk_lt⟩
  have hk_cont : M.isContinuumElem k := by
    rw [M.isContinuumElem_def, M.isAtomElem_def]; rintro ⟨j, hj1, hj2⟩
    have hra : (M.Ra i).val = p.val + 1 := by rw [← hp_eq_ra]; simp only [Fin.val_succ]
    change (M.La j).val ≤ p.val + 1 at hj1
    change p.val + 1 + 1 ≤ (M.Ra j).val at hj2
    rcases lt_trichotomy j i with hji | rfl | hij
    · have := M.Ra_lt_La hji; omega
    · omega
    · have := M.Ra_lt_La hij; omega
  exact ⟨k, mem_continuumElements_iff.mpr hk_cont, Nat.succ_pos _, rfl⟩

/-- Non-aligned boundary-node weight distributed onto continuum element `k ∈ continuumElements M`:
sums `(1 / 64) * ε^5 * (f'_{ℓ_p + 1})^2` for `p = k` (if `k ∈ nonAlignedQCNodes M`) and for the
preceding atomistic endpoint `p = k - 1` (if `0 < k.val`, `k - 1 ∈ nonAlignedQCNodes M`, and
`¬ M.isContinuumElem (k - 1)`). -/
def extEndpointWeight {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (k : Fin M.K) : ℝ :=
  (if k ∈ nonAlignedQCNodes M then
      (1 / 64) * (atomSpacing N) ^ 5 *
        (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2
    else 0) +
  (if h0 : 0 < k.val then
      let pk : Fin M.K := ⟨k.val - 1, by omega⟩
      @ite _ (pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk) (Classical.propDecidable _)
        ((1 / 64) * (atomSpacing N) ^ 5 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M pk.succ + 1)) ^ 2) 0
    else 0)

/-- Definitional expansion of `extEndpointWeight`. -/
theorem extEndpointWeight_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (k : Fin M.K) :
    extEndpointWeight M f k =
      (if k ∈ nonAlignedQCNodes M then
          (1 / 64) * (atomSpacing N) ^ 5 *
            (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2
        else 0) +
      (if h0 : 0 < k.val then
          let pk : Fin M.K := ⟨k.val - 1, by omega⟩
          @ite _ (pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk) (Classical.propDecidable _)
            ((1 / 64) * (atomSpacing N) ^ 5 *
              (atomStrain N (atomVec N f) (nodeAtomIndex M pk.succ + 1)) ^ 2) 0
        else 0) := by rfl

/-- Elementwise squared external-force error indicator `(η_k^f)^2` on continuum element `k`
(Theorem 5, `\label{Theo:RisidualExternalForce}`, with homogeneous `ε^5 (f')^2` boundary term and
consistent element index `hatHSq M k`). -/
def externalElemIndicatorSq {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (k : Fin M.K) : ℝ :=
  extEndpointWeight M f k +
    (tildeH M k) ^ 2 *
      (∑ j ∈ elemInteriorRefinedNodes M k, refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) +
    (1 / 64) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 * (hatHSq M k) ^ 2 *
      (∑ j ∈ elemInteriorRefinedNodes M k,
        refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
    (hatHSq M k) ^ 2 *
      (∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2)

/-- Definitional expansion of `externalElemIndicatorSq`. -/
theorem externalElemIndicatorSq_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (k : Fin M.K) :
    externalElemIndicatorSq M f k =
      extEndpointWeight M f k +
        (tildeH M k) ^ 2 *
          (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) +
        (1 / 64) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 * (hatHSq M k) ^ 2 *
          (∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
        (hatHSq M k) ^ 2 *
          (∑ e ∈ elemRefinedEdges M k, refinedStep M e * (refinedFirstDeriv M f e) ^ 2) := by rfl

/-- Repaired elementwise `ℓ²` external-force residual estimator `2 * (∑_{k ∈ K_c} (η_k^f)^2)^{1/2}`
for Theorem 5 (`\label{Theo:RisidualExternalForce}`). -/
def externalResidualEstimator {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (∑ k ∈ continuumElements M, externalElemIndicatorSq M f k)

/-- Definitional expansion of `externalResidualEstimator`. -/
theorem externalResidualEstimator_def {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) :
    externalResidualEstimator M f =
      2 * Real.sqrt (∑ k ∈ continuumElements M, externalElemIndicatorSq M f k) := by rfl

private lemma sum_extEndpointWeight_eq_term1_sq {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (f : ℝ → ℝ) :
    (∑ k ∈ continuumElements M, extEndpointWeight M f k) = (extResidualTerm1 M f) ^ 2 := by
  classical
  let w : Fin M.K → ℝ := fun p ↦ (1 / 64) * (atomSpacing N) ^ 5 *
    (atomStrain N (atomVec N f) (nodeAtomIndex M p.succ + 1)) ^ 2
  let S1 := (continuumElements M).filter fun k ↦ k ∈ nonAlignedQCNodes M
  let pPred : Fin M.K → Prop := fun k ↦ ∃ h0 : 0 < k.val,
    let pk : Fin M.K := ⟨k.val - 1, by omega⟩
    pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk
  let S2 := (continuumElements M).filter pPred
  have hS2_sub : S2 ⊆ continuumElements M := Finset.filter_subset pPred (continuumElements M)
  have hsplit : (∑ k ∈ continuumElements M, extEndpointWeight M f k) =
      (∑ k ∈ S1, w k) + ∑ k ∈ S2,
        (if h0 : 0 < k.val then
          let pk : Fin M.K := ⟨k.val - 1, by omega⟩
          if pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk then w pk else 0
         else 0) := by
    simp only [extEndpointWeight_def, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by
          have hk' : ¬ k ∈ nonAlignedQCNodes M := fun hc ↦ hk (Finset.mem_filter.mpr ⟨‹_›, hc⟩)
          exact ite_eq_right hk']
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_filter.mp hk).2
    · let g2 : Fin M.K → ℝ := fun k ↦
          if h0 : 0 < k.val then
            let pk : Fin M.K := ⟨k.val - 1, by omega⟩
            if pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk then w pk else 0 else 0
      have hg2 : (∑ k ∈ continuumElements M,
          (if h0 : 0 < k.val then
            let pk : Fin M.K := ⟨k.val - 1, by omega⟩
            @ite _ (pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk) (Classical.propDecidable _)
              (w pk) 0 else 0)) = ∑ k ∈ continuumElements M, g2 k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [g2]
          by_cases h0 : 0 < k.val
          · rw [dite_eq_left h0, dite_eq_left h0]
            by_cases hp : (⟨k.val - 1, by omega⟩ : Fin M.K) ∈ nonAlignedQCNodes M ∧
                ¬ M.isContinuumElem ⟨k.val - 1, by omega⟩
            · rw [ite_eq_left hp, ite_eq_left hp]
            · rw [ite_eq_right hp, ite_eq_right hp]
          · rw [dite_eq_right h0, dite_eq_right h0]
      rw [hg2]
      refine (Finset.sum_subset (f := g2) hS2_sub fun k hk hns ↦ ?_).symm
      rw [Finset.mem_filter, not_and] at hns
      dsimp only [g2]
      by_cases h0 : 0 < k.val
      · rw [dite_eq_left h0]; exact ite_eq_right fun hp ↦ hns hk ⟨h0, hp⟩
      · exact dite_eq_right h0
  have hS1_eq : S1 = (nonAlignedQCNodes M).filter M.isContinuumElem := by
    ext k; simp only [S1, Finset.mem_filter, mem_continuumElements_iff]; tauto
  have hS2_eq : (∑ k ∈ S2,
      (if h0 : 0 < k.val then
        let pk : Fin M.K := ⟨k.val - 1, by omega⟩
        if pk ∈ nonAlignedQCNodes M ∧ ¬ M.isContinuumElem pk then w pk else 0
       else 0)) =
      ∑ p ∈ (nonAlignedQCNodes M).filter (fun p ↦ ¬ M.isContinuumElem p), w p :=
    Finset.sum_bij (fun k hk ↦ ⟨k.val - 1, by
        have h := (Finset.mem_filter.mp hk).2.choose; omega⟩)
      (fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨_, h0, hp⟩
        exact Finset.mem_filter.mpr ⟨hp.1, hp.2⟩)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hk₁).2.choose
        have h2 := (Finset.mem_filter.mp hk₂).2.choose
        have hv := congrArg Fin.val heq; dsimp only at hv; ext; omega)
      (fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        obtain ⟨k, hk_cont, hk0, hkp⟩ := nonAligned_nonContinuum_succ_mem_continuum M halign hp1 hp2
        refine ⟨k, Finset.mem_filter.mpr ⟨hk_cont, hk0, ?_⟩, by ext; simp only; omega⟩
        have hpk : (⟨k.val - 1, by omega⟩ : Fin M.K) = p := by ext; simp only; omega
        rw [hpk]; exact ⟨hp1, hp2⟩)
      (fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨_, h0, hp⟩
        rw [dite_eq_left h0, ite_eq_left hp])
  have hLHS : (∑ k ∈ continuumElements M, extEndpointWeight M f k) =
      ∑ p ∈ nonAlignedQCNodes M, w p := by
    rw [hsplit, hS1_eq, hS2_eq, Finset.sum_filter_add_sum_filter_not]
  rw [hLHS, extResidualTerm1_def, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun p _ ↦
    mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [w]; ring

/-- **Theorem 5 (`\label{Theo:RisidualExternalForce}`, `APosteriori.tex`, line 1322)**:
Under `M.AtomInteriorAligned` and `IsAtomisticDisp N f`,
`‖⟨f, J_U ·⟩_h - ⟨f, ·⟩_ε‖_{U^{-1,2}} ≤ 2 * (∑_{k ∈ K_c} (η_k^f)^2)^{1/2}`. -/
theorem dualH1Norm_externalForceResidual_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) {f : ℝ → ℝ} (hf : IsAtomisticDisp N f) :
    dualH1Norm N (externalForceResidual M f) ≤ externalResidualEstimator M f := by
  have hsum_eq : (∑ k ∈ continuumElements M, externalElemIndicatorSq M f k) =
      (extResidualTerm1 M f) ^ 2 + (extResidualTerm2 M f) ^ 2 +
        (extResidualTerm3 M f) ^ 2 + (extResidualTerm4 M f) ^ 2 := by
    simp only [externalElemIndicatorSq_def, Finset.sum_add_distrib]
    rw [sum_extEndpointWeight_eq_term1_sq M halign f, extResidualTerm2_def,
      extResidualTerm3_def, extResidualTerm4_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (refinedDualStep_pos M _).le (sq_nonneg _))),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (refinedStep_pos M _).le (sq_nonneg _))),
      mul_pow (1 / 8 : ℝ), Real.sq_sqrt (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (atomSpacing_nonneg N)) 4) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (refinedDualStep_pos M _).le (sq_nonneg _))))]
    have hmul : (1 / 8 : ℝ) ^ 2 * (((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
        ∑ k ∈ continuumElements M, (hatHSq M k) ^ 2 *
          ∑ j ∈ elemInteriorRefinedNodes M k,
            refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) =
        ∑ k ∈ continuumElements M,
          (1 / 64 : ℝ) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 * (hatHSq M k) ^ 2 *
            ∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
  have hsq : (extResidualTerm1 M f + extResidualTerm2 M f + extResidualTerm3 M f +
      extResidualTerm4 M f) ^ 2 ≤
      4 * ∑ k ∈ continuumElements M, externalElemIndicatorSq M f k := by
    rw [hsum_eq]
    nlinarith [sq_nonneg (extResidualTerm1 M f - extResidualTerm2 M f),
      sq_nonneg (extResidualTerm1 M f - extResidualTerm3 M f),
      sq_nonneg (extResidualTerm1 M f - extResidualTerm4 M f),
      sq_nonneg (extResidualTerm2 M f - extResidualTerm3 M f),
      sq_nonneg (extResidualTerm2 M f - extResidualTerm4 M f),
      sq_nonneg (extResidualTerm3 M f - extResidualTerm4 M f)]
  have hnn : 0 ≤ extResidualTerm1 M f + extResidualTerm2 M f +
      extResidualTerm3 M f + extResidualTerm4 M f :=
    add_nonneg (add_nonneg (add_nonneg (extResidualTerm1_nonneg M f)
      (extResidualTerm2_nonneg M f)) (extResidualTerm3_nonneg M f)) (extResidualTerm4_nonneg M f)
  refine (dualH1Norm_externalForceResidual_le_sum M halign hf).trans ?_
  have h4 : (2 : ℝ) * Real.sqrt (∑ k ∈ continuumElements M, externalElemIndicatorSq M f k) =
      Real.sqrt (4 * ∑ k ∈ continuumElements M, externalElemIndicatorSq M f k) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_sq hnn, externalResidualEstimator_def, h4]
  exact Real.sqrt_le_sqrt hsq

end Papers.arxiv_1112_5480

end
