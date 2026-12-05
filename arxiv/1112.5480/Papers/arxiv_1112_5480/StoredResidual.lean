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

public import Papers.arxiv_1112_5480.InterfaceBondSplit
public import Papers.arxiv_1112_5480.QCInterpError
public import Papers.arxiv_1112_5480.RefinedPairingError

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Estimate of the Residual of the Stored Energy (Theorem 1)

Formalizes the crossing-bond residual identity (`\label{ResiStorLastPar}`), the element-wise
stored-energy residual estimator `storedResidualEstimator`, the stencil-overlap bound (factor `√2`
unconditionally, `1` for disjoint stencils), Theorem 1 (`dualH1Norm_storedEnergyResidual_le`), and
counterexamples to the literal bracket-sign and overlap omissions in Hao Wang, *A Posteriori Error
Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 3.2, lines 773–1007), under standard Lean axioms.

## Main declarations

* `storedEnergyResidual_eq_sum_crossing_jump`: exact identity (`\label{ResiStorLastPar}`).
* `storedEndpointWeight`, `storedElemIndicatorSq`, `storedResidualEstimatorRaw`,
  `storedResidualEstimator`.
* `IsDisjointJumpStencils`, `dualH1Norm_storedEnergyResidual_le_raw_of_disjointStencils`,
  `dualH1Norm_storedEnergyResidual_le`.
* `storedResidual_paperSign_counterexample`, `paperJumpDerivCont`,
  `storedResidual_paperContSign_counterexample`, `storedResidual_overlap_counterexample`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.2,
  `\label{Theo:ResidualStoredEnergy}` (lines 773–1007).

## Formalization Notes

* `storedResidual_paperSign_counterexample` refutes the negated brackets in `APosteriori.tex`
  lines 952–959 (`paperJumpDerivLa1`), and `storedResidual_paperContSign_counterexample` refutes
  the negated `k ∈ K'_c` formulas in lines 989–1002 (`paperJumpDerivCont`).
* `storedResidual_overlap_counterexample` shows that after restoring the missing `ε` in line 784
  (where omitting `ε` for `0 < ε < 1` enlarges `(η_k^e)^2`), omitting the stencil-overlap factor
  `√2` between adjacent active nodes violates line 779 on a genuine `QCMesh 12` (`M = 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter

/-! ### 1. Exact Crossing-Bond Residual Identity (`\label{ResiStorLastPar}`) -/

/-- Exact crossing-bond jump representation (`\label{ResiStorLastPar}`, lines 931–1003) of the
stored-energy residual `storedEnergyResidual M φ F y_h v`. -/
theorem storedEnergyResidual_eq_sum_crossing_jump {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {y_h v : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v) :
    storedEnergyResidual M φ F y_h v =
      ∑ p ∈ activeNodes M, ∑ j : Fin 3,
        atomSpacing N * activeNodeJump M φ y_h p j *
          atomStrain N (atomVec N v) (nodeAtomIndex M p.succ + (j.val : ℤ)) := by
  rw [storedEnergyResidual_eq_sum_bondStoredResidual M φ hy hv,
    sum_bond_eq_sum_crossing_split M _
      (fun b hb ↦ bondStoredResidual_eq_zero_of_subset_atomRegion M φ y_h v b hb)
      (fun b k m hk hc ↦ bondStoredResidual_eq_zero_of_subset_contElem M φ hy hv b hk m hc),
    sum_activeNodes_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [laNode_crossing_residual M halign φ hy hv i, laNode_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [activeNodeJump_laNode]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [raNode_crossing_residual M halign φ hy hv i, raNode_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [activeNodeJump_raNode]; ring
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [interiorContNode_crossing_residual M φ hy hv hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [activeNodeJump_interior M φ y_h hp j]; ring

/-! ### 2. Element-Wise Indicators & Residual Estimator (Theorem 1) -/

/-- Endpoint splitting weight `1/2` when both elements adjacent to active node `p` are continuum
elements, and `1` at atomistic-continuum interfaces. -/
def storedEndpointWeight {N : ℕ} (M : QCMesh N) (p : Fin M.K) : ℝ := by
  classical
  exact if M.isContinuumElem p ∧ M.isContinuumElem (qcNextElem M p) then 1 / 2 else 1

/-- Definitional unfolding of `storedEndpointWeight`. -/
theorem storedEndpointWeight_def {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    storedEndpointWeight M p = by
      classical
      exact if M.isContinuumElem p ∧ M.isContinuumElem (qcNextElem M p) then 1 / 2 else 1 := by
  rfl

private lemma storedEndpointWeight_nonneg {N : ℕ} (M : QCMesh N) (p : Fin M.K) :
    0 ≤ storedEndpointWeight M p := by
  classical
  rw [storedEndpointWeight_def]
  split_ifs <;> norm_num

/-- Squared element-wise stored-energy indicator `(η_k^e)^2` on `k ∈ continuumElements M`
(`APosteriori.tex` lines 783–800 with consistent `ε` factor at `k ∈ K'_c` too). -/
def storedElemIndicatorSq {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) : ℝ :=
  let pL := qcPrevElem M k
  storedEndpointWeight M pL * atomSpacing N *
      (∑ j : Fin 3, (activeNodeJump M φ y_h pL j) ^ 2) +
    storedEndpointWeight M k * atomSpacing N *
      (∑ j : Fin 3, (activeNodeJump M φ y_h k j) ^ 2)

/-- Definitional unfolding of `storedElemIndicatorSq`. -/
theorem storedElemIndicatorSq_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) :
    storedElemIndicatorSq M φ y_h k =
      storedEndpointWeight M (qcPrevElem M k) * atomSpacing N *
          (∑ j : Fin 3, (activeNodeJump M φ y_h (qcPrevElem M k) j) ^ 2) +
        storedEndpointWeight M k * atomSpacing N *
          (∑ j : Fin 3, (activeNodeJump M φ y_h k j) ^ 2) := by rfl

/-- Unscaled stored-energy estimator `(∑_{k ∈ K_c} (η_k^e)^2)^{1/2}`. -/
def storedResidualEstimatorRaw {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ k ∈ continuumElements M, storedElemIndicatorSq M φ y_h k)

/-- Definitional unfolding of `storedResidualEstimatorRaw`. -/
theorem storedResidualEstimatorRaw_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    storedResidualEstimatorRaw M φ y_h =
      Real.sqrt (∑ k ∈ continuumElements M, storedElemIndicatorSq M φ y_h k) := by rfl

/-- Repaired stored-energy residual estimator `E_store(y_h) := √2 * (∑_{k ∈ K_c} (η_k^e)^2)^{1/2}`
for Theorem 1 (`\label{Theo:ResidualStoredEnergy}`). -/
def storedResidualEstimator {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) : ℝ :=
  Real.sqrt 2 * storedResidualEstimatorRaw M φ y_h

/-- Definitional unfolding of `storedResidualEstimator`. -/
theorem storedResidualEstimator_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    storedResidualEstimator M φ y_h =
      Real.sqrt 2 * storedResidualEstimatorRaw M φ y_h := by rfl

/-- Nonnegativity of `storedResidualEstimatorRaw`. -/
theorem storedResidualEstimatorRaw_nonneg {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    0 ≤ storedResidualEstimatorRaw M φ y_h := Real.sqrt_nonneg _

/-- Nonnegativity of `storedResidualEstimator`. -/
theorem storedResidualEstimator_nonneg {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    0 ≤ storedResidualEstimator M φ y_h :=
  mul_nonneg (Real.sqrt_nonneg _) (storedResidualEstimatorRaw_nonneg M φ y_h)

private lemma storedElemIndicatorSq_nonneg {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) :
    0 ≤ storedElemIndicatorSq M φ y_h k := by
  rw [storedElemIndicatorSq_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (storedEndpointWeight_nonneg M _) (atomSpacing_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (storedEndpointWeight_nonneg M _) (atomSpacing_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_storedElemIndicatorSq_eq {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    (∑ k ∈ continuumElements M, storedElemIndicatorSq M φ y_h k) =
      ∑ p ∈ activeNodes M, atomSpacing N * ∑ j : Fin 3, (activeNodeJump M φ y_h p j) ^ 2 := by
  classical
  let term : Fin M.K → ℝ := fun p ↦
    atomSpacing N * ∑ j : Fin 3, (activeNodeJump M φ y_h p j) ^ 2
  let SL : Finset (Fin M.K) := (activeNodes M).filter fun p ↦ M.isContinuumElem p
  let SR : Finset (Fin M.K) := (activeNodes M).filter fun p ↦ M.isContinuumElem (qcNextElem M p)
  have hL : (∑ k ∈ continuumElements M, storedEndpointWeight M (qcPrevElem M k) *
      term (qcPrevElem M k)) = ∑ p ∈ SR, storedEndpointWeight M p * term p :=
    Finset.sum_bij (fun k _ ↦ qcPrevElem M k)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨(mem_activeNodes_iff M _).mpr
        ((isActiveNode_def M _).mpr (Or.inr (by
          rw [qcNextElem_qcPrevElem]; exact mem_continuumElements_iff.mp hk))),
        by rw [qcNextElem_qcPrevElem]; exact mem_continuumElements_iff.mp hk⟩)
      (fun k₁ _ k₂ _ h ↦ by
        have := congrArg (qcNextElem M) h
        rwa [qcNextElem_qcPrevElem, qcNextElem_qcPrevElem] at this)
      (fun p hp ↦ ⟨qcNextElem M p, mem_continuumElements_iff.mpr (Finset.mem_filter.mp hp).2,
        qcPrevElem_qcNextElem M p⟩)
      (fun _ _ ↦ rfl)
  have hR : (∑ k ∈ continuumElements M, storedEndpointWeight M k * term k) =
      ∑ p ∈ SL, storedEndpointWeight M p * term p :=
    Finset.sum_congr (by
      ext k; simp only [SL, Finset.mem_filter, mem_continuumElements_iff, mem_activeNodes_iff,
        isActiveNode_def]
      exact ⟨fun h ↦ ⟨Or.inl h, h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
  simp only [storedElemIndicatorSq_def, Finset.sum_add_distrib, mul_assoc]
  change (∑ k ∈ continuumElements M, storedEndpointWeight M (qcPrevElem M k) *
      term (qcPrevElem M k)) +
    ∑ k ∈ continuumElements M, storedEndpointWeight M k * term k =
    ∑ p ∈ activeNodes M, term p
  rw [hL, hR, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hact := (isActiveNode_def M p).mp ((mem_activeNodes_iff M p).mp hp)
  simp only [storedEndpointWeight_def]
  rcases hact with h1 | h2
  · by_cases h2' : M.isContinuumElem (qcNextElem M p)
    · simp [h1, h2']; ring
    · simp [h1, h2']
  · by_cases h1' : M.isContinuumElem p
    · simp [h1', h2]; ring
    · simp [h1', h2]

/-! ### 3. Stencil Residue Overlap Bound & Theorem 1 -/

private def atomResidueIcc (N : ℕ) (z : ℤ) : ℤ := ((z - 1) % (N : ℤ)) + 1

private lemma atomResidueIcc_mem {N : ℕ} (hN : 0 < N) (z : ℤ) :
    atomResidueIcc N z ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
  have h1 := Int.emod_nonneg (z - 1) (Int.natCast_ne_zero.mpr hN.ne')
  have h2 := Int.emod_lt_of_pos (z - 1) (Int.natCast_pos.mpr hN)
  simp only [atomResidueIcc, Finset.mem_Icc]; omega

private lemma atomStrain_eq_atomResidueIcc {N : ℕ} (hN : 0 < N) {v : ℝ → ℝ}
    (hv : Function.Periodic v 1) (z : ℤ) :
    atomStrain N (atomVec N v) z = atomStrain N (atomVec N v) (atomResidueIcc N z) := by
  let q : ℤ := (z - 1) / (N : ℤ)
  have hdiv : z = atomResidueIcc N z + q * (N : ℤ) := by
    dsimp only [atomResidueIcc, q]
    linarith [Int.emod_add_mul_ediv (z - 1) (N : ℤ), mul_comm (N : ℤ) ((z - 1) / (N : ℤ))]
  have hper_mul : ∀ (m k : ℤ),
      atomStrain N (atomVec N v) (k + m * (N : ℤ)) = atomStrain N (atomVec N v) k := fun m k ↦ by
    simp only [atomStrain_apply, atomVec_apply]
    have h1 : (((k + m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N) =
        (k : ℝ) * atomSpacing N + (m : ℝ) * 1 := by
      push_cast; rw [add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]
    have h2 : (((k + m * (N : ℤ) - 1 : ℤ) : ℝ) * atomSpacing N) =
        ((k - 1 : ℤ) : ℝ) * atomSpacing N + (m : ℝ) * 1 := by
      push_cast; rw [sub_mul, add_mul, mul_assoc, mul_atomSpacing_cancel hN, mul_one]; ring
    rw [h1, h2, hv.int_mul m _, hv.int_mul m _]
  conv_lhs => rw [hdiv, hper_mul q (atomResidueIcc N z)]

private lemma atomResidueIcc_eq_iff {N : ℕ} (a b : ℤ) :
    atomResidueIcc N a = atomResidueIcc N b ↔ a % (N : ℤ) = b % (N : ℤ) := by
  have hmod : ∀ x : ℤ, atomResidueIcc N x ≡ x [ZMOD (N : ℤ)] := fun x ↦ by
    refine Int.modEq_iff_dvd.mpr ⟨((x - 1) / (N : ℤ)), ?_⟩
    dsimp only [atomResidueIcc]
    have hq := Int.emod_add_mul_ediv (x - 1) (N : ℤ)
    linarith [mul_comm (N : ℤ) ((x - 1) / (N : ℤ))]
  constructor
  · intro h; exact (hmod a).symm.trans (h ▸ hmod b)
  · intro h
    have hm : a - 1 ≡ b - 1 [ZMOD (N : ℤ)] := Int.ModEq.sub_right 1 h
    simp only [atomResidueIcc, Int.ModEq] at hm ⊢; omega

private lemma activeNode_mod_eq_bounds_local {N : ℕ} (M : QCMesh N) {p₁ p₂ : Fin M.K} {δ₁ δ₂ : ℤ}
    (ha₁ : isActiveNode M p₁) (ha₂ : isActiveNode M p₂)
    (hmod : (nodeAtomIndex M p₁.succ + δ₁) % (N : ℤ) =
      (nodeAtomIndex M p₂.succ + δ₂) % (N : ℤ)) :
    (p₁ = p₂ ∧ (N : ℤ) ∣ (δ₁ - δ₂)) ∨
    (p₁ ≠ p₂ ∧ 2 ≤ |(δ₁ - δ₂ : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)|) := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp
    (show nodeAtomIndex M p₁.succ + δ₁ ≡ nodeAtomIndex M p₂.succ + δ₂ [ZMOD (N : ℤ)] from hmod)
  by_cases hp : p₁ = p₂
  · left; refine ⟨hp, ⟨-m, by subst hp; linarith⟩⟩
  · right; refine ⟨hp, ?_⟩
    let x₁ := M.nodes p₁.succ; let x₂ := M.nodes p₂.succ + (-m : ℝ)
    have hne_x : x₁ ≠ x₂ := fun hx ↦ hp <| by
      have hp1_lo := M.strictMono (Fin.succ_pos p₁)
      have hp1_hi := M.strictMono.monotone (Fin.le_last p₁.succ)
      have hp2_lo := M.strictMono (Fin.succ_pos p₂)
      have hp2_hi := M.strictMono.monotone (Fin.le_last p₂.succ)
      have hm0 : m = 0 := by_contra fun hmne ↦ by
        rcases lt_or_gt_of_ne hmne with hmlt | hmgt
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          dsimp [x₁, x₂] at hx; linarith [M.period_eq]
        · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          dsimp [x₁, x₂] at hx; linarith [M.period_eq]
      subst hm0; simp only [x₁, x₂, Int.cast_zero, neg_zero, add_zero] at hx
      exact Fin.succ_injective _ (M.strictMono.injective hx)
    have hdist : 2 * atomSpacing N ≤ |x₂ - x₁| := by
      rcases lt_or_gt_of_ne hne_x with hlt | hgt
      · rw [abs_of_pos (sub_pos.mpr hlt)]
        simpa [x₁, x₂, Int.cast_zero, add_zero] using
          activeNode_shift_spacing M ha₁ ha₂ (m₁ := 0) (m₂ := -m)
            (by simpa [x₁, x₂, Int.cast_zero, add_zero] using hlt)
      · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
        simpa [x₁, x₂, Int.cast_zero, add_zero] using
          activeNode_shift_spacing M ha₂ ha₁ (m₁ := -m) (m₂ := 0)
            (by simpa [x₁, x₂, Int.cast_zero, add_zero] using hgt)
    have hdiff_eq : x₂ - x₁ = ((δ₁ - δ₂ : ℝ) +
        (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) * atomSpacing N := by
      have hmn : (-m : ℝ) = ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by
        push_cast; rw [mul_assoc, mul_atomSpacing_cancel hN, mul_one]
      have hmz : (nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
          ((-m * (N : ℤ) : ℤ) : ℝ) = (δ₁ : ℝ) - (δ₂ : ℝ) := by
        exact_mod_cast (show nodeAtomIndex M p₂.succ - nodeAtomIndex M p₁.succ + (-m * (N : ℤ)) =
          δ₁ - δ₂ by linarith)
      dsimp [x₁, x₂]
      rw [nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₁.succ,
        nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p₂.succ, hmn]
      linarith [show ((nodeAtomIndex M p₂.succ : ℝ) + nodeAtomFrac M p₂.succ) * atomSpacing N +
          ((-m * (N : ℤ) : ℤ) : ℝ) * atomSpacing N -
          ((nodeAtomIndex M p₁.succ : ℝ) + nodeAtomFrac M p₁.succ) * atomSpacing N =
          ((nodeAtomIndex M p₂.succ : ℝ) - (nodeAtomIndex M p₁.succ : ℝ) +
            ((-m * (N : ℤ) : ℤ) : ℝ) + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) *
            atomSpacing N by ring, congrArg (· * atomSpacing N)
          (congrArg (· + (nodeAtomFrac M p₂.succ - nodeAtomFrac M p₁.succ)) hmz)]
    rw [hdiff_eq, abs_mul, abs_of_pos hε] at hdist
    exact (mul_le_mul_iff_left₀ hε).mp hdist

private lemma activeNode_overlap_card_le_two {N : ℕ} (M : QCMesh N) (r : ℤ) :
    (((activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))).filter fun q ↦
      atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ)) = r)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  let F := (activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))).filter fun q ↦
    atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ)) = r
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have hmem : ∀ q ∈ F, isActiveNode M q.1 ∧
      atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ)) = r := fun q hq ↦ by
    have hq' := Finset.mem_filter.mp hq
    exact ⟨(mem_activeNodes_iff M q.1).mp (Finset.mem_product.mp hq'.1).1, hq'.2⟩
  have hN2 := M.two_le_N
  rcases eq_or_lt_of_le hN2 with hN_eq2 | hN3
  · have huniq : ∀ p₁ p₂ : Fin M.K, isActiveNode M p₁ → isActiveNode M p₂ → p₁ = p₂ :=
      fun p₁ p₂ hp₁ hp₂ ↦ by_contra fun hne ↦ by
        have hp1_pos : M.nodes 0 < M.nodes p₁.succ := M.strictMono (Fin.succ_pos p₁)
        have hp2_pos : M.nodes 0 < M.nodes p₂.succ := M.strictMono (Fin.succ_pos p₂)
        have hp1_le : M.nodes p₁.succ ≤ M.nodes 0 + 1 := by
          rw [← M.period_eq]; exact M.strictMono.monotone (Fin.le_last p₁.succ)
        have hp2_le : M.nodes p₂.succ ≤ M.nodes 0 + 1 := by
          rw [← M.period_eq]; exact M.strictMono.monotone (Fin.le_last p₂.succ)
        have h1 : 2 * atomSpacing N = 1 := by rw [atomSpacing_def, ← hN_eq2]; norm_num
        rcases lt_or_gt_of_ne (fun heq ↦ hne (Fin.succ_injective _ (M.strictMono.injective heq)))
            with hlt | hgt'
        · have hs := activeNode_shift_spacing M hp₁ hp₂ (m₁ := 0) (m₂ := 0) (by simpa using hlt)
          simp only [Int.cast_zero, add_zero] at hs; linarith
        · have hs := activeNode_shift_spacing M hp₂ hp₁ (m₁ := 0) (m₂ := 0) (by simpa using hgt')
          simp only [Int.cast_zero, add_zero] at hs; linarith
    have hpab := huniq a.1 b.1 (hmem a ha).1 (hmem b hb).1
    have hpac := huniq a.1 c.1 (hmem a ha).1 (hmem c hc).1
    have hpbc := huniq b.1 c.1 (hmem b hb).1 (hmem c hc).1
    have hN2' : (N : ℤ) = 2 := by exact_mod_cast hN_eq2.symm
    have hmod_pair : ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁.1 = q₂.1 →
        (q₁.2.val : ℤ) % 2 = (q₂.2.val : ℤ) % 2 := fun q₁ hq₁ q₂ hq₂ hp ↦ by
      have hm := (atomResidueIcc_eq_iff _ _).mp ((hmem q₁ hq₁).2.trans (hmem q₂ hq₂).2.symm)
      rw [hN2', hp] at hm
      have hdvd := Int.modEq_iff_dvd.mp hm
      have hdv : (2 : ℤ) ∣ (q₂.2.val : ℤ) - (q₁.2.val : ℤ) := by
        obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by linarith⟩
      exact Int.modEq_iff_dvd.mpr hdv
    have hmab := hmod_pair a ha b hb hpab
    have hmac := hmod_pair a ha c hc hpac
    have hjab : a.2.val ≠ b.2.val := fun h ↦ hab (Prod.ext hpab (Fin.ext h))
    have hjac : a.2.val ≠ c.2.val := fun h ↦ hac (Prod.ext hpac (Fin.ext h))
    have hjbc : b.2.val ≠ c.2.val := fun h ↦ hbc (Prod.ext hpbc (Fin.ext h))
    omega
  · have hpair : ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≠ q₂ →
        ((q₁.2.val : ℤ) - (q₂.2.val : ℤ) = 2 ∨ (q₁.2.val : ℤ) - (q₂.2.val : ℤ) = -2) :=
      fun q₁ hq₁ q₂ hq₂ hne ↦ by
      have hmod : (nodeAtomIndex M q₁.1.succ + (q₁.2.val : ℤ)) % (N : ℤ) =
          (nodeAtomIndex M q₂.1.succ + (q₂.2.val : ℤ)) % (N : ℤ) :=
        (atomResidueIcc_eq_iff _ _).mp ((hmem q₁ hq₁).2.trans (hmem q₂ hq₂).2.symm)
      rcases activeNode_mod_eq_bounds_local M (hmem q₁ hq₁).1 (hmem q₂ hq₂).1 hmod with
        ⟨hp, hdvd⟩ | ⟨_, h2⟩
      · have hzero : (q₁.2.val : ℤ) - (q₂.2.val : ℤ) = 0 := by_contra fun hnz ↦ by
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natCast_dvd.mp hdvd)
          omega
        exact False.elim (hne (Prod.ext hp (Fin.ext (by omega))))
      · have hθ₁ := nodeAtomFrac_mem_Ico M q₁.1.succ
        have hθ₂ := nodeAtomFrac_mem_Ico M q₂.1.succ
        have h2' : 2 ≤ |((q₁.2.val : ℝ) - (q₂.2.val : ℝ)) +
            (nodeAtomFrac M q₂.1.succ - nodeAtomFrac M q₁.1.succ)| := by
          simpa [Int.cast_natCast] using h2
        rcases abs_cases ((q₁.2.val : ℝ) - (q₂.2.val : ℝ) +
            (nodeAtomFrac M q₂.1.succ - nodeAtomFrac M q₁.1.succ)) with ⟨habs, _⟩ | ⟨habs, _⟩
        · have hge : (2 : ℝ) ≤ (q₁.2.val : ℝ) - (q₂.2.val : ℝ) +
              (nodeAtomFrac M q₂.1.succ - nodeAtomFrac M q₁.1.succ) := habs ▸ h2'
          have hgt1 : (1 : ℝ) < (q₁.2.val : ℝ) - (q₂.2.val : ℝ) := by
            linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hge]
          have hgt_z : (1 : ℤ) < (q₁.2.val : ℤ) - (q₂.2.val : ℤ) := by
            rw [← Int.cast_lt (R := ℝ)]; push_cast; exact hgt1
          left; omega
        · have hge : (2 : ℝ) ≤ -((q₁.2.val : ℝ) - (q₂.2.val : ℝ) +
              (nodeAtomFrac M q₂.1.succ - nodeAtomFrac M q₁.1.succ)) := habs ▸ h2'
          have hlt1 : (q₁.2.val : ℝ) - (q₂.2.val : ℝ) < (-1 : ℝ) := by
            linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hge]
          have hlt_z : (q₁.2.val : ℤ) - (q₂.2.val : ℤ) < -1 := by
            rw [← Int.cast_lt (R := ℝ)]; push_cast; exact hlt1
          right; omega
    have h1 := hpair a ha b hb hab
    have h2 := hpair a ha c hc hac
    have h3 := hpair b hb c hc hbc
    omega

/-- Condition that all 3-point crossing-bond jump stencils `(nodeAtomIndex M p.succ + j) % N`
at distinct active nodes and offsets are pairwise disjoint. -/
def IsDisjointJumpStencils {N : ℕ} (M : QCMesh N) : Prop :=
  ∀ p₁ ∈ activeNodes M, ∀ p₂ ∈ activeNodes M, ∀ j₁ j₂ : Fin 3,
    (nodeAtomIndex M p₁.succ + (j₁.val : ℤ)) % (N : ℤ) =
      (nodeAtomIndex M p₂.succ + (j₂.val : ℤ)) % (N : ℤ) → p₁ = p₂ ∧ j₁ = j₂

/-- Definitional unfolding of `IsDisjointJumpStencils`. -/
theorem isDisjointJumpStencils_def {N : ℕ} (M : QCMesh N) :
    IsDisjointJumpStencils M ↔
      ∀ p₁ ∈ activeNodes M, ∀ p₂ ∈ activeNodes M, ∀ j₁ j₂ : Fin 3,
        (nodeAtomIndex M p₁.succ + (j₁.val : ℤ)) % (N : ℤ) =
          (nodeAtomIndex M p₂.succ + (j₂.val : ℤ)) % (N : ℤ) → p₁ = p₂ ∧ j₁ = j₂ := by rfl

private lemma dualH1Norm_storedEnergyResidual_le_mul {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) {C_ov : ℝ} (hC : 0 ≤ C_ov)
    (hov : ∀ r : ℤ,
      ((((activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))).filter fun q ↦
        atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ)) = r)).card : ℝ) ≤ C_ov) :
    dualH1Norm N (storedEnergyResidual M φ F y_h) ≤
      Real.sqrt C_ov * storedResidualEstimatorRaw M φ y_h := by
  refine dualH1Norm_le_of_bound M.hN
    (mul_nonneg (Real.sqrt_nonneg _) (storedResidualEstimatorRaw_nonneg M φ y_h)) fun v hv ↦ ?_
  rw [storedEnergyResidual_eq_sum_crossing_jump M halign φ hy hv]
  let S := activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))
  let ε := atomSpacing N
  have hε := atomSpacing_nonneg N
  let a : Fin M.K × Fin 3 → ℝ := fun q ↦ Real.sqrt ε * activeNodeJump M φ y_h q.1 q.2
  let b : Fin M.K × Fin 3 → ℝ := fun q ↦
    Real.sqrt ε * atomStrain N (atomVec N v) (nodeAtomIndex M q.1.succ + (q.2.val : ℤ))
  have hsum_eq : (∑ p ∈ activeNodes M, ∑ j : Fin 3,
      ε * activeNodeJump M φ y_h p j *
        atomStrain N (atomVec N v) (nodeAtomIndex M p.succ + (j.val : ℤ))) =
      ∑ q ∈ S, a q * b q := by
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [a, b, ε]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hε, mul_assoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S a b
  have ha_sq : (∑ q ∈ S, a q ^ 2) = (storedResidualEstimatorRaw M φ y_h) ^ 2 := by
    rw [storedResidualEstimatorRaw_def,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ storedElemIndicatorSq_nonneg M φ y_h k),
      sum_storedElemIndicatorSq_eq, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [a, ε]; rw [mul_pow, Real.sq_sqrt hε]
  have hb_sq : (∑ q ∈ S, b q ^ 2) ≤ C_ov * (atomH1Norm N v) ^ 2 := by
    let rOf : Fin M.K × Fin 3 → ℤ := fun q ↦
      atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ))
    let g : ℤ → ℝ := fun r ↦ ε * (atomStrain N (atomVec N v) r) ^ 2
    have hbg : (∑ q ∈ S, b q ^ 2) = ∑ q ∈ S, g (rOf q) := Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [b, g, rOf]; rw [mul_pow, Real.sq_sqrt hε,
        atomStrain_eq_atomResidueIcc M.hN hv.periodic]
    rw [hbg, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.Icc (1 : ℤ) (N : ℤ))
      (g := rOf) (fun q _ ↦ atomResidueIcc_mem M.hN _) (fun q ↦ g (rOf q))]
    have hle : (∑ r ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ q ∈ S.filter (fun q ↦ rOf q = r), g (rOf q)) ≤
        ∑ r ∈ Finset.Icc (1 : ℤ) (N : ℤ), C_ov * g r := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcon : (∑ q ∈ S.filter (fun q ↦ rOf q = r), g (rOf q)) =
          ((S.filter (fun q ↦ rOf q = r)).card : ℝ) * g r := by
        rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hcon]
      exact mul_le_mul_of_nonneg_right (hov r) (mul_nonneg hε (sq_nonneg _))
    refine hle.trans_eq ?_
    rw [← Finset.mul_sum, atomH1Norm_eq_atomL2Norm M.hN, atomL2Norm_def, atomL2NormSq_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hε (sq_nonneg _))]
  have hprod_sq : (∑ q ∈ S, a q * b q) ^ 2 ≤
      (Real.sqrt C_ov * storedResidualEstimatorRaw M φ y_h * atomH1Norm N v) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hb_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [ha_sq] at h1
    refine h1.trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
  have hle_abs := Real.le_sqrt_of_sq_le hprod_sq
  rw [Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (storedResidualEstimatorRaw_nonneg M φ y_h)) (atomH1Norm_nonneg N v))] at hle_abs
  rwa [hsum_eq]

/-- **Sharp Theorem 1 under disjoint crossing stencils**: when distinct active-node stencils do
not overlap modulo `N`, `‖E'_a(J y_h) - E'_{qc}(y_h)[J ·]‖_{U^{-1,2}} ≤ (∑ (η_k^e)^2)^{1/2}`. -/
theorem dualH1Norm_storedEnergyResidual_le_raw_of_disjointStencils {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (hdisj : IsDisjointJumpStencils M) (φ : ℝ → ℝ)
    {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) :
    dualH1Norm N (storedEnergyResidual M φ F y_h) ≤ storedResidualEstimatorRaw M φ y_h := by
  have h := dualH1Norm_storedEnergyResidual_le_mul M halign φ hy zero_le_one fun r ↦ by
    have hc : ((activeNodes M ×ˢ (Finset.univ : Finset (Fin 3))).filter fun q ↦
        atomResidueIcc N (nodeAtomIndex M q.1.succ + (q.2.val : ℤ)) = r).card ≤ 1 :=
      Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁m, hq₁r⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂m, hq₂r⟩
        have hmod := (atomResidueIcc_eq_iff _ _).mp (hq₁r.trans hq₂r.symm)
        obtain ⟨hp, hj⟩ := (isDisjointJumpStencils_def M).mp hdisj q₁.1
          (Finset.mem_product.mp hq₁m).1 q₂.1 (Finset.mem_product.mp hq₂m).1 q₁.2 q₂.2 hmod
        exact Prod.ext hp hj
    exact_mod_cast hc
  simpa using h

/-- **Theorem 1 (`\label{Theo:ResidualStoredEnergy}`, `APosteriori.tex`, line 779, repaired)**:
unconditionally across any atom-interior-aligned `QCMesh`,
`‖E'_a(J y_h) - E'_{qc}(y_h)[J ·]‖_{U^{-1,2}} ≤ √2 * (∑_{k ∈ K_c} (η_k^e)^2)^{1/2}`. -/
theorem dualH1Norm_storedEnergyResidual_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) :
    dualH1Norm N (storedEnergyResidual M φ F y_h) ≤ storedResidualEstimator M φ y_h :=
  (dualH1Norm_storedEnergyResidual_le_mul M halign φ hy (by norm_num) fun r ↦ by
    exact_mod_cast activeNode_overlap_card_le_two M r).trans_eq
    (storedResidualEstimator_def M φ y_h).symm

/-! ### 4. Counterexamples to Literal Paper Bracket Signs and Overlap Factor -/

private lemma hasDerivAt_phi1 (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan (5 * (t - 2))) (5 / (1 + (5 * (x - 2)) ^ 2)) x := by
  have h1 : HasDerivAt (fun t ↦ 5 * (t - 2)) (5 : ℝ) x := by
    simpa using (((hasDerivAt_id x).sub_const (2 : ℝ)).const_mul (5 : ℝ))
  simpa [div_eq_mul_inv, mul_comm] using h1.arctan

private lemma deriv_phi1 (x : ℝ) :
    deriv (fun t ↦ Real.arctan (5 * (t - 2))) x = 5 / (1 + (5 * (x - 2)) ^ 2) :=
  (hasDerivAt_phi1 x).deriv

private lemma hasDerivAt_deriv_phi1 (x : ℝ) :
    HasDerivAt (deriv (fun t ↦ Real.arctan (5 * (t - 2))))
      (-250 * (x - 2) / (1 + (5 * (x - 2)) ^ 2) ^ 2) x := by
  have heq : deriv (fun t ↦ Real.arctan (5 * (t - 2))) =
      fun t ↦ 5 / (1 + (5 * (t - 2)) ^ 2) := funext deriv_phi1
  rw [heq]
  have hd : HasDerivAt (fun t ↦ 1 + (5 * (t - 2)) ^ 2) (50 * (x - 2)) x := by
    have h1 : HasDerivAt (fun t ↦ 5 * (t - 2)) (5 : ℝ) x := by
      simpa using (((hasDerivAt_id x).sub_const (2 : ℝ)).const_mul (5 : ℝ))
    have hsq : HasDerivAt (fun t ↦ (5 * (t - 2)) ^ 2) (50 * (x - 2)) x :=
      ((h1.fun_mul h1).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ sq (5 * (t - 2)))).congr_deriv (by ring)
    exact ((hasDerivAt_const x (1 : ℝ)).add hsq).congr_deriv (by ring)
  have hne : 1 + (5 * (x - 2)) ^ 2 ≠ 0 := by positivity
  exact ((hasDerivAt_const x (5 : ℝ)).div hd hne).congr_deriv (by ring)

private lemma isInteractionPotential_phi1 :
    IsInteractionPotential (fun t ↦ Real.arctan (5 * (t - 2))) 2 := by
  have hcd : ContDiff ℝ 3 (fun t ↦ Real.arctan (5 * (t - 2))) :=
    Real.contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨by norm_num, hcd.contDiffOn, ?_, ?_⟩
  · refine convexOn_of_deriv2_nonneg' (convex_Ioo 0 2)
      (fun x _ ↦ (hasDerivAt_phi1 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_phi1 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_phi1 x).deriv]
    exact div_nonneg (by linarith [hx.2]) (sq_nonneg _)
  · refine concaveOn_of_deriv2_nonpos' (convex_Ioi 2)
      (fun x _ ↦ (hasDerivAt_phi1 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_phi1 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_phi1 x).deriv]
    simp only [mem_Ioi] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private def nodes12 : Fin 8 → ℝ :=
  ![0, 5 / 24, 9 / 24, 10 / 24, 12 / 24, 14 / 24, 19 / 24, 1]

private def mesh12 : QCMesh 12 where
  hN := by decide
  K := 7
  hK := by decide
  nodes := nodes12
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodes12]
  period_eq := by norm_num [nodes12]
  δ := 1 / 4
  two_atomSpacing_lt_δ := by norm_num [atomSpacing_def]
  neg_one_lt_nodes_zero := by norm_num [nodes12]
  neg_δ_lt_nodes_zero := by norm_num [nodes12]
  nodes_zero_le_zero := by norm_num [nodes12]
  M := 1
  La := ![⟨2, by decide⟩]
  Ra := ![⟨5, by decide⟩]
  La_lt_Ra := fun i ↦ by fin_cases i; decide
  Ra_lt_La := fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  δ_le_nodes_La := fun i ↦ by fin_cases i; norm_num [nodes12]
  nodes_Ra_le_one_sub_δ := fun i ↦ by fin_cases i; norm_num [nodes12]
  atom_subinterval_width := fun i ↦ by fin_cases i; norm_num [nodes12, atomSpacing_def]
  atom_mem_nodes := fun i ℓ hℓ ↦ by
    fin_cases i; norm_num [nodes12, atomSpacing_def] at hℓ
    have hlo : (4 : ℤ) < ℓ := by exact_mod_cast (by linarith [hℓ.1] : (4 : ℝ) < (ℓ : ℝ))
    have hhi : ℓ < (7 : ℤ) := by exact_mod_cast (by linarith [hℓ.2] : (ℓ : ℝ) < (7 : ℝ))
    rcases show ℓ = 5 ∨ ℓ = 6 by omega with rfl | rfl
    · exact ⟨⟨3, by decide⟩, by norm_num [nodes12, atomSpacing_def]⟩
    · exact ⟨⟨4, by decide⟩, by norm_num [nodes12, atomSpacing_def]⟩
  continuum_elem_len := fun k hk ↦ by
    fin_cases k
    · norm_num [nodes12, atomSpacing_def]
    · norm_num [nodes12, atomSpacing_def]
    · exact absurd (by decide : (2 : ℕ) ≤ 2 ∧ 2 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 3 ∧ 3 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 4 ∧ 4 + 1 ≤ 5) (hk 0)
    · norm_num [nodes12, atomSpacing_def]
    · norm_num [nodes12, atomSpacing_def]

private def m12K (k : ℕ) (hk : k < 7 := by decide) : Fin mesh12.K := ⟨k, hk⟩
private lemma m12K_val (k : ℕ) (hk : k < 7) : (m12K k hk).val = k := rfl
private def m12M0 : Fin mesh12.M := ⟨0, Nat.zero_lt_one⟩

private lemma mesh12_nodes_at (j : Fin (mesh12.K + 1)) :
    mesh12.nodes j = match j.val with
      | 0 => 0 | 1 => 5 / 24 | 2 => 9 / 24 | 3 => 10 / 24
      | 4 => 12 / 24 | 5 => 14 / 24 | 6 => 19 / 24 | _ => 1 :=
  (show ∀ k : Fin 8, nodes12 k = match k.val with
    | 0 => 0 | 1 => 5 / 24 | 2 => 9 / 24 | 3 => 10 / 24
    | 4 => 12 / 24 | 5 => 14 / 24 | 6 => 19 / 24 | _ => 1 from fun k ↦ by
    fin_cases k <;> norm_num [nodes12]) j

private lemma mesh12_atomInteriorAligned : mesh12.AtomInteriorAligned :=
  (QCMesh.atomInteriorAligned_def mesh12).mpr fun i k h1 h2 ↦ by
  fin_cases i; dsimp [mesh12] at h1 h2
  rcases show k.val = 3 ∨ k.val = 4 by omega with hk3 | hk4
  · have hke : k = ⟨3, by decide⟩ := Fin.ext hk3
    rw [hke, mesh12_nodes_at]
    exact ⟨5, by norm_num [atomSpacing_def]⟩
  · have hke : k = ⟨4, by decide⟩ := Fin.ext hk4
    rw [hke, mesh12_nodes_at]
    exact ⟨6, by norm_num [atomSpacing_def]⟩

private lemma mesh12_nextNode (j : Fin mesh12.K) :
    qcNextNode mesh12 j = match j.val with
      | 0 => 9 / 24 | 1 => 10 / 24 | 2 => 12 / 24 | 3 => 14 / 24
      | 4 => 19 / 24 | 5 => 1 | _ => 5 / 24 + 1 := by
  rw [qcNextNode_def]
  fin_cases j <;>
  · first | rw [dite_eq_left (by decide)] | rw [dite_eq_right (by decide)]
    rw [mesh12_nodes_at]; norm_num

private lemma mesh12_isContinuumElem (p : Fin mesh12.K) :
    mesh12.isContinuumElem p ↔ p.val = 0 ∨ p.val = 1 ∨ p.val = 5 ∨ p.val = 6 := by
  rw [QCMesh.isContinuumElem_def, QCMesh.isAtomElem_def]
  have hp : p.val < 7 := p.isLt
  simp only [not_exists, not_and]; constructor
  · intro h; have h0 := h m12M0; dsimp [mesh12, m12M0] at h0; omega
  · intro h i; fin_cases i; dsimp [mesh12]; omega

private lemma mesh12_activeNodes :
    activeNodes mesh12 = {m12K 0, m12K 1, m12K 4, m12K 5, m12K 6} := by
  ext p
  simp only [mem_activeNodes_iff, isActiveNode_def, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, m12K_val, qcNextElem_def]
  rw [mesh12_isContinuumElem p]
  have hp : p.val < 7 := p.isLt
  by_cases hlt : p.val + 1 < mesh12.K
  · rw [dite_eq_left hlt, mesh12_isContinuumElem ⟨p.val + 1, hlt⟩]; dsimp; omega
  · have hnot : ¬ (p.val + 1 < 7) := hlt
    have h0 : (⟨0, Nat.zero_lt_succ 6⟩ : Fin mesh12.K) = m12K 0 := rfl
    rw [dite_eq_right hlt, h0, mesh12_isContinuumElem (m12K 0), m12K_val]; omega

private noncomputable def mesh12TestG (x : ℝ) : ℝ :=
  (if periodicWrap 0 1 x = 9 / 24 then (-3 / 2 : ℝ) else 0) + 5 / 32

private lemma mesh12TestG_periodic : Function.Periodic mesh12TestG 1 := fun x ↦ by
  simp only [mesh12TestG]
  rw [periodic_periodicWrap one_ne_zero x]

private lemma isQCDeform_mesh12_ex :
    let u0 : ℝ → ℝ := qcInterp mesh12 mesh12TestG
    let y : ℝ → ℝ := fun x ↦ 10 * x + u0 x
    IsQCDeform mesh12 10 y ∧
      ∀ k : Fin mesh12.K, qcElemSlope mesh12 y k = match k.val with
        | 0 => 10 | 1 => 1 | 2 => 46 | _ => 10 := by
  let u0 : ℝ → ℝ := qcInterp mesh12 mesh12TestG
  have hun : ∀ j : Fin (mesh12.K + 1), u0 (mesh12.nodes j) = mesh12TestG (mesh12.nodes j) :=
    fun j ↦ qcInterp_node_periodic mesh12 mesh12TestG_periodic j
  have hval_g : ∀ j : Fin (mesh12.K + 1), mesh12TestG (mesh12.nodes j) =
      if j.val = 2 then (-3 / 2 : ℝ) + 5 / 32 else 5 / 32 :=
    (show ∀ k : Fin 8, mesh12TestG (nodes12 k) =
        if k.val = 2 then (-3 / 2 : ℝ) + 5 / 32 else 5 / 32 from fun k ↦ by
      fin_cases k
      · rw [show nodes12 ⟨0, by decide⟩ = 0 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨1, by decide⟩ = 5 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨2, by decide⟩ = 9 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨3, by decide⟩ = 10 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨4, by decide⟩ = 12 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨5, by decide⟩ = 14 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodes12 ⟨6, by decide⟩ = 19 / 24 by norm_num [nodes12], mesh12TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · have hw : periodicWrap 0 1 (1 : ℝ) = 0 := by simp
        rw [show nodes12 ⟨7, by decide⟩ = 1 by norm_num [nodes12], mesh12TestG, hw]; norm_num)
  have hint0 : (∫ x in (0 : ℝ)..1, u0 x) = 0 := by
    change (∫ x in (0 : ℝ)..1, qcInterp mesh12 mesh12TestG x) = 0
    rw [integral_qcInterp_eq_nodal_sum mesh12 mesh12TestG_periodic]
    have huniv : (Finset.univ : Finset (Fin mesh12.K)) =
        {m12K 0, m12K 1, m12K 2, m12K 3, m12K 4, m12K 5, m12K 6} := by
      ext j; fin_cases j <;> simp [Fin.ext_iff, m12K_val]
    have hval_j : ∀ j : Fin mesh12.K, mesh12TestG (mesh12.nodes j.succ) =
        if j.val + 1 = 2 then (-3 / 2 : ℝ) + 5 / 32 else 5 / 32 := fun j ↦ by
      rw [hval_g j.succ, Fin.val_succ]
    simp_rw [hval_j, mesh12_nextNode, mesh12_nodes_at, Fin.val_castSucc]
    rw [huniv, Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]), Finset.sum_singleton]
    simp only [m12K_val]; norm_num
  have hu_per : Function.Periodic u0 1 := periodic_qcInterp mesh12 mesh12TestG_periodic
  have hu_idem : qcInterp mesh12 u0 = u0 := funext fun x ↦ by
    dsimp only [u0]
    rw [qcInterp_apply, qcInterp_apply]
    have hpeq : ∀ t : ℝ, (qcInterp mesh12 mesh12TestG) (t + (qcPeriodShift mesh12 x : ℝ)) =
        qcInterp mesh12 mesh12TestG t := fun t ↦ by
      simpa using hu_per.int_mul (qcPeriodShift mesh12 x) t
    have hgeq : ∀ t : ℝ, mesh12TestG (t + (qcPeriodShift mesh12 x : ℝ)) = mesh12TestG t :=
      fun t ↦ by simpa using mesh12TestG_periodic.int_mul (qcPeriodShift mesh12 x) t
    simp only [endpointAffineInterp_apply, hpeq, hgeq,
      qcInterp_node_periodic mesh12 mesh12TestG_periodic]
  have hu : IsQCDisp mesh12 u0 := ⟨hu_per, hu_idem, hint0⟩
  have hy_def : IsQCDeform mesh12 10 (fun x ↦ 10 * x + u0 x) :=
    (isQCDeform_def mesh12 10 _).mpr ⟨u0, hu, fun _ ↦ rfl⟩
  refine ⟨hy_def, fun k ↦ ?_⟩
  rw [qcElemSlope_def, endpointSlope_apply]
  change (10 * mesh12.nodes k.succ + u0 (mesh12.nodes k.succ) -
      (10 * mesh12.nodes k.castSucc + u0 (mesh12.nodes k.castSucc))) /
      (mesh12.nodes k.succ - mesh12.nodes k.castSucc) = _
  rw [hun k.succ, hun k.castSucc, hval_g k.succ, hval_g k.castSucc]
  fin_cases k <;> simp only [mesh12_nodes_at] <;> norm_num

private def ex12Strain : ℤ → ℝ
  | 3 => -3 | 4 => -8 | 5 => -3 | 6 => 2 | 7 => 2 | 8 => 2 | 9 => 2 | 10 => 2
  | 11 => 1 | 12 => 1 | 1 => 1 | _ => 1

private def ex12VecAux (z : ℤ) : ℝ :=
  atomSpacing 12 * ∑ i ∈ Finset.range ((z % 12).toNat), ex12Strain ((i : ℤ) + 1)

private lemma ex12_atomVec_disp :
    let v0 : ℝ → ℝ := atomInterp 12 (fun x ↦ ex12VecAux ⌊x / atomSpacing 12⌋)
    let C : ℝ := ∫ x in (0 : ℝ)..1, v0 x
    let v : ℝ → ℝ := fun x ↦ v0 x - C
    IsAtomisticDisp 12 v ∧
      ∀ ℓ : ℤ, atomStrain 12 (atomVec 12 v) ℓ =
        ex12Strain (((ℓ - 1) % 12) + 1) := by
  let v0 : ℝ → ℝ := atomInterp 12 (fun x ↦ ex12VecAux ⌊x / atomSpacing 12⌋)
  let C : ℝ := ∫ x in (0 : ℝ)..1, v0 x
  let v : ℝ → ℝ := fun x ↦ v0 x - C
  have h12 : (0 : ℕ) < 12 := by decide
  have hv0_atom : ∀ ℓ : ℤ, v0 ((ℓ : ℝ) * atomSpacing 12) = ex12VecAux ℓ := fun ℓ ↦ by
    dsimp only [v0]; rw [atomInterp_atom h12, mul_div_cancel_right₀ _ (atomSpacing_pos h12).ne',
      Int.floor_intCast]
  have hv0_per : Function.Periodic v0 1 := periodic_atomInterp 12 fun x ↦ by
    have hfl : ⌊(x + 1) / atomSpacing 12⌋ = ⌊x / atomSpacing 12⌋ + 12 := by
      rw [show (x + 1) / atomSpacing 12 = x / atomSpacing 12 + (12 : ℤ) by
        rw [atomSpacing_def]; ring, Int.floor_add_intCast]
    simp only [ex12VecAux, hfl, Int.add_emod_right]
  have hv_p1 : atomInterp 12 v = v := funext fun x ↦ by
    have hv0_p1 : atomInterp 12 v0 = v0 := funext fun t ↦ by
      rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne',
        endpointAffineInterp_apply, hv0_atom, hv0_atom]
      conv_rhs => dsimp only [v0]; rw [atomInterp_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne', endpointAffineInterp_apply,
        mul_div_cancel_right₀ _ (atomSpacing_pos h12).ne',
        mul_div_cancel_right₀ _ (atomSpacing_pos h12).ne', Int.floor_intCast, Int.floor_intCast]
    have hs : atomInterp 12 v x = atomInterp 12 (fun t ↦ v0 t + (-C)) x := rfl
    rw [hs, atomInterp_add_const, congrFun hv0_p1 x]; ring
  have hv_per : Function.Periodic v 1 := fun x ↦ by simp only [v, hv0_per x]
  have hv_int : (∫ x in (0 : ℝ)..1, v x) = 0 := by
    have hint : IntervalIntegrable v0 volume 0 1 :=
      (continuous_atomInterp h12 _).intervalIntegrable 0 1
    simp only [v, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]; ring
  refine ⟨⟨h12, hv_per, hv_p1, hv_int⟩, fun ℓ ↦ ?_⟩
  rw [atomStrain_apply, atomVec_apply, atomVec_apply]
  have hsub : v ((ℓ : ℝ) * atomSpacing 12) - v (((ℓ - 1 : ℤ) : ℝ) * atomSpacing 12) =
      ex12VecAux ℓ - ex12VecAux (ℓ - 1) := by
    simp only [v, ← hv0_atom]; ring
  rw [hsub]
  have h12_sum : (∑ i ∈ Finset.range 12, ex12Strain ((i : ℤ) + 1)) = 0 := by
    simp [Finset.sum_range_succ, ex12Strain]; norm_num
  have hmod : ∀ z : ℤ, ex12VecAux z - ex12VecAux (z - 1) =
      atomSpacing 12 * ex12Strain (((z - 1) % 12) + 1) := fun z ↦ by
    let r : ℤ := (z - 1) % 12
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
    have hr12 : r < 12 := Int.emod_lt_of_pos _ (by decide)
    have hz_mod : z % 12 = (r + 1) % 12 := by dsimp only [r]; omega
    simp only [ex12VecAux, hz_mod, ← mul_sub]
    congr 1
    rcases eq_or_lt_of_le (show r.toNat + 1 ≤ 12 by omega) with hlast | hlt
    · have hr11 : r = 11 := by omega
      rw [show ((r + 1) % 12).toNat = 0 by rw [hr11]; decide, Finset.sum_range_zero,
        show ((z - 1) % 12).toNat = 11 by change r.toNat = 11; omega]
      have hsplit := Finset.sum_range_succ (fun i : ℕ ↦ ex12Strain ((i : ℤ) + 1)) 11
      rw [h12_sum] at hsplit
      have hsr : ((z - 1) % 12) + 1 = 12 := by change r + 1 = 12; omega
      rw [hsr]; norm_num at hsplit; linarith
    · have hrt : ((r + 1) % 12).toNat = r.toNat + 1 := by
        have : r + 1 < 12 := by omega
        rw [Int.emod_eq_of_lt (by omega) this]; omega
      rw [hrt, Finset.sum_range_succ]
      change ∑ i ∈ Finset.range r.toNat, ex12Strain ((i : ℤ) + 1) +
        ex12Strain ((r.toNat : ℤ) + 1) -
        ∑ i ∈ Finset.range r.toNat, ex12Strain ((i : ℤ) + 1) = ex12Strain (r + 1)
      rw [Int.toNat_of_nonneg hr0]; ring
  rw [hmod ℓ, mul_div_cancel_left₀ _ (atomSpacing_pos h12).ne']

/-- **Counterexample to literal bracket signs (`APosteriori.tex`, lines 952–959)**: on genuine
`mesh12` (`QCMesh 12`), `φ(r) = arctan(5(r - 2))` (`IsInteractionPotential`), `y_h` (`IsQCDeform`),
and `v` (`IsAtomisticDisp`), replacing `activeNodeJump (laNode M i) 1` by the paper's literal
`paperJumpDerivLa1` makes the crossing-jump formula of `\label{ResiStorLastPar}` fail. -/
theorem storedResidual_paperSign_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (y_h v : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧
      IsQCDeform M F y_h ∧ IsAtomisticDisp N v ∧
      storedEnergyResidual M φ F y_h v ≠
        ∑ p ∈ activeNodes M, ∑ j : Fin 3,
          atomSpacing N *
            (if h : ∃ i : Fin M.M, p = laNode M i ∧ j.val = 1 then
              paperJumpDerivLa1 M φ y_h h.choose
            else activeNodeJump M φ y_h p j) *
            atomStrain N (atomVec N v) (nodeAtomIndex M p.succ + (j.val : ℤ)) := by
  classical
  let φ : ℝ → ℝ := fun t ↦ Real.arctan (5 * (t - 2))
  let y_h : ℝ → ℝ := fun x ↦ 10 * x + qcInterp mesh12 mesh12TestG x
  let v : ℝ → ℝ := fun x ↦ atomInterp 12 (fun t ↦ ex12VecAux ⌊t / atomSpacing 12⌋) x -
    ∫ t in (0 : ℝ)..1, atomInterp 12 (fun s ↦ ex12VecAux ⌊s / atomSpacing 12⌋) t
  refine ⟨12, mesh12, φ, 2, 10, y_h, v,
    isInteractionPotential_phi1, mesh12_atomInteriorAligned,
    isQCDeform_mesh12_ex.1, ex12_atomVec_disp.1, ?_⟩
  rw [storedEnergyResidual_eq_sum_crossing_jump mesh12 mesh12_atomInteriorAligned φ
    isQCDeform_mesh12_ex.1 ex12_atomVec_disp.1]
  have hla : laNode mesh12 m12M0 = m12K 1 := by
    rw [laNode_def]; ext; rfl
  have hp1_mem : m12K 1 ∈ activeNodes mesh12 := by
    rw [mesh12_activeNodes]; simp
  intro heq
  have hsub : (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
      atomSpacing 12 *
        (activeNodeJump mesh12 φ y_h p j -
          (if h : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1 then
            paperJumpDerivLa1 mesh12 φ y_h h.choose
          else activeNodeJump mesh12 φ y_h p j)) *
        atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) = 0 := by
    have hs : (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
        atomSpacing 12 *
          (activeNodeJump mesh12 φ y_h p j -
            (if h : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1 then
              paperJumpDerivLa1 mesh12 φ y_h h.choose
            else activeNodeJump mesh12 φ y_h p j)) *
          atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) =
        (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
          atomSpacing 12 * activeNodeJump mesh12 φ y_h p j *
            atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) -
        (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
          atomSpacing 12 *
            (if h : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1 then
              paperJumpDerivLa1 mesh12 φ y_h h.choose
            else activeNodeJump mesh12 φ y_h p j) *
            atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) := by
      simp_rw [← Finset.sum_sub_distrib]; congr 1; ext p; congr 1; ext j; ring
    rw [hs, heq, sub_self]
  have hsingle : ∀ p ∈ activeNodes mesh12, ∀ j : Fin 3,
      p ≠ m12K 1 ∨ j ≠ 1 →
      (activeNodeJump mesh12 φ y_h p j -
        (if h : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1 then
          paperJumpDerivLa1 mesh12 φ y_h h.choose
        else activeNodeJump mesh12 φ y_h p j)) = 0 := by
    intro p _ j hne
    by_cases hex : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1
    · rcases hex with ⟨i, rfl, hj⟩
      have hm0 : m12M0.val = 0 := rfl
      have hlt : i.val < 1 := i.isLt
      have hi : i = m12M0 := Fin.ext (by omega)
      subst hi; rw [hla] at hne
      rcases hne with h | h
      · exact False.elim (h rfl)
      · exact False.elim (h (Fin.ext hj))
    · rw [dite_eq_right hex, sub_self]
  have h1_sum : (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
      atomSpacing 12 *
        (activeNodeJump mesh12 φ y_h p j -
          (if h : ∃ i : Fin mesh12.M, p = laNode mesh12 i ∧ j.val = 1 then
            paperJumpDerivLa1 mesh12 φ y_h h.choose
          else activeNodeJump mesh12 φ y_h p j)) *
        atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) =
      ∑ j : Fin 3,
        atomSpacing 12 *
          (activeNodeJump mesh12 φ y_h (m12K 1) j -
            (if h : ∃ i : Fin mesh12.M, m12K 1 = laNode mesh12 i ∧ j.val = 1 then
              paperJumpDerivLa1 mesh12 φ y_h h.choose
            else activeNodeJump mesh12 φ y_h (m12K 1) j)) *
          atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 (m12K 1).succ + (j.val : ℤ)) :=
    Finset.sum_eq_single_of_mem (m12K 1) hp1_mem fun p hp hpne ↦
      Finset.sum_eq_zero fun j _ ↦ by rw [hsingle p hp j (Or.inl hpne), mul_zero, zero_mul]
  have h2_sum : (∑ j : Fin 3,
      atomSpacing 12 *
        (activeNodeJump mesh12 φ y_h (m12K 1) j -
          (if h : ∃ i : Fin mesh12.M, m12K 1 = laNode mesh12 i ∧ j.val = 1 then
            paperJumpDerivLa1 mesh12 φ y_h h.choose
          else activeNodeJump mesh12 φ y_h (m12K 1) j)) *
        atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 (m12K 1).succ + (j.val : ℤ))) =
      atomSpacing 12 *
        (activeNodeJump mesh12 φ y_h (m12K 1) 1 -
          paperJumpDerivLa1 mesh12 φ y_h m12M0) *
        atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 (m12K 1).succ + 1) := by
    rw [Finset.sum_eq_single_of_mem (1 : Fin 3) (Finset.mem_univ _) fun j _ hjne ↦ by
      rw [hsingle _ hp1_mem j (Or.inr hjne), mul_zero, zero_mul]]
    have hex1 : ∃ i : Fin mesh12.M, m12K 1 = laNode mesh12 i ∧
        (1 : Fin 3).val = 1 := ⟨m12M0, hla.symm, rfl⟩
    have hm0 : m12M0.val = 0 := rfl
    have hlt : hex1.choose.val < 1 := hex1.choose.isLt
    have hc0 : hex1.choose = m12M0 := Fin.ext (by omega)
    rw [dite_eq_left hex1, hc0]; rfl
  have hnonzero :
      atomSpacing 12 *
        (activeNodeJump mesh12 φ y_h (m12K 1) 1 -
          paperJumpDerivLa1 mesh12 φ y_h m12M0) *
        atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 (m12K 1).succ + 1) = 0 := by
    rw [← h2_sum, ← h1_sum]; exact hsub
  have hn2 : mesh12.nodes (m12K 1).succ = 9 / 24 := by
    rw [mesh12_nodes_at]
    change (match 2 with | 0 => (0 : ℝ) | 1 => 5 / 24 | 2 => 9 / 24 | _ => 1) = 9 / 24
    rfl
  have hidx1 : nodeAtomIndex mesh12 (m12K 1).succ = 4 := by
    have h1 := nodes_eq_nodeAtomIndex_add_nodeAtomFrac mesh12 (m12K 1).succ
    have hθ := nodeAtomFrac_mem_Ico mesh12 (m12K 1).succ
    rw [hn2, atomSpacing_def] at h1
    have hlo : 4 ≤ nodeAtomIndex mesh12 (m12K 1).succ := by
      have : (3 : ℝ) < (nodeAtomIndex mesh12 (m12K 1).succ : ℝ) := by linarith [hθ.2]
      exact Int.le_of_sub_one_lt (by exact_mod_cast this)
    have hhi : nodeAtomIndex mesh12 (m12K 1).succ ≤ 4 := by
      have : (nodeAtomIndex mesh12 (m12K 1).succ : ℝ) < (5 : ℝ) := by linarith [hθ.1]
      exact Int.lt_add_one_iff.mp (by exact_mod_cast this)
    omega
  have hst5 : atomStrain 12 (atomVec 12 v) (nodeAtomIndex mesh12 (m12K 1).succ + 1) = -3 := by
    rw [hidx1, ex12_atomVec_disp.2]; simp [ex12Strain]
  have hθ1 : nodeAtomFrac mesh12 (m12K 1).succ = 1 / 2 := by
    have h1 := nodes_eq_nodeAtomIndex_add_nodeAtomFrac mesh12 (m12K 1).succ
    rw [hidx1, hn2, atomSpacing_def] at h1; linarith
  have hslope : ∀ k : Fin mesh12.K, qcElemSlope mesh12 y_h k = match k.val with
      | 0 => 10 | 1 => 1 | 2 => 46 | _ => 10 := isQCDeform_mesh12_ex.2
  have hnext : ∀ p : Fin mesh12.K, (qcNextElem mesh12 p).val = (p.val + 1) % 7 := fun p ↦ by
    rw [qcNextElem_def]
    by_cases hlt : p.val + 1 < mesh12.K
    · rw [dite_eq_left hlt]; change p.val + 1 = (p.val + 1) % 7
      exact (Nat.mod_eq_of_lt (show p.val + 1 < 7 from hlt)).symm
    · have hp_lt : p.val < 7 := p.isLt
      have hnot : ¬ (p.val + 1 < 7) := hlt
      have hp6 : p.val = 6 := by omega
      rw [dite_eq_right hlt, hp6]
  have hnext1 : (qcNextElem mesh12 (m12K 1)).val = 2 := by rw [hnext, m12K_val]
  have hnext2 : (qcNextElem mesh12 (qcNextElem mesh12 (m12K 1))).val = 3 := by
    rw [hnext, hnext1]
  rw [hst5, ← hla, activeNodeJump_laNode, jumpDerivLa_def, paperJumpDerivLa1_def] at hnonzero
  dsimp only at hnonzero
  rw [hla, hθ1] at hnonzero
  simp only [hslope, m12K_val, hnext1, hnext2] at hnonzero
  dsimp only [φ] at hnonzero
  simp only [deriv_phi1, Fin.val_one] at hnonzero
  norm_num [atomSpacing_def] at hnonzero

private def ex12Phi : ℝ → ℝ := fun t ↦ Real.arctan (5 * (t - 2))

private noncomputable def ex12YH : ℝ → ℝ := fun x ↦ 10 * x + qcInterp mesh12 mesh12TestG x

private noncomputable def ex12V : ℝ → ℝ := fun x ↦
  atomInterp 12 (fun t ↦ ex12VecAux ⌊t / atomSpacing 12⌋) x -
    ∫ t in (0 : ℝ)..1, atomInterp 12 (fun s ↦ ex12VecAux ⌊s / atomSpacing 12⌋) t

private lemma isQCDeform_ex12YH : IsQCDeform mesh12 10 ex12YH := isQCDeform_mesh12_ex.1

private lemma isAtomisticDisp_ex12V :
    IsAtomisticDisp 12 ex12V ∧
      ∀ ℓ : ℤ, atomStrain 12 (atomVec 12 ex12V) ℓ = ex12Strain (((ℓ - 1) % 12) + 1) :=
  ex12_atomVec_disp

private lemma ex12_eval_data :
    nodeAtomIndex mesh12 (m12K 0).succ = 2 ∧
    nodeAtomIndex mesh12 (m12K 1).succ = 4 ∧
    (m12K 0 ∈ interiorContNodes mesh12) ∧
    (m12K 5 ∈ interiorContNodes mesh12) ∧
    (m12K 6 ∈ interiorContNodes mesh12) ∧
    (∀ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 4) j = 0) ∧
    (∀ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 5) j = 0) ∧
    (∀ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 6) j = 0) ∧
    (∀ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j =
      match j.val with
      | 0 => 5 / (1 + 25 * (27 / 2) ^ 2) - 5 / (1 + 25 * 18 ^ 2)
      | 1 => (5 / (1 + 25 * (7 / 2) ^ 2) - (1 / 2) * (5 / (1 + 25 * (-1) ^ 2)) -
            (1 / 2) * (5 / (1 + 25 * 8 ^ 2))) +
          (5 / (1 + 25 * (27 / 2) ^ 2) + 5 / (1 + 25 * (9 / 2) ^ 2) -
            (5 / (1 + 25 * 0 ^ 2)) - (5 / (1 + 25 * 18 ^ 2)))
      | _ => 5 / (1 + 25 * (9 / 2) ^ 2) - 5 / (1 + 25 * 0 ^ 2)) ∧
    (∀ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 1) j =
      match j.val with
      | 0 => 5 / (1 + 25 * (45 / 2) ^ 2) - 5 / (1 + 25 * 0 ^ 2)
      | 1 => (5 / (1 + 25 * (43 / 2) ^ 2) - (1 / 2) * (5 / (1 + 25 * 44 ^ 2)) -
            (1 / 2) * (5 / (1 + 25 * (-1) ^ 2))) +
          (5 / (1 + 25 * (63 / 2) ^ 2) - (1 / 2) * (5 / (1 + 25 * 42 ^ 2)) -
            (1 / 2) * (5 / (1 + 25 * 0 ^ 2))) +
          (5 / (1 + 25 * (45 / 2) ^ 2) - (1 / 2) * (5 / (1 + 25 * 90 ^ 2)) -
            (1 / 2) * (5 / (1 + 25 * 0 ^ 2)))
      | _ => 5 / (1 + 25 * (63 / 2) ^ 2) - 5 / (1 + 25 * 42 ^ 2)) := by
  have hslope : ∀ k : Fin mesh12.K, qcElemSlope mesh12 ex12YH k = match k.val with
      | 0 => 10 | 1 => 1 | 2 => 46 | _ => 10 := isQCDeform_mesh12_ex.2
  have hn : ∀ p : Fin mesh12.K,
      (nodeAtomIndex mesh12 p.succ : ℝ) + nodeAtomFrac mesh12 p.succ =
        mesh12.nodes p.succ * 12 := fun p ↦ by
    have h1 := nodes_eq_nodeAtomIndex_add_nodeAtomFrac mesh12 p.succ
    rw [atomSpacing_def] at h1; linarith
  have hp_idx_frac : ∀ (p : Fin mesh12.K) (k : ℤ) (θ : ℝ),
      mesh12.nodes p.succ * 12 = (k : ℝ) + θ → 0 ≤ θ → θ < 1 →
      nodeAtomIndex mesh12 p.succ = k ∧ nodeAtomFrac mesh12 p.succ = θ := fun p k θ heq h0 h1 ↦ by
    have h := hn p; have hθ := nodeAtomFrac_mem_Ico mesh12 p.succ
    have hk : nodeAtomIndex mesh12 p.succ = k := by
      have hlo : k ≤ nodeAtomIndex mesh12 p.succ := Int.lt_add_one_iff.mp (by
        exact_mod_cast (by linarith [hθ.2] : (k : ℝ) < (nodeAtomIndex mesh12 p.succ : ℝ) + 1))
      have hhi : nodeAtomIndex mesh12 p.succ ≤ k := Int.lt_add_one_iff.mp (by
        exact_mod_cast (by linarith [hθ.1] : (nodeAtomIndex mesh12 p.succ : ℝ) < (k : ℝ) + 1))
      omega
    exact ⟨hk, by rw [hk] at h; linarith⟩
  have hnodes_succ : ∀ (p : Fin mesh12.K) (m : ℕ), p.val = m →
      mesh12.nodes p.succ = match m + 1 with
        | 0 => 0 | 1 => 5 / 24 | 2 => 9 / 24 | 3 => 10 / 24
        | 4 => 12 / 24 | 5 => 14 / 24 | 6 => 19 / 24 | _ => 1 := fun p m hp ↦ by
    rw [mesh12_nodes_at, Fin.val_succ, hp]
  have h0_if : nodeAtomIndex mesh12 (m12K 0).succ = 2 ∧
      nodeAtomFrac mesh12 (m12K 0).succ = 1 / 2 :=
    hp_idx_frac (m12K 0) 2 (1 / 2)
      (by rw [hnodes_succ (m12K 0) 0 rfl]; norm_num) (by norm_num) (by norm_num)
  have h1_if : nodeAtomIndex mesh12 (m12K 1).succ = 4 ∧
      nodeAtomFrac mesh12 (m12K 1).succ = 1 / 2 :=
    hp_idx_frac (m12K 1) 4 (1 / 2)
      (by rw [hnodes_succ (m12K 1) 1 rfl]; norm_num) (by norm_num) (by norm_num)
  have h4_if : nodeAtomIndex mesh12 (m12K 4).succ = 7 ∧
      nodeAtomFrac mesh12 (m12K 4).succ = 0 :=
    hp_idx_frac (m12K 4) 7 0
      (by rw [hnodes_succ (m12K 4) 4 rfl]; norm_num) (by norm_num) (by norm_num)
  have h5_if : nodeAtomIndex mesh12 (m12K 5).succ = 9 ∧
      nodeAtomFrac mesh12 (m12K 5).succ = 1 / 2 :=
    hp_idx_frac (m12K 5) 9 (1 / 2)
      (by rw [hnodes_succ (m12K 5) 5 rfl]; norm_num) (by norm_num) (by norm_num)
  have h6_if : nodeAtomIndex mesh12 (m12K 6).succ = 12 ∧
      nodeAtomFrac mesh12 (m12K 6).succ = 0 :=
    hp_idx_frac (m12K 6) 12 0
      (by rw [hnodes_succ (m12K 6) 6 rfl]; norm_num) (by norm_num) (by norm_num)
  have hla : laNode mesh12 m12M0 = m12K 1 := by rw [laNode_def]; ext; rfl
  have hra : raNode mesh12 m12M0 = m12K 4 := by rw [raNode_def]; ext; rfl
  have hnext : ∀ p : Fin mesh12.K, (qcNextElem mesh12 p).val = (p.val + 1) % 7 := fun p ↦ by
    rw [qcNextElem_def]
    by_cases hlt : p.val + 1 < mesh12.K
    · rw [dite_eq_left hlt]; change p.val + 1 = (p.val + 1) % 7
      exact (Nat.mod_eq_of_lt (show p.val + 1 < 7 from hlt)).symm
    · have hp_lt : p.val < 7 := p.isLt
      have hnot : ¬ (p.val + 1 < 7) := hlt
      have hp6 : p.val = 6 := by omega
      rw [dite_eq_right hlt, hp6]
  have hint_nodes : ∀ p : Fin mesh12.K, (p.val = 0 ∨ p.val = 5 ∨ p.val = 6) →
      p ∈ interiorContNodes mesh12 := fun p hp ↦ by
    rw [mem_interiorContNodes_iff, isInteriorContNode_def,
      mesh12_isContinuumElem p, mesh12_isContinuumElem (qcNextElem mesh12 p), hnext p]
    rcases hp with h | h | h <;> rw [h] <;> decide
  have hint0 := hint_nodes (m12K 0) (Or.inl rfl)
  have hint5 := hint_nodes (m12K 5) (Or.inr (Or.inl rfl))
  have hint6 := hint_nodes (m12K 6) (Or.inr (Or.inr rfl))
  have hex12Phi : ex12Phi = fun t ↦ Real.arctan (5 * (t - 2)) := rfl
  refine ⟨h0_if.1, h1_if.1, hint0, hint5, hint6, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [← hra, activeNodeJump_raNode, jumpDerivRa_def]; dsimp only
    rw [hra, h4_if.2]; simp only [hslope, hnext, m12K_val]; fin_cases j <;> simp <;> ring_nf
  · intro j; rw [activeNodeJump_interior mesh12 ex12Phi ex12YH hint5 j, jumpDerivCont_def]
    dsimp only; rw [h5_if.2]; simp only [hslope, hnext, m12K_val]
    fin_cases j <;> simp <;> ring_nf
  · intro j; rw [activeNodeJump_interior mesh12 ex12Phi ex12YH hint6 j, jumpDerivCont_def]
    dsimp only; rw [h6_if.2]; simp only [hslope, hnext, m12K_val]
    fin_cases j <;> simp <;> ring_nf
  · intro j; rw [activeNodeJump_interior mesh12 ex12Phi ex12YH hint0 j, jumpDerivCont_def]
    dsimp only; rw [h0_if.2]; simp only [hslope, hnext, m12K_val]; rw [hex12Phi]
    fin_cases j <;> simp only [deriv_phi1] <;> norm_num
  · intro j; rw [← hla, activeNodeJump_laNode, jumpDerivLa_def]; dsimp only
    rw [hla, h1_if.2]; simp only [hslope, hnext, m12K_val]; rw [hex12Phi]
    fin_cases j <;> simp only [deriv_phi1] <;> norm_num

/-- Literal `[[\phi']]_{\ell + j}` (`j = 0, 1, 2`) formula for interior continuum nodes
`k ∈ K'_c` from `APosteriori.tex` lines 989–1002 (whose signs are negated relative to
`E'_a - E'_{qc}`). -/
def paperJumpDerivCont {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (j : Fin 3) :
    ℝ :=
  let θ := nodeAtomFrac M p.succ; let yL := qcElemSlope M y_h p
  let yR := qcElemSlope M y_h (qcNextElem M p)
  match j.val with
  | 0 => deriv φ (2 * yL) - deriv φ ((1 - θ) * yR + (1 + θ) * yL)
  | 1 => ((1 - θ) * deriv φ yR + θ * deriv φ yL - deriv φ ((1 - θ) * yR + θ * yL)) +
      (2 * (1 - θ) * deriv φ (2 * yR) + 2 * θ * deriv φ (2 * yL) -
        deriv φ ((2 - θ) * yR + θ * yL) - deriv φ ((1 - θ) * yR + (1 + θ) * yL))
  | _ => deriv φ (2 * yR) - deriv φ ((2 - θ) * yR + θ * yL)

/-- Definitional unfolding of `paperJumpDerivCont`. -/
theorem paperJumpDerivCont_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K)
    (j : Fin 3) :
    paperJumpDerivCont M φ y_h p j =
      let θ := nodeAtomFrac M p.succ; let yL := qcElemSlope M y_h p
      let yR := qcElemSlope M y_h (qcNextElem M p)
      match j.val with
      | 0 => deriv φ (2 * yL) - deriv φ ((1 - θ) * yR + (1 + θ) * yL)
      | 1 => ((1 - θ) * deriv φ yR + θ * deriv φ yL - deriv φ ((1 - θ) * yR + θ * yL)) +
          (2 * (1 - θ) * deriv φ (2 * yR) + 2 * θ * deriv φ (2 * yL) -
            deriv φ ((2 - θ) * yR + θ * yL) - deriv φ ((1 - θ) * yR + (1 + θ) * yL))
      | _ => deriv φ (2 * yR) - deriv φ ((2 - θ) * yR + θ * yL) := by rfl

/-- **Counterexample to literal interior-continuum jump signs (`APosteriori.tex`, lines
989–1002)**: on genuine `mesh12`, `φ(r) = arctan(5(r - 2))`, `y_h`, and `v`, replacing
`activeNodeJump p j` on `p ∈ interiorContNodes M` by the literal `paperJumpDerivCont` makes
`\label{ResiStorLastPar}` fail. -/
theorem storedResidual_paperContSign_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (y_h v : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧
      IsQCDeform M F y_h ∧ IsAtomisticDisp N v ∧
      storedEnergyResidual M φ F y_h v ≠
        ∑ p ∈ activeNodes M, ∑ j : Fin 3,
          atomSpacing N *
            (if p ∈ interiorContNodes M then paperJumpDerivCont M φ y_h p j
            else activeNodeJump M φ y_h p j) *
            atomStrain N (atomVec N v) (nodeAtomIndex M p.succ + (j.val : ℤ)) := by
  classical
  refine ⟨12, mesh12, ex12Phi, 2, 10, ex12YH, ex12V,
    isInteractionPotential_phi1, mesh12_atomInteriorAligned,
    isQCDeform_ex12YH, isAtomisticDisp_ex12V.1, ?_⟩
  obtain ⟨hi0, _, hint0, hint5, hint6, _, hj_5, hj_6, hj0, _⟩ := ex12_eval_data
  have hst := isAtomisticDisp_ex12V.2
  have hneg : ∀ (p : Fin mesh12.K) (j : Fin 3),
      paperJumpDerivCont mesh12 ex12Phi ex12YH p j =
        - jumpDerivCont mesh12 ex12Phi ex12YH p j := fun p j ↦ by
    rw [paperJumpDerivCont_def, jumpDerivCont_def]; dsimp only
    fin_cases j <;> simp; ring
  rw [storedEnergyResidual_eq_sum_crossing_jump mesh12 mesh12_atomInteriorAligned ex12Phi
    isQCDeform_ex12YH isAtomisticDisp_ex12V.1]
  intro heq
  have hdiff : (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
      atomSpacing 12 *
        (activeNodeJump mesh12 ex12Phi ex12YH p j -
          if p ∈ interiorContNodes mesh12 then paperJumpDerivCont mesh12 ex12Phi ex12YH p j
          else activeNodeJump mesh12 ex12Phi ex12YH p j) *
        atomStrain 12 (atomVec 12 ex12V) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) = 0 := by
    have hsub : (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
        atomSpacing 12 *
          (activeNodeJump mesh12 ex12Phi ex12YH p j -
            if p ∈ interiorContNodes mesh12 then paperJumpDerivCont mesh12 ex12Phi ex12YH p j
            else activeNodeJump mesh12 ex12Phi ex12YH p j) *
          atomStrain 12 (atomVec 12 ex12V) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) =
        (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
          atomSpacing 12 * activeNodeJump mesh12 ex12Phi ex12YH p j *
            atomStrain 12 (atomVec 12 ex12V) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) -
        (∑ p ∈ activeNodes mesh12, ∑ j : Fin 3,
          atomSpacing 12 *
            (if p ∈ interiorContNodes mesh12 then paperJumpDerivCont mesh12 ex12Phi ex12YH p j
            else activeNodeJump mesh12 ex12Phi ex12YH p j) *
            atomStrain 12 (atomVec 12 ex12V) (nodeAtomIndex mesh12 p.succ + (j.val : ℤ))) := by
      simp_rw [← Finset.sum_sub_distrib]; congr 1; ext p; congr 1; ext j; ring
    rw [hsub, heq, sub_self]
  have h0_term : ∀ p ∈ activeNodes mesh12, ∀ j : Fin 3, p ≠ m12K 0 →
      (activeNodeJump mesh12 ex12Phi ex12YH p j -
        if p ∈ interiorContNodes mesh12 then paperJumpDerivCont mesh12 ex12Phi ex12YH p j
        else activeNodeJump mesh12 ex12Phi ex12YH p j) = 0 := by
    intro p hp j hpne
    by_cases hpint : p ∈ interiorContNodes mesh12
    · rw [ite_eq_left hpint, hneg, sub_neg_eq_add,
        activeNodeJump_interior mesh12 ex12Phi ex12YH hpint j]
      have h56 : p = m12K 5 ∨ p = m12K 6 := by
        rw [mesh12_activeNodes] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hpne rfl)
        · exact absurd ((mem_interiorContNodes_iff _ _).mp hpint) (fun hi ↦ by
            have h2c := ((isInteriorContNode_def _ _).mp hi).2
            rw [qcNextElem_def, dite_eq_left (by decide), mesh12_isContinuumElem] at h2c
            simp [m12K_val] at h2c)
        · exact absurd ((mem_interiorContNodes_iff _ _).mp hpint) (fun hi ↦ by
            have h1c := ((isInteriorContNode_def _ _).mp hi).1
            rw [mesh12_isContinuumElem] at h1c; simp [m12K_val] at h1c)
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h56 with rfl | rfl
      · have h5 := hj_5 j; rw [activeNodeJump_interior mesh12 ex12Phi ex12YH hint5 j] at h5
        rw [h5, add_zero]
      · have h6 := hj_6 j; rw [activeNodeJump_interior mesh12 ex12Phi ex12YH hint6 j] at h6
        rw [h6, add_zero]
    · rw [ite_eq_right hpint, sub_self]
  have hp0_mem : m12K 0 ∈ activeNodes mesh12 := by rw [mesh12_activeNodes]; simp
  rw [Finset.sum_eq_single_of_mem (m12K 0) hp0_mem fun p hp hpne ↦
    Finset.sum_eq_zero fun j _ ↦ by rw [h0_term p hp j hpne, mul_zero, zero_mul]] at hdiff
  have hs0 : (∑ j : Fin 3,
      atomSpacing 12 *
        (activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j -
          if m12K 0 ∈ interiorContNodes mesh12
          then paperJumpDerivCont mesh12 ex12Phi ex12YH (m12K 0) j
          else activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j) *
        atomStrain 12 (atomVec 12 ex12V) (nodeAtomIndex mesh12 (m12K 0).succ + (j.val : ℤ))) =
      2 * atomSpacing 12 * ∑ j : Fin 3,
        activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j *
          atomStrain 12 (atomVec 12 ex12V) (2 + (j.val : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left hint0, hneg, activeNodeJump_interior mesh12 ex12Phi ex12YH hint0 j, hi0]
    ring
  rw [hs0, Fin.sum_univ_three] at hdiff
  simp only [hj0, hst] at hdiff
  norm_num [ex12Strain, atomSpacing_def] at hdiff

/-- **Counterexample to omitting the overlap factor (`APosteriori.tex`, lines 779–799)**:
after restoring the missing `ε` in line 784, there exist `M : QCMesh 12` (`M.M = 1`),
`φ` (`IsInteractionPotential`), `y_h` (`IsQCDeform`), and `v` (`IsAtomisticDisp`) such that
`storedResidualEstimatorRaw M φ y_h * atomH1Norm N v < storedEnergyResidual M φ F y_h v`. -/
theorem storedResidual_overlap_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (y_h v : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧
      IsQCDeform M F y_h ∧ IsAtomisticDisp N v ∧
      storedResidualEstimatorRaw M φ y_h * atomH1Norm N v <
        storedEnergyResidual M φ F y_h v := by
  refine ⟨12, mesh12, ex12Phi, 2, 10, ex12YH, ex12V,
    isInteractionPotential_phi1, mesh12_atomInteriorAligned,
    isQCDeform_ex12YH, isAtomisticDisp_ex12V.1, ?_⟩
  obtain ⟨hi0, hi1, _, _, _, hj_ra, hj_5, hj_6, hj0, hj1⟩ := ex12_eval_data
  have hst := isAtomisticDisp_ex12V.2
  have hRHS :
      storedEnergyResidual mesh12 ex12Phi 10 ex12YH ex12V =
        atomSpacing 12 *
          ((∑ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j *
              atomStrain 12 (atomVec 12 ex12V) (2 + (j.val : ℤ))) +
           (∑ j : Fin 3, activeNodeJump mesh12 ex12Phi ex12YH (m12K 1) j *
              atomStrain 12 (atomVec 12 ex12V) (4 + (j.val : ℤ)))) := by
    rw [storedEnergyResidual_eq_sum_crossing_jump mesh12 mesh12_atomInteriorAligned ex12Phi
      isQCDeform_ex12YH isAtomisticDisp_ex12V.1, mesh12_activeNodes]
    rw [Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]), Finset.sum_singleton]
    simp only [hj_ra, hj_5, hj_6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hi0, hi1]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  have hEst :
      (storedResidualEstimatorRaw mesh12 ex12Phi ex12YH) ^ 2 =
        atomSpacing 12 *
          ((∑ j : Fin 3, (activeNodeJump mesh12 ex12Phi ex12YH (m12K 0) j) ^ 2) +
           (∑ j : Fin 3, (activeNodeJump mesh12 ex12Phi ex12YH (m12K 1) j) ^ 2)) := by
    rw [storedResidualEstimatorRaw_def,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦
        storedElemIndicatorSq_nonneg mesh12 ex12Phi ex12YH k),
      sum_storedElemIndicatorSq_eq, mesh12_activeNodes]
    rw [Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]),
      Finset.sum_insert (by simp [Fin.ext_iff, m12K_val]), Finset.sum_singleton]
    simp only [hj_ra, hj_5, hj_6, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
      mul_zero, add_zero, ← mul_add]
  have hH1 : (atomH1Norm 12 ex12V) ^ 2 = atomSpacing 12 * 106 := by
    rw [atomH1Norm_eq_atomL2Norm (by decide), atomL2Norm_def, atomL2NormSq_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _)),
      ← Finset.mul_sum]
    congr 1
    rw [show Finset.Icc (1 : ℤ) ((12 : ℕ) : ℤ) =
        (Finset.range 12).image (fun i : ℕ ↦ (i : ℤ) + 1) by
        ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
        · intro hz; exact ⟨(z - 1).toNat, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega,
      Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    simp_rw [hst]
    simp [Finset.sum_range_succ, ex12Strain]
    norm_num
  have hRHS_pos : 0 < storedEnergyResidual mesh12 ex12Phi 10 ex12YH ex12V := by
    rw [hRHS, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hj0, hj1, hst]; norm_num [ex12Strain, atomSpacing_def]
  rw [← Real.sqrt_sq (mul_nonneg (storedResidualEstimatorRaw_nonneg _ _ _) (atomH1Norm_nonneg _ _)),
    ← Real.sqrt_sq hRHS_pos.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
  rw [mul_pow, hEst, hH1, hRHS, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [hj0, hj1, hst]
  norm_num [ex12Strain, atomSpacing_def]

end Papers.arxiv_1112_5480
end
