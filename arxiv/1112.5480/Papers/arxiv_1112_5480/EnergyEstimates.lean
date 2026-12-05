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

public import Papers.arxiv_1112_5480.ErrorEstimates

/-!
# A Posteriori Error Estimates for the Total Energy (Section 5.2 & Appendix A)

Formalizes Section 5.2 and Appendix A (energy-difference identities) of Hao Wang, *A Posteriori
Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, lines 1584–1796 and 2076–2365), under standard Lean axioms.

## Main declarations

* `bondStoredEnergyDiff`, `jumpEnergyCont`, `jumpEnergyLa`, `jumpEnergyRa`,
  `activeNodeEnergyJump`, `atomStoredEnergy_projDeformQCToAtom_sub_qcStoredEnergy`.
* `energyStoredElemIndicator`, `sum_energyStoredElemIndicator_eq`,
  `abs_atomStoredEnergy_proj_sub_qcStoredEnergy_le`.
* `energyExtElemIndicator`, `energyExtElemIndicator_eq_zero_of_aligned_atomElem`,
  `qcExtPairing_eq_elem_sum`, `abs_atomExtPairing_proj_sub_qcExtPairing_le`.
* `abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le` (**Lemma 10**),
  `abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le` (combined energy error estimate).

## Formalization Notes

* Counterexamples to literal `APosteriori.tex` (`arXiv:1112.5480v1`) statements are formalized
  in `EnergyCounterexample.lean`: lines 1659–1673 omit absolute values
  around `[[\phi]]` (`lemma10_signedIndicator_counterexample`); line 1654 sums `\eta_E^f` only over
  `K_c` instead of `1..K` (`lemma10_contOnlyExt_counterexample`, matching lines 1782–1795 in the
  proof); and lines 1732–1771, 2173–2175, 2237–2238, 2241–2266, 2328–2329, and 2361–2364
  misstate stored-energy jump coefficients (`lemma10_paperJump_counterexample`: `2\varepsilon` vs
  `(1/2)\varepsilon` in `b₁, b₂`, `(1+\theta)\theta` vs `1+\theta`, omitted `2` before
  `\phi(...)`, swapped `\theta` and `2-\theta` in Case 1 `b₂`, omitted Case 2 `b₂` in Appendix A
  at 2241–2266, and `b₀` copied into Appendix A Case 3 `b₂` at 2328–2329).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 1. Stored-Energy Difference Across Crossing Bonds (`Lemma 10` & Appendix A) -/

/-- Single-bond stored-energy discrepancy
`ε φ(r_b D_b y_h) - (qcAtomBondEnergy + qcContBondEnergy)` (`\label{Eq:ResEnStoreEachBond}`). -/
def bondStoredEnergyDiff {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (b : Bond N) : ℝ :=
  atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y_h) -
    (qcAtomBondEnergy M φ y_h b + qcContBondEnergy M φ y_h b)

/-- Definitional unfolding of `bondStoredEnergyDiff`. -/
theorem bondStoredEnergyDiff_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (b : Bond N) :
    bondStoredEnergyDiff M φ y_h b =
      atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y_h) -
        (qcAtomBondEnergy M φ y_h b + qcContBondEnergy M φ y_h b) := by rfl

/-- Purely atomistic bonds contribute `0` to `bondStoredEnergyDiff`. -/
theorem bondStoredEnergyDiff_eq_zero_of_subset_atomRegion {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ)
    (b : Bond N) (hsub : bondIoo b ⊆ M.atomRegion) : bondStoredEnergyDiff M φ y_h b = 0 := by
  rw [bondStoredEnergyDiff_def, qcBondEnergy_eq_atom_of_subset_atomRegion M φ y_h b hsub, sub_self]

/-- Single-element continuum bonds contribute `0` to `bondStoredEnergyDiff`. -/
theorem bondStoredEnergyDiff_eq_zero_of_subset_contElem {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ}
    {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (b : Bond N) {k : Fin M.K}
    (hk : M.isContinuumElem k) (m : ℤ)
    (hsub : bondIoo b ⊆ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ))) :
    bondStoredEnergyDiff M φ y_h b = 0 := by
  rw [bondStoredEnergyDiff_def, qcBondEnergy_eq_atom_of_subset_contElem M φ hy b hk m hsub,
    sub_self]

/-- Exact repaired energy jump `[[\phi]]` for crossing bond `s : Fin 3` across an interior
continuum node `p ∈ interiorContNodes M` (Appendix A Case 1, lines 2076–2176). -/
def jumpEnergyCont {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (s : Fin 3) : ℝ :=
  let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p; let yR := qcElemSlope M y_h (qcNextElem M p)
  match s.val with
  | 0 => ε * (φ ((1 - θ) * yR + θ * yL) - (1 - θ) * φ yR - θ * φ yL)
  | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR + (1 + θ) * yL) -
      (1 + θ) * φ (2 * yL) - (1 - θ) * φ (2 * yR))
  | _ => (ε / 2) * (2 * φ ((2 - θ) * yR + θ * yL) -
      (2 - θ) * φ (2 * yR) - θ * φ (2 * yL))

/-- Definitional unfolding of `jumpEnergyCont`. -/
theorem jumpEnergyCont_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (s : Fin 3) :
    jumpEnergyCont M φ y_h p s =
      let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
      let yL := qcElemSlope M y_h p; let yR := qcElemSlope M y_h (qcNextElem M p)
      match s.val with
      | 0 => ε * (φ ((1 - θ) * yR + θ * yL) - (1 - θ) * φ yR - θ * φ yL)
      | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR + (1 + θ) * yL) -
          (1 + θ) * φ (2 * yL) - (1 - θ) * φ (2 * yR))
      | _ => (ε / 2) * (2 * φ ((2 - θ) * yR + θ * yL) -
          (2 - θ) * φ (2 * yR) - θ * φ (2 * yL)) := by rfl

/-- Exact repaired energy jump `[[\phi]]` for crossing bond `s : Fin 3` across left interface
`laNode M i` (Appendix A Case 2, lines 2181–2266). -/
def jumpEnergyLa {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (s : Fin 3) : ℝ :=
  let p := laNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
  let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
  match s.val with
  | 0 => ε * (φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * φ yR1 - θ * φ yL)
  | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR1 + (1 + θ) * yL) -
      (1 - θ) * φ (2 * yR1) - (1 + θ) * φ (2 * yL))
  | _ => (ε / 2) * (2 * φ (yR2 + (1 - θ) * yR1 + θ * yL) -
      (2 - θ) * φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) - θ * φ (2 * yL))

/-- Definitional unfolding of `jumpEnergyLa`. -/
theorem jumpEnergyLa_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (s : Fin 3) :
    jumpEnergyLa M φ y_h i s =
      let p := laNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
      let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
      let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
      match s.val with
      | 0 => ε * (φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * φ yR1 - θ * φ yL)
      | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR1 + (1 + θ) * yL) -
          (1 - θ) * φ (2 * yR1) - (1 + θ) * φ (2 * yL))
      | _ => (ε / 2) * (2 * φ (yR2 + (1 - θ) * yR1 + θ * yL) -
          (2 - θ) * φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) - θ * φ (2 * yL)) := by
  rfl

/-- Exact repaired energy jump `[[\phi]]` for crossing bond `s : Fin 3` across right interface
`raNode M i`, with `yL2 = yL` when `θ = 0` (Appendix A Case 3, lines 2271–2365). -/
def jumpEnergyRa {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (s : Fin 3) : ℝ :=
  let p := raNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p
  let yL2 := if θ = 0 then yL else qcElemSlope M y_h (qcPrevElem M p)
  let yR := qcElemSlope M y_h (qcNextElem M p)
  match s.val with
  | 0 => ε * (φ ((1 - θ) * yR + θ * yL) - θ * φ yL - (1 - θ) * φ yR)
  | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR + θ * yL + yL2) -
      (1 + θ) * φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) - (1 - θ) * φ (2 * yR))
  | _ => (ε / 2) * (2 * φ ((2 - θ) * yR + θ * yL) -
      θ * φ (2 * yL) - (2 - θ) * φ (2 * yR))

/-- Definitional unfolding of `jumpEnergyRa`. -/
theorem jumpEnergyRa_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (s : Fin 3) :
    jumpEnergyRa M φ y_h i s =
      let p := raNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
      let yL := qcElemSlope M y_h p
      let yL2 := if θ = 0 then yL else qcElemSlope M y_h (qcPrevElem M p)
      let yR := qcElemSlope M y_h (qcNextElem M p)
      match s.val with
      | 0 => ε * (φ ((1 - θ) * yR + θ * yL) - θ * φ yL - (1 - θ) * φ yR)
      | 1 => (ε / 2) * (2 * φ ((1 - θ) * yR + θ * yL + yL2) -
          (1 + θ) * φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) - (1 - θ) * φ (2 * yR))
      | _ => (ε / 2) * (2 * φ ((2 - θ) * yR + θ * yL) -
          θ * φ (2 * yL) - (2 - θ) * φ (2 * yR)) := by rfl

/-- Unified crossing-bond stored-energy jump `[[\phi]]` at active node `p : Fin M.K`
(`s : Fin 3`). -/
def activeNodeEnergyJump {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (s : Fin 3) :
    ℝ := by
  classical
  exact if h1 : ∃ i : Fin M.M, p = laNode M i then jumpEnergyLa M φ y_h h1.choose s
    else if h2 : ∃ i : Fin M.M, p = raNode M i then jumpEnergyRa M φ y_h h2.choose s
    else jumpEnergyCont M φ y_h p s

/-- Evaluation of `activeNodeEnergyJump` at a left interface `laNode M i`. -/
theorem activeNodeEnergyJump_laNode {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M)
    (s : Fin 3) : activeNodeEnergyJump M φ y_h (laNode M i) s = jumpEnergyLa M φ y_h i s := by
  classical
  have h1 : ∃ i' : Fin M.M, laNode M i = laNode M i' := ⟨i, rfl⟩
  rw [activeNodeEnergyJump, dite_eq_left h1, laNode_injective M h1.choose_spec.symm]

/-- Evaluation of `activeNodeEnergyJump` at a right interface `raNode M i`. -/
theorem activeNodeEnergyJump_raNode {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M)
    (s : Fin 3) : activeNodeEnergyJump M φ y_h (raNode M i) s = jumpEnergyRa M φ y_h i s := by
  classical
  have hno : ¬ ∃ i' : Fin M.M, raNode M i = laNode M i' := by
    rintro ⟨i', hi'⟩
    have h1 := ((activeNode_trichotomy M (laNode M i')).1.mpr ⟨i', rfl⟩).1
    have h2 := ((activeNode_trichotomy M (raNode M i)).2.mpr ⟨i, rfl⟩).1
    rw [hi'] at h2; exact (M.isContinuumElem_def _).mp h1 h2
  have h2 : ∃ i' : Fin M.M, raNode M i = raNode M i' := ⟨i, rfl⟩
  rw [activeNodeEnergyJump, dite_eq_right hno, dite_eq_left h2,
    raNode_injective M h2.choose_spec.symm]

/-- Evaluation of `activeNodeEnergyJump` at an interior continuum node `p ∈ interiorContNodes M`.
-/
theorem activeNodeEnergyJump_interior {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) {p : Fin M.K}
    (hp : p ∈ interiorContNodes M) (s : Fin 3) :
    activeNodeEnergyJump M φ y_h p s = jumpEnergyCont M φ y_h p s := by
  classical
  have hpi := (isInteriorContNode_def M p).mp ((mem_interiorContNodes_iff M p).mp hp)
  have hno1 : ¬ ∃ i : Fin M.M, p = laNode M i := by
    rintro ⟨i, rfl⟩
    exact (M.isContinuumElem_def _).mp hpi.2
      ((activeNode_trichotomy M (laNode M i)).1.mpr ⟨i, rfl⟩).2
  have hno2 : ¬ ∃ i : Fin M.M, p = raNode M i := by
    rintro ⟨i, rfl⟩
    exact (M.isContinuumElem_def _).mp hpi.1
      ((activeNode_trichotomy M (raNode M i)).2.mpr ⟨i, rfl⟩).1
  rw [activeNodeEnergyJump, dite_eq_right hno1, dite_eq_right hno2]

private lemma bondStoredEnergyDiff_of_split {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ)
    (p : Fin M.K) (s : Fin 3) {d0 d1 d2 e0a e0c e1a e1c e2a e2c j0 j1 j2 : ℝ}
    (h0 : (1 : ℝ) * bondDiffQuot (crossingBond M p 0) y_h = d0 ∧
      qcAtomBondEnergy M φ y_h (crossingBond M p 0) = e0a ∧
      qcContBondEnergy M φ y_h (crossingBond M p 0) = e0c)
    (h1 : (2 : ℝ) * bondDiffQuot (crossingBond M p 1) y_h = d1 ∧
      qcAtomBondEnergy M φ y_h (crossingBond M p 1) = e1a ∧
      qcContBondEnergy M φ y_h (crossingBond M p 1) = e1c)
    (h2 : (2 : ℝ) * bondDiffQuot (crossingBond M p 2) y_h = d2 ∧
      qcAtomBondEnergy M φ y_h (crossingBond M p 2) = e2a ∧
      qcContBondEnergy M φ y_h (crossingBond M p 2) = e2c)
    (he0 : atomSpacing N * φ d0 - (e0a + e0c) = j0)
    (he1 : atomSpacing N * φ d1 - (e1a + e1c) = j1)
    (he2 : atomSpacing N * φ d2 - (e2a + e2c) = j2) :
    bondStoredEnergyDiff M φ y_h (crossingBond M p s) =
      match s.val with | 0 => j0 | 1 => j1 | _ => j2 := by
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · have hr : ((crossingBond M p 0).range : ℝ) = 1 := by simp [crossingBond_zero]
    rw [bondStoredEnergyDiff_def, hr, h0.1, h0.2.1, h0.2.2, he0]; rfl
  · have hr : ((crossingBond M p 1).range : ℝ) = 2 := by simp [crossingBond_one]
    rw [bondStoredEnergyDiff_def, hr, h1.1, h1.2.1, h1.2.2, he1]; rfl
  · have hr : ((crossingBond M p 2).range : ℝ) = 2 := by simp [crossingBond_two]
    rw [bondStoredEnergyDiff_def, hr, h2.1, h2.2.1, h2.2.2, he2]; rfl

/-- Single-bond identity `bondStoredEnergyDiff M φ y_h (crossingBond M p s) = activeNodeEnergyJump`
across an interior continuum node `p ∈ interiorContNodes M`. -/
theorem bondStoredEnergyDiff_interior {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ}
    (hy : IsQCDeform M F y_h) {p : Fin M.K} (hp : p ∈ interiorContNodes M) (s : Fin 3) :
    bondStoredEnergyDiff M φ y_h (crossingBond M p s) = activeNodeEnergyJump M φ y_h p s := by
  have hs := interiorContNode_crossing_split M φ hy hp
  rw [activeNodeEnergyJump_interior M φ y_h hp s, jumpEnergyCont_def]
  exact bondStoredEnergyDiff_of_split M φ y_h p s hs.1 hs.2.1 hs.2.2
    (by ring) (by ring) (by ring)

/-- Single-bond identity `bondStoredEnergyDiff M φ y_h (crossingBond M (laNode M i) s) =
activeNodeEnergyJump` across a left interface node `laNode M i`. -/
theorem bondStoredEnergyDiff_laNode {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (i : Fin M.M) (s : Fin 3) :
    bondStoredEnergyDiff M φ y_h (crossingBond M (laNode M i) s) =
      activeNodeEnergyJump M φ y_h (laNode M i) s := by
  have hs := laNode_crossing_split M halign φ hy i
  rw [activeNodeEnergyJump_laNode, jumpEnergyLa_def]
  exact bondStoredEnergyDiff_of_split M φ y_h (laNode M i) s hs.1 hs.2.1 hs.2.2
    (by ring) (by ring) (by ring)

/-- Single-bond identity `bondStoredEnergyDiff M φ y_h (crossingBond M (raNode M i) s) =
activeNodeEnergyJump` across a right interface node `raNode M i`. -/
theorem bondStoredEnergyDiff_raNode {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (i : Fin M.M) (s : Fin 3) :
    bondStoredEnergyDiff M φ y_h (crossingBond M (raNode M i) s) =
      activeNodeEnergyJump M φ y_h (raNode M i) s := by
  have hs := raNode_crossing_split M halign φ hy i
  rw [activeNodeEnergyJump_raNode, jumpEnergyRa_def]
  exact bondStoredEnergyDiff_of_split M φ y_h (raNode M i) s hs.1 hs.2.1 hs.2.2
    (by ring) (by ring) (by ring)

/-- Exact crossing-bond identity (`APosteriori.tex`, lines 1720–1725) for the stored-energy
discrepancy `E_a(J_{U_qc} y_h) - E_{qc}(y_h)`. -/
theorem atomStoredEnergy_projDeformQCToAtom_sub_qcStoredEnergy {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) :
    atomStoredEnergy N φ (projDeformQCToAtom N F y_h) - qcStoredEnergy M φ y_h =
      ∑ p ∈ activeNodes M, ∑ s : Fin 3, activeNodeEnergyJump M φ y_h p s := by
  have hsum : atomStoredEnergy N φ (projDeformQCToAtom N F y_h) - qcStoredEnergy M φ y_h =
      ∑ b : Bond N, bondStoredEnergyDiff M φ y_h b := by
    rw [atomStoredEnergy_def, qcStoredEnergy_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [bondStoredEnergyDiff_def, bondDiffQuot_projDeformQCToAtom M.hN F y_h b]
  rw [hsum, sum_bond_eq_sum_crossing_split M _
      (bondStoredEnergyDiff_eq_zero_of_subset_atomRegion M φ y_h)
      (fun b k m hk hc ↦ bondStoredEnergyDiff_eq_zero_of_subset_contElem M φ hy b hk m hc),
    sum_activeNodes_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact bondStoredEnergyDiff_laNode M halign φ hy i s
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact bondStoredEnergyDiff_raNode M halign φ hy i s
  · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact bondStoredEnergyDiff_interior M φ hy hp s

/-- Repaired element-wise stored-energy error indicator `η_{E,k}^e` (`APosteriori.tex` lines
1658–1674, adding absolute values and endpoint weights `1/2` / `1` consistently across
continuum elements). -/
def energyStoredElemIndicator {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) : ℝ :=
  let pL := qcPrevElem M k
  storedEndpointWeight M pL * (∑ s : Fin 3, |activeNodeEnergyJump M φ y_h pL s|) +
    storedEndpointWeight M k * (∑ s : Fin 3, |activeNodeEnergyJump M φ y_h k s|)

/-- Definitional unfolding of `energyStoredElemIndicator`. -/
theorem energyStoredElemIndicator_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) :
    energyStoredElemIndicator M φ y_h k =
      storedEndpointWeight M (qcPrevElem M k) *
          (∑ s : Fin 3, |activeNodeEnergyJump M φ y_h (qcPrevElem M k) s|) +
        storedEndpointWeight M k *
          (∑ s : Fin 3, |activeNodeEnergyJump M φ y_h k s|) := by rfl

/-- Nonnegativity of `energyStoredElemIndicator`. -/
theorem energyStoredElemIndicator_nonneg {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (k : Fin M.K) :
    0 ≤ energyStoredElemIndicator M φ y_h k := by
  classical
  rw [energyStoredElemIndicator_def]
  have hw : ∀ p : Fin M.K, 0 ≤ storedEndpointWeight M p := fun p ↦ by
    rw [storedEndpointWeight_def]; split_ifs <;> norm_num
  exact add_nonneg (mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (mul_nonneg (hw _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Equality of the continuum-element stored-energy indicator sum and the active-node sum of
absolute crossing-bond energy jumps. -/
theorem sum_energyStoredElemIndicator_eq {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) :
    (∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_h k) =
      ∑ p ∈ activeNodes M, ∑ s : Fin 3, |activeNodeEnergyJump M φ y_h p s| := by
  classical
  let term : Fin M.K → ℝ := fun p ↦ ∑ s : Fin 3, |activeNodeEnergyJump M φ y_h p s|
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
  simp only [energyStoredElemIndicator_def, Finset.sum_add_distrib]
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

/-- Stored-energy difference bound (`Lemma 10` stored part):
`|E_a(J_{U_qc} y_h) - E_{qc}(y_h)| ≤ ∑_{k ∈ K_c} energyStoredElemIndicator M φ y_h k`. -/
theorem abs_atomStoredEnergy_proj_sub_qcStoredEnergy_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) :
    |atomStoredEnergy N φ (projDeformQCToAtom N F y_h) - qcStoredEnergy M φ y_h| ≤
      ∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_h k := by
  rw [atomStoredEnergy_projDeformQCToAtom_sub_qcStoredEnergy M halign φ hy,
    sum_energyStoredElemIndicator_eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _)

/-! ### 2. External-Force Energy Difference, Lemma 10 & Main Energy Error Estimate -/

/-- Element-wise external-force quadrature error indicator `η_{E,k}^f` on `k : Fin M.K`
(`APosteriori.tex`, lines 1782–1795, exact integral difference on `[x^h_{k-1}, x^h_k]`).
-/
def energyExtElemIndicator {N : ℕ} (M : QCMesh N) (f y_h : ℝ → ℝ) (F : ℝ) (k : Fin M.K) : ℝ :=
  let g : ℝ → ℝ := fun t ↦ f t * (y_h t - F * t)
  |(∫ x in M.nodes k.castSucc..M.nodes k.succ, atomInterp N g x) -
    (1 / 2) * (M.nodes k.succ - M.nodes k.castSucc) *
      (g (M.nodes k.castSucc) + g (M.nodes k.succ))|

/-- Definitional unfolding of `energyExtElemIndicator`. -/
theorem energyExtElemIndicator_def {N : ℕ} (M : QCMesh N) (f y_h : ℝ → ℝ) (F : ℝ)
    (k : Fin M.K) :
    energyExtElemIndicator M f y_h F k =
      let g : ℝ → ℝ := fun t ↦ f t * (y_h t - F * t)
      |(∫ x in M.nodes k.castSucc..M.nodes k.succ, atomInterp N g x) -
        (1 / 2) * (M.nodes k.succ - M.nodes k.castSucc) *
          (g (M.nodes k.castSucc) + g (M.nodes k.succ))| := by rfl

/-- Nonnegativity of `energyExtElemIndicator`. -/
theorem energyExtElemIndicator_nonneg {N : ℕ} (M : QCMesh N) (f y_h : ℝ → ℝ) (F : ℝ)
    (k : Fin M.K) : 0 ≤ energyExtElemIndicator M f y_h F k := abs_nonneg _

/-- On any atomistic element `k` whose endpoints are aligned with `ε ℤ`, `energyExtElemIndicator`
vanishes identically. -/
theorem energyExtElemIndicator_eq_zero_of_aligned_atomElem {N : ℕ} (M : QCMesh N)
    (f y_h : ℝ → ℝ) (F : ℝ) {k : Fin M.K} (hk : M.isAtomElem k)
    (hL : M.isNodeAtomAligned k.castSucc) (hR : M.isNodeAtomAligned k.succ) :
    energyExtElemIndicator M f y_h F k = 0 := by
  have hN := M.hN; have hε := atomSpacing_pos hN
  obtain ⟨i, hLa, hRa⟩ := (M.isAtomElem_def k).mp hk
  obtain ⟨ℓ₀, hℓ₀⟩ := (QCMesh.isNodeAtomAligned_def M k.castSucc).mp hL
  obtain ⟨ℓ₁, hℓ₁⟩ := (QCMesh.isNodeAtomAligned_def M k.succ).mp hR
  have hlt_real : (ℓ₀ : ℝ) * atomSpacing N < (ℓ₁ : ℝ) * atomSpacing N := by
    rw [← hℓ₀, ← hℓ₁]; exact M.strictMono Fin.castSucc_lt_succ
  have hlt_int : ℓ₀ < ℓ₁ := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hε).mp hlt_real
  have hsucc : ℓ₁ = ℓ₀ + 1 := by
    by_contra hne
    have hmem_int : ((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N ∈
        Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) := by
      have hLa_le : M.nodes (M.La i) ≤ (ℓ₀ : ℝ) * atomSpacing N := by
        rw [← hℓ₀]; exact M.strictMono.monotone (Fin.le_iff_val_le_val.mpr hLa)
      have hRa_ge : (ℓ₁ : ℝ) * atomSpacing N ≤ M.nodes (M.Ra i) := by
        rw [← hℓ₁]; exact M.strictMono.monotone (Fin.le_iff_val_le_val.mpr hRa)
      have h1 : (ℓ₀ : ℝ) * atomSpacing N < ((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N :=
        mul_lt_mul_of_pos_right (by push_cast; linarith) hε
      have h2 : ((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N < (ℓ₁ : ℝ) * atomSpacing N :=
        mul_lt_mul_of_pos_right (by exact_mod_cast (show ℓ₀ + 1 < ℓ₁ by omega)) hε
      exact ⟨lt_of_le_of_lt hLa_le h1, lt_of_lt_of_le h2 hRa_ge⟩
    obtain ⟨j, hj⟩ := M.atom_mem_nodes i (ℓ₀ + 1) hmem_int
    have hj1 : k.castSucc.val < j.val := M.strictMono.lt_iff_lt.mp (by
      rw [hℓ₀, hj]; exact mul_lt_mul_of_pos_right (by push_cast; linarith) hε)
    have hj2 : j.val < k.succ.val := M.strictMono.lt_iff_lt.mp (by
      rw [hℓ₁, hj]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show ℓ₀ + 1 < ℓ₁ by omega)) hε)
    simp only [Fin.val_castSucc, Fin.val_succ] at hj1 hj2; omega
  let g : ℝ → ℝ := fun t ↦ f t * (y_h t - F * t)
  have heq : (∫ x in M.nodes k.castSucc..M.nodes k.succ, atomInterp N g x) =
      (1 / 2) * (M.nodes k.succ - M.nodes k.castSucc) *
        (g (M.nodes k.castSucc) + g (M.nodes k.succ)) := by
    rw [hℓ₀, hℓ₁, hsucc]
    have hlt := mul_lt_mul_of_pos_right (by push_cast; linarith : (ℓ₀ : ℝ) < ((ℓ₀ + 1 : ℤ) : ℝ)) hε
    have hint1 : (∫ x in ((ℓ₀ : ℝ) * atomSpacing N)..(((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N),
        atomInterp N g x) =
        ∫ x in ((ℓ₀ : ℝ) * atomSpacing N)..(((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N),
          endpointAffineInterp ((ℓ₀ : ℝ) * atomSpacing N) (((ℓ₀ + 1 : ℤ) : ℝ) * atomSpacing N)
            g x := by
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        atomInterp_eq_on_Ico hN g ℓ₀ ⟨hx.1.le, hx.2⟩
    rw [hint1, integral_endpointAffineInterp hlt.le]; ring
  rw [energyExtElemIndicator_def]; dsimp only; rw [heq, sub_self, abs_zero]

/-- Element-wise trapezoidal sum representation of `qcExtPairing M g 1` for `1`-periodic `g`. -/
theorem qcExtPairing_eq_elem_sum {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    qcExtPairing M g (fun _ ↦ 1) =
      ∑ k : Fin M.K, (1 / 2) * (M.nodes k.succ - M.nodes k.castSucc) *
        (g (M.nodes k.castSucc) + g (M.nodes k.succ)) := by
  have hfn : (fun t ↦ g t * (1 : ℝ)) = g := funext fun t ↦ mul_one (g t)
  rw [qcExtPairing_def, hfn, (qcInterp_eq_periodicP1ShiftInterp M hg).1,
    integral_periodicP1ShiftInterp_eq_sum zero_lt_one _ _ _ (by rwa [sub_zero]) 0]
  refine Finset.sum_bij (fun (k : Fin (M.K - 1 + 1)) _ ↦ ⟨k.val, by have := M.hK; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
    (fun j _ ↦ ⟨⟨j.val, by have := M.hK; omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun k _ ↦ ?_
  have h0 : shiftNodes M.hK M.nodes k.castSucc =
      M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).castSucc := by
    simp only [shiftNodes_apply]; congr 1
  have h1 : shiftNodes M.hK M.nodes k.succ =
      M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).succ := by
    simp only [shiftNodes_apply]; congr 1
  rw [h0, h1]; ring

/-- External-force energy difference bound (`Lemma 10` external part):
`|⟨f, J_{U_qc} y_h - F ·⟩_ε - ⟨f, y_h - F ·⟩_h| ≤ ∑ k, energyExtElemIndicator M f y_h F k`.
-/
theorem abs_atomExtPairing_proj_sub_qcExtPairing_le {N : ℕ} (M : QCMesh N)
    {f y_h : ℝ → ℝ} {F : ℝ} (hf : IsAtomisticDisp N f) (hy : IsQCDeform M F y_h) :
    |atomExtPairing N f (fun x ↦ projDeformQCToAtom N F y_h x - F * x) -
        qcExtPairing M f (fun x ↦ y_h x - F * x)| ≤
      ∑ k : Fin M.K, energyExtElemIndicator M f y_h F k := by
  have hN := M.hN
  obtain ⟨u, hu, hy_eq⟩ := (isQCDeform_def M F y_h).mp hy
  let g : ℝ → ℝ := fun t ↦ f t * (y_h t - F * t)
  have hu_eq : (fun x ↦ y_h x - F * x) = u := funext fun x ↦ by rw [hy_eq x]; ring
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    have h1 : y_h (t + 1) - F * (t + 1) = u (t + 1) := congrFun hu_eq (t + 1)
    have h2 : y_h t - F * t = u t := congrFun hu_eq t
    simp only [g, hf.periodic t, h1, h2, hu.periodic t]
  have hproj_eq : atomExtPairing N f (fun x ↦ projDeformQCToAtom N F y_h x - F * x) =
      atomExtPairing N f (fun x ↦ y_h x - F * x) := by
    let C := -(atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (y_h ((ℓ : ℝ) * atomSpacing N) - F * ((ℓ : ℝ) * atomSpacing N)))
    have hper1 : Function.Periodic (fun x ↦ projDeformQCToAtom N F y_h x - F * x) 1 := by
      have hdeform := isAtomisticDeform_projDeformQCToAtom hy
      obtain ⟨w, hw, hpw⟩ := (isAtomisticDeform_def N F _).mp hdeform
      rw [show (fun x ↦ projDeformQCToAtom N F y_h x - F * x) = w from
        funext fun x ↦ by rw [hpw x]; ring]
      exact hw.periodic
    have hf_disc := (isAtomisticDisp_iff_isDiscreteAtomDisp hf.interp_eq).mp hf
    rw [atomExtPairing_eq_sum hN hf.periodic hper1,
      atomExtPairing_eq_sum hN hf.periodic (by rw [hu_eq]; exact hu.periodic),
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    have hterm : ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        atomSpacing N * atomVec N f ℓ *
            atomVec N (fun x ↦ projDeformQCToAtom N F y_h x - F * x) ℓ -
          atomSpacing N * atomVec N f ℓ * atomVec N (fun x ↦ y_h x - F * x) ℓ =
        C * (atomSpacing N * atomVec N f ℓ) := fun ℓ _ ↦ by
      simp only [atomVec_apply, projDeformQCToAtom_eq_atomInterp_sub, atomInterp_atom hN y_h ℓ]
      dsimp only [C]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, hf_disc.sum_zero, mul_zero]
  have ha_sum : atomExtPairing N f (fun x ↦ y_h x - F * x) =
      ∑ k : Fin M.K, ∫ x in M.nodes k.castSucc..M.nodes k.succ, atomInterp N g x := by
    rw [atomExtPairing_def]
    have hsh := intervalIntegral_periodic_eq_shift (a := 0) (b := 1)
      (by simpa [sub_zero] using periodic_atomInterp N hg_per) (M.nodes 0)
    rw [sub_zero, ← M.period_eq] at hsh
    let y := shiftNodes M.hK M.nodes
    have hyl : y (Fin.last (M.K - 1 + 1)) = M.nodes (Fin.last M.K) := by
      simp only [y, shiftNodes_apply]; congr 1; ext; simp
    have hy0 : y 0 = M.nodes 0 := by simp [y]
    have hint : ∀ k : Fin (M.K - 1 + 1), IntervalIntegrable (atomInterp N g) volume
        (y k.castSucc) (y k.succ) := fun _ ↦ (continuous_atomInterp hN g).intervalIntegrable _ _
    rw [hsh, ← hy0, ← hyl, integral_subdivision_eq_sum hint]
    refine Finset.sum_bij (fun (k : Fin (M.K - 1 + 1)) _ ↦ ⟨k.val, by have := M.hK; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j _ ↦ ⟨⟨j.val, by have := M.hK; omega⟩, Finset.mem_univ _, by ext; rfl⟩) fun k _ ↦ ?_
    have h0 : shiftNodes M.hK M.nodes k.castSucc =
        M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).castSucc := by
      simp only [shiftNodes_apply]; congr 1
    have h1 : shiftNodes M.hK M.nodes k.succ =
        M.nodes (⟨k.val, by have := M.hK; omega⟩ : Fin M.K).succ := by
      simp only [shiftNodes_apply]; congr 1
    simp only [y, h0, h1, g]
  have hq_sum : qcExtPairing M f (fun x ↦ y_h x - F * x) =
      ∑ k : Fin M.K, (1 / 2) * (M.nodes k.succ - M.nodes k.castSucc) *
        (g (M.nodes k.castSucc) + g (M.nodes k.succ)) := by
    have h := qcExtPairing_eq_elem_sum M hg_per
    rw [qcExtPairing_def] at h ⊢
    simpa [g] using h
  rw [hproj_eq, ha_sum, hq_sum, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **Lemma 10 (`APosteriori.tex`, lines 1651–1675, repaired)**:
For `y_h ∈ Y_qc` on an interior-aligned mesh `M` and `f ∈ U`:
`|E_a(J_{U_qc} y_h) - E_{qc}(y_h)| ≤ ∑_{k ∈ K_c} η_{E,k}^e + ∑_{k=1}^K η_{E,k}^f`. -/
theorem abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) (φ : ℝ → ℝ) {F : ℝ} {f y_h : ℝ → ℝ}
    (hf : IsAtomisticDisp N f) (hy : IsQCDeform M F y_h) :
    |atomTotalEnergy N φ F f (projDeformQCToAtom N F y_h) - qcTotalEnergy M φ F f y_h| ≤
      (∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_h k) +
        (∑ k : Fin M.K, energyExtElemIndicator M f y_h F k) := by
  rw [atomTotalEnergy_def, qcTotalEnergy_def,
    show (atomStoredEnergy N φ (projDeformQCToAtom N F y_h) -
        atomExtPairing N f (fun x ↦ projDeformQCToAtom N F y_h x - F * x)) -
        (qcStoredEnergy M φ y_h - qcExtPairing M f (fun x ↦ y_h x - F * x)) =
      (atomStoredEnergy N φ (projDeformQCToAtom N F y_h) - qcStoredEnergy M φ y_h) -
        (atomExtPairing N f (fun x ↦ projDeformQCToAtom N F y_h x - F * x) -
          qcExtPairing M f (fun x ↦ y_h x - F * x)) by ring]
  exact (abs_sub _ _).trans (add_le_add
    (abs_atomStoredEnergy_proj_sub_qcStoredEnergy_le M halign φ hy)
    (abs_atomExtPairing_proj_sub_qcExtPairing_le M hf hy))

/-- **Main A Posteriori Total-Energy Error Estimate (Section 5.2, lines 1584–1796, repaired)**:
Combining Theorem 8 (`abs_atomH1Norm_error_le`), Lemma 9 (`abs_atomTotalEnergy_sub_le`), and
Lemma 10 (`abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le`), yields the computable upper bound on
`|E_a(y_a) - E_{qc}(y_{qc})|`. -/
theorem abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le {N : ℕ} (M : QCMesh N)
    (halign : M.AtomInteriorAligned) {φ : ℝ → ℝ} {rStar F : ℝ}
    (hφ : IsInteractionPotential φ rStar)
    (hM2 : BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici (rStar / 4)))
    (hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (rStar / 4)))
    {f y_a y_qc : ℝ → ℝ} (hf : IsAtomisticDisp N f)
    (hy_qc : IsQCSolution M φ F f y_qc) (hy_qc_pos : ∀ x : ℝ, 0 < qcInterpDeriv M y_qc x)
    (hy_min : ∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ)
    (hA_pos : 0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)))
    (hy_a : IsAtomisticSolution N φ F f y_a) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_close : atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_a) ℓ -
      atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ) ≤ τ)
    (hτ1 : τ ≤ rStar / 4)
    (hτ2 : hessianLipConst φ (rStar / 4) * τ ≤
      stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) / 2) :
    |atomTotalEnergy N φ F f y_a - qcTotalEnergy M φ F f y_qc| ≤
      energyLipConst φ (rStar / 4) *
          ((2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
            (storedResidualEstimator M φ y_qc + externalResidualEstimator M f)) ^ 2 +
        (∑ k ∈ continuumElements M, energyStoredElemIndicator M φ y_qc k) +
        (∑ k : Fin M.K, energyExtElemIndicator M f y_qc F k) := by
  let y_q := projDeformQCToAtom N F y_qc
  have hN := M.hN
  have hq_deform : IsAtomisticDeform N F y_q := isAtomisticDeform_projDeformQCToAtom hy_qc.deform
  have hq_min : ∀ ℓ : ℤ, rStar / 4 ≤ atomStrain N (atomVec N y_q) ℓ := fun ℓ ↦ by
    linarith [hy_min ℓ, hφ.rStar_pos]
  have ha_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y_a) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N y_a) ℓ := atomStrain_periodic_of_deform hy_a.deform
  have hq_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y_q) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N y_q) ℓ := atomStrain_periodic_of_deform hq_deform
  have hdiff_per : ∀ ℓ : ℤ, (atomStrain N (atomVec N y_a) (ℓ + (N : ℤ)) -
      atomStrain N (atomVec N y_q) (ℓ + (N : ℤ))) =
      atomStrain N (atomVec N y_a) ℓ - atomStrain N (atomVec N y_q) ℓ := fun ℓ ↦ by
    rw [ha_per ℓ, hq_per ℓ]
  have ha_min : ∀ ℓ : ℤ, rStar / 4 ≤ atomStrain N (atomVec N y_a) ℓ := fun ℓ ↦ by
    have h_per := (forall_le_iff_Icc_of_periodic hN
      (s := fun m ↦ τ - |atomStrain N (atomVec N y_a) m - atomStrain N (atomVec N y_q) m|)
      (fun m ↦ by simp only [hdiff_per]) 0).mpr fun m hm ↦ sub_nonneg.mpr
      ((abs_le_atomLinfNorm (vb := fun k ↦ atomStrain N (atomVec N y_a) k -
        atomStrain N (atomVec N y_q) k) hm).trans hτ_close)
    have hd := (abs_le.mp (show |atomStrain N (atomVec N y_a) ℓ -
      atomStrain N (atomVec N y_q) ℓ| ≤ τ by linarith [h_per ℓ])).1
    linarith [hy_min ℓ, hτ1]
  have h1 := abs_atomTotalEnergy_sub_le hφ (div_pos hφ.rStar_pos (by norm_num)) hM2
    hf.periodic hy_a hq_deform ha_min hq_min
  have h2 := abs_atomH1Norm_error_le M halign hφ hM3 hf hy_qc hy_qc_pos hy_min hA_pos hy_a
    hτ_pos hτ_close hτ1 hτ2
  have hsq : (atomH1Norm N (fun x ↦ y_a x - y_q x)) ^ 2 ≤
      ((2 / stabilityConst N φ (atomVec N y_q)) *
        (storedResidualEstimator M φ y_qc + externalResidualEstimator M f)) ^ 2 :=
    pow_le_pow_left₀ (atomH1Norm_nonneg N _) h2 2
  have h3 := abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le M halign φ hf hy_qc.deform
  have h12 : |atomTotalEnergy N φ F f y_a - atomTotalEnergy N φ F f y_q| ≤
      energyLipConst φ (rStar / 4) *
        ((2 / stabilityConst N φ (atomVec N y_q)) *
          (storedResidualEstimator M φ y_qc + externalResidualEstimator M f)) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_left hsq (energyLipConst_nonneg φ _))
  have htri : |atomTotalEnergy N φ F f y_a - qcTotalEnergy M φ F f y_qc| ≤
      |atomTotalEnergy N φ F f y_a - atomTotalEnergy N φ F f y_q| +
        |atomTotalEnergy N φ F f y_q - qcTotalEnergy M φ F f y_qc| :=
    abs_sub_le _ _ _
  linarith

end Papers.arxiv_1112_5480

end
