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


public import Papers.arxiv_1112_5480.AtomisticModel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quasicontinuum Mesh, Consistent Energy-Based Coupling, and Patch-Test Consistency

Formalizes the `1`-periodic atomistic/continuum region decomposition, non-atom-aligned QC mesh
`QCMesh`, nodal `P₁` QC displacement and deformation spaces, consistent bond-wise QC stored energy,
the `1`D periodic bond-integral identity, and patch-test consistency
(`E'_a(F·)[v] = E'_{qc}(F·)[v] = 0`) from Hao Wang, *A Posteriori Error Estimates for Energy-Based
Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Section 2.3 and Section
3.2 lines 890–895), under standard Lean axioms.

## Main declarations

* `QCMesh`, `nodeAtomIndex`, `nodeAtomFrac`, `qcInterp`, `qcInterpDeriv`, `IsQCDisp`, `IsQCDeform`.
* `bondAtomLeft`, `bondAtomRight`, `bondIoo_inter_atomRegion`, `qcAtomBondEnergy`,
  `qcContBondEnergy`, `qcStoredEnergy`, `qcStoredEnergyDeriv`.
* `sum_bond_integral_periodic_eq`, `atomStoredEnergyDeriv_homogeneous_eq_zero`,
  `qcStoredEnergyDeriv_homogeneous_eq_zero`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 2.3 (lines
  476–614) and Section 3.2 (lines 890–895).

## Formalization Notes

* `QCMesh.atom_subinterval_width` (`2 * ε ≤ nodes (Ra i) - nodes (La i)`) and
  `QCMesh.AtomInteriorAligned` (all QC nodes strictly inside `(nodes (La i), nodes (Ra i))` lie on
  `ε ℤ`) make explicit the non-degeneracy and interior-alignment conventions used implicitly in
  Section 2.3 and Sections 3–5.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 3. Quasicontinuum Mesh, Spaces, Bond-Density Identity & Consistent Coupling -/

/-- Non-atom-aligned `1`-periodic quasicontinuum mesh `T^h` on `[0, 1]` decomposing `ℝ` into `M`
disjoint open atomistic subintervals `(nodes (La i), nodes (Ra i)) ⊆ (δ, 1 - δ)` per period (`δ >
2 * ε`) and closed continuum elements of length `≥ 2 * ε`. -/
structure QCMesh (N : ℕ) where
  hN : 0 < N
  /-- Number of QC mesh elements per fundamental period. -/
  K : ℕ
  hK : 0 < K
  /-- Strictly increasing node coordinates `x^h_0 < ... < x^h_K = x^h_0 + 1` of one period. -/
  nodes : Fin (K + 1) → ℝ
  strictMono : StrictMono nodes
  period_eq : nodes (Fin.last K) = nodes 0 + 1
  /-- Continuum boundary margin `δ > 2 * ε` separating `Ω_a ∩ [0, 1]` from `{0, 1}`. -/
  δ : ℝ
  two_atomSpacing_lt_δ : 2 * atomSpacing N < δ
  neg_one_lt_nodes_zero : -1 < nodes 0
  neg_δ_lt_nodes_zero : -δ < nodes 0
  nodes_zero_le_zero : nodes 0 ≤ 0
  /-- Number of disjoint connected open atomistic subintervals in `(0, 1)`. -/
  M : ℕ
  /-- Left interface node index `La_i` of the `i`-th atomistic subinterval. -/
  La : Fin M → Fin (K + 1)
  /-- Right interface node index `Ra_i` of the `i`-th atomistic subinterval. -/
  Ra : Fin M → Fin (K + 1)
  La_lt_Ra : ∀ i : Fin M, La i < Ra i
  Ra_lt_La : ∀ ⦃i j : Fin M⦄, i < j → Ra i < La j
  δ_le_nodes_La : ∀ i : Fin M, δ ≤ nodes (La i)
  nodes_Ra_le_one_sub_δ : ∀ i : Fin M, nodes (Ra i) ≤ 1 - δ
  atom_subinterval_width : ∀ i : Fin M, 2 * atomSpacing N ≤ nodes (Ra i) - nodes (La i)
  atom_mem_nodes : ∀ (i : Fin M) (ℓ : ℤ),
    (ℓ : ℝ) * atomSpacing N ∈ Ioo (nodes (La i)) (nodes (Ra i)) →
      ∃ k : Fin (K + 1), nodes k = (ℓ : ℝ) * atomSpacing N
  continuum_elem_len : ∀ k : Fin K,
    (∀ i : Fin M, ¬ ((La i).val ≤ k.val ∧ k.val + 1 ≤ (Ra i).val)) →
      2 * atomSpacing N ≤ nodes k.succ - nodes k.castSucc

theorem QCMesh.δ_pos {N : ℕ} (M : QCMesh N) : 0 < M.δ :=
  lt_trans (mul_pos two_pos (atomSpacing_pos M.hN)) M.two_atomSpacing_lt_δ
theorem QCMesh.atomSubinterval_subset_Ioo {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) ⊆ Ioo M.δ (1 - M.δ) :=
  fun _ hx ↦ ⟨lt_of_le_of_lt (M.δ_le_nodes_La i) hx.1,
    lt_of_lt_of_le hx.2 (M.nodes_Ra_le_one_sub_δ i)⟩
theorem QCMesh.La_pos {N : ℕ} (M : QCMesh N) (i : Fin M.M) : 0 < (M.La i).val := by
  have hlt := lt_of_le_of_lt M.nodes_zero_le_zero (lt_of_lt_of_le M.δ_pos (M.δ_le_nodes_La i))
  by_contra h; push Not at h
  rw [show M.La i = 0 by ext; rw [Fin.val_zero]; omega] at hlt; exact lt_irrefl _ hlt
theorem QCMesh.Ra_lt_K {N : ℕ} (M : QCMesh N) (i : Fin M.M) : (M.Ra i).val < M.K := by
  have hlt : M.nodes (M.Ra i) < M.nodes (Fin.last M.K) := by
    rw [M.period_eq]; linarith [M.nodes_Ra_le_one_sub_δ i, M.neg_δ_lt_nodes_zero]
  by_contra h; push Not at h
  rw [show M.Ra i = Fin.last M.K by ext; rw [Fin.val_last]; omega] at hlt; exact lt_irrefl _ hlt
theorem QCMesh.La_add_two_le_Ra {N : ℕ} (M : QCMesh N) (i : Fin M.M) :
    (M.La i).val + 2 ≤ (M.Ra i).val := by
  have hε := atomSpacing_pos M.hN; let ℓ : ℤ := ⌊M.nodes (M.La i) / atomSpacing N⌋
  have h1 : M.nodes (M.La i) < ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N := by
    simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)
  have hle : (ℓ : ℝ) * atomSpacing N ≤ M.nodes (M.La i) := (le_div_iff₀ hε).mp (Int.floor_le _)
  have h2 : ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N < M.nodes (M.Ra i) := by
    have := M.atom_subinterval_width i; push_cast; linarith
  obtain ⟨k, hk⟩ := M.atom_mem_nodes i (ℓ + 1) ⟨h1, h2⟩; rw [← hk] at h1 h2
  have hk1 : (M.La i).val < k.val := M.strictMono.lt_iff_lt.mp h1
  have hk2 : k.val < (M.Ra i).val := M.strictMono.lt_iff_lt.mp h2
  omega

/-- Predicate identifying atomistic elements `k : Fin M.K`. -/
def QCMesh.isAtomElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) : Prop :=
  ∃ i : Fin M.M, (M.La i).val ≤ k.val ∧ k.val + 1 ≤ (M.Ra i).val
/-- Predicate identifying continuum elements `k : Fin M.K`. -/
def QCMesh.isContinuumElem {N : ℕ} (M : QCMesh N) (k : Fin M.K) : Prop := ¬ M.isAtomElem k
theorem QCMesh.isAtomElem_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    M.isAtomElem k ↔ ∃ i : Fin M.M, (M.La i).val ≤ k.val ∧ k.val + 1 ≤ (M.Ra i).val := by rfl
theorem QCMesh.isContinuumElem_def {N : ℕ} (M : QCMesh N) (k : Fin M.K) :
    M.isContinuumElem k ↔ ¬ M.isAtomElem k := by rfl

/-- Predicate expressing that every QC node strictly inside an open atomistic subinterval
`(M.nodes (M.La i), M.nodes (M.Ra i))` lies on the atomistic lattice `ε ℤ`. -/
def QCMesh.AtomInteriorAligned {N : ℕ} (M : QCMesh N) : Prop :=
  ∀ (i : Fin M.M) (k : Fin (M.K + 1)), (M.La i).val < k.val → k.val < (M.Ra i).val →
    ∃ ℓ : ℤ, M.nodes k = (ℓ : ℝ) * atomSpacing N

/-- Definitional characterization of `QCMesh.AtomInteriorAligned`. -/
theorem QCMesh.atomInteriorAligned_def {N : ℕ} (M : QCMesh N) :
    M.AtomInteriorAligned ↔
      ∀ (i : Fin M.M) (k : Fin (M.K + 1)), (M.La i).val < k.val → k.val < (M.Ra i).val →
        ∃ ℓ : ℤ, M.nodes k = (ℓ : ℝ) * atomSpacing N := by rfl

/-- Open atomistic region inside `[0, 1)`. -/
def QCMesh.atomRegion01 {N : ℕ} (M : QCMesh N) : Set ℝ :=
  ⋃ i : Fin M.M, Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i))
/-- `1`-periodic open atomistic region `Ω_a ⊆ ℝ`. -/
def QCMesh.atomRegion {N : ℕ} (M : QCMesh N) : Set ℝ :=
  {x : ℝ | periodicWrap 0 1 x ∈ M.atomRegion01}
/-- `1`-periodic closed continuum region `Ω_c = Ω_aᶜ ⊆ ℝ`. -/
def QCMesh.contRegion {N : ℕ} (M : QCMesh N) : Set ℝ := M.atomRegionᶜ
theorem QCMesh.atomRegion01_def {N : ℕ} (M : QCMesh N) :
    M.atomRegion01 = ⋃ i : Fin M.M, Ioo (M.nodes (M.La i)) (M.nodes (M.Ra i)) := by rfl
theorem QCMesh.atomRegion_def {N : ℕ} (M : QCMesh N) :
    M.atomRegion = {x : ℝ | periodicWrap 0 1 x ∈ M.atomRegion01} := by rfl
theorem QCMesh.contRegion_def {N : ℕ} (M : QCMesh N) : M.contRegion = M.atomRegionᶜ := by rfl
theorem QCMesh.mem_atomRegion_add_one {N : ℕ} (M : QCMesh N) (x : ℝ) :
    x + 1 ∈ M.atomRegion ↔ x ∈ M.atomRegion := by
  change periodicWrap 0 1 (x + 1) ∈ M.atomRegion01 ↔
    periodicWrap 0 1 x ∈ M.atomRegion01
  rw [periodic_periodicWrap one_ne_zero x]
theorem QCMesh.mem_contRegion_add_one {N : ℕ} (M : QCMesh N) (x : ℝ) :
    x + 1 ∈ M.contRegion ↔ x ∈ M.contRegion := not_congr (M.mem_atomRegion_add_one x)
theorem QCMesh.measurableSet_atomRegion {N : ℕ} (M : QCMesh N) : MeasurableSet M.atomRegion := by
  have hmw : Measurable (periodicWrap 0 1) := by
    have heq : periodicWrap 0 1 = fun x : ℝ ↦ x - (⌊x⌋ : ℝ) :=
      funext fun x ↦ by simp [periodicWrap_apply]
    rw [heq]
    exact measurable_id.sub (Monotone.measurable fun _ _ h ↦ Int.cast_mono (Int.floor_mono h))
  exact hmw (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
theorem QCMesh.measurableSet_contRegion {N : ℕ} (M : QCMesh N) : MeasurableSet M.contRegion :=
  M.measurableSet_atomRegion.compl

/-- Node atomistic index `ℓ_k = ⌊x^h_k / ε⌋` (`\label{Def:lkandthetak}`). -/
def nodeAtomIndex {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) : ℤ := ⌊M.nodes k / atomSpacing N⌋
/-- Node fractional offset `θ_k = (x^h_k - ℓ_k * ε) / ε ∈ [0, 1)` (`\label{Def:lkandthetak}`). -/
def nodeAtomFrac {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) : ℝ :=
  (M.nodes k - (nodeAtomIndex M k : ℝ) * atomSpacing N) / atomSpacing N
theorem nodeAtomIndex_def {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    nodeAtomIndex M k = ⌊M.nodes k / atomSpacing N⌋ := by rfl
theorem nodeAtomFrac_def {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    nodeAtomFrac M k = (M.nodes k - (nodeAtomIndex M k : ℝ) * atomSpacing N) / atomSpacing N := by
  rfl
theorem nodeAtomFrac_mem_Ico {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    nodeAtomFrac M k ∈ Ico 0 1 := by
  have hε := atomSpacing_pos M.hN; rw [nodeAtomFrac_def, nodeAtomIndex_def]
  refine ⟨div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hε).mp (Int.floor_le _))) hε.le, ?_⟩
  rw [div_lt_one hε]
  linarith [(div_lt_iff₀ hε).mp (Int.lt_floor_add_one (M.nodes k / atomSpacing N))]
theorem nodes_eq_nodeAtomIndex_add_nodeAtomFrac {N : ℕ} (M : QCMesh N) (k : Fin (M.K + 1)) :
    M.nodes k = ((nodeAtomIndex M k : ℝ) + nodeAtomFrac M k) * atomSpacing N := by
  rw [nodeAtomFrac_def]; field_simp [(atomSpacing_pos M.hN).ne']; ring

/-- Integer period shift `⌊x - x^h_0⌋` mapping `x` into `[x^h_0, x^h_0 + 1)`. -/
def qcPeriodShift {N : ℕ} (M : QCMesh N) (x : ℝ) : ℤ := ⌊x - M.nodes 0⌋
@[simp] theorem qcPeriodShift_apply {N : ℕ} (M : QCMesh N) (x : ℝ) :
    qcPeriodShift M x = ⌊x - M.nodes 0⌋ := by rfl
/-- QC element index containing `x` modulo `1`. -/
def qcCellIndex {N : ℕ} (M : QCMesh N) (x : ℝ) : Fin M.K :=
  (periodicCellIndex 0 1 (shiftNodes M.hK M.nodes) (strictMono_shiftNodes M.hK M.strictMono)
    (shiftNodes_period M.hK M.period_eq) x).cast (by have := M.hK; omega)
theorem qcCellIndex_apply {N : ℕ} (M : QCMesh N) (x : ℝ) :
    qcCellIndex M x = (periodicCellIndex 0 1 (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono)
      (shiftNodes_period M.hK M.period_eq) x).cast (by have := M.hK; omega) := by rfl
/-- QC mesh nodal `P₁` interpolant `I_h g`. -/
def qcInterp {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  endpointAffineInterp (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ))
    (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) g x
/-- Piecewise-constant weak derivative `(I_h g)'` on the QC mesh `M`. -/
def qcInterpDeriv {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  endpointSlope (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ))
    (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) g
theorem qcInterp_apply {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (x : ℝ) :
    qcInterp M g x =
      endpointAffineInterp (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ))
        (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) g x := by rfl
theorem qcInterpDeriv_apply {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (x : ℝ) :
    qcInterpDeriv M g x =
      endpointSlope (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ))
        (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) g := by rfl

theorem qcInterp_add_linear {N : ℕ} (M : QCMesh N) (F : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    qcInterp M (fun t ↦ F * t + g t) x = F * x + qcInterp M g x := by
  have hne := (sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := qcCellIndex M x)))).ne'
  rw [qcInterp_apply, qcInterp_apply, endpointAffineInterp_apply, endpointAffineInterp_apply,
    show (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) -
      (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ)) =
      M.nodes (qcCellIndex M x).succ - M.nodes (qcCellIndex M x).castSucc by ring]
  field_simp [hne]; ring
theorem qcInterpDeriv_add_linear {N : ℕ} (M : QCMesh N) (F : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    qcInterpDeriv M (fun t ↦ F * t + g t) x = F + qcInterpDeriv M g x := by
  have hne := (sub_pos.mpr (M.strictMono (Fin.castSucc_lt_succ (i := qcCellIndex M x)))).ne'
  rw [qcInterpDeriv_apply, qcInterpDeriv_apply, endpointSlope_apply, endpointSlope_apply,
    show (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) -
      (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ)) =
      M.nodes (qcCellIndex M x).succ - M.nodes (qcCellIndex M x).castSucc by ring]
  field_simp [hne]; ring
theorem qcInterp_add {N : ℕ} (M : QCMesh N) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    qcInterp M (fun t ↦ g₁ t + g₂ t) x = qcInterp M g₁ x + qcInterp M g₂ x := by
  simp only [qcInterp_apply, endpointAffineInterp_apply]; ring
theorem qcInterp_smul {N : ℕ} (M : QCMesh N) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    qcInterp M (fun t ↦ c * g t) x = c * qcInterp M g x := by
  simp only [qcInterp_apply, endpointAffineInterp_apply]; ring
theorem qcInterp_add_const {N : ℕ} (M : QCMesh N) (g : ℝ → ℝ) (C x : ℝ) :
    qcInterp M (fun t ↦ g t + C) x = qcInterp M g x + C := by
  simp only [qcInterp_apply, endpointAffineInterp_apply]; ring

/-- Equivalence between `qcInterp`/`qcInterpDeriv` and `periodicP1ShiftInterp` on `1`-periodic
functions. -/
theorem qcInterp_eq_periodicP1ShiftInterp {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    qcInterp M g = periodicP1ShiftInterp 0 1 (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) g 0 ∧
    qcInterpDeriv M g = periodicP1ShiftDeriv 0 1 (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) g := by
  have hha : ∀ x, M.nodes (qcCellIndex M x).castSucc = shiftNodes M.hK M.nodes
      (periodicCellIndex 0 1 (shiftNodes M.hK M.nodes) (strictMono_shiftNodes M.hK M.strictMono)
        (shiftNodes_period M.hK M.period_eq) x).castSucc := fun _ ↦ by
    simp [qcCellIndex_apply, shiftNodes_apply]
  have hhb : ∀ x, M.nodes (qcCellIndex M x).succ = shiftNodes M.hK M.nodes
      (periodicCellIndex 0 1 (shiftNodes M.hK M.nodes) (strictMono_shiftNodes M.hK M.strictMono)
        (shiftNodes_period M.hK M.period_eq) x).succ := fun _ ↦ by
    simp [qcCellIndex_apply, shiftNodes_apply]
  have hhg1 : ∀ x, g (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ)) =
      g (M.nodes (qcCellIndex M x).castSucc) := fun x ↦ by
    simpa using hg.int_mul (qcPeriodShift M x) _
  have hhg2 : ∀ x, g (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) =
      g (M.nodes (qcCellIndex M x).succ) := fun x ↦ by
    simpa using hg.int_mul (qcPeriodShift M x) _
  constructor <;> ext x
  · rw [qcInterp_apply, periodicP1ShiftInterp_apply, add_zero, endpointAffineInterp_apply,
      endpointAffineInterp_apply]
    have hw : periodicWrap (shiftNodes M.hK M.nodes 0) (1 - 0) x =
        x - (qcPeriodShift M x : ℝ) := by
      rw [show shiftNodes M.hK M.nodes 0 = M.nodes 0 by simp,
        periodicWrap_apply, sub_zero, div_one, mul_one, qcPeriodShift_apply]
    rw [hhg1, hhg2, hha, hhb, hw]; ring
  · rw [qcInterpDeriv_apply, periodicP1ShiftDeriv_apply, endpointSlope_apply, endpointSlope_apply,
      hhg1, hhg2, hha, hhb]; ring

theorem periodic_qcInterp {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Function.Periodic (qcInterp M g) 1 := fun x ↦ by
  rw [(qcInterp_eq_periodicP1ShiftInterp M hg).1]
  simpa [sub_zero] using periodic_periodicP1ShiftInterp zero_lt_one (shiftNodes M.hK M.nodes)
    (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) g 0 x
theorem isH1Periodic_qcInterp {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    IsH1Periodic 0 1 (qcInterp M g) (qcInterpDeriv M g) := by
  obtain ⟨h1, h2⟩ := qcInterp_eq_periodicP1ShiftInterp M hg
  rw [h1, h2]; exact isH1Periodic_periodicP1ShiftInterp zero_lt_one _ _ _ (by rwa [sub_zero]) 0
theorem qcInterp_node_periodic {N : ℕ} (M : QCMesh N) {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (j : Fin (M.K + 1)) : qcInterp M g (M.nodes j) = g (M.nodes j) := by
  rw [(qcInterp_eq_periodicP1ShiftInterp M hg).1,
    show M.nodes j = shiftNodes M.hK M.nodes (j.cast (by have := M.hK; omega)) by simp,
    periodicP1ShiftInterp_node zero_lt_one _ _ (by rwa [sub_zero]) 0, add_zero]

/-- Continuous admissible QC displacement space `U_qc` (`\label{Def:QCCSpaceDisplace}`). -/
structure IsQCDisp {N : ℕ} (M : QCMesh N) (u : ℝ → ℝ) : Prop where
  periodic : Function.Periodic u 1
  interp_eq : qcInterp M u = u
  integral_zero : (∫ x in (0 : ℝ)..1, u x) = 0

@[simp] theorem isQCDisp_iff {N : ℕ} {M : QCMesh N} {u : ℝ → ℝ} : IsQCDisp M u ↔
    Function.Periodic u 1 ∧ qcInterp M u = u ∧ (∫ x in (0 : ℝ)..1, u x) = 0 := by
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩
theorem IsQCDisp.isH1Periodic {N : ℕ} {M : QCMesh N} {u : ℝ → ℝ} (hu : IsQCDisp M u) :
    IsH1Periodic 0 1 u (qcInterpDeriv M u) := by
  have h := isH1Periodic_qcInterp M hu.periodic; rwa [hu.interp_eq] at h
/-- Scalar multiplication preserves `IsQCDisp`. -/
theorem IsQCDisp.smul {N : ℕ} {M : QCMesh N} {u : ℝ → ℝ} (hu : IsQCDisp M u) (c : ℝ) :
    IsQCDisp M (fun x ↦ c * u x) :=
  ⟨fun x ↦ by simp [hu.periodic x],
    funext fun x ↦ by rw [qcInterp_smul, congrFun hu.interp_eq x], by simp [hu.integral_zero]⟩

/-- Continuous admissible QC deformation set `Y_qc` (`\label{Def:QCCSetDeform}`). -/
def IsQCDeform {N : ℕ} (M : QCMesh N) (F : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, IsQCDisp M u ∧ ∀ x : ℝ, y x = F * x + u x
theorem isQCDeform_def {N : ℕ} (M : QCMesh N) (F : ℝ) (y : ℝ → ℝ) :
    IsQCDeform M F y ↔ ∃ u : ℝ → ℝ, IsQCDisp M u ∧ ∀ x : ℝ, y x = F * x + u x := by rfl
@[simp] theorem isQCDeform_iff {N : ℕ} {M : QCMesh N} {F : ℝ} {y : ℝ → ℝ} :
    IsQCDeform M F y ↔ IsQCDisp M (fun x ↦ y x - F * x) :=
  ⟨fun ⟨u, hu, hy⟩ ↦ by rwa [show (fun x ↦ y x - F * x) = u from funext fun x ↦ by rw [hy x]; ring],
   fun hu ↦ ⟨_, hu, fun x ↦ by ring⟩⟩

/-- Left endpoint of `b ∩ (nodes (La i), nodes (Ra i))`. -/
def bondCompLeft {N : ℕ} (M : QCMesh N) (b : Bond N) (i : Fin M.M) : ℝ :=
  max (bondLeft b) (M.nodes (M.La i))
/-- Right endpoint of `b ∩ (nodes (La i), nodes (Ra i))`. -/
def bondCompRight {N : ℕ} (M : QCMesh N) (b : Bond N) (i : Fin M.M) : ℝ :=
  min (bondRight b) (M.nodes (M.Ra i))

private lemma bondComp_unique {N : ℕ} (M : QCMesh N) (b : Bond N) {i j : Fin M.M}
    (hi : bondCompLeft M b i < bondCompRight M b i)
    (hj : bondCompLeft M b j < bondCompRight M b j) : i = j := by
  by_contra hij
  wlog hlt : i < j generalizing i j
  · exact this hj hi (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
  let k : Fin M.K := ⟨(M.Ra i).val, M.Ra_lt_K i⟩
  have hcont : ∀ m : Fin M.M, ¬ ((M.La m).val ≤ k.val ∧ k.val + 1 ≤ (M.Ra m).val) :=
    fun m ⟨h1, h2⟩ ↦ by
      rcases le_or_gt m i with hmi | him
      · have hle : (M.Ra m).val ≤ (M.Ra i).val := (lt_or_eq_of_le hmi).elim
          (fun h ↦ le_trans (M.Ra_lt_La h).le (M.La_lt_Ra i).le) (fun h ↦ h ▸ le_rfl)
        change (M.Ra i).val + 1 ≤ (M.Ra m).val at h2; omega
      · have hgt : (M.Ra i).val < (M.La m).val := M.Ra_lt_La him
        change (M.La m).val ≤ (M.Ra i).val at h1; omega
  have hlen := M.continuum_elem_len k hcont
  have hcast : M.nodes k.castSucc = M.nodes (M.Ra i) := by congr 1
  have hsucc : M.nodes k.succ ≤ M.nodes (M.La j) :=
    M.strictMono.monotone (Fin.le_iff_val_le_val.mpr (M.Ra_lt_La hlt))
  have hbi : bondLeft b < M.nodes (M.Ra i) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hi (min_le_right _ _))
  have hbj : M.nodes (M.La j) < bondRight b :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hj (min_le_left _ _))
  have hblen : bondRight b - bondLeft b ≤ 2 * atomSpacing N := by
    rw [bondLeft_def, bondRight_def]
    have hr : (b.range : ℝ) ≤ 2 := by cases hb : b.isNextNearest <;> simp [Bond.range_def, hb]
    nlinarith [atomSpacing_pos M.hN]
  linarith

/-- Left endpoint of the single interval `bondIoo b ∩ M.atomRegion`. -/
def bondAtomLeft {N : ℕ} (M : QCMesh N) (b : Bond N) : ℝ :=
  if h : ∃ i : Fin M.M, bondCompLeft M b i < bondCompRight M b i
  then bondCompLeft M b h.choose else bondLeft b
/-- Right endpoint of the single interval `bondIoo b ∩ M.atomRegion`. -/
def bondAtomRight {N : ℕ} (M : QCMesh N) (b : Bond N) : ℝ :=
  if h : ∃ i : Fin M.M, bondCompLeft M b i < bondCompRight M b i
  then bondCompRight M b h.choose else bondLeft b
theorem bondAtomLeft_def {N : ℕ} (M : QCMesh N) (b : Bond N) :
    bondAtomLeft M b = if h : ∃ i : Fin M.M, bondCompLeft M b i < bondCompRight M b i
      then bondCompLeft M b h.choose else bondLeft b := by rfl
theorem bondAtomRight_def {N : ℕ} (M : QCMesh N) (b : Bond N) :
    bondAtomRight M b = if h : ∃ i : Fin M.M, bondCompLeft M b i < bondCompRight M b i
      then bondCompRight M b h.choose else bondLeft b := by rfl
theorem bondAtomLeft_le_bondAtomRight {N : ℕ} (M : QCMesh N) (b : Bond N) :
    bondAtomLeft M b ≤ bondAtomRight M b := by
  rw [bondAtomLeft_def, bondAtomRight_def]; split_ifs with h
  · exact h.choose_spec.le
  · exact le_rfl

/-- Upper bound `bondRight b ≤ 1 + ε` for every fundamental bond `b : Bond N`. -/
theorem bondRight_le_one_add_atomSpacing {N : ℕ} (hN : 0 < N) (b : Bond N) :
    bondRight b ≤ 1 + atomSpacing N := by
  rw [bondRight_def]
  have hr : (b.range : ℝ) ≤ 2 := by cases hb : b.isNextNearest <;> simp [Bond.range_def, hb]
  have hi : (b.idx.val : ℝ) + (b.range : ℝ) ≤ (N : ℝ) + 1 := by
    have : (b.idx.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast b.idx.isLt
    linarith
  calc ((b.idx : ℝ) + (b.range : ℝ)) * atomSpacing N
      ≤ ((N : ℝ) + 1) * atomSpacing N := mul_le_mul_of_nonneg_right hi (atomSpacing_nonneg N)
    _ = 1 + atomSpacing N := by rw [add_mul, mul_atomSpacing_cancel hN, one_mul]

theorem bondIoo_inter_atomRegion {N : ℕ} (M : QCMesh N) (b : Bond N) :
    bondIoo b ∩ M.atomRegion = Ioo (bondAtomLeft M b) (bondAtomRight M b) := by
  have hsub01 : bondIoo b ∩ M.atomRegion = bondIoo b ∩ M.atomRegion01 := by
    ext x; refine and_congr_right fun hx ↦ ?_; rw [bondIoo_def] at hx
    have h0 : 0 ≤ bondLeft b := by
      rw [bondLeft_def]; exact mul_nonneg (Nat.cast_nonneg _) (atomSpacing_nonneg N)
    change periodicWrap 0 1 x ∈ M.atomRegion01 ↔ x ∈ M.atomRegion01
    rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · rw [periodicWrap_eq_self zero_lt_one ⟨by linarith [hx.1], by linarith⟩]
    · rw [show periodicWrap 0 1 1 = 0 by simp]
      simp only [QCMesh.atomRegion01_def, mem_iUnion, mem_Ioo]
      constructor <;> rintro ⟨i, _, _⟩
      · linarith [M.δ_pos, M.δ_le_nodes_La i]
      · linarith [M.δ_pos, M.nodes_Ra_le_one_sub_δ i]
    · have hhi := bondRight_le_one_add_atomSpacing M.hN b
      have hε1 : atomSpacing N ≤ 1 := by
        rw [atomSpacing_def]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr M.hN)
      have hw : periodicWrap 0 1 x = x - 1 := by
        have := periodic_periodicWrap (a := 0) one_ne_zero (x - 1)
        rw [sub_add_cancel] at this; rw [this]
        exact periodicWrap_eq_self zero_lt_one ⟨by linarith, by linarith [hx.2]⟩
      rw [hw]; simp only [QCMesh.atomRegion01_def, mem_iUnion, mem_Ioo]
      constructor <;> rintro ⟨i, _, _⟩
      · linarith [M.two_atomSpacing_lt_δ, M.δ_le_nodes_La i, hx.2]
      · linarith [M.δ_pos, M.nodes_Ra_le_one_sub_δ i]
  rw [hsub01, QCMesh.atomRegion01_def, inter_iUnion, bondAtomLeft_def, bondAtomRight_def]
  split_ifs with h
  · ext x; simp only [mem_iUnion, mem_inter_iff, bondIoo_def, mem_Ioo]
    exact ⟨fun ⟨i, ⟨hx1, hx2⟩, hx3, hx4⟩ ↦ by
        have heq := bondComp_unique M b
          (lt_of_le_of_lt (max_le hx1.le hx3.le) (lt_min hx2 hx4)) h.choose_spec
        subst heq; exact ⟨max_lt hx1 hx3, lt_min hx2 hx4⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨h.choose, ⟨lt_of_le_of_lt (le_max_left _ _) hx1,
        lt_of_lt_of_le hx2 (min_le_left _ _)⟩,
        lt_of_le_of_lt (le_max_right _ _) hx1, lt_of_lt_of_le hx2 (min_le_right _ _)⟩⟩
  · simp only [Ioo_self]
    ext x; simp only [mem_iUnion, mem_inter_iff, bondIoo_def, mem_Ioo, mem_empty_iff_false,
      iff_false, not_exists, not_and]
    exact fun i hx1 hx3 hx4 ↦ h ⟨i, lt_of_le_of_lt (max_le hx1.1.le hx3.le) (lt_min hx1.2 hx4)⟩

theorem bondAtomEndpoints_mem_range_nodes {N : ℕ} (M : QCMesh N) (b : Bond N)
    (hlt : bondAtomLeft M b < bondAtomRight M b) :
    bondAtomLeft M b ∈ range M.nodes ∧ bondAtomRight M b ∈ range M.nodes := by
  rw [bondAtomLeft_def, bondAtomRight_def] at hlt ⊢
  split_ifs at hlt ⊢ with h
  · have hi := h.choose_spec; refine ⟨?_, ?_⟩
    · rcases le_or_gt (bondLeft b) (M.nodes (M.La h.choose)) with hle | hgt
      · exact ⟨M.La h.choose, by rw [bondCompLeft, max_eq_right hle]⟩
      · obtain ⟨k, hk⟩ := M.atom_mem_nodes h.choose b.idx.val (by
          rw [Int.cast_natCast, ← bondLeft_def]
          exact ⟨hgt, lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hi (min_le_right _ _))⟩)
        exact ⟨k, by rw [bondCompLeft, max_eq_left hgt.le, bondLeft_def]; simpa using hk⟩
    · rcases le_or_gt (M.nodes (M.Ra h.choose)) (bondRight b) with hle | hgt
      · exact ⟨M.Ra h.choose, by rw [bondCompRight, min_eq_right hle]⟩
      · obtain ⟨k, hk⟩ := M.atom_mem_nodes h.choose (b.idx.val + b.range) (by
          have heq : (((b.idx.val : ℤ) + (b.range : ℤ) : ℤ) : ℝ) * atomSpacing N = bondRight b := by
            rw [bondRight_def]; push_cast; rfl
          rw [heq]
          exact ⟨lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hi (min_le_left _ _)), hgt⟩)
        exact ⟨k, by
          rw [bondCompRight, min_eq_left hgt.le, bondRight_def]; simpa [Nat.cast_add] using hk⟩
  · exact absurd hlt (lt_irrefl _)

/-- Atomistic contribution `a_b(y)` of bond `b` to the consistent QC stored energy. -/
def qcAtomBondEnergy {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) (b : Bond N) : ℝ :=
  ((bondAtomRight M b - bondAtomLeft M b) / (b.range : ℝ)) *
    φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y)
/-- Continuum contribution `c_b(y)` of bond `b` to the consistent QC stored energy. -/
def qcContBondEnergy {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) (b : Bond N) : ℝ :=
  (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion, φ ((b.range : ℝ) * deriv y x)
/-- Consistent quasicontinuum stored energy `E_qc(y)`. -/
def qcStoredEnergy {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) : ℝ :=
  ∑ b : Bond N, (qcAtomBondEnergy M φ y b + qcContBondEnergy M φ y b)
/-- First variation `E'_{qc}(y)[v]` of the consistent QC stored energy. -/
def qcStoredEnergyDeriv {N : ℕ} (M : QCMesh N) (φ y v : ℝ → ℝ) : ℝ :=
  ∑ b : Bond N,
    ((bondAtomRight M b - bondAtomLeft M b) *
        deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y) *
        intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v +
      (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
        deriv φ ((b.range : ℝ) * deriv y x) * ((b.range : ℝ) * deriv v x))
theorem qcAtomBondEnergy_def {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) (b : Bond N) :
    qcAtomBondEnergy M φ y b = ((bondAtomRight M b - bondAtomLeft M b) / (b.range : ℝ)) *
      φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y) := by rfl
theorem qcContBondEnergy_def {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) (b : Bond N) :
    qcContBondEnergy M φ y b =
      (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion, φ ((b.range : ℝ) * deriv y x) := by rfl
theorem qcStoredEnergy_def {N : ℕ} (M : QCMesh N) (φ y : ℝ → ℝ) :
    qcStoredEnergy M φ y = ∑ b : Bond N, (qcAtomBondEnergy M φ y b + qcContBondEnergy M φ y b) := by
  rfl
theorem qcStoredEnergyDeriv_def {N : ℕ} (M : QCMesh N) (φ y v : ℝ → ℝ) :
    qcStoredEnergyDeriv M φ y v = ∑ b : Bond N,
      ((bondAtomRight M b - bondAtomLeft M b) *
          deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) y) *
          intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v +
        (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
          deriv φ ((b.range : ℝ) * deriv y x) * ((b.range : ℝ) * deriv v x)) := by rfl

/-- **1D Periodic Bond-Integral Identity**: `∑_{i : Fin N} (1/r) ∫_{iε}^{(i+r)ε} G = ∫_0^1 G`. -/
theorem sum_bond_integral_periodic_eq {N : ℕ} (hN : 0 < N) {G : ℝ → ℝ}
    (hper : Function.Periodic G 1) (hint : IntervalIntegrable G volume 0 1) (isNext : Bool) :
    (∑ i : Fin N, (1 / ((Bond.mk i isNext).range : ℝ)) *
        ∫ x in bondLeft ⟨i, isNext⟩..bondRight ⟨i, isNext⟩, G x) = ∫ x in (0 : ℝ)..1, G x := by
  have hint_all := hper.intervalIntegrable one_ne_zero (by rwa [zero_add])
  have hsum1 : ∀ x₀ : ℝ,
      (∑ i : Fin N, ∫ x in (x₀ + (i.val : ℝ) * atomSpacing N)..
        (x₀ + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N), G x) = ∫ x in x₀..(x₀ + 1), G x := fun x₀ ↦ by
    let y : Fin (N - 1 + 2) → ℝ := fun j ↦ x₀ + (j.val : ℝ) * atomSpacing N
    have hyl : y (Fin.last (N - 1 + 1)) = x₀ + 1 := by
      simp [y, Fin.val_last, show N - 1 + 1 = N by omega, mul_atomSpacing_cancel hN]
    rw [show (∫ x in x₀..(x₀ + 1), G x) = ∫ x in y 0..y (Fin.last (N - 1 + 1)), G x by
      simp [y, hyl], integral_subdivision_eq_sum (fun _ ↦ hint_all _ _)]
    exact Finset.sum_bij (fun (i : Fin N) _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun _ _ ↦ by simp [y, Nat.cast_add])
  cases isNext with
  | false =>
    simp only [Bond.range_false, Nat.cast_one, div_one, one_mul, bondLeft_def, bondRight_def]
    simpa [Nat.cast_add] using hsum1 0
  | true =>
    simp only [Bond.range_true, Nat.cast_ofNat, bondLeft_def, bondRight_def]
    have hsplit : ∀ i : Fin N,
        (∫ x in ((i.val : ℝ) * atomSpacing N)..(((i.val : ℝ) + 2) * atomSpacing N), G x) =
          (∫ x in ((i.val : ℝ) * atomSpacing N)..(((i.val + 1 : ℕ) : ℝ) * atomSpacing N), G x) +
            ∫ x in (atomSpacing N + (i.val : ℝ) * atomSpacing N)..
              (atomSpacing N + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N), G x := fun i ↦ by
      rw [show (((i.val : ℝ) + 2) * atomSpacing N) =
          atomSpacing N + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N by push_cast; ring,
        ← show (((i.val + 1 : ℕ) : ℝ) * atomSpacing N) =
          atomSpacing N + (i.val : ℝ) * atomSpacing N by push_cast; ring,
        integral_add_adjacent_intervals (hint_all _ _) (hint_all _ _)]
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h0 := hsum1 0; simp only [zero_add] at h0
    have hshift := intervalIntegral_periodic_eq_shift (a := 0) (b := 1)
      (by rwa [sub_zero]) (atomSpacing N)
    rw [sub_zero] at hshift; rw [h0, hsum1 (atomSpacing N), ← hshift]; ring

/-- **Patch-Test Consistency (Atomistic)**: `E'_a(F ·)[v] = 0` for any `1`-periodic `v`. -/
theorem atomStoredEnergyDeriv_linear_eq_zero {N : ℕ} (hN : 0 < N) (φ : ℝ → ℝ) (F : ℝ)
    {v : ℝ → ℝ} (hv : Function.Periodic v 1) :
    atomStoredEnergyDeriv N φ (fun x ↦ F * x) v = 0 := by
  have hε := (atomSpacing_pos hN).ne'; rw [atomStoredEnergyDeriv_def, sum_bond_eq]
  have htele : ∀ x₀ : ℝ, (∑ i : Fin N, (v (x₀ + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N) -
      v (x₀ + (i.val : ℝ) * atomSpacing N))) = 0 := fun x₀ ↦ by
    let s : Fin (N + 1) → ℝ := fun j ↦ x₀ + (j.val : ℝ) * atomSpacing N
    have h := sum_sub_apply_of_endpoints v (s := s) (a := x₀) (b := x₀ + 1)
      (by simp [s]) (by simp [s, Fin.val_last, mul_atomSpacing_cancel hN])
    change (∑ i : Fin N, (v (s i.succ) - v (s i.castSucc))) = 0; rw [h, hv x₀, sub_self]
  have h1 : ∀ i : Fin N, atomSpacing N *
      deriv φ (((Bond.mk i false).range : ℝ) * bondDiffQuot ⟨i, false⟩ (fun x ↦ F * x)) *
      (((Bond.mk i false).range : ℝ) * bondDiffQuot ⟨i, false⟩ v) =
      deriv φ F * (v (0 + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N) -
        v (0 + (i.val : ℝ) * atomSpacing N)) := fun i ↦ by
    have hlt := bondLeft_lt_bondRight ⟨i, false⟩
    rw [Bond.range_false, Nat.cast_one, one_mul, one_mul, bondDiffQuot_def, bondDiffQuot_def,
      intervalDiffQuot_linear hlt, intervalDiffQuot_of_lt hlt, bondLeft_def, bondRight_def]
    simp only [Bond.range_false, Nat.cast_one, zero_add, Nat.cast_add]; field_simp [hε]; ring
  have h2 : ∀ i : Fin N, atomSpacing N *
      deriv φ (((Bond.mk i true).range : ℝ) * bondDiffQuot ⟨i, true⟩ (fun x ↦ F * x)) *
      (((Bond.mk i true).range : ℝ) * bondDiffQuot ⟨i, true⟩ v) =
      deriv φ (2 * F) * ((v (0 + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N) -
        v (0 + (i.val : ℝ) * atomSpacing N)) +
        (v (atomSpacing N + ((i.val + 1 : ℕ) : ℝ) * atomSpacing N) -
          v (atomSpacing N + (i.val : ℝ) * atomSpacing N))) := fun i ↦ by
    have hlt := bondLeft_lt_bondRight ⟨i, true⟩
    rw [Bond.range_true, Nat.cast_ofNat, bondDiffQuot_def, bondDiffQuot_def,
      intervalDiffQuot_linear hlt, intervalDiffQuot_of_lt hlt, bondLeft_def, bondRight_def]
    simp only [Bond.range_true, Nat.cast_ofNat, zero_add, Nat.cast_add, Nat.cast_one]
    rw [show atomSpacing N + ((i.val : ℝ) + 1) * atomSpacing N =
        ((i.val : ℝ) + 2) * atomSpacing N by ring,
      show atomSpacing N + (i.val : ℝ) * atomSpacing N =
        ((i.val : ℝ) + 1) * atomSpacing N by ring]
    field_simp [hε]; ring
  simp_rw [h1, h2, ← Finset.mul_sum, Finset.sum_add_distrib, htele 0, htele (atomSpacing N)]; ring

/-- **Patch-Test Consistency (Quasicontinuum)**: `E'_{qc}(F ·)[v] = 0` for `IsH1Periodic` `v`. -/
theorem qcStoredEnergyDeriv_linear_eq_zero {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ)
    {v : ℝ → ℝ} (hv : IsH1Periodic 0 1 v (deriv v)) :
    qcStoredEnergyDeriv M φ (fun x ↦ F * x) v = 0 := by
  have hbond : ∀ b : Bond N,
      (bondAtomRight M b - bondAtomLeft M b) *
          deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b)
            (fun x ↦ F * x)) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v +
        (1 / (b.range : ℝ)) * ∫ x in bondIoo b ∩ M.contRegion,
          deriv φ ((b.range : ℝ) * deriv (fun x ↦ F * x) x) * ((b.range : ℝ) * deriv v x) =
      (b.range : ℝ) * deriv φ ((b.range : ℝ) * F) *
        ((1 / (b.range : ℝ)) * ∫ x in bondLeft b..bondRight b, deriv v x) := fun b ↦ by
    have hr0 : (b.range : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.range_pos.ne'
    have hlt_b := bondLeft_lt_bondRight b
    have hint_b : IntegrableOn (deriv v) (bondIoo b) volume := by
      rw [bondIoo_def]; exact (hv.isH1OnInterval hlt_b.le).integrableOn
    have hatom : (bondAtomRight M b - bondAtomLeft M b) *
        deriv φ ((b.range : ℝ) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b)
          (fun x ↦ F * x)) * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v =
        deriv φ ((b.range : ℝ) * F) * ∫ x in bondIoo b ∩ M.atomRegion, deriv v x := by
      rw [bondIoo_inter_atomRegion]
      rcases lt_or_eq_of_le (bondAtomLeft_le_bondAtomRight M b) with hlt | heq
      · rw [intervalDiffQuot_linear hlt, intervalDiffQuot_of_lt hlt]
        have hsub := (hv.isH1OnInterval hlt.le).sub_eq_integral ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo] at hsub
        rw [← hsub]; field_simp [(sub_pos.mpr hlt).ne']
      · rw [← heq]; simp
    have hcont : (1 / (b.range : ℝ)) * (∫ x in bondIoo b ∩ M.contRegion,
        deriv φ ((b.range : ℝ) * deriv (fun x ↦ F * x) x) * ((b.range : ℝ) * deriv v x)) =
        deriv φ ((b.range : ℝ) * F) * ∫ x in bondIoo b ∩ M.contRegion, deriv v x := by
      simp_rw [show ∀ x : ℝ, deriv (fun t : ℝ ↦ F * t) x = F from fun _ ↦ by simp,
        show ∀ x : ℝ, deriv φ ((b.range : ℝ) * F) * ((b.range : ℝ) * deriv v x) =
          ((b.range : ℝ) * deriv φ ((b.range : ℝ) * F)) * deriv v x from fun _ ↦ by ring]
      rw [MeasureTheory.integral_const_mul]; field_simp [hr0]
    have hunion : (∫ x in bondIoo b ∩ M.atomRegion, deriv v x) +
        (∫ x in bondIoo b ∩ M.contRegion, deriv v x) = ∫ x in bondIoo b, deriv v x := by
      have hd : Disjoint (bondIoo b ∩ M.atomRegion) (bondIoo b ∩ M.contRegion) :=
        disjoint_iff_inf_le.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
      have hmc : MeasurableSet (bondIoo b ∩ M.contRegion) := by
        rw [bondIoo_def]; exact measurableSet_Ioo.inter M.measurableSet_contRegion
      rw [← setIntegral_union hd hmc (hint_b.mono_set inter_subset_left)
        (hint_b.mono_set inter_subset_left), ← inter_union_distrib_left, QCMesh.contRegion_def,
        union_compl_self, inter_univ]
    rw [hatom, hcont, ← mul_add, hunion, bondIoo_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt_b.le]; field_simp [hr0]
  rw [qcStoredEnergyDeriv_def]; simp_rw [hbond]; rw [sum_bond_eq]
  have hper' : Function.Periodic (deriv v) 1 := by simpa [sub_zero] using hv.periodic_deriv
  have hint01 := (hv.isH1OnInterval zero_le_one).intervalIntegrable zero_le_one
  have h01 : (∫ x in (0 : ℝ)..1, deriv v x) = 0 := by
    rw [← (hv.isH1OnInterval zero_le_one).sub_eq_integral ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩, show v 1 = v 0 by simpa [sub_zero] using hv.periodic 0, sub_self]
  have hs_f := sum_bond_integral_periodic_eq M.hN hper' hint01 false
  have hs_t := sum_bond_integral_periodic_eq M.hN hper' hint01 true
  simp only [Bond.range_false, Bond.range_true, Nat.cast_one, Nat.cast_ofNat] at hs_f hs_t ⊢
  simp_rw [← Finset.mul_sum] at hs_f hs_t ⊢
  rw [hs_f, hs_t, h01, mul_zero, mul_zero, add_zero]


end Papers.arxiv_1112_5480

end
