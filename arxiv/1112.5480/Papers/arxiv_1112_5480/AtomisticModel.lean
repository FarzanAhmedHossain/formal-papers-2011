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


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1112_5480.PeriodicApproximation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Atomistic Periodic Chain Model, Pair Potential, and Atomistic Variational Optimality

Formalizes the periodic one-dimensional atomistic chain, lattice vectorization, discrete strain
norms, pair interaction potential, nearest- and next-nearest-neighbour bond energies, and the
first-order atomistic variational optimality condition from Hao Wang, *A Posteriori Error Estimates
for Energy-Based Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`, Sections
2.1 and 3.1), under standard Lean axioms.

## Main declarations

* `atomSpacing`, `atomNode`, `atomInterp`, `atomInterpDeriv`, `IsAtomisticDisp`,
  `IsAtomisticDeform`, `atomVec`, `IsDiscreteAtomDisp`, `IsDiscreteAtomDeform`, `atomStrain`,
  `atomL2NormSq`, `atomL2Norm`, `atomLinfNorm`.
* `IsInteractionPotential`, `intervalDiffQuot`, `Bond`, `atomStoredEnergy`,
  `discreteAtomStoredEnergy`, `atomStoredEnergyDeriv`, `atomExtPairing`, `atomTotalEnergy`,
  `IsAtomisticSolution`, `atomVariationalEq`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 2.1 (lines
  285–398) and Section 3.1 (`\label{VariationalA}`, lines 657–670).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology


/-- Reference atomistic lattice spacing `ε = N⁻¹` on `[0, 1]`. -/
def atomSpacing (N : ℕ) : ℝ := (N : ℝ)⁻¹
theorem atomSpacing_def (N : ℕ) : atomSpacing N = (N : ℝ)⁻¹ := by rfl
theorem atomSpacing_pos {N : ℕ} (hN : 0 < N) : 0 < atomSpacing N :=
  inv_pos.mpr (Nat.cast_pos.mpr hN)
theorem atomSpacing_nonneg (N : ℕ) : 0 ≤ atomSpacing N := inv_nonneg.mpr (Nat.cast_nonneg N)
theorem mul_atomSpacing_cancel {N : ℕ} (hN : 0 < N) : (N : ℝ) * atomSpacing N = 1 :=
  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Uniform atomistic mesh nodes `j * ε` (`j = 0, ..., N`) subdividing `[0, 1]`. -/
def atomNode (N : ℕ) (j : Fin (N + 1)) : ℝ := (j : ℝ) * atomSpacing N
theorem atomNode_def (N : ℕ) (j : Fin (N + 1)) : atomNode N j = (j : ℝ) * atomSpacing N := by rfl
@[simp] theorem atomNode_apply (N : ℕ) (j : Fin (N + 1)) :
    atomNode N j = (j : ℝ) * atomSpacing N := by rfl
theorem strictMono_atomNode {N : ℕ} (hN : 0 < N) : StrictMono (atomNode N) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (atomSpacing_pos hN)
theorem atomNode_zero (N : ℕ) : atomNode N 0 = 0 := by simp
theorem atomNode_last {N : ℕ} (hN : 0 < N) : atomNode N (Fin.last N) = 1 := by
  rw [atomNode_apply, Fin.val_last, mul_atomSpacing_cancel hN]

/-- Piecewise-affine nodal interpolant `I_ε g` on the infinite uniform lattice `ε ℤ`. -/
def atomInterp (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if N = 0 then g x else endpointAffineInterp ((⌊x / atomSpacing N⌋ : ℝ) * atomSpacing N)
    (((⌊x / atomSpacing N⌋ + 1 : ℤ) : ℝ) * atomSpacing N) g x
theorem atomInterp_apply (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    atomInterp N g x = if N = 0 then g x else
      endpointAffineInterp ((⌊x / atomSpacing N⌋ : ℝ) * atomSpacing N)
        (((⌊x / atomSpacing N⌋ + 1 : ℤ) : ℝ) * atomSpacing N) g x := by rfl

/-- Piecewise-constant weak derivative `(I_ε g)'` on the uniform lattice `ε ℤ`. -/
def atomInterpDeriv (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if N = 0 then 0 else endpointSlope ((⌊x / atomSpacing N⌋ : ℝ) * atomSpacing N)
    (((⌊x / atomSpacing N⌋ + 1 : ℤ) : ℝ) * atomSpacing N) g
theorem atomInterpDeriv_apply (N : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    atomInterpDeriv N g x = if N = 0 then 0 else
      endpointSlope ((⌊x / atomSpacing N⌋ : ℝ) * atomSpacing N)
        (((⌊x / atomSpacing N⌋ + 1 : ℤ) : ℝ) * atomSpacing N) g := by rfl

/-- Reindex a `Fin (m + 1) → ℝ` node tuple (`0 < m`) as `Fin ((m - 1) + 2) → ℝ`. -/
def shiftNodes {m : ℕ} (hm : 0 < m) (s : Fin (m + 1) → ℝ) : Fin ((m - 1) + 2) → ℝ :=
  fun j ↦ s (j.cast (by omega))
@[simp] theorem shiftNodes_apply {m : ℕ} (hm : 0 < m) (s : Fin (m + 1) → ℝ)
    (j : Fin ((m - 1) + 2)) : shiftNodes hm s j = s (j.cast (by omega)) := by rfl
/-- Strict monotonicity of `shiftNodes`. -/
theorem strictMono_shiftNodes {m : ℕ} (hm : 0 < m) {s : Fin (m + 1) → ℝ}
    (hs : StrictMono s) : StrictMono (shiftNodes hm s) :=
  fun _ _ hij ↦ hs (by simpa [Fin.ext_iff] using hij)
/-- Period endpoint identity for `shiftNodes`. -/
theorem shiftNodes_period {m : ℕ} (hm : 0 < m) {s : Fin (m + 1) → ℝ}
    (hper : s (Fin.last m) = s 0 + 1) :
    shiftNodes hm s (Fin.last (m - 1 + 1)) = shiftNodes hm s 0 + (1 - 0) := by
  have h1 : (Fin.last (m - 1 + 1)).cast (by omega : (m - 1 + 1) + 1 = m + 1) = Fin.last m := by
    ext; simp
  have h0 : (0 : Fin ((m - 1) + 2)).cast (by omega) = (0 : Fin (m + 1)) := by ext; simp
  simp only [shiftNodes_apply, h1, h0, sub_zero, hper]
private lemma floor_div_atomSpacing_eq {N : ℕ} (hN : 0 < N) (ℓ : ℤ) {x : ℝ}
    (hx : x ∈ Ico ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N)) :
    ⌊x / atomSpacing N⌋ = ℓ := Int.floor_eq_iff.mpr
  ⟨(le_div_iff₀ (atomSpacing_pos hN)).mpr hx.1, by
    simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ (atomSpacing_pos hN)).mpr hx.2⟩
private lemma atomCell_sub_eq {N : ℕ} (ℓ : ℤ) :
    (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - ((ℓ : ℝ) * atomSpacing N) = atomSpacing N := by
  push_cast; ring
private lemma floor_add_one_div_atomSpacing (N : ℕ) (x : ℝ) :
    ⌊(x + 1) / atomSpacing N⌋ = ⌊x / atomSpacing N⌋ + (N : ℤ) := by
  rw [show (x + 1) / atomSpacing N = x / atomSpacing N + (N : ℤ) by
    rw [atomSpacing_def, div_inv_eq_mul, div_inv_eq_mul]; push_cast; ring, Int.floor_add_intCast]
private lemma atom_shift_add_N {N : ℕ} (hN : 0 < N) (ℓ : ℤ) :
    ((ℓ + (N : ℤ) : ℤ) : ℝ) * atomSpacing N = (ℓ : ℝ) * atomSpacing N + 1 := by
  push_cast; rw [add_mul, mul_atomSpacing_cancel hN]
private lemma atom_shift_add_N_succ {N : ℕ} (hN : 0 < N) (ℓ : ℤ) :
    ((ℓ + (N : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N = ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N + 1 := by
  push_cast; rw [add_right_comm, add_mul, mul_atomSpacing_cancel hN]
private lemma atomNode_shift_period {N : ℕ} (hN : 0 < N) :
    shiftNodes hN (atomNode N) (Fin.last (N - 1 + 1)) = shiftNodes hN (atomNode N) 0 + (1 - 0) :=
  shiftNodes_period hN (by rw [atomNode_last hN, atomNode_zero, zero_add])

theorem atomInterp_eq_on_Ico {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (ℓ : ℤ) {x : ℝ}
    (hx : x ∈ Ico ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N)) :
    atomInterp N g x = endpointAffineInterp ((ℓ : ℝ) * atomSpacing N)
      (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) g x := by
  rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    floor_div_atomSpacing_eq hN ℓ hx]
theorem atomInterpDeriv_eq_on_Ico {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (ℓ : ℤ) {x : ℝ}
    (hx : x ∈ Ico ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N)) :
    atomInterpDeriv N g x =
      endpointSlope ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) g := by
  rw [atomInterpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    floor_div_atomSpacing_eq hN ℓ hx]
@[simp] theorem atomInterp_atom {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (ℓ : ℤ) :
    atomInterp N g ((ℓ : ℝ) * atomSpacing N) = g ((ℓ : ℝ) * atomSpacing N) := by
  rw [atomInterp_eq_on_Ico hN g ℓ ⟨le_rfl,
    mul_lt_mul_of_pos_right (by push_cast; linarith) (atomSpacing_pos hN)⟩,
    endpointAffineInterp_left]
theorem atomInterp_eq_on_Icc {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) (ℓ : ℤ) {x : ℝ}
    (hx : x ∈ Icc ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N)) :
    atomInterp N g x = endpointAffineInterp ((ℓ : ℝ) * atomSpacing N)
      (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) g x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact atomInterp_eq_on_Ico hN g ℓ ⟨hx.1, hlt⟩
  · rw [atomInterp_atom hN g (ℓ + 1), endpointAffineInterp_right
      (mul_lt_mul_of_pos_right (by push_cast; linarith) (atomSpacing_pos hN)).ne]
theorem atomInterp_add_linear (N : ℕ) (F : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    atomInterp N (fun t ↦ F * t + g t) x = F * x + atomInterp N g x := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [atomInterp_apply]
  · rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hN0]
    simp only [endpointAffineInterp_apply, atomCell_sub_eq]
    field_simp [(atomSpacing_pos (Nat.pos_of_ne_zero hN0)).ne']; push_cast; ring
theorem atomInterp_add (N : ℕ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    atomInterp N (fun t ↦ g₁ t + g₂ t) x = atomInterp N g₁ x + atomInterp N g₂ x := by
  by_cases hN : N = 0 <;> simp only [atomInterp_apply, hN, ↓reduceIte, endpointAffineInterp_apply]
  ring
theorem atomInterp_smul (N : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    atomInterp N (fun t ↦ c * g t) x = c * atomInterp N g x := by
  by_cases hN : N = 0 <;> simp only [atomInterp_apply, hN, ↓reduceIte, endpointAffineInterp_apply]
  ring
theorem atomInterp_add_const (N : ℕ) (g : ℝ → ℝ) (C x : ℝ) :
    atomInterp N (fun t ↦ g t + C) x = atomInterp N g x + C := by
  by_cases hN : N = 0 <;> simp only [atomInterp_apply, hN, ↓reduceIte, endpointAffineInterp_apply]
  ring
theorem atomInterpDeriv_add_linear {N : ℕ} (hN : 0 < N) (F : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    atomInterpDeriv N (fun t ↦ F * t + g t) x = F + atomInterpDeriv N g x := by
  rw [atomInterpDeriv_apply, atomInterpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne']
  simp only [endpointSlope_apply, atomCell_sub_eq]
  field_simp [(atomSpacing_pos hN).ne']; push_cast; ring
theorem continuous_atomInterp {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) : Continuous (atomInterp N g) := by
  rw [continuous_iff_continuousAt]; intro x
  have hε := atomSpacing_pos hN; let ℓ : ℤ := ⌊x / atomSpacing N⌋
  let a := ((ℓ - 1 : ℤ) : ℝ) * atomSpacing N; let b := (ℓ : ℝ) * atomSpacing N
  let c := ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N
  have hL : ContinuousOn (atomInterp N g) (Icc a b) :=
    (continuous_endpointAffineInterp _ _ g).continuousOn.congr fun t ht ↦ by
      simpa [a, b, sub_add_cancel] using
        atomInterp_eq_on_Icc hN g (ℓ - 1) (by simpa [a, b] using ht)
  have hR : ContinuousOn (atomInterp N g) (Icc b c) :=
    (continuous_endpointAffineInterp _ _ g).continuousOn.congr fun _ ht ↦
      atomInterp_eq_on_Icc hN g ℓ ht
  have hab : a < b := mul_lt_mul_of_pos_right (by push_cast; linarith) hε
  have hbc : b < c := mul_lt_mul_of_pos_right (by push_cast; linarith) hε
  have hu : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc hab.le hbc.le
  exact (hu ▸ hL.union_of_isClosed hR isClosed_Icc isClosed_Icc).continuousAt (Icc_mem_nhds
    (lt_of_lt_of_le hab ((le_div_iff₀ hε).mp (Int.floor_le _)))
    (by simpa [c, Int.cast_add, Int.cast_one] using (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)))
theorem periodic_atomInterp (N : ℕ) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    Function.Periodic (atomInterp N g) 1 := fun x ↦ by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [atomInterp_apply, hg x]
  · have hN := Nat.pos_of_ne_zero hN0; let ℓ : ℤ := ⌊x / atomSpacing N⌋
    rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hN0, floor_add_one_div_atomSpacing]
    simp only [endpointAffineInterp_apply]
    change g (((ℓ + (N : ℤ) : ℤ) : ℝ) * atomSpacing N) + _ = _
    rw [atom_shift_add_N hN, atom_shift_add_N_succ hN, hg _, hg _]; congr 1; congr 1; ring
theorem periodic_atomInterpDeriv (N : ℕ) {g : ℝ → ℝ} {F : ℝ}
    (hg : ∀ x, g (x + 1) = g x + F) : Function.Periodic (atomInterpDeriv N g) 1 := fun x ↦ by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [atomInterpDeriv_apply]
  · have hN := Nat.pos_of_ne_zero hN0; let ℓ : ℤ := ⌊x / atomSpacing N⌋
    rw [atomInterpDeriv_apply, atomInterpDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hN0, floor_add_one_div_atomSpacing]
    simp only [endpointSlope_apply]
    change (g (((ℓ + (N : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N) -
      g (((ℓ + (N : ℤ) : ℤ) : ℝ) * atomSpacing N)) / _ = _
    rw [atom_shift_add_N hN, atom_shift_add_N_succ hN, hg _, hg _]; ring

private lemma atomInterp_eq_periodicP1ShiftInterp {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ}
    (hg : Function.Periodic g 1) :
    atomInterp N g = periodicP1ShiftInterp 0 1 (shiftNodes hN (atomNode N))
      (strictMono_shiftNodes hN (strictMono_atomNode hN)) (atomNode_shift_period hN) g 0 ∧
    atomInterpDeriv N g = periodicP1ShiftDeriv 0 1 (shiftNodes hN (atomNode N))
      (strictMono_shiftNodes hN (strictMono_atomNode hN)) (atomNode_shift_period hN) g := by
  have hs := strictMono_shiftNodes hN (strictMono_atomNode hN)
  have hper := atomNode_shift_period hN
  have hcell : ∀ x : ℝ, ∃ k : Fin (N - 1 + 1),
      x - (⌊x⌋ : ℝ) ∈ Ico (((k.val : ℤ) : ℝ) * atomSpacing N)
        ((((k.val : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N) ∧
      x - (⌊x⌋ : ℝ) ∈ Ico (shiftNodes hN (atomNode N) k.castSucc)
        (shiftNodes hN (atomNode N) k.succ) ∧
      shiftNodes hN (atomNode N) k.castSucc = ((k.val : ℤ) : ℝ) * atomSpacing N ∧
      shiftNodes hN (atomNode N) k.succ = (((k.val : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N := fun x ↦ by
    have hsub := isStrictIntervalSubdivision_iff.mpr ⟨hs, rfl, hper⟩
    have hw : x - (⌊x⌋ : ℝ) ∈
        Ico (shiftNodes hN (atomNode N) 0) (shiftNodes hN (atomNode N) 0 + (1 - 0)) := by
      rw [show shiftNodes hN (atomNode N) 0 = 0 by simp [shiftNodes], zero_add, sub_zero]
      exact ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
    obtain ⟨k, hk, -⟩ := hsub.isIntervalSubdivision.existsUnique_mem_Ico hw
    have h0 : shiftNodes hN (atomNode N) k.castSucc = ((k.val : ℤ) : ℝ) * atomSpacing N := by
      simp [shiftNodes]
    have h1 : shiftNodes hN (atomNode N) k.succ =
        (((k.val : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N := by simp [shiftNodes, Nat.cast_add]
    exact ⟨k, by rwa [← h0, ← h1], hk, h0, h1⟩
  constructor <;> ext x
  · obtain ⟨k, hka, hks, h0, h1⟩ := hcell x
    have hs1 := (periodic_atomInterp N hg).int_mul ⌊x⌋ (x - ⌊x⌋)
    have hs2 := (periodic_periodicP1ShiftInterp zero_lt_one _ hs hper g 0).int_mul ⌊x⌋ (x - ⌊x⌋)
    simp only [sub_zero, mul_one, sub_add_cancel] at hs1 hs2
    rw [hs1, hs2, periodicP1ShiftInterp_eq_on_Ico zero_lt_one hs hper g 0 k hks, add_zero, h0, h1]
    exact atomInterp_eq_on_Ico hN g k.val hka
  · obtain ⟨k, hka, hks, h0, h1⟩ := hcell x
    have hp1 := periodic_atomInterpDeriv N (g := g) (F := 0) fun t ↦ by rw [hg t, add_zero]
    have hs1 := hp1.int_mul ⌊x⌋ (x - ⌊x⌋)
    have hs2 := (periodic_periodicP1ShiftDeriv zero_lt_one _ hs hper g).int_mul ⌊x⌋ (x - ⌊x⌋)
    simp only [sub_zero, mul_one, sub_add_cancel] at hs1 hs2
    rw [hs1, hs2, periodicP1ShiftDeriv_eq_on_Ico zero_lt_one hs hper g k hks, h0, h1]
    exact atomInterpDeriv_eq_on_Ico hN g k.val hka

theorem isH1Periodic_atomInterp {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    IsH1Periodic 0 1 (atomInterp N g) (atomInterpDeriv N g) := by
  obtain ⟨h1, h2⟩ := atomInterp_eq_periodicP1ShiftInterp hN hg
  rw [h1, h2]; exact isH1Periodic_periodicP1ShiftInterp zero_lt_one _ _ _ (by rwa [sub_zero]) 0

theorem integral_atomInterp_eq_sum {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ} (hg : Function.Periodic g 1) :
    (∫ x in (0 : ℝ)..1, atomInterp N g x) =
      atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ((ℓ : ℝ) * atomSpacing N) := by
  rw [(atomInterp_eq_periodicP1ShiftInterp hN hg).1,
    integral_periodicP1ShiftInterp_eq_sum zero_lt_one _ _ _ (by rwa [sub_zero]) 0]
  have hcell : ∀ k : Fin (N - 1 + 1),
      (shiftNodes hN (atomNode N) k.succ - shiftNodes hN (atomNode N) k.castSucc) *
        ((g (shiftNodes hN (atomNode N) k.castSucc) + 0) +
          (g (shiftNodes hN (atomNode N) k.succ) + 0)) / 2 =
      (atomSpacing N / 2) * g ((k.val : ℝ) * atomSpacing N) +
        (atomSpacing N / 2) * g (((k.val + 1 : ℕ) : ℝ) * atomSpacing N) := fun k ↦ by
    simp only [shiftNodes, atomNode_apply, Fin.val_cast, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, add_zero]; ring
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : (∑ k : Fin (N - 1 + 1), g ((k.val : ℝ) * atomSpacing N)) =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ((ℓ : ℝ) * atomSpacing N) :=
    Finset.sum_bij (fun (k : Fin (N - 1 + 1)) _ ↦ if k.val = 0 then (N : ℤ) else (k.val : ℤ))
      (fun k _ ↦ by split_ifs <;> simp only [Finset.mem_Icc] <;> omega)
      (fun _ _ _ _ h ↦ by ext; split_ifs at h <;> omega)
      (fun ℓ hℓ ↦ by
        simp only [Finset.mem_Icc] at hℓ
        rcases eq_or_lt_of_le hℓ.2 with rfl | hlt
        · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
        · exact ⟨⟨ℓ.toNat, by omega⟩, Finset.mem_univ _, by dsimp only; split_ifs <;> omega⟩)
      fun k _ ↦ by
        split_ifs with hk0
        · rw [hk0, Nat.cast_zero, zero_mul, Int.cast_natCast, mul_atomSpacing_cancel hN]
          simpa using (hg 0).symm
        · simp
  have hs2 : (∑ k : Fin (N - 1 + 1), g (((k.val + 1 : ℕ) : ℝ) * atomSpacing N)) =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), g ((ℓ : ℝ) * atomSpacing N) :=
    Finset.sum_bij (fun (k : Fin (N - 1 + 1)) _ ↦ (k.val : ℤ) + 1)
      (fun k _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
      (fun ℓ hℓ ↦ by
        simp only [Finset.mem_Icc] at hℓ
        exact ⟨⟨(ℓ - 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  rw [hs1, hs2]; ring

/-- Continuous admissible atomistic displacement space `U` (`\label{Def:ACSpaceDisplace}`). -/
structure IsAtomisticDisp (N : ℕ) (u : ℝ → ℝ) : Prop where
  pos : 0 < N
  periodic : Function.Periodic u 1
  interp_eq : atomInterp N u = u
  integral_zero : (∫ x in (0 : ℝ)..1, u x) = 0

@[simp] theorem isAtomisticDisp_iff {N : ℕ} {u : ℝ → ℝ} : IsAtomisticDisp N u ↔
    0 < N ∧ Function.Periodic u 1 ∧ atomInterp N u = u ∧ (∫ x in (0 : ℝ)..1, u x) = 0 := by
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
theorem IsAtomisticDisp.isH1Periodic {N : ℕ} {u : ℝ → ℝ} (hu : IsAtomisticDisp N u) :
    IsH1Periodic 0 1 u (atomInterpDeriv N u) := by
  have h := isH1Periodic_atomInterp hu.pos hu.periodic; rwa [hu.interp_eq] at h
theorem IsAtomisticDisp.continuous {N : ℕ} {u : ℝ → ℝ} (hu : IsAtomisticDisp N u) :
    Continuous u := hu.isH1Periodic.continuous
/-- Scalar multiplication preserves `IsAtomisticDisp`. -/
theorem IsAtomisticDisp.smul {N : ℕ} {u : ℝ → ℝ} (hu : IsAtomisticDisp N u) (c : ℝ) :
    IsAtomisticDisp N (fun x ↦ c * u x) :=
  ⟨hu.pos, fun x ↦ by simp [hu.periodic x],
    funext fun x ↦ by rw [atomInterp_smul, congrFun hu.interp_eq x], by simp [hu.integral_zero]⟩

/-- Continuous admissible atomistic deformation set `Y` (`\label{Def:ACSetDeform}`). -/
def IsAtomisticDeform (N : ℕ) (F : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, IsAtomisticDisp N u ∧ ∀ x : ℝ, y x = F * x + u x
theorem isAtomisticDeform_def (N : ℕ) (F : ℝ) (y : ℝ → ℝ) :
    IsAtomisticDeform N F y ↔ ∃ u : ℝ → ℝ, IsAtomisticDisp N u ∧ ∀ x : ℝ, y x = F * x + u x := by
  rfl
@[simp] theorem isAtomisticDeform_iff {N : ℕ} {F : ℝ} {y : ℝ → ℝ} :
    IsAtomisticDeform N F y ↔ IsAtomisticDisp N (fun x ↦ y x - F * x) :=
  ⟨fun ⟨u, hu, hy⟩ ↦ by rwa [show (fun x ↦ y x - F * x) = u from funext fun x ↦ by rw [hy x]; ring],
   fun hu ↦ ⟨_, hu, fun x ↦ by ring⟩⟩

/-- Atomistic lattice vectorization `g_ℓ = g(ℓ * ε)` (`ℓ : ℤ`). -/
def atomVec (N : ℕ) (g : ℝ → ℝ) (ℓ : ℤ) : ℝ := g ((ℓ : ℝ) * atomSpacing N)
@[simp] theorem atomVec_apply (N : ℕ) (g : ℝ → ℝ) (ℓ : ℤ) :
    atomVec N g ℓ = g ((ℓ : ℝ) * atomSpacing N) := by rfl

/-- Discrete admissible atomistic displacement space `U^ε` (`\label{Def:ADSpaceDisplace}`). -/
structure IsDiscreteAtomDisp (N : ℕ) (ub : ℤ → ℝ) : Prop where
  pos : 0 < N
  periodic : ∀ ℓ : ℤ, ub (ℓ + (N : ℤ)) = ub ℓ
  sum_zero : atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), ub ℓ) = 0

@[simp] theorem isDiscreteAtomDisp_iff {N : ℕ} {ub : ℤ → ℝ} : IsDiscreteAtomDisp N ub ↔
    0 < N ∧ (∀ ℓ : ℤ, ub (ℓ + (N : ℤ)) = ub ℓ) ∧
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), ub ℓ) = 0 := by
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Discrete admissible atomistic deformation set `Y^ε` (`\label{Def:ADSpaceDeform}`). -/
def IsDiscreteAtomDeform (N : ℕ) (F : ℝ) (yb : ℤ → ℝ) : Prop :=
  ∃ ub : ℤ → ℝ, IsDiscreteAtomDisp N ub ∧ ∀ ℓ : ℤ, yb ℓ = F * (ℓ : ℝ) * atomSpacing N + ub ℓ
theorem isDiscreteAtomDeform_def (N : ℕ) (F : ℝ) (yb : ℤ → ℝ) :
    IsDiscreteAtomDeform N F yb ↔
      ∃ ub : ℤ → ℝ, IsDiscreteAtomDisp N ub ∧
        ∀ ℓ : ℤ, yb ℓ = F * (ℓ : ℝ) * atomSpacing N + ub ℓ := by rfl
@[simp] theorem isDiscreteAtomDeform_iff {N : ℕ} {F : ℝ} {yb : ℤ → ℝ} :
    IsDiscreteAtomDeform N F yb ↔
      IsDiscreteAtomDisp N (fun ℓ ↦ yb ℓ - F * (ℓ : ℝ) * atomSpacing N) :=
  ⟨fun ⟨ub, hub, hy⟩ ↦ by
      rwa [show (fun ℓ : ℤ ↦ yb ℓ - F * (ℓ : ℝ) * atomSpacing N) = ub from
        funext fun ℓ ↦ by rw [hy ℓ]; ring],
   fun hub ↦ ⟨_, hub, fun ℓ ↦ by ring⟩⟩

/-- Continuous-to-discrete equivalence on `P₁(T^ε)` via trapezoidal quadrature. -/
theorem isAtomisticDisp_iff_isDiscreteAtomDisp {N : ℕ} {u : ℝ → ℝ} (hu_p1 : atomInterp N u = u) :
    IsAtomisticDisp N u ↔ IsDiscreteAtomDisp N (atomVec N u) := by
  constructor
  · intro hu
    refine ⟨hu.pos, fun ℓ ↦ by
      simp only [atomVec_apply]; rw [atom_shift_add_N hu.pos]; exact hu.periodic _, ?_⟩
    have hint := integral_atomInterp_eq_sum hu.pos hu.periodic
    rw [hu.interp_eq, hu.integral_zero] at hint; simpa [atomVec_apply] using hint.symm
  · intro hd
    have hper : Function.Periodic u 1 := fun x ↦ by
      rw [← hu_p1]; let ℓ : ℤ := ⌊x / atomSpacing N⌋
      have h1 := hd.periodic ℓ; have h2 := hd.periodic (ℓ + 1); simp only [atomVec_apply] at h1 h2
      have hb : ((ℓ + (N : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N =
          ((ℓ + 1 + (N : ℤ) : ℤ) : ℝ) * atomSpacing N := by congr 2; omega
      rw [atomInterp_apply, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hd.pos.ne',
        ite_eq_right_iff.mpr fun h ↦ absurd h hd.pos.ne', floor_add_one_div_atomSpacing]
      simp only [endpointAffineInterp_apply]
      change u (((ℓ + (N : ℤ) : ℤ) : ℝ) * atomSpacing N) + _ = _
      rw [hb, h1, h2]; congr 1
      rw [← hb, atom_shift_add_N hd.pos, atom_shift_add_N_succ hd.pos]; congr 1; ring
    refine ⟨hd.pos, hper, hu_p1, ?_⟩
    rw [← hu_p1, integral_atomInterp_eq_sum hd.pos hper]; simpa [atomVec_apply] using hd.sum_zero

/-- Backward discrete strain `y'_ℓ = (y_ℓ - y_{ℓ-1}) / ε`. -/
def atomStrain (N : ℕ) (yb : ℤ → ℝ) (ℓ : ℤ) : ℝ := (yb ℓ - yb (ℓ - 1)) / atomSpacing N
@[simp] theorem atomStrain_apply (N : ℕ) (yb : ℤ → ℝ) (ℓ : ℤ) :
    atomStrain N yb ℓ = (yb ℓ - yb (ℓ - 1)) / atomSpacing N := by rfl
/-- Weighted discrete `ℓ²_ε(D)` squared seminorm on a finite index set `D ⊆ ℤ`. -/
def atomL2NormSqOn (N : ℕ) (D : Finset ℤ) (vb : ℤ → ℝ) : ℝ :=
  ∑ ℓ ∈ D, atomSpacing N * (vb ℓ) ^ 2
theorem atomL2NormSqOn_def (N : ℕ) (D : Finset ℤ) (vb : ℤ → ℝ) :
    atomL2NormSqOn N D vb = ∑ ℓ ∈ D, atomSpacing N * (vb ℓ) ^ 2 := by rfl
/-- Weighted discrete `ℓ²_ε(D)` seminorm on a finite index set `D ⊆ ℤ`. -/
def atomL2NormOn (N : ℕ) (D : Finset ℤ) (vb : ℤ → ℝ) : ℝ := Real.sqrt (atomL2NormSqOn N D vb)
theorem atomL2NormOn_def (N : ℕ) (D : Finset ℤ) (vb : ℤ → ℝ) :
    atomL2NormOn N D vb = Real.sqrt (atomL2NormSqOn N D vb) := by rfl
/-- Full-period weighted discrete `ℓ²_ε` squared seminorm over `1 ≤ ℓ ≤ N`. -/
def atomL2NormSq (N : ℕ) (vb : ℤ → ℝ) : ℝ := atomL2NormSqOn N (Finset.Icc (1 : ℤ) (N : ℤ)) vb
theorem atomL2NormSq_def (N : ℕ) (vb : ℤ → ℝ) :
    atomL2NormSq N vb = ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (vb ℓ) ^ 2 := by rfl
/-- Full-period weighted discrete `ℓ²_ε` seminorm over `1 ≤ ℓ ≤ N`. -/
def atomL2Norm (N : ℕ) (vb : ℤ → ℝ) : ℝ := Real.sqrt (atomL2NormSq N vb)
theorem atomL2Norm_def (N : ℕ) (vb : ℤ → ℝ) :
    atomL2Norm N vb = Real.sqrt (atomL2NormSq N vb) := by rfl
/-- Full-period discrete `ℓ^∞_ε` seminorm `max_{1 ≤ ℓ ≤ N} |vb ℓ|`. -/
def atomLinfNorm (N : ℕ) (vb : ℤ → ℝ) : ℝ :=
  NNReal.toReal ((Finset.Icc (1 : ℤ) (N : ℤ)).sup fun ℓ : ℤ ↦ ‖vb ℓ‖₊)
theorem atomLinfNorm_def (N : ℕ) (vb : ℤ → ℝ) :
    atomLinfNorm N vb = NNReal.toReal ((Finset.Icc (1 : ℤ) (N : ℤ)).sup fun ℓ : ℤ ↦ ‖vb ℓ‖₊) := by
  rfl
theorem atomLinfNorm_nonneg (N : ℕ) (vb : ℤ → ℝ) : 0 ≤ atomLinfNorm N vb := NNReal.coe_nonneg _
theorem abs_le_atomLinfNorm {N : ℕ} {vb : ℤ → ℝ} {ℓ : ℤ}
    (hℓ : ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ)) : |vb ℓ| ≤ atomLinfNorm N vb := by
  rw [atomLinfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : ℤ ↦ ‖vb j‖₊) hℓ)
theorem atomLinfNorm_le_of_forall {N : ℕ} {vb : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), |vb ℓ| ≤ C) : atomLinfNorm N vb ≤ C := by
  rw [atomLinfNorm_def, ← Real.coe_toNNReal C hC]
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun ℓ hℓ ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]; exact h ℓ hℓ)

/-- Exact `L²([0, 1])` derivative = discrete `ℓ²_ε` strain identity
(`\label{Eq:FirstDerivativeL2Identity}`). -/
theorem integral_atomInterpDeriv_sq_eq_atomL2NormSq {N : ℕ} (hN : 0 < N) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, (atomInterpDeriv N g x) ^ 2) =
      atomL2NormSq N (atomStrain N (atomVec N g)) := by
  have hs := strictMono_shiftNodes hN (strictMono_atomNode hN)
  have hs0 : shiftNodes hN (atomNode N) 0 = 0 := by simp [shiftNodes]
  have hsl : shiftNodes hN (atomNode N) (Fin.last (N - 1 + 1)) = 1 := by
    have := atomNode_shift_period hN; linarith
  have h0s : ∀ k : Fin (N - 1 + 1),
      shiftNodes hN (atomNode N) k.castSucc = ((k.val : ℤ) : ℝ) * atomSpacing N :=
    fun _ ↦ by simp [shiftNodes]
  have h1s : ∀ k : Fin (N - 1 + 1),
      shiftNodes hN (atomNode N) k.succ = (((k.val : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N :=
    fun _ ↦ by simp [shiftNodes, Nat.cast_add]
  have hcell_eq : ∀ k : Fin (N - 1 + 1),
      ∀ t ∈ Ioo (shiftNodes hN (atomNode N) k.castSucc) (shiftNodes hN (atomNode N) k.succ),
      (atomInterpDeriv N g t) ^ 2 = (atomStrain N (atomVec N g) ((k.val : ℤ) + 1)) ^ 2 := by
    intro k t ht; rw [h0s k, h1s k] at ht
    rw [atomInterpDeriv_eq_on_Ico hN g k.val ⟨ht.1.le, ht.2⟩, endpointSlope_apply, atomStrain_apply,
      atomVec_apply, atomVec_apply]
    congr 2
    · rw [show ((k.val : ℤ) + 1 - 1 : ℤ) = (k.val : ℤ) by omega]
    · push_cast; ring
  have hint : ∀ k : Fin (N - 1 + 1), IntervalIntegrable (fun x ↦ (atomInterpDeriv N g x) ^ 2)
      volume (shiftNodes hN (atomNode N) k.castSucc) (shiftNodes hN (atomNode N) k.succ) :=
    fun k ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le (hs Fin.castSucc_lt_succ).le).mpr
      ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun t ht ↦ (hcell_eq k t ht).symm) measurableSet_Ioo)
  rw [← hs0, ← hsl, integral_subdivision_eq_sum hint, atomL2NormSq_def]
  refine Finset.sum_bij (fun (k : Fin (N - 1 + 1)) _ ↦ (k.val : ℤ) + 1)
    (fun k _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
    (fun ℓ hℓ ↦ by
      simp only [Finset.mem_Icc] at hℓ
      exact ⟨⟨(ℓ - 1).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩) fun k _ ↦ ?_
  have hlt := hs (Fin.castSucc_lt_succ (i := k))
  rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (hcell_eq k), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const, smul_eq_mul,
    h0s k, h1s k]
  congr 1; push_cast; ring

/-! ### 2. Pair Interaction Potential, Bonds & Atomistic Energy -/

/-- Lennard-Jones-type interaction potential assumptions on `(0, +∞)`: `C³((0, +∞))`, convex on
`(0, rStar)` and concave on `(rStar, +∞)` for `0 < rStar`. -/
structure IsInteractionPotential (φ : ℝ → ℝ) (rStar : ℝ) : Prop where
  rStar_pos : 0 < rStar
  contDiffOn : ContDiffOn ℝ 3 φ (Ioi 0)
  convexOn : ConvexOn ℝ (Ioo 0 rStar) φ
  concaveOn : ConcaveOn ℝ (Ioi rStar) φ

@[simp] theorem isInteractionPotential_iff {φ : ℝ → ℝ} {rStar : ℝ} :
    IsInteractionPotential φ rStar ↔ 0 < rStar ∧ ContDiffOn ℝ 3 φ (Ioi 0) ∧
      ConvexOn ℝ (Ioo 0 rStar) φ ∧ ConcaveOn ℝ (Ioi rStar) φ := by
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩
theorem IsInteractionPotential.differentiableAt {φ : ℝ → ℝ} {rStar x : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hx : 0 < x) : DifferentiableAt ℝ φ x :=
  (hφ.contDiffOn.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by decide)
theorem IsInteractionPotential.hasDerivAt {φ : ℝ → ℝ} {rStar x : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hx : 0 < x) : HasDerivAt φ (deriv φ x) x :=
  (hφ.differentiableAt hx).hasDerivAt

/-- Interval difference quotient `D_ω y = (y b - y a) / (b - a)` (`0` if `b ≤ a`). -/
def intervalDiffQuot (a b : ℝ) (y : ℝ → ℝ) : ℝ := if b ≤ a then 0 else (y b - y a) / (b - a)
theorem intervalDiffQuot_def (a b : ℝ) (y : ℝ → ℝ) :
    intervalDiffQuot a b y = if b ≤ a then 0 else (y b - y a) / (b - a) := by rfl
@[simp] theorem intervalDiffQuot_of_le {a b : ℝ} (hba : b ≤ a) (y : ℝ → ℝ) :
    intervalDiffQuot a b y = 0 := by rw [intervalDiffQuot_def]; split_ifs; rfl
theorem intervalDiffQuot_of_lt {a b : ℝ} (hab : a < b) (y : ℝ → ℝ) :
    intervalDiffQuot a b y = (y b - y a) / (b - a) := by
  rw [intervalDiffQuot_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hab)]
@[simp] theorem intervalDiffQuot_add_const (a b : ℝ) (y : ℝ → ℝ) (C : ℝ) :
    intervalDiffQuot a b (fun x ↦ y x + C) = intervalDiffQuot a b y := by
  by_cases h : b ≤ a <;> simp [intervalDiffQuot_def, h]
theorem intervalDiffQuot_linear {a b : ℝ} (hab : a < b) (F : ℝ) :
    intervalDiffQuot a b (fun x ↦ F * x) = F := by
  rw [intervalDiffQuot_of_lt hab]; field_simp [(sub_pos.mpr hab).ne']

/-- Nearest- and next-nearest-neighbour interaction bonds `b = (i * ε, (i + r_b) * ε)`. -/
structure Bond (N : ℕ) where
  /-- Left atom index `i ∈ Fin N` of the fundamental bond `(i * ε, (i + r_b) * ε)`. -/
  idx : Fin N
  /-- Whether the bond is a next-nearest-neighbour bond (`r_b = 2`) rather than `r_b = 1`. -/
  isNextNearest : Bool
  deriving DecidableEq

instance instFintypeBond (N : ℕ) : Fintype (Bond N) :=
  Fintype.ofEquiv (Fin N × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun b ↦ (b.1, b.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Interaction range `r_b ∈ {1, 2}` of a bond `b`. -/
def Bond.range {N : ℕ} (b : Bond N) : ℕ := if b.isNextNearest then 2 else 1
theorem Bond.range_def {N : ℕ} (b : Bond N) : b.range = if b.isNextNearest then 2 else 1 := by rfl
@[simp] theorem Bond.range_false {N : ℕ} (i : Fin N) : (Bond.mk i false).range = 1 := by rfl
@[simp] theorem Bond.range_true {N : ℕ} (i : Fin N) : (Bond.mk i true).range = 2 := by rfl
theorem Bond.range_pos {N : ℕ} (b : Bond N) : 0 < b.range := by
  cases hb : b.isNextNearest <;> simp [Bond.range_def, hb]
/-- Left endpoint `i * ε` of bond `b`. -/
def bondLeft {N : ℕ} (b : Bond N) : ℝ := (b.idx : ℝ) * atomSpacing N
/-- Right endpoint `(i + r_b) * ε` of bond `b`. -/
def bondRight {N : ℕ} (b : Bond N) : ℝ := ((b.idx : ℝ) + (b.range : ℝ)) * atomSpacing N
/-- Open interval `(bondLeft b, bondRight b)` spanned by bond `b`. -/
def bondIoo {N : ℕ} (b : Bond N) : Set ℝ := Ioo (bondLeft b) (bondRight b)
/-- Difference quotient `D_b y` across bond `b`. -/
def bondDiffQuot {N : ℕ} (b : Bond N) (y : ℝ → ℝ) : ℝ :=
  intervalDiffQuot (bondLeft b) (bondRight b) y
theorem bondLeft_def {N : ℕ} (b : Bond N) : bondLeft b = (b.idx : ℝ) * atomSpacing N := by rfl
theorem bondRight_def {N : ℕ} (b : Bond N) :
    bondRight b = ((b.idx : ℝ) + (b.range : ℝ)) * atomSpacing N := by rfl
theorem bondIoo_def {N : ℕ} (b : Bond N) : bondIoo b = Ioo (bondLeft b) (bondRight b) := by rfl
theorem bondDiffQuot_def {N : ℕ} (b : Bond N) (y : ℝ → ℝ) :
    bondDiffQuot b y = intervalDiffQuot (bondLeft b) (bondRight b) y := by rfl
theorem bondLeft_lt_bondRight {N : ℕ} (b : Bond N) : bondLeft b < bondRight b := by
  rw [bondLeft_def, bondRight_def]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (Nat.cast_pos.mpr b.range_pos))
    (atomSpacing_pos (Nat.zero_lt_of_lt b.idx.isLt))
theorem sum_bond_eq {N : ℕ} {α : Type*} [AddCommMonoid α] (f : Bond N → α) :
    (∑ b : Bond N, f b) = (∑ i : Fin N, f ⟨i, false⟩) + (∑ i : Fin N, f ⟨i, true⟩) := by
  let e : (Fin N × Bool) ≃ Bond N :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun b ↦ (b.1, b.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type_right]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, add_comm]

/-- Atomistic stored energy per period `E_a(y)` (`\label{Eq:AStoredEnergy}`). -/
def atomStoredEnergy (N : ℕ) (φ y : ℝ → ℝ) : ℝ :=
  ∑ b : Bond N, atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y)
theorem atomStoredEnergy_def (N : ℕ) (φ y : ℝ → ℝ) : atomStoredEnergy N φ y =
    ∑ b : Bond N, atomSpacing N * φ ((b.range : ℝ) * bondDiffQuot b y) := by rfl
/-- Discrete strain-sum form of the atomistic stored energy. -/
def discreteAtomStoredEnergy (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) : ℝ :=
  atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (atomStrain N yb ℓ)) + atomSpacing N *
    (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (atomStrain N yb ℓ + atomStrain N yb (ℓ - 1)))
theorem discreteAtomStoredEnergy_def (N : ℕ) (φ : ℝ → ℝ) (yb : ℤ → ℝ) :
    discreteAtomStoredEnergy N φ yb =
      atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (atomStrain N yb ℓ)) + atomSpacing N *
        (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ (atomStrain N yb ℓ + atomStrain N yb (ℓ - 1))) := by
  rfl

theorem atomStoredEnergy_eq_discreteAtomStoredEnergy {N : ℕ} (hN : 0 < N) (φ : ℝ → ℝ)
    {y : ℝ → ℝ} {F : ℝ} (hy : ∀ x, y (x + 1) = y x + F) :
    atomStoredEnergy N φ y = discreteAtomStoredEnergy N φ (atomVec N y) := by
  have hε := atomSpacing_pos hN
  rw [atomStoredEnergy_def, sum_bond_eq, discreteAtomStoredEnergy_def,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_bij (fun (k : Fin N) _ ↦ (k.val : ℤ) + 1)
      (fun k _ ↦ by simp only [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
      (fun ℓ hℓ ↦ by
        simp only [Finset.mem_Icc] at hℓ
        exact ⟨⟨(ℓ - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩) fun k _ ↦ ?_
    refine congrArg (atomSpacing N * ·) (congrArg φ ?_)
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight ⟨k, false⟩),
      bondLeft_def, bondRight_def, Bond.range_false, Nat.cast_one, one_mul, atomStrain_apply,
      atomVec_apply, atomVec_apply]
    field_simp [hε.ne']; push_cast; ring
  · refine Finset.sum_bij
      (fun (k : Fin N) _ ↦ if k.val + 1 = N then 1 else (k.val : ℤ) + 2)
      (fun k _ ↦ by split_ifs <;> simp only [Finset.mem_Icc] <;> omega)
      (fun _ _ _ _ h ↦ by ext; split_ifs at h <;> omega)
      (fun ℓ hℓ ↦ by
        simp only [Finset.mem_Icc] at hℓ
        rcases eq_or_lt_of_le hℓ.1 with rfl | hgt
        · exact ⟨⟨N - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
        · exact ⟨⟨(ℓ - 2).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; split_ifs <;> omega⟩)
      fun k _ ↦ ?_
    refine congrArg (atomSpacing N * ·) (congrArg φ ?_)
    rw [bondDiffQuot_def, intervalDiffQuot_of_lt (bondLeft_lt_bondRight ⟨k, true⟩),
      bondLeft_def, bondRight_def, Bond.range_true, Nat.cast_ofNat]
    split_ifs with hlast
    · have hkN : (k.val : ℝ) * atomSpacing N = 1 - atomSpacing N := by
        have : ((k.val + 1 : ℕ) : ℝ) * atomSpacing N = 1 := by
          rw [hlast]; exact mul_atomSpacing_cancel hN
        push_cast at this; linarith
      have hr : ((k.val : ℝ) + 2) * atomSpacing N = atomSpacing N + 1 := by linarith
      have hl : (k.val : ℝ) * atomSpacing N = -atomSpacing N + 1 := by linarith
      simp only [atomStrain_apply, atomVec_apply]
      rw [hr, hl, hy _, hy _]; field_simp [hε.ne']; push_cast; ring
    · simp only [atomStrain_apply, atomVec_apply]; field_simp [hε.ne']; push_cast; ring

/-- First variation `E'_a(y)[v]` of the atomistic stored energy (`\label{VariationalAStore}`). -/
def atomStoredEnergyDeriv (N : ℕ) (φ y v : ℝ → ℝ) : ℝ :=
  ∑ b : Bond N, atomSpacing N * deriv φ ((b.range : ℝ) * bondDiffQuot b y) *
    ((b.range : ℝ) * bondDiffQuot b v)
theorem atomStoredEnergyDeriv_def (N : ℕ) (φ y v : ℝ → ℝ) : atomStoredEnergyDeriv N φ y v =
    ∑ b : Bond N, atomSpacing N * deriv φ ((b.range : ℝ) * bondDiffQuot b y) *
      ((b.range : ℝ) * bondDiffQuot b v) := by rfl
/-- Atomistic external-force pairing `⟨f, u⟩_ε = ∫_0^1 I_ε(f * u)`. -/
def atomExtPairing (N : ℕ) (f u : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, atomInterp N (fun t ↦ f t * u t) x
theorem atomExtPairing_def (N : ℕ) (f u : ℝ → ℝ) :
    atomExtPairing N f u = ∫ x in (0 : ℝ)..1, atomInterp N (fun t ↦ f t * u t) x := by rfl
theorem atomExtPairing_eq_sum {N : ℕ} (hN : 0 < N) {f u : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hu : Function.Periodic u 1) :
    atomExtPairing N f u =
      ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * atomVec N f ℓ * atomVec N u ℓ := by
  rw [atomExtPairing_def, integral_atomInterp_eq_sum hN (fun t ↦ by simp [hf t, hu t]),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [atomVec_apply]; ring
/-- Total atomistic energy functional `E_a(y; F)`. -/
def atomTotalEnergy (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y : ℝ → ℝ) : ℝ :=
  atomStoredEnergy N φ y - atomExtPairing N f (fun x ↦ y x - F * x)
theorem atomTotalEnergy_def (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y : ℝ → ℝ) :
    atomTotalEnergy N φ F f y =
      atomStoredEnergy N φ y - atomExtPairing N f (fun x ↦ y x - F * x) := by rfl

/-- Local minimizer of the atomistic total energy on `Y` (`\label{Eq:LocalMinimaA}`). -/
structure IsAtomisticSolution (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y_a : ℝ → ℝ) : Prop where
  deform : IsAtomisticDeform N F y_a
  local_min : ∃ δ > 0, ∀ v : ℝ → ℝ, IsAtomisticDisp N v →
    atomLinfNorm N (atomStrain N (atomVec N v)) < δ →
    atomTotalEnergy N φ F f y_a ≤ atomTotalEnergy N φ F f (fun x ↦ y_a x + v x)
theorem isAtomisticSolution_def (N : ℕ) (φ : ℝ → ℝ) (F : ℝ) (f y_a : ℝ → ℝ) :
    IsAtomisticSolution N φ F f y_a ↔ IsAtomisticDeform N F y_a ∧
      ∃ δ > 0, ∀ v : ℝ → ℝ, IsAtomisticDisp N v →
        atomLinfNorm N (atomStrain N (atomVec N v)) < δ →
        atomTotalEnergy N φ F f y_a ≤ atomTotalEnergy N φ F f (fun x ↦ y_a x + v x) := by
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- Chain rule for `t ↦ φ (a + t * b)` at `t = 0` (`a > 0`). -/
theorem hasDerivAt_comp_affine {φ : ℝ → ℝ} {rStar a b : ℝ}
    (hφ : IsInteractionPotential φ rStar) (ha : 0 < a) :
    HasDerivAt (fun t ↦ φ (a + t * b)) (deriv φ a * b) 0 := by
  have hlin : HasDerivAt (fun t ↦ a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hc := (hφ.hasDerivAt (by simpa using ha)).comp (0 : ℝ) hlin
  simpa [Function.comp_def] using hc

/-- First-order variational optimality equation for an atomistic local minimizer with positive
strains (`\label{VariationalA}`). -/
theorem atomVariationalEq {N : ℕ} {φ : ℝ → ℝ} {rStar F : ℝ} {f y_a : ℝ → ℝ}
    (hφ : IsInteractionPotential φ rStar) (hy : IsAtomisticSolution N φ F f y_a)
    (hpos : ∀ x : ℝ, 0 < atomInterpDeriv N y_a x) {v : ℝ → ℝ} (hv : IsAtomisticDisp N v) :
    atomStoredEnergyDeriv N φ y_a v = atomExtPairing N f v := by
  have hN := hv.pos; obtain ⟨δ, hδ, hmin⟩ := hy.local_min
  have hloc : IsLocalMin (fun t ↦ atomTotalEnergy N φ F f (fun x ↦ y_a x + t * v x)) 0 := by
    let Mv := atomLinfNorm N (atomStrain N (atomVec N v)) + 1
    have hMv : 0 < Mv := add_pos_of_nonneg_of_pos (atomLinfNorm_nonneg _ _) zero_lt_one
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (div_pos hδ hMv)) (div_pos hδ hMv)] with t ht
    have hle : atomLinfNorm N (atomStrain N (atomVec N (fun x ↦ t * v x))) ≤ |t| * Mv :=
      atomLinfNorm_le_of_forall (mul_nonneg (abs_nonneg t) hMv.le) fun ℓ hℓ ↦ by
        rw [show atomStrain N (atomVec N (fun x ↦ t * v x)) ℓ = t * atomStrain N (atomVec N v) ℓ by
          simp only [atomStrain_apply, atomVec_apply]; ring, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (abs_le_atomLinfNorm hℓ) (le_add_of_nonneg_right zero_le_one)) (abs_nonneg t)
    simpa using hmin (fun x ↦ t * v x) (hv.smul t)
      (lt_of_le_of_lt hle ((lt_div_iff₀ hMv).mp (abs_lt.mpr ht)))
  have hstep : ∀ m : ℤ,
      y_a ((m : ℝ) * atomSpacing N) < y_a (((m + 1 : ℤ) : ℝ) * atomSpacing N) := fun m ↦ by
    have hd := hpos ((m : ℝ) * atomSpacing N); have hε := atomSpacing_pos hN
    rw [atomInterpDeriv_eq_on_Ico hN y_a m
      ⟨le_rfl, mul_lt_mul_of_pos_right (by push_cast; linarith) hε⟩, endpointSlope_apply,
      atomCell_sub_eq, div_pos_iff_of_pos_right hε] at hd
    linarith
  have hderiv_stored : HasDerivAt (fun t ↦ atomStoredEnergy N φ (fun x ↦ y_a x + t * v x))
      (atomStoredEnergyDeriv N φ y_a v) 0 := by
    simp only [atomStoredEnergy_def, atomStoredEnergyDeriv_def]
    refine HasDerivAt.fun_sum fun b _ ↦ ?_
    have hlt := bondLeft_lt_bondRight b
    have hb_pos : 0 < (b.range : ℝ) * bondDiffQuot b y_a := by
      rw [bondDiffQuot_def, intervalDiffQuot_of_lt hlt]
      refine mul_pos (Nat.cast_pos.mpr b.range_pos) (div_pos (sub_pos.mpr ?_) (sub_pos.mpr hlt))
      rw [bondLeft_def, bondRight_def]
      cases hb : b.isNextNearest with
      | false =>
        have hr : b.range = 1 := by simp [Bond.range_def, hb]
        rw [hr]; simpa [Int.cast_add] using hstep b.idx.val
      | true =>
        have hr : b.range = 2 := by simp [Bond.range_def, hb]
        rw [hr]; have h1 := hstep b.idx.val; have h2 := hstep (b.idx.val + 1); push_cast at h1 h2 ⊢
        rw [show ((b.idx.val : ℝ) + 1 + 1) * atomSpacing N =
          ((b.idx.val : ℝ) + 2) * atomSpacing N by ring] at h2
        exact lt_trans h1 h2
    simp_rw [show ∀ t, (b.range : ℝ) * bondDiffQuot b (fun x ↦ y_a x + t * v x) =
      (b.range : ℝ) * bondDiffQuot b y_a + t * ((b.range : ℝ) * bondDiffQuot b v) from fun _ ↦ by
        simp only [bondDiffQuot_def, intervalDiffQuot_of_lt hlt]; ring]
    simpa [mul_assoc] using (hasDerivAt_comp_affine hφ hb_pos).const_mul (atomSpacing N)
  have hderiv_ext : HasDerivAt (fun t ↦ atomExtPairing N f (fun x ↦ (y_a x + t * v x) - F * x))
      (atomExtPairing N f v) 0 := by
    have heq : ∀ t, atomExtPairing N f (fun x ↦ (y_a x + t * v x) - F * x) =
        atomExtPairing N f (fun x ↦ y_a x - F * x) + t * atomExtPairing N f v := fun t ↦ by
      rw [atomExtPairing_def, atomExtPairing_def, atomExtPairing_def]
      have hfun : (fun x ↦ atomInterp N (fun z ↦ f z * ((y_a z + t * v z) - F * z)) x) =
          fun x ↦ atomInterp N (fun z ↦ f z * (y_a z - F * z)) x +
            t * atomInterp N (fun z ↦ f z * v z) x := funext fun x ↦ by
        rw [show (fun z ↦ f z * ((y_a z + t * v z) - F * z)) =
          fun z ↦ f z * (y_a z - F * z) + t * (f z * v z) from funext fun _ ↦ by ring,
          atomInterp_add, atomInterp_smul]
      rw [hfun, intervalIntegral.integral_add ((continuous_atomInterp hN _).intervalIntegrable 0 1)
        (((continuous_atomInterp hN _).const_mul t).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    simp_rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (atomExtPairing N f v)).const_add
      (atomExtPairing N f fun x ↦ y_a x - F * x)
  linarith [hloc.hasDerivAt_eq_zero (hderiv_stored.sub hderiv_ext)]


end Papers.arxiv_1112_5480

end
