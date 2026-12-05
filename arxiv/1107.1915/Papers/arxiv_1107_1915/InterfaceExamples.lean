module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Durán, Giovani L. Vasconcelos,
   "Interface growth in the channel geometry and tripolar Loewner evolutions", arXiv:1107.1915
   (v1), https://arxiv.org/abs/1107.1915, DOI: https://doi.org/10.1103/PhysRevE.84.051602.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1107_1915.InterfaceEvolution

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Single-Tip, Multi-Tip, and Multi-Interface Loewner Examples

Formalization of the endpoint growth-factor elimination and the concrete interface evolution
examples from Section III.B of M. A. Durán and G. L. Vasconcelos, *Interface growth in the
channel geometry and tripolar Loewner evolutions*, `arXiv:1107.1915v1`
(Phys. Rev. E **84**, 051602, 2011), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».assembleGrowthFactorVec`,
  `Papers.«arxiv-1107.1915».satisfiesLinearMomentSumRules_assembleGrowthFactorVec`,
  `Papers.«arxiv-1107.1915».endpointGrowthFactors_unique`:
  unique elimination of endpoint growth factors `d₀, d_{M+1}` from interior tip/trough growth
  factors via the two linear moment sum rules.
* `Papers.«arxiv-1107.1915».singleTipGeneralEndpointFactors`,
  `Papers.«arxiv-1107.1915».symmetricSingleTip_sumRules`,
  `Papers.«arxiv-1107.1915».symmetricSingleTip_transformedGrowthFactors`,
  `Papers.«arxiv-1107.1915».symmetricSingleTip_loewnerField_eq`,
  `Papers.«arxiv-1107.1915».symmetricSingleTip_drivingField_endpoints`,
  `Papers.«arxiv-1107.1915».symmetricInterfaceCoeffA_bounds`,
  `Papers.«arxiv-1107.1915».symmetricSingleTipDrivingField_pos`,
  `Papers.«arxiv-1107.1915».symmetricSingleTipGrowthFactorPrinted_eq_sqrt`,
  `Papers.«arxiv-1107.1915».errata_eq_ast_counterexample`,
  `Papers.«arxiv-1107.1915».errata_symmetric_growth_factor_counterexample`:
  general and symmetric single-tip (`N = 3`) reductions, monotonic channel-filling dynamics,
  trigonometric equivalence, and formal counterexamples to the two Section III.B.1 printed
  discrepancies.
* `Papers.«arxiv-1107.1915».symmetricTwoTip_sumRules`,
  `Papers.«arxiv-1107.1915».symmetricTwoTip_transformedGrowthFactors_symm`,
  `Papers.«arxiv-1107.1915».symmetricTwoTip_drivingField_symm`:
  reflection-symmetry invariance for a symmetric two-tip, one-trough (`N = 5`) interface.
* `Papers.«arxiv-1107.1915».channelVertexHeightCoeff_prefix_zero`,
  `Papers.«arxiv-1107.1915».symmetricTwoInterface_block_sumRules`,
  `Papers.«arxiv-1107.1915».symmetricTwoInterface_transformedGrowthFactors_symm`,
  `Papers.«arxiv-1107.1915».symmetricTwoInterface_drivingField_symm`:
  decoupled per-interface sum-rule decoupling and reflection-symmetry invariance for two symmetric
  single-tip interfaces (`n = 2`, `N = 6`).

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`, Section III.B,
lines 426–543):

* Endpoint elimination (`preprint_pre.tex:426`):
  `assembleGrowthFactorVec`, `satisfiesLinearMomentSumRules_assembleGrowthFactorVec`,
  `endpointGrowthFactors_unique`.
* Single tip (`preprint_pre.tex:430-474`, `\label{eq:Ls}`, `\label{eq:Ap}`, `\label{eq:ast}`):
  `singleTipGeneralEndpointFactors`, `symmetricSingleTip_sumRules`,
  `symmetricSingleTip_transformedGrowthFactors`, `symmetricSingleTip_loewnerField_eq`,
  `symmetricSingleTip_drivingField_endpoints`, `symmetricInterfaceCoeffA_bounds`,
  `symmetricSingleTipDrivingField_pos`, `symmetricSingleTipGrowthFactorPrinted_eq_sqrt`,
  `errata_eq_ast_counterexample`, `errata_symmetric_growth_factor_counterexample`.
* Multiple tips (`preprint_pre.tex:486-507`):
  `symmetricTwoTip_sumRules`, `symmetricTwoTip_transformedGrowthFactors_symm`,
  `symmetricTwoTip_drivingField_symm`.
* Multiple interfaces (`preprint_pre.tex:509-543`):
  `channelVertexHeightCoeff_prefix_zero`, `symmetricTwoInterface_block_sumRules`,
  `symmetricTwoInterface_transformedGrowthFactors_symm`,
  `symmetricTwoInterface_drivingField_symm`.

## Formalization notes

Two algebraic discrepancies in Section III.B.1 (Eqs. (45)–(46), `preprint_pre.tex:448, 452-454`)
are witnessed by `errata_eq_ast_counterexample` and
`errata_symmetric_growth_factor_counterexample`; see `Papers/arxiv-1107.1915/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter Set Topology
open scoped Real

/-! ### Section 1: Endpoint Growth-Factor Elimination -/

/-- Assemble a full growth-factor vector `d : Fin (M + 2) → ℝ` from interior tip/trough values
`dInt : Fin M → ℝ` so that `∑ i, d_i = 0` and `∑ i, a_i d_i = 0` hold whenever
`a (Fin.last (M + 1)) ≠ a 0`. -/
noncomputable def assembleGrowthFactorVec {M : ℕ} (a : Fin (M + 2) → ℝ)
    (dInt : Fin M → ℝ) (i : Fin (M + 2)) : ℝ :=
  if h0 : i = 0 then
    (∑ k : Fin M, (a k.castSucc.succ - a (Fin.last (M + 1))) * dInt k) /
      (a (Fin.last (M + 1)) - a 0)
  else if h : i = Fin.last (M + 1) then
    (∑ k : Fin M, (a 0 - a k.castSucc.succ) * dInt k) /
      (a (Fin.last (M + 1)) - a 0)
  else
    dInt ⟨i.val - 1, by
      have hi0 : i.val ≠ 0 := fun h' ↦ h0 (Fin.ext h')
      have hilast : i.val ≠ M + 1 := fun h' ↦ h (Fin.ext h')
      omega⟩

@[simp]
theorem assembleGrowthFactorVec_zero {M : ℕ} (a : Fin (M + 2) → ℝ) (dInt : Fin M → ℝ) :
    assembleGrowthFactorVec a dInt 0 =
      (∑ k : Fin M, (a k.castSucc.succ - a (Fin.last (M + 1))) * dInt k) /
        (a (Fin.last (M + 1)) - a 0) := by
  simp [assembleGrowthFactorVec]

@[simp]
theorem assembleGrowthFactorVec_last {M : ℕ} (a : Fin (M + 2) → ℝ) (dInt : Fin M → ℝ) :
    assembleGrowthFactorVec a dInt (Fin.last (M + 1)) =
      (∑ k : Fin M, (a 0 - a k.castSucc.succ) * dInt k) /
        (a (Fin.last (M + 1)) - a 0) := by
  have hne : (Fin.last (M + 1) : Fin (M + 2)) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
  simp [assembleGrowthFactorVec, hne]

@[simp]
theorem assembleGrowthFactorVec_interior {M : ℕ} (a : Fin (M + 2) → ℝ)
    (dInt : Fin M → ℝ) (k : Fin M) :
    assembleGrowthFactorVec a dInt k.castSucc.succ = dInt k := by
  have h0 : k.castSucc.succ ≠ (0 : Fin (M + 2)) := Fin.ext_iff.not.mpr (by simp)
  have hlast : k.castSucc.succ ≠ Fin.last (M + 1) :=
    Fin.ext_iff.not.mpr (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)
  simp [assembleGrowthFactorVec, h0, hlast]

private lemma sum_fin_add_two {M : ℕ} (f : Fin (M + 2) → ℝ) :
    ∑ i : Fin (M + 2), f i = f 0 + (∑ k : Fin M, f k.castSucc.succ) + f (Fin.last (M + 1)) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last]
  ring

/-- `assembleGrowthFactorVec a dInt` satisfies both linear moment sum rules whenever the two
interface endpoints are distinct (`a (Fin.last (M + 1)) ≠ a 0`). -/
theorem satisfiesLinearMomentSumRules_assembleGrowthFactorVec {M : ℕ} {a : Fin (M + 2) → ℝ}
    (ha : a (Fin.last (M + 1)) ≠ a 0) (dInt : Fin M → ℝ) :
    SatisfiesLinearMomentSumRules a (assembleGrowthFactorVec a dInt) := by
  rw [satisfiesLinearMomentSumRules_iff]
  have hspan : a (Fin.last (M + 1)) - a 0 ≠ 0 := sub_ne_zero.mpr ha
  refine ⟨?_, ?_⟩
  · rw [sum_fin_add_two, assembleGrowthFactorVec_zero, assembleGrowthFactorVec_last]
    simp_rw [assembleGrowthFactorVec_interior]
    field_simp [hspan]
    have hmul :
        (∑ x : Fin M, (a x.castSucc.succ - a (Fin.last (M + 1))) * dInt x) +
          (∑ x : Fin M, (a 0 - a x.castSucc.succ) * dInt x) +
          (∑ x : Fin M, dInt x) * (a (Fin.last (M + 1)) - a 0) = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      ring
    linarith
  · rw [sum_fin_add_two, assembleGrowthFactorVec_zero, assembleGrowthFactorVec_last]
    simp_rw [assembleGrowthFactorVec_interior]
    field_simp [hspan]
    have hmul :
        a 0 * (∑ x : Fin M, (a x.castSucc.succ - a (Fin.last (M + 1))) * dInt x) +
          a (Fin.last (M + 1)) * (∑ x : Fin M, (a 0 - a x.castSucc.succ) * dInt x) +
          (a (Fin.last (M + 1)) - a 0) * ∑ x : Fin M, a x.castSucc.succ * dInt x = 0 := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      ring
    linarith

/-- Any growth-factor vector `d` satisfying `SatisfiesLinearMomentSumRules a d` with
`a (Fin.last (M + 1)) ≠ a 0` is uniquely determined by its interior components. -/
theorem endpointGrowthFactors_unique {M : ℕ} {a d : Fin (M + 2) → ℝ}
    (ha : a (Fin.last (M + 1)) ≠ a 0) (hsum : SatisfiesLinearMomentSumRules a d) :
    d = assembleGrowthFactorVec a (fun k : Fin M ↦ d k.castSucc.succ) := by
  rw [satisfiesLinearMomentSumRules_iff] at hsum
  have hspan : a (Fin.last (M + 1)) - a 0 ≠ 0 := sub_ne_zero.mpr ha
  have hs1 : d 0 + d (Fin.last (M + 1)) = -∑ k : Fin M, d k.castSucc.succ := by
    have := hsum.1
    rw [sum_fin_add_two] at this
    linarith
  have hs2 : a 0 * d 0 + a (Fin.last (M + 1)) * d (Fin.last (M + 1)) =
      -∑ k : Fin M, a k.castSucc.succ * d k.castSucc.succ := by
    have := hsum.2
    rw [sum_fin_add_two] at this
    linarith
  have hd0 : d 0 = assembleGrowthFactorVec a (fun k : Fin M ↦ d k.castSucc.succ) 0 := by
    rw [assembleGrowthFactorVec_zero, eq_div_iff hspan]
    have hcomb : d 0 * (a (Fin.last (M + 1)) - a 0) =
        a (Fin.last (M + 1)) * (d 0 + d (Fin.last (M + 1))) -
          (a 0 * d 0 + a (Fin.last (M + 1)) * d (Fin.last (M + 1))) := by ring
    rw [hcomb, hs1, hs2]
    have hsum_eq :
        -(a (Fin.last (M + 1)) * ∑ k : Fin M, d k.castSucc.succ) +
          ∑ k : Fin M, a k.castSucc.succ * d k.castSucc.succ =
          ∑ k : Fin M, (a k.castSucc.succ - a (Fin.last (M + 1))) * d k.castSucc.succ := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  have hdlast : d (Fin.last (M + 1)) =
      assembleGrowthFactorVec a (fun k : Fin M ↦ d k.castSucc.succ) (Fin.last (M + 1)) := by
    rw [assembleGrowthFactorVec_last, eq_div_iff hspan]
    have hcomb : d (Fin.last (M + 1)) * (a (Fin.last (M + 1)) - a 0) =
        (a 0 * d 0 + a (Fin.last (M + 1)) * d (Fin.last (M + 1))) -
          a 0 * (d 0 + d (Fin.last (M + 1))) := by ring
    rw [hcomb, hs1, hs2]
    have hsum_eq :
        -(∑ k : Fin M, a k.castSucc.succ * d k.castSucc.succ) +
          a 0 * ∑ k : Fin M, d k.castSucc.succ =
          ∑ k : Fin M, (a 0 - a k.castSucc.succ) * d k.castSucc.succ := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    linarith
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hd0
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · rw [assembleGrowthFactorVec_interior]
    · exact hdlast

/-! ### Section 2: Single-Tip Interface (`N = 3`) and Symmetric Reduction -/

/-- General single-tip (`N = 3`) endpoint formulas: with `a₀ < a₁ < a₂` and `d₁ = -1`, the moment
sum rules force `d₀ = (a₂ - a₁) / (a₂ - a₀) > 0`, `d₂ = (a₁ - a₀) / (a₂ - a₀) > 0`, and
`d₀ + d₂ = 1`. -/
theorem singleTipGeneralEndpointFactors {a d : Fin 3 → ℝ}
    (ha01 : a 0 < a 1) (ha12 : a 1 < a 2) (hd1 : d 1 = -1)
    (hsum : SatisfiesLinearMomentSumRules a d) :
    d 0 = (a 2 - a 1) / (a 2 - a 0) ∧
      d 2 = (a 1 - a 0) / (a 2 - a 0) ∧
      0 < d 0 ∧ 0 < d 2 ∧ d 0 + d 2 = 1 := by
  rw [satisfiesLinearMomentSumRules_iff, Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have hspan : a 2 - a 0 ≠ 0 := by linarith
  have hd0 : d 0 = (a 2 - a 1) / (a 2 - a 0) := by
    rw [eq_div_iff hspan]
    linear_combination -(a 2 - a 1) * hd1 + a 2 * hsum.1 - hsum.2
  have hd2 : d 2 = (a 1 - a 0) / (a 2 - a 0) := by
    rw [eq_div_iff hspan]
    linear_combination -(a 1 - a 0) * hd1 - a 0 * hsum.1 + hsum.2
  refine ⟨hd0, hd2, ?_, ?_, ?_⟩
  · rw [hd0]; exact div_pos (by linarith) (by linarith)
  · rw [hd2]; exact div_pos (by linarith) (by linarith)
  · rw [hd0, hd2]; field_simp [hspan]; ring

/-- Symmetric single-tip data `a = ![-a₀, 0, a₀]`, `d = ![1 / 2, -1, 1 / 2]` satisfies
`SatisfiesLinearMomentSumRules`. -/
theorem symmetricSingleTip_sumRules (a₀ : ℝ) :
    SatisfiesLinearMomentSumRules ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] := by
  rw [satisfiesLinearMomentSumRules_iff, Fin.sum_univ_three, Fin.sum_univ_three]
  simp
  ring

/-- Transformed growth factors for the symmetric single-tip configuration `a = ![-a₀, 0, a₀]`,
`d = ![1 / 2, -1, 1 / 2]` with `0 < a₀ < 1`:
`d̃ = ![d̃₀ / 2, -d̃₀, d̃₀ / 2]` where `d̃₀ = (π a₀ / 2) / sin(π a₀ / 2) > 0`. -/
theorem symmetricSingleTip_transformedGrowthFactors {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ < 1) :
    let dTilde := symmetricSingleTipGrowthFactorActual a₀
    0 < dTilde ∧
      transformedGrowthFactorVec ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] =
        ![dTilde / 2, -dTilde, dTilde / 2] := by
  intro dTilde
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (π / 2 * a₀) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsin_ne : Real.sin (π / 2 * a₀) ≠ 0 := ne_of_gt hsin_pos
  have hd_pos : 0 < dTilde := by
    dsimp [dTilde]
    rw [symmetricSingleTipGrowthFactorActual_apply]
    exact div_pos (by positivity) hsin_pos
  have hC0 : channelVertexHeightCoeff ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 0 = 0 :=
    channelVertexHeightCoeff_zero _ _
  have hC2 : channelVertexHeightCoeff ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 2 = 0 :=
    channelVertexHeightCoeff_last (symmetricSingleTip_sumRules a₀)
  have hC1 : channelVertexHeightCoeff ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 1 = π * a₀ / 4 := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    simp
    ring
  have haT0 : transformedDrivingPoint (![-a₀, 0, a₀] 0) = -Real.sin (π / 2 * a₀) := by
    simp [transformedDrivingPoint_apply, Real.sin_neg]
  have haT1 : transformedDrivingPoint (![-a₀, 0, a₀] 1) = 0 := by
    simp [transformedDrivingPoint_apply]
  have haT2 : transformedDrivingPoint (![-a₀, 0, a₀] 2) = Real.sin (π / 2 * a₀) := by
    simp [transformedDrivingPoint_apply]
  refine ⟨hd_pos, ?_⟩
  have hvec0 : transformedGrowthFactorVec ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 0 = dTilde / 2 := by
    rw [transformedGrowthFactorVec_apply]
    have hlt : (0 : Fin 3).val + 1 < 1 + 2 := by decide
    have hnot0 : ¬ (0 < (0 : Fin 3).val) := by decide
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_right_of_eq_false (eq_false hnot0), add_zero]
    have h1 : (⟨(0 : Fin 3).val + 1, hlt⟩ : Fin 3) = 1 := rfl
    rw [h1, hC1, hC0, haT1, haT0]
    dsimp [dTilde]
    rw [symmetricSingleTipGrowthFactorActual_apply]
    field_simp [hsin_ne]
    ring
  have hvec1 : transformedGrowthFactorVec ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 1 = -dTilde := by
    rw [transformedGrowthFactorVec_apply]
    have hlt1 : (1 : Fin 3).val + 1 < 1 + 2 := by decide
    have hlt0 : 0 < (1 : Fin 3).val := by decide
    rw [dite_eq_left_of_eq_true (eq_true hlt1), dite_eq_left_of_eq_true (eq_true hlt0)]
    have h2 : (⟨(1 : Fin 3).val + 1, hlt1⟩ : Fin 3) = 2 := rfl
    have h0 : (⟨(1 : Fin 3).val - 1, Nat.lt_trans (Nat.pred_lt (Nat.ne_of_gt hlt0))
        (1 : Fin 3).isLt⟩ : Fin 3) = 0 := rfl
    rw [h2, h0, hC2, hC1, hC0, haT2, haT1, haT0]
    dsimp [dTilde]
    rw [symmetricSingleTipGrowthFactorActual_apply]
    field_simp [hsin_ne]
    ring
  have hvec2 : transformedGrowthFactorVec ![-a₀, 0, a₀] ![1 / 2, -1, 1 / 2] 2 = dTilde / 2 := by
    rw [transformedGrowthFactorVec_apply]
    simp only [Fin.val_two, Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte, Nat.ofNat_pos,
      zero_add]
    rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, hC1, hC2, haT2, haT1]
    dsimp [dTilde]
    rw [symmetricSingleTipGrowthFactorActual_apply]
    field_simp [hsin_ne]
    ring
  ext i
  fin_cases i
  · exact hvec0
  · exact hvec1
  · exact hvec2

/-- Specializing `interfaceLoewnerField` to the symmetric single-tip configuration
`ã = ![-ã₀, 0, ã₀]`, `d̃ = ![d̃₀ / 2, -d̃₀, d̃₀ / 2]` yields `symmetricSingleTipLoewnerField`. -/
theorem symmetricSingleTip_loewnerField_eq (aTilde dTilde : ℝ) (w : ℂ) :
    interfaceLoewnerField ![-aTilde, 0, aTilde] ![dTilde / 2, -dTilde, dTilde / 2] w =
      symmetricSingleTipLoewnerField dTilde aTilde w := by
  let a : Fin 3 → ℝ := ![-aTilde, 0, aTilde]
  let d : Fin 3 → ℝ := ![dTilde / 2, -dTilde, dTilde / 2]
  have ha0 : a 0 = -aTilde := rfl
  have ha1 : a 1 = 0 := rfl
  have ha2 : a 2 = aTilde := rfl
  have hd0 : d 0 = dTilde / 2 := rfl
  have hd1 : d 1 = -dTilde := rfl
  have hd2 : d 2 = dTilde / 2 := rfl
  change interfaceLoewnerField a d w = symmetricSingleTipLoewnerField dTilde aTilde w
  rw [interfaceLoewnerField_apply, symmetricSingleTipLoewnerField_apply, Fin.sum_univ_three,
    ha0, ha1, ha2, hd0, hd1, hd2]
  have hA0 : interfaceCoeffA (-aTilde) = symmetricInterfaceCoeffA aTilde / 2 := by
    rw [interfaceCoeffA_apply, symmetricInterfaceCoeffA_apply,
      show 1 + -aTilde = 1 - aTilde by ring, show 1 - -aTilde = 1 + aTilde by ring]
    ring
  have hA1 : interfaceCoeffA 0 = 0 := by simp [interfaceCoeffA_apply]
  have hA2 : interfaceCoeffA aTilde = symmetricInterfaceCoeffA aTilde / 2 := by
    rw [interfaceCoeffA_apply, symmetricInterfaceCoeffA_apply]
  have hB0 : interfaceCoeffB (-aTilde) = -((1 + aTilde) * Real.log (1 + aTilde) -
      (1 - aTilde) * Real.log (1 - aTilde)) / 2 := by
    rw [interfaceCoeffB_apply,
      show 1 + -aTilde = 1 - aTilde by ring, show 1 - -aTilde = 1 + aTilde by ring]
    ring
  have hB1 : interfaceCoeffB 0 = 0 := by simp [interfaceCoeffB_apply]
  have hB2 : interfaceCoeffB aTilde = ((1 + aTilde) * Real.log (1 + aTilde) -
      (1 - aTilde) * Real.log (1 - aTilde)) / 2 := by
    rw [interfaceCoeffB_apply]
  rw [hA0, hA1, hA2, hB0, hB1, hB2]
  simp only [ofReal_neg, ofReal_zero, ofReal_div, ofReal_add, ofReal_sub, ofReal_mul, ofReal_ofNat,
    sub_neg_eq_add, sub_zero, add_zero]
  ring

/-- Specializing `interfaceDrivingField` to the symmetric single-tip configuration: the centerline
tip velocity (`i = 1`) vanishes, the right endpoint (`i = 2`) moves with velocity
`symmetricSingleTipDrivingField dTilde aTilde`, and the left endpoint (`i = 0`) moves with opposite
velocity `-symmetricSingleTipDrivingField dTilde aTilde`. -/
theorem symmetricSingleTip_drivingField_endpoints {aTilde : ℝ} (ha0 : 0 < aTilde) (dTilde : ℝ) :
    interfaceDrivingField ![-aTilde, 0, aTilde] ![dTilde / 2, -dTilde, dTilde / 2] 0 =
      -symmetricSingleTipDrivingField dTilde aTilde ∧
    interfaceDrivingField ![-aTilde, 0, aTilde] ![dTilde / 2, -dTilde, dTilde / 2] 1 = 0 ∧
    interfaceDrivingField ![-aTilde, 0, aTilde] ![dTilde / 2, -dTilde, dTilde / 2] 2 =
      symmetricSingleTipDrivingField dTilde aTilde := by
  let a : Fin 3 → ℝ := ![-aTilde, 0, aTilde]
  let d : Fin 3 → ℝ := ![dTilde / 2, -dTilde, dTilde / 2]
  have ha0' : a 0 = -aTilde := rfl
  have ha1' : a 1 = 0 := rfl
  have ha2' : a 2 = aTilde := rfl
  have hd0' : d 0 = dTilde / 2 := rfl
  have hd1' : d 1 = -dTilde := rfl
  have hd2' : d 2 = dTilde / 2 := rfl
  have ha_ne : aTilde ≠ 0 := ne_of_gt ha0
  have hlog_double : Real.log (2 * aTilde) = Real.log 2 + Real.log aTilde :=
    Real.log_mul two_ne_zero ha_ne
  have hA0 : interfaceCoeffA (-aTilde) = symmetricInterfaceCoeffA aTilde / 2 := by
    rw [interfaceCoeffA_apply, symmetricInterfaceCoeffA_apply,
      show 1 + -aTilde = 1 - aTilde by ring, show 1 - -aTilde = 1 + aTilde by ring]
    ring
  have hA1 : interfaceCoeffA 0 = 0 := by simp [interfaceCoeffA_apply]
  have hA2 : interfaceCoeffA aTilde = symmetricInterfaceCoeffA aTilde / 2 := by
    rw [interfaceCoeffA_apply, symmetricInterfaceCoeffA_apply]
  have hB0 : interfaceCoeffB (-aTilde) = -interfaceCoeffB aTilde := by
    rw [interfaceCoeffB_apply, interfaceCoeffB_apply,
      show 1 + -aTilde = 1 - aTilde by ring, show 1 - -aTilde = 1 + aTilde by ring]
    ring
  have hB1 : interfaceCoeffB 0 = 0 := by simp [interfaceCoeffB_apply]
  refine ⟨?_, ?_, ?_⟩
  · change interfaceDrivingField a d 0 = -symmetricSingleTipDrivingField dTilde aTilde
    rw [interfaceDrivingField_apply, symmetricSingleTipDrivingField_apply, Fin.sum_univ_three,
      ha0', ha1', ha2', hd0', hd1', hd2', hA0, hA1, hA2, hB0, hB1]
    rw [sub_self, abs_zero, Real.log_zero, mul_zero, sub_zero, abs_neg, abs_of_pos ha0,
      show -aTilde - aTilde = -(2 * aTilde) by ring, abs_neg, abs_of_pos (mul_pos two_pos ha0),
      hlog_double]
    ring
  · change interfaceDrivingField a d 1 = 0
    rw [interfaceDrivingField_apply, Fin.sum_univ_three,
      ha0', ha1', ha2', hd0', hd1', hd2', hA0, hA1, hA2, hB0, hB1]
    rw [zero_sub, sub_self, abs_zero, Real.log_zero, mul_zero, abs_neg,
      show (0 : ℝ) - aTilde = -aTilde by ring, abs_neg, abs_of_pos ha0]
    ring
  · change interfaceDrivingField a d 2 = symmetricSingleTipDrivingField dTilde aTilde
    rw [interfaceDrivingField_apply, symmetricSingleTipDrivingField_apply, Fin.sum_univ_three,
      ha0', ha1', ha2', hd0', hd1', hd2', hA0, hA1, hA2, hB0, hB1]
    rw [sub_neg_eq_add, sub_zero, sub_self, abs_zero, Real.log_zero, mul_zero,
      show aTilde + aTilde = 2 * aTilde by ring, abs_of_pos (mul_pos two_pos ha0),
      abs_of_pos ha0, hlog_double]
    ring

/-- Strict bounds `0 < A_s(ã) < 2 ln 2` on `(-1, 1) \ {0}` (in particular on `(0, 1)`), proving
that `2 ln 2 - A_s(ã) > 0` throughout the open channel. -/
theorem symmetricInterfaceCoeffA_bounds {aTilde : ℝ} (ha0 : 0 < aTilde) (ha1 : aTilde < 1) :
    0 < symmetricInterfaceCoeffA aTilde ∧ symmetricInterfaceCoeffA aTilde < 2 * Real.log 2 := by
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt symmetricInterfaceCoeffA (Real.log (1 + x) - Real.log (1 - x)) x := by
    intro x hx
    have hp : 1 + x ≠ 0 := by linarith [hx.1]
    have hm : 1 - x ≠ 0 := by linarith [hx.2]
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add 1
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
      hadd.mul (hadd.log hp)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * (-1 / (1 - x))) x :=
      hsub.mul (hsub.log hm)
    have hfn : symmetricInterfaceCoeffA =
        fun t : ℝ ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := by
      ext t
      exact symmetricInterfaceCoeffA_apply t
    rw [hfn]
    convert hd1.add hd2 using 1
    field_simp [hp, hm]
    ring
  have hcont : ContinuousOn symmetricInterfaceCoeffA (Icc (0 : ℝ) 1) := by
    have hfn : symmetricInterfaceCoeffA =
        fun t : ℝ ↦ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) := by
      ext t
      exact symmetricInterfaceCoeffA_apply t
    rw [hfn]
    have hc1 : Continuous (fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) :=
      Real.continuous_mul_log.comp (continuous_const.add continuous_id)
    have hc2 : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    exact (hc1.add hc2).continuousOn
  have hmono : StrictMonoOn symmetricInterfaceCoeffA (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have hlt : 1 - x < 1 + x := by linarith [hx.1]
    exact sub_pos.mpr (Real.log_lt_log (by linarith [hx.2]) hlt)
  have h0 : symmetricInterfaceCoeffA 0 = 0 := by
    simp [symmetricInterfaceCoeffA_apply]
  have h1 : symmetricInterfaceCoeffA 1 = 2 * Real.log 2 := by
    rw [symmetricInterfaceCoeffA_apply, sub_self, Real.log_zero, mul_zero, add_zero,
      one_add_one_eq_two]
  refine ⟨?_, ?_⟩
  · rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨le_of_lt ha0, le_of_lt ha1⟩ ha0
  · rw [← h1]
    exact hmono ⟨le_of_lt ha0, le_of_lt ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1

/-- For any positive growth rate `d̃ > 0` and endpoint position `ã ∈ (0, 1)`, the symmetric
single-tip interface expands strictly monotonically (`ã' > 0`) toward the channel walls. -/
theorem symmetricSingleTipDrivingField_pos {aTilde dTilde : ℝ} (hd : 0 < dTilde)
    (ha0 : 0 < aTilde) (ha1 : aTilde < 1) :
    0 < symmetricSingleTipDrivingField dTilde aTilde := by
  have hb := symmetricInterfaceCoeffA_bounds ha0 ha1
  rw [symmetricSingleTipDrivingField_apply]
  exact mul_pos (mul_pos (half_pos hd) (sub_pos.mpr hb.2)) ha0

/-- Exact trigonometric identity `(π / 2) tan((π / 2) a) = (π / 2) ã / √(1 - ã²)` for the printed
expression in Eq. (46) (`preprint_pre.tex:452-454`) when `a ∈ (-1, 1)`. -/
theorem symmetricSingleTipGrowthFactorPrinted_eq_sqrt {a₀ : ℝ} (ha0 : -1 < a₀) (ha1 : a₀ < 1) :
    symmetricSingleTipGrowthFactorPrinted a₀ =
      π / 2 * transformedDrivingPoint a₀ / Real.sqrt (1 - transformedDrivingPoint a₀ ^ 2) := by
  have hpi := Real.pi_pos
  have hcos_pos : 0 < Real.cos (π / 2 * a₀) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith
  have hsqrt : Real.sqrt (1 - transformedDrivingPoint a₀ ^ 2) = Real.cos (π / 2 * a₀) := by
    rw [transformedDrivingPoint_apply, ← Real.cos_sq', Real.sqrt_sq (le_of_lt hcos_pos)]
  rw [symmetricSingleTipGrowthFactorPrinted_apply, hsqrt, transformedDrivingPoint_apply,
    Real.tan_eq_sin_div_cos]
  ring

/-- Counterexample showing that Eq. (45) (`symmetricSingleTipDrivingFieldPrinted`) omits the factor
`1 / 2` present in Eq. (38) and `symmetricSingleTipDrivingField`. -/
theorem errata_eq_ast_counterexample :
    symmetricSingleTipDrivingFieldPrinted 1 (1 / 2) ≠
      symmetricSingleTipDrivingField 1 (1 / 2) ∧
    symmetricSingleTipDrivingFieldPrinted 1 (1 / 2) ≠
      interfaceDrivingField ![-(1 / 2), 0, 1 / 2] ![1 / 2, -1, 1 / 2] 2 := by
  have hactual := (symmetricSingleTip_drivingField_endpoints (by norm_num : (0 : ℝ) < 1 / 2) 1).2.2
  have hb := symmetricInterfaceCoeffA_bounds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [symmetricSingleTipDrivingFieldPrinted_apply, symmetricSingleTipDrivingField_apply]
    intro hEq
    linarith [hb.2]
  · rw [hactual, symmetricSingleTipDrivingFieldPrinted_apply, symmetricSingleTipDrivingField_apply]
    intro hEq
    linarith [hb.2]

/-- Counterexample at `a = 1 / 2` showing that the printed formula `(π / 2) tan(π a / 2)` in
Eq. (46) (`preprint_pre.tex:452-454`) disagrees with the actual transformed growth factor
`|d̃₂| = (π a / 2) / sin(π a / 2)` produced by Eqs. (39) and (40). -/
theorem errata_symmetric_growth_factor_counterexample :
    symmetricSingleTipGrowthFactorPrinted (1 / 2) ≠
      symmetricSingleTipGrowthFactorActual (1 / 2) ∧
    symmetricSingleTipGrowthFactorPrinted (1 / 2) ≠
      -transformedGrowthFactorVec ![-(1 / 2), 0, 1 / 2] ![1 / 2, -1, 1 / 2] 1 := by
  have htf := (symmetricSingleTip_transformedGrowthFactors
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2
  have hvec1 : transformedGrowthFactorVec ![-(1 / 2), 0, 1 / 2] ![1 / 2, -1, 1 / 2] 1 =
      -symmetricSingleTipGrowthFactorActual (1 / 2) := by
    have := congrFun htf 1
    simpa using this
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have harg : π / 2 * (1 / 2 : ℝ) = π / 4 := by ring
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [symmetricSingleTipGrowthFactorPrinted_apply,
      symmetricSingleTipGrowthFactorActual_apply, harg, Real.tan_pi_div_four, Real.sin_pi_div_four]
    intro hEq
    field_simp [hpi, hsqrt_ne] at hEq
    nlinarith
  · rw [hvec1, neg_neg, symmetricSingleTipGrowthFactorPrinted_apply,
      symmetricSingleTipGrowthFactorActual_apply, harg, Real.tan_pi_div_four, Real.sin_pi_div_four]
    intro hEq
    field_simp [hpi, hsqrt_ne] at hEq
    nlinarith

/-! ### Section 3: Multiple Tips (`N = 5`) Symmetric Configuration -/

/-- Symmetric two-tip, one-trough data `a = ![-a₁, -a₂, 0, a₂, a₁]`,
`d = ![dEnd, dTip, dTrough, dTip, dEnd]` satisfies `SatisfiesLinearMomentSumRules` whenever
`2 * dEnd + 2 * dTip + dTrough = 0`. -/
theorem symmetricTwoTip_sumRules (a₁ a₂ dEnd dTip dTrough : ℝ)
    (hbal : 2 * dEnd + 2 * dTip + dTrough = 0) :
    SatisfiesLinearMomentSumRules ![-a₁, -a₂, 0, a₂, a₁] ![dEnd, dTip, dTrough, dTip, dEnd] := by
  rw [satisfiesLinearMomentSumRules_iff, Fin.sum_univ_five, Fin.sum_univ_five]
  simp
  linarith

/-- Transformed growth factors `d̃` of the symmetric two-tip configuration preserve reflection
symmetry `d̃ 4 = d̃ 0` and `d̃ 3 = d̃ 1`. -/
theorem symmetricTwoTip_transformedGrowthFactors_symm {a₁ a₂ dEnd dTip dTrough : ℝ}
    (ha2 : 0 < a₂) (ha12 : a₂ < a₁) (ha1 : a₁ < 1)
    (hbal : 2 * dEnd + 2 * dTip + dTrough = 0) :
    let a : Fin 5 → ℝ := ![-a₁, -a₂, 0, a₂, a₁]
    let d : Fin 5 → ℝ := ![dEnd, dTip, dTrough, dTip, dEnd]
    let dTilde := transformedGrowthFactorVec a d
    dTilde 4 = dTilde 0 ∧ dTilde 3 = dTilde 1 := by
  intro a d dTilde
  have hpi := Real.pi_pos
  have haT_mono := strictMono_transformedDrivingPoint_comp (a := a)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [a] <;> linarith)
    (by
      intro i
      fin_cases i <;> simp [a] <;> constructor <;> linarith)
  have hC0 : channelVertexHeightCoeff a d 0 = 0 := channelVertexHeightCoeff_zero a d
  have hC4 : channelVertexHeightCoeff a d 4 = 0 :=
    channelVertexHeightCoeff_last (symmetricTwoTip_sumRules a₁ a₂ dEnd dTip dTrough hbal)
  have hC1 : channelVertexHeightCoeff a d 1 =
      π / 2 * Real.cos (π / 2 * a₂) * (dEnd * (a₁ - a₂)) := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (1 : Fin 5)) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    have ha0 : a 0 = -a₁ := rfl
    have ha1 : a 1 = -a₂ := rfl
    have hd0 : d 0 = dEnd := rfl
    rw [ha0, ha1, hd0, show π / 2 * -a₂ = -(π / 2 * a₂) by ring, Real.cos_neg]
    ring
  have hC2 : channelVertexHeightCoeff a d 2 =
      π / 2 * (dEnd * a₁ + dTip * a₂) := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (2 : Fin 5)) = {0, 1} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    have ha0 : a 0 = -a₁ := rfl
    have ha1 : a 1 = -a₂ := rfl
    have ha2' : a 2 = 0 := rfl
    have hd0 : d 0 = dEnd := rfl
    have hd1 : d 1 = dTip := rfl
    rw [ha0, ha1, ha2', hd0, hd1, mul_zero, Real.cos_zero]
    ring
  have hC3 : channelVertexHeightCoeff a d 3 =
      π / 2 * Real.cos (π / 2 * a₂) * (dEnd * (a₁ - a₂)) := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (3 : Fin 5)) = {0, 1, 2} := by decide
    have hsum3 : ∑ k ∈ ({0, 1, 2} : Finset (Fin 5)), d k * (a 3 - a k) =
        d 0 * (a 3 - a 0) + d 1 * (a 3 - a 1) + d 2 * (a 3 - a 2) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hf, hsum3]
    have ha0 : a 0 = -a₁ := rfl
    have ha1 : a 1 = -a₂ := rfl
    have ha2' : a 2 = 0 := rfl
    have ha3' : a 3 = a₂ := rfl
    have hd0 : d 0 = dEnd := rfl
    have hd1 : d 1 = dTip := rfl
    have hd2' : d 2 = dTrough := rfl
    rw [ha0, ha1, ha2', ha3', hd0, hd1, hd2']
    linear_combination (π / 2 * Real.cos (π / 2 * a₂) * a₂) * hbal
  have haT_symm4 : transformedDrivingPoint (a 4) = -transformedDrivingPoint (a 0) := by
    have ha0 : a 0 = -a₁ := rfl
    have ha4 : a 4 = a₁ := rfl
    rw [ha0, ha4, transformedDrivingPoint_apply, transformedDrivingPoint_apply,
      show π / 2 * -a₁ = -(π / 2 * a₁) by ring, Real.sin_neg, neg_neg]
  have haT_symm3 : transformedDrivingPoint (a 3) = -transformedDrivingPoint (a 1) := by
    have ha1 : a 1 = -a₂ := rfl
    have ha3 : a 3 = a₂ := rfl
    rw [ha1, ha3, transformedDrivingPoint_apply, transformedDrivingPoint_apply,
      show π / 2 * -a₂ = -(π / 2 * a₂) by ring, Real.sin_neg, neg_neg]
  have haT_zero : transformedDrivingPoint (a 2) = 0 := by
    have ha2' : a 2 = 0 := rfl
    rw [ha2', transformedDrivingPoint_apply, mul_zero, Real.sin_zero]
  have hd0 : dTilde 0 =
      (channelVertexHeightCoeff a d 1 - channelVertexHeightCoeff a d 0) /
        (transformedDrivingPoint (a 1) - transformedDrivingPoint (a 0)) := by
    dsimp [dTilde]
    rw [transformedGrowthFactorVec_apply]
    norm_num
  have hd4 : dTilde 4 =
      (channelVertexHeightCoeff a d 3 - channelVertexHeightCoeff a d 4) /
        (transformedDrivingPoint (a 4) - transformedDrivingPoint (a 3)) := by
    dsimp [dTilde]
    rw [transformedGrowthFactorVec_apply]
    norm_num
  have hd1 : dTilde 1 =
      (channelVertexHeightCoeff a d 2 - channelVertexHeightCoeff a d 1) /
        (transformedDrivingPoint (a 2) - transformedDrivingPoint (a 1)) +
      (channelVertexHeightCoeff a d 0 - channelVertexHeightCoeff a d 1) /
        (transformedDrivingPoint (a 1) - transformedDrivingPoint (a 0)) := by
    dsimp [dTilde]
    rw [transformedGrowthFactorVec_apply]
    norm_num
  have hd3 : dTilde 3 =
      (channelVertexHeightCoeff a d 4 - channelVertexHeightCoeff a d 3) /
        (transformedDrivingPoint (a 4) - transformedDrivingPoint (a 3)) +
      (channelVertexHeightCoeff a d 2 - channelVertexHeightCoeff a d 3) /
        (transformedDrivingPoint (a 3) - transformedDrivingPoint (a 2)) := by
    dsimp [dTilde]
    rw [transformedGrowthFactorVec_apply]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hd4, hd0, hC3, hC1, hC4, hC0, haT_symm4, haT_symm3]
    ring
  · rw [hd3, hd1, hC4, hC3, hC2, hC1, hC0, haT_symm4, haT_symm3, haT_zero]
    ring

/-- General odd reflection symmetry of `interfaceDrivingField`: if `a` is antisymmetric
(`a (rev i) = -a i`) and `d` is symmetric (`d (rev i) = d i`), then `interfaceDrivingField a d`
satisfies `v (rev i) = -v i`. -/
theorem interfaceDrivingField_neg_rev {N : ℕ} (a d : Fin N → ℝ)
    (ha : ∀ j : Fin N, a j.rev = -a j) (hd : ∀ j : Fin N, d j.rev = d j) (i : Fin N) :
    interfaceDrivingField a d i.rev = -interfaceDrivingField a d i := by
  have hA_even : ∀ x : ℝ, interfaceCoeffA (-x) = interfaceCoeffA x := fun x ↦ by
    simp only [interfaceCoeffA_apply, sub_neg_eq_add, show 1 + -x = 1 - x by ring]
    ring
  have hB_odd : ∀ x : ℝ, interfaceCoeffB (-x) = -interfaceCoeffB x := fun x ↦ by
    simp only [interfaceCoeffB_apply, sub_neg_eq_add, show 1 + -x = 1 - x by ring]
    ring
  rw [interfaceDrivingField_apply, interfaceDrivingField_apply]
  change ∑ j : Fin N, d j *
        ((a i.rev - a j) * Real.log |a i.rev - a j| - interfaceCoeffA (a j) * a i.rev +
          interfaceCoeffB (a j)) =
      -∑ j : Fin N, d j *
        ((a i - a j) * Real.log |a i - a j| - interfaceCoeffA (a j) * a i +
          interfaceCoeffB (a j))
  have hsum : ∑ j : Fin N, d j *
        ((a i.rev - a j) * Real.log |a i.rev - a j| - interfaceCoeffA (a j) * a i.rev +
          interfaceCoeffB (a j)) =
      ∑ j : Fin N, d j.rev *
        ((a i.rev - a j.rev) * Real.log |a i.rev - a j.rev| -
          interfaceCoeffA (a j.rev) * a i.rev + interfaceCoeffB (a j.rev)) :=
    (Equiv.sum_comp (Fin.revPerm (n := N)) fun j ↦ d j *
      ((a i.rev - a j) * Real.log |a i.rev - a j| - interfaceCoeffA (a j) * a i.rev +
        interfaceCoeffB (a j))).symm
  rw [hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hd j, ha i, ha j, hA_even, hB_odd, show -a i - -a j = -(a i - a j) by ring, abs_neg]
  ring

/-- Odd reflection symmetry of the generalized driving vector field for a symmetric two-tip
(`N = 5`) profile `ã = ![-ã₁, -ã₂, 0, ã₂, ã₁]`, `d̃ = ![d̃₀, d̃₁, d̃₂, d̃₁, d̃₀]`: the central
trough velocity vanishes (`v 2 = 0`), while `v 4 = -v 0` and `v 3 = -v 1`. -/
theorem symmetricTwoTip_drivingField_symm (aT1 aT2 dT0 dT1 dT2 : ℝ) :
    let aTilde : Fin 5 → ℝ := ![-aT1, -aT2, 0, aT2, aT1]
    let dTilde : Fin 5 → ℝ := ![dT0, dT1, dT2, dT1, dT0]
    interfaceDrivingField aTilde dTilde 2 = 0 ∧
      interfaceDrivingField aTilde dTilde 4 = -interfaceDrivingField aTilde dTilde 0 ∧
      interfaceDrivingField aTilde dTilde 3 = -interfaceDrivingField aTilde dTilde 1 := by
  intro aTilde dTilde
  have ha : ∀ j : Fin 5, aTilde j.rev = -aTilde j := by
    intro j
    fin_cases j <;> simp [aTilde, Fin.rev]
  have hd : ∀ j : Fin 5, dTilde j.rev = dTilde j := by
    intro j
    fin_cases j <;> simp [dTilde, Fin.rev]
  have h2 : interfaceDrivingField aTilde dTilde 2 =
      -interfaceDrivingField aTilde dTilde 2 := by
    simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 2
  refine ⟨by linarith, ?_, ?_⟩
  · simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 0
  · simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 1

/-! ### Section 4: Multiple Interfaces (`n = 2`, `N = 6`) Decoupling and Symmetry -/

/-- If a prefix of vertices `{k | k ≤ r}` satisfies its own linear moment sum rules
`∑ k ≤ r, d_k = 0` and `∑ k ≤ r, a_k d_k = 0`, then `channelVertexHeightCoeff a d r = 0`. -/
theorem channelVertexHeightCoeff_prefix_zero {N : ℕ} {a d : Fin N → ℝ} (r : Fin N)
    (h1 : ∑ k ∈ Finset.univ.filter (· ≤ r), d k = 0)
    (h2 : ∑ k ∈ Finset.univ.filter (· ≤ r), a k * d k = 0) :
    channelVertexHeightCoeff a d r = 0 := by
  rw [channelVertexHeightCoeff_apply]
  have hall : (∑ k ∈ Finset.univ.filter (· < r), d k * (a r - a k)) =
      ∑ k ∈ Finset.univ.filter (· ≤ r), d k * (a r - a k) := by
    have hle : Finset.univ.filter (· ≤ r) = insert r (Finset.univ.filter (· < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hle, Finset.sum_insert (by simp)]
    ring
  rw [hall]
  have hexp : (∑ k ∈ Finset.univ.filter (· ≤ r), d k * (a r - a k)) =
      a r * (∑ k ∈ Finset.univ.filter (· ≤ r), d k) -
        ∑ k ∈ Finset.univ.filter (· ≤ r), a k * d k := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    refine congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hexp, h1, h2]
  ring

/-- Symmetric two-interface (`n = 2`, `N = 6`) configuration with reflection-symmetric single-tip
interfaces on `[-b₂, -b₀]` and `[b₀, b₂]`: both per-interface and global linear moment sum rules
hold. -/
theorem symmetricTwoInterface_block_sumRules (b₀ b₁ b₂ dOuter dTip dInner : ℝ)
    (h1 : dOuter + dTip + dInner = 0)
    (h2 : b₂ * dOuter + b₁ * dTip + b₀ * dInner = 0) :
    let a : Fin 6 → ℝ := ![-b₂, -b₁, -b₀, b₀, b₁, b₂]
    let d : Fin 6 → ℝ := ![dOuter, dTip, dInner, dInner, dTip, dOuter]
    (∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), d i = 0) ∧
      (∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), a i * d i = 0) ∧
      (∑ i ∈ ({3, 4, 5} : Finset (Fin 6)), d i = 0) ∧
      (∑ i ∈ ({3, 4, 5} : Finset (Fin 6)), a i * d i = 0) ∧
      SatisfiesLinearMomentSumRules a d := by
  intro a d
  have hleft1 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), d i = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [d]
    linarith
  have hleft2 : ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), a i * d i = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [a, d]
    linarith
  have hright1 : ∑ i ∈ ({3, 4, 5} : Finset (Fin 6)), d i = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [d]
    linarith
  have hright2 : ∑ i ∈ ({3, 4, 5} : Finset (Fin 6)), a i * d i = 0 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [a, d]
    linarith
  refine ⟨hleft1, hleft2, hright1, hright2, ?_⟩
  rw [satisfiesLinearMomentSumRules_iff, Fin.sum_univ_six, Fin.sum_univ_six]
  simp [a, d]
  linarith

/-- Transformed growth factors `d̃` of the symmetric two-interface (`N = 6`) configuration satisfy
reflection symmetry `d̃ 5 = d̃ 0`, `d̃ 4 = d̃ 1`, and `d̃ 3 = d̃ 2`. -/
theorem symmetricTwoInterface_transformedGrowthFactors_symm
    (b₀ b₁ b₂ dOuter dTip dInner : ℝ)
    (h1 : dOuter + dTip + dInner = 0)
    (h2 : b₂ * dOuter + b₁ * dTip + b₀ * dInner = 0) :
    let a : Fin 6 → ℝ := ![-b₂, -b₁, -b₀, b₀, b₁, b₂]
    let d : Fin 6 → ℝ := ![dOuter, dTip, dInner, dInner, dTip, dOuter]
    let dTilde := transformedGrowthFactorVec a d
    dTilde 5 = dTilde 0 ∧ dTilde 4 = dTilde 1 ∧ dTilde 3 = dTilde 2 := by
  intro a d dTilde
  have ha0 : a 0 = -b₂ := rfl
  have ha1 : a 1 = -b₁ := rfl
  have ha2 : a 2 = -b₀ := rfl
  have ha3 : a 3 = b₀ := rfl
  have ha4 : a 4 = b₁ := rfl
  have ha5 : a 5 = b₂ := rfl
  have hdv0 : d 0 = dOuter := rfl
  have hdv3 : d 3 = dInner := rfl
  have hb := symmetricTwoInterface_block_sumRules b₀ b₁ b₂ dOuter dTip dInner h1 h2
  have hC0 : channelVertexHeightCoeff a d 0 = 0 := channelVertexHeightCoeff_zero a d
  have hC5 : channelVertexHeightCoeff a d 5 = 0 := channelVertexHeightCoeff_last hb.2.2.2.2
  have hC2 : channelVertexHeightCoeff a d 2 = 0 := by
    apply channelVertexHeightCoeff_prefix_zero 2
    · have hf : Finset.univ.filter (· ≤ (2 : Fin 6)) = {0, 1, 2} := by decide
      rw [hf]; exact hb.1
    · have hf : Finset.univ.filter (· ≤ (2 : Fin 6)) = {0, 1, 2} := by decide
      rw [hf]; exact hb.2.1
  have hC3 : channelVertexHeightCoeff a d 3 = 0 := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (3 : Fin 6)) = {0, 1, 2} := by decide
    have hexp : ∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), d k * (a 3 - a k) =
        a 3 * (∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), d k) -
          ∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), a k * d k := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hf, hexp, hb.1, hb.2.1]
    ring
  have hC1 : channelVertexHeightCoeff a d 1 =
      π / 2 * Real.cos (π / 2 * b₁) * (dOuter * (b₂ - b₁)) := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (1 : Fin 6)) = {0} := by decide
    rw [hf, Finset.sum_singleton, ha0, ha1, hdv0,
      show π / 2 * -b₁ = -(π / 2 * b₁) by ring, Real.cos_neg]
    ring
  have hC4 : channelVertexHeightCoeff a d 4 =
      π / 2 * Real.cos (π / 2 * b₁) * (dOuter * (b₂ - b₁)) := by
    rw [channelVertexHeightCoeff_apply]
    have hf : Finset.univ.filter (· < (4 : Fin 6)) = insert 3 {0, 1, 2} := by decide
    rw [hf, Finset.sum_insert (by decide)]
    have hexp : ∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), d k * (a 4 - a k) =
        a 4 * (∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), d k) -
          ∑ k ∈ ({0, 1, 2} : Finset (Fin 6)), a k * d k := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hexp, hb.1, hb.2.1, ha3, ha4, hdv3]
    linear_combination (π / 2 * Real.cos (π / 2 * b₁)) * (b₁ * h1 - h2)
  have haT5 : transformedDrivingPoint (a 5) = -transformedDrivingPoint (a 0) := by
    rw [ha0, ha5, transformedDrivingPoint_apply, transformedDrivingPoint_apply,
      show π / 2 * -b₂ = -(π / 2 * b₂) by ring, Real.sin_neg, neg_neg]
  have haT4 : transformedDrivingPoint (a 4) = -transformedDrivingPoint (a 1) := by
    rw [ha1, ha4, transformedDrivingPoint_apply, transformedDrivingPoint_apply,
      show π / 2 * -b₁ = -(π / 2 * b₁) by ring, Real.sin_neg, neg_neg]
  have haT3 : transformedDrivingPoint (a 3) = -transformedDrivingPoint (a 2) := by
    rw [ha2, ha3, transformedDrivingPoint_apply, transformedDrivingPoint_apply,
      show π / 2 * -b₀ = -(π / 2 * b₀) by ring, Real.sin_neg, neg_neg]
  have hd0 : dTilde 0 =
      (channelVertexHeightCoeff a d 1 - channelVertexHeightCoeff a d 0) /
        (transformedDrivingPoint (a 1) - transformedDrivingPoint (a 0)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  have hd5 : dTilde 5 =
      (channelVertexHeightCoeff a d 4 - channelVertexHeightCoeff a d 5) /
        (transformedDrivingPoint (a 5) - transformedDrivingPoint (a 4)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  have hd1 : dTilde 1 =
      (channelVertexHeightCoeff a d 2 - channelVertexHeightCoeff a d 1) /
        (transformedDrivingPoint (a 2) - transformedDrivingPoint (a 1)) +
      (channelVertexHeightCoeff a d 0 - channelVertexHeightCoeff a d 1) /
        (transformedDrivingPoint (a 1) - transformedDrivingPoint (a 0)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  have hd4 : dTilde 4 =
      (channelVertexHeightCoeff a d 5 - channelVertexHeightCoeff a d 4) /
        (transformedDrivingPoint (a 5) - transformedDrivingPoint (a 4)) +
      (channelVertexHeightCoeff a d 3 - channelVertexHeightCoeff a d 4) /
        (transformedDrivingPoint (a 4) - transformedDrivingPoint (a 3)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  have hd2 : dTilde 2 =
      (channelVertexHeightCoeff a d 3 - channelVertexHeightCoeff a d 2) /
        (transformedDrivingPoint (a 3) - transformedDrivingPoint (a 2)) +
      (channelVertexHeightCoeff a d 1 - channelVertexHeightCoeff a d 2) /
        (transformedDrivingPoint (a 2) - transformedDrivingPoint (a 1)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  have hd3 : dTilde 3 =
      (channelVertexHeightCoeff a d 4 - channelVertexHeightCoeff a d 3) /
        (transformedDrivingPoint (a 4) - transformedDrivingPoint (a 3)) +
      (channelVertexHeightCoeff a d 2 - channelVertexHeightCoeff a d 3) /
        (transformedDrivingPoint (a 3) - transformedDrivingPoint (a 2)) := by
    dsimp [dTilde]; rw [transformedGrowthFactorVec_apply]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hd5, hd0, hC4, hC1, hC5, hC0, haT5, haT4]; ring
  · rw [hd4, hd1, hC5, hC4, hC3, hC2, hC1, hC0, haT5, haT4, haT3]; ring
  · rw [hd3, hd2, hC4, hC3, hC2, hC1, haT4, haT3]; ring

/-- Odd reflection symmetry of the coupled two-interface (`N = 6`) driving vector field for
`ã = ![-b̃₂, -b̃₁, -b̃₀, b̃₀, b̃₁, b̃₂]`, `d̃ = ![d̃₀, d̃₁, d̃₂, d̃₂, d̃₁, d̃₀]`, guaranteeing that
mirror symmetry between the two growing interfaces is preserved under the Loewner flow. -/
theorem symmetricTwoInterface_drivingField_symm (bT0 bT1 bT2 dT0 dT1 dT2 : ℝ) :
    let aTilde : Fin 6 → ℝ := ![-bT2, -bT1, -bT0, bT0, bT1, bT2]
    let dTilde : Fin 6 → ℝ := ![dT0, dT1, dT2, dT2, dT1, dT0]
    interfaceDrivingField aTilde dTilde 5 = -interfaceDrivingField aTilde dTilde 0 ∧
      interfaceDrivingField aTilde dTilde 4 = -interfaceDrivingField aTilde dTilde 1 ∧
      interfaceDrivingField aTilde dTilde 3 = -interfaceDrivingField aTilde dTilde 2 := by
  intro aTilde dTilde
  have ha : ∀ j : Fin 6, aTilde j.rev = -aTilde j := by
    intro j
    fin_cases j <;> simp [aTilde, Fin.rev]
  have hd : ∀ j : Fin 6, dTilde j.rev = dTilde j := by
    intro j
    fin_cases j <;> simp [dTilde, Fin.rev]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 0
  · simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 1
  · simpa [Fin.rev] using interfaceDrivingField_neg_rev aTilde dTilde ha hd 2

end Papers.arxiv_1107_1915
