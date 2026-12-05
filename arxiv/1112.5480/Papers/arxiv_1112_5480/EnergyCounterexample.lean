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

public import Papers.arxiv_1112_5480.EnergyEstimates

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples to Literal Energy-Difference Formulas (Section 5.2 & Appendix A)

Formal counterexamples on genuine admissible `QCMesh 12` meshes, `IsInteractionPotential`,
`IsAtomisticDisp`, and `IsQCDeform` configurations refuting literal typographical and indexing
omissions in Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations
of a Periodic Chain* (`arXiv:1112.5480v1`, lines 1654, 1659–1673, 1732–1771, 2173–2175,
2237–2238, 2241–2266, 2328–2329, and 2361–2364), under standard Lean axioms.

## Main declarations

* `paperJumpEnergyLa1`, `paperJumpEnergyCont2`, `paperJumpEnergyRa2`.
* `lemma10_paperJump_counterexample`: refutes the literal crossing-bond energy-jump displays.
* `lemma10_signedIndicator_counterexample`: refutes omitting absolute values in lines 1659–1673.
* `lemma10_contOnlyExt_counterexample`: refutes summing `η_E^f` only over `K_c` at line 1654.

## Formalization Notes

* See `README.md` (`## Formalization Notes`, entries 9 and 10) for full line-by-line references
  paired with the repaired sharp theorems in `EnergyEstimates.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 3. Counterexamples to Literal Appendix A & Lemma 10 Formulas -/

/-- Literal `[[\phi]]_{\ell_{La_i}-1}` formula from `APosteriori.tex` lines 1732 and 2237–2238. -/
def paperJumpEnergyLa1 {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) : ℝ :=
  let p := laNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
  2 * ε * (φ ((1 - θ) * yR1 + (1 + θ) * θ * yL) -
    (1 - θ) * φ (2 * yR1) - (1 + θ) * φ (2 * yL))

/-- Literal `[[\phi]]_{\ell_p+1}` formula from `APosteriori.tex` lines 1768–1770 and 2173–2175. -/
def paperJumpEnergyCont2 {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) : ℝ :=
  let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p; let yR := qcElemSlope M y_h (qcNextElem M p)
  (1 / 2) * ε * (2 * φ ((2 - θ) * yR + θ * yL) - θ * φ (2 * yR) - (2 - θ) * φ (2 * yL))

/-- Literal `[[\phi]]_{\ell_{Ra_i}+1}` copy-pasted from `b_0` in `APosteriori.tex` line 2328. -/
def paperJumpEnergyRa2 {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) : ℝ :=
  let p := raNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
  let yL := qcElemSlope M y_h p; let yR := qcElemSlope M y_h (qcNextElem M p)
  ε * (φ ((1 - θ) * yR + θ * yL) - θ * φ yL - (1 - θ) * φ yR)

private lemma isInteractionPotential_arctan (a c : ℝ) (hc : 0 < c) (ha : 0 < a) :
    IsInteractionPotential (fun t ↦ Real.arctan (a * (t - c))) c := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.arctan (a * (t - c)))
      (a / (1 + (a * (x - c)) ^ 2)) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t - c)) a x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul a
    exact hlin.arctan.congr_deriv (by ring)
  have hd2 : ∀ x : ℝ, HasDerivAt (fun t ↦ a / (1 + (a * (t - c)) ^ 2))
      (-(2 * a ^ 3 * (x - c)) / (1 + (a * (x - c)) ^ 2) ^ 2) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * (t - c)) a x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul a
    have hsq : HasDerivAt (fun t ↦ 1 + (a * (t - c)) ^ 2) (2 * a * (a * (x - c))) x := by
      have hm := (hlin.fun_mul hlin).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ sq _)
      exact ((hasDerivAt_const x (1 : ℝ)).add hm).congr_deriv (by ring)
    have hne : 1 + (a * (x - c)) ^ 2 ≠ 0 := by positivity
    exact ((hasDerivAt_const x a).div hsq hne).congr_deriv (by ring)
  have hcd : ContDiff ℝ 3 (fun t ↦ Real.arctan (a * (t - c))) :=
    Real.contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine ⟨hc, hcd.contDiffOn,
    convexOn_of_deriv2_nonneg' (convex_Ioo 0 c)
      (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ ((hd2 x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (hd1 t).deriv)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_),
    concaveOn_of_deriv2_nonpos' (convex_Ioi c)
      (fun x _ ↦ (hd1 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ ((hd2 x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (hd1 t).deriv)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)⟩
  · rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      show deriv (fun t ↦ Real.arctan (a * (t - c))) = fun t ↦ a / (1 + (a * (t - c)) ^ 2) from
        funext fun t ↦ (hd1 t).deriv, (hd2 x).deriv]
    exact div_nonneg (by nlinarith [hx.2, pow_pos ha 3]) (sq_nonneg _)
  · rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      show deriv (fun t ↦ Real.arctan (a * (t - c))) = fun t ↦ a / (1 + (a * (t - c)) ^ 2) from
        funext fun t ↦ (hd1 t).deriv, (hd2 x).deriv]
    simp only [mem_Ioi] at hx
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg ha.le 3)) (by linarith)))
      (sq_nonneg _)

private lemma arctan_strictMono : StrictMono Real.arctan :=
  strictMono_of_deriv_pos fun x ↦ by rw [(Real.hasDerivAt_arctan x).deriv]; positivity

private def nodesE7 : Fin 8 → ℝ :=
  ![0, 5 / 24, 9 / 24, 10 / 24, 12 / 24, 13 / 24, 19 / 24, 1]

private def meshE7 : QCMesh 12 where
  hN := by decide
  K := 7
  hK := by decide
  nodes := nodesE7
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodesE7]
  period_eq := by norm_num [nodesE7]
  δ := 1 / 4
  two_atomSpacing_lt_δ := by norm_num [atomSpacing_def]
  neg_one_lt_nodes_zero := by norm_num [nodesE7]
  neg_δ_lt_nodes_zero := by norm_num [nodesE7]
  nodes_zero_le_zero := by norm_num [nodesE7]
  M := 1
  La := ![⟨2, by decide⟩]
  Ra := ![⟨5, by decide⟩]
  La_lt_Ra := fun i ↦ by fin_cases i; decide
  Ra_lt_La := fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  δ_le_nodes_La := fun i ↦ by fin_cases i; norm_num [nodesE7]
  nodes_Ra_le_one_sub_δ := fun i ↦ by fin_cases i; norm_num [nodesE7]
  atom_subinterval_width := fun i ↦ by fin_cases i; norm_num [nodesE7, atomSpacing_def]
  atom_mem_nodes := fun i ℓ hℓ ↦ by
    fin_cases i; norm_num [nodesE7, atomSpacing_def] at hℓ
    have hlo : (4 : ℤ) < ℓ := by exact_mod_cast (by linarith [hℓ.1] : (4 : ℝ) < (ℓ : ℝ))
    have hhi : ℓ < (7 : ℤ) := by exact_mod_cast (by linarith [hℓ.2] : (ℓ : ℝ) < (7 : ℝ))
    rcases show ℓ = 5 ∨ ℓ = 6 by omega with rfl | rfl
    · exact ⟨⟨3, by decide⟩, by norm_num [nodesE7, atomSpacing_def]⟩
    · exact ⟨⟨4, by decide⟩, by norm_num [nodesE7, atomSpacing_def]⟩
  continuum_elem_len := fun k hk ↦ by
    fin_cases k
    · norm_num [nodesE7, atomSpacing_def]
    · norm_num [nodesE7, atomSpacing_def]
    · exact absurd (by decide : (2 : ℕ) ≤ 2 ∧ 2 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 3 ∧ 3 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 4 ∧ 4 + 1 ≤ 5) (hk 0)
    · norm_num [nodesE7, atomSpacing_def]
    · norm_num [nodesE7, atomSpacing_def]

private def e7K (k : ℕ) (hk : k < 7 := by decide) : Fin meshE7.K := ⟨k, hk⟩
private lemma e7K_val (k : ℕ) (hk : k < 7) : (e7K k hk).val = k := rfl
private def e7M0 : Fin meshE7.M := ⟨0, Nat.zero_lt_one⟩

private lemma sum_fin7_e7K (f : Fin meshE7.K → ℝ) :
    (∑ k : Fin meshE7.K, f k) =
      f (e7K 0) + (f (e7K 1) + (f (e7K 2) + (f (e7K 3) +
        (f (e7K 4) + (f (e7K 5) + f (e7K 6)))))) := by
  have hu7 : (Finset.univ : Finset (Fin meshE7.K)) =
      {e7K 0, e7K 1, e7K 2, e7K 3, e7K 4, e7K 5, e7K 6} := by
    ext j
    have hK : meshE7.K = 7 := rfl
    have hj : j.val < 7 := hK ▸ j.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      e7K_val, true_iff]; omega
  rw [hu7, Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
    Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
    Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
    Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
    Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
    Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]), Finset.sum_singleton]

private lemma meshE7_nodes_at (j : Fin (meshE7.K + 1)) :
    meshE7.nodes j = match j.val with
      | 0 => 0 | 1 => 5 / 24 | 2 => 9 / 24 | 3 => 10 / 24
      | 4 => 12 / 24 | 5 => 13 / 24 | 6 => 19 / 24 | _ => 1 :=
  (show ∀ k : Fin 8, nodesE7 k = match k.val with
    | 0 => 0 | 1 => 5 / 24 | 2 => 9 / 24 | 3 => 10 / 24
    | 4 => 12 / 24 | 5 => 13 / 24 | 6 => 19 / 24 | _ => 1 from fun k ↦ by
    fin_cases k <;> norm_num [nodesE7]) j

private lemma meshE7_atomInteriorAligned : meshE7.AtomInteriorAligned :=
  (QCMesh.atomInteriorAligned_def meshE7).mpr fun i k h1 h2 ↦ by
  fin_cases i; dsimp [meshE7] at h1 h2
  rcases show k.val = 3 ∨ k.val = 4 by omega with hk3 | hk4
  · rw [show k = ⟨3, by decide⟩ from Fin.ext hk3, meshE7_nodes_at]
    exact ⟨5, by norm_num [atomSpacing_def]⟩
  · rw [show k = ⟨4, by decide⟩ from Fin.ext hk4, meshE7_nodes_at]
    exact ⟨6, by norm_num [atomSpacing_def]⟩

private lemma meshE7_nextNode (j : Fin meshE7.K) :
    qcNextNode meshE7 j = match j.val with
      | 0 => 9 / 24 | 1 => 10 / 24 | 2 => 12 / 24 | 3 => 13 / 24
      | 4 => 19 / 24 | 5 => 1 | _ => 5 / 24 + 1 := by
  rw [qcNextNode_def]
  fin_cases j <;>
  · first | rw [dite_eq_left (by decide)] | rw [dite_eq_right (by decide)]
    rw [meshE7_nodes_at]; norm_num

private lemma meshE7_isContinuumElem (p : Fin meshE7.K) :
    meshE7.isContinuumElem p ↔ p.val = 0 ∨ p.val = 1 ∨ p.val = 5 ∨ p.val = 6 := by
  rw [QCMesh.isContinuumElem_def, QCMesh.isAtomElem_def]
  have hp : p.val < 7 := p.isLt
  simp only [not_exists, not_and]; constructor
  · intro h; have h0 := h e7M0; dsimp [meshE7, e7M0] at h0; omega
  · intro h i; fin_cases i; dsimp [meshE7]; omega

private lemma meshE7_activeNodes :
    activeNodes meshE7 = {e7K 0, e7K 1, e7K 4, e7K 5, e7K 6} := by
  ext p
  simp only [mem_activeNodes_iff, isActiveNode_def, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff, e7K_val, qcNextElem_def]
  rw [meshE7_isContinuumElem p]
  have hp : p.val < 7 := p.isLt
  by_cases hlt : p.val + 1 < meshE7.K
  · rw [dite_eq_left hlt, meshE7_isContinuumElem ⟨p.val + 1, hlt⟩]; dsimp; omega
  · have hnot : ¬ (p.val + 1 < 7) := hlt
    have h0 : (⟨0, Nat.zero_lt_succ 6⟩ : Fin meshE7.K) = e7K 0 := rfl
    rw [dite_eq_right hlt, h0, meshE7_isContinuumElem (e7K 0), e7K_val]; omega

private def meshE7TestG (x : ℝ) : ℝ :=
  (if periodicWrap 0 1 x = 9 / 24 then (-3 / 2 : ℝ) else 0) +
  (if periodicWrap 0 1 x = 13 / 24 then 1 else 0) + 1 / 96

private lemma meshE7TestG_periodic : Function.Periodic meshE7TestG 1 := fun x ↦ by
  simp only [meshE7TestG, periodic_periodicWrap one_ne_zero x]

private def meshE7Y (x : ℝ) : ℝ := 10 * x + qcInterp meshE7 meshE7TestG x

private lemma isQCDeform_meshE7_ex :
    IsQCDeform meshE7 10 meshE7Y ∧
      (∀ k : Fin meshE7.K, qcElemSlope meshE7 meshE7Y k = match k.val with
        | 0 => 10 | 1 => 1 | 2 => 46 | 3 => 10 | 4 => 34 | 5 => 6 | _ => 10) ∧
      (∀ x : ℝ, 0 < qcInterpDeriv meshE7 meshE7Y x) := by
  let u0 : ℝ → ℝ := qcInterp meshE7 meshE7TestG
  have hun : ∀ j : Fin (meshE7.K + 1), u0 (meshE7.nodes j) = meshE7TestG (meshE7.nodes j) :=
    fun j ↦ qcInterp_node_periodic meshE7 meshE7TestG_periodic j
  have hval_g : ∀ j : Fin (meshE7.K + 1), meshE7TestG (meshE7.nodes j) =
      if j.val = 2 then (-3 / 2 : ℝ) + 1 / 96
      else if j.val = 5 then 1 + 1 / 96 else 1 / 96 :=
    (show ∀ k : Fin 8, meshE7TestG (nodesE7 k) =
        if k.val = 2 then (-3 / 2 : ℝ) + 1 / 96
        else if k.val = 5 then 1 + 1 / 96 else 1 / 96 from fun k ↦ by
      fin_cases k
      · rw [show nodesE7 ⟨0, by decide⟩ = 0 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨1, by decide⟩ = 5 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨2, by decide⟩ = 9 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨3, by decide⟩ = 10 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨4, by decide⟩ = 12 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨5, by decide⟩ = 13 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · rw [show nodesE7 ⟨6, by decide⟩ = 19 / 24 by norm_num [nodesE7], meshE7TestG,
          periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
      · have hw : periodicWrap 0 1 (1 : ℝ) = 0 := by simp
        rw [show nodesE7 ⟨7, by decide⟩ = 1 by norm_num [nodesE7], meshE7TestG, hw]; norm_num)
  have hint0 : (∫ x in (0 : ℝ)..1, u0 x) = 0 := by
    change (∫ x in (0 : ℝ)..1, qcInterp meshE7 meshE7TestG x) = 0
    rw [integral_qcInterp_eq_nodal_sum meshE7 meshE7TestG_periodic]
    rw [sum_fin7_e7K]
    simp_rw [hval_g]
    simp only [meshE7_nextNode, meshE7_nodes_at, Fin.val_succ, Fin.val_castSucc, e7K_val]
    norm_num
  have hu_per : Function.Periodic u0 1 := periodic_qcInterp meshE7 meshE7TestG_periodic
  have hu_idem : qcInterp meshE7 u0 = u0 := funext fun x ↦ by
    dsimp only [u0]; rw [qcInterp_apply, qcInterp_apply]
    have hpeq : ∀ t : ℝ, (qcInterp meshE7 meshE7TestG) (t + (qcPeriodShift meshE7 x : ℝ)) =
        qcInterp meshE7 meshE7TestG t := fun t ↦ by
      simpa using hu_per.int_mul (qcPeriodShift meshE7 x) t
    have hgeq : ∀ t : ℝ, meshE7TestG (t + (qcPeriodShift meshE7 x : ℝ)) = meshE7TestG t :=
      fun t ↦ by simpa using meshE7TestG_periodic.int_mul (qcPeriodShift meshE7 x) t
    simp only [endpointAffineInterp_apply, hpeq, hgeq,
      qcInterp_node_periodic meshE7 meshE7TestG_periodic]
  have hu : IsQCDisp meshE7 u0 := ⟨hu_per, hu_idem, hint0⟩
  have hy_def : IsQCDeform meshE7 10 meshE7Y :=
    (isQCDeform_def meshE7 10 meshE7Y).mpr ⟨u0, hu, fun _ ↦ rfl⟩
  have hsl : ∀ k : Fin meshE7.K, qcElemSlope meshE7 meshE7Y k = match k.val with
      | 0 => 10 | 1 => 1 | 2 => 46 | 3 => 10 | 4 => 34 | 5 => 6 | _ => 10 := fun k ↦ by
    rw [qcElemSlope_def, endpointSlope_apply]
    change (10 * meshE7.nodes k.succ + u0 (meshE7.nodes k.succ) -
        (10 * meshE7.nodes k.castSucc + u0 (meshE7.nodes k.castSucc))) /
        (meshE7.nodes k.succ - meshE7.nodes k.castSucc) = _
    rw [hun k.succ, hun k.castSucc, hval_g k.succ, hval_g k.castSucc]
    fin_cases k <;> simp only [meshE7_nodes_at] <;> norm_num
  have hpos : ∀ x : ℝ, 0 < qcInterpDeriv meshE7 meshE7Y x := fun x ↦ by
    change 0 < qcInterpDeriv meshE7 (fun t ↦ 10 * t + u0 t) x
    rw [qcInterpDeriv_add_linear, qcInterpDeriv_apply, endpointSlope_apply,
      show (meshE7.nodes (qcCellIndex meshE7 x).succ + (qcPeriodShift meshE7 x : ℝ)) -
        (meshE7.nodes (qcCellIndex meshE7 x).castSucc + (qcPeriodShift meshE7 x : ℝ)) =
        meshE7.nodes (qcCellIndex meshE7 x).succ -
          meshE7.nodes (qcCellIndex meshE7 x).castSucc by ring,
      show u0 (meshE7.nodes (qcCellIndex meshE7 x).succ + (qcPeriodShift meshE7 x : ℝ)) =
        u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) by
        simpa using hu_per.int_mul (qcPeriodShift meshE7 x) _,
      show u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc + (qcPeriodShift meshE7 x : ℝ)) =
        u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc) by
        simpa using hu_per.int_mul (qcPeriodShift meshE7 x) _,
      ← endpointSlope_apply]
    have hadd : 10 + endpointSlope (meshE7.nodes (qcCellIndex meshE7 x).castSucc)
        (meshE7.nodes (qcCellIndex meshE7 x).succ) u0 =
        qcElemSlope meshE7 meshE7Y (qcCellIndex meshE7 x) := by
      rw [qcElemSlope_def, endpointSlope_apply, endpointSlope_apply]
      have hne := (sub_pos.mpr
        (meshE7.strictMono (Fin.castSucc_lt_succ (i := qcCellIndex meshE7 x)))).ne'
      change 10 + (u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) -
          u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc)) /
          (meshE7.nodes (qcCellIndex meshE7 x).succ -
            meshE7.nodes (qcCellIndex meshE7 x).castSucc) =
        (10 * meshE7.nodes (qcCellIndex meshE7 x).succ +
            u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) -
          (10 * meshE7.nodes (qcCellIndex meshE7 x).castSucc +
            u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc))) /
          (meshE7.nodes (qcCellIndex meshE7 x).succ -
            meshE7.nodes (qcCellIndex meshE7 x).castSucc)
      field_simp [hne]; ring
    rw [hadd, hsl]
    generalize qcCellIndex meshE7 x = k
    fin_cases k <;> norm_num
  exact ⟨hy_def, hsl, hpos⟩

private lemma meshE7_idx_frac (p : Fin meshE7.K) (k : ℤ) (θ : ℝ)
    (heq : meshE7.nodes p.succ * 12 = (k : ℝ) + θ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    nodeAtomIndex meshE7 p.succ = k ∧ nodeAtomFrac meshE7 p.succ = θ := by
  have hn : (nodeAtomIndex meshE7 p.succ : ℝ) + nodeAtomFrac meshE7 p.succ =
      meshE7.nodes p.succ * 12 := by
    have h := nodes_eq_nodeAtomIndex_add_nodeAtomFrac meshE7 p.succ
    rw [atomSpacing_def] at h; linarith
  have hθ := nodeAtomFrac_mem_Ico meshE7 p.succ
  have hk : nodeAtomIndex meshE7 p.succ = k := by
    have hlo : k ≤ nodeAtomIndex meshE7 p.succ := Int.lt_add_one_iff.mp (by
      exact_mod_cast (by linarith [hθ.2] : (k : ℝ) < (nodeAtomIndex meshE7 p.succ : ℝ) + 1))
    have hhi : nodeAtomIndex meshE7 p.succ ≤ k := Int.lt_add_one_iff.mp (by
      exact_mod_cast (by linarith [hθ.1] : (nodeAtomIndex meshE7 p.succ : ℝ) < (k : ℝ) + 1))
    omega
  exact ⟨hk, by rw [hk] at hn; linarith⟩

private def phiArctan (a c t : ℝ) : ℝ := Real.arctan (a * (t - c))

private lemma one_lt_arctan_five : 1 < Real.arctan 5 := by
  have hlt1 : Real.tan 1 < 5 := by
    have hsin : Real.sin 1 ≤ 1 := Real.sin_le_one 1
    have hcos : 1 / 2 < Real.cos 1 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_gt_three]⟩
        ⟨by positivity, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_gt_three])
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith)]; linarith
  have h1 := arctan_strictMono hlt1
  rwa [Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at h1

/-- **Counterexample to literal Appendix A / lines 1732–1771 stored-energy jump formulas**:
on genuine `meshE7 : QCMesh 12`, `φ(r) = arctan(5(r - 20))` (`IsInteractionPotential`), and
`meshE7Y ∈ IsQCDeform` with `y'_h > 0`, all three paper expressions `paperJumpEnergyLa1`
(lines 1732, 2237–2238), `paperJumpEnergyCont2` (lines 1768–1770, 2173–2175), and
`paperJumpEnergyRa2` (line 2328) differ from `bondStoredEnergyDiff`. -/
theorem lemma10_paperJump_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (y_h : ℝ → ℝ)
      (i : Fin M.M) (p : Fin M.K),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧ IsQCDeform M F y_h ∧
      (∀ x : ℝ, 0 < qcInterpDeriv M y_h x) ∧ p ∈ interiorContNodes M ∧
      bondStoredEnergyDiff M φ y_h (crossingBond M (laNode M i) 1) ≠
        paperJumpEnergyLa1 M φ y_h i ∧
      bondStoredEnergyDiff M φ y_h (crossingBond M p 2) ≠ paperJumpEnergyCont2 M φ y_h p ∧
      bondStoredEnergyDiff M φ y_h (crossingBond M (raNode M i) 2) ≠
        paperJumpEnergyRa2 M φ y_h i := by
  have hφ : IsInteractionPotential (phiArctan 5 20) 20 :=
    isInteractionPotential_arctan 5 20 (by norm_num) (by norm_num)
  have hy := isQCDeform_meshE7_ex.1
  have hsl := isQCDeform_meshE7_ex.2.1
  have hpos := isQCDeform_meshE7_ex.2.2
  have hp0_int : e7K 0 ∈ interiorContNodes meshE7 := by
    rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
      meshE7_isContinuumElem, qcNextElem_def, dite_eq_left (by decide)]
    decide
  have hnext : ∀ p : Fin meshE7.K, (qcNextElem meshE7 p).val = (p.val + 1) % 7 := fun p ↦ by
    rw [qcNextElem_def]; by_cases hlt : p.val + 1 < meshE7.K
    · rw [dite_eq_left hlt]; change p.val + 1 = (p.val + 1) % 7
      exact (Nat.mod_eq_of_lt (show p.val + 1 < 7 from hlt)).symm
    · have hp_lt : p.val < 7 := p.isLt; have hnot : ¬ (p.val + 1 < 7) := hlt
      have hp6 : p.val = 6 := by omega
      rw [dite_eq_right hlt, hp6]
  have hla : laNode meshE7 e7M0 = e7K 1 := by rw [laNode_def]; ext; rfl
  have hra : raNode meshE7 e7M0 = e7K 4 := by rw [raNode_def]; ext; rfl
  have hθ0 : nodeAtomFrac meshE7 (e7K 0).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 0) 2 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ1 : nodeAtomFrac meshE7 (e7K 1).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 1) 4 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ4 : nodeAtomFrac meshE7 (e7K 4).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 4) 6 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  refine ⟨12, meshE7, phiArctan 5 20, 20, 10, meshE7Y, e7M0, e7K 0, hφ,
    meshE7_atomInteriorAligned, hy, hpos, hp0_int, ?_, ?_, ?_⟩
  · rw [bondStoredEnergyDiff_laNode meshE7 meshE7_atomInteriorAligned (phiArctan 5 20) hy e7M0 1,
      activeNodeEnergyJump_laNode, jumpEnergyLa_def, paperJumpEnergyLa1]
    dsimp only; rw [hla, hθ1]; simp only [hsl, hnext, e7K_val]
    have h1 : atomSpacing 12 = 1 / 12 := by norm_num [atomSpacing_def]
    intro heq
    simp only [phiArctan] at heq
    norm_num [h1] at heq
    have ha1 : Real.arctan 5 < Real.arctan (75 / 4) := arctan_strictMono (by norm_num)
    have ha2 : Real.arctan (75 / 4) < Real.arctan (45 / 2) := arctan_strictMono (by norm_num)
    have ha3 : Real.arctan (45 / 2) < Real.arctan 90 := arctan_strictMono (by norm_num)
    have ha4 : Real.arctan 90 < Real.arctan 360 := arctan_strictMono (by norm_num)
    have hpi : Real.arctan 360 < Real.pi / 2 := Real.arctan_lt_pi_div_two 360
    have hpi2 : Real.arctan (45 / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpi3 : Real.arctan 90 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hgt1 : 1 < Real.arctan (75 / 4) := one_lt_arctan_five.trans ha1
    linarith [Real.pi_lt_d4]
  · rw [bondStoredEnergyDiff_interior meshE7 (phiArctan 5 20) hy hp0_int 2,
      activeNodeEnergyJump_interior meshE7 (phiArctan 5 20) meshE7Y hp0_int,
      jumpEnergyCont_def, paperJumpEnergyCont2]
    dsimp only; rw [hθ0]; simp only [hsl, hnext, e7K_val]
    have h1 : atomSpacing 12 = 1 / 12 := by norm_num [atomSpacing_def]
    intro heq
    norm_num [h1] at heq
    have heq2 : phiArctan 5 20 20 = phiArctan 5 20 2 := by linarith
    simp only [phiArctan] at heq2
    exact (arctan_strictMono.injective.ne (by norm_num : (5 * (20 - 20) : ℝ) ≠ 5 * (2 - 20))) heq2
  · rw [bondStoredEnergyDiff_raNode meshE7 meshE7_atomInteriorAligned (phiArctan 5 20) hy e7M0 2,
      activeNodeEnergyJump_raNode, jumpEnergyRa_def, paperJumpEnergyRa2]
    dsimp only; rw [hra, hθ4]; simp only [hsl, hnext, e7K_val]
    have h1 : atomSpacing 12 = 1 / 12 := by norm_num [atomSpacing_def]
    intro heq
    simp only [phiArctan] at heq
    norm_num [h1] at heq
    have ha1 : Real.arctan 5 < Real.arctan 30 := arctan_strictMono (by norm_num)
    have ha2 : Real.arctan 30 < Real.arctan 40 := arctan_strictMono (by norm_num)
    have hpi : Real.arctan 240 < Real.pi / 2 := Real.arctan_lt_pi_div_two 240
    have hgt1 : 1 < Real.arctan 30 := one_lt_arctan_five.trans ha1
    linarith [Real.pi_lt_four]

/-- **Counterexample to omitting absolute values in Lemma 10 (`APosteriori.tex`, lines 1659–1673)**:
on genuine `meshE7 : QCMesh 12`, `φ(r) = arctan(5(r - 100))` (`IsInteractionPotential`), `f = 0`,
and `meshE7Y ∈ IsQCDeform` with `y'_h > 0`, the signed sum of jumps `∑ p ∈ activeNodes M, ∑ s,
activeNodeEnergyJump M φ y_h p s` is strictly negative while
`0 < |E_a(J_{U_qc} y_h) - E_{qc}(y_h)|`. -/
theorem lemma10_signedIndicator_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (f y_h : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      IsQCDeform M F y_h ∧ (∀ x : ℝ, 0 < qcInterpDeriv M y_h x) ∧
      (∑ p ∈ activeNodes M, ∑ s : Fin 3, activeNodeEnergyJump M φ y_h p s) <
        |atomTotalEnergy N φ F f (projDeformQCToAtom N F y_h) - qcTotalEnergy M φ F f y_h| := by
  have hφ : IsInteractionPotential (phiArctan 5 100) 100 :=
    isInteractionPotential_arctan 5 100 (by norm_num) (by norm_num)
  have hy := isQCDeform_meshE7_ex.1
  have hsl := isQCDeform_meshE7_ex.2.1
  have hpos := isQCDeform_meshE7_ex.2.2
  have hf := isAtomisticDisp_zero (by decide : (0 : ℕ) < 12)
  have hext0 : atomExtPairing 12 (fun _ ↦ 0)
        (fun x ↦ projDeformQCToAtom 12 10 meshE7Y x - 10 * x) = 0 ∧
      qcExtPairing meshE7 (fun _ ↦ 0) (fun x ↦ meshE7Y x - 10 * x) = 0 := by
    constructor
    · rw [atomExtPairing_def]; simp only [zero_mul]
      rw [show atomInterp 12 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
        simpa using atomInterp_smul 12 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
    · rw [qcExtPairing_def]; simp only [zero_mul]
      rw [show qcInterp meshE7 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
        simpa using qcInterp_smul meshE7 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
  have htot : atomTotalEnergy 12 (phiArctan 5 100) 10 (fun _ ↦ 0)
        (projDeformQCToAtom 12 10 meshE7Y) -
      qcTotalEnergy meshE7 (phiArctan 5 100) 10 (fun _ ↦ 0) meshE7Y =
      ∑ p ∈ activeNodes meshE7, ∑ s : Fin 3,
        activeNodeEnergyJump meshE7 (phiArctan 5 100) meshE7Y p s := by
    rw [atomTotalEnergy_def, qcTotalEnergy_def, hext0.1, hext0.2, sub_zero, sub_zero,
      atomStoredEnergy_projDeformQCToAtom_sub_qcStoredEnergy meshE7 meshE7_atomInteriorAligned
        (phiArctan 5 100) hy]
  have hconv : ConvexOn ℝ (Ioo 0 100) (phiArctan 5 100) := hφ.convexOn
  have hle0 : ∀ w₁ w₂ a b : ℝ, 0 ≤ w₁ → 0 ≤ w₂ → w₁ + w₂ = 1 →
      a ∈ Ioo (0 : ℝ) 100 → b ∈ Ioo (0 : ℝ) 100 →
      phiArctan 5 100 (w₁ * a + w₂ * b) - w₁ * phiArctan 5 100 a -
        w₂ * phiArctan 5 100 b ≤ 0 := fun w₁ w₂ a b hw1 hw2 hw ha hb ↦ by
    have h := hconv.2 ha hb hw1 hw2 hw
    simp only [smul_eq_mul] at h; linarith
  have hlt0 : ∀ w₁ w₂ a b : ℝ, 0 < w₁ → 0 < w₂ → w₁ + w₂ = 1 → a ≠ b →
      a ∈ Ioo (0 : ℝ) 100 → b ∈ Ioo (0 : ℝ) 100 →
      phiArctan 5 100 (w₁ * a + w₂ * b) - w₁ * phiArctan 5 100 a -
        w₂ * phiArctan 5 100 b < 0 := by
    intro w1 w2 a b hw1 hw2 hw hab ha hb
    have hstrict : StrictConvexOn ℝ (Ioo 0 100) (phiArctan 5 100) := by
      refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 100)
        (hφ.contDiffOn.continuousOn.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
      rw [interior_Ioo] at hx
      have hd1 : ∀ t : ℝ, HasDerivAt (phiArctan 5 100) (5 / (1 + (5 * (t - 100)) ^ 2)) t :=
        fun t ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ 5 * (s - 100)) 5 t := by
            simpa using ((hasDerivAt_id t).sub_const 100).const_mul 5
          exact hlin.arctan.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t ↦ 5 / (1 + (5 * (t - 100)) ^ 2))
          (-(2 * 5 ^ 3 * (x - 100)) / (1 + (5 * (x - 100)) ^ 2) ^ 2) x := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 5 * (s - 100)) 5 x := by
          simpa using ((hasDerivAt_id x).sub_const 100).const_mul 5
        have hsq : HasDerivAt (fun s ↦ 1 + (5 * (s - 100)) ^ 2)
            (2 * 5 * (5 * (x - 100))) x := by
          have hm := (hlin.fun_mul hlin).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sq _)
          exact ((hasDerivAt_const x (1 : ℝ)).add hm).congr_deriv (by ring)
        exact ((hasDerivAt_const x 5).div hsq (by positivity)).congr_deriv (by ring)
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        show deriv (phiArctan 5 100) = fun t ↦ 5 / (1 + (5 * (t - 100)) ^ 2) from
          funext fun t ↦ (hd1 t).deriv, hd2.deriv]
      exact div_pos (by nlinarith [hx.2]) (by positivity)
    have h := hstrict.2 ha hb hab hw1 hw2 hw
    simp only [smul_eq_mul] at h; linarith
  have hp0_int : e7K 0 ∈ interiorContNodes meshE7 := by
    rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
      meshE7_isContinuumElem, qcNextElem_def, dite_eq_left (by decide)]
    decide
  have hnext : ∀ p : Fin meshE7.K, (qcNextElem meshE7 p).val = (p.val + 1) % 7 := fun p ↦ by
    rw [qcNextElem_def]; by_cases hlt : p.val + 1 < meshE7.K
    · rw [dite_eq_left hlt]; change p.val + 1 = (p.val + 1) % 7
      exact (Nat.mod_eq_of_lt (show p.val + 1 < 7 from hlt)).symm
    · have hp_lt : p.val < 7 := p.isLt; have hnot : ¬ (p.val + 1 < 7) := hlt
      have hp6 : p.val = 6 := by omega
      rw [dite_eq_right hlt, hp6]
  have hprev4 : (qcPrevElem meshE7 (e7K 4)).val = 3 := by
    rw [qcPrevElem_def, ite_eq_right (by decide)]; rfl
  have hla : laNode meshE7 e7M0 = e7K 1 := by rw [laNode_def]; ext; rfl
  have hra : raNode meshE7 e7M0 = e7K 4 := by rw [raNode_def]; ext; rfl
  have hθ0 : nodeAtomFrac meshE7 (e7K 0).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 0) 2 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ1 : nodeAtomFrac meshE7 (e7K 1).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 1) 4 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ4 : nodeAtomFrac meshE7 (e7K 4).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 4) 6 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ5 : nodeAtomFrac meshE7 (e7K 5).succ = 1 / 2 :=
    (meshE7_idx_frac (e7K 5) 9 (1 / 2)
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hθ6 : nodeAtomFrac meshE7 (e7K 6).succ = 0 :=
    (meshE7_idx_frac (e7K 6) 12 0
      (by rw [meshE7_nodes_at]; simp only [Fin.val_succ, e7K_val]; norm_num)
      (by norm_num) (by norm_num)).2
  have hp5_int : e7K 5 ∈ interiorContNodes meshE7 := by
    rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
      meshE7_isContinuumElem, hnext]; decide
  have hp6_int : e7K 6 ∈ interiorContNodes meshE7 := by
    rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
      meshE7_isContinuumElem, hnext]; decide
  have hε := atomSpacing_pos meshE7.hN
  have hnonpos : ∀ p ∈ activeNodes meshE7, ∀ s : Fin 3,
      activeNodeEnergyJump meshE7 (phiArctan 5 100) meshE7Y p s ≤ 0 := fun p hp s ↦ by
    rw [meshE7_activeNodes] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [activeNodeEnergyJump_interior meshE7 (phiArctan 5 100) meshE7Y hp0_int,
        jumpEnergyCont_def]
      dsimp only; rw [hθ0]; simp only [hsl, hnext, e7K_val]
      fin_cases s
      · refine mul_nonpos_of_nonneg_of_nonpos hε.le ?_
        have h := hle0 (1 / 2) (1 / 2) 1 10 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (1 / 4) (3 / 4) 2 20 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (1 - 1 / 2 : ℝ) * 1 + (1 + 1 / 2) * 10 = (1 / 4) * 2 + (3 / 4) * 20 := by
          norm_num
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (3 / 4) (1 / 4) 2 20 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (2 - 1 / 2 : ℝ) * 1 + (1 / 2) * 10 = (3 / 4) * 2 + (1 / 4) * 20 := by norm_num
        linarith
    · rw [← hla, activeNodeEnergyJump_laNode, jumpEnergyLa_def]; dsimp only
      rw [hla, hθ1]; simp only [hsl, hnext, e7K_val]
      fin_cases s
      · refine mul_nonpos_of_nonneg_of_nonpos hε.le ?_
        have h := hle0 (1 / 2) (1 / 2) 46 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (1 / 4) (3 / 4) 92 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (1 - 1 / 2 : ℝ) * 46 + (1 + 1 / 2) * 1 = (1 / 4) * 92 + (3 / 4) * 2 := by
          norm_num
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (3 / 4) (1 / 4) 44 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (10 : ℝ) + (1 - 1 / 2) * 46 + (1 / 2) * 1 = (3 / 4) * 44 + (1 / 4) * 2 := by
          norm_num
        have h2 : 2 / (2 - (1 / 2 : ℝ)) * 10 + 2 * (1 - 1 / 2) / (2 - 1 / 2) * 46 = 44 := by
          norm_num
        linarith
    · rw [← hra, activeNodeEnergyJump_raNode, jumpEnergyRa_def]; dsimp only
      rw [hra, hθ4]; simp only [hsl, hnext, hprev4, e7K_val]
      simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ite_false]
      fin_cases s
      · refine mul_nonpos_of_nonneg_of_nonpos hε.le ?_
        have h := hle0 (1 / 2) (1 / 2) 6 34 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (3 / 4) (1 / 4) 36 12 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (1 - 1 / 2 : ℝ) * 6 + (1 / 2) * 34 + 10 = (3 / 4) * 36 + (1 / 4) * 12 := by
          norm_num
        have h2 : 2 * (1 / 2 : ℝ) / (1 + 1 / 2) * 34 + 2 / (1 + 1 / 2) * 10 = 36 := by norm_num
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (1 / 4) (3 / 4) 68 12 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (2 - 1 / 2 : ℝ) * 6 + (1 / 2) * 34 = (1 / 4) * 68 + (3 / 4) * 12 := by norm_num
        linarith
    · rw [activeNodeEnergyJump_interior meshE7 (phiArctan 5 100) meshE7Y hp5_int,
        jumpEnergyCont_def]
      dsimp only; rw [hθ5]; simp only [hsl, hnext, e7K_val]
      fin_cases s
      · refine mul_nonpos_of_nonneg_of_nonpos hε.le ?_
        have h := hle0 (1 / 2) (1 / 2) 10 6 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (3 / 4) (1 / 4) 12 20 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (1 - 1 / 2 : ℝ) * 10 + (1 + 1 / 2) * 6 = (3 / 4) * 12 + (1 / 4) * 20 := by
          norm_num
        linarith
      · refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hε.le (by norm_num)) ?_
        have h := hle0 (1 / 4) (3 / 4) 12 20 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have h1 : (2 - 1 / 2 : ℝ) * 10 + (1 / 2) * 6 = (1 / 4) * 12 + (3 / 4) * 20 := by
          norm_num
        linarith
    · rw [activeNodeEnergyJump_interior meshE7 (phiArctan 5 100) meshE7Y hp6_int,
        jumpEnergyCont_def]
      dsimp only; rw [hθ6]; simp only [hsl, hnext, e7K_val]
      fin_cases s <;> (ring_nf; norm_num)
  have hlt0_single : activeNodeEnergyJump meshE7 (phiArctan 5 100) meshE7Y (e7K 0) 0 < 0 := by
    rw [activeNodeEnergyJump_interior meshE7 (phiArctan 5 100) meshE7Y hp0_int,
      jumpEnergyCont_def]
    dsimp only; rw [hθ0]; simp only [hsl, hnext, e7K_val]
    refine mul_neg_of_pos_of_neg hε ?_
    have h := hlt0 (1 / 2) (1 / 2) 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    linarith
  have hneg : (∑ p ∈ activeNodes meshE7, ∑ s : Fin 3,
      activeNodeEnergyJump meshE7 (phiArctan 5 100) meshE7Y p s) < 0 := by
    have hp0_mem : e7K 0 ∈ activeNodes meshE7 := by rw [meshE7_activeNodes]; simp
    have hsum_neg : (∑ s : Fin 3,
        activeNodeEnergyJump meshE7 (phiArctan 5 100) meshE7Y (e7K 0) s) < 0 :=
      Finset.sum_neg' (fun s _ ↦ hnonpos (e7K 0) hp0_mem s) ⟨0, Finset.mem_univ _, hlt0_single⟩
    exact Finset.sum_neg' (fun p hp ↦ Finset.sum_nonpos fun s _ ↦ hnonpos p hp s)
      ⟨e7K 0, hp0_mem, hsum_neg⟩
  refine ⟨12, meshE7, phiArctan 5 100, 100, 10, fun _ ↦ 0, meshE7Y, hφ,
    meshE7_atomInteriorAligned, hf, hy, hpos, ?_⟩
  rw [htot, abs_of_neg hneg]; linarith

private def meshE7ExtG (x : ℝ) : ℝ :=
  (if periodicWrap 0 1 x = 10 / 24 then (1 / 4 : ℝ) else 0) +
  (if periodicWrap 0 1 x = 19 / 24 then (-3 / 44 : ℝ) else 0)

private lemma meshE7ExtG_periodic : Function.Periodic meshE7ExtG 1 := fun x ↦ by
  simp only [meshE7ExtG, periodic_periodicWrap one_ne_zero x]

private def meshE7ExtY (x : ℝ) : ℝ := 10 * x + qcInterp meshE7 meshE7ExtG x

private def meshE7ExtF : ℝ → ℝ :=
  atomInterp 12 fun x ↦
    if ⌊x / atomSpacing 12⌋ % 12 = 5 then (19200 : ℝ)
    else if ⌊x / atomSpacing 12⌋ % 12 = 6 then (-19200 : ℝ) else 0

private lemma isQCDeform_meshE7ExtY :
    IsQCDeform meshE7 10 meshE7ExtY ∧
      (∀ x : ℝ, 0 < qcInterpDeriv meshE7 meshE7ExtY x) ∧
      (∀ t : ℝ, meshE7ExtY t - 10 * t = qcInterp meshE7 meshE7ExtG t) := by
  let u0 : ℝ → ℝ := qcInterp meshE7 meshE7ExtG
  have hun : ∀ j : Fin (meshE7.K + 1), u0 (meshE7.nodes j) = meshE7ExtG (meshE7.nodes j) :=
    fun j ↦ qcInterp_node_periodic meshE7 meshE7ExtG_periodic j
  have hval_g : ∀ j : Fin (meshE7.K + 1), meshE7ExtG (meshE7.nodes j) =
      if j.val = 3 then (1 / 4 : ℝ) else if j.val = 6 then (-3 / 44 : ℝ) else 0 :=
    (show ∀ k : Fin 8, meshE7ExtG (nodesE7 k) =
        if k.val = 3 then (1 / 4 : ℝ) else if k.val = 6 then (-3 / 44 : ℝ) else 0 from
      fun k ↦ by
        fin_cases k
        · rw [show nodesE7 ⟨0, by decide⟩ = 0 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨1, by decide⟩ = 5 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨2, by decide⟩ = 9 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨3, by decide⟩ = 10 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨4, by decide⟩ = 12 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨5, by decide⟩ = 13 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · rw [show nodesE7 ⟨6, by decide⟩ = 19 / 24 by norm_num [nodesE7], meshE7ExtG,
            periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
        · have hw : periodicWrap 0 1 (1 : ℝ) = 0 := by simp
          rw [show nodesE7 ⟨7, by decide⟩ = 1 by norm_num [nodesE7], meshE7ExtG, hw]; norm_num)
  have hint0 : (∫ x in (0 : ℝ)..1, u0 x) = 0 := by
    change (∫ x in (0 : ℝ)..1, qcInterp meshE7 meshE7ExtG x) = 0
    rw [integral_qcInterp_eq_nodal_sum meshE7 meshE7ExtG_periodic]
    rw [sum_fin7_e7K]
    simp_rw [hval_g]
    simp only [meshE7_nextNode, meshE7_nodes_at, Fin.val_succ, Fin.val_castSucc, e7K_val]
    norm_num
  have hu_per : Function.Periodic u0 1 := periodic_qcInterp meshE7 meshE7ExtG_periodic
  have hu_idem : qcInterp meshE7 u0 = u0 := funext fun x ↦ by
    dsimp only [u0]; rw [qcInterp_apply, qcInterp_apply]
    have hpeq : ∀ t : ℝ, (qcInterp meshE7 meshE7ExtG) (t + (qcPeriodShift meshE7 x : ℝ)) =
        qcInterp meshE7 meshE7ExtG t := fun t ↦ by
      simpa using hu_per.int_mul (qcPeriodShift meshE7 x) t
    have hgeq : ∀ t : ℝ, meshE7ExtG (t + (qcPeriodShift meshE7 x : ℝ)) = meshE7ExtG t :=
      fun t ↦ by simpa using meshE7ExtG_periodic.int_mul (qcPeriodShift meshE7 x) t
    simp only [endpointAffineInterp_apply, hpeq, hgeq,
      qcInterp_node_periodic meshE7 meshE7ExtG_periodic]
  have hy_def : IsQCDeform meshE7 10 meshE7ExtY :=
    (isQCDeform_def meshE7 10 meshE7ExtY).mpr ⟨u0, ⟨hu_per, hu_idem, hint0⟩, fun _ ↦ rfl⟩
  have hsl : ∀ k : Fin meshE7.K, qcElemSlope meshE7 meshE7ExtY k = match k.val with
      | 0 => 10 | 1 => 10 | 2 => 16 | 3 => 7 | 4 => 10 | 5 => 107 / 11 | _ => 568 / 55 := by
    intro k; rw [qcElemSlope_def, endpointSlope_apply]
    change (10 * meshE7.nodes k.succ + u0 (meshE7.nodes k.succ) -
        (10 * meshE7.nodes k.castSucc + u0 (meshE7.nodes k.castSucc))) /
        (meshE7.nodes k.succ - meshE7.nodes k.castSucc) = _
    rw [hun k.succ, hun k.castSucc, hval_g k.succ, hval_g k.castSucc]
    fin_cases k <;> simp only [meshE7_nodes_at] <;> norm_num
  have hpos : ∀ x : ℝ, 0 < qcInterpDeriv meshE7 meshE7ExtY x := fun x ↦ by
    change 0 < qcInterpDeriv meshE7 (fun t ↦ 10 * t + u0 t) x
    rw [qcInterpDeriv_add_linear, qcInterpDeriv_apply, endpointSlope_apply,
      show (meshE7.nodes (qcCellIndex meshE7 x).succ + (qcPeriodShift meshE7 x : ℝ)) -
        (meshE7.nodes (qcCellIndex meshE7 x).castSucc + (qcPeriodShift meshE7 x : ℝ)) =
        meshE7.nodes (qcCellIndex meshE7 x).succ -
          meshE7.nodes (qcCellIndex meshE7 x).castSucc by ring,
      show u0 (meshE7.nodes (qcCellIndex meshE7 x).succ + (qcPeriodShift meshE7 x : ℝ)) =
        u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) by
        simpa using hu_per.int_mul (qcPeriodShift meshE7 x) _,
      show u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc + (qcPeriodShift meshE7 x : ℝ)) =
        u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc) by
        simpa using hu_per.int_mul (qcPeriodShift meshE7 x) _,
      ← endpointSlope_apply]
    have hadd : 10 + endpointSlope (meshE7.nodes (qcCellIndex meshE7 x).castSucc)
        (meshE7.nodes (qcCellIndex meshE7 x).succ) u0 =
        qcElemSlope meshE7 meshE7ExtY (qcCellIndex meshE7 x) := by
      rw [qcElemSlope_def, endpointSlope_apply, endpointSlope_apply]
      have hne := (sub_pos.mpr
        (meshE7.strictMono (Fin.castSucc_lt_succ (i := qcCellIndex meshE7 x)))).ne'
      change 10 + (u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) -
          u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc)) /
          (meshE7.nodes (qcCellIndex meshE7 x).succ -
            meshE7.nodes (qcCellIndex meshE7 x).castSucc) =
        (10 * meshE7.nodes (qcCellIndex meshE7 x).succ +
            u0 (meshE7.nodes (qcCellIndex meshE7 x).succ) -
          (10 * meshE7.nodes (qcCellIndex meshE7 x).castSucc +
            u0 (meshE7.nodes (qcCellIndex meshE7 x).castSucc))) /
          (meshE7.nodes (qcCellIndex meshE7 x).succ -
            meshE7.nodes (qcCellIndex meshE7 x).castSucc)
      field_simp [hne]; ring
    rw [hadd, hsl]; generalize qcCellIndex meshE7 x = k; fin_cases k <;> norm_num
  exact ⟨hy_def, hpos, fun t ↦ by dsimp [meshE7ExtY]; ring⟩

private lemma isAtomisticDisp_meshE7ExtF :
    IsAtomisticDisp 12 meshE7ExtF ∧
      ∀ ℓ : ℤ, meshE7ExtF ((ℓ : ℝ) * atomSpacing 12) =
        if ℓ % 12 = 5 then (19200 : ℝ) else if ℓ % 12 = 6 then (-19200 : ℝ) else 0 := by
  have h12 : (0 : ℕ) < 12 := by decide
  let f0 : ℝ → ℝ := fun x ↦
    if ⌊x / atomSpacing 12⌋ % 12 = 5 then (19200 : ℝ)
    else if ⌊x / atomSpacing 12⌋ % 12 = 6 then (-19200 : ℝ) else 0
  have hf_at : ∀ ℓ : ℤ, meshE7ExtF ((ℓ : ℝ) * atomSpacing 12) = f0 ((ℓ : ℝ) * atomSpacing 12) :=
    fun ℓ ↦ atomInterp_atom h12 f0 ℓ
  have hf_atom : ∀ ℓ : ℤ, meshE7ExtF ((ℓ : ℝ) * atomSpacing 12) =
      if ℓ % 12 = 5 then (19200 : ℝ) else if ℓ % 12 = 6 then (-19200 : ℝ) else 0 := fun ℓ ↦ by
    rw [hf_at]; simp [f0, mul_div_cancel_right₀ _ (atomSpacing_pos h12).ne', Int.floor_intCast]
  have hf_per : Function.Periodic meshE7ExtF 1 := periodic_atomInterp 12 fun x ↦ by
    have hfl : ⌊(x + 1) / atomSpacing 12⌋ = ⌊x / atomSpacing 12⌋ + 12 := by
      rw [show (x + 1) / atomSpacing 12 = x / atomSpacing 12 + (12 : ℤ) by
        rw [atomSpacing_def]; ring, Int.floor_add_intCast]
    simp [hfl]
  have hf_p1 : atomInterp 12 meshE7ExtF = meshE7ExtF := funext fun x ↦ by
    rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne',
      endpointAffineInterp_apply, hf_at, hf_at]
    conv_rhs => rw [meshE7ExtF, atomInterp_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne', endpointAffineInterp_apply]
  have hf_int : (∫ x in (0 : ℝ)..1, meshE7ExtF x) = 0 := by
    rw [← hf_p1, integral_atomInterp_eq_sum h12 hf_per]
    have h12_set : (Finset.Icc (1 : ℤ) ((12 : ℕ) : ℤ)) =
        (Finset.range 12).image (fun i : ℕ ↦ (i : ℤ) + 1) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
      · intro hz; exact ⟨(z - 1).toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [h12_set, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    simp_rw [hf_atom, Finset.sum_range_succ]; norm_num [atomSpacing_def]
  exact ⟨⟨h12, hf_per, hf_p1, hf_int⟩, hf_atom⟩

private lemma abs_activeNodeEnergyJump_arctan_le (y : ℝ → ℝ) {p : Fin meshE7.K}
    (hp : p ∈ activeNodes meshE7) (s : Fin 3) :
    |activeNodeEnergyJump meshE7 (phiArctan 5 20) y p s| ≤ 1 / 2 := by
  have hbd : ∀ t : ℝ, |phiArctan 5 20 t| ≤ 2 := fun t ↦ by
    dsimp only [phiArctan]
    exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (5 * (t - 20)), Real.pi_lt_four],
      by linarith [Real.arctan_lt_pi_div_two (5 * (t - 20)), Real.pi_lt_four]⟩
  have hε : atomSpacing 12 = 1 / 12 := by norm_num [atomSpacing_def]
  have htri3 : ∀ w1 w2 a b c : ℝ, 0 ≤ w1 → 0 ≤ w2 → w1 + w2 = 1 →
      |phiArctan 5 20 a - w1 * phiArctan 5 20 b - w2 * phiArctan 5 20 c| ≤ 4 :=
    fun w1 w2 a b c hw1 hw2 hw ↦ by
    have ha := hbd a; have hb := hbd b; have hc := hbd c
    have hw1b : |w1 * phiArctan 5 20 b| ≤ 2 * w1 := by
      rw [abs_mul, abs_of_nonneg hw1]; linarith [mul_le_mul_of_nonneg_left hb hw1]
    have hw2c : |w2 * phiArctan 5 20 c| ≤ 2 * w2 := by
      rw [abs_mul, abs_of_nonneg hw2]; linarith [mul_le_mul_of_nonneg_left hc hw2]
    calc |phiArctan 5 20 a - w1 * phiArctan 5 20 b - w2 * phiArctan 5 20 c|
        ≤ |phiArctan 5 20 a - w1 * phiArctan 5 20 b| + |w2 * phiArctan 5 20 c| :=
          abs_sub _ _
      _ ≤ (|phiArctan 5 20 a| + |w1 * phiArctan 5 20 b|) + |w2 * phiArctan 5 20 c| := by
          gcongr; exact abs_sub _ _
      _ ≤ (2 + 2 * w1) + 2 * w2 := by linarith
      _ = 4 := by linarith
  have htri4 : ∀ w1 w2 a b c : ℝ, |w1| ≤ 2 → |w2| ≤ 2 →
      |2 * phiArctan 5 20 a - w1 * phiArctan 5 20 b - w2 * phiArctan 5 20 c| ≤ 12 := by
    intro w1 w2 a b c hw1 hw2
    have ha := hbd a; have hb := hbd b; have hc := hbd c
    have hw1b : |w1 * phiArctan 5 20 b| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul hw1 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hw2c : |w2 * phiArctan 5 20 c| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul hw2 hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
    calc |2 * phiArctan 5 20 a - w1 * phiArctan 5 20 b - w2 * phiArctan 5 20 c|
        ≤ |2 * phiArctan 5 20 a - w1 * phiArctan 5 20 b| + |w2 * phiArctan 5 20 c| :=
          abs_sub _ _
      _ ≤ (|2 * phiArctan 5 20 a| + |w1 * phiArctan 5 20 b|) + |w2 * phiArctan 5 20 c| := by
          gcongr; exact abs_sub _ _
      _ = (2 * |phiArctan 5 20 a| + |w1 * phiArctan 5 20 b|) + |w2 * phiArctan 5 20 c| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (2 * 2 + 4) + 4 := by linarith
      _ = 12 := by norm_num
  by_cases h1 : ∃ i : Fin meshE7.M, p = laNode meshE7 i
  · obtain ⟨i, rfl⟩ := h1
    rw [activeNodeEnergyJump_laNode, jumpEnergyLa_def]; dsimp only
    have hθ := nodeAtomFrac_mem_Ico meshE7 (laNode meshE7 i).succ
    rw [hε]; fin_cases s <;> simp only [abs_mul]
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
      refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
        (by norm_num : (1 / 12 : ℝ) * 4 ≤ 1 / 2)
      exact htri3 (1 - nodeAtomFrac meshE7 (laNode meshE7 i).succ)
        (nodeAtomFrac meshE7 (laNode meshE7 i).succ) _ _ _
        (by linarith [hθ.2]) hθ.1 (by ring)
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
      refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
        (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
      exact htri4 (1 - nodeAtomFrac meshE7 (laNode meshE7 i).succ)
        (1 + nodeAtomFrac meshE7 (laNode meshE7 i).succ) _ _ _
        (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
      refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
        (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
      exact htri4 (2 - nodeAtomFrac meshE7 (laNode meshE7 i).succ)
        (nodeAtomFrac meshE7 (laNode meshE7 i).succ) _ _ _
        (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
        (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  · by_cases h2 : ∃ i : Fin meshE7.M, p = raNode meshE7 i
    · obtain ⟨i, rfl⟩ := h2
      rw [activeNodeEnergyJump_raNode, jumpEnergyRa_def]; dsimp only
      have hθ := nodeAtomFrac_mem_Ico meshE7 (raNode meshE7 i).succ
      rw [hε]; fin_cases s <;> simp only [abs_mul]
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 : ℝ) * 4 ≤ 1 / 2)
        exact htri3 (nodeAtomFrac meshE7 (raNode meshE7 i).succ)
          (1 - nodeAtomFrac meshE7 (raNode meshE7 i).succ) _ _ _
          hθ.1 (by linarith [hθ.2]) (by ring)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
        exact htri4 (1 + nodeAtomFrac meshE7 (raNode meshE7 i).succ)
          (1 - nodeAtomFrac meshE7 (raNode meshE7 i).succ) _ _ _
          (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
          (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
        exact htri4 (nodeAtomFrac meshE7 (raNode meshE7 i).succ)
          (2 - nodeAtomFrac meshE7 (raNode meshE7 i).succ) _ _ _
          (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
          (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
    · have hp_int : p ∈ interiorContNodes meshE7 := by
        rw [meshE7_activeNodes] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
            meshE7_isContinuumElem, qcNextElem_def, dite_eq_left (by decide)]; decide
        · exact False.elim (h1 ⟨e7M0, by rw [laNode_def]; ext; rfl⟩)
        · exact False.elim (h2 ⟨e7M0, by rw [raNode_def]; ext; rfl⟩)
        · rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
            meshE7_isContinuumElem, qcNextElem_def, dite_eq_left (by decide)]; decide
        · rw [mem_interiorContNodes_iff, isInteriorContNode_def, meshE7_isContinuumElem,
            meshE7_isContinuumElem, qcNextElem_def, dite_eq_right (by decide)]; decide
      rw [activeNodeEnergyJump_interior meshE7 _ y hp_int, jumpEnergyCont_def]; dsimp only
      have hθ := nodeAtomFrac_mem_Ico meshE7 p.succ
      rw [hε]; fin_cases s <;> simp only [abs_mul]
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 : ℝ) * 4 ≤ 1 / 2)
        exact htri3 (1 - nodeAtomFrac meshE7 p.succ) (nodeAtomFrac meshE7 p.succ) _ _ _
          (by linarith [hθ.2]) hθ.1 (by ring)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
        exact htri4 (1 + nodeAtomFrac meshE7 p.succ) (1 - nodeAtomFrac meshE7 p.succ) _ _ _
          (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
          (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12 / 2)]
        refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans
          (by norm_num : (1 / 12 / 2 : ℝ) * 12 ≤ 1 / 2)
        exact htri4 (2 - nodeAtomFrac meshE7 p.succ) (nodeAtomFrac meshE7 p.succ) _ _ _
          (abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
          (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)

/-- **Counterexample to summing `η_E^f` only over `K_c` (`APosteriori.tex`, line 1654)**:
on genuine `meshE7 : QCMesh 12`, `φ(r) = arctan(5(r - 20))`, `f = meshE7ExtF`, and
`y_h = meshE7ExtY` with `y'_h > 0`, summing `energyStoredElemIndicator + energyExtElemIndicator`
only over `continuumElements M` (`K_c`) strictly underbounds
`|E_a(J_{U_qc} y_h) - E_{qc}(y_h)|`. -/
theorem lemma10_contOnlyExt_counterexample :
    ∃ (N : ℕ) (M : QCMesh N) (φ : ℝ → ℝ) (rStar F : ℝ) (f y_h : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      IsQCDeform M F y_h ∧ (∀ x : ℝ, 0 < qcInterpDeriv M y_h x) ∧
      (∑ k ∈ continuumElements M,
        (energyStoredElemIndicator M φ y_h k + energyExtElemIndicator M f y_h F k)) <
        |atomTotalEnergy N φ F f (projDeformQCToAtom N F y_h) - qcTotalEnergy M φ F f y_h| := by
  have hφ : IsInteractionPotential (phiArctan 5 20) 20 :=
    isInteractionPotential_arctan 5 20 (by norm_num) (by norm_num)
  obtain ⟨hy, hpos, hu_eq⟩ := isQCDeform_meshE7ExtY
  obtain ⟨hf, hf_at⟩ := isAtomisticDisp_meshE7ExtF
  refine ⟨12, meshE7, phiArctan 5 20, 20, 10, meshE7ExtF, meshE7ExtY, hφ,
    meshE7_atomInteriorAligned, hf, hy, hpos, ?_⟩
  let u0 : ℝ → ℝ := fun t ↦ meshE7ExtY t - 10 * t
  let g : ℝ → ℝ := fun t ↦ meshE7ExtF t * u0 t
  have hu0_at : ∀ ℓ : ℤ,
      (ℓ % 12 = 5 → u0 ((ℓ : ℝ) * atomSpacing 12) = 1 / 4) ∧
      (ℓ % 12 = 6 → u0 ((ℓ : ℝ) * atomSpacing 12) = 0) := by
    intro ℓ
    have hu_per : Function.Periodic u0 1 := by
      have heq : u0 = qcInterp meshE7 meshE7ExtG := funext hu_eq
      rw [heq]; exact periodic_qcInterp meshE7 meshE7ExtG_periodic
    have hwrap : ((ℓ : ℝ) * atomSpacing 12) =
        (((ℓ % 12 : ℤ) : ℝ) * atomSpacing 12) + ((ℓ / 12 : ℤ) : ℝ) := by
      rw [atomSpacing_def]; push_cast
      linarith [show (ℓ : ℝ) = 12 * ((ℓ / 12 : ℤ) : ℝ) + ((ℓ % 12 : ℤ) : ℝ) by
        exact_mod_cast (by omega : ℓ = 12 * (ℓ / 12) + ℓ % 12)]
    have hshift : u0 ((ℓ : ℝ) * atomSpacing 12) = u0 (((ℓ % 12 : ℤ) : ℝ) * atomSpacing 12) := by
      rw [hwrap]; simpa using hu_per.int_mul (ℓ / 12) (((ℓ % 12 : ℤ) : ℝ) * atomSpacing 12)
    constructor
    · intro h5; rw [hshift, h5]; dsimp only [u0]; rw [hu_eq]
      have hn3 : (((5 : ℤ) : ℝ) * atomSpacing 12) = meshE7.nodes ⟨3, by decide⟩ := by
        rw [meshE7_nodes_at]; norm_num [atomSpacing_def]
      rw [hn3, qcInterp_node_periodic meshE7 meshE7ExtG_periodic, meshE7ExtG,
        show (meshE7.nodes ⟨3, by decide⟩) = 10 / 24 by rw [meshE7_nodes_at]; norm_num,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · intro h6; rw [hshift, h6]; dsimp only [u0]; rw [hu_eq]
      have hn4 : (((6 : ℤ) : ℝ) * atomSpacing 12) = meshE7.nodes ⟨4, by decide⟩ := by
        rw [meshE7_nodes_at]; norm_num [atomSpacing_def]
      rw [hn4, qcInterp_node_periodic meshE7 meshE7ExtG_periodic, meshE7ExtG,
        show (meshE7.nodes ⟨4, by decide⟩) = 12 / 24 by rw [meshE7_nodes_at]; norm_num,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
  have hg_at : ∀ ℓ : ℤ, g ((ℓ : ℝ) * atomSpacing 12) = if ℓ % 12 = 5 then 4800 else 0 := fun ℓ ↦ by
    simp only [g]
    rw [hf_at ℓ]
    by_cases h5 : ℓ % 12 = 5
    · rw [ite_eq_left h5, ite_eq_left h5, (hu0_at ℓ).1 h5]; norm_num
    · rw [ite_eq_right h5, ite_eq_right h5]
      by_cases h6 : ℓ % 12 = 6
      · rw [ite_eq_left h6, (hu0_at ℓ).2 h6]; norm_num
      · rw [ite_eq_right h6, zero_mul]
  have h12 : (0 : ℕ) < 12 := by decide
  have hε := atomSpacing_pos h12
  have hg_interp : ∀ x : ℝ, atomInterp 12 g x =
      atomInterp 12 (fun t ↦ if ⌊t / atomSpacing 12⌋ % 12 = 5 then (4800 : ℝ) else 0) x := by
    intro x
    rw [atomInterp_apply, atomInterp_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne', endpointAffineInterp_apply,
      endpointAffineInterp_apply, hg_at, hg_at]
    simp [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
  have hu0_qc : ∀ k : Fin (meshE7.K + 1), u0 (meshE7.nodes k) =
      if k.val = 3 then (1 / 4 : ℝ) else if k.val = 6 then (-3 / 44 : ℝ) else 0 := fun k ↦ by
    dsimp only [u0]; rw [hu_eq, qcInterp_node_periodic meshE7 meshE7ExtG_periodic, meshE7ExtG]
    fin_cases k
    · rw [show meshE7.nodes (⟨0, by decide⟩ : Fin (meshE7.K + 1)) = 0 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨1, by decide⟩ : Fin (meshE7.K + 1)) = 5 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨2, by decide⟩ : Fin (meshE7.K + 1)) = 9 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨3, by decide⟩ : Fin (meshE7.K + 1)) = 10 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨4, by decide⟩ : Fin (meshE7.K + 1)) = 12 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨5, by decide⟩ : Fin (meshE7.K + 1)) = 13 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · rw [show meshE7.nodes (⟨6, by decide⟩ : Fin (meshE7.K + 1)) = 19 / 24 by
        rw [meshE7_nodes_at]; rfl,
        periodicWrap_eq_self zero_lt_one (by norm_num)]; norm_num
    · have hw : periodicWrap 0 1 (1 : ℝ) = 0 := by simp
      rw [show meshE7.nodes (⟨7, by decide⟩ : Fin (meshE7.K + 1)) = 1 by
        rw [meshE7_nodes_at]; rfl, hw]; norm_num
  have hg_nodes : ∀ k : Fin (meshE7.K + 1), g (meshE7.nodes k) =
      if k.val = 3 then (4800 : ℝ) else 0 := fun k ↦ by
    simp only [g]; rw [hu0_qc k]
    fin_cases k
    · simp
    · simp
    · simp
    · rw [ite_eq_left (rfl : (3 : ℕ) = 3),
        show meshE7.nodes (⟨3, by decide⟩ : Fin (meshE7.K + 1)) =
            ((5 : ℤ) : ℝ) * atomSpacing 12 by
          rw [meshE7_nodes_at]; norm_num [atomSpacing_def], hf_at 5]
      norm_num
    · simp
    · simp
    · have hzero6 : meshE7ExtF (19 / 24) = 0 := by
        rw [meshE7ExtF, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne']
        have hfl : ⌊(19 / 24 : ℝ) / atomSpacing 12⌋ = 9 := by rw [atomSpacing_def]; norm_num
        rw [hfl, endpointAffineInterp_apply]
        simp only [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]; norm_num
      rw [ite_eq_right (by decide : (6 : ℕ) ≠ 3), ite_eq_left (rfl : (6 : ℕ) = 6),
        show meshE7.nodes (⟨6, by decide⟩ : Fin (meshE7.K + 1)) = 19 / 24 by
          rw [meshE7_nodes_at]; rfl,
        hzero6, zero_mul]
      norm_num
    · simp
  have hzero_lo : ∀ x ∈ Ico (0 : ℝ) (4 * atomSpacing 12), atomInterp 12 g x = 0 := fun x hx ↦ by
    rw [hg_interp, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne',
      endpointAffineInterp_apply]
    have hfl0 : 0 ≤ ⌊x / atomSpacing 12⌋ := Int.floor_nonneg.mpr (div_nonneg hx.1 hε.le)
    have hfl4 : ⌊x / atomSpacing 12⌋ < 4 :=
      Int.floor_lt.mpr ((div_lt_iff₀ hε).mpr (by push_cast; linarith [hx.2]))
    have hn5a : ⌊x / atomSpacing 12⌋ % 12 ≠ 5 := by omega
    have hn5b : (⌊x / atomSpacing 12⌋ + 1) % 12 ≠ 5 := by omega
    simp only [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
    rw [ite_eq_right hn5a, ite_eq_right hn5b]; ring
  have hzero_hi : ∀ x ∈ Ioo (6 * atomSpacing 12) 1, atomInterp 12 g x = 0 := fun x hx ↦ by
    rw [hg_interp, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne',
      endpointAffineInterp_apply]
    have hfl6 : 6 ≤ ⌊x / atomSpacing 12⌋ :=
      Int.le_floor.mpr ((le_div_iff₀ hε).mpr (by push_cast; linarith [hx.1]))
    have hfl12 : ⌊x / atomSpacing 12⌋ < 12 :=
      Int.floor_lt.mpr ((div_lt_iff₀ hε).mpr (by rw [atomSpacing_def]; push_cast; linarith [hx.2]))
    have hn5a : ⌊x / atomSpacing 12⌋ % 12 ≠ 5 := by omega
    have hn5b : (⌊x / atomSpacing 12⌋ + 1) % 12 ≠ 5 := by omega
    simp only [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
    rw [ite_eq_right hn5a, ite_eq_right hn5b]; ring
  have hcont_el : continuumElements meshE7 = {e7K 0, e7K 1, e7K 5, e7K 6} := by
    ext k; rw [mem_continuumElements_iff, meshE7_isContinuumElem]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, e7K_val]
  have hext_k_zero : ∀ k ∈ ({e7K 0, e7K 5, e7K 6} : Finset (Fin meshE7.K)),
      energyExtElemIndicator meshE7 meshE7ExtF meshE7ExtY 10 k = 0 := by
    intro k hk
    rw [energyExtElemIndicator_def]; dsimp only
    have hi : ∫ x in meshE7.nodes k.castSucc..meshE7.nodes k.succ, atomInterp 12 g x = 0 := by
      have hsub0 : ∀ x ∈ Ioo (meshE7.nodes k.castSucc) (meshE7.nodes k.succ),
          atomInterp 12 g x = 0 := by
        intro x hx
        rcases Finset.mem_insert.mp hk with rfl | h1
        · rw [meshE7_nodes_at, meshE7_nodes_at] at hx
          simp only [Fin.val_castSucc, Fin.val_succ, e7K_val] at hx
          norm_num at hx
          exact hzero_lo x ⟨hx.1.le, by rw [atomSpacing_def]; linarith [hx.2]⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · rw [meshE7_nodes_at, meshE7_nodes_at] at hx
            simp only [Fin.val_castSucc, Fin.val_succ, e7K_val] at hx
            norm_num at hx
            exact hzero_hi x ⟨by rw [atomSpacing_def]; linarith [hx.1], by linarith [hx.2]⟩
          · rw [Finset.mem_singleton] at h2; subst h2
            rw [meshE7_nodes_at, meshE7_nodes_at] at hx
            simp only [Fin.val_castSucc, Fin.val_succ, e7K_val] at hx
            norm_num at hx
            exact hzero_hi x ⟨by rw [atomSpacing_def]; linarith [hx.1], hx.2⟩
      rw [intervalIntegral.integral_of_le
          (meshE7.strictMono (Fin.castSucc_lt_succ (i := k))).le,
        integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero hsub0]
    have hep : g (meshE7.nodes k.castSucc) + g (meshE7.nodes k.succ) = 0 := by
      rw [hg_nodes k.castSucc, hg_nodes k.succ]
      rcases Finset.mem_insert.mp hk with rfl | h1
      · simp [e7K_val]
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · simp [e7K_val]
        · rw [Finset.mem_singleton] at h2; subst h2; simp [e7K_val]
    dsimp only [g, u0] at hi hep
    rw [hi, hep, mul_zero, sub_zero, abs_zero]
  have hext_1 : energyExtElemIndicator meshE7 meshE7ExtF meshE7ExtY 10 (e7K 1) = 50 := by
    rw [energyExtElemIndicator_def]; dsimp only
    have hep1 : g (meshE7.nodes (e7K 1).castSucc) + g (meshE7.nodes (e7K 1).succ) = 0 := by
      rw [hg_nodes, hg_nodes]; simp [e7K_val]
    have hsplit : (∫ x in meshE7.nodes (e7K 1).castSucc..meshE7.nodes (e7K 1).succ,
        atomInterp 12 g x) =
        (∫ x in (5 / 24 : ℝ)..(8 / 24), atomInterp 12 g x) +
        (∫ x in (8 / 24 : ℝ)..(9 / 24), atomInterp 12 g x) := by
      have ha : meshE7.nodes (e7K 1).castSucc = 5 / 24 := by
        rw [meshE7_nodes_at]; simp [e7K_val]
      have hb : meshE7.nodes (e7K 1).succ = 9 / 24 := by
        rw [meshE7_nodes_at]; simp [e7K_val]
      rw [ha, hb]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_atomInterp h12 g).intervalIntegrable _ _)
        ((continuous_atomInterp h12 g).intervalIntegrable _ _)).symm
    have hiA : (∫ x in (5 / 24 : ℝ)..(8 / 24), atomInterp 12 g x) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        hzero_lo x ⟨by linarith [hx.1], by rw [atomSpacing_def]; linarith [hx.2]⟩
    have hiB : (∫ x in (8 / 24 : ℝ)..(9 / 24), atomInterp 12 g x) = 50 := by
      have hlin : ∀ x ∈ Ico (8 / 24 : ℝ) (9 / 24),
          atomInterp 12 g x = 57600 * (x - 1 / 3) := fun x hx ↦ by
        rw [hg_interp, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h12.ne',
          endpointAffineInterp_apply]
        have hfl : ⌊x / atomSpacing 12⌋ = 4 := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hε).mpr (by rw [atomSpacing_def]; push_cast; linarith [hx.1]),
           (div_lt_iff₀ hε).mpr (by rw [atomSpacing_def]; push_cast; linarith [hx.2])⟩
        rw [hfl]; simp only [mul_div_cancel_right₀ _ hε.ne', Int.floor_intCast]
        rw [ite_eq_right (by omega : ¬ (4 : ℤ) % 12 = 5),
          ite_eq_left (by omega : ((4 : ℤ) + 1) % 12 = 5), atomSpacing_def]
        norm_num; ring
      have heq_int : (∫ x in (8 / 24 : ℝ)..(9 / 24), atomInterp 12 g x) =
          ∫ x in (8 / 24 : ℝ)..(9 / 24), (57600 * (x - 1 / 3)) := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ hlin x ⟨hx.1.le, hx.2⟩
      rw [heq_int]
      have hd : ∀ x ∈ [[(8 / 24 : ℝ), (9 / 24 : ℝ)]],
          HasDerivAt (fun t : ℝ ↦ 28800 * (t - 1 / 3) ^ 2) (57600 * (x - 1 / 3)) x :=
        fun x _ ↦ by
          have hl : HasDerivAt (fun t : ℝ ↦ t - 1 / 3) 1 x :=
            (hasDerivAt_id x).sub_const _
          exact ((HasDerivAt.pow hl 2).const_mul 28800).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
      norm_num
    dsimp only [g, u0] at hsplit hiA hiB hep1
    rw [hsplit, hiA, hiB, zero_add, hep1, mul_zero, sub_zero, abs_of_pos (by norm_num)]
  have hS_bd : (∑ k ∈ continuumElements meshE7,
      energyStoredElemIndicator meshE7 (phiArctan 5 20) meshE7ExtY k) ≤ 21 / 2 := by
    rw [sum_energyStoredElemIndicator_eq]
    have hstep : ∀ p ∈ activeNodes meshE7,
        (∑ s : Fin 3, |activeNodeEnergyJump meshE7 (phiArctan 5 20) meshE7ExtY p s|) ≤
          3 * (1 / 2) := fun p hp ↦ by
      calc (∑ s : Fin 3, |activeNodeEnergyJump meshE7 (phiArctan 5 20) meshE7ExtY p s|)
          ≤ ∑ _ : Fin 3, (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ abs_activeNodeEnergyJump_arctan_le meshE7ExtY hp s
        _ = 3 * (1 / 2) := by simp
    have hc : (activeNodes meshE7).card ≤ 7 :=
      (Finset.card_le_univ (activeNodes meshE7)).trans_eq (by simp [meshE7])
    calc (∑ p ∈ activeNodes meshE7,
            ∑ s : Fin 3, |activeNodeEnergyJump meshE7 (phiArctan 5 20) meshE7ExtY p s|)
        ≤ ∑ _ ∈ activeNodes meshE7, (3 * (1 / 2) : ℝ) := Finset.sum_le_sum hstep
      _ = ((activeNodes meshE7).card : ℝ) * (3 * (1 / 2)) := by simp
      _ ≤ 7 * (3 * (1 / 2)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
      _ = 21 / 2 := by norm_num
  have hRHS_bd : (∑ k ∈ continuumElements meshE7,
      (energyStoredElemIndicator meshE7 (phiArctan 5 20) meshE7ExtY k +
        energyExtElemIndicator meshE7 meshE7ExtF meshE7ExtY 10 k)) ≤ 21 / 2 + 50 := by
    rw [Finset.sum_add_distrib]
    have hE_sum : (∑ k ∈ continuumElements meshE7,
        energyExtElemIndicator meshE7 meshE7ExtF meshE7ExtY 10 k) = 50 := by
      rw [hcont_el,
        Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
        Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
        Finset.sum_insert (by simp [Fin.ext_iff, e7K_val]),
        Finset.sum_singleton,
        hext_k_zero (e7K 0) (by simp), hext_k_zero (e7K 5) (by simp),
        hext_k_zero (e7K 6) (by simp), hext_1]
      ring
    linarith [hS_bd]
  have hExt_diff : atomExtPairing 12 meshE7ExtF
        (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) -
      qcExtPairing meshE7 meshE7ExtF (fun x ↦ meshE7ExtY x - 10 * x) = 100 := by
    have hproj_eq : atomExtPairing 12 meshE7ExtF
          (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) =
        atomExtPairing 12 meshE7ExtF u0 := by
      let C := -(atomSpacing 12 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((12 : ℕ) : ℤ),
        (meshE7ExtY ((ℓ : ℝ) * atomSpacing 12) - 10 * ((ℓ : ℝ) * atomSpacing 12)))
      have hper1 :
          Function.Periodic (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) 1 := by
        obtain ⟨w, hw, hpw⟩ := (isAtomisticDeform_def 12 10 _).mp
          (isAtomisticDeform_projDeformQCToAtom hy)
        rw [show (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) = w from
          funext fun x ↦ by rw [hpw x]; ring]
        exact hw.periodic
      have hper_u0 : Function.Periodic u0 1 := by
        have heq : u0 = qcInterp meshE7 meshE7ExtG := funext hu_eq
        rw [heq]; exact periodic_qcInterp meshE7 meshE7ExtG_periodic
      have hf_disc := (isAtomisticDisp_iff_isDiscreteAtomDisp hf.interp_eq).mp hf
      rw [atomExtPairing_eq_sum h12 hf.periodic hper1,
        atomExtPairing_eq_sum h12 hf.periodic hper_u0, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hterm : ∀ ℓ ∈ Finset.Icc (1 : ℤ) ((12 : ℕ) : ℤ),
          atomSpacing 12 * atomVec 12 meshE7ExtF ℓ *
              atomVec 12 (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) ℓ -
            atomSpacing 12 * atomVec 12 meshE7ExtF ℓ * atomVec 12 u0 ℓ =
          C * (atomSpacing 12 * atomVec 12 meshE7ExtF ℓ) := fun ℓ _ ↦ by
        simp only [atomVec_apply, projDeformQCToAtom_eq_atomInterp_sub, atomInterp_atom h12 _ ℓ]
        dsimp only [C, u0]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, hf_disc.sum_zero,
        mul_zero]
    have ha_val : atomExtPairing 12 meshE7ExtF u0 = 400 := by
      have hper_u0 : Function.Periodic u0 1 := by
        have heq : u0 = qcInterp meshE7 meshE7ExtG := funext hu_eq
        rw [heq]; exact periodic_qcInterp meshE7 meshE7ExtG_periodic
      rw [atomExtPairing_eq_sum h12 hf.periodic hper_u0]
      have h12_set : (Finset.Icc (1 : ℤ) ((12 : ℕ) : ℤ)) =
          (Finset.range 12).image (fun i : ℕ ↦ (i : ℤ) + 1) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
        · intro hz; exact ⟨(z - 1).toNat, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [h12_set, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      have hterm : ∀ i ∈ Finset.range 12,
          atomSpacing 12 * atomVec 12 meshE7ExtF ((i : ℤ) + 1) *
              atomVec 12 u0 ((i : ℤ) + 1) =
            atomSpacing 12 * g ((((i : ℤ) + 1 : ℤ) : ℝ) * atomSpacing 12) := fun i _ ↦ by
        simp only [atomVec_apply, g]; push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [hg_at]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [atomSpacing_def]
    have hq_val : qcExtPairing meshE7 meshE7ExtF u0 = 300 := by
      have hper_u0 : Function.Periodic u0 1 := by
        have heq : u0 = qcInterp meshE7 meshE7ExtG := funext hu_eq
        rw [heq]; exact periodic_qcInterp meshE7 meshE7ExtG_periodic
      have hg_per : Function.Periodic g 1 := fun t ↦ by
        simp only [g, hf.periodic t, hper_u0 t]
      have hsum := qcExtPairing_eq_elem_sum meshE7 hg_per
      rw [qcExtPairing_def] at hsum ⊢
      simp only [mul_one] at hsum
      change ∫ x in (0 : ℝ)..1, qcInterp meshE7 g x = 300
      rw [hsum]
      rw [sum_fin7_e7K]
      simp only [hg_nodes, Fin.val_castSucc, Fin.val_succ, e7K_val]
      simp only [meshE7_nodes_at, Fin.val_castSucc, Fin.val_succ, e7K_val]
      norm_num
    rw [hproj_eq, ha_val, hq_val]; norm_num
  have hS_diff_bd :=
    (abs_atomStoredEnergy_proj_sub_qcStoredEnergy_le meshE7 meshE7_atomInteriorAligned
      (phiArctan 5 20) hy).trans hS_bd
  have hLHS : 100 - 21 / 2 ≤
      |atomTotalEnergy 12 (phiArctan 5 20) 10 meshE7ExtF
          (projDeformQCToAtom 12 10 meshE7ExtY) -
        qcTotalEnergy meshE7 (phiArctan 5 20) 10 meshE7ExtF meshE7ExtY| := by
    rw [atomTotalEnergy_def, qcTotalEnergy_def,
      show (atomStoredEnergy 12 (phiArctan 5 20) (projDeformQCToAtom 12 10 meshE7ExtY) -
          atomExtPairing 12 meshE7ExtF
            (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x)) -
          (qcStoredEnergy meshE7 (phiArctan 5 20) meshE7ExtY -
            qcExtPairing meshE7 meshE7ExtF (fun x ↦ meshE7ExtY x - 10 * x)) =
        (atomStoredEnergy 12 (phiArctan 5 20) (projDeformQCToAtom 12 10 meshE7ExtY) -
          qcStoredEnergy meshE7 (phiArctan 5 20) meshE7ExtY) -
          (atomExtPairing 12 meshE7ExtF
              (fun x ↦ projDeformQCToAtom 12 10 meshE7ExtY x - 10 * x) -
            qcExtPairing meshE7 meshE7ExtF (fun x ↦ meshE7ExtY x - 10 * x)) by ring,
      hExt_diff]
    have htri := abs_sub_abs_le_abs_sub
      (100 : ℝ) (atomStoredEnergy 12 (phiArctan 5 20) (projDeformQCToAtom 12 10 meshE7ExtY) -
        qcStoredEnergy meshE7 (phiArctan 5 20) meshE7ExtY)
    rw [abs_sub_comm, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at htri
    rw [abs_sub_comm] at hS_diff_bd
    linarith [hS_diff_bd, htri, abs_sub_comm (100 : ℝ)
      (atomStoredEnergy 12 (phiArctan 5 20) (projDeformQCToAtom 12 10 meshE7ExtY) -
        qcStoredEnergy meshE7 (phiArctan 5 20) meshE7ExtY)]
  linarith [hRHS_bd, hLHS]

end Papers.arxiv_1112_5480

end
