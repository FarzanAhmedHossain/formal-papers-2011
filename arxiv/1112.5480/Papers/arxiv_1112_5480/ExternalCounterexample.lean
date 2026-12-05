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

public import Papers.arxiv_1112_5480.ExternalResidual

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for External-Force Residual Theorem 5

Formalizes the two-part counterexample `externalResidual_paperFormula_counterexample` to the
literal Theorem 5 estimator formula (Section 3.3, Eq. (3.51)) in Hao Wang,
*A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
(`arXiv:1112.5480v1`, Section 3.3, lines 1317–1333), under standard Lean axioms.

## Main declarations

* `externalResidual_paperFormula_counterexample`: counterexample on genuine `QCMesh 16` / `QCMesh 8`
  and `IsAtomisticDisp` functions refuting (1) the missing 4-term Cauchy–Schwarz factor and
  `\hat{h}_{k+1}` indexing, and (2) the degree-4 boundary term.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.3,
  Theorem 5 (lines 1317–1333).

## Formalization Notes

* `externalResidual_paperFormula_counterexample` establishes the discrepancies in the literal
  estimator of lines 1322–1333, paired with the sharp repaired estimate
  `dualH1Norm_externalForceResidual_le` in `ExternalResidual.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private lemma externalForceResidual_smul {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (c : ℝ) (v : ℝ → ℝ) :
    externalForceResidual M f (fun x ↦ c * v x) = c * externalForceResidual M f v := by
  have hq : projAtomToQC M (fun x ↦ c * v x) = fun x ↦ c * projAtomToQC M v x := funext fun x ↦ by
    simp only [projAtomToQC_apply, qcInterp_smul, ← mul_assoc]
    have hs : (∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * c *
        v (M.nodes j.succ)) = c * ∑ j : Fin M.K, (1 / 2) *
        (qcNextNode M j - M.nodes j.castSucc) * v (M.nodes j.succ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  rw [externalForceResidual_def, externalForceResidual_def, hq, qcExtPairing_def, qcExtPairing_def,
    atomExtPairing_def, atomExtPairing_def]
  have hqc_eq : (fun x ↦ qcInterp M (fun t ↦ f t * (c * projAtomToQC M v t)) x) =
      fun x ↦ c * qcInterp M (fun t ↦ f t * projAtomToQC M v t) x := funext fun x ↦ by
    rw [show (fun t ↦ f t * (c * projAtomToQC M v t)) =
      fun t ↦ c * (f t * projAtomToQC M v t) from funext fun _ ↦ by ring, qcInterp_smul]
  have ha_eq : (fun x ↦ atomInterp N (fun t ↦ f t * (c * v t)) x) =
      fun x ↦ c * atomInterp N (fun t ↦ f t * v t) x := funext fun x ↦ by
    rw [show (fun t ↦ f t * (c * v t)) = fun t ↦ c * (f t * v t) from funext fun _ ↦ by ring,
      atomInterp_smul]
  rw [hqc_eq, ha_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private def finModVec {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) (ℓ : ℤ) : ℝ :=
  ub ⟨(ℓ % (N : ℤ)).toNat, by
    have := Int.emod_nonneg ℓ (Int.natCast_ne_zero.mpr hN.ne')
    have := Int.emod_lt_of_pos ℓ (Int.natCast_pos.mpr hN); omega⟩

private def finModFn {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) : ℝ → ℝ :=
  atomInterp N (fun x ↦ finModVec hN ub ⌊x / atomSpacing N⌋)

private lemma finModVec_periodic {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) (ℓ : ℤ) :
    finModVec hN ub (ℓ + (N : ℤ)) = finModVec hN ub ℓ := by
  simp only [finModVec, Int.add_emod_right]

private lemma finModFn_atom {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) (ℓ : ℤ) :
    finModFn hN ub ((ℓ : ℝ) * atomSpacing N) = finModVec hN ub ℓ := by
  rw [finModFn, atomInterp_atom hN, mul_div_cancel_right₀ _ (atomSpacing_pos hN).ne',
    Int.floor_intCast]

private lemma finModFn_p1 {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) :
    atomInterp N (finModFn hN ub) = finModFn hN ub := funext fun x ↦ by
  rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    endpointAffineInterp_apply, finModFn_atom, finModFn_atom]
  conv_rhs => rw [finModFn, atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne',
    endpointAffineInterp_apply, mul_div_cancel_right₀ _ (atomSpacing_pos hN).ne',
    mul_div_cancel_right₀ _ (atomSpacing_pos hN).ne', Int.floor_intCast, Int.floor_intCast]

private lemma finModFn_periodic {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ) :
    Function.Periodic (finModFn hN ub) 1 := fun x ↦ by
  let ℓ : ℤ := ⌊x / atomSpacing N⌋
  have hfl : ⌊(x + 1) / atomSpacing N⌋ = ℓ + (N : ℤ) := by
    rw [show (x + 1) / atomSpacing N = x / atomSpacing N + (N : ℤ) by
      rw [atomSpacing_def, div_inv_eq_mul, div_inv_eq_mul]; push_cast; ring, Int.floor_add_intCast]
  have h1 : ((ℓ + (N : ℤ) : ℤ) : ℝ) * atomSpacing N = (ℓ : ℝ) * atomSpacing N + 1 := by
    push_cast; rw [add_mul, mul_atomSpacing_cancel hN]
  have h2 : ((ℓ + (N : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N =
      ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N + 1 := by
    push_cast; rw [add_right_comm, add_mul, mul_atomSpacing_cancel hN]
  conv_lhs => rw [← finModFn_p1 hN ub, atomInterp_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne', hfl, endpointAffineInterp_apply, h1, h2]
  have ha : finModFn hN ub ((ℓ : ℝ) * atomSpacing N + 1) =
      finModFn hN ub ((ℓ : ℝ) * atomSpacing N) := by
    rw [← h1, finModFn_atom, finModFn_atom, finModVec_periodic]
  have hb : finModFn hN ub (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N + 1) =
      finModFn hN ub (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) := by
    have heq : (ℓ + (N : ℤ) + 1 : ℤ) = (ℓ + 1) + (N : ℤ) := by omega
    rw [← h2, finModFn_atom, finModFn_atom, heq, finModVec_periodic]
  rw [show x + 1 - ((ℓ : ℝ) * atomSpacing N + 1) = x - (ℓ : ℝ) * atomSpacing N by ring,
    show ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N + 1 - ((ℓ : ℝ) * atomSpacing N + 1) =
      ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N - (ℓ : ℝ) * atomSpacing N by ring, ha, hb]
  conv_rhs => rw [← finModFn_p1 hN ub, atomInterp_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hN.ne', endpointAffineInterp_apply]

private lemma sum_Icc_int_eq_sum_range_add_one (N : ℕ) (φ : ℤ → ℝ) :
    (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), φ ℓ) = ∑ k ∈ Finset.range N, φ ((k : ℤ) + 1) := by
  rw [show Finset.Icc (1 : ℤ) (N : ℤ) = (Finset.range N).image (fun k : ℕ ↦ (k : ℤ) + 1) by
    ext z; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro hz; refine ⟨(z - 1).toNat, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]

private lemma isAtomisticDisp_finModFn {N : ℕ} (hN : 0 < N) (ub : Fin N → ℝ)
    (hsum : (∑ k ∈ Finset.range N, ub ⟨(k + 1) % N, Nat.mod_lt _ hN⟩) = 0) :
    IsAtomisticDisp N (finModFn hN ub) := by
  refine (isAtomisticDisp_iff_isDiscreteAtomDisp (finModFn_p1 hN ub)).mpr ⟨hN, fun ℓ ↦ by
    simp only [atomVec_apply, finModFn_atom, finModVec_periodic], ?_⟩
  rw [sum_Icc_int_eq_sum_range_add_one]
  have hterm : ∀ k ∈ Finset.range N,
      atomVec N (finModFn hN ub) ((k : ℤ) + 1) = ub ⟨(k + 1) % N, Nat.mod_lt _ hN⟩ :=
    fun k _ ↦ by
      rw [atomVec_apply, finModFn_atom]; dsimp only [finModVec]; apply congrArg ub; ext; dsimp only
      have h1 : (0 : ℤ) ≤ ((k : ℤ) + 1) % (N : ℤ) :=
        Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN.ne')
      zify; rw [Int.toNat_of_nonneg h1]
  rw [Finset.sum_congr rfl hterm, hsum, mul_zero]

private def nodes16 : Fin 5 → ℝ := ![0, 11 / 16, 12 / 16, 13 / 16, 1]

private def mesh16 : QCMesh 16 where
  hN := by decide
  K := 4
  hK := by decide
  nodes := nodes16
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodes16]
  period_eq := by norm_num [nodes16]
  δ := 5 / 32
  two_atomSpacing_lt_δ := by norm_num [atomSpacing_def]
  neg_one_lt_nodes_zero := by norm_num [nodes16]
  neg_δ_lt_nodes_zero := by norm_num [nodes16]
  nodes_zero_le_zero := by norm_num [nodes16]
  M := 1
  La := ![⟨1, by decide⟩]
  Ra := ![⟨3, by decide⟩]
  La_lt_Ra := fun i ↦ by fin_cases i; decide
  Ra_lt_La := fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  δ_le_nodes_La := fun i ↦ by fin_cases i; norm_num [nodes16]
  nodes_Ra_le_one_sub_δ := fun i ↦ by fin_cases i; norm_num [nodes16]
  atom_subinterval_width := fun i ↦ by fin_cases i; norm_num [nodes16, atomSpacing_def]
  atom_mem_nodes := fun i ℓ hℓ ↦ by
    fin_cases i; norm_num [nodes16, atomSpacing_def] at hℓ
    have h12 : ℓ = 12 := by
      have h1 : (11 : ℤ) < ℓ := by exact_mod_cast (by linarith [hℓ.1] : (11 : ℝ) < (ℓ : ℝ))
      have h2 : ℓ < (13 : ℤ) := by exact_mod_cast (by linarith [hℓ.2] : (ℓ : ℝ) < (13 : ℝ))
      omega
    subst h12; exact ⟨⟨2, by decide⟩, by norm_num [nodes16, atomSpacing_def]⟩
  continuum_elem_len := fun k hk ↦ by
    fin_cases k
    · norm_num [nodes16, atomSpacing_def]
    · exact absurd (by decide : (1 : ℕ) ≤ 1 ∧ 1 + 1 ≤ 3) (hk 0)
    · exact absurd (by decide : (1 : ℕ) ≤ 2 ∧ 2 + 1 ≤ 3) (hk 0)
    · norm_num [nodes16, atomSpacing_def]

private lemma mesh16_K : mesh16.K = 4 := rfl
private lemma mesh16_M : mesh16.M = 1 := rfl
private lemma mesh16_La : mesh16.La = ![⟨1, by decide⟩] := rfl
private lemma mesh16_Ra : mesh16.Ra = ![⟨3, by decide⟩] := rfl
private lemma mesh16_nodes (j : Fin (mesh16.K + 1)) :
    mesh16.nodes j = nodes16 j := rfl

private lemma nodes16_eq (i : Fin 5) :
    nodes16 i = match i.val with
      | 0 => 0 | 1 => 11 / 16 | 2 => 12 / 16 | 3 => 13 / 16 | _ => 1 := by
  fin_cases i <;> rfl

private lemma mesh16_nodes_at (j : Fin (mesh16.K + 1)) :
    mesh16.nodes j = match j.val with
      | 0 => 0 | 1 => 11 / 16 | 2 => 12 / 16 | 3 => 13 / 16 | _ => 1 :=
  (mesh16_nodes j).trans (nodes16_eq j)

private lemma mesh16_atomInteriorAligned : mesh16.AtomInteriorAligned :=
  (QCMesh.atomInteriorAligned_def mesh16).mpr fun i k h1 h2 ↦ by
  have hi0 : i.val = 0 := by have := lt_of_lt_of_eq i.isLt (by rw [mesh16_M]); omega
  have hi : i = ⟨0, by rw [mesh16_M]; decide⟩ := Fin.ext hi0
  have hLa_val : (mesh16.La i).val = 1 := by rw [hi, mesh16_La]; rfl
  have hRa_val : (mesh16.Ra i).val = 3 := by rw [hi, mesh16_Ra]; rfl
  have hk2 : k.val = 2 := by omega
  have hk : k = ⟨2, by rw [mesh16_K]; decide⟩ := Fin.ext hk2
  rw [hk, mesh16_nodes_at]
  exact ⟨12, by norm_num [atomSpacing_def]⟩

private lemma mesh16_nextNode (j : Fin mesh16.K) :
    qcNextNode mesh16 j = match j.val with
      | 0 => 12 / 16 | 1 => 13 / 16 | 2 => 1 | _ => 11 / 16 + 1 := by
  rw [qcNextNode_def]
  have hj : j.val < 4 := lt_of_lt_of_eq j.isLt (by rw [mesh16_K])
  by_cases h0 : j.val = 0
  · rw [dite_eq_left (lt_of_lt_of_eq (by omega : j.val + 1 < 4) mesh16_K.symm),
      mesh16_nodes_at, Fin.val_mk, h0]; norm_num
  · by_cases h1 : j.val = 1
    · rw [dite_eq_left (lt_of_lt_of_eq (by omega : j.val + 1 < 4) mesh16_K.symm),
        mesh16_nodes_at, Fin.val_mk, h1]; norm_num
    · by_cases h2 : j.val = 2
      · rw [dite_eq_left (lt_of_lt_of_eq (by omega : j.val + 1 < 4) mesh16_K.symm),
          mesh16_nodes_at, Fin.val_mk, h2]; norm_num
      · have h3 : j.val = 3 := by omega
        rw [dite_eq_right (fun hc ↦ absurd (lt_of_lt_of_eq hc mesh16_K) (by omega)),
          mesh16_nodes_at, Fin.val_mk, h3]; norm_num

private lemma mesh16_refinedNodes :
    refinedCount mesh16 = 16 ∧
      ∀ p : Fin (refinedCount mesh16 + 1), refinedNodes mesh16 p = (p.val : ℝ) / 16 := by
  let r16 : Fin 17 → ℝ := fun i ↦ (i.val : ℝ) / 16
  have hr16 : StrictMono r16 :=
    fun _ _ h ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)
  have hrng : Set.range (refinedNodes mesh16) = Set.range r16 := by
    ext x; rw [mem_range_refinedNodes_iff]; constructor
    · rintro (⟨k, rfl⟩ | ⟨ℓ, rfl, hx⟩)
      · rw [mesh16_nodes_at]; split
        · exact ⟨⟨0, by decide⟩, by norm_num [r16]⟩
        · exact ⟨⟨11, by decide⟩, by norm_num [r16]⟩
        · exact ⟨⟨12, by decide⟩, by norm_num [r16]⟩
        · exact ⟨⟨13, by decide⟩, by norm_num [r16]⟩
        · exact ⟨⟨16, by decide⟩, by norm_num [r16]⟩
      · rw [mesh16_nodes_at] at hx; rw [atomSpacing_def] at hx; simp only [Fin.val_zero] at hx
        have h0 : 0 ≤ ℓ := by
          exact_mod_cast (mul_nonneg_iff_left_nonneg_of_pos
            (by norm_num : (0 : ℝ) < (16 : ℝ)⁻¹)).mp hx.1
        have h16 : ℓ ≤ 16 := by
          exact_mod_cast (by linarith [hx.2] : (ℓ : ℝ) ≤ (16 : ℝ))
        refine ⟨⟨ℓ.toNat, by omega⟩, ?_⟩
        simp only [r16, atomSpacing_def]
        have heq : ((ℓ.toNat : ℕ) : ℝ) = (ℓ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [heq]; ring
    · rintro ⟨i, rfl⟩; right
      refine ⟨(i.val : ℤ), by simp [r16, atomSpacing_def]; ring, ?_⟩
      rw [mesh16_nodes_at]; simp only [Fin.val_zero]
      refine ⟨by norm_num [r16]; positivity, ?_⟩
      dsimp only [r16]; rw [zero_add, div_le_one (by norm_num)]
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  obtain ⟨hcnt, hfn⟩ := refinedCount_and_refinedNodes_eq_of_range_eq mesh16 hr16 hrng
  exact ⟨hcnt, fun p ↦ by rw [hfn p]⟩

private lemma mesh16_qcNodeRefinedIdx (k : Fin (mesh16.K + 1)) :
    (qcNodeRefinedIdx mesh16 k).val = match k.val with
      | 0 => 0 | 1 => 11 | 2 => 12 | 3 => 13 | _ => 16 := by
  have h := refinedNodes_qcNodeRefinedIdx mesh16 k
  rw [mesh16_refinedNodes.2, mesh16_nodes_at] at h
  replace h := congrArg (· * (16 : ℝ)) h
  rw [div_mul_cancel₀ _ (by norm_num)] at h
  have hk : k.val < 5 := lt_of_lt_of_eq k.isLt (by rw [mesh16_K])
  have hval : ((qcNodeRefinedIdx mesh16 k).val : ℝ) = (match k.val with
      | 0 => (0 : ℕ) | 1 => 11 | 2 => 12 | 3 => 13 | _ => 16 : ℕ) := by
    interval_cases k.val <;> (norm_num at h ⊢; exact h)
  exact_mod_cast hval

private lemma mesh16_continuumElements :
    continuumElements mesh16 = {⟨0, by decide⟩, ⟨3, by decide⟩} := by
  ext k; simp only [mem_continuumElements_iff, QCMesh.isContinuumElem_def, QCMesh.isAtomElem_def,
    mesh16_M, mesh16_La, mesh16_Ra, Finset.mem_insert, Finset.mem_singleton]
  fin_cases k <;> simp

private lemma mesh16_elemRefinedSubcells (k : Fin mesh16.K) :
    elemRefinedSubcells mesh16 k = match k.val with
      | 0 => 11 | 1 => 1 | 2 => 1 | _ => 3 := by
  rw [elemRefinedSubcells_def, mesh16_qcNodeRefinedIdx k.succ, mesh16_qcNodeRefinedIdx k.castSucc,
    Fin.val_succ, Fin.val_castSucc]
  have hk : k.val < 4 := lt_of_lt_of_eq k.isLt (by rw [mesh16_K])
  interval_cases k.val <;> rfl

private lemma mesh16_hatHSq_zero :
    hatHSq mesh16 ⟨0, by rw [mesh16_K]; decide⟩ = 9 / 16 := by
  rw [hatHSq_def, mesh16_elemRefinedSubcells, mesh16_nodes_at, mesh16_nodes_at]
  norm_num [atomSpacing_def]

private lemma mesh16_hatHSq_one :
    hatHSq mesh16 ⟨1, by rw [mesh16_K]; decide⟩ = 1 / 64 := by
  rw [hatHSq_def, mesh16_elemRefinedSubcells, mesh16_nodes_at, mesh16_nodes_at]
  norm_num [atomSpacing_def]

private lemma mesh16_tildeH_zero :
    tildeH mesh16 ⟨0, by rw [mesh16_K]; decide⟩ = 11 / 32 := by
  rw [tildeH_def, mesh16_elemRefinedSubcells]; norm_num [atomSpacing_def]

private lemma mesh16_tildeH_three :
    tildeH mesh16 ⟨3, by rw [mesh16_K]; decide⟩ = 3 / 32 := by
  rw [tildeH_def, mesh16_elemRefinedSubcells]; norm_num [atomSpacing_def]

private lemma mesh16_part1_witness :
    ∃ (N : ℕ) (M : QCMesh N) (f : ℝ → ℝ), M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      (∑ k ∈ continuumElements M,
        ((1 / 128) * ((atomSpacing N) ^ 3 *
            (atomStrain N (atomVec N f) (nodeAtomIndex M k.castSucc + 1)) ^ 2 +
            (atomSpacing N) ^ 3 *
            (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) ^ 2 +
          (tildeH M k) ^ 2 *
            (∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) +
          (1 / 64) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
            (hatHSq M (if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩)) ^ 2 *
            (∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
          (hatHSq M (if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩)) ^ 2 *
            (∑ e ∈ elemRefinedEdges M k,
              refinedStep M e * (refinedFirstDeriv M f e) ^ 2))) <
        (dualH1Norm N (externalForceResidual M f)) ^ 2 := by
  let fv : Fin 16 → ℝ := ![2, 1, 0, 0, 0, 0, 0, 0, 0, -1, -2, -4, -2, 2, 2, 2]
  let vv : Fin 16 → ℝ :=
    ![55, 45, 35, 25, 15, 5, -5, -15, -25, -35, -45, -55, -33, -11, 11, 33]
  have h16p : 0 < (16 : ℕ) := by decide
  let f : ℝ → ℝ := finModFn h16p fv
  let v : ℝ → ℝ := finModFn h16p vv
  have hf_per : Function.Periodic f 1 := finModFn_periodic h16p fv
  have hv_per : Function.Periodic v 1 := finModFn_periodic h16p vv
  have hf_val (ℓ : ℤ) : f ((ℓ : ℝ) * atomSpacing 16) = finModVec h16p fv ℓ :=
    finModFn_atom h16p fv ℓ
  have hv_val (ℓ : ℤ) : v ((ℓ : ℝ) * atomSpacing 16) = finModVec h16p vv ℓ :=
    finModFn_atom h16p vv ℓ
  have hf_disp : IsAtomisticDisp 16 f :=
    isAtomisticDisp_finModFn h16p fv (by norm_num [Finset.sum_range_succ, fv])
  have hv_disp : IsAtomisticDisp 16 v :=
    isAtomisticDisp_finModFn h16p vv (by norm_num [Finset.sum_range_succ, vv])
  have hfn : ∀ j : Fin (mesh16.K + 1),
      f (mesh16.nodes j) = match j.val with
        | 0 => 2 | 1 => -4 | 2 => -2 | 3 => 2 | _ => 2 := fun j ↦ by
    have hj : j.val < 5 := lt_of_lt_of_eq j.isLt (by rw [mesh16_K])
    interval_cases h : j.val
    · rw [mesh16_nodes_at, h]; simpa [finModVec, fv] using hf_val 0
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, fv] using hf_val 11
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, fv] using hf_val 12
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, fv] using hf_val 13
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, fv] using hf_val 16
  have hvn : ∀ j : Fin (mesh16.K + 1),
      v (mesh16.nodes j) = match j.val with
        | 0 => 55 | 1 => -55 | 2 => -33 | 3 => -11 | _ => 55 := fun j ↦ by
    have hj : j.val < 5 := lt_of_lt_of_eq j.isLt (by rw [mesh16_K])
    interval_cases h : j.val
    · rw [mesh16_nodes_at, h]; simpa [finModVec, vv] using hv_val 0
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, vv] using hv_val 11
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, vv] using hv_val 12
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, vv] using hv_val 13
    · rw [mesh16_nodes_at, h]
      simpa [atomSpacing_def, div_eq_mul_inv, finModVec, vv] using hv_val 16
  have hv_norm_sq : (atomH1Norm 16 v) ^ 2 = 56320 := by
    rw [atomH1Norm_eq_atomL2Norm h16p v, atomL2Norm_def, atomL2NormSq_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _)),
      sum_Icc_int_eq_sum_range_add_one]
    simp_rw [atomStrain_apply, atomVec_apply, hv_val,
      show ∀ k : ℕ, ((k : ℤ) + 1 - 1) = (k : ℤ) from fun _ ↦ by omega]
    norm_num [Finset.sum_range_succ, finModVec, vv, atomSpacing_def]
  have hres_val : externalForceResidual mesh16 f v = 185 / 2 := by
    have hsum4 : ∀ G : Fin mesh16.K → ℝ,
        (∑ j : Fin mesh16.K, G j) =
          G ⟨0, by rw [mesh16_K]; decide⟩ + G ⟨1, by rw [mesh16_K]; decide⟩ +
          G ⟨2, by rw [mesh16_K]; decide⟩ + G ⟨3, by rw [mesh16_K]; decide⟩ := fun G ↦ by
      have hs : (∑ j : Fin mesh16.K, G j) = ∑ m ∈ Finset.range 4,
          if h : m < mesh16.K then G ⟨m, h⟩ else 0 :=
        Finset.sum_bij (fun j _ ↦ j.val)
          (fun j _ ↦ Finset.mem_range.mpr (lt_of_lt_of_eq j.isLt (by rw [mesh16_K])))
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_eq (Finset.mem_range.mp hm) (by rw [mesh16_K])⟩,
            Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by rw [dite_eq_left j.isLt])
      rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [dite_eq_left (show (0 : ℕ) < mesh16.K by rw [mesh16_K]; decide),
        dite_eq_left (show (1 : ℕ) < mesh16.K by rw [mesh16_K]; decide),
        dite_eq_left (show (2 : ℕ) < mesh16.K by rw [mesh16_K]; decide),
        dite_eq_left (show (3 : ℕ) < mesh16.K by rw [mesh16_K]; decide)]
    have hCv : (∑ j : Fin mesh16.K, (1 / 2) * (qcNextNode mesh16 j - mesh16.nodes j.castSucc) *
        v (mesh16.nodes j.succ)) = 0 := by
      rw [hsum4]; simp_rw [mesh16_nextNode, hvn, mesh16_nodes_at]; norm_num
    have hproj : projAtomToQC mesh16 v = qcInterp mesh16 v := funext fun x ↦ by
      rw [projAtomToQC_apply, hCv, sub_zero]
    have hq1 : (∑ j : Fin mesh16.K, (1 / 2) * (qcNextNode mesh16 j - mesh16.nodes j.castSucc) *
        f (mesh16.nodes j.succ) * v (mesh16.nodes j.succ)) = 132 := by
      rw [hsum4]; simp_rw [mesh16_nextNode, hfn, hvn, mesh16_nodes_at]; norm_num
    have ha1 : (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((16 : ℕ) : ℤ),
        atomSpacing 16 * atomVec 16 f ℓ * atomVec 16 v ℓ) = 79 / 2 := by
      rw [sum_Icc_int_eq_sum_range_add_one]; simp_rw [atomVec_apply, hf_val, hv_val]
      norm_num [Finset.sum_range_succ, finModVec, fv, vv, atomSpacing_def]
    rw [externalForceResidual_def, hproj,
      qcExtPairing_eq_sum mesh16 hf_per (periodic_qcInterp mesh16 hv_per)]
    have hq_nodes : ∀ j : Fin mesh16.K,
        qcInterp mesh16 v (mesh16.nodes j.succ) = v (mesh16.nodes j.succ) :=
      fun j ↦ qcInterp_node_periodic mesh16 hv_per j.succ
    simp_rw [hq_nodes, hq1, atomExtPairing_eq_sum h16p hf_per hv_per, ha1]
    norm_num
  have hdual_lb : (6845 / 45056 : ℝ) ≤ (dualH1Norm 16 (externalForceResidual mesh16 f)) ^ 2 := by
    have hv_pos : 0 < atomH1Norm 16 v := by
      rw [← sq_lt_sq₀ (by norm_num) (atomH1Norm_nonneg _ _), hv_norm_sq]; norm_num
    let vn : ℝ → ℝ := fun x ↦ (atomH1Norm 16 v)⁻¹ * v x
    have hvn_disp : IsAtomisticDisp 16 vn := hv_disp.smul _
    have hvn_norm : atomH1Norm 16 vn ≤ 1 := by
      rw [atomH1Norm_eq_atomL2Norm h16p vn, atomL2Norm_def, atomL2NormSq_def]
      have heq : (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((16 : ℕ) : ℤ),
          atomSpacing 16 * (atomStrain 16 (atomVec 16 vn) ℓ) ^ 2) =
          (atomH1Norm 16 v)⁻¹ ^ 2 * (atomH1Norm 16 v) ^ 2 := by
        have hv2 : (atomH1Norm 16 v) ^ 2 =
            ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((16 : ℕ) : ℤ),
              atomSpacing 16 * (atomStrain 16 (atomVec 16 v) ℓ) ^ 2 := by
          rw [atomH1Norm_eq_atomL2Norm h16p v, atomL2Norm_def, atomL2NormSq_def,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _))]
        rw [hv2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp only [vn, atomStrain_apply, atomVec_apply]; ring
      rw [heq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hv_pos.ne'), Real.sqrt_one]
    have hres_vn : externalForceResidual mesh16 f vn = (185 / 2) / atomH1Norm 16 v := by
      rw [externalForceResidual_smul, hres_val]; ring
    have hbdd : BddAbove { r : ℝ | ∃ w : ℝ → ℝ, IsAtomisticDisp 16 w ∧ atomH1Norm 16 w ≤ 1 ∧
        externalForceResidual mesh16 f w = r } := by
      let C := extResidualTerm1 mesh16 f + extResidualTerm2 mesh16 f +
        extResidualTerm3 mesh16 f + extResidualTerm4 mesh16 f
      have hC : 0 ≤ C := add_nonneg (add_nonneg (add_nonneg (extResidualTerm1_nonneg mesh16 f)
        (extResidualTerm2_nonneg mesh16 f)) (extResidualTerm3_nonneg mesh16 f))
        (extResidualTerm4_nonneg mesh16 f)
      exact ⟨C, fun r ⟨w, hw, hw1, hwr⟩ ↦ hwr ▸
        (externalForceResidual_le_sum mesh16 mesh16_atomInteriorAligned hf_disp hw).trans
          (mul_le_of_le_one_right hC hw1)⟩
    have hmem := le_csSup hbdd ⟨vn, hvn_disp, hvn_norm, rfl⟩
    rw [← dualH1Norm_def, hres_vn] at hmem
    have hpos_r : 0 ≤ (185 / 2 : ℝ) / atomH1Norm 16 v := div_nonneg (by norm_num) hv_pos.le
    have hsq_mem := pow_le_pow_left₀ hpos_r hmem 2
    rw [div_pow, hv_norm_sq] at hsq_mem; linarith
  have hnodes16 := mesh16_refinedNodes.2
  have hstep16 : ∀ e : Fin (refinedCount mesh16), refinedStep mesh16 e = 1 / 16 := fun e ↦ by
    rw [refinedStep_apply, hnodes16, hnodes16]; simp [Nat.cast_add]; ring
  have hdstep16 : ∀ j : Fin (refinedCount mesh16), refinedDualStep mesh16 j = 1 / 16 := fun j ↦ by
    rw [refinedDualStep_eq_avg_refinedStep, hstep16, hstep16]; ring
  have hna0 : nodeAtomIndex mesh16 ⟨0, by rw [mesh16_K]; decide⟩ = 0 := by
    rw [nodeAtomIndex_def, mesh16_nodes_at]; norm_num [atomSpacing_def]
  have hna1 : nodeAtomIndex mesh16 ⟨1, by rw [mesh16_K]; decide⟩ = 11 := by
    rw [nodeAtomIndex_def, mesh16_nodes_at]; norm_num [atomSpacing_def]
  have hna3 : nodeAtomIndex mesh16 ⟨3, by rw [mesh16_K]; decide⟩ = 13 := by
    rw [nodeAtomIndex_def, mesh16_nodes_at]; norm_num [atomSpacing_def]
  have hna4 : nodeAtomIndex mesh16 ⟨4, by rw [mesh16_K]; decide⟩ = 16 := by
    rw [nodeAtomIndex_def, mesh16_nodes_at]; norm_num [atomSpacing_def]
  have hf1_eq (e : Fin (refinedCount mesh16)) :
      refinedFirstDeriv mesh16 f e =
        16 * (finModVec h16p fv (e.val + 1) - finModVec h16p fv e.val) := by
    rw [refinedFirstDeriv_apply, endpointSlope_apply, hnodes16, hnodes16,
      Fin.val_castSucc, Fin.val_succ]
    have h0 : f ((e.val : ℝ) / 16) = finModVec h16p fv e.val := by
      simpa [atomSpacing_def, div_eq_mul_inv] using hf_val e.val
    have h1 : f (((e.val + 1 : ℕ) : ℝ) / 16) = finModVec h16p fv (e.val + 1) := by
      simpa [Nat.cast_add, Nat.cast_one, atomSpacing_def, div_eq_mul_inv] using
        hf_val ((e.val : ℤ) + 1)
    rw [h0, h1, Nat.cast_add, Nat.cast_one]; ring
  have hf2_eq : ∀ j : Fin (refinedCount mesh16),
      refinedSecondDeriv mesh16 f j = 256 * (finModVec h16p fv (j.val + 2) -
        2 * finModVec h16p fv (j.val + 1) + finModVec h16p fv j.val) := fun j ↦ by
    rw [refinedSecondDeriv_apply, hdstep16, refinedNextEdge_def]
    split_ifs with hj
    · rw [hf1_eq ⟨j.val + 1, hj⟩, hf1_eq j]; dsimp only
      rw [show ((j.val + 1 : ℕ) : ℤ) + 1 = (j.val : ℤ) + 2 by omega,
        show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by omega]; ring
    · have hj15 : j.val = 15 := by have := j.isLt; have := mesh16_refinedNodes.1; omega
      rw [hf1_eq ⟨0, refinedCount_pos mesh16⟩, hf1_eq j, hj15]
      have h17' : finModVec h16p fv ((15 : ℕ) + 2) = finModVec h16p fv 1 := by
        simpa [show (15 : ℤ) + 2 = 1 + 16 by omega] using finModVec_periodic h16p fv 1
      have h16' : finModVec h16p fv ((15 : ℕ) + 1) = finModVec h16p fv 0 := by
        simpa [show (15 : ℤ) + 1 = 0 + 16 by omega] using finModVec_periodic h16p fv 0
      rw [h17', h16']; dsimp only; norm_num; ring
  have hcnt16 : refinedCount mesh16 = 16 := mesh16_refinedNodes.1
  have hq_00 : (qcNodeRefinedIdx mesh16 (⟨0, by decide⟩ : Fin mesh16.K).castSucc).val = 0 := by
    rw [mesh16_qcNodeRefinedIdx]; rfl
  have hq_01 : (qcNodeRefinedIdx mesh16 (⟨0, by decide⟩ : Fin mesh16.K).succ).val = 11 := by
    rw [mesh16_qcNodeRefinedIdx]; rfl
  have hq_30 : (qcNodeRefinedIdx mesh16 (⟨3, by decide⟩ : Fin mesh16.K).castSucc).val = 13 := by
    rw [mesh16_qcNodeRefinedIdx]; rfl
  have hq_31 : (qcNodeRefinedIdx mesh16 (⟨3, by decide⟩ : Fin mesh16.K).succ).val = 16 := by
    rw [mesh16_qcNodeRefinedIdx]; rfl
  have hD2_0 : ∀ F : Fin (refinedCount mesh16) → ℝ,
      (∑ j ∈ elemInteriorRefinedNodes mesh16 ⟨0, by decide⟩, F j) =
        ∑ m ∈ Finset.range 10, if h : m < refinedCount mesh16 then F ⟨m, h⟩ else 0 := fun F ↦
    Finset.sum_bij (fun j _ ↦ j.val)
      (fun j hj ↦ by
        rw [mem_elemInteriorRefinedNodes_iff, hq_00, hq_01, Fin.val_succ] at hj
        exact Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; rw [hcnt16]; omega⟩,
        mem_elemInteriorRefinedNodes_iff.mpr (by
          rw [hq_00, hq_01, Fin.val_succ]; have := Finset.mem_range.mp hm; dsimp only; omega),
        rfl⟩)
      fun j _ ↦ by rw [dite_eq_left j.isLt]
  have hD2_3 : ∀ F : Fin (refinedCount mesh16) → ℝ,
      (∑ j ∈ elemInteriorRefinedNodes mesh16 ⟨3, by decide⟩, F j) =
        ∑ m ∈ Finset.range 2,
          if h : m + 13 < refinedCount mesh16 then F ⟨m + 13, h⟩ else 0 := fun F ↦
    Finset.sum_bij (fun j _ ↦ j.val - 13)
      (fun j hj ↦ by
        rw [mem_elemInteriorRefinedNodes_iff, hq_30, hq_31, Fin.val_succ] at hj
        exact Finset.mem_range.mpr (by omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rw [mem_elemInteriorRefinedNodes_iff, hq_30, Fin.val_succ] at hj₁ hj₂
        ext; omega)
      (fun m hm ↦ ⟨⟨m + 13, by have := Finset.mem_range.mp hm; rw [hcnt16]; omega⟩,
        mem_elemInteriorRefinedNodes_iff.mpr (by
          rw [hq_30, hq_31, Fin.val_succ]; have := Finset.mem_range.mp hm; dsimp only; omega),
        by simp⟩)
      fun j hj ↦ by
        rw [mem_elemInteriorRefinedNodes_iff, hq_30, Fin.val_succ] at hj
        rw [dite_eq_left (by have := j.isLt; omega)]; congr 1; ext; dsimp only; omega
  have hD1_0 : ∀ F : Fin (refinedCount mesh16) → ℝ,
      (∑ e ∈ elemRefinedEdges mesh16 ⟨0, by decide⟩, F e) =
        ∑ m ∈ Finset.range 11, if h : m < refinedCount mesh16 then F ⟨m, h⟩ else 0 := fun F ↦
    Finset.sum_bij (fun e _ ↦ e.val)
      (fun e he ↦ by
        rw [mem_elemRefinedEdges_iff, hq_00, hq_01] at he
        exact Finset.mem_range.mpr (by omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; rw [hcnt16]; omega⟩,
        mem_elemRefinedEdges_iff.mpr (by
          rw [hq_00, hq_01]; have := Finset.mem_range.mp hm; dsimp only; omega),
        rfl⟩)
      fun e _ ↦ by rw [dite_eq_left e.isLt]
  have hD1_3 : ∀ F : Fin (refinedCount mesh16) → ℝ,
      (∑ e ∈ elemRefinedEdges mesh16 ⟨3, by decide⟩, F e) =
        ∑ m ∈ Finset.range 3,
          if h : m + 13 < refinedCount mesh16 then F ⟨m + 13, h⟩ else 0 := fun F ↦
    Finset.sum_bij (fun e _ ↦ e.val - 13)
      (fun e he ↦ by
        rw [mem_elemRefinedEdges_iff, hq_30, hq_31] at he
        exact Finset.mem_range.mpr (by omega))
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        rw [mem_elemRefinedEdges_iff, hq_30] at he₁ he₂; ext; omega)
      (fun m hm ↦ ⟨⟨m + 13, by have := Finset.mem_range.mp hm; rw [hcnt16]; omega⟩,
        mem_elemRefinedEdges_iff.mpr (by
          rw [hq_30, hq_31]; have := Finset.mem_range.mp hm; dsimp only; omega),
        by simp⟩)
      fun e he ↦ by
        rw [mem_elemRefinedEdges_iff, hq_30] at he
        rw [dite_eq_left (by have := e.isLt; omega)]; congr 1; ext; dsimp only; omega
  have hrhs_lt : (∑ k ∈ continuumElements mesh16,
      ((1 / 128) * ((atomSpacing 16) ^ 3 *
          (atomStrain 16 (atomVec 16 f) (nodeAtomIndex mesh16 k.castSucc + 1)) ^ 2 +
          (atomSpacing 16) ^ 3 *
          (atomStrain 16 (atomVec 16 f) (nodeAtomIndex mesh16 k.succ + 1)) ^ 2) ^ 2 +
        (tildeH mesh16 k) ^ 2 *
          (∑ j ∈ elemInteriorRefinedNodes mesh16 k,
            refinedDualStep mesh16 j * (f (refinedNodes mesh16 j.succ)) ^ 2) +
        (1 / 64) * ((refinedCount mesh16 : ℝ) * atomSpacing 16) ^ 4 *
          (hatHSq mesh16
            (if h : k.val + 1 < mesh16.K then ⟨k.val + 1, h⟩ else ⟨0, mesh16.hK⟩)) ^ 2 *
          (∑ j ∈ elemInteriorRefinedNodes mesh16 k,
            refinedDualStep mesh16 j * (refinedSecondDeriv mesh16 f j) ^ 2) +
        (hatHSq mesh16
            (if h : k.val + 1 < mesh16.K then ⟨k.val + 1, h⟩ else ⟨0, mesh16.hK⟩)) ^ 2 *
          (∑ e ∈ elemRefinedEdges mesh16 k,
            refinedStep mesh16 e * (refinedFirstDeriv mesh16 f e) ^ 2))) < (6845 / 45056 : ℝ) := by
    have hk03 : (⟨0, by decide⟩ : Fin mesh16.K) ≠ ⟨3, by decide⟩ := fun h ↦ by
      have := congrArg Fin.val h; norm_num at this
    have hif0 : (if h : (0 : ℕ) + 1 < mesh16.K then (⟨0 + 1, h⟩ : Fin mesh16.K)
        else ⟨0, mesh16.hK⟩) = ⟨1, by decide⟩ :=
      dite_eq_left (lt_of_lt_of_eq (by decide : (0 : ℕ) + 1 < 4) mesh16_K.symm)
    have hif3 : (if h : (3 : ℕ) + 1 < mesh16.K then (⟨3 + 1, h⟩ : Fin mesh16.K)
        else ⟨0, mesh16.hK⟩) = ⟨0, by decide⟩ :=
      dite_eq_right (fun h ↦ absurd (lt_of_lt_of_eq h mesh16_K) (by decide))
    have hfv : ∀ j : Fin (refinedCount mesh16),
        f ((j.succ.val : ℝ) / 16) = finModVec h16p fv (j.val + 1) := fun j ↦ by
      simpa [Fin.val_succ, atomSpacing_def, div_eq_mul_inv] using hf_val ((j.val : ℤ) + 1)
    rw [mesh16_continuumElements, Finset.sum_pair hk03]
    simp only [hif0, hif3]
    rw [show (⟨0, by decide⟩ : Fin mesh16.K).castSucc = ⟨0, by rw [mesh16_K]; decide⟩ from rfl,
      show (⟨0, by decide⟩ : Fin mesh16.K).succ = ⟨1, by rw [mesh16_K]; decide⟩ from rfl,
      show (⟨3, by decide⟩ : Fin mesh16.K).castSucc = ⟨3, by rw [mesh16_K]; decide⟩ from rfl,
      show (⟨3, by decide⟩ : Fin mesh16.K).succ = ⟨4, by rw [mesh16_K]; decide⟩ from rfl,
      mesh16_hatHSq_zero, mesh16_hatHSq_one, mesh16_tildeH_zero, mesh16_tildeH_three,
      hna0, hna1, hna3, hna4]
    simp_rw [atomStrain_apply, atomVec_apply, hf_val, hdstep16, hstep16, hnodes16, hf1_eq, hf2_eq,
      hfv, hD2_0, hD2_3, hD1_0, hD1_3, hcnt16]
    simp [Finset.sum_range_succ]
    norm_num [finModVec, fv, atomSpacing_def]
  exact ⟨16, mesh16, f, mesh16_atomInteriorAligned, hf_disp, hrhs_lt.trans_le hdual_lb⟩

private def nodes8 : Fin 3 → ℝ := ![0, 9 / 32, 1]

private def mesh8 : QCMesh 8 where
  hN := by decide
  K := 2
  hK := by decide
  nodes := nodes8
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodes8]
  period_eq := by norm_num [nodes8]
  δ := 3 / 8
  two_atomSpacing_lt_δ := by norm_num [atomSpacing_def]
  neg_one_lt_nodes_zero := by norm_num [nodes8]
  neg_δ_lt_nodes_zero := by norm_num [nodes8]
  nodes_zero_le_zero := by norm_num [nodes8]
  M := 0
  La := Fin.elim0
  Ra := Fin.elim0
  La_lt_Ra := fun i ↦ Fin.elim0 i
  Ra_lt_La := fun i ↦ Fin.elim0 i
  δ_le_nodes_La := fun i ↦ Fin.elim0 i
  nodes_Ra_le_one_sub_δ := fun i ↦ Fin.elim0 i
  atom_subinterval_width := fun i ↦ Fin.elim0 i
  atom_mem_nodes := fun i ↦ Fin.elim0 i
  continuum_elem_len := fun k _ ↦ by fin_cases k <;> norm_num [nodes8, atomSpacing_def]

private lemma mesh8_K : mesh8.K = 2 := rfl
private lemma mesh8_M : mesh8.M = 0 := rfl
private lemma mesh8_nodes (j : Fin (mesh8.K + 1)) : mesh8.nodes j = nodes8 j := rfl

private lemma nodes8_eq (i : Fin 3) :
    nodes8 i = match i.val with | 0 => 0 | 1 => 9 / 32 | _ => 1 := by
  fin_cases i <;> rfl

private lemma mesh8_nodes_at (j : Fin (mesh8.K + 1)) :
    mesh8.nodes j = match j.val with | 0 => 0 | 1 => 9 / 32 | _ => 1 :=
  (mesh8_nodes j).trans (nodes8_eq j)

private lemma mesh8_part2_witness :
    ∃ (N : ℕ) (M : QCMesh N) (f : ℝ → ℝ), M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      (∑ k ∈ continuumElements M,
        (1 / 128) * ((atomSpacing N) ^ 3 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.castSucc + 1)) ^ 2 +
          (atomSpacing N) ^ 3 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) ^ 2) <
        (extResidualTerm1 M f) ^ 2 := by
  have halign8 : mesh8.AtomInteriorAligned :=
    (QCMesh.atomInteriorAligned_def mesh8).mpr fun i ↦ Fin.elim0 (i.cast (by rw [mesh8_M]))
  let fv : Fin 8 → ℝ := ![0, 0, 1 / 16, -1 / 16, 0, 0, 0, 0]
  have h8p : 0 < (8 : ℕ) := by decide
  let f : ℝ → ℝ := finModFn h8p fv
  have hf_val : ∀ ℓ : ℤ, f ((ℓ : ℝ) * atomSpacing 8) = finModVec h8p fv ℓ := finModFn_atom h8p fv
  have hf_disp : IsAtomisticDisp 8 f :=
    isAtomisticDisp_finModFn h8p fv (by norm_num [Finset.sum_range_succ, fv])
  have hidx0 : nodeAtomIndex mesh8 ⟨0, by rw [mesh8_K]; decide⟩ = 0 := by
    rw [nodeAtomIndex_def, mesh8_nodes_at]; norm_num [atomSpacing_def]
  have hidx1 : nodeAtomIndex mesh8 ⟨1, by rw [mesh8_K]; decide⟩ = 2 := by
    rw [nodeAtomIndex_def, mesh8_nodes_at]
    refine Int.floor_eq_iff.mpr ?_; norm_num [atomSpacing_def]
  have hidx2 : nodeAtomIndex mesh8 ⟨2, by rw [mesh8_K]; decide⟩ = 8 := by
    rw [nodeAtomIndex_def, mesh8_nodes_at]; norm_num [atomSpacing_def]
  have hna1 : ¬ mesh8.isNodeAtomAligned ⟨1, by rw [mesh8_K]; decide⟩ := fun h ↦ by
    obtain ⟨ℓ, hℓ⟩ := (QCMesh.isNodeAtomAligned_def mesh8 _).mp h
    have h1 : (ℓ : ℝ) * (1 / 8 : ℝ) = 9 / 32 := by
      rw [mesh8_nodes_at] at hℓ; simpa [atomSpacing_def] using hℓ.symm
    have h4 : (4 : ℤ) * ℓ = 9 := by
      exact_mod_cast (by push_cast; linarith : ((4 : ℤ) * ℓ : ℝ) = ((9 : ℤ) : ℝ))
    omega
  have hna2 : mesh8.isNodeAtomAligned ⟨2, by rw [mesh8_K]; decide⟩ :=
    (QCMesh.isNodeAtomAligned_def mesh8 _).mpr
      ⟨8, by rw [mesh8_nodes_at]; norm_num [atomSpacing_def]⟩
  have hku : nonAlignedQCNodes mesh8 = {⟨0, by rw [mesh8_K]; decide⟩} := by
    ext k; simp only [Finset.mem_singleton, mem_nonAlignedQCNodes_iff]
    have hk : k.val < 2 := lt_of_lt_of_eq k.isLt (by rw [mesh8_K])
    interval_cases h : k.val
    · have hk0 : k = ⟨0, by rw [mesh8_K]; decide⟩ := Fin.ext h
      have hs0 : k.succ = ⟨1, by rw [mesh8_K]; decide⟩ := by ext; simp [h]
      rw [hs0, hk0]; exact ⟨fun _ ↦ rfl, fun _ ↦ hna1⟩
    · have hs1 : k.succ = ⟨2, by rw [mesh8_K]; decide⟩ := by ext; simp [h]
      rw [hs1]
      exact ⟨fun ha ↦ absurd hna2 ha, fun heq ↦ by
        have := congrArg Fin.val heq; dsimp only at this; omega⟩
  have hkc : continuumElements mesh8 = Finset.univ := by
    ext k; simp only [mem_continuumElements_iff, QCMesh.isContinuumElem_def, QCMesh.isAtomElem_def,
      Finset.mem_univ, iff_true, mesh8_M]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  have hs1 : atomStrain 8 (atomVec 8 f) 1 = 0 := by
    rw [atomStrain_apply, atomVec_apply, atomVec_apply, hf_val, hf_val]; norm_num [finModVec, fv]
  have hs3 : atomStrain 8 (atomVec 8 f) 3 = -1 := by
    rw [atomStrain_apply, atomVec_apply, atomVec_apply, hf_val, hf_val]
    norm_num [finModVec, fv, atomSpacing_def]
  have hs9 : atomStrain 8 (atomVec 8 f) 9 = 0 := by
    rw [atomStrain_apply, atomVec_apply, atomVec_apply, hf_val, hf_val]; norm_num [finModVec, fv]
  refine ⟨8, mesh8, f, halign8, hf_disp, ?_⟩
  rw [hkc, extResidualTerm1_def, hku, Finset.sum_singleton, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _))]
  have hsum2 : ∀ G : Fin mesh8.K → ℝ,
      (∑ k : Fin mesh8.K, G k) =
        G ⟨0, by rw [mesh8_K]; decide⟩ + G ⟨1, by rw [mesh8_K]; decide⟩ := fun G ↦ by
    have hs : (∑ k : Fin mesh8.K, G k) = ∑ m ∈ Finset.range 2,
        if h : m < mesh8.K then G ⟨m, h⟩ else 0 :=
      Finset.sum_bij (fun k _ ↦ k.val)
        (fun k _ ↦ Finset.mem_range.mpr (lt_of_lt_of_eq k.isLt (by rw [mesh8_K])))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, lt_of_lt_of_eq (Finset.mem_range.mp hm) (by rw [mesh8_K])⟩,
          Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by rw [dite_eq_left k.isLt])
    rw [hs, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [dite_eq_left (show (0 : ℕ) < mesh8.K by rw [mesh8_K]; decide),
      dite_eq_left (show (1 : ℕ) < mesh8.K by rw [mesh8_K]; decide)]
  rw [hsum2,
    show (⟨0, by rw [mesh8_K]; decide⟩ : Fin mesh8.K).castSucc =
      ⟨0, by rw [mesh8_K]; decide⟩ from rfl,
    show (⟨0, by rw [mesh8_K]; decide⟩ : Fin mesh8.K).succ =
      ⟨1, by rw [mesh8_K]; decide⟩ from rfl,
    show (⟨1, by rw [mesh8_K]; decide⟩ : Fin mesh8.K).castSucc =
      ⟨1, by rw [mesh8_K]; decide⟩ from rfl,
    show (⟨1, by rw [mesh8_K]; decide⟩ : Fin mesh8.K).succ =
      ⟨2, by rw [mesh8_K]; decide⟩ from rfl,
    hidx0, hidx1, hidx2]
  simp only [zero_add, show (2 : ℤ) + 1 = 3 by omega, show (8 : ℤ) + 1 = 9 by omega]
  rw [hs1, hs3, hs9]
  norm_num [atomSpacing_def]

/-- **Counterexample to `APosteriori.tex` lines 1322–1333 (Theorem 5)**:
1. On a genuine `QCMesh 16` with `M = 1` and `IsAtomisticDisp 16 f`, the literal squared
   elementwise estimator `(η_k^f)^2` of lines 1327–1333 (degree-4 boundary term
   `(1/128) [ε^3 (f'_{ℓ_{k-1}+1})^2 + ε^3 (f'_{ℓ_k+1})^2]^2`, unscaled by the 4-term Cauchy–Schwarz
   factor `4`, and indexed by `\hat{h}_{k+1}^4`) is strictly smaller than
   `(dualH1Norm 16 (externalForceResidual M16 f)) ^ 2`.
2. Isolated on a single non-aligned node (`QCMesh 8`, `IsAtomisticDisp 8 f`), the literal
   degree-4 boundary expression `(1 / 128) * (...)^2` is strictly smaller than the sharp Lemma 2
   term `(extResidualTerm1 M8 f) ^ 2`. -/
theorem externalResidual_paperFormula_counterexample :
    (∃ (N : ℕ) (M : QCMesh N) (f : ℝ → ℝ), M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      (∑ k ∈ continuumElements M,
        ((1 / 128) * ((atomSpacing N) ^ 3 *
            (atomStrain N (atomVec N f) (nodeAtomIndex M k.castSucc + 1)) ^ 2 +
            (atomSpacing N) ^ 3 *
            (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) ^ 2 +
          (tildeH M k) ^ 2 *
            (∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (f (refinedNodes M j.succ)) ^ 2) +
          (1 / 64) * ((refinedCount M : ℝ) * atomSpacing N) ^ 4 *
            (hatHSq M (if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩)) ^ 2 *
            (∑ j ∈ elemInteriorRefinedNodes M k,
              refinedDualStep M j * (refinedSecondDeriv M f j) ^ 2) +
          (hatHSq M (if h : k.val + 1 < M.K then ⟨k.val + 1, h⟩ else ⟨0, M.hK⟩)) ^ 2 *
            (∑ e ∈ elemRefinedEdges M k,
              refinedStep M e * (refinedFirstDeriv M f e) ^ 2))) <
        (dualH1Norm N (externalForceResidual M f)) ^ 2) ∧
    (∃ (N : ℕ) (M : QCMesh N) (f : ℝ → ℝ), M.AtomInteriorAligned ∧ IsAtomisticDisp N f ∧
      (∑ k ∈ continuumElements M,
        (1 / 128) * ((atomSpacing N) ^ 3 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.castSucc + 1)) ^ 2 +
          (atomSpacing N) ^ 3 *
          (atomStrain N (atomVec N f) (nodeAtomIndex M k.succ + 1)) ^ 2) ^ 2) <
        (extResidualTerm1 M f) ^ 2) :=
  ⟨mesh16_part1_witness, mesh8_part2_witness⟩

end Papers.arxiv_1112_5480

end
