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

public import Papers.arxiv_1112_5480.CrossingBondSplit

import Mathlib.Algebra.BigOperators.Fin

/-!
# Interface Crossing-Bond Splittings and Residual Jump Coefficients (Appendix A)

Formalizes Case 2 (`La_i`, `laNode_crossing_split`) and Case 3 (`Ra_i`, `raNode_crossing_split`)
crossing-bond difference-quotient and energy splittings, the interface and interior jump
coefficients (`jumpDerivLa`, `paperJumpDerivLa1`, `jumpDerivRa`, `jumpDerivCont`, `activeNodeJump`),
and the exact three-bond stored-energy residual formulas (`interiorContNode_crossing_residual`,
`laNode_crossing_residual`, `raNode_crossing_residual`) from Hao Wang, *A Posteriori Error
Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain* (`arXiv:1112.5480v1`,
Section 3.2, Section 5.2, and Appendix A), under standard Lean axioms.

## Main declarations

* `laNode_crossing_split`, `raNode_crossing_split`.
* `jumpDerivLa`, `paperJumpDerivLa1`, `jumpDerivRa`, `jumpDerivCont`, `activeNodeJump`.
* `interiorContNode_crossing_residual`, `laNode_crossing_residual`, `raNode_crossing_residual`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 3.2
  (`\label{ResiStorLastPar}`, lines 931–1003) and Appendix A (lines 2076–2365).

## Formalization Notes

* `jumpDerivLa` and `jumpDerivCont` correct negated derivative bracket signs in `APosteriori.tex`
  lines 952–959 (`La_i`, `b₁`) and 989–1002 (`k ∈ K'_c`); Appendix A derivative lines also
  misprint `\phi'(\theta_k y'_h|_{T_k})` (2096), duplicate `v'_{\ell_k}` and omit `2` in
  `\phi'(2y'_h)` (2225–2231), and omit `2` in `\phi'(2y'_h)` (2354).
* `laNode_crossing_split` and `raNode_crossing_split` support the stored-energy jump repairs
  replacing `2\varepsilon` vs `(1/2)\varepsilon` in `b₁, b₂`, `(1+\theta)\theta`, omitted `2`
  before `\phi(...)`, swapped `\theta` and `2-\theta` in Case 1 `b₂` (1768–1770, 2173–2175),
  omitted Case 2 `b₂` energy display in Appendix A (2241–2266), and `b₀` copied into Appendix A
  Case 3 `b₂` (2328–2329).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter

private lemma node_atom_geom_identities (ℓ : ℤ) (θ ε x : ℝ)
    (hε : 0 < ε) (hθ : θ ∈ Ico 0 1) (hx : x = ((ℓ : ℝ) + θ) * ε) :
    x - (ℓ : ℝ) * ε = θ * ε ∧
      ((ℓ + 1 : ℤ) : ℝ) * ε - x = (1 - θ) * ε ∧
      x - ((ℓ - 1 : ℤ) : ℝ) * ε = (1 + θ) * ε ∧
      ((ℓ + 2 : ℤ) : ℝ) * ε - x = (2 - θ) * ε ∧
      (ℓ : ℝ) * ε ≤ x ∧
      ((ℓ - 1 : ℤ) : ℝ) * ε ≤ x ∧
      x ≤ ((ℓ + 1 : ℤ) : ℝ) * ε ∧
      x ≤ ((ℓ + 2 : ℤ) : ℝ) * ε := by
  have hx0 : x - (ℓ : ℝ) * ε = θ * ε := by rw [hx]; ring
  have h1x : ((ℓ + 1 : ℤ) : ℝ) * ε - x = (1 - θ) * ε := by rw [hx]; push_cast; ring
  have hx_m1 : x - ((ℓ - 1 : ℤ) : ℝ) * ε = (1 + θ) * ε := by rw [hx]; push_cast; ring
  have h2x : ((ℓ + 2 : ℤ) : ℝ) * ε - x = (2 - θ) * ε := by rw [hx]; push_cast; ring
  refine ⟨hx0, h1x, hx_m1, h2x,
    by linarith [mul_nonneg hθ.1 hε.le, hx0],
    by linarith [mul_nonneg (by linarith [hθ.1] : 0 ≤ 1 + θ) hε.le, hx_m1],
    by linarith [mul_nonneg (sub_nonneg.mpr hθ.2.le) hε.le, h1x],
    by linarith [mul_nonneg (by linarith [hθ.2] : 0 ≤ 2 - θ) hε.le, h2x]⟩

private lemma modAtomBond_crossing_ranges {N : ℕ} (M : QCMesh N) (ℓ : ℤ) (ε : ℝ) :
    (modAtomBond N M.hN ℓ false).range = 1 ∧
      (modAtomBond N M.hN (ℓ - 1) true).range = 2 ∧
      (modAtomBond N M.hN ℓ true).range = 2 ∧
      ((ℓ + ((modAtomBond N M.hN ℓ false).range : ℤ) : ℤ) : ℝ) * ε = ((ℓ + 1 : ℤ) : ℝ) * ε ∧
      ((ℓ - 1 + ((modAtomBond N M.hN (ℓ - 1) true).range : ℤ) : ℤ) : ℝ) * ε =
        ((ℓ + 1 : ℤ) : ℝ) * ε ∧
      ((ℓ + ((modAtomBond N M.hN ℓ true).range : ℤ) : ℤ) : ℝ) * ε =
        ((ℓ + 2 : ℤ) : ℝ) * ε := by
  have hr0 : (modAtomBond N M.hN ℓ false).range = 1 := by simp
  have hr1 : (modAtomBond N M.hN (ℓ - 1) true).range = 2 := by simp
  have hr2 : (modAtomBond N M.hN ℓ true).range = 2 := by simp
  exact ⟨hr0, hr1, hr2,
    by rw [hr0]; push_cast; ring,
    by rw [hr1]; push_cast; ring,
    by rw [hr2]; push_cast; ring⟩

private lemma atom_left_interval_subs {N : ℕ} (M : QCMesh N) (p : Fin M.K) (ℓ : ℤ) (ε x : ℝ)
    (hε : 0 < ε) (hx_eq : x = M.nodes p.succ)
    (hL_le : M.nodes p.castSucc ≤ ((ℓ - 1 : ℤ) : ℝ) * ε) :
    Ioo ((ℓ : ℝ) * ε) x ⊆
        Ioo (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) ∧
      Ioo (((ℓ - 1 : ℤ) : ℝ) * ε) x ⊆
        Ioo (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) := by
  have hI_L : ∀ a : ℤ, ((ℓ - 1 : ℤ) : ℝ) * ε ≤ (a : ℝ) * ε →
      Ioo ((a : ℝ) * ε) x ⊆
        Ioo (M.nodes p.castSucc + ((0 : ℤ) : ℝ)) (M.nodes p.succ + ((0 : ℤ) : ℝ)) :=
    fun a ha ↦ Ioo_sub_of_le (by simp; linarith [hL_le, ha]) (by simp [hx_eq])
  exact ⟨hI_L ℓ (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le), hI_L (ℓ - 1) le_rfl⟩

private lemma crossing_v_strains {N : ℕ} (M : QCMesh N) (v : ℝ → ℝ) (ℓ : ℤ) (θ ε x : ℝ)
    (hε_eq : ε = atomSpacing N) (hθ : θ ∈ Ico 0 1) (hx : x = ((ℓ : ℝ) + θ) * ε)
    (hv : IsAtomisticDisp N v) :
    (v x - v ((ℓ : ℝ) * atomSpacing N) = θ * (atomSpacing N * atomStrain N (atomVec N v) (ℓ + 1))) ∧
      (v (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - v x =
        (1 - θ) * (atomSpacing N * atomStrain N (atomVec N v) (ℓ + 1))) ∧
      (v (((ℓ + 1 : ℤ) : ℝ) * ε) - v ((ℓ : ℝ) * ε) = ε * atomStrain N (atomVec N v) (ℓ + 1)) ∧
      (v (((ℓ + 1 : ℤ) : ℝ) * ε) - v (((ℓ - 1 : ℤ) : ℝ) * ε) =
        ε * (atomStrain N (atomVec N v) ℓ + atomStrain N (atomVec N v) (ℓ + 1))) ∧
      (v (((ℓ + 2 : ℤ) : ℝ) * ε) - v ((ℓ : ℝ) * ε) =
        ε * (atomStrain N (atomVec N v) (ℓ + 1) + atomStrain N (atomVec N v) (ℓ + 2))) ∧
      (v x - v (((ℓ - 1 : ℤ) : ℝ) * ε) =
        ε * (atomStrain N (atomVec N v) ℓ + θ * atomStrain N (atomVec N v) (ℓ + 1))) ∧
      (v (((ℓ + 2 : ℤ) : ℝ) * ε) - v x =
        ε * ((1 - θ) * atomStrain N (atomVec N v) (ℓ + 1) +
          atomStrain N (atomVec N v) (ℓ + 2))) := by
  have hx' : x = ((ℓ : ℝ) + θ) * atomSpacing N := hε_eq ▸ hx
  obtain ⟨hv_l, hv_r⟩ := linear_split_v M.hN v ℓ θ x hθ hx' hv
  have hv_m1 : v ((ℓ : ℝ) * ε) - v (((ℓ - 1 : ℤ) : ℝ) * ε) =
      ε * atomStrain N (atomVec N v) ℓ := by
    have h := atomStrain_one M.hN v (ℓ - 1)
    rw [show ℓ - 1 + 1 = ℓ by omega, ← hε_eq] at h; exact h
  have hv_p2 : v (((ℓ + 2 : ℤ) : ℝ) * ε) - v (((ℓ + 1 : ℤ) : ℝ) * ε) =
      ε * atomStrain N (atomVec N v) (ℓ + 2) := by
    have h := atomStrain_one M.hN v (ℓ + 1)
    rw [show ℓ + 1 + 1 = ℓ + 2 by omega, ← hε_eq] at h; exact h
  have hdv0 : v (((ℓ + 1 : ℤ) : ℝ) * ε) - v ((ℓ : ℝ) * ε) =
      ε * atomStrain N (atomVec N v) (ℓ + 1) := by
    rw [hε_eq]; exact atomStrain_one M.hN v ℓ
  have hdv1 : v (((ℓ + 1 : ℤ) : ℝ) * ε) - v (((ℓ - 1 : ℤ) : ℝ) * ε) =
      ε * (atomStrain N (atomVec N v) ℓ + atomStrain N (atomVec N v) (ℓ + 1)) := by
    have h := atomStrain_sum_two M.hN v (ℓ - 1)
    rw [show ℓ - 1 + 2 = ℓ + 1 by omega, show ℓ - 1 + 1 = ℓ by omega, ← hε_eq] at h; exact h
  have hdv2 : v (((ℓ + 2 : ℤ) : ℝ) * ε) - v ((ℓ : ℝ) * ε) =
      ε * (atomStrain N (atomVec N v) (ℓ + 1) + atomStrain N (atomVec N v) (ℓ + 2)) := by
    rw [hε_eq]; exact atomStrain_sum_two M.hN v ℓ
  have hv_xm1 : v x - v (((ℓ - 1 : ℤ) : ℝ) * ε) =
      ε * (atomStrain N (atomVec N v) ℓ + θ * atomStrain N (atomVec N v) (ℓ + 1)) := by
    rw [← hε_eq] at hv_l; linarith [hv_m1, hv_l]
  have hv_2x : v (((ℓ + 2 : ℤ) : ℝ) * ε) - v x =
      ε * ((1 - θ) * atomStrain N (atomVec N v) (ℓ + 1) +
        atomStrain N (atomVec N v) (ℓ + 2)) := by
    rw [← hε_eq] at hv_r; linarith [hv_p2, hv_r]
  exact ⟨hv_l, hv_r, hdv0, hdv1, hdv2, hv_xm1, hv_2x⟩

/-- Exact crossing-bond difference quotient and QC energy formulas across a left interface node
`p = laNode M i` (`s = 0, 1, 2`, Case 2 of Appendix A, lines 2181–2266). -/
theorem laNode_crossing_split {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (i : Fin M.M) :
    let p := laNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
    let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
    let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
    let b0 := crossingBond M p 0; let b1 := crossingBond M p 1; let b2 := crossingBond M p 2
    ((1 : ℝ) * bondDiffQuot b0 y_h = (1 - θ) * yR1 + θ * yL ∧
     qcAtomBondEnergy M φ y_h b0 = (1 - θ) * ε * φ yR1 ∧
     qcContBondEnergy M φ y_h b0 = θ * ε * φ yL) ∧
    ((2 : ℝ) * bondDiffQuot b1 y_h = (1 - θ) * yR1 + (1 + θ) * yL ∧
     qcAtomBondEnergy M φ y_h b1 = ((1 - θ) * ε / 2) * φ (2 * yR1) ∧
     qcContBondEnergy M φ y_h b1 = ((1 + θ) * ε / 2) * φ (2 * yL)) ∧
    ((2 : ℝ) * bondDiffQuot b2 y_h = yR2 + (1 - θ) * yR1 + θ * yL ∧
     qcAtomBondEnergy M φ y_h b2 = ((2 - θ) * ε / 2) *
       φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) ∧
     qcContBondEnergy M φ y_h b2 = (θ * ε / 2) * φ (2 * yL)) := by
  intro p θ ε yL yR1 yR2 b0 b1 b2
  let ℓ := nodeAtomIndex M p.succ; let x := M.nodes p.succ
  let p1 := qcNextElem M p; let p2 := qcNextElem M p1
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hcL : M.isContinuumElem p := ((activeNode_trichotomy M p).1.mpr ⟨i, rfl⟩).1
  obtain ⟨_, _, hp1_node, hp2_node, hsh0, hsh1, hatom_sub⟩ := laNode_atom_nodes M halign i
  have hp1_lo : M.nodes p1.castSucc = x := by
    have hs := nodes_qcNextElem_castSucc M p
    rw [hsh0, Int.cast_zero, add_zero] at hs; exact hs
  have hp2_lo : M.nodes p2.castSucc = ((ℓ + 1 : ℤ) : ℝ) * ε := by
    have hs := nodes_qcNextElem_castSucc M p1
    rw [hsh1, Int.cast_zero, add_zero] at hs; exact hs.trans hp1_node
  have hp1n : M.nodes p1.succ = ((ℓ + 1 : ℤ) : ℝ) * ε := hp1_node
  have hp2n : M.nodes p2.succ = ((ℓ + 2 : ℤ) : ℝ) * ε := hp2_node
  have hp_lt := M.strictMono (Fin.castSucc_lt_succ (i := p))
  have hlenL := cont_node_cell_bounds M hcL
  have hL_m1_le : M.nodes p.castSucc ≤ ((ℓ - 1 : ℤ) : ℝ) * ε := by
    have h1 := mul_lt_mul_of_pos_right hθ.2 hε; push_cast; linarith
  obtain ⟨hx0, h1x, hx_m1, h2x, hx_ge0, hx_ge_m1, hx_le1, hx_le2⟩ :=
    node_atom_geom_identities ℓ θ ε x hε hθ hx
  obtain ⟨hL_0, hL_m1⟩ := atom_left_interval_subs M p ℓ ε x hε rfl hL_m1_le
  obtain ⟨hr0, hr1, hr2, hB0, hB1, hB2⟩ := modAtomBond_crossing_ranges M ℓ ε
  have hLa_eq_x : M.nodes (M.La i) = x := by dsimp only [x, p]; rw [laNode_succ]
  have hat1 : Ioo x (((ℓ + 1 : ℤ) : ℝ) * ε) ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le hLa_eq_x.le
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)) hatom_sub
  have hat2 : Ioo x (((ℓ + 2 : ℤ) : ℝ) * ε) ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le hLa_eq_x.le le_rfl) hatom_sub
  have hs0 := modAtomBond_energy_split M φ hy ℓ false hx_ge0 hx_le1 (hB0 ▸ le_rfl)
    0 hcL hL_0 p hcL (by rw [hB0]; simp) hat1
  have hs1 := modAtomBond_energy_split M φ hy (ℓ - 1) true hx_ge_m1 hx_le1 (hB1 ▸ le_rfl)
    0 hcL hL_m1 p hcL (by rw [hB1]; simp) hat1
  have hs2 := modAtomBond_energy_split M φ hy ℓ true hx_ge0 hx_le2 (hB2 ▸ le_rfl)
    0 hcL hL_0 p hcL (by rw [hB2]; simp) hat2
  have hy_L0 : y_h x - y_h ((ℓ : ℝ) * ε) = θ * ε * yL := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := (ℓ : ℝ) * ε) (B := x)
      ⟨by simp only [Int.cast_zero, add_zero]
          exact le_trans hL_m1_le (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le),
       by simp only [Int.cast_zero, add_zero]; exact hx_ge0⟩
      ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
       by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
    rw [hx0] at h; exact h
  have hy_Lm1 : y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) = (1 + θ) * ε * yL := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := ((ℓ - 1 : ℤ) : ℝ) * ε) (B := x)
      ⟨by simp only [Int.cast_zero, add_zero]; exact hL_m1_le,
       by simp only [Int.cast_zero, add_zero]; exact hx_ge_m1⟩
      ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
       by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
    rw [hx_m1] at h; exact h
  have hy_R1 : y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x = (1 - θ) * ε * yR1 := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p1 (A := x) (B := ((ℓ + 1 : ℤ) : ℝ) * ε)
      ⟨by simp [hp1_lo], by simp only [Int.cast_zero, add_zero, hp1n]; exact hx_le1⟩
      ⟨by simp only [Int.cast_zero, add_zero, hp1_lo]; exact hx_le1, by simp [hp1n]⟩
    rw [h1x] at h; exact h
  have hy_R2 : y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h (((ℓ + 1 : ℤ) : ℝ) * ε) = ε * yR2 := by
    have hle12 : ((ℓ + 1 : ℤ) : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p2
      (A := ((ℓ + 1 : ℤ) : ℝ) * ε) (B := ((ℓ + 2 : ℤ) : ℝ) * ε)
      ⟨by simp [hp2_lo], by simp only [Int.cast_zero, add_zero, hp2n]; exact hle12⟩
      ⟨by simp only [Int.cast_zero, add_zero, hp2_lo]; exact hle12, by simp [hp2n]⟩
    rw [show ((ℓ + 2 : ℤ) : ℝ) * ε - ((ℓ + 1 : ℤ) : ℝ) * ε = ε by push_cast; ring] at h
    exact h
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h2θ_pos : 0 < 2 - θ := by linarith [hθ.2]
  have hR1_lt : x < ((ℓ + 1 : ℤ) : ℝ) * ε := by
    have := mul_pos h1θ_pos hε; linarith [h1x]
  have hR2_lt : x < ((ℓ + 2 : ℤ) : ℝ) * ε := by
    have := mul_pos h2θ_pos hε; linarith [h2x]
  have hdq_R1 : intervalDiffQuot x (((ℓ + 1 : ℤ) : ℝ) * ε) y_h = yR1 := by
    rw [intervalDiffQuot_of_lt hR1_lt, h1x, hy_R1]
    dsimp only [ε]; field_simp [h1θ_pos.ne', hε.ne']
  have hdq_R2 : 2 * intervalDiffQuot x (((ℓ + 2 : ℤ) : ℝ) * ε) y_h =
      2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1 := by
    rw [intervalDiffQuot_of_lt hR2_lt, h2x,
      show y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h x =
        (y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h (((ℓ + 1 : ℤ) : ℝ) * ε)) +
        (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) by ring, hy_R2, hy_R1]
    dsimp only [ε]; field_simp [h2θ_pos.ne', hε.ne']
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (1 : ℝ) * bondDiffQuot (crossingBond M p 0) y_h = (1 - θ) * yR1 + θ * yL
    rw [crossingBond_zero]; have h := hs0.1
    rw [hB0, hr0, Nat.cast_one] at h
    rw [h, show y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε) =
      (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h ((ℓ : ℝ) * ε)) by ring,
      hy_R1, hy_L0]
    dsimp only [ε]; field_simp [hε.ne']
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 0) = (1 - θ) * ε * φ yR1
    rw [crossingBond_zero]; have h := hs0.2.2.1
    rw [hr0, Nat.cast_one, one_mul, div_one, h1x, hdq_R1] at h; exact h
  · change qcContBondEnergy M φ y_h (crossingBond M p 0) = θ * ε * φ yL
    rw [crossingBond_zero]; have h := hs0.2.2.2
    rw [hB0, hr0, Nat.cast_one, div_one, one_mul, one_mul, sub_self, zero_mul, add_zero, hx0] at h
    exact h
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 1) y_h = (1 - θ) * yR1 + (1 + θ) * yL
    rw [crossingBond_one]; have h := hs1.1
    rw [hB1, hr1, Nat.cast_ofNat] at h
    rw [h, show y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) =
      (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε)) by ring,
      hy_R1, hy_Lm1]
    dsimp only [ε]; field_simp [hε.ne']
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 1) = ((1 - θ) * ε / 2) * φ (2 * yR1)
    rw [crossingBond_one]; have h := hs1.2.2.1
    rw [hr1, Nat.cast_ofNat, h1x, hdq_R1] at h; exact h
  · change qcContBondEnergy M φ y_h (crossingBond M p 1) = ((1 + θ) * ε / 2) * φ (2 * yL)
    rw [crossingBond_one]; have h := hs1.2.2.2
    rw [hB1, hr1, Nat.cast_ofNat, sub_self, zero_mul, add_zero, hx_m1] at h
    rw [h]; ring
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 2) y_h = yR2 + (1 - θ) * yR1 + θ * yL
    rw [crossingBond_two]; have h := hs2.1
    rw [hB2, hr2, Nat.cast_ofNat] at h
    rw [h, show y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε) =
      (y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h (((ℓ + 1 : ℤ) : ℝ) * ε)) +
      (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h ((ℓ : ℝ) * ε)) by ring,
      hy_R2, hy_R1, hy_L0]
    dsimp only [ε]; field_simp [hε.ne']
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 2) =
      ((2 - θ) * ε / 2) * φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1)
    rw [crossingBond_two]; have h := hs2.2.2.1
    rw [hr2, Nat.cast_ofNat, h2x, hdq_R2] at h; exact h
  · change qcContBondEnergy M φ y_h (crossingBond M p 2) = (θ * ε / 2) * φ (2 * yL)
    rw [crossingBond_two]; have h := hs2.2.2.2
    rw [hB2, hr2, Nat.cast_ofNat, sub_self, zero_mul, add_zero, hx0] at h
    rw [h]; ring

/-- Exact crossing-bond difference quotient and QC energy formulas across a right interface node
`p = raNode M i` (`s = 0, 1, 2`, Case 3 of Appendix A, lines 2271–2365). -/
theorem raNode_crossing_split {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h : ℝ → ℝ} (hy : IsQCDeform M F y_h) (i : Fin M.M) :
    let p := raNode M i; let θ := nodeAtomFrac M p.succ; let ε := atomSpacing N
    let yL := qcElemSlope M y_h p
    let yL2 := if θ = 0 then yL else qcElemSlope M y_h (qcPrevElem M p)
    let yR := qcElemSlope M y_h (qcNextElem M p)
    let b0 := crossingBond M p 0; let b1 := crossingBond M p 1; let b2 := crossingBond M p 2
    ((1 : ℝ) * bondDiffQuot b0 y_h = (1 - θ) * yR + θ * yL ∧
     qcAtomBondEnergy M φ y_h b0 = θ * ε * φ yL ∧
     qcContBondEnergy M φ y_h b0 = (1 - θ) * ε * φ yR) ∧
    ((2 : ℝ) * bondDiffQuot b1 y_h = (1 - θ) * yR + θ * yL + yL2 ∧
     qcAtomBondEnergy M φ y_h b1 = ((1 + θ) * ε / 2) *
       φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) ∧
     qcContBondEnergy M φ y_h b1 = ((1 - θ) * ε / 2) * φ (2 * yR)) ∧
    ((2 : ℝ) * bondDiffQuot b2 y_h = (2 - θ) * yR + θ * yL ∧
     qcAtomBondEnergy M φ y_h b2 = (θ * ε / 2) * φ (2 * yL) ∧
     qcContBondEnergy M φ y_h b2 = ((2 - θ) * ε / 2) * φ (2 * yR)) := by
  intro p θ ε yL yL2 yR b0 b1 b2
  let ℓ := nodeAtomIndex M p.succ; let x := M.nodes p.succ
  let p_prev := qcPrevElem M p; let p1 := qcNextElem M p; let m1 := qcNextShift M p
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hcR : M.isContinuumElem p1 := ((activeNode_trichotomy M p).2.mpr ⟨i, rfl⟩).2
  obtain ⟨hp_pos, hp_prev, hatom_sub, hθ_zero, hθ_pos⟩ := raNode_atom_nodes M halign i
  have hx_p1 : x = M.nodes p1.castSucc + (m1 : ℝ) := (nodes_qcNextElem_castSucc M p).symm
  have hlenR := cont_node_cell_bounds M hcR
  have hR2_le : ((ℓ + 2 : ℤ) : ℝ) * ε ≤ M.nodes p1.succ + (m1 : ℝ) := by
    have h0 := mul_nonneg hθ.1 hε.le
    linarith [nodes_qcNextElem_castSucc M p, nodes_qcNextElem_succ M p,
      show ((ℓ + 2 : ℤ) : ℝ) * ε = (ℓ : ℝ) * ε + 2 * ε by push_cast; ring]
  obtain ⟨hx0, h1x, hx_m1, h2x, hx_ge0, hx_ge_m1, hx_le1, hx_le2⟩ :=
    node_atom_geom_identities ℓ θ ε x hε hθ hx
  have hI_R : ∀ c : ℤ, (c : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε →
      Ioo x ((c : ℝ) * ε) ⊆ Ioo (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) :=
    fun c hc ↦ Ioo_sub_of_le hx_p1.symm.le (le_trans hc hR2_le)
  have hR_1 := hI_R (ℓ + 1) (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
  have hR_2 := hI_R (ℓ + 2) le_rfl
  obtain ⟨hr0, hr1, hr2, hB0, hB1, hB2⟩ := modAtomBond_crossing_ranges M ℓ ε
  have hRa_eq_x : x = M.nodes (M.Ra i) := by dsimp only [x, p]; rw [raNode_succ]
  have hat0 : Ioo ((ℓ : ℝ) * ε) x ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
      hRa_eq_x.le) hatom_sub
  have hat_m1 : Ioo (((ℓ - 1 : ℤ) : ℝ) * ε) x ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le le_rfl hRa_eq_x.le) hatom_sub
  have hs0 := modAtomBond_energy_split M φ hy ℓ false le_rfl hx_ge0 (hB0 ▸ hx_le1)
    m1 hcR (by simp) m1 hcR (hB0 ▸ hR_1) hat0
  have hs1 := modAtomBond_energy_split M φ hy (ℓ - 1) true le_rfl hx_ge_m1 (hB1 ▸ hx_le1)
    m1 hcR (by simp) m1 hcR (hB1 ▸ hR_1) hat_m1
  have hs2 := modAtomBond_energy_split M φ hy ℓ true le_rfl hx_ge0 (hB2 ▸ hx_le2)
    m1 hcR (by simp) m1 hcR (hB2 ▸ hR_2) hat0
  have hp_lt := M.strictMono (Fin.castSucc_lt_succ (i := p))
  have hp1_lt := M.strictMono (Fin.castSucc_lt_succ (i := p1))
  have hy_R1 : y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x = (1 - θ) * ε * yR := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy m1 p1 (A := x) (B := ((ℓ + 1 : ℤ) : ℝ) * ε)
      ⟨hx_p1.symm.le, by linarith [hx_p1, hp1_lt]⟩
      ⟨by linarith [hx_p1, hx_le1],
       le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le) hR2_le⟩
    rw [h1x] at h; exact h
  have hy_R2 : y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h x = (2 - θ) * ε * yR := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy m1 p1 (A := x) (B := ((ℓ + 2 : ℤ) : ℝ) * ε)
      ⟨hx_p1.symm.le, by linarith [hx_p1, hp1_lt]⟩
      ⟨by linarith [hx_p1, hx_le2], hR2_le⟩
    rw [h2x] at h; exact h
  have hy_L0 : y_h x - y_h ((ℓ : ℝ) * ε) = θ * ε * yL := by
    by_cases h0 : θ = 0
    · have hx_eq : x = (ℓ : ℝ) * ε := by rw [h0, zero_mul] at hx0; linarith [hx0]
      rw [hx_eq, sub_self, h0, zero_mul, zero_mul]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hpc : M.nodes p.castSucc = (ℓ : ℝ) * ε := (hθ_pos hlt).1
      have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := (ℓ : ℝ) * ε) (B := x)
        ⟨by simp only [Int.cast_zero, add_zero, hpc]; exact le_rfl,
         by simp only [Int.cast_zero, add_zero]; exact hx_ge0⟩
        ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
         by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
      rw [hx0] at h; exact h
  have hy_Lm1 : y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) = ε * (θ * yL + yL2) := by
    by_cases h0 : θ = 0
    · have hpc : M.nodes p.castSucc = ((ℓ - 1 : ℤ) : ℝ) * ε := hθ_zero h0
      have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := ((ℓ - 1 : ℤ) : ℝ) * ε) (B := x)
        ⟨by simp only [Int.cast_zero, add_zero, hpc]; exact le_rfl,
         by simp only [Int.cast_zero, add_zero]; exact hx_ge_m1⟩
        ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
         by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
      rw [hx_m1, h0, add_zero, one_mul] at h
      rw [h, h0, zero_mul, zero_add, show yL2 = yL from ite_eq_left h0]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      obtain ⟨hpc, hp_prev_c⟩ := hθ_pos hlt
      have hp_prev_c' : M.nodes p_prev.castSucc = ((ℓ - 1 : ℤ) : ℝ) * ε := hp_prev_c
      have hp_prev_succ : M.nodes p_prev.succ = (ℓ : ℝ) * ε := by
        rw [show p_prev.succ = p.castSucc by ext; exact hp_prev]
        exact hpc
      have hle_m1_0 : ((ℓ - 1 : ℤ) : ℝ) * ε ≤ (ℓ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le
      have h_prev := qcDeform_sub_eq_of_mem_Icc M hy 0 p_prev
        (A := ((ℓ - 1 : ℤ) : ℝ) * ε) (B := (ℓ : ℝ) * ε)
        ⟨by simp only [Int.cast_zero, add_zero, hp_prev_c']; exact le_rfl,
         by simp only [Int.cast_zero, add_zero, hp_prev_succ]; exact hle_m1_0⟩
        ⟨by simp only [Int.cast_zero, add_zero, hp_prev_c']; exact hle_m1_0,
         by simp only [Int.cast_zero, add_zero, hp_prev_succ]; exact le_rfl⟩
      rw [show (ℓ : ℝ) * ε - ((ℓ - 1 : ℤ) : ℝ) * ε = ε by push_cast; ring,
        show qcElemSlope M y_h p_prev = yL2 by dsimp [yL2]; exact (ite_eq_right h0).symm] at h_prev
      rw [show y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) =
        (y_h x - y_h ((ℓ : ℝ) * ε)) + (y_h ((ℓ : ℝ) * ε) - y_h (((ℓ - 1 : ℤ) : ℝ) * ε)) by ring,
        hy_L0, h_prev]; ring
  have h1θ_pos : 0 < 1 + θ := by linarith [hθ.1]
  have hm1_lt : ((ℓ - 1 : ℤ) : ℝ) * ε < x := by
    have := mul_pos h1θ_pos hε; linarith [hx_m1]
  have hdq_Lm1 : 2 * intervalDiffQuot (((ℓ - 1 : ℤ) : ℝ) * ε) x y_h =
      2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2 := by
    rw [intervalDiffQuot_of_lt hm1_lt, hx_m1, hy_Lm1]
    dsimp only [ε]; field_simp [h1θ_pos.ne', hε.ne']
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change (1 : ℝ) * bondDiffQuot (crossingBond M p 0) y_h = (1 - θ) * yR + θ * yL
    rw [crossingBond_zero]; have h := hs0.1
    rw [hB0, hr0, Nat.cast_one] at h
    rw [h, show y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε) =
      (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h ((ℓ : ℝ) * ε)) by ring,
      hy_R1, hy_L0]
    dsimp only [ε]; field_simp [hε.ne']
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 0) = θ * ε * φ yL
    rw [crossingBond_zero]; have h := hs0.2.2.1
    rw [hr0, Nat.cast_one, div_one, hx0] at h; rw [h]
    by_cases h0 : θ = 0
    · simp [h0]
    · have hlt := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hε
      have hltx : (ℓ : ℝ) * ε < x := by linarith [hx0]
      rw [intervalDiffQuot_of_lt hltx, hx0, hy_L0]
      have hsimp : 1 * (θ * ε * yL / (θ * ε)) = yL := by
        dsimp only [ε]; field_simp [hlt.ne', (lt_of_le_of_ne hθ.1 (Ne.symm h0)).ne', hε.ne']
      rw [hsimp]
  · change qcContBondEnergy M φ y_h (crossingBond M p 0) = (1 - θ) * ε * φ yR
    rw [crossingBond_zero]; have h := hs0.2.2.2
    rw [hB0, hr0, Nat.cast_one, div_one, one_mul, one_mul, sub_self, zero_mul, zero_add, h1x] at h
    exact h
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 1) y_h = (1 - θ) * yR + θ * yL + yL2
    rw [crossingBond_one]; have h := hs1.1
    rw [hB1, hr1, Nat.cast_ofNat] at h
    rw [h, show y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) =
      (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε)) by ring,
      hy_R1, hy_Lm1]
    dsimp only [ε]; field_simp [hε.ne']; ring
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 1) =
      ((1 + θ) * ε / 2) * φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2)
    rw [crossingBond_one]; have h := hs1.2.2.1
    rw [hr1, Nat.cast_ofNat, hx_m1, hdq_Lm1] at h; exact h
  · change qcContBondEnergy M φ y_h (crossingBond M p 1) = ((1 - θ) * ε / 2) * φ (2 * yR)
    rw [crossingBond_one]; have h := hs1.2.2.2
    rw [hB1, hr1, Nat.cast_ofNat, sub_self, zero_mul, zero_add, h1x] at h
    rw [h]; ring
  · change (2 : ℝ) * bondDiffQuot (crossingBond M p 2) y_h = (2 - θ) * yR + θ * yL
    rw [crossingBond_two]; have h := hs2.1
    rw [hB2, hr2, Nat.cast_ofNat] at h
    rw [h, show y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h ((ℓ : ℝ) * ε) =
      (y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h x) + (y_h x - y_h ((ℓ : ℝ) * ε)) by ring,
      hy_R2, hy_L0]
    dsimp only [ε]; field_simp [hε.ne']
  · change qcAtomBondEnergy M φ y_h (crossingBond M p 2) = (θ * ε / 2) * φ (2 * yL)
    rw [crossingBond_two]; have h := hs2.2.2.1
    rw [hr2, Nat.cast_ofNat, hx0] at h; rw [h]
    by_cases h0 : θ = 0
    · simp [h0]
    · have hlt := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hε
      have hltx : (ℓ : ℝ) * ε < x := by linarith [hx0]
      rw [intervalDiffQuot_of_lt hltx, hx0, hy_L0]
      have hsimp : 2 * (θ * ε * yL / (θ * ε)) = 2 * yL := by
        dsimp only [ε]; field_simp [hlt.ne', (lt_of_le_of_ne hθ.1 (Ne.symm h0)).ne', hε.ne']
      rw [hsimp]
  · change qcContBondEnergy M φ y_h (crossingBond M p 2) = ((2 - θ) * ε / 2) * φ (2 * yR)
    rw [crossingBond_two]; have h := hs2.2.2.2
    rw [hB2, hr2, Nat.cast_ofNat, sub_self, zero_mul, zero_add, h2x] at h
    rw [h]; ring

/-- Exact repaired `[[\phi']]_{\ell + j}` (`j = 0, 1, 2`) at left interface `La_i`
(`p = laNode M i`), giving consistent `E'_a - E'_{qc}` sign in all three brackets. -/
def jumpDerivLa {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (j : Fin 3) : ℝ :=
  let p := laNode M i; let θ := nodeAtomFrac M p.succ
  let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
  let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
  match j.val with
  | 0 => deriv φ ((1 - θ) * yR1 + (1 + θ) * yL) - deriv φ (2 * yL)
  | 1 => (deriv φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * deriv φ yR1 - θ * deriv φ yL) +
      (deriv φ (yR2 + (1 - θ) * yR1 + θ * yL) -
        (1 - θ) * deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) -
        θ * deriv φ (2 * yL)) +
      (deriv φ ((1 - θ) * yR1 + (1 + θ) * yL) - (1 - θ) * deriv φ (2 * yR1) -
        θ * deriv φ (2 * yL))
  | _ => deriv φ (yR2 + (1 - θ) * yR1 + θ * yL) -
      deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1)

/-- Definitional unfolding of `jumpDerivLa`. -/
theorem jumpDerivLa_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (j : Fin 3) :
    jumpDerivLa M φ y_h i j = let p := laNode M i; let θ := nodeAtomFrac M p.succ
      let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
      let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
      match j.val with
      | 0 => deriv φ ((1 - θ) * yR1 + (1 + θ) * yL) - deriv φ (2 * yL)
      | 1 => (deriv φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * deriv φ yR1 - θ * deriv φ yL) +
          (deriv φ (yR2 + (1 - θ) * yR1 + θ * yL) -
            (1 - θ) * deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) -
            θ * deriv φ (2 * yL)) +
          (deriv φ ((1 - θ) * yR1 + (1 + θ) * yL) - (1 - θ) * deriv φ (2 * yR1) -
            θ * deriv φ (2 * yL))
      | _ => deriv φ (yR2 + (1 - θ) * yR1 + θ * yL) -
          deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) := by rfl

/-- Literal `[[\phi']]_{\ell+1}` formula from `APosteriori.tex` lines 952–959 (whose second and
third brackets carry negated signs relative to `E'_a - E'_{qc}`). -/
def paperJumpDerivLa1 {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) : ℝ :=
  let p := laNode M i; let θ := nodeAtomFrac M p.succ
  let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
  let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
  (deriv φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * deriv φ yR1 - θ * deriv φ yL) +
    ((1 - θ) * deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) +
      θ * deriv φ (2 * yL) - deriv φ (yR2 + (1 - θ) * yR1 + θ * yL)) +
    ((1 - θ) * deriv φ (2 * yR1) + θ * deriv φ (2 * yL) -
      deriv φ ((1 - θ) * yR1 + (1 + θ) * yL))

/-- Definitional unfolding of `paperJumpDerivLa1`. -/
theorem paperJumpDerivLa1_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) :
    paperJumpDerivLa1 M φ y_h i = let p := laNode M i; let θ := nodeAtomFrac M p.succ
      let yL := qcElemSlope M y_h p; let yR1 := qcElemSlope M y_h (qcNextElem M p)
      let yR2 := qcElemSlope M y_h (qcNextElem M (qcNextElem M p))
      (deriv φ ((1 - θ) * yR1 + θ * yL) - (1 - θ) * deriv φ yR1 - θ * deriv φ yL) +
        ((1 - θ) * deriv φ (2 / (2 - θ) * yR2 + 2 * (1 - θ) / (2 - θ) * yR1) +
          θ * deriv φ (2 * yL) - deriv φ (yR2 + (1 - θ) * yR1 + θ * yL)) +
        ((1 - θ) * deriv φ (2 * yR1) + θ * deriv φ (2 * yL) -
          deriv φ ((1 - θ) * yR1 + (1 + θ) * yL)) := by rfl

/-- Exact `[[\phi']]_{\ell + j}` (`j = 0, 1, 2`) at right interface `Ra_i` (`p = raNode M i`),
with `yL2 = yL` when `θ = 0` so `b_1 ∩ Ω_a = ((ℓ-1)ε, ℓε) ⊆ T_p` has exact slope `yL`. -/
def jumpDerivRa {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (j : Fin 3) : ℝ :=
  let p := raNode M i; let θ := nodeAtomFrac M p.succ; let yL := qcElemSlope M y_h p
  let yL2 := if θ = 0 then yL else qcElemSlope M y_h (qcPrevElem M p)
  let yR := qcElemSlope M y_h (qcNextElem M p)
  match j.val with
  | 0 => deriv φ ((1 - θ) * yR + θ * yL + yL2) -
      deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2)
  | 1 => (deriv φ ((1 - θ) * yR + θ * yL) - θ * deriv φ yL - (1 - θ) * deriv φ yR) +
      (deriv φ ((1 - θ) * yR + θ * yL + yL2) -
        θ * deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) - (1 - θ) * deriv φ (2 * yR)) +
      (deriv φ ((2 - θ) * yR + θ * yL) - θ * deriv φ (2 * yL) - (1 - θ) * deriv φ (2 * yR))
  | _ => deriv φ ((2 - θ) * yR + θ * yL) - deriv φ (2 * yR)

/-- Definitional unfolding of `jumpDerivRa`. -/
theorem jumpDerivRa_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M) (j : Fin 3) :
    jumpDerivRa M φ y_h i j = let p := raNode M i; let θ := nodeAtomFrac M p.succ
      let yL := qcElemSlope M y_h p
      let yL2 := if θ = 0 then yL else qcElemSlope M y_h (qcPrevElem M p)
      let yR := qcElemSlope M y_h (qcNextElem M p)
      match j.val with
      | 0 => deriv φ ((1 - θ) * yR + θ * yL + yL2) -
          deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2)
      | 1 => (deriv φ ((1 - θ) * yR + θ * yL) - θ * deriv φ yL - (1 - θ) * deriv φ yR) +
          (deriv φ ((1 - θ) * yR + θ * yL + yL2) -
            θ * deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) -
            (1 - θ) * deriv φ (2 * yR)) +
          (deriv φ ((2 - θ) * yR + θ * yL) - θ * deriv φ (2 * yL) - (1 - θ) * deriv φ (2 * yR))
      | _ => deriv φ ((2 - θ) * yR + θ * yL) - deriv φ (2 * yR) := by rfl

/-- Exact `[[\phi']]_{\ell + j}` (`j = 0, 1, 2`) at an interior continuum node `p`. -/
def jumpDerivCont {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (j : Fin 3) : ℝ :=
  let θ := nodeAtomFrac M p.succ; let yL := qcElemSlope M y_h p
  let yR := qcElemSlope M y_h (qcNextElem M p)
  match j.val with
  | 0 => deriv φ ((1 - θ) * yR + (1 + θ) * yL) - deriv φ (2 * yL)
  | 1 => (deriv φ ((1 - θ) * yR + θ * yL) - (1 - θ) * deriv φ yR - θ * deriv φ yL) +
      (deriv φ ((1 - θ) * yR + (1 + θ) * yL) + deriv φ ((2 - θ) * yR + θ * yL) -
        2 * (1 - θ) * deriv φ (2 * yR) - 2 * θ * deriv φ (2 * yL))
  | _ => deriv φ ((2 - θ) * yR + θ * yL) - deriv φ (2 * yR)

/-- Definitional unfolding of `jumpDerivCont`. -/
theorem jumpDerivCont_def {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (j : Fin 3) :
    jumpDerivCont M φ y_h p j = let θ := nodeAtomFrac M p.succ; let yL := qcElemSlope M y_h p
      let yR := qcElemSlope M y_h (qcNextElem M p)
      match j.val with
      | 0 => deriv φ ((1 - θ) * yR + (1 + θ) * yL) - deriv φ (2 * yL)
      | 1 => (deriv φ ((1 - θ) * yR + θ * yL) - (1 - θ) * deriv φ yR - θ * deriv φ yL) +
          (deriv φ ((1 - θ) * yR + (1 + θ) * yL) + deriv φ ((2 - θ) * yR + θ * yL) -
            2 * (1 - θ) * deriv φ (2 * yR) - 2 * θ * deriv φ (2 * yL))
      | _ => deriv φ ((2 - θ) * yR + θ * yL) - deriv φ (2 * yR) := by rfl

/-- Unified crossing-bond jump coefficient `[[\phi']]_{\ell_p + j}` at active node `p : Fin M.K`
(`j : Fin 3`). -/
def activeNodeJump {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (p : Fin M.K) (j : Fin 3) : ℝ := by
  classical
  exact if h1 : ∃ i : Fin M.M, p = laNode M i then jumpDerivLa M φ y_h h1.choose j
    else if h2 : ∃ i : Fin M.M, p = raNode M i then jumpDerivRa M φ y_h h2.choose j
    else jumpDerivCont M φ y_h p j

/-- Evaluation of `activeNodeJump` at a left interface `laNode M i`. -/
theorem activeNodeJump_laNode {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M)
    (j : Fin 3) : activeNodeJump M φ y_h (laNode M i) j = jumpDerivLa M φ y_h i j := by
  classical
  have h1 : ∃ i' : Fin M.M, laNode M i = laNode M i' := ⟨i, rfl⟩
  rw [activeNodeJump, dite_eq_left h1, laNode_injective M h1.choose_spec.symm]

/-- Evaluation of `activeNodeJump` at a right interface `raNode M i`. -/
theorem activeNodeJump_raNode {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) (i : Fin M.M)
    (j : Fin 3) : activeNodeJump M φ y_h (raNode M i) j = jumpDerivRa M φ y_h i j := by
  classical
  have hno : ¬ ∃ i' : Fin M.M, raNode M i = laNode M i' := by
    rintro ⟨i', hi'⟩
    have h1 := ((activeNode_trichotomy M (laNode M i')).1.mpr ⟨i', rfl⟩).1
    have h2 := ((activeNode_trichotomy M (raNode M i)).2.mpr ⟨i, rfl⟩).1
    rw [hi'] at h2; exact (M.isContinuumElem_def _).mp h1 h2
  have h2 : ∃ i' : Fin M.M, raNode M i = raNode M i' := ⟨i, rfl⟩
  rw [activeNodeJump, dite_eq_right hno, dite_eq_left h2, raNode_injective M h2.choose_spec.symm]

/-- Evaluation of `activeNodeJump` at an interior continuum node `p ∈ interiorContNodes M`. -/
theorem activeNodeJump_interior {N : ℕ} (M : QCMesh N) (φ y_h : ℝ → ℝ) {p : Fin M.K}
    (hp : p ∈ interiorContNodes M) (j : Fin 3) :
    activeNodeJump M φ y_h p j = jumpDerivCont M φ y_h p j := by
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
  rw [activeNodeJump, dite_eq_right hno1, dite_eq_right hno2]

/-- Exact three-bond stored-energy residual identity at an interior continuum node `p` (Case 1). -/
theorem interiorContNode_crossing_residual {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ)
    {F : ℝ} {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v)
    {p : Fin M.K} (hp : p ∈ interiorContNodes M) :
    (∑ s : Fin 3, bondStoredResidual M φ y_h v (crossingBond M p s)) =
      atomSpacing N * ∑ j : Fin 3,
        jumpDerivCont M φ y_h p j *
          atomStrain N (atomVec N v) (nodeAtomIndex M p.succ + j.val) := by
  let ℓ := nodeAtomIndex M p.succ; let θ := nodeAtomFrac M p.succ
  let ε := atomSpacing N; let x := M.nodes p.succ
  let p1 := qcNextElem M p; let m1 := qcNextShift M p
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  obtain ⟨hcL, hcR, hL0, hR2, hx_p1⟩ := interior_cont_geom M hp
  obtain ⟨hx0, h1x, hx_m1, h2x, hx_ge0, hx_ge_m1, hx_le1, hx_le2⟩ :=
    node_atom_geom_identities ℓ θ ε x hε hθ hx
  obtain ⟨hL_0, hL_m1⟩ := atom_left_interval_subs M p ℓ ε x hε rfl hL0
  have hI_R : ∀ c : ℤ, (c : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε →
      Ioo x ((c : ℝ) * ε) ⊆ Ioo (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) :=
    fun c hc ↦ Ioo_sub_of_le hx_p1.symm.le (le_trans hc hR2)
  have hR_1 := hI_R (ℓ + 1) (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
  have hR_2 := hI_R (ℓ + 2) le_rfl
  obtain ⟨hr0, hr1, hr2, hB0, hB1, hB2⟩ := modAtomBond_crossing_ranges M ℓ ε
  have hs0 := modAtomBond_atom_cont_split M φ hy hv ℓ false hx_ge0 le_rfl (hB0 ▸ hx_le1)
    0 hcL hL_0 m1 hcR (hB0 ▸ hR_1) (by simp)
  have hs1 := modAtomBond_atom_cont_split M φ hy hv (ℓ - 1) true hx_ge_m1 le_rfl (hB1 ▸ hx_le1)
    0 hcL hL_m1 m1 hcR (hB1 ▸ hR_1) (by simp)
  have hs2 := modAtomBond_atom_cont_split M φ hy hv ℓ true hx_ge0 le_rfl (hB2 ▸ hx_le2)
    0 hcL hL_0 m1 hcR (hB2 ▸ hR_2) (by simp)
  have hsplit := interiorContNode_crossing_split M φ hy hp
  obtain ⟨hv_l, hv_r, hdv0, hdv1, hdv2, hv_xm1, hv_2x⟩ :=
    crossing_v_strains M v ℓ θ ε x rfl hθ hx hv
  have hb0_res : bondStoredResidual M φ y_h v (crossingBond M p 0) =
      ε * (deriv φ ((1 - θ) * qcElemSlope M y_h p1 + θ * qcElemSlope M y_h p) -
        deriv φ (qcElemSlope M y_h p) * θ -
        deriv φ (qcElemSlope M y_h p1) * (1 - θ)) * atomStrain N (atomVec N v) (ℓ + 1) := by
    have h := hs0.2.2.2.2
    rw [← hs0.1, hB0, hr0, Nat.cast_one,
      (crossingBond_zero M p).symm, hsplit.1.1,
      one_mul, one_mul, one_mul, sub_self, zero_mul, zero_mul, sub_zero, hdv0, hv_l, hv_r] at h
    rw [h]; dsimp only [ε, θ, p1]; ring
  have hb1_res : bondStoredResidual M φ y_h v (crossingBond M p 1) =
      ε * ((deriv φ ((1 - θ) * qcElemSlope M y_h p1 + (1 + θ) * qcElemSlope M y_h p) -
          deriv φ (2 * qcElemSlope M y_h p)) * atomStrain N (atomVec N v) ℓ +
        (deriv φ ((1 - θ) * qcElemSlope M y_h p1 + (1 + θ) * qcElemSlope M y_h p) -
          θ * deriv φ (2 * qcElemSlope M y_h p) -
          (1 - θ) * deriv φ (2 * qcElemSlope M y_h p1)) *
          atomStrain N (atomVec N v) (ℓ + 1)) := by
    have h := hs1.2.2.2.2
    rw [← hs1.1, hB1, hr1, Nat.cast_ofNat,
      (crossingBond_one M p).symm, hsplit.2.1.1,
      sub_self, zero_mul, zero_mul, sub_zero, hdv1, hv_xm1, hv_r] at h
    rw [h]; dsimp only [ε, θ, p1]; ring
  have hb2_res : bondStoredResidual M φ y_h v (crossingBond M p 2) =
      ε * ((deriv φ ((2 - θ) * qcElemSlope M y_h p1 + θ * qcElemSlope M y_h p) -
          θ * deriv φ (2 * qcElemSlope M y_h p) -
          (1 - θ) * deriv φ (2 * qcElemSlope M y_h p1)) * atomStrain N (atomVec N v) (ℓ + 1) +
        (deriv φ ((2 - θ) * qcElemSlope M y_h p1 + θ * qcElemSlope M y_h p) -
          deriv φ (2 * qcElemSlope M y_h p1)) * atomStrain N (atomVec N v) (ℓ + 2)) := by
    have h := hs2.2.2.2.2
    rw [← hs2.1, hB2, hr2, Nat.cast_ofNat,
      (crossingBond_two M p).symm, hsplit.2.2.1,
      sub_self, zero_mul, zero_mul, sub_zero, hdv2, hv_l, hv_2x] at h
    rw [h]; dsimp only [ε, θ, p1]; ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, Int.cast_ofNat_Int,
    jumpDerivCont_def]
  rw [hb0_res, hb1_res, hb2_res]; dsimp only [ε, θ, p1]; ring

/-- Exact three-bond stored-energy residual identity at a left interface node `laNode M i`
(Case 2). -/
theorem laNode_crossing_residual {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v)
    (i : Fin M.M) :
    (∑ s : Fin 3, bondStoredResidual M φ y_h v (crossingBond M (laNode M i) s)) =
      atomSpacing N * ∑ j : Fin 3, jumpDerivLa M φ y_h i j *
        atomStrain N (atomVec N v) (nodeAtomIndex M (laNode M i).succ + j.val) := by
  let p := laNode M i; let ℓ := nodeAtomIndex M p.succ; let θ := nodeAtomFrac M p.succ
  let ε := atomSpacing N; let x := M.nodes p.succ
  let p1 := qcNextElem M p; let p2 := qcNextElem M p1
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hcL : M.isContinuumElem p := ((activeNode_trichotomy M p).1.mpr ⟨i, rfl⟩).1
  obtain ⟨_, _, hp1_node, hp2_node, hsh0, hsh1, hatom_sub⟩ := laNode_atom_nodes M halign i
  have hp1_lo : M.nodes p1.castSucc = x := by
    have hs := nodes_qcNextElem_castSucc M p
    rw [hsh0, Int.cast_zero, add_zero] at hs; exact hs
  have hp2_lo : M.nodes p2.castSucc = ((ℓ + 1 : ℤ) : ℝ) * ε := by
    have hs := nodes_qcNextElem_castSucc M p1
    rw [hsh1, Int.cast_zero, add_zero] at hs; exact hs.trans hp1_node
  have hp1n : M.nodes p1.succ = ((ℓ + 1 : ℤ) : ℝ) * ε := hp1_node
  have hp2n : M.nodes p2.succ = ((ℓ + 2 : ℤ) : ℝ) * ε := hp2_node
  have hL_m1_le : M.nodes p.castSucc ≤ ((ℓ - 1 : ℤ) : ℝ) * ε := by
    have hlen := cont_node_cell_bounds M hcL
    have h1 := mul_lt_mul_of_pos_right hθ.2 hε; push_cast; linarith
  obtain ⟨hx0, h1x, hx_m1, h2x, hx_ge0, hx_ge_m1, hx_le1, hx_le2⟩ :=
    node_atom_geom_identities ℓ θ ε x hε hθ hx
  obtain ⟨hL_0, hL_m1⟩ := atom_left_interval_subs M p ℓ ε x hε rfl hL_m1_le
  obtain ⟨hr0, hr1, hr2, hB0, hB1, hB2⟩ := modAtomBond_crossing_ranges M ℓ ε
  have hLa_eq_x : M.nodes (M.La i) = x := by dsimp only [x, p]; rw [laNode_succ]
  have hat1 : Ioo x (((ℓ + 1 : ℤ) : ℝ) * ε) ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le hLa_eq_x.le
      (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)) hatom_sub
  have hat2 : Ioo x (((ℓ + 2 : ℤ) : ℝ) * ε) ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le hLa_eq_x.le le_rfl) hatom_sub
  have hs0 := modAtomBond_atom_cont_split M φ hy hv ℓ false hx_ge0 hx_le1 (hB0 ▸ le_rfl)
    0 hcL hL_0 p hcL (by rw [hB0]; simp) hat1
  have hs1 := modAtomBond_atom_cont_split M φ hy hv (ℓ - 1) true hx_ge_m1 hx_le1 (hB1 ▸ le_rfl)
    0 hcL hL_m1 p hcL (by rw [hB1]; simp) hat1
  have hs2 := modAtomBond_atom_cont_split M φ hy hv ℓ true hx_ge0 hx_le2 (hB2 ▸ le_rfl)
    0 hcL hL_0 p hcL (by rw [hB2]; simp) hat2
  have hsplit := laNode_crossing_split M halign φ hy i
  obtain ⟨hv_l, hv_r, hdv0, hdv1, hdv2, hv_xm1, hv_2x⟩ :=
    crossing_v_strains M v ℓ θ ε x rfl hθ hx hv
  have hy_R1 : y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x = (1 - θ) * ε * qcElemSlope M y_h p1 := by
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p1 (A := x) (B := ((ℓ + 1 : ℤ) : ℝ) * ε)
      ⟨by simp [hp1_lo], by simp only [Int.cast_zero, add_zero, hp1n]; exact hx_le1⟩
      ⟨by simp only [Int.cast_zero, add_zero, hp1_lo]; exact hx_le1, by simp [hp1n]⟩
    rw [h1x] at h; exact h
  have hy_R2 : y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h (((ℓ + 1 : ℤ) : ℝ) * ε) =
      ε * qcElemSlope M y_h p2 := by
    have hle12 : ((ℓ + 1 : ℤ) : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le
    have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p2
      (A := ((ℓ + 1 : ℤ) : ℝ) * ε) (B := ((ℓ + 2 : ℤ) : ℝ) * ε)
      ⟨by simp [hp2_lo], by simp only [Int.cast_zero, add_zero, hp2n]; exact hle12⟩
      ⟨by simp only [Int.cast_zero, add_zero, hp2_lo]; exact hle12, by simp [hp2n]⟩
    rw [show ((ℓ + 2 : ℤ) : ℝ) * ε - ((ℓ + 1 : ℤ) : ℝ) * ε = ε by push_cast; ring] at h
    exact h
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ.2
  have h2θ_pos : 0 < 2 - θ := by linarith [hθ.2]
  have hR1_lt : x < ((ℓ + 1 : ℤ) : ℝ) * ε := by
    have := mul_pos h1θ_pos hε; linarith [h1x]
  have hR2_lt : x < ((ℓ + 2 : ℤ) : ℝ) * ε := by
    have := mul_pos h2θ_pos hε; linarith [h2x]
  have hdq_R1 : intervalDiffQuot x (((ℓ + 1 : ℤ) : ℝ) * ε) y_h = qcElemSlope M y_h p1 := by
    rw [intervalDiffQuot_of_lt hR1_lt, h1x, hy_R1]
    dsimp only [ε]; field_simp [h1θ_pos.ne', hε.ne']
  have hdq_R2 : 2 * intervalDiffQuot x (((ℓ + 2 : ℤ) : ℝ) * ε) y_h =
      2 / (2 - θ) * qcElemSlope M y_h p2 + 2 * (1 - θ) / (2 - θ) * qcElemSlope M y_h p1 := by
    rw [intervalDiffQuot_of_lt hR2_lt, h2x,
      show y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h x =
        (y_h (((ℓ + 2 : ℤ) : ℝ) * ε) - y_h (((ℓ + 1 : ℤ) : ℝ) * ε)) +
        (y_h (((ℓ + 1 : ℤ) : ℝ) * ε) - y_h x) by ring, hy_R2, hy_R1]
    dsimp only [ε]; field_simp [h2θ_pos.ne', hε.ne']
  have hdv_R1 : (((ℓ + 1 : ℤ) : ℝ) * ε - x) * intervalDiffQuot x (((ℓ + 1 : ℤ) : ℝ) * ε) v =
      (1 - θ) * (ε * atomStrain N (atomVec N v) (ℓ + 1)) := by
    rw [intervalDiffQuot_of_lt hR1_lt, mul_div_cancel₀ _ (sub_pos.mpr hR1_lt).ne']
    exact hv_r
  have hdv_R2 : (((ℓ + 2 : ℤ) : ℝ) * ε - x) * intervalDiffQuot x (((ℓ + 2 : ℤ) : ℝ) * ε) v =
      ε * ((1 - θ) * atomStrain N (atomVec N v) (ℓ + 1) +
        atomStrain N (atomVec N v) (ℓ + 2)) := by
    rw [intervalDiffQuot_of_lt hR2_lt, mul_div_cancel₀ _ (sub_pos.mpr hR2_lt).ne']
    exact hv_2x
  have hb0_res : bondStoredResidual M φ y_h v (crossingBond M p 0) =
      ε * (deriv φ ((1 - θ) * qcElemSlope M y_h p1 + θ * qcElemSlope M y_h p) -
        (1 - θ) * deriv φ (qcElemSlope M y_h p1) -
        θ * deriv φ (qcElemSlope M y_h p)) * atomStrain N (atomVec N v) (ℓ + 1) := by
    have h := hs0.2.2.2.2
    rw [← hs0.1, hB0, hr0, Nat.cast_one,
      (crossingBond_zero M p).symm, hsplit.1.1,
      one_mul, one_mul, sub_self, mul_zero, sub_zero, hdv0, hv_l,
      mul_right_comm ((((ℓ + 1 : ℤ) : ℝ) * ε) - x), hdq_R1, hdv_R1] at h
    rw [h]; dsimp only [ε, θ, p1]; ring
  have hb1_res : bondStoredResidual M φ y_h v (crossingBond M p 1) =
      ε * ((deriv φ ((1 - θ) * qcElemSlope M y_h p1 + (1 + θ) * qcElemSlope M y_h p) -
          deriv φ (2 * qcElemSlope M y_h p)) * atomStrain N (atomVec N v) ℓ +
        (deriv φ ((1 - θ) * qcElemSlope M y_h p1 + (1 + θ) * qcElemSlope M y_h p) -
          (1 - θ) * deriv φ (2 * qcElemSlope M y_h p1) -
          θ * deriv φ (2 * qcElemSlope M y_h p)) *
          atomStrain N (atomVec N v) (ℓ + 1)) := by
    have h := hs1.2.2.2.2
    rw [← hs1.1, hB1, hr1, Nat.cast_ofNat,
      (crossingBond_one M p).symm, hsplit.2.1.1,
      sub_self, mul_zero, sub_zero, hdv1, hv_xm1,
      mul_right_comm ((((ℓ + 1 : ℤ) : ℝ) * ε) - x), hdq_R1, hdv_R1] at h
    rw [h]; dsimp only [ε, θ, p1]; ring
  have hb2_res : bondStoredResidual M φ y_h v (crossingBond M p 2) =
      ε * ((deriv φ (qcElemSlope M y_h p2 + (1 - θ) * qcElemSlope M y_h p1 +
            θ * qcElemSlope M y_h p) -
          (1 - θ) * deriv φ (2 / (2 - θ) * qcElemSlope M y_h p2 +
            2 * (1 - θ) / (2 - θ) * qcElemSlope M y_h p1) -
          θ * deriv φ (2 * qcElemSlope M y_h p)) * atomStrain N (atomVec N v) (ℓ + 1) +
        (deriv φ (qcElemSlope M y_h p2 + (1 - θ) * qcElemSlope M y_h p1 +
            θ * qcElemSlope M y_h p) -
          deriv φ (2 / (2 - θ) * qcElemSlope M y_h p2 +
            2 * (1 - θ) / (2 - θ) * qcElemSlope M y_h p1)) *
          atomStrain N (atomVec N v) (ℓ + 2)) := by
    have h := hs2.2.2.2.2
    rw [← hs2.1, hB2, hr2, Nat.cast_ofNat,
      (crossingBond_two M p).symm, hsplit.2.2.1,
      sub_self, mul_zero, sub_zero, hdv2, hv_l,
      mul_right_comm ((((ℓ + 2 : ℤ) : ℝ) * ε) - x), hdq_R2, hdv_R2] at h
    rw [h]; dsimp only [ε, θ, p1, p2]; ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, Int.cast_ofNat_Int, jumpDerivLa_def]
  rw [hb0_res, hb1_res, hb2_res]; dsimp only [ε, θ, p1, p2]; ring

/-- Exact three-bond stored-energy residual identity at a right interface node `raNode M i`
(Case 3). -/
theorem raNode_crossing_residual {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_h v : ℝ → ℝ} (hy : IsQCDeform M F y_h) (hv : IsAtomisticDisp N v)
    (i : Fin M.M) :
    (∑ s : Fin 3, bondStoredResidual M φ y_h v (crossingBond M (raNode M i) s)) =
      atomSpacing N * ∑ j : Fin 3, jumpDerivRa M φ y_h i j *
        atomStrain N (atomVec N v) (nodeAtomIndex M (raNode M i).succ + j.val) := by
  let p := raNode M i; let ℓ := nodeAtomIndex M p.succ; let θ := nodeAtomFrac M p.succ
  let ε := atomSpacing N; let x := M.nodes p.succ
  let p_prev := qcPrevElem M p; let p1 := qcNextElem M p; let m1 := qcNextShift M p
  let yL := qcElemSlope M y_h p
  let yL2 := if θ = 0 then yL else qcElemSlope M y_h p_prev
  let yR := qcElemSlope M y_h p1
  have hε := atomSpacing_pos M.hN; have hθ := nodeAtomFrac_mem_Ico M p.succ
  have hx := nodes_eq_nodeAtomIndex_add_nodeAtomFrac M p.succ
  have hcR : M.isContinuumElem p1 := ((activeNode_trichotomy M p).2.mpr ⟨i, rfl⟩).2
  obtain ⟨hp_pos, hp_prev, hatom_sub, hθ_zero, hθ_pos⟩ := raNode_atom_nodes M halign i
  have hx_p1 : x = M.nodes p1.castSucc + (m1 : ℝ) := (nodes_qcNextElem_castSucc M p).symm
  have hlenR := cont_node_cell_bounds M hcR
  have hR2_le : ((ℓ + 2 : ℤ) : ℝ) * ε ≤ M.nodes p1.succ + (m1 : ℝ) := by
    have h0 := mul_nonneg hθ.1 hε.le
    linarith [nodes_qcNextElem_castSucc M p, nodes_qcNextElem_succ M p,
      show ((ℓ + 2 : ℤ) : ℝ) * ε = (ℓ : ℝ) * ε + 2 * ε by push_cast; ring]
  obtain ⟨hx0, h1x, hx_m1, h2x, hx_ge0, hx_ge_m1, hx_le1, hx_le2⟩ :=
    node_atom_geom_identities ℓ θ ε x hε hθ hx
  have hI_R : ∀ c : ℤ, (c : ℝ) * ε ≤ ((ℓ + 2 : ℤ) : ℝ) * ε →
      Ioo x ((c : ℝ) * ε) ⊆ Ioo (M.nodes p1.castSucc + (m1 : ℝ)) (M.nodes p1.succ + (m1 : ℝ)) :=
    fun c hc ↦ Ioo_sub_of_le hx_p1.symm.le (le_trans hc hR2_le)
  have hR_1 := hI_R (ℓ + 1) (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
  have hR_2 := hI_R (ℓ + 2) le_rfl
  obtain ⟨hr0, hr1, hr2, hB0, hB1, hB2⟩ := modAtomBond_crossing_ranges M ℓ ε
  have hRa_eq_x : x = M.nodes (M.Ra i) := by dsimp only [x, p]; rw [raNode_succ]
  have hat0 : Ioo ((ℓ : ℝ) * ε) x ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)
      hRa_eq_x.le) hatom_sub
  have hat_m1 : Ioo (((ℓ - 1 : ℤ) : ℝ) * ε) x ⊆ M.atomRegion :=
    Subset.trans (Ioo_sub_of_le le_rfl hRa_eq_x.le) hatom_sub
  have hs0 := modAtomBond_atom_cont_split M φ hy hv ℓ false le_rfl hx_ge0 (hB0 ▸ hx_le1)
    m1 hcR (by simp) m1 hcR (hB0 ▸ hR_1) hat0
  have hs1 := modAtomBond_atom_cont_split M φ hy hv (ℓ - 1) true le_rfl hx_ge_m1 (hB1 ▸ hx_le1)
    m1 hcR (by simp) m1 hcR (hB1 ▸ hR_1) hat_m1
  have hs2 := modAtomBond_atom_cont_split M φ hy hv ℓ true le_rfl hx_ge0 (hB2 ▸ hx_le2)
    m1 hcR (by simp) m1 hcR (hB2 ▸ hR_2) hat0
  have hsplit := raNode_crossing_split M halign φ hy i
  obtain ⟨hv_l, hv_r, hdv0, hdv1, hdv2, hv_xm1, hv_2x⟩ :=
    crossing_v_strains M v ℓ θ ε x rfl hθ hx hv
  have hp_lt := M.strictMono (Fin.castSucc_lt_succ (i := p))
  have hy_L0 : y_h x - y_h ((ℓ : ℝ) * ε) = θ * ε * yL := by
    by_cases h0 : θ = 0
    · have hx_eq : x = (ℓ : ℝ) * ε := by rw [h0, zero_mul] at hx0; linarith [hx0]
      rw [hx_eq, sub_self, h0, zero_mul, zero_mul]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hpc : M.nodes p.castSucc = (ℓ : ℝ) * ε := (hθ_pos hlt).1
      have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := (ℓ : ℝ) * ε) (B := x)
        ⟨by simp only [Int.cast_zero, add_zero, hpc]; exact le_rfl,
         by simp only [Int.cast_zero, add_zero]; exact hx_ge0⟩
        ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
         by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
      rw [hx0] at h; exact h
  have hy_Lm1 : y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) = ε * (θ * yL + yL2) := by
    by_cases h0 : θ = 0
    · have hpc : M.nodes p.castSucc = ((ℓ - 1 : ℤ) : ℝ) * ε := hθ_zero h0
      have h := qcDeform_sub_eq_of_mem_Icc M hy 0 p (A := ((ℓ - 1 : ℤ) : ℝ) * ε) (B := x)
        ⟨by simp only [Int.cast_zero, add_zero, hpc]; exact le_rfl,
         by simp only [Int.cast_zero, add_zero]; exact hx_ge_m1⟩
        ⟨by simp only [Int.cast_zero, add_zero]; exact hp_lt.le,
         by simp only [Int.cast_zero, add_zero]; exact le_rfl⟩
      rw [hx_m1, h0, add_zero, one_mul] at h
      rw [h, h0, zero_mul, zero_add, show yL2 = yL from ite_eq_left h0]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      obtain ⟨hpc, hp_prev_c⟩ := hθ_pos hlt
      have hp_prev_c' : M.nodes p_prev.castSucc = ((ℓ - 1 : ℤ) : ℝ) * ε := hp_prev_c
      have hp_prev_succ : M.nodes p_prev.succ = (ℓ : ℝ) * ε := by
        rw [show p_prev.succ = p.castSucc by ext; exact hp_prev]
        exact hpc
      have hle_m1_0 : ((ℓ - 1 : ℤ) : ℝ) * ε ≤ (ℓ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le
      have h_prev := qcDeform_sub_eq_of_mem_Icc M hy 0 p_prev
        (A := ((ℓ - 1 : ℤ) : ℝ) * ε) (B := (ℓ : ℝ) * ε)
        ⟨by simp only [Int.cast_zero, add_zero, hp_prev_c']; exact le_rfl,
         by simp only [Int.cast_zero, add_zero, hp_prev_succ]; exact hle_m1_0⟩
        ⟨by simp only [Int.cast_zero, add_zero, hp_prev_c']; exact hle_m1_0,
         by simp only [Int.cast_zero, add_zero, hp_prev_succ]; exact le_rfl⟩
      rw [show (ℓ : ℝ) * ε - ((ℓ - 1 : ℤ) : ℝ) * ε = ε by push_cast; ring,
        show qcElemSlope M y_h p_prev = yL2 by dsimp [yL2]; exact (ite_eq_right h0).symm] at h_prev
      rw [show y_h x - y_h (((ℓ - 1 : ℤ) : ℝ) * ε) =
        (y_h x - y_h ((ℓ : ℝ) * ε)) + (y_h ((ℓ : ℝ) * ε) - y_h (((ℓ - 1 : ℤ) : ℝ) * ε)) by ring,
        hy_L0, h_prev]; ring
  have h1θ_pos : 0 < 1 + θ := by linarith [hθ.1]
  have hm1_lt : ((ℓ - 1 : ℤ) : ℝ) * ε < x := by
    have := mul_pos h1θ_pos hε; linarith [hx_m1]
  have hdq_Lm1 : 2 * intervalDiffQuot (((ℓ - 1 : ℤ) : ℝ) * ε) x y_h =
      2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2 := by
    rw [intervalDiffQuot_of_lt hm1_lt, hx_m1, hy_Lm1]
    dsimp only [ε]; field_simp [h1θ_pos.ne', hε.ne']
  have hdv_Lm1 : (x - ((ℓ - 1 : ℤ) : ℝ) * ε) *
      intervalDiffQuot (((ℓ - 1 : ℤ) : ℝ) * ε) x v =
      ε * (atomStrain N (atomVec N v) ℓ + θ * atomStrain N (atomVec N v) (ℓ + 1)) := by
    rw [intervalDiffQuot_of_lt hm1_lt, mul_div_cancel₀ _ (sub_pos.mpr hm1_lt).ne']
    exact hv_xm1
  have hb0_mid : (x - (ℓ : ℝ) * ε) *
      deriv φ (intervalDiffQuot ((ℓ : ℝ) * ε) x y_h) *
      intervalDiffQuot ((ℓ : ℝ) * ε) x v =
      θ * ε * deriv φ yL * atomStrain N (atomVec N v) (ℓ + 1) := by
    by_cases h0 : θ = 0
    · have hx_eq : x = (ℓ : ℝ) * ε := by rw [h0, zero_mul] at hx0; linarith [hx0]
      rw [hx_eq, sub_self, zero_mul, zero_mul, h0, zero_mul, zero_mul, zero_mul]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hltx : (ℓ : ℝ) * ε < x := by linarith [hx0, mul_pos hlt hε]
      have hdqy : intervalDiffQuot ((ℓ : ℝ) * ε) x y_h = yL := by
        rw [intervalDiffQuot_of_lt hltx, hx0, hy_L0]; dsimp only [ε]; field_simp [hlt.ne', hε.ne']
      rw [hdqy, mul_right_comm, intervalDiffQuot_of_lt hltx,
        mul_div_cancel₀ _ (sub_pos.mpr hltx).ne', hv_l]; ring
  have hb2_mid : (x - (ℓ : ℝ) * ε) *
      deriv φ ((2 : ℝ) * intervalDiffQuot ((ℓ : ℝ) * ε) x y_h) *
      intervalDiffQuot ((ℓ : ℝ) * ε) x v =
      θ * ε * deriv φ (2 * yL) * atomStrain N (atomVec N v) (ℓ + 1) := by
    by_cases h0 : θ = 0
    · have hx_eq : x = (ℓ : ℝ) * ε := by rw [h0, zero_mul] at hx0; linarith [hx0]
      rw [hx_eq, sub_self, zero_mul, zero_mul, h0, zero_mul, zero_mul, zero_mul]
    · have hlt := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have hltx : (ℓ : ℝ) * ε < x := by linarith [hx0, mul_pos hlt hε]
      have hdqy : intervalDiffQuot ((ℓ : ℝ) * ε) x y_h = yL := by
        rw [intervalDiffQuot_of_lt hltx, hx0, hy_L0]; dsimp only [ε]; field_simp [hlt.ne', hε.ne']
      rw [hdqy, mul_right_comm, intervalDiffQuot_of_lt hltx,
        mul_div_cancel₀ _ (sub_pos.mpr hltx).ne', hv_l]; ring
  have hb0_res : bondStoredResidual M φ y_h v (crossingBond M p 0) =
      ε * (deriv φ ((1 - θ) * yR + θ * yL) - θ * deriv φ yL - (1 - θ) * deriv φ yR) *
        atomStrain N (atomVec N v) (ℓ + 1) := by
    have h := hs0.2.2.2.2
    rw [← hs0.1, hB0, hr0, Nat.cast_one,
      (crossingBond_zero M p).symm, hsplit.1.1,
      one_mul, one_mul, sub_self, mul_zero, sub_zero, hdv0, hv_r, hb0_mid] at h
    rw [h]; dsimp only [ε, θ, yL, yR]; ring
  have hb1_res : bondStoredResidual M φ y_h v (crossingBond M p 1) =
      ε * ((deriv φ ((1 - θ) * yR + θ * yL + yL2) -
          deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2)) * atomStrain N (atomVec N v) ℓ +
        (deriv φ ((1 - θ) * yR + θ * yL + yL2) -
          θ * deriv φ (2 * θ / (1 + θ) * yL + 2 / (1 + θ) * yL2) - (1 - θ) * deriv φ (2 * yR)) *
          atomStrain N (atomVec N v) (ℓ + 1)) := by
    have h := hs1.2.2.2.2
    rw [← hs1.1, hB1, hr1, Nat.cast_ofNat,
      (crossingBond_one M p).symm, hsplit.2.1.1,
      sub_self, mul_zero, sub_zero, hdv1, hv_r,
      mul_right_comm (x - ((ℓ - 1 : ℤ) : ℝ) * ε), hdq_Lm1, hdv_Lm1] at h
    rw [h]; dsimp only [ε, θ, yL, yL2, yR]; ring
  have hb2_res : bondStoredResidual M φ y_h v (crossingBond M p 2) =
      ε * ((deriv φ ((2 - θ) * yR + θ * yL) - θ * deriv φ (2 * yL) -
          (1 - θ) * deriv φ (2 * yR)) * atomStrain N (atomVec N v) (ℓ + 1) +
        (deriv φ ((2 - θ) * yR + θ * yL) - deriv φ (2 * yR)) *
          atomStrain N (atomVec N v) (ℓ + 2)) := by
    have h := hs2.2.2.2.2
    rw [← hs2.1, hB2, hr2, Nat.cast_ofNat,
      (crossingBond_two M p).symm, hsplit.2.2.1,
      sub_self, mul_zero, sub_zero, hdv2, hv_2x, hb2_mid] at h
    rw [h]; dsimp only [ε, θ, yL, yR]; ring
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, add_zero, Int.cast_ofNat_Int, jumpDerivRa_def]
  rw [hb0_res, hb1_res, hb2_res]; dsimp only [ε, θ, yL, yL2, yR]; ring

end Papers.arxiv_1112_5480

end
