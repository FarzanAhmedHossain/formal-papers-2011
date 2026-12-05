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
public import Papers.arxiv_1112_5480.Stability
public import Papers.arxiv_1112_5480.StoredResidual

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Posteriori Error Estimates for the Deformation Gradient and Energy (Section 5)

Formalizes the main a posteriori error estimate for the deformation gradient (`Theorem 8`,
Eq. (5.2)) and the Lipschitz bound for the atomistic total energy (`Lemma 9`,
Eq. (5.7)), together with formal counterexamples to the literal source typos in
Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a
Periodic Chain* (`arXiv:1112.5480v1`, Section 5.1 and Section 5.2, lines 1495–1649), under
standard Lean axioms.

## Main declarations

* `atomH1Norm_error_eq_atomL2Norm`, `abs_atomH1Norm_error_le` (`Theorem 8`, Eq. (5.2)).
* `l2_disp_ne_l2_strain_counterexample`.
* `energyLipConst`, `paperEnergyLipConst`, `abs_atomTotalEnergy_sub_le` (`Lemma 9`).
* `lemma9_M3_counterexample`.

## Source correspondence

* `APosteriori.tex` (`arXiv:1112.5480v1`), Section 5.1 (lines
  1495–1582) and Section 5.2 (lines 1584–1649).

## Formalization Notes

* `APosteriori.tex` line 1510 omits the prime on `y^a - J_{U_qc} y_qc` in the `L^2[0,1]` norm
  (refuted by `l2_disp_ne_l2_strain_counterexample`), and line 1511 prints `= \le` and `A_*(y^a)`
  in place of `A_*(J_{U_qc} y_qc)` (which appears in line 1498 and the proof at line 1576).
* `APosteriori.tex` line 1611 (`Lemma 9`) writes `M_3([2μ, +∞))` in place of `M_2([2μ, +∞))` in
  `C^E_{Lip}` (refuted on a genuine atomistic minimizer in `lemma9_M3_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

/-! ### 1. Residual Linearity, Dual Bounds, and Atomistic Positivity -/

private lemma atomInterpDeriv_pos_of_strain_pos {N : ℕ} {F : ℝ} {y : ℝ → ℝ}
    (hy : IsAtomisticDeform N F y) (hpos : ∀ ℓ : ℤ, 0 < atomStrain N (atomVec N y) ℓ) :
    ∀ x : ℝ, 0 < atomInterpDeriv N y x := by
  obtain ⟨u, hu, hy_eq⟩ := (isAtomisticDeform_def N F y).mp hy
  have hN := hu.pos
  have hε := atomSpacing_pos hN
  intro x
  have hfn : y = fun t ↦ F * t + u t := funext hy_eq
  rw [hfn, atomInterpDeriv_add_linear hN]
  let ℓ : ℤ := ⌊x / atomSpacing N⌋
  have hx : x ∈ Ico ((ℓ : ℝ) * atomSpacing N) (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) :=
    ⟨(le_div_iff₀ hε).mp (Int.floor_le _),
     by simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hε).mp (Int.lt_floor_add_one _)⟩
  rw [atomInterpDeriv_eq_on_Ico hN u ℓ hx, endpointSlope_apply]
  have hden : ((ℓ + 1 : ℤ) : ℝ) * atomSpacing N - (ℓ : ℝ) * atomSpacing N = atomSpacing N := by
    push_cast; ring
  have hnum : u (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - u ((ℓ : ℝ) * atomSpacing N) =
      (y (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - y ((ℓ : ℝ) * atomSpacing N)) -
        F * atomSpacing N := by
    rw [hy_eq, hy_eq]; push_cast; ring
  rw [hden, hnum]
  have hst := hpos (ℓ + 1)
  rw [atomStrain_apply, atomVec_apply, atomVec_apply, add_sub_cancel_right] at hst
  have heq : F + (y (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - y ((ℓ : ℝ) * atomSpacing N) -
      F * atomSpacing N) / atomSpacing N =
      (y (((ℓ + 1 : ℤ) : ℝ) * atomSpacing N) - y ((ℓ : ℝ) * atomSpacing N)) / atomSpacing N := by
    field_simp [hε.ne']; ring
  rwa [heq]

private lemma storedEnergyResidual_smul {N : ℕ} (M : QCMesh N) (φ : ℝ → ℝ) (F : ℝ)
    (y_qc : ℝ → ℝ) (c : ℝ) (v : ℝ → ℝ) :
    storedEnergyResidual M φ F y_qc (fun x ↦ c * v x) = c * storedEnergyResidual M φ F y_qc v := by
  have hproj : projAtomToQC M (fun x ↦ c * v x) = fun x ↦ c * projAtomToQC M v x :=
    funext fun x ↦ by
      simp only [projAtomToQC_apply, qcInterp_smul]
      have hmul : (∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) *
          (c * v (M.nodes j.succ))) = c * ∑ j : Fin M.K,
            (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * v (M.nodes j.succ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]; ring
  rw [storedEnergyResidual_def, storedEnergyResidual_def, hproj, atomStoredEnergyDeriv_def,
    atomStoredEnergyDeriv_def, qcStoredEnergyDeriv_def, qcStoredEnergyDeriv_def, mul_sub]
  congr 1
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hlt := bondLeft_lt_bondRight b
    have hbdq : bondDiffQuot b (fun x ↦ c * v x) = c * bondDiffQuot b v := by
      rw [bondDiffQuot_def, bondDiffQuot_def, intervalDiffQuot_of_lt hlt,
        intervalDiffQuot_of_lt hlt]
      ring
    rw [hbdq]; ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_add]; congr 1
    · rcases le_or_gt (bondAtomRight M b) (bondAtomLeft M b) with hle | hlt
      · simp [intervalDiffQuot_of_le hle]
      · simp only [intervalDiffQuot_of_lt hlt]; ring
    · have hd : (fun x ↦ deriv φ ((b.range : ℝ) * deriv y_qc x) *
          ((b.range : ℝ) * deriv (fun t ↦ c * projAtomToQC M v t) x)) =
          fun x ↦ c * (deriv φ ((b.range : ℝ) * deriv y_qc x) *
            ((b.range : ℝ) * deriv (projAtomToQC M v) x)) := funext fun x ↦ by
        rw [deriv_const_mul_field c]; ring
      rw [hd, MeasureTheory.integral_const_mul]; ring

private lemma externalForceResidual_smul {N : ℕ} (M : QCMesh N) (f : ℝ → ℝ) (c : ℝ)
    (v : ℝ → ℝ) :
    externalForceResidual M f (fun x ↦ c * v x) = c * externalForceResidual M f v := by
  have hproj : projAtomToQC M (fun x ↦ c * v x) = fun x ↦ c * projAtomToQC M v x :=
    funext fun x ↦ by
      simp only [projAtomToQC_apply, qcInterp_smul]
      have hmul : (∑ j : Fin M.K, (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) *
          (c * v (M.nodes j.succ))) = c * ∑ j : Fin M.K,
            (1 / 2) * (qcNextNode M j - M.nodes j.castSucc) * v (M.nodes j.succ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul]; ring
  rw [externalForceResidual_def, externalForceResidual_def, hproj, qcExtPairing_def,
    qcExtPairing_def, atomExtPairing_def, atomExtPairing_def, mul_sub]
  congr 1
  · have hq : (fun x ↦ qcInterp M (fun t ↦ f t * (c * projAtomToQC M v t)) x) =
        fun x ↦ c * qcInterp M (fun t ↦ f t * projAtomToQC M v t) x := funext fun x ↦ by
      rw [← qcInterp_smul]; congr 1; ext t; ring
    rw [hq, intervalIntegral.integral_const_mul]
  · have ha : (fun x ↦ atomInterp N (fun t ↦ f t * (c * v t)) x) =
        fun x ↦ c * atomInterp N (fun t ↦ f t * v t) x := funext fun x ↦ by
      rw [← atomInterp_smul]; congr 1; ext t; ring
    rw [ha, intervalIntegral.integral_const_mul]

private lemma abs_storedEnergyResidual_le {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    (φ : ℝ → ℝ) {F : ℝ} {y_qc v : ℝ → ℝ} (hy : IsQCDeform M F y_qc)
    (hv : IsAtomisticDisp N v) :
    |storedEnergyResidual M φ F y_qc v| ≤
      storedResidualEstimator M φ y_qc * atomH1Norm N v := by
  let S := { r : ℝ | ∃ w : ℝ → ℝ, IsAtomisticDisp N w ∧ atomH1Norm N w ≤ 1 ∧
    storedEnergyResidual M φ F y_qc w = r }
  have hbdd : BddAbove S := by
    let ε := atomSpacing N
    have hε := atomSpacing_pos M.hN
    let B := ∑ p ∈ activeNodes M, ∑ j : Fin 3,
      ε * |activeNodeJump M φ y_qc p j| / Real.sqrt ε
    refine ⟨B, fun r ⟨w, hw, hw1, hwr⟩ ↦ ?_⟩
    subst hwr
    rw [storedEnergyResidual_eq_sum_crossing_jump M halign φ hy hw]
    dsimp only [B]
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
    let z : ℤ := nodeAtomIndex M p.succ + (j.val : ℤ)
    let ridx : ℤ := ((z - 1) % (N : ℤ)) + 1
    have hmem : ridx ∈ Finset.Icc (1 : ℤ) (N : ℤ) := by
      have h1 := Int.emod_nonneg (z - 1) (Int.natCast_ne_zero.mpr M.hN.ne')
      have h2 := Int.emod_lt_of_pos (z - 1) (Int.natCast_pos.mpr M.hN)
      simp only [ridx, Finset.mem_Icc]; omega
    have hst_eq : atomStrain N (atomVec N w) z = atomStrain N (atomVec N w) ridx := by
      let q : ℤ := (z - 1) / (N : ℤ)
      have hdiv : z = ridx + q * (N : ℤ) := by
        dsimp only [ridx, q]
        linarith [Int.emod_add_mul_ediv (z - 1) (N : ℤ), mul_comm (N : ℤ) ((z - 1) / (N : ℤ))]
      have hper := atomStrain_periodic_of_periodic M.hN hw.periodic
      have hpm := Function.Periodic.int_mul (f := atomStrain N (atomVec N w)) hper q ridx
      rw [show z = ridx + q * (N : ℤ) from hdiv]; exact hpm
    have hst_sq : ε * (atomStrain N (atomVec N w) z) ^ 2 ≤ 1 := by
      rw [hst_eq]
      have hs := Finset.single_le_sum (f := fun ℓ ↦ ε * (atomStrain N (atomVec N w) ℓ) ^ 2)
        (fun _ _ ↦ mul_nonneg hε.le (sq_nonneg _)) hmem
      have hn : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), ε * (atomStrain N (atomVec N w) ℓ) ^ 2) ≤ 1 := by
        have h1 : atomL2Norm N (atomStrain N (atomVec N w)) ≤ 1 := by
          rwa [← atomH1Norm_eq_atomL2Norm M.hN w]
        rw [atomL2Norm_def, atomL2NormSq_def] at h1
        have hsq1 : (Real.sqrt (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            atomSpacing N * (atomStrain N (atomVec N w) ℓ) ^ 2)) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (atomSpacing_nonneg N) (sq_nonneg _)), one_pow] at hsq1
        simpa [ε] using hsq1
      exact hs.trans hn
    have hst_abs : |atomStrain N (atomVec N w) z| ≤ 1 / Real.sqrt ε := by
      have h1 : (Real.sqrt ε * |atomStrain N (atomVec N w) z|) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε.le, sq_abs, one_pow]; exact hst_sq
      have h2 := Real.le_sqrt_of_sq_le h1
      rw [Real.sqrt_sq zero_le_one] at h2
      exact (le_div_iff₀' (Real.sqrt_pos.mpr hε)).mpr h2
    rw [abs_mul, abs_mul, abs_of_nonneg hε.le, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hst_abs (mul_nonneg hε.le (abs_nonneg _))
  exact (abs_apply_le_dualH1Norm_mul (storedEnergyResidual_smul M φ F y_qc) hbdd hv).trans
    (mul_le_mul_of_nonneg_right (dualH1Norm_storedEnergyResidual_le M halign φ hy)
      (atomH1Norm_nonneg N v))

private lemma abs_externalForceResidual_le {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {f v : ℝ → ℝ} (hf : IsAtomisticDisp N f) (hv : IsAtomisticDisp N v) :
    |externalForceResidual M f v| ≤ externalResidualEstimator M f * atomH1Norm N v := by
  let S := { r : ℝ | ∃ w : ℝ → ℝ, IsAtomisticDisp N w ∧ atomH1Norm N w ≤ 1 ∧
    externalForceResidual M f w = r }
  let C := extResidualTerm1 M f + extResidualTerm2 M f + extResidualTerm3 M f +
    extResidualTerm4 M f
  have hC : 0 ≤ C :=
    add_nonneg (add_nonneg (add_nonneg (extResidualTerm1_nonneg M f)
      (extResidualTerm2_nonneg M f)) (extResidualTerm3_nonneg M f)) (extResidualTerm4_nonneg M f)
  have hbdd : BddAbove S := ⟨C, fun _ ⟨w, hw, hw1, hwr⟩ ↦ hwr ▸
    (externalForceResidual_le_sum M halign hf hw).trans (mul_le_of_le_one_right hC hw1)⟩
  exact (abs_apply_le_dualH1Norm_mul (externalForceResidual_smul M f) hbdd hv).trans
    (mul_le_mul_of_nonneg_right (dualH1Norm_externalForceResidual_le M halign hf)
      (atomH1Norm_nonneg N v))

/-! ### 2. Main A Posteriori Deformation-Gradient Error Estimate (Theorem 8) -/

/-- Exact equivalence between the `U^{1,2}` error norm `‖y_a - J_{U_{qc}} y_{qc}‖_{U^{1,2}}`
and the discrete `ℓ²_ε` strain error norm `‖(y_a - J_{U_{qc}} y_{qc})'‖_{ℓ²_ε}`
(`\label{eq:main_errest}`, line 1510). -/
theorem atomH1Norm_error_eq_atomL2Norm {N : ℕ} (hN : 0 < N) (y_a y_qc : ℝ → ℝ) (F : ℝ) :
    atomH1Norm N (fun x ↦ y_a x - projDeformQCToAtom N F y_qc x) =
      atomL2Norm N (atomStrain N (atomVec N (fun x ↦ y_a x - projDeformQCToAtom N F y_qc x))) :=
  atomH1Norm_eq_atomL2Norm hN _

/-- **Theorem 8 (`\label{eq:main_errest}`, `APosteriori.tex`, lines 1495–1582, repaired)**:
under the closeness bound `‖y_a' - (J_{U_{qc}} y_{qc})'‖_{ℓ^∞_ε} ≤ τ` with `τ ≤ r_* / 4` and
`C_{Lip}(r_* / 4) τ ≤ A_*(J_{U_{qc}} y_{qc}) / 2`, the atomistic–QC `U^{1,2}` error satisfies
`‖y_a - J_{U_{qc}} y_{qc}‖_{U^{1,2}} ≤ (2 / A_*(J_{U_{qc}} y_{qc})) * (E_store(y_{qc}) + E_ext(f))`.
-/
theorem abs_atomH1Norm_error_le {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {φ : ℝ → ℝ} {rStar F : ℝ} (hφ : IsInteractionPotential φ rStar)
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
    atomH1Norm N (fun x ↦ y_a x - projDeformQCToAtom N F y_qc x) ≤
      (2 / stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))) *
        (storedResidualEstimator M φ y_qc + externalResidualEstimator M f) := by
  let y_q := projDeformQCToAtom N F y_qc
  let e : ℝ → ℝ := fun x ↦ y_a x - y_q x
  let A_star := stabilityConst N φ (atomVec N y_q)
  have hN := M.hN
  have hq_deform : IsAtomisticDeform N F y_q := isAtomisticDeform_projDeformQCToAtom hy_qc.deform
  have he_disp : IsAtomisticDisp N e := by
    obtain ⟨ua, hua, hya⟩ := (isAtomisticDeform_def N F y_a).mp hy_a.deform
    obtain ⟨uq, huq, hyq⟩ := (isAtomisticDeform_def N F y_q).mp hq_deform
    have he_eq : e = fun x ↦ ua x - uq x := funext fun x ↦ by simp only [e, hya x, hyq x]; ring
    rw [he_eq]
    refine ⟨hN, fun x ↦ by simp [hua.periodic x, huq.periodic x], ?_, ?_⟩
    · ext x
      rw [show (fun t ↦ ua t - uq t) = fun t ↦ ua t + (-1 : ℝ) * uq t from funext fun _ ↦ by ring,
        atomInterp_add, atomInterp_smul, congrFun hua.interp_eq x, congrFun huq.interp_eq x]
      ring
    · rw [intervalIntegral.integral_sub (hua.continuous.intervalIntegrable 0 1)
        (huq.continuous.intervalIntegrable 0 1), hua.integral_zero, huq.integral_zero, sub_zero]
  have he_per : ∀ ℓ : ℤ, atomStrain N (atomVec N e) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N e) ℓ := atomStrain_periodic_of_periodic hN he_disp.periodic
  have ha_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y_a) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N y_a) ℓ := atomStrain_periodic_of_deform hy_a.deform
  have hq_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y_q) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N y_q) ℓ := atomStrain_periodic_of_deform hq_deform
  have hdiff_per : ∀ ℓ : ℤ, (atomStrain N (atomVec N y_a) (ℓ + (N : ℤ)) -
      atomStrain N (atomVec N y_q) (ℓ + (N : ℤ))) =
      atomStrain N (atomVec N y_a) ℓ - atomStrain N (atomVec N y_q) ℓ := fun ℓ ↦ by
    rw [ha_per ℓ, hq_per ℓ]
  have hdiff_linf :
      ∀ ℓ : ℤ, |atomStrain N (atomVec N y_a) ℓ - atomStrain N (atomVec N y_q) ℓ| ≤ τ :=
    fun ℓ ↦ by
      have h_per := (forall_le_iff_Icc_of_periodic hN
        (s := fun m ↦ τ - |atomStrain N (atomVec N y_a) m - atomStrain N (atomVec N y_q) m|)
        (fun m ↦ by simp only [hdiff_per]) 0).mpr fun m hm ↦ sub_nonneg.mpr
        ((abs_le_atomLinfNorm (vb := fun k ↦ atomStrain N (atomVec N y_a) k -
          atomStrain N (atomVec N y_q) k) hm).trans hτ_close)
      linarith [h_per ℓ]
  have hμ_pos : 0 < rStar / 4 := div_pos hφ.rStar_pos (by norm_num)
  have ha_ge : ∀ ℓ : ℤ, rStar / 4 ≤ atomStrain N (atomVec N y_a) ℓ := fun ℓ ↦ by
    have hd := (abs_le.mp (hdiff_linf ℓ)).1
    linarith [hy_min ℓ, hτ1]
  have hq_ge : ∀ ℓ : ℤ, rStar / 4 ≤ atomStrain N (atomVec N y_q) ℓ := fun ℓ ↦ by
    linarith [hy_min ℓ, hφ.rStar_pos]
  have ha_pos : ∀ x : ℝ, 0 < atomInterpDeriv N y_a x :=
    atomInterpDeriv_pos_of_strain_pos hy_a.deform fun ℓ ↦ lt_of_lt_of_le hμ_pos (ha_ge ℓ)
  obtain ⟨s, hs, hmv⟩ := exists_atomStoredEnergyDeriv_sub_eq_hessian_of_ge hφ hμ_pos ha_ge hq_ge e
  let y_θ : ℝ → ℝ := fun x ↦ (1 - s) * y_q x + s * y_a x
  have h_upper : atomStoredEnergyHessian N φ y_θ e e ≤
      (storedResidualEstimator M φ y_qc + externalResidualEstimator M f) * atomH1Norm N e := by
    have heq_res : atomStoredEnergyDeriv N φ y_a e - atomStoredEnergyDeriv N φ y_q e =
        - totalResidual N φ F f y_qc e := by
      rw [atomVariationalEq hφ hy_a ha_pos he_disp, totalResidual_def]
      dsimp only [y_q]; ring
    have hsplit_res := totalResidual_eq_add hφ hy_qc hy_qc_pos hf.periodic he_disp
    have h1 := (neg_le_abs _).trans (abs_storedEnergyResidual_le M halign φ hy_qc.deform he_disp)
    have h2 := (neg_le_abs _).trans (abs_externalForceResidual_le M halign hf he_disp)
    dsimp only [y_θ]; rw [← hmv, heq_res, hsplit_res]; linarith
  have hθ_min : ∀ ℓ : ℤ, rStar / 4 ≤ atomStrain N (atomVec N y_θ) ℓ := fun ℓ ↦ by
    rw [show atomStrain N (atomVec N y_θ) ℓ =
        (1 - s) * atomStrain N (atomVec N y_q) ℓ + s * atomStrain N (atomVec N y_a) ℓ by
      simp only [y_θ, atomStrain_apply, atomVec_apply]; ring]
    nlinarith [hs.1, hs.2, hq_ge ℓ, ha_ge ℓ]
  have hθ_per : ∀ ℓ : ℤ, atomStrain N (atomVec N y_θ) (ℓ + (N : ℤ)) =
      atomStrain N (atomVec N y_θ) ℓ := fun ℓ ↦ by
    rw [show atomStrain N (atomVec N y_θ) (ℓ + (N : ℤ)) =
        (1 - s) * atomStrain N (atomVec N y_q) (ℓ + (N : ℤ)) +
          s * atomStrain N (atomVec N y_a) (ℓ + (N : ℤ)) by
      simp only [y_θ, atomStrain_apply, atomVec_apply]; ring, hq_per ℓ, ha_per ℓ]
    simp only [y_θ, atomStrain_apply, atomVec_apply]; ring
  have hθ_diff_linf : atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_θ) ℓ -
      atomStrain N (atomVec N y_q) ℓ) ≤ τ := by
    refine atomLinfNorm_le_of_forall hτ_pos.le fun ℓ _ ↦ ?_
    rw [show atomStrain N (atomVec N y_θ) ℓ - atomStrain N (atomVec N y_q) ℓ =
        s * (atomStrain N (atomVec N y_a) ℓ - atomStrain N (atomVec N y_q) ℓ) by
      simp only [y_θ, atomStrain_apply, atomVec_apply]; ring,
      abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans (by simpa using hdiff_linf ℓ)
  have h_lip := abs_atomStoredEnergyHessian_sub_le hN hφ hμ_pos hM3 hθ_per hq_per hθ_min hq_ge
    he_disp.periodic he_disp.periodic
  have h_lip' : atomStoredEnergyHessian N φ y_q e e - atomStoredEnergyHessian N φ y_θ e e ≤
      hessianLipConst φ (rStar / 4) * τ * (atomH1Norm N e) ^ 2 := by
    have h1 := (neg_le_abs _).trans h_lip
    rw [neg_sub] at h1
    have h2 : hessianLipConst φ (rStar / 4) *
        atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_θ) ℓ - atomStrain N (atomVec N y_q) ℓ) *
        atomH1Norm N e * atomH1Norm N e ≤
        hessianLipConst φ (rStar / 4) * τ * (atomH1Norm N e) ^ 2 := by
      rw [mul_assoc _ (atomH1Norm N e), ← sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hθ_diff_linf (hessianLipConst_nonneg φ _)) (sq_nonneg _)
    exact h1.trans h2
  have h_stab := atomStoredEnergyHessian_ge_stabilityConst hφ hy_qc.deform hy_min he_disp
  have h_quad : (A_star / 2) * (atomH1Norm N e) ^ 2 ≤
      (storedResidualEstimator M φ y_qc + externalResidualEstimator M f) * atomH1Norm N e := by
    have h_low : (A_star / 2) * (atomH1Norm N e) ^ 2 ≤
        (A_star - hessianLipConst φ (rStar / 4) * τ) * (atomH1Norm N e) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hτ2]) (sq_nonneg _)
    have h_mid : (A_star - hessianLipConst φ (rStar / 4) * τ) * (atomH1Norm N e) ^ 2 ≤
        atomStoredEnergyHessian N φ y_θ e e := by
      dsimp only [A_star, y_q]; linarith
    exact h_low.trans (h_mid.trans h_upper)
  rcases eq_or_lt_of_le (atomH1Norm_nonneg N e) with hn0 | hn_pos
  · rw [← hn0]
    exact mul_nonneg (div_nonneg (by norm_num) hA_pos.le)
      (add_nonneg (storedResidualEstimator_nonneg _ _ _) (by
        rw [externalResidualEstimator_def]; positivity))
  · have h_lin : A_star / 2 * atomH1Norm N e ≤
        storedResidualEstimator M φ y_qc + externalResidualEstimator M f := by
      nlinarith [sq (atomH1Norm N e)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (show (0 : ℝ) < A_star from hA_pos)]
    linarith

/-- **Counterexample to the literal `L²[0,1]` displacement norm typo
(`APosteriori.tex`, line 1510)**: there exists `u ∈ IsAtomisticDisp 2` with
`‖u‖_{L²([0, 1])} ≠ ‖u'‖_{ℓ²_ε}`. -/
theorem l2_disp_ne_l2_strain_counterexample :
    ∃ (N : ℕ) (u : ℝ → ℝ), IsAtomisticDisp N u ∧
      Real.sqrt (∫ x in (0 : ℝ)..1, (u x) ^ 2) ≠
        atomL2Norm N (atomStrain N (atomVec N u)) := by
  let g0 : ℝ → ℝ := fun t ↦ if ⌊t / atomSpacing 2⌋ % 2 = 0 then (1 / 2 : ℝ) else -1 / 2
  let u0 : ℝ → ℝ := atomInterp 2 g0
  have h2 : (0 : ℕ) < 2 := by decide
  have hε : atomSpacing 2 = 1 / 2 := by norm_num [atomSpacing_def]
  have hg0_at : ∀ ℓ : ℤ, g0 ((ℓ : ℝ) * atomSpacing 2) =
      if ℓ % 2 = 0 then (1 / 2 : ℝ) else -1 / 2 := fun ℓ ↦ by
    simp [g0, mul_div_cancel_right₀ _ (atomSpacing_pos h2).ne', Int.floor_intCast]
  have hu0_at : ∀ ℓ : ℤ, u0 ((ℓ : ℝ) * atomSpacing 2) =
      if ℓ % 2 = 0 then (1 / 2 : ℝ) else -1 / 2 := fun ℓ ↦ by
    dsimp only [u0]; rw [atomInterp_atom h2, hg0_at]
  have hu0_per : Function.Periodic u0 1 := periodic_atomInterp 2 fun x ↦ by
    have hfl : ⌊(x + 1) / atomSpacing 2⌋ = ⌊x / atomSpacing 2⌋ + 2 := by
      rw [show (x + 1) / atomSpacing 2 = x / atomSpacing 2 + (2 : ℤ) by rw [hε]; ring,
        Int.floor_add_intCast]
    simp [g0, hfl]
  have hu0_p1 : atomInterp 2 u0 = u0 := funext fun x ↦ by
    rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h2.ne',
      endpointAffineInterp_apply, hu0_at, hu0_at]
    conv_rhs => dsimp only [u0]; rw [atomInterp_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2.ne', endpointAffineInterp_apply, hg0_at, hg0_at]
  have hu0_int : (∫ x in (0 : ℝ)..1, u0 x) = 0 := by
    have heq : (∫ x in (0 : ℝ)..1, u0 x) = ∫ x in (0 : ℝ)..1, atomInterp 2 u0 x := by
      rw [hu0_p1]
    rw [heq, integral_atomInterp_eq_sum h2 hu0_per]
    have h12 : (Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ)) = {1, 2} := by ext z; simp; omega
    rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : u0 (((1 : ℤ) : ℝ) * atomSpacing 2) = -1 / 2 := by rw [hu0_at]; norm_num
    have h2' : u0 (((2 : ℤ) : ℝ) * atomSpacing 2) = 1 / 2 := by rw [hu0_at]; norm_num
    rw [h1, h2']; norm_num
  have hu_disp : IsAtomisticDisp 2 u0 := ⟨h2, hu0_per, hu0_p1, hu0_int⟩
  refine ⟨2, u0, hu_disp, ?_⟩
  have hl2 : (∫ x in (0 : ℝ)..1, (u0 x) ^ 2) = 1 / 12 := by
    have h1 : ∀ x ∈ Ico (0 : ℝ) (1 / 2), u0 x = 1 / 2 - 2 * x := fun x hx ↦ by
      have hx' : x ∈ Ico ((0 : ℤ) * atomSpacing 2) (((0 + 1 : ℤ) : ℝ) * atomSpacing 2) := by
        rw [hε]; simpa using hx
      have ha : u0 x = endpointAffineInterp ((0 : ℤ) * atomSpacing 2)
          (((0 + 1 : ℤ) : ℝ) * atomSpacing 2) g0 x := atomInterp_eq_on_Ico h2 g0 0 hx'
      rw [ha, endpointAffineInterp_apply, hg0_at 0, hg0_at (0 + 1), hε]
      norm_num; ring
    have h2i : ∀ x ∈ Ico (1 / 2 : ℝ) 1, u0 x = 2 * x - 3 / 2 := fun x hx ↦ by
      have hx' : x ∈ Ico ((1 : ℤ) * atomSpacing 2) (((1 + 1 : ℤ) : ℝ) * atomSpacing 2) := by
        rw [hε]; simpa [show ((1 + 1 : ℤ) : ℝ) * (1 / 2) = 1 by norm_num] using hx
      have ha : u0 x = endpointAffineInterp ((1 : ℤ) * atomSpacing 2)
          (((1 + 1 : ℤ) : ℝ) * atomSpacing 2) g0 x := atomInterp_eq_on_Ico h2 g0 1 hx'
      rw [ha, endpointAffineInterp_apply, hg0_at 1, hg0_at (1 + 1), hε]
      norm_num; ring
    have hint1 :
        (∫ x in (0 : ℝ)..(1 / 2), (u0 x) ^ 2) = ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - 2 * x) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [h1 x ⟨hx.1.le, hx.2⟩]
    have hint2 :
        (∫ x in (1 / 2 : ℝ)..1, (u0 x) ^ 2) = ∫ x in (1 / 2 : ℝ)..1, (2 * x - 3 / 2) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [h2i x ⟨hx.1.le, hx.2⟩]
    have hi1 : (∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - 2 * x) ^ 2) = 1 / 24 := by
      let F1 : ℝ → ℝ :=
        fun x ↦ (-1 / 6 : ℝ) * ((1 / 2 - 2 * x) * ((1 / 2 - 2 * x) * (1 / 2 - 2 * x)))
      have hd : ∀ x ∈ [[(0 : ℝ), (1 / 2 : ℝ)]], HasDerivAt F1 ((1 / 2 - 2 * x) ^ 2) x :=
        fun x _ ↦ by
          have hl : HasDerivAt (fun t : ℝ ↦ 1 / 2 - 2 * t) (-2) x :=
            ((hasDerivAt_const x (1 / 2 : ℝ)).sub
              ((hasDerivAt_id x).const_mul 2)).congr_deriv (by norm_num)
          exact ((hl.fun_mul (hl.fun_mul hl)).const_mul (-1 / 6 : ℝ)).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 - 2 * x) ^ 2) volume 0 (1 / 2) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F1]; norm_num
    have hi2 : (∫ x in (1 / 2 : ℝ)..1, (2 * x - 3 / 2) ^ 2) = 1 / 24 := by
      let F2 : ℝ → ℝ :=
        fun x ↦ (1 / 6 : ℝ) * ((2 * x - 3 / 2) * ((2 * x - 3 / 2) * (2 * x - 3 / 2)))
      have hd : ∀ x ∈ [[(1 / 2 : ℝ), (1 : ℝ)]], HasDerivAt F2 ((2 * x - 3 / 2) ^ 2) x :=
        fun x _ ↦ by
          have hl : HasDerivAt (fun t : ℝ ↦ 2 * t - 3 / 2) 2 x :=
            (((hasDerivAt_id x).const_mul 2).sub
              (hasDerivAt_const x (3 / 2 : ℝ))).congr_deriv (by norm_num)
          exact ((hl.fun_mul (hl.fun_mul hl)).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun x : ℝ ↦ (2 * x - 3 / 2) ^ 2) volume (1 / 2) 1 :=
        (((continuous_const.mul continuous_id).sub continuous_const).pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      dsimp only [F2]; norm_num
    have hcont : Continuous (fun x ↦ (u0 x) ^ 2) := hu_disp.continuous.pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
      hint1, hint2, hi1, hi2]
    norm_num
  have hl2_st : atomL2Norm 2 (atomStrain 2 (atomVec 2 u0)) = 2 := by
    rw [atomL2Norm_def, atomL2NormSq_def]
    have h12 : (Finset.Icc (1 : ℤ) ((2 : ℕ) : ℤ)) = {1, 2} := by ext z; simp; omega
    rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hs1 : atomStrain 2 (atomVec 2 u0) 1 = -2 := by
      rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (1 - 1 : ℤ) = 0 by rfl,
        hu0_at 1, hu0_at 0, hε]; norm_num
    have hs2 : atomStrain 2 (atomVec 2 u0) 2 = 2 := by
      rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (2 - 1 : ℤ) = 1 by rfl,
        hu0_at 2, hu0_at 1, hε]; norm_num
    rw [hs1, hs2, hε]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hl2, hl2_st]
  intro h
  have hsq := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### 3. Atomistic Total-Energy Quadratic Lipschitz Estimate (Lemma 9) -/

/-- Repaired local Lipschitz constant `C^E_{Lip} = (1 / 2) M_2([μ, +∞)) + 2 M_2([2μ, +∞))`
for Lemma 9 (`\label{EnergyDifference}`, line 1611, correcting `M_3([2μ, +∞))` to
`M_2([2μ, +∞))`). -/
def energyLipConst (φ : ℝ → ℝ) (μ : ℝ) : ℝ :=
  (1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 2 φ (Ici (2 * μ))

/-- Definitional unfolding of `energyLipConst`. -/
theorem energyLipConst_def (φ : ℝ → ℝ) (μ : ℝ) :
    energyLipConst φ μ =
      (1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 2 φ (Ici (2 * μ)) := by rfl

/-- Nonnegativity of `energyLipConst`. -/
theorem energyLipConst_nonneg (φ : ℝ → ℝ) (μ : ℝ) : 0 ≤ energyLipConst φ μ := by
  rw [energyLipConst_def]
  linarith [derivSupNorm_nonneg 2 φ (Ici μ), derivSupNorm_nonneg 2 φ (Ici (2 * μ))]

/-- Literal formula `(1 / 2) M_2([μ, +∞)) + 2 M_3([2μ, +∞))` from `APosteriori.tex` line 1611. -/
def paperEnergyLipConst (φ : ℝ → ℝ) (μ : ℝ) : ℝ :=
  (1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 3 φ (Ici (2 * μ))

/-- Definitional unfolding of `paperEnergyLipConst`. -/
theorem paperEnergyLipConst_def (φ : ℝ → ℝ) (μ : ℝ) :
    paperEnergyLipConst φ μ =
      (1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 3 φ (Ici (2 * μ)) := by rfl

/-- **Lemma 9 (`APosteriori.tex`, lines 1603–1649, repaired)**:
if `y` is a local minimizer of `E_a` (`IsAtomisticSolution`), `z ∈ Y`, and both `y` and `z` have
strains `≥ μ > 0`, then
`|E_a(y) - E_a(z)| ≤ energyLipConst φ μ * ‖(y - z)'‖_{ℓ²_ε}^2`. -/
theorem abs_atomTotalEnergy_sub_le {N : ℕ} {φ : ℝ → ℝ} {rStar μ F : ℝ}
    (hφ : IsInteractionPotential φ rStar) (hμ : 0 < μ)
    (hM2 : BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici μ))
    {f y z : ℝ → ℝ} (hf : Function.Periodic f 1)
    (hy : IsAtomisticSolution N φ F f y) (hz : IsAtomisticDeform N F z)
    (hy_min : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ)
    (hz_min : ∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ) :
    |atomTotalEnergy N φ F f y - atomTotalEnergy N φ F f z| ≤
      energyLipConst φ μ * (atomH1Norm N (fun x ↦ y x - z x)) ^ 2 := by
  obtain ⟨uy, huy, hy_eq⟩ := (isAtomisticDeform_def N F y).mp hy.deform
  obtain ⟨uz, huz, hz_eq⟩ := (isAtomisticDeform_def N F z).mp hz
  have hN := huy.pos
  let e : ℝ → ℝ := fun x ↦ z x - y x
  have he_eq : e = fun x ↦ uz x - uy x := funext fun x ↦ by simp only [e, hz_eq x, hy_eq x]; ring
  have he_disp : IsAtomisticDisp N e := by
    rw [he_eq]
    refine ⟨hN, fun x ↦ by simp [huz.periodic x, huy.periodic x], ?_, ?_⟩
    · ext x
      rw [show (fun t ↦ uz t - uy t) = fun t ↦ uz t + (-1 : ℝ) * uy t from funext fun _ ↦ by ring,
        atomInterp_add, atomInterp_smul, congrFun huz.interp_eq x, congrFun huy.interp_eq x]
      ring
    · rw [intervalIntegral.integral_sub (huz.continuous.intervalIntegrable 0 1)
        (huy.continuous.intervalIntegrable 0 1), huz.integral_zero, huy.integral_zero, sub_zero]
  have hy_pos : ∀ x : ℝ, 0 < atomInterpDeriv N y x :=
    atomInterpDeriv_pos_of_strain_pos hy.deform fun ℓ ↦ lt_of_lt_of_le hμ (hy_min ℓ)
  have hvar := atomVariationalEq hφ hy hy_pos he_disp
  have hext : atomExtPairing N f (fun x ↦ z x - F * x) -
      atomExtPairing N f (fun x ↦ y x - F * x) = atomExtPairing N f e := by
    have hz_u : (fun x ↦ z x - F * x) = uz := funext fun x ↦ by rw [hz_eq x]; ring
    have hy_u : (fun x ↦ y x - F * x) = uy := funext fun x ↦ by rw [hy_eq x]; ring
    rw [hz_u, hy_u, he_eq, atomExtPairing_eq_sum hN hf huz.periodic,
      atomExtPairing_eq_sum hN hf huy.periodic,
      atomExtPairing_eq_sum hN hf (fun x ↦ by simp [huz.periodic x, huy.periodic x]),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [atomVec_apply]; ring
  have htot : atomTotalEnergy N φ F f y - atomTotalEnergy N φ F f z =
      -(atomStoredEnergy N φ z - atomStoredEnergy N φ y - atomStoredEnergyDeriv N φ y e) := by
    rw [atomTotalEnergy_def, atomTotalEnergy_def, hvar, ← hext]; ring
  have hrem := abs_atomStoredEnergy_taylor_remainder_le hφ hμ hM2 hy_min hz_min
    (atomStrain_periodic_of_periodic hN he_disp.periodic)
  have hnorm : (atomH1Norm N (fun x ↦ y x - z x)) ^ 2 =
      atomL2NormSq N (atomStrain N (atomVec N e)) := by
    rw [atomH1Norm_eq_atomL2Norm hN, atomL2Norm_def, atomL2NormSq_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _)),
      atomL2NormSq_def]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      simp only [e, atomStrain_apply, atomVec_apply]; ring
  rw [← energyLipConst_def] at hrem
  rw [htot, abs_neg, hnorm]
  exact hrem

/-! ### 4. Counterexample to `M_3([2μ, +∞))` in `paperEnergyLipConst` (Lemma 9) -/

private noncomputable def phiEx6 (t : ℝ) : ℝ := (100000000 : ℝ) * Real.arctan ((t - 3000) / 1000)

private lemma hasDerivAt_phiEx6 (x : ℝ) :
    HasDerivAt phiEx6 ((100000 : ℝ) / (1 + ((x - 3000) / 1000) ^ 2)) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ (t - 3000) / 1000) (1 / 1000) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (3000 : ℝ)).mul_const (1 / 1000 : ℝ)
  have h0 : HasDerivAt (fun t : ℝ ↦ (100000000 : ℝ) * Real.arctan ((t - 3000) / 1000))
      ((100000 : ℝ) / (1 + ((x - 3000) / 1000) ^ 2)) x :=
    (hu.arctan.const_mul (100000000 : ℝ)).congr_deriv (by ring)
  exact h0

private lemma deriv_phiEx6 (x : ℝ) :
    deriv phiEx6 x = (100000 : ℝ) / (1 + ((x - 3000) / 1000) ^ 2) := (hasDerivAt_phiEx6 x).deriv

private lemma hasDerivAt_deriv_phiEx6 (x : ℝ) :
    HasDerivAt (deriv phiEx6) (-200 * ((x - 3000) / 1000) /
      (1 + ((x - 3000) / 1000) ^ 2) ^ 2) x := by
  rw [show deriv phiEx6 = fun t ↦ (100000 : ℝ) / (1 + ((t - 3000) / 1000) ^ 2) from
    funext deriv_phiEx6]
  have hu : HasDerivAt (fun t : ℝ ↦ (t - 3000) / 1000) (1 / 1000) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (3000 : ℝ)).mul_const (1 / 1000 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((t - 3000) / 1000) ^ 2)
      (2 * ((x - 3000) / 1000) * (1 / 1000)) x :=
    ((hu.fun_mul hu).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ sq _)).congr_deriv (by ring)
  have hd : HasDerivAt (fun t ↦ 1 + ((t - 3000) / 1000) ^ 2)
      (2 * ((x - 3000) / 1000) * (1 / 1000)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hsq).congr_deriv (by ring)
  have hne : 1 + ((x - 3000) / 1000) ^ 2 ≠ 0 := by positivity
  exact ((hasDerivAt_const x (100000 : ℝ)).div hd hne).congr_deriv (by ring)

private lemma iteratedDeriv_two_phiEx6 (x : ℝ) :
    iteratedDeriv 2 phiEx6 x =
      -200 * ((x - 3000) / 1000) / (1 + ((x - 3000) / 1000) ^ 2) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_phiEx6 x).deriv

private lemma hasDerivAt_iteratedDeriv_two_phiEx6 (x : ℝ) :
    HasDerivAt (iteratedDeriv 2 phiEx6)
      ((1 / 5) * (3 * ((x - 3000) / 1000) ^ 2 - 1) /
        (1 + ((x - 3000) / 1000) ^ 2) ^ 3) x := by
  rw [show iteratedDeriv 2 phiEx6 = fun t ↦ -200 * ((t - 3000) / 1000) /
      (1 + ((t - 3000) / 1000) ^ 2) ^ 2 from funext iteratedDeriv_two_phiEx6]
  have hu : HasDerivAt (fun t : ℝ ↦ (t - 3000) / 1000) (1 / 1000) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (3000 : ℝ)).mul_const (1 / 1000 : ℝ)
  have hnum : HasDerivAt (fun t ↦ -200 * ((t - 3000) / 1000)) (-200 * (1 / 1000)) x :=
    hu.const_mul (-200)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((t - 3000) / 1000) ^ 2)
      (2 * ((x - 3000) / 1000) * (1 / 1000)) x :=
    ((hu.fun_mul hu).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ sq _)).congr_deriv (by ring)
  have hden1 : HasDerivAt (fun t ↦ 1 + ((t - 3000) / 1000) ^ 2)
      (2 * ((x - 3000) / 1000) * (1 / 1000)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hsq).congr_deriv (by ring)
  have hden : HasDerivAt (fun t ↦ (1 + ((t - 3000) / 1000) ^ 2) ^ 2)
      (2 * (1 + ((x - 3000) / 1000) ^ 2) * (2 * ((x - 3000) / 1000) * (1 / 1000))) x :=
    ((hden1.fun_mul hden1).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ sq _)).congr_deriv (by ring)
  have hne : (1 + ((x - 3000) / 1000) ^ 2) ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hne).congr_deriv ?_
  have h1 : 1 + ((x - 3000) / 1000) ^ 2 ≠ 0 := by positivity
  field_simp [h1]; ring

private lemma isInteractionPotential_phiEx6 : IsInteractionPotential phiEx6 3000 := by
  have hcd : ContDiff ℝ 3 phiEx6 := by
    change ContDiff ℝ 3 (fun t ↦ (100000000 : ℝ) * Real.arctan ((t - 3000) / 1000))
    exact contDiff_const.mul (Real.contDiff_arctan.comp
      ((contDiff_id.sub contDiff_const).div_const 1000))
  refine ⟨by norm_num, hcd.contDiffOn, ?_, ?_⟩
  · refine convexOn_of_deriv2_nonneg' (convex_Ioo 0 3000)
      (fun x _ ↦ (hasDerivAt_phiEx6 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_phiEx6 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_phiEx6 x).deriv]
    exact div_nonneg (by linarith [hx.2]) (sq_nonneg _)
  · refine concaveOn_of_deriv2_nonpos' (convex_Ioi 3000)
      (fun x _ ↦ (hasDerivAt_phiEx6 x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ (hasDerivAt_deriv_phiEx6 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      (hasDerivAt_deriv_phiEx6 x).deriv]
    simp only [mem_Ioi] at hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private def ex6Vec : ℤ → ℝ
  | 0 => -1 / 4 | 1 => 0 | 2 => 1 / 4 | 3 => 0 | 4 => -1 / 4 | _ => 0

private lemma ex6_periodic_strain :
    let u0 : ℝ → ℝ := atomInterp 4 (fun t ↦ ex6Vec (⌊t / atomSpacing 4⌋ % 4))
    IsAtomisticDisp 4 u0 ∧
      atomStrain 4 (atomVec 4 u0) 1 = 1 ∧ atomStrain 4 (atomVec 4 u0) 2 = 1 ∧
      atomStrain 4 (atomVec 4 u0) 3 = -1 ∧ atomStrain 4 (atomVec 4 u0) 4 = -1 := by
  let u0 : ℝ → ℝ := atomInterp 4 (fun t ↦ ex6Vec (⌊t / atomSpacing 4⌋ % 4))
  have h4 : (0 : ℕ) < 4 := by decide
  have hε : atomSpacing 4 = 1 / 4 := by norm_num [atomSpacing_def]
  have hu0_at : ∀ ℓ : ℤ, u0 ((ℓ : ℝ) * atomSpacing 4) = ex6Vec (ℓ % 4) := fun ℓ ↦ by
    dsimp only [u0]; rw [atomInterp_atom h4, mul_div_cancel_right₀ _ (atomSpacing_pos h4).ne',
      Int.floor_intCast]
  have hu0_per : Function.Periodic u0 1 := periodic_atomInterp 4 fun x ↦ by
    have hfl : ⌊(x + 1) / atomSpacing 4⌋ = ⌊x / atomSpacing 4⌋ + 4 := by
      rw [show (x + 1) / atomSpacing 4 = x / atomSpacing 4 + (4 : ℤ) by rw [hε]; ring,
        Int.floor_add_intCast]
    simp [hfl]
  have hu0_p1 : atomInterp 4 u0 = u0 := funext fun x ↦ by
    rw [atomInterp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h4.ne',
      endpointAffineInterp_apply, hu0_at, hu0_at]
    conv_rhs => dsimp only [u0]; rw [atomInterp_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h h4.ne', endpointAffineInterp_apply,
      mul_div_cancel_right₀ _ (atomSpacing_pos h4).ne',
      mul_div_cancel_right₀ _ (atomSpacing_pos h4).ne', Int.floor_intCast, Int.floor_intCast]
  have hu0_int : (∫ x in (0 : ℝ)..1, u0 x) = 0 := by
    have heq : (∫ x in (0 : ℝ)..1, u0 x) = ∫ x in (0 : ℝ)..1, atomInterp 4 u0 x := by
      rw [hu0_p1]
    rw [heq, integral_atomInterp_eq_sum h4 hu0_per]
    have h14 : (Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ)) = {1, 2, 3, 4} := by ext z; simp; omega
    rw [h14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h0' : u0 (((4 : ℤ) : ℝ) * atomSpacing 4) = -1 / 4 := by
      rw [hu0_at]; simp [ex6Vec]
    have h1' : u0 (((1 : ℤ) : ℝ) * atomSpacing 4) = 0 := by rw [hu0_at]; simp [ex6Vec]
    have h2' : u0 (((2 : ℤ) : ℝ) * atomSpacing 4) = 1 / 4 := by
      rw [hu0_at]; simp [ex6Vec]
    have h3' : u0 (((3 : ℤ) : ℝ) * atomSpacing 4) = 0 := by rw [hu0_at]; simp [ex6Vec]
    rw [h0', h1', h2', h3']; norm_num
  have hu_at0 : u0 (((0 : ℤ) : ℝ) * atomSpacing 4) = -1 / 4 := by
    rw [hu0_at]; simp [ex6Vec]
  have hu_at1 : u0 (((1 : ℤ) : ℝ) * atomSpacing 4) = 0 := by rw [hu0_at]; simp [ex6Vec]
  have hu_at2 : u0 (((2 : ℤ) : ℝ) * atomSpacing 4) = 1 / 4 := by
    rw [hu0_at]; simp [ex6Vec]
  have hu_at3 : u0 (((3 : ℤ) : ℝ) * atomSpacing 4) = 0 := by rw [hu0_at]; simp [ex6Vec]
  have hu_at4 : u0 (((4 : ℤ) : ℝ) * atomSpacing 4) = -1 / 4 := by
    rw [hu0_at]; simp [ex6Vec]
  dsimp only [u0] at hu_at0 hu_at1 hu_at2 hu_at3 hu_at4
  refine ⟨⟨h4, hu0_per, hu0_p1, hu0_int⟩, ?_, ?_, ?_, ?_⟩
  · rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (1 - 1 : ℤ) = 0 by rfl,
      hu_at1, hu_at0, hε]; norm_num
  · rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (2 - 1 : ℤ) = 1 by rfl,
      hu_at2, hu_at1, hε]; norm_num
  · rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (3 - 1 : ℤ) = 2 by rfl,
      hu_at3, hu_at2, hε]; norm_num
  · rw [atomStrain_apply, atomVec_apply, atomVec_apply, show (4 - 1 : ℤ) = 3 by rfl,
      hu_at4, hu_at3, hε]; norm_num

/-- **Counterexample to `M_3([2μ, +∞))` in `Lemma 9` (`APosteriori.tex`, line 1611)**:
on a genuine atomistic minimizer `y ∈ argmin E_a` (`IsAtomisticSolution 4 phiEx6 1250 0 y`),
`z ∈ Y`, and `μ = 1` with `y'_ℓ, z'_ℓ ≥ 1`, the literal formula `paperEnergyLipConst` violates
`|E_a(y) - E_a(z)| ≤ C^E_{Lip} ‖(y - z)'‖²_{ℓ²_ε}`. -/
theorem lemma9_M3_counterexample :
    ∃ (N : ℕ) (φ : ℝ → ℝ) (rStar μ F : ℝ) (f y z : ℝ → ℝ),
      IsInteractionPotential φ rStar ∧ 0 < μ ∧ Function.Periodic f 1 ∧
      BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici μ) ∧
      BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (2 * μ)) ∧
      IsAtomisticSolution N φ F f y ∧ IsAtomisticDeform N F z ∧
      (∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N y) ℓ) ∧
      (∀ ℓ : ℤ, μ ≤ atomStrain N (atomVec N z) ℓ) ∧
      paperEnergyLipConst φ μ * (atomH1Norm N (fun x ↦ y x - z x)) ^ 2 <
        |atomTotalEnergy N φ F f y - atomTotalEnergy N φ F f z| := by
  let N : ℕ := 4
  let φ := phiEx6
  let rStar : ℝ := 3000
  let μ : ℝ := 1
  let F : ℝ := 1250
  let f : ℝ → ℝ := fun _ ↦ 0
  let y : ℝ → ℝ := fun x ↦ 1250 * x
  let u0 : ℝ → ℝ := atomInterp 4 (fun t ↦ ex6Vec (⌊t / atomSpacing 4⌋ % 4))
  let z : ℝ → ℝ := fun x ↦ 1250 * x + u0 x
  have h4 : (0 : ℕ) < 4 := by decide
  have hφ : IsInteractionPotential φ 3000 := isInteractionPotential_phiEx6
  have hM2_all : ∀ ξ : ℝ, |iteratedDeriv 2 φ ξ| ≤ 100 := fun ξ ↦ by
    rw [show iteratedDeriv 2 φ ξ = -200 * ((ξ - 3000) / 1000) /
        (1 + ((ξ - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 ξ]
    let u := (ξ - 3000) / 1000
    have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul,
      show |(-200 : ℝ)| = 200 by norm_num]
    have h2 : 2 * |u| ≤ 1 + u ^ 2 := by
      nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
    have h1 : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
    nlinarith [sq_nonneg (1 + u ^ 2 - 1)]
  have hM3_all : ∀ ξ : ℝ, |iteratedDeriv 3 φ ξ| ≤ 3 / 5 := fun ξ ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 φ = fun t ↦ iteratedDeriv 2 phiEx6 t from rfl,
      (hasDerivAt_iteratedDeriv_two_phiEx6 ξ).deriv]
    let u := (ξ - 3000) / 1000
    have hden : 0 < (1 + u ^ 2) ^ 3 := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, show |(1 / 5 : ℝ)| = 1 / 5 by norm_num]
    have hnum : |3 * u ^ 2 - 1| ≤ 3 * (1 + u ^ 2) := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg u]
    have h1 : (1 + u ^ 2) ≤ (1 + u ^ 2) ^ 3 := by
      nlinarith [sq_nonneg u, sq_nonneg (1 + u ^ 2)]
    linarith
  have hM2 : BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici μ) :=
    ⟨100, fun _ ⟨ξ, _, heq⟩ ↦ heq ▸ hM2_all ξ⟩
  have hM3 : BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (2 * μ)) :=
    ⟨3 / 5, fun _ ⟨ξ, _, heq⟩ ↦ heq ▸ hM3_all ξ⟩
  have hy_st : ∀ ℓ : ℤ, atomStrain 4 (atomVec 4 y) ℓ = 1250 := fun ℓ ↦ by
    rw [atomStrain_apply, atomVec_apply, atomVec_apply]
    have hε := (atomSpacing_pos h4).ne'
    dsimp only [y]; push_cast; field_simp [hε]; ring
  have hy_deform : IsAtomisticDeform 4 1250 y :=
    (isAtomisticDeform_def 4 1250 y).mpr ⟨fun _ ↦ 0, isAtomisticDisp_zero h4, fun _ ↦ by ring⟩
  have hy_sol : IsAtomisticSolution 4 φ 1250 f y := by
    refine ⟨hy_deform, ⟨100, by norm_num, fun v hv hv_norm ↦ ?_⟩⟩
    have hv_per := atomStrain_periodic_of_periodic h4 hv.periodic
    have hv_bd : ∀ ℓ : ℤ, |atomStrain 4 (atomVec 4 v) ℓ| ≤ 100 := fun ℓ ↦ by
      have h := (forall_le_iff_Icc_of_periodic h4
        (s := fun m ↦ 100 - |atomStrain 4 (atomVec 4 v) m|)
        (fun m ↦ by simp only [hv_per]) 0).mpr (fun m hm ↦ sub_nonneg.mpr
          ((abs_le_atomLinfNorm (vb := atomStrain 4 (atomVec 4 v)) hm).trans hv_norm.le)) ℓ
      linarith
    have hvar0 : atomStoredEnergyDeriv 4 φ y v = 0 := by
      have hy_lin : y = fun x ↦ 1250 * x := rfl
      rw [hy_lin]
      exact atomStoredEnergyDeriv_linear_eq_zero h4 φ 1250 hv.periodic
    have hext0 : ∀ g : ℝ → ℝ, atomExtPairing 4 f g = 0 := fun g ↦ by
      rw [atomExtPairing_def]
      have hfn : (fun x ↦ f x * g x) = fun _ ↦ 0 := funext fun x ↦ by simp [f]
      rw [hfn, show atomInterp 4 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
        simpa using atomInterp_smul 4 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
    rw [atomTotalEnergy_def, atomTotalEnergy_def, hext0, hext0, sub_zero, sub_zero]
    rw [atomStoredEnergy_eq_strain_sum 4 φ y,
      atomStoredEnergy_eq_strain_sum 4 φ (fun x ↦ y x + v x)]
    have hdiff_eq : atomSpacing 4 *
          (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ)) +
        atomSpacing 4 *
          (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
              atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1))) -
        (atomSpacing 4 *
            (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ), φ (atomStrain 4 (atomVec 4 y) ℓ)) +
          atomSpacing 4 * (∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)))) -
        atomStoredEnergyDeriv 4 φ y v =
      (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ) - φ (atomStrain 4 (atomVec 4 y) ℓ) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 v) ℓ)) +
      (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
            atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1)) -
          φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
            (atomStrain 4 (atomVec 4 v) ℓ + atomStrain 4 (atomVec 4 v) (ℓ + 1)))) := by
      rw [atomStoredEnergyDeriv_eq_strain_sum 4 φ y v]
      simp only [Finset.sum_sub_distrib]
      ring
    have hnn1 : ∀ ℓ : ℤ, 0 ≤ φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ) -
        φ (atomStrain 4 (atomVec 4 y) ℓ) -
        deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 v) ℓ := fun ℓ ↦ by
      have ha : 0 < atomStrain 4 (atomVec 4 y) ℓ := by rw [hy_st]; norm_num
      have hst_sum : atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ =
          atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 v) ℓ := by
        simp only [atomStrain_apply, atomVec_apply]; ring
      have hb_pos : 0 < atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ := by
        rw [hst_sum, hy_st]; linarith [(abs_le.mp (hv_bd ℓ)).1]
      have hb_lt : atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ < 3000 := by
        rw [hst_sum, hy_st]; linarith [(abs_le.mp (hv_bd ℓ)).2]
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two ha hb_pos
      have hc_lt : c < 3000 := lt_of_le_of_lt hc.2 (max_lt (by rw [hy_st]; norm_num) hb_lt)
      have hc_nn : 0 ≤ iteratedDeriv 2 φ c := by
        rw [show iteratedDeriv 2 φ c = -200 * ((c - 3000) / 1000) /
          (1 + ((c - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 c]
        exact div_nonneg (by linarith) (sq_nonneg _)
      rw [show atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ - atomStrain 4 (atomVec 4 y) ℓ =
        atomStrain 4 (atomVec 4 v) ℓ by rw [hst_sum]; ring] at htc
      rw [htc]; positivity
    have hnn2 : ∀ ℓ : ℤ, 0 ≤ φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
          atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1)) -
        φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
        deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
          (atomStrain 4 (atomVec 4 v) ℓ + atomStrain 4 (atomVec 4 v) (ℓ + 1)) := fun ℓ ↦ by
      have ha : 0 < atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1) := by
        rw [hy_st, hy_st]; norm_num
      have hst_sum : atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
          atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1) =
          (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) +
            (atomStrain 4 (atomVec 4 v) ℓ + atomStrain 4 (atomVec 4 v) (ℓ + 1)) := by
        simp only [atomStrain_apply, atomVec_apply]; ring
      have hb_pos : 0 < atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
          atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1) := by
        rw [hst_sum, hy_st, hy_st]
        linarith [(abs_le.mp (hv_bd ℓ)).1, (abs_le.mp (hv_bd (ℓ + 1))).1]
      have hb_lt : atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
          atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1) < 3000 := by
        rw [hst_sum, hy_st, hy_st]
        linarith [(abs_le.mp (hv_bd ℓ)).2, (abs_le.mp (hv_bd (ℓ + 1))).2]
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two ha hb_pos
      have hc_lt : c < 3000 := lt_of_le_of_lt hc.2 (max_lt (by rw [hy_st, hy_st]; norm_num) hb_lt)
      have hc_nn : 0 ≤ iteratedDeriv 2 φ c := by
        rw [show iteratedDeriv 2 φ c = -200 * ((c - 3000) / 1000) /
          (1 + ((c - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 c]
        exact div_nonneg (by linarith) (sq_nonneg _)
      rw [show (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
          atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1)) -
          (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) =
          atomStrain 4 (atomVec 4 v) ℓ + atomStrain 4 (atomVec 4 v) (ℓ + 1) by
        rw [hst_sum]; ring] at htc
      rw [htc]; positivity
    have hnonneg : 0 ≤ (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ) - φ (atomStrain 4 (atomVec 4 y) ℓ) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 v) ℓ)) +
      (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) ℓ +
            atomStrain 4 (atomVec 4 (fun x ↦ y x + v x)) (ℓ + 1)) -
          φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
            (atomStrain 4 (atomVec 4 v) ℓ + atomStrain 4 (atomVec 4 v) (ℓ + 1)))) :=
      add_nonneg (mul_nonneg (atomSpacing_nonneg 4) (Finset.sum_nonneg fun ℓ _ ↦ hnn1 ℓ))
        (mul_nonneg (atomSpacing_nonneg 4) (Finset.sum_nonneg fun ℓ _ ↦ hnn2 ℓ))
    rw [← hdiff_eq, hvar0, sub_zero] at hnonneg
    linarith
  have hu_disp : IsAtomisticDisp 4 u0 := ex6_periodic_strain.1
  have hu_st1 : atomStrain 4 (atomVec 4 u0) 1 = 1 := ex6_periodic_strain.2.1
  have hu_st2 : atomStrain 4 (atomVec 4 u0) 2 = 1 := ex6_periodic_strain.2.2.1
  have hu_st3 : atomStrain 4 (atomVec 4 u0) 3 = -1 := ex6_periodic_strain.2.2.2.1
  have hu_st4 : atomStrain 4 (atomVec 4 u0) 4 = -1 := ex6_periodic_strain.2.2.2.2
  have hu_per4 : ∀ ℓ : ℤ, atomStrain 4 (atomVec 4 u0) (ℓ + 4) = atomStrain 4 (atomVec 4 u0) ℓ :=
    atomStrain_periodic_of_periodic h4 hu_disp.periodic
  have hu_st5 : atomStrain 4 (atomVec 4 u0) 5 = 1 := by
    simpa using (hu_per4 1).trans hu_st1
  have hz_deform : IsAtomisticDeform 4 1250 z :=
    (isAtomisticDeform_def 4 1250 z).mpr ⟨u0, hu_disp, fun _ ↦ rfl⟩
  have hu_bd : ∀ ℓ : ℤ, |atomStrain 4 (atomVec 4 u0) ℓ| ≤ 1 := fun ℓ ↦ by
    have hmem := (forall_le_iff_Icc_of_periodic h4
      (s := fun m ↦ 1 - |atomStrain 4 (atomVec 4 u0) m|)
      (fun m ↦ by rw [show ((4 : ℕ) : ℤ) = (4 : ℤ) by rfl, hu_per4]) 0).mpr
      (fun m hm ↦ by
      have hm_set : m ∈ ({1, 2, 3, 4} : Finset ℤ) := by
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rcases Finset.mem_insert.mp hm_set with rfl | hm2
      · rw [hu_st1]; norm_num
      · rcases Finset.mem_insert.mp hm2 with rfl | hm3
        · rw [hu_st2]; norm_num
        · rcases Finset.mem_insert.mp hm3 with rfl | hm4
          · rw [hu_st3]; norm_num
          · rcases Finset.mem_singleton.mp hm4 with rfl
            rw [hu_st4]; norm_num) ℓ
    linarith
  have hy_min : ∀ ℓ : ℤ, (1 : ℝ) ≤ atomStrain 4 (atomVec 4 y) ℓ := fun ℓ ↦ by
    rw [hy_st]; norm_num
  have hz_st_eq : ∀ ℓ : ℤ, atomStrain 4 (atomVec 4 z) ℓ =
      1250 + atomStrain 4 (atomVec 4 u0) ℓ := fun ℓ ↦ by
    rw [show atomStrain 4 (atomVec 4 z) ℓ =
        atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 u0) ℓ by
      simp only [z, y, atomStrain_apply, atomVec_apply]; ring, hy_st]
  have hz_min : ∀ ℓ : ℤ, (1 : ℝ) ≤ atomStrain 4 (atomVec 4 z) ℓ := fun ℓ ↦ by
    rw [hz_st_eq]; linarith [(abs_le.mp (hu_bd ℓ)).1]
  have hnorm_sq : (atomH1Norm 4 (fun x ↦ y x - z x)) ^ 2 = 1 := by
    rw [atomH1Norm_eq_atomL2Norm h4, atomL2Norm_def, atomL2NormSq_def,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg _) (sq_nonneg _))]
    have h14 : (Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ)) = {1, 2, 3, 4} := by ext m; simp; omega
    have hneg_st : ∀ ℓ : ℤ, atomStrain 4 (atomVec 4 (fun x ↦ y x - z x)) ℓ =
        -atomStrain 4 (atomVec 4 u0) ℓ := fun ℓ ↦ by
      simp only [y, z, atomStrain_apply, atomVec_apply]; ring
    simp_rw [hneg_st, neg_sq]
    rw [h14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hu_st1, hu_st2, hu_st3, hu_st4]
    norm_num [atomSpacing_def]
  have hp_bd : paperEnergyLipConst φ 1 ≤ 512 / 10 := by
    rw [paperEnergyLipConst_def]
    have h1 : derivSupNorm 2 φ (Ici 1) ≤ 100 := by
      rw [derivSupNorm_def]
      exact Real.sSup_le (fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ hM2_all ξ) (by norm_num)
    have h2 : derivSupNorm 3 φ (Ici (2 * 1)) ≤ 3 / 5 := by
      rw [derivSupNorm_def]
      exact Real.sSup_le (fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ hM3_all ξ) (by norm_num)
    linarith
  have he_ge : 60 ≤ |atomTotalEnergy 4 φ 1250 f y - atomTotalEnergy 4 φ 1250 f z| := by
    have hext0 : ∀ g : ℝ → ℝ, atomExtPairing 4 f g = 0 := fun g ↦ by
      rw [atomExtPairing_def]
      have hfn : (fun x ↦ f x * g x) = fun _ ↦ 0 := funext fun x ↦ by simp [f]
      rw [hfn, show atomInterp 4 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
        simpa using atomInterp_smul 4 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
    have hvar0 : atomStoredEnergyDeriv 4 φ y u0 = 0 := by
      have hy_lin : y = fun x ↦ 1250 * x := rfl
      rw [hy_lin]
      exact atomStoredEnergyDeriv_linear_eq_zero h4 φ 1250 hu_disp.periodic
    have h_eq : atomTotalEnergy 4 φ 1250 f z - atomTotalEnergy 4 φ 1250 f y =
        (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
          (φ (atomStrain 4 (atomVec 4 z) ℓ) - φ (atomStrain 4 (atomVec 4 y) ℓ) -
            deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 u0) ℓ)) +
        (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
          (φ (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
            φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
            deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
              (atomStrain 4 (atomVec 4 u0) ℓ + atomStrain 4 (atomVec 4 u0) (ℓ + 1)))) := by
      rw [atomTotalEnergy_def, atomTotalEnergy_def, hext0, hext0, sub_zero, sub_zero,
        atomStoredEnergy_eq_strain_sum 4 φ z, atomStoredEnergy_eq_strain_sum 4 φ y]
      have hz_der := atomStoredEnergyDeriv_eq_strain_sum 4 φ y u0
      rw [hvar0] at hz_der
      have hsub0 : atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 z) ℓ) +
          atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
          (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 y) ℓ) +
          atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1))) =
          atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 z) ℓ) +
          atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
          (atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 y) ℓ) +
          atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
            φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1))) - 0 := by ring
      rw [hsub0, hz_der]
      simp only [Finset.sum_sub_distrib]
      ring
    have hnn1 : ∀ ℓ : ℤ, 0 ≤ φ (atomStrain 4 (atomVec 4 z) ℓ) - φ (atomStrain 4 (atomVec 4 y) ℓ) -
        deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 u0) ℓ := fun ℓ ↦ by
      have ha : 0 < atomStrain 4 (atomVec 4 y) ℓ := by rw [hy_st]; norm_num
      have hb : 0 < atomStrain 4 (atomVec 4 z) ℓ := lt_of_lt_of_le zero_lt_one (hz_min ℓ)
      have hblt : atomStrain 4 (atomVec 4 z) ℓ < 3000 := by
        rw [hz_st_eq]; linarith [(abs_le.mp (hu_bd ℓ)).2]
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two ha hb
      have hc_lt : c < 3000 := lt_of_le_of_lt hc.2 (max_lt (by rw [hy_st]; norm_num) hblt)
      have hc_nn : 0 ≤ iteratedDeriv 2 φ c := by
        rw [show iteratedDeriv 2 φ c = -200 * ((c - 3000) / 1000) /
          (1 + ((c - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 c]
        exact div_nonneg (by linarith) (sq_nonneg _)
      rw [show atomStrain 4 (atomVec 4 z) ℓ - atomStrain 4 (atomVec 4 y) ℓ =
        atomStrain 4 (atomVec 4 u0) ℓ by rw [hz_st_eq, hy_st]; ring] at htc
      rw [htc]; positivity
    have hnn2 : ∀ ℓ : ℤ, 0 ≤ φ (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
        φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
        deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
          (atomStrain 4 (atomVec 4 u0) ℓ + atomStrain 4 (atomVec 4 u0) (ℓ + 1)) := fun ℓ ↦ by
      have ha : 0 < atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1) := by
        rw [hy_st, hy_st]; norm_num
      have hb : 0 < atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1) :=
        add_pos (lt_of_lt_of_le zero_lt_one (hz_min ℓ))
          (lt_of_lt_of_le zero_lt_one (hz_min (ℓ + 1)))
      have hblt : atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1) < 3000 := by
        rw [hz_st_eq, hz_st_eq]; linarith [(abs_le.mp (hu_bd ℓ)).2, (abs_le.mp (hu_bd (ℓ + 1))).2]
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two ha hb
      have hc_lt : c < 3000 := lt_of_le_of_lt hc.2 (max_lt (by rw [hy_st, hy_st]; norm_num) hblt)
      have hc_nn : 0 ≤ iteratedDeriv 2 φ c := by
        rw [show iteratedDeriv 2 φ c = -200 * ((c - 3000) / 1000) /
          (1 + ((c - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 c]
        exact div_nonneg (by linarith) (sq_nonneg _)
      rw [show (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
          (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) =
          atomStrain 4 (atomVec 4 u0) ℓ + atomStrain 4 (atomVec 4 u0) (ℓ + 1) by
        rw [hz_st_eq, hz_st_eq, hy_st, hy_st]; ring] at htc
      rw [htc]; positivity
    have hphi2_60 : ∀ c ∈ Icc (2498 : ℝ) 2502, 60 ≤ iteratedDeriv 2 φ c := fun c hc ↦ by
      rw [show iteratedDeriv 2 φ c = -200 * ((c - 3000) / 1000) /
        (1 + ((c - 3000) / 1000) ^ 2) ^ 2 from iteratedDeriv_two_phiEx6 c]
      let u := (c - 3000) / 1000
      change 60 ≤ -200 * u / (1 + u ^ 2) ^ 2
      have hu_lo : (-502 : ℝ) / 1000 ≤ u := by dsimp [u]; linarith [hc.1]
      have hu_hi : u ≤ (-498 : ℝ) / 1000 := by dsimp [u]; linarith [hc.2]
      have hden : 0 < (1 + u ^ 2) ^ 2 := by positivity
      have hu_sq : u ^ 2 ≤ ((-502 : ℝ) / 1000) ^ 2 := by nlinarith
      have hden_ub : (1 + u ^ 2) ^ 2 ≤ (1 + ((-502 : ℝ) / 1000) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hu_sq]) 2
      rw [le_div_iff₀ hden]
      linarith
    have h1_60 : 120 ≤ φ (atomStrain 4 (atomVec 4 z) 1 + atomStrain 4 (atomVec 4 z) 2) -
        φ (atomStrain 4 (atomVec 4 y) 1 + atomStrain 4 (atomVec 4 y) 2) -
        deriv φ (atomStrain 4 (atomVec 4 y) 1 + atomStrain 4 (atomVec 4 y) 2) *
          (atomStrain 4 (atomVec 4 u0) 1 + atomStrain 4 (atomVec 4 u0) 2) := by
      have ha : atomStrain 4 (atomVec 4 y) 1 + atomStrain 4 (atomVec 4 y) 2 = 2500 := by
        rw [hy_st, hy_st]; norm_num
      have hb : atomStrain 4 (atomVec 4 z) 1 + atomStrain 4 (atomVec 4 z) 2 = 2502 := by
        rw [hz_st_eq, hz_st_eq, hu_st1, hu_st2]; norm_num
      have hu12 : atomStrain 4 (atomVec 4 u0) 1 + atomStrain 4 (atomVec 4 u0) 2 = 2 := by
        rw [hu_st1, hu_st2]; norm_num
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two
        (by norm_num : (0 : ℝ) < 2500) (by norm_num : (0 : ℝ) < 2502)
      have hc_mem : c ∈ Icc (2498 : ℝ) 2502 := by
        rw [Set.uIcc_of_le (by norm_num)] at hc
        exact ⟨by linarith [hc.1], hc.2⟩
      rw [show (2502 : ℝ) - 2500 = 2 by norm_num] at htc
      rw [hu12, ha, hb, htc]
      linarith [hphi2_60 c hc_mem]
    have h3_60 : 120 ≤ φ (atomStrain 4 (atomVec 4 z) 3 + atomStrain 4 (atomVec 4 z) 4) -
        φ (atomStrain 4 (atomVec 4 y) 3 + atomStrain 4 (atomVec 4 y) 4) -
        deriv φ (atomStrain 4 (atomVec 4 y) 3 + atomStrain 4 (atomVec 4 y) 4) *
          (atomStrain 4 (atomVec 4 u0) 3 + atomStrain 4 (atomVec 4 u0) 4) := by
      have ha : atomStrain 4 (atomVec 4 y) 3 + atomStrain 4 (atomVec 4 y) 4 = 2500 := by
        rw [hy_st, hy_st]; norm_num
      have hb : atomStrain 4 (atomVec 4 z) 3 + atomStrain 4 (atomVec 4 z) 4 = 2498 := by
        rw [hz_st_eq, hz_st_eq, hu_st3, hu_st4]; norm_num
      have hu34 : atomStrain 4 (atomVec 4 u0) 3 + atomStrain 4 (atomVec 4 u0) 4 = -2 := by
        rw [hu_st3, hu_st4]; norm_num
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two
        (by norm_num : (0 : ℝ) < 2500) (by norm_num : (0 : ℝ) < 2498)
      have hc_mem : c ∈ Icc (2498 : ℝ) 2502 := by
        rw [Set.uIcc_of_ge (by norm_num)] at hc
        exact ⟨hc.1, by linarith [hc.2]⟩
      rw [show (2498 : ℝ) - 2500 = -2 by norm_num] at htc
      rw [hu34, ha, hb, htc]
      linarith [hphi2_60 c hc_mem]
    have hsum1 : 0 ≤ atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 z) ℓ) - φ (atomStrain 4 (atomVec 4 y) ℓ) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ) * atomStrain 4 (atomVec 4 u0) ℓ) :=
      mul_nonneg (atomSpacing_nonneg 4) (Finset.sum_nonneg fun ℓ _ ↦ hnn1 ℓ)
    have hsum2 : 60 ≤ atomSpacing 4 * ∑ ℓ ∈ Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ),
        (φ (atomStrain 4 (atomVec 4 z) ℓ + atomStrain 4 (atomVec 4 z) (ℓ + 1)) -
          φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) -
          deriv φ (atomStrain 4 (atomVec 4 y) ℓ + atomStrain 4 (atomVec 4 y) (ℓ + 1)) *
            (atomStrain 4 (atomVec 4 u0) ℓ + atomStrain 4 (atomVec 4 u0) (ℓ + 1))) := by
      have h14 : (Finset.Icc (1 : ℤ) ((4 : ℕ) : ℤ)) = {1, 2, 3, 4} := by ext m; simp; omega
      rw [h14, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [show (1 + 1 : ℤ) = 2 by rfl, show (3 + 1 : ℤ) = 4 by rfl]
      have h2_nn := hnn2 2; have h4_nn := hnn2 4
      have h240 := add_le_add h1_60 (add_le_add h2_nn (add_le_add h3_60 h4_nn))
      have hmul := mul_le_mul_of_nonneg_left h240 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hsp : atomSpacing 4 = 1 / 4 := by norm_num [atomSpacing_def]
      rw [hsp]; linarith
    have h60 : 60 ≤ atomTotalEnergy 4 φ 1250 f z - atomTotalEnergy 4 φ 1250 f y := by linarith
    rw [abs_sub_comm]
    exact h60.trans (le_abs_self _)
  refine ⟨N, φ, rStar, μ, F, f, y, z, hφ, by norm_num, fun _ ↦ rfl, hM2, hM3, hy_sol, hz_deform,
    hy_min, hz_min, ?_⟩
  rw [hnorm_sq, mul_one]
  linarith

end Papers.arxiv_1112_5480

end

