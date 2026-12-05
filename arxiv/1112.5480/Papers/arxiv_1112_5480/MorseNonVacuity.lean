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

public import Papers.arxiv_1112_5480.Numerics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Joint Intended-Domain Non-Vacuity for Section 5 and Section 6 Estimates

Constructs a genuine non-aligned `M = 1`, `K = 7` quasicontinuum mesh `morseMesh12 : QCMesh 12`
and proves that the homogeneous equilibrium `y = id` (`F = 1`, `f = 0`) under the Section 6
Morse interaction potential `φ = morsePotential 5` (`r_* = 1 + log 2 / 5`) simultaneously satisfies
every hypothesis of Theorem 8 (`abs_atomH1Norm_error_le`), Lemma 9 (`abs_atomTotalEnergy_sub_le`),
and the combined total-energy estimate (`abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le`) of
Hao Wang, *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a
Periodic Chain* (`arXiv:1112.5480v1`, Sections 5–6), under standard Lean axioms.

## Main declarations

* `morseMesh12`, `morseMesh12_atomInteriorAligned`.
* `isAtomisticSolution_morseFive`, `isQCSolution_morseFive`.
* `morse_main_estimates_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1112_5480

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal NNReal Interval Topology

private def nodesM12 : Fin 8 → ℝ :=
  ![0, 5 / 24, 9 / 24, 10 / 24, 12 / 24, 13 / 24, 19 / 24, 1]

/-- Genuine `M = 1`, `K = 7` interior-aligned QC mesh on `N = 12` atoms (`ε = 1 / 12`) with
non-aligned continuum nodes `5 / 24`, `9 / 24`, `13 / 24`, `19 / 24` for the non-vacuity witness.
-/
def morseMesh12 : QCMesh 12 where
  hN := by decide
  K := 7
  hK := by decide
  nodes := nodesM12
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> norm_num [nodesM12]
  period_eq := by norm_num [nodesM12]
  δ := 1 / 4
  two_atomSpacing_lt_δ := by norm_num [atomSpacing_def]
  neg_one_lt_nodes_zero := by norm_num [nodesM12]
  neg_δ_lt_nodes_zero := by norm_num [nodesM12]
  nodes_zero_le_zero := by norm_num [nodesM12]
  M := 1
  La := ![⟨2, by decide⟩]
  Ra := ![⟨5, by decide⟩]
  La_lt_Ra := fun i ↦ by fin_cases i; decide
  Ra_lt_La := fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  δ_le_nodes_La := fun i ↦ by fin_cases i; norm_num [nodesM12]
  nodes_Ra_le_one_sub_δ := fun i ↦ by fin_cases i; norm_num [nodesM12]
  atom_subinterval_width := fun i ↦ by fin_cases i; norm_num [nodesM12, atomSpacing_def]
  atom_mem_nodes := fun i ℓ hℓ ↦ by
    fin_cases i; norm_num [nodesM12, atomSpacing_def] at hℓ
    have hlo : (4 : ℤ) < ℓ := by exact_mod_cast (by linarith [hℓ.1] : (4 : ℝ) < (ℓ : ℝ))
    have hhi : ℓ < (7 : ℤ) := by exact_mod_cast (by linarith [hℓ.2] : (ℓ : ℝ) < (7 : ℝ))
    rcases show ℓ = 5 ∨ ℓ = 6 by omega with rfl | rfl
    · exact ⟨⟨3, by decide⟩, by norm_num [nodesM12, atomSpacing_def]⟩
    · exact ⟨⟨4, by decide⟩, by norm_num [nodesM12, atomSpacing_def]⟩
  continuum_elem_len := fun k hk ↦ by
    fin_cases k
    · norm_num [nodesM12, atomSpacing_def]
    · norm_num [nodesM12, atomSpacing_def]
    · exact absurd (by decide : (2 : ℕ) ≤ 2 ∧ 2 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 3 ∧ 3 + 1 ≤ 5) (hk 0)
    · exact absurd (by decide : (2 : ℕ) ≤ 4 ∧ 4 + 1 ≤ 5) (hk 0)
    · norm_num [nodesM12, atomSpacing_def]
    · norm_num [nodesM12, atomSpacing_def]

/-- `morseMesh12` satisfies `AtomInteriorAligned`. -/
theorem morseMesh12_atomInteriorAligned : morseMesh12.AtomInteriorAligned :=
  (QCMesh.atomInteriorAligned_def morseMesh12).mpr fun i k h1 h2 ↦ by
    fin_cases i; dsimp [morseMesh12] at h1 h2
    rcases show k.val = 3 ∨ k.val = 4 by omega with hk3 | hk4
    · rw [show k = ⟨3, by decide⟩ from Fin.ext hk3]
      refine ⟨5, ?_⟩
      simp only [morseMesh12, nodesM12, atomSpacing_def]
      norm_num
    · rw [show k = ⟨4, by decide⟩ from Fin.ext hk4]
      refine ⟨6, ?_⟩
      simp only [morseMesh12, nodesM12, atomSpacing_def]
      norm_num

private lemma morseFive_rStar_bounds :
    (1 : ℝ) < 1 + Real.log 2 / 5 ∧ 1 + Real.log 2 / 5 < 6 / 5 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [Real.exp_one_gt_d9])
  constructor <;> linarith

private lemma morseFive_deriv2_nn_ge {r : ℝ} (hr : r ≤ 51 / 50) :
    36 ≤ iteratedDeriv 2 (morsePotential 5) r := by
  rw [iteratedDeriv_two_morsePotential]
  have hexp_ge : 9 / 10 ≤ Real.exp (-5 * (r - 1)) := by
    have h1 : 9 / 10 ≤ Real.exp (-1 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hfac : 4 * (5 : ℝ) ^ 2 * Real.exp (-2 * 5 * (r - 1)) -
      2 * (5 : ℝ) ^ 2 * Real.exp (-5 * (r - 1)) =
      100 * (Real.exp (-5 * (r - 1))) ^ 2 - 50 * Real.exp (-5 * (r - 1)) := by
    rw [show -2 * (5 : ℝ) * (r - 1) = ((2 : ℕ) : ℝ) * (-5 * (r - 1)) by norm_num; ring,
      Real.exp_nat_mul]
    ring
  rw [hfac]
  nlinarith [sq_nonneg (Real.exp (-5 * (r - 1)) - 9 / 10)]

private lemma morseFive_deriv2_nnn_abs_le {r : ℝ} (hr : 98 / 50 ≤ r) :
    |iteratedDeriv 2 (morsePotential 5) r| ≤ 1 := by
  rw [iteratedDeriv_two_morsePotential]
  have hgt50 : 50 < Real.exp 4 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    linarith [show (50 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  have hexp_le : Real.exp (-5 * (r - 1)) ≤ 1 / 50 := by
    have h1 : Real.exp (-5 * (r - 1)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-4) = (Real.exp 4)⁻¹ := Real.exp_neg 4
    have h3 : (Real.exp 4)⁻¹ ≤ (50 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hgt50.le
    linarith
  have hpos : 0 < Real.exp (-5 * (r - 1)) := Real.exp_pos _
  have hfac : 4 * (5 : ℝ) ^ 2 * Real.exp (-2 * 5 * (r - 1)) -
      2 * (5 : ℝ) ^ 2 * Real.exp (-5 * (r - 1)) =
      100 * (Real.exp (-5 * (r - 1))) ^ 2 - 50 * Real.exp (-5 * (r - 1)) := by
    rw [show -2 * (5 : ℝ) * (r - 1) = ((2 : ℕ) : ℝ) * (-5 * (r - 1)) by norm_num; ring,
      Real.exp_nat_mul]
    ring
  rw [hfac, abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.exp (-5 * (r - 1)))]
  · nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ 1 / 50 - Real.exp (-5 * (r - 1)))]

private lemma stabilityConst_morseFive_gt_45 {N : ℕ} (hN : 0 < N) :
    45 < stabilityConst N (morsePotential 5) (atomVec N id) := by
  have hne : (Finset.Icc (1 : ℤ) (N : ℤ)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hiff : (45 : ℝ) < stabilityConst N (morsePotential 5) (atomVec N id) ↔
      ∀ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        45 < stabilityCoeffA N (morsePotential 5) (atomVec N id) ℓ := by
    rw [stabilityConst_def, dite_eq_left hne, Finset.lt_inf'_iff]
  rw [hiff]
  intro ℓ _
  have hst : ∀ m : ℤ, atomStrain N (atomVec N id) m = 1 := fun m ↦ by
    simp only [atomStrain_apply, atomVec_apply, id_eq]
    have hε := (atomSpacing_pos hN).ne'
    push_cast; field_simp [hε]; ring
  rw [stabilityCoeffA_apply, hst ℓ, hst (ℓ - 1), hst (ℓ + 1)]
  have h1 : iteratedDeriv 2 (morsePotential 5) 1 = 50 := by
    rw [iteratedDeriv_two_morsePotential]; norm_num
  have h2 : -1 ≤ iteratedDeriv 2 (morsePotential 5) (1 + 1) :=
    (abs_le.mp (morseFive_deriv2_nnn_abs_le (by norm_num))).1
  linarith

/-- Homogeneous equilibrium `id` (`F = 1`, `f = 0`) is a genuine atomistic local minimizer
`IsAtomisticSolution` for `morsePotential 5` on every periodic chain `0 < N`. -/
theorem isAtomisticSolution_morseFive {N : ℕ} (hN : 0 < N) :
    IsAtomisticSolution N (morsePotential 5) 1 (fun _ ↦ 0) id := by
  have hdeform : IsAtomisticDeform N 1 id :=
    (isAtomisticDeform_def N 1 id).mpr ⟨fun _ ↦ 0, isAtomisticDisp_zero hN, fun _ ↦ by
      simp [id_eq]⟩
  refine ⟨hdeform, ⟨1 / 50, by norm_num, fun v hv hv_norm ↦ ?_⟩⟩
  have hφ := isInteractionPotential_morse (by norm_num : (0 : ℝ) < 5)
  have hst_id : ∀ ℓ : ℤ, atomStrain N (atomVec N id) ℓ = 1 := fun ℓ ↦ by
    simp only [atomStrain_apply, atomVec_apply, id_eq]
    push_cast; field_simp [(atomSpacing_pos hN).ne']; ring
  have hv_per := atomStrain_periodic_of_periodic hN hv.periodic
  have hv_bd : ∀ ℓ : ℤ, |atomStrain N (atomVec N v) ℓ| ≤ 1 / 50 := fun ℓ ↦ by
    have h := (forall_le_iff_Icc_of_periodic hN
      (s := fun m ↦ 1 / 50 - |atomStrain N (atomVec N v) m|)
      (fun m ↦ by simp only [hv_per]) 0).mpr (fun m hm ↦ sub_nonneg.mpr
        ((abs_le_atomLinfNorm (vb := atomStrain N (atomVec N v)) hm).trans hv_norm.le)) ℓ
    linarith
  have hext0 : ∀ g : ℝ → ℝ, atomExtPairing N (fun _ ↦ 0) g = 0 := fun g ↦ by
    rw [atomExtPairing_def]; simp only [zero_mul]
    rw [show atomInterp N (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
      simpa using atomInterp_smul N 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
  have hid_eq : (id : ℝ → ℝ) = fun x ↦ (1 : ℝ) * x := funext fun x ↦ by simp [id_eq]
  have hvar0 : atomStoredEnergyDeriv N (morsePotential 5) id v = 0 := by
    rw [hid_eq]
    exact atomStoredEnergyDeriv_linear_eq_zero hN (morsePotential 5) 1 hv.periodic
  have hrem_nn : 0 ≤ atomStoredEnergy N (morsePotential 5) (fun x ↦ id x + v x) -
      atomStoredEnergy N (morsePotential 5) id := by
    let sv := atomStrain N (atomVec N v)
    have hnn1 : ∀ ℓ : ℤ, 18 * (sv ℓ) ^ 2 ≤
        morsePotential 5 (1 + sv ℓ) - morsePotential 5 1 -
          deriv (morsePotential 5) 1 * sv ℓ := fun ℓ ↦ by
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 1)
        (by linarith [(abs_le.mp (hv_bd ℓ)).1] : (0 : ℝ) < 1 + sv ℓ)
      have hc_le : c ≤ 51 / 50 := hc.2.trans (max_le (by norm_num)
        (by linarith [(abs_le.mp (hv_bd ℓ)).2]))
      have h2 := morseFive_deriv2_nn_ge hc_le
      rw [show 1 + sv ℓ - 1 = sv ℓ by ring] at htc
      rw [htc]; nlinarith [sq_nonneg (sv ℓ)]
    have hnn2 : ∀ ℓ : ℤ, -(1 / 2 : ℝ) * (sv ℓ + sv (ℓ + 1)) ^ 2 ≤
        morsePotential 5 (2 + (sv ℓ + sv (ℓ + 1))) - morsePotential 5 2 -
          deriv (morsePotential 5) 2 * (sv ℓ + sv (ℓ + 1)) := fun ℓ ↦ by
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 2)
        (by linarith [(abs_le.mp (hv_bd ℓ)).1, (abs_le.mp (hv_bd (ℓ + 1))).1] :
          (0 : ℝ) < 2 + (sv ℓ + sv (ℓ + 1)))
      have hc_ge : 98 / 50 ≤ c :=
        (le_min (by norm_num)
          (by linarith [(abs_le.mp (hv_bd ℓ)).1, (abs_le.mp (hv_bd (ℓ + 1))).1])).trans hc.1
      have h2 := (abs_le.mp (morseFive_deriv2_nnn_abs_le hc_ge)).1
      rw [show 2 + (sv ℓ + sv (ℓ + 1)) - 2 = sv ℓ + sv (ℓ + 1) by ring] at htc
      rw [htc]; nlinarith [sq_nonneg (sv ℓ + sv (ℓ + 1))]
    have hdiff_eq : atomStoredEnergy N (morsePotential 5) (fun x ↦ id x + v x) -
        atomStoredEnergy N (morsePotential 5) id =
        (atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (morsePotential 5 (1 + sv ℓ) - morsePotential 5 1 -
            deriv (morsePotential 5) 1 * sv ℓ)) +
        (atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (morsePotential 5 (2 + (sv ℓ + sv (ℓ + 1))) - morsePotential 5 2 -
            deriv (morsePotential 5) 2 * (sv ℓ + sv (ℓ + 1)))) := by
      rw [atomStoredEnergy_eq_strain_sum N (morsePotential 5) (fun x ↦ id x + v x),
        atomStoredEnergy_eq_strain_sum N (morsePotential 5) id]
      have hd := atomStoredEnergyDeriv_eq_strain_sum N (morsePotential 5) id v
      rw [hvar0] at hd
      have hst_y : ∀ ℓ : ℤ, atomStrain N (atomVec N (fun x ↦ id x + v x)) ℓ = 1 + sv ℓ :=
        fun ℓ ↦ by
          simp only [sv, atomStrain_apply, atomVec_apply, id_eq]
          have hε := (atomSpacing_pos hN).ne'; push_cast; field_simp [hε]; ring
      simp_rw [hst_y, hst_id, show (1 : ℝ) + 1 = 2 by norm_num,
        show ∀ ℓ : ℤ, 1 + sv ℓ + (1 + sv (ℓ + 1)) = 2 + (sv ℓ + sv (ℓ + 1)) by intro _; ring]
      simp_rw [hst_id, show (1 : ℝ) + 1 = 2 by norm_num] at hd
      change _ = _ at hd
      have hd0 : atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            deriv (morsePotential 5) 1 * sv ℓ) +
          atomSpacing N * (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            deriv (morsePotential 5) 2 * (sv ℓ + sv (ℓ + 1))) = 0 := hd.symm
      simp only [Finset.sum_sub_distrib]; linarith
    have hs1 : 18 * atomL2NormSq N sv ≤
        atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (morsePotential 5 (1 + sv ℓ) - morsePotential 5 1 -
            deriv (morsePotential 5) 1 * sv ℓ) := by
      rw [atomL2NormSq_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      rw [mul_left_comm 18 (atomSpacing N)]
      exact mul_le_mul_of_nonneg_left (hnn1 ℓ) (atomSpacing_nonneg N)
    have hsum_pair : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), atomSpacing N * (sv ℓ + sv (ℓ + 1)) ^ 2) ≤
        4 * atomL2NormSq N sv := by
      have hshift : (∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (sv (ℓ + 1)) ^ 2) =
          ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (sv ℓ) ^ 2 :=
        Finset.sum_bij (fun ℓ _ ↦ if ℓ = (N : ℤ) then 1 else ℓ + 1)
          (fun _ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ ⊢; split_ifs <;> omega)
          (fun _ h₁ _ h₂ heq ↦ by simp only [Finset.mem_Icc] at h₁ h₂; split_ifs at heq <;> omega)
          (fun m hm ↦ by
            simp only [Finset.mem_Icc] at hm; rcases eq_or_lt_of_le hm.1 with rfl | _
            · exact ⟨(N : ℤ), by simp [Finset.mem_Icc]; omega, by simp⟩
            · exact ⟨m - 1, by simp [Finset.mem_Icc]; omega, by split_ifs <;> omega⟩)
          fun ℓ _ ↦ by
            split_ifs with hℓN
            · dsimp only [sv]; rw [hℓN, add_comm, hv_per 1]
            · rfl
      have hpt : ∀ ℓ : ℤ, (sv ℓ + sv (ℓ + 1)) ^ 2 ≤ 2 * (sv ℓ) ^ 2 + 2 * (sv (ℓ + 1)) ^ 2 :=
        fun ℓ ↦ by linarith [sq_nonneg (sv (ℓ + 1) - sv ℓ)]
      rw [← Finset.mul_sum, atomL2NormSq_def, ← Finset.mul_sum, mul_left_comm 4 (atomSpacing N)]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun ℓ _ ↦ hpt ℓ).trans_eq ?_)
        (atomSpacing_nonneg N)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]; ring
    have hs2 : -(2 * atomL2NormSq N sv) ≤
        atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (morsePotential 5 (2 + (sv ℓ + sv (ℓ + 1))) - morsePotential 5 2 -
            deriv (morsePotential 5) 2 * (sv ℓ + sv (ℓ + 1))) := by
      have h1 : -(1 / 2 : ℝ) * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          atomSpacing N * (sv ℓ + sv (ℓ + 1)) ^ 2 ≤
          atomSpacing N * ∑ ℓ ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (morsePotential 5 (2 + (sv ℓ + sv (ℓ + 1))) - morsePotential 5 2 -
              deriv (morsePotential 5) 2 * (sv ℓ + sv (ℓ + 1))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun ℓ _ ↦ by
          rw [mul_left_comm (-(1 / 2 : ℝ)) (atomSpacing N)]
          exact mul_le_mul_of_nonneg_left (hnn2 ℓ) (atomSpacing_nonneg N)
      linarith [hsum_pair]
    have hsq_nn : 0 ≤ atomL2NormSq N sv := by
      rw [atomL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (atomSpacing_nonneg N)
        (sq_nonneg _)
    linarith
  rw [atomTotalEnergy_def, atomTotalEnergy_def, hext0, hext0]; linarith

private lemma deriv_qcDisp_ae_eq_qcInterpDeriv {N : ℕ} (M : QCMesh N) {v_h : ℝ → ℝ}
    (hv : IsQCDisp M v_h) : deriv v_h =ᵐ[volume] qcInterpDeriv M v_h := by
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) ((Set.countable_range
    (fun p : Fin (M.K + 1) × ℤ ↦ M.nodes p.1 + (p.2 : ℝ))).measure_zero volume)
  by_contra hmem
  obtain ⟨k, m, hk'⟩ := exists_cell_mem_Ico M x
  have hx_ioo : x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) :=
    ⟨lt_of_le_of_ne hk'.1 fun heq ↦ hmem ⟨(k.castSucc, m), heq⟩, hk'.2⟩
  have hy_deform : IsQCDeform M 0 v_h := (isQCDeform_iff).mpr (by simpa using hv)
  have hd := (hasDerivAt_qcDeform_on_cell M hy_deform m k hx_ioo).deriv
  have hq : qcInterpDeriv M v_h x = qcElemSlope M v_h k := by
    rw [(qcInterp_eq_periodicP1ShiftInterp M hv.periodic).2]
    have hp := (periodic_periodicP1ShiftDeriv zero_lt_one (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) v_h).int_mul
      m (x - (m : ℝ))
    simp only [sub_zero, mul_one, sub_add_cancel] at hp
    have h0 : shiftNodes M.hK M.nodes (Fin.castSucc ⟨k.val, by have := M.hK; omega⟩) =
        M.nodes k.castSucc := by simp only [shiftNodes_apply]; congr 1
    have h1 : shiftNodes M.hK M.nodes (Fin.succ ⟨k.val, by have := M.hK; omega⟩) =
        M.nodes k.succ := by simp only [shiftNodes_apply]; congr 1
    rw [hp, periodicP1ShiftDeriv_eq_on_Ico zero_lt_one _ _ v_h ⟨k.val, by have := M.hK; omega⟩
      (by rw [h0, h1]; exact ⟨by linarith [hk'.1], by linarith [hk'.2]⟩), h0, h1]
    exact (qcElemSlope_def M v_h k).symm
  exact hx (hd.trans hq.symm)

private lemma isH1Periodic_deriv_of_isQCDisp {N : ℕ} (M : QCMesh N) {v_h : ℝ → ℝ}
    (hv : IsQCDisp M v_h) : IsH1Periodic 0 1 v_h (deriv v_h) := by
  have hper_d : Function.Periodic (deriv v_h) (1 - 0) := fun x ↦ by
    rw [sub_zero]
    have heq : (fun t ↦ v_h (t + 1)) = v_h := funext fun t ↦ hv.periodic t
    have hdc := (deriv_comp_add_const v_h 1 x).symm
    rw [heq] at hdc
    exact hdc
  refine ⟨zero_lt_one, by simpa [sub_zero] using hv.periodic, hper_d, fun c d hcd ↦ ?_⟩
  have h1 := hv.isH1Periodic.isH1OnInterval hcd
  have hae := deriv_qcDisp_ae_eq_qcInterpDeriv M hv
  refine ⟨h1.continuousOn, h1.memLp.ae_eq (ae_restrict_of_ae hae.symm), fun x y hx hy ↦ ?_⟩
  rw [h1.sub_eq_integral hx hy]
  exact intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h.symm)

private lemma abs_qcInterpDeriv_le_qcLinfSlope {N : ℕ} (M : QCMesh N) {v_h : ℝ → ℝ}
    (hv : IsQCDisp M v_h) (x : ℝ) : |qcInterpDeriv M v_h x| ≤ qcLinfSlope M v_h := by
  rw [qcInterpDeriv_apply, endpointSlope_apply,
    show (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) -
      (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ)) =
      M.nodes (qcCellIndex M x).succ - M.nodes (qcCellIndex M x).castSucc by ring,
    show v_h (M.nodes (qcCellIndex M x).succ + (qcPeriodShift M x : ℝ)) =
      v_h (M.nodes (qcCellIndex M x).succ) by
      simpa using hv.periodic.int_mul (qcPeriodShift M x) _,
    show v_h (M.nodes (qcCellIndex M x).castSucc + (qcPeriodShift M x : ℝ)) =
      v_h (M.nodes (qcCellIndex M x).castSucc) by
      simpa using hv.periodic.int_mul (qcPeriodShift M x) _,
    ← endpointSlope_apply]
  exact abs_endpointSlope_le_qcLinfSlope M v_h (qcCellIndex M x)

private lemma abs_intervalDiffQuot_le_qcLinfSlope {N : ℕ} (M : QCMesh N) {v_h : ℝ → ℝ}
    (hv : IsQCDisp M v_h) {a b : ℝ} (hab : a < b) :
    |intervalDiffQuot a b v_h| ≤ qcLinfSlope M v_h := by
  rw [intervalDiffQuot_of_lt hab, abs_div, abs_of_pos (sub_pos.mpr hab),
    div_le_iff₀ (sub_pos.mpr hab)]
  have h1 := hv.isH1Periodic.isH1OnInterval hab.le
  rw [h1.sub_eq_integral (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)]
  have hint := h1.intervalIntegrable hab.le
  refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
  have hbd := intervalIntegral.integral_mono_on hab.le hint.abs intervalIntegrable_const
    fun x _ ↦ abs_qcInterpDeriv_le_qcLinfSlope M hv x
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hbd

private lemma nn_atomBond_energy_identity {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned)
    {v_h : ℝ → ℝ} (hv : IsQCDisp M v_h) {b : Bond N} (hb : b.isNextNearest = false)
    (hlt : bondAtomLeft M b < bondAtomRight M b) :
    (bondAtomRight M b - bondAtomLeft M b) *
        (intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h) ^ 2 =
      ∫ x in bondIoo b ∩ M.atomRegion, (qcInterpDeriv M v_h x) ^ 2 := by
  have hsub01 : Ioo (bondAtomLeft M b) (bondAtomRight M b) ⊆ M.atomRegion := by
    rw [← bondIoo_inter_atomRegion]; exact inter_subset_right
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := bondAtomEndpoints_mem_range_nodes M b hlt
  have hj_lt : j₁.val < j₂.val := M.strictMono.lt_iff_lt.mp (by rw [hj₁, hj₂]; exact hlt)
  have hsucc : j₂.val = j₁.val + 1 := by
    by_contra hne
    let k : Fin (M.K + 1) := ⟨j₁.val + 1, by omega⟩
    have hk_in : M.nodes k ∈ Ioo (bondAtomLeft M b) (bondAtomRight M b) := by
      rw [← hj₁, ← hj₂]
      exact ⟨M.strictMono (Fin.lt_def.mpr (by dsimp [k]; omega)),
        M.strictMono (Fin.lt_def.mpr (by dsimp [k]; omega))⟩
    have hk_atom : M.nodes k ∈ bondIoo b ∩ M.atomRegion := by
      rw [bondIoo_inter_atomRegion]; exact hk_in
    have hlat : ∃ ℓ : ℤ, M.nodes k = (ℓ : ℝ) * atomSpacing N := by
      have hk_in01 : M.nodes k ∈ Ico (0 : ℝ) (0 + 1) := by
        have hmem_b := hk_atom.1
        rw [bondIoo_def] at hmem_b
        have h0 : 0 ≤ bondLeft b := by
          rw [bondLeft_def]; exact mul_nonneg (Nat.cast_nonneg _) (atomSpacing_nonneg N)
        have hj₂_le : j₂.val ≤ M.K := Nat.le_of_lt_succ j₂.isLt
        have hlt1 : M.nodes k < M.nodes (Fin.last M.K) :=
          M.strictMono (Fin.lt_def.mpr (by dsimp [k]; omega))
        rw [zero_add]
        exact ⟨le_trans h0 hmem_b.1.le, by linarith [M.period_eq, M.nodes_zero_le_zero]⟩
      have hmem01 : M.nodes k ∈ M.atomRegion01 := by
        have h2 := hk_atom.2
        rw [QCMesh.atomRegion_def, mem_ofPred_eq,
          periodicWrap_eq_self zero_lt_one hk_in01] at h2
        exact h2
      rw [QCMesh.atomRegion01_def, mem_iUnion] at hmem01
      obtain ⟨i, hi_mem⟩ := hmem01
      exact (QCMesh.atomInteriorAligned_def M).mp halign i k
        (M.strictMono.lt_iff_lt.mp hi_mem.1) (M.strictMono.lt_iff_lt.mp hi_mem.2)
    obtain ⟨ℓ, hℓ⟩ := hlat
    have hmem := hk_atom.1
    rw [bondIoo_def, bondLeft_def, bondRight_def, hℓ, Bond.range_def, hb] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at hmem
    have hε := atomSpacing_pos M.hN
    have h1r : ((b.idx.val : ℤ) : ℝ) * atomSpacing N < (ℓ : ℝ) * atomSpacing N := by
      simpa using hmem.1
    have h2r : (ℓ : ℝ) * atomSpacing N < (((b.idx.val : ℤ) + 1 : ℤ) : ℝ) * atomSpacing N := by
      push_cast; exact hmem.2
    have h1 : (b.idx.val : ℤ) < ℓ := Int.cast_lt.mp (lt_of_mul_lt_mul_right h1r hε.le)
    have h2 : ℓ < (b.idx.val : ℤ) + 1 := Int.cast_lt.mp (lt_of_mul_lt_mul_right h2r hε.le)
    omega
  let k₀ : Fin M.K := ⟨j₁.val, by omega⟩
  have ha0 : bondAtomLeft M b = M.nodes k₀.castSucc := hj₁.symm
  have hb0 : bondAtomRight M b = M.nodes k₀.succ := by
    rw [← hj₂]; congr 1; ext; exact hsucc
  rw [bondIoo_inter_atomRegion, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hlt.le]
  have hconst : ∀ x ∈ Ioo (bondAtomLeft M b) (bondAtomRight M b),
      (qcInterpDeriv M v_h x) ^ 2 =
        (intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h) ^ 2 := fun x hx ↦ by
    have hx' : x ∈ Ico (M.nodes k₀.castSucc) (M.nodes k₀.succ) := by
      rw [← ha0, ← hb0]; exact ⟨hx.1.le, hx.2⟩
    have h0 : shiftNodes M.hK M.nodes (Fin.castSucc ⟨k₀.val, by have := M.hK; omega⟩) =
        M.nodes k₀.castSucc := by simp only [shiftNodes_apply]; congr 1
    have h1 : shiftNodes M.hK M.nodes (Fin.succ ⟨k₀.val, by have := M.hK; omega⟩) =
        M.nodes k₀.succ := by simp only [shiftNodes_apply]; congr 1
    rw [(qcInterp_eq_periodicP1ShiftInterp M hv.periodic).2,
      periodicP1ShiftDeriv_eq_on_Ico zero_lt_one _ _ v_h ⟨k₀.val, by have := M.hK; omega⟩
        (by rw [h0, h1]; exact hx'),
      h0, h1, ← ha0, ← hb0, intervalDiffQuot_of_lt hlt, endpointSlope_apply]
  rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le hlt.le, mul_comm]

/-- Homogeneous equilibrium `id` (`F = 1`, `f = 0`) is a genuine quasicontinuum local minimizer
`IsQCSolution` for `morsePotential 5` on every `AtomInteriorAligned` mesh `M`. -/
theorem isQCSolution_morseFive {N : ℕ} (M : QCMesh N) (halign : M.AtomInteriorAligned) :
    IsQCSolution M (morsePotential 5) 1 (fun _ ↦ 0) id := by
  let φ := morsePotential 5
  have hφ := isInteractionPotential_morse (by norm_num : (0 : ℝ) < 5)
  have hdeform : IsQCDeform M 1 id :=
    (isQCDeform_def M 1 id).mpr ⟨fun _ ↦ 0,
      ⟨fun _ ↦ rfl, funext fun x ↦ by
        simpa using qcInterp_smul M 0 (fun _ ↦ (1 : ℝ)) x, by simp⟩,
      fun _ ↦ by simp [id_eq]⟩
  refine ⟨hdeform, ⟨1 / 50, by norm_num, fun v_h hv hv_norm ↦ ?_⟩⟩
  have hext0 : ∀ g : ℝ → ℝ, qcExtPairing M (fun _ ↦ 0) g = 0 := fun g ↦ by
    rw [qcExtPairing_def]; simp only [zero_mul]
    rw [show qcInterp M (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun x ↦ by
      simpa using qcInterp_smul M 0 (fun _ ↦ (1 : ℝ)) x, intervalIntegral.integral_zero]
  have hid_eq : (id : ℝ → ℝ) = fun x ↦ (1 : ℝ) * x := funext fun x ↦ by simp [id_eq]
  have hvar0 : qcStoredEnergyDeriv M φ id v_h = 0 := by
    rw [hid_eq]
    exact qcStoredEnergyDeriv_linear_eq_zero M φ 1 (isH1Periodic_deriv_of_isQCDisp M hv)
  have hv_deform : IsQCDeform M 0 v_h :=
    (isQCDeform_iff (M := M) (F := 0) (y := v_h)).mpr (by simpa using hv)
  have hqc_cell_slope : ∀ (m : ℤ) (k : Fin M.K) {x : ℝ},
      x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) →
      deriv v_h x = qcElemSlope M v_h k := fun m k x hx ↦
    (hasDerivAt_qcDeform_on_cell M hv_deform m k hx).deriv
  have hslope_bd : ∀ k : Fin M.K, |qcElemSlope M v_h k| ≤ 1 / 50 := fun k ↦ by
    rw [qcElemSlope_def]; exact (abs_endpointSlope_le_qcLinfSlope M v_h k).trans hv_norm.le
  have hderiv_id : ∀ x : ℝ, deriv id x = 1 := fun x ↦ (hasDerivAt_id x).deriv
  have hderiv_sum : ∀ (m : ℤ) (k : Fin M.K) {x : ℝ},
      x ∈ Ioo (M.nodes k.castSucc + (m : ℝ)) (M.nodes k.succ + (m : ℝ)) →
      deriv (fun t ↦ id t + v_h t) x = 1 + qcElemSlope M v_h k := fun m k x hx ↦
    ((hasDerivAt_id x).add (hasDerivAt_qcDeform_on_cell M hv_deform m k hx)).deriv
  have hG_per : Function.Periodic (fun x ↦ (qcInterpDeriv M v_h x) ^ 2) 1 := by
    have h1 := (qcInterp_eq_periodicP1ShiftInterp M hv.periodic).2
    have hp := periodic_periodicP1ShiftDeriv zero_lt_one (shiftNodes M.hK M.nodes)
      (strictMono_shiftNodes M.hK M.strictMono) (shiftNodes_period M.hK M.period_eq) v_h
    rw [h1]; intro x; dsimp only
    exact congrArg (· ^ 2) (by simpa [sub_zero] using hp x)
  have hG_int : IntervalIntegrable (fun x ↦ (qcInterpDeriv M v_h x) ^ 2) volume 0 1 :=
    (hv.isH1Periodic.isH1OnInterval zero_le_one).intervalIntegrable_sq zero_le_one
  have h_cont_int_eq : ∀ b : Bond N,
      (∫ x in bondIoo b ∩ M.contRegion, (deriv v_h x) ^ 2) =
        ∫ x in bondIoo b ∩ M.contRegion, (qcInterpDeriv M v_h x) ^ 2 := fun b ↦ by
    have hmc : MeasurableSet (bondIoo b ∩ M.contRegion) := by
      rw [bondIoo_def]; exact measurableSet_Ioo.inter M.measurableSet_contRegion
    exact setIntegral_congr_ae hmc
      ((deriv_qcDisp_ae_eq_qcInterpDeriv M hv).mono fun x hx _ ↦ congrArg (· ^ 2) hx)
  have h_union_eq : ∀ b : Bond N,
      (∫ x in bondIoo b ∩ M.atomRegion, (qcInterpDeriv M v_h x) ^ 2) +
        (∫ x in bondIoo b ∩ M.contRegion, (qcInterpDeriv M v_h x) ^ 2) =
        ∫ x in bondLeft b..bondRight b, (qcInterpDeriv M v_h x) ^ 2 := fun b ↦ by
    have hlt := bondLeft_lt_bondRight b
    have hint : IntegrableOn (fun x ↦ (qcInterpDeriv M v_h x) ^ 2) (bondIoo b) volume := by
      rw [bondIoo_def]
      exact ((hv.isH1Periodic.isH1OnInterval hlt.le).intervalIntegrable_sq hlt.le).1.mono_set
        Ioo_subset_Ioc_self
    have hd : Disjoint (bondIoo b ∩ M.atomRegion) (bondIoo b ∩ M.contRegion) :=
      disjoint_iff_inf_le.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ by
        rw [QCMesh.contRegion_def] at h2; exact h2 h1
    have hmc : MeasurableSet (bondIoo b ∩ M.contRegion) := by
      rw [bondIoo_def]; exact measurableSet_Ioo.inter M.measurableSet_contRegion
    rw [← setIntegral_union hd hmc (hint.mono_set inter_subset_left)
        (hint.mono_set inter_subset_left), ← inter_union_distrib_left, QCMesh.contRegion_def,
      union_compl_self, inter_univ, bondIoo_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le]
  have hrem_nn_bond : ∀ i : Fin N,
      18 * (∫ x in bondLeft ⟨i, false⟩..bondRight ⟨i, false⟩, (qcInterpDeriv M v_h x) ^ 2) ≤
        (qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩) -
          (qcAtomBondEnergy M φ id ⟨i, false⟩ + qcContBondEnergy M φ id ⟨i, false⟩) -
          ((bondAtomRight M ⟨i, false⟩ - bondAtomLeft M ⟨i, false⟩) *
              deriv φ ((1 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, false⟩)
                (bondAtomRight M ⟨i, false⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, false⟩) (bondAtomRight M ⟨i, false⟩) v_h +
            (1 / (1 : ℝ)) * ∫ x in bondIoo ⟨i, false⟩ ∩ M.contRegion,
              deriv φ ((1 : ℝ) * deriv id x) * ((1 : ℝ) * deriv v_h x)) := fun i ↦ by
    let b : Bond N := ⟨i, false⟩
    have hr : (b.range : ℝ) = 1 := by simp [b]
    have ha_ge : 18 * (∫ x in bondIoo b ∩ M.atomRegion, (qcInterpDeriv M v_h x) ^ 2) ≤
        qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) b - qcAtomBondEnergy M φ id b -
          (bondAtomRight M b - bondAtomLeft M b) *
            deriv φ (1 * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) id) *
            intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h := by
      rcases eq_or_lt_of_le (bondAtomLeft_le_bondAtomRight M b) with heq | hlt
      · have h0 : bondIoo b ∩ M.atomRegion = ∅ := by rw [bondIoo_inter_atomRegion, heq, Ioo_self]
        rw [h0]; simp [qcAtomBondEnergy_def, heq]
      · let sb := intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h
        have hsb_bd : |sb| ≤ 1 / 50 :=
          (abs_intervalDiffQuot_le_qcLinfSlope M hv hlt).trans hv_norm.le
        have hid_q : intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) id = 1 := by
          rw [intervalDiffQuot_of_lt hlt]; simp only [id_eq]
          exact div_self (sub_pos.mpr hlt).ne'
        have hsum_q : intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b)
            (fun x ↦ id x + v_h x) = 1 + sb := by
          rw [intervalDiffQuot_of_lt hlt]; simp only [id_eq]
          dsimp only [sb]; rw [intervalDiffQuot_of_lt hlt]
          field_simp [(sub_pos.mpr hlt).ne']; ring
        obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 1)
          (by linarith [(abs_le.mp hsb_bd).1] : (0 : ℝ) < 1 + sb)
        have hc_le : c ≤ 51 / 50 := hc.2.trans (max_le (by norm_num)
          (by linarith [(abs_le.mp hsb_bd).2]))
        have h2 := morseFive_deriv2_nn_ge hc_le
        rw [show 1 + sb - 1 = sb by ring] at htc
        rw [qcAtomBondEnergy_def, qcAtomBondEnergy_def, hr, hid_q, hsum_q,
          ← nn_atomBond_energy_identity M halign hv rfl hlt]
        have hdiff : ((bondAtomRight M b - bondAtomLeft M b) / 1) * φ (1 * (1 + sb)) -
            ((bondAtomRight M b - bondAtomLeft M b) / 1) * φ (1 * 1) -
            (bondAtomRight M b - bondAtomLeft M b) * deriv φ (1 * 1) * sb =
            (bondAtomRight M b - bondAtomLeft M b) *
              (φ (1 + sb) - φ 1 - deriv φ 1 * sb) := by simp only [one_mul]; ring
        rw [hdiff, htc]
        have hmul_nn : 0 ≤ (bondAtomRight M b - bondAtomLeft M b) * sb ^ 2 :=
          mul_nonneg (sub_pos.mpr hlt).le (sq_nonneg sb)
        nlinarith [hmul_nn]
    have hc_ge : 18 * (∫ x in bondIoo b ∩ M.contRegion, (qcInterpDeriv M v_h x) ^ 2) ≤
        qcContBondEnergy M φ (fun x ↦ id x + v_h x) b - qcContBondEnergy M φ id b -
          (1 / 1) * ∫ x in bondIoo b ∩ M.contRegion,
            deriv φ (1 * deriv id x) * (1 * deriv v_h x) := by
      have hi1 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ φ ((1 : ℝ) * deriv (fun t ↦ id t + v_h t) x))
        (fun k ↦ φ (1 + qcElemSlope M v_h k)) fun m _ k x hx ↦ by
          rw [hderiv_sum m k hx, one_mul]
      have hi2 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ φ ((1 : ℝ) * deriv id x))
        (fun _ ↦ φ 1) fun m _ k x hx ↦ by rw [hderiv_id, mul_one]
      have hi3 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ deriv φ (1 * deriv id x) * (1 * deriv v_h x))
        (fun k ↦ deriv φ 1 * qcElemSlope M v_h k) fun m _ k x hx ↦ by
          rw [hderiv_id, hqc_cell_slope m k hx, mul_one, one_mul]
      have hi4 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ (deriv v_h x) ^ 2)
        (fun k ↦ (qcElemSlope M v_h k) ^ 2) fun m _ k x hx ↦ by
          rw [hqc_cell_slope m k hx]
      rw [qcContBondEnergy_def, qcContBondEnergy_def, hr, div_one, one_mul, one_mul, one_mul,
        hi1, hi2, hi3, ← h_cont_int_eq b, hi4]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      rw [← mul_assoc (18 : ℝ), ← sub_mul, ← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      let sk := qcElemSlope M v_h k
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 1)
        (by linarith [(abs_le.mp (hslope_bd k)).1] : (0 : ℝ) < 1 + sk)
      have hc_le : c ≤ 51 / 50 := hc.2.trans (max_le (by norm_num)
        (by linarith [(abs_le.mp (hslope_bd k)).2]))
      have h2 := morseFive_deriv2_nn_ge hc_le
      rw [show 1 + sk - 1 = sk by ring] at htc
      dsimp only [sk] at htc ⊢; rw [htc]; nlinarith [sq_nonneg (qcElemSlope M v_h k)]
    rw [← h_union_eq b]
    change 18 * _ ≤ _
    linarith
  have hrem_nnn_bond : ∀ i : Fin N,
      -(∫ x in bondLeft ⟨i, true⟩..bondRight ⟨i, true⟩, (qcInterpDeriv M v_h x) ^ 2) ≤
        (qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩) -
          (qcAtomBondEnergy M φ id ⟨i, true⟩ + qcContBondEnergy M φ id ⟨i, true⟩) -
          ((bondAtomRight M ⟨i, true⟩ - bondAtomLeft M ⟨i, true⟩) *
              deriv φ ((2 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, true⟩)
                (bondAtomRight M ⟨i, true⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, true⟩) (bondAtomRight M ⟨i, true⟩) v_h +
            (1 / (2 : ℝ)) * ∫ x in bondIoo ⟨i, true⟩ ∩ M.contRegion,
              deriv φ ((2 : ℝ) * deriv id x) * ((2 : ℝ) * deriv v_h x)) := fun i ↦ by
    let b : Bond N := ⟨i, true⟩
    have hr : (b.range : ℝ) = 2 := by simp [b]
    have ha_ge : -(∫ x in bondIoo b ∩ M.atomRegion, (qcInterpDeriv M v_h x) ^ 2) ≤
        qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) b - qcAtomBondEnergy M φ id b -
          (bondAtomRight M b - bondAtomLeft M b) *
            deriv φ (2 * intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) id) *
            intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h := by
      rcases eq_or_lt_of_le (bondAtomLeft_le_bondAtomRight M b) with heq | hlt
      · have h0 : bondIoo b ∩ M.atomRegion = ∅ := by rw [bondIoo_inter_atomRegion, heq, Ioo_self]
        rw [h0]; simp [qcAtomBondEnergy_def, heq]
      · let sb := intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) v_h
        have hsb_bd : |sb| ≤ 1 / 50 :=
          (abs_intervalDiffQuot_le_qcLinfSlope M hv hlt).trans hv_norm.le
        have hid_q : intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b) id = 1 := by
          rw [intervalDiffQuot_of_lt hlt]; simp only [id_eq]
          exact div_self (sub_pos.mpr hlt).ne'
        have hsum_q : intervalDiffQuot (bondAtomLeft M b) (bondAtomRight M b)
            (fun x ↦ id x + v_h x) = 1 + sb := by
          rw [intervalDiffQuot_of_lt hlt]; simp only [id_eq]
          dsimp only [sb]; rw [intervalDiffQuot_of_lt hlt]
          field_simp [(sub_pos.mpr hlt).ne']; ring
        obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 2)
          (by linarith [(abs_le.mp hsb_bd).1] : (0 : ℝ) < 2 * (1 + sb))
        have hc_ge : 98 / 50 ≤ c :=
          (le_min (by norm_num) (by linarith [(abs_le.mp hsb_bd).1])).trans hc.1
        have h2 := (abs_le.mp (morseFive_deriv2_nnn_abs_le hc_ge)).1
        rw [show 2 * (1 + sb) - 2 = 2 * sb by ring] at htc
        have hjensen : (bondAtomRight M b - bondAtomLeft M b) * sb ^ 2 ≤
            ∫ x in bondIoo b ∩ M.atomRegion, (qcInterpDeriv M v_h x) ^ 2 := by
          rw [bondIoo_inter_atomRegion, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hlt.le]
          have hs := endpointSlope_sq_div_le_integral_sq hlt (hv.isH1Periodic.isH1OnInterval hlt.le)
          have heq : (bondAtomRight M b - bondAtomLeft M b) * sb ^ 2 =
              (v_h (bondAtomRight M b) - v_h (bondAtomLeft M b)) ^ 2 /
                (bondAtomRight M b - bondAtomLeft M b) := by
            dsimp only [sb]; rw [intervalDiffQuot_of_lt hlt]
            field_simp [(sub_pos.mpr hlt).ne']
          rwa [heq]
        rw [qcAtomBondEnergy_def, qcAtomBondEnergy_def, hr, hid_q, hsum_q]
        have hdiff : ((bondAtomRight M b - bondAtomLeft M b) / 2) * φ (2 * (1 + sb)) -
            ((bondAtomRight M b - bondAtomLeft M b) / 2) * φ (2 * 1) -
            (bondAtomRight M b - bondAtomLeft M b) * deriv φ (2 * 1) * sb =
            ((bondAtomRight M b - bondAtomLeft M b) / 2) *
              (φ (2 * (1 + sb)) - φ 2 - deriv φ 2 * (2 * sb)) := by
          simp only [mul_one]; ring
        rw [hdiff, htc]
        have hlen : 0 < bondAtomRight M b - bondAtomLeft M b := sub_pos.mpr hlt
        have hmul_nn : 0 ≤ (bondAtomRight M b - bondAtomLeft M b) * sb ^ 2 :=
          mul_nonneg hlen.le (sq_nonneg sb)
        have hlo : -((bondAtomRight M b - bondAtomLeft M b) * sb ^ 2) ≤
            (bondAtomRight M b - bondAtomLeft M b) / 2 *
              ((1 / 2) * iteratedDeriv 2 φ c * (2 * sb) ^ 2) := by
          nlinarith [hmul_nn]
        linarith
    have hc_ge : -(∫ x in bondIoo b ∩ M.contRegion, (qcInterpDeriv M v_h x) ^ 2) ≤
        qcContBondEnergy M φ (fun x ↦ id x + v_h x) b - qcContBondEnergy M φ id b -
          (1 / 2) * ∫ x in bondIoo b ∩ M.contRegion,
            deriv φ (2 * deriv id x) * (2 * deriv v_h x) := by
      have hi1 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ φ ((2 : ℝ) * deriv (fun t ↦ id t + v_h t) x))
        (fun k ↦ φ (2 * (1 + qcElemSlope M v_h k))) fun m _ k x hx ↦ by
          rw [hderiv_sum m k hx]
      have hi2 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ φ ((2 : ℝ) * deriv id x))
        (fun _ ↦ φ 2) fun m _ k x hx ↦ by rw [hderiv_id, mul_one]
      have hi3 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ deriv φ (2 * deriv id x) * (2 * deriv v_h x))
        (fun k ↦ deriv φ 2 * (2 * qcElemSlope M v_h k)) fun m _ k x hx ↦ by
          rw [hderiv_id, hqc_cell_slope m k hx, mul_one]
      have hi4 := setIntegral_bondCont_cell_sum M b
        (fun x ↦ (deriv v_h x) ^ 2)
        (fun k ↦ (qcElemSlope M v_h k) ^ 2) fun m _ k x hx ↦ by
          rw [hqc_cell_slope m k hx]
      rw [qcContBondEnergy_def, qcContBondEnergy_def, hr, hi1, hi2, hi3, ← h_cont_int_eq b, hi4]
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      rw [← neg_mul, ← mul_assoc (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ),
        ← mul_assoc (1 / 2 : ℝ), ← sub_mul, ← sub_mul]
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      let sk := qcElemSlope M v_h k
      obtain ⟨c, hc, htc⟩ := hφ.exists_taylor_remainder_two (by norm_num : (0 : ℝ) < 2)
        (by linarith [(abs_le.mp (hslope_bd k)).1] : (0 : ℝ) < 2 * (1 + sk))
      have hc_ge : 98 / 50 ≤ c :=
        (le_min (by norm_num) (by linarith [(abs_le.mp (hslope_bd k)).1])).trans hc.1
      have h2 := (abs_le.mp (morseFive_deriv2_nnn_abs_le hc_ge)).1
      rw [show 2 * (1 + sk) - 2 = 2 * sk by ring] at htc
      have heq : (1 / 2 : ℝ) * φ (2 * (1 + sk)) - (1 / 2) * φ 2 -
          (1 / 2) * (deriv φ 2 * (2 * sk)) =
          (1 / 2) * (φ (2 * (1 + sk)) - φ 2 - deriv φ 2 * (2 * sk)) := by ring
      dsimp only [sk] at htc heq ⊢; rw [heq, htc]; nlinarith [sq_nonneg (qcElemSlope M v_h k)]
    rw [← h_union_eq b]
    change -( _ + _ ) ≤ _
    linarith
  have hsum1 : 18 * (∫ x in (0 : ℝ)..1, (qcInterpDeriv M v_h x) ^ 2) ≤
      ∑ i : Fin N,
        ((qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩) -
          (qcAtomBondEnergy M φ id ⟨i, false⟩ + qcContBondEnergy M φ id ⟨i, false⟩) -
          ((bondAtomRight M ⟨i, false⟩ - bondAtomLeft M ⟨i, false⟩) *
              deriv φ ((1 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, false⟩)
                (bondAtomRight M ⟨i, false⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, false⟩) (bondAtomRight M ⟨i, false⟩) v_h +
            (1 / (1 : ℝ)) * ∫ x in bondIoo ⟨i, false⟩ ∩ M.contRegion,
              deriv φ ((1 : ℝ) * deriv id x) * ((1 : ℝ) * deriv v_h x))) := by
    have hs := sum_bond_integral_periodic_eq M.hN hG_per hG_int false
    simp only [Bond.range_false, Nat.cast_one, div_one, one_mul] at hs
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hrem_nn_bond i
  have hsum2 : -(2 * (∫ x in (0 : ℝ)..1, (qcInterpDeriv M v_h x) ^ 2)) ≤
      ∑ i : Fin N,
        ((qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩) -
          (qcAtomBondEnergy M φ id ⟨i, true⟩ + qcContBondEnergy M φ id ⟨i, true⟩) -
          ((bondAtomRight M ⟨i, true⟩ - bondAtomLeft M ⟨i, true⟩) *
              deriv φ ((2 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, true⟩)
                (bondAtomRight M ⟨i, true⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, true⟩) (bondAtomRight M ⟨i, true⟩) v_h +
            (1 / (2 : ℝ)) * ∫ x in bondIoo ⟨i, true⟩ ∩ M.contRegion,
              deriv φ ((2 : ℝ) * deriv id x) * ((2 : ℝ) * deriv v_h x))) := by
    have hs := sum_bond_integral_periodic_eq M.hN hG_per hG_int true
    simp only [Bond.range_true, Nat.cast_ofNat] at hs
    rw [← hs, mul_comm 2, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul : -(1 / 2 *
        (∫ x in bondLeft ⟨i, true⟩..bondRight ⟨i, true⟩, (qcInterpDeriv M v_h x) ^ 2) * 2) =
        -(∫ x in bondLeft ⟨i, true⟩..bondRight ⟨i, true⟩, (qcInterpDeriv M v_h x) ^ 2) := by
      ring
    rw [hmul]
    exact hrem_nnn_bond i
  have hdiff_tot : qcStoredEnergy M φ (fun x ↦ id x + v_h x) - qcStoredEnergy M φ id =
      (∑ i : Fin N,
        ((qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, false⟩) -
          (qcAtomBondEnergy M φ id ⟨i, false⟩ + qcContBondEnergy M φ id ⟨i, false⟩) -
          ((bondAtomRight M ⟨i, false⟩ - bondAtomLeft M ⟨i, false⟩) *
              deriv φ ((1 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, false⟩)
                (bondAtomRight M ⟨i, false⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, false⟩) (bondAtomRight M ⟨i, false⟩) v_h +
            (1 / (1 : ℝ)) * ∫ x in bondIoo ⟨i, false⟩ ∩ M.contRegion,
              deriv φ ((1 : ℝ) * deriv id x) * ((1 : ℝ) * deriv v_h x)))) +
      (∑ i : Fin N,
        ((qcAtomBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩ +
            qcContBondEnergy M φ (fun x ↦ id x + v_h x) ⟨i, true⟩) -
          (qcAtomBondEnergy M φ id ⟨i, true⟩ + qcContBondEnergy M φ id ⟨i, true⟩) -
          ((bondAtomRight M ⟨i, true⟩ - bondAtomLeft M ⟨i, true⟩) *
              deriv φ ((2 : ℝ) * intervalDiffQuot (bondAtomLeft M ⟨i, true⟩)
                (bondAtomRight M ⟨i, true⟩) id) *
              intervalDiffQuot (bondAtomLeft M ⟨i, true⟩) (bondAtomRight M ⟨i, true⟩) v_h +
            (1 / (2 : ℝ)) * ∫ x in bondIoo ⟨i, true⟩ ∩ M.contRegion,
              deriv φ ((2 : ℝ) * deriv id x) * ((2 : ℝ) * deriv v_h x)))) := by
    rw [qcStoredEnergyDeriv_def] at hvar0
    rw [qcStoredEnergy_def, qcStoredEnergy_def, sum_bond_eq, sum_bond_eq]
    have hvar0' : (∑ i : Fin N,
        ((bondAtomRight M ⟨i, false⟩ - bondAtomLeft M ⟨i, false⟩) *
            deriv φ (1 * intervalDiffQuot (bondAtomLeft M ⟨i, false⟩)
              (bondAtomRight M ⟨i, false⟩) id) *
            intervalDiffQuot (bondAtomLeft M ⟨i, false⟩) (bondAtomRight M ⟨i, false⟩) v_h +
          (1 / 1) * ∫ x in bondIoo ⟨i, false⟩ ∩ M.contRegion,
            deriv φ (1 * deriv id x) * (1 * deriv v_h x))) +
        (∑ i : Fin N,
        ((bondAtomRight M ⟨i, true⟩ - bondAtomLeft M ⟨i, true⟩) *
            deriv φ (2 * intervalDiffQuot (bondAtomLeft M ⟨i, true⟩)
              (bondAtomRight M ⟨i, true⟩) id) *
            intervalDiffQuot (bondAtomLeft M ⟨i, true⟩) (bondAtomRight M ⟨i, true⟩) v_h +
          (1 / 2) * ∫ x in bondIoo ⟨i, true⟩ ∩ M.contRegion,
            deriv φ (2 * deriv id x) * (2 * deriv v_h x))) = 0 := by
      simpa [sum_bond_eq, Bond.range_false, Bond.range_true] using hvar0
    simp only [Finset.sum_sub_distrib]; linarith
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (qcInterpDeriv M v_h x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [qcTotalEnergy_def, qcTotalEnergy_def, hext0, hext0]
  linarith

/-- **Joint Intended-Domain Non-Vacuity**: on the Section 6 Morse potential `φ = morsePotential 5`,
inflection point `r_* = 1 + log 2 / 5`, tensile gradient `F = 1`, zero external load `f = 0`,
and the genuine non-aligned `M = 1` mesh `morseMesh12 : QCMesh 12`, all hypotheses of Theorem 8
(`abs_atomH1Norm_error_le`), Lemma 9 (`abs_atomTotalEnergy_sub_le`), and the combined total-energy
estimate (`abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le`) hold simultaneously. -/
theorem morse_main_estimates_nonvacuous :
    let N := 12; let M := morseMesh12; let φ := morsePotential 5
    let rStar := 1 + Real.log 2 / 5; let F : ℝ := 1; let f : ℝ → ℝ := fun _ ↦ 0
    let y_a : ℝ → ℝ := id; let y_qc : ℝ → ℝ := id; let τ : ℝ := 1 / 100000000
    M.AtomInteriorAligned ∧ IsInteractionPotential φ rStar ∧
      BddAbove ((fun ξ ↦ |iteratedDeriv 2 φ ξ|) '' Ici (rStar / 4)) ∧
      BddAbove ((fun ξ ↦ |iteratedDeriv 3 φ ξ|) '' Ici (rStar / 4)) ∧
      IsAtomisticDisp N f ∧ IsQCSolution M φ F f y_qc ∧
      (∀ x : ℝ, 0 < qcInterpDeriv M y_qc x) ∧
      (∀ ℓ : ℤ, rStar / 2 ≤ atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ) ∧
      0 < stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) ∧
      IsAtomisticSolution N φ F f y_a ∧ 0 < τ ∧
      atomLinfNorm N (fun ℓ ↦ atomStrain N (atomVec N y_a) ℓ -
        atomStrain N (atomVec N (projDeformQCToAtom N F y_qc)) ℓ) ≤ τ ∧
      τ ≤ rStar / 4 ∧
      hessianLipConst φ (rStar / 4) * τ ≤
        stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc)) / 2 := by
  dsimp only
  have hN : (0 : ℕ) < 12 := by decide
  have hφ := isInteractionPotential_morse (by norm_num : (0 : ℝ) < 5)
  have hM2 := bddAbove_iteratedDeriv_two_morse (by norm_num : (0 : ℝ) ≤ 5)
    ((1 + Real.log 2 / 5) / 4)
  have hM3 := bddAbove_iteratedDeriv_three_morse (by norm_num : (0 : ℝ) ≤ 5)
    ((1 + Real.log 2 / 5) / 4)
  have hproj_id : projDeformQCToAtom 12 1 id = id := funext fun x ↦ by
    rw [projDeformQCToAtom_apply, projQCToAtom_apply]
    have hid_sub : (fun t : ℝ ↦ id t - 1 * t) = fun _ ↦ 0 := funext fun t ↦ by simp
    rw [hid_sub]
    have hz : atomInterp 12 (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun t ↦ by
      simpa using atomInterp_smul 12 0 (fun _ ↦ (1 : ℝ)) t
    rw [hz]; simp
  have hst_id : ∀ ℓ : ℤ, atomStrain 12 (atomVec 12 id) ℓ = 1 := fun ℓ ↦ by
    simp only [atomStrain_apply, atomVec_apply, id_eq]
    push_cast; field_simp [(atomSpacing_pos hN).ne']; ring
  have hqc_pos : ∀ x : ℝ, 0 < qcInterpDeriv morseMesh12 id x := fun x ↦ by
    rw [show (id : ℝ → ℝ) = fun t ↦ (1 : ℝ) * t + 0 from funext fun _ ↦ by simp [id_eq],
      qcInterpDeriv_add_linear, qcInterpDeriv_apply, endpointSlope_apply]
    simp
  have hA := stabilityConst_morseFive_gt_45 hN
  have hτ2 : hessianLipConst (morsePotential 5) ((1 + Real.log 2 / 5) / 4) * (1 / 100000000) ≤
      stabilityConst 12 (morsePotential 5) (atomVec 12 (projDeformQCToAtom 12 1 id)) / 2 := by
    have hlt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hexp4 : Real.exp 4 < 81 := by
      have h1 : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt3 (Real.exp_pos 1).le (by decide)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1; linarith
    have hexp8 : Real.exp 8 < 6561 := by
      have h1 : Real.exp 8 = (Real.exp 4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]; nlinarith [Real.exp_pos 4]
    have hbd_all : ∀ {μ : ℝ}, 1 / 4 ≤ μ →
        derivSupNorm 3 (morsePotential 5) (Ici μ) ≤ 6581250 := fun {μ} hμ ↦ by
      rw [derivSupNorm_def]
      refine Real.sSup_le ?_ (by norm_num)
      rintro _ ⟨ξ, hξ, rfl⟩
      dsimp only
      rw [iteratedDeriv_three_morsePotential]
      have h1 : Real.exp (-5 * (ξ - 1)) ≤ Real.exp 4 :=
        Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hξ])
      have h2 : Real.exp (-2 * 5 * (ξ - 1)) ≤ Real.exp 8 :=
        Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hξ])
      have ha1 : |2 * 5 ^ 3 * Real.exp (-5 * (ξ - 1)) -
            8 * 5 ^ 3 * Real.exp (-2 * 5 * (ξ - 1))| ≤
          2 * 5 ^ 3 * Real.exp (-5 * (ξ - 1)) +
            8 * 5 ^ 3 * Real.exp (-2 * 5 * (ξ - 1)) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      linarith
    have h1 := hbd_all (by linarith [morseFive_rStar_bounds.1] :
      1 / 4 ≤ (1 + Real.log 2 / 5) / 4)
    have h2 := hbd_all (by linarith [morseFive_rStar_bounds.1] :
      1 / 4 ≤ 2 * ((1 + Real.log 2 / 5) / 4))
    rw [hessianLipConst_def, hproj_id]
    linarith
  refine ⟨morseMesh12_atomInteriorAligned, hφ, hM2, hM3, isAtomisticDisp_zero hN,
    isQCSolution_morseFive morseMesh12 morseMesh12_atomInteriorAligned, hqc_pos,
    fun ℓ ↦ by rw [hproj_id, hst_id]; linarith [morseFive_rStar_bounds.2],
    by rw [hproj_id]; linarith, isAtomisticSolution_morseFive hN, by norm_num, ?_, ?_, hτ2⟩
  · refine atomLinfNorm_le_of_forall (by norm_num) fun ℓ _ ↦ by
      rw [hproj_id, sub_self, abs_zero]; norm_num
  · linarith [morseFive_rStar_bounds.1]

end Papers.arxiv_1112_5480

end
