module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqing Xie, Li-Lian Wang, Xiaodan Zhao, "On
   Exponential Convergence of Gegenbauer Interpolation and Spectral Differentiation",
   arXiv:1109.5509, https://arxiv.org/abs/1109.5509. Original paper copyright (c) 2011 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1109_5509.GegenbauerGaussError
public import Papers.arxiv_1109_5509.HermiteHigherDeriv

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Uniform Derivative Error Estimates for Gegenbauer–Gauss Interpolation

Formalizes Remark 4.2 (equations `(4.14)–(4.16)`, `ExpConv-arXiv-Sept2011.tex:1029–1049`) of Xie,
Wang, and
Zhao (`arXiv:1109.5509`) on uniform higher-order derivative error bounds `O(n^{λ + 2k} / ρ^n)`
over `[-1, 1]` for Gegenbauer–Gauss interpolation under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.hermite_ellipse_deriv_sub_gegenbauerGaussInterp`: differentiated
  Hermite contour integral for Gegenbauer–Gauss interpolation (`eq. (4.14)`).
* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_iteratedDeriv_error_Icc`: uniform `k`-th
  derivative error bound on `[-1, 1]` (`eq. (4.16)`).
* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_deriv_error_Icc`: uniform first-derivative
  error bound on `[-1, 1]` (`eq. (4.15)`).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(4.14)` (`ExpConv-arXiv-Sept2011.tex:1030–1032`):
    `hermite_ellipse_deriv_sub_gegenbauerGaussInterp`.
  - Remark 4.2 (`eq. (4.15)`, `ExpConv-arXiv-Sept2011.tex:1041–1043`):
    `gegenbauerGaussInterp_deriv_error_Icc`.
  - Remark 4.2 (`eq. (4.16)`, `ExpConv-arXiv-Sept2011.tex:1045–1047`):
    `gegenbauerGaussInterp_iteratedDeriv_error_Icc`.

-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section Remark42

/-- **Differentiated Hermite contour integral for Gegenbauer–Gauss interpolation**
(Remark 4.2, eq. `(4.14)`, `ExpConv-arXiv-Sept2011.tex:1030–1032`). -/
theorem hermite_ellipse_deriv_sub_gegenbauerGaussInterp {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) {U : Set ℂ} (hU : IsOpen U)
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u U)
    (hu_real : ∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (deriv (fun t : ℝ ↦ (u t).re) x -
      (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval x : ℂ) =
    (2 * Real.pi * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((((gegenbauerPoly ℝ lam (n + 1)).derivative.eval x : ℝ) : ℂ) /
          (joukowsky (circleMap 0 ρ θ) - (x : ℂ)) +
        (((gegenbauerPoly ℝ lam (n + 1)).eval x : ℝ) : ℂ) /
          (joukowsky (circleMap 0 ρ θ) - (x : ℂ)) ^ 2) *
        (u (joukowsky (circleMap 0 ρ θ)) /
          ((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval
            (joukowsky (circleMap 0 ρ θ))) *
        deriv (fun t : ℝ ↦ joukowsky (circleMap 0 ρ t)) θ := by
  rw [gegenbauerGaussInterp_def]
  exact hermite_ellipse_deriv_sub_interp hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero hlam hne (n + 1))
    (injective_gegenbauerGaussNodes hlam n) (gegenbauerGaussNodes_mem_Icc hlam n)
    (eval_gegenbauerPoly_gegenbauerGaussNodes hlam n) hx

/-- **Remark 4.2 higher-order derivative estimate** (`eq. (4.16)`,
`ExpConv-arXiv-Sept2011.tex:1029–1047`): for `ρ > 1`, `λ > -1/2` (`λ ≠ 0`), and `k ≥ 1`, there
exists `C > 0`
independent of `u`, `M_ρ`, `n`, and `x` such that
`‖(u - I_n u)^{(k)}‖_{L^∞([-1,1])} ≤ C M_ρ n^{λ + 2k} / ρ^n` for all `n ≥ 1`. -/
theorem gegenbauerGaussInterp_iteratedDeriv_error_Icc {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0,
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
              (gegenbauerGaussInterp lam n (fun s ↦ (u s).re)).eval t) x| ≤
            C * M_ρ * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hδ_pos : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have hΓlam_pos : 0 < |Real.Gamma lam| := abs_pos.mpr (gamma_ne_zero_of_neg_half_lt hlam hne)
  let b_den : ℝ := if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam)
  have hb_den_pos : 0 < b_den := by dsimp [b_den]; split_ifs <;> positivity
  have hden_ev :=
    gegenbauerMinMod_ratio_eventually_ge hρ hlam hne (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hden_ev
  let P_j : ℕ → ℝ := fun j ↦ |(2 : ℝ) ^ j * (ascPochhammer ℝ j).eval lam|
  have hshift_bd : ∀ j : ℕ, ∃ N_j : ℕ, 1 ≤ N_j ∧
      (1 ≤ j → ∀ m : ℕ, N_j ≤ m →
        (gegenbauerPoly ℝ (lam + (j : ℝ)) m).eval 1 ≤
          2 * ((m : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) / Real.Gamma (2 * (lam + (j : ℝ))))) := by
    intro j
    by_cases hj : 1 ≤ j
    · have hμ : 0 < lam + (j : ℝ) := by
        have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
        linarith
      have hlim := tendsto_eval_one_gegenbauerPoly_asymptotic hμ
      obtain ⟨Nj, hNj⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
      refine ⟨max Nj 1, le_max_right _ _, fun _ m hm ↦ ?_⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
      have hΓ_pos : 0 < Real.Gamma (2 * (lam + (j : ℝ))) := Real.Gamma_pos_of_pos (by linarith)
      have hden_pos :
          0 < (m : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) / Real.Gamma (2 * (lam + (j : ℝ))) := by
        positivity
      have hd := hNj m (le_trans (le_max_left _ _) hm)
      rw [Real.dist_eq, abs_lt] at hd
      exact (div_le_iff₀ hden_pos).mp (by linarith [hd.2])
    · exact ⟨1, le_rfl, fun h ↦ absurd h hj⟩
  choose N_shift hN_shift_ge hN_shift_le using hshift_bd
  let N_shifts : ℕ := (Finset.Icc 1 k).sup fun j ↦ N_shift j + j
  have h0_bound : ∃ C0 > 0, ∃ N_zero : ℕ, 1 ≤ N_zero ∧ ∀ n : ℕ, N_zero ≤ n →
      ∀ x ∈ Icc (-1 : ℝ) 1,
        |(gegenbauerPoly ℝ lam (n + 1)).eval x| ≤ C0 * (n : ℝ) ^ (max (2 * lam - 1) (lam - 1)) := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨D, hD, hD_bd⟩ := exists_const_abs_gegenbauerPoly_eval_le hlam hneg
      refine ⟨D, hD, 1, le_rfl, fun n hn x hx ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 := hD_bd (n + 1) (by omega) x hx
      have h2 : ((n + 1 : ℕ) : ℝ) ^ (lam - 1) ≤ (n : ℝ) ^ (lam - 1) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by push_cast; linarith) (by linarith)
      have h3 : (n : ℝ) ^ (lam - 1) ≤ (n : ℝ) ^ (max (2 * lam - 1) (lam - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hD.le)
    · obtain ⟨N_z, hN_z⟩ := eval_one_gegenbauerPoly_eventually_le hpos zero_lt_one
      refine ⟨2 / Real.Gamma (2 * lam), div_pos two_pos (Real.Gamma_pos_of_pos (by linarith)),
        max N_z 1, le_max_right _ _, fun n hn x hx ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have h1 := (abs_gegenbauerPoly_eval_le_of_pos hpos (n + 1) hx).trans
        (hN_z n (le_trans (le_max_left _ _) hn))
      have h2 : (n : ℝ) ^ (2 * lam - 1) ≤ (n : ℝ) ^ (max (2 * lam - 1) (lam - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (le_max_left _ _)
      have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by linarith)
      calc |(gegenbauerPoly ℝ lam (n + 1)).eval x|
          ≤ (1 + 1) * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam)) := h1
        _ = (2 / Real.Gamma (2 * lam)) * (n : ℝ) ^ (2 * lam - 1) := by ring
        _ ≤ (2 / Real.Gamma (2 * lam)) * (n : ℝ) ^ (max (2 * lam - 1) (lam - 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨C0, hC0, N_zero, hN_zero_1, hN_zero_le⟩ := h0_bound
  let N : ℕ := max (max N0 1) (max (max k N_zero) N_shifts)
  have hN1 : 1 ≤ N := le_trans (le_max_right N0 1) (le_max_left _ _)
  let denomFac : ℝ := 2 * |Real.Gamma lam| * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ * b_den)
  have hdenomFac_nn : 0 ≤ denomFac := by dsimp [denomFac]; positivity
  let termBound : ℕ → ℝ := fun j ↦
    if hj0 : j = 0 then (k ! : ℝ) * C0 / (bernsteinDist ρ) ^ (k + 1)
    else if hjk : j ≤ k then
      ((Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
        (P_j j * (2 / Real.Gamma (2 * (lam + (j : ℝ))))) / (bernsteinDist ρ) ^ (k - j + 1))
    else 0
  let C_asymp : ℝ := denomFac * ∑ j ∈ Finset.range (k + 1), termBound j
  let maxPoly_small : ℕ → ℕ → ℝ := fun n j ↦
    |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval 1| +
      4 * |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).coeff 0| +
      ∑ i ∈ Finset.range (n + 2),
        |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).coeff i|
  let F_small : ℕ → ℝ := fun n ↦
    (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / gegenbauerMinMod ρ lam n) *
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
          (maxPoly_small n j) / (bernsteinDist ρ) ^ (k - j + 1)
  let C_small : ℝ :=
    ∑ n ∈ Finset.Ico 1 N, F_small n / ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n)
  let C : ℝ := max C_asymp C_small + 1
  have hC_asymp_nn : 0 ≤ C_asymp := by
    refine mul_nonneg hdenomFac_nn (Finset.sum_nonneg fun j _ ↦ ?_)
    dsimp [termBound]; split_ifs
    · positivity
    · have hΓ_pos : 0 < Real.Gamma (2 * (lam + (j : ℝ))) := by
        refine Real.Gamma_pos_of_pos ?_
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ‹j ≠ 0›
        linarith
      positivity
    · exact le_rfl
  have hC_small_nn : 0 ≤ C_small := by
    refine Finset.sum_nonneg fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmin := (gegenbauerMinMod_spec hρ hlam hne n).1
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)) (by positivity)
    have hmp_nn : 0 ≤ maxPoly_small n j := by
      dsimp [maxPoly_small]
      have hs : 0 ≤ ∑ i ∈ Finset.range (n + 2),
          |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).coeff i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [abs_nonneg ((Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval 1),
        abs_nonneg ((Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).coeff 0)]
    positivity
  have hC_pos : 0 < C := by dsimp [C]; linarith [le_max_left C_asymp C_small]
  refine ⟨C, hC_pos, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := gegenbauerMinMod_spec hρ hlam hne n
  have hbase := abs_iteratedDeriv_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero hlam hne (n + 1)) (injective_gegenbauerGaussNodes hlam n)
    (gegenbauerGaussNodes_mem_Icc hlam n) (eval_gegenbauerPoly_gegenbauerGaussNodes hlam n)
    hm_pos hm_lb hM_ρ hu_ub k hx
  change |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
      (gegenbauerGaussInterp lam n (fun s ↦ (u s).re)).eval t) x| ≤ _ at hbase
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmain_bound :
      (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / gegenbauerMinMod ρ lam n) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
            |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
            (bernsteinDist ρ) ^ (k - j + 1) ≤
      C * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
    by_cases hnN : N ≤ n
    · have hden_lb : (1 / 2 : ℝ) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| *
          b_den) ≤ gegenbauerMinMod ρ lam n := by
        have h1 := hN0 n (le_trans (le_max_left N0 1) (le_trans (le_max_left _ _) hnN))
        have hden_pos : 0 < (n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| * b_den := by
          positivity
        rw [le_div_iff₀ hden_pos] at h1
        have h2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
        dsimp [b_den] at h1 ⊢
        linarith
      have hm_inv : (gegenbauerMinMod ρ lam n)⁻¹ ≤
          2 * |Real.Gamma lam| / ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) * b_den) := by
        have h1 : (2 * |Real.Gamma lam| / ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) * b_den))⁻¹ =
            (1 / 2 : ℝ) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) * b_den / |Real.Gamma lam|) := by
          field_simp
        have hden2 : 0 < (1 / 2 : ℝ) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) /
            |Real.Gamma lam| * b_den) := by
          positivity
        have hinv := inv_anti₀ hden2 hden_lb
        refine hinv.trans_eq ?_
        field_simp [hΓlam_pos.ne', (Real.rpow_pos_of_pos hn_pos (lam - 1)).ne',
          (pow_pos hρ0 (n + 1)).ne', hb_den_pos.ne']
      have hterm_le : ∀ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
            |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
            (bernsteinDist ρ) ^ (k - j + 1) ≤
          termBound j * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases eq_or_ne j 0 with rfl | hj0
        · simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, Nat.cast_one, one_mul,
            Nat.sub_zero, termBound, ↓reduceDIte]
          have hn_Nz : N_zero ≤ n :=
            le_trans (le_max_right k N_zero) (le_trans (le_max_left _ N_shifts)
              (le_trans (le_max_right _ _) hnN))
          have h0 := hN_zero_le n hn_Nz x hx
          have hexp_le : max (2 * lam - 1) (lam - 1) ≤ 2 * lam + 2 * (k : ℝ) - 1 := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
            exact max_le (by linarith) (by linarith)
          have hrpow_le : (n : ℝ) ^ (max (2 * lam - 1) (lam - 1)) ≤
              (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hexp_le
          have h0' : |(gegenbauerPoly ℝ lam (n + 1)).eval x| ≤
              C0 * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) :=
            h0.trans (mul_le_mul_of_nonneg_left hrpow_le hC0.le)
          calc ((k ! : ℝ) * |(gegenbauerPoly ℝ lam (n + 1)).eval x|) /
                (bernsteinDist ρ) ^ (k + 1)
              ≤ ((k ! : ℝ) * (C0 * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1))) /
                  (bernsteinDist ρ) ^ (k + 1) := by gcongr
            _ = ((k ! : ℝ) * C0 / (bernsteinDist ρ) ^ (k + 1)) *
                  (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by ring
        · have hj_pair : 1 ≤ j ∧ j ≤ k := ⟨Nat.one_le_iff_ne_zero.mpr hj0, hjk⟩
          have hjn : j ≤ n + 1 :=
            hjk.trans (le_trans (le_max_left k N_zero)
              (le_trans (le_max_left _ N_shifts) (le_trans (le_max_right _ _) hnN)) |>.trans
              (Nat.le_succ n))
          have hm_ge : N_shift j ≤ n + 1 - j := by
            have hsup : N_shift j + j ≤ N_shifts :=
              Finset.le_sup (f := fun j ↦ N_shift j + j) (Finset.mem_Icc.mpr hj_pair)
            have hNn : N_shifts ≤ n :=
              le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN)
            omega
          have hm_le_n : n + 1 - j ≤ n := by omega
          have hm_pos : 1 ≤ n + 1 - j := by
            have := hN_shift_ge j; omega
          have hμ : 0 < lam + (j : ℝ) := by
            have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj_pair.1
            linarith
          have hexp_pos : 0 ≤ 2 * (lam + (j : ℝ)) - 1 := by
            have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj_pair.1
            linarith
          have heval_le : |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| ≤
              P_j j * (2 / Real.Gamma (2 * (lam + (j : ℝ)))) *
                (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by
            rw [iterate_derivative_gegenbauerPoly lam hjn, eval_mul, eval_C, abs_mul]
            change P_j j * |(gegenbauerPoly ℝ (lam + (j : ℝ)) (n + 1 - j)).eval x| ≤ _
            have h1 := (abs_gegenbauerPoly_eval_le_of_pos hμ (n + 1 - j) hx).trans
              (hN_shift_le j hj_pair.1 (n + 1 - j) hm_ge)
            have h2 : ((n + 1 - j : ℕ) : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) ≤
                (n : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm_le_n) hexp_pos
            have h3 : (n : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) ≤
                (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by
              refine Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) ?_
              have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
              linarith
            have hΓ_pos : 0 < Real.Gamma (2 * (lam + (j : ℝ))) :=
              Real.Gamma_pos_of_pos (by linarith)
            calc P_j j * |(gegenbauerPoly ℝ (lam + (j : ℝ)) (n + 1 - j)).eval x|
                ≤ P_j j * (2 * (((n + 1 - j : ℕ) : ℝ) ^ (2 * (lam + (j : ℝ)) - 1) /
                    Real.Gamma (2 * (lam + (j : ℝ))))) :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = P_j j * ((2 / Real.Gamma (2 * (lam + (j : ℝ)))) *
                    ((n + 1 - j : ℕ) : ℝ) ^ (2 * (lam + (j : ℝ)) - 1)) := by ring
              _ ≤ P_j j * ((2 / Real.Gamma (2 * (lam + (j : ℝ)))) *
                    (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)) (abs_nonneg _)
              _ = P_j j * (2 / Real.Gamma (2 * (lam + (j : ℝ)))) *
                    (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by ring
          simp only [termBound, hj0, hjk, ↓reduceDIte]
          calc (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
                |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
                (bernsteinDist ρ) ^ (k - j + 1)
              ≤ (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
                  (P_j j * (2 / Real.Gamma (2 * (lam + (j : ℝ)))) *
                    (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) /
                  (bernsteinDist ρ) ^ (k - j + 1) := by gcongr
            _ = _ := by ring
      have hsum_le :
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
              |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
              (bernsteinDist ρ) ^ (k - j + 1) ≤
          (∑ j ∈ Finset.range (k + 1), termBound j) * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hterm_le
      have hrpow_sub : (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) / (n : ℝ) ^ (lam - 1) =
          (n : ℝ) ^ (lam + 2 * (k : ℝ)) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      have hC_step : C_asymp ≤ C := by dsimp [C]; linarith [le_max_left C_asymp C_small]
      calc (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / gegenbauerMinMod ρ lam n) * _
          ≤ (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) *
              (2 * |Real.Gamma lam| / ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) * b_den))) *
              ((∑ j ∈ Finset.range (k + 1), termBound j) *
                (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) := by
            refine mul_le_mul ?_ hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left hm_inv (by positivity)
        _ = C_asymp * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
            dsimp [C_asymp, denomFac]
            rw [← hrpow_sub]
            field_simp [hρ0.ne', hb_den_pos.ne', (Real.rpow_pos_of_pos hn_pos (lam - 1)).ne',
              (pow_pos hρ0 n).ne']
            simp only [pow_succ]; ring
        _ ≤ C * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) :=
            mul_le_mul_of_nonneg_right hC_step (by positivity)
    · push Not at hnN
      have hn_Ico : n ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hn, hnN⟩
      have hpoly_le : ∀ j : ℕ,
          |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| ≤
            maxPoly_small n j := by
        intro j
        have hdeg_iter : ∀ m : ℕ,
            (Polynomial.derivative^[m] (gegenbauerPoly ℝ lam (n + 1))).natDegree ≤
              (gegenbauerPoly ℝ lam (n + 1)).natDegree := fun m ↦ by
          induction m with
          | zero => exact le_rfl
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            exact le_trans (natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) ihm)
        set Rj : ℝ[X] := Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))
        have hRj_deg : Rj.natDegree ≤ n + 1 :=
          (hdeg_iter j).trans (natDegree_gegenbauerPoly_le ℝ lam (n + 1))
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hRj_deg)]
        have hsum_abs : |∑ i ∈ Finset.range (n + 2), Rj.coeff i * x ^ i| ≤
            ∑ i ∈ Finset.range (n + 2), |Rj.coeff i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))
        have h1 := abs_nonneg (Rj.eval 1)
        have h2 := abs_nonneg (Rj.coeff 0)
        dsimp [maxPoly_small]
        linarith
      have hF_le : (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / gegenbauerMinMod ρ lam n) *
            ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
                |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
                (bernsteinDist ρ) ^ (k - j + 1) ≤ F_small n := by
        dsimp [F_small]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        gcongr
        exact hpoly_le j
      have hdiv_pos : 0 < (n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n := by positivity
      have hC_small_ge : F_small n / ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) ≤ C_small :=
        Finset.single_le_sum (f := fun m : ℕ ↦
          F_small m / ((m : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ m))
          (fun m hm ↦ by
            have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
            have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
            have hm_min := (gegenbauerMinMod_spec hρ hlam hne m).1
            refine div_nonneg (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun j _ ↦ by
                have hmp_nn : 0 ≤ maxPoly_small m j := by
                  dsimp [maxPoly_small]
                  have hs : 0 ≤ ∑ i ∈ Finset.range (m + 2),
                      |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (m + 1))).coeff i| :=
                    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
                  linarith [abs_nonneg ((Polynomial.derivative^[j]
                    (gegenbauerPoly ℝ lam (m + 1))).eval 1),
                    abs_nonneg ((Polynomial.derivative^[j]
                      (gegenbauerPoly ℝ lam (m + 1))).coeff 0)]
                positivity)) (by positivity)) hn_Ico
      have hFn_le : F_small n ≤ C_small * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) :=
        (div_le_iff₀ hdiv_pos).mp hC_small_ge
      have hC_step : C_small ≤ C := by dsimp [C]; linarith [le_max_right C_asymp C_small]
      exact hF_le.trans (hFn_le.trans (mul_le_mul_of_nonneg_right hC_step hdiv_pos.le))
  calc |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
          (gegenbauerGaussInterp lam n (fun s ↦ (u s).re)).eval t) x|
      ≤ M_ρ * ((Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / gegenbauerMinMod ρ lam n) *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
              |(Polynomial.derivative^[j] (gegenbauerPoly ℝ lam (n + 1))).eval x| /
              (bernsteinDist ρ) ^ (k - j + 1)) := by
        refine hbase.trans_eq ?_; ring
    _ ≤ M_ρ * (C * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n)) :=
        mul_le_mul_of_nonneg_left hmain_bound hM_ρ
    _ = C * M_ρ * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by ring

/-- **Remark 4.2 first-derivative uniform estimate** (`eq. (4.15)`,
`ExpConv-arXiv-Sept2011.tex:1029–1043`): for `ρ > 1` and `λ > -1/2` (`λ ≠ 0`), there exists `C > 0`
independent
of `u`, `M_ρ`, `n`, and `x` such that `‖(u - I_n u)'‖_{L^∞([-1,1])} ≤ C M_ρ n^{λ + 2} / ρ^n` for
all `n ≥ 1`. -/
theorem gegenbauerGaussInterp_deriv_error_Icc {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ C > 0,
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |deriv (fun t : ℝ ↦ (u t).re) x -
            (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval x| ≤
            C * M_ρ * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨C, hC, hbound⟩ :=
    gegenbauerGaussInterp_iteratedDeriv_error_Icc hρ hlam hne (k := 1) le_rfl
  refine ⟨C, hC, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have h1 := hbound hU hρU hu hu_real hM_ρ hu_ub n hn x hx
  have hz : (x : ℂ) ∈ U :=
    hρU (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩))
  have hu_at : HasDerivAt u (deriv u (x : ℂ)) (x : ℂ) :=
    ((hu _ hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hu_re_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (u (t : ℂ)).re) x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hu_at.scomp x ((hasDerivAt_id x).ofReal_comp))).differentiableAt
  let P_ℝ : ℝ[X] := gegenbauerGaussInterp lam n (fun s ↦ (u s).re)
  have hderiv_eq :
      iteratedDeriv 1 (fun t : ℝ ↦ (u (t : ℂ)).re - P_ℝ.eval t) x =
        deriv (fun t : ℝ ↦ (u t).re) x - P_ℝ.derivative.eval x := by
    rw [iteratedDeriv_one]
    exact (hu_re_diff.hasDerivAt.sub (P_ℝ.hasDerivAt x)).deriv
  rw [hderiv_eq] at h1
  simpa only [Nat.cast_one, mul_one] using h1

end Remark42

end Papers.arxiv_1109_5509
