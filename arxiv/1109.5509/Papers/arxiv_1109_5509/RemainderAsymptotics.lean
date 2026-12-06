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

public import Papers.arxiv_1109_5509.Asymptotics
public import Papers.arxiv_1109_5509.Defs
public import Papers.arxiv_1109_5509.GegenbauerEllipse

import Papers.arxiv_1109_5509.RemainderHelpers

/-!
# Non-Asymptotic Remainder Bounds on Bernstein Ellipses

Formalizes equation `(3.7)` and Theorem 3.1 (equations `(3.15)–(3.18)`,
`ExpConv-arXiv-Sept2011.tex:550–576`)
of Xie, Wang, and Zhao (`arXiv:1109.5509`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.norm_cpow_one_sub_inv_sq_sub_div_le_remainder`:
  remainder inequality `(3.7)` (`ExpConv-arXiv-Sept2011.tex:467`).
* `Papers.arxiv_1109_5509.gegenbauerEllipseRemainder_le_of_one_lt`:
  Theorem 3.1(i) (eq. `(3.16)`, `ExpConv-arXiv-Sept2011.tex:550–568`).
* `Papers.arxiv_1109_5509.gegenbauerEllipseRemainder_le_of_lt_one`:
  Theorem 3.1(ii) (eq. `(3.18)`, `ExpConv-arXiv-Sept2011.tex:569–575`).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Eq. `(3.7)` (`ExpConv-arXiv-Sept2011.tex:467`): `norm_cpow_one_sub_inv_sq_sub_div_le_remainder`.
  - Theorem 3.1 (`eqs. (3.15)–(3.18)`, `ExpConv-arXiv-Sept2011.tex:550–576`):
    `gegenbauerEllipseRemainder_le_of_one_lt`,
    `gegenbauerEllipseRemainder_le_of_lt_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section RemainderSplit

/-- Equation `(3.7)` (`ExpConv-arXiv-Sept2011.tex:467`): on the Bernstein ellipse `z = J(w)` with
`‖w‖ = ρ > 1`
and `-1/2 < λ`, `λ ≠ 0`, the approximation error `|(1 - w^{-2})^{-λ} - C_n^λ(z)/(g_n^λ w^n)|` is
bounded by `R_n(ρ, λ)`. -/
theorem norm_cpow_one_sub_inv_sq_sub_div_le_remainder {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (n : ℕ) {w : ℂ} (hw : ‖w‖ = ρ) :
    ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
        (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
          ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖ ≤
      gegenbauerEllipseRemainder ρ lam n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; linarith
  have hgn0 : gegenbauerCoeff lam n ≠ 0 := gegenbauerCoeff_ne_zero hlam hne n
  have hgnC0 : (gegenbauerCoeff lam n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgn0
  have hsum := hasSum_gegenbauerCoeff_zpow (lam := lam) hρ hw
  have hsplit := hsum.summable.sum_add_tsum_nat_add (n + 1)
  rw [hsum.tsum_eq] at hsplit
  have hpoly_map :
      ((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w) =
        (gegenbauerPoly ℂ (lam : ℂ) n).eval (Complex.joukowsky w) := by
    rw [Polynomial.map_gegenbauerPoly]
    simp
  have hjouk := eval_gegenbauerPoly_ofReal_joukowsky lam n hw0
  have hdiv_eq :
      (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
        ((gegenbauerCoeff lam n : ℂ) * w ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        (((gegenbauerCoeff lam (n - k) / gegenbauerCoeff lam n : ℝ) : ℂ) *
          (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ)))) := by
    rw [hpoly_map, hjouk, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.ofReal_div]
    have hwn0 : (w ^ n : ℂ) ≠ 0 := pow_ne_zero n hw0
    have hzpow : w ^ ((n : ℤ) - 2 * (k : ℤ)) / w ^ n = w ^ (-(2 * (k : ℤ))) := by
      rw [← zpow_natCast, ← zpow_sub₀ hw0]
      congr 1; ring
    calc
      (gegenbauerCoeff lam k : ℂ) * (gegenbauerCoeff lam (n - k) : ℂ) *
          w ^ ((n : ℤ) - 2 * (k : ℤ)) / ((gegenbauerCoeff lam n : ℂ) * w ^ n)
          = ((gegenbauerCoeff lam (n - k) : ℂ) / (gegenbauerCoeff lam n : ℂ)) *
              (gegenbauerCoeff lam k : ℂ) * (w ^ ((n : ℤ) - 2 * (k : ℤ)) / w ^ n) := by
            field_simp [hgnC0, hwn0]
      _ = ((gegenbauerCoeff lam (n - k) : ℂ) / (gegenbauerCoeff lam n : ℂ)) *
            (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ))) := by rw [hzpow]
  have hhead_sub :
      (∑ k ∈ Finset.range (n + 1), (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ)))) -
        (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
          ((gegenbauerCoeff lam n : ℂ) * w ^ n) =
      ∑ k ∈ Finset.Icc 1 n,
        (gegenbauerRatioDiff lam n k : ℂ) * (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ))) := by
    rw [hdiv_eq, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [Nat.sub_zero, div_self hgn0, Complex.ofReal_one, one_mul, sub_self, add_zero]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [gegenbauerRatioDiff_def, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
      ring
  have hdiff_eq :
      (1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
        (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
          ((gegenbauerCoeff lam n : ℂ) * w ^ n) =
      (∑ k ∈ Finset.Icc 1 n,
        (gegenbauerRatioDiff lam n k : ℂ) * (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ)))) +
      ∑' k : ℕ, (gegenbauerCoeff lam (k + n + 1) : ℂ) *
        w ^ (-(2 * ((k + n + 1 : ℕ) : ℤ))) := by
    rw [← hsplit, add_sub_right_comm, hhead_sub]
    congr 1
  have htail_summable :
      Summable (fun k : ℕ ↦ (gegenbauerCoeff lam (k + n + 1) : ℂ) *
        w ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) := by
    have hs := (summable_nat_add_iff (n + 1)).mpr hsum.summable
    refine hs.congr fun k ↦ ?_
    rw [show k + (n + 1) = k + n + 1 by omega]
  have hterm_norm (a : ℝ) (j : ℕ) :
      ‖(a : ℂ) * w ^ (-(2 * (j : ℤ)))‖ = |a| * ρ ^ (-(2 * (j : ℤ))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, hw]
  rw [hdiff_eq, gegenbauerEllipseRemainder_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul :
        (gegenbauerRatioDiff lam n k : ℂ) * (gegenbauerCoeff lam k : ℂ) *
            w ^ (-(2 * (k : ℤ))) =
          ((gegenbauerRatioDiff lam n k * gegenbauerCoeff lam k : ℝ) : ℂ) *
            w ^ (-(2 * (k : ℤ))) := by
      rw [Complex.ofReal_mul]
    rw [hmul, hterm_norm, abs_mul]
  · refine (norm_tsum_le_tsum_norm htail_summable.norm).trans (le_of_eq ?_)
    exact tsum_congr fun k ↦ hterm_norm _ _

end RemainderSplit

section Theorem31

/-- **Theorem 3.1(i)** (equations `(3.15)–(3.17)`, `ExpConv-arXiv-Sept2011.tex:550–568`):
non-asymptotic upper bound
on `R_n(ρ, λ)` for `λ > 1` and `1 ≤ m ≤ n` satisfying `m + 2 ≥ (λ - 1)((2 ln ρ)⁻¹ - 1)`. -/
theorem gegenbauerEllipseRemainder_le_of_one_lt {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 1 < lam)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hcond : (m : ℝ) + 2 ≥ (lam - 1) * (1 / (2 * Real.log ρ) - 1)) :
    gegenbauerEllipseRemainder ρ lam n ≤
      gegenbauerRatioDiff lam n m * ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1) +
        ((Real.Gamma lam)⁻¹ *
            Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1)))) *
          ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
          (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam0
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  set A : ℝ := (Real.Gamma lam)⁻¹ *
    Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1)))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  rw [gegenbauerEllipseRemainder_def]
  have hsplit_fin :
      (∑ k ∈ Finset.Icc 1 n,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) =
      (∑ k ∈ Finset.Icc 1 m,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
      ∑ k ∈ Finset.Icc (m + 1) n,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))) := by
    have h1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
    have h2 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    have h3 : Finset.Icc (m + 1) n = Finset.Ico (m + 1) (n + 1) := rfl
    rw [h1, h2, h3]
    exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  rw [hsplit_fin, add_assoc]
  have hhead_le :
      (∑ k ∈ Finset.Icc 1 m,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) ≤
      gegenbauerRatioDiff lam n m * ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1) := by
    have hd1_pos : 0 < gegenbauerRatioDiff lam n 1 := by
      rcases eq_or_lt_of_le (hm.trans hmn) with hn1 | hn2
      · subst hn1
        rw [gegenbauerRatioDiff_self, sub_pos, inv_lt_one_iff₀]
        exact Or.inr (by simp [hlam])
      · exact (gegenbauerRatioDiff_strictMono_of_one_lt hlam n (le_refl 1) hn2 le_rfl).1
    have hd_pos : 0 < gegenbauerRatioDiff lam n m := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · exact hd1_pos
      · exact hd1_pos.trans
          (gegenbauerRatioDiff_strictMono_of_one_lt hlam n (le_refl 1) hm2 hmn).2.1
    have hterm_le (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))) ≤
          gegenbauerRatioDiff lam n m * (gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ)))) := by
      rw [Finset.mem_Icc] at hk
      have hgk_pos : 0 < gegenbauerCoeff lam k := gegenbauerCoeff_pos hlam0 k
      have hdk_pos : 0 < gegenbauerRatioDiff lam n k := by
        rcases eq_or_lt_of_le hk.1 with rfl | hk2
        · exact hd1_pos
        · exact hd1_pos.trans
            (gegenbauerRatioDiff_strictMono_of_one_lt hlam n (le_refl 1) hk2 (hk.2.trans hmn)).2.1
      have hdk_le : gegenbauerRatioDiff lam n k ≤ gegenbauerRatioDiff lam n m := by
        rcases eq_or_lt_of_le hk.2 with rfl | hkm
        · exact le_rfl
        · exact (gegenbauerRatioDiff_strictMono_of_one_lt hlam n hk.1 hkm hmn).2.1.le
      rw [abs_of_pos hdk_pos, abs_of_pos hgk_pos, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdk_le hgk_pos.le) (zpow_nonneg hρ0.le _)
    have hsum_range :
        (∑ k ∈ Finset.Icc 1 m, gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ)))) =
          ∑ j ∈ Finset.range m,
            gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkeq : k = k - 1 + 1 := by omega
        conv_lhs => rw [hkeq]
    have hsumm_shift :
        Summable (fun j : ℕ ↦ gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ)))) := by
      have hs := summable_abs_gegenbauerCoeff_rpow (lam := lam) hρ
      have hs1 := (summable_nat_add_iff 1).mpr hs
      refine hs1.congr fun j ↦ ?_
      rw [abs_of_pos (gegenbauerCoeff_pos hlam0 _)]
    calc
      (∑ k ∈ Finset.Icc 1 m,
          |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))))
          ≤ ∑ k ∈ Finset.Icc 1 m,
              gegenbauerRatioDiff lam n m * (gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ)))) :=
            Finset.sum_le_sum hterm_le
      _ = gegenbauerRatioDiff lam n m *
            ∑ k ∈ Finset.Icc 1 m, gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ))) := by
            rw [Finset.mul_sum]
      _ = gegenbauerRatioDiff lam n m *
            ∑ j ∈ Finset.range m,
              gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
            rw [hsum_range]
      _ ≤ gegenbauerRatioDiff lam n m *
            ∑' j : ℕ, gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left
              (hsumm_shift.sum_le_tsum (Finset.range m)
                (fun j _ ↦ mul_nonneg (gegenbauerCoeff_pos hlam0 _).le (zpow_nonneg hρ0.le _)))
              hd_pos.le
      _ = gegenbauerRatioDiff lam n m * ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1) := by
            rw [tsum_gegenbauerCoeff_rpow_eq hρ]
  have htail_summ_m :
      Summable (fun j : ℕ ↦
        gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ)))) := by
    have hs := summable_abs_gegenbauerCoeff_rpow (lam := lam) hρ
    have hs1 := (summable_nat_add_iff (m + 1)).mpr hs
    refine hs1.congr fun j ↦ ?_
    rw [abs_of_pos (gegenbauerCoeff_pos hlam0 _), show j + (m + 1) = j + m + 1 by omega]
  have htail_comb :
      (∑ k ∈ Finset.Icc (m + 1) n,
          |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
        (∑' k : ℕ, |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) ≤
      ∑' j : ℕ, gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) := by
    have hmid_le :
        (∑ k ∈ Finset.Icc (m + 1) n,
          |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) ≤
        ∑ j ∈ Finset.range (n - m),
          gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) := by
      have hbij :
          (∑ k ∈ Finset.Icc (m + 1) n,
            |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) =
          ∑ j ∈ Finset.range (n - m),
            |gegenbauerRatioDiff lam n (j + m + 1)| * |gegenbauerCoeff lam (j + m + 1)| *
              ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) := by
        rw [Finset.range_eq_Ico]
        refine Finset.sum_bij (fun k _ ↦ k - (m + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨j + m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          have hkeq : k = k - (m + 1) + m + 1 := by omega
          conv_lhs => rw [hkeq]
      rw [hbij]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hdk := gegenbauerRatioDiff_strictMono_of_one_lt hlam n (show 1 ≤ m by omega)
        (show m < j + m + 1 by omega) (show j + m + 1 ≤ n by omega)
      have hdk_pos : 0 < gegenbauerRatioDiff lam n (j + m + 1) := hdk.1.trans hdk.2.1
      rw [abs_of_pos hdk_pos, abs_of_pos (gegenbauerCoeff_pos hlam0 _)]
      have hwt_pos : 0 < gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) :=
        mul_pos (gegenbauerCoeff_pos hlam0 _) (zpow_pos hρ0 _)
      nlinarith [hdk.2.2]
    have hsplit_t := htail_summ_m.sum_add_tsum_nat_add (n - m)
    rw [← hsplit_t]
    refine add_le_add hmid_le (le_of_eq ?_)
    refine tsum_congr fun k ↦ ?_
    rw [abs_of_pos (gegenbauerCoeff_pos hlam0 _),
      show k + (n - m) + m + 1 = k + n + 1 by omega]
  have hcoeff_ub (j : ℕ) :
      gegenbauerCoeff lam (j + m + 1) ≤
        A * (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1)) := by
    set k : ℕ := j + m + 1
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hklam1 : 1 ≤ (k : ℝ) + lam := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp [k]; omega)
      linarith
    have hgb := (gegenbauerCoeff_gamma_bounds (by linarith) hlam0.ne' hk1 hklam1).2
    have hklam_pos : 0 < (k : ℝ) + lam := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hklam_pos _), mul_comm (Real.Gamma lam)] at hgb
    have hgb' := (le_div_iff₀ hΓlam).mpr hgb
    have hexp_1p : (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) ≤
        Real.exp (lam + lam / (2 * (k : ℝ))) := by
      have h1 : 1 + lam / (k : ℝ) ≤ Real.exp (lam / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (lam / (k : ℝ))]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ (k : ℝ) + 1 / 2)
      rw [← Real.exp_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
      field_simp [hk_pos.ne']
    have h12_le : 1 / (12 * ((k : ℝ) + lam)) ≤ 1 / (12 * ((m : ℝ) + 1 + lam)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp [k]; omega)
      push_cast at this; linarith
    have h2_le : lam / (2 * (k : ℝ)) ≤ lam / (2 * ((m : ℝ) + 1)) := by
      refine div_le_div_of_nonneg_left hlam0.le (by positivity) ?_
      have : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by dsimp [k]; omega)
      push_cast at this; linarith
    have hprod_exp :
        Real.exp (1 / (12 * ((k : ℝ) + lam))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
            Real.exp (-lam) ≤
          Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1))) := by
      calc
        Real.exp (1 / (12 * ((k : ℝ) + lam))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
            Real.exp (-lam)
            ≤ Real.exp (1 / (12 * ((k : ℝ) + lam))) *
                Real.exp (lam + lam / (2 * (k : ℝ))) * Real.exp (-lam) := by
              gcongr
        _ = Real.exp (1 / (12 * ((k : ℝ) + lam)) + lam / (2 * (k : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1))) :=
              Real.exp_le_exp.mpr (add_le_add h12_le h2_le)
    have hklam_eq : (k : ℝ) + lam = (m : ℝ) + lam + ((j + 1 : ℕ) : ℝ) := by
      dsimp [k]; push_cast; ring
    have hmul_rhs :
        Real.exp (1 / (12 * ((k : ℝ) + lam))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
            Real.exp (-lam) * ((k : ℝ) + lam) ^ (lam - 1) / Real.Gamma lam ≤
          A * (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1)) := by
      rw [div_eq_inv_mul, ← hklam_eq]
      dsimp [A]
      calc
        (Real.Gamma lam)⁻¹ *
            (Real.exp (1 / (12 * ((k : ℝ) + lam))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
              Real.exp (-lam) * ((k : ℝ) + lam) ^ (lam - 1))
            ≤ (Real.Gamma lam)⁻¹ *
                (Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1))) *
                  ((k : ℝ) + lam) ^ (lam - 1)) := by
              gcongr
        _ = _ := by ring
    exact hgb'.trans hmul_rhs
  have hrho_exp (j : ℕ) :
      ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) =
        ρ ^ (-(2 * (m : ℤ))) * Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_intCast,
      show ((-(2 * ((j + m + 1 : ℕ) : ℤ)) : ℤ) : ℝ) =
        ((-(2 * (m : ℤ)) : ℤ) : ℝ) + ((-(2 * ((j + 1 : ℕ) : ℤ)) : ℤ) : ℝ) by
        push_cast; ring,
      Real.rpow_add hρ0, Real.rpow_intCast]
    congr 1
    rw [Real.rpow_def_of_pos hρ0]
    congr 1; push_cast; ring
  have hthresh : lam - 1 ≤ (2 * Real.log ρ) * ((m : ℝ) + lam + 1) := by
    have h2log : 0 < 2 * Real.log ρ := by positivity
    rw [ge_iff_le] at hcond
    have h1 := mul_le_mul_of_nonneg_left hcond h2log.le
    have hring :
        2 * Real.log ρ * ((lam - 1) * (1 / (2 * Real.log ρ) - 1)) =
          (lam - 1) - 2 * Real.log ρ * (lam - 1) := by
      field_simp [h2log.ne']
    linarith
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hsum_int := shifted_rpow_exp_sum_le_integral (p := lam - 1) (α := 2 * Real.log ρ)
    (c := (m : ℝ) + lam) (by linarith) (by positivity) (by linarith) (by linarith) hthresh
  have hint_ub := shifted_rpow_exp_integral_le hρ hlam hm
  have hsumm_base := summable_shifted_rpow_exp (p := lam - 1) (α := 2 * Real.log ρ)
    (c := (m : ℝ) + lam) (by linarith) (by positivity) (by linarith)
  have htail_rhs :
      (∑' j : ℕ, gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ)))) ≤
        A * ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
          (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) := by
    have hpt_j (j : ℕ) :
        gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) ≤
          (A * ρ ^ (-(2 * (m : ℤ)))) *
            (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1) *
              Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ))) := by
      rw [hrho_exp j]
      have h1 := mul_le_mul_of_nonneg_right (hcoeff_ub j) (by
        positivity : 0 ≤ ρ ^ (-(2 * (m : ℤ))) * Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ)))
      linarith [show A * (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1)) *
          (ρ ^ (-(2 * (m : ℤ))) * Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ))) =
        (A * ρ ^ (-(2 * (m : ℤ)))) *
          (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1) *
            Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ))) by ring]
    calc
      (∑' j : ℕ, gegenbauerCoeff lam (j + m + 1) * ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))))
          ≤ ∑' j : ℕ, (A * ρ ^ (-(2 * (m : ℤ)))) *
              (((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1) *
                Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ))) :=
            htail_summ_m.tsum_le_tsum hpt_j (hsumm_base.mul_left _)
      _ = (A * ρ ^ (-(2 * (m : ℤ)))) *
            ∑' j : ℕ, ((m : ℝ) + lam + ((j + 1 : ℕ) : ℝ)) ^ (lam - 1) *
              Real.exp (-(2 * Real.log ρ) * ((j + 1 : ℕ) : ℝ)) := tsum_mul_left
      _ ≤ (A * ρ ^ (-(2 * (m : ℤ)))) *
            (((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
              (((m : ℝ) + lam) ^ (Nat.floor lam)) * ρ ^ (2 : ℤ)) :=
            mul_le_mul_of_nonneg_left (hsum_int.trans hint_ub) (by positivity)
      _ = A * ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
            (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) := by
            have hzpow_eq : ρ ^ (-(2 * (m : ℤ))) * ρ ^ (2 : ℤ) =
                (ρ ^ (2 * ((m : ℤ) - 1)))⁻¹ := by
              rw [← zpow_add₀ hρ0.ne', ← zpow_neg]
              congr 1; ring
            calc
              (A * ρ ^ (-(2 * (m : ℤ)))) *
                  (((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
                    (((m : ℝ) + lam) ^ (Nat.floor lam)) * ρ ^ (2 : ℤ))
                  = A * ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
                      (((m : ℝ) + lam) ^ (Nat.floor lam)) *
                      (ρ ^ (-(2 * (m : ℤ))) * ρ ^ (2 : ℤ)) := by ring
              _ = A * ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
                    (((m : ℝ) + lam) ^ (Nat.floor lam)) * (ρ ^ (2 * ((m : ℤ) - 1)))⁻¹ := by
                  rw [hzpow_eq]
              _ = _ := (div_eq_mul_inv _ _).symm
  exact add_le_add hhead_le (htail_comb.trans htail_rhs)

/-- **Theorem 3.1(ii)** (equation `(3.18)`, `ExpConv-arXiv-Sept2011.tex:569–575`): non-asymptotic
upper bound on
`R_n(ρ, λ)` for `-1/2 < λ < 1` (`λ ≠ 0`), `1 ≤ m ≤ n`, and `n ≥ 3`. -/
theorem gegenbauerEllipseRemainder_le_of_lt_one {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 1) (hne : lam ≠ 0) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hn3 : 3 ≤ n) :
    gegenbauerEllipseRemainder ρ lam n ≤
      |gegenbauerRatioDiff lam n m| * |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1| +
        ρ ^ (-(2 * (m : ℤ))) / (ρ ^ 2 - 1) + 2 * ρ ^ (-(2 * (n : ℤ))) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hanti_g := abs_gegenbauerCoeff_strictAnti_of_lt_one hlam1 hlam2 hne
  have hg_le_one (k : ℕ) : |gegenbauerCoeff lam k| ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · simpa using (hanti_g (Nat.pos_of_ne_zero hk0)).le
  rw [gegenbauerEllipseRemainder_def]
  have hsplit_fin :
      (∑ k ∈ Finset.Icc 1 n,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) =
      (∑ k ∈ Finset.Icc 1 m,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
      ∑ k ∈ Finset.Icc (m + 1) n,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))) := by
    have h1 : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
    have h2 : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
    have h3 : Finset.Icc (m + 1) n = Finset.Ico (m + 1) (n + 1) := rfl
    rw [h1, h2, h3]
    exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
  rw [hsplit_fin, add_assoc]
  have hd_abs_mono {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
      |gegenbauerRatioDiff lam n k| ≤ |gegenbauerRatioDiff lam n m| := by
    rcases eq_or_lt_of_le hkm with rfl | hk_lt
    · exact le_rfl
    · have hkm1 : k ≤ n - 1 := by omega
      have hdk_neg : gegenbauerRatioDiff lam n k < 0 := by
        have h1 := (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne
          (le_refl 1) (by omega : 1 < n - 1) (le_refl (n - 1))).1
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · linarith
        · have h2 := (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne
            (le_refl 1) hk2 hkm1).2
          linarith
      rw [abs_of_neg hdk_neg]
      by_cases hmn1 : m ≤ n - 1
      · have hdm_neg : gegenbauerRatioDiff lam n m < 0 := by
          have h2 := (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne
            (le_refl 1) (by omega : 1 < m) hmn1).2
          have h1 := (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne
            (le_refl 1) (by omega : 1 < m) hmn1).1
          linarith
        rw [abs_of_neg hdm_neg]
        exact (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne hk1 hk_lt hmn1).2.le
      · have hmeq : m = n := by omega
        subst m
        have hle_nm1 : -gegenbauerRatioDiff lam n k ≤ -gegenbauerRatioDiff lam n (n - 1) := by
          rcases eq_or_lt_of_le hkm1 with rfl | hk_lt2
          · exact le_rfl
          · exact (neg_gegenbauerRatioDiff_strictMono_of_lt_one hlam1 hlam2 hne
              hk1 hk_lt2 (le_refl _)).2.le
        have hnm1_le_n : -gegenbauerRatioDiff lam n (n - 1) ≤ |gegenbauerRatioDiff lam n n| := by
          rw [gegenbauerRatioDiff_def, gegenbauerRatioDiff_self,
            show n - (n - 1) = 1 by omega, neg_sub]
          have hgn_pos : 0 < |gegenbauerCoeff lam n| :=
            abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne n)
          have hg1_lt : |gegenbauerCoeff lam 1| < 1 := by simpa using hanti_g zero_lt_one
          have hratio_abs :
              gegenbauerCoeff lam 1 / gegenbauerCoeff lam n =
                |gegenbauerCoeff lam 1| / |gegenbauerCoeff lam n| := by
            rcases lt_or_gt_of_ne hne with hneg | hpos
            · rw [abs_of_neg (gegenbauerCoeff_neg hlam1 hneg le_rfl),
                abs_of_neg (gegenbauerCoeff_neg hlam1 hneg (by omega)), neg_div_neg_eq]
            · rw [abs_of_pos (gegenbauerCoeff_pos hpos 1), abs_of_pos (gegenbauerCoeff_pos hpos n)]
          rw [hratio_abs]
          have h1 : |gegenbauerCoeff lam 1| / |gegenbauerCoeff lam n| - 1 ≤
              (|gegenbauerCoeff lam n|)⁻¹ - 1 := by
            rw [div_eq_mul_inv]
            nlinarith [inv_pos.mpr hgn_pos]
          have h2 : (|gegenbauerCoeff lam n|)⁻¹ - 1 ≤ |1 - (gegenbauerCoeff lam n)⁻¹| := by
            rw [← abs_inv]
            exact (sub_le_sub_right (le_abs_self _) 1).trans (by
              simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub ((gegenbauerCoeff lam n)⁻¹) 1)
          linarith
        exact hle_nm1.trans hnm1_le_n
  have hhead_le :
      (∑ k ∈ Finset.Icc 1 m,
        |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) ≤
      |gegenbauerRatioDiff lam n m| * |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1| := by
    have hsum_range :
        (∑ k ∈ Finset.Icc 1 m, |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) =
          ∑ j ∈ Finset.range m,
            |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
      rw [Finset.range_eq_Ico]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkeq : k = k - 1 + 1 := by omega
        conv_lhs => rw [hkeq]
    have hsumm_abs :
        Summable (fun j : ℕ ↦ |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ)))) :=
      (summable_nat_add_iff 1).mpr (summable_abs_gegenbauerCoeff_rpow (lam := lam) hρ)
    have htsum_abs_eq :
        (∑' j : ℕ, |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ)))) =
          |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1| := by
      rw [← tsum_gegenbauerCoeff_rpow_eq (lam := lam) hρ]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hterm (j : ℕ) :
            |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) =
              -(gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ)))) := by
          rw [abs_of_neg (gegenbauerCoeff_neg hlam1 hneg (by omega))]; ring
        have hnonpos :
            (∑' j : ℕ, gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ)))) ≤ 0 :=
          tsum_nonpos fun j ↦
            mul_nonpos_of_nonpos_of_nonneg (gegenbauerCoeff_neg hlam1 hneg (by omega)).le
              (zpow_nonneg hρ0.le _)
        simp_rw [hterm]
        rw [tsum_neg, abs_of_nonpos hnonpos]
      · have hterm (j : ℕ) :
            |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) =
              gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
          rw [abs_of_pos (gegenbauerCoeff_pos hpos _)]
        have hnonneg :
            0 ≤ ∑' j : ℕ, gegenbauerCoeff lam (j + 1) * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) :=
          tsum_nonneg fun j ↦
            mul_nonneg (gegenbauerCoeff_pos hpos _).le (zpow_nonneg hρ0.le _)
        simp_rw [hterm]
        rw [abs_of_nonneg hnonneg]
    calc
      (∑ k ∈ Finset.Icc 1 m,
          |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))))
          ≤ ∑ k ∈ Finset.Icc 1 m,
              |gegenbauerRatioDiff lam n m| * (|gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hd_abs_mono hk.1 hk.2) (abs_nonneg _))
              (zpow_nonneg hρ0.le _)
      _ = |gegenbauerRatioDiff lam n m| *
            ∑ k ∈ Finset.Icc 1 m, |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ))) := by
            rw [Finset.mul_sum]
      _ = |gegenbauerRatioDiff lam n m| *
            ∑ j ∈ Finset.range m,
              |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) := by
            rw [hsum_range]
      _ ≤ |gegenbauerRatioDiff lam n m| *
            ∑' j : ℕ, |gegenbauerCoeff lam (j + 1)| * ρ ^ (-(2 * ((j + 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left
              (hsumm_abs.sum_le_tsum (Finset.range m) (fun _ _ ↦ by positivity))
              (abs_nonneg _)
      _ = |gegenbauerRatioDiff lam n m| * |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1| := by
            rw [htsum_abs_eq]
  have hgeom_summ : Summable (fun j : ℕ ↦ ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ)))) := by
    have hr_nn : 0 ≤ ρ⁻¹ ^ 2 := by positivity
    have hr_lt : ρ⁻¹ ^ 2 < 1 := by
      have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_nonneg.mpr hρ0.le]
    have hg := ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left ((ρ⁻¹ ^ 2) ^ (m + 1)))
    refine hg.congr fun j ↦ ?_
    rw [← pow_add, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]
    congr 1; push_cast; ring
  have hgeom_tsum :
      (∑' j : ℕ, ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ)))) = ρ ^ (-(2 * (m : ℤ))) / (ρ ^ 2 - 1) := by
    have hr_nn : 0 ≤ ρ⁻¹ ^ 2 := by positivity
    have hr_lt : ρ⁻¹ ^ 2 < 1 := by
      have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_nonneg.mpr hρ0.le]
    have hrew :
        (fun j : ℕ ↦ ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ)))) =
          fun j : ℕ ↦ (ρ⁻¹ ^ 2) ^ (m + 1) * (ρ⁻¹ ^ 2) ^ j := by
      ext j
      rw [← pow_add, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]
      congr 1; push_cast; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt,
      pow_succ, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]
    have hρ2_ne : ρ ^ 2 - 1 ≠ 0 := by nlinarith
    have hρ2_pos : ρ ^ 2 ≠ 0 := by positivity
    field_simp [hρ2_ne, hρ2_pos, hρ0.ne']; push_cast; rfl
  have htail_le :
      (∑' k : ℕ, |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) ≤
        ∑' k : ℕ, ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ))) := by
    have hs1 := (summable_nat_add_iff (n + 1)).mpr
      (summable_abs_gegenbauerCoeff_rpow (lam := lam) hρ)
    have hs2 := (summable_nat_add_iff (n - m)).mpr hgeom_summ
    refine hs1.tsum_le_tsum (fun k ↦ ?_) (hs2.congr fun k ↦ ?_)
    · calc
        |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))
            ≤ 1 * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ))) :=
              mul_le_mul_of_nonneg_right (hg_le_one _) (zpow_nonneg hρ0.le _)
        _ = ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ))) := one_mul _
    · rw [show k + (n - m) + m + 1 = k + n + 1 by omega]
  have hmid_and_tail :
      (∑ k ∈ Finset.Icc (m + 1) n,
          |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
        (∑' k : ℕ, |gegenbauerCoeff lam (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) ≤
      ρ ^ (-(2 * (m : ℤ))) / (ρ ^ 2 - 1) + 2 * ρ ^ (-(2 * (n : ℤ))) := by
    rcases eq_or_lt_of_le hmn with rfl | hmn_lt
    · simp only [Nat.add_one_le_iff, lt_irrefl, not_false_eq_true, Finset.Icc_eq_empty,
        Finset.sum_empty, zero_add]
      rw [← hgeom_tsum]
      nlinarith [htail_le, zpow_nonneg hρ0.le (-(2 * (m : ℤ)))]
    · have hsplit_n :
          (∑ k ∈ Finset.Icc (m + 1) n,
            |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) =
          (∑ k ∈ Finset.Icc (m + 1) (n - 1),
            |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) +
          |gegenbauerRatioDiff lam n n| * |gegenbauerCoeff lam n| * ρ ^ (-(2 * (n : ℤ))) := by
        have h1 : Finset.Icc (m + 1) n = Finset.Ico (m + 1) (n + 1) := rfl
        have h2 : Finset.Icc (m + 1) (n - 1) = Finset.Ico (m + 1) n := by
          change Finset.Ico (m + 1) (n - 1 + 1) = Finset.Ico (m + 1) n
          congr 1; omega
        rw [h1, h2, Finset.sum_Ico_succ_top (by omega)]
      have hmid_bd :
          (∑ k ∈ Finset.Icc (m + 1) (n - 1),
            |gegenbauerRatioDiff lam n k| * |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) ≤
          ∑ k ∈ Finset.Icc (m + 1) (n - 1), ρ ^ (-(2 * (k : ℤ))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [← abs_mul]
        have hlt1 := abs_gegenbauerRatioDiff_mul_coeff_lt_one hlam1 hlam2 hne hn3
          (by omega) hk.2
        calc
          |gegenbauerRatioDiff lam n k * gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))
              ≤ 1 * ρ ^ (-(2 * (k : ℤ))) :=
                mul_le_mul_of_nonneg_right hlt1.le (zpow_nonneg hρ0.le _)
          _ = ρ ^ (-(2 * (k : ℤ))) := one_mul _
      have hn_bd :
          |gegenbauerRatioDiff lam n n| * |gegenbauerCoeff lam n| * ρ ^ (-(2 * (n : ℤ))) ≤
            2 * ρ ^ (-(2 * (n : ℤ))) := by
        rw [← abs_mul, gegenbauerRatioDiff_self, sub_mul, one_mul,
          inv_mul_cancel₀ (gegenbauerCoeff_ne_zero hlam1 hne n)]
        have habs2 : |gegenbauerCoeff lam n - 1| ≤ 2 := by
          have h1 := abs_sub (gegenbauerCoeff lam n) 1
          have h2 := hg_le_one n
          norm_num at h1; linarith
        exact mul_le_mul_of_nonneg_right habs2 (zpow_nonneg hρ0.le _)
      have hsum_geom_le :
          (∑ k ∈ Finset.Icc (m + 1) (n - 1), ρ ^ (-(2 * (k : ℤ)))) +
            (∑' k : ℕ, ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) ≤
          ρ ^ (-(2 * (m : ℤ))) / (ρ ^ 2 - 1) := by
        rw [← hgeom_tsum]
        have hsplit_g := hgeom_summ.sum_add_tsum_nat_add (n - m)
        rw [← hsplit_g]
        have hsub_le :
            (∑ k ∈ Finset.Icc (m + 1) (n - 1), ρ ^ (-(2 * (k : ℤ)))) ≤
              ∑ j ∈ Finset.range (n - m), ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) := by
          have hbij :
              (∑ k ∈ Finset.Icc (m + 1) (n - 1), ρ ^ (-(2 * (k : ℤ)))) =
                ∑ j ∈ Finset.range (n - 1 - m), ρ ^ (-(2 * ((j + m + 1 : ℕ) : ℤ))) := by
            rw [Finset.range_eq_Ico]
            refine Finset.sum_bij (fun k _ ↦ k - (m + 1)) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
            · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro j hj
              rw [Finset.mem_Ico] at hj
              exact ⟨j + m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              rw [Finset.mem_Icc] at hk
              have hkeq : k = k - (m + 1) + m + 1 := by omega
              conv_lhs => rw [hkeq]
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ ↦ zpow_nonneg hρ0.le _)
        have htsum_eq :
            (∑' k : ℕ, ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) =
              ∑' k : ℕ, ρ ^ (-(2 * ((k + (n - m) + m + 1 : ℕ) : ℤ))) :=
          tsum_congr fun k ↦ by rw [show k + (n - m) + m + 1 = k + n + 1 by omega]
        linarith
      linarith
  linarith

end Theorem31

end Papers.arxiv_1109_5509
