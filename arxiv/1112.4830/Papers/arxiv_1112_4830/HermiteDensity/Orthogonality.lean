module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł J. Szabłowski, "Askey--Wilson
   Integral and its Generalizations", arXiv:1112.4830 (v3), https://arxiv.org/abs/1112.4830.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1112_4830.HermiteDensity.KernelAndDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Orthogonality of Continuous $q$-Hermite Polynomials and Uniform Series Moments

Proof of full $L^2$ orthogonality of continuous $q$-Hermite polynomials against $f_h(x \mid q)$
via the Jacobi triple product, together with the dominated-convergence master moment theorem and
coefficient-uniqueness theorem for uniformly convergent continuous $q$-Hermite expansions on
$[-1, 1]$ for `arXiv:1112.4830v3`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1112_4830.integral_contQHermite_qHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_qHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_qHermiteDensity`,
  `Papers.arxiv_1112_4830.integral_contQHermite_mul_qHermiteDensity_tsum`,
  `Papers.arxiv_1112_4830.eq_of_qHermiteDensity_tsum_eq`.

## Source correspondence

Corresponds to Section 1.2 (lines 370--389) and the uniform Rademacher--Menshov
moment-integration principle in Section 2 (lines 512--519) of `main.tex` (`arXiv:1112.4830v3`):

* Continuous $q$-Hermite orthogonality and unit normalization against $f_h(x \mid q)$ (Eq. (1.16),
  lines 370--389): `integral_contQHermite_qHermiteDensity`,
  `integral_contQHermite_mul_qHermiteDensity`, `integral_qHermiteDensity`.
* Term-by-term moment integration and uniqueness for uniformly dominated continuous $q$-Hermite
  series (lines 512--519): `integral_contQHermite_mul_qHermiteDensity_tsum`,
  `eq_of_qHermiteDensity_tsum_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1112_4830

section ContinuousQHermiteDensity

/-! #### Orthogonality of continuous $q$-Hermite polynomials against $f_h(x \mid q)$ -/

private lemma qHermiteDensity_cos_mul_sin {q : ℝ} (hq : |q| < 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ((qHermiteDensity q (Real.cos θ) * Real.sin θ : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq]
    exact Real.sqrt_sq hsin_nn
  have hcos_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  let u : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
  let v : ℂ := Complex.exp (-(2 * (θ : ℂ) * Complex.I))
  have huv_sub : (1 - u) * (1 - v) = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    have hcos_id : u + v = 2 * (Real.cos (2 * θ) : ℂ) := by
      have h1 : u = (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
        dsimp only [u]
        rw [show 2 * (θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have h2 : v = (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
        dsimp only [v]
        rw [show -(2 * (θ : ℂ) * Complex.I) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        ring
      rw [h1, h2]; ring
    have huv_mul : u * v = 1 := by
      dsimp only [u, v]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hcos2 : (Real.cos (2 * θ) : ℂ) = 1 - 2 * (Real.sin θ : ℂ) ^ 2 := by
      have hr : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        rw [Real.cos_two_mul']
        linarith
      rw [hr]
      push_cast
      ring
    calc
      (1 - u) * (1 - v) = 1 - (u + v) + u * v := by ring
      _ = 2 - 2 * (Real.cos (2 * θ) : ℂ) := by rw [hcos_id, huv_mul]; ring
      _ = ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by rw [hcos2]; push_cast; ring
  have hprod_eq :
      ((∏' k : ℕ, lFactor (Real.cos θ) (q ^ (k + 1)) : ℝ) : ℂ) =
        (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * u)) *
          ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * v) := by
    have hpr := hasProd_lFactor_succ hq hcos_abs
    have hp1 := (TauCeti.multipliable_one_sub_pow_mul hqc u).hasProd
    have hp2 := (TauCeti.multipliable_one_sub_pow_mul hqc v).hasProd
    have hp12 :
        HasProd (fun k : ℕ ↦ lFactor (Real.cos θ : ℂ) ((q : ℂ) ^ (k + 1)))
          ((∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * u)) *
            ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * v)) := by
      refine (hp1.mul hp2).congr_fun fun k ↦ ?_
      dsimp only [u, v]
      rw [lFactor_cos_eq θ ((q : ℂ) ^ (k + 1))]
    have hpr_c :
        HasProd (fun k : ℕ ↦ lFactor (Real.cos θ : ℂ) ((q : ℂ) ^ (k + 1)))
          ((∏' k : ℕ, lFactor (Real.cos θ) (q ^ (k + 1)) : ℝ) : ℂ) := by
      unfold HasProd
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
        hpr.multipliable.hasProd).congr fun s ↦ ?_
      simp only [Function.comp_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hmap := map_lFactor Complex.ofRealHom (Real.cos θ) (q ^ (k + 1))
      simpa [Complex.ofReal_pow] using hmap
    exact hpr_c.unique hp12
  have hqinf_map :
      ((TauCeti.qPochhammerInf q q : ℝ) : ℂ) = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) := by
    have hpr := (TauCeti.tendsto_qPochhammer (by rwa [Real.norm_eq_abs] : ‖q‖ < 1) q)
    have hpc := TauCeti.tendsto_qPochhammer hqc (q : ℂ)
    have hpr_c :
        Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (q : ℂ) (q : ℂ) m) Filter.atTop
          (nhds ((TauCeti.qPochhammerInf q q : ℝ) : ℂ)) := by
      refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hpr).congr fun m ↦ ?_
      simpa using TauCeti.map_qPochhammer Complex.ofRealHom q q m
    exact tendsto_nhds_unique hpr_c hpc
  have htp_u : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * u)) = ∏' n : ℕ, (1 - u * (q : ℂ) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [mul_comm]
  have htp_v : (∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * v)) = ∏' n : ℕ, (1 - v * (q : ℂ) ^ (n + 1)) :=
    tprod_congr fun n ↦ by rw [mul_comm]
  rw [qHermiteDensity_def, hsqrt, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, hqinf_map, hprod_eq, htp_u, htp_v,
    TauCeti.qPochhammerInf_def u, TauCeti.qPochhammerInf_def v]
  calc
    2 * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * (Real.sin θ : ℂ) / (Real.pi : ℂ) *
        ((∏' n : ℕ, (1 - u * (q : ℂ) ^ (n + 1))) *
          ∏' n : ℕ, (1 - v * (q : ℂ) ^ (n + 1))) *
        (Real.sin θ : ℂ)
        = (1 / (2 * (Real.pi : ℂ))) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
            ((4 * (Real.sin θ : ℂ) ^ 2) *
              (∏' n : ℕ, (1 - u * (q : ℂ) ^ (n + 1))) *
              ∏' n : ℕ, (1 - v * (q : ℂ) ^ (n + 1))) := by
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
          ring
    _ = (1 / (2 * (Real.pi : ℂ))) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
          ((1 - u) * ∏' n : ℕ, (1 - u * (q : ℂ) ^ (n + 1))) *
          ((1 - v) * ∏' n : ℕ, (1 - v * (q : ℂ) ^ (n + 1))) := by
        have h4 : (4 * (Real.sin θ : ℂ) ^ 2) = (1 - u) * (1 - v) := by
          rw [huv_sub]; push_cast; rfl
        rw [h4]
        ring
    _ = (1 / (2 * (Real.pi : ℂ))) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
          ((1 - u) * ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * u)) *
          ((1 - v) * ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * v)) := by
        rw [← htp_u, ← htp_v]

private lemma hasSum_jacobi_theta_exp {q : ℝ} (hq : |q| < 1) (θ : ℝ) :
    HasSum
      (fun r : ℤ ↦
        (1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
          ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
            Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)))
      (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ)) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let z : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzinv : z⁻¹ = Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := (Complex.exp_neg _).symm
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hqc z⁻¹
  have hjtp := (QCalculus.hasSum_jacobi_triple_product hqc hz).mul_left (1 - z⁻¹)
  have hrhs :
      (1 - z⁻¹) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
          TauCeti.qPochhammerInf ((q : ℂ) / z) (q : ℂ)) =
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
          TauCeti.qPochhammerInf z⁻¹ (q : ℂ) := by
    rw [div_eq_mul_inv, mul_comm (q : ℂ) z⁻¹]
    calc
      (1 - z⁻¹) * (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
          TauCeti.qPochhammerInf (z⁻¹ * (q : ℂ)) (q : ℂ))
          = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
              ((1 - z⁻¹) * TauCeti.qPochhammerInf (z⁻¹ * (q : ℂ)) (q : ℂ)) := by ring
      _ = TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qPochhammerInf z (q : ℂ) *
            TauCeti.qPochhammerInf z⁻¹ (q : ℂ) := by rw [← hshift]
  rw [hrhs, hzinv] at hjtp
  refine hjtp.congr_fun fun r ↦ ?_
  have hexp_r : z ^ r = Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  rw [hexp_r]
  have he_neg : Complex.exp (-2 * (θ : ℂ) * Complex.I) =
      Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := by congr 1; ring
  rw [he_neg]

private lemma intervalIntegral_exp_int_mul_two_pi (N : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I)) =
      if N = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hN
  · subst hN
    simp [two_mul]
  · have hc : (N : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hN) Complex.I_ne_zero
    have hrew :
        (fun θ : ℝ ↦ Complex.exp ((N : ℂ) * (θ : ℂ) * Complex.I)) =
          fun θ : ℝ ↦ Complex.exp (((N : ℂ) * Complex.I) * (θ : ℂ)) := by
      ext θ; ring_nf
    rw [hrew, integral_exp_mul_complex hc]
    have hper :
        Complex.exp ((N : ℂ) * Complex.I * (Real.pi : ℂ)) =
          Complex.exp ((N : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show (N : ℂ) * Complex.I * (Real.pi : ℂ) =
          (N : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) +
            ((N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [hper, sub_self, zero_div]

private lemma sum_neg_one_pow_qBinom_qpow_even_eq_zero (q : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (∑ k ∈ Finset.range (2 * s + 1),
        (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) (2 * s) k *
          (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2)) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzero :
        ∀ k ∈ Finset.range (2 * s + 1),
          ((-1 : ℂ) ^ k * QAnalogue.qBinom ((0 : ℝ) : ℂ) (2 * s) k *
              ((0 : ℝ) : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2)) =
            if k = s then (-1 : ℂ) ^ s else if k = s + 1 then (-1 : ℂ) ^ (s + 1) else 0 := by
      intro k hk
      have hk_le : k ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Complex.ofReal_zero, qBinom_zero_left_of_le hk_le, mul_one]
      by_cases hks : k = s
      · subst hks; simp
      · by_cases hks1 : k = s + 1
        · subst hks1
          simp
        · rw [ite_eq_right (fun h ↦ absurd h hks), ite_eq_right (fun h ↦ absurd h hks1)]
          have hpos : ((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2 ≠ 0 := by
            have h1 : (k : ℤ) - (s : ℤ) ≠ 0 := by omega
            have h2 : (k : ℤ) - (s : ℤ) - 1 ≠ 0 := by omega
            have hge2 : 2 ≤ ((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) := by
              rcases Int.lt_or_gt_of_ne h1 with hlt | hgt
              · nlinarith
              · have : 2 ≤ (k : ℤ) - (s : ℤ) := by omega
                nlinarith
            omega
          rw [zero_zpow _ hpos, mul_zero]
    rw [Finset.sum_congr rfl hzero]
    have hsm : s ∈ Finset.range (2 * s + 1) := Finset.mem_range.mpr (by omega)
    have hs1m : s + 1 ∈ (Finset.range (2 * s + 1)).erase s :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hclean :
        (∑ k ∈ Finset.range (2 * s + 1),
            if k = s then (-1 : ℂ) ^ s else if k = s + 1 then (-1 : ℂ) ^ (s + 1) else 0) =
          (-1 : ℂ) ^ s + (-1 : ℂ) ^ (s + 1) := by
      rw [← Finset.add_sum_erase _ _ hsm]
      have hdiff1 : (if s = s then (-1 : ℂ) ^ s else
          if s = s + 1 then (-1 : ℂ) ^ (s + 1) else 0) = (-1 : ℂ) ^ s := by simp
      rw [hdiff1, Finset.sum_eq_single (s + 1)]
      · simp
      · intro k hk hks1
        have hks : k ≠ s := (Finset.mem_erase.mp hk).1
        rw [ite_eq_right (fun h ↦ absurd h hks), ite_eq_right (fun h ↦ absurd h hks1)]
      · intro hmem
        exact absurd hs1m hmem
    rw [hclean, pow_succ (-1 : ℂ) s]
    ring
  · have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0
    have hexp_eq : ∀ k : ℕ,
        (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) =
          ((s * (s + 1) / 2 + k.choose 2 : ℕ) : ℤ) - (s : ℤ) * (k : ℤ) := by
      intro k
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have hss : 2 * (s * (s + 1) / 2) = s * (s + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self s).two_dvd
      have h2k : ((k : ℤ) * ((k : ℤ) - 1)) = (2 : ℤ) * (k.choose 2 : ℤ) := by
        cases k with
        | zero => simp
        | succ k =>
          have hmul : (k + 1) * k = 2 * (k + 1).choose 2 := by
            simpa [Nat.add_sub_cancel] using hch.symm
          have hcast : (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1)) =
              (2 : ℤ) * (((k + 1).choose 2 : ℕ) : ℤ) := by
            have h1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; ring
            rw [h1]
            exact_mod_cast hmul
          simpa using hcast
      have h2 :
          ((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) =
            2 * (((s * (s + 1) / 2 + k.choose 2 : ℕ) : ℤ) - (s : ℤ) * (k : ℤ)) := by
        have hs2 : 2 * ((s * (s + 1) / 2 : ℕ) : ℤ) = (s : ℤ) * ((s : ℤ) + 1) := by
          exact_mod_cast hss
        push_cast
        nlinarith [h2k, hs2]
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hfactor :
        (∑ k ∈ Finset.range (2 * s + 1),
            (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) (2 * s) k *
              (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2)) =
          (q : ℂ) ^ (s * (s + 1) / 2) *
            ∑ k ∈ Finset.range (2 * s + 1),
              (-1 : ℂ) ^ k * (q : ℂ) ^ (k.choose 2) * QAnalogue.qBinom (q : ℂ) (2 * s) k *
                (((q : ℂ) ^ s)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hexp_eq, zpow_sub₀ hqc, zpow_natCast, show (s : ℤ) * (k : ℤ) = ((s * k : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast, pow_add, div_eq_mul_inv, inv_pow, ← pow_mul]
      ring
    rw [hfactor, ← QCalculus.qPochhammer_eq_sum_qBinom (((q : ℂ) ^ s)⁻¹) (q : ℂ) (2 * s),
      QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hqc (by omega : s < 2 * s), mul_zero]

/-- Orthogonality against $1$: $\int_{-1}^1 h_n(x \mid q) f_h(x \mid q) \, dx = \delta_{n, 0}$ for
$|q| < 1$. -/
theorem integral_contQHermite_qHermiteDensity {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * qHermiteDensity q x) = if n = 0 then 1 else 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  let g : ℝ → ℝ := fun x ↦ contQHermite q x n * qHermiteDensity q x
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) := by
    have hp : Continuous fun x : ℝ ↦ contQHermite q x n := by
      simpa only [contQHermite_def] using (contQHermitePoly q n).continuous
    exact hp.continuousOn.mul (continuousOn_qHermiteDensity hq)
  have hcos_sub :
      (∫ x in (-1 : ℝ)..1, g x) = ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := Real.pi)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := g)
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn ?_
    · simp only [Real.cos_zero, Real.cos_pi, mul_neg,
        intervalIntegral.integral_neg] at hcomp
      rw [intervalIntegral.integral_symm (-1) 1] at hcomp
      exact neg_inj.mp hcomp.symm
    · have him : Real.cos '' Set.uIcc 0 Real.pi ⊆ Set.Icc (-1) 1 := by
        rintro _ ⟨θ, _, rfl⟩
        exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      exact hg_cont.mono him
  let Φ : ℝ → ℂ := fun θ ↦
    ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
      ((1 / (2 * (Real.pi : ℂ))) *
        TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
        TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ))
  have hΦ_even : ∀ θ : ℝ, Φ (-θ) = Φ θ := fun θ ↦ by
    dsimp only [Φ]
    simp only [Real.cos_neg, Complex.ofReal_neg, mul_neg]
    rw [show -(2 * (θ : ℂ)) * Complex.I = -(2 * (θ : ℂ) * Complex.I) by ring, neg_neg]
    ring
  have hΦ_eq_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      ((g (Real.cos θ) * Real.sin θ : ℝ) : ℂ) = Φ θ := by
    intro θ hθ
    dsimp only [g, Φ]
    have hd := qHermiteDensity_cos_mul_sin hq hθ
    rw [mul_assoc, Complex.ofReal_mul, hd]
  have hΦ_cont : Continuous Φ := by
    have hpoly : Continuous fun θ : ℝ ↦ ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) := by
      have hr : Continuous fun θ : ℝ ↦ contQHermite q (Real.cos θ) n := by
        change Continuous fun θ : ℝ ↦ (contQHermitePoly q n).eval (Real.cos θ)
        exact (contQHermitePoly q n).continuous.comp (f := Real.cos) Real.continuous_cos
      exact Complex.continuous_ofReal.comp (f := fun θ ↦ contQHermite q (Real.cos θ) n) hr
    have hinf : Continuous fun a : ℂ ↦ TauCeti.qPochhammerInf a (q : ℂ) :=
      TauCeti.continuous_qPochhammerInf_left hqc
    have hu : Continuous fun θ : ℝ ↦
        TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) :=
      hinf.comp (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hv : Continuous fun θ : ℝ ↦
        TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ) :=
      hinf.comp (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg))
    have hprod : Continuous fun θ : ℝ ↦
        ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
          ((1 / (2 * (Real.pi : ℂ))) * TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
            TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
            TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ)) :=
      hpoly.mul (((continuous_const.mul hu).mul hv))
    exact hprod
  have hhalf :
      (∫ θ in (-Real.pi)..Real.pi, Φ θ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, Φ θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hΦ_cont.intervalIntegrable _ _) (hΦ_cont.intervalIntegrable _ _)]
    have hleft : (∫ θ in (-Real.pi)..0, Φ θ) = ∫ θ in (0 : ℝ)..Real.pi, Φ θ := by
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) Φ
      simp only [neg_zero] at hneg
      rw [← hneg]
      exact intervalIntegral.integral_congr fun θ _ ↦ hΦ_even θ
    rw [hleft, two_mul]
  have hc_real :
      ((∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ : ℝ) : ℂ) =
        ∫ θ in (0 : ℝ)..Real.pi, Φ θ := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact hΦ_eq_pos θ hθ
  have hpi_int :
      ((∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) = (1 / 2 : ℂ) * ∫ θ in (-Real.pi)..Real.pi, Φ θ := by
    rw [hcos_sub, hc_real, hhalf]
    ring
  let F : ℤ → ℝ → ℂ := fun r θ ↦
    (1 / (2 * (Real.pi : ℂ))) * ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
      ((1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
        ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
          Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)))
  let M : ℤ → ℝ := fun r ↦
    (1 / (2 * Real.pi)) * rogersSzego q 1 n * 2 * ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
      (1 : ℂ) ^ r‖
  have hM_sum : Summable M := by
    refine (QCalculus.summable_norm_jacobi_triple_product hqc one_ne_zero).mul_left
      ((1 / (2 * Real.pi)) * rogersSzego q 1 n * 2)
  have hF_meas : ∀ r : ℤ, MeasureTheory.AEStronglyMeasurable (F r) (MeasureTheory.volume.restrict
      (Set.uIoc (-Real.pi) Real.pi)) := by
    intro r
    have hcont : Continuous (F r) := by
      have hp : Continuous fun θ : ℝ ↦ ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) := by
        have hr : Continuous fun θ : ℝ ↦ contQHermite q (Real.cos θ) n := by
          change Continuous fun θ : ℝ ↦ (contQHermitePoly q n).eval (Real.cos θ)
          exact (contQHermitePoly q n).continuous.comp (f := Real.cos) Real.continuous_cos
        exact Complex.continuous_ofReal.comp (f := fun θ ↦ contQHermite q (Real.cos θ) n) hr
      have he1 : Continuous fun θ : ℝ ↦ 1 - Complex.exp (-2 * (θ : ℂ) * Complex.I) :=
        continuous_const.sub (Complex.continuous_exp.comp
          (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      have he2 : Continuous fun θ : ℝ ↦ Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have hprod : Continuous fun θ : ℝ ↦
          (1 / (2 * (Real.pi : ℂ))) * ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
            ((1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
              ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I))) :=
        (continuous_const.mul hp).mul (he1.mul (continuous_const.mul he2))
      exact hprod
    exact hcont.aestronglyMeasurable
  have hF_bd : ∀ r : ℤ, ∀ᵐ θ ∂MeasureTheory.volume,
      θ ∈ Set.uIoc (-Real.pi) Real.pi → ‖F r θ‖ ≤ M r := by
    intro r
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    dsimp only [F, M]
    have hnorm_h : ‖((contQHermite q (Real.cos θ) n : ℝ) : ℂ)‖ ≤ rogersSzego q 1 n := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_contQHermite_le_rogersSzego_one hq (Real.abs_cos_le_one θ) n
    have hnorm_1e : ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have he : ‖Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ = 1 := by
        rw [show -2 * (θ : ℂ) * Complex.I = ((-2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-2 * θ)
      rw [norm_one, he]; norm_num
    have hnorm_pi : ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    have hnorm_e : ‖Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      rw [show 2 * ((r : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          ((2 * (r : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_pi, hnorm_e, mul_one]
    have hMr :
        ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) * (1 : ℂ) ^ r‖ =
          ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2)‖ := by
      rw [one_zpow, mul_one]
    rw [hMr]
    have hnonneg2 : 0 ≤ ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ := norm_nonneg _
    have hpi_nn : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    have hrs_nn : 0 ≤ rogersSzego q 1 n := le_trans (norm_nonneg _) hnorm_h
    have h12 :
        1 / (2 * Real.pi) * ‖((contQHermite q (Real.cos θ) n : ℝ) : ℂ)‖ *
            ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ ≤
          1 / (2 * Real.pi) * rogersSzego q 1 n * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm_h hpi_nn) hnorm_1e hnonneg2
        (mul_nonneg hpi_nn hrs_nn)
    calc
      1 / (2 * Real.pi) * ‖((contQHermite q (Real.cos θ) n : ℝ) : ℂ)‖ *
          (‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ *
            ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2)‖)
          = 1 / (2 * Real.pi) * ‖((contQHermite q (Real.cos θ) n : ℝ) : ℂ)‖ *
              ‖1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)‖ *
              ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2)‖ := by ring
      _ ≤ 1 / (2 * Real.pi) * rogersSzego q 1 n * 2 *
            ‖(-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2)‖ :=
          mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
  have hF_hasSum :
      ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (-Real.pi) Real.pi →
        HasSum (fun r : ℤ ↦ F r θ) (Φ θ) := by
    refine Filter.Eventually.of_forall fun θ _ ↦ ?_
    have hs := (hasSum_jacobi_theta_exp hq θ).mul_left
      ((1 / (2 * (Real.pi : ℂ))) * ((contQHermite q (Real.cos θ) n : ℝ) : ℂ))
    have hs' :
        HasSum (fun r : ℤ ↦ F r θ)
          (1 / (2 * (Real.pi : ℂ)) * ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
            (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
              TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
              TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ))) :=
      hs.congr_fun fun r ↦ by dsimp only [F]
    have hΦ_rew :
        1 / (2 * (Real.pi : ℂ)) * ((contQHermite q (Real.cos θ) n : ℝ) : ℂ) *
            (TauCeti.qPochhammerInf (q : ℂ) (q : ℂ) *
              TauCeti.qPochhammerInf (Complex.exp (2 * (θ : ℂ) * Complex.I)) (q : ℂ) *
              TauCeti.qPochhammerInf (Complex.exp (-(2 * (θ : ℂ) * Complex.I))) (q : ℂ)) =
          Φ θ := by
      dsimp only [Φ]
      ring
    rwa [hΦ_rew] at hs'
  have hM_int : IntervalIntegrable (fun _ : ℝ ↦ ∑' r : ℤ, M r) MeasureTheory.volume
      (-Real.pi) Real.pi :=
    intervalIntegrable_const
  have hint_sum :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun r _ ↦ M r) hF_meas hF_bd
      (Filter.Eventually.of_forall fun _ _ ↦ hM_sum) hM_int hF_hasSum
  have hswap :
      (∫ θ in (-Real.pi)..Real.pi, Φ θ) =
        ∑' r : ℤ, ∫ θ in (-Real.pi)..Real.pi, F r θ :=
    hint_sum.tsum_eq.symm
  have hF_eval : ∀ r : ℤ,
      (∫ θ in (-Real.pi)..Real.pi, F r θ) =
        (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
          ∑ k ∈ Finset.range (n + 1),
            QAnalogue.qBinom (q : ℂ) n k *
              ((if (n : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                (if (n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else 0)) := by
    intro r
    have hrew :
        (fun θ : ℝ ↦ F r θ) =
          fun θ : ℝ ↦
            ∑ k ∈ Finset.range (n + 1),
              ((1 / (2 * (Real.pi : ℂ))) * (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                  QAnalogue.qBinom (q : ℂ) n k) *
                (Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) -
                  Complex.exp
                    ((((n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      ext θ
      dsimp only [F]
      have hch := contQHermite_cos_eq q θ n
      rw [hch, rogersSzego_def, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he1 :
          Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
              (Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ k *
                Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)) =
            Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have he2 :
          Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
              (Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ k *
                (Complex.exp (-2 * (θ : ℂ) * Complex.I) *
                  Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I))) =
            Complex.exp
              ((((n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hfactor :
          1 / (2 * (Real.pi : ℂ)) *
              (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
                (QAnalogue.qBinom (q : ℂ) n k * Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ k)) *
              ((1 - Complex.exp (-2 * (θ : ℂ) * Complex.I)) *
                ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                  Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I))) =
            (1 / (2 * (Real.pi : ℂ)) * (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                QAnalogue.qBinom (q : ℂ) n k) *
              (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
                  (Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ k *
                    Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)) -
                Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
                  (Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ k *
                    (Complex.exp (-2 * (θ : ℂ) * Complex.I) *
                      Complex.exp (2 * (r : ℤ) * (θ : ℂ) * Complex.I)))) := by ring
      rw [hfactor, he1, he2]
    rw [hrew, intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
      have hterm : ∀ k ∈ Finset.range (n + 1),
          (1 / (2 * (Real.pi : ℂ)) * (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
              QAnalogue.qBinom (q : ℂ) n k) *
            ∫ θ in (-Real.pi)..Real.pi,
              (Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) -
                Complex.exp
                  ((((n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
            (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
              (QAnalogue.qBinom (q : ℂ) n k *
                ((if (n : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                  (if (n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else 0))) := by
        intro k _
        have hi1 : Continuous fun θ : ℝ ↦
            Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        have hi2 : Continuous fun θ : ℝ ↦
            Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        rw [intervalIntegral.integral_sub (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _),
          intervalIntegral_exp_int_mul_two_pi, intervalIntegral_exp_int_mul_two_pi]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        split_ifs <;> field_simp [hpi_ne] <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    · intro k _
      have hi1 : Continuous fun θ : ℝ ↦
          Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have hi2 : Continuous fun θ : ℝ ↦
          Complex.exp ((((n : ℤ) - 2 * (k : ℤ) + 2 * r - 2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact (continuous_const.mul (hi1.sub hi2)).intervalIntegrable _ _
  rw [hswap] at hpi_int
  simp_rw [hF_eval] at hpi_int
  have hfinal_c : ((∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) = if n = 0 then (1 : ℂ) else 0 := by
    rcases Nat.even_or_odd n with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← two_mul] at hs
      subst hs
      rcases eq_or_ne s 0 with rfl | hs0
      · simp only [mul_zero, ↓reduceIte]
        have hts0 :
            (∑' r : ℤ, (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                ∑ k ∈ Finset.range (1 : ℕ), QAnalogue.qBinom (q : ℂ) 0 k *
                  ((if (0 : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                    (if (0 : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else 0))) =
              2 := by
          have hsupp : ∀ r : ℤ, r ∉ ({(0 : ℤ), 1} : Finset ℤ) →
              ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                ∑ k ∈ Finset.range 1, QAnalogue.qBinom (q : ℂ) 0 k *
                  ((if (0 : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                    (if (0 : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else 0))) = 0 := by
            intro r hr
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
              QAnalogue.qBinom_zero_right, mul_zero, sub_zero, zero_add, one_mul]
            rw [ite_eq_right (fun h ↦ absurd h (by omega)),
              ite_eq_right (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
          rw [tsum_eq_sum hsupp, Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)]
          norm_num
        rw [hpi_int]
        simp only [Nat.cast_zero, mul_zero]
        rw [hts0]
        norm_num
      · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        rw [ite_eq_right (fun h ↦ absurd h (by omega))]
        have hsum_split :
            (∑' r : ℤ, (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                ∑ k ∈ Finset.range (2 * s + 1), QAnalogue.qBinom (q : ℂ) (2 * s) k *
                  ((if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                    (if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else 0))) =
              ∑ k ∈ Finset.range (2 * s + 1),
                ((-1 : ℂ) ^ ((k : ℤ) - (s : ℤ)) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k -
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ) + 1) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ) + 1) * ((k : ℤ) - (s : ℤ)) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k) := by
          have hfin :
              ∀ r : ℤ, r ∉ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) →
                ((-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                  ∑ k ∈ Finset.range (2 * s + 1), QAnalogue.qBinom (q : ℂ) (2 * s) k *
                    ((if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                      (if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else
                        0))) = 0 := by
            intro r hr
            rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
            have hzero :
                ∀ k ∈ Finset.range (2 * s + 1),
                  QAnalogue.qBinom (q : ℂ) (2 * s) k *
                    ((if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                      (if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else
                        0)) = 0 := by
              intro k hk
              have hk' : k ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
              rcases hr with hlt | hgt
              · rw [ite_eq_right (fun h ↦ absurd h (by omega)),
                  ite_eq_right (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
              · rw [ite_eq_right (fun h ↦ absurd h (by omega)),
                  ite_eq_right (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
            rw [Finset.sum_eq_zero hzero, mul_zero]
          rw [tsum_eq_sum hfin]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
          have h1mem : (k : ℤ) - (s : ℤ) ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h2mem : (k : ℤ) - (s : ℤ) + 1 ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsplit_k :
              (∑ r ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1),
                  (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                    (QAnalogue.qBinom (q : ℂ) (2 * s) k *
                      ((if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                        (if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else
                          0)))) =
                (∑ r ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1),
                    if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then
                      (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                        QAnalogue.qBinom (q : ℂ) (2 * s) k
                    else 0) -
                  (∑ r ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1),
                    if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then
                      (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
                        QAnalogue.qBinom (q : ℂ) (2 * s) k
                    else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs <;> ring
          have hs1 :
              (∑ r ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1),
                  if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then
                    (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) * QAnalogue.qBinom (q : ℂ) (2 * s) k
                  else 0) =
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ)) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k := by
            rw [Finset.sum_eq_single ((k : ℤ) - (s : ℤ))]
            · have hz : ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * ((k : ℤ) - (s : ℤ)) = 0 := by omega
              rw [hz]
              simp only [↓reduceIte]
            · intro r _ hr; exact ite_eq_right (fun h ↦ absurd h (by omega))
            · intro hmem; exact absurd h1mem hmem
          have hs2 :
              (∑ r ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1),
                  if ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then
                    (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) * QAnalogue.qBinom (q : ℂ) (2 * s) k
                  else 0) =
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ) + 1) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ) + 1) * ((k : ℤ) - (s : ℤ)) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k := by
            rw [Finset.sum_eq_single ((k : ℤ) - (s : ℤ) + 1)]
            · have hz :
                  ((2 * s : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * ((k : ℤ) - (s : ℤ) + 1) - 2 = 0 := by
                omega
              have hsub : (k : ℤ) - (s : ℤ) + 1 - 1 = (k : ℤ) - (s : ℤ) := by ring
              rw [hz, hsub]
              simp only [↓reduceIte]
            · intro r _ hr; exact ite_eq_right (fun h ↦ absurd h (by omega))
            · intro hmem; exact absurd h2mem hmem
          rw [hsplit_k, hs1, hs2]
        rw [hpi_int, hsum_split, Finset.sum_sub_distrib]
        have hpart1 :
            (∑ k ∈ Finset.range (2 * s + 1),
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ)) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k) = 0 := by
          have hs_sign : ∀ k : ℕ,
              (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ)) = (-1 : ℂ) ^ (-s : ℤ) * (-1 : ℂ) ^ k := fun k ↦ by
            rw [sub_eq_add_neg, add_comm, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
          calc
            (∑ k ∈ Finset.range (2 * s + 1),
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ)) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k)
                = (-1 : ℂ) ^ (-s : ℤ) *
                    ∑ k ∈ Finset.range (2 * s + 1),
                      (-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) (2 * s) k *
                        (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [hs_sign]; ring
            _ = 0 := by rw [sum_neg_one_pow_qBinom_qpow_even_eq_zero q hs1, mul_zero]
        have hpart2 :
            (∑ k ∈ Finset.range (2 * s + 1),
                (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ) + 1) *
                  (q : ℂ) ^ (((k : ℤ) - (s : ℤ) + 1) * ((k : ℤ) - (s : ℤ)) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) k) = 0 := by
          have href :
              (∑ k ∈ Finset.range (2 * s + 1),
                  (-1 : ℂ) ^ ((k : ℤ) - (s : ℤ) + 1) *
                    (q : ℂ) ^ (((k : ℤ) - (s : ℤ) + 1) * ((k : ℤ) - (s : ℤ)) / 2) *
                    QAnalogue.qBinom (q : ℂ) (2 * s) k) =
                ∑ k ∈ Finset.range (2 * s + 1),
                  (-1 : ℂ) ^ (((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) *
                    (q : ℂ) ^ ((((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) *
                        (((2 * s - k : ℕ) : ℤ) - (s : ℤ)) / 2) *
                    QAnalogue.qBinom (q : ℂ) (2 * s) (2 * s - k) := by
            rw [← Finset.sum_range_reflect _ (2 * s + 1)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            rw [show 2 * s + 1 - 1 - k = 2 * s - k by omega]
          rw [href]
          have hsign2 : ∀ k ∈ Finset.range (2 * s + 1),
              (-1 : ℂ) ^ (((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) *
                  (q : ℂ) ^ ((((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) *
                      (((2 * s - k : ℕ) : ℤ) - (s : ℤ)) / 2) *
                  QAnalogue.qBinom (q : ℂ) (2 * s) (2 * s - k) =
                (-1 : ℂ) ^ ((s : ℤ) + 1) *
                  ((-1 : ℂ) ^ k * QAnalogue.qBinom (q : ℂ) (2 * s) k *
                    (q : ℂ) ^ (((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) / 2)) := by
            intro k hk
            have hk' : k ≤ 2 * s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
            rw [QAnalogue.qBinom_sub_self (q : ℂ) hk']
            have hexp_s :
                (((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) * (((2 * s - k : ℕ) : ℤ) - (s : ℤ)) =
                  ((k : ℤ) - (s : ℤ)) * ((k : ℤ) - (s : ℤ) - 1) := by
              have hcast : ((2 * s - k : ℕ) : ℤ) = 2 * (s : ℤ) - (k : ℤ) := by omega
              rw [hcast]; ring
            have hpow_s :
                (-1 : ℂ) ^ (((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1) =
                  (-1 : ℂ) ^ ((s : ℤ) + 1) * (-1 : ℂ) ^ k := by
              have hcast : ((2 * s - k : ℕ) : ℤ) - (s : ℤ) + 1 =
                  ((s : ℤ) + 1) - (k : ℤ) := by omega
              rw [hcast, sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg,
                zpow_natCast, ← inv_pow, inv_neg, inv_one]
            rw [hexp_s, hpow_s]; ring
          rw [Finset.sum_congr rfl hsign2, ← Finset.mul_sum,
            sum_neg_one_pow_qBinom_qpow_even_eq_zero q hs1, mul_zero]
        rw [hpart1, hpart2, sub_zero, mul_zero]
    · subst hs
      rw [ite_eq_right (fun h ↦ absurd h (by omega))]
      have hzero : ∀ r : ℤ,
          (-1 : ℂ) ^ r * (q : ℂ) ^ (r * (r - 1) / 2) *
            ∑ k ∈ Finset.range (2 * s + 1 + 1), QAnalogue.qBinom (q : ℂ) (2 * s + 1) k *
              ((if ((2 * s + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                (if ((2 * s + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else
                  0)) = 0 := by
        intro r
        have hsum0 :
            (∑ k ∈ Finset.range (2 * s + 1 + 1), QAnalogue.qBinom (q : ℂ) (2 * s + 1) k *
                ((if ((2 * s + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r = 0 then (1 : ℂ) else 0) -
                  (if ((2 * s + 1 : ℕ) : ℤ) - 2 * (k : ℤ) + 2 * r - 2 = 0 then (1 : ℂ) else
                    0))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right (fun h ↦ absurd h (by omega)),
            ite_eq_right (fun h ↦ absurd h (by omega)), sub_self, mul_zero]
        rw [hsum0, mul_zero]
      simp_rw [hzero, tsum_zero, mul_zero] at hpi_int
      exact hpi_int
  have hcast_eq :
      ((∫ x in (-1 : ℝ)..1, g x : ℝ) : ℂ) =
        ((if n = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [hfinal_c]
    split_ifs <;> simp
  exact Complex.ofReal_injective hcast_eq

/-- Full $L^2$ orthogonality of the continuous $q$-Hermite polynomials against $f_h(x \mid q)$:
$\int_{-1}^1 h_n(x \mid q) h_m(x \mid q) f_h(x \mid q) \, dx = (q; q)_n \, \delta_{nm}$ for
$|q| < 1$. -/
theorem integral_contQHermite_mul_qHermiteDensity {q : ℝ} (hq : |q| < 1) (n m : ℕ) :
    (∫ x in (-1 : ℝ)..1, contQHermite q x n * contQHermite q x m * qHermiteDensity q x) =
      if n = m then TauCeti.qPochhammer q q n else 0 := by
  have heq :
      (fun x : ℝ ↦ contQHermite q x n * contQHermite q x m * qHermiteDensity q x) =
        fun x : ℝ ↦
          ∑ k ∈ Finset.range (min n m + 1),
            (QAnalogue.qBinom q m k * QAnalogue.qBinom q n k * TauCeti.qPochhammer q q k) *
              (contQHermite q x (n + m - 2 * k) * qHermiteDensity q x) := by
    ext x
    rw [contQHermite_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_contQHermite_qHermiteDensity hq]
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, min_self]
      rw [Finset.sum_range_succ _ n]
      have h0 :
          (∑ k ∈ Finset.range n,
              QAnalogue.qBinom q n k * QAnalogue.qBinom q n k * TauCeti.qPochhammer q q k *
                (if n + n - 2 * k = 0 then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [ite_eq_right (fun h ↦ absurd h (by omega)), mul_zero]
      rw [h0, zero_add]
      have hz : n + n - 2 * n = 0 := by omega
      simp [hz]
    · rw [ite_eq_right (fun h ↦ absurd h hnm)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ min n m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [ite_eq_right (fun h ↦ absurd h (by omega)), mul_zero]
  · intro k _
    have hp : Continuous fun x : ℝ ↦ contQHermite q x (n + m - 2 * k) := by
      simpa only [contQHermite_def] using (contQHermitePoly q (n + m - 2 * k)).continuous
    have hcont : ContinuousOn
        (fun x : ℝ ↦
          (QAnalogue.qBinom q m k * QAnalogue.qBinom q n k * TauCeti.qPochhammer q q k) *
            (contQHermite q x (n + m - 2 * k) * qHermiteDensity q x))
        (Set.uIcc (-1 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (hp.continuousOn.mul (continuousOn_qHermiteDensity hq))
    exact hcont.intervalIntegrable (μ := MeasureTheory.volume)

/-- Integrability of $f_h(x \mid q)$ on $[-1, 1]$ and normalization
$\int_{-1}^1 f_h(x \mid q) \, dx = 1$ for $|q| < 1$. -/
theorem integral_qHermiteDensity {q : ℝ} (hq : |q| < 1) :
    (∫ x in (-1 : ℝ)..1, qHermiteDensity q x) = 1 := by
  simpa using integral_contQHermite_qHermiteDensity hq 0

/-- Master moment theorem for uniformly convergent continuous $q$-Hermite series on $[-1, 1]$:
if $\sum_{j = 0}^\infty \frac{c_j}{(q; q)_j} h_j(x \mid q)$ is uniformly dominated by a summable
sequence $M_j$ on $[-1, 1]$, then
$\int_{-1}^1 h_n(x \mid q) \left(\sum_{j = 0}^\infty \frac{c_j}{(q; q)_j} h_j(x \mid q)\right)
f_h(x \mid q) \, dx = c_n$. -/
theorem integral_contQHermite_mul_qHermiteDensity_tsum {q : ℝ} (hq : |q| < 1) (c : ℕ → ℝ)
    {M : ℕ → ℝ} (hM : Summable M)
    (hbd : ∀ j : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖c j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤ M j) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        contQHermite q x n *
          (∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
          qHermiteDensity q x) = c n := by
  have hpoch_ne : TauCeti.qPochhammer q q n ≠ 0 :=
    (qPochhammer_self_pos_of_abs_lt_one hq n).ne'
  have hcont_d : ContinuousOn (qHermiteDensity q) (Set.Icc (-1) 1) :=
    continuousOn_qHermiteDensity hq
  have hbdd_d : BddAbove (qHermiteDensity q '' Set.Icc (-1) 1) :=
    (isCompact_Icc.image_of_continuousOn hcont_d).bddAbove
  let D : ℝ := sSup (qHermiteDensity q '' Set.Icc (-1) 1)
  let F : ℕ → ℝ → ℝ := fun j x ↦
    contQHermite q x n * (c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
      qHermiteDensity q x
  let B : ℕ → ℝ → ℝ := fun j _ ↦ M j * (rogersSzego q 1 n * D)
  have hB_sum : Summable fun j : ℕ ↦ M j * (rogersSzego q 1 n * D) := hM.mul_right _
  have hF_meas : ∀ j : ℕ, MeasureTheory.AEStronglyMeasurable (F j)
      (MeasureTheory.volume.restrict (Set.uIoc (-1) 1)) := by
    intro j
    have hpn : Continuous fun x : ℝ ↦ contQHermite q x n := by
      simpa only [contQHermite_def] using (contQHermitePoly q n).continuous
    have hpj : Continuous fun x : ℝ ↦ contQHermite q x j := by
      simpa only [contQHermite_def] using (contQHermitePoly q j).continuous
    have hcont : ContinuousOn (F j) (Set.Icc (-1) 1) :=
      (hpn.continuousOn.mul (continuousOn_const.mul hpj.continuousOn)).mul hcont_d
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_bd : ∀ j : ℕ, ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (-1 : ℝ) 1 → ‖F j x‖ ≤ B j x := by
    intro j
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have hxabs : |x| ≤ 1 := abs_le.mpr hxIcc
    dsimp only [F, B]
    have hd_nn : 0 ≤ qHermiteDensity q x := qHermiteDensity_nonneg hq hxabs
    rw [norm_mul, norm_mul, Real.norm_eq_abs (contQHermite q x n),
      Real.norm_eq_abs (qHermiteDensity q x), abs_of_nonneg hd_nn]
    have hn_le : ‖contQHermite q x n‖ ≤ rogersSzego q 1 n := by
      rw [Real.norm_eq_abs]; exact abs_contQHermite_le_rogersSzego_one hq hxabs n
    have hd_le : qHermiteDensity q x ≤ D := le_csSup hbdd_d ⟨x, hxIcc, rfl⟩
    have hm_le : ‖c j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤ M j := hbd j x hxIcc
    have hrs_nn : 0 ≤ rogersSzego q 1 n := le_trans (norm_nonneg _) hn_le
    have hM_nn : 0 ≤ M j := le_trans (norm_nonneg _) hm_le
    calc
      |contQHermite q x n| * ‖c j / TauCeti.qPochhammer q q j * contQHermite q x j‖ *
          qHermiteDensity q x
          ≤ (rogersSzego q 1 n * M j) * D := by
            refine mul_le_mul ?_ hd_le hd_nn (mul_nonneg hrs_nn hM_nn)
            refine mul_le_mul ?_ hm_le (norm_nonneg _) hrs_nn
            rw [← Real.norm_eq_abs]; exact hn_le
      _ = M j * (rogersSzego q 1 n * D) := by ring
  have hF_hasSum : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.uIoc (-1 : ℝ) 1 →
        HasSum (fun j : ℕ ↦ F j x)
          (contQHermite q x n *
            (∑' j : ℕ, c j / TauCeti.qPochhammer q q j * contQHermite q x j) *
            qHermiteDensity q x) := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have hs_inner :
        Summable fun j : ℕ ↦ c j / TauCeti.qPochhammer q q j * contQHermite q x j :=
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hbd j x hxIcc) hM).of_norm
    have hs := (hs_inner.hasSum.mul_left (contQHermite q x n)).mul_right (qHermiteDensity q x)
    exact hs.congr_fun fun j ↦ rfl
  have hB_int : IntervalIntegrable (fun t : ℝ ↦ ∑' j : ℕ, B j t) MeasureTheory.volume (-1) 1 := by
    have heq :
        (fun t : ℝ ↦ ∑' j : ℕ, B j t) = fun _ : ℝ ↦ ∑' j : ℕ, M j * (rogersSzego q 1 n * D) :=
      rfl
    rw [heq]
    exact intervalIntegrable_const
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bd
    (Filter.Eventually.of_forall fun _ _ ↦ hB_sum) hB_int hF_hasSum
  rw [← hint.tsum_eq]
  have hterm_int : ∀ j : ℕ,
      (∫ x in (-1 : ℝ)..1, F j x) = if j = n then c n else 0 := by
    intro j
    have hrew :
        (fun x : ℝ ↦ F j x) =
          fun x : ℝ ↦
            (c j / TauCeti.qPochhammer q q j) *
              (contQHermite q x n * contQHermite q x j * qHermiteDensity q x) := by
      ext x; dsimp only [F]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_contQHermite_mul_qHermiteDensity hq]
    by_cases hjn : j = n
    · subst hjn
      have hp : TauCeti.qPochhammer q q j ≠ 0 :=
        (qPochhammer_self_pos_of_abs_lt_one hq j).ne'
      simp [div_mul_cancel₀ _ hp]
    · rw [ite_eq_right (fun h ↦ absurd h (Ne.symm hjn)),
        ite_eq_right (fun h ↦ absurd h hjn), mul_zero]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

/-- Coefficient-uniqueness theorem for uniformly convergent continuous $q$-Hermite expansions: if
$\sum_{j = 0}^\infty \frac{a_j}{(q; q)_j} h_j(x \mid q) =
\sum_{j = 0}^\infty \frac{b_j}{(q; q)_j} h_j(x \mid q)$ on $[-1, 1]$ with uniform summable
majorants on $[-1, 1]$, then $a_n = b_n$ for every $n \in \mathbb{N}$. -/
theorem eq_of_qHermiteDensity_tsum_eq {q : ℝ} (hq : |q| < 1) (a b : ℕ → ℝ)
    {Ma Mb : ℕ → ℝ} (hMa : Summable Ma) (hMb : Summable Mb)
    (hbda : ∀ j : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖a j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤ Ma j)
    (hbdb : ∀ j : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖b j / TauCeti.qPochhammer q q j * contQHermite q x j‖ ≤ Mb j)
    (heq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (∑' j : ℕ, a j / TauCeti.qPochhammer q q j * contQHermite q x j) =
        ∑' j : ℕ, b j / TauCeti.qPochhammer q q j * contQHermite q x j) :
    ∀ n : ℕ, a n = b n := by
  intro n
  have ha := integral_contQHermite_mul_qHermiteDensity_tsum hq a hMa hbda n
  have hb := integral_contQHermite_mul_qHermiteDensity_tsum hq b hMb hbdb n
  have hint_eq :
      (∫ x in (-1 : ℝ)..1,
          contQHermite q x n *
            (∑' j : ℕ, a j / TauCeti.qPochhammer q q j * contQHermite q x j) *
            qHermiteDensity q x) =
        ∫ x in (-1 : ℝ)..1,
          contQHermite q x n *
            (∑' j : ℕ, b j / TauCeti.qPochhammer q q j * contQHermite q x j) *
            qHermiteDensity q x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [heq x hx]
  linarith

end ContinuousQHermiteDensity


end Papers.arxiv_1112_4830
