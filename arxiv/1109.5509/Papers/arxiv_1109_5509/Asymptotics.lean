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

public import Papers.arxiv_1109_5509.Defs
public import Papers.arxiv_1109_5509.GegenbauerEllipse

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Stirling Bounds and Gegenbauer Coefficient Asymptotics

Formalizes Section 2.2 Stirling bounds (eq. `(2.11)`), Section 3.2 coefficient asymptotics
and monotonicity (Lemma 3.2, eq. `(3.9)`, and Lemma 3.3, eqs. `(3.10)–(3.13)`), and the binomial
generating series of Gegenbauer coefficients of Xie, Wang, and Zhao (`arXiv:1109.5509`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.stirling_gamma_add_one_bounds`:
  two-sided Stirling bounds for `Γ(x + 1)` on `[1, ∞)` (eq. `(2.11)`).
* `Papers.arxiv_1109_5509.gegenbauerCoeff_gamma_bounds`:
  Lemma 3.2 (`ExpConv-arXiv-Sept2011.tex:481–486`) two-sided asymptotic bounds for `Γ(λ) g_k^λ / (k
  + λ)^{λ - 1}`.
* `Papers.arxiv_1109_5509.gegenbauerRatioDiff_strictMono_of_one_lt`,
  `Papers.arxiv_1109_5509.abs_gegenbauerCoeff_strictAnti_of_lt_one`,
  `Papers.arxiv_1109_5509.neg_gegenbauerRatioDiff_strictMono_of_lt_one`,
  `Papers.arxiv_1109_5509.abs_gegenbauerRatioDiff_mul_coeff_lt_one`:
  Lemma 3.3 (`ExpConv-arXiv-Sept2011.tex:493–513`) monotonicity and product bounds for `g_k^λ` and
  `d_{n,k}^λ`.
* `Papers.arxiv_1109_5509.hasSum_gegenbauerCoeff_zpow`,
  `Papers.arxiv_1109_5509.summable_abs_gegenbauerCoeff_rpow`,
  `Papers.arxiv_1109_5509.tsum_gegenbauerCoeff_rpow_eq`:
  binomial series identities for `∑ g_k^λ w^{-2k} = (1 - w^{-2})^{-λ}`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Section 2.2 (`eq. (2.11)`, `ExpConv-arXiv-Sept2011.tex:311`): `stirling_gamma_add_one_bounds`.
  - Lemma 3.2 (`eq. (3.9)`, `ExpConv-arXiv-Sept2011.tex:481–486`): `gegenbauerCoeff_gamma_bounds`.
  - Lemma 3.3 (`eqs. (3.10)–(3.13)`, `ExpConv-arXiv-Sept2011.tex:493–513`):
    `gegenbauerRatioDiff_strictMono_of_one_lt`,
    `abs_gegenbauerCoeff_strictAnti_of_lt_one`,
    `neg_gegenbauerRatioDiff_strictMono_of_lt_one`,
    `abs_gegenbauerRatioDiff_mul_coeff_lt_one`.

-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section StirlingBounds

private noncomputable def stirlingLogRem (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1)) -
    (1 / 2 * Real.log (2 * Real.pi) + (x + 1 / 2) * Real.log x - x)

private lemma stirlingLogRem_sub_add_one_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        ((1 / (2 * x + 1)) ^ 2) ^ (k + 1))
      (stirlingLogRem x - stirlingLogRem (x + 1)) := by
  let f : ℕ → ℝ := fun k ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) * ((1 / (2 * x + 1)) ^ 2) ^ k
  change HasSum (fun k ↦ f (k + 1)) _
  rw [hasSum_nat_add_iff]
  convert (Real.hasSum_log_one_add_inv hx).mul_left (x + 1 / 2) using 1
  · ext k; dsimp only [f]; rw [← pow_mul, pow_add]
    field_simp [(by positivity : (2 * (k : ℝ) + 1) ≠ 0), (by positivity : (2 * x + 1) ≠ 0)]
  · have hx1 : 0 < x + 1 := by linarith
    have hΓ1 : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx1).ne'
    have hΓ2 : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) :=
      Real.Gamma_add_one hx1.ne'
    have h1 : 1 + x⁻¹ = (x + 1) / x := by field_simp [hx.ne']
    simp only [Finset.range_one, Finset.sum_singleton, stirlingLogRem, hΓ2,
      Real.log_mul hx1.ne' hΓ1, h1, Real.log_div hx1.ne' hx.ne']
    ring

private lemma stirlingLogRem_sdiff_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ stirlingLogRem x - stirlingLogRem (x + 1) ∧
      stirlingLogRem x - stirlingLogRem (x + 1) ≤
        1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have hs := stirlingLogRem_sub_add_one_hasSum hx
  set r : ℝ := (1 / (2 * x + 1)) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt_one : r < 1 := by
    have h1 : 0 < 2 * x + 1 := by linarith
    have h2 : 1 / (2 * x + 1) < 1 := (div_lt_one h1).mpr (by linarith)
    dsimp only [r]; nlinarith [div_nonneg zero_le_one h1.le]
  have hgeo : HasSum (fun k : ℕ ↦ (1 / 3 : ℝ) * (r * r ^ k)) ((1 / 3 : ℝ) * (r / (1 - r))) := by
    have h0 := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left r
    simpa [mul_assoc, div_eq_mul_inv] using h0.mul_left (1 / 3 : ℝ)
  refine ⟨hs.nonneg fun k ↦ by positivity, ?_⟩
  have hle := hasSum_le (fun k ↦ by
    have hk : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hk
    calc
      (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1)
          ≤ (1 / 3 : ℝ) * r ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_nonneg _)
      _ = (1 / 3 : ℝ) * (r * r ^ k) := by rw [pow_succ']) hs hgeo
  refine hle.trans ?_
  have hden1 : 0 < (2 * x + 1) ^ 2 - 1 := by nlinarith
  have hden2 : 0 < 12 * x * (x + 1) := by positivity
  have hrew : (1 / 3 : ℝ) * (r / (1 - r)) = 1 / (3 * ((2 * x + 1) ^ 2 - 1)) := by
    dsimp only [r]; field_simp [(by positivity : 2 * x + 1 ≠ 0), hden1.ne']
  have hrhs : 1 / (12 * x) - 1 / (12 * (x + 1)) = 1 / (12 * x * (x + 1)) := by
    field_simp [hx.ne', (by positivity : x + 1 ≠ 0)]; ring
  rw [hrew, hrhs]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma stirlingLogRem_nat_tendsto_zero :
    Filter.Tendsto (fun m : ℕ ↦ stirlingLogRem ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun m : ℕ ↦
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Real.sqrt Real.pi))
      Filter.atTop (nhds 0) := by
    have h1 := ((Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))).sub_const
      (Real.log (Real.sqrt Real.pi))
    simpa only [Function.comp_apply, sub_self] using h1
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := Nat.cast_pos.mpr (m + 1).factorial_pos
  have h2m_pos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hΓ : Real.Gamma (((m : ℝ) + 1) + 1) = ((m + 1).factorial : ℝ) := by
    rw [show ((m : ℝ) + 1) + 1 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [stirlingLogRem, hΓ, Stirling.stirlingSeq, Real.log_div hfact_pos.ne' (by positivity),
    Real.log_mul (Real.sqrt_ne_zero'.mpr h2m_pos) hexp_pos.ne',
    Real.log_sqrt h2m_pos.le, Real.log_pow, Real.log_div hm1_pos.ne' (Real.exp_ne_zero 1),
    Real.log_exp, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_mul two_ne_zero hm1_pos.ne']
  push_cast; ring

private lemma stirlingMain_diff_tendsto_zero (a b : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      ((a + (n : ℝ) + 1 / 2) * Real.log (a + (n : ℝ)) - (a + (n : ℝ))) -
      ((b + (n : ℝ) + 1 / 2) * Real.log (b + (n : ℝ)) - (b + (n : ℝ))) -
      (a - b) * Real.log (n : ℝ)) Filter.atTop (nhds 0) := by
  have hterm (c : ℝ) :
      Filter.Tendsto (fun n : ℕ ↦
        ((c + (n : ℝ) + 1 / 2) * Real.log (c + (n : ℝ)) - (c + (n : ℝ))) -
        (((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ)) - c * Real.log (n : ℝ))
        Filter.atTop (nhds 0) := by
    have hlog_inv : Filter.Tendsto (fun u : ℝ ↦ u * Real.log (1 + c / u))
        Filter.atTop (nhds c) := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      · have h0 := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
        simp only [Real.log_one, sub_zero, smul_eq_mul, inv_one] at h0
        have hcomp := (h0.const_mul c).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun u : ℝ ↦ c / u) (tendsto_const_nhds.div_atTop tendsto_id)
          ((Filter.eventually_gt_atTop 0).mono fun u hu ↦
            Set.mem_compl_singleton_iff.mpr (div_ne_zero hc0 hu.ne')))
        rw [mul_one] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop 0] with u hu
        simp only [Function.comp_apply, add_comm]
        field_simp [hc0, hu.ne']
    have hlog_0 : Filter.Tendsto (fun u : ℝ ↦ (c + 1 / 2) * Real.log (1 + c / u))
        Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun u : ℝ ↦ 1 + c / u) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp harg).const_mul (c + 1 / 2)
      simpa using h1
    have hsum := (hlog_inv.add hlog_0).sub_const c
    rw [add_zero, sub_self] at hsum
    refine (hsum.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil |c| + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcn_pos : 0 < c + (n : ℝ) := by
      have h1 : |c| ≤ ((n - 1 : ℕ) : ℝ) :=
        (Nat.ceil_le (α := ℝ)).mp (show Nat.ceil |c| ≤ n - 1 by omega)
      have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [neg_abs_le c]
    have hdiv : 1 + c / (n : ℝ) = (c + (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
    simp only [Function.comp_apply]
    rw [hdiv, Real.log_div hcn_pos.ne' hn_pos.ne']
    ring
  have hsub := (hterm a).sub (hterm b)
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  ring

private lemma stirlingLogRem_tendsto_zero {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : ℕ ↦ stirlingLogRem (x + (n : ℝ))) Filter.atTop (nhds 0) := by
  let k : ℕ := Nat.floor x
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx.le
  have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  let t : ℝ := x - (k : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.mpr hk_le
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h2t_pos : 0 < 2 - t := by linarith
  have hconv := Real.convexOn_log_Gamma
  have hrem_shift : ∀ j : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ stirlingLogRem (((k + n + j : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
    intro j
    have h1 := stirlingLogRem_nat_tendsto_zero.comp
      (tendsto_atTop_mono (f := fun n : ℕ ↦ n - 1) (g := fun n : ℕ ↦ Nat.floor x + n + j - 1)
        (fun n ↦ by omega) (Filter.tendsto_sub_atTop_nat 1))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hcast : (((Nat.floor x + n + j - 1 : ℕ) : ℝ) + 1) = ((k + n + j : ℕ) : ℝ) := by
      dsimp only [k]
      have : 1 ≤ n := hn
      exact_mod_cast (show (Nat.floor x + n + j - 1) + 1 = Nat.floor x + n + j by omega)
    simp only [Function.comp_apply, hcast]
  have hub : Filter.Tendsto (fun n : ℕ ↦
      (1 - t) * stirlingLogRem ((k + n : ℕ) : ℝ) +
        t * stirlingLogRem ((k + n + 1 : ℕ) : ℝ) +
        ((1 - t) * ((((k + n : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n : ℕ) : ℝ) -
          ((k + n : ℕ) : ℝ)) +
         t * ((((k + n + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 1 : ℕ) : ℝ) -
          ((k + n + 1 : ℕ) : ℝ)) -
         ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hrem1 := hrem_shift 0
    have hrem2 := hrem_shift 1
    have hd1 := stirlingMain_diff_tendsto_zero (k : ℝ) x
    have hd2 := stirlingMain_diff_tendsto_zero ((k : ℝ) + 1) x
    have hmain : Filter.Tendsto (fun n : ℕ ↦
        (1 - t) * ((((k + n : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n : ℕ) : ℝ) -
          ((k + n : ℕ) : ℝ)) +
        t * ((((k + n + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 1 : ℕ) : ℝ) -
          ((k + n + 1 : ℕ) : ℝ)) -
        ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ))))
        Filter.atTop (nhds 0) := by
      have hcomb := (hd1.const_mul (1 - t)).add (hd2.const_mul t)
      rw [mul_zero, mul_zero, add_zero] at hcomb
      refine hcomb.congr fun n ↦ ?_
      push_cast; dsimp only [t]; ring_nf
    simpa using ((hrem1.const_mul (1 - t)).add (hrem2.const_mul t)).add hmain
  have hlb : Filter.Tendsto (fun n : ℕ ↦
      (2 - t) * stirlingLogRem ((k + n + 1 : ℕ) : ℝ) -
        (1 - t) * stirlingLogRem ((k + n + 2 : ℕ) : ℝ) +
        ((2 - t) *
          ((((k + n + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 1 : ℕ) : ℝ) -
            ((k + n + 1 : ℕ) : ℝ)) -
         (1 - t) *
          ((((k + n + 2 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 2 : ℕ) : ℝ) -
            ((k + n + 2 : ℕ) : ℝ)) -
         ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hrem2 := hrem_shift 1
    have hrem3 := hrem_shift 2
    have hd2 := stirlingMain_diff_tendsto_zero ((k : ℝ) + 1) x
    have hd3 := stirlingMain_diff_tendsto_zero ((k : ℝ) + 2) x
    have hmain : Filter.Tendsto (fun n : ℕ ↦
        (2 - t) *
          ((((k + n + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 1 : ℕ) : ℝ) -
            ((k + n + 1 : ℕ) : ℝ)) -
        (1 - t) *
          ((((k + n + 2 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 2 : ℕ) : ℝ) -
            ((k + n + 2 : ℕ) : ℝ)) -
        ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ))))
        Filter.atTop (nhds 0) := by
      have hcomb := (hd2.const_mul (2 - t)).sub (hd3.const_mul (1 - t))
      rw [mul_zero, mul_zero, sub_zero] at hcomb
      refine hcomb.congr fun n ↦ ?_
      push_cast; dsimp only [t]; ring_nf
    simpa using ((hrem2.const_mul (2 - t)).sub (hrem3.const_mul (1 - t))).add hmain
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have h2t_ne : 2 - (x - (k : ℝ)) ≠ 0 := by dsimp [t] at h2t_pos; linarith
    have hc1 : 1 / (2 - t) + (1 - t) / (2 - t) = 1 := by
      dsimp only [t]; field_simp [h2t_ne]; ring
    have hc2 : (1 / (2 - t)) * (x + (n : ℝ) + 1) +
        ((1 - t) / (2 - t)) * (((k + n + 2 : ℕ) : ℝ) + 1) =
        ((k + n + 1 : ℕ) : ℝ) + 1 := by
      push_cast; dsimp only [t]; field_simp [h2t_ne]; ring
    have hsec := hconv.2 (x := x + (n : ℝ) + 1) (y := ((k + n + 2 : ℕ) : ℝ) + 1)
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by positivity))
      (div_nonneg zero_le_one h2t_pos.le) (div_nonneg h1t0 h2t_pos.le) hc1
    simp only [smul_eq_mul, Function.comp_apply] at hsec
    rw [hc2] at hsec
    have hmul := mul_le_mul_of_nonneg_left hsec h2t_pos.le
    have hsimp1 : (2 - t) * ((1 / (2 - t)) * Real.log (Real.Gamma (x + (n : ℝ) + 1)) +
        ((1 - t) / (2 - t)) * Real.log (Real.Gamma (((k + n + 2 : ℕ) : ℝ) + 1))) =
        Real.log (Real.Gamma (x + (n : ℝ) + 1)) +
          (1 - t) * Real.log (Real.Gamma (((k + n + 2 : ℕ) : ℝ) + 1)) := by
      dsimp only [t]; field_simp [h2t_ne]
    rw [hsimp1] at hmul
    simp only [stirlingLogRem]
    have hlogpi : (2 - t) * (1 / 2 * Real.log (2 * Real.pi)) -
        (1 - t) * (1 / 2 * Real.log (2 * Real.pi)) = 1 / 2 * Real.log (2 * Real.pi) := by ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hc1 : (1 - t) + t = 1 := by ring
    have hc2 : (1 - t) * (((k + n : ℕ) : ℝ) + 1) +
        t * (((k + n + 1 : ℕ) : ℝ) + 1) = x + (n : ℝ) + 1 := by
      push_cast; dsimp only [t]; ring
    have hsec := hconv.2 (x := ((k + n : ℕ) : ℝ) + 1) (y := ((k + n + 1 : ℕ) : ℝ) + 1)
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h1t0 ht0 hc1
    simp only [smul_eq_mul, Function.comp_apply] at hsec
    rw [hc2] at hsec
    simp only [stirlingLogRem]
    have hexp_lhs :
        (1 - t) * (Real.log (Real.Gamma (((k + n : ℕ) : ℝ) + 1)) -
          (1 / 2 * Real.log (2 * Real.pi) + (((k + n : ℕ) : ℝ) + 1 / 2) *
            Real.log ((k + n : ℕ) : ℝ) - ((k + n : ℕ) : ℝ))) +
        t * (Real.log (Real.Gamma (((k + n + 1 : ℕ) : ℝ) + 1)) -
          (1 / 2 * Real.log (2 * Real.pi) + (((k + n + 1 : ℕ) : ℝ) + 1 / 2) *
            Real.log ((k + n + 1 : ℕ) : ℝ) - ((k + n + 1 : ℕ) : ℝ))) +
        ((1 - t) * ((((k + n : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n : ℕ) : ℝ) -
          ((k + n : ℕ) : ℝ)) +
         t * ((((k + n + 1 : ℕ) : ℝ) + 1 / 2) * Real.log ((k + n + 1 : ℕ) : ℝ) -
          ((k + n + 1 : ℕ) : ℝ)) -
         ((x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ)))) =
        (1 - t) * Real.log (Real.Gamma (((k + n : ℕ) : ℝ) + 1)) +
          t * Real.log (Real.Gamma (((k + n + 1 : ℕ) : ℝ) + 1)) -
          (1 / 2 * Real.log (2 * Real.pi) +
            (x + (n : ℝ) + 1 / 2) * Real.log (x + (n : ℝ)) - (x + (n : ℝ))) := by
      ring
    rw [hexp_lhs]
    linarith

private lemma stirlingLogRem_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ stirlingLogRem x ∧ stirlingLogRem x ≤ 1 / (12 * x) := by
  have hstep (n : ℕ) :
      0 ≤ stirlingLogRem (x + (n : ℝ)) - stirlingLogRem (x + ((n + 1 : ℕ) : ℝ)) ∧
      stirlingLogRem (x + (n : ℝ)) - stirlingLogRem (x + ((n + 1 : ℕ) : ℝ)) ≤
        1 / (12 * (x + (n : ℝ))) - 1 / (12 * (x + ((n + 1 : ℕ) : ℝ))) := by
    have h := stirlingLogRem_sdiff_bounds (x := x + (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have heq : x + (n : ℝ) + 1 = x + ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [heq] at h
  have hsum (N : ℕ) :
      0 ≤ stirlingLogRem x - stirlingLogRem (x + (N : ℝ)) ∧
      stirlingLogRem x - stirlingLogRem (x + (N : ℝ)) ≤
        1 / (12 * x) - 1 / (12 * (x + (N : ℝ))) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := hstep N
      refine ⟨by linarith [ih.1, hs.1], by linarith [ih.2, hs.2]⟩
  have hlim := stirlingLogRem_tendsto_zero hx
  have hlim_sub : Filter.Tendsto (fun N : ℕ ↦ stirlingLogRem x - stirlingLogRem (x + (N : ℝ)))
      Filter.atTop (nhds (stirlingLogRem x)) := by
    simpa using tendsto_const_nhds.sub hlim
  have hlim_rhs : Filter.Tendsto (fun N : ℕ ↦ 1 / (12 * x) - 1 / (12 * (x + (N : ℝ))))
      Filter.atTop (nhds (1 / (12 * x))) := by
    have hshift : Filter.Tendsto (fun N : ℕ ↦ 12 * (x + (N : ℝ))) Filter.atTop Filter.atTop :=
      (tendsto_atTop_add_const_left Filter.atTop x tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 12)
    have h0 : Filter.Tendsto (fun N : ℕ ↦ 1 / (12 * (x + (N : ℝ)))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hshift
    simpa using tendsto_const_nhds.sub h0
  exact ⟨ge_of_tendsto' hlim_sub fun N ↦ (hsum N).1,
    le_of_tendsto_of_tendsto' hlim_sub hlim_rhs fun N ↦ (hsum N).2⟩

/-- Stirling's two-sided inequalities (eq. `(2.11)`, `ExpConv-arXiv-Sept2011.tex:311`):
`√(2π) x^{x + 1/2} e^{-x} ≤ Γ(x + 1) ≤ √(2π) x^{x + 1/2} e^{-x} e^{1/(12x)}` for `x ≥ 1`. -/
theorem stirling_gamma_add_one_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) ≤ Real.Gamma (x + 1) ∧
      Real.Gamma (x + 1) ≤
        Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) *
          Real.exp (1 / (12 * x)) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hΓ_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨hlow, hhigh⟩ := stirlingLogRem_bounds hx_pos
  have hbase_pos : 0 < Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) := by positivity
  have hlog_base : Real.log (Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x)) =
      1 / 2 * Real.log (2 * Real.pi) + (x + 1 / 2) * Real.log x - x := by
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (Real.sqrt_ne_zero'.mpr h2pi_pos) (Real.rpow_pos_of_pos hx_pos _).ne',
      Real.log_sqrt h2pi_pos.le, Real.log_rpow hx_pos, Real.log_exp]
    ring
  rw [stirlingLogRem, ← hlog_base] at hlow hhigh
  refine ⟨?_, ?_⟩
  · have h1 := Real.exp_le_exp.mpr (sub_nonneg.mp hlow)
    rwa [Real.exp_log hbase_pos, Real.exp_log hΓ_pos] at h1
  · have h1 := Real.exp_le_exp.mpr hhigh
    rw [Real.exp_sub, Real.exp_log hΓ_pos, Real.exp_log hbase_pos, div_le_iff₀ hbase_pos] at h1
    linarith [show Real.exp (1 / (12 * x)) *
        (Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x)) =
      Real.sqrt (2 * Real.pi) * x ^ (x + 1 / 2) * Real.exp (-x) *
        Real.exp (1 / (12 * x)) by ring]

end StirlingBounds

section GegenbauerCoeffAsymptotics

/-- Lemma 3.2 (eq. `(3.9)`, `ExpConv-arXiv-Sept2011.tex:481–486`): for `λ > -1/2`, `λ ≠ 0`, `k ≥ 1`,
and
`k + λ ≥ 1`,
`exp(-1/(12k)) (1 + λ/k)^{k + 1/2} e^{-λ} ≤ Γ(λ) g_k^λ / (k + λ)^{λ - 1}` and
`Γ(λ) g_k^λ / (k + λ)^{λ - 1} ≤ exp(1/(12(k + λ))) (1 + λ/k)^{k + 1/2} e^{-λ}`. -/
theorem gegenbauerCoeff_gamma_bounds {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hklam : 1 ≤ (k : ℝ) + lam) :
    Real.exp (-1 / (12 * (k : ℝ))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
        Real.exp (-lam) ≤
      Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1) ∧
    Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1) ≤
      Real.exp (1 / (12 * ((k : ℝ) + lam))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
        Real.exp (-lam) := by
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk_cast
  have hklam_pos : 0 < (k : ℝ) + lam := zero_lt_one.trans_le hklam
  have hΓlam_ne : Real.Gamma lam ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · intro h0
      have h1 := Real.Gamma_add_one hne
      have hpos1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [h0, mul_zero] at h1; linarith
    · exact (Real.Gamma_pos_of_pos hpos).ne'
  have hkf_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hidentity :
      Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1) =
        (Real.Gamma (((k : ℝ) + lam) + 1) / Real.Gamma ((k : ℝ) + 1)) /
          ((k : ℝ) + lam) ^ lam := by
    rw [gegenbauerCoeff_eq_gamma hlam hne k]
    have hΓ1 : Real.Gamma (((k : ℝ) + lam) + 1) = ((k : ℝ) + lam) * Real.Gamma ((k : ℝ) + lam) :=
      Real.Gamma_add_one hklam_pos.ne'
    have hΓ2 : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := by
      simpa using Real.Gamma_nat_eq_factorial k
    have hrpow : ((k : ℝ) + lam) ^ lam = ((k : ℝ) + lam) ^ (lam - 1) * ((k : ℝ) + lam) := by
      calc
        ((k : ℝ) + lam) ^ lam = ((k : ℝ) + lam) ^ ((lam - 1) + 1) := by congr 1; ring
        _ = ((k : ℝ) + lam) ^ (lam - 1) * ((k : ℝ) + lam) := by
              rw [Real.rpow_add hklam_pos, Real.rpow_one]
    rw [hΓ1, hΓ2, hrpow]
    field_simp [hΓlam_ne, hkf_ne, hklam_pos.ne', (Real.rpow_pos_of_pos hklam_pos _).ne']
  obtain ⟨hst_num_lo, hst_num_hi⟩ := stirling_gamma_add_one_bounds hklam
  obtain ⟨hst_den_lo, hst_den_hi⟩ := stirling_gamma_add_one_bounds hk_cast
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hden_pos : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hbase_ratio :
      (Real.sqrt (2 * Real.pi) * ((k : ℝ) + lam) ^ (((k : ℝ) + lam) + 1 / 2) *
          Real.exp (-((k : ℝ) + lam))) /
        ((Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ))) *
          ((k : ℝ) + lam) ^ lam) =
      (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) * Real.exp (-lam) := by
    have h1_add : 1 + lam / (k : ℝ) = ((k : ℝ) + lam) / (k : ℝ) := by field_simp [hk_pos.ne']
    rw [h1_add, Real.div_rpow hklam_pos.le hk_pos.le]
    have hsplit_rpow : ((k : ℝ) + lam) ^ (((k : ℝ) + lam) + 1 / 2) =
        ((k : ℝ) + lam) ^ ((k : ℝ) + 1 / 2) * ((k : ℝ) + lam) ^ lam := by
      rw [← Real.rpow_add hklam_pos]; congr 1; ring
    have hexp_split : Real.exp (-((k : ℝ) + lam)) = Real.exp (-(k : ℝ)) * Real.exp (-lam) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_rpow, hexp_split]
    field_simp [h2pi_pos.ne', (Real.rpow_pos_of_pos hk_pos _).ne',
      (Real.rpow_pos_of_pos hklam_pos _).ne', Real.exp_ne_zero]
  rw [hidentity]
  refine ⟨?_, ?_⟩
  · have hden_hi_pos : 0 < (Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) *
        Real.exp (-(k : ℝ)) * Real.exp (1 / (12 * (k : ℝ)))) * ((k : ℝ) + lam) ^ lam := by
      positivity
    calc
      Real.exp (-1 / (12 * (k : ℝ))) * (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) *
          Real.exp (-lam)
          = (Real.sqrt (2 * Real.pi) * ((k : ℝ) + lam) ^ (((k : ℝ) + lam) + 1 / 2) *
              Real.exp (-((k : ℝ) + lam))) /
            ((Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ)) *
              Real.exp (1 / (12 * (k : ℝ)))) * ((k : ℝ) + lam) ^ lam) := by
              rw [show -1 / (12 * (k : ℝ)) = -(1 / (12 * (k : ℝ))) by ring, Real.exp_neg,
                mul_assoc (Real.exp (1 / (12 * (k : ℝ))))⁻¹, ← hbase_ratio]
              field_simp [Real.exp_ne_zero, h2pi_pos.ne', (Real.rpow_pos_of_pos hk_pos _).ne',
                (Real.rpow_pos_of_pos hklam_pos _).ne']
      _ ≤ (Real.Gamma (((k : ℝ) + lam) + 1) / Real.Gamma ((k : ℝ) + 1)) /
            ((k : ℝ) + lam) ^ lam := by
            rw [div_div]
            exact div_le_div₀ (by positivity) hst_num_lo
              (mul_pos hden_pos (Real.rpow_pos_of_pos hklam_pos _))
              (mul_le_mul_of_nonneg_right hst_den_hi (Real.rpow_nonneg hklam_pos.le _))
  · calc
      (Real.Gamma (((k : ℝ) + lam) + 1) / Real.Gamma ((k : ℝ) + 1)) /
          ((k : ℝ) + lam) ^ lam
          ≤ (Real.sqrt (2 * Real.pi) * ((k : ℝ) + lam) ^ (((k : ℝ) + lam) + 1 / 2) *
              Real.exp (-((k : ℝ) + lam)) * Real.exp (1 / (12 * ((k : ℝ) + lam)))) /
            ((Real.sqrt (2 * Real.pi) * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ))) *
              ((k : ℝ) + lam) ^ lam) := by
              rw [div_div]
              exact div_le_div₀ (by positivity) hst_num_hi (by positivity)
                (mul_le_mul_of_nonneg_right hst_den_lo (Real.rpow_nonneg hklam_pos.le _))
      _ = Real.exp (1 / (12 * ((k : ℝ) + lam))) *
            (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) * Real.exp (-lam) := by
            rw [mul_div_right_comm, hbase_ratio]; ring

end GegenbauerCoeffAsymptotics

section CoefficientMonotonicity

/-- Strict monotonicity of `g_k^λ` for `λ > 1`. -/
theorem gegenbauerCoeff_strictMono_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    StrictMono (gegenbauerCoeff lam) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hrec := gegenbauerCoeff_succ lam k
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hgk_pos : 0 < gegenbauerCoeff lam k := gegenbauerCoeff_pos (zero_lt_one.trans hlam) k
  have hlt : ((k : ℝ) + 1) * gegenbauerCoeff lam k < ((k : ℝ) + lam) * gegenbauerCoeff lam k :=
    mul_lt_mul_of_pos_right (by linarith) hgk_pos
  rw [← hrec] at hlt
  exact lt_of_mul_lt_mul_left hlt hk_pos.le

/-- Lemma 3.3(i) (eq. `(3.10)`, `ExpConv-arXiv-Sept2011.tex:493–513`): for `λ > 1` and `1 ≤ k₁ < k₂
≤ n`,
`0 < d_{n,k₁}^λ < d_{n,k₂}^λ < 1`. -/
theorem gegenbauerRatioDiff_strictMono_of_one_lt {lam : ℝ} (hlam : 1 < lam) (n : ℕ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂) (hk₂n : k₂ ≤ n) :
    0 < gegenbauerRatioDiff lam n k₁ ∧
      gegenbauerRatioDiff lam n k₁ < gegenbauerRatioDiff lam n k₂ ∧
      gegenbauerRatioDiff lam n k₂ < 1 := by
  have hmono := gegenbauerCoeff_strictMono_of_one_lt hlam
  have hpos : ∀ j, 0 < gegenbauerCoeff lam j := gegenbauerCoeff_pos (zero_lt_one.trans hlam)
  have hgn_pos : 0 < gegenbauerCoeff lam n := hpos n
  rw [gegenbauerRatioDiff_def, gegenbauerRatioDiff_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, div_lt_one hgn_pos]; exact hmono (by omega)
  · rw [sub_lt_sub_iff_left]
    exact div_lt_div_of_pos_right (hmono (by omega)) hgn_pos
  · rw [sub_lt_self_iff]; exact div_pos (hpos (n - k₂)) hgn_pos

/-- Lemma 3.3(ii) first chain (eq. `(3.11)`, `ExpConv-arXiv-Sept2011.tex:493–513`): for `-1/2 < λ <
1` with `λ ≠ 0`,
`|g_k^λ|` is strictly decreasing in `k`. -/
theorem abs_gegenbauerCoeff_strictAnti_of_lt_one {lam : ℝ} (hlam1 : -1 / 2 < lam)
    (hlam2 : lam < 1) (hne : lam ≠ 0) :
    StrictAnti (fun k : ℕ ↦ |gegenbauerCoeff lam k|) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hrec := congrArg abs (gegenbauerCoeff_succ lam k)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)] at hrec
  have hgk_pos : 0 < |gegenbauerCoeff lam k| := abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne k)
  have habs_lt : |(k : ℝ) + lam| < (k : ℝ) + 1 := by
    rw [abs_lt]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt : |(k : ℝ) + lam| * |gegenbauerCoeff lam k| < ((k : ℝ) + 1) * |gegenbauerCoeff lam k| :=
    mul_lt_mul_of_pos_right habs_lt hgk_pos
  rw [← hrec] at hlt
  exact lt_of_mul_lt_mul_left hlt (by positivity)

/-- Lemma 3.3(ii) second chain (eq. `(3.12)`, `ExpConv-arXiv-Sept2011.tex:493–513`): for `-1/2 < λ <
1` with `λ ≠ 0`
and `1 ≤ k₁ < k₂ ≤ n - 1`, `0 < -d_{n,k₁}^λ < -d_{n,k₂}^λ`. -/
theorem neg_gegenbauerRatioDiff_strictMono_of_lt_one {lam : ℝ} (hlam1 : -1 / 2 < lam)
    (hlam2 : lam < 1) (hne : lam ≠ 0) {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ < k₂)
    (hk₂ : k₂ ≤ n - 1) :
    0 < -gegenbauerRatioDiff lam n k₁ ∧
      -gegenbauerRatioDiff lam n k₁ < -gegenbauerRatioDiff lam n k₂ := by
  have hanti := abs_gegenbauerCoeff_strictAnti_of_lt_one hlam1 hlam2 hne
  have hratio_abs : ∀ j : ℕ, 1 ≤ j →
      gegenbauerCoeff lam j / gegenbauerCoeff lam n =
        |gegenbauerCoeff lam j| / |gegenbauerCoeff lam n| := by
    intro j hj
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg (gegenbauerCoeff_neg hlam1 hneg hj),
        abs_of_neg (gegenbauerCoeff_neg hlam1 hneg (by omega)), neg_div_neg_eq]
    · rw [abs_of_pos (gegenbauerCoeff_pos hpos j), abs_of_pos (gegenbauerCoeff_pos hpos n)]
  have hgn_pos : 0 < |gegenbauerCoeff lam n| := abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne n)
  rw [gegenbauerRatioDiff_def, gegenbauerRatioDiff_def, neg_sub, neg_sub,
    hratio_abs (n - k₁) (by omega), hratio_abs (n - k₂) (by omega)]
  refine ⟨?_, ?_⟩
  · rw [sub_pos, one_lt_div hgn_pos]; exact hanti (by omega)
  · rw [sub_lt_sub_iff_right]
    exact div_lt_div_of_pos_right (hanti (by omega)) hgn_pos

/-- Product telescoping identity `|g_{r+m}^λ| = |g_r^λ| ∏_{j < m} ((r + j + λ)/(r + j + 1))`
for `-1/2 < λ` and `1 ≤ r`. -/
theorem abs_gegenbauerCoeff_add_eq_prod {lam : ℝ} (hlam : -1 / 2 < lam) {r : ℕ} (hr : 1 ≤ r)
    (m : ℕ) :
    |gegenbauerCoeff lam (r + m)| =
      |gegenbauerCoeff lam r| *
        ∏ j ∈ Finset.range m, (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have hrec := congrArg abs (gegenbauerCoeff_succ lam (r + m))
    rw [abs_mul, abs_mul] at hrec
    have h1 : (0 : ℝ) < ((r + m : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((r + m : ℕ) : ℝ) + lam := by
      have : (1 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.one_le_cast.mpr hr
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [abs_of_pos h1, abs_of_pos h2] at hrec
    rw [show r + (m + 1) = (r + m) + 1 by omega, ← mul_div_assoc]
    exact eq_div_of_mul_eq h1.ne' ((mul_comm _ _).trans (hrec.trans (mul_comm _ _)))

/-- Lemma 3.3(ii) third inequality (eq. `(3.13)`, `ExpConv-arXiv-Sept2011.tex:493–513`): for `-1/2 <
λ < 1` with
`λ ≠ 0`, `n ≥ 3`, and `1 ≤ k ≤ n - 1`, `|d_{n,k}^λ g_k^λ| < 1`. -/
theorem abs_gegenbauerRatioDiff_mul_coeff_lt_one {lam : ℝ} (hlam1 : -1 / 2 < lam)
    (hlam2 : lam < 1) (hne : lam ≠ 0) {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    |gegenbauerRatioDiff lam n k * gegenbauerCoeff lam k| < 1 := by
  have hanti := abs_gegenbauerCoeff_strictAnti_of_lt_one hlam1 hlam2 hne
  have hgk_pos : 0 < |gegenbauerCoeff lam k| := abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne k)
  have hgn_pos : 0 < |gegenbauerCoeff lam n| := abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne n)
  have hratio_abs :
      gegenbauerCoeff lam (n - k) / gegenbauerCoeff lam n =
        |gegenbauerCoeff lam (n - k)| / |gegenbauerCoeff lam n| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg (gegenbauerCoeff_neg hlam1 hneg (by omega)),
        abs_of_neg (gegenbauerCoeff_neg hlam1 hneg (by omega)), neg_div_neg_eq]
    · rw [abs_of_pos (gegenbauerCoeff_pos hpos (n - k)), abs_of_pos (gegenbauerCoeff_pos hpos n)]
  have hd_neg : gegenbauerRatioDiff lam n k < 0 := by
    rw [gegenbauerRatioDiff_def, hratio_abs, sub_neg, one_lt_div hgn_pos]
    exact hanti (by omega)
  rw [abs_mul, abs_of_neg hd_neg, gegenbauerRatioDiff_def, neg_sub, hratio_abs]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [gegenbauerCoeff_one]
    have hgn_prod := abs_gegenbauerCoeff_add_eq_prod hlam1 (r := n - 1) (by omega) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.prod_range_one] at hgn_prod
    have hden_pos : 0 < (((n - 1 : ℕ) : ℝ) + lam) := by
      have : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      linarith
    have hnum_pos : 0 < (((n - 1 : ℕ) : ℝ) + 1) := by positivity
    have hgnm1_pos : 0 < |gegenbauerCoeff lam (n - 1)| :=
      abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne (n - 1))
    rw [hgn_prod, div_mul_cancel_left₀ hgnm1_pos.ne', inv_div, sub_mul, one_mul,
      div_mul_eq_mul_div, sub_lt_iff_lt_add]
    simp only [Nat.add_zero]
    rw [div_lt_iff₀ hden_pos]
    have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hnm1_cast]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg hneg]; nlinarith
    · rw [abs_of_pos hpos]; nlinarith
  · have hlt_full :
        (|gegenbauerCoeff lam (n - k)| / |gegenbauerCoeff lam n| - 1) * |gegenbauerCoeff lam k| <
          (|gegenbauerCoeff lam (n - k)| / |gegenbauerCoeff lam n|) * |gegenbauerCoeff lam k| :=
      mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) hgk_pos
    refine hlt_full.trans_le ?_
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk2
    set r : ℕ := n - (2 + s)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hgn_prod := abs_gegenbauerCoeff_add_eq_prod hlam1 hr1 (s + 2)
    rw [show r + (s + 2) = n by dsimp only [r]; omega] at hgn_prod
    have hgk_prod := abs_gegenbauerCoeff_add_eq_prod hlam1 (le_refl 1) (s + 1)
    rw [show 1 + (s + 1) = 2 + s by omega] at hgk_prod
    have hgnk_pos : 0 < |gegenbauerCoeff lam r| :=
      abs_pos.mpr (gegenbauerCoeff_ne_zero hlam1 hne r)
    rw [hgn_prod, hgk_prod]
    simp only [gegenbauerCoeff_one]
    have hprod_le :
        (∏ j ∈ Finset.range (s + 1),
          (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) ≤
        ∏ j ∈ Finset.range (s + 1),
          (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1) := by
      have hterm_nn (j : ℕ) : 0 ≤ (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1) := by
        have hj1 : (1 : ℝ) ≤ ((1 + j : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        exact div_nonneg (by linarith) (by positivity)
      have hterm_le (j : ℕ) :
          (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1) ≤
            (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1) := by
        have hj1 : (1 : ℝ) ≤ ((1 + j : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hjr : ((1 + j : ℕ) : ℝ) ≤ ((r + j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hd1 : 0 < ((1 + j : ℕ) : ℝ) + 1 := by positivity
        have hd2 : 0 < ((r + j : ℕ) : ℝ) + 1 := by positivity
        have hid : ∀ u : ℝ, u + 1 ≠ 0 → (u + lam) / (u + 1) = 1 - (1 - lam) / (u + 1) :=
          fun u hu ↦ by field_simp [hu]; ring
        rw [hid _ hd1.ne', hid _ hd2.ne']
        exact sub_le_sub_left (div_le_div_of_nonneg_left (by linarith) hd1 (by linarith)) 1
      suffices ∀ m : ℕ,
          (∏ j ∈ Finset.range m, (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) ≤
            ∏ j ∈ Finset.range m, (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1) from
        this (s + 1)
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ih (hterm_le m) (hterm_nn m)
          (Finset.prod_nonneg fun j _ ↦ (hterm_nn j).trans (hterm_le j))
    rw [Finset.prod_range_succ]
    have hden_pos3 : 0 < ((r + (s + 1) : ℕ) : ℝ) + lam := by
      have : (1 : ℝ) ≤ ((r + (s + 1) : ℕ) : ℝ) := Nat.one_le_cast.mpr (by dsimp only [r]; omega)
      linarith
    have hden_pos4 : 0 < ((r + (s + 1) : ℕ) : ℝ) + 1 := by positivity
    have hprod_pos : 0 < ∏ j ∈ Finset.range (s + 1),
        (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1) := by
      refine Finset.prod_pos fun j _ ↦ ?_
      have : (1 : ℝ) ≤ ((r + j : ℕ) : ℝ) := Nat.one_le_cast.mpr (by dsimp only [r]; omega)
      exact div_pos (by linarith) (by positivity)
    have hrew :
        (|gegenbauerCoeff lam r| /
            (|gegenbauerCoeff lam r| *
              (((∏ j ∈ Finset.range (s + 1),
                  (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1)) *
                ((((r + (s + 1) : ℕ) : ℝ) + lam) / (((r + (s + 1) : ℕ) : ℝ) + 1)))))) *
          (|lam| *
            ∏ j ∈ Finset.range (s + 1),
              (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) =
        (|lam| * (((r + (s + 1) : ℕ) : ℝ) + 1) / (((r + (s + 1) : ℕ) : ℝ) + lam)) *
          ((∏ j ∈ Finset.range (s + 1),
            (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) /
          (∏ j ∈ Finset.range (s + 1),
            (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1))) := by
      field_simp [hgnk_pos.ne', hden_pos3.ne', hden_pos4.ne']
    rw [hrew]
    have hdiv_le :
        (∏ j ∈ Finset.range (s + 1),
          (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) /
        (∏ j ∈ Finset.range (s + 1),
          (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1)) ≤ 1 :=
      (div_le_one hprod_pos).mpr hprod_le
    have hm_ge2 : (2 : ℝ) ≤ ((r + (s + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by dsimp only [r]; omega)
    have hpref_le :
        |lam| * (((r + (s + 1) : ℕ) : ℝ) + 1) / (((r + (s + 1) : ℕ) : ℝ) + lam) ≤ 1 := by
      rw [div_le_one hden_pos3]
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · rw [abs_of_neg hneg]; nlinarith
      · rw [abs_of_pos hpos]; nlinarith
    have hpref_nonneg :
        0 ≤ |lam| * (((r + (s + 1) : ℕ) : ℝ) + 1) / (((r + (s + 1) : ℕ) : ℝ) + lam) :=
      div_nonneg (mul_nonneg (abs_nonneg _) hden_pos4.le) hden_pos3.le
    calc
      (|lam| * (((r + (s + 1) : ℕ) : ℝ) + 1) / (((r + (s + 1) : ℕ) : ℝ) + lam)) *
          ((∏ j ∈ Finset.range (s + 1),
            (((1 + j : ℕ) : ℝ) + lam) / (((1 + j : ℕ) : ℝ) + 1)) /
          (∏ j ∈ Finset.range (s + 1),
            (((r + j : ℕ) : ℝ) + lam) / (((r + j : ℕ) : ℝ) + 1)))
          ≤ (|lam| * (((r + (s + 1) : ℕ) : ℝ) + 1) / (((r + (s + 1) : ℕ) : ℝ) + lam)) * 1 :=
            mul_le_mul_of_nonneg_left hdiv_le hpref_nonneg
      _ ≤ 1 := by linarith

end CoefficientMonotonicity

section BinomialGeneratingSeries

/-- Complex binomial generating series `∑_{k=0}^∞ g_k^λ w^{-2k} = (1 - w^{-2})^{-λ}`
for `|w| = ρ > 1`. -/
theorem hasSum_gegenbauerCoeff_zpow {ρ lam : ℝ} (hρ : 1 < ρ) {w : ℂ} (hw : ‖w‖ = ρ) :
    HasSum (fun k : ℕ ↦ (gegenbauerCoeff lam k : ℂ) * w ^ (-(2 * (k : ℤ))))
      ((1 - w⁻¹ ^ 2) ^ (-(lam : ℂ))) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hnorm_lt : ‖w⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow, norm_inv, hw]
    have hinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    nlinarith [inv_nonneg.mpr hρ_pos.le]
  have hball : edist (w⁻¹ ^ 2) 0 < 1 := by
    rw [edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).mpr hnorm_lt
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (lam : ℂ)).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, one_div,
    ← Complex.cpow_neg, smul_eq_mul] at h
  refine h.congr_fun fun k ↦ ?_
  have hc : Ring.choose ((lam : ℂ) + (k : ℂ) - 1) k = (gegenbauerCoeff lam k : ℂ) := by
    rw [add_comm (lam : ℂ), ← gegenbauerCoeffC_def, gegenbauerCoeffC_ofReal]
  have hz : (w⁻¹ ^ 2) ^ k = w ^ (-(2 * (k : ℤ))) := by
    rw [← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]; congr 1
  rw [hc, hz, mul_comm]

/-- Absolute summability of `∑_{k=0}^∞ |g_k^λ| ρ^{-2k}` for `ρ > 1`. -/
theorem summable_abs_gegenbauerCoeff_rpow {ρ lam : ℝ} (hρ : 1 < ρ) :
    Summable (fun k : ℕ ↦ |gegenbauerCoeff lam k| * ρ ^ (-(2 * (k : ℤ)))) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have h := (hasSum_gegenbauerCoeff_zpow (lam := lam) hρ (w := (ρ : ℂ))
    (by simp [abs_of_pos hρ_pos])).summable.norm
  refine h.congr fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hρ_pos]

/-- Tail sum identity `∑_{k=1}^∞ g_k^λ ρ^{-2k} = (1 - ρ^{-2})^{-λ} - 1` for `ρ > 1`. -/
theorem tsum_gegenbauerCoeff_rpow_eq {ρ lam : ℝ} (hρ : 1 < ρ) :
    ∑' k : ℕ, gegenbauerCoeff lam (k + 1) * ρ ^ (-(2 * ((k + 1 : ℕ) : ℤ))) =
      (1 - ρ⁻¹ ^ 2) ^ (-lam) - 1 := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have h1 : 0 < 1 - ρ⁻¹ ^ 2 := by
    have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_nonneg.mpr hρ_pos.le]
  have hc := Complex.reCLM.hasSum (hasSum_gegenbauerCoeff_zpow (lam := lam) hρ (w := (ρ : ℂ))
    (by simp [abs_of_pos hρ_pos]))
  have hre_rhs : Complex.reCLM ((1 - ((ρ : ℂ))⁻¹ ^ 2) ^ (-(lam : ℂ))) =
      (1 - ρ⁻¹ ^ 2) ^ (-lam) := by
    have hof : (1 - ((ρ : ℂ))⁻¹ ^ 2) ^ (-(lam : ℂ)) =
        (((1 - ρ⁻¹ ^ 2) ^ (-lam) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow h1.le]; push_cast; rfl
    rw [hof, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hre_rhs] at hc
  have hre_lhs : (fun k : ℕ ↦ Complex.reCLM ((gegenbauerCoeff lam k : ℂ) *
      (ρ : ℂ) ^ (-(2 * (k : ℤ))))) =
      fun k : ℕ ↦ gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ))) := by
    ext k
    have hof : (gegenbauerCoeff lam k : ℂ) * (ρ : ℂ) ^ (-(2 * (k : ℤ))) =
        ((gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ))) : ℝ) : ℂ) := by push_cast; rfl
    rw [hof, Complex.reCLM_apply, Complex.ofReal_re]
  rw [hre_lhs] at hc
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦
    gegenbauerCoeff lam k * ρ ^ (-(2 * (k : ℤ)))) 1).mpr hc
  simp only [Finset.range_one, Finset.sum_singleton, gegenbauerCoeff_zero, Nat.cast_zero,
    mul_zero, neg_zero, zpow_zero, mul_one] at hshift
  exact hshift.tsum_eq

end BinomialGeneratingSeries

end Papers.arxiv_1109_5509
