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

public import Papers.arxiv_1109_5509.GegenbauerExpansion

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_1109_5509.GegenbauerGaussError
import Papers.arxiv_1109_5509.OrthogonalityAndContour

/-!
# Negative-Parameter Gegenbauer Expansions (Appendix A, Proposition A.1)

Completes Proposition A.1 (eqs. `(A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1288–1327`) of Xie, Wang,
and Zhao
(`arXiv:1109.5509`) for `-1/2 < λ < 0` and the unified range `λ > -1/2` (`λ ≠ 0`) under standard
Lean axioms, replacing the flawed real-`√λ`/`Γ(2λ)` bound cited in the original proof with
holomorphic continuation onto a Bernstein ellipse `E_{ρ₀}` (`ρ₀ > 2δ`) and Theorem 4.1(ii).

## Main declarations

* `Papers.arxiv_1109_5509.integral_gegenbauerInterp_mul_gegenbauerPoly_eq_zero`:
  weighted orthogonality of `I_{l-1}^{GG} f` against `C_l^λ` on `[-1, 1]`.
* `Papers.arxiv_1109_5509.hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly_neg`:
  uniformly convergent Gegenbauer–Fourier series on `[-1, 1]` for `-1/2 < λ < 0`.
* `Papers.arxiv_1109_5509.gegenbauer_expansion_error_of_deriv_bound_neg`:
  Proposition A.1 (`ExpConv-arXiv-Sept2011.tex:1288–1327`) for `-1/2 < λ < 0`.
* `Papers.arxiv_1109_5509.gegenbauer_expansion_error_of_deriv_bound_all`:
  unified Proposition A.1 (`ExpConv-arXiv-Sept2011.tex:1288–1327`) for all `λ > -1/2` (`λ ≠ 0`).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Proposition A.1 (`eqs. (A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1276–1327`):
    `gegenbauer_expansion_error_of_deriv_bound_neg`,
    `gegenbauer_expansion_error_of_deriv_bound_all`.

## Formalization notes

* In the proof of Proposition A.1 (`ExpConv-arXiv-Sept2011.tex:1302`),
  the cited Gottlieb–Shu intermediate bound involves `√λ` and `Γ(2λ)` and does not hold as a
  positive real bound when `-1/2 < λ < 0`; our proof restores the conclusion for `-1/2 < λ < 0`
  directly via analytic continuation and Theorem 4.1(ii).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section AnalyticContinuation

private noncomputable def taylorSeriesAt (u : ℝ → ℝ) (x₀ : ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k ↦
    ((iteratedDeriv k u x₀ / (k ! : ℝ) : ℝ) : ℂ)

private noncomputable def localExt (u : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℂ :=
  (taylorSeriesAt u x₀).sum (z - (x₀ : ℂ))

private lemma radius_taylorSeriesAt_ge {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    (δ.toNNReal : ENNReal) ≤ (taylorSeriesAt u x₀).radius := by
  refine (taylorSeriesAt u x₀).le_radius_of_bound C_δ (r := Real.toNNReal δ) fun k ↦ ?_
  rw [taylorSeriesAt, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal δ hδ.le,
    Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (a := (k ! : ℝ)) (Nat.cast_pos.mpr k.factorial_pos)]
  have h1 := hu_bound k x₀ hx₀
  calc |iteratedDeriv k u x₀| / (k ! : ℝ) * δ ^ k
      ≤ (C_δ * (k ! : ℝ) / δ ^ k) / (k ! : ℝ) * δ ^ k := by gcongr
    _ = C_δ := by field_simp [hδ.ne', (Nat.cast_pos.mpr k.factorial_pos).ne']

private lemma analyticOnNhd_localExt {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) :
    AnalyticOnNhd ℂ (localExt u x₀) (Metric.ball (x₀ : ℂ) δ) := by
  have hrad := radius_taylorSeriesAt_ge hδ hu_bound hx₀
  have hpos_nn : (0 : ENNReal) < (δ.toNNReal : ENNReal) := by
    simpa [Real.toNNReal_pos] using hδ
  have hfps := ((taylorSeriesAt u x₀).hasFPowerSeriesOnBall (hpos_nn.trans_le hrad)).comp_sub
    (x₀ : ℂ)
  rw [zero_add] at hfps
  refine hfps.analyticOnNhd.mono fun z hz ↦ ?_
  rw [Metric.mem_eball, edist_dist]
  rw [Real.toNNReal_of_nonneg hδ.le, ← ENNReal.ofReal_eq_coe_nnreal hδ.le] at hrad
  exact ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (Metric.mem_ball.mp hz)).trans_le hrad

private lemma norm_localExt_le {δ C_δ r₀ : ℝ} (hδ : 0 < δ) (hCδ : 0 < C_δ) (hr₀0 : 0 ≤ r₀)
    (hr₀ : r₀ < δ) {u : ℝ → ℝ}
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : dist z (x₀ : ℂ) ≤ r₀) :
    ‖localExt u x₀ z‖ ≤ C_δ / (1 - r₀ / δ) := by
  have hrad := radius_taylorSeriesAt_ge hδ hu_bound hx₀
  have heball : z - (x₀ : ℂ) ∈ Metric.eball (0 : ℂ) (taylorSeriesAt u x₀).radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [edist_dist, dist_zero_right, ← dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal hz).trans_lt ?_
    rw [Real.toNNReal_of_nonneg hδ.le, ← ENNReal.ofReal_eq_coe_nnreal hδ.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hr₀
  have hhas : HasSum (fun k : ℕ ↦ taylorSeriesAt u x₀ k fun _ ↦ z - (x₀ : ℂ))
      (localExt u x₀ z) := (taylorSeriesAt u x₀).hasSum heball
  have hterm : ∀ k : ℕ, ‖taylorSeriesAt u x₀ k fun _ ↦ z - (x₀ : ℂ)‖ ≤ C_δ * (r₀ / δ) ^ k := by
    intro k
    rw [taylorSeriesAt, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (a := (k ! : ℝ)) (Nat.cast_pos.mpr k.factorial_pos), ← dist_eq_norm]
    have h1 := div_le_div_of_nonneg_right (hu_bound k x₀ hx₀)
      (Nat.cast_pos.mpr k.factorial_pos).le
    have h1' : |iteratedDeriv k u x₀| / (k ! : ℝ) ≤ C_δ / δ ^ k := by
      refine h1.trans_eq ?_
      field_simp [(Nat.cast_pos.mpr k.factorial_pos).ne']
    have h2 : dist z (x₀ : ℂ) ^ k ≤ r₀ ^ k := pow_le_pow_left₀ dist_nonneg hz k
    calc (|iteratedDeriv k u x₀| / (k ! : ℝ)) * dist z (x₀ : ℂ) ^ k
        ≤ (C_δ / δ ^ k) * r₀ ^ k := mul_le_mul h1' h2 (by positivity) (by positivity)
      _ = C_δ * (r₀ / δ) ^ k := by rw [div_pow]; ring
  have hgeom : Summable (fun k : ℕ ↦ C_δ * (r₀ / δ) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr₀0 hδ.le) ((div_lt_one hδ).mpr hr₀)).mul_left C_δ
  have hsum_norm : Summable (fun k : ℕ ↦ ‖taylorSeriesAt u x₀ k fun _ ↦ z - (x₀ : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  rw [← hhas.tsum_eq]
  calc ‖∑' k : ℕ, taylorSeriesAt u x₀ k fun _ ↦ z - (x₀ : ℂ)‖
      ≤ ∑' k : ℕ, ‖taylorSeriesAt u x₀ k fun _ ↦ z - (x₀ : ℂ)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, C_δ * (r₀ / δ) ^ k := hsum_norm.tsum_le_tsum hterm hgeom
    _ = C_δ * (1 - r₀ / δ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hr₀0 hδ.le)
          ((div_lt_one hδ).mpr hr₀)]
    _ = C_δ / (1 - r₀ / δ) := (div_eq_mul_inv _ _).symm

private lemma localExt_ofReal_eq {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₀ t : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hdist : |t - x₀| < δ) :
    localExt u x₀ (t : ℂ) = (u t : ℂ) := by
  have hx₀_Icc : x₀ ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx₀
  rcases eq_or_ne t x₀ with rfl | hne
  · rw [localExt, sub_self, FormalMultilinearSeries.sum, tsum_eq_single 0]
    · simp [taylorSeriesAt]
    · intro k hk; simp [hk]
  have hrad := radius_taylorSeriesAt_ge hδ hu_bound hx₀_Icc
  have heball : ((t : ℂ) - (x₀ : ℂ)) ∈ Metric.eball (0 : ℂ) (taylorSeriesAt u x₀).radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [edist_dist, dist_zero_right, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.toNNReal_of_nonneg hδ.le, ← ENNReal.ofReal_eq_coe_nnreal hδ.le]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hdist
  have hsum_c : HasSum (fun k : ℕ ↦
      ((iteratedDeriv k u x₀ / (k ! : ℝ) * (t - x₀) ^ k : ℝ) : ℂ))
      (localExt u x₀ (t : ℂ)) := by
    have hs := (taylorSeriesAt u x₀).hasSum heball
    refine hs.congr_fun fun k ↦ ?_
    rw [taylorSeriesAt, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hsum_r : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k u x₀ / (k ! : ℝ) * (t - x₀) ^ k) atTop (𝓝 (u t)) := by
    have hrem : Tendsto (fun n : ℕ ↦ C_δ * (|t - x₀| / δ) ^ (n + 1)) atTop (𝓝 0) := by
      have hratio : |t - x₀| / δ < 1 := (div_lt_one hδ).mpr hdist
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg _) hδ.le) hratio
      simpa using (hg.comp (tendsto_add_atTop_nat 1)).const_mul C_δ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hrem
    have huIcc : uIcc x₀ t ⊆ Icc (-1 : ℝ) 1 :=
      uIcc_subset_Icc hx₀_Icc (Ioo_subset_Icc_self ht)
    have hcd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) u (uIcc x₀ t) :=
      (hu_smooth.mono huIcc).of_le le_top
    obtain ⟨x', hx', hrem_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne.symm hcd
    have hx'_Icc : x' ∈ Icc (-1 : ℝ) 1 := huIcc (Set.Ioo_subset_Icc_self hx')
    have hcont_at : ContDiffAt ℝ n u x₀ := (hu_smooth.of_le le_top).contDiffAt
      (Icc_mem_nhds_iff.mpr hx₀)
    have hpoly_eq : taylorWithinEval u n (uIcc x₀ t) x₀ t =
        ∑ k ∈ Finset.range (n + 1), iteratedDeriv k u x₀ / (k ! : ℝ) * (t - x₀) ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne.symm)
        (hcont_at.of_le (by exact_mod_cast hk_le)) left_mem_uIcc, smul_eq_mul]
      ring
    rw [← hpoly_eq, Real.norm_eq_abs, abs_sub_comm, hrem_eq, abs_div, abs_mul, abs_pow,
      abs_of_pos (a := ((n + 1)! : ℝ)) (Nat.cast_pos.mpr (n + 1).factorial_pos)]
    have hb := hu_bound (n + 1) x' hx'_Icc
    calc |iteratedDeriv (n + 1) u x'| * |t - x₀| ^ (n + 1) / ((n + 1)! : ℝ)
        ≤ (C_δ * ((n + 1)! : ℝ) / δ ^ (n + 1)) * |t - x₀| ^ (n + 1) / ((n + 1)! : ℝ) := by
          gcongr
      _ = C_δ * (|t - x₀| / δ) ^ (n + 1) := by
          rw [div_pow]; field_simp [hδ.ne', (Nat.cast_pos.mpr (n + 1).factorial_pos).ne']
  have hsum_rc : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      ((iteratedDeriv k u x₀ / (k ! : ℝ) * (t - x₀) ^ k : ℝ) : ℂ)) atTop (𝓝 (u t : ℂ)) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_r
    refine hc.congr fun n ↦ ?_
    simp [Complex.ofReal_sum]
  have hsum_lc := hsum_c.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hsum_lc hsum_rc

private lemma localExt_eqOn_inter {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (-1 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (-1 : ℝ) 1) :
    EqOn (localExt u x₁) (localExt u x₂)
      (Metric.ball (x₁ : ℂ) δ ∩ Metric.ball (x₂ : ℂ) δ) := by
  set S : Set ℂ := Metric.ball (x₁ : ℂ) δ ∩ Metric.ball (x₂ : ℂ) δ
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₁, hz₂⟩ := hne
    have h12 : |x₁ - x₂| < 2 * δ := by
      have hdist : dist (x₁ : ℂ) (x₂ : ℂ) < 2 * δ :=
        (dist_triangle (x₁ : ℂ) z₀ (x₂ : ℂ)).trans_lt (by
          rw [dist_comm z₀ (x₂ : ℂ)]
          linarith [mem_ball'.mp hz₁, mem_ball'.mp hz₂])
      simpa [Complex.dist_eq, ← Complex.ofReal_sub] using hdist
    let xm : ℝ := (x₁ + x₂) / 2
    have hxm_Ioo : xm ∈ Ioo (-1 : ℝ) 1 := by
      dsimp [xm]
      exact ⟨by linarith [hx₁.1, hx₂.1], by linarith [hx₁.2, hx₂.2]⟩
    have hxm1 : |xm - x₁| < δ := by
      have : xm - x₁ = (x₂ - x₁) / 2 := by dsimp [xm]; ring
      rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm]; linarith
    have hxm2 : |xm - x₂| < δ := by
      have : xm - x₂ = (x₁ - x₂) / 2 := by dsimp [xm]; ring
      rw [this, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have hxm_S : (xm : ℂ) ∈ S := ⟨by
      simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub] using hxm1, by
      simpa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub] using hxm2⟩
    have hS_pre : IsPreconnected S :=
      ((convex_ball (x₁ : ℂ) δ).inter (convex_ball (x₂ : ℂ) δ)).isPreconnected
    have ha1 : AnalyticOnNhd ℂ (localExt u x₁) S :=
      (analyticOnNhd_localExt hδ hu_bound (Ioo_subset_Icc_self hx₁)).mono inter_subset_left
    have ha2 : AnalyticOnNhd ℂ (localExt u x₂) S :=
      (analyticOnNhd_localExt hδ hu_bound (Ioo_subset_Icc_self hx₂)).mono inter_subset_right
    have hfreq : ∃ᶠ z in 𝓝[≠] (xm : ℂ), localExt u x₁ z = localExt u x₂ z := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨r, hr0, hrV⟩ := Metric.mem_nhdsWithin_iff.mp hV
      obtain ⟨s, hs0, hs_Ioo⟩ := Metric.isOpen_iff.mp isOpen_Ioo xm hxm_Ioo
      let eps : ℝ := min r (min (δ - |xm - x₁|) (min (δ - |xm - x₂|) s))
      let t : ℝ := xm + eps / 2
      have hmin_pos : 0 < eps :=
        lt_min hr0 (lt_min (sub_pos.mpr hxm1) (lt_min (sub_pos.mpr hxm2) hs0))
      have htd : |t - xm| < eps := by
        have ht_eq : t - xm = eps / 2 := by dsimp [t]; ring
        rw [ht_eq, abs_of_pos (half_pos hmin_pos)]
        exact half_lt_self hmin_pos
      have ht_ne : (t : ℂ) ≠ (xm : ℂ) := by
        intro heq
        have htr : t = xm := Complex.ofReal_injective heq
        dsimp [t] at htr; linarith
      have ht_Ioo : t ∈ Ioo (-1 : ℝ) 1 := hs_Ioo (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have ht1 : |t - x₁| < δ := by
        have htd1 : |t - xm| < δ - |xm - x₁| :=
          htd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        linarith [abs_sub_le t xm x₁]
      have ht2 : |t - x₂| < δ := by
        have htd2 : |t - xm| < δ - |xm - x₂| :=
          htd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith [abs_sub_le t xm x₂]
      have htV : (t : ℂ) ∈ V := hrV ⟨by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        exact htd.trans_le (min_le_left _ _), ht_ne⟩
      refine ⟨(t : ℂ), htV, ?_⟩
      rw [localExt_ofReal_eq hδ hu_smooth hu_bound hx₁ ht_Ioo ht1,
        localExt_ofReal_eq hδ hu_smooth hu_bound hx₂ ht_Ioo ht2]
    exact ha1.eqOn_of_preconnected_of_frequently_eq ha2 hS_pre hxm_S hfreq
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.eqOn_empty _ _

private noncomputable def analyticStrip (δ : ℝ) : Set ℂ :=
  ⋃ x₀ ∈ Ioo (-1 : ℝ) 1, Metric.ball (x₀ : ℂ) δ

private noncomputable def stripExt (u : ℝ → ℝ) (δ : ℝ) (z : ℂ) : ℂ :=
  @dite ℂ (z ∈ analyticStrip δ) (Classical.propDecidable _)
    (fun h ↦ localExt u (Classical.choose (Set.mem_iUnion₂.mp h)) z)
    (fun _ ↦ 0)

private lemma isOpen_analyticStrip (δ : ℝ) : IsOpen (analyticStrip δ) :=
  isOpen_biUnion fun _ _ ↦ isOpen_ball

private lemma stripExt_eq_localExt {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : z ∈ Metric.ball (x₀ : ℂ) δ) :
    stripExt u δ z = localExt u x₀ z := by
  have hzU : z ∈ analyticStrip δ := Set.mem_iUnion₂.mpr ⟨x₀, hx₀, hz⟩
  simp only [stripExt, hzU, ↓reduceDIte]
  rcases Classical.choose_spec (Set.mem_iUnion₂.mp hzU) with ⟨hx_w, hz_w⟩
  exact localExt_eqOn_inter hδ hu_smooth hu_bound hx_w hx₀ ⟨hz_w, hz⟩

private lemma differentiableOn_stripExt {δ C_δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) :
    DifferentiableOn ℂ (stripExt u δ) (analyticStrip δ) := by
  intro z hz
  obtain ⟨x₀, hx₀, hzx₀⟩ := Set.mem_iUnion₂.mp hz
  have hd : DifferentiableOn ℂ (localExt u x₀) (Metric.ball (x₀ : ℂ) δ) :=
    (analyticOnNhd_localExt hδ hu_bound (Ioo_subset_Icc_self hx₀)).differentiableOn
  have hda : DifferentiableAt ℂ (localExt u x₀) z :=
    (hd z hzx₀).differentiableAt (isOpen_ball.mem_nhds hzx₀)
  have heq : stripExt u δ =ᶠ[𝓝 z] localExt u x₀ := by
    filter_upwards [isOpen_ball.mem_nhds hzx₀] with w hw
    exact stripExt_eq_localExt hδ hu_smooth hu_bound hx₀ hw
  exact (heq.differentiableAt_iff.mpr hda).differentiableWithinAt

private lemma stripExt_ofReal_eq {δ C_δ : ℝ} (hδ : 1 ≤ δ)
    {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    stripExt u δ (t : ℂ) = (u t : ℂ) := by
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have ht_U : (t : ℂ) ∈ analyticStrip δ := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht1
    · refine Set.mem_iUnion₂.mpr ⟨-1 / 2, by norm_num, ?_⟩
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      norm_num; linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · refine Set.mem_iUnion₂.mpr ⟨1 / 2, by norm_num, ?_⟩
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        norm_num; linarith
      · exact Set.mem_iUnion₂.mpr ⟨t, ⟨ht1, ht2⟩, Metric.mem_ball_self hδ0⟩
  have hdiff := (differentiableOn_stripExt hδ0 hu_smooth hu_bound (t : ℂ) ht_U).continuousWithinAt
  have hcont_c : ContinuousWithinAt (fun s : ℝ ↦ stripExt u δ (s : ℂ)) (Ioo (-1 : ℝ) 1) t :=
    ((hdiff.continuousAt ((isOpen_analyticStrip δ).mem_nhds ht_U)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hcont_u : ContinuousWithinAt (fun s : ℝ ↦ (u s : ℂ)) (Ioo (-1 : ℝ) 1) t :=
    Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hu_smooth.continuousOn t ht).mono Ioo_subset_Icc_self)
  have heq : ∀ s ∈ Ioo (-1 : ℝ) 1, stripExt u δ (s : ℂ) = (u s : ℂ) := by
    intro s hs
    rw [stripExt_eq_localExt hδ0 hu_smooth hu_bound hs (Metric.mem_ball_self hδ0)]
    exact localExt_ofReal_eq hδ0 hu_smooth hu_bound hs hs (by simpa using hδ0)
  have hmem_cl : t ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact ht
  have : (𝓝[Ioo (-1 : ℝ) 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  exact tendsto_nhds_unique hcont_c
    (hcont_u.tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (heq s hs).symm))

private lemma exists_bernsteinEllipse_in_strip {δ C_δ : ℝ} (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    let ρ₀ : ℝ := (3 * δ + Real.sqrt (δ ^ 2 + 1)) / 2
    2 * δ < ρ₀ ∧ 1 < ρ₀ ∧ ∃ M₀ > 0,
      closure (Complex.bernsteinEllipse ρ₀) ⊆ analyticStrip δ ∧
      ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
        (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
        ∀ z ∈ bernsteinEllipseBoundary ρ₀, ‖stripExt u δ z‖ ≤ M₀ := by
  intro ρ₀
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have hδ_lt_sqrt : δ < Real.sqrt (δ ^ 2 + 1) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hρ₀_gt : 2 * δ < ρ₀ := by
    dsimp [ρ₀]; linarith
  have hρ₀_1 : 1 < ρ₀ := by linarith
  have hb₀_lt : bernsteinSemiMinor ρ₀ < δ := by
    have hdiff_pos : 0 < ρ₀ - δ := by dsimp [ρ₀]; linarith
    have hdiff_lt : ρ₀ - δ < Real.sqrt (δ ^ 2 + 1) := by dsimp [ρ₀]; linarith
    have hsq : (ρ₀ - δ) ^ 2 < δ ^ 2 + 1 := by
      have := pow_lt_pow_left₀ hdiff_lt hdiff_pos.le two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at this
    have hnum : ρ₀ ^ 2 - 2 * δ * ρ₀ - 1 < 0 := by linarith
    rw [bernsteinSemiMinor_def]
    have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀_1
    have hdiv := div_neg_of_neg_of_pos hnum (by positivity : (0 : ℝ) < 2 * ρ₀)
    have hid : (ρ₀ - ρ₀⁻¹) / 2 - δ = (ρ₀ ^ 2 - 2 * δ * ρ₀ - 1) / (2 * ρ₀) := by
      field_simp [hρ₀_pos.ne']; ring
    linarith
  set a₀ : ℝ := bernsteinSemiMajor ρ₀
  set b₀ : ℝ := bernsteinSemiMinor ρ₀
  have ha₀_1 : 1 < a₀ := one_lt_bernsteinSemiMajor hρ₀_1
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀_1
  have hb₀_pos : 0 < b₀ := bernsteinSemiMinor_pos hρ₀_1
  have hconf : a₀ ^ 2 - b₀ ^ 2 = 1 :=
    bernsteinSemiMajor_sq_sub_bernsteinSemiMinor_sq (zero_lt_one.trans hρ₀_1).ne'
  have hb₀_lt_a₀ : b₀ < a₀ := by nlinarith
  let r₀ : ℝ := (b₀ + δ) / 2
  have hr₀_ge_b : b₀ ≤ r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hb₀_pos.trans_le hr₀_ge_b
  have hr₀_lt_δ : r₀ < δ := by dsimp [r₀]; linarith
  let M₀ : ℝ := C_δ / (1 - r₀ / δ)
  have hM₀_pos : 0 < M₀ := div_pos hCδ (sub_pos.mpr ((div_lt_one hδ0).mpr hr₀_lt_δ))
  have hclose_loc : ∀ z ∈ closure (Complex.bernsteinEllipse ρ₀),
      ∃ x₀ ∈ Ioo (-1 : ℝ) 1, dist z (x₀ : ℂ) ≤ r₀ := by
    intro z hz
    have hcl_sub : closure (Complex.bernsteinEllipse ρ₀) ⊆
        {w : ℂ | (w.re / a₀) ^ 2 + (w.im / b₀) ^ 2 ≤ 1} := by
      refine closure_minimal (fun w hw ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
      exact ((mem_bernsteinEllipse_iff hρ₀_1).mp hw).le
    have hell : (z.re / a₀) ^ 2 + (z.im / b₀) ^ 2 ≤ 1 := hcl_sub hz
    have hzim_sq : z.im ^ 2 ≤ b₀ ^ 2 * (1 - z.re ^ 2 / a₀ ^ 2) := by
      have h1 : (z.im / b₀) ^ 2 ≤ 1 - (z.re / a₀) ^ 2 := by linarith
      rw [div_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg b₀)
      rwa [mul_div_cancel₀ _ (sq_pos_of_pos hb₀_pos).ne', div_pow] at h2
    have hzim_abs : |z.im| ≤ b₀ := by
      have hsq : z.im ^ 2 ≤ b₀ ^ 2 := hzim_sq.trans
        (by nlinarith [div_nonneg (sq_nonneg z.re) (sq_nonneg a₀), sq_nonneg b₀])
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_pos hb₀_pos] at h1
    have hzre_abs : |z.re| ≤ a₀ := by
      have h1 : (z.re / a₀) ^ 2 ≤ 1 := by linarith [sq_nonneg (z.im / b₀)]
      have h2 : z.re ^ 2 ≤ a₀ ^ 2 := by
        rw [div_pow, div_le_one (sq_pos_of_pos ha₀_pos)] at h1; exact h1
      have h3 := sq_le_sq.mp h2
      rwa [abs_of_pos ha₀_pos] at h3
    by_cases hmid : z.re ∈ Ioo (-1 : ℝ) 1
    · refine ⟨z.re, hmid, ?_⟩
      rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * I by
          apply Complex.ext <;> simp, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I,
        mul_one]
      exact hzim_abs.trans hr₀_ge_b
    · let η : ℝ := min (1 / 2) ((δ - b₀) / 2)
      have hη_pos : 0 < η := lt_min (by norm_num) (half_pos (sub_pos.mpr hb₀_lt))
      have hη_half : η ≤ 1 / 2 := min_le_left _ _
      have hη_δb : η ≤ (δ - b₀) / 2 := min_le_right _ _
      rcases le_or_gt 1 z.re with hright | hleft
      · refine ⟨1 - η, ⟨by linarith, by linarith⟩, ?_⟩
        have h1_dist : dist z (1 : ℂ) ≤ b₀ := by
          have hsq : dist z (1 : ℂ) ^ 2 ≤ b₀ ^ 2 := by
            rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
            have hid : (z.re - 1) ^ 2 + b₀ ^ 2 * (1 - z.re ^ 2 / a₀ ^ 2) =
                (a₀ - z.re / a₀) ^ 2 := by
              have h1 : b₀ ^ 2 = a₀ ^ 2 - 1 := by linarith
              rw [h1]; field_simp [ha₀_pos.ne']; ring
            have hbound_a : 0 ≤ a₀ - z.re / a₀ ∧ a₀ - z.re / a₀ ≤ b₀ := by
              have hzre_le : z.re ≤ a₀ := (le_abs_self z.re).trans hzre_abs
              have hdiv_le : z.re / a₀ ≤ 1 := (div_le_one ha₀_pos).mpr hzre_le
              have hdiv_ge : 1 / a₀ ≤ z.re / a₀ := div_le_div_of_nonneg_right hright ha₀_pos.le
              have hb_div : a₀ - 1 / a₀ ≤ b₀ := by
                have heq : a₀ - 1 / a₀ = b₀ ^ 2 / a₀ := by
                  field_simp [ha₀_pos.ne']; linarith
                rw [heq, div_le_iff₀ ha₀_pos]
                nlinarith
              exact ⟨by linarith, by linarith⟩
            calc (z.re - 1) * (z.re - 1) + z.im * z.im
                = (z.re - 1) ^ 2 + z.im ^ 2 := by ring
              _ ≤ (z.re - 1) ^ 2 + b₀ ^ 2 * (1 - z.re ^ 2 / a₀ ^ 2) := by linarith
              _ = (a₀ - z.re / a₀) ^ 2 := hid
              _ ≤ b₀ ^ 2 := pow_le_pow_left₀ hbound_a.1 hbound_a.2 2
          rw [sq_le_sq, abs_of_nonneg dist_nonneg, abs_of_pos hb₀_pos] at hsq
          exact hsq
        calc dist z ((1 - η : ℝ) : ℂ) ≤ dist z (1 : ℂ) + dist (1 : ℂ) ((1 - η : ℝ) : ℂ) :=
              dist_triangle _ _ _
          _ ≤ b₀ + η := by
              refine add_le_add h1_dist ?_
              rw [Complex.dist_eq, show (1 : ℂ) - ((1 - η : ℝ) : ℂ) = (η : ℂ) by
                push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
          _ ≤ r₀ := by dsimp [r₀]; linarith
      · have hleft_le : z.re ≤ -1 := by
          by_contra hgt
          exact hmid ⟨not_le.mp hgt, hleft⟩
        refine ⟨-1 + η, ⟨by linarith, by linarith⟩, ?_⟩
        have h1_dist : dist z (-1 : ℂ) ≤ b₀ := by
          have hsq : dist z (-1 : ℂ) ^ 2 ≤ b₀ ^ 2 := by
            rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            have hid_reim : (z - (-1 : ℂ)).re * (z - (-1 : ℂ)).re +
                (z - (-1 : ℂ)).im * (z - (-1 : ℂ)).im = (z.re + 1) ^ 2 + z.im ^ 2 := by
              simp; ring
            have hid : (z.re + 1) ^ 2 + b₀ ^ 2 * (1 - z.re ^ 2 / a₀ ^ 2) =
                (a₀ + z.re / a₀) ^ 2 := by
              have h1 : b₀ ^ 2 = a₀ ^ 2 - 1 := by linarith
              rw [h1]; field_simp [ha₀_pos.ne']; ring
            have hbound_a : 0 ≤ a₀ + z.re / a₀ ∧ a₀ + z.re / a₀ ≤ b₀ := by
              have hzre_ge : -a₀ ≤ z.re := neg_le_of_abs_le hzre_abs
              have hdiv_ge : -1 ≤ z.re / a₀ := by
                rw [le_div_iff₀ ha₀_pos]; linarith
              have hdiv_le : z.re / a₀ ≤ -(1 / a₀) := by
                rw [div_le_iff₀ ha₀_pos, neg_mul, one_div, inv_mul_cancel₀ ha₀_pos.ne']
                exact hleft_le
              have hb_div : a₀ - 1 / a₀ ≤ b₀ := by
                have heq : a₀ - 1 / a₀ = b₀ ^ 2 / a₀ := by
                  field_simp [ha₀_pos.ne']; linarith
                rw [heq, div_le_iff₀ ha₀_pos]
                nlinarith
              exact ⟨by linarith, by linarith⟩
            calc (z - (-1 : ℂ)).re * (z - (-1 : ℂ)).re +
                  (z - (-1 : ℂ)).im * (z - (-1 : ℂ)).im
                = (z.re + 1) ^ 2 + z.im ^ 2 := hid_reim
              _ ≤ (z.re + 1) ^ 2 + b₀ ^ 2 * (1 - z.re ^ 2 / a₀ ^ 2) := by linarith
              _ = (a₀ + z.re / a₀) ^ 2 := hid
              _ ≤ b₀ ^ 2 := pow_le_pow_left₀ hbound_a.1 hbound_a.2 2
          rw [sq_le_sq, abs_of_nonneg dist_nonneg, abs_of_pos hb₀_pos] at hsq
          exact hsq
        calc dist z ((-1 + η : ℝ) : ℂ) ≤
                dist z (-1 : ℂ) + dist (-1 : ℂ) ((-1 + η : ℝ) : ℂ) := dist_triangle _ _ _
          _ ≤ b₀ + η := by
              refine add_le_add h1_dist ?_
              rw [Complex.dist_eq, show (-1 : ℂ) - ((-1 + η : ℝ) : ℂ) = (-η : ℂ) by
                push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη_pos]
          _ ≤ r₀ := by dsimp [r₀]; linarith
  refine ⟨hρ₀_gt, hρ₀_1, M₀, hM₀_pos, fun z hz ↦ ?_, fun hu_smooth hu_bound z hz ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hdist⟩ := hclose_loc z hz
    exact Set.mem_iUnion₂.mpr ⟨x₀, hx₀, Metric.mem_ball.mpr (hdist.trans_lt hr₀_lt_δ)⟩
  · have hz_cl : z ∈ closure (Complex.bernsteinEllipse ρ₀) :=
      (frontier_bernsteinEllipse hρ₀_1 ▸ frontier_subset_closure) hz
    obtain ⟨x₀, hx₀, hdist⟩ := hclose_loc z hz_cl
    have hball : z ∈ Metric.ball (x₀ : ℂ) δ := Metric.mem_ball.mpr (hdist.trans_lt hr₀_lt_δ)
    rw [stripExt_eq_localExt hδ0 hu_smooth hu_bound hx₀ hball]
    exact norm_localExt_le hδ0 hCδ hr₀_pos.le hr₀_lt_δ hu_bound (Ioo_subset_Icc_self hx₀) hdist

end AnalyticContinuation

section NegativeParamPropA1

private lemma intervalIntegrable_mul_gegenbauerWeight {lam : ℝ} (hlam : -1 / 2 < lam)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul (by linarith : -1 < lam - 1 / 2)
    (by linarith : -1 < lam - 1 / 2) hf).congr fun t ht ↦ ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
  ring

/-- Weighted `L²` orthogonality of the degree-`(l - 1)` Gegenbauer–Gauss interpolant
`(I_{l-1}^{GG} f)` against `C_l^λ` on `[-1, 1]` for `-1/2 < λ` and `1 ≤ l`. -/
theorem integral_gegenbauerInterp_mul_gegenbauerPoly_eq_zero {lam : ℝ}
    (hlam : -1 / 2 < lam) {l : ℕ} (hl : 1 ≤ l) (f : ℝ → ℝ) :
    ∫ x in (-1 : ℝ)..1,
      (gegenbauerGaussInterp lam (l - 1) f).eval x * (gegenbauerPoly ℝ lam l).eval x *
        (1 - x ^ 2) ^ (lam - 1 / 2) = 0 := by
  have hpol := gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam l
  rw [ultrasphericalPoly_def, one_div] at hpol
  let c : ℝ := Ring.choose ((l : ℝ) + 2 * lam - 1) l / Ring.choose ((l : ℝ) + lam - 2⁻¹) l
  have hdeg : (gegenbauerGaussInterp lam (l - 1) f).degree < (l : WithBot ℕ) := by
    have hle := degree_gegenbauerGaussInterp_le hlam (l - 1) f
    have hlt : ((l - 1 : ℕ) : WithBot ℕ) < (l : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.sub_lt hl zero_lt_one)
    exact lt_of_le_of_lt hle hlt
  have hcongr :
      ∫ x in (-1 : ℝ)..1, (gegenbauerGaussInterp lam (l - 1) f).eval x *
          (gegenbauerPoly ℝ lam l).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) =
        c * ∫ x in (-1 : ℝ)..1, (1 - x) ^ (lam - 1 / 2) * (1 + x) ^ (lam - 1 / 2) *
          (gegenbauerGaussInterp lam (l - 1) f).eval x *
          (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) l).eval x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [hpol, eval_mul, eval_C, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]
    simp only [c, one_div]; ring
  rw [hcongr, Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) l hdeg,
    mul_zero]

private lemma inv_gegenbauerNormConst_le_of_neg {lam : ℝ} (hlam1 : -1 / 2 < lam)
    (hlam2 : lam < 0) :
    let C_h : ℝ := (Real.Gamma lam) ^ 2 / (Real.pi * (2 : ℝ) ^ (1 - 2 * lam))
    0 < C_h ∧ ∀ l : ℕ, 2 ≤ l →
      (gegenbauerNormConst lam l)⁻¹ ≤ C_h * (l : ℝ) ^ (2 - 2 * lam) := by
  intro C_h
  have hΓlam : Real.Gamma lam ≠ 0 := gamma_ne_zero_of_neg_half_lt hlam1 hlam2.ne
  have hCh_pos : 0 < C_h := by
    dsimp [C_h]; exact div_pos (sq_pos_of_ne_zero hΓlam) (by positivity)
  refine ⟨hCh_pos, fun l hl ↦ ?_⟩
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hx_pos : 0 < (l : ℝ) + 2 * lam := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hs_mem : -2 * lam ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hgam_div : Real.Gamma (l : ℝ) / Real.Gamma ((l : ℝ) + 2 * lam) ≤
      (l : ℝ) ^ (-2 * lam) := by
    have h1 := Real.Gamma_add_div_Gamma_le_rpow hx_pos hs_mem
    rw [show (l : ℝ) + 2 * lam + -2 * lam = (l : ℝ) by ring] at h1
    have h2 : ((l : ℝ) + 2 * lam) ^ (-2 * lam) ≤ (l : ℝ) ^ (-2 * lam) :=
      Real.rpow_le_rpow hx_pos.le (by linarith) (by linarith)
    exact h1.trans h2
  have hfac : (l ! : ℝ) = (l : ℝ) * Real.Gamma (l : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial l]
    exact Real.Gamma_add_one hl_pos.ne'
  have hl_lam : (l : ℝ) + lam ≤ (l : ℝ) := by linarith
  have hΓl2_pos : 0 < Real.Gamma ((l : ℝ) + 2 * lam) := Real.Gamma_pos_of_pos hx_pos
  have hcore : (l ! : ℝ) * ((l : ℝ) + lam) / Real.Gamma ((l : ℝ) + 2 * lam) ≤
      (l : ℝ) ^ (2 - 2 * lam) := by
    calc (l ! : ℝ) * ((l : ℝ) + lam) / Real.Gamma ((l : ℝ) + 2 * lam)
        = (l : ℝ) * ((l : ℝ) + lam) * (Real.Gamma (l : ℝ) / Real.Gamma ((l : ℝ) + 2 * lam)) := by
          rw [hfac]; ring
      _ ≤ (l : ℝ) * (l : ℝ) * (l : ℝ) ^ (-2 * lam) := by
          gcongr
      _ = (l : ℝ) ^ (2 - 2 * lam) := by
          rw [← sq, ← Real.rpow_two, ← Real.rpow_add hl_pos,
            show (2 : ℝ) + -2 * lam = 2 - 2 * lam by ring]
  rw [gegenbauerNormConst_def, inv_div]
  have hrew : (l ! : ℝ) * ((l : ℝ) + lam) * (Real.Gamma lam) ^ 2 /
        (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma ((l : ℝ) + 2 * lam)) =
      C_h * ((l ! : ℝ) * ((l : ℝ) + lam) / Real.Gamma ((l : ℝ) + 2 * lam)) := by
    dsimp [C_h]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hcore hCh_pos.le

private lemma abs_gegenbauerFourierCoeff_mul_poly_le_neg {lam δ C_δ : ℝ}
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    let ρ₀ : ℝ := (3 * δ + Real.sqrt (δ ^ 2 + 1)) / 2
    ∃ C_t > 0, ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
      ∀ l : ℕ, 2 ≤ l → ∀ x ∈ Icc (-1 : ℝ) 1,
        |gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval x| ≤ C_t / ρ₀ ^ l := by
  intro ρ₀
  obtain ⟨_, hρ₀_1, M₀, hM₀_pos, hstrip_sub, hstrip_bd⟩ :=
    exists_bernsteinEllipse_in_strip hδ hCδ
  obtain ⟨D_poly, hD_poly, hD_poly_bd⟩ := exists_const_abs_gegenbauerPoly_eval_le hlam1 hlam2
  obtain ⟨c, hc_pos, hc_lim, hinterp⟩ :=
    gegenbauerGaussInterp_error_neg hρ₀_1 hlam1 hlam2 D_poly hD_poly hD_poly_bd
  obtain ⟨Nc, hNc⟩ := (Metric.tendsto_atTop.mp hc_lim) 1 one_pos
  let cMax : ℝ := Finset.sup' (Finset.range (Nc + 1)) Finset.nonempty_range_add_one c ⊔ 2
  have hc_ub : ∀ m : ℕ, c m ≤ cMax := fun m ↦ by
    by_cases hm : m < Nc + 1
    · exact (Finset.le_sup' c (Finset.mem_range.mpr hm)).trans (le_max_left _ _)
    · have hd := hNc m (by omega)
      rw [Real.dist_eq, abs_lt] at hd
      exact (by linarith [hd.2] : c m ≤ 2).trans (le_max_right _ _)
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let C_h : ℝ := (Real.Gamma lam) ^ 2 / (Real.pi * (2 : ℝ) ^ (1 - 2 * lam))
  obtain ⟨hCh_pos, hCh_bd⟩ := inv_gegenbauerNormConst_le_of_neg hlam1 hlam2
  change 0 < C_h at hCh_pos
  change ∀ l : ℕ, 2 ≤ l →
      (gegenbauerNormConst lam l)⁻¹ ≤ C_h * (l : ℝ) ^ (2 - 2 * lam) at hCh_bd
  have h0_pos : 0 < gegenbauerNormConst lam 0 :=
    gegenbauerNormConst_pos_of_ne_zero hlam1 hlam2.ne 0
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀_1
  have hρ₀_inv : ρ₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ₀_1
  have h1mr : 0 < 1 - ρ₀⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ₀_pos.le]
  have hΓlam_pos : 0 < |Real.Gamma lam| :=
    abs_pos.mpr (gamma_ne_zero_of_neg_half_lt hlam1 hlam2.ne)
  let K_interp : ℝ := cMax * ρ₀ * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
    ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam)))
  have hK_interp_pos : 0 < K_interp := by
    dsimp [K_interp]
    have hsqrt : 0 < Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) :=
      Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos hρ₀_pos) (sq_pos_of_pos (inv_pos.mpr hρ₀_pos)))
    exact mul_pos (mul_pos hcMax_pos hρ₀_pos)
      (div_pos (mul_pos (mul_pos (mul_pos hD_poly hΓlam_pos) hM₀_pos) hsqrt)
        (mul_pos (sq_pos_of_pos (sub_pos.mpr hρ₀_1)) (Real.rpow_pos_of_pos h1mr _)))
  let C_t : ℝ := C_h * K_interp * D_poly ^ 2 * gegenbauerNormConst lam 0
  have hCt_pos : 0 < C_t := by dsimp [C_t]; positivity
  refine ⟨C_t, hCt_pos, fun {u} hu_smooth hu_bound l hl x hx ↦ ?_⟩
  have hl1 : 1 ≤ l - 1 := by omega
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have hdiff_ext : DifferentiableOn ℂ (stripExt u δ) (analyticStrip δ) :=
    differentiableOn_stripExt hδ0 hu_smooth hu_bound
  have hreal_ext : ∀ t ∈ Icc (-1 : ℝ) 1, (stripExt u δ t).im = 0 := fun t ht ↦ by
    rw [stripExt_ofReal_eq hδ hu_smooth hu_bound ht, Complex.ofReal_im]
  have herr_sub : ∀ t ∈ Icc (-1 : ℝ) 1,
      |u t - (gegenbauerGaussInterp lam (l - 1) u).eval t| ≤ K_interp / ρ₀ ^ l := by
    intro t ht
    have h41 := hinterp (isOpen_analyticStrip δ) hstrip_sub hdiff_ext hreal_ext hM₀_pos.le
      (hstrip_bd hu_smooth hu_bound) (l - 1) hl1 t ht
    have hinterp_eq : gegenbauerGaussInterp lam (l - 1) (fun s : ℝ ↦ (stripExt u δ (s : ℂ)).re) =
        gegenbauerGaussInterp lam (l - 1) u := by
      simp only [gegenbauerGaussInterp_def]
      congr 1; ext j
      rw [Function.comp_apply, Function.comp_apply,
        stripExt_ofReal_eq hδ hu_smooth hu_bound (gegenbauerGaussNodes_mem_Icc hlam1 (l - 1) j),
        Complex.ofReal_re]
    rw [stripExt_ofReal_eq hδ hu_smooth hu_bound ht, Complex.ofReal_re, hinterp_eq] at h41
    have hc_le := hc_ub (l - 1)
    have h1 : c (l - 1) * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
          ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam))) / ρ₀ ^ (l - 1) ≤ K_interp / ρ₀ ^ l := by
      have hpow : ρ₀ ^ l = ρ₀ * ρ₀ ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
      have hle_num : c (l - 1) * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
            ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam))) ≤ K_interp / ρ₀ := by
        dsimp [K_interp]
        have heq : cMax * ρ₀ * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
            ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam))) / ρ₀ =
            cMax * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
              ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam))) := by field_simp [hρ₀_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      calc c (l - 1) * (D_poly * |Real.Gamma lam| * M₀ * Real.sqrt (ρ₀ ^ 2 + ρ₀⁻¹ ^ 2) /
              ((ρ₀ - 1) ^ 2 * (1 - ρ₀⁻¹ ^ 2) ^ (-lam))) / ρ₀ ^ (l - 1)
          ≤ (K_interp / ρ₀) / ρ₀ ^ (l - 1) :=
            div_le_div_of_nonneg_right hle_num (pow_nonneg hρ₀_pos.le _)
        _ = K_interp / ρ₀ ^ l := by rw [div_div, ← hpow]
    exact h41.trans h1
  let P_l : ℝ[X] := gegenbauerGaussInterp lam (l - 1) u
  have hcoeff_int :
      |∫ t in (-1 : ℝ)..1, u t * (gegenbauerPoly ℝ lam l).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2)| ≤
        (K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1)) * gegenbauerNormConst lam 0 := by
    have horth := integral_gegenbauerInterp_mul_gegenbauerPoly_eq_zero hlam1 (by omega : 1 ≤ l) u
    have hsub_eq :
        ∫ t in (-1 : ℝ)..1, u t * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2) =
          ∫ t in (-1 : ℝ)..1, (u t - P_l.eval t) * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2) := by
      have hint1 : IntervalIntegrable (fun t : ℝ ↦
          u t * (gegenbauerPoly ℝ lam l).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
        intervalIntegrable_mul_gegenbauerWeight hlam1
          (hu_smooth.continuousOn.mul (gegenbauerPoly ℝ lam l).continuous.continuousOn)
      have hint2 : IntervalIntegrable (fun t : ℝ ↦
          P_l.eval t * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
        intervalIntegrable_mul_gegenbauerWeight hlam1
          (P_l.continuous.continuousOn.mul (gegenbauerPoly ℝ lam l).continuous.continuousOn)
      have hdiff := intervalIntegral.integral_sub hint1 hint2
      rw [horth, sub_zero] at hdiff
      rw [← hdiff]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsub_eq]
    have hint_f : IntervalIntegrable (fun t : ℝ ↦
        (u t - P_l.eval t) * (gegenbauerPoly ℝ lam l).eval t *
          (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
      intervalIntegrable_mul_gegenbauerWeight hlam1
        ((hu_smooth.continuousOn.sub P_l.continuous.continuousOn).mul
          (gegenbauerPoly ℝ lam l).continuous.continuousOn)
    have hint_M : IntervalIntegrable (fun t : ℝ ↦
        ((K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1))) *
          (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
      intervalIntegrable_mul_gegenbauerWeight hlam1 continuousOn_const
    calc |∫ t in (-1 : ℝ)..1, (u t - P_l.eval t) * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2)|
        ≤ ∫ t in (-1 : ℝ)..1, |(u t - P_l.eval t) * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ t in (-1 : ℝ)..1, ((K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1))) *
            (1 - t ^ 2) ^ (lam - 1 / 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint_f.abs hint_M fun t ht ↦ ?_
          have hw_nn : 0 ≤ (1 - t ^ 2) ^ (lam - 1 / 2) :=
            Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
          rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
          have hmul := mul_le_mul (herr_sub t ht) (hD_poly_bd l (by omega) t ht)
            (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hmul hw_nn
      _ = ((K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1))) *
            ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) :=
          intervalIntegral.integral_const_mul _ _
      _ = (K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1)) * gegenbauerNormConst lam 0 := by
          rw [show ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) = gegenbauerNormConst lam 0 by
            simpa using integral_gegenbauerPoly_sq_of_ne_zero hlam1 hlam2.ne 0]
  have hnorm_pos : 0 < gegenbauerNormConst lam l :=
    gegenbauerNormConst_pos_of_ne_zero hlam1 hlam2.ne l
  rw [abs_mul, gegenbauerFourierCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos)]
  have hrpow_cancel : (l : ℝ) ^ (2 - 2 * lam) * (l : ℝ) ^ (lam - 1) * (l : ℝ) ^ (lam - 1) = 1 := by
    rw [← Real.rpow_add hl_pos, ← Real.rpow_add hl_pos,
      show (2 - 2 * lam) + (lam - 1) + (lam - 1) = (0 : ℝ) by ring, Real.rpow_zero]
  calc (gegenbauerNormConst lam l)⁻¹ *
          |∫ t in (-1 : ℝ)..1, u t * (gegenbauerPoly ℝ lam l).eval t *
            (1 - t ^ 2) ^ (lam - 1 / 2)| * |(gegenbauerPoly ℝ lam l).eval x|
      ≤ (C_h * (l : ℝ) ^ (2 - 2 * lam)) *
          ((K_interp / ρ₀ ^ l) * (D_poly * (l : ℝ) ^ (lam - 1)) * gegenbauerNormConst lam 0) *
          (D_poly * (l : ℝ) ^ (lam - 1)) := by
        refine mul_le_mul (mul_le_mul (hCh_bd l hl) hcoeff_int (abs_nonneg _) (by positivity))
          (hD_poly_bd l (by omega) x hx) (abs_nonneg _) (by positivity)
    _ = C_t / ρ₀ ^ l * ((l : ℝ) ^ (2 - 2 * lam) * (l : ℝ) ^ (lam - 1) * (l : ℝ) ^ (lam - 1)) := by
        dsimp [C_t]; ring
    _ = C_t / ρ₀ ^ l := by rw [hrpow_cancel, mul_one]

/-- **Uniformly convergent negative-parameter Gegenbauer–Fourier series** on `[-1, 1]`: for
`-1/2 < lam < 0`, `1 ≤ δ`, `0 < C_δ`, and `u` satisfying the Gottlieb–Shu derivative bound `(A.1)`
on `[-1, 1]`, `∑_{l=0}^∞ û_l^λ C_l^λ(x) = u(x)` for every `x ∈ [-1, 1]`. -/
theorem hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly_neg {lam δ C_δ : ℝ}
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) {u : ℝ → ℝ}
    (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun l : ℕ ↦ gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval x)
      (u x) := by
  let ρ₀ : ℝ := (3 * δ + Real.sqrt (δ ^ 2 + 1)) / 2
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have hρ₀_1 : 1 < ρ₀ := by
    have : δ < Real.sqrt (δ ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
    dsimp [ρ₀]; linarith
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀_1
  obtain ⟨C_t, hCt_pos, hdecay⟩ := abs_gegenbauerFourierCoeff_mul_poly_le_neg hlam1 hlam2 hδ hCδ
  let c₀ : ℝ := |gegenbauerFourierCoeff lam 0 u| + |gegenbauerFourierCoeff lam 1 u| * (2 * |lam|)
  let M : ℕ → ℝ := fun l ↦ if l < 2 then c₀ else C_t * (ρ₀⁻¹) ^ l
  have hM_sum : Summable M := by
    rw [← summable_nat_add_iff 2]
    refine ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ₀_pos.le)
      (inv_lt_one_of_one_lt₀ hρ₀_1)).mul_left (C_t * ρ₀⁻¹ ^ 2)).congr fun k ↦ ?_
    simp [M, pow_add]; ring
  have hterm_le : ∀ l : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t‖ ≤ M l := by
    intro l t ht
    rw [Real.norm_eq_abs]
    rcases lt_or_ge l 2 with hl2 | hl2
    · simp only [M, hl2, ↓reduceIte]
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · simp only [gegenbauerPoly_zero, eval_one, mul_one]
        dsimp [c₀]; linarith [mul_nonneg (abs_nonneg (gegenbauerFourierCoeff lam 1 u))
          (mul_nonneg two_pos.le (abs_nonneg lam))]
      · simp only [gegenbauerPoly_one, eval_mul, eval_C, eval_X, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have ht1 : |t| ≤ 1 := abs_le.mpr ht
        have h2 : |gegenbauerFourierCoeff lam 1 u| * (2 * |lam| * |t|) ≤
            |gegenbauerFourierCoeff lam 1 u| * (2 * |lam|) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ht1) (abs_nonneg _)
        dsimp [c₀]; linarith [abs_nonneg (gegenbauerFourierCoeff lam 0 u)]
    · simp only [M, show ¬l < 2 by omega, ↓reduceIte, inv_pow, ← div_eq_mul_inv]
      exact hdecay hu_smooth hu_bound l hl2 t ht
  have hsummable : ∀ t ∈ Icc (-1 : ℝ) 1,
      Summable (fun l : ℕ ↦ gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) :=
    fun t ht ↦ Summable.of_norm_bounded hM_sum (fun l ↦ hterm_le l t ht)
  let v : ℝ → ℝ := fun t ↦
    ∑' l : ℕ, gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t
  have hv_cont : ContinuousOn v (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum
      (fun l ↦ (continuous_const.mul (gegenbauerPoly ℝ lam l).continuous).continuousOn)
      hM_sum hterm_le
  have hint_weight_mul : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc (-1 : ℝ) 1) →
      IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_mul_gegenbauerWeight hlam1
  have horth : ∀ m : ℕ,
      ∫ t in (-1 : ℝ)..1,
        (v t - u t) * (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) = 0 := by
    intro m
    let w : ℝ → ℝ := fun t ↦ (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)
    have hw_int : IntegrableOn (fun t ↦ ‖w t‖) (Ioc (-1 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (hint_weight_mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).norm
    have hF_int : ∀ l : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t)
        volume (-1) 1 := fun l ↦
      (hint_weight_mul (((continuous_const (y := gegenbauerFourierCoeff lam l u)).mul
        (gegenbauerPoly ℝ lam l).continuous).mul
        (gegenbauerPoly ℝ lam m).continuous).continuousOn).congr fun t _ ↦ by
          simp only [Pi.mul_apply, w]; ring
    have hv_int : ∫ t in (-1 : ℝ)..1, v t * w t =
        ∫ t in (-1 : ℝ)..1, u t * w t := by
      have hcongr : ∫ t in (-1 : ℝ)..1, v t * w t =
          ∫ t in (-1 : ℝ)..1,
            ∑' l : ℕ, (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        dsimp only [v]
        rw [← (hsummable t ht).hasSum.mul_right (w t) |>.tsum_eq]
      have htsum_int :
          ∫ t in (-1 : ℝ)..1,
            ∑' l : ℕ, (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t =
          ∑' l : ℕ, ∫ t in (-1 : ℝ)..1,
            (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t := by
        have hIoc : ∀ l, IntegrableOn (fun t ↦
            (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t)
            (Ioc (-1 : ℝ) 1) volume := fun l ↦
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
            (hF_int l)
        have hsum_norm : Summable fun l ↦ ∫ t in Ioc (-1 : ℝ) 1,
            ‖(gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t‖ := by
          refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            (fun l ↦ ?_) (hM_sum.mul_right (∫ t in Ioc (-1 : ℝ) 1, ‖w t‖))
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hIoc l).norm (hw_int.const_mul (M l)) measurableSet_Ioc
            fun t ht ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hterm_le l t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
        simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact (MeasureTheory.integral_tsum_of_summable_integral_norm hIoc hsum_norm).symm
      rw [hcongr, htsum_int]
      have hterm_int : ∀ l : ℕ,
          ∫ t in (-1 : ℝ)..1,
            (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t =
          if l = m then ∫ t in (-1 : ℝ)..1, u t * w t else 0 := by
        intro l
        have hlin : ∫ t in (-1 : ℝ)..1,
              (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t =
            gegenbauerFourierCoeff lam l u *
              ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
                (gegenbauerPoly ℝ lam l).eval t * (gegenbauerPoly ℝ lam m).eval t := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [w]; ring
        rw [hlin]
        split_ifs with hlm
        · subst hlm
          have hsq_congr : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
                (gegenbauerPoly ℝ lam l).eval t * (gegenbauerPoly ℝ lam l).eval t =
              ∫ t in (-1 : ℝ)..1,
                (1 - t ^ 2) ^ (lam - 1 / 2) * ((gegenbauerPoly ℝ lam l).eval t) ^ 2 :=
            intervalIntegral.integral_congr fun t _ ↦ by rw [sq]; ring
          rw [hsq_congr, integral_gegenbauerPoly_sq_of_ne_zero hlam1 hlam2.ne l,
            gegenbauerFourierCoeff_def, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (gegenbauerNormConst_pos_of_ne_zero hlam1 hlam2.ne l).ne', one_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [w]; ring
        · rw [integral_gegenbauerPoly_mul_eq_zero_of_ne_zero hlam1 hlm, mul_zero]
      simp_rw [hterm_int]
      rw [tsum_eq_single m (fun l hlm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hlm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hdiff_int1 : IntervalIntegrable (fun t : ℝ ↦ v t * w t) volume (-1) 1 :=
      (hint_weight_mul (hv_cont.mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr
        fun t _ ↦ by simp only [Pi.mul_apply, w]; ring
    have hdiff_int2 : IntervalIntegrable (fun t : ℝ ↦ u t * w t) volume (-1) 1 :=
      (hint_weight_mul
        (hu_smooth.continuousOn.mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr
          fun t _ ↦ by simp only [Pi.mul_apply, w]; ring
    have hsub := intervalIntegral.integral_sub hdiff_int1 hdiff_int2
    rw [hv_int, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [w]; ring
  have horth_jacobi : ∀ m : ℕ,
      ∫ t in (-1 : ℝ)..1,
        (v t - u t) * (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) m).eval t *
          jacobiWeight (lam - 1 / 2) (lam - 1 / 2) t = 0 := by
    intro m
    have hm_eq := gegenbauerPoly_eq_C_mul_ultrasphericalPoly hlam1 m
    rw [ultrasphericalPoly_def, one_div] at hm_eq
    let cm : ℝ := Ring.choose ((m : ℝ) + 2 * lam - 1) m / Ring.choose ((m : ℝ) + lam - 2⁻¹) m
    have hnum_ne : Ring.choose ((m : ℝ) + 2 * lam - 1) m ≠ 0 := by
      rw [← eval_one_gegenbauerPoly ℝ lam m,
        eval_one_gegenbauerPoly_eq_gamma_of_ne_zero hlam1 hlam2.ne m]
      have hΓ2 : Real.Gamma (2 * lam) ≠ 0 := by
        intro h0
        have h1 := Real.Gamma_add_one (mul_ne_zero two_ne_zero hlam2.ne)
        have hpos1 : 0 < Real.Gamma (2 * lam + 1) := Real.Gamma_pos_of_pos (by linarith)
        rw [h0, mul_zero] at h1; linarith
      have hΓm2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simpa using hΓ2
        · have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hm0)
          exact (Real.Gamma_pos_of_pos (by linarith)).ne'
      exact div_ne_zero hΓm2 (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero) hΓ2)
    have hden_pos : 0 < Ring.choose ((m : ℝ) + lam - 2⁻¹) m := by
      rw [show (m : ℝ) + lam - 2⁻¹ = (m : ℝ) + (lam + 1 / 2) - 1 by ring]
      exact gegenbauerCoeff_pos (by linarith) m
    have hcm_ne : cm ≠ 0 := div_ne_zero hnum_ne hden_pos.ne'
    have hmul_zero :
        cm * ∫ t in (-1 : ℝ)..1, (v t - u t) *
            (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) m).eval t *
            jacobiWeight (lam - 1 / 2) (lam - 1 / 2) t = 0 := by
      rw [← intervalIntegral.integral_const_mul]
      calc ∫ t in (-1 : ℝ)..1, cm * ((v t - u t) *
              (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) m).eval t *
              jacobiWeight (lam - 1 / 2) (lam - 1 / 2) t)
          = ∫ t in (-1 : ℝ)..1,
              (v t - u t) * (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
            rw [hm_eq, eval_mul, eval_C, jacobiWeight_def,
              show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
              Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
            simp only [cm, one_div]; ring
        _ = 0 := horth m
    exact (mul_eq_zero.mp hmul_zero).resolve_left hcm_ne
  have hmem : MemLp (fun t ↦ v t - u t) 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) := by
    have hdiff_cont : ContinuousOn (fun t ↦ v t - u t) (Icc (-1 : ℝ) 1) :=
      hv_cont.sub hu_smooth.continuousOn
    rw [memLp_two_jacobiMeasure_iff (lam - 1 / 2) (lam - 1 / 2)
      ((hdiff_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
    have hint := intervalIntegrable_jacobiWeight_mul (by linarith : -1 < lam - 1 / 2)
      (by linarith : -1 < lam - 1 / 2) (hdiff_cont.pow 2)
    have hint' : IntegrableOn (fun t : ℝ ↦ jacobiWeight (lam - 1 / 2) (lam - 1 / 2) t *
        (v t - u t) ^ 2) (Ioc (-1 : ℝ) 1) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        hint).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
      rw [jacobiWeight_def]; simp
    exact hint'.mono_set Ioo_subset_Ioc_self
  have hae := ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
    (by linarith) (by linarith) hmem horth_jacobi
  have hae_Icc : (fun t ↦ v t - u t) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] 0 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have heqOn : EqOn (fun t ↦ v t - u t) 0 (Icc (-1 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae_Icc
      (hv_cont.sub hu_smooth.continuousOn) continuousOn_const
      (closure_interior_Icc (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset
  have hvx : v x = u x := sub_eq_zero.mp (heqOn hx)
  rw [← hvx]
  exact (hsummable x hx).hasSum

/-- **Proposition A.1** (eqs. `(A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1288–1327`) for `-1/2 < λ <
0`:
for fixed `-1/2 < lam < 0`, `1 ≤ δ`, and `0 < C_δ`, there exists `C > 0` depending only on
`lam`, `δ`, `C_δ` such that for any smooth `u : ℝ → ℝ` on `[-1, 1]` satisfying the Gottlieb–Shu
derivative bound `|iteratedDeriv k u x| ≤ C_δ * k! / δ ^ k` on `[-1, 1]`, all `n ≥ 1` and
`x ∈ [-1, 1]` satisfy `|(π_n^λ u)(x) - u(x)| ≤ C * (n ^ λ / (2 * δ) ^ n)`. -/
theorem gegenbauer_expansion_error_of_deriv_bound_neg {lam δ C_δ : ℝ}
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
        |(gegenbauerPartialSum lam n u).eval x - u x| ≤ C * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
  let ρ₀ : ℝ := (3 * δ + Real.sqrt (δ ^ 2 + 1)) / 2
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have hρ₀_gt : 2 * δ < ρ₀ := by
    have : δ < Real.sqrt (δ ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
    dsimp [ρ₀]; linarith
  have hρ₀_1 : 1 < ρ₀ := by linarith
  have hρ₀_pos : 0 < ρ₀ := zero_lt_one.trans hρ₀_1
  obtain ⟨C_t, hCt_pos, hdecay⟩ := abs_gegenbauerFourierCoeff_mul_poly_le_neg hlam1 hlam2 hδ hCδ
  let q : ℝ := 2 * δ / ρ₀
  have hq_pos : 0 < q := div_pos (by positivity) hρ₀_pos
  have hq_lt : q < 1 := (div_lt_one hρ₀_pos).mpr hρ₀_gt
  have hlim_pow : Tendsto (fun n : ℕ ↦ (n : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa using tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos hq_pos] : |q| < 1)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-lam) * q ^ n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim_pow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -lam ≤ 1)
    rw [Real.rpow_one] at hpow
    exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hq_pos.le n)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  let B : ℝ := Finset.sup' (Finset.range (N₀ + 1)) Finset.nonempty_range_add_one
    (fun n : ℕ ↦ (n : ℝ) ^ (-lam) * q ^ n) ⊔ 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB_bd : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-lam) * q ^ n ≤ B := fun n _ ↦ by
    by_cases hn : n < N₀ + 1
    · exact (Finset.le_sup' (fun m : ℕ ↦ (m : ℝ) ^ (-lam) * q ^ m) (Finset.mem_range.mpr hn)).trans
        (le_max_left _ _)
    · have hd := hN₀ n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd.le.trans (le_max_right _ _)
  let C_bd : ℝ := (C_t / (ρ₀ - 1)) * B
  have hCbd_pos : 0 < C_bd := mul_pos (div_pos hCt_pos (sub_pos.mpr hρ₀_1)) hB_pos
  refine ⟨C_bd, hCbd_pos, fun {u} hu_smooth hu_bound n hn x hx ↦ ?_⟩
  have hsum := hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly_neg hlam1 hlam2 hδ hCδ
    hu_smooth hu_bound hx
  have hsplit := hsum.summable.sum_add_tsum_nat_add (n + 1)
  rw [hsum.tsum_eq] at hsplit
  have hpart : (gegenbauerPartialSum lam n u).eval x =
      ∑ l ∈ Finset.range (n + 1),
        gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval x := by
    have hmap := map_sum (evalRingHom x)
      (fun l ↦ Polynomial.C (gegenbauerFourierCoeff lam l u) * gegenbauerPoly ℝ lam l)
      (Finset.range (n + 1))
    simp only [coe_evalRingHom, eval_mul, eval_C] at hmap
    rwa [gegenbauerPartialSum_def]
  have herr : (gegenbauerPartialSum lam n u).eval x - u x =
      -(∑' k : ℕ, gegenbauerFourierCoeff lam (k + (n + 1)) u *
        (gegenbauerPoly ℝ lam (k + (n + 1))).eval x) := by linarith
  rw [herr, abs_neg]
  have hmaj_sum : Summable (fun k : ℕ ↦ (C_t / ρ₀ ^ (n + 1)) * (ρ₀⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρ₀_pos.le)
      (inv_lt_one_of_one_lt₀ hρ₀_1)).mul_left _
  have hterm : ∀ k : ℕ,
      ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
          (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖ ≤
        (C_t / ρ₀ ^ (n + 1)) * (ρ₀⁻¹) ^ k := by
    intro k
    rw [Real.norm_eq_abs]
    have hdec := hdecay hu_smooth hu_bound (k + (n + 1)) (by omega) x hx
    change |gegenbauerFourierCoeff lam (k + (n + 1)) u *
        (gegenbauerPoly ℝ lam (k + (n + 1))).eval x| ≤ C_t / ρ₀ ^ (k + (n + 1)) at hdec
    refine hdec.trans_eq ?_
    rw [show k + (n + 1) = (n + 1) + k by omega, pow_add, inv_pow]
    field_simp [(pow_pos hρ₀_pos (n + 1)).ne', (pow_pos hρ₀_pos k).ne']
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
        (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj_sum
  have htsum_le :
      ‖∑' k : ℕ, gegenbauerFourierCoeff lam (k + (n + 1)) u *
          (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖ ≤
        (C_t / (ρ₀ - 1)) / ρ₀ ^ n := by
    calc ‖∑' k : ℕ, gegenbauerFourierCoeff lam (k + (n + 1)) u *
            (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖
        ≤ ∑' k : ℕ, ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
            (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (C_t / ρ₀ ^ (n + 1)) * (ρ₀⁻¹) ^ k :=
          hsum_norm.tsum_le_tsum hterm hmaj_sum
      _ = (C_t / ρ₀ ^ (n + 1)) * (1 - ρ₀⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (inv_nonneg.mpr hρ₀_pos.le)
            (inv_lt_one_of_one_lt₀ hρ₀_1)]
      _ = (C_t / (ρ₀ - 1)) / ρ₀ ^ n := by
          rw [pow_succ]
          have h1m : 1 - ρ₀⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ₀_1)).ne'
          field_simp [hρ₀_pos.ne', (pow_pos hρ₀_pos n).ne', (sub_pos.mpr hρ₀_1).ne', h1m]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_id : (ρ₀ ^ n)⁻¹ = (q ^ n * (n : ℝ) ^ (-lam)) * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
    have hrpow_mul : (n : ℝ) ^ (-lam) * (n : ℝ) ^ lam = 1 := by
      rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
    have hq_id : q ^ n * ((2 * δ) ^ n)⁻¹ = (ρ₀ ^ n)⁻¹ := by
      dsimp [q]; rw [div_pow]
      field_simp [(pow_pos hρ₀_pos n).ne', (pow_pos (by positivity : (0 : ℝ) < 2 * δ) n).ne']
    calc (ρ₀ ^ n)⁻¹ = (q ^ n * ((2 * δ) ^ n)⁻¹) * ((n : ℝ) ^ (-lam) * (n : ℝ) ^ lam) := by
          rw [hq_id, hrpow_mul, mul_one]
      _ = (q ^ n * (n : ℝ) ^ (-lam)) * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by ring
  rw [← Real.norm_eq_abs]
  refine htsum_le.trans ?_
  rw [div_eq_mul_inv, hrpow_id]
  calc (C_t / (ρ₀ - 1)) * ((q ^ n * (n : ℝ) ^ (-lam)) * ((n : ℝ) ^ lam / (2 * δ) ^ n))
      = (C_t / (ρ₀ - 1)) * ((n : ℝ) ^ (-lam) * q ^ n) * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by ring
    _ ≤ (C_t / (ρ₀ - 1)) * B * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
        gcongr; exact hB_bd n hn
    _ = C_bd * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by dsimp [C_bd]

/-- **Unified Proposition A.1** (eqs. `(A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1288–1327`): for
every `λ > -1/2`
(`λ ≠ 0`), `1 ≤ δ`, and `0 < C_δ`, there exists `C > 0` depending only on `λ`, `δ`, and `C_δ`
such that for any smooth `u : ℝ → ℝ` on `[-1, 1]` satisfying the Gottlieb–Shu derivative bound
`|iteratedDeriv k u x| ≤ C_δ * k! / δ ^ k` on `[-1, 1]`, all `n ≥ 1` and `x ∈ [-1, 1]` satisfy
`|(π_n^λ u)(x) - u(x)| ≤ C * (n ^ λ / (2 * δ) ^ n)`. -/
theorem gegenbauer_expansion_error_of_deriv_bound_all {lam δ C_δ : ℝ}
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
        |(gegenbauerPartialSum lam n u).eval x - u x| ≤ C * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact gegenbauer_expansion_error_of_deriv_bound_neg hlam hlt hδ hCδ
  · exact gegenbauer_expansion_error_of_deriv_bound hgt hδ hCδ

end NegativeParamPropA1

end Papers.arxiv_1109_5509
