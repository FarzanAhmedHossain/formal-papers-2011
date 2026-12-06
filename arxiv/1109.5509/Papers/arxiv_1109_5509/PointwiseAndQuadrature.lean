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

public import Papers.arxiv_1109_5509.GaussLobattoError
public import Papers.arxiv_1109_5509.OrthogonalityAndContour
public import Papers.arxiv_1109_5509.PointwiseBounds

import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_1109_5509.HermiteContour

/-!
# Pointwise Interior Bounds and Gegenbauer–Gauss-Type Quadrature Errors

Formalizes Remarks 4.1 (eqs. `(4.8)–(4.9)`), 4.3 (interior pointwise estimate),
and Section 4.3 quadrature error analysis (eqs. `(4.24)–(4.25)`) of Xie, Wang, and Zhao
(`arXiv:1109.5509`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.abs_gegenbauerPoly_eval_le_pointwise`:
  interior pointwise Gegenbauer bound `(4.8)` (`0 < λ`, `|x| < 1`).
* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_pointwise`,
  `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_pointwise_eventually`,
  `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_pointwise_const`:
  interior pointwise Gegenbauer–Gauss interpolation bounds `(4.9)`.
* `Papers.arxiv_1109_5509.gegenbauerGaussLobattoInterp_error_pointwise`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoInterp_error_pointwise_eventually`:
  interior pointwise Gegenbauer–Gauss–Lobatto interpolation bounds (Remark 4.3).
* `Papers.arxiv_1109_5509.gegenbauerQuadWeight`,
  `Papers.arxiv_1109_5509.gegenbauerGaussWeight`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoWeight`,
  `Papers.arxiv_1109_5509.gegenbauerGaussQuad_eq_sum`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoQuad_eq_sum`:
  interpolatory quadrature weight representations `(4.24)`.
* `Papers.arxiv_1109_5509.integral_one_sub_sq_rpow_eq_gegenbauerNormConst_zero`,
  `Papers.arxiv_1109_5509.abs_integral_sub_mul_weight_le_normConst_zero`,
  `Papers.arxiv_1109_5509.gegenbauerGaussQuad_error_pos`,
  `Papers.arxiv_1109_5509.gegenbauerGaussQuad_error_neg`,
  `Papers.arxiv_1109_5509.gegenbauerGaussLobattoQuad_error`:
  quadrature error bound `(4.25)` and exponential convergence corollaries.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Remark 4.1 (`eqs. (4.8)–(4.9)`, `ExpConv-arXiv-Sept2011.tex:967–975`):
    `abs_gegenbauerPoly_eval_le_pointwise`, `gegenbauerGaussInterp_error_pointwise`,
    `gegenbauerGaussInterp_error_pointwise_eventually`,
    `gegenbauerGaussInterp_error_pointwise_const`.
  - Remark 4.3 (`ExpConv-arXiv-Sept2011.tex:1150–1152`):
    `gegenbauerGaussLobattoInterp_error_pointwise`,
    `gegenbauerGaussLobattoInterp_error_pointwise_eventually`.
  - Section 4.3 (`eqs. (4.24)–(4.25)`, `ExpConv-arXiv-Sept2011.tex:1159–1168`):
    `gegenbauerGaussQuad_eq_sum`, `gegenbauerGaussLobattoQuad_eq_sum`,
    `abs_integral_sub_mul_weight_le_normConst_zero`, `gegenbauerGaussQuad_error_pos`,
    `gegenbauerGaussQuad_error_neg`, `gegenbauerGaussLobattoQuad_error`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section Helpers

private lemma tendsto_c_ratio_seq' {A B : ℕ → ℝ} (K1 : ℝ) (hK1 : 0 < K1) (N0 : ℕ)
    (hA_pos : ∀ n, N0 ≤ n → 0 < A n) (hB_pos : ∀ n, N0 ≤ n → 0 < B n)
    (hA_lim : Tendsto A atTop (𝓝 1))
    (hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n) :
    let c : ℕ → ℝ := fun n ↦ if n < N0 then K1 else max (A n) 1 / min (B n) 1
    (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧ ∀ n, N0 ≤ n → A n / B n ≤ c n := by
  intro c
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    dsimp [c]; split_ifs with h0
    · exact hK1
    · have hn0 : N0 ≤ n := le_of_not_gt h0
      exact div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (lt_min (hB_pos n hn0) one_pos)
  have hB_lim : Tendsto (fun n ↦ min (B n) 1) atTop (𝓝 1) :=
    tendsto_min_one_of_eventually_one_sub_le hB_ev
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hA_lim.max_left.div hB_lim one_ne_zero
      simpa only [div_one] using h0
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop N0] with n hn
    simp [c, not_lt.mpr hn]
  refine ⟨hc_pos, hc_lim, fun n hn ↦ ?_⟩
  have hmin_pos : 0 < min (B n) 1 := lt_min (hB_pos n hn) one_pos
  have hc_eq : c n = max (A n) 1 / min (B n) 1 := by simp [c, not_lt.mpr hn]
  rw [hc_eq]
  exact div_le_div₀ (le_trans (hA_pos n hn).le (le_max_left _ _)) (le_max_left _ _)
    hmin_pos (min_le_left _ _)

private lemma tendsto_nat_div_add_const (s : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + s)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 + s / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul s)
  have h1 : Tendsto (fun n : ℕ ↦ (1 + s / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h0.inv₀ one_ne_zero
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil |s| + 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hns : |s| < (n : ℝ) :=
    (Nat.le_ceil |s|).trans_lt (by exact_mod_cast (by omega : Nat.ceil |s| < n))
  have hden : (n : ℝ) + s ≠ 0 := by linarith [neg_abs_le s]
  field_simp [hn_pos.ne', hden]

private lemma tendsto_nat_sub_div_rpow_one (k : ℕ) (p : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ p) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (k : ℝ))
  have h1 : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Nat.cast_sub (by omega : k ≤ n)]
    field_simp [hn_pos.ne']
  simpa using h1.rpow_const (Or.inl one_ne_zero)

private lemma ellipse_dist_denom_eq' {ρ : ℝ} (hρ : 1 < ρ) :
    ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ ∧ ρ + ρ⁻¹ - 2 = (1 - ρ⁻¹) ^ 2 * ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨by field_simp [hρ0.ne']; ring, by field_simp [hρ0.ne']; ring⟩

private lemma lobattoMinMod_pos_and_lb {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    let m_Q := if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else
      ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)
    0 < m_Q ∧ ∀ z ∈ bernsteinEllipseBoundary ρ,
      m_Q ≤ ‖((gegenbauerLobattoNodal lam n).map (algebraMap ℝ ℂ)).eval z‖ := by
  intro m_Q
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have hq : 0 < (ρ - ρ⁻¹) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hρinv)) (by norm_num)
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    refine ⟨by simp [m_Q, hq], fun z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
    simpa [m_Q, gegenbauerLobattoNodal_def, norm_sub_rev] using
      (norm_joukowsky_sq_sub_one_bounds hρ hw).1
  · have hm := (gegenbauerMinMod_spec hρ (by linarith) (by linarith : lam + 1 ≠ 0) (n - 2)).1
    refine ⟨by simp [m_Q, hn1, mul_pos hq hm], fun z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
    simpa [m_Q, hn1] using gegenbauerLobattoMinMod_ge hρ hlam (by omega) hw

private lemma lobatto_gegenbauerMinMod_ratio_ev {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam) :
    ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop,
      1 - η ≤ gegenbauerMinMod ρ (lam + 1) (n - 2) /
        ((n : ℝ) ^ lam * ρ ^ (n - 1) / Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1))) := by
  intro η hη0 hη1
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlam1 : 0 < lam + 1 := by linarith
  have hΓ1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos hlam1
  let η₁ : ℝ := η / 3
  have hη₁_nn : 0 ≤ 1 - η₁ := by dsimp [η₁]; linarith
  have h1 := gegenbauerMinMod_ratio_eventually_ge hρ (by linarith) (by linarith : lam + 1 ≠ 0) η₁
    (by positivity) (by dsimp [η₁]; linarith)
  have hdiv : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ lam) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 + (2 : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ))
    have hq : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hq_inv : Tendsto (fun m : ℕ ↦ (1 + (2 : ℝ) / (m : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using hinv.inv₀ one_ne_zero
      refine hq_inv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
      push_cast; field_simp [hm0]
    simpa using hq.rpow_const (Or.inl one_ne_zero)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp hdiv) η₁ (by positivity)
  have h3 : ∀ᶠ m : ℕ in atTop, 1 - η ≤ gegenbauerMinMod ρ (lam + 1) m /
      (((m + 2 : ℕ) : ℝ) ^ lam * ρ ^ (m + 1) / Real.Gamma (lam + 1) *
        (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1))) := by
    filter_upwards [h1, eventually_ge_atTop (max M2 1)] with m hm1 hmM
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hmM)
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hd := hM2 m (le_of_max_le_left hmM)
    rw [Real.dist_eq, abs_lt] at hd
    have hrew :
        gegenbauerMinMod ρ (lam + 1) m /
          (((m + 2 : ℕ) : ℝ) ^ lam * ρ ^ (m + 1) / Real.Gamma (lam + 1) *
            (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1))) =
        (gegenbauerMinMod ρ (lam + 1) m /
          ((m : ℝ) ^ ((lam + 1) - 1) * ρ ^ (m + 1) / |Real.Gamma (lam + 1)| *
            (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) * ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) ^ lam := by
      rw [abs_of_pos hΓ1, show (lam + 1) - 1 = lam by ring, Real.div_rpow hm0.le hm2_pos.le]
      field_simp [hΓ1.ne', (Real.rpow_pos_of_pos hm0 lam).ne',
        (Real.rpow_pos_of_pos hm2_pos lam).ne', (pow_pos hρ0 (m + 1)).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne']
    have hsimp := hm1; simp only [hlam1, ↓reduceIte] at hsimp
    have hsq : 1 - η ≤ (1 - η₁) * (1 - η₁) := by dsimp [η₁]; nlinarith [sq_nonneg η]
    exact hsq.trans (hrew ▸ mul_le_mul hsimp (by linarith [hd.1]) hη₁_nn (hη₁_nn.trans hsimp))
  obtain ⟨M, hM⟩ := eventually_atTop.mp h3
  rw [eventually_atTop]
  exact ⟨M + 2, fun n hn ↦ by
    simpa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] using
      hM (n - 2) (by omega)⟩

private lemma intervalIntegrable_mul_gegenbauerWeight {lam : ℝ} (hlam : -1 / 2 < lam)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ f t * (1 - t ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul (by linarith : -1 < lam - 1 / 2)
    (by linarith : -1 < lam - 1 / 2) hf).congr fun t ht ↦ ?_
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]
  ring

end Helpers

section Remark41Pointwise

/-- **Remark 4.1 pointwise Gegenbauer bound** (eq. `(4.8)`, `ExpConv-arXiv-Sept2011.tex:967–970`):
for `0 < λ`, there is a positive sequence `c n → 1` such that for all `n ≥ 1` and `x ∈ (-1, 1)`,
`|C_{n+1}^λ(x)| ≤ c n * (2^{1 - λ} √(e(2 + √2 λ)) / Γ(λ)) n^{λ - 1} (1 - x^2)^{-λ/2}`. -/
theorem abs_gegenbauerPoly_eval_le_pointwise {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
        |(gegenbauerPoly ℝ lam (n + 1)).eval x| ≤
          c n * (2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) /
            Real.Gamma lam) * (n : ℝ) ^ (lam - 1) * (1 - x ^ 2) ^ (-lam / 2) := by
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℕ → ℝ := fun n ↦
    if n = 0 then 1
    else Real.sqrt ((Real.Gamma (2 * lam) * (gegenbauerPoly ℝ lam (n + 1)).eval 1 /
      (n : ℝ) ^ (2 * lam - 1)) * ((n : ℝ) / ((n : ℝ) + 1 + lam)))
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    dsimp [c]; split_ifs with h0
    · exact one_pos
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_iff_ne_zero.mpr h0)
      have hev := eval_one_gegenbauerPoly_pos hlam (n + 1)
      exact Real.sqrt_pos.mpr (by positivity)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hA : Tendsto (fun n : ℕ ↦
        Real.Gamma (2 * lam) * (gegenbauerPoly ℝ lam (n + 1)).eval 1 /
          (n : ℝ) ^ (2 * lam - 1)) atTop (𝓝 1) := by
      refine (eval_one_gegenbauerPoly_asymptotic hlam).congr fun n ↦ ?_
      rw [div_div_eq_mul_div, mul_comm]
    have hprod : Tendsto (fun n : ℕ ↦
        Real.sqrt ((Real.Gamma (2 * lam) * (gegenbauerPoly ℝ lam (n + 1)).eval 1 /
          (n : ℝ) ^ (2 * lam - 1)) * ((n : ℝ) / ((n : ℝ) + 1 + lam)))) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hA.mul (tendsto_nat_div_add_const (1 + lam))))
      simpa only [Function.comp_def, add_assoc, mul_one, Real.sqrt_one] using h1
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [c, Nat.pos_iff_ne_zero.mp hn]
  refine ⟨c, hc_pos, hc_lim, fun n hn x hx ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hw := weighted_gegenbauerPoly_sq_le hlam (n + 1) (Ioo_subset_Icc_self hx)
  have heval1 := eval_one_gegenbauerPoly_eq_gamma hlam (n + 1)
  have hnorm_eq : gegenbauerNormConst lam (n + 1) =
      Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * Real.Gamma (2 * lam) *
        (gegenbauerPoly ℝ lam (n + 1)).eval 1 / (((n : ℝ) + 1 + lam) * (Real.Gamma lam) ^ 2) := by
    rw [gegenbauerNormConst_def, heval1]
    have hkf : (((n + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    push_cast
    field_simp [hkf, hΓ2lam.ne', hΓlam.ne', (by positivity : (n : ℝ) + 1 + lam ≠ 0)]
  have hc_sq : (c n) ^ 2 = (Real.Gamma (2 * lam) * (gegenbauerPoly ℝ lam (n + 1)).eval 1 /
      (n : ℝ) ^ (2 * lam - 1)) * ((n : ℝ) / ((n : ℝ) + 1 + lam)) := by
    simp only [c, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
    have hev := eval_one_gegenbauerPoly_pos hlam (n + 1)
    exact Real.sq_sqrt (by positivity)
  have h2pow : ((2 : ℝ) ^ (1 - lam)) ^ 2 = 2 * (2 : ℝ) ^ (1 - 2 * lam) := by
    calc ((2 : ℝ) ^ (1 - lam)) ^ 2 = (2 : ℝ) ^ ((1 - lam) * (2 : ℕ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - lam)) 2, ← Real.rpow_mul two_pos.le]
      _ = (2 : ℝ) ^ (1 + (1 - 2 * lam)) := by congr 1; push_cast; ring
      _ = 2 * (2 : ℝ) ^ (1 - 2 * lam) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have hnpow : ((n : ℝ) ^ (lam - 1)) ^ 2 * (n : ℝ) = (n : ℝ) ^ (2 * lam - 1) := by
    calc ((n : ℝ) ^ (lam - 1)) ^ 2 * (n : ℝ) =
          (n : ℝ) ^ ((lam - 1) * (2 : ℕ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (lam - 1)) 2, ← Real.rpow_mul hn_pos.le,
            Real.rpow_one]
      _ = (n : ℝ) ^ (2 * lam - 1) := by rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
  have hxp_inv : ((1 - x ^ 2) ^ lam)⁻¹ = ((1 - x ^ 2) ^ (-lam / 2)) ^ 2 := by
    calc ((1 - x ^ 2) ^ lam)⁻¹ = (1 - x ^ 2) ^ (-lam) := (Real.rpow_neg hx1.le lam).symm
      _ = (1 - x ^ 2) ^ ((-lam / 2) * (2 : ℕ)) := by congr 1; push_cast; ring
      _ = ((1 - x ^ 2) ^ (-lam / 2)) ^ 2 := by
          rw [Real.rpow_mul hx1.le, Real.rpow_natCast]
  have hrad : 0 ≤ Real.exp 1 * (2 + Real.sqrt 2 * lam) := by positivity
  let Rhs : ℝ := c n * (2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) /
    Real.Gamma lam) * (n : ℝ) ^ (lam - 1) * (1 - x ^ 2) ^ (-lam / 2)
  have hRhs_nn : 0 ≤ Rhs := by
    have := (hc_pos n).le
    dsimp [Rhs]; positivity
  have hsq_eq : (2 * Real.exp 1 * (2 + Real.sqrt 2 * lam) / Real.pi *
        gegenbauerNormConst lam (n + 1)) / (1 - x ^ 2) ^ lam = Rhs ^ 2 := by
    dsimp [Rhs]
    rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hrad, hc_sq, h2pow, ← hxp_inv,
      hnorm_eq, ← hnpow]
    have hx_lam : (1 - x ^ 2) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hx1 lam).ne'
    have hn_rpow : (n : ℝ) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [Real.pi_pos.ne', hΓlam.ne', hx_lam, hn_pos.ne', hn_rpow,
      (by positivity : (n : ℝ) + 1 + lam ≠ 0)]
  have hsq_le : ((gegenbauerPoly ℝ lam (n + 1)).eval x) ^ 2 ≤ Rhs ^ 2 := by
    rw [← hsq_eq, le_div_iff₀ (Real.rpow_pos_of_pos hx1 lam), mul_comm _ ((1 - x ^ 2) ^ lam)]
    exact hw
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hRhs_nn)

/-- **Remark 4.1 pointwise Gegenbauer–Gauss error** (eq. `(4.9)`,
`ExpConv-arXiv-Sept2011.tex:967–975`, `c ≅ 1` sequence form): for `ρ > 1` and `λ > 0`, there is a
positive sequence
`c n → 1` independent of `u`, `M_ρ`, and `x` such that for all `n ≥ 1` and `x ∈ (-1, 1)`,
`|(u - I_n u)(x)| ≤ c n * D(ρ, λ, M_ρ) * (1 - x^2)^{-λ/2} / ρ^n`. -/
theorem gegenbauerGaussInterp_error_pointwise {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            c n * (M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
              ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  obtain ⟨c_pt, hc_pt_pos, hc_pt_lim, hc_pt_bd⟩ := abs_gegenbauerPoly_eval_le_pointwise hlam
  let B : ℕ → ℝ := fun n ↦ gegenbauerMinMod ρ lam n /
    ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / Real.Gamma lam * (1 + ρ⁻¹ ^ 2) ^ (-lam))
  have hB_pos : ∀ n, 1 ≤ n → 0 < B n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (gegenbauerMinMod_spec hρ (by linarith) hlam.ne' n).1 (by positivity)
  have hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n := by
    intro η hη0 hη1
    filter_upwards [gegenbauerMinMod_ratio_eventually_ge hρ (by linarith) hlam.ne' η hη0 hη1]
      with n hn
    simpa only [B, hlam, ↓reduceIte, abs_of_pos hΓlam] using hn
  obtain ⟨hc_pos, hc_lim, hAB⟩ := tendsto_c_ratio_seq' 1 one_pos 1 (fun n _ ↦ hc_pt_pos n) hB_pos
    hc_pt_lim hB_ev
  refine ⟨_, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := gegenbauerMinMod_spec hρ (by linarith) hlam.ne' n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_Icc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hmain := abs_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero (by linarith) hlam.ne' (n + 1))
    (injective_gegenbauerGaussNodes (by linarith) n)
    (gegenbauerGaussNodes_mem_Icc (by linarith) n)
    (eval_gegenbauerPoly_gegenbauerGaussNodes (by linarith) n) hm_pos hm_lb hM_ρ hu_ub hx_Icc
  change |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤ _ at hmain
  have hnum := hc_pt_bd n hn x hx
  have hden_eq : gegenbauerMinMod ρ lam n =
      B n * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / Real.Gamma lam * (1 + ρ⁻¹ ^ 2) ^ (-lam)) := by
    dsimp [B]; exact (div_mul_cancel₀ _ (by positivity)).symm
  have hdist_eq := (ellipse_dist_denom_eq' hρ).1
  have hdist_pos : 0 < ρ + ρ⁻¹ - 2 := by
    have := bernsteinDist_pos hρ; rw [bernsteinDist_def] at this; linarith
  have hstep1 : (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        (|(gegenbauerPoly ℝ lam (n + 1)).eval x| / gegenbauerMinMod ρ lam n) ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((c_pt n * (2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) /
          Real.Gamma lam) * (n : ℝ) ^ (lam - 1) * (1 - x ^ 2) ^ (-lam / 2)) /
          gegenbauerMinMod ρ lam n) := by gcongr
  have hident :
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((c_pt n * (2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) /
          Real.Gamma lam) * (n : ℝ) ^ (lam - 1) * (1 - x ^ 2) ^ (-lam / 2)) /
          gegenbauerMinMod ρ lam n) =
      (c_pt n / B n) * ((M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
        Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
        ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n)) := by
    rw [hden_eq, hdist_eq]
    have h1p : (1 + ρ⁻¹ ^ 2) ^ (-lam) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne'
    field_simp [(hB_pos n hn).ne', hΓlam.ne', hρ0.ne', (sub_pos.mpr hρ).ne',
      (Real.rpow_pos_of_pos hn_pos (lam - 1)).ne', h1p, (pow_pos hρ0 n).ne']
    simp only [pow_succ]; ring
  have hfac_nn : 0 ≤ (M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
      Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
      ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ _ := hmain.trans hstep1
    _ = (c_pt n / B n) * _ := hident
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hAB n hn) hfac_nn).trans_eq (by ring)

/-- **Remark 4.1 pointwise Gegenbauer–Gauss error** (eq. `(4.9)`,
`ExpConv-arXiv-Sept2011.tex:967–975`,
asymptotic `1 + η` form). -/
theorem gegenbauerGaussInterp_error_pointwise_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : 0 < lam) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            (1 + η) * (M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
              ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussInterp_error_pointwise hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn); rw [Real.dist_eq, abs_lt] at hd; linarith
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hfac_nn : 0 ≤ (M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
      Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
      ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ c n * (M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
            Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) :=
        hbound hU hρU hu hu_real hM_ρ hu_ub n (le_trans (le_max_right _ _) hn) x hx
    _ = c n * ((M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
          Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n)) := by ring
    _ ≤ (1 + η) * ((M_ρ * 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
          Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n)) := mul_le_mul_of_nonneg_right hcn hfac_nn
    _ = _ := by ring

/-- **Remark 4.1 pointwise Gegenbauer–Gauss error** (eq. `(4.9)`,
`ExpConv-arXiv-Sept2011.tex:967–975`,
global constant `D(ρ, λ)` form valid for all `n ≥ 1` and `|x| < 1`). -/
theorem gegenbauerGaussInterp_error_pointwise_const {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 0 < lam) :
    ∃ D > 0,
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            D * M_ρ * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  obtain ⟨c, hc_pos, hc_lim, hbound⟩ := gegenbauerGaussInterp_error_pointwise hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) 1 one_pos
  let C_c : ℝ := 2 + ∑ m ∈ Finset.range N0, c m
  have hCc_pos : 0 < C_c := by
    have hs : 0 ≤ ∑ m ∈ Finset.range N0, c m := Finset.sum_nonneg fun m _ ↦ (hc_pos m).le
    dsimp [C_c]; linarith
  have hc_le : ∀ n : ℕ, c n ≤ C_c := fun n ↦ by
    by_cases hn : N0 ≤ n
    · have hd := hN0 n hn; rw [Real.dist_eq, abs_lt] at hd
      have hs : 0 ≤ ∑ m ∈ Finset.range N0, c m := Finset.sum_nonneg fun m _ ↦ (hc_pos m).le
      dsimp [C_c]; linarith
    · push Not at hn
      have h1 : c n ≤ ∑ m ∈ Finset.range N0, c m :=
        Finset.single_le_sum (fun m _ ↦ (hc_pos m).le) (Finset.mem_range.mpr hn)
      dsimp [C_c]; linarith
  let K : ℝ := 2 ^ (1 - lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * lam)) *
    Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / ((ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨C_c * K, mul_pos hCc_pos hK_pos,
      fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hfac_nn : 0 ≤ M_ρ * K * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ c n * (M_ρ * K) * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by
        convert hbound hU hρU hu hu_real hM_ρ hu_ub n hn x hx using 2
        dsimp [K]; ring
    _ = c n * (M_ρ * K * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n)) := by ring
    _ ≤ C_c * (M_ρ * K * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n)) :=
        mul_le_mul_of_nonneg_right (hc_le n) hfac_nn
    _ = (C_c * K) * M_ρ * ((1 - x ^ 2) ^ (-lam / 2) / ρ ^ n) := by ring

end Remark41Pointwise

section Remark43Pointwise

/-- **Remark 4.3 pointwise interior Gegenbauer–Gauss–Lobatto error**
(`ExpConv-arXiv-Sept2011.tex:1150–1152`):
for `ρ > 1` and `-1/2 < λ`, there is a positive sequence `c n → 1` independent of `u`, `M_ρ`, and
`x` such that for all `n ≥ 1` and `x ∈ (-1, 1)`,
`|(u - I_n^{GGL} u)(x)| ≤ c n * D_GGL(ρ, λ, M_ρ) * (1 - x^2)^{(1 - λ)/2} / ρ^n`. -/
theorem gegenbauerGaussLobattoInterp_error_pointwise {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            c n * (4 * M_ρ * 2 ^ (-lam) *
              Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
              ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  have hlam1 : 0 < lam + 1 := by linarith
  have hΓ1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos hlam1
  obtain ⟨c_pt, hc_pt_pos, hc_pt_lim, hc_pt_bd⟩ := abs_gegenbauerPoly_eval_le_pointwise hlam1
  let K_base : ℝ := 4 * 2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
    Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
    ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))
  have hKb_pos : 0 < K_base := by dsimp [K_base]; positivity
  let m₁ : ℝ := (ρ - ρ⁻¹) ^ 2 / 4
  let m₂ : ℝ := ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) 0
  have hm₁_pos : 0 < m₁ := by
    simpa [m₁] using (lobattoMinMod_pos_and_lb hρ hlam (n := 1) le_rfl).1
  have hm₂_pos : 0 < m₂ := by
    simpa [m₂] using (lobattoMinMod_pos_and_lb hρ hlam (n := 2) (by omega)).1
  have hdist_pos : 0 < ρ + ρ⁻¹ - 2 := by
    have := bernsteinDist_pos hρ; rw [bernsteinDist_def] at this; linarith
  let K1 : ℝ := max (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base)
    (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 / K_base) + 1
  have hK1_pos : 0 < K1 := by
    have h0 : 0 ≤ Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base := by
      positivity
    dsimp [K1]; linarith [le_max_left
      (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base)
      (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 / K_base)]
  let A : ℕ → ℝ := fun n ↦ c_pt (n - 2) * (((n - 2 : ℕ) : ℝ) / (n : ℝ)) ^ lam
  let B : ℕ → ℝ := fun n ↦ gegenbauerMinMod ρ (lam + 1) (n - 2) /
    ((n : ℝ) ^ lam * ρ ^ (n - 1) / Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))
  have hA_pos : ∀ n, 3 ≤ n → 0 < A n := fun n hn ↦ by
    have : 0 < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos (hc_pt_pos (n - 2)) (Real.rpow_pos_of_pos (by positivity) _)
  have hB_pos : ∀ n, 3 ≤ n → 0 < B n := fun n hn ↦ by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact div_pos (gegenbauerMinMod_spec hρ (by linarith) (by linarith : lam + 1 ≠ 0) (n - 2)).1
      (by positivity)
  have hA_lim : Tendsto A atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ c_pt (n - 2)) atTop (𝓝 1) := by
      rw [← tendsto_add_atTop_iff_nat 2]
      simpa using hc_pt_lim
    simpa using h1.mul (tendsto_nat_sub_div_rpow_one 2 lam)
  obtain ⟨hc_pos, hc_lim, hAB⟩ := tendsto_c_ratio_seq' K1 hK1_pos 3 hA_pos hB_pos hA_lim
    (lobatto_gegenbauerMinMod_ratio_ev hρ hlam)
  refine ⟨_, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := lobattoMinMod_pos_and_lb hρ hlam hn
  have hx_Icc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hx1_le : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
  have hmain := abs_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerLobattoNodal hlam hn) (injective_gegenbauerGaussLobattoNodes hlam hn)
    (gegenbauerGaussLobattoNodes_mem_Icc hlam n) (eval_gegenbauerLobattoNodal_node hlam hn)
    hm_pos hm_lb hM_ρ hu_ub hx_Icc
  change |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤ _
    at hmain
  have hsmall_pow : 1 - x ^ 2 ≤ (1 - x ^ 2) ^ ((1 - lam) / 2) := by
    have he1 : (1 - x ^ 2) ^ ((1 + lam) / 2) ≤ 1 :=
      Real.rpow_le_one hx1.le hx1_le (by linarith)
    calc 1 - x ^ 2 = (1 - x ^ 2) ^ ((1 + lam) / 2 + (1 - lam) / 2) := by
          rw [show (1 + lam) / 2 + (1 - lam) / 2 = 1 by ring, Real.rpow_one]
      _ = (1 - x ^ 2) ^ ((1 + lam) / 2) * (1 - x ^ 2) ^ ((1 - lam) / 2) :=
          Real.rpow_add hx1 _ _
      _ ≤ 1 * (1 - x ^ 2) ^ ((1 - lam) / 2) :=
          mul_le_mul_of_nonneg_right he1 (Real.rpow_nonneg hx1.le _)
      _ = (1 - x ^ 2) ^ ((1 - lam) / 2) := one_mul _
  by_cases hn3 : n < 3
  · have hc_eq : (if n < 3 then K1 else max (A n) 1 / min (B n) 1) = K1 := by simp [hn3]
    rw [hc_eq]
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · have hQ1 : |(gegenbauerLobattoNodal lam 1).eval x| ≤ (1 - x ^ 2) ^ ((1 - lam) / 2) := by
        simpa [gegenbauerLobattoNodal_def, abs_of_pos hx1] using hsmall_pow
      have hK1_ge : Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base ≤ K1 := by
        dsimp [K1]; linarith [le_max_left
          (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base)
          (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 / K_base)]
      simp only [le_refl, ↓reduceIte] at hmain
      have hfac_nn1 : 0 ≤ M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 1) :=
        mul_nonneg (mul_nonneg hM_ρ hKb_pos.le)
          (div_nonneg (Real.rpow_nonneg hx1.le _) (pow_pos hρ0 1).le)
      calc |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam 1 (fun t ↦ (u t).re)).eval x|
          ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
              ((1 - x ^ 2) ^ ((1 - lam) / 2) / m₁) := by
            refine hmain.trans ?_; dsimp [m₁]; gcongr
        _ = (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base) *
              (M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 1)) := by
            rw [pow_one]; field_simp [hKb_pos.ne', hρ0.ne']
        _ ≤ K1 * (M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 1)) :=
            mul_le_mul_of_nonneg_right hK1_ge hfac_nn1
        _ = _ := by dsimp [K_base]; ring
    · have hQ2 : |(gegenbauerLobattoNodal lam 2).eval x| ≤
          2 * (lam + 1) * (1 - x ^ 2) ^ ((1 - lam) / 2) := by
        have hx_abs : |x| ≤ 1 := abs_le.mpr hx_Icc
        rw [gegenbauerLobattoNodal_def, eval_mul, eval_sub, eval_one, eval_pow, eval_X,
          show (2 : ℕ) - 1 = 1 by rfl, gegenbauerPoly_one, eval_mul, eval_C, eval_X, abs_mul,
          abs_of_pos hx1, abs_mul, abs_of_pos (by positivity : 0 < 2 * (lam + 1))]
        calc (1 - x ^ 2) * (2 * (lam + 1) * |x|)
            ≤ (1 - x ^ 2) * (2 * (lam + 1) * 1) := by gcongr
          _ = 2 * (lam + 1) * (1 - x ^ 2) := by ring
          _ ≤ 2 * (lam + 1) * (1 - x ^ 2) ^ ((1 - lam) / 2) := by gcongr
      have hK1_ge :
          Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 / K_base ≤
            K1 := by
        dsimp [K1]; linarith [le_max_right
          (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (1 / m₁) * ρ / K_base)
          (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 / K_base)]
      simp only [show ¬(2 : ℕ) ≤ 1 by omega, ↓reduceIte] at hmain
      have hfac_nn2 : 0 ≤ M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 2) :=
        mul_nonneg (mul_nonneg hM_ρ hKb_pos.le)
          (div_nonneg (Real.rpow_nonneg hx1.le _) (pow_pos hρ0 2).le)
      calc |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam 2 (fun t ↦ (u t).re)).eval x|
          ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
              (2 * (lam + 1) * (1 - x ^ 2) ^ ((1 - lam) / 2) / m₂) := by
            refine hmain.trans ?_; dsimp [m₂]; gcongr
        _ = (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2) * (2 * (lam + 1) / m₂) * ρ ^ 2 /
              K_base) * (M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 2)) := by
            field_simp [hKb_pos.ne', hρ0.ne']
        _ ≤ K1 * (M_ρ * K_base * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ 2)) :=
            mul_le_mul_of_nonneg_right hK1_ge hfac_nn2
        _ = _ := by dsimp [K_base]; ring
  · have hn3' : 3 ≤ n := le_of_not_gt hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hm2_pos' : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
    have hnum_le : |(gegenbauerLobattoNodal lam n).eval x| ≤
        A n * (2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) /
          Real.Gamma (lam + 1)) * (n : ℝ) ^ lam * (1 - x ^ 2) ^ ((1 - lam) / 2) := by
      have hC := hc_pt_bd (n - 2) (by omega) x hx
      rw [show (n - 2) + 1 = n - 1 by omega, show (1 : ℝ) - (lam + 1) = -lam by ring,
        show (lam + 1) - 1 = lam by ring] at hC
      have hpow_n : c_pt (n - 2) * ((n - 2 : ℕ) : ℝ) ^ lam = A n * (n : ℝ) ^ lam := by
        dsimp [A]
        rw [Real.div_rpow hm2_pos'.le hn_pos.le]
        field_simp [(Real.rpow_pos_of_pos hn_pos lam).ne']
      have hpow_x : (1 - x ^ 2) * (1 - x ^ 2) ^ (-(lam + 1) / 2) =
          (1 - x ^ 2) ^ ((1 - lam) / 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (1 - x ^ 2)]
        rw [← Real.rpow_add hx1]; congr 1; ring
      rw [gegenbauerLobattoNodal_def, eval_mul, eval_sub, eval_one, eval_pow, eval_X, abs_mul,
        abs_of_pos hx1]
      calc (1 - x ^ 2) * |(gegenbauerPoly ℝ (lam + 1) (n - 1)).eval x|
          ≤ (1 - x ^ 2) * (c_pt (n - 2) * (2 ^ (-lam) *
              Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) / Real.Gamma (lam + 1)) *
              ((n - 2 : ℕ) : ℝ) ^ lam * (1 - x ^ 2) ^ (-(lam + 1) / 2)) :=
            mul_le_mul_of_nonneg_left hC hx1.le
        _ = (c_pt (n - 2) * ((n - 2 : ℕ) : ℝ) ^ lam) *
              (2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) /
                Real.Gamma (lam + 1)) * ((1 - x ^ 2) * (1 - x ^ 2) ^ (-(lam + 1) / 2)) := by
            ring
        _ = _ := by rw [hpow_n, hpow_x]; ring
    have hmin_eq :
        (if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else
          ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)) =
        ((ρ - ρ⁻¹) ^ 2 / 4) * (B n * ((n : ℝ) ^ lam * ρ ^ (n - 1) / Real.Gamma (lam + 1) *
          (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) := by
      simp only [show ¬n ≤ 1 by omega, ↓reduceIte, B]
      rw [div_mul_cancel₀ _ (by positivity)]
    have hdist_eq := (ellipse_dist_denom_eq' hρ).2
    have hρ_pow : ρ * ρ ^ (n - 1) = ρ ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have hstep1 :
        (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
          (|(gegenbauerLobattoNodal lam n).eval x| /
            if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else
              ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)) ≤
        (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
          ((A n * (2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) /
            Real.Gamma (lam + 1)) * (n : ℝ) ^ lam * (1 - x ^ 2) ^ ((1 - lam) / 2)) /
            if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else
              ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)) := by
      gcongr
    have hident :
        (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
          ((A n * (2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) /
            Real.Gamma (lam + 1)) * (n : ℝ) ^ lam * (1 - x ^ 2) ^ ((1 - lam) / 2)) /
            if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else
              ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)) =
        (A n / B n) * ((M_ρ * K_base) * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n)) := by
      rw [hmin_eq, hdist_eq]
      dsimp [K_base]
      have h1p : (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne'
      field_simp [(hB_pos n hn3').ne', hΓ1.ne', h1inv.ne', (sub_pos.mpr hρinv).ne', hρ0.ne',
        (Real.rpow_pos_of_pos hn_pos lam).ne', h1p, (pow_pos hρ0 (n - 1)).ne',
        (pow_pos hρ0 n).ne']
      rw [← hρ_pow]; ring
    have hfac_nn : 0 ≤ (M_ρ * K_base) * ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n) := by positivity
    calc |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x|
        ≤ _ := hmain.trans hstep1
      _ = (A n / B n) * _ := hident
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (hAB n hn3') hfac_nn).trans_eq ?_
        dsimp [K_base]; ring

/-- **Remark 4.3 pointwise interior Gegenbauer–Gauss–Lobatto error**
(`ExpConv-arXiv-Sept2011.tex:1150`,
asymptotic `1 + η` form). -/
theorem gegenbauerGaussLobattoInterp_error_pointwise_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ x ∈ Ioo (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            (1 + η) * (4 * M_ρ * 2 ^ (-lam) *
              Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
              Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
              ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussLobattoInterp_error_pointwise hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn); rw [Real.dist_eq, abs_lt] at hd; linarith
  have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hfac_nn : 0 ≤ (4 * M_ρ * 2 ^ (-lam) *
      Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
      ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n) := by positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ c n * (4 * M_ρ * 2 ^ (-lam) *
            Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
            Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
            ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
          ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n) :=
        hbound hU hρU hu hu_real hM_ρ hu_ub n (le_trans (le_max_right _ _) hn) x hx
    _ = c n * ((4 * M_ρ * 2 ^ (-lam) * Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
          Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
          ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n)) := by ring
    _ ≤ (1 + η) * ((4 * M_ρ * 2 ^ (-lam) *
          Real.sqrt (Real.exp 1 * (2 + Real.sqrt 2 * (lam + 1))) *
          Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) *
          ((1 - x ^ 2) ^ ((1 - lam) / 2) / ρ ^ n)) := mul_le_mul_of_nonneg_right hcn hfac_nn
    _ = _ := by ring

end Remark43Pointwise

section Section43Quadrature

/-- Interpolatory Gegenbauer quadrature weight associated with a node family `x`:
`ω_j = ∫_{-1}^1 ℓ_j(t) (1 - t^2)^{λ - 1/2} dt`. -/
@[expose] def gegenbauerQuadWeight (lam : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)

/-- Definitional expansion of `gegenbauerQuadWeight`. -/
theorem gegenbauerQuadWeight_def (lam : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    gegenbauerQuadWeight lam x j =
      ∫ t in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x j).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) :=
  rfl

/-- Gegenbauer–Gauss quadrature weights (`(4.24)`). -/
@[expose] def gegenbauerGaussWeight (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  gegenbauerQuadWeight lam (gegenbauerGaussNodes lam n) j

/-- Definitional expansion of `gegenbauerGaussWeight`. -/
theorem gegenbauerGaussWeight_def (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussWeight lam n j = gegenbauerQuadWeight lam (gegenbauerGaussNodes lam n) j :=
  rfl

/-- Gegenbauer–Gauss–Lobatto quadrature weights (`(4.24)`). -/
@[expose] def gegenbauerGaussLobattoWeight (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  gegenbauerQuadWeight lam (gegenbauerGaussLobattoNodes lam n) j

/-- Definitional expansion of `gegenbauerGaussLobattoWeight`. -/
theorem gegenbauerGaussLobattoWeight_def (lam : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    gegenbauerGaussLobattoWeight lam n j =
      gegenbauerQuadWeight lam (gegenbauerGaussLobattoNodes lam n) j :=
  rfl

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  have hmain : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, intervalIntegral.integral_zero]
      exact ⟨intervalIntegrable_const, trivial⟩
    | @insert i s hi ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hi_int : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
      have hfn : (fun t ↦ ∑ j ∈ insert i s, f j t) = fun t ↦ f i t + ∑ j ∈ s, f j t := by
        ext t; exact Finset.sum_insert hi
      rw [hfn, Finset.sum_insert hi, intervalIntegral.integral_add hi_int hs_int, hs_eq]
      exact ⟨hi_int.add hs_int, rfl⟩
  exact hmain.2

private theorem intervalIntegral_lagrange_mul_weight {lam : ℝ} (hlam : -1 / 2 < lam) {n : ℕ}
    (x : Fin (n + 1) → ℝ) (u : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1,
        (Lagrange.interpolate Finset.univ x (u ∘ x)).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) =
      ∑ j : Fin (n + 1), u (x j) * gegenbauerQuadWeight lam x j := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntervalIntegrable (fun t : ℝ ↦
        u (x j) * (Lagrange.basis Finset.univ x j).eval t * (1 - t ^ 2) ^ (lam - 1 / 2))
        volume (-1) 1 := fun j _ ↦ by
    refine intervalIntegrable_mul_gegenbauerWeight hlam ?_
    exact (continuous_const.mul (Lagrange.basis Finset.univ x j).continuous).continuousOn
  have heq :
      ∫ t in (-1 : ℝ)..1,
          (Lagrange.interpolate Finset.univ x (u ∘ x)).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) =
        ∫ t in (-1 : ℝ)..1, ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))),
          u (x j) * (Lagrange.basis Finset.univ x j).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Lagrange.interpolate_apply, eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_assoc]
  rw [heq, intervalIntegral_finset_sum' Finset.univ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gegenbauerQuadWeight_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- **Gegenbauer–Gauss quadrature weight sum representation** (eq. `(4.24)`,
`ExpConv-arXiv-Sept2011.tex:1159`):
`∫_{-1}^1 (I_n u)(x) (1 - x^2)^{λ - 1/2} dx = ∑_{j=0}^n u(x_j) ω_j` for all `-1/2 < λ`. -/
theorem gegenbauerGaussQuad_eq_sum {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussQuad lam n u =
      ∑ j : Fin (n + 1), u (gegenbauerGaussNodes lam n j) * gegenbauerGaussWeight lam n j := by
  rw [gegenbauerGaussQuad_def, gegenbauerGaussInterp_def]
  exact intervalIntegral_lagrange_mul_weight hlam (gegenbauerGaussNodes lam n) u

/-- **Gegenbauer–Gauss–Lobatto quadrature weight sum representation** (eq. `(4.24)`,
`ExpConv-arXiv-Sept2011.tex:1159`):
`∫_{-1}^1 (I_n u)(x) (1 - x^2)^{λ - 1/2} dx = ∑_{j=0}^n u(x_j) ω_j` for all `-1/2 < λ`. -/
theorem gegenbauerGaussLobattoQuad_eq_sum {lam : ℝ} (hlam : -1 / 2 < lam) (n : ℕ) (u : ℝ → ℝ) :
    gegenbauerGaussLobattoQuad lam n u =
      ∑ j : Fin (n + 1),
        u (gegenbauerGaussLobattoNodes lam n j) * gegenbauerGaussLobattoWeight lam n j := by
  rw [gegenbauerGaussLobattoQuad_def, gegenbauerGaussLobattoInterp_def]
  exact intervalIntegral_lagrange_mul_weight hlam (gegenbauerGaussLobattoNodes lam n) u

/-- Zeroth-order weight integral `∫_{-1}^1 (1 - x^2)^{λ - 1/2} dx = h_0^λ` for all
`-1/2 < λ` (`λ ≠ 0`). -/
theorem integral_one_sub_sq_rpow_eq_gegenbauerNormConst_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (lam - 1 / 2) = gegenbauerNormConst lam 0 := by
  simpa using integral_gegenbauerPoly_sq_of_ne_zero hlam hne 0

/-- Chebyshev weight normalization `∫_{-1}^1 (1 - x^2)^{-1/2} dx = π` at `λ = 0`. -/
theorem integral_one_sub_sq_rpow_neg_half :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (-(1 / 2 : ℝ)) = Real.pi := by
  rw [← Polynomial.jacobiPoly_chebyshev_zero_norm]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rw [jacobiPoly_zero, eval_one, one_pow, mul_one,
    ← Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1]),
    show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]

/-- **General quadrature error bound** (eq. `(4.25)`, `ExpConv-arXiv-Sept2011.tex:1165`): for `-1/2
< λ` (`λ ≠ 0`),
continuous `f` on `[-1, 1]`, and `P : ℝ[X]` with `|f x - P(x)| ≤ M` on `[-1, 1]`,
`|∫_{-1}^1 (f(x) - P(x)) (1 - x^2)^{λ - 1/2} dx| ≤ h_0^λ * M`. -/
theorem abs_integral_sub_mul_weight_le_normConst_zero {lam M : ℝ} (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (P : ℝ[X])
    (hbd : ∀ x ∈ Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ M) :
    |∫ x in (-1 : ℝ)..1, (f x - P.eval x) * (1 - x ^ 2) ^ (lam - 1 / 2)| ≤
        gegenbauerNormConst lam 0 * M ∧
      |(∫ x in (-1 : ℝ)..1, f x * (1 - x ^ 2) ^ (lam - 1 / 2)) -
        ∫ x in (-1 : ℝ)..1, P.eval x * (1 - x ^ 2) ^ (lam - 1 / 2)| ≤
        gegenbauerNormConst lam 0 * M := by
  have hint_f : IntervalIntegrable (fun x : ℝ ↦ f x * (1 - x ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_mul_gegenbauerWeight hlam hf
  have hint_P :
      IntervalIntegrable (fun x : ℝ ↦ P.eval x * (1 - x ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_mul_gegenbauerWeight hlam P.continuous.continuousOn
  have hint_sub :
      IntervalIntegrable (fun x : ℝ ↦ (f x - P.eval x) * (1 - x ^ 2) ^ (lam - 1 / 2))
        volume (-1) 1 := by
    simpa [sub_mul] using hint_f.sub hint_P
  have hint_M : IntervalIntegrable (fun x : ℝ ↦ M * (1 - x ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_mul_gegenbauerWeight hlam (continuousOn_const (c := M))
  have hle : |∫ x in (-1 : ℝ)..1, (f x - P.eval x) * (1 - x ^ 2) ^ (lam - 1 / 2)| ≤
      gegenbauerNormConst lam 0 * M := by
    calc |∫ x in (-1 : ℝ)..1, (f x - P.eval x) * (1 - x ^ 2) ^ (lam - 1 / 2)|
        ≤ ∫ x in (-1 : ℝ)..1, |(f x - P.eval x) * (1 - x ^ 2) ^ (lam - 1 / 2)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ x in (-1 : ℝ)..1, M * (1 - x ^ 2) ^ (lam - 1 / 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint_sub.abs hint_M fun x hx ↦ ?_
          have hw_nn : 0 ≤ (1 - x ^ 2) ^ (lam - 1 / 2) :=
            Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _
          rw [abs_mul, abs_of_nonneg hw_nn]
          exact mul_le_mul_of_nonneg_right (hbd x hx) hw_nn
      _ = M * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (lam - 1 / 2) :=
          intervalIntegral.integral_const_mul M _
      _ = gegenbauerNormConst lam 0 * M := by
          rw [integral_one_sub_sq_rpow_eq_gegenbauerNormConst_zero hlam hne, mul_comm]
  refine ⟨hle, ?_⟩
  rwa [← intervalIntegral.integral_sub hint_f hint_P,
    intervalIntegral.integral_congr fun x _ ↦ (sub_mul _ _ _).symm]

private lemma quad_error_of_interp_error {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam)
    (hne : lam ≠ 0) (I_n : ℕ → (ℝ → ℝ) → ℝ[X]) {E : ℝ} {U : Set ℂ} {u : ℂ → ℂ}
    (hρU : closure (bernsteinEllipse ρ) ⊆ U) (hu : DifferentiableOn ℂ u U) (n : ℕ)
    (hinterp : ∀ x ∈ Icc (-1 : ℝ) 1,
      |(u (x : ℂ)).re - (I_n n (fun t ↦ (u t).re)).eval x| ≤ E) :
    |(∫ x in (-1 : ℝ)..1, (u (x : ℂ)).re * (1 - x ^ 2) ^ (lam - 1 / 2)) -
      ∫ x in (-1 : ℝ)..1,
        (I_n n (fun t ↦ (u t).re)).eval x * (1 - x ^ 2) ^ (lam - 1 / 2)| ≤
      gegenbauerNormConst lam 0 * E := by
  have hu_cont : ContinuousOn (fun x : ℝ ↦ (u (x : ℂ)).re) (Icc (-1 : ℝ) 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    exact hu.continuousOn.comp continuous_ofReal.continuousOn fun x hx ↦
      hρU (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩))
  exact (abs_integral_sub_mul_weight_le_normConst_zero hlam hne hu_cont
    (I_n n (fun t ↦ (u t).re)) hinterp).2

/-- **Gegenbauer–Gauss quadrature exponential convergence (`0 < λ`)** (Section 4.3,
combining `(4.25)` with Theorem 4.1(i)). -/
theorem gegenbauerGaussQuad_error_pos {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n →
          |(∫ x in (-1 : ℝ)..1, (u (x : ℂ)).re * (1 - x ^ 2) ^ (lam - 1 / 2)) -
            gegenbauerGaussQuad lam n (fun t ↦ (u t).re)| ≤
            gegenbauerNormConst lam 0 *
              (c n * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
                (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
                ((n : ℝ) ^ lam / ρ ^ n)) := by
  obtain ⟨c, hc_pos, hc_lim, hinterp⟩ := gegenbauerGaussInterp_error_pos hρ hlam
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn ↦ ?_⟩
  rw [gegenbauerGaussQuad_def]
  exact quad_error_of_interp_error hρ (by linarith) hlam.ne' _ hρU hu n
    fun x hx ↦ hinterp hU hρU hu hu_real hM_ρ hu_ub n hn x hx

/-- **Gegenbauer–Gauss quadrature exponential convergence (`-1/2 < λ < 0`)** (Section 4.3,
combining `(4.25)` with Theorem 4.1(ii), parameterized by a `ρ`-independent constant `D > 0`
satisfying Szegő's bound `(2.7)` on `[-1, 1]`). -/
theorem gegenbauerGaussQuad_error_neg {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) (D : ℝ) (hD_pos : 0 < D)
    (hD : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
      |(gegenbauerPoly ℝ lam n).eval x| ≤ D * (n : ℝ) ^ (lam - 1)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n →
          |(∫ x in (-1 : ℝ)..1, (u (x : ℂ)).re * (1 - x ^ 2) ^ (lam - 1 / 2)) -
            gegenbauerGaussQuad lam n (fun t ↦ (u t).re)| ≤
            gegenbauerNormConst lam 0 *
              (c n * (D * |Real.Gamma lam| * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
                ((ρ - 1) ^ 2 * (1 - ρ⁻¹ ^ 2) ^ (-lam))) / ρ ^ n) := by
  obtain ⟨c, hc_pos, hc_lim, hinterp⟩ :=
    gegenbauerGaussInterp_error_neg hρ hlam1 hlam2 D hD_pos hD
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn ↦ ?_⟩
  rw [gegenbauerGaussQuad_def]
  exact quad_error_of_interp_error hρ hlam1 hlam2.ne _ hρU hu n
    fun x hx ↦ hinterp hU hρU hu hu_real hM_ρ hu_ub n hn x hx

/-- **Gegenbauer–Gauss–Lobatto quadrature exponential convergence** (Section 4.3, combining
`(4.25)` with Theorem 4.3(a)). -/
theorem gegenbauerGaussLobattoQuad_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n →
          |(∫ x in (-1 : ℝ)..1, (u (x : ℂ)).re * (1 - x ^ 2) ^ (lam - 1 / 2)) -
            gegenbauerGaussLobattoQuad lam n (fun t ↦ (u t).re)| ≤
            gegenbauerNormConst lam 0 *
              (c n * (4 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
                ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
                (Real.Gamma (lam + 1) / Real.Gamma (2 * lam + 2))) *
                ((n : ℝ) ^ (lam + 1) / ρ ^ n)) := by
  obtain ⟨c, hc_pos, hc_lim, hinterp⟩ := gegenbauerGaussLobattoInterp_error hρ hlam
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn ↦ ?_⟩
  rw [gegenbauerGaussLobattoQuad_def]
  exact quad_error_of_interp_error hρ hlam hne _ hρU hu n
    fun x hx ↦ hinterp hU hρU hu hu_real hM_ρ hu_ub n hn x hx

end Section43Quadrature

end Papers.arxiv_1109_5509
