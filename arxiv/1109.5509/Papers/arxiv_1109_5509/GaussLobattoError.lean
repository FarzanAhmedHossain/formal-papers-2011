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

public import Papers.arxiv_1109_5509.EllipseMinimumModulus
public import Papers.arxiv_1109_5509.GegenbauerGaussError
public import Papers.arxiv_1109_5509.HermiteHigherDeriv

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Papers.arxiv_1109_5509.HermiteContour

/-!
# Gegenbauer–Gauss–Lobatto Interpolation and Spectral Differentiation Error Estimates

Formalizes Section 4.2 of Xie, Wang, and Zhao (`arXiv:1109.5509`): Theorem 4.3
(eqs. `(4.17)–(4.23)`, `ExpConv-arXiv-Sept2011.tex:1053–1148`), the identity `(1 - x^2)
(C_m^μ)'(x)`, the sharp
`O(n^{λ + 2} / ρ^n)` nodal spectral differentiation bound (refuting `(4.23)`
eq. `(4.23)`), and the higher-order derivative bounds of Remark 4.3
(`ExpConv-arXiv-Sept2011.tex:1150–1152`)
under standard Lean axioms.

## Main declarations

* `exists_pos_inf_norm_gegenbauerLobattoNodal_ellipse`, `gegenbauerLobattoMinMod_ge`: `(4.19)`.
* `gegenbauerGaussLobattoInterp_error`, `gegenbauerGaussLobattoInterp_error_eventually`: Theorem
  4.3(a) (`(4.17)`).
* `one_sub_sq_mul_derivative_gegenbauerPoly`, `one_sub_sq_mul_derivative_gegenbauerPoly_succ`,
  `derivative_gegenbauerLobattoNodal_eq`, `abs_derivative_gegenbauerLobattoNodal_le`,
  `tendsto_sSup_abs_derivative_gegenbauerLobattoNodal_div_zero`,
  `tendsto_abs_derivative_gegenbauerLobattoNodal_div_zero`: `(4.22)`, sharp `O(n^{2λ + 2})` bound,
  and refutation of `(4.23)`.
* `gegenbauerGaussLobattoInterp_iteratedDeriv_error_Icc`: Remark 4.3 `k`-th derivative bound.
* `gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp`,
  `gegenbauerGaussLobattoInterp_deriv_at_node_error`,
  `gegenbauerGaussLobattoInterp_deriv_at_node_error_eventually`: sharp `O(n^{λ + 2} / ρ^n)` bound
  and Theorem 4.3(b) (`(4.18)`).

## Formalization notes

* Equation `(4.23)` (`ExpConv-arXiv-Sept2011.tex:1141–1145`) claims
  `max_{|x| ≤ 1} |[(1 - x^2) C_{n-1}^{λ+1}(x)]'| ≅ (2(λ + 1) / Γ(2λ + 4)) n^{2λ + 3}`,
  overestimating the true `O(n^{2λ + 2})` growth rate (their ratio converges to `0` as `n → ∞`).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section MinimumModulus

/-- Strict positivity and infimum characterization of `‖Q_{n+1}(z)‖` on `∂E_ρ` for the
Gegenbauer–Gauss–Lobatto nodal polynomial `Q_{n+1}(x) = (1 - x^2) C_{n-1}^{λ+1}(x)`. -/
theorem exists_pos_inf_norm_gegenbauerLobattoNodal_ellipse {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m_Q > 0,
      (∀ z ∈ bernsteinEllipseBoundary ρ,
        m_Q ≤ ‖((gegenbauerLobattoNodal lam n).map (algebraMap ℝ ℂ)).eval z‖) ∧
      m_Q = sInf ((fun w : ℂ ↦
        ‖((gegenbauerLobattoNodal lam n).map (algebraMap ℝ ℂ)).eval (joukowsky w)‖) ''
          sphere (0 : ℂ) ρ) :=
  exists_pos_inf_norm_eval_joukowsky hρ (natDegree_gegenbauerLobattoNodal hlam hn)
    (injective_gegenbauerGaussLobattoNodes hlam hn) (gegenbauerGaussLobattoNodes_mem_Icc hlam n)
    (eval_gegenbauerLobattoNodal_node hlam hn)

/-- Minimum-modulus lower bound `(4.19)` (`ExpConv-arXiv-Sept2011.tex:1082–1085`) on `∂E_ρ` for `n ≥
2`:
`‖Q_{n+1}(J(w))‖ ≥ ((ρ - ρ⁻¹)^2 / 4) * min_{z ∈ ∂E_ρ} ‖C_{n-1}^{λ+1}(z)‖`. -/
theorem gegenbauerLobattoMinMod_ge {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 2 ≤ n) {w : ℂ} (hw : ‖w‖ = ρ) :
    ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2) ≤
      ‖((gegenbauerLobattoNodal lam n).map (algebraMap ℝ ℂ)).eval (joukowsky w)‖ := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  obtain ⟨hm_pos, hm_lb⟩ :=
    gegenbauerMinMod_spec hρ (by linarith) (by linarith : lam + 1 ≠ 0) (n - 2)
  rw [gegenbauerLobattoNodal_def, hn1, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
    norm_sub_rev]
  exact mul_le_mul (norm_joukowsky_sq_sub_one_bounds hρ hw).1
    (hm_lb _ (joukowsky_mem_bernsteinEllipseBoundary hw)) hm_pos.le (by positivity)

private noncomputable def lobattoMinMod (ρ lam : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then (ρ - ρ⁻¹) ^ 2 / 4 else ((ρ - ρ⁻¹) ^ 2 / 4) * gegenbauerMinMod ρ (lam + 1) (n - 2)

private lemma lobattoMinMod_spec {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < lobattoMinMod ρ lam n ∧
      ∀ z ∈ bernsteinEllipseBoundary ρ,
        lobattoMinMod ρ lam n ≤
          ‖((gegenbauerLobattoNodal lam n).map (algebraMap ℝ ℂ)).eval z‖ := by
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have hq : 0 < (ρ - ρ⁻¹) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hρinv)) (by norm_num)
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    refine ⟨by simp [lobattoMinMod, hq], fun z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
    simpa [lobattoMinMod, gegenbauerLobattoNodal_def, norm_sub_rev] using
      (norm_joukowsky_sq_sub_one_bounds hρ hw).1
  · have hm := (gegenbauerMinMod_spec hρ (by linarith) (by linarith : lam + 1 ≠ 0) (n - 2)).1
    refine ⟨by simp [lobattoMinMod, hn1, mul_pos hq hm], fun z hz ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_bernsteinEllipseBoundary_iff_exists_joukowsky.mp hz
    simpa [lobattoMinMod, hn1] using gegenbauerLobattoMinMod_ge hρ hlam (by omega) hw

private lemma tendsto_nat_div_add_rpow_one (k : ℕ) (p : ℝ) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m + k : ℕ) : ℝ)) ^ p) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ ↦ 1 + (k : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (k : ℝ))
  have h1 : Tendsto (fun m : ℕ ↦ (1 + (k : ℝ) / (m : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using h0.inv₀ one_ne_zero
  have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + k : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    push_cast; field_simp [hm0]
  simpa using h2.rpow_const (Or.inl one_ne_zero)

private lemma eval_one_gegenbauerPoly_eventually_two_le {μ : ℝ} (hμ : 0 < μ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N ≤ m →
      (gegenbauerPoly ℝ μ m).eval 1 ≤ 2 * ((m : ℝ) ^ (2 * μ - 1) / Real.Gamma (2 * μ)) := by
  have hΓ : 0 < Real.Gamma (2 * μ) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp (tendsto_eval_one_gegenbauerPoly_asymptotic hμ)) 1
    zero_lt_one
  refine ⟨max N0 1, le_max_right _ _, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hm)
  have hd := hN0 m (le_trans (le_max_left _ _) hm)
  rw [Real.dist_eq, abs_lt] at hd
  exact (div_le_iff₀ (by positivity)).mp (by linarith [hd.2])

private lemma lobatto_gegenbauerMinMod_ratio_eventually_ge {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) :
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
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp (tendsto_nat_div_add_rpow_one 2 lam)) η₁
    (by positivity)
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
    exact hsq.trans (hrew ▸ mul_le_mul hsimp (by linarith [hd.1])
      hη₁_nn (hη₁_nn.trans hsimp))
  obtain ⟨M, hM⟩ := eventually_atTop.mp h3
  rw [eventually_atTop]
  exact ⟨M + 2, fun n hn ↦ by
    simpa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] using
      hM (n - 2) (by omega)⟩

private lemma tendsto_eval_one_gegenbauerPoly_lobatto {lam : ℝ} (hlam : -1 / 2 < lam) :
    Tendsto (fun n : ℕ ↦
        (gegenbauerPoly ℝ (lam + 1) (n - 1)).eval 1 /
          ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))) atTop (𝓝 1) := by
  have hΓ : 0 < Real.Gamma (2 * lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hbase := tendsto_eval_one_gegenbauerPoly_asymptotic (by linarith : 0 < lam + 1)
  rw [show 2 * (lam + 1) - 1 = 2 * lam + 1 by ring,
    show 2 * (lam + 1) = 2 * lam + 2 by ring] at hbase
  have hmul : Tendsto (fun m : ℕ ↦
      ((gegenbauerPoly ℝ (lam + 1) m).eval 1 /
        ((m : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))) *
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (2 * lam + 1)) atTop (𝓝 1) := by
    simpa using hbase.mul (tendsto_nat_div_add_rpow_one 1 (2 * lam + 1))
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.add_sub_cancel]; rw [Real.div_rpow hm_pos.le hm1_pos.le]
  field_simp [(Real.rpow_pos_of_pos hm_pos _).ne',
    (Real.rpow_pos_of_pos hm1_pos _).ne', hΓ.ne']

private lemma tendsto_c_ratio_seq_from_two {A B : ℕ → ℝ} (K1 : ℝ) (hK1 : 0 < K1)
    (hA_pos : ∀ n, 2 ≤ n → 0 < A n) (hB_pos : ∀ n, 2 ≤ n → 0 < B n)
    (hA_lim : Tendsto A atTop (𝓝 1))
    (hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n) :
    let c : ℕ → ℝ := fun n ↦ if n ≤ 1 then K1 else max (A n) 1 / min (B n) 1
    (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧ ∀ n, 2 ≤ n → A n / B n ≤ c n := by
  intro c
  refine ⟨fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp [c]; split_ifs with h1
    · exact hK1
    · exact div_pos (lt_of_lt_of_le one_pos (le_max_right _ _))
        (lt_min (hB_pos n (by omega)) one_pos)
  · have hdiv : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hA_lim.max_left.div (tendsto_min_one_of_eventually_one_sub_le hB_ev) one_ne_zero
      simpa only [div_one] using h0
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp [c, show ¬n ≤ 1 by omega]
  · simp only [c, show ¬n ≤ 1 by omega, ↓reduceIte]
    exact div_le_div₀ (le_trans (hA_pos n hn).le (le_max_left _ _)) (le_max_left _ _)
      (lt_min (hB_pos n hn) one_pos) (min_le_left _ _)

end MinimumModulus

section Theorem43a

/-- **Theorem 4.3(a)** (eqs. `(4.17)`, `(4.20)`, `ExpConv-arXiv-Sept2011.tex:1053–1064`,
`c ≅ 1` sequence form):
for `ρ > 1` and `λ > -1/2`, there is a positive sequence `c n → 1` independent of `u`, `M_ρ`, and
`x` bounding the Gegenbauer–Gauss–Lobatto interpolation error uniformly on `[-1, 1]` for all
`n ≥ 1`. -/
theorem gegenbauerGaussLobattoInterp_error {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            c n * (4 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 1) / Real.Gamma (2 * lam + 2))) *
              ((n : ℝ) ^ (lam + 1) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  have hlam1 : 0 < lam + 1 := by linarith
  have hΓ1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos hlam1
  have hΓ2 : 0 < Real.Gamma (2 * lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hdist_eq : ρ + ρ⁻¹ - 2 = (1 - ρ⁻¹) ^ 2 * ρ := by field_simp [hρ0.ne']; ring
  have hdist_pos : 0 < ρ + ρ⁻¹ - 2 := by rw [hdist_eq]; positivity
  let K1 : ℝ := (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)) * Real.Gamma (2 * lam + 2) / Real.Gamma (lam + 1)
  let A : ℕ → ℝ := fun n ↦ (gegenbauerPoly ℝ (lam + 1) (n - 1)).eval 1 /
    ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))
  let B : ℕ → ℝ := fun n ↦ gegenbauerMinMod ρ (lam + 1) (n - 2) /
    ((n : ℝ) ^ lam * ρ ^ (n - 1) / Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))
  let c : ℕ → ℝ := fun n ↦ if n ≤ 1 then K1 else max (A n) 1 / min (B n) 1
  have hB_pos : ∀ n, 2 ≤ n → 0 < B n := fun n hn ↦ by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (gegenbauerMinMod_spec hρ (by linarith) (by linarith : lam + 1 ≠ 0) (n - 2)).1
      (by positivity)
  obtain ⟨hc_pos, hc_lim, hAB⟩ := tendsto_c_ratio_seq_from_two K1 (by dsimp [K1]; positivity)
    (fun n hn ↦ div_pos (eval_one_gegenbauerPoly_pos hlam1 (n - 1))
      (div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _) hΓ2))
    hB_pos (tendsto_eval_one_gegenbauerPoly_lobatto hlam)
    (lobatto_gegenbauerMinMod_ratio_eventually_ge hρ hlam)
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := lobattoMinMod_spec hρ hlam hn
  have hmain := abs_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerLobattoNodal hlam hn) (injective_gegenbauerGaussLobattoNodes hlam hn)
    (gegenbauerGaussLobattoNodes_mem_Icc hlam n) (eval_gegenbauerLobattoNodal_node hlam hn)
    hm_pos hm_lb hM_ρ hu_ub hx
  change |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤ _
    at hmain
  have h1x_le : |1 - x ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by nlinarith [hx.1, hx.2]))]; linarith [sq_nonneg x]
  have h1p_inv : ((1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))⁻¹ = (1 + ρ⁻¹ ^ 2) ^ (lam + 1) := by
    rw [Real.rpow_neg (by positivity), inv_inv]
  let Rhs : ℝ := (4 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
    ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) * (Real.Gamma (lam + 1) / Real.Gamma (2 * lam + 2))) *
    ((n : ℝ) ^ (lam + 1) / ρ ^ n)
  by_cases hn1 : n ≤ 1
  · obtain rfl : n = 1 := by omega
    have hQ1 : |(gegenbauerLobattoNodal lam 1).eval x| ≤ 1 := by
      simpa [gegenbauerLobattoNodal_def] using h1x_le
    refine hmain.trans ?_
    simp only [lobattoMinMod, le_refl, ↓reduceIte, c, K1]
    calc (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
          (|(gegenbauerLobattoNodal lam 1).eval x| / ((ρ - ρ⁻¹) ^ 2 / 4))
        ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
            (1 / ((ρ - ρ⁻¹) ^ 2 / 4)) := by gcongr
      _ = _ := by
          rw [hdist_eq, ← h1p_inv, Nat.cast_one, Real.one_rpow, pow_one]
          field_simp [hΓ1.ne', hΓ2.ne', h1inv.ne', (sub_pos.mpr hρinv).ne', hρ0.ne',
            (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne']
  · have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnum_le : |(gegenbauerLobattoNodal lam n).eval x| ≤
        A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2)) := by
      rw [gegenbauerLobattoNodal_def, eval_mul, eval_sub, eval_one, eval_pow, eval_X, abs_mul]
      calc |1 - x ^ 2| * |(gegenbauerPoly ℝ (lam + 1) (n - 1)).eval x|
          ≤ 1 * (gegenbauerPoly ℝ (lam + 1) (n - 1)).eval 1 :=
            mul_le_mul h1x_le (abs_gegenbauerPoly_eval_le_of_pos hlam1 (n - 1) hx)
              (abs_nonneg _) zero_le_one
        _ = _ := by dsimp [A]; rw [one_mul, div_mul_cancel₀ _ (by positivity)]
    have hmin_eq : lobattoMinMod ρ lam n = ((ρ - ρ⁻¹) ^ 2 / 4) * (B n *
        ((n : ℝ) ^ lam * ρ ^ (n - 1) / Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) := by
      simp only [lobattoMinMod, hn1, ↓reduceIte, B]; rw [div_mul_cancel₀ _ (by positivity)]
    have hrpow_sub : (n : ℝ) ^ (2 * lam + 1) / (n : ℝ) ^ lam = (n : ℝ) ^ (lam + 1) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; ring
    have hρ_pow : ρ * ρ ^ (n - 1) = ρ ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    calc |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x|
        ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
            (|(gegenbauerLobattoNodal lam n).eval x| / lobattoMinMod ρ lam n) := hmain
      _ ≤ (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
            ((A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))) /
              lobattoMinMod ρ lam n) := by gcongr
      _ = (A n / B n) * Rhs := by
          dsimp [Rhs]; rw [hmin_eq, hdist_eq, ← h1p_inv, ← hrpow_sub]
          field_simp [(hB_pos n hn2).ne', hΓ1.ne', hΓ2.ne', h1inv.ne', (sub_pos.mpr hρinv).ne',
            hρ0.ne', (Real.rpow_pos_of_pos hn_pos lam).ne',
            (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne',
            (pow_pos hρ0 (n - 1)).ne', (pow_pos hρ0 n).ne']
          rw [← hρ_pow]; ring
      _ ≤ c n * Rhs := mul_le_mul_of_nonneg_right (hAB n hn2) (by dsimp [Rhs]; positivity)
      _ = _ := by dsimp [Rhs]; ring

/-- **Theorem 4.3(a)** (eq. `(4.17)`, `ExpConv-arXiv-Sept2011.tex:1053–1064`,
asymptotic `1 + η` form):
for `ρ > 1`, `λ > -1/2`, and `η > 0`, there is `N ≥ 1` independent of `u`, `M_ρ`, and `x` such
that the Gegenbauer–Gauss–Lobatto interpolation error bound holds with leading factor `1 + η` for
all `n ≥ N`. -/
theorem gegenbauerGaussLobattoInterp_error_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            (1 + η) * (4 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 1) / Real.Gamma (2 * lam + 2))) *
              ((n : ℝ) ^ (lam + 1) / ρ ^ n) := by
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussLobattoInterp_error hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn); rw [Real.dist_eq, abs_lt] at hd; linarith
  have hΓ1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 * lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  exact (hbound hU hρU hu hu_real hM_ρ hu_ub n (le_trans (le_max_right _ _) hn) x hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcn (by positivity)) (by positivity))

end Theorem43a

section LobattoNodalDerivatives

private lemma one_sub_sq_mul_derivative_gegenbauerPoly_joint (μ : ℝ) (m : ℕ) :
    ((1 - X ^ 2) * (gegenbauerPoly ℝ μ m).derivative =
      C ((m : ℝ) + 2 * μ) * X * gegenbauerPoly ℝ μ m -
        C ((m : ℝ) + 1) * gegenbauerPoly ℝ μ (m + 1)) ∧
    ((1 - X ^ 2) * (gegenbauerPoly ℝ μ (m + 1)).derivative =
      C ((m : ℝ) + 2 * μ) * gegenbauerPoly ℝ μ m -
        C ((m : ℝ) + 1) * X * gegenbauerPoly ℝ μ (m + 1)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, gegenbauerPoly_zero, derivative_one, mul_zero,
      gegenbauerPoly_one, map_one, one_mul, derivative_C_mul, derivative_X]
    constructor <;> ring
  | succ m ih =>
    have hih := ih.2
    have hrec := gegenbauerPoly_recurrence ℝ μ m
    rw [smul_eq_C_mul] at hrec
    have h1 : (1 - X ^ 2) * (gegenbauerPoly ℝ μ (m + 1)).derivative =
        C (((m + 1 : ℕ) : ℝ) + 2 * μ) * X * gegenbauerPoly ℝ μ (m + 1) -
          C (((m + 1 : ℕ) : ℝ) + 1) * gegenbauerPoly ℝ μ (m + 2) := by
      simp only [map_add, map_mul, map_ofNat, map_one] at hih hrec
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
      linear_combination hih + hrec
    have hd := congrArg Polynomial.derivative h1
    simp only [derivative_mul, derivative_sub, derivative_one, derivative_pow, derivative_X,
      derivative_C, Nat.reduceSub, pow_one, zero_sub, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, map_ofNat] at hd
    have hode := gegenbauerPoly_ode ℝ μ (m + 1)
    have hc_ne : (C (((m + 1 : ℕ) : ℝ) + 1) : ℝ[X]) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
    have hsucc_deriv : (gegenbauerPoly ℝ μ (m + 2)).derivative =
        C (((m + 1 : ℕ) : ℝ) + 2 * μ) * gegenbauerPoly ℝ μ (m + 1) +
          X * (gegenbauerPoly ℝ μ (m + 1)).derivative := by
      apply mul_left_cancel₀ hc_ne
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one] at hd hode ⊢
      linear_combination hd - hode
    have h2 : (1 - X ^ 2) * (gegenbauerPoly ℝ μ (m + 2)).derivative =
        C (((m + 1 : ℕ) : ℝ) + 2 * μ) * gegenbauerPoly ℝ μ (m + 1) -
          C (((m + 1 : ℕ) : ℝ) + 1) * X * gegenbauerPoly ℝ μ (m + 2) := by
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
        at h1 hsucc_deriv ⊢
      linear_combination (1 - X ^ 2) * hsucc_deriv + X * h1
    exact ⟨h1, h2⟩

/-- Differential-recurrence identity
`(1 - X^2) (C_m^μ)' = (m + 2μ) X C_m^μ - (m + 1) C_{m+1}^μ` in `ℝ[X]`. -/
theorem one_sub_sq_mul_derivative_gegenbauerPoly (μ : ℝ) (m : ℕ) :
    (1 - X ^ 2) * (gegenbauerPoly ℝ μ m).derivative =
      C ((m : ℝ) + 2 * μ) * X * gegenbauerPoly ℝ μ m -
        C ((m : ℝ) + 1) * gegenbauerPoly ℝ μ (m + 1) :=
  (one_sub_sq_mul_derivative_gegenbauerPoly_joint μ m).1

/-- Shifted differential-recurrence identity
`(1 - X^2) (C_{m+1}^μ)' = (m + 2μ) C_m^μ - (m + 1) X C_{m+1}^μ` in `ℝ[X]`. -/
theorem one_sub_sq_mul_derivative_gegenbauerPoly_succ (μ : ℝ) (m : ℕ) :
    (1 - X ^ 2) * (gegenbauerPoly ℝ μ (m + 1)).derivative =
      C ((m : ℝ) + 2 * μ) * gegenbauerPoly ℝ μ m -
        C ((m : ℝ) + 1) * X * gegenbauerPoly ℝ μ (m + 1) :=
  (one_sub_sq_mul_derivative_gegenbauerPoly_joint μ m).2

/-- Exact derivative identity (eq. `(4.22)`, `ExpConv-arXiv-Sept2011.tex:1132`) for the Lobatto
nodal
polynomial `Q_{n+1}` (`n ≥ 2`):
`((1 - X^2) C_{n-1}^{λ+1})' = (n + 2λ) C_{n-2}^{λ+1} - (n + 1) X C_{n-1}^{λ+1}`. -/
theorem derivative_gegenbauerLobattoNodal_eq (lam : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (gegenbauerLobattoNodal lam n).derivative =
      C ((n : ℝ) + 2 * lam) * gegenbauerPoly ℝ (lam + 1) (n - 2) -
        C ((n : ℝ) + 1) * X * gegenbauerPoly ℝ (lam + 1) (n - 1) := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  rw [gegenbauerLobattoNodal_def, derivative_mul, derivative_sub, derivative_one,
    derivative_pow, derivative_X, zero_sub, mul_one, hn1,
    one_sub_sq_mul_derivative_gegenbauerPoly_succ]
  simp only [Nat.cast_ofNat, hcast, map_add, map_sub, map_mul, map_ofNat, map_one]
  ring

private lemma iterate_derivative_sub (A B : ℝ[X]) (r : ℕ) :
    Polynomial.derivative^[r] (A - B) =
      Polynomial.derivative^[r] A - Polynomial.derivative^[r] B := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, derivative_sub]

private lemma iterate_derivative_C_mul (a : ℝ) (P : ℝ[X]) (r : ℕ) :
    Polynomial.derivative^[r] (C a * P) = C a * Polynomial.derivative^[r] P := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma iterate_derivative_X_mul (P : ℝ[X]) (r : ℕ) :
    Polynomial.derivative^[r] (X * P) =
      X * Polynomial.derivative^[r] P + C (r : ℝ) * Polynomial.derivative^[r - 1] P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_X, one_mul,
      derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative r P]
    rcases r with _ | r'
    · simp; ring
    · simp only [Nat.add_sub_cancel, ← Function.iterate_succ_apply' Polynomial.derivative r' P,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

private lemma abs_eval_le_sum_abs_coeff (P : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |P.eval x| ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx))

private lemma exists_lobattoNodal_iterate_derivative_bound (lam : ℝ) (hlam : -1 / 2 < lam)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C0 > 0, ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1, ∀ j ≤ k,
      |(Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x| ≤
        C0 * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) := by
  choose N_shift _ hN_shift_le using fun r : ℕ ↦ eval_one_gegenbauerPoly_eventually_two_le
    (by linarith [Nat.cast_nonneg (α := ℝ) r] : 0 < lam + 1 + (r : ℝ))
  let N : ℕ := (Finset.range k).sup N_shift + k + 2
  let P_const : ℕ → ℝ := fun r ↦ |(2 : ℝ) ^ r * (ascPochhammer ℝ r).eval (lam + 1)| *
    (2 / Real.Gamma (2 * lam + 2 * (r : ℝ) + 2))
  let M_P : ℝ := ∑ r ∈ Finset.range k, P_const r
  have hP_nn : ∀ r, 0 ≤ P_const r := fun r ↦ by
    have hΓr : 0 < Real.Gamma (2 * lam + 2 * (r : ℝ) + 2) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])
    dsimp [P_const]; positivity
  have hMP_nn : 0 ≤ M_P := Finset.sum_nonneg fun r _ ↦ hP_nn r
  let coeffSum : ℕ → ℕ → ℝ := fun m r ↦
    ∑ i ∈ Finset.range ((Polynomial.derivative^[r] (gegenbauerLobattoNodal lam m)).natDegree + 1),
      |(Polynomial.derivative^[r] (gegenbauerLobattoNodal lam m)).coeff i|
  let M_small : ℝ := ∑ m ∈ Finset.Ico 1 N, ∑ r ∈ Finset.range (k + 1), coeffSum m r
  have hMs_nn : 0 ≤ M_small := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C0 : ℝ := (3 + 2 * |lam| + 2 * (k : ℝ)) * M_P + M_small + 1
  have hC0 : 0 < C0 := by
    have : 0 ≤ 3 + 2 * |lam| + 2 * (k : ℝ) := by positivity
    dsimp [C0]; positivity
  refine ⟨C0, hC0, fun n hn x hx j hj ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hexp_k : 0 ≤ 2 * lam + 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  by_cases hnN : N ≤ n
  · let D : ℕ → ℕ → ℝ := fun m s ↦
      (Polynomial.derivative^[s] (gegenbauerPoly ℝ (lam + 1) m)).eval x
    have hder_bd : ∀ s < k, ∀ m, n - 2 ≤ m → m ≤ n - 1 →
        |D m s| ≤ M_P * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := fun s hs m hm1 hm2 ↦ by
      have hsup : N_shift s ≤ (Finset.range k).sup N_shift :=
        Finset.le_sup (Finset.mem_range.mpr hs)
      have hμ : 0 < lam + 1 + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
      have hΓs : 0 < Real.Gamma (2 * lam + 2 * (s : ℝ) + 2) := Real.Gamma_pos_of_pos (by linarith)
      have h1 := (abs_gegenbauerPoly_eval_le_of_pos hμ (m - s) hx).trans
        (hN_shift_le s (m - s) (by dsimp [N] at hnN; omega))
      rw [show 2 * (lam + 1 + (s : ℝ)) - 1 = 2 * lam + 2 * (s : ℝ) + 1 by ring,
        show 2 * (lam + 1 + (s : ℝ)) = 2 * lam + 2 * (s : ℝ) + 2 by ring] at h1
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (show m - s ≤ n by omega))
        (by linarith [Nat.cast_nonneg (α := ℝ) s] : 0 ≤ 2 * lam + 2 * (s : ℝ) + 1)
      have h3 := Real.rpow_le_rpow_of_exponent_le hn1
        (by linarith [show (s : ℝ) + 1 ≤ (k : ℝ) by exact_mod_cast hs] :
          2 * lam + 2 * (s : ℝ) + 1 ≤ 2 * lam + 2 * (k : ℝ) - 1)
      have hP : P_const s ≤ M_P := Finset.single_le_sum (fun i _ ↦ hP_nn i)
        (Finset.mem_range.mpr hs)
      dsimp only [D]
      rw [iterate_derivative_gegenbauerPoly (lam + 1) (by dsimp [N] at hnN; omega),
        eval_mul, eval_C, abs_mul]
      exact ((mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq
        (by dsimp [P_const]; ring)).trans (mul_le_mul hP (h2.trans h3) (by positivity) hMP_nn)
    rcases eq_or_ne j 0 with rfl | hj0
    · have h1x_le : |1 - x ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by nlinarith [hx.1, hx.2]))]; linarith [sq_nonneg x]
      have h0 := hder_bd 0 hk (n - 1) (by omega) le_rfl
      have hpow := Real.rpow_le_rpow_of_exponent_le hn1
        (by linarith : 2 * lam + 2 * (k : ℝ) - 1 ≤ 2 * lam + 2 * (k : ℝ))
      have hC_ge : M_P ≤ C0 := by
        have h1 : 1 ≤ 3 + 2 * |lam| + 2 * (k : ℝ) := by
          linarith [abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
        have h2 : M_P ≤ (3 + 2 * |lam| + 2 * (k : ℝ)) * M_P := le_mul_of_one_le_left hMP_nn h1
        dsimp [C0]; linarith
      rw [Function.iterate_zero_apply, gegenbauerLobattoNodal_def, eval_mul, eval_sub, eval_one,
        eval_pow, eval_X, abs_mul]
      exact (mul_le_mul h1x_le (by simpa [D] using h0) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul hC_ge hpow (by positivity) hC0.le)
    · set r : ℕ := j - 1
      have hr_lt : r < k := by omega
      have hn2 : 2 ≤ n := by dsimp [N] at hnN; omega
      have hj_ev : (Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x =
          ((n : ℝ) + 2 * lam) * D (n - 2) r -
            ((n : ℝ) + 1) * (x * D (n - 1) r + (r : ℝ) * D (n - 1) (r - 1)) := by
        dsimp only [D]
        rw [show j = r + 1 by omega, Function.iterate_succ_apply,
          derivative_gegenbauerLobattoNodal_eq lam hn2, iterate_derivative_sub,
          iterate_derivative_C_mul, mul_assoc, iterate_derivative_C_mul, iterate_derivative_X_mul]
        simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X]
      have hc1 : |(n : ℝ) + 2 * lam| ≤ (1 + 2 * |lam|) * (n : ℝ) := by
        have hle : 2 * |lam| ≤ 2 * |lam| * (n : ℝ) := le_mul_of_one_le_right (by positivity) hn1
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos hn_pos, abs_mul, abs_of_pos two_pos]; linarith
      have hc2 : |(n : ℝ) + 1| ≤ 2 * (n : ℝ) := by
        rw [abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]; linarith
      have hbd_c : |(r : ℝ) * D (n - 1) (r - 1)| ≤
          (k : ℝ) * (M_P * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        exact mul_le_mul (Nat.cast_le.mpr hr_lt.le) (hder_bd (r - 1) (by omega) (n - 1) (by omega)
          le_rfl) (abs_nonneg _) (by positivity)
      have hinner : |x * D (n - 1) r + (r : ℝ) * D (n - 1) (r - 1)| ≤
          (1 + (k : ℝ)) * (M_P * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) := by
        have hxb := mul_le_mul (abs_le.mpr hx) (hder_bd r hr_lt (n - 1) (by omega) le_rfl)
          (abs_nonneg _) zero_le_one
        rw [← abs_mul] at hxb
        exact (abs_add_le _ _).trans (by linarith)
      have ht1 := mul_le_mul hc1 (hder_bd r hr_lt (n - 2) le_rfl (by omega))
        (abs_nonneg _) (by positivity)
      have ht2 := mul_le_mul hc2 hinner (abs_nonneg _) (by positivity)
      have hrpow : (n : ℝ) * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) =
          (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) := by
        calc (n : ℝ) * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) =
              (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1) := by rw [Real.rpow_one]
          _ = (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hj_ev]
      have htri : |((n : ℝ) + 2 * lam) * D (n - 2) r -
            ((n : ℝ) + 1) * (x * D (n - 1) r + (r : ℝ) * D (n - 1) (r - 1))| ≤
          (3 + 2 * |lam| + 2 * (k : ℝ)) * M_P *
            ((n : ℝ) * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) := by
        have h1 : |((n : ℝ) + 2 * lam) * D (n - 2) r -
              ((n : ℝ) + 1) * (x * D (n - 1) r + (r : ℝ) * D (n - 1) (r - 1))| ≤
            (1 + 2 * |lam|) * (n : ℝ) * (M_P * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1)) +
              2 * (n : ℝ) * ((1 + (k : ℝ)) * (M_P * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ) - 1))) := by
          rw [sub_eq_add_neg]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul]
          exact add_le_add ht1 ht2
        linarith
      rw [hrpow] at htri
      exact htri.trans (mul_le_mul_of_nonneg_right (by dsimp [C0]; linarith) (by positivity))
  · push Not at hnN
    have h1 : |(Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x| ≤
        coeffSum n j :=
      abs_eval_le_sum_abs_coeff _ hx
    have h2 : coeffSum n j ≤ ∑ r ∈ Finset.range (k + 1), coeffSum n r :=
      Finset.single_le_sum (f := coeffSum n)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h3 : ∑ r ∈ Finset.range (k + 1), coeffSum n r ≤ M_small :=
      Finset.single_le_sum (f := fun m ↦ ∑ r ∈ Finset.range (k + 1), coeffSum m r)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.mem_Ico.mpr ⟨hn, hnN⟩)
    have hC_ge : M_small ≤ C0 := by
      have : 0 ≤ (3 + 2 * |lam| + 2 * (k : ℝ)) * M_P := by positivity
      dsimp [C0]; linarith
    exact (h1.trans (h2.trans h3)).trans
      (hC_ge.trans (le_mul_of_one_le_right hC0.le (Real.one_le_rpow hn1 hexp_k)))

/-- Sharp uniform `O(n^{2λ + 2})` bound on `|Q_{n+1}'(x)|` over `[-1, 1]` for `-1/2 < λ` and
`n ≥ 2`. -/
theorem abs_derivative_gegenbauerLobattoNodal_le {lam : ℝ} (hlam : -1 / 2 < lam) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
      |(gegenbauerLobattoNodal lam n).derivative.eval x| ≤ C * (n : ℝ) ^ (2 * lam + 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_lobattoNodal_iterate_derivative_bound lam hlam 1 le_rfl
  exact ⟨C, hC, fun n hn x hx ↦ by simpa using hbd n (by omega) x hx 1 le_rfl⟩

private lemma tendsto_lobatto_deriv_div_zero_of_bound {lam : ℝ} (hlam : -1 / 2 < lam)
    {f : ℕ → ℝ} (hnn : ∀ n, 2 ≤ n → 0 ≤ f n)
    (hle : ∃ C > 0, ∀ n, 2 ≤ n → f n ≤ C * (n : ℝ) ^ (2 * lam + 2)) :
    Tendsto (fun n : ℕ ↦
        f n / ((2 * (lam + 1) / Real.Gamma (2 * lam + 4)) * (n : ℝ) ^ (2 * lam + 3)))
      atTop (𝓝 0) := by
  obtain ⟨C0, hC0, hbd⟩ := hle
  set D : ℝ := 2 * (lam + 1) / Real.Gamma (2 * lam + 4)
  have hD : 0 < D := div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))
  have hlim : Tendsto (fun n : ℕ ↦ (C0 / D) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C0 / D)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_nonneg (hnn n hn) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine (div_le_div_of_nonneg_right (hbd n hn) (by positivity)).trans_eq ?_
    rw [mul_div_mul_comm, ← Real.rpow_sub hn_pos,
      show (2 * lam + 2) - (2 * lam + 3) = (-1 : ℝ) by ring, Real.rpow_neg_one]

/-- Refutation of eq. `(4.23)` (`ExpConv-arXiv-Sept2011.tex:1141–1145`) in supremum form: for every
`λ > -1/2`,
`sup_{x ∈ [-1, 1]} |Q_{n+1}'(x)| / ((2(λ + 1) / Γ(2λ + 4)) n^{2λ + 3}) → 0`. -/
theorem tendsto_sSup_abs_derivative_gegenbauerLobattoNodal_div_zero {lam : ℝ}
    (hlam : -1 / 2 < lam) :
    Tendsto (fun n : ℕ ↦
        sSup ((fun t : ℝ ↦ |(gegenbauerLobattoNodal lam n).derivative.eval t|) ''
            Icc (-1 : ℝ) 1) /
          ((2 * (lam + 1) / Real.Gamma (2 * lam + 4)) * (n : ℝ) ^ (2 * lam + 3)))
      atTop (𝓝 0) := by
  obtain ⟨C0, hC0, hbd⟩ := abs_derivative_gegenbauerLobattoNodal_le hlam
  refine tendsto_lobatto_deriv_div_zero_of_bound hlam ?_ ⟨C0, hC0, fun n hn ↦ ?_⟩
  · intro n hn
    have hbdd : BddAbove
        ((fun t : ℝ ↦ |(gegenbauerLobattoNodal lam n).derivative.eval t|) '' Icc (-1 : ℝ) 1) :=
      ⟨C0 * (n : ℝ) ^ (2 * lam + 2), by rintro _ ⟨t, ht, rfl⟩; exact hbd n hn t ht⟩
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨-1, by norm_num, rfl⟩)
  · exact csSup_le ⟨_, -1, by norm_num, rfl⟩ fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hbd n hn t ht

/-- Refutation of eq. `(4.23)` (`ExpConv-arXiv-Sept2011.tex:1141–1145`) for arbitrary sequences in
`[-1, 1]`:
for every `λ > -1/2` and every `x : ℕ → ℝ` with `x n ∈ [-1, 1]`,
`|Q_{n+1}'(x n)| / ((2(λ + 1) / Γ(2λ + 4)) n^{2λ + 3}) → 0`. -/
theorem tendsto_abs_derivative_gegenbauerLobattoNodal_div_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        |(gegenbauerLobattoNodal lam n).derivative.eval (x n)| /
          ((2 * (lam + 1) / Real.Gamma (2 * lam + 4)) * (n : ℝ) ^ (2 * lam + 3)))
      atTop (𝓝 0) := by
  obtain ⟨C0, hC0, hbd⟩ := abs_derivative_gegenbauerLobattoNodal_le hlam
  exact tendsto_lobatto_deriv_div_zero_of_bound hlam (fun _ _ ↦ abs_nonneg _)
    ⟨C0, hC0, fun n hn ↦ hbd n hn (x n) (hx n)⟩

end LobattoNodalDerivatives

section Remark43

private lemma exists_lobattoMinMod_inv_le {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : -1 / 2 < lam) :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n → (lobattoMinMod ρ lam n)⁻¹ ≤ K / ((n : ℝ) ^ lam * ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have hq : 0 < (ρ - ρ⁻¹) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hρinv)) (by norm_num)
  have hΓ1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (lobatto_gegenbauerMinMod_ratio_eventually_ge hρ hlam (1 / 2) (by norm_num) (by norm_num))
  let N : ℕ := max N0 2
  let K_asymp : ℝ := (4 / (ρ - ρ⁻¹) ^ 2) *
    (2 * Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) * ρ)
  let K_small : ℝ :=
    ∑ m ∈ Finset.Ico 1 N, (lobattoMinMod ρ lam m)⁻¹ * ((m : ℝ) ^ lam * ρ ^ m)
  let K : ℝ := max K_asymp K_small + 1
  have hKs_nn : 0 ≤ K_small := Finset.sum_nonneg fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmin := (lobattoMinMod_spec hρ hlam hm1).1
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    positivity
  refine ⟨K, by dsimp [K, K_asymp]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < (n : ℝ) ^ lam * ρ ^ n := by positivity
  by_cases hnN : N ≤ n
  · have h1 := hN0 n (le_trans (le_max_left _ _) hnN)
    rw [le_div_iff₀ (by positivity)] at h1
    have hmin_ge : ((ρ - ρ⁻¹) ^ 2 / 4) * ((1 / 2 : ℝ) * ((n : ℝ) ^ lam * ρ ^ (n - 1) /
        Real.Gamma (lam + 1) * (1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))) ≤ lobattoMinMod ρ lam n := by
      simp only [lobattoMinMod, show ¬n ≤ 1 by dsimp [N] at hnN; omega, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by linarith) hq.le
    have h1p_inv : ((1 + ρ⁻¹ ^ 2) ^ (-(lam + 1)))⁻¹ = (1 + ρ⁻¹ ^ 2) ^ (lam + 1) := by
      rw [Real.rpow_neg (by positivity), inv_inv]
    have hρ_pow : ρ * ρ ^ (n - 1) = ρ ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by dsimp [N] at hnN; omega, pow_succ']
    have hinv : (lobattoMinMod ρ lam n)⁻¹ ≤ K_asymp / ((n : ℝ) ^ lam * ρ ^ n) := by
      refine (inv_anti₀ (by positivity) hmin_ge).trans_eq ?_
      dsimp [K_asymp]; rw [← h1p_inv]
      field_simp [(sub_pos.mpr hρinv).ne', hΓ1.ne', (Real.rpow_pos_of_pos hn_pos lam).ne',
        (pow_pos hρ0 (n - 1)).ne', (pow_pos hρ0 n).ne',
        (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne']
      rw [← hρ_pow]
    exact hinv.trans (div_le_div_of_nonneg_right
      (by dsimp [K]; linarith [le_max_left K_asymp K_small]) hden_pos.le)
  · push Not at hnN
    have hle : (lobattoMinMod ρ lam n)⁻¹ * ((n : ℝ) ^ lam * ρ ^ n) ≤ K_small :=
      Finset.single_le_sum (f := fun m : ℕ ↦ (lobattoMinMod ρ lam m)⁻¹ * ((m : ℝ) ^ lam * ρ ^ m))
        (fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hmin := (lobattoMinMod_spec hρ hlam hm1).1
          have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          positivity) (Finset.mem_Ico.mpr ⟨hn, hnN⟩)
    exact (le_div_iff₀ hden_pos).mpr
      (hle.trans (by dsimp [K]; linarith [le_max_right K_asymp K_small]))

/-- **Remark 4.3 higher-order derivative estimate** (`ExpConv-arXiv-Sept2011.tex:1150–1152`): for `ρ
> 1`,
`λ > -1/2`, and `k ≥ 1`, there exists `C > 0` independent of `u`, `M_ρ`, `n`, and `x` such that
`‖(u - I_n^{GGL} u)^{(k)}‖_{L^∞([-1, 1])} ≤ C M_ρ n^{λ + 2k} / ρ^n` for all `n ≥ 1`. -/
theorem gegenbauerGaussLobattoInterp_iteratedDeriv_error_Icc {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > 0,
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
              (gegenbauerGaussLobattoInterp lam n (fun s ↦ (u s).re)).eval t) x| ≤
            C * M_ρ * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hbd_pos : 0 < bernsteinDist ρ := bernsteinDist_pos hρ
  obtain ⟨K_min, hK_min, hmin_inv⟩ := exists_lobattoMinMod_inv_le hρ hlam
  obtain ⟨C_poly, hC_poly, hpoly_bd⟩ := exists_lobattoNodal_iterate_derivative_bound lam hlam k hk
  let S_k : ℝ := ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) / (bernsteinDist ρ) ^ (k - j + 1)
  have hSk_nn : 0 ≤ S_k := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C0 : ℝ := K_min * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * C_poly * S_k + 1
  refine ⟨C0, by dsimp [C0]; positivity, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := lobattoMinMod_spec hρ hlam hn
  have hbase := abs_iteratedDeriv_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerLobattoNodal hlam hn) (injective_gegenbauerGaussLobattoNodes hlam hn)
    (gegenbauerGaussLobattoNodes_mem_Icc hlam n) (eval_gegenbauerLobattoNodal_node hlam hn)
    hm_pos hm_lb hM_ρ hu_ub k hx
  change |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
      (gegenbauerGaussLobattoInterp lam n (fun s ↦ (u s).re)).eval t) x| ≤ _ at hbase
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_le :
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
          |(Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x| /
          (bernsteinDist ρ) ^ (k - j + 1) ≤
      C_poly * S_k * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) := by
    rw [show C_poly * S_k * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) =
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) /
          (bernsteinDist ρ) ^ (k - j + 1)) * (C_poly * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ))) by
        dsimp [S_k]; rw [← Finset.sum_mul]; ring]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hb := hpoly_bd n hn x hx j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq' (by ring)
  have hrpow_sub : (n : ℝ) ^ (2 * lam + 2 * (k : ℝ)) / (n : ℝ) ^ lam =
      (n : ℝ) ^ (lam + 2 * (k : ℝ)) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  have hmain :
      (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / lobattoMinMod ρ lam n) *
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
            |(Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x| /
            (bernsteinDist ρ) ^ (k - j + 1) ≤
      C0 * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
    calc (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / lobattoMinMod ρ lam n) * _
        ≤ (Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (K_min / ((n : ℝ) ^ lam * ρ ^ n))) *
            (C_poly * S_k * (n : ℝ) ^ (2 * lam + 2 * (k : ℝ))) := by
          refine mul_le_mul ?_ hsum_le (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (hmin_inv n hn) (by positivity)
      _ = (K_min * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * C_poly * S_k) *
            ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) := by
          rw [← hrpow_sub]
          field_simp [(Real.rpow_pos_of_pos hn_pos lam).ne', (pow_pos hρ0 n).ne']
      _ ≤ C0 * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) :=
          mul_le_mul_of_nonneg_right (by dsimp [C0]; linarith) (by positivity)
  calc |iteratedDeriv k (fun t : ℝ ↦ (u (t : ℂ)).re -
          (gegenbauerGaussLobattoInterp lam n (fun s ↦ (u s).re)).eval t) x|
      ≤ M_ρ * ((Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / lobattoMinMod ρ lam n) *
          ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((k - j).factorial : ℝ) *
              |(Polynomial.derivative^[j] (gegenbauerLobattoNodal lam n)).eval x| /
              (bernsteinDist ρ) ^ (k - j + 1)) := hbase.trans_eq (by ring)
    _ ≤ C0 * M_ρ * ((n : ℝ) ^ (lam + 2 * (k : ℝ)) / ρ ^ n) :=
        (mul_le_mul_of_nonneg_left hmain hM_ρ).trans_eq (by ring)

end Remark43

section Theorem43b

/-- **Sharp nodal spectral differentiation error bound** for Gegenbauer–Gauss–Lobatto
interpolation: for `ρ > 1` and `λ > -1/2`, there is `C > 0` independent of `u`, `M_ρ`, `n`, and
`j` such that `|(u - I_n^{GGL} u)'(x_j)| ≤ C M_ρ n^{λ + 2} / ρ^n` for all `n ≥ 1`, improving the
exponent `n^{λ + 3}` of `(4.18)` by a full factor of `n`. -/
theorem gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) :
    ∃ C > 0,
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
          |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussLobattoNodes lam n j) -
            (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussLobattoNodes lam n j)| ≤
            C * M_ρ * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨C0, hC0, hbound⟩ :=
    gegenbauerGaussLobattoInterp_iteratedDeriv_error_Icc hρ hlam (k := 1) le_rfl
  refine ⟨C0, hC0, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn j ↦ ?_⟩
  set xj : ℝ := gegenbauerGaussLobattoNodes lam n j
  have hxj : xj ∈ Icc (-1 : ℝ) 1 := gegenbauerGaussLobattoNodes_mem_Icc hlam n j
  have hz : (xj : ℂ) ∈ U :=
    hρU (subset_closure (ofReal_Icc_subset_bernsteinEllipse hρ ⟨xj, hxj, rfl⟩))
  have hu_re_diff : DifferentiableAt ℝ (fun t : ℝ ↦ (u (t : ℂ)).re) xj :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt xj
      (((hu _ hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt.scomp xj
        ((hasDerivAt_id xj).ofReal_comp))).differentiableAt
  let P_ℝ : ℝ[X] := gegenbauerGaussLobattoInterp lam n (fun s ↦ (u s).re)
  have h1 := hbound hU hρU hu hu_real hM_ρ hu_ub n hn xj hxj
  have hderiv_eq : iteratedDeriv 1 (fun t : ℝ ↦ (u (t : ℂ)).re - P_ℝ.eval t) xj =
      deriv (fun t : ℝ ↦ (u t).re) xj - P_ℝ.derivative.eval xj := by
    rw [iteratedDeriv_one]; exact (hu_re_diff.hasDerivAt.sub (P_ℝ.hasDerivAt xj)).deriv
  rw [hderiv_eq] at h1
  simpa only [Nat.cast_one, mul_one] using h1

/-- **Theorem 4.3(b)** (eq. `(4.18)`, `ExpConv-arXiv-Sept2011.tex:1053–1076`,
`c ≅ 1` sequence form):
for `ρ > 1` and `λ > -1/2`, there is a positive sequence `c n → 1` independent of `u`, `M_ρ`, and
`j` bounding `|(u - I_n^{GGL} u)'(x_j)|` for all `n ≥ 1` and all Gegenbauer–Gauss–Lobatto nodes
`x_j`. -/
theorem gegenbauerGaussLobattoInterp_deriv_at_node_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
          |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussLobattoNodes lam n j) -
            (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussLobattoNodes lam n j)| ≤
            c n * (8 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 2) / Real.Gamma (2 * lam + 4))) *
              ((n : ℝ) ^ (lam + 3) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < ρ := (inv_lt_one_of_one_lt₀ hρ).trans hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hρ)
  have hΓ1 : 0 < Real.Gamma (lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 * lam + 4) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨C0, hC0, hsharp⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error_sharp hρ hlam
  let K : ℝ := 8 * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
    ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) * (Real.Gamma (lam + 2) / Real.Gamma (2 * lam + 4))
  have hK : 0 < K := by dsimp [K]; positivity
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else max 1 (C0 / (K * (n : ℝ)))
  refine ⟨c, fun n ↦ by dsimp [c]; split_ifs <;> positivity, ?_,
      fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn j ↦ ?_⟩
  · have hdiv : Tendsto (fun n : ℕ ↦ C0 / (K * (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C0 / K)
    have hmax : Tendsto (fun n : ℕ ↦ max (1 : ℝ) (C0 / (K * (n : ℝ)))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hdiv
    refine hmax.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [c, Nat.pos_iff_ne_zero.mp hn]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcn_ge : C0 / (K * (n : ℝ)) ≤ c n := by
      simp only [c, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte, le_max_right]
    have hC_le : C0 ≤ c n * K * (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hcn_ge (by positivity : 0 ≤ K * (n : ℝ))
      rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
    have hrpow : (n : ℝ) ^ (lam + 3) = (n : ℝ) * (n : ℝ) ^ (lam + 2) := by
      rw [show lam + 3 = 1 + (lam + 2) by ring, Real.rpow_add hn_pos, Real.rpow_one]
    calc |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussLobattoNodes lam n j) -
            (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussLobattoNodes lam n j)|
        ≤ C0 * M_ρ * ((n : ℝ) ^ (lam + 2) / ρ ^ n) :=
          hsharp hU hρU hu hu_real hM_ρ hu_ub n hn j
      _ ≤ (c n * K * (n : ℝ)) * M_ρ * ((n : ℝ) ^ (lam + 2) / ρ ^ n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hM_ρ) (by positivity)
      _ = _ := by rw [hrpow]; dsimp [K]; ring

/-- **Theorem 4.3(b)** (eq. `(4.18)`, `ExpConv-arXiv-Sept2011.tex:1053–1076`,
asymptotic `1 + η` form):
for `ρ > 1`, `λ > -1/2`, and `η > 0`, there is `N ≥ 1` independent of `u`, `M_ρ`, and `j` such
that the nodal spectral differentiation error bound holds with leading factor `1 + η` for all
`n ≥ N`. -/
theorem gegenbauerGaussLobattoInterp_deriv_at_node_error_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ j : Fin (n + 1),
          |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussLobattoNodes lam n j) -
            (gegenbauerGaussLobattoInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussLobattoNodes lam n j)| ≤
            (1 + η) * (8 * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) * (1 + ρ⁻¹ ^ 2) ^ (lam + 1) /
              ((1 - ρ⁻¹) ^ 2 * (ρ - ρ⁻¹) ^ 2) *
              (Real.Gamma (lam + 2) / Real.Gamma (2 * lam + 4))) *
              ((n : ℝ) ^ (lam + 3) / ρ ^ n) := by
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussLobattoInterp_deriv_at_node_error hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn j ↦ ?_⟩
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn); rw [Real.dist_eq, abs_lt] at hd; linarith
  have hΓ1 : 0 < Real.Gamma (lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 * lam + 4) := Real.Gamma_pos_of_pos (by linarith)
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  exact (hbound hU hρU hu hu_real hM_ρ hu_ub n (le_trans (le_max_right _ _) hn) j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcn (by positivity)) (by positivity))

end Theorem43b

end Papers.arxiv_1109_5509
