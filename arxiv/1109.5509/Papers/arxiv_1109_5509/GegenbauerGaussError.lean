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

import Papers.arxiv_1109_5509.HermiteContour

/-!
# Gegenbauer–Gauss Interpolation and Nodal Spectral Differentiation Error Estimates

Formalizes Theorems 4.1 (eqs. `(4.1)–(4.2)`, `ExpConv-arXiv-Sept2011.tex:885–906`) and 4.2
(eqs. `(4.10)–(4.11)`, `ExpConv-arXiv-Sept2011.tex:988–1007`) of Xie, Wang, and Zhao
(`arXiv:1109.5509`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_pos`,
  `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_pos_eventually`: Theorem 4.1(i)
  (`0 < λ`, eq. `(4.1)`).
* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_error_neg`: Theorem 4.1(ii)
  (`-1/2 < λ < 0`, eq. `(4.2)`).
* `Papers.arxiv_1109_5509.gegenbauerGaussInterp_deriv_at_node_error`,
  `Papers.arxiv_1109_5509.gegenbauerGaussInterp_deriv_at_node_error_eventually`: Theorem 4.2
  (eqs. `(4.10)–(4.11)`).

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Theorem 4.1 (`eqs. (4.1)–(4.2)`, `ExpConv-arXiv-Sept2011.tex:885–906`):
    `gegenbauerGaussInterp_error_pos`,
    `gegenbauerGaussInterp_error_pos_eventually`, `gegenbauerGaussInterp_error_neg`.
  - Theorem 4.2 (`eqs. (4.10)–(4.11)`, `ExpConv-arXiv-Sept2011.tex:988–1007`):
    `gegenbauerGaussInterp_deriv_at_node_error`,
    `gegenbauerGaussInterp_deriv_at_node_error_eventually`.

-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped Nat Real

namespace Papers.arxiv_1109_5509

section Helpers

private lemma tendsto_c_ratio_seq {A B : ℕ → ℝ} (hA_pos : ∀ n, 1 ≤ n → 0 < A n)
    (hB_pos : ∀ n, 1 ≤ n → 0 < B n) (hA_lim : Tendsto A atTop (𝓝 1))
    (hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n) :
    let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else max (A n) 1 / min (B n) 1
    (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧ ∀ n, 1 ≤ n → A n / B n ≤ c n := by
  intro c
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by
    dsimp [c]; split_ifs with h0
    · exact one_pos
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      exact div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (lt_min (hB_pos n hn1) one_pos)
  have hA_lim' : Tendsto (fun n ↦ max (A n) 1) atTop (𝓝 1) := hA_lim.max_left
  have hB_lim : Tendsto (fun n ↦ min (B n) 1) atTop (𝓝 1) :=
    tendsto_min_one_of_eventually_one_sub_le hB_ev
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n ↦ max (A n) 1 / min (B n) 1) atTop (𝓝 ((1 : ℝ) / 1)) :=
        hA_lim'.div hB_lim one_ne_zero
      simpa only [div_one] using h0
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [c, Nat.pos_iff_ne_zero.mp hn]
  refine ⟨hc_pos, hc_lim, fun n hn ↦ ?_⟩
  have hmin_pos : 0 < min (B n) 1 := lt_min (hB_pos n hn) one_pos
  have h1 : A n ≤ max (A n) 1 := le_max_left _ _
  have h2 : min (B n) 1 ≤ B n := min_le_left _ _
  have hc_eq : c n = max (A n) 1 / min (B n) 1 := by simp [c, Nat.pos_iff_ne_zero.mp hn]
  rw [hc_eq]
  exact div_le_div₀ (le_trans (hA_pos n hn).le h1) h1 hmin_pos h2

private lemma ellipse_dist_denom_eq {ρ : ℝ} (hρ : 1 < ρ) :
    ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ ∧ 0 < ρ + ρ⁻¹ - 2 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨by field_simp [hρ0.ne']; ring, ?_⟩
  have := bernsteinDist_pos hρ
  rw [bernsteinDist_def] at this
  linarith

end Helpers

section Theorem41AndTheorem42

/-- **Theorem 4.1(i)** (eq. `(4.1)`, `ExpConv-arXiv-Sept2011.tex:885–896`, `c ≅ 1` sequence form):
for `ρ > 1` and `λ > 0`, there is a positive sequence `c n → 1` independent of `u`, `M_ρ`, and `x`
bounding the Gegenbauer–Gauss interpolation error uniformly on `[-1, 1]` for all `n ≥ 1`. -/
theorem gegenbauerGaussInterp_error_pos {ρ lam : ℝ} (hρ : 1 < ρ) (hlam : 0 < lam) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            c n * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
              ((n : ℝ) ^ lam / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by linarith)
  let A : ℕ → ℝ := fun n ↦
    (gegenbauerPoly ℝ lam (n + 1)).eval 1 / ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam))
  let B : ℕ → ℝ := fun n ↦
    gegenbauerMinMod ρ lam n /
      ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / Real.Gamma lam * (1 + ρ⁻¹ ^ 2) ^ (-lam))
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else max (A n) 1 / min (B n) 1
  have hA_pos : ∀ n, 1 ≤ n → 0 < A n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (eval_one_gegenbauerPoly_pos hlam (n + 1)) (by positivity)
  have hB_pos : ∀ n, 1 ≤ n → 0 < B n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (gegenbauerMinMod_spec hρ (by linarith) hlam.ne' n).1 (by positivity)
  have hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n := by
    intro η hη0 hη1
    filter_upwards [gegenbauerMinMod_ratio_eventually_ge hρ (by linarith) hlam.ne' η hη0 hη1]
      with n hn
    simpa only [B, hlam, ↓reduceIte, abs_of_pos hΓlam] using hn
  obtain ⟨hc_pos, hc_lim, hAB⟩ :=
    tendsto_c_ratio_seq hA_pos hB_pos (eval_one_gegenbauerPoly_asymptotic hlam) hB_ev
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := gegenbauerMinMod_spec hρ (by linarith) hlam.ne' n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmain := abs_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero (by linarith) hlam.ne' (n + 1))
    (injective_gegenbauerGaussNodes (by linarith) n)
    (gegenbauerGaussNodes_mem_Icc (by linarith) n)
    (eval_gegenbauerPoly_gegenbauerGaussNodes (by linarith) n)
    hm_pos hm_lb hM_ρ hu_ub hx
  change |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤ _ at hmain
  have hnum_le : |(gegenbauerPoly ℝ lam (n + 1)).eval x| ≤
      A n * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam)) := by
    have hev : (gegenbauerPoly ℝ lam (n + 1)).eval 1 =
        A n * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam)) := by
      dsimp [A]; exact (div_mul_cancel₀ _ (by positivity)).symm
    exact (abs_gegenbauerPoly_eval_le_of_pos hlam (n + 1) hx).trans_eq hev
  have hden_eq : gegenbauerMinMod ρ lam n =
      B n * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / Real.Gamma lam * (1 + ρ⁻¹ ^ 2) ^ (-lam)) := by
    dsimp [B]; exact (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨hdist_eq, hdist_pos⟩ := ellipse_dist_denom_eq hρ
  have hstep1 : (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        (|(gegenbauerPoly ℝ lam (n + 1)).eval x| / gegenbauerMinMod ρ lam n) ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((A n * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam))) /
          gegenbauerMinMod ρ lam n) := by gcongr
  have hrpow_sub : (n : ℝ) ^ (2 * lam - 1) / (n : ℝ) ^ (lam - 1) = (n : ℝ) ^ lam := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  have hident :
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((A n * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam))) / gegenbauerMinMod ρ lam n) =
      (A n / B n) * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
        (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
        ((n : ℝ) ^ lam / ρ ^ n) := by
    rw [hden_eq, hdist_eq, ← hrpow_sub]
    have hBne : B n ≠ 0 := (hB_pos n hn).ne'
    have hρ1 : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
    have hrpow1 : (n : ℝ) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h1p : (1 + ρ⁻¹ ^ 2) ^ (-lam) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ρ⁻¹ ^ 2) _).ne'
    field_simp [hBne, hΓlam.ne', hΓ2lam.ne', hρ0.ne', hρ1, hrpow1, h1p, (pow_pos hρ0 n).ne']
    simp only [pow_succ]; ring
  have hfac_nn : 0 ≤ (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) * ((n : ℝ) ^ lam / ρ ^ n) := by
    positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ _ := hmain.trans hstep1
    _ = (A n / B n) * ((Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((n : ℝ) ^ lam / ρ ^ n)) := by rw [hident]; ring
    _ ≤ c n * _ := mul_le_mul_of_nonneg_right (hAB n hn) hfac_nn
    _ = _ := by ring

/-- **Theorem 4.1(i)** (eq. `(4.1)`, `ExpConv-arXiv-Sept2011.tex:885–896`, asymptotic `1 + η` form):
for `ρ > 1`, `λ > 0`, and `η > 0`, there is `N ≥ 1` independent of `u`, `M_ρ`, and `x` such that
the error bound holds with leading factor `1 + η` for all `n ≥ N`. -/
theorem gegenbauerGaussInterp_error_pos_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : 0 < lam) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            (1 + η) * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
              ((n : ℝ) ^ lam / ρ ^ n) := by
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussInterp_error_pos hρ hlam
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam
  have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_nn : 0 ≤ (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) * ((n : ℝ) ^ lam / ρ ^ n) := by
    positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ c n * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
            (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((n : ℝ) ^ lam / ρ ^ n) := hbound hU hρU hu hu_real hM_ρ hu_ub n hn1 x hx
    _ = c n * ((Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((n : ℝ) ^ lam / ρ ^ n)) := by ring
    _ ≤ (1 + η) * ((Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((n : ℝ) ^ lam / ρ ^ n)) := mul_le_mul_of_nonneg_right hcn hfac_nn
    _ = (1 + η) * (Real.Gamma lam * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam) * (ρ - 1) ^ 2 * (1 + ρ⁻¹ ^ 2) ^ (-lam))) *
          ((n : ℝ) ^ lam / ρ ^ n) := by ring

/-- **Theorem 4.1(ii)** (eq. `(4.2)`, `ExpConv-arXiv-Sept2011.tex:885–906`):
for `ρ > 1`, `-1/2 < λ < 0`, and any `ρ`-independent constant `D > 0` satisfying Szegő's bound
`|C_n^λ(x)| ≤ D n^{λ - 1}` for all `n ≥ 1` and `x ∈ [-1, 1]` (eq. `(2.7)`,
`ExpConv-arXiv-Sept2011.tex:269`; provided by `exists_const_abs_gegenbauerPoly_eval_le`), there
exists a positive sequence `c n → 1` independent of `u`, `M_ρ`, and `x` such that the error decays
as `O(ρ^{-n})` uniformly on `[-1, 1]` for all `n ≥ 1`. -/
theorem gegenbauerGaussInterp_error_neg {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 0) (D : ℝ) (hD_pos : 0 < D)
    (hD : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
      |(gegenbauerPoly ℝ lam n).eval x| ≤ D * (n : ℝ) ^ (lam - 1)) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
          |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤
            c n * (D * |Real.Gamma lam| * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              ((ρ - 1) ^ 2 * (1 - ρ⁻¹ ^ 2) ^ (-lam))) / ρ ^ n := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have hΓlam_pos : 0 < |Real.Gamma lam| :=
    abs_pos.mpr (gamma_ne_zero_of_neg_half_lt hlam1 hlam2.ne)
  let B : ℕ → ℝ := fun n ↦
    gegenbauerMinMod ρ lam n /
      ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| * (1 - ρ⁻¹ ^ 2) ^ (-lam))
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else max (1 : ℝ) 1 / min (B n) 1
  have hB_pos : ∀ n, 1 ≤ n → 0 < B n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (gegenbauerMinMod_spec hρ hlam1 hlam2.ne n).1 (by positivity)
  have hB_ev : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n in atTop, 1 - η ≤ B n := by
    intro η hη0 hη1
    filter_upwards [gegenbauerMinMod_ratio_eventually_ge hρ hlam1 hlam2.ne η hη0 hη1]
      with n hn
    have hnot : ¬(0 < lam) := not_lt.mpr hlam2.le
    simpa only [B, hnot, ↓reduceIte] using hn
  obtain ⟨hc_pos, hc_lim, h1B⟩ :=
    tendsto_c_ratio_seq (fun _ _ ↦ one_pos) hB_pos tendsto_const_nhds hB_ev
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn x hx ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := gegenbauerMinMod_spec hρ hlam1 hlam2.ne n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmain := abs_sub_interp_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero hlam1 hlam2.ne (n + 1))
    (injective_gegenbauerGaussNodes hlam1 n) (gegenbauerGaussNodes_mem_Icc hlam1 n)
    (eval_gegenbauerPoly_gegenbauerGaussNodes hlam1 n) hm_pos hm_lb hM_ρ hu_ub hx
  change |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x| ≤ _ at hmain
  have hnum_le : |(gegenbauerPoly ℝ lam (n + 1)).eval x| ≤ D * (n : ℝ) ^ (lam - 1) := by
    have h1 := hD (n + 1) (by omega) x hx
    have h2 : ((n + 1 : ℕ) : ℝ) ^ (lam - 1) ≤ (n : ℝ) ^ (lam - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos (by push_cast; linarith) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hD_pos.le)
  have hden_eq : gegenbauerMinMod ρ lam n =
      B n * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| * (1 - ρ⁻¹ ^ 2) ^ (-lam)) := by
    dsimp [B]; exact (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨hdist_eq, hdist_pos⟩ := ellipse_dist_denom_eq hρ
  have hstep1 : (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        (|(gegenbauerPoly ℝ lam (n + 1)).eval x| / gegenbauerMinMod ρ lam n) ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((D * (n : ℝ) ^ (lam - 1)) / gegenbauerMinMod ρ lam n) := by gcongr
  have hident :
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((D * (n : ℝ) ^ (lam - 1)) / gegenbauerMinMod ρ lam n) =
      (1 / B n) * (D * |Real.Gamma lam| * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
        ((ρ - 1) ^ 2 * (1 - ρ⁻¹ ^ 2) ^ (-lam))) / ρ ^ n := by
    rw [hden_eq, hdist_eq]
    set b_den : ℝ := (1 - ρ⁻¹ ^ 2) ^ (-lam)
    have hBne : B n ≠ 0 := (hB_pos n hn).ne'
    have hρ1 : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
    have hrpow1 : (n : ℝ) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have h1m : b_den ≠ 0 := (Real.rpow_pos_of_pos h1mr _).ne'
    field_simp [hBne, hΓlam_pos.ne', hρ0.ne', hρ1, hrpow1, h1m, (pow_pos hρ0 n).ne']
    simp only [pow_succ]; ring
  have hfac_nn : 0 ≤ (D * |Real.Gamma lam| * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      ((ρ - 1) ^ 2 * (1 - ρ⁻¹ ^ 2) ^ (-lam))) / ρ ^ n := by positivity
  calc |(u (x : ℂ)).re - (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).eval x|
      ≤ _ := hmain.trans hstep1
    _ = (1 / B n) * ((D * |Real.Gamma lam| * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          ((ρ - 1) ^ 2 * (1 - ρ⁻¹ ^ 2) ^ (-lam))) / ρ ^ n) := by rw [hident]; ring
    _ ≤ c n * _ := mul_le_mul_of_nonneg_right (h1B n hn) hfac_nn
    _ = _ := by ring

/-- **Theorem 4.2** (eqs. `(4.10)–(4.11)`, `ExpConv-arXiv-Sept2011.tex:988–1007`,
`c ≅ 1` sequence form):
for `ρ > 1`, `λ > -1/2` (`λ ≠ 0`), there is a positive sequence `c n → 1` independent of `u`,
`M_ρ`, and the node index `j` bounding `|(u - I_n u)'(x_j)|` for all `n ≥ 1` and all
Gegenbauer–Gauss nodes `x_j`. -/
theorem gegenbauerGaussInterp_deriv_at_node_error {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧ Tendsto c atTop (𝓝 1) ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (n + 1),
          |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussNodes lam n j) -
            (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussNodes lam n j)| ≤
            c n * (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
              (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
              ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have hlam1_pos : 0 < lam + 1 := by linarith
  have hΓlam_pos : 0 < |Real.Gamma lam| := abs_pos.mpr (gamma_ne_zero_of_neg_half_lt hlam hne)
  have hΓ2lam2 : 0 < Real.Gamma (2 * lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  let b_den : ℝ := if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam)
  let b_num : ℝ := if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam
  have hb_den_pos : 0 < b_den := by dsimp [b_den]; split_ifs <;> positivity
  have hb_inv : b_den⁻¹ = b_num := by
    dsimp [b_den, b_num]
    split_ifs
    · rw [← Real.rpow_neg (by positivity), neg_neg]
    · rw [← Real.rpow_neg h1mr.le, neg_neg]
  let A : ℕ → ℝ := fun n ↦
    (gegenbauerPoly ℝ (lam + 1) n).eval 1 / ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))
  let B : ℕ → ℝ := fun n ↦
    gegenbauerMinMod ρ lam n /
      ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| * b_den)
  let c : ℕ → ℝ := fun n ↦ if n = 0 then 1 else max (A n) 1 / min (B n) 1
  have hA_pos : ∀ n, 1 ≤ n → 0 < A n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (eval_one_gegenbauerPoly_pos hlam1_pos n) (by positivity)
  have hB_pos : ∀ n, 1 ≤ n → 0 < B n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_pos (gegenbauerMinMod_spec hρ hlam hne n).1 (by positivity)
  have hA_lim0 : Tendsto A atTop (𝓝 1) := by
    have h := tendsto_eval_one_gegenbauerPoly_asymptotic hlam1_pos
    rwa [show 2 * (lam + 1) - 1 = 2 * lam + 1 by ring,
      show 2 * (lam + 1) = 2 * lam + 2 by ring] at h
  obtain ⟨hc_pos, hc_lim, hAB⟩ := tendsto_c_ratio_seq hA_pos hB_pos hA_lim0
    (gegenbauerMinMod_ratio_eventually_ge hρ hlam hne)
  refine ⟨c, hc_pos, hc_lim, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn j ↦ ?_⟩
  obtain ⟨hm_pos, hm_lb⟩ := gegenbauerMinMod_spec hρ hlam hne n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmain := abs_deriv_sub_interp_at_node_le_of_ellipse hρ hU hρU hu hu_real
    (natDegree_gegenbauerPoly_of_ne_zero hlam hne (n + 1)) (injective_gegenbauerGaussNodes hlam n)
    (gegenbauerGaussNodes_mem_Icc hlam n) (eval_gegenbauerPoly_gegenbauerGaussNodes hlam n)
    hm_pos hm_lb hM_ρ hu_ub j
  change |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussNodes lam n j) -
    (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval
      (gegenbauerGaussNodes lam n j)| ≤ _ at hmain
  have hderiv_le : |(gegenbauerPoly ℝ lam (n + 1)).derivative.eval
        (gegenbauerGaussNodes lam n j)| ≤
      2 * |lam| * (A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2))) := by
    rw [derivative_gegenbauerPoly, eval_mul, eval_C, abs_mul, abs_mul, abs_of_pos two_pos]
    have hbound := abs_gegenbauerPoly_eval_le_of_pos hlam1_pos n
      (gegenbauerGaussNodes_mem_Icc hlam n j)
    have hev : (gegenbauerPoly ℝ (lam + 1) n).eval 1 =
        A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2)) := by
      dsimp [A]; exact (div_mul_cancel₀ _ (by positivity)).symm
    rw [hev] at hbound
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  have hden_eq : gegenbauerMinMod ρ lam n =
      B n * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam| * b_den) := by
    dsimp [B]; exact (div_mul_cancel₀ _ (by positivity)).symm
  obtain ⟨hdist_eq, hdist_pos⟩ := ellipse_dist_denom_eq hρ
  have hstep1 : (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        (|(gegenbauerPoly ℝ lam (n + 1)).derivative.eval (gegenbauerGaussNodes lam n j)| /
          gegenbauerMinMod ρ lam n) ≤
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((2 * |lam| * (A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2)))) /
          gegenbauerMinMod ρ lam n) := by gcongr
  have hrpow_sub : (n : ℝ) ^ (2 * lam + 1) / (n : ℝ) ^ (lam - 1) = (n : ℝ) ^ (lam + 2) := by
    rw [← Real.rpow_sub hn_pos]; congr 1; ring
  have hΓ_id := abs_gamma_mul_self_of_neg_half_lt hlam hne
  have hident :
      (M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) / (ρ + ρ⁻¹ - 2)) *
        ((2 * |lam| * (A n * ((n : ℝ) ^ (2 * lam + 1) / Real.Gamma (2 * lam + 2)))) /
          gegenbauerMinMod ρ lam n) =
      (A n / B n) * (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
        (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) * b_num * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
    rw [hden_eq, hdist_eq, ← hb_inv, ← hΓ_id, ← hrpow_sub]
    have hBne : B n ≠ 0 := (hB_pos n hn).ne'
    have hρ1 : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
    have hrpow1 : (n : ℝ) ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hBne, hΓlam_pos.ne', hΓ2lam2.ne', hρ0.ne', hρ1, hrpow1, hb_den_pos.ne',
      (pow_pos hρ0 n).ne']
    simp only [pow_succ]; ring
  have hfac_nn : 0 ≤ (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) * b_num * ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
    have hΓ1_pos : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos hlam1_pos
    have hb_num_pos : 0 < b_num := by dsimp [b_num]; split_ifs <;> positivity
    positivity
  calc |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussNodes lam n j) -
          (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval
            (gegenbauerGaussNodes lam n j)|
      ≤ _ := hmain.trans hstep1
    _ = (A n / B n) * ((2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) * b_num * ((n : ℝ) ^ (lam + 2) / ρ ^ n)) := by
        rw [hident]; ring
    _ ≤ c n * _ := mul_le_mul_of_nonneg_right (hAB n hn) hfac_nn
    _ = _ := by dsimp [b_num]; ring

/-- **Theorem 4.2** (eqs. `(4.10)–(4.11)`, `ExpConv-arXiv-Sept2011.tex:988–1007`,
asymptotic `1 + η` form):
for `ρ > 1`, `λ > -1/2` (`λ ≠ 0`), and `η > 0`, there exists `N ≥ 1` independent of `u`, `M_ρ`,
and `j` such that the nodal spectral differentiation error bound holds with leading factor `1 + η`
for all `n ≥ N`. -/
theorem gegenbauerGaussInterp_deriv_at_node_error_eventually {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ {U : Set ℂ} {M_ρ : ℝ} {u : ℂ → ℂ},
        IsOpen U → closure (bernsteinEllipse ρ) ⊆ U →
        DifferentiableOn ℂ u U → (∀ t ∈ Icc (-1 : ℝ) 1, (u t).im = 0) →
        0 ≤ M_ρ → (∀ z ∈ bernsteinEllipseBoundary ρ, ‖u z‖ ≤ M_ρ) →
        ∀ n : ℕ, N ≤ n → ∀ j : Fin (n + 1),
          |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussNodes lam n j) -
            (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval
              (gegenbauerGaussNodes lam n j)| ≤
            (1 + η) * (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
              (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
              (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
              ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by
  obtain ⟨c, _, hc_lim, hbound⟩ := gegenbauerGaussInterp_deriv_at_node_error hρ hlam hne
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hc_lim) η hη
  refine ⟨max N0 1, le_max_right _ _, fun {U M_ρ u} hU hρU hu hu_real hM_ρ hu_ub n hn j ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hcn : c n ≤ 1 + η := by
    have hd := hN0 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  have hΓ1_pos : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2lam2 : 0 < Real.Gamma (2 * lam + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hb_pos : 0 < if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam := by
    split_ifs <;> positivity
  have hfac_nn : 0 ≤ (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
      (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
      (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
      ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by positivity
  calc |deriv (fun t : ℝ ↦ (u t).re) (gegenbauerGaussNodes lam n j) -
          (gegenbauerGaussInterp lam n (fun t ↦ (u t).re)).derivative.eval
            (gegenbauerGaussNodes lam n j)|
      ≤ c n * (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
            (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
          ((n : ℝ) ^ (lam + 2) / ρ ^ n) := hbound hU hρU hu hu_real hM_ρ hu_ub n hn1 j
    _ = c n * ((2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
          ((n : ℝ) ^ (lam + 2) / ρ ^ n)) := by ring
    _ ≤ (1 + η) * ((2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
          ((n : ℝ) ^ (lam + 2) / ρ ^ n)) := mul_le_mul_of_nonneg_right hcn hfac_nn
    _ = (1 + η) * (2 * Real.Gamma (lam + 1) * M_ρ * Real.sqrt (ρ ^ 2 + ρ⁻¹ ^ 2) /
          (Real.Gamma (2 * lam + 2) * (ρ - 1) ^ 2)) *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ lam else (1 - ρ⁻¹ ^ 2) ^ lam) *
          ((n : ℝ) ^ (lam + 2) / ρ ^ n) := by ring

end Theorem41AndTheorem42

end Papers.arxiv_1109_5509
