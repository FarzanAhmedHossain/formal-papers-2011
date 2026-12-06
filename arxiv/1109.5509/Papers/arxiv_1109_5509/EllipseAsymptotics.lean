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

public import Papers.arxiv_1109_5509.RemainderAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotic Estimates on the Bernstein Ellipse and Lower Bounds

Formalizes Theorem 3.2 (equation `(3.21)`), the limiting ratio `(3.25)`,
the Bernstein-ellipse lower bound `(4.6)`, and the endpoint growth asymptotic `(4.7)` of Xie,
Wang, and Zhao (`arXiv:1109.5509`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.gegenbauer_joukowsky_asymptotic_of_eps`,
  `Papers.arxiv_1109_5509.gegenbauer_joukowsky_asymptotic`:
  Theorem 3.2 (eq. `(3.21)`, `ExpConv-arXiv-Sept2011.tex:642–653`).
* `Papers.arxiv_1109_5509.tendsto_eval_gegenbauerPoly_joukowsky_div`:
  asymptotic limit `(3.25)` (`ExpConv-arXiv-Sept2011.tex:720–725`).
* `Papers.arxiv_1109_5509.norm_eval_gegenbauerPoly_joukowsky_ge`:
  lower bound `(4.6)` (`ExpConv-arXiv-Sept2011.tex:947–954`) on `‖C_{n+1}^λ(z)‖` along `E_ρ`.
* `Papers.arxiv_1109_5509.eval_one_gegenbauerPoly_asymptotic`:
  endpoint asymptotic `(4.7)` (`ExpConv-arXiv-Sept2011.tex:958–959`) for `C_{n+1}^λ(1)`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Theorem 3.2 (`eqs. (3.21)–(3.24)`, `ExpConv-arXiv-Sept2011.tex:642–653`):
    `gegenbauer_joukowsky_asymptotic_of_eps`, `gegenbauer_joukowsky_asymptotic`.
  - Eq. `(3.25)` (`ExpConv-arXiv-Sept2011.tex:720–725`):
    `tendsto_eval_gegenbauerPoly_joukowsky_div`.
  - Eq. `(4.6)` (`ExpConv-arXiv-Sept2011.tex:947–954`): `norm_eval_gegenbauerPoly_joukowsky_ge`.
  - Eq. `(4.7)` (`ExpConv-arXiv-Sept2011.tex:958–959`): `eval_one_gegenbauerPoly_asymptotic`.

## Formalization notes

* In equation `(3.25)` (`ExpConv-arXiv-Sept2011.tex:720–725`), the denominator of
  `C_n^λ(z) / g_n^λ` omits the factor `w^n` present in `(3.21)`; the true limit is
  `C_n^λ(z) / (g_n^λ w^n) → (1 - w^{-2})^{-λ}`.
-/

public section

noncomputable section

open Complex Filter Finset Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1109_5509

section Helpers

private lemma abs_log_one_add_sub_le_sq {t : ℝ} (ht1 : -1 / 2 ≤ t) (_ht2 : t ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have hub : Real.log (1 + t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
    linarith
  have hlb : t - t ^ 2 ≤ Real.log (1 + t) := by
    by_cases ht0 : 0 ≤ t
    · let fn : ℝ → ℝ := fun s ↦ Real.log (1 + s) - s + s ^ 2
      have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
          HasDerivAt fn (s * (1 + 2 * s) / (1 + s)) s := by
        intro s hs
        have hs1 : 1 + s ≠ 0 := by linarith [show (0 : ℝ) ≤ s from hs]
        have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log hs1)
        have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * s ^ (2 - 1)) s :=
          hasDerivAt_pow 2 s
        refine ((hd1.sub (hasDerivAt_id s)).add hd2).congr_deriv ?_
        norm_num
        field_simp [hs1]
        ring
      have hmono : MonotoneOn fn (Set.Ici (0 : ℝ)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
        have hs' : 0 ≤ s := interior_subset hs
        exact div_nonneg (mul_nonneg hs' (by linarith)) (by linarith)
      have h0 := hmono le_rfl ht0 ht0
      dsimp [fn] at h0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h0
      linarith
    · push Not at ht0
      let fn : ℝ → ℝ := fun s ↦ s - s ^ 2 - Real.log (1 + s)
      have hderiv : ∀ s ∈ Set.Icc (-1 / 2 : ℝ) 0,
          HasDerivAt fn (-s * (1 + 2 * s) / (1 + s)) s := by
        intro s hs
        have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
        have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s := by
          simpa [div_eq_mul_inv] using
            (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).log hs1)
        have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * s ^ (2 - 1)) s :=
          hasDerivAt_pow 2 s
        refine (((hasDerivAt_id s).sub hd2).sub hd1).congr_deriv ?_
        norm_num
        field_simp [hs1]
        ring
      have hmono : MonotoneOn fn (Set.Icc (-1 / 2 : ℝ) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1 / 2) 0)
          (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
        have hs' := interior_subset hs
        exact div_nonneg (mul_nonneg (by linarith [hs'.2]) (by linarith [hs'.1]))
          (by linarith [hs'.1])
      have h0 := hmono ⟨ht1, ht0.le⟩ ⟨by norm_num, le_rfl⟩ ht0.le
      dsimp [fn] at h0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero,
        Real.log_one] at h0
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma gegenbauerCoeff_gamma_exp_err {lam : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → 1 ≤ (k : ℝ) + lam →
      Real.exp (-C / (k : ℝ)) ≤
          Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1) ∧
        Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1) ≤
          Real.exp (C / (k : ℝ)) := by
  let K0 : ℕ := Nat.ceil (2 * |lam|)
  let baseC : ℝ := 1 + 2 * lam ^ 2 + |lam|
  let finC : ℝ := ∑ j ∈ Finset.range (K0 + 1),
    (j : ℝ) * |Real.log (Real.Gamma lam * gegenbauerCoeff lam j / ((j : ℝ) + lam) ^ (lam - 1))|
  refine ⟨baseC + finC, by
    have : 0 ≤ finC := Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp [baseC]; positivity, ?_⟩
  intro k hk hklam
  have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk_cast
  have hklam_pos : 0 < (k : ℝ) + lam := zero_lt_one.trans_le hklam
  have hgb := gegenbauerCoeff_gamma_bounds hlam hne hk hklam
  by_cases hbig : 2 * |lam| ≤ (k : ℝ)
  · have ht1 : -1 / 2 ≤ lam / (k : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hk_pos]
      linarith [neg_abs_le lam]
    have ht2 : lam / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      linarith [le_abs_self lam]
    have hlog_sq := abs_log_one_add_sub_le_sq ht1 ht2
    have h1t_pos : 0 < 1 + lam / (k : ℝ) := by linarith
    have hexp_log : (1 + lam / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) * Real.exp (-lam) =
        Real.exp (((k : ℝ) + 1 / 2) * (Real.log (1 + lam / (k : ℝ)) - lam / (k : ℝ)) +
          lam / (2 * (k : ℝ))) := by
      rw [Real.rpow_def_of_pos h1t_pos, ← Real.exp_add]
      congr 1
      field_simp [hk_pos.ne']
      ring
    have herr_abs :
        |((k : ℝ) + 1 / 2) * (Real.log (1 + lam / (k : ℝ)) - lam / (k : ℝ)) +
          lam / (2 * (k : ℝ))| ≤ (2 * lam ^ 2 + |lam|) / (k : ℝ) := by
      calc
        |((k : ℝ) + 1 / 2) * (Real.log (1 + lam / (k : ℝ)) - lam / (k : ℝ)) +
            lam / (2 * (k : ℝ))|
            ≤ |((k : ℝ) + 1 / 2) * (Real.log (1 + lam / (k : ℝ)) - lam / (k : ℝ))| +
              |lam / (2 * (k : ℝ))| := abs_add_le _ _
        _ = ((k : ℝ) + 1 / 2) * |Real.log (1 + lam / (k : ℝ)) - lam / (k : ℝ)| +
              |lam| / (2 * (k : ℝ)) := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < (k : ℝ) + 1 / 2), abs_div,
                abs_of_pos (mul_pos two_pos hk_pos)]
        _ ≤ ((k : ℝ) + 1 / 2) * (lam / (k : ℝ)) ^ 2 + |lam| / (2 * (k : ℝ)) := by gcongr
        _ ≤ (2 * lam ^ 2 + |lam|) / (k : ℝ) := by
              have h1 : ((k : ℝ) + 1 / 2) * (lam / (k : ℝ)) ^ 2 ≤ 2 * lam ^ 2 / (k : ℝ) := by
                rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
                have hkk : ((k : ℝ) + 1 / 2) * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
                nlinarith [mul_le_mul_of_nonneg_right hkk (sq_nonneg lam)]
              have h2 : |lam| / (2 * (k : ℝ)) ≤ |lam| / (k : ℝ) :=
                div_le_div_of_nonneg_left (abs_nonneg _) hk_pos (by linarith)
              linarith [show 2 * lam ^ 2 / (k : ℝ) + |lam| / (k : ℝ) =
                (2 * lam ^ 2 + |lam|) / (k : ℝ) by ring]
    have h12k : 1 / (12 * (k : ℝ)) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    have h12kl : 1 / (12 * ((k : ℝ) + lam)) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    have hfin_nn : 0 ≤ finC := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hgb1 := hgb.1
    have hgb2 := hgb.2
    rw [mul_assoc (Real.exp _), hexp_log, ← Real.exp_add] at hgb1
    rw [mul_assoc (Real.exp _), hexp_log, ← Real.exp_add] at hgb2
    refine ⟨(Real.exp_le_exp.mpr ?_).trans hgb1, hgb2.trans (Real.exp_le_exp.mpr ?_)⟩
    · have h12k_neg : -1 / (k : ℝ) ≤ -1 / (12 * (k : ℝ)) := by
        rw [neg_div, neg_div]
        linarith
      have hdiv_le : -(baseC + finC) / (k : ℝ) ≤
          -1 / (k : ℝ) - (2 * lam ^ 2 + |lam|) / (k : ℝ) := by
        rw [neg_div, neg_div, sub_eq_add_neg, ← neg_add, neg_le_neg_iff]
        have : 1 / (k : ℝ) + (2 * lam ^ 2 + |lam|) / (k : ℝ) = baseC / (k : ℝ) := by
          dsimp [baseC]; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      linarith [neg_le_of_abs_le herr_abs]
    · have hdiv_le : 1 / (k : ℝ) + (2 * lam ^ 2 + |lam|) / (k : ℝ) ≤ (baseC + finC) / (k : ℝ) := by
        have : 1 / (k : ℝ) + (2 * lam ^ 2 + |lam|) / (k : ℝ) = baseC / (k : ℝ) := by
          dsimp [baseC]; ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      linarith [le_of_abs_le herr_abs]
  · push Not at hbig
    have hk_le : k ≤ K0 := (Nat.lt_ceil.mpr hbig).le
    set q : ℝ := Real.Gamma lam * gegenbauerCoeff lam k / ((k : ℝ) + lam) ^ (lam - 1)
    have h1lam_pos : 0 < 1 + lam / (k : ℝ) := by
      rw [one_add_div hk_pos.ne']
      exact div_pos hklam_pos hk_pos
    have hq_pos : 0 < q := lt_of_lt_of_le (mul_pos (mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos h1lam_pos _)) (Real.exp_pos _)) hgb.1
    have hterm_le : (k : ℝ) * |Real.log q| ≤ finC :=
      Finset.single_le_sum (f := fun j : ℕ ↦ (j : ℝ) *
          |Real.log (Real.Gamma lam * gegenbauerCoeff lam j / ((j : ℝ) + lam) ^ (lam - 1))|)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) (abs_nonneg _))
        (Finset.mem_range.mpr (by omega))
    have habs_le : |Real.log q| ≤ (baseC + finC) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hbase0 : 0 ≤ baseC := by dsimp [baseC]; positivity
      nlinarith [mul_comm (k : ℝ) |Real.log q|]
    have hbounds := abs_le.mp habs_le
    refine ⟨?_, ?_⟩
    · have h1 := Real.exp_le_exp.mpr hbounds.1
      rw [Real.exp_log hq_pos, ← neg_div] at h1
      exact h1
    · have h1 := Real.exp_le_exp.mpr hbounds.2
      rwa [Real.exp_log hq_pos] at h1

private lemma rpow_one_sub_taylor_bound (lam : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      |(1 - x) ^ (lam - 1) - (1 + (1 - lam) * x)| ≤ C * x ^ 2 := by
  let B3 : ℝ := max 1 ((1 / 2 : ℝ) ^ (lam - 3))
  let M : ℝ := |1 - lam| * |lam - 2| * B3 + 1
  refine ⟨M, by dsimp [M, B3]; positivity, ?_⟩
  intro x hx0 hx1
  let h : ℝ → ℝ := fun s ↦ (1 - lam) * (1 - (1 - s) ^ (lam - 2))
  let g : ℝ → ℝ := fun s ↦ (1 - s) ^ (lam - 1) - (1 + (1 - lam) * s)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt h ((1 - lam) * (lam - 2) * (1 - s) ^ (lam - 3)) s := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (lam - 2))
        ((lam - 2) * (1 - s) ^ ((lam - 2) - 1) * (-1)) s :=
      (hd1.rpow_const (p := lam - 2) (Or.inl h1s.ne')).congr_deriv (by ring)
    refine (((hasDerivAt_const s (1 : ℝ)).sub hd2).const_mul (1 - lam)).congr_deriv ?_
    have hexp : (lam - 2) - 1 = lam - 3 := by ring
    rw [hexp]; ring
  have hh_bound : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), |h s| ≤ M * s := by
    intro s hs
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h)
      (f' := fun t : ℝ ↦ (1 - lam) * (lam - 2) * (1 - t) ^ (lam - 3))
      (fun t ht ↦ (hh_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith [ht.2]) _)]
        have hrpow_le : (1 - t) ^ (lam - 3) ≤ B3 := by
          by_cases h3 : 0 ≤ lam - 3
          · exact (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) h3).trans
              (le_max_left _ _)
          · push Not at h3
            exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [ht.2]) h3.le).trans
              (le_max_right _ _)
        have hmul_le : |1 - lam| * |lam - 2| * (1 - t) ^ (lam - 3) ≤ M := by
          have : |1 - lam| * |lam - 2| * (1 - t) ^ (lam - 3) ≤
              |1 - lam| * |lam - 2| * B3 :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
          dsimp [M]; linarith
        exact hmul_le)
      (convex_Icc 0 (1 / 2)) ⟨le_rfl, by norm_num⟩ hs
    simp only [h, sub_zero, Real.one_rpow, sub_self, mul_zero, Real.norm_eq_abs] at hnorm
    rwa [abs_of_nonneg hs.1] at hnorm
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (-h s) s := by
    intro s hs
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (lam - 1))
        ((lam - 1) * (1 - s) ^ ((lam - 1) - 1) * (-1)) s :=
      (hd1.rpow_const (p := lam - 1) (Or.inl h1s.ne')).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun t : ℝ ↦ 1 + (1 - lam) * t) (1 - lam) s :=
      ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).const_mul (1 - lam))).congr_deriv
        (by ring)
    refine (hd2.sub hd3).congr_deriv ?_
    dsimp [h]
    have hexp : (lam - 1) - 1 = lam - 2 := by ring
    rw [hexp]; ring
  have hnorm_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun s ↦ -h s)
    (fun s hs ↦ (hg_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_neg]
      exact (hh_bound s ⟨hs.1, hs.2.trans hx1⟩).trans
        (mul_le_mul_of_nonneg_left hs.2 (by dsimp [M, B3]; positivity)))
    (convex_Icc 0 x) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩
  simp only [g, sub_zero, Real.one_rpow, mul_zero, add_zero, sub_self, Real.norm_eq_abs] at hnorm_g
  rw [abs_of_nonneg hx0] at hnorm_g
  exact hnorm_g.trans_eq (by ring)

private lemma exp_sub_one_abs_le {δ : ℝ} (_hδ1 : -1 / 2 ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    |Real.exp δ - 1| ≤ 2 * |δ| := by
  by_cases hδ0 : 0 ≤ δ
  · have hub : Real.exp δ ≤ 1 + 2 * δ := by
      have h1m : 0 < 1 - δ := by linarith
      have hexp_neg : 1 - δ ≤ (Real.exp δ)⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-δ)]
      have h1 : Real.exp δ ≤ (1 - δ)⁻¹ := by
        simpa using inv_anti₀ h1m hexp_neg
      have h2 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
        rw [inv_le_iff_one_le_mul₀ h1m]
        nlinarith
      exact h1.trans h2
    have hlb : 1 ≤ Real.exp δ := Real.one_le_exp hδ0
    rw [abs_of_nonneg (sub_nonneg.mpr hlb), abs_of_nonneg hδ0]
    linarith
  · push Not at hδ0
    have hlb : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hub : Real.exp δ ≤ 1 := Real.exp_le_one_iff.mpr hδ0.le
    rw [abs_of_nonpos (sub_nonpos.mpr hub), abs_of_neg hδ0]
    linarith

private lemma tendsto_rpow_sub_one_atTop {ε : ℝ} (hε : ε < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε - 1)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (show 0 < 1 - ε by linarith)).comp tendsto_natCast_atTop_atTop |>.congr
    fun n ↦ by simp only [Function.comp_apply, neg_sub]

private lemma tendsto_nat_mul_rpow_mul_exp_neg_rpow_zero {p c α ε : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (c * (n : ℝ) ^ ε) ^ p * Real.exp (-α * (n : ℝ) ^ ε))
      atTop (nhds 0) := by
  let M : ℕ := Nat.ceil ((1 + max p 0 * ε) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_exp : 1 + max p 0 * ε < (M : ℝ) * ε := by
    have h1 : (1 + max p 0 * ε) / ε ≤ ((M - 1 : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM_pos
    rw [div_le_iff₀ hε] at h1
    nlinarith
  let K : ℝ := c ^ p * ((M ! : ℝ) / α ^ M)
  have hlim : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (1 + max p 0 * ε - (M : ℝ) * ε))
      atTop (nhds 0) := by
    simpa using (tendsto_rpow_sub_one_atTop (ε := 1 + max p 0 * ε - (M : ℝ) * ε + 1)
      (by linarith)).const_mul K |>.congr fun n ↦ by congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_nonneg (mul_nonneg hn_pos.le (Real.rpow_nonneg (by positivity) _))
      (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    set u : ℝ := (n : ℝ) ^ ε
    have hu1 : 1 ≤ u := Real.one_le_rpow hn1 hε.le
    have hu_pos : 0 < u := zero_lt_one.trans_le hu1
    have hexp_lb : (α * u) ^ M / (M ! : ℝ) ≤ Real.exp (α * u) := by
      have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * u) (M + 1)
      exact (Finset.single_le_sum (f := fun k : ℕ ↦ (α * u) ^ k / (k ! : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))).trans hs
    have hexp_ub : Real.exp (-α * u) ≤ ((M ! : ℝ) / α ^ M) * u ^ (-(M : ℝ)) := by
      have h1 : Real.exp (-α * u) ≤ (M ! : ℝ) / (α * u) ^ M := by
        rw [show -α * u = -(α * u) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
        calc
          (Real.exp (α * u))⁻¹ * (α * u) ^ M
              = ((α * u) ^ M / (M ! : ℝ) / Real.exp (α * u)) * (M ! : ℝ) := by
                field_simp [Real.exp_ne_zero, (Nat.cast_ne_zero.mpr M.factorial_ne_zero)]
          _ ≤ 1 * (M ! : ℝ) :=
                mul_le_mul_of_nonneg_right ((div_le_one (Real.exp_pos _)).mpr hexp_lb)
                  (by positivity)
          _ = (M ! : ℝ) := one_mul _
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast u M, Real.rpow_neg hu_pos.le]
      field_simp [(by positivity : α ^ M ≠ 0), (Real.rpow_pos_of_pos hu_pos (M : ℝ)).ne']
    have hcp : (c * u) ^ p ≤ c ^ p * u ^ (max p 0) := by
      rw [Real.mul_rpow hc.le hu_pos.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left p 0))
        (by positivity)
    calc
      (n : ℝ) * (c * u) ^ p * Real.exp (-α * u)
          ≤ (n : ℝ) * (c ^ p * u ^ (max p 0)) * (((M ! : ℝ) / α ^ M) * u ^ (-(M : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcp hn_pos.le) hexp_ub
              (Real.exp_pos _).le (by positivity)
      _ = K * ((n : ℝ) * u ^ (max p 0) * u ^ (-(M : ℝ))) := by dsimp [K]; ring
      _ = K * (n : ℝ) ^ (1 + max p 0 * ε - (M : ℝ) * ε) := by
            congr 1
            dsimp [u]
            rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hn_pos.le,
              show (1 : ℝ) + max p 0 * ε - (M : ℝ) * ε =
                1 + (ε * max p 0 + ε * -(M : ℝ)) by ring,
              Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one, mul_assoc]

private lemma ratioDiff_asymptotic_of_eps {lam ε : ℝ} (hlam : -1 / 2 < lam) (hne : lam ≠ 0)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |gegenbauerRatioDiff lam n (Nat.floor ((n : ℝ) ^ ε))| ≤
        |1 - lam| * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
  obtain ⟨Cg, hCg, hgamma_err⟩ := gegenbauerCoeff_gamma_exp_err hlam hne
  obtain ⟨Ct, hCt, htaylor⟩ := rpow_one_sub_taylor_bound lam
  have hΓlam_ne : Real.Gamma lam ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · intro h0
      have h1 := Real.Gamma_add_one hne
      have hpos1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [h0, mul_zero] at h1; linarith
    · exact (Real.Gamma_pos_of_pos hpos).ne'
  have hlim_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε - 1)) atTop (nhds 0) :=
    tendsto_rpow_sub_one_atTop (by linarith)
  have hlim_inv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      ((4 ≤ n ∧ (n : ℝ) ^ ε ≤ (n : ℝ) / 4) ∧
        (|lam| ≤ (n : ℝ) / 4 ∧ 8 * Cg ≤ (n : ℝ))) ∧
      (|1 - lam| * (n : ℝ) ^ (ε - 1) ≤ 1 / 2 ∧
        (4 * Ct + 4 * |1 - lam| * |lam|) / (n : ℝ) ≤ 1 / 2) := by
    refine Filter.Eventually.and
      (Filter.Eventually.and (Filter.Eventually.and (eventually_ge_atTop 4) ?_)
        (Filter.Eventually.and ?_ ?_))
      (Filter.Eventually.and ?_ ?_)
    · have h1 := (Metric.tendsto_atTop.mp hlim_sub) (1 / 4) (by norm_num)
      obtain ⟨N1, hN1⟩ := h1
      filter_upwards [eventually_ge_atTop (max N1 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd := hN1 n (le_of_max_le_left hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hd
      have hmul := mul_le_mul_of_nonneg_right hd.le hn_pos.le
      have hrpow : (n : ℝ) ^ (ε - 1) * (n : ℝ) = (n : ℝ) ^ ε := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one, div_mul_cancel₀ _ hn_pos.ne']
      linarith
    · obtain ⟨N2, hN2⟩ := exists_nat_ge (4 * |lam|)
      filter_upwards [eventually_ge_atTop N2] with n hn
      have : 4 * |lam| ≤ (n : ℝ) := hN2.trans (Nat.cast_le.mpr hn)
      linarith
    · obtain ⟨N3, hN3⟩ := exists_nat_ge (8 * Cg)
      filter_upwards [eventually_ge_atTop N3] with n hn
      exact hN3.trans (Nat.cast_le.mpr hn)
    · have h1 := (Metric.tendsto_atTop.mp (hlim_sub.const_mul |1 - lam|)) (1 / 2) (by norm_num)
      obtain ⟨N4, hN4⟩ := h1
      filter_upwards [eventually_ge_atTop (max N4 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd := hN4 n (le_of_max_le_left hn)
      rw [Real.dist_eq, mul_zero, sub_zero,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hn_pos.le _))] at hd
      exact hd.le
    · obtain ⟨N5, hN5⟩ := exists_nat_ge (2 * (4 * Ct + 4 * |1 - lam| * |lam|) + 1)
      filter_upwards [eventually_ge_atTop (max N5 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hn_pos]
      have h5 : 2 * (4 * Ct + 4 * |1 - lam| * |lam|) ≤ (n : ℝ) := by
        have := hN5.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
        linarith
      linarith
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let C : ℝ := 16 * Cg + 8 * Ct + 4 * |1 - lam| * |lam| + 1
  refine ⟨C, by dsimp [C]; positivity, N, ?_⟩
  intro n hn
  obtain ⟨⟨⟨hn4, hm_quarter⟩, ⟨hlam_quarter, hCg_small⟩⟩, ⟨hlim_sub_lt, hrem_sub_lt⟩⟩ := hN n hn
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set m : ℕ := Nat.floor ((n : ℝ) ^ ε)
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hm_le_quarter : (m : ℝ) ≤ (n : ℝ) / 4 := hm_le_rpow.trans hm_quarter
  have hnm_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
    have hm_le_n : m ≤ n := Nat.cast_le (α := ℝ).mp (by linarith)
    rw [Nat.cast_sub hm_le_n]
    linarith
  have hnm1 : 1 ≤ n - m := by
    have : ((1 : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  have hnm_lam1 : 1 ≤ ((n - m : ℕ) : ℝ) + lam := by linarith [neg_abs_le lam]
  have hn_lam1 : 1 ≤ (n : ℝ) + lam := by linarith [neg_abs_le lam]
  have hnm_lam_pos : 0 < ((n - m : ℕ) : ℝ) + lam := by linarith
  have hn_lam_pos : 0 < (n : ℝ) + lam := by linarith
  obtain ⟨hgnm_lo, hgnm_hi⟩ := hgamma_err (n - m) hnm1 hnm_lam1
  obtain ⟨hgn_lo, hgn_hi⟩ := hgamma_err n (by omega) hn_lam1
  set qnm : ℝ := Real.Gamma lam * gegenbauerCoeff lam (n - m) /
    (((n - m : ℕ) : ℝ) + lam) ^ (lam - 1)
  set qn : ℝ := Real.Gamma lam * gegenbauerCoeff lam n / ((n : ℝ) + lam) ^ (lam - 1)
  have hqnm_pos : 0 < qnm := lt_of_lt_of_le (Real.exp_pos _) hgnm_lo
  have hqn_pos : 0 < qn := lt_of_lt_of_le (Real.exp_pos _) hgn_lo
  set x : ℝ := (m : ℝ) / ((n : ℝ) + lam)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx_half : x ≤ 1 / 2 := by
    dsimp [x]
    rw [div_le_div_iff₀ hn_lam_pos (by norm_num)]
    linarith [neg_abs_le lam]
  have h1x : 1 - x = (((n - m : ℕ) : ℝ) + lam) / ((n : ℝ) + lam) := by
    have hm_le_n : m ≤ n := Nat.cast_le (α := ℝ).mp (by linarith)
    dsimp [x]
    rw [Nat.cast_sub hm_le_n]
    field_simp [hn_lam_pos.ne']
    ring
  have hratio_decomp :
      gegenbauerCoeff lam (n - m) / gegenbauerCoeff lam n =
        (1 - x) ^ (lam - 1) * (qnm / qn) := by
    rw [h1x, Real.div_rpow hnm_lam_pos.le hn_lam_pos.le]
    dsimp [qnm, qn]
    have hgn0 : gegenbauerCoeff lam n ≠ 0 := gegenbauerCoeff_ne_zero hlam hne n
    field_simp [hΓlam_ne, hgn0, (Real.rpow_pos_of_pos hnm_lam_pos _).ne',
      (Real.rpow_pos_of_pos hn_lam_pos _).ne']
  have hq_ratio_lo : Real.exp (-(4 * Cg / (n : ℝ))) ≤ qnm / qn := by
    have h1 : Real.exp (-Cg / ((n - m : ℕ) : ℝ)) / Real.exp (Cg / (n : ℝ)) ≤ qnm / qn :=
      div_le_div₀ hqnm_pos.le hgnm_lo hqn_pos hgn_hi
    have hinv_le : Cg / ((n - m : ℕ) : ℝ) ≤ 3 * Cg / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hn_pos]
      nlinarith
    have hexp : Real.exp (-(4 * Cg / (n : ℝ))) ≤
        Real.exp (-Cg / ((n - m : ℕ) : ℝ)) / Real.exp (Cg / (n : ℝ)) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h4 : 4 * Cg / (n : ℝ) = 3 * Cg / (n : ℝ) + Cg / (n : ℝ) := by ring
      rw [neg_div]
      linarith [h4]
    exact hexp.trans h1
  have hq_ratio_hi : qnm / qn ≤ Real.exp (4 * Cg / (n : ℝ)) := by
    have h1 : qnm / qn ≤ Real.exp (Cg / ((n - m : ℕ) : ℝ)) / Real.exp (-Cg / (n : ℝ)) :=
      div_le_div₀ (Real.exp_pos _).le hgnm_hi (Real.exp_pos _) hgn_lo
    have hinv_le : Cg / ((n - m : ℕ) : ℝ) ≤ 3 * Cg / (n : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) hn_pos]
      nlinarith
    have hexp : Real.exp (Cg / ((n - m : ℕ) : ℝ)) / Real.exp (-Cg / (n : ℝ)) ≤
        Real.exp (4 * Cg / (n : ℝ)) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h4 : 4 * Cg / (n : ℝ) = 3 * Cg / (n : ℝ) + Cg / (n : ℝ) := by ring
      rw [neg_div]
      linarith [h4]
    exact h1.trans hexp
  have hδ_small : 4 * Cg / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith
  have hq_sub_one : |qnm / qn - 1| ≤ 8 * Cg / (n : ℝ) := by
    have h1 : Real.exp (-(4 * Cg / (n : ℝ))) - 1 ≤ qnm / qn - 1 := sub_le_sub_right hq_ratio_lo 1
    have h2 : qnm / qn - 1 ≤ Real.exp (4 * Cg / (n : ℝ)) - 1 := sub_le_sub_right hq_ratio_hi 1
    have hpos4 : 0 < 4 * Cg / (n : ℝ) := div_pos (mul_pos (by norm_num) hCg) hn_pos
    have ha1 := exp_sub_one_abs_le (show -1 / 2 ≤ -(4 * Cg / (n : ℝ)) by linarith)
      (le_trans (neg_nonpos.mpr hpos4.le) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have ha2 := exp_sub_one_abs_le
      (le_trans (by norm_num : (-1 / 2 : ℝ) ≤ 0) hpos4.le)
      hδ_small
    rw [abs_neg, abs_of_pos hpos4] at ha1
    rw [abs_of_pos hpos4] at ha2
    have hb1 := (abs_le.mp ha1).1
    have hb2 := (abs_le.mp ha2).2
    rw [abs_le]
    constructor <;> linarith [show 2 * (4 * Cg / (n : ℝ)) = 8 * Cg / (n : ℝ) by ring]
  have hx_ub : x ≤ 2 * (n : ℝ) ^ (ε - 1) := by
    dsimp [x]
    have h1 : (m : ℝ) / ((n : ℝ) + lam) ≤ (n : ℝ) ^ ε / ((n : ℝ) / 2) :=
      div_le_div₀ (Real.rpow_nonneg hn_pos.le _) hm_le_rpow (half_pos hn_pos)
        (by linarith [neg_abs_le lam])
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne']
  have hx_sq : x ^ 2 ≤ 4 / (n : ℝ) := by
    calc
      x ^ 2 ≤ (2 * (n : ℝ) ^ (ε - 1)) ^ 2 := pow_le_pow_left₀ hx0 hx_ub 2
      _ = 4 * ((n : ℝ) ^ (ε - 1)) ^ 2 := by ring
      _ = 4 * (n : ℝ) ^ (2 * ε - 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            congr 2; push_cast; ring
      _ ≤ 4 * (n : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
      _ = 4 / (n : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hlin_ub : |(1 - lam) * x| ≤ |1 - lam| * (n : ℝ) ^ (ε - 1) +
      4 * |1 - lam| * |lam| / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg hx0]
    have hx_diff : x ≤ (n : ℝ) ^ (ε - 1) + 4 * |lam| / (n : ℝ) := by
      dsimp [x]
      have h1 : (m : ℝ) / ((n : ℝ) + lam) ≤ (n : ℝ) ^ ε / ((n : ℝ) + lam) :=
        div_le_div_of_nonneg_right hm_le_rpow hn_lam_pos.le
      have h2 : (n : ℝ) ^ ε / ((n : ℝ) + lam) - (n : ℝ) ^ (ε - 1) =
          (-lam) * (n : ℝ) ^ (ε - 1) / ((n : ℝ) + lam) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne', hn_lam_pos.ne']
        ring
      have h3 : (-lam) * (n : ℝ) ^ (ε - 1) / ((n : ℝ) + lam) ≤ 4 * |lam| / (n : ℝ) := by
        have h1_rpow : (n : ℝ) ^ (ε - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        have hnum : (-lam) * (n : ℝ) ^ (ε - 1) ≤ |lam| * 1 :=
          calc (-lam) * (n : ℝ) ^ (ε - 1)
              ≤ |lam| * (n : ℝ) ^ (ε - 1) :=
                mul_le_mul_of_nonneg_right (neg_le_abs lam) (Real.rpow_nonneg hn_pos.le _)
            _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left h1_rpow (abs_nonneg lam)
        have hden : (n : ℝ) / 2 ≤ (n : ℝ) + lam := by linarith [neg_abs_le lam]
        have hdiv := div_le_div₀ (mul_nonneg (abs_nonneg lam) zero_le_one) hnum
          (half_pos hn_pos) hden
        have hdiv' : |lam| * 1 / ((n : ℝ) / 2) = 2 * |lam| / (n : ℝ) := by
          field_simp [hn_pos.ne']
        exact hdiv.trans (hdiv'.le.trans
          (div_le_div_of_nonneg_right (by linarith [abs_nonneg lam]) hn_pos.le))
      calc (m : ℝ) / ((n : ℝ) + lam)
          ≤ (n : ℝ) ^ ε / ((n : ℝ) + lam) := h1
        _ = (n : ℝ) ^ (ε - 1) + (-lam) * (n : ℝ) ^ (ε - 1) / ((n : ℝ) + lam) := by
            linear_combination h2
        _ ≤ (n : ℝ) ^ (ε - 1) + 4 * |lam| / (n : ℝ) := add_le_add le_rfl h3
    exact (mul_le_mul_of_nonneg_left hx_diff (abs_nonneg (1 - lam))).trans_eq (by ring)
  have h1x_sub_one : |(1 - x) ^ (lam - 1) - 1| ≤
      |1 - lam| * (n : ℝ) ^ (ε - 1) + (4 * Ct + 4 * |1 - lam| * |lam|) / (n : ℝ) := by
    have htri : |(1 - x) ^ (lam - 1) - 1| ≤
        |(1 - x) ^ (lam - 1) - (1 + (1 - lam) * x)| + |(1 - lam) * x| := by
      have : (1 - x) ^ (lam - 1) - 1 =
          ((1 - x) ^ (lam - 1) - (1 + (1 - lam) * x)) + (1 - lam) * x := by ring
      rw [this]
      exact abs_add_le _ _
    have ht := htaylor x hx0 hx_half
    have hct_mul : Ct * x ^ 2 ≤ 4 * Ct / (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hx_sq hCt.le
      linarith [show Ct * (4 / (n : ℝ)) = 4 * Ct / (n : ℝ) by ring]
    linarith [show 4 * Ct / (n : ℝ) + 4 * |1 - lam| * |lam| / (n : ℝ) =
      (4 * Ct + 4 * |1 - lam| * |lam|) / (n : ℝ) by ring]
  have h1x_le_one : |(1 - x) ^ (lam - 1) - 1| ≤ 1 := by linarith
  rw [gegenbauerRatioDiff_def, hratio_decomp]
  have hid : 1 - (1 - x) ^ (lam - 1) * (qnm / qn) =
      (1 - (1 - x) ^ (lam - 1)) * (qnm / qn) + (1 - qnm / qn) := by ring
  rw [hid]
  have htri_main : |(1 - (1 - x) ^ (lam - 1)) * (qnm / qn) + (1 - qnm / qn)| ≤
      |(1 - x) ^ (lam - 1) - 1| * |qnm / qn| + |qnm / qn - 1| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sub_comm 1]
    · rw [abs_sub_comm 1]
  have hprod_ub :
      |(1 - x) ^ (lam - 1) - 1| * |qnm / qn| ≤
        |(1 - x) ^ (lam - 1) - 1| * 1 + |(1 - x) ^ (lam - 1) - 1| * |qnm / qn - 1| := by
    have hq_tri : |qnm / qn| ≤ 1 + |qnm / qn - 1| := by
      have h1 : qnm / qn = 1 + (qnm / qn - 1) := by ring
      calc
        |qnm / qn| = |1 + (qnm / qn - 1)| := by conv_lhs => rw [h1]
        _ ≤ |(1 : ℝ)| + |qnm / qn - 1| := abs_add_le _ _
        _ = 1 + |qnm / qn - 1| := by norm_num
    exact (mul_le_mul_of_nonneg_left hq_tri (abs_nonneg _)).trans_eq (mul_add _ _ _)
  have hstep_q : |(1 - x) ^ (lam - 1) - 1| * |qnm / qn - 1| ≤ 1 * |qnm / qn - 1| :=
    mul_le_mul_of_nonneg_right h1x_le_one (abs_nonneg _)
  refine htri_main.trans ?_
  calc
    |(1 - x) ^ (lam - 1) - 1| * |qnm / qn| + |qnm / qn - 1|
        ≤ |(1 - x) ^ (lam - 1) - 1| * 1 + |(1 - x) ^ (lam - 1) - 1| * |qnm / qn - 1| +
            |qnm / qn - 1| := add_le_add hprod_ub le_rfl
    _ ≤ |(1 - x) ^ (lam - 1) - 1| + 1 * |qnm / qn - 1| + |qnm / qn - 1| := by linarith
    _ ≤ |1 - lam| * (n : ℝ) ^ (ε - 1) + (4 * Ct + 4 * |1 - lam| * |lam|) / (n : ℝ) +
          2 * (8 * Cg / (n : ℝ)) := by linarith
    _ = |1 - lam| * (n : ℝ) ^ (ε - 1) +
          (4 * Ct + 4 * |1 - lam| * |lam| + 16 * Cg) / (n : ℝ) := by ring
    _ ≤ |1 - lam| * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
          dsimp [C]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [hCt.le]) hn_pos.le)

end Helpers

section MainTheorems

private lemma zpow_neg_two_mul_eq_exp {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ρ ^ (-(2 * (m : ℤ))) = Real.exp (-(2 * Real.log ρ) * (m : ℝ)) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hρ]
  congr 1; push_cast; ring

private lemma zpow_two_mul_sub_one_eq {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ρ ^ (2 * ((m : ℤ) - 1)) = ρ ^ (-(2 : ℤ)) * Real.exp ((2 * Real.log ρ) * (m : ℝ)) := by
  rw [← Real.rpow_intCast, ← Real.rpow_intCast, Real.rpow_def_of_pos hρ,
    Real.rpow_def_of_pos hρ, ← Real.exp_add]
  congr 1; push_cast; ring

private lemma gegenbauer_joukowsky_asymptotic_one {ρ ε : ℝ} (hρ : 1 < ρ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      ‖(1 - w⁻¹ ^ 2) ^ (-(1 : ℂ)) -
          (((gegenbauerPoly ℝ 1 n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff 1 n : ℂ) * w ^ n)‖ ≤
        gegenbauerAsymptoticConst ρ 1 * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlim_exp := tendsto_nat_mul_rpow_mul_exp_neg_rpow_zero (p := 0) (c := 1)
    zero_lt_one (by positivity : 0 < 2 * Real.log ρ) zero_lt_one
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim_exp) (ρ ^ 2 - 1) (by nlinarith)
  refine ⟨1, zero_lt_one, max N1 1, ?_⟩
  intro n hn w hw
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
    have := le_of_max_le_right hn; omega)
  have hrem := norm_cpow_one_sub_inv_sq_sub_div_le_remainder hρ (by norm_num) one_ne_zero n hw
  have hrem_eq : gegenbauerEllipseRemainder ρ 1 n = ρ ^ (-(2 * (n : ℤ))) / (ρ ^ 2 - 1) := by
    rw [gegenbauerEllipseRemainder_def]
    have hsum0 : (∑ k ∈ Finset.Icc 1 n,
        |gegenbauerRatioDiff 1 n k| * |gegenbauerCoeff 1 k| * ρ ^ (-(2 * (k : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [gegenbauerRatioDiff_def]
    rw [hsum0, zero_add]
    have hr_nn : 0 ≤ ρ⁻¹ ^ 2 := by positivity
    have hr_lt : ρ⁻¹ ^ 2 < 1 := by
      have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_nonneg.mpr hρ0.le]
    have hrew : (fun k : ℕ ↦ |gegenbauerCoeff 1 (k + n + 1)| * ρ ^ (-(2 * ((k + n + 1 : ℕ) : ℤ)))) =
        fun k : ℕ ↦ (ρ⁻¹ ^ 2) ^ (n + 1) * (ρ⁻¹ ^ 2) ^ k := by
      ext k
      simp only [gegenbauerCoeff_one_param, abs_one, one_mul]
      rw [← pow_add, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]
      congr 1; push_cast; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt,
      pow_succ, ← pow_mul, ← zpow_natCast, inv_zpow, ← zpow_neg]
    have hρ2_ne : ρ ^ 2 - 1 ≠ 0 := by nlinarith
    have hρ2_pos : ρ ^ 2 ≠ 0 := by positivity
    field_simp [hρ2_ne, hρ2_pos, hρ0.ne']; push_cast; rfl
  have hd := hN1 n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero, Real.rpow_zero, mul_one, Real.rpow_one,
    abs_of_nonneg (by positivity)] at hd
  have hbd : ρ ^ (-(2 * (n : ℤ))) / (ρ ^ 2 - 1) ≤ 1 / (n : ℝ) := by
    rw [zpow_neg_two_mul_eq_exp hρ0 n, div_le_div_iff₀ (by nlinarith) hn_pos, one_mul, mul_comm]
    linarith
  have hA1 : gegenbauerAsymptoticConst ρ 1 = 0 := by simp [gegenbauerAsymptoticConst_def]
  rw [hA1, zero_mul, zero_add]
  exact hrem.trans (hrem_eq.le.trans hbd)

private lemma eventually_floor_rpow_bounds {ρ lam ε : ℝ} (hρ : 1 < ρ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (3 ≤ n ∧ 1 ≤ Nat.floor ((n : ℝ) ^ ε) ∧ Nat.floor ((n : ℝ) ^ ε) ≤ n) ∧
      ((lam - 1) * (1 / (2 * Real.log ρ) - 1) ≤ (Nat.floor ((n : ℝ) ^ ε) : ℝ) + 2) := by
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hlim_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε - 1)) atTop (nhds 0) :=
    tendsto_rpow_sub_one_atTop (by linarith)
  refine Filter.Eventually.and
    (Filter.Eventually.and (eventually_ge_atTop 3) (Filter.Eventually.and ?_ ?_)) ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ε by
      push_cast; exact Real.one_le_rpow hn1 hε0.le)
  · have h1 := (Metric.tendsto_atTop.mp hlim_sub) 1 zero_lt_one
    obtain ⟨Na, hNa⟩ := h1
    filter_upwards [eventually_ge_atTop (max Na 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
      have := le_of_max_le_right hn; omega)
    have hd := hNa n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hd
    have hmul := mul_le_mul_of_nonneg_right hd.le hn_pos.le
    have hrpow : (n : ℝ) ^ (ε - 1) * (n : ℝ) = (n : ℝ) ^ ε := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_mul_cancel₀ _ hn_pos.ne']
    exact Nat.floor_le_of_le (by linarith)
  · obtain ⟨Nb, hNb⟩ := exists_nat_ge ((lam - 1) * (1 / (2 * Real.log ρ) - 1) + 2)
    obtain ⟨Nc, hNc⟩ := exists_nat_ge ((Nb : ℝ) ^ (1 / ε))
    filter_upwards [eventually_ge_atTop (max Nc 1)] with n hn
    have hNb_le : (Nb : ℝ) ≤ (n : ℝ) ^ ε := by
      have h1 : (Nb : ℝ) ^ (1 / ε) ≤ (n : ℝ) :=
        hNc.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
      have h2 := Real.rpow_le_rpow (by positivity) h1 hε0.le
      rwa [← Real.rpow_mul (Nat.cast_nonneg Nb), one_div_mul_cancel hε0.ne',
        Real.rpow_one] at h2
    have hfl : (Nb : ℝ) ≤ (Nat.floor ((n : ℝ) ^ ε) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_floor hNb_le)
    linarith

private lemma gegenbauer_joukowsky_asymptotic_lt_one {ρ lam ε : ℝ} (hρ : 1 < ρ)
    (hlam1 : -1 / 2 < lam) (hlam2 : lam < 1) (hne : lam ≠ 0) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖ ≤
        gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have h2logρ : 0 < 2 * Real.log ρ := by positivity
  obtain ⟨C1, hC1, N1, hN1⟩ := ratioDiff_asymptotic_of_eps hlam1 hne hε0 hε1
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (eventually_floor_rpow_bounds (lam := lam) hρ hε0 hε1)
  have hlim_e1 := tendsto_nat_mul_rpow_mul_exp_neg_rpow_zero (p := 0) (c := 1)
    zero_lt_one h2logρ hε0
  have hlim_e2 := tendsto_nat_mul_rpow_mul_exp_neg_rpow_zero (p := 0) (c := 1)
    zero_lt_one h2logρ zero_lt_one
  obtain ⟨N3, hN3⟩ :=
    (Metric.tendsto_atTop.mp hlim_e1) ((ρ ^ 2 - 1) / ρ ^ 2)
      (div_pos (by nlinarith) (sq_pos_of_pos hρ0))
  obtain ⟨N4, hN4⟩ := (Metric.tendsto_atTop.mp hlim_e2) (1 / 2) (by norm_num)
  let B : ℝ := |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1|
  refine ⟨C1 * B + 2, by positivity, max (max N1 N2) (max N3 N4), ?_⟩
  intro n hn w hw
  obtain ⟨⟨hn3, hm1, hmn⟩, _⟩ := hN2 n (le_of_max_le_right (le_of_max_le_left hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℕ := Nat.floor ((n : ℝ) ^ ε)
  have hrem := norm_cpow_one_sub_inv_sq_sub_div_le_remainder hρ hlam1 hne n hw
  have hth31 := gegenbauerEllipseRemainder_le_of_lt_one hρ hlam1 hlam2 hne hm1 hmn hn3
  have hd_est := hN1 n (le_of_max_le_left (le_of_max_le_left hn))
  have hterm1 : |gegenbauerRatioDiff lam n m| * B ≤
      gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C1 * B / (n : ℝ) := by
    rw [gegenbauerAsymptoticConst_def]
    have hmul := mul_le_mul_of_nonneg_right hd_est (abs_nonneg ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1))
    linarith [show (|1 - lam| * (n : ℝ) ^ (ε - 1) + C1 / (n : ℝ)) * B =
      |1 - lam| * B * (n : ℝ) ^ (ε - 1) + C1 * B / (n : ℝ) by ring]
  have hterm2 : ρ ^ (-(2 * (m : ℤ))) / (ρ ^ 2 - 1) ≤ 1 / (n : ℝ) := by
    have hm_lb : (n : ℝ) ^ ε - 1 ≤ (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ε)]
    have hρ_exp : ρ ^ (-(2 * (m : ℤ))) ≤ ρ ^ 2 * Real.exp (-(2 * Real.log ρ) * (n : ℝ) ^ ε) := by
      rw [zpow_neg_two_mul_eq_exp hρ0 m]
      have h2 : ρ ^ 2 = Real.exp (2 * Real.log ρ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0]; push_cast; ring_nf
      rw [h2, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hd3 := hN3 n (le_of_max_le_left (le_of_max_le_right hn))
    rw [Real.dist_eq, sub_zero, Real.rpow_zero, mul_one] at hd3
    have hd3' := (le_abs_self _).trans hd3.le
    rw [div_le_div_iff₀ (by nlinarith) hn_pos, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hd3' (by positivity : 0 ≤ ρ ^ 2)
    have hrew : ρ ^ 2 * ((ρ ^ 2 - 1) / ρ ^ 2) = ρ ^ 2 - 1 := by
      field_simp [(by positivity : ρ ^ 2 ≠ 0)]
    nlinarith [mul_comm (n : ℝ) (ρ ^ (-(2 * (m : ℤ))))]
  have hterm3 : 2 * ρ ^ (-(2 * (n : ℤ))) ≤ 1 / (n : ℝ) := by
    have hd4 := hN4 n (le_of_max_le_right (le_of_max_le_right hn))
    rw [Real.dist_eq, sub_zero, Real.rpow_zero, mul_one, Real.rpow_one,
      abs_of_nonneg (by positivity)] at hd4
    rw [le_div_iff₀ hn_pos, zpow_neg_two_mul_eq_exp hρ0 n]
    nlinarith [mul_comm (n : ℝ) (Real.exp (-(2 * Real.log ρ) * (n : ℝ)))]
  have hsum_c : (C1 * B + 2) / (n : ℝ) = C1 * B / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
  linarith

private lemma gegenbauer_joukowsky_asymptotic_gt_one {ρ lam ε : ℝ} (hρ : 1 < ρ)
    (hlam : 1 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖ ≤
        gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have h2logρ : 0 < 2 * Real.log ρ := by positivity
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hΓlam : 0 < Real.Gamma lam := Real.Gamma_pos_of_pos hlam0
  obtain ⟨C1, hC1, N1, hN1⟩ := ratioDiff_asymptotic_of_eps (by linarith) hlam0.ne' hε0 hε1
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (eventually_floor_rpow_bounds (lam := lam) hρ hε0 hε1)
  let K : ℝ := (Real.Gamma lam)⁻¹ * Real.exp (1 / 12 + lam / 2) *
    ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) * ρ ^ 4
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlim_e := tendsto_nat_mul_rpow_mul_exp_neg_rpow_zero (p := (Nat.floor lam : ℝ))
    (c := 1 + lam) (by linarith) h2logρ hε0
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp hlim_e) (1 / K) (by positivity)
  let B : ℝ := |(1 - ρ⁻¹ ^ 2) ^ (-lam) - 1|
  refine ⟨C1 * B + 1, by positivity, max (max N1 N2) N3, ?_⟩
  intro n hn w hw
  obtain ⟨⟨hn3, hm1, hmn⟩, hcond⟩ := hN2 n (le_of_max_le_right (le_of_max_le_left hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℕ := Nat.floor ((n : ℝ) ^ ε)
  have hrem := norm_cpow_one_sub_inv_sq_sub_div_le_remainder hρ (by linarith) hlam0.ne' n hw
  have hth31 := gegenbauerEllipseRemainder_le_of_one_lt hρ hlam hm1 hmn hcond
  have hd_est := hN1 n (le_of_max_le_left (le_of_max_le_left hn))
  have hd_nn : 0 ≤ gegenbauerRatioDiff lam n m := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm_gt
    · rw [← hm_eq, gegenbauerRatioDiff_def, sub_nonneg, div_le_one (gegenbauerCoeff_pos hlam0 n)]
      exact (gegenbauerCoeff_strictMono_of_one_lt hlam (by omega)).le
    · have hst := gegenbauerRatioDiff_strictMono_of_one_lt hlam n le_rfl hm_gt hmn
      exact le_trans hst.1.le hst.2.1.le
  have hB_nn : 0 ≤ (1 - ρ⁻¹ ^ 2) ^ (-lam) - 1 := by
    have hr_pos : 0 < 1 - ρ⁻¹ ^ 2 := by
      have : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_nonneg.mpr hρ0.le]
    have hr_lt : 1 - ρ⁻¹ ^ 2 < 1 := by nlinarith [sq_pos_of_pos (inv_pos.mpr hρ0)]
    have hlog_nonpos : Real.log (1 - ρ⁻¹ ^ 2) ≤ 0 := Real.log_nonpos hr_pos.le hr_lt.le
    rw [Real.rpow_def_of_pos hr_pos]
    have h1 := Real.one_le_exp
      (mul_nonneg_of_nonpos_of_nonpos hlog_nonpos (show -lam ≤ 0 by linarith))
    linarith
  have hterm1 : gegenbauerRatioDiff lam n m * ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1) ≤
      gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C1 * B / (n : ℝ) := by
    rw [← abs_of_nonneg hd_nn, ← abs_of_nonneg hB_nn, gegenbauerAsymptoticConst_def]
    have hmul := mul_le_mul_of_nonneg_right hd_est (abs_nonneg ((1 - ρ⁻¹ ^ 2) ^ (-lam) - 1))
    linarith [show (|1 - lam| * (n : ℝ) ^ (ε - 1) + C1 / (n : ℝ)) * B =
      |1 - lam| * B * (n : ℝ) ^ (ε - 1) + C1 * B / (n : ℝ) by ring]
  have hexp_le :
      Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1))) ≤
        Real.exp (1 / 12 + lam / 2) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · exact div_le_div_of_nonneg_left hlam0.le (by norm_num) (by linarith)
  have hm_ub : (m : ℝ) + lam ≤ (1 + lam) * (n : ℝ) ^ ε := by
    have h1 : (m : ℝ) ≤ (n : ℝ) ^ ε := Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) hε0.le
    nlinarith
  have hpow_ub : ((m : ℝ) + lam) ^ (Nat.floor lam) ≤
      ((1 + lam) * (n : ℝ) ^ ε) ^ (Nat.floor lam : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hm_ub _
  have hρ_lb : ρ ^ (-(4 : ℤ)) * Real.exp ((2 * Real.log ρ) * (n : ℝ) ^ ε) ≤
      ρ ^ (2 * ((m : ℤ) - 1)) := by
    have hm_lb : (n : ℝ) ^ ε - 1 ≤ (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ ε)]
    have hsub : 2 * ((m : ℤ) - 1) = (-4 : ℤ) + (2 * ((m : ℤ) + 1)) := by ring
    rw [hsub, zpow_add₀ hρ0.ne']
    have hpow_exp : ρ ^ (2 * ((m : ℤ) + 1)) =
        Real.exp ((2 * Real.log ρ) * ((m : ℝ) + 1)) := by
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hρ0]
      congr 1; push_cast; ring
    rw [hpow_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zpow_nonneg hρ0.le _)
    nlinarith
  have hdiv_ub :
      ((Real.Gamma lam)⁻¹ *
          Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1)))) *
        ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
        (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) ≤
      K * ((1 + lam) * (n : ℝ) ^ ε) ^ (Nat.floor lam : ℝ) *
        Real.exp (-(2 * Real.log ρ) * (n : ℝ) ^ ε) := by
    have hden_pos : 0 < ρ ^ (-(4 : ℤ)) * Real.exp ((2 * Real.log ρ) * (n : ℝ) ^ ε) := by
      positivity
    have h1 :
        ((Real.Gamma lam)⁻¹ *
            Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1)))) *
          ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
          (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) ≤
        ((Real.Gamma lam)⁻¹ * Real.exp (1 / 12 + lam / 2)) *
          ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
          (((1 + lam) * (n : ℝ) ^ ε) ^ (Nat.floor lam : ℝ)) /
          (ρ ^ (-(4 : ℤ)) * Real.exp ((2 * Real.log ρ) * (n : ℝ) ^ ε)) := by
      refine div_le_div₀ (by positivity) ?_ hden_pos hρ_lb
      refine mul_le_mul ?_ hpow_ub (by positivity) (by positivity)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    have hρ_inv : (ρ ^ (-(4 : ℤ)))⁻¹ = ρ ^ 4 := by rw [← zpow_neg]; norm_num
    dsimp [K]
    rw [div_eq_mul_inv, mul_inv, hρ_inv, ← Real.exp_neg]
    ring_nf
  have hterm2 :
      ((Real.Gamma lam)⁻¹ *
          Real.exp (1 / (12 * ((m : ℝ) + 1 + lam)) + lam / (2 * ((m : ℝ) + 1)))) *
        ((Nat.floor lam)! : ℝ) / ((2 * Real.log ρ) ^ lam) *
        (((m : ℝ) + lam) ^ (Nat.floor lam)) / ρ ^ (2 * ((m : ℤ) - 1)) ≤ 1 / (n : ℝ) := by
    have hd3 := hN3 n (le_of_max_le_right hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd3
    have hmul := mul_le_mul_of_nonneg_left hd3.le hK_pos.le
    rw [mul_one_div_cancel hK_pos.ne'] at hmul
    rw [le_div_iff₀ hn_pos]
    nlinarith [mul_comm (n : ℝ) (K * ((1 + lam) * (n : ℝ) ^ ε) ^ (Nat.floor lam : ℝ) *
      Real.exp (-(2 * Real.log ρ) * (n : ℝ) ^ ε))]
  have hsum_c : (C1 * B + 1) / (n : ℝ) = C1 * B / (n : ℝ) + 1 / (n : ℝ) := by ring
  linarith

/-- **Theorem 3.2** (equation `(3.21)`, `ExpConv-arXiv-Sept2011.tex:642–653`), parameterized by any
`0 < ε ≤ 1/2`: for `ρ > 1`, `λ > -1/2`, `λ ≠ 0`, and `0 < ε ≤ 1/2`, there exist `C > 0` and `N`
uniform on `{w : ℂ | ‖w‖ = ρ}` such that for all `n ≥ N` and `z = (w + w⁻¹)/2 ∈ ∂E_ρ`,
`‖(1 - w⁻²)^{-λ} - C_n^λ(z) / (g_n^λ w^n)‖ ≤ A(ρ, λ) n^{ε - 1} + C / n`. -/
theorem gegenbauer_joukowsky_asymptotic_of_eps {ρ lam ε : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖ ≤
        gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) := by
  by_cases h1 : lam = 1
  · subst h1; exact gegenbauer_joukowsky_asymptotic_one hρ
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact gegenbauer_joukowsky_asymptotic_lt_one hρ hlam hlt hne hε0 hε1
    · exact gegenbauer_joukowsky_asymptotic_gt_one hρ hgt hε0 hε1

/-- **Theorem 3.2** (equation `(3.21)`, `ExpConv-arXiv-Sept2011.tex:642–653`), existential `0 < ε ≤
1/2` form. -/
theorem gegenbauer_joukowsky_asymptotic {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam n : ℂ) * w ^ n)‖ ≤
        gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ) :=
  ⟨1 / 4, by norm_num, by norm_num,
    gegenbauer_joukowsky_asymptotic_of_eps hρ hlam hne (by norm_num) (by norm_num)⟩

/-- **Asymptotic limit `(3.25)`** (`ExpConv-arXiv-Sept2011.tex:720–725`): for `z = (w + w⁻¹)/2 ∈
∂E_ρ` with
`‖w‖ = ρ > 1` and `λ > -1/2`, `λ ≠ 0`, `C_n^λ(z) / (g_n^λ w^n) → (1 - w^{-2})^{-λ}` as `n → ∞`. -/
theorem tendsto_eval_gegenbauerPoly_joukowsky_div {ρ lam : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) {w : ℂ} (hw : ‖w‖ = ρ) :
    Tendsto (fun n : ℕ ↦
        (((gegenbauerPoly ℝ lam n).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
          ((gegenbauerCoeff lam n : ℂ) * w ^ n))
      atTop (nhds ((1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)))) := by
  obtain ⟨ε, hε0, hε1, C, hC, N, hN⟩ := gegenbauer_joukowsky_asymptotic hρ hlam hne
  have hε_lt : ε < 1 := by linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      gegenbauerAsymptoticConst ρ lam * (n : ℝ) ^ (ε - 1) + C / (n : ℝ)) atTop (nhds 0) := by
    have h1 := (tendsto_rpow_sub_one_atTop hε_lt).const_mul (gegenbauerAsymptoticConst ρ lam)
    have h2 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    simpa [div_eq_mul_inv] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [norm_sub_rev]
  exact hN n hn w hw

/-- **Bernstein ellipse lower bound `(4.6)`** (`ExpConv-arXiv-Sept2011.tex:947–954`): for any `0 < η
< 1`, there
exists `N` such that for all `n ≥ N` and all `w : ℂ` with `‖w‖ = ρ`,
`‖C_{n+1}^λ(z)‖ ≥ (1 - η) (n^{λ - 1} ρ^{n+1} / |Γ(λ)|) * (1 ± ρ^{-2})^{-λ}`. -/
theorem norm_eval_gegenbauerPoly_joukowsky_ge {ρ lam η : ℝ} (hρ : 1 < ρ)
    (hlam : -1 / 2 < lam) (hne : lam ≠ 0) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : ℂ, ‖w‖ = ρ →
      (1 - η) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam|) *
          (if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam)) ≤
        ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)‖ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1mr_pos : 0 < 1 - ρ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hρ0.le]
  let B : ℝ := if 0 < lam then (1 + ρ⁻¹ ^ 2) ^ (-lam) else (1 - ρ⁻¹ ^ 2) ^ (-lam)
  have hB_pos : 0 < B := by dsimp [B]; split_ifs <;> positivity
  obtain ⟨Cg, hCg, hgamma_err⟩ := gegenbauerCoeff_gamma_exp_err hlam hne
  obtain ⟨ε, hε0, hε1, Ca, hCa, Na, hNa⟩ := gegenbauer_joukowsky_asymptotic hρ hlam hne
  have hε_lt : ε < 1 := by linarith
  have hlim_err : Tendsto (fun n : ℕ ↦
      gegenbauerAsymptoticConst ρ lam * ((n + 1 : ℕ) : ℝ) ^ (ε - 1) + Ca / ((n + 1 : ℕ) : ℝ))
      atTop (nhds 0) := by
    have h1 := ((tendsto_rpow_sub_one_atTop hε_lt).comp
      (tendsto_add_atTop_nat 1)).const_mul (gegenbauerAsymptoticConst ρ lam)
    have h2 := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)).const_mul Ca
    simpa [Function.comp_apply, div_eq_mul_inv] using h1.add h2
  have hlim_fac : Tendsto (fun n : ℕ ↦
      (1 - η / 2) * Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) *
        (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1)) atTop (nhds (1 - η / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-Cg / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      have ha : Tendsto (fun n : ℕ ↦ -Cg / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
            (tendsto_add_atTop_nat 1)).const_mul (-Cg)
      have hc := Real.continuous_exp.continuousAt.tendsto.comp ha
      rw [Function.comp_def, Real.exp_zero] at hc
      exact hc
    have h2 : Tendsto (fun n : ℕ ↦ (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1)) atTop (nhds 1) := by
      have hb : Tendsto (fun n : ℕ ↦ 1 + (1 + lam) / (n : ℝ)) atTop (nhds 1) := by
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 + lam)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
      simpa using hb.rpow_const (Or.inl one_ne_zero)
    simpa using ((tendsto_const_nhds (x := 1 - η / 2)).mul h1).mul h2
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hlim_err) ((η / 2) * B) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hlim_fac) (η / 2) (by positivity)
  obtain ⟨N3, hN3⟩ := exists_nat_ge (|lam| + 1)
  refine ⟨max (max Na N1) (max N2 N3), ?_⟩
  intro n hn w hw
  have hN3_le : N3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hklam1 : 1 ≤ ((n + 1 : ℕ) : ℝ) + lam := by
    have : |lam| + 1 ≤ (n : ℝ) := hN3.trans (Nat.cast_le.mpr hN3_le)
    push_cast; linarith [neg_abs_le lam]
  have hn1 : 1 ≤ n := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith [abs_nonneg lam, hN3.trans (Nat.cast_le.mpr hN3_le)]
    exact Nat.cast_le.mp h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  have h1w_lb : 1 - ρ⁻¹ ^ 2 ≤ ‖1 - w⁻¹ ^ 2‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (w⁻¹ ^ 2)
    rw [norm_one, norm_pow, norm_inv, hw] at h1
    linarith
  have h1w_ub : ‖1 - w⁻¹ ^ 2‖ ≤ 1 + ρ⁻¹ ^ 2 := by
    have h1 := norm_sub_le (1 : ℂ) (w⁻¹ ^ 2)
    rw [norm_one, norm_pow, norm_inv, hw] at h1
    linarith
  have h1w_ne : 1 - w⁻¹ ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1w_lb; linarith
  have hcpow_norm : ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ))‖ = ‖1 - w⁻¹ ^ 2‖ ^ (-lam) := by
    have hcast : -(lam : ℂ) = ((-lam : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_def_of_ne_zero h1w_ne, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr h1w_ne)]
  have hB_le : B ≤ ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ))‖ := by
    rw [hcpow_norm]
    dsimp [B]
    split_ifs with hpos
    · exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h1w_ne) h1w_ub (by linarith)
    · exact Real.rpow_le_rpow h1mr_pos.le h1w_lb (by linarith)
  have herr_small :
      ‖(1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)) -
          (((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
            ((gegenbauerCoeff lam (n + 1) : ℂ) * w ^ (n + 1))‖ ≤ (η / 2) * B := by
    have hNa_le : Na ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have h1 := hNa (n + 1) (by omega) w hw
    have hd1 := hN1 n (le_of_max_le_right (le_of_max_le_left hn))
    rw [Real.dist_eq, sub_zero] at hd1
    exact h1.trans ((le_abs_self _).trans hd1.le)
  have hquot_lb : (1 - η / 2) * B ≤
      ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)‖ /
        (|gegenbauerCoeff lam (n + 1)| * ρ ^ (n + 1)) := by
    have hrev := norm_sub_norm_le ((1 - w⁻¹ ^ 2) ^ (-(lam : ℂ)))
      ((((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)) /
        ((gegenbauerCoeff lam (n + 1) : ℂ) * w ^ (n + 1)))
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hw] at hrev
    linarith
  obtain ⟨hg_lo, _⟩ := hgamma_err (n + 1) (by omega) hklam1
  have hΓlam_pos : 0 < |Real.Gamma lam| := by
    rw [abs_pos]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · intro h0
      have h1 := Real.Gamma_add_one hne
      have hpos1 : 0 < Real.Gamma (lam + 1) := Real.Gamma_pos_of_pos (by linarith)
      rw [h0, mul_zero] at h1; linarith
    · exact (Real.Gamma_pos_of_pos hpos).ne'
  have hg_abs_lb :
      Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) + lam) ^ (lam - 1) /
          |Real.Gamma lam| ≤
        |gegenbauerCoeff lam (n + 1)| := by
    have h1 := (mul_le_mul_of_nonneg_right hg_lo
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hklam1) (lam - 1)).le).trans (le_abs_self _)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hklam1) (lam - 1)).ne',
      abs_mul] at h1
    exact (div_le_iff₀ hΓlam_pos).mpr (by linarith)
  have hrpow_shift : (((n + 1 : ℕ) : ℝ) + lam) ^ (lam - 1) =
      (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1) * (n : ℝ) ^ (lam - 1) := by
    have h1p_pos : 0 < 1 + (1 + lam) / (n : ℝ) := by
      have : -lam < (n : ℝ) := by linarith [neg_abs_le lam, hN3.trans (Nat.cast_le.mpr hN3_le)]
      rw [one_add_div hn_pos.ne']
      exact div_pos (by linarith) hn_pos
    rw [← Real.mul_rpow h1p_pos.le hn_pos.le]
    congr 1; push_cast; field_simp [hn_pos.ne']; ring
  have hfac_lb : 1 - η ≤
      (1 - η / 2) * Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) *
        (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1) := by
    have hd2 := hN2 n (le_of_max_le_left (le_of_max_le_right hn))
    rw [Real.dist_eq, abs_lt] at hd2
    linarith [hd2.1]
  have hden_pos : 0 < |gegenbauerCoeff lam (n + 1)| * ρ ^ (n + 1) :=
    mul_pos (abs_pos.mpr (gegenbauerCoeff_ne_zero hlam hne (n + 1))) (pow_pos hρ0 _)
  rw [le_div_iff₀ hden_pos] at hquot_lb
  have hstep1 :
      (1 - η) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam|) * B ≤
        ((1 - η / 2) * Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) *
            (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1)) *
          ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam|) * B := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac_lb (by positivity)) hB_pos.le
  calc
    (1 - η) * ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam|) * B
        ≤ ((1 - η / 2) * Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) *
            (1 + (1 + lam) / (n : ℝ)) ^ (lam - 1)) *
            ((n : ℝ) ^ (lam - 1) * ρ ^ (n + 1) / |Real.Gamma lam|) * B := hstep1
    _ = (1 - η / 2) * B *
          ((Real.exp (-Cg / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) + lam) ^ (lam - 1) /
            |Real.Gamma lam|) * ρ ^ (n + 1)) := by
          rw [hrpow_shift]; ring
    _ ≤ (1 - η / 2) * B * (|gegenbauerCoeff lam (n + 1)| * ρ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hg_abs_lb (pow_nonneg hρ0.le _))
            (mul_pos (by linarith) hB_pos).le
    _ ≤ ‖((gegenbauerPoly ℝ lam (n + 1)).map (algebraMap ℝ ℂ)).eval (Complex.joukowsky w)‖ :=
          hquot_lb

/-- **Endpoint growth asymptotic `(4.7)`** (`ExpConv-arXiv-Sept2011.tex:958–959`): for `λ > 0`,
`C_{n+1}^λ(1) / (n^{2λ - 1} / Γ(2λ)) → 1` as `n → ∞`. -/
theorem eval_one_gegenbauerPoly_asymptotic {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦
        (gegenbauerPoly ℝ lam (n + 1)).eval 1 / ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam)))
      atTop (nhds 1) := by
  have h2lam : 0 < 2 * lam := by linarith
  have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos h2lam
  obtain ⟨C, hC, hgamma_err⟩ := gegenbauerCoeff_gamma_exp_err (by linarith) h2lam.ne'
  have hev_eq :
      (fun n : ℕ ↦
          (gegenbauerPoly ℝ lam (n + 1)).eval 1 /
            ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam))) =ᶠ[atTop]
      fun n : ℕ ↦
        (Real.Gamma (2 * lam) * gegenbauerCoeff (2 * lam) (n + 1) /
            (((n + 1 : ℕ) : ℝ) + 2 * lam) ^ (2 * lam - 1)) *
          (1 + (1 + 2 * lam) / (n : ℝ)) ^ (2 * lam - 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1p_pos : 0 < 1 + (1 + 2 * lam) / (n : ℝ) := by
      rw [one_add_div hn_pos.ne']; positivity
    rw [eval_one_gegenbauerPoly_eq_gamma hlam,
      gegenbauerCoeff_eq_gamma (by linarith) h2lam.ne' (n + 1)]
    have hrpow : (((n + 1 : ℕ) : ℝ) + 2 * lam) ^ (2 * lam - 1) =
        (1 + (1 + 2 * lam) / (n : ℝ)) ^ (2 * lam - 1) * (n : ℝ) ^ (2 * lam - 1) := by
      rw [← Real.mul_rpow h1p_pos.le hn_pos.le]
      congr 1; push_cast; field_simp [hn_pos.ne']; ring
    rw [hrpow]
    have h1p_ne : (1 + (1 + 2 * lam) / (n : ℝ)) ^ (2 * lam - 1) ≠ 0 :=
      (Real.rpow_pos_of_pos h1p_pos _).ne'
    have hn_rpow_ne : (n : ℝ) ^ (2 * lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp [hΓ2lam.ne', h1p_ne, hn_rpow_ne]
  have hlim1 : Tendsto (fun n : ℕ ↦
      Real.Gamma (2 * lam) * gegenbauerCoeff (2 * lam) (n + 1) /
        (((n + 1 : ℕ) : ℝ) + 2 * lam) ^ (2 * lam - 1)) atTop (nhds 1) := by
    have hlo : Tendsto (fun n : ℕ ↦ Real.exp (-C / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      have ha : Tendsto (fun n : ℕ ↦ -C / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
            (tendsto_add_atTop_nat 1)).const_mul (-C)
      have hc := Real.continuous_exp.continuousAt.tendsto.comp ha
      rw [Function.comp_def, Real.exp_zero] at hc
      exact hc
    have hhi : Tendsto (fun n : ℕ ↦ Real.exp (C / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      have ha : Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
            (tendsto_add_atTop_nat 1)).const_mul C
      have hc := Real.continuous_exp.continuousAt.tendsto.comp ha
      rw [Function.comp_def, Real.exp_zero] at hc
      exact hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hgamma_err (n + 1) (by omega) (by push_cast; linarith)).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hgamma_err (n + 1) (by omega) (by push_cast; linarith)).2
  have hlim2 : Tendsto (fun n : ℕ ↦ (1 + (1 + 2 * lam) / (n : ℝ)) ^ (2 * lam - 1))
      atTop (nhds 1) := by
    have hb : Tendsto (fun n : ℕ ↦ 1 + (1 + 2 * lam) / (n : ℝ)) atTop (nhds 1) := by
      have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 + 2 * lam)
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    simpa using hb.rpow_const (Or.inl one_ne_zero)
  refine Tendsto.congr' hev_eq.symm ?_
  simpa using hlim1.mul hlim2

/-- Upper-bound corollary of `(4.7)`: for `λ > 0` and any `η > 0`, eventually
`C_{n+1}^λ(1) ≤ (1 + η) * (n^{2λ - 1} / Γ(2λ))`. -/
theorem eval_one_gegenbauerPoly_eventually_le {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (gegenbauerPoly ℝ lam (n + 1)).eval 1 ≤
        (1 + η) * ((n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam)) := by
  have h2lam : 0 < 2 * lam := by linarith
  have hΓ2lam : 0 < Real.Gamma (2 * lam) := Real.Gamma_pos_of_pos h2lam
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp (eval_one_gegenbauerPoly_asymptotic hlam)) η hη
  refine ⟨max N1 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (n : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam) := by positivity
  have hd := hN1 n (le_of_max_le_left hn)
  rw [Real.dist_eq, abs_lt] at hd
  exact (div_le_iff₀ hden_pos).mp (by linarith [hd.2])

end MainTheorems

end Papers.arxiv_1109_5509
