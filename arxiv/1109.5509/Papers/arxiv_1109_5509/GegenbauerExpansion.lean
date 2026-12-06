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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Exponential Convergence of Fixed-Parameter Gegenbauer Expansions

Formalizes Appendix A (Proposition A.1, equations `(A.1)–(A.2)`,
`ExpConv-arXiv-Sept2011.tex:1270–1327`) of Xie, Wang, and Zhao (`arXiv:1109.5509`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1109_5509.integral_mul_iteratedDeriv_one_sub_sq_of_smooth`:
  `l`-fold Rodrigues integration by parts on `[-1, 1]` for functions `u ∈ C^l([-1, 1])`.
* `Papers.arxiv_1109_5509.abs_gegenbauerFourierCoeff_mul_eval_one_le`:
  exponential decay bound `|û_l^λ| C_l^λ(1) ≤ C₁ l^λ / (2δ)^l` (`l ≥ 1`) for functions satisfying
  the Gottlieb–Shu derivative growth bound `|u^(k)(x)| ≤ C_δ k! / δ^k`.
* `Papers.arxiv_1109_5509.hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly`:
  uniformly convergent Gegenbauer–Fourier series representation `u(x) = ∑_{l=0}^∞ û_l^λ C_l^λ(x)`
  on `[-1, 1]`.
* `Papers.arxiv_1109_5509.gegenbauer_expansion_error_of_deriv_bound`:
  Proposition A.1 (`ExpConv-arXiv-Sept2011.tex:1288–1327`), establishing the exponential truncation
  bound
  `|(π_n^λ u)(x) - u(x)| ≤ C n^λ / (2δ)^n` for `n ≥ 1` and `x ∈ [-1, 1]`.

## Source correspondence

* `ExpConv-arXiv-Sept2011.tex` (`arXiv:1109.5509`):
  - Appendix A, Proposition A.1 (`eqs. (A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1270–1327`):
    `gegenbauer_expansion_error_of_deriv_bound`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_1109_5509

section RodriguesIBPSmooth

private lemma iteratedDeriv_one_sub_sq_eq_poly_mul {m : ℕ} {s : ℝ} :
    ∃ Q : ℝ[X], ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t =
        Q.eval t * (1 - t ^ 2) ^ s := by
  induction m generalizing s with
  | zero => exact ⟨1, fun t _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih (s := s + 1)
    refine ⟨C (-2 * (s + 1)) * X * Q + (1 - X ^ 2) * Q.derivative, fun t ht ↦ ?_⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hev : iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ (((m + 1 : ℕ) : ℝ) + s)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simpa only [show ((m + 1 : ℕ) : ℝ) + s = (m : ℝ) + (s + 1) by push_cast; ring] using hQ u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hbase : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hrpow : HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) ^ (s + 1))
        ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t)) t :=
      (hbase.rpow_const (p := s + 1) (Or.inl h1t.ne')).congr_deriv
        (by rw [add_sub_cancel_right]; ring)
    have hmul : HasDerivAt (fun u : ℝ ↦ Q.eval u * (1 - u ^ 2) ^ (s + 1))
        (Q.derivative.eval t * (1 - t ^ 2) ^ (s + 1) +
          Q.eval t * ((s + 1) * (1 - t ^ 2) ^ s * (-2 * t))) t := (Q.hasDerivAt t).mul hrpow
    rw [hmul.deriv, show (1 - t ^ 2) ^ (s + 1) = (1 - t ^ 2) * (1 - t ^ 2) ^ s by
      rw [Real.rpow_add_one h1t.ne']; ring]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_C, eval_X]; ring

private lemma intervalIntegrable_one_sub_sq_rpow_mul_cont {a : ℝ} (ha : -1 < a) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ 2) ^ a * f t) volume (-1) 1 := by
  refine (intervalIntegrable_jacobiWeight_mul ha ha hf).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow (sub_nonneg.mpr ht.2) (by linarith [ht.1])]

private lemma intervalIntegrable_cont_mul_iteratedDeriv_one_sub_sq {s : ℝ} (hs : -1 < s)
    (m : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun t : ℝ ↦ g t *
      iteratedDeriv m (fun u : ℝ ↦ (1 - u ^ 2) ^ ((m : ℝ) + s)) t) volume (-1) 1 := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := s)
  refine (intervalIntegrable_one_sub_sq_rpow_mul_cont hs
    (hg.mul Q.continuous.continuousOn)).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp),
    ae_restrict_mem measurableSet_uIoc] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  simp only [Pi.mul_apply, hQ t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]; ring

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {l : ℕ} {u : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    iteratedDerivWithin l u (Icc (-1 : ℝ) 1) t = iteratedDeriv l u t := by
  induction l generalizing u with
  | zero => simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ l ih =>
    rw [iteratedDerivWithin_succ', iteratedDeriv_succ', ih]
    have heq : derivWithin u (Icc (-1 : ℝ) 1) =ᶠ[𝓝 t] deriv u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [← derivWithin_of_isOpen isOpen_Ioo hs,
        ← Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self,
        derivWithin_inter (isOpen_Ioo.mem_nhds hs)]
    exact heq.iteratedDeriv_eq l

private lemma continuousOn_iteratedDerivWithin_Icc {l : ℕ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ l u (Icc (-1 : ℝ) 1)) :
    ContinuousOn (iteratedDerivWithin l u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) := by
  induction l generalizing u with
  | zero => simpa [iteratedDerivWithin_zero] using hu.continuousOn
  | succ l ih =>
    rw [iteratedDerivWithin_succ']
    exact ih (hu.derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl)

private lemma integral_ibp_one_sub_sq_smooth_step {μ : ℝ} (hμ : 0 < μ) (m : ℕ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (m + 1) u (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, u t *
        iteratedDeriv (m + 1) (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t =
      -(∫ t in (-1 : ℝ)..1, derivWithin u (Icc (-1 : ℝ) 1) t *
        iteratedDeriv m (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) := by
  obtain ⟨Q, hQ⟩ := iteratedDeriv_one_sub_sq_eq_poly_mul (m := m) (s := μ)
  have hud : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hu_cont : ContinuousOn u (Icc (-1 : ℝ) 1) := hu.continuousOn
  have hdu_cont : ContinuousOn (derivWithin u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
    hu.continuousOn_derivWithin hud (by simp)
  let F : ℝ → ℝ := fun t ↦ u t * (Q.eval t * (1 - t ^ 2) ^ μ)
  have hcont : ContinuousOn F (Icc (-1 : ℝ) 1) :=
    hu_cont.mul (Q.continuous.continuousOn.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      fun _ ↦ Or.inr hμ.le).continuousOn)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt F (derivWithin u (Icc (-1 : ℝ) 1) t *
          iteratedDeriv m (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t +
        u t *
          iteratedDeriv (m + 1) (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) t := by
    intro t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hQeq : (fun s : ℝ ↦ Q.eval s * (1 - s ^ 2) ^ μ) =ᶠ[𝓝 t]
        iteratedDeriv m (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simpa only [show ((m + 1 : ℕ) : ℝ) + μ - 1 = (m : ℝ) + μ by push_cast; ring] using
        (hQ s hs).symm
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have hd_iter : HasDerivAt (fun s : ℝ ↦ Q.eval s * (1 - s ^ 2) ^ μ)
        (iteratedDeriv (m + 1) (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) t := by
      rw [iteratedDeriv_succ, ← hQeq.deriv_eq]
      exact ((Q.hasDerivAt t).differentiableAt.mul
        (hbase.rpow_const (Or.inl h1t.ne')).differentiableAt).hasDerivAt
    have hu_diff : DifferentiableAt ℝ u t :=
      ((hu.mono Set.Ioo_subset_Icc_self).differentiableOn (by simp) t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)
    have hdu_eq : deriv u t = derivWithin u (Icc (-1 : ℝ) 1) t := by
      rw [← derivWithin_of_isOpen isOpen_Ioo ht,
        ← Set.inter_eq_right.mpr Set.Ioo_subset_Icc_self,
        derivWithin_inter (isOpen_Ioo.mem_nhds ht)]
    exact ((hdu_eq ▸ hu_diff.hasDerivAt).mul hd_iter).congr_deriv (by rw [hQeq.eq_of_nhds])
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ derivWithin u (Icc (-1 : ℝ) 1) t *
      iteratedDeriv m (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t) volume (-1) 1 := by
    simpa only [show (m : ℝ) + μ = ((m + 1 : ℕ) : ℝ) + μ - 1 by push_cast; ring] using
      intervalIntegrable_cont_mul_iteratedDeriv_one_sub_sq (s := μ) (by linarith) m hdu_cont
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ u t *
      iteratedDeriv (m + 1) (fun s : ℝ ↦ (1 - s ^ 2) ^ (((m + 1 : ℕ) : ℝ) + μ - 1)) t)
      volume (-1) 1 := by
    simpa only [add_sub_assoc] using
      intervalIntegrable_cont_mul_iteratedDeriv_one_sub_sq
        (s := μ - 1) (by linarith) (m + 1) hu_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcont hderiv (hint1.add hint2)
  rw [show F 1 = 0 by simp [F, Real.zero_rpow hμ.ne'],
    show F (-1) = 0 by simp [F, Real.zero_rpow hμ.ne'], sub_self,
    intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

private lemma integral_mul_iteratedDeriv_one_sub_sq_within {μ : ℝ} (hμ : 0 < μ) (l : ℕ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ l u (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, u t *
        iteratedDeriv l (fun s : ℝ ↦ (1 - s ^ 2) ^ ((l : ℝ) + μ - 1)) t =
      (-1 : ℝ) ^ l *
        ∫ t in (-1 : ℝ)..1, iteratedDerivWithin l u (Icc (-1 : ℝ) 1) t *
          (1 - t ^ 2) ^ ((l : ℝ) + μ - 1) := by
  induction l generalizing μ u with
  | zero => simp [iteratedDerivWithin_zero]
  | succ l ih =>
    rw [integral_ibp_one_sub_sq_smooth_step hμ l hu]
    have hud : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hdu : ContDiffOn ℝ l (derivWithin u (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
      hu.derivWithin hud le_rfl
    have hshift : ∫ t in (-1 : ℝ)..1, derivWithin u (Icc (-1 : ℝ) 1) t *
          iteratedDeriv l (fun s : ℝ ↦ (1 - s ^ 2) ^ (((l + 1 : ℕ) : ℝ) + μ - 1)) t =
        (-1 : ℝ) ^ l *
          ∫ t in (-1 : ℝ)..1, iteratedDerivWithin l (derivWithin u (Icc (-1 : ℝ) 1))
            (Icc (-1 : ℝ) 1) t * (1 - t ^ 2) ^ (((l + 1 : ℕ) : ℝ) + μ - 1) := by
      simpa only [show (l : ℝ) + (μ + 1) - 1 = ((l + 1 : ℕ) : ℝ) + μ - 1 by push_cast; ring]
        using ih (μ := μ + 1) (by linarith) hdu
    rw [hshift, ← iteratedDerivWithin_succ', pow_succ]; ring

/-- **`l`-fold Rodrigues integration by parts** against `(1 - t^2)^(l + μ - 1)` on `[-1, 1]`:
for `0 < μ`, `l : ℕ`, and any function `u : ℝ → ℝ` having `l` continuous derivatives on `[-1, 1]`,
`∫ t in -1..1, u t * d^l/dt^l [(1 - t^2)^(l + μ - 1)]` equals
`(-1)^l * ∫ t in -1..1, iteratedDeriv l u t * (1 - t^2)^(l + μ - 1)`. -/
theorem integral_mul_iteratedDeriv_one_sub_sq_of_smooth {μ : ℝ} (hμ : 0 < μ) (l : ℕ)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ l u (Icc (-1 : ℝ) 1)) :
    ∫ t in (-1 : ℝ)..1, u t *
        iteratedDeriv l (fun s : ℝ ↦ (1 - s ^ 2) ^ ((l : ℝ) + μ - 1)) t =
      (-1 : ℝ) ^ l *
        ∫ t in (-1 : ℝ)..1, iteratedDeriv l u t *
          (1 - t ^ 2) ^ ((l : ℝ) + μ - 1) := by
  rw [integral_mul_iteratedDeriv_one_sub_sq_within hμ l hu]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by rw [ae_iff]; simp] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  rw [iteratedDerivWithin_Icc_eq_iteratedDeriv ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩]

end RodriguesIBPSmooth

section CoefficientDecay

private lemma integral_one_sub_sq_rpow_shift {lam : ℝ} (hlam : 0 < lam) (l : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((l : ℝ) + lam - 1 / 2) =
      Real.sqrt Real.pi * Real.Gamma (lam + (l : ℝ) + 1 / 2) /
        (((l : ℝ) + lam) * Real.Gamma (lam + (l : ℝ))) := by
  have hsq := integral_gegenbauerPoly_sq (show 0 < lam + (l : ℝ) by linarith) 0
  simp only [gegenbauerPoly_zero, eval_one, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one,
    Nat.cast_zero, zero_add] at hsq
  rw [show (l : ℝ) + lam - 1 / 2 = lam + (l : ℝ) - 1 / 2 by ring, hsq]
  have hdup := Real.Gamma_mul_Gamma_add_half (lam + (l : ℝ))
  have hΓ1 : Real.Gamma (lam + (l : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hl_ne : (l : ℝ) + lam ≠ 0 := by linarith
  rw [show (l : ℝ) + lam = lam + (l : ℝ) by ring] at hl_ne ⊢
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero one_ne_zero hl_ne) (pow_ne_zero 2 hΓ1))
    (mul_ne_zero hl_ne hΓ1)]
  calc Real.pi * (2 : ℝ) ^ (1 - 2 * (lam + (l : ℝ))) * Real.Gamma (2 * (lam + (l : ℝ))) *
        ((lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ)))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
          ((2 : ℝ) ^ (1 - 2 * (lam + (l : ℝ))) * Real.Gamma (2 * (lam + (l : ℝ)))) *
          ((lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ))) := by
        rw [Real.mul_self_sqrt Real.pi_pos.le]; ring
    _ = Real.sqrt Real.pi *
          (Real.Gamma (2 * (lam + (l : ℝ))) * (2 : ℝ) ^ (1 - 2 * (lam + (l : ℝ))) *
            Real.sqrt Real.pi) * ((lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ))) := by ring
    _ = Real.sqrt Real.pi * (Real.Gamma (lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ) + 1 / 2)) *
          ((lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ))) := by rw [← hdup]
    _ = Real.sqrt Real.pi * Real.Gamma (lam + (l : ℝ) + 1 / 2) *
          (1 * (lam + (l : ℝ)) * Real.Gamma (lam + (l : ℝ)) ^ 2) := by ring

private lemma gamma_add_two_mul_div_gamma_add_le {lam : ℝ} (hlam : 0 < lam)
    {l : ℕ} (hl : 1 ≤ l) :
    Real.Gamma ((l : ℝ) + 2 * lam) / Real.Gamma ((l : ℝ) + lam) ≤
      (1 + lam + (Nat.floor lam : ℝ)) ^ lam * (l : ℝ) ^ lam := by
  set m : ℕ := Nat.floor lam
  set s : ℝ := lam - (m : ℝ)
  have hm_le : (m : ℝ) ≤ lam := Nat.floor_le hlam.le
  have hs0 : 0 ≤ s := sub_nonneg.mpr hm_le
  have hs1 : s ≤ 1 := by
    have hlt : lam < (m : ℝ) + 1 := Nat.lt_floor_add_one lam
    linarith
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  have hB_pos : 0 < 1 + lam + (m : ℝ) := by positivity
  set B : ℝ := (1 + lam + (m : ℝ)) * (l : ℝ)
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  set x : ℝ := (l : ℝ) + lam
  have hx : 0 < x := by linarith
  have hnat : ∀ k ≤ m, Real.Gamma (x + (k : ℝ)) / Real.Gamma x ≤ B ^ k := by
    intro k hk
    induction k with
    | zero => simp [div_self (Real.Gamma_pos_of_pos hx).ne']
    | succ k ih =>
      have hk' : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      have hxk : 0 < x + (k : ℝ) := by positivity
      have hstep : Real.Gamma (x + ((k + 1 : ℕ) : ℝ)) =
          (x + (k : ℝ)) * Real.Gamma (x + (k : ℝ)) := by
        rw [show x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 by push_cast; ring,
          Real.Gamma_add_one hxk.ne']
      rw [hstep, mul_div_assoc, pow_succ']
      refine mul_le_mul ?_ (ih (by omega))
        (div_nonneg (Real.Gamma_pos_of_pos hxk).le (Real.Gamma_pos_of_pos hx).le)
        (le_trans (by positivity) hB1)
      dsimp only [B, x]
      nlinarith
  have hfrac := Real.Gamma_add_div_Gamma_le_rpow (x := x + (m : ℝ)) (s := s)
    (by positivity) ⟨hs0, hs1⟩
  have hxm_le : x + (m : ℝ) ≤ B := by
    dsimp only [B, x]
    nlinarith
  have hfrac' : Real.Gamma (x + (m : ℝ) + s) / Real.Gamma (x + (m : ℝ)) ≤ B ^ s :=
    hfrac.trans (Real.rpow_le_rpow (by positivity) hxm_le hs0)
  have hΓxm : Real.Gamma (x + (m : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hprod : Real.Gamma ((l : ℝ) + 2 * lam) / Real.Gamma ((l : ℝ) + lam) =
      (Real.Gamma (x + (m : ℝ) + s) / Real.Gamma (x + (m : ℝ))) *
        (Real.Gamma (x + (m : ℝ)) / Real.Gamma x) := by
    rw [show (l : ℝ) + 2 * lam = x + (m : ℝ) + s by dsimp only [x, s]; ring,
      show (l : ℝ) + lam = x by rfl]
    field_simp [hΓxm, (Real.Gamma_pos_of_pos hx).ne']
  rw [hprod]
  calc (Real.Gamma (x + (m : ℝ) + s) / Real.Gamma (x + (m : ℝ))) *
          (Real.Gamma (x + (m : ℝ)) / Real.Gamma x)
      ≤ B ^ s * B ^ m :=
        mul_le_mul hfrac' (hnat m le_rfl)
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos hx).le)
          (Real.rpow_nonneg (by positivity) _)
    _ = B ^ (s + (m : ℝ)) := by
        rw [← Real.rpow_natCast B m, ← Real.rpow_add (by positivity)]
    _ = (1 + lam + (m : ℝ)) ^ lam * (l : ℝ) ^ lam := by
        rw [show s + (m : ℝ) = lam by dsimp only [s]; ring,
          Real.mul_rpow hB_pos.le (by positivity)]

/-- **Exponential decay of Gegenbauer–Fourier coefficients** (`l ≥ 1`) for functions satisfying
the Gottlieb–Shu derivative bound `|iteratedDeriv k u x| ≤ C_δ k! / δ^k` on `[-1, 1]`. -/
theorem abs_gegenbauerFourierCoeff_mul_eval_one_le {lam δ C_δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    ∃ C₁ > 0, ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
      ∀ l : ℕ, 1 ≤ l →
        |gegenbauerFourierCoeff lam l u| * (gegenbauerPoly ℝ lam l).eval 1 ≤
          C₁ * ((l : ℝ) ^ lam / (2 * δ) ^ l) := by
  let A_lam : ℝ := (1 + lam + (Nat.floor lam : ℝ)) ^ lam
  let K₀ : ℝ := C_δ * (Real.Gamma lam) ^ 2 * Real.Gamma (lam + 1 / 2) * Real.sqrt Real.pi /
    (Real.pi * (2 : ℝ) ^ (1 - 2 * lam) * (Real.Gamma (2 * lam)) ^ 2)
  have hK₀ : 0 < K₀ := by
    dsimp only [K₀]
    exact div_pos
      (mul_pos (mul_pos (mul_pos hCδ (sq_pos_of_pos (Real.Gamma_pos_of_pos hlam)))
        (Real.Gamma_pos_of_pos (by linarith))) (Real.sqrt_pos.mpr Real.pi_pos))
      (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _))
        (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))))
  have hA : 0 < A_lam := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K₀ * A_lam, mul_pos hK₀ hA, ?_⟩
  intro u hu_smooth hu_bound l hl
  have hrod_int : ∫ x in (-1 : ℝ)..1,
        u x * (gegenbauerPoly ℝ lam l).eval x * (1 - x ^ 2) ^ (lam - 1 / 2) =
      (((-1 : ℝ) ^ l / ((2 : ℝ) ^ l * (l ! : ℝ))) *
        (Real.Gamma (lam + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * lam) /
          (Real.Gamma (2 * lam) * Real.Gamma (lam + (l : ℝ) + 1 / 2)))) *
      ((-1 : ℝ) ^ l *
        ∫ x in (-1 : ℝ)..1, iteratedDeriv l u x * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2)) := by
    have hibp := integral_mul_iteratedDeriv_one_sub_sq_of_smooth (by linarith : 0 < lam + 1 / 2) l
      (hu_smooth.of_le le_top)
    rw [show (l : ℝ) + (lam + 1 / 2) - 1 = (l : ℝ) + lam - 1 / 2 by ring] at hibp
    rw [← hibp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp] with x hx1 hx
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hrod := one_sub_sq_rpow_mul_gegenbauerPoly_eq_iteratedDeriv hlam l
      ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    linear_combination u x * hrod
  have h_ibp_bound : |∫ x in (-1 : ℝ)..1,
        iteratedDeriv l u x * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2)| ≤
      (C_δ * (l ! : ℝ) / δ ^ l) *
        (Real.sqrt Real.pi * Real.Gamma (lam + (l : ℝ) + 1 / 2) /
          (((l : ℝ) + lam) * Real.Gamma (lam + (l : ℝ)))) := by
    rw [← integral_one_sub_sq_rpow_shift hlam l, ← intervalIntegral.integral_const_mul]
    have h1 : IntervalIntegrable (fun x : ℝ ↦
        iteratedDeriv l u x * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2)) volume (-1) 1 := by
      have hcont_within : IntervalIntegrable (fun x : ℝ ↦
          iteratedDerivWithin l u (Icc (-1 : ℝ) 1) x * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2))
          volume (-1) 1 := by
        simpa [mul_comm] using intervalIntegrable_one_sub_sq_rpow_mul_cont
          (a := (l : ℝ) + lam - 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) l])
          (continuousOn_iteratedDerivWithin_Icc (hu_smooth.of_le le_top))
      refine hcont_within.congr_ae ?_
      filter_upwards [ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ≠ (1 : ℝ) by rw [ae_iff]; simp),
        ae_restrict_mem measurableSet_uIoc] with x hx1 hx
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [iteratedDerivWithin_Icc_eq_iteratedDeriv ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩]
    have h2 : IntervalIntegrable (fun x : ℝ ↦
        (C_δ * (l ! : ℝ) / δ ^ l) * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2)) volume (-1) 1 := by
      simpa [mul_comm] using (intervalIntegrable_one_sub_sq_rpow_mul_cont
        (a := (l : ℝ) + lam - 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) l])
        (continuousOn_const (c := (1 : ℝ)))).const_mul (C_δ * (l ! : ℝ) / δ ^ l)
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) h1.abs h2 fun x hx ↦ ?_
    have hw_nonneg : 0 ≤ (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2) :=
      Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _
    rw [abs_mul, abs_of_nonneg hw_nonneg]
    exact mul_le_mul_of_nonneg_right (hu_bound l x hx) hw_nonneg
  have hnorm_pos : 0 < gegenbauerNormConst lam l := gegenbauerNormConst_pos hlam l
  have heval_pos : 0 < (gegenbauerPoly ℝ lam l).eval 1 := eval_one_gegenbauerPoly_pos hlam l
  rw [gegenbauerFourierCoeff_def, abs_mul, abs_of_pos (inv_pos.mpr hnorm_pos), hrod_int,
    abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos (pow_pos two_pos l) (Nat.cast_pos.mpr l.factorial_pos)),
    abs_of_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hstep1 :
      (gegenbauerNormConst lam l)⁻¹ *
        ((1 / ((2 : ℝ) ^ l * (l ! : ℝ))) *
          (Real.Gamma (lam + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * lam) /
            (Real.Gamma (2 * lam) * Real.Gamma (lam + (l : ℝ) + 1 / 2))) *
          |∫ x in (-1 : ℝ)..1,
            iteratedDeriv l u x * (1 - x ^ 2) ^ ((l : ℝ) + lam - 1 / 2)|) *
        (gegenbauerPoly ℝ lam l).eval 1 ≤
      (gegenbauerNormConst lam l)⁻¹ *
        ((1 / ((2 : ℝ) ^ l * (l ! : ℝ))) *
          (Real.Gamma (lam + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * lam) /
            (Real.Gamma (2 * lam) * Real.Gamma (lam + (l : ℝ) + 1 / 2))) *
          ((C_δ * (l ! : ℝ) / δ ^ l) *
            (Real.sqrt Real.pi * Real.Gamma (lam + (l : ℝ) + 1 / 2) /
              (((l : ℝ) + lam) * Real.Gamma (lam + (l : ℝ)))))) *
        (gegenbauerPoly ℝ lam l).eval 1 := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_ibp_bound (by positivity))
        (inv_pos.mpr hnorm_pos).le)
      heval_pos.le
  have hcancel :
      (gegenbauerNormConst lam l)⁻¹ *
        ((1 / ((2 : ℝ) ^ l * (l ! : ℝ))) *
          (Real.Gamma (lam + 1 / 2) * Real.Gamma ((l : ℝ) + 2 * lam) /
            (Real.Gamma (2 * lam) * Real.Gamma (lam + (l : ℝ) + 1 / 2))) *
          ((C_δ * (l ! : ℝ) / δ ^ l) *
            (Real.sqrt Real.pi * Real.Gamma (lam + (l : ℝ) + 1 / 2) /
              (((l : ℝ) + lam) * Real.Gamma (lam + (l : ℝ)))))) *
        (gegenbauerPoly ℝ lam l).eval 1 =
      K₀ * ((Real.Gamma ((l : ℝ) + 2 * lam) / Real.Gamma ((l : ℝ) + lam)) / (2 * δ) ^ l) := by
    rw [gegenbauerNormConst_def, eval_one_gegenbauerPoly_eq_gamma hlam l]
    dsimp only [K₀]
    have hlf : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have h2l : (2 : ℝ) ^ l ≠ 0 := pow_ne_zero l two_ne_zero
    have hδl : δ ^ l ≠ 0 := pow_ne_zero l (by linarith)
    have hll : (l : ℝ) + lam ≠ 0 := by linarith
    have hΓlam : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hΓ2lam : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓl2lam : Real.Gamma ((l : ℝ) + 2 * lam) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓllam : Real.Gamma (lam + (l : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓlhalf : Real.Gamma (lam + (l : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2pow : (2 : ℝ) ^ (1 - 2 * lam) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [mul_pow]
    rw [show lam + (l : ℝ) = (l : ℝ) + lam by ring] at hΓllam ⊢
    field_simp [hlf, h2l, hδl, hll, hΓlam, hΓ2lam, hΓl2lam, hΓllam, hΓlhalf, hpi, h2pow]
  refine hstep1.trans ?_
  rw [hcancel, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK₀.le
  have hgam := gamma_add_two_mul_div_gamma_add_le hlam hl
  calc (Real.Gamma ((l : ℝ) + 2 * lam) / Real.Gamma ((l : ℝ) + lam)) / (2 * δ) ^ l
      ≤ (A_lam * (l : ℝ) ^ lam) / (2 * δ) ^ l :=
        div_le_div_of_nonneg_right hgam (by positivity)
    _ = A_lam * ((l : ℝ) ^ lam / (2 * δ) ^ l) := by ring

end CoefficientDecay

section UniformConvergenceAndError

private lemma summable_rpow_mul_half_pow {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun l : ℕ ↦ (l : ℝ) ^ lam * ((1 / 2 : ℝ) ^ l)) := by
  let m : ℕ := Nat.floor lam + 1
  have hsum : Summable (fun l : ℕ ↦ (l : ℝ) ^ m * ((1 / 2 : ℝ) ^ l)) :=
    summable_pow_mul_geometric_of_norm_lt_one m (by norm_num)
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_) hsum
  rcases eq_or_ne l 0 with rfl | hl0
  · simp [Real.zero_rpow hlam.ne']
  · have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hl0)
    have hle : lam ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; exact (Nat.lt_floor_add_one lam).le
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl1 hle

private lemma intervalIntegral_weighted_tsum {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ} {w : ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} (hc : Summable c) (hw : IntegrableOn (fun t ↦ ‖w t‖) (Ioc a b) volume)
    (hF_int : ∀ n, IntervalIntegrable (F n) volume a b)
    (hF_le : ∀ n, ∀ t ∈ Ioc a b, ‖F n t‖ ≤ c n * ‖w t‖) :
    ∫ t in a..b, ∑' n, F n t = ∑' n, ∫ t in a..b, F n t := by
  have hIoc : ∀ n, IntegrableOn (F n) (Ioc a b) volume := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hF_int n)
  have hsum : Summable fun n ↦ ∫ t in Ioc a b, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hc.mul_right (∫ t in Ioc a b, ‖w t‖))
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hIoc n).norm (hw.const_mul (c n)) measurableSet_Ioc (hF_le n)
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (MeasureTheory.integral_tsum_of_summable_integral_norm hIoc hsum).symm

/-- **Uniformly convergent Gegenbauer–Fourier series** on `[-1, 1]`: for `0 < lam`, `1 ≤ δ`,
`0 < C_δ`, and `u` satisfying the Gottlieb–Shu derivative growth bound on `[-1, 1]`,
`∑_{l=0}^∞ û_l^λ C_l^λ(x) = u(x)` for every `x ∈ [-1, 1]`. -/
theorem hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly {lam δ C_δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) {u : ℝ → ℝ}
    (hu_smooth : ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1))
    (hu_bound : ∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun l : ℕ ↦ gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval x)
      (u x) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := abs_gegenbauerFourierCoeff_mul_eval_one_le hlam hδ hCδ
  let M : ℕ → ℝ := fun l ↦
    if l = 0 then |gegenbauerFourierCoeff lam 0 u| * (gegenbauerPoly ℝ lam 0).eval 1
    else C₁ * ((l : ℝ) ^ lam * ((1 / 2 : ℝ) ^ l))
  have hM_sum : Summable M := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_rpow_mul_half_pow hlam).mul_left C₁).comp_injective
      (add_left_injective 1)
  have hterm_le : ∀ l : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t‖ ≤ M l := by
    intro l t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hpoly := abs_gegenbauerPoly_eval_le_eval_one hlam l ht
    rcases eq_or_ne l 0 with rfl | hl0
    · simp only [M, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)
    · simp only [M, hl0, ↓reduceIte]
      have h1 := (mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)).trans
        (hdecay hu_smooth hu_bound l (Nat.one_le_iff_ne_zero.mpr hl0))
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
      have h2δ : (2 : ℝ) ^ l ≤ (2 * δ) ^ l := pow_le_pow_left₀ two_pos.le (by linarith) l
      rw [div_eq_mul_inv, one_div, inv_pow]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos two_pos l) h2δ) (by positivity)
  have hsummable : ∀ t ∈ Icc (-1 : ℝ) 1,
      Summable (fun l : ℕ ↦ gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) :=
    fun t ht ↦ Summable.of_norm_bounded hM_sum (fun l ↦ hterm_le l t ht)
  let v : ℝ → ℝ := fun t ↦
    ∑' l : ℕ, gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t
  have hv_cont : ContinuousOn v (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum
      (fun l ↦ (continuous_const.mul (gegenbauerPoly ℝ lam l).continuous).continuousOn)
      hM_sum hterm_le
  have horth : ∀ m : ℕ,
      ∫ t in (-1 : ℝ)..1,
        (v t - u t) * (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2) = 0 := by
    intro m
    let w : ℝ → ℝ := fun t ↦ (gegenbauerPoly ℝ lam m).eval t * (1 - t ^ 2) ^ (lam - 1 / 2)
    have hw_int : IntegrableOn (fun t ↦ ‖w t‖) (Ioc (-1 : ℝ) 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        ((intervalIntegrable_one_sub_sq_rpow_mul_cont (a := lam - 1 / 2) (by linarith)
          (gegenbauerPoly ℝ lam m).continuous.continuousOn).congr fun t _ ↦ by
            dsimp only [w]; ring)).norm
    have hF_int : ∀ l : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ (gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval t) * w t)
        volume (-1) 1 := fun l ↦
      (intervalIntegrable_one_sub_sq_rpow_mul_cont (a := lam - 1 / 2) (by linarith)
        (((continuous_const (y := gegenbauerFourierCoeff lam l u)).mul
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
      rw [hcongr, intervalIntegral_weighted_tsum (by norm_num) hM_sum hw_int hF_int fun l t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hterm_le l t (Ioc_subset_Icc_self ht)) (norm_nonneg _)]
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
          rw [hsq_congr, integral_gegenbauerPoly_sq hlam l, ← gegenbauerNormConst_def,
            gegenbauerFourierCoeff_def, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (gegenbauerNormConst_pos hlam l).ne', one_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [w]; ring
        · rw [integral_gegenbauerPoly_mul_eq_zero hlam hlm, mul_zero]
      simp_rw [hterm_int]
      rw [tsum_eq_single m (fun l hlm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hlm),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hdiff_int1 : IntervalIntegrable (fun t : ℝ ↦ v t * w t) volume (-1) 1 :=
      (intervalIntegrable_one_sub_sq_rpow_mul_cont (a := lam - 1 / 2) (by linarith)
        (hv_cont.mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr fun t _ ↦ by
          simp only [Pi.mul_apply, w]; ring
    have hdiff_int2 : IntervalIntegrable (fun t : ℝ ↦ u t * w t) volume (-1) 1 :=
      (intervalIntegrable_one_sub_sq_rpow_mul_cont (a := lam - 1 / 2) (by linarith)
        (hu_smooth.continuousOn.mul (gegenbauerPoly ℝ lam m).continuous.continuousOn)).congr
          fun t _ ↦ by simp only [Pi.mul_apply, w]; ring
    have hsub := intervalIntegral.integral_sub hdiff_int1 hdiff_int2
    rw [hv_int, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [w]; ring
  have hmem : MemLp (fun t ↦ v t - u t) 2 (jacobiMeasure (lam - 1 / 2) (lam - 1 / 2)) := by
    have hdiff_cont : ContinuousOn (fun t ↦ v t - u t) (Icc (-1 : ℝ) 1) :=
      hv_cont.sub hu_smooth.continuousOn
    rw [memLp_two_jacobiMeasure_iff (lam - 1 / 2) (lam - 1 / 2)
      ((hdiff_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
    have hint := intervalIntegrable_jacobiWeight_mul (by linarith : -1 < lam - 1 / 2)
      (by linarith : -1 < lam - 1 / 2) (hdiff_cont.pow 2)
    have hint' : IntegrableOn (fun x : ℝ ↦ jacobiWeight (lam - 1 / 2) (lam - 1 / 2) x *
        (v x - u x) ^ 2) (Ioc (-1 : ℝ) 1) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        hint).congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
      rw [jacobiWeight_def]; simp
    exact hint'.mono_set Ioo_subset_Ioc_self
  have hae := ae_eq_zero_on_Ioo_of_forall_intervalIntegral_gegenbauerPoly_mul_eq_zero
    hlam hmem horth
  have hae_Icc : (fun t ↦ v t - u t) =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] 0 := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have heqOn : EqOn (fun t ↦ v t - u t) 0 (Icc (-1 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_of_ae_eq hae_Icc
      (hv_cont.sub hu_smooth.continuousOn) continuousOn_const
      (closure_interior_Icc (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset
  have hvx : v x = u x := sub_eq_zero.mp (heqOn hx)
  rw [← hvx]
  exact (hsummable x hx).hasSum

/-- **Proposition A.1** (eqs. `(A.1)–(A.2)`, `ExpConv-arXiv-Sept2011.tex:1288–1327`): for fixed `0 <
lam`, `1 ≤ δ`,
`0 < C_δ`, there exists `C > 0` (depending only on `lam, δ, C_δ`) such that for any smooth
function `u : ℝ → ℝ` on `[-1, 1]` satisfying the Gottlieb–Shu derivative bound
`|iteratedDeriv k u x| ≤ C_δ * k! / δ ^ k` for all `k : ℕ` and `x ∈ [-1, 1]`, all `n ≥ 1` and
`x ∈ [-1, 1]` satisfy
`|(gegenbauerPartialSum lam n u).eval x - u x| ≤ C * (n ^ lam / (2 * δ) ^ n)`. -/
theorem gegenbauer_expansion_error_of_deriv_bound {lam δ C_δ : ℝ}
    (hlam : 0 < lam) (hδ : 1 ≤ δ) (hCδ : 0 < C_δ) :
    ∃ C > 0, ∀ {u : ℝ → ℝ}, ContDiffOn ℝ ⊤ u (Icc (-1 : ℝ) 1) →
      (∀ k : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k u x| ≤ C_δ * (k ! : ℝ) / δ ^ k) →
      ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Icc (-1 : ℝ) 1,
        |(gegenbauerPartialSum lam n u).eval x - u x| ≤ C * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := abs_gegenbauerFourierCoeff_mul_eval_one_le hlam hδ hCδ
  let tailTerm : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ lam * ((1 / 2 : ℝ) ^ (k + 1))
  have htail_sum : Summable tailTerm :=
    ((summable_nat_add_iff 1).mpr (summable_rpow_mul_half_pow hlam))
  have htail_pos : 0 < ∑' k : ℕ, tailTerm k :=
    htail_sum.tsum_pos (fun k ↦ by positivity) 0 (by dsimp only [tailTerm]; positivity)
  refine ⟨C₁ * (2 : ℝ) ^ lam * (∑' k : ℕ, tailTerm k),
    mul_pos (mul_pos hC₁ (Real.rpow_pos_of_pos two_pos _)) htail_pos, ?_⟩
  intro u hu_smooth hu_bound n hn x hx
  have hsum := hasSum_gegenbauerFourierCoeff_mul_gegenbauerPoly hlam hδ hCδ hu_smooth hu_bound hx
  have hsplit := hsum.summable.sum_add_tsum_nat_add (n + 1)
  rw [hsum.tsum_eq] at hsplit
  have hpart : (gegenbauerPartialSum lam n u).eval x =
      ∑ l ∈ Finset.range (n + 1),
        gegenbauerFourierCoeff lam l u * (gegenbauerPoly ℝ lam l).eval x := by
    have hmap := map_sum (evalRingHom x)
      (fun l ↦ C (gegenbauerFourierCoeff lam l u) * gegenbauerPoly ℝ lam l)
      (Finset.range (n + 1))
    simp only [coe_evalRingHom, eval_mul, eval_C] at hmap
    rwa [gegenbauerPartialSum_def]
  have herr : (gegenbauerPartialSum lam n u).eval x - u x =
      -(∑' k : ℕ, gegenbauerFourierCoeff lam (k + (n + 1)) u *
        (gegenbauerPoly ℝ lam (k + (n + 1))).eval x) := by
    linarith
  rw [herr, abs_neg]
  have hmaj_sum : Summable (fun k : ℕ ↦
      (C₁ * (2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k) :=
    htail_sum.mul_left _
  have hterm : ∀ k : ℕ,
      ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
          (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖ ≤
        (C₁ * (2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k := by
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hpoly := abs_gegenbauerPoly_eval_le_eval_one hlam (k + (n + 1)) hx
    have h1 := (mul_le_mul_of_nonneg_left hpoly (abs_nonneg _)).trans
      (hdecay hu_smooth hu_bound (k + (n + 1)) (by omega))
    refine h1.trans ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hnum_le : ((k + (n + 1) : ℕ) : ℝ) ^ lam ≤
        (2 : ℝ) ^ lam * (n : ℝ) ^ lam * ((k + 1 : ℕ) : ℝ) ^ lam := by
      have hbase : ((k + (n + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      calc ((k + (n + 1) : ℕ) : ℝ) ^ lam
          ≤ (2 * (n : ℝ) * ((k + 1 : ℕ) : ℝ)) ^ lam :=
            Real.rpow_le_rpow (by positivity) hbase hlam.le
        _ = (2 * (n : ℝ)) ^ lam * ((k + 1 : ℕ) : ℝ) ^ lam :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ lam * (n : ℝ) ^ lam * ((k + 1 : ℕ) : ℝ) ^ lam := by
            rw [Real.mul_rpow two_pos.le (by positivity)]
    have hden_ge : (2 : ℝ) ^ (k + 1) * (2 * δ) ^ n ≤ (2 * δ) ^ (k + (n + 1)) := by
      rw [show k + (n + 1) = (k + 1) + n by omega, pow_add (2 * δ) (k + 1) n]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ 2 * δ) (k + 1))
        (by positivity : (0 : ℝ) ≤ (2 * δ) ^ n)
    have hdiv : ((k + (n + 1) : ℕ) : ℝ) ^ lam / (2 * δ) ^ (k + (n + 1)) ≤
        ((2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k := by
      calc ((k + (n + 1) : ℕ) : ℝ) ^ lam / (2 * δ) ^ (k + (n + 1))
          ≤ ((2 : ℝ) ^ lam * (n : ℝ) ^ lam * ((k + 1 : ℕ) : ℝ) ^ lam) /
              ((2 : ℝ) ^ (k + 1) * (2 * δ) ^ n) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = ((2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k := by
            dsimp only [tailTerm]
            rw [one_div, inv_pow]
            ring
    calc C₁ * (((k + (n + 1) : ℕ) : ℝ) ^ lam / (2 * δ) ^ (k + (n + 1)))
        ≤ C₁ * (((2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k) :=
          mul_le_mul_of_nonneg_left hdiv hC₁.le
      _ = (C₁ * (2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k := by ring
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
        (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj_sum
  rw [← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, gegenbauerFourierCoeff lam (k + (n + 1)) u *
          (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖
      ≤ ∑' k : ℕ, ‖gegenbauerFourierCoeff lam (k + (n + 1)) u *
          (gegenbauerPoly ℝ lam (k + (n + 1))).eval x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (C₁ * (2 : ℝ) ^ lam * ((n : ℝ) ^ lam / (2 * δ) ^ n)) * tailTerm k :=
        hsum_norm.tsum_le_tsum hterm hmaj_sum
    _ = (C₁ * (2 : ℝ) ^ lam * (∑' k : ℕ, tailTerm k)) * ((n : ℝ) ^ lam / (2 * δ) ^ n) := by
        rw [tsum_mul_left]; ring

end UniformConvergenceAndError

end Papers.arxiv_1109_5509
