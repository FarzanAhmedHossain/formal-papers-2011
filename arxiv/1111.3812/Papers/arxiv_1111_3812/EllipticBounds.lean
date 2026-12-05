
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Vuorinen, Xiaohui Zhang, "On exterior
   moduli of quadrilaterals and special functions", arXiv:1111.3812v4,
   https://arxiv.org/abs/1111.3812. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1111_3812.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Anderson--Vamanamurthy--Vuorinen Elliptic Integral Monotonicity and Convexity

This module formalizes Lemma 2.18 of Matti Vuorinen and Xiaohui Zhang, *On exterior
moduli of quadrilaterals and special functions* (`arXiv:1111.3812v4`), originally due to
Anderson, Vamanamurthy, and Vuorinen (1997, Theorem 3.21(1),(7)):

1. The combination $r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r))$ is strictly increasing and
   strictly convex on $(0, 1)$, with right limit $\pi / 4$ at $0^+$ and left limit $1$ at $1^-$,
   and hence takes values strictly in $(\pi / 4, 1)$ on $(0, 1)$.
2. For every exponent $c \ge 1/2$, the combination $r'^c\mathcal{K}(r)$ is strictly decreasing on
   $[0, 1)$ from $\pi / 2$ down to $0$ as $r \to 1^-$.

## Main declarations

* `strictMonoOn_inv_sq_mul_legendreEc_sub`, `strictConvexOn_inv_sq_mul_legendreEc_sub`,
  `tendsto_inv_sq_mul_legendreEc_sub_nhdsGT_zero`, `tendsto_inv_sq_mul_legendreEc_sub_nhdsLT_one`,
  `inv_sq_mul_legendreEc_sub_bounds`: strict monotonicity, strict convexity, endpoint limits, and
  two-sided bounds on $(0, 1)$ for $r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r))$.
* `strictAntiOn_complModulus_rpow_mul_legendreK`,
  `tendsto_complModulus_rpow_mul_legendreK_nhdsLT_one`,
  `complModulus_rpow_mul_legendreK_bounds`: strict antitonicity on $[0, 1)$, vanishing limit as
  $r \to 1^-$, and two-sided bounds on $(0, 1)$ for $r'^c\mathcal{K}(r)$ ($c \ge 1/2$).

## Source correspondence

* `vz20130411.tex` (`arXiv:1111.3812v4`):
  - Lemma 2.18 (1): `strictMonoOn_inv_sq_mul_legendreEc_sub`,
    `strictConvexOn_inv_sq_mul_legendreEc_sub`, `tendsto_inv_sq_mul_legendreEc_sub_nhdsGT_zero`,
    `tendsto_inv_sq_mul_legendreEc_sub_nhdsLT_one`, `inv_sq_mul_legendreEc_sub_bounds`.
  - Lemma 2.18 (2): `strictAntiOn_complModulus_rpow_mul_legendreK`,
    `tendsto_complModulus_rpow_mul_legendreK_nhdsLT_one`,
    `complModulus_rpow_mul_legendreK_bounds`.
-/

public section

namespace Papers.arxiv_1111_3812

open _root_.Real Filter MeasureTheory intervalIntegral Set TauCeti TauCeti.Real
open scoped Topology

/-! ### 1. Integral Representation, Strict Monotonicity, and Convexity (Lemma 2.18 (1)) -/

private noncomputable def auxH1 (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, cos θ ^ 2 * (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)

private noncomputable def auxH1Deriv (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π / 2, r * sin θ ^ 2 * cos θ ^ 2 * (1 - r ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ)

private lemma inv_sq_mul_legendreEc_sub_eq_auxH1 {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ^ 2 < 1) :
    (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2 = auxH1 r := by
  have hs : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq hr1.le
  rw [hs, legendreEc_def, legendreK_def, legendreE_def, legendreF_def, auxH1,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (intervalIntegrable_legendreE_integrand r 0 (π / 2))
      ((intervalIntegrable_legendreF_integrand hr1 0 (π / 2)).const_mul _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hΔ := one_sub_mul_sin_sq_pos hr1 θ
  have hsplit : (1 - r ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) =
      (1 - r ^ 2 * sin θ ^ 2) * (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [← rpow_one_add' hΔ.le (by norm_num)]
    norm_num
  rw [hsplit]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hcos : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  field_simp [hr2]
  calc 1 - r ^ 2 * sin θ ^ 2 - (1 - r ^ 2)
      = r ^ 2 * (1 - sin θ ^ 2) := by ring
    _ = r ^ 2 * cos θ ^ 2 := by rw [hcos]

private lemma hasDerivAt_auxH1 {r : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt auxH1 (auxH1Deriv r) r := by
  let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 < 1}
  let G : ℝ × ℝ → ℝ := fun z ↦ cos z.2 ^ 2 * (1 - z.1 ^ 2 * sin z.2 ^ 2) ^ (-1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_lt (continuous_fst.pow 2) continuous_const
  have hG : ContDiffOn ℝ 1 G U :=
    (contDiff_snd.cos.pow 2).contDiffOn.mul
      ((contDiff_const.sub
        ((contDiff_fst.pow 2).mul (contDiff_snd.sin.pow 2))).contDiffOn.rpow_const_of_ne
        fun z (hz : z.1 ^ 2 < 1) ↦ (one_sub_mul_sin_sq_pos hz z.2).ne')
  have hsub : {r} ×ˢ uIcc (0 : ℝ) (π / 2) ⊆ U := fun z hz ↦ by
    simpa [U, mem_singleton_iff.mp hz.1] using hr
  obtain ⟨-, h⟩ := hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub
  refine h.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  have hz : (r, θ) ∈ U := hr
  have hGz : HasFDerivAt G (fderiv ℝ G (r, θ)) (r, θ) :=
    ((hG.differentiableOn one_ne_zero (r, θ) hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have hd : HasDerivAt (fun x ↦ G (x, θ)) (fderiv ℝ G (r, θ) (1, 0)) r :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x, θ)) r hGz
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r θ))
  have h1 := (hasDerivAt_one_sub_sq_mul_sin_sq_rpow hr (-1 / 2) θ).const_mul (cos θ ^ 2)
  rw [hd.unique h1]
  norm_num
  ring

private lemma auxH1Deriv_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < auxH1Deriv r := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  rw [auxH1Deriv]
  refine intervalIntegral.integral_pos pi_div_two_pos ?_ ?_
    ⟨π / 4, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
  · refine ((continuous_const.mul (continuous_sin.pow 2)).mul (continuous_cos.pow 2)).mul
      ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).rpow_const fun θ ↦
        Or.inl (one_sub_mul_sin_sq_pos hk θ).ne') |>.continuousOn
  · intro θ _
    have hΔ := one_sub_mul_sin_sq_pos hk θ
    exact mul_nonneg (mul_nonneg (mul_nonneg hr.1.le (sq_nonneg _)) (sq_nonneg _))
      (rpow_nonneg hΔ.le _)
  · have hΔ := one_sub_mul_sin_sq_pos hk (π / 4)
    have hs : 0 < sin (π / 4) :=
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have hc : 0 < cos (π / 4) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    exact mul_pos (mul_pos (mul_pos hr.1 (sq_pos_of_pos hs)) (sq_pos_of_pos hc))
      (rpow_pos_of_pos hΔ _)

private lemma auxH1Deriv_strictMonoOn : StrictMonoOn auxH1Deriv (Ioo 0 1) := by
  intro r hr s hs hrs
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hs2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  rw [auxH1Deriv, auxH1Deriv]
  have hcont (u : ℝ) (hu2 : u ^ 2 < 1) : ContinuousOn
      (fun θ ↦ u * sin θ ^ 2 * cos θ ^ 2 * (1 - u ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ))
      (Icc 0 (π / 2)) :=
    (((continuous_const.mul (continuous_sin.pow 2)).mul (continuous_cos.pow 2)).mul
      ((continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).rpow_const fun θ ↦
        Or.inl (one_sub_mul_sin_sq_pos hu2 θ).ne')).continuousOn
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt pi_div_two_pos
    (hcont r hr2) (hcont s hs2) ?_ ?_
  · intro θ _
    have hΔs := one_sub_mul_sin_sq_pos hs2 θ
    have hle : 1 - s ^ 2 * sin θ ^ 2 ≤ 1 - r ^ 2 * sin θ ^ 2 := by
      nlinarith [sq_lt_sq₀ hr.1.le hs.1.le |>.2 hrs, sq_nonneg (sin θ)]
    have hrpow : (1 - r ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ) ≤
        (1 - s ^ 2 * sin θ ^ 2) ^ (-3 / 2 : ℝ) :=
      rpow_le_rpow_of_nonpos hΔs hle (by norm_num)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrs.le (sq_nonneg _)) (sq_nonneg _))
      hrpow (rpow_nonneg (one_sub_mul_sin_sq_pos hr2 θ).le _)
      (mul_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) (sq_nonneg _))
  · refine ⟨π / 4, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
    have hΔr := one_sub_mul_sin_sq_pos hr2 (π / 4)
    have hΔs := one_sub_mul_sin_sq_pos hs2 (π / 4)
    have hsin : 0 < sin (π / 4) :=
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have hcos : 0 < cos (π / 4) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hle : 1 - s ^ 2 * sin (π / 4) ^ 2 ≤ 1 - r ^ 2 * sin (π / 4) ^ 2 := by
      nlinarith [sq_lt_sq₀ hr.1.le hs.1.le |>.2 hrs, sq_nonneg (sin (π / 4))]
    have hrpow : (1 - r ^ 2 * sin (π / 4) ^ 2) ^ (-3 / 2 : ℝ) ≤
        (1 - s ^ 2 * sin (π / 4) ^ 2) ^ (-3 / 2 : ℝ) :=
      rpow_le_rpow_of_nonpos hΔs hle (by norm_num)
    calc r * sin (π / 4) ^ 2 * cos (π / 4) ^ 2 * (1 - r ^ 2 * sin (π / 4) ^ 2) ^ (-3 / 2 : ℝ)
        < s * sin (π / 4) ^ 2 * cos (π / 4) ^ 2 * (1 - r ^ 2 * sin (π / 4) ^ 2) ^ (-3 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hrs (sq_pos_of_pos hsin))
              (sq_pos_of_pos hcos))
            (rpow_pos_of_pos hΔr _)
      _ ≤ s * sin (π / 4) ^ 2 * cos (π / 4) ^ 2 * (1 - s ^ 2 * sin (π / 4) ^ 2) ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow
            (mul_nonneg (mul_nonneg hs.1.le (sq_nonneg _)) (sq_nonneg _))

/-- Lemma 2.18 (1), strict monotonicity: $r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r))$ is
strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_inv_sq_mul_legendreEc_sub :
    StrictMonoOn (fun r : ℝ ↦ (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2)
      (Ioo 0 1) := by
  have hmono : StrictMonoOn auxH1 (Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun r hr ↦ (hasDerivAt_auxH1 (by nlinarith [hr.1, hr.2])).continuousAt.continuousWithinAt)
      fun r hr ↦ by
        have hx : r ∈ Ioo (0 : ℝ) 1 := interior_Ioo (a := (0 : ℝ)) (b := 1) ▸ hr
        rw [(hasDerivAt_auxH1 (by nlinarith [hx.1, hx.2])).deriv]
        exact auxH1Deriv_pos hx
  intro r hr s hs hrs
  dsimp only
  rw [inv_sq_mul_legendreEc_sub_eq_auxH1 hr.1.ne' (by nlinarith [hr.1, hr.2]),
    inv_sq_mul_legendreEc_sub_eq_auxH1 hs.1.ne' (by nlinarith [hs.1, hs.2])]
  exact hmono hr hs hrs

/-- Lemma 2.18 (1), strict convexity: $r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r))$ is
strictly convex on $(0, 1)$. -/
theorem strictConvexOn_inv_sq_mul_legendreEc_sub :
    StrictConvexOn ℝ (Ioo 0 1)
      (fun r : ℝ ↦ (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2) := by
  have hconv : StrictConvexOn ℝ (Ioo 0 1) auxH1 :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
      (fun r hr ↦ (hasDerivAt_auxH1 (by nlinarith [hr.1, hr.2])).continuousAt.continuousWithinAt)
      (by
        rw [interior_Ioo]
        exact auxH1Deriv_strictMonoOn.congr fun r hr ↦
          (hasDerivAt_auxH1 (by nlinarith [hr.1, hr.2])).deriv.symm)
  exact hconv.congr fun r hr ↦
    (inv_sq_mul_legendreEc_sub_eq_auxH1 hr.1.ne' (by nlinarith [hr.1, hr.2])).symm

/-- Lemma 2.18 (1), limit at $0^+$:
$\lim_{r \to 0^+} r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r)) = \pi / 4$. -/
theorem tendsto_inv_sq_mul_legendreEc_sub_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2)
      (𝓝[>] 0) (𝓝 (π / 4)) := by
  have h0 : auxH1 0 = π / 4 := by
    rw [auxH1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      one_rpow, mul_one]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (π / 2),
        HasDerivAt (fun t : ℝ ↦ t / 2 + sin (2 * t) / 4) (cos θ ^ 2) θ := by
      intro θ _
      refine (((hasDerivAt_id' θ).div_const 2).add
        (((Real.hasDerivAt_sin (2 * θ)).comp θ
          ((hasDerivAt_id' θ).const_mul 2)).div_const 4)).congr_deriv ?_
      rw [cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_cos.pow 2).intervalIntegrable 0 (π / 2))]
    norm_num
    rw [mul_div_cancel₀ π two_ne_zero, sin_pi]
    ring
  have hcont := (hasDerivAt_auxH1 (by norm_num : (0 : ℝ) ^ 2 < 1)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at hcont
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (inv_sq_mul_legendreEc_sub_eq_auxH1 hr.1.ne' (by nlinarith [hr.1, hr.2])).symm

/-- Lemma 2.18 (1), limit at $1^-$:
$\lim_{r \to 1^-} r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r)) = 1$. -/
theorem tendsto_inv_sq_mul_legendreEc_sub_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2)
      (𝓝[<] 1) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ (legendreEc r - (1 - r ^ 2) * legendreK r) / r ^ 2)
      (𝓝[<] 1) (𝓝 ((1 - 0) / 1 ^ 2)) := by
    refine ((tendsto_legendreEc_nhds_one.mono_left nhdsWithin_le_nhds).sub
      tendsto_one_sub_sq_mul_legendreK_nhdsLT_one).div ?_ (by norm_num)
    exact ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [complModulus_sq_of_mem_Ioo hr]

/-- Two-sided bounds from Lemma 2.18 (1):
$\pi/4 < r^{-2}(\mathcal{E}(r) - r'^2\mathcal{K}(r)) < 1$ for $r \in (0, 1)$. -/
theorem inv_sq_mul_legendreEc_sub_bounds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (legendreEc r - complModulus r ^ 2 * legendreK r) / r ^ 2 ∈ Ioo (π / 4) 1 := by
  set f := fun x : ℝ ↦ (legendreEc x - complModulus x ^ 2 * legendreK x) / x ^ 2
  have hlo : π / 4 < f r := by
    by_contra h
    push Not at h
    have hlt : ∀ x ∈ Ioo (0 : ℝ) r, f x < f r := fun x hx ↦
      strictMonoOn_inv_sq_mul_legendreEc_sub ⟨hx.1, hx.2.trans hr.2⟩ hr hx.2
    have hlim := tendsto_inv_sq_mul_legendreEc_sub_nhdsGT_zero
    have hmid : r / 2 ∈ Ioo (0 : ℝ) r := ⟨by linarith [hr.1], by linarith [hr.1]⟩
    have hlt2 := hlt (r / 2) hmid
    have hge2 : π / 4 ≤ f (r / 2) :=
      le_of_tendsto hlim
        (by filter_upwards [Ioo_mem_nhdsGT hmid.1] with x hx
            exact (strictMonoOn_inv_sq_mul_legendreEc_sub
              ⟨hx.1, hx.2.trans (hmid.2.trans hr.2)⟩ ⟨hmid.1, hmid.2.trans hr.2⟩ hx.2).le)
    linarith
  have hhi : f r < 1 := by
    by_contra h
    push Not at h
    have hgt : ∀ x ∈ Ioo r 1, f r < f x := fun x hx ↦
      strictMonoOn_inv_sq_mul_legendreEc_sub hr ⟨hr.1.trans hx.1, hx.2⟩ hx.1
    have hlim := tendsto_inv_sq_mul_legendreEc_sub_nhdsLT_one
    have hmid : (r + 1) / 2 ∈ Ioo r 1 := ⟨by linarith [hr.2], by linarith [hr.2]⟩
    have hgt2 := hgt ((r + 1) / 2) hmid
    have hle2 : f ((r + 1) / 2) ≤ 1 :=
      ge_of_tendsto hlim
        (by filter_upwards [Ioo_mem_nhdsLT hmid.2] with x hx
            exact (strictMonoOn_inv_sq_mul_legendreEc_sub
              ⟨hr.1.trans hmid.1, hmid.2⟩ ⟨hr.1.trans (hmid.1.trans hx.1), hx.2⟩ hx.1).le)
    linarith
  exact ⟨hlo, hhi⟩

/-! ### 2. Antitonicity and Vanishing Limit of $r'^c\mathcal{K}(r)$ (Lemma 2.18 (2)) -/

private lemma two_mul_legendreEc_sub_lt_zero {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    2 * legendreEc r - (2 - r ^ 2) * legendreK r < 0 := by
  have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hid : 2 * legendreEc r - (2 - r ^ 2) * legendreK r =
      r ^ 2 * ∫ θ in (0 : ℝ)..π / 2,
        (1 - 2 * sin θ ^ 2) * (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [legendreEc_def, legendreK_def, legendreE_def, legendreF_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_legendreE_integrand r 0 (π / 2)).const_mul 2)
        ((intervalIntegrable_legendreF_integrand hk 0 (π / 2)).const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hΔ := one_sub_mul_sin_sq_pos hk θ
    have hsplit : (1 - r ^ 2 * sin θ ^ 2) ^ (1 / 2 : ℝ) =
        (1 - r ^ 2 * sin θ ^ 2) * (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [← rpow_one_add' hΔ.le (by norm_num)]
      norm_num
    rw [hsplit]
    ring
  rw [hid]
  refine mul_neg_of_pos_of_neg (sq_pos_of_pos hr.1) ?_
  set g : ℝ → ℝ := fun θ ↦ (1 - 2 * sin θ ^ 2) * (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)
  set g₂ : ℝ → ℝ := fun θ ↦ -(1 - 2 * sin θ ^ 2) * (1 - r ^ 2 * cos θ ^ 2) ^ (-1 / 2 : ℝ)
  have hΔcos : ∀ θ, 0 < 1 - r ^ 2 * cos θ ^ 2 := fun θ ↦ by
    nlinarith [cos_sq_le_one θ, sq_nonneg (cos θ)]
  have hg_cont : Continuous g :=
    (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).mul
      (continuous_legendreF_integrand hk)
  have hg₂_cont : Continuous g₂ :=
    (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).neg.mul
      ((continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))).rpow_const fun θ ↦
        Or.inl (hΔcos θ).ne')
  have hg_int : IntervalIntegrable g volume 0 (π / 2) := hg_cont.intervalIntegrable 0 (π / 2)
  have hg₂_int : IntervalIntegrable g₂ volume 0 (π / 4) := hg₂_cont.intervalIntegrable 0 (π / 4)
  have hsplit_int : ∫ θ in (0 : ℝ)..π / 2, g θ =
      (∫ θ in (0 : ℝ)..π / 4, g θ) + ∫ θ in (π / 4)..π / 2, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int.mono_set (uIcc_subset_uIcc (by simp)
        (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos])))
      (hg_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos])
        (by simp)))).symm
  have hrefl : ∫ θ in (π / 4)..π / 2, g θ = ∫ θ in (0 : ℝ)..π / 4, g₂ θ := by
    have hsub := intervalIntegral.integral_comp_sub_left g (π / 2) (a := 0) (b := π / 4)
    have ha : π / 2 - π / 4 = π / 4 := by ring
    have hb : π / 2 - 0 = π / 2 := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [g, g₂]
    rw [sin_pi_div_two_sub]
    have hsc := sin_sq_add_cos_sq θ
    congr 1
    linarith
  rw [hsplit_int, hrefl, ← intervalIntegral.integral_add
    (hg_int.mono_set (uIcc_subset_uIcc (by simp)
      (by rw [uIcc_of_le (by linarith [pi_pos])]; constructor <;> linarith [pi_pos])))
    hg₂_int, ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by linarith [pi_pos])
    (hg_cont.add hg₂_cont).neg.continuousOn ?_
    ⟨π / 8, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
  · intro θ hθ
    have hsin_le_cos : sin θ ^ 2 ≤ cos θ ^ 2 := by
      have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
      have hsc : sin θ ≤ cos θ := by
        rw [← sin_pi_div_two_sub]
        exact sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hθ.1, pi_pos]) (by linarith [hθ.1]) (by linarith [hθ.2])
      nlinarith
    have h1_2sin : 0 ≤ 1 - 2 * sin θ ^ 2 := by
      have hsc := sin_sq_add_cos_sq θ
      linarith
    have hrpow : (1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) ≤
        (1 - r ^ 2 * cos θ ^ 2) ^ (-1 / 2 : ℝ) :=
      rpow_le_rpow_of_nonpos (hΔcos θ) (by nlinarith [sq_pos_of_pos hr.1]) (by norm_num)
    have hfac : g θ + g₂ θ = (1 - 2 * sin θ ^ 2) *
        ((1 - r ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) - (1 - r ^ 2 * cos θ ^ 2) ^ (-1 / 2 : ℝ)) := by
      dsimp [g, g₂]; ring
    rw [hfac]
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h1_2sin (sub_nonpos.2 hrpow))
  · have hsin_lt_cos : sin (π / 8) ^ 2 < cos (π / 8) ^ 2 := by
      have hs0 : 0 ≤ sin (π / 8) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith [pi_pos]) (by linarith [pi_pos])
      have hsc : sin (π / 8) < cos (π / 8) := by
        rw [← sin_pi_div_two_sub]
        exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
          (by linarith [pi_pos])
      nlinarith
    have h1_2sin : 0 < 1 - 2 * sin (π / 8) ^ 2 := by
      have hsc := sin_sq_add_cos_sq (π / 8)
      linarith
    have hrpow : (1 - r ^ 2 * sin (π / 8) ^ 2) ^ (-1 / 2 : ℝ) <
        (1 - r ^ 2 * cos (π / 8) ^ 2) ^ (-1 / 2 : ℝ) :=
      rpow_lt_rpow_of_neg (hΔcos (π / 8)) (by nlinarith [sq_pos_of_pos hr.1]) (by norm_num)
    have hfac : g (π / 8) + g₂ (π / 8) = (1 - 2 * sin (π / 8) ^ 2) *
        ((1 - r ^ 2 * sin (π / 8) ^ 2) ^ (-1 / 2 : ℝ) -
          (1 - r ^ 2 * cos (π / 8) ^ 2) ^ (-1 / 2 : ℝ)) := by
      dsimp [g, g₂]; ring
    rw [hfac]
    exact neg_pos.2 (mul_neg_of_pos_of_neg h1_2sin (sub_neg.2 hrpow))

private lemma strictAntiOn_complModulus_half_mul_legendreK :
    StrictAntiOn (fun r : ℝ ↦ complModulus r ^ (1 / 2 : ℝ) * legendreK r) (Ico 0 1) := by
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ complModulus x ^ (1 / 2 : ℝ) * legendreK x)
        ((2 * legendreEc r - (2 - r ^ 2) * legendreK r) /
          (2 * r * complModulus r ^ (3 / 2 : ℝ))) r := by
    intro r hr
    have hk : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hc : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
    have hc_sq : complModulus r ^ 2 = 1 - r ^ 2 := complModulus_sq_of_mem_Ioo hr
    have hd1 : HasDerivAt (fun x : ℝ ↦ complModulus x ^ (1 / 2 : ℝ))
        ((-r / complModulus r) * (1 / 2 : ℝ) * complModulus r ^ ((1 / 2 : ℝ) - 1)) r :=
      HasDerivAt.rpow_const (hasDerivAt_complModulus hk) (Or.inl hc.ne')
    refine (hd1.mul (hasDerivAt_legendreK hk)).congr_deriv ?_
    have hpow1 : complModulus r ^ ((1 / 2 : ℝ) - 1) * (complModulus r)⁻¹ =
        (complModulus r ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← rpow_neg_one, ← rpow_add hc, ← rpow_neg hc.le]
      norm_num
    have hpow2 : complModulus r ^ (1 / 2 : ℝ) / (1 - r ^ 2) =
        (complModulus r ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← hc_sq, show complModulus r ^ 2 = complModulus r ^ (2 : ℝ) by norm_cast,
        ← rpow_sub hc, ← rpow_neg hc.le]
      norm_num
    have hr_ne : r ≠ 0 := hr.1.ne'
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hc32 : complModulus r ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hc _).ne'
    calc (-r / complModulus r) * (1 / 2 : ℝ) * complModulus r ^ ((1 / 2 : ℝ) - 1) * legendreK r +
          complModulus r ^ (1 / 2 : ℝ) * ((legendreEc r - (1 - r ^ 2) * legendreK r) /
            (r * (1 - r ^ 2)))
        = -(r / 2) * (complModulus r ^ ((1 / 2 : ℝ) - 1) * (complModulus r)⁻¹) * legendreK r +
            (complModulus r ^ (1 / 2 : ℝ) / (1 - r ^ 2)) *
              ((legendreEc r - (1 - r ^ 2) * legendreK r) / r) := by
          field_simp [hr_ne, h1r2]
      _ = -(r / 2) * (complModulus r ^ (3 / 2 : ℝ))⁻¹ * legendreK r +
            (complModulus r ^ (3 / 2 : ℝ))⁻¹ *
              ((legendreEc r - (1 - r ^ 2) * legendreK r) / r) := by rw [hpow1, hpow2]
      _ = (2 * legendreEc r - (2 - r ^ 2) * legendreK r) /
            (2 * r * complModulus r ^ (3 / 2 : ℝ)) := by
          field_simp [hr_ne, hc32]
          ring
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) ?_ ?_
  · intro r hr
    exact (((continuous_const.sub (continuous_pow 2)).sqrt.rpow_const
      fun _ ↦ Or.inr (by norm_num)).continuousAt.mul
      (continuousOn_legendreK.continuousAt (mem_nhds_iff.2
        ⟨Ioo (-1) 1, fun x (hx : x ∈ Ioo (-1) 1) ↦ (by change x ^ 2 < 1; nlinarith [hx.1, hx.2]),
          isOpen_Ioo, ⟨by linarith [hr.1], hr.2⟩⟩))).continuousWithinAt
  · intro r hr
    have hx : r ∈ Ioo (0 : ℝ) 1 := interior_Ico (a := (0 : ℝ)) (b := 1) ▸ hr
    rw [(hderiv r hx).deriv]
    exact div_neg_of_neg_of_pos (two_mul_legendreEc_sub_lt_zero hx)
      (mul_pos (mul_pos two_pos hx.1) (rpow_pos_of_pos (complModulus_pos_of_mem_Ioo hx) _))

/-- Lemma 2.18 (2), strict monotonicity: for each $c \ge 1/2$, $r'^c\mathcal{K}(r)$ is
strictly decreasing on $[0, 1)$. -/
theorem strictAntiOn_complModulus_rpow_mul_legendreK {c : ℝ} (hc : 1 / 2 ≤ c) :
    StrictAntiOn (fun r : ℝ ↦ complModulus r ^ c * legendreK r) (Ico 0 1) := by
  intro r hr s hs hrs
  have hcr : 0 < complModulus r := complModulus_pos (by nlinarith [hr.1, hr.2])
  have hcs : 0 < complModulus s := complModulus_pos (by nlinarith [hs.1, hs.2])
  have hcs_le_r : complModulus s < complModulus r := by
    rw [complModulus_def, complModulus_def]
    exact sqrt_lt_sqrt (by nlinarith [hr.1, hs.2]) (by nlinarith [hr.1, hs.1, hrs])
  have hhalf := strictAntiOn_complModulus_half_mul_legendreK hr hs hrs
  have hrem : complModulus s ^ (c - 1 / 2) ≤ complModulus r ^ (c - 1 / 2) :=
    rpow_le_rpow hcs.le hcs_le_r.le (sub_nonneg.2 hc)
  have hsplit (x : ℝ) (hx : 0 < complModulus x) :
      complModulus x ^ c * legendreK x =
        complModulus x ^ (c - 1 / 2) * (complModulus x ^ (1 / 2 : ℝ) * legendreK x) := by
    rw [← mul_assoc, ← rpow_add hx, sub_add_cancel]
  dsimp only
  rw [hsplit s hcs, hsplit r hcr]
  calc complModulus s ^ (c - 1 / 2) * (complModulus s ^ (1 / 2 : ℝ) * legendreK s)
      ≤ complModulus r ^ (c - 1 / 2) * (complModulus s ^ (1 / 2 : ℝ) * legendreK s) :=
        mul_le_mul_of_nonneg_right hrem
          (mul_nonneg (rpow_nonneg hcs.le _) (legendreK_pos (by nlinarith [hs.1, hs.2])).le)
    _ < complModulus r ^ (c - 1 / 2) * (complModulus r ^ (1 / 2 : ℝ) * legendreK r) :=
        mul_lt_mul_of_pos_left hhalf (rpow_pos_of_pos hcr _)

/-- Lemma 2.18 (2), limit at $1^-$: for every $c > 0$,
$\lim_{r \to 1^-} r'^c\mathcal{K}(r) = 0$. -/
theorem tendsto_complModulus_rpow_mul_legendreK_nhdsLT_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ complModulus r ^ c * legendreK r) (𝓝[<] 1) (𝓝 0) := by
  have hcr_tendsto : Tendsto complModulus (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ ↦ √(1 - x ^ 2)) := by fun_prop
      have h := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      have h0 : √(1 - (1 : ℝ) ^ 2) = 0 := by norm_num
      rw [h0] at h
      rw [show complModulus = fun x ↦ √(1 - x ^ 2) from funext complModulus_def]
      exact h
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact complModulus_pos_of_mem_Ioo hr
  have hrpow0 : Tendsto (fun r : ℝ ↦ complModulus r ^ c) (𝓝[<] 1) (𝓝 0) := by
    simpa [Function.comp_def, zero_rpow hc.ne'] using
      ((continuous_id.rpow_const fun _ ↦ Or.inr hc.le).tendsto 0).comp
        (hcr_tendsto.mono_right nhdsWithin_le_nhds)
  have hlog : Tendsto (fun r : ℝ ↦ complModulus r ^ c * log (4 / complModulus r))
      (𝓝[<] 1) (𝓝 0) := by
    have hupper : Tendsto (fun r : ℝ ↦
        complModulus r ^ c * log 4 + (2 / c) * complModulus r ^ (c / 2)) (𝓝[<] 1) (𝓝 0) := by
      have hrpow_half : Tendsto (fun r : ℝ ↦ complModulus r ^ (c / 2)) (𝓝[<] 1) (𝓝 0) := by
        simpa [Function.comp_def, zero_rpow (half_pos hc).ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr (half_pos hc).le).tendsto 0).comp
            (hcr_tendsto.mono_right nhdsWithin_le_nhds)
      simpa using (hrpow0.mul_const (log 4)).add (hrpow_half.const_mul (2 / c))
    refine tendsto_const_nhds.squeeze' hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcr : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
      have hcr1 : complModulus r < 1 := complModulus_lt_one_of_mem_Ioo hr
      exact mul_nonneg (rpow_nonneg hcr.le c) (log_nonneg (by rw [le_div_iff₀ hcr]; linarith))
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcr : 0 < complModulus r := complModulus_pos_of_mem_Ioo hr
      have hc2 : 0 < c / 2 := half_pos hc
      have hlog_inv : log (complModulus r)⁻¹ ≤ (2 / c) * complModulus r ^ (-(c / 2)) := by
        have h1 : log ((complModulus r)⁻¹ ^ (c / 2)) = (c / 2) * log (complModulus r)⁻¹ :=
          log_rpow (inv_pos.2 hcr) (c / 2)
        have h2 : log ((complModulus r)⁻¹ ^ (c / 2)) ≤ (complModulus r)⁻¹ ^ (c / 2) - 1 :=
          log_le_sub_one_of_pos (rpow_pos_of_pos (inv_pos.2 hcr) _)
        have hinv_pow : (complModulus r)⁻¹ ^ (c / 2) = complModulus r ^ (-(c / 2)) := by
          rw [inv_rpow hcr.le, ← rpow_neg hcr.le]
        have hdiv : (1 : ℝ) / (c / 2) = 2 / c := by field_simp [hc.ne']
        calc log (complModulus r)⁻¹ = log ((complModulus r)⁻¹ ^ (c / 2)) / (c / 2) := by
              rw [h1, mul_div_cancel_left₀ _ hc2.ne']
          _ = (2 / c) * log ((complModulus r)⁻¹ ^ (c / 2)) := by
              rw [div_eq_mul_inv, mul_comm, ← one_div, hdiv]
          _ ≤ (2 / c) * ((complModulus r)⁻¹ ^ (c / 2) - 1) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 / c) * (complModulus r ^ (-(c / 2)) - 1) := by rw [hinv_pow]
          _ ≤ (2 / c) * complModulus r ^ (-(c / 2)) := by
              have : 0 < 2 / c := by positivity
              linarith
      have hlog4 : log (4 / complModulus r) ≤ log 4 + (2 / c) * complModulus r ^ (-(c / 2)) := by
        rw [div_eq_mul_inv, log_mul (by norm_num) (inv_pos.2 hcr).ne']
        linarith
      calc complModulus r ^ c * log (4 / complModulus r)
          ≤ complModulus r ^ c * (log 4 + (2 / c) * complModulus r ^ (-(c / 2))) :=
            mul_le_mul_of_nonneg_left hlog4 (rpow_nonneg hcr.le c)
        _ = complModulus r ^ c * log 4 +
              (2 / c) * (complModulus r ^ c * complModulus r ^ (-(c / 2))) := by ring
        _ = complModulus r ^ c * log 4 + (2 / c) * complModulus r ^ (c / 2) := by
            rw [← rpow_add hcr, show c + -(c / 2) = c / 2 by ring]
  have hdiff : Tendsto (fun r : ℝ ↦ complModulus r ^ c * (legendreK r - log (4 / complModulus r)))
      (𝓝[<] 1) (𝓝 0) := by
    have hrpow0' : Tendsto (fun r : ℝ ↦ √(1 - r ^ 2) ^ c) (𝓝[<] 1) (𝓝 0) := by
      simpa only [complModulus_def] using hrpow0
    simpa only [complModulus_def, mul_zero] using hrpow0'.mul tendsto_legendreK_sub_log_nhdsLT_one
  simpa [mul_sub] using hdiff.add hlog

/-- Two-sided bounds from Lemma 2.18 (2): for $c \ge 1/2$ and $r \in (0, 1)$,
$0 < r'^c\mathcal{K}(r) < \pi / 2$. -/
theorem complModulus_rpow_mul_legendreK_bounds {c : ℝ} (hc : 1 / 2 ≤ c) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    complModulus r ^ c * legendreK r ∈ Ioo 0 (π / 2) := by
  refine ⟨mul_pos (rpow_pos_of_pos (complModulus_pos_of_mem_Ioo hr) c)
    (legendreK_pos_of_mem_Ioo hr), ?_⟩
  have h0 : complModulus 0 ^ c * legendreK 0 = π / 2 := by
    simp [complModulus_zero, legendreK_zero]
  rw [← h0]
  exact strictAntiOn_complModulus_rpow_mul_legendreK hc ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

end Papers.arxiv_1111_3812
