module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Yang, "Adams type inequalities and
   related elliptic partial differential equations in dimension four", arXiv:1105.1528 (v1),
   https://arxiv.org/abs/1105.1528. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1105_1528.NonlinearIntegrals

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Uniform Nonlinear Integral Perturbation Bounds on `EnergySpace`

Proves the uniform local `L^1` integral perturbation bound `exists_nonlin_diff_integral_bound`
needed to establish Fréchet differentiability of `nonlinPotentialTerm` and `C¹` continuity of
the nonlinear derivative `nonlinPotentialDerivCLM` on `EnergySpace a b`.

## Main declarations
- `exists_nonlin_diff_integral_bound`: uniform local bound on
  `|∫ (g(x) / |x|^β) v(x) dx| ≤ ε ‖v‖_E` whenever `g(x) = f(x, s) - f(x, u₀(x))` with
  `|s - u₀(x)| ≤ |k(x)|` and `‖k‖_E ≤ δ`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 548–592).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open EnergySpace Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

private theorem volume_restrict_top_eq :
    (volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [volume_restrict_top_eq] at h

private theorem tendsto_setIntegral_compl_closedBall_zero {φ : R4 → ℝ}
    (hφ : Integrable φ volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in (Metric.closedBall (0 : R4) n)ᶜ, φ x) atTop (𝓝 0) := by
  have heq : ∀ n : ℕ,
      ∫ x in (Metric.closedBall (0 : R4) n)ᶜ, φ x =
        ∫ x : R4, (Metric.closedBall (0 : R4) n)ᶜ.indicator φ x := fun n ↦
    (integral_indicator (measurableSet_closedBall.compl)).symm
  simp_rw [heq]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : R4, (Metric.closedBall (0 : R4) n)ᶜ.indicator φ x)
      atTop (𝓝 (∫ x : R4, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖)
      (fun n ↦ hφ.aestronglyMeasurable.indicator measurableSet_closedBall.compl)
      hφ.norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ (Metric.closedBall (0 : R4) n)ᶜ <;> simp [hx]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hx : x ∉ (Metric.closedBall (0 : R4) n)ᶜ := by
        rw [mem_compl_iff, not_not, Metric.mem_closedBall, dist_zero_right]
        exact hN.trans (Nat.cast_le.2 hn)
      simp [hx]
  simpa only [integral_zero] using hlim

private theorem tendsto_setIntegral_abs_gt_zero {φ u : R4 → ℝ} (hφ : Integrable φ volume)
    (hu : Measurable u) :
    Tendsto (fun n : ℕ ↦ ∫ x in {x : R4 | (n : ℝ) < |u x|}, φ x) atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x : R4 | (n : ℝ) < |u x|} := fun _ ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hu)
  have heq : ∀ n : ℕ,
      ∫ x in {x : R4 | (n : ℝ) < |u x|}, φ x =
        ∫ x : R4, ({x : R4 | (n : ℝ) < |u x|}).indicator φ x := fun n ↦
    (integral_indicator (hmeas n)).symm
  simp_rw [heq]
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : R4, ({x : R4 | (n : ℝ) < |u x|}).indicator φ x)
      atTop (𝓝 (∫ x : R4, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖φ x‖)
      (fun n ↦ hφ.aestronglyMeasurable.indicator (hmeas n))
      hφ.norm (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ {x : R4 | (n : ℝ) < |u x|} <;> simp [hx]
    · obtain ⟨N, hN⟩ := exists_nat_ge |u x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hx : x ∉ {x : R4 | (n : ℝ) < |u x|} := by
        rw [Set.mem_ofPred_eq, not_lt]
        exact hN.trans (Nat.cast_le.2 hn)
      simp [hx]
  simpa only [integral_zero] using hlim

private theorem tendsto_integral_sub_min_zero {φ : R4 → ℝ} (hφ : Integrable φ volume)
    (hnn : ∀ x : R4, 0 ≤ φ x) :
    Tendsto (fun n : ℕ ↦ ∫ x : R4, (φ x - min (φ x) (n : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x : R4, (φ x - min (φ x) (n : ℝ)))
      atTop (𝓝 (∫ x : R4, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence φ
      (fun n ↦ hφ.aestronglyMeasurable.sub (hφ.aestronglyMeasurable.inf aestronglyMeasurable_const))
      hφ (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · have h1 : 0 ≤ φ x - min (φ x) (n : ℝ) := sub_nonneg.2 (min_le_left _ _)
      have h2 : φ x - min (φ x) (n : ℝ) ≤ φ x := by
        linarith [le_min (hnn x) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [Real.norm_of_nonneg h1]
      exact h2
    · obtain ⟨N, hN⟩ := exists_nat_ge (φ x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : φ x ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
      rw [min_eq_left hle, sub_self]
  simpa only [integral_zero] using hlim

private lemma exp_add_decomp_eq (A B : ℝ) :
    Real.exp (A + B) - 1 =
      (Real.exp A - 1) + (Real.exp B - 1) + (Real.exp A - 1) * (Real.exp B - 1) := by
  rw [Real.exp_add]; ring

private lemma exp_add_amgm_le (A B : ℝ) :
    Real.exp (A + B) - 1 ≤ (1 / 2 : ℝ) * (Real.exp (2 * A) - 1) +
      (1 / 2 : ℝ) * (Real.exp (2 * B) - 1) := by
  have h1 : Real.exp (A + B) = Real.exp A * Real.exp B := Real.exp_add A B
  have h2 : Real.exp (2 * A) = (Real.exp A) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h3 : Real.exp (2 * B) = (Real.exp B) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  nlinarith [sq_nonneg (Real.exp A - Real.exp B)]

private lemma nonlin_diff_pointwise_abs_dom {b₁ b₂ γ α₀ xnorm_b u₀v kv sv gv f_u f_s : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ) (hα₀ : 0 < α₀) (hxpos : 0 < xnorm_b)
    (hsk : |sv - u₀v| ≤ |kv|) (hgv : gv = f_s - f_u)
    (hf_u : |f_u| ≤ b₁ * |u₀v| + b₂ * |u₀v| ^ γ * (Real.exp (α₀ * u₀v ^ 2) - 1))
    (hf_s : |f_s| ≤ b₁ * |sv| + b₂ * |sv| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1)) :
    |gv / xnorm_b| ≤
      (2 * b₁ * (|u₀v| / xnorm_b) +
        b₂ * (1 + 2 ^ γ) * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b))) +
      (b₁ * (|kv| / xnorm_b) +
        b₂ * 2 ^ γ * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * kv ^ 2) - 1) / xnorm_b)) +
        b₂ * 2 ^ γ *
          ((|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) *
            (Real.exp (2 * α₀ * kv ^ 2) - 1)) +
        (b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) +
          b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * kv ^ 2) - 1) / xnorm_b)))) := by
  have hs_le : |sv| ≤ |u₀v| + |kv| := by linarith [abs_sub_abs_le_abs_sub sv u₀v]
  have hs_rpow : |sv| ^ γ ≤ 2 ^ γ * (|u₀v| ^ γ + |kv| ^ γ) :=
    (Real.rpow_le_rpow (abs_nonneg sv) hs_le (by linarith)).trans
      (rpow_add_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) (by linarith))
  have hs_sq : sv ^ 2 ≤ 2 * u₀v ^ 2 + 2 * kv ^ 2 := by
    rw [← sq_abs sv, ← sq_abs u₀v, ← sq_abs kv]
    have h1 : |sv| ^ 2 ≤ (|u₀v| + |kv|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_le 2
    nlinarith [sq_nonneg (|u₀v| - |kv|)]
  have hexp_s : Real.exp (α₀ * sv ^ 2) - 1 ≤
      Real.exp (2 * α₀ * u₀v ^ 2 + 2 * α₀ * kv ^ 2) - 1 := by
    have harg : α₀ * sv ^ 2 ≤ 2 * α₀ * u₀v ^ 2 + 2 * α₀ * kv ^ 2 := by nlinarith
    linarith [Real.exp_le_exp.2 harg]
  have hexp_u₀ : Real.exp (α₀ * u₀v ^ 2) - 1 ≤ Real.exp (2 * α₀ * u₀v ^ 2) - 1 := by
    have harg : α₀ * u₀v ^ 2 ≤ 2 * α₀ * u₀v ^ 2 := by nlinarith [sq_nonneg u₀v]
    linarith [Real.exp_le_exp.2 harg]
  have hexp_s1 : Real.exp (α₀ * sv ^ 2) - 1 ≤
      (Real.exp (2 * α₀ * u₀v ^ 2) - 1) + (Real.exp (2 * α₀ * kv ^ 2) - 1) +
        (Real.exp (2 * α₀ * u₀v ^ 2) - 1) * (Real.exp (2 * α₀ * kv ^ 2) - 1) :=
    hexp_s.trans_eq (exp_add_decomp_eq _ _)
  have h2u : 2 * (2 * α₀ * u₀v ^ 2) = 4 * α₀ * u₀v ^ 2 := by ring
  have h2k : 2 * (2 * α₀ * kv ^ 2) = 4 * α₀ * kv ^ 2 := by ring
  have hexp_s2 : Real.exp (α₀ * sv ^ 2) - 1 ≤
      (1 / 2 : ℝ) * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
        (1 / 2 : ℝ) * (Real.exp (4 * α₀ * kv ^ 2) - 1) := by
    simpa only [h2u, h2k] using hexp_s.trans (exp_add_amgm_le _ _)
  have hexp_nn : 0 ≤ Real.exp (α₀ * sv ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have h1_term : b₂ * |sv| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1) ≤
      b₂ * 2 ^ γ * |u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) +
        (Real.exp (2 * α₀ * kv ^ 2) - 1) +
        (Real.exp (2 * α₀ * u₀v ^ 2) - 1) * (Real.exp (2 * α₀ * kv ^ 2) - 1)) +
      b₂ * 2 ^ γ * |kv| ^ γ * ((1 / 2 : ℝ) * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
        (1 / 2 : ℝ) * (Real.exp (4 * α₀ * kv ^ 2) - 1)) := by
    calc b₂ * |sv| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1)
        ≤ b₂ * (2 ^ γ * (|u₀v| ^ γ + |kv| ^ γ)) * (Real.exp (α₀ * sv ^ 2) - 1) := by gcongr
      _ = b₂ * 2 ^ γ * |u₀v| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1) +
          b₂ * 2 ^ γ * |kv| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1) := by ring
      _ ≤ b₂ * 2 ^ γ * |u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) +
            (Real.exp (2 * α₀ * kv ^ 2) - 1) +
            (Real.exp (2 * α₀ * u₀v ^ 2) - 1) * (Real.exp (2 * α₀ * kv ^ 2) - 1)) +
          b₂ * 2 ^ γ * |kv| ^ γ * ((1 / 2 : ℝ) * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
            (1 / 2 : ℝ) * (Real.exp (4 * α₀ * kv ^ 2) - 1)) := by gcongr
  have h2gam : b₂ * 2 ^ γ * (1 / 2 : ℝ) = b₂ * 2 ^ (γ - 1) := by
    have hpow : (2 : ℝ) ^ γ * (1 / 2 : ℝ) = 2 ^ (γ - 1) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    calc b₂ * 2 ^ γ * (1 / 2 : ℝ) = b₂ * ((2 : ℝ) ^ γ * (1 / 2 : ℝ)) := by ring
      _ = b₂ * 2 ^ (γ - 1) := by rw [hpow]
  rw [abs_div, abs_of_pos hxpos, div_le_iff₀ hxpos]
  have hrhs : ((2 * b₁ * (|u₀v| / xnorm_b) +
        b₂ * (1 + 2 ^ γ) * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b))) +
      (b₁ * (|kv| / xnorm_b) +
        b₂ * 2 ^ γ * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * kv ^ 2) - 1) / xnorm_b)) +
        b₂ * 2 ^ γ * ((|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) *
          (Real.exp (2 * α₀ * kv ^ 2) - 1)) +
        (b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) +
          b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * kv ^ 2) - 1) / xnorm_b))))) *
        xnorm_b =
      2 * b₁ * |u₀v| + b₂ * (1 + 2 ^ γ) * |u₀v| ^ γ * (Real.exp (2 * α₀ * u₀v ^ 2) - 1) +
      b₁ * |kv| + b₂ * 2 ^ γ * |u₀v| ^ γ * (Real.exp (2 * α₀ * kv ^ 2) - 1) +
      b₂ * 2 ^ γ * |u₀v| ^ γ * (Real.exp (2 * α₀ * u₀v ^ 2) - 1) *
        (Real.exp (2 * α₀ * kv ^ 2) - 1) +
      b₂ * 2 ^ (γ - 1) * |kv| ^ γ * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
      b₂ * 2 ^ (γ - 1) * |kv| ^ γ * (Real.exp (4 * α₀ * kv ^ 2) - 1) := by
    field_simp [hxpos.ne']
    ring
  rw [hrhs]
  have hg_abs : |gv| ≤ |f_s| + |f_u| := by rw [hgv]; exact abs_sub _ _
  have hadd1 : b₁ * |sv| ≤ b₁ * |u₀v| + b₁ * |kv| := by nlinarith [hb₁]
  have hadd2 : b₂ * |u₀v| ^ γ * (Real.exp (α₀ * u₀v ^ 2) - 1) ≤
      b₂ * |u₀v| ^ γ * (Real.exp (2 * α₀ * u₀v ^ 2) - 1) := by gcongr
  have hexp_12 : b₂ * 2 ^ γ * |kv| ^ γ *
      ((1 / 2 : ℝ) * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
        (1 / 2 : ℝ) * (Real.exp (4 * α₀ * kv ^ 2) - 1)) =
      b₂ * 2 ^ (γ - 1) * |kv| ^ γ * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
      b₂ * 2 ^ (γ - 1) * |kv| ^ γ * (Real.exp (4 * α₀ * kv ^ 2) - 1) := by
    calc b₂ * 2 ^ γ * |kv| ^ γ * ((1 / 2 : ℝ) * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
          (1 / 2 : ℝ) * (Real.exp (4 * α₀ * kv ^ 2) - 1))
        = (b₂ * 2 ^ γ * (1 / 2 : ℝ)) * |kv| ^ γ * (Real.exp (4 * α₀ * u₀v ^ 2) - 1) +
          (b₂ * 2 ^ γ * (1 / 2 : ℝ)) * |kv| ^ γ * (Real.exp (4 * α₀ * kv ^ 2) - 1) := by ring
      _ = _ := by rw [h2gam]
  linarith [hg_abs, hf_s, hf_u, h1_term, hadd1, hadd2, hexp_12]

private lemma nonlin_diff_pointwise_rpow_dom
    {b₁ b₂ γ α₀ p xnorm_b u₀v kv sv gv f_u f_s : ℝ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ) (hα₀ : 0 < α₀) (hp : 1 < p) (hxpos : 0 < xnorm_b)
    (hsk : |sv - u₀v| ≤ |kv|) (hgv : gv = f_s - f_u)
    (hf_u : |f_u| ≤ b₁ * |u₀v| + b₂ * |u₀v| ^ γ * (Real.exp (α₀ * u₀v ^ 2) - 1))
    (hf_s : |f_s| ≤ b₁ * |sv| + b₂ * |sv| ^ γ * (Real.exp (α₀ * sv ^ 2) - 1)) :
    |gv / xnorm_b| ^ p ≤
      4 ^ p * ((2 * b₁) ^ p * (|u₀v| / xnorm_b) ^ p +
        (b₂ * (1 + 2 ^ γ)) ^ p *
          (|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) ^ p) +
      ((8 * b₁) ^ p * (|kv| / xnorm_b) ^ p +
        (8 * b₂ * 2 ^ γ) ^ p * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * kv ^ 2) - 1) / xnorm_b)) ^ p +
        (8 * b₂ * 2 ^ γ) ^ p *
          ((|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) *
            (Real.exp (2 * α₀ * kv ^ 2) - 1)) ^ p +
        (16 * b₂ * 2 ^ (γ - 1)) ^ p *
          (|kv| ^ γ * ((Real.exp (4 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) ^ p +
        (16 * b₂ * 2 ^ (γ - 1)) ^ p *
          (|kv| ^ γ * ((Real.exp (4 * α₀ * kv ^ 2) - 1) / xnorm_b)) ^ p) := by
  have habs := nonlin_diff_pointwise_abs_dom hb₁ hb₂ hγ hα₀ hxpos hsk hgv hf_u hf_s
  let h0a : ℝ := 2 * b₁ * (|u₀v| / xnorm_b)
  let h0b : ℝ := b₂ * (1 + 2 ^ γ) * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b))
  let e1 : ℝ := b₁ * (|kv| / xnorm_b)
  let e2 : ℝ := b₂ * 2 ^ γ * (|u₀v| ^ γ * ((Real.exp (2 * α₀ * kv ^ 2) - 1) / xnorm_b))
  let e3 : ℝ := b₂ * 2 ^ γ *
    ((|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) *
      (Real.exp (2 * α₀ * kv ^ 2) - 1))
  let e4 : ℝ := b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * u₀v ^ 2) - 1) / xnorm_b))
  let e5 : ℝ := b₂ * 2 ^ (γ - 1) * (|kv| ^ γ * ((Real.exp (4 * α₀ * kv ^ 2) - 1) / xnorm_b))
  have hh0a : 0 ≤ h0a := by positivity
  have hh0b : 0 ≤ h0b := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
  have he1 : 0 ≤ e1 := by positivity
  have he2 : 0 ≤ e2 := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
  have he3 : 0 ≤ e3 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
    (sub_nonneg.2 (Real.one_le_exp (by positivity))))
  have he4 : 0 ≤ e4 := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
  have he5 : 0 ≤ e5 := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
  have hp0 : 0 ≤ p := by linarith
  have hs1 :
      |gv / xnorm_b| ^ p ≤ 2 ^ p * (h0a + h0b) ^ p + 2 ^ p * (e1 + e2 + e3 + (e4 + e5)) ^ p :=
    ((Real.rpow_le_rpow (abs_nonneg _) habs hp0).trans
      (rpow_add_le_two_rpow_mul (add_nonneg hh0a hh0b)
        (add_nonneg (add_nonneg (add_nonneg he1 he2) he3) (add_nonneg he4 he5)) hp0)).trans_eq
      (mul_add _ _ _)
  have hs2 := rpow_add_le_two_rpow_mul hh0a hh0b hp0
  have hs3 := rpow_sum4_le he1 he2 he3 (add_nonneg he4 he5) hp0
  have hs4 := rpow_add_le_two_rpow_mul he4 he5 hp0
  have h2_2 : (2 : ℝ) ^ p * 2 ^ p = 4 ^ p := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
  have h2_4 : (2 : ℝ) ^ p * 4 ^ p = 8 ^ p := by
    rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
  have h8_2 : (8 : ℝ) ^ p * 2 ^ p = 16 ^ p := by
    rw [← Real.mul_rpow (by norm_num) zero_le_two]; norm_num
  have h0a_eq : h0a ^ p = (2 * b₁) ^ p * (|u₀v| / xnorm_b) ^ p :=
    Real.mul_rpow (by positivity) (div_nonneg (abs_nonneg _) hxpos.le)
  have h0b_eq : h0b ^ p = (b₂ * (1 + 2 ^ γ)) ^ p *
      (|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) ^ p :=
    Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
  have he1_eq : 8 ^ p * e1 ^ p = (8 * b₁) ^ p * (|kv| / xnorm_b) ^ p := by
    dsimp only [e1]
    rw [Real.mul_rpow hb₁.le (div_nonneg (abs_nonneg _) hxpos.le), ← mul_assoc,
      ← Real.mul_rpow (by norm_num) hb₁.le]
  have he2_eq : 8 ^ p * e2 ^ p = (8 * b₂ * 2 ^ γ) ^ p *
      (|u₀v| ^ γ * ((Real.exp (2 * α₀ * kv ^ 2) - 1) / xnorm_b)) ^ p := by
    dsimp only [e2]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le)),
      ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring_nf
  have he3_eq : 8 ^ p * e3 ^ p = (8 * b₂ * 2 ^ γ) ^ p *
      ((|u₀v| ^ γ * ((Real.exp (2 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) *
        (Real.exp (2 * α₀ * kv ^ 2) - 1)) ^ p := by
    dsimp only [e3]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le))
        (sub_nonneg.2 (Real.one_le_exp (by positivity)))),
      ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring_nf
  have he4_eq : 16 ^ p * e4 ^ p = (16 * b₂ * 2 ^ (γ - 1)) ^ p *
      (|kv| ^ γ * ((Real.exp (4 * α₀ * u₀v ^ 2) - 1) / xnorm_b)) ^ p := by
    dsimp only [e4]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le)),
      ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring_nf
  have he5_eq : 16 ^ p * e5 ^ p = (16 * b₂ * 2 ^ (γ - 1)) ^ p *
      (|kv| ^ γ * ((Real.exp (4 * α₀ * kv ^ 2) - 1) / xnorm_b)) ^ p := by
    dsimp only [e5]
    rw [Real.mul_rpow (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hxpos.le)),
      ← mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring_nf
  calc |gv / xnorm_b| ^ p
      ≤ 2 ^ p * (h0a + h0b) ^ p + 2 ^ p * (e1 + e2 + e3 + (e4 + e5)) ^ p := hs1
    _ ≤ 2 ^ p * (2 ^ p * (h0a ^ p + h0b ^ p)) +
          2 ^ p * (4 ^ p * (e1 ^ p + e2 ^ p + e3 ^ p + (e4 + e5) ^ p)) := by gcongr
    _ = 4 ^ p * (h0a ^ p + h0b ^ p) + 8 ^ p * (e1 ^ p + e2 ^ p + e3 ^ p + (e4 + e5) ^ p) := by
        rw [← mul_assoc, h2_2, ← mul_assoc, h2_4]
    _ ≤ 4 ^ p * (h0a ^ p + h0b ^ p) +
          8 ^ p * (e1 ^ p + e2 ^ p + e3 ^ p + 2 ^ p * (e4 ^ p + e5 ^ p)) := by gcongr
    _ = 4 ^ p * (h0a ^ p + h0b ^ p) +
          (8 ^ p * e1 ^ p + 8 ^ p * e2 ^ p + 8 ^ p * e3 ^ p +
            (8 ^ p * 2 ^ p) * e4 ^ p + (8 ^ p * 2 ^ p) * e5 ^ p) := by ring
    _ = _ := by rw [h0a_eq, h0b_eq, h8_2, he1_eq, he2_eq, he3_eq, he4_eq, he5_eq]

private lemma small_ball_exp_rpow_decay {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α q : ℝ} (hβ0 : 0 ≤ β) (hq : 1 ≤ q) (hβq : β * q < 4) (hα : 0 < α)
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 ≤ K ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ r₀ →
      Integrable (fun x : R4 ↦
        ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      (∫ x : R4, ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) ^ (1 / s₁) ≤
        K * ‖k‖ ^ (2 * (q / s₁)) := by
  obtain ⟨r₀, C, hr₀, hC, hbd⟩ :=
    exists_energySpace_exp_div_norm_rpow_memLp_small hab hβ0 hq hβq hα
  refine ⟨r₀, (r₀ ^ (-2 * q) * C) ^ (1 / s₁), hr₀, by positivity, fun k hk ↦ ?_⟩
  refine ⟨(hbd k hk).1, ?_⟩
  have h1 := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _)) _)
    (hbd k hk).2 (by positivity : 0 ≤ 1 / s₁)
  have h2 : (‖k‖ ^ 2 / r₀ ^ 2) ^ q * C = (r₀ ^ (-2 * q) * C) * ‖k‖ ^ (2 * q) := by
    rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_natCast ‖k‖,
      ← Real.rpow_natCast r₀, ← Real.rpow_mul (norm_nonneg k), ← Real.rpow_mul hr₀.le,
      Nat.cast_ofNat, div_eq_mul_inv, ← Real.rpow_neg hr₀.le]
    ring_nf
  rw [h2, Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg k)] at h1
  refine h1.trans_eq ?_
  congr 2; ring

private lemma nonlin_diff_T1_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β b₁ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hb₁ : 0 < b₁) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ k : EnergySpace a b,
      Integrable (fun x : R4 ↦ (8 * b₁) ^ subcritExp β * (|(toH2 k).toL2CLM x| / ‖x‖ ^ β) ^
        subcritExp β) volume ∧
      ∫ x : R4, (8 * b₁) ^ subcritExp β * (|(toH2 k).toL2CLM x| / ‖x‖ ^ β) ^ subcritExp β ≤
        K₁ * ‖k‖ ^ subcritExp β := by
  let p : ℝ := subcritExp β
  have hp1 : 1 < p := subcritExp_one_lt hβ4
  have hβp : β * p < 4 := mul_subcritExp_lt_four hβ0 hβ4
  obtain ⟨Cb, hCb, hCb_bd⟩ := exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hp1.le hβp
  refine ⟨(8 * b₁) ^ p * Cb, by positivity, fun k ↦ ⟨(hCb_bd k).1.const_mul _, ?_⟩⟩
  rw [integral_const_mul]
  calc (8 * b₁) ^ p * ∫ x : R4, (|(toH2 k).toL2CLM x| / ‖x‖ ^ β) ^ p
      ≤ (8 * b₁) ^ p * (Cb * ‖k‖ ^ p) := mul_le_mul_of_nonneg_left (hCb_bd k).2 (by positivity)
    _ = ((8 * b₁) ^ p * Cb) * ‖k‖ ^ p := by ring

private lemma subcrit_nested_exponents {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    1 < subcritExp β ∧ β * subcritExp β < 4 ∧ 1 < subcritExp (β * subcritExp β) ∧
      β * subcritExp β * subcritExp (β * subcritExp β) < 4 ∧
      (subcritExp (β * subcritExp β)).HolderConjugate
        (subcritExp (β * subcritExp β) / (subcritExp (β * subcritExp β) - 1)) ∧
      1 < subcritExp (β * subcritExp β) / (subcritExp (β * subcritExp β) - 1) := by
  have hp1 : 1 < subcritExp β := subcritExp_one_lt hβ4
  have hβp : β * subcritExp β < 4 := mul_subcritExp_lt_four hβ0 hβ4
  have hs₁ : 1 < subcritExp (β * subcritExp β) := subcritExp_one_lt hβp
  have hβps₁ : β * subcritExp β * subcritExp (β * subcritExp β) < 4 :=
    mul_subcritExp_lt_four (mul_nonneg hβ0 (by linarith)) hβp
  have hconj := holderConjugate_of_one_lt hs₁
  exact ⟨hp1, hβp, hs₁, hβps₁, hconj, hconj.symm.lt⟩

private lemma energySpace_abs_rpow_integral_pow_le {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hγ : 1 ≤ γ) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ k : EnergySpace a b,
      let p : ℝ := subcritExp β
      let s₁ : ℝ := subcritExp (β * p)
      let s₁' : ℝ := s₁ / (s₁ - 1)
      (∫ x : R4, |(toH2 k).toL2CLM x| ^ (γ * p * s₁')) ^ (1 / s₁') ≤
        Cu ^ (1 / s₁') * ‖k‖ ^ (γ * p) := by
  obtain ⟨hp1, _, _, _, _, hs₁'1⟩ := subcrit_nested_exponents hβ0 hβ4
  let p : ℝ := subcritExp β
  let s₁ : ℝ := subcritExp (β * p)
  let s₁' : ℝ := s₁ / (s₁ - 1)
  obtain ⟨Cu, hCu, hCu_bd⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hγ hp1.le) hs₁'1.le)
  refine ⟨Cu, hCu, fun k ↦ ?_⟩
  have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hCu_bd k) (by positivity : 0 ≤ 1 / s₁')
  rw [Real.mul_rpow hCu.le (Real.rpow_nonneg (norm_nonneg k) _),
    ← Real.rpow_mul (norm_nonneg k)] at h1
  have hs₁'_ne : s₁' ≠ 0 := by linarith
  have hexp : γ * p * s₁' * (1 / s₁') = γ * p := by field_simp
  rwa [hexp] at h1

private lemma nonlin_diff_T2_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α₀ b₂ γ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ)
    (u₀ : EnergySpace a b) :
    ∃ r₂ K₂ : ℝ, 0 < r₂ ∧ 0 ≤ K₂ ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ r₂ →
      Integrable (fun x : R4 ↦ (8 * b₂ * 2 ^ γ) ^ subcritExp β *
        (|(toH2 u₀).toL2CLM x| ^ γ *
          ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β) volume ∧
      ∫ x : R4, (8 * b₂ * 2 ^ γ) ^ subcritExp β *
        (|(toH2 u₀).toL2CLM x| ^ γ *
          ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β ≤ K₂ * ‖k‖ ^ subcritExp β := by
  obtain ⟨hp1, hβp, hs₁, hβps₁, _, _⟩ := subcrit_nested_exponents hβ0 hβ4
  let p : ℝ := subcritExp β
  let s₁ : ℝ := subcritExp (β * p)
  let s₁' : ℝ := s₁ / (s₁ - 1)
  obtain ⟨r₂, K_dec, hr₂, hK_dec, hdec⟩ := small_ball_exp_rpow_decay hab hβ0
    (one_le_mul_of_one_le_of_one_le hp1.le hs₁.le) (by simpa only [mul_assoc] using hβps₁)
    (by positivity : 0 < 2 * α₀) hs₁.le
  let I₂ := (∫ x : R4, |(toH2 u₀).toL2CLM x| ^ (γ * p * s₁')) ^ (1 / s₁')
  have hI₂ : 0 ≤ I₂ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  refine ⟨min 1 r₂, (8 * b₂ * 2 ^ γ) ^ p * (I₂ * K_dec), lt_min zero_lt_one hr₂, by positivity,
    fun k hk ↦ ?_⟩
  have hk1 : ‖k‖ ≤ 1 := hk.trans (min_le_left _ _)
  have hk2 : ‖k‖ ≤ r₂ := hk.trans (min_le_right _ _)
  have hpack := integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 hp1.le hβp
    (by positivity : 0 < 2 * α₀) hγ u₀ k
  refine ⟨hpack.1.const_mul _, ?_⟩
  have hcs := hpack.2 hs₁ hβps₁
  have hdk := (hdec k hk2).2
  have hexp_simpl : 2 * (p * s₁ / s₁) = 2 * p := by
    congr 1; exact mul_div_cancel_right₀ _ (by dsimp only [p, s₁]; linarith)
  rw [hexp_simpl] at hdk
  have hk2p : ‖k‖ ^ (2 * p) ≤ ‖k‖ ^ p :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg k) hk1 (by positivity) (by linarith)
  rw [integral_const_mul]
  calc (8 * b₂ * 2 ^ γ) ^ p * ∫ x : R4,
          (|(toH2 u₀).toL2CLM x| ^ γ *
            ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p
      ≤ (8 * b₂ * 2 ^ γ) ^ p * (I₂ * (K_dec * ‖k‖ ^ (2 * p))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hdk hI₂)) (by positivity)
    _ ≤ (8 * b₂ * 2 ^ γ) ^ p * (I₂ * (K_dec * ‖k‖ ^ p)) := by gcongr
    _ = ((8 * b₂ * 2 ^ γ) ^ p * (I₂ * K_dec)) * ‖k‖ ^ p := by ring

private lemma nonlin_diff_T3_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α₀ b₂ γ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ)
    (u₀ : EnergySpace a b) :
    ∃ r₃ K₃ : ℝ, 0 < r₃ ∧ 0 ≤ K₃ ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ r₃ →
      Integrable (fun x : R4 ↦ (8 * b₂ * 2 ^ γ) ^ subcritExp β *
        ((|(toH2 u₀).toL2CLM x| ^ γ *
            ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
          (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ subcritExp β) volume ∧
      ∫ x : R4, (8 * b₂ * 2 ^ γ) ^ subcritExp β *
        ((|(toH2 u₀).toL2CLM x| ^ γ *
            ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
          (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ subcritExp β ≤
        K₃ * ‖k‖ ^ subcritExp β := by
  obtain ⟨hp1, hβp, hs₁, hβps₁, hconj, hs₁'1⟩ := subcrit_nested_exponents hβ0 hβ4
  let p : ℝ := subcritExp β
  let s₁ : ℝ := subcritExp (β * p)
  let s₁' : ℝ := s₁ / (s₁ - 1)
  have hf₃_int_base := (integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0
    (one_le_mul_of_one_le_of_one_le hp1.le hs₁.le) (by simpa only [mul_assoc] using hβps₁)
    (by positivity : 0 < 2 * α₀) hγ u₀ u₀).1
  obtain ⟨r₃, K_dec, hr₃, hK_dec, hdec⟩ := small_ball_exp_rpow_decay hab le_rfl
    (one_le_mul_of_one_le_of_one_le hp1.le hs₁'1.le) (by norm_num)
    (by positivity : 0 < 2 * α₀) hs₁'1.le
  let I₃ := (∫ x : R4, (|(toH2 u₀).toL2CLM x| ^ γ *
      ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ (p * s₁)) ^ (1 / s₁)
  have hI₃ : 0 ≤ I₃ := Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg (sub_nonneg.2
      (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) _))) _) _
  refine ⟨min 1 r₃, (8 * b₂ * 2 ^ γ) ^ p * (I₃ * K_dec), lt_min zero_lt_one hr₃, by positivity,
    fun k hk ↦ ?_⟩
  have hk1 : ‖k‖ ≤ 1 := hk.trans (min_le_left _ _)
  have hk3 : ‖k‖ ≤ r₃ := hk.trans (min_le_right _ _)
  let f₃ : R4 → ℝ := fun x ↦ (|(toH2 u₀).toL2CLM x| ^ γ *
    ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p
  let g₃ : R4 → ℝ := fun x ↦ (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) ^ p
  have hf₃_m : AEStronglyMeasurable f₃ volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u₀))).mul
        (aestronglyMeasurable_exp_div_norm_rpow (2 * α₀) β u₀))
  have hg₃_m : AEStronglyMeasurable g₃ volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
        continuous_const).comp_aestronglyMeasurable (aestronglyMeasurable_toL2 k))
  have hf₃_i : Integrable (fun x : R4 ↦ |f₃ x| ^ s₁) volume := by
    refine hf₃_int_base.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f₃]
    have hnn : 0 ≤ |(toH2 u₀).toL2CLM x| ^ γ *
        ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg (sub_nonneg.2
        (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) _))
    rw [abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn]
  have hg₃_i : Integrable (fun x : R4 ↦ |g₃ x| ^ s₁') volume := by
    refine (hdec k hk3).1.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g₃]
    have hnn : 0 ≤ Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (by positivity))
    rw [Real.rpow_zero, div_one, abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn]
  obtain ⟨hmul, hcs⟩ := holder_mul_integrable_and_bound hconj hf₃_m hg₃_m hf₃_i hg₃_i
  have hprod_eq : ∀ x : R4,
      ((|(toH2 u₀).toL2CLM x| ^ γ *
          ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
        (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ p = f₃ x * g₃ x := fun x ↦ by
    have h1 : 0 ≤ |(toH2 u₀).toL2CLM x| ^ γ *
        ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg (sub_nonneg.2
        (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) _))
    have h2 : 0 ≤ Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1 :=
      sub_nonneg.2 (Real.one_le_exp (by positivity))
    exact Real.mul_rpow h1 h2
  refine ⟨(hmul.congr (Eventually.of_forall fun x ↦ (hprod_eq x).symm)).const_mul _, ?_⟩
  have hdk := (hdec k hk3).2
  have hexp_simpl : 2 * (p * s₁' / s₁') = 2 * p := by
    congr 1; exact mul_div_cancel_right₀ _ (by dsimp only [p, s₁, s₁']; linarith)
  rw [hexp_simpl] at hdk
  have hk2p : ‖k‖ ^ (2 * p) ≤ ‖k‖ ^ p :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg k) hk1 (by positivity) (by linarith)
  have hf₃_eq : (∫ x : R4, |f₃ x| ^ s₁) ^ (1 / s₁) = I₃ := by
    congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [f₃]
      have hnn : 0 ≤ |(toH2 u₀).toL2CLM x| ^ γ *
          ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg (sub_nonneg.2
          (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) _))
      rw [abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn])
  have hg₃_eq : (∫ x : R4, |g₃ x| ^ s₁') ^ (1 / s₁') = (∫ x : R4,
      ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ (0 : ℝ)) ^ (p * s₁')) ^
        (1 / s₁') := by
    congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g₃]
      have hnn : 0 ≤ Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1 :=
        sub_nonneg.2 (Real.one_le_exp (by positivity))
      rw [Real.rpow_zero, div_one, abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn])
  have hmul_abs : ∫ x : R4, ((|(toH2 u₀).toL2CLM x| ^ γ *
        ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
      (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ p = ∫ x : R4, |f₃ x * g₃ x| :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      have h1 : 0 ≤ f₃ x := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg _) _))) _
      have h2 : 0 ≤ g₃ x := Real.rpow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) _
      dsimp only
      rw [hprod_eq x, abs_of_nonneg (mul_nonneg h1 h2)])
  rw [integral_const_mul, hmul_abs]
  calc (8 * b₂ * 2 ^ γ) ^ p * ∫ x : R4, |f₃ x * g₃ x|
      ≤ (8 * b₂ * 2 ^ γ) ^ p * (I₃ * (K_dec * ‖k‖ ^ (2 * p))) := by
        gcongr
        refine hcs.trans ?_
        rw [hf₃_eq, hg₃_eq]
        exact mul_le_mul_of_nonneg_left hdk hI₃
    _ ≤ (8 * b₂ * 2 ^ γ) ^ p * (I₃ * (K_dec * ‖k‖ ^ p)) := by gcongr
    _ = ((8 * b₂ * 2 ^ γ) ^ p * (I₃ * K_dec)) * ‖k‖ ^ p := by ring

private lemma nonlin_diff_T4_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α₀ b₂ γ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ)
    (u₀ : EnergySpace a b) :
    ∃ K₄ : ℝ, 0 ≤ K₄ ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ 1 →
      Integrable (fun x : R4 ↦ (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β *
        (|(toH2 k).toL2CLM x| ^ γ *
          ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β) volume ∧
      ∫ x : R4, (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β *
        (|(toH2 k).toL2CLM x| ^ γ *
          ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β ≤ K₄ * ‖k‖ ^ subcritExp β := by
  obtain ⟨Cu, hCu, hCu_bd⟩ := energySpace_abs_rpow_integral_pow_le hab hβ0 hβ4 hγ
  obtain ⟨hp1, hβp, hs₁, hβps₁, _, _⟩ := subcrit_nested_exponents hβ0 hβ4
  let p : ℝ := subcritExp β
  let s₁ : ℝ := subcritExp (β * p)
  let s₁' : ℝ := s₁ / (s₁ - 1)
  let I₄ := (∫ x : R4, ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^
    (p * s₁)) ^ (1 / s₁)
  have hI₄ : 0 ≤ I₄ := Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
    (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (Real.rpow_nonneg (norm_nonneg _) _)) _) _
  refine ⟨(16 * b₂ * 2 ^ (γ - 1)) ^ p * (Cu ^ (1 / s₁') * I₄), by positivity, fun k hk1 ↦ ?_⟩
  have hpack := integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 hp1.le hβp
    (by positivity : 0 < 4 * α₀) hγ k u₀
  refine ⟨hpack.1.const_mul _, ?_⟩
  have hcs := hpack.2 hs₁ hβps₁
  have hk_rpow := hCu_bd k
  have hk_gp : ‖k‖ ^ (γ * p) ≤ ‖k‖ ^ p :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg k) hk1 (by positivity) (by nlinarith)
  rw [integral_const_mul]
  calc (16 * b₂ * 2 ^ (γ - 1)) ^ p * ∫ x : R4,
          (|(toH2 k).toL2CLM x| ^ γ *
            ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p
      ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ p * ((Cu ^ (1 / s₁') * ‖k‖ ^ (γ * p)) * I₄) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hk_rpow hI₄))
          (by positivity)
    _ ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ p * ((Cu ^ (1 / s₁') * ‖k‖ ^ p) * I₄) := by gcongr
    _ = ((16 * b₂ * 2 ^ (γ - 1)) ^ p * (Cu ^ (1 / s₁') * I₄)) * ‖k‖ ^ p := by ring

private lemma nonlin_diff_T5_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α₀ b₂ γ : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ) :
    ∃ r₅ K₅ : ℝ, 0 < r₅ ∧ 0 ≤ K₅ ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ r₅ →
      Integrable (fun x : R4 ↦ (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β *
        (|(toH2 k).toL2CLM x| ^ γ *
          ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β) volume ∧
      ∫ x : R4, (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β *
        (|(toH2 k).toL2CLM x| ^ γ *
          ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^
          subcritExp β ≤ K₅ * ‖k‖ ^ subcritExp β := by
  obtain ⟨hp1, hβp, hs₁, hβps₁, _, _⟩ := subcrit_nested_exponents hβ0 hβ4
  let p : ℝ := subcritExp β
  let s₁ : ℝ := subcritExp (β * p)
  obtain ⟨r₅, K_dec, hr₅, hK_dec, hdec⟩ := small_ball_exp_rpow_decay hab hβ0
    (one_le_mul_of_one_le_of_one_le hp1.le hs₁.le) (by simpa only [mul_assoc] using hβps₁)
    (by positivity : 0 < 4 * α₀) hs₁.le
  let s₁' : ℝ := s₁ / (s₁ - 1)
  obtain ⟨Cu, hCu, hCu_bd⟩ := energySpace_abs_rpow_integral_pow_le hab hβ0 hβ4 hγ
  refine ⟨min 1 r₅, (16 * b₂ * 2 ^ (γ - 1)) ^ p * (Cu ^ (1 / s₁') * K_dec),
    lt_min zero_lt_one hr₅, by positivity, fun k hk ↦ ?_⟩
  have hk1 : ‖k‖ ≤ 1 := hk.trans (min_le_left _ _)
  have hk5 : ‖k‖ ≤ r₅ := hk.trans (min_le_right _ _)
  have hpack := integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 hp1.le hβp
    (by positivity : 0 < 4 * α₀) hγ k k
  refine ⟨hpack.1.const_mul _, ?_⟩
  have hcs := hpack.2 hs₁ hβps₁
  have hk_rpow := hCu_bd k
  have hdk := (hdec k hk5).2
  have hexp_simpl : 2 * (p * s₁ / s₁) = 2 * p := by
    congr 1; exact mul_div_cancel_right₀ _ (by dsimp only [p, s₁]; linarith)
  rw [hexp_simpl] at hdk
  have hk_gp : ‖k‖ ^ (γ * p) ≤ ‖k‖ ^ p :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg k) hk1 (by positivity) (by nlinarith)
  have hk_2p1 : ‖k‖ ^ (2 * p) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hk1 (by positivity)
  have hRHS_nn : 0 ≤ (∫ x : R4, ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) /
      ‖x‖ ^ β) ^ (p * s₁)) ^ (1 / s₁) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (div_nonneg
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (Real.rpow_nonneg (norm_nonneg _) _)) _) _
  rw [integral_const_mul]
  calc (16 * b₂ * 2 ^ (γ - 1)) ^ p * ∫ x : R4,
          (|(toH2 k).toL2CLM x| ^ γ *
            ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p
      ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ p *
          ((Cu ^ (1 / s₁') * ‖k‖ ^ (γ * p)) * (K_dec * ‖k‖ ^ (2 * p))) :=
        mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hk_rpow hdk hRHS_nn (by positivity)))
          (by positivity)
    _ ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ p * ((Cu ^ (1 / s₁') * ‖k‖ ^ p) * (K_dec * 1)) := by gcongr
    _ = ((16 * b₂ * 2 ^ (γ - 1)) ^ p * (Cu ^ (1 / s₁') * K_dec)) * ‖k‖ ^ p := by ring

private def nonlinDiffD0 {a b : R4 → ℝ} (u₀ : EnergySpace a b)
    (b₁ b₂ γ α₀ β : ℝ) (x : R4) : ℝ :=
  4 ^ subcritExp β *
    ((2 * b₁) ^ subcritExp β * (|(toH2 u₀).toL2CLM x| / ‖x‖ ^ β) ^ subcritExp β +
      (b₂ * (1 + 2 ^ γ)) ^ subcritExp β *
        (|(toH2 u₀).toL2CLM x| ^ γ *
          ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β)

private lemma nonlinDiffD0_nonneg {a b : R4 → ℝ} (u₀ : EnergySpace a b)
    {b₁ b₂ γ α₀ β : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα₀ : 0 ≤ α₀) (x : R4) :
    0 ≤ nonlinDiffD0 u₀ b₁ b₂ γ α₀ β x := by
  dsimp only [nonlinDiffD0]
  refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) _))
    (mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _))) _)))

private lemma nonlinDiffD0_integrable {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (u₀ : EnergySpace a b) {b₁ b₂ γ α₀ β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hα₀ : 0 < α₀) (hγ : 1 ≤ γ) :
    Integrable (nonlinDiffD0 u₀ b₁ b₂ γ α₀ β) volume := by
  have hp1 : 1 < subcritExp β := subcritExp_one_lt hβ4
  have hβp : β * subcritExp β < 4 := mul_subcritExp_lt_four hβ0 hβ4
  obtain ⟨_, _, hCb_bd⟩ := exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hp1.le hβp
  have hi1 := (hCb_bd u₀).1.const_mul ((2 * b₁) ^ subcritExp β)
  have hi2 := (integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 hp1.le hβp
    (by positivity : 0 < 2 * α₀) hγ u₀ u₀).1.const_mul ((b₂ * (1 + 2 ^ γ)) ^ subcritExp β)
  exact (hi1.add hi2).const_mul (4 ^ subcritExp β)

private def nonlinDiffD1 {a b : R4 → ℝ} (u₀ k : EnergySpace a b)
    (b₁ b₂ γ α₀ β : ℝ) (x : R4) : ℝ :=
  (8 * b₁) ^ subcritExp β * (|(toH2 k).toL2CLM x| / ‖x‖ ^ β) ^ subcritExp β +
  (8 * b₂ * 2 ^ γ) ^ subcritExp β * (|(toH2 u₀).toL2CLM x| ^ γ *
    ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β +
  (8 * b₂ * 2 ^ γ) ^ subcritExp β * ((|(toH2 u₀).toL2CLM x| ^ γ *
      ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
    (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ subcritExp β +
  (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β * (|(toH2 k).toL2CLM x| ^ γ *
    ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β +
  (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β * (|(toH2 k).toL2CLM x| ^ γ *
    ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β

private lemma nonlinDiffD1_nonneg {a b : R4 → ℝ} (u₀ k : EnergySpace a b)
    {b₁ b₂ γ α₀ β : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hα₀ : 0 ≤ α₀) (x : R4) :
    0 ≤ nonlinDiffD1 u₀ k b₁ b₂ γ α₀ β x := by
  dsimp only [nonlinDiffD1]
  have ha1 : 0 ≤ (8 * b₁) ^ subcritExp β *
      (|(toH2 k).toL2CLM x| / ‖x‖ ^ β) ^ subcritExp β := by positivity
  have ha2 : 0 ≤ (8 * b₂ * 2 ^ γ) ^ subcritExp β * (|(toH2 u₀).toL2CLM x| ^ γ *
      ((Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _))) _)
  have ha3 : 0 ≤ (8 * b₂ * 2 ^ γ) ^ subcritExp β * ((|(toH2 u₀).toL2CLM x| ^ γ *
        ((Real.exp (2 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) *
      (Real.exp (2 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1)) ^ subcritExp β :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (div_nonneg (sub_nonneg.2
        (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) _)))
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))) _)
  have ha4 : 0 ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β * (|(toH2 k).toL2CLM x| ^ γ *
      ((Real.exp (4 * α₀ * ((toH2 u₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _))) _)
  have ha5 : 0 ≤ (16 * b₂ * 2 ^ (γ - 1)) ^ subcritExp β * (|(toH2 k).toL2CLM x| ^ γ *
      ((Real.exp (4 * α₀ * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ subcritExp β :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) _))) _)
  linarith

private theorem nonlin_diff_rpow_global_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (u₀ : EnergySpace a b) :
    ∃ (D₀ : R4 → ℝ) (r₀ K : ℝ), 0 < r₀ ∧ 0 ≤ K ∧ Integrable D₀ volume ∧ (∀ x : R4, 0 ≤ D₀ x) ∧
      ∀ (k : EnergySpace a b) (g : R4 → ℝ), ‖k‖ ≤ r₀ → AEStronglyMeasurable g volume →
        (∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 k).toL2CLM x| ∧
          g x = f x s - f x ((toH2 u₀).toL2CLM x)) →
        Integrable (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume ∧
        ∃ D₁ : R4 → ℝ, Integrable D₁ volume ∧ (∀ x : R4, 0 ≤ D₁ x) ∧
          (∀ᵐ x ∂volume, |g x / ‖x‖ ^ β| ^ subcritExp β ≤ D₀ x + D₁ x) ∧
          ∫ x : R4, D₁ x ≤ K * ‖k‖ ^ subcritExp β := by
  obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
  have hα₀ := h1.alpha_pos
  have hp1 : 1 < subcritExp β := subcritExp_one_lt hβ4
  obtain ⟨K₁, hK₁, hT1⟩ := nonlin_diff_T1_bound hab hβ0 hβ4 hb₁
  obtain ⟨r₂, K₂, hr₂, hK₂, hT2⟩ := nonlin_diff_T2_bound hab hβ0 hβ4 hα₀ hb₂ hγ u₀
  obtain ⟨r₃, K₃, hr₃, hK₃, hT3⟩ := nonlin_diff_T3_bound hab hβ0 hβ4 hα₀ hb₂ hγ u₀
  obtain ⟨K₄, hK₄, hT4⟩ := nonlin_diff_T4_bound hab hβ0 hβ4 hα₀ hb₂ hγ u₀
  obtain ⟨r₅, K₅, hr₅, hK₅, hT5⟩ := nonlin_diff_T5_bound hab hβ0 hβ4 hα₀ hb₂ hγ
  refine ⟨nonlinDiffD0 u₀ b₁ b₂ γ α₀ β, min 1 (min r₂ (min r₃ r₅)), K₁ + K₂ + K₃ + K₄ + K₅,
    lt_min zero_lt_one (lt_min hr₂ (lt_min hr₃ hr₅)), by positivity,
    nonlinDiffD0_integrable hab u₀ hβ0 hβ4 hα₀ hγ,
    nonlinDiffD0_nonneg u₀ hb₁.le hb₂.le hα₀.le,
    fun k g hk hg_meas hg_spec ↦ ?_⟩
  obtain ⟨hI1, hB1⟩ := hT1 k
  obtain ⟨hI2, hB2⟩ := hT2 k (hk.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hI3, hB3⟩ := hT3 k (hk.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))))
  obtain ⟨hI4, hB4⟩ := hT4 k (hk.trans (min_le_left _ _))
  obtain ⟨hI5, hB5⟩ := hT5 k (hk.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _))))
  have hD₁_int : Integrable (nonlinDiffD1 u₀ k b₁ b₂ γ α₀ β) volume :=
    (((hI1.add hI2).add hI3).add hI4).add hI5
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  have hdom_ae : ∀ᵐ x ∂volume, |g x / ‖x‖ ^ β| ^ subcritExp β ≤
      nonlinDiffD0 u₀ b₁ b₂ γ α₀ β x + nonlinDiffD1 u₀ k b₁ b₂ γ α₀ β x := by
    filter_upwards [hg_spec, hne0] with x ⟨s, hsk, hgx⟩ hx0
    exact nonlin_diff_pointwise_rpow_dom hb₁ hb₂ hγ hα₀ hp1
      (Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) β) hsk hgx
      (hbd x ((toH2 u₀).toL2CLM x)) (hbd x s)
  have hg_meas_div : AEStronglyMeasurable
      (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_div_norm_rpow hg_meas β))
  have hg_int : Integrable (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume := by
    refine ((nonlinDiffD0_integrable (b₁ := b₁) (b₂ := b₂) hab u₀ hβ0 hβ4 hα₀ hγ).add
      hD₁_int).mono' hg_meas_div ?_
    filter_upwards [hdom_ae] with x hdx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hdx
  refine ⟨hg_int, nonlinDiffD1 u₀ k b₁ b₂ γ α₀ β, hD₁_int,
    nonlinDiffD1_nonneg u₀ k hb₁.le hb₂.le hα₀.le, hdom_ae, ?_⟩
  have hadd4 := integral_add (((hI1.add hI2).add hI3).add hI4) hI5
  have hadd3 := integral_add ((hI1.add hI2).add hI3) hI4
  have hadd2 := integral_add (hI1.add hI2) hI3
  have hadd1 := integral_add hI1 hI2
  dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3 hadd4
  dsimp only [nonlinDiffD1]
  linarith

private lemma setIntegral_gt_k_bound {a b : R4 → ℝ}
    {D₀ : R4 → ℝ} (hD₀_int : Integrable D₀ volume) (hD₀_nn : ∀ x : R4, 0 ≤ D₀ x)
    (N_t : ℕ) {η C_L2 η_p δ₂ : ℝ} (hη : 0 < η) (hC_L2 : 0 < C_L2)
    (hL2_bd : ∀ k : EnergySpace a b,
      ∫ x : R4, |(toH2 k).toL2CLM x| ^ (2 : ℝ) ≤ C_L2 * ‖k‖ ^ (2 : ℝ))
    (hL2_int : ∀ k : EnergySpace a b,
      Integrable (fun x : R4 ↦ |(toH2 k).toL2CLM x| ^ (2 : ℝ)) volume)
    (hNt_bd : ∫ x : R4, (D₀ x - min (D₀ x) (N_t : ℝ)) ≤ η_p / 24)
    (hδ₂_sq : δ₂ ^ 2 = (η_p / 24) * η ^ 2 / (((N_t : ℝ) + 1) * C_L2))
    {k : EnergySpace a b} (hk : ‖k‖ ≤ δ₂) :
    ∫ x in {x : R4 | η < |(toH2 k).toL2CLM x|}, D₀ x ≤ η_p / 12 := by
  let S₃ : Set R4 := {x : R4 | η < |(toH2 k).toL2CLM x|}
  have hk_meas : Measurable (fun x : R4 ↦ (toH2 k).toL2CLM x) :=
    (Lp.stronglyMeasurable (toH2 k).toL2CLM).measurable
  have hS₃_m : MeasurableSet S₃ :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hk_meas)
  have hmin_int : Integrable (fun x : R4 ↦ min (D₀ x) (N_t : ℝ)) volume := by
    refine hD₀_int.mono' (hD₀_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (hD₀_nn x) (Nat.cast_nonneg N_t))]
    exact min_le_left _ _
  have hsub_int : Integrable (fun x : R4 ↦ D₀ x - min (D₀ x) (N_t : ℝ)) volume :=
    hD₀_int.sub hmin_int
  have hk2_int : Integrable (fun x : R4 ↦
      (((N_t : ℝ) + 1) / η ^ 2) * |(toH2 k).toL2CLM x| ^ (2 : ℝ)) volume :=
    (hL2_int k).const_mul _
  have hind_sub : ∀ x : R4, S₃.indicator (fun y ↦ D₀ y - min (D₀ y) (N_t : ℝ)) x ≤
      D₀ x - min (D₀ x) (N_t : ℝ) := fun x ↦ by
    by_cases hx : x ∈ S₃ <;> simp [hx, sub_nonneg.2 (min_le_left _ _)]
  have hind_min : ∀ x : R4, S₃.indicator (fun y ↦ min (D₀ y) (N_t : ℝ)) x ≤
      (((N_t : ℝ) + 1) / η ^ 2) * |(toH2 k).toL2CLM x| ^ (2 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ S₃
    · rw [indicator_of_mem hx]
      have hlt : η < |(toH2 k).toL2CLM x| := hx
      have hsq : η ^ 2 ≤ |(toH2 k).toL2CLM x| ^ (2 : ℝ) := by
        simpa only [Real.rpow_two] using pow_le_pow_left₀ hη.le hlt.le 2
      have h1_le : 1 ≤ |(toH2 k).toL2CLM x| ^ (2 : ℝ) / η ^ 2 :=
        (one_le_div (sq_pos_of_pos hη)).2 hsq
      calc min (D₀ x) (N_t : ℝ) ≤ (N_t : ℝ) + 1 := (min_le_right _ _).trans (by linarith)
        _ ≤ ((N_t : ℝ) + 1) * (|(toH2 k).toL2CLM x| ^ (2 : ℝ) / η ^ 2) :=
            le_mul_of_one_le_right (by positivity) h1_le
        _ = (((N_t : ℝ) + 1) / η ^ 2) * |(toH2 k).toL2CLM x| ^ (2 : ℝ) := by ring
    · rw [indicator_of_notMem hx]; positivity
  have heq_ind : ∫ x in S₃, D₀ x =
      ∫ x : R4, (S₃.indicator (fun y ↦ D₀ y - min (D₀ y) (N_t : ℝ)) x +
        S₃.indicator (fun y ↦ min (D₀ y) (N_t : ℝ)) x) := by
    rw [← integral_indicator hS₃_m]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S₃ <;> simp [hx]
  have hbd_k2 : (((N_t : ℝ) + 1) / η ^ 2) * ∫ x : R4, |(toH2 k).toL2CLM x| ^ (2 : ℝ) ≤
      η_p / 24 := by
    have hsq : ‖k‖ ^ (2 : ℝ) ≤ δ₂ ^ 2 := by
      simpa only [Real.rpow_two] using pow_le_pow_left₀ (norm_nonneg _) hk 2
    calc (((N_t : ℝ) + 1) / η ^ 2) * ∫ x : R4, |(toH2 k).toL2CLM x| ^ (2 : ℝ)
        ≤ (((N_t : ℝ) + 1) / η ^ 2) * (C_L2 * ‖k‖ ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hL2_bd k) (by positivity)
      _ ≤ (((N_t : ℝ) + 1) / η ^ 2) * (C_L2 * δ₂ ^ 2) := by gcongr
      _ = η_p / 24 := by rw [hδ₂_sq]; field_simp
  calc ∫ x in S₃, D₀ x
      = (∫ x : R4, S₃.indicator (fun y ↦ D₀ y - min (D₀ y) (N_t : ℝ)) x) +
          (∫ x : R4, S₃.indicator (fun y ↦ min (D₀ y) (N_t : ℝ)) x) := by
        rw [heq_ind, integral_add (hsub_int.indicator hS₃_m) (hmin_int.indicator hS₃_m)]
    _ ≤ (∫ x : R4, (D₀ x - min (D₀ x) (N_t : ℝ))) +
          (∫ x : R4, (((N_t : ℝ) + 1) / η ^ 2) * |(toH2 k).toL2CLM x| ^ (2 : ℝ)) :=
        add_le_add (integral_mono (hsub_int.indicator hS₃_m) hsub_int hind_sub)
          (integral_mono (hmin_int.indicator hS₃_m) hk2_int hind_min)
    _ = (∫ x : R4, (D₀ x - min (D₀ x) (N_t : ℝ))) +
          (((N_t : ℝ) + 1) / η ^ 2) * ∫ x : R4, |(toH2 k).toL2CLM x| ^ (2 : ℝ) := by
        rw [integral_const_mul]
    _ ≤ η_p / 24 + η_p / 24 := add_le_add hNt_bd hbd_k2
    _ = η_p / 12 := by ring

private lemma setIntegral_G_compl_D₀_bound {D₀ : R4 → ℝ} (hD₀_int : Integrable D₀ volume)
    (hD₀_nn : ∀ x : R4, 0 ≤ D₀ x) {S₁ S₂ S₃ G : Set R4}
    (hS₁_m : MeasurableSet S₁) (hS₂_m : MeasurableSet S₂) (hS₃_m : MeasurableSet S₃)
    (hG_m : MeasurableSet G) (hGc_eq : Gᶜ = S₁ ∪ S₂ ∪ S₃) {c : ℝ}
    (h1 : ∫ x in S₁, D₀ x ≤ c) (h2 : ∫ x in S₂, D₀ x ≤ c) (h3 : ∫ x in S₃, D₀ x ≤ c) :
    ∫ x in Gᶜ, D₀ x ≤ 3 * c := by
  have hind_gc : ∀ x : R4, Gᶜ.indicator D₀ x ≤
      S₁.indicator D₀ x + S₂.indicator D₀ x + S₃.indicator D₀ x := fun x ↦ by
    by_cases hx : x ∈ Gᶜ
    · rw [indicator_of_mem hx]
      rw [hGc_eq] at hx
      rcases hx with (hx1 | hx2) | hx3
      · have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₂)
        have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₃)
        rw [indicator_of_mem hx1]; linarith
      · have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₁)
        have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₃)
        rw [indicator_of_mem hx2]; linarith
      · have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₁)
        have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₂)
        rw [indicator_of_mem hx3]; linarith
    · rw [indicator_of_notMem hx]
      have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₁)
      have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₂)
      have := indicator_nonneg (fun y _ ↦ hD₀_nn y) x (s := S₃)
      linarith
  have h12_int : Integrable (fun x : R4 ↦ S₁.indicator D₀ x + S₂.indicator D₀ x) volume :=
    (hD₀_int.indicator hS₁_m).add (hD₀_int.indicator hS₂_m)
  have h123_int : Integrable
      (fun x : R4 ↦ S₁.indicator D₀ x + S₂.indicator D₀ x + S₃.indicator D₀ x) volume :=
    h12_int.add (hD₀_int.indicator hS₃_m)
  rw [← integral_indicator hG_m.compl]
  calc ∫ x : R4, Gᶜ.indicator D₀ x
      ≤ ∫ x : R4, (S₁.indicator D₀ x + S₂.indicator D₀ x + S₃.indicator D₀ x) :=
        integral_mono (hD₀_int.indicator hG_m.compl) h123_int hind_gc
    _ = (∫ x : R4, (S₁.indicator D₀ x + S₂.indicator D₀ x)) +
          ∫ x : R4, S₃.indicator D₀ x :=
        integral_add h12_int (hD₀_int.indicator hS₃_m)
    _ = (∫ x in S₁, D₀ x) + (∫ x in S₂, D₀ x) + (∫ x in S₃, D₀ x) := by
        rw [integral_add (hD₀_int.indicator hS₁_m) (hD₀_int.indicator hS₂_m),
          integral_indicator hS₁_m, integral_indicator hS₂_m, integral_indicator hS₃_m]
    _ ≤ 3 * c := by linarith

private lemma setIntegral_G_rpow_bound {a b : R4 → ℝ}
    {f : R4 → ℝ → ℝ} {β R M η η₁ σ η_p : ℝ} (hβ4 : β < 4) (hβp : β * subcritExp β < 4)
    (hσ_pos : 0 < σ) (hη₁ : 0 < η₁) (hη_le1 : η ≤ 1) (hη_le2 : η ≤ η₁ / 2)
    (u₀ k : EnergySpace a b) {g : R4 → ℝ}
    (hg_lp : Integrable (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume)
    (hg_spec : ∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 k).toL2CLM x| ∧
      g x = f x s - f x ((toH2 u₀).toL2CLM x))
    (huc : ∀ x₁ : R4 × ℝ, x₁ ∈ Metric.closedBall 0 R ×ˢ Icc (-(M + 1)) (M + 1) →
      ∀ x₂ : R4 × ℝ, x₂ ∈ Metric.closedBall 0 R ×ˢ Icc (-(M + 1)) (M + 1) →
      dist x₁ x₂ < η₁ → dist (f x₁.1 x₁.2) (f x₂.1 x₂.2) < σ)
    (hσ_pow : σ ^ subcritExp β =
      (η_p / 2) / ((∫ x in Metric.ball (0 : R4) (R + 1), ‖x‖ ^ (-(β * subcritExp β))) + 1))
    (hη_p : 0 < η_p) :
    ∫ x in {x : R4 | ‖x‖ ≤ R ∧ |(toH2 u₀).toL2CLM x| ≤ M ∧ |(toH2 k).toL2CLM x| ≤ η},
      |g x / ‖x‖ ^ β| ^ subcritExp β ≤ η_p / 2 := by
  let p : ℝ := subcritExp β
  have hp1 : 1 < p := by dsimp only [p]; exact subcritExp_one_lt hβ4
  let G : Set R4 := {x : R4 | ‖x‖ ≤ R ∧ |(toH2 u₀).toL2CLM x| ≤ M ∧ |(toH2 k).toL2CLM x| ≤ η}
  have hu₀_m : Measurable (fun x : R4 ↦ (toH2 u₀).toL2CLM x) :=
    (Lp.stronglyMeasurable (toH2 u₀).toL2CLM).measurable
  have hk_m : Measurable (fun x : R4 ↦ (toH2 k).toL2CLM x) :=
    (Lp.stronglyMeasurable (toH2 k).toL2CLM).measurable
  have hG_m : MeasurableSet G :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp hu₀_m) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hk_m) measurable_const))
  have hrad_int : IntegrableOn (fun x : R4 ↦ ‖x‖ ^ (-(β * p))) (Metric.ball (0 : R4) (R + 1))
      volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  let Ib : ℝ := ∫ x in Metric.ball (0 : R4) (R + 1), ‖x‖ ^ (-(β * p))
  have hIb_nn : 0 ≤ Ib := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hG_sub : G ⊆ Metric.ball (0 : R4) (R + 1) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hx.1 (by linarith)
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  have hG_ae : ∀ᵐ x ∂volume.restrict G, |g x / ‖x‖ ^ β| ^ p ≤ σ ^ p * ‖x‖ ^ (-(β * p)) := by
    filter_upwards [ae_restrict_mem hG_m, ae_restrict_of_ae hg_spec,
      ae_restrict_of_ae hne0] with x hxG ⟨s, hsk, hgx⟩ hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hxb_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos hx_pos β
    have hx_mem : x ∈ Metric.closedBall (0 : R4) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hxG.1
    have hu₀_mem : (toH2 u₀).toL2CLM x ∈ Icc (-(M + 1)) (M + 1) := by
      have h1 := abs_le.1 hxG.2.1; exact ⟨by linarith, by linarith⟩
    have hs_mem : s ∈ Icc (-(M + 1)) (M + 1) := by
      have h4 := abs_le.1 hxG.2.1
      have h5 := abs_le.1 (hsk.trans (hxG.2.2.trans hη_le1))
      exact ⟨by linarith, by linarith⟩
    have hdist : dist (x, s) (x, (toH2 u₀).toL2CLM x) < η₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have h1 : |s - (toH2 u₀).toL2CLM x| ≤ η₁ / 2 := hsk.trans (hxG.2.2.trans hη_le2)
      linarith
    have hfg_lt : |g x| < σ := by
      rw [hgx]; simpa only [Real.dist_eq] using
        huc (x, s) ⟨hx_mem, hs_mem⟩ (x, (toH2 u₀).toL2CLM x) ⟨hx_mem, hu₀_mem⟩ hdist
    have hdiv_le : |g x / ‖x‖ ^ β| ≤ σ * ‖x‖ ^ (-β) := by
      rw [abs_div, abs_of_pos hxb_pos, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfg_lt.le (inv_nonneg.2 hxb_pos.le)
    calc |g x / ‖x‖ ^ β| ^ p
        ≤ (σ * ‖x‖ ^ (-β)) ^ p := Real.rpow_le_rpow (abs_nonneg _) hdiv_le (by linarith)
      _ = σ ^ p * ‖x‖ ^ (-(β * p)) := by
          rw [Real.mul_rpow hσ_pos.le (Real.rpow_nonneg hx_pos.le _),
            ← Real.rpow_mul hx_pos.le, neg_mul]
  calc ∫ x in G, |g x / ‖x‖ ^ β| ^ p
      ≤ ∫ x in G, σ ^ p * ‖x‖ ^ (-(β * p)) :=
        integral_mono_ae hg_lp.integrableOn ((hrad_int.mono_set hG_sub).const_mul _) hG_ae
    _ ≤ ∫ x in Metric.ball (0 : R4) (R + 1), σ ^ p * ‖x‖ ^ (-(β * p)) :=
        setIntegral_mono_set (hrad_int.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
          (Eventually.of_forall hG_sub)
    _ = σ ^ p * Ib := integral_const_mul _ _
    _ ≤ σ ^ p * (Ib + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = η_p / 2 := by dsimp only [Ib, p] at hσ_pow ⊢; rw [hσ_pow]; field_simp

private theorem exists_nonlin_diff_lp_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) {η_p : ℝ} (hη_p : 0 < η_p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : EnergySpace a b) (g : R4 → ℝ), ‖k‖ ≤ δ →
      AEStronglyMeasurable g volume →
      (∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 k).toL2CLM x| ∧
        g x = f x s - f x ((toH2 u₀).toL2CLM x)) →
      Integrable (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume ∧
      ∫ x : R4, |g x / ‖x‖ ^ β| ^ subcritExp β ≤ η_p := by
  let p : ℝ := subcritExp β
  have hp1 : 1 < p := subcritExp_one_lt hβ4
  have hβp : β * p < 4 := mul_subcritExp_lt_four hβ0 hβ4
  obtain ⟨D₀, r₀, K, hr₀, hK_nn, hD₀_int, hD₀_nn, hdom⟩ :=
    nonlin_diff_rpow_global_bound hab h1 hβ0 hβ4 u₀
  have hu₀_meas : Measurable (fun x : R4 ↦ (toH2 u₀).toL2CLM x) :=
    (Lp.stronglyMeasurable (toH2 u₀).toL2CLM).measurable
  obtain ⟨N_R, hN_R⟩ := (Metric.tendsto_nhds.1
    (tendsto_setIntegral_compl_closedBall_zero hD₀_int) (η_p / 12) (by positivity)).exists
  let R : ℝ := (N_R : ℝ) + 1
  have hR_bd : ∫ x in (Metric.closedBall (0 : R4) R)ᶜ, D₀ x ≤ η_p / 12 := by
    have h1 : ∫ x in (Metric.closedBall (0 : R4) N_R)ᶜ, D₀ x < η_p / 12 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_closedBall.compl fun _ _ ↦ hD₀_nn _)] using hN_R
    have hsub : (Metric.closedBall (0 : R4) R)ᶜ ⊆ (Metric.closedBall (0 : R4) N_R)ᶜ :=
      compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith))
    exact (setIntegral_mono_set hD₀_int.integrableOn
      (.of_forall fun x ↦ hD₀_nn x) (Eventually.of_forall hsub)).trans h1.le
  obtain ⟨N_M, hN_M⟩ := (Metric.tendsto_nhds.1
    (tendsto_setIntegral_abs_gt_zero hD₀_int hu₀_meas) (η_p / 12) (by positivity)).exists
  let M : ℝ := (N_M : ℝ) + 1
  have hM_bd : ∫ x in {x : R4 | M < |(toH2 u₀).toL2CLM x|}, D₀ x ≤ η_p / 12 := by
    have h1 : ∫ x in {x : R4 | (N_M : ℝ) < |(toH2 u₀).toL2CLM x|}, D₀ x < η_p / 12 := by
      have hm_meas : MeasurableSet {x : R4 | (N_M : ℝ) < |(toH2 u₀).toL2CLM x|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hu₀_meas)
      simpa only [Real.dist_eq, sub_zero,
        abs_of_nonneg (setIntegral_nonneg hm_meas fun _ _ ↦ hD₀_nn _)] using hN_M
    have hsub : {x : R4 | M < |(toH2 u₀).toL2CLM x|} ⊆
        {x : R4 | (N_M : ℝ) < |(toH2 u₀).toL2CLM x|} := fun x hx ↦ by
      change (N_M : ℝ) + 1 < |(toH2 u₀).toL2CLM x| at hx
      change (N_M : ℝ) < |(toH2 u₀).toL2CLM x|; linarith
    exact (setIntegral_mono_set hD₀_int.integrableOn
      (.of_forall fun x ↦ hD₀_nn x) (Eventually.of_forall hsub)).trans h1.le
  obtain ⟨N_t, hN_t⟩ := (Metric.tendsto_nhds.1
    (tendsto_integral_sub_min_zero hD₀_int hD₀_nn) (η_p / 24) (by positivity)).exists
  have hNt_bd : ∫ x : R4, (D₀ x - min (D₀ x) (N_t : ℝ)) ≤ η_p / 24 := by
    have hnonneg : 0 ≤ ∫ x : R4, (D₀ x - min (D₀ x) (N_t : ℝ)) :=
      integral_nonneg fun x ↦ sub_nonneg.2 (min_le_left _ _)
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hN_t.le
  let Ib : ℝ := ∫ x in Metric.ball (0 : R4) (R + 1), ‖x‖ ^ (-(β * p))
  have hIb_nn : 0 ≤ Ib := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let σ : ℝ := ((η_p / 2) / (Ib + 1)) ^ (1 / p)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _
  have hK_uc : UniformContinuousOn (Function.uncurry f)
      (Metric.closedBall 0 R ×ˢ Icc (-(M + 1)) (M + 1)) :=
    ((isCompact_closedBall 0 R).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hf_cont.continuousOn
  obtain ⟨η₁, hη₁, huc_η⟩ := Metric.uniformContinuousOn_iff.1 hK_uc σ hσ_pos
  let η : ℝ := min 1 (η₁ / 2)
  have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hη₁)
  obtain ⟨C_L2, hC_L2, hL2_bd⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab
    (by norm_num : 1 ≤ (2 : ℝ))
  have hL2_int : ∀ k : EnergySpace a b,
      Integrable (fun x : R4 ↦ |(toH2 k).toL2CLM x| ^ (2 : ℝ)) volume := fun k ↦ by
    have hm := (energySpace_memLp_of_one_le hab (by norm_num : 1 ≤ (2 : ℝ)) k).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by norm_num)).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using hm
  let δ₁ : ℝ := ((η_p / 4) / (K + 1)) ^ (1 / p)
  let δ₂ : ℝ := Real.sqrt ((η_p / 24) * η ^ 2 / (((N_t : ℝ) + 1) * C_L2))
  refine ⟨min r₀ (min δ₁ δ₂), lt_min hr₀ (lt_min
      (Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _)
      (Real.sqrt_pos.2 (div_pos (by positivity) (by positivity)))),
    fun k g hk hg_meas hg_spec ↦ ?_⟩
  have hk_r₀ : ‖k‖ ≤ r₀ := hk.trans (min_le_left _ _)
  have hk_δ₁ : ‖k‖ ≤ δ₁ := hk.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk_δ₂ : ‖k‖ ≤ δ₂ := hk.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hg_lp, D₁, hD₁_int, hD₁_nn, hdom_ae, hD₁_bd⟩ := hdom k g hk_r₀ hg_meas hg_spec
  refine ⟨hg_lp, ?_⟩
  have hD₁_small : ∫ x : R4, D₁ x ≤ η_p / 4 := by
    have h1 : ‖k‖ ^ p ≤ δ₁ ^ p := Real.rpow_le_rpow (norm_nonneg _) hk_δ₁ (by linarith)
    have hδ₁_pow : δ₁ ^ p = (η_p / 4) / (K + 1) := by
      dsimp only [δ₁]
      rw [← Real.rpow_mul (by positivity : 0 ≤ (η_p / 4) / (K + 1))]
      have hp_ne : p ≠ 0 := by linarith
      rw [one_div_mul_cancel hp_ne, Real.rpow_one]
    calc ∫ x : R4, D₁ x ≤ K * ‖k‖ ^ p := hD₁_bd
      _ ≤ (K + 1) * δ₁ ^ p := mul_le_mul (by linarith) h1 (Real.rpow_nonneg (norm_nonneg _) _)
          (by positivity)
      _ = η_p / 4 := by rw [hδ₁_pow]; field_simp
  have hk_meas : Measurable (fun x : R4 ↦ (toH2 k).toL2CLM x) :=
    (Lp.stronglyMeasurable (toH2 k).toL2CLM).measurable
  let S₁ : Set R4 := (Metric.closedBall (0 : R4) R)ᶜ
  let S₂ : Set R4 := {x : R4 | M < |(toH2 u₀).toL2CLM x|}
  let S₃ : Set R4 := {x : R4 | η < |(toH2 k).toL2CLM x|}
  let G : Set R4 := {x : R4 | ‖x‖ ≤ R ∧ |(toH2 u₀).toL2CLM x| ≤ M ∧ |(toH2 k).toL2CLM x| ≤ η}
  have hS₁_m : MeasurableSet S₁ := measurableSet_closedBall.compl
  have hS₂_m : MeasurableSet S₂ :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hu₀_meas)
  have hS₃_m : MeasurableSet S₃ :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hk_meas)
  have hG_m : MeasurableSet G :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp hu₀_meas) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hk_meas) measurable_const))
  have hGc_eq : Gᶜ = S₁ ∪ S₂ ∪ S₃ := by
    ext x
    simp only [G, S₁, S₂, S₃, mem_compl_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, mem_union, not_and_or, not_le]
    tauto
  have hδ₂_sq : δ₂ ^ 2 = (η_p / 24) * η ^ 2 / (((N_t : ℝ) + 1) * C_L2) := by
    dsimp only [δ₂]; exact Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
  have hS₃_bd : ∫ x in S₃, D₀ x ≤ η_p / 12 :=
    setIntegral_gt_k_bound hD₀_int hD₀_nn N_t hη_pos hC_L2 hL2_bd hL2_int hNt_bd hδ₂_sq hk_δ₂
  have hGc_D₀ : ∫ x in Gᶜ, D₀ x ≤ η_p / 4 := by
    have h := setIntegral_G_compl_D₀_bound hD₀_int hD₀_nn hS₁_m hS₂_m hS₃_m hG_m hGc_eq
      hR_bd hM_bd hS₃_bd
    linarith
  have hGc_bd : ∫ x in Gᶜ, |g x / ‖x‖ ^ β| ^ p ≤ η_p / 2 := by
    calc ∫ x in Gᶜ, |g x / ‖x‖ ^ β| ^ p
        ≤ ∫ x in Gᶜ, (D₀ x + D₁ x) :=
          integral_mono_ae hg_lp.integrableOn (hD₀_int.add hD₁_int).integrableOn
            (ae_restrict_of_ae hdom_ae)
      _ = (∫ x in Gᶜ, D₀ x) + (∫ x in Gᶜ, D₁ x) :=
          integral_add hD₀_int.integrableOn hD₁_int.integrableOn
      _ ≤ η_p / 4 + ∫ x : R4, D₁ x :=
          add_le_add hGc_D₀ (setIntegral_le_integral hD₁_int (.of_forall hD₁_nn))
      _ ≤ η_p / 4 + η_p / 4 := add_le_add le_rfl hD₁_small
      _ = η_p / 2 := by ring
  have hσ_pow : σ ^ p = (η_p / 2) / (Ib + 1) := by
    dsimp only [σ]
    rw [← Real.rpow_mul (by positivity : 0 ≤ (η_p / 2) / (Ib + 1))]
    have hp_ne : p ≠ 0 := by linarith
    rw [one_div_mul_cancel hp_ne, Real.rpow_one]
  have hG_bd : ∫ x in G, |g x / ‖x‖ ^ β| ^ p ≤ η_p / 2 :=
    setIntegral_G_rpow_bound hβ4 hβp hσ_pos hη₁ (min_le_left _ _) (min_le_right _ _)
      u₀ k hg_lp hg_spec huc_η hσ_pow hη_p
  rw [← integral_add_compl hG_m hg_lp]
  linarith

/-- Uniform integral perturbation bound controlling both the nonlinear Fréchet remainder of
`nonlinPotentialTerm` and continuity of `nonlinPotentialDerivCLM`. -/
theorem exists_nonlin_diff_integral_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : EnergySpace a b) (g : R4 → ℝ), ‖k‖ ≤ δ →
      AEStronglyMeasurable g volume →
      (∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 k).toL2CLM x| ∧
        g x = f x s - f x ((toH2 u₀).toL2CLM x)) →
      ∀ v : EnergySpace a b,
        Integrable (fun x : R4 ↦ g x / ‖x‖ ^ β * (toH2 v).toL2CLM x) volume ∧
        |∫ x : R4, g x / ‖x‖ ^ β * (toH2 v).toL2CLM x| ≤ ε * ‖v‖ := by
  let p : ℝ := subcritExp β
  let q : ℝ := p / (p - 1)
  have hp1 : 1 < p := subcritExp_one_lt hβ4
  have hp2 : p ≤ 3 / 2 := subcritExp_le_three_halves hβ0
  have hconj : p.HolderConjugate q := holderConjugate_of_one_lt hp1
  have hq2 : 2 ≤ q := by rw [le_div_iff₀ (sub_pos.2 hp1)]; linarith
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨C_v, hC_v, hv_bd⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab hq1
  let Ch : ℝ := C_v ^ (1 / q) + 1
  have hCh : 0 < Ch := by positivity
  let η_p : ℝ := (ε / Ch) ^ p
  have hη_p : 0 < η_p := Real.rpow_pos_of_pos (div_pos hε hCh) p
  obtain ⟨δ, hδ, hlp⟩ := exists_nonlin_diff_lp_bound hab hf_cont h1 hβ0 hβ4 u₀ hη_p
  refine ⟨δ, hδ, fun k g hk hg_meas hg_spec v ↦ ?_⟩
  obtain ⟨hg_lp, htot_lp⟩ := hlp k g hk hg_meas hg_spec
  have hf_meas : AEStronglyMeasurable (fun x : R4 ↦ g x / ‖x‖ ^ β) volume :=
    aestronglyMeasurable_div_norm_rpow hg_meas β
  have hv_meas : AEStronglyMeasurable (fun x : R4 ↦ (toH2 v).toL2CLM x) volume :=
    aestronglyMeasurable_toL2 v
  have hv_int : Integrable (fun x : R4 ↦ |(toH2 v).toL2CLM x| ^ q) volume := by
    have hm := (energySpace_memLp_of_one_le hab hq1 v).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hm
  obtain ⟨hmul_int, hmul_cs⟩ :=
    holder_mul_integrable_and_bound hconj hf_meas hv_meas hg_lp hv_int
  refine ⟨hmul_int, ?_⟩
  have hlp_bd : (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) ≤ ε / Ch := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      htot_lp (by positivity : 0 ≤ 1 / p)
    have hη_pow : η_p ^ (1 / p) = ε / Ch := by
      dsimp only [η_p]
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / Ch)]
      have hp_ne : p ≠ 0 := by linarith
      rw [mul_one_div_cancel hp_ne, Real.rpow_one]
    rwa [hη_pow] at h1
  have hv_norm_bd : (∫ x : R4, |(toH2 v).toL2CLM x| ^ q) ^ (1 / q) ≤ Ch * ‖v‖ := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      (hv_bd v) (by positivity : 0 ≤ 1 / q)
    rw [Real.mul_rpow hC_v.le (Real.rpow_nonneg (norm_nonneg v) q),
      ← Real.rpow_mul (norm_nonneg v)] at h1
    have hq_ne : q ≠ 0 := by linarith
    rw [mul_one_div_cancel hq_ne, Real.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Ch]; linarith) (norm_nonneg v))
  calc |∫ x : R4, g x / ‖x‖ ^ β * (toH2 v).toL2CLM x|
      ≤ ∫ x : R4, |g x / ‖x‖ ^ β * (toH2 v).toL2CLM x| := abs_integral_le_integral_abs
    _ ≤ (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) *
          (∫ x : R4, |(toH2 v).toL2CLM x| ^ q) ^ (1 / q) := hmul_cs
    _ ≤ (ε / Ch) * (Ch * ‖v‖) :=
        mul_le_mul hlp_bd hv_norm_bd (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) q) _) (by positivity)
    _ = ε * ‖v‖ := by field_simp

end Papers.arxiv_1105_1528

end
