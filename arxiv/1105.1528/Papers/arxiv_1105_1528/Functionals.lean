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

public import Mathlib.Analysis.Normed.Module.Dual
public import Papers.arxiv_1105_1528.SingularAdams

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Nonlinearity Hypotheses and Variational Functionals

Defines the primitive potential `F(x, s) = ∫₀ˢ f(x, t) dt`, the hypotheses `(H_1)`–`(H_5)` from
Section 1, the explicit model nonlinearity `f(x, s) = ψ(x) s (e^{α₀ s²} - 1)` satisfying
`(H_1)`–`(H_5)`, the energy functionals `J_ε` and `J`, and the weak-solution predicate
`IsWeakSolution`.

## Main declarations
- `potentialF`, `hasDerivAt_potentialF`, `continuous_uncurry_potentialF`: primitive potential `F`.
- `HypH1`, `HypH2`, `HypH3`, `HypH4`, `HypH5`: structural and growth assumptions `(H_1)`–`(H_5)`.
- `modelNonlinearity`, `potentialF_modelNonlinearity`, `hypH1_modelNonlinearity`–
  `hypH5_modelNonlinearity`: explicit example (eqs. (1.21)–(1.22)) verifying `(H_1)`–`(H_5)`.
- `nonlinPotentialTerm`, `energyFunctional`, `unperturbedFunctional`, `IsWeakSolution`,
  `isWeakSolution_iff_integral`: variational functionals and weak-solution characterization.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 229–259,
281–297, 336–356, and 538–546).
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

private theorem aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F] {f : R4 → F}
    (h : AEStronglyMeasurable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    AEStronglyMeasurable f volume := by rwa [volume_restrict_top_eq] at h

/-! ### Primitive potential `F(x, s) = ∫₀ˢ f(x, t) dt` -/

/-- Primitive potential `F(x, s) = ∫₀ˢ f(x, t) dt` (`dim4-2.tex`, lines 240 and 545). -/
def potentialF (f : R4 → ℝ → ℝ) (x : R4) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, f x t

/-- Defining formula for `potentialF`. -/
theorem potentialF_def (f : R4 → ℝ → ℝ) (x : R4) (s : ℝ) :
    potentialF f x s = ∫ t in (0 : ℝ)..s, f x t := by rfl

/-- At `s = 0`, `potentialF f x 0 = 0`. -/
@[simp] theorem potentialF_zero (f : R4 → ℝ → ℝ) (x : R4) : potentialF f x 0 = 0 := by
  simp [potentialF_def]

/-- `potentialF f x` has derivative `f x s` at every `s : ℝ` when `f` is jointly continuous. -/
theorem hasDerivAt_potentialF {f : R4 → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (x : R4) (s : ℝ) : HasDerivAt (potentialF f x) (f x s) s := by
  have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_hasDerivAt_right (hfx.intervalIntegrable 0 s)
    (hfx.stronglyMeasurableAtFilter _ _) hfx.continuousAt

/-- Joint continuity of `(x, s) ↦ F(x, s)` when `f` is jointly continuous on `ℝ⁴ × ℝ`. -/
theorem continuous_uncurry_potentialF {f : R4 → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (potentialF f)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, s₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let R : ℝ := |s₀| + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (R4 × ℝ) := Metric.closedBall x₀ 1 ×ˢ Icc (-R) R
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK_cpt.bddAbove_image hf.abs.continuousOn
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := by positivity
  have huc : UniformContinuousOn (Function.uncurry f) K :=
    hK_cpt.uniformContinuousOn_of_continuous hf.continuousOn
  have hε1 : 0 < ε / (2 * R) := by positivity
  obtain ⟨δ₁, hδ₁, huc_δ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * R)) hε1
  let δ : ℝ := min 1 (min δ₁ (ε / (2 * M)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨x, s⟩ hxs ↦ ?_⟩
  have hx_dist : dist x x₀ < δ := (le_max_left _ _).trans_lt hxs
  have hs_dist : dist s s₀ < δ := (le_max_right _ _).trans_lt hxs
  have hx_ball : x ∈ Metric.closedBall x₀ 1 := (hx_dist.trans_le (min_le_left _ _)).le
  have hs_le : |s| ≤ R := by
    have h1 : |s - s₀| < 1 := by simpa [Real.dist_eq] using hs_dist.trans_le (min_le_left _ _)
    have h2 : |s| - |s₀| ≤ |s - s₀| := abs_sub_abs_le_abs_sub s s₀
    dsimp only [R]; linarith
  have hs₀_le : |s₀| ≤ R := by dsimp only [R]; linarith
  have hfx_cont : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hfx₀_cont : Continuous (f x₀) := hf.comp (continuous_const.prodMk continuous_id)
  have hsplit : potentialF f x s - potentialF f x₀ s₀ =
      (∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)) + ∫ t in s₀..s, f x t := by
    simp only [potentialF_def]
    have hadd := (intervalIntegral.integral_add_adjacent_intervals
      (hfx_cont.intervalIntegrable (μ := volume) 0 s₀)
      (hfx_cont.intervalIntegrable (μ := volume) s₀ s)).symm
    have hsub := intervalIntegral.integral_sub
      (hfx_cont.intervalIntegrable (μ := volume) 0 s₀)
      (hfx₀_cont.intervalIntegrable (μ := volume) 0 s₀)
    linarith
  have hterm1 : |∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)| ≤ ε / 2 := by
    have hdiff_le : ∀ t ∈ Set.uIoc (0 : ℝ) s₀, |f x t - f x₀ t| ≤ ε / (2 * R) := fun t ht ↦ by
      have ht' : t ∈ uIcc (0 : ℝ) s₀ := Set.uIoc_subset_uIcc ht
      have ht_R : |t| ≤ R := by
        rcases le_total 0 s₀ with h | h
        · rw [uIcc_of_le h] at ht'
          rw [abs_of_nonneg ht'.1]
          exact ht'.2.trans (by dsimp only [R]; linarith [le_abs_self s₀])
        · rw [uIcc_of_ge h] at ht'
          rw [abs_le]; constructor <;> linarith [neg_abs_le s₀, ht'.1, ht'.2]
      have hp₁ : (x, t) ∈ K := ⟨hx_ball, abs_le.1 ht_R⟩
      have hp₀ : (x₀, t) ∈ K := ⟨Metric.mem_closedBall_self zero_le_one, abs_le.1 ht_R⟩
      have hlt : dist x x₀ < δ₁ := hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hdist_p : dist (x, t) (x₀, t) < δ₁ := by simp [Prod.dist_eq, hlt]
      exact (huc_δ (x, t) hp₁ (x₀, t) hp₀ hdist_p).le
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := s₀) (C := ε / (2 * R)) (f := fun t ↦ f x t - f x₀ t)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hdiff_le t ht)
    calc |∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)|
        = ‖∫ t in (0 : ℝ)..s₀, (f x t - f x₀ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ (ε / (2 * R)) * |s₀ - 0| := hbound
      _ ≤ (ε / (2 * R)) * R := by rw [sub_zero]; gcongr
      _ = ε / 2 := by field_simp
  have hterm2 : |∫ t in s₀..s, f x t| < ε / 2 := by
    have hfx_le : ∀ t ∈ Set.uIoc s₀ s, |f x t| ≤ M := fun t ht ↦ by
      have ht' : t ∈ uIcc s₀ s := Set.uIoc_subset_uIcc ht
      have ht_R : |t| ≤ R := by
        rcases le_total s₀ s with h | h
        · rw [uIcc_of_le h] at ht'
          rw [abs_le]; constructor <;> linarith [abs_le.1 hs₀_le, abs_le.1 hs_le, ht'.1, ht'.2]
        · rw [uIcc_of_ge h] at ht'
          rw [abs_le]; constructor <;> linarith [abs_le.1 hs₀_le, abs_le.1 hs_le, ht'.1, ht'.2]
      exact (hM₀ ⟨(x, t), ⟨hx_ball, abs_le.1 ht_R⟩, rfl⟩).trans (le_max_left _ _)
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s₀) (b := s) (C := M) (f := f x)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hfx_le t ht)
    have hss₀ : |s - s₀| < ε / (2 * M) := by
      simpa [Real.dist_eq] using hs_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc |∫ t in s₀..s, f x t|
        = ‖∫ t in s₀..s, f x t‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * |s - s₀| := hbound
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hss₀ hM_pos
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  change |potentialF f x s - potentialF f x₀ s₀| < ε
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### Hypotheses `(H_1)`–`(H_5)` (`dim4-2.tex`, lines 232–245, 290–295) -/

/-- Hypothesis `(H_1)` (`dim4-2.tex`, lines 232–236): critical-order exponential growth bound
`|f(x, s)| ≤ b₁ |s| + b₂ |s|^γ (e^{α₀ s²} - 1)` with `α₀, b₁, b₂ > 0` and `γ ≥ 1`. -/
structure HypH1 (f : R4 → ℝ → ℝ) (α₀ : ℝ) : Prop where
  /-- Critical exponential growth exponent `α₀ > 0`. -/
  alpha_pos : 0 < α₀
  /-- Uniform exponential growth coefficients `b₁, b₂ > 0` and `γ ≥ 1`. -/
  growth : ∃ b₁ b₂ γ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 1 ≤ γ ∧
    ∀ (x : R4) (s : ℝ), |f x s| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1)

/-- Characterization of `HypH1`. -/
theorem hypH1_iff (f : R4 → ℝ → ℝ) (α₀ : ℝ) :
    HypH1 f α₀ ↔ 0 < α₀ ∧ ∃ b₁ b₂ γ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ 1 ≤ γ ∧
      ∀ (x : R4) (s : ℝ), |f x s| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1) :=
  ⟨fun h ↦ ⟨h.alpha_pos, h.growth⟩, fun ⟨ha, hg⟩ ↦ ⟨ha, hg⟩⟩

/-- Under `(H_1)`, `f x 0 = 0` for every `x : R4`. -/
theorem HypH1.f_zero {f : R4 → ℝ → ℝ} {α₀ : ℝ} (h1 : HypH1 f α₀) (x : R4) : f x 0 = 0 := by
  obtain ⟨_, _, γ, _, _, hγ, hbd⟩ := h1.growth
  have h0 := hbd x 0
  have hγpos : 0 < γ := by linarith
  simp only [abs_zero, mul_zero, Real.zero_rpow hγpos.ne', ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Real.exp_zero, sub_self, add_zero] at h0
  exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))

/-- Primitive bound (eq. (3.2), `dim4-2.tex:555`): under `(H_1)`,
`|F(x, s)| ≤ C₁ s² + C₂ |s|^{γ+1} (e^{α₀ s²} - 1)`. -/
theorem HypH1.potential_bound {f : R4 → ℝ → ℝ} {α₀ : ℝ} (h1 : HypH1 f α₀) :
    ∃ C₁ C₂ γ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ γ ∧
      ∀ (x : R4) (s : ℝ),
        |potentialF f x s| ≤ C₁ * s ^ 2 + C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1) := by
  obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
  have hα₀ := h1.alpha_pos
  refine ⟨b₁, b₂, γ, hb₁, hb₂, hγ, fun x s ↦ ?_⟩
  have hrhs_le : ∀ t ∈ Set.uIoc (0 : ℝ) s,
      |f x t| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1) := fun t ht ↦ by
    have ht' : t ∈ uIcc (0 : ℝ) s := Set.uIoc_subset_uIcc ht
    have hts : |t| ≤ |s| := by
      rcases le_total 0 s with hs | hs
      · rw [uIcc_of_le hs] at ht'
        rw [abs_of_nonneg ht'.1, abs_of_nonneg hs]; exact ht'.2
      · rw [uIcc_of_ge hs] at ht'
        rw [abs_of_nonpos ht'.2, abs_of_nonpos hs]; exact neg_le_neg ht'.1
    have ht2 : t ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs t, ← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg t) hts 2
    calc |f x t| ≤ b₁ * |t| + b₂ * |t| ^ γ * (Real.exp (α₀ * t ^ 2) - 1) := hbd x t
      _ ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hts hb₁.le)
            (mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hts (by linarith))
                hb₂.le)
              (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht2 hα₀.le)) 1)
              (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity))
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := s) (C := b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1))
    (f := f x) (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hrhs_le t ht)
  rw [Real.norm_eq_abs, sub_zero, ← potentialF_def] at hnorm
  calc |potentialF f x s|
      ≤ (b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1)) * |s| := hnorm
    _ = b₁ * (|s| ^ 2) + b₂ * (|s| ^ γ * |s|) * (Real.exp (α₀ * s ^ 2) - 1) := by ring
    _ = b₁ * s ^ 2 + b₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1) := by
        rw [sq_abs]
        rcases eq_or_lt_of_le (abs_nonneg s) with hs0 | hspos
        · have hs' : |s| = 0 := hs0.symm
          rw [hs', Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul, mul_zero]
        · have hpow : |s| ^ γ * |s| = |s| ^ (γ + 1) := by
            conv_lhs => rhs; rw [← Real.rpow_one |s|]
            exact (Real.rpow_add hspos γ 1).symm
          rw [hpow]

/-- Hypothesis `(H_2)` (`dim4-2.tex`, lines 238–240): Ambrosetti–Rabinowitz superquadraticity
`0 < μ F(x, s) ≤ s f(x, s)` for some `μ > 2` and all `s ≠ 0`. -/
def HypH2 (f : R4 → ℝ → ℝ) : Prop :=
  ∃ μ : ℝ, 2 < μ ∧ ∀ (x : R4) (s : ℝ), s ≠ 0 →
    0 < μ * potentialF f x s ∧ μ * potentialF f x s ≤ s * f x s

/-- Defining characterization of `HypH2`. -/
theorem hypH2_def (f : R4 → ℝ → ℝ) :
    HypH2 f ↔ ∃ μ : ℝ, 2 < μ ∧ ∀ (x : R4) (s : ℝ), s ≠ 0 →
      0 < μ * potentialF f x s ∧ μ * potentialF f x s ≤ s * f x s := by rfl

/-- Strict positivity of `potentialF f x s` for `s ≠ 0` under `(H_2)`. -/
theorem HypH2.potential_pos {f : R4 → ℝ → ℝ} (h2 : HypH2 f) {x : R4} {s : ℝ} (hs : s ≠ 0) :
    0 < potentialF f x s := by
  obtain ⟨μ, hμ, hc⟩ := h2
  exact pos_of_mul_pos_right (hc x s hs).1 (by linarith)

/-- Global nonnegativity `0 ≤ potentialF f x s` under `(H_2)`. -/
theorem HypH2.potential_nonneg {f : R4 → ℝ → ℝ} (h2 : HypH2 f) (x : R4) (s : ℝ) :
    0 ≤ potentialF f x s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [potentialF_zero]
  · exact (h2.potential_pos hs).le

/-- Global nonnegativity `0 ≤ s * f x s` under `(H_2)`. -/
theorem HypH2.mul_f_nonneg {f : R4 → ℝ → ℝ} (h2 : HypH2 f) (x : R4) (s : ℝ) :
    0 ≤ s * f x s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · obtain ⟨_, _, hc⟩ := h2
    exact (hc x s hs).1.le.trans (hc x s hs).2

/-- Strict positivity `0 < f x s` for `s > 0` under `(H_2)`. -/
theorem HypH2.f_pos {f : R4 → ℝ → ℝ} (h2 : HypH2 f) {x : R4} {s : ℝ} (hs : 0 < s) :
    0 < f x s := by
  obtain ⟨_, _, hc⟩ := h2
  have h := hc x s hs.ne'
  exact pos_of_mul_pos_right (h.1.trans_le h.2) hs.le

/-- Strict negativity `f x s < 0` for `s < 0` under `(H_2)`. -/
theorem HypH2.f_neg {f : R4 → ℝ → ℝ} (h2 : HypH2 f) {x : R4} {s : ℝ} (hs : s < 0) :
    f x s < 0 := by
  obtain ⟨_, _, hc⟩ := h2
  have h := hc x s hs.ne
  have hpos : 0 < s * f x s := h.1.trans_le h.2
  nlinarith

/-- Hypothesis `(H_3)` (`dim4-2.tex`, lines 243–245): large-amplitude gradient control
`0 < F(x, s) ≤ M₀ |f(x, s)|` for all `|s| ≥ R₀`. -/
def HypH3 (f : R4 → ℝ → ℝ) : Prop :=
  ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ ∀ (x : R4) (s : ℝ), R₀ ≤ |s| →
    0 < potentialF f x s ∧ potentialF f x s ≤ M₀ * |f x s|

/-- Defining characterization of `HypH3`. -/
theorem hypH3_def (f : R4 → ℝ → ℝ) :
    HypH3 f ↔ ∃ R₀ M₀ : ℝ, 0 < R₀ ∧ 0 < M₀ ∧ ∀ (x : R4) (s : ℝ), R₀ ≤ |s| →
      0 < potentialF f x s ∧ potentialF f x s ≤ M₀ * |f x s| := by rfl

/-- Global estimate `F(x, s) ≤ c₁ s² + c₂ |f(x, s)|` under `(H_1)` and `(H_3)`
(`dim4-2.tex:977`). -/
theorem potential_le_sq_add_abs_f {f : R4 → ℝ → ℝ} {α₀ : ℝ}
    (h1 : HypH1 f α₀) (h3 : HypH3 f) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (x : R4) (s : ℝ),
      potentialF f x s ≤ c₁ * s ^ 2 + c₂ * |f x s| := by
  obtain ⟨C₁, C₂, γ, hC₁, hC₂, hγ, hpot⟩ := h1.potential_bound
  obtain ⟨R₀, M₀, hR₀, hM₀, h3bd⟩ := h3
  have hα₀ := h1.alpha_pos
  let c₁ : ℝ := C₁ + C₂ * R₀ ^ (γ - 1) * (Real.exp (α₀ * R₀ ^ 2) - 1) + 1
  have hexp0 : 0 ≤ Real.exp (α₀ * R₀ ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  refine ⟨c₁, M₀, hc₁, hM₀, fun x s ↦ ?_⟩
  rcases le_or_gt R₀ |s| with hge | hlt
  · have h3s := (h3bd x s hge).2
    linarith [mul_nonneg hc₁.le (sq_nonneg s)]
  · have hbd := (le_abs_self _).trans (hpot x s)
    have hpow : |s| ^ (γ + 1) ≤ R₀ ^ (γ - 1) * s ^ 2 := by
      rw [← sq_abs s]
      have h1_pow : |s| ^ (γ + 1) = |s| ^ (γ - 1) * |s| ^ (2 : ℕ) := by
        rcases eq_or_lt_of_le (abs_nonneg s) with hs0 | hspos
        · have hs' : |s| = 0 := hs0.symm
          rw [hs', Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
        · rw [← Real.rpow_natCast |s| 2, ← Real.rpow_add hspos]
          congr 1; ring
      rw [h1_pow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg s) hlt.le (by linarith)) (sq_nonneg |s|)
    have hexp : Real.exp (α₀ * s ^ 2) - 1 ≤ Real.exp (α₀ * R₀ ^ 2) - 1 := by
      have hs2 : s ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs2 hα₀.le)]
    have hterm2 : C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1) ≤
        C₂ * R₀ ^ (γ - 1) * (Real.exp (α₀ * R₀ ^ 2) - 1) * s ^ 2 := by
      calc C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1)
          ≤ C₂ * (R₀ ^ (γ - 1) * s ^ 2) * (Real.exp (α₀ * R₀ ^ 2) - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₂.le) hexp
              (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
        _ = C₂ * R₀ ^ (γ - 1) * (Real.exp (α₀ * R₀ ^ 2) - 1) * s ^ 2 := by ring
    have htot : potentialF f x s ≤ c₁ * s ^ 2 := by
      have hc₁_eq : c₁ * s ^ 2 = C₁ * s ^ 2 +
          C₂ * R₀ ^ (γ - 1) * (Real.exp (α₀ * R₀ ^ 2) - 1) * s ^ 2 + s ^ 2 := by
        dsimp only [c₁]; ring
      linarith [sq_nonneg s]
    exact htot.trans (le_add_of_nonneg_right (mul_nonneg hM₀.le (abs_nonneg _)))

/-- Hypothesis `(H_4)` (`dim4-2.tex`, lines 290–292):
`lim sup_{s → 0} 2 |F(x, s)| / s² < λ_β` uniformly in `x ∈ ℝ⁴`. -/
def HypH4 (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
    ∀ (x : R4) (s : ℝ), s ≠ 0 → |s| ≤ δ →
      2 * |potentialF f x s| / s ^ 2 ≤ singularEigenvalue a b β - τ

/-- Defining characterization of `HypH4`. -/
theorem hypH4_def (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) :
    HypH4 a b f β ↔ ∃ τ δ : ℝ, 0 < τ ∧ 0 < δ ∧
      ∀ (x : R4) (s : ℝ), s ≠ 0 → |s| ≤ δ →
        2 * |potentialF f x s| / s ^ 2 ≤ singularEigenvalue a b β - τ := by rfl

/-- Hypothesis `(H_5)` (`dim4-2.tex`, lines 293–295):
`lim inf_{s → +∞} s f(x, s) e^{-α₀ s²} = +∞` uniformly in `x ∈ ℝ⁴`. -/
def HypH5 (f : R4 → ℝ → ℝ) (α₀ : ℝ) : Prop :=
  ∀ M : ℝ, ∃ s₀ : ℝ, ∀ (x : R4) (s : ℝ), s₀ ≤ s → M ≤ s * f x s * Real.exp (-α₀ * s ^ 2)

/-- Defining characterization of `HypH5`. -/
theorem hypH5_def (f : R4 → ℝ → ℝ) (α₀ : ℝ) :
    HypH5 f α₀ ↔ ∀ M : ℝ, ∃ s₀ : ℝ, ∀ (x : R4) (s : ℝ), s₀ ≤ s →
      M ≤ s * f x s * Real.exp (-α₀ * s ^ 2) := by rfl

/-! ### Explicit model nonlinearity verifying `(H_1)`–`(H_5)` (eqs. (1.21)–(1.22)) -/

/-- Explicit model nonlinearity `f(x, s) = ψ(x) s (e^{α₀ s²} - 1)` (eq. (1.21), line 338). -/
def modelNonlinearity (ψ : R4 → ℝ) (α₀ : ℝ) (x : R4) (s : ℝ) : ℝ :=
  ψ x * s * (Real.exp (α₀ * s ^ 2) - 1)

/-- Defining formula for `modelNonlinearity`. -/
theorem modelNonlinearity_def (ψ : R4 → ℝ) (α₀ : ℝ) :
    modelNonlinearity ψ α₀ = fun x s ↦ ψ x * s * (Real.exp (α₀ * s ^ 2) - 1) := by rfl

/-- Evaluation of `modelNonlinearity`. -/
@[simp] theorem modelNonlinearity_apply (ψ : R4 → ℝ) (α₀ : ℝ) (x : R4) (s : ℝ) :
    modelNonlinearity ψ α₀ x s = ψ x * s * (Real.exp (α₀ * s ^ 2) - 1) := by rfl

/-- Joint continuity of `modelNonlinearity ψ α₀` when `ψ` is continuous. -/
theorem continuous_uncurry_modelNonlinearity {ψ : R4 → ℝ} (hψ : Continuous ψ) (α₀ : ℝ) :
    Continuous (Function.uncurry (modelNonlinearity ψ α₀)) := by
  change Continuous (fun p : R4 × ℝ ↦ ψ p.1 * p.2 * (Real.exp (α₀ * p.2 ^ 2) - 1))
  fun_prop

/-- Closed-form primitive (eq. (1.22), line 343):
`F(x, s) = (2 α₀)⁻¹ ψ(x) (e^{α₀ s²} - 1 - α₀ s²)`. -/
theorem potentialF_modelNonlinearity {ψ : R4 → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (x : R4) (s : ℝ) :
    potentialF (modelNonlinearity ψ α₀) x s =
      (1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2) := by
  let G : ℝ → ℝ := fun t ↦ (1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * t ^ 2) - 1 - α₀ * t ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt G (modelNonlinearity ψ α₀ x t) t := fun t _ ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ α₀ * u ^ 2) (2 * α₀ * t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul α₀)
    have hsub := (hsq.exp.sub_const 1).sub hsq
    convert hsub.const_mul ((1 / (2 * α₀)) * ψ x) using 1
    simp only [modelNonlinearity_apply]
    field_simp
  have hint : IntervalIntegrable (modelNonlinearity ψ α₀ x) volume 0 s :=
    (Continuous.intervalIntegrable (by
      change Continuous fun t : ℝ ↦ ψ x * t * (Real.exp (α₀ * t ^ 2) - 1)
      fun_prop) 0 s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at hftc
  rwa [potentialF_def]

/-- `modelNonlinearity ψ α₀` satisfies `(H_1)` when `0 < c₁ ≤ ψ ≤ c₂` and `α₀ > 0`. -/
theorem hypH1_modelNonlinearity {ψ : R4 → ℝ} {α₀ c₁ c₂ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hbd : ∀ x : R4, c₁ ≤ ψ x ∧ ψ x ≤ c₂) :
    HypH1 (modelNonlinearity ψ α₀) α₀ := by
  refine ⟨hα₀, 1, c₂, 1, zero_lt_one, hc₂, le_rfl, fun x s ↦ ?_⟩
  have hψnn : 0 ≤ ψ x := hc₁.le.trans (hbd x).1
  rw [modelNonlinearity_apply, Real.rpow_one, abs_mul, abs_mul, abs_of_nonneg hψnn,
    abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
  have h1 : ψ x * |s| * (Real.exp (α₀ * s ^ 2) - 1) ≤
      c₂ * |s| * (Real.exp (α₀ * s ^ 2) - 1) := by
    have := (hbd x).2
    gcongr
    exact sub_nonneg.2 (Real.one_le_exp (by positivity))
  linarith [abs_nonneg s]

private lemma model_exp_ar_aux {y : ℝ} (hy : 0 ≤ y) :
    2 * (Real.exp y - 1 - y) ≤ y * (Real.exp y - 1) := by
  let g : ℝ → ℝ := fun t ↦ t * (Real.exp t - 1) - 2 * (Real.exp t - 1 - t)
  have hg1 : ∀ t : ℝ, HasDerivAt g ((t - 1) * Real.exp t + 1) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ u * (Real.exp u - 1))
        (1 * (Real.exp t - 1) + t * Real.exp t) t :=
      (hasDerivAt_id' t).mul ((Real.hasDerivAt_exp t).sub_const 1)
    have hd2 : HasDerivAt (fun u : ℝ ↦ 2 * (Real.exp u - 1 - u)) (2 * (Real.exp t - 1)) t :=
      (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).const_mul 2
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hg' : MonotoneOn (fun t : ℝ ↦ (t - 1) * Real.exp t + 1) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous fun t : ℝ ↦ (t - 1) * Real.exp t + 1).continuousOn
      (f' := fun t : ℝ ↦ t * Real.exp t)
      (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have h1 : HasDerivAt (fun u : ℝ ↦ (u - 1) * Real.exp u + 1) (t * Real.exp t) t :=
        ((((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1).congr_deriv
          (by ring)
      exact h1.hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact mul_nonneg ht.le (Real.exp_nonneg t)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous g).continuousOn
      (f' := fun t : ℝ ↦ (t - 1) * Real.exp t + 1)
      (fun t _ ↦ (hg1 t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have h0 := hg' (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
    simpa using h0
  have hval := hg_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hval
  linarith

private lemma model_exp_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.exp y - 1 - y := by
  linarith [Real.add_one_lt_exp hy.ne']

/-- `modelNonlinearity ψ α₀` satisfies `(H_2)` (with `μ = 4`) when `0 < c₁ ≤ ψ` and `α₀ > 0`. -/
theorem hypH2_modelNonlinearity {ψ : R4 → ℝ} {α₀ c₁ c₂ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (hbd : ∀ x : R4, c₁ ≤ ψ x ∧ ψ x ≤ c₂) :
    HypH2 (modelNonlinearity ψ α₀) := by
  refine ⟨4, by norm_num, fun x s hs ↦ ?_⟩
  rw [potentialF_modelNonlinearity hα₀, modelNonlinearity_apply]
  have hy : 0 < α₀ * s ^ 2 := mul_pos hα₀ (sq_pos_iff.2 hs)
  have hψ : 0 < ψ x := hc₁.trans_le (hbd x).1
  have hpot_pos : 0 < 4 * ((1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)) :=
    mul_pos (by positivity) (mul_pos (by positivity) (model_exp_pos_of_pos hy))
  refine ⟨hpot_pos, ?_⟩
  have haux := model_exp_ar_aux hy.le
  have hle : 4 * ((1 / (2 * α₀)) * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)) ≤
      s ^ 2 * (Real.exp (α₀ * s ^ 2) - 1) := by
    have heq : 4 * ((1 / (2 * α₀)) * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)) =
        2 * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2) / α₀ := by ring
    rw [heq, div_le_iff₀ hα₀]
    calc 2 * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)
        ≤ (α₀ * s ^ 2) * (Real.exp (α₀ * s ^ 2) - 1) := haux
      _ = s ^ 2 * (Real.exp (α₀ * s ^ 2) - 1) * α₀ := by ring
  calc 4 * ((1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2))
      = ψ x * (4 * ((1 / (2 * α₀)) * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2))) := by ring
    _ ≤ ψ x * (s ^ 2 * (Real.exp (α₀ * s ^ 2) - 1)) := mul_le_mul_of_nonneg_left hle hψ.le
    _ = s * (ψ x * s * (Real.exp (α₀ * s ^ 2) - 1)) := by ring

/-- `modelNonlinearity ψ α₀` satisfies `(H_3)` when `0 < c₁ ≤ ψ` and `α₀ > 0`. -/
theorem hypH3_modelNonlinearity {ψ : R4 → ℝ} {α₀ c₁ c₂ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (hbd : ∀ x : R4, c₁ ≤ ψ x ∧ ψ x ≤ c₂) :
    HypH3 (modelNonlinearity ψ α₀) := by
  refine ⟨1, 1 / (2 * α₀), zero_lt_one, by positivity, fun x s hs ↦ ?_⟩
  rw [potentialF_modelNonlinearity hα₀, modelNonlinearity_apply]
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hy : 0 < α₀ * s ^ 2 := mul_pos hα₀ (sq_pos_iff.2 hs0)
  have hψ : 0 < ψ x := hc₁.trans_le (hbd x).1
  refine ⟨mul_pos (by positivity) (model_exp_pos_of_pos hy), ?_⟩
  have hexp_le : Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2 ≤ Real.exp (α₀ * s ^ 2) - 1 := by
    linarith
  have h1 : Real.exp (α₀ * s ^ 2) - 1 ≤ |s| * (Real.exp (α₀ * s ^ 2) - 1) :=
    le_mul_of_one_le_left (sub_nonneg.2 (Real.one_le_exp hy.le)) hs
  calc (1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)
      ≤ (1 / (2 * α₀)) * ψ x * (|s| * (Real.exp (α₀ * s ^ 2) - 1)) :=
        mul_le_mul_of_nonneg_left (hexp_le.trans h1) (by positivity)
    _ = (1 / (2 * α₀)) * |ψ x * s * (Real.exp (α₀ * s ^ 2) - 1)| := by
        rw [abs_mul, abs_mul, abs_of_pos hψ,
          abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hy.le))]
        ring

private lemma model_exp_sub_one_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y - 1 - y ≤ 3 * y ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - (Real.exp t - 1 - t)
  have hmono : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (by fun_prop : Continuous g).continuousOn
      (f' := fun t : ℝ ↦ 6 * t - (Real.exp t - 1)) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
    · have h3t : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (3 * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
      have hre : HasDerivAt (fun u : ℝ ↦ Real.exp u - 1 - u) (Real.exp t - 1) t :=
        (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      exact (h3t.sub hre).hasDerivWithinAt.congr_deriv (by ring)
    · rw [interior_Icc] at ht
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp ht.1
        (fun _ _ ↦ Real.continuous_exp.continuousAt.continuousWithinAt)
        (fun u _ ↦ Real.hasDerivAt_exp u)
      have hce : Real.exp c ≤ 3 :=
        (Real.exp_le_exp.2 (hc.2.le.trans ht.2.le)).trans (by linarith [Real.exp_one_lt_d9])
      rw [Real.exp_zero, sub_zero] at hslope
      have hmul : Real.exp c * t = Real.exp t - 1 := (eq_div_iff ht.1.ne').1 hslope
      nlinarith [ht.1]
  have h0 := hmono (left_mem_Icc.2 zero_le_one) ⟨hy0, hy1⟩ hy0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  linarith

/-- `modelNonlinearity ψ α₀` satisfies `(H_4)` under `WeightAssumptions a b`, `0 ≤ β < 4`,
`0 < c₁ ≤ ψ ≤ c₂`, and `α₀ > 0`. -/
theorem hypH4_modelNonlinearity {a b ψ : R4 → ℝ} (hab : WeightAssumptions a b) {β α₀ c₁ c₂ : ℝ}
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbd : ∀ x : R4, c₁ ≤ ψ x ∧ ψ x ≤ c₂) :
    HypH4 a b (modelNonlinearity ψ α₀) β := by
  have hlam : 0 < singularEigenvalue a b β := singularEigenvalue_pos hab hβ0 hβ4
  let τ : ℝ := singularEigenvalue a b β / 2
  have hτ : 0 < τ := half_pos hlam
  let δ : ℝ := min (1 / Real.sqrt α₀) (Real.sqrt (τ / (3 * α₀ * c₂ + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨τ, δ, hτ, hδ, fun x s hs0 hs_le ↦ ?_⟩
  have hψnn : 0 ≤ ψ x := hc₁.le.trans (hbd x).1
  rw [potentialF_modelNonlinearity hα₀]
  have hy0 : 0 ≤ α₀ * s ^ 2 := by positivity
  have hy1 : α₀ * s ^ 2 ≤ 1 := by
    have hs1 : |s| ≤ 1 / Real.sqrt α₀ := hs_le.trans (min_le_left _ _)
    have hsq1 : s ^ 2 ≤ (1 / Real.sqrt α₀) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs1 2
    rw [div_pow, one_pow, Real.sq_sqrt hα₀.le] at hsq1
    exact (mul_le_mul_of_nonneg_left hsq1 hα₀.le).trans_eq (mul_one_div_cancel hα₀.ne')
  have hexp_pos : 0 ≤ Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2 := (model_exp_pos_of_pos
    (mul_pos hα₀ (sq_pos_iff.2 hs0))).le
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hψnn) hexp_pos)]
  have hquad := model_exp_sub_one_sub_le hy0 hy1
  have hs_sq : s ^ 2 ≤ τ / (3 * α₀ * c₂ + 1) := by
    have h1 := hs_le.trans (min_le_right _ _)
    have h2 : s ^ 2 ≤ (Real.sqrt (τ / (3 * α₀ * c₂ + 1))) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hdiv_le : 2 * ((1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2)) / s ^ 2 ≤
      3 * α₀ * c₂ * s ^ 2 := by
    rw [div_le_iff₀ (sq_pos_iff.2 hs0)]
    calc 2 * ((1 / (2 * α₀)) * ψ x * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2))
        = (α₀⁻¹ * ψ x) * (Real.exp (α₀ * s ^ 2) - 1 - α₀ * s ^ 2) := by ring
      _ ≤ (α₀⁻¹ * c₂) * (3 * (α₀ * s ^ 2) ^ 2) := by gcongr; exact (hbd x).2
      _ = 3 * α₀ * c₂ * s ^ 2 * s ^ 2 := by field_simp
  have hbd_tau : 3 * α₀ * c₂ * s ^ 2 ≤ singularEigenvalue a b β - τ := by
    have heq : singularEigenvalue a b β - τ = τ := by dsimp only [τ]; ring
    rw [heq]
    calc 3 * α₀ * c₂ * s ^ 2 ≤ (3 * α₀ * c₂ + 1) * s ^ 2 := by nlinarith [sq_nonneg s]
      _ ≤ (3 * α₀ * c₂ + 1) * (τ / (3 * α₀ * c₂ + 1)) := by gcongr
      _ = τ := mul_div_cancel₀ τ (by positivity)
  exact hdiv_le.trans hbd_tau

/-- `modelNonlinearity ψ α₀` satisfies `(H_5)` when `0 < c₁ ≤ ψ` and `α₀ > 0`. -/
theorem hypH5_modelNonlinearity {ψ : R4 → ℝ} {α₀ c₁ c₂ : ℝ} (hα₀ : 0 < α₀) (hc₁ : 0 < c₁)
    (hbd : ∀ x : R4, c₁ ≤ ψ x ∧ ψ x ≤ c₂) :
    HypH5 (modelNonlinearity ψ α₀) α₀ := by
  intro M
  let s₀ : ℝ := max (Real.sqrt (1 / α₀)) (Real.sqrt (2 * max M 0 / c₁))
  refine ⟨s₀, fun x s hs ↦ ?_⟩
  have hψnn : 0 ≤ ψ x := hc₁.le.trans (hbd x).1
  have hs_a : Real.sqrt (1 / α₀) ≤ s := (le_max_left _ _).trans hs
  have hs_m : Real.sqrt (2 * max M 0 / c₁) ≤ s := (le_max_right _ _).trans hs
  have hs_sq_a : 1 ≤ α₀ * s ^ 2 := by
    have h1 : 1 / α₀ ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_a 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc (1 : ℝ) = α₀ * (1 / α₀) := (mul_one_div_cancel hα₀.ne').symm
      _ ≤ α₀ * s ^ 2 := mul_le_mul_of_nonneg_left h1 hα₀.le
  have hs_sq_m : 2 * max M 0 / c₁ ≤ s ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_m 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hexp_half : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(α₀ * s ^ 2)) := by
    have h1 : Real.exp (-(α₀ * s ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ zero_lt_two he
    linarith
  have hval : s * modelNonlinearity ψ α₀ x s * Real.exp (-α₀ * s ^ 2) =
      ψ x * s ^ 2 * (1 - Real.exp (-(α₀ * s ^ 2))) := by
    rw [modelNonlinearity_apply, neg_mul α₀ (s ^ 2)]
    calc s * (ψ x * s * (Real.exp (α₀ * s ^ 2) - 1)) * Real.exp (-(α₀ * s ^ 2))
        = ψ x * s ^ 2 * (Real.exp (α₀ * s ^ 2) * Real.exp (-(α₀ * s ^ 2)) -
            Real.exp (-(α₀ * s ^ 2))) := by ring
      _ = ψ x * s ^ 2 * (1 - Real.exp (-(α₀ * s ^ 2))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : c₁ * (2 * max M 0 / c₁) ≤ ψ x * s ^ 2 :=
    mul_le_mul (hbd x).1 hs_sq_m (by positivity) hψnn
  rw [hval]
  calc M ≤ max M 0 := le_max_left _ _
    _ = c₁ * (2 * max M 0 / c₁) * (1 / 2) := by field_simp
    _ ≤ (ψ x * s ^ 2) * (1 - Real.exp (-(α₀ * s ^ 2))) :=
        mul_le_mul hmul hexp_half (by positivity) (by positivity)

/-! ### Variational functionals `J_ε`, `J` and weak solutions -/

/-- Nonlinear potential integral `∫_{ℝ⁴} F(x, u(x)) / |x|^β dx` on `EnergySpace a b`. -/
def nonlinPotentialTerm (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) (u : EnergySpace a b) : ℝ :=
  ∫ x : R4, potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β

/-- Defining formula for `nonlinPotentialTerm`. -/
theorem nonlinPotentialTerm_def (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) (u : EnergySpace a b) :
    nonlinPotentialTerm a b f β u =
      ∫ x : R4, potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β := by rfl

/-- Energy functional `J_ε(u) = (1/2) ‖u‖_E² - ∫ F(x, u)/|x|^β dx - ε ⟨h, u⟩`
(`dim4-2.tex`, line 539). -/
def energyFunctional (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β ε : ℝ)
    (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - nonlinPotentialTerm a b f β u - ε * h u

/-- Defining formula for `energyFunctional`. -/
theorem energyFunctional_def (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β ε : ℝ)
    (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) :
    energyFunctional a b f β ε h u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - nonlinPotentialTerm a b f β u - ε * h u := by rfl

/-- Unperturbed functional `J(u) = J₀(u)` (`dim4-2.tex`, line 543). -/
def unperturbedFunctional (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) (u : EnergySpace a b) : ℝ :=
  energyFunctional a b f β 0 0 u

/-- Defining formula for `unperturbedFunctional`. -/
theorem unperturbedFunctional_def (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ) (u : EnergySpace a b) :
    unperturbedFunctional a b f β u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - nonlinPotentialTerm a b f β u := by
  simp [unperturbedFunctional, energyFunctional_def]

/-- `energyFunctional a b f β 0 h = unperturbedFunctional a b f β`. -/
@[simp] theorem energyFunctional_zero_eq_unperturbed (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β : ℝ)
    (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) :
    energyFunctional a b f β 0 h u = unperturbedFunctional a b f β u := by
  simp [unperturbedFunctional, energyFunctional_def]

/-- `J_ε(0) = 0` under `WeightAssumptions a b`. -/
@[simp] theorem energyFunctional_zero_apply {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (f : R4 → ℝ → ℝ) (β ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) :
    energyFunctional a b f β ε h 0 = 0 := by
  have hzero : ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
    rw [EnergySpace.toH2_zero hab, map_zero]
    exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
  have hint0 : nonlinPotentialTerm a b f β (0 : EnergySpace a b) = 0 := by
    rw [nonlinPotentialTerm_def]
    have hae : (fun x : R4 ↦ potentialF f x ((toH2 (0 : EnergySpace a b)).toL2CLM x) / ‖x‖ ^ β)
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hzero] with x hx
      rw [hx, Pi.zero_apply, potentialF_zero, zero_div]
    rw [integral_congr_ae hae, integral_zero]
  simp [energyFunctional_def, hint0]

/-- Weak solution predicate for eq. (1.14) (`dim4-2.tex`, lines 250–254):
`⟪u, φ⟫_E = ∫_{ℝ⁴} (f(x, u) / |x|^β) φ dx + ε ⟨h, φ⟩` for all `φ ∈ E`. -/
def IsWeakSolution (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β ε : ℝ)
    (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) : Prop :=
  ∀ φ : EnergySpace a b, ⟪u, φ⟫_ℝ =
    (∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 φ).toL2CLM x) + ε * h φ

/-- Defining characterization of `IsWeakSolution`. -/
theorem isWeakSolution_iff (a b : R4 → ℝ) (f : R4 → ℝ → ℝ) (β ε : ℝ)
    (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) :
    IsWeakSolution a b f β ε h u ↔ ∀ φ : EnergySpace a b, ⟪u, φ⟫_ℝ =
      (∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 φ).toL2CLM x) + ε * h φ :=
  Iff.rfl

/-- Integral formulation (`dim4-2.tex`, lines 252–254) of `IsWeakSolution`. -/
theorem isWeakSolution_iff_integral {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (f : R4 → ℝ → ℝ) (β ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b) :
    IsWeakSolution a b f β ε h u ↔ ∀ φ : EnergySpace a b,
      ∫ x : R4, ((toH2 u).laplacianCLM x * (toH2 φ).laplacianCLM x +
        a x * inner ℝ ((weakGrad (toH2 u) : R4 → R4) x) ((weakGrad (toH2 φ) : R4 → R4) x) +
        b x * (toH2 u).toL2CLM x * (toH2 φ).toL2CLM x) =
      (∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 φ).toL2CLM x) + ε * h φ := by
  refine forall_congr' fun φ ↦ ?_
  rw [inner_eq_integral hab]

end Papers.arxiv_1105_1528

end
