/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v1, https://arxiv.org/abs/1105.4374v1. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_1105_4374.LogSubharmonic
public import Papers.arxiv_1105_4374.SubharmonicEReal

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ronkin Parametric Integrals and Vitali Convergence Theorem

Formalizes extended-real set integrals (`erealSetIntegral`), parametric
subharmonicity and log-subharmonicity under local upper domination or compact parameter sets
(Proposition 2.2), the Vitali convergence theorem in `L¹` (Theorem 2.4), and
constructive counterexamples to the unguarded source statements.

## Main declarations

* `erealSetIntegral`, `erealSetIntegral_def`,
  `erealSetIntegral_apply`,
  `erealSetIntegral_eq_integral_of_integrableOn`,
  `erealSetIntegral_eq_integral_sub_lintegral`.
* `ronkin_parametric_subharmonic_ereal`,
  `ronkin_parametric_subharmonic_ereal_of_isCompact`,
  `ronkin_parametric_subharmonic`,
  `ronkin_parametric_logSubharmonic`,
  `ronkin_parametric_logSubharmonic_of_isCompact`,
  `ronkinCounterexampleFn`, `ronkinCounterexampleFn_def`, `ronkinCounterexampleFn_apply`,
  `ronkin_counterexample_nonvacuous`, `ronkin_counterexample_integrableOn_false`,
  `ronkin_counterexample_erealSetIntegral_zero`, `ronkin_counterexample_erealSetIntegral_eq_top`,
  `ronkin_counterexample_not_subharmonic_ereal`.
* `unifIntegrable_one_iff_eps_delta`,
  `integrable_of_unifIntegrable_of_tendsto_ae`,
  `vitali_tendsto_integral_norm_sub`,
  `vitali_tendsto_integral_norm`, `vitali_tendsto_integral`,
  `unifIntegrable_of_dominated`, `unifIntegrable_of_lintegral_rpow_le`,
  `vitaliSpike`, `vitaliSpike_def`, `vitaliSpike_apply`,
  `integrable_vitaliSpike`, `integral_norm_vitaliSpike`,
  `tendsto_vitaliSpike_zero`, `not_unifIntegrable_vitaliSpike`,
  `not_tendsto_integral_norm_vitaliSpike`,
  `vitaliSpikeComplex`, `vitaliSpikeComplex_def`, `vitaliSpikeComplex_apply`,
  `vitaliSpikeComplex_nonvacuous`, `not_unifIntegrable_vitaliSpikeComplex`,
  `not_tendsto_integral_norm_vitaliSpikeComplex`.

## Source correspondence

* `main.tex` lines 637–645 (Proposition 2.2) and
  lines 654–665 (Theorem 2.4, Vitali).

## Formalization notes

* Proposition 2.2 (`main.tex` lines 637–645): line 643 writes
  `y \in \Omega` for the parameter variable `y \in E`, and the hypothesis `\mu(E) < \infty` alone
  does not yield finiteness or subharmonicity of the non-totalized integral
  `\int_E f(x, y)\,d\mu(y)` without local integrable upper domination or compactness of `E`
  (`ronkin_counterexample_nonvacuous`, `ronkin_counterexample_not_subharmonic_ereal`).
* Theorem 2.4 (`main.tex` lines 654–665): the final sentence claims
  that uniform `L¹`-boundedness implies uniform integrability; `vitaliSpike` and
  `vitaliSpikeComplex` on `[0, 1]` satisfy `∫ ‖hₙ‖ = 1` and `hₙ → 0` everywhere, yet are neither
  uniformly integrable nor `L¹`-convergent (`not_unifIntegrable_vitaliSpikeComplex`,
  `not_tendsto_integral_norm_vitaliSpikeComplex`); uniform `Lᵖ`-boundedness for `1 < p` suffices
  (`unifIntegrable_of_lintegral_rpow_le`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_1105_4374
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

section Ronkin

/-- Extended-real set integral `∫⁺_s u⁺ - ∫⁺_s u⁻`. -/
def erealSetIntegral {α : Type*} [MeasurableSpace α] (u : α → EReal) (s : Set α)
    (μ : Measure α) : EReal :=
  ((∫⁻ y in s, (u y).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ y in s, (-u y).toENNReal ∂μ : ℝ≥0∞) : EReal)
theorem erealSetIntegral_def {α : Type*} [MeasurableSpace α] (u : α → EReal) (s : Set α)
    (μ : Measure α) : erealSetIntegral u s μ =
      ((∫⁻ y in s, (u y).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ y in s, (-u y).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl
@[simp, grind =] theorem erealSetIntegral_apply {α : Type*} [MeasurableSpace α] (u : α → EReal)
    (s : Set α) (μ : Measure α) : erealSetIntegral u s μ =
      ((∫⁻ y in s, (u y).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ y in s, (-u y).toENNReal ∂μ : ℝ≥0∞) : EReal) := rfl

private lemma lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    {s : Set α} {μ : Measure α} (hf : IntegrableOn f s μ) :
    ∫⁻ y in s, ENNReal.ofReal (f y) ∂μ < ⊤ := (lintegral_mono fun y ↦ by
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hf.2

/-- On integrable real-valued functions, `erealSetIntegral` agrees with the Bochner set integral. -/
theorem erealSetIntegral_eq_integral_of_integrableOn {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} {s : Set α} {μ : Measure α} (hf : IntegrableOn f s μ) :
    erealSetIntegral (fun y ↦ (f y : EReal)) s μ = ((∫ y in s, f y ∂μ : ℝ) : EReal) := by
  have h1 := lintegral_ofReal_lt_top hf
  have h2 : ∫⁻ y in s, ENNReal.ofReal (-f y) ∂μ < ⊤ := lintegral_ofReal_lt_top hf.neg
  rw [erealSetIntegral_apply, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    EReal.coe_sub]
  simp only [EReal.real_coe_toENNReal, ← EReal.coe_neg]
  rw [← ENNReal.ofReal_toReal h1.ne, ← ENNReal.ofReal_toReal h2.ne,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

private lemma ereal_pos_sub_neg_add_shift {u : EReal} {g : ℝ} (hu : u ≤ (g : EReal)) :
    u.toENNReal + ENNReal.ofReal (-g) + ((g : EReal) - u).toENNReal =
      ENNReal.ofReal g + (-u).toENNReal := by
  induction u with
  | bot => simp [EReal.sub_bot (EReal.coe_ne_bot _)]
  | coe r =>
    have hrg : r ≤ g := EReal.coe_le_coe_iff.1 hu
    rw [EReal.real_coe_toENNReal, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← EReal.coe_sub,
      EReal.real_coe_toENNReal]
    rcases le_or_gt 0 r with hr0 | hr0 <;> rcases le_or_gt 0 g with hg0 | hg0
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 hg0), ENNReal.ofReal_of_nonpos (neg_nonpos.2 hr0),
        add_zero, add_zero, ← ENNReal.ofReal_add hr0 (sub_nonneg.2 hrg)]; congr 1; ring
    · linarith
    · rw [ENNReal.ofReal_of_nonpos hr0.le, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hg0), zero_add,
        zero_add, ← ENNReal.ofReal_add hg0 (neg_nonneg.2 hr0.le), show g - r = g + -r by ring]
    · rw [ENNReal.ofReal_of_nonpos hr0.le, ENNReal.ofReal_of_nonpos hg0.le, zero_add, zero_add,
        ← ENNReal.ofReal_add (neg_nonneg.2 hg0.le) (sub_nonneg.2 hrg)]; congr 1; ring
  | top => simp at hu

/-- Representation of `erealSetIntegral u s μ` via an integrable upper majorant `g`. -/
theorem erealSetIntegral_eq_integral_sub_lintegral {α : Type*} [MeasurableSpace α]
    {u : α → EReal} {g : α → ℝ} {s : Set α} {μ : Measure α}
    (hu_meas : AEMeasurable u (μ.restrict s)) (hg : IntegrableOn g s μ)
    (hle : ∀ᵐ y ∂μ.restrict s, u y ≤ (g y : EReal)) :
    erealSetIntegral u s μ = ((∫ y in s, g y ∂μ : ℝ) : EReal) -
      ((∫⁻ y in s, ((g y : EReal) - u y).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
  have hgm := hg.aestronglyMeasurable.aemeasurable
  have hgp_lt := lintegral_ofReal_lt_top hg
  have hgn_lt : ∫⁻ y in s, ENNReal.ofReal (-g y) ∂μ < ⊤ := lintegral_ofReal_lt_top hg.neg
  have hdm : AEMeasurable (fun y ↦ ((g y : EReal) - u y).toENNReal) (μ.restrict s) :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      ((EReal.continuous_coe_iff.2 continuous_id).measurable.comp_aemeasurable hgm |>.sub hu_meas)
  have hgn_m : AEMeasurable (fun y ↦ ENNReal.ofReal (-g y)) (μ.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgm.neg
  have hgp_m : AEMeasurable (fun y ↦ ENNReal.ofReal (g y)) (μ.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hgm
  have hl := lintegral_congr_ae (hle.mono fun _ hy ↦ ereal_pos_sub_neg_add_shift hy)
  rw [lintegral_add_right' _ hdm, lintegral_add_right' (fun y ↦ (u y).toENNReal) hgn_m,
    lintegral_add_left' hgp_m] at hl
  have hup_lt : ∫⁻ y in s, (u y).toENNReal ∂μ < ⊤ := (lintegral_mono_ae (hle.mono fun _ hy ↦ by
    rw [← EReal.real_coe_toENNReal]; exact EReal.toENNReal_le_toENNReal hy)).trans_lt hgp_lt
  rw [erealSetIntegral_apply, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  lift ∫⁻ y in s, (u y).toENNReal ∂μ to ℝ≥0 using hup_lt.ne with up
  lift ∫⁻ y in s, ENNReal.ofReal (g y) ∂μ to ℝ≥0 using hgp_lt.ne with gp
  lift ∫⁻ y in s, ENNReal.ofReal (-g y) ∂μ to ℝ≥0 using hgn_lt.ne with gn
  simp only [ENNReal.coe_toReal]
  rcases eq_or_ne (∫⁻ y in s, ((g y : EReal) - u y).toENNReal ∂μ) ⊤ with hd | hd
  · have h_un :=
      (ENNReal.add_eq_top.1 (by rw [← hl, hd, add_top])).resolve_left ENNReal.coe_ne_top
    rw [hd, h_un]; simp
  · lift ∫⁻ y in s, ((g y : EReal) - u y).toENNReal ∂μ to ℝ≥0 using hd with d
    have hun_lt : ∫⁻ y in s, (-u y).toENNReal ∂μ < ⊤ := lt_of_le_of_lt le_add_self
      (hl ▸ ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩,
        ENNReal.coe_lt_top⟩)
    lift ∫⁻ y in s, (-u y).toENNReal ∂μ to ℝ≥0 using hun_lt.ne with un
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_inj] at hl
    have heq := congrArg NNReal.toReal hl; push_cast at heq
    simp only [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
      max_eq_left (NNReal.coe_nonneg _), ← EReal.coe_sub, EReal.coe_eq_coe_iff]; linarith

private lemma ereal_coe_le_sub_coe_iff {rb I_g : ℝ} {d : ℝ≥0∞} :
    (rb : EReal) ≤ (I_g : EReal) - (d : EReal) ↔ rb ≤ I_g ∧ d ≤ ENNReal.ofReal (I_g - rb) := by
  cases d with
  | top => simp
  | coe dr =>
    rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal, max_eq_left (NNReal.coe_nonneg dr),
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ ⟨by linarith [NNReal.coe_nonneg dr], ENNReal.ofReal_le_ofReal (by linarith)⟩,
      fun ⟨hrb, hle⟩ ↦ by linarith [(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hrb)).1 hle]⟩

private lemma ereal_lt_sub_coe_iff {g r : ℝ} {u : EReal} :
    (r : EReal) < (g : EReal) - u ↔ u < ((g - r : ℝ) : EReal) := by
  induction u <;> [rw [EReal.sub_bot (EReal.coe_ne_bot _)];
    (rw [← EReal.coe_sub, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]; constructor <;>
      intro <;> linarith);
    rw [EReal.sub_top _]]
  · exact ⟨fun _ ↦ EReal.bot_lt_coe _, fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun h ↦ (not_lt_of_ge bot_le h).elim, fun h ↦ ((EReal.coe_lt_top (g - r)).not_gt h).elim⟩

private lemma ereal_coe_le_sub_iff {g r : ℝ} {u : EReal} :
    (r : EReal) ≤ (g : EReal) - u ↔ u ≤ ((g - r : ℝ) : EReal) := by
  induction u <;> [simp [EReal.sub_bot (EReal.coe_ne_bot _)];
    (rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]; constructor <;>
      intro <;> linarith);
    (rw [EReal.sub_top _]; exact ⟨fun h ↦ ((EReal.bot_lt_coe r).not_ge h).elim,
      fun h ↦ ((EReal.coe_lt_top (g - r)).not_ge h).elim⟩)]

section Parametric
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [TopologicalSpace E₂] [MeasurableSpace E₂]
  [OpensMeasurableSpace E₂] {μ : Measure E₂}

private lemma ronkin_uscOn {f : E₁ × E₂ → EReal} {Ω : Set E₁} {D S : Set E₂} (hS_sub : S ⊆ D)
    (hS_meas : MeasurableSet S) (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (h_repr : ∀ K : Set E₁, IsCompact K → K ⊆ Ω → ∃ g : E₂ → ℝ, Measurable g ∧ IntegrableOn g S μ ∧
      (∀ᵐ y ∂μ.restrict S, ∀ x ∈ K, f (x, y) ≤ (g y : EReal)) ∧
      ∀ x ∈ K, erealSetIntegral (fun y ↦ f (x, y)) S μ = ((∫ y in S, g y ∂μ : ℝ) : EReal) -
        ((∫⁻ y in S, ((g y : EReal) - f (x, y)).toENNReal ∂μ : ℝ≥0∞) : EReal)) :
    UpperSemicontinuousOn (fun x ↦ erealSetIntegral (fun y ↦ f (x, y)) S μ) Ω := by
  classical
  intro x₀ hx₀ b hb; by_contra! hnot
  have h_ex : ∀ n : ℕ, ∃ x ∈ Ω ∩ ball x₀ ((n + 1 : ℝ)⁻¹),
      b ≤ erealSetIntegral (fun y ↦ f (x, y)) S μ := fun n ↦ by
    by_contra! hf; apply hnot; rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    exact ⟨(n + 1 : ℝ)⁻¹, by positivity, fun y hy hyΩ ↦ not_le.2 (hf y ⟨hyΩ, hy⟩)⟩
  choose x hx_mem hx_ge using h_ex
  have hx_tend : Tendsto x atTop (𝓝 x₀) := Metric.tendsto_atTop.2 fun ε hε ↦
    let ⟨N, hN⟩ := exists_nat_one_div_lt hε
    ⟨N, fun n hn ↦ (hx_mem n).2.trans_le ((inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1 : (N : ℝ) + 1 ≤ n + 1)).trans_lt
      (by simpa [one_div] using hN)).le⟩
  let K : Set E₁ := insert x₀ (Set.range x)
  have hK_sub : K ⊆ Ω := insert_subset hx₀ (range_subset_iff.2 fun n ↦ (hx_mem n).1)
  obtain ⟨g, hgm, _, _, h_eq⟩ := h_repr K hx_tend.isCompact_insert_range hK_sub
  let f₀ := fun p : E₁ × E₂ ↦ if p ∈ K ×ˢ S then f p else ⊥
  have hf₀m := measurable_upperSemicontinuousOn_set
    (hx_tend.isCompact_insert_range.measurableSet.prod hS_meas)
    (hf_usc.mono (prod_mono hK_sub hS_sub))
  have h_liminf_ae : ∀ᵐ y ∂μ.restrict S, ((g y : EReal) - f₀ (x₀, y)).toENNReal ≤
      liminf (fun n ↦ ((g y : EReal) - f₀ (x n, y)).toENNReal) atTop := by
    filter_upwards [ae_restrict_mem hS_meas] with y hy; by_contra! hlt
    obtain ⟨c, hbc, hca⟩ := exists_between hlt; lift c to ℝ≥0 using (hca.trans_le le_top).ne with rc
    have hfx : f₀ (x₀, y) = f (x₀, y) := ite_eq_left_iff.2 fun h ↦ (h ⟨mem_insert x₀ _, hy⟩).elim
    have hf_lt : f (x₀, y) < ((g y - (rc : ℝ) : ℝ) : EReal) := ereal_lt_sub_coe_iff.1
      (lt_of_not_ge fun hle ↦ (by simpa [hfx] using hca : (rc : ℝ≥0∞) < _).not_ge
        (EReal.toENNReal_le_iff.2 hle))
    have h_tp : Tendsto (fun n ↦ (x n, y)) atTop (𝓝[Ω ×ˢ D] (x₀, y)) := tendsto_nhdsWithin_iff.2
      ⟨hx_tend.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n ↦ ⟨(hx_mem n).1, hS_sub hy⟩⟩
    have hev : ∀ᶠ n in atTop, (rc : ℝ≥0∞) ≤ ((g y : EReal) - f₀ (x n, y)).toENNReal := by
      filter_upwards [(hf_usc (x₀, y) ⟨hx₀, hS_sub hy⟩ _ hf_lt).filter_mono h_tp] with n hn
      have hfn : f₀ (x n, y) = f (x n, y) := by
        dsimp only [f₀]; rw [ite_eq_left_iff]; exact fun h ↦ (h ⟨Or.inr ⟨n, rfl⟩, hy⟩).elim
      simpa [hfn, ENNReal.ofReal_coe_nnreal] using (EReal.real_coe_toENNReal rc).symm.trans_le
        (EReal.toENNReal_le_toENNReal (ereal_coe_le_sub_iff.2 hn.le))
    exact (le_liminf_of_le (by isBoundedDefault) hev).not_gt hbc
  have h_fatou : ∫⁻ y in S, ((g y : EReal) - f (x₀, y)).toENNReal ∂μ ≤
      liminf (fun n ↦ ∫⁻ y in S, ((g y : EReal) - f (x n, y)).toENNReal ∂μ) atTop := by
    have hD₀ : ∫⁻ y in S, ((g y : EReal) - f₀ (x₀, y)).toENNReal ∂μ =
        ∫⁻ y in S, ((g y : EReal) - f (x₀, y)).toENNReal ∂μ := setLIntegral_congr_fun hS_meas
      fun y hy ↦ by dsimp only [f₀]; rw [ite_eq_left_iff.2 fun h ↦ (h ⟨mem_insert x₀ _, hy⟩).elim]
    have hDn : ∀ n, ∫⁻ y in S, ((g y : EReal) - f₀ (x n, y)).toENNReal ∂μ =
        ∫⁻ y in S, ((g y : EReal) - f (x n, y)).toENNReal ∂μ := fun n ↦ setLIntegral_congr_fun
      hS_meas fun y hy ↦ by
        dsimp only [f₀]; rw [ite_eq_left_iff.2 fun h ↦ (h ⟨Or.inr ⟨n, rfl⟩, hy⟩).elim]
    simpa only [hD₀, hDn] using (lintegral_mono_ae h_liminf_ae).trans (lintegral_liminf_le' fun n ↦
      ((EReal.continuous_coe_iff.2 continuous_id).measurable.comp hgm |>.sub (hf₀m.comp
        ((measurable_const (a := x n)).prodMk fun _ hs ↦ hs))).ereal_toENNReal.aemeasurable)
  cases b with
  | bot => simp at hb
  | top =>
    have h0 := h_eq (x 0) (Or.inr ⟨0, rfl⟩) ▸ hx_ge 0; rw [top_le_iff] at h0
    cases hd : ∫⁻ y in S, ((g y : EReal) - f (x 0, y)).toENNReal ∂μ with
    | top => simp [hd] at h0
    | coe dr => rw [hd, ← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
        max_eq_left (NNReal.coe_nonneg dr), ← EReal.coe_sub] at h0; exact EReal.coe_ne_top _ h0
  | coe rb =>
    have hb_n : ∀ n, rb ≤ ∫ y in S, g y ∂μ ∧ ∫⁻ y in S, ((g y : EReal) - f (x n, y)).toENNReal ∂μ ≤
        ENNReal.ofReal ((∫ y in S, g y ∂μ) - rb) :=
      fun n ↦ ereal_coe_le_sub_coe_iff.1 ((h_eq (x n) (Or.inr ⟨n, rfl⟩)) ▸ hx_ge n)
    exact (show (rb : EReal) ≤ erealSetIntegral (fun y ↦ f (x₀, y)) S μ from by
      rw [h_eq x₀ (mem_insert x₀ _)]
      exact ereal_coe_le_sub_coe_iff.2 ⟨(hb_n 0).1, h_fatou.trans (liminf_le_of_le
        (by isBoundedDefault) fun c hc ↦
          (hc.mono fun n hn ↦ hn.trans (hb_n n).2).exists.choose_spec)⟩).not_gt hb

/-- **Proposition 2.2 (`EReal` local-domination version).** -/
theorem ronkin_parametric_subharmonic_ereal [SFinite μ]
    {f : E₁ × E₂ → EReal} {Ω : Set E₁} {D S : Set E₂} (hS_sub : S ⊆ D) (hS_meas : MeasurableSet S)
    (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (hf_sub : ∀ y ∈ S, IsSubharmonicERealOn (fun x ↦ f (x, y)) Ω)
    (hdom : ∀ K : Set E₁, IsCompact K → K ⊆ Ω →
      ∃ g : E₂ → ℝ, IntegrableOn g S μ ∧ ∀ x ∈ K, ∀ y ∈ S, f (x, y) ≤ (g y : EReal)) :
    IsSubharmonicERealOn (fun x ↦ erealSetIntegral (fun y ↦ f (x, y)) S μ) Ω := by
  classical
  have hf_m : ∀ K : Set E₁, IsCompact K → K ⊆ Ω →
      Measurable (fun p : E₁ × E₂ ↦ if p ∈ K ×ˢ S then f p else ⊥) := fun K hK hK_Ω ↦
    measurable_upperSemicontinuousOn_set (hK.measurableSet.prod hS_meas)
      (hf_usc.mono (prod_mono hK_Ω hS_sub))
  have h_repr : ∀ K : Set E₁, IsCompact K → K ⊆ Ω → ∃ g : E₂ → ℝ, Measurable g ∧
      IntegrableOn g S μ ∧ (∀ᵐ y ∂μ.restrict S, ∀ x ∈ K, f (x, y) ≤ (g y : EReal)) ∧
      ∀ x ∈ K, erealSetIntegral (fun y ↦ f (x, y)) S μ = ((∫ y in S, g y ∂μ : ℝ) : EReal) -
        ((∫⁻ y in S, ((g y : EReal) - f (x, y)).toENNReal ∂μ : ℝ≥0∞) : EReal) := by
    intro K hK hK_Ω; obtain ⟨g₀, hg₀_int, hg₀_le⟩ := hdom K hK hK_Ω
    let g := hg₀_int.aestronglyMeasurable.mk g₀
    have hg_eq : g₀ =ᵐ[μ.restrict S] g := hg₀_int.aestronglyMeasurable.ae_eq_mk
    have h_ae : ∀ᵐ y ∂μ.restrict S, ∀ x ∈ K, f (x, y) ≤ (g y : EReal) := by
      filter_upwards [ae_restrict_mem hS_meas, hg_eq] with y hy heq x hx
      exact heq ▸ hg₀_le x hx y hy
    refine ⟨g, hg₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hg₀_int.congr_fun_ae hg_eq, h_ae, fun x hx ↦ erealSetIntegral_eq_integral_sub_lintegral
        (((hf_m K hK hK_Ω).comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
          (ae_restrict_of_forall_mem hS_meas fun y hy ↦ by
            dsimp only [Function.comp_apply]
            exact ite_eq_left_iff.2 fun h ↦ (h ⟨hx, hy⟩).elim))
        (hg₀_int.congr_fun_ae hg_eq) (h_ae.mono fun _ hy ↦ hy x hx)⟩
  refine ⟨fun x hx ↦ ?_, ronkin_uscOn hS_sub hS_meas hf_usc h_repr, fun x₀ _ r hr hball M hM ↦ ?_⟩
  · obtain ⟨g, _, _, _, h_eq⟩ := h_repr {x} isCompact_singleton (singleton_subset_iff.2 hx)
    dsimp only; rw [h_eq x rfl]
    cases ∫⁻ y in S, ((g y : EReal) - f (x, y)).toENNReal ∂μ with
    | top => simp
    | coe dr => rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
        max_eq_left (NNReal.coe_nonneg dr), ← EReal.coe_sub]; exact EReal.coe_lt_top _
  · obtain ⟨g, hgm, _, hga, h_eq⟩ := h_repr (closedBall x₀ r) (isCompact_closedBall x₀ r) hball
    let I_g : ℝ := ∫ y in S, g y ∂μ; let M₀ : ℝ := max M I_g
    refine forall_ball_deficit_le_of_exists_bound hr
      (fun x hx ↦ (hM x hx).trans (EReal.coe_le_coe_iff.2 (le_max_left M I_g))) ?_ M hM
    let f₀ := fun p : E₁ × E₂ ↦ if p ∈ closedBall x₀ r ×ˢ S then f p else ⊥
    let D_fn : E₁ × E₂ → ℝ≥0∞ := fun p ↦ ((g p.2 : EReal) - f₀ p).toENNReal
    have hD_m : Measurable D_fn := Measurable.ereal_toENNReal (Measurable.sub
      ((EReal.continuous_coe_iff.2 continuous_id).measurable.comp (hgm.comp measurable_snd))
      (hf_m (closedBall x₀ r) (isCompact_closedBall x₀ r) hball))
    have h_ae_sub : ∀ᵐ y ∂μ.restrict S,
        (volume (ball x₀ r))⁻¹ * (∫⁻ x in ball x₀ r, D_fn (x, y)) ≤ D_fn (x₀, y) := by
      filter_upwards [ae_restrict_mem hS_meas, hga] with y hy hy_le
      have hc : ∫⁻ x in ball x₀ r, D_fn (x, y) =
          ∫⁻ x in ball x₀ r, ((g y : EReal) - f (x, y)).toENNReal := setLIntegral_congr_fun
        measurableSet_ball fun x hx ↦ by
          dsimp only [D_fn, f₀]; rw [ite_eq_left_iff.2 fun h ↦
            (h ⟨ball_subset_closedBall hx, hy⟩).elim]
      have h0 : D_fn (x₀, y) = ((g y : EReal) - f (x₀, y)).toENNReal := by
        dsimp only [D_fn, f₀]
        rw [ite_eq_left_iff.2 fun h ↦ (h ⟨mem_closedBall_self hr.le, hy⟩).elim]
      rw [hc, h0]; exact (hf_sub y hy).deficit_lintegral_le (hball (mem_closedBall_self hr.le))
        hr hball fun x hx ↦ hy_le x (ball_subset_closedBall hx)
    have h_sh : ∀ x ∈ closedBall x₀ r,
        ((M₀ : EReal) - erealSetIntegral (fun y ↦ f (x, y)) S μ).toENNReal =
          ENNReal.ofReal (M₀ - I_g) + ∫⁻ y in S, D_fn (x, y) ∂μ := fun x hx ↦ by
      have hc : ∫⁻ y in S, ((g y : EReal) - f (x, y)).toENNReal ∂μ = ∫⁻ y in S, D_fn (x, y) ∂μ :=
        setLIntegral_congr_fun hS_meas fun y hy ↦ by
          dsimp only [D_fn, f₀]; rw [ite_eq_left_iff.2 fun h ↦ (h ⟨hx, hy⟩).elim]
      rw [h_eq x hx, hc]
      cases hd : ∫⁻ y in S, D_fn (x, y) ∂μ with
      | top => simp
      | coe dr => rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal,
          max_eq_left (NNReal.coe_nonneg dr), ← EReal.coe_sub, ← EReal.coe_sub,
          EReal.real_coe_toENNReal, show M₀ - (I_g - (dr : ℝ)) = (M₀ - I_g) + (dr : ℝ) by ring,
          ENNReal.ofReal_add (sub_nonneg.2 (le_max_right M I_g)) (NNReal.coe_nonneg dr),
          ENNReal.ofReal_coe_nnreal]
    rw [setLIntegral_congr_fun measurableSet_ball (fun x hx ↦ h_sh x (ball_subset_closedBall hx)),
      lintegral_add_left measurable_const (fun x ↦ ∫⁻ y in S, D_fn (x, y) ∂μ), setLIntegral_const,
      mul_add, mul_comm (ENNReal.ofReal (M₀ - I_g)), ← mul_assoc,
      ENNReal.inv_mul_cancel (measure_ball_pos volume x₀ hr).ne' measure_ball_lt_top.ne,
      one_mul, h_sh x₀ (mem_closedBall_self hr.le)]
    refine add_le_add le_rfl ?_
    rw [lintegral_lintegral_swap hD_m.aemeasurable,
      ← lintegral_const_mul _ (hD_m.lintegral_prod_left')]
    exact lintegral_mono_ae h_ae_sub

/-- **Proposition 2.2 (compact parameter set `S ⊆ D`).** -/
theorem ronkin_parametric_subharmonic_ereal_of_isCompact [SFinite μ]
    {f : E₁ × E₂ → EReal} {Ω : Set E₁} {D S : Set E₂} (hS_sub : S ⊆ D) (hS_comp : IsCompact S)
    (hS_meas : MeasurableSet S) (hμS : μ S < ⊤) (hf_top : ∀ x ∈ Ω, ∀ y ∈ S, f (x, y) < ⊤)
    (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (hf_sub : ∀ y ∈ S, IsSubharmonicERealOn (fun x ↦ f (x, y)) Ω) :
    IsSubharmonicERealOn (fun x ↦ erealSetIntegral (fun y ↦ f (x, y)) S μ) Ω :=
  ronkin_parametric_subharmonic_ereal hS_sub hS_meas hf_usc hf_sub fun K hK hK_Ω ↦
    let ⟨M, hM⟩ := exists_real_upper_bound_of_usc (hK.prod hS_comp)
      (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hf_top x (hK_Ω hx) y hy) (hf_usc.mono (prod_mono hK_Ω hS_sub))
    ⟨fun _ ↦ M, integrableOn_const hμS.ne, fun x hx y hy ↦ hM (x, y) ⟨hx, hy⟩⟩

/-- **Proposition 2.2 (real-valued version).** -/
theorem ronkin_parametric_subharmonic [SFinite μ]
    {f : E₁ × E₂ → ℝ} {Ω : Set E₁} {D S : Set E₂} (hS_sub : S ⊆ D) (hS_meas : MeasurableSet S)
    (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (hf_sub : ∀ y ∈ S, IsSubharmonicERealOn (fun x ↦ (f (x, y) : EReal)) Ω)
    (hf_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ f (x, y)) S μ)
    (hdom : ∀ K : Set E₁, IsCompact K → K ⊆ Ω →
      ∃ g : E₂ → ℝ, IntegrableOn g S μ ∧ ∀ x ∈ K, ∀ y ∈ S, f (x, y) ≤ g y) :
    IsSubharmonicERealOn (fun x ↦ ((∫ y in S, f (x, y) ∂μ : ℝ) : EReal)) Ω :=
  (ronkin_parametric_subharmonic_ereal hS_sub hS_meas
      (continuous_coe_real_ereal.comp_upperSemicontinuousOn hf_usc
        fun _ _ h ↦ EReal.coe_le_coe_iff.2 h) hf_sub fun K hK hK_Ω ↦
      let ⟨g, hg, hle⟩ := hdom K hK hK_Ω
      ⟨g, hg, fun x hx y hy ↦ EReal.coe_le_coe_iff.2 (hle x hx y hy)⟩).congr
    fun x hx ↦ erealSetIntegral_eq_integral_of_integrableOn (hf_int x hx)

/-- **Proposition 2.2 (log-subharmonic and compact log-subharmonic versions).** -/
theorem ronkin_parametric_logSubharmonic [SFinite μ]
    {f : E₁ × E₂ → ℝ} {Ω : Set E₁} {D S : Set E₂} (hΩ : IsOpen Ω) (hS_sub : S ⊆ D)
    (hS_meas : MeasurableSet S) (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (hf_log : ∀ y ∈ S, IsLogSubharmonicOn (fun x ↦ f (x, y)) Ω)
    (hf_int : ∀ x ∈ Ω, IntegrableOn (fun y ↦ f (x, y)) S μ)
    (hdom : ∀ K : Set E₁, IsCompact K → K ⊆ Ω →
      ∃ g : E₂ → ℝ, IntegrableOn g S μ ∧ ∀ x ∈ K, ∀ y ∈ S, f (x, y) ≤ g y) :
    IsLogSubharmonicOn (fun x ↦ ∫ y in S, f (x, y) ∂μ) Ω := by
  rw [isLogSubharmonicOn_iff_forall_exp_inner_subharmonic hΩ]
  have hsub_exp : ∀ a : E₁, IsSubharmonicERealOn
      (fun x ↦ ((Real.exp ⟪a, x⟫_ℝ * ∫ y in S, f (x, y) ∂μ : ℝ) : EReal)) Ω := fun a ↦ by
    have h_usc_a : UpperSemicontinuousOn (fun p : E₁ × E₂ ↦ Real.exp ⟪a, p.1⟫_ℝ * f p)
        (Ω ×ˢ S) := fun p₀ hp₀ b hb ↦ by
      let c₀ := Real.exp ⟪a, p₀.1⟫_ℝ; have hc₀ : 0 < c₀ := Real.exp_pos _
      let m₁ := f p₀ + (b - c₀ * f p₀) / (2 * c₀)
      have hm₁ : 0 < m₁ := add_pos_of_nonneg_of_pos ((hf_log p₀.2 hp₀.2).nonneg hp₀.1)
        (div_pos (sub_pos.2 hb) (mul_pos zero_lt_two hc₀))
      have heq : c₀ * m₁ = (c₀ * f p₀ + b) / 2 := by dsimp [m₁]; field_simp [hc₀.ne']; ring
      filter_upwards [((Real.continuous_exp.comp
          ((innerSL ℝ a).continuous.comp continuous_fst)).continuousWithinAt).tendsto.eventually
          (Iio_mem_nhds (show (Real.exp ∘ ⇑(innerSL ℝ a) ∘ Prod.fst) p₀ < (c₀ + b / m₁) / 2 from
            by dsimp only at hb; change c₀ < (c₀ + b / m₁) / 2
               have : c₀ < b / m₁ := (lt_div_iff₀ hm₁).2 (by rw [heq]; linarith); linarith)),
        (hf_usc.mono (prod_mono Subset.rfl hS_sub)) p₀ hp₀ m₁
          (by dsimp [m₁]; linarith [div_pos (sub_pos.2 hb) (mul_pos zero_lt_two hc₀)])] with p
          hp1 hp2
      have : c₀ < b / m₁ := (lt_div_iff₀ hm₁).2 (by linarith)
      calc Real.exp ⟪a, p.1⟫_ℝ * f p ≤ Real.exp ⟪a, p.1⟫_ℝ * m₁ :=
            mul_le_mul_of_nonneg_left hp2.le (Real.exp_pos _).le
        _ < ((c₀ + b / m₁) / 2) * m₁ := mul_lt_mul_of_pos_right hp1 hm₁
        _ < (b / m₁) * m₁ := mul_lt_mul_of_pos_right (by linarith) hm₁
        _ = b := div_mul_cancel₀ b hm₁.ne'
    have h_dom_a : ∀ K : Set E₁, IsCompact K → K ⊆ Ω → ∃ g : E₂ → ℝ, IntegrableOn g S μ ∧
        ∀ x ∈ K, ∀ y ∈ S, Real.exp ⟪a, x⟫_ℝ * f (x, y) ≤ g y := fun K hK hK_Ω ↦ by
      obtain ⟨g, hg, hle⟩ := hdom K hK hK_Ω; rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨fun _ ↦ 0, integrableOn_zero, fun _ hx ↦ hx.elim⟩
      · obtain ⟨x₁, _, hx₁⟩ := hK.exists_isMaxOn hKne
          (Real.continuous_exp.comp (innerSL ℝ a).continuous).continuousOn
        exact ⟨fun y ↦ Real.exp ⟪a, x₁⟫_ℝ * max (g y) 0, (hg.sup integrableOn_zero).const_mul _,
          fun x hx y hy ↦ (mul_le_mul_of_nonneg_left ((hle x hx y hy).trans (le_max_left _ _))
            (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right (isMaxOn_iff.1 hx₁ x hx)
              (le_max_right _ _))⟩
    exact (ronkin_parametric_subharmonic (f := fun p : E₁ × E₂ ↦ Real.exp ⟪a, p.1⟫_ℝ * f p)
      Subset.rfl hS_meas h_usc_a (fun y hy ↦
        ((isLogSubharmonicOn_iff_forall_exp_inner_subharmonic hΩ).1 (hf_log y hy)).2.2 a)
      (fun x hx ↦ (hf_int x hx).const_mul (Real.exp ⟪a, x⟫_ℝ)) h_dom_a).congr
      fun x _ ↦ by dsimp only; rw [integral_const_mul]
  refine ⟨fun x hx ↦ setIntegral_nonneg hS_meas fun y hy ↦ (hf_log y hy).nonneg hx,
    fun x hx b hb ↦ ?_, hsub_exp⟩
  filter_upwards [(hsub_exp 0).upperSemicontinuousOn x hx (b : EReal)
    (by simpa [inner_zero_left] using EReal.coe_lt_coe_iff.2 hb)] with y hy
  simpa using EReal.coe_lt_coe_iff.1 hy

theorem ronkin_parametric_logSubharmonic_of_isCompact [SFinite μ]
    {f : E₁ × E₂ → ℝ} {Ω : Set E₁} {D S : Set E₂} (hΩ : IsOpen Ω) (hS_sub : S ⊆ D)
    (hS_comp : IsCompact S) (hS_meas : MeasurableSet S) (hμS : μ S < ⊤)
    (hf_usc : UpperSemicontinuousOn f (Ω ×ˢ D))
    (hf_log : ∀ y ∈ S, IsLogSubharmonicOn (fun x ↦ f (x, y)) Ω)
    (hf_meas : ∀ x ∈ Ω, AEStronglyMeasurable (fun y ↦ f (x, y)) (μ.restrict S)) :
    IsLogSubharmonicOn (fun x ↦ ∫ y in S, f (x, y) ∂μ) Ω :=
  ronkin_parametric_logSubharmonic hΩ hS_sub hS_meas hf_usc hf_log (fun x hx ↦
    let ⟨M, hM⟩ := exists_real_upper_bound_of_usc (isCompact_singleton.prod hS_comp)
      (fun _ _ ↦ EReal.coe_lt_top _) ((continuous_coe_real_ereal.comp_upperSemicontinuousOn hf_usc
        fun _ _ h ↦ EReal.coe_le_coe_iff.2 h).mono (prod_mono (singleton_subset_iff.2 hx) hS_sub))
    (integrableOn_const hμS.ne (C := max M 0)).mono' (hf_meas x hx)
      (ae_restrict_of_forall_mem hS_meas fun y hy ↦ by
        rw [Real.norm_of_nonneg ((hf_log y hy).nonneg hx)]
        exact (EReal.coe_le_coe_iff.1 (hM (x, y) ⟨rfl, hy⟩)).trans (le_max_left _ _)))
    fun K hK hK_Ω ↦
      let ⟨M, hM⟩ := exists_real_upper_bound_of_usc (hK.prod hS_comp)
        (fun _ _ ↦ EReal.coe_lt_top _) ((continuous_coe_real_ereal.comp_upperSemicontinuousOn hf_usc
          fun _ _ h ↦ EReal.coe_le_coe_iff.2 h).mono (prod_mono hK_Ω hS_sub))
      ⟨fun _ ↦ M, integrableOn_const hμS.ne,
        fun x hx y hy ↦ EReal.coe_le_coe_iff.1 (hM (x, y) ⟨hx, hy⟩)⟩
end Parametric

/-- Explicit kernel `f(z, y) = 1 + ‖z‖² / y` refuting Proposition 2.2 on
`Ω = ball (0 : ℂ) 1` and `Δ = E = Ioo (0 : ℝ) 1` without local upper domination or compactness. -/
def ronkinCounterexampleFn (p : ℂ × ℝ) : ℝ := 1 + ‖p.1‖ ^ 2 / p.2

theorem ronkinCounterexampleFn_def (p : ℂ × ℝ) :
    ronkinCounterexampleFn p = 1 + ‖p.1‖ ^ 2 / p.2 := rfl

@[simp, grind =] theorem ronkinCounterexampleFn_apply (z : ℂ) (y : ℝ) :
    ronkinCounterexampleFn (z, y) = 1 + ‖z‖ ^ 2 / y := rfl

/-- Non-vacuity witness for Proposition 2.2: `Ω = ball (0 : ℂ) 1` and
`Δ = E = Ioo (0 : ℝ) 1` are open connected domains with `volume E = 1 < ⊤`, `ronkinCounterexampleFn`
is upper semicontinuous on `Ω ×ˢ Δ`, and `z ↦ ronkinCounterexampleFn (z, y)` is both logarithmically
subharmonic and subharmonic on `Ω` for every `y ∈ E`. -/
theorem ronkin_counterexample_nonvacuous :
    IsOpen (ball (0 : ℂ) 1) ∧ IsPreconnected (ball (0 : ℂ) 1) ∧
      IsOpen (Ioo (0 : ℝ) 1) ∧ IsPreconnected (Ioo (0 : ℝ) 1) ∧
      MeasurableSet (Ioo (0 : ℝ) 1) ∧ volume (Ioo (0 : ℝ) 1) < ⊤ ∧
      UpperSemicontinuousOn ronkinCounterexampleFn (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
      ∀ y ∈ Ioo (0 : ℝ) 1,
        IsLogSubharmonicOn (fun z ↦ ronkinCounterexampleFn (z, y)) (ball (0 : ℂ) 1) ∧
        IsSubharmonicERealOn (fun z ↦ (ronkinCounterexampleFn (z, y) : EReal))
          (ball (0 : ℂ) 1) := by
  refine ⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected, isOpen_Ioo, isPreconnected_Ioo,
    measurableSet_Ioo, by simp, ?_, fun y hy ↦ ?_⟩
  · refine ContinuousOn.upperSemicontinuousOn (continuousOn_const.add ?_)
    exact ((continuous_norm.comp continuous_fst).pow 2).continuousOn.div
      continuous_snd.continuousOn fun p hp ↦ hp.2.1.ne'
  · have hlog : IsLogSubharmonicOn (fun z : ℂ ↦ 1 + ‖z‖ ^ 2 / y) (ball (0 : ℂ) 1) := by
      have hc : IsLogSubharmonicOn (fun _ : ℂ ↦ (1 : ℝ)) (ball (0 : ℂ) 1) :=
        isLogSubharmonicOn_const zero_le_one _
      have hq : IsLogSubharmonicOn
          (fun z : ℂ ↦ ‖(Real.sqrt y⁻¹ : ℂ) * z‖ ^ (2 : ℝ)) (ball (0 : ℂ) 1) :=
        isLogSubharmonicOn_norm_rpow_holomorphic isOpen_ball
          (differentiable_id.const_mul (Real.sqrt y⁻¹ : ℂ)).differentiableOn two_pos
      refine (hc.add isOpen_ball hq).congr fun z _ ↦ ?_
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        mul_pow, Real.sq_sqrt (inv_nonneg.2 hy.1.le), inv_mul_eq_div]
    exact ⟨hlog, hlog.isSubharmonicERealOn⟩

/-- Non-integrability of `y ↦ 1 + ‖z‖² / y` on `(0, 1)` for every `z ≠ 0`. -/
theorem ronkin_counterexample_integrableOn_false {z : ℂ} (hz : z ≠ 0) :
    ¬ IntegrableOn (fun y : ℝ ↦ 1 + ‖z‖ ^ 2 / y) (Ioo 0 1) := fun hint ↦ by
  have hinv : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioo 0 1) :=
    ((hint.sub (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ))
      (Ioo 0 1))).const_mul ((‖z‖ ^ 2)⁻¹)).congr (ae_restrict_of_forall_mem measurableSet_Ioo
        fun y _ ↦ show (‖z‖ ^ 2)⁻¹ * (1 + ‖z‖ ^ 2 / y - 1) = y⁻¹ by
          field_simp [(norm_pos_iff.2 hz).ne']; ring)
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hinv
  exact intervalIntegrable_inv_iff.not.2 (by simp) hinv

/-- At `z = 0`, the non-totalized integral `erealSetIntegral` of `ronkinCounterexampleFn` is `1`. -/
theorem ronkin_counterexample_erealSetIntegral_zero :
    erealSetIntegral (fun y ↦ (ronkinCounterexampleFn (0, y) : EReal)) (Ioo (0 : ℝ) 1) volume =
      1 := by
  have hcongr : EqOn (fun y : ℝ ↦ (ronkinCounterexampleFn (0, y) : EReal))
      (fun _ ↦ ((1 : ℝ) : EReal)) (Ioo 0 1) := fun y _ ↦ by simp
  rw [erealSetIntegral_apply, setLIntegral_congr_fun measurableSet_Ioo
    (fun y hy ↦ congrArg EReal.toENNReal (hcongr hy)),
    setLIntegral_congr_fun measurableSet_Ioo
      (fun y hy ↦ congrArg (fun t : EReal ↦ (-t).toENNReal) (hcongr hy))]
  simp [Real.volume_Ioo]

/-- For every `z ≠ 0`, the non-totalized integral `erealSetIntegral` of `ronkinCounterexampleFn` on
`(0, 1)` is `⊤` (`+∞`), independent of Bochner junk-value conventions. -/
theorem ronkin_counterexample_erealSetIntegral_eq_top {z : ℂ} (hz : z ≠ 0) :
    erealSetIntegral (fun y ↦ (ronkinCounterexampleFn (z, y) : EReal)) (Ioo (0 : ℝ) 1) volume =
      ⊤ := by
  have hnn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ ronkinCounterexampleFn (z, y) := fun y hy ↦ by
    have hy0 : 0 < y := hy.1
    dsimp only [ronkinCounterexampleFn_apply]; positivity
  have hneg0 :
      ∫⁻ y in Ioo (0 : ℝ) 1, (-(ronkinCounterexampleFn (z, y) : EReal)).toENNReal = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans lintegral_zero
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal,
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hnn y hy))]
  have hpos_top :
      ∫⁻ y in Ioo (0 : ℝ) 1, ((ronkinCounterexampleFn (z, y) : EReal)).toENNReal = ⊤ := by
    by_contra hlt
    refine ronkin_counterexample_integrableOn_false hz ⟨?_, ?_⟩
    · exact ContinuousOn.aestronglyMeasurable (continuousOn_const.add
        (continuousOn_const.div continuousOn_id fun y hy ↦ hy.1.ne')) measurableSet_Ioo
    · refine (lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo
        fun y hy ↦ ?_)).trans_lt (lt_top_iff_ne_top.2 hlt)
      change ‖ronkinCounterexampleFn (z, y)‖ₑ = ((ronkinCounterexampleFn (z, y) : EReal)).toENNReal
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn y hy), EReal.real_coe_toENNReal]
  rw [erealSetIntegral_apply, hpos_top, hneg0]; simp

/-- **Counterexample to unguarded Proposition 2.2:** on `Ω = ball (0 : ℂ) 1` and
`Δ = E = Ioo (0 : ℝ) 1`, the non-totalized integral `z ↦ ∫_E f(z, y) dμ(y)` takes the value `⊤` on
`Ω \ {0}` (`1` at `0`), so it is NOT subharmonic on `Ω`. -/
theorem ronkin_counterexample_not_subharmonic_ereal :
    ¬ IsSubharmonicERealOn
      (fun z : ℂ ↦ erealSetIntegral (fun y ↦ (ronkinCounterexampleFn (z, y) : EReal))
        (Ioo (0 : ℝ) 1) volume) (ball (0 : ℂ) 1) := fun hsub ↦ by
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hlt := hsub.lt_top hmem
  rw [ronkin_counterexample_erealSetIntegral_eq_top hne] at hlt
  exact lt_irrefl ⊤ hlt

end Ronkin

section Vitali

/-- Equivalence between `UnifIntegrable h 1 μ` and `(ε, δ)` uniform absolute continuity. -/
theorem unifIntegrable_one_iff_eps_delta {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {h : ι → α → E} {μ : Measure α}
    (hh : ∀ i, AEStronglyMeasurable (h i) μ) :
    UnifIntegrable h 1 μ ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n (s : Set α),
      MeasurableSet s → μ s ≤ ENNReal.ofReal δ → ∫⁻ x in s, ‖h n x‖ₑ ∂μ ≤ ENNReal.ofReal ε := by
  rw [unifIntegrable_iff]; refine ⟨fun hui ε hε ↦ ?_, fun hεδ ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδ_le⟩ := hui (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    rcases eq_or_ne δ ⊤ with rfl | hδ_top
    · exact ⟨1, one_pos, fun n s _ _ ↦ by
        simpa [eLpNorm_one_eq_lintegral_eNorm ((hh n).restrict)] using hδ_le n s le_top⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' hδ_top, fun n s _ hs ↦ by
        simpa [eLpNorm_one_eq_lintegral_eNorm ((hh n).restrict)] using
          hδ_le n s (hs.trans_eq (ENNReal.ofReal_toReal hδ_top))⟩
  · by_cases hε_top : ε = ⊤; · subst hε_top; exact ⟨1, one_pos, fun _ _ _ ↦ le_top⟩
    obtain ⟨δ, hδ, hδ_le⟩ := hεδ ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
    refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.2 hδ, fun n s hs ↦ ?_⟩
    rw [eLpNorm_one_eq_lintegral_eNorm ((hh n).restrict), ← ENNReal.ofReal_toReal hε_top]
    exact (lintegral_mono_set (subset_toMeasurable μ s)).trans (hδ_le n (toMeasurable μ s)
      (measurableSet_toMeasurable μ s) (by rwa [measure_toMeasurable]))

/-- A uniformly integrable a.e.-convergent sequence on a finite measure space is integrable. -/
theorem integrable_of_unifIntegrable_of_tendsto_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E} {g : α → E}
    (hh_int : ∀ n, Integrable (h n) μ) (hh_ui : UnifIntegrable h 1 μ)
    (hg_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) : Integrable g μ := by
  have hmg := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hh_int n).aestronglyMeasurable) hg_tend
  obtain ⟨δ, hδ, hδ_le⟩ := unifIntegrable_iff.1 hh_ui 1 one_pos
  obtain ⟨t, htm, htl, htu⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' (fun n ↦ (hh_int n).aestronglyMeasurable) hg_tend hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 htu 1 one_pos)
  have h_compl : IntegrableOn g tᶜ μ := (integrable_norm_iff hmg.restrict).1
    ((((hh_int N).norm.integrableOn.add (integrableOn_const (C := (1 : ℝ))
      (measure_lt_top μ tᶜ).ne))).mono' hmg.norm.restrict
      (ae_restrict_of_forall_mem htm.compl fun x hx ↦ by
        have hd : ‖g x - h N x‖ ≤ 1 := by simpa [dist_eq_norm] using (hN N le_rfl x hx).le
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (by simpa using (norm_add_le (g x - h N x) (h N x)).trans (by linarith) :
          ‖g x‖ ≤ ‖h N x‖ + 1)))
  have h_t : IntegrableOn g t μ := ⟨hmg.restrict, by
    have h_en : ∀ᵐ x ∂μ.restrict t, ‖g x‖ₑ ≤ liminf (fun n ↦ ‖h n x‖ₑ) atTop :=
      (ae_restrict_of_ae hg_tend).mono fun _ hx ↦
        (continuous_eNorm.continuousAt.tendsto.comp hx).liminf_eq.ge
    have h_f : ∫⁻ x in t, ‖g x‖ₑ ∂μ ≤ liminf (fun n ↦ ∫⁻ x in t, ‖h n x‖ₑ ∂μ) atTop :=
      (lintegral_mono_ae h_en).trans
        (lintegral_liminf_le' fun n ↦ (hh_int n).aestronglyMeasurable.restrict.eNorm)
    exact (h_f.trans (liminf_le_of_le (by isBoundedDefault) fun c hc ↦
      (hc.mono fun n hn ↦ hn.trans (by
        simpa [eLpNorm_one_eq_lintegral_eNorm ((hh_int n).aestronglyMeasurable.restrict)] using
          hδ_le n t htl)).exists.choose_spec)).trans_lt ENNReal.one_lt_top⟩
  rw [← integrableOn_univ, ← union_compl_self t]; exact integrableOn_union.2 ⟨h_t, h_compl⟩

/-- **Vitali Convergence Theorem (`L¹` / `∫ ‖hₙ - g‖ → 0`, `∫ ‖hₙ‖ → ∫ ‖g‖`, `∫ hₙ → ∫ g`).** -/
theorem vitali_tendsto_integral_norm_sub {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E} {g : α → E}
    (hh_int : ∀ n, Integrable (h n) μ) (hh_ui : UnifIntegrable h 1 μ)
    (hg_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, ‖h n x - g x‖ ∂μ) atTop (𝓝 0) := by
  have hg := integrable_of_unifIntegrable_of_tendsto_ae hh_int hh_ui hg_tend
  have h_lp := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n ↦ (hh_int n).aestronglyMeasurable) (memLp_one_iff_integrable.2 hg) hh_ui hg_tend
  simp_rw [fun n ↦ show ∫ x, ‖h n x - g x‖ ∂μ = (eLpNorm (h n - g) 1 μ).toReal from by
    have hm := ((hh_int n).sub hg).aestronglyMeasurable; change ∫ x, ‖(h n - g) x‖ ∂μ = _
    rw [eLpNorm_one_eq_lintegral_eNorm hm, integral_norm_eq_lintegral_eNorm hm]]
  exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_lp).congr (by simp)

theorem vitali_tendsto_integral_norm {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E} {g : α → E}
    (hh_int : ∀ n, Integrable (h n) μ) (hh_ui : UnifIntegrable h 1 μ)
    (hg_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, ‖h n x‖ ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ∂μ)) := by
  have hg := integrable_of_unifIntegrable_of_tendsto_ae hh_int hh_ui hg_tend
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (vitali_tendsto_integral_norm_sub hh_int hh_ui hg_tend))
  rw [← integral_sub (hh_int n).norm hg.norm]
  exact (norm_integral_le_integral_norm _).trans (integral_mono ((hh_int n).norm.sub hg.norm).norm
    ((hh_int n).sub hg).norm fun x ↦ by simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le _ _)

theorem vitali_tendsto_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → E} {g : α → E}
    (hh_int : ∀ n, Integrable (h n) μ) (hh_ui : UnifIntegrable h 1 μ)
    (hg_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, h n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hg := integrable_of_unifIntegrable_of_tendsto_ae hh_int hh_ui hg_tend
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (vitali_tendsto_integral_norm_sub hh_int hh_ui hg_tend))
  rw [← integral_sub (hh_int n) hg]; exact norm_integral_le_integral_norm _

theorem unifIntegrable_of_dominated {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {h : ι → α → E} {F : α → ℝ} (hh : ∀ i, AEStronglyMeasurable (h i) μ)
    (hF : Integrable F μ) (hdom : ∀ i, ∀ᵐ x ∂μ, ‖h i x‖ ≤ F x) : UnifIntegrable h 1 μ := by
  refine unifIntegrable_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_le⟩ := unifIntegrable_iff.1
    (unifIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hF)) ε hε
  exact ⟨δ, hδ, fun i s hs ↦
    (eLpNorm_mono_ae_real (hh i).restrict (ae_restrict_of_ae (hdom i))).trans (hδ_le () s hs)⟩

/-- **De la Vallée Poussin `Lᵖ` (`1 < p`) uniform integrability criterion** repairing the final
sentence of Theorem 2.4 (`Vitali`): uniform boundedness of `∫⁻ ‖hᵢ‖ₑ ^ p ∂μ` for `1 < p` implies
`UnifIntegrable h 1 μ`. -/
theorem unifIntegrable_of_lintegral_rpow_le {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {h : ι → α → E} {p : ℝ} {M : ℝ≥0∞}
    (hp : 1 < p) (hM : M < ⊤) (hh : ∀ i, AEStronglyMeasurable (h i) μ)
    (hbdd : ∀ i, ∫⁻ x, ‖h i x‖ₑ ^ p ∂μ ≤ M) : UnifIntegrable h 1 μ := by
  refine (unifIntegrable_one_iff_eps_delta hh).2 fun ε hε ↦ ?_
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  let K : ℝ := (2 * (M.toReal + 1) / ε) ^ ((p - 1)⁻¹) + 1
  have hK_rpow_pos : 0 < (2 * (M.toReal + 1) / ε) ^ ((p - 1)⁻¹) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hK_pos : 1 < K := by dsimp [K]; linarith
  have hK0 : 0 < K := zero_lt_one.trans hK_pos
  have hK_pow : 2 * (M.toReal + 1) / ε ≤ K ^ (p - 1) := by
    calc 2 * (M.toReal + 1) / ε
        = ((2 * (M.toReal + 1) / ε) ^ (p - 1)⁻¹) ^ (p - 1) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp1.ne', Real.rpow_one]
      _ ≤ K ^ (p - 1) := Real.rpow_le_rpow (by positivity) (by dsimp [K]; linarith) hp1.le
  have htail : ENNReal.ofReal (K ^ (-(p - 1))) * M ≤ ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg hK0.le]
    have h1 : (K ^ (p - 1))⁻¹ * (M.toReal + 1) ≤ ε / 2 := by
      have hkp : 0 < K ^ (p - 1) := Real.rpow_pos_of_pos hK0 _
      rw [inv_mul_le_iff₀ hkp]
      have h2 := (mul_le_mul_of_nonneg_right hK_pow (by positivity : 0 ≤ ε / 2))
      have h3 : (2 * (M.toReal + 1) / ε) * (ε / 2) = M.toReal + 1 := by field_simp
      linarith
    nlinarith [Real.rpow_pos_of_pos hK0 (p - 1), ENNReal.toReal_nonneg (a := M)]
  refine ⟨ε / (2 * K), div_pos hε (by positivity), fun i s hs hμs ↦ ?_⟩
  have hpt : ∀ x, ‖h i x‖ₑ ≤
      ENNReal.ofReal K + ENNReal.ofReal (K ^ (-(p - 1))) * ‖h i x‖ₑ ^ p := fun x ↦ by
    rcases le_or_gt ‖h i x‖ₑ (ENNReal.ofReal K) with hle | hgt
    · exact hle.trans le_self_add
    · refine le_add_of_le_right ?_
      have hx0 : ‖h i x‖ₑ ≠ 0 := (lt_trans (ENNReal.ofReal_pos.2 hK0) hgt).ne'
      rcases eq_or_ne ‖h i x‖ₑ ⊤ with htop | hfin
      · rw [htop, ENNReal.top_rpow_of_pos (zero_lt_one.trans hp),
          ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hK0 _)).ne']
      · have hmul : ENNReal.ofReal (K ^ (p - 1)) * ‖h i x‖ₑ ≤ ‖h i x‖ₑ ^ p := by
          calc ENNReal.ofReal (K ^ (p - 1)) * ‖h i x‖ₑ
              = (ENNReal.ofReal K) ^ (p - 1) * ‖h i x‖ₑ ^ (1 : ℝ) := by
                rw [ENNReal.ofReal_rpow_of_pos hK0, ENNReal.rpow_one]
            _ ≤ ‖h i x‖ₑ ^ (p - 1) * ‖h i x‖ₑ ^ (1 : ℝ) := by gcongr
            _ = ‖h i x‖ₑ ^ p := by
                rw [← ENNReal.rpow_add (p - 1) 1 hx0 hfin, sub_add_cancel]
        calc ‖h i x‖ₑ = ENNReal.ofReal (K ^ (-(p - 1))) *
              (ENNReal.ofReal (K ^ (p - 1)) * ‖h i x‖ₑ) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK0.le _),
                  ← Real.rpow_add hK0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal (K ^ (-(p - 1))) * ‖h i x‖ₑ ^ p := by gcongr
  have hm_pow : AEMeasurable (fun x ↦ ‖h i x‖ₑ ^ p) (μ.restrict s) :=
    (hh i).restrict.eNorm.pow_const p
  calc ∫⁻ x in s, ‖h i x‖ₑ ∂μ
      ≤ ∫⁻ x in s, (ENNReal.ofReal K + ENNReal.ofReal (K ^ (-(p - 1))) * ‖h i x‖ₑ ^ p) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal K * μ s +
          ENNReal.ofReal (K ^ (-(p - 1))) * ∫⁻ x in s, ‖h i x‖ₑ ^ p ∂μ := by
        rw [lintegral_add_left' aemeasurable_const, setLIntegral_const,
          lintegral_const_mul'' _ hm_pow]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (ε / (2 * K)) +
          ENNReal.ofReal (K ^ (-(p - 1))) * M := by
        gcongr
        exact (setLIntegral_le_lintegral s _).trans (hbdd i)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        refine add_le_add ?_ htail
        rw [← ENNReal.ofReal_mul hK0.le]
        exact ENNReal.ofReal_le_ofReal (by field_simp [hK0.ne']; exact le_rfl)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Counterexample refuting `L¹`-boundedness sufficiency in Theorem 2.4 (`Vitali`).** -/
def vitaliSpike (n : ℕ) (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ then (n : ℝ) + 1 else 0
theorem vitaliSpike_def (n : ℕ) (x : ℝ) :
    vitaliSpike n x = if 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ then (n : ℝ) + 1 else 0 := rfl
@[simp, grind =] theorem vitaliSpike_apply (n : ℕ) (x : ℝ) :
    vitaliSpike n x = if 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ then (n : ℝ) + 1 else 0 := rfl
private lemma vitali_ioc_sub_icc (n : ℕ) : Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹ ⊆ Icc (0 : ℝ) 1 :=
  fun _ ⟨h0, h1⟩ ↦
    ⟨h0.le, h1.trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
theorem integrable_vitaliSpike (n : ℕ) : IntegrableOn (vitaliSpike n) (Icc (0 : ℝ) 1) :=
  ((integrableOn_const (C := (n : ℝ) + 1) measure_Icc_lt_top.ne).indicator
    measurableSet_Ioc).congr_fun ((fun x _ ↦ by by_cases hx : 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹ <;>
      simp [vitaliSpike, hx]) : EqOn ((Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator
        fun _ ↦ (n : ℝ) + 1) (vitaliSpike n) (Icc 0 1)) measurableSet_Icc
theorem integral_norm_vitaliSpike (n : ℕ) : ∫ x in Icc (0 : ℝ) 1, ‖vitaliSpike n x‖ = 1 := by
  have h_eq : EqOn (fun x ↦ ‖vitaliSpike n x‖)
      ((Ioc (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator fun _ ↦ (n : ℝ) + 1) (Icc 0 1) := fun x _ ↦ by
    by_cases hx : 0 < x ∧ x ≤ ((n : ℝ) + 1)⁻¹
    · simp [vitaliSpike, hx, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    · simp [vitaliSpike, hx]
  rw [setIntegral_congr_fun measurableSet_Icc h_eq, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (vitali_ioc_sub_icc n), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le (by positivity), sub_zero, inv_mul_cancel₀ (by positivity)]
theorem tendsto_vitaliSpike_zero (x : ℝ) : Tendsto (fun n ↦ vitaliSpike n x) atTop (𝓝 0) := by
  by_cases hx : 0 < x
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hlt : ((n : ℝ) + 1)⁻¹ < x := (inv_anti₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1 : (N : ℝ) + 1 ≤ n + 1)).trans_lt
      (by simpa [one_div] using hN)
    simp [vitaliSpike, not_le.2 hlt]
  · exact tendsto_const_nhds.congr fun n ↦ by simp [vitaliSpike, hx]
theorem not_unifIntegrable_vitaliSpike :
    ¬ UnifIntegrable vitaliSpike 1 (volume.restrict (Icc (0 : ℝ) 1)) := by
  intro hui
  obtain ⟨δ, hδ, hδ_le⟩ := (unifIntegrable_one_iff_eps_delta fun n ↦
    (integrable_vitaliSpike n).aestronglyMeasurable).1 hui (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; let s : Set ℝ := Ioc 0 ((n : ℝ) + 1)⁻¹
  have hμs : (volume.restrict (Icc (0 : ℝ) 1)) s ≤ ENNReal.ofReal δ := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 (vitali_ioc_sub_icc n),
      Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hn.le)
  have h_val : ∫⁻ x in s, ‖vitaliSpike n x‖ₑ ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 (vitali_ioc_sub_icc n)]
    have hcongr : EqOn (fun x ↦ ‖vitaliSpike n x‖ₑ) (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1)) s :=
      fun x hx ↦ by
        change ‖vitaliSpike n x‖ₑ = ENNReal.ofReal ((n : ℝ) + 1)
        rw [show vitaliSpike n x = (n : ℝ) + 1 from by simp [vitaliSpike, hx.1, hx.2],
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have := ENNReal.toReal_le_of_le_ofReal (by norm_num) (h_val ▸ hδ_le n s measurableSet_Ioc hμs)
  norm_num at this
theorem not_tendsto_integral_norm_vitaliSpike :
    ¬ Tendsto (fun n ↦ ∫ x in Icc (0 : ℝ) 1, ‖vitaliSpike n x‖) atTop (𝓝 0) := fun ht ↦ by
  simp_rw [integral_norm_vitaliSpike] at ht; exact one_ne_zero (tendsto_const_nhds_iff.1 ht)

/-- Complex-valued `Vitali` spike matching `hₙ : X → ℂ` in Theorem 2.4 (`main.tex:655-664`). -/
def vitaliSpikeComplex (n : ℕ) (x : ℝ) : ℂ := (vitaliSpike n x : ℂ)

theorem vitaliSpikeComplex_def (n : ℕ) (x : ℝ) :
    vitaliSpikeComplex n x = (vitaliSpike n x : ℂ) := rfl

@[simp, grind =] theorem vitaliSpikeComplex_apply (n : ℕ) (x : ℝ) :
    vitaliSpikeComplex n x = (vitaliSpike n x : ℂ) := rfl

/-- Non-vacuity witness for the final sentence of Theorem 2.4 (`Vitali`): on `X = Icc (0 : ℝ) 1`
with finite Lebesgue measure `1`, `vitaliSpikeComplex` is `ℂ`-valued, integrable, satisfies
`∫ ‖vitaliSpikeComplex n‖ = 1` for all `n`, and converges to `0` everywhere. -/
theorem vitaliSpikeComplex_nonvacuous :
    volume (Icc (0 : ℝ) 1) < ⊤ ∧
      (∀ n, IntegrableOn (vitaliSpikeComplex n) (Icc (0 : ℝ) 1)) ∧
      (∀ n, ∫ x in Icc (0 : ℝ) 1, ‖vitaliSpikeComplex n x‖ = 1) ∧
      ∀ x, Tendsto (fun n ↦ vitaliSpikeComplex n x) atTop (𝓝 0) := by
  refine ⟨measure_Icc_lt_top, fun n ↦ Integrable.ofReal (integrable_vitaliSpike n),
    fun n ↦ ?_, fun x ↦ ?_⟩
  · simp_rw [vitaliSpikeComplex_apply, Complex.norm_real]
    exact integral_norm_vitaliSpike n
  · rw [← Complex.ofReal_zero]
    exact ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_vitaliSpike_zero x)).congr
      fun _ ↦ rfl

/-- Disproof of the `L¹`-boundedness sufficiency remark in Theorem 2.4 (`Vitali`) for `ℂ`-valued
sequences: `vitaliSpikeComplex` is not uniformly integrable on `volume.restrict (Icc 0 1)`. -/
theorem not_unifIntegrable_vitaliSpikeComplex :
    ¬ UnifIntegrable vitaliSpikeComplex 1 (volume.restrict (Icc (0 : ℝ) 1)) := fun hui ↦ by
  refine not_unifIntegrable_vitaliSpike (unifIntegrable_iff.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hδ_le⟩ := unifIntegrable_iff.1 hui ε hε
  refine ⟨δ, hδ, fun n s hs ↦ (le_of_eq ?_).trans (hδ_le n s hs)⟩
  refine eLpNorm_congr_norm_ae (integrable_vitaliSpike n).aestronglyMeasurable.restrict
    (Integrable.ofReal (integrable_vitaliSpike n)).aestronglyMeasurable.restrict
    (Eventually.of_forall fun x ↦ ?_)
  simp [vitaliSpikeComplex_apply]

/-- `vitaliSpikeComplex` does not converge to `0` in `L¹(Icc 0 1)`. -/
theorem not_tendsto_integral_norm_vitaliSpikeComplex :
    ¬ Tendsto (fun n ↦ ∫ x in Icc (0 : ℝ) 1, ‖vitaliSpikeComplex n x‖) atTop (𝓝 0) := by
  simp_rw [vitaliSpikeComplex_apply, Complex.norm_real]
  exact not_tendsto_integral_norm_vitaliSpike

end Vitali
end Papers.arxiv_1105_4374
end
