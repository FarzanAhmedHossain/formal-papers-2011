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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1105_1528.NonlinearPerturbation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fréchet Differentiability and `C¹` Regularity of `J_ε` and `J`

Establishes Fréchet differentiability and continuous differentiability (`C¹`) of the nonlinear
potential functional `nonlinPotentialTerm`, the perturbed functional `energyFunctional`, and the
unperturbed functional `unperturbedFunctional` on `EnergySpace a b` under `(A_1)`, `(A_2)`, and
`(H_1)`, and characterizes critical points as weak solutions (`IsWeakSolution`).

## Main declarations
- `hasFDerivAt_nonlinPotentialTerm`, `fderiv_nonlinPotentialTerm`,
  `continuous_nonlinPotentialDerivCLM`, `contDiff_nonlinPotentialTerm`: `C¹` regularity of
  `u ↦ ∫ F(x, u)/|x|^β dx`.
- `hasFDerivAt_energyFunctional`, `fderiv_energyFunctional`, `fderiv_energyFunctional_apply`,
  `contDiff_energyFunctional`: `C¹` regularity of `J_ε`.
- `hasFDerivAt_unperturbedFunctional`, `fderiv_unperturbedFunctional`,
  `fderiv_unperturbedFunctional_apply`, `contDiff_unperturbedFunctional`: `C¹` regularity of `J`.
- `fderiv_eq_zero_iff_isWeakSolution`, `fderiv_unperturbed_eq_zero_iff_isWeakSolution`:
  equivalence between critical points and weak solutions.
- `hasDerivAt_energyFunctional_smul`, `hasDerivAt_unperturbedFunctional_smul`: radial derivative
  formulas along rays `t ↦ t • v`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 546–597:
eq. (3.1) and critical-point / weak-solution equivalence).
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

/-! ### Fréchet differentiability and `C¹` regularity of `nonlinPotentialTerm` -/

private lemma mvt_slope_witness {f : R4 → ℝ → ℝ} (hf_cont : Continuous (Function.uncurry f))
    (u₁ uk : ℝ) (x₀ : R4) :
    ∃ s : ℝ, |s - u₁| ≤ |uk| ∧
      (if uk = 0 then (0 : ℝ) else (potentialF f x₀ (u₁ + uk) - potentialF f x₀ u₁) / uk -
        f x₀ u₁) = f x₀ s - f x₀ u₁ := by
  rcases lt_trichotomy uk 0 with hk_neg | hk_zero | hk_pos
  · have hlt : u₁ + uk < u₁ := add_lt_of_neg_right u₁ hk_neg
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (potentialF f x₀) (f x₀) hlt
      (fun t _ ↦ (hasDerivAt_potentialF hf_cont x₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_potentialF hf_cont x₀ t)
    have hden : u₁ - (u₁ + uk) = -uk := by ring
    have hslope' : f x₀ s = (potentialF f x₀ (u₁ + uk) - potentialF f x₀ u₁) / uk := by
      rw [hden] at hslope
      exact hslope.trans (by ring)
    refine ⟨s, ?_, ?_⟩
    · have hs1 : u₁ + uk < s := hs.1
      have hs2 : s < u₁ := hs.2
      rw [abs_of_neg hk_neg, abs_of_neg (by linarith)]
      linarith
    · simp only [hk_neg.ne, ↓reduceIte, hslope']
  · refine ⟨u₁, by simp [hk_zero], ?_⟩
    simp only [hk_zero, ↓reduceIte, sub_self]
  · have hlt : u₁ < u₁ + uk := lt_add_of_pos_right u₁ hk_pos
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope (potentialF f x₀) (f x₀) hlt
      (fun t _ ↦ (hasDerivAt_potentialF hf_cont x₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hasDerivAt_potentialF hf_cont x₀ t)
    have hden : u₁ + uk - u₁ = uk := by ring
    have hslope' : f x₀ s = (potentialF f x₀ (u₁ + uk) - potentialF f x₀ u₁) / uk := by
      rw [hden] at hslope
      exact hslope
    refine ⟨s, ?_, ?_⟩
    · have hs1 : u₁ < s := hs.1
      have hs2 : s < u₁ + uk := hs.2
      rw [abs_of_pos hk_pos, abs_of_nonneg (by linarith)]
      linarith
    · simp only [hk_pos.ne', ↓reduceIte, hslope']

private lemma ite_slope_mul_eq (f : R4 → ℝ → ℝ) (x : R4) (u₁ uk w : ℝ) :
    (if uk = 0 then (0 : ℝ) else (potentialF f x (u₁ + uk) - potentialF f x u₁) / uk -
      f x u₁) / w * uk =
      (potentialF f x (u₁ + uk) - potentialF f x u₁) / w - f x u₁ / w * uk := by
  by_cases hkz : uk = 0
  · simp [hkz]
  · simp only [hkz, ↓reduceIte]
    field_simp [hkz]

/-- The nonlinear potential `u ↦ ∫ F(x, u) / |x|^β dx` is Fréchet differentiable at every
`u₀ ∈ EnergySpace a b` with derivative `nonlinPotentialDerivCLM` (`dim4-2.tex`, line 549). -/
theorem hasFDerivAt_nonlinPotentialTerm {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) :
    HasFDerivAt (nonlinPotentialTerm a b f β)
      (nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀) u₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := exists_nonlin_diff_integral_bound hab hf_cont h1 hβ0 hβ4 u₀ hε
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {k} hk ↦ ?_⟩
  have hk_le : ‖k‖ ≤ δ := by simpa only [dist_zero_right] using hk.le
  let g : R4 → ℝ := fun x ↦
    if (toH2 k).toL2CLM x = 0 then 0
    else (potentialF f x ((toH2 u₀).toL2CLM x + (toH2 k).toL2CLM x) -
      potentialF f x ((toH2 u₀).toL2CLM x)) / (toH2 k).toL2CLM x - f x ((toH2 u₀).toL2CLM x)
  have hg_meas : AEStronglyMeasurable g volume := by
    have hu₀_m : Measurable (fun x : R4 ↦ (toH2 u₀).toL2CLM x) :=
      (Lp.stronglyMeasurable (toH2 u₀).toL2CLM).measurable
    have hk_m : Measurable (fun x : R4 ↦ (toH2 k).toL2CLM x) :=
      (Lp.stronglyMeasurable (toH2 k).toL2CLM).measurable
    have hm_F1 : Measurable
        (fun x : R4 ↦ potentialF f x ((toH2 u₀).toL2CLM x + (toH2 k).toL2CLM x)) :=
      (continuous_uncurry_potentialF hf_cont).measurable.comp
        (measurable_id.prodMk (hu₀_m.add hk_m))
    have hm_F0 : Measurable (fun x : R4 ↦ potentialF f x ((toH2 u₀).toL2CLM x)) :=
      (continuous_uncurry_potentialF hf_cont).measurable.comp (measurable_id.prodMk hu₀_m)
    have hm_f0 : Measurable (fun x : R4 ↦ f x ((toH2 u₀).toL2CLM x)) :=
      hf_cont.measurable.comp (measurable_id.prodMk hu₀_m)
    have hm_set : MeasurableSet {x : R4 | (toH2 k).toL2CLM x = 0} :=
      hk_m (measurableSet_singleton 0)
    exact (Measurable.ite hm_set measurable_const
      (((hm_F1.sub hm_F0).div hk_m).sub hm_f0)).aestronglyMeasurable
  have hg_spec : ∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 k).toL2CLM x| ∧
      g x = f x s - f x ((toH2 u₀).toL2CLM x) :=
    Eventually.of_forall fun x ↦
      mvt_slope_witness hf_cont ((toH2 u₀).toL2CLM x) ((toH2 k).toL2CLM x) x
  obtain ⟨_, hrem_bd⟩ := hbd k g hk_le hg_meas hg_spec k
  have hint1 := integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 (u₀ + k)
  have hint0 := integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 u₀
  have hint_d := integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 u₀ k
  have hdiff_ae : ((toH2 (u₀ + k)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ (toH2 u₀).toL2CLM x + (toH2 k).toL2CLM x := by
    rw [EnergySpace.toH2_add hab, map_add]
    exact ae_of_restrict_top (Lp.coeFn_add (toH2 u₀).toL2CLM (toH2 k).toL2CLM)
  have heq_int :
      nonlinPotentialTerm a b f β (u₀ + k) - nonlinPotentialTerm a b f β u₀ -
        nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ k =
      ∫ x : R4, g x / ‖x‖ ^ β * (toH2 k).toL2CLM x := by
    have hint01 : Integrable (fun x : R4 ↦
        potentialF f x ((toH2 (u₀ + k)).toL2CLM x) / ‖x‖ ^ β -
          potentialF f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β) volume := hint1.sub hint0
    rw [nonlinPotentialTerm_def, nonlinPotentialTerm_def,
      nonlinPotentialDerivCLM_apply, ← integral_sub hint1 hint0, ← integral_sub hint01 hint_d]
    refine integral_congr_ae ?_
    filter_upwards [hdiff_ae] with x hdx
    change (potentialF f x ((toH2 (u₀ + k)).toL2CLM x) / ‖x‖ ^ β -
        potentialF f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β) -
        f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β * (toH2 k).toL2CLM x =
      g x / ‖x‖ ^ β * (toH2 k).toL2CLM x
    rw [hdx, ← sub_div]
    exact (ite_slope_mul_eq f x ((toH2 u₀).toL2CLM x) ((toH2 k).toL2CLM x) (‖x‖ ^ β)).symm
  rw [Real.norm_eq_abs, heq_int]
  exact hrem_bd

/-- `fderiv` formula for `nonlinPotentialTerm`. -/
theorem fderiv_nonlinPotentialTerm {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) :
    fderiv ℝ (nonlinPotentialTerm a b f β) u₀ =
      nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ :=
  (hasFDerivAt_nonlinPotentialTerm hab hf_cont h1 hβ0 hβ4 u₀).fderiv

/-- Continuity of `u ↦ nonlinPotentialDerivCLM u` in the dual operator norm
(`dim4-2.tex`, line 589). -/
theorem continuous_nonlinPotentialDerivCLM {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    Continuous (nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4) := by
  refine continuous_iff_continuousAt.2 fun u₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbd⟩ :=
    exists_nonlin_diff_integral_bound hab hf_cont h1 hβ0 hβ4 u₀ (half_pos hε)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {u} hu ↦ ?_⟩
  have hk_le : ‖u - u₀‖ ≤ δ := by simpa only [dist_eq_norm] using hu.le
  let g : R4 → ℝ := fun x ↦ f x ((toH2 u).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)
  have hg_meas : AEStronglyMeasurable g volume :=
    (hf_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u))).sub
      (hf_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u₀)))
  have hsub_ae : ((toH2 (u - u₀)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ (toH2 u).toL2CLM x - (toH2 u₀).toL2CLM x := by
    rw [EnergySpace.toH2_sub hab, map_sub]
    exact ae_of_restrict_top (Lp.coeFn_sub (toH2 u).toL2CLM (toH2 u₀).toL2CLM)
  have hg_spec : ∀ᵐ x ∂volume, ∃ s : ℝ, |s - (toH2 u₀).toL2CLM x| ≤ |(toH2 (u - u₀)).toL2CLM x| ∧
      g x = f x s - f x ((toH2 u₀).toL2CLM x) := by
    filter_upwards [hsub_ae] with x hdx
    exact ⟨(toH2 u).toL2CLM x, by rw [hdx], rfl⟩
  have hop : ‖nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u -
      nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun v ↦ ?_
    have hint_u := integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 u v
    have hint_u₀ := integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 u₀ v
    have heval : (nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u -
        nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀) v =
        ∫ x : R4, g x / ‖x‖ ^ β * (toH2 v).toL2CLM x := by
      rw [sub_apply, nonlinPotentialDerivCLM_apply,
        nonlinPotentialDerivCLM_apply, ← integral_sub hint_u hint_u₀]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]
      ring
    rw [Real.norm_eq_abs, heval]
    exact (hbd (u - u₀) g hk_le hg_meas hg_spec v).2
  simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_norm] using
    hop.trans_lt (half_lt_self hε)

/-- Continuous Fréchet differentiability (`C¹`) of `nonlinPotentialTerm` on `EnergySpace a b`. -/
theorem contDiff_nonlinPotentialTerm {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ContDiff ℝ 1 (nonlinPotentialTerm a b f β) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_nonlinPotentialTerm hab hf_cont h1 hβ0 hβ4 u).differentiableAt, ?_⟩
  have hfun : fderiv ℝ (nonlinPotentialTerm a b f β) =
      nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 :=
    funext fun u ↦ fderiv_nonlinPotentialTerm hab hf_cont h1 hβ0 hβ4 u
  rw [hfun]
  exact continuous_nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4

/-! ### Fréchet derivatives, `C¹` regularity, and weak-solution characterization of `J_ε` and `J` -/

private theorem hasFDerivAt_half_norm_sq {a b : R4 → ℝ} (u₀ : EnergySpace a b) :
    HasFDerivAt (fun u : EnergySpace a b ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ u₀) u₀ := by
  have h := (hasStrictFDerivAt_norm_sq u₀).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have heq : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ u₀) = innerSL ℝ u₀ := by
    ext v
    change (1 / 2 : ℝ) * ((2 : ℕ) • (innerSL ℝ u₀ v)) = innerSL ℝ u₀ v
    rw [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rwa [heq] at h

/-- Fréchet derivative of `J_ε` (`dim4-2.tex`, line 549). -/
theorem hasFDerivAt_energyFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (u₀ : EnergySpace a b) :
    HasFDerivAt (energyFunctional a b f β ε h)
      (innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ - ε • h) u₀ := by
  have htot := ((hasFDerivAt_half_norm_sq u₀).sub
    (hasFDerivAt_nonlinPotentialTerm hab hf_cont h1 hβ0 hβ4 u₀)).sub (ε • h).hasFDerivAt
  refine htot.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  change energyFunctional a b f β ε h u =
    (1 / 2 : ℝ) * ‖u‖ ^ 2 - nonlinPotentialTerm a b f β u - (ε • h) u
  rw [energyFunctional_def, smul_apply, smul_eq_mul]

/-- `fderiv` of `J_ε`. -/
theorem fderiv_energyFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (u₀ : EnergySpace a b) :
    fderiv ℝ (energyFunctional a b f β ε h) u₀ =
      innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ - ε • h :=
  (hasFDerivAt_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h u₀).fderiv

/-- Directional formula for `fderiv ℝ (energyFunctional a b f β ε h) u v`. -/
theorem fderiv_energyFunctional_apply {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (u v : EnergySpace a b) :
    fderiv ℝ (energyFunctional a b f β ε h) u v =
      ⟪u, v⟫_ℝ - (∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) -
        ε * h v := by
  have h1' : fderiv ℝ (energyFunctional a b f β ε h) u v =
      (innerSL ℝ u - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u - ε • h) v :=
    congrArg (fun L : StrongDual ℝ (EnergySpace a b) ↦ L v)
      (fderiv_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h u)
  rw [h1']
  change (innerSL ℝ u v - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u v) - (ε • h) v = _
  rw [innerSL_apply_apply, nonlinPotentialDerivCLM_apply, smul_apply, smul_eq_mul]

/-- `C¹` regularity `J_ε ∈ C¹(E, ℝ)` (eq. (3.1), line 549). -/
theorem contDiff_energyFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) :
    ContDiff ℝ 1 (energyFunctional a b f β ε h) := by
  have hnorm : ContDiff ℝ 1 (fun u : EnergySpace a b ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hlin : ContDiff ℝ 1 (fun u : EnergySpace a b ↦ (ε • h) u) := (ε • h).contDiff
  have hpot := contDiff_nonlinPotentialTerm hab hf_cont h1 hβ0 hβ4
  have hfn : energyFunctional a b f β ε h = fun u : EnergySpace a b ↦
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 - nonlinPotentialTerm a b f β u) - (ε • h) u := by
    ext u
    rw [energyFunctional_def, smul_apply, smul_eq_mul]
  rw [hfn]
  exact (hnorm.sub hpot).sub hlin

/-- Fréchet derivative of `J = J₀` (`dim4-2.tex`, line 549). -/
theorem hasFDerivAt_unperturbedFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) :
    HasFDerivAt (unperturbedFunctional a b f β)
      (innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀) u₀ := by
  have h0 := (hasFDerivAt_energyFunctional hab hf_cont h1 hβ0 hβ4 0 0 u₀).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (energyFunctional_zero_eq_unperturbed a b f β 0 u).symm)
  have hL : innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ - (0 : ℝ) • (0 :
      StrongDual ℝ (EnergySpace a b)) =
      innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ := by
    simp only [zero_smul, sub_zero]
  exact hL ▸ h0

/-- `fderiv` of `J`. -/
theorem fderiv_unperturbedFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u₀ : EnergySpace a b) :
    fderiv ℝ (unperturbedFunctional a b f β) u₀ =
      innerSL ℝ u₀ - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u₀ :=
  (hasFDerivAt_unperturbedFunctional hab hf_cont h1 hβ0 hβ4 u₀).fderiv

/-- Directional formula for `fderiv ℝ (unperturbedFunctional a b f β) u v`. -/
theorem fderiv_unperturbedFunctional_apply {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u v : EnergySpace a b) :
    fderiv ℝ (unperturbedFunctional a b f β) u v =
      ⟪u, v⟫_ℝ - (∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) := by
  have h1' : fderiv ℝ (unperturbedFunctional a b f β) u v =
      (innerSL ℝ u - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u) v :=
    congrArg (fun L : StrongDual ℝ (EnergySpace a b) ↦ L v)
      (fderiv_unperturbedFunctional hab hf_cont h1 hβ0 hβ4 u)
  rw [h1']
  change innerSL ℝ u v - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u v = _
  rw [innerSL_apply_apply, nonlinPotentialDerivCLM_apply]

/-- `C¹` regularity `J ∈ C¹(E, ℝ)` (eq. (3.1), line 549). -/
theorem contDiff_unperturbedFunctional {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ContDiff ℝ 1 (unperturbedFunctional a b f β) := by
  have heq : unperturbedFunctional a b f β = energyFunctional a b f β 0 0 := by
    ext w; exact (energyFunctional_zero_eq_unperturbed a b f β 0 w).symm
  rw [heq]
  exact contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 0 0

/-- Critical points of `J_ε` are precisely weak solutions of eq. (1.14) (`dim4-2.tex`,
lines 593–597). -/
theorem fderiv_eq_zero_iff_isWeakSolution {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (u : EnergySpace a b) :
    fderiv ℝ (energyFunctional a b f β ε h) u = 0 ↔ IsWeakSolution a b f β ε h u := by
  rw [ContinuousLinearMap.ext_iff, isWeakSolution_iff]
  refine forall_congr' fun v ↦ ?_
  have hz : (0 : StrongDual ℝ (EnergySpace a b)) v = 0 := rfl
  rw [hz, fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4 ε h u v]
  constructor <;> intro h_eq <;> linarith

/-- Critical points of `J` are precisely weak solutions of eq. (1.20) (`dim4-2.tex`,
lines 593–597). -/
theorem fderiv_unperturbed_eq_zero_iff_isWeakSolution {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u : EnergySpace a b) :
    fderiv ℝ (unperturbedFunctional a b f β) u = 0 ↔ IsWeakSolution a b f β 0 0 u := by
  have heq : unperturbedFunctional a b f β = energyFunctional a b f β 0 0 := by
    ext w; exact (energyFunctional_zero_eq_unperturbed a b f β 0 w).symm
  rw [heq]
  exact fderiv_eq_zero_iff_isWeakSolution hab hf_cont h1 hβ0 hβ4 0 0 u

/-- Directional derivative along a line `s ↦ φ (u + s • v)` at `s = 0` from a Fréchet
derivative on a real normed space. -/
theorem hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {L : StrongDual ℝ E} {u v : E} (hφ : HasFDerivAt φ L u) :
    HasDerivAt (fun s : ℝ ↦ φ (u + s • v)) (L v) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun k : E ↦ φ (u + k) - φ u - L k) =o[𝓝 0] (id : E → E) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.1 hφ
  have htend : Tendsto (fun s : ℝ ↦ s • v) (𝓝 0) (𝓝 (0 : E)) := by
    have hc : Tendsto (fun s : ℝ ↦ s • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rwa [zero_smul] at hc
  have h2 : (fun s : ℝ ↦ φ (u + s • v) - φ u - L (s • v)) =o[𝓝 0] fun s : ℝ ↦ s • v :=
    h1.comp_tendsto htend
  have h3 : (fun s : ℝ ↦ s • v) =O[𝓝 0] (id : ℝ → ℝ) :=
    Asymptotics.isBigO_iff.2 ⟨‖v‖, Eventually.of_forall fun s ↦ by
      simp only [norm_smul, Real.norm_eq_abs, id_eq]
      rw [mul_comm]⟩
  have h4 := h2.trans_isBigO h3
  refine h4.congr' (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp [L.map_smul, smul_eq_mul]

/-- Radial derivative `d/dt J_ε(t v)` along a ray `t ↦ t • v` (eq. (3.12), line 719). -/
theorem hasDerivAt_energyFunctional_smul {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (v : EnergySpace a b) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ energyFunctional a b f β ε h (s • v))
      (t * ‖v‖ ^ 2 -
        (∫ x : R4, f x ((toH2 (t • v)).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) - ε * h v)
      t := by
  have hd0 := hasDerivAt_comp_add_smul
    (hasFDerivAt_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h (t • v)) (v := v)
  have hd_shift := hd0.comp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have heq : ((fun s : ℝ ↦ energyFunctional a b f β ε h (t • v + s • v)) ∘ fun x ↦ id x - t) =
      fun s : ℝ ↦ energyFunctional a b f β ε h (s • v) := by
    ext s; simp only [Function.comp_apply, id_eq, ← add_smul]; congr 2; abel
  have hval : (innerSL ℝ (t • v) - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 (t • v) -
      ε • h) v * 1 = t * ‖v‖ ^ 2 -
      (∫ x : R4, f x ((toH2 (t • v)).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) - ε * h v := by
    change (innerSL ℝ (t • v) v - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 (t • v) v -
      (ε • h) v) * 1 = _
    rw [mul_one, innerSL_apply_apply, nonlinPotentialDerivCLM_apply,
      smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [heq, hval] at hd_shift
  exact hd_shift

/-- Radial derivative `d/dt J(t v)` along a ray `t ↦ t • v`. -/
theorem hasDerivAt_unperturbedFunctional_smul {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (v : EnergySpace a b) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ unperturbedFunctional a b f β (s • v))
      (t * ‖v‖ ^ 2 -
        (∫ x : R4, f x ((toH2 (t • v)).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x))
      t := by
  have heq : unperturbedFunctional a b f β = energyFunctional a b f β 0 0 := by
    ext w; exact (energyFunctional_zero_eq_unperturbed a b f β 0 w).symm
  rw [heq]
  simpa only [zero_mul, sub_zero] using
    hasDerivAt_energyFunctional_smul hab hf_cont h1 hβ0 hβ4 0 0 v t

end Papers.arxiv_1105_1528

end
