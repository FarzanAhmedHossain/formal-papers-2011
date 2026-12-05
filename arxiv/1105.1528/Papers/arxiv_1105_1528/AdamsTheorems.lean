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

public import Papers.arxiv_1105_1528.AdamsInequality

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Sharp Critical Adams-Type Inequalities on `ℝ⁴` (`Theorem 1.2` and `Theorem A`)

Formalizes the sharp critical Adams inequalities on `W^{2,2}(ℝ⁴)` from Section 1 and Section 2
of Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in
dimension four* (`arXiv:1105.1528v1`), establishing:

- `sobolevWeightedEnergy_smul`, `sobolevWeightedEnergy_mono`,
  `sobolevWeightedEnergy_one_one_le_two_norm_sq`: scaling and comparison lemmas for weighted
  `H²(ℝ⁴)` energies.
- `theorem_1_2_bound` (`Theorem 1.2`, eq. (1.13)): uniform finiteness of
  `∫_{ℝ⁴} (e^{32π² u²} - 1) dx` over `∫_{ℝ⁴} (|Δu|² + τ|∇u|² + σ u²) dx ≤ 1` for all `τ, σ > 0`.
- `theorem_1_2_integrable` (`Theorem 1.2`, eq. (1.12)): integrability `e^{α u²} - 1 ∈ L¹(ℝ⁴)`
  for every `α > 0` and every `u ∈ W^{2,2}(ℝ⁴)`.
- `theorem_A_bound` (`Theorem A`, eq. (1.8)): the Ruf–Sani sharp Adams inequality on
  `W^{2,2}(ℝ⁴)` with weight `(-Δu + u)²`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 168–181,
202–210, and 372–490: `Theorem A` and `Theorem 1.2`).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal InnerProductSpace NNReal Real Topology

private theorem volume_restrict_top_eq :
    (volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [volume_restrict_top_eq] at h

private theorem aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F] {f : R4 → F}
    (h : AEStronglyMeasurable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    AEStronglyMeasurable f volume := by rwa [volume_restrict_top_eq] at h

private theorem norm_lp_restrict_top_eq
    (f : Lp ℝ 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    ‖TauCeti.castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq f‖ = ‖f‖ :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq).norm_map f

/-- Scaling identity `sobolevWeightedEnergy τ σ (c • u) = c ^ 2 * sobolevWeightedEnergy τ σ u`. -/
theorem sobolevWeightedEnergy_smul (τ σ c : ℝ) (u : H2R4) :
    sobolevWeightedEnergy τ σ (c • u) = c ^ 2 * sobolevWeightedEnergy τ σ u := by
  rw [sobolevWeightedEnergy_eq_norm_sq, sobolevWeightedEnergy_eq_norm_sq,
    map_smul, map_smul, weakGrad_smul, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
  ring

/-- Monotonicity of `sobolevWeightedEnergy τ σ u` in `(τ, σ)`. -/
theorem sobolevWeightedEnergy_mono {τ₁ σ₁ τ₂ σ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (hσ : σ₁ ≤ σ₂)
    (u : H2R4) : sobolevWeightedEnergy τ₁ σ₁ u ≤ sobolevWeightedEnergy τ₂ σ₂ u := by
  rw [sobolevWeightedEnergy_eq_norm_sq, sobolevWeightedEnergy_eq_norm_sq]
  gcongr

/-- Comparison `sobolevWeightedEnergy 1 1 u ≤ 2 * ‖u‖ ^ 2` on `H²(ℝ⁴)`. -/
theorem sobolevWeightedEnergy_one_one_le_two_norm_sq (u : H2R4) :
    sobolevWeightedEnergy 1 1 u ≤ 2 * ‖u‖ ^ 2 := by
  rw [sobolevWeightedEnergy_eq_norm_sq, one_mul, one_mul, TauCeti.LaplacianH2Space.norm_sq_eq]
  have hwg : ‖weakGrad u‖ ^ 2 ≤ (‖u.laplacianCLM‖ ^ 2 + ‖u.toL2CLM‖ ^ 2) / 2 := by
    have hgrad_ip : ‖weakGrad u‖ ^ 2 = -⟪u.laplacianCLM, u.toL2CLM⟫_ℝ := by
      have h1 := norm_sq_negLaplacianAddConstCLM 1 u
      rw [sobolevWeightedEnergy_eq_norm_sq, TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
        @norm_add_sq ℝ, norm_neg, norm_smul, Real.norm_eq_abs, abs_one, one_mul, one_pow,
        one_mul, inner_neg_left, inner_smul_right, RCLike.re_to_real] at h1
      linarith
    have hcs : -⟪u.laplacianCLM, u.toL2CLM⟫_ℝ ≤ ‖u.laplacianCLM‖ * ‖u.toL2CLM‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖u.laplacianCLM‖ - ‖u.toL2CLM‖)]
  linarith [sq_nonneg ‖u.laplacianCLM‖, sq_nonneg ‖u.toL2CLM‖]

private theorem norm_sq_toL2CLM_le_div_sigma {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ) (u : H2R4) :
    ‖u.toL2CLM‖ ^ 2 ≤ sobolevWeightedEnergy τ σ u / σ := by
  rw [le_div_iff₀ hσ, sobolevWeightedEnergy_eq_norm_sq]
  have h1 : 0 ≤ ‖u.laplacianCLM‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ τ * ‖weakGrad u‖ ^ 2 := mul_nonneg hτ (sq_nonneg _)
  linarith

/-! ### Rearrangement identity and change of variables for `exp (α u²) - 1` -/

private theorem exp_sub_one_eq_tsum {z : ℝ} :
    Real.exp z - 1 = ∑' k : ℕ, z ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hexp : Real.exp z = ∑' n : ℕ, z ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable fun n : ℕ ↦ z ^ n / (n.factorial : ℝ) := Real.summable_pow_div_factorial z
  rw [hexp, hsum.tsum_eq_zero_add]
  simp

private theorem lintegral_enorm_rpow_eq_norm_sq {f : R4 → ℝ} (hf : MemLp f 2 volume) :
    ∫⁻ x : R4, ‖f x‖ₑ ^ (2 : ℝ) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]

private theorem eLpNorm_restrict_top_eq_ofReal (f : Lp ℝ 2 ((volume : Measure R4).restrict
    ((⊤ : Opens R4) : Set R4))) :
    eLpNorm (f : R4 → ℝ) 2 volume = ENNReal.ofReal ‖f‖ := by
  have hm : MemLp (f : R4 → ℝ) 2 volume :=
    (Lp.memLp f).mono_measure volume_restrict_top_eq.ge
  have hn : ‖f‖ = (eLpNorm (f : R4 → ℝ) 2 volume).toReal := by
    rw [Lp.norm_def]
    congr 2
    exact volume_restrict_top_eq
  rw [hn, ENNReal.ofReal_toReal hm.eLpNorm_ne_top]

private theorem eLpNorm_sq_eq_ofReal_integral_sq (f : Lp ℝ 2 (volume : Measure R4)) :
    ∫⁻ x : R4, ‖(f : R4 → ℝ) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [lintegral_enorm_rpow_eq_norm_sq (Lp.memLp f)]
  have hn : ‖f‖ = (eLpNorm (f : R4 → ℝ) 2 volume).toReal := by rw [Lp.norm_def]
  have heLp : eLpNorm (f : R4 → ℝ) 2 volume = ENNReal.ofReal ‖f‖ := by
    rw [hn, ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
  rw [heLp, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg f)]

private theorem decreasingRearrangement_enorm_lt_top_of_memLp {f : R4 → ℝ} (hf : MemLp f 2 volume)
    {s : ℝ} (hs : 0 < s) :
    (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖f x‖ₑ) s < ⊤ := by
  set g := (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖f x‖ₑ)
  have hmul : ENNReal.ofReal s * g s ^ (2 : ℝ) ≤
      ∫⁻ r in Ioc 0 s, g r ^ (2 : ℝ) := by
    calc ENNReal.ofReal s * g s ^ (2 : ℝ)
        = ∫⁻ _ in Ioc 0 s, g s ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
      _ ≤ ∫⁻ r in Ioc 0 s, g r ^ (2 : ℝ) :=
          setLIntegral_mono (ENNReal.continuous_rpow_const.measurable.comp
            ((volume : Measure R4).measurable_decreasingRearrangement _))
            fun r hr ↦ ENNReal.rpow_le_rpow
              ((volume : Measure R4).antitone_decreasingRearrangement _ hr.2) (by norm_num)
  have hfin : ∫⁻ r in Ioc 0 s, g r ^ (2 : ℝ) < ⊤ := by
    calc ∫⁻ r in Ioc 0 s, g r ^ (2 : ℝ)
        ≤ ∫⁻ r in Ioi 0, g r ^ (2 : ℝ) := lintegral_mono_set Ioc_subset_Ioi_self
      _ = ∫⁻ x : R4, ‖f x‖ₑ ^ (2 : ℝ) :=
          (volume : Measure R4).lintegral_rpow_decreasingRearrangement
            hf.aestronglyMeasurable.eNorm (by norm_num)
      _ = (eLpNorm f 2 volume) ^ (2 : ℝ) := lintegral_enorm_rpow_eq_norm_sq hf
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  have hpow_lt : g s ^ (2 : ℝ) < ⊤ := by
    have hlt := hmul.trans_lt hfin
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hpow_lt
  exact lt_irrefl ⊤ hpow_lt

private theorem lintegral_exp_sq_sub_one_eq_decreasingRearrangement {α : ℝ} (hα : 0 ≤ α)
    (u : H2R4) :
    ∫⁻ x : R4, ENNReal.ofReal (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (α *
        (((volume : Measure R4).decreasingRearrangement
          (fun x ↦ ‖(u.toL2CLM : R4 → ℝ) x‖ₑ) s).toReal) ^ 2) - 1) := by
  set u_fun : R4 → ℝ := (u.toL2CLM : R4 → ℝ)
  set u_e : ℝ → ℝ≥0∞ := (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖u_fun x‖ₑ)
  have hu_mem : MemLp u_fun 2 volume :=
    (Lp.memLp u.toL2CLM).mono_measure volume_restrict_top_eq.ge
  have hu_ae_meas : AEMeasurable (fun x : R4 ↦ ‖u_fun x‖ₑ) volume :=
    hu_mem.aestronglyMeasurable.eNorm
  have hu_e_meas : Measurable u_e := (volume : Measure R4).measurable_decreasingRearrangement _
  have hterm_eq : ∀ (k : ℕ) {r : ℝ} (hr : 0 ≤ r),
      ENNReal.ofReal ((α * r ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) =
        ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          (ENNReal.ofReal r) ^ ((2 * (k + 1) : ℕ) : ℝ) := by
    intro k r hr
    have hcoeff : 0 ≤ α ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hr (Nat.cast_nonneg _), Real.rpow_natCast,
      ← ENNReal.ofReal_mul hcoeff]
    congr 1
    rw [mul_pow, ← pow_mul]
    ring
  have hLHS_series : ∀ x : R4,
      ENNReal.ofReal (Real.exp (α * (u_fun x) ^ 2) - 1) =
        ∑' k : ℕ, ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ‖u_fun x‖ₑ ^ ((2 * (k + 1) : ℕ) : ℝ) := by
    intro x
    rw [exp_sub_one_eq_tsum, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (pow_nonneg (mul_nonneg hα (sq_nonneg _)) _) (Nat.cast_nonneg _))
      ((Real.summable_pow_div_factorial _).comp_injective (fun _ _ h ↦ Nat.succ.inj h))]
    refine tsum_congr fun k ↦ ?_
    have hsq : (u_fun x) ^ 2 = |u_fun x| ^ 2 := (sq_abs _).symm
    rw [hsq, hterm_eq k (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
  have hRHS_series : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (α * (u_e s).toReal ^ 2) - 1) =
        ∑' k : ℕ, ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          (u_e s) ^ ((2 * (k + 1) : ℕ) : ℝ) := by
    intro s hs
    have hfin : u_e s < ⊤ := decreasingRearrangement_enorm_lt_top_of_memLp hu_mem hs
    rw [exp_sub_one_eq_tsum, ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ div_nonneg (pow_nonneg (mul_nonneg hα (sq_nonneg _)) _) (Nat.cast_nonneg _))
      ((Real.summable_pow_div_factorial _).comp_injective (fun _ _ h ↦ Nat.succ.inj h))]
    refine tsum_congr fun k ↦ ?_
    rw [hterm_eq k ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  have hLHS_int :
      ∫⁻ x : R4, ENNReal.ofReal (Real.exp (α * (u_fun x) ^ 2) - 1) =
        ∑' k : ℕ, ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ∫⁻ x : R4, ‖u_fun x‖ₑ ^ ((2 * (k + 1) : ℕ) : ℝ) := by
    simp_rw [hLHS_series]
    rw [lintegral_tsum (f := fun k x ↦ ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ‖u_fun x‖ₑ ^ ((2 * (k + 1) : ℕ) : ℝ))
      fun k ↦ measurable_const.aemeasurable.mul (hu_ae_meas.pow_const _)]
    refine tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hRHS_int :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (α * (u_e s).toReal ^ 2) - 1) =
        ∑' k : ℕ, ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          ∫⁻ s in Ioi (0 : ℝ), (u_e s) ^ ((2 * (k + 1) : ℕ) : ℝ) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hRHS_series]
    rw [lintegral_tsum (f := fun k s ↦ ENNReal.ofReal (α ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (u_e s) ^ ((2 * (k + 1) : ℕ) : ℝ))
      fun k ↦ (measurable_const.mul (hu_e_meas.pow_const _)).aemeasurable]
    refine tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hLHS_int, hRHS_int]
  refine tsum_congr fun k ↦ ?_
  rw [(volume : Measure R4).lintegral_rpow_decreasingRearrangement hu_ae_meas (by positivity)]

private theorem image_exp_neg_Ioi_zero :
    (fun τ : ℝ ↦ Real.exp (-τ)) '' Ioi 0 = Ioo 0 1 := by
  ext s
  refine ⟨?_, fun ⟨hs0, hs1⟩ ↦ ?_⟩
  · rintro ⟨τ, hτ : 0 < τ, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (neg_neg_of_pos hτ)⟩
  · refine ⟨-Real.log s, ?_, ?_⟩
    · rw [Set.mem_Ioi]; exact neg_pos.2 (Real.log_neg hs0 hs1)
    · dsimp only; rw [neg_neg, Real.exp_log hs0]

private theorem image_exp_neg_Ioi (τ : ℝ) :
    (fun σ : ℝ ↦ Real.exp (-σ)) '' Ioi τ = Ioo 0 (Real.exp (-τ)) := by
  ext s
  refine ⟨?_, fun ⟨hs0, hs1⟩ ↦ ?_⟩
  · rintro ⟨σ, hσ : τ < σ, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.2 (neg_lt_neg hσ)⟩
  · refine ⟨-Real.log s, ?_, ?_⟩
    · rw [Set.mem_Ioi]
      have hlog : Real.log s < -τ := (Real.log_lt_iff_lt_exp hs0).2 hs1
      linarith
    · dsimp only; rw [neg_neg, Real.exp_log hs0]

private theorem image_exp_neg_Ioo (τ : ℝ) :
    (fun σ : ℝ ↦ Real.exp (-σ)) '' Ioo 0 τ = Ioo (Real.exp (-τ)) 1 := by
  ext s
  refine ⟨?_, fun ⟨hs0, hs1⟩ ↦ ?_⟩
  · rintro ⟨σ, ⟨hσ0, hστ⟩, rfl⟩
    exact ⟨Real.exp_lt_exp.2 (neg_lt_neg hστ), Real.exp_lt_one_iff.2 (neg_neg_of_pos hσ0)⟩
  · have hs_pos : 0 < s := (Real.exp_pos _).trans hs0
    refine ⟨-Real.log s, ?_, ?_⟩
    · rw [Set.mem_Ioo]
      refine ⟨neg_pos.2 (Real.log_neg hs_pos hs1), ?_⟩
      have hlog : -τ < Real.log s := (Real.lt_log_iff_exp_lt hs_pos).2 hs0
      linarith
    · dsimp only; rw [neg_neg, Real.exp_log hs_pos]

private theorem injOn_exp_neg (S : Set ℝ) : InjOn (fun σ : ℝ ↦ Real.exp (-σ)) S :=
  fun _ _ _ _ h ↦ neg_injective (Real.exp_injective h)

private theorem hasDerivWithinAt_exp_neg (S : Set ℝ) (σ : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-σ)) S σ :=
  ((hasDerivAt_neg σ).exp.congr_deriv (by ring)).hasDerivWithinAt

private theorem lintegral_Ioc_zero_one_comp_exp_neg (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc (0 : ℝ) 1, F t =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) * F (Real.exp (-τ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← image_exp_neg_Ioi_zero,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun τ _ ↦ hasDerivWithinAt_exp_neg _ τ) (injOn_exp_neg _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _)]

private theorem lintegral_Ioc_zero_exp_neg_comp (τ : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc 0 (Real.exp (-τ)), F s =
      ∫⁻ σ in Ioi τ, ENNReal.ofReal (Real.exp (-σ)) * F (Real.exp (-σ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← image_exp_neg_Ioi τ,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun σ _ ↦ hasDerivWithinAt_exp_neg _ σ) (injOn_exp_neg _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _)]

private theorem lintegral_Ioc_exp_neg_one_comp (τ : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioc (Real.exp (-τ)) 1, F s =
      ∫⁻ σ in Ioo 0 τ, ENNReal.ofReal (Real.exp (-σ)) * F (Real.exp (-σ)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← image_exp_neg_Ioo τ,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun σ _ ↦ hasDerivWithinAt_exp_neg _ σ) (injOn_exp_neg _)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun σ _ ↦ ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _)]

private theorem lintegral_exp_neg_Ioi_zero :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) = 1 := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
    intro t _
    exact (((hasDerivAt_neg t).exp).neg).congr_deriv (by ring)
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -Real.exp (-u)) (Ici 0) 0 :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousAt.continuousWithinAt
  have htop : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ ↦ (Real.exp_pos _).le) htop)
      (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun t _ ↦ (Real.exp_pos _).le) htop]
  simp

private theorem adamsExpKernel_two_memLp_Ioi {τ : ℝ} (hτ : 0 < τ) :
    MemLp (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ)) 2 (volume.restrict (Ioi 0)) := by
  have hmeas : AEStronglyMeasurable (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ))
      (volume.restrict (Ioi 0)) :=
    ((Real.measurable_adamsExpKernel 2).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have h1 : IntegrableOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) ^ 2) (Ioc 0 τ) := by
    have heq : EqOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) ^ 2) (fun _ ↦ 1) (Ioc 0 τ) := by
      intro σ hσ
      dsimp only
      rw [Real.adamsExpKernel_of_nonneg 2 (sub_nonneg.2 hσ.2), one_pow]
    exact (integrableOn_const measure_Ioc_lt_top.ne).congr_fun heq.symm measurableSet_Ioc
  have h2 : IntegrableOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) ^ 2) (Ioi τ) := by
    have heq : EqOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) ^ 2)
        (fun σ : ℝ ↦ 4 * Real.exp (τ - σ)) (Ioi τ) := by
      intro σ hσ
      dsimp only
      rw [Real.adamsExpKernel_of_neg 2 (sub_neg.2 hσ), mul_pow, ← Real.exp_nat_mul,
        Nat.cast_ofNat]
      congr 1
      · norm_num
      · congr 1; ring
    have hderiv : ∀ s ∈ Ioi τ, HasDerivAt (fun u : ℝ ↦ -Real.exp (τ - u)) (Real.exp (τ - s)) s := by
      intro s _
      exact (((hasDerivAt_const s τ).sub (hasDerivAt_id s)).exp.neg).congr_deriv (by simp)
    have hcont : ContinuousWithinAt (fun u : ℝ ↦ -Real.exp (τ - u)) (Ici τ) τ :=
      (Real.continuous_exp.comp
        (continuous_const.sub continuous_id)).neg.continuousAt.continuousWithinAt
    have htop : Tendsto (fun u : ℝ ↦ -Real.exp (τ - u)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun u : ℝ ↦ τ - u) atTop atBot := by
        simpa [sub_eq_add_neg, add_comm] using
          Filter.tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := τ))
      simpa using (Real.tendsto_exp_atBot.comp hlim).neg
    have hint : IntegrableOn (fun σ : ℝ ↦ 4 * Real.exp (τ - σ)) (Ioi τ) volume :=
      (integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun s _ ↦ (Real.exp_pos _).le)
        htop).const_mul 4
    exact hint.congr_fun heq.symm measurableSet_Ioi
  change IntegrableOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) ^ 2) (Ioi 0) volume
  rw [← Ioc_union_Ioi_eq_Ioi hτ.le]
  exact h1.union h2

private theorem theorem_1_2_critical_core {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4, sobolevWeightedEnergy (2 * c₀) (c₀ ^ 2) u ≤ 1 →
      ∫⁻ x : R4, ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) ≤
        ENNReal.ofReal C := by
  obtain ⟨C_adams, hC_adams, h_adams⟩ :=
    Real.lintegral_exp_adams_kernel_le (B := 2) zero_le_two
  let C₁ : ℝ := 4 * Real.sqrt 2 * π * c₀⁻¹
  let C_head : ℝ := Real.exp (C₁ ^ 2) * C_adams + (Real.exp (C₁ ^ 2) - 1)
  let C_tail : ℝ := Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2) * c₀⁻¹ ^ 2
  have hC_head_pos : 0 < C_head := by
    have h1 : 0 < Real.exp (C₁ ^ 2) * C_adams := mul_pos (Real.exp_pos _) hC_adams
    have h2 : 0 ≤ Real.exp (C₁ ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
    linarith
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  refine ⟨C_head + C_tail + 1, by positivity, fun u hu ↦ ?_⟩
  have hnorm_g_sq : ‖TauCeti.castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq
      (u.negLaplacianAddConstCLM c₀)‖ ^ 2 ≤ 1 := by
    rwa [norm_lp_restrict_top_eq, norm_sq_negLaplacianAddConstCLM]
  have hnorm_u_sq : ‖u.toL2CLM‖ ^ 2 ≤ c₀⁻¹ ^ 2 := by
    have h1 := norm_sq_toL2CLM_le_div_sigma (τ := 2 * c₀) (by positivity) (sq_pos_of_pos hc₀) u
    have h2 : sobolevWeightedEnergy (2 * c₀) (c₀ ^ 2) u / c₀ ^ 2 ≤ 1 / c₀ ^ 2 :=
      div_le_div_of_nonneg_right hu (sq_nonneg _)
    simpa [inv_pow] using h1.trans h2
  let gLp : Lp ℝ 2 (volume : Measure R4) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) volume_restrict_top_eq (u.negLaplacianAddConstCLM c₀)
  let G : R4 → ℝ := ProbabilityTheory.shiftedBesselKernel c₀ 2
  have hG_int : Integrable G volume :=
    ProbabilityTheory.integrable_shiftedBesselKernel hc₀ zero_lt_two
  have hG_nn : ∀ x : R4, 0 ≤ G x := fun x ↦
    ProbabilityTheory.shiftedBesselKernel_nonneg c₀ zero_lt_two x
  have hG_val : ∫ x : R4, G x = c₀⁻¹ := by
    have hv := ProbabilityTheory.integral_shiftedBesselKernel (E := R4) hc₀ zero_lt_two
    simpa only [G, show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] using hv
  have hconv_ae : (u.toL2CLM : R4 → ℝ) =ᵐ[volume]
      (G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (gLp : R4 → ℝ)) := by
    have h1 :=
      ProbabilityTheory.toL2CLM_eq_convolutionLp_shiftedBesselKernel_negLaplacianAddConstCLM
        hc₀ u
    have h2 := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
      hG_int (Lp.memLp gLp)
    rw [Lp.toLp_coeFn] at h2
    exact h1.trans h2
  let u_e : ℝ → ℝ≥0∞ :=
    (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖(u.toL2CLM : R4 → ℝ) x‖ₑ)
  let G_e : ℝ → ℝ≥0∞ := (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖G x‖ₑ)
  let g_e : ℝ → ℝ≥0∞ :=
    (volume : Measure R4).decreasingRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ)
  have hu_mem : MemLp (u.toL2CLM : R4 → ℝ) 2 volume :=
    (Lp.memLp u.toL2CLM).mono_measure volume_restrict_top_eq.ge
  have hg_mem : MemLp (gLp : R4 → ℝ) 2 volume := Lp.memLp gLp
  have hu_e_sq_int : ∫⁻ t in Ioi (0 : ℝ), u_e t ^ (2 : ℝ) ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
    rw [(volume : Measure R4).lintegral_rpow_decreasingRearrangement
      hu_mem.aestronglyMeasurable.eNorm (by norm_num)]
    have h2 : ∫⁻ x : R4, ‖(u.toL2CLM : R4 → ℝ) x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖u.toL2CLM‖ ^ 2) := by
      rw [lintegral_enorm_rpow_eq_norm_sq hu_mem, eLpNorm_restrict_top_eq_ofReal u.toL2CLM,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h2]
    exact ENNReal.ofReal_le_ofReal hnorm_u_sq
  have hg_e_sq_int : ∫⁻ s in Ioi (0 : ℝ), g_e s ^ (2 : ℝ) ≤ 1 := by
    rw [(volume : Measure R4).lintegral_rpow_decreasingRearrangement
      hg_mem.aestronglyMeasurable.eNorm (by norm_num), eLpNorm_sq_eq_ofReal_integral_sq]
    exact ENNReal.ofReal_le_one.2 hnorm_g_sq
  have hG_e_int : ∫⁻ s in Ioi (0 : ℝ), G_e s = ENNReal.ofReal c₀⁻¹ := by
    rw [(volume : Measure R4).lintegral_decreasingRearrangement
      hG_int.aestronglyMeasurable.eNorm]
    have hpos : ∀ x : R4, ‖G x‖ₑ = ENNReal.ofReal (G x) := fun x ↦
      Real.eNorm_eq_ofReal (hG_nn x)
    simp_rw [hpos]
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int (.of_forall hG_nn), hG_val]
  have hG_e_one_le : G_e 1 ≤ ENNReal.ofReal c₀⁻¹ := by
    have h1 : ENNReal.ofReal 1 * G_e 1 ≤ ∫⁻ s in Ioc 0 1, G_e s := by
      calc ENNReal.ofReal 1 * G_e 1
          = ∫⁻ _ in Ioc 0 1, G_e 1 := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
        _ ≤ ∫⁻ s in Ioc 0 1, G_e s :=
            setLIntegral_mono ((volume : Measure R4).measurable_decreasingRearrangement _)
              fun s hs ↦ (volume : Measure R4).antitone_decreasingRearrangement _ hs.2
    rw [ENNReal.ofReal_one, one_mul] at h1
    exact h1.trans ((lintegral_mono_set Ioc_subset_Ioi_self).trans_eq hG_e_int)
  have hG_e_sq_tail : ∫⁻ s in Ioi (1 : ℝ), G_e s ^ (2 : ℝ) ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
    have hanti : ∀ s ∈ Ioi (1 : ℝ), G_e s ^ (2 : ℝ) ≤ ENNReal.ofReal c₀⁻¹ * G_e s := by
      intro s hs
      have hs1 : G_e s ≤ ENNReal.ofReal c₀⁻¹ :=
        ((volume : Measure R4).antitone_decreasingRearrangement _ (le_of_lt hs)).trans hG_e_one_le
      rw [ENNReal.rpow_two, sq]
      gcongr
    calc ∫⁻ s in Ioi (1 : ℝ), G_e s ^ (2 : ℝ)
        ≤ ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal c₀⁻¹ * G_e s :=
          setLIntegral_mono (measurable_const.mul
            ((volume : Measure R4).measurable_decreasingRearrangement _)) hanti
      _ = ENNReal.ofReal c₀⁻¹ * ∫⁻ s in Ioi (1 : ℝ), G_e s :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c₀⁻¹ * ∫⁻ s in Ioi (0 : ℝ), G_e s :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) bot_le
      _ = ENNReal.ofReal (c₀⁻¹ ^ 2) := by
          rw [hG_e_int, ← ENNReal.ofReal_mul (inv_nonneg.2 hc₀.le), sq]
  let φ₀ : ℝ → ℝ := fun σ ↦ Real.exp (-σ / 2) * (g_e (Real.exp (-σ))).toReal
  have hg_e_meas : Measurable g_e := (volume : Measure R4).measurable_decreasingRearrangement _
  have hφ₀_meas : Measurable φ₀ :=
    ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).mul
      (ENNReal.measurable_toReal.comp (hg_e_meas.comp
        (Real.continuous_exp.measurable.comp measurable_neg))))
  have hφ₀_nn : ∀ σ, 0 ≤ φ₀ σ := fun σ ↦ mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hφ₀_eq : ∀ σ ∈ Ioi (0 : ℝ), ENNReal.ofReal (φ₀ σ ^ 2) =
      ENNReal.ofReal (Real.exp (-σ)) * g_e (Real.exp (-σ)) ^ (2 : ℝ) := by
    intro σ hσ
    have hs_pos : 0 < Real.exp (-σ) := Real.exp_pos _
    have hfin := decreasingRearrangement_enorm_lt_top_of_memLp hg_mem hs_pos
    dsimp only [φ₀]
    rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-σ / 2) = -σ by ring,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.rpow_two,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne]
  set m₁_enn : ℝ≥0∞ := ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (φ₀ σ ^ 2)
  set m₂_enn : ℝ≥0∞ := ∫⁻ s in Ioi (1 : ℝ), g_e s ^ (2 : ℝ)
  have hm₁_eq : m₁_enn = ∫⁻ s in Ioc 0 1, g_e s ^ (2 : ℝ) := by
    rw [lintegral_Ioc_zero_one_comp_exp_neg (fun s ↦ g_e s ^ (2 : ℝ))]
    exact setLIntegral_congr_fun measurableSet_Ioi hφ₀_eq
  have hm₁₂_le : m₁_enn + m₂_enn ≤ 1 := by
    rw [hm₁_eq, ← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hg_e_sq_int
  have hm₁_ne_top : m₁_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_add_right le_rfl |>.trans hm₁₂_le)
  have hm₂_ne_top : m₂_enn ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_add_left le_rfl |>.trans hm₁₂_le)
  set m₁ : ℝ := m₁_enn.toReal
  set m₂ : ℝ := m₂_enn.toReal
  have hm₁_nn : 0 ≤ m₁ := ENNReal.toReal_nonneg
  have hm₂_nn : 0 ≤ m₂ := ENNReal.toReal_nonneg
  have hm₁₂_real : m₁ + m₂ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ENNReal.ofReal_add hm₁_nn hm₂_nn, ENNReal.ofReal_toReal hm₁_ne_top,
      ENNReal.ofReal_toReal hm₂_ne_top, ENNReal.ofReal_one]
    exact hm₁₂_le
  let φ : ℝ → ℝ := fun σ ↦ if m₁ = 0 then 0 else (Real.sqrt m₁)⁻¹ * φ₀ σ
  have hφ_meas : Measurable φ :=
    Measurable.ite (MeasurableSet.const _) measurable_const (measurable_const.mul hφ₀_meas)
  have hφ_nn : ∀ σ, 0 ≤ φ σ := fun σ ↦ by
    dsimp only [φ]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (hφ₀_nn σ)
  have hφ_lint : ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (φ σ ^ 2) ≤ 1 := by
    by_cases hm : m₁ = 0
    · have : (fun σ : ℝ ↦ ENNReal.ofReal (φ σ ^ 2)) = fun _ ↦ 0 := by
        ext σ; simp [φ, hm]
      rw [this, lintegral_zero]
      exact zero_le_one
    · have hm_pos : 0 < m₁ := lt_of_le_of_ne hm₁_nn (Ne.symm hm)
      have heq : ∀ σ, ENNReal.ofReal (φ σ ^ 2) =
          ENNReal.ofReal m₁⁻¹ * ENNReal.ofReal (φ₀ σ ^ 2) := fun σ ↦ by
        dsimp only [φ]
        simp only [hm, ↓reduceIte]
        rw [mul_pow, inv_pow, Real.sq_sqrt hm₁_nn, ENNReal.ofReal_mul (inv_nonneg.2 hm₁_nn)]
      simp_rw [heq]
      have hm1_def : (∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (φ₀ σ ^ 2)) = m₁_enn := rfl
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm1_def,
        ← ENNReal.ofReal_toReal hm₁_ne_top]
      change ENNReal.ofReal m₁⁻¹ * ENNReal.ofReal m₁ ≤ 1
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm₁_nn), inv_mul_cancel₀ hm_pos.ne',
        ENNReal.ofReal_one]
  let Y : ℝ → ℝ := fun τ ↦ ∫ σ in Ioi (0 : ℝ), Real.adamsExpKernel 2 (τ - σ) * φ σ
  have hφ_memLp : MemLp φ 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq hφ_meas.aestronglyMeasurable).2 ?_
    refine ⟨(hφ_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    have h_en : (∫⁻ σ in Ioi (0 : ℝ), ‖φ σ ^ 2‖ₑ) ≤ 1 := by
      simpa only [Real.eNorm_eq_ofReal (sq_nonneg _)] using hφ_lint
    exact h_en.trans_lt ENNReal.one_lt_top
  have hY_int : ∀ {τ : ℝ}, 0 < τ →
      IntegrableOn (fun σ : ℝ ↦ Real.adamsExpKernel 2 (τ - σ) * φ σ) (Ioi 0) := fun hτ ↦
    (adamsExpKernel_two_memLp_Ioi hτ).integrable_mul hφ_memLp
  have hφ₀_zero_of_m₁ : m₁ = 0 → ∀ᵐ σ ∂(volume.restrict (Ioi 0)), φ₀ σ = 0 := by
    intro hm0
    have h0 : ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (φ₀ σ ^ 2) = 0 := by
      change m₁_enn = 0
      rw [← ENNReal.ofReal_toReal hm₁_ne_top]
      change ENNReal.ofReal m₁ = 0
      rw [hm0, ENNReal.ofReal_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (hφ₀_meas.pow_const 2))).1 h0
    refine hae.mono fun σ hσ ↦ ?_
    change ENNReal.ofReal (φ₀ σ ^ 2) = 0 at hσ
    rw [ENNReal.ofReal_eq_zero] at hσ
    exact sq_eq_zero_iff.1 (le_antisymm hσ (sq_nonneg _))
  have h_oneil_tau : ∀ {τ : ℝ}, 0 < τ →
      4 * Real.sqrt 2 * π * (u_e (Real.exp (-τ))).toReal ≤
        Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂ := by
    intro τ hτ
    set t : ℝ := Real.exp (-τ)
    have ht : 0 < t := Real.exp_pos _
    have ht1 : t < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos hτ)
    have htμ : ENNReal.ofReal t ≤ (volume : Measure R4) Set.univ := by simp
    have : IsAtomless (volume : Measure R4) :=
      isAtomless_iff_nullSingletonClass.mpr inferInstance
    have hu_le_max : u_e t ≤
        (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(u.toL2CLM : R4 → ℝ) x‖ₑ) t :=
      (volume : Measure R4).decreasingRearrangement_le_maximalRearrangement _ t
    have h_max_eq :
        (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(u.toL2CLM : R4 → ℝ) x‖ₑ) t =
          (volume : Measure R4).maximalRearrangement
            (fun x ↦ ‖(G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (gLp : R4 → ℝ)) x‖ₑ) t :=
      congrFun ((volume : Measure R4).maximalRearrangement_congr_ae
        (hconv_ae.mono fun x hx ↦
          show ‖(u.toL2CLM : R4 → ℝ) x‖ₑ =
            ‖(G ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (gLp : R4 → ℝ)) x‖ₑ by rw [hx])) t
    have honeil :=
      (volume : Measure R4).oneil_maximalRearrangement_convolution_lsmul_le
        hG_int.aestronglyMeasurable hg_mem.aestronglyMeasurable ht htμ
    have hGe_le : ∀ x : R4, ‖G x‖ₑ = ENNReal.ofReal (G x) := fun x ↦ Real.eNorm_eq_ofReal (hG_nn x)
    have hGe_eq : (fun x : R4 ↦ ‖G x‖ₑ) = fun x : R4 ↦ ENNReal.ofReal (G x) := funext hGe_le
    have hterm1 : ENNReal.ofReal (4 * Real.sqrt 2 * π) *
        (ENNReal.ofReal t * (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
          (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t) ≤
        ∫⁻ σ in Ioi τ, ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) := by
      have hGmax := ProbabilityTheory.maximalRearrangement_shiftedBesselKernel_two_le hc₀ ht
      rw [← hGe_eq] at hGmax
      have h_mul_g := (volume : Measure R4).ofReal_mul_maximalRearrangement
        (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t
      have hrearr : ENNReal.ofReal t *
          (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
          (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t =
          (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
            (ENNReal.ofReal t *
              (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t) := by
        ring
      rw [hrearr, h_mul_g]
      have h1 : ENNReal.ofReal (4 * Real.sqrt 2 * π) *
          ((volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
            ∫⁻ s in Ioc 0 t, g_e s) ≤
          ENNReal.ofReal (2 * t ^ (-(1 / 2 : ℝ))) * ∫⁻ s in Ioc 0 t, g_e s := by
        rw [← mul_assoc]
        gcongr
        refine (mul_le_mul_right hGmax _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg ht.le]
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
        have hpi_ne : π ≠ 0 := Real.pi_ne_zero
        have ht_rpow_ne : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        field_simp
        ring
      refine h1.trans_eq ?_
      rw [show t = Real.exp (-τ) from rfl, lintegral_Ioc_zero_exp_neg_comp τ g_e,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
      have hσ_gt : τ < σ := hσ
      have hs_pos : 0 < Real.exp (-σ) := Real.exp_pos _
      have hg_fin : g_e (Real.exp (-σ)) < ⊤ :=
        decreasingRearrangement_enorm_lt_top_of_memLp hg_mem hs_pos
      have ht_pow : Real.exp (-τ) ^ (-(1 / 2 : ℝ)) = Real.exp (τ / 2) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [ht_pow, ← ENNReal.ofReal_toReal hg_fin.ne, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.adamsExpKernel_of_neg 2 (sub_neg.2 hσ_gt)]
      dsimp only [φ₀]
      have hexp : Real.exp (τ / 2) * Real.exp (-σ) =
          Real.exp ((τ - σ) / 2) * Real.exp (-σ / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc 2 * Real.exp (τ / 2) * Real.exp (-σ) * (g_e (Real.exp (-σ))).toReal
          = 2 * (Real.exp (τ / 2) * Real.exp (-σ)) * (g_e (Real.exp (-σ))).toReal := by ring
        _ = 2 * (Real.exp ((τ - σ) / 2) * Real.exp (-σ / 2)) *
              (g_e (Real.exp (-σ))).toReal := by rw [hexp]
        _ = 2 * Real.exp ((τ - σ) / 2) *
              (Real.exp (-σ / 2) * (g_e (Real.exp (-σ))).toReal) := by ring
    have hterm2 : ENNReal.ofReal (4 * Real.sqrt 2 * π) *
        ∫⁻ s in Ioc t 1, G_e s * g_e s ≤
        ∫⁻ σ in Ioo 0 τ, ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) := by
      have hG_s : ∀ s ∈ Ioc t 1, ENNReal.ofReal (4 * Real.sqrt 2 * π) * G_e s ≤
          ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := fun s hs ↦ by
        have hs0 : 0 < s := ht.trans hs.1
        have hGs := ProbabilityTheory.decreasingRearrangement_shiftedBesselKernel_two_le hc₀ hs0
        have hGs' : G_e s ≤ ENNReal.ofReal (4 * Real.sqrt 2 * π * s ^ (1 / 2 : ℝ))⁻¹ := by
          simpa only [G_e, hGe_eq] using hGs
        refine (mul_le_mul_right hGs' _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg hs0.le]
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
        have hpi_ne : π ≠ 0 := Real.pi_ne_zero
        have hs_rpow_ne : s ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hs0 _).ne'
        field_simp
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ s in Ioc t 1, ENNReal.ofReal (4 * Real.sqrt 2 * π) * (G_e s * g_e s)
          ≤ ∫⁻ s in Ioc t 1, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) * g_e s := by
            refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
            rw [← mul_assoc]
            gcongr
            exact hG_s s hs
        _ = ∫⁻ σ in Ioo 0 τ,
              ENNReal.ofReal (Real.exp (-σ)) *
                (ENNReal.ofReal (Real.exp (-σ) ^ (-(1 / 2 : ℝ))) * g_e (Real.exp (-σ))) := by
            rw [show t = Real.exp (-τ) from rfl, lintegral_Ioc_exp_neg_one_comp τ]
        _ = ∫⁻ σ in Ioo 0 τ, ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
            have hs_pos : 0 < Real.exp (-σ) := Real.exp_pos _
            have hg_fin : g_e (Real.exp (-σ)) < ⊤ :=
              decreasingRearrangement_enorm_lt_top_of_memLp hg_mem hs_pos
            have hpow_σ : Real.exp (-σ) ^ (-(1 / 2 : ℝ)) = Real.exp (σ / 2) := by
              rw [← Real.exp_mul]; congr 1; ring
            rw [hpow_σ, ← ENNReal.ofReal_toReal hg_fin.ne, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              Real.adamsExpKernel_of_nonneg 2 (sub_nonneg.2 hσ.2.le), one_mul]
            congr 1
            dsimp only [φ₀]
            calc Real.exp (-σ) * Real.exp (σ / 2) * (g_e (Real.exp (-σ))).toReal
                = (Real.exp (-σ + σ / 2)) * (g_e (Real.exp (-σ))).toReal := by
                  rw [← Real.exp_add]
              _ = Real.exp (-σ / 2) * (g_e (Real.exp (-σ))).toReal := by
                  congr 2; ring
    have hterm12 : ENNReal.ofReal (4 * Real.sqrt 2 * π) *
        (ENNReal.ofReal t * (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
          (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t +
          ∫⁻ s in Ioc t 1, G_e s * g_e s) ≤
        ENNReal.ofReal (Real.sqrt m₁ * Y τ) := by
      have h_split_Ioi :
          ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) =
          (∫⁻ σ in Ioo 0 τ, ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ)) +
            (∫⁻ σ in Ioi τ, ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ)) := by
        have hdisj : Disjoint (Ioo 0 τ) (Ioi τ) :=
          Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx1.2.not_gt hx2
        have hae : (Ioo 0 τ ∪ Ioi τ : Set ℝ) =ᵐ[volume] Ioi 0 := by
          rw [← Ioo_union_Ici_eq_Ioi hτ]
          exact Filter.EventuallyEqSet.union Filter.EventuallyEqSet.rfl
            (Ioi_ae_eq_Ici (μ := volume) (a := τ))
        rw [Measure.restrict_congr_set hae.symm, lintegral_union measurableSet_Ioi hdisj]
      have h_eq_Y : ∫⁻ σ in Ioi (0 : ℝ), ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) =
          ENNReal.ofReal (Real.sqrt m₁ * Y τ) := by
        by_cases hm : m₁ = 0
        · rw [hm, Real.sqrt_zero, zero_mul, ENNReal.ofReal_zero]
          refine (lintegral_eq_zero_iff' ?_).2 ?_
          · exact (ENNReal.measurable_ofReal.comp
              (((Real.measurable_adamsExpKernel 2).comp
                (measurable_const.sub measurable_id)).mul hφ₀_meas)).aemeasurable
          · filter_upwards [hφ₀_zero_of_m₁ hm] with σ hσ
            simp [hσ]
        · have hm_pos : 0 < m₁ := lt_of_le_of_ne hm₁_nn (Ne.symm hm)
          have hscale : ∀ σ : ℝ,
              ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ₀ σ) =
                ENNReal.ofReal (Real.sqrt m₁) *
                  ENNReal.ofReal (Real.adamsExpKernel 2 (τ - σ) * φ σ) := fun σ ↦ by
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
            congr 1
            dsimp only [φ]
            simp only [hm, ↓reduceIte]
            rw [mul_left_comm (Real.sqrt m₁), ← mul_assoc (Real.sqrt m₁),
              mul_inv_cancel₀ (Real.sqrt_pos.2 hm_pos).ne', one_mul]
          simp_rw [hscale]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal (hY_int hτ) (.of_forall fun σ ↦
              mul_nonneg (Real.adamsExpKernel_nonneg zero_le_two _) (hφ_nn σ)),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      rw [mul_add, ← h_eq_Y, h_split_Ioi, add_comm (∫⁻ σ in Ioo 0 τ, _)]
      exact add_le_add hterm1 hterm2
    have hterm3 : ENNReal.ofReal (4 * Real.sqrt 2 * π) * ∫⁻ s in Ioi (1 : ℝ), G_e s * g_e s ≤
        ENNReal.ofReal (C₁ * Real.sqrt m₂) := by
      have hG_tail_int : IntegrableOn (fun s ↦ (G_e s).toReal ^ 2) (Ioi 1) := by
        have hmeas : Measurable (fun s ↦ (G_e s).toReal ^ 2) :=
          (ENNReal.measurable_toReal.comp
            ((volume : Measure R4).measurable_decreasingRearrangement _)).pow_const 2
        refine ⟨hmeas.aestronglyMeasurable, ?_⟩
        have h_en : ∫⁻ s in Ioi (1 : ℝ), ‖(G_e s).toReal ^ 2‖ₑ ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
          calc ∫⁻ s in Ioi (1 : ℝ), ‖(G_e s).toReal ^ 2‖ₑ
              = ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal ((G_e s).toReal ^ 2) := by
                refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
                  Real.eNorm_eq_ofReal (sq_nonneg _)
            _ ≤ ∫⁻ s in Ioi (1 : ℝ), G_e s ^ (2 : ℝ) := by
                refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
                rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
                exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
            _ ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := hG_e_sq_tail
        exact h_en.trans_lt ENNReal.ofReal_lt_top
      have hg_tail_int : IntegrableOn (fun s ↦ (g_e s).toReal ^ 2) (Ioi 1) := by
        have hmeas : Measurable (fun s ↦ (g_e s).toReal ^ 2) :=
          (ENNReal.measurable_toReal.comp hg_e_meas).pow_const 2
        refine ⟨hmeas.aestronglyMeasurable, ?_⟩
        have h_en : ∫⁻ s in Ioi (1 : ℝ), ‖(g_e s).toReal ^ 2‖ₑ ≤ m₂_enn := by
          calc ∫⁻ s in Ioi (1 : ℝ), ‖(g_e s).toReal ^ 2‖ₑ
              = ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal ((g_e s).toReal ^ 2) := by
                refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦
                  Real.eNorm_eq_ofReal (sq_nonneg _)
            _ ≤ ∫⁻ s in Ioi (1 : ℝ), g_e s ^ (2 : ℝ) := by
                refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
                rw [ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
                exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
            _ = m₂_enn := rfl
        exact h_en.trans_lt hm₂_ne_top.lt_top
      have hG_m : MemLp (fun s ↦ (G_e s).toReal) 2 (volume.restrict (Ioi 1)) :=
        (memLp_two_iff_integrable_sq
          (ENNReal.measurable_toReal.comp
            ((volume : Measure R4).measurable_decreasingRearrangement _)).aestronglyMeasurable).2
          hG_tail_int
      have hg_m : MemLp (fun s ↦ (g_e s).toReal) 2 (volume.restrict (Ioi 1)) :=
        (memLp_two_iff_integrable_sq
          (ENNReal.measurable_toReal.comp hg_e_meas).aestronglyMeasurable).2 hg_tail_int
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        (by simpa using hG_m) (by simpa using hg_m)
      have hG_sq_val : (∫ s in Ioi (1 : ℝ), (G_e s).toReal ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ c₀⁻¹ := by
        rw [← Real.sqrt_eq_rpow]
        refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (inv_nonneg.2 hc₀.le))
        rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal
            (by simpa only [Real.rpow_two] using hG_tail_int.integrable)
            (.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        calc ∫⁻ s in Ioi (1 : ℝ), ENNReal.ofReal ((G_e s).toReal ^ (2 : ℝ))
            ≤ ∫⁻ s in Ioi (1 : ℝ), G_e s ^ (2 : ℝ) := by
              refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
              rw [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
              exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
          _ ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := hG_e_sq_tail
      have hg_sq_val : (∫ s in Ioi (1 : ℝ), (g_e s).toReal ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          Real.sqrt m₂ := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_sqrt ?_
        rw [← ENNReal.ofReal_le_ofReal_iff hm₂_nn,
          ofReal_integral_eq_lintegral_ofReal
            (by simpa only [Real.rpow_two] using hg_tail_int.integrable)
            (.of_forall fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ENNReal.ofReal_toReal hm₂_ne_top]
        refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
        rw [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        exact pow_le_pow_left' ENNReal.ofReal_toReal_le 2
      have h_int_eq : ∫⁻ s in Ioi (1 : ℝ), G_e s * g_e s =
          ENNReal.ofReal (∫ s in Ioi (1 : ℝ), (G_e s).toReal * (g_e s).toReal) := by
        rw [ofReal_integral_eq_lintegral_ofReal (f := fun s ↦ (G_e s).toReal * (g_e s).toReal)
          (hG_m.integrable_mul hg_m)
          (.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
        have hs0 : 0 < s := zero_lt_one.trans hs
        have hg_fin := decreasingRearrangement_enorm_lt_top_of_memLp hg_mem hs0
        have hG_fin : G_e s < ⊤ :=
          (((volume : Measure R4).antitone_decreasingRearrangement _ hs.le).trans
            hG_e_one_le).trans_lt ENNReal.ofReal_lt_top
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hG_fin.ne, ENNReal.ofReal_toReal hg_fin.ne]
      rw [h_int_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_prod : ∫ s in Ioi (1 : ℝ), (G_e s).toReal * (g_e s).toReal ≤ c₀⁻¹ * Real.sqrt m₂ :=
        hcs.trans (mul_le_mul hG_sq_val hg_sq_val (Real.rpow_nonneg
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
          _) (inv_nonneg.2 hc₀.le))
      calc 4 * Real.sqrt 2 * π * ∫ s in Ioi (1 : ℝ), (G_e s).toReal * (g_e s).toReal
          ≤ 4 * Real.sqrt 2 * π * (c₀⁻¹ * Real.sqrt m₂) := by gcongr
        _ = C₁ * Real.sqrt m₂ := by dsimp only [C₁]; ring
    have hsplit_Ioi : ∫⁻ s in Ioi t, G_e s * g_e s =
        (∫⁻ s in Ioc t 1, G_e s * g_e s) + ∫⁻ s in Ioi 1, G_e s * g_e s := by
      rw [← Ioc_union_Ioi_eq_Ioi ht1.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    have hfin_u := decreasingRearrangement_enorm_lt_top_of_memLp hu_mem ht
    have h_all : ENNReal.ofReal (4 * Real.sqrt 2 * π * (u_e t).toReal) ≤
        ENNReal.ofReal (Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin_u.ne]
      have hu_bound : u_e t ≤
          ENNReal.ofReal t * (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
            (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t +
            ∫⁻ s in Ioi t, G_e s * g_e s :=
        hu_le_max.trans (h_max_eq ▸ honeil)
      calc ENNReal.ofReal (4 * Real.sqrt 2 * π) * u_e t
          ≤ ENNReal.ofReal (4 * Real.sqrt 2 * π) *
              (ENNReal.ofReal t * (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
                (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t +
                ∫⁻ s in Ioi t, G_e s * g_e s) := by gcongr
        _ = ENNReal.ofReal (4 * Real.sqrt 2 * π) *
              (ENNReal.ofReal t * (volume : Measure R4).maximalRearrangement (fun x ↦ ‖G x‖ₑ) t *
                (volume : Measure R4).maximalRearrangement (fun x ↦ ‖(gLp : R4 → ℝ) x‖ₑ) t +
                ∫⁻ s in Ioc t 1, G_e s * g_e s) +
              ENNReal.ofReal (4 * Real.sqrt 2 * π) * ∫⁻ s in Ioi 1, G_e s * g_e s := by
            rw [hsplit_Ioi]; ring
        _ ≤ ENNReal.ofReal (Real.sqrt m₁ * Y τ) + ENNReal.ofReal (C₁ * Real.sqrt m₂) :=
            add_le_add hterm12 hterm3
        _ = ENNReal.ofReal (Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂) := by
            refine (ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _) ?_) (by positivity)).symm
            exact setIntegral_nonneg measurableSet_Ioi fun σ _ ↦
              mul_nonneg (Real.adamsExpKernel_nonneg zero_le_two _) (hφ_nn σ)
    have hY_nn : 0 ≤ Y τ := setIntegral_nonneg measurableSet_Ioi fun σ _ ↦
      mul_nonneg (Real.adamsExpKernel_nonneg zero_le_two _) (hφ_nn σ)
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hY_nn)
      (by positivity))).1 h_all
  have hhead_le : ∫⁻ t in Ioc 0 1, ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1) ≤
      ENNReal.ofReal C_head := by
    rw [lintegral_Ioc_zero_one_comp_exp_neg]
    have hpt : ∀ τ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-τ)) *
          ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2) - 1) ≤
        ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
          ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)) +
        ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) * ENNReal.ofReal (Real.exp (-τ)) := by
      intro τ hτ
      have hlin := h_oneil_tau hτ
      have hY_nn : 0 ≤ Y τ := setIntegral_nonneg measurableSet_Ioi fun σ _ ↦
        mul_nonneg (Real.adamsExpKernel_nonneg zero_le_two _) (hφ_nn σ)
      have hsq_lin : 32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2 ≤ Y τ ^ 2 + C₁ ^ 2 := by
        have hlhs : (4 * Real.sqrt 2 * π * (u_e (Real.exp (-τ))).toReal) ^ 2 =
            32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
        have hcs_real : (Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂) ^ 2 ≤
            (m₁ + m₂) * (Y τ ^ 2 + C₁ ^ 2) := by
          have h1 : (Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂) ^ 2 =
              (Real.sqrt m₁ ^ 2 + Real.sqrt m₂ ^ 2) * (Y τ ^ 2 + C₁ ^ 2) -
                (Real.sqrt m₁ * C₁ - Real.sqrt m₂ * Y τ) ^ 2 := by ring
          rw [Real.sq_sqrt hm₁_nn, Real.sq_sqrt hm₂_nn] at h1
          linarith [sq_nonneg (Real.sqrt m₁ * C₁ - Real.sqrt m₂ * Y τ)]
        have hmul1 : (m₁ + m₂) * (Y τ ^ 2 + C₁ ^ 2) ≤ 1 * (Y τ ^ 2 + C₁ ^ 2) :=
          mul_le_mul_of_nonneg_right hm₁₂_real (by positivity)
        have hsq_u : (4 * Real.sqrt 2 * π * (u_e (Real.exp (-τ))).toReal) ^ 2 ≤
            (Real.sqrt m₁ * Y τ + C₁ * Real.sqrt m₂) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hlin 2
        linarith
      have hY_exp : 0 ≤ Real.exp (Y τ ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
      have hC1_exp : 0 ≤ Real.exp (C₁ ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul hC1_exp,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC1_exp (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : Real.exp (32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2) - 1 ≤
          Real.exp (C₁ ^ 2) * (Real.exp (Y τ ^ 2) - 1) + (Real.exp (C₁ ^ 2) - 1) := by
        have h1 := Real.exp_le_exp.2 hsq_lin
        rw [Real.exp_add] at h1
        linarith
      calc Real.exp (-τ) * (Real.exp (32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2) - 1)
          ≤ Real.exp (-τ) *
              (Real.exp (C₁ ^ 2) * (Real.exp (Y τ ^ 2) - 1) + (Real.exp (C₁ ^ 2) - 1)) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
        _ = Real.exp (C₁ ^ 2) * ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)) +
              (Real.exp (C₁ ^ 2) - 1) * Real.exp (-τ) := by ring
    have ha1 : AEMeasurable
        (fun τ ↦ ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
          ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)))
        (volume.restrict (Ioi 0)) := by
      have hm_adams : Measurable (fun τ : ℝ ↦
          ∫ σ in Ioi (0 : ℝ), Real.adamsExpKernel 2 (τ - σ) * φ σ) :=
        ((Real.measurable_adamsExpKernel 2).comp
          (measurable_fst.sub measurable_snd)).mul
            (hφ_meas.comp measurable_snd) |>.stronglyMeasurable.integral_prod_right.measurable
      exact (measurable_const.mul (ENNReal.measurable_ofReal.comp
        (((Real.continuous_exp.measurable.comp (hm_adams.pow_const 2)).sub_const 1).mul
          (Real.continuous_exp.measurable.comp measurable_neg)))).aemeasurable
    have hsplit_rhs :
        ∫⁻ τ in Ioi (0 : ℝ),
          (ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
            ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)) +
          ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) * ENNReal.ofReal (Real.exp (-τ))) =
        ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
          (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ))) +
          ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) *
            ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) := by
      rw [lintegral_add_left' ha1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) *
            ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e (Real.exp (-τ))).toReal ^ 2) - 1)
        ≤ ∫⁻ τ in Ioi (0 : ℝ),
            (ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
              ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)) +
            ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) * ENNReal.ofReal (Real.exp (-τ))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (Real.exp (C₁ ^ 2)) *
            (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ))) +
            ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) *
              ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ)) := hsplit_rhs
      _ ≤ ENNReal.ofReal (Real.exp (C₁ ^ 2)) * ENNReal.ofReal C_adams +
            ENNReal.ofReal (Real.exp (C₁ ^ 2) - 1) * 1 := by
          have h_Y_adams : ∫⁻ τ in Ioi (0 : ℝ),
              ENNReal.ofReal ((Real.exp (Y τ ^ 2) - 1) * Real.exp (-τ)) ≤
              ENNReal.ofReal C_adams := h_adams hφ_meas hφ_nn hφ_lint
          refine add_le_add (mul_le_mul_of_nonneg_left h_Y_adams ?_)
            (mul_le_mul_of_nonneg_left lintegral_exp_neg_Ioi_zero.le ?_) <;> exact bot_le
      _ = ENNReal.ofReal C_head := by
          rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_add (by positivity) (sub_nonneg.2 (Real.one_le_exp (sq_nonneg _)))]
  have htail_le :
      ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1) ≤
      ENNReal.ofReal C_tail := by
    have hpt : ∀ t ∈ Ioi (1 : ℝ),
        ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1) ≤
          ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) * u_e t ^ (2 : ℝ) := by
      intro t ht
      have ht_gt1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht_gt1
      have hfin_u := decreasingRearrangement_enorm_lt_top_of_memLp hu_mem ht0
      have htu_le : ENNReal.ofReal t * u_e t ^ (2 : ℝ) ≤ ENNReal.ofReal (c₀⁻¹ ^ 2) := by
        have h1 : ENNReal.ofReal t * u_e t ^ (2 : ℝ) ≤ ∫⁻ s in Ioc 0 t, u_e s ^ (2 : ℝ) := by
          calc ENNReal.ofReal t * u_e t ^ (2 : ℝ)
              = ∫⁻ _ in Ioc 0 t, u_e t ^ (2 : ℝ) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
            _ ≤ ∫⁻ s in Ioc 0 t, u_e s ^ (2 : ℝ) :=
                setLIntegral_mono (ENNReal.continuous_rpow_const.measurable.comp
                  ((volume : Measure R4).measurable_decreasingRearrangement _))
                  fun s hs ↦ ENNReal.rpow_le_rpow
                    ((volume : Measure R4).antitone_decreasingRearrangement _ hs.2) (by norm_num)
        exact h1.trans ((lintegral_mono_set Ioc_subset_Ioi_self).trans hu_e_sq_int)
      have hu_sq_le : (u_e t).toReal ^ 2 ≤ c₀⁻¹ ^ 2 := by
        have hle1 : ENNReal.ofReal (u_e t).toReal ^ 2 ≤ ENNReal.ofReal t * u_e t ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_toReal hfin_u.ne, ENNReal.rpow_two]
          exact le_mul_of_one_le_left (sq_nonneg _) (ENNReal.one_le_ofReal.2 ht_gt1.le)
        have hle2 := hle1.trans htu_le
        rw [← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at hle2
        exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hle2
      have hpow_bd : Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1 ≤
          Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2) * (u_e t).toReal ^ 2 := by
        set z := 32 * π ^ 2 * (u_e t).toReal ^ 2
        set R := 32 * π ^ 2 * c₀⁻¹ ^ 2
        have hz0 : 0 ≤ z := by positivity
        have hzR : z ≤ R := mul_le_mul_of_nonneg_left hu_sq_le (by positivity)
        have hexp_bound : Real.exp z - 1 ≤ Real.exp R * z := by
          have hexp_neg : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
          have hmul : Real.exp z * (1 - z) ≤ 1 := by
            calc Real.exp z * (1 - z) ≤ Real.exp z * Real.exp (-z) :=
                  mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have h1 : Real.exp z - 1 ≤ Real.exp z * z := by linarith
          calc Real.exp z - 1 ≤ Real.exp z * z := h1
            _ ≤ Real.exp R * z := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hzR) hz0
        linarith [show Real.exp R * z = Real.exp R * (32 * π ^ 2) * (u_e t).toReal ^ 2 by
          dsimp only [z]; ring]
      calc ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1)
          ≤ ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2) *
              (u_e t).toReal ^ 2) := ENNReal.ofReal_le_ofReal hpow_bd
        _ = ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) *
              u_e t ^ (2 : ℝ) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal hfin_u.ne, ENNReal.rpow_two]
    calc ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (32 * π ^ 2 * (u_e t).toReal ^ 2) - 1)
        ≤ ∫⁻ t in Ioi (1 : ℝ),
            ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) *
              u_e t ^ (2 : ℝ) := setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) *
            ∫⁻ t in Ioi (1 : ℝ), u_e t ^ (2 : ℝ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) *
            ∫⁻ t in Ioi (0 : ℝ), u_e t ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) bot_le
      _ ≤ ENNReal.ofReal (Real.exp (32 * π ^ 2 * c₀⁻¹ ^ 2) * (32 * π ^ 2)) *
            ENNReal.ofReal (c₀⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left hu_e_sq_int bot_le
      _ = ENNReal.ofReal C_tail := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_exp_sq_sub_one_eq_decreasingRearrangement (by positivity) u,
    ← Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add hhead_le htail_le).trans ?_
  rw [← ENNReal.ofReal_add hC_head_pos.le hC_tail_nn]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

private theorem integrable_and_integral_of_lintegral_ofReal_le {f : R4 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nn : ∀ x : R4, 0 ≤ f x)
    {C : ℝ} (hC_nn : 0 ≤ C) (hle : ∫⁻ x : R4, ENNReal.ofReal (f x) ≤ ENNReal.ofReal C) :
    Integrable f volume ∧ ∫ x : R4, f x ≤ C := by
  have hfin : (∫⁻ x : R4, ‖f x‖ₑ) < ⊤ := by
    have h_en : (fun x : R4 ↦ ‖f x‖ₑ) = fun x : R4 ↦ ENNReal.ofReal (f x) := funext fun x ↦
      Real.eNorm_eq_ofReal (hf_nn x)
    rw [h_en]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable f volume := ⟨hf_meas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall hf_nn)]
  exact hle

/-! ### Theorem 1.2 and Theorem A (Ruf–Sani) -/

/-- **Theorem 1.2 (critical Adams inequality on `ℝ⁴`)** (`dim4-2.tex`, eq. (1.13), lines 205–209):
for all constants `τ > 0` and `σ > 0`, `∫_{ℝ⁴} (e^{32π² u²} - 1) dx` is uniformly bounded over
all `u ∈ W^{2,2}(ℝ⁴)` satisfying `∫_{ℝ⁴} (|Δu|² + τ|∇u|² + σ u²) dx ≤ 1`. -/
theorem theorem_1_2_bound {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4, sobolevWeightedEnergy τ σ u ≤ 1 →
      Integrable (fun x : R4 ↦ Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) volume ∧
        ∫ x : R4, (Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) ≤ C := by
  set c₀ : ℝ := min (τ / 2) (Real.sqrt σ)
  have hc₀ : 0 < c₀ := lt_min (half_pos hτ) (Real.sqrt_pos.2 hσ)
  obtain ⟨C, hC, hcore⟩ := theorem_1_2_critical_core hc₀
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have htau : 2 * c₀ ≤ τ := by linarith [min_le_left (τ / 2) (Real.sqrt σ)]
  have hsig : c₀ ^ 2 ≤ σ := by
    calc c₀ ^ 2 ≤ (Real.sqrt σ) ^ 2 :=
          pow_le_pow_left₀ hc₀.le (min_le_right (τ / 2) (Real.sqrt σ)) 2
      _ = σ := Real.sq_sqrt hσ.le
  have hu' : sobolevWeightedEnergy (2 * c₀) (c₀ ^ 2) u ≤ 1 :=
    (sobolevWeightedEnergy_mono htau hsig u).trans hu
  have hmeas : AEStronglyMeasurable
      (fun x : R4 ↦ Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
      continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
  exact integrable_and_integral_of_lintegral_ofReal_le hmeas
    (fun x ↦ sub_nonneg.2 (Real.one_le_exp (by positivity))) hC.le (hcore u hu')

/-- **Theorem 1.2 (finiteness for all exponents)** (`dim4-2.tex`, eq. (1.12), lines 202–204):
for every `α > 0` and every `u ∈ W^{2,2}(ℝ⁴)`, `e^{α u²} - 1 ∈ L¹(ℝ⁴)`. -/
theorem theorem_1_2_integrable {α : ℝ} (hα : 0 < α) (u : H2R4) :
    Integrable (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume := by
  have hcl : DenseRange fun φ : 𝓓((⊤ : Opens R4), ℝ) ↦
      (⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩ : H2R4) := by
    have hsurj : Function.Surjective fun w : TauCeti.Wkp (volume : Measure R4) ⊤ 2 2 ↦
        (⟨w⟩ : H2R4) := fun w ↦ ⟨w.toWkp, rfl⟩
    have hcont : Continuous fun w : TauCeti.Wkp (volume : Measure R4) ⊤ 2 2 ↦ (⟨w⟩ : H2R4) :=
      (TauCeti.LaplacianH2Space.toWkpCLE (E := R4)).continuous_invFun.congr fun w ↦
        TauCeti.LaplacianH2Space.toWkpCLE_symm_apply w
    exact hsurj.denseRange.comp
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top 2) hcont
  have hev : ∃ φ : 𝓓((⊤ : Opens R4), ℝ),
      ‖u - ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩‖ <
        (Real.sqrt (4 * α))⁻¹ := by
    obtain ⟨w, hw, ⟨φ, rfl⟩⟩ := hcl.inter_open_nonempty (Metric.ball u (Real.sqrt (4 * α))⁻¹)
      Metric.isOpen_ball ⟨u, Metric.mem_ball_self (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))⟩
    refine ⟨φ, ?_⟩
    simpa only [Metric.mem_ball, dist_comm, dist_eq_norm] using hw
  obtain ⟨φ, hφ_dist⟩ := hev
  let u₀ : H2R4 := ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩
  let v : H2R4 := Real.sqrt (2 * α) • (u - u₀)
  have hv_energy : sobolevWeightedEnergy 1 1 v ≤ 1 := by
    rw [sobolevWeightedEnergy_smul, Real.sq_sqrt (by positivity)]
    have h1 := sobolevWeightedEnergy_one_one_le_two_norm_sq (u - u₀)
    have h2 : ‖u - u₀‖ ^ 2 ≤ (4 * α)⁻¹ := by
      have hsq : ‖u - u₀‖ ^ 2 ≤ ((Real.sqrt (4 * α))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφ_dist.le 2
      rwa [inv_pow, Real.sq_sqrt (by positivity)] at hsq
    calc 2 * α * sobolevWeightedEnergy 1 1 (u - u₀)
        ≤ 2 * α * (2 * ‖u - u₀‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * α * (2 * (4 * α)⁻¹) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h2 zero_le_two) (by positivity)
      _ = 1 := by field_simp; ring
  obtain ⟨C₀, _, hC₀⟩ := theorem_1_2_bound zero_lt_one zero_lt_one
  have hv_int32 : Integrable (fun x : R4 ↦ Real.exp (32 * π ^ 2 * (v.toL2CLM x) ^ 2) - 1)
      volume := (hC₀ v hv_energy).1
  have hv_int1 : Integrable (fun x : R4 ↦ Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1)
      volume := by
    have hmeas : AEStronglyMeasurable
        (fun x : R4 ↦ Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
        continuous_const).comp_aestronglyMeasurable
        (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
    refine hv_int32.mono' hmeas ?_
    have hv_ae : (v.toL2CLM : R4 → ℝ) =ᵐ[volume]
        fun x : R4 ↦ Real.sqrt (2 * α) * ((u - u₀).toL2CLM x) := by
      rw [map_smul]
      exact (ae_of_restrict_top (Lp.coeFn_smul (Real.sqrt (2 * α)) (u - u₀).toL2CLM)).mono
        fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [hv_ae] with x hx
    rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))), hx, mul_pow,
      Real.sq_sqrt (by positivity)]
    have h1_le_32 : (1 : ℝ) ≤ 32 * π ^ 2 := by nlinarith [Real.two_le_pi]
    have hle : 2 * α * ((u - u₀).toL2CLM x) ^ 2 ≤
        32 * π ^ 2 * (2 * α * ((u - u₀).toL2CLM x) ^ 2) :=
      le_mul_of_one_le_left (by positivity) h1_le_32
    linarith [Real.exp_le_exp.2 hle]
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : R4)
  let R : ℝ := max R₀ 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R4) R).bddAbove_image
    (φ.contDiff.continuous.abs.continuousOn)
  let M : ℝ := max M₀ 0
  have hphi_bound : ∀ x : R4, |(φ : R4 → ℝ) x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : R4) R
    · exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have h0 : (φ : R4 → ℝ) x = 0 := by
        by_contra hne
        exact hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 1)
          (hR₀ (subset_tsupport _ (Function.mem_support.2 hne))))
      rw [h0, abs_zero]
      exact le_max_right _ _
  have hphi_supp : ∀ x : R4, x ∉ Metric.closedBall (0 : R4) R → (φ : R4 → ℝ) x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 1)
      (hR₀ (subset_tsupport _ (Function.mem_support.2 hne))))
  have hu₀_ae : (u₀.toL2CLM : R4 → ℝ) =ᵐ[volume] (φ : R4 → ℝ) := by
    refine ae_of_restrict_top ?_
    rw [TauCeti.LaplacianH2Space.toL2CLM_apply]
    change (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
      R4 → ℝ) =ᵐ[_] (φ : R4 → ℝ)
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
  have hdiff_ae : ((u - u₀).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ u.toL2CLM x - u₀.toL2CLM x := by
    rw [map_sub]
    exact ae_of_restrict_top (Lp.coeFn_sub u.toL2CLM u₀.toL2CLM)
  have hmeas_u : AEStronglyMeasurable
      (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
      continuous_const).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
  have hind_int : Integrable
      ((Metric.closedBall (0 : R4) R).indicator fun _ ↦ Real.exp (2 * α * M ^ 2) - 1) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  refine ((hv_int1.const_mul (Real.exp (2 * α * M ^ 2))).add hind_int).mono' hmeas_u ?_
  filter_upwards [hu₀_ae, hdiff_ae] with x hφx hdx
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
  have hux : u.toL2CLM x = (u - u₀).toL2CLM x + (φ : R4 → ℝ) x := by
    rw [hdx, hφx]; ring
  have hsq : (u.toL2CLM x) ^ 2 ≤ 2 * ((u - u₀).toL2CLM x) ^ 2 + 2 * ((φ : R4 → ℝ) x) ^ 2 := by
    rw [hux]
    nlinarith [sq_nonneg ((u - u₀).toL2CLM x - (φ : R4 → ℝ) x)]
  have hphi_sq : ((φ : R4 → ℝ) x) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hphi_bound x) 2
  have hexp_split : Real.exp (α * (u.toL2CLM x) ^ 2) - 1 ≤
      Real.exp (2 * α * ((φ : R4 → ℝ) x) ^ 2) *
        (Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) +
        (Real.exp (2 * α * ((φ : R4 → ℝ) x) ^ 2) - 1) := by
    have h1 : Real.exp (α * (u.toL2CLM x) ^ 2) ≤
        Real.exp (2 * α * ((φ : R4 → ℝ) x) ^ 2) * Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [hα.le, hsq])
    linarith
  have hv_nn : 0 ≤ Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hmul1 : Real.exp (2 * α * ((φ : R4 → ℝ) x) ^ 2) *
      (Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) ≤
      Real.exp (2 * α * M ^ 2) * (Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by gcongr)) hv_nn
  by_cases hx : x ∈ Metric.closedBall (0 : R4) R
  · rw [Pi.add_apply, Set.indicator_of_mem hx]
    have hmul2 : Real.exp (2 * α * ((φ : R4 → ℝ) x) ^ 2) - 1 ≤ Real.exp (2 * α * M ^ 2) - 1 := by
      linarith [Real.exp_le_exp.2 (by gcongr : 2 * α * ((φ : R4 → ℝ) x) ^ 2 ≤ 2 * α * M ^ 2)]
    linarith
  · change Real.exp (α * (u.toL2CLM x) ^ 2) - 1 ≤
      Real.exp (2 * α * M ^ 2) * (Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) +
        (Metric.closedBall (0 : R4) R).indicator (fun _ ↦ Real.exp (2 * α * M ^ 2) - 1) x
    rw [Set.indicator_of_notMem hx, add_zero]
    rw [hphi_supp x hx] at hexp_split
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, one_mul, sub_self, add_zero] at hexp_split
    have hM1 : 1 ≤ Real.exp (2 * α * M ^ 2) := Real.one_le_exp (by positivity)
    calc Real.exp (α * (u.toL2CLM x) ^ 2) - 1
        ≤ Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1 := hexp_split
      _ ≤ Real.exp (2 * α * M ^ 2) * (Real.exp (2 * α * ((u - u₀).toL2CLM x) ^ 2) - 1) :=
          le_mul_of_one_le_left hv_nn hM1

/-- Identity `sobolevWeightedEnergy 2 1 u = ∫ (-Δu + u)²` used in `Theorem A`. -/
theorem sobolevWeightedEnergy_two_one_eq_integral (u : H2R4) :
    sobolevWeightedEnergy 2 1 u = ∫ x : R4, (-u.laplacianCLM x + u.toL2CLM x) ^ 2 := by
  have hnorm := norm_sq_negLaplacianAddConstCLM 1 u
  rw [mul_one, one_pow] at hnorm
  rw [← hnorm, TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  refine integral_congr_ae ?_
  filter_upwards [ae_of_restrict_top (Lp.coeFn_add (-u.laplacianCLM) u.toL2CLM),
    ae_of_restrict_top (Lp.coeFn_neg u.laplacianCLM)] with x hadd hneg
  simp only [one_smul, RCLike.inner_apply, conj_trivial]
  change ((-u.laplacianCLM + u.toL2CLM) x) * ((-u.laplacianCLM + u.toL2CLM) x) = _
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply]
  ring

/-- **Theorem A (Ruf–Sani critical Adams inequality on `ℝ⁴`)** (`dim4-2.tex`, eq. (1.8),
lines 168–172): `∫_{ℝ⁴} (e^{32π² u²} - 1) dx` is uniformly bounded over all `u ∈ W^{2,2}(ℝ⁴)`
satisfying `∫_{ℝ⁴} (-Δu + u)² dx ≤ 1`. -/
theorem theorem_A_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4,
      (∫ x : R4, (-u.laplacianCLM x + u.toL2CLM x) ^ 2) ≤ 1 →
        Integrable (fun x : R4 ↦ Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) volume ∧
          ∫ x : R4, (Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := theorem_1_2_bound zero_lt_two zero_lt_one
  refine ⟨C, hC, fun u hu ↦ hbd u ?_⟩
  linarith [sobolevWeightedEnergy_two_one_eq_integral u]

end Papers.arxiv_1105_1528

end
