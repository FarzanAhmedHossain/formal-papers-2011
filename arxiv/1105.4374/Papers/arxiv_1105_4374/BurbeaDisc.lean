/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marijan Marković, "A Sharp inequality for holomorphic
functions on the polydisc", arXiv:1105.4374v1,
https://arxiv.org/abs/1105.4374v1. Original paper copyright (c) 2011 the
author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1105_4374.BurbeaSeries

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Burbea's Sharp $H^{p_j}(\mathbf{U})$ Inequality on the Unit Disc

Formalizes Burbea's sharp $m$-fold Hardy-to-weighted-Bergman isoperimetric inequality on the unit
disc for general exponents $p_j > 0$ and its complete equality characterization (Proposition 1.1)
from Marković's `arXiv:1105.4374v1`:

1. **Szegő power modulus and 1D measure bridges**:
   `norm_polydiscSzegoPower_rpow`,
   `polydiscSzegoKernel_ne_zero_of_mem`,
   `polydiscSzegoPower_ne_zero_of_mem`, and
   `integral_polydiscBergmanMeasure_one`.
2. **One-dimensional Riesz $H^2$-majorant factorization**:
   `exists_hardyTwo_majorant_1d`, constructing for every `g : PolydiscHardy q 1`
   (`0 < q`) a majorant `H : PolydiscHardy 2 1` via Blaschke factorization on radial dilations,
   holomorphic logarithm branches, and Montel normal-families compactness.
3. **Sharp unit disc inequality and equality characterization**:
   `integrable_prod_norm_rpow_burbea_disc`,
   `burbea_disc_le`, `burbea_disc_le_norm`,
   `burbea_disc_eq_iff`, `burbea_disc_eq_norm_iff`,
   `burbea_disc_eq_iff_pointwise`, and one-dimensional `ℂ` corollaries on
   `normWeightedDiskMeasure` and `PolydiscHardyCore.unitCircleMeasure`.

## Main declarations

* `norm_polydiscSzegoPower_rpow`,
  `integral_polydiscBergmanMeasure_one`.
* `exists_hardyTwo_majorant_1d`.
* `integrable_prod_norm_rpow_burbea_disc`,
  `burbea_disc_le_norm`, `burbea_disc_le`.
* `burbea_disc_eq_norm_iff`, `burbea_disc_eq_iff`,
  `burbea_disc_eq_iff_pointwise`.
* `integrable_prod_norm_rpow_normWeightedDiskMeasure`,
  `burbea_disc_complex_le_norm`, `burbea_disc_complex_le`,
  `burbea_disc_complex_eq_iff`.

## Source correspondence

* `main.tex` (Proposition 1.1,
  Eq. (1.7), lines 495–505).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Uniformity InnerProductSpace

namespace Papers.arxiv_1105_4374

/-! ### Section 1: Szegő Power Modulus and One-Dimensional Measure Bridges -/

section SzegoPowerAndOneDim

private lemma polydiscSzegoKernel_eq (n : ℕ) (z ζ : Fin n → ℂ) :
    polydiscSzegoKernel n z ζ = ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j))⁻¹ :=
  rfl

private lemma polydiscSzegoPower_eq (p : ℝ) (n : ℕ) (z ζ : Fin n → ℂ) :
    polydiscSzegoPower p n z ζ =
      ∏ j : Fin n, (1 - z j * starRingEnd ℂ (ζ j)) ^ (-(2 / p : ℂ)) :=
  rfl

private lemma real_finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (u : ι → ℝ) (p : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∏ i ∈ s, u i) ^ p = ∏ i ∈ s, u i ^ p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hu a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

/-- For `0 < p`, the `p`-th power of `‖polydiscSzegoPower p n z ζ‖` equals
`‖polydiscSzegoKernel n z ζ‖ ^ 2`. -/
theorem norm_polydiscSzegoPower_rpow {p : ℝ} (hp : 0 < p) (n : ℕ) (z ζ : Fin n → ℂ) :
    ‖polydiscSzegoPower p n z ζ‖ ^ p = ‖polydiscSzegoKernel n z ζ‖ ^ 2 := by
  have hp_ne : p ≠ 0 := hp.ne'
  rw [polydiscSzegoPower_eq, polydiscSzegoKernel_eq, norm_prod, norm_prod,
    real_finset_prod_rpow_nonneg _ _ _ fun _ _ ↦ norm_nonneg _, sq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show -(2 / (p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
    show -(2 / p) * p = -2 by field_simp [hp_ne],
    Real.rpow_neg (norm_nonneg _), Real.rpow_two, norm_inv, sq, mul_inv_rev]

/-- The Szegő reproducing kernel `polydiscSzegoKernel n z ζ` is nonzero when
`z, ζ ∈ unitPolydisc n`. -/
theorem polydiscSzegoKernel_ne_zero_of_mem {n : ℕ} {z ζ : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hζ : ζ ∈ unitPolydisc n) :
    polydiscSzegoKernel n z ζ ≠ 0 := by
  rw [polydiscSzegoKernel_eq]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero fun hsub ↦ ?_
  have heq : z j * starRingEnd ℂ (ζ j) = 1 := (sub_eq_zero.mp hsub).symm
  have h1 : ‖z j * starRingEnd ℂ (ζ j)‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg (z j), norm_nonneg (ζ j),
    mem_unitPolydisc_iff.mp hz j, mem_unitPolydisc_iff.mp hζ j]

/-- For `0 < p` and `z, ζ ∈ unitPolydisc n`, `polydiscSzegoPower p n z ζ ≠ 0`. -/
theorem polydiscSzegoPower_ne_zero_of_mem {p : ℝ} (hp : 0 < p) {n : ℕ} {z ζ : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) (hζ : ζ ∈ unitPolydisc n) :
    polydiscSzegoPower p n z ζ ≠ 0 := by
  intro h0
  have hpow := norm_polydiscSzegoPower_rpow hp n z ζ
  rw [h0, norm_zero, Real.zero_rpow hp.ne'] at hpow
  have hpos : 0 < ‖polydiscSzegoKernel n z ζ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (polydiscSzegoKernel_ne_zero_of_mem hz hζ))
  linarith

private lemma measurePreserving_funUnique_polydiscBergmanMeasure_one {q : ℝ} (hq : -1 < q) :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ)
      (polydiscBergmanMeasure (fun _ : Fin 1 ↦ q)) (normWeightedDiskMeasure q) := by
  have : IsProbabilityMeasure (normWeightedDiskMeasure q) := ⟨normWeightedDiskMeasure_univ hq⟩
  rw [polydiscBergmanMeasure_def]
  exact MeasureTheory.measurePreserving_funUnique (normWeightedDiskMeasure q) (Fin 1)

/-- In dimension `1`, integration against `polydiscBergmanMeasure (fun _ : Fin 1 ↦ q)` (`-1 < q`)
identifies with integration against `normWeightedDiskMeasure q`. -/
theorem integral_polydiscBergmanMeasure_one {q : ℝ} (hq : -1 < q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin 1 → ℂ) → E) :
    ∫ z : Fin 1 → ℂ, g z ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ q) =
      ∫ w : ℂ, g (fun _ : Fin 1 ↦ w) ∂normWeightedDiskMeasure q :=
  ((measurePreserving_funUnique_polydiscBergmanMeasure_one hq).symm.integral_comp' g).symm

private lemma integrable_polydiscBergmanMeasure_one_iff {q : ℝ} (hq : -1 < q)
    {E : Type*} [NormedAddCommGroup E] (g : (Fin 1 → ℂ) → E) :
    Integrable g (polydiscBergmanMeasure (fun _ : Fin 1 ↦ q)) ↔
      Integrable (fun w : ℂ ↦ g (fun _ : Fin 1 ↦ w)) (normWeightedDiskMeasure q) :=
  ((measurePreserving_funUnique_polydiscBergmanMeasure_one hq).symm.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding).symm

private lemma measurable_polydiscHardy_1d {p : ℝ} (f : PolydiscHardy p 1) :
    Measurable (f : (Fin 1 → ℂ) → ℂ) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : MeasurableSet (unitPolydisc 1 ∩ f ⁻¹' V) :=
    (f.continuousOn.isOpen_inter_preimage (isOpen_unitPolydisc 1) hV).measurableSet
  by_cases h0 : (0 : ℂ) ∈ V
  · have heq : f ⁻¹' V = (unitPolydisc 1)ᶜ ∪ (unitPolydisc 1 ∩ f ⁻¹' V) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
      by_cases hz : z ∈ unitPolydisc 1
      · simp [hz]
      · simp [hz, f.eq_zero_of_notMem hz, h0]
    rw [heq]
    exact (isOpen_unitPolydisc 1).measurableSet.compl.union h1
  · have heq : f ⁻¹' V = unitPolydisc 1 ∩ f ⁻¹' V := by
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      exact ⟨fun hzV ↦ ⟨by by_contra hz; exact h0 (f.eq_zero_of_notMem hz ▸ hzV), hzV⟩, And.right⟩
    rwa [heq]

private lemma ae_of_ae_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ 0) {P : α → Prop} (h : ∀ᵐ x ∂(c • μ), P x) : ∀ᵐ x ∂μ, P x := by
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.mpr (h.resolve_left hc)

private lemma eq_zero_on_unitPolydisc_one_of_ae_zero {q : ℝ} (hq : -1 < q)
    {G : (Fin 1 → ℂ) → ℝ} (hG_cont : ContinuousOn G (unitPolydisc 1))
    (hae : ∀ᵐ z ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ q), G z = 0) :
    ∀ z ∈ unitPolydisc 1, G z = 0 := by
  have hae_norm : ∀ᵐ w ∂normWeightedDiskMeasure q, G (fun _ : Fin 1 ↦ w) = 0 :=
    (((measurePreserving_funUnique_polydiscBergmanMeasure_one
      hq).symm.quasiMeasurePreserving.tendsto_ae).eventually hae).mono fun w hw ↦ by
      have hfun : ((MeasurableEquiv.funUnique (Fin 1) ℂ).symm w : Fin 1 → ℂ) = fun _ ↦ w :=
        funext fun i ↦ by fin_cases i; rfl
      rwa [hfun] at hw
  have hae_wt : ∀ᵐ w ∂Complex.weightedDiskAreaMeasure q, G (fun _ : Fin 1 ↦ w) = 0 := by
    rw [normWeightedDiskMeasure_def] at hae_norm
    exact ae_of_ae_smul_measure (ENNReal.ofReal_pos.mpr (by linarith)).ne' hae_norm
  have hmeas_wt : Measurable (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ q)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const q).ennreal_ofReal
  have hae_disk : ∀ᵐ w ∂Complex.diskAreaMeasure, G (fun _ : Fin 1 ↦ w) = 0 := by
    rw [Complex.weightedDiskAreaMeasure_def] at hae_wt
    filter_upwards [(ae_withDensity_iff hmeas_wt).mp hae_wt,
      Complex.ae_mem_ball_diskAreaMeasure] with w hw hwB
    exact hw (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr (mem_ball_zero_iff.mp hwB))) q)).ne'
  have hae_ball : (fun w : ℂ ↦ G (fun _ : Fin 1 ↦ w)) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      0 := by
    rw [Complex.diskAreaMeasure_def] at hae_disk
    exact ae_of_ae_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hae_disk
  have hcont_1d : ContinuousOn (fun w : ℂ ↦ G (fun _ : Fin 1 ↦ w)) (Metric.ball (0 : ℂ) 1) :=
    hG_cont.comp (continuous_pi fun _ ↦ continuous_id).continuousOn fun w hw ↦
      mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
  have hzero_ball := Measure.eqOn_open_of_ae_eq hae_ball isOpen_ball hcont_1d continuousOn_const
  intro z hz
  have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
  have hzeq : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by fin_cases i; rfl
  have hz_zero : G (fun _ : Fin 1 ↦ z 0) = 0 := hzero_ball hz0
  rwa [hzeq] at hz_zero

end SzegoPowerAndOneDim

/-! ### Section 2: One-Dimensional Riesz $H^2$-Majorant Factorization -/

section RieszMajorant1D

private lemma tendsto_one_sub_div_add_two_disc {a : ℝ} (ha : a < 1) :
    (∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1) ∧
    Tendsto (fun k : ℕ ↦ 1 - (1 - a) / ((k : ℝ) + 2)) atTop (𝓝[<] (1 : ℝ)) := by
  have hm : ∀ k : ℕ, 1 - (1 - a) / ((k : ℝ) + 2) ∈ Set.Ioo a 1 := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
    exact ⟨by linarith [div_lt_self (sub_pos.mpr ha) hk],
      by linarith [div_pos (sub_pos.mpr ha) (zero_lt_one.trans hk)]⟩
  refine ⟨hm, tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hm k).2⟩⟩
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul (1 - a))

private lemma polydiscRadialMean_one_eq_circleIntegral (q : ℝ) (g : (Fin 1 → ℂ) → ℂ) (r : ℝ) :
    polydiscRadialMean q g (fun _ : Fin 1 ↦ r) =
      ∫ θ : AddCircle (1 : ℝ), ‖g (fun _ ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q
        ∂PolydiscHardyCore.unitCircleMeasure := by
  rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_one]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  congr 2
  exact congrArg g (funext fun i ↦ by
    fin_cases i; rw [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def])

open Complex in
private lemma riesz_hardyTwo_dilate_step_1d {q : ℝ} [Fact (0 < q)] (g : PolydiscHardy q 1)
    {z₀ : ℂ} (hgz₀ : g (fun _ ↦ z₀) ≠ 0) {ρ : ℝ} (hρ0 : ‖z₀‖ < ρ) (hρ1 : ρ < 1) :
    ∃ hk : PolydiscHardy 2 1,
      ‖hk‖ ≤ (‖g‖ ^ q) ^ (1 / 2 : ℝ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖g (fun _ ↦ (ρ : ℂ) * z)‖ ^ q ≤ ‖hk (fun _ ↦ z)‖ ^ 2 := by
  have hq0 : 0 < q := Fact.out
  have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z₀) hρ0
  let g1D : ℂ → ℂ := fun w ↦ g (fun _ ↦ w)
  have hg1D_diff : DifferentiableOn ℂ g1D (Metric.ball (0 : ℂ) 1) :=
    g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
      fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
  have hFn_bh : IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) (fun z ↦ g1D ((ρ : ℂ) * z)) := by
    refine isBoundedHolomorphicOn_iff.mpr ⟨hg1D_diff.comp
      ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact (mul_le_of_le_one_right hρ_pos.le (mem_ball_zero_iff.mp hz).le).trans_lt hρ1,
      (2 / (1 - ρ)) ^ (1 / q) * ‖g‖,
      mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hρ1).le) _)
        (PolydiscHardy.norm_nonneg g), fun z hz ↦ ?_⟩
    have hρz : ‖(ρ : ℂ) * z‖ ≤ ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact mul_le_of_le_one_right hρ_pos.le (mem_ball_zero_iff.mp hz).le
    have hpt := PolydiscHardy.norm_apply_le g (z := fun _ ↦ (ρ : ℂ) * z)
      (mem_unitPolydisc_iff.mpr fun _ ↦ hρz.trans_lt hρ1)
    simp only [Fin.prod_univ_one] at hpt
    have hpos1 : 0 < 1 - ‖(ρ : ℂ) * z‖ := sub_pos.mpr (hρz.trans_lt hρ1)
    exact hpt.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (div_nonneg (by positivity) hpos1.le)
      (div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hρ1) (by linarith))
      (by positivity)) (PolydiscHardy.norm_nonneg g))
  let Fn := toHInftyBanachAlg hFn_bh
  have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
    have hw : z₀ / (ρ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact (div_lt_one hρ_pos).mpr hρ0
    have hev : Fn.1 ⟨z₀ / (ρ : ℂ), hw⟩ = 0 := by rw [h0]; rfl
    rw [coe_toHInftyBanachAlg_apply,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')] at hev
    exact hgz₀ hev
  obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ := exists_blaschke_mul_nonvanishing hFn_ne
  have hGn_diff := (isBoundedHolomorphicOn_bcfZeroExtend Gn).1
  have hcc : ∀ t : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) :=
    fun t ↦ by rw [PolydiscHardyCore.circleChar_def, fourier_apply, one_zsmul]
  have hGn_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ∫ θ, ‖bcfZeroExtend Gn.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q
        ∂PolydiscHardyCore.unitCircleMeasure ≤ ‖g‖ ^ q := fun r hr ↦ by
    have hvol_eq :
        (volume : Measure (AddCircle (1 : ℝ))) = PolydiscHardyCore.unitCircleMeasure := by
      rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle,
        ENNReal.ofReal_one, one_smul]
    have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
    have hae_G := fatouRadialLimitProperty Gn
    rw [hvol_eq] at hae_B hae_G
    obtain ⟨hs_mem, hs_tend⟩ := tendsto_one_sub_div_add_two_disc hr.2
    let sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
    have hae_lim : ∀ᵐ t ∂PolydiscHardyCore.unitCircleMeasure, Tendsto (fun k ↦
        ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ q) atTop
        (𝓝 (‖g1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ ^ q)) := by
      filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
      have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
      have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
      have hFn_cont : ContinuousAt (fun z : ℂ ↦ g1D ((ρ : ℂ) * z)) (AddCircle.toCircle t : ℂ) :=
        (hg1D_diff.differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
            Circle.norm_coe, mul_one]; exact hρ1))).continuousAt.comp
          (continuous_const.mul continuous_id).continuousAt
      have htF := (continuous_norm.tendsto _).comp
        ((hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh hFn_cont).comp hs_tend)
      have hprod' : Tendsto
          (fun k ↦ ‖bcfZeroExtend Fn.1 ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
        have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hr.1.trans (hs_mem k).1.le), Circle.norm_coe, mul_one]
          exact (hs_mem k).2
        dsimp only [Function.comp_def]
        rw [← norm_mul, bcfZeroExtend_of_mem Bn.1 hm, bcfZeroExtend_of_mem Gn.1 hm,
          bcfZeroExtend_of_mem Fn.1 hm, hFn_eq]; rfl
      have hLG_eq : ‖LG‖ = ‖g1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖ := by
        rw [hcc]; exact tendsto_nhds_unique hprod' htF
      have htG_norm : Tendsto (fun k : ℕ ↦
          ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar t)‖) atTop
          (𝓝 ‖g1D ((ρ : ℂ) * PolydiscHardyCore.circleChar t)‖) := by
        simpa [Function.comp_def, ← hcc, hLG_eq, sSeq] using htG'
      exact ((Real.continuous_rpow_const hq0.le).tendsto _).comp htG_norm
    have hdct : Tendsto (fun k ↦
        ∫ θ, ‖bcfZeroExtend Gn.1 ((sSeq k : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) atTop
        (𝓝 (∫ θ, ‖g1D ((ρ : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ q)
        (fun k ↦ (((hGn_diff.continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ ↦ by
            rw [Metric.mem_ball, dist_zero_right, Pi.mul_apply, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hr.1.trans (hs_mem k).1.le),
              PolydiscHardyCore.norm_circleChar, mul_one]; exact (hs_mem k).2).norm).rpow_const
          fun _ ↦ Or.inr hq0.le).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) q)]
          exact Real.rpow_le_rpow (_root_.norm_nonneg _) (norm_bcfZeroExtend_le_norm Gn _) hq0.le)
        hae_lim
    refine (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
      PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hGn_diff hq0
        hr.1 (hs_mem k).1.le (hs_mem k).2)).trans ?_
    rw [← polydiscRadialMean_one_eq_circleIntegral q g ρ]
    exact polydiscRadialMean_diag_le_norm_rpow g hρ_pos.le hρ1
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
    hGn_diff (by
      rintro ⟨z, hz, hz0⟩; rw [bcfZeroExtend_of_mem Gn.1 hz] at hz0; exact hGn_nz ⟨z, hz⟩ hz0)
  let hfun : ℂ → ℂ := fun z ↦ Complex.exp (((q / 2 : ℝ) : ℂ) * L z)
  have hhfun_diff : DifferentiableOn ℂ hfun (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ (((hL_diff z hz).const_mul (((q / 2 : ℝ) : ℂ))).cexp)
  have hhfun_norm_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖hfun z‖ ^ 2 = ‖bcfZeroExtend Gn.1 z‖ ^ q := fun z hz ↦ by
    have hexp_z : Complex.exp (L z) = bcfZeroExtend Gn.1 z := hL_exp hz
    rw [← hexp_z]
    dsimp [hfun]
    rw [Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_nat_mul,
      ← Real.exp_mul, Nat.cast_ofNat]
    congr 1; ring
  let Hfun : (Fin 1 → ℂ) → ℂ := fun w ↦ hfun (w 0)
  have hHfun_diff : DifferentiableOn ℂ Hfun (unitPolydisc 1) :=
    hhfun_diff.comp (differentiable_apply 0).differentiableOn fun w hw ↦
      mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw 0)
  have hHfun_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      polydiscRadialMean 2 Hfun (fun _ ↦ r) ≤ ‖g‖ ^ q := fun r hr ↦ by
    rw [polydiscRadialMean_one_eq_circleIntegral]
    have heq : (fun θ : AddCircle (1 : ℝ) ↦
          ‖Hfun (fun _ ↦ (r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ (2 : ℝ)) =
        fun θ : AddCircle (1 : ℝ) ↦
          ‖bcfZeroExtend Gn.1 ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ q :=
      funext fun θ ↦ by
        have hm : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
        dsimp [Hfun]
        rw [Real.rpow_two, hhfun_norm_sq _ hm]
    rw [heq]
    exact hGn_mean r hr
  have hHfun_bd : SatisfiesPolydiscHardyBound 2 1 Hfun :=
    (satisfiesPolydiscHardyBound_iff_diag zero_lt_two 1 hHfun_diff).mpr ⟨‖g‖ ^ q, hHfun_mean⟩
  let hk : PolydiscHardy 2 1 := PolydiscHardy.mkOfDifferentiableOn Hfun hHfun_diff hHfun_bd
  have hhk_val : ∀ z ∈ Metric.ball (0 : ℂ) 1, hk (fun _ ↦ z) = hfun z := fun z hz ↦
    PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hHfun_diff hHfun_bd
      (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz)
  refine ⟨hk, norm_le_of_forall_diag_radialMean_le hk
    (Real.rpow_nonneg (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q) _) fun r hr ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [← Real.rpow_mul (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    have hmean_eq : polydiscRadialMean 2 hk (fun _ ↦ r) =
        polydiscRadialMean 2 Hfun (fun _ ↦ r) := by
      rw [polydiscRadialMean_def, polydiscRadialMean_def]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hHfun_diff hHfun_bd
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
    rw [hmean_eq]
    exact hHfun_mean r hr
  · rw [hhk_val z hz, hhfun_norm_sq z hz]
    have hmul : g (fun _ ↦ (ρ : ℂ) * z) = bcfZeroExtend Bn.1 z * bcfZeroExtend Gn.1 z := by
      have hm : (Fn.1 ⟨z, hz⟩ : ℂ) = Bn.1 ⟨z, hz⟩ * Gn.1 ⟨z, hz⟩ := by rw [hFn_eq]; rfl
      rw [bcfZeroExtend_of_mem Bn.1 hz, bcfZeroExtend_of_mem Gn.1 hz, ← hm,
        coe_toHInftyBanachAlg_apply]
    rw [hmul, norm_mul, Real.mul_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _)]
    have hB1 : ‖bcfZeroExtend Bn.1 z‖ ^ q ≤ 1 :=
      Real.rpow_le_one (_root_.norm_nonneg _)
        ((norm_bcfZeroExtend_le_norm Bn z).trans hBn_bl.isInnerElement.norm_le_one) hq0.le
    exact mul_le_of_le_one_left (Real.rpow_nonneg (_root_.norm_nonneg _) q) hB1

/-- Every `g : PolydiscHardy q 1` (`0 < q`) admits a Riesz majorant `H : PolydiscHardy 2 1`
satisfying `‖g z‖ ^ q ≤ ‖H z‖ ^ 2` for all `z ∈ unitPolydisc 1` and `‖H‖ ^ 2 ≤ ‖g‖ ^ q`. -/
theorem exists_hardyTwo_majorant_1d {q : ℝ} [Fact (0 < q)] (g : PolydiscHardy q 1) :
    ∃ H : PolydiscHardy 2 1,
      (∀ z ∈ unitPolydisc 1, ‖g z‖ ^ q ≤ ‖H z‖ ^ 2) ∧ ‖H‖ ^ 2 ≤ ‖g‖ ^ q := by
  have hq0 : 0 < q := Fact.out
  by_cases hg0 : g = 0
  · subst hg0
    refine ⟨0, fun z _ ↦ ?_, ?_⟩
    · simp [Real.zero_rpow hq0.ne']
    · simp [PolydiscHardy.norm_zero, Real.zero_rpow hq0.ne']
  · have h01 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let g1D : ℂ → ℂ := fun w ↦ g (fun _ ↦ w)
    have hg1D_diff : DifferentiableOn ℂ g1D (Metric.ball (0 : ℂ) 1) :=
      g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    obtain ⟨z₀, hz₀, hgz₀⟩ : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, g1D z₀ ≠ 0 := by
      by_contra! hall; apply hg0; apply PolydiscHardy.ext; intro z hz
      simpa [g1D, show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl] using
        hall (z 0) (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
    obtain ⟨hρ_mem, hρ_tend⟩ := tendsto_one_sub_div_add_two_disc (mem_ball_zero_iff.mp hz₀)
    set ρ : ℕ → ℝ := fun k ↦ 1 - (1 - ‖z₀‖) / ((k : ℝ) + 2)
    have hstep : ∀ k : ℕ, ∃ hk : PolydiscHardy 2 1,
        ‖hk‖ ≤ (‖g‖ ^ q) ^ (1 / 2 : ℝ) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g1D ((ρ k : ℂ) * z)‖ ^ q ≤ ‖hk (fun _ ↦ z)‖ ^ 2 :=
      fun k ↦ riesz_hardyTwo_dilate_step_1d g hgz₀ (hρ_mem k).1 (hρ_mem k).2
    choose hk hhk_norm hhk_maj using hstep
    have hpt_two : ∀ (u : PolydiscHardy 2 1), ∀ w ∈ Metric.ball (0 : ℂ) 1,
        ‖u (fun _ ↦ w)‖ ≤ (2 / (1 - ‖w‖)) ^ (1 / 2 : ℝ) * ‖u‖ := fun u w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hpt := PolydiscHardy.norm_apply_le u (z := fun _ ↦ w)
        (mem_unitPolydisc_iff.mpr fun _ ↦ hw1)
      simp only [Fin.prod_univ_one] at hpt
      exact hpt.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (div_nonneg (by positivity) (sub_pos.mpr hw1).le)
        (div_le_div₀ (by positivity) (by linarith) (sub_pos.mpr hw1) le_rfl)
        (by positivity)) (PolydiscHardy.norm_nonneg u))
    have hdiff_seq : ∀ k : ℕ,
        DifferentiableOn ℂ (fun z : ℂ ↦ hk k (fun _ ↦ z)) (Metric.ball (0 : ℂ) 1) := fun k ↦
      (hk k).differentiableOn.comp
        (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    have hlb : TauCeti.IsLocallyBoundedOn (fun k z ↦ hk k (fun _ ↦ z)) (Metric.ball (0 : ℂ) 1) := by
      rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
        have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
        refine ⟨(2 / (1 - ‖w₀‖)) ^ (1 / 2 : ℝ) * (‖g‖ ^ q) ^ (1 / 2 : ℝ), fun k z hz ↦ ?_⟩
        have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
        exact (hpt_two (hk k) z (hK hz)).trans (mul_le_mul (Real.rpow_le_rpow
          (div_nonneg zero_le_two (sub_pos.mpr (mem_ball_zero_iff.mp (hK hz))).le)
          (div_le_div_of_nonneg_left zero_le_two (sub_pos.mpr hw₀_lt) (by linarith))
          (by positivity)) (hhk_norm k) (PolydiscHardy.norm_nonneg _)
          (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hw₀_lt).le) _))
    obtain ⟨φ, hlim, hφ, hhlim_diff, hhlim_unif⟩ := TauCeti.montel isOpen_ball hdiff_seq hlb
    let Hfun : (Fin 1 → ℂ) → ℂ := fun w ↦ hlim (w 0)
    have hHfun_diff : DifferentiableOn ℂ Hfun (unitPolydisc 1) :=
      hhlim_diff.comp (differentiable_apply 0).differentiableOn fun w hw ↦
        mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hw 0)
    have hHfun_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        polydiscRadialMean 2 Hfun (fun _ ↦ r) ≤ ‖g‖ ^ q := fun r hr ↦ by
      set B : ℝ := ((2 / (1 - r)) ^ (1 / 2 : ℝ) * (‖g‖ ^ q) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
      have hm : ∀ θ : AddCircle (1 : ℝ),
          (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hr.2
      have hdct := tendsto_integral_of_dominated_convergence
        (μ := PolydiscHardyCore.unitCircleMeasure) (fun _ ↦ B)
        (fun k ↦ ((((hdiff_seq (φ k)).continuousOn.comp_continuous
          (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hm).norm).rpow_const
          fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable)
        (integrable_const B) (fun k ↦ Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          have h1 := hpt_two (hk (φ k)) _ (hm θ)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            PolydiscHardyCore.norm_circleChar, mul_one] at h1
          exact Real.rpow_le_rpow (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left
            (hhk_norm (φ k)) (Real.rpow_nonneg (div_nonneg zero_le_two (sub_pos.mpr hr.2).le) _)))
            zero_le_two)
        (Eventually.of_forall fun θ ↦ ((Real.continuous_rpow_const zero_le_two).tendsto _).comp
          (hhlim_unif.tendsto_at (hm θ)).norm)
      rw [polydiscRadialMean_one_eq_circleIntegral]
      refine le_of_tendsto hdct (Eventually.of_forall fun k ↦ ?_)
      have hk_eq : (∫ a : AddCircle (1 : ℝ),
            ‖((fun z ↦ hk (φ k) (fun _ ↦ z)) ∘
              ((fun _ ↦ (r : ℂ)) * PolydiscHardyCore.circleChar)) a‖ ^ (2 : ℝ)
            ∂PolydiscHardyCore.unitCircleMeasure) =
          polydiscRadialMean 2 (hk (φ k)) (fun _ ↦ r) :=
        (polydiscRadialMean_one_eq_circleIntegral 2 (hk (φ k)) r).symm
      rw [hk_eq]
      exact (polydiscRadialMean_diag_le_norm_rpow (hk (φ k)) hr.1 hr.2).trans <|
        (Real.rpow_le_rpow (PolydiscHardy.norm_nonneg _) (hhk_norm (φ k)) zero_le_two).trans_eq <|
          by rw [← Real.rpow_mul (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q),
              show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    have hHfun_bd : SatisfiesPolydiscHardyBound 2 1 Hfun :=
      (satisfiesPolydiscHardyBound_iff_diag zero_lt_two 1 hHfun_diff).mpr ⟨‖g‖ ^ q, hHfun_mean⟩
    let H : PolydiscHardy 2 1 := PolydiscHardy.mkOfDifferentiableOn Hfun hHfun_diff hHfun_bd
    have hH_val : ∀ w ∈ Metric.ball (0 : ℂ) 1, H (fun _ ↦ w) = hlim w := fun w hw ↦
      PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hHfun_diff hHfun_bd
        (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw)
    have hH_norm : ‖H‖ ≤ (‖g‖ ^ q) ^ (1 / 2 : ℝ) :=
      norm_le_of_forall_diag_radialMean_le H
        (Real.rpow_nonneg (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q) _) fun r hr ↦ by
          rw [← Real.rpow_mul (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q),
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
          have hmean_eq : polydiscRadialMean 2 H (fun _ ↦ r) =
              polydiscRadialMean 2 Hfun (fun _ ↦ r) := by
            rw [polydiscRadialMean_def, polydiscRadialMean_def]
            refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
            dsimp only
            rw [PolydiscHardy.mkOfDifferentiableOn_apply_of_mem hHfun_diff hHfun_bd
              (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hr) θ)]
          rw [hmean_eq]
          exact hHfun_mean r hr
    have hH_norm_sq : ‖H‖ ^ 2 ≤ ‖g‖ ^ q := by
      have h2 := Real.rpow_le_rpow (PolydiscHardy.norm_nonneg H) hH_norm zero_le_two
      rwa [Real.rpow_two, ← Real.rpow_mul (Real.rpow_nonneg (PolydiscHardy.norm_nonneg g) q),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at h2
    refine ⟨H, fun z hz ↦ ?_, hH_norm_sq⟩
    have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hzeq, hH_val (z 0) hz0]
    have hc : ContinuousAt (fun t : ℝ ↦ g1D ((t : ℂ) * z 0)) 1 :=
      (hg1D_diff.differentiableAt (isOpen_ball.mem_nhds hz0)).continuousAt.comp_of_eq
        (Continuous.continuousAt (by fun_prop)) (one_mul (z 0))
    have hl_g : Tendsto (fun k : ℕ ↦ ‖g1D ((ρ (φ k) : ℂ) * z 0)‖ ^ q) atTop
        (𝓝 (‖g (fun _ ↦ z 0)‖ ^ q)) := by
      have hl1 : Tendsto (fun k : ℕ ↦ g1D ((ρ (φ k) : ℂ) * z 0)) atTop (𝓝 (g (fun _ ↦ z 0))) := by
        simpa [g1D, Function.comp_def, Complex.ofReal_one, one_mul] using
          hc.tendsto.comp ((hρ_tend.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop)
      exact ((Real.continuous_rpow_const hq0.le).tendsto _).comp hl1.norm
    have hl_H : Tendsto (fun k : ℕ ↦ ‖hk (φ k) (fun _ ↦ z 0)‖ ^ 2) atTop (𝓝 (‖hlim (z 0)‖ ^ 2)) :=
      ((hhlim_unif.tendsto_at hz0).norm).pow 2
    exact le_of_tendsto_of_tendsto hl_g hl_H (Eventually.of_forall fun k ↦ hhk_maj (φ k) (z 0) hz0)

end RieszMajorant1D

/-! ### Section 3: Burbea's Unit Disc Inequality and Equality Characterization -/

section BurbeaDiscMain

private lemma prod_eq_iff_of_le_of_pos {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb_pos : ∀ i ∈ s, 0 < b i)
    (hprod : ∏ i ∈ s, a i = ∏ i ∈ s, b i) :
    ∀ i ∈ s, a i = b i := by
  classical
  intro i₀ hi₀
  refine le_antisymm (hab i₀ hi₀) ?_
  by_contra! hlt
  have herase_le : ∏ i ∈ s.erase i₀, a i ≤ ∏ i ∈ s.erase i₀, b i :=
    Finset.prod_le_prod₀ (fun i hi ↦ ha0 i (Finset.mem_of_mem_erase hi))
      (fun i hi ↦ hab i (Finset.mem_of_mem_erase hi))
  have herase_pos : 0 < ∏ i ∈ s.erase i₀, b i :=
    Finset.prod_pos fun i hi ↦ hb_pos i (Finset.mem_of_mem_erase hi)
  have hstrict : ∏ i ∈ s, a i < ∏ i ∈ s, b i := by
    rw [← Finset.mul_prod_erase s a hi₀, ← Finset.mul_prod_erase s b hi₀]
    calc a i₀ * ∏ i ∈ s.erase i₀, a i
        ≤ a i₀ * ∏ i ∈ s.erase i₀, b i := mul_le_mul_of_nonneg_left herase_le (ha0 i₀ hi₀)
      _ < b i₀ * ∏ i ∈ s.erase i₀, b i := mul_lt_mul_of_pos_right hlt herase_pos
  linarith

/-- For `2 ≤ m`, positive exponents `p : Fin m → ℝ`, and `f : (j : Fin m) → PolydiscHardy (p j) 1`,
the product `z ↦ ∏ j, ‖f j z‖ ^ p j` is integrable against
`polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2)`. -/
theorem integrable_prod_norm_rpow_burbea_disc {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    Integrable (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
      (polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2)) := by
  let q1 : Fin 1 → ℝ := fun _ ↦ (m : ℝ) - 2
  have hq1 : ∀ i : Fin 1, -1 < q1 i := fun _ ↦ by
    dsimp [q1]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  choose H hH_pt _ using fun j : Fin m ↦ exists_hardyTwo_majorant_1d (f j)
  have hmeas : Measurable (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (continuous_norm.measurable.comp (measurable_polydiscHardy_1d (f j))).pow_const (p j)
  refine (integrable_prod_norm_sq_burbea hm H).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_mem_unitPolydisc_polydiscBergmanMeasure hq1] with z hz
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦ hH_pt j z hz

/-- Burbea's sharp $m$-fold $H^{p_j}(\mathbf{U})$ inequality on the unit disc in Hardy-norm form
(`2 ≤ m`). -/
theorem burbea_disc_le_norm {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
      ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m, ‖f j‖ ^ p j := by
  let q1 : Fin 1 → ℝ := fun _ ↦ (m : ℝ) - 2
  have hq1 : ∀ i : Fin 1, -1 < q1 i := fun _ ↦ by
    dsimp [q1]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  choose H hH_pt hH_norm using fun j : Fin m ↦ exists_hardyTwo_majorant_1d (f j)
  calc ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j) ∂polydiscBergmanMeasure q1
      ≤ ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 :=
        integral_mono_ae (integrable_prod_norm_rpow_burbea_disc hm f)
          (integrable_prod_norm_sq_burbea hm H)
          ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq1).mono fun z hz ↦
            Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              fun j _ ↦ hH_pt j z hz)
    _ ≤ ∏ j : Fin m, ‖H j‖ ^ 2 := burbea_polydisc_two_le_norm hm H
    _ ≤ ∏ j : Fin m, ‖f j‖ ^ p j :=
        Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ hH_norm j

/-- Burbea's sharp $m$-fold $H^{p_j}(\mathbf{U})$ isoperimetric inequality on the unit disc in
boundary-integral form (`2 ≤ m`). -/
theorem burbea_disc_le {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
      ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m,
        ∫ θ : Fin 1 → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure 1 := by
  simp_rw [integral_norm_radialBoundaryValue_rpow_eq_norm_rpow]
  exact burbea_disc_le_norm hm f

private lemma eq_szegoPowerVec_of_norm_rpow_eq {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 1) {ζ : Fin 1 → ℂ} (hζ : ζ ∈ unitPolydisc 1)
    {D : ℂ} (hD : D ≠ 0)
    (hnorm : ∀ z ∈ unitPolydisc 1, ‖f z‖ ^ p = ‖D * polydiscSzegoKernel 1 z ζ‖ ^ 2) :
    ∃ C : ℂ, C ≠ 0 ∧ f = C • polydiscSzegoPowerVec p 1 hζ := by
  have hp : 0 < p := Fact.out
  let S : PolydiscHardy p 1 := polydiscSzegoPowerVec p 1 hζ
  have hS_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, S (fun _ ↦ w) ≠ 0 := fun w hw ↦ by
    have hw_mem : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
      mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    rw [polydiscSzegoPowerVec_apply_of_mem p 1 hζ hw_mem]
    exact polydiscSzegoPower_ne_zero_of_mem hp hw_mem hζ
  let Q : ℂ → ℂ := fun w ↦ f (fun _ ↦ w) / S (fun _ ↦ w)
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball (0 : ℂ) 1) := by
    have hf1 : DifferentiableOn ℂ (fun w : ℂ ↦ f (fun _ ↦ w)) (Metric.ball (0 : ℂ) 1) :=
      f.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    have hS1 : DifferentiableOn ℂ (fun w : ℂ ↦ S (fun _ ↦ w)) (Metric.ball (0 : ℂ) 1) :=
      S.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    exact hf1.div hS1 hS_ne
  have hQ_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖Q w‖ = ‖D‖ ^ (2 / p) := fun w hw ↦ by
    have hw_mem : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
      mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    have h1 := hnorm (fun _ ↦ w) hw_mem
    rw [norm_mul, mul_pow, ← norm_polydiscSzegoPower_rpow hp 1 (fun _ ↦ w) ζ,
      ← polydiscSzegoPowerVec_apply_of_mem p 1 hζ hw_mem] at h1
    have hD_pow : ‖D‖ ^ (2 : ℕ) = (‖D‖ ^ (2 / p)) ^ p := by
      rw [← Real.rpow_mul (norm_nonneg D), div_mul_cancel₀ 2 hp.ne', Real.rpow_two]
    rw [hD_pow, ← Real.mul_rpow (Real.rpow_nonneg (norm_nonneg D) _) (norm_nonneg _)] at h1
    have hf_eq : ‖f (fun _ ↦ w)‖ = ‖D‖ ^ (2 / p) * ‖S (fun _ ↦ w)‖ := by
      have h1' := congrArg (fun x : ℝ ↦ x ^ (1 / p)) h1
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg D) _) (norm_nonneg _)),
        mul_one_div_cancel hp.ne', Real.rpow_one] at h1'
    have hS_pos : 0 < ‖S (fun _ ↦ w)‖ := norm_pos_iff.mpr (hS_ne w hw)
    dsimp [Q]
    rw [norm_div, hf_eq, mul_div_cancel_right₀ _ hS_pos.ne']
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hQ_max : IsMaxOn (norm ∘ Q) (Metric.ball (0 : ℂ) 1) 0 := fun w hw ↦ by
    change ‖Q w‖ ≤ ‖Q 0‖
    rw [hQ_norm w hw, hQ_norm 0 h0_mem]
  have hQ_const := Complex.eq_const_of_exists_max hQ_diff h0_mem hQ_max
  refine ⟨Q 0, ?_, PolydiscHardy.ext fun z hz ↦ ?_⟩
  · intro h0
    have hn := hQ_norm 0 h0_mem
    rw [h0, norm_zero] at hn
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hD) (2 / p)).ne' hn.symm
  · have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    have hQw : f (fun _ ↦ z 0) / S (fun _ ↦ z 0) = Q 0 := hQ_const hz0
    change f z = Q 0 * S z
    rw [hzeq, ← hQw, div_mul_cancel₀ _ (hS_ne (z 0) hz0)]

/-- Complete equality characterization for Burbea's $H^{p_j}(\mathbf{U})$ inequality on the unit
disc in Hardy-norm form (`2 ≤ m`): equality holds if and only if some `f j = 0` or all `f j` are
nonzero scalar multiples of `polydiscSzegoPowerVec (p j) 1 hζ` at a common point
`ζ ∈ unitPolydisc 1`. -/
theorem burbea_disc_eq_norm_iff {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    (∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2) =
      ∏ j : Fin m, ‖f j‖ ^ p j) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin 1 → ℂ) (hζ : ζ ∈ unitPolydisc 1) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoPowerVec (p j) 1 hζ := by
  let q1 : Fin 1 → ℝ := fun _ : Fin 1 ↦ (m : ℝ) - 2
  have hq1 : ∀ i : Fin 1, -1 < q1 i := fun _ ↦ by
    dsimp [q1]; linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  constructor
  · intro heq
    by_cases h0 : ∃ j : Fin m, f j = 0
    · exact Or.inl h0
    · push Not at h0
      choose H hH_pt hH_norm using fun j : Fin m ↦ exists_hardyTwo_majorant_1d (f j)
      have hle1 : ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j) ∂polydiscBergmanMeasure q1 ≤
          ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 :=
        integral_mono_ae (integrable_prod_norm_rpow_burbea_disc hm f)
          (integrable_prod_norm_sq_burbea hm H)
          ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq1).mono fun z hz ↦
            Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              fun j _ ↦ hH_pt j z hz)
      have hle2 : ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 ≤
          ∏ j : Fin m, ‖H j‖ ^ 2 := burbea_polydisc_two_le_norm hm H
      have hle3 : ∏ j : Fin m, ‖H j‖ ^ 2 ≤ ∏ j : Fin m, ‖f j‖ ^ p j :=
        Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ hH_norm j
      have heq_int : ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j) ∂polydiscBergmanMeasure q1 =
          ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 := by
        linarith
      have heq_H : ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 =
          ∏ j : Fin m, ‖H j‖ ^ 2 := by linarith
      have hPf_pos : 0 < ∏ j : Fin m, ‖f j‖ ^ p j :=
        Finset.prod_pos fun j _ ↦
          Real.rpow_pos_of_pos
            ((PolydiscHardy.norm_nonneg (f j)).lt_of_ne'
              (PolydiscHardy.norm_eq_zero.not.mpr (h0 j)))
            (p j)
      have hH_ne : ∀ j : Fin m, H j ≠ 0 := fun j hj0 ↦ by
        have hPH0 : ∏ k : Fin m, ‖H k‖ ^ 2 = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0])
        linarith
      rcases (burbea_polydisc_two_eq_norm_iff hm H).mp heq_H with ⟨j, hj⟩ | ⟨ζ, hζ, D, hD, hHD⟩
      · exact False.elim (hH_ne j hj)
      · let Δ : (Fin 1 → ℂ) → ℝ :=
          fun z ↦ (∏ j : Fin m, ‖H j z‖ ^ 2) - ∏ j : Fin m, ‖f j z‖ ^ p j
        have hΔ_nn : ∀ z : Fin 1 → ℂ, 0 ≤ Δ z := fun z ↦ by
          by_cases hz : z ∈ unitPolydisc 1
          · exact sub_nonneg.mpr
              (Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                fun j _ ↦ hH_pt j z hz)
          · have hHz0 : ∏ j : Fin m, ‖H j z‖ ^ 2 = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨0, lt_of_lt_of_le zero_lt_two hm⟩)
                (by simp [(H ⟨0, lt_of_lt_of_le zero_lt_two hm⟩).eq_zero_of_notMem hz])
            have hfz0 : ∏ j : Fin m, ‖f j z‖ ^ p j = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ ⟨0, lt_of_lt_of_le zero_lt_two hm⟩)
                (by simp [(f ⟨0, lt_of_lt_of_le zero_lt_two hm⟩).eq_zero_of_notMem hz,
                  Real.zero_rpow (Fact.out : 0 < p ⟨0, lt_of_lt_of_le zero_lt_two hm⟩).ne'])
            simp [Δ, hHz0, hfz0]
        have hΔ_int : Integrable Δ (polydiscBergmanMeasure q1) :=
          (integrable_prod_norm_sq_burbea hm H).sub (integrable_prod_norm_rpow_burbea_disc hm f)
        have hΔ_int_zero : ∫ z : Fin 1 → ℂ, Δ z ∂polydiscBergmanMeasure q1 = 0 := by
          rw [integral_sub (integrable_prod_norm_sq_burbea hm H)
            (integrable_prod_norm_rpow_burbea_disc hm f), heq_int, sub_self]
        have hΔ_ae : ∀ᵐ z ∂polydiscBergmanMeasure q1, Δ z = 0 :=
          (integral_eq_zero_iff_of_nonneg hΔ_nn hΔ_int).mp hΔ_int_zero
        have hΔ_cont : ContinuousOn Δ (unitPolydisc 1) :=
          (continuousOn_finsetProd Finset.univ fun j _ ↦ ((H j).continuousOn.norm.pow 2)).sub
            (continuousOn_finsetProd Finset.univ fun j _ ↦
              ((f j).continuousOn.norm.rpow_const fun _ _ ↦
                Or.inr (Fact.out : 0 < p j).le))
        have hΔ_zero := eq_zero_on_unitPolydisc_one_of_ae_zero
          (show -1 < (m : ℝ) - 2 by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm])
          hΔ_cont hΔ_ae
        have hH_pos : ∀ j : Fin m, ∀ z ∈ unitPolydisc 1, 0 < ‖H j z‖ ^ 2 := fun j z hz ↦ by
          rw [hHD j, PolydiscHardy.smul_apply, polydiscSzegoKernelVec_apply_of_mem 1 hζ hz]
          exact sq_pos_of_pos (norm_pos_iff.mpr
            (mul_ne_zero (hD j) (polydiscSzegoKernel_ne_zero_of_mem hz hζ)))
        have hfactor_eq : ∀ j : Fin m, ∀ z ∈ unitPolydisc 1,
            ‖f j z‖ ^ p j = ‖D j * polydiscSzegoKernel 1 z ζ‖ ^ 2 := by
          intro j z hz
          have hprod_z : ∏ k : Fin m, ‖f k z‖ ^ p k = ∏ k : Fin m, ‖H k z‖ ^ 2 :=
            (sub_eq_zero.mp (hΔ_zero z hz)).symm
          have hj_eq := prod_eq_iff_of_le_of_pos
            (fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (fun k _ ↦ hH_pt k z hz)
            (fun k _ ↦ hH_pos k z hz)
            hprod_z j (Finset.mem_univ j)
          rwa [hHD j, PolydiscHardy.smul_apply, polydiscSzegoKernelVec_apply_of_mem 1 hζ hz]
            at hj_eq
        choose C hC_ne hfC using fun j : Fin m ↦
          eq_szegoPowerVec_of_norm_rpow_eq (f j) hζ (hD j) (hfactor_eq j)
        exact Or.inr ⟨ζ, hζ, C, hC_ne, hfC⟩
  · rintro (⟨j₀, hj₀⟩ | ⟨ζ, hζ, C, hC_ne, hfC⟩)
    · have hp₀ : 0 < p j₀ := Fact.out
      have hL : (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) = 0 := funext fun z ↦
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀, Real.zero_rpow hp₀.ne'])
      have hR : ∏ j : Fin m, ‖f j‖ ^ p j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (by simp [hj₀, PolydiscHardy.norm_zero, Real.zero_rpow hp₀.ne'])
      rw [hL, Pi.zero_def, integral_zero, hR]
    · let D : Fin m → ℂ := fun j ↦ ((‖C j‖ ^ (p j / 2) : ℝ) : ℂ)
      have hD_ne : ∀ j : Fin m, D j ≠ 0 := fun j ↦
        Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hC_ne j)) (p j / 2)).ne'
      let H : Fin m → PolydiscHardy 2 1 := fun j ↦ D j • polydiscSzegoKernelVec 1 hζ
      have hH_eq := (burbea_polydisc_two_eq_norm_iff hm H).mpr
        (Or.inr ⟨ζ, hζ, D, hD_ne, fun _ ↦ rfl⟩)
      have hD_sq : ∀ j : Fin m, ‖D j‖ ^ 2 = ‖C j‖ ^ p j := fun j ↦ by
        have hpj : 0 < p j := Fact.out
        dsimp [D]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          div_mul_cancel₀ _ two_ne_zero]
      have hint_eq :
          ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j) ∂polydiscBergmanMeasure q1 =
            ∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖H j z‖ ^ 2) ∂polydiscBergmanMeasure q1 := by
        refine integral_congr_ae
          ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq1).mono fun z hz ↦ ?_)
        dsimp only
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hpj : 0 < p j := Fact.out
        rw [hfC j, PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) 1 hζ hz,
          norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          norm_polydiscSzegoPower_rpow hpj 1 z ζ]
        dsimp [H]
        rw [PolydiscHardy.smul_apply, polydiscSzegoKernelVec_apply_of_mem 1 hζ hz, norm_mul,
          mul_pow, hD_sq j]
      have hnorm_eq : (∏ j : Fin m, ‖f j‖ ^ p j) = ∏ j : Fin m, ‖H j‖ ^ 2 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hfC j, PolydiscHardy.norm_smul, Real.mul_rpow (norm_nonneg _)
            (PolydiscHardy.norm_nonneg _),
          norm_rpow_polydiscSzegoPowerVec (p j) 1 hζ]
        dsimp [H]
        rw [PolydiscHardy.norm_smul, mul_pow, norm_sq_polydiscSzegoKernelVec hζ, hD_sq j]
      rw [hint_eq, hnorm_eq]
      exact hH_eq

/-- Complete equality characterization for Burbea's $H^{p_j}(\mathbf{U})$ isoperimetric inequality
on the unit disc in boundary-integral form (`2 ≤ m`). -/
theorem burbea_disc_eq_iff {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    (∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin 1 → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure 1) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin 1 → ℂ) (hζ : ζ ∈ unitPolydisc 1) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoPowerVec (p j) 1 hζ := by
  simp_rw [integral_norm_radialBoundaryValue_rpow_eq_norm_rpow]
  exact burbea_disc_eq_norm_iff hm f

/-- Pointwise-on-`unitPolydisc 1` formulation of the equality characterization for Burbea's
$H^{p_j}(\mathbf{U})$ isoperimetric inequality (`2 ≤ m`). -/
theorem burbea_disc_eq_iff_pointwise {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j : Fin m, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    (∫ z : Fin 1 → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin 1 ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin 1 → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure 1) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ ζ ∈ unitPolydisc 1, ∃ C : Fin m → ℂ,
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, ∀ z ∈ unitPolydisc 1,
              f j z = C j * polydiscSzegoPower (p j) 1 z ζ := by
  rw [burbea_disc_eq_iff hm f]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j z hz ↦ ?_⟩
    rw [hfC j, PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) 1 hζ hz]
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j ↦ PolydiscHardy.ext fun z hz ↦ ?_⟩
    rw [hfC j z hz, PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) 1 hζ hz]

end BurbeaDiscMain

/-! ### Section 4: One-Dimensional `ℂ` Corollaries on `normWeightedDiskMeasure` -/

section ComplexDiskCorollaries

/-- Integrability of `w ↦ ∏ j, ‖f j (fun _ ↦ w)‖ ^ p j` on `ℂ` against
`normWeightedDiskMeasure ((m : ℝ) - 2)` for `2 ≤ m` and `hp : ∀ j, 0 < p j`. -/
theorem integrable_prod_norm_rpow_normWeightedDiskMeasure {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    Integrable (fun w : ℂ ↦ ∏ j : Fin m, ‖f j (fun _ ↦ w)‖ ^ p j)
      (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
  have : ∀ j : Fin m, Fact (0 < p j) := fun j ↦ ⟨hp j⟩
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  exact (integrable_polydiscBergmanMeasure_one_iff hq
    (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)).mp
    (integrable_prod_norm_rpow_burbea_disc hm f)

/-- One-dimensional `ℂ` Hardy-norm form of Burbea's unit disc inequality against
`normWeightedDiskMeasure ((m : ℝ) - 2)` (`2 ≤ m`, `hp : ∀ j, 0 < p j`). -/
theorem burbea_disc_complex_le_norm {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    ∫ w : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ w)‖ ^ p j)
      ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
      ∏ j : Fin m, ‖f j‖ ^ p j := by
  have : ∀ j : Fin m, Fact (0 < p j) := fun j ↦ ⟨hp j⟩
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rw [← integral_polydiscBergmanMeasure_one hq (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)]
  exact burbea_disc_le_norm hm f

/-- One-dimensional `ℂ` boundary-integral form of Burbea's unit disc inequality against
`normWeightedDiskMeasure ((m : ℝ) - 2)` and `PolydiscHardyCore.unitCircleMeasure`. -/
theorem burbea_disc_complex_le {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    ∫ w : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ w)‖ ^ p j)
      ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
      ∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j
          ∂PolydiscHardyCore.unitCircleMeasure := by
  have : ∀ j : Fin m, Fact (0 < p j) := fun j ↦ ⟨hp j⟩
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rw [← integral_polydiscBergmanMeasure_one hq (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)]
  have hbdy : (∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j
          ∂PolydiscHardyCore.unitCircleMeasure) =
      ∏ j : Fin m,
        ∫ θ : Fin 1 → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure 1 :=
    Finset.prod_congr rfl fun j _ ↦
      (integral_polydiscTorusMeasure_one
        (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦ ‖radialBoundaryValue (f j) θ‖ ^ p j)).symm
  rw [hbdy]
  exact burbea_disc_le hm f

/-- Complete equality characterization for Burbea's unit disc inequality on `ℂ` against
`normWeightedDiskMeasure ((m : ℝ) - 2)` and `PolydiscHardyCore.unitCircleMeasure` (`2 ≤ m`,
`hp : ∀ j, 0 < p j`). -/
theorem burbea_disc_complex_eq_iff {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ j : Fin m, 0 < p j) (f : (j : Fin m) → PolydiscHardy (p j) 1) :
    (∫ w : ℂ, (∏ j : Fin m, ‖f j (fun _ ↦ w)‖ ^ p j)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j
          ∂PolydiscHardyCore.unitCircleMeasure) ↔
      (∃ j : Fin m, ∀ w ∈ Metric.ball (0 : ℂ) 1, f j (fun _ ↦ w) = 0) ∨
        ∃ ζ ∈ Metric.ball (0 : ℂ) 1, ∃ C : Fin m → ℂ,
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, ∀ w ∈ Metric.ball (0 : ℂ) 1,
              f j (fun _ ↦ w) = C j * (1 - w * starRingEnd ℂ ζ) ^ (-(2 / p j : ℂ)) := by
  have : ∀ j : Fin m, Fact (0 < p j) := fun j ↦ ⟨hp j⟩
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rw [← integral_polydiscBergmanMeasure_one hq (fun z : Fin 1 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)]
  have hbdy : (∏ j : Fin m,
        ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) (fun _ ↦ θ)‖ ^ p j
          ∂PolydiscHardyCore.unitCircleMeasure) =
      ∏ j : Fin m,
        ∫ θ : Fin 1 → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure 1 :=
    Finset.prod_congr rfl fun j _ ↦
      (integral_polydiscTorusMeasure_one
        (fun θ : Fin 1 → AddCircle (1 : ℝ) ↦ ‖radialBoundaryValue (f j) θ‖ ^ p j)).symm
  rw [hbdy, burbea_disc_eq_iff_pointwise hm f]
  have hzero_iff : (∃ j : Fin m, f j = 0) ↔
      ∃ j : Fin m, ∀ w ∈ Metric.ball (0 : ℂ) 1, f j (fun _ ↦ w) = 0 :=
    exists_congr fun j ↦ ⟨fun hj w _ ↦ by simp [hj], fun hj ↦ PolydiscHardy.ext fun z hz ↦ by
      have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
      have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
      rw [PolydiscHardy.zero_apply, hzeq]
      exact hj (z 0) hz0⟩
  refine or_congr hzero_iff ⟨?_, ?_⟩
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ 0, mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hζ 0), C, hC, fun j w hw ↦ ?_⟩
    have hw_mem : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
      mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    rw [hfC j (fun _ ↦ w) hw_mem, polydiscSzegoPower_eq, Fin.prod_univ_one]
  · rintro ⟨ζ₀, hζ₀, C, hC, hfC⟩
    let ζ : Fin 1 → ℂ := fun _ ↦ ζ₀
    have hζ : ζ ∈ unitPolydisc 1 := mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hζ₀
    refine ⟨ζ, hζ, C, hC, fun j z hz ↦ ?_⟩
    have hz0 : z 0 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hzeq, hfC j (z 0) hz0, polydiscSzegoPower_eq, Fin.prod_univ_one]

end ComplexDiskCorollaries

end Papers.arxiv_1105_4374
