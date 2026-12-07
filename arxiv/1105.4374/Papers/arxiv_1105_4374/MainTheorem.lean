/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
"A Sharp inequality for holomorphic functions on the polydisc",
arXiv:1105.4374v3, https://arxiv.org/abs/1105.4374v3. Original paper
copyright (c) 2011 Marijan Marković, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Papers.arxiv_1105_4374.BurbeaSeries
public import Papers.arxiv_1105_4374.PrivalovSpace
public import Papers.arxiv_1105_4374.SliceBergmanBranch

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem 1.3 and Corollaries 1.4–1.5 on the Unit Polydisc

Proves the main results of Marković's `arXiv:1105.4374v3` on the unit polydisc $\mathbf{U}^n$:

* **Theorem 1.3** (`main.tex:528-538`, proof at `main.tex:713-760`):
  for all dimensions `n : ℕ`, integers `2 ≤ m`, exponents `0 < p j`, and Hardy functions
  `f j : PolydiscHardy (p j) n`,
  $$\int_{\mathbf{U}^n} \prod_{j=1}^m |f_j|^{p_j}\,d\mu_{\mathbf{m-2}}
    \le \prod_{j=1}^m \int_{\mathbf{T}^n} |f_j|^{p_j}\,dm_n,$$
  with equality if and only if either some `f j = 0` or there exist `ζ ∈ unitPolydisc n` and
  constants `C j ≠ 0` such that `f j = C j • polydiscSzegoPowerVec (p j) n hζ` for all `j`;
* **Corollary 1.4** (`main.tex:547-550`): for `1 ≤ p` and `2 ≤ m`, the `m`-multilinear
  multiplication map $\beta : \bigotimes_{j=1}^m H^p(\mathbf{U}^n) \to
  A^p_{\mathbf{m-2}}(\mathbf{U}^n)$ is continuous of operator norm `1`
  (`norm_betaContinuousMultilinearMap_eq_one`);
* **Corollary 1.5** (`main.tex:552-566`): the single-function sharp inequality
  $\int_{\mathbf{U}^n} |f|^{mp}\,d\mu_{\mathbf{m-2}} \le (\int_{\mathbf{T}^n} |f|^p\,dm_n)^m$,
  its complete equality characterization (`f = λ • polydiscSzegoPowerVec p n hζ`), the inclusion
  $I_{p,m} : H^p(\mathbf{U}^n) \to A^{mp}_{\mathbf{m-2}}(\mathbf{U}^n)$ satisfying
  $\|I_{p,m}(f)\| \le \|f\|$, and $\|I_{p,m}\| = 1$ for `1 ≤ p`, together with the Strebel
  (`n = 1, m = 2`, Eq. (1.5)) and Burbea (`n = 1, m ≥ 2`, Eq. (1.6)) specializations.

## Source correspondence

* `main.tex` lines 466–480, 528–566, and 713–760.

## Formalization notes

None for Theorem 1.3, Corollary 1.4, or Corollary 1.5.
-/

public section
noncomputable section

namespace Papers.arxiv_1105_4374

open Complex Filter MeasureTheory Metric Set Topology
open PolydiscHardyCore (unitCircleMeasure circleChar)
open scoped ENNReal NNReal Real ComplexConjugate

private lemma measurable_of_continuousOn_open_zero_mt {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {g : X → ℂ}
    (hcont : ContinuousOn g U) (hzero : ∀ x, x ∉ U → g x = 0) : Measurable g := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have h1 : MeasurableSet (U ∩ g ⁻¹' V) := (hcont.isOpen_inter_preimage hU hV).measurableSet
  by_cases h0 : (0 : ℂ) ∈ V
  · rw [show g ⁻¹' V = Uᶜ ∪ (U ∩ g ⁻¹' V) by
      ext x; simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff]
      by_cases hx : x ∈ U; · simp [hx]
      · simp [hx, hzero x hx, h0]]
    exact hU.measurableSet.compl.union h1
  · rw [show g ⁻¹' V = U ∩ g ⁻¹' V by
      ext x; simp only [mem_preimage, mem_inter_iff]
      exact ⟨fun hxV ↦ ⟨by by_contra hx; exact h0 (hzero x hx ▸ hxV), hxV⟩, And.right⟩]
    exact h1

private lemma cons_mem_unitPolydisc_mt {d : ℕ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {w : Fin d → ℂ} (hw : w ∈ unitPolydisc d) :
    Fin.cons (α := fun _ ↦ ℂ) z w ∈ unitPolydisc (d + 1) :=
  mem_unitPolydisc_iff.mpr fun i ↦
    Fin.cases (mem_ball_zero_iff.mp hz) (fun j ↦ mem_unitPolydisc_iff.mp hw j) i

/-! ### Section 1: Theorem 1.3 — Sharp Polydisc Inequality -/

section Theorem13Inequality

private theorem burbea_polydisc_integrable_and_le_norm :
    ∀ (n : ℕ) {m : ℕ} (_hm : 2 ≤ m) {p : Fin m → ℝ} [∀ j, Fact (0 < p j)]
      (f : (j : Fin m) → PolydiscHardy (p j) n),
      Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
        (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ∧
      (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) ≤
        ∏ j : Fin m, ‖f j‖ ^ p j
  | 0, m, hm, p, _, f => by
    have hq0 : ∀ k : Fin 0, -1 < ((m : ℝ) - 2) := fun k ↦ k.elim0
    have : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin 0 ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq0
    have hconst : (fun z : Fin 0 → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) =
        fun _ ↦ ∏ j : Fin m, ‖f j 0‖ ^ p j :=
      funext fun z ↦ by rw [Subsingleton.elim z 0]
    refine ⟨hconst ▸ integrable_const _, ?_⟩
    rw [hconst, integral_const, probReal_univ, one_smul]
    refine finset_prod_le_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦ ?_
    have hmean := polydiscRadialMean_diag_le_norm_rpow (f j) le_rfl zero_lt_one
    have hm0 : polydiscRadialMean (p j) (f j) (fun _ ↦ 0) = ‖f j 0‖ ^ p j := by
      rw [polydiscRadialMean_def, integral_polydiscTorusMeasure_zero,
        Subsingleton.elim (polydiscRadialPoint (fun _ ↦ 0) 0) 0]
    rwa [hm0] at hmean
  | d + 1, m, hm, p, inst, f => by
    have hp : ∀ j : Fin m, 0 < p j := fun j ↦ (inst j).out
    have hq_one : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
    have hq_succ : ∀ k : Fin (d + 1), -1 < ((m : ℝ) - 2) := fun _ ↦ hq_one
    have hq_tail : ∀ k : Fin d, -1 < ((m : ℝ) - 2) := fun _ ↦ hq_one
    have : IsProbabilityMeasure (normWeightedDiskMeasure ((m : ℝ) - 2)) :=
      ⟨normWeightedDiskMeasure_univ hq_one⟩
    have : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) :=
      isProbabilityMeasure_polydiscBergmanMeasure hq_tail
    have hm_F : Measurable (fun z : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        (((measurable_of_continuousOn_open_zero_mt (isOpen_unitPolydisc (d + 1))
          (f j).continuousOn fun _ hz ↦ (f j).eq_zero_of_notMem hz).norm).pow_const (p j))
    let μ_coord : Fin (d + 1) → Measure ℂ := fun _ ↦ normWeightedDiskMeasure ((m : ℝ) - 2)
    have hmp := (measurePreserving_piFinSuccAbove μ_coord 0).symm
    have hcast : ∀ q : ℂ × (Fin d → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm q =
          Fin.cons q.1 q.2 :=
      fun q ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hslice_le : ∀ z₁ ∈ ball (0 : ℂ) 1,
        (∫⁻ w : Fin d → ℂ,
          ENNReal.ofReal (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
            ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) ≤
          ENNReal.ofReal (∏ j : Fin m, hardySliceMean (f j) z₁) := fun z₁ hz₁ ↦ by
      let g : (j : Fin m) → PolydiscHardy (p j) d := fun j ↦ hardySliceLeft (f j) hz₁
      obtain ⟨hg_int, hg_le⟩ := burbea_polydisc_integrable_and_le_norm d hm g
      have hae_eq : (fun w : Fin d → ℂ ↦
            ENNReal.ofReal (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j))
          =ᵐ[polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)]
          fun w ↦ ENNReal.ofReal (∏ j : Fin m, ‖g j w‖ ^ p j) :=
        (ae_mem_unitPolydisc_polydiscBergmanMeasure hq_tail).mono fun w hw ↦ by
          dsimp [g]; congr 1
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [hardySliceLeft_apply_of_mem (f j) hz₁ hw]
      rw [lintegral_congr_ae hae_eq,
        ← ofReal_integral_eq_lintegral_ofReal hg_int
          (Eventually.of_forall fun _ ↦
            Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine ENNReal.ofReal_le_ofReal (hg_le.trans_eq ?_)
      exact Finset.prod_congr rfl fun j _ ↦ (hardySliceMean_eq_norm_rpow (f j) hz₁).symm
    have hslice_priv : ∀ j : Fin m, IsPrivalov 1 (hardySliceMean (f j)) ∧
        ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (hardySliceMean (f j)) θ
          ∂unitCircleMeasure = ‖f j‖ ^ p j := fun j ↦ by
      obtain ⟨_, hp1, hb⟩ := isPrivalov_one_hardySliceMean (f j)
      exact ⟨hp1, hb⟩
    have hu_int : Integrable (fun z₁ : ℂ ↦ ∏ j : Fin m, hardySliceMean (f j) z₁)
        (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      have h := integrable_prod_rpow_privalov_disc hm (p := fun _ : Fin m ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (u := fun j ↦ hardySliceMean (f j))
        (fun j ↦ (hslice_priv j).1)
      simpa only [Real.rpow_one] using h
    have hu_le : ∫ z₁ : ℂ, (∏ j : Fin m, hardySliceMean (f j) z₁)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤ ∏ j : Fin m, ‖f j‖ ^ p j := by
      have h := burbea_privalov_disc_le hm (p := fun _ : Fin m ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (u := fun j ↦ hardySliceMean (f j))
        (fun j ↦ (hslice_priv j).1)
      simpa only [Real.rpow_one, (hslice_priv _).2] using h
    have hF_int : Integrable (fun z : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
        (polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2)) := by
      refine ⟨hm_F.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦
          Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      have hm_pair : Measurable (fun q : ℂ × (Fin d → ℂ) ↦
          ENNReal.ofReal (∏ j : Fin m, ‖f j (Fin.cons q.1 q.2)‖ ^ p j)) :=
        ENNReal.measurable_ofReal.comp (hm_F.comp
          (by simpa [funext hcast] using
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurable))
      have hswap : (∫⁻ z : Fin (d + 1) → ℂ,
            ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j)
              ∂polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2)) =
          ∫⁻ z₁ : ℂ, (∫⁻ w : Fin d → ℂ,
            ENNReal.ofReal (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
              ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))
            ∂normWeightedDiskMeasure ((m : ℝ) - 2) := by
        have h1 := hmp.lintegral_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurableEmbedding
          (fun z : Fin (d + 1) → ℂ ↦ ENNReal.ofReal (∏ j : Fin m, ‖f j z‖ ^ p j))
        have hpi_eq : (Measure.pi fun j : Fin d ↦ μ_coord (Fin.succAbove 0 j)) =
            polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) := by
          rw [polydiscBergmanMeasure_def]
        rw [polydiscBergmanMeasure_def]
        rw [← h1, hpi_eq]
        simp_rw [hcast]
        exact lintegral_prod _ hm_pair.aemeasurable
      rw [hswap]
      refine (lintegral_mono_ae
        ((ae_mem_ball_normWeightedDiskMeasure _).mono hslice_le)).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hu_int
        (Eventually.of_forall fun z₁ ↦
          Finset.prod_nonneg fun j _ ↦ hardySliceMean_nonneg (f j) z₁)]
      exact ENNReal.ofReal_lt_top
    refine ⟨hF_int, ?_⟩
    rw [integral_polydiscBergmanMeasure_succ_left hq_succ hF_int]
    have hinner_le : ∀ᵐ z₁ ∂normWeightedDiskMeasure ((m : ℝ) - 2),
        (∫ w : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) ≤
          ∏ j : Fin m, hardySliceMean (f j) z₁ :=
      (ae_mem_ball_normWeightedDiskMeasure _).mono fun z₁ hz₁ ↦ by
        let g : (j : Fin m) → PolydiscHardy (p j) d := fun j ↦ hardySliceLeft (f j) hz₁
        obtain ⟨_, hg_le⟩ := burbea_polydisc_integrable_and_le_norm d hm g
        have heq : (∫ w : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
              ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) =
            ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖g j w‖ ^ p j)
              ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) :=
          integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq_tail).mono
            fun w hw ↦ Finset.prod_congr rfl fun j _ ↦ by
              dsimp [g]; rw [hardySliceLeft_apply_of_mem (f j) hz₁ hw])
        rw [heq]
        exact hg_le.trans_eq (Finset.prod_congr rfl fun j _ ↦
          (hardySliceMean_eq_norm_rpow (f j) hz₁).symm)
    have hinner_int : Integrable (fun z₁ : ℂ ↦
        ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))
        (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      have hp_int : Integrable (Function.uncurry fun (z₁ : ℂ) (w : Fin d → ℂ) ↦
          ∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
          ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod
            (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))) := by
        have hpi_eq : (Measure.pi fun j : Fin d ↦ μ_coord (Fin.succAbove 0 j)) =
            polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) := by
          rw [polydiscBergmanMeasure_def]
        have h1 : Integrable
            ((fun z : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm)
            ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod
              (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))) := by
          rw [← hpi_eq]
          exact hmp.integrable_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurableEmbedding
            |>.mpr (by rwa [← polydiscBergmanMeasure_def])
        exact h1.congr (Eventually.of_forall fun q ↦ by simp [Function.uncurry])
      exact hp_int.integral_prod_left
    exact (integral_mono_ae hinner_int hu_int hinner_le).trans hu_le

/-- Integrability of `z ↦ ∏ j, ‖f j z‖ ^ p j` against
`polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)` for all `n : ℕ` and `2 ≤ m`. -/
theorem integrable_prod_norm_rpow_burbea_polydisc {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    Integrable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, ‖f j z‖ ^ p j)
      (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) :=
  (burbea_polydisc_integrable_and_le_norm n hm f).1

/-- **Theorem 1.3 (Hardy-Norm Form, `main.tex:528-533`)**: for all `n : ℕ`,
`2 ≤ m`, `0 < p j`, and `f j : PolydiscHardy (p j) n`,
`∫ z, (∏ j, ‖f j z‖ ^ p j) ∂polydiscBergmanMeasure (fun _ ↦ m - 2) ≤ ∏ j, ‖f j‖ ^ p j`. -/
theorem burbea_polydisc_le_norm {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m, ‖f j‖ ^ p j :=
  (burbea_polydisc_integrable_and_le_norm n hm f).2

/-- **Theorem 1.3 (Boundary-Integral Form, `main.tex:528-533`)**:
`∫_{\mathbf{U}^n} ∏_{j=1}^m |f_j|^{p_j} dμ_{\mathbf{m-2}} ≤
  ∏_{j=1}^m ∫_{\mathbf{T}^n} |f_j|^{p_j} dm_n`. -/
theorem burbea_polydisc_le {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure n := by
  simp_rw [integral_norm_radialBoundaryValue_rpow_eq_norm_rpow]
  exact burbea_polydisc_le_norm hm f

end Theorem13Inequality

/-! ### Section 2: Theorem 1.3 — Complete Equality Characterization -/

section Theorem13Equality

private theorem zero_free_of_burbea_polydisc_eq_norm :
    ∀ (n : ℕ) {m : ℕ} (_hm : 2 ≤ m) {p : Fin m → ℝ} [∀ j, Fact (0 < p j)]
      (f : (j : Fin m) → PolydiscHardy (p j) n),
      (∀ j : Fin m, f j ≠ 0) →
      (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
        ∏ j : Fin m, ‖f j‖ ^ p j) →
      ∀ j : Fin m, ∀ z ∈ unitPolydisc n, f j z ≠ 0
  | 0, m, _, p, _, f, hfnz, _, j, z, _ => by
    intro h0
    apply hfnz j
    apply PolydiscHardy.ext; intro w _
    rw [PolydiscHardy.zero_apply, Subsingleton.elim w z, h0]
  | d + 1, m, hm, p, inst, f, hfnz, heq, j₀, z, hz => by
    have hp : ∀ j : Fin m, 0 < p j := fun j ↦ (inst j).out
    have hq_one : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
    have hq_succ : ∀ k : Fin (d + 1), -1 < ((m : ℝ) - 2) := fun _ ↦ hq_one
    have hq_tail : ∀ k : Fin d, -1 < ((m : ℝ) - 2) := fun _ ↦ hq_one
    let u : Fin m → ℂ → ℝ := fun j ↦ hardySliceMean (f j)
    let ψ : ℂ → ℝ := fun z₁ ↦
      ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)
    have hu_priv : ∀ j : Fin m, ContinuousOn (u j) (ball (0 : ℂ) 1) ∧ IsPrivalov 1 (u j) ∧
        ∫ θ : AddCircle (1 : ℝ), privalovBoundaryValue (u j) θ ∂unitCircleMeasure =
          ‖f j‖ ^ p j := fun j ↦ isPrivalov_one_hardySliceMean (f j)
    have hψ_cont : ContinuousOn ψ (ball (0 : ℂ) 1) :=
      continuousOn_bergmanSliceIntegral hm f
        (fun g ↦ burbea_polydisc_integrable_and_le_norm d hm g)
    have hF_int := integrable_prod_norm_rpow_burbea_polydisc hm f
    have hψ_int : Integrable ψ (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      have : IsProbabilityMeasure (normWeightedDiskMeasure ((m : ℝ) - 2)) :=
        ⟨normWeightedDiskMeasure_univ hq_one⟩
      have : IsProbabilityMeasure (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) :=
        isProbabilityMeasure_polydiscBergmanMeasure hq_tail
      let μ_coord : Fin (d + 1) → Measure ℂ := fun _ ↦ normWeightedDiskMeasure ((m : ℝ) - 2)
      have hmp := (measurePreserving_piFinSuccAbove μ_coord 0).symm
      have hcast : ∀ q : ℂ × (Fin d → ℂ),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm q =
            Fin.cons q.1 q.2 :=
        fun q ↦ by ext i; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hpi_eq : (Measure.pi fun j : Fin d ↦ μ_coord (Fin.succAbove 0 j)) =
          polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) := by
        rw [polydiscBergmanMeasure_def]
      have h1 : Integrable (Function.uncurry fun (z₁ : ℂ) (w : Fin d → ℂ) ↦
          ∏ j : Fin m, ‖f j (Fin.cons z₁ w)‖ ^ p j)
          ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod
            (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))) := by
        have hcomp : Integrable
            ((fun x : Fin (d + 1) → ℂ ↦ ∏ j : Fin m, ‖f j x‖ ^ p j) ∘
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm)
            ((normWeightedDiskMeasure ((m : ℝ) - 2)).prod
              (polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2))) := by
          rw [← hpi_eq]
          exact hmp.integrable_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) 0).symm.measurableEmbedding
            |>.mpr (by rwa [← polydiscBergmanMeasure_def])
        exact hcomp.congr (Eventually.of_forall fun q ↦ by simp [Function.uncurry])
      exact h1.integral_prod_left
    have hu_prod_int : Integrable (fun z₁ : ℂ ↦ ∏ j : Fin m, u j z₁)
        (normWeightedDiskMeasure ((m : ℝ) - 2)) := by
      have h := integrable_prod_rpow_privalov_disc hm (p := fun _ : Fin m ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (u := u) (fun j ↦ (hu_priv j).2.1)
      simpa only [Real.rpow_one] using h
    have hψ_le_u : ∀ z₁ ∈ ball (0 : ℂ) 1, ψ z₁ ≤ ∏ j : Fin m, u j z₁ := fun z₁ hz₁ ↦ by
      let g : (j : Fin m) → PolydiscHardy (p j) d := fun j ↦ hardySliceLeft (f j) hz₁
      have heq_w : ψ z₁ = ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖g j w‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) :=
        integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq_tail).mono fun w hw ↦
          Finset.prod_congr rfl fun j _ ↦ by
            dsimp [g]; rw [hardySliceLeft_apply_of_mem (f j) hz₁ hw])
      rw [heq_w]
      exact (burbea_polydisc_le_norm hm g).trans_eq
        (Finset.prod_congr rfl fun j _ ↦ (hardySliceMean_eq_norm_rpow (f j) hz₁).symm)
    have hfub : ∫ x : Fin (d + 1) → ℂ, (∏ j : Fin m, ‖f j x‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin (d + 1) ↦ (m : ℝ) - 2) =
        ∫ z₁ : ℂ, ψ z₁ ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
      integral_polydiscBergmanMeasure_succ_left hq_succ hF_int
    have hint1 : ∫ z₁ : ℂ, ψ z₁ ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
        ∫ z₁ : ℂ, (∏ j : Fin m, u j z₁) ∂normWeightedDiskMeasure ((m : ℝ) - 2) :=
      integral_mono_ae hψ_int hu_prod_int
        ((ae_mem_ball_normWeightedDiskMeasure _).mono hψ_le_u)
    have hint2 : ∫ z₁ : ℂ, (∏ j : Fin m, u j z₁)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤ ∏ j : Fin m, ‖f j‖ ^ p j := by
      have h := burbea_privalov_disc_le hm (p := fun _ : Fin m ↦ (1 : ℝ))
        (fun _ ↦ zero_lt_one) (u := u) (fun j ↦ (hu_priv j).2.1)
      simpa only [Real.rpow_one, (hu_priv _).2.2] using h
    have hu_eq : ∫ z₁ : ℂ, (∏ j : Fin m, u j z₁ ^ (1 : ℝ))
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) =
        ∏ j : Fin m, ∫ θ : AddCircle (1 : ℝ),
          privalovBoundaryValue (u j) θ ^ (1 : ℝ) ∂unitCircleMeasure := by
      simp only [Real.rpow_one, (hu_priv _).2.2]
      linarith [hfub]
    have hu_not_zero : ¬ ∃ j : Fin m, ∀ z₁ ∈ ball (0 : ℂ) 1, u j z₁ = 0 := by
      rintro ⟨j, hj⟩
      have hpb0 : ∀ θ, privalovBoundaryValue (u j) θ = 0 :=
        privalovBoundaryValue_eq_zero_of_eq_zero hj
      have hn0 : ‖f j‖ ^ p j = 0 := by
        rw [← (hu_priv j).2.2]
        exact integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ by
          simp only [Pi.zero_apply, hpb0 θ])
      have hpos : 0 < ‖f j‖ ^ p j :=
        Real.rpow_pos_of_pos
          ((PolydiscHardy.norm_nonneg (f j)).lt_of_ne'
            (PolydiscHardy.norm_eq_zero.not.mpr (hfnz j)))
          (p j)
      exact hpos.ne' hn0
    obtain ⟨ζ₀, hζ₀, lam, hlam, hu_form⟩ :=
      ((burbea_privalov_disc_eq_iff hm (p := fun _ : Fin m ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (fun j ↦ (hu_priv j).2.1) (fun j ↦ (hu_priv j).1)).mp hu_eq).resolve_left hu_not_zero
    have hdiff0 : ∫ z₁ : ℂ, ((∏ j : Fin m, u j z₁) - ψ z₁)
        ∂normWeightedDiskMeasure ((m : ℝ) - 2) = 0 := by
      rw [integral_sub hu_prod_int hψ_int]; linarith [hfub]
    have hψ_eq_u : ∀ z₁ ∈ ball (0 : ℂ) 1, ψ z₁ = ∏ j : Fin m, u j z₁ := fun z₁ hz₁ ↦ by
      have h0 := eq_zero_on_ball_of_integral_normWeightedDiskMeasure_eq_zero hq_one
        ((continuousOn_finset_prod Finset.univ fun j _ ↦ (hu_priv j).1).sub hψ_cont)
        (fun w hw ↦ sub_nonneg.mpr (hψ_le_u w hw))
        (hu_prod_int.sub hψ_int) hdiff0 z₁ hz₁
      simp only [Pi.sub_apply] at h0
      linarith
    have hz0 : z 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hztail : Fin.tail z ∈ unitPolydisc d :=
      mem_unitPolydisc_iff.mpr fun i ↦ mem_unitPolydisc_iff.mp hz i.succ
    let g : (j : Fin m) → PolydiscHardy (p j) d := fun j ↦ hardySliceLeft (f j) hz0
    have hgnz : ∀ j : Fin m, g j ≠ 0 := fun j hj0 ↦ by
      have hnorm0 : ‖g j‖ ^ p j = 0 := by simp [hj0, Real.zero_rpow (hp j).ne']
      rw [← hardySliceMean_eq_norm_rpow (f j) hz0] at hnorm0
      have hpos : 0 < u j (z 0) := by
        rw [hu_form j (z 0) hz0]
        exact mul_pos (hlam j) (Real.rpow_pos_of_pos (norm_pos_iff.mpr
          (polydiscSzegoKernel_ne_zero_of_mem
            (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hz0)
            (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hζ₀))) _)
      exact hpos.ne' hnorm0
    have hg_eq : ∫ w : Fin d → ℂ, (∏ j : Fin m, ‖g j w‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2) =
        ∏ j : Fin m, ‖g j‖ ^ p j := by
      have hlhs : (∫ w : Fin d → ℂ, (∏ j : Fin m, ‖g j w‖ ^ p j)
            ∂polydiscBergmanMeasure (fun _ : Fin d ↦ (m : ℝ) - 2)) = ψ (z 0) :=
        integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq_tail).mono fun w hw ↦
          Finset.prod_congr rfl fun j _ ↦ by
            dsimp [g]; rw [hardySliceLeft_apply_of_mem (f j) hz0 hw])
      rw [hlhs, hψ_eq_u (z 0) hz0]
      exact Finset.prod_congr rfl fun j _ ↦ hardySliceMean_eq_norm_rpow (f j) hz0
    have hnz_tail := zero_free_of_burbea_polydisc_eq_norm d hm g hgnz hg_eq j₀ (Fin.tail z) hztail
    rwa [hardySliceLeft_apply_of_mem (f j₀) hz0 hztail, Fin.cons_self_tail] at hnz_tail

/-- **Theorem 1.3 (Complete Equality Characterization in Hardy-Norm Form,
`main.tex:535-538`)**: equality holds in `burbea_polydisc_le_norm` if and only if either some
`f j = 0` or there exist `ζ ∈ unitPolydisc n` and constants `C j ≠ 0` such that
`f j = C j • polydiscSzegoPowerVec (p j) n hζ` for all `j`. -/
theorem burbea_polydisc_eq_norm_iff {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [inst : ∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m, ‖f j‖ ^ p j) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoPowerVec (p j) n hζ := by
  have hp : ∀ j : Fin m, 0 < p j := fun j ↦ (inst j).out
  have hq : ∀ k : Fin n, -1 < ((m : ℝ) - 2) := fun _ ↦ by
    linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  constructor
  · intro heq
    by_cases hzero : ∃ j : Fin m, f j = 0
    · exact Or.inl hzero
    · refine Or.inr ?_
      push Not at hzero
      have hzf := zero_free_of_burbea_polydisc_eq_norm n hm f hzero heq
      choose g L hL_diff hbranch hg_norm
        using fun j ↦ exists_polydiscHardyTwo_power_branch (f j) (hzf j)
      have hg_eq : ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖g j z‖ ^ 2)
          ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
          ∏ j : Fin m, ‖g j‖ ^ 2 := by
        have hlhs : (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖g j z‖ ^ 2)
              ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
            ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
              ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) :=
          integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦
            Finset.prod_congr rfl fun j _ ↦ (hbranch j z hz).2.2)
        have hrhs : (∏ j : Fin m, ‖g j‖ ^ 2) = ∏ j : Fin m, ‖f j‖ ^ p j :=
          Finset.prod_congr rfl fun j _ ↦ hg_norm j
        rw [hlhs, hrhs, heq]
      have hg_not_zero : ¬ ∃ j : Fin m, g j = 0 := by
        rintro ⟨j, hj⟩
        have h0 : ‖f j‖ ^ p j = 0 := by rw [← hg_norm j, hj]; simp
        exact (Real.rpow_pos_of_pos
          ((PolydiscHardy.norm_nonneg (f j)).lt_of_ne'
            (PolydiscHardy.norm_eq_zero.not.mpr (hzero j)))
          (p j)).ne' h0
      obtain ⟨ζ, hζ, C', hC', hgC'⟩ :=
        ((burbea_polydisc_two_eq_norm_iff hm g).mp hg_eq).resolve_left hg_not_zero
      choose C hC_ne hfC using fun j ↦ eq_smul_polydiscSzegoPowerVec_of_power_branch
        (hL_diff j) (fun z hz ↦ (hbranch j z hz).1) (fun z hz ↦ (hbranch j z hz).2.1)
        hζ (hC' j) (hgC' j)
      exact ⟨ζ, hζ, C, hC_ne, hfC⟩
  · rintro (⟨j₀, hj₀⟩ | ⟨ζ, hζ, C, hC, hfC⟩)
    · have hlhs : ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
          ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun z ↦
          Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by simp [hj₀, Real.zero_rpow (hp j₀).ne']))
      have hrhs : (∏ j : Fin m, ‖f j‖ ^ p j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (by simp [hj₀, Real.zero_rpow (hp j₀).ne'])
      rw [hlhs, hrhs]
    · let g : Fin m → PolydiscHardy 2 n := fun j ↦
        ((‖C j‖ ^ (p j / 2) : ℝ) : ℂ) • polydiscSzegoKernelVec n hζ
      have hfg_pt : ∀ z ∈ unitPolydisc n, ∀ j : Fin m,
          ‖f j z‖ ^ p j = ‖g j z‖ ^ 2 := fun z hz j ↦ by
        dsimp only [g]
        rw [hfC j, PolydiscHardy.smul_apply, PolydiscHardy.smul_apply,
          polydiscSzegoPowerVec_apply_of_mem (p j) n hζ hz,
          polydiscSzegoKernelVec_apply_of_mem n hζ hz,
          norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_pow,
          ← Real.rpow_natCast (‖C j‖ ^ (p j / 2)) 2,
          ← Real.rpow_mul (norm_nonneg _),
          show (p j / 2) * ((2 : ℕ) : ℝ) = p j by push_cast; ring,
          norm_polydiscSzegoPower_rpow (hp j) n z ζ]
      have hfg_norm : ∀ j : Fin m, ‖f j‖ ^ p j = ‖g j‖ ^ 2 := fun j ↦ by
        dsimp only [g]
        rw [hfC j, PolydiscHardy.norm_smul, PolydiscHardy.norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          Real.mul_rpow (norm_nonneg _) (PolydiscHardy.norm_nonneg _), mul_pow,
          ← Real.rpow_natCast (‖C j‖ ^ (p j / 2)) 2,
          ← Real.rpow_mul (norm_nonneg _),
          show (p j / 2) * ((2 : ℕ) : ℝ) = p j by push_cast; ring,
          norm_rpow_polydiscSzegoPowerVec (p j) n hζ,
          norm_sq_polydiscSzegoKernelVec hζ]
      have hlhs : (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
            ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
          ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖g j z‖ ^ 2)
            ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) :=
        integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦
          Finset.prod_congr rfl fun j _ ↦ hfg_pt z hz j)
      have hrhs : (∏ j : Fin m, ‖f j‖ ^ p j) = ∏ j : Fin m, ‖g j‖ ^ 2 :=
        Finset.prod_congr rfl fun j _ ↦ hfg_norm j
      rw [hlhs, hrhs, burbea_polydisc_two_eq_norm_iff hm g]
      exact Or.inr ⟨ζ, hζ, fun j ↦ ((‖C j‖ ^ (p j / 2) : ℝ) : ℂ),
        fun j ↦ Complex.ofReal_ne_zero.mpr
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hC j)) _).ne',
        fun _ ↦ rfl⟩

/-- **Theorem 1.3 (Boundary-Integral Equality Characterization,
`main.tex:530-538`)**. -/
theorem burbea_polydisc_eq_iff {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure n) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (C : Fin m → ℂ),
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, f j = C j • polydiscSzegoPowerVec (p j) n hζ := by
  simp_rw [integral_norm_radialBoundaryValue_rpow_eq_norm_rpow]
  exact burbea_polydisc_eq_norm_iff hm f

/-- Pointwise-on-`unitPolydisc n` formulation of Theorem 1.3's equality characterization. -/
theorem burbea_polydisc_eq_iff_pointwise {n m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    [∀ j, Fact (0 < p j)] (f : (j : Fin m) → PolydiscHardy (p j) n) :
    (∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p j)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      ∏ j : Fin m,
        ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue (f j) θ‖ ^ p j
          ∂polydiscTorusMeasure n) ↔
      (∃ j : Fin m, f j = 0) ∨
        ∃ ζ ∈ unitPolydisc n, ∃ C : Fin m → ℂ,
          (∀ j : Fin m, C j ≠ 0) ∧
            ∀ j : Fin m, ∀ z ∈ unitPolydisc n,
              f j z = C j * polydiscSzegoPower (p j) n z ζ := by
  rw [burbea_polydisc_eq_iff hm f]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j z hz ↦ ?_⟩
    rw [hfC j, PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) n hζ hz]
  · rintro ⟨ζ, hζ, C, hC, hfC⟩
    refine ⟨ζ, hζ, C, hC, fun j ↦ PolydiscHardy.ext fun z hz ↦ ?_⟩
    rw [hfC j z hz, PolydiscHardy.smul_apply, polydiscSzegoPowerVec_apply_of_mem (p j) n hζ hz]

end Theorem13Equality

/-! ### Section 3: Corollary 1.4 (`main.tex:547-550`) and Corollary 1.5 (`main.tex:552-566`) -/

section Corollaries14And15

private lemma bergman_weight_gt_neg_one {n m : ℕ} (hm : 2 ≤ m) :
    ∀ _ : Fin n, -1 < ((m : ℝ) - 2) :=
  fun _ ↦ by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (r : ℝ) :
    (∏ i ∈ s, a i) ^ r = ∏ i ∈ s, a i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (ha i (Finset.mem_insert_self i t))
        (Finset.prod_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

private lemma memLp_of_integrable_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℂ} {r : ℝ} (hr : 0 < r) (haesm : AEStronglyMeasurable F μ)
    (hint : Integrable (fun z ↦ ‖F z‖ ^ r) μ) :
    MemLp F (ENNReal.ofReal r) μ := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top haesm,
    eLpNorm', ENNReal.toReal_ofReal hr.le]
  have hlint : ∫⁻ z, ‖F z‖ₑ ^ r ∂μ = ENNReal.ofReal (∫ z, ‖F z‖ ^ r ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)]
    exact lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  rw [hlint]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_lt_top.ne

/-- The `m`-multilinear product operator
$\beta(f_1, \dots, f_m) = \prod_{j=1}^m f_j : \prod_{j=1}^m H^p(\mathbf{U}^n) \to
  A^p_{\mathbf{m-2}}(\mathbf{U}^n)$ for all `0 < p` and `2 ≤ m` (`main.tex:547-550`). -/
def betaMultilinearMap (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ PolydiscHardy p n)
      (PolydiscWeightedBergman p (fun _ : Fin n ↦ (m : ℝ) - 2)) where
  toFun f :=
    have hp : 0 < p := Fact.out
    PolydiscWeightedBergman.mkOfDifferentiableOn p (fun _ : Fin n ↦ (m : ℝ) - 2)
      (bergman_weight_gt_neg_one hm)
      (fun z ↦ ∏ j : Fin m, f j z)
      (by
        have hprod : ∀ s : Finset (Fin m),
            DifferentiableOn ℂ (fun z ↦ ∏ j ∈ s, f j z) (unitPolydisc n) := fun s ↦ by
          induction s using Finset.induction with
          | empty => simp [differentiableOn_const]
          | insert a t ha ih =>
              have heq : (fun z ↦ ∏ j ∈ insert a t, f j z) =
                  fun z ↦ f a z * ∏ j ∈ t, f j z := funext fun _ ↦ Finset.prod_insert ha
              rw [heq]; exact (f a).differentiableOn.mul ih
        exact hprod Finset.univ)
      (by
        have h_int := integrable_prod_norm_rpow_burbea_polydisc hm (p := fun _ : Fin m ↦ p) f
        have haesm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ∏ j : Fin m, f j z)
            (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) :=
          (Finset.measurable_prod Finset.univ fun j _ ↦
            measurable_of_continuousOn_open_zero_mt (isOpen_unitPolydisc n)
              (f j).continuousOn fun _ hz ↦ (f j).eq_zero_of_notMem hz).aestronglyMeasurable
        exact memLp_of_integrable_norm_rpow hp haesm (h_int.congr (Eventually.of_forall fun z ↦ by
          dsimp only; rw [norm_prod, finset_prod_rpow_of_nonneg _ _ (fun _ _ ↦ norm_nonneg _) p])))
  map_update_add' := by
    intro dec f i x y
    apply PolydiscWeightedBergman.ext; intro z hz
    simp only [PolydiscWeightedBergman.add_apply,
      PolydiscWeightedBergman.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz]
    have hsplit : ∀ g : Fin m → PolydiscHardy p n,
        (∏ j : Fin m, g j z) = g i z * ∏ j ∈ Finset.univ.erase i, g j z :=
      fun g ↦ (Finset.mul_prod_erase Finset.univ (fun j ↦ g j z) (Finset.mem_univ i)).symm
    rw [hsplit, hsplit (Function.update f i x), hsplit (Function.update f i y)]
    have hrest : ∀ v : PolydiscHardy p n,
        (∏ j ∈ Finset.univ.erase i, Function.update f i v j z) =
          ∏ j ∈ Finset.univ.erase i, f j z :=
      fun v ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, hrest, hrest, Function.update_self, Function.update_self,
      Function.update_self, PolydiscHardy.add_apply, add_mul]
  map_update_smul' := by
    intro dec f i c x
    apply PolydiscWeightedBergman.ext; intro z hz
    simp only [PolydiscWeightedBergman.smul_apply,
      PolydiscWeightedBergman.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ _ hz]
    have hsplit : ∀ g : Fin m → PolydiscHardy p n,
        (∏ j : Fin m, g j z) = g i z * ∏ j ∈ Finset.univ.erase i, g j z :=
      fun g ↦ (Finset.mul_prod_erase Finset.univ (fun j ↦ g j z) (Finset.mem_univ i)).symm
    rw [hsplit, hsplit (Function.update f i x)]
    have hrest : ∀ v : PolydiscHardy p n,
        (∏ j ∈ Finset.univ.erase i, Function.update f i v j z) =
          ∏ j ∈ Finset.univ.erase i, f j z :=
      fun v ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, hrest, Function.update_self, Function.update_self,
      PolydiscHardy.smul_apply, RingHom.id_apply, mul_assoc]

theorem betaMultilinearMap_apply_of_mem (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy p n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    betaMultilinearMap p hm f z = ∏ j : Fin m, f j z := by
  dsimp [betaMultilinearMap]
  exact PolydiscWeightedBergman.mkOfDifferentiableOn_apply_of_mem p
    (fun _ : Fin n ↦ (m : ℝ) - 2) _ _ _ _ hz

theorem norm_betaMultilinearMap_le (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → PolydiscHardy p n) :
    ‖betaMultilinearMap p hm f‖ ≤ ∏ j : Fin m, ‖f j‖ := by
  have hp : 0 < p := Fact.out
  have hq := bergman_weight_gt_neg_one (n := n) hm
  refine (Real.rpow_le_rpow_iff (PolydiscWeightedBergman.norm_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ PolydiscHardy.norm_nonneg (f j)) hp).mp ?_
  rw [PolydiscWeightedBergman.norm_rpow_eq_integral hp,
    finset_prod_rpow_of_nonneg _ _ (fun j _ ↦ PolydiscHardy.norm_nonneg (f j)) p]
  have heq : (∫ z : Fin n → ℂ, ‖betaMultilinearMap p hm f z‖ ^ p
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
      ∫ z : Fin n → ℂ, (∏ j : Fin m, ‖f j z‖ ^ p)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) :=
    integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
      dsimp only
      rw [betaMultilinearMap_apply_of_mem p hm f hz, norm_prod,
        finset_prod_rpow_of_nonneg _ _ (fun _ _ ↦ norm_nonneg _) p])
  rw [heq]
  exact burbea_polydisc_le_norm hm (p := fun _ : Fin m ↦ p) f

/-- **Corollary 1.4 (`main.tex:547-550`)**: continuous `m`-multilinear multiplication operator
$\beta : \prod_{j=1}^m H^p(\mathbf{U}^n) \to A^p_{\mathbf{m-2}}(\mathbf{U}^n)$ for `1 ≤ p` and
`2 ≤ m`. -/
def betaContinuousMultilinearMap (p : ℝ) [Fact (0 < p)] [Fact (1 ≤ p)] {n m : ℕ} (hm : 2 ≤ m)
    [Fact (∀ _ : Fin n, -1 < ((m : ℝ) - 2))] :
    ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ PolydiscHardy p n)
      (PolydiscWeightedBergman p (fun _ : Fin n ↦ (m : ℝ) - 2)) :=
  (betaMultilinearMap p hm).mkContinuous 1 fun f ↦ by
    simpa using norm_betaMultilinearMap_le p hm f

/-- **Corollary 1.4 (`main.tex:547-550`, Sharp Operator Norm `= 1`)**: for `1 ≤ p` and `2 ≤ m`,
`‖betaContinuousMultilinearMap p hm‖ = 1`. -/
theorem norm_betaContinuousMultilinearMap_eq_one (p : ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    {n m : ℕ} (hm : 2 ≤ m) [Fact (∀ _ : Fin n, -1 < ((m : ℝ) - 2))] :
    ‖betaContinuousMultilinearMap p (n := n) hm‖ = 1 := by
  have hp : 0 < p := Fact.out
  have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := Fact.out
  refine le_antisymm (MultilinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e₀ : Fin m → PolydiscHardy p n := fun _ ↦ PolydiscHardy.monomial p n 0
  have hle := ContinuousMultilinearMap.le_opNorm (betaContinuousMultilinearMap p hm) e₀
  have hprod1 : (∏ _ : Fin m, ‖PolydiscHardy.monomial p n 0‖) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ PolydiscHardy.norm_monomial p n 0
  have heval_eq : betaContinuousMultilinearMap p hm e₀ =
      PolydiscWeightedBergman.monomial p (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0 := by
    apply PolydiscWeightedBergman.ext; intro z hz
    dsimp [betaContinuousMultilinearMap]
    rw [betaMultilinearMap_apply_of_mem p hm e₀ hz,
      PolydiscWeightedBergman.monomial_apply_of_mem _ _ _ _ hz]
    simp [e₀, PolydiscHardy.monomial_apply_of_mem _ hz]
  have hnorm_b : ‖betaContinuousMultilinearMap p hm e₀‖ = 1 := by
    rw [heval_eq]
    have hpow := PolydiscWeightedBergman.norm_monomial_rpow hp
      (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0
    simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_mul, zero_div, zero_add] at hpow
    have hprod_g : (∏ k : Fin n,
        Real.Gamma 1 * Real.Gamma (((m : ℝ) - 2) + 2) / Real.Gamma (((m : ℝ) - 2) + 2)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [Real.Gamma_one, one_mul, div_self (Real.Gamma_pos_of_pos (by linarith [hq k])).ne']
    rw [hprod_g] at hpow
    nth_rw 1 [← Real.rpow_one
      ‖PolydiscWeightedBergman.monomial p (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0‖,
      ← mul_inv_cancel₀ hp.ne']
    rw [Real.rpow_mul (PolydiscWeightedBergman.norm_nonneg _), hpow, Real.one_rpow]
  dsimp [e₀] at hle
  rw [hnorm_b, hprod1, mul_one] at hle
  exact hle

/-- **Corollary 1.5 (`main.tex:552-553`, Hardy-Norm Form)**: for `f : PolydiscHardy p n` and
`2 ≤ m`, `∫ z, ‖f z‖ ^ ((m : ℝ) * p) ∂polydiscBergmanMeasure (fun _ ↦ m - 2) ≤ (‖f‖ ^ p) ^ m`. -/
theorem burbea_polydisc_single_le_norm {n m : ℕ} (hm : 2 ≤ m) {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p n) :
    ∫ z : Fin n → ℂ, ‖f z‖ ^ ((m : ℝ) * p)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤ (‖f‖ ^ p) ^ m := by
  have h := burbea_polydisc_le_norm hm (p := fun _ : Fin m ↦ p) (fun _ ↦ f)
  have hlhs : (fun z : Fin n → ℂ ↦ ∏ _ : Fin m, ‖f z‖ ^ p) =
      fun z ↦ ‖f z‖ ^ ((m : ℝ) * p) := funext fun z ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (‖f z‖ ^ p) m, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  have hrhs : (∏ _ : Fin m, ‖f‖ ^ p) = (‖f‖ ^ p) ^ m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rwa [hlhs, hrhs] at h

/-- **Corollary 1.5 (`main.tex:552-553`, Boundary-Integral Form)**:
`∫_{\mathbf{U}^n} |f|^{mp} dμ_{\mathbf{m-2}} ≤ (∫_{\mathbf{T}^n} |f|^p dm_n)^m`. -/
theorem burbea_polydisc_single_le {n m : ℕ} (hm : 2 ≤ m) {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p n) :
    ∫ z : Fin n → ℂ, ‖f z‖ ^ ((m : ℝ) * p)
      ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) ≤
      (∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue f θ‖ ^ p
        ∂polydiscTorusMeasure n) ^ m := by
  rw [integral_norm_radialBoundaryValue_rpow_eq_norm_rpow]
  exact burbea_polydisc_single_le_norm hm f

/-- **Corollary 1.5 (`main.tex:554-556`, Complete Equality Characterization)**: equality holds in
`burbea_polydisc_single_le` if and only if `f = lam • polydiscSzegoPowerVec p n hζ` for some
`ζ ∈ unitPolydisc n` and scalar `lam : ℂ` (including `lam = 0`). -/
theorem burbea_polydisc_single_eq_iff {n m : ℕ} (hm : 2 ≤ m) {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p n) :
    (∫ z : Fin n → ℂ, ‖f z‖ ^ ((m : ℝ) * p)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) =
      (∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue f θ‖ ^ p
        ∂polydiscTorusMeasure n) ^ m) ↔
      ∃ (ζ : Fin n → ℂ) (hζ : ζ ∈ unitPolydisc n) (lam : ℂ),
        f = lam • polydiscSzegoPowerVec p n hζ := by
  have hlhs : (fun z : Fin n → ℂ ↦ ‖f z‖ ^ ((m : ℝ) * p)) =
      fun z ↦ ∏ _ : Fin m, ‖f z‖ ^ p := funext fun z ↦ by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (‖f z‖ ^ p) m, ← Real.rpow_mul (norm_nonneg _), mul_comm]
  have hrhs : (∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue f θ‖ ^ p
        ∂polydiscTorusMeasure n) ^ m =
      ∏ _ : Fin m, ∫ θ : Fin n → AddCircle (1 : ℝ), ‖radialBoundaryValue f θ‖ ^ p
        ∂polydiscTorusMeasure n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hlhs, hrhs, burbea_polydisc_eq_iff hm (p := fun _ : Fin m ↦ p) (fun _ ↦ f)]
  have j₀ : Fin m := ⟨0, by omega⟩
  constructor
  · rintro (⟨_, hf0⟩ | ⟨ζ, hζ, C, _, hfC⟩)
    · exact ⟨0, zero_mem_unitPolydisc n, 0, by simp [hf0]⟩
    · exact ⟨ζ, hζ, C j₀, hfC j₀⟩
  · rintro ⟨ζ, hζ, lam, hflam⟩
    rcases eq_or_ne lam 0 with rfl | hne
    · exact Or.inl ⟨j₀, by simp [hflam]⟩
    · exact Or.inr ⟨ζ, hζ, fun _ ↦ lam, fun _ ↦ hne, fun _ ↦ hflam⟩

/-- Linear inclusion $I_{p, m} : H^p(\mathbf{U}^n) \to A^{mp}_{\mathbf{m-2}}(\mathbf{U}^n)$
(`main.tex:558-562`) for all `0 < p` and `2 ≤ m`. -/
def hardyToWeightedBergmanMult (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m) :
    PolydiscHardy p n →ₗ[ℂ]
      PolydiscWeightedBergman ((m : ℝ) * p) (fun _ : Fin n ↦ (m : ℝ) - 2) where
  toFun f :=
    have hp : 0 < p := Fact.out
    have hmp_pos : 0 < (m : ℝ) * p := mul_pos (by exact_mod_cast (by omega : 0 < m)) hp
    PolydiscWeightedBergman.mkOfDifferentiableOn ((m : ℝ) * p)
      (fun _ : Fin n ↦ (m : ℝ) - 2) (bergman_weight_gt_neg_one hm) f f.differentiableOn
      (by
        have haesm : AEStronglyMeasurable f
            (polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) :=
          (measurable_of_continuousOn_open_zero_mt (isOpen_unitPolydisc n) f.continuousOn
            fun _ hz ↦ f.eq_zero_of_notMem hz).aestronglyMeasurable
        have h_int := integrable_prod_norm_rpow_burbea_polydisc hm
          (p := fun _ : Fin m ↦ p) (fun _ ↦ f)
        exact memLp_of_integrable_norm_rpow hmp_pos haesm (h_int.congr
          (Eventually.of_forall fun z ↦ by
            dsimp only
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.rpow_natCast (‖f z‖ ^ p) m, ← Real.rpow_mul (norm_nonneg _), mul_comm])))
  map_add' f g := by ext z hz; simp [hz]
  map_smul' c f := by ext z hz; simp [hz]

theorem hardyToWeightedBergmanMult_apply_of_mem (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m)
    (f : PolydiscHardy p n) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    hardyToWeightedBergmanMult p hm f z = f z := by
  dsimp [hardyToWeightedBergmanMult]
  exact PolydiscWeightedBergman.mkOfDifferentiableOn_apply_of_mem ((m : ℝ) * p)
    (fun _ : Fin n ↦ (m : ℝ) - 2) _ _ _ _ hz

/-- **Corollary 1.5 (`main.tex:558-560`, Norm Inequality)**:
`‖hardyToWeightedBergmanMult p hm f‖ ≤ ‖f‖` (`\|f\|_{A^{mp}_{\mathbf{m-2}}} ≤ \|f\|_{H^p}`). -/
theorem norm_hardyToWeightedBergmanMult_le (p : ℝ) [Fact (0 < p)] {n m : ℕ} (hm : 2 ≤ m)
    (f : PolydiscHardy p n) :
    ‖hardyToWeightedBergmanMult p hm f‖ ≤ ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmp_pos : 0 < (m : ℝ) * p := mul_pos hm_pos hp
  have hq := bergman_weight_gt_neg_one (n := n) hm
  refine (Real.rpow_le_rpow_iff (PolydiscWeightedBergman.norm_nonneg _)
    (PolydiscHardy.norm_nonneg f) hmp_pos).mp ?_
  rw [PolydiscWeightedBergman.norm_rpow_eq_integral hmp_pos]
  have heq : (∫ z : Fin n → ℂ, ‖hardyToWeightedBergmanMult p hm f z‖ ^ ((m : ℝ) * p)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2)) =
      ∫ z : Fin n → ℂ, ‖f z‖ ^ ((m : ℝ) * p)
        ∂polydiscBergmanMeasure (fun _ : Fin n ↦ (m : ℝ) - 2) :=
    integral_congr_ae ((ae_mem_unitPolydisc_polydiscBergmanMeasure hq).mono fun z hz ↦ by
      dsimp only; rw [hardyToWeightedBergmanMult_apply_of_mem p hm f hz])
  rw [heq]
  refine (burbea_polydisc_single_le_norm hm f).trans_eq ?_
  rw [← Real.rpow_natCast (‖f‖ ^ p) m, ← Real.rpow_mul (PolydiscHardy.norm_nonneg f), mul_comm]

/-- **Corollary 1.5 (`main.tex:563-565`, Continuous Linear Inclusion $I_{p, m}$)** for `1 ≤ p` and
`2 ≤ m`. -/
def hardyToWeightedBergmanMultCLM (p : ℝ) [Fact (0 < p)] [Fact (1 ≤ p)] {n m : ℕ} (hm : 2 ≤ m)
    [Fact (0 < (m : ℝ) * p)] [Fact (1 ≤ (m : ℝ) * p)]
    [Fact (∀ _ : Fin n, -1 < ((m : ℝ) - 2))] :
    PolydiscHardy p n →L[ℂ]
      PolydiscWeightedBergman ((m : ℝ) * p) (fun _ : Fin n ↦ (m : ℝ) - 2) :=
  LinearMap.mkContinuous (hardyToWeightedBergmanMult p hm) 1 fun f ↦ by
    simpa using norm_hardyToWeightedBergmanMult_le p hm f

/-- **Corollary 1.5 (`main.tex:563-565`, Sharp Inclusion Norm `= 1`)**: for `1 ≤ p` and `2 ≤ m`,
`‖hardyToWeightedBergmanMultCLM p hm‖ = 1`. -/
theorem norm_hardyToWeightedBergmanMultCLM_eq_one (p : ℝ) [Fact (0 < p)] [Fact (1 ≤ p)]
    {n m : ℕ} (hm : 2 ≤ m) [Fact (0 < (m : ℝ) * p)] [Fact (1 ≤ (m : ℝ) * p)]
    [Fact (∀ _ : Fin n, -1 < ((m : ℝ) - 2))] :
    ‖hardyToWeightedBergmanMultCLM p (n := n) hm‖ = 1 := by
  have hmp_pos : 0 < (m : ℝ) * p := Fact.out
  have hq : ∀ _ : Fin n, -1 < ((m : ℝ) - 2) := Fact.out
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 := ContinuousLinearMap.le_opNorm (hardyToWeightedBergmanMultCLM p (n := n) hm)
    (PolydiscHardy.monomial p n 0)
  have heq : hardyToWeightedBergmanMultCLM p (n := n) hm (PolydiscHardy.monomial p n 0) =
      PolydiscWeightedBergman.monomial ((m : ℝ) * p)
        (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0 := by
    apply PolydiscWeightedBergman.ext; intro z hz
    dsimp [hardyToWeightedBergmanMultCLM]
    rw [hardyToWeightedBergmanMult_apply_of_mem p hm _ hz,
      PolydiscHardy.monomial_apply_of_mem _ hz,
      PolydiscWeightedBergman.monomial_apply_of_mem _ _ _ _ hz]
  have hnorm_m :
      ‖hardyToWeightedBergmanMultCLM p (n := n) hm (PolydiscHardy.monomial p n 0)‖ = 1 := by
    rw [heq]
    have hpow := PolydiscWeightedBergman.norm_monomial_rpow hmp_pos
      (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0
    simp only [Pi.zero_apply, CharP.cast_eq_zero, zero_mul, zero_div, zero_add] at hpow
    have hprod_g : (∏ k : Fin n,
        Real.Gamma 1 * Real.Gamma (((m : ℝ) - 2) + 2) / Real.Gamma (((m : ℝ) - 2) + 2)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by
        rw [Real.Gamma_one, one_mul, div_self (Real.Gamma_pos_of_pos (by linarith [hq k])).ne']
    rw [hprod_g] at hpow
    nth_rw 1 [← Real.rpow_one
      ‖PolydiscWeightedBergman.monomial ((m : ℝ) * p) (fun _ : Fin n ↦ (m : ℝ) - 2) hq 0‖,
      ← mul_inv_cancel₀ hmp_pos.ne']
    rw [Real.rpow_mul (PolydiscWeightedBergman.norm_nonneg _), hpow, Real.one_rpow]
  rw [hnorm_m, PolydiscHardy.norm_monomial, mul_one] at h1
  exact h1

/-- **Strebel–Forelli–Rudin–Jacobs Inequality (Eq. (1.5), `main.tex:466-470`)**: the
`n = 1, m = 2` specialization on `Complex.diskAreaMeasure`. -/
theorem strebel_disc_le {p : ℝ} [Fact (0 < p)] (f : PolydiscHardy p 1) :
    ∫ w : ℂ, ‖f (fun _ ↦ w)‖ ^ (2 * p) ∂Complex.diskAreaMeasure ≤
      (∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue f (fun _ ↦ θ)‖ ^ p
        ∂unitCircleMeasure) ^ 2 := by
  have h := burbea_polydisc_single_le (n := 1) (m := 2) le_rfl f
  push_cast at h
  rwa [integral_polydiscBergmanMeasure_one (by norm_num : (-1 : ℝ) < (2 : ℝ) - 2),
    show ((2 : ℝ) - 2) = 0 by norm_num, normWeightedDiskMeasure_zero,
    integral_polydiscTorusMeasure_one] at h

/-- **Burbea's One-Dimensional Inequality (Eq. (1.6), `main.tex:472-475`)**: the `n = 1, m ≥ 2`
specialization on `normWeightedDiskMeasure ((m : ℝ) - 2)`. -/
theorem burbea_single_disc_le {m : ℕ} (hm : 2 ≤ m) {p : ℝ} [Fact (0 < p)]
    (f : PolydiscHardy p 1) :
    ∫ w : ℂ, ‖f (fun _ ↦ w)‖ ^ ((m : ℝ) * p)
      ∂normWeightedDiskMeasure ((m : ℝ) - 2) ≤
      (∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue f (fun _ ↦ θ)‖ ^ p
        ∂unitCircleMeasure) ^ m := by
  have h := burbea_polydisc_single_le (n := 1) (m := m) hm f
  have hq : -1 < (m : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  rwa [integral_polydiscBergmanMeasure_one hq, integral_polydiscTorusMeasure_one] at h

end Corollaries14And15

/-! ### Section 4: Non-Vacuity Witness Checks -/

section NonVacuityChecks

/-- Non-vacuity witness for Theorem 1.3 at `n = 2, m = 2, p = (1, 3)`: the Szegő power tuple
achieves sharp equality with strictly positive finite integrals on both sides. -/
theorem main_theorem_1_3_nonvacuous :
    ∃ (f₁ : PolydiscHardy 1 2) (f₂ : PolydiscHardy 3 2),
      0 < ∫ z : Fin 2 → ℂ, (‖f₁ z‖ ^ (1 : ℝ) * ‖f₂ z‖ ^ (3 : ℝ))
        ∂polydiscBergmanMeasure (fun _ : Fin 2 ↦ (2 : ℝ) - 2) ∧
      (∫ z : Fin 2 → ℂ, (‖f₁ z‖ ^ (1 : ℝ) * ‖f₂ z‖ ^ (3 : ℝ))
        ∂polydiscBergmanMeasure (fun _ : Fin 2 ↦ (2 : ℝ) - 2)) =
        (∫ θ : Fin 2 → AddCircle (1 : ℝ), ‖radialBoundaryValue f₁ θ‖ ^ (1 : ℝ)
          ∂polydiscTorusMeasure 2) *
        (∫ θ : Fin 2 → AddCircle (1 : ℝ), ‖radialBoundaryValue f₂ θ‖ ^ (3 : ℝ)
          ∂polydiscTorusMeasure 2) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let p : Fin 2 → ℝ := Fin.cases 1 (fun _ ↦ 3)
  have : ∀ j : Fin 2, Fact (0 < p j) := Fin.cases ⟨zero_lt_one⟩ (fun _ ↦ ⟨by dsimp [p]; norm_num⟩)
  have hζ : (0 : Fin 2 → ℂ) ∈ unitPolydisc 2 := zero_mem_unitPolydisc 2
  let f₁ : PolydiscHardy 1 2 := polydiscSzegoPowerVec 1 2 hζ
  let f₂ : PolydiscHardy 3 2 := polydiscSzegoPowerVec 3 2 hζ
  let f : (j : Fin 2) → PolydiscHardy (p j) 2 := Fin.cases f₁ (fun _ ↦ f₂)
  have hf_eq : ∀ j : Fin 2, f j = polydiscSzegoPowerVec (p j) 2 hζ :=
    Fin.cases rfl (fun j ↦ by fin_cases j; rfl)
  have heq := (burbea_polydisc_eq_iff (n := 2) (m := 2) le_rfl f).mpr
    (Or.inr ⟨0, hζ, fun _ ↦ 1, fun _ ↦ one_ne_zero, fun j ↦ by rw [one_smul, hf_eq j]⟩)
  push_cast at heq
  simp_rw [Fin.prod_univ_two] at heq
  change (∫ z : Fin 2 → ℂ, (‖f₁ z‖ ^ (1 : ℝ) * ‖f₂ z‖ ^ (3 : ℝ))
      ∂polydiscBergmanMeasure (fun _ : Fin 2 ↦ (2 : ℝ) - 2)) =
    (∫ θ : Fin 2 → AddCircle (1 : ℝ), ‖radialBoundaryValue f₁ θ‖ ^ (1 : ℝ)
      ∂polydiscTorusMeasure 2) *
    (∫ θ : Fin 2 → AddCircle (1 : ℝ), ‖radialBoundaryValue f₂ θ‖ ^ (3 : ℝ)
      ∂polydiscTorusMeasure 2) at heq
  have hf1_norm : ‖f₁‖ ^ (1 : ℝ) = 1 := by
    dsimp [f₁]; rw [norm_rpow_polydiscSzegoPowerVec 1 2 hζ]; simp
  have hf2_norm : ‖f₂‖ ^ (3 : ℝ) = 1 := by
    dsimp [f₂]; rw [norm_rpow_polydiscSzegoPowerVec 3 2 hζ]; simp
  refine ⟨f₁, f₂, ?_, heq⟩
  rw [heq, integral_norm_radialBoundaryValue_rpow_eq_norm_rpow,
    integral_norm_radialBoundaryValue_rpow_eq_norm_rpow, hf1_norm, hf2_norm, mul_one]
  exact zero_lt_one

end NonVacuityChecks

end Papers.arxiv_1105_4374
end
