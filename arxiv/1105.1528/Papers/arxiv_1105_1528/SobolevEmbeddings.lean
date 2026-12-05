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

public import Papers.arxiv_1105_1528.Defs

import PaperLib.Analysis.FunctionalSpaces.GagliardoNirenberg
import PaperLib.Analysis.Sobolev.Rellich
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sobolev Embeddings, Singular Eigenvalue, and Compactness in Dimension Four

Proves the whole-space Sobolev embeddings `H²(ℝ⁴) ↪ L^q(ℝ⁴)` (`2 ≤ q < ∞`) and
`E ↪ L^q(ℝ⁴)` (`1 ≤ q < ∞`), the singular weight inequality and positivity of `λ_β`
for `0 ≤ β < 4`, and the compact embedding `E ↪ L^q(ℝ⁴)` for all `1 ≤ q < ∞` under `(A_1)`
and `(A_2)`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 261–280
and 885–931: eqs. (1.17)–(1.18), `Lemma 3.6`).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open Bornology EnergySpace Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Laplacian NNReal SchwartzMap
  Topology

/-! ### Continuous Sobolev embedding `H²(ℝ⁴) ↪ L^q(ℝ⁴)` (`2 ≤ q < ∞`) -/

private theorem volume_restrict_top_eq :
    (volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [volume_restrict_top_eq] at h

private theorem ae_restrict_top_of_ae {p : R4 → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x := by
  rwa [volume_restrict_top_eq]

private theorem aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F] {f : R4 → F}
    (h : AEStronglyMeasurable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    AEStronglyMeasurable f volume := by rwa [volume_restrict_top_eq] at h

private theorem eLpNorm_of_restrict_top {F : Type*} [NormedAddCommGroup F]
    (f : Lp F 2 ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    eLpNorm (f : R4 → F) 2 volume = ENNReal.ofReal ‖f‖ := by
  have hm : MemLp (f : R4 → F) 2 volume :=
    (Lp.memLp f).mono_measure volume_restrict_top_eq.ge
  have hn : ‖f‖ = (eLpNorm (f : R4 → F) 2 volume).toReal := by
    rw [Lp.norm_def]
    congr 2
    exact volume_restrict_top_eq
  rw [hn, ENNReal.ofReal_toReal hm.eLpNorm_ne_top]

private lemma rpow_one_sub_mul_rpow_self {y θ : ℝ} (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    y ^ (1 - θ) * y ^ θ = y := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · by_cases hθ : θ = 0
    · subst hθ; simp
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ)
      rw [Real.zero_rpow hθpos.ne', mul_zero]
  · rw [← Real.rpow_add hypos, sub_add_cancel, Real.rpow_one]

private def testFnToH2 (φ : 𝓓((⊤ : Opens R4), ℝ)) : H2R4 :=
  ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ⟩

private theorem testFnToH2_toL2CLM_ae (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    ((testFnToH2 φ).toL2CLM : R4 → ℝ) =ᵐ[volume] (φ : R4 → ℝ) := by
  refine ae_of_restrict_top ?_
  rw [TauCeti.LaplacianH2Space.toL2CLM_apply]
  change (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) :
    R4 → ℝ) =ᵐ[_] (φ : R4 → ℝ)
  rw [TauCeti.Wkp.value_ofTestFunctionₗ]
  exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ

private theorem testFnToH2_weakGrad_ae (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    (weakGrad (testFnToH2 φ) : R4 → R4) =ᵐ[volume] gradient (φ : R4 → ℝ) := by
  refine ae_of_restrict_top ?_
  rw [weakGrad_def]
  have h1 : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) =
      TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ :=
    TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ
  have h2 : TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ)) =
      TauCeti.gradientTestFunctionLp 2 φ := by
    rw [h1, TauCeti.Wkp.ofTestFunctionₗ_one]
    exact TauCeti.W1p.gradient_ofTestFunctionₗ φ
  exact (Lp.ext_iff.1 h2).trans (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)

private theorem eLpNorm_testFn_two_le (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    eLpNorm (φ : R4 → ℝ) 2 volume ≤ ENNReal.ofReal ‖testFnToH2 φ‖ := by
  rw [eLpNorm_congr_ae (testFnToH2_toL2CLM_ae φ).symm, eLpNorm_of_restrict_top]
  exact ENNReal.ofReal_le_ofReal (TauCeti.LaplacianH2Space.norm_toL2CLM_le _)

private theorem exists_eLpNorm_fderiv_testFn_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens R4), ℝ),
      eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 2 volume ≤ ENNReal.ofReal (C * ‖testFnToH2 φ‖) := by
  obtain ⟨C₀, hC₀, hWkp⟩ :=
    TauCeti.Wkp.exists_norm_le_mul_sqrt_value_sq_add_laplacianL2_sq (E := R4)
  refine ⟨C₀, hC₀, fun φ ↦ ?_⟩
  have hnorm_ae :
      (fun x : R4 ↦ ‖fderiv ℝ (φ : R4 → ℝ) x‖) =ᵐ[volume]
        fun x : R4 ↦ ‖(weakGrad (testFnToH2 φ) : R4 → R4) x‖ := by
    filter_upwards [testFnToH2_weakGrad_ae φ] with x hx
    rw [hx, gradient, LinearIsometryEquiv.norm_map]
  have hcd2 : ContDiff ℝ 2 (φ : R4 → ℝ) := φ.contDiff.of_le (by norm_num)
  have heq : eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 2 volume =
      eLpNorm (weakGrad (testFnToH2 φ) : R4 → R4) 2 volume :=
    eLpNorm_congr_norm_ae
      (hcd2.continuous_fderiv (by norm_num)).aestronglyMeasurable
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)) hnorm_ae
  rw [heq, eLpNorm_of_restrict_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖weakGrad (testFnToH2 φ)‖ ≤ ‖(testFnToH2 φ).toWkp‖ := by
    rw [weakGrad_def, ← TauCeti.Wkp.iteratedGradient_zero]
    exact (TauCeti.Wkp.norm_iteratedGradient_le (E := R4) (mu := volume) (Omega := ⊤) (p := 2) 0 _)
      |>.trans
        (TauCeti.Wkp.norm_lowerOrder_le (E := R4) (mu := volume) (Omega := ⊤) (p := 2) 1 _)
  have h2 : ‖(testFnToH2 φ).toWkp‖ ≤ C₀ * ‖testFnToH2 φ‖ := by
    refine (hWkp (testFnToH2 φ).toWkp).trans_eq ?_
    congr 1
    rw [← TauCeti.LaplacianH2Space.toL2CLM_apply, ← TauCeti.LaplacianH2Space.laplacianCLM_apply,
      ← TauCeti.LaplacianH2Space.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  exact h1.trans h2

private theorem norm_iteratedFDeriv_two_eq_fderiv (f : R4 → ℝ) (x : R4) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound
        (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) fun v ↦ ?_
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
    calc ‖fderiv ℝ (fderiv ℝ f) x (v 0) (v 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) x (v 0)‖ * ‖v 1‖ := (fderiv ℝ (fderiv ℝ f) x (v 0)).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v 0‖) * ‖v 1‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ f) x).le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ f) x‖ * (‖v 0‖ * ‖v 1‖) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun v ↦ ?_
    have h1 := (iteratedFDeriv ℝ 2 f x).le_opNorm ![u, v]
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at h1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_assoc]
      using h1

private theorem eLpNorm_fderiv_fderiv_testFn_two_le (φ : 𝓓((⊤ : Opens R4), ℝ)) :
    eLpNorm (fderiv ℝ (fderiv ℝ (φ : R4 → ℝ))) 2 volume ≤ ENNReal.ofReal ‖testFnToH2 φ‖ := by
  let uS : 𝓢(R4, ℝ) := φ.hasCompactSupport.toSchwartzMap φ.contDiff
  have huS : (uS : R4 → ℝ) = (φ : R4 → ℝ) :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hcd3 : ContDiff ℝ 3 (φ : R4 → ℝ) := φ.contDiff.of_le (by norm_num)
  have hnorm_d2 :
      eLpNorm (fderiv ℝ (fderiv ℝ (φ : R4 → ℝ))) 2 volume =
        eLpNorm (iteratedFDeriv ℝ 2 (uS : R4 → ℝ)) 2 volume := by
    rw [huS]
    refine eLpNorm_congr_norm_ae
      ((hcd3.fderiv_right (𝕜 := ℝ) (m := (1 : WithTop ℕ∞)) (by norm_num)).continuous_fderiv
        (by norm_num)).aestronglyMeasurable
      (hcd3.continuous_iteratedFDeriv (by norm_num)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_iteratedFDeriv_two_eq_fderiv]
  have hlap_ae :
      ((testFnToH2 φ).laplacianCLM : R4 → ℝ) =ᵐ[volume] Δ (uS : R4 → ℝ) := by
    rw [TauCeti.LaplacianH2Space.laplacianCLM_apply, huS]
    exact TauCeti.Wkp.laplacianL2_of_contDiff (testFnToH2 φ).toWkp
      (φ.contDiff.of_le (by norm_num))
      (by rw [← TauCeti.LaplacianH2Space.toL2CLM_apply]; exact testFnToH2_toL2CLM_ae φ)
  calc eLpNorm (fderiv ℝ (fderiv ℝ (φ : R4 → ℝ))) 2 volume
      = eLpNorm (iteratedFDeriv ℝ 2 (uS : R4 → ℝ)) 2 volume := hnorm_d2
    _ ≤ eLpNorm (Δ (uS : R4 → ℝ)) 2 volume :=
        TauCeti.eLpNorm_iteratedFDeriv_two_le_laplacian uS
    _ = eLpNorm ((testFnToH2 φ).laplacianCLM : R4 → ℝ) 2 volume :=
        eLpNorm_congr_ae hlap_ae.symm
    _ = ENNReal.ofReal ‖(testFnToH2 φ).laplacianCLM‖ := eLpNorm_of_restrict_top _
    _ ≤ ENNReal.ofReal ‖testFnToH2 φ‖ :=
        ENNReal.ofReal_le_ofReal (TauCeti.LaplacianH2Space.norm_laplacianCLM_le _)

private theorem exists_eLpNorm_fderiv_testFn_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens R4), ℝ),
      eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 4 volume ≤ ENNReal.ofReal (C * ‖testFnToH2 φ‖) := by
  obtain ⟨C₂, hC₂, hfd2⟩ := exists_eLpNorm_fderiv_testFn_two_le
  have hfin : Module.finrank ℝ R4 = 4 := finrank_euclideanSpace_fin
  have hcrit : ((4 : ℝ≥0) : ℝ) ≤ sobolevCriticalExponent (Module.finrank ℝ R4) 2 := by
    rw [hfin, sobolevCriticalExponent_two (by norm_num)]; norm_num
  set K : ℝ := (SNormLESNormFDerivOfEqConst (R4 →L[ℝ] ℝ) (volume : Measure R4) 2 : ℝ)
  set θ : ℝ := gagliardoNirenbergExponent (Module.finrank ℝ R4) 4 2 2
  have hθ0 : 0 ≤ θ := gagliardoNirenbergExponent_nonneg (by norm_num) (by norm_num) (by norm_num)
    fun _ ↦ by rw [hfin, sobolevCriticalExponent_two (by norm_num)]; norm_num
  have hθ1 : θ ≤ 1 := gagliardoNirenbergExponent_le_one (by norm_num) (by norm_num) (by norm_num)
    fun _ ↦ hcrit
  refine ⟨(K + 1) ^ θ * C₂ ^ (1 - θ), by positivity, fun φ ↦ ?_⟩
  have hcd2 : ContDiff ℝ 2 (φ : R4 → ℝ) := φ.contDiff.of_le (by norm_num)
  have hmem : MemLp (fderiv ℝ (φ : R4 → ℝ)) 2 volume :=
    (hcd2.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)
  have hgn := eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_finiteDimensional
    (volume : Measure R4) (p := 4) (q := 2) (r := 2)
    (hcd2.fderiv_right (𝕜 := ℝ) (m := (1 : WithTop ℕ∞)) (by norm_num)) hmem
    (by norm_num) (by rw [hfin]; norm_num) (by norm_num) (by norm_num) hcrit
  have hK : (SNormLESNormFDerivOfEqConst (R4 →L[ℝ] ℝ) (volume : Measure R4) 2 : ℝ≥0∞) ≤
      ENNReal.ofReal (K + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  calc eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 4 volume
      ≤ ((SNormLESNormFDerivOfEqConst (R4 →L[ℝ] ℝ) (volume : Measure R4) 2 : ℝ≥0∞)) ^ θ *
          eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 2 volume ^ (1 - θ) *
          eLpNorm (fderiv ℝ (fderiv ℝ (φ : R4 → ℝ))) 2 volume ^ θ := hgn
    _ ≤ ENNReal.ofReal (K + 1) ^ θ *
          ENNReal.ofReal (C₂ * ‖testFnToH2 φ‖) ^ (1 - θ) *
          ENNReal.ofReal ‖testFnToH2 φ‖ ^ θ := by
        gcongr
        · exact hfd2 φ
        · exact eLpNorm_fderiv_fderiv_testFn_two_le φ
    _ = ENNReal.ofReal (((K + 1) ^ θ * C₂ ^ (1 - θ)) * ‖testFnToH2 φ‖) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.2 hθ1),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ0,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hC₂.le (norm_nonneg _)]
        calc (K + 1) ^ θ * (C₂ ^ (1 - θ) * ‖testFnToH2 φ‖ ^ (1 - θ)) * ‖testFnToH2 φ‖ ^ θ
            = ((K + 1) ^ θ * C₂ ^ (1 - θ)) *
                (‖testFnToH2 φ‖ ^ (1 - θ) * ‖testFnToH2 φ‖ ^ θ) := by ring
          _ = ((K + 1) ^ θ * C₂ ^ (1 - θ)) * ‖testFnToH2 φ‖ := by
              rw [rpow_one_sub_mul_rpow_self (norm_nonneg _) hθ0 hθ1]

private theorem exists_eLpNorm_testFn_le_of_two_le {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : 𝓓((⊤ : Opens R4), ℝ),
      eLpNorm (φ : R4 → ℝ) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * ‖testFnToH2 φ‖) := by
  have hfin : Module.finrank ℝ R4 = 4 := finrank_euclideanSpace_fin
  let p : ℝ≥0 := Real.toNNReal q
  have hp_coe : (p : ℝ) = q := Real.coe_toNNReal q (by positivity)
  have hp_ge2 : (2 : ℝ≥0) ≤ p := by exact_mod_cast (hp_coe ▸ hq : (2 : ℝ) ≤ p)
  have hp_ofReal : (p : ℝ≥0∞) = ENNReal.ofReal q := by rw [← ENNReal.ofReal_coe_nnreal, hp_coe]
  rw [← hp_ofReal]
  by_cases hq4 : q ≤ 4
  · obtain ⟨C₂, hC₂, hfd2⟩ := exists_eLpNorm_fderiv_testFn_two_le
    have hcrit : (p : ℝ) ≤ sobolevCriticalExponent (Module.finrank ℝ R4) 2 := by
      rw [hfin, hp_coe, sobolevCriticalExponent_two (by norm_num)]; linarith
    set K : ℝ := (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) 2 : ℝ)
    set θ : ℝ := gagliardoNirenbergExponent (Module.finrank ℝ R4) p 2 2
    have hθ0 : 0 ≤ θ := gagliardoNirenbergExponent_nonneg (by norm_num) (by norm_num)
      hp_ge2 fun _ ↦ (by norm_cast : (2 : ℝ) ≤ p).trans hcrit
    have hθ1 : θ ≤ 1 := gagliardoNirenbergExponent_le_one (by norm_num) (by norm_num)
      hp_ge2 fun _ ↦ hcrit
    have hK : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) 2 : ℝ≥0∞) ≤
        ENNReal.ofReal (K + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    refine ⟨(K + 1) ^ θ * C₂ ^ θ, by positivity, fun φ ↦ ?_⟩
    have hgn := eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_hasCompactSupport
      (volume : Measure R4) (p := p) (q := 2) (r := 2) (φ.contDiff.of_le (by norm_num))
      φ.hasCompactSupport (by norm_num) (by rw [hfin]; norm_num) (by norm_num)
      hp_ge2 hcrit
    calc eLpNorm (φ : R4 → ℝ) p volume
        ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) 2 : ℝ≥0∞) ^ θ *
            eLpNorm (φ : R4 → ℝ) 2 volume ^ (1 - θ) *
            eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 2 volume ^ θ := hgn
      _ ≤ ENNReal.ofReal (K + 1) ^ θ *
            ENNReal.ofReal ‖testFnToH2 φ‖ ^ (1 - θ) *
            ENNReal.ofReal (C₂ * ‖testFnToH2 φ‖) ^ θ := by
          gcongr
          · exact eLpNorm_testFn_two_le φ
          · exact hfd2 φ
      _ = ENNReal.ofReal (((K + 1) ^ θ * C₂ ^ θ) * ‖testFnToH2 φ‖) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hθ1),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow hC₂.le (norm_nonneg _)]
          calc (K + 1) ^ θ * ‖testFnToH2 φ‖ ^ (1 - θ) * (C₂ ^ θ * ‖testFnToH2 φ‖ ^ θ)
              = ((K + 1) ^ θ * C₂ ^ θ) *
                  (‖testFnToH2 φ‖ ^ (1 - θ) * ‖testFnToH2 φ‖ ^ θ) := by ring
            _ = ((K + 1) ^ θ * C₂ ^ θ) * ‖testFnToH2 φ‖ := by
                rw [rpow_one_sub_mul_rpow_self (norm_nonneg _) hθ0 hθ1]
  · push Not at hq4
    obtain ⟨C₂, hC₂, hfd2⟩ := exists_eLpNorm_fderiv_testFn_two_le
    obtain ⟨C₄, hC₄, hfd4⟩ := exists_eLpNorm_fderiv_testFn_four_le
    let r_val : ℝ := 4 * q / (q + 4)
    have hr_gt2 : 2 < r_val := by
      dsimp only [r_val]; rw [lt_div_iff₀ (by linarith)]; linarith
    have hr_lt4 : r_val < 4 := by
      dsimp only [r_val]; rw [div_lt_iff₀ (by linarith)]; linarith
    let r : ℝ≥0 := Real.toNNReal r_val
    have hr_coe : (r : ℝ) = r_val := Real.coe_toNNReal r_val (by linarith)
    have hr_ge1 : (1 : ℝ≥0) ≤ r := by exact_mod_cast (by rw [hr_coe]; linarith : (1 : ℝ) ≤ r)
    have hr_lt_fin : (r : ℝ) < Module.finrank ℝ R4 := by rw [hfin, hr_coe]; exact hr_lt4
    have hcrit : (p : ℝ) ≤ sobolevCriticalExponent (Module.finrank ℝ R4) r := by
      rw [hfin, hr_coe, hp_coe, sobolevCriticalExponent_of_ne hr_lt4.ne]
      have hq_eq : q = 4 * r_val / (4 - r_val) := by
        dsimp only [r_val]
        have hq4_ne : q + 4 ≠ 0 := by linarith
        have hden : 4 - 4 * q / (q + 4) = 16 / (q + 4) := by field_simp; ring
        rw [hden]; field_simp; ring
      exact hq_eq.le
    let α : ℝ := 2 * (1 - 2 / r_val)
    have hα0 : 0 ≤ α := by
      dsimp only [α]; have : 2 / r_val ≤ 1 := (div_le_one (by linarith)).2 hr_gt2.le; linarith
    have hα1 : α ≤ 1 := by
      dsimp only [α]; have : 1 / 2 ≤ 2 / r_val := by rw [div_le_div_iff₀] <;> linarith
      linarith
    have hinv_r : ((r : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 - α) * ((2 : ℝ≥0∞))⁻¹ +
        ENNReal.ofReal α * ((4 : ℝ≥0∞))⁻¹ := by
      have hr_pos : 0 < r_val := by linarith
      have hr_ecoe : (r : ℝ≥0∞) = ENNReal.ofReal r_val := by
        rw [← ENNReal.ofReal_coe_nnreal, hr_coe]
      rw [hr_ecoe, ← ENNReal.ofReal_inv_of_pos hr_pos,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (sub_nonneg.2 hα1), ← ENNReal.ofReal_mul hα0,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp only [α]; field_simp; ring
    set K : ℝ := (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) r : ℝ)
    set θ : ℝ := gagliardoNirenbergExponent (Module.finrank ℝ R4) p 2 r
    have hθ0 : 0 ≤ θ := gagliardoNirenbergExponent_nonneg (by rw [hr_coe]; linarith) (by norm_num)
      hp_ge2 fun _ ↦ (by norm_cast : (2 : ℝ) ≤ p).trans hcrit
    have hθ1 : θ ≤ 1 := gagliardoNirenbergExponent_le_one (by rw [hr_coe]; linarith) (by norm_num)
      hp_ge2 fun _ ↦ hcrit
    have hK : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) r : ℝ≥0∞) ≤
        ENNReal.ofReal (K + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    let Cr : ℝ := C₂ ^ (1 - α) * C₄ ^ α
    refine ⟨(K + 1) ^ θ * Cr ^ θ, by positivity, fun φ ↦ ?_⟩
    have hfdr : eLpNorm (fderiv ℝ (φ : R4 → ℝ)) r volume ≤
        ENNReal.ofReal (Cr * ‖testFnToH2 φ‖) := by
      calc eLpNorm (fderiv ℝ (φ : R4 → ℝ)) r volume
          ≤ eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 2 volume ^ (1 - α) *
              eLpNorm (fderiv ℝ (φ : R4 → ℝ)) 4 volume ^ α :=
            eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hα0, hα1⟩ hinv_r
        _ ≤ ENNReal.ofReal (C₂ * ‖testFnToH2 φ‖) ^ (1 - α) *
              ENNReal.ofReal (C₄ * ‖testFnToH2 φ‖) ^ α := by
            gcongr
            · exact hfd2 φ
            · exact hfd4 φ
        _ = ENNReal.ofReal (Cr * ‖testFnToH2 φ‖) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.2 hα1),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow hC₂.le (norm_nonneg _), Real.mul_rpow hC₄.le (norm_nonneg _)]
            calc (C₂ ^ (1 - α) * ‖testFnToH2 φ‖ ^ (1 - α)) * (C₄ ^ α * ‖testFnToH2 φ‖ ^ α)
                = Cr * (‖testFnToH2 φ‖ ^ (1 - α) * ‖testFnToH2 φ‖ ^ α) := by dsimp [Cr]; ring
              _ = Cr * ‖testFnToH2 φ‖ := by
                  rw [rpow_one_sub_mul_rpow_self (norm_nonneg _) hα0 hα1]
    have hgn := eLpNorm_le_mul_rpow_fderiv_gagliardoNirenberg_of_hasCompactSupport
      (volume : Measure R4) (p := p) (q := 2) (r := r) (φ.contDiff.of_le (by norm_num))
      φ.hasCompactSupport hr_ge1 hr_lt_fin (by norm_num) hp_ge2 hcrit
    calc eLpNorm (φ : R4 → ℝ) p volume
        ≤ (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure R4) r : ℝ≥0∞) ^ θ *
            eLpNorm (φ : R4 → ℝ) 2 volume ^ (1 - θ) *
            eLpNorm (fderiv ℝ (φ : R4 → ℝ)) r volume ^ θ := hgn
      _ ≤ ENNReal.ofReal (K + 1) ^ θ *
            ENNReal.ofReal ‖testFnToH2 φ‖ ^ (1 - θ) *
            ENNReal.ofReal (Cr * ‖testFnToH2 φ‖) ^ θ := by
          gcongr
          · exact eLpNorm_testFn_two_le φ
      _ = ENNReal.ofReal (((K + 1) ^ θ * Cr ^ θ) * ‖testFnToH2 φ‖) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hθ1),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]
          calc (K + 1) ^ θ * ‖testFnToH2 φ‖ ^ (1 - θ) * (Cr ^ θ * ‖testFnToH2 φ‖ ^ θ)
              = ((K + 1) ^ θ * Cr ^ θ) *
                  (‖testFnToH2 φ‖ ^ (1 - θ) * ‖testFnToH2 φ‖ ^ θ) := by ring
            _ = ((K + 1) ^ θ * Cr ^ θ) * ‖testFnToH2 φ‖ := by
                rw [rpow_one_sub_mul_rpow_self (norm_nonneg _) hθ0 hθ1]

/-- Continuous Sobolev embedding `H²(ℝ⁴) ↪ L^q(ℝ⁴)` (norm form) for all `2 ≤ q < ∞`. -/
theorem exists_h2_eLpNorm_le_of_two_le {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4,
      eLpNorm (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨C, hC, hφC⟩ := exists_eLpNorm_testFn_le_of_two_le hq
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hmem_cl := mem_closure_iff_seq_limit.1
    ((TauCeti.Wkp.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top 2)
      u.toWkp)
  obtain ⟨g, hg_mem, hg_lim⟩ := hmem_cl
  choose φ hφ using hg_mem
  have hφ_lim : Tendsto (fun n ↦ TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n))
      atTop (𝓝 u.toWkp) := hg_lim.congr fun n ↦ (hφ n).symm
  let w : ℕ → H2R4 := fun n ↦ testFnToH2 (φ n)
  have hw_lim : Tendsto w atTop (𝓝 u) := by
    have hsymm : Tendsto
        (fun n ↦ TauCeti.LaplacianH2Space.toWkpCLE.symm
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 (φ n)))
        atTop (𝓝 (TauCeti.LaplacianH2Space.toWkpCLE.symm u.toWkp)) :=
      ((TauCeti.LaplacianH2Space.toWkpCLE (E := R4)).symm.continuous.tendsto u.toWkp).comp hφ_lim
    rw [TauCeti.LaplacianH2Space.toWkpCLE_symm_apply] at hsymm
    exact hsymm.congr fun n ↦ TauCeti.LaplacianH2Space.toWkpCLE_symm_apply _
  have hL2_lim : Tendsto (fun n ↦ (w n).toL2CLM) atTop (𝓝 u.toL2CLM) :=
    (TauCeti.LaplacianH2Space.toL2CLM.continuous.tendsto u).comp hw_lim
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2_lim).exists_seq_tendsto_ae
  have hφ_ae : ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ (φ (ψ k) : R4 → ℝ) x) atTop (𝓝 ((u.toL2CLM : R4 → ℝ) x)) := by
    filter_upwards [ae_of_restrict_top hψ_ae,
      ae_all_iff.2 fun k ↦ testFnToH2_toL2CLM_ae (φ (ψ k))] with x hx hφx
    exact hx.congr fun k ↦ hφx k
  have hfatou : eLpNorm (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume ≤
      Filter.liminf (fun k ↦ eLpNorm (φ (ψ k) : R4 → ℝ) (ENNReal.ofReal q) volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (φ (ψ k)).contDiff.continuous.aestronglyMeasurable)
      (u.toL2CLM : R4 → ℝ)
      (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))
      hφ_ae
  have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal (C * ‖w (ψ k)‖)) atTop
      (𝓝 (ENNReal.ofReal (C * ‖u‖))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hw_lim.norm.comp hψ_mono.tendsto_atTop))
  refine hfatou.trans ((Filter.liminf_le_liminf
    (Eventually.of_forall fun k ↦ hφC (φ (ψ k)))).trans_eq hlim_rhs.liminf_eq)

/-- Membership `u ∈ L^q(ℝ⁴)` for every `u ∈ H²(ℝ⁴)` and `2 ≤ q < ∞`. -/
theorem h2_memLp_of_two_le {q : ℝ} (hq : 2 ≤ q) (u : H2R4) :
    MemLp (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume := by
  obtain ⟨C, -, hC⟩ := exists_h2_eLpNorm_le_of_two_le hq
  exact (hC u).trans_lt ENNReal.ofReal_lt_top

/-- Continuous Sobolev embedding `H²(ℝ⁴) ↪ L^q(ℝ⁴)` (integral form) for all `2 ≤ q < ∞`. -/
theorem exists_h2_integral_abs_rpow_le_of_two_le {q : ℝ} (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4, ∫ x : R4, |(u.toL2CLM : R4 → ℝ) x| ^ q ≤ C * ‖u‖ ^ q := by
  obtain ⟨C₀, hC₀, hC⟩ := exists_h2_eLpNorm_le_of_two_le hq
  let p : ℝ≥0 := Real.toNNReal q
  have hp_coe : (p : ℝ) = q := Real.coe_toNNReal q (by positivity)
  have hp_ne : p ≠ 0 := by
    intro h
    have : (p : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hp_coe] at this; linarith
  refine ⟨C₀ ^ q, Real.rpow_pos_of_pos hC₀ q, fun u ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (u.toL2CLM : R4 → ℝ) volume :=
    aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)
  have heq : ∫ x : R4, |(u.toL2CLM : R4 → ℝ) x| ^ q =
      (eLpNorm (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume).toReal ^ q := by
    have h1 := integral_norm_rpow_eq_toReal_eLpNorm volume (s := p) hp_ne hmeas
    simpa only [Real.norm_eq_abs, ← ENNReal.ofReal_coe_nnreal, hp_coe] using h1
  rw [heq]
  have htoReal : (eLpNorm (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume).toReal ≤ C₀ * ‖u‖ :=
    ((ENNReal.toReal_le_toReal ((hC u).trans_lt ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2
      (hC u)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  calc (eLpNorm (u.toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume).toReal ^ q
      ≤ (C₀ * ‖u‖) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (by linarith)
    _ = C₀ ^ q * ‖u‖ ^ q := Real.mul_rpow hC₀.le (norm_nonneg _)

/-! ### Continuous embedding `EnergySpace a b ↪ L^q(ℝ⁴)` (`1 ≤ q < ∞`) -/

private theorem exists_norm_toH2_le {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b, ‖toH2 u‖ ≤ C * ‖u‖ := by
  refine ⟨‖toH2CLM hab‖ + 1, by positivity, fun u ↦ ?_⟩
  rw [← toH2CLM_apply hab]
  exact ((toH2CLM hab).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg u))

private theorem energySpace_integrable_weighted_sq {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦ b x * ((toH2 u).toL2CLM x) ^ 2) volume ∧
      ∫ x : R4, b x * ((toH2 u).toL2CLM x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hmem := (memEnergySpace_def _ _ _).1 (EnergySpace.toH2_mem hab u)
  have hint : Integrable (fun x : R4 ↦ b x * ((toH2 u).toL2CLM x) ^ 2) volume := by
    refine hmem.mono' (hab.continuous_b.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hab.nonneg_b x) (sq_nonneg _))]
    linarith [mul_nonneg (hab.nonneg_a x) (sq_nonneg ‖(weakGrad (toH2 u) : R4 → R4) x‖)]
  refine ⟨hint, ?_⟩
  rw [norm_sq_eq_integral hab u]
  have hlap : Integrable (fun x : R4 ↦ ((toH2 u).laplacianCLM x) ^ 2) volume :=
    (Lp.memLp (toH2 u).laplacianCLM).integrable_sq.mono_measure volume_restrict_top_eq.ge
  refine integral_mono hint
    ((hlap.add hmem).congr (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply]; ring)) fun x ↦ ?_
  linarith [sq_nonneg ((toH2 u).laplacianCLM x),
    mul_nonneg (hab.nonneg_a x) (sq_nonneg ‖(weakGrad (toH2 u) : R4 → R4) x‖)]

private theorem energySpace_setIntegral_abs_le {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {S : Set R4} (hS : MeasurableSet S) (u : EnergySpace a b) :
    IntegrableOn (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x|) S volume ∧
      ∫ x in S, |((toH2 u).toL2CLM : R4 → ℝ) x| ≤ √(∫ x in S, (b x)⁻¹) * ‖u‖ := by
  let f : R4 → ℝ := fun x ↦ (√(b x))⁻¹
  let g : R4 → ℝ := fun x ↦ √(b x) * |((toH2 u).toL2CLM : R4 → ℝ) x|
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) :=
    ((Real.continuous_sqrt.comp hab.continuous_b).inv₀
      fun x ↦ (Real.sqrt_pos.2 (hab.pos_b x)).ne').aestronglyMeasurable.restrict
  have hf_memLp : MemLp f 2 (volume.restrict S) := by
    refine (memLp_two_iff_integrable_sq_norm hf_meas).2
      (hab.integrable_inv_b.integrableOn.congr (Eventually.of_forall fun x ↦ ?_))
    dsimp only [f]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (hab.nonneg_b x)]
  have hg_meas : AEStronglyMeasurable g (volume.restrict S) :=
    ((Real.continuous_sqrt.comp hab.continuous_b).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable
        (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)))).restrict
  have hg_memLp : MemLp g 2 (volume.restrict S) := by
    refine (memLp_two_iff_integrable_sq_norm hg_meas).2
      ((energySpace_integrable_weighted_sq hab u).1.integrableOn.congr
        (Eventually.of_forall fun x ↦ ?_))
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), mul_pow,
      Real.sq_sqrt (hab.nonneg_b x), sq_abs]
  have hfg_eq : (fun x : R4 ↦ f x * g x) = fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x| := by
    funext x
    dsimp only [f, g]
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.2 (hab.pos_b x)).ne' _
  have hint : IntegrableOn (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x|) S volume := by
    rw [IntegrableOn, ← hfg_eq]
    exact hf_memLp.integrable_mul hg_memLp
  refine ⟨hint, ?_⟩
  have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun x ↦ inv_nonneg.2 (Real.sqrt_nonneg (b x)))
    (Eventually.of_forall fun x ↦ mul_nonneg (Real.sqrt_nonneg (b x)) (abs_nonneg _))
    (by simpa using hf_memLp) (by simpa using hg_memLp)
  rw [hfg_eq] at hcs
  have hsq_f : (∫ x in S, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √(∫ x in S, (b x)⁻¹) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    refine setIntegral_congr_fun hS fun x _ ↦ ?_
    dsimp only [f]
    rw [Real.rpow_two, inv_pow, Real.sq_sqrt (hab.nonneg_b x)]
  have hsq_g : (∫ x in S, g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ‖u‖ := by
    rw [← Real.sqrt_eq_rpow]
    have heq_g : ∫ x in S, g x ^ (2 : ℝ) = ∫ x in S, b x * ((toH2 u).toL2CLM x) ^ 2 := by
      refine setIntegral_congr_fun hS fun x _ ↦ ?_
      dsimp only [g]
      rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hab.nonneg_b x), sq_abs]
    have hle_univ : ∫ x in S, b x * ((toH2 u).toL2CLM x) ^ 2 ≤
        ∫ x : R4, b x * ((toH2 u).toL2CLM x) ^ 2 :=
      setIntegral_le_integral (energySpace_integrable_weighted_sq hab u).1
        (Eventually.of_forall fun x ↦ mul_nonneg (hab.nonneg_b x) (sq_nonneg _))
    rw [heq_g]
    exact (Real.sqrt_le_sqrt (hle_univ.trans (energySpace_integrable_weighted_sq hab u).2)).trans_eq
      (Real.sqrt_sq (norm_nonneg u))
  calc ∫ x in S, |((toH2 u).toL2CLM : R4 → ℝ) x|
      ≤ (∫ x in S, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫ x in S, g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
    _ ≤ √(∫ x in S, (b x)⁻¹) * ‖u‖ := by
        rw [hsq_f]
        exact mul_le_mul_of_nonneg_left hsq_g (Real.sqrt_nonneg _)

private theorem energySpace_integrable_abs_and_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x|) volume ∧
      ∫ x : R4, |((toH2 u).toL2CLM : R4 → ℝ) x| ≤ √(∫ x : R4, (b x)⁻¹) * ‖u‖ := by
  simpa only [integrableOn_univ, setIntegral_univ] using
    energySpace_setIntegral_abs_le hab MeasurableSet.univ u

private lemma rpow_le_self_add_sq {y q : ℝ} (hy : 0 ≤ y) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    y ^ q ≤ y + y ^ (2 : ℝ) := by
  rcases le_total y 1 with hy1 | hy1
  · calc y ^ q ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by linarith) hq1
      _ = y := Real.rpow_one y
      _ ≤ y + y ^ (2 : ℝ) := le_add_of_nonneg_right (Real.rpow_nonneg hy 2)
  · calc y ^ q ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hq2
      _ ≤ y + y ^ (2 : ℝ) := le_add_of_nonneg_left hy

/-- Membership `u ∈ L^q(ℝ⁴)` for every `u ∈ EnergySpace a b` and `1 ≤ q < ∞` under `(A_1)`,
`(A_2)`. -/
theorem energySpace_memLp_of_one_le {a b : R4 → ℝ} (hab : WeightAssumptions a b) {q : ℝ}
    (hq : 1 ≤ q) (u : EnergySpace a b) :
    MemLp ((toH2 u).toL2CLM : R4 → ℝ) (ENNReal.ofReal q) volume := by
  by_cases hq2 : 2 ≤ q
  · exact h2_memLp_of_two_le hq2 (toH2 u)
  · push Not at hq2
    have hint1 : Integrable (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x|) volume :=
      (energySpace_integrable_abs_and_bound hab u).1
    have hint2 : Integrable (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ)) volume := by
      have h2 := (h2_memLp_of_two_le le_rfl (toH2 u)).integrable_norm_rpow
        (by norm_num) ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h2
    have hmeas : AEStronglyMeasurable ((toH2 u).toL2CLM : R4 → ℝ) volume :=
      aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)
    have hintq : Integrable (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q) volume := by
      refine (hint1.add hint2).mono'
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hmeas)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      exact rpow_le_self_add_sq (abs_nonneg _) hq hq2.le
    have hq_pos : 0 < q := by linarith
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
    refine (memLp_norm_rpow_iff hmeas hq_ne0 ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.div_self hq_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal hq_pos.le]
    simpa only [Real.norm_eq_abs] using hintq

private theorem toH2_smul_toL2CLM_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (c : ℝ)
    (u : EnergySpace a b) :
    ((toH2 (c • u)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ c * ((toH2 u).toL2CLM : R4 → ℝ) x := by
  rw [EnergySpace.toH2_smul hab, map_smul]
  filter_upwards [ae_of_restrict_top (Lp.coeFn_smul c (toH2 u).toL2CLM)] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]

private theorem energySpace_unit_integral_abs_rpow_le {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) {C₁ C₂ : ℝ}
    (h1_le : ∀ w : EnergySpace a b,
      ∫ x : R4, |((toH2 w).toL2CLM : R4 → ℝ) x| ≤ C₁ * ‖w‖)
    (h2_le : ∀ w : EnergySpace a b,
      ∫ x : R4, |((toH2 w).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ) ≤ C₂ * ‖w‖ ^ (2 : ℝ))
    {v : EnergySpace a b} (hv : ‖v‖ = 1) :
    ∫ x : R4, |((toH2 v).toL2CLM : R4 → ℝ) x| ^ q ≤ C₁ + C₂ := by
  have hint1 : Integrable (fun x : R4 ↦ |((toH2 v).toL2CLM : R4 → ℝ) x|) volume :=
    (energySpace_integrable_abs_and_bound hab v).1
  have hint2 : Integrable (fun x : R4 ↦ |((toH2 v).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ)) volume := by
    have h2 := (h2_memLp_of_two_le le_rfl (toH2 v)).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h2
  have hintq_v : Integrable (fun x : R4 ↦ |((toH2 v).toL2CLM : R4 → ℝ) x| ^ q) volume :=
    (energySpace_memLp_of_one_le hab hq v).integrable_norm_rpow (by positivity)
      ENNReal.ofReal_ne_top |>.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith)])
  have hpt : ∀ x : R4, |((toH2 v).toL2CLM : R4 → ℝ) x| ^ q ≤
      |((toH2 v).toL2CLM : R4 → ℝ) x| + |((toH2 v).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ) := fun x ↦
    rpow_le_self_add_sq (abs_nonneg _) hq hq2.le
  calc ∫ x : R4, |((toH2 v).toL2CLM : R4 → ℝ) x| ^ q
      ≤ ∫ x : R4, (|((toH2 v).toL2CLM : R4 → ℝ) x| +
          |((toH2 v).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ)) :=
        integral_mono hintq_v (hint1.add hint2) hpt
    _ = (∫ x : R4, |((toH2 v).toL2CLM : R4 → ℝ) x|) +
          ∫ x : R4, |((toH2 v).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ) := integral_add hint1 hint2
    _ ≤ C₁ * ‖v‖ + C₂ * ‖v‖ ^ (2 : ℝ) := add_le_add (h1_le v) (h2_le v)
    _ = C₁ + C₂ := by rw [hv]; ring

private theorem exists_energySpace_integral_abs_rpow_le_of_one_le_lt_two {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b,
      ∫ x : R4, |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q ≤ C * ‖u‖ ^ q := by
  obtain ⟨C₂₀, hC₂₀, hH2_2⟩ := exists_h2_integral_abs_rpow_le_of_two_le le_rfl
  obtain ⟨C₀, hC₀, hEmb⟩ := exists_norm_toH2_le hab
  let C₂ : ℝ := C₂₀ * C₀ ^ (2 : ℝ)
  have hEmb2 : ∀ w : EnergySpace a b,
      ∫ x : R4, |((toH2 w).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ) ≤ C₂ * ‖w‖ ^ (2 : ℝ) := fun w ↦ by
    calc ∫ x : R4, |((toH2 w).toL2CLM : R4 → ℝ) x| ^ (2 : ℝ)
        ≤ C₂₀ * ‖toH2 w‖ ^ (2 : ℝ) := hH2_2 (toH2 w)
      _ ≤ C₂₀ * (C₀ * ‖w‖) ^ (2 : ℝ) := by gcongr; exact hEmb w
      _ = C₂ * ‖w‖ ^ (2 : ℝ) := by
          dsimp only [C₂]; rw [Real.mul_rpow hC₀.le (norm_nonneg w)]; ring
  let C₁ : ℝ := √(∫ x : R4, (b x)⁻¹) + 1
  refine ⟨C₁ + C₂, by positivity, fun u ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hzero : ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
      rw [EnergySpace.toH2_zero hab, map_zero]
      exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hint0 : ∫ x : R4, |((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) x| ^ q = 0 := by
      have hzero_rpow :
          (fun x : R4 ↦ |((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) x| ^ q) =ᵐ[volume]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [hzero] with x hx
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow (by linarith)]
      rw [integral_congr_ae hzero_rpow, integral_zero]
    rw [hint0, norm_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hv_norm : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hunorm.le), inv_mul_cancel₀ hunorm.ne']
    have hv_bound := energySpace_unit_integral_abs_rpow_le hab hq hq2
      (fun w ↦ (energySpace_integrable_abs_and_bound hab w).2.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg w)))
      hEmb2 hv_norm
    have hscale :
        (fun x : R4 ↦ |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q) =ᵐ[volume]
          fun x : R4 ↦ ‖u‖ ^ q * |((toH2 (‖u‖⁻¹ • u)).toL2CLM : R4 → ℝ) x| ^ q := by
      filter_upwards [toH2_smul_toL2CLM_ae hab ‖u‖⁻¹ u] with x hx
      rw [hx, abs_mul, abs_of_nonneg (inv_nonneg.2 hunorm.le),
        Real.mul_rpow (inv_nonneg.2 hunorm.le) (abs_nonneg _), ← mul_assoc,
        ← Real.mul_rpow hunorm.le (inv_nonneg.2 hunorm.le), mul_inv_cancel₀ hunorm.ne',
        Real.one_rpow, one_mul]
    calc ∫ x : R4, |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q
        = ‖u‖ ^ q * ∫ x : R4, |((toH2 (‖u‖⁻¹ • u)).toL2CLM : R4 → ℝ) x| ^ q := by
          rw [integral_congr_ae hscale, integral_const_mul]
      _ ≤ ‖u‖ ^ q * (C₁ + C₂) := mul_le_mul_of_nonneg_left hv_bound (Real.rpow_nonneg hunorm.le q)
      _ = (C₁ + C₂) * ‖u‖ ^ q := mul_comm _ _

/-- Continuous embedding `EnergySpace a b ↪ L^q(ℝ⁴)` for all `1 ≤ q < ∞` under `(A_1)`, `(A_2)`. -/
theorem exists_energySpace_integral_abs_rpow_le_of_one_le {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {q : ℝ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b,
      ∫ x : R4, |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q ≤ C * ‖u‖ ^ q := by
  by_cases hq2 : 2 ≤ q
  · obtain ⟨C₁, hC₁, hH2⟩ := exists_h2_integral_abs_rpow_le_of_two_le hq2
    obtain ⟨C₂, hC₂, hEmb⟩ := exists_norm_toH2_le hab
    refine ⟨C₁ * C₂ ^ q, by positivity, fun u ↦ ?_⟩
    calc ∫ x : R4, |((toH2 u).toL2CLM : R4 → ℝ) x| ^ q
        ≤ C₁ * ‖toH2 u‖ ^ q := hH2 (toH2 u)
      _ ≤ C₁ * (C₂ * ‖u‖) ^ q := by
          gcongr
          exact hEmb u
      _ = (C₁ * C₂ ^ q) * ‖u‖ ^ q := by
          rw [Real.mul_rpow hC₂.le (norm_nonneg u)]; ring
  · push Not at hq2
    exact exists_energySpace_integral_abs_rpow_le_of_one_le_lt_two hab hq hq2

/-! ### Singular weight bound (eq. (1.18)) and singular eigenvalue `λ_β` (eq. (1.17)) -/

private theorem h2_integral_sq_le_norm_sq (u : H2R4) :
    ∫ x : R4, (u.toL2CLM x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 := integral_norm_rpow_eq_toReal_eLpNorm volume (s := 2) (by norm_num)
    (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable u.toL2CLM))
  have h2 : eLpNorm (u.toL2CLM : R4 → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) volume =
      ENNReal.ofReal ‖u.toL2CLM‖ := by
    simpa only [ENNReal.coe_ofNat] using eLpNorm_of_restrict_top u.toL2CLM
  rw [h2, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  have heq : ∫ x : R4, (u.toL2CLM x) ^ 2 = ‖u.toL2CLM‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, NNReal.coe_ofNat, Real.rpow_two, sq_abs] using h1
  rw [heq]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2
    (TauCeti.LaplacianH2Space.norm_toL2CLM_le u)

private theorem exists_h2_integrable_and_integral_sq_div_norm_rpow_le {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ4 : β < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4,
      Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β) volume ∧
        ∫ x : R4, (u.toL2CLM x) ^ 2 / ‖x‖ ^ β ≤ C * ‖u‖ ^ 2 := by
  by_cases hβ : β = 0
  · subst hβ
    refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have h2 : Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2) volume := by
      have hm := (h2_memLp_of_two_le le_rfl u).integrable_norm_rpow
        (by norm_num) ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs] using hm
    have heq : (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ (0 : ℝ)) =
        fun x : R4 ↦ (u.toL2CLM x) ^ 2 := by
      funext x; simp
    rw [heq, one_mul]
    exact ⟨h2, h2_integral_sq_le_norm_sq u⟩
  · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
    let t' : ℝ := (1 + 4 / β) / 2
    have ht'_gt1 : 1 < t' := by
      dsimp only [t']; have : 1 < 4 / β := (one_lt_div hβpos).2 hβ4; linarith
    have hβt'_lt4 : β * t' < 4 := by
      dsimp only [t']
      calc β * ((1 + 4 / β) / 2) = (β + 4) / 2 := by field_simp
        _ < 4 := by linarith
    let t : ℝ := t' / (t' - 1)
    have ht_gt1 : 1 < t := by
      dsimp only [t]; rw [one_lt_div (by linarith)]; linarith
    have ht_conj : t.HolderConjugate t' := Real.holderConjugate_iff.2 ⟨ht_gt1, by
      dsimp only [t]
      have ht'_ne0 : t' ≠ 0 := by linarith
      rw [inv_div]
      field_simp
      ring⟩
    obtain ⟨Ct, hCt, hbound_t⟩ := exists_h2_integral_abs_rpow_le_of_two_le (by linarith : 2 ≤ 2 * t)
    have hrad_int : IntegrableOn (fun x : R4 ↦ ‖x‖ ^ (-(β * t'))) (Metric.ball (0 : R4) 1) volume :=
      TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
    let Ib : ℝ := ∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * t'))
    have hIb_nonneg : 0 ≤ Ib := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) _
    refine ⟨Ct ^ (1 / t) * (Ib + 1) ^ (1 / t') + 1, by positivity, fun u ↦ ?_⟩
    have h2 : Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2) volume := by
      have hm := (h2_memLp_of_two_le le_rfl u).integrable_norm_rpow
        (by norm_num) ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs] using hm
    have h2t : Integrable (fun x : R4 ↦ |u.toL2CLM x| ^ (2 * t)) volume :=
      (h2_memLp_of_two_le (by linarith : 2 ≤ 2 * t) u).integrable_norm_rpow
        (by positivity) ENNReal.ofReal_ne_top |>.congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith)])
    have hmeas_u : AEStronglyMeasurable (u.toL2CLM : R4 → ℝ) volume :=
      aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)
    have hout_meas :
        AEStronglyMeasurable (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β) volume := by
      have heq : (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β) =
          fun x : R4 ↦ (u.toL2CLM x) ^ 2 * ‖x‖ ^ (-β) := by
        funext x; rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg x)]
      rw [heq]
      exact (hmeas_u.pow 2).mul (continuous_norm.measurable.pow_const (-β)).aestronglyMeasurable
    have hout_int : IntegrableOn (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β)
        (Metric.ball (0 : R4) 1)ᶜ volume := by
      refine h2.integrableOn.mono' hout_meas.restrict ?_
      rw [ae_restrict_iff' measurableSet_ball.compl]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hpow1 : 1 ≤ ‖x‖ ^ β := Real.one_le_rpow hx hβ0
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))]
      exact div_le_self (sq_nonneg _) hpow1
    have hout_bound : ∫ x in (Metric.ball (0 : R4) 1)ᶜ, (u.toL2CLM x) ^ 2 / ‖x‖ ^ β ≤ ‖u‖ ^ 2 := by
      calc ∫ x in (Metric.ball (0 : R4) 1)ᶜ, (u.toL2CLM x) ^ 2 / ‖x‖ ^ β
          ≤ ∫ x in (Metric.ball (0 : R4) 1)ᶜ, (u.toL2CLM x) ^ 2 := by
            refine setIntegral_mono_on hout_int h2.integrableOn measurableSet_ball.compl
              fun x hx ↦ ?_
            rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
            exact div_le_self (sq_nonneg _) (Real.one_le_rpow hx hβ0)
        _ ≤ ∫ x : R4, (u.toL2CLM x) ^ 2 :=
            setIntegral_le_integral h2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        _ ≤ ‖u‖ ^ 2 := h2_integral_sq_le_norm_sq u
    let f : R4 → ℝ := fun x ↦ (u.toL2CLM x) ^ 2
    let g : R4 → ℝ := fun x ↦ ‖x‖ ^ (-β)
    have hf_memLp : MemLp f (ENNReal.ofReal t) (volume.restrict (Metric.ball (0 : R4) 1)) := by
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Metric.ball (0 : R4) 1)) :=
        (hmeas_u.pow 2).restrict
      have hf_int : Integrable (fun x : R4 ↦ |f x| ^ t)
          (volume.restrict (Metric.ball (0 : R4) 1)) := by
        refine h2t.integrableOn.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [f]
        rw [abs_of_nonneg (sq_nonneg (u.toL2CLM x)), ← sq_abs, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
      have ht_pos : 0 < t := by linarith
      have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht_pos).ne'
      refine (memLp_norm_rpow_iff hf_meas ht_ne0 ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.div_self ht_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
        ENNReal.toReal_ofReal ht_pos.le]
      simpa only [Real.norm_eq_abs] using hf_int
    have hg_memLp : MemLp g (ENNReal.ofReal t') (volume.restrict (Metric.ball (0 : R4) 1)) := by
      have hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : R4) 1)) :=
        (continuous_norm.measurable.pow_const (-β)).aestronglyMeasurable.restrict
      have hg_int : Integrable (fun x : R4 ↦ |g x| ^ t')
          (volume.restrict (Metric.ball (0 : R4) 1)) := by
        refine hrad_int.congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [g]
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
          ← Real.rpow_mul (norm_nonneg x), neg_mul]
      have ht'_pos : 0 < t' := by linarith
      have ht'_ne0 : ENNReal.ofReal t' ≠ 0 := (ENNReal.ofReal_pos.2 ht'_pos).ne'
      refine (memLp_norm_rpow_iff hg_meas ht'_ne0 ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.div_self ht'_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
        ENNReal.toReal_ofReal ht'_pos.le]
      simpa only [Real.norm_eq_abs] using hg_int
    have hfg_ae : (fun x : R4 ↦ f x * g x) =ᵐ[volume.restrict (Metric.ball (0 : R4) 1)]
        fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β := by
      have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) :=
        compl_mem_ae_iff.2 (measure_singleton (0 : R4))
      refine ae_restrict_of_ae (hne0.mono fun x hx ↦ ?_)
      dsimp only [f, g]
      rw [Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]
    have hconj_enn : (ENNReal.ofReal t).HolderConjugate (ENNReal.ofReal t') :=
      ENNReal.holderConjugate_iff.2 (by
        rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ht_conj.inv_add_inv_eq_one,
          ENNReal.ofReal_one])
    have hin_int : IntegrableOn (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β)
        (Metric.ball (0 : R4) 1) volume :=
      (hf_memLp.integrable_mul hg_memLp).congr hfg_ae
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg ht_conj
      (Eventually.of_forall fun x ↦ sq_nonneg (u.toL2CLM x))
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) (-β))
      hf_memLp hg_memLp
    rw [integral_congr_ae hfg_ae] at hcs
    have hf_rpow : ∫ x in Metric.ball (0 : R4) 1, f x ^ t ≤ Ct * ‖u‖ ^ (2 * t) := by
      calc ∫ x in Metric.ball (0 : R4) 1, f x ^ t
          = ∫ x in Metric.ball (0 : R4) 1, |u.toL2CLM x| ^ (2 * t) :=
            setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
              dsimp only [f]; rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
                Nat.cast_ofNat]
        _ ≤ ∫ x : R4, |u.toL2CLM x| ^ (2 * t) :=
            setIntegral_le_integral h2t
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ Ct * ‖u‖ ^ (2 * t) := hbound_t u
    have hg_rpow : ∫ x in Metric.ball (0 : R4) 1, g x ^ t' = Ib := by
      dsimp only [Ib]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
        dsimp only [g]; rw [← Real.rpow_mul (norm_nonneg x), neg_mul]
    have hin_bound : ∫ x in Metric.ball (0 : R4) 1, (u.toL2CLM x) ^ 2 / ‖x‖ ^ β ≤
        Ct ^ (1 / t) * (Ib + 1) ^ (1 / t') * ‖u‖ ^ 2 := by
      calc ∫ x in Metric.ball (0 : R4) 1, (u.toL2CLM x) ^ 2 / ‖x‖ ^ β
          ≤ (∫ x in Metric.ball (0 : R4) 1, f x ^ t) ^ (1 / t) *
              (∫ x in Metric.ball (0 : R4) 1, g x ^ t') ^ (1 / t') := hcs
        _ ≤ (Ct * ‖u‖ ^ (2 * t)) ^ (1 / t) * (Ib + 1) ^ (1 / t') := by
            rw [hg_rpow]
            gcongr
            linarith
        _ = Ct ^ (1 / t) * (Ib + 1) ^ (1 / t') * ‖u‖ ^ 2 := by
            rw [Real.mul_rpow hCt.le (Real.rpow_nonneg (norm_nonneg u) _),
              ← Real.rpow_mul (norm_nonneg u)]
            have hexp : 2 * t * (1 / t) = (2 : ℝ) := by field_simp
            rw [hexp, Real.rpow_two]
            ring
    have htot_int : Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R4) 1)]
      exact hin_int.union hout_int
    refine ⟨htot_int, ?_⟩
    rw [← integral_add_compl measurableSet_ball htot_int]
    linarith

/-- Global integrability of `u(x)² / ‖x‖^β` on `ℝ⁴` for `u ∈ H²(ℝ⁴)` and `0 ≤ β < 4`
(eq. (1.18)). -/
theorem integrable_sq_div_norm_rpow {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u : H2R4) :
    Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2 / ‖x‖ ^ β) volume :=
  ((exists_h2_integrable_and_integral_sq_div_norm_rpow_le hβ0 hβ4).choose_spec.2 u).1

/-- Singular weight inequality (eq. (1.18)): `∫ u(x)² / ‖x‖^β dx ≤ C ‖u‖_E²` for `0 ≤ β < 4`. -/
theorem exists_integral_sq_div_norm_rpow_le_energy_sq {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b,
      ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C₁, hC₁, hH2⟩ := exists_h2_integrable_and_integral_sq_div_norm_rpow_le hβ0 hβ4
  obtain ⟨C₂, hC₂, hEmb⟩ := exists_norm_toH2_le hab
  refine ⟨C₁ * C₂ ^ 2, by positivity, fun u ↦ ?_⟩
  calc ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β
      ≤ C₁ * ‖toH2 u‖ ^ 2 := (hH2 (toH2 u)).2
    _ ≤ C₁ * (C₂ * ‖u‖) ^ 2 := by
        gcongr
        exact hEmb u
    _ = (C₁ * C₂ ^ 2) * ‖u‖ ^ 2 := by ring

/-- Singular eigenvalue `λ_β` (eq. (1.17), line 262) for `0 ≤ β < 4`. -/
def singularEigenvalue (a b : R4 → ℝ) (β : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : EnergySpace a b, u ≠ 0 ∧
    r = ‖u‖ ^ 2 / ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β}

private theorem integral_sq_div_norm_rpow_pos_of_ne_zero {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    {u : EnergySpace a b} (hu : u ≠ 0) :
    0 < ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β := by
  have hint := integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 u)
  have hnonneg : 0 ≤ fun x : R4 ↦ ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β := fun x ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β)
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun heq ↦ hu ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg hnonneg hint).1 heq.symm
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  have hL2_ae : ((toH2 u).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
    filter_upwards [hae0, hne0] with x hx h0
    have hpow_ne : ‖x‖ ^ β ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) β).ne'
    have hsq0 : ((toH2 u).toL2CLM x) ^ 2 = 0 := (div_eq_zero_iff.1 hx).resolve_right hpow_ne
    exact sq_eq_zero_iff.1 hsq0
  have hL2_eq : (toH2 u).toL2CLM = 0 :=
    Lp.ext (ae_restrict_top_of_ae
      (hL2_ae.trans (EventuallyEq.symm (ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)))))
  have hH2_eq : toH2 u = 0 :=
    TauCeti.LaplacianH2Space.toL2CLM_injective (hL2_eq.trans (map_zero _).symm)
  exact EnergySpace.ext_toH2 (hH2_eq.trans (EnergySpace.toH2_zero hab).symm)

/-- Positivity `λ_β > 0` for all `0 ≤ β < 4` under `(A_1)`, `(A_2)` (`dim4-2.tex` line 279). -/
theorem singularEigenvalue_pos {a b : R4 → ℝ} (hab : WeightAssumptions a b) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) : 0 < singularEigenvalue a b β := by
  have : Nontrivial (EnergySpace a b) := EnergySpace.nontrivial hab
  obtain ⟨C, hC, hbound⟩ := exists_integral_sq_div_norm_rpow_le_energy_sq hab hβ0 hβ4
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : EnergySpace a b)
  let S : Set ℝ := {r : ℝ | ∃ u : EnergySpace a b, u ≠ 0 ∧
    r = ‖u‖ ^ 2 / ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β}
  have hne : S.Nonempty := ⟨_, ⟨u₀, hu₀, rfl⟩⟩
  have hlow : ∀ r ∈ S, C⁻¹ ≤ r := by
    rintro r ⟨u, hu, rfl⟩
    have hIpos := integral_sq_div_norm_rpow_pos_of_ne_zero hab hβ0 hβ4 hu
    have hIle := hbound u
    rw [le_div_iff₀ hIpos, inv_mul_le_iff₀ hC]
    exact hIle
  exact (inv_pos.2 hC).trans_le (le_csInf hne hlow)

/-- Variational characterization bound `∫ u² / ‖x‖^β dx ≤ λ_β⁻¹ ‖u‖_E²` (eq. (1.17)). -/
theorem integral_sq_div_norm_rpow_le_inv_singularEigenvalue {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (u : EnergySpace a b) :
    ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β ≤ (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    have hzero : ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
      rw [EnergySpace.toH2_zero hab, map_zero]
      exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hint0 : ∫ x : R4, ((toH2 (0 : EnergySpace a b)).toL2CLM x) ^ 2 / ‖x‖ ^ β = 0 := by
      have hzero_div :
          (fun x : R4 ↦ ((toH2 (0 : EnergySpace a b)).toL2CLM x) ^ 2 / ‖x‖ ^ β) =ᵐ[volume]
            fun _ ↦ (0 : ℝ) := by
        filter_upwards [hzero] with x hx
        rw [hx, Pi.zero_apply, zero_pow (by norm_num), zero_div]
      rw [integral_congr_ae hzero_div, integral_zero]
    rw [hint0, norm_zero]; simp
  · have hlam_pos := singularEigenvalue_pos hab hβ0 hβ4
    have hIpos := integral_sq_div_norm_rpow_pos_of_ne_zero hab hβ0 hβ4 hu
    let S : Set ℝ := {r : ℝ | ∃ w : EnergySpace a b, w ≠ 0 ∧
      r = ‖w‖ ^ 2 / ∫ x : R4, ((toH2 w).toL2CLM x) ^ 2 / ‖x‖ ^ β}
    have hbdd : BddBelow S := ⟨0, by
      rintro r ⟨w, _, rfl⟩
      exact div_nonneg (sq_nonneg _) (integral_nonneg fun x ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))⟩
    have hle : singularEigenvalue a b β ≤
        ‖u‖ ^ 2 / ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β :=
      csInf_le hbdd ⟨u, hu, rfl⟩
    rw [le_div_iff₀ hIpos] at hle
    calc ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β
        = (singularEigenvalue a b β)⁻¹ *
            (singularEigenvalue a b β * ∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]
      _ ≤ (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hlam_pos.le)

/-! ### Lemma 3.6: Compact embedding `EnergySpace a b ↪ L^q(ℝ⁴)` (`1 ≤ q < ∞`) -/

private theorem surjective_inclusionInDoubleDual_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let ψ : StrongDual ℝ H :=
    Φ.comp (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  set y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hy : (InnerProductSpace.toDual ℝ H) y = f :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply f
  rw [← hy]
  change ((InnerProductSpace.toDual ℝ H) y) ((InnerProductSpace.toDual ℝ H).symm ψ) =
    Φ ((InnerProductSpace.toDual ℝ H) y)
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  rfl

private theorem exists_cantor_diag_subseq {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)]
    (f : ∀ m, ℕ → X m)
    (hsub : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (y : X m) (η : ℕ → ℕ), StrictMono η ∧ Tendsto (fun k ↦ f m (ψ (η k))) atTop (𝓝 y)) :
    ∃ (y : ∀ m, X m) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ m, Tendsto (fun k ↦ f m (φ k)) atTop (𝓝 (y m)) := by
  let step : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      Σ' (y : X m) (η : ℕ → ℕ), StrictMono η ∧ Tendsto (fun k ↦ f m (ψ (η k))) atTop (𝓝 y) :=
    fun m ψ hψ ↦
      ⟨(hsub m ψ hψ).choose, (hsub m ψ hψ).choose_spec.choose,
        (hsub m ψ hψ).choose_spec.choose_spec⟩
  let build : (m : ℕ) →
      Σ' (y : X m) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun k ↦ f m (ψ k)) atTop (𝓝 y) :=
    Nat.rec
      (let s := step 0 id strictMono_id
       ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩)
      (fun m prev ↦
       let s := step (m + 1) prev.2.1 prev.2.2.1
       ⟨s.1, prev.2.1 ∘ s.2.1, prev.2.2.1.comp s.2.2.1, s.2.2.2⟩)
  have htail : ∀ (m d : ℕ), ∃ η : ℕ → ℕ,
      StrictMono η ∧ (build (m + d)).2.1 = (build m).2.1 ∘ η := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
        obtain ⟨η, hη, heq⟩ := ih
        let s := step (m + d + 1) (build (m + d)).2.1 (build (m + d)).2.2.1
        refine ⟨η ∘ s.2.1, hη.comp s.2.2.1, ?_⟩
        change (build (m + d)).2.1 ∘ s.2.1 = (build m).2.1 ∘ (η ∘ s.2.1)
        exact congrArg (· ∘ s.2.1) heq
  let φ : ℕ → ℕ := fun k ↦ (build k).2.1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨η, hη, heq⟩ := htail k 1
    have h1 : φ (k + 1) = (build k).2.1 (η (k + 1)) := by
      dsimp only [φ]; rw [heq]; rfl
    rw [h1]
    exact (build k).2.2.1 (lt_of_lt_of_le (Nat.lt_succ_self k) (hη.id_le (k + 1)))
  refine ⟨fun m ↦ (build m).1, φ, hφ_mono, fun m ↦ ?_⟩
  have hshift : Tendsto (fun j ↦ f m (φ (j + m))) atTop (𝓝 (build m).1) := by
    let α : ℕ → ℕ := fun j ↦ (htail m j).choose (j + m)
    have hα_tendsto : Tendsto α atTop atTop := by
      refine tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun j hj ↦ ?_⟩
      exact hj.trans ((Nat.le_add_right j m).trans ((htail m j).choose_spec.1.id_le (j + m)))
    refine ((build m).2.2.2.comp hα_tendsto).congr fun j ↦ ?_
    dsimp only [φ, α, Function.comp_apply]
    have hcongr : ∀ {a b : ℕ}, a = b → (build a).2.1 = (build b).2.1 := by
      rintro a _ rfl; rfl
    have heq_at := congrFun (htail m j).choose_spec.2 (j + m)
    dsimp only [Function.comp_apply] at heq_at
    rw [← heq_at, congrFun (hcongr (Nat.add_comm m j)) (j + m)]
  exact (tendsto_add_atTop_iff_nat m).1 hshift

private theorem tendsto_setIntegral_compl_ball_inv_b {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    Tendsto (fun m : ℕ ↦ ∫ x in (Metric.ball (0 : R4) ((m : ℝ) + 1))ᶜ, (b x)⁻¹)
      atTop (𝓝 0) := by
  have hint := hab.integrable_inv_b
  let F : ℕ → R4 → ℝ := fun m ↦ (Metric.ball (0 : R4) ((m : ℝ) + 1)).indicator fun x ↦ (b x)⁻¹
  have hF_lim : Tendsto (fun m ↦ ∫ x : R4, F m x) atTop (𝓝 (∫ x : R4, (b x)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ (b x)⁻¹)
      (Eventually.of_forall fun m ↦ hint.aestronglyMeasurable.indicator measurableSet_ball)
      (Eventually.of_forall fun m ↦ Eventually.of_forall fun x ↦ ?_)
      hint (Eventually.of_forall fun x ↦ ?_)
    · dsimp only [F]
      rw [Real.norm_of_nonneg (indicator_nonneg (fun y _ ↦ inv_nonneg.2 (hab.nonneg_b y)) x)]
      by_cases hx : x ∈ Metric.ball (0 : R4) ((m : ℝ) + 1)
      · simp [hx]
      · simp [hx, inv_nonneg.2 (hab.nonneg_b x)]
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ ?_
      have hx_ball : x ∈ Metric.ball (0 : R4) ((m : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        have hm_cast : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
        linarith
      exact indicator_of_mem hx_ball _
  have hcompl_eq : ∀ m : ℕ,
      ∫ x in (Metric.ball (0 : R4) ((m : ℝ) + 1))ᶜ, (b x)⁻¹ =
        (∫ x : R4, (b x)⁻¹) - ∫ x : R4, F m x := fun m ↦ by
    have hball_m : MeasurableSet (Metric.ball (0 : R4) ((m : ℝ) + 1)) := measurableSet_ball
    have hsplit := integral_add_compl hball_m hint
    have hind : ∫ x : R4, F m x = ∫ x in Metric.ball (0 : R4) ((m : ℝ) + 1), (b x)⁻¹ :=
      integral_indicator hball_m
    linarith [hsplit, hind]
  simp_rw [hcompl_eq]
  have h0 : Tendsto (fun m : ℕ ↦ (∫ x : R4, (b x)⁻¹) - ∫ x : R4, F m x) atTop
      (𝓝 ((∫ x : R4, (b x)⁻¹) - ∫ x : R4, (b x)⁻¹)) :=
    (tendsto_const_nhds (x := ∫ x : R4, (b x)⁻¹)).sub hF_lim
  simpa only [sub_self] using h0

private theorem tendsto_apply_eq_of_weak_tendsto {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℝ] H₂) {u : ℕ → H₁} {u₀ : H₁} {g : H₂}
    (hweak : ∀ v : H₁, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ))
    (hstrong : Tendsto (fun k ↦ T (u k)) atTop (𝓝 g)) :
    g = T u₀ := by
  refine ext_inner_left ℝ fun w ↦ ?_
  let ℓ : StrongDual ℝ H₂ := InnerProductSpace.toDual ℝ H₂ w
  have h1 : Tendsto (fun k ↦ ℓ (T (u k))) atTop (𝓝 (ℓ g)) :=
    (ℓ.continuous.tendsto g).comp hstrong
  have h2 : Tendsto (fun k ↦ ℓ (T (u k))) atTop (𝓝 (ℓ (T u₀))) := by
    let ψ : StrongDual ℝ H₁ := ℓ.comp T
    let v : H₁ := (InnerProductSpace.toDual ℝ H₁).symm ψ
    have hv : ∀ z : H₁, ⟪z, v⟫_ℝ = ℓ (T z) := fun z ↦ by
      change ⟪z, v⟫_ℝ = ψ z
      rw [← (InnerProductSpace.toDual ℝ H₁).apply_symm_apply ψ,
        InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simpa only [hv] using hweak v
  have heq := tendsto_nhds_unique h1 h2
  dsimp only [ℓ] at heq
  rwa [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply] at heq

private theorem energySpace_setIntegral_ball_L1_tendsto {a b : R4 → ℝ}
    {U : Set R4} (hU : MeasurableSet U) (hU_fin : volume U < ⊤)
    (L : EnergySpace a b →L[ℝ] Lp ℝ 2 (volume.restrict U))
    (hL_ae : ∀ z : EnergySpace a b,
      (L z : R4 → ℝ) =ᵐ[volume.restrict U] ((toH2 z).toL2CLM : R4 → ℝ))
    {w : ℕ → EnergySpace a b} (hL_lim : Tendsto (fun k ↦ L (w k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in U, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
  have hbound : ∀ k,
      ∫ x in U, |((toH2 (w k)).toL2CLM : R4 → ℝ) x| ≤ √(volume.real U) * ‖L (w k)‖ := by
    intro k
    let r_k : Lp ℝ 2 (volume.restrict U) := L (w k)
    have hae_d :
        (fun x : R4 ↦ |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) =ᵐ[volume.restrict U]
          fun x : R4 ↦ |(r_k : R4 → ℝ) x| := by
      filter_upwards [hL_ae (w k)] with x hx
      rw [hx]
    rw [MeasureTheory.integral_congr_ae hae_d]
    have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have h1_memLp : MemLp (fun _ : R4 ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict U) :=
      memLp_const 1
    have hd_memLp : MemLp (fun x : R4 ↦ |(r_k : R4 → ℝ) x|) (ENNReal.ofReal 2)
        (volume.restrict U) := by
      simpa using (Lp.memLp r_k).norm
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      h1_memLp hd_memLp
    simp only [one_mul] at hcs
    have h1_int : (∫ x in U, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √(volume.real U) := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      simp [Measure.real]
    have hd_int : (∫ x in U, |(r_k : R4 → ℝ) x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖r_k‖ := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : ∫ x in U, |(r_k : R4 → ℝ) x| ^ (2 : ℝ) = ‖r_k‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial, Real.rpow_two, sq_abs, sq]
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    calc ∫ x in U, |(r_k : R4 → ℝ) x|
        ≤ (∫ x in U, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫ x in U, |(r_k : R4 → ℝ) x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
      _ = √(volume.real U) * ‖r_k‖ := by rw [h1_int, hd_int]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [norm_zero, mul_zero] using
      (tendsto_const_nhds (x := √(volume.real U))).mul hL_lim.norm)
    (fun k ↦ setIntegral_nonneg hU fun _ _ ↦ abs_nonneg _) hbound

private theorem energySpace_global_Lq_tendsto_of_L1_tendsto {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {w : ℕ → EnergySpace a b} {B : ℝ}
    (hw_bdd : ∀ k, ‖w k‖ ≤ B)
    (hL1 : Tendsto (fun k ↦ ∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0))
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun k ↦ ∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x| ^ q) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simpa only [Real.rpow_one] using hL1
  · obtain ⟨Cq, hCq, hbound_q⟩ :=
      exists_energySpace_integral_abs_rpow_le_of_one_le hab (by linarith : 1 ≤ 2 * q - 1)
    let Bq : ℝ := Cq * B ^ (2 * q - 1)
    have hbound : ∀ k : ℕ,
        ∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x| ^ q ≤
          √(∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) * √Bq := by
      intro k
      let g_fn : R4 → ℝ := fun x ↦ ((toH2 (w k)).toL2CLM : R4 → ℝ) x
      let f : R4 → ℝ := fun x ↦ |g_fn x| ^ (1 / 2 : ℝ)
      let g : R4 → ℝ := fun x ↦ |g_fn x| ^ (q - 1 / 2 : ℝ)
      have hg_int1 : Integrable (fun x : R4 ↦ |g_fn x|) volume :=
        (energySpace_integrable_abs_and_bound hab (w k)).1
      have hf_meas : AEStronglyMeasurable f volume :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
          hg_int1.aestronglyMeasurable
      have hf_memLp : MemLp f (ENNReal.ofReal 2) volume := by
        have h2 : MemLp f 2 volume := by
          refine (memLp_two_iff_integrable_sq_norm hf_meas).2 (hg_int1.congr
            (Eventually.of_forall fun x ↦ ?_))
          dsimp only [f]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
          norm_num
        simpa using h2
      have hg_int2 : Integrable (fun x : R4 ↦ |g_fn x| ^ (2 * q - 1)) volume := by
        have hm := (energySpace_memLp_of_one_le hab (by linarith : 1 ≤ 2 * q - 1)
          (w k)).integrable_norm_rpow (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
        simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * q - 1)] using hm
      have hg_meas : AEStronglyMeasurable g volume :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
          hg_int1.aestronglyMeasurable
      have hg_memLp : MemLp g (ENNReal.ofReal 2) volume := by
        have h2 : MemLp g 2 volume := by
          refine (memLp_two_iff_integrable_sq_norm hg_meas).2 (hg_int2.congr
            (Eventually.of_forall fun x ↦ ?_))
          dsimp only [g]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
          congr 1; ring
        simpa using h2
      have hfg : (fun x : R4 ↦ f x * g x) = fun x : R4 ↦ |g_fn x| ^ q := by
        funext x; dsimp only [f, g]
        rcases eq_or_lt_of_le (abs_nonneg (g_fn x)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_add hpos]; congr 1; ring
      have hconj : Real.HolderConjugate 2 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hf_memLp hg_memLp
      rw [hfg] at hcs
      have hsq_f : (∫ x : R4, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √(∫ x : R4, |g_fn x|) := by
        rw [← Real.sqrt_eq_rpow]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [f]; rw [Real.rpow_two, ← Real.rpow_natCast,
          ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]; norm_num
      have hsq_g : (∫ x : R4, g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ √Bq := by
        rw [← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_sqrt ?_
        have heq_g : ∫ x : R4, g x ^ (2 : ℝ) = ∫ x : R4, |g_fn x| ^ (2 * q - 1) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [g]
          rw [Real.rpow_two, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
          congr 1; ring
        rw [heq_g]
        exact (hbound_q (w k)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hw_bdd k)
            (by linarith)) hCq.le)
      have hg_nonneg : 0 ≤ (∫ x : R4, g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) _
      calc ∫ x : R4, |g_fn x| ^ q
          ≤ (∫ x : R4, f x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫ x : R4, g x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
        _ ≤ √(∫ x : R4, |g_fn x|) * √Bq :=
            mul_le_mul hsq_f.le hsq_g hg_nonneg (Real.sqrt_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.tendsto 0).comp hL1).mul_const √Bq)
      (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hbound

private theorem energySpace_weak_subseq {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {u : ℕ → EnergySpace a b} {M : ℝ} (hM : 0 ≤ M) (huM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : EnergySpace a b) (φ : ℕ → ℕ), StrictMono φ ∧ ‖u₀‖ ≤ M ∧
      ∀ v : EnergySpace a b, Tendsto (fun n ↦ ⟪u (φ n), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  have hsurj := surjective_inclusionInDoubleDual_hilbert (EnergySpace a b)
  obtain ⟨w₀, ⟨u₀, -, rfl⟩, φ₁, hφ₁_mono, hφ₁_weak⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hsurj (0 : EnergySpace a b) M))
      (fun n ↦ ⟨u n, mem_closedBall_zero_iff.2 (huM n), rfl⟩)
  have hweak₁ : ∀ v : EnergySpace a b,
      Tendsto (fun n ↦ ⟪u (φ₁ n), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := by
    intro v
    let fv : WeakSpace ℝ (EnergySpace a b) → ℝ :=
      fun w ↦ ((InnerProductSpace.toDual ℝ (EnergySpace a b)) v)
        ((toWeakSpace ℝ (EnergySpace a b)).symm w)
    have hfv_cont : Continuous fv :=
      WeakBilin.eval_continuous (topDualPairing ℝ (EnergySpace a b)).flip
        ((InnerProductSpace.toDual ℝ (EnergySpace a b)) v)
    have hlim := (hfv_cont.tendsto (toWeakSpace ℝ (EnergySpace a b) u₀)).comp hφ₁_weak
    have hlim_eq : fv (toWeakSpace ℝ (EnergySpace a b) u₀) = ⟪u₀, v⟫_ℝ := by
      change ((InnerProductSpace.toDual ℝ (EnergySpace a b)) v) u₀ = ⟪u₀, v⟫_ℝ
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    refine (hlim.mono_right (le_of_eq (congrArg 𝓝 hlim_eq))).congr fun n ↦ ?_
    change ((InnerProductSpace.toDual ℝ (EnergySpace a b)) v) (u (φ₁ n)) = ⟪u (φ₁ n), v⟫_ℝ
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hu₀_norm : ‖u₀‖ ≤ M := by
    by_cases hu₀0 : u₀ = 0
    · rw [hu₀0, norm_zero]; exact hM
    · have hpos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀0
      have hlim_inner : Tendsto (fun n ↦ ⟪u (φ₁ n), u₀⟫_ℝ) atTop (𝓝 (‖u₀‖ ^ 2)) := by
        simpa only [real_inner_self_eq_norm_sq] using hweak₁ u₀
      have hle_inner : ∀ n, ⟪u (φ₁ n), u₀⟫_ℝ ≤ M * ‖u₀‖ := fun n ↦
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (huM _) (norm_nonneg u₀))
      have hsq_le : ‖u₀‖ ^ 2 ≤ M * ‖u₀‖ := le_of_tendsto' hlim_inner hle_inner
      nlinarith
  exact ⟨u₀, φ₁, hφ₁_mono, hu₀_norm, hweak₁⟩

private def ballOpens (m : ℕ) : Opens R4 :=
  ⟨Metric.ball (0 : R4) ((m : ℝ) + 1), Metric.isOpen_ball⟩

private def energyToW12CLM {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    EnergySpace a b →L[ℝ] TauCeti.W1p (volume : Measure R4) ⊤ 2 :=
  (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := ⊤) (p := 2) 1).comp
    ((TauCeti.LaplacianH2Space.toWkpCLE (E := R4)).toContinuousLinearMap.comp (toH2CLM hab))

private def energyRestBallCLM {a b : R4 → ℝ} (hab : WeightAssumptions a b) (m : ℕ) :
    EnergySpace a b →L[ℝ] Lp ℝ 2 (volume.restrict ((ballOpens m : Opens R4) : Set R4)) :=
  ((TauCeti.W1p.valueL (mu := volume) (Omega := ballOpens m) (p := 2)).comp
    (TauCeti.W1p.restrictL (subset_univ _))).comp (energyToW12CLM hab)

private theorem isCompactOperator_energyRestBallCLM {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (m : ℕ) : IsCompactOperator (energyRestBallCLM hab m) := by
  have hcl_cpt : IsCompact (closure ((ballOpens m : Opens R4) : Set R4)) :=
    (isCompact_closedBall (0 : R4) ((m : ℝ) + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  exact (TauCeti.W1p.isCompactOperator_valueL_restrictL (mu := volume) (Omega := ⊤)
    (V := ballOpens m) (p := 2) hcl_cpt (subset_univ _)).comp_clm (energyToW12CLM hab)

private theorem energyRestBallCLM_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (m : ℕ)
    (z : EnergySpace a b) :
    (energyRestBallCLM hab m z : R4 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : R4) ((m : ℝ) + 1))]
      ((toH2 z).toL2CLM : R4 → ℝ) := by
  have h1 := TauCeti.W1p.value_restrictL_ae (mu := volume) (Omega := ⊤) (U := ballOpens m) (p := 2)
    (subset_univ _) (energyToW12CLM hab z)
  have h1' : (energyRestBallCLM hab m z : R4 → ℝ) =ᵐ[volume.restrict ((ballOpens m : Opens R4) :
      Set R4)] (TauCeti.W1p.value (energyToW12CLM hab z) : R4 → ℝ) := by
    have hval : energyRestBallCLM hab m z =
        TauCeti.W1p.value (TauCeti.W1p.restrictL (subset_univ _) (energyToW12CLM hab z)) :=
      TauCeti.W1p.valueL_apply _
    rw [hval]
    exact h1
  have h2_eq : TauCeti.W1p.value (energyToW12CLM hab z) = (toH2 z).toL2CLM := by
    dsimp only [energyToW12CLM, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.value_firstOrder,
      ContinuousLinearEquiv.coe_coe, TauCeti.LaplacianH2Space.toWkpCLE_apply,
      toH2CLM_apply hab, TauCeti.LaplacianH2Space.toL2CLM_apply]
  exact h1'.trans (h2_eq ▸ EventuallyEq.rfl)

private theorem energySpace_global_L1_tendsto_of_balls {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {w : ℕ → EnergySpace a b} {B : ℝ} (hB : 0 ≤ B)
    (hw_bdd : ∀ k, ‖w k‖ ≤ B)
    (hball : ∀ m : ℕ, Tendsto (fun k ↦ ∫ x in Metric.ball (0 : R4) ((m : ℝ) + 1),
      |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto
      (fun m : ℕ ↦ √(∫ x in (Metric.ball (0 : R4) ((m : ℝ) + 1))ᶜ, (b x)⁻¹) * B)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).comp
        (tendsto_setIntegral_compl_ball_inv_b hab)).mul_const B
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 htail_lim (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB)] at hm
  have hev := Metric.tendsto_nhds.1 (hball m) (ε / 2) (half_pos hε)
  refine hev.mono fun k hk ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ abs_nonneg _)] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hout_le : ∫ x in (Metric.ball (0 : R4) ((m : ℝ) + 1))ᶜ,
      |((toH2 (w k)).toL2CLM : R4 → ℝ) x| ≤
        √(∫ x in (Metric.ball (0 : R4) ((m : ℝ) + 1))ᶜ, (b x)⁻¹) * B :=
    (energySpace_setIntegral_abs_le hab measurableSet_ball.compl (w k)).2.trans
      (mul_le_mul_of_nonneg_left (hw_bdd k) (Real.sqrt_nonneg _))
  rw [← integral_add_compl measurableSet_ball (energySpace_integrable_abs_and_bound hab (w k)).1]
  linarith

private theorem cantor_compact_op_subseq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : ℕ → Type*}
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)] [∀ m, CompleteSpace (F m)]
    (T : ∀ m, E →L[ℝ] F m) (hT_cpt : ∀ m, IsCompactOperator (T m))
    {u : ℕ → E} {u₀ : E} {M : ℝ} (huM : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ v : E, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m : ℕ, Tendsto (fun k ↦ T m (u (φ k) - u₀)) atTop (𝓝 0) := by
  obtain ⟨g_lim, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
    exists_cantor_diag_subseq (fun m k ↦ T m (u k)) fun m ψ hψ ↦ by
      have hK_img : IsCompact (closure (T m '' Metric.closedBall (0 : E) M)) :=
        (hT_cpt m).isCompact_closure_image_closedBall M
      obtain ⟨y, -, η, hη, hlim⟩ := hK_img.isSeqCompact fun k ↦
        subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (huM (ψ k))))
      exact ⟨y, η, hη, hlim⟩
  have hg_eq_u₀ : ∀ m : ℕ, g_lim m = T m u₀ := fun m ↦
    tendsto_apply_eq_of_weak_tendsto (T m)
      (fun v ↦ (hweak v).comp hφ₂_mono.tendsto_atTop) (hφ₂_lim m)
  refine ⟨φ₂, hφ₂_mono, fun m ↦ ?_⟩
  have h1 := (hφ₂_lim m).sub (tendsto_const_nhds (x := T m u₀))
  rw [hg_eq_u₀ m, sub_self] at h1
  exact h1.congr fun k ↦ (map_sub (T m) _ _).symm

private theorem energySpace_cantor_ball_L1_subseq {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {u : ℕ → EnergySpace a b} {u₀ : EnergySpace a b} {M : ℝ} (huM : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ v : EnergySpace a b, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m : ℕ, Tendsto (fun k ↦ ∫ x in Metric.ball (0 : R4) ((m : ℝ) + 1),
        |((toH2 (u (φ k) - u₀)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0) := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  obtain ⟨φ₂, hφ₂_mono, hφ₂_diff⟩ := cantor_compact_op_subseq (energyRestBallCLM hab)
    (isCompactOperator_energyRestBallCLM hab) huM hweak
  exact ⟨φ₂, hφ₂_mono, fun m ↦ energySpace_setIntegral_ball_L1_tendsto measurableSet_ball
    measure_ball_lt_top (energyRestBallCLM hab m) (energyRestBallCLM_ae hab m) (hφ₂_diff m)⟩

/-- **Lemma 3.6** (`dim4-2.tex` lines 885–931): under `(A_1)` and `(A_2)`, `EnergySpace a b` embeds
compactly into `L^q(ℝ⁴)` for every `1 ≤ q < ∞`. -/
theorem lemma_3_6_compact_embedding {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {u : ℕ → EnergySpace a b} {C : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ C) :
    ∃ (u₀ : EnergySpace a b) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ v : EnergySpace a b,
        Filter.Tendsto (fun k ↦ ⟪u (φ k), v⟫_ℝ) Filter.atTop (nhds ⟪u₀, v⟫_ℝ)) ∧
      (∀ {q : ℝ}, 1 ≤ q →
        Filter.Tendsto
          (fun k ↦ ∫ x : R4, |((toH2 (u (φ k))).toL2CLM x - (toH2 u₀).toL2CLM x)| ^ q)
          Filter.atTop (nhds 0)) ∧
      (∀ᵐ x ∂volume,
        Filter.Tendsto (fun k ↦ (toH2 (u (φ k))).toL2CLM x) Filter.atTop
          (nhds ((toH2 u₀).toL2CLM x))) := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have huM : ∀ n, ‖u n‖ ≤ M := fun n ↦ (hbdd n).trans (le_max_left _ _)
  obtain ⟨u₀, φ₁, hφ₁_mono, hu₀_norm, hweak₁⟩ := energySpace_weak_subseq hab hM huM
  obtain ⟨φ₂, hφ₂_mono, hball_L1⟩ :=
    energySpace_cantor_ball_L1_subseq hab (fun k ↦ huM (φ₁ k)) hweak₁
  let w : ℕ → EnergySpace a b := fun k ↦ u (φ₁ (φ₂ k)) - u₀
  have hw_norm_le : ∀ k : ℕ, ‖w k‖ ≤ 2 * M := fun k ↦ by
    calc ‖w k‖ ≤ ‖u (φ₁ (φ₂ k))‖ + ‖u₀‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (huM _) hu₀_norm
      _ = 2 * M := by ring
  have hglobal_L1 :
      Tendsto (fun k ↦ ∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) atTop (𝓝 0) :=
    energySpace_global_L1_tendsto_of_balls hab (by positivity) hw_norm_le hball_L1
  have hd_ae_diff : ∀ k : ℕ,
      (fun x : R4 ↦ ((toH2 (u (φ₁ (φ₂ k)))).toL2CLM : R4 → ℝ) x -
          ((toH2 u₀).toL2CLM : R4 → ℝ) x) =ᵐ[volume]
        ((toH2 (w k)).toL2CLM : R4 → ℝ) := fun k ↦ by
    dsimp only [w]
    rw [EnergySpace.toH2_sub hab, map_sub]
    exact EventuallyEq.symm (ae_of_restrict_top (Lp.coeFn_sub (toH2 (u (φ₁ (φ₂ k)))).toL2CLM
      (toH2 u₀).toL2CLM))
  have hglobal_Lq : ∀ {q : ℝ}, 1 ≤ q →
      Tendsto (fun k ↦ ∫ x : R4,
          |((toH2 (u (φ₁ (φ₂ k)))).toL2CLM : R4 → ℝ) x - ((toH2 u₀).toL2CLM : R4 → ℝ) x| ^ q)
        atTop (𝓝 0) := fun {q} hq ↦ by
    refine (energySpace_global_Lq_tendsto_of_L1_tendsto hab hw_norm_le hglobal_L1 hq).congr
      fun k ↦ integral_congr_ae ((hd_ae_diff k).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [← hx])
  have heLp_L1 :
      Tendsto (fun k ↦ eLpNorm ((toH2 (w k)).toL2CLM : R4 → ℝ) 1 volume) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, eLpNorm ((toH2 (w k)).toL2CLM : R4 → ℝ) 1 volume =
        ENNReal.ofReal (∫ x : R4, |((toH2 (w k)).toL2CLM : R4 → ℝ) x|) := fun k ↦ by
      have hw_int : Integrable ((toH2 (w k)).toL2CLM : R4 → ℝ) volume :=
        (integrable_norm_iff
          (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))).1
          ((energySpace_integrable_abs_and_bound hab (w k)).1.congr
            (Eventually.of_forall fun _ ↦ (Real.norm_eq_abs _).symm))
      rw [eLpNorm_one_eq_lintegral_eNorm hw_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hw_int]
      simp only [Real.norm_eq_abs]
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hglobal_L1
  obtain ⟨φ₃, hφ₃_mono, hφ₃_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k ↦ ((toH2 (w k)).toL2CLM : R4 → ℝ))
      (g := 0) one_ne_zero (by simpa only [sub_zero] using heLp_L1)).exists_seq_tendsto_ae
  refine ⟨u₀, φ₁ ∘ φ₂ ∘ φ₃, hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono),
    fun v ↦ ((hweak₁ v).comp hφ₂_mono.tendsto_atTop).comp hφ₃_mono.tendsto_atTop,
    fun hq ↦ (hglobal_Lq hq).comp hφ₃_mono.tendsto_atTop, ?_⟩
  filter_upwards [hφ₃_ae, ae_all_iff.2 fun j ↦ hd_ae_diff (φ₃ j)] with x hx hdx
  simpa only [Function.comp_apply, Pi.zero_apply, sub_add_cancel, zero_add] using
    (hx.congr fun j ↦ (hdx j).symm).add_const (((toH2 u₀).toL2CLM : R4 → ℝ) x)

end Papers.arxiv_1105_1528

end
