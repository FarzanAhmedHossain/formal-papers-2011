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

public import Papers.arxiv_1105_1528.AdamsTheorems
public import Papers.arxiv_1105_1528.SobolevEmbeddings

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Singular Adams Inequality, Sharpness, and Uniform Exponential `L^q` Estimates

Formalizes `Theorem 1.1`, supercritical blowup sharpness for `Theorem 1.1`, `Theorem 1.2`, and
`Theorem A`, and the Section-3 uniform exponential `L^q` bounds from Yunyan Yang, *Adams type
inequalities and related elliptic partial differential equations in dimension four*
(`arXiv:1105.1528v1`).

## Main declarations
- `theorem_1_1_integrable`, `theorem_1_1_integrable_of_real`, `theorem_1_1_bound`
  (`Theorem 1.1`, eqs. (1.10)–(1.11)): singular integrability for all `α : ℝ`
  and uniform boundedness for `α < 32π²(1 - β/4)`.
- `theorem_1_1_sharp`, `theorem_1_2_sharp`, `theorem_A_sharp`: supercritical blowup (`+∞`
  supremum) for `α > 32π²(1 - β/4)` (`Theorem 1.1`) and `α > 32π²` (`Theorem 1.2`, `Theorem A`).
- `integrable_exp_sq_sub_one_rpow`, `exists_integral_exp_sq_sub_one_rpow_le_of_tendsto`,
  `exists_energySpace_exp_div_norm_rpow_memLp_bound`, `exists_energySpace_exp_div_norm_rpow_bound`:
  uniform `L^q` exponential estimates on convergent sequences and subcritical balls in `E`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 171–172,
185–195, 210–211, 459–466, 505–525, and 574–581).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open Filter MeasureTheory Metric Module Set TopologicalSpace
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

private theorem integrable_of_restrict_top {f : R4 → ℝ}
    (h : Integrable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    Integrable f volume := by rwa [volume_restrict_top_eq] at h

private theorem aestronglyMeasurable_exp_sub_one (α : ℝ) (u : H2R4) :
    AEStronglyMeasurable (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume :=
  ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
    continuous_const).comp_aestronglyMeasurable
    (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))

private theorem aestronglyMeasurable_exp_sub_one_div_norm_rpow (α β : ℝ) (u : H2R4) :
    AEStronglyMeasurable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
      volume := by
  simp only [div_eq_mul_inv]
  exact (aestronglyMeasurable_exp_sub_one α u).mul
    (continuous_norm.measurable.pow_const β).inv.aestronglyMeasurable

/-! ### Theorem 1.1 (Singular Adams-type inequality on `ℝ⁴`) -/

private theorem integrable_exp_sub_one_div_norm_rpow_of_bound {β α : ℝ} (hβ0 : 0 ≤ β)
    (hα : 0 < α) {p : ℝ} (hp : 1 < p) (hβq : β * (p / (p - 1)) < 4)
    {u : H2R4} {C₀ : ℝ}
    (hintp : Integrable (fun x : R4 ↦ Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1) volume)
    (hbdp : ∫ x : R4, (Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1) ≤ C₀) :
    Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume ∧
      ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤
        C₀ + C₀ ^ (1 / p) *
          (∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * (p / (p - 1))))) ^ (1 / (p / (p - 1))) := by
  let q : ℝ := p / (p - 1)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div (sub_pos.2 hp)]; linarith
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.2 ⟨hp, by
    dsimp only [q]; rw [inv_div]; field_simp; ring⟩
  have hrad_int : IntegrableOn (fun x : R4 ↦ ‖x‖ ^ (-(β * q))) (Metric.ball (0 : R4) 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  have hmeas_exp : AEStronglyMeasurable
      (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume :=
    aestronglyMeasurable_exp_sub_one α u
  have hmeas_div : AEStronglyMeasurable
      (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume :=
    aestronglyMeasurable_exp_sub_one_div_norm_rpow α β u
  have hexp_le_p : ∀ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) ^ p ≤
      Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1 := fun x ↦ by
    have h1 := lemma_2_1_exp hp.le (Real.sqrt α * u.toL2CLM x)
    have hsq : (Real.sqrt α * u.toL2CLM x) ^ 2 = α * (u.toL2CLM x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le]
    rwa [hsq, ← mul_assoc, mul_comm p α] at h1
  have hexp_le_self : ∀ x : R4, Real.exp (α * (u.toL2CLM x) ^ 2) - 1 ≤
      Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1 := fun x ↦ by
    have : α * (u.toL2CLM x) ^ 2 ≤ α * p * (u.toL2CLM x) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hα.le hp.le) (sq_nonneg _)
    linarith [Real.exp_le_exp.2 this]
  have hint_exp_p :
      Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) ^ p) volume := by
    have hmeas_p : AEStronglyMeasurable
        (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) ^ p) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable hmeas_exp
    refine hintp.mono' hmeas_p (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) p)]
    exact hexp_le_p x
  have hint_exp_self : Integrable (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume := by
    refine hintp.mono' hmeas_exp (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
    exact hexp_le_self x
  have hout_int : IntegrableOn (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
      (Metric.ball (0 : R4) 1)ᶜ volume := by
    refine hint_exp_self.integrableOn.mono' hmeas_div.restrict ?_
    refine (ae_restrict_mem measurableSet_ball.compl).mono fun x hx ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (Real.rpow_nonneg (norm_nonneg x) β))]
    exact div_le_self (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.one_le_rpow hx hβ0)
  have hout_bound : ∫ x in (Metric.ball (0 : R4) 1)ᶜ,
      (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤ C₀ := by
    calc ∫ x in (Metric.ball (0 : R4) 1)ᶜ,
          (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β
        ≤ ∫ x in (Metric.ball (0 : R4) 1)ᶜ, Real.exp (α * (u.toL2CLM x) ^ 2) - 1 := by
          refine setIntegral_mono_on hout_int hint_exp_self.integrableOn
            measurableSet_ball.compl fun x hx ↦ ?_
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
          exact div_le_self (sub_nonneg.2 (Real.one_le_exp (by positivity)))
            (Real.one_le_rpow hx hβ0)
      _ ≤ ∫ x : R4, Real.exp (α * (u.toL2CLM x) ^ 2) - 1 :=
          setIntegral_le_integral hint_exp_self
            (.of_forall fun _ ↦ sub_nonneg.2 (Real.one_le_exp (by positivity)))
      _ ≤ ∫ x : R4, Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1 :=
          integral_mono hint_exp_self hintp hexp_le_self
      _ ≤ C₀ := hbdp
  let f : R4 → ℝ := fun x ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1
  let g : R4 → ℝ := fun x ↦ ‖x‖ ^ (-β)
  have hf_memLp : MemLp f (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : R4) 1)) := by
    have hf_int :
        Integrable (fun x : R4 ↦ |f x| ^ p) (volume.restrict (Metric.ball (0 : R4) 1)) := by
      refine hint_exp_p.integrableOn.congr (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
    refine (memLp_norm_rpow_iff hmeas_exp.restrict hp_ne0 ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.div_self hp_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal hp_pos.le]
    simpa only [Real.norm_eq_abs] using hf_int
  have hg_memLp : MemLp g (ENNReal.ofReal q) (volume.restrict (Metric.ball (0 : R4) 1)) := by
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : R4) 1)) :=
      (continuous_norm.measurable.pow_const (-β)).aestronglyMeasurable.restrict
    have hg_int :
        Integrable (fun x : R4 ↦ |g x| ^ q) (volume.restrict (Metric.ball (0 : R4) 1)) := by
      refine hrad_int.congr (.of_forall fun x ↦ ?_)
      dsimp only [g]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← Real.rpow_mul (norm_nonneg x),
        neg_mul]
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans hq_gt1)).ne'
    refine (memLp_norm_rpow_iff hg_meas hq_ne0 ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.div_self hq_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal (zero_le_one.trans hq_gt1.le)]
    simpa only [Real.norm_eq_abs] using hg_int
  have hfg_ae : (fun x : R4 ↦ f x * g x) =ᵐ[volume.restrict (Metric.ball (0 : R4) 1)]
      fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β := by
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    refine ae_restrict_of_ae (hne0.mono fun x _ ↦ ?_)
    dsimp only [f, g]
    rw [Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]
  have hconj_enn : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ENNReal.holderConjugate_iff.2 (by
      rw [← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hq_gt1),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hconj.inv_add_inv_eq_one,
        ENNReal.ofReal_one])
  have hin_int : IntegrableOn (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
      (Metric.ball (0 : R4) 1) volume :=
    (hf_memLp.integrable_mul hg_memLp).congr hfg_ae
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ sub_nonneg.2 (Real.one_le_exp (by positivity)))
    (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) (-β)) hf_memLp hg_memLp
  rw [integral_congr_ae hfg_ae] at hcs
  have hf_rpow : ∫ x in Metric.ball (0 : R4) 1, f x ^ p ≤ C₀ := by
    calc ∫ x in Metric.ball (0 : R4) 1, f x ^ p
        ≤ ∫ x : R4, f x ^ p := setIntegral_le_integral hint_exp_p
          (.of_forall fun _ ↦ Real.rpow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) p)
      _ ≤ ∫ x : R4, Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1 :=
          integral_mono hint_exp_p hintp hexp_le_p
      _ ≤ C₀ := hbdp
  have hg_rpow : ∫ x in Metric.ball (0 : R4) 1, g x ^ q =
      ∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * q)) :=
    setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
      dsimp only [g]; rw [← Real.rpow_mul (norm_nonneg x), neg_mul]
  have hin_bound : ∫ x in Metric.ball (0 : R4) 1,
      (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤
      C₀ ^ (1 / p) * (∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * q))) ^ (1 / q) := by
    calc ∫ x in Metric.ball (0 : R4) 1, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β
        ≤ (∫ x in Metric.ball (0 : R4) 1, f x ^ p) ^ (1 / p) *
            (∫ x in Metric.ball (0 : R4) 1, g x ^ q) ^ (1 / q) := hcs
      _ ≤ C₀ ^ (1 / p) * (∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * q))) ^ (1 / q) := by
          rw [hg_rpow]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
              fun _ _ ↦ Real.rpow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) p)
              hf_rpow (by positivity))
            (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball
              fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
  have htot_int : Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
      volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R4) 1)]
    exact hin_int.union hout_int
  refine ⟨htot_int, ?_⟩
  rw [← integral_add_compl measurableSet_ball htot_int]
  linarith

/-- **Theorem 1.1 (singular integrability for all exponents)** (`dim4-2.tex`, eq. (1.10),
lines 185–187): for all `0 ≤ β < 4`, `α > 0`, and `u ∈ W^{2,2}(ℝ⁴)`,
`(e^{α u²} - 1) / |x|^β ∈ L¹(ℝ⁴)`. -/
theorem theorem_1_1_integrable {β α : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα : 0 < α) (u : H2R4) :
    Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume := by
  by_cases hβ : β = 0
  · subst hβ
    simpa using theorem_1_2_integrable hα u
  · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
    let p : ℝ := 8 / (4 - β)
    have hp : 1 < p := by dsimp only [p]; rw [one_lt_div (by linarith)]; linarith
    have hβq : β * (p / (p - 1)) < 4 := by
      have h4mb : 4 - β ≠ 0 := by linarith
      have hp1 : p - 1 = (4 + β) / (4 - β) := by
        dsimp only [p]; field_simp; ring
      have hq : p / (p - 1) = 8 / (4 + β) := by
        dsimp only [p]; rw [hp1]; field_simp
      rw [hq, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
      linarith
    have hintp := theorem_1_2_integrable (by positivity : 0 < α * p) u
    exact (integrable_exp_sub_one_div_norm_rpow_of_bound hβ0 hα hp hβq hintp le_rfl).1

/-- Extended version of `theorem_1_1_integrable` covering all real exponents `α : ℝ`. -/
theorem theorem_1_1_integrable_of_real {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (α : ℝ) (u : H2R4) :
    Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume := by
  rcases lt_or_ge 0 α with hα | hα
  · exact theorem_1_1_integrable hβ0 hβ4 hα u
  · refine ((integrable_sq_div_norm_rpow hβ0 hβ4 u).const_mul (-α)).mono'
      (aestronglyMeasurable_exp_sub_one_div_norm_rpow α β u) (.of_forall fun x ↦ ?_)
    have hexp_le1 : Real.exp (α * (u.toL2CLM x) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hα (sq_nonneg _))
    have hexp_ge : 1 + α * (u.toL2CLM x) ^ 2 ≤ Real.exp (α * (u.toL2CLM x) ^ 2) := by
      linarith [Real.add_one_le_exp (α * (u.toL2CLM x) ^ 2)]
    rw [norm_div, Real.norm_of_nonpos (sub_nonpos.2 hexp_le1),
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β), neg_sub]
    calc (1 - Real.exp (α * (u.toL2CLM x) ^ 2)) / ‖x‖ ^ β
        ≤ (-(α * (u.toL2CLM x) ^ 2)) / ‖x‖ ^ β :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg x) β)
      _ = -α * ((u.toL2CLM x) ^ 2 / ‖x‖ ^ β) := by ring

/-- **Theorem 1.1 (subcritical singular Adams inequality on `ℝ⁴`)** (`dim4-2.tex`,
eq. (1.11), lines 188–193): for `0 ≤ β < 4`, `τ, σ > 0`, and `α < 32π²(1 - β/4)`,
`∫_{ℝ⁴} (e^{α u²} - 1) / |x|^β dx` is uniformly bounded over all `u ∈ W^{2,2}(ℝ⁴)` satisfying
`∫_{ℝ⁴} (|Δu|² + τ|∇u|² + σ u²) dx ≤ 1`. -/
theorem theorem_1_1_bound {β τ σ α : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hτ : 0 < τ) (hσ : 0 < σ)
    (hα : α < 32 * π ^ 2 * (1 - β / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H2R4, sobolevWeightedEnergy τ σ u ≤ 1 →
      Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume ∧
        ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤ C := by
  rcases le_or_gt α 0 with hα0 | hα0
  · refine ⟨1, zero_lt_one, fun u _ ↦ ⟨theorem_1_1_integrable_of_real hβ0 hβ4 α u, ?_⟩⟩
    have hnonpos : ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤ 0 :=
      integral_nonpos fun x ↦ div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hα0 (sq_nonneg _))))
        (Real.rpow_nonneg (norm_nonneg x) β)
    exact hnonpos.trans zero_le_one
  · obtain ⟨C₀, hC₀, h12⟩ := theorem_1_2_bound hτ hσ
    by_cases hβ : β = 0
    · subst hβ
      refine ⟨C₀, hC₀, fun u hu ↦ ?_⟩
      have hint32 := (h12 u hu).1
      have hα32 : α < 32 * π ^ 2 := by linarith
      have hle : ∀ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ (0 : ℝ) ≤
          Real.exp (32 * π ^ 2 * (u.toL2CLM x) ^ 2) - 1 := fun x ↦ by
        rw [Real.rpow_zero, div_one]
        have : α * (u.toL2CLM x) ^ 2 ≤ 32 * π ^ 2 * (u.toL2CLM x) ^ 2 :=
          mul_le_mul_of_nonneg_right hα32.le (sq_nonneg _)
        linarith [Real.exp_le_exp.2 this]
      have h_int : Integrable
          (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ (0 : ℝ)) volume := by
        refine hint32.mono' (aestronglyMeasurable_exp_sub_one_div_norm_rpow α 0 u)
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) 0))]
        exact hle x
      exact ⟨h_int, (integral_mono h_int hint32 hle).trans (h12 u hu).2⟩
    · have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
      let p : ℝ := 32 * π ^ 2 / α
      have hp : 1 < p := by
        dsimp only [p]
        rw [one_lt_div hα0]
        have h1mb : 1 - β / 4 < 1 := by linarith
        nlinarith [sq_pos_of_pos Real.pi_pos]
      have hαp : α * p = 32 * π ^ 2 := by dsimp only [p]; field_simp
      have hβq : β * (p / (p - 1)) < 4 := by
        have hq_inv : (p / (p - 1))⁻¹ = 1 - α / (32 * π ^ 2) := by
          rw [inv_div]
          dsimp only [p]
          have hpi : 32 * π ^ 2 ≠ 0 := by positivity
          field_simp
        have hq_pos : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)
        have hinv_gt : β / 4 < (p / (p - 1))⁻¹ := by
          rw [hq_inv]
          have hdiv : α / (32 * π ^ 2) < 1 - β / 4 := (div_lt_iff₀ (by positivity)).2 (by linarith)
          linarith
        calc β * (p / (p - 1)) = (p / (p - 1)) * β := mul_comm _ _
          _ < (p / (p - 1)) * (4 * (p / (p - 1))⁻¹) :=
              mul_lt_mul_of_pos_left (by linarith) hq_pos
          _ = 4 := by field_simp
      let Ib : ℝ := ∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * (p / (p - 1))))
      have hIb_nn : 0 ≤ Ib := setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      refine ⟨C₀ + C₀ ^ (1 / p) * Ib ^ (1 / (p / (p - 1))) + 1, by positivity, fun u hu ↦ ?_⟩
      have hintp : Integrable (fun x : R4 ↦ Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1) volume := by
        rw [hαp]; exact (h12 u hu).1
      have hbdp : ∫ x : R4, (Real.exp (α * p * (u.toL2CLM x) ^ 2) - 1) ≤ C₀ := by
        rw [hαp]; exact (h12 u hu).2
      obtain ⟨hint, hbd⟩ := integrable_exp_sub_one_div_norm_rpow_of_bound hβ0 hα0 hp hβq
        hintp hbdp
      exact ⟨hint, hbd.trans (le_add_of_nonneg_right zero_le_one)⟩

/-! ### Sharpness (supercritical blowup for `Theorem 1.1`, `Theorem 1.2`, and `Theorem A`) -/

private theorem volume_ball_R4 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : R4) r) = π ^ 2 / 2 * r ^ 4 := by
  rw [Measure.real, EuclideanSpace.volume_ball (Fin 4) 0 r, Fintype.card_fin,
    show (↑(4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_two]
  have hpi4 : √π ^ (4 : ℕ) = π ^ 2 := by
    calc √π ^ (4 : ℕ) = (√π ^ 2) ^ 2 := by ring
      _ = π ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hpi4, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast; ring

/-- **Theorem 1.1 (supercritical sharpness)** (`dim4-2.tex` lines 193–195): for any `0 ≤ β < 4`,
`τ, σ > 0`, and `α > 32π²(1 - β/4)`, the supremum of `∫_{ℝ⁴} (e^{α u²} - 1) / |x|^β dx` over
`∫_{ℝ⁴} (|Δu|² + τ|∇u|² + σ u²) dx ≤ 1` is `+∞`. -/
theorem theorem_1_1_sharp {β τ σ α : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (_hτ : 0 < τ) (_hσ : 0 < σ)
    (hα : 32 * π ^ 2 * (1 - β / 4) < α) :
    ∀ M : ℝ, ∃ u : H2R4, sobolevWeightedEnergy τ σ u ≤ 1 ∧
      Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume ∧
      M < ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β := by
  have hα_pos : 0 < α := lt_of_le_of_lt (by have := Real.pi_pos; nlinarith) hα
  obtain ⟨C₀, hC₀_ball⟩ := adamsUnnormTestFunc_inner_ball_lower
  obtain ⟨C_E, hC_E, hE_ub⟩ := adamsUnnormTestFunc_sobolevWeightedEnergy_le_one_add τ σ
  have hE_lim := adamsUnnormTestFunc_tendsto_sobolevWeightedEnergy τ σ
  set δ : ℝ := α - 32 * π ^ 2 * (1 - β / 4)
  have hδ : 0 < δ := sub_pos.2 hα
  let ε₀ : ℝ := δ / (16 * π ^ 2)
  have hε₀ : 0 < ε₀ := by positivity
  have hslope_lim : Tendsto
      (fun n : ℕ ↦ α / (8 * π ^ 2 * (1 + C_E / Real.log n))) atTop
      (𝓝 (α / (8 * π ^ 2))) := by
    have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n : ℕ ↦ 8 * π ^ 2 * (1 + C_E / Real.log n)) atTop
        (𝓝 (8 * π ^ 2 * (1 + C_E * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add
        (by simpa only [div_eq_mul_inv] using hlog_inv.const_mul C_E))
    have hden_val : 8 * π ^ 2 * (1 + C_E * 0) = 8 * π ^ 2 := by ring
    rw [hden_val] at hden
    exact tendsto_const_nhds.div hden (by positivity)
  have hslope_gt : 4 - β + ε₀ < α / (8 * π ^ 2) := by
    have h1 : α / (8 * π ^ 2) = 4 - β + δ / (8 * π ^ 2) := by
      dsimp only [δ]; field_simp; ring
    have h2 : δ / (16 * π ^ 2) < δ / (8 * π ^ 2) := by
      have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
      calc δ / (16 * π ^ 2) = (δ / (16 * π ^ 2)) * 1 := (mul_one _).symm
        _ < (δ / (16 * π ^ 2)) * 2 := by gcongr; norm_num
        _ = δ / (8 * π ^ 2) := by ring
    dsimp only [ε₀]
    linarith
  have hev_slope : ∀ᶠ n : ℕ in atTop,
      4 - β + ε₀ ≤ α / (8 * π ^ 2 * (1 + C_E / Real.log n)) :=
    hslope_lim.eventually (le_mem_nhds hslope_gt)
  have hev_Epos : ∀ᶠ n : ℕ in atTop, 0 < sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n) :=
    hE_lim.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hev_lb : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n / (8 * π ^ 2) - C₀ := by
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n / (8 * π ^ 2) - C₀) atTop atTop :=
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (by positivity : 0 < (8 * π ^ 2)⁻¹)).atTop_add tendsto_const_nhds
    exact (hlog_top.eventually (eventually_ge_atTop (0 : ℝ))).mono fun n hn ↦ by
      simpa only [div_eq_mul_inv] using hn
  let lowerFn : ℕ → ℝ := fun n ↦
    (π ^ 2 / 2 * Real.exp (-α * max C₀ 0)) * (n : ℝ) ^ ε₀ - π ^ 2 / 2 * (n : ℝ) ^ (-(4 - β))
  have hlower_lim : Tendsto lowerFn atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ (π ^ 2 / 2 * Real.exp (-α * max C₀ 0)) * (n : ℝ) ^ ε₀)
        atTop atTop := by
      simpa only [Function.comp_def] using
        ((tendsto_rpow_atTop hε₀).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have h2 : Tendsto (fun n : ℕ ↦ -(π ^ 2 / 2 * (n : ℝ) ^ (-(4 - β)))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(4 - β))) atTop (𝓝 0) := by
        simpa only [Function.comp_def] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < 4 - β)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero, neg_zero] using (hpow.const_mul (π ^ 2 / 2)).neg
    simpa only [lowerFn, sub_eq_add_neg] using h1.atTop_add h2
  intro M
  have hev_all : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 0 < sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n) ∧
        4 - β + ε₀ ≤ α / (8 * π ^ 2 * (1 + C_E / Real.log n)) ∧
        0 ≤ Real.log n / (8 * π ^ 2) - C₀ ∧ M < lowerFn n :=
    (eventually_ge_atTop 2).and
      (hev_Epos.and (hev_slope.and (hev_lb.and (hlower_lim.eventually (eventually_gt_atTop M)))))
  obtain ⟨n, hn2, hEn_pos, hslope, hlb_nn, hM_lt⟩ := hev_all.exists
  let eₙ : ℝ := sobolevWeightedEnergy τ σ (adamsUnnormTestFunc n)
  let vₙ : H2R4 := (Real.sqrt eₙ)⁻¹ • adamsUnnormTestFunc n
  have hvₙ_energy : sobolevWeightedEnergy τ σ vₙ ≤ 1 := by
    rw [sobolevWeightedEnergy_smul, inv_pow, Real.sq_sqrt hEn_pos.le,
      inv_mul_cancel₀ hEn_pos.ne']
  have hvₙ_int : Integrable
      (fun x : R4 ↦ (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume :=
    theorem_1_1_integrable hβ0 hβ4 hα_pos vₙ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn2)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (one_lt_two.trans_le hn2))
  have hEn_ub : eₙ ≤ 1 + C_E / Real.log n := hE_ub n hn2
  have hvₙ_ae : (vₙ.toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦ (Real.sqrt eₙ)⁻¹ * ((adamsUnnormTestFunc n).toL2CLM x) := by
    dsimp only [vₙ]
    rw [map_smul]
    exact (ae_of_restrict_top (Lp.coeFn_smul (Real.sqrt eₙ)⁻¹
      (adamsUnnormTestFunc n).toL2CLM)).mono fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul]
  have hpt_ball : ∀ᵐ x ∂volume, x ∈ Metric.ball (0 : R4) (1 / (n : ℝ)) →
      (Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) * (n : ℝ) ^ β ≤
        (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β := by
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    filter_upwards [hvₙ_ae, hC₀_ball n hn2, hne0] with x hvx hinner hx0 hxball
    have hx_cb : x ∈ Metric.closedBall (0 : R4) (1 / (n : ℝ)) := ball_subset_closedBall hxball
    have hinner_x := hinner hx_cb
    have hv_sq : α * (vₙ.toL2CLM x) ^ 2 = α / eₙ * ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 := by
      rw [hvx, mul_pow, inv_pow, Real.sq_sqrt hEn_pos.le]; ring
    have he_inv : (1 + C_E / Real.log n)⁻¹ ≤ eₙ⁻¹ := inv_anti₀ hEn_pos hEn_ub
    have hexp_arg : (4 - β + ε₀) * Real.log n - α * max C₀ 0 ≤ α * (vₙ.toL2CLM x) ^ 2 := by
      have h1 : α * (1 + C_E / Real.log n)⁻¹ * (Real.log n / (8 * π ^ 2) - C₀) ≤
          α / eₙ * ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul (mul_le_mul_of_nonneg_left he_inv hα_pos.le) hinner_x hlb_nn
          (by positivity)
      have h2 : (4 - β + ε₀) * Real.log n ≤
          α * (1 + C_E / Real.log n)⁻¹ * (Real.log n / (8 * π ^ 2)) := by
        have hid : α * (1 + C_E / Real.log n)⁻¹ * (Real.log n / (8 * π ^ 2)) =
            (α / (8 * π ^ 2 * (1 + C_E / Real.log n))) * Real.log n := by field_simp
        rw [hid]
        exact mul_le_mul_of_nonneg_right hslope hlog_pos.le
      have h3 : α * (1 + C_E / Real.log n)⁻¹ * C₀ ≤ α * max C₀ 0 := by
        have he1 : (1 + C_E / Real.log n)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (le_add_of_nonneg_right (div_nonneg hC_E.le hlog_pos.le))
        calc α * (1 + C_E / Real.log n)⁻¹ * C₀
            ≤ α * (1 + C_E / Real.log n)⁻¹ * max C₀ 0 :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ ≤ α * 1 * max C₀ 0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 hα_pos.le)
                (le_max_right _ _)
          _ = α * max C₀ 0 := by ring
      have hsplit : α * (1 + C_E / Real.log n)⁻¹ * (Real.log n / (8 * π ^ 2) - C₀) =
          α * (1 + C_E / Real.log n)⁻¹ * (Real.log n / (8 * π ^ 2)) -
            α * (1 + C_E / Real.log n)⁻¹ * C₀ := by ring
      linarith
    have hexp_val : Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1 ≤
        Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1 := by
      have heq_rpow : Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) =
          Real.exp ((4 - β + ε₀) * Real.log n - α * max C₀ 0) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, mul_comm (Real.log n), sub_eq_add_neg,
          add_comm (-α * max C₀ 0)]
        congr 1; ring
      rw [heq_rpow]
      linarith [Real.exp_le_exp.2 hexp_arg]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hx_le : ‖x‖ ≤ 1 / (n : ℝ) :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hxball : ‖x‖ < 1 / (n : ℝ)).le
    have hnorm_inv : (n : ℝ) ^ β ≤ (‖x‖ ^ β)⁻¹ := by
      have h1 : ‖x‖ ^ β ≤ (1 / (n : ℝ)) ^ β := Real.rpow_le_rpow hx_pos.le hx_le hβ0
      calc (n : ℝ) ^ β = ((1 / (n : ℝ)) ^ β)⁻¹ := by
            rw [one_div, Real.inv_rpow hn_pos.le, inv_inv]
        _ ≤ (‖x‖ ^ β)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx_pos β) h1
    rcases le_or_gt (Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) 0 with hneg | hpos
    · have hlhs_nonpos :
          (Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) * (n : ℝ) ^ β ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (Real.rpow_nonneg hn_pos.le _)
      have hrhs_nonneg : 0 ≤ (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
        div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)
      exact hlhs_nonpos.trans hrhs_nonneg
    · rw [div_eq_mul_inv]
      exact mul_le_mul hexp_val hnorm_inv (Real.rpow_nonneg hn_pos.le _)
        (sub_nonneg.2 (Real.one_le_exp (by positivity)))
  have hconst_int : ∫ x in Metric.ball (0 : R4) (1 / (n : ℝ)),
      (Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) * (n : ℝ) ^ β = lowerFn n := by
    rw [setIntegral_const, smul_eq_mul, volume_ball_R4 (by positivity)]
    have hpow_neg4 : (1 / (n : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (-4 : ℝ) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (n : ℝ) 4, Real.rpow_neg hn_pos.le]
      norm_cast
    rw [hpow_neg4]
    have hexp_n1 : (n : ℝ) ^ (4 - β + ε₀) * (n : ℝ) ^ β * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ ε₀ := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    have hexp_n2 : (n : ℝ) ^ β * (n : ℝ) ^ (-4 : ℝ) = (n : ℝ) ^ (-(4 - β)) := by
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    dsimp only [lowerFn]
    calc π ^ 2 / 2 * (n : ℝ) ^ (-4 : ℝ) *
          ((Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) * (n : ℝ) ^ β)
        = (π ^ 2 / 2 * Real.exp (-α * max C₀ 0)) *
            ((n : ℝ) ^ (4 - β + ε₀) * (n : ℝ) ^ β * (n : ℝ) ^ (-4 : ℝ)) -
            π ^ 2 / 2 * ((n : ℝ) ^ β * (n : ℝ) ^ (-4 : ℝ)) := by ring
      _ = (π ^ 2 / 2 * Real.exp (-α * max C₀ 0)) * (n : ℝ) ^ ε₀ -
            π ^ 2 / 2 * (n : ℝ) ^ (-(4 - β)) := by rw [hexp_n1, hexp_n2]
  have hint_lower : lowerFn n ≤ ∫ x : R4, (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β := by
    calc lowerFn n
        = ∫ x in Metric.ball (0 : R4) (1 / (n : ℝ)),
            (Real.exp (-α * max C₀ 0) * (n : ℝ) ^ (4 - β + ε₀) - 1) * (n : ℝ) ^ β :=
          hconst_int.symm
      _ ≤ ∫ x in Metric.ball (0 : R4) (1 / (n : ℝ)),
            (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β := by
          refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
            hvₙ_int.integrableOn ((ae_restrict_iff' measurableSet_ball).2 hpt_ball)
      _ ≤ ∫ x : R4, (Real.exp (α * (vₙ.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
          setIntegral_le_integral hvₙ_int (.of_forall fun _ ↦
            div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
              (Real.rpow_nonneg (norm_nonneg _) β))
  exact ⟨vₙ, hvₙ_energy, hvₙ_int, hM_lt.trans_le hint_lower⟩

/-- **Theorem 1.2 (sharpness)** (`dim4-2.tex` lines 210–211): for any `τ, σ > 0` and `α > 32π²`,
the supremum of `∫_{ℝ⁴} (e^{α u²} - 1) dx` over `∫_{ℝ⁴} (|Δu|² + τ|∇u|² + σ u²) dx ≤ 1` is
`+∞`. -/
theorem theorem_1_2_sharp {τ σ α : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hα : 32 * π ^ 2 < α) :
    ∀ M : ℝ, ∃ u : H2R4, sobolevWeightedEnergy τ σ u ≤ 1 ∧
      Integrable (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume ∧
      M < ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) := by
  intro M
  have hα' : 32 * π ^ 2 * (1 - 0 / 4) < α := by simpa using hα
  obtain ⟨u, hu, hint, hlt⟩ := theorem_1_1_sharp le_rfl (by norm_num) hτ hσ hα' M
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [Real.rpow_zero, div_one] using hint
  · simpa only [Real.rpow_zero, div_one] using hlt

/-- **Theorem A (Ruf–Sani sharpness)** (`dim4-2.tex` lines 171–172): if `32π²` is replaced by any
`α > 32π²`, the supremum of `∫_{ℝ⁴} (e^{α u²} - 1) dx` over `∫_{ℝ⁴} (-Δu + u)² dx ≤ 1` is `+∞`. -/
theorem theorem_A_sharp {α : ℝ} (hα : 32 * π ^ 2 < α) :
    ∀ M : ℝ, ∃ u : H2R4, (∫ x : R4, (-u.laplacianCLM x + u.toL2CLM x) ^ 2) ≤ 1 ∧
      Integrable (fun x : R4 ↦ Real.exp (α * (u.toL2CLM x) ^ 2) - 1) volume ∧
      M < ∫ x : R4, (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) := by
  intro M
  obtain ⟨u, hu, hint, hlt⟩ := theorem_1_2_sharp zero_lt_two zero_lt_one hα M
  exact ⟨u, (sobolevWeightedEnergy_two_one_eq_integral u).symm ▸ hu, hint, hlt⟩

/-! ### Uniform exponential `L^q` estimates for Section 3 -/

private lemma exp_add_split_le {a₀ b₀ : ℝ} :
    Real.exp (a₀ + b₀) - 1 ≤
      (1 / 2 : ℝ) * (Real.exp (2 * a₀) - 1) + (1 / 2 : ℝ) * (Real.exp (2 * b₀) - 1) := by
  set A : ℝ := Real.exp a₀
  set D : ℝ := Real.exp b₀
  have hA2 : A ^ 2 = Real.exp (2 * a₀) := by
    dsimp only [A]; rw [← Real.exp_nat_mul]; push_cast; ring
  have hD2 : D ^ 2 = Real.exp (2 * b₀) := by
    dsimp only [D]; rw [← Real.exp_nat_mul]; push_cast; ring
  have hAD : Real.exp (a₀ + b₀) = A * D := Real.exp_add a₀ b₀
  have hineq : A * D - 1 ≤ (1 / 2 : ℝ) * (A ^ 2 - 1) + (1 / 2 : ℝ) * (D ^ 2 - 1) := by
    nlinarith [sq_nonneg (A - D)]
  linarith

/-- For every `u ∈ H²(ℝ⁴)`, `α > 0`, and `q ≥ 1`, `(e^{α u²} - 1)^q ∈ L¹(ℝ⁴)`. -/
theorem integrable_exp_sq_sub_one_rpow {α q : ℝ} (hα : 0 < α) (hq : 1 ≤ q) (u : H2R4) :
    Integrable (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) ^ q) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) ^ q) volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_exp_sub_one α u)
  refine (theorem_1_2_integrable (by positivity : 0 < q * α) u).mono' hmeas (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) q)]
  have h1 := lemma_2_1_exp hq (Real.sqrt α * u.toL2CLM x)
  have hsq : (Real.sqrt α * u.toL2CLM x) ^ 2 = α * (u.toL2CLM x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le]
  rwa [hsq, ← mul_assoc] at h1

/-- Along any norm-convergent sequence `u_j → u_∞` in `H²(ℝ⁴)`, `(e^{α u_j²} - 1)^q` is uniformly
bounded in `L¹(ℝ⁴)` for all `α > 0` and `q ≥ 1` (`dim4-2.tex` lines 574–581). -/
theorem exists_integral_exp_sq_sub_one_rpow_le_of_tendsto {α q : ℝ} (hα : 0 < α) (hq : 1 ≤ q)
    {u : ℕ → H2R4} {u₀ : H2R4} (hu : Tendsto u atTop (𝓝 u₀)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      Integrable (fun x : R4 ↦ (Real.exp (α * ((u j).toL2CLM x) ^ 2) - 1) ^ q) volume ∧
        ∫ x : R4, (Real.exp (α * ((u j).toL2CLM x) ^ 2) - 1) ^ q ≤ C := by
  let δ : ℝ := (Real.sqrt (8 * q * α))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hu) δ hδ
  obtain ⟨C₁, hC₁, h12⟩ := theorem_1_2_bound zero_lt_one zero_lt_one
  have hint_inf : Integrable (fun x : R4 ↦ Real.exp (4 * q * α * (u₀.toL2CLM x) ^ 2) - 1)
      volume := theorem_1_2_integrable (by positivity) u₀
  let C_inf : ℝ := ∫ x : R4, (Real.exp (4 * q * α * (u₀.toL2CLM x) ^ 2) - 1)
  have hC_inf_nn : 0 ≤ C_inf :=
    integral_nonneg fun _ ↦ sub_nonneg.2 (Real.one_le_exp (by positivity))
  let C_tail : ℝ := (1 / 2) * C₁ + (1 / 2) * C_inf
  let B : ℝ := max C_tail (Finset.sup' (Finset.range (N + 1))
    ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun j ↦ ∫ x : R4, (Real.exp (α * ((u j).toL2CLM x) ^ 2) - 1) ^ q) + 1
  refine ⟨B, by positivity, fun j ↦ ⟨integrable_exp_sq_sub_one_rpow hα hq (u j), ?_⟩⟩
  by_cases hj : N ≤ j
  · have hdist : ‖u j - u₀‖ < δ := by simpa only [dist_eq_norm] using hN j hj
    let w : H2R4 := Real.sqrt (4 * q * α) • (u j - u₀)
    have hw_energy : sobolevWeightedEnergy 1 1 w ≤ 1 := by
      rw [sobolevWeightedEnergy_smul, Real.sq_sqrt (by positivity)]
      have h1 := sobolevWeightedEnergy_one_one_le_two_norm_sq (u j - u₀)
      have h2 : ‖u j - u₀‖ ^ 2 ≤ (8 * q * α)⁻¹ := by
        have hsq : ‖u j - u₀‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
        dsimp only [δ] at hsq
        rwa [inv_pow, Real.sq_sqrt (by positivity)] at hsq
      calc 4 * q * α * sobolevWeightedEnergy 1 1 (u j - u₀)
          ≤ 4 * q * α * (2 * ‖u j - u₀‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 4 * q * α * (2 * (8 * q * α)⁻¹) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 zero_le_two) (by positivity)
        _ = 1 := by field_simp; ring
    have hw_bd := (h12 w hw_energy).2
    have hw_int := (h12 w hw_energy).1
    have hw_int4 : Integrable
        (fun x : R4 ↦ Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1) volume := by
      refine hw_int.mono' (aestronglyMeasurable_exp_sub_one (4 * q * α) (u j - u₀)) ?_
      have h_ae : (w.toL2CLM : R4 → ℝ) =ᵐ[volume]
          fun x : R4 ↦ Real.sqrt (4 * q * α) * ((u j - u₀).toL2CLM x) := by
        rw [map_smul]
        exact (ae_of_restrict_top (Lp.coeFn_smul (Real.sqrt (4 * q * α)) (u j - u₀).toL2CLM)).mono
          fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h_ae] with x hx
      rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))), hx, mul_pow,
        Real.sq_sqrt (by positivity)]
      have h32 : (1 : ℝ) ≤ 32 * π ^ 2 := by nlinarith [Real.two_le_pi]
      have hle : 4 * q * α * ((u j - u₀).toL2CLM x) ^ 2 ≤
          32 * π ^ 2 * (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) :=
        le_mul_of_one_le_left (by positivity) h32
      linarith [Real.exp_le_exp.2 hle]
    have hw_bd4 : ∫ x : R4, (Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1) ≤ C₁ := by
      have h_ae : (w.toL2CLM : R4 → ℝ) =ᵐ[volume]
          fun x : R4 ↦ Real.sqrt (4 * q * α) * ((u j - u₀).toL2CLM x) := by
        rw [map_smul]
        exact (ae_of_restrict_top (Lp.coeFn_smul (Real.sqrt (4 * q * α)) (u j - u₀).toL2CLM)).mono
          fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul]
      refine (integral_mono_ae hw_int4 hw_int ?_).trans hw_bd
      filter_upwards [h_ae] with x hx
      rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
      have h32 : (1 : ℝ) ≤ 32 * π ^ 2 := by nlinarith [Real.two_le_pi]
      have hle : 4 * q * α * ((u j - u₀).toL2CLM x) ^ 2 ≤
          32 * π ^ 2 * (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) :=
        le_mul_of_one_le_left (by positivity) h32
      linarith [Real.exp_le_exp.2 hle]
    have hdiff_ae : ((u j - u₀).toL2CLM : R4 → ℝ) =ᵐ[volume]
        fun x : R4 ↦ (u j).toL2CLM x - u₀.toL2CLM x := by
      rw [map_sub]
      exact ae_of_restrict_top (Lp.coeFn_sub (u j).toL2CLM u₀.toL2CLM)
    have hpt_split : (fun x : R4 ↦ (Real.exp (α * ((u j).toL2CLM x) ^ 2) - 1) ^ q) ≤ᵐ[volume]
        fun x : R4 ↦
          (1 / 2 : ℝ) * (Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1) +
            (1 / 2 : ℝ) * (Real.exp (4 * q * α * (u₀.toL2CLM x) ^ 2) - 1) := by
      filter_upwards [hdiff_ae] with x hdx
      have hu_eq : (u j).toL2CLM x = (u j - u₀).toL2CLM x + u₀.toL2CLM x := by
        rw [hdx]; ring
      have hsq : ((u j).toL2CLM x) ^ 2 ≤
          2 * ((u j - u₀).toL2CLM x) ^ 2 + 2 * (u₀.toL2CLM x) ^ 2 := by
        rw [hu_eq]; nlinarith [sq_nonneg ((u j - u₀).toL2CLM x - u₀.toL2CLM x)]
      have h_lem := lemma_2_1_exp hq (Real.sqrt α * (u j).toL2CLM x)
      have h_sqrt : (Real.sqrt α * (u j).toL2CLM x) ^ 2 = α * ((u j).toL2CLM x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le]
      rw [h_sqrt, ← mul_assoc] at h_lem
      have hexp_le : Real.exp (q * α * ((u j).toL2CLM x) ^ 2) - 1 ≤
          Real.exp (2 * q * α * ((u j - u₀).toL2CLM x) ^ 2 +
            2 * q * α * (u₀.toL2CLM x) ^ 2) - 1 := by
        have harg : q * α * ((u j).toL2CLM x) ^ 2 ≤
            2 * q * α * ((u j - u₀).toL2CLM x) ^ 2 + 2 * q * α * (u₀.toL2CLM x) ^ 2 := by
          nlinarith [mul_nonneg (zero_le_one.trans hq) hα.le]
        linarith [Real.exp_le_exp.2 harg]
      have hsplit2 := exp_add_split_le (a₀ := 2 * q * α * ((u j - u₀).toL2CLM x) ^ 2)
        (b₀ := 2 * q * α * (u₀.toL2CLM x) ^ 2)
      have hm1 : 2 * (2 * q * α * ((u j - u₀).toL2CLM x) ^ 2) =
          4 * q * α * ((u j - u₀).toL2CLM x) ^ 2 := by ring
      have hm2 : 2 * (2 * q * α * (u₀.toL2CLM x) ^ 2) =
          4 * q * α * (u₀.toL2CLM x) ^ 2 := by ring
      rw [hm1, hm2] at hsplit2
      linarith
    have hint_j := integrable_exp_sq_sub_one_rpow hα hq (u j)
    have hsum_int : Integrable (fun x : R4 ↦
        (1 / 2 : ℝ) * (Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1) +
          (1 / 2 : ℝ) * (Real.exp (4 * q * α * (u₀.toL2CLM x) ^ 2) - 1)) volume :=
      (hw_int4.const_mul (1 / 2)).add (hint_inf.const_mul (1 / 2))
    calc ∫ x : R4, (Real.exp (α * ((u j).toL2CLM x) ^ 2) - 1) ^ q
        ≤ ∫ x : R4,
            ((1 / 2 : ℝ) * (Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1) +
              (1 / 2 : ℝ) * (Real.exp (4 * q * α * (u₀.toL2CLM x) ^ 2) - 1)) :=
          integral_mono_ae hint_j hsum_int hpt_split
      _ = (1 / 2 : ℝ) *
            (∫ x : R4, (Real.exp (4 * q * α * ((u j - u₀).toL2CLM x) ^ 2) - 1)) +
            (1 / 2 : ℝ) * C_inf := by
          rw [integral_add (hw_int4.const_mul _) (hint_inf.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ C_tail := by dsimp only [C_tail]; gcongr
      _ ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  · push Not at hj
    have hj_mem : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_lt hj)
    exact ((Finset.le_sup' (fun k ↦ ∫ x : R4, (Real.exp (α * ((u k).toL2CLM x) ^ 2) - 1) ^ q)
      hj_mem).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)

private theorem sobolevWeightedEnergy_lower_bound_le_energy_norm_sq {a b : R4 → ℝ}
    {a₀ b₀ : ℝ} (hlow : ∀ x : R4, a₀ ≤ a x ∧ b₀ ≤ b x)
    (hab : WeightAssumptions a b) (u : EnergySpace a b) :
    sobolevWeightedEnergy a₀ b₀ (EnergySpace.toH2 u) ≤ ‖u‖ ^ 2 := by
  rw [sobolevWeightedEnergy_def, EnergySpace.norm_sq_eq_integral hab u]
  have h1 : Integrable (fun x : R4 ↦ ((EnergySpace.toH2 u).laplacianCLM x) ^ 2 +
      a₀ * ‖(weakGrad (EnergySpace.toH2 u) : R4 → R4) x‖ ^ 2 +
      b₀ * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) volume := by
    have hlap : Integrable (fun x : R4 ↦ ((EnergySpace.toH2 u).laplacianCLM x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integrable_of_restrict_top (Lp.memLp (EnergySpace.toH2 u).laplacianCLM).integrable_sq
    have hwg : Integrable (fun x : R4 ↦ a₀ * ‖(weakGrad (EnergySpace.toH2 u) : R4 → R4) x‖ ^ 2)
        volume :=
      (integrable_of_restrict_top (Lp.memLp (weakGrad (EnergySpace.toH2 u))).norm.integrable_sq
        ).const_mul a₀
    have hv : Integrable (fun x : R4 ↦ b₀ * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (integrable_of_restrict_top (Lp.memLp (EnergySpace.toH2 u).toL2CLM).integrable_sq
          ).const_mul b₀
    exact (hlap.add hwg).add hv
  have h2 : Integrable (fun x : R4 ↦ ((EnergySpace.toH2 u).laplacianCLM x) ^ 2 +
      a x * ‖(weakGrad (EnergySpace.toH2 u) : R4 → R4) x‖ ^ 2 +
      b x * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) volume := by
    have hlap : Integrable (fun x : R4 ↦ ((EnergySpace.toH2 u).laplacianCLM x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integrable_of_restrict_top (Lp.memLp (EnergySpace.toH2 u).laplacianCLM).integrable_sq
    have hmem := (memEnergySpace_def a b _).1 (EnergySpace.toH2_mem hab u)
    refine (hlap.add hmem).congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply]; ring
  refine integral_mono h1 h2 fun x ↦ ?_
  have := (hlow x).1; have := (hlow x).2
  gcongr

/-- Subcritical uniform singular exponential `L^q` bound on bounded balls of `EnergySpace a b`:
if `0 ≤ β`, `1 ≤ q`, `β * q < 4`, `α > 0`, `R ≥ 0`, and `α * q * R ^ 2 < 32π²(1 - β q / 4)`, then
`((e^{α u²} - 1) / |x|^β)^q` is uniformly bounded in `L¹(ℝ⁴)` over `{u ∈ E : ‖u‖ ≤ R}`. -/
theorem exists_energySpace_exp_div_norm_rpow_memLp_bound {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β α q R : ℝ} (hβ0 : 0 ≤ β) (hq : 1 ≤ q) (hβq : β * q < 4)
    (hα : 0 < α) (hR : 0 ≤ R) (hcrit : α * q * R ^ 2 < 32 * π ^ 2 * (1 - β * q / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b, ‖u‖ ≤ R →
      Integrable (fun x : R4 ↦
        ((Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C := by
  obtain ⟨a₀, ha₀, b₀, hb₀, hlow⟩ := hab.lower_bounds
  by_cases hR0 : R = 0
  · subst hR0
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := norm_le_zero_iff.1 hu
    subst hu0
    have hzero : ((EnergySpace.toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
      rw [EnergySpace.toH2_zero hab, map_zero]
      exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hzero_ae :
        (fun x : R4 ↦ ((Real.exp (α * ((EnergySpace.toH2 (0 : EnergySpace a b)).toL2CLM x) ^ 2)
          - 1) / ‖x‖ ^ β) ^ q) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hzero] with x hx
      rw [hx, Pi.zero_apply, zero_pow (by norm_num), mul_zero, Real.exp_zero, sub_self,
        zero_div, Real.zero_rpow (by linarith)]
    refine ⟨(integrable_zero R4 ℝ volume).congr hzero_ae.symm, ?_⟩
    rw [integral_congr_ae hzero_ae, integral_zero]
    exact zero_le_one
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    have hβq0 : 0 ≤ β * q := mul_nonneg hβ0 (zero_le_one.trans hq)
    obtain ⟨C, hC, h11⟩ := theorem_1_1_bound hβq0 hβq ha₀ hb₀ hcrit
    refine ⟨C, hC, fun u hu ↦ ?_⟩
    let w : H2R4 := R⁻¹ • EnergySpace.toH2 u
    have hw_energy : sobolevWeightedEnergy a₀ b₀ w ≤ 1 := by
      rw [sobolevWeightedEnergy_smul, inv_pow]
      have h1 := sobolevWeightedEnergy_lower_bound_le_energy_norm_sq hlow hab u
      have h2 : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      calc (R ^ 2)⁻¹ * sobolevWeightedEnergy a₀ b₀ (EnergySpace.toH2 u)
          ≤ (R ^ 2)⁻¹ * R ^ 2 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hRpos.ne')
    have hw_11 := h11 w hw_energy
    have hw_ae : (w.toL2CLM : R4 → ℝ) =ᵐ[volume]
        fun x : R4 ↦ R⁻¹ * ((EnergySpace.toH2 u).toL2CLM x) := by
      dsimp only [w]
      rw [map_smul]
      exact (ae_of_restrict_top (Lp.coeFn_smul R⁻¹ (EnergySpace.toH2 u).toL2CLM)).mono
        fun x hx ↦ by rw [hx, Pi.smul_apply, smul_eq_mul]
    have hmeas : AEStronglyMeasurable (fun x : R4 ↦
        ((Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        (aestronglyMeasurable_exp_sub_one_div_norm_rpow α β (EnergySpace.toH2 u))
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    have hdom_ae : (fun x : R4 ↦
        ((Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) ≤ᵐ[volume]
        fun x : R4 ↦ (Real.exp (α * q * R ^ 2 * (w.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ (β * q) := by
      filter_upwards [hw_ae, hne0] with x hwx hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [Real.div_rpow (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg hx_pos.le β), ← Real.rpow_mul hx_pos.le]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      have h_lem := lemma_2_1_exp hq (Real.sqrt α * (EnergySpace.toH2 u).toL2CLM x)
      have hsq1 : (Real.sqrt α * (EnergySpace.toH2 u).toL2CLM x) ^ 2 =
          α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le]
      have hsq2 : α * q * R ^ 2 * (w.toL2CLM x) ^ 2 =
          q * (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) := by
        rw [hwx, mul_pow, inv_pow]
        field_simp
      rw [hsq1] at h_lem
      exact h_lem.trans_eq (by rw [hsq2])
    have hint : Integrable (fun x : R4 ↦
        ((Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume := by
      refine hw_11.1.mono' hmeas ?_
      filter_upwards [hdom_ae] with x hdx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)) q)]
      exact hdx
    exact ⟨hint, (integral_mono_ae hint hw_11.1 hdom_ae).trans hw_11.2⟩

/-- Subcritical uniform singular exponential `L¹` bound on bounded balls of `EnergySpace a b`:
if `0 ≤ β < 4`, `α > 0`, `R ≥ 0`, and `α * R ^ 2 < 32π²(1 - β / 4)`, then
`(e^{α u²} - 1) / |x|^β` is uniformly bounded in `L¹(ℝ⁴)` over `{u ∈ E : ‖u‖ ≤ R}`. -/
theorem exists_energySpace_exp_div_norm_rpow_bound {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β α R : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hα : 0 < α) (hR : 0 ≤ R) (hcrit : α * R ^ 2 < 32 * π ^ 2 * (1 - β / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b, ‖u‖ ≤ R →
      Integrable (fun x : R4 ↦
        (Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume ∧
      ∫ x : R4, (Real.exp (α * ((EnergySpace.toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤ C := by
  simpa only [mul_one, Real.rpow_one] using
    exists_energySpace_exp_div_norm_rpow_memLp_bound hab hβ0 le_rfl (by linarith) hα hR
      (by simpa only [mul_one] using hcrit)

end Papers.arxiv_1105_1528

end
