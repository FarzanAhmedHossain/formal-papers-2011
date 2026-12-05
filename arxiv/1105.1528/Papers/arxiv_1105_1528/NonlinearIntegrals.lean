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

public import Papers.arxiv_1105_1528.Functionals

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Nonlinear Integral Estimates and Fréchet Derivative Operator on `EnergySpace`

Establishes global Lebesgue integrability of `F(x, u) / |x|^β` and `(f(x, u) / |x|^β) v` for
`u, v ∈ E` and `0 ≤ β < 4`, defines the nonlinear derivative continuous linear functional
`nonlinPotentialDerivCLM u : StrongDual ℝ (EnergySpace a b)`, and provides subcritical Hölder and
small-norm singular exponential estimates used for the perturbation bounds.

## Main declarations
- `integrable_potentialF_div_norm_rpow`: `x ↦ F(x, u(x)) / |x|^β ∈ L¹(ℝ⁴)` for `u ∈ E`.
- `integrable_abs_rpow_mul_exp_div_norm_rpow`: weighted exponential `L¹` integrability and
  subcritical Hölder estimate.
- `integrable_f_div_norm_rpow_mul`: `x ↦ f(x, u(x)) / |x|^β * v(x) ∈ L¹(ℝ⁴)` for `u, v ∈ E`.
- `nonlinPotentialDerivCLM`, `nonlinPotentialDerivCLM_apply`: bounded linear functional
  `v ↦ ∫ (f(x, u) / |x|^β) v dx`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 546–592).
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

private theorem aestronglyMeasurable_of_restrict_top {F : Type*} [TopologicalSpace F]
    {f : R4 → F}
    (h : AEStronglyMeasurable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    AEStronglyMeasurable f volume := by rwa [volume_restrict_top_eq] at h

/-- Subcritical exponent `1 + (4 - θ) / 8` strictly above `1` and satisfying `θ * p < 4`
whenever `0 ≤ θ < 4`. -/
def subcritExp (θ : ℝ) : ℝ := 1 + (4 - θ) / 8

/-- `subcritExp θ > 1` whenever `θ < 4`. -/
lemma subcritExp_one_lt {θ : ℝ} (hθ4 : θ < 4) : 1 < subcritExp θ := by
  dsimp only [subcritExp]; linarith

/-- `subcritExp θ ≤ 3 / 2` whenever `0 ≤ θ`. -/
lemma subcritExp_le_three_halves {θ : ℝ} (hθ0 : 0 ≤ θ) : subcritExp θ ≤ 3 / 2 := by
  dsimp only [subcritExp]; linarith

/-- `θ * subcritExp θ < 4` whenever `0 ≤ θ < 4`. -/
lemma mul_subcritExp_lt_four {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ4 : θ < 4) :
    θ * subcritExp θ < 4 := by
  dsimp only [subcritExp]
  have hdiff : 4 - θ * (1 + (4 - θ) / 8) = (4 - θ) * (1 - θ / 8) := by ring
  have h1 : 0 < 4 - θ := by linarith
  have h2 : 0 < 1 - θ / 8 := by linarith
  linarith [mul_pos h1 h2]

/-- Conjugate Hölder exponent `p / (p - 1)` for `p > 1`. -/
lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  refine Real.holderConjugate_iff.2 ⟨hp, ?_⟩
  rw [inv_div]; field_simp; ring

private lemma two_le_conj_of_le_two {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    2 ≤ p / (p - 1) := by
  rw [le_div_iff₀ (sub_pos.2 hp)]; linarith

/-- Elementary power bound `(a + b)^p ≤ 2^p (a^p + b^p)` for `a, b, p ≥ 0`. -/
lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by nlinarith [le_max_left a b, le_max_right a b]
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) h1 hp
  have h3 : (2 * max a b) ^ p = 2 ^ p * (max a b) ^ p :=
    Real.mul_rpow zero_le_two (le_max_iff.2 (Or.inl ha))
  have h4 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  calc (a + b) ^ p ≤ 2 ^ p * (max a b) ^ p := h2.trans_eq h3
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Four-term power bound `(a + b + c + d)^p ≤ 4^p (a^p + b^p + c^p + d^p)`. -/
lemma rpow_sum4_le {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hp : 0 ≤ p) :
    (a + b + c + d) ^ p ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  have h1 : a + b + c + d ≤ 2 * (max a b + max c d) := by
    linarith [le_max_left a b, le_max_right a b, le_max_left c d, le_max_right c d]
  have h2 : max a b + max c d ≤ 2 * max (max a b) (max c d) := by
    linarith [le_max_left (max a b) (max c d), le_max_right (max a b) (max c d)]
  have h4 : (a + b + c + d) ^ p ≤ (4 * max (max a b) (max c d)) ^ p :=
    Real.rpow_le_rpow (by linarith) (by linarith) hp
  have hmax_nn : 0 ≤ max (max a b) (max c d) :=
    le_trans ha (le_trans (le_max_left a b) (le_max_left _ _))
  have h5 : (4 * max (max a b) (max c d)) ^ p =
      4 ^ p * (max (max a b) (max c d)) ^ p :=
    Real.mul_rpow (by positivity) hmax_nn
  have h6 : (max (max a b) (max c d)) ^ p ≤ a ^ p + b ^ p + c ^ p + d ^ p := by
    have ha_nn : 0 ≤ a ^ p := Real.rpow_nonneg ha p
    have hb_nn : 0 ≤ b ^ p := Real.rpow_nonneg hb p
    have hc_nn : 0 ≤ c ^ p := Real.rpow_nonneg hc p
    have hd_nn : 0 ≤ d ^ p := Real.rpow_nonneg hd p
    rcases le_total (max a b) (max c d) with h | h
    · rw [max_eq_right h]
      rcases le_total c d with hcd | hcd
      · rw [max_eq_right hcd]; linarith
      · rw [max_eq_left hcd]; linarith
    · rw [max_eq_left h]
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith
      · rw [max_eq_left hab]; linarith
  calc (a + b + c + d) ^ p ≤ 4 ^ p * (max (max a b) (max c d)) ^ p := h4.trans_eq h5
    _ ≤ 4 ^ p * (a ^ p + b ^ p + c ^ p + d ^ p) := mul_le_mul_of_nonneg_left h6 (by positivity)

private lemma exp_convex_scale_le {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * y) - 1 ≤ t * (Real.exp y - 1) := by
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ y)
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  linarith

private lemma memLp_of_integrable_abs_rpow {μ : Measure R4} {f : R4 → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x : R4 ↦ |f x| ^ t) μ) :
    MemLp f (ENNReal.ofReal t) μ := by
  have ht_ne0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
  refine (memLp_norm_rpow_iff hf ht_ne0 ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.div_self ht_ne0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
    ENNReal.toReal_ofReal ht.le]
  simpa only [Real.norm_eq_abs] using hint

/-- Hölder integrability and norm product inequality for `f * g` on measures over `ℝ⁴`. -/
theorem holder_mul_integrable_and_bound {μ : Measure R4} {p q : ℝ}
    (hpq : p.HolderConjugate q) {f g : R4 → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun x : R4 ↦ |f x| ^ p) μ)
    (hg_int : Integrable (fun x : R4 ↦ |g x| ^ q) μ) :
    Integrable (fun x : R4 ↦ f x * g x) μ ∧
      ∫ x : R4, |f x * g x| ∂μ ≤
        (∫ x : R4, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x : R4, |g x| ^ q ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := zero_lt_one.trans hpq.lt
  have hq_pos : 0 < q := zero_lt_one.trans hpq.symm.lt
  have hf_lp : MemLp f (ENNReal.ofReal p) μ := memLp_of_integrable_abs_rpow hp_pos hf hf_int
  have hg_lp : MemLp g (ENNReal.ofReal q) μ := memLp_of_integrable_abs_rpow hq_pos hg hg_int
  have : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 := by
    have hconj : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
      ENNReal.holderConjugate_iff.2 (by
        rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
          ← ENNReal.ofReal_add (by positivity) (by positivity), hpq.inv_add_inv_eq_one,
          ENNReal.ofReal_one])
    exact inferInstance
  have hmul_int : Integrable (fun x : R4 ↦ f x * g x) μ := hf_lp.integrable_mul hg_lp
  have hf_abs_lp : MemLp (fun x : R4 ↦ |f x|) (ENNReal.ofReal p) μ :=
    memLp_of_integrable_abs_rpow hp_pos (continuous_abs.comp_aestronglyMeasurable hf)
      (by simpa only [abs_abs] using hf_int)
  have hg_abs_lp : MemLp (fun x : R4 ↦ |g x|) (ENNReal.ofReal q) μ :=
    memLp_of_integrable_abs_rpow hq_pos (continuous_abs.comp_aestronglyMeasurable hg)
      (by simpa only [abs_abs] using hg_int)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hf_abs_lp hg_abs_lp
  refine ⟨hmul_int, ?_⟩
  simpa only [abs_mul] using hcs

/-- Measurability of `(toH2 u).toL2CLM` on `(ℝ⁴, volume)`. -/
theorem aestronglyMeasurable_toL2 {a b : R4 → ℝ} (u : EnergySpace a b) :
    AEStronglyMeasurable (fun x : R4 ↦ ((toH2 u).toL2CLM : R4 → ℝ) x) volume :=
  aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)

/-- Dividing an `AEStronglyMeasurable` scalar function by `‖x‖ ^ β` preserves
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_div_norm_rpow {g : R4 → ℝ} (hg : AEStronglyMeasurable g volume)
    (β : ℝ) : AEStronglyMeasurable (fun x : R4 ↦ g x / ‖x‖ ^ β) volume :=
  (hg.aemeasurable.div (continuous_norm.measurable.pow_const β).aemeasurable).aestronglyMeasurable

/-- Measurability of `(e^{α u²} - 1) / ‖x‖^β` on `(ℝ⁴, volume)`. -/
theorem aestronglyMeasurable_exp_div_norm_rpow {a b : R4 → ℝ}
    (α β : ℝ) (u : EnergySpace a b) :
    AEStronglyMeasurable
      (fun x : R4 ↦ (Real.exp (α * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume :=
  aestronglyMeasurable_div_norm_rpow
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
      continuous_const).comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u)) β

/-- Global `L^q` integrability of `(e^{α u²} - 1) / ‖x‖^β` for `u ∈ H²(ℝ⁴)` and `β q < 4`. -/
theorem integrable_exp_div_norm_rpow_rpow {β α q : ℝ} (hβ0 : 0 ≤ β) (hq : 1 ≤ q)
    (hβq : β * q < 4) (hα : 0 < α) (u : H2R4) :
    Integrable (fun x : R4 ↦
      ((Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume := by
  have hmeas : AEStronglyMeasurable (fun x : R4 ↦
      ((Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume := by
    have hbase : AEStronglyMeasurable
        (fun x : R4 ↦ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) volume :=
      aestronglyMeasurable_div_norm_rpow
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub
          continuous_const).comp_aestronglyMeasurable
            (aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _))) β
    exact (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable hbase
  have hint_top := theorem_1_1_integrable (mul_nonneg hβ0 (by linarith)) hβq
    (mul_pos (by linarith : 0 < q) hα) u
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  refine hint_top.mono' hmeas ?_
  filter_upwards [hne0] with x hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hnn : 0 ≤ (Real.exp (α * (u.toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.rpow_nonneg hx_pos.le β)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q),
    Real.div_rpow (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.rpow_nonneg hx_pos.le β),
    ← Real.rpow_mul hx_pos.le]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
  have hlem := lemma_2_1_exp hq (Real.sqrt α * u.toL2CLM x)
  have hsq : (Real.sqrt α * u.toL2CLM x) ^ 2 = α * (u.toL2CLM x) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα.le]
  rwa [hsq, ← mul_assoc] at hlem

/-- Quantitative small-ball bound for `∫ ((e^{α k²} - 1) / ‖x‖^β)^q dx` with explicit
`‖k‖^{2q}` decay. -/
theorem exists_energySpace_exp_div_norm_rpow_memLp_small {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β α q : ℝ} (hβ0 : 0 ≤ β) (hq : 1 ≤ q) (hβq : β * q < 4)
    (hα : 0 < α) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ k : EnergySpace a b, ‖k‖ ≤ r₀ →
      Integrable (fun x : R4 ↦
        ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤
        (‖k‖ ^ 2 / r₀ ^ 2) ^ q * C := by
  have h1m : 0 < 1 - β * q / 4 := by linarith
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  let r₀ : ℝ := Real.sqrt (16 * π ^ 2 * (1 - β * q / 4) / (α * q))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))
  have hcrit : α * q * r₀ ^ 2 < 32 * π ^ 2 * (1 - β * q / 4) := by
    have hsq : r₀ ^ 2 = 16 * π ^ 2 * (1 - β * q / 4) / (α * q) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
    rw [hsq, mul_div_cancel₀ _ (by positivity)]
    linarith [mul_pos hpi2 h1m]
  obtain ⟨C, hC, hbd⟩ := exists_energySpace_exp_div_norm_rpow_memLp_bound hab hβ0 hq hβq hα
    hr₀_pos.le hcrit
  refine ⟨r₀, C, hr₀_pos, hC, fun k hk ↦ ?_⟩
  have hint_k := integrable_exp_div_norm_rpow_rpow hβ0 hq hβq hα (toH2 k)
  refine ⟨hint_k, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
      rw [EnergySpace.toH2_zero hab, map_zero]
      exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
    have hae0 :
        (fun x : R4 ↦
          ((Real.exp (α * ((toH2 (0 : EnergySpace a b)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q)
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hzero] with x hx
      rw [hx, Pi.zero_apply, zero_pow (by norm_num), mul_zero, Real.exp_zero, sub_self,
        zero_div, Real.zero_rpow (by linarith)]
    rw [integral_congr_ae hae0, integral_zero, norm_zero]
    positivity
  · have hknorm_pos : 0 < ‖k‖ := norm_pos_iff.2 hk0
    let w : EnergySpace a b := (r₀ / ‖k‖) • k
    have hw_norm : ‖w‖ ≤ r₀ := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hknorm_pos.ne']
    have hw_bd := hbd w hw_norm
    have hw_ae : ((toH2 w).toL2CLM : R4 → ℝ) =ᵐ[volume]
        fun x : R4 ↦ (r₀ / ‖k‖) * (toH2 k).toL2CLM x := by
      dsimp only [w]
      rw [EnergySpace.toH2_smul hab, map_smul]
      exact (ae_of_restrict_top (Lp.coeFn_smul (r₀ / ‖k‖) (toH2 k).toL2CLM)).mono fun x hx ↦ by
        rw [hx, Pi.smul_apply, smul_eq_mul]
    let t : ℝ := ‖k‖ ^ 2 / r₀ ^ 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hr₀_pos)]
      exact pow_le_pow_left₀ hknorm_pos.le hk 2
    have hpt :
        (fun x : R4 ↦ ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q)
        ≤ᵐ[volume] fun x : R4 ↦
          t ^ q * ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q := by
      filter_upwards [hw_ae] with x hwx
      have hexp_t : Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1 ≤
          t * (Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) := by
        have harg : α * ((toH2 k).toL2CLM x) ^ 2 = t * (α * ((toH2 w).toL2CLM x) ^ 2) := by
          rw [hwx, mul_pow, div_pow]
          dsimp only [t]
          field_simp
        rw [harg]
        exact exp_convex_scale_le ht0 ht1
      have hdiv_le : (Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β ≤
          t * ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hexp_t (Real.rpow_nonneg (norm_nonneg x) β)
      calc ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q
          ≤ (t * ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ q :=
            Real.rpow_le_rpow
              (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
                (Real.rpow_nonneg (norm_nonneg x) β))
              hdiv_le (by linarith)
        _ = t ^ q * ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q :=
            Real.mul_rpow ht0 (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
              (Real.rpow_nonneg (norm_nonneg x) β))
    calc ∫ x : R4, ((Real.exp (α * ((toH2 k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q
        ≤ ∫ x : R4, t ^ q * ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q :=
          integral_mono_ae hint_k (hw_bd.1.const_mul (t ^ q)) hpt
      _ = t ^ q * ∫ x : R4, ((Real.exp (α * ((toH2 w).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q :=
          integral_const_mul _ _
      _ ≤ t ^ q * C := mul_le_mul_of_nonneg_left hw_bd.2 (Real.rpow_nonneg ht0 q)

/-- Continuous embedding bound for `(|u| / ‖x‖^β)^p` in `L¹(ℝ⁴)` when `p ≥ 1` and `β p < 4`. -/
theorem exists_energySpace_div_norm_rpow_rpow_bound {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β p : ℝ} (hβ0 : 0 ≤ β) (hp : 1 ≤ p) (hβp : β * p < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EnergySpace a b,
      Integrable (fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p) volume ∧
      ∫ x : R4, (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p ≤ C * ‖u‖ ^ p := by
  let s : ℝ := subcritExp (β * p)
  have hs1 : 1 < s := subcritExp_one_lt hβp
  have hβps : β * p * s < 4 := mul_subcritExp_lt_four (mul_nonneg hβ0 (by linarith)) hβp
  let s' : ℝ := s / (s - 1)
  have hconj : s.HolderConjugate s' := holderConjugate_of_one_lt hs1
  have hs'1 : 1 < s' := hconj.symm.lt
  have hps'_ge1 : 1 ≤ p * s' := one_le_mul_of_one_le_of_one_le hp hs'1.le
  obtain ⟨C₁, hC₁, hL1⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab hps'_ge1
  obtain ⟨C₂, hC₂, hL2⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab hp
  have hrad_int : IntegrableOn (fun x : R4 ↦ ‖x‖ ^ (-(β * p * s))) (Metric.ball (0 : R4) 1)
      volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  let Ib : ℝ := ∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * p * s))
  have hIb_nn : 0 ≤ Ib := setIntegral_nonneg measurableSet_ball
    fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨C₁ ^ (1 / s') * (Ib + 1) ^ (1 / s) + C₂, by positivity, fun u ↦ ?_⟩
  have hmeas_div : AEStronglyMeasurable (fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p)
      volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_div_norm_rpow
        (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u)) β)
  have hu_p_int : Integrable (fun x : R4 ↦ |(toH2 u).toL2CLM x| ^ p) volume := by
    have hm := (energySpace_memLp_of_one_le hab hp u).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using hm
  have hout_int : IntegrableOn (fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p)
      (Metric.ball (0 : R4) 1)ᶜ volume := by
    refine hu_p_int.integrableOn.mono' hmeas_div.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (norm_nonneg x) β)) p),
      Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β)]
    exact div_le_self (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.one_le_rpow (Real.one_le_rpow hx hβ0) (by linarith))
  have hout_bd : ∫ x in (Metric.ball (0 : R4) 1)ᶜ, (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p ≤
      C₂ * ‖u‖ ^ p := by
    calc ∫ x in (Metric.ball (0 : R4) 1)ᶜ, (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p
        ≤ ∫ x in (Metric.ball (0 : R4) 1)ᶜ, |(toH2 u).toL2CLM x| ^ p := by
          refine setIntegral_mono_on hout_int hu_p_int.integrableOn measurableSet_ball.compl
            fun x hx ↦ ?_
          rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
          rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β)]
          exact div_le_self (Real.rpow_nonneg (abs_nonneg _) p)
            (Real.one_le_rpow (Real.one_le_rpow hx hβ0) (by linarith))
      _ ≤ ∫ x : R4, |(toH2 u).toL2CLM x| ^ p :=
          setIntegral_le_integral hu_p_int (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ C₂ * ‖u‖ ^ p := hL2 u
  let f₁ : R4 → ℝ := fun x ↦ |(toH2 u).toL2CLM x| ^ p
  let g₁ : R4 → ℝ := fun x ↦ ‖x‖ ^ (-(β * p))
  have hf₁_meas : AEStronglyMeasurable f₁ (volume.restrict (Metric.ball (0 : R4) 1)) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u))).restrict
  have hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Metric.ball (0 : R4) 1)) :=
    (continuous_norm.measurable.pow_const (-(β * p))).aestronglyMeasurable.restrict
  have hu_ps'_int : Integrable (fun x : R4 ↦ |(toH2 u).toL2CLM x| ^ (p * s')) volume := by
    have hm := (energySpace_memLp_of_one_le hab hps'_ge1 u).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p * s')] using hm
  have hf₁_int : Integrable (fun x : R4 ↦ |f₁ x| ^ s')
      (volume.restrict (Metric.ball (0 : R4) 1)) := by
    refine hu_ps'_int.integrableOn.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f₁]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      ← Real.rpow_mul (abs_nonneg _)]
  have hg₁_int : Integrable (fun x : R4 ↦ |g₁ x| ^ s)
      (volume.restrict (Metric.ball (0 : R4) 1)) := by
    refine hrad_int.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g₁]
    rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_mul (norm_nonneg x), neg_mul]
  obtain ⟨hin_mul, hin_cs⟩ := holder_mul_integrable_and_bound hconj.symm hf₁_meas hg₁_meas
    hf₁_int hg₁_int
  have hfg_ae : (fun x : R4 ↦ f₁ x * g₁ x) =ᵐ[volume.restrict (Metric.ball (0 : R4) 1)]
      fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p := by
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [f₁, g₁]
    rw [Real.rpow_neg (norm_nonneg x),
      Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β),
      ← Real.rpow_mul (norm_nonneg x) β p, div_eq_mul_inv]
  have hin_int : IntegrableOn (fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p)
      (Metric.ball (0 : R4) 1) volume := hin_mul.congr hfg_ae
  have htot_int : Integrable (fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R4) 1)]
    exact hin_int.union hout_int
  have hfg_abs_ae : (fun x : R4 ↦ |f₁ x * g₁ x|) =ᵐ[volume.restrict (Metric.ball (0 : R4) 1)]
      fun x : R4 ↦ (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p :=
    hfg_ae.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (norm_nonneg x) β)) p)]
  rw [integral_congr_ae hfg_abs_ae] at hin_cs
  have hf₁_rpow : ∫ x in Metric.ball (0 : R4) 1, |f₁ x| ^ s' ≤ C₁ * ‖u‖ ^ (p * s') := by
    calc ∫ x in Metric.ball (0 : R4) 1, |f₁ x| ^ s'
        = ∫ x in Metric.ball (0 : R4) 1, |(toH2 u).toL2CLM x| ^ (p * s') :=
          setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
            dsimp only [f₁]
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
              ← Real.rpow_mul (abs_nonneg _)]
      _ ≤ ∫ x : R4, |(toH2 u).toL2CLM x| ^ (p * s') :=
          setIntegral_le_integral hu_ps'_int (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ C₁ * ‖u‖ ^ (p * s') := hL1 u
  have hg₁_rpow : ∫ x in Metric.ball (0 : R4) 1, |g₁ x| ^ s = Ib := by
    dsimp only [Ib]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by
      dsimp only [g₁]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        ← Real.rpow_mul (norm_nonneg x), neg_mul]
  have hin_bd : ∫ x in Metric.ball (0 : R4) 1, (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p ≤
      C₁ ^ (1 / s') * (Ib + 1) ^ (1 / s) * ‖u‖ ^ p := by
    calc ∫ x in Metric.ball (0 : R4) 1, (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p
        ≤ (∫ x in Metric.ball (0 : R4) 1, |f₁ x| ^ s') ^ (1 / s') *
            (∫ x in Metric.ball (0 : R4) 1, |g₁ x| ^ s) ^ (1 / s) := hin_cs
      _ ≤ (C₁ * ‖u‖ ^ (p * s')) ^ (1 / s') * (Ib + 1) ^ (1 / s) := by
          rw [hg₁_rpow]
          gcongr
          linarith
      _ = C₁ ^ (1 / s') * (Ib + 1) ^ (1 / s) * ‖u‖ ^ p := by
          rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg (norm_nonneg u) _),
            ← Real.rpow_mul (norm_nonneg u)]
          have hexp : p * s' * (1 / s') = p := by field_simp
          rw [hexp]; ring
  refine ⟨htot_int, ?_⟩
  rw [← integral_add_compl measurableSet_ball htot_int]
  linarith

/-- Global `L^p` integrability and subcritical Hölder bound for
`(|w₁|^c * (e^{α w₂²} - 1) / ‖x‖^β)^p`. -/
theorem integrable_rpow_mul_exp_div_norm_rpow_rpow {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {β α c p : ℝ} (hβ0 : 0 ≤ β) (hp : 1 ≤ p) (hβp : β * p < 4)
    (hα : 0 < α) (hc : 1 ≤ c) (w₁ w₂ : EnergySpace a b) :
    Integrable (fun x : R4 ↦
      (|(toH2 w₁).toL2CLM x| ^ c *
        ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p) volume ∧
    ∀ {s₁ : ℝ}, 1 < s₁ → β * p * s₁ < 4 →
      ∫ x : R4,
        (|(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p ≤
        (∫ x : R4, |(toH2 w₁).toL2CLM x| ^ (c * p * (s₁ / (s₁ - 1)))) ^ (1 / (s₁ / (s₁ - 1))) *
          (∫ x : R4, ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) /
            ‖x‖ ^ β) ^ (p * s₁)) ^ (1 / s₁) := by
  have hstep : ∀ {s₁ : ℝ}, 1 < s₁ → β * p * s₁ < 4 →
      Integrable (fun x : R4 ↦
        (|(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p) volume ∧
      ∫ x : R4,
        (|(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p ≤
        (∫ x : R4, |(toH2 w₁).toL2CLM x| ^ (c * p * (s₁ / (s₁ - 1)))) ^ (1 / (s₁ / (s₁ - 1))) *
          (∫ x : R4, ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) /
            ‖x‖ ^ β) ^ (p * s₁)) ^ (1 / s₁) := by
    intro s₁ hs₁ hβps₁
    let s₁' : ℝ := s₁ / (s₁ - 1)
    have hconj : s₁.HolderConjugate s₁' := holderConjugate_of_one_lt hs₁
    have hs₁'1 : 1 < s₁' := hconj.symm.lt
    have hq_ge1 : 1 ≤ c * p * s₁' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hp) hs₁'1.le
    let f₁ : R4 → ℝ := fun x ↦ |(toH2 w₁).toL2CLM x| ^ (c * p)
    let g₁ : R4 → ℝ := fun x ↦
      ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ p
    have hf₁_meas : AEStronglyMeasurable f₁ volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 w₁))
    have hg₁_meas : AEStronglyMeasurable g₁ volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        (aestronglyMeasurable_exp_div_norm_rpow α β w₂)
    have hw₁_int : Integrable (fun x : R4 ↦ |(toH2 w₁).toL2CLM x| ^ (c * p * s₁')) volume := by
      have hm := (energySpace_memLp_of_one_le hab hq_ge1 w₁).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ c * p * s₁')] using hm
    have hf₁_int : Integrable (fun x : R4 ↦ |f₁ x| ^ s₁') volume := by
      refine hw₁_int.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [f₁]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    have hg₁_int : Integrable (fun x : R4 ↦ |g₁ x| ^ s₁) volume := by
      have hps₁ : 1 ≤ p * s₁ := one_le_mul_of_one_le_of_one_le hp hs₁.le
      have hint_exp := integrable_exp_div_norm_rpow_rpow hβ0 hps₁
        (by simpa only [mul_assoc] using hβps₁) hα (toH2 w₂)
      refine hint_exp.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g₁]
      have hnn : 0 ≤ (Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
        div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn]
    obtain ⟨hmul_int, hmul_cs⟩ := holder_mul_integrable_and_bound hconj.symm hf₁_meas hg₁_meas
      hf₁_int hg₁_int
    have hcongr : ∀ x : R4,
        (|(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p =
        f₁ x * g₁ x := fun x ↦ by
      have hnn : 0 ≤ (Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
        div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) c) hnn,
        ← Real.rpow_mul (abs_nonneg _)]
    have hmul_int' := hmul_int.congr (Eventually.of_forall fun x ↦ (hcongr x).symm)
    refine ⟨hmul_int', ?_⟩
    have hcongr_abs : ∀ x : R4,
        (|(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p =
        |f₁ x * g₁ x| := fun x ↦ by
      have hnn : 0 ≤ f₁ x * g₁ x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)) p)
      rw [hcongr x, abs_of_nonneg hnn]
    have h1 : ∫ x : R4, |f₁ x| ^ s₁' = ∫ x : R4, |(toH2 w₁).toL2CLM x| ^ (c * p * s₁') :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [f₁]
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)])
    have h2 : ∫ x : R4, |g₁ x| ^ s₁ =
        ∫ x : R4, ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ (p * s₁) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [g₁]
        have hnn : 0 ≤ (Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β :=
          div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
            (Real.rpow_nonneg (norm_nonneg x) β)
        rw [abs_of_nonneg (Real.rpow_nonneg hnn p), ← Real.rpow_mul hnn])
    calc ∫ x : R4,
          (|(toH2 w₁).toL2CLM x| ^ c *
            ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p
        = ∫ x : R4, |f₁ x * g₁ x| := integral_congr_ae (Eventually.of_forall hcongr_abs)
      _ ≤ (∫ x : R4, |f₁ x| ^ s₁') ^ (1 / s₁') * (∫ x : R4, |g₁ x| ^ s₁) ^ (1 / s₁) := hmul_cs
      _ = (∫ x : R4, |(toH2 w₁).toL2CLM x| ^ (c * p * s₁')) ^ (1 / s₁') *
            (∫ x : R4, ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) /
              ‖x‖ ^ β) ^ (p * s₁)) ^ (1 / s₁) := by rw [h1, h2]
  exact ⟨(hstep (subcritExp_one_lt hβp)
      (by simpa only [mul_assoc] using
        mul_subcritExp_lt_four (mul_nonneg hβ0 (by linarith)) hβp)).1,
    fun hs₁ hβps₁ ↦ (hstep hs₁ hβps₁).2⟩

/-- Global integrability of `x ↦ F(x, u(x)) / ‖x‖^β` on `ℝ⁴` under `(A_1)`, `(A_2)`, `(H_1)`,
and `0 ≤ β < 4` (`dim4-2.tex` line 547). -/
theorem integrable_potentialF_div_norm_rpow {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦ potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β) volume := by
  obtain ⟨C₁, C₂, γ, hC₁, hC₂, hγ, hpot⟩ := h1.potential_bound
  have hα₀ := h1.alpha_pos
  have hmeas : AEStronglyMeasurable
      (fun x : R4 ↦ potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β) volume :=
    aestronglyMeasurable_div_norm_rpow
      ((continuous_uncurry_potentialF hf_cont).comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u))) β
  have hint1 : Integrable (fun x : R4 ↦ C₁ * (((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β)) volume :=
    (integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 u)).const_mul C₁
  have hint2 : Integrable (fun x : R4 ↦ C₂ * (|(toH2 u).toL2CLM x| ^ (γ + 1) *
      ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ (1 : ℝ)) volume :=
    ((integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 le_rfl (by linarith) hα₀
      (by linarith : 1 ≤ γ + 1) u u).1).const_mul C₂
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  refine (hint1.add hint2).mono' hmeas ?_
  filter_upwards [hne0] with x hx0
  have hx_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) β
  have hbd := hpot x ((toH2 u).toL2CLM x)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
  simp only [Pi.add_apply, Real.rpow_one]
  calc |potentialF f x ((toH2 u).toL2CLM x)|
      ≤ C₁ * ((toH2 u).toL2CLM x) ^ 2 +
          C₂ * |(toH2 u).toL2CLM x| ^ (γ + 1) *
            (Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) := hbd
    _ = (C₁ * (((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
          C₂ * (|(toH2 u).toL2CLM x| ^ (γ + 1) *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) * ‖x‖ ^ β := by
        field_simp [hx_pos.ne']

/-- Global integrability and subcritical Hölder bound for `|w₁|^c * (e^{α w₂²} - 1) / |x|^β`. -/
theorem integrable_abs_rpow_mul_exp_div_norm_rpow {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β α c : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα : 0 < α) (hc : 1 ≤ c)
    (w₁ w₂ : EnergySpace a b) :
    Integrable (fun x : R4 ↦
      |(toH2 w₁).toL2CLM x| ^ c *
        ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) volume ∧
    ∀ {s₁ : ℝ}, 1 < s₁ → β * s₁ < 4 →
      ∫ x : R4,
        |(toH2 w₁).toL2CLM x| ^ c *
          ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ≤
        (∫ x : R4, |(toH2 w₁).toL2CLM x| ^ (c * (s₁ / (s₁ - 1)))) ^ (1 / (s₁ / (s₁ - 1))) *
          (∫ x : R4, ((Real.exp (α * ((toH2 w₂).toL2CLM x) ^ 2) - 1) /
            ‖x‖ ^ β) ^ s₁) ^ (1 / s₁) := by
  have h := integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 le_rfl (by linarith) hα hc w₁ w₂
  simpa only [Real.rpow_one, mul_one, one_mul] using h

private theorem lp_subcrit_holder_mul_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4) {g : R4 → ℝ} (hg : AEStronglyMeasurable g volume)
    (hg_lp : Integrable (fun x : R4 ↦ |g x / ‖x‖ ^ β| ^ subcritExp β) volume) :
    ∃ C_v : ℝ, 0 < C_v ∧
      (∀ v : EnergySpace a b,
        Integrable (fun x : R4 ↦ g x / ‖x‖ ^ β * (toH2 v).toL2CLM x) volume ∧
        |∫ x : R4, g x / ‖x‖ ^ β * (toH2 v).toL2CLM x| ≤
          (∫ x : R4, |g x / ‖x‖ ^ β| ^ subcritExp β) ^ (1 / subcritExp β) *
            C_v ^ (1 / (subcritExp β / (subcritExp β - 1))) * ‖v‖) := by
  let p : ℝ := subcritExp β
  let q : ℝ := p / (p - 1)
  have hp1 : 1 < p := subcritExp_one_lt hβ4
  have hp2 : p ≤ 3 / 2 := subcritExp_le_three_halves hβ0
  have hconj : p.HolderConjugate q := holderConjugate_of_one_lt hp1
  have hq2 : 2 ≤ q := two_le_conj_of_le_two hp1 (by linarith)
  have hq1 : 1 ≤ q := by linarith
  obtain ⟨C_v, hC_v, hv_bd⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab hq1
  refine ⟨C_v, hC_v, fun v ↦ ?_⟩
  have hf_meas : AEStronglyMeasurable (fun x : R4 ↦ g x / ‖x‖ ^ β) volume :=
    aestronglyMeasurable_div_norm_rpow hg β
  have hv_meas : AEStronglyMeasurable (fun x : R4 ↦ (toH2 v).toL2CLM x) volume :=
    aestronglyMeasurable_toL2 v
  have hv_int : Integrable (fun x : R4 ↦ |(toH2 v).toL2CLM x| ^ q) volume := by
    have hm := (energySpace_memLp_of_one_le hab hq1 v).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hm
  obtain ⟨hmul_int, hmul_cs⟩ := holder_mul_integrable_and_bound hconj hf_meas hv_meas hg_lp hv_int
  refine ⟨hmul_int, ?_⟩
  have hnorm_v : (∫ x : R4, |(toH2 v).toL2CLM x| ^ q) ^ (1 / q) ≤ C_v ^ (1 / q) * ‖v‖ := by
    have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      (hv_bd v) (by positivity : 0 ≤ 1 / q)
    rw [Real.mul_rpow hC_v.le (Real.rpow_nonneg (norm_nonneg v) q),
      ← Real.rpow_mul (norm_nonneg v)] at h1
    have hq_ne : q ≠ 0 := by linarith
    simpa only [mul_one_div_cancel hq_ne, Real.rpow_one] using h1
  have hfg_nn : 0 ≤ (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  calc |∫ x : R4, g x / ‖x‖ ^ β * (toH2 v).toL2CLM x|
      ≤ ∫ x : R4, |g x / ‖x‖ ^ β * (toH2 v).toL2CLM x| := abs_integral_le_integral_abs
    _ ≤ (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) *
          (∫ x : R4, |(toH2 v).toL2CLM x| ^ q) ^ (1 / q) := hmul_cs
    _ ≤ (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) * (C_v ^ (1 / q) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hnorm_v hfg_nn
    _ = (∫ x : R4, |g x / ‖x‖ ^ β| ^ p) ^ (1 / p) * C_v ^ (1 / q) * ‖v‖ := by ring

private theorem integrable_f_div_norm_rpow_rpow {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦
      |f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| ^ subcritExp β) volume := by
  let p : ℝ := subcritExp β
  have hp1 : 1 < p := subcritExp_one_lt hβ4
  have hβp : β * p < 4 := mul_subcritExp_lt_four hβ0 hβ4
  obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
  have hα₀ := h1.alpha_pos
  have hmeas : AEStronglyMeasurable
      (fun x : R4 ↦ |f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| ^ p) volume :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable
        (aestronglyMeasurable_div_norm_rpow
          (hf_cont.comp_aestronglyMeasurable
            (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u))) β))
  have hint1 : Integrable (fun x : R4 ↦ (2 * b₁) ^ p * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p)
      volume :=
    ((exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hp1.le hβp).choose_spec.2 u).1.const_mul _
  have hint2 : Integrable (fun x : R4 ↦ (2 * b₂) ^ p *
      (|(toH2 u).toL2CLM x| ^ γ *
        ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p) volume :=
    (integrable_rpow_mul_exp_div_norm_rpow_rpow hab hβ0 hp1.le hβp hα₀ hγ u u).1.const_mul _
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  refine (hint1.add hint2).mono' hmeas ?_
  filter_upwards [hne0] with x hx0
  have hx_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) β
  have hpt : |f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| ≤
      b₁ * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) +
      b₂ * (|(toH2 u).toL2CLM x| ^ γ *
        ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) := by
    rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    calc |f x ((toH2 u).toL2CLM x)|
        ≤ b₁ * |(toH2 u).toL2CLM x| +
            b₂ * |(toH2 u).toL2CLM x| ^ γ *
              (Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) := hbd x _
      _ = (b₁ * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) +
            b₂ * (|(toH2 u).toL2CLM x| ^ γ *
              ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) * ‖x‖ ^ β := by
          field_simp [hx_pos.ne']
  have hA_nn : 0 ≤ b₁ * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) := by positivity
  have hB_nn : 0 ≤ b₂ * (|(toH2 u).toL2CLM x| ^ γ *
      ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) :=
    mul_nonneg hb₂.le (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hx_pos.le))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  calc |f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| ^ p
      ≤ (b₁ * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) +
          b₂ * (|(toH2 u).toL2CLM x| ^ γ *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) hpt (by linarith)
    _ ≤ 2 ^ p * ((b₁ * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β)) ^ p +
          (b₂ * (|(toH2 u).toL2CLM x| ^ γ *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) ^ p) :=
        rpow_add_le_two_rpow_mul hA_nn hB_nn (by linarith)
    _ = (2 * b₁) ^ p * (|(toH2 u).toL2CLM x| / ‖x‖ ^ β) ^ p +
          (2 * b₂) ^ p * (|(toH2 u).toL2CLM x| ^ γ *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) ^ p := by
        rw [Real.mul_rpow hb₁.le (div_nonneg (abs_nonneg _) hx_pos.le),
          Real.mul_rpow hb₂.le (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hx_pos.le)),
          Real.mul_rpow zero_le_two hb₁.le, Real.mul_rpow zero_le_two hb₂.le]
        ring

/-- Global integrability of `x ↦ f(x, u(x)) / |x|^β * v(x)` for `u, v ∈ EnergySpace a b`
under `(A_1)`, `(A_2)`, `(H_1)`, and `0 ≤ β < 4`. -/
theorem integrable_f_div_norm_rpow_mul {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u v : EnergySpace a b) :
    Integrable (fun x : R4 ↦
      f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) volume := by
  have hg_meas : AEStronglyMeasurable (fun x : R4 ↦ f x ((toH2 u).toL2CLM x)) volume :=
    hf_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u))
  have hg_lp := integrable_f_div_norm_rpow_rpow hab hf_cont h1 hβ0 hβ4 u
  exact ((lp_subcrit_holder_mul_bound hab hβ0 hβ4 hg_meas hg_lp).choose_spec.2 v).1

/-- Bounded linear functional `v ↦ ∫_{ℝ⁴} (f(x, u(x)) / |x|^β) v(x) dx` representing the
Fréchet derivative of `nonlinPotentialTerm a b f β` at `u : EnergySpace a b`. -/
def nonlinPotentialDerivCLM {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u : EnergySpace a b) : StrongDual ℝ (EnergySpace a b) :=
  let hg_meas : AEStronglyMeasurable (fun x : R4 ↦ f x ((toH2 u).toL2CLM x)) volume :=
    hf_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u))
  let hg_lp := integrable_f_div_norm_rpow_rpow hab hf_cont h1 hβ0 hβ4 u
  let hpack := lp_subcrit_holder_mul_bound hab hβ0 hβ4 hg_meas hg_lp
  let L : EnergySpace a b →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x
      map_add' := fun v₁ v₂ ↦ by
        have hint₁ := (hpack.choose_spec.2 v₁).1
        have hint₂ := (hpack.choose_spec.2 v₂).1
        have hae : (fun x : R4 ↦ f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 (v₁ + v₂)).toL2CLM x)
            =ᵐ[volume] fun x : R4 ↦
              f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v₁).toL2CLM x +
              f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v₂).toL2CLM x := by
          rw [EnergySpace.toH2_add hab, map_add]
          filter_upwards [ae_of_restrict_top
            (Lp.coeFn_add (toH2 v₁).toL2CLM (toH2 v₂).toL2CLM)] with x hx
          rw [hx, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add hint₁ hint₂]
      map_smul' := fun c v ↦ by
        have hae : (fun x : R4 ↦ f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 (c • v)).toL2CLM x)
            =ᵐ[volume] fun x : R4 ↦
              c * (f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) := by
          rw [EnergySpace.toH2_smul hab, map_smul]
          filter_upwards [ae_of_restrict_top (Lp.coeFn_smul c (toH2 v).toL2CLM)] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  L.mkContinuous
    ((∫ x : R4, |f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| ^ subcritExp β) ^ (1 / subcritExp β) *
      hpack.choose ^ (1 / (subcritExp β / (subcritExp β - 1))))
    fun v ↦ by
      change |L v| ≤ _
      exact (hpack.choose_spec.2 v).2

/-- Evaluation of `nonlinPotentialDerivCLM`. -/
@[simp] theorem nonlinPotentialDerivCLM_apply {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (u v : EnergySpace a b) :
    nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 u v =
      ∫ x : R4, f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x := by
  dsimp only [nonlinPotentialDerivCLM]
  rw [LinearMap.mkContinuous_apply]
  rfl

end Papers.arxiv_1105_1528

end
