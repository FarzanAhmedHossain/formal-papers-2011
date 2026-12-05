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

public import Papers.arxiv_1105_1528.FunctionalRegularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Variational Geometry of `J_ε` and `J` on `EnergySpace`

Establishes the mountain-pass and Ekeland variational geometry for the functionals `J_ε` and `J`
on `EnergySpace a b`, together with the normalized truncated-log Adams test sequence `φ_n` and the
subcritical min-max energy estimate (`Lemma 3.1`–`Lemma 3.4` of Yunyan Yang, *Adams type
inequalities and related elliptic partial differential equations in dimension four*,
`arXiv:1105.1528v1`).

## Main declarations
- `lemma_3_1_of_ne_zero`, `lemma_3_1`: `J_ε(t u) → -∞` as `t → +∞` along nonzero rays (`Lemma 3.1`).
- `exists_nonlinPotentialTerm_le_sq_on_closedBall`, `bddBelow_energyFunctional_closedBall`:
  uniform quadratic bound on `nonlinPotentialTerm` and lower bound on `J_ε` on subcritical balls.
- `lemma_3_2_eps`, `lemma_3_2_zero`: mountain-pass sphere barrier for `J_ε` and `J` (`Lemma 3.2`).
- `lemma_3_3`: negative energy valley near `0` for `J_ε` when `ε > 0` and `h ≠ 0` (`Lemma 3.3`).
- `adamsUnnormTestFunc_memEnergySpace`, `adamsNormalizedTestFunc`,
  `norm_adamsNormalizedTestFunc`, `adamsNormalizedTestFunc_inner_ball_lower`,
  `adamsNormalizedTestFunc_nonneg_ae`, `adamsNormalizedTestFunc_unit_ball_pos`: normalized Adams
  test sequence `φ_n` in `EnergySpace a b`.
- `lemma_3_4`, `lemma_3_4_of_hypH5`, `energyFunctional_max_ray_lt_of_hypH5`: min-max level bound
  below `(16π² / α₀)(1 - β / 4)` (`Lemma 3.4`).

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 604–839:
`Lemma 3.1`, `Lemma 3.2`, `Lemma 3.3`, eq. (3.14), and `Lemma 3.4`).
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

private theorem integrable_of_restrict_top {f : R4 → ℝ}
    (h : Integrable f ((volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4))) :
    Integrable f volume := by rwa [volume_restrict_top_eq] at h

private theorem toH2_smul_toL2CLM_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (c : ℝ)
    (u : EnergySpace a b) :
    ((toH2 (c • u)).toL2CLM : R4 → ℝ) =ᵐ[volume] fun x : R4 ↦ c * (toH2 u).toL2CLM x := by
  rw [EnergySpace.toH2_smul hab, map_smul]
  exact (ae_of_restrict_top (Lp.coeFn_smul c (toH2 u).toL2CLM)).mono fun _ hx ↦ by
    rw [hx, Pi.smul_apply, smul_eq_mul]

private theorem toH2_zero_toL2CLM_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
  rw [EnergySpace.toH2_zero hab, map_zero]
  exact (ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)).mono fun _ hx ↦ by rw [hx]; rfl

private theorem volume_ball_R4 {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : R4) r) = π ^ 2 / 2 * r ^ 4 := by
  rw [Measure.real, EuclideanSpace.volume_ball (Fin 4) 0 r, Fintype.card_fin,
    show (↑(4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_two]
  have hpi4 : √π ^ (4 : ℕ) = π ^ 2 := by
    calc √π ^ (4 : ℕ) = (√π ^ 2) ^ 2 := by ring
      _ = π ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hpi4, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast; ring

private theorem memEnergySpace_of_compactSupport {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {u : H2R4} (hsupp : ∃ R > 0, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R4) R →
      u.toL2CLM x = 0 ∧ (weakGrad u : R4 → R4) x = 0 ∧ u.laplacianCLM x = 0) :
    MemEnergySpace a b u := by
  obtain ⟨R, _, hu_supp⟩ := hsupp
  obtain ⟨Ca, hCa⟩ := (isCompact_closedBall (0 : R4) R).bddAbove_image hab.continuous_a.continuousOn
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : R4) R).bddAbove_image hab.continuous_b.continuousOn
  have hmeas : AEStronglyMeasurable
      (fun x : R4 ↦ a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2 + b x * (u.toL2CLM x) ^ 2) volume :=
    (hab.continuous_a.aestronglyMeasurable.mul
      ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).norm.pow 2)).add
      (hab.continuous_b.aestronglyMeasurable.mul
        ((aestronglyMeasurable_of_restrict_top (Lp.aestronglyMeasurable _)).pow 2))
  have hint_wg : Integrable (fun x : R4 ↦ ‖(weakGrad u : R4 → R4) x‖ ^ 2) volume :=
    integrable_of_restrict_top (Lp.memLp (weakGrad u)).norm.integrable_sq
  have hint_val : Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      integrable_of_restrict_top (Lp.memLp u.toL2CLM).integrable_sq
  refine (memEnergySpace_def a b u).2
    (((hint_wg.const_mul (max Ca 0)).add (hint_val.const_mul (max Cb 0))).mono' hmeas ?_)
  filter_upwards [hu_supp] with x hxs
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg (hab.nonneg_a x) (sq_nonneg _))
    (mul_nonneg (hab.nonneg_b x) (sq_nonneg _)))]
  by_cases hx : x ∈ closedBall (0 : R4) R
  · exact add_le_add
      (mul_le_mul_of_nonneg_right ((hCa ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((hCb ⟨x, hx, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _))
  · obtain ⟨h0, hg0, _⟩ := hxs hx
    rw [h0, hg0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    exact add_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))
      (mul_nonneg (le_max_right _ _) (sq_nonneg _))

/-! ### Lemma 3.1: Coercivity to `-∞` along rays (`dim4-2.tex` L604–616) -/

private lemma potentialF_ge_ray_rpow {f : R4 → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) {μ : ℝ}
    (hμ_ineq : ∀ (x : R4) (s : ℝ), s ≠ 0 → μ * potentialF f x s ≤ s * f x s)
    (x : R4) {σ r : ℝ} (hσ : σ ≠ 0) (hr : 1 ≤ r) :
    potentialF f x σ * r ^ μ ≤ potentialF f x (σ * r) := by
  have hF_cont : Continuous (potentialF f x) :=
    (continuous_uncurry_potentialF hf_cont).comp (continuous_const.prodMk continuous_id)
  let g : ℝ → ℝ := fun t ↦ potentialF f x (σ * t) * t ^ (-μ)
  have hg_cont : ContinuousOn g (Ici 1) :=
    (hF_cont.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (zero_lt_one.trans_le ht).ne')
  have hg_deriv : ∀ t ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt g
        (((σ * t) * f x (σ * t) - μ * potentialF f x (σ * t)) * t ^ (-μ - 1))
        (interior (Ici 1)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlin : HasDerivAt (fun u : ℝ ↦ σ * u) σ t :=
      ((hasDerivAt_id' t).const_mul σ).congr_deriv (mul_one σ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ potentialF f x (σ * u)) (f x (σ * t) * σ) t :=
      (hasDerivAt_potentialF hf_cont x (σ * t)).comp t hlin
    have hd1 : HasDerivAt (fun u : ℝ ↦ potentialF f x (σ * u)) (σ * f x (σ * t)) t :=
      hcomp.congr_deriv (mul_comm _ _)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ (-μ)) ((-μ) * t ^ (-μ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hpow : t ^ (-μ) = t * t ^ (-μ - 1) := by
      calc t ^ (-μ) = t ^ (1 + (-μ - 1)) := by ring_nf
        _ = t ^ (1 : ℝ) * t ^ (-μ - 1) := Real.rpow_add ht0 1 (-μ - 1)
        _ = t * t ^ (-μ - 1) := by rw [Real.rpow_one]
    have hder : (σ * f x (σ * t)) * t ^ (-μ) + potentialF f x (σ * t) * ((-μ) * t ^ (-μ - 1)) =
        ((σ * t) * f x (σ * t) - μ * potentialF f x (σ * t)) * t ^ (-μ - 1) := by
      rw [hpow]; ring
    exact ((hd1.mul hd2).congr_deriv hder).hasDerivWithinAt
  have hg_mono : MonotoneOn g (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hg_cont hg_deriv fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (sub_nonneg.2 (hμ_ineq x (σ * t) (mul_ne_zero hσ ht0.ne')))
      (Real.rpow_nonneg ht0.le _)
  have h1r : g 1 ≤ g r := hg_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr
  dsimp only [g] at h1r
  rw [mul_one, Real.one_rpow, mul_one] at h1r
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hmul := mul_le_mul_of_nonneg_right h1r (Real.rpow_nonneg hr0.le μ)
  have hcancel : r ^ (-μ) * r ^ μ = 1 := by
    rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  rwa [mul_assoc, hcancel, mul_one] at hmul

private lemma potentialF_ge_min_rpow_of_one_le {f : R4 → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) {μ : ℝ}
    (hμ_ineq : ∀ (x : R4) (s : ℝ), s ≠ 0 → μ * potentialF f x s ≤ s * f x s)
    (x : R4) {s : ℝ} (hs : 1 ≤ |s|) :
    min (potentialF f x 1) (potentialF f x (-1)) * |s| ^ μ ≤ potentialF f x s := by
  rcases le_or_gt 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at hs ⊢
    have h1 := potentialF_ge_ray_rpow hf_cont hμ_ineq x one_ne_zero hs
    rw [one_mul] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs0 μ)).trans h1
  · rw [abs_of_neg hs0] at hs ⊢
    have h1 := potentialF_ge_ray_rpow hf_cont hμ_ineq x (neg_ne_zero.2 one_ne_zero) hs
    rw [neg_one_mul, neg_neg] at h1
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (neg_nonneg.2 hs0.le) μ)).trans h1

/-- **Lemma 3.1** (`dim4-2.tex` lines 604–616): for every nonzero `u ∈ EnergySpace a b`,
`J_ε(t u) → -∞` as `t → +∞` under `(A_1)`, `(A_2)`, `(H_1)`, and `(H_2)`. -/
theorem lemma_3_1_of_ne_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) {u : EnergySpace a b} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ ↦ energyFunctional a b f β ε h (t • u)) atTop atBot := by
  obtain ⟨μ, hμ2, hμ_cond⟩ := (hypH2_def f).1 h2
  have hμ_pos : 0 < μ := by linarith
  let u_val : R4 → ℝ := fun x ↦ (toH2 u).toL2CLM x
  have hnot_ae0 : ¬ (u_val =ᵐ[volume] fun _ ↦ (0 : ℝ)) := by
    intro h0
    have hL2 : (toH2 u).toL2CLM = 0 := by
      refine Lp.ext ?_
      rw [← volume_restrict_top_eq] at h0
      exact h0.trans (EventuallyEq.symm (Lp.coeFn_zero ℝ 2 _))
    have hH2 : toH2 u = 0 :=
      TauCeti.LaplacianH2Space.toL2CLM_injective (hL2.trans (map_zero _).symm)
    exact hu (EnergySpace.ext_toH2 (hH2.trans (EnergySpace.toH2_zero hab).symm))
  have hS_ne0 : volume {x : R4 | u_val x ≠ 0} ≠ 0 := fun hnull ↦
    hnot_ae0 (by rw [EventuallyEq, ae_iff]; exact hnull)
  let E : ℕ → Set R4 := fun k ↦ closedBall (0 : R4) (k + 1 : ℕ) ∩
    {x : R4 | (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ |u_val x|}
  have hS_sub : {x : R4 | u_val x ≠ 0} ⊆ ⋃ k : ℕ, E k := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖x‖
    let k : ℕ := max m k₀
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hk₀.trans (by exact_mod_cast le_trans (le_max_right m k₀) (Nat.le_succ k))
    · have hk1 : (m + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (le_max_left m k₀)
      exact (one_div_le_one_div_of_le (by positivity) hk1).trans hm.le
  have hk_ex : ∃ k : ℕ, volume (E k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS_ne0 (measure_mono_null hS_sub (measure_iUnion_null hall))
  obtain ⟨k, hk_ne0⟩ := hk_ex
  let m : ℕ := k + 1
  let E₀ : Set R4 := E k
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.succ_pos k
  have hE₀_fin : volume E₀ < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top
  have hE₀_meas : MeasurableSet E₀ :=
    isClosed_closedBall.measurableSet.inter
      (measurableSet_le measurable_const
        (continuous_abs.measurable.comp (Lp.stronglyMeasurable (toH2 u).toL2CLM).measurable))
  have hE₀_vol_pos : 0 < volume.real E₀ := ENNReal.toReal_pos hk_ne0 hE₀_fin.ne
  let g_min : R4 → ℝ := fun x ↦ min (potentialF f x 1) (potentialF f x (-1))
  have hg_cont : Continuous g_min :=
    ((continuous_uncurry_potentialF hf_cont).comp (continuous_id.prodMk continuous_const)).min
      ((continuous_uncurry_potentialF hf_cont).comp (continuous_id.prodMk continuous_const))
  obtain ⟨x₀, _, hx₀_min⟩ := (isCompact_closedBall (0 : R4) (m : ℝ)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hm_pos.le⟩ hg_cont.continuousOn
  let c₁ : ℝ := g_min x₀
  have hc₁_pos : 0 < c₁ :=
    lt_min (h2.potential_pos one_ne_zero) (h2.potential_pos (neg_ne_zero.2 one_ne_zero))
  let A : ℝ := c₁ * (m : ℝ) ^ (-(μ + β)) * volume.real E₀
  have hA_pos : 0 < A := by positivity
  have hpot_lb : ∀ t : ℝ, (m : ℝ) ≤ t → A * t ^ μ ≤ nonlinPotentialTerm a b f β (t • u) := by
    intro t ht
    have ht_pos : 0 < t := hm_pos.trans_le ht
    have hint := integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 (t • u)
    have hnn_all : ∀ x : R4, 0 ≤ potentialF f x ((toH2 (t • u)).toL2CLM x) / ‖x‖ ^ β := fun x ↦
      div_nonneg (h2.potential_nonneg x _) (Real.rpow_nonneg (norm_nonneg x) β)
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    have hpt : ∀ᵐ x ∂volume, x ∈ E₀ →
        c₁ * (m : ℝ) ^ (-(μ + β)) * t ^ μ ≤
          potentialF f x ((toH2 (t • u)).toL2CLM x) / ‖x‖ ^ β := by
      filter_upwards [toH2_smul_toL2CLM_ae hab t u, hne0] with x hx_smul hx0 hxE
      have htu_ge_tm : t / m ≤ |t * u_val x| := by
        rw [abs_mul, abs_of_pos ht_pos]
        calc t / m = t * (1 / m) := by ring
          _ ≤ t * |u_val x| := mul_le_mul_of_nonneg_left hxE.2 ht_pos.le
      have htu_ge1 : 1 ≤ |t * u_val x| := ((one_le_div hm_pos).2 ht).trans htu_ge_tm
      have hpot_x : c₁ * (t / m) ^ μ ≤ potentialF f x (t * u_val x) := by
        have h1' := potentialF_ge_min_rpow_of_one_le hf_cont
          (fun y s hs ↦ (hμ_cond y s hs).2) x htu_ge1
        have h2' : c₁ ≤ min (potentialF f x 1) (potentialF f x (-1)) := hx₀_min hxE.1
        have h3' := Real.rpow_le_rpow (by positivity) htu_ge_tm hμ_pos.le
        exact (mul_le_mul h2' h3' (by positivity) (hc₁_pos.le.trans h2')).trans h1'
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hnorm_le : ‖x‖ ≤ m := by
        simpa [m, Metric.mem_closedBall, dist_zero_right] using hxE.1
      have hnorm_inv : (m : ℝ) ^ (-β) ≤ (‖x‖ ^ β)⁻¹ := by
        rw [Real.rpow_neg hm_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hnorm_pos β)
          (Real.rpow_le_rpow hnorm_pos.le hnorm_le hβ0)
      rw [hx_smul]
      change _ ≤ potentialF f x (t * u_val x) / ‖x‖ ^ β
      rw [div_eq_mul_inv]
      have hid : c₁ * (m : ℝ) ^ (-(μ + β)) * t ^ μ = (c₁ * (t / m) ^ μ) * (m : ℝ) ^ (-β) := by
        rw [Real.div_rpow ht_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
          show -(μ + β) = (-μ) + (-β) by ring, Real.rpow_add hm_pos]
        ring
      rw [hid]
      exact mul_le_mul hpot_x hnorm_inv (Real.rpow_nonneg hm_pos.le (-β))
        (h2.potential_nonneg x _)
    rw [nonlinPotentialTerm_def]
    calc A * t ^ μ
        = ∫ _ in E₀, c₁ * (m : ℝ) ^ (-(μ + β)) * t ^ μ := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [A]; ring
      _ ≤ ∫ x in E₀, potentialF f x ((toH2 (t • u)).toL2CLM x) / ‖x‖ ^ β :=
          setIntegral_mono_ae_restrict (integrableOn_const hE₀_fin.ne) hint.integrableOn
            ((ae_restrict_iff' hE₀_meas).2 hpt)
      _ ≤ ∫ x : R4, potentialF f x ((toH2 (t • u)).toL2CLM x) / ‖x‖ ^ β :=
          setIntegral_le_integral hint (.of_forall hnn_all)
  have hupper : ∀ t : ℝ, (m : ℝ) ≤ t →
      energyFunctional a b f β ε h (t • u) ≤
        ((1 / 2 : ℝ) * ‖u‖ ^ 2) * t ^ 2 + |ε * h u| * t - A * t ^ μ := by
    intro t ht
    have ht_pos : 0 < t := hm_pos.trans_le ht
    rw [energyFunctional_def, norm_smul, Real.norm_of_nonneg ht_pos.le, map_smul, smul_eq_mul]
    have hpot_t := hpot_lb t ht
    have hlin : -(ε * (t * h u)) ≤ |ε * h u| * t := by
      have hmul := mul_le_mul_of_nonneg_right (neg_le_abs (ε * h u)) ht_pos.le
      linarith
    linarith [show (1 / 2 : ℝ) * (t * ‖u‖) ^ 2 = ((1 / 2 : ℝ) * ‖u‖ ^ 2) * t ^ 2 by ring]
  have hpoly_lim : Tendsto
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * ‖u‖ ^ 2) * t ^ 2 + |ε * h u| * t - A * t ^ μ)
      atTop atBot := by
    let B : ℝ := (1 / 2 : ℝ) * ‖u‖ ^ 2
    let C : ℝ := |ε * h u|
    have hfactor : (fun t : ℝ ↦ B * t ^ 2 + C * t - A * t ^ μ) =ᶠ[atTop]
        fun t : ℝ ↦ t ^ μ * (B * t ^ (2 - μ) + C * t ^ (1 - μ) - A) := by
      refine eventually_atTop.2 ⟨1, fun t ht ↦ ?_⟩
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have h2 : t ^ μ * t ^ (2 - μ) = t ^ 2 := by
        rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_two]
      have h1' : t ^ μ * t ^ (1 - μ) = t := by
        rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
      calc B * t ^ 2 + C * t - A * t ^ μ
          = B * (t ^ μ * t ^ (2 - μ)) + C * (t ^ μ * t ^ (1 - μ)) - A * t ^ μ := by rw [h2, h1']
        _ = t ^ μ * (B * t ^ (2 - μ) + C * t ^ (1 - μ) - A) := by ring
    have htμ : Tendsto (fun t : ℝ ↦ t ^ μ) atTop atTop := tendsto_rpow_atTop hμ_pos
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ (2 - μ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(2 - μ)) |>.congr fun t ↦ by ring_nf
    have ht1 : Tendsto (fun t : ℝ ↦ t ^ (1 - μ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - μ)) |>.congr fun t ↦ by ring_nf
    have hbr : Tendsto (fun t : ℝ ↦ B * t ^ (2 - μ) + C * t ^ (1 - μ) - A) atTop (𝓝 (-A)) := by
      simpa only [mul_zero, add_zero, zero_sub] using
        ((ht2.const_mul B).add (ht1.const_mul C)).sub tendsto_const_nhds
    exact (htμ.atTop_mul_neg (by linarith : -A < 0) hbr).congr' hfactor.symm
  exact tendsto_atBot_mono' atTop (eventually_atTop.2 ⟨m, hupper⟩) hpoly_lim

/-- **Lemma 3.1** (compactly supported `u ∈ H²(ℝ⁴) \ {0}`, `dim4-2.tex` lines 604–616):
every nonzero compactly supported `u : H2R4` lies in `EnergySpace a b` and satisfies
`J_ε(t u) → -∞` as `t → +∞`. -/
theorem lemma_3_1 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) {u : H2R4} (hu : u ≠ 0)
    (hsupp : ∃ R > 0, ∀ᵐ x ∂volume, x ∉ closedBall (0 : R4) R →
      u.toL2CLM x = 0 ∧ (weakGrad u : R4 → R4) x = 0 ∧ u.laplacianCLM x = 0) :
    ∃ hu_mem : MemEnergySpace a b u,
      Tendsto (fun t : ℝ ↦ energyFunctional a b f β ε h (t • ofH2 hab u hu_mem)) atTop atBot := by
  have hu_mem : MemEnergySpace a b u := memEnergySpace_of_compactSupport hab hsupp
  have hof_ne : ofH2 hab u hu_mem ≠ 0 := by
    intro h0
    apply hu
    have := congrArg (toH2 (a := a) (b := b)) h0
    simpa only [toH2_ofH2, toH2_zero hab] using this
  exact ⟨hu_mem, lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 ε h hof_ne⟩

/-! ### Uniform subcritical small-ball lower bound on `energyFunctional` -/

private lemma exists_abs_nonlinPotentialTerm_quad_plus_rpow_ball_bound {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ} {α₀ β A B p R_bdd : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 1 ≤ p) (hR_bdd : 0 ≤ R_bdd)
    (hcrit : α₀ * subcritExp β * R_bdd ^ 2 < 32 * π ^ 2 * (1 - β * subcritExp β / 4))
    (hpt_F : ∀ (x : R4) (s : ℝ),
      |potentialF f x s| ≤ A * s ^ 2 + B * |s| ^ p * (Real.exp (α₀ * s ^ 2) - 1)) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ u : EnergySpace a b, ‖u‖ ≤ R_bdd →
      |nonlinPotentialTerm a b f β u| ≤
        A * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 + B * C_p * ‖u‖ ^ p := by
  have hα₀ : 0 < α₀ := h1.alpha_pos
  let s₁ : ℝ := subcritExp β
  have hs₁_gt1 : 1 < s₁ := subcritExp_one_lt hβ4
  have hβs₁ : β * s₁ < 4 := mul_subcritExp_lt_four hβ0 hβ4
  obtain ⟨C_exp, hC_exp, hbd_exp⟩ :=
    exists_energySpace_exp_div_norm_rpow_memLp_bound hab hβ0 hs₁_gt1.le hβs₁ hα₀ hR_bdd hcrit
  let s₁' : ℝ := s₁ / (s₁ - 1)
  have hs₁'_gt1 : 1 < s₁' := (holderConjugate_of_one_lt hs₁_gt1).symm.lt
  have hq_ge1 : 1 ≤ p * s₁' := one_le_mul_of_one_le_of_one_le hp hs₁'_gt1.le
  obtain ⟨C_sob, hC_sob, hbd_sob⟩ := exists_energySpace_integral_abs_rpow_le_of_one_le hab hq_ge1
  let C_p : ℝ := C_sob ^ (1 / s₁') * C_exp ^ (1 / s₁)
  refine ⟨C_p, by positivity, fun u hu ↦ ?_⟩
  have hint_F := integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 u
  have hint_sq := (integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 u)).const_mul A
  have hint_mul :=
    ((integrable_abs_rpow_mul_exp_div_norm_rpow hab hβ0 hβ4 hα₀ hp u u).1).const_mul B
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
  have hpt :
      (fun x : R4 ↦ |potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β|) ≤ᵐ[volume]
        fun x : R4 ↦ A * (((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
          B * (|(toH2 u).toL2CLM x| ^ p *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) := by
    filter_upwards [hne0] with x hx0
    have hx_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) β
    rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    calc |potentialF f x ((toH2 u).toL2CLM x)|
        ≤ A * ((toH2 u).toL2CLM x) ^ 2 +
            B * |(toH2 u).toL2CLM x| ^ p *
              (Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) := hpt_F x _
      _ = (A * (((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
            B * (|(toH2 u).toL2CLM x| ^ p *
              ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) * ‖x‖ ^ β := by
          field_simp [hx_pos.ne']
  have hterm1 :
      A * (∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) ≤
        A * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 := by
    have h1' := integral_sq_div_norm_rpow_le_inv_singularEigenvalue hab hβ0 hβ4 u
    nlinarith [hA]
  have hcs :=
    (integrable_abs_rpow_mul_exp_div_norm_rpow hab hβ0 hβ4 hα₀ hp u u).2 hs₁_gt1 hβs₁
  have hsob_pow :
      (∫ x : R4, |(toH2 u).toL2CLM x| ^ (p * s₁')) ^ (1 / s₁') ≤
        C_sob ^ (1 / s₁') * ‖u‖ ^ p := by
    have h2' := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hbd_sob u)
      (by positivity : 0 ≤ 1 / s₁')
    rw [Real.mul_rpow hC_sob.le (Real.rpow_nonneg (norm_nonneg u) _),
      ← Real.rpow_mul (norm_nonneg u)] at h2'
    have hexp_eq : p * s₁' * (1 / s₁') = p := by field_simp
    rwa [hexp_eq] at h2'
  have hexp_pow :
      (∫ x : R4, ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ s₁) ^ (1 / s₁) ≤
        C_exp ^ (1 / s₁) :=
    Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg
      (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) β)) s₁) (hbd_exp u hu).2 (by positivity)
  have hterm2 :
      B * ∫ x : R4, |(toH2 u).toL2CLM x| ^ p *
        ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ≤
        B * C_p * ‖u‖ ^ p := by
    have hmul_cs := hcs.trans (mul_le_mul hsob_pow hexp_pow (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (div_nonneg
        (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg (norm_nonneg _) β)) s₁) _) (by positivity))
    calc B * ∫ x : R4, |(toH2 u).toL2CLM x| ^ p *
          ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
        ≤ B * ((C_sob ^ (1 / s₁') * ‖u‖ ^ p) * C_exp ^ (1 / s₁)) :=
          mul_le_mul_of_nonneg_left hmul_cs hB
      _ = B * C_p * ‖u‖ ^ p := by dsimp only [C_p]; ring
  rw [nonlinPotentialTerm_def]
  calc |∫ x : R4, potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β|
      ≤ ∫ x : R4, |potentialF f x ((toH2 u).toL2CLM x) / ‖x‖ ^ β| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x : R4, (A * (((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
          B * (|(toH2 u).toL2CLM x| ^ p *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))) :=
        integral_mono_ae hint_F.abs (hint_sq.add hint_mul) hpt
    _ = A * (∫ x : R4, ((toH2 u).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
          B * ∫ x : R4, |(toH2 u).toL2CLM x| ^ p *
            ((Real.exp (α₀ * ((toH2 u).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) := by
        rw [integral_add hint_sq hint_mul, integral_const_mul, integral_const_mul]
    _ ≤ A * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 + B * C_p * ‖u‖ ^ p :=
        add_le_add hterm1 hterm2

/-- Uniform quadratic bound `|∫ F(x, u)/|x|^β dx| ≤ C_pot ‖u‖_E²` on a small subcritical ball
`‖u‖_E ≤ R_bdd` in `EnergySpace a b`. -/
theorem exists_nonlinPotentialTerm_le_sq_on_closedBall {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ} {α₀ β : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ R_bdd C_pot : ℝ, 0 < R_bdd ∧ 0 < C_pot ∧
      α₀ * subcritExp β * R_bdd ^ 2 < 32 * π ^ 2 * (1 - β * subcritExp β / 4) ∧
      ∀ u : EnergySpace a b, ‖u‖ ≤ R_bdd →
        |nonlinPotentialTerm a b f β u| ≤ C_pot * ‖u‖ ^ 2 := by
  obtain ⟨C₁, C₂, γ, hC₁, hC₂, hγ, hpot⟩ := h1.potential_bound
  have hα₀ : 0 < α₀ := h1.alpha_pos
  let s₁ : ℝ := subcritExp β
  have hβs₁ : β * s₁ < 4 := mul_subcritExp_lt_four hβ0 hβ4
  have h1m : 0 < 1 - β * s₁ / 4 := by linarith
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans (subcritExp_one_lt hβ4)
  let R_bdd : ℝ := Real.sqrt (16 * π ^ 2 * (1 - β * s₁ / 4) / (α₀ * s₁))
  have hR_bdd : 0 < R_bdd := Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))
  have hcrit : α₀ * s₁ * R_bdd ^ 2 < 32 * π ^ 2 * (1 - β * s₁ / 4) := by
    have hsq : R_bdd ^ 2 = 16 * π ^ 2 * (1 - β * s₁ / 4) / (α₀ * s₁) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
    rw [hsq, mul_div_cancel₀ _ (by positivity)]
    linarith [mul_pos hpi2 h1m]
  obtain ⟨C_p, hC_p, hbd_p⟩ := exists_abs_nonlinPotentialTerm_quad_plus_rpow_ball_bound hab
    hf_cont h1 hβ0 hβ4 hC₁.le hC₂.le (by linarith : 1 ≤ γ + 1) hR_bdd.le hcrit hpot
  have hlam : 0 < singularEigenvalue a b β := singularEigenvalue_pos hab hβ0 hβ4
  let C_pot : ℝ := C₁ * (singularEigenvalue a b β)⁻¹ + C₂ * C_p * R_bdd ^ (γ - 1)
  refine ⟨R_bdd, C_pot, hR_bdd, by positivity, hcrit, fun u hu ↦ ?_⟩
  have hu_pow : ‖u‖ ^ (γ + 1) ≤ R_bdd ^ (γ - 1) * ‖u‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero]
    · have h1' := Real.rpow_le_rpow hu_pos.le hu (sub_nonneg.2 hγ)
      have h2' : ‖u‖ ^ (γ + 1) = ‖u‖ ^ (γ - 1) * ‖u‖ ^ 2 := by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
      rw [h2']
      exact mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
  calc |nonlinPotentialTerm a b f β u|
      ≤ C₁ * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 + C₂ * C_p * ‖u‖ ^ (γ + 1) := hbd_p u hu
    _ ≤ C₁ * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 + C₂ * C_p * (R_bdd ^ (γ - 1) * ‖u‖ ^ 2) := by
        gcongr
    _ = C_pot * ‖u‖ ^ 2 := by dsimp only [C_pot]; ring

/-- Lower bound and `BddBelow` property of `energyFunctional` on `closedBall 0 r` whenever
`0 ≤ r ≤ R_bdd` and `|nonlinPotentialTerm| ≤ C_pot * ‖u‖²` on `closedBall 0 R_bdd`. -/
theorem bddBelow_energyFunctional_closedBall {a b : R4 → ℝ} {f : R4 → ℝ → ℝ} {β : ℝ}
    {R_bdd C_pot : ℝ} (hC_pot : 0 ≤ C_pot)
    (hpot : ∀ u : EnergySpace a b, ‖u‖ ≤ R_bdd →
      |nonlinPotentialTerm a b f β u| ≤ C_pot * ‖u‖ ^ 2)
    (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R_bdd) :
    BddBelow (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) r) ∧
      ∀ u : EnergySpace a b, ‖u‖ ≤ r →
        -C_pot * r ^ 2 - |ε| * ‖h‖ * r ≤ energyFunctional a b f β ε h u := by
  have hlow : ∀ u : EnergySpace a b, ‖u‖ ≤ r →
      -C_pot * r ^ 2 - |ε| * ‖h‖ * r ≤ energyFunctional a b f β ε h u := by
    intro u hu
    have h1 : nonlinPotentialTerm a b f β u ≤ C_pot * r ^ 2 := by
      calc nonlinPotentialTerm a b f β u ≤ |nonlinPotentialTerm a b f β u| := le_abs_self _
        _ ≤ C_pot * ‖u‖ ^ 2 := hpot u (hu.trans hr)
        _ ≤ C_pot * r ^ 2 := mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg u) hr0).2 hu) hC_pot
    have h2 : ε * h u ≤ |ε| * ‖h‖ * r := by
      calc ε * h u ≤ |ε * h u| := le_abs_self _
        _ = |ε| * |h u| := abs_mul _ _
        _ ≤ |ε| * (‖h‖ * ‖u‖) := mul_le_mul_of_nonneg_left (h.le_opNorm u) (abs_nonneg _)
        _ ≤ |ε| * (‖h‖ * r) := by gcongr
        _ = |ε| * ‖h‖ * r := by ring
    rw [energyFunctional_def]
    linarith [sq_nonneg ‖u‖]
  refine ⟨⟨-C_pot * r ^ 2 - |ε| * ‖h‖ * r, ?_⟩, hlow⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact hlow u hu

/-! ### Lemma 3.2: Mountain-pass sphere barrier (`dim4-2.tex` L618–698) -/

private lemma potentialF_le_quad_plus_rpow_exp {f : R4 → ℝ → ℝ} {a b : R4 → ℝ} {α₀ β : ℝ}
    (h1 : HypH1 f α₀) (h4 : HypH4 a b f β) :
    ∃ τ C_tail γ : ℝ, 0 < τ ∧ τ ≤ singularEigenvalue a b β ∧ 0 < C_tail ∧ 1 ≤ γ ∧
      ∀ (x : R4) (s : ℝ), |potentialF f x s| ≤
        ((singularEigenvalue a b β - τ) / 2) * s ^ 2 +
          C_tail * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by
  obtain ⟨τ, δ, hτ, hδ, h4bd⟩ := (hypH4_def a b f β).1 h4
  obtain ⟨C₁, C₂, γ, hC₁, hC₂, hγ, hpot⟩ := h1.potential_bound
  have hα₀ : 0 < α₀ := h1.alpha_pos
  let eδ : ℝ := Real.exp (α₀ * δ ^ 2) - 1
  have heδ : 0 < eδ := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hα₀ (sq_pos_iff.2 hδ.ne')))
  let C_tail : ℝ := C₁ * δ ^ (-γ) / eδ + C₂ * δ⁻¹
  have hC_tail : 0 < C_tail := by positivity
  have hτ_le : τ ≤ singularEigenvalue a b β := by
    have h := h4bd 0 δ hδ.ne' (by rw [abs_of_pos hδ])
    have hnn : 0 ≤ 2 * |potentialF f 0 δ| / δ ^ 2 := by positivity
    linarith
  refine ⟨τ, C_tail, γ, hτ, hτ_le, hC_tail, hγ, fun x s ↦ ?_⟩
  have hquad_nn : 0 ≤ ((singularEigenvalue a b β - τ) / 2) * s ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg s)
  have htail_nn : 0 ≤ C_tail * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) :=
    mul_nonneg (mul_nonneg hC_tail.le (Real.rpow_nonneg (abs_nonneg s) _))
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))
  rcases le_or_gt |s| δ with hs_le | hs_gt
  · have hsmall : |potentialF f x s| ≤ ((singularEigenvalue a b β - τ) / 2) * s ^ 2 := by
      rcases eq_or_ne s 0 with rfl | hs0
      · simp [potentialF_zero]
      · have hs2 : 0 < s ^ 2 := sq_pos_iff.2 hs0
        have h := h4bd x s hs0 hs_le
        rw [div_le_iff₀ hs2] at h
        linarith
    linarith
  · have hs_pos : 0 < |s| := hδ.trans hs_gt
    have hs_div : 1 ≤ |s| / δ := (one_le_div hδ).2 hs_gt.le
    have hpow_g : 1 ≤ (|s| / δ) ^ γ := Real.one_le_rpow hs_div (by linarith)
    have hs2_le : s ^ 2 ≤ δ ^ (-γ) * |s| ^ (γ + 2) := by
      have h1' : (1 : ℝ) ≤ δ ^ (-γ) * |s| ^ γ := by
        rw [Real.div_rpow (abs_nonneg s) hδ.le, div_eq_mul_inv, ← Real.rpow_neg hδ.le,
          mul_comm] at hpow_g
        exact hpow_g
      have h2' := mul_le_mul_of_nonneg_left h1' (sq_nonneg s)
      have h3' : s ^ 2 * |s| ^ γ = |s| ^ (γ + 2) := by
        rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_add hs_pos]
        congr 1; push_cast; ring
      calc s ^ 2 = s ^ 2 * 1 := (mul_one _).symm
        _ ≤ s ^ 2 * (δ ^ (-γ) * |s| ^ γ) := h2'
        _ = δ ^ (-γ) * |s| ^ (γ + 2) := by rw [← h3']; ring
    have hexp_ge : eδ ≤ Real.exp (α₀ * s ^ 2) - 1 := by
      have hsq : δ ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hδ.le hs_gt.le 2
      linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsq hα₀.le)]
    have hterm1 : C₁ * s ^ 2 ≤
        (C₁ * δ ^ (-γ) / eδ) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by
      have h1' := mul_le_mul_of_nonneg_left hs2_le hC₁.le
      have h2' : 1 ≤ (Real.exp (α₀ * s ^ 2) - 1) / eδ := (one_le_div heδ).2 hexp_ge
      calc C₁ * s ^ 2
          ≤ (C₁ * (δ ^ (-γ) * |s| ^ (γ + 2))) * 1 := by linarith
        _ ≤ (C₁ * (δ ^ (-γ) * |s| ^ (γ + 2))) * ((Real.exp (α₀ * s ^ 2) - 1) / eδ) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = (C₁ * δ ^ (-γ) / eδ) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by ring
    have hs1_le : |s| ^ (γ + 1) ≤ δ⁻¹ * |s| ^ (γ + 2) := by
      have h1' : 1 ≤ δ⁻¹ * |s| := by rw [← div_eq_inv_mul]; exact (one_le_div hδ).2 hs_gt.le
      have h2' := mul_le_mul_of_nonneg_left h1' (Real.rpow_nonneg (abs_nonneg s) (γ + 1))
      have h3' : |s| ^ (γ + 1) * |s| = |s| ^ (γ + 2) := by
        conv_lhs => rhs; rw [← Real.rpow_one |s|]
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      calc |s| ^ (γ + 1) = |s| ^ (γ + 1) * 1 := (mul_one _).symm
        _ ≤ |s| ^ (γ + 1) * (δ⁻¹ * |s|) := h2'
        _ = δ⁻¹ * |s| ^ (γ + 2) := by rw [← h3']; ring
    have hterm2 : C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1) ≤
        (C₂ * δ⁻¹) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by
      have hexp_nn : 0 ≤ Real.exp (α₀ * s ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
      calc C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1)
          ≤ C₂ * (δ⁻¹ * |s| ^ (γ + 2)) * (Real.exp (α₀ * s ^ 2) - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1_le hC₂.le) hexp_nn
        _ = (C₂ * δ⁻¹) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by ring
    have hbig : |potentialF f x s| ≤ C_tail * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by
      calc |potentialF f x s|
          ≤ C₁ * s ^ 2 + C₂ * |s| ^ (γ + 1) * (Real.exp (α₀ * s ^ 2) - 1) := hpot x s
        _ ≤ (C₁ * δ ^ (-γ) / eδ) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) +
              (C₂ * δ⁻¹) * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) :=
            add_le_add hterm1 hterm2
        _ = C_tail * |s| ^ (γ + 2) * (Real.exp (α₀ * s ^ 2) - 1) := by
            dsimp only [C_tail]; ring
    linarith

private lemma exists_energyFunctional_small_sphere_setup {a b : R4 → ℝ}
    (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ} {α₀ β : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (h4 : HypH4 a b f β)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ R_bdd C_pot r₀ c_half : ℝ,
      0 < R_bdd ∧ 0 < C_pot ∧ 0 < r₀ ∧ r₀ ≤ R_bdd ∧ 0 < c_half ∧
      (∀ u : EnergySpace a b, ‖u‖ ≤ R_bdd →
        |nonlinPotentialTerm a b f β u| ≤ C_pot * ‖u‖ ^ 2) ∧
      ∀ (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) (u : EnergySpace a b),
        ‖u‖ ≤ r₀ → ‖u‖ * (c_half * ‖u‖ - |ε| * ‖h‖) ≤ energyFunctional a b f β ε h u := by
  obtain ⟨R_bdd, C_pot, hR_bdd, hC_pot, hcrit, hpot_bdd⟩ :=
    exists_nonlinPotentialTerm_le_sq_on_closedBall hab hf_cont h1 hβ0 hβ4
  obtain ⟨τ, C_tail, γ, hτ, hτ_le, hC_tail, hγ, hF⟩ := potentialF_le_quad_plus_rpow_exp h1 h4
  obtain ⟨C_p, hC_p, hbd_p⟩ := exists_abs_nonlinPotentialTerm_quad_plus_rpow_ball_bound hab hf_cont
    h1 hβ0 hβ4 (by linarith : 0 ≤ (singularEigenvalue a b β - τ) / 2) hC_tail.le
    (by linarith : 1 ≤ γ + 2) hR_bdd.le hcrit hF
  have hlam : 0 < singularEigenvalue a b β := singularEigenvalue_pos hab hβ0 hβ4
  let c_lin : ℝ := τ / (2 * singularEigenvalue a b β)
  have hc_lin : 0 < c_lin := by positivity
  let C_tot : ℝ := C_tail * C_p
  have hC_tot : 0 < C_tot := by positivity
  let r_cut : ℝ := (c_lin / (2 * C_tot)) ^ (1 / γ)
  have hr_cut : 0 < r_cut := Real.rpow_pos_of_pos (by positivity) _
  let r₀ : ℝ := min R_bdd r_cut
  refine ⟨R_bdd, C_pot, r₀, c_lin / 2, hR_bdd, hC_pot, lt_min hR_bdd hr_cut, min_le_left _ _,
    half_pos hc_lin, hpot_bdd, fun ε h u hu ↦ ?_⟩
  have hpot_ub : nonlinPotentialTerm a b f β u ≤
      ((singularEigenvalue a b β - τ) / (2 * singularEigenvalue a b β)) * ‖u‖ ^ 2 +
        C_tot * ‖u‖ ^ (γ + 2) := by
    calc nonlinPotentialTerm a b f β u ≤ |nonlinPotentialTerm a b f β u| := le_abs_self _
      _ ≤ (singularEigenvalue a b β - τ) / 2 * (singularEigenvalue a b β)⁻¹ * ‖u‖ ^ 2 +
            C_tail * C_p * ‖u‖ ^ (γ + 2) := hbd_p u (hu.trans (min_le_left _ _))
      _ = ((singularEigenvalue a b β - τ) / (2 * singularEigenvalue a b β)) * ‖u‖ ^ 2 +
            C_tot * ‖u‖ ^ (γ + 2) := by dsimp only [C_tot]; ring
  have htail_le : C_tot * ‖u‖ ^ (γ + 2) ≤ (c_lin / 2) * ‖u‖ ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · rw [← hu0, Real.zero_rpow (by linarith), zero_pow (by norm_num), mul_zero, mul_zero]
    · have hγ_pos : 0 < γ := by linarith
      have h1' := Real.rpow_le_rpow hu_pos.le (hu.trans (min_le_right _ _)) hγ_pos.le
      have hrcut_pow : r_cut ^ γ = c_lin / (2 * C_tot) := by
        dsimp only [r_cut]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
      have h2' : ‖u‖ ^ (γ + 2) = ‖u‖ ^ γ * ‖u‖ ^ 2 := by
        rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_add hu_pos]; congr 1
      rw [hrcut_pow] at h1'
      calc C_tot * ‖u‖ ^ (γ + 2) = C_tot * ‖u‖ ^ γ * ‖u‖ ^ 2 := by rw [h2']; ring
        _ ≤ C_tot * (c_lin / (2 * C_tot)) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hC_tot.le) (sq_nonneg _)
        _ = (c_lin / 2) * ‖u‖ ^ 2 := by field_simp
  have hlin_h : ε * h u ≤ |ε| * ‖h‖ * ‖u‖ := by
    calc ε * h u ≤ |ε * h u| := le_abs_self _
      _ = |ε| * |h u| := abs_mul _ _
      _ ≤ |ε| * (‖h‖ * ‖u‖) := mul_le_mul_of_nonneg_left (h.le_opNorm u) (abs_nonneg _)
      _ = |ε| * ‖h‖ * ‖u‖ := by ring
  have hquad_diff : (1 / 2 : ℝ) * ‖u‖ ^ 2 -
      ((singularEigenvalue a b β - τ) / (2 * singularEigenvalue a b β)) * ‖u‖ ^ 2 =
      c_lin * ‖u‖ ^ 2 := by
    dsimp only [c_lin]; field_simp [hlam.ne']; ring
  rw [energyFunctional_def]
  linarith [show ‖u‖ * (c_lin / 2 * ‖u‖ - |ε| * ‖h‖) =
    c_lin * ‖u‖ ^ 2 - c_lin / 2 * ‖u‖ ^ 2 - |ε| * ‖h‖ * ‖u‖ by ring]

/-- **Lemma 3.2 (perturbed case)** (`dim4-2.tex` lines 618–626): under `(A_1)`, `(A_2)`, `(H_1)`,
and `(H_4)`, there exists `ε₁ > 0` such that for all `0 < ε < ε₁`, `J_ε` has a positive sphere
barrier `ϑ_ε > 0` on `‖u‖_E = r_ε` (`r_ε → 0` as `ε → 0`) and is bounded below on
`closedBall 0 r_ε`. -/
theorem lemma_3_2_eps {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h4 : HypH4 a b f β) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (h : StrongDual ℝ (EnergySpace a b)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ r_eps ϑ_eps : ℝ → ℝ, Tendsto r_eps (𝓝 0) (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₁ → 0 < r_eps ε ∧ 0 < ϑ_eps ε ∧
        (∀ u : EnergySpace a b, ‖u‖ = r_eps ε → ϑ_eps ε ≤ energyFunctional a b f β ε h u) ∧
        BddBelow (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) (r_eps ε)) := by
  obtain ⟨R_bdd, C_pot, r₀, c_half, _, hC_pot, hr₀, hr₀_le, hc_half, hpot_bdd, hlow⟩ :=
    exists_energyFunctional_small_sphere_setup hab hf_cont h1 h4 hβ0 hβ4
  let M_h : ℝ := max ‖h‖ 1
  have hMh_pos : 0 < M_h := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMh_ge : ‖h‖ ≤ M_h := le_max_left _ _
  let κ : ℝ := 2 * M_h / c_half
  have hκ_pos : 0 < κ := by positivity
  let ε₁ : ℝ := r₀ / κ
  let r_eps : ℝ → ℝ := fun ε ↦ κ * ε
  let ϑ_eps : ℝ → ℝ := fun ε ↦ r_eps ε * (ε * M_h)
  have hr_lim : Tendsto r_eps (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul tendsto_id :
      Tendsto (fun ε : ℝ ↦ κ * ε) (𝓝 0) (𝓝 (κ * 0)))
  refine ⟨ε₁, by positivity, r_eps, ϑ_eps, hr_lim, fun ε hε0 hε1 ↦ ?_⟩
  have hr_pos : 0 < r_eps ε := mul_pos hκ_pos hε0
  have hr_lt : r_eps ε < r₀ := by
    calc r_eps ε = κ * ε := rfl
      _ < κ * ε₁ := mul_lt_mul_of_pos_left hε1 hκ_pos
      _ = r₀ := by dsimp only [ε₁]; field_simp
  refine ⟨hr_pos, mul_pos hr_pos (mul_pos hε0 hMh_pos), fun u hu ↦ ?_,
    (bddBelow_energyFunctional_closedBall hC_pot.le hpot_bdd ε h hr_pos.le
      (hr_lt.le.trans hr₀_le)).1⟩
  have hbd := hlow ε h u (hu.le.trans hr_lt.le)
  have halg : c_half * r_eps ε - |ε| * ‖h‖ ≥ ε * M_h := by
    rw [abs_of_pos hε0]
    have hmul : c_half * r_eps ε = 2 * ε * M_h := by dsimp only [r_eps, κ]; field_simp
    have hnh : ε * ‖h‖ ≤ ε * M_h := mul_le_mul_of_nonneg_left hMh_ge hε0.le
    linarith
  calc ϑ_eps ε = r_eps ε * (ε * M_h) := rfl
    _ ≤ r_eps ε * (c_half * r_eps ε - |ε| * ‖h‖) := mul_le_mul_of_nonneg_left halg hr_pos.le
    _ = ‖u‖ * (c_half * ‖u‖ - |ε| * ‖h‖) := by rw [hu]
    _ ≤ energyFunctional a b f β ε h u := hbd

/-- **Lemma 3.2 (unperturbed case)** (`dim4-2.tex` lines 624–626): under `(A_1)`, `(A_2)`, `(H_1)`,
and `(H_4)`, there exists `r₀ > 0` such that on every sphere `‖u‖_E = r` with `0 < r ≤ r₀`,
`J(u) ≥ ϑ > 0` for some `ϑ > 0` depending only on `r`. -/
theorem lemma_3_2_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h4 : HypH4 a b f β) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ u : EnergySpace a b, ‖u‖ = r → ϑ ≤ unperturbedFunctional a b f β u := by
  obtain ⟨_, _, r₀, c_half, _, _, hr₀, _, hc_half, _, hlow⟩ :=
    exists_energyFunctional_small_sphere_setup hab hf_cont h1 h4 hβ0 hβ4
  refine ⟨r₀, hr₀, fun r hr0 hrr₀ ↦ ⟨r * (c_half * r), by positivity, fun u hu ↦ ?_⟩⟩
  have hbd := hlow 0 0 u (hu.le.trans hrr₀)
  rw [← energyFunctional_zero_eq_unperturbed a b f β 0 u]
  simpa only [hu, abs_zero, zero_mul, sub_zero] using hbd

/-! ### Lemma 3.3: Negative energy valley near `0` (`dim4-2.tex` L700–736) -/

/-- **Lemma 3.3** (`dim4-2.tex` lines 700–703): when `ε > 0` and `h ≠ 0`, under `(A_1)`, `(A_2)`,
and `(H_1)`, there exist `τ > 0` and a unit vector `v ∈ EnergySpace a b` such that
`J_ε(t v) < 0` for all `0 < t < τ`, `J_ε` is bounded below on `closedBall 0 τ`, and
`sInf (J_ε '' closedBall 0 τ) < 0`. -/
theorem lemma_3_3 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    {ε : ℝ} (hε : 0 < ε) {h : StrongDual ℝ (EnergySpace a b)} (hh : h ≠ 0) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ v : EnergySpace a b, ‖v‖ = 1 ∧
      (∀ t : ℝ, 0 < t → t < τ → energyFunctional a b f β ε h (t • v) < 0) ∧
      BddBelow (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) τ) ∧
      sInf (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) τ) < 0 := by
  have hw₀ : ∃ w₀ : EnergySpace a b, h w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh (ContinuousLinearMap.ext hall)
  obtain ⟨w₀, hw₀_ne⟩ := hw₀
  let w : EnergySpace a b := if 0 < h w₀ then w₀ else -w₀
  have hhw_pos : 0 < h w := by
    dsimp only [w]
    split_ifs with hpos
    · exact hpos
    · rw [map_neg]
      exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hw₀_ne)
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hhw_pos; exact lt_irrefl 0 hhw_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let v : EnergySpace a b := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  have hhv_pos : 0 < h v := by
    dsimp only [v]
    rw [map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 hw_norm_pos) hhw_pos
  let φ : ℝ → ℝ := fun t ↦ energyFunctional a b f β ε h (t • v)
  let φ' : ℝ → ℝ := fun t ↦
    t * ‖v‖ ^ 2 - nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 (t • v) v - ε * h v
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hd := hasDerivAt_energyFunctional_smul hab hf_cont h1 hβ0 hβ4 ε h v t
    rwa [← nonlinPotentialDerivCLM_apply hab hf_cont h1 hβ0 hβ4 (t • v) v] at hd
  have hφ'_cont : Continuous φ' := by
    have h1' : Continuous fun t : ℝ ↦ t * ‖v‖ ^ 2 := continuous_id.mul continuous_const
    have h2' : Continuous fun t : ℝ ↦ nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 (t • v) v :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((continuous_nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4).comp
          (continuous_id.smul continuous_const))
    exact (h1'.sub h2').sub continuous_const
  have hφ'0 : φ' 0 < 0 := by
    have hderiv0 : nonlinPotentialDerivCLM hab hf_cont h1 hβ0 hβ4 0 v = 0 := by
      rw [nonlinPotentialDerivCLM_apply]
      have hae0 :
          (fun x : R4 ↦ f x ((toH2 (0 : EnergySpace a b)).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x)
          =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
        filter_upwards [toH2_zero_toL2CLM_ae hab] with x hx
        rw [hx, h1.f_zero x, zero_div, zero_mul]
      rw [integral_congr_ae hae0, integral_zero]
    dsimp only [φ']
    rw [zero_smul, hderiv0, zero_mul, sub_zero, zero_sub]
    exact neg_lt_zero.2 (mul_pos hε hhv_pos)
  obtain ⟨δ, hδ, hδ_neg⟩ :=
    Metric.eventually_nhds_iff.1 (hφ'_cont.continuousAt.eventually (Iio_mem_nhds hφ'0))
  obtain ⟨R_bdd, C_pot, hR_bdd, hC_pot, _, hpot_bdd⟩ :=
    exists_nonlinPotentialTerm_le_sq_on_closedBall hab hf_cont h1 hβ0 hβ4
  let τ : ℝ := min (δ / 2) R_bdd
  have hτ_pos : 0 < τ := lt_min (half_pos hδ) hR_bdd
  have hτ_lt_δ : τ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hτ_le_R : τ ≤ R_bdd := min_le_right _ _
  have hneg_ray : ∀ t : ℝ, 0 < t → t < τ → energyFunctional a b f β ε h (t • v) < 0 := by
    intro t ht0 htτ
    have hcont_Icc : ContinuousOn φ (Icc 0 t) :=
      fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' ht0 hcont_Icc
      (fun s _ ↦ hφ_deriv s)
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      exact hc.2.trans (htτ.trans hτ_lt_δ)
    have hc_neg : φ' c < 0 := hδ_neg hc_dist
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]
      rw [zero_smul, energyFunctional_zero_apply hab]
    rw [hφ0, sub_zero, sub_zero] at hslope
    have hφt : φ t = φ' c * t := ((eq_div_iff ht0.ne').1 hslope).symm
    change φ t < 0
    rw [hφt]
    exact mul_neg_of_neg_of_pos hc_neg ht0
  have hbdd := (bddBelow_energyFunctional_closedBall hC_pot.le hpot_bdd ε h hτ_pos.le hτ_le_R).1
  refine ⟨τ, hτ_pos, v, hv_norm, hneg_ray, hbdd, ?_⟩
  have hmid_mem : (τ / 2) • v ∈ closedBall (0 : EnergySpace a b) τ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (half_pos hτ_pos).le, hv_norm, mul_one]
    linarith
  have hsInf_le : sInf (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) τ) ≤
      energyFunctional a b f β ε h ((τ / 2) • v) :=
    csInf_le hbdd ⟨(τ / 2) • v, hmid_mem, rfl⟩
  exact hsInf_le.trans_lt (hneg_ray (τ / 2) (half_pos hτ_pos) (half_lt_self hτ_pos))

/-! ### Normalized Adams test sequence and Lemma 3.4 (`dim4-2.tex` L740–839) -/

/-- Every unnormalized Adams test function `adamsUnnormTestFunc n` lies in `EnergySpace a b`
under `WeightAssumptions a b`. -/
theorem adamsUnnormTestFunc_memEnergySpace {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (n : ℕ) : MemEnergySpace a b (adamsUnnormTestFunc n) :=
  memEnergySpace_of_compactSupport hab ⟨2, by norm_num, adamsUnnormTestFunc_support_closedBall n⟩

/-- Normalized Adams test sequence `φ_n := w_n / ‖w_n‖_E` in `EnergySpace a b`
(`dim4-2.tex`, line 765). -/
def adamsNormalizedTestFunc {a b : R4 → ℝ} (hab : WeightAssumptions a b) (n : ℕ) :
    EnergySpace a b :=
  let w : EnergySpace a b :=
    EnergySpace.ofH2 hab (adamsUnnormTestFunc n) (adamsUnnormTestFunc_memEnergySpace hab n)
  ‖w‖⁻¹ • w

/-- Defining formula for `adamsNormalizedTestFunc`. -/
theorem adamsNormalizedTestFunc_def {a b : R4 → ℝ} (hab : WeightAssumptions a b) (n : ℕ) :
    adamsNormalizedTestFunc hab n =
      ‖EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
        (adamsUnnormTestFunc_memEnergySpace hab n)‖⁻¹ •
        EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
          (adamsUnnormTestFunc_memEnergySpace hab n) := by rfl

private theorem adamsNormalizedTestFunc_toL2CLM_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (n : ℕ) :
    ((toH2 (adamsNormalizedTestFunc hab n)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x : R4 ↦
        ‖EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
          (adamsUnnormTestFunc_memEnergySpace hab n)‖⁻¹ *
          (adamsUnnormTestFunc n).toL2CLM x := by
  rw [adamsNormalizedTestFunc_def]
  filter_upwards [toH2_smul_toL2CLM_ae hab _ _] with x hx
  rw [hx, EnergySpace.toH2_ofH2]

private theorem adamsUnnormEnergy_ne_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {n : ℕ} (hn : 2 ≤ n) :
    EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
      (adamsUnnormTestFunc_memEnergySpace hab n) ≠ 0 := by
  intro hw0
  have hH2_0 : adamsUnnormTestFunc n = 0 := by
    have := congrArg (toH2 (a := a) (b := b)) hw0
    simpa only [toH2_ofH2, toH2_zero hab] using this
  have hL2_0 : ((adamsUnnormTestFunc n).toL2CLM : R4 → ℝ) =ᵐ[volume] 0 := by
    rw [hH2_0, map_zero]
    exact ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)
  obtain ⟨c₁, hc₁, hpos_ball⟩ := adamsUnnormTestFunc_unit_ball_pos
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hval_pos : 0 < c₁ / Real.sqrt (Real.log n) := by positivity
  have hbad : ∀ᵐ x ∂volume, x ∉ ball (0 : R4) 1 := by
    filter_upwards [hL2_0, hpos_ball n hn] with x hx0 hxb hx_ball
    have h1 := hxb (ball_subset_closedBall hx_ball)
    rw [hx0, Pi.zero_apply] at h1
    linarith
  have hnull : volume (ball (0 : R4) 1) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.1 hbad
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' hnull

/-- Unit norm `‖φ_n‖_E = 1` for all `n ≥ 2` (`dim4-2.tex`, line 766). -/
theorem norm_adamsNormalizedTestFunc {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {n : ℕ} (hn : 2 ≤ n) : ‖adamsNormalizedTestFunc hab n‖ = 1 := by
  rw [adamsNormalizedTestFunc_def]
  have hne := adamsUnnormEnergy_ne_zero hab hn
  have hpos : 0 < ‖EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
      (adamsUnnormTestFunc_memEnergySpace hab n)‖ := norm_pos_iff.2 hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']

private theorem norm_sq_adamsUnnormEnergy_le_one_add {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ n : ℕ, 2 ≤ n →
      ‖EnergySpace.ofH2 hab (adamsUnnormTestFunc n)
        (adamsUnnormTestFunc_memEnergySpace hab n)‖ ^ 2 ≤ 1 + C_E / Real.log n := by
  obtain ⟨Ca, hCa⟩ := (isCompact_closedBall (0 : R4) 2).bddAbove_image hab.continuous_a.continuousOn
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : R4) 2).bddAbove_image hab.continuous_b.continuousOn
  let τ : ℝ := max Ca 1
  let σ : ℝ := max Cb 1
  obtain ⟨C_E, hC_E, hE_ub⟩ := adamsUnnormTestFunc_sobolevWeightedEnergy_le_one_add τ σ
  refine ⟨C_E, hC_E, fun n hn ↦ ?_⟩
  let u := adamsUnnormTestFunc n
  let w := EnergySpace.ofH2 hab u (adamsUnnormTestFunc_memEnergySpace hab n)
  have hnorm_sq : ‖w‖ ^ 2 ≤ sobolevWeightedEnergy τ σ u := by
    rw [EnergySpace.norm_sq_eq_integral hab w, sobolevWeightedEnergy_def]
    simp only [w, EnergySpace.toH2_ofH2]
    have hlap : Integrable (fun x : R4 ↦ (u.laplacianCLM x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integrable_of_restrict_top (Lp.memLp u.laplacianCLM).integrable_sq
    have hwg : Integrable (fun x : R4 ↦ ‖(weakGrad u : R4 → R4) x‖ ^ 2) volume :=
      integrable_of_restrict_top (Lp.memLp (weakGrad u)).norm.integrable_sq
    have hval : Integrable (fun x : R4 ↦ (u.toL2CLM x) ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integrable_of_restrict_top (Lp.memLp u.toL2CLM).integrable_sq
    have hint_lhs : Integrable (fun x : R4 ↦ (u.laplacianCLM x) ^ 2 +
        a x * ‖(weakGrad u : R4 → R4) x‖ ^ 2 + b x * (u.toL2CLM x) ^ 2) volume := by
      have hmem := (memEnergySpace_def a b u).1 (adamsUnnormTestFunc_memEnergySpace hab n)
      refine (hlap.add hmem).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    have hint_rhs : Integrable (fun x : R4 ↦ (u.laplacianCLM x) ^ 2 +
        τ * ‖(weakGrad u : R4 → R4) x‖ ^ 2 + σ * (u.toL2CLM x) ^ 2) volume :=
      (hlap.add (hwg.const_mul τ)).add (hval.const_mul σ)
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [adamsUnnormTestFunc_support_closedBall n] with x hx_supp
    by_cases hx : x ∈ closedBall (0 : R4) 2
    · have ha : a x ≤ τ := (hCa ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hb : b x ≤ σ := (hCb ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      gcongr
    · obtain ⟨h0, hg0, _⟩ := hx_supp hx
      rw [h0, hg0]
      simp
  exact hnorm_sq.trans (hE_ub n hn)

/-- Inner-ball quadratic lower bound (eq. (3.14), `dim4-2.tex` line 768):
`φ_n(x)² ≥ log n / (8π²) - C_norm` almost everywhere on `closedBall 0 (1 / n)`. -/
theorem adamsNormalizedTestFunc_inner_ball_lower {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    ∃ C_norm : ℝ, 0 ≤ C_norm ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ᵐ x ∂volume, x ∈ closedBall (0 : R4) (1 / (n : ℝ)) →
        Real.log n / (8 * π ^ 2) - C_norm ≤
          ((toH2 (adamsNormalizedTestFunc hab n)).toL2CLM x) ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := adamsUnnormTestFunc_inner_ball_lower
  obtain ⟨C_E, hC_E, hE_ub⟩ := norm_sq_adamsUnnormEnergy_le_one_add hab
  let C₀' : ℝ := max C₀ 0
  let C_norm : ℝ := C₀' + C_E / (8 * π ^ 2)
  have hpi2 : 0 < 8 * π ^ 2 := by positivity
  refine ⟨C_norm, add_nonneg (le_max_right _ _) (by positivity), fun n hn ↦ ?_⟩
  let w := EnergySpace.ofH2 hab (adamsUnnormTestFunc n) (adamsUnnormTestFunc_memEnergySpace hab n)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (adamsUnnormEnergy_ne_zero hab hn)
  have hE_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
  have hE_ub_n : ‖w‖ ^ 2 ≤ 1 + C_E / Real.log n := hE_ub n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le one_lt_two hn)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  filter_upwards [adamsNormalizedTestFunc_toL2CLM_ae hab n, hC₀ n hn] with x hx_ae hx_inner hx_ball
  have hx_sq : ((toH2 (adamsNormalizedTestFunc hab n)).toL2CLM x) ^ 2 =
      (‖w‖ ^ 2)⁻¹ * ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 := by
    rw [hx_ae, mul_pow, inv_pow]
  rw [hx_sq]
  have hinner' : Real.log n / (8 * π ^ 2) - C₀' ≤ ((adamsUnnormTestFunc n).toL2CLM x) ^ 2 :=
    (sub_le_sub_left (le_max_left C₀ 0) _).trans (hx_inner hx_ball)
  by_cases hneg1 : Real.log n / (8 * π ^ 2) - C₀' < 0
  · have h1 : Real.log n / (8 * π ^ 2) - C_norm < 0 := by
      dsimp only [C_norm]; linarith [show 0 < C_E / (8 * π ^ 2) by positivity]
    exact h1.le.trans (mul_nonneg (inv_nonneg.2 hE_pos.le) (sq_nonneg _))
  · push Not at hneg1
    by_cases hneg2 : 1 - C_E / Real.log n < 0
    · have hlog_lt : Real.log n < C_E := by
        simpa only [one_mul] using (lt_div_iff₀ hlog).1 (by linarith : 1 < C_E / Real.log n)
      have h1 : Real.log n / (8 * π ^ 2) - C_E / (8 * π ^ 2) < 0 := by
        rw [sub_lt_zero]; exact div_lt_div_of_pos_right hlog_lt hpi2
      have h2 : Real.log n / (8 * π ^ 2) - C_norm < 0 := by
        have hC0_nn : 0 ≤ C₀' := le_max_right _ _
        dsimp only [C_norm]; linarith
      exact h2.le.trans (mul_nonneg (inv_nonneg.2 hE_pos.le) (sq_nonneg _))
    · push Not at hneg2
      have hinv_le : 1 - C_E / Real.log n ≤ (‖w‖ ^ 2)⁻¹ := by
        have h1_plus : 0 < 1 + C_E / Real.log n := by positivity
        have h1' : 1 - C_E / Real.log n ≤ (1 + C_E / Real.log n)⁻¹ := by
          rw [← one_div, le_div_iff₀ h1_plus]
          nlinarith [sq_nonneg (C_E / Real.log n)]
        exact h1'.trans (inv_anti₀ hE_pos hE_ub_n)
      have hprod := mul_le_mul hinv_le hinner' hneg1 (inv_nonneg.2 hE_pos.le)
      have hexp_alg : (1 - C_E / Real.log n) * (Real.log n / (8 * π ^ 2) - C₀') =
          Real.log n / (8 * π ^ 2) - C_norm + (C_E / Real.log n) * C₀' := by
        dsimp only [C_norm]; field_simp; ring
      have hrem_nn : 0 ≤ (C_E / Real.log n) * C₀' :=
        mul_nonneg (div_nonneg hC_E.le hlog.le) (le_max_right _ _)
      linarith

/-- Almost-everywhere nonnegativity `φ_n ≥ 0` on `ℝ⁴`. -/
theorem adamsNormalizedTestFunc_nonneg_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (n : ℕ) :
    ∀ᵐ x ∂volume, 0 ≤ (toH2 (adamsNormalizedTestFunc hab n)).toL2CLM x := by
  let w := EnergySpace.ofH2 hab (adamsUnnormTestFunc n) (adamsUnnormTestFunc_memEnergySpace hab n)
  filter_upwards [adamsNormalizedTestFunc_toL2CLM_ae hab n, adamsUnnormTestFunc_nonneg_ae n]
    with x hx hnn
  rw [hx]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg w)) hnn

/-- Unit-ball uniform positivity `φ_n ≥ c₁ / √(log n)` almost everywhere on `closedBall 0 1`
for all `n ≥ 2`. -/
theorem adamsNormalizedTestFunc_unit_ball_pos {a b : R4 → ℝ} (hab : WeightAssumptions a b) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ᵐ x ∂volume, x ∈ closedBall (0 : R4) 1 →
        c₁ / Real.sqrt (Real.log n) ≤ (toH2 (adamsNormalizedTestFunc hab n)).toL2CLM x := by
  obtain ⟨c₀, hc₀, hpos_ball⟩ := adamsUnnormTestFunc_unit_ball_pos
  obtain ⟨C_E, hC_E, hE_ub⟩ := norm_sq_adamsUnnormEnergy_le_one_add hab
  let B : ℝ := 1 + C_E / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 0 < B := by positivity
  refine ⟨c₀ / Real.sqrt B, div_pos hc₀ (Real.sqrt_pos.2 hB), fun n hn ↦ ?_⟩
  let w := EnergySpace.ofH2 hab (adamsUnnormTestFunc n) (adamsUnnormTestFunc_memEnergySpace hab n)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (adamsUnnormEnergy_ne_zero hab hn)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_le : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn2
  have hlog_pos : 0 < Real.log n := hlog2.trans_le hlog_le
  have hE_le : ‖w‖ ^ 2 ≤ B := by
    have h1 := hE_ub n hn
    have h2 := div_le_div_of_nonneg_left hC_E.le hlog2 hlog_le
    dsimp only [B]; linarith
  have hw_le : ‖w‖ ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq hw_pos.le]; exact Real.sqrt_le_sqrt hE_le
  have hinv_le : (Real.sqrt B)⁻¹ ≤ ‖w‖⁻¹ := inv_anti₀ hw_pos hw_le
  filter_upwards [adamsNormalizedTestFunc_toL2CLM_ae hab n, hpos_ball n hn]
    with x hx_ae hx_pos hx_mem
  rw [hx_ae]
  calc c₀ / Real.sqrt B / Real.sqrt (Real.log n)
      = (Real.sqrt B)⁻¹ * (c₀ / Real.sqrt (Real.log n)) := by ring
    _ ≤ ‖w‖⁻¹ * (adamsUnnormTestFunc n).toL2CLM x :=
        mul_le_mul hinv_le (hx_pos hx_mem) (by positivity) (inv_nonneg.2 hw_pos.le)

/-- **Lemma 3.4** (`dim4-2.tex` lines 773–839): there exists a universal threshold `ν₀ > 0`
(depending only on `a, b, α₀, β`) such that for every continuous `f` satisfying `(H_1)` and
`(H_2)` with `s f(x, s) e^{-α₀ s²} ≥ ν₀` uniformly for large `s ≥ s₀`, some normalized Adams
test function `φ_n` (`n ≥ 2`) satisfies `sup_{t ≥ 0} J(t φ_n) < (16π² / α₀)(1 - β / 4)`. -/
theorem lemma_3_4 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ (f : R4 → ℝ → ℝ), Continuous (Function.uncurry f) →
      HypH1 f α₀ → HypH2 f → ∀ s₀ : ℝ,
      (∀ (x : R4) (s : ℝ), s₀ ≤ s → ν₀ ≤ s * f x s * Real.exp (-α₀ * s ^ 2)) →
      ∃ n : ℕ, 2 ≤ n ∧ ∃ M : ℝ, M < 16 * π ^ 2 / α₀ * (1 - β / 4) ∧
        ∀ t : ℝ, 0 ≤ t →
          unperturbedFunctional a b f β (t • adamsNormalizedTestFunc hab n) ≤ M := by
  obtain ⟨C_norm, hC_norm, h_inner⟩ := adamsNormalizedTestFunc_inner_ball_lower hab
  let ν₀ : ℝ := (8 * π ^ 2 / α₀) * (2 / π ^ 2) * Real.exp (8 * π ^ 2 * (4 - β) * C_norm) * 4 + 1
  have hν₀_pos : 0 < ν₀ := by positivity
  refine ⟨ν₀, hν₀_pos, fun f hf_cont h1 h2 s₀ h_hyp ↦ ?_⟩
  let L : ℝ := 16 * π ^ 2 / α₀ * (1 - β / 4)
  have h1mb4 : 0 < 1 - β / 4 := by linarith
  have hL_pos : 0 < L := by positivity
  have h2L_eq : 2 * L = (8 * π ^ 2 / α₀) * (4 - β) := by dsimp only [L]; ring
  let S₀ : ℝ := max s₀ 0
  have hS₀_nn : 0 ≤ S₀ := le_max_right _ _
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log n / (8 * π ^ 2) - C_norm) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity : 0 < (8 * π ^ 2)⁻¹)).atTop_add tendsto_const_nhds
  have hev_lb1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n / (8 * π ^ 2) - C_norm := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    simpa only [div_eq_mul_inv] using hn
  have hev_lb2 : ∀ᶠ n : ℕ in atTop,
      S₀ ^ 2 / (2 * L) ≤ Real.log n / (8 * π ^ 2) - C_norm := by
    filter_upwards [hlog_top.eventually (eventually_ge_atTop (S₀ ^ 2 / (2 * L)))] with n hn
    simpa only [div_eq_mul_inv] using hn
  have hev_exp : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n : ℝ) * Real.exp (-8 * π ^ 2 * C_norm) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.exp_pos _)).eventually
      (eventually_ge_atTop (Real.exp 1))
  obtain ⟨n, hn2, hlb1, hlb2, hexp_n⟩ :=
    ((eventually_ge_atTop 2).and (hev_lb1.and (hev_lb2.and hev_exp))).exists
  let φₙ : EnergySpace a b := adamsNormalizedTestFunc hab n
  have hφ_norm : ‖φₙ‖ = 1 := norm_adamsNormalizedTestFunc hab hn2
  have hφ_ne : φₙ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφ_norm; norm_num at hφ_norm
  let g : ℝ → ℝ := fun t ↦ unperturbedFunctional a b f β (t • φₙ)
  have hg_cont : Continuous g :=
    (contDiff_unperturbedFunctional hab hf_cont h1 hβ0 hβ4).continuous.comp
      (continuous_id.smul continuous_const)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [zero_smul, ← energyFunctional_zero_eq_unperturbed a b f β 0 0,
      energyFunctional_zero_apply hab]
  have hg_lim : Tendsto g atTop atBot := by
    have heq : g = fun t : ℝ ↦ energyFunctional a b f β 0 0 (t • φₙ) := by
      ext t; exact (energyFunctional_zero_eq_unperturbed a b f β 0 (t • φₙ)).symm
    rw [heq]
    exact lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 0 0 hφ_ne
  obtain ⟨R₀, hR₀_lt⟩ := eventually_atTop.1 (hg_lim (Iio_mem_atBot 0))
  let R_max : ℝ := max R₀ 1
  have hR_max_nn : 0 ≤ R_max := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨tₙ, htₙ_mem, htₙ_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hR_max_nn⟩ hg_cont.continuousOn
  have htₙ_global : ∀ t : ℝ, 0 ≤ t → g t ≤ g tₙ := by
    intro t ht0
    rcases le_or_gt t R_max with ht_le | ht_gt
    · exact htₙ_max ⟨ht0, ht_le⟩
    · have hlt0 : g t < 0 := hR₀_lt t ((le_max_left R₀ 1).trans ht_gt.le)
      have h0_le : 0 ≤ g tₙ := hg0 ▸ htₙ_max ⟨le_rfl, hR_max_nn⟩
      exact hlt0.le.trans h0_le
  by_cases hM : g tₙ < L
  · exact ⟨n, hn2, g tₙ, hM, htₙ_global⟩
  · exfalso
    push Not at hM
    have htₙ_pos : 0 < tₙ := by
      rcases eq_or_lt_of_le htₙ_mem.1 with h0 | hpos
      · rw [← h0, hg0] at hM; linarith
      · exact hpos
    have htₙ_lmax : IsLocalMax g tₙ := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Ioi_mem_nhds htₙ_pos] with t (ht : 0 < t)
      exact htₙ_global t ht.le
    have hg_deriv : HasDerivAt g
        (tₙ * ‖φₙ‖ ^ 2 -
          (∫ x : R4, f x ((toH2 (tₙ • φₙ)).toL2CLM x) / ‖x‖ ^ β * (toH2 φₙ).toL2CLM x)) tₙ :=
      hasDerivAt_unperturbedFunctional_smul hab hf_cont h1 hβ0 hβ4 φₙ tₙ
    have hd0 := htₙ_lmax.hasDerivAt_eq_zero hg_deriv
    rw [hφ_norm, one_pow, mul_one, sub_eq_zero] at hd0
    have hint_mul : Integrable
        (fun x : R4 ↦ ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) / ‖x‖ ^ β)
        volume := by
      refine ((integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 (tₙ • φₙ) φₙ).const_mul
        tₙ).congr ?_
      filter_upwards [toH2_smul_toL2CLM_ae hab tₙ φₙ] with x hx
      rw [hx]; ring
    have htₙ_sq_eq : tₙ ^ 2 =
        ∫ x : R4, ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) / ‖x‖ ^ β := by
      have h1' : tₙ ^ 2 =
          tₙ * ∫ x : R4, f x ((toH2 (tₙ • φₙ)).toL2CLM x) / ‖x‖ ^ β * (toH2 φₙ).toL2CLM x := by
        calc tₙ ^ 2 = tₙ * tₙ := by ring
          _ = _ := by rw [← hd0]
      rw [h1', ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [toH2_smul_toL2CLM_ae hab tₙ φₙ] with x hx
      rw [hx]; ring
    have h2L_le : 2 * L ≤ tₙ ^ 2 := by
      have hpot_nn : 0 ≤ nonlinPotentialTerm a b f β (tₙ • φₙ) := by
        rw [nonlinPotentialTerm_def]
        exact integral_nonneg fun x ↦ div_nonneg (h2.potential_nonneg x _)
          (Real.rpow_nonneg (norm_nonneg x) β)
      have hgt : L ≤ (1 / 2 : ℝ) * ‖tₙ • φₙ‖ ^ 2 - nonlinPotentialTerm a b f β (tₙ • φₙ) := by
        simpa only [g, unperturbedFunctional_def] using hM
      rw [norm_smul, Real.norm_of_nonneg htₙ_pos.le, hφ_norm, mul_one] at hgt
      linarith
    let Aₙ : ℝ := α₀ * tₙ ^ 2 / (8 * π ^ 2) - (4 - β)
    have hAₙ_nn : 0 ≤ Aₙ := by
      dsimp only [Aₙ]
      have h1' : (8 * π ^ 2 / α₀) * (4 - β) ≤ tₙ ^ 2 := h2L_eq ▸ h2L_le
      have h2' : 4 - β ≤ α₀ * tₙ ^ 2 / (8 * π ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hα₀] at h1'
        linarith
      linarith
    have htₙ_Aₙ : tₙ ^ 2 = (8 * π ^ 2 / α₀) * (4 - β + Aₙ) := by dsimp only [Aₙ]; field_simp; ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn2)
    let C_exp_n : ℝ := Real.exp (-8 * π ^ 2 * (4 - β) * C_norm)
    let low_const : ℝ := ν₀ * (n : ℝ) ^ (4 : ℝ) * C_exp_n * (1 + Aₙ)
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    have hpt_ball : ∀ᵐ x ∂volume, x ∈ ball (0 : R4) (1 / (n : ℝ)) →
        low_const ≤ ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) / ‖x‖ ^ β := by
      filter_upwards [toH2_smul_toL2CLM_ae hab tₙ φₙ, h_inner n hn2,
        adamsNormalizedTestFunc_nonneg_ae hab n, hne0]
        with x hx_smul hx_in hx_nn hx0 hx_ball
      have hφ_sq := hx_in (ball_subset_closedBall hx_ball)
      have hs_val : (toH2 (tₙ • φₙ)).toL2CLM x = tₙ * (toH2 φₙ).toL2CLM x := hx_smul
      have hs_nn : 0 ≤ (toH2 (tₙ • φₙ)).toL2CLM x := by
        rw [hs_val]; exact mul_nonneg htₙ_pos.le hx_nn
      have hs_sq_ge : S₀ ^ 2 ≤ ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2 := by
        rw [hs_val, mul_pow]
        have h1' := mul_le_mul h2L_le (hlb2.trans hφ_sq) (by positivity) (sq_nonneg tₙ)
        rwa [show (2 * L) * (S₀ ^ 2 / (2 * L)) = S₀ ^ 2 by field_simp] at h1'
      have hs_ge_s₀ : s₀ ≤ (toH2 (tₙ • φₙ)).toL2CLM x := by
        have hs_ge_S₀ : S₀ ≤ (toH2 (tₙ • φₙ)).toL2CLM x := by
          rw [← Real.sqrt_sq hS₀_nn, ← Real.sqrt_sq hs_nn]
          exact Real.sqrt_le_sqrt hs_sq_ge
        exact (le_max_left s₀ 0).trans hs_ge_S₀
      have hsf_ge : ν₀ * Real.exp (α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2) ≤
          (toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x) := by
        have hmul := mul_le_mul_of_nonneg_right (h_hyp x _ hs_ge_s₀)
          (Real.exp_pos (α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2)).le
        have hcancel : Real.exp (-α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2) *
            Real.exp (α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2) = 1 := by
          rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
        rwa [mul_assoc, hcancel, mul_one] at hmul
      have harg_ge : (4 - β + Aₙ) * (Real.log n - 8 * π ^ 2 * C_norm) ≤
          α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2 := by
        have h1' : α₀ * tₙ ^ 2 * (Real.log n / (8 * π ^ 2) - C_norm) ≤
            α₀ * (tₙ ^ 2 * ((toH2 φₙ).toL2CLM x) ^ 2) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hφ_sq (by positivity)
        have h2' : α₀ * tₙ ^ 2 * (Real.log n / (8 * π ^ 2) - C_norm) =
            (4 - β + Aₙ) * (Real.log n - 8 * π ^ 2 * C_norm) := by
          rw [htₙ_Aₙ]; field_simp
        rw [hs_val, mul_pow, ← h2']
        exact h1'
      let z : ℝ := (n : ℝ) * Real.exp (-8 * π ^ 2 * C_norm)
      have hz_pos : 0 < z := by positivity
      have hlog_z : Real.log z = Real.log n - 8 * π ^ 2 * C_norm := by
        dsimp only [z]
        rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hexp_eq_rpow : Real.exp ((4 - β + Aₙ) * (Real.log n - 8 * π ^ 2 * C_norm)) =
          z ^ (4 - β + Aₙ) := by
        rw [← hlog_z, mul_comm, ← Real.rpow_def_of_pos hz_pos]
      have hz_4mb : z ^ (4 - β) = (n : ℝ) ^ (4 - β) * C_exp_n := by
        dsimp only [z, C_exp_n]
        rw [Real.mul_rpow hn_pos.le (Real.exp_pos _).le]
        congr 1
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; ring
      have hz_An : 1 + Aₙ ≤ z ^ Aₙ := by
        have h1' : Real.exp Aₙ ≤ z ^ Aₙ := by
          have hle := Real.rpow_le_rpow (Real.exp_pos 1).le hexp_n hAₙ_nn
          have heq : (Real.exp 1) ^ Aₙ = Real.exp Aₙ := by
            rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
          exact heq ▸ hle
        linarith [Real.add_one_le_exp Aₙ]
      have hexp_ge_low : (n : ℝ) ^ (4 - β) * C_exp_n * (1 + Aₙ) ≤
          Real.exp (α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2) := by
        have h1' := Real.exp_le_exp.2 harg_ge
        rw [hexp_eq_rpow, Real.rpow_add hz_pos, hz_4mb] at h1'
        exact (mul_le_mul_of_nonneg_left hz_An (by positivity)).trans h1'
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_le : ‖x‖ ≤ 1 / (n : ℝ) :=
        (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball : ‖x‖ < 1 / (n : ℝ)).le
      have hnorm_inv : (n : ℝ) ^ β ≤ (‖x‖ ^ β)⁻¹ := by
        have h1' := Real.rpow_le_rpow hx_pos.le hx_le hβ0
        calc (n : ℝ) ^ β = ((1 / (n : ℝ)) ^ β)⁻¹ := by
              rw [one_div, Real.inv_rpow hn_pos.le, inv_inv]
          _ ≤ (‖x‖ ^ β)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx_pos β) h1'
      have hn4_eq : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 - β) * (n : ℝ) ^ β := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [div_eq_mul_inv]
      calc low_const = (ν₀ * ((n : ℝ) ^ (4 - β) * C_exp_n * (1 + Aₙ))) * (n : ℝ) ^ β := by
            dsimp only [low_const]; rw [hn4_eq]; ring
        _ ≤ (ν₀ * Real.exp (α₀ * ((toH2 (tₙ • φₙ)).toL2CLM x) ^ 2)) * (‖x‖ ^ β)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge_low hν₀_pos.le) hnorm_inv
              (Real.rpow_nonneg hn_pos.le β) (by positivity)
        _ ≤ ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) * (‖x‖ ^ β)⁻¹ :=
            mul_le_mul_of_nonneg_right hsf_ge (inv_nonneg.2 (Real.rpow_nonneg hx_pos.le β))
    have hconst_int : ∫ _ in ball (0 : R4) (1 / (n : ℝ)), low_const =
        ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by
      rw [setIntegral_const, smul_eq_mul, volume_ball_R4 (by positivity)]
      have hpow_neg4 : (1 / (n : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (-4 : ℝ) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (n : ℝ) 4, Real.rpow_neg hn_pos.le]; norm_cast
      have hn4_cancel : (n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (4 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
      rw [hpow_neg4]
      dsimp only [low_const]
      calc π ^ 2 / 2 * (n : ℝ) ^ (-4 : ℝ) * (ν₀ * (n : ℝ) ^ (4 : ℝ) * C_exp_n * (1 + Aₙ))
          = ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) * ((n : ℝ) ^ (-4 : ℝ) * (n : ℝ) ^ (4 : ℝ)) := by
            ring
        _ = ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by rw [hn4_cancel, mul_one]
    have htₙ_lower : ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) ≤ tₙ ^ 2 := by
      calc ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ)
          = ∫ _ in ball (0 : R4) (1 / (n : ℝ)), low_const := hconst_int.symm
        _ ≤ ∫ x in ball (0 : R4) (1 / (n : ℝ)),
              ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) / ‖x‖ ^ β :=
            setIntegral_mono_ae_restrict
              (integrableOn_const measure_ball_lt_top.ne eNorm_ne_top)
              hint_mul.integrableOn ((ae_restrict_iff' measurableSet_ball).2 hpt_ball)
        _ ≤ ∫ x : R4,
              ((toH2 (tₙ • φₙ)).toL2CLM x * f x ((toH2 (tₙ • φₙ)).toL2CLM x)) / ‖x‖ ^ β :=
            setIntegral_le_integral hint_mul (.of_forall fun x ↦
              div_nonneg (h2.mul_f_nonneg x _) (Real.rpow_nonneg (norm_nonneg x) β))
        _ = tₙ ^ 2 := htₙ_sq_eq.symm
    have hcontra_strict : tₙ ^ 2 < ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by
      have h4_bd : 4 - β + Aₙ ≤ 4 * (1 + Aₙ) := by linarith
      have ht_ub : tₙ ^ 2 ≤ (8 * π ^ 2 / α₀) * 4 * (1 + Aₙ) := by
        rw [htₙ_Aₙ]
        calc (8 * π ^ 2 / α₀) * (4 - β + Aₙ) ≤ (8 * π ^ 2 / α₀) * (4 * (1 + Aₙ)) := by gcongr
          _ = (8 * π ^ 2 / α₀) * 4 * (1 + Aₙ) := by ring
      have hν_eq : ν₀ * (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) =
          (8 * π ^ 2 / α₀) * 4 * (1 + Aₙ) + (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by
        have hcexp_cancel : Real.exp (8 * π ^ 2 * (4 - β) * C_norm) * C_exp_n = 1 := by
          dsimp only [C_exp_n]
          rw [← Real.exp_add, show 8 * π ^ 2 * (4 - β) * C_norm + -8 * π ^ 2 * (4 - β) * C_norm = 0
            by ring, Real.exp_zero]
        have hpi_ne : π ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
        dsimp only [ν₀]
        calc ((8 * π ^ 2 / α₀) * (2 / π ^ 2) * Real.exp (8 * π ^ 2 * (4 - β) * C_norm) * 4 + 1) *
              (π ^ 2 / 2) * C_exp_n * (1 + Aₙ)
            = (8 * π ^ 2 / α₀) * ((2 / π ^ 2) * (π ^ 2 / 2)) *
                (Real.exp (8 * π ^ 2 * (4 - β) * C_norm) * C_exp_n) * 4 * (1 + Aₙ) +
                (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by ring
          _ = (8 * π ^ 2 / α₀) * 4 * (1 + Aₙ) + (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by
                rw [hcexp_cancel, show (2 / π ^ 2) * (π ^ 2 / 2) = (1 : ℝ) by field_simp [hpi_ne]]
                ring
      have hrem_pos : 0 < (π ^ 2 / 2) * C_exp_n * (1 + Aₙ) := by
        have h1' : 0 < C_exp_n := Real.exp_pos _; positivity
      linarith
    linarith

/-- **Lemma 3.4** under `(H_5)` (`dim4-2.tex` lines 773–778): there exist `n ≥ 2` and
`M < (16π² / α₀)(1 - β / 4)` such that `J(t φ_n) ≤ M` for all `t ≥ 0`. -/
theorem lemma_3_4_of_hypH5 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (h5 : HypH5 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ M : ℝ, M < 16 * π ^ 2 / α₀ * (1 - β / 4) ∧
      ∀ t : ℝ, 0 ≤ t →
        unperturbedFunctional a b f β (t • adamsNormalizedTestFunc hab n) ≤ M := by
  obtain ⟨ν₀, _, h34⟩ := lemma_3_4 hab h1.alpha_pos hβ0 hβ4
  obtain ⟨s₀, hs₀⟩ := (hypH5_def f α₀).1 h5 ν₀
  exact h34 f hf_cont h1 h2 s₀ hs₀

/-- Perturbed min-max level estimate (`dim4-2.tex` lines 1268–1271): under `(H_1)`, `(H_2)`,
and `(H_5)`, there exist `n ≥ 2`, `ε₀ > 0`, and `M < (16π² / α₀)(1 - β / 4)` such that
`J_ε(t φ_n) ≤ M` for all `0 ≤ ε ≤ ε₀` and all `t ≥ 0`. -/
theorem energyFunctional_max_ray_lt_of_hypH5 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (h5 : HypH5 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (h : StrongDual ℝ (EnergySpace a b)) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ ε₀ > 0, ∃ M : ℝ, M < 16 * π ^ 2 / α₀ * (1 - β / 4) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ t : ℝ, 0 ≤ t →
        energyFunctional a b f β ε h (t • adamsNormalizedTestFunc hab n) ≤ M := by
  obtain ⟨n, hn2, M₀, hM₀_lt, hray⟩ := lemma_3_4_of_hypH5 hab hf_cont h1 h2 h5 hβ0 hβ4
  let φₙ : EnergySpace a b := adamsNormalizedTestFunc hab n
  have hφ_ne : φₙ ≠ 0 := by
    intro h0
    have hn1 := norm_adamsNormalizedTestFunc hab hn2
    change ‖φₙ‖ = 1 at hn1
    rw [h0, norm_zero] at hn1
    norm_num at hn1
  let h' : StrongDual ℝ (EnergySpace a b) := if h φₙ ≤ 0 then h else -h
  have hh'_val : -h' φₙ = |h φₙ| := by
    dsimp only [h']
    split_ifs with hle
    · rw [abs_of_nonpos hle]
    · push Not at hle
      rw [neg_apply, neg_neg, abs_of_pos hle]
  have hlim : Tendsto (fun t : ℝ ↦ energyFunctional a b f β 1 h' (t • φₙ)) atTop atBot :=
    lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 1 h' hφ_ne
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim (Iic_mem_atBot M₀))
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := 16 * π ^ 2 / α₀ * (1 - β / 4)
  let δ : ℝ := (L - M₀) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.2 hM₀_lt)
  let M : ℝ := M₀ + δ
  have hM_lt : M < L := by dsimp only [M, δ, L]; linarith
  have hM₀_le : M₀ ≤ M := le_add_of_nonneg_right hδ_pos.le
  let ε₀ : ℝ := min 1 (δ / (T * (|h φₙ| + 1)))
  refine ⟨n, hn2, ε₀, lt_min zero_lt_one (by positivity), M, hM_lt, fun ε hε0 hε_le t ht0 ↦ ?_⟩
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  rcases le_or_gt T t with ht_ge | ht_lt
  · have hJ' : energyFunctional a b f β 1 h' (t • φₙ) ≤ M₀ :=
      hT₀ t ((le_max_left T₀ 1).trans ht_ge)
    have hcmp : energyFunctional a b f β ε h (t • φₙ) ≤
        energyFunctional a b f β 1 h' (t • φₙ) := by
      rw [energyFunctional_def, energyFunctional_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        one_mul]
      have hlin : -(ε * (t * h φₙ)) ≤ t * (-h' φₙ) := by
        rw [hh'_val]
        calc -(ε * (t * h φₙ)) = t * (ε * (-h φₙ)) := by ring
          _ ≤ t * (ε * |h φₙ|) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (neg_le_abs _) hε0) ht0
          _ ≤ t * (1 * |h φₙ|) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hε_le1 (abs_nonneg _)) ht0
          _ = t * |h φₙ| := by rw [one_mul]
      linarith
    exact (hcmp.trans hJ').trans hM₀_le
  · have hJ0 : energyFunctional a b f β 0 0 (t • φₙ) ≤ M₀ := by
      simpa only [energyFunctional_zero_eq_unperturbed] using hray t ht0
    have hε_le_δ : ε ≤ δ / (T * (|h φₙ| + 1)) := hε_le.trans (min_le_right _ _)
    have hlin : -(ε * (t * h φₙ)) ≤ δ := by
      calc -(ε * (t * h φₙ)) = ε * t * (-h φₙ) := by ring
        _ ≤ ε * t * |h φₙ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg hε0 ht0)
        _ ≤ (δ / (T * (|h φₙ| + 1))) * T * (|h φₙ| + 1) := by gcongr; linarith
        _ = δ := by field_simp
    have hval_eq : energyFunctional a b f β ε h (t • φₙ) =
        energyFunctional a b f β 0 0 (t • φₙ) - ε * (t * h φₙ) := by
      rw [energyFunctional_def, energyFunctional_def, map_smul, smul_eq_mul]; ring
    rw [hval_eq]
    dsimp only [M]
    linarith

end Papers.arxiv_1105_1528

end
