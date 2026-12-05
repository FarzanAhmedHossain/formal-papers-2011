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

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Papers.arxiv_1105_1528.PalaisSmaleAndLevel
public import Papers.arxiv_1105_1528.VariationalGeometry

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Existence and Multiplicity Theorems (`Theorem 1.3`–`Theorem 1.6`)

Formalizes the main elliptic PDE existence and multiplicity theorems (`Theorem 1.3`, `Theorem 1.4`,
`Theorem 1.5`, and `Theorem 1.6`) from Yunyan Yang, *Adams type inequalities and related elliptic
partial differential equations in dimension four* (`arXiv:1105.1528v1`), together with a joint
non-vacuity witness on the explicit model weights `modelWeightA`, `modelWeightB` and model
nonlinearity `modelNonlinearity`.

## Main declarations
- `theorem_1_3` (`Theorem 1.3`): nontrivial mountain-pass weak solution of eq. (1.20)
  (`ε = 0`) with mountain-pass level strictly below `(16π² / α₀)(1 - β / 4)`.
- `theorem_1_4` (`Theorem 1.4`): mountain-pass weak solution of eq. (1.14) for small `ε > 0`.
- `theorem_1_5` (`Theorem 1.5`): negative-energy weak solution of eq. (1.14) for small
  `ε > 0` via Ekeland's variational principle (`Lemma 3.2`, `Lemma 3.3`, `Lemma 3.9`).
- `theorem_1_6` (`Theorem 1.6`): existence of two distinct weak solutions of eq. (1.14) for
  small `ε > 0` via concentration-compactness (`Lemma 3.10`).
- `joint_nonvacuity_model`: concrete joint inhabitation of `Theorem 1.3`–`Theorem 1.6` on the
  model weights `a(x) = 1`, `b(x) = 1 + ‖x‖⁶`, nonlinearity `f(x, s) = s (e^{s²} - 1)`, `β = 1`,
  and a nonzero dual source `h ∈ E^*`.

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 287–334,
995–1074, 1153–1175, and 1228–1319).

## Formalization notes
All statements in `Theorem 1.3`–`Theorem 1.6` hold without source modifications; for the
`Lemma 3.5` Carathéodory hypothesis repair used in the Palais–Smale compactness step,
see `Papers/arxiv_1105_1528/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open EnergySpace Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma integrable_abs_rpow_of_one_le' {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {q : ℝ} (hq : 1 ≤ q) (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦ |(toH2 u).toL2CLM x| ^ q) volume := by
  have hm := (energySpace_memLp_of_one_le hab hq u).integrable_norm_rpow
    (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hm

private lemma toH2_sub_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    ((toH2 (u - v)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ (toH2 u).toL2CLM x - (toH2 v).toL2CLM x := by
  rw [EnergySpace.toH2_sub hab, map_sub]
  exact ae_of_restrict_top (Lp.coeFn_sub _ _)

private lemma toH2_smul_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (c : ℝ)
    (u : EnergySpace a b) :
    ((toH2 (c • u)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ c * (toH2 u).toL2CLM x := by
  rw [EnergySpace.toH2_smul hab, map_smul]
  exact (ae_of_restrict_top (Lp.coeFn_smul c (toH2 u).toL2CLM)).mono fun _ hx ↦ by
    rw [hx, Pi.smul_apply, smul_eq_mul]

private lemma tendsto_rpow_zero {g : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun k ↦ (g k) ^ r) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, Real.zero_rpow hr.ne'] using
    ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).tendsto 0).comp hg

private lemma weak_solution_nonzero_of_eps_h {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (h1 : HypH1 f α₀) {ε : ℝ} (hε : ε ≠ 0)
    {h : StrongDual ℝ (EnergySpace a b)} (hh : h ≠ 0) {u : EnergySpace a b}
    (hu : IsWeakSolution a b f β ε h u) : u ≠ 0 := by
  rintro rfl
  have h0_ae : ((toH2 (0 : EnergySpace a b)).toL2CLM : R4 → ℝ) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    rw [EnergySpace.toH2_zero hab, map_zero]
    exact (ae_of_restrict_top (Lp.coeFn_zero ℝ 2 _)).mono fun _ hx ↦ by rw [hx]; rfl
  refine hh (ContinuousLinearMap.ext fun φ ↦ ?_)
  have hφ := (isWeakSolution_iff a b f β ε h 0).1 hu φ
  have hint0 :
      ∫ x : R4, f x ((toH2 (0 : EnergySpace a b)).toL2CLM x) / ‖x‖ ^ β * (toH2 φ).toL2CLM x =
        0 := by
    have hae : (fun x : R4 ↦
        f x ((toH2 (0 : EnergySpace a b)).toL2CLM x) / ‖x‖ ^ β * (toH2 φ).toL2CLM x)
        =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [h0_ae] with x hx
      rw [hx, h1.f_zero x, zero_div, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [inner_zero_left, hint0, zero_add] at hφ
  exact (mul_eq_zero.1 hφ.symm).resolve_left hε

private lemma norm_fderiv_le_of_ekeland_ball {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    {r γ : ℝ} (hγ : 0 ≤ γ) {y : EnergySpace a b} (hy_lt : ‖y‖ < r)
    (hekeland : ∀ z : EnergySpace a b, z ∈ closedBall (0 : EnergySpace a b) r → z ≠ y →
      energyFunctional a b f β ε h y <
        energyFunctional a b f β ε h z + γ * dist z y) :
    ‖fderiv ℝ (energyFunctional a b f β ε h) y‖ ≤ γ := by
  let J := energyFunctional a b f β ε h
  let L : StrongDual ℝ (EnergySpace a b) := fderiv ℝ J y
  have hJ_fd : HasFDerivAt J L y := by
    have hfd := hasFDerivAt_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h y
    rwa [← hfd.fderiv] at hfd
  have hdir_lower : ∀ w : EnergySpace a b, -(γ * ‖w‖) ≤ L w := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let t₁ : ℝ := (r - ‖y‖) / ‖w‖
      have ht₁_pos : 0 < t₁ := div_pos (sub_pos.2 hy_lt) hw_pos
      have hd : HasDerivAt (fun s : ℝ ↦ J (y + s • w)) (L w) 0 :=
        hasDerivAt_comp_add_smul hJ_fd
      have hslope := hd.tendsto_slope_zero_right
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hslope
      have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          -(γ * ‖w‖) ≤ t⁻¹ * (J (y + t • w) - J y) := by
        refine eventually_nhdsWithin_iff.2
          (Metric.eventually_nhds_iff.2 ⟨t₁, ht₁_pos, fun {t} ht (ht0 : (0 : ℝ) < t) ↦ ?_⟩)
        have ht_lt : t < t₁ := by
          simpa only [Real.dist_eq, sub_zero, abs_of_pos ht0] using ht
        have hball : y + t • w ∈ closedBall (0 : EnergySpace a b) r := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htw : t * ‖w‖ < r - ‖y‖ := (lt_div_iff₀ hw_pos).1 ht_lt
          calc ‖y + t • w‖ ≤ ‖y‖ + ‖t • w‖ := norm_add_le _ _
            _ = ‖y‖ + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
            _ ≤ r := by linarith
        have hne : y + t • w ≠ y := by
          intro heq
          have htw0 : t • w = 0 := by simpa using congrArg (· - y) heq
          rcases smul_eq_zero.1 htw0 with h0 | h0
          · exact ht0.ne' h0
          · exact hw h0
        have hek := hekeland (y + t • w) hball hne
        have hdist : dist (y + t • w) y = t * ‖w‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
        rw [hdist] at hek
        rw [neg_le_iff_add_nonneg]
        have hnum : 0 ≤ J (y + t • w) - J y + γ * (t * ‖w‖) := by linarith
        calc 0 ≤ t⁻¹ * (J (y + t • w) - J y + γ * (t * ‖w‖)) :=
              mul_nonneg (inv_nonneg.2 ht0.le) hnum
          _ = t⁻¹ * (J (y + t • w) - J y) + γ * ‖w‖ := by
              rw [mul_add]; congr 1; field_simp [ht0.ne']
      exact ge_of_tendsto hslope h_ev
  refine ContinuousLinearMap.opNorm_le_bound L hγ fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨hdir_lower w, ?_⟩
  have hneg := hdir_lower (-w)
  rw [map_neg, norm_neg] at hneg
  linarith

private lemma exists_ekeland_neg_energy_solution {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) {ε : ℝ} (hε : 0 < ε)
    {h : StrongDual ℝ (EnergySpace a b)} (hh : h ≠ 0) {r ϑ : ℝ} (hr0 : 0 < r) (hϑ0 : 0 < ϑ)
    (hr_sub : r ^ 2 < 32 * π ^ 2 / α₀ * (1 - β / 4))
    (hsphere : ∀ u : EnergySpace a b, ‖u‖ = r → ϑ ≤ energyFunctional a b f β ε h u)
    (hbdd : BddBelow (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) r)) :
    ∃ u₀ : EnergySpace a b, u₀ ≠ 0 ∧ IsWeakSolution a b f β ε h u₀ ∧
      energyFunctional a b f β ε h u₀ =
        sInf (energyFunctional a b f β ε h '' closedBall (0 : EnergySpace a b) r) ∧
      energyFunctional a b f β ε h u₀ < 0 := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  let J := energyFunctional a b f β ε h
  let C : Set (EnergySpace a b) := closedBall (0 : EnergySpace a b) r
  let c₀ : ℝ := sInf (J '' C)
  obtain ⟨τ, hτ, v, hv_norm, hneg_ray, _, _⟩ :=
    lemma_3_3 hab hf_cont h1 hβ0 hβ4 hε hh
  let t₀ : ℝ := min (τ / 2) (r / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hτ) (half_pos hr0)
  have ht₀_lt_τ : t₀ < τ := (min_le_left _ _).trans_lt (half_lt_self hτ)
  have ht₀_le_r : t₀ ≤ r := (min_le_right _ _).trans (half_le_self hr0.le)
  have hmem_t₀ : t₀ • v ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht₀_pos.le,
      hv_norm, mul_one]
    exact ht₀_le_r
  have hc₀_neg : c₀ < 0 :=
    (csInf_le hbdd ⟨t₀ • v, hmem_t₀, rfl⟩).trans_lt (hneg_ray t₀ ht₀_pos ht₀_lt_τ)
  let δ : ℕ → ℝ := fun k ↦ min (((k : ℝ) + 1)⁻¹ ^ 2) (-c₀ / 2)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ lt_min (by positivity) (by linarith)
  have hδ_le_c : ∀ k : ℕ, δ k ≤ -c₀ / 2 := fun k ↦ min_le_right _ _
  have hδ_le_inv : ∀ k : ℕ, δ k ≤ ((k : ℝ) + 1)⁻¹ ^ 2 := fun k ↦ min_le_left _ _
  have hJ_cont : Continuous J := (contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h).continuous
  have hstep : ∀ k : ℕ, ∃ y : EnergySpace a b, ‖y‖ ≤ r ∧ c₀ ≤ J y ∧ J y ≤ c₀ + δ k ∧
      ∀ z : EnergySpace a b, z ∈ C → z ≠ y → J y < J z + Real.sqrt (δ k) * dist z y := by
    intro k
    obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMinOn
      ⟨0, Metric.mem_closedBall_self hr0.le⟩ hbdd (hδ_pos k)
    let lam : ℝ := Real.sqrt (δ k)
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 (hδ_pos k)
    have hdiv_sqrt : δ k / lam = lam := by
      rw [← Real.mul_self_sqrt (hδ_pos k).le]
      exact mul_div_cancel_right₀ _ hlam_pos.ne'
    obtain ⟨y, hyC, hle_x, _, hstrict⟩ := TauCeti.ekeland_on_isClosed isClosed_closedBall
      hJ_cont.continuousOn.lowerSemicontinuousOn hbdd (hδ_pos k) hlam_pos hx₀.1 hx₀.2
    rw [hdiv_sqrt] at hle_x hstrict
    have hy_norm : ‖y‖ ≤ r := by simpa only [C, Metric.mem_closedBall, dist_zero_right] using hyC
    have hy_inf : c₀ ≤ J y := csInf_le hbdd ⟨y, hyC, rfl⟩
    have hy_ub : J y ≤ c₀ + δ k := by
      have hd0 : 0 ≤ lam * dist y x₀ := mul_nonneg hlam_pos.le dist_nonneg
      linarith [hx₀.2]
    exact ⟨y, hy_norm, hy_inf, hy_ub, hstrict⟩
  choose y hy_norm hy_inf hy_ub hy_strict using hstep
  have hy_lt_r : ∀ k : ℕ, ‖y k‖ < r := fun k ↦ by
    refine lt_of_le_of_ne (hy_norm k) fun heq ↦ ?_
    have hs := hsphere (y k) heq
    have hub := hy_ub k
    have hdk := hδ_le_c k
    linarith
  have hy_fderiv : ∀ k : ℕ, ‖fderiv ℝ J (y k)‖ ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    refine (norm_fderiv_le_of_ekeland_ball hab hf_cont h1 hβ0 hβ4 ε h (Real.sqrt_nonneg (δ k))
      (hy_lt_r k) (hy_strict k)).trans ?_
    calc Real.sqrt (δ k) ≤ Real.sqrt (((k : ℝ) + 1)⁻¹ ^ 2) := Real.sqrt_le_sqrt (hδ_le_inv k)
      _ = ((k : ℝ) + 1)⁻¹ := Real.sqrt_sq (by positivity)
  have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hinv_lim.pow 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
      (fun k ↦ (hδ_pos k).le) hδ_le_inv
  have hJ_lim : Tendsto (J ∘ y) atTop (𝓝 c₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hδ_lim.const_add c₀) hy_inf hy_ub
  have hfd_lim : Tendsto (fun k : ℕ ↦ ‖fderiv ℝ J (y k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
      (fun _ ↦ norm_nonneg _) hy_fderiv
  have hy_ps : TauCeti.IsPalaisSmaleSeqAt J c₀ y := ⟨hJ_lim, hfd_lim⟩
  obtain ⟨σ, u₀, hσ, hu₀_lim, hu₀_sol⟩ := lemma_3_9 hab hf_cont h1 hβ0 hβ4 ε h c₀ y hy_ps
    ⟨r ^ 2, hr_sub, .of_forall fun k ↦ pow_le_pow_left₀ (norm_nonneg _) (hy_norm k) 2⟩
  have hJu₀_eq : J u₀ = c₀ :=
    tendsto_nhds_unique ((hJ_cont.tendsto u₀).comp hu₀_lim) (hJ_lim.comp hσ.tendsto_atTop)
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hJ0 : J 0 = 0 := energyFunctional_zero_apply hab f β ε h
    rw [h0, hJ0] at hJu₀_eq
    linarith
  exact ⟨u₀, hu₀_ne, hu₀_sol, hJu₀_eq, by change J u₀ < 0; rw [hJu₀_eq]; exact hc₀_neg⟩

/-- **Theorem 1.3** (`dim4-2.tex`, lines 287–297, proof lines 995–1053): under `(A_1)`, `(A_2)`,
and `(H_1)`–`(H_5)` with `0 ≤ β < 4`, the unperturbed equation (1.20) (`ε = 0`) admits
a nontrivial mountain-pass weak solution `u ∈ EnergySpace a b` with positive energy at or below
the mountain-pass minimax level `c < (16π² / α₀)(1 - β / 4)`. -/
theorem theorem_1_3 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (h3 : HypH3 f) (h4 : HypH4 a b f β) (h5 : HypH5 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) :
    ∃ (e : EnergySpace a b) (ρ ϑ : ℝ),
      TauCeti.HasMountainPassGeometry (unperturbedFunctional a b f β) e ρ ϑ ∧
      ∃ u : EnergySpace a b, u ≠ 0 ∧ IsWeakSolution a b f β 0 0 u ∧
        0 < unperturbedFunctional a b f β u ∧
        unperturbedFunctional a b f β u ≤
          TauCeti.originMountainPassLevel (unperturbedFunctional a b f β) e ∧
        TauCeti.originMountainPassLevel (unperturbedFunctional a b f β) e <
          16 * π ^ 2 / α₀ * (1 - β / 4) := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  let J := unperturbedFunctional a b f β
  obtain ⟨r₀, hr₀, h32⟩ := lemma_3_2_zero hab hf_cont h1 h4 hβ0 hβ4
  obtain ⟨ϑ, hϑ, hsphere⟩ := h32 r₀ hr₀ le_rfl
  obtain ⟨n, hn2, M, hM_lt, hray⟩ := lemma_3_4_of_hypH5 hab hf_cont h1 h2 h5 hβ0 hβ4
  let φₙ : EnergySpace a b := adamsNormalizedTestFunc hab n
  have hφ_norm : ‖φₙ‖ = 1 := norm_adamsNormalizedTestFunc hab hn2
  have hφ_ne : φₙ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφ_norm
    norm_num at hφ_norm
  have hlim_ray : Tendsto (fun t : ℝ ↦ J (t • φₙ)) atTop atBot := by
    simpa only [J, energyFunctional_zero_eq_unperturbed] using
      lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 0 0 hφ_ne
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hlim_ray (Iic_mem_atBot (-1)))
  let T : ℝ := max T₁ (r₀ + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let e : EnergySpace a b := T • φₙ
  have he_norm : r₀ < ‖e‖ := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg hT_pos.le, hφ_norm, mul_one]
    linarith [le_max_right T₁ (r₀ + 1)]
  have he_val : J e ≤ 0 := (hT₁ T (le_max_left _ _)).trans (by norm_num)
  have hJ0 : J 0 ≤ 0 := by
    change unperturbedFunctional a b f β 0 ≤ 0
    rw [← energyFunctional_zero_eq_unperturbed a b f β 0 0, energyFunctional_zero_apply hab]
  have hmp : TauCeti.HasMountainPassGeometry J e r₀ ϑ :=
    ⟨hr₀, hϑ, he_norm, hJ0, he_val, hsphere⟩
  have hJ_c1 : ContDiff ℝ 1 J := contDiff_unperturbedFunctional hab hf_cont h1 hβ0 hβ4
  have hJ_cont : Continuous J := hJ_c1.continuous
  let c : ℝ := TauCeti.originMountainPassLevel J e
  have hc_pos : 0 < c := hmp.mountainPassLevel_pos hJ_cont
  have hc_le_M : c ≤ M := by
    have hpath_le : TauCeti.pathSupremum J (TauCeti.straightLinePath e) ≤ M := by
      refine (TauCeti.pathSupremum_le_iff hJ_cont).2 fun t ↦ ?_
      rw [TauCeti.straightLinePath_apply]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      simpa only [e, smul_smul] using hray ((t : ℝ) * T) (mul_nonneg ht0 hT_pos.le)
    exact (TauCeti.mountainPassLevel_le_pathSupremum hJ_cont
      (TauCeti.straightLinePath_mem_mountainPassPaths e)).trans hpath_le
  have hc_lt : c < 16 * π ^ 2 / α₀ * (1 - β / 4) := hc_le_M.trans_lt hM_lt
  obtain ⟨u_seq, hps⟩ := hmp.exists_isPalaisSmaleSeqAt hJ_c1
  have hJ_eq : J = energyFunctional a b f β 0 0 := by
    ext w; exact (energyFunctional_zero_eq_unperturbed a b f β 0 w).symm
  have hps0 : TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β 0 0) c u_seq := hJ_eq ▸ hps
  obtain ⟨σ, u₀, hσ, _, hweak, _, _, _, hpot_lim, _, hu₀_sol⟩ :=
    lemma_3_7 hab hf_cont h1 h2 h3 hβ0 hβ4 0 0 c u_seq hps0
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu0
    have hpot0 : nonlinPotentialTerm a b f β u₀ = 0 := by
      have hJ0_val : energyFunctional a b f β 0 0 0 = 0 := energyFunctional_zero_apply hab f β 0 0
      rw [energyFunctional_def, norm_zero, zero_pow (by norm_num), mul_zero, zero_mul, sub_zero,
        zero_sub, neg_eq_zero] at hJ0_val
      rwa [hu0]
    have hhalf_sq :
        Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖u_seq (σ k)‖ ^ 2) atTop (𝓝 c) := by
      have hlim_sub := (hps.tendsto_apply.comp hσ.tendsto_atTop).add hpot_lim
      rw [hpot0, add_zero] at hlim_sub
      exact hlim_sub.congr fun k ↦ by
        change J (u_seq (σ k)) + nonlinPotentialTerm a b f β (u_seq (σ k)) = _
        rw [show J (u_seq (σ k)) = (1 / 2 : ℝ) * ‖u_seq (σ k)‖ ^ 2 -
          nonlinPotentialTerm a b f β (u_seq (σ k)) from unperturbedFunctional_def a b f β _]
        ring
    have hnorm_sq_lim : Tendsto (fun k ↦ ‖u_seq (σ k)‖ ^ 2) atTop (𝓝 (2 * c)) := by
      simpa only [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using
        hhalf_sq.const_mul 2
    let L : ℝ := 32 * π ^ 2 / α₀ * (1 - β / 4)
    have h2c_lt : 2 * c < L := by
      have hL_eq : L = 2 * (16 * π ^ 2 / α₀ * (1 - β / 4)) := by dsimp only [L]; ring
      linarith [hc_lt, hL_eq]
    let B : ℝ := (2 * c + L) / 2
    have h2c_lt_B : 2 * c < B := by dsimp only [B]; linarith
    have hB_lt_L : B < L := by dsimp only [B]; linarith
    have hsub_ev : ∀ᶠ k in atTop, ‖u_seq (σ k)‖ ^ 2 ≤ B :=
      (hnorm_sq_lim.eventually (gt_mem_nhds h2c_lt_B)).mono fun _ hk ↦ hk.le
    obtain ⟨τ, u₀', hτ, hu₀'_lim, _⟩ := lemma_3_9 hab hf_cont h1 hβ0 hβ4 0 0 c (u_seq ∘ σ)
      (hps0.comp_strictMono hσ) ⟨B, hB_lt_L, hsub_ev.frequently⟩
    have hu₀'_eq : u₀' = u₀ := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have h1' : Tendsto (fun k ↦ ⟪u_seq (σ (τ k)), v⟫_ℝ) atTop (𝓝 ⟪u₀', v⟫_ℝ) :=
        ((Continuous.inner continuous_id continuous_const).tendsto u₀').comp hu₀'_lim
      have h2' : Tendsto (fun k ↦ ⟪u_seq (σ (τ k)), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) :=
        (hweak v).comp hτ.tendsto_atTop
      exact tendsto_nhds_unique h1' h2'
    have hJ_lim0 : Tendsto (fun k ↦ J (u_seq (σ (τ k)))) atTop (𝓝 0) := by
      have hu₀'_zero : u₀' = 0 := hu₀'_eq.trans hu0
      have h0 := (hJ_cont.tendsto 0).comp (hu₀'_zero ▸ hu₀'_lim)
      rwa [show J 0 = 0 from by
        change unperturbedFunctional a b f β 0 = 0
        rw [← energyFunctional_zero_eq_unperturbed a b f β 0 0,
          energyFunctional_zero_apply hab]] at h0
    have hJ_limc : Tendsto (fun k ↦ J (u_seq (σ (τ k)))) atTop (𝓝 c) :=
      hps.tendsto_apply.comp (hσ.comp hτ).tendsto_atTop
    exact hc_pos.ne (tendsto_nhds_unique hJ_lim0 hJ_limc)
  have hJu₀_le : J u₀ ≤ c := by
    have hlow_lim : Tendsto
        (fun k ↦ ⟪u_seq (σ k), u₀⟫_ℝ - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 -
          nonlinPotentialTerm a b f β (u_seq (σ k)))
        atTop (𝓝 (J u₀)) := by
      have hid : ⟪u₀, u₀⟫_ℝ - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 - nonlinPotentialTerm a b f β u₀ = J u₀ := by
        dsimp only [J]; rw [real_inner_self_eq_norm_sq, unperturbedFunctional_def]; ring
      rw [← hid]
      exact (((hweak u₀).sub tendsto_const_nhds).sub hpot_lim)
    refine le_of_tendsto_of_tendsto' hlow_lim (hps.tendsto_apply.comp hσ.tendsto_atTop) fun k ↦ ?_
    have hsq : 2 * ⟪u_seq (σ k), u₀⟫_ℝ - ‖u₀‖ ^ 2 ≤ ‖u_seq (σ k)‖ ^ 2 := by
      have h0 : 0 ≤ ‖u_seq (σ k) - u₀‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at h0
      linarith
    change ⟪u_seq (σ k), u₀⟫_ℝ - (1 / 2 : ℝ) * ‖u₀‖ ^ 2 -
        nonlinPotentialTerm a b f β (u_seq (σ k)) ≤ J (u_seq (σ k))
    dsimp only [J]
    rw [unperturbedFunctional_def]
    linarith
  have hJu₀_pos : 0 < J u₀ := by
    obtain ⟨μ, hμ2, hμ_cond⟩ := (hypH2_def f).1 h2
    have hμ_pos : 0 < μ := by linarith
    have hsol0 := (isWeakSolution_iff a b f β 0 0 u₀).1 hu₀_sol u₀
    rw [real_inner_self_eq_norm_sq, zero_mul, add_zero] at hsol0
    have hμ_int : μ * nonlinPotentialTerm a b f β u₀ ≤ ‖u₀‖ ^ 2 := by
      rw [nonlinPotentialTerm_def, ← integral_const_mul, hsol0]
      refine integral_mono
        ((integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 u₀).const_mul μ)
        (integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 u₀ u₀) fun x ↦ ?_
      rw [mul_div_assoc', div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg x) β)
      rcases eq_or_ne ((toH2 u₀).toL2CLM x) 0 with hs0 | hsne
      · simp [hs0, potentialF_zero]
      · simpa only [mul_comm ((toH2 u₀).toL2CLM x) _] using (hμ_cond x _ hsne).2
    have hpot_le : nonlinPotentialTerm a b f β u₀ ≤ (1 / μ) * ‖u₀‖ ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hμ_pos]
      linarith
    have hu₀_norm_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu₀_ne)
    have hcoef_pos : 0 < 1 / 2 - 1 / μ := by
      rw [sub_pos, one_div_lt_one_div hμ_pos zero_lt_two]; exact hμ2
    calc 0 < (1 / 2 - 1 / μ) * ‖u₀‖ ^ 2 := mul_pos hcoef_pos hu₀_norm_pos
      _ ≤ (1 / 2 : ℝ) * ‖u₀‖ ^ 2 - nonlinPotentialTerm a b f β u₀ := by linarith
      _ = J u₀ := (unperturbedFunctional_def a b f β u₀).symm
  exact ⟨e, r₀, ϑ, hmp, u₀, hu₀_ne, hu₀_sol, hJu₀_pos, hJu₀_le, hc_lt⟩

/-- **Theorem 1.4** (`dim4-2.tex`, lines 307–313, proof lines 1057–1074): under `(A_1)`, `(A_2)`,
and `(H_1)`–`(H_4)` with `0 ≤ β < 4`, for any `h ∈ E^*`, there exists `ε₁ > 0` such that for all
`0 < ε < ε₁`, `J_ε` has mountain-pass geometry and admits a mountain-pass Palais–Smale sequence
weakly converging along a subsequence to a weak solution `u_M` of eq. (1.14). -/
theorem theorem_1_4 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (h3 : HypH3 f) (h4 : HypH4 a b f β)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (h : StrongDual ℝ (EnergySpace a b)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (e : EnergySpace a b) (ρ ϑ : ℝ),
        TauCeti.HasMountainPassGeometry (energyFunctional a b f β ε h) e ρ ϑ ∧
        ∃ (u : ℕ → EnergySpace a b) (σ : ℕ → ℕ) (u_M : EnergySpace a b),
          StrictMono σ ∧
          TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β ε h)
            (TauCeti.originMountainPassLevel (energyFunctional a b f β ε h) e) u ∧
          (∀ v : EnergySpace a b,
            Tendsto (fun k ↦ ⟪u (σ k), v⟫_ℝ) atTop (𝓝 ⟪u_M, v⟫_ℝ)) ∧
          IsWeakSolution a b f β ε h u_M := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  have : Nontrivial (EnergySpace a b) := EnergySpace.nontrivial hab
  obtain ⟨ε₁, hε₁, r_eps, ϑ_eps, _, h32⟩ := lemma_3_2_eps hab hf_cont h1 h4 hβ0 hβ4 h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EnergySpace a b)
  let v : EnergySpace a b := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    norm_num at hv_norm
  refine ⟨ε₁, hε₁, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨hr_pos, hϑ_pos, hsphere, _⟩ := h32 ε hε0 hε1
  have hlim_ray := lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 ε h hv_ne
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hlim_ray (Iic_mem_atBot (-1)))
  let T : ℝ := max T₁ (r_eps ε + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let e : EnergySpace a b := T • v
  have he_norm : r_eps ε < ‖e‖ := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg hT_pos.le, hv_norm, mul_one]
    linarith [le_max_right T₁ (r_eps ε + 1)]
  have he_val : energyFunctional a b f β ε h e ≤ 0 := (hT₁ T (le_max_left _ _)).trans (by norm_num)
  have hJ0 : energyFunctional a b f β ε h 0 ≤ 0 :=
    (energyFunctional_zero_apply hab f β ε h).le
  have hmp : TauCeti.HasMountainPassGeometry (energyFunctional a b f β ε h) e (r_eps ε) (ϑ_eps ε) :=
    ⟨hr_pos, hϑ_pos, he_norm, hJ0, he_val, hsphere⟩
  have hJ_c1 := contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h
  obtain ⟨u, hps⟩ := hmp.exists_isPalaisSmaleSeqAt hJ_c1
  obtain ⟨σ, u_M, hσ, _, hweak, _, _, _, _, _, hsol⟩ :=
    lemma_3_7 hab hf_cont h1 h2 h3 hβ0 hβ4 ε h _ u hps
  exact ⟨e, r_eps ε, ϑ_eps ε, hmp, u, σ, u_M, hσ, hps, hweak, hsol⟩

/-- **Theorem 1.5** (`dim4-2.tex`, lines 316–323, proof lines 1153–1175): under `(A_1)`, `(A_2)`,
`(H_1)`, `(H_2)`, `(H_4)` with `0 ≤ β < 4`, and `h ≠ 0`, there exists `ε₂ > 0` such that for all
`0 < ε < ε₂`, eq. (1.14) admits a nontrivial weak solution `u₀ ∈ EnergySpace a b` with
strictly negative energy `J_ε(u₀) < 0`. -/
theorem theorem_1_5 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (_h2 : HypH2 f) (h4 : HypH4 a b f β)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) {h : StrongDual ℝ (EnergySpace a b)} (hh : h ≠ 0) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      ∃ u₀ : EnergySpace a b, u₀ ≠ 0 ∧ IsWeakSolution a b f β ε h u₀ ∧
        energyFunctional a b f β ε h u₀ < 0 := by
  obtain ⟨ε₁, hε₁, r_eps, ϑ_eps, hr_lim, h32⟩ := lemma_3_2_eps hab hf_cont h1 h4 hβ0 hβ4 h
  have hα₀ : 0 < α₀ := h1.alpha_pos
  have hcrit_pos : 0 < 32 * π ^ 2 / α₀ * (1 - β / 4) :=
    mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hα₀) (by linarith)
  let r_crit : ℝ := Real.sqrt (32 * π ^ 2 / α₀ * (1 - β / 4))
  have hr_crit_pos : 0 < r_crit := Real.sqrt_pos.2 hcrit_pos
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhds_nhds.1 hr_lim r_crit hr_crit_pos
  let ε₂ : ℝ := min ε₁ δ
  refine ⟨ε₂, lt_min hε₁ hδ, fun ε hε0 hε2 ↦ ?_⟩
  obtain ⟨hr_pos, hϑ_pos, hsphere, hbdd⟩ := h32 ε hε0 (hε2.trans_le (min_le_left _ _))
  have hr_lt_crit : r_eps ε < r_crit := by
    have hε_dist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact hε2.trans_le (min_le_right _ _)
    have hr_dist := hδ_lim hε_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    exact hr_dist
  have hr_sq_lt : (r_eps ε) ^ 2 < 32 * π ^ 2 / α₀ * (1 - β / 4) := by
    have h1' : (r_eps ε) ^ 2 < r_crit ^ 2 :=
      pow_lt_pow_left₀ hr_lt_crit hr_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hcrit_pos.le] at h1'
  obtain ⟨u₀, hu₀_ne, hu₀_sol, _, hJu₀_neg⟩ := exists_ekeland_neg_energy_solution hab hf_cont h1
    hβ0 hβ4 hε0 hh hr_pos hϑ_pos hr_sq_lt hsphere hbdd
  exact ⟨u₀, hu₀_ne, hu₀_sol, hJu₀_neg⟩

private lemma thm_1_6_linear_term_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β s s' R Cs : ℝ} (hconj_s : s.HolderConjugate s') (hCs : 0 < Cs)
    (hs_bd : ∀ w : EnergySpace a b,
      Integrable (fun x : R4 ↦ (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s) volume ∧
      ∫ x : R4, (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s ≤ Cs * ‖w‖ ^ s)
    (v_k u₀ : EnergySpace a b) (hv_k : ‖v_k‖ ≤ R) :
    Integrable (fun x : R4 ↦
        (|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (v_k - u₀)).toL2CLM x|) volume ∧
      ∫ x : R4, (|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (v_k - u₀)).toL2CLM x| ≤
        (Cs * R ^ s) ^ (1 / s) *
          (∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') := by
  have hs_pos : 0 < s := zero_lt_one.trans hconj_s.lt
  let wM := v_k - u₀
  have hT1_ab : ∀ x : R4, |(|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β)| =
      |(toH2 v_k).toL2CLM x| / ‖x‖ ^ β := fun x ↦
    abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))
  obtain ⟨hT1_mul, hT1_cs⟩ := holder_mul_integrable_and_bound hconj_s
    (aestronglyMeasurable_div_norm_rpow
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 v_k)) β)
    (aestronglyMeasurable_toL2 wM)
    ((hs_bd v_k).1.congr (.of_forall fun x ↦ by dsimp only; rw [hT1_ab x]))
    (integrable_abs_rpow_of_one_le' hab hconj_s.symm.lt.le wM)
  refine ⟨hT1_mul.abs.congr (.of_forall fun x ↦ by dsimp only; rw [abs_mul, hT1_ab x]), ?_⟩
  have hT1_norm : ∫ x : R4, |(|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β)| ^ s ≤ Cs * R ^ s := by
    simp_rw [hT1_ab]
    exact (hs_bd v_k).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv_k hs_pos.le) hCs.le)
  have heqL : ∫ x : R4, |(toH2 v_k).toL2CLM x| / ‖x‖ ^ β * |(toH2 wM).toL2CLM x| =
      ∫ x : R4, |(|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β) * (toH2 wM).toL2CLM x| :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_mul, hT1_ab x])
  have heqR : ∫ x : R4, |(toH2 wM).toL2CLM x| ^ s' =
      ∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s' :=
    integral_congr_ae ((toH2_sub_ae hab v_k u₀).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [heqL, ← heqR]
  exact hT1_cs.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hT1_norm (by positivity))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))

private lemma thm_1_6_exp_term_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {α₀ β γ q q' R Cu C_exp : ℝ} (_hα₀ : 0 < α₀) (hγ : 1 ≤ γ)
    (hconj_q : q.HolderConjugate q') (hR : 0 ≤ R) (hCu : 0 < Cu)
    (hv_rpow_bd : ∀ w : EnergySpace a b,
      ∫ x : R4, |(toH2 w).toL2CLM x| ^ (2 * γ * q') ≤ Cu * ‖w‖ ^ (2 * γ * q'))
    (v_k u₀ : EnergySpace a b) (hv_k : ‖v_k‖ ≤ R) (hexp_bd : Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C_exp) :
    Integrable (fun x : R4 ↦ |(toH2 v_k).toL2CLM x| ^ γ * |(toH2 (v_k - u₀)).toL2CLM x| *
        ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) volume ∧
      ∫ x : R4, |(toH2 v_k).toL2CLM x| ^ γ * |(toH2 (v_k - u₀)).toL2CLM x| *
          ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ≤
        ((Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)) *
          (∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q')) := by
  have hq_pos : 0 < q := zero_lt_one.trans hconj_q.lt
  have hq'1 : 1 < q' := hconj_q.symm.lt
  have hq'_pos : 0 < q' := zero_lt_one.trans hq'1
  have h2_conj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  let wM := v_k - u₀
  let g₁ : R4 → ℝ := fun x ↦ |(toH2 v_k).toL2CLM x| ^ γ * |(toH2 wM).toL2CLM x|
  let g₂ : R4 → ℝ := fun x ↦ (Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β
  have hg₂_nn : ∀ x : R4, 0 ≤ g₂ x := fun x ↦ div_nonneg
    (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg x) β)
  have hrpow2 : ∀ (y r : ℝ), 0 ≤ y → |y ^ r| ^ (2 : ℝ) = y ^ (2 * r) := fun y r hy ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg hy _), ← Real.rpow_mul hy, mul_comm r 2]
  have hg₁_pow : ∀ x : R4, |g₁ x| ^ q' =
      |(toH2 v_k).toL2CLM x| ^ (γ * q') * |(toH2 wM).toL2CLM x| ^ q' := fun x ↦ by
    dsimp only [g₁]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)),
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
  obtain ⟨hcs2_int, hcs2⟩ := holder_mul_integrable_and_bound h2_conj
    ((continuous_abs.rpow_const fun _ ↦ Or.inr
      (by positivity : 0 ≤ γ * q')).comp_aestronglyMeasurable (aestronglyMeasurable_toL2 v_k))
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ q')).comp_aestronglyMeasurable
      (aestronglyMeasurable_toL2 wM))
    ((integrable_abs_rpow_of_one_le' hab (by nlinarith : 1 ≤ 2 * γ * q') v_k).congr
      (.of_forall fun x ↦ by dsimp only; rw [hrpow2 _ _ (abs_nonneg _), ← mul_assoc]))
    ((integrable_abs_rpow_of_one_le' hab (by linarith : 1 ≤ 2 * q') wM).congr
      (.of_forall fun x ↦ by dsimp only; rw [hrpow2 _ _ (abs_nonneg _)]))
  obtain ⟨hT2_mul, hT2_cs⟩ := holder_mul_integrable_and_bound hconj_q.symm
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ γ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_toL2 v_k)).mul
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 wM)))
    (aestronglyMeasurable_exp_div_norm_rpow α₀ β v_k)
    (hcs2_int.congr (.of_forall fun x ↦ (hg₁_pow x).symm))
    (hexp_bd.1.congr (.of_forall fun x ↦ by dsimp only [g₂]; rw [abs_of_nonneg (hg₂_nn x)]))
  refine ⟨hT2_mul, ?_⟩
  let I_diff : ℝ := ∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')
  have hI_nn : 0 ≤ I_diff := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heqA : ∫ x : R4, |(|(toH2 v_k).toL2CLM x| ^ (γ * q'))| ^ (2 : ℝ) ≤
      Cu * R ^ (2 * γ * q') := by
    simp_rw [hrpow2 _ _ (abs_nonneg _), ← mul_assoc]
    exact (hv_rpow_bd v_k).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv_k (by positivity)) hCu.le)
  have heqB : ∫ x : R4, |(|(toH2 wM).toL2CLM x| ^ q')| ^ (2 : ℝ) = I_diff :=
    integral_congr_ae ((toH2_sub_ae hab v_k u₀).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hrpow2 _ _ (abs_nonneg _), hx])
  have heqL : ∫ x : R4, |g₁ x| ^ q' =
      ∫ x : R4, |(|(toH2 v_k).toL2CLM x| ^ (γ * q') * |(toH2 wM).toL2CLM x| ^ q')| :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only
      rw [hg₁_pow x, abs_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))])
  have hcs2_abs :
      ∫ x : R4, |g₁ x| ^ q' ≤ (Cu * R ^ (2 * γ * q')) ^ (1 / 2 : ℝ) * I_diff ^ (1 / 2 : ℝ) := by
    rw [heqL, ← heqB]
    exact hcs2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) heqA (by norm_num))
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (1 / 2)))
  have hT2_left : (∫ x : R4, |g₁ x| ^ q') ^ (1 / q') ≤
      (Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * I_diff ^ (1 / (2 * q')) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hcs2_abs
      (by positivity : 0 ≤ 1 / q')).trans_eq (by
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hI_nn _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hI_nn,
          show (1 / 2 : ℝ) * (1 / q') = 1 / (2 * q') by ring])
  have hT2_right : (∫ x : R4, |g₂ x| ^ q) ^ (1 / q) ≤ C_exp ^ (1 / q) := by
    have heq2 : ∫ x : R4, |g₂ x| ^ q = ∫ x : R4, (g₂ x) ^ q :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_of_nonneg (hg₂_nn x)])
    rw [heq2]
    exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hg₂_nn x) q)
      hexp_bd.2 (by positivity : 0 ≤ 1 / q)
  have heq_mul : ∫ x : R4, |g₁ x * g₂ x| = ∫ x : R4, g₁ x * g₂ x := integral_congr_ae
    (.of_forall fun x ↦ abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) (hg₂_nn x)))
  rw [← heq_mul]
  exact (hT2_cs.trans (mul_le_mul hT2_left hT2_right (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity [hI_nn]))).trans_eq (by ring)

private lemma thm_1_6_mul_sub_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β b₁ b₂ γ s s' q q' R Cs Cu C_exp : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ)
    (hbd : ∀ x s, |f x s| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1))
    (hconj_s : s.HolderConjugate s') (hconj_q : q.HolderConjugate q')
    (hR : 0 ≤ R) (hCs : 0 < Cs) (hCu : 0 < Cu) (hs_bd : ∀ w : EnergySpace a b,
      Integrable (fun x : R4 ↦ (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s) volume ∧
      ∫ x : R4, (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s ≤ Cs * ‖w‖ ^ s)
    (hv_rpow_bd : ∀ w : EnergySpace a b,
      ∫ x : R4, |(toH2 w).toL2CLM x| ^ (2 * γ * q') ≤ Cu * ‖w‖ ^ (2 * γ * q'))
    (v_k u₀ : EnergySpace a b) (hv_k : ‖v_k‖ ≤ R) (hexp_bd : Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C_exp) :
    |∫ x : R4, f x ((toH2 v_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (v_k - u₀)).toL2CLM x| ≤
      b₁ * (Cs * R ^ s) ^ (1 / s) *
        (∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') +
      b₂ * ((Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)) *
        (∫ x : R4, |(toH2 v_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q')) := by
  obtain ⟨hT1_int, hT1_bd⟩ := thm_1_6_linear_term_bound hab hconj_s hCs hs_bd v_k u₀ hv_k
  obtain ⟨hT2_int, hT2_bd⟩ := thm_1_6_exp_term_bound hab h1.alpha_pos hγ hconj_q hR hCu
    hv_rpow_bd v_k u₀ hv_k hexp_bd
  have hpt : ∀ x : R4, |f x ((toH2 v_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (v_k - u₀)).toL2CLM x| ≤
      b₁ * ((|(toH2 v_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (v_k - u₀)).toL2CLM x|) +
        b₂ * (|(toH2 v_k).toL2CLM x| ^ γ * |(toH2 (v_k - u₀)).toL2CLM x| *
          ((Real.exp (α₀ * ((toH2 v_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) := fun x ↦ by
    have hxβ : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg x) β
    rw [abs_mul, abs_div, abs_of_nonneg hxβ]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbd x _) hxβ)
      (abs_nonneg _)).trans_eq (by ring)
  have hmono := integral_mono (integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 v_k
    (v_k - u₀)).abs ((hT1_int.const_mul b₁).add (hT2_int.const_mul b₂)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hT1_int.const_mul b₁) (hT2_int.const_mul b₂),
    integral_const_mul, integral_const_mul] at hmono
  linarith [abs_integral_le_integral_abs (μ := (volume : Measure R4)) (f := fun x : R4 ↦
    f x ((toH2 v_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (v_k - u₀)).toL2CLM x),
    mul_le_mul_of_nonneg_left hT1_bd hb₁.le, mul_le_mul_of_nonneg_left hT2_bd hb₂.le]

private lemma thm_1_6_mountain_pass_ne_ekeland {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4) {ε : ℝ}
    {h : StrongDual ℝ (EnergySpace a b)}
    {u₀ : EnergySpace a b} (hu₀_ne : u₀ ≠ 0)
    {c_M : ℝ} (hdiff_lt : c_M - energyFunctional a b f β ε h u₀ < 16 * π ^ 2 / α₀ * (1 - β / 4))
    (hdiff_pos : 0 < c_M - energyFunctional a b f β ε h u₀)
    {v_seq : ℕ → EnergySpace a b}
    (hps_v : TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β ε h) c_M v_seq)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hv_bdd_rng : Bornology.IsBounded (range v_seq))
    (hweak_v : ∀ v : EnergySpace a b,
      Tendsto (fun k ↦ ⟪v_seq (σ k), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ))
    (hLq_v : ∀ {q : ℝ}, 1 ≤ q → Tendsto (fun k ↦ ∫ x : R4,
      |(toH2 (v_seq (σ k))).toL2CLM x - (toH2 u₀).toL2CLM x| ^ q) atTop (𝓝 0))
    (hpot_lim_v : Tendsto (fun k ↦ nonlinPotentialTerm a b f β (v_seq (σ k)))
      atTop (𝓝 (nonlinPotentialTerm a b f β u₀)))
    (hh_lim_v : Tendsto (fun k ↦ h (v_seq (σ k))) atTop (𝓝 (h u₀))) : False := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  let J := energyFunctional a b f β ε h
  let c₀ : ℝ := J u₀
  have hα₀ : 0 < α₀ := h1.alpha_pos
  have hJ_cont : Continuous J := (contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h).continuous
  let L_half : ℝ := 16 * π ^ 2 / α₀ * (1 - β / 4)
  let v : ℕ → EnergySpace a b := fun k ↦ v_seq (σ k)
  have hnorm_sq_lim : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2 + 2 * (c_M - c₀))) := by
    have heq_norm : ∀ k : ℕ, ‖v k‖ ^ 2 =
        2 * (J (v k) + nonlinPotentialTerm a b f β (v k) + ε * h (v k)) := fun k ↦ by
      dsimp only [J]; rw [energyFunctional_def]; ring
    have heq_lim : ‖u₀‖ ^ 2 + 2 * (c_M - c₀) =
        2 * (c_M + nonlinPotentialTerm a b f β u₀ + ε * h u₀) := by
      have hc₀_def : c₀ = (1 / 2 : ℝ) * ‖u₀‖ ^ 2 - nonlinPotentialTerm a b f β u₀ - ε * h u₀ := by
        dsimp only [c₀, J]; rw [energyFunctional_def]
      rw [hc₀_def]; ring
    simp_rw [heq_norm, heq_lim]
    exact (((hps_v.tendsto_apply.comp hσ.tendsto_atTop).add hpot_lim_v).add
      (hh_lim_v.const_mul ε)).const_mul 2
  let L_v : ℝ := ‖u₀‖ ^ 2 + 2 * (c_M - c₀)
  have hu₀_sq_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu₀_ne)
  have hLv_pos : 0 < L_v := by dsimp only [L_v]; linarith
  have hnorm_sq_lim' : Tendsto (fun k ↦ ‖v k‖ ^ 2) atTop (𝓝 L_v) := hnorm_sq_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (hnorm_sq_lim'.eventually (lt_mem_nhds (half_lt_self hLv_pos)))
  let v' : ℕ → EnergySpace a b := fun k ↦ v (k + K₀)
  have hv'_pos : ∀ k : ℕ, 0 < ‖v' k‖ := fun k ↦ by
    have h1' : L_v / 2 ≤ ‖v' k‖ ^ 2 := (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).le
    have hsq_pos : 0 < ‖v' k‖ ^ 2 := (half_pos hLv_pos).trans_le h1'
    exact pos_of_mul_pos_right (by simpa only [sq] using hsq_pos) (norm_nonneg _)
  have hv'_norm_lim : Tendsto (fun k ↦ ‖v' k‖) atTop (𝓝 (Real.sqrt L_v)) := by
    have hsq_shift := hnorm_sq_lim'.comp (tendsto_add_atTop_nat K₀)
    exact ((Real.continuous_sqrt.tendsto L_v).comp hsq_shift).congr fun k ↦
      Real.sqrt_sq (norm_nonneg _)
  let w : ℕ → EnergySpace a b := fun k ↦ ‖v' k‖⁻¹ • v' k
  let w₀ : EnergySpace a b := (Real.sqrt L_v)⁻¹ • u₀
  have hw_norm : ∀ k : ℕ, ‖w k‖ = 1 := fun k ↦ by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hv'_pos k).le),
      inv_mul_cancel₀ (hv'_pos k).ne']
  have hw_weak : ∀ z : EnergySpace a b,
      Tendsto (fun k ↦ ⟪w k, z⟫_ℝ) atTop (𝓝 ⟪w₀, z⟫_ℝ) := fun z ↦ by
    have hinv : Tendsto (fun k ↦ ‖v' k‖⁻¹) atTop (𝓝 (Real.sqrt L_v)⁻¹) :=
      hv'_norm_lim.inv₀ (Real.sqrt_pos.2 hLv_pos).ne'
    have hin : Tendsto (fun k ↦ ⟪v' k, z⟫_ℝ) atTop (𝓝 ⟪u₀, z⟫_ℝ) :=
      (hweak_v z).comp (tendsto_add_atTop_nat K₀)
    simpa only [w, w₀, real_inner_smul_left] using hinv.mul hin
  have hw₀_diff : 1 - ‖w₀‖ ^ 2 = 2 * (c_M - c₀) / L_v := by
    dsimp only [w₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hLv_pos.le]
    have heq1 : ‖u₀‖ ^ 2 = L_v - 2 * (c_M - c₀) := by dsimp only [L_v]; ring
    field_simp [hLv_pos.ne']
    linarith
  have hw₀_diff_pos : 0 < 1 - ‖w₀‖ ^ 2 := by rw [hw₀_diff]; positivity
  let g_crit : ℝ → ℝ :=
    fun r ↦ (r * α₀ * L_v * (1 - ‖w₀‖ ^ 2)) / (32 * π ^ 2 * (1 - β * r / 4))
  have hg_one_lt : g_crit 1 < 1 := by
    have hnum_eq : 1 * α₀ * L_v * (1 - ‖w₀‖ ^ 2) = 2 * α₀ * (c_M - c₀) := by
      rw [hw₀_diff]; field_simp [hLv_pos.ne']
    have hden_pos : 0 < 32 * π ^ 2 * (1 - β * 1 / 4) := by
      have : 0 < 1 - β * 1 / 4 := by linarith
      positivity
    dsimp only [g_crit]
    rw [hnum_eq, div_lt_one hden_pos]
    have h2' : 2 * α₀ * (c_M - c₀) < 2 * α₀ * L_half :=
      mul_lt_mul_of_pos_left hdiff_lt (by positivity)
    have h3' : 2 * α₀ * L_half = 32 * π ^ 2 * (1 - β * 1 / 4) := by
      dsimp only [L_half]; field_simp; ring
    linarith
  have hg_cont : ContinuousAt g_crit 1 := by
    have hden0 : 32 * π ^ 2 * (1 - β * 1 / 4) ≠ 0 := by
      have : 0 < 1 - β * 1 / 4 := by linarith
      positivity
    have hnum_cont : Continuous (fun r : ℝ ↦ r * α₀ * L_v * (1 - ‖w₀‖ ^ 2)) :=
      ((continuous_id.mul continuous_const).mul continuous_const).mul continuous_const
    have hden_cont : Continuous (fun r : ℝ ↦ 32 * π ^ 2 * (1 - β * r / 4)) :=
      continuous_const.mul
        (continuous_const.sub ((continuous_const.mul continuous_id).div_const 4))
    exact hnum_cont.continuousAt.div hden_cont.continuousAt hden0
  have hβ_cont : ContinuousAt (fun r : ℝ ↦ β * r) 1 :=
    (continuous_const.mul continuous_id).continuousAt
  obtain ⟨η, hη_pos, hη_bd⟩ := Metric.eventually_nhds_iff.1
    ((hg_cont.eventually (gt_mem_nhds hg_one_lt)).and
      (hβ_cont.eventually (gt_mem_nhds (by simpa using hβ4))))
  let q : ℝ := 1 + η / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hq_dist : dist q 1 < η := by
    rw [Real.dist_eq, show q - 1 = η / 2 by dsimp only [q]; ring, abs_of_pos (half_pos hη_pos)]
    exact half_lt_self hη_pos
  obtain ⟨hgq_lt, hβq⟩ := hη_bd hq_dist
  have hdenq_pos : 0 < 32 * π ^ 2 * (1 - β * q / 4) := by
    have : 0 < 1 - β * q / 4 := by linarith
    positivity
  let m_q : ℝ := (q * α₀ * L_v) / (32 * π ^ 2 * (1 - β * q / 4))
  have hm_q_pos : 0 < m_q := by positivity
  have hm_q_lt : m_q < (1 - ‖w₀‖ ^ 2)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hw₀_diff_pos]
    simpa only [g_crit, m_q, div_mul_eq_mul_div] using hgq_lt
  let p : ℝ := (m_q + (1 - ‖w₀‖ ^ 2)⁻¹) / 2
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hm_q_lt_p : m_q < p := by dsimp only [p]; linarith
  have hp_lt_inv : p < (1 - ‖w₀‖ ^ 2)⁻¹ := by dsimp only [p]; linarith
  have hp_lt : p * (1 - ‖w₀‖ ^ 2) < 1 :=
    (lt_div_iff₀ hw₀_diff_pos).1 (by rwa [← inv_eq_one_div])
  have hcrit_Lv : q * α₀ * L_v < 32 * π ^ 2 * (1 - β * q / 4) * p := by
    have hmul := mul_lt_mul_of_pos_left hm_q_lt_p hdenq_pos
    have hid : 32 * π ^ 2 * (1 - β * q / 4) * m_q = q * α₀ * L_v := by
      dsimp only [m_q]; field_simp [hdenq_pos.ne']
    linarith
  have hqα_lim : Tendsto (fun k ↦ q * α₀ * ‖v' k‖ ^ 2) atTop (𝓝 (q * α₀ * L_v)) :=
    (hnorm_sq_lim'.comp (tendsto_add_atTop_nat K₀)).const_mul (q * α₀)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hqα_lim.eventually (gt_mem_nhds hcrit_Lv))
  obtain ⟨C_exp, _, h310⟩ := lemma_3_10 hab (mul_nonneg hβ0 (zero_lt_one.trans hq1).le)
    hβq w w₀ hw_norm hw_weak hp_pos hp_lt
  let v'' : ℕ → EnergySpace a b := fun k ↦ v' (k + K₁)
  have hv''_norm_pos : ∀ k : ℕ, 0 < ‖v'' k‖ := fun k ↦ hv'_pos (k + K₁)
  have hexp_bd_k : ∀ k : ℕ, Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤
        C_exp := fun k ↦ by
    have h1' := h310 (k + K₁)
    have hq_exp_le : q * α₀ * ‖v'' k‖ ^ 2 ≤ 32 * π ^ 2 * (1 - β * q / 4) * p :=
      (hK₁ (k + K₁) (Nat.le_add_left K₁ k)).le
    have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : R4) := compl_mem_ae_iff.2 (measure_singleton (0 : R4))
    have hw_ae : ((toH2 (v'' k)).toL2CLM : R4 → ℝ) =ᵐ[volume]
        fun x ↦ ‖v'' k‖ * (toH2 (w (k + K₁))).toL2CLM x := by
      have heq : v'' k = ‖v'' k‖ • w (k + K₁) := by
        dsimp only [v'', w]
        rw [smul_smul, mul_inv_cancel₀ (hv''_norm_pos k).ne', one_smul]
      conv_lhs => rw [heq]
      exact toH2_smul_ae hab ‖v'' k‖ (w (k + K₁))
    have hpt : (fun x : R4 ↦
          ((Real.exp (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) ≤ᵐ[volume]
        fun x : R4 ↦
          (Real.exp (32 * π ^ 2 * (1 - (β * q) / 4) * p *
            ((toH2 (w (k + K₁))).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ (β * q) := by
      filter_upwards [hw_ae, hne0] with x hwx hx0
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [Real.div_rpow (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.rpow_nonneg hx_pos.le β), ← Real.rpow_mul hx_pos.le]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
      have hlem := lemma_2_1_exp hq1.le (Real.sqrt α₀ * (toH2 (v'' k)).toL2CLM x)
      have hsq1 : (Real.sqrt α₀ * (toH2 (v'' k)).toL2CLM x) ^ 2 =
          α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα₀.le]
      rw [hsq1] at hlem
      have harg : q * (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) ≤
          32 * π ^ 2 * (1 - β * q / 4) * p * ((toH2 (w (k + K₁))).toL2CLM x) ^ 2 := by
        rw [hwx, mul_pow]
        calc q * (α₀ * (‖v'' k‖ ^ 2 * ((toH2 (w (k + K₁))).toL2CLM x) ^ 2))
            = (q * α₀ * ‖v'' k‖ ^ 2) * ((toH2 (w (k + K₁))).toL2CLM x) ^ 2 := by ring
          _ ≤ (32 * π ^ 2 * (1 - β * q / 4) * p) * ((toH2 (w (k + K₁))).toL2CLM x) ^ 2 :=
              mul_le_mul_of_nonneg_right hq_exp_le (sq_nonneg _)
      exact hlem.trans (sub_le_sub_right (Real.exp_le_exp.2 harg) 1)
    have hmeas : AEStronglyMeasurable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
        (aestronglyMeasurable_exp_div_norm_rpow α₀ β (v'' k))
    have hint : Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 (v'' k)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume := by
      refine h1'.1.mono' hmeas ?_
      filter_upwards [hpt] with x hdx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
          (Real.rpow_nonneg (norm_nonneg x) β)) q)]
      exact hdx
    exact ⟨hint, (integral_mono_ae hint h1'.1 hpt).trans h1'.2⟩
  obtain ⟨R_v_pre, hRv_bd⟩ := isBounded_iff_forall_norm_le.1 hv_bdd_rng
  let R_v : ℝ := max R_v_pre 0
  have hv''_bd : ∀ k : ℕ, ‖v'' k‖ ≤ R_v := fun k ↦
    (hRv_bd _ ⟨σ (k + K₁ + K₀), rfl⟩).trans (le_max_left _ _)
  obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
  let s : ℝ := subcritExp β
  have hs1 : 1 < s := subcritExp_one_lt hβ4
  let s' : ℝ := s / (s - 1)
  have hconj_s : s.HolderConjugate s' := holderConjugate_of_one_lt hs1
  obtain ⟨Cs, hCs, hs_bd⟩ :=
    exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hs1.le (mul_subcritExp_lt_four hβ0 hβ4)
  let q' : ℝ := q / (q - 1)
  have hconj_q : q.HolderConjugate q' := holderConjugate_of_one_lt hq1
  have hq'1 : 1 < q' := hconj_q.symm.lt
  obtain ⟨Cu, hCu, hv_rpow_bd⟩ :=
    exists_energySpace_integral_abs_rpow_le_of_one_le hab (by nlinarith : 1 ≤ 2 * γ * q')
  let Bs : ℝ := (Cs * R_v ^ s) ^ (1 / s)
  let Bu : ℝ := (Cu * R_v ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)
  have hLq_v'' : ∀ {r : ℝ}, 1 ≤ r → Tendsto (fun k ↦
      ∫ x : R4, |((toH2 (v'' k)).toL2CLM x - (toH2 u₀).toL2CLM x)| ^ r) atTop (𝓝 0) :=
    fun {_} hr ↦ (hLq_v hr).comp ((tendsto_add_atTop_nat K₀).comp (tendsto_add_atTop_nat K₁))
  have hlim_int : Tendsto (fun k ↦ ∫ x : R4,
      f x ((toH2 (v'' k)).toL2CLM x) / ‖x‖ ^ β * (toH2 (v'' k - u₀)).toL2CLM x)
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦
        b₁ * Bs * (∫ x : R4, |(toH2 (v'' k)).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') +
        b₂ * Bu * (∫ x : R4, |(toH2 (v'' k)).toL2CLM x -
          (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q'))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_rpow_zero (by positivity : 0 < 1 / s') (hLq_v'' hconj_s.symm.lt.le)).const_mul
          (b₁ * Bs)).add ((tendsto_rpow_zero (by positivity : 0 < 1 / (2 * q'))
          (hLq_v'' (by linarith))).const_mul (b₂ * Bu))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hrhs (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs]
    exact thm_1_6_mul_sub_bound hab hf_cont h1 hβ0 hβ4 hb₁ hb₂ hγ hbd hconj_s hconj_q
      (le_max_right _ _) hCs hCu hs_bd hv_rpow_bd (v'' k) u₀ (hv''_bd k) (hexp_bd_k k)
  have hfd_diff : Tendsto (fun k ↦ fderiv ℝ J (v'' k) (v'' k - u₀)) atTop (𝓝 0) := by
    have hfd_norm : Tendsto (fun k ↦ ‖fderiv ℝ J (v'' k)‖) atTop (𝓝 0) :=
      (hps_v.tendsto_norm_fderiv.comp hσ.tendsto_atTop).comp
        ((tendsto_add_atTop_nat K₀).comp (tendsto_add_atTop_nat K₁))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [zero_mul] using hfd_norm.mul_const (R_v + ‖u₀‖))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [sub_zero]
    exact ((fderiv ℝ J (v'' k)).le_opNorm (v'' k - u₀)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hv''_bd k) le_rfl))
        (norm_nonneg _))
  have hh_diff : Tendsto (fun k ↦ ε * h (v'' k - u₀)) atTop (𝓝 0) := by
    have hh_lim' : Tendsto (fun k ↦ h (v'' k)) atTop (𝓝 (h u₀)) :=
      hh_lim_v.comp ((tendsto_add_atTop_nat K₀).comp (tendsto_add_atTop_nat K₁))
    simpa only [map_sub, sub_self, mul_zero] using
      (hh_lim'.sub (tendsto_const_nhds (x := h u₀))).const_mul ε
  have hweak_v'' : ∀ z : EnergySpace a b, Tendsto (fun k ↦ ⟪v'' k, z⟫_ℝ) atTop (𝓝 ⟪u₀, z⟫_ℝ) :=
    fun z ↦ (hweak_v z).comp ((tendsto_add_atTop_nat K₀).comp (tendsto_add_atTop_nat K₁))
  have hinn_diff : Tendsto (fun k ↦ ⟪u₀, v'' k - u₀⟫_ℝ) atTop (𝓝 0) :=
    (by simpa only [sub_self] using (hweak_v'' u₀).sub (tendsto_const_nhds (x := ⟪u₀, u₀⟫_ℝ)) :
      Tendsto (fun k ↦ ⟪v'' k, u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ) atTop (𝓝 0)).congr fun k ↦ by
      rw [inner_sub_right]; congr 1; exact real_inner_comm _ _
  have hnorm_sq : Tendsto (fun k ↦ ‖v'' k - u₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [show ∀ k, ‖v'' k - u₀‖ ^ 2 =
        fderiv ℝ J (v'' k) (v'' k - u₀) +
        (∫ x : R4, f x ((toH2 (v'' k)).toL2CLM x) / ‖x‖ ^ β * (toH2 (v'' k - u₀)).toL2CLM x) +
        ε * h (v'' k - u₀) - ⟪u₀, v'' k - u₀⟫_ℝ from fun k ↦ by
      dsimp only [J]
      rw [fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4, ← real_inner_self_eq_norm_sq,
        inner_sub_left]; ring]
    simpa only [add_zero, sub_zero] using ((hfd_diff.add hlim_int).add hh_diff).sub hinn_diff
  have hv''_lim : Tendsto v'' atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  have hJ_c0 : Tendsto (fun k ↦ J (v'' k)) atTop (𝓝 c₀) := (hJ_cont.tendsto u₀).comp hv''_lim
  have hJ_cM : Tendsto (fun k ↦ J (v'' k)) atTop (𝓝 c_M) :=
    (hps_v.tendsto_apply.comp hσ.tendsto_atTop).comp
      ((tendsto_add_atTop_nat K₀).comp (tendsto_add_atTop_nat K₁))
  have hc_eq : c₀ = c_M := tendsto_nhds_unique hJ_c0 hJ_cM
  linarith

/-- **Theorem 1.6** (`dim4-2.tex`, lines 328–334, proof lines 1228–1319): under `(A_1)`, `(A_2)`,
`(H_1)`–`(H_5)` with `0 ≤ β < 4`, and `h ≠ 0`, there exists `ε₃ > 0` such that for all
`0 < ε < ε₃`, eq. (1.14) admits at least two distinct nontrivial weak solutions `u_M ≠ u₀`
(with `J_ε(u₀) < 0`). -/
theorem theorem_1_6 {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (h1 : HypH1 f α₀) (h2 : HypH2 f) (h3 : HypH3 f) (h4 : HypH4 a b f β) (h5 : HypH5 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) {h : StrongDual ℝ (EnergySpace a b)} (hh : h ≠ 0) :
    ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₃ →
      ∃ u_M u₀ : EnergySpace a b, u_M ≠ 0 ∧ u₀ ≠ 0 ∧ u_M ≠ u₀ ∧
        IsWeakSolution a b f β ε h u_M ∧ IsWeakSolution a b f β ε h u₀ ∧
        energyFunctional a b f β ε h u₀ < 0 := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  obtain ⟨R_bdd, C_pot, hR_bdd, hC_pot, _, hpot_bdd⟩ :=
    exists_nonlinPotentialTerm_le_sq_on_closedBall hab hf_cont h1 hβ0 hβ4
  obtain ⟨ε₁, hε₁, r_eps, ϑ_eps, hr_lim, h32⟩ := lemma_3_2_eps hab hf_cont h1 h4 hβ0 hβ4 h
  obtain ⟨n, hn2, ε₀, hε₀, M, hM_lt, hray_le⟩ :=
    energyFunctional_max_ray_lt_of_hypH5 hab hf_cont h1 h2 h5 hβ0 hβ4 h
  let φₙ : EnergySpace a b := adamsNormalizedTestFunc hab n
  have hφ_norm : ‖φₙ‖ = 1 := norm_adamsNormalizedTestFunc hab hn2
  have hφ_ne : φₙ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφ_norm
    norm_num at hφ_norm
  have hα₀ : 0 < α₀ := h1.alpha_pos
  let L_half : ℝ := 16 * π ^ 2 / α₀ * (1 - β / 4)
  let L_full : ℝ := 32 * π ^ 2 / α₀ * (1 - β / 4)
  have hL_full_pos : 0 < L_full :=
    mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hα₀) (by linarith)
  let δ_gap : ℝ := (L_half - M) / 2
  have hδ_gap_pos : 0 < δ_gap := half_pos (sub_pos.2 hM_lt)
  let r_lim_bd : ℝ :=
    min R_bdd (min (Real.sqrt L_full / 2) (min 1 (δ_gap / (2 * (C_pot + ‖h‖ + 1)))))
  have hr_lim_bd_pos : 0 < r_lim_bd := by positivity
  obtain ⟨δ_eps, hδ_eps_pos, hδ_eps_lim⟩ :=
    Metric.tendsto_nhds_nhds.1 hr_lim r_lim_bd hr_lim_bd_pos
  let ε₃ : ℝ := min ε₁ (min ε₀ (min 1 δ_eps))
  refine ⟨ε₃, lt_min hε₁ (lt_min hε₀ (lt_min zero_lt_one hδ_eps_pos)), fun ε hε0 hε3 ↦ ?_⟩
  have hε1 : ε < ε₁ := hε3.trans_le (min_le_left _ _)
  have hε0_le : ε ≤ ε₀ := (hε3.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε_lt1 : ε < 1 := hε3.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hε_lt_δ : ε < δ_eps := hε3.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  obtain ⟨hr_pos, hϑ_pos, hsphere, hbdd⟩ := h32 ε hε0 hε1
  have hr_lt_bd : r_eps ε < r_lim_bd := by
    have hε_dist : dist ε 0 < δ_eps := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]; exact hε_lt_δ
    have hr_dist := hδ_eps_lim hε_dist
    rwa [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hr_le_R : r_eps ε ≤ R_bdd := hr_lt_bd.le.trans (min_le_left _ _)
  have hr_sq_lt : (r_eps ε) ^ 2 < L_full := by
    have hr_le_half : r_eps ε ≤ Real.sqrt L_full / 2 :=
      hr_lt_bd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlt_sqrt : r_eps ε < Real.sqrt L_full := hr_le_half.trans_lt (half_lt_self (by positivity))
    have := pow_lt_pow_left₀ hlt_sqrt hr_pos.le (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt hL_full_pos.le] at this
  obtain ⟨u₀, hu₀_ne, hu₀_sol, hc₀_eq, hc₀_neg⟩ := exists_ekeland_neg_energy_solution hab
    hf_cont h1 hβ0 hβ4 hε0 hh hr_pos hϑ_pos hr_sq_lt hsphere hbdd
  let c₀ : ℝ := energyFunctional a b f β ε h u₀
  have hneg_c₀_lt : -c₀ < δ_gap := by
    have hlow := (bddBelow_energyFunctional_closedBall hC_pot.le hpot_bdd ε h hr_pos.le hr_le_R).2
    have hc₀_ge : -C_pot * (r_eps ε) ^ 2 - |ε| * ‖h‖ * (r_eps ε) ≤ c₀ := by
      change _ ≤ energyFunctional a b f β ε h u₀
      rw [hc₀_eq]
      refine le_csInf ⟨energyFunctional a b f β ε h 0, 0, Metric.mem_closedBall_self hr_pos.le,
        rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact hlow w hw
    have hr_le1 : r_eps ε ≤ 1 :=
      hr_lt_bd.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_le_gap : r_eps ε ≤ δ_gap / (2 * (C_pot + ‖h‖ + 1)) :=
      hr_lt_bd.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hr_sq_le : (r_eps ε) ^ 2 ≤ r_eps ε := by nlinarith [hr_pos, hr_le1]
    have hbd_sum : C_pot * (r_eps ε) ^ 2 + |ε| * ‖h‖ * (r_eps ε) ≤ δ_gap / 2 := by
      have h1' : C_pot * (r_eps ε) ^ 2 ≤ C_pot * (r_eps ε) :=
        mul_le_mul_of_nonneg_left hr_sq_le hC_pot.le
      have h2' : |ε| * ‖h‖ * (r_eps ε) ≤ ‖h‖ * (r_eps ε) := by
        rw [abs_of_pos hε0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg h) hε_lt1.le)
          hr_pos.le
      calc C_pot * (r_eps ε) ^ 2 + |ε| * ‖h‖ * (r_eps ε)
          ≤ (C_pot + ‖h‖ + 1) * (r_eps ε) := by linarith [hr_pos]
        _ ≤ (C_pot + ‖h‖ + 1) * (δ_gap / (2 * (C_pot + ‖h‖ + 1))) :=
            mul_le_mul_of_nonneg_left hr_le_gap (by positivity)
        _ = δ_gap / 2 := by field_simp
    linarith [half_lt_self hδ_gap_pos]
  let J := energyFunctional a b f β ε h
  have hlim_ray := lemma_3_1_of_ne_zero hab hf_cont h1 h2 hβ0 hβ4 ε h hφ_ne
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hlim_ray (Iic_mem_atBot (-1)))
  let T : ℝ := max T₁ (r_eps ε + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let e : EnergySpace a b := T • φₙ
  have he_norm : r_eps ε < ‖e‖ := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg hT_pos.le, hφ_norm, mul_one]
    linarith [le_max_right T₁ (r_eps ε + 1)]
  have he_val : J e ≤ 0 := (hT₁ T (le_max_left _ _)).trans (by norm_num)
  have hJ0 : J 0 ≤ 0 := (energyFunctional_zero_apply hab f β ε h).le
  have hmp : TauCeti.HasMountainPassGeometry J e (r_eps ε) (ϑ_eps ε) :=
    ⟨hr_pos, hϑ_pos, he_norm, hJ0, he_val, hsphere⟩
  have hJ_c1 : ContDiff ℝ 1 J := contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h
  have hJ_cont : Continuous J := hJ_c1.continuous
  let c_M : ℝ := TauCeti.originMountainPassLevel J e
  have hc_M_pos : 0 < c_M := hmp.mountainPassLevel_pos hJ_cont
  have hc_M_le : c_M ≤ M := by
    have hpath_le : TauCeti.pathSupremum J (TauCeti.straightLinePath e) ≤ M := by
      refine (TauCeti.pathSupremum_le_iff hJ_cont).2 fun t ↦ ?_
      rw [TauCeti.straightLinePath_apply]
      simpa only [e, smul_smul] using
        hray_le ε hε0.le hε0_le ((t : ℝ) * T) (mul_nonneg t.2.1 hT_pos.le)
    exact (TauCeti.mountainPassLevel_le_pathSupremum hJ_cont
      (TauCeti.straightLinePath_mem_mountainPassPaths e)).trans hpath_le
  have hdiff_pos : 0 < c_M - c₀ := by change 0 < c_M - energyFunctional a b f β ε h u₀; linarith
  have hdiff_lt : c_M - c₀ < L_half := by
    have : M + δ_gap < L_half := by dsimp only [δ_gap, L_half]; linarith
    linarith
  obtain ⟨v_seq, hps_v⟩ := hmp.exists_isPalaisSmaleSeqAt hJ_c1
  obtain ⟨σ, u_M, hσ, hv_bdd_rng, hweak_v, hLq_v, _, _, hpot_lim_v, hh_lim_v, hu_M_sol⟩ :=
    lemma_3_7 hab hf_cont h1 h2 h3 hβ0 hβ4 ε h c_M v_seq hps_v
  have hu_M_ne : u_M ≠ 0 := weak_solution_nonzero_of_eps_h hab h1 hε0.ne' hh hu_M_sol
  refine ⟨u_M, u₀, hu_M_ne, hu₀_ne, ?_, hu_M_sol, hu₀_sol, hc₀_neg⟩
  intro h_eq
  rw [h_eq] at hweak_v hLq_v hpot_lim_v hh_lim_v
  exact thm_1_6_mountain_pass_ne_ekeland hab hf_cont h1 hβ0 hβ4 hu₀_ne
    hdiff_lt hdiff_pos hps_v hσ hv_bdd_rng hweak_v hLq_v hpot_lim_v hh_lim_v

/-- **Joint non-vacuity witness** for `Theorem 1.3`–`Theorem 1.6`: all hypotheses
`(A_1)`–`(A_2)`, `(H_1)`–`(H_5)`, `0 ≤ β < 4`, and `h ≠ 0` hold simultaneously on the concrete
weights `modelWeightA` (`a(x) = 1`) and `modelWeightB` (`b(x) = 1 + ‖x‖⁶`), the model
nonlinearity `f(x, s) = s (e^{s²} - 1)` (eq. (1.21), line 338), `β = 1`, and a nonzero
dual functional `h ∈ E^*`. -/
theorem joint_nonvacuity_model :
    ∃ h : StrongDual ℝ (EnergySpace modelWeightA modelWeightB),
      h ≠ 0 ∧
      (∃ (e : EnergySpace modelWeightA modelWeightB) (ρ ϑ : ℝ),
        TauCeti.HasMountainPassGeometry
          (unperturbedFunctional modelWeightA modelWeightB (modelNonlinearity (fun _ ↦ 1) 1) 1)
          e ρ ϑ ∧
        ∃ u : EnergySpace modelWeightA modelWeightB, u ≠ 0 ∧
          IsWeakSolution modelWeightA modelWeightB (modelNonlinearity (fun _ ↦ 1) 1) 1 0 0 u) ∧
      (∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₃ →
        ∃ u_M u₀ : EnergySpace modelWeightA modelWeightB, u_M ≠ 0 ∧ u₀ ≠ 0 ∧ u_M ≠ u₀ ∧
          IsWeakSolution modelWeightA modelWeightB (modelNonlinearity (fun _ ↦ 1) 1) 1 ε h u_M ∧
          IsWeakSolution modelWeightA modelWeightB (modelNonlinearity (fun _ ↦ 1) 1) 1 ε h u₀ ∧
          energyFunctional modelWeightA modelWeightB
            (modelNonlinearity (fun _ ↦ 1) 1) 1 ε h u₀ < 0) := by
  have hab : WeightAssumptions modelWeightA modelWeightB := weightAssumptions_modelWeight
  have : Nontrivial (EnergySpace modelWeightA modelWeightB) := EnergySpace.nontrivial hab
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EnergySpace modelWeightA modelWeightB)
  let h : StrongDual ℝ (EnergySpace modelWeightA modelWeightB) := innerSL ℝ v₀
  have hh : h ≠ 0 := by
    intro h0
    have hv : h v₀ = 0 := by rw [h0]; rfl
    change ⟪v₀, v₀⟫_ℝ = 0 at hv
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hv
    exact hv₀ hv
  have hf_cont : Continuous (Function.uncurry (modelNonlinearity (fun _ : R4 ↦ (1 : ℝ)) 1)) :=
    continuous_uncurry_modelNonlinearity continuous_const 1
  have h1 := hypH1_modelNonlinearity (ψ := fun _ : R4 ↦ (1 : ℝ)) zero_lt_one zero_lt_one
    zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have h2 := hypH2_modelNonlinearity (ψ := fun _ : R4 ↦ (1 : ℝ)) zero_lt_one zero_lt_one
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have h3 := hypH3_modelNonlinearity (ψ := fun _ : R4 ↦ (1 : ℝ)) zero_lt_one zero_lt_one
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have h4 := hypH4_modelNonlinearity (ψ := fun _ : R4 ↦ (1 : ℝ)) hab zero_le_one
    (by norm_num : (1 : ℝ) < 4) zero_lt_one zero_lt_one zero_lt_one (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have h5 := hypH5_modelNonlinearity (ψ := fun _ : R4 ↦ (1 : ℝ)) zero_lt_one zero_lt_one
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  obtain ⟨e, ρ, ϑ, hmp, u, hu_ne, hu_sol, _⟩ :=
    theorem_1_3 hab hf_cont h1 h2 h3 h4 h5 zero_le_one (by norm_num)
  obtain ⟨ε₁, hε₁, _⟩ := theorem_1_4 hab hf_cont h1 h2 h3 h4 zero_le_one (by norm_num) h
  obtain ⟨ε₂, hε₂, _⟩ := theorem_1_5 hab hf_cont h1 h2 h4 zero_le_one (by norm_num) hh
  obtain ⟨ε₃, hε₃, hsols⟩ := theorem_1_6 hab hf_cont h1 h2 h3 h4 h5 zero_le_one (by norm_num) hh
  exact ⟨h, hh, ⟨e, ρ, ϑ, hmp, u, hu_ne, hu_sol⟩, min ε₁ (min ε₂ ε₃),
    lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε0 hε ↦
      hsols ε hε0 (hε.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩

end Papers.arxiv_1105_1528

end
