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

public import PaperLib.Analysis.Variational.Ekeland
public import Papers.arxiv_1105_1528.FunctionalRegularity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Palais–Smale Sequences, Convergence Lemma 3.5, and Subcritical Compactness

Formalizes `Lemma 3.5` (with Carathéodory counterexample, `L¹`-membership remark, and sharp
repair), `Lemma 3.7`, `Lemma 3.8`, `Lemma 3.9`, and `Lemma 3.10` from Section 3 of Yunyan Yang,
*Adams type inequalities and related elliptic partial differential equations in dimension four*
(`arXiv:1105.1528v1`).

## Source correspondence
Corresponds to `dim4-2.tex` (`arXiv:1105.1528v1`, lines 849–883,
934–986, 1082–1148, and 1186–1222).

## Formalization notes
See `Papers/arxiv_1105_1528/README.md` (`## Formalization Notes`) for `Lemma 3.5` (eq. (3.23)).
-/

public section

noncomputable section

namespace Papers.arxiv_1105_1528

open EnergySpace Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

private theorem ae_of_restrict_top {p : R4 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure R4).restrict ((⊤ : Opens R4) : Set R4), p x) :
    ∀ᵐ x ∂volume, p x := by rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma toH2_add_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    ((toH2 (u + v)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ (toH2 u).toL2CLM x + (toH2 v).toL2CLM x := by
  rw [EnergySpace.toH2_add hab, map_add]; exact ae_of_restrict_top (Lp.coeFn_add _ _)

private lemma toH2_sub_ae {a b : R4 → ℝ} (hab : WeightAssumptions a b) (u v : EnergySpace a b) :
    ((toH2 (u - v)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ (toH2 u).toL2CLM x - (toH2 v).toL2CLM x := by
  rw [EnergySpace.toH2_sub hab, map_sub]; exact ae_of_restrict_top (Lp.coeFn_sub _ _)

private lemma tendsto_rpow_zero {g : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun k ↦ (g k) ^ r) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, Real.zero_rpow hr.ne'] using
    ((continuous_id.rpow_const fun _ ↦ Or.inr hr.le).tendsto 0).comp hg

private lemma exists_strictMono_diag {P : ℕ → ℕ → Prop} (hP : ∀ k m, ∃ n, m < n ∧ P k n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k (σ k) := by
  let next : ∀ k m : ℕ, {n : ℕ // m < n ∧ P k n} := fun k m ↦ ⟨_, (hP k m).choose_spec⟩
  let σ : ℕ → ℕ := Nat.rec (next 0 0).1 (fun k prev ↦ (next (k + 1) prev).1)
  refine ⟨σ, strictMono_nat_of_lt_succ fun k ↦ (next (k + 1) (σ k)).2.1, fun k ↦ ?_⟩
  cases k <;> [exact (next 0 0).2.2; exact (next _ _).2.2]

private theorem integrable_tsum_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d : ℕ → X → ℝ} (hd_int : ∀ k, Integrable (d k) μ) (hd_nn : ∀ k x, 0 ≤ d k x)
    (hd_sum : Summable (fun k ↦ ∫ x, d k x ∂μ)) :
    Integrable (fun x ↦ ∑' k, d k x) μ ∧ ∀ᵐ x ∂μ, Summable (fun k ↦ d k x) := by
  have he_k : ∀ k, ∫⁻ x, ‖d k x‖ₑ ∂μ = ENNReal.ofReal (∫ x, d k x ∂μ) := fun k ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hd_int k)]
    exact congrArg ENNReal.ofReal
      (integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (hd_nn k x)))
  have htop : ∫⁻ x, ∑' k, ‖d k x‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hd_int k).aestronglyMeasurable.eNorm]; simp_rw [he_k]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hd_nn k)) hd_sum]
    exact ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k ↦ d k x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦
      (hd_int k).aestronglyMeasurable.eNorm) htop.ne] with x hx
    exact (funext fun k ↦ Real.norm_of_nonneg (hd_nn k x) : (fun k ↦ ‖d k x‖) = _) ▸
      tsum_eNorm_ne_top_iff_summable_norm.1 hx.ne
  refine ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop (fun m : ℕ ↦
    Finset.aestronglyMeasurable_fun_sum (Finset.range m) fun k _ ↦
      (hd_int k).aestronglyMeasurable) (hae_sum.mono fun _ hx ↦ hx.hasSum.tendsto_sum_nat),
    lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) htop⟩, hae_sum⟩
  dsimp only; by_cases hx : Summable (fun k ↦ d k x)
  · rw [Real.eNorm_of_nonneg (tsum_nonneg (fun k ↦ hd_nn k x)),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hd_nn k x) hx]
    exact le_of_eq (tsum_congr fun k ↦ (Real.eNorm_of_nonneg (hd_nn k x)).symm)
  · rw [tsum_eq_zero_of_not_summable hx, eNorm_zero]; exact zero_le

/-! ### Lemma 3.5: Carathéodory counterexample, `L¹`-membership remark, and sharp repair -/

/-- Counterexample for `Lemma 3.5` (`dim4-2.tex`, lines 849–859; eq. (3.23)): the literal
statement assuming only measurability of `f` (even with `φ * u₀ ∈ L¹`) is false without
Carathéodory continuity in `s`. -/
theorem lemma_3_5_literal_false :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ), Measurable (Function.uncurry f) →
      (∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∀ x s, |s| ≤ η → |f x s| ≤ c * |s|) →
      ∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
      ∀ (u : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
        (∀ n, Measurable (u n)) → Measurable u₀ →
        (∀ᵐ x ∂volume, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) →
        Integrable (fun x ↦ φ x * u₀ x) volume → (∀ n, Integrable (fun x ↦ φ x * u n x) volume) →
        Tendsto (fun n ↦ ∫ x, |φ x * u n x - φ x * u₀ x|) atTop (𝓝 0) →
        Integrable (fun x ↦ φ x * f x (u₀ x)) volume → ∀ C : ℝ,
        (∀ n, Integrable (fun x ↦ φ x * |f x (u n x) * u n x|) volume) →
        (∀ n, ∫ x, φ x * |f x (u n x) * u n x| ≤ C) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun k ↦ ∫ x, |φ x * f x (u (σ k) x) - φ x * f x (u₀ x)|) atTop (𝓝 0) := by
  intro H; let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_lt : volume B < ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top
  have hB_pos : 0 < volume.real B := ENNReal.toReal_pos ((isOpen_ball.measure_pos volume
    ⟨0, mem_ball_self zero_lt_one⟩).trans_le (measure_mono ball_subset_closedBall)).ne' hB_lt.ne
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun _ s ↦ if s = 1 then 1 else 0
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := B.indicator (fun _ ↦ 1)
  let u : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n x ↦ B.indicator (fun _ ↦ 1 + 1 / ((n : ℝ) + 1)) x
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_meas : Measurable φ := measurable_const.indicator hB_meas
  have hφ_int : Integrable φ volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hB_lt.ne)).integrable_indicator hB_meas
  have hφu_L1 : Tendsto (fun n ↦ ∫ x, |φ x * u n x - φ x * φ x|) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ∫ x, |φ x * u n x - φ x * φ x| = (1 / ((n : ℝ) + 1)) * volume.real B :=
      fun n ↦ by
        rw [show (fun x ↦ |φ x * u n x - φ x * φ x|) = B.indicator (fun _ ↦ 1 / ((n : ℝ) + 1)) by
          ext x; dsimp only [φ, u]; by_cases hx : x ∈ B
          · simp only [hx, indicator_of_mem, one_mul, add_sub_cancel_left]
            exact abs_of_nonneg (div_nonneg zero_le_one (by positivity))
          · simp [hx], integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm]
    simp_rw [heq]; simpa only [zero_mul] using hdiv.mul_const (volume.real B)
  have h_un_ne : ∀ n x, u n x ≠ 1 := fun n x ↦ by
    dsimp only [u]; by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · rw [indicator_of_notMem hx]; norm_num
  have h_unif_eq : ∀ n, (fun x ↦ φ x * |f x (u n x) * u n x|) = fun _ ↦ (0 : ℝ) := fun n ↦ by
    ext x; dsimp only [f]; simp [h_un_ne n x]
  obtain ⟨σ, _, hlim⟩ := H f
    (Measurable.ite (measurable_snd (measurableSet_singleton 1)) measurable_const measurable_const)
    (fun _ _ ↦ ⟨1, zero_le_one, fun x s _ ↦ by
      dsimp only [f]; split_ifs with hs <;> [subst hs; simp [abs_nonneg]]; norm_num⟩)
    φ hφ_meas (indicator_nonneg fun _ _ ↦ zero_le_one) u φ
    (fun _ ↦ measurable_const.indicator hB_meas) hφ_meas (.of_forall fun x ↦ by
      dsimp only [u, φ]; by_cases hx : x ∈ B
      · simp only [hx, indicator_of_mem]; simpa only [add_zero] using tendsto_const_nhds.add hdiv
      · simp [hx])
    (hφ_int.congr (.of_forall fun x ↦ by dsimp only [φ]; by_cases hx : x ∈ B <;> simp [hx]))
    (fun n ↦ ((integrableOn_const (C := 1 + 1 / ((n : ℝ) + 1))
      (hs := hB_lt.ne)).integrable_indicator hB_meas).congr (.of_forall fun x ↦ by
        dsimp only [φ, u]; by_cases hx : x ∈ B <;> simp [hx])) hφu_L1
    (hφ_int.congr (.of_forall fun x ↦ by dsimp only [φ, f]; by_cases hx : x ∈ B <;> simp [hx]))
    1 (fun n ↦ (integrable_zero _ ℝ volume).congr
      (.of_forall fun x ↦ (congrFun (h_unif_eq n) x).symm))
    fun n ↦ by rw [h_unif_eq n, integral_zero]; exact zero_le_one
  have hconst : ∀ k, ∫ x, |φ x * f x (u (σ k) x) - φ x * f x (φ x)| = volume.real B := fun k ↦ by
    rw [show (fun x ↦ |φ x * f x (u (σ k) x) - φ x * f x (φ x)|) = φ by
      ext x; rw [show f x (u (σ k) x) = 0 by dsimp only [f]; simp [h_un_ne (σ k) x],
        mul_zero, zero_sub, abs_neg]
      dsimp only [φ, f]; by_cases hx : x ∈ B <;> simp [hx]]
    dsimp only [φ]; rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hconst] at hlim
  exact hB_pos.ne' (tendsto_nhds_unique (tendsto_const_nhds (x := volume.real B)) hlim)

private noncomputable def euclidOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma euclidOneEquivReal_measurePreserving :
    MeasurePreserving euclidOneEquivReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Formalization remark for `Lemma 3.5` (eq. (3.23)): even when `f` is jointly continuous,
weakening strong `L¹` convergence (`φ * u₀, φ * u_n ∈ L¹`) to difference-only convergence
`∫ |φ u_n - φ u₀| → 0` with `φ u_n - φ u₀ ∈ L¹` allows failure. -/
theorem lemma_3_5_no_phi_u0_counterexample :
    ¬ ∀ (f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ), Continuous (Function.uncurry f) →
      (∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∀ x s, |s| ≤ η → |f x s| ≤ c * |s|) →
      ∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
      ∀ (u : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
        (∀ n, Measurable (u n)) → Measurable u₀ →
        (∀ᵐ x ∂volume, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) →
        (∀ n, Integrable (fun x ↦ |φ x * u n x - φ x * u₀ x|) volume) →
        Tendsto (fun n ↦ ∫ x, |φ x * u n x - φ x * u₀ x|) atTop (𝓝 0) →
        Integrable (fun x ↦ φ x * f x (u₀ x)) volume → ∀ C : ℝ,
        (∀ n, Integrable (fun x ↦ φ x * |f x (u n x) * u n x|) volume) →
        (∀ n, ∫ x, φ x * |f x (u n x) * u n x| ≤ C) → ∃ σ : ℕ → ℕ, StrictMono σ ∧
          Tendsto (fun k ↦ ∫ x, |φ x * f x (u (σ k) x) - φ x * f x (u₀ x)|) atTop (𝓝 0) := by
  intro H; let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 + |x 0|)⁻¹
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x s ↦ min |s| ((1 + |x 0|) ^ 3 * |s - u₀ x|)
  let S : ℕ → Set ℝ := fun n ↦ Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))
  let u : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n x ↦ u₀ x + if x 0 ∈ S n then 1 / ((n : ℝ) + 1) ^ 2 else 0
  have hx0_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by fun_prop
  have hu₀_cont : Continuous u₀ := Continuous.inv₀ (by fun_prop) fun _ ↦
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))
  have hf_cont : Continuous (Function.uncurry f) := by dsimp only [Function.uncurry, f]; fun_prop
  have hu_meas : ∀ n, Measurable (u n) := fun n ↦ hu₀_cont.measurable.add
    (Measurable.ite (hx0_cont.measurable measurableSet_Icc) measurable_const measurable_const)
  have hmp := euclidOneEquivReal_measurePreserving
  have h_S_int_eq : ∀ (n : ℕ) (c : ℝ),
      Integrable (fun x ↦ (S n).indicator (fun _ ↦ c) (euclidOneEquivReal x)) volume ∧
        ∫ x, (S n).indicator (fun _ ↦ c) (euclidOneEquivReal x) = c * ((n : ℝ) + 1) := fun n c ↦ by
    refine ⟨(hmp.integrable_comp_emb euclidOneEquivReal.measurableEmbedding).2
      ((integrableOn_const (C := c) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
        |>.integrable_indicator measurableSet_Icc), ?_⟩
    rw [hmp.integral_comp' ((S n).indicator fun _ ↦ c), integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ((n : ℝ) + 1) - ((n : ℝ) + 1))]; ring
  have hdiff_eq : ∀ n x, |φ x * u n x - φ x * u₀ x| =
      (S n).indicator (fun _ ↦ 1 / ((n : ℝ) + 1) ^ 2) (euclidOneEquivReal x) := fun n x ↦ by
    change _ = (S n).indicator _ (x 0)
    simp only [φ, u, one_mul, add_sub_cancel_left]; by_cases hx : x 0 ∈ S n <;> simp [hx]
  have hdiff_lim : Tendsto (fun n ↦ ∫ x, |φ x * u n x - φ x * u₀ x|) atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ, ∫ x, |φ x * u n x - φ x * u₀ x| = 1 / ((n : ℝ) + 1) by
      intro n; rw [integral_congr_ae (.of_forall (hdiff_eq n)), (h_S_int_eq n _).2]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_fun_eq : ∀ n x, f x (u n x) =
      if x 0 ∈ S n then (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2 else 0 := fun n x ↦ by
    dsimp only [u, f]; by_cases hx : x 0 ∈ S n
    · simp only [hx, ↓reduceIte, add_sub_cancel_left]
      have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx.1
      have hinv1 : (1 + x 0)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div (by positivity) zero_lt_two]; linarith [hx.1]
      have hinv2 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hcub : 4 * ((n : ℝ) + 1) ^ 2 ≤ (1 + x 0) ^ 3 :=
        (by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, sq_nonneg (n : ℝ)] :
          4 * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 3).trans
          (pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) 3)
      have h_le : (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2 ≤
          (1 + |x 0|) ^ 3 * |1 / ((n : ℝ) + 1) ^ 2| := by
        rw [abs_of_pos hx_pos, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2),
          mul_one_div, le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right ((add_le_add hinv1 hinv2).trans (by norm_num))
          (by positivity)).trans hcub
      rw [show u₀ x = (1 + x 0)⁻¹ by simp [u₀, abs_of_pos hx_pos],
        abs_of_pos (by positivity : 0 < (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2), min_eq_left h_le]
    · simp [hx]
  have h_fu_bound : ∀ n x, φ x * |f x (u n x) * u n x| ≤
      (S n).indicator (fun _ ↦ 4 / ((n : ℝ) + 1) ^ 2) (euclidOneEquivReal x) := fun n x ↦ by
    change φ x * _ ≤ (S n).indicator _ (x 0); dsimp only [φ]; rw [one_mul]; by_cases hx : x 0 ∈ S n
    · rw [indicator_of_mem hx, h_fun_eq n x]; simp only [hx, ↓reduceIte]
      have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx.1
      have ha : (1 + x 0)⁻¹ ≤ 1 / ((n : ℝ) + 1) := by
        rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]; linarith [hx.1]
      have hb : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hbd1 : (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) :=
        (add_le_add ha hb).trans_eq (by ring)
      have hnn : 0 ≤ (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2 := by positivity
      rw [show u n x = (1 + x 0)⁻¹ + 1 / ((n : ℝ) + 1) ^ 2 by simp [u, u₀, hx, abs_of_pos hx_pos],
        abs_of_nonneg (mul_nonneg hnn hnn)]
      exact (mul_le_mul hbd1 hbd1 hnn (by positivity)).trans_eq
        (by rw [div_mul_div_comm, sq]; norm_num)
    · rw [indicator_of_notMem hx, h_fun_eq n x]; simp [hx]
  have h_int_n : ∀ n, Integrable (fun x ↦ φ x * |f x (u n x) * u n x|) volume := fun n ↦
    (h_S_int_eq n _).1.mono' (measurable_const.mul (continuous_abs.measurable.comp
      ((hf_cont.measurable.comp (measurable_id.prodMk (hu_meas n))).mul
        (hu_meas n)))).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg zero_le_one (abs_nonneg _))]; exact h_fu_bound n x)
  obtain ⟨σ, _, hlim⟩ := H f hf_cont (fun _ _ ↦ ⟨1, zero_le_one, fun x s _ ↦ by
      rw [abs_of_nonneg (le_min (abs_nonneg s) (mul_nonneg (by positivity) (abs_nonneg _))),
        one_mul]; exact min_le_left _ _⟩)
    φ measurable_const (fun _ ↦ zero_le_one) u u₀ hu_meas hu₀_cont.measurable (.of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |x 0|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hx_not : x 0 ∉ S n := fun hm ↦ by
        have : (N : ℝ) ≤ n := Nat.cast_le.2 hn; linarith [hm.1, le_abs_self (x 0)]
      simp [u, hx_not])
    (fun n ↦ (h_S_int_eq n _).1.congr (.of_forall fun x ↦ (hdiff_eq n x).symm))
    hdiff_lim ((integrable_zero _ ℝ volume).congr (.of_forall fun x ↦ by simp [f, φ, sub_self]))
    4 h_int_n fun n ↦ (integral_mono (h_int_n n) (h_S_int_eq n _).1 (h_fu_bound n)).trans <| by
      rw [(h_S_int_eq n _).2]; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show 4 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) = 4 / ((n : ℝ) + 1) by field_simp,
        div_le_iff₀ hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlower : ∀ k, (1 / 3 : ℝ) ≤ ∫ x, |φ x * f x (u (σ k) x) - φ x * f x (u₀ x)| := fun k ↦ by
    let n := σ k; have heq : (fun x ↦ |φ x * f x (u n x) - φ x * f x (u₀ x)|) =
        fun x ↦ |f x (u n x)| := by ext x; simp [φ, f, sub_self]
    have hpt_int : Integrable (fun x ↦ |φ x * f x (u n x) - φ x * f x (u₀ x)|) volume :=
      (h_S_int_eq n 2).1.mono' ((continuous_abs.measurable.comp
        (hf_cont.measurable.comp (measurable_id.prodMk (hu_meas n)))).aestronglyMeasurable.congr
        (.of_forall fun x ↦ (congrFun heq x).symm)) (.of_forall fun x ↦ by
          change _ ≤ (S n).indicator _ (x 0)
          rw [congrFun heq x, Real.norm_of_nonneg (abs_nonneg _), h_fun_eq n x]
          by_cases hx : x 0 ∈ S n
          · rw [indicator_of_mem hx]; simp only [hx, ↓reduceIte]
            have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx.1
            have ha : (1 + x 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have hb : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
            rw [abs_of_nonneg (by positivity)]; linarith
          · rw [indicator_of_notMem hx]; simp [hx])
    have hpt_le : ∀ x, (S n).indicator (fun _ ↦ (3 * ((n : ℝ) + 1))⁻¹) (euclidOneEquivReal x) ≤
        |φ x * f x (u n x) - φ x * f x (u₀ x)| := fun x ↦ by
      change (S n).indicator _ (x 0) ≤ _; rw [congrFun heq x]; by_cases hx : x 0 ∈ S n
      · rw [indicator_of_mem hx, h_fun_eq n x]; simp only [hx, ↓reduceIte]
        have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx.1
        rw [abs_of_nonneg (by positivity)]
        exact (inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2])).trans
          (le_add_of_nonneg_right (by positivity))
      · rw [indicator_of_notMem hx]; exact abs_nonneg _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact ((by field_simp : (1 / 3 : ℝ) = (3 * ((n : ℝ) + 1))⁻¹ * ((n : ℝ) + 1)).trans
      (h_S_int_eq n _).2.symm).trans_le (integral_mono (h_S_int_eq n _).1 hpt_int hpt_le)
  exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hlower) (by norm_num)

/-- **Lemma 3.5 (sharp repair)** (`dim4-2.tex`, lines 849–883; eq. (3.23)): under Carathéodory
continuity `∀ᵐ x, Continuous (f x)` and `L¹` membership `φ * u₀, φ * u_n ∈ L¹(ℝ^N)`,
`φ * f(x, u_{σ k}) → φ * f(x, u₀)` in `L¹(ℝ^N)` along a subsequence `σ`. -/
theorem lemma_3_5 {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_cont : ∀ᵐ x ∂volume, Continuous (f x))
    (h_bd : ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∀ x s, |s| ≤ η → |f x s| ≤ c * |s|)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : ∀ n, Measurable (u n)) (hu₀_meas : Measurable u₀)
    (hu_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hφu₀_int : Integrable (fun x ↦ φ x * u₀ x) volume)
    (hφu_int : ∀ n, Integrable (fun x ↦ φ x * u n x) volume)
    (hφu_L1 : Tendsto (fun n ↦ ∫ x, |φ x * u n x - φ x * u₀ x|) atTop (𝓝 0))
    (hφfu₀_int : Integrable (fun x ↦ φ x * f x (u₀ x)) volume) {C : ℝ}
    (h_int_n : ∀ n, Integrable (fun x ↦ φ x * |f x (u n x) * u n x|) volume)
    (h_unif : ∀ n, ∫ x, φ x * |f x (u n x) * u n x| ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ k, Integrable (fun x ↦ φ x * f x (u (σ k) x)) volume) ∧
      Tendsto (fun k ↦ ∫ x, |φ x * f x (u (σ k) x) - φ x * f x (u₀ x)|) atTop (𝓝 0) := by
  obtain ⟨σ, hσ_mono, hσ_lt⟩ := exists_strictMono_diag fun k m ↦ by
    obtain ⟨n, hn1, hn2⟩ := ((hφu_L1.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))).and
      (eventually_gt_atTop m)).exists
    exact ⟨n, hn2, hn1⟩
  have hfun_int : ∀ n, Integrable (fun x ↦ φ x * f x (u n x)) volume := fun n ↦ by
    obtain ⟨c₁, hc₁, hc₁_bd⟩ := h_bd 1 zero_lt_one
    refine ((hφu_int n).abs.const_mul c₁ |>.add (h_int_n n)).mono'
      (hφ_meas.mul (hf_meas.comp (measurable_id.prodMk (hu_meas n)))).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x)]
    rcases le_or_gt |u n x| 1 with hu1 | hu1
    · exact ((mul_le_mul_of_nonneg_left (hc₁_bd x _ hu1) (hφ_nn x)).trans_eq (by
        dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nn x)]; ring)).trans
        (le_add_of_nonneg_right (mul_nonneg (hφ_nn x) (abs_nonneg _)))
    · have h1 : |f x (u n x)| ≤ |f x (u n x) * u n x| := by
        rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) hu1.le
      exact (mul_le_mul_of_nonneg_left h1 (hφ_nn x)).trans
        (le_add_of_nonneg_left (mul_nonneg hc₁ (abs_nonneg _)))
  let d : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦ |φ x * u (σ k) x - φ x * u₀ x|
  have hd_nn : ∀ k x, 0 ≤ d k x := fun _ _ ↦ abs_nonneg _
  have hd_sum : Summable (fun k ↦ ∫ x, d k x) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hd_nn k)) (fun k ↦ (hσ_lt k).le)
      ((summable_geometric_two.comp_injective Nat.succ_injective).congr fun k ↦ by simp [one_div])
  obtain ⟨hsum_int, hae_sum⟩ :=
    integrable_tsum_nonneg (fun k ↦ ((hφu_int (σ k)).sub hφu₀_int).abs) hd_nn hd_sum
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ |φ x * u₀ x| + ∑' k, d k x
  have hG_int : Integrable G volume := hφu₀_int.abs.add hsum_int
  have hG_dom : ∀ᵐ x ∂volume, ∀ k, |φ x * u (σ k) x| ≤ G x := by
    filter_upwards [hae_sum] with x hx k
    have h1 : |φ x * u (σ k) x| ≤ |φ x * u₀ x| + d k x := by
      simpa only [add_sub_cancel] using abs_add_le (φ x * u₀ x) (φ x * u (σ k) x - φ x * u₀ x)
    exact h1.trans (add_le_add le_rfl (hx.le_tsum k fun j _ ↦ hd_nn j x))
  have hφfu₀_abs_int : Integrable (fun y ↦ φ y * |f y (u₀ y)|) volume :=
    hφfu₀_int.abs.congr (.of_forall fun y ↦ by dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nn y)])
  have htail_u₀_lim : Tendsto (fun m : ℕ ↦
      ∫ x, ({x | (m : ℝ) ≤ |u₀ x|}).indicator (fun y ↦ φ y * |f y (u₀ y)|) x) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (fun y ↦ φ y * |f y (u₀ y)|)
      (fun m ↦ hφfu₀_abs_int.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hu₀_meas)))
      hφfu₀_abs_int (fun m ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)).trans_eq
      (congrArg 𝓝 (integral_zero _ ℝ (μ := volume)))
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun z _ ↦ mul_nonneg (hφ_nn z) (abs_nonneg _)) y)]
      exact indicator_le' (fun _ _ ↦ le_rfl) (fun z _ ↦ mul_nonneg (hφ_nn z) (abs_nonneg _)) y
    · obtain ⟨m₀, hm₀⟩ := exists_nat_gt |u₀ y|
      refine tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm ↦ indicator_of_notMem (by
        simp only [Set.mem_ofPred_eq, not_le]; exact hm₀.trans_le (Nat.cast_le.2 hm)) _
  refine ⟨σ, hσ_mono, fun k ↦ hfun_int (σ k), Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  let ε₁ : ℝ := ε / 4; let C₁ : ℝ := max C 1; have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨M, ⟨hM_gt, _⟩, hM_tail⟩ :=
    (((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C₁ / ε₁))).and
      (eventually_ge_atTop 1)).and (htail_u₀_lim.eventually (gt_mem_nhds hε₁))).exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let θ : ℝ → ℝ := fun s ↦ max 0 (min 1 ((M : ℝ) + 1 - |s|))
  have hθ_cont : Continuous θ := by fun_prop
  have hθ_nn : ∀ s, 0 ≤ θ s := fun _ ↦ le_max_left _ _
  have hθ_le1 : ∀ s, θ s ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  have hθ_one : ∀ s, |s| ≤ (M : ℝ) → θ s = 1 := fun s hs ↦ by
    dsimp only [θ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  obtain ⟨c, hc_nn, hc_bd⟩ := h_bd ((M : ℝ) + 1) (by positivity)
  have hθf_bd : ∀ x s, |θ s * f x s| ≤ c * |s| := fun x s ↦ by
    rw [abs_mul, abs_of_nonneg (hθ_nn s)]; rcases le_or_gt |s| ((M : ℝ) + 1) with hs | hs
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hθ_le1 s)).trans (hc_bd x s hs)
    · have h1 : (M : ℝ) + 1 - |s| ≤ 0 := by linarith
      rw [show θ s = 0 by dsimp only [θ]; rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1],
        zero_mul]; exact mul_nonneg hc_nn (abs_nonneg _)
  let H_θ : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦
    |φ x * (θ (u (σ k) x) * f x (u (σ k) x)) - φ x * (θ (u₀ x) * f x (u₀ x))|
  have hH_θ_meas : ∀ k, AEStronglyMeasurable (H_θ k) volume := fun k ↦
    (continuous_abs.measurable.comp ((hφ_meas.mul ((hθ_cont.measurable.comp
      (hu_meas (σ k))).mul (hf_meas.comp (measurable_id.prodMk (hu_meas (σ k)))))).sub
      (hφ_meas.mul ((hθ_cont.measurable.comp hu₀_meas).mul
        (hf_meas.comp (measurable_id.prodMk hu₀_meas)))))).aestronglyMeasurable
  have hθ_lim : Tendsto (fun k ↦ ∫ x, H_θ k x) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (F := H_θ)
      (fun x ↦ c * G x + c * |φ x * u₀ x|) hH_θ_meas
      ((hG_int.const_mul c).add (hφu₀_int.abs.const_mul c)) (fun k ↦ ?_) ?_).trans_eq
      (congrArg 𝓝 (integral_zero _ ℝ (μ := volume)))
    · filter_upwards [hG_dom] with x hx; rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hmul_c : ∀ s, |φ x * (θ s * f x s)| ≤ c * |φ x * s| := fun s ↦ by
        rw [abs_mul, abs_of_nonneg (hφ_nn x)]
        exact (mul_le_mul_of_nonneg_left (hθf_bd x s) (hφ_nn x)).trans_eq
          (by rw [abs_mul, abs_of_nonneg (hφ_nn x)]; ring)
      exact (abs_sub _ _).trans (add_le_add
        ((hmul_c _).trans (mul_le_mul_of_nonneg_left (hx k) hc_nn)) (hmul_c _))
    · filter_upwards [hf_cont, hu_ae] with x hfx hux
      have hcomp := hux.comp hσ_mono.tendsto_atTop
      simpa only [H_θ, Function.comp_def, sub_self, abs_zero] using
        (((tendsto_const_nhds (x := φ x)).mul (((hθ_cont.tendsto _).comp hcomp).mul
          ((hfx.tendsto _).comp hcomp))).sub
          (tendsto_const_nhds (x := φ x * (θ (u₀ x) * f x (u₀ x))))).abs
  obtain ⟨K, hK⟩ := (hθ_lim.eventually (gt_mem_nhds hε₁)).exists_forall_of_atTop
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  let T₁ := fun x ↦ φ x * ((1 - θ (u (σ k) x)) * |f x (u (σ k) x)|)
  let T₀ := fun x ↦ φ x * ((1 - θ (u₀ x)) * |f x (u₀ x)|)
  have hT₁_pt : ∀ x, T₁ x ≤ (M : ℝ)⁻¹ * (φ x * |f x (u (σ k) x) * u (σ k) x|) := fun x ↦ by
    dsimp only [T₁]; rcases le_or_gt |u (σ k) x| (M : ℝ) with huM | huM
    · rw [hθ_one _ huM, sub_self, zero_mul, mul_zero]; positivity [hφ_nn x]
    · have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
        (abs_nonneg (f x (u (σ k) x))) (sub_le_self 1 (hθ_nn (u (σ k) x)))) (hφ_nn x)
      have h2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (abs_nonneg (f x (u (σ k) x))) ((one_le_div hM_pos).2 huM.le)) (hφ_nn x)
      exact (h1.trans h2).trans_eq (by rw [abs_mul]; ring)
  have hT_nn : ∀ x s, 0 ≤ φ x * ((1 - θ s) * |f x s|) := fun x s ↦
    mul_nonneg (hφ_nn x) (mul_nonneg (sub_nonneg.2 (hθ_le1 s)) (abs_nonneg _))
  have hT₁_int : Integrable T₁ volume := ((h_int_n (σ k)).const_mul (M : ℝ)⁻¹).mono'
    (hφ_meas.mul ((measurable_const.sub (hθ_cont.measurable.comp (hu_meas (σ k)))).mul
      (continuous_abs.measurable.comp
        (hf_meas.comp (measurable_id.prodMk (hu_meas (σ k))))))).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hT_nn x _)]; exact hT₁_pt x)
  have hT₀_ind_int : Integrable (({x | (M : ℝ) ≤ |u₀ x|}).indicator
      (fun y ↦ φ y * |f y (u₀ y)|)) volume := hφfu₀_abs_int.indicator
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hu₀_meas))
  have hT₀_pt : ∀ x, T₀ x ≤
      ({x | (M : ℝ) ≤ |u₀ x|}).indicator (fun y ↦ φ y * |f y (u₀ y)|) x := fun x ↦ by
    dsimp only [T₀]; rcases le_or_gt (M : ℝ) |u₀ x| with hx | hx
    · rw [indicator_of_mem hx]; exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (hθ_nn _))) (hφ_nn x)
    · rw [indicator_of_notMem (not_le.2 hx), hθ_one _ hx.le, sub_self, zero_mul, mul_zero]
  have hT₀_int : Integrable T₀ volume := hT₀_ind_int.mono'
    (hφ_meas.mul ((measurable_const.sub (hθ_cont.measurable.comp hu₀_meas)).mul
      (continuous_abs.measurable.comp
        (hf_meas.comp (measurable_id.prodMk hu₀_meas))))).aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hT_nn x _)]; exact hT₀_pt x)
  have hθ_int : ∀ w, Measurable w → Integrable (fun x ↦ φ x * f x (w x)) volume →
      Integrable (fun x ↦ φ x * (θ (w x) * f x (w x))) volume := fun w hw hint ↦
    hint.abs.mono' (hφ_meas.mul ((hθ_cont.measurable.comp hw).mul
      (hf_meas.comp (measurable_id.prodMk hw)))).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hφ_nn x), abs_of_nonneg (hθ_nn _),
          abs_mul, abs_of_nonneg (hφ_nn x)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hθ_le1 _))
          (hφ_nn x))
  have hH_int : Integrable (H_θ k) volume :=
    ((hθ_int _ (hu_meas (σ k)) (hfun_int (σ k))).sub (hθ_int _ hu₀_meas hφfu₀_int)).abs
  have hpt_split : ∀ x, |φ x * f x (u (σ k) x) - φ x * f x (u₀ x)| ≤
      H_θ k x + (T₁ x + T₀ x) := fun x ↦ by
    have hT_eq : ∀ s, |φ x * ((1 - θ s) * f x s)| = φ x * ((1 - θ s) * |f x s|) := fun s ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nn x), abs_of_nonneg (sub_nonneg.2 (hθ_le1 _))]
    rw [show φ x * f x (u (σ k) x) - φ x * f x (u₀ x) =
      (φ x * (θ (u (σ k) x) * f x (u (σ k) x)) - φ x * (θ (u₀ x) * f x (u₀ x))) +
      (φ x * ((1 - θ (u (σ k) x)) * f x (u (σ k) x)) - φ x * ((1 - θ (u₀ x)) * f x (u₀ x))) by
      ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans_eq (by rw [hT_eq, hT_eq])))
  have hT₁_bd : ∫ x, T₁ x ≤ C₁ / (M : ℝ) :=
    (integral_mono hT₁_int ((h_int_n (σ k)).const_mul _) hT₁_pt).trans <| by
      rw [integral_const_mul, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right ((h_unif (σ k)).trans (le_max_left _ _)) hM_pos.le
  have hT₀_bd := (integral_mono hT₀_int hT₀_ind_int hT₀_pt).trans_lt hM_tail
  have hCM : C₁ / (M : ℝ) < ε₁ := by
    rw [div_lt_iff₀ hM_pos]; rw [div_lt_iff₀ hε₁] at hM_gt; linarith
  have hT_int : Integrable (fun x ↦ T₁ x + T₀ x) volume := hT₁_int.add hT₀_int
  have hmono := integral_mono ((hfun_int (σ k)).sub hφfu₀_int).abs (hH_int.add hT_int) hpt_split
  dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
  rw [integral_add hH_int hT_int, integral_add hT₁_int hT₀_int] at hmono
  have hk' := hK k hk; dsimp only [ε₁] at hT₀_bd hCM hk' ⊢; linarith

/-! ### Lemma 3.7: Palais–Smale sequences and weak limits -/

private lemma integrable_abs_rpow_of_one_le {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {q : ℝ} (hq : 1 ≤ q) (u : EnergySpace a b) :
    Integrable (fun x : R4 ↦ |(toH2 u).toL2CLM x| ^ q) volume := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
    (energySpace_memLp_of_one_le hab hq u).integrable_norm_rpow
      (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top

private lemma exists_abs_le_of_tendsto {g : ℕ → ℝ} {l : ℝ}
    (hg : Tendsto g atTop (𝓝 l)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |g n| ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg 1 zero_lt_one
  let B₀ : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩
    fun k ↦ |g k|
  refine ⟨max (|l| + 1) B₀, le_max_of_le_left (by positivity), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · have h1 := (hN n hn).le; rw [Real.dist_eq] at h1
    exact (by linarith [abs_sub_abs_le_abs_sub (g n) l] : |g n| ≤ |l| + 1).trans (le_max_left _ _)
  · exact (Finset.le_sup' (fun k ↦ |g k|)
      (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)

private lemma weak_dual_tendsto {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    (h : StrongDual ℝ (EnergySpace a b)) {u : ℕ → EnergySpace a b} {u₀ : EnergySpace a b}
    (hweak : ∀ v : EnergySpace a b, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) :
    Tendsto (fun k ↦ h (u k)) atTop (𝓝 (h u₀)) := by
  have : CompleteSpace (EnergySpace a b) := EnergySpace.completeSpace hab
  let v_h : EnergySpace a b := (InnerProductSpace.toDual ℝ (EnergySpace a b)).symm h
  have hv : ∀ z : EnergySpace a b, h z = ⟪z, v_h⟫_ℝ := fun z ↦ by
    conv_lhs => rw [← (InnerProductSpace.toDual ℝ (EnergySpace a b)).apply_symm_apply h]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simpa only [hv] using hweak v_h

private lemma hypH1_local_linear_bound {f : R4 → ℝ → ℝ} {α₀ : ℝ} (h1 : HypH1 f α₀) :
    ∀ η : ℝ, 0 < η → ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ x s, |s| ≤ η → |f x s| ≤ c₁ * |s| := by
  intro η hη; obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth; have hα₀ := h1.alpha_pos
  refine ⟨b₁ + b₂ * η ^ (γ - 1) * (Real.exp (α₀ * η ^ 2) - 1),
    add_nonneg hb₁.le (mul_nonneg (mul_nonneg hb₂.le (Real.rpow_nonneg hη.le _))
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))), fun x s hs ↦ ?_⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [h1.f_zero x]
  · have hpow : |s| ^ γ = |s| ^ (γ - 1) * |s| := by
      conv_rhs => rhs; rw [← Real.rpow_one |s|]
      rw [← Real.rpow_add (abs_pos.2 hs0)]; congr 1; ring
    have hpow_le : |s| ^ (γ - 1) ≤ η ^ (γ - 1) := Real.rpow_le_rpow (abs_nonneg _) hs (by linarith)
    have hs2 : s ^ 2 ≤ η ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hexp : Real.exp (α₀ * s ^ 2) - 1 ≤ Real.exp (α₀ * η ^ 2) - 1 := by
      linarith [Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs2 hα₀.le)]
    have h2_mul := mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hb₂.le) hexp
      (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
    calc |f x s| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1) := hbd x s
      _ = b₁ * |s| + (b₂ * |s| ^ (γ - 1) * (Real.exp (α₀ * s ^ 2) - 1)) * |s| := by rw [hpow]; ring
      _ ≤ (b₁ + b₂ * η ^ (γ - 1) * (Real.exp (α₀ * η ^ 2) - 1)) * |s| := by nlinarith [abs_nonneg s]

private lemma tendsto_integral_abs_div_norm_rpow_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    {g : ℕ → R4 → ℝ} (hg_meas : ∀ k, AEStronglyMeasurable (g k) volume)
    (hg_mem : ∀ {q : ℝ}, 1 ≤ q → ∀ k, Integrable (fun x : R4 ↦ |g k x| ^ q) volume)
    (hg_Lp : ∀ {q : ℝ}, 1 ≤ q → Tendsto (fun k ↦ ∫ x : R4, |g k x| ^ q) atTop (𝓝 0)) :
    (∀ k, Integrable (fun x : R4 ↦ |g k x| / ‖x‖ ^ β) volume) ∧
      Tendsto (fun k ↦ ∫ x : R4, |g k x| / ‖x‖ ^ β) atTop (𝓝 0) := by
  let s : ℝ := subcritExp β; have hs1 : 1 < s := subcritExp_one_lt hβ4
  have hβs : β * s < 4 := mul_subcritExp_lt_four hβ0 hβ4
  let s' : ℝ := s / (s - 1); have hconj : s.HolderConjugate s' := holderConjugate_of_one_lt hs1
  have hrad : IntegrableOn (fun x : R4 ↦ ‖x‖ ^ (-(β * s))) (Metric.ball (0 : R4) 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num; linarith)
  let Ib : ℝ := ∫ x in Metric.ball (0 : R4) 1, ‖x‖ ^ (-(β * s))
  have hIb_nn : 0 ≤ Ib :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpack : ∀ k, Integrable (fun x : R4 ↦ |g k x| / ‖x‖ ^ β) volume ∧
      ∫ x : R4, |g k x| / ‖x‖ ^ β ≤
        (∫ x : R4, |g k x| ^ s') ^ (1 / s') * Ib ^ (1 / s) + ∫ x : R4, |g k x| ^ (1 : ℝ) := by
    intro k; have hg1 := hg_mem le_rfl k
    have hout_le : ∀ x ∈ (Metric.ball (0 : R4) 1)ᶜ, |g k x| / ‖x‖ ^ β ≤ |g k x| ^ (1 : ℝ) :=
      fun x hx ↦ by
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
        rw [Real.rpow_one]; exact div_le_self (abs_nonneg _) (Real.one_le_rpow hx hβ0)
    have hout_int : IntegrableOn (fun x : R4 ↦ |g k x| / ‖x‖ ^ β)
        (Metric.ball (0 : R4) 1)ᶜ volume := by
      refine hg1.integrableOn.mono' (aestronglyMeasurable_div_norm_rpow
        (continuous_abs.comp_aestronglyMeasurable (hg_meas k)) β).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))]
      exact hout_le x hx
    have hw_eq : ∀ x : R4, |‖x‖ ^ (-β)| ^ s = ‖x‖ ^ (-(β * s)) := fun x ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← Real.rpow_mul (norm_nonneg x),
        neg_mul]
    obtain ⟨hin_mul, hin_cs⟩ := holder_mul_integrable_and_bound hconj.symm (hg_meas k).restrict
      (continuous_norm.measurable.pow_const (-β)).aestronglyMeasurable.restrict
      (hg_mem hconj.symm.lt.le k).integrableOn (hrad.congr (.of_forall fun x ↦ (hw_eq x).symm))
    have hin_ab : ∀ x : R4, |g k x * ‖x‖ ^ (-β)| = |g k x| / ‖x‖ ^ β := fun x ↦ by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        Real.rpow_neg (norm_nonneg x), div_eq_mul_inv]
    have htot_int : Integrable (fun x : R4 ↦ |g k x| / ‖x‖ ^ β) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R4) 1)]
      exact IntegrableOn.union (hin_mul.abs.congr (.of_forall hin_ab)) hout_int
    simp_rw [hin_ab] at hin_cs; refine ⟨htot_int, ?_⟩
    rw [← integral_add_compl measurableSet_ball htot_int]
    refine add_le_add (hin_cs.trans ?_) ((setIntegral_mono_on hout_int hg1.integrableOn
      measurableSet_ball.compl hout_le).trans (setIntegral_le_integral hg1
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
    rw [setIntegral_congr_fun measurableSet_ball fun x _ ↦ hw_eq x]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (setIntegral_le_integral (hg_mem hconj.symm.lt.le k)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) (by positivity))
      (Real.rpow_nonneg hIb_nn _)
  refine ⟨fun k ↦ (hpack k).1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul, add_zero] using (((tendsto_rpow_zero (by positivity : 0 < 1 / s')
      (hg_Lp hconj.symm.lt.le)).mul_const (Ib ^ (1 / s))).add (hg_Lp le_rfl)))
    (fun _ ↦ integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) β))
    fun k ↦ (hpack k).2⟩

private lemma isWeakSolution_of_tendsto {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (h2 : HypH2 f) (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    {u : ℕ → EnergySpace a b} {u₀ : EnergySpace a b}
    (hweak : ∀ v : EnergySpace a b, Tendsto (fun k ↦ ⟪u k, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun k ↦ (toH2 (u k)).toL2CLM x) atTop (𝓝 ((toH2 u₀).toL2CLM x)))
    (hJ' : Tendsto (fun k ↦ fderiv ℝ (energyFunctional a b f β ε h) (u k)) atTop (𝓝 0))
    {C : ℝ} (hC_bd : ∀ k,
      ∫ x : R4, f x ((toH2 (u k)).toL2CLM x) / ‖x‖ ^ β * (toH2 (u k)).toL2CLM x ≤ C) :
    IsWeakSolution a b f β ε h u₀ := by
  rw [isWeakSolution_iff]; intro v
  have hlim_int : Tendsto
      (fun k ↦ ∫ x : R4, f x ((toH2 (u k)).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x)
      atTop (𝓝 (∫ x : R4, f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x)) := by
    rw [Metric.tendsto_atTop]; intro η hη
    have hI0_nn : 0 ≤ ∫ x : R4, f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β * (toH2 u₀).toL2CLM x :=
      integral_nonneg fun x ↦ by
        rw [div_mul_eq_mul_div]; exact div_nonneg
          (by simpa only [mul_comm] using h2.mul_f_nonneg x _) (Real.rpow_nonneg (norm_nonneg x) β)
    let C₀ : ℝ := max C (∫ x : R4, f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β * (toH2 u₀).toL2CLM x) + 1
    have hC₀_pos : 0 < C₀ := add_pos_of_nonneg_of_pos (hI0_nn.trans (le_max_right _ _)) zero_lt_one
    let K : ℝ := 3 * C₀ / η; have hK_pos : 0 < K := by positivity
    let χ : ℝ → ℝ → ℝ := fun s p ↦ if p = 0 then 0 else max 0 (min 1 (2 - |s| / (K * |p|)))
    have hχ_nn : ∀ s p, 0 ≤ χ s p := fun s p ↦ by
      dsimp only [χ]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
    have hχ_le1 : ∀ s p, χ s p ≤ 1 := fun s p ↦ by
      dsimp only [χ]; split_ifs <;> [exact zero_le_one; exact max_le zero_le_one (min_le_left _ _)]
    have hχ_meas : Measurable (Function.uncurry χ) :=
      Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
        (measurable_const.max (measurable_const.min (measurable_const.sub
          ((continuous_abs.measurable.comp measurable_fst).div
            (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))))))
    have hχ_tail : ∀ (x : R4) (s : ℝ),
        |(1 - χ s ((toH2 v).toL2CLM x)) * (f x s / ‖x‖ ^ β * (toH2 v).toL2CLM x)| ≤
          K⁻¹ * (f x s / ‖x‖ ^ β * s) := fun x s ↦ by
      let p := (toH2 v).toL2CLM x
      have hsf_nn : 0 ≤ f x s / ‖x‖ ^ β * s := by
        rw [div_mul_eq_mul_div]; exact div_nonneg
          (by simpa only [mul_comm] using h2.mul_f_nonneg x s) (Real.rpow_nonneg (norm_nonneg x) β)
      change |(1 - χ s p) * (f x s / ‖x‖ ^ β * p)| ≤ _
      by_cases hp : p = 0
      · rw [hp, mul_zero, mul_zero, abs_zero]; exact mul_nonneg (inv_nonneg.2 hK_pos.le) hsf_nn
      · rcases le_or_gt |s| (K * |p|) with hsp | hsp
        · have hχ1 : χ s p = 1 := by
            simp only [χ, hp, ↓reduceIte]
            rw [min_eq_left (by linarith [(div_le_one (by positivity : 0 < K * |p|)).2 hsp]),
              max_eq_right zero_le_one]
          rw [hχ1, sub_self, zero_mul, abs_zero]; exact mul_nonneg (inv_nonneg.2 hK_pos.le) hsf_nn
        · have hp_le : |p| ≤ K⁻¹ * |s| := by rw [inv_mul_eq_div, le_div_iff₀' hK_pos]; exact hsp.le
          have hs_abs : |f x s * s| = f x s * s :=
            abs_of_nonneg (by simpa only [mul_comm] using h2.mul_f_nonneg x s)
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ_le1 s p)), abs_mul, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]
          calc (1 - χ s p) * (|f x s| / ‖x‖ ^ β * |p|)
              ≤ 1 * (|f x s| / ‖x‖ ^ β * (K⁻¹ * |s|)) := by have := hχ_nn s p; gcongr; linarith
            _ = K⁻¹ * (f x s / ‖x‖ ^ β * s) := by
                rw [one_mul, ← mul_assoc, mul_comm (|f x s| / _), mul_assoc,
                  div_mul_eq_mul_div, ← abs_mul, hs_abs]; ring
    obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth; have hα₀ := h1.alpha_pos
    let D : R4 → ℝ := fun x ↦ b₁ * (2 * K) * (((toH2 v).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
      b₂ * (2 * K) ^ γ * (|(toH2 v).toL2CLM x| ^ (γ + 1) *
        ((Real.exp (α₀ * (2 * K) ^ 2 * ((toH2 v).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β))
    have hD_int : Integrable D volume :=
      ((integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 v)).const_mul _).add
        ((integrable_abs_rpow_mul_exp_div_norm_rpow hab hβ0 hβ4
          (by positivity : 0 < α₀ * (2 * K) ^ 2) (by linarith : 1 ≤ γ + 1) v v).1.const_mul _)
    let I_cut : EnergySpace a b → R4 → ℝ := fun w x ↦
      χ ((toH2 w).toL2CLM x) ((toH2 v).toL2CLM x) *
        (f x ((toH2 w).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x)
    let tailFn : EnergySpace a b → R4 → ℝ := fun w x ↦
      (1 - χ ((toH2 w).toL2CLM x) ((toH2 v).toL2CLM x)) *
        (f x ((toH2 w).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x)
    have hcut_meas : ∀ w : EnergySpace a b, AEStronglyMeasurable (I_cut w) volume := fun w ↦
      (hχ_meas.comp_aemeasurable ((aestronglyMeasurable_toL2 w).aemeasurable.prodMk
        (aestronglyMeasurable_toL2 v).aemeasurable)).aestronglyMeasurable.mul
        ((aestronglyMeasurable_div_norm_rpow (hf_cont.comp_aestronglyMeasurable
          (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 w))) β).mul
          (aestronglyMeasurable_toL2 v))
    have hcut_dom : ∀ w : EnergySpace a b, ∀ᵐ x ∂volume, ‖I_cut w x‖ ≤ D x := fun w ↦ by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R4))] with x hx0
      have hx_pos : 0 < ‖x‖ ^ β := Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) β
      let s := (toH2 w).toL2CLM x; let p := (toH2 v).toL2CLM x
      change ‖χ s p * (f x s / ‖x‖ ^ β * p)‖ ≤ D x
      rcases lt_or_ge (2 * K * |p|) |s| with hgt | hle
      · have hχ0 : χ s p = 0 := by
          dsimp only [χ]; split_ifs with hp
          · rfl
          · have h2' : 2 - |s| / (K * |p|) ≤ 0 :=
              sub_nonpos.2 ((lt_div_iff₀ (mul_pos hK_pos (abs_pos.2 hp))).2 (by linarith)).le
            rw [min_eq_right (h2'.trans zero_le_one), max_eq_left h2']
        rw [hχ0, zero_mul, norm_zero]
        exact add_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hx_pos.le))
          (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) hx_pos.le)))
      · have hs2 : s ^ 2 ≤ (2 * K) ^ 2 * p ^ 2 := by
          rw [← sq_abs s, ← sq_abs p]; nlinarith [pow_le_pow_left₀ (abs_nonneg s) hle 2]
        have hexp : Real.exp (α₀ * s ^ 2) - 1 ≤ Real.exp (α₀ * (2 * K) ^ 2 * p ^ 2) - 1 := by
          linarith [Real.exp_le_exp.2 (show α₀ * s ^ 2 ≤ α₀ * (2 * K) ^ 2 * p ^ 2 by nlinarith)]
        have hpow : |s| ^ γ ≤ (2 * K) ^ γ * |p| ^ γ :=
          (Real.rpow_le_rpow (abs_nonneg _) hle (by positivity)).trans_eq
            (Real.mul_rpow (by positivity) (abs_nonneg _))
        have hpow1 : |p| ^ γ * |p| = |p| ^ (γ + 1) := by
          simpa only [Real.rpow_one] using
            (Real.rpow_add' (abs_nonneg p) (by linarith : γ + 1 ≠ 0)).symm
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nn s p), abs_mul, abs_div,
          abs_of_pos hx_pos]
        have h2' := mul_le_mul (mul_le_mul_of_nonneg_left hpow hb₂.le) hexp
          (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
        have hf_bd : |f x s| ≤ b₁ * (2 * K) * |p| +
            b₂ * (2 * K) ^ γ * |p| ^ γ * (Real.exp (α₀ * (2 * K) ^ 2 * p ^ 2) - 1) :=
          (hbd x s).trans ((add_le_add (mul_le_mul_of_nonneg_left hle hb₁.le)
            (by simpa only [mul_assoc] using h2')).trans_eq (by ring))
        have hstep1 : χ s p * (|f x s| / ‖x‖ ^ β * |p|) ≤ |f x s| * |p| / ‖x‖ ^ β :=
          (mul_le_mul_of_nonneg_right (hχ_le1 s p) (by positivity)).trans_eq
            (by rw [one_mul, div_mul_eq_mul_div])
        have hstep2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hf_bd (abs_nonneg p)) hx_pos.le
        exact (hstep1.trans hstep2).trans_eq (by dsimp only [D]; rw [← hpow1, ← sq_abs p]; ring)
    have hcut_lim : Tendsto (fun k ↦ ∫ x : R4, I_cut (u k) x) atTop (𝓝 (∫ x : R4, I_cut u₀ x)) :=
      tendsto_integral_of_dominated_convergence D (fun k ↦ hcut_meas (u k)) hD_int
        (fun k ↦ hcut_dom (u k)) <| by
          filter_upwards [hae] with x hx
          by_cases hp : (toH2 v).toL2CLM x = 0
          · simp only [I_cut, hp, mul_zero, tendsto_const_nhds]
          · have hχ_c : Continuous fun s ↦ χ s ((toH2 v).toL2CLM x) := by
              rw [show (fun s ↦ χ s ((toH2 v).toL2CLM x)) =
                fun s ↦ max 0 (min 1 (2 - |s| / (K * |(toH2 v).toL2CLM x|))) by ext s; simp [χ, hp]]
              fun_prop
            exact ((hχ_c.mul (((hf_cont.comp
              (continuous_const.prodMk continuous_id)).div_const _).mul_const _)).tendsto _).comp hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcut_lim (η / 3) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hcut_int : ∀ w : EnergySpace a b, Integrable (I_cut w) volume := fun w ↦
      hD_int.mono' (hcut_meas w) (hcut_dom w)
    have htail_int : ∀ w : EnergySpace a b, Integrable (tailFn w) volume := fun w ↦
      ((integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 w v).sub (hcut_int w)).congr
        (.of_forall fun x ↦ by dsimp only [Pi.sub_apply, tailFn, I_cut]; ring)
    have htail_bd : ∀ w : EnergySpace a b,
        (∫ x : R4, f x ((toH2 w).toL2CLM x) / ‖x‖ ^ β * (toH2 w).toL2CLM x ≤ C₀) →
        |∫ x : R4, tailFn w x| ≤ η / 3 := fun w hw ↦ by
      have hmono := integral_mono (htail_int w).abs
        ((integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 w w).const_mul K⁻¹)
        fun x ↦ hχ_tail x ((toH2 w).toL2CLM x)
      rw [integral_const_mul] at hmono
      exact (abs_integral_le_integral_abs.trans (hmono.trans
        (mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hK_pos.le)))).trans_eq
        (by dsimp only [K]; field_simp)
    have hsplit_w : ∀ w : EnergySpace a b,
        ∫ x : R4, f x ((toH2 w).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x =
          (∫ x : R4, I_cut w x) + ∫ x : R4, tailFn w x := fun w ↦ by
      rw [← integral_add (hcut_int w) (htail_int w)]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only [I_cut, tailFn]; ring)
    have ht_k := htail_bd (u k)
      ((hC_bd k).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)))
    have ht_0 := htail_bd u₀ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    have hcut_k := hN k hk; rw [Real.dist_eq] at hcut_k ⊢; rw [hsplit_w (u k), hsplit_w u₀]
    let Ik := ∫ x : R4, I_cut (u k) x; let I0 := ∫ x : R4, I_cut u₀ x
    let Tk := ∫ x : R4, tailFn (u k) x; let T0 := ∫ x : R4, tailFn u₀ x
    change |(Ik + Tk) - (I0 + T0)| < η
    have htri := (abs_add_le (Ik - I0) (Tk - T0)).trans (add_le_add le_rfl (abs_sub Tk T0))
    rw [show (Ik + Tk) - (I0 + T0) = (Ik - I0) + (Tk - T0) by ring]; linarith
  have hlim_J' : Tendsto (fun k ↦ fderiv ℝ (energyFunctional a b f β ε h) (u k) v) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_apply] using
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto 0).comp hJ'
  have hlim_rhs : Tendsto (fun k ↦ fderiv ℝ (energyFunctional a b f β ε h) (u k) v) atTop
      (𝓝 (⟪u₀, v⟫_ℝ - (∫ x : R4, f x ((toH2 u₀).toL2CLM x) / ‖x‖ ^ β * (toH2 v).toL2CLM x) -
        ε * h v)) :=
    (((hweak v).sub hlim_int).sub tendsto_const_nhds).congr fun k ↦
      (fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4 ε h (u k) v).symm
  linarith [tendsto_nhds_unique hlim_J' hlim_rhs]

private lemma ps_energy_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ}
    {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (h2 : HypH2 f)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b)) {c : ℝ}
    {u : ℕ → EnergySpace a b}
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β ε h) c u) :
    ∃ R_u C_fu : ℝ, 0 ≤ R_u ∧ (∀ n, ‖u n‖ ≤ R_u) ∧
      ∀ n, ∫ x : R4, f x ((toH2 (u n)).toL2CLM x) / ‖x‖ ^ β * (toH2 (u n)).toL2CLM x ≤ C_fu := by
  obtain ⟨B_J, hB_J, hJ_bd⟩ := exists_abs_le_of_tendsto hps.tendsto_apply
  obtain ⟨B_d, hB_d, hd_bd⟩ := exists_abs_le_of_tendsto hps.tendsto_norm_fderiv
  obtain ⟨μ, hμ, hμ_bd⟩ := (hypH2_def f).1 h2
  have hμ_ge : ∀ x s, μ * potentialF f x s ≤ f x s * s := fun x s ↦ by
    rcases eq_or_ne s 0 with rfl | hs <;>
      [simp [potentialF_zero]; simpa only [mul_comm s _] using (hμ_bd x s hs).2]
  have hnorm_sq_le : ∀ n : ℕ,
      (μ / 2 - 1) * ‖u n‖ ^ 2 ≤ μ * B_J + (B_d + (μ - 1) * |ε| * ‖h‖) * ‖u n‖ := fun n ↦ by
    have hμ_int : μ * nonlinPotentialTerm a b f β (u n) ≤
        ∫ x : R4, f x ((toH2 (u n)).toL2CLM x) / ‖x‖ ^ β * (toH2 (u n)).toL2CLM x := by
      rw [nonlinPotentialTerm_def, ← integral_const_mul]
      refine integral_mono
        ((integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 (u n)).const_mul μ)
        (integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 (u n) (u n)) fun x ↦ ?_
      rw [mul_div_assoc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hμ_ge x _) (Real.rpow_nonneg (norm_nonneg x) β)
    have hfd_le : |fderiv ℝ (energyFunctional a b f β ε h) (u n) (u n)| ≤ B_d * ‖u n‖ :=
      (Real.norm_eq_abs _ ▸ (fderiv ℝ (energyFunctional a b f β ε h) (u n)).le_opNorm (u n)).trans
        (mul_le_mul_of_nonneg_right (abs_le.1 (hd_bd n)).2 (norm_nonneg _))
    have hεh : |(μ - 1) * ε * h (u n)| ≤ (μ - 1) * |ε| * ‖h‖ * ‖u n‖ := by
      have hh_le : |h (u n)| ≤ ‖h‖ * ‖u n‖ := Real.norm_eq_abs _ ▸ h.le_opNorm (u n)
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ μ - 1)]
      exact (mul_le_mul_of_nonneg_left hh_le (mul_nonneg (by linarith) (abs_nonneg ε))).trans_eq
        (by ring)
    have hJ_n : μ * energyFunctional a b f β ε h (u n) ≤ μ * B_J :=
      mul_le_mul_of_nonneg_left (abs_le.1 (hJ_bd n)).2 (by linarith)
    have hcomb : μ * energyFunctional a b f β ε h (u n) -
          fderiv ℝ (energyFunctional a b f β ε h) (u n) (u n) =
        (μ / 2 - 1) * ‖u n‖ ^ 2 - (μ * nonlinPotentialTerm a b f β (u n) -
          ∫ x : R4, f x ((toH2 (u n)).toL2CLM x) / ‖x‖ ^ β * (toH2 (u n)).toL2CLM x) -
          (μ - 1) * ε * h (u n) := by
      rw [energyFunctional_def, fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4,
        real_inner_self_eq_norm_sq]; ring
    linarith [hJ_n, (abs_le.1 hfd_le).1, (abs_le.1 hεh).2, hμ_int]
  let c₀ : ℝ := μ / 2 - 1; have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; linarith
  let R_u : ℝ := max 1 ((μ * B_J + (B_d + (μ - 1) * |ε| * ‖h‖)) / c₀)
  have hu_bd : ∀ n : ℕ, ‖u n‖ ≤ R_u := fun n ↦ by
    rcases le_or_gt ‖u n‖ 1 with hn1 | hn1
    · exact hn1.trans (le_max_left _ _)
    · have hmul : μ * B_J ≤ μ * B_J * ‖u n‖ :=
        le_mul_of_one_le_right (mul_nonneg (by linarith : 0 ≤ μ) hB_J) hn1.le
      have h1' : c₀ * ‖u n‖ ^ 2 ≤ (μ * B_J + (B_d + (μ - 1) * |ε| * ‖h‖)) * ‖u n‖ := by
        dsimp only [c₀]; linarith [hnorm_sq_le n]
      exact ((le_div_iff₀' hc₀_pos).2 (by nlinarith [show 0 < ‖u n‖ by linarith])).trans
        (le_max_right _ _)
  refine ⟨R_u, R_u ^ 2 + |ε| * ‖h‖ * R_u + B_d * R_u, le_trans zero_le_one (le_max_left _ _),
    hu_bd, fun n ↦ ?_⟩
  have hfd := fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4 ε h (u n) (u n)
  rw [real_inner_self_eq_norm_sq] at hfd
  have hfd_le : |fderiv ℝ (energyFunctional a b f β ε h) (u n) (u n)| ≤ B_d * R_u :=
    (Real.norm_eq_abs _ ▸ (fderiv ℝ (energyFunctional a b f β ε h) (u n)).le_opNorm (u n)).trans
      (mul_le_mul (abs_le.1 (hd_bd n)).2 (hu_bd n) (norm_nonneg _) hB_d)
  have hh_le : |ε * h (u n)| ≤ |ε| * ‖h‖ * R_u := by
    have h1' : |h (u n)| ≤ ‖h‖ * ‖u n‖ := by simpa only [Real.norm_eq_abs] using h.le_opNorm (u n)
    rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left (hu_bd n) (norm_nonneg h), abs_nonneg ε]
  have hnsq : ‖u n‖ ^ 2 ≤ R_u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu_bd n) 2
  linarith [(abs_le.1 hfd_le).1, (abs_le.1 hh_le).1]

private lemma ps_sq_sub_tendsto_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) {u : ℕ → EnergySpace a b} {u₀ : EnergySpace a b} {R_u : ℝ}
    (hu_bd : ∀ k, ‖u k‖ ≤ R_u) (hLq : ∀ {q : ℝ}, 1 ≤ q → Tendsto (fun k ↦
      ∫ x : R4, |((toH2 (u k)).toL2CLM x - (toH2 u₀).toL2CLM x)| ^ q) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x : R4, |((toH2 (u k)).toL2CLM x) ^ 2 -
      ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β) atTop (𝓝 0) := by
  let p : ℝ := subcritExp β; have hp1 : 1 < p := subcritExp_one_lt hβ4
  let p' : ℝ := p / (p - 1); have hconj : p.HolderConjugate p' := holderConjugate_of_one_lt hp1
  obtain ⟨Cp, hCp, hp_bd⟩ :=
    exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hp1.le (mul_subcritExp_lt_four hβ0 hβ4)
  let Bp : ℝ := (Cp * (R_u + ‖u₀‖) ^ p) ^ (1 / p)
  have hrhs : Tendsto (fun k ↦ Bp *
      (∫ x : R4, |(toH2 (u k)).toL2CLM x - (toH2 u₀).toL2CLM x| ^ p') ^ (1 / p')) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_zero (by positivity : 0 < 1 / p') (hLq hconj.symm.lt.le)).const_mul Bp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun _ ↦ integral_nonneg fun _ ↦ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) β))
    fun k ↦ ?_
  let wP := u k + u₀; let wM := u k - u₀
  have hP_ae := toH2_add_ae hab (u k) u₀; have hM_ae := toH2_sub_ae hab (u k) u₀
  obtain ⟨_, hcs⟩ := holder_mul_integrable_and_bound hconj
    (aestronglyMeasurable_div_norm_rpow (aestronglyMeasurable_toL2 wP) β)
    (aestronglyMeasurable_toL2 wM) ((hp_bd wP).1.congr (.of_forall fun x ↦ by
      dsimp only; rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]))
    (integrable_abs_rpow_of_one_le hab hconj.symm.lt.le wM)
  have hcs_eq : ∫ x : R4, |(toH2 wP).toL2CLM x / ‖x‖ ^ β * (toH2 wM).toL2CLM x| =
      ∫ x : R4, |((toH2 (u k)).toL2CLM x) ^ 2 - ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β :=
    integral_congr_ae (hP_ae.mp (hM_ae.mono fun x hmx hpx ↦ by
      dsimp only; rw [hpx, hmx, div_mul_eq_mul_div, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]; congr 2; ring))
  have hP_eq : ∫ x : R4, |(toH2 wP).toL2CLM x / ‖x‖ ^ β| ^ p =
      ∫ x : R4, (|(toH2 wP).toL2CLM x| / ‖x‖ ^ β) ^ p :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)])
  have hP_bd : ∫ x : R4, |(toH2 wP).toL2CLM x / ‖x‖ ^ β| ^ p ≤ Cp * (R_u + ‖u₀‖) ^ p :=
    hP_eq ▸ (hp_bd wP).2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      ((norm_add_le _ _).trans (add_le_add (hu_bd k) le_rfl)) (by positivity)) hCp.le)
  have hM_eq : ∫ x : R4, |(toH2 wM).toL2CLM x| ^ p' =
      ∫ x : R4, |(toH2 (u k)).toL2CLM x - (toH2 u₀).toL2CLM x| ^ p' :=
    integral_congr_ae (hM_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [← hcs_eq, ← hM_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hP_bd (by positivity))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))

private lemma ps_potential_tendsto_zero {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β : ℝ} (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (h2 : HypH2 f) (h3 : HypH3 f) (hβ0 : 0 ≤ β) (hβ4 : β < 4) {u : ℕ → EnergySpace a b}
    {u₀ : EnergySpace a b}
    (hf_int : ∀ k, Integrable (fun x : R4 ↦ ‖x‖ ^ (-β) * f x ((toH2 (u k)).toL2CLM x)) volume)
    (hf₀_int : Integrable (fun x : R4 ↦ ‖x‖ ^ (-β) * f x ((toH2 u₀).toL2CLM x)) volume)
    (hf_L1 : Tendsto (fun k ↦
      ∫ x : R4, |f x ((toH2 (u k)).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) atTop (𝓝 0))
    (hsq_L1 : Tendsto (fun k ↦ ∫ x : R4, |((toH2 (u k)).toL2CLM x) ^ 2 -
      ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume,
      Tendsto (fun k ↦ (toH2 (u k)).toL2CLM x) atTop (𝓝 ((toH2 u₀).toL2CLM x))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ ∫ x : R4, |potentialF f x ((toH2 (u (ψ k))).toL2CLM x) -
        potentialF f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ nonlinPotentialTerm a b f β (u (ψ k))) atTop
        (𝓝 (nonlinPotentialTerm a b f β u₀)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hpot_bd⟩ := potential_le_sq_add_abs_f h1 h3
  have hd_lim : Tendsto (fun k ↦ c₁ * (∫ x : R4, |((toH2 (u k)).toL2CLM x) ^ 2 -
      ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β) +
      c₂ * ∫ x : R4, |f x ((toH2 (u k)).toL2CLM x) -
        f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hsq_L1.const_mul c₁).add (hf_L1.const_mul c₂)
  obtain ⟨ψ, hψ_mono, hψ_bd⟩ := exists_strictMono_diag fun k m ↦ by
    obtain ⟨n, hn1, hn2⟩ := ((eventually_gt_atTop m).and
      (hd_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1))))).exists
    exact ⟨n, hn1, hn2⟩
  let d : ℕ → R4 → ℝ := fun k x ↦
    c₁ * (|((toH2 (u (ψ k))).toL2CLM x) ^ 2 - ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β) +
    c₂ * (|f x ((toH2 (u (ψ k))).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β)
  have hd_nn : ∀ k x, 0 ≤ d k x := fun _ _ ↦ by positivity
  have hφ_nn : ∀ x : R4, 0 ≤ ‖x‖ ^ (-β) := fun x ↦ Real.rpow_nonneg (norm_nonneg x) (-β)
  have hd₁_int : ∀ k, Integrable (fun x : R4 ↦
      |((toH2 (u (ψ k))).toL2CLM x) ^ 2 - ((toH2 u₀).toL2CLM x) ^ 2| / ‖x‖ ^ β) volume := fun k ↦
    ((integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 (u (ψ k)))).sub
      (integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 u₀))).abs.congr (.of_forall fun x ↦ by
        dsimp only [Pi.sub_apply]
        rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)])
  have hd₂_int : ∀ k, Integrable (fun x : R4 ↦
      |f x ((toH2 (u (ψ k))).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) volume := fun k ↦
    ((hf_int (ψ k)).sub hf₀_int).abs.congr (.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul, abs_of_nonneg (hφ_nn x),
        Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, mul_comm])
  have hd_le : ∀ k, ∫ x : R4, d k x ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [integral_add ((hd₁_int k).const_mul c₁) ((hd₂_int k).const_mul c₂),
      integral_const_mul, integral_const_mul]
    exact (hψ_bd k).le
  have hd_sum : Summable (fun k ↦ ∫ x : R4, d k x) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg (hd_nn k)) hd_le
      ((summable_geometric_two.comp_injective Nat.succ_injective).congr fun k ↦ by simp [one_div])
  have hd_int : ∀ k, Integrable (d k) volume := fun k ↦
    ((hd₁_int k).const_mul c₁).add ((hd₂_int k).const_mul c₂)
  obtain ⟨hG_sum_int, hae_G⟩ := integrable_tsum_nonneg hd_int hd_nn hd_sum
  let G : R4 → ℝ := fun x ↦ c₁ * (((toH2 u₀).toL2CLM x) ^ 2 / ‖x‖ ^ β) +
    c₂ * (|f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) +
    |potentialF f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β + ∑' k, d k x
  have hG_int : Integrable G volume :=
    ((((integrable_sq_div_norm_rpow hβ0 hβ4 (toH2 u₀)).const_mul c₁).add ((hf₀_int.abs.congr
      (.of_forall fun x ↦ by dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nn x),
        Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, mul_comm])).const_mul c₂)).add
      ((integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 u₀).abs.congr
        (.of_forall fun x ↦ by
          dsimp only; rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]))).add
      hG_sum_int
  let F_diff : ℕ → R4 → ℝ := fun k x ↦ |potentialF f x ((toH2 (u (ψ k))).toL2CLM x) -
    potentialF f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β
  have hF_meas : ∀ k, AEStronglyMeasurable (F_diff k) volume := fun k ↦
    aestronglyMeasurable_div_norm_rpow (continuous_abs.comp_aestronglyMeasurable
      (((continuous_uncurry_potentialF hf_cont).comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 _))).sub
        ((continuous_uncurry_potentialF hf_cont).comp_aestronglyMeasurable
          (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u₀))))) β
  have hF_L1 : Tendsto (fun k ↦ ∫ x : R4, F_diff k x) atTop (𝓝 0) := by
    refine (tendsto_integral_of_dominated_convergence (F := F_diff) G hF_meas
      hG_int (fun k ↦ ?_) ?_).trans_eq (congrArg 𝓝 (integral_zero _ ℝ (μ := volume)))
    · filter_upwards [hae_G] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))]
      have hsq : ((toH2 (u (ψ k))).toL2CLM x) ^ 2 ≤ ((toH2 u₀).toL2CLM x) ^ 2 +
          |((toH2 (u (ψ k))).toL2CLM x) ^ 2 - ((toH2 u₀).toL2CLM x) ^ 2| := by
        have h1' := abs_add_le (((toH2 u₀).toL2CLM x) ^ 2)
          (((toH2 (u (ψ k))).toL2CLM x) ^ 2 - ((toH2 u₀).toL2CLM x) ^ 2)
        rwa [add_sub_cancel, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)] at h1'
      have hf_t : |f x ((toH2 (u (ψ k))).toL2CLM x)| ≤ |f x ((toH2 u₀).toL2CLM x)| +
          |f x ((toH2 (u (ψ k))).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)| := by
        simpa only [add_sub_cancel] using abs_add_le (f x ((toH2 u₀).toL2CLM x))
          (f x ((toH2 (u (ψ k))).toL2CLM x) - f x ((toH2 u₀).toL2CLM x))
      have hF_sub : |potentialF f x ((toH2 (u (ψ k))).toL2CLM x) -
            potentialF f x ((toH2 u₀).toL2CLM x)| ≤
          potentialF f x ((toH2 (u (ψ k))).toL2CLM x) + |potentialF f x ((toH2 u₀).toL2CLM x)| :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (h2.potential_nonneg x _)])
      exact ((div_le_div_of_nonneg_right (hF_sub.trans (add_le_add ((hpot_bd x _).trans
        (add_le_add (mul_le_mul_of_nonneg_left hsq hc₁.le) (mul_le_mul_of_nonneg_left hf_t hc₂.le)))
        le_rfl)) (Real.rpow_nonneg (norm_nonneg x) β)).trans_eq (by dsimp only [d]; ring)).trans
        (add_le_add le_rfl (hx.le_tsum k fun j _ ↦ hd_nn j x))
    · filter_upwards [hae] with x hx
      have hFc : Continuous fun s ↦
          |potentialF f x s - potentialF f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β :=
        ((((continuous_uncurry_potentialF hf_cont).comp
          (continuous_const.prodMk continuous_id)).sub continuous_const).abs).div_const _
      simpa only [F_diff, Function.comp_def, sub_self, abs_zero, zero_div] using
        (hFc.tendsto _).comp (hx.comp hψ_mono.tendsto_atTop)
  refine ⟨ψ, hψ_mono, hF_L1, tendsto_iff_norm_sub_tendsto_zero.2 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_L1 (fun _ ↦ norm_nonneg _)
      fun k ↦ ?_⟩
  rw [nonlinPotentialTerm_def, nonlinPotentialTerm_def, Real.norm_eq_abs,
    ← integral_sub (integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 (u (ψ k)))
      (integrable_potentialF_div_norm_rpow hab hf_cont h1 hβ0 hβ4 u₀)]
  exact abs_integral_le_integral_abs.trans_eq (integral_congr_ae (.of_forall fun x ↦ by
    dsimp only [Pi.sub_apply]
    rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) β)]))

/-- **Lemma 3.7** (`dim4-2.tex` lines 934–986): every Palais–Smale sequence `(u_n)` for `J_ε` is
bounded in `E`, and along a subsequence converges weakly in `E`, strongly in `L^q(ℝ⁴)` for all
`q ≥ 1`, with `f(x, u_{σ k})/|x|^β` and `F(x, u_{σ k})/|x|^β` converging strongly in `L¹(ℝ⁴)` to
their limits at `u₀`, where `u₀` is a weak solution of eq. (1.14). -/
theorem lemma_3_7 {a b : R4 → ℝ} (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ} {α₀ β : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (h2 : HypH2 f) (h3 : HypH3 f)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (c : ℝ) (u : ℕ → EnergySpace a b)
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β ε h) c u) :
    ∃ (σ : ℕ → ℕ) (u₀ : EnergySpace a b), StrictMono σ ∧ Bornology.IsBounded (Set.range u) ∧
      (∀ v : EnergySpace a b, Tendsto (fun k ↦ ⟪u (σ k), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ)) ∧
      (∀ {q : ℝ}, 1 ≤ q → Tendsto (fun k ↦
        ∫ x : R4, |((toH2 (u (σ k))).toL2CLM x - (toH2 u₀).toL2CLM x)| ^ q) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦
        ∫ x : R4, |f x ((toH2 (u (σ k))).toL2CLM x) - f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ x : R4, |potentialF f x ((toH2 (u (σ k))).toL2CLM x) -
          potentialF f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ nonlinPotentialTerm a b f β (u (σ k))) atTop
        (𝓝 (nonlinPotentialTerm a b f β u₀)) ∧
      Tendsto (fun k ↦ h (u (σ k))) atTop (𝓝 (h u₀)) ∧ IsWeakSolution a b f β ε h u₀ := by
  obtain ⟨R_u, C_fu, _, hu_bd, hfu_bd⟩ := ps_energy_bound hab hf_cont h1 h2 hβ0 hβ4 ε h hps
  obtain ⟨u₀, φ₁, hφ₁_mono, hweak₁, hLq₁, hae₁⟩ := lemma_3_6_compact_embedding hab hu_bd
  let φ : R4 → ℝ := fun x ↦ ‖x‖ ^ (-β)
  have hφ_meas : Measurable φ := continuous_norm.measurable.pow_const (-β)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ Real.rpow_nonneg (norm_nonneg x) (-β)
  obtain ⟨_, _, hw1_bd⟩ := exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 le_rfl (by linarith)
  have hφ_int_energy : ∀ w : EnergySpace a b,
      Integrable (fun x : R4 ↦ φ x * (toH2 w).toL2CLM x) volume := fun w ↦
    (hw1_bd w).1.mono' (hφ_meas.aestronglyMeasurable.mul (aestronglyMeasurable_toL2 w))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x), Real.rpow_one]
        simp only [φ, Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, mul_comm]; rfl)
  have hdiff_L1 : Tendsto (fun k ↦
      ∫ x : R4, |φ x * (toH2 (u (φ₁ k))).toL2CLM x - φ x * (toH2 u₀).toL2CLM x|) atTop (𝓝 0) :=
    (tendsto_integral_abs_div_norm_rpow_zero
      (g := fun k x ↦ (toH2 (u (φ₁ k))).toL2CLM x - (toH2 u₀).toL2CLM x) hβ0 hβ4
      (fun k ↦ (aestronglyMeasurable_toL2 _).sub (aestronglyMeasurable_toL2 _))
      (fun {q} hq k ↦ (integrable_abs_rpow_of_one_le hab hq (u (φ₁ k) - u₀)).congr
        ((toH2_sub_ae hab (u (φ₁ k)) u₀).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]))
      hLq₁).2.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg (hφ_nn x)]
        simp only [φ, Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, mul_comm])
  have hφfu₀_int : Integrable (fun x : R4 ↦ φ x * f x ((toH2 u₀).toL2CLM x)) volume := by
    obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
    refine (((hw1_bd u₀).1.const_mul b₁).add ((integrable_abs_rpow_mul_exp_div_norm_rpow hab hβ0 hβ4
      h1.alpha_pos hγ u₀ u₀).1.const_mul b₂)).mono' (hφ_meas.aestronglyMeasurable.mul
      (hf_cont.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (aestronglyMeasurable_toL2 u₀)))) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x)]
      simp only [φ, Real.rpow_neg (norm_nonneg x), ← div_eq_inv_mul, Pi.add_apply, Real.rpow_one]
      exact (div_le_div_of_nonneg_right (hbd x _)
        (Real.rpow_nonneg (norm_nonneg x) β)).trans_eq (by ring))
  have hφfu_eq : ∀ (k : ℕ) (x : R4),
      φ x * |f x ((toH2 (u (φ₁ k))).toL2CLM x) * (toH2 (u (φ₁ k))).toL2CLM x| =
        f x ((toH2 (u (φ₁ k))).toL2CLM x) / ‖x‖ ^ β * (toH2 (u (φ₁ k))).toL2CLM x := fun k x ↦ by
    simp only [φ]; rw [abs_of_nonneg (by simpa only [mul_comm] using h2.mul_f_nonneg x _),
      Real.rpow_neg (norm_nonneg x), div_mul_eq_mul_div, ← div_eq_inv_mul]
  obtain ⟨φ₂, hφ₂_mono, hf_sub_int, hf_L1⟩ := lemma_3_5 hf_cont.measurable
    (.of_forall fun x ↦ hf_cont.comp (continuous_const.prodMk continuous_id))
    (hypH1_local_linear_bound h1) hφ_meas hφ_nn (fun k ↦ (Lp.stronglyMeasurable _).measurable)
    (Lp.stronglyMeasurable _).measurable hae₁ (hφ_int_energy u₀)
    (fun k ↦ hφ_int_energy (u (φ₁ k))) hdiff_L1 hφfu₀_int
    (fun k ↦ (integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4
      (u (φ₁ k)) (u (φ₁ k))).congr (.of_forall fun x ↦ (hφfu_eq k x).symm))
    fun k ↦ by rw [integral_congr_ae (.of_forall (hφfu_eq k))]; exact hfu_bd (φ₁ k)
  have hf_L1' : Tendsto (fun k ↦ ∫ x : R4, |f x ((toH2 (u (φ₁ (φ₂ k)))).toL2CLM x) -
      f x ((toH2 u₀).toL2CLM x)| / ‖x‖ ^ β) atTop (𝓝 0) :=
    hf_L1.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hφ_nn x)]
      simp only [φ, Real.rpow_neg (norm_nonneg x), div_eq_mul_inv, mul_comm])
  have hae₂ := hae₁.mono fun x hx ↦ hx.comp hφ₂_mono.tendsto_atTop
  obtain ⟨φ₃, hφ₃_mono, hF_L1, hpot_lim⟩ := ps_potential_tendsto_zero hab hf_cont h1 h2 h3 hβ0 hβ4
    hf_sub_int hφfu₀_int hf_L1' (ps_sq_sub_tendsto_zero hab hβ0 hβ4
      (fun k ↦ hu_bd (φ₁ (φ₂ k))) fun {q} hq ↦ (hLq₁ hq).comp hφ₂_mono.tendsto_atTop) hae₂
  let σ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hweak_σ : ∀ v : EnergySpace a b, Tendsto (fun k ↦ ⟪u (σ k), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) :=
    fun v ↦ (hweak₁ v).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  exact ⟨σ, u₀, hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono),
    isBounded_iff_forall_norm_le.2 ⟨R_u, by rintro _ ⟨n, rfl⟩; exact hu_bd n⟩,
    hweak_σ, fun {q} hq ↦ (hLq₁ hq).comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop,
    hf_L1'.comp hφ₃_mono.tendsto_atTop, hF_L1, hpot_lim, weak_dual_tendsto hab h hweak_σ,
    isWeakSolution_of_tendsto hab hf_cont h1 h2 hβ0 hβ4 ε h hweak_σ
      (hae₂.mono fun x hx ↦ hx.comp hφ₃_mono.tendsto_atTop)
      ((hps.comp_strictMono (hφ₁_mono.comp (hφ₂_mono.comp hφ₃_mono))).tendsto_fderiv)
      fun k ↦ hfu_bd (σ k)⟩

/-! ### Lemma 3.8, Lemma 3.9, and Lemma 3.10: Subcritical Palais–Smale and concentration -/

private lemma uniform_integral_of_tail {F : ℕ → R4 → ℝ} (hF_int : ∀ n, Integrable (F n) volume)
    (hF_nn : ∀ n x, 0 ≤ F n x) {N : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h_tail : ∀ n, N ≤ n → ∫ x : R4, F n x ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Integrable (F n) volume ∧ ∫ x : R4, F n x ≤ C := by
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range N, ∫ x : R4, F k x :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg (hF_nn k)
  refine ⟨C₀ + ∑ k ∈ Finset.range N, ∫ x : R4, F k x, add_pos_of_pos_of_nonneg hC₀ hS_nn,
    fun n ↦ ⟨hF_int n, ?_⟩⟩
  rcases le_or_gt N n with hn | hn
  · exact (h_tail n hn).trans (le_add_of_nonneg_right hS_nn)
  · exact (Finset.single_le_sum (f := fun k ↦ ∫ x : R4, F k x)
      (fun k _ ↦ integral_nonneg (hF_nn k)) (Finset.mem_range.2 hn)).trans
      (le_add_of_nonneg_left hC₀.le)

/-- **Lemma 3.8** (`dim4-2.tex` lines 1082–1105): if `‖u_n‖_E²` eventually stays below a threshold
`B < (32π² / α₀)(1 - β / 4)`, then `(e^{α₀ u_n²} - 1) / |x|^β` is uniformly bounded in
`L^q(ℝ⁴)` for some `q > 1` with `β q < 4`. -/
theorem lemma_3_8 {a b : R4 → ℝ} (hab : WeightAssumptions a b) {β α₀ : ℝ}
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (hα₀ : 0 < α₀) (u : ℕ → EnergySpace a b)
    (hsub : ∃ B : ℝ, B < 32 * π ^ 2 / α₀ * (1 - β / 4) ∧ ∀ᶠ n in atTop, ‖u n‖ ^ 2 ≤ B) :
    ∃ q : ℝ, 1 < q ∧ β * q < 4 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 (u n)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 (u n)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C := by
  obtain ⟨B, hB_lt, hBu_ev⟩ := hsub; let B' : ℝ := max B 0
  have hαB' : α₀ * B' < 32 * π ^ 2 * (1 - β / 4) := (lt_div_iff₀' hα₀).1 (by
    simpa only [div_mul_eq_mul_div] using max_lt hB_lt (mul_pos
      (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hα₀) (by linarith)))
  let δ : ℝ := 32 * π ^ 2 * (1 - β / 4) - α₀ * B'; have hδ : 0 < δ := sub_pos.2 hαB'
  let q : ℝ := 1 + min ((4 - β) / (2 * (β + 1))) (δ / (2 * (α₀ * B' + 8 * π ^ 2 * β + 1)))
  have hq1 : 1 < q := lt_add_of_pos_right 1 (lt_min (by positivity) (by positivity))
  have hβq : β * q < 4 := by
    have hq_sub1 : q - 1 ≤ (4 - β) / (2 * (β + 1)) := by
      dsimp only [q]; linarith [min_le_left ((4 - β) / (2 * (β + 1)))
        (δ / (2 * (α₀ * B' + 8 * π ^ 2 * β + 1)))]
    have h1 : (β + 1) * (q - 1) ≤ (4 - β) / 2 :=
      (mul_le_mul_of_nonneg_left hq_sub1 (by positivity)).trans_eq (by field_simp)
    nlinarith [hq1]
  have hcrit : α₀ * q * (Real.sqrt B') ^ 2 < 32 * π ^ 2 * (1 - β * q / 4) := by
    have hne : α₀ * B' + 8 * π ^ 2 * β + 1 ≠ 0 := by positivity
    have hq_sub2 : q - 1 ≤ δ / (2 * (α₀ * B' + 8 * π ^ 2 * β + 1)) := by
      dsimp only [q]; linarith [min_le_right ((4 - β) / (2 * (β + 1)))
        (δ / (2 * (α₀ * B' + 8 * π ^ 2 * β + 1)))]
    have hbd_q : (α₀ * B' + 8 * π ^ 2 * β) * (q - 1) ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : α₀ * B' + 8 * π ^ 2 * β ≤
        α₀ * B' + 8 * π ^ 2 * β + 1) (by linarith)).trans
        ((mul_le_mul_of_nonneg_left hq_sub2 (by positivity)).trans_eq (by field_simp [hne]))
    linarith [show 32 * π ^ 2 * (1 - β * q / 4) - α₀ * q * (Real.sqrt B') ^ 2 =
      δ - (α₀ * B' + 8 * π ^ 2 * β) * (q - 1) by
      rw [Real.sq_sqrt (le_max_right B 0)]; dsimp only [δ]; ring]
  obtain ⟨C₀, hC₀, htail⟩ := exists_energySpace_exp_div_norm_rpow_memLp_bound hab hβ0 hq1.le hβq
    hα₀ (Real.sqrt_nonneg B') hcrit
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBu_ev
  exact ⟨q, hq1, hβq, uniform_integral_of_tail
    (fun n ↦ integrable_exp_div_norm_rpow_rpow hβ0 hq1.le hβq hα₀ (toH2 (u n)))
    (fun _ _ ↦ Real.rpow_nonneg (div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (Real.rpow_nonneg (norm_nonneg _) β)) q)
    hC₀ (fun n hn ↦ (htail (u n) (Real.le_sqrt_of_sq_le ((hN n hn).trans (le_max_left B 0)))).2)⟩

private lemma lemma_3_9_linear_term_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {β s s' R Cs : ℝ} (hconj_s : s.HolderConjugate s') (hCs : 0 < Cs)
    (hs_bd : ∀ w : EnergySpace a b,
      Integrable (fun x : R4 ↦ (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s) volume ∧
      ∫ x : R4, (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s ≤ Cs * ‖w‖ ^ s)
    (u_k u₀ : EnergySpace a b) (hu_k : ‖u_k‖ ≤ R) : Integrable (fun x : R4 ↦
        (|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (u_k - u₀)).toL2CLM x|) volume ∧
      ∫ x : R4, (|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (u_k - u₀)).toL2CLM x| ≤
        (Cs * R ^ s) ^ (1 / s) *
          (∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') := by
  have hs_pos : 0 < s := zero_lt_one.trans hconj_s.lt; let wM := u_k - u₀
  have hT1_ab : ∀ x : R4, |(|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β)| =
      |(toH2 u_k).toL2CLM x| / ‖x‖ ^ β := fun x ↦
    abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg x) β))
  obtain ⟨hT1_mul, hT1_cs⟩ := holder_mul_integrable_and_bound hconj_s
    (aestronglyMeasurable_div_norm_rpow
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u_k)) β)
    (aestronglyMeasurable_toL2 wM) ((hs_bd u_k).1.congr (.of_forall fun x ↦ by
      dsimp only; rw [hT1_ab x])) (integrable_abs_rpow_of_one_le hab hconj_s.symm.lt.le wM)
  refine ⟨hT1_mul.abs.congr (.of_forall fun x ↦ by dsimp only; rw [abs_mul, hT1_ab x]), ?_⟩
  have hT1_norm : ∫ x : R4, |(|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β)| ^ s ≤ Cs * R ^ s := by
    simp_rw [hT1_ab]; exact (hs_bd u_k).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hu_k hs_pos.le) hCs.le)
  have heqL : ∫ x : R4, |(toH2 u_k).toL2CLM x| / ‖x‖ ^ β * |(toH2 wM).toL2CLM x| =
      ∫ x : R4, |(|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β) * (toH2 wM).toL2CLM x| :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_mul, hT1_ab x])
  have heqR : ∫ x : R4, |(toH2 wM).toL2CLM x| ^ s' =
      ∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s' :=
    integral_congr_ae ((toH2_sub_ae hab u_k u₀).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [heqL, ← heqR]
  exact hT1_cs.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hT1_norm (by positivity))
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))

private lemma lemma_3_9_exp_term_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {α₀ β γ q q' R Cu C_exp : ℝ} (hα₀ : 0 < α₀) (hγ : 1 ≤ γ)
    (hconj_q : q.HolderConjugate q') (hR : 0 ≤ R) (hCu : 0 < Cu)
    (hu_rpow_bd : ∀ w : EnergySpace a b,
      ∫ x : R4, |(toH2 w).toL2CLM x| ^ (2 * γ * q') ≤ Cu * ‖w‖ ^ (2 * γ * q'))
    (u_k u₀ : EnergySpace a b) (hu_k : ‖u_k‖ ≤ R) (hexp_bd : Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C_exp) :
    Integrable (fun x : R4 ↦ |(toH2 u_k).toL2CLM x| ^ γ * |(toH2 (u_k - u₀)).toL2CLM x| *
        ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) volume ∧
      ∫ x : R4, |(toH2 u_k).toL2CLM x| ^ γ * |(toH2 (u_k - u₀)).toL2CLM x| *
          ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ≤
        ((Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)) *
          (∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q')) := by
  have hq_pos : 0 < q := zero_lt_one.trans hconj_q.lt
  have hq'1 : 1 < q' := hconj_q.symm.lt; have hq'_pos : 0 < q' := zero_lt_one.trans hq'1
  have h2_conj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  let wM := u_k - u₀
  let g₁ : R4 → ℝ := fun x ↦ |(toH2 u_k).toL2CLM x| ^ γ * |(toH2 wM).toL2CLM x|
  let g₂ : R4 → ℝ := fun x ↦ (Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β
  have hg₂_nn : ∀ x : R4, 0 ≤ g₂ x := fun x ↦ div_nonneg
    (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg x) β)
  have hrpow2 : ∀ (y r : ℝ), 0 ≤ y → |y ^ r| ^ (2 : ℝ) = y ^ (2 * r) := fun y r hy ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg hy _), ← Real.rpow_mul hy, mul_comm r 2]
  have hg₁_pow : ∀ x : R4, |g₁ x| ^ q' =
      |(toH2 u_k).toL2CLM x| ^ (γ * q') * |(toH2 wM).toL2CLM x| ^ q' := fun x ↦ by
    dsimp only [g₁]; rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (abs_nonneg _)), Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _),
      ← Real.rpow_mul (abs_nonneg _)]
  obtain ⟨hcs2_int, hcs2⟩ := holder_mul_integrable_and_bound h2_conj
    ((continuous_abs.rpow_const fun _ ↦ Or.inr
      (by positivity : 0 ≤ γ * q')).comp_aestronglyMeasurable (aestronglyMeasurable_toL2 u_k))
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity : 0 ≤ q')).comp_aestronglyMeasurable
      (aestronglyMeasurable_toL2 wM))
    ((integrable_abs_rpow_of_one_le hab (by nlinarith : 1 ≤ 2 * γ * q') u_k).congr
      (.of_forall fun x ↦ by dsimp only; rw [hrpow2 _ _ (abs_nonneg _), ← mul_assoc]))
    ((integrable_abs_rpow_of_one_le hab (by linarith : 1 ≤ 2 * q') wM).congr
      (.of_forall fun x ↦ by dsimp only; rw [hrpow2 _ _ (abs_nonneg _)]))
  obtain ⟨hT2_mul, hT2_cs⟩ := holder_mul_integrable_and_bound hconj_q.symm
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ γ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_toL2 u_k)).mul
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_toL2 wM)))
    (aestronglyMeasurable_exp_div_norm_rpow α₀ β u_k)
    (hcs2_int.congr (.of_forall fun x ↦ (hg₁_pow x).symm))
    (hexp_bd.1.congr (.of_forall fun x ↦ by dsimp only [g₂]; rw [abs_of_nonneg (hg₂_nn x)]))
  refine ⟨hT2_mul, ?_⟩
  let I_diff : ℝ := ∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')
  have hI_nn : 0 ≤ I_diff := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heqA : ∫ x : R4, |(|(toH2 u_k).toL2CLM x| ^ (γ * q'))| ^ (2 : ℝ) ≤
      Cu * R ^ (2 * γ * q') := by
    simp_rw [hrpow2 _ _ (abs_nonneg _), ← mul_assoc]; exact (hu_rpow_bd u_k).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hu_k (by positivity)) hCu.le)
  have heqB : ∫ x : R4, |(|(toH2 wM).toL2CLM x| ^ q')| ^ (2 : ℝ) = I_diff :=
    integral_congr_ae ((toH2_sub_ae hab u_k u₀).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hrpow2 _ _ (abs_nonneg _), hx])
  have heqL : ∫ x : R4, |g₁ x| ^ q' =
      ∫ x : R4, |(|(toH2 u_k).toL2CLM x| ^ (γ * q') * |(toH2 wM).toL2CLM x| ^ q')| :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hg₁_pow x, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))])
  have hcs2_abs :
      ∫ x : R4, |g₁ x| ^ q' ≤ (Cu * R ^ (2 * γ * q')) ^ (1 / 2 : ℝ) * I_diff ^ (1 / 2 : ℝ) := by
    rw [heqL, ← heqB]; exact hcs2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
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
    rw [heq2]; exact Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hg₂_nn x) q)
      hexp_bd.2 (by positivity : 0 ≤ 1 / q)
  have heq_mul : ∫ x : R4, |g₁ x * g₂ x| = ∫ x : R4, g₁ x * g₂ x := integral_congr_ae
    (.of_forall fun x ↦ abs_of_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) (hg₂_nn x)))
  rw [← heq_mul]
  exact (hT2_cs.trans (mul_le_mul hT2_left hT2_right (Real.rpow_nonneg (integral_nonneg fun _ ↦
    Real.rpow_nonneg (abs_nonneg _) _) _) (by positivity [hI_nn]))).trans_eq (by ring)

private lemma lemma_3_9_mul_sub_bound {a b : R4 → ℝ} (hab : WeightAssumptions a b)
    {f : R4 → ℝ → ℝ} {α₀ β b₁ b₂ γ s s' q q' R Cs Cu C_exp : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀) (hβ0 : 0 ≤ β) (hβ4 : β < 4)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hγ : 1 ≤ γ)
    (hbd : ∀ x s, |f x s| ≤ b₁ * |s| + b₂ * |s| ^ γ * (Real.exp (α₀ * s ^ 2) - 1))
    (hconj_s : s.HolderConjugate s') (hconj_q : q.HolderConjugate q')
    (hR : 0 ≤ R) (hCs : 0 < Cs) (hCu : 0 < Cu) (hs_bd : ∀ w : EnergySpace a b,
      Integrable (fun x : R4 ↦ (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s) volume ∧
      ∫ x : R4, (|(toH2 w).toL2CLM x| / ‖x‖ ^ β) ^ s ≤ Cs * ‖w‖ ^ s)
    (hu_rpow_bd : ∀ w : EnergySpace a b,
      ∫ x : R4, |(toH2 w).toL2CLM x| ^ (2 * γ * q') ≤ Cu * ‖w‖ ^ (2 * γ * q'))
    (u_k u₀ : EnergySpace a b) (hu_k : ‖u_k‖ ≤ R) (hexp_bd : Integrable (fun x : R4 ↦
        ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q) volume ∧
      ∫ x : R4, ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) ^ q ≤ C_exp) :
    |∫ x : R4, f x ((toH2 u_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (u_k - u₀)).toL2CLM x| ≤
      b₁ * (Cs * R ^ s) ^ (1 / s) *
        (∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') +
      b₂ * ((Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)) *
        (∫ x : R4, |(toH2 u_k).toL2CLM x - (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q')) := by
  obtain ⟨hT1_int, hT1_bd⟩ := lemma_3_9_linear_term_bound hab hconj_s hCs hs_bd u_k u₀ hu_k
  obtain ⟨hT2_int, hT2_bd⟩ := lemma_3_9_exp_term_bound hab h1.alpha_pos hγ hconj_q hR hCu
    hu_rpow_bd u_k u₀ hu_k hexp_bd
  have hpt : ∀ x : R4, |f x ((toH2 u_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (u_k - u₀)).toL2CLM x| ≤
      b₁ * ((|(toH2 u_k).toL2CLM x| / ‖x‖ ^ β) * |(toH2 (u_k - u₀)).toL2CLM x|) +
        b₂ * (|(toH2 u_k).toL2CLM x| ^ γ * |(toH2 (u_k - u₀)).toL2CLM x| *
          ((Real.exp (α₀ * ((toH2 u_k).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)) := fun x ↦ by
    have hxβ : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg x) β
    rw [abs_mul, abs_div, abs_of_nonneg hxβ]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbd x _) hxβ)
      (abs_nonneg _)).trans_eq (by ring)
  have hmono := integral_mono (integrable_f_div_norm_rpow_mul hab hf_cont h1 hβ0 hβ4 u_k
    (u_k - u₀)).abs ((hT1_int.const_mul b₁).add (hT2_int.const_mul b₂)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hT1_int.const_mul b₁) (hT2_int.const_mul b₂),
    integral_const_mul, integral_const_mul] at hmono
  linarith [abs_integral_le_integral_abs (μ := (volume : Measure R4)) (f := fun x : R4 ↦
    f x ((toH2 u_k).toL2CLM x) / ‖x‖ ^ β * (toH2 (u_k - u₀)).toL2CLM x),
    mul_le_mul_of_nonneg_left hT1_bd hb₁.le, mul_le_mul_of_nonneg_left hT2_bd hb₂.le]

/-- **Lemma 3.9** (`dim4-2.tex` lines 1108–1148): a Palais–Smale sequence `(u_n)` for `J_ε` with
`lim inf_{n → ∞} ‖u_n‖_E² < (32π² / α₀)(1 - β / 4)` has a strongly convergent subsequence in `E`
to a weak solution of eq. (1.14). -/
theorem lemma_3_9 {a b : R4 → ℝ} (hab : WeightAssumptions a b) {f : R4 → ℝ → ℝ} {α₀ β : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (h1 : HypH1 f α₀)
    (hβ0 : 0 ≤ β) (hβ4 : β < 4) (ε : ℝ) (h : StrongDual ℝ (EnergySpace a b))
    (c : ℝ) (u : ℕ → EnergySpace a b)
    (hps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional a b f β ε h) c u)
    (hsub : ∃ B : ℝ, B < 32 * π ^ 2 / α₀ * (1 - β / 4) ∧ ∃ᶠ n in atTop, ‖u n‖ ^ 2 ≤ B) :
    ∃ (σ : ℕ → ℕ) (u₀ : EnergySpace a b), StrictMono σ ∧
      Tendsto (fun k ↦ u (σ k)) atTop (𝓝 u₀) ∧ IsWeakSolution a b f β ε h u₀ := by
  obtain ⟨B, hB_lt, hB_freq⟩ := hsub
  obtain ⟨φ₁, hφ₁_mono, hφ₁_le⟩ := Filter.extraction_of_frequently_atTop hB_freq
  let R : ℝ := Real.sqrt (max B 0)
  have huφ₁_bd : ∀ k : ℕ, ‖u (φ₁ k)‖ ≤ R := fun k ↦
    Real.le_sqrt_of_sq_le ((hφ₁_le k).trans (le_max_left B 0))
  obtain ⟨u₀, φ₂, hφ₂_mono, hweak, hLq, _⟩ := lemma_3_6_compact_embedding hab huφ₁_bd
  let σ : ℕ → ℕ := φ₁ ∘ φ₂; have hσ_mono : StrictMono σ := hφ₁_mono.comp hφ₂_mono
  have hweak_σ : ∀ v : EnergySpace a b,
      Tendsto (fun k ↦ ⟪u (σ k), v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := hweak
  have hLq_σ : ∀ {r : ℝ}, 1 ≤ r → Tendsto (fun k ↦
      ∫ x : R4, |((toH2 (u (σ k))).toL2CLM x - (toH2 u₀).toL2CLM x)| ^ r) atTop (𝓝 0) := hLq
  obtain ⟨q, hq1, _, C_exp, _, hexp_bd⟩ := lemma_3_8 hab hβ0 hβ4 h1.alpha_pos
    (fun k ↦ u (σ k)) ⟨B, hB_lt, .of_forall fun k ↦ hφ₁_le (φ₂ k)⟩
  obtain ⟨b₁, b₂, γ, hb₁, hb₂, hγ, hbd⟩ := h1.growth
  let s : ℝ := subcritExp β; have hs1 : 1 < s := subcritExp_one_lt hβ4
  let s' : ℝ := s / (s - 1); have hconj_s : s.HolderConjugate s' := holderConjugate_of_one_lt hs1
  obtain ⟨Cs, hCs, hs_bd⟩ :=
    exists_energySpace_div_norm_rpow_rpow_bound hab hβ0 hs1.le (mul_subcritExp_lt_four hβ0 hβ4)
  let q' : ℝ := q / (q - 1); have hconj_q : q.HolderConjugate q' := holderConjugate_of_one_lt hq1
  have hq'1 : 1 < q' := hconj_q.symm.lt
  obtain ⟨Cu, hCu, hu_rpow_bd⟩ :=
    exists_energySpace_integral_abs_rpow_le_of_one_le hab (by nlinarith : 1 ≤ 2 * γ * q')
  let Bs : ℝ := (Cs * R ^ s) ^ (1 / s)
  let Bu : ℝ := (Cu * R ^ (2 * γ * q')) ^ (1 / (2 * q')) * C_exp ^ (1 / q)
  have hlim_int : Tendsto (fun k ↦ ∫ x : R4,
      f x ((toH2 (u (σ k))).toL2CLM x) / ‖x‖ ^ β * (toH2 (u (σ k) - u₀)).toL2CLM x)
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦
        b₁ * Bs * (∫ x : R4, |(toH2 (u (σ k))).toL2CLM x - (toH2 u₀).toL2CLM x| ^ s') ^ (1 / s') +
        b₂ * Bu * (∫ x : R4, |(toH2 (u (σ k))).toL2CLM x -
          (toH2 u₀).toL2CLM x| ^ (2 * q')) ^ (1 / (2 * q'))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_rpow_zero (by positivity : 0 < 1 / s') (hLq_σ hconj_s.symm.lt.le)).const_mul
          (b₁ * Bs)).add ((tendsto_rpow_zero (by positivity : 0 < 1 / (2 * q'))
          (hLq_σ (by linarith))).const_mul (b₂ * Bu))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hrhs (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs]
    exact lemma_3_9_mul_sub_bound hab hf_cont h1 hβ0 hβ4 hb₁ hb₂ hγ hbd hconj_s hconj_q
      (Real.sqrt_nonneg _) hCs hCu hs_bd hu_rpow_bd (u (σ k)) u₀ (huφ₁_bd (φ₂ k)) (hexp_bd k)
  have hfd_diff : Tendsto (fun k ↦
      fderiv ℝ (energyFunctional a b f β ε h) (u (σ k)) (u (σ k) - u₀)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [Function.comp_def, zero_mul] using
        (hps.comp_strictMono hσ_mono).tendsto_norm_fderiv.mul_const (R + ‖u₀‖))
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs]
    exact (Real.norm_eq_abs _ ▸ (fderiv ℝ (energyFunctional a b f β ε h) (u (σ k))).le_opNorm
      (u (σ k) - u₀)).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (huφ₁_bd (φ₂ k)) le_rfl)) (norm_nonneg _))
  have hh_diff : Tendsto (fun k ↦ ε * h (u (σ k) - u₀)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self, mul_zero] using
      ((weak_dual_tendsto hab h hweak_σ).sub (tendsto_const_nhds (x := h u₀))).const_mul ε
  have hinn_diff : Tendsto (fun k ↦ ⟪u₀, u (σ k) - u₀⟫_ℝ) atTop (𝓝 0) :=
    (by simpa only [sub_self] using (hweak_σ u₀).sub (tendsto_const_nhds (x := ⟪u₀, u₀⟫_ℝ)) :
      Tendsto (fun k ↦ ⟪u (σ k), u₀⟫_ℝ - ⟪u₀, u₀⟫_ℝ) atTop (𝓝 0)).congr fun k ↦ by
      rw [inner_sub_right]; congr 1; exact real_inner_comm _ _
  have hnorm_sq : Tendsto (fun k ↦ ‖u (σ k) - u₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [show ∀ k, ‖u (σ k) - u₀‖ ^ 2 =
        fderiv ℝ (energyFunctional a b f β ε h) (u (σ k)) (u (σ k) - u₀) +
        (∫ x : R4, f x ((toH2 (u (σ k))).toL2CLM x) / ‖x‖ ^ β * (toH2 (u (σ k) - u₀)).toL2CLM x) +
        ε * h (u (σ k) - u₀) - ⟪u₀, u (σ k) - u₀⟫_ℝ from fun k ↦ by
      rw [fderiv_energyFunctional_apply hab hf_cont h1 hβ0 hβ4, ← real_inner_self_eq_norm_sq,
        inner_sub_left]; ring]
    simpa only [add_zero, sub_zero] using ((hfd_diff.add hlim_int).add hh_diff).sub hinn_diff
  have hu_lim : Tendsto (fun k ↦ u (σ k)) atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  exact ⟨σ, u₀, hσ_mono, hu_lim, (fderiv_eq_zero_iff_isWeakSolution hab hf_cont h1 hβ0 hβ4 ε h u₀).1
    (tendsto_nhds_unique (((contDiff_energyFunctional hab hf_cont h1 hβ0 hβ4 ε h).continuous_fderiv
      one_ne_zero).tendsto u₀ |>.comp hu_lim) (hps.comp_strictMono hσ_mono).tendsto_fderiv)⟩

/-- **Lemma 3.10** (`dim4-2.tex` lines 1186–1222): concentration-compactness exponential uniform
bound on the unit sphere of `E`. If `‖w_n‖_E = 1`, `w_n ⇀ w₀` weakly in `E`, and `p > 0`
satisfies `p (1 - ‖w₀‖_E²) < 1`, then `∫ (e^{32π²(1 - β/4) p w_n²} - 1) / |x|^β dx` is
uniformly bounded. -/
theorem lemma_3_10 {a b : R4 → ℝ} (hab : WeightAssumptions a b) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ4 : β < 4) (w : ℕ → EnergySpace a b) (w₀ : EnergySpace a b) (hw_norm : ∀ n, ‖w n‖ = 1)
    (hw_weak : ∀ v : EnergySpace a b, Tendsto (fun n ↦ ⟪w n, v⟫_ℝ) atTop (𝓝 ⟪w₀, v⟫_ℝ))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : p * (1 - ‖w₀‖ ^ 2) < 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun x : R4 ↦
        (Real.exp (32 * π ^ 2 * (1 - β / 4) * p * ((toH2 (w n)).toL2CLM x) ^ 2) - 1) /
          ‖x‖ ^ β) volume ∧
      ∫ x : R4, (Real.exp (32 * π ^ 2 * (1 - β / 4) * p * ((toH2 (w n)).toL2CLM x) ^ 2) - 1) /
          ‖x‖ ^ β ≤ C := by
  have hdiff_sq : Tendsto (fun n ↦ ‖w n - w₀‖ ^ 2) atTop (𝓝 (1 - ‖w₀‖ ^ 2)) := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hw_weak w₀).const_mul 2)).add
      (tendsto_const_nhds (x := ‖w₀‖ ^ 2))
    rw [real_inner_self_eq_norm_sq, show 1 - 2 * ‖w₀‖ ^ 2 + ‖w₀‖ ^ 2 = 1 - ‖w₀‖ ^ 2 by ring] at hlim
    exact hlim.congr fun n ↦ by rw [norm_sub_sq_real, hw_norm n, one_pow]
  have hm_nn : 0 ≤ 1 - ‖w₀‖ ^ 2 := ge_of_tendsto hdiff_sq (.of_forall fun _ ↦ sq_nonneg _)
  let m : ℝ := p * (1 - ‖w₀‖ ^ 2); let R_sq : ℝ := (1 - ‖w₀‖ ^ 2) + (1 - m) / (4 * p)
  have hR_sq_gt : 1 - ‖w₀‖ ^ 2 < R_sq := by
    dsimp only [R_sq]; linarith [show 0 < (1 - m) / (4 * p) by positivity]
  have hR_sq_pos : 0 < R_sq := hm_nn.trans_lt hR_sq_gt
  let t : ℝ := p * R_sq; have ht_pos : 0 < t := mul_pos hp0 hR_sq_pos
  have ht_eq : t = (1 + 3 * m) / 4 := by dsimp only [t, R_sq, m]; field_simp; ring
  let θ : ℝ := 1 / t; have hθ1 : 1 < θ := (one_lt_div ht_pos).2 (by rw [ht_eq]; linarith)
  let q : ℝ := 1 + (θ - 1) / 3
  have hq1 : 1 < q := lt_add_of_pos_right 1 (div_pos (sub_pos.2 hθ1) (by norm_num))
  have hqθ : q < θ := by dsimp only [q]; linarith
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  let q' : ℝ := q / (q - 1); have hconj : q.HolderConjugate q' := holderConjugate_of_one_lt hq1
  have hq'_pos : 0 < q' := zero_lt_one.trans hconj.symm.lt; let δ : ℝ := (θ / q - 1) / 2
  have hδ_pos : 0 < δ := by have : 1 < θ / q := (one_lt_div hq_pos).2 hqθ; dsimp only [δ]; linarith
  have hqt_lt : q * (1 + δ) * t < 1 := by
    have hqt1 : q * t < 1 := (mul_lt_mul_of_pos_right hqθ ht_pos).trans_eq
      (by dsimp only [θ]; rw [one_div_mul_cancel ht_pos.ne'])
    linarith [show q * (1 + δ) * t = (q * t + 1) / 2 by
      dsimp only [δ, θ]; field_simp [hq_pos.ne', ht_pos.ne']; ring]
  let A₀ : ℝ := 32 * π ^ 2 * (1 - β / 4)
  have hA₀ : 0 < A₀ := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (by linarith)
  let α₁ : ℝ := A₀ * (q * p * (1 + δ)); let α₂ : ℝ := A₀ * (q' * p * (1 + δ⁻¹))
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hcrit : α₁ * (Real.sqrt R_sq) ^ 2 < 32 * π ^ 2 * (1 - β / 4) := by
    rw [Real.sq_sqrt hR_sq_pos.le,
      show α₁ * R_sq = A₀ * (q * (1 + δ) * t) by dsimp only [α₁, t]; ring]
    exact (mul_lt_mul_of_pos_left hqt_lt hA₀).trans_eq (mul_one A₀)
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    exists_energySpace_exp_div_norm_rpow_bound hab hβ0 hβ4 hα₁ (Real.sqrt_nonneg R_sq) hcrit
  have hw₀_int := theorem_1_1_integrable hβ0 hβ4 hα₂ (toH2 w₀)
  let C₂ : ℝ := ∫ x : R4, (Real.exp (α₂ * ((toH2 w₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β
  have hC₂_nn : 0 ≤ C₂ := integral_nonneg fun _ ↦ div_nonneg
    (sub_nonneg.2 (Real.one_le_exp (by positivity))) (Real.rpow_nonneg (norm_nonneg _) β)
  obtain ⟨N, hN⟩ := (hdiff_sq.eventually (gt_mem_nhds hR_sq_gt)).exists_forall_of_atTop
  refine uniform_integral_of_tail
    (fun n ↦ theorem_1_1_integrable hβ0 hβ4 (mul_pos hA₀ hp0) (toH2 (w n)))
    (fun _ _ ↦ div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (Real.rpow_nonneg (norm_nonneg _) β))
    (N := N) (C₀ := (1 / q) * C₁ + (1 / q') * C₂)
    (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hC₁) (mul_nonneg (by positivity) hC₂_nn))
    fun n hn ↦ ?_
  let v : EnergySpace a b := w n - w₀
  have hv_bd := hbd₁ v (Real.le_sqrt_of_sq_le (hN n hn).le)
  have hw_ae : ((toH2 (w n)).toL2CLM : R4 → ℝ) =ᵐ[volume]
      fun x ↦ (toH2 v).toL2CLM x + (toH2 w₀).toL2CLM x := by
    rw [← sub_add_cancel (w n) w₀]; exact toH2_add_ae hab v w₀
  have hpt : (fun x : R4 ↦ (Real.exp (A₀ * p * ((toH2 (w n)).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β)
      ≤ᵐ[volume] fun x : R4 ↦
        (1 / q) * ((Real.exp (α₁ * ((toH2 v).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) +
        (1 / q') * ((Real.exp (α₂ * ((toH2 w₀).toL2CLM x) ^ 2) - 1) / ‖x‖ ^ β) := by
    filter_upwards [hw_ae] with x hwx; rw [hwx]
    let a := (toH2 v).toL2CLM x; let b₀ := (toH2 w₀).toL2CLM x
    have hsq : (a + b₀) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b₀ ^ 2 := by
      have : 0 ≤ (δ * a - b₀) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ_pos.le
      linarith [show (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b₀ ^ 2 - (a + b₀) ^ 2 = (δ * a - b₀) ^ 2 / δ by
        field_simp; ring]
    let X : ℝ := A₀ * p * (1 + δ) * a ^ 2; let Y : ℝ := A₀ * p * (1 + δ⁻¹) * b₀ ^ 2
    have hexp_le : Real.exp (A₀ * p * (a + b₀) ^ 2) ≤ Real.exp X * Real.exp Y := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2
        ((mul_le_mul_of_nonneg_left hsq (mul_pos hA₀ hp0).le).trans_eq (by dsimp only [X, Y]; ring))
    have hyoung := Real.young_inequality (Real.exp X) (Real.exp Y) hconj
    rw [abs_of_pos (Real.exp_pos X), abs_of_pos (Real.exp_pos Y),
      ← Real.exp_mul, ← Real.exp_mul, show X * q = α₁ * a ^ 2 by dsimp only [X, α₁]; ring,
      show Y * q' = α₂ * b₀ ^ 2 by dsimp only [Y, α₂]; ring,
      div_eq_mul_inv, div_eq_mul_inv] at hyoung
    have hinv1 : 1 / q + 1 / q' = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
    have hexp_sub : Real.exp (A₀ * p * (a + b₀) ^ 2) - 1 ≤
        (1 / q) * (Real.exp (α₁ * a ^ 2) - 1) + (1 / q') * (Real.exp (α₂ * b₀ ^ 2) - 1) := by
      have hid : (1 / q) * (Real.exp (α₁ * a ^ 2) - 1) + (1 / q') * (Real.exp (α₂ * b₀ ^ 2) - 1) +
          (1 / q + 1 / q') = Real.exp (α₁ * a ^ 2) * q⁻¹ + Real.exp (α₂ * b₀ ^ 2) * q'⁻¹ := by
        simp only [one_div]; ring
      linarith [hexp_le.trans hyoung, hinv1]
    exact (div_le_div_of_nonneg_right hexp_sub
      (Real.rpow_nonneg (norm_nonneg x) β)).trans_eq (by ring)
  have hmono := integral_mono_ae (theorem_1_1_integrable hβ0 hβ4 (mul_pos hA₀ hp0) (toH2 (w n)))
    ((hv_bd.1.const_mul (1 / q)).add (hw₀_int.const_mul (1 / q'))) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hv_bd.1.const_mul (1 / q)) (hw₀_int.const_mul (1 / q')),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono.trans (add_le_add (mul_le_mul_of_nonneg_left hv_bd.2 (by positivity)) le_rfl)

end Papers.arxiv_1105_1528

end
