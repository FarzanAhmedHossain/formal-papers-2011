module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Chatterjee, Peter Hokayem,
   Federico Ramponi, John Lygeros, "On mean-square boundedness of stochastic linear systems with
   quantized observations", arXiv:1103.4959 (v2), https://arxiv.org/abs/1103.4959. Original
   paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1103_4959.QuantizerGeometry
public import Papers.arxiv_1103_4959.QuantizedControl
public import PaperLib.Probability.Martingale.PemantleRosenthal
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Mean-Square Boundedness of Stochastic Linear Systems with Quantized Observations

Formalization of the main mean-square boundedness theorem and its supporting stochastic drift,
fourth-moment increment, all-time interpolation, similarity-transformation, and planar rotation
example results from Chatterjee, Hokayem, Ramponi, and Lygeros (`arXiv:1103.4959v2`):

1. **Standing noise assumption (`IsStochasticNoiseSequence`)**: mutual independence, zero mean,
   and uniform fourth-moment bound
   $\sup_{s \in \mathbb{N}} \mathbb{E}[\|w_s\|_2^4] \le C_4 < \infty$.
2. **Pemantle–Rosenthal uniform $L^2$ proposition (`pemantle_rosenthal_mean_square_bound`)**:
   restatement of Proposition 3 (Pemantle–Rosenthal 1999, Theorem 1) via
   `ProbabilityTheory.integral_sq_le_pemantleRosenthalBound_of_natural`.
3. **Subsampled drift and fourth-moment estimates**: negative conditional drift of
   $\|x_{\kappa t}\|_2$ outside $J = \max\{\|x_0\|_2, r\}$ and uniform conditional fourth-moment
   bound for $|\|x_{\kappa(t+1)}\|_2 - \|x_{\kappa t}\|_2|^4$ with respect to the natural
   filtration.
4. **Main theorem (`mean_square_bounded_of_orthogonal_bddOnBall`,
   `mean_square_bounded_of_orthogonal`)**: uniform control magnitude bound $\|u_s\|_2 \le U_{\max}$
   and uniform mean-square state bound $\sup_{s \in \mathbb{N}} \mathbb{E}[\|x_s\|_2^2] \le \gamma'$
   across all time steps $s \in \mathbb{N}$.
5. **Similarity-transformed Lyapunov-stable system
   (`mean_square_bounded_of_lyapunovStable_conj`)** and **Section 3 concrete planar example
   (`mean_square_bounded_example_sec3`)**.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1103_4959

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Standing Noise Assumption and Pemantle–Rosenthal Proposition -/

section StandingAssumptions

/-- Standing stochastic disturbance assumption (Assumption 1, item 3):
$(w_s)_{s \in \mathbb{N}}$ is a measurable, mutually independent, integrable, zero-mean sequence in
$\mathbb{R}^d$ with uniformly bounded fourth moments $\mathbb{E}[\|w_s\|_2^4] \le C_4$. -/
structure IsStochasticNoiseSequence {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (C₄ : ℝ) : Prop where
  measurable : ∀ s, Measurable (w s)
  indep : ProbabilityTheory.iIndepFun w P
  integrable : ∀ s, Integrable (w s) P
  mean_zero : ∀ s, ∫ ω, w s ω ∂P = 0
  integrable_norm_pow_four : ∀ s, Integrable (fun ω ↦ ‖w s ω‖ ^ 4) P
  fourth_moment_le : ∀ s, ∫ ω, ‖w s ω‖ ^ 4 ∂P ≤ C₄
  bound_nonneg : 0 ≤ C₄

/-- **Proposition 3** (Pemantle–Rosenthal 1999, Theorem 1): a nonnegative
$(\mathcal{F}_t)$-adapted process $(\xi_t)_{t \in \mathbb{N}}$ with $\xi_0 \le J$, negative
conditional drift $\mathbb{E}[\xi_{t+1} - \xi_t \mid \mathcal{F}_t] \le -b$ on $\{\xi_t > J\}$
($b > 0$), and conditional fourth-moment increments bounded by $M$ given $(\xi_0, \dots, \xi_t)$
satisfies $\sup_{t \in \mathbb{N}} \mathbb{E}[\xi_t^2] \le \gamma$ for a constant $\gamma > 0$. -/
theorem pemantle_rosenthal_mean_square_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {ξ : ℕ → Ω → ℝ} {b J M : ℝ}
    (hb : 0 < b)
    (hξ_nonneg : ∀ t ω, 0 ≤ ξ t ω)
    (hξ_adapt : Adapted ℱ (fun t ↦ ξ t))
    (hξ₀ : ∀ ω, ξ 0 ω ≤ J)
    (hξ_int4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P)
    (hdrift : ∀ t, ∀ᵐ ω ∂P, J < ξ t ω →
      P[fun ω' ↦ ξ (t + 1) ω' - ξ t ω' | ℱ t] ω ≤ -b)
    (hmom4 : ∀ t,
      P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 |
        Filtration.natural ξ (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable) t] ≤ᵐ[P]
        fun _ ↦ M) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ t, Integrable (fun ω ↦ ξ t ω ^ 2) P) ∧
      ∀ t, ∫ ω, ξ t ω ^ 2 ∂P ≤ γ := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    rw [IsProbabilityMeasure.measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨ω₀⟩ := hne
  have hJ : 0 ≤ J := (hξ_nonneg 0 ω₀).trans (hξ₀ ω₀)
  have hM : 0 ≤ M := by
    let 𝒢 := Filtration.natural ξ (fun _ ↦ hξ_adapt.stronglyAdapted.stronglyMeasurable)
    have h0 : (0 : Ω → ℝ) ≤ᵐ[P] P[fun ω' ↦ |ξ 1 ω' - ξ 0 ω'| ^ 4 | 𝒢 0] :=
      condExp_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg (ξ 1 ω - ξ 0 ω)) 4)
    obtain ⟨ω, hω1, hω2⟩ := (h0.and (hmom4 0)).exists
    exact hω1.trans hω2
  obtain ⟨hint2, hbd⟩ := integral_sq_le_pemantleRosenthalBound_of_natural hb hJ hM
    hξ_nonneg hξ_adapt hξ₀ hξ_int4 hdrift hmom4
  exact ⟨pemantleRosenthalBound b J M, pemantleRosenthalBound_pos hb hJ hM, hint2, hbd⟩

end StandingAssumptions

/-! ### 2. Subsampled Drift and Fourth-Moment Bounds -/

section SubsampledEstimates

/-- Net one-block radial drift margin
$b = r(\cos\varphi - \sin\varphi) - \sqrt{\kappa}\,\|\mathcal{R}_\kappa(A, I)\|\,C_4^{1/4}$. -/
@[expose]
noncomputable def radialQuantizerDrift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (κ : ℕ)
    (r φ C₄ : ℝ) : ℝ :=
  r * (Real.cos φ - Real.sin φ) -
    Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
      C₄ ^ ((1 : ℝ) / 4)

/-- Definitional expansion of `radialQuantizerDrift`. -/
theorem radialQuantizerDrift_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (κ : ℕ)
    (r φ C₄ : ℝ) :
    radialQuantizerDrift A κ r φ C₄ =
      r * (Real.cos φ - Real.sin φ) -
        Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
          C₄ ^ ((1 : ℝ) / 4) :=
  rfl

/-- For $\varphi \in [0, \pi/4)$, strict positivity of `radialQuantizerDrift` is equivalent to the
radius condition of Theorem 2(a). -/
theorem radialQuantizerDrift_pos_iff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (κ : ℕ)
    {r φ C₄ : ℝ} (hφ0 : 0 ≤ φ) (hφpi : φ < Real.pi / 4) :
    0 < radialQuantizerDrift A κ r φ C₄ ↔
      Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
        C₄ ^ ((1 : ℝ) / 4) / (Real.cos φ - Real.sin φ) < r := by
  have hcs : 0 < Real.cos φ - Real.sin φ := cos_sub_sin_pos_of_mem_Ico hφ0 hφpi
  rw [radialQuantizerDrift_def, sub_pos, div_lt_iff₀ hcs]

private lemma exists_quantizer_global_bound {d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r φ : ℝ}
    (hq : IsRadialQuantizer q r φ) :
    ∃ R_q : ℝ, 0 < R_q ∧ ∀ z, ‖q z‖ ≤ R_q := by
  obtain ⟨R₀, hR₀, hball⟩ := hq.bdd_on_ball
  refine ⟨max r R₀, lt_of_lt_of_le hq.radius_pos (le_max_left r R₀), fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ r with hz | hz
  · exact (hball z hz).trans (le_max_right r R₀)
  · rw [hq.norm_outside z hz]
    exact le_max_left r R₀

private lemma add_pow_four_le {a c : ℝ} :
    (a + c) ^ 4 ≤ 8 * (a ^ 4 + c ^ 4) := by
  have h1 : (a + c) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - c)]
  have h2 : (a ^ 2 + c ^ 2) ^ 2 ≤ 2 * (a ^ 4 + c ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - c ^ 2)]
  nlinarith [sq_nonneg (a + c)]

private lemma add_add_sq_le {a b c : ℝ} :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma sub_add_sub_self_eq_neg_add {E : Type*} [AddCommGroup E] (u v w : E) :
    u - v + w - u = -v + w := by
  rw [sub_eq_add_neg u v, sub_eq_add_neg (u + -v + w) u, add_assoc u (-v) w,
    add_comm u (-v + w), add_neg_cancel_right]

private lemma integrable_subsampled_norm_sub {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (t : ℕ) :
    Integrable (fun ω ↦
      ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * (t + 1))‖ -
        ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖) P := by
  obtain ⟨R_q, hR_q, hq_bd⟩ := exists_quantizer_global_bound hq
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s
  have hmeas : Measurable (fun ω ↦ ‖x (κ * (t + 1)) ω‖ - ‖x (κ * t) ω‖) :=
    (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * (t + 1))).norm.sub
      (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * t)).norm
  have hdom : Integrable (fun ω ↦ R_q + ‖blockNoise A κ w t ω‖) P :=
    (integrable_const R_q).add
      (integrable_norm_blockNoise A κ hw.measurable hw.integrable_norm_pow_four t)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have horth : ‖(A ^ κ).toEuclideanLin (x (κ * t) ω)‖ = ‖x (κ * t) ω‖ :=
    Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ (x (κ * t) ω)
  calc
    |‖x (κ * (t + 1)) ω‖ - ‖x (κ * t) ω‖|
        = |‖x (κ * (t + 1)) ω‖ - ‖(A ^ κ).toEuclideanLin (x (κ * t) ω)‖| := by rw [horth]
    _ ≤ ‖x (κ * (t + 1)) ω - (A ^ κ).toEuclideanLin (x (κ * t) ω)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖-(A ^ κ).toEuclideanLin (q (x (κ * t) ω)) + blockNoise A κ w t ω‖ := by
        dsimp only [x]
        rw [quantizedState_mul_succ q hκ hrank x₀ (fun k ↦ w k ω) t, blockNoise_apply,
          sub_add_sub_self_eq_neg_add]
    _ ≤ ‖-(A ^ κ).toEuclideanLin (q (x (κ * t) ω))‖ + ‖blockNoise A κ w t ω‖ :=
        norm_add_le _ _
    _ = ‖q (x (κ * t) ω)‖ + ‖blockNoise A κ w t ω‖ := by
        rw [norm_neg, Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ]
    _ ≤ R_q + ‖blockNoise A κ w t ω‖ := add_le_add_left (hq_bd _) _

/-- **Subsampled negative conditional drift** (`quan_arx.tex:219–243`): outside the ball of radius
$J = \max\{\|x_0\|_2, r\}$, the conditional expectation of
$\|x_{\kappa(t+1)}\|_2 - \|x_{\kappa t}\|_2$ given $\mathcal{F}_t^x$ is at most
$-\mathrm{radialQuantizerDrift}\;A\;\kappa\;r\;\varphi\;C_4$. -/
theorem condExp_subsampled_norm_sub_le_neg_drift {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (t : ℕ) :
    let ℱ := Filtration.natural
      (fun k ω ↦ quantizedState A B q κ hκ x₀ (fun s ↦ w s ω) (κ * k))
      (fun k ↦
        (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * k)
          ).stronglyMeasurable)
    ∀ᵐ ω ∂P, max ‖x₀‖ r < ‖quantizedState A B q κ hκ x₀ (fun s ↦ w s ω) (κ * t)‖ →
      P[fun ω' ↦
          ‖quantizedState A B q κ hκ x₀ (fun s ↦ w s ω') (κ * (t + 1))‖ -
            ‖quantizedState A B q κ hκ x₀ (fun s ↦ w s ω') (κ * t)‖ | ℱ t] ω ≤
        -radialQuantizerDrift A κ r φ C₄ := by
  intro ℱ
  obtain ⟨R_q, hR_q, hq_bd⟩ := exists_quantizer_global_bound hq
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s
  let g : Ω → ℝ := fun ω ↦
    ‖(A ^ κ).toEuclideanLin (x (κ * t) ω) - (A ^ κ).toEuclideanLin (q (x (κ * t) ω))‖ -
      ‖x (κ * t) ω‖
  have hx_meas_Ft : Measurable[ℱ t] (fun ω ↦ x (κ * t) ω) :=
    (Filtration.stronglyAdapted_natural
      (fun k ↦
        (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * k)
          ).stronglyMeasurable)).adapted t
  have hlin_meas : Measurable ((A ^ κ).toEuclideanLin :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (A ^ κ).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hg_meas_Ft : Measurable[ℱ t] g := by
    have h1 : Measurable[ℱ t] (fun ω ↦ (A ^ κ).toEuclideanLin (x (κ * t) ω)) :=
      hlin_meas.comp hx_meas_Ft
    have h2 : Measurable[ℱ t] (fun ω ↦ (A ^ κ).toEuclideanLin (q (x (κ * t) ω))) :=
      hlin_meas.comp (hq.measurable.comp hx_meas_Ft)
    exact Measurable.sub (m := ℱ t)
      (continuous_norm.measurable.comp (Measurable.sub (m := ℱ t) h1 h2))
      (continuous_norm.measurable.comp hx_meas_Ft)
  have hg_int : Integrable g P := by
    refine Integrable.of_bound (hg_meas_Ft.mono (ℱ.le t) le_rfl).aestronglyMeasurable R_q
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have horth : ‖(A ^ κ).toEuclideanLin (x (κ * t) ω)‖ = ‖x (κ * t) ω‖ :=
      Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ (x (κ * t) ω)
    calc
      |g ω| = |‖(A ^ κ).toEuclideanLin (x (κ * t) ω) - (A ^ κ).toEuclideanLin (q (x (κ * t) ω))‖ -
            ‖(A ^ κ).toEuclideanLin (x (κ * t) ω)‖| := by dsimp only [g]; rw [horth]
      _ ≤ ‖(A ^ κ).toEuclideanLin (q (x (κ * t) ω))‖ := by
          simpa only [sub_sub_cancel_left, norm_neg] using
            abs_norm_sub_norm_le
              ((A ^ κ).toEuclideanLin (x (κ * t) ω) - (A ^ κ).toEuclideanLin (q (x (κ * t) ω)))
              ((A ^ κ).toEuclideanLin (x (κ * t) ω))
      _ = ‖q (x (κ * t) ω)‖ :=
          Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ _
      _ ≤ R_q := hq_bd _
  have hnoise_int : Integrable (fun ω ↦ ‖blockNoise A κ w t ω‖) P :=
    integrable_norm_blockNoise A κ hw.measurable hw.integrable_norm_pow_four t
  have hpt : ∀ ω,
      ‖x (κ * (t + 1)) ω‖ - ‖x (κ * t) ω‖ ≤ g ω + ‖blockNoise A κ w t ω‖ := fun ω ↦ by
    have hstep :
        ‖x (κ * (t + 1)) ω‖ ≤
          ‖(A ^ κ).toEuclideanLin (x (κ * t) ω) - (A ^ κ).toEuclideanLin (q (x (κ * t) ω))‖ +
            ‖blockNoise A κ w t ω‖ := by
      dsimp only [x]
      rw [quantizedState_mul_succ q hκ hrank x₀ (fun k ↦ w k ω) t, blockNoise_apply]
      exact norm_add_le _ _
    dsimp only [g]
    linarith
  have hce_mono := condExp_mono (m := ℱ t)
    (integrable_subsampled_norm_sub hq hA hκ hrank x₀ hw t) (hg_int.add hnoise_int)
    (ae_of_all _ hpt)
  have hce_g : P[g | ℱ t] = g :=
    condExp_of_stronglyMeasurable (ℱ.le t) hg_meas_Ft.stronglyMeasurable hg_int
  have hce_noise := condExp_norm_blockNoise_le (ℱ.le t) A κ t
    (indep_blockNoise_naturalFiltration A B hq.measurable κ hκ x₀ hw.indep hw.measurable t)
    hw.measurable hw.integrable_norm_pow_four hw.fourth_moment_le hw.bound_nonneg
  filter_upwards [hce_mono, condExp_add hg_int hnoise_int (ℱ t), hce_noise] with
    ω hω1 hω2 hωn hJ
  have hr_lt : r < ‖x (κ * t) ω‖ := lt_of_le_of_lt (le_max_right ‖x₀‖ r) hJ
  have hg_le : g ω ≤ -r * (Real.cos φ - Real.sin φ) :=
    hq.norm_pow_mul_sub_sub_norm_le hA κ hr_lt
  rw [hω2, Pi.add_apply, hce_g] at hω1
  rw [radialQuantizerDrift_def]
  linarith

/-- **Subsampled conditional fourth-moment increment bound** (`quan_arx.tex:245–251`): there
exists $M \ge 0$ such that the subsampled increments
$|\|x_{\kappa(t+1)}\|_2 - \|x_{\kappa t}\|_2|^4$ are integrable and satisfy
$\mathbb{E}[|\|x_{\kappa(t+1)}\|_2 - \|x_{\kappa t}\|_2|^4 \mid \mathcal{F}_t^{\|x\|}] \le M$
a.s. for every $t \in \mathbb{N}$. -/
theorem condExp_subsampled_norm_sub_pow_four_le {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄) :
    let ξ : ℕ → Ω → ℝ :=
      fun t ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖
    let 𝒢 := Filtration.natural ξ
      (fun t ↦
        (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * t)
          ).norm.stronglyMeasurable)
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P) ∧
      ∀ t, P[fun ω' ↦ |ξ (t + 1) ω' - ξ t ω'| ^ 4 | 𝒢 t] ≤ᵐ[P] fun _ ↦ M := by
  intro ξ 𝒢
  obtain ⟨R_q, hR_q, hq_bd⟩ := exists_quantizer_global_bound hq
  let cR : ℝ :=
    ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ ^ 4 * (κ : ℝ) ^ 2 * C₄
  let M : ℝ := 8 * (R_q ^ 4 + cR)
  have hM_nonneg : 0 ≤ M := by
    have hC4 := hw.bound_nonneg
    dsimp only [M, cR]
    positivity
  have hpt : ∀ (t : ℕ) (ω : Ω),
      |ξ (t + 1) ω - ξ t ω| ^ 4 ≤ 8 * (R_q ^ 4 + ‖blockNoise A κ w t ω‖ ^ 4) := fun t ω ↦ by
    have horth :
        ‖(A ^ κ).toEuclideanLin
          (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖ = ξ t ω :=
      Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ _
    have hdiff : |ξ (t + 1) ω - ξ t ω| ≤ R_q + ‖blockNoise A κ w t ω‖ := by
      calc
        |ξ (t + 1) ω - ξ t ω|
            = |‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * (t + 1))‖ -
                ‖(A ^ κ).toEuclideanLin
                  (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖| := by
                dsimp only [ξ]; rw [horth]
        _ ≤ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * (t + 1)) -
              (A ^ κ).toEuclideanLin
                (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖ :=
              abs_norm_sub_norm_le _ _
        _ = ‖-(A ^ κ).toEuclideanLin
              (q (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))) +
              blockNoise A κ w t ω‖ := by
              rw [quantizedState_mul_succ q hκ hrank x₀ (fun k ↦ w k ω) t, blockNoise_apply,
                sub_add_sub_self_eq_neg_add]
        _ ≤ ‖-(A ^ κ).toEuclideanLin
              (q (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)))‖ +
              ‖blockNoise A κ w t ω‖ := norm_add_le _ _
        _ = ‖q (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖ +
              ‖blockNoise A κ w t ω‖ := by
              rw [norm_neg, Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA κ]
        _ ≤ R_q + ‖blockNoise A κ w t ω‖ := add_le_add_left (hq_bd _) _
    calc
      |ξ (t + 1) ω - ξ t ω| ^ 4
          ≤ (R_q + ‖blockNoise A κ w t ω‖) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hdiff 4
      _ ≤ 8 * (R_q ^ 4 + ‖blockNoise A κ w t ω‖ ^ 4) := add_pow_four_le
  have hint4 : ∀ t, Integrable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) P := fun t ↦ by
    have hmeas : Measurable (fun ω ↦ |ξ (t + 1) ω - ξ t ω| ^ 4) :=
      (((measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * (t + 1))).norm.sub
        (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * t)).norm).norm
        ).pow_const 4
    have hdom : Integrable (fun ω ↦ 8 * (R_q ^ 4 + ‖blockNoise A κ w t ω‖ ^ 4)) P :=
      ((integrable_const (R_q ^ 4)).add
        (integrable_norm_blockNoise_pow_four A κ hw.measurable hw.integrable_norm_pow_four t)
        ).const_mul 8
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
    exact hpt t ω
  refine ⟨M, hM_nonneg, hint4, fun t ↦ ?_⟩
  have hbn4_int : Integrable (fun ω ↦ ‖blockNoise A κ w t ω‖ ^ 4) P :=
    integrable_norm_blockNoise_pow_four A κ hw.measurable hw.integrable_norm_pow_four t
  have hrhs_int : Integrable ((8 : ℝ) • ((fun _ : Ω ↦ R_q ^ 4) +
      fun ω ↦ ‖blockNoise A κ w t ω‖ ^ 4)) P :=
    ((integrable_const (R_q ^ 4)).add hbn4_int).smul (8 : ℝ)
  have hcomap_le :
      MeasurableSpace.comap (blockNoise A κ w t) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (measurable_blockNoise A κ hw.measurable t).comap_le
  have hsm_bn4 :
      StronglyMeasurable[MeasurableSpace.comap (blockNoise A κ w t) inferInstance]
        (fun ω ↦ ‖blockNoise A κ w t ω‖ ^ 4) :=
    ((measurable_norm.comp (Measurable.of_comap_le le_rfl)).pow_const 4).stronglyMeasurable
  have hind := indep_blockNoise_norm_naturalFiltration A B hq.measurable κ hκ x₀
    hw.indep hw.measurable t
  have hce_bn4 :
      P[fun ω ↦ ‖blockNoise A κ w t ω‖ ^ 4 | 𝒢 t] =ᵐ[P]
        fun _ ↦ ∫ ω, ‖blockNoise A κ w t ω‖ ^ 4 ∂P :=
    condExp_indep_eq hcomap_le (𝒢.le t) hsm_bn4 hind.symm
  have hbn4_bd : ∫ ω, ‖blockNoise A κ w t ω‖ ^ 4 ∂P ≤ cR :=
    integral_norm_blockNoise_pow_four_le A κ hw.measurable
      hw.integrable_norm_pow_four hw.fourth_moment_le t
  filter_upwards [condExp_mono (m := 𝒢 t) (hint4 t) hrhs_int (ae_of_all _ fun ω ↦ hpt t ω),
      condExp_smul (8 : ℝ) ((fun _ : Ω ↦ R_q ^ 4) + fun ω ↦ ‖blockNoise A κ w t ω‖ ^ 4) (𝒢 t),
      condExp_add (integrable_const (R_q ^ 4)) hbn4_int (𝒢 t),
      hce_bn4] with ω hω1 hω2 hω3 hω4
  have hc_const : P[fun _ : Ω ↦ R_q ^ 4 | 𝒢 t] = fun _ ↦ R_q ^ 4 :=
    condExp_const (𝒢.le t) (R_q ^ 4)
  rw [hω2, Pi.smul_apply, smul_eq_mul, hω3, Pi.add_apply, hc_const, hω4] at hω1
  dsimp only [M]
  linarith

/-- **Subsampled uniform mean-square bound** (`quan_arx.tex:253`): under the radius condition
`0 < radialQuantizerDrift A κ r φ C₄`, the subsampled states $(x_{\kappa t})_{t \in \mathbb{N}}$
satisfy $\sup_{t \in \mathbb{N}} \mathbb{E}[\|x_{\kappa t}\|_2^2] \le \gamma$ for an explicit
constant $\gamma > 0$. -/
theorem subsampled_mean_square_bounded {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (hr : Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
      C₄ ^ ((1 : ℝ) / 4) / (Real.cos φ - Real.sin φ) < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ t : ℕ,
        Integrable (fun ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2) P) ∧
      ∀ t : ℕ,
        ∫ ω, ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2 ∂P ≤ γ := by
  let ξ : ℕ → Ω → ℝ :=
    fun t ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖
  let ℱ := Filtration.natural
    (fun k ω ↦ quantizedState A B q κ hκ x₀ (fun s ↦ w s ω) (κ * k))
    (fun k ↦
      (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * k)
        ).stronglyMeasurable)
  have hξ_adapt : Adapted ℱ (fun t ↦ ξ t) := fun t ↦
    continuous_norm.measurable.comp
      ((Filtration.stronglyAdapted_natural
        (fun k ↦
          (measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable (κ * k)
            ).stronglyMeasurable)).adapted t)
  obtain ⟨M, _, hint4, hmom4⟩ :=
    condExp_subsampled_norm_sub_pow_four_le hq hA hκ hrank x₀ hw
  have hb : 0 < radialQuantizerDrift A κ r φ C₄ :=
    (radialQuantizerDrift_pos_iff A κ hq.angle_nonneg hq.angle_lt_pi_div_four).mpr hr
  have hξ₀ : ∀ ω, ξ 0 ω ≤ max ‖x₀‖ r := fun ω ↦ by
    dsimp only [ξ]
    rw [mul_zero, quantizedState_zero]
    exact le_max_left ‖x₀‖ r
  exact pemantle_rosenthal_mean_square_bound hb (fun _ _ ↦ norm_nonneg _) hξ_adapt hξ₀
    hint4 (condExp_subsampled_norm_sub_le_neg_drift hq hA hκ hrank x₀ hw) hmom4

end SubsampledEstimates

/-! ### 3. Interpolation to All Time Steps and Main Theorems -/

section MainTheorems

private lemma integrable_finset_sum_univ {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype α] {f : α → Ω → ℝ} (hf : ∀ a, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a : α, f a ω) P := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  have hadd : Integrable (fun ω ↦ f a ω + ∑ b ∈ s, f b ω) P := (hf a).add ih
  simpa only [Finset.sum_insert ha] using hadd

private lemma integral_finset_sum_univ {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype α] {f : α → Ω → ℝ} (hf : ∀ a, Integrable (f a) P) :
    ∫ ω, (∑ a : α, f a ω) ∂P = ∑ a : α, ∫ ω, f a ω ∂P := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
  have hint_s : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P := by
    refine Finset.induction_on s (by simp) fun b s' hb ih' ↦ ?_
    have hadd : Integrable (fun ω ↦ f b ω + ∑ c ∈ s', f c ω) P := (hf b).add ih'
    simpa only [Finset.sum_insert hb] using hadd
  simp only [Finset.sum_insert ha]
  rw [integral_add (hf a) hint_s, ih]

private lemma integrable_norm_sq_and_integral_le_sqrt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (k : ℕ) :
    Integrable (fun ω ↦ ‖w k ω‖ ^ 2) P ∧ ∫ ω, ‖w k ω‖ ^ 2 ∂P ≤ Real.sqrt C₄ := by
  have hint2 : Integrable (fun ω ↦ ‖w k ω‖ ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add (hw.integrable_norm_pow_four k)).mono'
      ((hw.measurable k).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    rcases le_total ‖w k ω‖ 1 with h | h
    · nlinarith [pow_nonneg (norm_nonneg (w k ω)) 4]
    · have : 1 ≤ ‖w k ω‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (w k ω)]
  have hjensen :
      (∫ ω, ‖w k ω‖ ^ 2 ∂P) ^ 2 ≤ ∫ ω, ‖w k ω‖ ^ 4 ∂P := by
    have hpow : (fun ω ↦ (‖w k ω‖ ^ 2) ^ 2) = fun ω ↦ ‖w k ω‖ ^ 4 := by ext ω; ring
    rw [← hpow]
    exact (Even.convexOn_pow (by decide : Even 2)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hint2
      (by simpa only [Function.comp_def, hpow] using hw.integrable_norm_pow_four k)
  exact ⟨hint2, Real.le_sqrt_of_sq_le (hjensen.trans (hw.fourth_moment_le k))⟩

private lemma norm_quantizedControlInput_le_of_isRadialQuantizer {d m : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {r φ : ℝ}
    (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d) :
    ∃ U_bd : ℝ, 0 ≤ U_bd ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ),
        ‖quantizedControlInput A B q κ hκ x₀ w s‖ ≤ U_bd := by
  obtain ⟨R_q, hR_q, hq_bd⟩ := exists_quantizer_global_bound hq
  let U_bd : ℝ := R_q / (Matrix.reachabilityMatrix A B κ)ᵀ.minSingularValue
  have hU_nonneg : 0 ≤ U_bd := div_nonneg hR_q.le (Matrix.minSingularValue_nonneg _)
  exact ⟨U_bd, hU_nonneg, fun x₀ w s ↦
    norm_quantizedControlInput_le hκ hA hrank hq_bd le_rfl x₀ w s⟩

/-- **Theorem 2 (general radial quantizer on $B_r$)** (`quan_arx.tex:176–190`):
for any orthogonal system matrix $A \in O(d)$, $\kappa$-step reachable pair $(A, B)$,
i.i.d.-type bounded-fourth-moment noise $(w_s)$, and radial quantizer $q$ satisfying
Theorem 2(a) and Theorem 2(b) (with arbitrary measurable norm-bounded behavior
inside $\overline{B_r}$), the closed-loop trajectory $(x_s)_{s \in \mathbb{N}}$ is mean-square
bounded: $\sup_{s \in \mathbb{N}} \mathbb{E}[\|x_s\|_2^2] \le \gamma'$. -/
theorem mean_square_bounded_of_orthogonal_bddOnBall {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (hr : Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
      C₄ ^ ((1 : ℝ) / 4) / (Real.cos φ - Real.sin φ) < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ γ' : ℝ, 0 < γ' ∧
      ∀ s : ℕ,
        Integrable (fun ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2) P ∧
          ∫ ω, ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ∂P ≤ γ' := by
  obtain ⟨γ, hγ_pos, hsub_int, hsub_bd⟩ :=
    subsampled_mean_square_bounded hq hA hκ hrank hw hr x₀
  obtain ⟨U_bd, hU_nonneg, hU_bd⟩ :=
    norm_quantizedControlInput_le_of_isRadialQuantizer hq hA hκ hrank
  let C_ctrl : ℝ := ∑ j : Fin κ,
    (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2
  let C_noise : ℝ := ∑ j : Fin κ,
    ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
      (j : ℝ) * Real.sqrt C₄
  have hC_ctrl_nonneg : 0 ≤ C_ctrl := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC_noise_nonneg : 0 ≤ C_noise := Finset.sum_nonneg fun _ _ ↦ by positivity
  let γ' : ℝ := 3 * γ + 3 * C_ctrl + 3 * C_noise
  refine ⟨γ', by linarith, fun s ↦ ?_⟩
  let t : ℕ := s / κ
  let j : Fin κ := ⟨s % κ, Nat.mod_lt s hκ⟩
  have hs_eq : κ * t + (j : ℕ) = s := Nat.div_add_mod s κ
  have hpt : ∀ ω : Ω,
      ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ≤
        3 * ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2 +
          3 * (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2 +
          3 * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
            ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2 := fun ω ↦ by
    have hsplit :
        quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t + (j : ℕ)) =
          (A ^ (j : ℕ)).toEuclideanLin
            (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)) +
            WithLp.toLp 2 (Matrix.reachabilityMatrix A B j *ᵥ
              Matrix.windowBlockVec
                (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
                (κ * t) j) +
            WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
              Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j) := by
      apply (WithLp.equiv 2 (Fin d → ℝ)).injective
      have haff := Matrix.affineControlTrajectory_add_time_eq_pow_add_reachabilityMatrix A B x₀.ofLp
        (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
        (fun k ↦ (w k ω).ofLp) (κ * t) j
      rw [← quantizedState_eq_affineControlTrajectory, ← quantizedState_eq_affineControlTrajectory]
        at haff
      change (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t + (j : ℕ))).ofLp = _
      rw [haff]
      ext idx
      simp only [Matrix.toEuclideanLin]
      rfl
    have hnorm_x :
        ‖(A ^ (j : ℕ)).toEuclideanLin
          (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖ =
          ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ :=
      Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup hA j _
    have hnorm_u :
        ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A B j *ᵥ
          Matrix.windowBlockVec
            (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
            (κ * t) j)‖ ≤
          ‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd) := by
      simpa using Matrix.norm_toLp_reachabilityMatrix_mulVec_windowBlockVec_le_sqrt_mul
        (A := A) (M := B) (t := κ * t) (k := (j : ℕ))
        (fun i _ ↦ by simpa using hU_bd x₀ (fun n ↦ w n ω) (κ * t + i)) hU_nonneg
    have hnorm_w_sq :
        ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
          Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ ^ 2 ≤
          ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
            ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2 := by
      have hw1 := Matrix.norm_toLp_reachabilityMatrix_mulVec_windowBlockVec_le
        A (1 : Matrix (Fin d) (Fin d) ℝ) (fun k ↦ (w k ω).ofLp) (κ * t) j
      have hw2 :
          ‖WithLp.toLp 2 (Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ ^ 2 =
            ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2 := by
        simpa using Matrix.norm_toLp_windowBlockVec_sq (fun k ↦ (w k ω).ofLp) (κ * t) j
      calc
        ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
            Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ ^ 2
            ≤ (‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ *
                ‖WithLp.toLp 2 (Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw1 2
        _ = ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
              ‖WithLp.toLp 2 (Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ ^ 2 :=
              mul_pow _ _ 2
        _ = ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
              ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2 := by rw [hw2]
    have htri :
        ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ≤
          ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ +
            ‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd) +
            ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
              Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ := by
      rw [← hs_eq, hsplit]
      calc
        ‖(A ^ (j : ℕ)).toEuclideanLin (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)) +
            WithLp.toLp 2 (Matrix.reachabilityMatrix A B j *ᵥ
              Matrix.windowBlockVec
                (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
                (κ * t) j) +
            WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
              Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖
            ≤ ‖(A ^ (j : ℕ)).toEuclideanLin
                (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)) +
                WithLp.toLp 2 (Matrix.reachabilityMatrix A B j *ᵥ
                  Matrix.windowBlockVec
                    (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
                    (κ * t) j)‖ +
              ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
                Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ := norm_add_le _ _
        _ ≤ ‖(A ^ (j : ℕ)).toEuclideanLin
              (quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t))‖ +
              ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A B j *ᵥ
                Matrix.windowBlockVec
                  (fun k ↦ (quantizedControlInput A B q κ hκ x₀ (fun n ↦ w n ω) k).ofLp)
                  (κ * t) j)‖ +
              ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
                Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ :=
              add_le_add_left (norm_add_le _ _) _
        _ ≤ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ +
              ‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd) +
              ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
                Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ := by
              rw [hnorm_x]; gcongr
    have hsq1 :
        ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ≤
          3 * (‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2 +
            (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2 +
            ‖WithLp.toLp 2 (Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j *ᵥ
              Matrix.windowBlockVec (fun k ↦ (w k ω).ofLp) (κ * t) j)‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans add_add_sq_le
    nlinarith [hnorm_w_sq, sq_nonneg ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖]
  have hw_sum_int : Integrable (fun ω ↦ ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2) P :=
    integrable_finset_sum_univ fun i : Fin j ↦
      (integrable_norm_sq_and_integral_le_sqrt hw (κ * t + i)).1
  let f1 : Ω → ℝ := fun ω ↦ 3 * ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2
  let f2 : Ω → ℝ := fun _ ↦ 3 * (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2
  let f3 : Ω → ℝ := fun ω ↦
    3 * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
      ∑ i : Fin j, ‖w (κ * t + i) ω‖ ^ 2
  have hint_f1 : Integrable f1 P := (hsub_int t).const_mul 3
  have hint_f2 : Integrable f2 P := integrable_const _
  have hint_f3 : Integrable f3 P := hw_sum_int.const_mul _
  let rhs : Ω → ℝ := fun ω ↦ f1 ω + f2 ω + f3 ω
  have hrhs_int : Integrable rhs P := (hint_f1.add hint_f2).add hint_f3
  have hint_s : Integrable (fun ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2) P := by
    refine hrhs_int.mono'
      ((measurable_quantizedState A B hq.measurable κ hκ x₀ hw.measurable s).norm.pow_const 2
        ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hint_s, ?_⟩
  have hint_le : ∫ ω, ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ∂P ≤ ∫ ω, rhs ω ∂P :=
    integral_mono hint_s hrhs_int hpt
  have hrhs_eval :
      ∫ ω, rhs ω ∂P =
        3 * ∫ ω, ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) (κ * t)‖ ^ 2 ∂P +
          3 * (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2 +
          3 * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
            ∑ i : Fin j, ∫ ω, ‖w (κ * t + i) ω‖ ^ 2 ∂P := by
    have hsplit_int : ∫ ω, rhs ω ∂P = ∫ ω, (f1 + f2 + f3) ω ∂P := rfl
    have h123 : ∫ ω, (f1 + f2 + f3) ω ∂P = ∫ ω, (f1 + f2) ω ∂P + ∫ ω, f3 ω ∂P :=
      integral_add (hint_f1.add hint_f2) hint_f3
    have h12 : ∫ ω, (f1 + f2) ω ∂P = ∫ ω, f1 ω ∂P + ∫ ω, f2 ω ∂P :=
      integral_add hint_f1 hint_f2
    rw [hsplit_int, h123, h12]
    dsimp only [f1, f2, f3]
    rw [integral_const_mul, integral_const_mul, integral_const (μ := P),
      probReal_univ, one_smul, integral_const_mul,
      integral_finset_sum_univ fun i : Fin j ↦
        (integrable_norm_sq_and_integral_le_sqrt hw (κ * t + i)).1]
  have hw_sum_le : ∑ i : Fin j, ∫ ω, ‖w (κ * t + i) ω‖ ^ 2 ∂P ≤ (j : ℝ) * Real.sqrt C₄ := by
    calc
      ∑ i : Fin j, ∫ ω, ‖w (κ * t + i) ω‖ ^ 2 ∂P
          ≤ ∑ _i : Fin j, Real.sqrt C₄ :=
            Finset.sum_le_sum fun i _ ↦
              (integrable_norm_sq_and_integral_le_sqrt hw (κ * t + i)).2
      _ = (j : ℝ) * Real.sqrt C₄ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hctrl_j_le :
      (‖Matrix.reachabilityMatrix A B j‖ * (Real.sqrt j * U_bd)) ^ 2 ≤ C_ctrl :=
    Finset.single_le_sum
      (f := fun i : Fin κ ↦ (‖Matrix.reachabilityMatrix A B i‖ * (Real.sqrt i * U_bd)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hnoise_j_le :
      ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 *
        (j : ℝ) * Real.sqrt C₄ ≤ C_noise :=
    Finset.single_le_sum
      (f := fun i : Fin κ ↦
        ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) i‖ ^ 2 *
          (i : ℝ) * Real.sqrt C₄)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hsub_t := hsub_bd t
  have hR_nonneg : 0 ≤ ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) j‖ ^ 2 :=
    sq_nonneg _
  rw [hrhs_eval] at hint_le
  dsimp only [γ']
  nlinarith

/-- **Theorem 2** (`quan_arx.tex:176–188`): for an orthogonal matrix $A \in O(d)$, a
$\kappa$-step reachable pair $(A, B)$, a radial quantizer $q$ mapping $B_r$ into $\overline{B_r}$
with $r > \sqrt{\kappa}\,\sigma_{\max}(\mathcal{R}_\kappa(A, I))\sqrt[4]{C_4} /
(\cos\varphi - \sin\varphi)$, and $U_{\max} \ge r / \sigma_{\min}(\mathcal{R}_\kappa(A, B))$,
the $\kappa$-step quantized policy satisfies $\|u_s\|_2 \le U_{\max}$ for all $s \in \mathbb{N}$
and $\sup_{s \in \mathbb{N}} \mathbb{E}[\|x_s\|_2^2] \le \gamma'$. -/
theorem mean_square_bounded_of_orthogonal {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {B : Matrix (Fin d) (Fin m) ℝ} {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hq_ball : ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ r)
    (hA : A ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (hr : Real.sqrt κ * ‖Matrix.reachabilityMatrix A (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
      C₄ ^ ((1 : ℝ) / 4) / (Real.cos φ - Real.sin φ) < r)
    {U_max : ℝ} (hU : r / (Matrix.reachabilityMatrix A B κ)ᵀ.minSingularValue ≤ U_max)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ (s : ℕ) (ω : Ω),
      ‖quantizedControlInput A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ≤ U_max) ∧
      ∃ γ' : ℝ, 0 < γ' ∧
        ∀ s : ℕ,
          Integrable (fun ω ↦ ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2) P ∧
            ∫ ω, ‖quantizedState A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ∂P ≤ γ' := by
  have hq_all : ∀ z, ‖q z‖ ≤ r := fun z ↦ by
    rcases le_or_gt ‖z‖ r with hz | hz
    · exact hq_ball z hz
    · exact (hq.norm_outside z hz).le
  exact ⟨fun s ω ↦ norm_quantizedControlInput_le hκ hA hrank hq_all hU x₀ (fun k ↦ w k ω) s,
    mean_square_bounded_of_orthogonal_bddOnBall hq hA hκ hrank hw hr x₀⟩

/-- Similarity-transformed $\kappa$-step quantized control input sequence associated with a
change of basis matrix $P_{\mathrm{mat}}$. -/
@[expose]
noncomputable def transformedQuantizedControlInput {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  quantizedControlInput (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
    (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s

/-- Definitional expansion of `transformedQuantizedControlInput`. -/
theorem transformedQuantizedControlInput_def {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) :
    transformedQuantizedControlInput P_mat A B q κ hκ x₀ w =
      quantizedControlInput (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
        (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) :=
  rfl

/-- Pointwise evaluation of `transformedQuantizedControlInput`. -/
@[simp, grind =]
theorem transformedQuantizedControlInput_apply {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    transformedQuantizedControlInput P_mat A B q κ hκ x₀ w s =
      quantizedControlInput (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
        (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s :=
  rfl

/-- Closed-loop state trajectory in original coordinates under the similarity-transformed
quantized controller `transformedQuantizedControlInput`. -/
@[expose]
noncomputable def transformedQuantizedState {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Matrix.affineControlTrajectory A B x₀.ofLp
    (fun k ↦ (transformedQuantizedControlInput P_mat A B q κ hκ x₀ w k).ofLp)
    (fun k ↦ (w k).ofLp) s)

/-- At time $s = 0$, `transformedQuantizedState` equals `x₀`. -/
@[simp, grind =]
theorem transformedQuantizedState_zero {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) :
    transformedQuantizedState P_mat A B q κ hκ x₀ w 0 = x₀ := by
  simp [transformedQuantizedState]

/-- One-step recursion for `transformedQuantizedState`. -/
@[simp, grind =]
theorem transformedQuantizedState_succ {d m : ℕ}
    (P_mat A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    transformedQuantizedState P_mat A B q κ hκ x₀ w (s + 1) =
      WithLp.toLp 2
        (A *ᵥ (transformedQuantizedState P_mat A B q κ hκ x₀ w s).ofLp +
          B *ᵥ (transformedQuantizedControlInput P_mat A B q κ hκ x₀ w s).ofLp + (w s).ofLp) := by
  simp [transformedQuantizedState]

private lemma toEuclideanLin_transformedQuantizedState {d m : ℕ}
    {P_mat A : Matrix (Fin d) (Fin d) ℝ} (hP : IsUnit P_mat) (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    P_mat.toEuclideanLin (transformedQuantizedState P_mat A B q κ hκ x₀ w s) =
      quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
        (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s := by
  have hdet : IsUnit P_mat.det := (Matrix.isUnit_iff_isUnit_det P_mat).mp hP
  have hPinvP : P_mat⁻¹ * P_mat = 1 := Matrix.nonsing_inv_mul P_mat hdet
  induction s with
  | zero => simp
  | succ s ih =>
    apply (WithLp.equiv 2 (Fin d → ℝ)).injective
    have hih : P_mat *ᵥ (transformedQuantizedState P_mat A B q κ hκ x₀ w s).ofLp =
        (quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
          (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s).ofLp :=
      congrArg WithLp.ofLp ih
    rw [transformedQuantizedState_succ, quantizedState_succ, transformedQuantizedControlInput_apply]
    change P_mat *ᵥ (A *ᵥ (transformedQuantizedState P_mat A B q κ hκ x₀ w s).ofLp +
      B *ᵥ (quantizedControlInput (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
        (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s).ofLp +
      (w s).ofLp) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hA_conj : (P_mat * A) *ᵥ (transformedQuantizedState P_mat A B q κ hκ x₀ w s).ofLp =
        (P_mat * A * P_mat⁻¹) *ᵥ
          (quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
            (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s).ofLp := by
      rw [← hih, Matrix.mulVec_mulVec, Matrix.mul_assoc (P_mat * A) P_mat⁻¹ P_mat,
        hPinvP, Matrix.mul_one]
    rw [hA_conj]
    rfl

private lemma isStochasticNoiseSequence_toEuclideanLin {d : ℕ}
    (P_mat : Matrix (Fin d) (Fin d) ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ}
    (hw : IsStochasticNoiseSequence P w C₄) :
    IsStochasticNoiseSequence P (fun s ω ↦ P_mat.toEuclideanLin (w s ω)) (‖P_mat‖ ^ 4 * C₄) := by
  have hpt4 : ∀ (s : ℕ) (ω : Ω),
      ‖P_mat.toEuclideanLin (w s ω)‖ ^ 4 ≤ ‖P_mat‖ ^ 4 * ‖w s ω‖ ^ 4 := fun s ω ↦
    (pow_le_pow_left₀ (norm_nonneg _) (P_mat.l2_opNorm_mulVec (w s ω)) 4).trans_eq
      (mul_pow ‖P_mat‖ ‖w s ω‖ 4)
  have hint4 : ∀ s, Integrable (fun ω ↦ ‖P_mat.toEuclideanLin (w s ω)‖ ^ 4) P := fun s ↦ by
    have hmeas : Measurable (fun ω ↦ ‖P_mat.toEuclideanLin (w s ω)‖ ^ 4) :=
      ((P_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        (hw.measurable s)).norm).pow_const 4
    refine ((hw.integrable_norm_pow_four s).const_mul (‖P_mat‖ ^ 4)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact hpt4 s ω
  exact
    { measurable := fun s ↦
        P_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (hw.measurable s)
      indep :=
        hw.indep.comp (fun _ ↦ P_mat.toEuclideanLin)
          (fun _ ↦ P_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable)
      integrable := fun s ↦
        (LinearMap.toContinuousLinearMap P_mat.toEuclideanLin).integrable_comp (hw.integrable s)
      mean_zero := fun s ↦ by
        change ∫ ω, (LinearMap.toContinuousLinearMap P_mat.toEuclideanLin) (w s ω) ∂P = 0
        rw [ContinuousLinearMap.integral_comp_comm _ (hw.integrable s), hw.mean_zero s, map_zero]
      integrable_norm_pow_four := hint4
      fourth_moment_le := fun s ↦ by
        calc
          ∫ ω, ‖P_mat.toEuclideanLin (w s ω)‖ ^ 4 ∂P
              ≤ ∫ ω, ‖P_mat‖ ^ 4 * ‖w s ω‖ ^ 4 ∂P :=
                integral_mono (hint4 s)
                  ((hw.integrable_norm_pow_four s).const_mul (‖P_mat‖ ^ 4)) (hpt4 s)
          _ = ‖P_mat‖ ^ 4 * ∫ ω, ‖w s ω‖ ^ 4 ∂P := integral_const_mul _ _
          _ ≤ ‖P_mat‖ ^ 4 * C₄ :=
              mul_le_mul_of_nonneg_left (hw.fourth_moment_le s) (pow_nonneg (norm_nonneg _) 4)
      bound_nonneg := mul_nonneg (pow_nonneg (norm_nonneg _) 4) hw.bound_nonneg }

private lemma left_inv_toEuclideanLin {d : ℕ}
    {P_mat Q_mat : Matrix (Fin d) (Fin d) ℝ} (hQP : Q_mat * P_mat = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    Q_mat.toEuclideanLin (P_mat.toEuclideanLin y) = y := by
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  change Q_mat *ᵥ (P_mat *ᵥ y.ofLp) = y.ofLp
  rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]

private lemma norm_le_opNorm_mul_of_left_inv {d : ℕ}
    {P_mat Q_mat : Matrix (Fin d) (Fin d) ℝ} (hQP : Q_mat * P_mat = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ≤ ‖Q_mat‖ * ‖P_mat.toEuclideanLin y‖ := by
  calc
    ‖y‖ = ‖Q_mat.toEuclideanLin (P_mat.toEuclideanLin y)‖ :=
        congrArg norm (left_inv_toEuclideanLin hQP y).symm
    _ ≤ ‖Q_mat‖ * ‖P_mat.toEuclideanLin y‖ := Q_mat.l2_opNorm_mulVec (P_mat.toEuclideanLin y)

private lemma transformedQuantizedState_eq_left_inv_mul {d m : ℕ}
    {P_mat Q_mat A : Matrix (Fin d) (Fin d) ℝ} (hQP : Q_mat * P_mat = 1) (hP : IsUnit P_mat)
    (B : Matrix (Fin d) (Fin m) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (κ : ℕ) (hκ : 0 < κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d)) (s : ℕ) :
    transformedQuantizedState P_mat A B q κ hκ x₀ w s =
      Q_mat.toEuclideanLin
        (quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
          (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k)) s) := by
  rw [← toEuclideanLin_transformedQuantizedState hP B q κ hκ x₀ w s,
    left_inv_toEuclideanLin hQP]

/-- **Similarity-transformed Lyapunov-stable theorem** (`quan_arx.tex:174`,
Ramponi et al. 2010, §3.4): if an invertible basis-change matrix $P_{\mathrm{mat}}$
conjugates $A$ to an orthogonal matrix $P_{\mathrm{mat}} A P_{\mathrm{mat}}^{-1} \in O(d)$, then
applying the $\kappa$-step quantized policy in $P_{\mathrm{mat}}$-coordinates yields uniformly
bounded controls and mean-square bounded states in the original coordinates. -/
theorem mean_square_bounded_of_lyapunovStable_conj {d m : ℕ}
    {P_mat A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r φ : ℝ} (hq : IsRadialQuantizer q r φ) (hq_ball : ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ r)
    (hP : IsUnit P_mat)
    (hA_orth : P_mat * A * P_mat⁻¹ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {κ : ℕ} (hκ : 0 < κ) (hrank : (Matrix.reachabilityMatrix A B κ).rank = d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {C₄ : ℝ} (hw : IsStochasticNoiseSequence P w C₄)
    (hr : Real.sqrt κ *
      ‖Matrix.reachabilityMatrix (P_mat * A * P_mat⁻¹) (1 : Matrix (Fin d) (Fin d) ℝ) κ‖ *
      (‖P_mat‖ ^ 4 * C₄) ^ ((1 : ℝ) / 4) / (Real.cos φ - Real.sin φ) < r)
    {U_max : ℝ}
    (hU : r / (Matrix.reachabilityMatrix (P_mat * A * P_mat⁻¹) (P_mat * B) κ)ᵀ.minSingularValue ≤
      U_max)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ (s : ℕ) (ω : Ω),
      ‖transformedQuantizedControlInput P_mat A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ≤ U_max) ∧
      ∃ γ' : ℝ, 0 < γ' ∧
        ∀ s : ℕ,
          Integrable
            (fun ω ↦ ‖transformedQuantizedState P_mat A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2) P ∧
            ∫ ω, ‖transformedQuantizedState P_mat A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2 ∂P ≤ γ' := by
  have hrank_conj :
      (Matrix.reachabilityMatrix (P_mat * A * P_mat⁻¹) (P_mat * B) κ).rank = d := by
    rw [Matrix.rank_reachabilityMatrix_conj hP A B κ, hrank]
  have hw_conj := isStochasticNoiseSequence_toEuclideanLin P_mat hw
  obtain ⟨hU_conj, γ_conj, hγ_pos, hms_conj⟩ :=
    mean_square_bounded_of_orthogonal hq hq_ball hA_orth hκ hrank_conj hw_conj hr hU
      (P_mat.toEuclideanLin x₀)
  have hdet : IsUnit P_mat.det := (Matrix.isUnit_iff_isUnit_det P_mat).mp hP
  have hPinvP : P_mat⁻¹ * P_mat = 1 := Matrix.nonsing_inv_mul P_mat hdet
  refine ⟨fun s ω ↦ hU_conj s ω, ‖P_mat⁻¹‖ ^ 2 * γ_conj + 1, by positivity, fun s ↦ ?_⟩
  let f_orig : Ω → ℝ := fun ω ↦
    ‖transformedQuantizedState P_mat A B q κ hκ x₀ (fun k ↦ w k ω) s‖ ^ 2
  let f_conj : Ω → ℝ := fun ω ↦
    ‖quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
      (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k ω)) s‖ ^ 2
  let cP : ℝ := ‖P_mat⁻¹‖ ^ 2
  have hpt : ∀ ω : Ω, f_orig ω ≤ cP * f_conj ω := fun ω ↦ by
    dsimp only [f_orig, f_conj, cP]
    rw [← toEuclideanLin_transformedQuantizedState hP B q κ hκ x₀ (fun k ↦ w k ω) s]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_opNorm_mul_of_left_inv hPinvP _) 2).trans_eq (mul_pow ‖P_mat⁻¹‖ _ 2)
  have hmeas_orig : Measurable f_orig := by
    have heq :
        (fun ω ↦ transformedQuantizedState P_mat A B q κ hκ x₀ (fun k ↦ w k ω) s) =
          fun ω ↦ P_mat⁻¹.toEuclideanLin
            (quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
              (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k ω)) s) := by
      funext ω
      exact transformedQuantizedState_eq_left_inv_mul hPinvP hP B q κ hκ x₀ (fun k ↦ w k ω) s
    have hf_eq : f_orig = fun ω ↦ ‖P_mat⁻¹.toEuclideanLin
        (quantizedState (P_mat * A * P_mat⁻¹) (P_mat * B) q κ hκ
          (P_mat.toEuclideanLin x₀) (fun k ↦ P_mat.toEuclideanLin (w k ω)) s)‖ ^ 2 := by
      ext ω
      dsimp only [f_orig]
      rw [congrFun heq ω]
    rw [hf_eq]
    exact ((P_mat⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (measurable_quantizedState _ _ hq.measurable κ hκ _
        (fun k ↦
          P_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (hw.measurable k))
        s)).norm).pow_const 2
  have hint_orig : Integrable f_orig P := by
    refine ((hms_conj s).1.const_mul cP).mono' hmeas_orig.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hint_orig, ?_⟩
  have h1 : ∫ ω, f_orig ω ∂P ≤ ∫ ω, cP * f_conj ω ∂P :=
    integral_mono hint_orig ((hms_conj s).1.const_mul cP) hpt
  have h2 : ∫ ω, cP * f_conj ω ∂P = cP * ∫ ω, f_conj ω ∂P :=
    integral_const_mul cP f_conj
  have h3 : cP * ∫ ω, f_conj ω ∂P ≤ cP * γ_conj :=
    mul_le_mul_of_nonneg_left (hms_conj s).2 (sq_nonneg _)
  have h4 : cP * γ_conj ≤ cP * γ_conj + 1 := le_add_of_nonneg_right zero_le_one
  exact h1.trans (h2.trans_le (h3.trans h4))

end MainTheorems

/-! ### 4. Concrete Section 3 Witness System -/

section Section3Example

private noncomputable def sec3A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos (Real.pi / 3), -Real.sin (Real.pi / 3)],
              ![Real.sin (Real.pi / 3), Real.cos (Real.pi / 3)]]

private noncomputable def sec3B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![0]]

private noncomputable def sec3Mu0 : Measure (Fin 2) :=
  (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1

private noncomputable def sec3W : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun s ω ↦ if ω s = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]

private lemma isProbabilityMeasure_sec3Mu0 : IsProbabilityMeasure sec3Mu0 := by
  refine ⟨?_⟩
  simp [sec3Mu0, ENNReal.inv_two_add_inv_two]

private lemma sec3A_mem_orthogonalGroup : sec3A ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sec3A, Matrix.mul_apply, Fin.sum_univ_two]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith
  · ring
  · ring
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith

private lemma sec3_rank_reachabilityMatrix :
    (Matrix.reachabilityMatrix sec3A sec3B 2).rank = 2 := by
  let R := Matrix.reachabilityMatrix sec3A sec3B 2
  have hR00 : R 0 (0, 0) = 1 / 2 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_pi_div_three]
  have hR01 : R 0 (1, 0) = 1 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply]
  have hR10 : R 1 (0, 0) = Real.sqrt 3 / 2 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_pi_div_three]
  have hR11 : R 1 (1, 0) = 0 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply]
  have hsurj : Function.Surjective R.mulVec := by
    intro y
    refine ⟨fun p ↦ if p = (0, 0) then (2 / Real.sqrt 3) * y 1
      else y 0 - (1 / Real.sqrt 3) * y 1, ?_⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hR00, hR01]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
      ring
    · simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hR10, hR11]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  have htop : LinearMap.range R.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [Matrix.rank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma sec3_isStochasticNoiseSequence :
    have : IsProbabilityMeasure sec3Mu0 := isProbabilityMeasure_sec3Mu0
    IsStochasticNoiseSequence (Measure.infinitePi (fun _ : ℕ ↦ sec3Mu0)) sec3W 1 := by
  have : IsProbabilityMeasure sec3Mu0 := isProbabilityMeasure_sec3Mu0
  let P := Measure.infinitePi (fun _ : ℕ ↦ sec3Mu0)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v₀, Fin.sum_univ_two]
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [v₁, Fin.sum_univ_two]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then v₀ else v₁
  have hX_meas : Measurable X := Measurable.of_discrete
  have hfun : ∀ s : ℕ, sec3W s = fun ω : ℕ → Fin 2 ↦ X (ω s) := fun _ ↦ rfl
  have hw_norm : ∀ s ω, ‖sec3W s ω‖ = 1 := fun s ω ↦ by
    dsimp only [sec3W]
    split_ifs <;> [exact hv₀_norm; exact hv₁_norm]
  exact
    { measurable := fun s ↦ by
        rw [hfun s]
        exact hX_meas.comp (measurable_pi_apply s)
      indep := by
        have hall : sec3W = fun s ω ↦ X (ω s) := rfl
        rw [hall]
        exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ sec3Mu0)
          (fun _ ↦ hX_meas)
      integrable := fun s ↦ by
        have hm : Measurable (sec3W s) := by
          rw [hfun s]; exact hX_meas.comp (measurable_pi_apply s)
        exact Integrable.of_bound hm.aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by rw [hw_norm])
      mean_zero := fun s ↦ by
        have hmap : P.map (fun ω : ℕ → Fin 2 ↦ ω s) = sec3Mu0 :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ sec3Mu0) s
        have hcomp : ∫ ω, X (ω s) ∂P = ∫ i, X i ∂sec3Mu0 := by
          rw [← hmap, integral_map (measurable_pi_apply s).aemeasurable
            hX_meas.aestronglyMeasurable]
        have hint_d0 : Integrable X ((1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2)) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        have hint_d1 : Integrable X ((1 / 2 : ENNReal) • Measure.dirac (1 : Fin 2)) :=
          (integrable_dirac (by simp)).smul_measure (by norm_num)
        rw [hfun s, hcomp,
          show sec3Mu0 = (1 / 2 : ENNReal) • Measure.dirac 0 +
            (1 / 2 : ENNReal) • Measure.dirac 1 from rfl,
          integral_add_measure hint_d0 hint_d1,
          integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
        apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
        ext i
        fin_cases i <;> simp [X, v₀, v₁]
      integrable_norm_pow_four := fun s ↦ by
        have hm : Measurable (fun ω ↦ ‖sec3W s ω‖ ^ 4) := by
          have hm0 : Measurable (sec3W s) := by
            rw [hfun s]; exact hX_meas.comp (measurable_pi_apply s)
          exact (hm0.norm).pow_const 4
        exact Integrable.of_bound hm.aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), hw_norm, one_pow])
      fourth_moment_le := fun s ↦ by
        have heq : (fun ω ↦ ‖sec3W s ω‖ ^ 4) = fun _ ↦ (1 : ℝ) := by
          ext ω; rw [hw_norm, one_pow]
        rw [heq, integral_const, probReal_univ, one_smul]
      bound_nonneg := zero_le_one }

private lemma sec3_radius_lt :
    Real.sqrt 2 * ‖Matrix.reachabilityMatrix sec3A (1 : Matrix (Fin 2) (Fin 2) ℝ) 2‖ *
      (1 : ℝ) ^ ((1 : ℝ) / 4) / (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) < 10 := by
  have hR_I_norm :
      ‖Matrix.reachabilityMatrix sec3A (1 : Matrix (Fin 2) (Fin 2) ℝ) 2‖ ≤ Real.sqrt 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
    let v₀' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ v (0, i))
    let v₁' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ v (1, i))
    have hv_sum : ‖v₀'‖ ^ 2 + ‖v₁'‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [v₀', v₁', PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hmul :
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.reachabilityMatrix sec3A (1 : Matrix (Fin 2) (Fin 2) ℝ) 2)) v =
          sec3A.toEuclideanLin v₀' + v₁' := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      ext i
      simp [Matrix.reachabilityMatrix_mulVec, Fin.sum_univ_two, Matrix.toEuclideanLin, v₀', v₁']
    have hAv₀ : ‖sec3A.toEuclideanLin v₀'‖ = ‖v₀'‖ :=
      Matrix.norm_toEuclideanLin_of_mem_orthogonalGroup sec3A_mem_orthogonalGroup v₀'
    have hcs : (‖v₀'‖ + ‖v₁'‖) ^ 2 ≤ (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← hv_sum]
      nlinarith [sq_nonneg (‖v₀'‖ - ‖v₁'‖)]
    have hle : ‖v₀'‖ + ‖v₁'‖ ≤ Real.sqrt 2 * ‖v‖ :=
      (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp hcs
    rw [hmul]
    exact (norm_add_le _ _).trans (by linarith)
  have hcos_sin : (1 / 2 : ℝ) < Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) := by
    have hpos : 0 < Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) :=
      cos_sub_sin_pos_of_mem_Ico (by positivity) (div_lt_div_of_pos_left Real.pi_pos
        (by norm_num) (by norm_num))
    have hsq :
        (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) ^ 2 =
          1 - Real.sin (Real.pi / 4) := by
      have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
      calc
        (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) ^ 2
            = (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2) -
                2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by ring
        _ = 1 - Real.sin (2 * (Real.pi / 8)) := by
              rw [Real.cos_sq_add_sin_sq, Real.sin_two_mul]
        _ = 1 - Real.sin (Real.pi / 4) := by rw [h2]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
      refine (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hgt : (1 / 2 : ℝ) ^ 2 < (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) ^ 2 := by
      rw [hsq, Real.sin_pi_div_four]
      linarith
    exact (sq_lt_sq₀ (by norm_num) hpos.le).mp hgt
  have hnum :
      Real.sqrt 2 * ‖Matrix.reachabilityMatrix sec3A (1 : Matrix (Fin 2) (Fin 2) ℝ) 2‖ *
        (1 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    rw [Real.one_rpow, mul_one]
    calc
      Real.sqrt 2 * ‖Matrix.reachabilityMatrix sec3A (1 : Matrix (Fin 2) (Fin 2) ℝ) 2‖
          ≤ Real.sqrt 2 * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left hR_I_norm (Real.sqrt_nonneg 2)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma sec3_div_minSingularValue_le :
    10 / (Matrix.reachabilityMatrix sec3A sec3B 2)ᵀ.minSingularValue ≤ 20 := by
  let R := Matrix.reachabilityMatrix sec3A sec3B 2
  have hR00 : R 0 (0, 0) = 1 / 2 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_pi_div_three]
  have hR01 : R 0 (1, 0) = 1 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply]
  have hR10 : R 1 (0, 0) = Real.sqrt 3 / 2 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_pi_div_three]
  have hR11 : R 1 (1, 0) = 0 := by
    simp [R, sec3A, sec3B, Matrix.reachabilityMatrix_apply]
  have hrank' : R.rank = Fintype.card (Fin 2) := by
    simpa [R] using sec3_rank_reachabilityMatrix
  have hpos_mp : 0 < R.minPosSingularValue :=
    Matrix.minPosSingularValue_pos_of_rank_eq_card hrank'
  have hR_ne : R ≠ 0 := Matrix.minPosSingularValue_pos_iff.mp hpos_mp
  have hRT_ne : Rᵀ ≠ 0 := fun h ↦ hR_ne (Matrix.transpose_eq_zero.mp h)
  obtain ⟨y, _, hy_norm, hy_eq⟩ :=
    Matrix.exists_unit_mem_orthogonal_ker_norm_toEuclideanLin_eq_minPosSingularValue hRT_ne
  have hmp_eq : Rᵀ.minPosSingularValue = Rᵀ.minSingularValue := by
    rw [← Matrix.minPosSingularValue_eq_minSingularValue_transpose_of_rank_eq_card hrank']
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.minPosSingularValue_conjTranspose R
  have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ ‖Rᵀ.toEuclideanLin y‖ ^ 2 := by
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y
      rw [hy_norm, one_pow] at h1
      simpa [Fin.sum_univ_two] using h1.symm
    have hRT_sq :
        ‖Rᵀ.toEuclideanLin y‖ ^ 2 =
          ((1 / 2) * y 0 + (Real.sqrt 3 / 2) * y 1) ^ 2 + y 0 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hR00, hR01, hR10, hR11]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hRT_sq]
    nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * y 0 + (1 / 2) * y 1)]
  have hle_norm : (1 / 2 : ℝ) ≤ ‖Rᵀ.toEuclideanLin y‖ :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq_ge
  have hσ_ge : (1 / 2 : ℝ) ≤ Rᵀ.minSingularValue := by linarith [hy_eq, hmp_eq]
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **Concrete Section 3 witness** (`quan_arx.tex:258–275`): for the planar rotation system
$A = \begin{pmatrix} \cos(\pi/3) & -\sin(\pi/3) \\ \sin(\pi/3) & \cos(\pi/3) \end{pmatrix}
\in O(2)$, $B = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, $x_0 = (10, 10)^\top$, $\kappa = 2$,
the $8$-sector radial quantizer `sectorQuantizer2D 10 8` ($r = 10$, $\varphi = \pi / 8$),
$U_{\max} = 20$, and an i.i.d. zero-mean bounded-fourth-moment disturbance ($C_4 = 1$) on
$\Omega = \mathbb{N} \to \mathrm{Fin}\;2$, every closed-loop control satisfies $\|u_s\|_2 \le 20$
and the states are uniformly mean-square bounded across all $s \in \mathbb{N}$. -/
theorem mean_square_bounded_example_sec3 :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![Real.cos (Real.pi / 3), -Real.sin (Real.pi / 3)],
                  ![Real.sin (Real.pi / 3), Real.cos (Real.pi / 3)]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := sectorQuantizer2D 10 8
    let μ₀ : Measure (Fin 2) :=
      (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
    let P : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
    let w : ℕ → (ℕ → Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun s ω ↦ if ω s = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]
    IsProbabilityMeasure P ∧
      IsStochasticNoiseSequence P w 1 ∧
      (∀ (s : ℕ) (ω : ℕ → Fin 2),
        ‖quantizedControlInput A B q 2 (by decide) x₀ (fun k ↦ w k ω) s‖ ≤ 20) ∧
      ∃ γ' : ℝ, 0 < γ' ∧
        ∀ s : ℕ,
          Integrable
            (fun ω ↦ ‖quantizedState A B q 2 (by decide) x₀ (fun k ↦ w k ω) s‖ ^ 2) P ∧
            ∫ ω, ‖quantizedState A B q 2 (by decide) x₀ (fun k ↦ w k ω) s‖ ^ 2 ∂P ≤ γ' := by
  intro A B x₀ q μ₀ P w
  have hA_eq : A = sec3A := rfl
  have hB_eq : B = sec3B := rfl
  have hP_eq : P = Measure.infinitePi (fun _ : ℕ ↦ sec3Mu0) := rfl
  have hw_eq : w = sec3W := rfl
  have : IsProbabilityMeasure sec3Mu0 := isProbabilityMeasure_sec3Mu0
  have hP_prob : IsProbabilityMeasure P := by
    rw [hP_eq]; infer_instance
  have hq : IsRadialQuantizer q 10 (Real.pi / 8) :=
    isRadialQuantizer_sectorQuantizer2D_eight (by norm_num : (0 : ℝ) < 10)
  have hq_ball : ∀ z, ‖z‖ ≤ 10 → ‖q z‖ ≤ 10 := fun z _ ↦ by
    dsimp only [q]
    rw [sectorQuantizer2D_def]
    split_ifs with h8 hle
    · rw [norm_sectorBin2D (by norm_num)]
    · simp
    · simp
  rw [hA_eq, hB_eq, hP_eq, hw_eq]
  obtain ⟨hctrl, hstate⟩ :=
    mean_square_bounded_of_orthogonal hq hq_ball sec3A_mem_orthogonalGroup (by decide)
      sec3_rank_reachabilityMatrix sec3_isStochasticNoiseSequence sec3_radius_lt
      sec3_div_minSingularValue_le x₀
  exact ⟨by rw [← hP_eq]; exact hP_prob, sec3_isStochasticNoiseSequence, hctrl, hstate⟩

end Section3Example

end Papers.arxiv_1103_4959

end
