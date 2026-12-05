module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiongping Dai, Yu Huang, and Mingqing Xiao,
"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems", arXiv:1108.0239 (v1), https://arxiv.org/abs/1108.0239. Original paper copyright (c)
2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.WeakLyapunov
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trajectory and Matrix $\omega$-Limit Sets and Quadratic Limit Roots

Formalization of Sections 3.1, 3.2, and the first part of Section 3.3 (through Proposition 3.7) of
Xiongping Dai, Yu Huang, and Mingqing Xiao, *"Stability Criteria via Common Non-strict Lyapunov
Matrix for Discrete-time Linear Switched Systems"* (`arXiv:1108.0239v1`), covering:
1. Trajectory $\omega$-limit sets $\omega(x_0, \sigma)$, characterization of switched stability via
   $\omega(x_0, \sigma) = \{0\}$, and extremal-norm sphere containment and subsequential zero-limit
   equivalence for product-bounded systems.
2. Continuous matrix cocycle state-space splitting on separable metrizable spaces and exponential
   dichotomy at weakly Birkhoff recurrent points.
3. Matrix $\omega$-limit sets $\omega(\sigma)$, quadratic invariance $M^{\mathsf{T}} P M =
   N^{\mathsf{T}} P N$, the symmetric positive-semidefinite quadratic limit root
   $Q_\sigma = (M^{\mathsf{T}} P M)^{1/2}$, the stable subspace $E^s(\sigma) = \ker(Q_\sigma)$, and
   asymptotic Lyapunov norm convergence $\|S_{\sigma_n} \cdots S_{\sigma_1} x_0\|_P \to
   \|Q_\sigma x_0\|_2$ (plus the direct sum $\mathbb{R}^d = E^s(\sigma) \oplus
   \mathrm{Im}(Q_\sigma)$ when $Q_\sigma$ is idempotent).

## Main declarations

* `Papers.arxiv_1108_0239.switchedStateOmegaLimit`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_iff_forall_switchedStateOmegaLimit_eq_zero`,
  `Papers.arxiv_1108_0239.isCompact_and_sphere_switchedStateOmegaLimit_of_matrixOpNorm_le_one`,
  `Papers.arxiv_1108_0239.isCompact_and_sphere_switchedStateOmegaLimit`,
  `Papers.arxiv_1108_0239.tendsto_switchedProd_mulVec_zero_iff_subseq`.
* `Papers.arxiv_1108_0239.exists_isCompl_cocycle_splitting_of_metrizable_isRecurrentPt`,
  `Papers.arxiv_1108_0239.exists_cocycle_exp_decay_or_norm_eq_one_of_isWeaklyBirkhoffRecurrentPt`.
* `Papers.arxiv_1108_0239.switchedMatrixOmegaLimit`,
  `Papers.arxiv_1108_0239.isCompact_switchedMatrixOmegaLimit`,
  `Papers.arxiv_1108_0239.switchedMatrixOmegaLimit_nonempty`,
  `Papers.arxiv_1108_0239.exists_isIdempotentElem_switchedMatrixOmegaLimit_of_isRecurrentPt`,
  `Papers.arxiv_1108_0239.switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit`,
  `Papers.arxiv_1108_0239.transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit`.
* `Papers.arxiv_1108_0239.switchedLimitQuadRoot`,
  `Papers.arxiv_1108_0239.switchedStableSubmodule`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_iff_switchedLimitQuadRoot_eq_zero`,
  `Papers.arxiv_1108_0239.tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot`,
  `Papers.arxiv_1108_0239.switchedStableSubmodule_eq_ker_switchedLimitQuadRoot`,
  `Papers.arxiv_1108_0239.isCompl_switchedStableSubmodule_range_quadRoot_of_isIdempotentElem`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 3.1, Definition 3.1 (lines 424--434): `switchedStateOmegaLimit`,
  `switchedStateOmegaLimit_def`, `mem_switchedStateOmegaLimit_iff`,
  `mem_switchedStateOmegaLimit_iff_exists_strictMono`,
  `isSwitchedStableAt_iff_forall_switchedStateOmegaLimit_eq_zero`.
* Section 3.1, Lemma 3.2: `isCompact_and_sphere_switchedStateOmegaLimit_of_matrixOpNorm_le_one`,
  `tendsto_switchedProd_mulVec_zero_iff_subseq_of_matrixOpNorm_le_one`,
  `isCompact_and_sphere_switchedStateOmegaLimit`,
  `tendsto_switchedProd_mulVec_zero_iff_subseq`.
* Section 3.2, Theorem 3.3: `exists_isCompl_cocycle_splitting_of_metrizable_isRecurrentPt`.
* Section 3.2, Theorem 3.4:
  `exists_cocycle_exp_decay_or_norm_eq_one_of_isWeaklyBirkhoffRecurrentPt`.
* Section 3.3, Definition 3.5 (lines 596--604): `switchedMatrixOmegaLimit`,
  `switchedMatrixOmegaLimit_def`, `mem_switchedMatrixOmegaLimit_iff`,
  `mem_switchedMatrixOmegaLimit_iff_exists_strictMono`, `isCompact_switchedMatrixOmegaLimit`,
  `switchedMatrixOmegaLimit_nonempty`,
  `exists_isIdempotentElem_switchedMatrixOmegaLimit_of_isRecurrentPt`.
* Section 3.3, Lemma 3.6: `exists_lyapunovOpNorm_eq_of_switchedMatrixOmegaLimit`,
  `exists_lyapunovOpNorm_eq_zero_or_one_of_isRecurrentPt`,
  `switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit`,
  `transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit`.
* Section 3.3, Eq. (3.1), Proposition 3.7, and line 723: `switchedLimitQuadRoot`,
  `switchedLimitQuadRoot_def`, `switchedLimitQuadRoot_eq_of_mem`, `isSymm_switchedLimitQuadRoot`,
  `posSemidef_switchedLimitQuadRoot`, `switchedLimitQuadRoot_sq_eq_of_mem`,
  `isSwitchedStableAt_iff_switchedLimitQuadRoot_eq_zero`,
  `tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot`,
  `tendsto_lyapunovVecNorm_switchedProd_of_mem`,
  `tendsto_and_stableSubmodule_of_switchedLimitQuadRoot_ne_zero`,
  `switchedStableSubmodule_eq_ker_switchedLimitQuadRoot`,
  `isCompl_switchedStableSubmodule_range_quadRoot_of_isIdempotentElem`.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Function Set Matrix Dynamics SymbolicDynamics.FullShift
open scoped Matrix Topology

/-! ### 1. Trajectory $\omega$-limit sets and product-bounded sphere containment -/

section StateOmegaLimit

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ}

/-- Trajectory $\omega$-limit set $\omega(x_0, \sigma) \subseteq \mathbb{R}^\iota$ of `S` at `x₀`
and `σ`, defined as the cluster points of `n ↦ switchedProd S σ n *ᵥ x₀` along `atTop`. -/
def switchedStateOmegaLimit (S : κ → Matrix ι ι ℝ) (x₀ : ι → ℝ) (σ : ℕ → κ) : Set (ι → ℝ) :=
  {y | MapClusterPt y atTop (fun n ↦ switchedProd S σ n *ᵥ x₀)}

/-- Definitional unfolding of `switchedStateOmegaLimit`. -/
theorem switchedStateOmegaLimit_def (S : κ → Matrix ι ι ℝ) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    switchedStateOmegaLimit S x₀ σ =
      {y | MapClusterPt y atTop (fun n ↦ switchedProd S σ n *ᵥ x₀)} := by rfl

@[simp, grind =]
theorem mem_switchedStateOmegaLimit_iff {x₀ y : ι → ℝ} {σ : ℕ → κ} :
    y ∈ switchedStateOmegaLimit S x₀ σ ↔
      MapClusterPt y atTop (fun n ↦ switchedProd S σ n *ᵥ x₀) := by rfl

/-- Sequential characterization of `switchedStateOmegaLimit`. -/
theorem mem_switchedStateOmegaLimit_iff_exists_strictMono {x₀ y : ι → ℝ} {σ : ℕ → κ} :
    y ∈ switchedStateOmegaLimit S x₀ σ ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 y) := by
  rw [mem_switchedStateOmegaLimit_iff]
  exact ⟨fun h ↦ subseq_tendsto_of_neBot h,
    fun ⟨_, hn_mono, hn_lim⟩ ↦ MapClusterPt.of_comp hn_mono.tendsto_atTop hn_lim.mapClusterPt⟩

/-- Every trajectory $\omega$-limit set `switchedStateOmegaLimit S x₀ σ` is closed in `ι → ℝ`. -/
theorem isClosed_switchedStateOmegaLimit (S : κ → Matrix ι ι ℝ) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    IsClosed (switchedStateOmegaLimit S x₀ σ) := isClosed_setOfPred_clusterPt

private lemma exists_strictMono_nat_of_step {P : ℕ → ℕ → Prop}
    (hstep : ∀ k prev : ℕ, ∃ t > prev, P k t) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ k : ℕ, P k (p k) := by
  choose nxt hnxt_gt hnxt_P using hstep
  let p : ℕ → ℕ := fun k ↦ Nat.rec (nxt 0 0) (fun j acc ↦ nxt (j + 1) acc) k
  refine ⟨p, strictMono_nat_of_lt_succ fun j ↦ hnxt_gt (j + 1) (p j), fun k ↦ ?_⟩
  cases k <;> [exact hnxt_P 0 0; exact hnxt_P _ (p _)]

/-- Over `[Finite κ]`, `IsSwitchedStableAt S σ ↔ ∀ x₀, switchedStateOmegaLimit S x₀ σ = {0}`. -/
theorem isSwitchedStableAt_iff_forall_switchedStateOmegaLimit_eq_zero [Finite κ] {σ : ℕ → κ} :
    IsSwitchedStableAt S σ ↔ ∀ x₀ : ι → ℝ, switchedStateOmegaLimit S x₀ σ = {0} := by
  rw [isSwitchedStableAt_iff_forall_mulVec]
  refine ⟨fun h x₀ ↦ Set.ext fun y ↦ ?_, fun hω x₀ ↦ ?_⟩
  · rw [mem_switchedStateOmegaLimit_iff_exists_strictMono, mem_singleton_iff]
    exact ⟨fun ⟨n, hn_mono, hn_lim⟩ ↦
      tendsto_nhds_unique hn_lim ((h x₀).comp hn_mono.tendsto_atTop),
      fun hy ↦ ⟨id, strictMono_id, hy ▸ h x₀⟩⟩
  · classical
    have _ : Nonempty κ := ⟨σ 0⟩
    cases nonempty_fintype κ
    let x : ℕ → ι → ℝ := fun n ↦ switchedProd S σ n *ᵥ x₀
    let v : Seminorm ℝ (ι → ℝ) := normSeminorm ℝ (ι → ℝ)
    have hv0 : ∀ z : ι → ℝ, v z = 0 → z = 0 := fun _ hz ↦ norm_eq_zero.mp hz
    let C : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun k : κ ↦ v.matrixOpNorm (S k))
    have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    have hstep_norm : ∀ n : ℕ, ‖x (n + 1)‖ ≤ C * ‖x n‖ := fun n ↦ by
      have hk : v.matrixOpNorm (S (σ n)) ≤ C :=
        (Finset.le_sup' (fun k : κ ↦ v.matrixOpNorm (S k)) (Finset.mem_univ (σ n))).trans
          (le_max_right _ _)
      have h1 := (v.apply_mulVec_le_matrixOpNorm hv0 (S (σ n)) (x n)).trans
        (mul_le_mul_of_nonneg_right hk (apply_nonneg v (x n)))
      have h2 : x (n + 1) = S (σ n) *ᵥ x n := by simp [x, switchedProd_succ, mulVec_mulVec]
      rw [h2]; simpa only [v, coe_normSeminorm] using h1
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    rcases hnot with ⟨ε, hε_pos, hfreq_ge⟩
    have h0_mem : (0 : ι → ℝ) ∈ switchedStateOmegaLimit S x₀ σ := by simp [hω x₀]
    obtain ⟨q, hq_mono, hq_lim⟩ := mem_switchedStateOmegaLimit_iff_exists_strictMono.mp h0_mem
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hq_lim) ε hε_pos
    obtain ⟨p, hp_mono, hp⟩ := exists_strictMono_nat_of_step
      (P := fun _ t ↦ ε ≤ ‖x t‖ ∧ ‖x t‖ ≤ C * ε) fun _ prev ↦ by
        let idx := max N₀ (prev + 1)
        have hlt_q : ‖x (q idx)‖ < ε := by
          simpa [dist_zero_right] using hN₀ idx (le_max_left _ _)
        have hq_gt : prev < q idx := lt_of_lt_of_le (Nat.lt_succ_self prev)
          ((le_max_right N₀ (prev + 1)).trans (hq_mono.id_le idx))
        obtain ⟨m, hm_ge, hm_norm⟩ := hfreq_ge (q idx)
        have hex_j : ∃ j : ℕ, ε ≤ ‖x (q idx + j)‖ :=
          ⟨m - q idx, by rw [Nat.add_sub_of_le hm_ge]; simpa [dist_zero_right] using hm_norm⟩
        let j₀ : ℕ := Nat.find hex_j
        have hj₀_spec : ε ≤ ‖x (q idx + j₀)‖ := Nat.find_spec hex_j
        have hj₀_ne : j₀ ≠ 0 := fun hz ↦ by rw [hz, add_zero] at hj₀_spec; linarith
        let r : ℕ := j₀ - 1
        have hr_succ : r + 1 = j₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀_ne)
        have hr_lt : ‖x (q idx + r)‖ < ε := by
          by_contra! hge; exact Nat.find_min hex_j (by omega : r < j₀) hge
        refine ⟨q idx + j₀, by omega, hj₀_spec, ?_⟩
        rw [← hr_succ, ← add_assoc]
        exact (hstep_norm (q idx + r)).trans (mul_le_mul_of_nonneg_left hr_lt.le hC_pos.le)
    obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ι → ℝ) (C * ε)).tendsto_subseq (x := fun i ↦ x (p i)) fun i ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hp i).2
    have hy_mem : y ∈ switchedStateOmegaLimit S x₀ σ :=
      mem_switchedStateOmegaLimit_iff_exists_strictMono.mpr ⟨p ∘ φ, hp_mono.comp hφ_mono, hφ_lim⟩
    have hy0 : y = 0 := by simpa [hω x₀] using hy_mem
    subst hy0
    have hnorm0 : Tendsto (fun i ↦ ‖x (p (φ i))‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hφ_lim
    linarith [ge_of_tendsto hnorm0 (Eventually.of_forall fun i ↦ (hp (φ i)).1)]

private lemma antitone_apply_switchedProd_mulVec {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) (x₀ : ι → ℝ)
    (σ : ℕ → κ) : Antitone fun n : ℕ ↦ v (switchedProd S σ n *ᵥ x₀) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [switchedProd_succ, ← mulVec_mulVec]
    exact (v.apply_mulVec_le_matrixOpNorm hv0 _ _).trans
      ((mul_le_mul_of_nonneg_right (hS (σ n)) (apply_nonneg v _)).trans_eq (one_mul _))

private lemma tendsto_apply_switchedProd_mulVec_of_matrixOpNorm_le_one {v : Seminorm ℝ (ι → ℝ)}
    (hv0 : ∀ x, v x = 0 → x = 0) (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) (x₀ : ι → ℝ)
    (σ : ℕ → κ) : ∃ r ≥ (0 : ℝ), Tendsto (fun n ↦ v (switchedProd S σ n *ᵥ x₀)) atTop (𝓝 r) :=
  ⟨⨅ n : ℕ, v (switchedProd S σ n *ᵥ x₀), Real.iInf_nonneg fun _ ↦ apply_nonneg v _,
    tendsto_atTop_ciInf (antitone_apply_switchedProd_mulVec hv0 hS x₀ σ)
      ⟨0, by rintro _ ⟨_, rfl⟩; exact apply_nonneg v _⟩⟩

/-- Under a contracting vector norm `v` (`∀ k, v.matrixOpNorm (S k) ≤ 1`),
`switchedStateOmegaLimit S x₀ σ` is compact, nonempty, and contained in `{x | v x = r}` (`r ≥ 0`).
-/
theorem isCompact_and_sphere_switchedStateOmegaLimit_of_matrixOpNorm_le_one
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    IsCompact (switchedStateOmegaLimit S x₀ σ) ∧
      (switchedStateOmegaLimit S x₀ σ).Nonempty ∧
      ∃ r ≥ (0 : ℝ), switchedStateOmegaLimit S x₀ σ ⊆ {x | v x = r} := by
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := v.exists_pos_mul_norm_le_and_le_mul_norm hv0
  have hanti := antitone_apply_switchedProd_mulVec hv0 hS x₀ σ
  let R : ℝ := c₁⁻¹ * v x₀
  have htraj_ball : ∀ n : ℕ, switchedProd S σ n *ᵥ x₀ ∈ Metric.closedBall (0 : ι → ℝ) R :=
    fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_inv_mul_iff₀ hc₁).mpr ((hbd _).1.trans (by simpa using hanti (Nat.zero_le n)))
  have hsub_ball : switchedStateOmegaLimit S x₀ σ ⊆ Metric.closedBall (0 : ι → ℝ) R :=
    fun y hy ↦ by
      obtain ⟨n, _, hn_lim⟩ := mem_switchedStateOmegaLimit_iff_exists_strictMono.mp hy
      exact Metric.isClosed_closedBall.mem_of_tendsto hn_lim
        (Eventually.of_forall fun i ↦ htraj_ball (n i))
  obtain ⟨y₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq htraj_ball
  obtain ⟨r, hr_nonneg, hr_lim⟩ :=
    tendsto_apply_switchedProd_mulVec_of_matrixOpNorm_le_one hv0 hS x₀ σ
  refine ⟨(isCompact_closedBall (0 : ι → ℝ) R).of_isClosed_subset
      (isClosed_switchedStateOmegaLimit S x₀ σ) hsub_ball,
    ⟨y₀, mem_switchedStateOmegaLimit_iff_exists_strictMono.mpr ⟨φ, hφ_mono, hφ_lim⟩⟩,
    r, hr_nonneg, fun y hy ↦ ?_⟩
  obtain ⟨n, hn_mono, hn_lim⟩ := mem_switchedStateOmegaLimit_iff_exists_strictMono.mp hy
  exact tendsto_nhds_unique ((v.continuous_of_fintype.tendsto y).comp hn_lim)
    (hr_lim.comp hn_mono.tendsto_atTop)

/-- Under `∀ k, v.matrixOpNorm (S k) ≤ 1`, `switchedProd S σ n *ᵥ x₀ → 0` iff some subsequence
converges to `0`. -/
theorem tendsto_switchedProd_mulVec_zero_iff_subseq_of_matrixOpNorm_le_one
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hS : ∀ k : κ, v.matrixOpNorm (S k) ≤ 1) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    Tendsto (fun n ↦ switchedProd S σ n *ᵥ x₀) atTop (𝓝 0) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ⟨id, strictMono_id, h⟩, fun ⟨n, hn_mono, hn_lim⟩ ↦ ?_⟩
  obtain ⟨r, -, hr_lim⟩ := tendsto_apply_switchedProd_mulVec_of_matrixOpNorm_le_one hv0 hS x₀ σ
  have hv_sub : Tendsto (fun i ↦ v (switchedProd S σ (n i) *ᵥ x₀)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (v.continuous_of_fintype.tendsto 0).comp hn_lim
  have hr0 : r = 0 := tendsto_nhds_unique (hr_lim.comp hn_mono.tendsto_atTop) hv_sub
  exact (v.tendsto_zero_iff_apply_tendsto_zero hv0).mpr (hr0 ▸ hr_lim)

private lemma extremalSeminorm_matrixOpNorm_le_one [Nonempty κ] (hS : IsProductBounded S) (k : κ) :
    hS.extremalSeminorm.matrixOpNorm (S k) ≤ 1 := by
  rw [hS.extremalSeminorm.matrixOpNorm_le_iff
    (fun _ hx ↦ hS.extremalSeminorm_eq_zero_iff.mp hx) zero_le_one]
  intro x; rw [one_mul]; exact hS.extremalSeminorm_mulVec_le k x

/-- For product-bounded `S` over `[Nonempty κ]`, `switchedStateOmegaLimit S x₀ σ` is compact,
nonempty, and contained in a sphere of `hS.extremalSeminorm`. -/
theorem isCompact_and_sphere_switchedStateOmegaLimit [Nonempty κ]
    (hS : IsProductBounded S) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    IsCompact (switchedStateOmegaLimit S x₀ σ) ∧
      (switchedStateOmegaLimit S x₀ σ).Nonempty ∧
      ∃ r ≥ (0 : ℝ), switchedStateOmegaLimit S x₀ σ ⊆ {x | hS.extremalSeminorm x = r} :=
  isCompact_and_sphere_switchedStateOmegaLimit_of_matrixOpNorm_le_one
    (fun _ hx ↦ hS.extremalSeminorm_eq_zero_iff.mp hx)
    (extremalSeminorm_matrixOpNorm_le_one hS) x₀ σ

/-- For product-bounded `S`, `switchedProd S σ n *ᵥ x₀ → 0` iff some subsequence tends to `0`. -/
theorem tendsto_switchedProd_mulVec_zero_iff_subseq
    (hS : IsProductBounded S) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    Tendsto (fun n ↦ switchedProd S σ n *ᵥ x₀) atTop (𝓝 0) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 0) := by
  have _ : Nonempty κ := ⟨σ 0⟩
  exact tendsto_switchedProd_mulVec_zero_iff_subseq_of_matrixOpNorm_le_one
    (fun _ hx ↦ hS.extremalSeminorm_eq_zero_iff.mp hx)
    (extremalSeminorm_matrixOpNorm_le_one hS) x₀ σ

end StateOmegaLimit

/-! ### 2. Extremal-norm cocycle splitting and weak Birkhoff recurrence dichotomy -/

/-- On a separable metrizable space `Ω`, for continuous `T : Ω → Ω` and `A : Ω → Matrix ι ι ℝ`
uniformly contractive under `v`, every recurrent point `w` of `T` induces a direct sum `Es ⊕ Ec`
characterized by `v (matrixCocycle T A n w *ᵥ x) → 0` on `Es` and `v`-invariance on `Ec`. -/
theorem exists_isCompl_cocycle_splitting_of_metrizable_isRecurrentPt
    {Ω ι : Type*} [TopologicalSpace Ω] [TopologicalSpace.SeparableSpace Ω]
    [TopologicalSpace.MetrizableSpace Ω] [Fintype ι] [DecidableEq ι]
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} (hT : Continuous T) (hA : Continuous A)
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsRecurrentPt T w) :
    ∃ Es Ec : Submodule ℝ (ι → ℝ),
      IsCompl Es Ec ∧
      (∀ x : ι → ℝ, x ∈ Es ↔
        Tendsto (fun n ↦ v (matrixCocycle T A n w *ᵥ x)) atTop (𝓝 0)) ∧
      (∀ x ∈ Ec, ∀ n ≥ 1, v (matrixCocycle T A n w *ᵥ x) = v x) := by
  let _ : UniformSpace Ω := TopologicalSpace.pseudoMetrizableSpaceUniformity Ω
  have _ : (_root_.uniformity Ω).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated Ω
  have _ : SecondCountableTopology Ω := UniformSpace.secondCountable_of_separable Ω
  obtain ⟨Es, Ec, hcompl, hEs, _, hEc, _⟩ :=
    exists_isCompl_tendsto_zero_and_norm_eq_of_isRecurrentPt hT hA hv0 hbdd hw
  exact ⟨Es, Ec, hcompl, hEs, fun x hx n _ ↦ hEc x hx n⟩

/-- On a metric space `Ω`, for continuous `T` and `A` (`[Nonempty ι]`) uniformly contractive under
`v`, every weakly Birkhoff recurrent point `w` satisfies either exponential operator-norm decay at
`w` or `v.matrixOpNorm (matrixCocycle T A n (T^[i] w)) = 1` along the forward orbit of `w`. -/
theorem exists_cocycle_exp_decay_or_norm_eq_one_of_isWeaklyBirkhoffRecurrentPt
    {Ω ι : Type*} [MetricSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Ω → Ω} {A : Ω → Matrix ι ι ℝ} (hT : Continuous T) (hA : Continuous A)
    {v : Seminorm ℝ (ι → ℝ)} (hv0 : ∀ x, v x = 0 → x = 0)
    (hbdd : ∀ n ≥ 1, ∀ u : Ω, v.matrixOpNorm (matrixCocycle T A n u) ≤ 1)
    {w : Ω} (hw : IsWeaklyBirkhoffRecurrentPt T w) :
    (∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n ≥ 1, v.matrixOpNorm (matrixCocycle T A n w) ≤ C * γ ^ n) ∨
    (∀ (i : ℕ), ∀ n ≥ 1, v.matrixOpNorm (matrixCocycle T A n (T^[i] w)) = 1) :=
  exists_exp_decay_or_matrixOpNorm_eq_one_of_isWeaklyBirkhoffRecurrentPt hT hA hv0 hbdd hw

/-! ### 3. Matrix $\omega$-limit sets, quadratic limit root $Q_\sigma$, and stable subspace -/

private lemma firstCountableTopology_matrix {ι : Type*} [Finite ι] :
    FirstCountableTopology (Matrix ι ι ℝ) :=
  (Homeomorph.mk ⟨fun M i j ↦ M i j, Matrix.of, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j)
    continuous_id.matrixOf).isInducing.firstCountableTopology

private lemma continuous_eval_zero_matrix {κ ι : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
    (S : κ → Matrix ι ι ℝ) : Continuous (fun τ : ℕ → κ ↦ S (τ 0)) :=
  continuous_of_discreteTopology.comp (continuous_apply 0)

private lemma dotProduct_conj_mulVec_eq {ι : Type*} [Fintype ι] (P M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Mᵀ * P * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma posSemidef_transpose_mul_mul {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (M : Matrix ι ι ℝ) : (Mᵀ * P * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hP.conjTranspose_mul_mul_same M

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  let D : Matrix ι ι ℝ := A - B
  have hD_symm : D.IsSymm := hA.sub hB
  have hD_quad : ∀ x : ι → ℝ, x ⬝ᵥ (D *ᵥ x) = 0 := fun x ↦ by
    simp only [D, sub_mulVec, dotProduct_sub, h x, sub_self]
  have hD_bilin : ∀ x y : ι → ℝ, x ⬝ᵥ (D *ᵥ y) = 0 := fun x y ↦ by
    have hxy := hD_quad (x + y)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hD_quad x, hD_quad y,
      zero_add, add_zero] at hxy
    have hsymm : y ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (D *ᵥ y) := by
      rw [dotProduct_mulVec, ← vecMul_transpose, hD_symm.eq, dotProduct_comm]
    linarith
  ext i j
  have hij := hD_bilin (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, single_dotProduct, one_mul] at hij
  exact sub_eq_zero.mp hij

section MatrixOmegaLimitAndQuadRoot

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}

/-- Matrix $\omega$-limit set $\omega(\sigma) \subseteq M_\iota(\mathbb{R})$ of `S` along `σ`. -/
def switchedMatrixOmegaLimit (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) : Set (Matrix ι ι ℝ) :=
  {M | MapClusterPt M atTop (switchedProd S σ)}

/-- Definitional unfolding of `switchedMatrixOmegaLimit`. -/
theorem switchedMatrixOmegaLimit_def (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    switchedMatrixOmegaLimit S σ = {M | MapClusterPt M atTop (switchedProd S σ)} := by rfl

@[simp, grind =]
theorem mem_switchedMatrixOmegaLimit_iff {σ : ℕ → κ} {M : Matrix ι ι ℝ} :
    M ∈ switchedMatrixOmegaLimit S σ ↔ MapClusterPt M atTop (switchedProd S σ) := by rfl

/-- Sequential characterization of `switchedMatrixOmegaLimit`. -/
theorem mem_switchedMatrixOmegaLimit_iff_exists_strictMono {σ : ℕ → κ} {M : Matrix ι ι ℝ} :
    M ∈ switchedMatrixOmegaLimit S σ ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i ↦ switchedProd S σ (n i)) atTop (𝓝 M) := by
  have _ := firstCountableTopology_matrix (ι := ι)
  rw [mem_switchedMatrixOmegaLimit_iff]
  exact ⟨fun h ↦ subseq_tendsto_of_neBot h,
    fun ⟨_, hn_mono, hn_lim⟩ ↦ MapClusterPt.of_comp hn_mono.tendsto_atTop hn_lim.mapClusterPt⟩

/-- Every matrix $\omega$-limit set `switchedMatrixOmegaLimit S σ` is closed. -/
theorem isClosed_switchedMatrixOmegaLimit (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    IsClosed (switchedMatrixOmegaLimit S σ) := isClosed_setOfPred_clusterPt

private lemma isCompact_setOf_lyapunovOpNorm_le_one (hP : P.PosDef) :
    IsCompact {M : Matrix ι ι ℝ | lyapunovOpNorm P M ≤ 1} := by
  simpa only [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm] using
    hP.posSemidef.toLyapunovSeminorm.isCompact_setOf_matrixOpNorm_le_one
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero

private lemma continuous_lyapunovOpNorm (hP : P.PosDef) :
    Continuous (lyapunovOpNorm P : Matrix ι ι ℝ → ℝ) :=
  (hP.posSemidef.toLyapunovSeminorm.continuous_matrixOpNorm
    hP.eq_zero_of_toLyapunovSeminorm_eq_zero).congr
    fun M ↦ hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm M

/-- Every limit matrix `M ∈ switchedMatrixOmegaLimit S σ` satisfies `lyapunovOpNorm P M ≤ 1`. -/
theorem lyapunovOpNorm_le_one_of_mem_switchedMatrixOmegaLimit
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ} {M : Matrix ι ι ℝ}
    (hM : M ∈ switchedMatrixOmegaLimit S σ) : lyapunovOpNorm P M ≤ 1 := by
  obtain ⟨n, _, hn_lim⟩ := mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mp hM
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  exact le_of_tendsto (((continuous_lyapunovOpNorm hP).tendsto M).comp hn_lim)
    (Eventually.of_forall fun i ↦ hL.lyapunovOpNorm_switchedProd_le_one σ (n i))

/-- Under `IsCommonWeakLyapunov S P`, `switchedMatrixOmegaLimit S σ` is compact. -/
theorem isCompact_switchedMatrixOmegaLimit (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    IsCompact (switchedMatrixOmegaLimit S σ) :=
  (isCompact_setOf_lyapunovOpNorm_le_one (isCommonWeakLyapunov_iff.mp hL).1).of_isClosed_subset
    (isClosed_switchedMatrixOmegaLimit S σ)
    fun _ hM ↦ lyapunovOpNorm_le_one_of_mem_switchedMatrixOmegaLimit hL hM

/-- Under `IsCommonWeakLyapunov S P`, `switchedMatrixOmegaLimit S σ` is nonempty. -/
theorem switchedMatrixOmegaLimit_nonempty (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    (switchedMatrixOmegaLimit S σ).Nonempty := by
  have _ := firstCountableTopology_matrix (ι := ι)
  obtain ⟨M, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_setOf_lyapunovOpNorm_le_one (isCommonWeakLyapunov_iff.mp hL).1).tendsto_subseq
      (x := switchedProd S σ) (fun n ↦ hL.lyapunovOpNorm_switchedProd_le_one σ n)
  exact ⟨M, mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mpr ⟨φ, hφ_mono, hφ_lim⟩⟩

private lemma matrixCocycle_shift_one_eq_switchedProd (S : κ → Matrix ι ι ℝ) (n : ℕ) (τ : ℕ → κ) :
    matrixCocycle (shift (1 : ℕ)) (fun ω : ℕ → κ ↦ S (ω 0)) n τ = switchedProd S τ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matrixCocycle_succ, shift_one_iterate, shift_apply, add_zero, ih, switchedProd_succ]

private lemma continuous_shift_one_fullShift [TopologicalSpace κ] :
    Continuous (shift (1 : ℕ) : (ℕ → κ) → (ℕ → κ)) :=
  continuous_pi fun n ↦ continuous_apply (1 + n)

/-- For recurrent `σ` over discrete `κ`, `switchedMatrixOmegaLimit S σ` contains an idempotent. -/
theorem exists_isIdempotentElem_switchedMatrixOmegaLimit_of_isRecurrentPt [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∃ E ∈ switchedMatrixOmegaLimit S σ, IsIdempotentElem E := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  obtain ⟨E, hE_ret, hE_idem, _⟩ :=
    exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt
      continuous_shift_one_fullShift (continuous_eval_zero_matrix S)
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero
      (fun n _ u ↦ by
        rw [matrixCocycle_shift_one_eq_switchedProd,
          hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
        exact hL.lyapunovOpNorm_switchedProd_le_one u n) hrec
  rcases mem_returnMatrixSemigroup_iff.mp hE_ret with ⟨m, hm_mono, _, hm_lim⟩
  exact ⟨E, mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mpr
    ⟨m, hm_mono, hm_lim.congr fun k ↦ matrixCocycle_shift_one_eq_switchedProd S (m k) σ⟩, hE_idem⟩

/-- Under `IsCommonWeakLyapunov S P`,
`switchedStateOmegaLimit S x₀ σ = (fun M ↦ M *ᵥ x₀) '' switchedMatrixOmegaLimit S σ`. -/
theorem switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit
    (hL : IsCommonWeakLyapunov S P) (x₀ : ι → ℝ) (σ : ℕ → κ) :
    switchedStateOmegaLimit S x₀ σ =
      (fun M : Matrix ι ι ℝ ↦ M *ᵥ x₀) '' switchedMatrixOmegaLimit S σ := by
  have _ := firstCountableTopology_matrix (ι := ι)
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hcont : Continuous fun N : Matrix ι ι ℝ ↦ N *ᵥ x₀ := by fun_prop
  ext y; rw [mem_switchedStateOmegaLimit_iff_exists_strictMono, mem_image]
  refine ⟨fun ⟨n, hn_mono, hn_lim⟩ ↦ ?_, fun ⟨M, hM_mem, hy⟩ ↦ ?_⟩
  · obtain ⟨M, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_setOf_lyapunovOpNorm_le_one hP).tendsto_subseq
        (x := fun i ↦ switchedProd S σ (n i))
        (fun i ↦ hL.lyapunovOpNorm_switchedProd_le_one σ (n i))
    exact ⟨M, mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mpr
      ⟨n ∘ φ, hn_mono.comp hφ_mono, hφ_lim⟩,
      tendsto_nhds_unique ((hcont.tendsto M).comp hφ_lim) (hn_lim.comp hφ_mono.tendsto_atTop)⟩
  · subst hy
    obtain ⟨n, hn_mono, hn_lim⟩ := mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mp hM_mem
    exact ⟨n, hn_mono, (hcont.tendsto M).comp hn_lim⟩

/-- Quadratic invariance across `switchedMatrixOmegaLimit S σ`: `Mᵀ * P * M = Nᵀ * P * N`. -/
theorem transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → κ} {M N : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ)
    (hN : N ∈ switchedMatrixOmegaLimit S σ) : Mᵀ * P * M = Nᵀ * P * N := by
  obtain ⟨hP, hL2⟩ := isCommonWeakLyapunov_iff.mp hL
  have hSk : ∀ k : κ, hP.posSemidef.toLyapunovSeminorm.matrixOpNorm (S k) ≤ 1 := fun k ↦ by
    rw [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
    exact (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hL2 k)
  have hsymm : ∀ K : Matrix ι ι ℝ, (Kᵀ * P * K).IsSymm := fun K ↦ by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hP.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  refine eq_of_isSymm_of_forall_dotProduct_mulVec_eq (hsymm M) (hsymm N) fun x ↦ ?_
  obtain ⟨_, _, r, -, hr_sub⟩ :=
    isCompact_and_sphere_switchedStateOmegaLimit_of_matrixOpNorm_le_one
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero hSk x σ
  have hMx : lyapunovVecNorm P (M *ᵥ x) = r := by
    simpa only [Set.mem_ofPred_eq, PosSemidef.toLyapunovSeminorm_apply] using hr_sub <| by
      rw [switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit hL]; exact ⟨M, hM, rfl⟩
  have hNx : lyapunovVecNorm P (N *ᵥ x) = r := by
    simpa only [Set.mem_ofPred_eq, PosSemidef.toLyapunovSeminorm_apply] using hr_sub <| by
      rw [switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit hL]; exact ⟨N, hN, rfl⟩
  rw [dotProduct_conj_mulVec_eq, dotProduct_conj_mulVec_eq,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, hMx, hNx]

private lemma lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq (hP : P.PosDef)
    {M N : Matrix ι ι ℝ} (hMN : Mᵀ * P * M = Nᵀ * P * N) (x : ι → ℝ) :
    lyapunovVecNorm P (M *ᵥ x) = lyapunovVecNorm P (N *ᵥ x) := by
  rw [← sq_eq_sq₀ (lyapunovVecNorm_nonneg P _) (lyapunovVecNorm_nonneg P _),
    lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← dotProduct_conj_mulVec_eq, ← dotProduct_conj_mulVec_eq, hMN]

private lemma lyapunovOpNorm_eq_of_transpose_mul_mul_eq (hP : P.PosDef)
    {M N : Matrix ι ι ℝ} (hMN : Mᵀ * P * M = Nᵀ * P * N) :
    lyapunovOpNorm P M = lyapunovOpNorm P N := by
  simp only [lyapunovOpNorm_def, lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq hP hMN]

/-- Under `IsCommonWeakLyapunov S P`, `∃ r ∈ [0, 1], switchedMatrixOmegaLimit S σ ⊆
{M | lyapunovOpNorm P M = r}`. -/
theorem exists_lyapunovOpNorm_eq_of_switchedMatrixOmegaLimit
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, switchedMatrixOmegaLimit S σ ⊆ {M | lyapunovOpNorm P M = r} := by
  let M₀ := (switchedMatrixOmegaLimit_nonempty hL σ).some
  have hM₀ : M₀ ∈ switchedMatrixOmegaLimit S σ := (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
  exact ⟨lyapunovOpNorm P M₀,
    ⟨lyapunovOpNorm_nonneg P M₀, lyapunovOpNorm_le_one_of_mem_switchedMatrixOmegaLimit hL hM₀⟩,
    fun M hM ↦ lyapunovOpNorm_eq_of_transpose_mul_mul_eq (isCommonWeakLyapunov_iff.mp hL).1
      (transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL hM hM₀)⟩

/-- For recurrent `σ` over discrete `κ`, the common Lyapunov operator norm on
`switchedMatrixOmegaLimit S σ` is `0` or `1`. -/
theorem exists_lyapunovOpNorm_eq_zero_or_one_of_isRecurrentPt [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∃ r : ℝ, (r = 0 ∨ r = 1) ∧ switchedMatrixOmegaLimit S σ ⊆ {M | lyapunovOpNorm P M = r} := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  obtain ⟨E, hE_mem, hE_idem⟩ :=
    exists_isIdempotentElem_switchedMatrixOmegaLimit_of_isRecurrentPt hL hrec
  refine ⟨lyapunovOpNorm P E, ?_, fun M hM ↦ lyapunovOpNorm_eq_of_transpose_mul_mul_eq hP
    (transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL hM hE_mem)⟩
  by_cases hE0 : E = 0
  · exact Or.inl (by simp [hE0])
  · refine Or.inr (le_antisymm (lyapunovOpNorm_le_one_of_mem_switchedMatrixOmegaLimit hL hE_mem) ?_)
    have hex_col : ∃ j : ι, E *ᵥ Pi.single j 1 ≠ 0 := by
      by_contra! hall; apply hE0; ext i j; simpa using congrFun (hall j) i
    obtain ⟨j, hj⟩ := hex_col
    let y : ι → ℝ := E *ᵥ Pi.single j 1
    have hy_pos : 0 < lyapunovVecNorm P y :=
      lt_of_le_of_ne (lyapunovVecNorm_nonneg P y)
        fun h0 ↦ hj ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp h0.symm)
    have hEy : E *ᵥ y = y := by dsimp [y]; rw [mulVec_mulVec, hE_idem.eq]
    have hle := lyapunovVecNorm_mulVec_le hP E y
    rw [hEy] at hle; exact (le_mul_iff_one_le_left hy_pos).mp hle

/-- Quadratic limit root matrix $Q_\sigma = (M^{\mathsf{T}} P M)^{1/2}$ of `S` along `σ`. -/
noncomputable def switchedLimitQuadRoot (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) : Matrix ι ι ℝ :=
  posSemidefRpow (1 / 2 : ℝ)
    ((switchedMatrixOmegaLimit_nonempty hL σ).someᵀ * P *
      (switchedMatrixOmegaLimit_nonempty hL σ).some)

/-- Definitional unfolding of `switchedLimitQuadRoot`. -/
theorem switchedLimitQuadRoot_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    switchedLimitQuadRoot S P hL σ =
      posSemidefRpow (1 / 2 : ℝ)
        ((switchedMatrixOmegaLimit_nonempty hL σ).someᵀ * P *
          (switchedMatrixOmegaLimit_nonempty hL σ).some) := by rfl

/-- Representative-independence of `switchedLimitQuadRoot`. -/
theorem switchedLimitQuadRoot_eq_of_mem (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    switchedLimitQuadRoot S P hL σ = posSemidefRpow (1 / 2 : ℝ) (Mᵀ * P * M) := by
  rw [switchedLimitQuadRoot_def, transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL
    (switchedMatrixOmegaLimit_nonempty hL σ).some_mem hM]

/-- `switchedLimitQuadRoot S P hL σ` is symmetric. -/
theorem isSymm_switchedLimitQuadRoot (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    (switchedLimitQuadRoot S P hL σ).IsSymm := isSymm_posSemidefRpow _ _

/-- `switchedLimitQuadRoot S P hL σ` is positive semidefinite. -/
theorem posSemidef_switchedLimitQuadRoot (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    (switchedLimitQuadRoot S P hL σ).PosSemidef :=
  posSemidefRpow_posSemidef
    (posSemidef_transpose_mul_mul (isCommonWeakLyapunov_iff.mp hL).1.posSemidef _) _

/-- Squaring identity `Q_σ * Q_σ = Mᵀ * P * M` for every `M ∈ switchedMatrixOmegaLimit S σ`. -/
theorem switchedLimitQuadRoot_sq_eq_of_mem (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    switchedLimitQuadRoot S P hL σ * switchedLimitQuadRoot S P hL σ = Mᵀ * P * M := by
  have hpsd := posSemidef_transpose_mul_mul (isCommonWeakLyapunov_iff.mp hL).1.posSemidef M
  rw [switchedLimitQuadRoot_eq_of_mem hL hM, posSemidefRpow_mul_posSemidefRpow hpsd,
    add_halves, posSemidefRpow_one hpsd.isHermitian]

/-- Stable subspace $E^s(\sigma) \subseteq \mathbb{R}^\iota$ of `S` driven by `σ`. -/
def switchedStableSubmodule (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) : Submodule ℝ (ι → ℝ) where
  carrier := {x₀ | Tendsto (fun n ↦ switchedProd S σ n *ᵥ x₀) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢; simpa only [mulVec_add, add_zero] using hx.add hy
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢; simpa only [mulVec_smul, smul_zero] using hx.const_smul c

/-- Definitional carrier identity for `switchedStableSubmodule`. -/
theorem switchedStableSubmodule_def (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    (switchedStableSubmodule S σ : Set (ι → ℝ)) =
      {x₀ | Tendsto (fun n ↦ switchedProd S σ n *ᵥ x₀) atTop (𝓝 0)} := by rfl

@[simp, grind =]
theorem mem_switchedStableSubmodule_iff {σ : ℕ → κ} {x₀ : ι → ℝ} :
    x₀ ∈ switchedStableSubmodule S σ ↔
      Tendsto (fun n ↦ switchedProd S σ n *ᵥ x₀) atTop (𝓝 0) := by rfl

/-- Equivalence of `x₀ ∈ switchedStableSubmodule S σ` with `lyapunovVecNorm P` convergence to `0`.
-/
theorem mem_switchedStableSubmodule_iff_lyapunovVecNorm (hP : P.PosDef) {σ : ℕ → κ} {x₀ : ι → ℝ} :
    x₀ ∈ switchedStableSubmodule S σ ↔
      Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop (𝓝 0) := by
  rw [mem_switchedStableSubmodule_iff,
    hP.posSemidef.toLyapunovSeminorm.tendsto_zero_iff_apply_tendsto_zero
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero]
  simp only [PosSemidef.toLyapunovSeminorm_apply]

private lemma lyapunovVecNorm_mulVec_eq_norm_quadRoot (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) (x₀ : ι → ℝ) :
    lyapunovVecNorm P (M *ᵥ x₀) = ‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖ := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  set Q := switchedLimitQuadRoot S P hL σ
  have hQ_sq : Qᵀ * Q = Mᵀ * P * M := by
    rw [(isSymm_switchedLimitQuadRoot hL σ).eq, switchedLimitQuadRoot_sq_eq_of_mem hL hM]
  rw [← sq_eq_sq₀ (lyapunovVecNorm_nonneg P _) (norm_nonneg _),
    lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, ← dotProduct_conj_mulVec_eq, ← hQ_sq,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Asymptotic norm formula: `lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)` converges to
`‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖` for every `x₀ : ι → ℝ`. -/
theorem tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) (x₀ : ι → ℝ) :
    Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop
      (𝓝 ‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖) := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hlim_all := tendsto_atTop_ciInf (hL.antitone_lyapunovVecNorm_switchedProd σ x₀)
    ⟨0, by rintro _ ⟨_, rfl⟩; exact lyapunovVecNorm_nonneg P _⟩
  let M := (switchedMatrixOmegaLimit_nonempty hL σ).some
  have hM : M ∈ switchedMatrixOmegaLimit S σ := (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
  obtain ⟨n, hn_mono, hn_lim⟩ := mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mp hM
  have hcont : Continuous fun N : Matrix ι ι ℝ ↦ lyapunovVecNorm P (N *ᵥ x₀) :=
    (hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype.comp
      (continuous_id.matrix_mulVec continuous_const)).congr
      fun N ↦ PosSemidef.toLyapunovSeminorm_apply hP.posSemidef (N *ᵥ x₀)
  have heq : (⨅ k : ℕ, lyapunovVecNorm P (switchedProd S σ k *ᵥ x₀)) =
      ‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖ :=
    (tendsto_nhds_unique (hlim_all.comp hn_mono.tendsto_atTop)
      ((hcont.tendsto M).comp hn_lim)).trans (lyapunovVecNorm_mulVec_eq_norm_quadRoot hL hM x₀)
  rwa [← heq]

/-- For every `M ∈ switchedMatrixOmegaLimit S σ`, `lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)`
converges to `lyapunovVecNorm P (M *ᵥ x₀)`. -/
theorem tendsto_lyapunovVecNorm_switchedProd_of_mem (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → κ} {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) (x₀ : ι → ℝ) :
    Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop
      (𝓝 (lyapunovVecNorm P (M *ᵥ x₀))) := by
  rw [lyapunovVecNorm_mulVec_eq_norm_quadRoot hL hM x₀]
  exact tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot hL σ x₀

/-- Kernel formula `switchedStableSubmodule S σ =
LinearMap.ker (switchedLimitQuadRoot S P hL σ).mulVecLin`. -/
theorem switchedStableSubmodule_eq_ker_switchedLimitQuadRoot
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    switchedStableSubmodule S σ = LinearMap.ker (switchedLimitQuadRoot S P hL σ).mulVecLin := by
  ext x₀
  rw [mem_switchedStableSubmodule_iff_lyapunovVecNorm (isCommonWeakLyapunov_iff.mp hL).1,
    LinearMap.mem_ker, mulVecLin_apply]
  have hlim := tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot hL σ x₀
  exact ⟨fun h0 ↦ (WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp (tendsto_nhds_unique hlim h0)),
    fun hQx ↦ by simpa [hQx] using hlim⟩

/-- Specialization under `switchedLimitQuadRoot S P hL σ ≠ 0` of the asymptotic norm limit and
kernel formula for `switchedStableSubmodule S σ`. -/
theorem tendsto_and_stableSubmodule_of_switchedLimitQuadRoot_ne_zero
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ} (hQ : switchedLimitQuadRoot S P hL σ ≠ 0) :
    switchedLimitQuadRoot S P hL σ ≠ 0 ∧
      (∀ x₀ : ι → ℝ, Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop
        (𝓝 ‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖)) ∧
      switchedStableSubmodule S σ = LinearMap.ker (switchedLimitQuadRoot S P hL σ).mulVecLin :=
  ⟨hQ, tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot hL σ,
    switchedStableSubmodule_eq_ker_switchedLimitQuadRoot hL σ⟩

/-- Under `IsCommonWeakLyapunov S P`, `IsSwitchedStableAt S σ ↔
switchedLimitQuadRoot S P hL σ = 0`. -/
theorem isSwitchedStableAt_iff_switchedLimitQuadRoot_eq_zero
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    IsSwitchedStableAt S σ ↔ switchedLimitQuadRoot S P hL σ = 0 := by
  rw [isSwitchedStableAt_iff_forall_mulVec]
  simp_rw [← mem_switchedStableSubmodule_iff]
  rw [← Submodule.eq_top_iff', switchedStableSubmodule_eq_ker_switchedLimitQuadRoot hL σ,
    LinearMap.ker_eq_top]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have hij := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa [mulVec_single_one] using hij

/-- If the quadratic limit root `Q_σ = switchedLimitQuadRoot S P hL σ` is idempotent, then the
state space splits directly as `switchedStableSubmodule S σ ⊕ LinearMap.range Q_σ.mulVecLin`. -/
theorem isCompl_switchedStableSubmodule_range_quadRoot_of_isIdempotentElem
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hidem : IsIdempotentElem (switchedLimitQuadRoot S P hL σ)) :
    IsCompl (switchedStableSubmodule S σ)
      (LinearMap.range (switchedLimitQuadRoot S P hL σ).mulVecLin) := by
  set Q := switchedLimitQuadRoot S P hL σ
  rw [switchedStableSubmodule_eq_ker_switchedLimitQuadRoot hL σ]
  refine IsCompl.of_eq ?_ ?_
  · rw [Submodule.eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx_ker, y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hidem.eq] at hx_ker
    simpa only [mulVecLin_apply] using hx_ker
  · rw [Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.mpr ⟨x - Q *ᵥ x, ?_, Q *ᵥ x, ⟨x, rfl⟩, sub_add_cancel x (Q *ᵥ x)⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hidem.eq, sub_self]

end MatrixOmegaLimitAndQuadRoot

end Papers.arxiv_1108_0239
