module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiongping Dai, Yu Huang, and Mingqing Xiao,
"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems", arXiv:1108.0239 (v1), https://arxiv.org/abs/1108.0239. Original paper copyright (c)
2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1108_0239.OmegaLimit

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Recurrent State-Space Splittings and Planar $\omega$-Limit Splittings

Formalization of Section 1.3 (Splitting Theorem) and the second half of Section 3.3 (Definition 3.8,
Lemma 3.9, Theorem 3.10, and line 802) of Xiongping Dai, Yu Huang, and Mingqing Xiao, *"Stability
Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched Systems"*
(`arXiv:1108.0239v1`), covering:
1. Central sets $E^c(\sigma)$ and isometric central subspaces, direct-sum splitting
   $\mathbb{R}^d = E^s(\sigma) \oplus E^c(\sigma)$ along recurrent switching signals, unconditional
   central-subspace shift equivariance $S_{\sigma_0}(E^c(\sigma)) = E^c(\theta(\sigma))$, exact
   nonsingularity criterion $S_{\sigma_0}(E^s(\sigma)) = E^s(\theta(\sigma)) \iff \det(S_{\sigma_0})
   \ne 0$, and the standing-assumption counterexample for singular modes.
2. $\omega$-exterior and $\omega$-interior radii $r_E(\sigma), r_I(\sigma)$, matrix-square-root
   kernel representations of $\mathbb{K}_{\|\cdot\|_P}(A)$ and
   $\mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(A)$, the planar ($d = 2$) $\omega$-limit splitting
   $\mathbb{R}^2 = \mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(\sigma) \oplus
   \mathbb{K}_{\|\cdot\|_P}(\sigma)$ for arbitrary switching signals, and its identification with
   $(E^s(\sigma), E^c(\sigma))$ when $\sigma$ is recurrent.

## Main declarations

* `Papers.arxiv_1108_0239.switchedCentralSet`,
  `Papers.arxiv_1108_0239.switchedCentralSubmodule`,
  `Papers.arxiv_1108_0239.coe_switchedCentralSubmodule_eq_switchedCentralSet`,
  `Papers.arxiv_1108_0239.isCompl_switchedStableSubmodule_switchedCentralSubmodule`,
  `Papers.arxiv_1108_0239.map_switchedCentralSubmodule_eq_shift_one`,
  `Papers.arxiv_1108_0239.comap_switchedStableSubmodule_shift_one`,
  `Papers.arxiv_1108_0239.map_switchedStableSubmodule_le_shift_one`,
  `Papers.arxiv_1108_0239.map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det`,
  `Papers.arxiv_1108_0239.splitting_stableSubmodule_image_ne_counterexample`.
* `Papers.arxiv_1108_0239.omegaExteriorRadius`,
  `Papers.arxiv_1108_0239.omegaInteriorRadius`,
  `Papers.arxiv_1108_0239.lyapunovNormAttainingSubmodule_eq_ker_posSemidefRpow`,
  `Papers.arxiv_1108_0239.lyapunovCoNormAttainingSubmodule_eq_ker_posSemidefRpow`,
  `Papers.arxiv_1108_0239.planarInteriorSubmodule`,
  `Papers.arxiv_1108_0239.planarExteriorSubmodule`,
  `Papers.arxiv_1108_0239.planar_omegaLimit_splitting`,
  `Papers.arxiv_1108_0239.planarInteriorSubmodule_eq_switchedStableSubmodule`,
  `Papers.arxiv_1108_0239.planarExteriorSubmodule_eq_switchedCentralSubmodule`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 1.3, Splitting Theorem (lines 277--295): `switchedCentralSet`,
  `switchedCentralSubmodule`, `coe_switchedCentralSubmodule_eq_switchedCentralSet`,
  `isCompl_switchedStableSubmodule_switchedCentralSubmodule`,
  `map_switchedCentralSubmodule_eq_shift_one`, `comap_switchedStableSubmodule_shift_one`,
  `map_switchedStableSubmodule_le_shift_one`,
  `map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det`,
  `splitting_stableSubmodule_image_ne_counterexample`.
* Section 3.3, Definition 3.8: `omegaExteriorRadius`, `omegaExteriorRadius_def`,
  `omegaExteriorRadius_eq_of_mem`, `omegaInteriorRadius`, `omegaInteriorRadius_def`,
  `omegaInteriorRadius_eq_of_mem`.
* Section 3.3, Lemma 3.9: `lyapunovNormAttainingSubmodule_eq_ker_posSemidefRpow`,
  `lyapunovCoNormAttainingSubmodule_eq_ker_posSemidefRpow`,
  `lyapunovNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit`,
  `lyapunovCoNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit`.
* Section 3.3, Theorem 3.10 and line 802: `planarInteriorSubmodule`, `planarExteriorSubmodule`,
  `planarInteriorSubmodule_eq_of_lt`, `planarExteriorSubmodule_eq_of_lt`,
  `planarInteriorSubmodule_eq_top_of_eq_zero`, `planarExteriorSubmodule_eq_bot_of_eq_zero`,
  `planarInteriorSubmodule_eq_bot_of_pos_of_eq`, `planarExteriorSubmodule_eq_top_of_pos_of_eq`,
  `isCompl_planarInteriorSubmodule_planarExteriorSubmodule`, `planar_omegaLimit_splitting`,
  `planarInteriorSubmodule_eq_switchedStableSubmodule`,
  `planarExteriorSubmodule_eq_switchedCentralSubmodule`.

## Formalization notes

* **Section 1.3, Splitting Theorem (`main.tex`, line 293, `arXiv:1108.0239v1`)**: Line 293 states
  $S_{\sigma_1}(E^{s/c}(\sigma)) = E^{s/c}(\sigma(\cdot + 1))$ under condition (1.3a) without
  invertibility of $S_k$. On $E^c(\sigma)$, equality holds unconditionally
  (`map_switchedCentralSubmodule_eq_shift_one`). On $E^s(\sigma)$, only the preimage relation
  $S_{\sigma_0}^{-1}(E^s(\theta(\sigma))) = E^s(\sigma)$ (hence forward inclusion) holds in general
  (`comap_switchedStableSubmodule_shift_one`, `map_switchedStableSubmodule_le_shift_one`), whereas
  forward equality holds iff $\det(S_{\sigma_0}) \ne 0$
  (`map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det`), as witnessed on $d = 2, K = 2$ by
  $S_0 = \mathrm{diag}(1, 0), S_1 = \mathrm{diag}(0, 1), P = I_2, \sigma = (0, 1, 0, 1, \dots)$,
  where $E^s(\sigma) = E^s(\theta(\sigma)) = \mathbb{R}^2$ and
  $S_0(E^s(\sigma)) = \mathrm{span}\{e_0\} \ne \mathbb{R}^2$
  (`splitting_stableSubmodule_image_ne_counterexample`).
* **Section 3.3, Theorem 3.10 (`main.tex`, lines 781--802, `arXiv:1108.0239v1`)**: When
  $r_I(\sigma) = r_E(\sigma)$, the proof remark on line 797 sets both subspaces to $\mathbb{R}^2$,
  which breaks direct-sum disjointness and line 802's recurrent $(E^s, E^c)$ identification.
  `planarInteriorSubmodule` and `planarExteriorSubmodule` instead take $(\top, \bot)$ when
  $r_E(\sigma) = 0$ and $(\bot, \top)$ when $0 < r_I(\sigma) = r_E(\sigma)$, so both Theorem 3.10
  and line 802 hold unconditionally.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Function Set Matrix Dynamics SymbolicDynamics.FullShift
open scoped Matrix Topology

private lemma firstCountableTopology_matrix' {ι : Type*} [Finite ι] :
    FirstCountableTopology (Matrix ι ι ℝ) :=
  (Homeomorph.mk ⟨fun M i j ↦ M i j, Matrix.of, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_id.matrix_elem i j)
    continuous_id.matrixOf).isInducing.firstCountableTopology

private lemma finrank_map_eq_of_injOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U : Submodule ℝ V} (f : V →ₗ[ℝ] V) (hinj : Set.InjOn f U) :
    Module.finrank ℝ (Submodule.map f U) = Module.finrank ℝ U := by
  have hrange : LinearMap.range (f.domRestrict U) = Submodule.map f U := by ext; simp
  have hf_inj : Function.Injective (f.domRestrict U) :=
    fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ Subtype.ext (hinj hx hy hxy)
  rw [← hrange, LinearMap.finrank_range_of_inj hf_inj]

private lemma continuous_eval_zero_matrix {κ ι : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
    (S : κ → Matrix ι ι ℝ) : Continuous (fun τ : ℕ → κ ↦ S (τ 0)) :=
  continuous_of_discreteTopology.comp (continuous_apply 0)

private lemma continuous_shift_one_fullShift {κ : Type*} [TopologicalSpace κ] :
    Continuous (shift (1 : ℕ) : (ℕ → κ) → (ℕ → κ)) :=
  continuous_pi fun n ↦ continuous_apply (1 + n)

private lemma matrixCocycle_shift_one_eq_switchedProd {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : κ → Matrix ι ι ℝ) (n : ℕ) (τ : ℕ → κ) :
    matrixCocycle (shift (1 : ℕ)) (fun ω : ℕ → κ ↦ S (ω 0)) n τ = switchedProd S τ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [matrixCocycle_succ, shift_one_iterate, shift_apply, add_zero, ih, switchedProd_succ]

private lemma isCompact_setOf_lyapunovOpNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    IsCompact {M : Matrix ι ι ℝ | lyapunovOpNorm P M ≤ 1} := by
  simpa only [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm] using
    hP.posSemidef.toLyapunovSeminorm.isCompact_setOf_matrixOpNorm_le_one
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero

private lemma dotProduct_conj_mulVec_eq {ι : Type*} [Fintype ι] (P M : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Mᵀ * P * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) {M N : Matrix ι ι ℝ}
    (hMN : Mᵀ * P * M = Nᵀ * P * N) (x : ι → ℝ) :
    lyapunovVecNorm P (M *ᵥ x) = lyapunovVecNorm P (N *ᵥ x) := by
  rw [← sq_eq_sq₀ (lyapunovVecNorm_nonneg P _) (lyapunovVecNorm_nonneg P _),
    lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
    ← dotProduct_conj_mulVec_eq, ← dotProduct_conj_mulVec_eq, hMN]

private lemma lyapunovOpNorm_eq_of_transpose_mul_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {M N : Matrix ι ι ℝ} (hMN : Mᵀ * P * M = Nᵀ * P * N) :
    lyapunovOpNorm P M = lyapunovOpNorm P N := by
  simp only [lyapunovOpNorm_def, lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq hP hMN]

private lemma lyapunovCoNorm_eq_of_transpose_mul_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {M N : Matrix ι ι ℝ} (hMN : Mᵀ * P * M = Nᵀ * P * N) :
    lyapunovCoNorm P M = lyapunovCoNorm P N := by
  simp only [lyapunovCoNorm_def, lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq hP hMN]

/-! ### 1. Recurrent state-space splitting, shift equivariance, and counterexample -/

section RecurrentSplittingAndEquivariance

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}

/-- Central set $E^c(\sigma) \subseteq \mathbb{R}^\iota$ of initial states `x₀` reappearing as a
subsequential limit of `n ↦ switchedProd S σ n *ᵥ x₀`. -/
def switchedCentralSet (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) : Set (ι → ℝ) :=
  {x₀ | ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 x₀)}

/-- Definitional unfolding of `switchedCentralSet`. -/
theorem switchedCentralSet_def (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    switchedCentralSet S σ =
      {x₀ | ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 x₀)} := by rfl

@[simp, grind =]
theorem mem_switchedCentralSet_iff {σ : ℕ → κ} {x₀ : ι → ℝ} :
    x₀ ∈ switchedCentralSet S σ ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧
        Tendsto (fun i ↦ switchedProd S σ (n i) *ᵥ x₀) atTop (𝓝 x₀) := by rfl

/-- `P - (switchedProd S σ n)ᵀ * P * switchedProd S σ n` is positive semidefinite for all `n`. -/
theorem posSemidef_sub_switchedProd_conj
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) (n : ℕ) :
    (P - (switchedProd S σ n)ᵀ * P * switchedProd S σ n).PosSemidef :=
  (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one (isCommonWeakLyapunov_iff.mp hL).1).mpr
    (hL.lyapunovOpNorm_switchedProd_le_one σ n)

/-- Isometric central submodule $\bigcap_{n \in \mathbb{N}} \mathbb{K}_{\|\cdot\|_P}(
\Phi_\sigma(n))$ preserving `lyapunovVecNorm P` at all horizons `n : ℕ`. -/
noncomputable def switchedCentralSubmodule (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) : Submodule ℝ (ι → ℝ) :=
  ⨅ n : ℕ, (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
    (posSemidef_sub_switchedProd_conj hL σ n)

/-- Definitional unfolding of `switchedCentralSubmodule`. -/
theorem switchedCentralSubmodule_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    switchedCentralSubmodule S P hL σ =
      ⨅ n : ℕ, (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        (posSemidef_sub_switchedProd_conj hL σ n) := by rfl

@[simp, grind =]
theorem mem_switchedCentralSubmodule_iff (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ} {x₀ : ι → ℝ} :
    x₀ ∈ switchedCentralSubmodule S P hL σ ↔
      ∀ n : ℕ, lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀) = lyapunovVecNorm P x₀ := by
  rw [switchedCentralSubmodule_def, Submodule.mem_iInf]
  exact forall_congr' fun n ↦ mem_lyapunovUnitSubmodule_iff (isCommonWeakLyapunov_iff.mp hL).1 _

private lemma switchedCentralSet_subset_switchedCentralSubmodule
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    switchedCentralSet S σ ⊆ (switchedCentralSubmodule S P hL σ : Set (ι → ℝ)) := by
  intro x₀ hx₀
  obtain ⟨m, hm_mono, hm_lim⟩ := mem_switchedCentralSet_iff.mp hx₀
  rw [SetLike.mem_coe, mem_switchedCentralSubmodule_iff]; intro n
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hcont : Continuous (lyapunovVecNorm P) := by
    rw [← hP.posSemidef.toLyapunovSeminorm_def]
    exact hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype
  have hanti := hL.antitone_lyapunovVecNorm_switchedProd σ x₀
  refine le_antisymm (by simpa using hanti (Nat.zero_le n))
    (le_of_tendsto ((hcont.tendsto x₀).comp hm_lim) ?_)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hanti (hi.trans (hm_mono.id_le i))

private lemma disjoint_switchedStableSubmodule_switchedCentralSubmodule
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    Disjoint (switchedStableSubmodule S σ) (switchedCentralSubmodule S P hL σ) := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  rw [Submodule.disjoint_def]; intro x hx_s hx_c
  have h0 := (mem_switchedStableSubmodule_iff_lyapunovVecNorm hP).mp hx_s
  have hconst : Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x)) atTop
      (𝓝 (lyapunovVecNorm P x)) :=
    tendsto_const_nhds.congr fun n ↦ ((mem_switchedCentralSubmodule_iff hL).mp hx_c n).symm
  exact (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp (tendsto_nhds_unique hconst h0)

private lemma exists_idempotent_ker_range_eq_of_isRecurrentPt [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∃ E ∈ returnMatrixSemigroup (shift (1 : ℕ)) (fun τ : ℕ → κ ↦ S (τ 0)) σ,
      IsIdempotentElem E ∧
      LinearMap.ker E.mulVecLin = switchedStableSubmodule S σ ∧
      LinearMap.range E.mulVecLin = switchedCentralSubmodule S P hL σ ∧
      (LinearMap.range E.mulVecLin : Set (ι → ℝ)) ⊆ switchedCentralSet S σ ∧
      IsCompl (switchedStableSubmodule S σ) (switchedCentralSubmodule S P hL σ) := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  obtain ⟨E, hE_ret, hE_idem, hcompl, _, hker_vec, hrange_norm, ⟨m, hm_mono, _, hm_vec⟩⟩ :=
    exists_idempotent_returnMatrixSemigroup_and_isCompl_of_isRecurrentPt
      continuous_shift_one_fullShift (continuous_eval_zero_matrix S)
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero
      (fun n _ u ↦ by
        rw [matrixCocycle_shift_one_eq_switchedProd,
          hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm]
        exact hL.lyapunovOpNorm_switchedProd_le_one u n) hrec
  have hker_eq : LinearMap.ker E.mulVecLin = switchedStableSubmodule S σ := by
    ext x; rw [hker_vec x, mem_switchedStableSubmodule_iff]
    simp only [matrixCocycle_shift_one_eq_switchedProd]
  have hrange_le : LinearMap.range E.mulVecLin ≤ switchedCentralSubmodule S P hL σ := fun x hx ↦
    (mem_switchedCentralSubmodule_iff hL).mpr fun n ↦ by
      simpa only [matrixCocycle_shift_one_eq_switchedProd,
        PosSemidef.toLyapunovSeminorm_apply] using hrange_norm x hx n
  have hrange_sub_set : (LinearMap.range E.mulVecLin : Set (ι → ℝ)) ⊆ switchedCentralSet S σ :=
    fun x hx ↦ mem_switchedCentralSet_iff.mpr ⟨m, hm_mono,
      (hm_vec x hx).congr fun k ↦ by rw [matrixCocycle_shift_one_eq_switchedProd]⟩
  have hcompl' : IsCompl (switchedStableSubmodule S σ) (LinearMap.range E.mulVecLin) :=
    hker_eq ▸ hcompl
  have hrange_eq : LinearMap.range E.mulVecLin = switchedCentralSubmodule S P hL σ := by
    refine le_antisymm hrange_le fun c hc ↦ ?_
    have htop : c ∈ switchedStableSubmodule S σ ⊔ LinearMap.range E.mulVecLin := by
      rw [hcompl'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, rfl⟩
    have ha_c : a ∈ switchedCentralSubmodule S P hL σ := by
      have hsub := (switchedCentralSubmodule S P hL σ).sub_mem hc (hrange_le hb)
      rwa [add_sub_cancel_right] at hsub
    have ha0 : a = 0 := Submodule.disjoint_def.mp
      (disjoint_switchedStableSubmodule_switchedCentralSubmodule hL σ) a ha ha_c
    simpa [ha0] using hb
  exact ⟨E, hE_ret, hE_idem, hker_eq, hrange_eq, hrange_sub_set, hrange_eq ▸ hcompl'⟩

/-- For recurrent `σ` over discrete `κ`, `(switchedCentralSubmodule S P hL σ : Set (ι → ℝ)) =
switchedCentralSet S σ`. -/
theorem coe_switchedCentralSubmodule_eq_switchedCentralSet [TopologicalSpace κ] [DiscreteTopology κ]
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    (switchedCentralSubmodule S P hL σ : Set (ι → ℝ)) = switchedCentralSet S σ := by
  obtain ⟨_, _, _, _, hrange_eq, hrange_sub, _⟩ :=
    exists_idempotent_ker_range_eq_of_isRecurrentPt hL hrec
  exact Subset.antisymm (hrange_eq ▸ hrange_sub)
    (switchedCentralSet_subset_switchedCentralSubmodule hL σ)

/-- Direct-sum decomposition $\mathbb{R}^\iota = E^s(\sigma) \oplus E^c(\sigma)$ along any
recurrent switching signal `σ` over discrete `κ`. -/
theorem isCompl_switchedStableSubmodule_switchedCentralSubmodule [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    IsCompl (switchedStableSubmodule S σ) (switchedCentralSubmodule S P hL σ) :=
  (exists_idempotent_ker_range_eq_of_isRecurrentPt hL hrec).choose_spec.2.2.2.2.2

/-- Unconditional central-subspace shift equivariance for recurrent switching signals:
`Submodule.map (S (σ 0)).mulVecLin (switchedCentralSubmodule S P hL σ) =
switchedCentralSubmodule S P hL (shift 1 σ)`. -/
theorem map_switchedCentralSubmodule_eq_shift_one [TopologicalSpace κ] [DiscreteTopology κ]
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    Submodule.map (S (σ 0)).mulVecLin (switchedCentralSubmodule S P hL σ) =
      switchedCentralSubmodule S P hL (shift 1 σ) := by
  have _ := firstCountableTopology_matrix' (ι := ι)
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  set U := switchedCentralSubmodule S P hL σ
  set V := switchedCentralSubmodule S P hL (shift 1 σ)
  have hmap_le : Submodule.map (S (σ 0)).mulVecLin U ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_switchedCentralSubmodule_iff]; intro n
    have hx' := (mem_switchedCentralSubmodule_iff hL).mp hx
    rw [mulVecLin_apply, ← switchedProd_one S σ, mulVec_mulVec, ← switchedProd_add S σ n 1,
      hx' (n + 1), hx' 1]
  have hinj_U : Set.InjOn (S (σ 0)).mulVecLin U := fun x hx y hy hxy ↦ by
    have hnorm := (mem_switchedCentralSubmodule_iff hL).mp (U.sub_mem hx hy) 1
    have hxy' : S (σ 0) *ᵥ x = S (σ 0) *ᵥ y := hxy
    rw [switchedProd_one, mulVec_sub, sub_eq_zero.mpr hxy', lyapunovVecNorm_zero] at hnorm
    exact sub_eq_zero.mp ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp hnorm.symm)
  have hrank_map := finrank_map_eq_of_injOn (S (σ 0)).mulVecLin hinj_U
  obtain ⟨E, hE_ret, _⟩ := exists_idempotent_ker_range_eq_of_isRecurrentPt hL hrec
  rcases mem_returnMatrixSemigroup_iff.mp hE_ret with ⟨m, hm_mono, hm_orb, _⟩
  let q : ℕ → ℕ := fun i ↦ m (i + 1) - 1
  have hq_succ : ∀ i : ℕ, q i + 1 = m (i + 1) := fun i ↦
    Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (hm_mono (Nat.lt_succ_self i))))
  obtain ⟨B, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_setOf_lyapunovOpNorm_le_one hP).tendsto_subseq
      (x := fun i ↦ switchedProd S (shift 1 σ) (q i))
      (fun i ↦ hL.lyapunovOpNorm_switchedProd_le_one _ _)
  have hshift_lim : Tendsto (fun i ↦ shift (m (φ i + 1)) σ) atTop (𝓝 σ) :=
    (hm_orb.comp (StrictMono.tendsto_atTop fun a b hab ↦
      Nat.add_lt_add_right (hφ_mono hab) 1)).congr fun i ↦ shift_one_iterate (m (φ i + 1)) σ
  have hcont_norm : Continuous (lyapunovVecNorm P) := by
    rw [← hP.posSemidef.toLyapunovSeminorm_def]
    exact hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype
  have hcont_vec : ∀ y : ι → ℝ, Continuous fun N : Matrix ι ι ℝ ↦ lyapunovVecNorm P (N *ᵥ y) :=
    fun y ↦ hcont_norm.comp (continuous_id.matrix_mulVec continuous_const)
  have hB_norm : ∀ y ∈ V, lyapunovVecNorm P (B *ᵥ y) = lyapunovVecNorm P y := fun y hy ↦
    tendsto_nhds_unique (((hcont_vec y).tendsto B).comp hφ_lim)
      (tendsto_const_nhds.congr fun _ ↦ ((mem_switchedCentralSubmodule_iff hL).mp hy _).symm)
  have hB_maps : Submodule.map B.mulVecLin V ≤ U := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_switchedCentralSubmodule_iff]; intro n; rw [mulVecLin_apply, hB_norm y hy]
    have hprod_lim := (((continuous_switchedProd S n).tendsto σ).comp hshift_lim).mul hφ_lim
    have h2 : Tendsto
        (fun i ↦ lyapunovVecNorm P
          ((switchedProd S (shift (m (φ i + 1)) σ) n *
            switchedProd S (shift 1 σ) (q (φ i))) *ᵥ y))
        atTop (𝓝 (lyapunovVecNorm P y)) :=
      tendsto_const_nhds.congr fun i ↦ by
        have hsh : shift (m (φ i + 1)) σ = shift (q (φ i)) (shift 1 σ) := by
          rw [← shift_add, add_comm 1, hq_succ]
        rw [hsh, ← switchedProd_add, (mem_switchedCentralSubmodule_iff hL).mp hy (n + q (φ i))]
    simpa only [mulVec_mulVec] using
      tendsto_nhds_unique (((hcont_vec y).tendsto (switchedProd S σ n * B)).comp hprod_lim) h2
  have hinj_V : Set.InjOn B.mulVecLin V := fun x hx y hy hxy ↦ by
    have hnorm := hB_norm (x - y) (V.sub_mem hx hy)
    have hxy' : B *ᵥ x = B *ᵥ y := hxy
    rw [mulVec_sub, sub_eq_zero.mpr hxy', lyapunovVecNorm_zero] at hnorm
    exact sub_eq_zero.mp ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp hnorm.symm)
  have hrank_V_le : Module.finrank ℝ V ≤ Module.finrank ℝ U := by
    rw [← finrank_map_eq_of_injOn B.mulVecLin hinj_V]; exact Submodule.finrank_mono hB_maps
  have hrank_U_le : Module.finrank ℝ U ≤ Module.finrank ℝ V := by
    rw [← hrank_map]; exact Submodule.finrank_mono hmap_le
  exact Submodule.eq_of_le_of_finrank_eq hmap_le
    (hrank_map.trans (le_antisymm hrank_U_le hrank_V_le))

/-- Exact preimage shift identity `Submodule.comap (S (σ 0)).mulVecLin
(switchedStableSubmodule S (shift 1 σ)) = switchedStableSubmodule S σ`. -/
theorem comap_switchedStableSubmodule_shift_one (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    Submodule.comap (S (σ 0)).mulVecLin (switchedStableSubmodule S (shift 1 σ)) =
      switchedStableSubmodule S σ := by
  ext x₀
  rw [Submodule.mem_comap, mulVecLin_apply, mem_switchedStableSubmodule_iff,
    mem_switchedStableSubmodule_iff]
  conv_rhs => rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_congr fun n ↦ by rw [switchedProd_add S σ n 1, switchedProd_one, mulVec_mulVec]

/-- Forward shift inclusion `Submodule.map (S (σ 0)).mulVecLin (switchedStableSubmodule S σ) ≤
switchedStableSubmodule S (shift 1 σ)`. -/
theorem map_switchedStableSubmodule_le_shift_one (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    Submodule.map (S (σ 0)).mulVecLin (switchedStableSubmodule S σ) ≤
      switchedStableSubmodule S (shift 1 σ) :=
  Submodule.map_le_iff_le_comap.mpr (comap_switchedStableSubmodule_shift_one S σ).ge

/-- Exact nonsingularity criterion: under `IsCommonWeakLyapunov S P` and recurrent `σ`,
`Submodule.map (S (σ 0)).mulVecLin (switchedStableSubmodule S σ) =
switchedStableSubmodule S (shift 1 σ) ↔ IsUnit (S (σ 0)).det`. -/
theorem map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    Submodule.map (S (σ 0)).mulVecLin (switchedStableSubmodule S σ) =
      switchedStableSubmodule S (shift 1 σ) ↔
      IsUnit (S (σ 0)).det := by
  set A := S (σ 0)
  refine ⟨fun hEs_eq ↦ ?_, fun hdet ↦ ?_⟩
  · have hrec1 := hrec.map continuous_shift_one_fullShift
    have hsup0 := (isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec).sup_eq_top
    have hsup1 := (isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec1).sup_eq_top
    have hEc_eq := map_switchedCentralSubmodule_eq_shift_one hL hrec
    have hrange_top : LinearMap.range A.mulVecLin = ⊤ := calc
      LinearMap.range A.mulVecLin = Submodule.map A.mulVecLin ⊤ := (Submodule.map_top _).symm
      _ = Submodule.map A.mulVecLin
            (switchedStableSubmodule S σ ⊔ switchedCentralSubmodule S P hL σ) := by rw [hsup0]
      _ = ⊤ := by rw [Submodule.map_sup, hEs_eq, hEc_eq, hsup1]
    have hinj : Function.Injective A.mulVec :=
      LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hrange_top)
    exact (isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  · refine le_antisymm (map_switchedStableSubmodule_le_shift_one S σ) fun y hy ↦ ?_
    have hAx : A *ᵥ (A⁻¹ *ᵥ y) = y := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, one_mulVec]
    refine ⟨A⁻¹ *ᵥ y, ?_, hAx⟩
    rw [SetLike.mem_coe, ← comap_switchedStableSubmodule_shift_one S σ, Submodule.mem_comap,
      mulVecLin_apply, hAx]
    exact hy

private lemma posSemidef_and_lyapunovOpNorm_one_coordProj (k : Fin 2) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single k 1)
    (1 - Aᵀ * 1 * A).PosSemidef ∧ lyapunovOpNorm 1 A = 1 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (Pi.single k 1)
  have hsub : 1 - Aᵀ * 1 * A =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = k then (0 : ℝ) else 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [A]
  have hpsd : (1 - Aᵀ * 1 * A).PosSemidef := by
    rw [hsub]; exact PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num
  refine ⟨hpsd, le_antisymm
    ((posSemidef_sub_conj_iff_lyapunovOpNorm_le_one PosDef.one).mp hpsd) ?_⟩
  let ek : Fin 2 → ℝ := Pi.single k 1
  have hek : lyapunovVecNorm 1 ek = 1 := by
    rw [lyapunovVecNorm_eq_sqrt_dotProduct]; fin_cases k <;> simp [ek, dotProduct, Fin.sum_univ_two]
  have hAek : A *ᵥ ek = ek := by ext i; fin_cases i <;> fin_cases k <;> simp [A, ek]
  have hle := lyapunovVecNorm_mulVec_le PosDef.one A ek
  rwa [hAek, hek, mul_one] at hle

/-- Standing-assumption-compliant counterexample ($d = 2$, $K = 2$, $S_0 = \mathrm{diag}(1, 0)$,
$S_1 = \mathrm{diag}(0, 1)$, $P = I_2$, $\sigma = (0, 1, 0, 1, \dots)$) with $S_0 \ne S_1$,
`IsCommonWeakLyapunov S 1`, $\|S_0\|_{I_2} = \|S_1\|_{I_2} = 1$, and recurrent $\sigma$, yet
$S_{\sigma_0}(E^s(\sigma)) \ne E^s(\theta(\sigma))$. -/
theorem splitting_stableSubmodule_image_ne_counterexample :
    let _ : TopologicalSpace (Fin 2) := ⊥
    let _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]]
    let σ : ℕ → Fin 2 := periodicSignal (by decide : 0 < 2) ![0, 1]
    S 0 ≠ S 1 ∧
      IsCommonWeakLyapunov S 1 ∧
      lyapunovOpNorm 1 (S 0) = 1 ∧
      lyapunovOpNorm 1 (S 1) = 1 ∧
      IsRecurrentPt (shift (1 : ℕ)) σ ∧
      Submodule.map (S (σ 0)).mulVecLin (switchedStableSubmodule S σ) ≠
        switchedStableSubmodule S (shift 1 σ) := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  let _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
  set S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![1, 0], Matrix.diagonal ![0, 1]]
  set σ : ℕ → Fin 2 := periodicSignal (by decide : 0 < 2) ![0, 1]
  have hS_eq : ∀ k : Fin 2, S k = Matrix.diagonal (Pi.single k 1) := fun k ↦ by
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [S]
  have hne : S 0 ≠ S 1 := fun h ↦ by
    have h00 : (1 : ℝ) = 0 := by simpa [S] using congrFun (congrFun h 0) 0
    norm_num at h00
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr ⟨PosDef.one, fun k ↦ by
    rw [hS_eq k]; exact (posSemidef_and_lyapunovOpNorm_one_coordProj k).1⟩
  have hrec : IsRecurrentPt (shift (1 : ℕ)) σ :=
    isRecurrentPt_shift_one_periodicSignal (by decide : 0 < 2) ![0, 1]
  refine ⟨hne, hL,
    by rw [hS_eq 0]; exact (posSemidef_and_lyapunovOpNorm_one_coordProj 0).2,
    by rw [hS_eq 1]; exact (posSemidef_and_lyapunovOpNorm_one_coordProj 1).2, hrec, ?_⟩
  rw [ne_eq, map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det hL hrec]
  have hdet0 : (S (σ 0)).det = 0 := by
    have hσ0 : σ 0 = 0 := by simp [σ]
    rw [hσ0]; simp [S, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hdet0]; exact not_isUnit_zero

end RecurrentSplittingAndEquivariance

/-! ### 2. $\omega$-exterior/interior radii and planar ($d = 2$) $\omega$-limit splitting -/

section RadiiAndPlanarSplitting

section GeneralDimensionRadii

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι] {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}

/-- $\omega$-exterior radius $r_E(\sigma) = \|M\|_P$ of `S` along `σ`. -/
noncomputable def omegaExteriorRadius (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) : ℝ :=
  lyapunovOpNorm P (switchedMatrixOmegaLimit_nonempty hL σ).some

/-- Definitional unfolding of `omegaExteriorRadius`. -/
theorem omegaExteriorRadius_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    omegaExteriorRadius S P hL σ =
      lyapunovOpNorm P (switchedMatrixOmegaLimit_nonempty hL σ).some := by rfl

/-- Representative-independence `omegaExteriorRadius S P hL σ = lyapunovOpNorm P M`. -/
theorem omegaExteriorRadius_eq_of_mem (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    omegaExteriorRadius S P hL σ = lyapunovOpNorm P M :=
  lyapunovOpNorm_eq_of_transpose_mul_mul_eq (isCommonWeakLyapunov_iff.mp hL).1
    (transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL
      (switchedMatrixOmegaLimit_nonempty hL σ).some_mem hM)

/-- $\omega$-interior radius $r_I(\sigma) = \|M\|_{P,\mathrm{co}}$ of `S` along `σ`. -/
noncomputable def omegaInteriorRadius (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) : ℝ :=
  lyapunovCoNorm P (switchedMatrixOmegaLimit_nonempty hL σ).some

/-- Definitional unfolding of `omegaInteriorRadius`. -/
theorem omegaInteriorRadius_def (S : κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ)
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    omegaInteriorRadius S P hL σ =
      lyapunovCoNorm P (switchedMatrixOmegaLimit_nonempty hL σ).some := by rfl

/-- Representative-independence `omegaInteriorRadius S P hL σ = lyapunovCoNorm P M`. -/
theorem omegaInteriorRadius_eq_of_mem (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix ι ι ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    omegaInteriorRadius S P hL σ = lyapunovCoNorm P M :=
  lyapunovCoNorm_eq_of_transpose_mul_mul_eq (isCommonWeakLyapunov_iff.mp hL).1
    (transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL
      (switchedMatrixOmegaLimit_nonempty hL σ).some_mem hM)

/-- Nonnegativity of `omegaInteriorRadius S P hL σ`. -/
theorem omegaInteriorRadius_nonneg (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    0 ≤ omegaInteriorRadius S P hL σ := lyapunovCoNorm_nonneg P _

/-- Nonnegativity of `omegaExteriorRadius S P hL σ`. -/
theorem omegaExteriorRadius_nonneg (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    0 ≤ omegaExteriorRadius S P hL σ := lyapunovOpNorm_nonneg P _

/-- `omegaInteriorRadius S P hL σ ≤ omegaExteriorRadius S P hL σ`. -/
theorem omegaInteriorRadius_le_omegaExteriorRadius (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    omegaInteriorRadius S P hL σ ≤ omegaExteriorRadius S P hL σ :=
  lyapunovCoNorm_le_lyapunovOpNorm (isCommonWeakLyapunov_iff.mp hL).1 _

/-- `omegaExteriorRadius S P hL σ ≤ 1`. -/
theorem omegaExteriorRadius_le_one (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    omegaExteriorRadius S P hL σ ≤ 1 :=
  lyapunovOpNorm_le_one_of_mem_switchedMatrixOmegaLimit hL
    (switchedMatrixOmegaLimit_nonempty hL σ).some_mem

/-- Square-root kernel formula for `hP.lyapunovNormAttainingSubmodule A`. -/
theorem lyapunovNormAttainingSubmodule_eq_ker_posSemidefRpow (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    hP.lyapunovNormAttainingSubmodule A =
      LinearMap.ker
        (posSemidefRpow (1 / 2 : ℝ) (lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A)).mulVecLin := by
  have hherm : (lyapunovOpNorm P A ^ 2 • P - Aᵀ * P * A).IsHermitian :=
    (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (sq_nonneg _)) hP.isHermitian).sub
      (conjTranspose_eq_transpose_of_trivial A ▸ isHermitian_conjTranspose_mul_mul A hP.isHermitian)
  have hpsd := PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ by
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_conj_mulVec_eq, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
      ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀ (lyapunovVecNorm_nonneg P (A *ᵥ x)) (lyapunovVecNorm_mulVec_le hP A x) 2
  rw [hP.lyapunovNormAttainingSubmodule_eq_ker]
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact (posSemidefRpow_mulVec_eq_zero_iff hpsd (1 / 2 : ℝ) x).symm

/-- Square-root kernel formula for `hP.lyapunovCoNormAttainingSubmodule A`. -/
theorem lyapunovCoNormAttainingSubmodule_eq_ker_posSemidefRpow (hP : P.PosDef) (A : Matrix ι ι ℝ) :
    hP.lyapunovCoNormAttainingSubmodule A =
      LinearMap.ker
        (posSemidefRpow (1 / 2 : ℝ) (Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P)).mulVecLin := by
  have hherm : (Aᵀ * P * A - lyapunovCoNorm P A ^ 2 • P).IsHermitian :=
    (conjTranspose_eq_transpose_of_trivial A ▸ isHermitian_conjTranspose_mul_mul A
      hP.isHermitian).sub
      (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg (sq_nonneg _)) hP.isHermitian)
  have hpsd := PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ by
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_conj_mulVec_eq, ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef,
      ← lyapunovVecNorm_sq_of_posSemidef hP.posSemidef, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (lyapunovCoNorm_nonneg P A) (lyapunovVecNorm_nonneg P x))
      (lyapunovCoNorm_mul_le_lyapunovVecNorm hP A x) 2
  rw [hP.lyapunovCoNormAttainingSubmodule_eq_ker]
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact (posSemidefRpow_mulVec_eq_zero_iff hpsd (1 / 2 : ℝ) x).symm

/-- Representative-independence of `lyapunovNormAttainingSubmodule` across `ω(σ)`. -/
theorem lyapunovNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ} {M N : Matrix ι ι ℝ}
    (hM : M ∈ switchedMatrixOmegaLimit S σ) (hN : N ∈ switchedMatrixOmegaLimit S σ) :
    (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule M =
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule N := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hMN := transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL hM hN
  ext x; simp only [mem_lyapunovNormAttainingSubmodule_iff,
    lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq hP hMN,
    lyapunovOpNorm_eq_of_transpose_mul_mul_eq hP hMN]

/-- Representative-independence of `lyapunovCoNormAttainingSubmodule` across `ω(σ)`. -/
theorem lyapunovCoNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ} {M N : Matrix ι ι ℝ}
    (hM : M ∈ switchedMatrixOmegaLimit S σ) (hN : N ∈ switchedMatrixOmegaLimit S σ) :
    (isCommonWeakLyapunov_iff.mp hL).1.lyapunovCoNormAttainingSubmodule M =
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovCoNormAttainingSubmodule N := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hMN := transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit hL hM hN
  ext x; simp only [mem_lyapunovCoNormAttainingSubmodule_iff,
    lyapunovVecNorm_mulVec_eq_of_transpose_mul_mul_eq hP hMN,
    lyapunovCoNorm_eq_of_transpose_mul_mul_eq hP hMN]

end GeneralDimensionRadii

section PlanarSplitting

variable {κ : Type*} {S : κ → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}

/-- Planar ($d = 2$) co-norm-attaining subspace $\mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(\sigma)$. -/
noncomputable def planarInteriorSubmodule (S : κ → Matrix (Fin 2) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    Submodule ℝ (Fin 2 → ℝ) := by
  classical
  exact if omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ then
    (isCommonWeakLyapunov_iff.mp hL).1.lyapunovCoNormAttainingSubmodule
      (switchedMatrixOmegaLimit_nonempty hL σ).some
  else if omegaExteriorRadius S P hL σ = 0 then ⊤ else ⊥

/-- Definitional unfolding of `planarInteriorSubmodule`. -/
theorem planarInteriorSubmodule_def (S : κ → Matrix (Fin 2) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    planarInteriorSubmodule S P hL σ =
      if omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ then
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovCoNormAttainingSubmodule
          (switchedMatrixOmegaLimit_nonempty hL σ).some
      else if omegaExteriorRadius S P hL σ = 0 then ⊤ else ⊥ := by
  classical
  exact rfl

/-- Planar ($d = 2$) norm-attaining subspace $\mathbb{K}_{\|\cdot\|_P}(\sigma)$. -/
noncomputable def planarExteriorSubmodule (S : κ → Matrix (Fin 2) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    Submodule ℝ (Fin 2 → ℝ) := by
  classical
  exact if omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ then
    (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule
      (switchedMatrixOmegaLimit_nonempty hL σ).some
  else if omegaExteriorRadius S P hL σ = 0 then ⊥ else ⊤

/-- Definitional unfolding of `planarExteriorSubmodule`. -/
theorem planarExteriorSubmodule_def (S : κ → Matrix (Fin 2) (Fin 2) ℝ)
    (P : Matrix (Fin 2) (Fin 2) ℝ) (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    planarExteriorSubmodule S P hL σ =
      if omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ then
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule
          (switchedMatrixOmegaLimit_nonempty hL σ).some
      else if omegaExteriorRadius S P hL σ = 0 then ⊥ else ⊤ := by
  classical
  exact rfl

/-- When `r_I(σ) < r_E(σ)`, `planarInteriorSubmodule = lyapunovCoNormAttainingSubmodule M`. -/
theorem planarInteriorSubmodule_eq_of_lt (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hlt : omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    planarInteriorSubmodule S P hL σ =
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovCoNormAttainingSubmodule M := by
  classical rw [planarInteriorSubmodule_def]; split_ifs
  exact lyapunovCoNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit hL
    (switchedMatrixOmegaLimit_nonempty hL σ).some_mem hM

/-- When `r_I(σ) < r_E(σ)`, `planarExteriorSubmodule = lyapunovNormAttainingSubmodule M`. -/
theorem planarExteriorSubmodule_eq_of_lt (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hlt : omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) :
    planarExteriorSubmodule S P hL σ =
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule M := by
  classical rw [planarExteriorSubmodule_def]; split_ifs
  exact lyapunovNormAttainingSubmodule_eq_of_mem_switchedMatrixOmegaLimit hL
    (switchedMatrixOmegaLimit_nonempty hL σ).some_mem hM

/-- When `omegaExteriorRadius S P hL σ = 0`, `planarInteriorSubmodule S P hL σ = ⊤`. -/
theorem planarInteriorSubmodule_eq_top_of_eq_zero (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrE : omegaExteriorRadius S P hL σ = 0) : planarInteriorSubmodule S P hL σ = ⊤ := by
  classical rw [planarInteriorSubmodule_def]; split_ifs
  · linarith [omegaInteriorRadius_nonneg hL σ]
  · rfl

/-- When `omegaExteriorRadius S P hL σ = 0`, `planarExteriorSubmodule S P hL σ = ⊥`. -/
theorem planarExteriorSubmodule_eq_bot_of_eq_zero (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrE : omegaExteriorRadius S P hL σ = 0) : planarExteriorSubmodule S P hL σ = ⊥ := by
  classical rw [planarExteriorSubmodule_def]; split_ifs
  · linarith [omegaInteriorRadius_nonneg hL σ]
  · rfl

/-- When `0 < r_I(σ)` and `r_I(σ) = r_E(σ)`, `planarInteriorSubmodule S P hL σ = ⊥`. -/
theorem planarInteriorSubmodule_eq_bot_of_pos_of_eq (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hpos : 0 < omegaInteriorRadius S P hL σ)
    (heq : omegaInteriorRadius S P hL σ = omegaExteriorRadius S P hL σ) :
    planarInteriorSubmodule S P hL σ = ⊥ := by
  classical
  rw [planarInteriorSubmodule_def]; split_ifs <;> first | linarith | rfl

/-- When `0 < r_I(σ)` and `r_I(σ) = r_E(σ)`, `planarExteriorSubmodule S P hL σ = ⊤`. -/
theorem planarExteriorSubmodule_eq_top_of_pos_of_eq (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hpos : 0 < omegaInteriorRadius S P hL σ)
    (heq : omegaInteriorRadius S P hL σ = omegaExteriorRadius S P hL σ) :
    planarExteriorSubmodule S P hL σ = ⊤ := by
  classical
  rw [planarExteriorSubmodule_def]; split_ifs <;> first | linarith | rfl

/-- Unconditional direct sum $\mathbb{R}^2 = \mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(\sigma) \oplus
\mathbb{K}_{\|\cdot\|_P}(\sigma)$ for any planar weak-Lyapunov switched system and signal `σ`. -/
theorem isCompl_planarInteriorSubmodule_planarExteriorSubmodule
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    IsCompl (planarInteriorSubmodule S P hL σ) (planarExteriorSubmodule S P hL σ) := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  rw [planarInteriorSubmodule_def, planarExteriorSubmodule_def]
  split_ifs with hlt hrE0
  · set M₀ := (switchedMatrixOmegaLimit_nonempty hL σ).some
    have hM₀ : M₀ ∈ switchedMatrixOmegaLimit S σ :=
      (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
    set V_I := hP.lyapunovCoNormAttainingSubmodule M₀
    set V_E := hP.lyapunovNormAttainingSubmodule M₀
    have hdisj : Disjoint V_I V_E := Submodule.disjoint_def.mpr fun x hxI hxE ↦ by
      have hI := (omegaInteriorRadius_eq_of_mem hL hM₀).symm ▸
        (mem_lyapunovCoNormAttainingSubmodule_iff hP).mp hxI
      have hE := (omegaExteriorRadius_eq_of_mem hL hM₀).symm ▸
        (mem_lyapunovNormAttainingSubmodule_iff hP).mp hxE
      have hsub : (omegaExteriorRadius S P hL σ - omegaInteriorRadius S P hL σ) *
          lyapunovVecNorm P x = 0 := by linarith
      exact (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp
        ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlt.ne'))
    have hVI_pos : 1 ≤ Module.finrank ℝ V_I :=
      Submodule.one_le_finrank_iff.mpr (hP.lyapunovCoNormAttainingSubmodule_ne_bot M₀)
    have hVE_pos : 1 ≤ Module.finrank ℝ V_E :=
      Submodule.one_le_finrank_iff.mpr (hP.lyapunovNormAttainingSubmodule_ne_bot M₀)
    have hinf : V_I ⊓ V_E = ⊥ := hdisj.eq_bot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V_I V_E
    rw [hinf, finrank_bot, add_zero] at hgrass
    have hdim_two : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    have hsup_le := (Submodule.finrank_le (V_I ⊔ V_E)).trans_eq hdim_two
    exact IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq (by rw [hdim_two]; omega))
  · exact isCompl_top_bot
  · exact isCompl_bot_top

private lemma lyapunovVecNorm_mulVec_eq_zero_of_rE_zero (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrE0 : omegaExteriorRadius S P hL σ = 0) {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M ∈ switchedMatrixOmegaLimit S σ) (x : Fin 2 → ℝ) :
    lyapunovVecNorm P (M *ᵥ x) = 0 := by
  have hle := lyapunovVecNorm_mulVec_le (isCommonWeakLyapunov_iff.mp hL).1 M x
  rw [← omegaExteriorRadius_eq_of_mem hL hM, hrE0, zero_mul] at hle
  exact le_antisymm hle (lyapunovVecNorm_nonneg P _)

private lemma lyapunovVecNorm_mulVec_eq_rE_mul_of_not_lt (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → κ} (hlt : ¬ omegaInteriorRadius S P hL σ < omegaExteriorRadius S P hL σ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) (x : Fin 2 → ℝ) :
    lyapunovVecNorm P (M *ᵥ x) = omegaExteriorRadius S P hL σ * lyapunovVecNorm P x := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hr_eq := le_antisymm (omegaInteriorRadius_le_omegaExteriorRadius hL σ) (not_lt.mp hlt)
  have hle := omegaExteriorRadius_eq_of_mem hL hM ▸ lyapunovVecNorm_mulVec_le hP M x
  refine le_antisymm hle ?_
  have hge := lyapunovCoNorm_mul_le_lyapunovVecNorm hP M x
  rwa [← omegaInteriorRadius_eq_of_mem hL hM, hr_eq] at hge

/-- Planar $\omega$-limit splitting theorem for arbitrary switching signals `σ : ℕ → κ`. -/
theorem planar_omegaLimit_splitting (hL : IsCommonWeakLyapunov S P) (σ : ℕ → κ) :
    IsCompl (planarInteriorSubmodule S P hL σ) (planarExteriorSubmodule S P hL σ) ∧
      (∀ x₀ ∈ planarInteriorSubmodule S P hL σ,
        Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop
          (𝓝 (omegaInteriorRadius S P hL σ * lyapunovVecNorm P x₀))) ∧
      (∀ x₀ ∈ planarExteriorSubmodule S P hL σ,
        Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop
          (𝓝 (omegaExteriorRadius S P hL σ * lyapunovVecNorm P x₀))) ∧
      (∀ x₀ : Fin 2 → ℝ,
        x₀ ∉ (planarInteriorSubmodule S P hL σ : Set (Fin 2 → ℝ)) ∪
            (planarExteriorSubmodule S P hL σ : Set (Fin 2 → ℝ)) →
          ∃ c : ℝ, Tendsto (fun n ↦ lyapunovVecNorm P (switchedProd S σ n *ᵥ x₀)) atTop (𝓝 c) ∧
            omegaInteriorRadius S P hL σ * lyapunovVecNorm P x₀ < c ∧
            c < omegaExteriorRadius S P hL σ * lyapunovVecNorm P x₀) := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  let M₀ := (switchedMatrixOmegaLimit_nonempty hL σ).some
  have hM₀ : M₀ ∈ switchedMatrixOmegaLimit S σ := (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
  have hlim_M₀ := tendsto_lyapunovVecNorm_switchedProd_of_mem hL hM₀
  refine ⟨isCompl_planarInteriorSubmodule_planarExteriorSubmodule hL σ, ?_, ?_, ?_⟩
  · intro x₀ hx₀
    rw [planarInteriorSubmodule_def] at hx₀
    split_ifs at hx₀ with hlt hrE0
    · rw [omegaInteriorRadius_eq_of_mem hL hM₀,
        ← (mem_lyapunovCoNormAttainingSubmodule_iff hP).mp hx₀]; exact hlim_M₀ x₀
    · have hrI0 := le_antisymm ((omegaInteriorRadius_le_omegaExteriorRadius hL σ).trans_eq hrE0)
        (omegaInteriorRadius_nonneg hL σ)
      rw [hrI0, zero_mul, ← lyapunovVecNorm_mulVec_eq_zero_of_rE_zero hL hrE0 hM₀ x₀]
      exact hlim_M₀ x₀
    · rw [Submodule.mem_bot] at hx₀; subst hx₀; simp
  · intro x₀ hx₀
    rw [planarExteriorSubmodule_def] at hx₀
    split_ifs at hx₀ with hlt hrE0
    · rw [omegaExteriorRadius_eq_of_mem hL hM₀,
        ← (mem_lyapunovNormAttainingSubmodule_iff hP).mp hx₀]; exact hlim_M₀ x₀
    · rw [Submodule.mem_bot] at hx₀; subst hx₀; simp
    · rw [← lyapunovVecNorm_mulVec_eq_rE_mul_of_not_lt hL hlt hM₀ x₀]; exact hlim_M₀ x₀
  · intro x₀ hx₀_not
    rw [planarInteriorSubmodule_def, planarExteriorSubmodule_def] at hx₀_not
    split_ifs at hx₀_not with hlt hrE0
    · rw [mem_union, not_or] at hx₀_not
      refine ⟨lyapunovVecNorm P (M₀ *ᵥ x₀), hlim_M₀ x₀, ?_, ?_⟩
      · rw [omegaInteriorRadius_eq_of_mem hL hM₀]
        exact lt_of_le_of_ne (lyapunovCoNorm_mul_le_lyapunovVecNorm hP M₀ x₀) fun heq ↦
          hx₀_not.1 ((mem_lyapunovCoNormAttainingSubmodule_iff hP).mpr heq.symm)
      · rw [omegaExteriorRadius_eq_of_mem hL hM₀]
        exact lt_of_le_of_ne (lyapunovVecNorm_mulVec_le hP M₀ x₀) fun heq ↦
          hx₀_not.2 ((mem_lyapunovNormAttainingSubmodule_iff hP).mpr heq)
    · exact (hx₀_not (Or.inl trivial)).elim
    · exact (hx₀_not (Or.inr trivial)).elim

private lemma omegaExteriorRadius_eq_zero_or_one_of_isRecurrentPt [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    omegaExteriorRadius S P hL σ = 0 ∨ omegaExteriorRadius S P hL σ = 1 := by
  obtain ⟨r, hr01, hr_sub⟩ := exists_lyapunovOpNorm_eq_zero_or_one_of_isRecurrentPt hL hrec
  have h := (omegaExteriorRadius_eq_of_mem hL
    (switchedMatrixOmegaLimit_nonempty hL σ).some_mem).trans
    (hr_sub (switchedMatrixOmegaLimit_nonempty hL σ).some_mem)
  rwa [h]

private lemma mem_switchedCentralSubmodule_iff_of_mem (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ switchedMatrixOmegaLimit S σ) (x : Fin 2 → ℝ) :
    x ∈ switchedCentralSubmodule S P hL σ ↔ lyapunovVecNorm P (M *ᵥ x) = lyapunovVecNorm P x := by
  rw [mem_switchedCentralSubmodule_iff]
  have hanti := hL.antitone_lyapunovVecNorm_switchedProd σ x
  have hlim := tendsto_lyapunovVecNorm_switchedProd_of_mem hL hM x
  refine ⟨fun hall ↦ tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hall n).symm),
    fun heq n ↦ le_antisymm (by simpa using hanti (Nat.zero_le n)) ?_⟩
  rw [← heq]
  exact le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop n] with _ hk; exact hanti hk)

/-- For recurrent `σ` over discrete `κ`, `planarInteriorSubmodule S P hL σ =
switchedStableSubmodule S σ`. -/
theorem planarInteriorSubmodule_eq_switchedStableSubmodule [TopologicalSpace κ] [DiscreteTopology κ]
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    planarInteriorSubmodule S P hL σ = switchedStableSubmodule S σ := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  let M₀ := (switchedMatrixOmegaLimit_nonempty hL σ).some
  have hM₀ : M₀ ∈ switchedMatrixOmegaLimit S σ := (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
  have hlim_M₀ := tendsto_lyapunovVecNorm_switchedProd_of_mem hL hM₀
  have hEs_iff : ∀ x : Fin 2 → ℝ, x ∈ switchedStableSubmodule S σ ↔
      lyapunovVecNorm P (M₀ *ᵥ x) = 0 := fun x ↦ by
    rw [mem_switchedStableSubmodule_iff_lyapunovVecNorm hP]
    exact ⟨fun h0 ↦ tendsto_nhds_unique (hlim_M₀ x) h0, fun h0 ↦ h0 ▸ hlim_M₀ x⟩
  have hr01 := omegaExteriorRadius_eq_zero_or_one_of_isRecurrentPt hL hrec
  rw [planarInteriorSubmodule_def]
  split_ifs with hlt hrE0
  · have hEs_ne_bot : switchedStableSubmodule S σ ≠ ⊥ := fun hbot ↦ by
      have hEc_top : switchedCentralSubmodule S P hL σ = ⊤ := by
        simpa [hbot] using
          (isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec).sup_eq_top
      obtain ⟨x₀, hx₀1, hx₀co⟩ := exists_lyapunovVecNorm_eq_one_and_lyapunovCoNorm hP M₀
      have hx₀_Ec : x₀ ∈ switchedCentralSubmodule S P hL σ := by simp [hEc_top]
      have hrI1 : omegaInteriorRadius S P hL σ = 1 := by
        rw [omegaInteriorRadius_eq_of_mem hL hM₀, ← hx₀co,
          (mem_switchedCentralSubmodule_iff_of_mem hL hM₀ x₀).mp hx₀_Ec, hx₀1]
      linarith [omegaExteriorRadius_le_one hL σ]
    obtain ⟨x₀, hx₀_Es, hx₀_ne⟩ := (Submodule.ne_bot_iff _).mp hEs_ne_bot
    have hrI0 : lyapunovCoNorm P M₀ = 0 := (lyapunovCoNorm_eq_zero_iff_ker_ne_bot hP M₀).mpr <|
      (Submodule.ne_bot_iff _).mpr ⟨x₀, LinearMap.mem_ker.mpr
        ((lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp ((hEs_iff x₀).mp hx₀_Es)), hx₀_ne⟩
    ext x; rw [mem_lyapunovCoNormAttainingSubmodule_iff, hrI0, zero_mul, hEs_iff]
  · symm; rw [Submodule.eq_top_iff']; intro x; rw [hEs_iff]
    exact lyapunovVecNorm_mulVec_eq_zero_of_rE_zero hL hrE0 hM₀ x
  · symm; rw [Submodule.eq_bot_iff]; intro x hx
    have h := lyapunovVecNorm_mulVec_eq_rE_mul_of_not_lt hL hlt hM₀ x
    rw [(hEs_iff x).mp hx, hr01.resolve_left hrE0, one_mul] at h
    exact (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp h.symm

/-- For recurrent `σ` over discrete `κ`, `planarExteriorSubmodule S P hL σ =
switchedCentralSubmodule S P hL σ`. -/
theorem planarExteriorSubmodule_eq_switchedCentralSubmodule [TopologicalSpace κ]
    [DiscreteTopology κ] (hL : IsCommonWeakLyapunov S P) {σ : ℕ → κ}
    (hrec : IsRecurrentPt (shift (1 : ℕ)) σ) :
    planarExteriorSubmodule S P hL σ = switchedCentralSubmodule S P hL σ := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  let M₀ := (switchedMatrixOmegaLimit_nonempty hL σ).some
  have hM₀ : M₀ ∈ switchedMatrixOmegaLimit S σ := (switchedMatrixOmegaLimit_nonempty hL σ).some_mem
  have hr01 := omegaExteriorRadius_eq_zero_or_one_of_isRecurrentPt hL hrec
  rw [planarExteriorSubmodule_def]
  split_ifs with hlt hrE0
  · have hrE1 : lyapunovOpNorm P M₀ = 1 :=
      (omegaExteriorRadius_eq_of_mem hL hM₀).symm.trans <|
        hr01.resolve_left fun h0 ↦ by linarith [omegaInteriorRadius_nonneg hL σ]
    ext x; rw [mem_lyapunovNormAttainingSubmodule_iff, hrE1, one_mul,
      mem_switchedCentralSubmodule_iff_of_mem hL hM₀ x]
  · symm; rw [Submodule.eq_bot_iff]; intro x hx
    exact (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp <|
      ((mem_switchedCentralSubmodule_iff_of_mem hL hM₀ x).mp hx).symm.trans
        (lyapunovVecNorm_mulVec_eq_zero_of_rE_zero hL hrE0 hM₀ x)
  · symm; rw [Submodule.eq_top_iff']; intro x
    rw [mem_switchedCentralSubmodule_iff_of_mem hL hM₀ x,
      lyapunovVecNorm_mulVec_eq_rE_mul_of_not_lt hL hlt hM₀ x, hr01.resolve_left hrE0, one_mul]

end PlanarSplitting

end RadiiAndPlanarSplitting

end Papers.arxiv_1108_0239
