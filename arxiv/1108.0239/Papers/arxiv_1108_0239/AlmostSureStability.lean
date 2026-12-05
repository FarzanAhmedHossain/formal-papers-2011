module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiongping Dai, Yu Huang, and Mingqing Xiao,
"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems", arXiv:1108.0239 (v1), https://arxiv.org/abs/1108.0239. Original paper copyright (c)
2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_1108_0239.NonchaoticSignals

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_1108_0239.RecurrentAndPlanarSplitting

/-!
# Generic Recurrent Stability and Almost Sure Stability Under a Weak Lyapunov Matrix

Formalization of Section 1.4 (Theorem B and inline non-absolute-stability benchmark) and Section 4
of Xiongping Dai, Yu Huang, and Mingqing Xiao, *"Stability Criteria via Common Non-strict Lyapunov
Matrix for Discrete-time Linear Switched Systems"* (`arXiv:1108.0239v1`), establishing asymptotic
stability along generic recurrent switching signals and almost sure stability under atomless
ergodic shift probability measures in dimensions $d = 2$ and $d = 3$:

1. **Spectral attainment and generic switching under invariance**:
   `isSwitchedStableAt_iff_lyapunovOpNorm`,
   `perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule`,
   `isSwitchedStableAt_of_lyapunovOpNorm_lt_one`,
   `isSwitchedStableAt_of_isGenericSignal_of_mapsTo`, and
   `isSwitchedStableAt_of_isGenericSignal_of_map_eq`.
2. **Exceptional periodic shift orbits and repaired generic recurrent stability ($d = 2, 3$)**:
   `forall_shift_ne_periodicSignal_zero_one_iff`,
   `spatialExceptionalPeriodicSignals`,
   `forall_shift_notMem_spatialBasePeriodicSignals_iff`,
   `isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`, and
   `isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`.
3. **Cyclic-shift counterexamples**:
   `thmIV_4_planar_shift_counterexample` ($d = 2$) and
   `thmIV_4_spatial_shift_counterexample` ($d = 3$).
4. **Almost sure stability under atomless ergodic shift measures and benchmark**:
   `ae_isSwitchedStableAt_of_noAtoms_ergodic`,
   `ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic`, and
   `secI_4_not_isAbsolutelyStable_benchmark`.

## Main declarations

* `Papers.arxiv_1108_0239.isSwitchedStableAt_iff_lyapunovOpNorm`,
  `Papers.arxiv_1108_0239.perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_lyapunovOpNorm_lt_one`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_isGenericSignal_of_mapsTo`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_isGenericSignal_of_map_eq`.
* `Papers.arxiv_1108_0239.forall_shift_ne_periodicSignal_zero_one_iff`,
  `Papers.arxiv_1108_0239.spatialExceptionalPeriodicSignals`,
  `Papers.arxiv_1108_0239.finite_spatialExceptionalPeriodicSignals`,
  `Papers.arxiv_1108_0239.countable_spatialExceptionalPeriodicSignals`,
  `Papers.arxiv_1108_0239.forall_shift_notMem_spatialBasePeriodicSignals_iff`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`.
* `Papers.arxiv_1108_0239.thmIV_4_planar_shift_counterexample`,
  `Papers.arxiv_1108_0239.thmIV_4_spatial_shift_counterexample`.
* `Papers.arxiv_1108_0239.ae_isSwitchedStableAt_of_noAtoms_ergodic`,
  `Papers.arxiv_1108_0239.ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic`,
  `Papers.arxiv_1108_0239.secI_4_not_isAbsolutelyStable_benchmark`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 1.4, Theorem B (lines 299--310) and Section 4.2, Proof of Theorem B (lines 1083--1102):
  `ae_isSwitchedStableAt_of_noAtoms_ergodic`,
  `ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic`.
* Section 1.4 inline benchmark (`main.tex`, line 312):
  `secI_4_not_isAbsolutelyStable_benchmark`.
* Section 4.1 (line 820):
  `isSwitchedStableAt_iff_lyapunovOpNorm`.
* Section 4.1, Lemma 4.1 (lines 826--836): established in
  `PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.BergerWang` as
  `Matrix.isAbsolutelyStable_of_forall_isRecurrentPt`.
* Section 4.1, Lemma 4.2 (lines 845--853): established in
  `PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.WeakLyapunov` as
  `Matrix.perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule`, specialized to
  `lyapunovUnitSubmodule` in `perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule`.
* Section 4.1, Lemma 4.3 (lines 858--907):
  `isSwitchedStableAt_of_isGenericSignal_of_mapsTo`,
  `isSwitchedStableAt_of_isGenericSignal_of_map_eq`.
* Section 4.1, Theorem 4.4 (lines 913--1049, including line 932, Eqs. (4.2)--(4.3), and the
  unnumbered display on lines 1042--1045):
  `isSwitchedStableAt_of_lyapunovOpNorm_lt_one`,
  `forall_shift_ne_periodicSignal_zero_one_iff`,
  `spatialExceptionalPeriodicSignals`,
  `spatialExceptionalPeriodicSignals_def`,
  `mem_spatialExceptionalPeriodicSignals_iff`,
  `finite_spatialExceptionalPeriodicSignals`,
  `countable_spatialExceptionalPeriodicSignals`,
  `forall_shift_notMem_spatialBasePeriodicSignals_iff`,
  `isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`,
  `isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`,
  `thmIV_4_planar_shift_counterexample`,
  `thmIV_4_spatial_shift_counterexample`.

## Formalization notes

* **Section 4.1, Theorem 4.4 (`main.tex`, lines 913--929 vs. lines 938, 993, and 1042--1045,
  `arXiv:1108.0239v1`)**: The proof of Theorem 4.4 excludes the full forward shift orbits of the
  exceptional periodic words via $\sigma(\cdot + n) \ne (\widehat{1, 2}, \dots)$ in Eq. (4.2)
  (line 938) and $\sigma(\cdot + n) \notin \{(\widehat{1, 2}, \dots), (\widehat{1, 2, 2}, \dots)\}$
  in Eq. (4.3) (line 993, together with the symmetric case in the unnumbered display on lines
  1042--1045), whereas the displayed theorem statement on lines 918 and 924--925 omits cyclic
  shifts of those periodic words:
  1. In part (1) ($d = 2$), line 918 excludes only $(1, 2, 1, 2, \dots)$ and omits its cyclic shift
     $(2, 1, 2, 1, \dots)$. For the golden-ratio pair $S_0 = \alpha \bigl[\begin{smallmatrix} 1 &
     0 \\ 1 & 1 \end{smallmatrix}\bigr]$, $S_1 = \alpha \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1
     \end{smallmatrix}\bigr]$ with $\alpha = (\sqrt{5} - 1)/2$ and $P = I_2$, all standing and
     local hypotheses hold, yet $\sigma = (2, 1, 2, 1, \dots)$ is generic, recurrent, and unstable
     (`thmIV_4_planar_shift_counterexample`).
  2. In part (2) ($d = 3$), lines 924--925 list $w \in \{(1, 2), (2, 1), (1, 2, 2), (2, 1, 1)\}$
     and omit the four non-initial cyclic shifts $(2, 2, 1), (2, 1, 2), (1, 1, 2), (1, 2, 1)$ of
     the period-$3$ words. For the nilpotent pair $S_0 e_0 = e_1$ ($S_0 e_1 = S_0 e_2 = 0$) and
     $S_1 e_1 = e_2, S_1 e_2 = e_0$ ($S_1 e_0 = 0$) with $P = I_3$, all standing and local
     hypotheses hold, yet $\sigma = (2, 2, 1, 2, 2, 1, \dots)$ is generic, recurrent, outside the
     four listed signals, and unstable (`thmIV_4_spatial_shift_counterexample`).
  Excluding both period-$2$ signals in $d = 2$
  (`isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`) and all eight periodic signals
  in the shift orbits of $(1, 2), (1, 2, 2), (2, 1, 1)$ in $d = 3$
  (`isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`) matches Eqs. (4.2)--(4.3)
  (and the symmetric case on lines 1042--1045) for recurrent signals and leaves Theorem B
  unaffected because every finite set of periodic signals has measure zero under any atomless
  measure.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Set Matrix SymbolicDynamics.FullShift
open scoped Matrix Topology

/-! ### 1. Spectral attainment and generic switching criteria under weak Lyapunov matrices -/

section GenericInvariance

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Norm-independence of switched stability: for any positive-definite matrix `P`, `S` is
switched-stable along `σ` if and only if `lyapunovOpNorm P (switchedProd S σ n) → 0` as `n → ∞`. -/
theorem isSwitchedStableAt_iff_lyapunovOpNorm {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {S : κ → Matrix ι ι ℝ} {σ : ℕ → κ} :
    IsSwitchedStableAt S σ ↔
      Tendsto (fun n ↦ lyapunovOpNorm P (switchedProd S σ n)) atTop (𝓝 0) := by
  rw [isSwitchedStableAt_iff,
    hP.posSemidef.toLyapunovSeminorm.tendsto_zero_iff_matrixOpNorm_tendsto_zero
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero]
  exact tendsto_congr fun n ↦ hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm (switchedProd S σ n)

/-- Under a common weak quadratic Lyapunov matrix `P`, if `lyapunovOpNorm P (S k) = 1` and the
isometric subspace `hL.1.lyapunovUnitSubmodule (hL.2 k)` is forward-invariant under `S k`, then
`perronRoot (S k) = 1`. -/
theorem perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule
    {S : κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P) {k : κ}
    (hnorm : lyapunovOpNorm P (S k) = 1)
    (hinv : ∀ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 k),
      S k *ᵥ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 k)) :
    perronRoot (S k) = 1 := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  have hunit := hP.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule (hPS k) hnorm
  exact perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule hP hnorm fun x hx ↦ by
    rw [← hunit] at hx ⊢
    exact hinv x hx

private lemma tendsto_atTop_card_filter_of_infinite {p : ℕ → Prop} [DecidablePred p]
    (hinf : {n : ℕ | p n}.Infinite) :
    Tendsto (fun N : ℕ ↦ ((Finset.range N).filter p).card) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq M
  refine eventually_atTop.mpr ⟨s.sup id + 1, fun N hN ↦ ?_⟩
  rw [← hs_card]
  refine Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
  · have hle : x ≤ s.sup id := Finset.le_sup (f := id) hx
    omega
  · exact hs_sub hx

private lemma isSwitchedStableAt_of_lyapunovOpNorm_lt_one_of_infinite {S : κ → Matrix ι ι ℝ}
    {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P) {k : κ}
    (hlt : lyapunovOpNorm P (S k) < 1) {σ : ℕ → κ} (hinf : {n : ℕ | σ n = k}.Infinite) :
    IsSwitchedStableAt S σ := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  let q : ℝ := lyapunovOpNorm P (S k)
  have hq_nn : 0 ≤ q := lyapunovOpNorm_nonneg P (S k)
  let cnt : ℕ → ℕ := fun N ↦ ((Finset.range N).filter (fun n ↦ σ n = k)).card
  have hbound : ∀ N : ℕ, lyapunovOpNorm P (switchedProd S σ N) ≤ q ^ cnt N := fun N ↦ by
    induction N with
    | zero =>
      have hc0 : cnt 0 = 0 := by simp [cnt]
      rw [hc0, pow_zero]
      exact hL.lyapunovOpNorm_switchedProd_le_one σ 0
    | succ N ih =>
      rw [switchedProd_succ]
      by_cases hN : σ N = k
      · have hcnt : cnt (N + 1) = cnt N + 1 := by
          simp [cnt, Finset.range_add_one, Finset.filter_insert, hN]
        rw [hcnt, pow_succ', hN]
        exact (lyapunovOpNorm_mul_le hP (S k) (switchedProd S σ N)).trans
          (mul_le_mul_of_nonneg_left ih hq_nn)
      · have hcnt : cnt (N + 1) = cnt N := by
          simp [cnt, Finset.range_add_one, Finset.filter_insert, hN]
        have hk_le : lyapunovOpNorm P (S (σ N)) ≤ 1 :=
          (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hPS (σ N))
        rw [hcnt]
        exact (lyapunovOpNorm_mul_le hP (S (σ N)) (switchedProd S σ N)).trans
          ((mul_le_mul hk_le ih (lyapunovOpNorm_nonneg P _) zero_le_one).trans_eq (one_mul _))
  rw [isSwitchedStableAt_iff_lyapunovOpNorm hP]
  exact squeeze_zero (fun N ↦ lyapunovOpNorm_nonneg P _) hbound
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hlt).comp
      (tendsto_atTop_card_filter_of_infinite hinf))

/-- Under a common weak quadratic Lyapunov matrix `P` for `S : Fin 2 → Matrix ι ι ℝ`, if either
mode satisfies `lyapunovOpNorm P (S k) < 1`, then every generic switching signal `σ : ℕ → Fin 2` is
switched-stable for `S`. -/
theorem isSwitchedStableAt_of_lyapunovOpNorm_lt_one
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    (hlt : lyapunovOpNorm P (S 0) < 1 ∨ lyapunovOpNorm P (S 1) < 1) {σ : ℕ → Fin 2}
    (hσ : IsGenericSignal σ) :
    IsSwitchedStableAt S σ := by
  rcases hlt with h0 | h1
  · exact isSwitchedStableAt_of_lyapunovOpNorm_lt_one_of_infinite hL h0
      (isGenericSignal_iff.mp hσ 0)
  · exact isSwitchedStableAt_of_lyapunovOpNorm_lt_one_of_infinite hL h1
      (isGenericSignal_iff.mp hσ 1)

private lemma exists_strictMono_of_infinite_nat {s : Set ℕ} (hs : s.Infinite) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ i : ℕ, m i ∈ s := by
  choose nxt hnxt_mem hnxt_gt using fun prev : ℕ ↦ hs.exists_gt prev
  let m : ℕ → ℕ := fun i ↦ Nat.rec (nxt 0) (fun _ acc ↦ nxt acc) i
  refine ⟨m, strictMono_nat_of_lt_succ fun i ↦ hnxt_gt (m i), fun i ↦ ?_⟩
  cases i with
  | zero => exact hnxt_mem 0
  | succ j => exact hnxt_mem (m j)

private lemma isSwitchedStableAt_of_mapsTo_mode {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) {a b : Fin 2} (hab : a ≠ b)
    (hnorm_a : lyapunovOpNorm P (S a) = 1) (hnorm_b : lyapunovOpNorm P (S b) = 1)
    (hdisj : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S a) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S b) = ⊥)
    (hinv : ∀ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S a),
      S a *ᵥ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S a))
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ) :
    IsSwitchedStableAt S σ := by
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  obtain ⟨m, hm_mono, hm_trans⟩ :=
    exists_strictMono_of_infinite_nat (hσ.infinite_transitions_fin_two hab)
  rw [isSwitchedStableAt_iff_forall_mulVec]
  intro x₀
  rw [← mem_switchedStableSubmodule_iff, mem_switchedStableSubmodule_iff_lyapunovVecNorm hP]
  have hlim_r := tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot hL σ x₀
  set r : ℝ := ‖WithLp.toLp 2 (switchedLimitQuadRoot S P hL σ *ᵥ x₀)‖
  obtain ⟨c₁, hc₁, _, _, hbd⟩ :=
    hP.posSemidef.toLyapunovSeminorm.exists_pos_mul_norm_le_and_le_mul_norm
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero
  let R : ℝ := c₁⁻¹ * lyapunovVecNorm P x₀
  have hanti := hL.antitone_lyapunovVecNorm_switchedProd σ x₀
  have hin_ball : ∀ i : ℕ, switchedProd S σ (m i) *ᵥ x₀ ∈ Metric.closedBall (0 : ι → ℝ) R :=
    fun i ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : c₁ * ‖switchedProd S σ (m i) *ᵥ x₀‖ ≤ lyapunovVecNorm P x₀ :=
        (hbd _).1.trans (by simpa using hanti (Nat.zero_le (m i)))
      exact (le_inv_mul_iff₀ hc₁).mpr h1
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) R).tendsto_subseq hin_ball
  let k : ℕ → ℕ := m ∘ φ
  have hk_mono : StrictMono k := hm_mono.comp hφ_mono
  have hk1_mono : StrictMono fun i : ℕ ↦ k i + 1 :=
    fun i j hij ↦ Nat.add_lt_add_right (hk_mono hij) 1
  have hk2_mono : StrictMono fun i : ℕ ↦ k i + 2 :=
    fun i j hij ↦ Nat.add_lt_add_right (hk_mono hij) 2
  have hcont_norm : Continuous (lyapunovVecNorm P : (ι → ℝ) → ℝ) := by
    rw [← hP.posSemidef.toLyapunovSeminorm_def]
    exact hP.posSemidef.toLyapunovSeminorm.continuous_of_fintype
  have hcont_a : Continuous fun z : ι → ℝ ↦ S a *ᵥ z := continuous_const.matrix_mulVec continuous_id
  have hcont_b : Continuous fun z : ι → ℝ ↦ S b *ᵥ z := continuous_const.matrix_mulVec continuous_id
  have hstep1 : Tendsto (fun i ↦ switchedProd S σ (k i + 1) *ᵥ x₀) atTop (𝓝 (S a *ᵥ y)) :=
    ((hcont_a.tendsto y).comp hφ_lim).congr fun i ↦ by
      dsimp only [k, Function.comp_apply]
      rw [switchedProd_succ, (hm_trans (φ i)).1, mulVec_mulVec]
  have hstep2 :
      Tendsto (fun i ↦ switchedProd S σ (k i + 2) *ᵥ x₀) atTop (𝓝 (S b *ᵥ (S a *ᵥ y))) :=
    ((hcont_b.tendsto (S a *ᵥ y)).comp hstep1).congr fun i ↦ by
      dsimp only [k, Function.comp_apply]
      rw [show m (φ i) + 2 = (m (φ i) + 1) + 1 from rfl,
        switchedProd_succ S σ (m (φ i) + 1), (hm_trans (φ i)).2, ← mulVec_mulVec]
  have hy_norm : lyapunovVecNorm P y = r :=
    tendsto_nhds_unique ((hcont_norm.tendsto y).comp hφ_lim) (hlim_r.comp hk_mono.tendsto_atTop)
  have hSay_norm : lyapunovVecNorm P (S a *ᵥ y) = r :=
    tendsto_nhds_unique ((hcont_norm.tendsto _).comp hstep1) (hlim_r.comp hk1_mono.tendsto_atTop)
  have hSbSay_norm : lyapunovVecNorm P (S b *ᵥ (S a *ᵥ y)) = r :=
    tendsto_nhds_unique ((hcont_norm.tendsto _).comp hstep2) (hlim_r.comp hk2_mono.tendsto_atTop)
  have hy_Ka : y ∈ hP.lyapunovNormAttainingSubmodule (S a) := by
    rw [mem_lyapunovNormAttainingSubmodule_iff, hnorm_a, one_mul, hSay_norm, hy_norm]
  have hSay_Kb : S a *ᵥ y ∈ hP.lyapunovNormAttainingSubmodule (S b) := by
    rw [mem_lyapunovNormAttainingSubmodule_iff, hnorm_b, one_mul, hSbSay_norm, hSay_norm]
  have hSay_bot : S a *ᵥ y ∈ (⊥ : Submodule ℝ (ι → ℝ)) := by
    rw [← hdisj]
    exact ⟨hinv y hy_Ka, hSay_Kb⟩
  have hr0 : r = 0 := by
    rw [← hSay_norm, (Submodule.mem_bot ℝ).mp hSay_bot, lyapunovVecNorm_zero]
  rwa [hr0] at hlim_r

/-- Under a common weak quadratic Lyapunov matrix `P` for `S : Fin 2 → Matrix ι ι ℝ` with
`lyapunovOpNorm P (S 0) = 1`, `lyapunovOpNorm P (S 1) = 1`, trivial intersection of the
norm-attaining subspaces `K(S 0) ⊓ K(S 1) = ⊥`, and forward invariance of either `K(S 0)` under
`S 0` or `K(S 1)` under `S 1`, every generic switching signal `σ : ℕ → Fin 2` is switched-stable
for `S`. -/
theorem isSwitchedStableAt_of_isGenericSignal_of_mapsTo
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    (hnorm₀ : lyapunovOpNorm P (S 0) = 1) (hnorm₁ : lyapunovOpNorm P (S 1) = 1)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1) = ⊥)
    (hinv : (∀ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0),
        S 0 *ᵥ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0)) ∨
      (∀ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1),
        S 1 *ᵥ x ∈ (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1)))
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ) :
    IsSwitchedStableAt S σ := by
  rcases hinv with h0 | h1
  · exact isSwitchedStableAt_of_mapsTo_mode hL (by omega : (0 : Fin 2) ≠ 1) hnorm₀ hnorm₁ hK h0 hσ
  · have hK' : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1) ⊓
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0) = ⊥ := by
      rwa [inf_comm]
    exact isSwitchedStableAt_of_mapsTo_mode hL (by omega : (1 : Fin 2) ≠ 0)
      hnorm₁ hnorm₀ hK' h1 hσ

/-- Image-equality formulation of generic weak-Lyapunov stability: if `lyapunovOpNorm P (S 0) = 1`,
`lyapunovOpNorm P (S 1) = 1`, `K(S 0) ⊓ K(S 1) = ⊥`, and either `S 0(K(S 0)) = K(S 0)` or
`S 1(K(S 1)) = K(S 1)`, then every generic switching signal `σ : ℕ → Fin 2` is switched-stable for
`S`. -/
theorem isSwitchedStableAt_of_isGenericSignal_of_map_eq
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    (hnorm₀ : lyapunovOpNorm P (S 0) = 1) (hnorm₁ : lyapunovOpNorm P (S 1) = 1)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1) = ⊥)
    (hmap : Submodule.map (S 0).mulVecLin
          ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0)) =
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 0) ∨
      Submodule.map (S 1).mulVecLin
          ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1)) =
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovNormAttainingSubmodule (S 1))
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ) :
    IsSwitchedStableAt S σ := by
  refine isSwitchedStableAt_of_isGenericSignal_of_mapsTo hL hnorm₀ hnorm₁ hK ?_ hσ
  rcases hmap with h0 | h1
  · exact Or.inl fun x hx ↦ h0 ▸ Submodule.mem_map_of_mem hx
  · exact Or.inr fun x hx ↦ h1 ▸ Submodule.mem_map_of_mem hx

end GenericInvariance

/-! ### 2. Exceptional periodic shift orbits on `ℕ → Fin 2` -/

section ExceptionalOrbits

private lemma eq_shift_periodicSignal_of_isRecurrentPt {κ : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] {σ : ℕ → κ}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) {n m : ℕ} (hm : 0 < m) {w : Fin m → κ}
    (hshift : shift n σ = periodicSignal hm w) :
    ∃ r < m, σ = shift r (periodicSignal hm w) := by
  have hper_tail : ∀ j : ℕ, n ≤ j → σ (j + m) = σ j := fun j hj ↦ by
    have h1 := congrFun hshift (j - n + m)
    have h2 := congrFun hshift (j - n)
    rw [shift_apply, periodicSignal_apply] at h1 h2
    have hmod : (j - n + m) % m = (j - n) % m := Nat.add_mod_right (j - n) m
    have heq1 : n + (j - n + m) = j + m := by omega
    have heq2 : n + (j - n) = j := by omega
    rw [heq1] at h1
    rw [heq2] at h2
    exact h1.trans (by simp_rw [hmod]; exact h2.symm)
  have hper_σ : ∀ i : ℕ, σ (i + m) = σ i := fun i ↦ by
    obtain ⟨t, ht_ge, ht_pre⟩ := isRecurrentPt_shift_one_iff_atTop.mp hrec (i + m + 1) n
    have hti : σ (t + i) = σ i := ht_pre i (by omega)
    have htim : σ (t + (i + m)) = σ (i + m) := ht_pre (i + m) (by omega)
    rw [← htim, ← add_assoc, hper_tail (t + i) (by omega), hti]
  have hmul_σ : ∀ (q i : ℕ), σ (q * m + i) = σ i := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      intro i
      rw [Nat.succ_mul, add_right_comm, hper_σ, ih]
  let raw : ℕ := (n + 1) * m - n
  have hle_nm : n ≤ (n + 1) * m :=
    (Nat.le_add_right n 1).trans (Nat.le_mul_of_pos_right (n + 1) hm)
  have hraw_add : n + raw = (n + 1) * m := by dsimp [raw]; omega
  have hσ_raw : σ = shift raw (periodicSignal hm w) := by
    rw [← hshift, ← shift_add, hraw_add]
    funext i
    exact (hmul_σ (n + 1) i).symm
  refine ⟨raw % m, Nat.mod_lt raw hm, ?_⟩
  rw [hσ_raw]
  funext i
  simp only [shift_apply, periodicSignal_apply]
  congr 1
  ext
  simp [Nat.add_mod]

private lemma mod_three_cases (k : ℕ) : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega

private lemma shift_one_periodicSignal_two (a b : Fin 2) :
    shift 1 (periodicSignal Nat.zero_lt_two ![a, b]) =
      periodicSignal Nat.zero_lt_two ![b, a] := by
  funext k
  rw [shift_apply, periodicSignal_apply, periodicSignal_apply]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hk1 : (1 + k) % 2 = 1 := by omega
    simp [hk, hk1]
  · have hk1 : (1 + k) % 2 = 0 := by omega
    simp [hk, hk1]

private lemma shift_one_periodicSignal_three (a b c : Fin 2) :
    shift 1 (periodicSignal (Nat.zero_lt_succ 2) ![a, b, c]) =
      periodicSignal (Nat.zero_lt_succ 2) ![b, c, a] := by
  funext k
  rw [shift_apply, periodicSignal_apply, periodicSignal_apply]
  rcases mod_three_cases k with hmod | hmod | hmod
  · have hk1 : (1 + k) % 3 = 1 := by omega
    simp [hmod, hk1]
  · have hk1 : (1 + k) % 3 = 2 := by omega
    simp [hmod, hk1]
  · have hk1 : (1 + k) % 3 = 0 := by omega
    simp [hmod, hk1]

private lemma shift_two_periodicSignal_three (a b c : Fin 2) :
    shift 2 (periodicSignal (Nat.zero_lt_succ 2) ![a, b, c]) =
      periodicSignal (Nat.zero_lt_succ 2) ![c, a, b] := by
  rw [← shift_one_periodicSignal_three b c a, ← shift_one_periodicSignal_three a b c]
  exact shift_add 1 1 _

/-- For a recurrent binary switching signal `σ : ℕ → Fin 2`, the forward shift orbit of `σ` avoids
`periodicSignal Nat.zero_lt_two ![0, 1]` at every time `n : ℕ` if and only if `σ` is neither of
the two alternating period-`2` signals `![0, 1]` and `![1, 0]`. -/
theorem forall_shift_ne_periodicSignal_zero_one_iff {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    (∀ n : ℕ, shift n σ ≠ periodicSignal Nat.zero_lt_two ![0, 1]) ↔
      σ ≠ periodicSignal Nat.zero_lt_two ![0, 1] ∧
        σ ≠ periodicSignal Nat.zero_lt_two ![1, 0] := by
  refine ⟨fun hall ↦ ⟨by simpa using hall 0, fun h10 ↦ hall 1 ?_⟩, fun ⟨hne0, hne1⟩ n hn ↦ ?_⟩
  · rw [h10, shift_one_periodicSignal_two]
  · obtain ⟨r, hr, hσ⟩ := eq_shift_periodicSignal_of_isRecurrentPt hrec Nat.zero_lt_two hn
    interval_cases r
    · rw [shift_zero] at hσ
      exact hne0 hσ
    · rw [shift_one_periodicSignal_two] at hσ
      exact hne1 hσ

/-- The eight-element shift-invariant set of periodic binary switching signals generated by the
period-`2` word `(0, 1)` and the period-`3` words `(0, 1, 1)` and `(1, 0, 0)` together with all
cyclic shifts. -/
def spatialExceptionalPeriodicSignals : Set (ℕ → Fin 2) :=
  {periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0],
    periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 1], periodicSignal (Nat.zero_lt_succ 2) ![1, 1, 0],
    periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 1], periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 0],
    periodicSignal (Nat.zero_lt_succ 2) ![0, 0, 1], periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 0]}

/-- Definitional unfolding of `spatialExceptionalPeriodicSignals`. -/
theorem spatialExceptionalPeriodicSignals_def :
    spatialExceptionalPeriodicSignals =
      {periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0],
        periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 1],
        periodicSignal (Nat.zero_lt_succ 2) ![1, 1, 0],
        periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 1],
        periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 0],
        periodicSignal (Nat.zero_lt_succ 2) ![0, 0, 1],
        periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 0]} := by rfl

@[simp, grind =]
theorem mem_spatialExceptionalPeriodicSignals_iff {σ : ℕ → Fin 2} :
    σ ∈ spatialExceptionalPeriodicSignals ↔
      σ = periodicSignal Nat.zero_lt_two ![0, 1] ∨
        σ = periodicSignal Nat.zero_lt_two ![1, 0] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 1] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![1, 1, 0] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 1] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 0] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![0, 0, 1] ∨
        σ = periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 0] := by
  simp only [spatialExceptionalPeriodicSignals_def, mem_insert_iff, mem_singleton_iff]

/-- `spatialExceptionalPeriodicSignals` is finite. -/
theorem finite_spatialExceptionalPeriodicSignals : spatialExceptionalPeriodicSignals.Finite := by
  rw [spatialExceptionalPeriodicSignals_def]
  exact (((((((finite_singleton _).insert _).insert _).insert _).insert _).insert _).insert
    _).insert _

/-- `spatialExceptionalPeriodicSignals` is countable. -/
theorem countable_spatialExceptionalPeriodicSignals :
    spatialExceptionalPeriodicSignals.Countable :=
  finite_spatialExceptionalPeriodicSignals.countable

/-- For a recurrent binary switching signal `σ : ℕ → Fin 2`, every forward shift `shift n σ` avoids
the three base periodic signals `![0, 1]`, `![0, 1, 1]`, and `![1, 0, 0]` if and only if
`σ ∉ spatialExceptionalPeriodicSignals`. -/
theorem forall_shift_notMem_spatialBasePeriodicSignals_iff {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    (∀ n : ℕ, shift n σ ∉
        ({periodicSignal Nat.zero_lt_two ![0, 1],
          periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 1],
          periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 0]} : Set (ℕ → Fin 2))) ↔
      σ ∉ spatialExceptionalPeriodicSignals := by
  constructor
  · intro hall hmem
    rcases mem_spatialExceptionalPeriodicSignals_iff.mp hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hall 0 (by simp)
    · refine hall 1 (by rw [shift_one_periodicSignal_two]; simp)
    · exact hall 0 (by simp)
    · refine hall 2 (by rw [shift_two_periodicSignal_three]; simp)
    · refine hall 1 (by rw [shift_one_periodicSignal_three]; simp)
    · exact hall 0 (by simp)
    · refine hall 2 (by rw [shift_two_periodicSignal_three]; simp)
    · refine hall 1 (by rw [shift_one_periodicSignal_three]; simp)
  · intro hnotMem n hn
    apply hnotMem
    rw [mem_spatialExceptionalPeriodicSignals_iff]
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with h01 | h011 | h100
    · obtain ⟨r, hr, hσ⟩ := eq_shift_periodicSignal_of_isRecurrentPt hrec (by omega : 0 < 2) h01
      interval_cases r
      · rw [shift_zero] at hσ; exact Or.inl hσ
      · rw [shift_one_periodicSignal_two] at hσ; exact Or.inr (Or.inl hσ)
    · obtain ⟨r, hr, hσ⟩ := eq_shift_periodicSignal_of_isRecurrentPt hrec (by omega : 0 < 3) h011
      interval_cases r
      · rw [shift_zero] at hσ; exact Or.inr (Or.inr (Or.inl hσ))
      · rw [shift_one_periodicSignal_three] at hσ; exact Or.inr (Or.inr (Or.inr (Or.inl hσ)))
      · rw [shift_two_periodicSignal_three] at hσ
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hσ))))
    · obtain ⟨r, hr, hσ⟩ := eq_shift_periodicSignal_of_isRecurrentPt hrec (by omega : 0 < 3) h100
      interval_cases r
      · rw [shift_zero] at hσ; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hσ)))))
      · rw [shift_one_periodicSignal_three] at hσ
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hσ))))))
      · rw [shift_two_periodicSignal_three] at hσ
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hσ))))))

end ExceptionalOrbits

/-! ### 3. Generic recurrent switched stability in dimensions $d = 2$ and $d = 3$ -/

section GenericRecurrentStability

private lemma continuous_shift_one_fin_two :
    Continuous (shift (1 : ℕ) : (ℕ → Fin 2) → (ℕ → Fin 2)) :=
  continuous_pi fun j ↦ continuous_apply (1 + j)

private lemma isRecurrentPt_shift_nat {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) (n : ℕ) :
    Dynamics.IsRecurrentPt (shift (1 : ℕ)) (shift n σ) := by
  induction n with
  | zero => simpa using hrec
  | succ n ih =>
    have h := ih.map continuous_shift_one_fin_two
    rwa [← shift_add] at h

private lemma switchedCentralSubmodule_le_lyapunovUnitSubmodule {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) (σ : ℕ → Fin 2) :
    switchedCentralSubmodule S P hL σ ≤
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 (σ 0)) := by
  intro x hx
  rw [mem_lyapunovUnitSubmodule_iff]
  simpa only [switchedProd_one] using (mem_switchedCentralSubmodule_iff hL).mp hx 1

private lemma map_switchedCentralSubmodule_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) (n : ℕ) :
    Submodule.map (S (σ n)).mulVecLin (switchedCentralSubmodule S P hL (shift n σ)) =
      switchedCentralSubmodule S P hL (shift (n + 1) σ) := by
  have h := map_switchedCentralSubmodule_eq_shift_one hL (isRecurrentPt_shift_nat hrec n)
  rwa [shift_apply, add_zero, ← shift_add] at h

private lemma finrank_switchedCentralSubmodule_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∀ n : ℕ, Module.finrank ℝ (switchedCentralSubmodule S P hL (shift n σ)) =
      Module.finrank ℝ (switchedCentralSubmodule S P hL σ)
  | 0 => by rw [shift_zero]
  | n + 1 => by
    rw [← map_switchedCentralSubmodule_shift hL hrec n]
    set U := switchedCentralSubmodule S P hL (shift n σ)
    let f := ((S (σ n)).mulVecLin).domRestrict U
    have hrange : LinearMap.range f = Submodule.map (S (σ n)).mulVecLin U := by ext; simp [f]
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨x, hx⟩ hfx
      have hSx : S (σ n) *ᵥ x = 0 := LinearMap.mem_ker.mp hfx
      have h1 := (mem_switchedCentralSubmodule_iff hL).mp hx 1
      rw [switchedProd_one, shift_apply, add_zero, hSx, lyapunovVecNorm_zero] at h1
      exact Subtype.ext ((lyapunovVecNorm_eq_zero_iff_of_posDef
        (isCommonWeakLyapunov_iff.mp hL).1).mp h1.symm)
    rw [← hrange, LinearMap.finrank_range_of_inj hinj,
      finrank_switchedCentralSubmodule_shift hL hrec n]

private lemma isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hbot : switchedCentralSubmodule S P hL σ = ⊥) :
    IsSwitchedStableAt S σ := by
  have hcompl := isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec
  have htop : switchedStableSubmodule S σ = ⊤ := by
    simpa [hbot] using hcompl.sup_eq_top
  rw [isSwitchedStableAt_iff_forall_mulVec]
  intro x₀
  rw [← mem_switchedStableSubmodule_iff, htop]
  exact Submodule.mem_top

private lemma fin_two_eq_or_eq_of_ne {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> tauto

private lemma mem_subspace_cube_of_finrank_le_two {ι : Type*} [Fintype ι]
    {K : Submodule ℝ (ι → ℝ)} (hdim : Module.finrank ℝ K ≤ 2) (A : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx0 : x ∈ K) (hx1 : A *ᵥ x ∈ K) (hx2 : A *ᵥ (A *ᵥ x) ∈ K) :
    A *ᵥ (A *ᵥ (A *ᵥ x)) ∈ K := by
  let v : Fin 3 → K := ![⟨x, hx0⟩, ⟨A *ᵥ x, hx1⟩, ⟨A *ᵥ (A *ᵥ x), hx2⟩]
  have hdep : ¬ LinearIndependent ℝ v := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := hdep
  have hval : g 0 • x + g 1 • (A *ᵥ x) + g 2 • (A *ᵥ (A *ᵥ x)) = 0 := by
    simpa [Fin.sum_univ_three, v, add_assoc] using congrArg Subtype.val hg_sum
  by_cases hg2 : g 2 ≠ 0
  · have hv2 : A *ᵥ (A *ᵥ x) = (-((g 2)⁻¹ * g 0)) • x + (-((g 2)⁻¹ * g 1)) • (A *ᵥ x) := by
      ext j
      have hj := congrFun hval j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
      refine mul_left_cancel₀ hg2 ?_
      calc g 2 * (A *ᵥ (A *ᵥ x)) j
          = -(1 * g 0 * x j + 1 * g 1 * (A *ᵥ x) j) := by linarith
        _ = -((g 2 * (g 2)⁻¹) * g 0 * x j + (g 2 * (g 2)⁻¹) * g 1 * (A *ᵥ x) j) := by
            rw [mul_inv_cancel₀ hg2]
        _ = g 2 * (-((g 2)⁻¹ * g 0) * x j + -((g 2)⁻¹ * g 1) * (A *ᵥ x) j) := by ring
    rw [hv2, mulVec_add, mulVec_smul, mulVec_smul]
    exact K.add_mem (K.smul_mem _ hx1) (K.smul_mem _ hx2)
  · push Not at hg2
    rw [hg2, zero_smul, add_zero] at hval
    by_cases hg1 : g 1 ≠ 0
    · have hv1 : A *ᵥ x = (-((g 1)⁻¹ * g 0)) • x := by
        ext j
        have hj := congrFun hval j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
        refine mul_left_cancel₀ hg1 ?_
        calc g 1 * (A *ᵥ x) j
            = -(1 * g 0 * x j) := by linarith
          _ = -((g 1 * (g 1)⁻¹) * g 0 * x j) := by rw [mul_inv_cancel₀ hg1]
          _ = g 1 * (-((g 1)⁻¹ * g 0) * x j) := by ring
      have hv3 : A *ᵥ (A *ᵥ (A *ᵥ x)) = (-((g 1)⁻¹ * g 0)) • (A *ᵥ (A *ᵥ x)) := by
        conv_lhs => rw [hv1, mulVec_smul, mulVec_smul]
      rw [hv3]
      exact K.smul_mem _ hx2
    · push Not at hg1
      rw [hg1, zero_smul, add_zero] at hval
      have hg0 : g 0 ≠ 0 := by
        fin_cases i₀ <;> simp_all
      have hx_zero : x = 0 := (smul_eq_zero.mp hval).resolve_left hg0
      simp [hx_zero]

private lemma switchedCentralSubmodule_shift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {τ : ℕ → Fin 2} {m : ℕ} {k : Fin 2} (hm : τ m = k) :
    switchedCentralSubmodule S P hL (shift m τ) ≤
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 k) := by
  have h := switchedCentralSubmodule_le_lyapunovUnitSubmodule hL (shift m τ)
  rwa [shift_apply, add_zero, hm] at h

private lemma switchedProd_three_apply {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : κ → Matrix ι ι ℝ) (σ : ℕ → κ) :
    switchedProd S σ 3 = S (σ 2) * (S (σ 1) * S (σ 0)) := by
  rw [switchedProd_succ, switchedProd_succ, switchedProd_one]

private lemma switchedCentralSubmodule_eq_bot_of_triple_word {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) {a b : Fin 2}
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 a) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 b) = ⊥)
    (hb_dim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 b)) ≤ 2)
    {τ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) τ) {p : ℕ}
    (h0 : τ p = b) (h1 : τ (p + 1) = b) (h2 : τ (p + 2) = b) (h3 : τ (p + 3) = a) :
    switchedCentralSubmodule S P hL τ = ⊥ := by
  have hp_bot : switchedCentralSubmodule S P hL (shift p τ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : S b *ᵥ x ∈ switchedCentralSubmodule S P hL (shift (p + 1) τ) := by
      rw [← map_switchedCentralSubmodule_shift hL hrec p, h0]; exact Submodule.mem_map_of_mem hx
    have hx2 : S b *ᵥ (S b *ᵥ x) ∈ switchedCentralSubmodule S P hL (shift (p + 2) τ) := by
      rw [← map_switchedCentralSubmodule_shift hL hrec (p + 1), h1]
      exact Submodule.mem_map_of_mem hx1
    have hx3 : S b *ᵥ (S b *ᵥ (S b *ᵥ x)) ∈ switchedCentralSubmodule S P hL (shift (p + 3) τ) := by
      rw [← map_switchedCentralSubmodule_shift hL hrec (p + 2), h2]
      exact Submodule.mem_map_of_mem hx2
    have hKb3 := mem_subspace_cube_of_finrank_le_two hb_dim (S b)
      (switchedCentralSubmodule_shift_le hL h0 hx)
      (switchedCentralSubmodule_shift_le hL h1 hx1)
      (switchedCentralSubmodule_shift_le hL h2 hx2)
    have hx3_bot : S b *ᵥ (S b *ᵥ (S b *ᵥ x)) ∈ (⊥ : Submodule ℝ (ι → ℝ)) :=
      hK ▸ ⟨switchedCentralSubmodule_shift_le hL h3 hx3, hKb3⟩
    have hx3_zero : S b *ᵥ (S b *ᵥ (S b *ᵥ x)) = 0 := (Submodule.mem_bot ℝ).mp hx3_bot
    have hprod3 : switchedProd S (shift p τ) 3 *ᵥ x = S b *ᵥ (S b *ᵥ (S b *ᵥ x)) := by
      rw [switchedProd_three_apply]
      simp only [shift_apply, add_zero, h0, h1, h2, ← mulVec_mulVec]
    have hnorm := (mem_switchedCentralSubmodule_iff hL).mp hx 3
    rw [hprod3, hx3_zero, lyapunovVecNorm_zero] at hnorm
    exact (lyapunovVecNorm_eq_zero_iff_of_posDef
      (isCommonWeakLyapunov_iff.mp hL).1).mp hnorm.symm
  have hrank0 : Module.finrank ℝ (switchedCentralSubmodule S P hL τ) = 0 := by
    rw [← finrank_switchedCentralSubmodule_shift hL hrec p, hp_bot, finrank_bot]
  exact Submodule.finrank_eq_zero.mp hrank0

private lemma exists_shift_eq_periodicSignal_of_not_isSwitchedStableAt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) {a b : Fin 2} (hab : a ≠ b)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 a) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 b) = ⊥)
    (ha_dim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 a)) = 1)
    (hb_dim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 b)) ≤ 2)
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ)
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) (hnot : ¬ IsSwitchedStableAt S σ) :
    ∃ n₀ : ℕ, shift n₀ σ = periodicSignal (by omega : 0 < 2) ![a, b] ∨
      (shift n₀ σ = periodicSignal (by omega : 0 < 3) ![a, b, b] ∧
        ¬ Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 b)) = 1) := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  obtain ⟨n₀, hn₀_a⟩ := (isGenericSignal_iff.mp hσ a).nonempty
  set τ : ℕ → Fin 2 := shift n₀ σ
  have hτ_gen : IsGenericSignal τ := isGenericSignal_shift_iff.mpr hσ
  have hτ_rec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) τ := isRecurrentPt_shift_nat hrec n₀
  have hτ_not : ¬ IsSwitchedStableAt S τ := fun hstab ↦ hnot hstab.of_shift
  have hτ0 : τ 0 = a := by simpa [τ] using hn₀_a
  set Ka := hP.lyapunovUnitSubmodule (hPS a)
  set Kb := hP.lyapunovUnitSubmodule (hPS b)
  have hKa_ne_bot : Ka ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at ha_dim; omega
  have hEc_ne_bot : switchedCentralSubmodule S P hL τ ≠ ⊥ :=
    fun hbot ↦ hτ_not (isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot hL hτ_rec hbot)
  have hEc0_le : switchedCentralSubmodule S P hL τ ≤ Ka := by
    simpa [shift_zero] using switchedCentralSubmodule_shift_le hL hτ0
  have hEc_rank1 : Module.finrank ℝ (switchedCentralSubmodule S P hL τ) = 1 :=
    le_antisymm ((Submodule.finrank_mono hEc0_le).trans_eq ha_dim)
      (Submodule.one_le_finrank_iff.mpr hEc_ne_bot)
  have hEc_eq_Ka : ∀ m : ℕ, τ m = a → switchedCentralSubmodule S P hL (shift m τ) = Ka :=
    fun m hm ↦ Submodule.eq_of_le_of_finrank_eq (switchedCentralSubmodule_shift_le hL hm)
      (by rw [finrank_switchedCentralSubmodule_shift hL hτ_rec m, hEc_rank1, ha_dim])
  have hSaKa_le_Kb : Submodule.map (S a).mulVecLin Ka ≤ Kb := by
    obtain ⟨m, hm_a, hm_b⟩ := (hτ_gen.infinite_transitions_fin_two hab).nonempty
    rw [← hEc_eq_Ka m hm_a, ← hm_a, map_switchedCentralSubmodule_shift hL hτ_rec m]
    exact switchedCentralSubmodule_shift_le hL hm_b
  have hno_aa : ∀ m : ℕ, ¬ (τ m = a ∧ τ (m + 1) = a) := by
    rintro m ⟨hm0, hm1⟩
    have hKa_eq : Submodule.map (S a).mulVecLin Ka = Ka := by
      conv_lhs => rw [← hEc_eq_Ka m hm0, ← hm0]
      rw [map_switchedCentralSubmodule_shift hL hτ_rec m, hEc_eq_Ka (m + 1) hm1]
    exact hKa_ne_bot (le_bot_iff.mp (hK ▸ le_inf le_rfl (hKa_eq ▸ hSaKa_le_Kb)))
  have hno_bbb : ∀ m : ℕ, ¬ (τ m = b ∧ τ (m + 1) = b ∧ τ (m + 2) = b) := by
    rintro m ⟨hb0, hb1, hb2⟩
    obtain ⟨t, ht_a, ht_gt⟩ := (isGenericSignal_iff.mp hτ_gen a).exists_gt (m + 2)
    have hex : ∃ d : ℕ, τ (m + 3 + d) = a :=
      ⟨t - (m + 3), by rwa [Nat.add_sub_of_le (by omega)]⟩
    let d₀ : ℕ := Nat.find hex
    have hd₀_a : τ (m + d₀ + 3) = a := by
      simpa only [show m + d₀ + 3 = m + 3 + d₀ by omega] using Nat.find_spec hex
    have hprev_b : ∀ j < 3, τ (m + d₀ + j) = b := fun j hj ↦ by
      by_cases hlt : d₀ + j < 3
      · interval_cases hsum : d₀ + j
        · simpa only [show m + d₀ + j = m by omega] using hb0
        · simpa only [show m + d₀ + j = m + 1 by omega] using hb1
        · simpa only [show m + d₀ + j = m + 2 by omega] using hb2
      · have hd' : d₀ + j - 3 < d₀ := by omega
        have hne_a : τ (m + 3 + (d₀ + j - 3)) ≠ a := Nat.find_min hex hd'
        rw [show m + 3 + (d₀ + j - 3) = m + d₀ + j by omega] at hne_a
        exact (fin_two_eq_or_eq_of_ne hab _).resolve_left hne_a
    exact hEc_ne_bot (switchedCentralSubmodule_eq_bot_of_triple_word hL hK hb_dim hτ_rec
      (by simpa using hprev_b 0 (by omega)) (hprev_b 1 (by omega)) (hprev_b 2 (by omega)) hd₀_a)
  have hno_aba_and_abb :
      ¬ ((∃ m₁ : ℕ, τ m₁ = a ∧ τ (m₁ + 1) = b ∧ τ (m₁ + 2) = a) ∧
        (∃ m₂ : ℕ, τ m₂ = a ∧ τ (m₂ + 1) = b ∧ τ (m₂ + 2) = b)) := by
    rintro ⟨⟨m₁, ha1, hb1, ha2⟩, ⟨m₂, ha3, hb3, hb4⟩⟩
    have heq1 : Submodule.map (S b).mulVecLin (Submodule.map (S a).mulVecLin Ka) = Ka := by
      conv_lhs => rw [← hEc_eq_Ka m₁ ha1, ← ha1]
      rw [map_switchedCentralSubmodule_shift hL hτ_rec m₁, ← hb1,
        map_switchedCentralSubmodule_shift hL hτ_rec (m₁ + 1), hEc_eq_Ka (m₁ + 2) ha2]
    have hle2 : Submodule.map (S b).mulVecLin (Submodule.map (S a).mulVecLin Ka) ≤ Kb := by
      conv_lhs => rw [← hEc_eq_Ka m₂ ha3, ← ha3]
      rw [map_switchedCentralSubmodule_shift hL hτ_rec m₂, ← hb3,
        map_switchedCentralSubmodule_shift hL hτ_rec (m₂ + 1)]
      exact switchedCentralSubmodule_shift_le hL hb4
    exact hKa_ne_bot (le_bot_iff.mp (hK ▸ le_inf le_rfl (heq1 ▸ hle2)))
  have hτ1 : τ 1 = b :=
    (fin_two_eq_or_eq_of_ne hab (τ 1)).resolve_left fun h1a ↦ hno_aa 0 ⟨hτ0, h1a⟩
  refine ⟨n₀, ?_⟩
  rcases fin_two_eq_or_eq_of_ne hab (τ 2) with hτ2a | hτ2b
  · left
    have hno_abb : ∀ m : ℕ, ¬ (τ m = a ∧ τ (m + 1) = b ∧ τ (m + 2) = b) := fun m hm ↦
      hno_aba_and_abb ⟨⟨0, hτ0, hτ1, hτ2a⟩, ⟨m, hm⟩⟩
    have hpair : ∀ k : ℕ, τ (2 * k) = a ∧ τ (2 * k + 1) = b := fun k ↦ by
      induction k with
      | zero => exact ⟨hτ0, hτ1⟩
      | succ k ih =>
        have hk2_a : τ (2 * k + 2) = a :=
          (fin_two_eq_or_eq_of_ne hab _).resolve_right fun h2b ↦ hno_abb (2 * k) ⟨ih.1, ih.2, h2b⟩
        have hk3_b : τ (2 * k + 3) = b :=
          (fin_two_eq_or_eq_of_ne hab _).resolve_left fun h3a ↦
            hno_aa (2 * k + 2) ⟨hk2_a, by simpa only [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
              using h3a⟩
        exact ⟨by simpa only [show 2 * (k + 1) = 2 * k + 2 by omega] using hk2_a,
          by simpa only [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using hk3_b⟩
    change τ = periodicSignal (by omega : 0 < 2) ![a, b]
    funext n; rw [periodicSignal_apply]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · rw [show n = 2 * (n / 2) by omega, (hpair (n / 2)).1]; simp
    · rw [show n = 2 * (n / 2) + 1 by omega, (hpair (n / 2)).2]; simp
  · right
    have hno_aba : ∀ m : ℕ, ¬ (τ m = a ∧ τ (m + 1) = b ∧ τ (m + 2) = a) := fun m hm ↦
      hno_aba_and_abb ⟨⟨m, hm⟩, ⟨0, hτ0, hτ1, hτ2b⟩⟩
    have htriple : ∀ k : ℕ, τ (3 * k) = a ∧ τ (3 * k + 1) = b ∧ τ (3 * k + 2) = b := fun k ↦ by
      induction k with
      | zero => exact ⟨hτ0, hτ1, hτ2b⟩
      | succ k ih =>
        have hk3_a : τ (3 * k + 3) = a :=
          (fin_two_eq_or_eq_of_ne hab _).resolve_right fun h3b ↦
            hno_bbb (3 * k + 1) ⟨ih.2.1,
              by simpa only [show 3 * k + 1 + 1 = 3 * k + 2 by omega] using ih.2.2,
              by simpa only [show 3 * k + 1 + 2 = 3 * k + 3 by omega] using h3b⟩
        have hk4_b : τ (3 * k + 4) = b :=
          (fin_two_eq_or_eq_of_ne hab _).resolve_left fun h4a ↦
            hno_aa (3 * k + 3) ⟨hk3_a,
              by simpa only [show 3 * k + 3 + 1 = 3 * k + 4 by omega] using h4a⟩
        have hk5_b : τ (3 * k + 5) = b :=
          (fin_two_eq_or_eq_of_ne hab _).resolve_left fun h5a ↦
            hno_aba (3 * k + 3) ⟨hk3_a,
              by simpa only [show 3 * k + 3 + 1 = 3 * k + 4 by omega] using hk4_b,
              by simpa only [show 3 * k + 3 + 2 = 3 * k + 5 by omega] using h5a⟩
        exact ⟨by simpa only [show 3 * (k + 1) = 3 * k + 3 by omega] using hk3_a,
          by simpa only [show 3 * (k + 1) + 1 = 3 * k + 4 by omega] using hk4_b,
          by simpa only [show 3 * (k + 1) + 2 = 3 * k + 5 by omega] using hk5_b⟩
    have hτ_eq : τ = periodicSignal (by omega : 0 < 3) ![a, b, b] := by
      funext n; rw [periodicSignal_apply]
      rcases mod_three_cases n with hmod | hmod | hmod
      · rw [show n = 3 * (n / 3) by omega, (htriple (n / 3)).1]; simp
      · rw [show n = 3 * (n / 3) + 1 by omega, (htriple (n / 3)).2.1]; simp
      · rw [show n = 3 * (n / 3) + 2 by omega, (htriple (n / 3)).2.2]; simp
    refine ⟨hτ_eq, fun hb_dim1 ↦ ?_⟩
    have hEc1_eq_Kb : ∀ m : ℕ, τ m = b → switchedCentralSubmodule S P hL (shift m τ) = Kb :=
      fun m hm ↦ Submodule.eq_of_le_of_finrank_eq (switchedCentralSubmodule_shift_le hL hm)
        (by rw [finrank_switchedCentralSubmodule_shift hL hτ_rec m, hEc_rank1, hb_dim1])
    have hSbKb_eq_Kb : Submodule.map (S b).mulVecLin Kb = Kb := by
      conv_lhs => rw [← hEc1_eq_Kb 1 hτ1, ← hτ1]
      rw [map_switchedCentralSubmodule_shift hL hτ_rec 1, hEc1_eq_Kb 2 hτ2b]
    have hSbKb_le_Ka : Submodule.map (S b).mulVecLin Kb ≤ Ka := by
      conv_lhs => rw [← hEc1_eq_Kb 2 hτ2b, ← hτ2b]
      rw [map_switchedCentralSubmodule_shift hL hτ_rec 2]
      exact switchedCentralSubmodule_shift_le hL (htriple 1).1
    have hKb_ne_bot : Kb ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hb_dim1; omega
    exact hKb_ne_bot (le_bot_iff.mp (hK ▸ le_inf (hSbKb_eq_Kb ▸ hSbKb_le_Ka) le_rfl))

private lemma lyapunovOpNorm_eq_one_and_finrank_pos_of_not_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hnot_lt : ¬ (lyapunovOpNorm P (S 0) < 1 ∨ lyapunovOpNorm P (S 1) < 1)) :
    (∀ k : Fin 2, lyapunovOpNorm P (S k) = 1) ∧
      ∀ k : Fin 2, 1 ≤ Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 k)) := by
  push Not at hnot_lt
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  have hnorm : ∀ k : Fin 2, lyapunovOpNorm P (S k) = 1 := fun k ↦ match k with
    | 0 => le_antisymm ((posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hPS 0)) hnot_lt.1
    | 1 => le_antisymm ((posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hPS 1)) hnot_lt.2
  refine ⟨hnorm, fun k ↦ ?_⟩
  rw [hP.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule (hPS k) (hnorm k)]
  exact Submodule.one_le_finrank_iff.mpr (hP.lyapunovNormAttainingSubmodule_ne_bot (S k))

private lemma finrank_add_finrank_le_of_inf_eq_bot {d : ℕ}
    {K₀ K₁ : Submodule ℝ (Fin d → ℝ)} (hK : K₀ ⊓ K₁ = ⊥) :
    Module.finrank ℝ K₀ + Module.finrank ℝ K₁ ≤ d := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K₀ K₁
  rw [hK, finrank_bot, add_zero] at hgrass
  have hsup : Module.finrank ℝ (K₀ ⊔ K₁ : Submodule ℝ (Fin d → ℝ)) ≤ d :=
    (Submodule.finrank_le _).trans_eq (by simp)
  omega

/-- Sharp planar ($d = 2$) generic recurrent switched stability: for any pair
`S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with a common weak quadratic Lyapunov matrix `P` and
disjoint isometric subspaces `K_P(S 0) ⊓ K_P(S 1) = ⊥`, every generic recurrent switching signal
`σ : ℕ → Fin 2` distinct from both alternating period-`2` signals `![0, 1]` and `![1, 0]` is
switched-stable for `S`. -/
theorem isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ)
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hne₀ : σ ≠ periodicSignal Nat.zero_lt_two ![0, 1])
    (hne₁ : σ ≠ periodicSignal Nat.zero_lt_two ![1, 0]) :
    IsSwitchedStableAt S σ := by
  by_cases hlt : lyapunovOpNorm P (S 0) < 1 ∨ lyapunovOpNorm P (S 1) < 1
  · exact isSwitchedStableAt_of_lyapunovOpNorm_lt_one hL hlt hσ
  · obtain ⟨_, hpos⟩ := lyapunovOpNorm_eq_one_and_finrank_pos_of_not_lt hL hlt
    let K0 := (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
      ((isCommonWeakLyapunov_iff.mp hL).2 0)
    let K1 := (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
      ((isCommonWeakLyapunov_iff.mp hL).2 1)
    have hsum : Module.finrank ℝ K0 + Module.finrank ℝ K1 ≤ 2 :=
      finrank_add_finrank_le_of_inf_eq_bot hK
    have h0_pos : 1 ≤ Module.finrank ℝ K0 := hpos 0
    have h1_pos : 1 ≤ Module.finrank ℝ K1 := hpos 1
    have hdim0 : Module.finrank ℝ K0 = 1 := by omega
    have hdim1 : Module.finrank ℝ K1 = 1 := by omega
    by_contra hnot
    obtain ⟨n₀, hper | ⟨_, hne1⟩⟩ := exists_shift_eq_periodicSignal_of_not_isSwitchedStableAt hL
      (by omega : (0 : Fin 2) ≠ 1) hK hdim0 (le_of_eq hdim1 |>.trans (by omega)) hσ hrec hnot
    · exact ((forall_shift_ne_periodicSignal_zero_one_iff hrec).mpr ⟨hne₀, hne₁⟩) n₀ hper
    · exact hne1 hdim1

/-- Sharp spatial ($d = 3$) generic recurrent switched stability: for any pair
`S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` with a common weak quadratic Lyapunov matrix `P` and
disjoint isometric subspaces `K_P(S 0) ⊓ K_P(S 1) = ⊥`, every generic recurrent switching signal
`σ : ℕ → Fin 2` outside the eight-element set `spatialExceptionalPeriodicSignals` is
switched-stable for `S`. -/
theorem isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ)
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hnotMem : σ ∉ spatialExceptionalPeriodicSignals) :
    IsSwitchedStableAt S σ := by
  by_cases hlt : lyapunovOpNorm P (S 0) < 1 ∨ lyapunovOpNorm P (S 1) < 1
  · exact isSwitchedStableAt_of_lyapunovOpNorm_lt_one hL hlt hσ
  · obtain ⟨_, hpos⟩ := lyapunovOpNorm_eq_one_and_finrank_pos_of_not_lt hL hlt
    let K0 := (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
      ((isCommonWeakLyapunov_iff.mp hL).2 0)
    let K1 := (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
      ((isCommonWeakLyapunov_iff.mp hL).2 1)
    have hsum : Module.finrank ℝ K0 + Module.finrank ℝ K1 ≤ 3 :=
      finrank_add_finrank_le_of_inf_eq_bot hK
    have h0_pos : 1 ≤ Module.finrank ℝ K0 := hpos 0
    have h1_pos : 1 ≤ Module.finrank ℝ K1 := hpos 1
    have hall_shift := (forall_shift_notMem_spatialBasePeriodicSignals_iff hrec).mpr hnotMem
    by_contra hnot
    by_cases hdim0 : Module.finrank ℝ K0 = 1
    · have hdim1_le : Module.finrank ℝ K1 ≤ 2 := by omega
      obtain ⟨n₀, hper2 | ⟨hper3, _⟩⟩ := exists_shift_eq_periodicSignal_of_not_isSwitchedStableAt hL
        (by omega : (0 : Fin 2) ≠ 1) hK hdim0 hdim1_le hσ hrec hnot
      · exact hall_shift n₀ (by simp [hper2])
      · exact hall_shift n₀ (by simp [hper3])
    · have hdim1 : Module.finrank ℝ K1 = 1 := by omega
      have hdim0_le : Module.finrank ℝ K0 ≤ 2 := by omega
      have hK_swap : K1 ⊓ K0 = ⊥ := inf_comm K0 K1 ▸ hK
      obtain ⟨n₀, hper2 | ⟨hper3, _⟩⟩ := exists_shift_eq_periodicSignal_of_not_isSwitchedStableAt hL
        (by omega : (1 : Fin 2) ≠ 0) hK_swap hdim1 hdim0_le hσ hrec hnot
      · refine hall_shift (n₀ + 1) ?_
        rw [shift_add n₀ 1 σ, hper2, shift_one_periodicSignal_two]; simp
      · exact hall_shift n₀ (by simp [hper3])

end GenericRecurrentStability

/-! ### 4. Cyclic-shift sharpness counterexamples in dimensions $d = 2$ and $d = 3$ -/

section Counterexamples

private lemma lyapunovOpNorm_one_eq_one_of_not_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hpsd : (1 - Aᵀ * 1 * A).PosSemidef)
    (hnot : ¬ (1 - Aᵀ * 1 * A).PosDef) : lyapunovOpNorm 1 A = 1 :=
  le_antisymm ((posSemidef_sub_conj_iff_lyapunovOpNorm_le_one PosDef.one).mp hpsd)
    (not_lt.mp fun hlt ↦ hnot ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mpr hlt))

private lemma not_isSwitchedStableAt_of_mul_period_fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {σ : ℕ → Fin 2} {p : ℕ} (hp : 0 < p) {v : ι → ℝ} {i : ι}
    (hvi : v i = 1) (hfix : ∀ q : ℕ, switchedProd S σ (p * q) *ᵥ v = v) :
    ¬ IsSwitchedStableAt S σ := fun hstab ↦ by
  have hsub : StrictMono fun q : ℕ ↦ p * q := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h hp
  have ht0 := (tendsto_pi_nhds.mp (isSwitchedStableAt_iff_forall_mulVec.mp hstab v) i).comp
    hsub.tendsto_atTop
  have ht1 : Tendsto (fun q : ℕ ↦ (switchedProd S σ (p * q) *ᵥ v) i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun q ↦ by rw [hfix q, hvi]
  exact zero_ne_one (tendsto_nhds_unique ht0 ht1)

/-- Explicit planar ($d = 2$) golden-ratio counterexample showing that excluding only
`periodicSignal (0 < 2) ![0, 1]` without its cyclic shift `periodicSignal (0 < 2) ![1, 0]` is
insufficient for generic recurrent stability: with `α = (√5 - 1) / 2`,
`S 0 = α • ![![1, 0], ![1, 1]]`, `S 1 = α • ![![1, 1], ![0, 1]]`, `P = 1`, and
`σ = periodicSignal (0 < 2) ![1, 0]`, all weak-Lyapunov, unit-norm, disjoint-attainment,
genericity, and recurrence hypotheses hold, `σ ≠ periodicSignal (0 < 2) ![0, 1]`, yet
`¬ IsSwitchedStableAt S σ`. -/
theorem thmIV_4_planar_shift_counterexample :
    let α : ℝ := (Real.sqrt 5 - 1) / 2
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![α • Matrix.of ![![1, 0], ![1, 1]], α • Matrix.of ![![1, 1], ![0, 1]]]
    let σ : ℕ → Fin 2 := periodicSignal Nat.zero_lt_two ![1, 0]
    S 0 ≠ S 1 ∧
      IsCommonWeakLyapunov S 1 ∧
      lyapunovOpNorm 1 (S 0) = 1 ∧
      lyapunovOpNorm 1 (S 1) = 1 ∧
      (∃ hL : IsCommonWeakLyapunov S 1,
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
          (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) ∧
      IsGenericSignal σ ∧
      Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ ∧
      σ ≠ periodicSignal Nat.zero_lt_two ![0, 1] ∧
      ¬ IsSwitchedStableAt S σ := by
  dsimp only
  set α : ℝ := (Real.sqrt 5 - 1) / 2
  set S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![α • Matrix.of ![![1, 0], ![1, 1]], α • Matrix.of ![![1, 1], ![0, 1]]]
  set σ : ℕ → Fin 2 := periodicSignal Nat.zero_lt_two ![1, 0]
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by nlinarith [hsqrt5_sq, Real.sqrt_nonneg 5]
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_quad : α ^ 2 + α = 1 := by dsimp [α]; nlinarith [hsqrt5_sq]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hS0_eq : S 0 = α • L := rfl
  have hS1_eq : S 1 = α • U := rfl
  have hLL : Lᵀ * L = Matrix.of ![![2, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hUU : Uᵀ * U = Matrix.of ![![1, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hLU : L * U = Matrix.of ![![1, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hM0 : 1 - (S 0)ᵀ * 1 * S 0 = 1 - (α ^ 2) • Matrix.of ![![2, 1], ![1, 1]] := by
    rw [mul_one, hS0_eq, transpose_smul, smul_mul_smul_comm, ← sq, hLL]
  have hM1 : 1 - (S 1)ᵀ * 1 * S 1 = 1 - (α ^ 2) • Matrix.of ![![1, 1], ![1, 2]] := by
    rw [mul_one, hS1_eq, transpose_smul, smul_mul_smul_comm, ← sq, hUU]
  have hquad0 : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ ((1 - (S 0)ᵀ * 1 * S 0) *ᵥ x) = α * (α * x 0 - x 1) ^ 2 := fun x ↦ by
    rw [hM0, sub_mulVec, one_mulVec, smul_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-(1 + α) * x 0 ^ 2 - x 1 ^ 2) * hα_quad
  have hquad1 : ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ ((1 - (S 1)ᵀ * 1 * S 1) *ᵥ x) = α * (x 0 - α * x 1) ^ 2 := fun x ↦ by
    rw [hM1, sub_mulVec, one_mulVec, smul_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-x 0 ^ 2 - (1 + α) * x 1 ^ 2) * hα_quad
  have hherm : ∀ k : Fin 2, (1 - (S k)ᵀ * 1 * S k).IsHermitian := fun k ↦ by
    rw [mul_one, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_one.sub (isHermitian_conjTranspose_mul_self (S k))
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with
      | 0 => PosSemidef.of_dotProduct_mulVec_nonneg (hherm 0) fun x ↦ by
          rw [star_trivial, hquad0 x]; positivity
      | 1 => PosSemidef.of_dotProduct_mulVec_nonneg (hherm 1) fun x ↦ by
          rw [star_trivial, hquad1 x]; positivity⟩
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  have hnorm0 : lyapunovOpNorm 1 (S 0) = 1 :=
    lyapunovOpNorm_one_eq_one_of_not_posDef (hPS 0) fun hpd ↦ by
      have hpos := hpd.dotProduct_mulVec_pos (x := ![1, α])
        (fun hz ↦ zero_ne_one (congrFun hz 0).symm)
      rw [star_trivial, hquad0] at hpos; simp at hpos
  have hnorm1 : lyapunovOpNorm 1 (S 1) = 1 :=
    lyapunovOpNorm_one_eq_one_of_not_posDef (hPS 1) fun hpd ↦ by
      have hpos := hpd.dotProduct_mulVec_pos (x := ![α, 1])
        (fun hz ↦ zero_ne_one (congrFun hz 1).symm)
      rw [star_trivial, hquad1] at hpos; simp at hpos
  have hK_bot : hP.lyapunovUnitSubmodule (hPS 0) ⊓ hP.lyapunovUnitSubmodule (hPS 1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx; rw [Submodule.mem_inf] at hx; rcases hx with ⟨hx0, hx1⟩
    rw [PosDef.lyapunovUnitSubmodule_eq_ker, LinearMap.mem_ker, mulVecLin_apply,
      ← (hPS 0).dotProduct_mulVec_zero_iff, star_trivial, hquad0 x] at hx0
    rw [PosDef.lyapunovUnitSubmodule_eq_ker, LinearMap.mem_ker, mulVecLin_apply,
      ← (hPS 1).dotProduct_mulVec_zero_iff, star_trivial, hquad1 x] at hx1
    have heq0 : x 1 = α * x 0 :=
      by linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hx0).resolve_left hα_pos.ne')]
    have heq1 : x 0 = α * x 1 :=
      by linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hx1).resolve_left hα_pos.ne')]
    have hx0_zero : x 0 = 0 := by nlinarith [hα_pos, hα_quad, heq0, heq1]
    have hx1_zero : x 1 = 0 := by rw [heq0, hx0_zero, mul_zero]
    ext i; fin_cases i <;> assumption
  have hS_ne : S 0 ≠ S 1 := fun heq ↦ by
    have h01 : α * 0 = α * 1 := by simpa [S] using congrFun (congrFun heq 0) 1
    linarith
  have hgen : IsGenericSignal σ := by
    rw [isGenericSignal_periodicSignal_iff]
    intro y; fin_cases y <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  have hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ :=
    isRecurrentPt_shift_one_periodicSignal (by omega : 0 < 2) ![1, 0]
  have hσ_ne : σ ≠ periodicSignal (by omega : 0 < 2) ![0, 1] := fun heq ↦ by
    have h0 := congrFun heq 0; simp [σ] at h0
  have hnot_stab : ¬ IsSwitchedStableAt S σ := by
    let v : Fin 2 → ℝ := ![α, 1]
    have hS01 : S 0 * S 1 = (α ^ 2) • Matrix.of ![![1, 1], ![1, 2]] := by
      rw [hS0_eq, hS1_eq, smul_mul_smul_comm, ← sq, hLU]
    refine not_isSwitchedStableAt_of_mul_period_fix (by omega : 0 < 2) (v := v) (i := 1) rfl
      fun q ↦ ?_
    induction q with
    | zero => simp
    | succ q ih =>
      have hσ0 : σ (2 * q) = 1 := by simp [σ]
      have hσ1 : σ (2 * q + 1) = 0 := by simp [σ, Nat.add_mod]
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, switchedProd_succ, switchedProd_succ,
        ← mulVec_mulVec, ← mulVec_mulVec, ih, hσ0, hσ1, mulVec_mulVec, hS01, smul_mulVec]
      ext i; match i with
      | 0 =>
        simp only [v, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination α * hα_quad
      | 1 =>
        simp only [v, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (α + 1) * hα_quad
  exact ⟨hS_ne, hL, hnorm0, hnorm1, ⟨hL, hK_bot⟩, hgen, hrec, hσ_ne, hnot_stab⟩

private lemma perronRoot_eq_zero_of_nonneg_pow_eq_zero {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {M : Matrix (Fin d) (Fin d) ℝ} (hnn : ∀ i j, 0 ≤ M i j) (hpow : M ^ k = 0) :
    perronRoot M = 0 := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (perronRoot_nonneg M)
  rw [zero_add]
  have hrow : ∀ i : Fin d, ∑ j : Fin d, (M ^ k) i j < ε ^ k := fun i ↦ by
    rw [hpow]; simp [pow_pos hε k]
  have hlt := perronRoot_lt_of_pow_rowSum_lt hnn hk hrow
  exact le_of_lt ((pow_lt_pow_iff_left₀ (perronRoot_nonneg M) hε.le hk.ne').mp hlt)

/-- Explicit spatial ($d = 3$) nilpotent counterexample showing that excluding only the four
periodic signals `![0, 1]`, `![1, 0]`, `![0, 1, 1]`, `![1, 0, 0]` without cyclic shifts of the
period-`3` words is insufficient for generic recurrent stability: for
`S 0 = ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]]`, `S 1 = ![![0, 0, 1], ![0, 0, 0], ![0, 1, 0]]`,
`P = 1`, and `σ = periodicSignal (0 < 3) ![1, 1, 0]`, both modes have `perronRoot = 0` and unit
norm, `K(S 0) ⊓ K(S 1) = ⊥`, and `σ` is generic, recurrent, and outside the four unshifted
periodic signals, yet `¬ IsSwitchedStableAt S σ`. -/
theorem thmIV_4_spatial_shift_counterexample :
    let S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]],
        Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 1, 0]]]
    let σ : ℕ → Fin 2 := periodicSignal (Nat.zero_lt_succ 2) ![1, 1, 0]
    S 0 ≠ S 1 ∧
      perronRoot (S 0) = 0 ∧
      perronRoot (S 1) = 0 ∧
      IsCommonWeakLyapunov S 1 ∧
      lyapunovOpNorm 1 (S 0) = 1 ∧
      lyapunovOpNorm 1 (S 1) = 1 ∧
      (∃ hL : IsCommonWeakLyapunov S 1,
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
          (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) ∧
      IsGenericSignal σ ∧
      Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ ∧
      σ ∉ ({periodicSignal Nat.zero_lt_two ![0, 1],
            periodicSignal Nat.zero_lt_two ![1, 0],
            periodicSignal (Nat.zero_lt_succ 2) ![0, 1, 1],
            periodicSignal (Nat.zero_lt_succ 2) ![1, 0, 0]} : Set (ℕ → Fin 2)) ∧
      ¬ IsSwitchedStableAt S σ := by
  dsimp only
  set S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]],
      Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 1, 0]]]
  set σ : ℕ → Fin 2 := periodicSignal (Nat.zero_lt_succ 2) ![1, 1, 0]
  have hS_ne : S 0 ≠ S 1 := fun heq ↦ by
    have h10 : (1 : ℝ) = 0 := by simpa [S] using congrFun (congrFun heq 1) 0
    norm_num at h10
  have hS0_sq : (S 0) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hS1_cube : (S 1) ^ 3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three]
  have hρ0 : perronRoot (S 0) = 0 :=
    perronRoot_eq_zero_of_nonneg_pow_eq_zero (by omega) (by omega)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S]) hS0_sq
  have hρ1 : perronRoot (S 1) = 0 :=
    perronRoot_eq_zero_of_nonneg_pow_eq_zero (by omega) (by omega)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [S]) hS1_cube
  have hsub0 : 1 - (S 0)ᵀ * 1 * S 0 = diagonal ![(0 : ℝ), 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hsub1 : 1 - (S 1)ᵀ * 1 * S 1 = diagonal ![(1 : ℝ), 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with
      | 0 => by rw [hsub0]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
      | 1 => by rw [hsub1]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  have hnorm0 : lyapunovOpNorm 1 (S 0) = 1 :=
    lyapunovOpNorm_one_eq_one_of_not_posDef (hPS 0) fun hpd ↦ by
      rw [hsub0, posDef_diagonal_iff] at hpd; have h0 := hpd 0; norm_num at h0
  have hnorm1 : lyapunovOpNorm 1 (S 1) = 1 :=
    lyapunovOpNorm_one_eq_one_of_not_posDef (hPS 1) fun hpd ↦ by
      rw [hsub1, posDef_diagonal_iff] at hpd; have h1 := hpd 1; norm_num at h1
  have hK_bot : hP.lyapunovUnitSubmodule (hPS 0) ⊓ hP.lyapunovUnitSubmodule (hPS 1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx; rw [Submodule.mem_inf] at hx; rcases hx with ⟨hx0, hx1⟩
    rw [PosDef.lyapunovUnitSubmodule_eq_ker, hsub0, LinearMap.mem_ker, mulVecLin_apply] at hx0
    rw [PosDef.lyapunovUnitSubmodule_eq_ker, hsub1, LinearMap.mem_ker, mulVecLin_apply] at hx1
    have hx_0 : x 0 = 0 := by simpa [mulVec_diagonal] using congrFun hx1 0
    have hx_1 : x 1 = 0 := by simpa [mulVec_diagonal] using congrFun hx0 1
    have hx_2 : x 2 = 0 := by simpa [mulVec_diagonal] using congrFun hx0 2
    ext i; fin_cases i <;> assumption
  have hgen : IsGenericSignal σ := by
    rw [isGenericSignal_periodicSignal_iff]
    intro y; fin_cases y <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]
  have hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ :=
    isRecurrentPt_shift_one_periodicSignal (by omega : 0 < 3) ![1, 1, 0]
  have hnotMem : σ ∉ ({periodicSignal (by omega : 0 < 2) ![0, 1],
      periodicSignal (by omega : 0 < 2) ![1, 0],
      periodicSignal (by omega : 0 < 3) ![0, 1, 1],
      periodicSignal (by omega : 0 < 3) ![1, 0, 0]} : Set (ℕ → Fin 2)) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [σ] at h0,
      fun h ↦ by have h1 := congrFun h 1; simp [σ] at h1,
      fun h ↦ by have h0 := congrFun h 0; simp [σ] at h0,
      fun h ↦ by have h1 := congrFun h 1; simp [σ] at h1⟩
  have hnot_stab : ¬ IsSwitchedStableAt S σ :=
    not_isSwitchedStableAt_of_mul_period_fix (by omega : 0 < 3) (v := ![0, 1, 0]) (i := 1) rfl
      fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          have hσ0 : σ (3 * q) = 1 := by simp [σ]
          have hσ1 : σ (3 * q + 1) = 1 := by simp [σ, Nat.add_mod]
          have hσ2 : σ (3 * q + 2) = 0 := by simp [σ, Nat.add_mod]
          rw [show 3 * (q + 1) = 3 * q + 2 + 1 by omega, switchedProd_succ,
            show 3 * q + 2 = 3 * q + 1 + 1 by omega, switchedProd_succ, switchedProd_succ,
            ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ih, hσ0, hσ1, hσ2]
          ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_three]
  exact ⟨hS_ne, hρ0, hρ1, hL, hnorm0, hnorm1, ⟨hL, hK_bot⟩, hgen, hrec, hnotMem, hnot_stab⟩

end Counterexamples

/-! ### 5. Almost sure stability under atomless ergodic shift measures and benchmark -/

section AlmostSureStability

private lemma ae_isRecurrentPt_shift_one {μ : MeasureTheory.Measure (ℕ → Fin 2)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving (shift (1 : ℕ)) μ μ) :
    ∀ᵐ σ ∂μ, Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ := by
  filter_upwards [hmp.conservative.ae_frequently_mem_of_mem_nhds] with σ hσ
  exact Dynamics.isRecurrentPt_iff_frequently.mpr hσ

private lemma ae_isGenericSignal_fin_two {μ : MeasureTheory.Measure (ℕ → Fin 2)}
    [MeasureTheory.NullSingletonClass μ]
    (hmp : MeasureTheory.MeasurePreserving (shift (1 : ℕ)) μ μ) :
    ∀ᵐ σ ∂μ, IsGenericSignal σ := by
  rw [MeasureTheory.ae_iff]
  have hsub : {σ : ℕ → Fin 2 | ¬ IsGenericSignal σ} ⊆
      ⋃ (M : ℕ) (c : Fin 2), (shift (1 : ℕ))^[M] ⁻¹' {fun _ : ℕ ↦ c} := by
    intro σ hnot
    rw [Set.mem_ofPred_eq, isGenericSignal_iff] at hnot
    push Not at hnot
    obtain ⟨k, hk_fin⟩ := hnot
    let M : ℕ := hk_fin.toFinset.sup id + 1
    let c : Fin 2 := 1 - k
    refine mem_iUnion.mpr ⟨M, mem_iUnion.mpr ⟨c, ?_⟩⟩
    rw [mem_preimage, mem_singleton_iff, shift_one_iterate]
    funext j
    rw [shift_apply]
    have hnot_mem : M + j ∉ {n : ℕ | σ n = k} := fun hmem ↦ by
      have hle : M + j ≤ hk_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hk_fin.mem_toFinset.mpr hmem)
      omega
    have hne : σ (M + j) ≠ k := hnot_mem
    generalize σ (M + j) = x at hne ⊢
    fin_cases k <;> fin_cases x <;> simp_all [c]
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun M ↦
    MeasureTheory.measure_iUnion_null fun c ↦ ?_)
  rw [(hmp.iterate M).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
  exact MeasureTheory.measure_singleton (fun _ : ℕ ↦ c)

/-- Almost sure switched stability in dimensions `d = 2` and `d = 3`: for any pair
`S : Fin 2 → Matrix (Fin d) (Fin d) ℝ` (`d = 2 ∨ d = 3`) admitting a common weak quadratic Lyapunov
matrix `P` with disjoint isometric subspaces `K_P(S 0) ⊓ K_P(S 1) = ⊥`, and any atomless
`shift 1`-ergodic Borel probability measure `μ` on `ℕ → Fin 2`, `μ`-almost every switching signal
`σ` satisfies `IsSwitchedStableAt S σ`. -/
theorem ae_isSwitchedStableAt_of_noAtoms_ergodic {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hd : d = 2 ∨ d = 3)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    {μ : MeasureTheory.Measure (ℕ → Fin 2)} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] (herg : Ergodic (shift (1 : ℕ)) μ) :
    ∀ᵐ σ ∂μ, IsSwitchedStableAt S σ := by
  have hae_rec := ae_isRecurrentPt_shift_one herg.toMeasurePreserving
  have hae_gen := ae_isGenericSignal_fin_two herg.toMeasurePreserving
  rcases hd with rfl | rfl
  · have hae_ne0 : ∀ᵐ σ ∂μ, σ ≠ periodicSignal (by omega : 0 < 2) ![0, 1] :=
      MeasureTheory.Measure.ae_ne μ _
    have hae_ne1 : ∀ᵐ σ ∂μ, σ ≠ periodicSignal (by omega : 0 < 2) ![1, 0] :=
      MeasureTheory.Measure.ae_ne μ _
    filter_upwards [hae_gen, hae_rec, hae_ne0, hae_ne1] with σ hgen hrec hne0 hne1
    exact isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt hL hK hgen hrec hne0 hne1
  · have hae_exc : ∀ᵐ σ ∂μ, σ ∉ spatialExceptionalPeriodicSignals :=
      countable_spatialExceptionalPeriodicSignals.ae_notMem μ
    filter_upwards [hae_gen, hae_rec, hae_exc] with σ hgen hrec hnotMem
    exact isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt hL hK hgen hrec hnotMem

/-- Almost sure Lyapunov operator-norm convergence to zero in dimensions `d = 2` and `d = 3`: for
any pair `S : Fin 2 → Matrix (Fin d) (Fin d) ℝ` (`d = 2 ∨ d = 3`) admitting a common weak quadratic
Lyapunov matrix `P` with `K_P(S 0) ⊓ K_P(S 1) = ⊥`, and any atomless `shift 1`-ergodic Borel
probability measure `μ` on `ℕ → Fin 2`, `lyapunovOpNorm P (switchedProd S σ n) → 0` as `n → ∞` for
`μ`-almost every `σ : ℕ → Fin 2`. -/
theorem ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hd : d = 2 ∨ d = 3)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    {μ : MeasureTheory.Measure (ℕ → Fin 2)} [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.NullSingletonClass μ] (herg : Ergodic (shift (1 : ℕ)) μ) :
    ∀ᵐ σ ∂μ, Tendsto (fun n ↦ lyapunovOpNorm P (switchedProd S σ n)) atTop (𝓝 0) := by
  filter_upwards [ae_isSwitchedStableAt_of_noAtoms_ergodic hL hd hK herg] with σ hσ
  exact (isSwitchedStableAt_iff_lyapunovOpNorm (isCommonWeakLyapunov_iff.mp hL).1).mp hσ

/-- Planar diagonal benchmark (`S 0 = (1 / 2) • 1`, `S 1 = 1`, `P = 1`) showing that the
almost-sure stability hypotheses do not imply absolute stability: `S` admits `1` as a common weak
quadratic Lyapunov matrix with `K(S 0) = ⊥`, `K(S 1) = ⊤`, and `K(S 0) ⊓ K(S 1) = ⊥`, yet
`¬ IsAbsolutelyStable S`. -/
theorem secI_4_not_isAbsolutelyStable_benchmark :
    let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(1 / 2 : ℝ) • 1, 1]
    S 0 ≠ S 1 ∧
      IsCommonWeakLyapunov S 1 ∧
      (∃ hL : IsCommonWeakLyapunov S 1,
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 0) = ⊥ ∧
          (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊤ ∧
          (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
              ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
            (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
              ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) ∧
      ¬ IsAbsolutelyStable S := by
  dsimp only
  set S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(1 / 2 : ℝ) • 1, 1]
  have hS_ne : S 0 ≠ S 1 := fun heq ↦ by
    have h00 : (1 / 2 : ℝ) = 1 := by simpa [S] using congrFun (congrFun heq 0) 0
    norm_num at h00
  have hsub0 : 1 - (S 0)ᵀ * 1 * S 0 = diagonal ![(3 / 4 : ℝ), 3 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hsub1 : 1 - (S 1)ᵀ * 1 * S 1 = 0 := by simp [S]
  have hpd0 : (1 - (S 0)ᵀ * 1 * S 0).PosDef := by
    rw [hsub0]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with
      | 0 => hpd0.posSemidef
      | 1 => by rw [hsub1]; exact PosSemidef.zero⟩
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  have hK0 : hP.lyapunovUnitSubmodule (hPS 0) = ⊥ :=
    (hP.lyapunovUnitSubmodule_eq_bot_iff (hPS 0)).mpr
      ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mp hpd0)
  have hK1 : hP.lyapunovUnitSubmodule (hPS 1) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [mem_lyapunovUnitSubmodule_iff]
    simp [S]
  have hK_bot : hP.lyapunovUnitSubmodule (hPS 0) ⊓ hP.lyapunovUnitSubmodule (hPS 1) = ⊥ := by
    rw [hK0, bot_inf_eq]
  have hnot_abs : ¬ IsAbsolutelyStable S := fun habs ↦ by
    have hstab := isSwitchedStableAt_iff.mp (isAbsolutelyStable_iff.mp habs fun _ : ℕ ↦ 1)
    have hprod_one : ∀ n : ℕ, switchedProd S (fun _ : ℕ ↦ 1) n = 1 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [switchedProd_succ, ih]; simp [S]
    have ht0 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hstab 0) 0
    have ht1 : Tendsto (fun n : ℕ ↦ switchedProd S (fun _ : ℕ ↦ 1) n 0 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun n ↦ by rw [hprod_one n]; rfl
    exact zero_ne_one (tendsto_nhds_unique ht0 ht1)
  exact ⟨hS_ne, hL, ⟨hL, hK0, hK1, hK_bot⟩, hnot_abs⟩

end AlmostSureStability

end Papers.arxiv_1108_0239
