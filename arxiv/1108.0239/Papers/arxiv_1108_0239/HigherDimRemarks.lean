module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiongping Dai, Yu Huang, and Mingqing Xiao,
"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems", arXiv:1108.0239 (v1), https://arxiv.org/abs/1108.0239. Original paper copyright (c)
2011 the authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1108_0239.AlmostSureStability

import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.BergerWang
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_1108_0239.RecurrentAndPlanarSplitting

/-!
# Higher-Dimensional Generic Recurrent Stability and Finite Periodic Tests

Formalization of the three concluding remarks in Section 4.1 (`lines 1053--1075`) of Xiongping
Dai, Yu Huang, and Mingqing Xiao, *"Stability Criteria via Common Non-strict Lyapunov Matrix for
Discrete-time Linear Switched Systems"* (`arXiv:1108.0239v1`), under standard Lean axioms:
1. Higher-dimensional generic recurrent stability outside finitely many periodic signals of period
   `2 ≤ p ≤ d` when `K_P(S 0) ⊓ K_P(S 1) = ⊥` and one isometric subspace has dimension `1`, plus a
   four-dimensional period-`4` sharpness and non-vacuity witness.
2. Finite periodic stability tests (`planarExceptionalRecurrentSignals`,
   `spatialExceptionalRecurrentSignals`) for all recurrent binary switching signals in $d = 2, 3$.
3. Computable finite-periodic and spectral-radius characterizations of `IsAbsolutelyStable S` in
   dimensions $d = 2$ and $d = 3$.

## Main declarations

* `Papers.arxiv_1108_0239.isSwitchedStableAt_of_finrank_eq_one_of_forall_ne_periodicSignal`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_two_le_of_finrank_eq_one_outside_finite_periodic`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_of_finrank_eq_one_outside_finite_periodic`,
  `Papers.arxiv_1108_0239.dim_four_finrank_eq_one_period_four_sharpness`.
* `Papers.arxiv_1108_0239.eq_const_or_isGenericSignal_of_isRecurrentPt_fin_two`,
  `Papers.arxiv_1108_0239.planarExceptionalRecurrentSignals`,
  `Papers.arxiv_1108_0239.finite_planarExceptionalRecurrentSignals`,
  `Papers.arxiv_1108_0239.spatialExceptionalRecurrentSignals`,
  `Papers.arxiv_1108_0239.finite_spatialExceptionalRecurrentSignals`,
  `Papers.arxiv_1108_0239.forall_isRecurrentPt_isSwitchedStableAt_planar_iff`,
  `Papers.arxiv_1108_0239.forall_isRecurrentPt_isSwitchedStableAt_spatial_iff`.
* `Papers.arxiv_1108_0239.isAbsolutelyStable_planar_iff_exceptionalRecurrent`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_planar_of_disjoint_unitSubmodule_iff_perronRoot`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_spatial_iff_exceptionalRecurrent`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_spatial_of_disjoint_unitSubmodule_iff_perronRoot`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 4.1, Remark 1 (`main.tex`, lines 1053--1060):
  `isSwitchedStableAt_of_finrank_eq_one_of_forall_ne_periodicSignal`,
  `isSwitchedStableAt_of_two_le_of_finrank_eq_one_outside_finite_periodic`,
  `isSwitchedStableAt_of_finrank_eq_one_outside_finite_periodic`,
  `dim_four_finrank_eq_one_period_four_sharpness`.
* Section 4.1, Remark 2 (`main.tex`, lines 1062--1066):
  `eq_const_or_isGenericSignal_of_isRecurrentPt_fin_two`, `planarExceptionalRecurrentSignals`,
  `planarExceptionalRecurrentSignals_def`, `mem_planarExceptionalRecurrentSignals_iff`,
  `finite_planarExceptionalRecurrentSignals`, `spatialExceptionalRecurrentSignals`,
  `spatialExceptionalRecurrentSignals_def`, `mem_spatialExceptionalRecurrentSignals_iff`,
  `finite_spatialExceptionalRecurrentSignals`, `forall_isRecurrentPt_isSwitchedStableAt_planar_iff`,
  `forall_isRecurrentPt_isSwitchedStableAt_spatial_iff`.
* Section 4.1, Remark 3 (`main.tex`, lines 1068--1075):
  `isAbsolutelyStable_planar_iff_exceptionalRecurrent`,
  `isAbsolutelyStable_planar_of_disjoint_unitSubmodule_iff_perronRoot`,
  `isAbsolutelyStable_spatial_iff_exceptionalRecurrent`,
  `isAbsolutelyStable_spatial_of_disjoint_unitSubmodule_iff_perronRoot`.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Set Matrix SymbolicDynamics.FullShift
open scoped Matrix Topology

/-! ### 1. Higher-dimensional rank-one isometric subspace generic recurrent stability -/

section HigherDimRankOne

private lemma exists_periodicSignal_of_isRecurrentPt_shift {κ : Type*} [TopologicalSpace κ]
    [DiscreteTopology κ] {σ : ℕ → κ} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) {n m : ℕ}
    (hm : 0 < m) {w : Fin m → κ} (hshift : shift n σ = periodicSignal hm w) :
    ∃ w' : Fin m → κ, σ = periodicSignal hm w' := by
  have hper_tail : ∀ j ≥ n, σ (j + m) = σ j := fun j hj ↦ by
    have h1 := congrFun hshift (j - n + m); have h2 := congrFun hshift (j - n)
    rw [shift_apply, periodicSignal_apply, show n + (j - n + m) = j + m by omega] at h1
    rw [shift_apply, periodicSignal_apply, show n + (j - n) = j by omega] at h2
    exact h1.trans (by simp_rw [Nat.add_mod_right]; exact h2.symm)
  have hper_σ : ∀ i : ℕ, σ (i + m) = σ i := fun i ↦ by
    obtain ⟨t, ht_ge, ht_pre⟩ := isRecurrentPt_shift_one_iff_atTop.mp hrec (i + m + 1) n
    rw [← ht_pre (i + m) (by omega), ← add_assoc, hper_tail (t + i) (by omega),
      ht_pre i (by omega)]
  have hmul : ∀ (q i : ℕ), σ (q * m + i) = σ i := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih => intro i; rw [Nat.succ_mul, add_right_comm, hper_σ, ih]
  refine ⟨fun r : Fin m ↦ σ r.1, funext fun t ↦ ?_⟩
  rw [periodicSignal_apply]; simpa [Nat.div_add_mod'] using hmul (t / m) (t % m)

private lemma isRecurrentPt_shift_nat' {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∀ n : ℕ, Dynamics.IsRecurrentPt (shift (1 : ℕ)) (shift n σ)
  | 0 => by simpa using hrec
  | n + 1 => by
    have h := (isRecurrentPt_shift_nat' hrec n).map
      (continuous_pi fun j ↦ continuous_apply (1 + j))
    rwa [← shift_add] at h

private lemma map_switchedCentralSubmodule_shift' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) (n : ℕ) :
    Submodule.map (S (σ n)).mulVecLin (switchedCentralSubmodule S P hL (shift n σ)) =
      switchedCentralSubmodule S P hL (shift (n + 1) σ) := by
  have h := map_switchedCentralSubmodule_eq_shift_one hL (isRecurrentPt_shift_nat' hrec n)
  rwa [shift_apply, add_zero, ← shift_add] at h

private lemma finrank_switchedCentralSubmodule_shift' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {σ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    ∀ n : ℕ, Module.finrank ℝ (switchedCentralSubmodule S P hL (shift n σ)) =
      Module.finrank ℝ (switchedCentralSubmodule S P hL σ)
  | 0 => by rw [shift_zero]
  | n + 1 => by
    rw [← map_switchedCentralSubmodule_shift' hL hrec n]
    set U := switchedCentralSubmodule S P hL (shift n σ)
    let f := ((S (σ n)).mulVecLin).domRestrict U
    have hrange : LinearMap.range f = Submodule.map (S (σ n)).mulVecLin U := by ext; simp [f]
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨x, hx⟩ hfx
      have hSx : S (σ n) *ᵥ x = 0 := LinearMap.mem_ker.mp hfx
      have h1 := (mem_switchedCentralSubmodule_iff hL).mp hx 1
      rw [switchedProd_one, shift_apply, add_zero, hSx, lyapunovVecNorm_zero] at h1
      exact Subtype.ext ((lyapunovVecNorm_eq_zero_iff_of_posDef
        (isCommonWeakLyapunov_iff.mp hL).1).mp h1.symm)
    rw [← hrange, LinearMap.finrank_range_of_inj hinj,
      finrank_switchedCentralSubmodule_shift' hL hrec n]

private lemma switchedCentralSubmodule_shift_le' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} (hL : IsCommonWeakLyapunov S P)
    {τ : ℕ → Fin 2} {m : ℕ} {k : Fin 2} (hm : τ m = k) :
    switchedCentralSubmodule S P hL (shift m τ) ≤
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 k) := by
  intro x hx; rw [mem_lyapunovUnitSubmodule_iff]
  simpa only [switchedProd_one, shift_apply, add_zero, hm] using
    (mem_switchedCentralSubmodule_iff hL).mp hx 1

private lemma isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot' {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Fin 2 → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hbot : switchedCentralSubmodule S P hL σ = ⊥) : IsSwitchedStableAt S σ := by
  have hcompl := isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec
  have htop : switchedStableSubmodule S σ = ⊤ := by simpa [hbot] using hcompl.sup_eq_top
  rw [isSwitchedStableAt_iff_forall_mulVec]
  intro x₀; rw [← mem_switchedStableSubmodule_iff, htop]; exact Submodule.mem_top

private lemma fin_two_eq_or_eq_of_ne' {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) :
    x = a ∨ x = b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> tauto

private lemma krylov_linearIndependent_of_pow_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {K : Submodule ℝ (ι → ℝ)} {u : ι → ℝ} {m : ℕ}
    (hmem : ∀ j < m, (B ^ j) *ᵥ u ∈ K) (hnot : (B ^ m) *ᵥ u ∉ K) :
    LinearIndependent ℝ (fun j : Fin m ↦ (⟨(B ^ (j : ℕ)) *ᵥ u, hmem j.1 j.2⟩ : K)) := by
  classical
  by_contra hdep
  obtain ⟨g, hg_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hval : ∑ j : Fin m, g j • ((B ^ (j : ℕ)) *ᵥ u) = 0 := by
    simpa using congrArg Subtype.val hg_sum
  let supp : Finset (Fin m) := Finset.univ.filter fun j ↦ g j ≠ 0
  have hsupp_ne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let km : Fin m := supp.max' hsupp_ne
  have hg_km : g km ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hg_gt : ∀ j : Fin m, km < j → g j = 0 := fun j hj ↦ by
    by_contra hgj
    exact not_le_of_gt hj (Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩))
  let W : Submodule ℝ (ι → ℝ) :=
    Submodule.span ℝ ((fun i : ℕ ↦ (B ^ i) *ᵥ u) '' {i : ℕ | i < km.1})
  have hW_le : W ≤ K := Submodule.span_le.mpr fun _ ⟨i, hi, heq⟩ ↦ heq ▸ hmem i (lt_trans hi km.2)
  have hgen_W : ∀ i < km.1, (B ^ i) *ᵥ u ∈ W := fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
  have hkm_W : (B ^ km.1) *ᵥ u ∈ W := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ g j • ((B ^ (j : ℕ)) *ᵥ u)) (Finset.mem_univ km)).symm
    have herase_W : ∑ j ∈ Finset.univ.erase km, g j • ((B ^ (j : ℕ)) *ᵥ u) ∈ W :=
      W.sum_mem fun j hj ↦ match lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with
        | Or.inl hj_lt => W.smul_mem (g j) (hgen_W j.1 hj_lt)
        | Or.inr hj_gt => by rw [hg_gt j hj_gt, zero_smul]; exact W.zero_mem
    have hinv := W.smul_mem (g km)⁻¹
      ((eq_neg_of_add_eq_zero_left (hsplit ▸ hval)) ▸ W.neg_mem herase_W)
    rwa [smul_smul, inv_mul_cancel₀ hg_km, one_smul] at hinv
  have hW_map : Submodule.map B.mulVecLin W ≤ W := by
    rw [Submodule.map_span_le]; rintro _ ⟨i, hi, rfl⟩
    change B *ᵥ ((B ^ i) *ᵥ u) ∈ W; rw [mulVec_mulVec, ← pow_succ']
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq
    · exact hgen_W (i + 1) hlt
    · rw [show i + 1 = km.1 from heq]; exact hkm_W
  have hpow_W : ∀ r : ℕ, (B ^ (km.1 + r)) *ᵥ u ∈ W := fun r ↦ by
    induction r with
    | zero => simpa using hkm_W
    | succ r ih =>
      rw [← add_assoc, pow_succ', ← mulVec_mulVec]; exact hW_map (Submodule.mem_map_of_mem ih)
  exact hnot (hW_le (by simpa [Nat.add_sub_of_le (le_of_lt km.2)] using hpow_W (m - km.1)))

private lemma exists_periodicSignal_of_not_isSwitchedStableAt_mode {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) {a b : Fin 2} (hab : a ≠ b)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 a) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 b) = ⊥)
    (ha_dim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 a)) = 1)
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ)
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) (hnot : ¬ IsSwitchedStableAt S σ) :
    ∃ (p : ℕ) (hp : 0 < p), 2 ≤ p ∧ p ≤ d ∧ ∃ w : Fin p → Fin 2, σ = periodicSignal hp w := by
  classical
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  obtain ⟨n₀, hn₀_a⟩ := (isGenericSignal_iff.mp hσ a).nonempty
  set τ : ℕ → Fin 2 := shift n₀ σ
  have hτ_gen : IsGenericSignal τ := isGenericSignal_shift_iff.mpr hσ
  have hτ_rec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) τ := isRecurrentPt_shift_nat' hrec n₀
  have hτ0 : τ 0 = a := by simpa [τ] using hn₀_a
  set Ka := hP.lyapunovUnitSubmodule (hPS a)
  set Kb := hP.lyapunovUnitSubmodule (hPS b)
  have hKa_ne_bot : Ka ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at ha_dim; omega
  have hEc_ne_bot : switchedCentralSubmodule S P hL τ ≠ ⊥ := fun hbot ↦
    hnot (isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot' hL hτ_rec hbot).of_shift
  have hEc0_le : switchedCentralSubmodule S P hL τ ≤ Ka := by
    simpa [shift_zero] using switchedCentralSubmodule_shift_le' hL hτ0
  have hEc_rank1 : Module.finrank ℝ (switchedCentralSubmodule S P hL τ) = 1 :=
    le_antisymm ((Submodule.finrank_mono hEc0_le).trans_eq ha_dim)
      (Submodule.one_le_finrank_iff.mpr hEc_ne_bot)
  have hEc_eq_Ka : ∀ n : ℕ, τ n = a → switchedCentralSubmodule S P hL (shift n τ) = Ka :=
    fun n hn ↦ Submodule.eq_of_le_of_finrank_eq (switchedCentralSubmodule_shift_le' hL hn)
      (by rw [finrank_switchedCentralSubmodule_shift' hL hτ_rec n, hEc_rank1, ha_dim])
  have hSaKa_le_Kb : Submodule.map (S a).mulVecLin Ka ≤ Kb := by
    obtain ⟨n₁, hn₁_a, hn₁_b⟩ := (hτ_gen.infinite_transitions_fin_two hab).nonempty
    rw [← hEc_eq_Ka n₁ hn₁_a, ← hn₁_a, map_switchedCentralSubmodule_shift' hL hτ_rec n₁]
    exact switchedCentralSubmodule_shift_le' hL hn₁_b
  have hno_aa : ∀ n : ℕ, ¬ (τ n = a ∧ τ (n + 1) = a) := by
    rintro n ⟨hn0, hn1⟩
    have hKa_eq : Submodule.map (S a).mulVecLin Ka = Ka := by
      conv_lhs => rw [← hEc_eq_Ka n hn0, ← hn0]
      rw [map_switchedCentralSubmodule_shift' hL hτ_rec n, hEc_eq_Ka (n + 1) hn1]
    exact hKa_ne_bot (le_bot_iff.mp (hK ▸ le_inf le_rfl (hKa_eq ▸ hSaKa_le_Kb)))
  obtain ⟨v, hv_Ka, hv_ne⟩ := (Submodule.ne_bot_iff Ka).mp hKa_ne_bot
  set u : Fin d → ℝ := S a *ᵥ v
  have hv_Ec0 : v ∈ switchedCentralSubmodule S P hL τ := by
    rw [← shift_zero τ, hEc_eq_Ka 0 hτ0]; exact hv_Ka
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne <| (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp <| by
    have h1 := (mem_switchedCentralSubmodule_iff hL).mp hv_Ec0 1
    rw [switchedProd_one, hτ0, show S a *ᵥ v = u from rfl, hu0, lyapunovVecNorm_zero] at h1
    exact h1.symm
  have hwalk : ∀ {n k : ℕ}, τ n = a → (∀ i < k, τ (n + 1 + i) = b) →
      ∀ j ≤ k, ((S b) ^ j) *ᵥ u ∈ switchedCentralSubmodule S P hL (shift (n + 1 + j) τ) ∧
        ((S b) ^ j) *ᵥ u ≠ 0 := fun {n k} hna hnb j hjk ↦ by
    induction j with
    | zero =>
      have hu_Ecn1 : u ∈ switchedCentralSubmodule S P hL (shift (n + 1) τ) := by
        rw [← map_switchedCentralSubmodule_shift' hL hτ_rec n, hna]
        exact Submodule.mem_map_of_mem ((hEc_eq_Ka n hna).symm ▸ hv_Ka)
      exact ⟨by simpa only [add_zero, pow_zero, one_mulVec] using hu_Ecn1,
        by simpa only [pow_zero, one_mulVec] using hu_ne⟩
    | succ j ih =>
      obtain ⟨hj_Ec, hj_ne⟩ := ih (Nat.le_of_succ_le hjk)
      have hj_b : τ (n + 1 + j) = b := hnb j (Nat.lt_of_succ_le hjk)
      refine ⟨?_, fun hz ↦ hj_ne <| (lyapunovVecNorm_eq_zero_iff_of_posDef hP).mp ?_⟩
      · rw [← add_assoc, ← map_switchedCentralSubmodule_shift' hL hτ_rec (n + 1 + j), hj_b,
          pow_succ', ← mulVec_mulVec]
        exact Submodule.mem_map_of_mem hj_Ec
      · have h1 := (mem_switchedCentralSubmodule_iff hL).mp hj_Ec 1
        rw [switchedProd_one, shift_apply, add_zero, hj_b, mulVec_mulVec, ← pow_succ', hz,
          lyapunovVecNorm_zero] at h1
        exact h1.symm
  have hex_next : ∀ n : ℕ, ∃ k : ℕ, τ (n + 1 + k) = a := fun n ↦ by
    obtain ⟨t, ht_a, ht_gt⟩ := (isGenericSignal_iff.mp hτ_gen a).exists_gt n
    exact ⟨t - (n + 1), by rwa [Nat.add_sub_of_le (by omega)]⟩
  let gap : ℕ → ℕ := fun n ↦ Nat.find (hex_next n)
  have hgap_a : ∀ n : ℕ, τ (n + 1 + gap n) = a := fun n ↦ Nat.find_spec (hex_next n)
  have hgap_b : ∀ (n i : ℕ), i < gap n → τ (n + 1 + i) = b := fun n i hi ↦
    (fin_two_eq_or_eq_of_ne' hab _).resolve_left (Nat.find_min (hex_next n) hi)
  have hgap_props : ∀ {n : ℕ}, τ n = a → (∀ j < gap n, ((S b) ^ j) *ᵥ u ∈ Kb) ∧
      ((S b) ^ (gap n)) *ᵥ u ∈ Ka ∧ ((S b) ^ (gap n)) *ᵥ u ≠ 0 := fun hna ↦ by
    have hw := hwalk hna (hgap_b _)
    exact ⟨fun j hj ↦ switchedCentralSubmodule_shift_le' hL (hgap_b _ j hj) (hw j (by omega)).1,
      switchedCentralSubmodule_shift_le' hL (hgap_a _) (hw (gap _) le_rfl).1,
      (hw (gap _) le_rfl).2⟩
  have hgap_eq : ∀ {n₁ n₂ : ℕ}, τ n₁ = a → τ n₂ = a → gap n₁ = gap n₂ := fun h1 h2 ↦ by
    obtain ⟨hKb1, hKa1, hne1⟩ := hgap_props h1; obtain ⟨hKb2, hKa2, hne2⟩ := hgap_props h2
    rcases lt_trichotomy (gap _) (gap _) with hlt | heq | hgt
    · exact False.elim (hne1 ((Submodule.mem_bot ℝ).mp (hK ▸ ⟨hKa1, hKb2 _ hlt⟩)))
    · exact heq
    · exact False.elim (hne2 ((Submodule.mem_bot ℝ).mp (hK ▸ ⟨hKa2, hKb1 _ hgt⟩)))
  set m : ℕ := gap 0
  have hm_pos : 1 ≤ m := by
    by_contra hm0; exact hno_aa 0 ⟨hτ0, by simpa [show gap 0 = 0 by omega] using hgap_a 0⟩
  obtain ⟨hm_Kb, hm_Ka, hm_ne⟩ := hgap_props hτ0
  have hm_not_Kb : ((S b) ^ m) *ᵥ u ∉ Kb := fun hmem ↦
    hm_ne ((Submodule.mem_bot ℝ).mp (hK ▸ ⟨hm_Ka, hmem⟩))
  have hm_le_Kb : m ≤ Module.finrank ℝ Kb := by
    have hli := krylov_linearIndependent_of_pow_notMem (S b) hm_Kb hm_not_Kb
    simpa using hli.fintype_card_le_finrank
  have hp_le_d : m + 1 ≤ d := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq Ka Kb
    rw [hK, finrank_bot, add_zero] at hgrass
    have hsup : Module.finrank ℝ (Ka ⊔ Kb : Submodule ℝ (Fin d → ℝ)) ≤ d :=
      (Submodule.finrank_le _).trans_eq (by simp)
    omega
  have hblock : ∀ q : ℕ, τ (q * (m + 1)) = a ∧ ∀ i < m, τ (q * (m + 1) + 1 + i) = b := fun q ↦ by
    induction q with
    | zero =>
      exact ⟨by simpa only [Nat.zero_mul] using hτ0,
        fun i hi ↦ by simpa only [Nat.zero_mul, zero_add] using hgap_b 0 i hi⟩
    | succ q ih =>
      have hnext_a : τ ((q + 1) * (m + 1)) = a := by
        have ha' := hgap_a (q * (m + 1))
        rwa [hgap_eq ih.1 hτ0, show q * (m + 1) + 1 + m = (q + 1) * (m + 1) by ring] at ha'
      exact ⟨hnext_a, fun i hi ↦ hgap_b ((q + 1) * (m + 1)) i ((hgap_eq hnext_a hτ0).symm ▸ hi)⟩
  let hp : 0 < m + 1 := by omega
  have hτ_per : shift n₀ σ = periodicSignal hp (Fin.cons a (fun _ : Fin m ↦ b)) := by
    change τ = periodicSignal hp _; funext t; rw [periodicSignal_apply]
    have hdiv := Nat.div_add_mod' t (m + 1)
    rcases eq_or_ne (t % (m + 1)) 0 with hmod0 | hmod_ne
    · have hfin0 : (⟨t % (m + 1), Nat.mod_lt t hp⟩ : Fin (m + 1)) = 0 := by ext; exact hmod0
      rw [hfin0, Fin.cons_zero, show t = (t / (m + 1)) * (m + 1) by omega,
        (hblock (t / (m + 1))).1]
    · let i : Fin m := ⟨t % (m + 1) - 1, by have := Nat.mod_lt t hp; omega⟩
      have hfini : (⟨t % (m + 1), Nat.mod_lt t hp⟩ : Fin (m + 1)) = i.succ := by
        ext; dsimp [i]; omega
      rw [hfini, Fin.cons_succ, show t = (t / (m + 1)) * (m + 1) + 1 + i.1 by dsimp [i]; omega,
        (hblock (t / (m + 1))).2 i.1 i.2]
  obtain ⟨w', hσ_per⟩ := exists_periodicSignal_of_isRecurrentPt_shift hrec hp hτ_per
  exact ⟨m + 1, hp, by omega, hp_le_d, w', hσ_per⟩

/-- Quantitative higher-dimensional generic recurrent stability under a rank-one isometric
subspace: if `K_P(S 0) ⊓ K_P(S 1) = ⊥` and either `K_P(S 0)` or `K_P(S 1)` has dimension `1`,
every generic recurrent signal avoiding periodic signals of period `2 ≤ p ≤ d` is stable. -/
theorem isSwitchedStableAt_of_finrank_eq_one_of_forall_ne_periodicSignal {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    (hdim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0)) = 1 ∨
      Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1)) = 1)
    {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ)
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hne : ∀ (p : ℕ) (hp : 0 < p), 2 ≤ p → p ≤ d → ∀ w : Fin p → Fin 2,
      σ ≠ periodicSignal hp w) :
    IsSwitchedStableAt S σ := by
  by_contra hnot; rcases hdim with hdim0 | hdim1
  · obtain ⟨p, hp, hp2, hpd, w, hper⟩ := exists_periodicSignal_of_not_isSwitchedStableAt_mode hL
      (by omega : (0 : Fin 2) ≠ 1) hK hdim0 hσ hrec hnot
    exact hne p hp hp2 hpd w hper
  · have hK_swap : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) = ⊥ := by rwa [inf_comm]
    obtain ⟨p, hp, hp2, hpd, w, hper⟩ := exists_periodicSignal_of_not_isSwitchedStableAt_mode hL
      (by omega : (1 : Fin 2) ≠ 0) hK_swap hdim1 hσ hrec hnot
    exact hne p hp hp2 hpd w hper

/-- Generic recurrent stability outside finitely many periodic signals of periods in `[2, d]` in
dimension `d ≥ 2` when one isometric subspace has dimension `1`. -/
theorem isSwitchedStableAt_of_two_le_of_finrank_eq_one_outside_finite_periodic {d : ℕ}
    (hd : 2 ≤ d) {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    (hdim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0)) = 1 ∨
      Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1)) = 1) :
    ∃ F : Set (ℕ → Fin 2), F.Finite ∧ F.Nonempty ∧
      (∀ τ ∈ F, ∃ (p : ℕ) (hp : 0 < p), 2 ≤ p ∧ p ≤ d ∧
        ∃ w : Fin p → Fin 2, τ = periodicSignal hp w) ∧
      ∀ σ : ℕ → Fin 2, IsGenericSignal σ →
        Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ → σ ∉ F → IsSwitchedStableAt S σ := by
  let hp_of : ∀ p : {p : ℕ // p ∈ Finset.Icc 2 d}, 0 < p.1 := fun p ↦
    lt_of_lt_of_le Nat.zero_lt_two (Finset.mem_Icc.mp p.2).1
  let F : Set (ℕ → Fin 2) :=
    ⋃ (p : {p : ℕ // p ∈ Finset.Icc 2 d}) (w : Fin p.1 → Fin 2),
      ({periodicSignal (hp_of p) w} : Set (ℕ → Fin 2))
  let p₂ : {p : ℕ // p ∈ Finset.Icc 2 d} := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩
  refine ⟨F, Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦ Set.finite_singleton _,
    ⟨periodicSignal (hp_of p₂) ![0, 1], mem_iUnion.mpr ⟨p₂, mem_iUnion.mpr ⟨![0, 1], rfl⟩⟩⟩,
    fun τ hτ ↦ ?_, fun σ hσ hrec hnotMem ↦ ?_⟩
  · simp only [F, mem_iUnion, mem_singleton_iff] at hτ; obtain ⟨⟨p, hp_mem⟩, w, rfl⟩ := hτ
    exact ⟨p, hp_of ⟨p, hp_mem⟩, (Finset.mem_Icc.mp hp_mem).1, (Finset.mem_Icc.mp hp_mem).2,
      w, rfl⟩
  · exact isSwitchedStableAt_of_finrank_eq_one_of_forall_ne_periodicSignal hL hK hdim hσ hrec
      fun p _ hp2 hpd w hper ↦ hnotMem
        (mem_iUnion.mpr ⟨⟨p, Finset.mem_Icc.mpr ⟨hp2, hpd⟩⟩, mem_iUnion.mpr ⟨w, hper⟩⟩)

/-- Higher-dimensional ($d \ge 4$) generic recurrent switched stability under a rank-one isometric
subspace: there exists a finite set `F` of periodic switching signals outside which every generic
recurrent switching signal is switched-stable for `S`. -/
theorem isSwitchedStableAt_of_finrank_eq_one_outside_finite_periodic {d : ℕ} (hd : 4 ≤ d)
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥)
    (hdim : Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0)) = 1 ∨
      Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1)) = 1) :
    ∃ F : Set (ℕ → Fin 2), F.Finite ∧
      (∀ τ ∈ F, ∃ (p : ℕ) (hp : 0 < p) (w : Fin p → Fin 2), τ = periodicSignal hp w) ∧
      ∀ σ : ℕ → Fin 2, IsGenericSignal σ →
        Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ → σ ∉ F → IsSwitchedStableAt S σ := by
  obtain ⟨F, hF_fin, _, hF_per, hF_stab⟩ :=
    isSwitchedStableAt_of_two_le_of_finrank_eq_one_outside_finite_periodic (by omega : 2 ≤ d)
      hL hK hdim
  exact ⟨F, hF_fin, fun τ hτ ↦ by
    obtain ⟨p, hp, _, _, w, h⟩ := hF_per τ hτ; exact ⟨p, hp, w, h⟩, hF_stab⟩

/-- Four-dimensional ($d = 4$) nilpotent sharpness and non-vacuity witness: `S` admits `P = 1` as
a common weak quadratic Lyapunov matrix with `K_1(S 0) ⊓ K_1(S 1) = ⊥` and
`Module.finrank ℝ K_1(S 0) = 1`, while `periodicSignal (0 < 4) ![0, 1, 1, 1]` has minimal period
`4` and is unstable for `S`. -/
theorem dim_four_finrank_eq_one_period_four_sharpness :
    let S : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      ![Matrix.of ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
        Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]]]
    let σ : ℕ → Fin 2 := periodicSignal (Nat.zero_lt_succ 3) ![0, 1, 1, 1]
    S 0 ≠ S 1 ∧
      (∃ hL : IsCommonWeakLyapunov S 1,
        (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
          (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥ ∧
          Module.finrank ℝ ((isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
            ((isCommonWeakLyapunov_iff.mp hL).2 0)) = 1) ∧
      IsGenericSignal σ ∧ Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ ∧
      (∀ p ∈ Finset.Icc 1 3, ∀ (hp : 0 < p) (w : Fin p → Fin 2), σ ≠ periodicSignal hp w) ∧
      ¬ IsSwitchedStableAt S σ := by
  intro S σ
  have hS_ne : S 0 ≠ S 1 := fun heq ↦ by
    have h10 : (1 : ℝ) = 0 := by simpa [S] using congrFun (congrFun heq 1) 0
    norm_num at h10
  have hsub0 : 1 - (S 0)ᵀ * 1 * S 0 = diagonal ![(0 : ℝ), 1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hsub1 : 1 - (S 1)ᵀ * 1 * S 1 = diagonal ![(1 : ℝ), 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_four]
  have hL : IsCommonWeakLyapunov S 1 := isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with
      | 0 => by rw [hsub0]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
      | 1 => by rw [hsub1]; exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  have hP := (isCommonWeakLyapunov_iff.mp hL).1
  have hPS := (isCommonWeakLyapunov_iff.mp hL).2
  let e₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hK0_span : hP.lyapunovUnitSubmodule (hPS 0) = Submodule.span ℝ {e₀} := by
    ext x; rw [PosDef.lyapunovUnitSubmodule_eq_ker, hsub0, LinearMap.mem_ker, mulVecLin_apply,
      Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · ext i; have hi := congrFun hx i; fin_cases i <;> simp_all [e₀, mulVec_diagonal]
    · subst hc; ext i; fin_cases i <;> simp [e₀, mulVec_diagonal]
  have hK_bot : hP.lyapunovUnitSubmodule (hPS 0) ⊓ hP.lyapunovUnitSubmodule (hPS 1) = ⊥ := by
    rw [Submodule.eq_bot_iff, hK0_span]; intro x hx; rcases Submodule.mem_inf.mp hx with ⟨hx0, hx1⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx0
    rw [PosDef.lyapunovUnitSubmodule_eq_ker, hsub1, LinearMap.mem_ker, mulVecLin_apply] at hx1
    have hc0 : c = 0 := by simpa [e₀, mulVec_diagonal] using congrFun hx1 0
    simp [hc0]
  have hdim0 : Module.finrank ℝ (hP.lyapunovUnitSubmodule (hPS 0)) = 1 := by
    rw [hK0_span, finrank_span_singleton (fun hz ↦ zero_ne_one (congrFun hz 0).symm)]
  have hgen : IsGenericSignal σ := by
    rw [isGenericSignal_periodicSignal_iff]
    intro y; fin_cases y <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  have hmin_per : ∀ p ∈ Finset.Icc 1 3, ∀ (hp : 0 < p) (w : Fin p → Fin 2),
      σ ≠ periodicSignal hp w := fun p hp_mem hp w heq ↦ by
    have hmod : (⟨p % p, Nat.mod_lt p hp⟩ : Fin p) = ⟨0 % p, Nat.mod_lt 0 hp⟩ := by ext; simp
    have hσp : σ p = σ 0 := by
      have hp_eq := congrFun heq p; have h0 := congrFun heq 0
      rw [periodicSignal_apply, hmod, ← periodicSignal_apply hp w 0] at hp_eq
      exact hp_eq.trans h0.symm
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hp_mem; interval_cases p <;> simp [σ] at hσp
  have hnot_stab : ¬ IsSwitchedStableAt S σ := fun hstab ↦ by
    have hfix : ∀ q : ℕ, switchedProd S σ (4 * q) *ᵥ e₀ = e₀ := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have h0 : σ (4 * q) = 0 := by simp [σ]
        have h1 : σ (4 * q + 1) = 1 := by simp [σ, Nat.add_mod]
        have h2 : σ (4 * q + 2) = 1 := by simp [σ, Nat.add_mod]
        have h3 : σ (4 * q + 3) = 1 := by simp [σ, Nat.add_mod]
        rw [show 4 * (q + 1) = 4 * q + 3 + 1 by omega, switchedProd_succ,
          show 4 * q + 3 = 4 * q + 2 + 1 by omega, switchedProd_succ,
          show 4 * q + 2 = 4 * q + 1 + 1 by omega, switchedProd_succ, switchedProd_succ,
          ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ih, h0, h1, h2, h3]
        ext i; fin_cases i <;> simp [S, e₀, mulVec, dotProduct, Fin.sum_univ_four]
    have hsub : StrictMono fun q : ℕ ↦ 4 * q :=
      fun _ _ hq ↦ Nat.mul_lt_mul_of_pos_left hq (by omega)
    have ht0 := (tendsto_pi_nhds.mp (isSwitchedStableAt_iff_forall_mulVec.mp hstab e₀) 0).comp
      hsub.tendsto_atTop
    have ht1 : Tendsto (fun q : ℕ ↦ (switchedProd S σ (4 * q) *ᵥ e₀) 0) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun q ↦ by rw [hfix q]; rfl
    exact zero_ne_one (tendsto_nhds_unique ht0 ht1)
  exact ⟨hS_ne, ⟨hL, hK_bot, hdim0⟩, hgen,
    isRecurrentPt_shift_one_periodicSignal (Nat.zero_lt_succ 3) ![0, 1, 1, 1], hmin_per, hnot_stab⟩

end HigherDimRankOne

/-! ### 2. Finite periodic stability tests for all recurrent switching signals -/

section RecurrentPeriodicTests

/-- Dichotomy for recurrent binary switching signals: every `shift 1`-recurrent signal
`σ : ℕ → Fin 2` is either one of the two constant period-`1` signals `![0]` and `![1]`, or a
generic switching signal. -/
theorem eq_const_or_isGenericSignal_of_isRecurrentPt_fin_two {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    σ = periodicSignal Nat.zero_lt_one ![0] ∨
      σ = periodicSignal Nat.zero_lt_one ![1] ∨ IsGenericSignal σ := by
  by_cases hgen : IsGenericSignal σ
  · exact Or.inr (Or.inr hgen)
  · rw [isGenericSignal_iff] at hgen; push Not at hgen; obtain ⟨a, ha_fin⟩ := hgen
    let M : ℕ := ha_fin.toFinset.sup id + 1
    let b : Fin 2 := 1 - a
    have hab : a ≠ b := by fin_cases a <;> decide
    have htail : ∀ j ≥ M, σ j = b := fun j hj ↦
      (fin_two_eq_or_eq_of_ne' hab (σ j)).resolve_left fun hmem ↦ by
        have hle : j ≤ ha_fin.toFinset.sup id :=
          Finset.le_sup (f := id) (ha_fin.mem_toFinset.mpr hmem)
        omega
    have hconst : σ = periodicSignal Nat.zero_lt_one ![b] := funext fun i ↦ by
      obtain ⟨m, hm_ge, hpre⟩ := isRecurrentPt_shift_one_iff_atTop.mp hrec (i + 1) M
      rw [← hpre i (Nat.lt_succ_self i), htail (m + i) (by omega), periodicSignal_apply]; simp
    rcases (by fin_cases a <;> decide : b = 0 ∨ b = 1) with hb | hb
    · rw [hb] at hconst; exact Or.inl hconst
    · rw [hb] at hconst; exact Or.inr (Or.inl hconst)

/-- The four-element set of periodic binary switching signals testing all recurrent switching
signals in dimension `d = 2`. -/
def planarExceptionalRecurrentSignals : Set (ℕ → Fin 2) :=
  {periodicSignal Nat.zero_lt_one ![0], periodicSignal Nat.zero_lt_one ![1],
    periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0]}

/-- Definitional unfolding of `planarExceptionalRecurrentSignals`. -/
theorem planarExceptionalRecurrentSignals_def :
    planarExceptionalRecurrentSignals =
      {periodicSignal Nat.zero_lt_one ![0], periodicSignal Nat.zero_lt_one ![1],
        periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0]} := by rfl

@[simp, grind =]
theorem mem_planarExceptionalRecurrentSignals_iff {σ : ℕ → Fin 2} :
    σ ∈ planarExceptionalRecurrentSignals ↔
      σ = periodicSignal Nat.zero_lt_one ![0] ∨ σ = periodicSignal Nat.zero_lt_one ![1] ∨
        σ = periodicSignal Nat.zero_lt_two ![0, 1] ∨
        σ = periodicSignal Nat.zero_lt_two ![1, 0] := by
  simp only [planarExceptionalRecurrentSignals_def, mem_insert_iff, mem_singleton_iff]

/-- `planarExceptionalRecurrentSignals` is finite. -/
theorem finite_planarExceptionalRecurrentSignals :
    planarExceptionalRecurrentSignals.Finite := by
  rw [planarExceptionalRecurrentSignals_def]
  exact (((finite_singleton _).insert _).insert _).insert _

/-- The ten-element set of periodic binary switching signals testing all recurrent switching
signals in dimension `d = 3`. -/
def spatialExceptionalRecurrentSignals : Set (ℕ → Fin 2) :=
  {periodicSignal Nat.zero_lt_one ![0], periodicSignal Nat.zero_lt_one ![1]} ∪
    spatialExceptionalPeriodicSignals

/-- Definitional unfolding of `spatialExceptionalRecurrentSignals`. -/
theorem spatialExceptionalRecurrentSignals_def :
    spatialExceptionalRecurrentSignals =
      {periodicSignal Nat.zero_lt_one ![0], periodicSignal Nat.zero_lt_one ![1]} ∪
        spatialExceptionalPeriodicSignals := by rfl

@[simp, grind =]
theorem mem_spatialExceptionalRecurrentSignals_iff {σ : ℕ → Fin 2} :
    σ ∈ spatialExceptionalRecurrentSignals ↔
      σ = periodicSignal Nat.zero_lt_one ![0] ∨ σ = periodicSignal Nat.zero_lt_one ![1] ∨
        σ ∈ spatialExceptionalPeriodicSignals := by
  rw [spatialExceptionalRecurrentSignals_def, mem_union, mem_insert_iff, mem_singleton_iff,
    or_assoc]

/-- `spatialExceptionalRecurrentSignals` is finite. -/
theorem finite_spatialExceptionalRecurrentSignals :
    spatialExceptionalRecurrentSignals.Finite := by
  rw [spatialExceptionalRecurrentSignals_def]
  exact ((finite_singleton _).insert _).union finite_spatialExceptionalPeriodicSignals

/-- Planar ($d = 2$) finite periodic characterization of recurrent switched stability under a
common weak quadratic Lyapunov matrix `P` with `K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem forall_isRecurrentPt_isSwitchedStableAt_planar_iff
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    (∀ σ : ℕ → Fin 2, Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ → IsSwitchedStableAt S σ) ↔
      ∀ τ ∈ planarExceptionalRecurrentSignals, IsSwitchedStableAt S τ := by
  refine ⟨fun hall τ hτ ↦ ?_, fun hper σ hrec ↦ ?_⟩
  · rcases mem_planarExceptionalRecurrentSignals_iff.mp hτ with rfl | rfl | rfl | rfl <;>
      exact hall _ (isRecurrentPt_shift_one_periodicSignal _ _)
  · rcases eq_const_or_isGenericSignal_of_isRecurrentPt_fin_two hrec with rfl | rfl | hgen
    · exact hper _ (by simp)
    · exact hper _ (by simp)
    · by_cases h01 : σ = periodicSignal Nat.zero_lt_two ![0, 1]
      · exact h01 ▸ hper _ (by simp)
      · by_cases h10 : σ = periodicSignal Nat.zero_lt_two ![1, 0]
        · exact h10 ▸ hper _ (by simp)
        · exact isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt hL hK hgen hrec
            h01 h10

/-- Spatial ($d = 3$) finite periodic characterization of recurrent switched stability under a
common weak quadratic Lyapunov matrix `P` with `K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem forall_isRecurrentPt_isSwitchedStableAt_spatial_iff
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    (∀ σ : ℕ → Fin 2, Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ → IsSwitchedStableAt S σ) ↔
      ∀ τ ∈ spatialExceptionalRecurrentSignals, IsSwitchedStableAt S τ := by
  refine ⟨fun hall τ hτ ↦ ?_, fun hper σ hrec ↦ ?_⟩
  · rcases mem_spatialExceptionalRecurrentSignals_iff.mp hτ with rfl | rfl | hmem
    · exact hall _ (isRecurrentPt_shift_one_periodicSignal _ _)
    · exact hall _ (isRecurrentPt_shift_one_periodicSignal _ _)
    · rcases mem_spatialExceptionalPeriodicSignals_iff.mp hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hall _ (isRecurrentPt_shift_one_periodicSignal _ _)
  · rcases eq_const_or_isGenericSignal_of_isRecurrentPt_fin_two hrec with rfl | rfl | hgen
    · exact hper _ (mem_spatialExceptionalRecurrentSignals_iff.mpr (Or.inl rfl))
    · exact hper _ (mem_spatialExceptionalRecurrentSignals_iff.mpr (Or.inr (Or.inl rfl)))
    · by_cases hmem : σ ∈ spatialExceptionalPeriodicSignals
      · exact hper _ (mem_spatialExceptionalRecurrentSignals_iff.mpr (Or.inr (Or.inr hmem)))
      · exact isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt hL hK hgen hrec hmem

end RecurrentPeriodicTests

/-! ### 3. Computable spectral-radius criteria for absolute stability -/

section ComputableAbsoluteStability

private lemma shift_periodicSignal_eq {κ : Type*} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) (r : ℕ) :
    shift r (periodicSignal hm w) =
      periodicSignal hm (fun i : Fin m ↦ w ⟨(r + i.1) % m, Nat.mod_lt _ hm⟩) := by
  funext n; simp only [shift_apply, periodicSignal_apply]; congr 1; ext; simp [Nat.add_mod]

private lemma isSwitchedStableAt_shift_periodicSignal_iff {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : κ → Matrix ι ι ℝ} {m : ℕ} (hm : 0 < m) (w : Fin m → κ) (r : ℕ) :
    IsSwitchedStableAt S (shift r (periodicSignal hm w)) ↔
      IsSwitchedStableAt S (periodicSignal hm w) := by
  refine ⟨fun h ↦ h.of_shift, fun h ↦ ?_⟩
  have hle : r ≤ (r + 1) * m :=
    (Nat.le_add_right r 1).trans (Nat.le_mul_of_pos_right (r + 1) hm)
  have hmul : shift ((r + 1) * m - r) (shift r (periodicSignal hm w)) = periodicSignal hm w := by
    rw [← shift_add, Nat.add_sub_of_le hle]; funext k; simp [Nat.add_mod]
  exact (hmul ▸ h).of_shift

private lemma isSwitchedStableAt_const_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Fin 2 → Matrix ι ι ℝ} (k : Fin 2) :
    IsSwitchedStableAt S (periodicSignal Nat.zero_lt_one ![k]) ↔ perronRoot (S k) < 1 := by
  rw [isSwitchedStableAt_periodicSignal_iff, finWordProd_one]; rfl

private lemma isSwitchedStableAt_two_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Fin 2 → Matrix ι ι ℝ} (a b : Fin 2) :
    IsSwitchedStableAt S (periodicSignal Nat.zero_lt_two ![a, b]) ↔
      perronRoot (S a * S b) < 1 := by
  have hsh : shift 1 (periodicSignal Nat.zero_lt_two ![b, a]) =
      periodicSignal Nat.zero_lt_two ![a, b] := by
    rw [shift_periodicSignal_eq]; congr 1; ext i; fin_cases i <;> rfl
  rw [← hsh, isSwitchedStableAt_shift_periodicSignal_iff, isSwitchedStableAt_periodicSignal_iff,
    finWordProd_two]
  rfl

private lemma isSwitchedStableAt_three_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Fin 2 → Matrix ι ι ℝ} (a b c : Fin 2) :
    IsSwitchedStableAt S (periodicSignal (Nat.zero_lt_succ 2) ![a, b, c]) ↔
      perronRoot (S c * S b * S a) < 1 := by
  rw [isSwitchedStableAt_periodicSignal_iff, finWordProd_succ, finWordProd_two, ← Matrix.mul_assoc]
  rfl

private lemma isSwitchedStableAt_one_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Fin 2 → Matrix ι ι ℝ} :
    IsSwitchedStableAt S (periodicSignal Nat.zero_lt_two ![1, 0]) ↔
      perronRoot (S 0 * S 1) < 1 := by
  rw [isSwitchedStableAt_periodicSignal_iff, finWordProd_two]; rfl

/-- Planar ($d = 2$) computable absolute stability criterion via
`planarExceptionalRecurrentSignals` under a common weak quadratic Lyapunov matrix `P` with
`K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem isAbsolutelyStable_planar_iff_exceptionalRecurrent
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    IsAbsolutelyStable S ↔
      ∀ τ ∈ planarExceptionalRecurrentSignals, IsSwitchedStableAt S τ :=
  ⟨fun habs τ _ ↦ (isAbsolutelyStable_iff.mp habs) τ, fun hper ↦
    isAbsolutelyStable_of_forall_isRecurrentPt
      ((forall_isRecurrentPt_isSwitchedStableAt_planar_iff hL hK).mpr hper)⟩

/-- Planar ($d = 2$) computable spectral-radius characterization of absolute stability under a
common weak quadratic Lyapunov matrix `P` with `K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem isAbsolutelyStable_planar_of_disjoint_unitSubmodule_iff_perronRoot
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    IsAbsolutelyStable S ↔
      perronRoot (S 0) < 1 ∧ perronRoot (S 1) < 1 ∧ perronRoot (S 0 * S 1) < 1 := by
  rw [isAbsolutelyStable_planar_iff_exceptionalRecurrent hL hK]
  refine ⟨fun hall ↦ ⟨(isSwitchedStableAt_const_iff 0).mp (hall _ (by simp)),
      (isSwitchedStableAt_const_iff 1).mp (hall _ (by simp)),
      (isSwitchedStableAt_two_iff 0 1).mp (hall _ (by simp))⟩,
    fun ⟨hr0, hr1, hr01⟩ τ hτ ↦ ?_⟩
  rcases mem_planarExceptionalRecurrentSignals_iff.mp hτ with rfl | rfl | rfl | rfl
  · exact (isSwitchedStableAt_const_iff 0).mpr hr0
  · exact (isSwitchedStableAt_const_iff 1).mpr hr1
  · exact (isSwitchedStableAt_two_iff 0 1).mpr hr01
  · exact isSwitchedStableAt_one_zero_iff.mpr hr01

/-- Spatial ($d = 3$) computable absolute stability criterion via
`spatialExceptionalRecurrentSignals` under a common weak quadratic Lyapunov matrix `P` with
`K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem isAbsolutelyStable_spatial_iff_exceptionalRecurrent
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    IsAbsolutelyStable S ↔
      ∀ τ ∈ spatialExceptionalRecurrentSignals, IsSwitchedStableAt S τ :=
  ⟨fun habs τ _ ↦ (isAbsolutelyStable_iff.mp habs) τ, fun hper ↦
    isAbsolutelyStable_of_forall_isRecurrentPt
      ((forall_isRecurrentPt_isSwitchedStableAt_spatial_iff hL hK).mpr hper)⟩

/-- Spatial ($d = 3$) computable five-product spectral-radius characterization of absolute
stability under a common weak quadratic Lyapunov matrix `P` with `K_P(S 0) ⊓ K_P(S 1) = ⊥`. -/
theorem isAbsolutelyStable_spatial_of_disjoint_unitSubmodule_iff_perronRoot
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥) :
    IsAbsolutelyStable S ↔
      perronRoot (S 0) < 1 ∧ perronRoot (S 1) < 1 ∧ perronRoot (S 0 * S 1) < 1 ∧
        perronRoot (S 1 * S 1 * S 0) < 1 ∧ perronRoot (S 0 * S 0 * S 1) < 1 := by
  rw [isAbsolutelyStable_spatial_iff_exceptionalRecurrent hL hK]
  have hcyc : ∀ (r : ℕ) (a b c : Fin 2) {w : Fin 3 → Fin 2},
      shift r (periodicSignal (Nat.zero_lt_succ 2) ![a, b, c]) =
        periodicSignal (Nat.zero_lt_succ 2) w →
      (IsSwitchedStableAt S (periodicSignal (Nat.zero_lt_succ 2) w) ↔
        perronRoot (S c * S b * S a) < 1) := fun r a b c {_} h ↦ by
    rw [← h, isSwitchedStableAt_shift_periodicSignal_iff, isSwitchedStableAt_three_iff]
  refine ⟨fun hall ↦ ⟨(isSwitchedStableAt_const_iff 0).mp (hall _ (by simp)),
      (isSwitchedStableAt_const_iff 1).mp (hall _ (by simp)),
      (isSwitchedStableAt_two_iff 0 1).mp (hall _ (by simp)),
      (isSwitchedStableAt_three_iff 0 1 1).mp (hall _ (by simp)),
      (isSwitchedStableAt_three_iff 1 0 0).mp (hall _ (by simp))⟩,
    fun ⟨hr0, hr1, hr01, hr011, hr100⟩ τ hτ ↦ ?_⟩
  rcases mem_spatialExceptionalRecurrentSignals_iff.mp hτ with rfl | rfl | hmem
  · exact (isSwitchedStableAt_const_iff 0).mpr hr0
  · exact (isSwitchedStableAt_const_iff 1).mpr hr1
  · rcases mem_spatialExceptionalPeriodicSignals_iff.mp hmem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (isSwitchedStableAt_two_iff 0 1).mpr hr01
    · exact isSwitchedStableAt_one_zero_iff.mpr hr01
    · exact (isSwitchedStableAt_three_iff 0 1 1).mpr hr011
    · exact (hcyc 1 0 1 1
        (by rw [shift_periodicSignal_eq]; congr 1; ext i; fin_cases i <;> rfl)).mpr hr011
    · exact (hcyc 2 0 1 1
        (by rw [shift_periodicSignal_eq]; congr 1; ext i; fin_cases i <;> rfl)).mpr hr011
    · exact (isSwitchedStableAt_three_iff 1 0 0).mpr hr100
    · exact (hcyc 1 1 0 0
        (by rw [shift_periodicSignal_eq]; congr 1; ext i; fin_cases i <;> rfl)).mpr hr100
    · exact (hcyc 2 1 0 0
        (by rw [shift_periodicSignal_eq]; congr 1; ext i; fin_cases i <;> rfl)).mpr hr100

end ComputableAbsoluteStability

end Papers.arxiv_1108_0239
