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
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.BergerWang
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Papers.arxiv_1108_0239.NonchaoticSignals
import Papers.arxiv_1108_0239.RecurrentAndPlanarSplitting

/-!
# Absolute Stability, Almost-Sure Ergodic Stability, and Spectral Finiteness for Matrix Pairs

Formalization of Section 1.5, Section 5, and Section 7 of Xiongping Dai, Yu Huang, and Mingqing
Xiao, *"Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched
Systems"* (`arXiv:1108.0239v1`), establishing decidable finite-word spectral-radius criteria for
absolute stability and the spectral finiteness property of pairs of $2 \times 2$ and $3 \times 3$
real matrices sharing a common weak quadratic Lyapunov matrix $P > 0$:

1. **Planar absolute stability** (`isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one`,
   `isAbsolutelyStable_planar_pair_iff_words_one_two`,
   `daiHuangXiaoWeakLyapunovConjectureAt_two`): a planar pair
   $\mathcal{S} = \{S_0, S_1\} \subset M_2(\mathbb{R})$ admitting a common weak quadratic Lyapunov
   matrix $P$ is absolutely stable if and only if $\rho(S_0) < 1$, $\rho(S_1) < 1$, and
   $\rho(S_0 S_1) < 1$ (equivalently, $\rho(A) < 1$ for all words of lengths $\ell \in \{1, 2\}$).
2. **Ergodic almost-sure stability on $\mathbb{R}^2$**
   (`ae_isSwitchedStableAt_of_ergodic_fin_two`,
   `ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one`): if $\rho(S_0) < 1$ and
   $\rho(S_1) < 1$ for a planar weak-Lyapunov pair, then $\mathcal{S}$ is switched-stable for
   $\mu$-almost every signal under any shift-ergodic probability measure $\mu$ assigning measure $0$
   (equivalently, measure $\ne 1$) to the period-$2$ alternating orbit
   $\{(0, 1, 0, 1, \dots), (1, 0, 1, 0, \dots)\}$.
3. **Spatial ($3 \times 3$) absolute stability**
   (`isAbsolutelyStable_spatial_pair_iff_words`,
   `isAbsolutelyStable_spatial_pair_iff_conditions`,
   `daiHuangXiaoWeakLyapunovConjectureAt_three`): a pair
   $\mathcal{S} = \{S_0, S_1\} \subset M_3(\mathbb{R})$ admitting a common weak quadratic Lyapunov
   matrix $P$ is absolutely stable if and only if $\rho(A) < 1$ for all words of lengths
   $\ell \in \{1, 2, 3, 4, 5, 6, 8\}$ (skipping length $7$).
4. **Spectral finiteness corollaries and higher-dimensional conjecture equivalence**
   (`max_perronRoot_planar_pair_eq_one`, `hasSpectralFiniteness_planar_pair`,
   `exists_word_spatial_pair_perronRoot_eq_one`, `sup_perronRoot_spatial_pair_eq_one`,
   `hasSpectralFiniteness_spatial_pair`, `daiHuangXiaoWeakLyapunovConjecture_paper_equiv`,
   `daiHuangXiaoWeakLyapunovConjecture_iff_spectralFiniteness`).

## Main declarations

* `Papers.arxiv_1108_0239.isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_planar_pair_iff_words_one_two`,
  `Papers.arxiv_1108_0239.daiHuangXiaoWeakLyapunovConjectureAt_two`.
* `Papers.arxiv_1108_0239.ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one`,
  `Papers.arxiv_1108_0239.ae_isSwitchedStableAt_of_ergodic_fin_two`.
* `Papers.arxiv_1108_0239.isAbsolutelyStable_spatial_pair_iff_words`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_spatial_pair_iff_conditions`,
  `Papers.arxiv_1108_0239.daiHuangXiaoWeakLyapunovConjectureAt_three`.
* `Papers.arxiv_1108_0239.max_perronRoot_planar_pair_eq_one`,
  `Papers.arxiv_1108_0239.hasSpectralFiniteness_planar_pair`,
  `Papers.arxiv_1108_0239.exists_word_spatial_pair_perronRoot_eq_one`,
  `Papers.arxiv_1108_0239.sup_perronRoot_spatial_pair_eq_one`,
  `Papers.arxiv_1108_0239.hasSpectralFiniteness_spatial_pair`.
* `Papers.arxiv_1108_0239.daiHuangXiaoWeakLyapunovConjecture_paper_equiv`,
  `Papers.arxiv_1108_0239.daiHuangXiaoWeakLyapunovConjecture_iff_spectralFiniteness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`):
* Section 1.5, Theorem C (line 317) and Section 5, Theorem 5.1 (line 1111):
  `isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one`,
  `isAbsolutelyStable_planar_pair_iff_words_one_two`,
  `daiHuangXiaoWeakLyapunovConjectureAt_two`.
* Section 5, Lemma 5.2 (line 1136): formalized in
  `PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.WeakLyapunov` as
  `Matrix.posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one` and
  `Matrix.lyapunovOpNorm_pow_card_lt_one_of_posSemidef_of_perronRoot_lt_one`.
* Section 5, Corollary 5.3 (lines 1146--1174):
  `ae_isSwitchedStableAt_of_ergodic_fin_two`,
  `ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one`.
* Section 1.5, Theorem D (line 321) and Section 5, Theorem 5.4 (lines 1180--1203):
  `isAbsolutelyStable_spatial_pair_iff_words`,
  `isAbsolutelyStable_spatial_pair_iff_conditions`,
  `daiHuangXiaoWeakLyapunovConjectureAt_three`.
* Section 1.5, spectral finiteness Corollary (lines 339--346):
  `max_perronRoot_planar_pair_eq_one`,
  `hasSpectralFiniteness_planar_pair`,
  `exists_word_spatial_pair_perronRoot_eq_one`,
  `sup_perronRoot_spatial_pair_eq_one`,
  `hasSpectralFiniteness_spatial_pair`.
* Section 7, Conjecture (lines 1482--1484):
  `daiHuangXiaoWeakLyapunovConjecture_paper_equiv`,
  `daiHuangXiaoWeakLyapunovConjecture_iff_spectralFiniteness`.
-/

public section

namespace Papers.arxiv_1108_0239

open Filter Set Matrix
open scoped Matrix Topology NNReal ENNReal

/-! ### 1. Private spectral, invariant-subspace, and alternating-signal helpers -/

section PrivateHelpers

private lemma perronRoot_mul_comm {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) : perronRoot (A * B) = perronRoot (B * A) := by
  classical
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hchar : ((A * B).map Complex.ofReal).charpoly = ((B * A).map Complex.ofReal).charpoly := by
    change (φ (A * B)).charpoly = (φ (B * A)).charpoly
    rw [map_mul, map_mul, Matrix.charpoly_mul_comm]
  have hspec : spectrum ℂ ((A * B).map Complex.ofReal) =
      spectrum ℂ ((B * A).map Complex.ofReal) := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar]
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    hspec]

private lemma perronRoot_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    perronRoot (A ^ 2) = perronRoot A ^ 2 := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius]
  have hmap : (A ^ 2).map Complex.ofReal = (A.map Complex.ofReal) ^ 2 :=
    map_pow Complex.ofRealHom.mapMatrix A 2
  rw [hmap, gelfandRadius_pow_of_ne_zero _ two_ne_zero]

private lemma finWordProd_pair_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Fin 2 → Matrix ι ι ℝ) : finWordProd S ![1, 0] = S 0 * S 1 :=
  finWordProd_two S ![1, 0]

private lemma abs_le_perronRoot_of_mulVec_eq_smul {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {v : ι → ℝ} {c : ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v = c • v) :
    |c| ≤ perronRoot M := by
  classical
  have hvC : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    intro h0; apply hv; ext i; exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  have hspec : (c : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun i ↦ (v i : ℂ), hvC, ?_⟩
    ext i
    simpa [mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMv i)
  have hle : (‖(c : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (perronRoot M) := by
    rw [spectralRadius_map_ofReal_eq_ofReal_perronRoot, spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (c : ℂ) hspec le_rfl
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
    ENNReal.toReal_ofReal (perronRoot_nonneg M)] at htr

private lemma perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P A : Matrix ι ι ℝ} (hP : P.PosDef) (hPA : (P - Aᵀ * P * A).PosSemidef)
    (hne : hP.lyapunovUnitSubmodule hPA ≠ ⊥)
    (hinv : ∀ x ∈ hP.lyapunovUnitSubmodule hPA, A *ᵥ x ∈ hP.lyapunovUnitSubmodule hPA) :
    perronRoot A = 1 := by
  have hle1 : lyapunovOpNorm P A ≤ 1 := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp hPA
  have hnot_lt : ¬ lyapunovOpNorm P A < 1 :=
    fun hlt ↦ hne ((hP.lyapunovUnitSubmodule_eq_bot_iff hPA).mpr hlt)
  have hnorm : lyapunovOpNorm P A = 1 := le_antisymm hle1 (not_lt.mp hnot_lt)
  have heq := hP.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule hPA hnorm
  exact perronRoot_eq_one_of_mapsTo_lyapunovNormAttainingSubmodule hP hnorm (heq ▸ hinv)

private lemma finrank_lyapunovUnitSubmodule_le_pred {d : ℕ} (hd : 1 ≤ d)
    {P A : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) (hPA : (P - Aᵀ * P * A).PosSemidef)
    (hρ : perronRoot A < 1) :
    Module.finrank ℝ (hP.lyapunovUnitSubmodule hPA) ≤ d - 1 := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hle : Module.finrank ℝ (hP.lyapunovUnitSubmodule hPA) ≤ d :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  refine Nat.le_sub_one_of_lt (lt_of_le_of_ne hle fun heq ↦ ?_)
  have htop : hP.lyapunovUnitSubmodule hPA = ⊤ :=
    Submodule.eq_top_of_finrank_eq (heq.trans (Module.finrank_fin_fun ℝ).symm)
  have hne : hP.lyapunovUnitSubmodule hPA ≠ ⊥ := by rw [htop]; exact top_ne_bot
  have h1 := perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule hP hPA hne
    (fun x _ ↦ by rw [htop]; trivial)
  linarith

private lemma isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ)
    (hbot : switchedCentralSubmodule S P hL σ = ⊥) :
    IsSwitchedStableAt S σ := by
  have hEs_top : switchedStableSubmodule S σ = ⊤ := by
    simpa [hbot] using (isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec).sup_eq_top
  rw [isSwitchedStableAt_iff_forall_mulVec]
  intro x
  exact (mem_switchedStableSubmodule_iff.mp (by rw [hEs_top]; trivial))

private lemma isNonchaoticSignal_of_not_isGenericSignal_fin_two {σ : ℕ → Fin 2}
    (hnot : ¬ IsGenericSignal σ) :
    IsNonchaoticSignal σ := by
  rw [isGenericSignal_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk_fin⟩ := hnot
  obtain ⟨N, hN⟩ := hk_fin.bddAbove
  refine isNonchaoticSignal_of_eventually_const (k := 1 - k) ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hne : σ n ≠ k := fun heq ↦ by have hle : n ≤ N := hN heq; omega
  generalize σ n = x at hne ⊢
  fin_cases k <;> fin_cases x <;> tauto

private lemma eq_periodicSignal_of_forall_ne_succ_fin_two {τ : ℕ → Fin 2}
    (halt : ∀ m : ℕ, τ m ≠ τ (m + 1)) :
    τ = SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![0, 1] ∨
      τ = SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![1, 0] := by
  have hstep : ∀ m : ℕ, τ (m + 1) = 1 - τ m := fun m ↦ by
    have hne := halt m
    generalize τ m = a, τ (m + 1) = b at hne ⊢
    fin_cases a <;> fin_cases b <;> tauto
  have htwo : ∀ m : ℕ, τ m = if m % 2 = 0 then τ 0 else 1 - τ 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hstep m, ih]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
      · have hm1 : (m + 1) % 2 = 1 := by omega
        simp [hmod, hm1]
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hmod, hm1, one_ne_zero, ↓reduceIte]
        generalize τ 0 = a; fin_cases a <;> rfl
  rcases (by generalize τ 0 = a; fin_cases a <;> tauto : τ 0 = 0 ∨ τ 0 = 1) with h0 | h0
  · left; ext m; rw [htwo m, h0, SymbolicDynamics.FullShift.periodicSignal_apply]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod]
  · right; ext m; rw [htwo m, h0, SymbolicDynamics.FullShift.periodicSignal_apply]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod]

private lemma isSwitchedStableAt_of_forall_ne_succ_fin_two {d : ℕ} (hd : 1 ≤ d)
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} (h01 : perronRoot (S 0 * S 1) < 1)
    {τ : ℕ → Fin 2} (halt : ∀ m : ℕ, τ m ≠ τ (m + 1)) :
    IsSwitchedStableAt S τ := by
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases eq_periodicSignal_of_forall_ne_succ_fin_two halt with rfl | rfl
  · rw [isSwitchedStableAt_periodicSignal_iff, finWordProd_two]
    change perronRoot (S 1 * S 0) < 1; rwa [perronRoot_mul_comm]
  · rw [isSwitchedStableAt_periodicSignal_iff, finWordProd_two]; exact h01

private lemma continuous_shift_one_fin_two :
    Continuous (SymbolicDynamics.FullShift.shift (1 : ℕ) : (ℕ → Fin 2) → (ℕ → Fin 2)) :=
  continuous_pi fun n ↦ continuous_apply (1 + n)

private lemma isRecurrentPt_shift_fin_two {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ) (n : ℕ) :
    Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ))
      (SymbolicDynamics.FullShift.shift n σ) := by
  induction n with
  | zero => simpa using hrec
  | succ n ih =>
    have h1 := ih.map continuous_shift_one_fin_two
    rwa [← SymbolicDynamics.FullShift.shift_add] at h1

private lemma switchedCentralSubmodule_le_lyapunovUnitSubmodule {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) (τ : ℕ → Fin 2) :
    switchedCentralSubmodule S P hL τ ≤
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 (τ 0)) := by
  intro x hx
  rw [mem_lyapunovUnitSubmodule_iff, ← switchedProd_one S τ]
  exact (mem_switchedCentralSubmodule_iff hL).mp hx 1

private lemma finrank_switchedCentralSubmodule_shift {d : ℕ}
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P) {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ) (n : ℕ) :
    Module.finrank ℝ (switchedCentralSubmodule S P hL (SymbolicDynamics.FullShift.shift n σ)) =
      Module.finrank ℝ (switchedCentralSubmodule S P hL σ) := by
  induction n with
  | zero => rw [SymbolicDynamics.FullShift.shift_zero]
  | succ n ih =>
    set τ := SymbolicDynamics.FullShift.shift n σ
    have hmap := map_switchedCentralSubmodule_eq_shift_one hL (isRecurrentPt_shift_fin_two hrec n)
    rw [← SymbolicDynamics.FullShift.shift_add] at hmap
    rw [← hmap]
    set U := switchedCentralSubmodule S P hL τ
    have hinj : Function.Injective ((S (τ 0)).mulVecLin.domRestrict U) := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : S (τ 0) *ᵥ x = S (τ 0) *ᵥ y := hxy
      have hnorm := (mem_switchedCentralSubmodule_iff hL).mp (U.sub_mem hx hy) 1
      rw [switchedProd_one, mulVec_sub, sub_eq_zero.mpr hxy', lyapunovVecNorm_zero] at hnorm
      exact Subtype.ext (sub_eq_zero.mp
        ((lyapunovVecNorm_eq_zero_iff_of_posDef (isCommonWeakLyapunov_iff.mp hL).1).mp
          hnorm.symm))
    have hrange : LinearMap.range ((S (τ 0)).mulVecLin.domRestrict U) =
        Submodule.map (S (τ 0)).mulVecLin U := by ext; simp
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, ih]

private lemma finrank_switchedCentralSubmodule_ne_pred {d : ℕ} (hd : 2 ≤ d)
    {S : Fin 2 → Matrix (Fin d) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}
    (hL : IsCommonWeakLyapunov S P)
    (hmode : ∀ k : Fin 2, perronRoot (S k) < 1) (h01 : perronRoot (S 0 * S 1) < 1)
    {σ : ℕ → Fin 2}
    (hrec : Dynamics.IsRecurrentPt (SymbolicDynamics.FullShift.shift (1 : ℕ)) σ) :
    Module.finrank ℝ (switchedCentralSubmodule S P hL σ) ≠ d - 1 := by
  intro hdim
  obtain ⟨hP, hPS⟩ := isCommonWeakLyapunov_iff.mp hL
  have heq_unit : ∀ n : ℕ,
      switchedCentralSubmodule S P hL (SymbolicDynamics.FullShift.shift n σ) =
        hP.lyapunovUnitSubmodule (hPS (σ n)) := fun n ↦ by
    have hle := switchedCentralSubmodule_le_lyapunovUnitSubmodule hL
      (SymbolicDynamics.FullShift.shift n σ)
    have h0 : SymbolicDynamics.FullShift.shift n σ 0 = σ n := by simp
    rw [h0] at hle
    have hfr_le := finrank_lyapunovUnitSubmodule_le_pred (by omega) hP (hPS (σ n)) (hmode (σ n))
    have hfr_eq : Module.finrank ℝ
        (switchedCentralSubmodule S P hL (SymbolicDynamics.FullShift.shift n σ)) = d - 1 :=
      (finrank_switchedCentralSubmodule_shift hL hrec n).trans hdim
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hfr_le.trans_eq hfr_eq.symm))
  have halt : ∀ n : ℕ, σ n ≠ σ (n + 1) := fun n hsame ↦ by
    set k := σ n
    have hmap := map_switchedCentralSubmodule_eq_shift_one hL (isRecurrentPt_shift_fin_two hrec n)
    rw [← SymbolicDynamics.FullShift.shift_add,
      show SymbolicDynamics.FullShift.shift n σ 0 = k by simp [k],
      heq_unit n, heq_unit (n + 1), ← hsame] at hmap
    have hne : hP.lyapunovUnitSubmodule (hPS k) ≠ ⊥ := fun hbot ↦ by
      have h0 : Module.finrank ℝ
          (switchedCentralSubmodule S P hL (SymbolicDynamics.FullShift.shift n σ)) = 0 := by
        rw [heq_unit n, hbot, finrank_bot]
      rw [finrank_switchedCentralSubmodule_shift hL hrec n, hdim] at h0; omega
    have hinv : ∀ x ∈ hP.lyapunovUnitSubmodule (hPS k),
        S k *ᵥ x ∈ hP.lyapunovUnitSubmodule (hPS k) :=
      fun x hx ↦ hmap ▸ ⟨x, hx, rfl⟩
    linarith [hmode k, perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule hP (hPS k) hne hinv]
  have hstab := isSwitchedStableAt_of_forall_ne_succ_fin_two (by omega) h01 halt
  have hEs_top : switchedStableSubmodule S σ = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    exact mem_switchedStableSubmodule_iff.mpr (isSwitchedStableAt_iff_forall_mulVec.mp hstab x)
  have hEc_bot : switchedCentralSubmodule S P hL σ = ⊥ := by
    have hdisj := (isCompl_switchedStableSubmodule_switchedCentralSubmodule hL hrec).disjoint
    simpa [hEs_top] using hdisj.eq_bot
  rw [hEc_bot, finrank_bot] at hdim
  omega

end PrivateHelpers

/-! ### 2. Planar absolute stability criteria ($d = 2$) -/

/-- A planar matrix pair `S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` admitting a common weak quadratic
Lyapunov matrix `P` is absolutely stable if and only if `perronRoot (S 0) < 1`,
`perronRoot (S 1) < 1`, and `perronRoot (S 0 * S 1) < 1`. -/
theorem isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) :
    IsAbsolutelyStable S ↔
      perronRoot (S 0) < 1 ∧ perronRoot (S 1) < 1 ∧ perronRoot (S 0 * S 1) < 1 := by
  constructor
  · intro habs
    have hper := isPeriodicallySwitchedStable_iff.mp habs.isPeriodicallySwitchedStable
    refine ⟨?_, ?_, ?_⟩
    · simpa [finWordProd_one] using hper le_rfl ![0]
    · simpa [finWordProd_one] using hper le_rfl ![1]
    · simpa only [finWordProd_pair_one_zero] using hper (by omega : 1 ≤ 2) ![1, 0]
  · rintro ⟨h0, h1, h01⟩
    have hmode : ∀ k : Fin 2, perronRoot (S k) < 1 := fun k ↦ by fin_cases k <;> assumption
    refine isAbsolutelyStable_of_forall_isRecurrentPt fun σ hrec ↦ ?_
    by_cases hgen : IsGenericSignal σ
    · have hle1 : Module.finrank ℝ (switchedCentralSubmodule S P hL σ) ≤ 1 :=
        (Submodule.finrank_mono (switchedCentralSubmodule_le_lyapunovUnitSubmodule hL σ)).trans
          (finrank_lyapunovUnitSubmodule_le_pred (by omega)
            (isCommonWeakLyapunov_iff.mp hL).1 ((isCommonWeakLyapunov_iff.mp hL).2 (σ 0))
            (hmode (σ 0)))
      have hne1 := finrank_switchedCentralSubmodule_ne_pred (by omega) hL hmode h01 hrec
      have h0_rk : Module.finrank ℝ (switchedCentralSubmodule S P hL σ) = 0 := by omega
      exact isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot hL hrec
        (Submodule.finrank_eq_zero.mp h0_rk)
    · exact isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal hL hmode
        (isNonchaoticSignal_of_not_isGenericSignal_fin_two hgen)

/-- Finite-word planar absolute stability criterion: a planar matrix pair
`S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` admitting a common weak quadratic Lyapunov matrix `P` is
absolutely stable if and only if `perronRoot (finWordProd S w) < 1` for every finite word `w` of
length `l ∈ {1, 2}`. -/
theorem isAbsolutelyStable_planar_pair_iff_words_one_two
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) :
    IsAbsolutelyStable S ↔
      ∀ l ∈ ({1, 2} : Set ℕ), ∀ w : Fin l → Fin 2, perronRoot (finWordProd S w) < 1 := by
  refine ⟨fun habs l hl w ↦ ?_, fun hwords ↦ ?_⟩
  · have hl1 : 1 ≤ l := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl; omega
    exact isPeriodicallySwitchedStable_iff.mp habs.isPeriodicallySwitchedStable hl1 w
  · rw [isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one hL]
    refine ⟨?_, ?_, ?_⟩
    · simpa [finWordProd_one] using hwords 1 (by simp) ![0]
    · simpa [finWordProd_one] using hwords 1 (by simp) ![1]
    · simpa only [finWordProd_pair_one_zero] using hwords 2 (by simp) ![1, 0]

/-- Unconditional validity of `Matrix.DaiHuangXiaoWeakLyapunovConjectureAt 2`: every periodically
switched-stable pair `S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` admitting a common weak quadratic
Lyapunov matrix is absolutely stable. -/
theorem daiHuangXiaoWeakLyapunovConjectureAt_two :
    DaiHuangXiaoWeakLyapunovConjectureAt 2 := by
  rw [daiHuangXiaoWeakLyapunovConjectureAt_iff]
  intro S hW hper
  obtain ⟨P, hL⟩ := hasCommonWeakLyapunov_iff.mp hW
  rw [isAbsolutelyStable_planar_pair_iff_words_one_two hL]
  intro l hl w
  have hl1 : 1 ≤ l := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl; omega
  exact isPeriodicallySwitchedStable_iff.mp hper hl1 w

/-! ### 3. Almost-sure stability of planar weak-Lyapunov pairs under ergodic switching -/

section ErgodicPlanarStability

private lemma isSwitchedStableAt_of_not_eventually_alternating_fin_two
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) (h0 : perronRoot (S 0) < 1) (h1 : perronRoot (S 1) < 1)
    {σ : ℕ → Fin 2}
    (hnot_alt : ∀ N : ℕ, SymbolicDynamics.FullShift.shift N σ ∉
      ({SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![0, 1],
        SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![1, 0]} : Set (ℕ → Fin 2))) :
    IsSwitchedStableAt S σ := by
  obtain ⟨hP, hPS⟩ := isCommonWeakLyapunov_iff.mp hL
  have hrep_inf : {n : ℕ | σ n = σ (n + 1)}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have halt : ∀ m : ℕ, SymbolicDynamics.FullShift.shift (N + 1) σ m ≠
        SymbolicDynamics.FullShift.shift (N + 1) σ (m + 1) := fun m heq ↦ by
      simp only [SymbolicDynamics.FullShift.shift_apply] at heq
      have heq' : σ (N + 1 + m) = σ (N + 1 + m + 1) := by rwa [← add_assoc] at heq
      have hle : N + 1 + m ≤ N := hN heq'
      omega
    exact hnot_alt (N + 1) (by
      rcases eq_periodicSignal_of_forall_ne_succ_fin_two halt with h | h <;> simp [h])
  have hunion : {n : ℕ | σ n = σ (n + 1)} =
      {n : ℕ | σ n = 0 ∧ σ (n + 1) = 0} ∪ {n : ℕ | σ n = 1 ∧ σ (n + 1) = 1} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_union]
    generalize σ n = a, σ (n + 1) = b
    fin_cases a <;> fin_cases b <;> tauto
  rw [hunion, Set.infinite_union] at hrep_inf
  have hex_k : ∃ k : Fin 2, {n : ℕ | σ n = k ∧ σ (n + 1) = k}.Infinite := by
    rcases hrep_inf with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨k, hk_inf⟩ := hex_k
  have hρk : perronRoot (S k) < 1 := by fin_cases k <;> assumption
  let q : ℝ := lyapunovOpNorm P ((S k) ^ 2)
  have hq_nn : 0 ≤ q := lyapunovOpNorm_nonneg P _
  have hq_lt : q < 1 := by
    simpa [q] using
      lyapunovOpNorm_pow_card_lt_one_of_posSemidef_of_perronRoot_lt_one hP (hPS k) hρk
  have hblocks : ∀ r : ℕ, ∃ T : ℕ, lyapunovOpNorm P (switchedProd S σ T) ≤ q ^ r := by
    intro r
    induction r with
    | zero => exact ⟨0, by rw [switchedProd_zero, pow_zero, lyapunovOpNorm_id hP]⟩
    | succ r ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨n, ⟨hn0, hn1⟩, hn_gt⟩ := hk_inf.exists_gt T
      refine ⟨n + 2, ?_⟩
      have hsplit : n + 2 = 2 + ((n - T) + T) := by omega
      have hsh : (n - T) + T = n := by omega
      have htwo : switchedProd S (SymbolicDynamics.FullShift.shift n σ) 2 = (S k) ^ 2 := by
        rw [switchedProd_succ, switchedProd_succ, switchedProd_zero, mul_one,
          SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
          add_zero, hn0, hn1, sq]
      rw [hsplit, switchedProd_add, hsh, htwo]
      have hmid : switchedProd S σ n =
          switchedProd S (SymbolicDynamics.FullShift.shift T σ) (n - T) * switchedProd S σ T := by
        conv_lhs => rw [← hsh]
        exact switchedProd_add S σ (n - T) T
      rw [hmid]
      have h1_le := hL.lyapunovOpNorm_switchedProd_le_one
        (SymbolicDynamics.FullShift.shift T σ) (n - T)
      have hsub1 := lyapunovOpNorm_mul_le hP ((S k) ^ 2)
        (switchedProd S (SymbolicDynamics.FullShift.shift T σ) (n - T) * switchedProd S σ T)
      have hsub2 := lyapunovOpNorm_mul_le hP
        (switchedProd S (SymbolicDynamics.FullShift.shift T σ) (n - T)) (switchedProd S σ T)
      calc lyapunovOpNorm P _
          ≤ q * (lyapunovOpNorm P
              (switchedProd S (SymbolicDynamics.FullShift.shift T σ) (n - T)) *
              lyapunovOpNorm P (switchedProd S σ T)) :=
            hsub1.trans (mul_le_mul_of_nonneg_left hsub2 hq_nn)
        _ ≤ q * (1 * q ^ r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h1_le hT (lyapunovOpNorm_nonneg P _) zero_le_one) hq_nn
        _ = q ^ (r + 1) := by rw [one_mul, pow_succ']
  rw [isSwitchedStableAt_iff,
    hP.posSemidef.toLyapunovSeminorm.tendsto_zero_iff_matrixOpNorm_tendsto_zero
      hP.eq_zero_of_toLyapunovSeminorm_eq_zero,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_lt⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).eventually (gt_mem_nhds hε)).exists
  obtain ⟨T, hT⟩ := hblocks r
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [hP.posSemidef.matrixOpNorm_eq_lyapunovOpNorm, Real.dist_eq, sub_zero,
    abs_of_nonneg (lyapunovOpNorm_nonneg P _)]
  have hsplit : t = (t - T) + T := by omega
  have hle : lyapunovOpNorm P (switchedProd S σ t) ≤ q ^ r := by
    conv_lhs => rw [hsplit]
    rw [switchedProd_add]
    exact (lyapunovOpNorm_mul_le hP _ _).trans
      ((mul_le_mul (hL.lyapunovOpNorm_switchedProd_le_one _ _) hT
        (lyapunovOpNorm_nonneg P _) zero_le_one).trans_eq (one_mul _))
  exact hle.trans_lt hr_lt

private lemma shift_one_periodicSignal_pair (u v : Fin 2) :
    SymbolicDynamics.FullShift.shift 1
        (SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![u, v]) =
      SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![v, u] := by
  ext n
  simp only [SymbolicDynamics.FullShift.shift_apply,
    SymbolicDynamics.FullShift.periodicSignal_apply]
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · have h1 : (1 + n) % 2 = 1 := by omega
    simp [hmod, h1]
  · have h1 : (1 + n) % 2 = 0 := by omega
    simp [hmod, h1]

/-- Ergodic almost-sure stability up to the unique alternating periodic orbit: if a planar pair
`S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` admits a common weak quadratic Lyapunov matrix `P` and
satisfies `perronRoot (S 0) < 1` and `perronRoot (S 1) < 1`, then for any shift-ergodic probability
measure `μ` on `ℕ → Fin 2` not supported exclusively on the period-`2` alternating orbit
`{periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0]}` (`μ ... ≠ 1`),
`S` is switched-stable at `μ`-almost every signal `σ`. -/
theorem ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) (h0 : perronRoot (S 0) < 1) (h1 : perronRoot (S 1) < 1)
    {μ : MeasureTheory.Measure (ℕ → Fin 2)} [MeasureTheory.IsProbabilityMeasure μ]
    (herg : Ergodic (SymbolicDynamics.FullShift.shift (1 : ℕ)) μ)
    (hμ_alt : μ {SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![0, 1],
      SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![1, 0]} ≠ 1) :
    ∀ᵐ σ ∂μ, IsSwitchedStableAt S σ := by
  set E_alt : Set (ℕ → Fin 2) :=
    {SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![0, 1],
      SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![1, 0]}
  have hE_meas : MeasurableSet E_alt := ((Set.finite_singleton _).insert _).measurableSet
  have hE_sub : E_alt ⊆ SymbolicDynamics.FullShift.shift (1 : ℕ) ⁻¹' E_alt := by
    rintro σ (rfl | rfl)
    · change SymbolicDynamics.FullShift.shift 1 _ ∈ E_alt
      rw [shift_one_periodicSignal_pair]; exact Or.inr rfl
    · change SymbolicDynamics.FullShift.shift 1 _ ∈ E_alt
      rw [shift_one_periodicSignal_pair]; exact Or.inl rfl
  have hpre_eq : μ (SymbolicDynamics.FullShift.shift (1 : ℕ) ⁻¹' E_alt) = μ E_alt :=
    herg.measure_preimage hE_meas.nullMeasurableSet
  have hdiff_zero : μ ((SymbolicDynamics.FullShift.shift (1 : ℕ) ⁻¹' E_alt) \ E_alt) = 0 := by
    rw [MeasureTheory.measure_sdiff hE_sub hE_meas.nullMeasurableSet
      (MeasureTheory.measure_ne_top μ _), hpre_eq, tsub_self]
  have hae_eq :
      (SymbolicDynamics.FullShift.shift (1 : ℕ) ⁻¹' E_alt : Set (ℕ → Fin 2)) =ᵐ[μ] E_alt :=
    MeasureTheory.ae_eq_set.mpr
      ⟨hdiff_zero, by rw [Set.sdiff_eq_empty.mpr hE_sub, MeasureTheory.measure_empty]⟩
  have hμ0 : μ E_alt = 0 :=
    (herg.prob_eq_zero_or_one hE_meas.nullMeasurableSet hae_eq).resolve_right hμ_alt
  let B : Set (ℕ → Fin 2) := ⋃ N : ℕ, (SymbolicDynamics.FullShift.shift (1 : ℕ))^[N] ⁻¹' E_alt
  have hB_zero : μ B = 0 :=
    MeasureTheory.measure_iUnion_null fun N ↦
      (herg.toMeasurePreserving.iterate N).preimage_null hμ0
  have hae_notB : ∀ᵐ σ ∂μ, σ ∉ B := MeasureTheory.ae_iff.mpr (by simpa using hB_zero)
  filter_upwards [hae_notB] with σ hσ
  refine isSwitchedStableAt_of_not_eventually_alternating_fin_two hL h0 h1 fun N hN ↦ hσ ?_
  exact Set.mem_iUnion.mpr
    ⟨N, by rwa [Set.mem_preimage, SymbolicDynamics.FullShift.shift_one_iterate]⟩

/-- Almost-sure stability of a planar weak-Lyapunov matrix pair under ergodic switching: if
`S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` admits a common weak quadratic Lyapunov matrix `P` and
satisfies `perronRoot (S 0) < 1` and `perronRoot (S 1) < 1`, then for any shift-ergodic probability
measure `μ` on `ℕ → Fin 2` assigning measure `0` to the alternating periodic pair
`{periodicSignal Nat.zero_lt_two ![0, 1], periodicSignal Nat.zero_lt_two ![1, 0]}`, `S` is
switched-stable for `μ`-almost every signal `σ`. -/
theorem ae_isSwitchedStableAt_of_ergodic_fin_two
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) (h0 : perronRoot (S 0) < 1) (h1 : perronRoot (S 1) < 1)
    {μ : MeasureTheory.Measure (ℕ → Fin 2)} [MeasureTheory.IsProbabilityMeasure μ]
    (herg : Ergodic (SymbolicDynamics.FullShift.shift (1 : ℕ)) μ)
    (hμ_alt : μ {SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![0, 1],
      SymbolicDynamics.FullShift.periodicSignal Nat.zero_lt_two ![1, 0]} = 0) :
    ∀ᵐ σ ∂μ, IsSwitchedStableAt S σ :=
  ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one hL h0 h1 herg
    (by rw [hμ_alt]; exact zero_ne_one)

end ErgodicPlanarStability

/-! ### 4. Spatial ($d = 3$) absolute stability criteria and word pruning -/

section SpatialAbsoluteStability

private def revPrefix (σ : ℕ → Fin 2) : ℕ → List Bool
  | 0 => []
  | n + 1 => (σ n == 1) :: revPrefix σ n

private lemma length_revPrefix (σ : ℕ → Fin 2) (n : ℕ) : (revPrefix σ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [revPrefix, ih]

private lemma getElem?_revPrefix (σ : ℕ → Fin 2) (d k : ℕ) :
    (revPrefix σ (d + 1 + k))[k]? = some (σ d == 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, revPrefix, List.getElem?_cons_succ]
    exact ih

private def hasTripleHead (u : List Bool) : Bool :=
  match u[2]?, u[1]?, u[0]? with
  | some b0, some b1, some b2 => (b0 == b1) && (b1 == b2)
  | _, _, _ => false

private def hasAltSixHead (u : List Bool) : Bool :=
  match u[5]?, u[4]?, u[3]?, u[2]?, u[1]?, u[0]? with
  | some a0, some a1, some a2, some a3, some a4, some a5 =>
      (a0 != a1) && (a2 == a0) && (a3 == a1) && (a4 == a0) && (a5 == a1)
  | _, _, _, _, _, _ => false

private def hasDoubleGapHead (L : ℕ) (u : List Bool) : Bool :=
  match u[L + 1]?, u[L]?, u[1]?, u[0]? with
  | some x0, some x1, some x2, some x3 => (x0 == x1) && (x0 == x2) && (x0 == x3)
  | _, _, _, _ => false

private def isAllowedRevPrefix (u : List Bool) : Bool :=
  !hasTripleHead u && !hasAltSixHead u &&
    !hasDoubleGapHead 3 u && !hasDoubleGapHead 4 u &&
    !hasDoubleGapHead 5 u && !hasDoubleGapHead 6 u && !hasDoubleGapHead 8 u

private def aliveRev : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => ((aliveRev n).flatMap fun w ↦ [false :: w, true :: w]).filter isAllowedRevPrefix

private lemma fin_two_eq_of_beq_one_eq {a b : Fin 2} (h : (a == 1) = (b == 1)) : a = b := by
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

private lemma fin_two_ne_of_beq_one_ne {a b : Fin 2} (h : (a == 1) ≠ (b == 1)) : a ≠ b :=
  fun hab ↦ h (congrArg (· == 1) hab)

private lemma span_pair_eq_lyapunovUnitSubmodule_of_not_mem_span_singleton
    {P A : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) (hPA : (P - Aᵀ * P * A).PosSemidef)
    (hρ : perronRoot A < 1) {u w : Fin 3 → ℝ} (hu_ne : u ≠ 0)
    (hu_mem : u ∈ hP.lyapunovUnitSubmodule hPA) (hw_mem : w ∈ hP.lyapunovUnitSubmodule hPA)
    (hw_not : w ∉ Submodule.span ℝ ({u} : Set (Fin 3 → ℝ))) :
    Submodule.span ℝ ({u, w} : Set (Fin 3 → ℝ)) = hP.lyapunovUnitSubmodule hPA := by
  set U1 := Submodule.span ℝ ({u} : Set (Fin 3 → ℝ))
  set W := Submodule.span ℝ ({u, w} : Set (Fin 3 → ℝ))
  have hW_le : W ≤ hP.lyapunovUnitSubmodule hPA := by
    rw [Submodule.span_le]; rintro y (rfl | rfl) <;> assumption
  have hlt : U1 < W := lt_of_le_of_ne
    (Submodule.span_mono (by intro y hy; rw [Set.mem_singleton_iff] at hy; simp [hy]))
    (fun heq ↦ hw_not (heq ▸ Submodule.subset_span (by simp)))
  have hfr_U1 : Module.finrank ℝ U1 = 1 := finrank_span_singleton hu_ne
  have hfr_lt : 1 < Module.finrank ℝ W := hfr_U1 ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hfr_K : Module.finrank ℝ (hP.lyapunovUnitSubmodule hPA) ≤ 2 :=
    finrank_lyapunovUnitSubmodule_le_pred (by omega) hP hPA hρ
  have hfr_W_le : Module.finrank ℝ W ≤ Module.finrank ℝ (hP.lyapunovUnitSubmodule hPA) :=
    Submodule.finrank_mono hW_le
  exact Submodule.eq_of_le_of_finrank_eq hW_le (by omega)

private lemma no_double_gap_of_perronRoot_lt_one
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hmode : ∀ k : Fin 2, perronRoot (S k) < 1)
    {σ : ℕ → Fin 2} {x : Fin 3 → ℝ}
    (hv_norm : ∀ n : ℕ, lyapunovVecNorm P (switchedProd S σ n *ᵥ x) = 1)
    {L n : ℕ} {k : Fin 2}
    (hM_lt : perronRoot (switchedProd S (SymbolicDynamics.FullShift.shift n σ) L) < 1)
    (hs0 : σ n = k) (hs1 : σ (n + 1) = k) (hsL : σ (n + L) = k) (hsL1 : σ (n + L + 1) = k) :
    False := by
  obtain ⟨hP, hPS⟩ := isCommonWeakLyapunov_iff.mp hL
  set u := switchedProd S σ n *ᵥ x
  set M := switchedProd S (SymbolicDynamics.FullShift.shift n σ) L
  set u' := M *ᵥ u
  have hu_norm : lyapunovVecNorm P u = 1 := hv_norm n
  have hu_ne : u ≠ 0 := fun hz ↦ zero_ne_one (by rw [← hu_norm, hz, lyapunovVecNorm_zero])
  have hu'_eq : switchedProd S σ (n + L) *ᵥ x = u' := by
    rw [add_comm n L, switchedProd_add, ← mulVec_mulVec]
  have hu'_norm : lyapunovVecNorm P u' = 1 := hu'_eq ▸ hv_norm (n + L)
  have hSu_norm : lyapunovVecNorm P (S k *ᵥ u) = 1 := by
    have heq : switchedProd S σ (n + 1) *ᵥ x = S k *ᵥ u := by
      rw [switchedProd_succ, hs0, ← mulVec_mulVec]
    exact heq ▸ hv_norm (n + 1)
  have hS2u_norm : lyapunovVecNorm P (S k *ᵥ (S k *ᵥ u)) = 1 := by
    have heq : switchedProd S σ (n + 2) *ᵥ x = S k *ᵥ (S k *ᵥ u) := by
      rw [show n + 2 = (n + 1) + 1 by omega, switchedProd_succ, hs1, switchedProd_succ, hs0,
        ← mulVec_mulVec, ← mulVec_mulVec]
    exact heq ▸ hv_norm (n + 2)
  have hSu'_norm : lyapunovVecNorm P (S k *ᵥ u') = 1 := by
    have heq : switchedProd S σ (n + L + 1) *ᵥ x = S k *ᵥ u' := by
      rw [switchedProd_succ, hsL, ← mulVec_mulVec, hu'_eq]
    exact heq ▸ hv_norm (n + L + 1)
  have hS2u'_norm : lyapunovVecNorm P (S k *ᵥ (S k *ᵥ u')) = 1 := by
    have heq : switchedProd S σ (n + L + 2) *ᵥ x = S k *ᵥ (S k *ᵥ u') := by
      rw [show n + L + 2 = (n + L + 1) + 1 by omega, switchedProd_succ, hsL1, switchedProd_succ,
        hsL, ← mulVec_mulVec, ← mulVec_mulVec, hu'_eq]
    exact heq ▸ hv_norm (n + L + 2)
  have hu_mem : u ∈ hP.lyapunovUnitSubmodule (hPS k) := by
    rw [mem_lyapunovUnitSubmodule_iff, hSu_norm, hu_norm]
  have hSu_mem : S k *ᵥ u ∈ hP.lyapunovUnitSubmodule (hPS k) := by
    rw [mem_lyapunovUnitSubmodule_iff, hS2u_norm, hSu_norm]
  have hu'_mem : u' ∈ hP.lyapunovUnitSubmodule (hPS k) := by
    rw [mem_lyapunovUnitSubmodule_iff, hSu'_norm, hu'_norm]
  have hSu'_mem : S k *ᵥ u' ∈ hP.lyapunovUnitSubmodule (hPS k) := by
    rw [mem_lyapunovUnitSubmodule_iff, hS2u'_norm, hSu'_norm]
  by_cases hspan : u' ∈ Submodule.span ℝ ({u} : Set (Fin 3 → ℝ))
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hnorm_c : |c| = 1 := by
      have h := congrArg (lyapunovVecNorm P) hc
      rwa [lyapunovVecNorm_smul, hu_norm, mul_one, hu'_norm] at h
    have hle := abs_le_perronRoot_of_mulVec_eq_smul hu_ne (show M *ᵥ u = c • u from hc.symm)
    linarith
  · have hW_eq := span_pair_eq_lyapunovUnitSubmodule_of_not_mem_span_singleton
      hP (hPS k) (hmode k) hu_ne hu_mem hu'_mem hspan
    have hne_bot : hP.lyapunovUnitSubmodule (hPS k) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨u, hu_mem, hu_ne⟩
    have hinv : ∀ y ∈ hP.lyapunovUnitSubmodule (hPS k),
        S k *ᵥ y ∈ hP.lyapunovUnitSubmodule (hPS k) := by
      rw [← hW_eq]
      intro y hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ iha ihb ↦ by rw [mulVec_add]; exact Submodule.add_mem _ iha ihb)
        (fun c a _ iha ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c iha) hy
      rintro y (rfl | rfl)
      · rw [hW_eq]; exact hSu_mem
      · rw [hW_eq]; exact hSu'_mem
    have h1_ρ := perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule hP (hPS k) hne_bot hinv
    linarith [hmode k]

private lemma no_alt_six_of_unit_trajectory
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (h01 : perronRoot (S 0 * S 1) < 1)
    {σ : ℕ → Fin 2} {x : Fin 3 → ℝ}
    (hv_norm : ∀ n : ℕ, lyapunovVecNorm P (switchedProd S σ n *ᵥ x) = 1)
    (n : ℕ) {a b : Fin 2} (hab : a ≠ b)
    (hs0 : σ n = a) (hs1 : σ (n + 1) = b) (hs2 : σ (n + 2) = a)
    (hs3 : σ (n + 3) = b) (hs4 : σ (n + 4) = a) (hs5 : σ (n + 5) = b) :
    False := by
  obtain ⟨hP, hPS⟩ := isCommonWeakLyapunov_iff.mp hL
  let A : Matrix (Fin 3) (Fin 3) ℝ := S b * S a
  have hPA : (P - Aᵀ * P * A).PosSemidef := by
    rw [posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP]
    have hSb := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hPS b)
    have hSa := (posSemidef_sub_conj_iff_lyapunovOpNorm_le_one hP).mp (hPS a)
    exact (lyapunovOpNorm_mul_le hP (S b) (S a)).trans
      ((mul_le_mul hSb hSa (lyapunovOpNorm_nonneg P _) zero_le_one).trans_eq (one_mul 1))
  have hρA : perronRoot A < 1 := by
    dsimp [A]
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · rw [perronRoot_mul_comm]; exact h01
    · exact h01
    · exact (hab rfl).elim
  have hlt1 : lyapunovOpNorm P (A ^ 3) < 1 := by
    simpa using lyapunovOpNorm_pow_card_lt_one_of_posSemidef_of_perronRoot_lt_one hP hPA hρA
  have hsix : switchedProd S (SymbolicDynamics.FullShift.shift n σ) 6 = A ^ 3 := by
    simp only [switchedProd_succ, switchedProd_zero, SymbolicDynamics.FullShift.shift_apply,
      add_zero, hs0, hs1, hs2, hs3, hs4, hs5, A, pow_succ, pow_zero, Matrix.mul_assoc,
      mul_one, one_mul]
  have hv6 : switchedProd S σ (n + 6) *ᵥ x = (A ^ 3) *ᵥ (switchedProd S σ n *ᵥ x) := by
    rw [add_comm n 6, switchedProd_add, hsix, mulVec_mulVec]
  have hnorm6 : (1 : ℝ) ≤ lyapunovOpNorm P (A ^ 3) := by
    have hle := lyapunovVecNorm_mulVec_le hP (A ^ 3) (switchedProd S σ n *ᵥ x)
    rwa [← hv6, hv_norm (n + 6), hv_norm n, mul_one] at hle
  linarith

private lemma getElem?_revPrefix_at (σ : ℕ → Fin 2) (m d k : ℕ) (h : d + 1 + k = m) :
    (revPrefix σ m)[k]? = some (σ d == 1) := by
  subst h; exact getElem?_revPrefix σ d k

private lemma getElem?_revPrefix_none (σ : ℕ → Fin 2) (m k : ℕ) (h : m ≤ k) :
    (revPrefix σ m)[k]? = none :=
  List.getElem?_eq_none (by rw [length_revPrefix]; exact h)

private lemma isAllowedRevPrefix_eq_true_of_unit_trajectory
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hmode : ∀ k : Fin 2, perronRoot (S k) < 1)
    (h01 : perronRoot (S 0 * S 1) < 1)
    (hwords : ∀ l ∈ ({3, 4, 5, 6, 8} : Set ℕ), ∀ w : Fin l → Fin 2,
      perronRoot (finWordProd S w) < 1)
    {σ : ℕ → Fin 2} {x : Fin 3 → ℝ}
    (hv_norm : ∀ n : ℕ, lyapunovVecNorm P (switchedProd S σ n *ᵥ x) = 1) (m : ℕ) :
    isAllowedRevPrefix (revPrefix σ m) = true := by
  have hnot_triple : hasTripleHead (revPrefix σ m) = false := by
    by_cases hm : 3 ≤ m
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
      simp only [hasTripleHead, getElem?_revPrefix_at σ (n + 3) n 2 (by omega),
        getElem?_revPrefix_at σ (n + 3) (n + 1) 1 (by omega),
        getElem?_revPrefix_at σ (n + 3) (n + 2) 0 (by omega),
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra h; push Not at h
      have e01 := fin_two_eq_of_beq_one_eq h.1
      have e12 := fin_two_eq_of_beq_one_eq h.2
      have hM_lt : perronRoot (switchedProd S (SymbolicDynamics.FullShift.shift n σ) 1) < 1 := by
        rw [switchedProd_one, SymbolicDynamics.FullShift.shift_apply, add_zero]; exact hmode (σ n)
      exact no_double_gap_of_perronRoot_lt_one hL hmode hv_norm hM_lt rfl e01.symm e01.symm
        (e01.trans e12).symm
    · simp [hasTripleHead, getElem?_revPrefix_none σ m 2 (by omega)]
  have hnot_alt : hasAltSixHead (revPrefix σ m) = false := by
    by_cases hm : 6 ≤ m
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 6 := ⟨m - 6, by omega⟩
      simp only [hasAltSixHead, getElem?_revPrefix_at σ (n + 6) n 5 (by omega),
        getElem?_revPrefix_at σ (n + 6) (n + 1) 4 (by omega),
        getElem?_revPrefix_at σ (n + 6) (n + 2) 3 (by omega),
        getElem?_revPrefix_at σ (n + 6) (n + 3) 2 (by omega),
        getElem?_revPrefix_at σ (n + 6) (n + 4) 1 (by omega),
        getElem?_revPrefix_at σ (n + 6) (n + 5) 0 (by omega)]
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
      rcases ht with ⟨⟨⟨⟨hne01, he2⟩, he3⟩, he4⟩, he5⟩
      exact no_alt_six_of_unit_trajectory hL h01 hv_norm n
        (fin_two_ne_of_beq_one_ne hne01) rfl rfl
        (fin_two_eq_of_beq_one_eq he2) (fin_two_eq_of_beq_one_eq he3)
        (fin_two_eq_of_beq_one_eq he4) (fin_two_eq_of_beq_one_eq he5)
    · simp [hasAltSixHead, getElem?_revPrefix_none σ m 5 (by omega)]
  have hnot_gap : ∀ {L : ℕ}, L ∈ ({3, 4, 5, 6, 8} : Set ℕ) →
      hasDoubleGapHead L (revPrefix σ m) = false := fun {L} hL_mem ↦ by
    have hL2 : 2 ≤ L := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL_mem; omega
    by_cases hm : L + 2 ≤ m
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + L + 2 := ⟨m - (L + 2), by omega⟩
      simp only [hasDoubleGapHead, getElem?_revPrefix_at σ (n + L + 2) n (L + 1) (by omega),
        getElem?_revPrefix_at σ (n + L + 2) (n + 1) L (by omega),
        getElem?_revPrefix_at σ (n + L + 2) (n + L) 1 (by omega),
        getElem?_revPrefix_at σ (n + L + 2) (n + L + 1) 0 (by omega)]
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨⟨he1, heL⟩, heL1⟩
      have hM_lt : perronRoot (switchedProd S (SymbolicDynamics.FullShift.shift n σ) L) < 1 := by
        rw [switchedProd_eq_finWordProd]; exact hwords L hL_mem _
      exact no_double_gap_of_perronRoot_lt_one hL hmode hv_norm hM_lt rfl
        (fin_two_eq_of_beq_one_eq he1).symm (fin_two_eq_of_beq_one_eq heL).symm
        (fin_two_eq_of_beq_one_eq heL1).symm
    · simp [hasDoubleGapHead, getElem?_revPrefix_none σ m (L + 1) (by omega)]
  simp [isAllowedRevPrefix, hnot_triple, hnot_alt,
    hnot_gap (by simp : 3 ∈ ({3, 4, 5, 6, 8} : Set ℕ)),
    hnot_gap (by simp : 4 ∈ ({3, 4, 5, 6, 8} : Set ℕ)),
    hnot_gap (by simp : 5 ∈ ({3, 4, 5, 6, 8} : Set ℕ)),
    hnot_gap (by simp : 6 ∈ ({3, 4, 5, 6, 8} : Set ℕ)),
    hnot_gap (by simp : 8 ∈ ({3, 4, 5, 6, 8} : Set ℕ))]

private lemma aliveRev_fifteen : aliveRev 15 = [] := rfl

private lemma list_ofFn_prod_eq_finWordProd_rev {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : κ → Matrix ι ι ℝ) :
    ∀ {l : ℕ} (w : Fin l → κ),
      (List.ofFn fun i : Fin l ↦ S (w i)).prod = finWordProd S (w ∘ Fin.rev)
  | 0, w => by simp
  | l + 1, w => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_eq_finWordProd_rev S (fun i ↦ w i.succ),
      finWordProd_succ]
    have hlast : (w ∘ Fin.rev) (Fin.last l) = w 0 := by simp
    have hinit : Fin.init (w ∘ Fin.rev) = (fun i : Fin l ↦ w i.succ) ∘ Fin.rev := by
      ext i; simp [Fin.init, Fin.rev_castSucc]
    rw [hlast, hinit]

/-- Finite-word spatial absolute stability criterion: a pair `S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ`
admitting a common weak quadratic Lyapunov matrix `P` is absolutely stable if and only if
`perronRoot (finWordProd S w) < 1` for every finite word `w : Fin l → Fin 2` of length
`l ∈ {1, 2, 3, 4, 5, 6, 8}` (notably excluding length `7`). -/
theorem isAbsolutelyStable_spatial_pair_iff_words
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) :
    IsAbsolutelyStable S ↔
      ∀ l ∈ ({1, 2, 3, 4, 5, 6, 8} : Set ℕ), ∀ w : Fin l → Fin 2,
        perronRoot (finWordProd S w) < 1 := by
  constructor
  · intro habs l hl w
    have hl1 : 1 ≤ l := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl; omega
    exact isPeriodicallySwitchedStable_iff.mp habs.isPeriodicallySwitchedStable hl1 w
  · intro hwords_all
    have h0 : perronRoot (S 0) < 1 := by
      simpa [finWordProd_one] using hwords_all 1 (by simp) ![0]
    have h1 : perronRoot (S 1) < 1 := by
      simpa [finWordProd_one] using hwords_all 1 (by simp) ![1]
    have hmode : ∀ k : Fin 2, perronRoot (S k) < 1 := fun k ↦ by fin_cases k <;> assumption
    have h01 : perronRoot (S 0 * S 1) < 1 := by
      simpa only [finWordProd_pair_one_zero] using hwords_all 2 (by simp) ![1, 0]
    have hwords : ∀ l ∈ ({3, 4, 5, 6, 8} : Set ℕ), ∀ w : Fin l → Fin 2,
        perronRoot (finWordProd S w) < 1 := fun l hl w ↦
      hwords_all l (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl ⊢; tauto) w
    refine isAbsolutelyStable_of_forall_isRecurrentPt fun σ hrec ↦ ?_
    by_contra hnot_stab
    have hEc_ne : switchedCentralSubmodule S P hL σ ≠ ⊥ :=
      fun hbot ↦ hnot_stab (isSwitchedStableAt_of_switchedCentralSubmodule_eq_bot hL hrec hbot)
    obtain ⟨x₀, hx₀_Ec, hx₀_ne⟩ := (Submodule.ne_bot_iff _).mp hEc_ne
    have hnx₀_ne : lyapunovVecNorm P x₀ ≠ 0 :=
      fun hz ↦
        hx₀_ne ((lyapunovVecNorm_eq_zero_iff_of_posDef (isCommonWeakLyapunov_iff.mp hL).1).mp hz)
    have hnx₀_pos : 0 < lyapunovVecNorm P x₀ :=
      lt_of_le_of_ne (lyapunovVecNorm_nonneg P x₀) hnx₀_ne.symm
    let x : Fin 3 → ℝ := (lyapunovVecNorm P x₀)⁻¹ • x₀
    have hx_Ec : x ∈ switchedCentralSubmodule S P hL σ :=
      (switchedCentralSubmodule S P hL σ).smul_mem _ hx₀_Ec
    have hx_norm : lyapunovVecNorm P x = 1 := by
      simp [x, lyapunovVecNorm_smul, abs_of_pos hnx₀_pos, hnx₀_ne]
    have hv_norm : ∀ n : ℕ, lyapunovVecNorm P (switchedProd S σ n *ᵥ x) = 1 :=
      fun n ↦ ((mem_switchedCentralSubmodule_iff hL).mp hx_Ec n).trans hx_norm
    have hmem_alive : ∀ m : ℕ, revPrefix σ m ∈ aliveRev m := by
      intro m
      induction m with
      | zero => simp [revPrefix, aliveRev]
      | succ m ih =>
        rw [aliveRev, List.mem_filter]
        refine ⟨List.mem_flatMap.mpr ⟨revPrefix σ m, ih, ?_⟩,
          isAllowedRevPrefix_eq_true_of_unit_trajectory hL hmode h01 hwords hv_norm (m + 1)⟩
        rw [revPrefix]
        cases σ m == 1 <;> simp
    have h15 := hmem_alive 15
    rw [aliveRev_fifteen] at h15
    exact List.not_mem_nil h15

/-- Explicit condition-list spatial absolute stability criterion: a pair
`S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` admitting a common weak quadratic Lyapunov matrix `P` is
absolutely stable if and only if `perronRoot (S 0) < 1`, `perronRoot (S 1) < 1`,
`perronRoot (S 0 * S 1) < 1`, and `perronRoot (List.ofFn (fun i ↦ S (w i))).prod < 1` for all
finite words `w : Fin l → Fin 2` of lengths `l ∈ {3, 4, 5, 6, 8}`. -/
theorem isAbsolutelyStable_spatial_pair_iff_conditions
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) :
    IsAbsolutelyStable S ↔
      perronRoot (S 0) < 1 ∧ perronRoot (S 1) < 1 ∧ perronRoot (S 0 * S 1) < 1 ∧
        ∀ l ∈ ({3, 4, 5, 6, 8} : Set ℕ), ∀ w : Fin l → Fin 2,
          perronRoot (List.ofFn fun i : Fin l ↦ S (w i)).prod < 1 := by
  rw [isAbsolutelyStable_spatial_pair_iff_words hL]
  constructor
  · intro hall
    refine ⟨by simpa [finWordProd_one] using hall 1 (by simp) ![0],
      by simpa [finWordProd_one] using hall 1 (by simp) ![1],
      by simpa only [finWordProd_pair_one_zero] using hall 2 (by simp) ![1, 0],
      fun l hl w ↦ ?_⟩
    rw [list_ofFn_prod_eq_finWordProd_rev]
    exact hall l (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl ⊢; tauto)
      (w ∘ Fin.rev)
  · rintro ⟨h0, h1, h01, hhigh⟩ l hl w
    rcases hl with rfl | rfl | hl_rest
    · rw [finWordProd_one]
      generalize w 0 = k; fin_cases k <;> assumption
    · rw [finWordProd_two]
      generalize w 1 = a, w 0 = b
      fin_cases a <;> fin_cases b
      · rw [← sq, perronRoot_sq]
        exact pow_lt_one₀ (perronRoot_nonneg _) h0 two_ne_zero
      · exact h01
      · rw [perronRoot_mul_comm]; exact h01
      · rw [← sq, perronRoot_sq]
        exact pow_lt_one₀ (perronRoot_nonneg _) h1 two_ne_zero
    · have hw_eq : w = (w ∘ Fin.rev) ∘ Fin.rev := by
        ext i; simp [Function.comp_def]
      rw [hw_eq, ← list_ofFn_prod_eq_finWordProd_rev S (w ∘ Fin.rev)]
      exact hhigh l hl_rest (w ∘ Fin.rev)

/-- Unconditional validity of `Matrix.DaiHuangXiaoWeakLyapunovConjectureAt 3`: every periodically
switched-stable pair `S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` admitting a common weak quadratic
Lyapunov matrix is absolutely stable. -/
theorem daiHuangXiaoWeakLyapunovConjectureAt_three :
    DaiHuangXiaoWeakLyapunovConjectureAt 3 := by
  rw [daiHuangXiaoWeakLyapunovConjectureAt_iff]
  intro S hW hper
  obtain ⟨P, hL⟩ := hasCommonWeakLyapunov_iff.mp hW
  rw [isAbsolutelyStable_spatial_pair_iff_words hL]
  intro l hl w
  have hl1 : 1 ≤ l := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl; omega
  exact isPeriodicallySwitchedStable_iff.mp hper hl1 w

end SpatialAbsoluteStability

/-! ### 5. Spectral finiteness corollaries ($d = 2, 3$) and higher-dimensional conjecture -/

section SpectralFinitenessAndConjecture

/-- Planar spectral finiteness maximum identity: for any weak-Lyapunov pair
`S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with `generalizedSpectralRadius S = 1`,
`max (max (perronRoot (S 0)) (perronRoot (S 1))) (Real.sqrt (perronRoot (S 0 * S 1))) = 1`. -/
theorem max_perronRoot_planar_pair_eq_one
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hρ : generalizedSpectralRadius S = 1) :
    max (max (perronRoot (S 0)) (perronRoot (S 1))) (Real.sqrt (perronRoot (S 0 * S 1))) = 1 := by
  have hle0 : perronRoot (S 0) ≤ 1 := by
    simpa [finWordProd_one, hρ] using
      perronRoot_finWordProd_le_generalizedSpectralRadius_pow S le_rfl ![0]
  have hle1 : perronRoot (S 1) ≤ 1 := by
    simpa [finWordProd_one, hρ] using
      perronRoot_finWordProd_le_generalizedSpectralRadius_pow S le_rfl ![1]
  have hle01 : perronRoot (S 0 * S 1) ≤ 1 := by
    simpa only [finWordProd_pair_one_zero, hρ, one_pow] using
      perronRoot_finWordProd_le_generalizedSpectralRadius_pow S (by omega : 1 ≤ 2) ![1, 0]
  have hsqrt_le : Real.sqrt (perronRoot (S 0 * S 1)) ≤ 1 := Real.sqrt_le_one.mpr hle01
  refine le_antisymm (max_le (max_le hle0 hle1) hsqrt_le) ?_
  by_contra! hlt
  rw [max_lt_iff, max_lt_iff] at hlt
  rcases hlt with ⟨⟨h0_lt, h1_lt⟩, hsqrt_lt⟩
  have h01_lt : perronRoot (S 0 * S 1) < 1 := by
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (perronRoot_nonneg _), one_pow] at hsq
  have habs := (isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one hL).mpr ⟨h0_lt, h1_lt, h01_lt⟩
  exact habs.generalizedSpectralRadius_lt_one.ne hρ

/-- Planar spectral finiteness property at unit generalized spectral radius: every weak-Lyapunov
pair `S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` with `generalizedSpectralRadius S = 1` satisfies
`HasSpectralFiniteness S`. -/
theorem hasSpectralFiniteness_planar_pair
    {S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hρ : generalizedSpectralRadius S = 1) :
    HasSpectralFiniteness S := by
  have hmax := max_perronRoot_planar_pair_eq_one hL hρ
  rw [hasSpectralFiniteness_iff]
  rcases le_total (max (perronRoot (S 0)) (perronRoot (S 1)))
      (Real.sqrt (perronRoot (S 0 * S 1))) with hcases | hcases
  · rw [max_eq_right hcases] at hmax
    have h01_eq : perronRoot (S 0 * S 1) = 1 := by
      rw [← Real.sq_sqrt (perronRoot_nonneg (S 0 * S 1)), hmax, one_pow]
    refine ⟨2, by omega, ![1, 0], ?_⟩
    rw [finWordProd_two]
    change perronRoot (S 0 * S 1) ^ (1 / (2 : ℕ) : ℝ) = _
    rw [h01_eq, Real.one_rpow, hρ]
  · rw [max_eq_left hcases] at hmax
    rcases le_total (perronRoot (S 0)) (perronRoot (S 1)) with h01 | h10
    · rw [max_eq_right h01] at hmax
      refine ⟨1, le_rfl, ![1], ?_⟩
      rw [finWordProd_one]
      change perronRoot (S 1) ^ (1 / (1 : ℕ) : ℝ) = _
      rw [hmax, Real.one_rpow, hρ]
    · rw [max_eq_left h10] at hmax
      refine ⟨1, le_rfl, ![0], ?_⟩
      rw [finWordProd_one]
      change perronRoot (S 0) ^ (1 / (1 : ℕ) : ℝ) = _
      rw [hmax, Real.one_rpow, hρ]

/-- Spatial spectral finiteness word attainment: for any weak-Lyapunov pair
`S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` with `generalizedSpectralRadius S = 1`, there exist a word
length `n ∈ {1, 2, 3, 4, 5, 6, 8}` and a word `w : Fin n → Fin 2` such that
`perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = 1`. -/
theorem exists_word_spatial_pair_perronRoot_eq_one
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hρ : generalizedSpectralRadius S = 1) :
    ∃ n ∈ ({1, 2, 3, 4, 5, 6, 8} : Set ℕ), ∃ w : Fin n → Fin 2,
      perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = 1 := by
  by_contra hnot
  push Not at hnot
  have habs : IsAbsolutelyStable S := by
    rw [isAbsolutelyStable_spatial_pair_iff_words hL]
    intro n hn w
    have hn1 : 1 ≤ n := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; omega
    have hn0 : n ≠ 0 := by omega
    have hr_le : perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) ≤ 1 :=
      hρ ▸ perronRoot_finWordProd_rpow_le_generalizedSpectralRadius S hn1 w
    have hr_lt : perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) < 1 :=
      lt_of_le_of_ne hr_le (hnot n hn w)
    have hpow := pow_lt_pow_left₀ hr_lt (Real.rpow_nonneg (perronRoot_nonneg _) _) hn0
    rwa [one_div, Real.rpow_inv_natCast_pow (perronRoot_nonneg _) hn0, one_pow] at hpow
  exact habs.generalizedSpectralRadius_lt_one.ne hρ

/-- Spatial spectral finiteness supremum identity: for any weak-Lyapunov pair
`S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` with `generalizedSpectralRadius S = 1`, the supremum of
`perronRoot (finWordProd S w) ^ (1 / (n : ℝ))` over all words `w : Fin n → Fin 2` of lengths
`n ∈ {1, 2, 3, 4, 5, 6, 8}` equals `1`. -/
theorem sup_perronRoot_spatial_pair_eq_one
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hρ : generalizedSpectralRadius S = 1) :
    sSup {r : ℝ | ∃ n ∈ ({1, 2, 3, 4, 5, 6, 8} : Set ℕ), ∃ w : Fin n → Fin 2,
      perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = r} = 1 := by
  set T : Set ℝ := {r : ℝ | ∃ n ∈ ({1, 2, 3, 4, 5, 6, 8} : Set ℕ), ∃ w : Fin n → Fin 2,
    perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = r}
  have h1_mem : (1 : ℝ) ∈ T := by
    obtain ⟨n, hn, w, hw⟩ := exists_word_spatial_pair_perronRoot_eq_one hL hρ
    exact ⟨n, hn, w, hw⟩
  have hT_le : ∀ r ∈ T, r ≤ 1 := by
    rintro r ⟨n, hn, w, rfl⟩
    have hn1 : 1 ≤ n := by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn; omega
    exact hρ ▸ perronRoot_finWordProd_rpow_le_generalizedSpectralRadius S hn1 w
  exact le_antisymm (csSup_le ⟨1, h1_mem⟩ hT_le) (le_csSup ⟨1, hT_le⟩ h1_mem)

/-- Spatial spectral finiteness property at unit generalized spectral radius: every weak-Lyapunov
pair `S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ` with `generalizedSpectralRadius S = 1` satisfies
`HasSpectralFiniteness S`. -/
theorem hasSpectralFiniteness_spatial_pair
    {S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : IsCommonWeakLyapunov S P) (hρ : generalizedSpectralRadius S = 1) :
    HasSpectralFiniteness S :=
  hasSpectralFiniteness_of_daiHuangXiaoWeakLyapunovConjectureAt (by omega : 1 ≤ 3)
    daiHuangXiaoWeakLyapunovConjectureAt_three hL.hasCommonWeakLyapunov hρ

/-- Equivalence between the periodic-to-absolute stability formulation and the unit spectral
finiteness formulation of the weak-Lyapunov stability conjecture in every dimension `d ≥ 4`. -/
theorem daiHuangXiaoWeakLyapunovConjecture_paper_equiv {d : ℕ} (hd : 4 ≤ d) :
    (∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
      HasCommonWeakLyapunov S → IsPeriodicallySwitchedStable S → IsAbsolutelyStable S) ↔
    (∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
      HasCommonWeakLyapunov S → generalizedSpectralRadius S = 1 →
        ∃ n ≥ 1, ∃ w : Fin n → Fin 2,
          perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = 1) := by
  constructor
  · intro hstab S hL hρ
    have hfin := hasSpectralFiniteness_of_daiHuangXiaoWeakLyapunovConjectureAt (by omega : 1 ≤ d)
      (daiHuangXiaoWeakLyapunovConjectureAt_iff.mpr hstab) hL hρ
    rw [hasSpectralFiniteness_iff, hρ] at hfin
    exact hfin
  · intro hfin S hL hper
    obtain ⟨P, hLP⟩ := hasCommonWeakLyapunov_iff.mp hL
    rw [isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one]
    refine lt_of_le_of_ne hLP.generalizedSpectralRadius_le_one fun hρ1 ↦ ?_
    obtain ⟨n, hn1, w, hw⟩ := hfin S hL hρ1
    have hn0 : n ≠ 0 := by omega
    have hpow := congrArg (fun r : ℝ ↦ r ^ n) hw
    rw [one_div, Real.rpow_inv_natCast_pow (perronRoot_nonneg _) hn0, one_pow] at hpow
    exact (isPeriodicallySwitchedStable_iff.mp hper hn1 w).ne hpow

/-- Global equivalence between `Matrix.DaiHuangXiaoWeakLyapunovConjecture` and unit-radius spectral
finiteness across all dimensions `d ≥ 4`. -/
theorem daiHuangXiaoWeakLyapunovConjecture_iff_spectralFiniteness :
    DaiHuangXiaoWeakLyapunovConjecture ↔
      ∀ d ≥ 4, ∀ S : Fin 2 → Matrix (Fin d) (Fin d) ℝ,
        HasCommonWeakLyapunov S → generalizedSpectralRadius S = 1 →
          ∃ n ≥ 1, ∃ w : Fin n → Fin 2,
            perronRoot (finWordProd S w) ^ (1 / (n : ℝ)) = 1 := by
  rw [daiHuangXiaoWeakLyapunovConjecture_iff]
  exact forall₂_congr fun d hd ↦
    daiHuangXiaoWeakLyapunovConjectureAt_iff.trans
      (daiHuangXiaoWeakLyapunovConjecture_paper_equiv hd)

end SpectralFinitenessAndConjecture

end Papers.arxiv_1108_0239
