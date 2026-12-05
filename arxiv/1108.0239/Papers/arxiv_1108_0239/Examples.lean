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
public import Papers.arxiv_1108_0239.AlmostSureStability
public import Papers.arxiv_1108_0239.AbsoluteStability

import PaperLib.LinearAlgebra.Matrix.SwitchedSpectralRadius.BergerWang
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Illustrative Switched Linear System Examples Under Weak Lyapunov Matrices

Formalization of Section 6 (Examples 6.1--6.6, lines 1311--1469) of Xiongping Dai,
Yu Huang, and Mingqing Xiao, *"Stability Criteria via Common Non-strict Lyapunov Matrix for
Discrete-time Linear Switched Systems"* (`arXiv:1108.0239v1`), under standard Lean axioms with
Euclidean Lyapunov matrix $P = I_d$ (`PosDef.one`):

1. **Planar diagonal pair** (`example6_1Pair`): invariant norm-attaining coordinate axes, generic
   stability equivalence, and stability for non-constant recurrent signals.
2. **Planar non-invariant pair** (`goldenScale`, `example6_2Pair`): non-invariant norm-attaining
   lines, generic recurrent stability, and absolute stability via $\rho(S_0 S_1) < 1$.
3. **Spatial discretization triple** (`example6_3Triple`): stability under infinitely many
   $(1, 2)$ or $(2, 1)$ transitions, standing-assumption counterexample at $\alpha = 1/2$
   (`example6_3_generic_finite_transitions_counterexample`), and sharp rank-$\le 1$ classification
   of $Q_\sigma$ for all generic signals (`example6_3_quadRoot_of_isGenericSignal`).
4. **Planar absolute stability, transpose symmetrization gap, and ergodic stability**
   (`example6_4Pair`, `example6_5Matrix`, `example6_5Singleton`, `example6_5Symm`,
   `example6_6Pair`): spectral-product absolute stability, $\rho(\{A, A^{\mathsf{T}}\}) = 1 \ne
   \rho(\{A\})$, and non-absolutely-stable golden-ratio transpose pair with ergodic almost-sure
   stability away from the period-$2$ alternating orbit.

## Main declarations

* `Papers.arxiv_1108_0239.goldenScale`, `Papers.arxiv_1108_0239.goldenScale_eq`.
* `Papers.arxiv_1108_0239.example6_1Pair`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_example6_1Pair_of_isGenericSignal`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_example6_1Pair_iff_isGenericSignal`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_example6_1Pair_iff_of_isRecurrentPt`.
* `Papers.arxiv_1108_0239.example6_2Pair`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_example6_2Pair_of_isGenericSignal_of_isRecurrentPt`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_example6_2Pair`.
* `Papers.arxiv_1108_0239.example6_3Triple`,
  `Papers.arxiv_1108_0239.isSwitchedStableAt_example6_3Triple_of_infinite_transitions`,
  `Papers.arxiv_1108_0239.example6_3_quadRoot_of_isGenericSignal`,
  `Papers.arxiv_1108_0239.example6_3_generic_finite_transitions_counterexample`.
* `Papers.arxiv_1108_0239.example6_4Pair`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_example6_4Pair`.
* `Papers.arxiv_1108_0239.example6_5Matrix`, `Papers.arxiv_1108_0239.example6_5Singleton`,
  `Papers.arxiv_1108_0239.example6_5Symm`,
  `Papers.arxiv_1108_0239.generalizedSpectralRadius_example6_5Symm_ne`,
  `Papers.arxiv_1108_0239.isAbsolutelyStable_example6_5Singleton_and_not_symm`.
* `Papers.arxiv_1108_0239.example6_6Pair`,
  `Papers.arxiv_1108_0239.not_isAbsolutelyStable_example6_6Pair`,
  `Papers.arxiv_1108_0239.ae_isSwitchedStableAt_example6_6Pair`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1108.0239v1`), Section 6:
* Example 6.1 (lines 1318--1341): `example6_1Pair`, `isCommonWeakLyapunov_example6_1Pair`,
  `lyapunovNormAttainingSubmodule_example6_1Pair_zero`,
  `lyapunovNormAttainingSubmodule_example6_1Pair_one`,
  `inf_lyapunovNormAttainingSubmodule_example6_1Pair`,
  `mapsTo_lyapunovNormAttainingSubmodule_example6_1Pair`,
  `isSwitchedStableAt_example6_1Pair_of_isGenericSignal`,
  `isSwitchedStableAt_example6_1Pair_iff_of_isRecurrentPt`,
  `isSwitchedStableAt_example6_1Pair_periodic_zero_one`.
* Example 6.2 (lines 1345--1372): `goldenScale`, `example6_2Pair`,
  `isCommonWeakLyapunov_example6_2Pair`,
  `mem_lyapunovNormAttainingSubmodule_example6_2Pair_zero`,
  `mem_lyapunovNormAttainingSubmodule_example6_2Pair_one`,
  `inf_lyapunovNormAttainingSubmodule_example6_2Pair`,
  `not_mapsTo_lyapunovNormAttainingSubmodule_example6_2Pair_zero`,
  `not_mapsTo_lyapunovNormAttainingSubmodule_example6_2Pair_one`,
  `perronRoot_example6_2Pair_lt_one`,
  `isSwitchedStableAt_example6_2Pair_of_isGenericSignal_of_isRecurrentPt`,
  `isAbsolutelyStable_example6_2Pair`, `isSwitchedStableAt_example6_2Pair`.
* Example 6.3 (lines 1377--1423): `example6_3Triple`, `isCommonWeakLyapunov_example6_3Triple`,
  `lyapunovOpNorm_example6_3Triple`, `mem_lyapunovNormAttainingSubmodule_example6_3Triple_zero`,
  `mem_lyapunovNormAttainingSubmodule_example6_3Triple_one`,
  `mem_lyapunovNormAttainingSubmodule_example6_3Triple_two`,
  `inf_lyapunovNormAttainingSubmodule_example6_3Triple_one_two`,
  `mapsTo_lyapunovNormAttainingSubmodule_example6_3Triple_one`,
  `mapsTo_lyapunovNormAttainingSubmodule_example6_3Triple_two`,
  `isSwitchedStableAt_example6_3Triple_of_infinite_transitions`,
  `example6_3_quadRoot_of_isGenericSignal`,
  `example6_3_generic_finite_transitions_counterexample`.
* Example 6.4 (lines 1427--1442): `example6_4Pair`,
  `isCommonWeakLyapunov_example6_4Pair`, `perronRoot_example6_4Pair_zero`,
  `perronRoot_example6_4Pair_one`, `perronRoot_example6_4Pair_mul`,
  `isAbsolutelyStable_example6_4Pair`.
* Example 6.5 (lines 1446--1448): `example6_5Matrix`, `example6_5Singleton`,
  `example6_5Symm`, `generalizedSpectralRadius_example6_5Singleton`,
  `sqrt_perronRoot_transpose_mul_example6_5Matrix`, `generalizedSpectralRadius_example6_5Symm`,
  `generalizedSpectralRadius_example6_5Symm_ne`,
  `isAbsolutelyStable_example6_5Singleton_and_not_symm`.
* Example 6.6 (lines 1454--1469): `example6_6Pair`,
  `isCommonWeakLyapunov_example6_6Pair`, `perronRoot_example6_6Pair_zero`,
  `perronRoot_example6_6Pair_one`, `perronRoot_example6_6Pair_mul`,
  `not_isAbsolutelyStable_example6_6Pair`, `ae_isSwitchedStableAt_example6_6Pair`.

## Formalization notes

* **Section 6, Example 6.3 (`main.tex`, lines 1403--1422, `arXiv:1108.0239v1`)**: For $\mathbf{S} =
  \{S_1, S_2, S_3\}$ ($|\alpha| < 1$, indexed `0, 1, 2` here), lines 1403--1422 state that for
  every generic $\sigma$ in which $(2, 3)$ and $(3, 2)$ appear at most finitely many times,
  $Q_\sigma = \mathrm{diag}(0, \alpha^{k_0}, \alpha^{j_0})$ with $\ker(Q_\sigma) =
  \{(x_1, 0, 0)^{\mathsf{T}}\}$ and $\mathrm{Im}(Q_\sigma) = \{(0, x_2, x_3)^{\mathsf{T}}\}$. Since
  $S_1$ swaps coordinates $2, 3$ up to sign while $S_2, S_3$ scale them by $\alpha$, one has
  $(S_{\sigma_n} \cdots S_{\sigma_1})^{\mathsf{T}} (S_{\sigma_n} \cdots S_{\sigma_1}) =
  \mathrm{diag}(\alpha^{2n}, \alpha^{2 a_n}, \alpha^{2 b_n})$ with nondecreasing $a_n + b_n \to
  \infty$ for generic $\sigma$: at $\alpha = 1/2$ and $\sigma = \overline{(1, 2, 1, 2, 1, 3)}$,
  $\sigma$ is generic with zero $(2, 3)$ and $(3, 2)$ transitions yet is asymptotically stable with
  $Q_\sigma = 0$, $\ker(Q_\sigma) = \mathbb{R}^3$, and $\mathrm{Im}(Q_\sigma) = \{0\}$
  (`example6_3_generic_finite_transitions_counterexample`); moreover $\alpha < 0$ requires
  $|\alpha|$ in positive-semidefinite entries. For every generic $\sigma$, $Q_\sigma \in
  \{0, \mathrm{diag}(0, |\alpha|^{k_0}, 0), \mathrm{diag}(0, 0, |\alpha|^{j_0})\}$ has rank at most
  $1$ (`example6_3_quadRoot_of_isGenericSignal`).
-/

public section
namespace Papers.arxiv_1108_0239
open Filter Set Matrix SymbolicDynamics.FullShift
open scoped Matrix Topology NNReal ENNReal

/-! ### 0. Golden-ratio scale and private helpers -/

/-- The golden-ratio scaling constant $\sqrt{(3 - \sqrt{5}) / 2} = (\sqrt{5} - 1) / 2$. -/
noncomputable def goldenScale : ℝ := Real.sqrt ((3 - Real.sqrt 5) / 2)
theorem goldenScale_def : goldenScale = Real.sqrt ((3 - Real.sqrt 5) / 2) := by rfl
/-- Algebraic simplification $\sqrt{(3 - \sqrt{5}) / 2} = (\sqrt{5} - 1) / 2$. -/
theorem goldenScale_eq : goldenScale = (Real.sqrt 5 - 1) / 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hb : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
    ⟨by nlinarith [h5, Real.sqrt_nonneg 5], by nlinarith [h5, Real.sqrt_nonneg 5]⟩
  rw [goldenScale_def, Real.sqrt_eq_iff_eq_sq (by linarith) (by linarith)]; nlinarith [h5]
/-- Positivity $0 < \mathrm{goldenScale}$. -/
theorem goldenScale_pos : 0 < goldenScale := by
  rw [goldenScale_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
/-- Strict bound $\mathrm{goldenScale} < 1$. -/
theorem goldenScale_lt_one : goldenScale < 1 := by
  rw [goldenScale_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
/-- Defining quadratic identity $\mathrm{goldenScale}^2 + \mathrm{goldenScale} = 1$. -/
theorem goldenScale_sq_add_self : goldenScale ^ 2 + goldenScale = 1 := by
  rw [goldenScale_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

section PrivateHelpers
private lemma lyapunovOpNorm_one_eq_one_of_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hpsd : (1 - Aᵀ * 1 * A).PosSemidef) {v : ι → ℝ} (hv : v ≠ 0)
    (h0 : v ⬝ᵥ ((1 - Aᵀ * 1 * A) *ᵥ v) = 0) : lyapunovOpNorm 1 A = 1 :=
  le_antisymm ((posSemidef_sub_conj_iff_lyapunovOpNorm_le_one PosDef.one).mp hpsd)
    (not_lt.mp fun hlt ↦ by
      have hpos := ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mpr hlt
        ).dotProduct_mulVec_pos hv; rw [star_trivial, h0] at hpos; exact lt_irrefl 0 hpos)
private lemma mem_lyapunovNormAttaining_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {d : ι → ℝ} (hnorm : lyapunovOpNorm 1 A = 1)
    (hsub : 1 - Aᵀ * 1 * A = diagonal d) (x : ι → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule A ↔ ∀ i, d i * x i = 0 := by
  rw [PosDef.lyapunovNormAttainingSubmodule_eq_ker, hnorm, one_pow, one_smul, hsub,
    LinearMap.mem_ker, mulVecLin_apply]
  exact ⟨fun h i ↦ by simpa [mulVec_diagonal] using congrFun h i,
    fun h ↦ funext fun i ↦ by simpa [mulVec_diagonal] using h i⟩
private lemma diag_sub_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {d : ι → ℝ} (hsub : 1 - Aᵀ * 1 * A = diagonal d) (hd : ∀ i, 0 ≤ d i) {i₀ : ι}
    (hi₀ : d i₀ = 0) : (1 - Aᵀ * 1 * A).PosSemidef ∧ lyapunovOpNorm 1 A = 1 := by
  have hpsd : (1 - Aᵀ * 1 * A).PosSemidef := hsub ▸ PosSemidef.diagonal hd
  refine ⟨hpsd, lyapunovOpNorm_one_eq_one_of_vec hpsd (v := Pi.single i₀ (1 : ℝ))
    (fun hz ↦ (@one_ne_zero ℝ _ _) (by simpa using congrFun hz i₀)) ?_⟩
  rw [hsub, dotProduct, Finset.sum_eq_single i₀]; · simp [mulVec_diagonal, hi₀]
  · intro i _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ i₀)).elim
private lemma diagonal_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℝ}
    (hv : ∀ i, |v i| ≤ 1) {i₀ : ι} (hi₀ : v i₀ = 1) :
    (1 - (diagonal v)ᵀ * 1 * diagonal v).PosSemidef ∧ lyapunovOpNorm 1 (diagonal v) = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (diagonal v) ↔
        ∀ i, |v i| < 1 → x i = 0 := by
  have hsub : 1 - (diagonal v)ᵀ * 1 * diagonal v = diagonal fun i ↦ 1 - v i ^ 2 := by
    ext i j; by_cases h : i = j; · subst h; simp [sq]
    · simp [h]
  have hp := diag_sub_lyapunov hsub
    (fun i ↦ sub_nonneg.mpr (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hv i)))
    (i₀ := i₀) (by simp [hi₀])
  refine ⟨hp.1, hp.2, fun x ↦ (mem_lyapunovNormAttaining_of_diag hp.2 hsub x).trans
    ⟨fun h i hlt ↦ (mul_eq_zero.mp (h i)).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (by rwa [sq_lt_one_iff_abs_lt_one]))), fun h i ↦ ?_⟩⟩
  rcases lt_or_eq_of_le (hv i) with hlt | heq
  · simp [h i hlt]
  · rw [← sq_abs, heq, one_pow, sub_self, zero_mul]
private lemma quad_line_lyapunov {A : Matrix (Fin 2) (Fin 2) ℝ} {c a b : ℝ} (hc : 0 < c)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hq : ∀ x : Fin 2 → ℝ, x ⬝ᵥ ((1 - Aᵀ * 1 * A) *ᵥ x) = c * (a * x 0 + b * x 1) ^ 2) :
    (1 - Aᵀ * 1 * A).PosSemidef ∧ lyapunovOpNorm 1 A = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule A ↔ a * x 0 + b * x 1 = 0 := by
  have hherm : (1 - Aᵀ * 1 * A).IsHermitian := by
    rw [mul_one, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_one.sub (isHermitian_conjTranspose_mul_self A)
  have hpsd := PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ by
    rw [star_trivial, hq]; exact mul_nonneg hc.le (sq_nonneg _)
  have hv_ne : (![-b, a] : Fin 2 → ℝ) ≠ 0 := fun hz ↦
    hab.elim (fun ha ↦ ha (by simpa using congrFun hz 1))
      (fun hb ↦ hb (neg_eq_zero.mp (by simpa using congrFun hz 0)))
  have hnorm : lyapunovOpNorm 1 A = 1 := lyapunovOpNorm_one_eq_one_of_vec hpsd hv_ne
    (by rw [hq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  refine ⟨hpsd, hnorm, fun x ↦ ?_⟩
  rw [← PosDef.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule PosDef.one hpsd hnorm,
    PosDef.lyapunovUnitSubmodule_eq_ker, LinearMap.mem_ker, mulVecLin_apply,
    ← hpsd.dotProduct_mulVec_zero_iff, star_trivial, hq, mul_eq_zero, sq_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_left hc.ne', Or.inr⟩
private lemma perronRoot_fin_two_eq_max {A : Matrix (Fin 2) (Fin 2) ℝ} {r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = A 0 0 + A 1 1) (hmul : r₁ * r₂ = A 0 0 * A 1 1 - A 0 1 * A 1 0) :
    perronRoot A = max |r₁| |r₂| := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal
  have hsumC : (r₁ : ℂ) + r₂ = A 0 0 + A 1 1 := by exact_mod_cast hsum
  have hmulC : (r₁ : ℂ) * r₂ = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by exact_mod_cast hmul
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ M ↔ z = r₁ ∨ z = r₂ := fun z ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.charpoly,
      Matrix.det_fin_two, Matrix.charmatrix_apply_eq M 0, Matrix.charmatrix_apply_eq M 1,
      Matrix.charmatrix_apply_ne M 0 1 (by decide), Matrix.charmatrix_apply_ne M 1 0 (by decide)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [show (z - M 0 0) * (z - M 1 1) - -M 0 1 * -M 1 0 = (z - r₁) * (z - r₂) by
      change (z - (A 0 0 : ℂ)) * (z - A 1 1) - -(A 0 1 : ℂ) * -A 1 0 = (z - r₁) * (z - r₂)
      linear_combination z * hsumC - hmulC, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [perronRoot_def, spectralRadius_eq_of_unital, show (⨆ z ∈ spectrum ℂ M, (‖z‖₊ : ℝ≥0∞)) =
      ↑(max ‖(r₁ : ℂ)‖₊ ‖(r₂ : ℂ)‖₊) by
    rw [ENNReal.coe_max]; refine le_antisymm (iSup₂_le fun z hz ↦ ?_)
      (max_le (le_iSup₂_of_le _ ((hspec _).mpr (Or.inl rfl)) le_rfl)
        (le_iSup₂_of_le _ ((hspec _).mpr (Or.inr rfl)) le_rfl))
    rcases (hspec z).mp hz with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _],
    ENNReal.coe_toReal, NNReal.coe_max, coe_nnNorm, coe_nnNorm, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
private lemma perronRoot_fin_two_of_offDiag_zero {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h : A 0 1 = 0 ∨ A 1 0 = 0) : perronRoot A = max |A 0 0| |A 1 1| :=
  perronRoot_fin_two_eq_max rfl (by rcases h with h0 | h0 <;> simp [h0])
private lemma posSemidefRpow_half_diagonal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    posSemidefRpow (1 / 2 : ℝ) (diagonal fun i ↦ d i ^ 2) = diagonal d := by
  have hA : (diagonal fun i ↦ d i ^ 2).IsHermitian :=
    (PosSemidef.diagonal fun i ↦ sq_nonneg (d i)).isHermitian
  ext i j; let u : ι → ℝ := Pi.single j 1
  have heig : toEuclideanLin (diagonal fun i ↦ d i ^ 2) (WithLp.toLp 2 u) =
      (d j ^ 2) • WithLp.toLp 2 u := by
    ext k; change (diagonal (fun i ↦ d i ^ 2) *ᵥ u) k = d j ^ 2 * u k
    rw [mulVec_single_one]; simp only [u, Pi.single_apply]; split_ifs with h <;> simp [h]
  have hcfc := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun x : ℝ ↦ if x = 0 then 0 else x ^ (1 / 2 : ℝ)) heig
  rw [← posSemidefRpow_def] at hcfc
  have hc : (posSemidefRpow (1 / 2 : ℝ) (diagonal fun i ↦ d i ^ 2) *ᵥ u) i =
      (if d j ^ 2 = 0 then (0 : ℝ) else (d j ^ 2) ^ (1 / 2 : ℝ)) * u i :=
    congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hcfc
  rw [show (if d j ^ 2 = 0 then (0 : ℝ) else (d j ^ 2) ^ (1 / 2 : ℝ)) = d j by
    split_ifs with h0; · exact (sq_eq_zero_iff.mp h0).symm
    · rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hd j)], mulVec_single_one] at hc
  by_cases hij : i = j
  · subst hij; simpa [u] using hc
  · simpa [u, hij] using hc
private lemma finWordProd_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ∀ {l : ℕ} (w : Fin l → Fin 1), finWordProd (fun _ ↦ A) w = A ^ l
  | 0, _ => by simp
  | _ + 1, w => by rw [finWordProd_succ, finWordProd_singleton A (Fin.init w), pow_succ']
private lemma generalizedSpectralRadius_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : generalizedSpectralRadius (fun _ : Fin 1 ↦ A) = perronRoot A := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have hge := perronRoot_finWordProd_rpow_le_generalizedSpectralRadius (fun _ : Fin 1 ↦ A)
    (le_rfl : 1 ≤ 1) (fun _ ↦ 0)
  rw [finWordProd_one, Nat.cast_one, div_self one_ne_zero, Real.rpow_one] at hge
  refine le_antisymm ?_ hge; rw [generalizedSpectralRadius_def]
  refine csSup_le ((Set.nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩; dsimp only; have hn0 : n ≠ 0 := by rw [Set.mem_Ici] at hn; omega
  obtain ⟨w, hw⟩ := exists_finWordProd_perronRoot_eq_maxWordPerronRoot (fun _ : Fin 1 ↦ A) n
  rw [← hw, finWordProd_singleton, perronRoot_eq_gelfandRadius, perronRoot_eq_gelfandRadius,
    show (A ^ n).map Complex.ofReal = (A.map Complex.ofReal) ^ n from
      map_pow Complex.ofRealHom.mapMatrix A n, gelfandRadius_pow_of_ne_zero _ hn0,
    ← perronRoot_eq_gelfandRadius, ← Real.rpow_natCast, ← Real.rpow_mul (perronRoot_nonneg A),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]
end PrivateHelpers

/-! ### 1. Planar diagonal pair with invariant norm-attaining axes -/

section Example6_1
/-- Planar diagonal pair $S_0 = \mathrm{diag}(1, \alpha)$, $S_1 = \mathrm{diag}(\beta, 1)$. -/
def example6_1Pair (α β : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![diagonal ![1, α], diagonal ![β, 1]]
theorem example6_1Pair_def (α β : ℝ) :
    example6_1Pair α β = ![diagonal ![1, α], diagonal ![β, 1]] := by rfl
@[simp] theorem example6_1Pair_zero (α β : ℝ) : example6_1Pair α β 0 = diagonal ![1, α] := by rfl
@[simp] theorem example6_1Pair_one (α β : ℝ) : example6_1Pair α β 1 = diagonal ![β, 1] := by rfl
private lemma ex6_1_zero {α : ℝ} (hα : |α| < 1) :
    (1 - (diagonal ![1, α])ᵀ * 1 * diagonal ![1, α]).PosSemidef ∧
      lyapunovOpNorm 1 (diagonal ![1, α]) = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (diagonal ![1, α]) ↔
        ∀ i, |![1, α] i| < 1 → x i = 0 :=
  diagonal_lyapunov (fun i ↦ by fin_cases i <;> simp [hα.le]) (i₀ := 0) rfl
private lemma ex6_1_one {β : ℝ} (hβ : |β| < 1) :
    (1 - (diagonal ![β, 1])ᵀ * 1 * diagonal ![β, 1]).PosSemidef ∧
      lyapunovOpNorm 1 (diagonal ![β, 1]) = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (diagonal ![β, 1]) ↔
        ∀ i, |![β, 1] i| < 1 → x i = 0 :=
  diagonal_lyapunov (fun i ↦ by fin_cases i <;> simp [hβ.le]) (i₀ := 1) rfl
/-- Under $|\alpha| < 1$ and $|\beta| < 1$, $I_2$ is a common weak Lyapunov matrix for
`example6_1Pair α β`. -/
theorem isCommonWeakLyapunov_example6_1Pair {α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1) :
    IsCommonWeakLyapunov (example6_1Pair α β) 1 :=
  isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with | 0 => (ex6_1_zero hα).1 | 1 => (ex6_1_one hβ).1⟩
/-- Euclidean operator norm $\|S_0\|_2 = 1$ for $|\alpha| < 1$. -/
theorem lyapunovOpNorm_example6_1Pair_zero {α : ℝ} (β : ℝ) (hα : |α| < 1) :
    lyapunovOpNorm 1 (example6_1Pair α β 0) = 1 := (ex6_1_zero hα).2.1
/-- Euclidean operator norm $\|S_1\|_2 = 1$ for $|\beta| < 1$. -/
theorem lyapunovOpNorm_example6_1Pair_one (α : ℝ) {β : ℝ} (hβ : |β| < 1) :
    lyapunovOpNorm 1 (example6_1Pair α β 1) = 1 := (ex6_1_one hβ).2.1
/-- Norm-attaining vectors of $S_0$ are precisely those with $x_1 = 0$ when $|\alpha| < 1$. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_1Pair_zero {α : ℝ} (β : ℝ) (hα : |α| < 1)
    (x : Fin 2 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 0) ↔ x 1 = 0 := by
  rw [example6_1Pair_zero, (ex6_1_zero hα).2.2]; simp [Fin.forall_fin_two, hα]
/-- The norm-attaining subspace of $S_0$ is spanned by $(1, 0)^{\mathsf{T}}$ when $|\alpha| < 1$. -/
theorem lyapunovNormAttainingSubmodule_example6_1Pair_zero {α : ℝ} (β : ℝ) (hα : |α| < 1) :
    PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 0) =
      Submodule.span ℝ {![1, 0]} := by
  ext x; rw [mem_lyapunovNormAttainingSubmodule_example6_1Pair_zero β hα,
    Submodule.mem_span_singleton]; exact ⟨fun hx1 ↦ ⟨x 0, by ext i; fin_cases i <;> simp [hx1]⟩,
    fun ⟨_, hc⟩ ↦ by simpa using (congrFun hc 1).symm⟩
/-- Norm-attaining vectors of $S_1$ are precisely those with $x_0 = 0$ when $|\beta| < 1$. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_1Pair_one (α : ℝ) {β : ℝ} (hβ : |β| < 1)
    (x : Fin 2 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 1) ↔ x 0 = 0 := by
  rw [example6_1Pair_one, (ex6_1_one hβ).2.2]; simp [Fin.forall_fin_two, hβ]
/-- The norm-attaining subspace of $S_1$ is spanned by $(0, 1)^{\mathsf{T}}$ when $|\beta| < 1$. -/
theorem lyapunovNormAttainingSubmodule_example6_1Pair_one (α : ℝ) {β : ℝ} (hβ : |β| < 1) :
    PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 1) =
      Submodule.span ℝ {![0, 1]} := by
  ext x; rw [mem_lyapunovNormAttainingSubmodule_example6_1Pair_one α hβ,
    Submodule.mem_span_singleton]; exact ⟨fun hx0 ↦ ⟨x 1, by ext i; fin_cases i <;> simp [hx0]⟩,
    fun ⟨_, hc⟩ ↦ by simpa using (congrFun hc 0).symm⟩
/-- Trivial intersection $\mathbb{K}(S_0) \cap \mathbb{K}(S_1) = \{0\}$ for
$|\alpha|, |\beta| < 1$. -/
theorem inf_lyapunovNormAttainingSubmodule_example6_1Pair {α β : ℝ} (hα : |α| < 1) (hβ : |β| < 1) :
    PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 0) ⊓
      PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [Submodule.mem_inf, mem_lyapunovNormAttainingSubmodule_example6_1Pair_zero β hα,
    mem_lyapunovNormAttainingSubmodule_example6_1Pair_one α hβ] at hx
  ext i; fin_cases i <;> [exact hx.2; exact hx.1]
/-- Forward invariance of $\mathbb{K}(S_k)$ under $S_k$ for $k \in \{0, 1\}$. -/
theorem mapsTo_lyapunovNormAttainingSubmodule_example6_1Pair {α β : ℝ} (hα : |α| < 1)
    (hβ : |β| < 1) (k : Fin 2) :
    ∀ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β k),
      example6_1Pair α β k *ᵥ x ∈
        PosDef.one.lyapunovNormAttainingSubmodule (example6_1Pair α β k) := match k with
  | 0 => fun x hx ↦ by
    rw [mem_lyapunovNormAttainingSubmodule_example6_1Pair_zero β hα] at hx ⊢
    simp [mulVec_diagonal, hx]
  | 1 => fun x hx ↦ by
    rw [mem_lyapunovNormAttainingSubmodule_example6_1Pair_one α hβ] at hx ⊢
    simp [mulVec_diagonal, hx]
private lemma switchedProd_example6_1Pair (α β : ℝ) (σ : ℕ → Fin 2) (n : ℕ) :
    switchedProd (example6_1Pair α β) σ n =
      diagonal ![β ^ ((Finset.range n).filter (fun t ↦ σ t = 1)).card,
        α ^ ((Finset.range n).filter (fun t ↦ σ t = 0)).card] := by
  induction n with | zero => ext i j; fin_cases i <;> fin_cases j <;> simp | succ n ih =>
    rw [switchedProd_succ, ih, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    match σ n with | 0 | 1 => ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
/-- Every generic switching signal stabilizes `example6_1Pair α β` when $|\alpha|, |\beta| < 1$. -/
theorem isSwitchedStableAt_example6_1Pair_of_isGenericSignal {α β : ℝ} (hα : |α| < 1)
    (hβ : |β| < 1) {σ : ℕ → Fin 2} (hσ : IsGenericSignal σ) :
    IsSwitchedStableAt (example6_1Pair α β) σ :=
  isSwitchedStableAt_of_isGenericSignal_of_mapsTo (isCommonWeakLyapunov_example6_1Pair hα hβ)
    (lyapunovOpNorm_example6_1Pair_zero β hα) (lyapunovOpNorm_example6_1Pair_one α hβ)
    (inf_lyapunovNormAttainingSubmodule_example6_1Pair hα hβ)
    (Or.inl (mapsTo_lyapunovNormAttainingSubmodule_example6_1Pair hα hβ 0)) hσ
/-- For $0 < |\alpha|, |\beta| < 1$, `example6_1Pair α β` is stable at $\sigma$ iff $\sigma$ is
generic. -/
theorem isSwitchedStableAt_example6_1Pair_iff_isGenericSignal {α β : ℝ} (hα : |α| < 1)
    (hβ : |β| < 1) (hα₀ : α ≠ 0) (hβ₀ : β ≠ 0) {σ : ℕ → Fin 2} :
    IsSwitchedStableAt (example6_1Pair α β) σ ↔ IsGenericSignal σ := by
  refine ⟨fun hstab ↦ isGenericSignal_iff.mpr fun k ↦ ?_,
    isSwitchedStableAt_example6_1Pair_of_isGenericSignal hα hβ⟩
  by_contra hfin; rw [Set.not_infinite] at hfin; let N₀ : ℕ := hfin.toFinset.sup id + 1
  have hcard : ∀ n ≥ N₀, ((Finset.range n).filter (fun t ↦ σ t = k)).card = hfin.toFinset.card :=
    fun n hn ↦ by
      congr 1; ext t; rw [Finset.mem_filter, Finset.mem_range, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]; refine ⟨fun h ↦ h.2, fun htk ↦ ⟨?_, htk⟩⟩
      have hle : t ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr htk)
      omega
  have hcoord (i : Fin 2) {r : ℝ} (hr : r ≠ 0)
      (heq : ∀ n ≥ N₀, switchedProd (example6_1Pair α β) σ n i i = r ^ hfin.toFinset.card) :
      False := pow_ne_zero hfin.toFinset.card hr (tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSwitchedStableAt_iff.mp hstab) i) i).congr'
      (eventually_atTop.mpr ⟨N₀, fun n hn ↦ heq n hn⟩)))
  match k with
  | 0 => exact hcoord 1 hα₀ fun n hn ↦ by simp [switchedProd_example6_1Pair, hcard n hn]
  | 1 => exact hcoord 0 hβ₀ fun n hn ↦ by simp [switchedProd_example6_1Pair, hcard n hn]
/-- A recurrent switching signal stabilizes `example6_1Pair α β` ($|\alpha|, |\beta| < 1$) iff it is
neither constant $0$ nor constant $1$. -/
theorem isSwitchedStableAt_example6_1Pair_iff_of_isRecurrentPt {α β : ℝ} (hα : |α| < 1)
    (hβ : |β| < 1) {σ : ℕ → Fin 2} (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ) :
    IsSwitchedStableAt (example6_1Pair α β) σ ↔ σ ≠ (fun _ ↦ 0) ∧ σ ≠ (fun _ ↦ 1) := by
  refine ⟨fun hstab ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩, fun ⟨hne0, hne1⟩ ↦ ?_⟩
  · subst h0; exact zero_ne_one (tendsto_nhds_unique
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSwitchedStableAt_iff.mp hstab) 0) 0)
      (tendsto_const_nhds.congr fun n ↦ by simp [switchedProd_example6_1Pair]))
  · subst h1; exact zero_ne_one (tendsto_nhds_unique
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSwitchedStableAt_iff.mp hstab) 1) 1)
      (tendsto_const_nhds.congr fun n ↦ by simp [switchedProd_example6_1Pair]))
  · refine isSwitchedStableAt_example6_1Pair_of_isGenericSignal hα hβ
      (isGenericSignal_iff.mpr fun k ↦ ?_)
    have ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, σ t₀ = k := by by_contra! hall; match k with
      | 0 => exact hne1 (funext fun t ↦ match h : σ t with | 0 => (hall t h).elim | 1 => rfl)
      | 1 => exact hne0 (funext fun t ↦ match h : σ t with | 0 => rfl | 1 => (hall t h).elim)
    refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
    obtain ⟨m, hm_ge, hpref⟩ := (isRecurrentPt_shift_one_iff_atTop.mp hrec) (t₀ + 1) M
    exact ⟨m + t₀, (hpref t₀ (Nat.lt_succ_self t₀)).trans ht₀, by omega⟩
/-- The alternating periodic signal $\overline{(0, 1)}$ stabilizes `example6_1Pair α β` for
$|\alpha|, |\beta| < 1$. -/
theorem isSwitchedStableAt_example6_1Pair_periodic_zero_one {α β : ℝ} (hα : |α| < 1)
    (hβ : |β| < 1) :
    IsSwitchedStableAt (example6_1Pair α β) (periodicSignal Nat.zero_lt_two ![0, 1]) :=
  isSwitchedStableAt_example6_1Pair_of_isGenericSignal hα hβ
    ((isGenericSignal_periodicSignal_iff _ _).mpr fun k ↦ by
      fin_cases k <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩])
end Example6_1

/-! ### 2. Non-invariant norm-attaining lines and absolute stability -/

section Example6_2
/-- Planar matrix pair $S_0 = \mathrm{goldenScale} \bigl[\begin{smallmatrix} 1 & 0 \\ 1 & 1
\end{smallmatrix}\bigr]$, $S_1 = \frac{1}{2} \bigl[\begin{smallmatrix} 1 & 3/2 \\ 0 & 1
\end{smallmatrix}\bigr]$. -/
noncomputable def example6_2Pair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![goldenScale • Matrix.of ![![1, 0], ![1, 1]], (1 / 2 : ℝ) • Matrix.of ![![1, 3 / 2], ![0, 1]]]
theorem example6_2Pair_def : example6_2Pair = ![goldenScale • Matrix.of ![![1, 0], ![1, 1]],
    (1 / 2 : ℝ) • Matrix.of ![![1, 3 / 2], ![0, 1]]] := by rfl
@[simp] theorem example6_2Pair_zero :
    example6_2Pair 0 = goldenScale • Matrix.of ![![1, 0], ![1, 1]] := by rfl
@[simp] theorem example6_2Pair_one :
    example6_2Pair 1 = (1 / 2 : ℝ) • Matrix.of ![![1, 3 / 2], ![0, 1]] := by rfl
private lemma ex6_2_zero_quad : (1 - (example6_2Pair 0)ᵀ * 1 * example6_2Pair 0).PosSemidef ∧
    lyapunovOpNorm 1 (example6_2Pair 0) = 1 ∧
    ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 0) ↔
      goldenScale * x 0 + (-1) * x 1 = 0 := by
  refine quad_line_lyapunov goldenScale_pos (Or.inr (by norm_num)) fun x ↦ ?_
  rw [show 1 - (example6_2Pair 0)ᵀ * 1 * example6_2Pair 0 =
      Matrix.of ![![1 - 2 * goldenScale ^ 2, -goldenScale ^ 2],
        ![-goldenScale ^ 2, 1 - goldenScale ^ 2]] by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example6_2Pair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (-(1 + goldenScale) * x 0 ^ 2 - x 1 ^ 2) * goldenScale_sq_add_self
private lemma ex6_2_one_quad : (1 - (example6_2Pair 1)ᵀ * 1 * example6_2Pair 1).PosSemidef ∧
    lyapunovOpNorm 1 (example6_2Pair 1) = 1 ∧
    ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 1) ↔
      2 * x 0 + (-1) * x 1 = 0 := by
  refine quad_line_lyapunov (by norm_num : (0 : ℝ) < 3 / 16) (Or.inl (by norm_num)) fun x ↦ ?_
  rw [show 1 - (example6_2Pair 1)ᵀ * 1 * example6_2Pair 1 =
      Matrix.of ![![(3 / 4 : ℝ), -3 / 8], ![-3 / 8, 3 / 16]] by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [example6_2Pair, Matrix.mul_apply, Fin.sum_univ_two]]
  simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring
/-- $I_2$ is a common weak Lyapunov matrix for `example6_2Pair`. -/
theorem isCommonWeakLyapunov_example6_2Pair : IsCommonWeakLyapunov example6_2Pair 1 :=
  isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with | 0 => ex6_2_zero_quad.1 | 1 => ex6_2_one_quad.1⟩
/-- Euclidean operator norm $\|S_0\|_2 = 1$ for `example6_2Pair`. -/
theorem lyapunovOpNorm_example6_2Pair_zero : lyapunovOpNorm 1 (example6_2Pair 0) = 1 :=
  ex6_2_zero_quad.2.1
/-- Euclidean operator norm $\|S_1\|_2 = 1$ for `example6_2Pair`. -/
theorem lyapunovOpNorm_example6_2Pair_one : lyapunovOpNorm 1 (example6_2Pair 1) = 1 :=
  ex6_2_one_quad.2.1
/-- Norm-attaining line $\mathbb{K}(S_0) = \{x \in \mathbb{R}^2 \mid x_0 = \frac{\sqrt{5}+1}{2}
x_1\}$ for `example6_2Pair`. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_2Pair_zero (x : Fin 2 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 0) ↔
      x 0 = ((Real.sqrt 5 + 1) / 2) * x 1 := by
  rw [ex6_2_zero_quad.2.2]; have hrec : goldenScale * ((Real.sqrt 5 + 1) / 2) = 1 := by
    rw [goldenScale_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  exact ⟨fun h ↦ by linear_combination -x 0 * hrec + ((Real.sqrt 5 + 1) / 2) * h,
    fun hx0 ↦ by rw [hx0]; linear_combination x 1 * hrec⟩
/-- Norm-attaining line $\mathbb{K}(S_1) = \{x \in \mathbb{R}^2 \mid x_1 = 2 x_0\}$ for
`example6_2Pair`. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_2Pair_one (x : Fin 2 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 1) ↔ x 1 = 2 * x 0 := by
  rw [ex6_2_one_quad.2.2]; constructor <;> intro h <;> linarith
/-- Trivial intersection $\mathbb{K}(S_0) \cap \mathbb{K}(S_1) = \{0\}$ for `example6_2Pair`. -/
theorem inf_lyapunovNormAttainingSubmodule_example6_2Pair :
    PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 0) ⊓
      PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [Submodule.mem_inf, mem_lyapunovNormAttainingSubmodule_example6_2Pair_zero,
    mem_lyapunovNormAttainingSubmodule_example6_2Pair_one] at hx
  have hx0 : x 0 = 0 := by
    nlinarith [hx.1, hx.2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hx1 : x 1 = 0 := by linarith [hx.2, hx0]
  ext i; fin_cases i <;> assumption
/-- Non-invariance of $\mathbb{K}(S_0)$ under $S_0$ for `example6_2Pair`. -/
theorem not_mapsTo_lyapunovNormAttainingSubmodule_example6_2Pair_zero :
    ¬ ∀ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 0),
      example6_2Pair 0 *ᵥ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 0) := by
  intro hinv; let v : Fin 2 → ℝ := ![(Real.sqrt 5 + 1) / 2, 1]
  have hSv := (mem_lyapunovNormAttainingSubmodule_example6_2Pair_zero _).mp
    (hinv v ((mem_lyapunovNormAttainingSubmodule_example6_2Pair_zero v).mpr (by simp [v])))
  rw [show (example6_2Pair 0 *ᵥ v) 0 = goldenScale * ((Real.sqrt 5 + 1) / 2) by
      simp [v, example6_2Pair_zero, mulVec, dotProduct],
    show (example6_2Pair 0 *ᵥ v) 1 = goldenScale * ((Real.sqrt 5 + 3) / 2) by
      simp [v, example6_2Pair_zero, mulVec, dotProduct]; ring, goldenScale_eq] at hSv
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5, hSv]
/-- Non-invariance of $\mathbb{K}(S_1)$ under $S_1$ for `example6_2Pair`. -/
theorem not_mapsTo_lyapunovNormAttainingSubmodule_example6_2Pair_one :
    ¬ ∀ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 1),
      example6_2Pair 1 *ᵥ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_2Pair 1) := by
  intro hinv
  have hv := (mem_lyapunovNormAttainingSubmodule_example6_2Pair_one ![1, 2]).mpr (by norm_num)
  have hSv := (mem_lyapunovNormAttainingSubmodule_example6_2Pair_one _).mp (hinv ![1, 2] hv)
  norm_num [example6_2Pair_one, mulVec, dotProduct, Fin.sum_univ_two] at hSv
/-- Spectral radius $\rho(S_0) = \mathrm{goldenScale}$ for `example6_2Pair`. -/
theorem perronRoot_example6_2Pair_zero : perronRoot (example6_2Pair 0) = goldenScale := by
  rw [perronRoot_fin_two_of_offDiag_zero (Or.inl (by simp [example6_2Pair]))]
  simp [example6_2Pair, abs_of_pos goldenScale_pos]
/-- Spectral radius $\rho(S_1) = 1 / 2$ for `example6_2Pair`. -/
theorem perronRoot_example6_2Pair_one : perronRoot (example6_2Pair 1) = 1 / 2 := by
  rw [perronRoot_fin_two_of_offDiag_zero (Or.inr (by simp [example6_2Pair]))]
  norm_num [example6_2Pair]
/-- Individual subsystem asymptotic stability $\rho(S_0) < 1$ and $\rho(S_1) < 1$ for
`example6_2Pair`. -/
theorem perronRoot_example6_2Pair_lt_one :
    perronRoot (example6_2Pair 0) < 1 ∧ perronRoot (example6_2Pair 1) < 1 :=
  ⟨perronRoot_example6_2Pair_zero.trans_lt goldenScale_lt_one,
    by rw [perronRoot_example6_2Pair_one]; norm_num⟩
/-- Generic recurrent stability of `example6_2Pair` away from the alternating period-$2$ orbit. -/
theorem isSwitchedStableAt_example6_2Pair_of_isGenericSignal_of_isRecurrentPt {σ : ℕ → Fin 2}
    (hσ : IsGenericSignal σ) (hrec : Dynamics.IsRecurrentPt (shift (1 : ℕ)) σ)
    (hne₀ : σ ≠ periodicSignal Nat.zero_lt_two ![0, 1])
    (hne₁ : σ ≠ periodicSignal Nat.zero_lt_two ![1, 0]) :
    IsSwitchedStableAt example6_2Pair σ := by
  have hL := isCommonWeakLyapunov_example6_2Pair
  have hK : (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 0) ⊓
      (isCommonWeakLyapunov_iff.mp hL).1.lyapunovUnitSubmodule
        ((isCommonWeakLyapunov_iff.mp hL).2 1) = ⊥ := by
    rw [PosDef.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule PosDef.one
        ((isCommonWeakLyapunov_iff.mp hL).2 0) lyapunovOpNorm_example6_2Pair_zero,
      PosDef.lyapunovUnitSubmodule_eq_lyapunovNormAttainingSubmodule PosDef.one
        ((isCommonWeakLyapunov_iff.mp hL).2 1) lyapunovOpNorm_example6_2Pair_one]
    exact inf_lyapunovNormAttainingSubmodule_example6_2Pair
  exact isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt hL hK hσ hrec hne₀ hne₁
/-- Product spectral radius bound $\rho(S_0 S_1) < 1$ for `example6_2Pair`. -/
theorem perronRoot_example6_2Pair_mul_lt_one :
    perronRoot (example6_2Pair 0 * example6_2Pair 1) < 1 := by
  let r₁ := goldenScale * (7 + Real.sqrt 33) / 8; let r₂ := goldenScale * (7 - Real.sqrt 33) / 8
  have hP : example6_2Pair 0 * example6_2Pair 1 =
      Matrix.of ![![goldenScale / 2, 3 * goldenScale / 4],
        ![goldenScale / 2, 5 * goldenScale / 4]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example6_2Pair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hs33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  rw [hP, perronRoot_fin_two_eq_max (r₁ := r₁) (r₂ := r₂)
    (by simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [r₁, r₂]
        ring)
    (by simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp only [r₁, r₂]
        linear_combination (-goldenScale ^ 2 / 64) * hs33), max_lt_iff, abs_lt, abs_lt]
  have hb : 5 < Real.sqrt 33 ∧ Real.sqrt 33 < 23 / 4 ∧ Real.sqrt 5 < 9 / 4 :=
    ⟨by nlinarith [hs33, Real.sqrt_nonneg 33], by nlinarith [hs33, Real.sqrt_nonneg 33],
      by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [r₁, r₂] <;>
    nlinarith [goldenScale_eq, goldenScale_pos, hb.1, hb.2.1, hb.2.2]
/-- Absolute stability of `example6_2Pair`. -/
theorem isAbsolutelyStable_example6_2Pair : IsAbsolutelyStable example6_2Pair :=
  (isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one isCommonWeakLyapunov_example6_2Pair).mpr
    ⟨perronRoot_example6_2Pair_lt_one.1, perronRoot_example6_2Pair_lt_one.2,
      perronRoot_example6_2Pair_mul_lt_one⟩
/-- Every switching signal $\sigma : \mathbb{N} \to \mathrm{Fin}\,2$ stabilizes `example6_2Pair`. -/
theorem isSwitchedStableAt_example6_2Pair (σ : ℕ → Fin 2) : IsSwitchedStableAt example6_2Pair σ :=
  isAbsolutelyStable_iff.mp isAbsolutelyStable_example6_2Pair σ
end Example6_2

/-! ### 3. Spatial triple, sharp $Q_\sigma$ classification, and counterexample -/

section Example6_3
/-- Spatial matrix triple with $S_0$ rotating $(x_1, x_2)$ and scaling $x_0$ by $\alpha$, and
$S_1 = \mathrm{diag}(\alpha, \alpha, 1)$, $S_2 = \mathrm{diag}(\alpha, 1, \alpha)$. -/
def example6_3Triple (α : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![Matrix.of ![![α, 0, 0], ![0, 0, -1], ![0, 1, 0]], diagonal ![α, α, 1], diagonal ![α, 1, α]]
theorem example6_3Triple_def (α : ℝ) :
    example6_3Triple α = ![Matrix.of ![![α, 0, 0], ![0, 0, -1], ![0, 1, 0]],
      diagonal ![α, α, 1], diagonal ![α, 1, α]] := by rfl
@[simp] theorem example6_3Triple_zero (α : ℝ) :
    example6_3Triple α 0 = Matrix.of ![![α, 0, 0], ![0, 0, -1], ![0, 1, 0]] := by rfl
@[simp] theorem example6_3Triple_one (α : ℝ) : example6_3Triple α 1 = diagonal ![α, α, 1] := by rfl
@[simp] theorem example6_3Triple_two (α : ℝ) : example6_3Triple α 2 = diagonal ![α, 1, α] := by rfl
private lemma one_sub_conj_ex6_3_zero (α : ℝ) :
    1 - (example6_3Triple α 0)ᵀ * 1 * example6_3Triple α 0 = diagonal ![1 - α ^ 2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example6_3Triple, Matrix.mul_apply, Fin.sum_univ_three, sq]
private lemma ex6_3_zero {α : ℝ} (hα : |α| < 1) :
    (1 - (example6_3Triple α 0)ᵀ * 1 * example6_3Triple α 0).PosSemidef ∧
      lyapunovOpNorm 1 (example6_3Triple α 0) = 1 := by
  have hα2 : α ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  exact diag_sub_lyapunov (one_sub_conj_ex6_3_zero α)
    (fun i ↦ by fin_cases i <;> simp; linarith) (i₀ := 1) rfl
private lemma ex6_3_one {α : ℝ} (hα : |α| < 1) :
    (1 - (diagonal ![α, α, 1])ᵀ * 1 * diagonal ![α, α, 1]).PosSemidef ∧
      lyapunovOpNorm 1 (diagonal ![α, α, 1]) = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (diagonal ![α, α, 1]) ↔
        ∀ i, |![α, α, 1] i| < 1 → x i = 0 :=
  diagonal_lyapunov (fun i ↦ by fin_cases i <;> simp [hα.le]) (i₀ := 2) rfl
private lemma ex6_3_two {α : ℝ} (hα : |α| < 1) :
    (1 - (diagonal ![α, 1, α])ᵀ * 1 * diagonal ![α, 1, α]).PosSemidef ∧
      lyapunovOpNorm 1 (diagonal ![α, 1, α]) = 1 ∧
      ∀ x, x ∈ PosDef.one.lyapunovNormAttainingSubmodule (diagonal ![α, 1, α]) ↔
        ∀ i, |![α, 1, α] i| < 1 → x i = 0 :=
  diagonal_lyapunov (fun i ↦ by fin_cases i <;> simp [hα.le]) (i₀ := 1) rfl
/-- Under $|\alpha| < 1$, $I_3$ is a common weak Lyapunov matrix for `example6_3Triple α`. -/
theorem isCommonWeakLyapunov_example6_3Triple {α : ℝ} (hα : |α| < 1) :
    IsCommonWeakLyapunov (example6_3Triple α) 1 :=
  isCommonWeakLyapunov_iff.mpr ⟨PosDef.one, fun k ↦ match k with
    | 0 => (ex6_3_zero hα).1 | 1 => (ex6_3_one hα).1 | 2 => (ex6_3_two hα).1⟩
/-- Each generator of `example6_3Triple α` ($|\alpha| < 1$) has Euclidean operator norm $1$. -/
theorem lyapunovOpNorm_example6_3Triple {α : ℝ} (hα : |α| < 1) (k : Fin 3) :
    lyapunovOpNorm 1 (example6_3Triple α k) = 1 :=
  match k with | 0 => (ex6_3_zero hα).2 | 1 => (ex6_3_one hα).2.1 | 2 => (ex6_3_two hα).2.1
/-- Norm-attaining plane $\mathbb{K}(S_0) = \{x \in \mathbb{R}^3 \mid x_0 = 0\}$ for
$|\alpha| < 1$. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_3Triple_zero {α : ℝ} (hα : |α| < 1)
    (x : Fin 3 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 0) ↔ x 0 = 0 := by
  have hne : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by rwa [sq_lt_one_iff_abs_lt_one]))
  rw [mem_lyapunovNormAttaining_of_diag (lyapunovOpNorm_example6_3Triple hα 0)
    (one_sub_conj_ex6_3_zero α)]
  exact ⟨fun h ↦ (mul_eq_zero.mp (h 0)).resolve_left hne, fun hx0 i ↦ by fin_cases i <;> simp [hx0]⟩
/-- Norm-attaining axis $\mathbb{K}(S_1) = \{x \in \mathbb{R}^3 \mid x_0 = x_1 = 0\}$ for
$|\alpha| < 1$. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_3Triple_one {α : ℝ} (hα : |α| < 1)
    (x : Fin 3 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 1) ↔
      x 0 = 0 ∧ x 1 = 0 := by
  rw [example6_3Triple_one, (ex6_3_one hα).2.2]
  exact ⟨fun h ↦ ⟨h 0 (by simpa), h 1 (by simpa)⟩, fun ⟨h0, h1⟩ i hi ↦ by fin_cases i <;> simp_all⟩
/-- Norm-attaining axis $\mathbb{K}(S_2) = \{x \in \mathbb{R}^3 \mid x_0 = x_2 = 0\}$ for
$|\alpha| < 1$. -/
theorem mem_lyapunovNormAttainingSubmodule_example6_3Triple_two {α : ℝ} (hα : |α| < 1)
    (x : Fin 3 → ℝ) :
    x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 2) ↔
      x 0 = 0 ∧ x 2 = 0 := by
  rw [example6_3Triple_two, (ex6_3_two hα).2.2]
  exact ⟨fun h ↦ ⟨h 0 (by simpa), h 2 (by simpa)⟩, fun ⟨h0, h2⟩ i hi ↦ by fin_cases i <;> simp_all⟩
/-- Trivial intersection $\mathbb{K}(S_1) \cap \mathbb{K}(S_2) = \{0\}$ for $|\alpha| < 1$. -/
theorem inf_lyapunovNormAttainingSubmodule_example6_3Triple_one_two {α : ℝ} (hα : |α| < 1) :
    PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 1) ⊓
      PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 2) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [Submodule.mem_inf, mem_lyapunovNormAttainingSubmodule_example6_3Triple_one hα,
    mem_lyapunovNormAttainingSubmodule_example6_3Triple_two hα] at hx
  ext i; fin_cases i <;> [exact hx.1.1; exact hx.1.2; exact hx.2.2]
/-- Forward invariance of $\mathbb{K}(S_1)$ under $S_1$ for $|\alpha| < 1$. -/
theorem mapsTo_lyapunovNormAttainingSubmodule_example6_3Triple_one {α : ℝ} (hα : |α| < 1) :
    ∀ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 1),
      example6_3Triple α 1 *ᵥ x ∈
        PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 1) := fun x hx ↦ by
  rw [mem_lyapunovNormAttainingSubmodule_example6_3Triple_one hα] at hx ⊢
  simp [mulVec_diagonal, hx.1, hx.2]
/-- Forward invariance of $\mathbb{K}(S_2)$ under $S_2$ for $|\alpha| < 1$. -/
theorem mapsTo_lyapunovNormAttainingSubmodule_example6_3Triple_two {α : ℝ} (hα : |α| < 1) :
    ∀ x ∈ PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 2),
      example6_3Triple α 2 *ᵥ x ∈
        PosDef.one.lyapunovNormAttainingSubmodule (example6_3Triple α 2) := fun x hx ↦ by
  rw [mem_lyapunovNormAttainingSubmodule_example6_3Triple_two hα] at hx ⊢
  simp [mulVec_diagonal, hx.1, hx.2]
private def ex6_3Step (k : Fin 3) (st : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  match k with
  | 0 => (st.1, st.2.1, !st.2.2)
  | 1 => if st.2.2 then (st.1, st.2.1 + 1, true) else (st.1 + 1, st.2.1, false)
  | 2 => if st.2.2 then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false)
private def ex6_3State (σ : ℕ → Fin 3) : ℕ → ℕ × ℕ × Bool
  | 0 => (0, 0, false)
  | n + 1 => ex6_3Step (σ n) (ex6_3State σ n)
private lemma ex6_3State_monotone (σ : ℕ → Fin 3) :
    Monotone (fun n ↦ (ex6_3State σ n).1) ∧ Monotone (fun n ↦ (ex6_3State σ n).2.1) := by
  refine ⟨monotone_nat_of_le_succ fun n ↦ ?_, monotone_nat_of_le_succ fun n ↦ ?_⟩ <;>
  · dsimp only [ex6_3State]; rcases ex6_3State σ n with ⟨a, b, sw⟩
    match σ n with | 0 => simp [ex6_3Step] | 1 | 2 => cases sw <;> simp [ex6_3Step]
private lemma ex6_3State_sum_eq_card (σ : ℕ → Fin 3) (n : ℕ) :
    (ex6_3State σ n).1 + (ex6_3State σ n).2.1 =
      ((Finset.range n).filter (fun t ↦ σ t = 1 ∨ σ t = 2)).card := by
  induction n with
  | zero => simp [ex6_3State]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]; dsimp only [ex6_3State]
    rcases heq : ex6_3State σ n with ⟨a, b, sw⟩; rw [heq] at ih; dsimp only at ih
    match σ n with | 0 => simp [ex6_3Step, ih] | 1 | 2 => cases sw <;> simp [ex6_3Step] <;> omega
private lemma switchedProd_example6_3Triple_shape (α : ℝ) (σ : ℕ → Fin 3) (n : ℕ) :
    ∃ s₁ s₂ : ℝ, s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧
      switchedProd (example6_3Triple α) σ n =
        if (ex6_3State σ n).2.2 then
          Matrix.of ![![α ^ n, 0, 0],
            ![0, 0, s₂ * α ^ (ex6_3State σ n).2.1], ![0, s₁ * α ^ (ex6_3State σ n).1, 0]]
        else
          Matrix.of ![![α ^ n, 0, 0],
            ![0, s₁ * α ^ (ex6_3State σ n).1, 0], ![0, 0, s₂ * α ^ (ex6_3State σ n).2.1]] := by
  induction n with
  | zero => exact ⟨1, 1, one_pow 2, one_pow 2,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [ex6_3State]⟩
  | succ n ih =>
    obtain ⟨s₁, s₂, hs₁, hs₂, hM⟩ := ih; rw [switchedProd_succ, hM]
    have hk : σ n = 0 ∨ σ n = 1 ∨ σ n = 2 := by generalize σ n = k; fin_cases k <;> simp
    have hsw : (ex6_3State σ n).2.2 = false ∨ (ex6_3State σ n).2.2 = true := by
      cases (ex6_3State σ n).2.2 <;> simp
    rcases hk with hk | hk | hk <;> rcases hsw with hsw | hsw <;> simp only [ex6_3State, hk]
    · exact ⟨s₁, -s₂, hs₁, by nlinarith [hs₂], by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ex6_3Step, hsw, example6_3Triple, Matrix.mul_apply, Fin.sum_univ_three, pow_succ']⟩
    · exact ⟨-s₁, s₂, by nlinarith [hs₁], hs₂, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ex6_3Step, hsw, example6_3Triple, Matrix.mul_apply, Fin.sum_univ_three, pow_succ']⟩
    all_goals
      exact ⟨s₁, s₂, hs₁, hs₂, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ex6_3Step, hsw, example6_3Triple, pow_succ', mul_left_comm]⟩
private lemma gram_switchedProd_example6_3Triple (α : ℝ) (σ : ℕ → Fin 3) (n : ℕ) :
    (switchedProd (example6_3Triple α) σ n)ᵀ * 1 * switchedProd (example6_3Triple α) σ n =
      diagonal ![α ^ (2 * n), α ^ (2 * (ex6_3State σ n).1),
        α ^ (2 * (ex6_3State σ n).2.1)] := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hM⟩ := switchedProd_example6_3Triple_shape α σ n
  rw [mul_one, hM]; cases (ex6_3State σ n).2.2 <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ← sq, ← pow_mul, mul_pow, hs₁, hs₂, mul_comm 2]
private lemma monotone_nat_eventually_const_of_bdd :
    ∀ (B : ℕ) {c : ℕ → ℕ}, Monotone c → (∀ m, c m ≤ B) → ∃ k₀ : ℕ, ∀ᶠ m in atTop, c m = k₀
  | 0, _, _, hB => ⟨0, Eventually.of_forall fun m ↦ Nat.eq_zero_of_le_zero (hB m)⟩
  | B + 1, c, hc, hB => by
    by_cases hex : ∃ m₀, c m₀ = B + 1
    · obtain ⟨m₀, hm₀⟩ := hex
      exact ⟨B + 1, eventually_atTop.mpr ⟨m₀, fun m hm ↦ le_antisymm (hB m) (hm₀ ▸ hc hm)⟩⟩
    · push Not at hex; exact monotone_nat_eventually_const_of_bdd B hc fun m ↦ by
        specialize hB m; specialize hex m; omega
private lemma monotone_nat_eventually_const_or_tendsto_atTop {c : ℕ → ℕ} (hc : Monotone c) :
    (∃ k₀ : ℕ, ∀ᶠ m in atTop, c m = k₀) ∨ Tendsto c atTop atTop := by
  by_cases hbdd : ∃ B : ℕ, ∀ m : ℕ, c m ≤ B
  · obtain ⟨B, hB⟩ := hbdd; exact Or.inl (monotone_nat_eventually_const_of_bdd B hc hB)
  · push Not at hbdd; exact Or.inr (tendsto_atTop.mpr fun B ↦
      let ⟨m₀, hm₀⟩ := hbdd B
      eventually_atTop.mpr ⟨m₀, fun _ hm ↦ le_trans (Nat.le_of_lt hm₀) (hc hm)⟩)
private lemma tendsto_sq_pow_of_eventually_const (α : ℝ) {c : ℕ → ℕ} {k₀ : ℕ}
    (hev : ∀ᶠ m in atTop, c m = k₀) :
    Tendsto (fun m ↦ α ^ (2 * c m)) atTop (𝓝 ((|α| ^ k₀) ^ 2)) :=
  tendsto_const_nhds.congr' (hev.mono fun m hm ↦ by
    dsimp only; rw [hm, ← pow_mul, mul_comm k₀ 2, pow_mul, pow_mul, sq_abs])
private lemma tendsto_sq_pow_of_tendsto_atTop {α : ℝ} (hα : |α| < 1) {c : ℕ → ℕ}
    (htop : Tendsto c atTop atTop) :
    Tendsto (fun m ↦ α ^ (2 * c m)) atTop (𝓝 ((0 : ℝ) ^ 2)) := by
  have hα2 : α ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  rw [zero_pow two_ne_zero]
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg α) hα2).comp htop).congr
    fun m ↦ (pow_mul α 2 (c m)).symm
private lemma quadRoot_example6_3Triple_eq {α : ℝ} (hα : |α| < 1)
    (hL : IsCommonWeakLyapunov (example6_3Triple α) 1) {σ : ℕ → Fin 3} {d₁ d₂ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h1 : Tendsto (fun m ↦ α ^ (2 * (ex6_3State σ m).1)) atTop (𝓝 (d₁ ^ 2)))
    (h2 : Tendsto (fun m ↦ α ^ (2 * (ex6_3State σ m).2.1)) atTop (𝓝 (d₂ ^ 2))) :
    switchedLimitQuadRoot (example6_3Triple α) 1 hL σ = diagonal ![0, d₁, d₂] := by
  obtain ⟨M, hM⟩ := switchedMatrixOmegaLimit_nonempty hL σ
  obtain ⟨n_sub, hn_mono, hn_lim⟩ := mem_switchedMatrixOmegaLimit_iff_exists_strictMono.mp hM
  have hcont_gram : Continuous fun N : Matrix (Fin 3) (Fin 3) ℝ ↦ Nᵀ * 1 * N := by fun_prop
  have hcont_diag : Continuous (diagonal : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) := by fun_prop
  have h0_lim := tendsto_sq_pow_of_tendsto_atTop hα tendsto_id
  have hvec : Tendsto (fun m : ℕ ↦ (![α ^ (2 * m), α ^ (2 * (ex6_3State σ m).1),
      α ^ (2 * (ex6_3State σ m).2.1)] : Fin 3 → ℝ))
      atTop (𝓝 fun i : Fin 3 ↦ (![0, d₁, d₂] i) ^ 2) :=
    tendsto_pi_nhds.mpr fun i ↦ by fin_cases i <;> [exact h0_lim; exact h1; exact h2]
  have hall := ((hcont_diag.tendsto _).comp hvec).congr fun m ↦
    (gram_switchedProd_example6_3Triple α σ m).symm
  have hM_eq : Mᵀ * 1 * M = diagonal fun i : Fin 3 ↦ (![0, d₁, d₂] i) ^ 2 :=
    tendsto_nhds_unique ((hcont_gram.tendsto M).comp hn_lim) (hall.comp hn_mono.tendsto_atTop)
  rw [switchedLimitQuadRoot_eq_of_mem hL hM, hM_eq,
    posSemidefRpow_half_diagonal_sq fun i ↦ by fin_cases i <;> simp [hd₁, hd₂]]
/-- Any switching signal with infinitely many $(1, 2)$ or $(2, 1)$ transitions stabilizes
`example6_3Triple α` ($|\alpha| < 1$). -/
theorem isSwitchedStableAt_example6_3Triple_of_infinite_transitions {α : ℝ} (hα : |α| < 1)
    {σ : ℕ → Fin 3}
    (hinf : {n : ℕ | (σ n = 1 ∧ σ (n + 1) = 2) ∨ (σ n = 2 ∧ σ (n + 1) = 1)}.Infinite) :
    IsSwitchedStableAt (example6_3Triple α) σ := by
  have hL := isCommonWeakLyapunov_example6_3Triple hα
  have hadj : ∀ {n : ℕ}, ((σ n = 1 ∧ σ (n + 1) = 2) ∨ (σ n = 2 ∧ σ (n + 1) = 1)) →
      (ex6_3State σ (n + 2)).1 = (ex6_3State σ n).1 + 1 ∧
        (ex6_3State σ (n + 2)).2.1 = (ex6_3State σ n).2.1 + 1 := fun {n} h ↦ by
    change (ex6_3Step (σ (n + 1)) (ex6_3Step (σ n) (ex6_3State σ n))).1 = _ ∧
      (ex6_3Step (σ (n + 1)) (ex6_3Step (σ n) (ex6_3State σ n))).2.1 = _
    rcases ex6_3State σ n with ⟨a, b, sw⟩
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> cases sw <;> simp [h0, h1, ex6_3Step]
  have htop : ∀ {c : ℕ → ℕ}, Monotone c →
      (∀ {n}, ((σ n = 1 ∧ σ (n + 1) = 2) ∨ (σ n = 2 ∧ σ (n + 1) = 1)) → c (n + 2) = c n + 1) →
      Tendsto c atTop atTop := fun hc hinc ↦
    (monotone_nat_eventually_const_or_tendsto_atTop hc).resolve_left fun ⟨k₀, hk₀⟩ ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hk₀; obtain ⟨n, hn, hgt⟩ := hinf.exists_gt N
      have := hN n hgt.le; have := hN (n + 2) (by omega); have := hinc hn; omega
  obtain ⟨ha_m, hb_m⟩ := ex6_3State_monotone σ
  rw [isSwitchedStableAt_iff_switchedLimitQuadRoot_eq_zero hL,
    quadRoot_example6_3Triple_eq hα hL le_rfl le_rfl
      (tendsto_sq_pow_of_tendsto_atTop hα (htop ha_m fun h ↦ (hadj h).1))
      (tendsto_sq_pow_of_tendsto_atTop hα (htop hb_m fun h ↦ (hadj h).2))]
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Sharp classification of $Q_\sigma$ for every generic signal $\sigma$ on `example6_3Triple α`
($|\alpha| < 1$): $Q_\sigma \in \{0, \mathrm{diag}(0, |\alpha|^{k_0}, 0),
\mathrm{diag}(0, 0, |\alpha|^{j_0})\}$ has rank at most $1$ and governs asymptotic Euclidean
trajectory norms. -/
theorem example6_3_quadRoot_of_isGenericSignal {α : ℝ} (hα : |α| < 1)
    (hL : IsCommonWeakLyapunov (example6_3Triple α) 1) {σ : ℕ → Fin 3}
    (hσ : IsGenericSignal σ) :
    let Q := switchedLimitQuadRoot (example6_3Triple α) 1 hL σ
    (Q = 0 ∨ (∃ k₀ : ℕ, Q = diagonal ![0, |α| ^ k₀, 0]) ∨
        (∃ j₀ : ℕ, Q = diagonal ![0, 0, |α| ^ j₀])) ∧
      Module.finrank ℝ (LinearMap.range Q.mulVecLin) ≤ 1 ∧
      (∀ x : Fin 3 → ℝ, x 1 = 0 → x 2 = 0 → x ∈ LinearMap.ker Q.mulVecLin) ∧
      LinearMap.range Q.mulVecLin ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (0 : Fin 3)) ∧
      (∀ x : Fin 3 → ℝ,
        Tendsto (fun n ↦ lyapunovVecNorm 1 (switchedProd (example6_3Triple α) σ n *ᵥ x)) atTop
          (𝓝 ‖WithLp.toLp 2 (Q *ᵥ x)‖)) := by
  dsimp only; set Q := switchedLimitQuadRoot (example6_3Triple α) 1 hL σ
  obtain ⟨ha_mono, hb_mono⟩ := ex6_3State_monotone σ
  have ha_dic := monotone_nat_eventually_const_or_tendsto_atTop ha_mono
  have hb_dic := monotone_nat_eventually_const_or_tendsto_atTop hb_mono
  have hnot_both : ¬ ((∃ k₀ : ℕ, ∀ᶠ m in atTop, (ex6_3State σ m).1 = k₀) ∧
      (∃ j₀ : ℕ, ∀ᶠ m in atTop, (ex6_3State σ m).2.1 = j₀)) := by
    rintro ⟨⟨k₀, hk₀⟩, ⟨j₀, hj₀⟩⟩
    obtain ⟨s, hs_sub, hs_card⟩ :=
      (isGenericSignal_iff.mp hσ 1).exists_subset_card_eq (k₀ + j₀ + 1)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hk₀.and hj₀)
    let N := max N₁ (s.sup id + 1); obtain ⟨haN, hbN⟩ := hN₁ N (le_max_left _ _)
    have hsum := ex6_3State_sum_eq_card σ N; rw [haN, hbN] at hsum
    have hle : k₀ + j₀ + 1 ≤ ((Finset.range N).filter (fun t ↦ σ t = 1 ∨ σ t = 2)).card := by
      rw [← hs_card]; refine Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ?_, Or.inl (hs_sub ht)⟩
      have hle1 : t ≤ s.sup id := Finset.le_sup (f := id) ht
      have hle2 : s.sup id + 1 ≤ N := le_max_right _ _
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hle1) hle2
    omega
  have ⟨d₁, d₂, hQ, hd, hcases⟩ : ∃ d₁ d₂ : ℝ, Q = diagonal ![0, d₁, d₂] ∧ (d₁ = 0 ∨ d₂ = 0) ∧
      (Q = 0 ∨ (∃ k₀ : ℕ, Q = diagonal ![0, |α| ^ k₀, 0]) ∨
        (∃ j₀ : ℕ, Q = diagonal ![0, 0, |α| ^ j₀])) := by
    rcases ha_dic with ⟨k₀, hk₀⟩ | ha_top
    · have hb_top := hb_dic.resolve_left fun hb_c ↦ hnot_both ⟨⟨k₀, hk₀⟩, hb_c⟩
      have hQk : Q = _ := quadRoot_example6_3Triple_eq hα hL (pow_nonneg (abs_nonneg α) k₀) le_rfl
        (tendsto_sq_pow_of_eventually_const α hk₀) (tendsto_sq_pow_of_tendsto_atTop hα hb_top)
      exact ⟨|α| ^ k₀, 0, hQk, Or.inr rfl, Or.inr (Or.inl ⟨k₀, hQk⟩)⟩
    · rcases hb_dic with ⟨j₀, hj₀⟩ | hb_top
      · have hQj : Q = _ := quadRoot_example6_3Triple_eq hα hL le_rfl (pow_nonneg (abs_nonneg α) j₀)
          (tendsto_sq_pow_of_tendsto_atTop hα ha_top) (tendsto_sq_pow_of_eventually_const α hj₀)
        exact ⟨0, |α| ^ j₀, hQj, Or.inl rfl, Or.inr (Or.inr ⟨j₀, hQj⟩)⟩
      · have hQ0 : Q = _ := quadRoot_example6_3Triple_eq hα hL le_rfl le_rfl
          (tendsto_sq_pow_of_tendsto_atTop hα ha_top) (tendsto_sq_pow_of_tendsto_atTop hα hb_top)
        exact ⟨0, 0, hQ0, Or.inl rfl,
          Or.inl (by rw [hQ0]; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩
  have hspan (v : Fin 3 → ℝ) (hv : ∀ x, ∃ c : ℝ, Q *ᵥ x = c • v) :
      Module.finrank ℝ (LinearMap.range Q.mulVecLin) ≤ 1 :=
    (Submodule.finrank_mono (t := Submodule.span ℝ {v}) fun y hy ↦ by
      rw [LinearMap.mem_range] at hy; obtain ⟨x, rfl⟩ := hy; obtain ⟨c, hc⟩ := hv x
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩).trans
      ((finrank_span_le_card _).trans (by simp))
  refine ⟨hcases, hd.elim (fun h1 ↦ hspan ![0, 0, 1] fun x ↦ ⟨d₂ * x 2, by
      ext i; fin_cases i <;> simp [hQ, h1, mulVec_diagonal]⟩)
    (fun h2 ↦ hspan ![0, 1, 0] fun x ↦ ⟨d₁ * x 1, by
      ext i; fin_cases i <;> simp [hQ, h2, mulVec_diagonal]⟩),
    fun x hx1 hx2 ↦ by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext i; fin_cases i <;> simp [hQ, mulVec_diagonal, hx1, hx2],
    by rintro _ ⟨x, rfl⟩; simp [hQ, LinearMap.mem_ker, mulVec_diagonal],
    tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot hL σ⟩
/-- Counterexample at $\alpha = 1 / 2$ with generic periodic signal $\overline{(0, 1, 0, 1, 0, 2)}$
having zero $(1, 2)$ and $(2, 1)$ transitions yet $Q_\sigma = 0$. -/
theorem example6_3_generic_finite_transitions_counterexample :
    let α : ℝ := 1 / 2
    let hL : IsCommonWeakLyapunov (example6_3Triple α) 1 :=
      isCommonWeakLyapunov_example6_3Triple (by norm_num : |(1 / 2 : ℝ)| < 1)
    let σ : ℕ → Fin 3 := periodicSignal (by omega : 0 < 6) ![0, 1, 0, 1, 0, 2]
    let Q := switchedLimitQuadRoot (example6_3Triple α) 1 hL σ
    |α| < 1 ∧ IsGenericSignal σ ∧
      {n : ℕ | σ n = 1 ∧ σ (n + 1) = 2} = ∅ ∧ {n : ℕ | σ n = 2 ∧ σ (n + 1) = 1} = ∅ ∧
      IsSwitchedStableAt (example6_3Triple α) σ ∧ Q = 0 ∧
      (¬ ∃ k₀ j₀ : ℕ, Q = diagonal ![0, α ^ k₀, α ^ j₀]) ∧
      LinearMap.ker Q.mulVecLin = ⊤ ∧
      (LinearMap.ker Q.mulVecLin : Set (Fin 3 → ℝ)) ≠ {x | x 1 = 0 ∧ x 2 = 0} ∧
      LinearMap.range Q.mulVecLin = ⊥ ∧
      (LinearMap.range Q.mulVecLin : Set (Fin 3 → ℝ)) ≠ {x | x 0 = 0} := by
  dsimp only; set α : ℝ := 1 / 2; have hα : |α| < 1 := by norm_num [α]
  let hL : IsCommonWeakLyapunov (example6_3Triple α) 1 := isCommonWeakLyapunov_example6_3Triple hα
  let w : Fin 6 → Fin 3 := ![0, 1, 0, 1, 0, 2]
  set σ : ℕ → Fin 3 := periodicSignal (by omega : 0 < 6) w
  set Q := switchedLimitQuadRoot (example6_3Triple α) 1 hL σ
  have hgen : IsGenericSignal σ := (isGenericSignal_periodicSignal_iff _ _).mpr fun k ↦ by
    fin_cases k <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨5, rfl⟩]
  have hno_adj : ∀ a b : Fin 3, (∀ r : Fin 6, ¬ (w r = a ∧ w ⟨(r.val + 1) % 6,
      Nat.mod_lt _ (by omega)⟩ = b)) → {n : ℕ | σ n = a ∧ σ (n + 1) = b} = ∅ := fun a b hc ↦ by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, σ,
      periodicSignal_apply]
    rw [show (⟨(n + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
      ⟨(n % 6 + 1) % 6, Nat.mod_lt _ (by omega)⟩ from Fin.ext (Nat.add_mod n 1 6)]
    exact hc ⟨n % 6, Nat.mod_lt n (by omega)⟩
  have hstab : IsSwitchedStableAt (example6_3Triple α) σ := by
    rw [isSwitchedStableAt_periodicSignal_iff]
    have hP₆ : finWordProd (example6_3Triple α) w = switchedProd (example6_3Triple α) σ 6 := by
      rw [switchedProd_eq_finWordProd]; congr 1; ext i
      fin_cases i <;> simp [σ, periodicSignal_apply]
    have hst6 : ex6_3State σ 6 = (2, 1, true) := by
      simp only [ex6_3State, ex6_3Step, σ, periodicSignal_apply]; decide
    have hpd : (1 - (finWordProd (example6_3Triple α) w)ᵀ * 1 *
        finWordProd (example6_3Triple α) w).PosDef := by
      rw [show 1 - (finWordProd (example6_3Triple α) w)ᵀ * 1 *
          finWordProd (example6_3Triple α) w = diagonal ![(4095 / 4096 : ℝ), 15 / 16, 3 / 4] by
        rw [hP₆, gram_switchedProd_example6_3Triple, hst6]
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [α, diagonal_apply]]
      exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    exact (perronRoot_le_lyapunovOpNorm PosDef.one _).trans_lt
      ((posDef_sub_conj_iff_lyapunovOpNorm_lt_one PosDef.one).mp hpd)
  have hQ0 : Q = 0 := (isSwitchedStableAt_iff_switchedLimitQuadRoot_eq_zero hL σ).mp hstab
  have hker : LinearMap.ker Q.mulVecLin = ⊤ := by rw [hQ0, mulVecLin_zero, LinearMap.ker_zero]
  have hrng : LinearMap.range Q.mulVecLin = ⊥ := by rw [hQ0, mulVecLin_zero, LinearMap.range_zero]
  refine ⟨hα, hgen, hno_adj 1 2 fun r ↦ by fin_cases r <;> decide,
    hno_adj 2 1 fun r ↦ by fin_cases r <;> decide, hstab, hQ0, ?_, hker, ?_, hrng, ?_⟩
  · rintro ⟨k₀, _, hdiag⟩; rw [hQ0] at hdiag
    exact pow_ne_zero k₀ (by norm_num [α]) (congrFun (congrFun hdiag 1) 1).symm
  · rw [hker]; intro heq; exact one_ne_zero ((heq ▸ Set.mem_univ (![0, 1, 0] : Fin 3 → ℝ) :
      (![0, 1, 0] : Fin 3 → ℝ) ∈ {x | x 1 = 0 ∧ x 2 = 0})).1
  · rw [hrng]; intro heq
    have hm := (Set.ext_iff.mp heq (![0, 1, 0] : Fin 3 → ℝ)).mpr rfl
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℝ).mp hm) 1)
end Example6_3

/-! ### 4. Planar absolute stability via product spectral radius -/

section Example6_4
/-- Planar matrix pair $S_0 = \frac{1}{2} \bigl[\begin{smallmatrix} 1 & 0 \\ 3/2 & -1
\end{smallmatrix}\bigr]$, $S_1 = \mathrm{goldenScale} \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1
\end{smallmatrix}\bigr]$. -/
noncomputable def example6_4Pair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![(1 / 2 : ℝ) • Matrix.of ![![1, 0], ![3 / 2, -1]], goldenScale • Matrix.of ![![1, 1], ![0, 1]]]
theorem example6_4Pair_def :
    example6_4Pair = ![(1 / 2 : ℝ) • Matrix.of ![![1, 0], ![3 / 2, -1]],
      goldenScale • Matrix.of ![![1, 1], ![0, 1]]] := by rfl
@[simp] theorem example6_4Pair_zero :
    example6_4Pair 0 = (1 / 2 : ℝ) • Matrix.of ![![1, 0], ![3 / 2, -1]] := by rfl
@[simp] theorem example6_4Pair_one :
    example6_4Pair 1 = goldenScale • Matrix.of ![![1, 1], ![0, 1]] := by rfl
private lemma ex6_4_zero_quad :
    (1 - (example6_4Pair 0)ᵀ * 1 * example6_4Pair 0).PosSemidef ∧
      lyapunovOpNorm 1 (example6_4Pair 0) = 1 := by
  have h := quad_line_lyapunov (A := example6_4Pair 0) (c := 3 / 16) (a := 1) (b := 2)
    (by norm_num) (Or.inl one_ne_zero) fun x ↦ by
      rw [show 1 - (example6_4Pair 0)ᵀ * 1 * example6_4Pair 0 =
          Matrix.of ![![(3 / 16 : ℝ), 3 / 8], ![3 / 8, 3 / 4]] by
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [example6_4Pair, Matrix.mul_apply, Fin.sum_univ_two]]
      simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
  exact ⟨h.1, h.2.1⟩
private lemma golden_upper_quad :
    (1 - (goldenScale • Matrix.of ![![(1 : ℝ), 1], ![0, 1]])ᵀ * 1 *
        (goldenScale • Matrix.of ![![(1 : ℝ), 1], ![0, 1]])).PosSemidef ∧
      lyapunovOpNorm 1 (goldenScale • Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) = 1 := by
  let U := goldenScale • Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have h := quad_line_lyapunov (A := U) (c := goldenScale) (a := 1) (b := -goldenScale)
    goldenScale_pos (Or.inl one_ne_zero) fun x ↦ by
      rw [show 1 - Uᵀ * 1 * U = Matrix.of ![![1 - goldenScale ^ 2, -goldenScale ^ 2],
          ![-goldenScale ^ 2, 1 - 2 * goldenScale ^ 2]] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
          ring]
      simp only [dotProduct, Fin.sum_univ_two, mulVec, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linear_combination (-x 0 ^ 2 - (1 + goldenScale) * x 1 ^ 2) * goldenScale_sq_add_self
  exact ⟨h.1, h.2.1⟩
/-- $I_2$ is a common weak Lyapunov matrix for `example6_4Pair`. -/
theorem isCommonWeakLyapunov_example6_4Pair : IsCommonWeakLyapunov example6_4Pair 1 :=
  isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with | 0 => ex6_4_zero_quad.1 | 1 => golden_upper_quad.1⟩
/-- Euclidean operator norm $\|S_0\|_2 = 1$ for `example6_4Pair`. -/
theorem lyapunovOpNorm_example6_4Pair_zero : lyapunovOpNorm 1 (example6_4Pair 0) = 1 :=
  ex6_4_zero_quad.2
/-- Euclidean operator norm $\|S_1\|_2 = 1$ for `example6_4Pair`. -/
theorem lyapunovOpNorm_example6_4Pair_one : lyapunovOpNorm 1 (example6_4Pair 1) = 1 :=
  golden_upper_quad.2
/-- Spectral radius $\rho(S_0) = 1 / 2$ for `example6_4Pair`. -/
theorem perronRoot_example6_4Pair_zero : perronRoot (example6_4Pair 0) = 1 / 2 := by
  rw [perronRoot_fin_two_of_offDiag_zero (Or.inl (by simp [example6_4Pair]))]
  norm_num [example6_4Pair]
/-- Spectral radius $\rho(S_1) = \mathrm{goldenScale}$ for `example6_4Pair`. -/
theorem perronRoot_example6_4Pair_one : perronRoot (example6_4Pair 1) = goldenScale := by
  rw [perronRoot_fin_two_of_offDiag_zero (Or.inr (by simp [example6_4Pair]))]
  simp [example6_4Pair, abs_of_pos goldenScale_pos]
/-- Product spectral radius $\rho(S_0 S_1) = \mathrm{goldenScale}$ for `example6_4Pair`. -/
theorem perronRoot_example6_4Pair_mul :
    perronRoot (example6_4Pair 0 * example6_4Pair 1) = goldenScale := by
  let P := Matrix.of ![![goldenScale / 2, goldenScale / 2], ![3 * goldenScale / 4, goldenScale / 4]]
  have hprod : example6_4Pair 0 * example6_4Pair 1 = P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, example6_4Pair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hprod, perronRoot_fin_two_eq_max (r₁ := goldenScale) (r₂ := -goldenScale / 4)
    (by simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
    (by simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring),
    abs_of_pos goldenScale_pos,
    abs_div, abs_neg, abs_of_pos goldenScale_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    max_eq_left_iff]
  linarith [goldenScale_pos]
/-- Absolute stability of `example6_4Pair`. -/
theorem isAbsolutelyStable_example6_4Pair : IsAbsolutelyStable example6_4Pair :=
  (isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one isCommonWeakLyapunov_example6_4Pair).mpr
    ⟨by rw [perronRoot_example6_4Pair_zero]; norm_num,
      perronRoot_example6_4Pair_one.trans_lt goldenScale_lt_one,
      perronRoot_example6_4Pair_mul.trans_lt goldenScale_lt_one⟩
end Example6_4

/-! ### 5. Failure of transpose symmetrization -/

section Example6_5
/-- Upper-triangular golden-ratio matrix $A = \mathrm{goldenScale}
\bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr]$. -/
noncomputable def example6_5Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  goldenScale • Matrix.of ![![1, 1], ![0, 1]]
theorem example6_5Matrix_def :
    example6_5Matrix = goldenScale • Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- Singleton matrix family $\{A\}$ generated by `example6_5Matrix`. -/
noncomputable def example6_5Singleton : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ example6_5Matrix
theorem example6_5Singleton_def : example6_5Singleton = fun _ ↦ example6_5Matrix := by rfl
@[simp] theorem example6_5Singleton_apply (k : Fin 1) :
    example6_5Singleton k = example6_5Matrix := by rfl
/-- Transpose-symmetrized matrix pair $\{A, A^{\mathsf{T}}\}$ generated by `example6_5Matrix`. -/
noncomputable def example6_5Symm : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![example6_5Matrix, example6_5Matrixᵀ]
theorem example6_5Symm_def : example6_5Symm = ![example6_5Matrix, example6_5Matrixᵀ] := by rfl
@[simp] theorem example6_5Symm_zero : example6_5Symm 0 = example6_5Matrix := by rfl
@[simp] theorem example6_5Symm_one : example6_5Symm 1 = example6_5Matrixᵀ := by rfl
/-- $I_2$ is a common weak Lyapunov matrix for `example6_5Singleton`. -/
theorem isCommonWeakLyapunov_example6_5Singleton : IsCommonWeakLyapunov example6_5Singleton 1 :=
  isCommonWeakLyapunov_iff.mpr ⟨PosDef.one, fun _ ↦ golden_upper_quad.1⟩
/-- Euclidean operator norm $\|A\|_2 = 1$ for `example6_5Matrix`. -/
theorem lyapunovOpNorm_example6_5Matrix : lyapunovOpNorm 1 example6_5Matrix = 1 :=
  golden_upper_quad.2
/-- Generalized spectral radius $\rho(\{A\}) = \mathrm{goldenScale}$ for `example6_5Singleton`. -/
theorem generalizedSpectralRadius_example6_5Singleton :
    generalizedSpectralRadius example6_5Singleton = goldenScale := by
  rw [example6_5Singleton_def, generalizedSpectralRadius_singleton]
  exact perronRoot_example6_4Pair_one
/-- Gram spectral radius $\rho(A^{\mathsf{T}} A) = 1$ for `example6_5Matrix`. -/
theorem perronRoot_transpose_mul_example6_5Matrix :
    perronRoot (example6_5Matrixᵀ * example6_5Matrix) = 1 := by
  let G := Matrix.of ![![goldenScale ^ 2, goldenScale ^ 2], ![goldenScale ^ 2, 2 * goldenScale ^ 2]]
  have hG : example6_5Matrixᵀ * example6_5Matrix = G := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, example6_5Matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hsum : 1 + goldenScale ^ 4 = G 0 0 + G 1 1 := by
    change 1 + goldenScale ^ 4 = goldenScale ^ 2 + 2 * goldenScale ^ 2
    linear_combination (goldenScale ^ 2 - goldenScale - 1) * goldenScale_sq_add_self
  rw [hG, perronRoot_fin_two_eq_max hsum
    (by simp only [G, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring), abs_one,
    abs_of_nonneg (pow_nonneg goldenScale_pos.le 4), max_eq_left_iff]
  exact pow_le_one₀ goldenScale_pos.le goldenScale_lt_one.le
/-- Equality $\sqrt{\rho(A^{\mathsf{T}} A)} = 1$ for `example6_5Matrix`. -/
theorem sqrt_perronRoot_transpose_mul_example6_5Matrix :
    Real.sqrt (perronRoot (example6_5Matrixᵀ * example6_5Matrix)) = 1 := by
  rw [perronRoot_transpose_mul_example6_5Matrix, Real.sqrt_one]
/-- Generalized spectral radius $\rho(\{A, A^{\mathsf{T}}\}) = 1$ for `example6_5Symm`. -/
theorem generalizedSpectralRadius_example6_5Symm :
    generalizedSpectralRadius example6_5Symm = 1 := by
  have hL_symm : IsCommonWeakLyapunov example6_5Symm 1 :=
    isCommonWeakLyapunov_iff.mpr ⟨PosDef.one, fun k ↦ match k with
      | 0 => golden_upper_quad.1
      | 1 => by
        rw [show example6_5Symm 1 = example6_2Pair 0 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [example6_5Symm, example6_5Matrix]]
        exact ex6_2_zero_quad.1⟩
  refine le_antisymm hL_symm.generalizedSpectralRadius_le_one ?_
  have hge := perronRoot_finWordProd_rpow_le_generalizedSpectralRadius example6_5Symm
    (by omega : 1 ≤ 2) ![0, 1]
  rwa [show finWordProd example6_5Symm ![0, 1] = example6_5Matrixᵀ * example6_5Matrix by
    rw [finWordProd_two]; rfl, perronRoot_transpose_mul_example6_5Matrix, Real.one_rpow] at hge
/-- Strict gap $\rho(\{A, A^{\mathsf{T}}\}) \ne \rho(\{A\})$ under transpose symmetrization. -/
theorem generalizedSpectralRadius_example6_5Symm_ne :
    generalizedSpectralRadius example6_5Symm ≠ generalizedSpectralRadius example6_5Singleton := by
  rw [generalizedSpectralRadius_example6_5Symm, generalizedSpectralRadius_example6_5Singleton]
  exact ne_of_gt goldenScale_lt_one
/-- Singleton `{A}` is absolutely stable whereas its transpose symmetrization `{A, Aᵀ}` is not. -/
theorem isAbsolutelyStable_example6_5Singleton_and_not_symm :
    IsAbsolutelyStable example6_5Singleton ∧ ¬ IsAbsolutelyStable example6_5Symm := by
  rw [isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one,
    isAbsolutelyStable_iff_generalizedSpectralRadius_lt_one,
    generalizedSpectralRadius_example6_5Singleton, generalizedSpectralRadius_example6_5Symm]
  exact ⟨goldenScale_lt_one, lt_irrefl 1⟩
end Example6_5

/-! ### 6. Non-absolutely-stable golden-ratio pair with ergodic almost-sure stability -/

section Example6_6
/-- Planar golden-ratio transpose pair $S_0 = \mathrm{goldenScale} \bigl[\begin{smallmatrix} 1 & 0
\\ 1 & 1 \end{smallmatrix}\bigr]$, $S_1 = \mathrm{goldenScale} \bigl[\begin{smallmatrix} 1 & 1 \\
0 & 1 \end{smallmatrix}\bigr]$. -/
noncomputable def example6_6Pair : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![goldenScale • Matrix.of ![![1, 0], ![1, 1]], goldenScale • Matrix.of ![![1, 1], ![0, 1]]]
theorem example6_6Pair_def :
    example6_6Pair = ![goldenScale • Matrix.of ![![1, 0], ![1, 1]],
      goldenScale • Matrix.of ![![1, 1], ![0, 1]]] := by rfl
@[simp] theorem example6_6Pair_zero :
    example6_6Pair 0 = goldenScale • Matrix.of ![![1, 0], ![1, 1]] := by rfl
@[simp] theorem example6_6Pair_one :
    example6_6Pair 1 = goldenScale • Matrix.of ![![1, 1], ![0, 1]] := by rfl
/-- $I_2$ is a common weak Lyapunov matrix for `example6_6Pair`. -/
theorem isCommonWeakLyapunov_example6_6Pair : IsCommonWeakLyapunov example6_6Pair 1 :=
  isCommonWeakLyapunov_iff.mpr
    ⟨PosDef.one, fun k ↦ match k with | 0 => ex6_2_zero_quad.1 | 1 => golden_upper_quad.1⟩
/-- Euclidean operator norm $\|S_0\|_2 = 1$ for `example6_6Pair`. -/
theorem lyapunovOpNorm_example6_6Pair_zero : lyapunovOpNorm 1 (example6_6Pair 0) = 1 :=
  ex6_2_zero_quad.2.1
/-- Euclidean operator norm $\|S_1\|_2 = 1$ for `example6_6Pair`. -/
theorem lyapunovOpNorm_example6_6Pair_one : lyapunovOpNorm 1 (example6_6Pair 1) = 1 :=
  golden_upper_quad.2
/-- Spectral radius $\rho(S_0) = \mathrm{goldenScale}$ for `example6_6Pair`. -/
theorem perronRoot_example6_6Pair_zero : perronRoot (example6_6Pair 0) = goldenScale :=
  perronRoot_example6_2Pair_zero
/-- Spectral radius $\rho(S_1) = \mathrm{goldenScale}$ for `example6_6Pair`. -/
theorem perronRoot_example6_6Pair_one : perronRoot (example6_6Pair 1) = goldenScale :=
  perronRoot_example6_4Pair_one
/-- Product spectral radius $\rho(S_0 S_1) = 1$ for `example6_6Pair`. -/
theorem perronRoot_example6_6Pair_mul : perronRoot (example6_6Pair 0 * example6_6Pair 1) = 1 := by
  rw [show example6_6Pair 0 * example6_6Pair 1 = example6_5Matrixᵀ * example6_5Matrix by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example6_6Pair, example6_5Matrix, Matrix.mul_apply, Fin.sum_univ_two],
    perronRoot_transpose_mul_example6_5Matrix]
/-- Non-absolute stability of `example6_6Pair`. -/
theorem not_isAbsolutelyStable_example6_6Pair : ¬ IsAbsolutelyStable example6_6Pair := by
  rw [isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one isCommonWeakLyapunov_example6_6Pair,
    perronRoot_example6_6Pair_mul]
  rintro ⟨_, _, hlt⟩; exact lt_irrefl 1 hlt
/-- Almost-sure stability of `example6_6Pair` under any shift-ergodic probability measure $\mu$ not
concentrated on the period-$2$ alternating orbit $\{\overline{(0, 1)}, \overline{(1, 0)}\}$. -/
theorem ae_isSwitchedStableAt_example6_6Pair
    {μ : MeasureTheory.Measure (ℕ → Fin 2)} [MeasureTheory.IsProbabilityMeasure μ]
    (herg : Ergodic (shift (1 : ℕ)) μ)
    (hμ_alt : μ {periodicSignal Nat.zero_lt_two ![0, 1],
      periodicSignal Nat.zero_lt_two ![1, 0]} ≠ 1) :
    ∀ᵐ σ ∂μ, IsSwitchedStableAt example6_6Pair σ :=
  ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one isCommonWeakLyapunov_example6_6Pair
    (perronRoot_example6_6Pair_zero.trans_lt goldenScale_lt_one)
    (perronRoot_example6_6Pair_one.trans_lt goldenScale_lt_one) herg hμ_alt
end Example6_6

end Papers.arxiv_1108_0239
