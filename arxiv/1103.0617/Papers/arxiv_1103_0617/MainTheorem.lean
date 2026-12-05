module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: H. S. Özarslan and T. Arı,
"On the absolute matrix summability factors", arXiv:1103.0617 (v1),
https://arxiv.org/abs/1103.0617. Original paper copyright (c) 2011 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.LpMatrixClass
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1103_0617.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Necessary and Sufficient Conditions for Absolute Matrix Summability Factors

Main theorems of H. S. Özarslan and T. Arı, *On the absolute matrix summability factors*
(`arXiv:1103.0617v1`), characterizing multiplier sequences $(\mu_n)$ such that $\sum a_n \mu_n$ is
$|B|_k$-summable ($k \ge 1$) whenever $\sum a_n$ is $|A|_1$-summable.

## Main declarations

* **One-indexed $(\ell_1, \ell_k)$ matrix criterion**:
  `Papers.«arxiv-1103.0617».memMatrixClass_l1_memLpSeq_iff_bddAbove_row_zero` and
  `Papers.«arxiv-1103.0617».memMatrixClass_l1_memLpSeq_iff_row_zero`.
* **Closed-Graph continuity on $|A|_1$ and $|B|_k$ BK-spaces**:
  `Papers.«arxiv-1103.0617».absSummableFactorLM`,
  `Papers.«arxiv-1103.0617».absSummableFactorCLM`,
  `Papers.«arxiv-1103.0617».exists_norm_bound_of_absMatrixSummable_factor`, and
  `Papers.«arxiv-1103.0617».exists_rpow_bound_of_absMatrixSummable_factor`.
* **Necessity of the diagonal, forward-difference, and subdiagonal conditions**:
  `Papers.«arxiv-1103.0617».absMatrixSummable_factor_diag_bound`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factor_isBigO`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factor_fwdDelta_bound`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factor_subdiag_bound`, and
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_necessary`.
* **Main and tail operator matrices and sufficiency / sharp characterizations**:
  `Papers.«arxiv-1103.0617».factorMainMatrix`,
  `Papers.«arxiv-1103.0617».memMatrixClass_factorMainMatrix`,
  `Papers.«arxiv-1103.0617».summable_factorDecompTerm1`,
  `Papers.«arxiv-1103.0617».factorTailMatrix`,
  `Papers.«arxiv-1103.0617».matrixTransform_factorTailMatrix_eq`,
  `Papers.«arxiv-1103.0617».memMatrixClass_factorTailMatrix_of_eq16_summable`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_sufficient_of_eq16_summable`,
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff`, and
  `Papers.«arxiv-1103.0617».absMatrixSummable_factors_iff_of_bidiag_inv`.

## Source correspondence

* `main.tex` (`arXiv:1103.0617v1`):
  - Section 1, Lemma, eq. (4): `memMatrixClass_l1_memLpSeq_iff_bddAbove_row_zero`,
    `memMatrixClass_l1_memLpSeq_iff_row_zero`.
  - Section 2, Necessity, eq. (20): `absSummableFactorLM`, `absSummableFactorCLM`,
    `exists_norm_bound_of_absMatrixSummable_factor`,
    `exists_rpow_bound_of_absMatrixSummable_factor`.
  - Section 2, Theorem (Necessity), eqs. (9)–(13):
    `absMatrixSummable_factor_diag_bound`, `absMatrixSummable_factor_isBigO`,
    `absMatrixSummable_factor_fwdDelta_bound`, `absMatrixSummable_factor_subdiag_bound`,
    `absMatrixSummable_factors_necessary`.
  - Section 2, Theorem (Sufficiency and characterizations), eqs. (9)–(16), (24)–(27):
    `factorMainMatrix`, `matrixTransform_factorMainMatrix_eq`, `memMatrixClass_factorMainMatrix`,
    `summable_factorDecompTerm1`, `factorTailMatrix`, `matrixTransform_factorTailMatrix_eq`,
    `memMatrixClass_factorTailMatrix_of_eq16_summable`,
    `absMatrixSummable_factors_sufficient_of_eq16_summable`, `absMatrixSummable_factors_iff`,
    `absMatrixSummable_factors_iff_of_bidiag_inv`.

## Formalization Notes

* In the Section 2 Theorem statement (`main.tex` lines 121–136), matrix conditions (12) and (13)
  are printed after "it is necessary that", although they fail trivially for $\lambda_n = 0$ on
  matrices violating (12) or (13) and are used as hypotheses on $A$ in the paper's proof (lines
  223 and 275); `absMatrixSummable_factors_necessary` takes (12) and (13) as hypotheses on $A$.
* In the displayed inequality after equation (20) (`main.tex` line 219, and similarly lines 225
  and 231), the first term is written $v^{k-1} b_{vv} |\lambda_v|^k$ without the exponent $k$ on
  $b_{vv}$, before dividing by $b_{vv}^k$ at line 237 to obtain the stated diagonal bound
  $|\lambda_v| = O(v^{1/k - 1} a_{vv} / b_{vv})$ (`absMatrixSummable_factor_diag_bound` and
  `absMatrixSummable_factor_isBigO`).
* In the piecewise definition of $c_{nv}$ (`main.tex` line 369) and equation (25) (`main.tex`
  line 385), $\Delta_v(\hat{b}_{nv} \lambda_v)$ is printed without the circumflex on $b_{nv}$ at
  line 369 and the factor $n^{1 - 1/k}$ is printed without its $k$-th power $n^{k-1}$ in equation
  (25); `factorMainMatrix` and `memMatrixClass_factorMainMatrix` formalize the intended
  $(\ell_1, \ell_k)$ column estimate.
* In equation (27) (`main.tex` line 418), bounding the strictly below-subdiagonal remainder
  $T_n(2)$ via condition (16) yields the column series
  $\sum_{n=r+2}^\infty n^{k-1} (b_{nn} |\lambda_n| / a_{nn})^k$, whereas condition (9) bounds each
  individual summand by $O(1)$ rather than ensuring summability of that series. We formalize:
  (i) sufficiency under condition (16) together with summability of
  $n^{k-1} (b_{nn} |\lambda_n| / a_{nn})^k$
  (`absMatrixSummable_factors_sufficient_of_eq16_summable`),
  (ii) the unconditional equivalence with conditions (9)–(11) whenever $\hat{A}'$ is bidiagonal so
  $T_n(2)$ vanishes identically, which covers all Riesz matrices
  (`absMatrixSummable_factors_iff_of_bidiag_inv`), and
  (iii) the sharp necessary-and-sufficient characterization for all positive normal matrices
  satisfying (12)–(15) in terms of `MemMatrixClass (factorTailMatrix A B k μ)`
  (`absMatrixSummable_factors_iff`).
-/

public section

open Filter Topology Asymptotics SequenceSpace
open scoped ENNReal BigOperators

namespace Papers.arxiv_1103_0617

/-! ### Section 1: One-indexed row specialization of Maddox's $(\ell_1, \ell_k)$ criterion -/

/-- One-indexed `BddAbove` specialization of the $(\ell_1, \ell_k)$ matrix characterization
(`1 ≤ k`) for real matrices with vanishing zeroth row (`∀ v, C 0 v = 0`). -/
theorem memMatrixClass_l1_memLpSeq_iff_bddAbove_row_zero {k : ℝ} (hk : 1 ≤ k) {C : ℕ → ℕ → ℝ}
    (hC₀ : ∀ v, C 0 v = 0) :
    MemMatrixClass C {x | MemL1Seq x} {x | MemLpSeq k x} ↔
      (∀ v, Summable fun n : ℕ ↦ |C (n + 1) v| ^ k) ∧
        BddAbove (Set.range fun v ↦ ∑' n : ℕ, |C (n + 1) v| ^ k) := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  rw [memMatrixClass_l1_memLpSeq_iff hk C]
  simp only [Real.norm_eq_abs]
  have hcol : (∀ v, Summable fun n : ℕ ↦ |C n v| ^ k) ↔
      ∀ v, Summable fun n : ℕ ↦ |C (n + 1) v| ^ k :=
    forall_congr' fun v ↦ (summable_nat_add_iff 1).symm
  rw [hcol]
  refine and_congr_right fun hc ↦ ?_
  have htsum : (fun v ↦ ∑' n : ℕ, |C n v| ^ k) = fun v ↦ ∑' n : ℕ, |C (n + 1) v| ^ k := by
    ext v
    have hv : Summable fun n : ℕ ↦ |C n v| ^ k := (summable_nat_add_iff 1).1 (hc v)
    rw [hv.tsum_eq_zero_add, hC₀ v, abs_zero, Real.zero_rpow hk0, zero_add]
  rw [htsum]

/-- One-indexed explicit-bound specialization of the $(\ell_1, \ell_k)$ matrix characterization
(`1 ≤ k`) for real matrices with vanishing zeroth row (`∀ v, C 0 v = 0`). -/
theorem memMatrixClass_l1_memLpSeq_iff_row_zero {k : ℝ} (hk : 1 ≤ k) {C : ℕ → ℕ → ℝ}
    (hC₀ : ∀ v, C 0 v = 0) :
    MemMatrixClass C {x | MemL1Seq x} {x | MemLpSeq k x} ↔
      (∀ v, Summable fun n : ℕ ↦ |C (n + 1) v| ^ k) ∧
        ∃ M : ℝ, ∀ v, (∑' n : ℕ, |C (n + 1) v| ^ k) ≤ M := by
  rw [memMatrixClass_l1_memLpSeq_iff_bddAbove_row_zero hk hC₀]
  exact ⟨fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, fun v ↦ hM ⟨v, rfl⟩⟩,
    fun ⟨hc, M, hM⟩ ↦ ⟨hc, M, Set.forall_mem_range.2 hM⟩⟩

/-! ### Section 2: Closed-Graph continuity on $|A|_1$ and $|B|_k$ BK-spaces -/

/-- Canonical `Fact (1 ≤ ENNReal.ofReal 1)` instance equipping `AbsSummableBKSpace A hA 1` with its
Banach BK-space topology and norm structure. -/
local instance instFactOneLeENNRealOfRealOne : Fact (1 ≤ ENNReal.ofReal 1) :=
  fact_one_le_ennreal_ofReal le_rfl

/-- Every vector in `AbsSummableBKSpace A hA k` (`1 ≤ k`) embeds to an `|A|_k`-summable sequence.
-/
theorem isAbsMatrixSummable_matrixDomainToSeqLM {A : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    {k : ℝ} (hk : 1 ≤ k) (X : AbsSummableBKSpace A hA k) :
    IsAbsMatrixSummable A k (matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k) X) := by
  have hmem : matrixDomainToSeqLM (seriesToSeriesMatrix A)
      (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k) X ∈
      Set.range (matrixDomainToSeqLM (seriesToSeriesMatrix A)
        (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM k)) := ⟨X, rfl⟩
  rwa [range_absSummableBKSpace hA hk] at hmem

/-- Linear multiplier operator `AbsSummableBKSpace A hA 1 →ₗ[ℝ] AbsSummableBKSpace B hB k` induced
by a sequence `μ` mapping every `|A|_1`-summable series `a` to a `|B|_k`-summable series `a * μ`. -/
noncomputable def absSummableFactorLM {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsTriangleMatrix B) {k : ℝ} (hk : 1 ≤ k) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    AbsSummableBKSpace A hA 1 →ₗ[ℝ] AbsSummableBKSpace B hB k := by
  let ιA := matrixDomainToSeqLM (seriesToSeriesMatrix A)
    (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1)
  let ιB := matrixDomainToSeqLM (seriesToSeriesMatrix B)
    (IsTriangleMatrix.seriesToSeriesMatrix hB) (weightedLpToSeqLM k)
  have hιB_inj : Function.Injective ιB :=
    matrixDomainToSeqLM_injective (IsTriangleMatrix.seriesToSeriesMatrix hB)
      (weightedLpToSeqLM_injective k)
  let f : AbsSummableBKSpace A hA 1 → AbsSummableBKSpace B hB k := fun X ↦
    AbsSummableBKSpace.ofSummable hB hk
      (h_map (ιA X) (isAbsMatrixSummable_matrixDomainToSeqLM hA le_rfl X))
  have hf (X : AbsSummableBKSpace A hA 1) : ιB (f X) = fun n ↦ ιA X n * μ n :=
    matrixDomainToSeqLM_ofSummable hB hk _
  exact
    { toFun := f
      map_add' X Y := hιB_inj <| by ext n; simp only [map_add, hf, Pi.add_apply, add_mul]
      map_smul' c X := hιB_inj <| by
        ext n; simp only [RingHom.id_apply, map_smul, hf, Pi.smul_apply, smul_eq_mul, mul_assoc] }

@[simp] theorem matrixDomainToSeqLM_absSummableFactorLM {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsTriangleMatrix B) {k : ℝ} (hk : 1 ≤ k) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n))
    (X : AbsSummableBKSpace A hA 1) :
    matrixDomainToSeqLM (seriesToSeriesMatrix B) (IsTriangleMatrix.seriesToSeriesMatrix hB)
        (weightedLpToSeqLM k) (absSummableFactorLM hA hB hk h_map X) =
      fun n ↦ matrixDomainToSeqLM (seriesToSeriesMatrix A)
        (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1) X n * μ n :=
  matrixDomainToSeqLM_ofSummable hB hk _

/-- Continuous linear multiplier operator
`AbsSummableBKSpace A hA 1 →L[ℝ] AbsSummableBKSpace B hB k`, obtained from the Closed Graph Theorem
on Banach BK-spaces whenever `μ` maps `|A|_1`-summable series into `|B|_k`-summable series. -/
noncomputable def absSummableFactorCLM {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsTriangleMatrix B) {k : ℝ} [Fact (1 ≤ ENNReal.ofReal k)] {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    AbsSummableBKSpace A hA 1 →L[ℝ] AbsSummableBKSpace B hB k := by
  have hk : 1 ≤ k := ENNReal.one_le_ofReal.1 Fact.out
  let hBKA := isBKSpace_absSummableBKSpace hA 1
  let hBKB := isBKSpace_absSummableBKSpace hB k
  let L := absSummableFactorLM hA hB hk h_map
  refine { L with cont := L.continuous_of_seq_closed_graph fun u x y hux huy ↦ ?_ }
  refine hBKB.injective (funext fun n ↦ ?_)
  have h1 : Tendsto (fun m ↦ hBKB.coordCLM n (L (u m))) atTop (𝓝 (hBKB.coordCLM n y)) :=
    ((hBKB.coordCLM n).continuous.tendsto y).comp huy
  have hcoord : ∀ z : AbsSummableBKSpace A hA 1,
      hBKB.coordCLM n (L z) = hBKA.coordCLM n z * μ n := fun z ↦ by
    simp [L, IsBKSpace.coordCLM_apply]
  have h2 : Tendsto (fun m ↦ hBKB.coordCLM n (L (u m))) atTop (𝓝 (hBKB.coordCLM n (L x))) := by
    simp_rw [hcoord]
    exact (((hBKA.coordCLM n).continuous.mul continuous_const).tendsto x).comp hux
  rw [← hBKB.coordCLM_apply n y, ← hBKB.coordCLM_apply n (L x)]
  exact tendsto_nhds_unique h1 h2

@[simp] theorem matrixDomainToSeqLM_absSummableFactorCLM {A B : ℕ → ℕ → ℝ}
    (hA : IsTriangleMatrix A) (hB : IsTriangleMatrix B) {k : ℝ} [Fact (1 ≤ ENNReal.ofReal k)]
    {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n))
    (X : AbsSummableBKSpace A hA 1) :
    matrixDomainToSeqLM (seriesToSeriesMatrix B) (IsTriangleMatrix.seriesToSeriesMatrix hB)
        (weightedLpToSeqLM k) (absSummableFactorCLM hA hB h_map X) =
      fun n ↦ matrixDomainToSeqLM (seriesToSeriesMatrix A)
        (IsTriangleMatrix.seriesToSeriesMatrix hA) (weightedLpToSeqLM 1) X n * μ n :=
  matrixDomainToSeqLM_ofSummable hB (ENNReal.one_le_ofReal.1 Fact.out) _

/-- Closed-Graph norm inequality between the `|B|_k` and `|A|_1` BK-space norms (`1 ≤ k`): if `μ`
maps every `|A|_1`-summable series to a `|B|_k`-summable series, then there exists `M ≥ 0` bounding
the `|B|_k` norm of `a * μ` by `M` times the `|A|_1` norm of `a`. -/
theorem exists_norm_bound_of_absMatrixSummable_factor {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsTriangleMatrix B) {k : ℝ} (hk : 1 ≤ k) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    ∃ M ≥ 0, ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a →
      (|barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0| ^ k +
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) *
          |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (n + 1)| ^ k) ^ (1 / k) ≤
      M * ∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n| := by
  let : Fact (1 ≤ ENNReal.ofReal k) := fact_one_le_ennreal_ofReal hk
  let L := absSummableFactorCLM hA hB h_map
  refine ⟨‖L‖, norm_nonneg L, fun a ha ↦ ?_⟩
  let X := AbsSummableBKSpace.ofSummable hA le_rfl ha
  have hle : ‖L X‖ ≤ ‖L‖ * ‖X‖ := L.le_opNorm X
  rwa [norm_absSummableBKSpace_eq hB hk (L X), matrixDomainToSeqLM_absSummableFactorCLM,
    norm_absSummableBKSpace_one hA X, matrixDomainToSeqLM_ofSummable hA le_rfl ha] at hle

/-- `k`-th power form of `exists_norm_bound_of_absMatrixSummable_factor` (`1 ≤ k`). -/
theorem exists_rpow_bound_of_absMatrixSummable_factor {A B : ℕ → ℕ → ℝ} (hA : IsTriangleMatrix A)
    (hB : IsTriangleMatrix B) {k : ℝ} (hk : 1 ≤ k) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    ∃ M ≥ 0, ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a →
      |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0| ^ k +
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) *
          |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (n + 1)| ^ k ≤
      M ^ k * (∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n|) ^ k := by
  let : Fact (1 ≤ ENNReal.ofReal k) := fact_one_le_ennreal_ofReal hk
  let L := absSummableFactorCLM hA hB h_map
  refine ⟨‖L‖, norm_nonneg L, fun a ha ↦ ?_⟩
  let X := AbsSummableBKSpace.ofSummable hA le_rfl ha
  have hle : ‖L X‖ ^ k ≤ (‖L‖ * ‖X‖) ^ k :=
    Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm X) (zero_le_one.trans hk)
  rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg X), norm_absSummableBKSpace_rpow_eq hB hk (L X),
    matrixDomainToSeqLM_absSummableFactorCLM, norm_absSummableBKSpace_one hA X,
    matrixDomainToSeqLM_ofSummable hA le_rfl ha] at hle
  exact hle

/-! ### Section 3: Necessity of the summability-factor conditions -/

/-- Necessity of the diagonal growth bound `|μ_n| ≤ C * n^{1/k - 1} (A_{n,n} / B_{n,n})` (`n ≥ 1`)
for `μ` to map `|A|_1`-summable series into `|B|_k`-summable series (`1 ≤ k`). -/
theorem absMatrixSummable_factor_diag_bound {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n)) := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  obtain ⟨M, hM0, hM⟩ :=
    exists_norm_bound_of_absMatrixSummable_factor hA.isTriangleMatrix hB.isTriangleMatrix hk h_map
  refine ⟨2 * M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let a : ℕ → ℝ := unitSeq (m + 1) - unitSeq (m + 2)
  have ha : IsAbsMatrixSummable A 1 a := isAbsMatrixSummable_sub_unitSeq hA hA_mono (m + 1)
  have hsumB := (isAbsMatrixSummable_def B k _).1 (h_map a ha)
  have hterm_le : ((m + 1 : ℕ) : ℝ) ^ (k - 1) *
      |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (m + 1)| ^ k ≤
      |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0| ^ k +
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (k - 1) *
          |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (j + 1)| ^ k := by
    have h1 := hsumB.le_tsum m fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    linarith [Real.rpow_nonneg (abs_nonneg
      (barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0)) k]
  have hdiag : barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (m + 1) =
      B (m + 1) (m + 1) * μ (m + 1) := by
    have h := IsLowerTriangularMatrix.barDelta_sub_unitSeq_mul_eq
      hB.isLowerTriangular μ (m + 1) (m + 1)
    rwa [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl] at h
  have hrpow_le : (((m + 1 : ℕ) : ℝ) ^ (k - 1) * |B (m + 1) (m + 1) * μ (m + 1)| ^ k) ^ (1 / k) ≤
      (2 * M) * A (m + 1) (m + 1) := by
    rw [← hdiag]
    exact ((Real.rpow_le_rpow (by positivity) hterm_le (by positivity)).trans (hM a ha)).trans
      ((mul_le_mul_of_nonneg_left (tsum_abs_barDelta_sub_unitSeq_le hA hA_mono (m + 1))
        hM0).trans_eq (by ring))
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have hB_pos : 0 < B (m + 1) (m + 1) := hB.diag_pos (m + 1)
  have hlhs : (((m + 1 : ℕ) : ℝ) ^ (k - 1) * |B (m + 1) (m + 1) * μ (m + 1)| ^ k) ^ (1 / k) =
      ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / k) * (B (m + 1) (m + 1) * |μ (m + 1)|) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hm_pos.le, show (k - 1) * (1 / k) = 1 - 1 / k by field_simp [hk0],
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hk0, Real.rpow_one, abs_mul,
      abs_of_pos hB_pos]
  rw [hlhs] at hrpow_le
  have hmul := mul_le_mul_of_nonneg_left hrpow_le
    (div_nonneg (Real.rpow_nonneg hm_pos.le (1 / k - 1)) hB_pos.le)
  have hrp : ((m + 1 : ℕ) : ℝ) ^ (1 / k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / k) = 1 := by
    rw [← Real.rpow_add hm_pos, show (1 / k - 1) + (1 - 1 / k) = 0 by ring, Real.rpow_zero]
  have hcancel : (((m + 1 : ℕ) : ℝ) ^ (1 / k - 1) / B (m + 1) (m + 1)) *
      (((m + 1 : ℕ) : ℝ) ^ (1 - 1 / k) * (B (m + 1) (m + 1) * |μ (m + 1)|)) = |μ (m + 1)| := by
    calc (((m + 1 : ℕ) : ℝ) ^ (1 / k - 1) / B (m + 1) (m + 1)) *
          (((m + 1 : ℕ) : ℝ) ^ (1 - 1 / k) * (B (m + 1) (m + 1) * |μ (m + 1)|))
        = (((m + 1 : ℕ) : ℝ) ^ (1 / k - 1) * ((m + 1 : ℕ) : ℝ) ^ (1 - 1 / k)) *
            (B (m + 1) (m + 1) / B (m + 1) (m + 1)) * |μ (m + 1)| := by ring
      _ = |μ (m + 1)| := by rw [hrp, div_self hB_pos.ne', one_mul, one_mul]
  rw [hcancel] at hmul
  exact hmul.trans_eq (by ring)

/-- Asymptotic `IsBigO` form of `absMatrixSummable_factor_diag_bound`:
`μ =O[atTop] fun n ↦ n^{1/k - 1} * (A n n / B n n)`. -/
theorem absMatrixSummable_factor_isBigO {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    μ =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / k - 1) * (A n n / B n n) := by
  obtain ⟨C, hC⟩ := absMatrixSummable_factor_diag_bound hk hA hB hA_mono h_map
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) ^ (1 / k - 1) * (A n n / B n n) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _) (div_pos (hA.diag_pos n) (hB.diag_pos n))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le]
  exact (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpos.le)

private lemma summable_and_tsum_tail_le_of_rpow_bound {A B : ℕ → ℕ → ℝ} {k M R : ℝ} (hk : 1 ≤ k)
    (hM0 : 0 ≤ M) {a μ : ℕ → ℝ}
    (hB_sum : IsAbsMatrixSummable B k (fun n ↦ a n * μ n))
    (hbound : |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0| ^ k +
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k - 1) *
        |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (n + 1)| ^ k ≤
      M ^ k * (∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n|) ^ k)
    (hA_le : (∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n|) ≤ R)
    (v : ℕ) {g : ℕ → ℝ}
    (hg : ∀ m : ℕ,
      barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (v + 1 + m) = g m) :
    (Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) * |g m| ^ k) ∧
      (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) * |g m| ^ k) ≤ (M * R) ^ k := by
  have hsumB := (isAbsMatrixSummable_def B k _).1 hB_sum
  have hfn : (fun m : ℕ ↦ (((m + v) + 1 : ℕ) : ℝ) ^ (k - 1) *
      |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) ((m + v) + 1)| ^ k) =
      fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) * |g m| ^ k := by
    ext m; rw [show (m + v) + 1 = v + 1 + m by omega, hg m]
  have hsum_tail : Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) * |g m| ^ k := by
    rw [← hfn]; exact (summable_nat_add_iff v).2 hsumB
  refine ⟨hsum_tail, ?_⟩
  have hsplit := hsumB.sum_add_tsum_nat_add v
  have hpref_nn : 0 ≤ ∑ n ∈ Finset.range v, ((n + 1 : ℕ) : ℝ) ^ (k - 1) *
      |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) (n + 1)| ^ k :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have h0_nn : 0 ≤ |barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) 0| ^ k :=
    Real.rpow_nonneg (abs_nonneg _) _
  have hA_nn : 0 ≤ ∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n| :=
    tsum_nonneg fun _ ↦ abs_nonneg _
  have hrhs : M ^ k * (∑' n : ℕ, |barDelta (matrixTransform A (partialSum a)) n|) ^ k ≤
      (M * R) ^ k := by
    rw [Real.mul_rpow hM0 (hA_nn.trans hA_le)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_le (zero_le_one.trans hk))
      (Real.rpow_nonneg hM0 _)
  rw [← hfn]
  linarith

/-- Necessity of the column forward-difference bound
`∑_{n=v+1}^∞ n^{k-1} |Δ_v (B̂_{n,v} μ_v)|^k ≤ C * A_{v,v}^k` for `μ` to map `|A|_1`-summable
series into `|B|_k`-summable series (`1 ≤ k`). -/
theorem absMatrixSummable_factor_fwdDelta_bound {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
      ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C * (A v v) ^ k := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_rpow_bound_of_absMatrixSummable_factor hA.isTriangleMatrix hB.isTriangleMatrix hk h_map
  have hmain : ∀ v : ℕ, (Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
      (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          (2 * M) ^ k * (A v v) ^ k := fun v ↦ by
    let a : ℕ → ℝ := unitSeq v - unitSeq (v + 1)
    have ha : IsAbsMatrixSummable A 1 a := isAbsMatrixSummable_sub_unitSeq hA hA_mono v
    have hres := summable_and_tsum_tail_le_of_rpow_bound hk hM0 (h_map a ha) (hM a ha)
      (tsum_abs_barDelta_sub_unitSeq_le hA hA_mono v) v fun m ↦ by
        simpa only [a, Pi.sub_apply, ite_eq_right (show ¬ v + 1 + m < v by omega),
          ite_eq_right (show v + 1 + m ≠ v by omega)] using
          IsLowerTriangularMatrix.barDelta_sub_unitSeq_mul_eq
            hB.isLowerTriangular μ v (v + 1 + m)
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    rw [show M * (2 * A v v) = (2 * M) * A v v by ring,
      Real.mul_rpow (by positivity) (hA.diag_pos v).le]
  exact ⟨fun v ↦ (hmain v).1, (2 * M) ^ k, fun v ↦ (hmain v).2⟩

/-- Necessity of the shifted column bound
`∑_{n=v+1}^∞ n^{k-1} |B̂_{n,v+1} μ_{v+1}|^k ≤ C` for `μ` to map `|A|_1`-summable series into
`|B|_k`-summable series (`1 ≤ k`). -/
theorem absMatrixSummable_factor_subdiag_bound {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_rpow_bound_of_absMatrixSummable_factor hA.isTriangleMatrix hB.isTriangleMatrix hk h_map
  have hmain : ∀ v : ℕ, (Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
      |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ M ^ k := fun v ↦ by
    let a : ℕ → ℝ := unitSeq (v + 1)
    have ha : IsAbsMatrixSummable A 1 a := isAbsMatrixSummable_unitSeq_succ hA hA_mono hA_row v
    have hres := summable_and_tsum_tail_le_of_rpow_bound hk hM0 (h_map a ha) (hM a ha)
      (tsum_abs_barDelta_unitSeq_succ_le_one hA hA_mono hA_row v) v fun m ↦ by
        simpa only [a, ite_eq_right (show ¬ v + 1 + m ≤ v by omega)] using
          IsLowerTriangularMatrix.barDelta_unitSeq_succ_mul_eq
            hB.isLowerTriangular μ v (v + 1 + m)
    exact ⟨hres.1, by simpa only [mul_one] using hres.2⟩
  exact ⟨fun v ↦ (hmain v).1, M ^ k, fun v ↦ (hmain v).2⟩

/-- Combined necessity theorem for `(|A|_1, |B|_k)` summability factors (`1 ≤ k`) of positive
normal matrices `A, B` when `A` has nonincreasing columns below the diagonal and unit row sums. -/
theorem absMatrixSummable_factors_necessary {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) {μ : ℕ → ℝ}
    (h_map : ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n))) ∧
      ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
        ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
            C * (A v v) ^ k) ∧
      ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
        ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C) :=
  ⟨absMatrixSummable_factor_diag_bound hk hA hB hA_mono h_map,
    absMatrixSummable_factor_fwdDelta_bound hk hA hB hA_mono h_map,
    absMatrixSummable_factor_subdiag_bound hk hA hB hA_mono hA_row h_map⟩

/-! ### Section 4: Main and tail operator matrices, sufficiency, and sharp characterizations -/

private lemma abs_add_rpow_le {k : ℝ} (hk : 0 ≤ k) (x y : ℝ) :
    |x + y| ^ k ≤ (2 : ℝ) ^ k * (|x| ^ k + |y| ^ k) := by
  have h1 : |x + y| ^ k ≤ (2 * max |x| |y|) ^ k :=
    Real.rpow_le_rpow (abs_nonneg _)
      ((abs_add_le x y).trans (by linarith [le_max_left |x| |y|, le_max_right |x| |y|])) hk
  rw [Real.mul_rpow zero_le_two (le_trans (abs_nonneg x) (le_max_left _ _))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two k))
  rcases max_cases |x| |y| with ⟨hx, _⟩ | ⟨hy, _⟩
  · rw [hx]; linarith [Real.rpow_nonneg (abs_nonneg y) k]
  · rw [hy]; linarith [Real.rpow_nonneg (abs_nonneg x) k]

private lemma memLpSeq_add {k : ℝ} (hk : 0 ≤ k) {x y : ℕ → ℝ}
    (hx : MemLpSeq k x) (hy : MemLpSeq k y) : MemLpSeq k (x + y) := by
  rw [memLpSeq_def] at hx hy ⊢
  refine ((hx.add hy).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun n ↦ ?_
  simpa only [Pi.add_apply, Real.norm_eq_abs] using abs_add_rpow_le hk (x n) (y n)

private lemma memLpSeq_sub {k : ℝ} (hk : 0 ≤ k) {x y : ℕ → ℝ}
    (hx : MemLpSeq k x) (hy : MemLpSeq k y) : MemLpSeq k (x - y) := by
  have hneg : MemLpSeq k (-y) := by
    rw [memLpSeq_def] at hy ⊢; simpa only [Pi.neg_apply, norm_neg] using hy
  simpa only [sub_eq_add_neg] using memLpSeq_add hk hx hneg

private lemma abs_weight_mul_rpow {k : ℝ} (hk : 1 ≤ k) (n : ℕ) (u : ℝ) :
    |(n : ℝ) ^ (1 - 1 / k) * u| ^ k = (n : ℝ) ^ (k - 1) * |u| ^ k := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) (abs_nonneg u),
    ← Real.rpow_mul (Nat.cast_nonneg n), show (1 - 1 / k) * k = k - 1 by field_simp [hk0]]

/-- Lower-triangular auxiliary matrix `C = (c_{n,v})` realizing the rescaled first decomposition
term `n^{1 - 1/k} T_n(1)` as a matrix transformation of `barDelta (A(partialSum a))`. -/
noncomputable def factorMainMatrix (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (n v : ℕ) : ℝ :=
  if n = 0 ∨ v = 0 then 0 else if v < n then
    (n : ℝ) ^ (1 - 1 / k) * (fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v / A v v +
      seriesToSeriesMatrix B n (v + 1) * μ (v + 1) *
        ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))))
  else if v = n then (n : ℝ) ^ (1 - 1 / k) * (B n n * μ n / A n n) else 0

theorem factorMainMatrix_def (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (n v : ℕ) :
    factorMainMatrix A B k μ n v = if n = 0 ∨ v = 0 then 0 else if v < n then
      (n : ℝ) ^ (1 - 1 / k) * (fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v / A v v +
        seriesToSeriesMatrix B n (v + 1) * μ (v + 1) *
          ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))))
      else if v = n then (n : ℝ) ^ (1 - 1 / k) * (B n n * μ n / A n n) else 0 := (rfl)

@[simp] theorem factorMainMatrix_zero_row (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (v : ℕ) :
    factorMainMatrix A B k μ 0 v = 0 := by simp [factorMainMatrix_def]

@[simp] theorem factorMainMatrix_zero_col (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (n : ℕ) :
    factorMainMatrix A B k μ n 0 = 0 := by simp [factorMainMatrix_def]

/-- `factorMainMatrix A B k μ` is lower-triangular. -/
theorem isLowerTriangularMatrix_factorMainMatrix (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) :
    IsLowerTriangularMatrix (factorMainMatrix A B k μ) :=
  (isLowerTriangularMatrix_def _).2 fun n v hnv ↦ by
    rw [factorMainMatrix_def]; split_ifs <;> first | rfl | omega

/-- For `n ≥ 1`, applying `factorMainMatrix A B k μ` to `barDelta (A(partialSum a))` gives
`n^{1 - 1/k} * factorDecompTerm1 A B a μ n`. -/
theorem matrixTransform_factorMainMatrix_eq (A B : ℕ → ℕ → ℝ) (k : ℝ) (a μ : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    matrixTransform (factorMainMatrix A B k μ)
        (barDelta (matrixTransform A (partialSum a))) n =
      (n : ℝ) ^ (1 - 1 / k) * factorDecompTerm1 A B a μ n := by
  let dx := barDelta (matrixTransform A (partialSum a))
  rw [(isLowerTriangularMatrix_factorMainMatrix A B k μ).matrixTransform_apply,
    Finset.sum_range_succ]
  have hdiag : factorMainMatrix A B k μ n n * dx n =
      (n : ℝ) ^ (1 - 1 / k) * ((B n n * μ n / A n n) * dx n) := by
    rw [factorMainMatrix_def, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl n),
      ite_eq_left rfl]; ring
  have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext v; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hdiag, hrange, Finset.sum_insert (by simp), factorMainMatrix_zero_col, zero_mul, zero_add]
  have hIco : ∀ v ∈ Finset.Ico 1 n, factorMainMatrix A B k μ n v * dx v =
      (n : ℝ) ^ (1 - 1 / k) *
        ((fwdDelta (fun j ↦ seriesToSeriesMatrix B n j * μ j) v / A v v) * dx v +
          seriesToSeriesMatrix B n (v + 1) * μ (v + 1) *
            ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))) * dx v) := fun v hv ↦ by
    obtain ⟨hv1, hvn⟩ := Finset.mem_Ico.1 hv
    rw [factorMainMatrix_def, ite_eq_right (by omega), ite_eq_left hvn]; ring
  rw [Finset.sum_congr rfl hIco, ← Finset.mul_sum, Finset.sum_add_distrib, factorDecompTerm1_def]
  dsimp [dx]; ring

/-- Under the diagonal, forward-difference, subdiagonal, and adjacent-column bounds,
`factorMainMatrix A B k μ` belongs to the matrix class `(ℓ_1, ℓ_k)` (`1 ≤ k`). -/
theorem memMatrixClass_factorMainMatrix {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_adj : ∃ C₁₅ : ℝ, ∀ n : ℕ, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1)))
    {μ : ℕ → ℝ}
    (h_diag : ∃ C₉ : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C₉ * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n)))
    (h_fwd : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
      ∃ C₁₀ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C₁₀ * (A v v) ^ k)
    (h_sub : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      ∃ C₁₁ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C₁₁) :
    MemMatrixClass (factorMainMatrix A B k μ) {x | MemL1Seq x} {x | MemLpSeq k x} := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hk_nn : 0 ≤ k := zero_le_one.trans hk
  obtain ⟨C₁₅, hC₁₅⟩ := hA_adj; obtain ⟨C₉, hC₉⟩ := h_diag
  obtain ⟨h_fwd_sum, C₁₀, hC₁₀⟩ := h_fwd; obtain ⟨h_sub_sum, C₁₁, hC₁₁⟩ := h_sub
  let K₉ := max C₉ 0; let K₁₀ := max C₁₀ 0; let K₁₁ := max C₁₁ 0; let K₁₅ := max C₁₅ 0
  let M := K₉ ^ k + (2 : ℝ) ^ k * (K₁₀ + K₁₅ ^ k * K₁₁)
  have hM_nn : 0 ≤ M := by positivity
  have hcol : ∀ v : ℕ, (Summable fun n : ℕ ↦ |factorMainMatrix A B k μ (n + 1) v| ^ k) ∧
      (∑' n : ℕ, |factorMainMatrix A B k μ (n + 1) v| ^ k) ≤ M := fun v ↦ by
    cases v with
    | zero =>
      have hz : ∀ n : ℕ, |factorMainMatrix A B k μ (n + 1) 0| ^ k = 0 := fun n ↦ by
        rw [factorMainMatrix_zero_col, abs_zero, Real.zero_rpow hk0]
      simp only [hz, tsum_zero]
      exact ⟨summable_zero, hM_nn⟩
    | succ u =>
      let v := u + 1
      have hv1 : 1 ≤ v := Nat.succ_pos u
      have hAv : 0 < A v v := hA.diag_pos v
      have hBv : 0 < B v v := hB.diag_pos v
      have hAv1 : 0 < A (v + 1) (v + 1) := hA.diag_pos (v + 1)
      have hdom1 : Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v| ^ k := by
        have hfn : (fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v| ^ k) =
            fun m : ℕ ↦ ((A v v) ^ k)⁻¹ * (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
              |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) := by
          ext m; rw [abs_div, abs_of_pos hAv, Real.div_rpow (abs_nonneg _) hAv.le]; ring
        rw [hfn]; exact (h_fwd_sum v).mul_left _
      have hdom2 := (h_sub_sum v).mul_left (K₁₅ ^ k)
      have hdom := (hdom1.add hdom2).mul_left ((2 : ℝ) ^ k)
      have htail_le : ∀ m : ℕ, |factorMainMatrix A B k μ ((m + v) + 1) v| ^ k ≤
          (2 : ℝ) ^ k * (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
              |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v| ^ k +
            K₁₅ ^ k * (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
              |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k)) := fun m ↦ by
        have hidx : (m + v) + 1 = v + 1 + m := by omega
        rw [hidx, factorMainMatrix_def, ite_eq_right (by omega), ite_eq_left (by omega),
          abs_weight_mul_rpow hk]
        have hadj_le : |(A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))| ≤ K₁₅ := by
          rw [abs_div, abs_of_pos (mul_pos hAv hAv1), div_le_iff₀ (mul_pos hAv hAv1)]
          exact (hC₁₅ v).trans (mul_le_mul_of_nonneg_right (le_max_left C₁₅ 0)
            (mul_pos hAv hAv1).le)
        have hy_le : |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1) *
            ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1)))| ^ k ≤
            K₁₅ ^ k * |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k := by
          rw [abs_mul, mul_comm |seriesToSeriesMatrix _ _ _ * _| _,
            ← Real.mul_rpow (by positivity) (abs_nonneg _)]
          exact Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right hadj_le (abs_nonneg _)) hk_nn
        have hw_nn : 0 ≤ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hstep1 := mul_le_mul_of_nonneg_left (abs_add_rpow_le hk_nn
          (fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v)
          (seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1) *
            ((A v v - A (v + 1) v) / (A v v * A (v + 1) (v + 1))))) hw_nn
        have hmul_y := mul_le_mul_of_nonneg_left hy_le hw_nn
        have h2_nn : 0 ≤ (2 : ℝ) ^ k := Real.rpow_nonneg zero_le_two k
        nlinarith
      have hsum_tail : Summable fun m : ℕ ↦ |factorMainMatrix A B k μ ((m + v) + 1) v| ^ k :=
        hdom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htail_le
      have hsum_col : Summable fun n : ℕ ↦ |factorMainMatrix A B k μ (n + 1) v| ^ k :=
        (summable_nat_add_iff v).1 hsum_tail
      refine ⟨hsum_col, ?_⟩
      rw [← hsum_col.sum_add_tsum_nat_add v]
      have hpref : ∑ n ∈ Finset.range v, |factorMainMatrix A B k μ (n + 1) v| ^ k ≤ K₉ ^ k := by
        dsimp [v]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero]
        · rw [zero_add]
          change |factorMainMatrix A B k μ v v| ^ k ≤ K₉ ^ k
          have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.2 hv1
          have hdiag_abs : |factorMainMatrix A B k μ v v| ≤ K₉ := by
            rw [factorMainMatrix_def, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl v),
              ite_eq_left rfl, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv_pos _), abs_div,
              abs_mul, abs_of_pos hBv, abs_of_pos hAv]
            have hμv : |μ v| ≤ K₉ * ((v : ℝ) ^ (1 / k - 1) * (A v v / B v v)) :=
              (hC₉ v hv1).trans (mul_le_mul_of_nonneg_right (le_max_left C₉ 0) (by positivity))
            calc (v : ℝ) ^ (1 - 1 / k) * (B v v * |μ v| / A v v)
                ≤ (v : ℝ) ^ (1 - 1 / k) *
                    (B v v * (K₉ * ((v : ℝ) ^ (1 / k - 1) * (A v v / B v v))) / A v v) := by
                  gcongr
              _ = K₉ * ((v : ℝ) ^ (1 - 1 / k) * (v : ℝ) ^ (1 / k - 1)) *
                    (B v v / B v v) * (A v v / A v v) := by ring
              _ = K₉ := by
                  rw [← Real.rpow_add hv_pos, show (1 - 1 / k) + (1 / k - 1) = 0 by ring,
                    Real.rpow_zero, div_self hBv.ne', div_self hAv.ne']; ring
          exact Real.rpow_le_rpow (abs_nonneg _) hdiag_abs hk_nn
        · intro n hn
          have hlt : n + 1 < v := Nat.succ_lt_succ (Finset.mem_range.1 hn)
          rw [(isLowerTriangularMatrix_def _).1
            (isLowerTriangularMatrix_factorMainMatrix A B k μ) (n + 1) v hlt,
            abs_zero, Real.zero_rpow hk0]
      have htsum_dom1 : (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
          |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v| ^ k) ≤ K₁₀ := by
        have hfn : (fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v / A v v| ^ k) =
            fun m : ℕ ↦ ((A v v) ^ k)⁻¹ * (((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
              |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) := by
          ext m; rw [abs_div, abs_of_pos hAv, Real.div_rpow (abs_nonneg _) hAv.le]; ring
        rw [hfn, tsum_mul_left]
        have hAvk : 0 < (A v v) ^ k := Real.rpow_pos_of_pos hAv k
        have hle1 : (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
            K₁₀ * (A v v) ^ k :=
          (hC₁₀ v).trans (mul_le_mul_of_nonneg_right (le_max_left C₁₀ 0) hAvk.le)
        exact (mul_le_mul_of_nonneg_left hle1 (inv_nonneg.2 hAvk.le)).trans_eq
          (by field_simp [hAvk.ne'])
      have htsum_tail : (∑' m : ℕ, |factorMainMatrix A B k μ ((m + v) + 1) v| ^ k) ≤
          (2 : ℝ) ^ k * (K₁₀ + K₁₅ ^ k * K₁₁) := by
        refine (hsum_tail.tsum_le_tsum htail_le hdom).trans ?_
        rw [tsum_mul_left, hdom1.tsum_add hdom2, tsum_mul_left]
        refine mul_le_mul_of_nonneg_left (add_le_add htsum_dom1 ?_) (Real.rpow_nonneg zero_le_two k)
        exact mul_le_mul_of_nonneg_left ((hC₁₁ v).trans (le_max_left C₁₁ 0))
          (Real.rpow_nonneg (le_max_right C₁₅ 0) k)
      dsimp [M]; linarith
  exact (memMatrixClass_l1_memLpSeq_iff_row_zero hk (factorMainMatrix_zero_row A B k μ)).2
    ⟨fun v ↦ (hcol v).1, M, fun v ↦ (hcol v).2⟩

/-- Weighted `k`-th power summability of `factorDecompTerm1 A B a μ` for every `|A|_1`-summable
series `a` (`1 ≤ k`). -/
theorem summable_factorDecompTerm1 {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_adj : ∃ C₁₅ : ℝ, ∀ n : ℕ, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1)))
    {μ : ℕ → ℝ}
    (h_diag : ∃ C₉ : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C₉ * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n)))
    (h_fwd : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
      ∃ C₁₀ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C₁₀ * (A v v) ^ k)
    (h_sub : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      ∃ C₁₁ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C₁₁)
    {a : ℕ → ℝ} (ha : IsAbsMatrixSummable A 1 a) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * |factorDecompTerm1 A B a μ (m + 1)| ^ k := by
  have hMC := memMatrixClass_factorMainMatrix hk hA hB hA_adj h_diag h_fwd h_sub
  have hdx : MemL1Seq (barDelta (matrixTransform A (partialSum a))) :=
    (isAbsMatrixSummable_one_iff_memL1Seq A a).1 ha
  have hlp : MemLpSeq k (matrixTransform (factorMainMatrix A B k μ)
      (barDelta (matrixTransform A (partialSum a)))) :=
    (memMatrixClass_iff.1 hMC).2 _ hdx
  have hshift := (summable_nat_add_iff 1).2 ((memLpSeq_def k _).1 hlp)
  refine hshift.congr fun m ↦ ?_
  rw [Real.norm_eq_abs, matrixTransform_factorMainMatrix_eq A B k a μ (Nat.succ_pos m),
    abs_weight_mul_rpow hk]

/-- Strictly below-subdiagonal auxiliary matrix `D = (d_{n,r})` realizing the rescaled remainder
term `n^{1 - 1/k} T_n(2)` as a matrix transformation of `barDelta (A(partialSum a))`. -/
noncomputable def factorTailMatrix (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, r =>
    if r + 2 ≤ n + 1 then
      ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / k) *
        ∑ v ∈ Finset.Icc (r + 2) (n + 1),
          seriesToSeriesMatrix B (n + 1) v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r
    else 0

theorem factorTailMatrix_def (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (n r : ℕ) :
    factorTailMatrix A B k μ n r = if n = 0 then 0 else if r + 2 ≤ n then
      (n : ℝ) ^ (1 - 1 / k) * ∑ v ∈ Finset.Icc (r + 2) n,
        seriesToSeriesMatrix B n v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r else 0 := by
  cases n <;> rfl

@[simp] theorem factorTailMatrix_zero (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (r : ℕ) :
    factorTailMatrix A B k μ 0 r = 0 := (rfl)

@[simp] theorem factorTailMatrix_succ (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) (n r : ℕ) :
    factorTailMatrix A B k μ (n + 1) r = if r + 2 ≤ n + 1 then
      ((n + 1 : ℕ) : ℝ) ^ (1 - 1 / k) * ∑ v ∈ Finset.Icc (r + 2) (n + 1),
        seriesToSeriesMatrix B (n + 1) v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r
      else 0 := (rfl)

/-- Formula for `factorTailMatrix A B k μ n r` when `1 ≤ n`. -/
theorem factorTailMatrix_of_one_le (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) :
    factorTailMatrix A B k μ n r = if r + 2 ≤ n then
      (n : ℝ) ^ (1 - 1 / k) * ∑ v ∈ Finset.Icc (r + 2) n,
        seriesToSeriesMatrix B n v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- `factorTailMatrix A B k μ` is lower-triangular. -/
theorem isLowerTriangularMatrix_factorTailMatrix (A B : ℕ → ℕ → ℝ) (k : ℝ) (μ : ℕ → ℝ) :
    IsLowerTriangularMatrix (factorTailMatrix A B k μ) :=
  (isLowerTriangularMatrix_def _).2 fun n r hnr ↦ by
    cases n with
    | zero => rfl
    | succ m => simp [show ¬ (r + 2 ≤ m + 1) by omega]

/-- For `n ≥ 1`, applying `factorTailMatrix A B k μ` to `barDelta (A(partialSum a))` gives
`n^{1 - 1/k} * factorDecompTerm2 A B a μ n`. -/
theorem matrixTransform_factorTailMatrix_eq (A B : ℕ → ℕ → ℝ) (k : ℝ) (a μ : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    matrixTransform (factorTailMatrix A B k μ)
        (barDelta (matrixTransform A (partialSum a))) n =
      (n : ℝ) ^ (1 - 1 / k) * factorDecompTerm2 A B a μ n := by
  rw [(isLowerTriangularMatrix_factorTailMatrix A B k μ).matrixTransform_apply]
  have hsub : Finset.range (n - 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub fun r h1 h2 ↦ by
    rw [factorTailMatrix_of_one_le A B k μ hn r,
      ite_eq_right (by simp only [Finset.mem_range] at h1 h2; omega), zero_mul]]
  rw [factorDecompTerm2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [factorTailMatrix_of_one_le A B k μ hn r,
    ite_eq_left (by have := Finset.mem_range.1 hr; omega)]
  ring

/-- If `factorTailMatrix A B k μ ∈ (ℓ_1, ℓ_k)` (`1 ≤ k`), then `factorDecompTerm2 A B a μ` is
weighted `k`-th power summable for every `|A|_1`-summable series `a`. -/
theorem summable_factorDecompTerm2_of_memMatrixClass {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    {μ : ℕ → ℝ}
    (hTail : MemMatrixClass (factorTailMatrix A B k μ) {x | MemL1Seq x} {x | MemLpSeq k x})
    {a : ℕ → ℝ} (ha : IsAbsMatrixSummable A 1 a) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (k - 1) * |factorDecompTerm2 A B a μ (m + 1)| ^ k := by
  have hdx : MemL1Seq (barDelta (matrixTransform A (partialSum a))) :=
    (isAbsMatrixSummable_one_iff_memL1Seq A a).1 ha
  have hlp : MemLpSeq k (matrixTransform (factorTailMatrix A B k μ)
      (barDelta (matrixTransform A (partialSum a)))) :=
    (memMatrixClass_iff.1 hTail).2 _ hdx
  have hshift := (summable_nat_add_iff 1).2 ((memLpSeq_def k _).1 hlp)
  refine hshift.congr fun m ↦ ?_
  rw [Real.norm_eq_abs, matrixTransform_factorTailMatrix_eq A B k a μ (Nat.succ_pos m),
    abs_weight_mul_rpow hk]

private lemma isAbsMatrixSummable_of_decomp_summable {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsTriangleMatrix A) (hA_row : ∀ m, seriesToSeqMatrix A m 0 = 1)
    (hB : IsLowerTriangularMatrix B) (hB_row : ∀ m, seriesToSeqMatrix B m 0 = 1)
    {a μ : ℕ → ℝ}
    (hT1 : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ (k - 1) * |factorDecompTerm1 A B a μ (m + 1)| ^ k)
    (hT2 : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) ^ (k - 1) * |factorDecompTerm2 A B a μ (m + 1)| ^ k) :
    IsAbsMatrixSummable B k (fun n ↦ a n * μ n) := by
  rw [isAbsMatrixSummable_def]
  refine ((hT1.add hT2).mul_left ((2 : ℝ) ^ k)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) fun m ↦ ?_
  rw [barDelta_mul_series_decomp_of_row_one hA hA_row hB hB_row a μ (Nat.succ_pos m)]
  have h := mul_le_mul_of_nonneg_left (abs_add_rpow_le (zero_le_one.trans hk)
    (factorDecompTerm1 A B a μ (m + 1)) (factorDecompTerm2 A B a μ (m + 1)))
    (Real.rpow_nonneg (Nat.cast_nonneg (m + 1)) (k - 1))
  exact h.trans_eq (by ring)

/-- Under the off-diagonal inverse-sum bound and weighted `k`-th power summability of the diagonal
ratio `B_{n,n} |μ_n| / A_{n,n}`, `factorTailMatrix A B k μ` belongs to `(ℓ_1, ℓ_k)` (`1 ≤ k`). -/
theorem memMatrixClass_factorTailMatrix_of_eq16_summable {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B) {μ : ℕ → ℝ}
    (h_tail_le : ∃ C₁₆ : ℝ, ∀ n r : ℕ, r + 2 ≤ n →
      (∑ v ∈ Finset.Icc (r + 2) n,
        |seriesToSeriesMatrix B n v| * |triMatrixInv (seriesToSeriesMatrix A) v r * μ v|) ≤
        C₁₆ * ((B n n / A n n) * |μ n|))
    (h_diag_sum : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (k - 1) * (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) ^ k) :
    MemMatrixClass (factorTailMatrix A B k μ) {x | MemL1Seq x} {x | MemLpSeq k x} := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hk_nn : 0 ≤ k := zero_le_one.trans hk
  obtain ⟨C₁₆, hC₁₆⟩ := h_tail_le
  let K₁₆ := max C₁₆ 0
  have hdom := h_diag_sum.mul_left (K₁₆ ^ k)
  have hpt : ∀ r n : ℕ, |factorTailMatrix A B k μ (n + 1) r| ^ k ≤
      K₁₆ ^ k * (((n + 1 : ℕ) : ℝ) ^ (k - 1) *
        (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) ^ k) := fun r n ↦ by
    have hAn : 0 < A (n + 1) (n + 1) := hA.diag_pos (n + 1)
    have hBn : 0 < B (n + 1) (n + 1) := hB.diag_pos (n + 1)
    rw [factorTailMatrix_succ]
    split_ifs with hrn
    · rw [abs_weight_mul_rpow hk]
      have hsum_abs : |∑ v ∈ Finset.Icc (r + 2) (n + 1),
          seriesToSeriesMatrix B (n + 1) v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r| ≤
          K₁₆ * (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) := by
        calc |∑ v ∈ Finset.Icc (r + 2) (n + 1),
              seriesToSeriesMatrix B (n + 1) v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r|
            ≤ ∑ v ∈ Finset.Icc (r + 2) (n + 1),
                |seriesToSeriesMatrix B (n + 1) v * μ v *
                  triMatrixInv (seriesToSeriesMatrix A) v r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ v ∈ Finset.Icc (r + 2) (n + 1),
                |seriesToSeriesMatrix B (n + 1) v| *
                  |triMatrixInv (seriesToSeriesMatrix A) v r * μ v| :=
              Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc, abs_mul, mul_comm (μ v)]
          _ ≤ C₁₆ * ((B (n + 1) (n + 1) / A (n + 1) (n + 1)) * |μ (n + 1)|) := hC₁₆ (n + 1) r hrn
          _ ≤ K₁₆ * ((B (n + 1) (n + 1) / A (n + 1) (n + 1)) * |μ (n + 1)|) :=
              mul_le_mul_of_nonneg_right (le_max_left C₁₆ 0) (by positivity)
          _ = K₁₆ * (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) := by ring
      have hrpow : |∑ v ∈ Finset.Icc (r + 2) (n + 1),
          seriesToSeriesMatrix B (n + 1) v * μ v * triMatrixInv (seriesToSeriesMatrix A) v r| ^ k ≤
          K₁₆ ^ k * (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) ^ k := by
        rw [← Real.mul_rpow (le_max_right C₁₆ 0) (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) hsum_abs hk_nn
      exact (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
        (by ring)
    · rw [abs_zero, Real.zero_rpow hk0]; positivity
  have hcol : ∀ r, Summable fun n : ℕ ↦ |factorTailMatrix A B k μ (n + 1) r| ^ k := fun r ↦
    hdom.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (hpt r)
  exact (memMatrixClass_l1_memLpSeq_iff_row_zero hk (factorTailMatrix_zero A B k μ)).2
    ⟨hcol, ∑' n : ℕ, K₁₆ ^ k * (((n + 1 : ℕ) : ℝ) ^ (k - 1) *
        (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) ^ k),
      fun r ↦ (hcol r).tsum_le_tsum (hpt r) hdom⟩

/-- Repaired sufficiency theorem for `(|A|_1, |B|_k)` summability factors (`1 ≤ k`) under unit row
sums, adjacent-column bound, diagonal / forward-difference / subdiagonal factor bounds, the
below-subdiagonal inverse-sum bound, and weighted `k`-th power summability of
`B_{n,n} |μ_n| / A_{n,n}`. -/
theorem absMatrixSummable_factors_sufficient_of_eq16_summable {A B : ℕ → ℕ → ℝ} {k : ℝ}
    (hk : 1 ≤ k) (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (hB_row : ∀ n, seriesToSeqMatrix B n 0 = 1)
    (hA_adj : ∃ C₁₅ : ℝ, ∀ n : ℕ, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1)))
    {μ : ℕ → ℝ}
    (h_diag : ∃ C₉ : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C₉ * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n)))
    (h_fwd : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
      ∃ C₁₀ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
          C₁₀ * (A v v) ^ k)
    (h_sub : (∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
      ∃ C₁₁ : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
        |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C₁₁)
    (h_tail_le : ∃ C₁₆ : ℝ, ∀ n r : ℕ, r + 2 ≤ n →
      (∑ v ∈ Finset.Icc (r + 2) n,
        |seriesToSeriesMatrix B n v| * |triMatrixInv (seriesToSeriesMatrix A) v r * μ v|) ≤
        C₁₆ * ((B n n / A n n) * |μ n|))
    (h_diag_sum : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (k - 1) * (B (n + 1) (n + 1) * |μ (n + 1)| / A (n + 1) (n + 1)) ^ k) :
    ∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n) := by
  have hTail := memMatrixClass_factorTailMatrix_of_eq16_summable hk hA hB h_tail_le h_diag_sum
  intro a ha
  exact isAbsMatrixSummable_of_decomp_summable hk hA.isTriangleMatrix hA_row hB.isLowerTriangular
    hB_row (summable_factorDecompTerm1 hk hA hB hA_adj h_diag h_fwd h_sub ha)
    (summable_factorDecompTerm2_of_memMatrixClass hk hTail ha)

/-- Sharp necessary-and-sufficient characterization of `(|A|_1, |B|_k)` summability factors
(`1 ≤ k`) for arbitrary positive normal matrices `A, B` with unit row sums, nonincreasing columns of
`A` below the diagonal, and bounded adjacent-column ratio
`|A_{n,n} - A_{n+1,n}| / (A_{n,n} A_{n+1,n+1})`. -/
theorem absMatrixSummable_factors_iff {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (hB_row : ∀ n, seriesToSeqMatrix B n 0 = 1)
    (hA_adj : ∃ C₁₅ : ℝ, ∀ n : ℕ, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1)))
    (μ : ℕ → ℝ) :
    (∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) ↔
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n))) ∧
        ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
          ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
              C * (A v v) ^ k) ∧
        ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
          ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C) ∧
        MemMatrixClass (factorTailMatrix A B k μ) {x | MemL1Seq x} {x | MemLpSeq k x} := by
  constructor
  · intro h_map
    obtain ⟨h_diag, h_fwd, h_sub⟩ :=
      absMatrixSummable_factors_necessary hk hA hB hA_mono hA_row h_map
    have hMain := memMatrixClass_factorMainMatrix hk hA hB hA_adj h_diag h_fwd h_sub
    refine ⟨h_diag, h_fwd, h_sub, memMatrixClass_iff.2
      ⟨fun n ↦ mem_betaDual_iff.2 fun x _ ↦
        (isLowerTriangularMatrix_factorTailMatrix A B k μ).memCSSeq_mul x n, fun dx hdx ↦ ?_⟩⟩
    let a : ℕ → ℝ := matrixTransform (triMatrixInv (seriesToSeriesMatrix A)) dx
    have hbar : barDelta (matrixTransform A (partialSum a)) = dx := by
      rw [IsLowerTriangularMatrix.barDelta_matrixTransform_partialSum hA.isLowerTriangular]
      exact (IsTriangleMatrix.seriesToSeriesMatrix
        hA.isTriangleMatrix).matrixTransform_triMatrixInv_right dx
    have ha : IsAbsMatrixSummable A 1 a := by
      rw [isAbsMatrixSummable_one_iff_memL1Seq, hbar]; exact hdx
    have hy : IsAbsMatrixSummable B k (fun n ↦ a n * μ n) := h_map a ha
    let ySeq : ℕ → ℝ := fun n ↦
      if n = 0 then 0
      else (n : ℝ) ^ (1 - 1 / k) * barDelta (matrixTransform B (partialSum fun i ↦ a i * μ i)) n
    have hySeq : MemLpSeq k ySeq := by
      rw [memLpSeq_def, ← summable_nat_add_iff 1]
      refine ((isAbsMatrixSummable_def B k _).1 hy).congr fun m ↦ ?_
      rw [Real.norm_eq_abs]; exact (abs_weight_mul_rpow hk (m + 1) _).symm
    have hMain_dx : MemLpSeq k (matrixTransform (factorMainMatrix A B k μ) dx) :=
      (memMatrixClass_iff.1 hMain).2 dx hdx
    have heq : matrixTransform (factorTailMatrix A B k μ) dx =
        ySeq - matrixTransform (factorMainMatrix A B k μ) dx := by
      ext n; cases n with
      | zero =>
        rw [Pi.sub_apply, (isLowerTriangularMatrix_factorTailMatrix A B k μ).matrixTransform_apply,
          (isLowerTriangularMatrix_factorMainMatrix A B k μ).matrixTransform_apply]
        simp [ySeq]
      | succ m =>
        rw [Pi.sub_apply]; dsimp [ySeq]
        rw [← hbar, matrixTransform_factorTailMatrix_eq A B k a μ (Nat.succ_pos m),
          matrixTransform_factorMainMatrix_eq A B k a μ (Nat.succ_pos m),
          barDelta_mul_series_decomp_of_row_one hA.isTriangleMatrix hA_row hB.isLowerTriangular
            hB_row a μ (Nat.succ_pos m)]; ring
    rw [Set.mem_ofPred_eq, heq]; exact memLpSeq_sub (zero_le_one.trans hk) hySeq hMain_dx
  · rintro ⟨h_diag, h_fwd, h_sub, hTail⟩ a ha
    exact isAbsMatrixSummable_of_decomp_summable hk hA.isTriangleMatrix hA_row hB.isLowerTriangular
      hB_row (summable_factorDecompTerm1 hk hA hB hA_adj h_diag h_fwd h_sub ha)
      (summable_factorDecompTerm2_of_memMatrixClass hk hTail ha)

/-- When the inverse `Â'` of `seriesToSeriesMatrix A` vanishes strictly below its subdiagonal
(`∀ v r, r + 2 ≤ v → Â'_{v,r} = 0`), `factorTailMatrix A B k μ` is identically zero. -/
theorem factorTailMatrix_eq_zero_of_bidiag_inv {A B : ℕ → ℕ → ℝ}
    (h_bidiag : ∀ v r : ℕ, r + 2 ≤ v → triMatrixInv (seriesToSeriesMatrix A) v r = 0)
    (k : ℝ) (μ : ℕ → ℝ) (n r : ℕ) :
    factorTailMatrix A B k μ n r = 0 := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [factorTailMatrix_succ]; split_ifs with hr
    · rw [Finset.sum_eq_zero fun v hv ↦ by
        rw [h_bidiag v r (Finset.mem_Icc.1 hv).1, mul_zero], mul_zero]
    · rfl

/-- Unconditional necessary-and-sufficient characterization of `(|A|_1, |B|_k)` summability factors
(`1 ≤ k`) whenever `triMatrixInv (seriesToSeriesMatrix A)` is bidiagonal (`Â'_{v,r} = 0` for
`r + 2 ≤ v`, as holds for all Riesz matrices). -/
theorem absMatrixSummable_factors_iff_of_bidiag_inv {A B : ℕ → ℕ → ℝ} {k : ℝ} (hk : 1 ≤ k)
    (hA : IsPositiveNormalMatrix A) (hB : IsPositiveNormalMatrix B)
    (hA_mono : ∀ n v, v + 1 ≤ n → A n v ≤ A (n - 1) v)
    (hA_row : ∀ n, seriesToSeqMatrix A n 0 = 1) (hB_row : ∀ n, seriesToSeqMatrix B n 0 = 1)
    (hA_adj : ∃ C₁₅ : ℝ, ∀ n : ℕ, |A n n - A (n + 1) n| ≤ C₁₅ * (A n n * A (n + 1) (n + 1)))
    (h_bidiag : ∀ v r : ℕ, r + 2 ≤ v → triMatrixInv (seriesToSeriesMatrix A) v r = 0)
    (μ : ℕ → ℝ) :
    (∀ a : ℕ → ℝ, IsAbsMatrixSummable A 1 a → IsAbsMatrixSummable B k (fun n ↦ a n * μ n)) ↔
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |μ n| ≤ C * ((n : ℝ) ^ (1 / k - 1) * (A n n / B n n))) ∧
        ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ∧
          ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |fwdDelta (fun j ↦ seriesToSeriesMatrix B (v + 1 + m) j * μ j) v| ^ k) ≤
              C * (A v v) ^ k) ∧
        ((∀ v : ℕ, Summable fun m : ℕ ↦ ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ∧
          ∃ C : ℝ, ∀ v : ℕ, (∑' m : ℕ, ((v + 1 + m : ℕ) : ℝ) ^ (k - 1) *
            |seriesToSeriesMatrix B (v + 1 + m) (v + 1) * μ (v + 1)| ^ k) ≤ C) := by
  have hk0 : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hTail : MemMatrixClass (factorTailMatrix A B k μ) {x | MemL1Seq x} {x | MemLpSeq k x} := by
    refine (memMatrixClass_l1_memLpSeq_iff_row_zero hk (factorTailMatrix_zero A B k μ)).2 ?_
    have hz : ∀ r n : ℕ, |factorTailMatrix A B k μ (n + 1) r| ^ k = 0 := fun r n ↦ by
      rw [factorTailMatrix_eq_zero_of_bidiag_inv h_bidiag, abs_zero, Real.zero_rpow hk0]
    simp only [hz, tsum_zero]
    exact ⟨fun _ ↦ summable_zero, 0, fun _ ↦ le_rfl⟩
  rw [absMatrixSummable_factors_iff hk hA hB hA_mono hA_row hB_row hA_adj μ]
  exact ⟨fun ⟨h9, h10, h11, _⟩ ↦ ⟨h9, h10, h11⟩,
    fun ⟨h9, h10, h11⟩ ↦ ⟨h9, h10, h11, hTail⟩⟩

end Papers.arxiv_1103_0617
