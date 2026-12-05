module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxiao Jia, Bingyu Li, "A contribution
   to the condition number of the total least squares problem", arXiv:1101.2342v1,
   https://arxiv.org/abs/1101.2342v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Preliminaries for Total Least Squares Conditioning

This module formalizes the foundational definitions, singular-value interlacing relations,
Golub–Van Loan existence and uniqueness theorem, optimality and gradient identities, and
Kronecker block algebra from Sections 1 and 2 of Zhongxiao Jia and Bingyu Li, *"A contribution to
the condition number of the total least squares problem"* (`arXiv:1101.2342v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1101_2342.augMat`, `Papers.arxiv_1101_2342.hatSigma`,
  `Papers.arxiv_1101_2342.sigma`, `Papers.arxiv_1101_2342.IsThinSVD`: augmented matrix
  $[A \,\, b]$, singular values $\hat{\sigma}_i(A)$ and $\sigma_i([A \,\, b])$, thin SVD predicate,
  and Cauchy singular-value interlacing (`sigma_succ_le_hatSigma`, `hatSigma_le_sigma_castSucc`).
* `Papers.arxiv_1101_2342.IsTLSFeasible`, `Papers.arxiv_1101_2342.tlsMinCost`,
  `Papers.arxiv_1101_2342.IsTLSOptimalPair`, `Papers.arxiv_1101_2342.IsTLSSolution`,
  `Papers.arxiv_1101_2342.tlsMinCost_eq_sq_sigma_last`,
  `Papers.arxiv_1101_2342.sInf_tls_frobNorm_eq_sigma_last`: scaled TLS problem formulation and
  exact variational identifications $\min \|[E \,\, r]\|_F = \sigma_{n+1}$ and
  $\min \|[E \,\, r]\|_F^2 = \sigma_{n+1}^2$.
* `Papers.arxiv_1101_2342.golubVanLoan_tls_existsUnique`, `Papers.arxiv_1101_2342.tlsSolution`,
  `Papers.arxiv_1101_2342.tlsResidual`, `Papers.arxiv_1101_2342.sq_sigma_last_eq_norm_sq_div`,
  `Papers.arxiv_1101_2342.transpose_mulVec_tlsResidual`,
  `Papers.arxiv_1101_2342.rightSingularVec_last_eq`,
  `Papers.arxiv_1101_2342.tlsResidual_ne_zero`: Golub–Van Loan existence/uniqueness theorem,
  closed-form and SVD formulas for $x_{\mathrm{TLS}}$, residual/gradient equations, and last right
  singular vector representation up to sign $\pm 1$.
* `Papers.arxiv_1101_2342.gMat`, `Papers.arxiv_1101_2342.idKroneckerRowPad`: Kronecker block
  matrices $G(x) = [x^T \,\, -1] \otimes I_m$ and $[I_n \otimes r^T \,\, O]$ with their action on
  $[\mathrm{vec}(A')^T, b'^T]^T$ and Gram/cross-Gram matrix identities.

## Source correspondence

* Section 1, equation: `IsTLSFeasible`, `tlsMinCost`, `IsTLSOptimalPair`,
  `IsTLSSolution`, `isTLSOptimalPair_iff_forall_frobNorm_le`, `tlsMinCost_eq_sInf_range`,
  `tlsMinCost_eq_sq_sigma_last`, `sInf_tls_frobNorm_eq_sigma_last`.
* Section 2, thin SVD setup and Cauchy interlacing: `isHermitian_gram`, `augMat`, `hatSigma`,
  `sigma`, `IsThinSVD`, `stepInterlaces_augMat_gram`, `sigma_succ_le_hatSigma`,
  `hatSigma_le_sigma_castSucc`, `sigma_last_lt_sigma_pred_of_lt_hatSigma`.
* Section 2, Theorem 1: `posDef_gram_sub_sq_sigma_last`, `golubVanLoan_tls_existsUnique`,
  `golubVanLoan_svd_of_isOrderedThinSVD`, `tlsSolution`.
* Section 2, assumption and compatibility remark: `tlsResidual_ne_zero`,
  `sigma_last_pos_iff_tlsResidual_ne_zero`, `sigma_last_eq_zero_iff_mem_range`,
  `exists_tls_witness_fin_two_by_one`.
* Section 2, equations:
  `sq_sigma_last_eq_norm_sq_div`, `transpose_mulVec_tlsResidual`,
  `transpose_mulVec_tlsResidual_eq_div_smul`, `rightSingularVec_last_eq`,
  `rightSingularVec_last_eq_of_isOrderedThinSVD`.
* Section 2–3 Kronecker preliminaries: `gMat`, `idKroneckerRowPad`, `gMat_mulVec_augMat_vec`,
  `idKroneckerRowPad_mulVec_augMat_vec`, `gMat_mul_transpose_self`,
  `idKroneckerRowPad_mul_transpose_gMat`, `idKroneckerRowPad_mul_transpose_self`.
-/

@[expose] public section

namespace Papers.arxiv_1101_2342

open scoped ComplexOrder InnerProductSpace Kronecker Matrix
open PaperLib

/-! ### 1. Augmented Matrix `[A | b]`, Singular Values, Thin SVD, and Cauchy Interlacing -/

section AugmentedAndSingularValues

/-- Every real Gram matrix $M^T M$ is symmetric (`IsHermitian`). -/
theorem isHermitian_gram {m k : Type*} [Fintype m] (M : Matrix m k ℝ) :
    (Mᵀ * M).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self M

/-- The augmented $m \times (n + 1)$ matrix $[A \,\, b]$ appending `b` as the last column of `A`. -/
def augMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (Fin.snoc (A i) (b.ofLp i) : Fin (n + 1) → ℝ) j

/-- Definitional expansion of `augMat`. -/
theorem augMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    augMat A b = Matrix.of fun i j ↦ (Fin.snoc (A i) (b.ofLp i) : Fin (n + 1) → ℝ) j := rfl

theorem augMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (j : Fin (n + 1)) :
    augMat A b i j = (Fin.snoc (A i) (b.ofLp i) : Fin (n + 1) → ℝ) j := rfl

@[simp, grind =]
theorem augMat_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) (j : Fin n) : augMat A b i j.castSucc = A i j := by simp [augMat_def]

@[simp, grind =]
theorem augMat_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : augMat A b i (Fin.last n) = b.ofLp i := by simp [augMat_def]

@[simp, grind =]
theorem augMat_zero {m n : ℕ} :
    augMat (0 : Matrix (Fin m) (Fin n) ℝ) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext i j; cases j using Fin.lastCases <;> simp

/-- Additivity of `augMat` in both arguments. -/
theorem augMat_add {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    augMat (A₁ + A₂) (b₁ + b₂) = augMat A₁ b₁ + augMat A₂ b₂ := by
  ext i j; cases j using Fin.lastCases <;> simp

/-- Subtraction compatibility of `augMat` in both arguments. -/
theorem augMat_sub {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    augMat (A₁ - A₂) (b₁ - b₂) = augMat A₁ b₁ - augMat A₂ b₂ := by
  ext i j; cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem augMat_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    augMat (-A) (-b) = -augMat A b := by
  ext i j; cases j using Fin.lastCases <;> simp

/-- Scalar multiplication compatibility of `augMat`. -/
theorem augMat_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : augMat (c • A) (c • b) = c • augMat A b := by
  ext i j; cases j using Fin.lastCases <;> simp

@[simp, grind =]
theorem submatrix_castSucc_augMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : (augMat A b).submatrix id Fin.castSucc = A := by
  ext i j; simp

/-- Squared Frobenius norm decomposition $\|[A \,\, b]\|_F^2 = \|A\|_F^2 + \|b\|_2^2$. -/
theorem frobNorm_augMat_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Matrix.frobNorm (augMat A b) ^ 2 = Matrix.frobNorm A ^ 2 + ‖b‖ ^ 2 := by
  rw [Matrix.frobNorm_sq_eq_sum_sq, Matrix.frobNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_castSucc, augMat_castSucc, augMat_last, Finset.sum_add_distrib,
    Real.norm_eq_abs, sq_abs]

/-- Action of $[A \,\, b]$ on a block vector $[x^T, c]^T$. -/
theorem augMat_mulVec_snoc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : Fin n → ℝ) (c : ℝ) :
    augMat A b *ᵥ (Fin.snoc x c : Fin (n + 1) → ℝ) = A *ᵥ x + c • b.ofLp := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm c]

@[simp, grind =]
theorem augMat_transpose_mul_self_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((augMat A b)ᵀ * augMat A b).submatrix Fin.castSucc Fin.castSucc = Aᵀ * A := by
  ext j₁ j₂; simp [Matrix.mul_apply]

@[simp, grind =]
theorem augMat_transpose_mul_self_castSucc_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j₁ j₂ : Fin n) :
    ((augMat A b)ᵀ * augMat A b) j₁.castSucc j₂.castSucc = (Aᵀ * A) j₁ j₂ := by
  simp [Matrix.mul_apply]

@[simp, grind =]
theorem augMat_transpose_mul_self_castSucc_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    ((augMat A b)ᵀ * augMat A b) j.castSucc (Fin.last n) = (Aᵀ *ᵥ b.ofLp) j := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem augMat_transpose_mul_self_last_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    ((augMat A b)ᵀ * augMat A b) (Fin.last n) j.castSucc = (Aᵀ *ᵥ b.ofLp) j := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

@[simp, grind =]
theorem augMat_transpose_mul_self_last_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((augMat A b)ᵀ * augMat A b) (Fin.last n) (Fin.last n) = ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.mul_apply, Real.norm_eq_abs, sq]

/-- Combined $2 \times 2$ block evaluation of $[A \,\, b]^T [A \,\, b]$. -/
theorem augMat_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((augMat A b)ᵀ * augMat A b).submatrix Fin.castSucc Fin.castSucc = Aᵀ * A ∧
      (∀ j : Fin n, ((augMat A b)ᵀ * augMat A b) j.castSucc (Fin.last n) = (Aᵀ *ᵥ b.ofLp) j) ∧
      (∀ j : Fin n, ((augMat A b)ᵀ * augMat A b) (Fin.last n) j.castSucc = (Aᵀ *ᵥ b.ofLp) j) ∧
      ((augMat A b)ᵀ * augMat A b) (Fin.last n) (Fin.last n) = ‖b‖ ^ 2 :=
  ⟨augMat_transpose_mul_self_submatrix A b, augMat_transpose_mul_self_castSucc_last A b,
    augMat_transpose_mul_self_last_castSucc A b, augMat_transpose_mul_self_last_last A b⟩

/-- The $i$-th ordered singular value $\hat{\sigma}_i$ of $A \in \mathbb{R}^{m \times n}$. -/
noncomputable def hatSigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- Definitional expansion of `hatSigma`. -/
theorem hatSigma_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    hatSigma A i = (Matrix.toEuclideanLin A).singularValues i := rfl

/-- Nonnegativity of `hatSigma`. -/
theorem hatSigma_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    0 ≤ hatSigma A i := (Matrix.toEuclideanLin A).singularValues_nonneg i

/-- `hatSigma A` is arranged in nonincreasing order. -/
theorem hatSigma_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Antitone (hatSigma A) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin A).singularValues_antitone hij

/-- Leading singular value $\hat{\sigma}_1(A)$ equals `Matrix.spectralNorm A`. -/
theorem hatSigma_zero_eq_spectralNorm {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    hatSigma A 0 = Matrix.spectralNorm A := by
  simpa only [hatSigma_def, Fin.val_zero, Matrix.singularValue_def] using
    Matrix.singularValue_zero_eq_spectralNorm A

/-- The $i$-th ordered singular value $\sigma_i$ of $[A \,\, b] \in \mathbb{R}^{m \times (n+1)}$. -/
noncomputable def sigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin (n + 1)) : ℝ :=
  (Matrix.toEuclideanLin (augMat A b)).singularValues i

/-- Definitional expansion of `sigma`. -/
theorem sigma_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin (n + 1)) :
    sigma A b i = (Matrix.toEuclideanLin (augMat A b)).singularValues i := rfl

/-- Nonnegativity of `sigma`. -/
theorem sigma_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (i : Fin (n + 1)) : 0 ≤ sigma A b i :=
  (Matrix.toEuclideanLin (augMat A b)).singularValues_nonneg i

/-- `sigma A b` is arranged in nonincreasing order. -/
theorem sigma_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Antitone (sigma A b) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin (augMat A b)).singularValues_antitone hij

/-- Leading singular value $\sigma_1([A \,\, b])$ equals `Matrix.spectralNorm (augMat A b)`. -/
theorem sigma_zero_eq_spectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : sigma A b 0 = Matrix.spectralNorm (augMat A b) := by
  simpa only [sigma_def, Fin.val_zero, Matrix.singularValue_def] using
    Matrix.singularValue_zero_eq_spectralNorm (augMat A b)

/-- Predicate asserting that `D : Matrix.CompactSVD m k k` is an ordered column-thin SVD of
`M : Matrix (Fin m) (Fin k) ℝ` ($U^T U = I_k$, $V^T V = I_k$, $s \ge 0$, $s$ antitone). -/
def IsThinSVD {m k : ℕ} (D : Matrix.CompactSVD m k k) (M : Matrix (Fin m) (Fin k) ℝ) : Prop :=
  D.IsCompactSVD M ∧ Antitone D.s

/-- Definitional expansion of `IsThinSVD`. -/
theorem isThinSVD_def {m k : ℕ} (D : Matrix.CompactSVD m k k) (M : Matrix (Fin m) (Fin k) ℝ) :
    IsThinSVD D M ↔ D.IsCompactSVD M ∧ Antitone D.s := Iff.rfl

@[simp, grind =]
theorem isThinSVD_iff {m k : ℕ} (D : Matrix.CompactSVD m k k) (M : Matrix (Fin m) (Fin k) ℝ) :
    IsThinSVD D M ↔
      D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧ (∀ i, 0 ≤ D.s i) ∧ M = D.eval ∧ Antitone D.s := by
  rw [isThinSVD_def, Matrix.CompactSVD.isCompactSVD_iff]; tauto

/-- For any `IsThinSVD`, the square right singular matrix `D.V` is orthogonal. -/
theorem IsThinSVD.mem_orthogonalGroup_V {m k : ℕ} {D : Matrix.CompactSVD m k k}
    {M : Matrix (Fin m) (Fin k) ℝ} (hD : IsThinSVD D M) :
    D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.1.2.1)

/-- Convert `IsOrderedThinSVD` to `IsThinSVD` when $k \le m$. -/
theorem IsThinSVD.of_isOrderedThinSVD {m k : ℕ} (hkm : k ≤ m)
    {D : Matrix.CompactSVD m k (min m k)} {M : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsOrderedThinSVD M) : IsThinSVD (D.castRank (min_eq_right hkm)) M :=
  ⟨hD.1.castRank (min_eq_right hkm),
    fun _ _ hij ↦ hD.2 (show Fin.cast _ _ ≤ Fin.cast _ _ from hij)⟩

/-- Convert `IsThinSVD` to `IsOrderedThinSVD` when $k \le m$. -/
theorem IsThinSVD.toOrderedThinSVD {m k : ℕ} (hkm : k ≤ m)
    {D : Matrix.CompactSVD m k k} {M : Matrix (Fin m) (Fin k) ℝ} (hD : IsThinSVD D M) :
    (D.castRank (min_eq_right hkm).symm).IsOrderedThinSVD M :=
  ⟨hD.1.castRank (min_eq_right hkm).symm,
    fun _ _ hij ↦ hD.2 (show Fin.cast _ _ ≤ Fin.cast _ _ from hij)⟩

/-- Every $m \times k$ real matrix with $k \le m$ admits a column-thin SVD `IsThinSVD`. -/
theorem exists_isThinSVD {m k : ℕ} (hkm : k ≤ m) (M : Matrix (Fin m) (Fin k) ℝ) :
    ∃ D : Matrix.CompactSVD m k k, IsThinSVD D M := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD M
  exact ⟨D.castRank (min_eq_right hkm), IsThinSVD.of_isOrderedThinSVD hkm hD⟩

/-- Singular values in an `IsThinSVD` ($k \le m$) match `(toEuclideanLin M).singularValues`. -/
theorem IsThinSVD.s_eq_singularValues {m k : ℕ} (hkm : k ≤ m)
    {D : Matrix.CompactSVD m k k} {M : Matrix (Fin m) (Fin k) ℝ} (hD : IsThinSVD D M)
    (i : Fin k) : D.s i = (Matrix.toEuclideanLin M).singularValues i := by
  have h := (hD.toOrderedThinSVD hkm).singularValues_eq (Fin.cast (min_eq_right hkm).symm i)
  have hcast : Fin.cast (min_eq_right hkm) (Fin.cast (min_eq_right hkm).symm i) = i :=
    Fin.ext rfl
  simpa only [Matrix.CompactSVD.castRank_s, Function.comp_apply, hcast, Fin.val_cast] using h

/-- Agreement of `IsThinSVD` singular values of `A` ($n \le m$) with `hatSigma A`. -/
theorem IsThinSVD.s_eq_hatSigma {m n : ℕ} (hnm : n ≤ m)
    {D : Matrix.CompactSVD m n n} {A : Matrix (Fin m) (Fin n) ℝ} (hD : IsThinSVD D A)
    (i : Fin n) : D.s i = hatSigma A i := hD.s_eq_singularValues hnm i

/-- Agreement of `IsThinSVD` singular values of `augMat A b` ($n < m$) with `sigma A b`. -/
theorem IsThinSVD.s_eq_sigma {m n : ℕ} (hmn : n < m)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hD : IsThinSVD D (augMat A b)) (i : Fin (n + 1)) :
    D.s i = sigma A b i := hD.s_eq_singularValues (Nat.succ_le_of_lt hmn) i

/-- Agreement of `hatSigma A` with `IsOrderedThinSVD` singular values ($n \le m$). -/
theorem hatSigma_eq_of_isOrderedThinSVD {m n : ℕ} (hnm : n ≤ m)
    {D : Matrix.CompactSVD m n (min m n)} {A : Matrix (Fin m) (Fin n) ℝ}
    (hD : D.IsOrderedThinSVD A) (i : Fin n) :
    hatSigma A i = D.s (Fin.cast (min_eq_right hnm).symm i) := by
  simpa only [hatSigma_def, Fin.val_cast] using
    (hD.singularValues_eq (Fin.cast (min_eq_right hnm).symm i)).symm

/-- Agreement of `sigma A b` with `IsOrderedThinSVD` singular values ($n < m$). -/
theorem sigma_eq_of_isOrderedThinSVD {m n : ℕ} (hmn : n < m)
    {D : Matrix.CompactSVD m (n + 1) (min m (n + 1))} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hD : D.IsOrderedThinSVD (augMat A b)) (i : Fin (n + 1)) :
    sigma A b i = D.s (Fin.cast (min_eq_right (Nat.succ_le_of_lt hmn)).symm i) := by
  simpa only [sigma_def, Fin.val_cast] using
    (hD.singularValues_eq (Fin.cast (min_eq_right (Nat.succ_le_of_lt hmn)).symm i)).symm

private lemma sq_singularValues_eq_gram_eigenvalues₀ {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (i : Fin k) :
    (Matrix.toEuclideanLin M).singularValues i ^ 2 =
      (isHermitian_gram M).eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) := by
  let j : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm i
  have hval : (i : ℕ) = (j : ℕ) := rfl
  rw [hval, (Matrix.toEuclideanLin M).sq_singularValues_fin finrank_euclideanSpace j]
  have hop : (Matrix.toEuclideanLin M).adjoint ∘ₗ Matrix.toEuclideanLin M =
      Matrix.toEuclideanLin (Mᵀ * M) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hop
    (Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_gram M))
    finrank_euclideanSpace) j

/-- Squared singular values $\hat{\sigma}_i(A)^2$ equal descending eigenvalues of $A^T A$. -/
theorem sq_hatSigma_eq_eigenvalues₀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    hatSigma A i ^ 2 =
      (isHermitian_gram A).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
  sq_singularValues_eq_gram_eigenvalues₀ A i

/-- Squared singular values $\sigma_i([A \,\, b])^2$ equal descending eigenvalues of
$[A \,\, b]^T [A \,\, b]$. -/
theorem sq_sigma_eq_eigenvalues₀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin (n + 1)) :
    sigma A b i ^ 2 =
      (isHermitian_gram (augMat A b)).eigenvalues₀
        (Fin.cast (Fintype.card_fin (n + 1)).symm i) :=
  sq_singularValues_eq_gram_eigenvalues₀ (augMat A b) i

/-- Parseval Frobenius identity $\sum_{i=1}^n \hat{\sigma}_i^2 = \|A\|_F^2$. -/
theorem sum_sq_hatSigma_eq_frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin n, hatSigma A i ^ 2 = Matrix.frobNorm A ^ 2 := by
  let hG := isHermitian_gram A
  have h1 : ∑ i : Fin n, hatSigma A i ^ 2 = ∑ j : Fin (Fintype.card (Fin n)), hG.eigenvalues₀ j :=
    Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦
      sq_hatSigma_eq_eigenvalues₀ A i
  have h2 : ∑ j : Fin (Fintype.card (Fin n)), hG.eigenvalues₀ j = ∑ l : Fin n, hG.eigenvalues l :=
    Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))) _ _
      fun j ↦ by simp [Matrix.IsHermitian.eigenvalues]
  have htr : ∑ l : Fin n, hG.eigenvalues l = (Aᵀ * A).trace := by
    simpa using hG.trace_eq_sum_eigenvalues.symm
  rw [h1, h2, htr, Matrix.frobNorm_sq_eq_sum_sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Parseval Frobenius identity $\sum_{i=1}^{n+1} \sigma_i^2 = \|[A \,\, b]\|_F^2$. -/
theorem sum_sq_sigma_eq_frobNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin (n + 1), sigma A b i ^ 2 = Matrix.frobNorm (augMat A b) ^ 2 :=
  sum_sq_hatSigma_eq_frobNorm_sq (augMat A b)

/-- Codimension-one eigenvalue interlacing between $A^T A$ and $[A \,\, b]^T [A \,\, b]$. -/
theorem stepInterlaces_augMat_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Matrix.StepInterlaces (isHermitian_gram A) (isHermitian_gram (augMat A b)) := by
  let hB := isHermitian_gram (augMat A b)
  let hA := isHermitian_gram A
  obtain ⟨hc, hb⟩ := Matrix.Interlaces.submatrix hB (Fin.castSuccEmb (n := n))
  have heq : ((augMat A b)ᵀ * augMat A b).submatrix Fin.castSuccEmb Fin.castSuccEmb = Aᵀ * A :=
    augMat_transpose_mul_self_submatrix A b
  rw [Matrix.stepInterlaces_iff_card_succ_eq_and_interlaces]
  refine ⟨by simp, hc, fun i ↦ ?_⟩
  rw [← Matrix.IsHermitian.eigenvaluesInc_congr heq (hB.submatrix Fin.castSuccEmb) hA]
  exact hb i

/-- Combined two-sided Cauchy singular-value interlacing $\sigma_{i+1} \le \hat{\sigma}_i \le
\sigma_i$ for all $i \in \{0, \ldots, n - 1\}$. -/
theorem sigma_interlaces_hatSigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    sigma A b i.succ ≤ hatSigma A i ∧ hatSigma A i ≤ sigma A b i.castSucc := by
  obtain ⟨hcard, hinter⟩ := stepInterlaces_augMat_gram A b
  let hB := isHermitian_gram (augMat A b)
  let hA := isHermitian_gram A
  let j : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i.rev
  obtain ⟨hlow, hup⟩ := hinter j
  have hA_eq : hA.eigenvaluesInc j = hatSigma A i ^ 2 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, sq_hatSigma_eq_eigenvalues₀]
    exact congrArg hA.eigenvalues₀ (Fin.ext (by simp [j, Fin.val_rev]; omega))
  have hB_low : hB.eigenvaluesInc (Fin.cast hcard j.castSucc) = sigma A b i.succ ^ 2 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, sq_sigma_eq_eigenvalues₀]
    exact congrArg hB.eigenvalues₀ (Fin.ext (by simp [j, Fin.val_rev]; omega))
  have hB_up : hB.eigenvaluesInc (Fin.cast hcard j.succ) = sigma A b i.castSucc ^ 2 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, sq_sigma_eq_eigenvalues₀]
    exact congrArg hB.eigenvalues₀ (Fin.ext (by simp [j, Fin.val_rev]; omega))
  rw [hB_low, hA_eq] at hlow
  rw [hA_eq, hB_up] at hup
  exact ⟨le_of_sq_le_sq hlow (hatSigma_nonneg A i),
    le_of_sq_le_sq hup (sigma_nonneg A b i.castSucc)⟩

/-- **Cauchy singular-value interlacing (lower bound)**: $\sigma_{i+1} \le \hat{\sigma}_i$. -/
theorem sigma_succ_le_hatSigma {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin n) : sigma A b i.succ ≤ hatSigma A i :=
  (sigma_interlaces_hatSigma A b i).1

/-- **Cauchy singular-value interlacing (upper bound)**: $\hat{\sigma}_i \le \sigma_i$. -/
theorem hatSigma_le_sigma_castSucc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin n) : hatSigma A i ≤ sigma A b i.castSucc :=
  (sigma_interlaces_hatSigma A b i).2

/-- Tail singular-value bound $\sigma_{n+1} \le \hat{\sigma}_n$. -/
theorem sigma_last_le_hatSigma_pred {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    sigma A b (Fin.last n) ≤ hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  have h := sigma_succ_le_hatSigma A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast : (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n).succ = Fin.last n :=
    Fin.ext (by have := NeZero.pos n; simp; omega)
  rwa [hlast] at h

/-- Tail singular-value bound $\hat{\sigma}_n \le \sigma_n$. -/
theorem hatSigma_pred_le_sigma_pred {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤
      sigma A b ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans (Nat.lt_succ_self n)⟩ :=
  hatSigma_le_sigma_castSucc A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- The Golub–Van Loan gap condition $\sigma_{n+1} < \hat{\sigma}_n$ implies strict separation
$\sigma_{n+1} < \sigma_n$. -/
theorem sigma_last_lt_sigma_pred_of_lt_hatSigma {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    sigma A b (Fin.last n) <
      sigma A b ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans (Nat.lt_succ_self n)⟩ :=
  hcond.trans_le (hatSigma_pred_le_sigma_pred A b)

/-- Under $\sigma_{n+1} < \hat{\sigma}_n$, every leading singular value $\sigma_i$ ($i < n$)
strictly exceeds $\sigma_{n+1}$. -/
theorem sigma_last_lt_sigma_castSucc {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (i : Fin n) : sigma A b (Fin.last n) < sigma A b i.castSucc :=
  (sigma_last_lt_sigma_pred_of_lt_hatSigma hcond).trans_le
    (sigma_antitone A b (by simp only [Fin.le_def, Fin.val_castSucc]; omega))

end AugmentedAndSingularValues

/-! ### 2. Total Least Squares Variational Formulation and Spectral Minimum -/

section TLSVariational

/-- Feasibility predicate $(A + E) x = b - r$ for the total least squares problem. -/
def IsTLSFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop := (A + E).toEuclideanLin x = b - r
theorem isTLSFeasible_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSFeasible A b E r x ↔ (A + E).toEuclideanLin x = b - r := Iff.rfl
@[simp, grind =] theorem isTLSFeasible_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSFeasible A b E r x ↔ (A + E).toEuclideanLin x = b - r := Iff.rfl

/-- Squared Frobenius backward-error infimum
$\inf \{ \|[E \,\, r]\|_F^2 \mid \exists x, (A+E)x = b-r \}$ of the TLS problem. -/
noncomputable def tlsMinCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf {v : ℝ | ∃ E r x, IsTLSFeasible A b E r x ∧ v = Matrix.frobNorm (augMat E r) ^ 2}
theorem tlsMinCost_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    tlsMinCost A b =
      sInf {v : ℝ | ∃ E r x, IsTLSFeasible A b E r x ∧ v = Matrix.frobNorm (augMat E r) ^ 2} := rfl
/-- Nonnegativity of `tlsMinCost`. -/
theorem tlsMinCost_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ tlsMinCost A b := by
  rw [tlsMinCost_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨_, _, _, _, rfl⟩; exact sq_nonneg _

/-- Optimality of a backward-error pair $(E, r)$ for the TLS problem. -/
def IsTLSOptimalPair {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∃ x, IsTLSFeasible A b E r x) ∧ Matrix.frobNorm (augMat E r) ^ 2 = tlsMinCost A b
theorem isTLSOptimalPair_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    IsTLSOptimalPair A b E r ↔
      (∃ x, IsTLSFeasible A b E r x) ∧ Matrix.frobNorm (augMat E r) ^ 2 = tlsMinCost A b := Iff.rfl
@[simp, grind =] theorem isTLSOptimalPair_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (E : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) :
    IsTLSOptimalPair A b E r ↔
      (∃ x, IsTLSFeasible A b E r x) ∧ Matrix.frobNorm (augMat E r) ^ 2 = tlsMinCost A b := Iff.rfl

/-- Predicate asserting that $x$ is a TLS solution: $(A + E) x = b - r$ for some optimal pair
$[E \,\, r]$ solving the TLS minimization problem. -/
def IsTLSSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ E r, IsTLSOptimalPair A b E r ∧ IsTLSFeasible A b E r x
theorem isTLSSolution_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSSolution A b x ↔ ∃ E r, IsTLSOptimalPair A b E r ∧ IsTLSFeasible A b E r x := Iff.rfl
@[simp, grind =] theorem isTLSSolution_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSSolution A b x ↔ ∃ E r, IsTLSOptimalPair A b E r ∧ IsTLSFeasible A b E r x := Iff.rfl

/-- Fixed-$x$ TLS variational attainment via `Matrix.isLeast_tls_fixed`. -/
theorem isLeast_tls_fixed_augMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsLeast {v : ℝ | ∃ E r, IsTLSFeasible A b E r x ∧ v = Matrix.frobNorm (augMat E r) ^ 2}
      (‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by
  open scoped Matrix.Norms.Frobenius in
  have hset : {v : ℝ | ∃ E r, IsTLSFeasible A b E r x ∧ v = Matrix.frobNorm (augMat E r) ^ 2} =
      {v : ℝ | ∃ (E : Matrix (Fin m) (Fin n) ℝ) (r' : EuclideanSpace ℝ (Fin m)),
        (A + E).toEuclideanLin x = b + r' ∧ v = ‖E‖ ^ 2 + ‖r'‖ ^ 2} := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨E, r, hfeas, rfl⟩
      rw [isTLSFeasible_iff, sub_eq_add_neg] at hfeas
      exact ⟨E, -r, hfeas, by rw [frobNorm_augMat_sq, Matrix.frobNorm_eq_frobenius_norm, norm_neg]⟩
    · rintro ⟨E, r', hsol, rfl⟩
      exact ⟨E, -r', by rw [isTLSFeasible_iff, sub_neg_eq_add]; exact hsol,
        by rw [frobNorm_augMat_sq, Matrix.frobNorm_eq_frobenius_norm, norm_neg]⟩
  rw [hset]; exact Matrix.isLeast_tls_fixed A b x

/-- Bridge from `tlsMinCost` to `Matrix.sInf_tls_eq_sInf_range`. -/
theorem tlsMinCost_eq_sInf_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    tlsMinCost A b =
      sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [tlsMinCost_def, ← Matrix.sInf_tls_eq_sInf_range A b]
  congr 1; ext v; refine ⟨?_, ?_⟩
  · rintro ⟨E, r, x, hfeas, rfl⟩
    rw [isTLSFeasible_iff, sub_eq_add_neg] at hfeas
    exact ⟨E, -r, x, hfeas, by
      rw [frobNorm_augMat_sq, Matrix.frobNorm_eq_frobenius_norm, norm_neg]⟩
  · rintro ⟨E, r', x, hsol, rfl⟩
    exact ⟨E, -r', x, by rw [isTLSFeasible_iff, sub_neg_eq_add]; exact hsol,
      by rw [frobNorm_augMat_sq, Matrix.frobNorm_eq_frobenius_norm, norm_neg]⟩

/-- For every $x \in \mathbb{R}^n$,
$\mathrm{tlsMinCost}(A, b) \le \frac{\|A x - b\|_2^2}{\|x\|_2^2 + 1}$. -/
theorem tlsMinCost_le_quotient {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    tlsMinCost A b ≤ ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  rw [tlsMinCost_eq_sInf_range]
  exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩ ⟨x, rfl⟩

/-- Variational characterization of `IsTLSSolution`. -/
theorem isTLSSolution_iff_quotient_eq_tlsMinCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSSolution A b x ↔ ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) = tlsMinCost A b := by
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨E, r, ⟨-, hcost⟩, hfeas⟩
    exact le_antisymm (hcost ▸ (isLeast_tls_fixed_augMat A b x).2 ⟨E, r, hfeas, rfl⟩)
      (tlsMinCost_le_quotient A b x)
  · obtain ⟨⟨E, r, hfeas, hnorm⟩, -⟩ := isLeast_tls_fixed_augMat A b x
    exact ⟨E, r, ⟨⟨x, hfeas⟩, hnorm.symm.trans hq⟩, hfeas⟩

private lemma dotProduct_gram_augMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : Fin (n + 1) → ℝ) :
    y ⬝ᵥ (((augMat A b)ᵀ * augMat A b) *ᵥ y) = ∑ i : Fin m, ((augMat A b *ᵥ y) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

private lemma snoc_neg_one_dotProduct_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) ⬝ᵥ (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) =
      ‖x‖ ^ 2 + 1 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Fin.sum_univ_castSucc, Real.norm_eq_abs, sq]

private lemma snoc_neg_one_dotProduct_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) ⬝ᵥ
        (((augMat A b)ᵀ * augMat A b) *ᵥ (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ)) =
      ‖A.toEuclideanLin x - b‖ ^ 2 := by
  rw [dotProduct_gram_augMat, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun (augMat_mulVec_snoc A b x.ofLp (-1)) i
  simp only [hi, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply]
  ring

/-- The shifted Gram matrix $[A \,\, b]^T [A \,\, b] - \sigma_{n+1}^2 I_{n+1}$ is positive
semidefinite. -/
theorem posSemidef_augMat_gram_sub_sq_sigma_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ((augMat A b)ᵀ * augMat A b - (sigma A b (Fin.last n) ^ 2) • 1).PosSemidef := by
  let hG := isHermitian_gram (augMat A b)
  have hmin : hG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ = sigma A b (Fin.last n) ^ 2 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, sq_sigma_eq_eigenvalues₀]
    exact congrArg hG.eigenvalues₀ (Fin.ext (by simp))
  have hsymm : ((augMat A b)ᵀ * augMat A b - (sigma A b (Fin.last n) ^ 2) • 1).IsHermitian :=
    hG.sub (by ext i j; simp [Matrix.one_apply, eq_comm])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun y ↦ ?_
  simp only [star_trivial]
  by_cases hy : y = 0
  · simp [hy]
  · have hray := hG.eigenvaluesInc_zero_le_rayleighQuotient hy
    rw [hmin, Matrix.le_rayleighQuotient_iff hy] at hray
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    exact hray

/-- **Exact spectral identification of the TLS minimum**: for all $A \in \mathbb{R}^{m \times n}$
and $b \in \mathbb{R}^m$, $\mathrm{tlsMinCost}(A, b) = \sigma_{n+1}([A \,\, b])^2$. -/
theorem tlsMinCost_eq_sq_sigma_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    tlsMinCost A b = sigma A b (Fin.last n) ^ 2 := by
  let B := augMat A b
  let G := Bᵀ * B
  let hG := isHermitian_gram B
  let s := sigma A b (Fin.last n)
  refine le_antisymm ?_ ?_
  · let hTsymm : (Matrix.toEuclideanLin G).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hG
    let e := hTsymm.eigenvectorBasis finrank_euclideanSpace
    let idx : Fin (Fintype.card (Fin (n + 1))) :=
      Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n)
    let v : EuclideanSpace ℝ (Fin (n + 1)) := e idx
    have hv_norm : ‖v‖ = 1 := e.orthonormal.1 idx
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hv2
      simp only [Real.norm_eq_abs, sq_abs] at hv2
      simpa only [dotProduct, sq] using hv2
    have hv_eig : G *ᵥ v.ofLp = (s ^ 2) • v.ofLp := by
      have happ := congrArg WithLp.ofLp (hTsymm.apply_eigenvectorBasis finrank_euclideanSpace idx)
      have hev : hTsymm.eigenvalues finrank_euclideanSpace idx = s ^ 2 :=
        (sq_sigma_eq_eigenvalues₀ A b (Fin.last n)).symm
      change G *ᵥ (e idx).ofLp = (s ^ 2) • (e idx).ofLp
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
        RCLike.ofReal_real_eq_id, id_eq, hev] using happ
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ v.ofLp j.castSucc
    let γ : ℝ := v.ofLp (Fin.last n)
    have hv_snoc : (Fin.snoc w.ofLp γ : Fin (n + 1) → ℝ) = v.ofLp := by
      ext j; cases j using Fin.lastCases <;> simp [w, γ]
    have hw_norm_sq : ‖w‖ ^ 2 + γ ^ 2 = 1 := by
      have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hv2
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [w, γ, Real.norm_eq_abs, sq_abs] using hv2
    have hBv_sq : ∑ i : Fin m, ((B *ᵥ v.ofLp) i) ^ 2 = s ^ 2 := by
      rw [← dotProduct_gram_augMat, hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    by_cases hγ : γ ≠ 0
    · let x : EuclideanSpace ℝ (Fin n) := (-γ⁻¹) • w
      have hyx : (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) = (-γ⁻¹) • v.ofLp := by
        ext j; cases j using Fin.lastCases
        · simp [γ, inv_mul_cancel₀ hγ]
        · simp [x, w]
      have hnum : ‖A.toEuclideanLin x - b‖ ^ 2 = γ⁻¹ ^ 2 * s ^ 2 := by
        rw [← snoc_neg_one_dotProduct_gram, hyx, Matrix.mulVec_smul, hv_eig, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, hv_dot, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      have hden : ‖x‖ ^ 2 + 1 = γ⁻¹ ^ 2 := by
        rw [← snoc_neg_one_dotProduct_self, hyx, smul_dotProduct, dotProduct_smul, hv_dot,
          smul_eq_mul, smul_eq_mul]; ring
      exact (tlsMinCost_le_quotient A b x).trans_eq
        (by rw [hnum, hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 (inv_ne_zero hγ))])
    · push Not at hγ
      have hw_norm : ‖w‖ ^ 2 = 1 := by linarith [hw_norm_sq, show γ ^ 2 = 0 by simp [hγ]]
      have hAw_eq : B *ᵥ v.ofLp = (A.toEuclideanLin w).ofLp := by
        rw [← hv_snoc, hγ, augMat_mulVec_snoc, zero_smul, add_zero]; rfl
      have hAw_sq : ‖A.toEuclideanLin w‖ ^ 2 = s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simpa only [Real.norm_eq_abs, sq_abs, ← hAw_eq] using hBv_sq
      have hortho : ⟪A.toEuclideanLin w, b⟫_ℝ = 0 := by
        have hlast := congrFun hv_eig (Fin.last n)
        have hlhs : (G *ᵥ v.ofLp) (Fin.last n) = ⟪A.toEuclideanLin w, b⟫_ℝ := by
          change ((Bᵀ * B) *ᵥ v.ofLp) (Fin.last n) = _
          rw [← Matrix.mulVec_mulVec, hAw_eq]
          simp [B, Matrix.mulVec, dotProduct, PiLp.inner_apply]
        have hrhs : ((s ^ 2) • v.ofLp) (Fin.last n) = 0 := by simp [γ, hγ]
        linarith
      by_contra hlt; push Not at hlt
      let δ := tlsMinCost A b - s ^ 2
      have hδ : 0 < δ := sub_pos.mpr hlt
      let t : ℝ := ‖b‖ / Real.sqrt δ + 1
      have ht_nonneg : 0 ≤ ‖b‖ / Real.sqrt δ := by positivity
      have ht_sq : ‖b‖ ^ 2 < δ * (t ^ 2 + 1) := by
        have h2 : ‖b‖ < t * Real.sqrt δ :=
          (div_lt_iff₀ (Real.sqrt_pos.mpr hδ)).mp (by dsimp [t]; linarith)
        have h3 := pow_le_pow_left₀ (norm_nonneg b) h2.le 2
        rw [mul_pow, Real.sq_sqrt hδ.le] at h3
        have ht1 : 1 ≤ t := by dsimp [t]; linarith
        nlinarith
      have hle_t := tlsMinCost_le_quotient A b (t • w)
      have hnum : ‖A.toEuclideanLin (t • w) - b‖ ^ 2 = t ^ 2 * s ^ 2 + ‖b‖ ^ 2 := by
        simp [map_smul, @norm_sub_sq ℝ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hAw_sq,
          inner_smul_left, hortho]
      have hden : ‖t • w‖ ^ 2 + 1 = t ^ 2 + 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw_norm, mul_one]
      rw [hnum, hden, le_div_iff₀ (by positivity)] at hle_t
      nlinarith [sq_nonneg s]
  · rw [tlsMinCost_eq_sInf_range]
    refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    dsimp only; rw [le_div_iff₀ (by positivity)]
    have hpsd := (posSemidef_augMat_gram_sub_sq_sigma_last A b).dotProduct_mulVec_nonneg
      (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, snoc_neg_one_dotProduct_self,
      snoc_neg_one_dotProduct_gram] at hpsd
    exact hpsd

/-- Characterization of `IsTLSSolution` via attainment of $\sigma_{n+1}^2$. -/
theorem isTLSSolution_iff_quotient_eq_sq_sigma_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSSolution A b x ↔
      ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) = sigma A b (Fin.last n) ^ 2 := by
  rw [isTLSSolution_iff_quotient_eq_tlsMinCost, tlsMinCost_eq_sq_sigma_last]

/-- Direct unsquared Frobenius-norm optimality characterization of `IsTLSOptimalPair`: $(E, r)$ is
optimal if and only if it is feasible and minimizes $\|[E \,\, r]\|_F$ over all feasible pairs. -/
theorem isTLSOptimalPair_iff_forall_frobNorm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (E : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    IsTLSOptimalPair A b E r ↔
      (∃ x, IsTLSFeasible A b E r x) ∧
        ∀ E' r' x', IsTLSFeasible A b E' r' x' →
          Matrix.frobNorm (augMat E r) ≤ Matrix.frobNorm (augMat E' r') := by
  rw [isTLSOptimalPair_iff]
  refine and_congr_right fun ⟨x, hfeas⟩ ↦ ⟨fun hcost E' r' x' h' ↦ ?_, fun hmin ↦ ?_⟩
  · refine (sq_le_sq₀ (Matrix.frobNorm_nonneg _) (Matrix.frobNorm_nonneg _)).mp (hcost.trans_le ?_)
    rw [tlsMinCost_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩ ⟨E', r', x', h', rfl⟩
  · rw [tlsMinCost_def]
    refine le_antisymm ?_ (csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩
      ⟨E, r, x, hfeas, rfl⟩)
    refine le_csInf ⟨_, E, r, x, hfeas, rfl⟩ ?_
    rintro _ ⟨E', r', x', h', rfl⟩
    exact pow_le_pow_left₀ (Matrix.frobNorm_nonneg _) (hmin E' r' x' h') 2

/-- Unsquared Frobenius-norm infimum identity $\inf \|[E \,\, r]\|_F = \sigma_{n+1}([A \,\, b])$. -/
theorem sInf_tls_frobNorm_eq_sigma_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    sInf {u : ℝ | ∃ E r x, IsTLSFeasible A b E r x ∧ u = Matrix.frobNorm (augMat E r)} =
      sigma A b (Fin.last n) := by
  let S₁ := {u : ℝ | ∃ E r x, IsTLSFeasible A b E r x ∧ u = Matrix.frobNorm (augMat E r)}
  have hfeas₀ : IsTLSFeasible A b 0 b 0 := by simp [IsTLSFeasible]
  have hne₁ : S₁.Nonempty := ⟨Matrix.frobNorm (augMat 0 b), 0, b, 0, hfeas₀, rfl⟩
  have hbdd₁ : BddBelow S₁ := ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact Matrix.frobNorm_nonneg _⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hne₁ ?_)
  · have hlt_sq : tlsMinCost A b < (sigma A b (Fin.last n) + ε) ^ 2 := by
      rw [tlsMinCost_eq_sq_sigma_last]; nlinarith [sigma_nonneg A b (Fin.last n)]
    let S₂ := {v : ℝ | ∃ E r x, IsTLSFeasible A b E r x ∧ v = Matrix.frobNorm (augMat E r) ^ 2}
    have hbdd₂ : BddBelow S₂ := ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩
    have hne₂ : S₂.Nonempty := ⟨_, 0, b, 0, hfeas₀, rfl⟩
    obtain ⟨_, ⟨E, r, x, hfeas, rfl⟩, hv⟩ := (csInf_lt_iff hbdd₂ hne₂).mp hlt_sq
    exact (csInf_le hbdd₁ ⟨E, r, x, hfeas, rfl⟩).trans_lt
      ((sq_lt_sq₀ (Matrix.frobNorm_nonneg _) (by linarith [sigma_nonneg A b (Fin.last n)])).mp hv)
  · rintro _ ⟨E, r, x, hfeas, rfl⟩
    refine (sq_le_sq₀ (sigma_nonneg A b (Fin.last n)) (Matrix.frobNorm_nonneg _)).mp ?_
    rw [← tlsMinCost_eq_sq_sigma_last, tlsMinCost_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; positivity⟩ ⟨E, r, x, hfeas, rfl⟩

end TLSVariational

/-! ### 3. Golub–Van Loan Existence & Uniqueness Theorem and Optimality / Gradient Identities -/

section GolubVanLoan

/-- Canonical closed-form total least squares solution
$x_{\mathrm{TLS}} = (A^T A - \sigma_{n+1}^2 I_n)^{-1} A^T b$. -/
noncomputable def tlsSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹) *ᵥ (Aᵀ *ᵥ b.ofLp))

/-- Definitional expansion of `tlsSolution`. -/
theorem tlsSolution_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    tlsSolution A b =
      WithLp.toLp 2 (((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹) *ᵥ (Aᵀ *ᵥ b.ofLp)) := rfl

@[simp, grind =]
theorem ofLp_tlsSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (tlsSolution A b).ofLp =
      ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹) *ᵥ (Aᵀ *ᵥ b.ofLp) := rfl

/-- Canonical total least squares residual vector $r = A x_{\mathrm{TLS}} - b$. -/
noncomputable def tlsResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  A.toEuclideanLin (tlsSolution A b) - b

/-- Definitional expansion of `tlsResidual`. -/
theorem tlsResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    tlsResidual A b = A.toEuclideanLin (tlsSolution A b) - b := rfl

@[simp, grind =]
theorem ofLp_tlsResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (tlsResidual A b).ofLp = A *ᵥ (tlsSolution A b).ofLp - b.ofLp := rfl

/-- Under $\sigma_{n+1} < \hat{\sigma}_n$, $A^T A - \sigma_{n+1}^2 I_n$ is positive definite. -/
theorem posDef_gram_sub_sq_sigma_last {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).PosDef := by
  let hATA := isHermitian_gram A
  have hsymm : (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).IsHermitian :=
    hATA.sub (by ext i j; simp [Matrix.one_apply, eq_comm])
  have hmin : hATA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, sq_hatSigma_eq_eigenvalues₀]
    exact congrArg hATA.eigenvalues₀ (Fin.ext (by simp))
  have hsq_lt : sigma A b (Fin.last n) ^ 2 <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 :=
    pow_lt_pow_left₀ hcond (sigma_nonneg A b (Fin.last n)) two_ne_zero
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  simp only [star_trivial]
  have hray := hATA.eigenvaluesInc_zero_le_rayleighQuotient hx
  rw [hmin, Matrix.le_rayleighQuotient_iff hx] at hray
  have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) fun h ↦ hx <| funext fun i ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ mul_self_nonneg (x j)).mp h.symm i (Finset.mem_univ i))
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_pos]
  exact (mul_lt_mul_of_pos_right hsq_lt hxx_pos).trans_le hray

/-- Under $\sigma_{n+1} < \hat{\sigma}_n$, $A^T A - \sigma_{n+1}^2 I_n$ is invertible (`IsUnit`). -/
theorem isUnit_gram_sub_sq_sigma_last {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    IsUnit (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1) :=
  (posDef_gram_sub_sq_sigma_last hcond).isUnit

/-- First $n$ rows of `([A | b]ᵀ * [A | b]) *ᵥ v = s² • v`. -/
private lemma gram_augMat_eigenvector_top_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {v : Fin (n + 1) → ℝ} {s : ℝ}
    (hv : ((augMat A b)ᵀ * augMat A b) *ᵥ v = (s ^ 2) • v) :
    (Aᵀ * A - (s ^ 2) • 1) *ᵥ (fun j : Fin n ↦ v j.castSucc) =
      (-v (Fin.last n)) • (Aᵀ *ᵥ b.ofLp) := by
  ext j
  have hj := congrFun hv j.castSucc
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    augMat_transpose_mul_self_castSucc_castSucc, augMat_transpose_mul_self_castSucc_last,
    Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply] at hj ⊢
  have hdiag : ∑ k : Fin n, ((Aᵀ * A) j k - s ^ 2 * if j = k then 1 else 0) * v k.castSucc =
      (∑ k : Fin n, (Aᵀ * A) j k * v k.castSucc) - s ^ 2 * v j.castSucc := by
    simp [sub_mul, Finset.sum_sub_distrib, mul_ite]
  rw [hdiag]; linarith

private lemma svd_col_last_ne_zero_and_ratio {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {v : Fin (n + 1) → ℝ} (hv_unit : v ⬝ᵥ v = 1)
    (hv_eig : ((augMat A b)ᵀ * augMat A b) *ᵥ v = (sigma A b (Fin.last n) ^ 2) • v) :
    v (Fin.last n) ≠ 0 ∧
      ∀ j : Fin n, (tlsSolution A b).ofLp j = -v j.castSucc / v (Fin.last n) := by
  let P := Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp (isUnit_gram_sub_sq_sigma_last hcond)
  let w : Fin n → ℝ := fun j ↦ v j.castSucc
  have htop : P *ᵥ w = (-v (Fin.last n)) • (Aᵀ *ᵥ b.ofLp) :=
    gram_augMat_eigenvector_top_rows A b hv_eig
  have hv_last_ne : v (Fin.last n) ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero, zero_smul] at htop
    have hw0 := congrArg (P⁻¹ *ᵥ ·) htop
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hw0
    have hv0 : v = 0 := funext fun j ↦ by
      cases j using Fin.lastCases
      · exact h0
      · exact congrFun hw0 _
    rw [hv0, dotProduct_zero] at hv_unit; norm_num at hv_unit
  refine ⟨hv_last_ne, fun j ↦ ?_⟩
  have hw_eq := congrArg (P⁻¹ *ᵥ ·) htop
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hw_eq
  have hj := congrFun hw_eq j
  simp only [w, Pi.smul_apply, smul_eq_mul] at hj
  change (P⁻¹ *ᵥ (Aᵀ *ᵥ b.ofLp)) j = -v j.castSucc / v (Fin.last n)
  rw [hj]; field_simp [hv_last_ne]

/-- **Golub–Van Loan TLS existence and uniqueness theorem**: under $n > 0$, $n < m$, and
$\sigma_{n+1} < \hat{\sigma}_n$, $A^T A - \sigma_{n+1}^2 I_n$ is positive definite, the TLS problem
has a unique solution equal to `tlsSolution A b` ($= (A^T A - \sigma_{n+1}^2 I_n)^{-1} A^T b$), and
for every thin SVD `D` of `augMat A b`, `D.V (Fin.last n) (Fin.last n) ≠ 0` and
$x_j = - V_{j, n+1} / V_{n+1, n+1}$. -/
theorem golubVanLoan_tls_existsUnique {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).PosDef ∧
      (∃! x, IsTLSSolution A b x) ∧
      IsTLSSolution A b (tlsSolution A b) ∧
      (∀ D : Matrix.CompactSVD m (n + 1) (n + 1), IsThinSVD D (augMat A b) →
        D.V (Fin.last n) (Fin.last n) ≠ 0 ∧
          ∀ j : Fin n,
            (tlsSolution A b).ofLp j =
              -D.V j.castSucc (Fin.last n) / D.V (Fin.last n) (Fin.last n)) := by
  have hP := posDef_gram_sub_sq_sigma_last hcond
  have hP_det : IsUnit (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).det :=
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).isUnit_iff_isUnit_det.mp hP.isUnit
  have hSVD : ∀ D : Matrix.CompactSVD m (n + 1) (n + 1), IsThinSVD D (augMat A b) →
      D.V (Fin.last n) (Fin.last n) ≠ 0 ∧
        ∀ j : Fin n, (tlsSolution A b).ofLp j =
          -D.V j.castSucc (Fin.last n) / D.V (Fin.last n) (Fin.last n) := fun D hD ↦ by
    have hv_unit : (fun j ↦ D.V j (Fin.last n)) ⬝ᵥ (fun j ↦ D.V j (Fin.last n)) = 1 := by
      simpa only [↓reduceIte] using hD.1.dotProduct_col_V (Fin.last n) (Fin.last n)
    have hv_eig : ((augMat A b)ᵀ * augMat A b) *ᵥ (fun j ↦ D.V j (Fin.last n)) =
        (sigma A b (Fin.last n) ^ 2) • (fun j ↦ D.V j (Fin.last n)) := by
      rw [← hD.s_eq_sigma hmn (Fin.last n)]
      exact hD.1.transpose_mul_self_mulVec_col_V (Fin.last n)
    exact svd_col_last_ne_zero_and_ratio hcond hv_unit hv_eig
  obtain ⟨D₀, hD₀⟩ := exists_isThinSVD (Nat.succ_le_of_lt hmn) (augMat A b)
  obtain ⟨hV_ne, hV_ratio⟩ := hSVD D₀ hD₀
  have hsol : IsTLSSolution A b (tlsSolution A b) := by
    rw [isTLSSolution_iff_quotient_eq_sq_sigma_last]
    let v₀ : Fin (n + 1) → ℝ := fun j ↦ D₀.V j (Fin.last n)
    let γ₀ : ℝ := D₀.V (Fin.last n) (Fin.last n)
    have hy : (Fin.snoc (tlsSolution A b).ofLp (-1) : Fin (n + 1) → ℝ) = (-γ₀⁻¹) • v₀ := by
      ext j; cases j using Fin.lastCases
      · simp [v₀, γ₀, inv_mul_cancel₀ hV_ne]
      · rename_i k; simp only [Fin.snoc_castSucc, hV_ratio k, Pi.smul_apply, smul_eq_mul, v₀, γ₀]
        ring
    have hv₀_unit : v₀ ⬝ᵥ v₀ = 1 := by
      simpa only [v₀, ↓reduceIte] using hD₀.1.dotProduct_col_V (Fin.last n) (Fin.last n)
    have hv₀_eig : ((augMat A b)ᵀ * augMat A b) *ᵥ v₀ = (sigma A b (Fin.last n) ^ 2) • v₀ := by
      rw [← hD₀.s_eq_sigma hmn (Fin.last n)]
      exact hD₀.1.transpose_mul_self_mulVec_col_V (Fin.last n)
    have hden : ‖tlsSolution A b‖ ^ 2 + 1 = γ₀⁻¹ ^ 2 := by
      rw [← snoc_neg_one_dotProduct_self, hy, smul_dotProduct, dotProduct_smul, hv₀_unit,
        smul_eq_mul, smul_eq_mul]; ring
    have hnum : ‖A.toEuclideanLin (tlsSolution A b) - b‖ ^ 2 =
        γ₀⁻¹ ^ 2 * sigma A b (Fin.last n) ^ 2 := by
      rw [← snoc_neg_one_dotProduct_gram, hy, Matrix.mulVec_smul, hv₀_eig, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hv₀_unit, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    rw [hnum, hden, mul_div_cancel_left₀ _ (pow_ne_zero 2 (inv_ne_zero hV_ne))]
  have huniq : ∀ x, IsTLSSolution A b x → x = tlsSolution A b := fun x hx ↦ by
    rw [isTLSSolution_iff_quotient_eq_sq_sigma_last] at hx
    let y : Fin (n + 1) → ℝ := Fin.snoc x.ofLp (-1)
    let M := (augMat A b)ᵀ * augMat A b - (sigma A b (Fin.last n) ^ 2) • 1
    have hy_quad : star y ⬝ᵥ (M *ᵥ y) = 0 := by
      simp only [M, y, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, snoc_neg_one_dotProduct_self,
        snoc_neg_one_dotProduct_gram]
      have hmul := (div_eq_iff (by positivity : ‖x‖ ^ 2 + 1 ≠ 0)).mp hx
      linarith
    have hMy : M *ᵥ y = 0 :=
      (posSemidef_augMat_gram_sub_sq_sigma_last A b).dotProduct_mulVec_zero_iff.mp hy_quad
    have hy_eig : ((augMat A b)ᵀ * augMat A b) *ᵥ y = (sigma A b (Fin.last n) ^ 2) • y := by
      simpa only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        using hMy
    have htop := gram_augMat_eigenvector_top_rows A b hy_eig
    simp only [y, Fin.snoc_castSucc, Fin.snoc_last, neg_neg, one_smul] at htop
    apply WithLp.ofLp_injective 2
    have hinv := congrArg ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ *ᵥ ·) htop
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec] at hinv
  exact ⟨hP, ⟨tlsSolution A b, hsol, huniq⟩, hsol, hSVD⟩

/-- SVD formula for `tlsSolution` stated directly on `Matrix.CompactSVD.IsOrderedThinSVD`. -/
theorem golubVanLoan_svd_of_isOrderedThinSVD {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (min m (n + 1))}
    (hD : D.IsOrderedThinSVD (augMat A b)) :
    let lastIdx : Fin (min m (n + 1)) :=
      Fin.cast (min_eq_right (Nat.succ_le_of_lt hmn)).symm (Fin.last n)
    D.V (Fin.last n) lastIdx ≠ 0 ∧
      ∀ j : Fin n,
        (tlsSolution A b).ofLp j = -D.V j.castSucc lastIdx / D.V (Fin.last n) lastIdx := by
  simpa [Matrix.CompactSVD.castRank_V] using
    (golubVanLoan_tls_existsUnique hmn hcond).2.2.2 _
      (IsThinSVD.of_isOrderedThinSVD (Nat.succ_le_of_lt hmn) hD)

/-- Under $n < m$ and $\sigma_{n+1} < \hat{\sigma}_n$, `tlsSolution A b` solves the TLS problem. -/
theorem isTLSSolution_tlsSolution {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    IsTLSSolution A b (tlsSolution A b) :=
  (golubVanLoan_tls_existsUnique hmn hcond).2.2.1

/-- Uniqueness characterization: `IsTLSSolution A b x ↔ x = tlsSolution A b`. -/
theorem isTLSSolution_iff_eq_tlsSolution {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsTLSSolution A b x ↔ x = tlsSolution A b := by
  obtain ⟨-, ⟨x₀, _, huniq⟩, hsol, -⟩ := golubVanLoan_tls_existsUnique hmn hcond
  have hx₀ : x₀ = tlsSolution A b := (huniq _ hsol).symm
  exact ⟨fun hx ↦ (huniq x hx).trans hx₀, fun hx ↦ hx ▸ hsol⟩

/-- **TLS optimal objective identity**:
$\sigma_{n+1}^2 = \frac{\|r\|_2^2}{1 + \|x_{\mathrm{TLS}}\|_2^2}$ where
$r = A x_{\mathrm{TLS}} - b$. -/
theorem sq_sigma_last_eq_norm_sq_div {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    sigma A b (Fin.last n) ^ 2 = ‖tlsResidual A b‖ ^ 2 / (1 + ‖tlsSolution A b‖ ^ 2) := by
  have hsol := (isTLSSolution_iff_quotient_eq_sq_sigma_last A b (tlsSolution A b)).mp
    (isTLSSolution_tlsSolution hmn hcond)
  rw [tlsResidual_def, add_comm 1 (‖tlsSolution A b‖ ^ 2)]
  exact hsol.symm

/-- **TLS gradient / normal equation**: $A^T r = \sigma_{n+1}^2 x_{\mathrm{TLS}}$. -/
theorem transpose_mulVec_tlsResidual {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    Aᵀ.toEuclideanLin (tlsResidual A b) = (sigma A b (Fin.last n) ^ 2) • tlsSolution A b := by
  let P := Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp (isUnit_gram_sub_sq_sigma_last hcond)
  have hPx : P *ᵥ (tlsSolution A b).ofLp = Aᵀ *ᵥ b.ofLp := by
    change P *ᵥ (P⁻¹ *ᵥ (Aᵀ *ᵥ b.ofLp)) = Aᵀ *ᵥ b.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP_det, Matrix.one_mulVec]
  apply WithLp.ofLp_injective 2; ext j
  have hj := congrFun hPx j
  simp only [P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ofLp_tlsResidual, Matrix.mulVec_sub,
    Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Quotient form of the TLS gradient equation:
$A^T r = \frac{\|r\|_2^2}{1 + \|x_{\mathrm{TLS}}\|_2^2} x_{\mathrm{TLS}}$. -/
theorem transpose_mulVec_tlsResidual_eq_div_smul {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    Aᵀ.toEuclideanLin (tlsResidual A b) =
      (‖tlsResidual A b‖ ^ 2 / (1 + ‖tlsSolution A b‖ ^ 2)) • tlsSolution A b := by
  rw [← sq_sigma_last_eq_norm_sq_div hmn hcond]
  exact transpose_mulVec_tlsResidual hcond

/-- **Last right singular vector representation up to sign $\pm 1$**: for any thin SVD `D` of
`augMat A b` under $n < m$ and $\sigma_{n+1} < \hat{\sigma}_n$, there exists $s \in \{1, -1\}$ such
that $v_{n+1} = s \frac{1}{\sqrt{1 + \|x_{\mathrm{TLS}}\|_2^2}} [x_{\mathrm{TLS}}^T, -1]^T$. -/
theorem rightSingularVec_last_eq {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    ∃ s ∈ ({1, -1} : Set ℝ), ∀ j : Fin (n + 1),
      D.V j (Fin.last n) =
        s * (1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2)) *
          (Fin.snoc (tlsSolution A b).ofLp (-1) : Fin (n + 1) → ℝ) j := by
  obtain ⟨hV_ne, hV_ratio⟩ := (golubVanLoan_tls_existsUnique hmn hcond).2.2.2 D hD
  let γ := D.V (Fin.last n) (Fin.last n)
  have hcol : (fun j ↦ D.V j (Fin.last n)) =
      (-γ) • (Fin.snoc (tlsSolution A b).ofLp (-1) : Fin (n + 1) → ℝ) := by
    ext j; cases j using Fin.lastCases
    · simp [γ]
    · rename_i k; simp only [Fin.snoc_castSucc, hV_ratio k, Pi.smul_apply, smul_eq_mul, γ]
      field_simp [hV_ne]
  have hv_unit : (fun j ↦ D.V j (Fin.last n)) ⬝ᵥ (fun j ↦ D.V j (Fin.last n)) = 1 := by
    simpa only [↓reduceIte] using hD.1.dotProduct_col_V (Fin.last n) (Fin.last n)
  rw [hcol, smul_dotProduct, dotProduct_smul, snoc_neg_one_dotProduct_self, smul_eq_mul,
    smul_eq_mul] at hv_unit
  have hden_pos : 0 < 1 + ‖tlsSolution A b‖ ^ 2 := by positivity
  have habs : |-γ| = 1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
    refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, div_pow, one_pow, Real.sq_sqrt hden_pos.le, eq_div_iff hden_pos.ne']
    linarith
  by_cases hneg : 0 ≤ -γ
  · refine ⟨1, Set.mem_insert 1 {-1}, fun j ↦ ?_⟩
    simpa only [one_mul, ← habs, abs_of_nonneg hneg, Pi.smul_apply, smul_eq_mul] using
      congrFun hcol j
  · refine ⟨-1, Set.mem_insert_of_mem 1 rfl, fun j ↦ ?_⟩
    push Not at hneg
    simpa only [neg_one_mul, ← habs, abs_of_neg hneg, neg_neg, Pi.smul_apply, smul_eq_mul] using
      congrFun hcol j

/-- Version of `rightSingularVec_last_eq` on `Matrix.CompactSVD.IsOrderedThinSVD`. -/
theorem rightSingularVec_last_eq_of_isOrderedThinSVD {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (min m (n + 1))}
    (hD : D.IsOrderedThinSVD (augMat A b)) :
    let lastIdx : Fin (min m (n + 1)) :=
      Fin.cast (min_eq_right (Nat.succ_le_of_lt hmn)).symm (Fin.last n)
    ∃ s ∈ ({1, -1} : Set ℝ), ∀ j : Fin (n + 1),
      D.V j lastIdx =
        s * (1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2)) *
          (Fin.snoc (tlsSolution A b).ofLp (-1) : Fin (n + 1) → ℝ) j := by
  simpa [Matrix.CompactSVD.castRank_V] using rightSingularVec_last_eq hmn hcond
    (IsThinSVD.of_isOrderedThinSVD (Nat.succ_le_of_lt hmn) hD)

/-- Under $0 < \sigma_{n+1} < \hat{\sigma}_n$ and $n < m$, `tlsResidual A b ≠ 0`. -/
theorem tlsResidual_ne_zero {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    tlsResidual A b ≠ 0 := fun hr0 ↦ by
  have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond
  rw [hr0, norm_zero, zero_pow two_ne_zero, zero_div] at hsq
  exact (pow_pos hpos 2).ne' hsq

/-- Under $n < m$ and $\sigma_{n+1} < \hat{\sigma}_n$, $0 < \sigma_{n+1}$ iff `tlsResidual ≠ 0`. -/
theorem sigma_last_pos_iff_tlsResidual_ne_zero {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < sigma A b (Fin.last n) ↔ tlsResidual A b ≠ 0 := by
  refine ⟨fun hpos ↦ tlsResidual_ne_zero hmn hpos hcond, fun hne ↦ ?_⟩
  have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond
  have hr_pos : 0 < ‖tlsResidual A b‖ ^ 2 / (1 + ‖tlsSolution A b‖ ^ 2) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (by positivity)
  rw [← hsq] at hr_pos
  exact lt_of_le_of_ne (sigma_nonneg A b (Fin.last n)) fun h0 ↦ by simp [← h0] at hr_pos

/-- Compatibility characterization: $\sigma_{n+1} = 0$ iff $b \in \mathcal{R}(A)$ when
$\hat{\sigma}_n > 0$. -/
theorem sigma_last_eq_zero_iff_mem_range {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hrank : 0 < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    sigma A b (Fin.last n) = 0 ↔ b ∈ LinearMap.range A.toEuclideanLin := by
  refine ⟨fun h0 ↦ ?_, fun ⟨x₀, hx₀⟩ ↦ ?_⟩
  · have hsq := sq_sigma_last_eq_norm_sq_div hmn (h0 ▸ hrank)
    rw [h0, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hsq
    have hr0 : tlsResidual A b = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq.resolve_right (by positivity)))
    exact ⟨tlsSolution A b, sub_eq_zero.mp hr0⟩
  · have hle := tlsMinCost_le_quotient A b x₀
    rw [tlsMinCost_eq_sq_sigma_last, hx₀, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

end GolubVanLoan

/-! ### 4. Kronecker Product Block Matrices for Condition Number Formulas -/

section KroneckerBlocks

/-- The $m \times (n + 1) m$ Kronecker matrix $G(x) = [x^T \,\, -1] \otimes I_m$. -/
def gMat {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin (n + 1) × Fin m) ℝ :=
  ((Matrix.replicateRow Unit (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ)) ⊗ₖ
    (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix (fun i ↦ ((), i)) id

/-- Definitional expansion of `gMat`. -/
theorem gMat_def {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gMat (m := m) x =
      ((Matrix.replicateRow Unit (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ)) ⊗ₖ
        (1 : Matrix (Fin m) (Fin m) ℝ)).submatrix (fun i ↦ ((), i)) id := rfl

@[simp, grind =]
theorem gMat_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin m)
    (jk : Fin (n + 1) × Fin m) :
    gMat x i jk =
      (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) jk.1 * (1 : Matrix (Fin m) (Fin m) ℝ) i jk.2 := rfl

/-- The $n \times (n + 1) m$ block-Kronecker matrix $[I_n \otimes r^T \,\, O]$. -/
def idKroneckerRowPad {m n : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin (n + 1) × Fin m) ℝ :=
  Matrix.of fun l jk ↦
    (Fin.snoc
      (fun j₀ : Fin n ↦
        ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow Unit r.ofLp) (l, ()) (j₀, jk.2))
      0 : Fin (n + 1) → ℝ) jk.1

/-- Definitional expansion of `idKroneckerRowPad`. -/
theorem idKroneckerRowPad_def {m n : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    idKroneckerRowPad (n := n) r =
      Matrix.of fun l jk ↦
        (Fin.snoc
          (fun j₀ : Fin n ↦
            ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow Unit r.ofLp) (l, ()) (j₀, jk.2))
          0 : Fin (n + 1) → ℝ) jk.1 := rfl

@[simp, grind =]
theorem idKroneckerRowPad_apply {m n : ℕ} (r : EuclideanSpace ℝ (Fin m)) (l : Fin n)
    (jk : Fin (n + 1) × Fin m) :
    idKroneckerRowPad r l jk = if jk.1 = l.castSucc then r.ofLp jk.2 else 0 := by
  rcases jk with ⟨j, k⟩
  cases j using Fin.lastCases
  · have hne : Fin.last n ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
    simp [idKroneckerRowPad_def, hne]
  · rename_i j₀
    rw [idKroneckerRowPad_def]
    simp only [Matrix.of_apply, Fin.snoc_castSucc, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.replicateRow_apply, Fin.castSucc_inj]
    by_cases h : j₀ = l
    · subst h; simp
    · have h' : l ≠ j₀ := Ne.symm h
      simp [h, h']

/-- Action of $G(x) = [x^T \,\, -1] \otimes I_m$ on $[\mathrm{vec}(A')^T, b'^T]^T$. -/
theorem gMat_mulVec_augMat_vec {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (A' : Matrix (Fin m) (Fin n) ℝ) (b' : EuclideanSpace ℝ (Fin m)) :
    gMat x *ᵥ (augMat A' b').vec = A' *ᵥ x.ofLp - b'.ofLp := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum : ∀ j : Fin (n + 1),
      (∑ k : Fin m, gMat x i (j, k) * (augMat A' b').vec (j, k)) =
        (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) j * augMat A' b' i j := fun j ↦ by
    rw [Finset.sum_eq_single i]
    · simp [gMat_apply, Matrix.vec]
    · intro k _ hki; simp [gMat_apply, Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hsum]
  rw [Fin.sum_univ_castSucc, Pi.sub_apply, Matrix.mulVec, dotProduct]
  simp only [Fin.snoc_castSucc, augMat_castSucc, Fin.snoc_last, augMat_last]
  have hmul : ∑ j : Fin n, x.ofLp j * A' i j = ∑ j : Fin n, A' i j * x.ofLp j :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hmul]; ring

/-- Action of $[I_n \otimes r^T \,\, O]$ on $[\mathrm{vec}(A')^T, b'^T]^T$. -/
theorem idKroneckerRowPad_mulVec_augMat_vec {m n : ℕ} (r : EuclideanSpace ℝ (Fin m))
    (A' : Matrix (Fin m) (Fin n) ℝ) (b' : EuclideanSpace ℝ (Fin m)) :
    idKroneckerRowPad r *ᵥ (augMat A' b').vec = A'ᵀ *ᵥ r.ofLp := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, idKroneckerRowPad_apply,
    Matrix.vec, ite_mul, zero_mul, Matrix.transpose_apply]
  rw [Finset.sum_eq_single l.castSucc]
  · simp only [↓reduceIte, augMat_castSucc]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · intro j _ hjl; simp [hjl]
  · intro hl; exact absurd (Finset.mem_univ _) hl

/-- Row Gram identity $G(x) G(x)^T = (\|x\|_2^2 + 1) I_m$. -/
theorem gMat_mul_transpose_self {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gMat x * (gMat x)ᵀ = (‖x‖ ^ 2 + 1) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi
    have hinner : ∀ j : Fin (n + 1),
        (∑ k : Fin m, gMat x i₁ (j, k) * (gMat x)ᵀ (j, k) i₁) =
          (Fin.snoc x.ofLp (-1) : Fin (n + 1) → ℝ) j ^ 2 := fun j ↦ by
      rw [Finset.sum_eq_single i₁]
      · simp [gMat_apply, sq]
      · intro k _ hk; simp [gMat_apply, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  · refine (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hi])
    by_cases hk1 : i₁ = k
    · subst hk1; simp [gMat_apply, Ne.symm hi]
    · simp [gMat_apply, hk1]

/-- Cross-Gram identity $[I_n \otimes r^T \,\, O] G(x)^T = x r^T$. -/
theorem idKroneckerRowPad_mul_transpose_gMat {m n : ℕ} (r : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    idKroneckerRowPad r * (gMat x)ᵀ = Matrix.vecMulVec x.ofLp r.ofLp := by
  ext l i
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l.castSucc]
  · rw [Finset.sum_eq_single i]
    · simp [idKroneckerRowPad_apply, gMat_apply, Matrix.vecMulVec_apply, mul_comm]
    · intro k _ hki; simp [gMat_apply, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hjl; simp [idKroneckerRowPad_apply, hjl]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Row Gram identity $[I_n \otimes r^T \,\, O] [I_n \otimes r^T \,\, O]^T = \|r\|_2^2 I_n$. -/
theorem idKroneckerRowPad_mul_transpose_self {m n : ℕ} (r : EuclideanSpace ℝ (Fin m)) :
    idKroneckerRowPad r * (idKroneckerRowPad r)ᵀ = ‖r‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext l₁ l₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hl : l₁ = l₂
  · subst hl
    rw [Finset.sum_eq_single l₁.castSucc, EuclideanSpace.norm_sq_eq]
    · simp [idKroneckerRowPad_apply, Real.norm_eq_abs, sq]
    · intro j _ hj; simp [idKroneckerRowPad_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine (Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_).trans (by simp [hl])
    by_cases hj1 : j = l₁.castSucc
    · subst hj1; simp [idKroneckerRowPad_apply, Fin.castSucc_inj.not.mpr hl]
    · simp [idKroneckerRowPad_apply, hj1]

end KroneckerBlocks

/-! ### 5. Non-Vacuity Witness on Overdetermined `2 × 1` Systems -/

section Witness

/-- Explicit $2 \times 1$ overdetermined TLS witness ($A = [1, 1]^T$, $b = [2, 0]^T$) satisfying
all standing hypotheses $1 < 2$ and $0 < \sigma_{n+1} < \hat{\sigma}_n$. -/
theorem exists_tls_witness_fin_two_by_one :
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) y.ofLp
    0 < sigma A b (Fin.last 1) ∧
      sigma A b (Fin.last 1) < hatSigma A ⟨0, Nat.zero_lt_one⟩ ∧
      tlsResidual A b ≠ 0 := by
  intro y b A
  obtain ⟨_, _, _, hvTLS, _, _, _⟩ := Matrix.exists_ols_dls_tls_fin_two_by_one
  have hs2 : sigma A b (Fin.last 1) ^ 2 = 3 - Real.sqrt 5 := by
    rw [← tlsMinCost_eq_sq_sigma_last]
    open scoped Matrix.Norms.Frobenius in
    rw [tlsMinCost_eq_sInf_range, ← Matrix.sInf_tls_eq_sInf_range]
    exact hvTLS
  have hr5_lt : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < sigma A b (Fin.last 1) :=
    lt_of_le_of_ne (sigma_nonneg A b (Fin.last 1)) fun h0 ↦ by
      rw [← h0, zero_pow two_ne_zero] at hs2; linarith
  have hhat2 : hatSigma A ⟨0, Nat.zero_lt_one⟩ ^ 2 = 2 := by
    have hsum := sum_sq_hatSigma_eq_frobNorm_sq A
    have hfrob : Matrix.frobNorm A ^ 2 = 2 := by
      rw [Matrix.frobNorm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      norm_num [A, y]
    rw [Fin.sum_univ_one, hfrob] at hsum
    exact hsum
  have hlt_sq : sigma A b (Fin.last 1) ^ 2 < hatSigma A ⟨0, Nat.zero_lt_one⟩ ^ 2 := by
    have hr5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hcond : sigma A b (Fin.last 1) < hatSigma A ⟨0, Nat.zero_lt_one⟩ :=
    lt_of_not_ge fun hge ↦
      hlt_sq.not_ge (pow_le_pow_left₀ (hatSigma_nonneg A ⟨0, Nat.zero_lt_one⟩) hge 2)
  exact ⟨hpos, hcond, tlsResidual_ne_zero (by decide) hpos hcond⟩

end Witness

end Papers.arxiv_1101_2342
