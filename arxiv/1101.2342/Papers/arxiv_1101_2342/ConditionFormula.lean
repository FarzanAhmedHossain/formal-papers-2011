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

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_1101_2342.Preliminaries

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.Matrix.LinearPerturbation
import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Total Least Squares Condition Number Formulas
Formalizes Section 3 of Zhongxiao Jia and Bingyu Li, *"A contribution to the condition number of
the total least squares problem"* (`arXiv:1101.2342v1`), under standard Lean axioms.
## Main declarations
* `riceAbsCond`, `riceRelCond`: Rice absolute and relative condition numbers.
* `tlsDataVec`, `unpackA`, `unpackB`, `tlsMap`, `tlsJacobianMat`: TLS data vectorization, solution
  map, and Kronecker Jacobian $K$.
* `contDiffAt_tlsMap`, `hasStrictFDerivAt_tlsMap`, `tls_perturbation_expansion`: implicit-function
  smoothness and first-order expansion of the TLS map.
* `riceAbsCond_tlsMap`, `riceRelCond_tlsMap`, `spectralNorm_tlsJacobianMat_eq_cholesky`,
  `spectralNorm_tlsJacobianMat_eq_svd`, `spectralNorm_tlsJacobianMat_eq_baboulin`: Kronecker,
  Cholesky, SVD, and Baboulin–Gratton condition number formulas.
* `svdV11`, `svdDiagScale`, `singularValues_svdV11`, `l2CondNumber_svdV11_transpose`: SVD block
  $V_{11}$, diagonal scaling $S$, singular values of $V_{11}$, and $\kappa_2(V_{11}^T)$.
## Source correspondence (`main.tex`, Section 3)
- `\label{Rice_rel}`, `\label{Rice_abs}`: `riceRelCond`, `riceAbsCond`.
- `\label{bigK}`, `\label{vecExpression}`: `tlsJacobianMat`, `contDiffAt_tlsMap`,
  `hasStrictFDerivAt_tlsMap`, `tls_perturbation_expansion`, `tlsMap_isBigO_sq`.
- `\label{knoneckercondform}`, `\label{knoneckercond}`: `riceAbsCond_tlsMap`, `riceRelCond_tlsMap`.
- `\label{forCholeskyfac}`, `\label{treatkronecker}`: `choleskyCondMat`, `posDef_choleskyCondMat`,
  `tlsJacobianMat_mul_transpose_self_eq`, `tlsJacobianMat_mul_transpose_self_eq_choleskyCondMat`,
  `spectralNorm_tlsJacobianMat_eq_cholesky`.
- `\label{myformationforcond}`, `\label{Baboulin}`: `svdV11`, `svdDiagScale`,
  `inv_mul_tlsJacobianMat_mul_transpose_self_eq`, `gram_sub_sq_sigma_last_eq_svdV11`,
  `one_sub_vecMulVec_eq_svdV11_mul_transpose`, `inv_mul_tlsJacobianMat_mul_transpose_self_eq_svd`,
  `spectralNorm_tlsJacobianMat_eq_svd`, `singularValues_svdV11`, `l2CondNumber_svdV11_transpose`,
  `spectralNorm_tlsJacobianMat_eq_baboulin`.
## Formalization notes
* Section 3, Theorem 6, Equation (26): $\kappa_2(V_{11}^T) = \sqrt{1 + \|x\|^2}$ requires
  $n > 1$; for $n = 1$ with $x \ne 0$, $\kappa_2(V_{11}^T) = 1$
  (`l2CondNumber_svdV11_transpose_of_one`, $2 \times 1$ counterexample in `Appendix`;
  see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1101_2342

open scoped InnerProductSpace Matrix ComplexOrder
open Matrix (spectralNorm_def spectralNorm_eq_l2OpNorm spectralNorm_nonneg spectralNorm_smul
  spectralNorm_mul_transpose_self)
open PaperLib

/-! ### 1. Rice Absolute and Relative Condition Numbers -/
section RiceConditionNumbers
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Rice's absolute condition number $\kappa_g(a) = \|g'(a)\|$. -/
noncomputable def riceAbsCond (g : E → F) (a : E) : ℝ := ‖fderiv ℝ g a‖
theorem riceAbsCond_def (g : E → F) (a : E) : riceAbsCond g a = ‖fderiv ℝ g a‖ := rfl
/-- Rice's relative condition number $\kappa^r_g(a) = \|g'(a)\|\,\|a\| / \|g(a)\|$. -/
noncomputable def riceRelCond (g : E → F) (a : E) : ℝ := ‖fderiv ℝ g a‖ * ‖a‖ / ‖g a‖
theorem riceRelCond_def (g : E → F) (a : E) : riceRelCond g a = ‖fderiv ℝ g a‖ * ‖a‖ / ‖g a‖ := rfl
theorem riceAbsCond_nonneg (g : E → F) (a : E) : 0 ≤ riceAbsCond g a := norm_nonneg _
theorem riceRelCond_nonneg (g : E → F) (a : E) : 0 ≤ riceRelCond g a := by
  rw [riceRelCond_def]; positivity
theorem riceRelCond_eq_riceAbsCond_mul_div (g : E → F) (a : E) :
    riceRelCond g a = riceAbsCond g a * ‖a‖ / ‖g a‖ := rfl
theorem riceAbsCond_eq_of_hasFDerivAt {g : E → F} {D : E →L[ℝ] F} {a : E}
    (hg : HasFDerivAt g D a) : riceAbsCond g a = ‖D‖ := by rw [riceAbsCond_def, hg.fderiv]
theorem riceRelCond_eq_of_hasFDerivAt {g : E → F} {D : E →L[ℝ] F} {a : E}
    (hg : HasFDerivAt g D a) : riceRelCond g a = ‖D‖ * ‖a‖ / ‖g a‖ := by
  rw [riceRelCond_def, hg.fderiv]
end RiceConditionNumbers
/-! ### 2. Data Vectorization, TLS Map, and Kronecker Jacobian `K` -/
section TLSDataAndJacobian
/-- Euclidean data vectorization $[\mathrm{vec}(A)^T, b^T]^T$ in $\mathbb{R}^{(n+1)m}$. -/
def tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (n + 1) × Fin m) := WithLp.toLp 2 (augMat A b).vec
theorem tlsDataVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    tlsDataVec A b = WithLp.toLp 2 (augMat A b).vec := rfl
/-- Unpack the $m \times n$ matrix $A$ from $z \in \mathbb{R}^{(n+1)m}$. -/
def unpackA {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ z.ofLp (j.castSucc, i)
theorem unpackA_def {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    unpackA z = Matrix.of fun i j ↦ z.ofLp (j.castSucc, i) := rfl
@[simp, grind =] theorem unpackA_apply {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m))
    (i : Fin m) (j : Fin n) : unpackA z i j = z.ofLp (j.castSucc, i) := rfl
/-- Unpack the right-hand side $b \in \mathbb{R}^m$ from $z \in \mathbb{R}^{(n+1)m}$. -/
def unpackB {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ z.ofLp (Fin.last n, i)
theorem unpackB_def {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    unpackB z = WithLp.toLp 2 fun i ↦ z.ofLp (Fin.last n, i) := rfl
@[simp, grind =] theorem ofLp_unpackB {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m))
    (i : Fin m) : (unpackB z).ofLp i = z.ofLp (Fin.last n, i) := rfl
@[simp, grind =] theorem unpackA_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : unpackA (tlsDataVec A b) = A := by
  ext i j; simp [tlsDataVec_def, Matrix.vec]
@[simp, grind =] theorem unpackB_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : unpackB (tlsDataVec A b) = b := by
  apply WithLp.ofLp_injective 2; ext i; simp [tlsDataVec_def, Matrix.vec]
@[simp, grind =] theorem augMat_unpack {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m))
    (i : Fin m) (j : Fin (n + 1)) : augMat (unpackA z) (unpackB z) i j = z.ofLp (j, i) := by
  cases j using Fin.lastCases <;> simp
@[simp, grind =] theorem tlsDataVec_unpack {m n : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) : tlsDataVec (unpackA z) (unpackB z) = z := by
  apply WithLp.ofLp_injective 2; ext ⟨j, i⟩; simp [tlsDataVec_def, Matrix.vec]
@[simp, grind =] theorem norm_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ‖tlsDataVec A b‖ = Matrix.frobNorm (augMat A b) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.frobNorm_nonneg _)).mp ?_
  rw [tlsDataVec_def, EuclideanSpace.norm_sq_eq, Matrix.frobNorm_sq_eq_sum_sq,
    Fintype.sum_prod_type, Finset.sum_comm]; simp [Matrix.vec, Real.norm_eq_abs, sq_abs]
@[simp, grind =] theorem tlsDataVec_add {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    tlsDataVec (A₁ + A₂) (b₁ + b₂) = tlsDataVec A₁ b₁ + tlsDataVec A₂ b₂ := by
  apply WithLp.ofLp_injective 2; ext ⟨j, i⟩
  cases j using Fin.lastCases <;> simp [tlsDataVec_def, Matrix.vec]
@[simp, grind =] theorem unpackA_sub {m n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    unpackA (z₁ - z₂) = unpackA z₁ - unpackA z₂ := by ext i j; simp
@[simp, grind =] theorem unpackB_add {m n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    unpackB (z₁ + z₂) = unpackB z₁ + unpackB z₂ := by apply WithLp.ofLp_injective 2; ext i; simp
@[simp, grind =] theorem unpackB_sub {m n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    unpackB (z₁ - z₂) = unpackB z₁ - unpackB z₂ := by apply WithLp.ofLp_injective 2; ext i; simp
@[simp, grind =] theorem unpackB_smul {m n : ℕ} (c : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) : unpackB (c • z) = c • unpackB z := by
  apply WithLp.ofLp_injective 2; ext i; simp
/-- The TLS solution map $g : \mathbb{R}^{(n+1)m} \to \mathbb{R}^n$. -/
noncomputable def tlsMap {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    EuclideanSpace ℝ (Fin n) := tlsSolution (unpackA z) (unpackB z)
theorem tlsMap_def {m n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    tlsMap z = tlsSolution (unpackA z) (unpackB z) := rfl
@[simp, grind =] theorem tlsMap_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : tlsMap (tlsDataVec A b) = tlsSolution A b := by
  simp [tlsMap_def]
/-- The $n \times (n+1)m$ Kronecker Jacobian matrix
$K = (A^T A - \sigma_{n+1}^2 I_n)^{-1}(2 A^T \frac{r r^T}{\|r\|^2} G(x) - A^T G(x)
- [I_n \otimes r^T \,\, O])$. -/
noncomputable def tlsJacobianMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin (n + 1) × Fin m) ℝ :=
  let x := tlsSolution A b; let r := tlsResidual A b; let σ := sigma A b (Fin.last n)
  (Aᵀ * A - (σ ^ 2) • 1)⁻¹ * ((2 : ℝ) •
    (Aᵀ * ((‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp) * gMat x) -
    Aᵀ * gMat x - idKroneckerRowPad r)
theorem tlsJacobianMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    tlsJacobianMat A b = let x := tlsSolution A b; let r := tlsResidual A b
      let σ := sigma A b (Fin.last n)
      (Aᵀ * A - (σ ^ 2) • 1)⁻¹ * ((2 : ℝ) •
        (Aᵀ * ((‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp) * gMat x) -
        Aᵀ * gMat x - idKroneckerRowPad r) := rfl
/-- Action of `tlsJacobianMat A b` on a perturbation data vector `(augMat ΔA Δb).vec`. -/
theorem tlsJacobianMat_mulVec_augMat_vec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Δb : EuclideanSpace ℝ (Fin m)) :
    tlsJacobianMat A b *ᵥ (augMat ΔA Δb).vec =
      (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ *ᵥ
        ((2 * (‖tlsResidual A b‖ ^ 2)⁻¹ *
            ((tlsResidual A b).ofLp ⬝ᵥ (ΔA *ᵥ (tlsSolution A b).ofLp - Δb.ofLp))) •
            (Aᵀ *ᵥ (tlsResidual A b).ofLp) -
          Aᵀ *ᵥ (ΔA *ᵥ (tlsSolution A b).ofLp - Δb.ofLp) - ΔAᵀ *ᵥ (tlsResidual A b).ofLp) := by
  let x := tlsSolution A b; let r := tlsResidual A b
  have hvv : ((‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp) *ᵥ (ΔA *ᵥ x.ofLp - Δb.ofLp) =
      ((‖r‖ ^ 2)⁻¹ * (r.ofLp ⬝ᵥ (ΔA *ᵥ x.ofLp - Δb.ofLp))) • r.ofLp := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [tlsJacobianMat_def, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    show ((2 : ℝ) • (Aᵀ * ((‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp) * gMat x)) *ᵥ
        (augMat ΔA Δb).vec =
        (2 * (‖r‖ ^ 2)⁻¹ * (r.ofLp ⬝ᵥ (ΔA *ᵥ x.ofLp - Δb.ofLp))) • (Aᵀ *ᵥ r.ofLp) from by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        gMat_mulVec_augMat_vec, hvv, Matrix.mulVec_smul, smul_smul]; congr 1; ring,
    ← Matrix.mulVec_mulVec, gMat_mulVec_augMat_vec, idKroneckerRowPad_mulVec_augMat_vec]
end TLSDataAndJacobian

/-! ### 3. Implicit-Function Differentiability and Second-Order Perturbation Expansion -/
section Differentiability
private noncomputable def evalACLM (m n : ℕ) : EuclideanSpace ℝ (Fin (n + 1) × Fin m) →L[ℝ]
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap (unpackA z).toEuclideanLin
      map_add' := fun _ _ ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
private noncomputable def evalATCLM (m n : ℕ) : EuclideanSpace ℝ (Fin (n + 1) × Fin m) →L[ℝ]
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ LinearMap.toContinuousLinearMap (unpackA z)ᵀ.toEuclideanLin
      map_add' := fun _ _ ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext v i; simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
private noncomputable def unpackBCLM (m n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1) × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := unpackB, map_add' := unpackB_add, map_smul' := unpackB_smul }
private lemma evalACLM_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : evalACLM m n (tlsDataVec A b) =
    LinearMap.toContinuousLinearMap A.toEuclideanLin := by ext x i; simp [evalACLM]
private lemma evalATCLM_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : evalATCLM m n (tlsDataVec A b) =
    LinearMap.toContinuousLinearMap Aᵀ.toEuclideanLin := by ext y i; simp [evalATCLM]
private lemma unpackBCLM_tlsDataVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : unpackBCLM m n (tlsDataVec A b) = b := by simp [unpackBCLM]
private lemma evalACLM_sub_unpackBCLM {m n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (dz : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    evalACLM m n dz x - unpackBCLM m n dz = (gMat x).toEuclideanLin dz := by
  apply WithLp.ofLp_injective 2; conv_rhs => rw [← tlsDataVec_unpack dz]
  exact (gMat_mulVec_augMat_vec x (unpackA dz) (unpackB dz)).symm
private lemma evalATCLM_eq_idKroneckerRowPad {m n : ℕ} (r : EuclideanSpace ℝ (Fin m))
    (dz : EuclideanSpace ℝ (Fin (n + 1) × Fin m)) :
    evalATCLM m n dz r = (idKroneckerRowPad r).toEuclideanLin dz := by
  apply WithLp.ofLp_injective 2; conv_rhs => rw [← tlsDataVec_unpack dz]
  exact (idKroneckerRowPad_mulVec_augMat_vec r (unpackA dz) (unpackB dz)).symm
private lemma continuous_sigma {m n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦
      sigma (unpackA z) (unpackB z) k) := by
  have haug : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦
      augMat (unpackA z) (unpackB z)) := continuous_matrix fun i j ↦ by
    simp only [augMat_unpack]; exact (continuous_apply (j, i)).comp (PiLp.continuous_ofLp 2 _)
  refine (Real.continuous_sqrt.comp ((continuous_apply (Fin.cast (Fintype.card_fin (n + 1)).symm
    k)).comp (Matrix.continuous_eigenvalues₀.comp (Continuous.subtype_mk
      (haug.matrix_transpose.matrix_mul haug) fun _ ↦ isHermitian_gram _)))).congr fun z ↦ ?_
  change Real.sqrt ((isHermitian_gram (augMat (unpackA z) (unpackB z))).eigenvalues₀
    (Fin.cast (Fintype.card_fin (n + 1)).symm k)) = sigma (unpackA z) (unpackB z) k
  rw [← sq_sigma_eq_eigenvalues₀, Real.sqrt_sq (sigma_nonneg _ _ _)]
private lemma continuous_hatSigma {m n : ℕ} (k : Fin n) :
    Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦ hatSigma (unpackA z) k) := by
  have hA : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦ unpackA z) :=
    continuous_matrix fun i j ↦ by
      simp only [unpackA_apply]
      exact (continuous_apply (j.castSucc, i)).comp (PiLp.continuous_ofLp 2 _)
  refine (Real.continuous_sqrt.comp ((continuous_apply (Fin.cast (Fintype.card_fin n).symm
    k)).comp (Matrix.continuous_eigenvalues₀.comp (Continuous.subtype_mk
      (hA.matrix_transpose.matrix_mul hA) fun _ ↦ isHermitian_gram _)))).congr fun z ↦ ?_
  change Real.sqrt ((isHermitian_gram (unpackA z)).eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm k)) = hatSigma (unpackA z) k
  rw [← sq_hatSigma_eq_eigenvalues₀, Real.sqrt_sq (hatSigma_nonneg _ _)]
private lemma continuousAt_tlsMap_of_cond {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ContinuousAt (tlsMap (m := m) (n := n)) (tlsDataVec A b) := by
  let z₀ := tlsDataVec A b
  let P : EuclideanSpace ℝ (Fin (n + 1) × Fin m) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    (unpackA z)ᵀ * unpackA z - (sigma (unpackA z) (unpackB z) (Fin.last n) ^ 2) • 1
  have hA_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦ unpackA z) :=
    continuous_matrix fun i j ↦ by
      simp only [unpackA_apply]
      exact (continuous_apply (j.castSucc, i)).comp (PiLp.continuous_ofLp 2 _)
  have hB_cont : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦ unpackB z) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp <| continuous_pi fun i ↦
      (continuous_apply (Fin.last n, i)).comp (PiLp.continuous_ofLp 2 _)
  have hP_cont : Continuous P := (hA_cont.matrix_transpose.matrix_mul hA_cont).sub
    (((continuous_sigma (Fin.last n)).pow 2).smul continuous_const)
  have hP₀_unit : IsUnit (P z₀) := by simpa [P, z₀] using isUnit_gram_sub_sq_sigma_last hcond
  have hPinv_cont : ContinuousAt (fun z ↦ (P z)⁻¹) z₀ :=
    (continuousAt_matrix_inv (P z₀) ((continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp
      hP₀_unit).ne_zero).congr (Filter.Eventually.of_forall fun r ↦
        (Ring.inverse_eq_inv r).symm))).comp hP_cont.continuousAt
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.comp
    ((continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp
      (hPinv_cont.prodMk (hA_cont.matrix_transpose.matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp hB_cont)).continuousAt))
private lemma eventually_tls_cond {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ∀ᶠ z in nhds (tlsDataVec A b), 0 < sigma (unpackA z) (unpackB z) (Fin.last n) ∧
      sigma (unpackA z) (unpackB z) (Fin.last n) <
        hatSigma (unpackA z) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
  ((continuous_sigma (Fin.last n)).continuousAt.eventually
    (isOpen_Ioi.mem_nhds (by simpa using hpos))).and
    ((((continuous_hatSigma ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).sub
      (continuous_sigma (Fin.last n))).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa using sub_pos.mpr hcond))).mono fun _ hz ↦ sub_pos.mp hz)
private noncomputable def tlsImplicitFun {m n : ℕ}
    (p : EuclideanSpace ℝ (Fin (n + 1) × Fin m) × (EuclideanSpace ℝ (Fin n) × ℝ)) :
    EuclideanSpace ℝ (Fin n) × ℝ :=
  (evalATCLM m n p.1 (evalACLM m n p.1 p.2.1 - unpackBCLM m n p.1) - p.2.2 • p.2.1,
    ‖evalACLM m n p.1 p.2.1 - unpackBCLM m n p.1‖ ^ 2 - p.2.2 * (1 + ‖p.2.1‖ ^ 2))
private lemma contDiff_tlsImplicitFun {m n : ℕ} :
    ContDiff ℝ ⊤ (tlsImplicitFun (m := m) (n := n)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1) × Fin m) × (EuclideanSpace ℝ (Fin n) × ℝ)
  have hz : ContDiff ℝ ⊤ (Prod.fst : E → _) := contDiff_fst
  have hx : ContDiff ℝ ⊤ (fun p : E ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hμ : ContDiff ℝ ⊤ (fun p : E ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hr :=
    ((evalACLM m n).contDiff.comp hz |>.clm_apply hx).sub ((unpackBCLM m n).contDiff.comp hz)
  exact ((((evalATCLM m n).contDiff.comp hz).clm_apply hr).sub (hμ.smul hx)).prodMk
    ((hr.norm_sq ℝ).sub (hμ.mul ((contDiff_const (c := (1 : ℝ))).add (hx.norm_sq ℝ))))
private lemma tlsImplicitFun_eq_zero {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    tlsImplicitFun (tlsDataVec A b, (tlsSolution A b, sigma A b (Fin.last n) ^ 2)) = 0 := by
  refine Prod.ext ?_ ?_
  · simp only [tlsImplicitFun, evalACLM_tlsDataVec, evalATCLM_tlsDataVec, unpackBCLM_tlsDataVec]
    change Aᵀ.toEuclideanLin (tlsResidual A b) - sigma A b (Fin.last n) ^ 2 • tlsSolution A b = 0
    rw [transpose_mulVec_tlsResidual hcond, sub_self]
  · simp only [tlsImplicitFun, evalACLM_tlsDataVec, unpackBCLM_tlsDataVec]
    change ‖tlsResidual A b‖ ^ 2 - sigma A b (Fin.last n) ^ 2 * (1 + ‖tlsSolution A b‖ ^ 2) = 0
    rw [sq_sigma_last_eq_norm_sq_div hmn hcond]
    have hden : 1 + ‖tlsSolution A b‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
private lemma tlsMap_implicit_local {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ContDiffAt ℝ ⊤ (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      HasStrictFDerivAt (tlsMap (m := m) (n := n))
        (LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin)
        (tlsDataVec A b) := by
  let E₁ := EuclideanSpace ℝ (Fin (n + 1) × Fin m); let E₂ := EuclideanSpace ℝ (Fin n) × ℝ
  let z₀ : E₁ := tlsDataVec A b; let x₀ := tlsSolution A b
  let μ₀ := sigma A b (Fin.last n) ^ 2; let r₀ := tlsResidual A b
  let p₀ : E₁ × E₂ := (z₀, (x₀, μ₀)); let P := Aᵀ * A - μ₀ • 1
  have hP_det : P.det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det P).mp (posDef_gram_sub_sq_sigma_last hcond).isUnit |>.ne_zero
  have hr₀_eq : evalACLM m n z₀ x₀ - unpackBCLM m n z₀ = r₀ := by
    rw [show z₀ = tlsDataVec A b from rfl, evalACLM_tlsDataVec, unpackBCLM_tlsDataVec]; rfl
  have hnorm_r₀ : ‖r₀‖ ^ 2 = μ₀ * (1 + ‖x₀‖ ^ 2) := by
    have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond
    have hden : 1 + ‖x₀‖ ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden] at hsq; simpa only [μ₀, r₀, x₀] using hsq.symm
  let dzCLM : E₁ × E₂ →L[ℝ] E₁ := ContinuousLinearMap.fst ℝ E₁ E₂
  let dxCLM : E₁ × E₂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  let dμCLM : E₁ × E₂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂)
  have hres_der := (((evalACLM m n).hasFDerivAt.comp p₀ dzCLM.hasFDerivAt).clm_apply
    dxCLM.hasFDerivAt).sub ((unpackBCLM m n).hasFDerivAt.comp p₀ dzCLM.hasFDerivAt)
  have h1_der := (((evalATCLM m n).hasFDerivAt.comp p₀ dzCLM.hasFDerivAt).clm_apply hres_der).sub
    (dμCLM.hasFDerivAt.smul dxCLM.hasFDerivAt)
  have h2_der := ((hasStrictFDerivAt_norm_sq _).hasFDerivAt.comp p₀ hres_der).sub
    (dμCLM.hasFDerivAt.mul (HasFDerivAt.const_add 1
      ((hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.comp p₀ dxCLM.hasFDerivAt)))
  let P_equiv := P.toEuclideanCLE hP_det; let c : ℝ := -(1 + ‖x₀‖ ^ 2)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  let D₂_equiv : E₂ ≃L[ℝ] E₂ :=
    { toFun := fun v ↦ (P_equiv v.1 - v.2 • x₀, c * v.2)
      invFun := fun w ↦ (P_equiv.symm (w.1 + (c⁻¹ * w.2) • x₀), c⁻¹ * w.2)
      left_inv := fun ⟨dx, dμ⟩ ↦ by ext i <;> simp [hc_ne]
      right_inv := fun ⟨u, v⟩ ↦ by ext i <;> simp [hc_ne]
      map_add' := fun ⟨x₁, μ₁⟩ ⟨x₂, μ₂⟩ ↦ Prod.ext (by
        change P_equiv (x₁ + x₂) - (μ₁ + μ₂) • x₀ = (P_equiv x₁ - μ₁ • x₀) + (P_equiv x₂ - μ₂ • x₀)
        rw [map_add, add_smul]; abel) (by change c * (μ₁ + μ₂) = c * μ₁ + c * μ₂; ring)
      map_smul' := fun t ⟨x₁, μ₁⟩ ↦ Prod.ext (by
        change P_equiv (t • x₁) - (t * μ₁) • x₀ = t • (P_equiv x₁ - μ₁ • x₀)
        rw [map_smul, smul_sub, smul_smul]) (by change c * (t * μ₁) = t * (c * μ₁); ring)
      continuous_toFun := ((P_equiv.continuous.comp continuous_fst).sub
        (continuous_snd.smul continuous_const)).prodMk (continuous_const.mul continuous_snd)
      continuous_invFun := (P_equiv.symm.continuous.comp (continuous_fst.add
        ((continuous_const.mul continuous_snd).smul continuous_const))).prodMk
        (continuous_const.mul continuous_snd) }
  let D₁ : E₁ →L[ℝ] E₂ :=
    (LinearMap.toContinuousLinearMap (idKroneckerRowPad r₀ + Aᵀ * gMat x₀).toEuclideanLin).prod
      ((2 : ℝ) • ((innerSL ℝ r₀).comp (LinearMap.toContinuousLinearMap (gMat x₀).toEuclideanLin)))
  have hD_clean : HasFDerivAt tlsImplicitFun
      (D₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
        (D₂_equiv : E₂ →L[ℝ] E₂).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p₀ := by
    refine (h1_der.prodMk h2_der).congr_fderiv (ContinuousLinearMap.ext fun ⟨dz, dx, dμ⟩ ↦ ?_)
    have hsub1 : (evalACLM m n z₀) dx + evalACLM m n dz x₀ - unpackBCLM m n dz =
        A.toEuclideanLin dx + (gMat x₀).toEuclideanLin dz := by
      rw [show z₀ = tlsDataVec A b from rfl, evalACLM_tlsDataVec, ← evalACLM_sub_unpackBCLM x₀ dz]
      simp; abel
    dsimp only [dzCLM, dxCLM, dμCLM, p₀]
    simp only [add_apply, sub_apply, smul_apply, Pi.sub_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show D₁ dz = ((idKroneckerRowPad r₀ + Aᵀ * gMat x₀).toEuclideanLin dz,
        2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ) from rfl,
      show D₂_equiv (dx, dμ) = (P.toEuclideanLin dx - dμ • x₀, c * dμ) from by
        simp [D₂_equiv, P_equiv, Matrix.toEuclideanCLE_apply]]
    refine Prod.ext (WithLp.ofLp_injective 2 (funext fun i ↦ ?_)) ?_
    · rw [show (((evalATCLM m n) z₀) (((evalACLM m n) z₀) dx + ((evalACLM m n) dz) x₀ -
          (unpackBCLM m n) dz) + ((evalATCLM m n) dz) (((evalACLM m n) z₀) x₀ -
          (unpackBCLM m n) z₀) - (μ₀ • dx + dμ • x₀)).ofLp i =
          (Aᵀ *ᵥ (A *ᵥ dx.ofLp + gMat x₀ *ᵥ dz.ofLp)) i +
            (idKroneckerRowPad r₀ *ᵥ dz.ofLp) i - (μ₀ * dx.ofLp i + dμ * x₀.ofLp i) from by
          rw [hsub1, hr₀_eq, show z₀ = tlsDataVec A b from rfl, evalATCLM_tlsDataVec,
            evalATCLM_eq_idKroneckerRowPad]; rfl]
      change _ = ((idKroneckerRowPad r₀ + Aᵀ * gMat x₀) *ᵥ dz.ofLp) i +
          ((P *ᵥ dx.ofLp) i - dμ * x₀.ofLp i)
      dsimp only [P]; simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    · have horth : 2 * ⟪r₀, A.toEuclideanLin dx⟫_ℝ - μ₀ * (2 * ⟪x₀, dx⟫_ℝ) = 0 := by
        rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, transpose_mulVec_tlsResidual hcond,
          inner_smul_left]; simp [μ₀]; ring
      change _ = 2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ + c * dμ
      rw [congrArg₂ (⟪·, ·⟫_ℝ) hr₀_eq hsub1, inner_add_right]; dsimp only [c]; linarith [horth]
  have hD₂_eq : fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂ =
      (D₂_equiv : E₂ →L[ℝ] E₂) := by
    rw [hD_clean.fderiv]; exact ContinuousLinearMap.ext fun ⟨dx, dμ⟩ ↦ by simp
  have hInv : (fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible := by
    rw [hD₂_eq]; exact ContinuousLinearMap.isInvertible_equiv
  have hcdf : ContDiffAt ℝ ⊤ (tlsImplicitFun (m := m) (n := n)) p₀ :=
    contDiff_tlsImplicitFun.contDiffAt
  let φ := hcdf.implicitFunction (by simp) hInv
  have hφ₁_der : HasStrictFDerivAt (fun z ↦ (φ z).1)
      (LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin) z₀ := by
    refine ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasStrictFDerivAt.comp
      z₀ (hcdf.hasStrictFDerivAt_implicitFunction (by simp) hInv)).congr_fderiv ?_
    rw [show (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (-(fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
          (fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) =
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
          (-((D₂_equiv.symm : E₂ →L[ℝ] E₂).comp D₁)) from by
      rw [show (fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse =
          (D₂_equiv.symm : E₂ →L[ℝ] E₂) from by rw [hD₂_eq, ContinuousLinearMap.inverse_equiv],
        show fderiv ℝ tlsImplicitFun p₀ ∘L ContinuousLinearMap.inl ℝ E₁ E₂ = D₁ from by
          rw [hD_clean.fderiv]; exact ContinuousLinearMap.ext fun _ ↦ by simp]]
    ext dz j
    have h_lhs : ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
        (-((D₂_equiv.symm : E₂ →L[ℝ] E₂).comp D₁)) dz).ofLp j =
        (P⁻¹.toEuclideanLin (-((idKroneckerRowPad r₀ + Aᵀ * gMat x₀).toEuclideanLin dz +
          (c⁻¹ * (2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ)) • x₀))).ofLp j := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', neg_apply]
      change (-((D₂_equiv.symm (D₁ dz)).1)).ofLp j = _
      change (-(P_equiv.symm ((idKroneckerRowPad r₀ + Aᵀ * gMat x₀).toEuclideanLin dz +
        (c⁻¹ * (2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ)) • x₀))).ofLp j = _
      dsimp only [P_equiv]; rw [Matrix.toEuclideanCLE_symm_apply, ← map_neg]
    have hvec : ((2 : ℝ) • (Aᵀ * ((‖r₀‖ ^ 2)⁻¹ • Matrix.vecMulVec r₀.ofLp r₀.ofLp) *
        gMat x₀)).toEuclideanLin dz =
        (2 * (‖r₀‖ ^ 2)⁻¹ * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ) • (Aᵀ.toEuclideanLin r₀) := by
      apply WithLp.ofLp_injective 2; ext k
      have hvv : ((‖r₀‖ ^ 2)⁻¹ • Matrix.vecMulVec r₀.ofLp r₀.ofLp) *ᵥ (gMat x₀ *ᵥ dz.ofLp) =
          ((‖r₀‖ ^ 2)⁻¹ * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ) • r₀.ofLp := by
        ext a
        have hdot : r₀.ofLp ⬝ᵥ (gMat x₀ *ᵥ dz.ofLp) = ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ := by
          simp only [dotProduct, PiLp.inner_apply, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [← hdot]
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, hvv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul]; ring
    have h2term : (c⁻¹ * (2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ)) • x₀ =
        -((2 : ℝ) • (Aᵀ * ((‖r₀‖ ^ 2)⁻¹ • Matrix.vecMulVec r₀.ofLp r₀.ofLp) *
          gMat x₀)).toEuclideanLin dz := by
      rw [hvec, transpose_mulVec_tlsResidual hcond, smul_smul,
        show c⁻¹ = -(1 + ‖x₀‖ ^ 2)⁻¹ from by dsimp only [c]; rw [inv_neg], neg_mul, ← neg_smul]
      congr 1; have hden : 1 + ‖x₀‖ ^ 2 ≠ 0 := by positivity
      rw [hnorm_r₀]; dsimp only [μ₀]; field_simp [hden,
        (sq_pos_of_pos (norm_pos_iff.mpr (tlsResidual_ne_zero hmn hpos hcond))).ne',
        (sq_pos_of_pos hpos).ne']
    have hrhs_vec : -((idKroneckerRowPad r₀ + Aᵀ * gMat x₀).toEuclideanLin dz +
        (c⁻¹ * (2 * ⟪r₀, (gMat x₀).toEuclideanLin dz⟫_ℝ)) • x₀) =
        ((2 : ℝ) • (Aᵀ * ((‖r₀‖ ^ 2)⁻¹ • Matrix.vecMulVec r₀.ofLp r₀.ofLp) * gMat x₀) -
          Aᵀ * gMat x₀ - idKroneckerRowPad r₀).toEuclideanLin dz := by
      rw [h2term]; apply WithLp.ofLp_injective 2; ext k
      simp only [WithLp.ofLp_neg, WithLp.ofLp_add, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec]; ring
    change _ = ((tlsJacobianMat A b).toEuclideanLin dz).ofLp j
    rw [h_lhs, hrhs_vec, tlsJacobianMat_def, Matrix.mul_toEuclideanLin_apply]
  let ψ : E₁ → E₁ × E₂ := fun z ↦ (z, (tlsMap z, sigma (unpackA z) (unpackB z) (Fin.last n) ^ 2))
  have hev_iff := (continuousAt_id.prodMk ((continuousAt_tlsMap_of_cond hcond).prodMk
    ((continuous_sigma (Fin.last n)).pow 2).continuousAt) : ContinuousAt ψ z₀).eventually (by
    change ∀ᶠ v in nhds (ψ z₀), tlsImplicitFun v = tlsImplicitFun p₀ ↔ φ v.1 = v.2
    rw [show ψ z₀ = p₀ from by dsimp [ψ]; simp [z₀]; rfl]
    exact hcdf.eventually_apply_eq_iff_implicitFunction (by simp) hInv)
  have hev_zero : ∀ᶠ z in nhds z₀, tlsImplicitFun (ψ z) = tlsImplicitFun p₀ := by
    refine (eventually_tls_cond hpos hcond).mono fun z ⟨_, hcz⟩ ↦ ?_
    have hz_eq := tlsImplicitFun_eq_zero hmn hcz; have hp₀_eq := tlsImplicitFun_eq_zero hmn hcond
    simpa only [ψ, tlsMap_def, tlsDataVec_unpack, z₀, x₀, μ₀, p₀, hp₀_eq] using hz_eq
  have hev_eq : ∀ᶠ z in nhds z₀, tlsMap z = (φ z).1 :=
    (hev_iff.and hev_zero).mono fun z ⟨hiff, h0⟩ ↦ (congrArg Prod.fst (hiff.mp h0)).symm
  exact ⟨(contDiffAt_fst.comp z₀ (hcdf.contDiffAt_implicitFunction (by simp)
      hInv)).congr_of_eventuallyEq hev_eq,
    hφ₁_der.congr_of_eventuallyEq (hev_eq.mono fun _ h ↦ h.symm)⟩
/-- Smoothness of `tlsMap` at `tlsDataVec A b` when $0 < \sigma_{n+1} < \hat{\sigma}_n$. -/
theorem contDiffAt_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ContDiffAt ℝ ⊤ (tlsMap (m := m) (n := n)) (tlsDataVec A b) :=
  (tlsMap_implicit_local hmn hpos hcond).1
/-- Strict Fréchet differentiability of `tlsMap` with derivative `tlsJacobianMat A b`. -/
theorem hasStrictFDerivAt_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    HasStrictFDerivAt (tlsMap (m := m) (n := n))
      (LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin) (tlsDataVec A b) :=
  (tlsMap_implicit_local hmn hpos hcond).2
/-- Fréchet differentiability of `tlsMap` with derivative `tlsJacobianMat A b`. -/
theorem hasFDerivAt_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    HasFDerivAt (tlsMap (m := m) (n := n))
      (LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin) (tlsDataVec A b) :=
  (hasStrictFDerivAt_tlsMap hmn hpos hcond).hasFDerivAt
/-- Closed-form identification of `fderiv ℝ tlsMap (tlsDataVec A b)` with `tlsJacobianMat A b`. -/
theorem fderiv_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    fderiv ℝ (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin :=
  (hasFDerivAt_tlsMap hmn hpos hcond).fderiv
/-- **First-order perturbation expansion of the TLS solution**: for sufficiently small
`(ΔA, Δb)`, $0 < \tilde{\sigma}_{n+1} < \hat{\tilde{\sigma}}_n$, there exists a unique TLS
solution $\tilde{x}$, and $\|\tilde{x} - (x + K [\mathrm{vec}(\Delta A)^T, \Delta b^T]^T)\|_2 \le
C \|[\Delta A \,\, \Delta b]\|_F^2$. -/
theorem tls_perturbation_expansion {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ∃ C > 0, ∃ δ > 0, ∀ (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δb : EuclideanSpace ℝ (Fin m)),
      Matrix.frobNorm (augMat ΔA Δb) < δ →
        0 < sigma (A + ΔA) (b + Δb) (Fin.last n) ∧
        sigma (A + ΔA) (b + Δb) (Fin.last n) <
          hatSigma (A + ΔA) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧
        (∃! x_tilde, IsTLSSolution (A + ΔA) (b + Δb) x_tilde) ∧
        IsTLSSolution (A + ΔA) (b + Δb) (tlsSolution (A + ΔA) (b + Δb)) ∧
        ‖tlsSolution (A + ΔA) (b + Δb) -
          (tlsSolution A b + WithLp.toLp 2 (tlsJacobianMat A b *ᵥ (augMat ΔA Δb).vec))‖ ≤
            C * Matrix.frobNorm (augMat ΔA Δb) ^ 2 := by
  let z₀ := tlsDataVec A b; have hcd3 : ContDiffAt ℝ 3 (tlsMap (m := m) (n := n)) z₀ :=
    (contDiffAt_tlsMap hmn hpos hcond).of_le le_top
  have hder₀ := hasFDerivAt_tlsMap hmn hpos hcond
  obtain ⟨u, hu_mem, hcd_on⟩ := hcd3.contDiffOn (m := 3) (by norm_num) (by simp)
  have hcd_fd := hcd3.fderiv_right (m := 2) (by norm_num)
  obtain ⟨v, hv_mem, hcd_fd_on⟩ := hcd_fd.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (((hcd_on.differentiableOn (by norm_num)).eventually_differentiableAt hu_mem).and
      (((hcd_fd_on.differentiableOn (by norm_num)).eventually_differentiableAt hv_mem).and
        ((((hcd_fd.fderiv_right (m := 1) (by norm_num)).continuousAt.norm.eventually
          (isOpen_Iio.mem_nhds (lt_add_one _))).mono fun _ hz ↦ hz.le).and
          (eventually_tls_cond hpos hcond))))
  let L : ℝ := ‖fderiv ℝ (fderiv ℝ (tlsMap (m := m) (n := n))) z₀‖ + 1
  refine ⟨L, by positivity, δ, hδ_pos, fun ΔA Δb hΔ ↦ ?_⟩
  let z := tlsDataVec (A + ΔA) (b + Δb)
  have hzz₀ : z - z₀ = tlsDataVec ΔA Δb := by simp only [z, z₀, tlsDataVec_add, add_sub_cancel_left]
  have hz_ball : z ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, hzz₀, norm_tlsDataVec]; exact hΔ
  have hcond_z := (hball hz_ball).2.2.2
  have hlt_z : sigma (A + ΔA) (b + Δb) (Fin.last n) <
      hatSigma (A + ΔA) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
    simpa only [z, unpackA_tlsDataVec, unpackB_tlsDataVec] using hcond_z.2
  obtain ⟨-, huniq_z, hsol_z, -⟩ := golubVanLoan_tls_existsUnique hmn hlt_z
  have hsub_ball : Metric.closedBall z₀ ‖z - z₀‖ ⊆ Metric.ball z₀ δ := fun y hy ↦
    (Metric.mem_closedBall.mp hy).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball)
  have htaylor := (convex_closedBall z₀ ‖z - z₀‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy ↦ (hball (hsub_ball hy)).1) (fun y hy ↦ by
      have hlip := (convex_ball z₀ δ).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hball hw).2.1) (fun w hw ↦ (hball hw).2.2.1)
        (Metric.mem_ball_self hδ_pos) (hsub_ball hy)
      rw [hder₀.fderiv] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy) (by positivity)))
    (Metric.mem_closedBall_self (norm_nonneg _)) (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
  have hlhs_eq : tlsMap z - tlsMap z₀ -
      (LinearMap.toContinuousLinearMap (tlsJacobianMat A b).toEuclideanLin) (z - z₀) =
      tlsSolution (A + ΔA) (b + Δb) -
        (tlsSolution A b + WithLp.toLp 2 (tlsJacobianMat A b *ᵥ (augMat ΔA Δb).vec)) := by
    rw [tlsMap_tlsDataVec, tlsMap_tlsDataVec, hzz₀]
    change tlsSolution (A + ΔA) (b + Δb) - tlsSolution A b -
        WithLp.toLp 2 (tlsJacobianMat A b *ᵥ (augMat ΔA Δb).vec) = _; abel
  refine ⟨by simpa only [z, unpackA_tlsDataVec, unpackB_tlsDataVec] using hcond_z.1, hlt_z,
    huniq_z, hsol_z, ?_⟩
  rw [← hlhs_eq, ← norm_tlsDataVec ΔA Δb, ← hzz₀]; simpa [sq, mul_assoc] using htaylor
/-- Asymptotic big-O form of the first-order TLS perturbation expansion. -/
theorem tlsMap_isBigO_sq {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (fun z : EuclideanSpace ℝ (Fin (n + 1) × Fin m) ↦
        tlsMap z - (tlsSolution A b + (tlsJacobianMat A b).toEuclideanLin (z - tlsDataVec A b)))
      =O[nhds (tlsDataVec A b)] fun z ↦ ‖z - tlsDataVec A b‖ ^ 2 := by
  obtain ⟨C, _, δ, hδ, hexp⟩ := tls_perturbation_expansion hmn hpos hcond
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (tlsDataVec A b) hδ] with z hz
  have h5 := (hexp (unpackA (z - tlsDataVec A b)) (unpackB (z - tlsDataVec A b)) (by
    rw [← norm_tlsDataVec, tlsDataVec_unpack]
    simpa [Metric.mem_ball, dist_eq_norm] using hz)).2.2.2.2
  have hvec_eq : WithLp.toLp 2 (tlsJacobianMat A b *ᵥ
      (augMat (unpackA (z - tlsDataVec A b)) (unpackB (z - tlsDataVec A b))).vec) =
      (tlsJacobianMat A b).toEuclideanLin (z - tlsDataVec A b) := by
    apply WithLp.ofLp_injective 2; ext i
    change (tlsJacobianMat A b *ᵥ
        (augMat (unpackA (z - tlsDataVec A b)) (unpackB (z - tlsDataVec A b))).vec) i =
      (tlsJacobianMat A b *ᵥ (z - tlsDataVec A b).ofLp) i
    congr 2; ext ⟨j, k⟩; cases j using Fin.lastCases <;> simp [Matrix.vec, tlsDataVec_def]
  rw [show A + unpackA (z - tlsDataVec A b) = unpackA z from by
        rw [unpackA_sub, unpackA_tlsDataVec, add_sub_cancel],
      show b + unpackB (z - tlsDataVec A b) = unpackB z from by
        rw [unpackB_sub, unpackB_tlsDataVec, add_sub_cancel],
      hvec_eq, ← norm_tlsDataVec, tlsDataVec_unpack] at h5
  simpa only [tlsMap_def, Real.norm_of_nonneg (sq_nonneg _)] using h5
end Differentiability

/-! ### 4. Kronecker Condition Number Formula -/
section KroneckerConditionFormula
/-- **Kronecker absolute condition formula**: $\kappa_g(A, b) = \|K\|_2$. -/
theorem riceAbsCond_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Matrix.spectralNorm (tlsJacobianMat A b) := by
  rw [riceAbsCond_eq_of_hasFDerivAt (hasFDerivAt_tlsMap hmn hpos hcond), spectralNorm_def]
/-- **Kronecker relative condition formula**:
$\kappa^r_g(A, b) = \frac{\|K\|_2 \|[A \,\, b]\|_F}{\|x_{\mathrm{TLS}}\|_2}$. -/
theorem riceRelCond_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0) :
    riceRelCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Matrix.spectralNorm (tlsJacobianMat A b) * Matrix.frobNorm (augMat A b) /
        ‖tlsSolution A b‖ := by
  rw [riceRelCond_eq_of_hasFDerivAt (hasFDerivAt_tlsMap hmn hpos hcond), tlsMap_tlsDataVec,
    div_left_inj₀ (norm_ne_zero_iff.mpr hx), ← spectralNorm_def, norm_tlsDataVec]
/-- Combined Kronecker absolute and relative TLS condition formulas. -/
theorem knonecker_cond_formula {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Matrix.spectralNorm (tlsJacobianMat A b) ∧
      riceRelCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
        Matrix.spectralNorm (tlsJacobianMat A b) * Matrix.frobNorm (augMat A b) /
          ‖tlsSolution A b‖ :=
  ⟨riceAbsCond_tlsMap hmn hpos hcond, riceRelCond_tlsMap hmn hpos hcond hx⟩
end KroneckerConditionFormula

/-! ### 5. Positive Definiteness of `C` and Cholesky Condition Formula -/
section CholeskyFormula
/-- Symmetric matrix
$C = A^T A + \sigma_{n+1}^2 I_n - \frac{2\sigma_{n+1}^2}{\|x\|^2 + 1} x x^T$. -/
noncomputable def choleskyCondMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * A + (sigma A b (Fin.last n) ^ 2) • 1 -
    ((2 * sigma A b (Fin.last n) ^ 2) / (‖tlsSolution A b‖ ^ 2 + 1)) •
      Matrix.vecMulVec (tlsSolution A b).ofLp (tlsSolution A b).ofLp
theorem choleskyCondMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    choleskyCondMat A b = Aᵀ * A + (sigma A b (Fin.last n) ^ 2) • 1 -
      ((2 * sigma A b (Fin.last n) ^ 2) / (‖tlsSolution A b‖ ^ 2 + 1)) •
        Matrix.vecMulVec (tlsSolution A b).ofLp (tlsSolution A b).ofLp := rfl
theorem choleskyCondMat_eq_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    choleskyCondMat A b = (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1) +
      (2 * sigma A b (Fin.last n) ^ 2) • (1 - (1 + ‖tlsSolution A b‖ ^ 2)⁻¹ •
        Matrix.vecMulVec (tlsSolution A b).ofLp (tlsSolution A b).ofLp) := by
  ext i j; simp only [choleskyCondMat_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [add_comm 1 (‖tlsSolution A b‖ ^ 2), div_eq_mul_inv]; ring
/-- For every $x \in \mathbb{R}^n$, $I_n - \frac{x x^T}{1 + \|x\|^2}$ is positive definite. -/
theorem posDef_one_sub_inv_mul_vecMulVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp [Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]) fun y hy ↦ ?_
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hyE_pos : 0 < ‖yE‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hy (congrArg WithLp.ofLp h0))
  have hy_dot : y ⬝ᵥ y = ‖yE‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs, yE]
  have hxy_dot : y ⬝ᵥ (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ y) = ⟪x, yE⟫_ℝ ^ 2 := by
    rw [show y ⬝ᵥ (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ y) =
          (∑ i : Fin n, x.ofLp i * y i) * (∑ j : Fin n, x.ofLp j * y j) from by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      ← sq, show (∑ i : Fin n, x.ofLp i * y i) = ⟪x, yE⟫_ℝ from by
        simp [PiLp.inner_apply, yE, mul_comm]]
  have hcs : ⟪x, yE⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖yE‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x yE) 2
  have hden_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hy_dot, hxy_dot]
  have hle := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hden_pos.le)
  have heq : ‖yE‖ ^ 2 - (1 + ‖x‖ ^ 2)⁻¹ * (‖x‖ ^ 2 * ‖yE‖ ^ 2) =
      (1 + ‖x‖ ^ 2)⁻¹ * ‖yE‖ ^ 2 := by field_simp [hden_pos.ne']; ring
  linarith [mul_pos (inv_pos.mpr hden_pos) hyE_pos]
/-- **Positive definiteness of `choleskyCondMat`** under $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem posDef_choleskyCondMat {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (choleskyCondMat A b).PosDef := by
  have hP := posDef_gram_sub_sq_sigma_last hcond
  have hQ := posDef_one_sub_inv_mul_vecMulVec (tlsSolution A b)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [choleskyCondMat_eq_add]
    exact hP.isHermitian.add (by ext i j; simp [Matrix.one_apply, Matrix.vecMulVec_apply,
      eq_comm, mul_comm])) fun y hy ↦ ?_
  rw [choleskyCondMat_eq_add]; simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hp1 : 0 < y ⬝ᵥ ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1) *ᵥ y) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_pos hy
  have hp2 : 0 ≤ (2 * sigma A b (Fin.last n) ^ 2) * (y ⬝ᵥ ((1 - (1 + ‖tlsSolution A b‖ ^ 2)⁻¹ •
      Matrix.vecMulVec (tlsSolution A b).ofLp (tlsSolution A b).ofLp) *ᵥ y)) :=
    mul_nonneg (by positivity)
      (by simpa only [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg y)
  linarith
private lemma reflection_prop {m : ℕ} {r : EuclideanSpace ℝ (Fin m)} (hr : r ≠ 0) :
    let U := (‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp; let H := (2 : ℝ) • U - 1
    Hᵀ = H ∧ H * H = 1 ∧ H *ᵥ r.ofLp = r.ofLp := by
  intro U H; have hr2 : ‖r‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hr)).ne'
  have hrr : r.ofLp ⬝ᵥ r.ofLp = ‖r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Real.norm_eq_abs]
  have hUU : U * U = U := by
    ext i j; simp only [U, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show ∑ k : Fin m, (‖r‖ ^ 2)⁻¹ * (r.ofLp i * r.ofLp k) *
          ((‖r‖ ^ 2)⁻¹ * (r.ofLp k * r.ofLp j)) =
          (‖r‖ ^ 2)⁻¹ * ((‖r‖ ^ 2)⁻¹ * (r.ofLp ⬝ᵥ r.ofLp)) * (r.ofLp i * r.ofLp j) from by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm],
      hrr, inv_mul_cancel₀ hr2, mul_one]
  have hUr : U *ᵥ r.ofLp = r.ofLp := by
    ext i; simp only [U, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    rw [show ∑ j : Fin m, (‖r‖ ^ 2)⁻¹ * (r.ofLp i * r.ofLp j) * r.ofLp j =
          r.ofLp i * ((‖r‖ ^ 2)⁻¹ * (∑ j : Fin m, r.ofLp j * r.ofLp j)) from by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      show ∑ j : Fin m, r.ofLp j * r.ofLp j = r.ofLp ⬝ᵥ r.ofLp from rfl, hrr,
      inv_mul_cancel₀ hr2, mul_one]
  refine ⟨by ext i j; simp [H, U, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm],
    ?_, ?_⟩
  · have h4 : (2 : ℝ) • U * ((2 : ℝ) • U) = (4 : ℝ) • U := by
      rw [Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul]; norm_num
    rw [show H * H = (2 : ℝ) • U * ((2 : ℝ) • U) - (2 : ℝ) • U - (2 : ℝ) • U + 1 from by
        simp only [H, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel, h4]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [show H = (2 : ℝ) • U - 1 from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec, hUr,
      Matrix.one_mulVec]; ext i; simp; ring
/-- Outer product identity $K K^T = P^{-1} ((\|x\|^2 + 1) A^T A + \|r\|^2 I_n -
2\sigma_{n+1}^2 x x^T) P^{-1}$. -/
theorem tlsJacobianMat_mul_transpose_self_eq {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    let x := tlsSolution A b; let r := tlsResidual A b
    let σ := sigma A b (Fin.last n); let P := Aᵀ * A - (σ ^ 2) • 1
    tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ = P⁻¹ *
      ((‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖r‖ ^ 2 • 1 - (2 * σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp) *
      P⁻¹ := by
  intro x r σ P; let H := (2 : ℝ) • ((‖r‖ ^ 2)⁻¹ • Matrix.vecMulVec r.ofLp r.ofLp) - 1
  obtain ⟨hHT, hHH, hHr⟩ := reflection_prop (tlsResidual_ne_zero hmn hpos hcond)
  have hP_symm : P.IsSymm := (isHermitian_gram A).sub (by ext i j; simp [Matrix.one_apply, eq_comm])
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hP_symm.eq]
  have hK_eq : tlsJacobianMat A b = P⁻¹ * (Aᵀ * H * gMat x - idKroneckerRowPad r) := by
    rw [tlsJacobianMat_def]; refine congrArg (P⁻¹ * ·) ?_
    simp only [H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have hterm1 : (Aᵀ * H * gMat x) * (((gMat x)ᵀ * H * A) :
      Matrix (Fin (n + 1) × Fin m) (Fin n) ℝ) = (‖x‖ ^ 2 + 1) • (Aᵀ * A) := by
    rw [show (Aᵀ * H * gMat x) * (((gMat x)ᵀ * H * A) : Matrix (Fin (n + 1) × Fin m) (Fin n) ℝ) =
        (Aᵀ * H) * ((gMat x * (gMat x)ᵀ) * (H * A)) from by
        rw [Matrix.mul_assoc ((gMat x)ᵀ) H A,
          Matrix.mul_assoc (Aᵀ * H) (gMat x) ((gMat x)ᵀ * (H * A)),
          ← Matrix.mul_assoc (gMat x) (gMat x)ᵀ (H * A)],
      gMat_mul_transpose_self, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc Aᵀ H (H * A), ← Matrix.mul_assoc H H A, hHH, Matrix.one_mul]
  have hgrad : Aᵀ *ᵥ r.ofLp = (σ ^ 2) • x.ofLp := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
      congrArg WithLp.ofLp (transpose_mulVec_tlsResidual hcond)
  have hterm2 : (Aᵀ * H * gMat x) * (idKroneckerRowPad r)ᵀ =
      (σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp := by
    have hgt : gMat x * (idKroneckerRowPad r)ᵀ = Matrix.vecMulVec r.ofLp x.ofLp := by
      rw [← Matrix.transpose_transpose (gMat x), ← Matrix.transpose_mul,
        idKroneckerRowPad_mul_transpose_gMat]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have hHvec : H * Matrix.vecMulVec r.ofLp x.ofLp = Matrix.vecMulVec r.ofLp x.ofLp := by
      ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      rw [show ∑ k : Fin m, H i k * (r.ofLp k * x.ofLp j) =
            (∑ k : Fin m, H i k * r.ofLp k) * x.ofLp j from by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        show ∑ k, H i k * r.ofLp k = (H *ᵥ r.ofLp) i from rfl, congrFun hHr i]
    rw [Matrix.mul_assoc _ (gMat x) _, Matrix.mul_assoc Aᵀ H _, hgt, hHvec]
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ∑ k : Fin m, Aᵀ i k * (r.ofLp k * x.ofLp j) =
          (∑ k : Fin m, Aᵀ i k * r.ofLp k) * x.ofLp j from by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      show ∑ k, Aᵀ i k * r.ofLp k = (Aᵀ *ᵥ r.ofLp) i from rfl, congrFun hgrad i]
    simp [mul_assoc]
  have hterm3 : idKroneckerRowPad r * ((gMat x)ᵀ * H * A) =
      (σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp := by
    rw [← Matrix.transpose_transpose (idKroneckerRowPad r * ((gMat x)ᵀ * H * A)),
      show (idKroneckerRowPad r * ((gMat x)ᵀ * H * A))ᵀ =
          (Aᵀ * H * gMat x) * (idKroneckerRowPad r)ᵀ from by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]; rw [hHT],
      hterm2]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  let M₁ := Aᵀ * H * gMat x
  let M₂ : Matrix (Fin n) (Fin (n + 1) × Fin m) ℝ := idKroneckerRowPad r
  have hM₁T : M₁ᵀ = (gMat x)ᵀ * H * A := by
    simp only [M₁, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]; rw [hHT]
  have hinner : (M₁ - M₂) * (M₁ - M₂)ᵀ =
      (‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖r‖ ^ 2 • 1 - (2 * σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp := by
    rw [show (M₁ - M₂) * (M₁ - M₂)ᵀ = M₁ * M₁ᵀ - M₁ * M₂ᵀ - M₂ * M₁ᵀ + M₂ * M₂ᵀ from by
          rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel,
      hM₁T, hterm1, hterm2, hterm3, idKroneckerRowPad_mul_transpose_self]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hK_eq, Matrix.transpose_mul, hPinv_symm, Matrix.mul_assoc P⁻¹ _ _,
    ← Matrix.mul_assoc _ _ P⁻¹, hinner, ← Matrix.mul_assoc]
/-- Factorization $K K^T = (\|x\|^2 + 1) P^{-1} C P^{-1}$. -/
theorem tlsJacobianMat_mul_transpose_self_eq_choleskyCondMat {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    let x := tlsSolution A b; let σ := sigma A b (Fin.last n); let P := Aᵀ * A - (σ ^ 2) • 1
    tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ =
      (‖x‖ ^ 2 + 1) • (P⁻¹ * choleskyCondMat A b * P⁻¹) := by
  intro x σ P
  have hr2 : ‖tlsResidual A b‖ ^ 2 = (‖x‖ ^ 2 + 1) * σ ^ 2 := by
    have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond; have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hden] at hsq
    change σ ^ 2 * (1 + ‖x‖ ^ 2) = ‖tlsResidual A b‖ ^ 2 at hsq; linarith
  have hinner : (‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖tlsResidual A b‖ ^ 2 • 1 -
      (2 * σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp = (‖x‖ ^ 2 + 1) • choleskyCondMat A b := by
    have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
    ext i j; simp only [choleskyCondMat_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, hr2]; field_simp [hden]; ring
  rw [tlsJacobianMat_mul_transpose_self_eq hmn hpos hcond, hinner, Matrix.mul_smul, Matrix.smul_mul]
/-- **Cholesky closed formula**: for any $L$ with $C = L L^T$,
$\|K\|_2 = \sqrt{1 + \|x\|^2} \|(A^T A - \sigma_{n+1}^2 I_n)^{-1} L\|_2$. -/
theorem spectralNorm_tlsJacobianMat_eq_cholesky {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : choleskyCondMat A b = L * Lᵀ) :
    Matrix.spectralNorm (tlsJacobianMat A b) = Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
      Matrix.spectralNorm ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ * L) := by
  let x := tlsSolution A b; let σ := sigma A b (Fin.last n); let P := Aᵀ * A - (σ ^ 2) • 1
  have hP_symm : P.IsSymm := (isHermitian_gram A).sub (by ext i j; simp [Matrix.one_apply, eq_comm])
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hP_symm.eq]
  have hKKT : tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ =
      (‖x‖ ^ 2 + 1) • ((P⁻¹ * L) * (P⁻¹ * L)ᵀ) := by
    rw [tlsJacobianMat_mul_transpose_self_eq_choleskyCondMat hmn hpos hcond, hL]
    change (‖x‖ ^ 2 + 1) • (P⁻¹ * (L * Lᵀ) * P⁻¹) = (‖x‖ ^ 2 + 1) • ((P⁻¹ * L) * (P⁻¹ * L)ᵀ)
    simp only [Matrix.transpose_mul, hPinv_symm, Matrix.mul_assoc]
  have hpos_den : 0 ≤ ‖x‖ ^ 2 + 1 := by positivity
  exact (sq_eq_sq₀ (spectralNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg _))).mp (by
    rw [← spectralNorm_mul_transpose_self, hKKT, spectralNorm_smul, abs_of_nonneg hpos_den,
      spectralNorm_mul_transpose_self, mul_pow, Real.sq_sqrt hpos_den])
/-- **Cholesky Rice condition formula**: $\kappa_g(A, b) = \sqrt{1 + \|x\|^2} \|P^{-1} L\|_2$. -/
theorem riceAbsCond_tlsMap_eq_cholesky {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : choleskyCondMat A b = L * Lᵀ) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
        Matrix.spectralNorm ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ * L) :=
  (riceAbsCond_tlsMap hmn hpos hcond).trans
    (spectralNorm_tlsJacobianMat_eq_cholesky hmn hpos hcond hL)
/-- Existence of lower-triangular Cholesky factor $L$ realizing the Cholesky condition formula. -/
theorem exists_isLowerTriangular_cholesky_cond_formula {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, L.IsLowerTriangular ∧ (∀ i, 0 ≤ L i i) ∧
      choleskyCondMat A b = L * Lᵀ ∧
      Matrix.spectralNorm (tlsJacobianMat A b) = Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
        Matrix.spectralNorm ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ * L) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
        Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
          Matrix.spectralNorm ((Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1)⁻¹ * L) := by
  obtain ⟨L, hL_tri, hL_diag, hL_eq⟩ :=
    (posDef_choleskyCondMat hcond).posSemidef.exists_isLowerTriangular_mul_transpose_self
  exact ⟨L, hL_tri, hL_diag, hL_eq, spectralNorm_tlsJacobianMat_eq_cholesky hmn hpos hcond hL_eq,
    riceAbsCond_tlsMap_eq_cholesky hmn hpos hcond hL_eq⟩
end CholeskyFormula

/-! ### 6. SVD Closed Formula for the TLS Condition Number -/

section SVDClosedFormula
/-- Leading $n \times n$ block $V_{11} = V(1:n, 1:n)$ of an $(n+1) \times (n+1)$ matrix $V$. -/
def svdV11 {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  V.submatrix Fin.castSucc Fin.castSucc
theorem svdV11_def {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    svdV11 V = V.submatrix Fin.castSucc Fin.castSucc := rfl
@[simp, grind =] theorem svdV11_apply {n : ℕ} (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin n) : svdV11 V i j = V i.castSucc j.castSucc := rfl

/-- Diagonal scaling matrix $S = \mathrm{diag}(s_1, \dots, s_n)$ with
$s_i = \frac{\sqrt{\sigma_i^2 + \sigma_{n+1}^2}}{\sigma_i^2 - \sigma_{n+1}^2}$. -/
noncomputable def svdDiagScale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    Real.sqrt (sigma A b i.castSucc ^ 2 + sigma A b (Fin.last n) ^ 2) /
      (sigma A b i.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2)
theorem svdDiagScale_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    svdDiagScale A b = Matrix.diagonal fun i : Fin n ↦
      Real.sqrt (sigma A b i.castSucc ^ 2 + sigma A b (Fin.last n) ^ 2) /
        (sigma A b i.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2) := rfl
@[simp, grind =] theorem svdDiagScale_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i j : Fin n) : svdDiagScale A b i j = if i = j then
      Real.sqrt (sigma A b i.castSucc ^ 2 + sigma A b (Fin.last n) ^ 2) /
        (sigma A b i.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2) else 0 := by
  simp [svdDiagScale_def, Matrix.diagonal_apply]

/-- Positivity of diagonal entries of `svdDiagScale A b` under $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem svdDiagScale_diag_pos {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (i : Fin n) : 0 < svdDiagScale A b i i := by
  have hlt := sigma_last_lt_sigma_castSucc hcond i
  simp only [svdDiagScale_apply, ↓reduceIte]
  exact div_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (sq_pos_of_pos ((sigma_nonneg _ _ _).trans_lt hlt)) (sq_nonneg _)))
    (sub_pos.mpr (pow_lt_pow_left₀ hlt (sigma_nonneg _ _ _) two_ne_zero))

/-- Normalized outer product
$(\|x\|^2+1)^{-1} K K^T = P^{-1} + 2\sigma_{n+1}^2 P^{-1} (I - \frac{x x^T}{1+\|x\|^2}) P^{-1}$. -/
theorem inv_mul_tlsJacobianMat_mul_transpose_self_eq {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    let x := tlsSolution A b; let σ := sigma A b (Fin.last n); let P := Aᵀ * A - (σ ^ 2) • 1
    (‖x‖ ^ 2 + 1)⁻¹ • (tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) =
      P⁻¹ + (2 * σ ^ 2) •
        (P⁻¹ * (1 - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp) * P⁻¹) := by
  intro x σ P
  have hden : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp (isUnit_gram_sub_sq_sigma_last hcond)
  rw [tlsJacobianMat_mul_transpose_self_eq_choleskyCondMat hmn hpos hcond, smul_smul,
    inv_mul_cancel₀ hden, one_smul, choleskyCondMat_eq_add]
  change P⁻¹ * (P + (2 * σ ^ 2) • _) * P⁻¹ = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul P hP_det, Matrix.one_mul]

private lemma augMat_gram_eq_svd {m n : ℕ} (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    (augMat A b)ᵀ * augMat A b =
      D.V * Matrix.diagonal (fun k : Fin (n + 1) ↦ sigma A b k ^ 2) * D.Vᵀ := by
  rw [show (augMat A b)ᵀ * augMat A b = (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ *
        (D.U * Matrix.diagonal D.s * D.Vᵀ) from by rw [← D.eval_def, ← hD.1.2.2.2],
    show (D.U * Matrix.diagonal D.s * D.Vᵀ)ᵀ * (D.U * Matrix.diagonal D.s * D.Vᵀ) =
        D.V * (Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s) * D.Vᵀ from by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc],
    Matrix.isOrthonormalCols_iff.mp hD.1.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    funext (hD.s_eq_sigma hmn)]
  congr 3; funext k; exact (sq _).symm
/-- Factorization $A^T A - \sigma_{n+1}^2 I_n = V_{11} \Lambda V_{11}^T$. -/
theorem gram_sub_sq_sigma_last_eq_svdV11 {m n : ℕ} (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1 = svdV11 D.V *
      Matrix.diagonal (fun i : Fin n ↦ sigma A b i.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2) *
      (svdV11 D.V)ᵀ := by
  have hVV : D.V * D.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hD.mem_orthogonalGroup_V
  have hdiag : (Matrix.diagonal fun _ : Fin (n + 1) ↦ sigma A b (Fin.last n) ^ 2) =
      (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hB : (augMat A b)ᵀ * augMat A b - (sigma A b (Fin.last n) ^ 2) •
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = D.V * Matrix.diagonal (fun k : Fin (n + 1) ↦
        sigma A b k ^ 2 - sigma A b (Fin.last n) ^ 2) * D.Vᵀ := by
    rw [augMat_gram_eq_svd hmn hD,
      show (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        D.V * Matrix.diagonal (fun _ : Fin (n + 1) ↦ sigma A b (Fin.last n) ^ 2) * D.Vᵀ from by
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV],
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  ext i j; have hij := congrFun (congrFun hB i.castSucc) j.castSucc
  rw [show ((augMat A b)ᵀ * augMat A b - (sigma A b (Fin.last n) ^ 2) •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) i.castSucc j.castSucc =
      (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j from by
        simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          augMat_transpose_mul_self_castSucc_castSucc]] at hij
  rw [hij, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [show ∀ k : Fin (n + 1), (D.V * Matrix.diagonal (fun l ↦ sigma A b l ^ 2 -
      sigma A b (Fin.last n) ^ 2)) i.castSucc k = D.V i.castSucc k *
      (sigma A b k ^ 2 - sigma A b (Fin.last n) ^ 2) from fun k ↦ Matrix.mul_diagonal _ _ _ _,
    show ∀ k : Fin n, (svdV11 D.V * Matrix.diagonal (fun l : Fin n ↦
      sigma A b l.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2)) i k = D.V i.castSucc k.castSucc *
      (sigma A b k.castSucc ^ 2 - sigma A b (Fin.last n) ^ 2) from fun k ↦ by
        rw [Matrix.mul_diagonal]; rfl,
    Matrix.transpose_apply]
  rw [Fin.sum_univ_castSucc]; simp
/-- Orthogonality identity $I_n - \frac{x x^T}{1 + \|x\|^2} = V_{11} V_{11}^T$. -/
theorem one_sub_vecMulVec_eq_svdV11_mul_transpose {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    1 - (1 + ‖tlsSolution A b‖ ^ 2)⁻¹ •
        Matrix.vecMulVec (tlsSolution A b).ofLp (tlsSolution A b).ofLp =
      svdV11 D.V * (svdV11 D.V)ᵀ := by
  let x := tlsSolution A b; obtain ⟨s, hs, hcol⟩ := rightSingularVec_last_eq hmn hcond hD
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hVV : D.V * D.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hD.mem_orthogonalGroup_V
  have hden_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  ext i j; have hij := congrFun (congrFun hVV i.castSucc) j.castSucc
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at hij
  have hlast : D.V i.castSucc (Fin.last n) * D.Vᵀ (Fin.last n) j.castSucc =
      (1 + ‖x‖ ^ 2)⁻¹ * (x.ofLp i * x.ofLp j) := by
    rw [Matrix.transpose_apply, hcol i.castSucc, hcol j.castSucc, Fin.snoc_castSucc,
      Fin.snoc_castSucc,
      show s * (1 / Real.sqrt (1 + ‖x‖ ^ 2)) * x.ofLp i *
          (s * (1 / Real.sqrt (1 + ‖x‖ ^ 2)) * x.ofLp j) =
        s ^ 2 * (1 / Real.sqrt (1 + ‖x‖ ^ 2)) ^ 2 * (x.ofLp i * x.ofLp j) from by ring,
      hs2, one_div, inv_pow, Real.sq_sqrt hden_pos.le, one_mul]
  rw [show (∑ k : Fin n, D.V i.castSucc k.castSucc * D.Vᵀ k.castSucc j.castSucc) =
      (svdV11 D.V * (svdV11 D.V)ᵀ) i j from by simp [Matrix.mul_apply, Matrix.transpose_apply],
    hlast, show (if i.castSucc = j.castSucc then (1 : ℝ) else 0) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j from by simp [Matrix.one_apply, Fin.castSucc_inj]] at hij
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]; linarith
/-- Invertibility of $V_{11}$ when $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem isUnit_svdV11 {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    IsUnit (svdV11 D.V) :=
  (posDef_one_sub_inv_mul_vecMulVec (tlsSolution A b)).isUnit_of_eq_mul_transpose_self
    (one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD)
/-- Factorization $(1 + \|x\|^2)^{-1} K K^T = (V_{11}^{-T} S)(V_{11}^{-T} S)^T$. -/
theorem inv_mul_tlsJacobianMat_mul_transpose_self_eq_svd {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    (‖tlsSolution A b‖ ^ 2 + 1)⁻¹ • (tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) =
      ((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b) * ((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b)ᵀ := by
  let σ := sigma A b (Fin.last n); let V₁₁ := svdV11 D.V
  let Λ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ sigma A b i.castSucc ^ 2 - σ ^ 2
  have hV₁₁_det : IsUnit V₁₁.det := V₁₁.isUnit_iff_isUnit_det.mp (isUnit_svdV11 hmn hcond hD)
  have hV₁₁T_det : IsUnit V₁₁ᵀ.det := by simpa [Matrix.det_transpose] using hV₁₁_det
  have hΛ_inv : Λ⁻¹ = Matrix.diagonal fun i : Fin n ↦ (sigma A b i.castSucc ^ 2 - σ ^ 2)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      ext i j; simp only [Λ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (sub_pos.mpr (pow_lt_pow_left₀
          (sigma_last_lt_sigma_castSucc hcond i) (sigma_nonneg _ _ _) two_ne_zero)).ne'
      · rfl
  have hS_sq : Λ⁻¹ + (2 * σ ^ 2) • (Λ⁻¹ * Λ⁻¹) = svdDiagScale A b * svdDiagScale A b := by
    rw [hΛ_inv, Matrix.diagonal_mul_diagonal, svdDiagScale_def, Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      have hd : 0 < sigma A b i.castSucc ^ 2 - σ ^ 2 := sub_pos.mpr
        (pow_lt_pow_left₀ (sigma_last_lt_sigma_castSucc hcond i) (sigma_nonneg _ _ _) two_ne_zero)
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by positivity)]
      dsimp only [σ]; field_simp [hd.ne']; ring
    · simp
  rw [inv_mul_tlsJacobianMat_mul_transpose_self_eq hmn hpos hcond,
    one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD]
  change (Aᵀ * A - (σ ^ 2) • 1)⁻¹ + (2 * σ ^ 2) •
    ((Aᵀ * A - (σ ^ 2) • 1)⁻¹ * (V₁₁ * V₁₁ᵀ) * (Aᵀ * A - (σ ^ 2) • 1)⁻¹) =
    (V₁₁⁻¹ᵀ * svdDiagScale A b) * (V₁₁⁻¹ᵀ * svdDiagScale A b)ᵀ
  rw [show (Aᵀ * A - (σ ^ 2) • 1)⁻¹ = V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹ from by
      rw [gram_sub_sq_sigma_last_eq_svdV11 hmn hD, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        Matrix.transpose_nonsing_inv, Matrix.mul_assoc],
    show (V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹) * (V₁₁ * V₁₁ᵀ) * (V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹) =
      V₁₁⁻¹ᵀ * (Λ⁻¹ * Λ⁻¹) * V₁₁⁻¹ from by
      rw [show (V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹) * (V₁₁ * V₁₁ᵀ) * (V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹) =
          V₁₁⁻¹ᵀ * Λ⁻¹ * (V₁₁⁻¹ * V₁₁) * (V₁₁ᵀ * V₁₁⁻¹ᵀ) * Λ⁻¹ * V₁₁⁻¹ from by
          simp only [Matrix.mul_assoc],
        Matrix.nonsing_inv_mul V₁₁ hV₁₁_det, Matrix.transpose_nonsing_inv,
        Matrix.mul_nonsing_inv V₁₁ᵀ hV₁₁T_det]; simp only [Matrix.mul_one, Matrix.mul_assoc],
    show (2 * σ ^ 2) • (V₁₁⁻¹ᵀ * (Λ⁻¹ * Λ⁻¹) * V₁₁⁻¹) =
      V₁₁⁻¹ᵀ * ((2 * σ ^ 2) • (Λ⁻¹ * Λ⁻¹)) * V₁₁⁻¹ from by
      simp only [Matrix.mul_smul, Matrix.smul_mul],
    ← Matrix.add_mul, ← Matrix.mul_add, hS_sq, Matrix.transpose_mul,
    show (svdDiagScale A b)ᵀ = svdDiagScale A b from by
      rw [svdDiagScale_def, Matrix.diagonal_transpose],
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
/-- **SVD closed formula**: $\|K\|_2 = \sqrt{1 + \|x\|^2} \|V_{11}^{-T} S\|_2$. -/
theorem spectralNorm_tlsJacobianMat_eq_svd {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    Matrix.spectralNorm (tlsJacobianMat A b) = Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
      Matrix.spectralNorm ((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b) := by
  let x := tlsSolution A b; have hden_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have heq : tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ = (‖x‖ ^ 2 + 1) •
      (((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b) * ((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b)ᵀ) := by
    have h := congrArg ((‖x‖ ^ 2 + 1) • ·)
      (inv_mul_tlsJacobianMat_mul_transpose_self_eq_svd hmn hpos hcond hD)
    dsimp only [x] at hden_pos h ⊢
    rwa [smul_smul, mul_inv_cancel₀ hden_pos.ne', one_smul] at h
  exact (sq_eq_sq₀ (spectralNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg _))).mp (by
    rw [← spectralNorm_mul_transpose_self, heq, spectralNorm_smul, abs_of_nonneg hden_pos.le,
      spectralNorm_mul_transpose_self, mul_pow, Real.sq_sqrt hden_pos.le])
/-- **SVD Rice condition formula**: $\kappa_g(A, b) = \sqrt{1 + \|x\|^2} \|V_{11}^{-T} S\|_2$. -/
theorem riceAbsCond_tlsMap_eq_svd {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
        Matrix.spectralNorm ((svdV11 D.V)⁻¹ᵀ * svdDiagScale A b) :=
  (riceAbsCond_tlsMap hmn hpos hcond).trans (spectralNorm_tlsJacobianMat_eq_svd hmn hpos hcond hD)
end SVDClosedFormula

/-! ### 7. Singular Values and Condition Number of `V_{11}` -/
section SingularValuesV11
private lemma singularValues_one_sub_vecMulVec {n : ℕ} [NeZero n]
    {V₁₁ : Matrix (Fin n) (Fin n) ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hV₁₁ : 1 - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp = V₁₁ * V₁₁ᵀ) :
    ∀ k : Fin n, (Matrix.toEuclideanLin V₁₁).singularValues k =
      if k.1 < n - 1 then 1 else 1 / Real.sqrt (1 + ‖x‖ ^ 2) := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp
  have hM_act (y : EuclideanSpace ℝ (Fin n)) :
      M.toEuclideanLin y = y - ((1 + ‖x‖ ^ 2)⁻¹ * ⟪x, y⟫_ℝ) • x := by
    apply WithLp.ofLp_injective 2; ext i
    have hvv : (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ y.ofLp) i = x.ofLp i * ⟪x, y⟫_ℝ := by
      rw [show ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp from by simp [dotProduct, PiLp.inner_apply, mul_comm]]
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
    simp only [M, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
      WithLp.ofLp_smul, hvv]; ring
  let μ : Fin n → ℝ := fun k ↦ if k.1 < n - 1 then 1 else (1 + ‖x‖ ^ 2)⁻¹
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
    · simp [μ, hi, hj]
    · simp only [μ, hi, ↓reduceIte, hj]; exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
    · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
    · simp [μ, hi, hj]
  have hadj_comp : LinearMap.adjoint V₁₁ᵀ.toEuclideanLin ∘ₗ V₁₁ᵀ.toEuclideanLin =
      M.toEuclideanLin := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext y i; change (V₁₁ᵀᴴ *ᵥ (V₁₁ᵀ *ᵥ y.ofLp)) i = (M *ᵥ y.ofLp) i
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, ← hV₁₁]
  have hsing_trans : (Matrix.toEuclideanLin V₁₁ᵀ).singularValues =
      (Matrix.toEuclideanLin V₁₁).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hsq_eig (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (he : ∀ i, M.toEuclideanLin (e i) = (μ i : ℝ) • e i) :
      ∀ k : Fin n, (Matrix.toEuclideanLin V₁₁).singularValues k ^ 2 = μ k := fun k ↦ by
    rw [← hsing_trans]
    exact (Matrix.toEuclideanLin V₁₁ᵀ).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e hμ_anti (fun i ↦ by rw [hadj_comp]; exact he i) k
  have hsq_all : ∀ k : Fin n, (Matrix.toEuclideanLin V₁₁).singularValues k ^ 2 = μ k := by
    by_cases hx : x = 0
    · exact hsq_eig (EuclideanSpace.basisFun (Fin n) ℝ) fun i ↦ by simp [hM_act, hx, μ]
    · let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x; have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u})ᗮ
      have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)),
        finrank_euclideanSpace_fin] at hdim_sum
      let eW : OrthonormalBasis (Fin (n - 1)) ℝ W := (stdOrthonormalBasis ℝ W).reindex
        (Fintype.equivFinOfCardEq (by simp [W, Nat.eq_sub_of_add_eq' hdim_sum]))
      let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
        if hi : i.1 < n - 1 then (eW ⟨i.1, hi⟩ : EuclideanSpace ℝ (Fin n)) else u
      have hv_ortho : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]; intro i j
        by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1
        · simp only [v, hi, ↓reduceDIte, hj]; simpa only [Submodule.coe_inner, Fin.ext_iff] using
            (orthonormal_iff_ite.mp eW.orthonormal) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp only [v, hi, ↓reduceDIte, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte]
          exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self u)
            (eW ⟨i.1, hi⟩).2
        · simp only [v, hi, ↓reduceDIte, hj, show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceIte]
          exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self u)
            (eW ⟨j.1, hj⟩).2
        · simp only [v, hi, ↓reduceDIte, hj]
          have hlast (k : Fin n) (hk : ¬ k.1 < n - 1) : k.1 = n - 1 := by
            have := k.2; have := NeZero.pos n; omega
          simp [Fin.ext ((hlast i hi).trans (hlast j hj).symm), hu_norm]
      let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
        b0.toOrthonormalBasis
          (by rw [show (⇑b0) = v from funext fun k ↦ by simp [b0]]; exact hv_ortho)
      refine hsq_eig e fun i ↦ ?_
      have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      rw [show e i = v i by simp [e, b0], hM_act]
      by_cases hi : i.1 < n - 1
      · have horth : ⟪x, (eW ⟨i.1, hi⟩ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
          rw [hx_eq, inner_smul_left, Submodule.inner_right_of_mem_orthogonal
            (Submodule.mem_span_singleton_self u) (eW ⟨i.1, hi⟩).2, mul_zero]
        simp [v, hi, μ, horth]
      · have hxu : ⟪x, u⟫_ℝ = ‖x‖ := by
          conv_lhs => rw [hx_eq]
          rw [inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]; simp
        have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
        have hcoef : (1 : ℝ) - (1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ * ‖x‖ = (1 + ‖x‖ ^ 2)⁻¹ := by
          field_simp [hden]; ring
        simp only [v, hi, ↓reduceDIte, μ, ↓reduceIte]; rw [hxu]
        conv_lhs => arg 2; arg 2; rw [hx_eq]
        rw [smul_smul, mul_assoc]; conv_lhs => arg 1; rw [← one_smul ℝ u]
        rw [← sub_smul, ← mul_assoc, hcoef]
  intro k; have hsqk := hsq_all k
  by_cases hk : k.1 < n - 1
  · simp only [hk, ↓reduceIte]
    exact (sq_eq_sq₀ ((Matrix.toEuclideanLin V₁₁).singularValues_nonneg k) zero_le_one).mp
      (by simpa [μ, hk] using hsqk)
  · simp only [hk, ↓reduceIte]; have hden_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    refine (sq_eq_sq₀ ((Matrix.toEuclideanLin V₁₁).singularValues_nonneg k) (by positivity)).mp ?_
    simpa [μ, hk, div_pow, one_pow, Real.sq_sqrt hden_pos.le, one_div] using hsqk
theorem singularValues_svdV11_lt {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b))
    {i : Fin n} (hi : i.1 < n - 1) :
    (Matrix.toEuclideanLin (svdV11 D.V)).singularValues i = 1 := by
  rw [singularValues_one_sub_vecMulVec (tlsSolution A b)
    (one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD) i]; simp [hi]
theorem singularValues_svdV11_last {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    (Matrix.toEuclideanLin (svdV11 D.V)).singularValues (n - 1) =
      1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
  let idx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hval : (Matrix.toEuclideanLin (svdV11 D.V)).singularValues idx =
      1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
    rw [singularValues_one_sub_vecMulVec (tlsSolution A b)
      (one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD) idx]; simp [idx]
  simpa [idx] using hval
/-- Complete singular spectrum of $V_{11}$:
$\sigma_1(V_{11}) = \dots = \sigma_{n-1}(V_{11}) = 1$ and
$\sigma_n(V_{11}) = (1 + \|x\|^2)^{-1/2}$. -/
theorem singularValues_svdV11 {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    (∀ i : Fin n, i.1 < n - 1 → (Matrix.toEuclideanLin (svdV11 D.V)).singularValues i = 1) ∧
      (Matrix.toEuclideanLin (svdV11 D.V)).singularValues (n - 1) =
        1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) :=
  ⟨fun _ hi ↦ singularValues_svdV11_lt hmn hcond hD hi, singularValues_svdV11_last hmn hcond hD⟩
/-- **Condition number of $V_{11}^T$ for $n > 1$**: $\kappa_2(V_{11}^T) = \sqrt{1 + \|x\|^2}$. -/
theorem l2CondNumber_svdV11_transpose {m n : ℕ} (hn : 1 < n) (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    Matrix.l2CondNumber (svdV11 D.V)ᵀ = Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  have hunit : IsUnit (svdV11 D.V)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    simpa [Matrix.det_transpose] using (svdV11 D.V).isUnit_iff_isUnit_det.mp
      (isUnit_svdV11 hmn hcond hD)
  rw [Matrix.l2CondNumber_eq_div_singularValues hunit,
    show (Matrix.toEuclideanLin (svdV11 D.V)ᵀ).singularValues =
      (Matrix.toEuclideanLin (svdV11 D.V)).singularValues from by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint],
    singularValues_svdV11_lt hmn hcond hD (show (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n).1 < n - 1
      from by simp; omega), singularValues_svdV11_last hmn hcond hD, one_div_one_div]
/-- **Condition number of $V_{11}$ for $n > 1$**: $\kappa_2(V_{11}) = \sqrt{1 + \|x\|^2}$. -/
theorem l2CondNumber_svdV11 {m n : ℕ} (hn : 1 < n) (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    Matrix.l2CondNumber (svdV11 D.V) = Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩
  rw [Matrix.l2CondNumber_eq_div_singularValues (isUnit_svdV11 hmn hcond hD),
    singularValues_svdV11_lt hmn hcond hD (show (⟨0, Nat.zero_lt_of_lt hn⟩ : Fin n).1 < n - 1
      from by simp; omega), singularValues_svdV11_last hmn hcond hD, one_div_one_div]
/-- For $n = 1$, $V_{11}$ is a nonzero $1 \times 1$ matrix so $\kappa_2(V_{11}^T) = 1$. -/
theorem l2CondNumber_svdV11_transpose_of_one {m : ℕ} (hm : 1 < m)
    {A : Matrix (Fin m) (Fin 1) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last 1) < hatSigma A ⟨0, Nat.zero_lt_one⟩)
    {D : Matrix.CompactSVD m (1 + 1) (1 + 1)} (hD : IsThinSVD D (augMat A b)) :
    Matrix.l2CondNumber (svdV11 D.V)ᵀ = 1 := by
  have hunit : IsUnit (svdV11 D.V)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    simpa [Matrix.det_transpose] using (svdV11 D.V).isUnit_iff_isUnit_det.mp
      (isUnit_svdV11 hm hcond hD)
  rw [Matrix.l2CondNumber_eq_div_singularValues hunit, Nat.sub_self,
    div_self ((Matrix.singularValues_pred_pos_of_isUnit hunit).ne')]
end SingularValuesV11

/-! ### 8. Baboulin–Gratton SVD Closed Formula -/
section BaboulinGratton
/-- Pad an $n \times n$ matrix on the right with a zero column, forming $[M \,\, O_{n,1}]$. -/
def padColZero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases 0 (fun j₀ ↦ M i j₀) j
theorem padColZero_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    padColZero M = Matrix.of fun i j ↦ Fin.lastCases 0 (fun j₀ ↦ M i j₀) j := rfl
@[simp, grind =] theorem padColZero_castSucc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    padColZero M i j.castSucc = M i j := by simp [padColZero_def]
@[simp, grind =] theorem padColZero_last {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    padColZero M i (Fin.last n) = 0 := by simp [padColZero_def]
/-- Diagonal matrix $\hat{D} = \mathrm{diag}((\hat{\sigma}_i^2 - \sigma_{n+1}^2)^{-1})$. -/
noncomputable def baboulinDHat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ (hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2)⁻¹
theorem baboulinDHat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    baboulinDHat A b =
      Matrix.diagonal fun i : Fin n ↦ (hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2)⁻¹ := rfl
/-- Diagonal matrix $D = \mathrm{diag}(\sqrt{\sigma_i^2 + \sigma_{n+1}^2})$. -/
noncomputable def baboulinD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦
    Real.sqrt (sigma A b i.castSucc ^ 2 + sigma A b (Fin.last n) ^ 2)
theorem baboulinD_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    baboulinD A b = Matrix.diagonal fun i : Fin n ↦
      Real.sqrt (sigma A b i.castSucc ^ 2 + sigma A b (Fin.last n) ^ 2) := rfl
private lemma padColZero_mul_mul_transpose_padColZero {n : ℕ} (M₁ : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (M₂ : Matrix (Fin n) (Fin n) ℝ) :
    padColZero M₁ * X * (padColZero M₂)ᵀ = M₁ * svdV11 X * M₂ᵀ := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, svdV11_apply]
  simp_rw [show ∀ k, (∑ l : Fin (n + 1), padColZero M₁ i l * X l k) =
      ∑ l₀ : Fin n, M₁ i l₀ * X l₀.castSucc k from fun _ ↦ by rw [Fin.sum_univ_castSucc]; simp]
  rw [Fin.sum_univ_castSucc]; simp
/-- **Baboulin–Gratton SVD closed formula**: given thin SVDs `D_A` of $A$ and `D_Ab` of
$[A \,\, b]$, $\|K\|_2 = \sqrt{1 + \|x\|^2} \|\hat{D} [\hat{V}^T \,\, O] V [D \,\, O]^T\|_2$. -/
theorem spectralNorm_tlsJacobianMat_eq_baboulin {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A)
    {D_Ab : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D_Ab (augMat A b)) :
    Matrix.spectralNorm (tlsJacobianMat A b) = Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
      Matrix.spectralNorm
        (baboulinDHat A b * padColZero D_A.Vᵀ * D_Ab.V * (padColZero (baboulinD A b))ᵀ) := by
  let σ := sigma A b (Fin.last n); let P := Aᵀ * A - (σ ^ 2) • 1; let V₁₁ := svdV11 D_Ab.V
  let B := baboulinDHat A b * padColZero D_A.Vᵀ * D_Ab.V * (padColZero (baboulinD A b))ᵀ
  have hD_symm : (baboulinD A b)ᵀ = baboulinD A b := by
    rw [baboulinD_def, Matrix.diagonal_transpose]
  have hB_eq : B = baboulinDHat A b * D_A.Vᵀ * V₁₁ * baboulinD A b := by
    rw [show B = baboulinDHat A b * (padColZero D_A.Vᵀ * D_Ab.V * (padColZero (baboulinD A b))ᵀ)
      from by simp only [B, Matrix.mul_assoc], padColZero_mul_mul_transpose_padColZero, hD_symm]
    simp only [Matrix.mul_assoc]; rfl
  have hVAtV : D_A.Vᵀ * D_A.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hVAVt : D_A.V * D_A.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hAtA : Aᵀ * A = D_A.V * Matrix.diagonal (fun i : Fin n ↦ hatSigma A i ^ 2) * D_A.Vᵀ := by
    rw [show Aᵀ * A = (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)ᵀ *
          (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ) from by rw [← D_A.eval_def, ← hDA.1.2.2.2],
      show (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)ᵀ * (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ) =
          D_A.V * (Matrix.diagonal D_A.s * (D_A.Uᵀ * D_A.U) * Matrix.diagonal D_A.s) * D_A.Vᵀ
        from by simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc],
      Matrix.isOrthonormalCols_iff.mp hDA.1.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      funext (hDA.s_eq_hatSigma hmn.le)]
    congr 3; funext i; exact (sq _).symm
  have hP_fact : P =
      D_A.V * Matrix.diagonal (fun i : Fin n ↦ hatSigma A i ^ 2 - σ ^ 2) * D_A.Vᵀ := by
    rw [show P = Aᵀ * A - (σ ^ 2) • 1 from rfl, hAtA,
      show (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        D_A.V * Matrix.diagonal (fun _ : Fin n ↦ σ ^ 2) * D_A.Vᵀ from by
        rw [show (Matrix.diagonal fun _ : Fin n ↦ σ ^ 2) =
          (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVAVt],
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hPinv : P⁻¹ = D_A.V * baboulinDHat A b * D_A.Vᵀ := by
    refine Matrix.inv_eq_right_inv ?_; rw [hP_fact, baboulinDHat_def]
    rw [show D_A.V * Matrix.diagonal (fun i ↦ hatSigma A i ^ 2 - σ ^ 2) * D_A.Vᵀ *
        (D_A.V * Matrix.diagonal (fun i ↦ (hatSigma A i ^ 2 - σ ^ 2)⁻¹) * D_A.Vᵀ) =
        D_A.V * (Matrix.diagonal (fun i ↦ hatSigma A i ^ 2 - σ ^ 2) * (D_A.Vᵀ * D_A.V) *
          Matrix.diagonal (fun i ↦ (hatSigma A i ^ 2 - σ ^ 2)⁻¹)) * D_A.Vᵀ from by
        simp only [Matrix.mul_assoc], hVAtV, Matrix.mul_one,
      show (Matrix.diagonal fun i : Fin n ↦ hatSigma A i ^ 2 - σ ^ 2) *
          (Matrix.diagonal fun i : Fin n ↦ (hatSigma A i ^ 2 - σ ^ 2)⁻¹) = 1 from by
        rw [Matrix.diagonal_mul_diagonal, show (fun i : Fin n ↦ (hatSigma A i ^ 2 - σ ^ 2) *
            (hatSigma A i ^ 2 - σ ^ 2)⁻¹) = 1 from funext fun i ↦ mul_inv_cancel₀ (sub_pos.mpr
            (pow_lt_pow_left₀ (hcond.trans_le (hatSigma_antitone A (Nat.le_sub_one_of_lt i.isLt)))
              (sigma_nonneg _ _ _) two_ne_zero)).ne']; rfl,
      Matrix.mul_one, hVAVt]
  have hnorm_B : Matrix.spectralNorm B = Matrix.spectralNorm (P⁻¹ * (V₁₁ * baboulinD A b)) := by
    rw [show P⁻¹ * (V₁₁ * baboulinD A b) = D_A.V * B from by
        rw [hB_eq, hPinv]; simp only [Matrix.mul_assoc],
      spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]; symm
    refine Matrix.l2_opNorm_eq_of_transpose_mul_self_eq ?_
    rw [Matrix.transpose_mul, Matrix.mul_assoc Bᵀ D_A.Vᵀ (D_A.V * B),
      ← Matrix.mul_assoc D_A.Vᵀ D_A.V B, hVAtV, Matrix.one_mul]
  have hC_eq : choleskyCondMat A b = (V₁₁ * baboulinD A b) * (V₁₁ * baboulinD A b)ᵀ := by
    have hD_sq : baboulinD A b * baboulinD A b =
        Matrix.diagonal fun i : Fin n ↦ sigma A b i.castSucc ^ 2 + σ ^ 2 := by
      rw [baboulinD_def, Matrix.diagonal_mul_diagonal]; congr 1; funext i
      exact Real.mul_self_sqrt (by positivity)
    rw [choleskyCondMat_eq_add, gram_sub_sq_sigma_last_eq_svdV11 hmn hD,
      one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD]
    change V₁₁ * Matrix.diagonal (fun i ↦ sigma A b i.castSucc ^ 2 - σ ^ 2) * V₁₁ᵀ +
        (2 * σ ^ 2) • (V₁₁ * V₁₁ᵀ) = (V₁₁ * baboulinD A b) * (V₁₁ * baboulinD A b)ᵀ
    rw [show (2 * σ ^ 2) • (V₁₁ * V₁₁ᵀ) = V₁₁ * Matrix.diagonal (fun _ : Fin n ↦ 2 * σ ^ 2) * V₁₁ᵀ
        from by rw [show (Matrix.diagonal fun _ : Fin n ↦ 2 * σ ^ 2) = (2 * σ ^ 2) •
          (1 : Matrix (Fin n) (Fin n) ℝ) from by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one],
      ← Matrix.add_mul, ← Matrix.mul_add,
      show (Matrix.diagonal fun i : Fin n ↦ sigma A b i.castSucc ^ 2 - σ ^ 2) +
          Matrix.diagonal (fun _ : Fin n ↦ 2 * σ ^ 2) =
          Matrix.diagonal fun i : Fin n ↦ sigma A b i.castSucc ^ 2 + σ ^ 2 from by
        ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> ring,
      ← hD_sq, Matrix.transpose_mul, hD_symm]
    simp only [Matrix.mul_assoc]
  rw [spectralNorm_tlsJacobianMat_eq_cholesky hmn hpos hcond hC_eq, ← hnorm_B]
/-- **Baboulin–Gratton Rice absolute condition formula** via thin SVDs of $A$ and $[A \,\, b]$. -/
theorem riceAbsCond_tlsMap_eq_baboulin {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A)
    {D_Ab : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D_Ab (augMat A b)) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) =
      Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) *
        Matrix.spectralNorm
          (baboulinDHat A b * padColZero D_A.Vᵀ * D_Ab.V * (padColZero (baboulinD A b))ᵀ) :=
  (riceAbsCond_tlsMap hmn hpos hcond).trans
    (spectralNorm_tlsJacobianMat_eq_baboulin hmn hpos hcond hDA hD)
end BaboulinGratton

/-! ### 9. Intended-Domain Non-Vacuity Witness (`3 × 2`) -/
section Witness
/-- Non-degenerate $3 \times 2$ witness satisfying $1 < n < m$, $0 < \sigma_{n+1} < \hat{\sigma}_n$,
$x \ne 0$, and $[A \,\, b] \ne 0$. -/
theorem exists_tls_cond_witness_fin_three_by_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 2 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 1]
    1 < (2 : ℕ) ∧ (2 : ℕ) < 3 ∧ 0 < sigma A b (Fin.last 2) ∧
      sigma A b (Fin.last 2) < hatSigma A ⟨1, by decide⟩ ∧
      tlsSolution A b ≠ 0 ∧ tlsDataVec A b ≠ 0 := by
  intro A b
  have hgram : Aᵀ * A = Matrix.diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hhat_sq : hatSigma A ⟨1, by decide⟩ ^ 2 = 4 := by
    have hdiag : (Matrix.diagonal ![4, 4] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcongr1 := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hgram (isHermitian_gram A)
      hdiag) (Fin.cast (Fintype.card_fin 2).symm ⟨0, by decide⟩)
    have heig := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (k := 2) (d := ![4, 4])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hdiag
      (Fin.cast (Fintype.card_fin 2).symm ⟨0, by decide⟩)
    simp_rw [Matrix.IsHermitian.eigenvaluesInc_def,
      show (Fin.cast (Fintype.card_fin 2).symm (⟨0, by decide⟩ : Fin 2)).rev =
        Fin.cast (Fintype.card_fin 2).symm ⟨1, by decide⟩ from by decide] at hcongr1 heig
    rw [sq_hatSigma_eq_eigenvalues₀, hcongr1, heig]; norm_num
  have hlt_sq : sigma A b (Fin.last 2) ^ 2 ≤ 1 / 2 := by
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hle := tlsMinCost_le_quotient A b x₁; rw [tlsMinCost_eq_sq_sigma_last] at hle
    rw [show ‖A.toEuclideanLin x₁ - b‖ ^ 2 = 1 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [A, b, x₁, Matrix.toEuclideanLin, Matrix.vecHead],
      show ‖x₁‖ ^ 2 + 1 = 2 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁]] at hle; exact hle
  have hcond : sigma A b (Fin.last 2) < hatSigma A ⟨1, by decide⟩ := by
    nlinarith [sigma_nonneg A b (Fin.last 2), hatSigma_nonneg A ⟨1, by decide⟩, hlt_sq, hhat_sq]
  have hhat_pos : 0 < hatSigma A ⟨1, by decide⟩ := by
    nlinarith [hatSigma_nonneg A ⟨1, by decide⟩, hhat_sq]
  have hpos : 0 < sigma A b (Fin.last 2) := by
    refine lt_of_le_of_ne (sigma_nonneg A b (Fin.last 2)) fun h0 ↦ ?_
    obtain ⟨x₀, hx₀⟩ := (sigma_last_eq_zero_iff_mem_range (by decide) hhat_pos).mp h0.symm
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hx₀
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
  have hx_ne : tlsSolution A b ≠ 0 := fun hx0 ↦ by
    have hP_det := (Aᵀ * A - (sigma A b (Fin.last 2) ^ 2) • 1).isUnit_iff_isUnit_det.mp
      (posDef_gram_sub_sq_sigma_last hcond).isUnit
    have hPx : (Aᵀ * A - (sigma A b (Fin.last 2) ^ 2) • 1) *ᵥ (tlsSolution A b).ofLp =
        Aᵀ *ᵥ b.ofLp := by
      rw [ofLp_tlsSolution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det,
        Matrix.one_mulVec]
    rw [hx0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hPx
    have h0 := congrFun hPx 0; simp [A, b, Matrix.mulVec, dotProduct] at h0
  have hz_ne : tlsDataVec A b ≠ 0 := fun hz0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3 × Fin 3) ↦
      v.ofLp (Fin.last 2, Fin.last 2)) hz0
    rw [show (tlsDataVec A b).ofLp (Fin.last 2, Fin.last 2) = 1 from by
      change augMat A b (Fin.last 2) (Fin.last 2) = 1; rw [augMat_last]; norm_num [b]] at h0
    norm_num at h0
  exact ⟨by decide, by decide, hpos, hcond, hx_ne, hz_ne⟩

end Witness

end Papers.arxiv_1101_2342
