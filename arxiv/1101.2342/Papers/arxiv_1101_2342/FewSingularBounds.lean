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

public import Papers.arxiv_1101_2342.SVDBounds

/-!
# Few-Singular-Value TLS Bounds and Improved Sharp Estimates

Formalizes Section 4.2 of Zhongxiao Jia and Bingyu Li, *"A contribution to the condition number of
the total least squares problem"* (`arXiv:1101.2342v1`), under standard Lean axioms:

1. Few-singular-value bounds $\underline{\kappa}_1 \le \kappa_g(A, b) \le \bar{\kappa}_1$ and
   Baboulin–Gratton comparison; improved lower bound $\underline{\kappa}_2 \le \kappa_g(A, b)$,
   gap/$2\hat{\sigma}_n \le \hat{\sigma}_{n-1}$ dominance criteria, and compatibility ratio.
2. Sharp upper bound $\kappa_g(A, b) < \bar{\kappa}_2$ for $\alpha \le \frac{1}{2}$, relative
   bounds, and the Björck–Heggernes–Matstoms bound.

## Main declarations

* `Papers.arxiv_1101_2342.fewSingularLower₁`, `fewSingularUpper₁`, `baboulinUpperBound`,
  `riceAbsCond_le_fewSingularUpper₁`, `fewSingular_cond_bounds`,
  `fewSingularUpper₁_le_baboulinUpperBound`.
* `Papers.arxiv_1101_2342.fewSingularLower₂`, `fewSingularLower₂_nonneg`,
  `improved_lower_cond_bounds`, `fewSingularLower₁_le_fewSingularLower₂`,
  `fewSingularLower₁_lt_fewSingularLower₂`, `fewSingularLower₁_le_fewSingularLower₂_of_two_mul`,
  `fewSingularUpper₁_div_fewSingularLower₂`.
* `Papers.arxiv_1101_2342.fewSingularUpper₂`, `sharp_fewSingular_cond_bounds`,
  `fewSingularRelLower₂`, `fewSingularRelUpper₁`, `fewSingularRelUpper₂`, `bhmRelBound`,
  `bhmRelBound_eq`, `fewSingularRelLower₂_le_riceRelCond_tlsMap`,
  `riceRelCond_tlsMap_le_fewSingularRelUpper₁`, `riceRelCond_tlsMap_lt_fewSingularRelUpper₂`.

## Source correspondence (`main.tex`, Section 4.2)

* `\label{firstestimateforcond}` & Baboulin–Gratton:
  `fewSingularLower₁`, `fewSingularUpper₁`, `riceAbsCond_le_fewSingularUpper₁`,
  `fewSingular_cond_bounds`, `baboulinUpperBound`, `fewSingularUpper₁_le_baboulinUpperBound`.
* `\label{myfirstestimate}`, Rems. 1–2: `fewSingularLower₂`,
  `improved_lower_cond_bounds`, `fewSingularLower₁_le_fewSingularLower₂`,
  `fewSingularLower₁_lt_fewSingularLower₂`, `fewSingularLower₁_le_fewSingularLower₂_of_two_mul`,
  `fewSingularUpper₁_div_fewSingularLower₂`.
* `\label{improveTLSthm}` & relative remark:
  `fewSingularUpper₂`, `sharp_fewSingular_cond_bounds`, `fewSingularRelLower₂`,
  `fewSingularRelUpper₁`, `fewSingularRelUpper₂`, `bhmRelBound`, `bhmRelBound_eq`,
  `fewSingularRelLower₂_le_riceRelCond_tlsMap`, `riceRelCond_tlsMap_le_fewSingularRelUpper₁`,
  `riceRelCond_tlsMap_lt_fewSingularRelUpper₂`.
-/

@[expose] public section

namespace Papers.arxiv_1101_2342

open scoped InnerProductSpace Matrix
open Matrix (spectralNorm spectralNorm_def spectralNorm_eq_l2OpNorm spectralNorm_nonneg
  spectralNorm_add_le spectralNorm_smul spectralNorm_transpose norm_toEuclideanLin_le_spectralNorm
  spectralNorm_transpose_mul_self spectralNorm_mul_transpose_self)
open PaperLib
open PaperLib.Matrix (frobNorm frobNorm_nonneg)

/-! ### 1. Matrix Spectral Norm and Thin-SVD Algebraic Helpers -/

section Helpers

private lemma spectralNorm_orthogonal_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (Q * M) = spectralNorm M := by
  refine (sq_eq_sq₀ (spectralNorm_nonneg _) (spectralNorm_nonneg _)).mp ?_
  rw [← spectralNorm_transpose_mul_self, ← spectralNorm_transpose_mul_self, Matrix.transpose_mul,
    Matrix.mul_assoc Mᵀ Qᵀ (Q * M), ← Matrix.mul_assoc Qᵀ Q M,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul]

private lemma spectralNorm_mul_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (M * Q) = spectralNorm M := by
  have hQT : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
    (by simpa only [Matrix.transpose_transpose] using
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ)
  rw [← spectralNorm_transpose, Matrix.transpose_mul, spectralNorm_orthogonal_mul hQT,
    spectralNorm_transpose]

private lemma spectralNorm_diagonal_mono_nonneg {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd_nonneg : ∀ i, 0 ≤ d i) (hd_mono : Monotone d) :
    spectralNorm (Matrix.diagonal d) = d ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (hd_nonneg lastIdx)).mpr fun i ↦ by
    rw [Real.norm_of_nonneg (hd_nonneg i)]; exact hd_mono (Nat.le_sub_one_of_lt i.isLt))
    (by simpa only [Real.norm_of_nonneg (hd_nonneg lastIdx)] using norm_le_pi_norm d lastIdx)

private lemma euclideanSpace_norm_sq_eq_dotProduct {α : Type*} [Fintype α]
    (y : EuclideanSpace ℝ α) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma dotProduct_mul_mulVec {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (y : l → ℝ) (z : n → ℝ) :
    y ⬝ᵥ ((A * B) *ᵥ z) = (Aᵀ *ᵥ y) ⬝ᵥ (B *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma norm_sq_transpose_toEuclideanLin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix n m ℝ) (y : EuclideanSpace ℝ n) :
    ‖Mᵀ.toEuclideanLin y‖ ^ 2 = y.ofLp ⬝ᵥ ((M * Mᵀ) *ᵥ y.ofLp) := by
  rw [euclideanSpace_norm_sq_eq_dotProduct]; change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ (Mᵀ *ᵥ y.ofLp) = _
  exact (dotProduct_mul_mulVec M Mᵀ y.ofLp y.ofLp).symm

private lemma dotProduct_mul_diagonal_mul_transpose_mulVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (f y : Fin n → ℝ) :
    y ⬝ᵥ ((V * Matrix.diagonal f * Vᵀ) *ᵥ y) = (Vᵀ *ᵥ y) ⬝ᵥ (Matrix.diagonal f *ᵥ (Vᵀ *ᵥ y)) := by
  rw [Matrix.mul_assoc, dotProduct_mul_mulVec, ← Matrix.mulVec_mulVec]

private lemma dotProduct_vecMulVec_self {n : ℕ} (w y : Fin n → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec w w *ᵥ y) = (w ⬝ᵥ y) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma gram_eq_thinSVD {m n : ℕ} (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A) :
    Aᵀ * A = D_A.V * Matrix.diagonal (fun i : Fin n ↦ hatSigma A i ^ 2) * D_A.Vᵀ := by
  rw [show Aᵀ * A = (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)ᵀ *
        (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ) from by rw [← D_A.eval_def, ← hDA.1.2.2.2],
    show (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ)ᵀ * (D_A.U * Matrix.diagonal D_A.s * D_A.Vᵀ) =
        D_A.V * (Matrix.diagonal D_A.s * (D_A.Uᵀ * D_A.U) * Matrix.diagonal D_A.s) * D_A.Vᵀ
      from by simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc],
    Matrix.isOrthonormalCols_iff.mp hDA.1.1, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    funext (hDA.s_eq_hatSigma hnm)]
  congr 3; funext i; exact (sq _).symm

private lemma gram_sub_sq_inv_eq_thinSVD {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A) :
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      D_A.V * Matrix.diagonal (fun i : Fin n ↦
        (hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2)⁻¹) * D_A.Vᵀ := by
  have hVAtV : D_A.Vᵀ * D_A.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hVAVt : D_A.V * D_A.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hsub : Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
      D_A.V * Matrix.diagonal (fun i : Fin n ↦ hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2) *
        D_A.Vᵀ := by
    rw [gram_eq_thinSVD hnm hDA,
      show (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
          D_A.V * Matrix.diagonal (fun _ : Fin n ↦ sigma A b (Fin.last n) ^ 2) * D_A.Vᵀ from by
        ext i j; have h := congrArg (sigma A b (Fin.last n) ^ 2 * ·) (congrFun (congrFun hVAVt i) j)
        simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.mul_sum] at h ⊢
        simpa only [mul_assoc, mul_left_comm (sigma A b (Fin.last n) ^ 2)] using h.symm,
      ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  refine Matrix.inv_eq_right_inv ?_; rw [hsub]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D_A.Vᵀ D_A.V, hVAtV, Matrix.one_mul, ← Matrix.mul_assoc _ _ D_A.Vᵀ,
    Matrix.diagonal_mul_diagonal,
    show (Matrix.diagonal fun i : Fin n ↦ (hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2) *
        (hatSigma A i ^ 2 - sigma A b (Fin.last n) ^ 2)⁻¹) = 1 from by
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij <;> [subst hij; rfl]
      exact mul_inv_cancel₀ (sub_pos.mpr (pow_lt_pow_left₀ (hcond.trans_le
        (hatSigma_antitone A (Nat.le_sub_one_of_lt i.isLt))) (sigma_nonneg _ _ _)
        two_ne_zero)).ne',
    Matrix.one_mul, hVAVt]

private lemma spectralNorm_gram_sub_sq_inv {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    spectralNorm (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
        sigma A b (Fin.last n) ^ 2)⁻¹ := by
  obtain ⟨D_A, hDA⟩ := exists_isThinSVD hnm A
  have hVT : D_A.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
      simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V)
  rw [gram_sub_sq_inv_eq_thinSVD hnm hcond hDA, spectralNorm_mul_orthogonal hVT,
    spectralNorm_orthogonal_mul hDA.mem_orthogonalGroup_V]
  exact spectralNorm_diagonal_mono_nonneg (fun i ↦ (inv_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀
    (hcond.trans_le (hatSigma_antitone A (Nat.le_sub_one_of_lt i.isLt))) (sigma_nonneg _ _ _)
    two_ne_zero))).le) fun i j hij ↦ inv_anti₀ (sub_pos.mpr (pow_lt_pow_left₀
      (hcond.trans_le (hatSigma_antitone A (Nat.le_sub_one_of_lt j.isLt))) (sigma_nonneg _ _ _)
      two_ne_zero)) (sub_le_sub_right (pow_le_pow_left₀ (hatSigma_nonneg _ _)
        (hatSigma_antitone A hij) 2) _)

private lemma tlsJacobianMat_mul_transpose_self_eq_thinSVD_sub {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A) :
    let x := tlsSolution A b; let σ := sigma A b (Fin.last n)
    let P := Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let f : Fin n → ℝ := fun i ↦
      (1 + ‖x‖ ^ 2) * (hatSigma A i ^ 2 + σ ^ 2) / (hatSigma A i ^ 2 - σ ^ 2) ^ 2
    let w : Fin n → ℝ := P⁻¹ *ᵥ x.ofLp
    (∀ i, 0 < f i) ∧ Monotone f ∧
      tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ =
        D_A.V * Matrix.diagonal f * D_A.Vᵀ - (2 * σ ^ 2) • Matrix.vecMulVec w w := by
  intro x σ P f w
  have hr2 : ‖tlsResidual A b‖ ^ 2 = (1 + ‖x‖ ^ 2) * σ ^ 2 := by
    have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond; rw [eq_div_iff (by positivity)] at hsq
    change σ ^ 2 * (1 + ‖x‖ ^ 2) = ‖tlsResidual A b‖ ^ 2 at hsq; linarith
  have hden_pos : ∀ i : Fin n, 0 < hatSigma A i ^ 2 - σ ^ 2 := fun i ↦ sub_pos.mpr
    (pow_lt_pow_left₀ (hcond.trans_le (hatSigma_antitone A (Nat.le_sub_one_of_lt i.isLt)))
      (sigma_nonneg _ _ _) two_ne_zero)
  have hf_pos : ∀ i : Fin n, 0 < f i := fun i ↦ div_pos (mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ((sigma_nonneg _ _ _).trans_lt (hcond.trans_le
      (hatSigma_antitone A (Nat.le_sub_one_of_lt i.isLt))))) (sq_nonneg _)))
    (sq_pos_of_pos (hden_pos i))
  have hf_mono : Monotone f := fun i j hij ↦ by
    dsimp [f]
    have halg : ∀ u a : ℝ, u - a ≠ 0 → (u + a) / (u - a) ^ 2 = (u - a)⁻¹ + 2 * a * (u - a)⁻¹ ^ 2 :=
      fun u a hne ↦ by field_simp [hne]; ring
    rw [mul_div_assoc, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [halg _ _ (hden_pos i).ne', halg _ _ (hden_pos j).ne']
    have hinv := inv_anti₀ (hden_pos j) (sub_le_sub_right
      (pow_le_pow_left₀ (hatSigma_nonneg _ _) (hatSigma_antitone A hij) 2) _)
    nlinarith [sq_nonneg σ, pow_le_pow_left₀ (inv_pos.mpr (hden_pos i)).le hinv 2]
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp only [P, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]
  have hVAtV : D_A.Vᵀ * D_A.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hVAVt : D_A.V * D_A.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hmid : (‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖tlsResidual A b‖ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) =
      D_A.V * Matrix.diagonal (fun i : Fin n ↦ (1 + ‖x‖ ^ 2) * (hatSigma A i ^ 2 + σ ^ 2)) *
        D_A.Vᵀ := by
    rw [gram_eq_thinSVD hmn.le hDA, hr2]; ext i j
    have h1 := congrArg ((1 + ‖x‖ ^ 2) * σ ^ 2 * ·) (congrFun (congrFun hVAVt i) j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.mul_sum] at h1 ⊢
    rw [← h1, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hM : P⁻¹ * ((‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖tlsResidual A b‖ ^ 2 • 1) * P⁻¹ =
      D_A.V * Matrix.diagonal f * D_A.Vᵀ := by
    rw [hmid, gram_sub_sq_inv_eq_thinSVD hmn.le hcond hDA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D_A.Vᵀ D_A.V, hVAtV, Matrix.one_mul, ← Matrix.mul_assoc D_A.Vᵀ D_A.V,
      hVAtV, Matrix.one_mul, ← Matrix.mul_assoc _ _ D_A.Vᵀ, Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc _ _ D_A.Vᵀ, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; simp only [Matrix.diagonal_apply, f]; split_ifs with hij
    · have hne : hatSigma A i ^ 2 - σ ^ 2 ≠ 0 := (hden_pos i).ne'
      dsimp only [σ] at hne ⊢; field_simp [hne]
    · rfl
  have hW : P⁻¹ * Matrix.vecMulVec x.ofLp x.ofLp * P⁻¹ = Matrix.vecMulVec w w := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, w, Matrix.mulVec, dotProduct]
    have hrow : ∀ k : Fin n, (∑ l : Fin n, P⁻¹ i l * (x.ofLp l * x.ofLp k)) * P⁻¹ k j =
        (∑ l : Fin n, P⁻¹ i l * x.ofLp l) * (P⁻¹ j k * x.ofLp k) := fun k ↦ by
      have hPk := congrFun (congrFun hPinv_symm k) j; rw [Matrix.transpose_apply] at hPk
      rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hPk]; ring
    simp_rw [hrow, ← Finset.mul_sum]
  refine ⟨hf_pos, hf_mono, ?_⟩; rw [tlsJacobianMat_mul_transpose_self_eq hmn hpos hcond]
  change P⁻¹ * ((‖x‖ ^ 2 + 1) • (Aᵀ * A) + ‖tlsResidual A b‖ ^ 2 • 1 -
    (2 * σ ^ 2) • Matrix.vecMulVec x.ofLp x.ofLp) * P⁻¹ = _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hM, hW]

end Helpers

/-! ### 2. Few-Singular-Value Bounds and Baboulin–Gratton Comparison -/

section FewSingularBounds1

/-- Few-singular-value lower bound $\underline{\kappa}_1$ using $\hat{\sigma}_{n-1}$ and
$\sigma_{n+1}$ ($n \ge 2$). -/
noncomputable def fewSingularLower₁ {m n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
      Real.sqrt (hatSigma A ⟨n - 2, by omega⟩ ^ 2 + sigma A b (Fin.last n) ^ 2) /
    (hatSigma A ⟨n - 2, by omega⟩ ^ 2 - sigma A b (Fin.last n) ^ 2)
theorem fewSingularLower₁_def {m n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularLower₁ hn A b =
      Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
        Real.sqrt (hatSigma A ⟨n - 2, by omega⟩ ^ 2 + sigma A b (Fin.last n) ^ 2) /
      (hatSigma A ⟨n - 2, by omega⟩ ^ 2 - sigma A b (Fin.last n) ^ 2) := rfl
theorem fewSingularLower₁_nonneg {m n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ fewSingularLower₁ hn A b := by
  let _ : NeZero n := ⟨by omega⟩
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sub_nonneg.mpr
    (pow_le_pow_left₀ (sigma_nonneg _ _ _) ((sigma_last_le_hatSigma_pred A b).trans
      (hatSigma_antitone A (Fin.mk_le_mk.mpr (by omega)))) 2))
theorem fewSingularLower₁_pos {m n : ℕ} [NeZero n] (hn : 2 ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < fewSingularLower₁ hn A b := by
  have hlt := hcond.trans_le (hatSigma_antitone A (Fin.mk_le_mk.mpr (by omega) :
    (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩))
  rw [fewSingularLower₁_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ((sigma_nonneg _ _ _).trans_lt hlt)) (sq_nonneg _))))
    (sub_pos.mpr (pow_lt_pow_left₀ hlt (sigma_nonneg _ _ _) two_ne_zero))

/-- Few-singular-value upper bound $\bar{\kappa}_1$ using $\hat{\sigma}_n$ and $\sigma_{n+1}$. -/
noncomputable def fewSingularUpper₁ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
      Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 +
        sigma A b (Fin.last n) ^ 2) /
    (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 - sigma A b (Fin.last n) ^ 2)
theorem fewSingularUpper₁_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularUpper₁ A b =
      Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
        Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 +
          sigma A b (Fin.last n) ^ 2) /
      (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
        sigma A b (Fin.last n) ^ 2) := rfl
theorem fewSingularUpper₁_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ fewSingularUpper₁ A b :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (sub_nonneg.mpr (pow_le_pow_left₀ (sigma_nonneg _ _ _) (sigma_last_le_hatSigma_pred A b) 2))
theorem fewSingularUpper₁_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < fewSingularUpper₁ A b :=
  div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ((sigma_nonneg _ _ _).trans_lt hcond))
      (sq_nonneg _)))) (sub_pos.mpr (pow_lt_pow_left₀ hcond (sigma_nonneg _ _ _) two_ne_zero))

/-- **Few-singular-value upper bound on $\kappa_g(A, b)$**: under $n < m$ and
$0 < \sigma_{n+1} < \hat{\sigma}_n$, $\kappa_g(A, b) \le \bar{\kappa}_1$. -/
theorem riceAbsCond_le_fewSingularUpper₁ {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ fewSingularUpper₁ A b := by
  obtain ⟨D_A, hDA⟩ := exists_isThinSVD hmn.le A
  obtain ⟨hf_pos, hf_mono, hKKT⟩ :=
    tlsJacobianMat_mul_transpose_self_eq_thinSVD_sub hmn hpos hcond hDA
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let x := tlsSolution A b; let σ := sigma A b (Fin.last n)
  let P := Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let f : Fin n → ℝ := fun i ↦
    (1 + ‖x‖ ^ 2) * (hatSigma A i ^ 2 + σ ^ 2) / (hatSigma A i ^ 2 - σ ^ 2) ^ 2
  let w : Fin n → ℝ := P⁻¹ *ᵥ x.ofLp
  have hsqrt_last : Real.sqrt (f lastIdx) = fewSingularUpper₁ A b := by
    have hden_pos := sub_pos.mpr (pow_lt_pow_left₀ hcond (sigma_nonneg _ _ _) two_ne_zero)
    rw [fewSingularUpper₁_def]; dsimp only [f]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hden_pos.le]
  rw [riceAbsCond_tlsMap hmn hpos hcond, ← spectralNorm_transpose, ← hsqrt_last, spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y ↦ ?_
  have hww_nonneg : 0 ≤ (2 * σ ^ 2) * (y.ofLp ⬝ᵥ (Matrix.vecMulVec w w *ᵥ y.ofLp)) := by
    rw [dotProduct_vecMulVec_self]; positivity
  have hMy_le : y.ofLp ⬝ᵥ ((D_A.V * Matrix.diagonal f * D_A.Vᵀ) *ᵥ y.ofLp) ≤
      f lastIdx * ‖y‖ ^ 2 := by
    let z : Fin n → ℝ := D_A.Vᵀ *ᵥ y.ofLp
    have hVVT : D_A.V * D_A.Vᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
    rw [show y.ofLp ⬝ᵥ ((D_A.V * Matrix.diagonal f * D_A.Vᵀ) *ᵥ y.ofLp) =
        ∑ i : Fin n, f i * z i ^ 2 from by
      rw [dotProduct_mul_diagonal_mul_transpose_mulVec]
      simp only [z, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ‖y‖ ^ 2 = z ⬝ᵥ z from by
        rw [euclideanSpace_norm_sq_eq_dotProduct,
          ← dotProduct_mul_mulVec D_A.V D_A.Vᵀ y.ofLp y.ofLp, hVVT, Matrix.one_mulVec]]
    calc ∑ i : Fin n, f i * z i ^ 2
        ≤ ∑ i : Fin n, f lastIdx * z i ^ 2 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hf_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)))
            (sq_nonneg _)
      _ = f lastIdx * (z ⬝ᵥ z) := by rw [← Finset.mul_sum]; simp [dotProduct, sq]
  have hle_sq : ‖(tlsJacobianMat A b)ᵀ.toEuclideanLin y‖ ^ 2 ≤
      (Real.sqrt (f lastIdx) * ‖y‖) ^ 2 := by
    rw [norm_sq_transpose_toEuclideanLin, hKKT, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_pow, Real.sq_sqrt (hf_pos lastIdx).le]
    exact (sub_le_self _ hww_nonneg).trans hMy_le
  exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))

/-- **Few-singular-value lower and upper bounds on $\kappa_g(A, b)$**: for $2 \le n < m$ and
$0 < \sigma_{n+1} < \hat{\sigma}_n$, $\underline{\kappa}_1 \le \kappa_g(A, b) \le
\bar{\kappa}_1$. -/
theorem fewSingular_cond_bounds {m n : ℕ} [NeZero n] (hn : 2 ≤ n) (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    fewSingularLower₁ hn A b ≤ riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ fewSingularUpper₁ A b := by
  refine ⟨?_, riceAbsCond_le_fewSingularUpper₁ hmn hpos hcond⟩
  obtain ⟨D_A, hDA⟩ := exists_isThinSVD hmn.le A
  obtain ⟨_, hf_mono, hKKT⟩ :=
    tlsJacobianMat_mul_transpose_self_eq_thinSVD_sub hmn hpos hcond hDA
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hi₀₁ : i₀ < i₁ := by simp [i₀, i₁]; omega
  let x := tlsSolution A b; let σ := sigma A b (Fin.last n)
  let P := Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let f : Fin n → ℝ := fun i ↦
    (1 + ‖x‖ ^ 2) * (hatSigma A i ^ 2 + σ ^ 2) / (hatSigma A i ^ 2 - σ ^ 2) ^ 2
  let w : Fin n → ℝ := P⁻¹ *ᵥ x.ofLp
  let u₀ : Fin n → ℝ := fun j ↦ D_A.V j i₀; let u₁ : Fin n → ℝ := fun j ↦ D_A.V j i₁
  let c₀ : ℝ := if w ⬝ᵥ u₁ = 0 then 0 else w ⬝ᵥ u₁
  let c₁ : ℝ := if w ⬝ᵥ u₁ = 0 then 1 else -(w ⬝ᵥ u₀)
  have hc_orth : c₀ * (w ⬝ᵥ u₀) + c₁ * (w ⬝ᵥ u₁) = 0 := by
    dsimp [c₀, c₁]; split_ifs with h <;> [rw [h]; skip] <;> ring
  have hc_pos : 0 < c₀ ^ 2 + c₁ ^ 2 := by dsimp [c₀, c₁]; split_ifs <;> positivity
  let y : Fin n → ℝ := c₀ • u₀ + c₁ • u₁; let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hu00 : u₀ ⬝ᵥ u₀ = 1 := by simpa only [u₀, ↓reduceIte] using hDA.1.dotProduct_col_V i₀ i₀
  have hu11 : u₁ ⬝ᵥ u₁ = 1 := by simpa only [u₁, ↓reduceIte] using hDA.1.dotProduct_col_V i₁ i₁
  have hu01 : u₀ ⬝ᵥ u₁ = 0 := by
    simpa only [u₀, u₁, hi₀₁.ne, ↓reduceIte] using hDA.1.dotProduct_col_V i₀ i₁
  have hy_norm : ‖yE‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
    rw [euclideanSpace_norm_sq_eq_dotProduct]; change y ⬝ᵥ y = c₀ ^ 2 + c₁ ^ 2
    simp only [y, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu00, hu01, (dotProduct_comm u₁ u₀).trans hu01, hu11]; ring
  have hww_zero : y ⬝ᵥ (Matrix.vecMulVec w w *ᵥ y) = 0 := by
    have hwy : w ⬝ᵥ y = 0 := by
      dsimp only [y]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]; linarith [hc_orth]
    rw [dotProduct_vecMulVec_self, hwy, zero_pow two_ne_zero]
  have hVu : ∀ idx : Fin n, D_A.Vᵀ *ᵥ (fun j ↦ D_A.V j idx) = Pi.single idx 1 := fun idx ↦ by
    ext k; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, eq_comm]
    simpa only [dotProduct, eq_comm] using hDA.1.dotProduct_col_V k idx
  let u : Fin n → ℝ := c₀ • Pi.single i₀ 1 + c₁ • Pi.single i₁ 1
  have hMy : y ⬝ᵥ ((D_A.V * Matrix.diagonal f * D_A.Vᵀ) *ᵥ y) = c₀ ^ 2 * f i₀ + c₁ ^ 2 * f i₁ := by
    rw [dotProduct_mul_diagonal_mul_transpose_mulVec, show D_A.Vᵀ *ᵥ y = u from by
      dsimp only [y, u]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hVu i₀, hVu i₁]]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    simp_rw [show ∀ k : Fin n, u k * (f k * u k) = u k ^ 2 * f k from fun _ ↦ by ring,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.ne', Finset.mem_univ i₁⟩)]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_erase] at hk; simp [u, hk.1, hk.2.1], add_zero]
    simp [u, hi₀₁.ne, hi₀₁.ne']
  have hKT_sq : f i₀ * ‖yE‖ ^ 2 ≤ ‖(tlsJacobianMat A b)ᵀ.toEuclideanLin yE‖ ^ 2 := by
    rw [norm_sq_transpose_toEuclideanLin]
    change f i₀ * ‖yE‖ ^ 2 ≤ y ⬝ᵥ ((tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) *ᵥ y)
    rw [hKKT, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hww_zero, mul_zero, sub_zero, hMy, hy_norm]
    nlinarith [hf_mono hi₀₁.le, sq_nonneg c₁]
  have hnorm_le : ‖(tlsJacobianMat A b)ᵀ.toEuclideanLin yE‖ ^ 2 ≤
      spectralNorm (tlsJacobianMat A b) ^ 2 * ‖yE‖ ^ 2 := by
    have h1 := norm_toEuclideanLin_le_spectralNorm (tlsJacobianMat A b)ᵀ yE
    rw [spectralNorm_transpose] at h1
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
  have hf_le_spec : f i₀ ≤ spectralNorm (tlsJacobianMat A b) ^ 2 :=
    le_of_mul_le_mul_right (hKT_sq.trans hnorm_le) (hy_norm ▸ hc_pos)
  have hsqrt_i₀ : Real.sqrt (f i₀) = fewSingularLower₁ hn A b := by
    have hden_pos := sub_pos.mpr (pow_lt_pow_left₀
      (hcond.trans_le (hatSigma_antitone A hi₀₁.le)) (sigma_nonneg _ _ _) two_ne_zero)
    rw [fewSingularLower₁_def]; dsimp only [f]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hden_pos.le]
  rw [riceAbsCond_tlsMap hmn hpos hcond, ← hsqrt_i₀]
  exact (Real.sqrt_le_sqrt hf_le_spec).trans_eq (Real.sqrt_sq (spectralNorm_nonneg _))

/-- Baboulin–Gratton upper bound
$\frac{\sqrt{1 + \|x\|^2} \sqrt{\sigma_1^2 + \sigma_{n+1}^2}}{\hat{\sigma}_n^2 - \sigma_{n+1}^2}$
on $\kappa_g(A, b)$. -/
noncomputable def baboulinUpperBound {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
      Real.sqrt (sigma A b 0 ^ 2 + sigma A b (Fin.last n) ^ 2) /
    (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 - sigma A b (Fin.last n) ^ 2)
theorem baboulinUpperBound_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : baboulinUpperBound A b =
      Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) *
        Real.sqrt (sigma A b 0 ^ 2 + sigma A b (Fin.last n) ^ 2) /
      (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
        sigma A b (Fin.last n) ^ 2) := rfl

/-- Sharpness comparison against the Baboulin–Gratton bound:
$\bar{\kappa}_1 \le \mathrm{baboulinUpperBound}(A, b)$. -/
theorem fewSingularUpper₁_le_baboulinUpperBound {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    fewSingularUpper₁ A b ≤ baboulinUpperBound A b := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hle : hatSigma A lastIdx ≤ sigma A b 0 :=
    (hatSigma_antitone A (Fin.zero_le lastIdx)).trans
      (by simpa using hatSigma_le_sigma_castSucc A b 0)
  rw [fewSingularUpper₁_def, baboulinUpperBound_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ (hatSigma_nonneg _ _) hle 2) le_rfl)) (Real.sqrt_nonneg _))
    (sub_nonneg.mpr (pow_le_pow_left₀ (sigma_nonneg _ _ _) (sigma_last_le_hatSigma_pred A b) 2))

end FewSingularBounds1

/-! ### 3. Improved Lower Bound and Remarks 1–2 -/

section ImprovedLowerBound

/-- Improved few-singular-value lower bound
$\underline{\kappa}_2 = \frac{\sqrt{1 + \|x\|^2}}{\sqrt{\hat{\sigma}_n^2 - \sigma_{n+1}^2}}$. -/
noncomputable def fewSingularLower₂ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) /
    Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
      sigma A b (Fin.last n) ^ 2)
theorem fewSingularLower₂_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularLower₂ A b = Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) /
      Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
        sigma A b (Fin.last n) ^ 2) := rfl
/-- Nonnegativity of `fewSingularLower₂ A b`. -/
theorem fewSingularLower₂_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ fewSingularLower₂ A b := by
  rw [fewSingularLower₂_def]; positivity
theorem fewSingularLower₂_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < fewSingularLower₂ A b := div_pos (Real.sqrt_pos.mpr (by positivity))
  (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hcond (sigma_nonneg _ _ _) two_ne_zero)))

/-- **Improved lower and upper few-singular-value bounds on $\kappa_g(A, b)$**: under
$n < m$ and $0 < \sigma_{n+1} < \hat{\sigma}_n$,
$\underline{\kappa}_2 \le \kappa_g(A, b) \le \bar{\kappa}_1$. -/
theorem improved_lower_cond_bounds {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    fewSingularLower₂ A b ≤ riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ fewSingularUpper₁ A b := by
  refine ⟨?_, riceAbsCond_le_fewSingularUpper₁ hmn hpos hcond⟩
  obtain ⟨D_A, hDA⟩ := exists_isThinSVD hmn.le A
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let x := tlsSolution A b; let σ := sigma A b (Fin.last n)
  let P := Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let Q := (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp
  let v : Fin n → ℝ := fun j ↦ D_A.V j lastIdx; let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hv_dot : v ⬝ᵥ v = 1 := by
    simpa only [v, ↓reduceIte] using hDA.1.dotProduct_col_V lastIdx lastIdx
  have hv_norm : ‖vE‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [euclideanSpace_norm_sq_eq_dotProduct, one_pow]; exact hv_dot)
  have hPinv_symm : P⁻¹ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]; simp only [P, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]
  have hP_det : IsUnit P.det := P.isUnit_iff_isUnit_det.mp (isUnit_gram_sub_sq_sigma_last hcond)
  have hden_pos := sub_pos.mpr (pow_lt_pow_left₀ hcond (sigma_nonneg _ _ _) two_ne_zero)
  have hPinv_v : P⁻¹ *ᵥ v = (hatSigma A lastIdx ^ 2 - σ ^ 2)⁻¹ • v := by
    have hPv : P *ᵥ v = (hatSigma A lastIdx ^ 2 - σ ^ 2) • v := by
      rw [show P = Aᵀ * A - (σ ^ 2) • 1 from rfl, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, show (Aᵀ * A) *ᵥ v = (hatSigma A lastIdx ^ 2) • v from by
          rw [← hDA.s_eq_hatSigma hmn.le lastIdx]
          exact hDA.1.transpose_mul_self_mulVec_col_V lastIdx, sub_smul]
    have h1 := congrArg ((hatSigma A lastIdx ^ 2 - σ ^ 2)⁻¹ • ·) (congrArg (P⁻¹ *ᵥ ·) hPv)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hden_pos.ne', one_smul] at h1; exact h1.symm
  have hPQP_nonneg : 0 ≤ (2 * σ ^ 2) * (v ⬝ᵥ ((P⁻¹ * Q * P⁻¹) *ᵥ v)) := by
    rw [Matrix.mul_assoc, dotProduct_mul_mulVec, hPinv_symm, ← Matrix.mulVec_mulVec]
    exact mul_nonneg (by positivity) (by simpa only [star_trivial] using
      (posDef_one_sub_inv_mul_vecMulVec x).posSemidef.dotProduct_mulVec_nonneg _)
  have hKKT := congrArg (fun M ↦ v ⬝ᵥ (M *ᵥ v))
    (inv_mul_tlsJacobianMat_mul_transpose_self_eq hmn hpos hcond)
  have hray_ge : (hatSigma A lastIdx ^ 2 - σ ^ 2)⁻¹ ≤
      (‖x‖ ^ 2 + 1)⁻¹ * (v ⬝ᵥ ((tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) *ᵥ v)) := by
    dsimp only at hKKT; rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hKKT
    rw [hKKT, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change (hatSigma A lastIdx ^ 2 - σ ^ 2)⁻¹ ≤ v ⬝ᵥ (P⁻¹ *ᵥ v) +
      (2 * σ ^ 2) * (v ⬝ᵥ ((P⁻¹ * Q * P⁻¹) *ᵥ v))
    rw [hPinv_v, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]; linarith [hPQP_nonneg]
  have hnorm_le : ‖(tlsJacobianMat A b)ᵀ.toEuclideanLin vE‖ ^ 2 ≤
      spectralNorm (tlsJacobianMat A b) ^ 2 := by
    have h1 := norm_toEuclideanLin_le_spectralNorm (tlsJacobianMat A b)ᵀ vE
    rw [spectralNorm_transpose, hv_norm, mul_one] at h1; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq_le : (1 + ‖x‖ ^ 2) / (hatSigma A lastIdx ^ 2 - σ ^ 2) ≤
      spectralNorm (tlsJacobianMat A b) ^ 2 := by
    have hden1 : 0 < ‖x‖ ^ 2 + 1 := by positivity
    have hray_le :
        (‖x‖ ^ 2 + 1)⁻¹ * (v ⬝ᵥ ((tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) *ᵥ v)) ≤
          (‖x‖ ^ 2 + 1)⁻¹ * spectralNorm (tlsJacobianMat A b) ^ 2 := by
      change (‖x‖ ^ 2 + 1)⁻¹ *
          (vE.ofLp ⬝ᵥ ((tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) *ᵥ vE.ofLp)) ≤ _
      rw [← norm_sq_transpose_toEuclideanLin (tlsJacobianMat A b) vE]
      exact mul_le_mul_of_nonneg_left hnorm_le (inv_pos.mpr hden1).le
    have h1 := mul_le_mul_of_nonneg_left (hray_ge.trans hray_le) hden1.le
    rw [← mul_assoc, mul_inv_cancel₀ hden1.ne', one_mul] at h1
    simpa only [div_eq_mul_inv, add_comm 1 (‖x‖ ^ 2)] using h1
  rw [riceAbsCond_tlsMap hmn hpos hcond, fewSingularLower₂_def, ← Real.sqrt_div (by positivity)]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (spectralNorm_nonneg _))

/-- Strict dominance $\underline{\kappa}_1 < \underline{\kappa}_2$ under the gap condition
$\hat{\sigma}_{n-1} \ge \sigma_{n+1} + \sqrt{\hat{\sigma}_n^2 - \sigma_{n+1}^2}$ when
$\sigma_{n+1} > 0$. -/
theorem fewSingularLower₁_lt_fewSingularLower₂ {m n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hgap : sigma A b (Fin.last n) +
        Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
          sigma A b (Fin.last n) ^ 2) ≤
      hatSigma A ⟨n - 2, by omega⟩) :
    fewSingularLower₁ hn A b < fewSingularLower₂ A b := by
  let a := hatSigma A ⟨n - 2, by omega⟩
  let s := hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let σ := sigma A b (Fin.last n)
  have hs_sub_pos : 0 < s ^ 2 - σ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hcond hpos.le two_ne_zero)
  have ha_gt : σ < a := lt_of_lt_of_le (by linarith [Real.sqrt_pos.mpr hs_sub_pos]) hgap
  have h1 : Real.sqrt (a ^ 2 + σ ^ 2) / (a ^ 2 - σ ^ 2) < 1 / (a - σ) := by
    have hsq : Real.sqrt (a ^ 2 + σ ^ 2) < a + σ :=
      (Real.sqrt_lt' (by linarith)).mpr (by nlinarith [hpos, ha_gt])
    rw [show a ^ 2 - σ ^ 2 = (a - σ) * (a + σ) from by ring,
      div_lt_div_iff₀ (mul_pos (sub_pos.mpr ha_gt) (by linarith)) (sub_pos.mpr ha_gt)]
    nlinarith [sub_pos.mpr ha_gt]
  rw [fewSingularLower₁_def, fewSingularLower₂_def, mul_div_assoc,
    div_eq_mul_one_div (Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2))]
  exact mul_lt_mul_of_pos_left (h1.trans_le (one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr hs_sub_pos) (by linarith [hgap]))) (Real.sqrt_pos.mpr (by positivity))

/-- **Dominance of $\underline{\kappa}_2$ over $\underline{\kappa}_1$**: when $n \ge 2$,
$\sigma_{n+1} < \hat{\sigma}_n$, and $\hat{\sigma}_{n-1} \ge \sigma_{n+1} +
\sqrt{\hat{\sigma}_n^2 - \sigma_{n+1}^2}$, we have $\underline{\kappa}_1 \le
\underline{\kappa}_2$. -/
theorem fewSingularLower₁_le_fewSingularLower₂ {m n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hgap : sigma A b (Fin.last n) +
        Real.sqrt (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
          sigma A b (Fin.last n) ^ 2) ≤
      hatSigma A ⟨n - 2, by omega⟩) :
    fewSingularLower₁ hn A b ≤ fewSingularLower₂ A b := by
  let a := hatSigma A ⟨n - 2, by omega⟩
  let s := hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let σ := sigma A b (Fin.last n)
  have hs_sub_pos : 0 < s ^ 2 - σ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hcond (sigma_nonneg _ _ _) two_ne_zero)
  have hσ_nn : 0 ≤ σ := sigma_nonneg _ _ _
  have ha_gt : σ < a := lt_of_lt_of_le (by linarith [Real.sqrt_pos.mpr hs_sub_pos]) hgap
  have h1 : Real.sqrt (a ^ 2 + σ ^ 2) / (a ^ 2 - σ ^ 2) ≤ 1 / (a - σ) := by
    have hsq : Real.sqrt (a ^ 2 + σ ^ 2) ≤ a + σ :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    rw [show a ^ 2 - σ ^ 2 = (a - σ) * (a + σ) from by ring,
      div_le_div_iff₀ (mul_pos (sub_pos.mpr ha_gt) (by linarith)) (sub_pos.mpr ha_gt)]
    nlinarith [sub_pos.mpr ha_gt]
  rw [fewSingularLower₁_def, fewSingularLower₂_def, mul_div_assoc,
    div_eq_mul_one_div (Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2))]
  exact mul_le_mul_of_nonneg_left (h1.trans (one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr hs_sub_pos) (by linarith [hgap]))) (Real.sqrt_nonneg _)

/-- **Sufficient condition $\hat{\sigma}_{n-1} \ge 2\hat{\sigma}_n$** for
$\underline{\kappa}_1 \le \underline{\kappa}_2$. -/
theorem fewSingularLower₁_le_fewSingularLower₂_of_two_mul {m n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (htwo : 2 * hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤
      hatSigma A ⟨n - 2, by omega⟩) :
    fewSingularLower₁ hn A b ≤ fewSingularLower₂ A b := by
  let s := hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let σ := sigma A b (Fin.last n)
  have hs_nn : 0 ≤ s := hatSigma_nonneg A _
  have hσ_nn : 0 ≤ σ := sigma_nonneg A b (Fin.last n)
  have hsq : (σ + Real.sqrt (s ^ 2 - σ ^ 2)) ^ 2 ≤ (2 * s) ^ 2 := by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hσ_nn hcond.le 2)),
      sq_nonneg (σ - Real.sqrt (s ^ 2 - σ ^ 2)), sq_nonneg s]
  have hgap : σ + Real.sqrt (s ^ 2 - σ ^ 2) ≤ hatSigma A ⟨n - 2, by omega⟩ :=
    ((sq_le_sq₀ (add_nonneg hσ_nn (Real.sqrt_nonneg _)) (by linarith)).mp hsq).trans htwo
  exact fewSingularLower₁_le_fewSingularLower₂ hn hcond hgap

/-- **Ratio identities and compatibility characterization** between $\bar{\kappa}_1$ and
$\underline{\kappa}_2$. -/
theorem fewSingularUpper₁_div_fewSingularLower₂ {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    let sₙ := hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let σ := sigma A b (Fin.last n); let r₀ := σ / sₙ
    fewSingularUpper₁ A b / fewSingularLower₂ A b =
        Real.sqrt (sₙ ^ 2 + σ ^ 2) / Real.sqrt (sₙ ^ 2 - σ ^ 2) ∧
      fewSingularUpper₁ A b / fewSingularLower₂ A b =
        Real.sqrt ((1 + r₀ ^ 2) / (1 - r₀ ^ 2)) ∧
      (0 < σ → 1 < fewSingularUpper₁ A b / fewSingularLower₂ A b) ∧
      (σ = 0 ↔ fewSingularUpper₁ A b = fewSingularLower₂ A b) ∧
      (n < m → σ = 0 → b ∈ LinearMap.range A.toEuclideanLin ∧ tlsResidual A b = 0) := by
  intro sₙ σ r₀
  have hσ_nn : 0 ≤ σ := sigma_nonneg _ _ _; have hs_pos : 0 < sₙ := hσ_nn.trans_lt hcond
  have hden_pos : 0 < sₙ ^ 2 - σ ^ 2 := sub_pos.mpr (pow_lt_pow_left₀ hcond hσ_nn two_ne_zero)
  have hratio1 : fewSingularUpper₁ A b / fewSingularLower₂ A b =
      Real.sqrt (sₙ ^ 2 + σ ^ 2) / Real.sqrt (sₙ ^ 2 - σ ^ 2) := by
    rw [fewSingularUpper₁_def, fewSingularLower₂_def]
    change (Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) * Real.sqrt (sₙ ^ 2 + σ ^ 2)) / (sₙ ^ 2 - σ ^ 2) /
        (Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) / Real.sqrt (sₙ ^ 2 - σ ^ 2)) = _
    field_simp [hden_pos.ne', (Real.sqrt_pos.mpr hden_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖tlsSolution A b‖ ^ 2)).ne']
    exact Real.sq_sqrt hden_pos.le
  have hratio2 : fewSingularUpper₁ A b / fewSingularLower₂ A b =
      Real.sqrt ((1 + r₀ ^ 2) / (1 - r₀ ^ 2)) := by
    rw [hratio1, ← Real.sqrt_div (by positivity)]; congr 1; dsimp only [r₀]; field_simp [hs_pos.ne']
  have hgt1 : 0 < σ → 1 < fewSingularUpper₁ A b / fewSingularLower₂ A b := fun _ ↦ by
    rw [hratio1, one_lt_div (Real.sqrt_pos.mpr hden_pos)]
    exact Real.sqrt_lt_sqrt hden_pos.le (by nlinarith)
  have heq_iff : σ = 0 ↔ fewSingularUpper₁ A b = fewSingularLower₂ A b := by
    refine ⟨fun h0 ↦ (div_eq_one_iff_eq (fewSingularLower₂_pos hcond).ne').mp
        (by rw [hratio2]; simp [r₀, h0]), fun heq ↦ by_contra fun hne ↦ ?_⟩
    have h1 := hgt1 (lt_of_le_of_ne hσ_nn (Ne.symm hne))
    rw [heq, div_self (fewSingularLower₂_pos hcond).ne'] at h1; exact lt_irrefl 1 h1
  refine ⟨hratio1, hratio2, hgt1, heq_iff, fun hmn h0 ↦
    ⟨(sigma_last_eq_zero_iff_mem_range hmn hs_pos).mp h0, ?_⟩⟩
  have hsq := sq_sigma_last_eq_norm_sq_div hmn hcond
  change σ ^ 2 = ‖tlsResidual A b‖ ^ 2 / (1 + ‖tlsSolution A b‖ ^ 2) at hsq
  rw [h0, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at hsq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq.resolve_right (by positivity)))

end ImprovedLowerBound

/-! ### 4. Sharp Few-Singular-Value Upper Bound and Relative Condition Bounds -/

section SharpFewSingularBounds

/-- Sharp few-singular-value upper bound
$\bar{\kappa}_2 = \sqrt{\frac{1 + 31\rho^2}{1 - \rho^2}} \underline{\kappa}_2$,
where $\rho = \sigma_{n+1} / \sigma_n$. -/
noncomputable def fewSingularUpper₂ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let ρ := sigma A b (Fin.last n) /
    sigma A b ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans (Nat.lt_succ_self n)⟩
  Real.sqrt ((1 + 31 * ρ ^ 2) / (1 - ρ ^ 2)) * fewSingularLower₂ A b
theorem fewSingularUpper₂_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularUpper₂ A b =
      let ρ := sigma A b (Fin.last n) /
        sigma A b ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans (Nat.lt_succ_self n)⟩
      Real.sqrt ((1 + 31 * ρ ^ 2) / (1 - ρ ^ 2)) * fewSingularLower₂ A b := rfl
theorem fewSingularUpper₂_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ fewSingularUpper₂ A b :=
  mul_nonneg (Real.sqrt_nonneg _) (fewSingularLower₂_nonneg A b)
theorem fewSingularUpper₂_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) < hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < fewSingularUpper₂ A b := by
  have hlt_n := sigma_last_lt_sigma_pred_of_lt_hatSigma hcond
  have hσₙ_pos : 0 < sigma A b ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans
      (Nat.lt_succ_self n)⟩ := (sigma_nonneg _ _ _).trans_lt hlt_n
  have hρ_nn := div_nonneg (sigma_nonneg A b (Fin.last n)) hσₙ_pos.le
  have hρ_lt := (div_lt_one hσₙ_pos).mpr hlt_n
  rw [fewSingularUpper₂_def]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (by positivity) (sub_pos.mpr (by nlinarith))))
    (fewSingularLower₂_pos hcond)

/-- **Sharp few-singular-value bounds on $\kappa_g(A, b)$**: under $n < m$,
$0 < \sigma_{n+1} < \hat{\sigma}_n$, and $\alpha \le \frac{1}{2}$,
$\underline{\kappa}_2 \le \kappa_g(A, b) < \bar{\kappa}_2$. -/
theorem sharp_fewSingular_cond_bounds {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (halpha : tlsAlpha A b ≤ 1 / 2) :
    fewSingularLower₂ A b ≤ riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) < fewSingularUpper₂ A b := by
  refine ⟨(improved_lower_cond_bounds hmn hpos hcond).1, ?_⟩
  have hx_ne : tlsSolution A b ≠ 0 := (tlsAlpha_lt_one_iff A b).mp (halpha.trans_lt (by norm_num))
  obtain ⟨D_Ab, hD_Ab⟩ := exists_isThinSVD (Nat.succ_le_of_lt hmn) (augMat A b)
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let x := tlsSolution A b; let σ := sigma A b (Fin.last n); let σₙ := sigma A b lastIdx.castSucc
  let V₁₁ := svdV11 D_Ab.V; let P := Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := fun i ↦ σ / (sigma A b i.castSucc ^ 2 - σ ^ 2)
  let t : Fin n → ℝ := fun i ↦ 1 / Real.sqrt (sigma A b i.castSucc ^ 2 - σ ^ 2)
  let D := Matrix.diagonal d; let T := Matrix.diagonal t
  let E : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • ((V₁₁⁻¹ᵀ * D) * (V₁₁⁻¹ᵀ * D)ᵀ)
  have hsub_pos : ∀ i : Fin n, 0 < sigma A b i.castSucc ^ 2 - σ ^ 2 := fun i ↦ sub_pos.mpr
    (pow_lt_pow_left₀ (sigma_last_lt_sigma_castSucc hcond i) (sigma_nonneg _ _ _) two_ne_zero)
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ div_pos hpos (hsub_pos i)
  have ht_pos : ∀ i : Fin n, 0 < t i := fun i ↦ div_pos one_pos (Real.sqrt_pos.mpr (hsub_pos i))
  have hsub_anti : ∀ {i j : Fin n}, i ≤ j →
      sigma A b j.castSucc ^ 2 - σ ^ 2 ≤ sigma A b i.castSucc ^ 2 - σ ^ 2 := fun hij ↦
    sub_le_sub_right (pow_le_pow_left₀ (sigma_nonneg _ _ _)
      (sigma_antitone A b (Fin.castSucc_le_castSucc_iff.mpr hij)) 2) _
  have hd_mono : Monotone d := fun _ _ hij ↦
    div_le_div_of_nonneg_left hpos.le (hsub_pos _) (hsub_anti hij)
  have ht_mono : Monotone t := fun _ _ hij ↦
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (hsub_pos _)) (Real.sqrt_le_sqrt (hsub_anti hij))
  let Λ := Matrix.diagonal fun i : Fin n ↦ sigma A b i.castSucc ^ 2 - σ ^ 2
  have hV₁₁_det : IsUnit V₁₁.det := V₁₁.isUnit_iff_isUnit_det.mp (isUnit_svdV11 hmn hcond hD_Ab)
  have hV₁₁T_det : IsUnit V₁₁ᵀ.det := by simpa [Matrix.det_transpose] using hV₁₁_det
  have hΛ_inv : Λ⁻¹ = Matrix.diagonal fun i : Fin n ↦ (sigma A b i.castSucc ^ 2 - σ ^ 2)⁻¹ :=
    Matrix.inv_eq_right_inv <| by
      ext i j; simp only [Λ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij <;> [subst hij; rfl]; exact mul_inv_cancel₀ (hsub_pos _).ne'
  have hPinv_eq : P⁻¹ = V₁₁⁻¹ᵀ * Λ⁻¹ * V₁₁⁻¹ := by
    rw [show P = V₁₁ * Λ * V₁₁ᵀ from gram_sub_sq_sigma_last_eq_svdV11 hmn hD_Ab,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  have hPinv_fact : P⁻¹ = (V₁₁⁻¹ᵀ * T) * (V₁₁⁻¹ᵀ * T)ᵀ := by
    have hTT : T * T = Λ⁻¹ := by
      rw [Matrix.diagonal_mul_diagonal, hΛ_inv]; congr 1; funext i; dsimp only [t]
      rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul (hsub_pos i).le,
        Real.sqrt_mul_self (hsub_pos i).le, one_div]
    rw [hPinv_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      ← Matrix.mul_assoc (V₁₁⁻¹ᵀ * T) T V₁₁⁻¹, Matrix.mul_assoc V₁₁⁻¹ᵀ T T, hTT]
  have hE_eq : (2 * σ ^ 2) • (P⁻¹ * (1 - (1 + ‖x‖ ^ 2)⁻¹ • Matrix.vecMulVec x.ofLp x.ofLp) *
      P⁻¹) = E := by
    have hDD : D * D = (σ ^ 2) • (Λ⁻¹ * Λ⁻¹) := by
      rw [Matrix.diagonal_mul_diagonal, hΛ_inv, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, d]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp [hij]
    rw [one_sub_vecMulVec_eq_svdV11_mul_transpose hmn hcond hD_Ab]
    change (2 * σ ^ 2) • (P⁻¹ * (V₁₁ * V₁₁ᵀ) * P⁻¹) = _
    have hmid_inv : P⁻¹ * (V₁₁ * V₁₁ᵀ) * P⁻¹ = V₁₁⁻¹ᵀ * (Λ⁻¹ * Λ⁻¹) * V₁₁⁻¹ := by
      rw [hPinv_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V₁₁⁻¹ V₁₁, Matrix.nonsing_inv_mul V₁₁ hV₁₁_det, Matrix.one_mul,
        ← Matrix.mul_assoc V₁₁ᵀ V₁₁⁻¹ᵀ, Matrix.transpose_nonsing_inv,
        Matrix.mul_nonsing_inv V₁₁ᵀ hV₁₁T_det, Matrix.one_mul]
    rw [hmid_inv, show (2 * σ ^ 2) • (V₁₁⁻¹ᵀ * (Λ⁻¹ * Λ⁻¹) * V₁₁⁻¹) =
          (2 : ℝ) • (V₁₁⁻¹ᵀ * ((σ ^ 2) • (Λ⁻¹ * Λ⁻¹)) * V₁₁⁻¹) from by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul], ← hDD]
    simp only [E, D, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  have hKKT_split : (‖x‖ ^ 2 + 1)⁻¹ • (tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) = P⁻¹ + E := by
    have h := inv_mul_tlsJacobianMat_mul_transpose_self_eq hmn hpos hcond; dsimp only at h
    change (‖x‖ ^ 2 + 1)⁻¹ • (tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ) = P⁻¹ + E; rw [h, hE_eq]
  let β : Fin n → ℝ := fun j ↦ D_Ab.V (Fin.last n) j.castSucc; let α : ℝ := tlsAlpha A b
  have hb_d := svdNorm_diag_bounds_of_isThinSVD hmn hcond hx_ne hD_Ab hd_pos hd_mono
  have hb_t := svdNorm_diag_bounds_of_isThinSVD hmn hcond hx_ne hD_Ab ht_pos ht_mono
  have htight := sharpSVD_lt_four_mul (β := β) (s := t) (tlsAlpha_pos A b) halpha
    (sum_sq_last_row_V_castSucc_eq hmn hcond hD_Ab) ht_pos
  let kₙ : ℝ := σ / Real.sqrt (σₙ ^ 2 - σ ^ 2)
  have hkₙ_pos : 0 < kₙ := div_pos hpos (Real.sqrt_pos.mpr (hsub_pos lastIdx))
  have hd_le_kt : ∀ i : Fin n, d i ≤ kₙ * t i := fun i ↦ by
    dsimp only [d, t, kₙ]
    rw [show σ / (sigma A b i.castSucc ^ 2 - σ ^ 2) =
        (σ / Real.sqrt (sigma A b i.castSucc ^ 2 - σ ^ 2)) *
          (1 / Real.sqrt (sigma A b i.castSucc ^ 2 - σ ^ 2)) from by
        rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (hsub_pos i).le]]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hpos.le
      (Real.sqrt_pos.mpr (hsub_pos lastIdx)) (Real.sqrt_le_sqrt
        (hsub_anti (Nat.le_sub_one_of_lt i.isLt))))
      (div_nonneg zero_le_one (Real.sqrt_pos.mpr (hsub_pos i)).le)
  have hRhs_le : sharpSVDRhs β d α ≤ kₙ * sharpSVDRhs β t α := by
    rw [sharpSVDRhs_def, sharpSVDRhs_def]
    have hsum_le : Real.sqrt (∑ i : Fin n, β i ^ 2 * d i ^ 2) ≤
        kₙ * Real.sqrt (∑ i : Fin n, β i ^ 2 * t i ^ 2) := by
      rw [← Real.sqrt_sq hkₙ_pos.le, ← Real.sqrt_mul (sq_nonneg kₙ), Finset.mul_sum]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      nlinarith [sq_nonneg (β i), pow_le_pow_left₀ (hd_pos i).le (hd_le_kt i) 2]
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le
      (inv_pos.mpr (tlsAlpha_pos A b)).le) (Real.sqrt_nonneg (1 - α ^ 2))
    dsimp only [α] at h1 ⊢
    have h1_scaled : (tlsAlpha A b)⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * d i ^ 2) /
        Real.sqrt (1 - tlsAlpha A b ^ 2) ≤
        kₙ * ((tlsAlpha A b)⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * t i ^ 2) /
          Real.sqrt (1 - tlsAlpha A b ^ 2)) := by
      simpa only [mul_left_comm, mul_div_assoc] using h1
    have hd_last : d lastIdx = kₙ * t lastIdx := by
      dsimp only [d, t, kₙ, σₙ]
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt (hsub_pos lastIdx).le]
    change (tlsAlpha A b)⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * d i ^ 2) /
        Real.sqrt (1 - tlsAlpha A b ^ 2) + d lastIdx ≤
      kₙ * ((tlsAlpha A b)⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * t i ^ 2) /
        Real.sqrt (1 - tlsAlpha A b ^ 2) + t lastIdx)
    linarith [h1_scaled, hd_last]
  have hD_lt_T : spectralNorm (V₁₁⁻¹ᵀ * D) < 4 * kₙ * spectralNorm (V₁₁⁻¹ᵀ * T) :=
    hb_d.2.trans_lt (hRhs_le.trans_lt ((mul_lt_mul_of_pos_left htight.2 hkₙ_pos).trans_le
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb_t.1 (by norm_num : (0 : ℝ) ≤ 4))
        hkₙ_pos.le).trans_eq (by ring))))
  have hE_lt : spectralNorm E < 32 * kₙ ^ 2 * spectralNorm P⁻¹ := by
    rw [show spectralNorm E = 2 * spectralNorm (V₁₁⁻¹ᵀ * D) ^ 2 by simp only [E, spectralNorm_smul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), spectralNorm_mul_transpose_self],
      show spectralNorm P⁻¹ = spectralNorm (V₁₁⁻¹ᵀ * T) ^ 2 by
        conv_lhs => rw [hPinv_fact]; exact spectralNorm_mul_transpose_self _]
    linarith [pow_lt_pow_left₀ hD_lt_T (spectralNorm_nonneg _) two_ne_zero]
  have hKKT_lt : (‖x‖ ^ 2 + 1)⁻¹ * spectralNorm (tlsJacobianMat A b) ^ 2 <
      (1 + 32 * kₙ ^ 2) * spectralNorm P⁻¹ := by
    rw [show (‖x‖ ^ 2 + 1)⁻¹ * spectralNorm (tlsJacobianMat A b) ^ 2 =
        spectralNorm ((‖x‖ ^ 2 + 1)⁻¹ • (tlsJacobianMat A b * (tlsJacobianMat A b)ᵀ)) by
      rw [spectralNorm_smul, abs_of_pos (by positivity), spectralNorm_mul_transpose_self],
      hKKT_split]; exact (spectralNorm_add_le P⁻¹ E).trans_lt (by linarith)
  have hσₙ_pos : 0 < σₙ :=
    (sigma_nonneg _ _ _).trans_lt (sigma_last_lt_sigma_castSucc hcond lastIdx)
  have h1ρ : 0 < 1 - (σ / σₙ) ^ 2 := by
    have hdiv := (div_lt_one hσₙ_pos).mpr (sigma_last_lt_sigma_castSucc hcond lastIdx)
    have hnn := div_nonneg (sigma_nonneg A b (Fin.last n)) hσₙ_pos.le; nlinarith
  have hk_alg : 1 + 32 * kₙ ^ 2 = (1 + 31 * (σ / σₙ) ^ 2) / (1 - (σ / σₙ) ^ 2) := by
    have hk_sq : kₙ ^ 2 = σ ^ 2 / (σₙ ^ 2 - σ ^ 2) := by
      dsimp only [kₙ]; rw [div_pow, Real.sq_sqrt (hsub_pos lastIdx).le]
    have hne1 : σₙ ^ 2 - σ ^ 2 ≠ 0 := (hsub_pos lastIdx).ne'
    have hne2 : -σ ^ 2 + σₙ ^ 2 ≠ 0 := fun h ↦ hne1 (by linarith)
    rw [hk_sq]; field_simp [hσₙ_pos.ne', h1ρ.ne', hne1, hne2]; ring
  have hden_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsq_full : spectralNorm (tlsJacobianMat A b) ^ 2 <
      ((1 + 31 * (σ / σₙ) ^ 2) / (1 - (σ / σₙ) ^ 2)) *
        ((1 + ‖x‖ ^ 2) / (hatSigma A lastIdx ^ 2 - σ ^ 2)) := by
    have hmul := mul_lt_mul_of_pos_left hKKT_lt hden_pos
    rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul,
      spectralNorm_gram_sub_sq_inv hmn.le hcond, hk_alg] at hmul
    simpa only [div_eq_mul_inv, add_comm 1 (‖x‖ ^ 2), mul_assoc, mul_left_comm] using hmul
  rw [riceAbsCond_tlsMap hmn hpos hcond, fewSingularUpper₂_def, fewSingularLower₂_def]
  change spectralNorm (tlsJacobianMat A b) <
    Real.sqrt ((1 + 31 * (σ / σₙ) ^ 2) / (1 - (σ / σₙ) ^ 2)) *
      (Real.sqrt (1 + ‖x‖ ^ 2) / Real.sqrt (hatSigma A lastIdx ^ 2 - σ ^ 2))
  rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (div_nonneg (by positivity) h1ρ.le)]
  exact (Real.sqrt_sq (spectralNorm_nonneg _)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_full)

/-- Relative few-singular-value lower bound
$\underline{\kappa}^r_2 = \underline{\kappa}_2 \frac{\|[A \,\, b]\|_F}{\|x\|}$. -/
noncomputable def fewSingularRelLower₂ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fewSingularLower₂ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖
theorem fewSingularRelLower₂_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularRelLower₂ A b =
      fewSingularLower₂ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖ := rfl

/-- Relative few-singular-value upper bound
$\bar{\kappa}^r_1 = \bar{\kappa}_1 \frac{\|[A \,\, b]\|_F}{\|x\|}$. -/
noncomputable def fewSingularRelUpper₁ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fewSingularUpper₁ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖
theorem fewSingularRelUpper₁_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularRelUpper₁ A b =
      fewSingularUpper₁ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖ := rfl

/-- Relative sharp few-singular-value upper bound
$\bar{\kappa}^r_2 = \bar{\kappa}_2 \frac{\|[A \,\, b]\|_F}{\|x\|}$. -/
noncomputable def fewSingularRelUpper₂ {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fewSingularUpper₂ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖
theorem fewSingularRelUpper₂_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : fewSingularRelUpper₂ A b =
      fewSingularUpper₂ A b * Matrix.frobNorm (augMat A b) / ‖tlsSolution A b‖ := rfl

/-- Björck–Heggernes–Matstoms approximate relative condition bound
$\frac{\hat{\sigma}_1}{\hat{\sigma}_n - \sigma_{n+1}}$. -/
noncomputable def bhmRelBound {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hatSigma A 0 /
    (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ - sigma A b (Fin.last n))
theorem bhmRelBound_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : bhmRelBound A b = hatSigma A 0 /
      (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ -
        sigma A b (Fin.last n)) := rfl

/-- Algebraic rewrite
$\frac{\hat{\sigma}_1}{\hat{\sigma}_n - \sigma_{n+1}} =
\frac{\hat{\sigma}_1 (\hat{\sigma}_n + \sigma_{n+1})}{\hat{\sigma}_n^2 - \sigma_{n+1}^2}$. -/
theorem bhmRelBound_eq {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    bhmRelBound A b =
      hatSigma A 0 * (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ +
          sigma A b (Fin.last n)) /
        (hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2 -
          sigma A b (Fin.last n) ^ 2) := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [bhmRelBound_def]
  by_cases hsum : hatSigma A lastIdx + sigma A b (Fin.last n) = 0
  · have hs0 : hatSigma A lastIdx = 0 := by
      linarith [hatSigma_nonneg A lastIdx, sigma_nonneg A b (Fin.last n)]
    have hσ0 : sigma A b (Fin.last n) = 0 := by
      linarith [hatSigma_nonneg A lastIdx, sigma_nonneg A b (Fin.last n)]
    simp [lastIdx, hs0, hσ0]
  · change hatSigma A 0 / (hatSigma A lastIdx - sigma A b (Fin.last n)) = _
    rw [show hatSigma A lastIdx ^ 2 - sigma A b (Fin.last n) ^ 2 =
        (hatSigma A lastIdx - sigma A b (Fin.last n)) *
          (hatSigma A lastIdx + sigma A b (Fin.last n)) from by ring, mul_div_mul_right _ _ hsum]

/-- Lower relative bound $\underline{\kappa}^r_2 \le \kappa^r_g(A, b)$. -/
theorem fewSingularRelLower₂_le_riceRelCond_tlsMap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0) :
    fewSingularRelLower₂ A b ≤ riceRelCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) := by
  have h1 := (improved_lower_cond_bounds hmn hpos hcond).1
  rw [riceAbsCond_tlsMap hmn hpos hcond] at h1
  rw [fewSingularRelLower₂_def, riceRelCond_tlsMap hmn hpos hcond hx, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h1 (div_nonneg (frobNorm_nonneg _) (norm_pos_iff.mpr hx).le)

/-- Upper relative bound $\kappa^r_g(A, b) \le \bar{\kappa}^r_1$. -/
theorem riceRelCond_tlsMap_le_fewSingularRelUpper₁ {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0) :
    riceRelCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ fewSingularRelUpper₁ A b := by
  have h1 := riceAbsCond_le_fewSingularUpper₁ hmn hpos hcond
  rw [riceAbsCond_tlsMap hmn hpos hcond] at h1
  rw [fewSingularRelUpper₁_def, riceRelCond_tlsMap hmn hpos hcond hx, mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h1 (div_nonneg (frobNorm_nonneg _) (norm_pos_iff.mpr hx).le)

/-- Sharp relative upper bound $\kappa^r_g(A, b) < \bar{\kappa}^r_2$ when
$\alpha \le \frac{1}{2}$. -/
theorem riceRelCond_tlsMap_lt_fewSingularRelUpper₂ {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (halpha : tlsAlpha A b ≤ 1 / 2) :
    riceRelCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) < fewSingularRelUpper₂ A b := by
  have h1 := (sharp_fewSingular_cond_bounds hmn hpos hcond halpha).2
  rw [riceAbsCond_tlsMap hmn hpos hcond] at h1
  have hx : tlsSolution A b ≠ 0 := (tlsAlpha_lt_one_iff A b).mp (halpha.trans_lt (by norm_num))
  have hx_pos : 0 < ‖tlsSolution A b‖ := norm_pos_iff.mpr hx
  have hfrob_pos : 0 < frobNorm (augMat A b) := by
    have hsq : sigma A b (Fin.last n) ^ 2 ≤ frobNorm (augMat A b) ^ 2 := by
      rw [← sum_sq_sigma_eq_frobNorm_sq]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (Fin.last n))
    exact (Real.sqrt_pos.mpr ((sq_pos_of_pos hpos).trans_le hsq)).trans_eq
      (Real.sqrt_sq (frobNorm_nonneg _))
  rw [fewSingularRelUpper₂_def, riceRelCond_tlsMap hmn hpos hcond hx, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_right h1 (div_pos hfrob_pos hx_pos)

end SharpFewSingularBounds

end Papers.arxiv_1101_2342
