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

public import Papers.arxiv_1101_2342.FewSingularBounds

/-!
# Appendix Test-Problem Generators, Golub–Van Loan Lemma 4.3, and Verification Witnesses

Formalizes the Appendix of Zhongxiao Jia and Bingyu Li, *"A contribution to the condition number
of the total least squares problem"* (`arXiv:1101.2342v1`), under standard Lean axioms, together
with the intended-domain non-vacuity witness for few-singular-value bounds and a $2 \times 1$
counterexample witnessing the $n = 1$ discrepancy in Section 3, Theorem 6, Equation (26):

1. Constructive generators `generateV` and `generateAbAlpha` (`generateAbAlphaMat`,
   `generateAbAlphaA`, `generateAbAlphaB`) with `generateV_mem_orthogonalGroup` and
   `generateAbAlpha_spec`.
2. Golub–Van Loan singular-value gap bounds (`golubVanLoan_lemma43`, `golubVanLoan_lemma43_gap`).
3. Concrete $3 \times 2$ non-vacuity witness via `generateAbAlpha`, plus the $2 \times 1$
   counterexample (`exists_counterexample_l2CondNumber_svdV11_transpose_fin_one`) showing
   $\kappa_2(V_{11}^T) = 1 \ne \sqrt{1 + \|x\|^2}$ when $n = 1$ and $x \ne 0$.

## Main declarations

* `Papers.arxiv_1101_2342.generateV`, `generateV_last_last`, `svdV11_generateV`,
  `generateV_mem_orthogonalGroup`.
* `Papers.arxiv_1101_2342.generateAbAlphaMat`, `generateAbAlphaA`, `generateAbAlphaB`,
  `generateAbAlpha_spec`.
* `Papers.arxiv_1101_2342.golubVanLoan_lemma43`, `golubVanLoan_lemma43_gap`.
* `Papers.arxiv_1101_2342.exists_fewSingular_bounds_witness_fin_three_by_two`,
  `exists_counterexample_l2CondNumber_svdV11_transpose_fin_one`.

## Source correspondence (`main.tex`)

* Appendix, `generateV`, `generateAbAlpha`: `generateV`, `generateV_last_last`,
  `svdV11_generateV`, `generateV_mem_orthogonalGroup`, `generateAbAlphaMat`, `generateAbAlphaA`,
  `generateAbAlphaB`, `generateAbAlpha_spec`.
* Appendix Remark (`\label{Golubineqn}`, Golub–Van Loan 1980): `golubVanLoan_lemma43`,
  `golubVanLoan_lemma43_gap`.
* Section 3 (`\label{svforV11}` at $n = 1$) & Section 4.2 witness:
  `exists_counterexample_l2CondNumber_svdV11_transpose_fin_one`,
  `exists_fewSingular_bounds_witness_fin_three_by_two`.

## Formalization notes

* `exists_counterexample_l2CondNumber_svdV11_transpose_fin_one` exhibits a $2 \times 1$ TLS
  instance satisfying all standing assumptions ($n < m$, $0 < \sigma_{n+1} < \hat{\sigma}_n$,
  $x_{\mathrm{TLS}} \ne 0$) for which
  $\kappa_2(V_{11}^T) = 1 \ne \sqrt{1 + \|x_{\mathrm{TLS}}\|^2}$, confirming that
  Section 3, Theorem 6, Equation (26) requires $n > 1$ (see `README.md`).
-/

@[expose] public section

namespace Papers.arxiv_1101_2342

open scoped InnerProductSpace Matrix

/-! ### 1. Algebraic Helpers -/

section Helpers

private lemma euclideanSpace_norm_sq_eq_dotProduct {α : Type*} [Fintype α]
    (y : EuclideanSpace ℝ α) : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

private lemma dotProduct_mul_mulVec {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (y : l → ℝ) (z : n → ℝ) :
    y ⬝ᵥ ((A * B) *ᵥ z) = (Aᵀ *ᵥ y) ⬝ᵥ (B *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_mul_diagonal_mul_transpose_mulVec {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (f y : Fin n → ℝ) :
    y ⬝ᵥ ((V * Matrix.diagonal f * Vᵀ) *ᵥ y) = (Vᵀ *ᵥ y) ⬝ᵥ (Matrix.diagonal f *ᵥ (Vᵀ *ᵥ y)) := by
  rw [Matrix.mul_assoc, dotProduct_mul_mulVec, ← Matrix.mulVec_mulVec]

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

end Helpers

/-! ### 2. Test-Problem Generators and Golub–Van Loan Lemma 4.3 -/

section Appendix

/-- Constructive orthogonal matrix $V \in \mathrm{O}(n+1)$ with $V_{n+1, n+1} = -\alpha$ and
prescribed singular matrices $U, \tilde{V} \in \mathrm{O}(n)$ for $V_{11}$. -/
noncomputable def generateV {n : ℕ} [NeZero n] (U Vtilde : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let V₁₁ : Matrix (Fin n) (Fin n) ℝ :=
    U * Matrix.diagonal (fun i ↦ if i.1 < n - 1 then 1 else α) * Vtildeᵀ
  let s : ℝ := Real.sqrt (1 - α ^ 2)
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (-α) (fun j₀ ↦ s * Vtilde j₀ lastIdx) j)
    (fun i₀ ↦ Fin.lastCases (s * U i₀ lastIdx) (fun j₀ ↦ V₁₁ i₀ j₀) j) i

/-- Definitional expansion of `generateV`. -/
theorem generateV_def {n : ℕ} [NeZero n] (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    generateV U Vtilde α =
      let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      let V₁₁ : Matrix (Fin n) (Fin n) ℝ :=
        U * Matrix.diagonal (fun i ↦ if i.1 < n - 1 then 1 else α) * Vtildeᵀ
      let s : ℝ := Real.sqrt (1 - α ^ 2)
      Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (-α) (fun j₀ ↦ s * Vtilde j₀ lastIdx) j)
        (fun i₀ ↦ Fin.lastCases (s * U i₀ lastIdx) (fun j₀ ↦ V₁₁ i₀ j₀) j) i := rfl

/-- Bottom-right entry `(generateV U Vtilde α) (Fin.last n) (Fin.last n) = -α`. -/
@[simp, grind =]
theorem generateV_last_last {n : ℕ} [NeZero n] (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    generateV U Vtilde α (Fin.last n) (Fin.last n) = -α := by simp [generateV_def]

/-- Leading $n \times n$ block of `generateV U Vtilde α` equals
$U \, \mathrm{diag}(1, \ldots, 1, \alpha) \, \tilde{V}^T$. -/
@[simp, grind =]
theorem svdV11_generateV {n : ℕ} [NeZero n] (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    svdV11 (generateV U Vtilde α) =
      U * Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α) * Vtildeᵀ := by
  ext i j; simp [svdV11_apply, generateV_def]

/-- For orthogonal $U, \tilde{V} \in \mathrm{O}(n)$ and $|\alpha| \le 1$,
`generateV U Vtilde α` lies in $\mathrm{O}(n + 1)$. -/
theorem generateV_mem_orthogonalGroup {n : ℕ} [NeZero n]
    {U Vtilde : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hVtilde : Vtilde ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {α : ℝ} (hα : |α| ≤ 1) :
    generateV U Vtilde α ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let s : ℝ := Real.sqrt (1 - α ^ 2)
  have hs_sq : s ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [abs_le.mp hα]))
  let blk : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun Q ↦
    Matrix.of fun i j ↦ Fin.lastCases
      (Fin.lastCases 1 (fun _ ↦ 0) j) (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ Q i₀ j₀) j) i
  let Mα : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j ↦ Fin.lastCases
    (Fin.lastCases (-α) (fun j₀ ↦ if j₀ = lastIdx then s else 0) j)
    (fun i₀ ↦ Fin.lastCases (if i₀ = lastIdx then s else 0)
      (fun j₀ ↦ if i₀ = j₀ then (if i₀.1 < n - 1 then 1 else α) else 0) j) i
  have hblk : ∀ {Q : Matrix (Fin n) (Fin n) ℝ}, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      blk Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := fun {Q} hQ ↦ by
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
    refine (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mpr ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => simp [blk]
      | cast j₀ => simp [blk, (Fin.castSucc_lt_last j₀).ne']
    | cast i₀ => cases j using Fin.lastCases with
      | last => simp [blk, (Fin.castSucc_lt_last i₀).ne]
      | cast j₀ =>
        simpa [blk, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using
          congrFun (congrFun hQtQ i₀) j₀
  have hMα_mem : Mα ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mpr ?_
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last =>
        simp only [Mα, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, Matrix.one_apply_eq]
        rw [Finset.sum_eq_single lastIdx (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp only [↓reduceIte, ← sq]; linarith [hs_sq]
      | cast j₀ =>
        simp only [Mα, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, Matrix.one_apply_ne (Fin.castSucc_lt_last j₀).ne']
        rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
        by_cases hj : j₀ = lastIdx <;> [subst hj; simp [hj]]; simp [lastIdx]; ring
    | cast i₀ => cases j using Fin.lastCases with
      | last =>
        simp only [Mα, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, Matrix.one_apply_ne (Fin.castSucc_lt_last i₀).ne]
        rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
        by_cases hi : i₀ = lastIdx <;> [subst hi; simp [hi]]; simp [lastIdx]; ring
      | cast j₀ =>
        simp only [Mα, Matrix.transpose_apply, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, Matrix.one_apply, Fin.castSucc_inj]
        by_cases hij : i₀ = j₀
        · subst hij; rw [Finset.sum_eq_single i₀ (fun k _ hk ↦ by simp [hk]) (by simp)]
          by_cases hi : i₀.1 < n - 1
          · simp [hi, show i₀ ≠ lastIdx from fun h ↦ by subst h; simp [lastIdx] at hi]
          · have heq : i₀ = lastIdx := Fin.ext (by
              dsimp [lastIdx]; have := i₀.2; have := NeZero.pos n; omega)
            subst heq; simp [lastIdx, ← sq]; linarith [hs_sq]
        · simp only [hij, ↓reduceIte]
          rw [Finset.sum_eq_zero fun k _ ↦ by by_cases hki : k = i₀ <;> simp [hij, hki], zero_add]
          by_cases hi : i₀ = lastIdx <;> [subst hi; skip] <;> [simp [Ne.symm hij]; simp [hi]]
  rw [show generateV U Vtilde α = blk U * Mα * blk Vtildeᵀ from by
    ext i j; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => simp [blk, Mα]
      | cast j₀ =>
        simp only [generateV_def, blk, Mα, Matrix.of_apply, Fin.lastCases_last,
          Fin.lastCases_castSucc, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, one_mul]
        rw [Finset.sum_eq_single lastIdx (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp [mul_comm, lastIdx, s]
    | cast i₀ => cases j using Fin.lastCases with
      | last =>
        simp only [generateV_def, blk, Mα, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, mul_zero, zero_mul, add_zero, mul_one]
        rw [Finset.sum_eq_single lastIdx (fun k _ _ ↦ by simp) (by simp)]
        simp [mul_comm, lastIdx, s]
      | cast j₀ => simp only [generateV_def, blk, Mα, Matrix.of_apply, Fin.lastCases_castSucc,
          Fin.lastCases_last, mul_zero, zero_mul, add_zero, Matrix.mul_apply,
          Matrix.diagonal_apply]]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hblk hU) hMα_mem)
    (hblk ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
      simpa only [Matrix.transpose_transpose] using
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVtilde)))

/-- Augmented matrix $[A \,\, b] = U_{\mathrm{orth}} \, \mathrm{diag}(\sigma) \, V^T$ produced
by `generateAbAlpha`. -/
noncomputable def generateAbAlphaMat {m n : ℕ} [NeZero n]
    (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ) (σ_vec : Fin (n + 1) → ℝ)
    (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  U_orth * Matrix.diagonal σ_vec * (generateV U Vtilde α)ᵀ

/-- Definitional expansion of `generateAbAlphaMat`. -/
theorem generateAbAlphaMat_def {m n : ℕ} [NeZero n] (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (σ_vec : Fin (n + 1) → ℝ) (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    generateAbAlphaMat U_orth σ_vec U Vtilde α =
      U_orth * Matrix.diagonal σ_vec * (generateV U Vtilde α)ᵀ := rfl

/-- Coefficient matrix $A$ extracted as the first $n$ columns of `generateAbAlphaMat`. -/
noncomputable def generateAbAlphaA {m n : ℕ} [NeZero n]
    (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ) (σ_vec : Fin (n + 1) → ℝ)
    (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (generateAbAlphaMat U_orth σ_vec U Vtilde α).submatrix id Fin.castSucc

/-- Definitional expansion of `generateAbAlphaA`. -/
theorem generateAbAlphaA_def {m n : ℕ} [NeZero n] (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (σ_vec : Fin (n + 1) → ℝ) (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    generateAbAlphaA U_orth σ_vec U Vtilde α =
      (generateAbAlphaMat U_orth σ_vec U Vtilde α).submatrix id Fin.castSucc := rfl

/-- Right-hand side vector $b$ extracted as the last column of `generateAbAlphaMat`. -/
noncomputable def generateAbAlphaB {m n : ℕ} [NeZero n]
    (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ) (σ_vec : Fin (n + 1) → ℝ)
    (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ generateAbAlphaMat U_orth σ_vec U Vtilde α i (Fin.last n)

/-- Definitional expansion of `generateAbAlphaB`. -/
theorem generateAbAlphaB_def {m n : ℕ} [NeZero n] (U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (σ_vec : Fin (n + 1) → ℝ) (U Vtilde : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    generateAbAlphaB U_orth σ_vec U Vtilde α =
      WithLp.toLp 2 fun i ↦ generateAbAlphaMat U_orth σ_vec U Vtilde α i (Fin.last n) := rfl

/-- **Specification of `generateAbAlpha`**: recovers the thin SVD of $[A \,\, b]$, its exact
singular values `σ_vec`, bottom-right entry $V_{n+1, n+1} = -\alpha$, and under the spectral gap
$\sigma_{n+1} < \sigma_n$, establishes $\sigma_{n+1} < \hat{\sigma}_n$, $\mathrm{tlsAlpha}(A, b) =
\alpha$, and $\|x_{\mathrm{TLS}}\| = \sqrt{1 - \alpha^2} / \alpha$. -/
theorem generateAbAlpha_spec {m n : ℕ} [NeZero n] (hmn : n < m)
    {U_orth : Matrix (Fin m) (Fin (n + 1)) ℝ} (hU_orth : U_orthᵀ * U_orth = 1)
    {σ_vec : Fin (n + 1) → ℝ} (hσ_nonneg : ∀ i, 0 ≤ σ_vec i) (hσ_anti : Antitone σ_vec)
    {U Vtilde : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hVtilde : Vtilde ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1) :
    let A := generateAbAlphaA U_orth σ_vec U Vtilde α
    let b := generateAbAlphaB U_orth σ_vec U Vtilde α
    let V := generateV U Vtilde α
    let D : Matrix.CompactSVD m (n + 1) (n + 1) := ⟨U_orth, σ_vec, V⟩
    augMat A b = generateAbAlphaMat U_orth σ_vec U Vtilde α ∧
      IsThinSVD D (augMat A b) ∧ sigma A b = σ_vec ∧ V (Fin.last n) (Fin.last n) = -α ∧
      (σ_vec (Fin.last n) < σ_vec ⟨n - 1, (Nat.sub_lt (NeZero.pos n) Nat.one_pos).trans
          (Nat.lt_succ_self n)⟩ →
        sigma A b (Fin.last n) <
            hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧
          tlsAlpha A b = α ∧ ‖tlsSolution A b‖ = Real.sqrt (1 - α ^ 2) / α) := by
  intro A b V D
  have haug : augMat A b = generateAbAlphaMat U_orth σ_vec U Vtilde α := by
    ext i j; cases j using Fin.lastCases <;> simp [A, b, generateAbAlphaA_def, generateAbAlphaB_def]
  have hV_mem := generateV_mem_orthogonalGroup hU hVtilde (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hD : IsThinSVD D (augMat A b) := (isThinSVD_iff D (augMat A b)).mpr
    ⟨hU_orth, (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp hV_mem, hσ_nonneg, haug, hσ_anti⟩
  have hσ_eq : sigma A b = σ_vec := funext fun i ↦ (hD.s_eq_sigma hmn i).symm
  have hV_last : V (Fin.last n) (Fin.last n) = -α := generateV_last_last U Vtilde α
  refine ⟨haug, hD, hσ_eq, hV_last, fun hgap ↦ ?_⟩
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hcond : sigma A b (Fin.last n) < hatSigma A lastIdx := by
    refine lt_of_le_of_ne (sigma_last_le_hatSigma_pred A b) fun heq ↦ ?_
    obtain ⟨D_A, hDA⟩ := exists_isThinSVD hmn.le A
    let w : Fin n → ℝ := fun j ↦ D_A.V j lastIdx
    let w_ext : Fin (n + 1) → ℝ := Fin.snoc w 0
    have hw_dot : w ⬝ᵥ w = 1 := by
      simpa only [w, ↓reduceIte] using hDA.1.dotProduct_col_V lastIdx lastIdx
    have hw_eig : (Aᵀ * A) *ᵥ w = (σ_vec (Fin.last n) ^ 2) • w := by
      have h1 := hDA.1.transpose_mul_self_mulVec_col_V lastIdx
      rwa [hDA.s_eq_hatSigma hmn.le lastIdx, ← heq, hσ_eq] at h1
    have hw_ext_dot : w_ext ⬝ᵥ w_ext = 1 := by
      simpa [w_ext, dotProduct, Fin.sum_univ_castSucc] using hw_dot
    have hw_ext_quad : w_ext ⬝ᵥ (((augMat A b)ᵀ * augMat A b -
        (σ_vec (Fin.last n) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *ᵥ w_ext) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, show ((augMat A b)ᵀ * augMat A b) *ᵥ w_ext =
            Fin.snoc ((Aᵀ * A) *ᵥ w) ((Aᵀ *ᵥ b.ofLp) ⬝ᵥ w) from by
          ext j; cases j using Fin.lastCases <;>
            simp [w_ext, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc],
        show w_ext ⬝ᵥ Fin.snoc ((Aᵀ * A) *ᵥ w) ((Aᵀ *ᵥ b.ofLp) ⬝ᵥ w) =
          w ⬝ᵥ ((Aᵀ * A) *ᵥ w) from by simp [w_ext, dotProduct, Fin.sum_univ_castSucc],
        hw_eig, dotProduct_smul, smul_eq_mul, hw_dot, hw_ext_dot, mul_one, sub_self]
    have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hV_mem
    let c := Vᵀ *ᵥ w_ext
    have hc_dot : c ⬝ᵥ c = 1 := by
      rw [← dotProduct_mul_mulVec V Vᵀ w_ext w_ext, hVVt, Matrix.one_mulVec, hw_ext_dot]
    have hsum_c : ∑ k : Fin (n + 1), (σ_vec k ^ 2 - σ_vec (Fin.last n) ^ 2) * c k ^ 2 = 0 := by
      have haug_gram : (augMat A b)ᵀ * augMat A b =
          V * Matrix.diagonal (fun k : Fin (n + 1) ↦ σ_vec k ^ 2) * Vᵀ := by
        rw [haug, generateAbAlphaMat_def,
          show (U_orth * Matrix.diagonal σ_vec * Vᵀ)ᵀ * (U_orth * Matrix.diagonal σ_vec * Vᵀ) =
            V * (Matrix.diagonal σ_vec * (U_orthᵀ * U_orth) * Matrix.diagonal σ_vec) * Vᵀ from by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc], hU_orth, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> simp [sq]
      rw [show (augMat A b)ᵀ * augMat A b -
            (σ_vec (Fin.last n) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
            V * Matrix.diagonal (fun k : Fin (n + 1) ↦ σ_vec k ^ 2 - σ_vec (Fin.last n) ^ 2) *
              Vᵀ from by
          rw [haug_gram,
            show (σ_vec (Fin.last n) ^ 2) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
                V * Matrix.diagonal (fun _ : Fin (n + 1) ↦ σ_vec (Fin.last n) ^ 2) * Vᵀ from by
              ext i j
              have h := congrArg (σ_vec (Fin.last n) ^ 2 * ·) (congrFun (congrFun hVVt i) j)
              simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
                Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte, Finset.mul_sum] at h ⊢
              simpa only [mul_assoc, mul_left_comm (σ_vec (Fin.last n) ^ 2)] using h.symm,
            ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub],
        dotProduct_mul_diagonal_mul_transpose_mulVec] at hw_ext_quad
      simp only [← show c = Vᵀ *ᵥ w_ext from rfl, dotProduct, Matrix.mulVec_diagonal] at hw_ext_quad
      simpa only [show ∀ u v : ℝ, u * (v * u) = v * u ^ 2 from fun _ _ ↦ by ring]
        using hw_ext_quad
    have hc_castSucc : ∀ j : Fin n, c j.castSucc = 0 := fun j ↦ by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr
        (pow_le_pow_left₀ (hσ_nonneg _) (hσ_anti (Fin.le_last k)) 2)) (sq_nonneg _)).mp
        hsum_c j.castSucc (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left (sub_pos.mpr
        (pow_lt_pow_left₀ (hgap.trans_le (hσ_anti (Fin.mk_le_mk.mpr
          (Nat.le_sub_one_of_lt j.isLt)))) (hσ_nonneg _) two_ne_zero)).ne')
    have hc_ne : c (Fin.last n) ≠ 0 := fun h ↦ by
      rw [dotProduct, Fin.sum_univ_castSucc] at hc_dot; simp [hc_castSucc, h] at hc_dot
    have hw_ext_eq : w_ext = c (Fin.last n) • (fun i ↦ V i (Fin.last n)) := by
      rw [← show V *ᵥ c = w_ext from by
          dsimp only [c]; rw [Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec],
        show c = c (Fin.last n) • Pi.single (Fin.last n) 1 from by
          ext k; cases k using Fin.lastCases <;> simp [hc_castSucc], Matrix.mulVec_smul]
      ext i; simp
    have hlast_zero := congrFun hw_ext_eq (Fin.last n)
    simp only [w_ext, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, hV_last] at hlast_zero
    rcases mul_eq_zero.mp hlast_zero.symm with h1 | h2 <;> [exact hc_ne h1; linarith]
  have hα_eq : tlsAlpha A b = α := by
    simpa [D, hV_last, abs_neg, abs_of_pos hα_pos] using
      (abs_V_last_last_eq_tlsAlpha hmn hcond hD).symm
  have hx_norm : ‖tlsSolution A b‖ = Real.sqrt (1 - α ^ 2) / α := by
    have h1 : Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) = α⁻¹ := by
      have h := hα_eq; rw [tlsAlpha_def, one_div] at h; rw [← h, inv_inv]
    have hsq : ‖tlsSolution A b‖ ^ 2 = (Real.sqrt (1 - α ^ 2) / α) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr (by nlinarith))]; field_simp [hα_pos.ne']
      linarith [show (1 + ‖tlsSolution A b‖ ^ 2) * α ^ 2 = 1 from by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖tlsSolution A b‖ ^ 2), h1, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hα_pos.ne')]]
    exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hα_pos.le)).mp hsq
  exact ⟨hcond, hα_eq, hx_norm⟩

/-- **Golub–Van Loan singular-value norm inequality**: for $0 < n < m$,
$\sigma_{n+1} < \hat{\sigma}_n$, and any thin SVD `D_A` of $A$, letting $\hat{u}_n$ be the last
column of `D_A.U`, $\frac{|\hat{u}_n^T b|}{2(\hat{\sigma}_n - \sigma_{n+1})} \le
\|x_{\mathrm{TLS}}\| \le \frac{\|b\|}{\hat{\sigma}_n - \sigma_{n+1}}$. -/
theorem golubVanLoan_lemma43 {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A) :
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let u_last : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ D_A.U i lastIdx
    |⟪u_last, b⟫_ℝ| / (2 * (hatSigma A lastIdx - sigma A b (Fin.last n))) ≤
        ‖tlsSolution A b‖ ∧
      ‖tlsSolution A b‖ ≤ ‖b‖ / (hatSigma A lastIdx - sigma A b (Fin.last n)) := by
  intro lastIdx u_last
  let σ := sigma A b (Fin.last n)
  let u_hat : Fin n → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 fun i ↦ D_A.U i k
  let z : Fin n → ℝ := fun k ↦ hatSigma A k * ⟪u_hat k, b⟫_ℝ / (hatSigma A k ^ 2 - σ ^ 2)
  have hVtV : D_A.Vᵀ * D_A.V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDA.mem_orthogonalGroup_V
  have hx_eq : (tlsSolution A b).ofLp = D_A.V *ᵥ z := by
    have hMat : (Aᵀ * A - (σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Aᵀ =
        D_A.V * Matrix.diagonal (fun k ↦ hatSigma A k / (hatSigma A k ^ 2 - σ ^ 2)) * D_A.Uᵀ := by
      rw [gram_sub_sq_inv_eq_thinSVD hmn.le hcond hDA, show Aᵀ =
          D_A.V * Matrix.diagonal (hatSigma A) * D_A.Uᵀ from by
        have hA_eq := hDA.1.2.2.2; rw [D_A.eval_def] at hA_eq; nth_rw 1 [hA_eq]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, funext (hDA.s_eq_hatSigma hmn.le), Matrix.mul_assoc]]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D_A.Vᵀ D_A.V, hVtV, Matrix.one_mul, ← Matrix.mul_assoc _ _ D_A.Uᵀ,
        Matrix.diagonal_mul_diagonal]
      congr 2; ext i j; simp only [Matrix.diagonal_apply]; split_ifs <;> ring
    rw [ofLp_tlsSolution, Matrix.mulVec_mulVec, hMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, show D_A.Uᵀ *ᵥ b.ofLp = fun k ↦ ⟪u_hat k, b⟫_ℝ from by
        ext k; simp [u_hat, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]]
    congr 1; ext k; rw [Matrix.mulVec_diagonal]; dsimp only [z]; ring
  have hx_norm_sq : ‖tlsSolution A b‖ ^ 2 = ∑ k : Fin n, z k ^ 2 := by
    have hdot := dotProduct_mul_mulVec D_A.Vᵀ D_A.V z z; rw [Matrix.transpose_transpose] at hdot
    rw [euclideanSpace_norm_sq_eq_dotProduct, hx_eq, ← hdot, hVtV, Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hσ_nn : 0 ≤ σ := sigma_nonneg _ _ _
  have hgap_pos : 0 < hatSigma A lastIdx - σ := sub_pos.mpr hcond
  have hden_pos : ∀ k : Fin n, 0 < hatSigma A k ^ 2 - σ ^ 2 := fun k ↦ sub_pos.mpr
    (pow_lt_pow_left₀ (hcond.trans_le (hatSigma_antitone A (Fin.mk_le_mk.mpr
      (Nat.le_sub_one_of_lt k.isLt)))) hσ_nn two_ne_zero)
  refine ⟨?_, ?_⟩
  · have hlast_le : |z lastIdx| ≤ ‖tlsSolution A b‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by simpa only [sq_abs] using
        (hx_norm_sq ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ lastIdx)))
    have hhat_pos : 0 < hatSigma A lastIdx := hσ_nn.trans_lt hcond
    have hcoeff : 1 / 2 ≤ hatSigma A lastIdx / (hatSigma A lastIdx + σ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [hcond]
    have hlhs : |⟪u_last, b⟫_ℝ| / (2 * (hatSigma A lastIdx - σ)) ≤ |z lastIdx| := by
      rw [show u_last = u_hat lastIdx from rfl]; dsimp only [z]
      rw [abs_div, abs_mul, abs_of_nonneg (hatSigma_nonneg _ _), abs_of_pos (hden_pos lastIdx),
        show hatSigma A lastIdx ^ 2 - σ ^ 2 = (hatSigma A lastIdx + σ) * (hatSigma A lastIdx - σ)
          from by ring,
        show |⟪u_hat lastIdx, b⟫_ℝ| / (2 * (hatSigma A lastIdx - σ)) =
          (1 / 2) * (|⟪u_hat lastIdx, b⟫_ℝ| / (hatSigma A lastIdx - σ)) from by
            field_simp [hgap_pos.ne'],
        show hatSigma A lastIdx * |⟪u_hat lastIdx, b⟫_ℝ| /
            ((hatSigma A lastIdx + σ) * (hatSigma A lastIdx - σ)) =
          (hatSigma A lastIdx / (hatSigma A lastIdx + σ)) *
            (|⟪u_hat lastIdx, b⟫_ℝ| / (hatSigma A lastIdx - σ)) from by
            field_simp [hhat_pos.ne', hgap_pos.ne']]
      exact mul_le_mul_of_nonneg_right hcoeff (div_nonneg (abs_nonneg _) hgap_pos.le)
    exact hlhs.trans hlast_le
  · have hcoeff_le : ∀ k : Fin n,
        hatSigma A k / (hatSigma A k ^ 2 - σ ^ 2) ≤ 1 / (hatSigma A lastIdx - σ) := fun k ↦ by
      have hk_le : hatSigma A lastIdx ≤ hatSigma A k :=
        hatSigma_antitone A (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt))
      rw [show hatSigma A k ^ 2 - σ ^ 2 = (hatSigma A k - σ) * (hatSigma A k + σ) from by ring,
        div_le_div_iff₀ (mul_pos (sub_pos.mpr (hcond.trans_le hk_le))
          (by linarith [hatSigma_nonneg A k])) hgap_pos]
      nlinarith [hatSigma_nonneg A k, sub_le_sub_right hk_le σ]
    have hbessel : ∑ k : Fin n, ⟪u_hat k, b⟫_ℝ ^ 2 ≤ ‖b‖ ^ 2 := by
      let proj : EuclideanSpace ℝ (Fin m) := ∑ k : Fin n, ⟪u_hat k, b⟫_ℝ • u_hat k
      have horth : ∀ k₁ k₂ : Fin n, ⟪u_hat k₁, u_hat k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 :=
        fun k₁ k₂ ↦ by simpa only [u_hat, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          dotProduct, mul_comm] using hDA.1.dotProduct_col_U k₁ k₂
      have h0 : 0 ≤ ‖b - proj‖ ^ 2 := sq_nonneg _
      rw [@norm_sub_sq ℝ,
        show ‖proj‖ ^ 2 = ∑ k : Fin n, ⟪u_hat k, b⟫_ℝ ^ 2 from by
          rw [← real_inner_self_eq_norm_sq, sum_inner]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [inner_sum]; simp_rw [inner_smul_left, inner_smul_right, horth]; simp [sq],
        show ⟪b, proj⟫_ℝ = ∑ k : Fin n, ⟪u_hat k, b⟫_ℝ ^ 2 from by
          rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [inner_smul_right, real_inner_comm b, sq],
        RCLike.re_to_real] at h0; linarith
    have hx_sq_le : ‖tlsSolution A b‖ ^ 2 ≤ (‖b‖ / (hatSigma A lastIdx - σ)) ^ 2 := by
      rw [hx_norm_sq, div_pow]
      calc ∑ k : Fin n, z k ^ 2
          = ∑ k : Fin n, (hatSigma A k / (hatSigma A k ^ 2 - σ ^ 2)) ^ 2 * ⟪u_hat k, b⟫_ℝ ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; ring
        _ ≤ ∑ k : Fin n, (1 / (hatSigma A lastIdx - σ)) ^ 2 * ⟪u_hat k, b⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg (hatSigma_nonneg _ _) (hden_pos k).le)
                (hcoeff_le k) 2) (sq_nonneg _)
        _ = (1 / (hatSigma A lastIdx - σ)) ^ 2 * ∑ k : Fin n, ⟪u_hat k, b⟫_ℝ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (hatSigma A lastIdx - σ)) ^ 2 * ‖b‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
        _ = ‖b‖ ^ 2 / (hatSigma A lastIdx - σ) ^ 2 := by field_simp [hgap_pos.ne']
    exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hgap_pos.le)).mp hx_sq_le

/-- **Golub–Van Loan singular-value gap inequality**: when $x_{\mathrm{TLS}} \ne 0$,
$\frac{|\hat{u}_n^T b|}{2\|x_{\mathrm{TLS}}\|} \le \hat{\sigma}_n - \sigma_{n+1} \le
\frac{\|b\|}{\|x_{\mathrm{TLS}}\|}$. -/
theorem golubVanLoan_lemma43_gap {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0)
    {D_A : Matrix.CompactSVD m n n} (hDA : IsThinSVD D_A A) :
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let u_last : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ D_A.U i lastIdx
    |⟪u_last, b⟫_ℝ| / (2 * ‖tlsSolution A b‖) ≤ hatSigma A lastIdx - sigma A b (Fin.last n) ∧
      hatSigma A lastIdx - sigma A b (Fin.last n) ≤ ‖b‖ / ‖tlsSolution A b‖ := by
  intro lastIdx u_last
  obtain ⟨hlow, hhigh⟩ := golubVanLoan_lemma43 hmn hcond hDA
  have hx_pos : 0 < ‖tlsSolution A b‖ := norm_pos_iff.mpr hx
  have hgap_pos : 0 < hatSigma A lastIdx - sigma A b (Fin.last n) := sub_pos.mpr hcond
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (mul_pos two_pos hx_pos)]
    linarith [(div_le_iff₀ (mul_pos two_pos hgap_pos)).mp hlow]
  · rw [le_div_iff₀ hx_pos]; linarith [(le_div_iff₀ hgap_pos).mp hhigh]

end Appendix

/-! ### 3. Intended-Domain Non-Vacuity Witness and `n = 1` Erratum Counterexample -/

section Witness

/-- Concrete $3 \times 2$ intended-domain non-vacuity witness built with `generateAbAlpha`
($\alpha = 1/4 \le 1/2$, $\sigma = (10, 4, 1)$): verifies all few-singular-value absolute and
relative condition bounds and the Golub–Van Loan singular-value norm bounds simultaneously on one
non-degenerate TLS instance. -/
theorem exists_fewSingular_bounds_witness_fin_three_by_two :
    let U_orth : Matrix (Fin 3) (Fin 3) ℝ := 1
    let σ_vec : Fin 3 → ℝ := ![10, 4, 1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Vtilde : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : ℝ := 1 / 4
    let A := generateAbAlphaA U_orth σ_vec U Vtilde α
    let b := generateAbAlphaB U_orth σ_vec U Vtilde α
    Aᵀ * A = Matrix.diagonal ![100, 31 / 16] ∧
      hatSigma A 0 = 10 ∧ hatSigma A ⟨1, by decide⟩ = Real.sqrt (31 / 16) ∧
      sigma A b (Fin.last 2) = 1 ∧ 0 < sigma A b (Fin.last 2) ∧
      sigma A b (Fin.last 2) < hatSigma A ⟨1, by decide⟩ ∧
      2 * hatSigma A ⟨1, by decide⟩ ≤ hatSigma A 0 ∧ tlsAlpha A b = 1 / 4 ∧
      fewSingularLower₁ (by decide : 2 ≤ 2) A b ≤
        riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ≤ fewSingularUpper₁ A b ∧
      fewSingularLower₂ A b ≤ riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      fewSingularLower₁ (by decide : 2 ≤ 2) A b ≤ fewSingularLower₂ A b ∧
      riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) < fewSingularUpper₂ A b ∧
      fewSingularRelLower₂ A b ≤ riceRelCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      riceRelCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ≤ fewSingularRelUpper₁ A b ∧
      riceRelCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) < fewSingularRelUpper₂ A b ∧
      ∃ D_A : Matrix.CompactSVD 3 2 2, IsThinSVD D_A A ∧
        let u_last : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ D_A.U i ⟨1, by decide⟩
        |⟪u_last, b⟫_ℝ| / (2 * (hatSigma A ⟨1, by decide⟩ - sigma A b (Fin.last 2))) ≤
            ‖tlsSolution A b‖ ∧
          ‖tlsSolution A b‖ ≤ ‖b‖ / (hatSigma A ⟨1, by decide⟩ - sigma A b (Fin.last 2)) := by
  intro U_orth σ_vec U Vtilde α A b
  obtain ⟨-, -, hσ_eq, -, hgap_spec⟩ := generateAbAlpha_spec (U_orth := U_orth)
    (σ_vec := σ_vec) (U := U) (Vtilde := Vtilde) (α := α) (by decide : 2 < 3)
    (by simp [U_orth]) (fun i ↦ by fin_cases i <;> norm_num [σ_vec])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [σ_vec])
    (OneMemClass.one_mem _) (OneMemClass.one_mem _)
    (by norm_num : (0 : ℝ) < α) (by norm_num : α < 1)
  obtain ⟨hcond, hα_eq, -⟩ := hgap_spec (by norm_num [σ_vec])
  have hσ_last : sigma A b (Fin.last 2) = 1 := by rw [hσ_eq]; rfl
  have hpos : 0 < sigma A b (Fin.last 2) := by rw [hσ_last]; norm_num
  have hα_le : tlsAlpha A b ≤ 1 / 2 := by rw [hα_eq]; norm_num [α]
  have hx_ne : tlsSolution A b ≠ 0 :=
    (tlsAlpha_lt_one_iff A b).mp (hα_le.trans_lt (by norm_num))
  let s15 : ℝ := Real.sqrt (1 - (1 / 4 : ℝ) ^ 2)
  have hV_eq : generateV U Vtilde α = !![1, 0, 0; 0, 1 / 4, s15; 0, s15, -(1 / 4)] := by
    have hV11 : U * Matrix.diagonal (fun k : Fin 2 ↦ if k.1 < 2 - 1 then 1 else α) * Vtildeᵀ =
        !![1, 0; 0, 1 / 4] := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [U, Vtilde, α, Matrix.mul_apply, Matrix.diagonal_apply]
    ext i j; cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => rw [generateV_last_last]; rfl
      | cast j₀ =>
        rw [generateV_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
        fin_cases j₀ <;> simp only [Vtilde, Matrix.one_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), mul_zero]; rfl
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h, mul_one]; rfl
    | cast i₀ => cases j using Fin.lastCases with
      | last =>
        rw [generateV_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        fin_cases i₀ <;> simp only [U, Matrix.one_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), mul_zero]; rfl
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h, mul_one]; rfl
      | cast j₀ =>
        rw [show generateV U Vtilde α i₀.castSucc j₀.castSucc =
            svdV11 (generateV U Vtilde α) i₀ j₀ from rfl, svdV11_generateV, hV11]
        fin_cases i₀ <;> fin_cases j₀ <;> rfl
  have hA_eq : A = !![10, 0; 0, 1; 0, s15] := by
    ext i j; simp only [A, generateAbAlphaA_def, generateAbAlphaMat_def, hV_eq, U_orth,
      Matrix.submatrix_apply, id_eq, Matrix.one_mul, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [σ_vec]
  have hsq15 : s15 ^ 2 = 15 / 16 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hAtA : Aᵀ * A = Matrix.diagonal ![100, 31 / 16] := by
    rw [hA_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith [hsq15, sq s15]
  let s31 : ℝ := Real.sqrt (31 / 16)
  have hs31_pos : 0 < s31 := Real.sqrt_pos.mpr (by norm_num)
  let U_A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1 / s31; 0, s15 / s31]
  let s_A : Fin 2 → ℝ := ![10, s31]; let D_A : Matrix.CompactSVD 3 2 2 := ⟨U_A, s_A, 1⟩
  have hDA_U : D_A.Uᵀ * D_A.U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D_A, U_A, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hs31_pos.ne']
    nlinarith [hsq15, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31 / 16)]
  have hDA_V : D_A.Vᵀ * D_A.V = 1 := by ext i j; simp [D_A]
  have hDA_s : ∀ i : Fin 2, 0 ≤ D_A.s i := fun i ↦ by
    fin_cases i
    · dsimp [D_A, s_A]; norm_num
    · exact hs31_pos.le
  have hDA_eval : A = D_A.eval := by
    rw [hA_eq]; ext i j; rw [Matrix.CompactSVD.eval_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [D_A, U_A, s_A, Matrix.one_apply, hs31_pos.ne']
  have hDA_anti : Antitone D_A.s := fun i j hij ↦ by
    dsimp [D_A, s_A]; fin_cases i <;> fin_cases j <;>
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Matrix.cons_val_zero] at hij ⊢
    · exact le_rfl
    · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    · exact absurd hij (by decide)
    · exact le_rfl
  have hDA : IsThinSVD D_A A :=
    (isThinSVD_iff D_A A).mpr ⟨hDA_U, hDA_V, hDA_s, hDA_eval, hDA_anti⟩
  have hhat0 : hatSigma A 0 = 10 := (hDA.s_eq_hatSigma (by decide : 2 ≤ 3) 0).symm
  have hhat1 : hatSigma A ⟨1, by decide⟩ = Real.sqrt (31 / 16) := by
    rw [← hDA.s_eq_hatSigma (by decide : 2 ≤ 3) ⟨1, by decide⟩]; rfl
  have htwo : 2 * hatSigma A ⟨1, by decide⟩ ≤ hatSigma A 0 := by
    have hsqrt31 : Real.sqrt (31 / 16) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hhat0, hhat1]; linarith
  exact ⟨hAtA, hhat0, hhat1, hσ_last, hpos, hcond, htwo, hα_eq,
    (fewSingular_cond_bounds (by decide : 2 ≤ 2) (by decide : 2 < 3) hpos hcond).1,
    (fewSingular_cond_bounds (by decide : 2 ≤ 2) (by decide : 2 < 3) hpos hcond).2,
    (improved_lower_cond_bounds (by decide : 2 < 3) hpos hcond).1,
    fewSingularLower₁_le_fewSingularLower₂_of_two_mul (by decide : 2 ≤ 2) hcond htwo,
    (sharp_fewSingular_cond_bounds (by decide : 2 < 3) hpos hcond hα_le).2,
    fewSingularRelLower₂_le_riceRelCond_tlsMap (by decide : 2 < 3) hpos hcond hx_ne,
    riceRelCond_tlsMap_le_fewSingularRelUpper₁ (by decide : 2 < 3) hpos hcond hx_ne,
    riceRelCond_tlsMap_lt_fewSingularRelUpper₂ (by decide : 2 < 3) hpos hcond hα_le,
    D_A, hDA, (golubVanLoan_lemma43 (by decide : 2 < 3) hcond hDA).1,
    (golubVanLoan_lemma43 (by decide : 2 < 3) hcond hDA).2⟩

/-- **Counterexample to $\kappa_2(V_{11}^T) = \sqrt{1 + \|x_{\mathrm{TLS}}\|^2}$ when $n = 1$**:
for $A = [1, 1]^T \in \mathbb{R}^{2 \times 1}$ and $b = [2, 0]^T \in \mathbb{R}^2$, all standing
assumptions ($n < m$, $0 < \sigma_{n+1} < \hat{\sigma}_n$, $x_{\mathrm{TLS}} \ne 0$) hold, yet
every thin SVD `D` of `[A | b]` satisfies
$\kappa_2(V_{11}^T) = 1 \ne \sqrt{1 + \|x_{\mathrm{TLS}}\|^2}$. -/
theorem exists_counterexample_l2CondNumber_svdV11_transpose_fin_one :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    (1 : ℕ) < 2 ∧ 0 < sigma A b (Fin.last 1) ∧
      sigma A b (Fin.last 1) < hatSigma A ⟨0, Nat.zero_lt_one⟩ ∧
      tlsSolution A b ≠ 0 ∧
      ∃ D : Matrix.CompactSVD 2 (1 + 1) (1 + 1), IsThinSVD D (augMat A b) ∧
        Matrix.l2CondNumber (svdV11 D.V)ᵀ ≠ Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
  intro A b
  have hgram : Aᵀ * A = Matrix.diagonal ![2] := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hhat_sq : hatSigma A ⟨0, Nat.zero_lt_one⟩ ^ 2 = 2 := by
    have hdiag : (Matrix.diagonal ![2] : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by
      ext i j; fin_cases i; fin_cases j; simp
    have hcongr1 := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hgram (isHermitian_gram A)
      hdiag) (Fin.cast (Fintype.card_fin 1).symm ⟨0, Nat.zero_lt_one⟩)
    have heig := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (k := 1) (d := ![2])
      (fun i j _ ↦ by fin_cases i; fin_cases j; rfl) hdiag
      (Fin.cast (Fintype.card_fin 1).symm ⟨0, Nat.zero_lt_one⟩)
    simp_rw [Matrix.IsHermitian.eigenvaluesInc_def,
      show (Fin.cast (Fintype.card_fin 1).symm (⟨0, Nat.zero_lt_one⟩ : Fin 1)).rev =
        Fin.cast (Fintype.card_fin 1).symm ⟨0, Nat.zero_lt_one⟩ from by decide] at hcongr1 heig
    rw [sq_hatSigma_eq_eigenvalues₀, hcongr1, heig]; norm_num
  have hlt_sq : sigma A b (Fin.last 1) ^ 2 ≤ 1 := by
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hle := tlsMinCost_le_quotient A b x₁
    rw [tlsMinCost_eq_sq_sigma_last] at hle
    rw [show ‖A.toEuclideanLin x₁ - b‖ ^ 2 = 2 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [A, b, x₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num,
      show ‖x₁‖ ^ 2 + 1 = 2 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; norm_num [x₁]] at hle
    linarith
  have hcond : sigma A b (Fin.last 1) < hatSigma A ⟨0, Nat.zero_lt_one⟩ :=
    lt_of_not_ge fun hge ↦ (show sigma A b (Fin.last 1) ^ 2 < hatSigma A ⟨0, Nat.zero_lt_one⟩ ^ 2
      from by linarith).not_ge (pow_le_pow_left₀ (hatSigma_nonneg A _) hge 2)
  have hhat_pos : 0 < hatSigma A ⟨0, Nat.zero_lt_one⟩ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (hatSigma_nonneg _ _)] at hhat_sq; norm_num at hhat_sq
  have hpos : 0 < sigma A b (Fin.last 1) := by
    refine lt_of_le_of_ne (sigma_nonneg A b (Fin.last 1)) fun h0 ↦ ?_
    obtain ⟨x₀, hx₀⟩ := (sigma_last_eq_zero_iff_mem_range (by decide) hhat_pos).mp h0.symm
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hx₀
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hx₀
    simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h0' h1'
    linarith
  have hx_ne : tlsSolution A b ≠ 0 := fun hx0 ↦ by
    have hP_det := (Aᵀ * A - (sigma A b (Fin.last 1) ^ 2) • 1).isUnit_iff_isUnit_det.mp
      (posDef_gram_sub_sq_sigma_last hcond).isUnit
    have hPx : (Aᵀ * A - (sigma A b (Fin.last 1) ^ 2) • 1) *ᵥ (tlsSolution A b).ofLp =
        Aᵀ *ᵥ b.ofLp := by
      rw [ofLp_tlsSolution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det,
        Matrix.one_mulVec]
    rw [hx0, WithLp.ofLp_zero, Matrix.mulVec_zero] at hPx
    have h0 := congrFun hPx 0
    simp [A, b, Matrix.mulVec, dotProduct] at h0
  obtain ⟨D, hD⟩ := exists_isThinSVD (Nat.succ_le_of_lt (by decide : 1 < 2)) (augMat A b)
  have hkappa : Matrix.l2CondNumber (svdV11 D.V)ᵀ = 1 :=
    l2CondNumber_svdV11_transpose_of_one (by decide : 1 < 2) hcond hD
  have hgt : 1 < Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos (norm_pos_iff.mpr hx_ne)])
  exact ⟨by decide, hpos, hcond, hx_ne, D, hD, hkappa.symm ▸ hgt.ne⟩

end Witness

end Papers.arxiv_1101_2342
