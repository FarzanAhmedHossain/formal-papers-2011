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

public import Papers.arxiv_1101_2342.ConditionFormula

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# SVD-Based Bounds for the TLS Condition Number

This module formalizes Section 4.1 of Zhongxiao Jia and Bingyu Li, *"A contribution to the
condition number of the total least squares problem"* (`arXiv:1101.2342v1`), under standard
Lean axioms:

1. The quantity $\alpha = (1 + \|x_{\mathrm{TLS}}\|_2^2)^{-1/2}$, monotonicity of the diagonal
   scaling $S$, and spectral norms of $S$, $V_{11}$, and $V_{11}^{-T}$.
2. Simple lower and upper bounds $\alpha^{-1} s_n \le \kappa_g(A, b) \le \alpha^{-2} s_n$ and
   factor-of-four tightness when $\frac{1}{2} < \alpha < 1$.
3. A constructive CS decomposition of the orthogonal right singular matrix $V$ and exact SVD of
   $V_{11}$ and $V_{11}^{-T}$ under standard Lean axioms.
4. The orthogonal-image spectral norm lemma, sharp matrix-level bounds on $\|V_{11}^{-T} \bar{S}\|$,
   factor-of-four tightness when $\alpha \le \frac{1}{2}$, sharp TLS condition bounds, and
   non-vacuity witnesses in both $\alpha$ regimes.

## Main declarations

* `Papers.arxiv_1101_2342.tlsAlpha`, `Papers.arxiv_1101_2342.abs_V_last_last_eq_tlsAlpha`.
* `Papers.arxiv_1101_2342.svdDiagScale_diag_mono`,
  `Papers.arxiv_1101_2342.spectralNorm_svdDiagScale`,
  `Papers.arxiv_1101_2342.spectralNorm_svdV11_le_one`,
  `Papers.arxiv_1101_2342.spectralNorm_svdV11_inv_transpose`.
* `Papers.arxiv_1101_2342.simpleTLSLower`, `Papers.arxiv_1101_2342.simpleTLSUpper`,
  `Papers.arxiv_1101_2342.simple_tls_cond_bounds`,
  `Papers.arxiv_1101_2342.simple_tls_cond_tight_of_half_lt_alpha`.
* `Papers.arxiv_1101_2342.exists_isThinSVD_last_eq_neg_tlsAlpha`,
  `Papers.arxiv_1101_2342.csDecomp_of_isOrthogonal`,
  `Papers.arxiv_1101_2342.csDecomp_of_isThinSVD`.
* `Papers.arxiv_1101_2342.spectralNorm_add_ge_half_of_transpose_mul_eq_zero`.
* `Papers.arxiv_1101_2342.sharpSVDLhs`, `Papers.arxiv_1101_2342.sharpSVDRhs`,
  `Papers.arxiv_1101_2342.svdNorm_diag_bounds`,
  `Papers.arxiv_1101_2342.svdNorm_diag_bounds_of_isThinSVD`,
  `Papers.arxiv_1101_2342.sharpSVD_lt_four_mul`.
* `Papers.arxiv_1101_2342.sharpTLSLower`, `Papers.arxiv_1101_2342.sharpTLSUpper`,
  `Papers.arxiv_1101_2342.sharp_tls_cond_bounds`.

## Source correspondence (`main.tex`, Section 4.1)

* `\label{notmyloveestimate}` and `1/2 < \alpha < 1` remark: `simpleTLSLower`, `simpleTLSUpper`,
  `simple_tls_cond_bounds`, `simple_tls_cond_tight_of_half_lt_alpha`.
* `\label{CSdecomp}`, `\label{inV11struct}`:
  `exists_isThinSVD_last_eq_neg_tlsAlpha`, `csDecomp_of_isOrthogonal`, `csDecomp_of_isThinSVD`.
* `\label{mylovelemma}`: `spectralNorm_add_ge_half_of_transpose_mul_eq_zero`.
* `\label{bigsurpriseprop}`, `\label{oneremark}`: `sharpSVDLhs`, `sharpSVDRhs`,
  `svdNorm_diag_bounds`, `svdNorm_diag_bounds_of_isThinSVD`, `sharpSVD_lt_four_mul`.
* `\label{bigsurprisethm}`: `sharpTLSLower`, `sharpTLSUpper`, `sharp_tls_cond_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_1101_2342

open scoped InnerProductSpace Matrix
open Matrix (spectralNorm spectralNorm_def spectralNorm_eq_l2OpNorm spectralNorm_nonneg
  spectralNorm_add_le spectralNorm_transpose spectralNorm_mul_le
  norm_toEuclideanLin_le_spectralNorm)

/-! ### 1. The Quantity `tlsAlpha` and Last-Row Identity -/

section TLSAlpha

/-- The scalar $\alpha = (1 + \|x_{\mathrm{TLS}}\|_2^2)^{-1/2}$ measuring the magnitude of the
$(n+1, n+1)$ entry of the right singular matrix $V$ of $[A \,\, b]$. -/
noncomputable def tlsAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2)

/-- Definitional expansion of `tlsAlpha`. -/
theorem tlsAlpha_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    tlsAlpha A b = 1 / Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := rfl

/-- Positivity of `tlsAlpha A b`. -/
theorem tlsAlpha_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    0 < tlsAlpha A b := by
  rw [tlsAlpha_def]
  exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))

/-- Upper bound `tlsAlpha A b ≤ 1`. -/
theorem tlsAlpha_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    tlsAlpha A b ≤ 1 := by
  rw [tlsAlpha_def, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖tlsSolution A b‖])

/-- Strict inequality `tlsAlpha A b < 1` holds if and only if `tlsSolution A b ≠ 0`. -/
theorem tlsAlpha_lt_one_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    tlsAlpha A b < 1 ↔ tlsSolution A b ≠ 0 := by
  rw [tlsAlpha_def, div_lt_one (Real.sqrt_pos.mpr (by positivity)),
    Real.lt_sqrt (by positivity), one_pow, lt_add_iff_pos_right, sq_pos_iff, norm_ne_zero_iff]

/-- Reciprocal identity `(tlsAlpha A b)⁻¹ = √(1 + ‖tlsSolution A b‖²)`. -/
theorem tlsAlpha_inv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (tlsAlpha A b)⁻¹ = Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) := by
  rw [tlsAlpha_def, one_div, inv_inv]

/-- For any thin SVD `D` of `[A | b]` under $n < m$ and $\sigma_{n+1} < \hat{\sigma}_n$, the
bottom-right entry of `D.V` satisfies $|V_{n+1, n+1}| = \alpha$. -/
theorem abs_V_last_last_eq_tlsAlpha {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    |D.V (Fin.last n) (Fin.last n)| = tlsAlpha A b := by
  obtain ⟨s, hs, hcol⟩ := rightSingularVec_last_eq hmn hcond hD
  have hlast := hcol (Fin.last n)
  rw [Fin.snoc_last, mul_neg_one, ← tlsAlpha_def] at hlast
  rw [hlast, abs_neg, abs_mul,
    show |s| = 1 from by rcases hs with rfl | rfl <;> norm_num,
    one_mul, abs_of_pos (tlsAlpha_pos A b)]

/-- The squared entries of the leading `n` positions in the last row of `D.V` sum to
`1 - tlsAlpha A b ^ 2`. -/
theorem sum_sq_last_row_V_castSucc_eq {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    ∑ j : Fin n, D.V (Fin.last n) j.castSucc ^ 2 = 1 - tlsAlpha A b ^ 2 := by
  have hVV : D.V * D.Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hD.mem_orthogonalGroup_V
  have hrow := congrFun (congrFun hVV (Fin.last n)) (Fin.last n)
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at hrow
  have hlast2 : D.V (Fin.last n) (Fin.last n) ^ 2 = tlsAlpha A b ^ 2 := by
    rw [← sq_abs, abs_V_last_last_eq_tlsAlpha hmn hcond hD]
  simp only [Matrix.transpose_apply, ← sq] at hrow
  linarith

end TLSAlpha

/-! ### 2. Monotonicity and Spectral Norms of `svdDiagScale` and `svdV11` -/

section MonotonicityAndNorms

private lemma spectralNorm_orthogonal_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    spectralNorm (Q * M) = spectralNorm M := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]
  refine Matrix.l2_opNorm_eq_of_transpose_mul_self_eq ?_
  rw [Matrix.transpose_mul, Matrix.mul_assoc Mᵀ Qᵀ (Q * M), ← Matrix.mul_assoc Qᵀ Q M,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ, Matrix.one_mul]

private lemma spectralNorm_diagonal_mono_nonneg {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd_nonneg : ∀ i, 0 ≤ d i) (hd_mono : Monotone d) :
    spectralNorm (Matrix.diagonal d) = d ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (hd_nonneg lastIdx)).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hd_nonneg i)]
    exact hd_mono (Nat.le_sub_one_of_lt i.isLt)
  · simpa only [Real.norm_of_nonneg (hd_nonneg lastIdx)] using norm_le_pi_norm d lastIdx

private lemma spectralNorm_diagonal_le {n : ℕ} {d : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, |d i| ≤ C) : spectralNorm (Matrix.diagonal d) ≤ C := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ by simpa only [Real.norm_eq_abs] using hd i

/-- Rewrites `svdDiagScale A b` explicitly as a diagonal matrix of its diagonal entries. -/
theorem svdDiagScale_eq_diagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    svdDiagScale A b = Matrix.diagonal fun i : Fin n ↦ svdDiagScale A b i i := by
  ext i j; simp [svdDiagScale_apply, Matrix.diagonal_apply]

/-- Nonnegativity of diagonal entries of `svdDiagScale A b`. -/
theorem svdDiagScale_diag_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin n) : 0 ≤ svdDiagScale A b i i := by
  simp only [svdDiagScale_apply, ↓reduceIte]
  refine div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ?_)
  exact pow_le_pow_left₀ (sigma_nonneg _ _ _)
    (sigma_antitone A b (Fin.castSucc_lt_last i).le) 2

/-- Monotonicity $s_1 \le s_2 \le \dots \le s_n$ of the diagonal entries of `svdDiagScale A b`
under $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem svdDiagScale_diag_mono {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    Monotone fun i : Fin n ↦ svdDiagScale A b i i := by
  intro i j hij
  let σlast := sigma A b (Fin.last n)
  let σi := sigma A b i.castSucc
  let σj := sigma A b j.castSucc
  have hlti := sigma_last_lt_sigma_castSucc hcond i
  have hltj := sigma_last_lt_sigma_castSucc hcond j
  have hdi_pos : 0 < σi ^ 2 - σlast ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hlti (sigma_nonneg _ _ _) two_ne_zero)
  have hdj_pos : 0 < σj ^ 2 - σlast ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hltj (sigma_nonneg _ _ _) two_ne_zero)
  have hσ_le : σj ≤ σi := sigma_antitone A b (Fin.castSucc_le_castSucc_iff.mpr hij)
  have hd_le : σj ^ 2 - σlast ^ 2 ≤ σi ^ 2 - σlast ^ 2 :=
    sub_le_sub_right (pow_le_pow_left₀ (sigma_nonneg _ _ _) hσ_le 2) _
  have hinv_le : (σi ^ 2 - σlast ^ 2)⁻¹ ≤ (σj ^ 2 - σlast ^ 2)⁻¹ :=
    inv_anti₀ hdj_pos hd_le
  have hsq_eq : ∀ (σ : ℝ), 0 < σ ^ 2 - σlast ^ 2 →
      (Real.sqrt (σ ^ 2 + σlast ^ 2) / (σ ^ 2 - σlast ^ 2)) ^ 2 =
        (σ ^ 2 - σlast ^ 2)⁻¹ + 2 * σlast ^ 2 * (σ ^ 2 - σlast ^ 2)⁻¹ ^ 2 := fun σ hd ↦ by
    have hsum_nn : 0 ≤ σ ^ 2 + σlast ^ 2 := by positivity
    rw [div_pow, Real.sq_sqrt hsum_nn]; field_simp [hd.ne']; ring
  have hsq_le : svdDiagScale A b i i ^ 2 ≤ svdDiagScale A b j j ^ 2 := by
    simp only [svdDiagScale_apply, ↓reduceIte]
    rw [hsq_eq σi hdi_pos, hsq_eq σj hdj_pos]
    have hinv_sq : (σi ^ 2 - σlast ^ 2)⁻¹ ^ 2 ≤ (σj ^ 2 - σlast ^ 2)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_pos.mpr hdi_pos).le hinv_le 2
    nlinarith [sq_nonneg σlast]
  exact (sq_le_sq₀ (svdDiagScale_diag_pos hcond i).le
    (svdDiagScale_diag_pos hcond j).le).mp hsq_le

/-- Spectral norm of `svdDiagScale A b` equals its largest diagonal entry $s_n$. -/
theorem spectralNorm_svdDiagScale {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    Matrix.spectralNorm (svdDiagScale A b) =
      svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [svdDiagScale_eq_diagonal]
  simpa only [Matrix.diagonal_apply_eq] using spectralNorm_diagonal_mono_nonneg
    (fun i ↦ (svdDiagScale_diag_pos hcond i).le) (svdDiagScale_diag_mono hcond)

/-- For any orthogonal matrix $V \in \mathrm{O}(n+1)$, the leading $n \times n$ block
$V_{11}$ satisfies $\|V_{11}\|_2 \le 1$. -/
theorem spectralNorm_svdV11_le_one {n : ℕ} {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Matrix.spectralNorm (svdV11 V) ≤ 1 := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  let x_ext : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.snoc x.ofLp 0)
  have hx_ext_norm : ‖x_ext‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [x_ext, Real.norm_eq_abs]
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp hV
  have hV_norm : ‖V.toEuclideanLin x_ext‖ ^ 2 = ‖x_ext‖ ^ 2 := by
    have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).toEuclideanLin x_ext = x_ext :=
      WithLp.ofLp_injective 2 (by simp)
    rw [← Matrix.inner_transpose_mul_self_toEuclideanLin, hVtV, h1, real_inner_self_eq_norm_sq]
  have hsub_sq : ‖(svdV11 V).toEuclideanLin x‖ ^ 2 ≤ ‖V.toEuclideanLin x_ext‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    have hmatch : ∀ i : Fin n,
        ((svdV11 V).toEuclideanLin x i) ^ 2 = (V.toEuclideanLin x_ext i.castSucc) ^ 2 := by
      intro i; congr 1
      change (svdV11 V *ᵥ x.ofLp) i = (V *ᵥ x_ext.ofLp) i.castSucc
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [x_ext, svdV11_apply]
    have hsum : (∑ i : Fin n, ‖(svdV11 V).toEuclideanLin x i‖ ^ 2) =
        ∑ i : Fin n, ‖V.toEuclideanLin x_ext i.castSucc‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simpa only [Real.norm_eq_abs, sq_abs] using hmatch i
    rw [hsum]
    linarith [sq_nonneg ‖V.toEuclideanLin x_ext (Fin.last n)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hsub_sq.trans_eq (hV_norm.trans hx_ext_norm))

/-- Spectral norm of $V_{11}^{-T}$ equals $\alpha^{-1}$. -/
theorem spectralNorm_svdV11_inv_transpose {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    Matrix.spectralNorm ((svdV11 D.V)⁻¹ᵀ) = (tlsAlpha A b)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [spectralNorm_transpose, spectralNorm_eq_l2OpNorm,
    Matrix.l2_opNorm_inv_eq_inv_singularValues_pred (isUnit_svdV11 hmn hcond hD),
    singularValues_svdV11_last hmn hcond hD, one_div, inv_inv, tlsAlpha_inv]

end MonotonicityAndNorms

/-! ### 3. Simple Lower and Upper Bounds and Tightness for `1 / 2 < α < 1` -/

section SimpleBounds

/-- Simple SVD lower bound $\underline{\kappa} = \alpha^{-1} s_n$ on $\kappa_g(A, b)$. -/
noncomputable def simpleTLSLower {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (tlsAlpha A b)⁻¹ *
    svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional expansion of `simpleTLSLower`. -/
theorem simpleTLSLower_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    simpleTLSLower A b = (tlsAlpha A b)⁻¹ *
      svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := rfl

/-- Simple SVD upper bound $\bar{\kappa} = \alpha^{-2} s_n$ on $\kappa_g(A, b)$. -/
noncomputable def simpleTLSUpper {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (tlsAlpha A b)⁻¹ ^ 2 *
    svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional expansion of `simpleTLSUpper`. -/
theorem simpleTLSUpper_def {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    simpleTLSUpper A b = (tlsAlpha A b)⁻¹ ^ 2 *
      svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := rfl

/-- Nonnegativity of `simpleTLSLower A b`. -/
theorem simpleTLSLower_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ simpleTLSLower A b :=
  mul_nonneg (inv_nonneg.mpr (tlsAlpha_pos A b).le) (svdDiagScale_diag_nonneg A b _)

/-- Nonnegativity of `simpleTLSUpper A b`. -/
theorem simpleTLSUpper_nonneg {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ simpleTLSUpper A b :=
  mul_nonneg (sq_nonneg _) (svdDiagScale_diag_nonneg A b _)

/-- Positivity of `simpleTLSLower A b` under $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem simpleTLSLower_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < simpleTLSLower A b :=
  mul_pos (inv_pos.mpr (tlsAlpha_pos A b)) (svdDiagScale_diag_pos hcond _)

/-- Positivity of `simpleTLSUpper A b` under $\sigma_{n+1} < \hat{\sigma}_n$. -/
theorem simpleTLSUpper_pos {m n : ℕ} [NeZero n] {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 < simpleTLSUpper A b :=
  mul_pos (sq_pos_of_pos (inv_pos.mpr (tlsAlpha_pos A b))) (svdDiagScale_diag_pos hcond _)

/-- **Simple SVD bounds on $\kappa_g(A, b)$**: under $n < m$ and
$0 < \sigma_{n+1} < \hat{\sigma}_n$,
$\alpha^{-1} s_n \le \kappa_g(A, b) \le \alpha^{-2} s_n$. -/
theorem simple_tls_cond_bounds {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    simpleTLSLower A b ≤ riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ simpleTLSUpper A b := by
  obtain ⟨D, hD⟩ := exists_isThinSVD (Nat.succ_le_of_lt hmn) (augMat A b)
  let V₁₁ := svdV11 D.V
  let S := svdDiagScale A b
  let sn := S ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hα_inv_pos : 0 < (tlsAlpha A b)⁻¹ := inv_pos.mpr (tlsAlpha_pos A b)
  have hdet : IsUnit V₁₁.det := V₁₁.isUnit_iff_isUnit_det.mp (isUnit_svdV11 hmn hcond hD)
  have hS_eq : S = V₁₁ᵀ * (V₁₁⁻¹ᵀ * S) := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul V₁₁ hdet,
      Matrix.transpose_one, Matrix.one_mul]
  have hlow_norm : sn ≤ spectralNorm (V₁₁⁻¹ᵀ * S) := by
    calc sn = spectralNorm S := (spectralNorm_svdDiagScale hcond).symm
      _ = spectralNorm (V₁₁ᵀ * (V₁₁⁻¹ᵀ * S)) := congrArg spectralNorm hS_eq
      _ ≤ spectralNorm V₁₁ᵀ * spectralNorm (V₁₁⁻¹ᵀ * S) := spectralNorm_mul_le _ _
      _ = spectralNorm V₁₁ * spectralNorm (V₁₁⁻¹ᵀ * S) := by rw [spectralNorm_transpose]
      _ ≤ 1 * spectralNorm (V₁₁⁻¹ᵀ * S) :=
          mul_le_mul_of_nonneg_right (spectralNorm_svdV11_le_one hD.mem_orthogonalGroup_V)
            (spectralNorm_nonneg _)
      _ = spectralNorm (V₁₁⁻¹ᵀ * S) := one_mul _
  have hhigh_norm : spectralNorm (V₁₁⁻¹ᵀ * S) ≤ (tlsAlpha A b)⁻¹ * sn := by
    calc spectralNorm (V₁₁⁻¹ᵀ * S)
        ≤ spectralNorm (V₁₁⁻¹ᵀ) * spectralNorm S := spectralNorm_mul_le _ _
      _ = (tlsAlpha A b)⁻¹ * sn := by
          rw [spectralNorm_svdV11_inv_transpose hmn hcond hD, spectralNorm_svdDiagScale hcond]
  have hsqrt : Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) = (tlsAlpha A b)⁻¹ := by
    rw [add_comm, tlsAlpha_inv]
  rw [riceAbsCond_tlsMap_eq_svd hmn hpos hcond hD, hsqrt, simpleTLSLower_def, simpleTLSUpper_def]
  exact ⟨mul_le_mul_of_nonneg_left hlow_norm hα_inv_pos.le,
    (mul_le_mul_of_nonneg_left hhigh_norm hα_inv_pos.le).trans_eq (by ring)⟩

/-- Tightness of the simple bounds when $\frac{1}{2} < \alpha < 1$:
$s_n < \underline{\kappa} < \bar{\kappa} < 4 s_n$ and $\bar{\kappa} < 4 \underline{\kappa}$. -/
theorem simple_tls_cond_tight_of_half_lt_alpha {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hα_low : 1 / 2 < tlsAlpha A b) (hα_high : tlsAlpha A b < 1) :
    svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ < simpleTLSLower A b ∧
      simpleTLSUpper A b < 4 * svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
        ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ∧
      simpleTLSLower A b < simpleTLSUpper A b ∧
      simpleTLSUpper A b < 4 * simpleTLSLower A b := by
  let α := tlsAlpha A b
  let sn := svdDiagScale A b ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hα_pos : 0 < α := tlsAlpha_pos A b
  have hsn_pos : 0 < sn := svdDiagScale_diag_pos hcond _
  have h1_lt : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_high
  have hlt_2 : α⁻¹ < 2 := by
    simpa only [one_div, inv_inv] using inv_strictAnti₀ (by norm_num) hα_low
  have hsq_lt_4 : α⁻¹ ^ 2 < 4 := by
    have hpow := pow_lt_pow_left₀ hlt_2 (inv_pos.mpr hα_pos).le two_ne_zero
    linarith
  have hlow_pos : 0 < α⁻¹ * sn := mul_pos (inv_pos.mpr hα_pos) hsn_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [simpleTLSLower_def, one_mul] using mul_lt_mul_of_pos_right h1_lt hsn_pos
  · simpa only [simpleTLSUpper_def] using mul_lt_mul_of_pos_right hsq_lt_4 hsn_pos
  · rw [simpleTLSLower_def, simpleTLSUpper_def, sq, mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right h1_lt hlow_pos
  · rw [simpleTLSUpper_def, simpleTLSLower_def, sq, mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_trans hlt_2 (by norm_num)) hlow_pos

end SimpleBounds

/-! ### 4. Constructive CS Decomposition of `V` and Singular Structure of `V_{11}` -/

section CSDecomposition

private lemma norm_toLp_smul_inv_eq_one {n : ℕ} {v : Fin n → ℝ} {s : ℝ} (hs : 0 < s)
    (hv : v ⬝ᵥ v = s ^ 2) : ‖(WithLp.toLp 2 (s⁻¹ • v) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have hsum : (∑ i : Fin n, ‖(s⁻¹ • v) i‖ ^ 2) = s⁻¹ ^ 2 * (v ⬝ᵥ v) := by
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (∑ i : Fin n, ‖(s⁻¹ • v) i‖ ^ 2) = 1
  rw [hsum, hv, ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow]

/-- Flipping the sign of column `Fin.last n` of `D.U` and `D.V` if needed produces a thin SVD
`D'` of `[A | b]` with `D'.V (Fin.last n) (Fin.last n) = -tlsAlpha A b`, leaving `svdV11 D.V` and
the first `n` entries of the last row of `D.V` unchanged. -/
theorem exists_isThinSVD_last_eq_neg_tlsAlpha {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    ∃ D' : Matrix.CompactSVD m (n + 1) (n + 1),
      IsThinSVD D' (augMat A b) ∧
      D'.V (Fin.last n) (Fin.last n) = -tlsAlpha A b ∧
      svdV11 D'.V = svdV11 D.V ∧
      ∀ j : Fin n, D'.V (Fin.last n) j.castSucc = D.V (Fin.last n) j.castSucc := by
  let ε : ℝ := if D.V (Fin.last n) (Fin.last n) = -tlsAlpha A b then 1 else -1
  let sgn : Fin (n + 1) → ℝ := fun k ↦ if k = Fin.last n then ε else 1
  have hsgn_sq : ∀ k : Fin (n + 1), sgn k ^ 2 = 1 := fun k ↦ by
    dsimp [sgn, ε]; split_ifs <;> norm_num
  let D' : Matrix.CompactSVD m (n + 1) (n + 1) :=
    ⟨Matrix.of fun i k ↦ sgn k * D.U i k, D.s, Matrix.of fun j k ↦ sgn k * D.V j k⟩
  have horth : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin (n + 1)) ℝ), Mᵀ * M = 1 →
      (Matrix.of fun i k ↦ sgn k * M i k)ᵀ * (Matrix.of fun i k ↦ sgn k * M i k) = 1 := by
    intro p M hM
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hmul : ∑ i : Fin p, (sgn k₁ * M i k₁) * (sgn k₂ * M i k₂) =
        sgn k₁ * sgn k₂ * (Mᵀ * M) k₁ k₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hM, Matrix.one_apply]
    split_ifs with hk
    · subst hk; simpa only [← sq, mul_one] using hsgn_sq k₁
    · ring
  have hD'_U : D'.Uᵀ * D'.U = 1 := horth D.U ((isThinSVD_iff D (augMat A b)).mp hD).1
  have hD'_V : D'.Vᵀ * D'.V = 1 := horth D.V ((isThinSVD_iff D (augMat A b)).mp hD).2.1
  have hD'_eval : augMat A b = D'.eval := by
    ext i j
    rw [((isThinSVD_iff D (augMat A b)).mp hD).2.2.2.1,
      Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc D.U i k * D.s k * D.V j k
        = (sgn k ^ 2) * (D.U i k * D.s k * D.V j k) := by rw [hsgn_sq k, one_mul]
      _ = (sgn k * D.U i k) * D.s k * (sgn k * D.V j k) := by ring
  have hD'_thin : IsThinSVD D' (augMat A b) :=
    (isThinSVD_iff D' (augMat A b)).mpr ⟨hD'_U, hD'_V, hD.1.2.2.1, hD'_eval, hD.2⟩
  have hlast : D'.V (Fin.last n) (Fin.last n) = -tlsAlpha A b := by
    have habs := abs_V_last_last_eq_tlsAlpha hmn hcond hD
    simp only [D', Matrix.of_apply, sgn, ↓reduceIte]
    rcases abs_eq (tlsAlpha_pos A b).le |>.mp habs with hpos | hneg
    · simp [ε, hpos]
    · simp [ε, hneg]
  exact ⟨D', hD'_thin, hlast,
    by ext i j; simp [D', svdV11_apply, sgn, (Fin.castSucc_lt_last j).ne],
    fun j ↦ by simp [D', sgn, (Fin.castSucc_lt_last j).ne]⟩

/-- **Constructive CS decomposition for any orthogonal matrix** $V \in \mathrm{O}(n+1)$ with
$V_{n+1, n+1} = -\alpha$ and $0 < \alpha < 1$: constructs orthogonal matrices
$\bar{U}, \bar{V} \in \mathrm{O}(n)$ realizing the SVD of $V_{11}$, the last row and column of $V$,
the singular triplet $(\alpha, \bar{u}_n, \bar{v}_n)$, and the inverse-transpose SVD of
$V_{11}^{-T}$. -/
theorem csDecomp_of_isOrthogonal {n : ℕ} [NeZero n]
    {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hV_last : V (Fin.last n) (Fin.last n) = -α) :
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ∃ Ubar Vbar : Matrix (Fin n) (Fin n) ℝ,
      Ubar ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Vbar ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      svdV11 V =
        Ubar * Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α) * Vbarᵀ ∧
      (∀ i : Fin n, V i.castSucc (Fin.last n) = Real.sqrt (1 - α ^ 2) * Ubar i lastIdx) ∧
      (∀ j : Fin n, V (Fin.last n) j.castSucc = Real.sqrt (1 - α ^ 2) * Vbar j lastIdx) ∧
      svdV11 V *ᵥ (fun j ↦ Vbar j lastIdx) = α • (fun i ↦ Ubar i lastIdx) ∧
      (svdV11 V)ᵀ *ᵥ (fun i ↦ Ubar i lastIdx) = α • (fun j ↦ Vbar j lastIdx) ∧
      (Matrix.toEuclideanLin (svdV11 V)).singularValues lastIdx = α ∧
      (svdV11 V)⁻¹ᵀ =
        Ubar * Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α⁻¹) * Vbarᵀ := by
  intro lastIdx
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp hV
  let V₁₁ := svdV11 V
  let c₁ : Fin n → ℝ := fun i ↦ V i.castSucc (Fin.last n)
  let r₁ : Fin n → ℝ := fun j ↦ V (Fin.last n) j.castSucc
  let s : ℝ := Real.sqrt (1 - α ^ 2)
  have h1α : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1α
  have hs_sq : s ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α.le
  have hc₁_dot : c₁ ⬝ᵥ c₁ = s ^ 2 := by
    have h := congrFun (congrFun hVtV (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at h
    simp only [Matrix.transpose_apply, hV_last] at h
    change (∑ i : Fin n, V i.castSucc (Fin.last n) * V i.castSucc (Fin.last n)) = s ^ 2
    linarith
  have hr₁_dot : r₁ ⬝ᵥ r₁ = s ^ 2 := by
    have h := congrFun (congrFun hVV (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at h
    simp only [Matrix.transpose_apply, hV_last] at h
    change (∑ j : Fin n, V (Fin.last n) j.castSucc * V (Fin.last n) j.castSucc) = s ^ 2
    linarith
  have hV11_r₁ : V₁₁ *ᵥ r₁ = α • c₁ := by
    ext i
    have h := congrFun (congrFun hVV i.castSucc) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne] at h
    simp only [Matrix.transpose_apply, hV_last] at h
    change ∑ j : Fin n, V i.castSucc j.castSucc * V (Fin.last n) j.castSucc =
      α * V i.castSucc (Fin.last n)
    linarith
  have hV11T_c₁ : V₁₁ᵀ *ᵥ c₁ = α • r₁ := by
    ext j
    have h := congrFun (congrFun hVtV j.castSucc) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne] at h
    simp only [Matrix.transpose_apply, hV_last] at h
    change ∑ i : Fin n, V i.castSucc j.castSucc * V i.castSucc (Fin.last n) =
      α * V (Fin.last n) j.castSucc
    linarith
  have hV11T_V11 : V₁₁ᵀ * V₁₁ = 1 - Matrix.vecMulVec r₁ r₁ := by
    ext i j
    have h := congrFun (congrFun hVtV i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply] at h
    simp only [Matrix.transpose_apply, Fin.castSucc_inj] at h
    change (∑ k : Fin n, V k.castSucc i.castSucc * V k.castSucc j.castSucc) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j - r₁ i * r₁ j
    simp only [Matrix.one_apply]
    linarith
  let u_last : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (s⁻¹ • c₁)
  let v_last : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (s⁻¹ • r₁)
  have hu_norm : ‖u_last‖ = 1 := norm_toLp_smul_inv_eq_one hs_pos hc₁_dot
  have hv_norm : ‖v_last‖ = 1 := norm_toLp_smul_inv_eq_one hs_pos hr₁_dot
  have hv_ne : v_last ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ one_ne_zero)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {v_last})ᗮ
  have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v_last})
  rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hdim_sum
  let eW : OrthonormalBasis (Fin (n - 1)) ℝ W := (stdOrthonormalBasis ℝ W).reindex
    (Fintype.equivFinOfCardEq (by simp [W, Nat.eq_sub_of_add_eq' hdim_sum]))
  let vVec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 < n - 1 then (eW ⟨k.1, hk⟩ : EuclideanSpace ℝ (Fin n)) else v_last
  let uVec : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 < n - 1 then V₁₁.toEuclideanLin (eW ⟨k.1, hk⟩ : EuclideanSpace ℝ (Fin n))
    else u_last
  have hlast_eq : ∀ k : Fin n, ¬ k.1 < n - 1 → k = lastIdx := fun k hk ↦
    Fin.ext (by dsimp [lastIdx]; have := k.2; have := NeZero.pos n; omega)
  have hV11T_u_last : V₁₁ᵀ.toEuclideanLin u_last = α • v_last := by
    apply WithLp.ofLp_injective 2
    change V₁₁ᵀ *ᵥ (s⁻¹ • c₁) = α • (s⁻¹ • r₁)
    rw [Matrix.mulVec_smul, hV11T_c₁, smul_comm]
  have hV11_v_last : V₁₁.toEuclideanLin v_last = α • u_last := by
    apply WithLp.ofLp_injective 2
    change V₁₁ *ᵥ (s⁻¹ • r₁) = α • (s⁻¹ • c₁)
    rw [Matrix.mulVec_smul, hV11_r₁, smul_comm]
  have hvVec_ortho : ∀ k₁ k₂ : Fin n, ⟪vVec k₁, vVec k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    by_cases hk₁ : k₁.1 < n - 1 <;> by_cases hk₂ : k₂.1 < n - 1
    · simp only [vVec, hk₁, ↓reduceDIte, hk₂]
      simpa only [Submodule.coe_inner, Fin.ext_iff] using
        (orthonormal_iff_ite.mp eW.orthonormal) ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩
    · simp only [vVec, hk₁, ↓reduceDIte, hk₂, show k₁ ≠ k₂ from fun h ↦ hk₂ (h ▸ hk₁), ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self v_last)
        (show (eW ⟨k₁.1, hk₁⟩ : EuclideanSpace ℝ (Fin n)) ∈ (Submodule.span ℝ {v_last})ᗮ from
          (eW ⟨k₁.1, hk₁⟩).2)
    · simp only [vVec, hk₁, ↓reduceDIte, hk₂, show k₁ ≠ k₂ from fun h ↦ hk₁ (h.symm ▸ hk₂),
        ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v_last)
        (show (eW ⟨k₂.1, hk₂⟩ : EuclideanSpace ℝ (Fin n)) ∈ (Submodule.span ℝ {v_last})ᗮ from
          (eW ⟨k₂.1, hk₂⟩).2)
    · simp only [vVec, hk₂, ↓reduceDIte,
        (hlast_eq k₁ hk₁).trans (hlast_eq k₂ hk₂).symm, ↓reduceIte, real_inner_self_eq_norm_sq,
        hv_norm, one_pow]
  have huVec_ortho : ∀ k₁ k₂ : Fin n, ⟪uVec k₁, uVec k₂⟫_ℝ = if k₁ = k₂ then 1 else 0 := by
    intro k₁ k₂
    by_cases hk₁ : k₁.1 < n - 1 <;> by_cases hk₂ : k₂.1 < n - 1
    · let w₁ := (eW ⟨k₁.1, hk₁⟩ : EuclideanSpace ℝ (Fin n))
      let w₂ := (eW ⟨k₂.1, hk₂⟩ : EuclideanSpace ℝ (Fin n))
      have hw₁ : ⟪v_last, w₁⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v_last)
          (show w₁ ∈ (Submodule.span ℝ {v_last})ᗮ from (eW ⟨k₁.1, hk₁⟩).2)
      have hw₂ : ⟪v_last, w₂⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v_last)
          (show w₂ ∈ (Submodule.span ℝ {v_last})ᗮ from (eW ⟨k₂.1, hk₂⟩).2)
      have hvv_act : ⟪(Matrix.vecMulVec r₁ r₁).toEuclideanLin w₁, w₂⟫_ℝ = 0 := by
        have hdot : ∀ w : EuclideanSpace ℝ (Fin n), ⟪v_last, w⟫_ℝ = 0 → r₁ ⬝ᵥ w.ofLp = 0 := by
          intro w hw
          have hr₁_eq : r₁ = s • v_last.ofLp := by
            ext l; simp [v_last]; field_simp [hs_pos.ne']
          rw [hr₁_eq, smul_dotProduct, smul_eq_mul,
            show v_last.ofLp ⬝ᵥ w.ofLp = ⟪v_last, w⟫_ℝ from by
              simp [dotProduct, PiLp.inner_apply, mul_comm], hw, mul_zero]
        have hsum : ⟪(Matrix.vecMulVec r₁ r₁).toEuclideanLin w₁, w₂⟫_ℝ =
            (r₁ ⬝ᵥ w₁.ofLp) * (r₁ ⬝ᵥ w₂.ofLp) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
          calc ∑ x : Fin n, w₂.ofLp x * ∑ j : Fin n, r₁ x * r₁ j * w₁.ofLp j
              = ∑ x : Fin n, (r₁ x * w₂.ofLp x) * ∑ j : Fin n, r₁ j * w₁.ofLp j := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ x : Fin n, r₁ x * w₂.ofLp x) * (∑ j : Fin n, r₁ j * w₁.ofLp j) :=
                  (Finset.sum_mul _ _ _).symm
            _ = (r₁ ⬝ᵥ w₁.ofLp) * (r₁ ⬝ᵥ w₂.ofLp) := by rw [mul_comm]; rfl
        rw [hsum, hdot w₁ hw₁, hdot w₂ hw₂, mul_zero]
      have h1_w1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin w₁ = w₁ :=
        WithLp.ofLp_injective 2 (by simp)
      simp only [uVec, hk₁, ↓reduceDIte, hk₂]
      change ⟪V₁₁.toEuclideanLin w₁, V₁₁.toEuclideanLin w₂⟫_ℝ = _
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, ← Matrix.mul_toEuclideanLin_apply,
        hV11T_V11, map_sub, LinearMap.sub_apply, h1_w1, inner_sub_left, hvv_act, sub_zero]
      simpa only [w₁, w₂, Submodule.coe_inner, Fin.ext_iff] using
        (orthonormal_iff_ite.mp eW.orthonormal) ⟨k₁.1, hk₁⟩ ⟨k₂.1, hk₂⟩
    · simp only [uVec, hk₁, ↓reduceDIte, hk₂, show k₁ ≠ k₂ from fun h ↦ hk₂ (h ▸ hk₁), ↓reduceIte]
      rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_inner_transpose, hV11T_u_last,
        inner_smul_left, Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_span_singleton_self v_last)
          (show (eW ⟨k₁.1, hk₁⟩ : EuclideanSpace ℝ (Fin n)) ∈ (Submodule.span ℝ {v_last})ᗮ from
            (eW ⟨k₁.1, hk₁⟩).2), mul_zero]
    · simp only [uVec, hk₁, ↓reduceDIte, hk₂, show k₁ ≠ k₂ from fun h ↦ hk₁ (h.symm ▸ hk₂),
        ↓reduceIte]
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, hV11T_u_last, inner_smul_left,
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v_last)
          (show (eW ⟨k₂.1, hk₂⟩ : EuclideanSpace ℝ (Fin n)) ∈ (Submodule.span ℝ {v_last})ᗮ from
            (eW ⟨k₂.1, hk₂⟩).2), mul_zero]
    · simp only [uVec, hk₂, ↓reduceDIte,
        (hlast_eq k₁ hk₁).trans (hlast_eq k₂ hk₂).symm, ↓reduceIte, real_inner_self_eq_norm_sq,
        hu_norm, one_pow]
  let Ubar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (uVec k).ofLp i
  let Vbar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k ↦ (vVec k).ofLp j
  have hmem_ortho : ∀ {f : Fin n → EuclideanSpace ℝ (Fin n)},
      (∀ k₁ k₂, ⟪f k₁, f k₂⟫_ℝ = if k₁ = k₂ then 1 else 0) →
      (Matrix.of fun i k ↦ (f k).ofLp i) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro f hf
    refine (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_
    ext k₁ k₂
    have hdot : ((Matrix.of fun i k ↦ (f k).ofLp i)ᵀ *
        Matrix.of fun i k ↦ (f k).ofLp i) k₁ k₂ = ⟪f k₁, f k₂⟫_ℝ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot, hf k₁ k₂, Matrix.one_apply]
  have hUbar_mem : Ubar ∈ Matrix.orthogonalGroup (Fin n) ℝ := hmem_ortho huVec_ortho
  have hVbar_mem : Vbar ∈ Matrix.orthogonalGroup (Fin n) ℝ := hmem_ortho hvVec_ortho
  let d : Fin n → ℝ := fun i ↦ if i.1 < n - 1 then 1 else α
  let Dα : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
  let Dα_inv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if i.1 < n - 1 then 1 else α⁻¹
  have hV11_mul_Vbar : V₁₁ * Vbar = Ubar * Dα := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    by_cases hk : k.1 < n - 1
    · simp only [d, hk, ↓reduceIte, mul_one, Ubar, Matrix.of_apply, uVec, ↓reduceDIte]
      change (∑ j : Fin n, V₁₁ i j * (vVec k).ofLp j) =
        (V₁₁.toEuclideanLin (eW ⟨k.1, hk⟩ : EuclideanSpace ℝ (Fin n))).ofLp i
      simp [vVec, hk, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · simp only [d, hk, ↓reduceIte, Ubar, Matrix.of_apply, uVec, ↓reduceDIte]
      have hact := congrFun (congrArg WithLp.ofLp hV11_v_last) i
      simpa only [vVec, hk, ↓reduceDIte, Vbar, Matrix.of_apply, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm α] using hact
  have hVbar_mul_VbarT : Vbar * Vbarᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVbar_mem
  have hUbar_mul_UbarT : Ubar * Ubarᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hUbar_mem
  have hVbarT_mul_Vbar : Vbarᵀ * Vbar = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVbar_mem
  have hV11_svd : V₁₁ = Ubar * Dα * Vbarᵀ := by
    calc V₁₁ = V₁₁ * (Vbar * Vbarᵀ) := by rw [hVbar_mul_VbarT, Matrix.mul_one]
      _ = (V₁₁ * Vbar) * Vbarᵀ := (Matrix.mul_assoc V₁₁ Vbar Vbarᵀ).symm
      _ = Ubar * Dα * Vbarᵀ := by rw [hV11_mul_Vbar]
  have hnot : ¬ lastIdx.1 < n - 1 := by simp [lastIdx]
  have hc₁_eq : ∀ i : Fin n, V i.castSucc (Fin.last n) = s * Ubar i lastIdx := fun i ↦ by
    simp only [Ubar, Matrix.of_apply, uVec, hnot, ↓reduceDIte, u_last, Pi.smul_apply,
      smul_eq_mul, c₁]
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hr₁_eq : ∀ j : Fin n, V (Fin.last n) j.castSucc = s * Vbar j lastIdx := fun j ↦ by
    simp only [Vbar, Matrix.of_apply, vVec, hnot, ↓reduceDIte, v_last, Pi.smul_apply,
      smul_eq_mul, r₁]
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  have hcol_v : (fun j ↦ Vbar j lastIdx) = v_last.ofLp := by ext j; simp [Vbar, vVec, hnot]
  have hcol_u : (fun i ↦ Ubar i lastIdx) = u_last.ofLp := by ext i; simp [Ubar, uVec, hnot]
  have hsing : (Matrix.toEuclideanLin V₁₁).singularValues lastIdx = α := by
    let Uu : Matrix.unitaryGroup (Fin n) ℝ :=
      ⟨Ubar, Matrix.mem_unitaryGroup_iff.mpr (by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hUbar_mul_UbarT)⟩
    let Vu : Matrix.unitaryGroup (Fin n) ℝ :=
      ⟨Vbarᵀ, Matrix.mem_unitaryGroup_iff.mpr (by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_transpose] using hVbarT_mul_Vbar)⟩
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
      dsimp [d]; split_ifs
      · exact zero_le_one
      · exact hα_pos.le
    have hd_anti : Antitone d := fun i j hij ↦ by
      dsimp [d]
      by_cases hi : i.1 < n - 1 <;> by_cases hj : j.1 < n - 1 <;> simp only [hi, hj, ↓reduceIte]
      · exact le_rfl
      · exact hα_lt.le
      · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
      · exact le_rfl
    have hspec := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      V₁₁ d hd_nonneg hd_anti Uu Vu (by simpa [Uu, Vu, Dα, Matrix.mul_assoc] using hV11_svd)
      lastIdx
    simpa [d, lastIdx] using hspec
  have hV11_invT : V₁₁⁻¹ᵀ = Ubar * Dα_inv * Vbarᵀ := by
    let M := Ubar * Dα_inv * Vbarᵀ
    have hDD : Dα * Dα_inv = 1 := by
      ext i j
      simp only [Dα, Dα_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.one_apply, d]
      split_ifs <;> simp [hα_pos.ne']
    have hV11_MT : V₁₁ * Mᵀ = 1 := by
      have hDinvT : Dα_invᵀ = Dα_inv := Matrix.diagonal_transpose _
      have hMT : Mᵀ = Vbar * Dα_inv * Ubarᵀ := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hDinvT, Matrix.mul_assoc]
      calc V₁₁ * Mᵀ
          = Ubar * Dα * (Vbarᵀ * Vbar) * Dα_inv * Ubarᵀ := by
              rw [hV11_svd, hMT]; simp only [Matrix.mul_assoc]
        _ = Ubar * (Dα * Dα_inv) * Ubarᵀ := by
              rw [hVbarT_mul_Vbar, Matrix.mul_one, Matrix.mul_assoc Ubar Dα Dα_inv]
        _ = 1 := by rw [hDD, Matrix.mul_one, hUbar_mul_UbarT]
    rw [Matrix.inv_eq_right_inv hV11_MT, Matrix.transpose_transpose]
  exact ⟨Ubar, Vbar, hUbar_mem, hVbar_mem, hV11_svd, hc₁_eq, hr₁_eq,
    by rw [hcol_v, hcol_u]; exact congrArg WithLp.ofLp hV11_v_last,
    by rw [hcol_v, hcol_u]; exact congrArg WithLp.ofLp hV11T_u_last, hsing, hV11_invT⟩

/-- **CS decomposition applied to any thin SVD `D` of `[A | b]`**: produces orthogonal
$\bar{U}, \bar{V} \in \mathrm{O}(n)$ realizing the SVD of $V_{11}$, the last row of $V$, the
singular triplet $(\alpha, \bar{u}_n, \bar{v}_n)$, and $V_{11}^{-T}$. -/
theorem csDecomp_of_isThinSVD {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let α := tlsAlpha A b
    ∃ Ubar Vbar : Matrix (Fin n) (Fin n) ℝ,
      Ubar ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Vbar ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      svdV11 D.V =
        Ubar * Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α) * Vbarᵀ ∧
      (∃ ε ∈ ({1, -1} : Set ℝ), D.V (Fin.last n) (Fin.last n) = -ε * α ∧
        ∀ i : Fin n, D.V i.castSucc (Fin.last n) = ε * Real.sqrt (1 - α ^ 2) * Ubar i lastIdx) ∧
      (∀ j : Fin n, D.V (Fin.last n) j.castSucc = Real.sqrt (1 - α ^ 2) * Vbar j lastIdx) ∧
      svdV11 D.V *ᵥ (fun j ↦ Vbar j lastIdx) = α • (fun i ↦ Ubar i lastIdx) ∧
      (svdV11 D.V)ᵀ *ᵥ (fun i ↦ Ubar i lastIdx) = α • (fun j ↦ Vbar j lastIdx) ∧
      (Matrix.toEuclideanLin (svdV11 D.V)).singularValues lastIdx = α ∧
      (svdV11 D.V)⁻¹ᵀ =
        Ubar * Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α⁻¹) * Vbarᵀ := by
  intro lastIdx α
  obtain ⟨D', hD', hD'_last, hV11_eq, hrow_eq⟩ := exists_isThinSVD_last_eq_neg_tlsAlpha hmn hcond hD
  obtain ⟨Ubar, Vbar, hUbar, hVbar, hsvd, hc₁, hr₁, hmv, hmvT, hsing, hinvT⟩ :=
    csDecomp_of_isOrthogonal hD'.mem_orthogonalGroup_V (tlsAlpha_pos A b)
      ((tlsAlpha_lt_one_iff A b).mpr hx) hD'_last
  rw [hV11_eq] at hsvd hmv hmvT hsing hinvT
  have hr₁' : ∀ j : Fin n, D.V (Fin.last n) j.castSucc = Real.sqrt (1 - α ^ 2) * Vbar j lastIdx :=
    fun j ↦ by rw [← hrow_eq j]; exact hr₁ j
  have hcol_sign : ∃ ε ∈ ({1, -1} : Set ℝ), D.V (Fin.last n) (Fin.last n) = -ε * α ∧
      ∀ i : Fin n, D.V i.castSucc (Fin.last n) = ε * Real.sqrt (1 - α ^ 2) * Ubar i lastIdx := by
    obtain ⟨s, hs, hcol⟩ := rightSingularVec_last_eq hmn hcond hD
    have hV_last : D.V (Fin.last n) (Fin.last n) = -s * α := by
      have h0 := hcol (Fin.last n)
      rw [Fin.snoc_last, ← tlsAlpha_def] at h0
      rw [h0]; ring
    obtain ⟨s', hs', hcol'⟩ := rightSingularVec_last_eq hmn hcond hD'
    have hs'_eq : s' = 1 := by
      have h0 := hcol' (Fin.last n)
      rw [Fin.snoc_last, ← tlsAlpha_def, hD'_last] at h0
      rcases hs' with rfl | rfl
      · rfl
      · exfalso; linarith [tlsAlpha_pos A b]
    have hx_eq : ∀ i : Fin n, (tlsSolution A b).ofLp i * α =
        Real.sqrt (1 - α ^ 2) * Ubar i lastIdx := fun i ↦ by
      have hi := hcol' i.castSucc
      rw [Fin.snoc_castSucc, hs'_eq, one_mul, ← tlsAlpha_def, hc₁ i] at hi
      linarith
    refine ⟨s, hs, hV_last, fun i ↦ ?_⟩
    have hi := hcol i.castSucc
    rw [Fin.snoc_castSucc, ← tlsAlpha_def] at hi
    rw [hi, mul_assoc,
      show tlsAlpha A b * (tlsSolution A b).ofLp i = (tlsSolution A b).ofLp i * α from
        mul_comm _ _, hx_eq i]
    ring
  exact ⟨Ubar, Vbar, hUbar, hVbar, hsvd, hcol_sign, hr₁', hmv, hmvT, hsing, hinvT⟩

end CSDecomposition

/-! ### 5. Orthogonal-Image Spectral Norm Lemma -/

section OrthogonalSumNorm

/-- **Orthogonal-image spectral norm lemma**: if $A_1^T A_2 = O$, then
$\frac{1}{2} (\|A_1\|_2 + \|A_2\|_2) \le \|A_1 + A_2\|_2$. -/
theorem spectralNorm_add_ge_half_of_transpose_mul_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A₁ A₂ : Matrix m n ℝ} (h : A₁ᵀ * A₂ = 0) :
    (1 / 2 : ℝ) * (Matrix.spectralNorm A₁ + Matrix.spectralNorm A₂) ≤
      Matrix.spectralNorm (A₁ + A₂) := by
  by_cases hn : Nonempty n
  · have horth : ∀ x : EuclideanSpace ℝ n,
        ‖(A₁ + A₂).toEuclideanLin x‖ ^ 2 =
          ‖A₁.toEuclideanLin x‖ ^ 2 + ‖A₂.toEuclideanLin x‖ ^ 2 := by
      intro x
      have hinner : ⟪A₁.toEuclideanLin x, A₂.toEuclideanLin x⟫_ℝ = 0 := by
        have hsum1 :
            (∑ i : m, (∑ j : n, A₁ i j * x.ofLp j) * (∑ k : n, A₂ i k * x.ofLp k)) =
              ∑ j : n, ∑ k : n, ∑ i : m, x.ofLp j * (A₁ i j * A₂ i k * x.ofLp k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        calc ⟪A₁.toEuclideanLin x, A₂.toEuclideanLin x⟫_ℝ
            = ∑ i : m, (∑ j : n, A₁ i j * x.ofLp j) * (∑ k : n, A₂ i k * x.ofLp k) := by
                simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                  Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
                exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ j : n, ∑ k : n, ∑ i : m, x.ofLp j * (A₁ i j * A₂ i k * x.ofLp k) := hsum1
          _ = ∑ j : n, x.ofLp j * ((A₁ᵀ * A₂) *ᵥ x.ofLp) j := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
                  Finset.mul_sum, Finset.sum_mul]
          _ = 0 := by simp [h]
      have hinner2 : ⟪A₂.toEuclideanLin x, A₁.toEuclideanLin x⟫_ℝ = 0 := by
        rw [real_inner_comm, hinner]
      rw [map_add, LinearMap.add_apply, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_add_right, hinner, hinner2]
      simp
    have hle : ∀ (B : Matrix m n ℝ),
        (∀ x : EuclideanSpace ℝ n, ‖B.toEuclideanLin x‖ ≤ ‖(A₁ + A₂).toEuclideanLin x‖) →
        spectralNorm B ≤ spectralNorm (A₁ + A₂) := fun B hB ↦ by
      let x := B.l2OpNormMaximizer
      have hx_norm : ‖x‖ = 1 := B.norm_l2OpNormMaximizer
      have hB_eq : spectralNorm B = ‖B.toEuclideanLin x‖ := by
        open scoped Matrix.Norms.L2Operator in
        rw [spectralNorm_eq_l2OpNorm, ← B.norm_toEuclideanLin_l2OpNormMaximizer]
      rw [hB_eq]
      exact (hB x).trans ((norm_toEuclideanLin_le_spectralNorm (A₁ + A₂) x).trans_eq
        (by rw [hx_norm, mul_one]))
    have h1 : spectralNorm A₁ ≤ spectralNorm (A₁ + A₂) := hle A₁ fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [horth x]; linarith [sq_nonneg ‖A₂.toEuclideanLin x‖])
    have h2 : spectralNorm A₂ ≤ spectralNorm (A₁ + A₂) := hle A₂ fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [horth x]; linarith [sq_nonneg ‖A₁.toEuclideanLin x‖])
    linarith
  · rw [not_nonempty_iff] at hn
    have h0 : ∀ B : Matrix m n ℝ, spectralNorm B = 0 := fun B ↦ by
      rw [spectralNorm_def]
      exact le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ by
        simp [Subsingleton.elim x 0]) (norm_nonneg _)
    simp [h0]

end OrthogonalSumNorm

/-! ### 6. Sharp Bounds on `‖V_{11}^{-T} \bar{S}‖_2` and Factor-of-Four Tightness -/

section SharpSVDBounds

/-- Sharp lower bound $\underline{c}$ on $\|V_{11}^{-T} \bar{S}\|_2$. -/
noncomputable def sharpSVDLhs {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / Real.sqrt (1 - α ^ 2) +
      Real.sqrt (1 - α ^ 2 - β ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2) /
        Real.sqrt (1 - α ^ 2) * s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)

/-- Definitional expansion of `sharpSVDLhs`. -/
theorem sharpSVDLhs_def {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) :
    sharpSVDLhs β s α =
      (1 / 2 : ℝ) *
        (α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / Real.sqrt (1 - α ^ 2) +
          Real.sqrt (1 - α ^ 2 - β ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ^ 2) /
            Real.sqrt (1 - α ^ 2) * s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) := rfl

/-- Sharp upper bound $\bar{c}$ on $\|V_{11}^{-T} \bar{S}\|_2$. -/
noncomputable def sharpSVDRhs {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) : ℝ :=
  α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / Real.sqrt (1 - α ^ 2) +
    s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- Definitional expansion of `sharpSVDRhs`. -/
theorem sharpSVDRhs_def {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) :
    sharpSVDRhs β s α =
      α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / Real.sqrt (1 - α ^ 2) +
        s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := rfl

/-- Nonnegativity of `sharpSVDLhs` when $0 \le \alpha$ and $0 \le s_n$. -/
theorem sharpSVDLhs_nonneg {n : ℕ} [NeZero n] (β s : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsn : 0 ≤ s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 ≤ sharpSVDLhs β s α := by
  rw [sharpSVDLhs_def]; positivity

/-- Nonnegativity of `sharpSVDRhs` when $0 \le \alpha$ and $0 \le s_n$. -/
theorem sharpSVDRhs_nonneg {n : ℕ} [NeZero n] (β s : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsn : 0 ≤ s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 ≤ sharpSVDRhs β s α := by
  rw [sharpSVDRhs_def]; positivity

private lemma spectralNorm_single_row {n : ℕ} (i₀ : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    spectralNorm (Matrix.of fun i j : Fin n ↦ if i = i₀ then y.ofLp j else 0) = ‖y‖ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₀ then y.ofLp j else 0
  have hact : ∀ x : EuclideanSpace ℝ (Fin n), ‖B.toEuclideanLin x‖ = |⟪y, x⟫_ℝ| := by
    intro x
    have hsq : ‖B.toEuclideanLin x‖ ^ 2 = ⟪y, x⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n,
          ‖B.toEuclideanLin x i‖ ^ 2 = if i = i₀ then ⟪y, x⟫_ℝ ^ 2 else 0 := fun i ↦ by
        have hi : (B.toEuclideanLin x).ofLp i = if i = i₀ then ⟪y, x⟫_ℝ else 0 := by
          simp only [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          split_ifs
          · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          · simp
        change ‖(B.toEuclideanLin x).ofLp i‖ ^ 2 = _
        rw [hi]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (hsq.trans (sq_abs _).symm)
  refine le_antisymm ?_ ?_
  · rw [spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun x ↦ ?_
    change ‖B.toEuclideanLin x‖ ≤ ‖y‖ * ‖x‖
    rw [hact x]; exact abs_real_inner_le_norm y x
  · by_cases hy : y = 0
    · simp [hy, spectralNorm_nonneg]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy_pos.ne']
      have hBu : ‖B.toEuclideanLin u‖ = ‖y‖ := by
        rw [hact u, inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hy_pos.le), abs_of_nonneg (sq_nonneg _)]
        field_simp [hy_pos.ne']
      calc ‖y‖ = ‖B.toEuclideanLin u‖ := hBu.symm
        _ ≤ spectralNorm B * ‖u‖ := norm_toEuclideanLin_le_spectralNorm B u
        _ = spectralNorm B := by rw [hu_norm, mul_one]

/-- **Sharp lower and upper bounds on $\|V_{11}^{-T} \bar{S}\|_2$** for any orthogonal matrix
$V \in \mathrm{O}(n+1)$ with $V_{n+1, n+1} = -\alpha$, $0 < \alpha < 1$, and positive nondecreasing
diagonal entries $0 < \bar{s}_1 \le \dots \le \bar{s}_n$. -/
theorem svdNorm_diag_bounds {n : ℕ} [NeZero n]
    {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (hV_last : V (Fin.last n) (Fin.last n) = -α)
    {s : Fin n → ℝ} (hs_pos : ∀ i, 0 < s i) (hs_mono : Monotone s) :
    let β : Fin n → ℝ := fun j ↦ V (Fin.last n) j.castSucc
    sharpSVDLhs β s α ≤ Matrix.spectralNorm ((svdV11 V)⁻¹ᵀ * Matrix.diagonal s) ∧
      Matrix.spectralNorm ((svdV11 V)⁻¹ᵀ * Matrix.diagonal s) ≤ sharpSVDRhs β s α := by
  intro β
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  obtain ⟨Ubar, Vbar, hUbar, hVbar, -, -, hV_row, -, -, -, hV11_invT⟩ :=
    csDecomp_of_isOrthogonal hV hα_pos hα_lt hV_last
  let r := Real.sqrt (1 - α ^ 2)
  have h1α : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1α
  let D₁ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if i.1 < n - 1 then 0 else α⁻¹
  let D₂ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun i : Fin n ↦ if i.1 < n - 1 then 1 else 0
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
  let A₁ : Matrix (Fin n) (Fin n) ℝ := Ubar * D₁ * Vbarᵀ * S
  let A₂ : Matrix (Fin n) (Fin n) ℝ := Ubar * D₂ * Vbarᵀ * S
  have hD_sum : D₁ + D₂ =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 < n - 1 then 1 else α⁻¹) := by
    ext i j; simp only [D₁, D₂, Matrix.add_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  have hsplit : (svdV11 V)⁻¹ᵀ * S = A₁ + A₂ := by
    rw [hV11_invT, ← hD_sum, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have hA12 : A₁ᵀ * A₂ = 0 := by
    have hUbarT : Ubarᵀ * Ubar = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hUbar
    have hD12 : D₁ * D₂ = 0 := by
      ext i j; simp only [D₁, D₂, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Matrix.zero_apply]; split_ifs <;> simp
    have hD1T : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
    calc A₁ᵀ * A₂
        = Sᵀ * Vbar * D₁ᵀ * (Ubarᵀ * Ubar) * D₂ * Vbarᵀ * S := by
            simp only [A₁, A₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Sᵀ * Vbar * (D₁ * D₂) * Vbarᵀ * S := by
            rw [hUbarT, Matrix.mul_one, hD1T]; simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hD12]
  have hnot_last : ∀ i : Fin n, ¬ i.1 < n - 1 ↔ i = lastIdx := fun i ↦
    ⟨fun hi ↦ Fin.ext (by dsimp [lastIdx]; have := i.2; have := NeZero.pos n; omega),
      fun h ↦ by subst h; simp [lastIdx]⟩
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ α⁻¹ * (β j / r) * s j
  have hnorm_A1 : spectralNorm A₁ =
      α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / r := by
    have hA1_eq : A₁ = Ubar * (D₁ * Vbarᵀ * S) := by simp only [A₁, Matrix.mul_assoc]
    have hB1_eq : D₁ * Vbarᵀ * S =
        Matrix.of fun i j : Fin n ↦ if i = lastIdx then y.ofLp j else 0 := by
      ext i j
      rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [Matrix.transpose_apply, Matrix.of_apply, y]
      by_cases hi : i.1 < n - 1
      · simp [hi, (hnot_last i).not.mp (not_not.mpr hi)]
      · have heq : i = lastIdx := (hnot_last i).mp hi
        subst heq
        have hVβ : Vbar j lastIdx = β j / r := by
          have := hV_row j; change β j = r * Vbar j lastIdx at this
          field_simp [hr_pos.ne']; linarith
        simp only [hi, ↓reduceIte, hVβ]; ring
    have hy_norm : ‖y‖ = α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / r := by
      rw [EuclideanSpace.norm_eq]
      have hsum : (∑ j : Fin n, ‖y.ofLp j‖ ^ 2) =
          (α⁻¹ / r) ^ 2 * ∑ j : Fin n, β j ^ 2 * s j ^ 2 := by
        simp only [y, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg (inv_pos.mpr hα_pos).le hr_pos.le)]
      ring
    rw [hA1_eq, spectralNorm_orthogonal_mul hUbar, hB1_eq, spectralNorm_single_row, hy_norm]
  have hA2_upper : spectralNorm A₂ ≤ s lastIdx := by
    have hA2_eq : A₂ = Ubar * (D₂ * (Vbarᵀ * S)) := by simp only [A₂, Matrix.mul_assoc]
    have hD2_le : spectralNorm D₂ ≤ 1 := spectralNorm_diagonal_le zero_le_one fun i ↦ by
      split_ifs <;> norm_num
    have hS_eq : spectralNorm S = s lastIdx :=
      spectralNorm_diagonal_mono_nonneg (fun i ↦ (hs_pos i).le) hs_mono
    have hVbarT : Vbarᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
        simpa only [Matrix.transpose_transpose] using
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hVbar)
    rw [hA2_eq, spectralNorm_orthogonal_mul hUbar]
    calc spectralNorm (D₂ * (Vbarᵀ * S))
        ≤ spectralNorm D₂ * spectralNorm (Vbarᵀ * S) := spectralNorm_mul_le _ _
      _ = spectralNorm D₂ * spectralNorm S := by rw [spectralNorm_orthogonal_mul hVbarT]
      _ ≤ 1 * s lastIdx := mul_le_mul hD2_le hS_eq.le (spectralNorm_nonneg S) zero_le_one
      _ = s lastIdx := one_mul _
  have hA2_lower :
      Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r * s lastIdx ≤ spectralNorm A₂ := by
    let e_last : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single lastIdx 1
    have he_norm : ‖e_last‖ = 1 := by simp [e_last]
    have hUbarT : Ubarᵀ * Ubar = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hUbar
    have hA2_act : ‖A₂.toEuclideanLin e_last‖ =
        ‖(D₂ * Vbarᵀ * S).toEuclideanLin e_last‖ := by
      refine Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq ?_ e_last
      rw [show A₂ = Ubar * (D₂ * Vbarᵀ * S) from by simp only [A₂, Matrix.mul_assoc],
        Matrix.transpose_mul, Matrix.mul_assoc _ Ubarᵀ _, ← Matrix.mul_assoc Ubarᵀ Ubar _,
        hUbarT, Matrix.one_mul]
    have hvec : ∀ i : Fin n,
        ((D₂ * Vbarᵀ * S).toEuclideanLin e_last).ofLp i =
          if i.1 < n - 1 then s lastIdx * Vbar lastIdx i else 0 := fun i ↦ by
      change ((D₂ * Vbarᵀ * S) *ᵥ e_last.ofLp) i = _
      have he_single : e_last.ofLp = Pi.single lastIdx (1 : ℝ) := by
        simp [e_last, EuclideanSpace.single]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he_single,
        show S *ᵥ Pi.single lastIdx (1 : ℝ) = fun j ↦ if j = lastIdx then s lastIdx else 0 from by
          ext j; simp only [S, Matrix.mulVec_diagonal, Pi.single_apply, eq_comm]
          split_ifs with h <;> simp [h],
        show Vbarᵀ *ᵥ (fun j ↦ if j = lastIdx then s lastIdx else 0) =
            fun k ↦ s lastIdx * Vbar lastIdx k from by
          ext k; simp [Matrix.mulVec, dotProduct, mul_comm]]
      rw [Matrix.mulVec_diagonal]; split_ifs <;> simp [mul_comm]
    have hVbar_row : ∑ i : Fin n, Vbar lastIdx i ^ 2 = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hVbar) lastIdx)
        lastIdx
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
    have hVβ : Vbar lastIdx lastIdx = β lastIdx / r := by
      have := hV_row lastIdx; change β lastIdx = r * Vbar lastIdx lastIdx at this
      field_simp [hr_pos.ne']; linarith
    have hsum_sub :
        (∑ i : Fin n, (if i.1 < n - 1 then (s lastIdx * Vbar lastIdx i) ^ 2 else 0)) =
          s lastIdx ^ 2 * ((1 - α ^ 2 - β lastIdx ^ 2) / (1 - α ^ 2)) := by
      have hsplit_sum :
          (∑ i : Fin n, Vbar lastIdx i ^ 2) =
            (∑ i : Fin n, if i.1 < n - 1 then Vbar lastIdx i ^ 2 else 0) +
              Vbar lastIdx lastIdx ^ 2 := by
        have hpart : ∀ i : Fin n, Vbar lastIdx i ^ 2 =
            (if i.1 < n - 1 then Vbar lastIdx i ^ 2 else 0) +
              (if i = lastIdx then Vbar lastIdx i ^ 2 else 0) := fun i ↦ by
          by_cases hi : i.1 < n - 1
          · simp [hi, (hnot_last i).not.mp (not_not.mpr hi)]
          · have heq : i = lastIdx := (hnot_last i).mp hi
            subst heq; simp [hi]
        rw [Finset.sum_congr rfl fun i _ ↦ hpart i]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hrem : (∑ i : Fin n, if i.1 < n - 1 then Vbar lastIdx i ^ 2 else 0) =
          (1 - α ^ 2 - β lastIdx ^ 2) / (1 - α ^ 2) := by
        have hr2 : r ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α.le
        rw [hVbar_row, hVβ, div_pow, hr2] at hsplit_sum
        field_simp [h1α.ne'] at hsplit_sum ⊢; linarith
      calc (∑ i : Fin n, (if i.1 < n - 1 then (s lastIdx * Vbar lastIdx i) ^ 2 else 0))
          = s lastIdx ^ 2 * ∑ i : Fin n, if i.1 < n - 1 then Vbar lastIdx i ^ 2 else 0 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ = s lastIdx ^ 2 * ((1 - α ^ 2 - β lastIdx ^ 2) / (1 - α ^ 2)) := by rw [hrem]
    have hA2_norm_eq : ‖A₂.toEuclideanLin e_last‖ =
        Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r * s lastIdx := by
      rw [hA2_act, EuclideanSpace.norm_eq]
      have hsq_terms : ∀ i : Fin n,
          ‖((D₂ * Vbarᵀ * S).toEuclideanLin e_last) i‖ ^ 2 =
            if i.1 < n - 1 then (s lastIdx * Vbar lastIdx i) ^ 2 else 0 := fun i ↦ by
        rw [hvec i]
        split_ifs
        · simp [Real.norm_eq_abs, ← abs_mul]
        · simp
      simp_rw [hsq_terms]
      rw [hsum_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hs_pos lastIdx).le,
        Real.sqrt_div' _ h1α.le]
      change s lastIdx * (Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r) = _
      ring
    calc Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r * s lastIdx
        = ‖A₂.toEuclideanLin e_last‖ := hA2_norm_eq.symm
      _ ≤ spectralNorm A₂ * ‖e_last‖ := norm_toEuclideanLin_le_spectralNorm A₂ e_last
      _ = spectralNorm A₂ := by rw [he_norm, mul_one]
  refine ⟨?_, ?_⟩
  · have hhalf := spectralNorm_add_ge_half_of_transpose_mul_eq_zero hA12
    rw [hsplit, sharpSVDLhs_def]; linarith [hhalf, hnorm_A1, hA2_lower]
  · rw [hsplit]
    calc spectralNorm (A₁ + A₂)
        ≤ spectralNorm A₁ + spectralNorm A₂ := spectralNorm_add_le A₁ A₂
      _ ≤ sharpSVDRhs β s α := by rw [sharpSVDRhs_def]; linarith [hnorm_A1, hA2_upper]

/-- **Sharp bounds on $\|V_{11}^{-T} \bar{S}\|_2$ for any thin SVD `D` of `[A | b]`**: handles
both signs of $D.V_{n+1, n+1}$ seamlessly via `exists_isThinSVD_last_eq_neg_tlsAlpha`. -/
theorem svdNorm_diag_bounds_of_isThinSVD {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b))
    {s : Fin n → ℝ} (hs_pos : ∀ i, 0 < s i) (hs_mono : Monotone s) :
    let β : Fin n → ℝ := fun j ↦ D.V (Fin.last n) j.castSucc
    sharpSVDLhs β s (tlsAlpha A b) ≤
        Matrix.spectralNorm ((svdV11 D.V)⁻¹ᵀ * Matrix.diagonal s) ∧
      Matrix.spectralNorm ((svdV11 D.V)⁻¹ᵀ * Matrix.diagonal s) ≤
        sharpSVDRhs β s (tlsAlpha A b) := by
  obtain ⟨D', hD', hD'_last, hV11_eq, hrow_eq⟩ := exists_isThinSVD_last_eq_neg_tlsAlpha hmn hcond hD
  have hb := svdNorm_diag_bounds hD'.mem_orthogonalGroup_V (tlsAlpha_pos A b)
    ((tlsAlpha_lt_one_iff A b).mpr hx) hD'_last hs_pos hs_mono
  have hβ_eq : (fun j : Fin n ↦ D'.V (Fin.last n) j.castSucc) =
      fun j : Fin n ↦ D.V (Fin.last n) j.castSucc := funext hrow_eq
  simpa only [hV11_eq, hβ_eq] using hb

/-- **Factor-of-four tightness when $\alpha \le \frac{1}{2}$**:
$\underline{c} < \bar{c} < 4 \underline{c}$. -/
theorem sharpSVD_lt_four_mul {n : ℕ} [NeZero n] {β s : Fin n → ℝ} {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (hsum : ∑ i : Fin n, β i ^ 2 = 1 - α ^ 2) (hs_pos : ∀ i, 0 < s i) :
    sharpSVDLhs β s α < sharpSVDRhs β s α ∧ sharpSVDRhs β s α < 4 * sharpSVDLhs β s α := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let r := Real.sqrt (1 - α ^ 2)
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1α
  have hr_sq : r ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1α.le
  let P : ℝ := α⁻¹ * Real.sqrt (∑ i : Fin n, β i ^ 2 * s i ^ 2) / r
  let sn : ℝ := s lastIdx
  let Q : ℝ := Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r * sn
  have hsn_pos : 0 < sn := hs_pos lastIdx
  have hβ_le : β lastIdx ^ 2 ≤ 1 - α ^ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (β i)) (Finset.mem_univ lastIdx)
  have hP_pos : 0 < P := by
    have hsum_pos : 0 < ∑ i : Fin n, β i ^ 2 * s i ^ 2 := by
      have hne : ∃ i : Fin n, β i ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : ∑ i : Fin n, β i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        linarith
      obtain ⟨i₀, hi₀⟩ := hne
      exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hi₀) (sq_pos_of_pos (hs_pos i₀)))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg (β i)) (sq_nonneg (s i)))
          (Finset.mem_univ i₀))
    exact div_pos (mul_pos (inv_pos.mpr hα_pos) (Real.sqrt_pos.mpr hsum_pos)) hr_pos
  have hQ_nonneg : 0 ≤ Q := by positivity
  have hQ_le_sn : Q ≤ sn := by
    have hdiv_le : Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r ≤ 1 :=
      (div_le_one hr_pos).mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg (β lastIdx)]))
    simpa only [Q, one_mul] using mul_le_mul_of_nonneg_right hdiv_le hsn_pos.le
  have hL : sharpSVDLhs β s α = (1 / 2 : ℝ) * (P + Q) := by rw [sharpSVDLhs_def]
  have hR : sharpSVDRhs β s α = P + sn := by rw [sharpSVDRhs_def]
  refine ⟨by rw [hL, hR]; linarith, ?_⟩
  rw [hL, hR]
  have hgap : sn < P + 2 * Q := by
    by_cases hcase : 4 * β lastIdx ^ 2 < 3 * (1 - α ^ 2)
    · have hgt_sq : (r / 2) ^ 2 < 1 - α ^ 2 - β lastIdx ^ 2 := by
        rw [div_pow, hr_sq]; linarith
      have hgt_div : 1 / 2 < Real.sqrt (1 - α ^ 2 - β lastIdx ^ 2) / r := by
        rw [lt_div_iff₀ hr_pos]
        have := (Real.lt_sqrt (by positivity)).mpr hgt_sq
        linarith
      have hQ_gt : sn / 2 < Q := by
        have := mul_lt_mul_of_pos_right hgt_div hsn_pos
        linarith
      linarith
    · push Not at hcase
      have hα_inv_ge : 2 ≤ α⁻¹ := by
        simpa only [one_div, inv_inv] using inv_anti₀ hα_pos hα_le
      have hcoef_sq_gt : 1 < (α⁻¹ * |β lastIdx| / r) ^ 2 := by
        rw [div_pow, mul_pow, sq_abs, hr_sq, lt_div_iff₀ h1α, one_mul]
        have hα2 : 4 ≤ α⁻¹ ^ 2 := by nlinarith
        nlinarith
      have hcoef_gt : 1 < α⁻¹ * |β lastIdx| / r :=
        (sq_lt_sq₀ zero_le_one (by positivity)).mp (by simpa only [one_pow] using hcoef_sq_gt)
      have hterm_le : (|β lastIdx| * sn) ^ 2 ≤ ∑ i : Fin n, β i ^ 2 * s i ^ 2 := by
        rw [mul_pow, sq_abs]
        exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (sq_nonneg (β i)) (sq_nonneg (s i)))
          (Finset.mem_univ lastIdx)
      have hP_gt_sn : sn < P := by
        have h1 : sn < (α⁻¹ * |β lastIdx| / r) * sn := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right hcoef_gt hsn_pos
        have h2 : (α⁻¹ * |β lastIdx| / r) * sn ≤ P := by
          have := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hterm_le)
            (div_nonneg (inv_pos.mpr hα_pos).le hr_pos.le)
          simpa only [P, mul_div_right_comm, mul_assoc] using this
        exact h1.trans_le h2
      linarith
  linarith

end SharpSVDBounds

/-! ### 7. Sharp TLS Condition Bounds and Non-Vacuity Witnesses -/

section SharpTLSConditionBounds

/-- Sharp SVD lower bound $\underline{\kappa}$ on $\kappa_g(A, b)$. -/
noncomputable def sharpTLSLower {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) : ℝ :=
  α⁻¹ * sharpSVDLhs β s α

/-- Definitional expansion of `sharpTLSLower`. -/
theorem sharpTLSLower_def {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) :
    sharpTLSLower β s α = α⁻¹ * sharpSVDLhs β s α := rfl

/-- Sharp SVD upper bound $\bar{\kappa}$ on $\kappa_g(A, b)$. -/
noncomputable def sharpTLSUpper {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) : ℝ :=
  α⁻¹ * sharpSVDRhs β s α

/-- Definitional expansion of `sharpTLSUpper`. -/
theorem sharpTLSUpper_def {n : ℕ} [NeZero n] (β s : Fin n → ℝ) (α : ℝ) :
    sharpTLSUpper β s α = α⁻¹ * sharpSVDRhs β s α := rfl

/-- Nonnegativity of `sharpTLSLower` when $0 \le \alpha$ and $0 \le s_n$. -/
theorem sharpTLSLower_nonneg {n : ℕ} [NeZero n] (β s : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsn : 0 ≤ s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 ≤ sharpTLSLower β s α :=
  mul_nonneg (inv_nonneg.mpr hα) (sharpSVDLhs_nonneg β s hα hsn)

/-- Nonnegativity of `sharpTLSUpper` when $0 \le \alpha$ and $0 \le s_n$. -/
theorem sharpTLSUpper_nonneg {n : ℕ} [NeZero n] (β s : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hsn : 0 ≤ s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    0 ≤ sharpTLSUpper β s α :=
  mul_nonneg (inv_nonneg.mpr hα) (sharpSVDRhs_nonneg β s hα hsn)

/-- **Sharp SVD lower and upper bounds on $\kappa_g(A, b)$**: for any thin SVD `D` of `[A | b]`
under $n < m$, $0 < \sigma_{n+1} < \hat{\sigma}_n$, and $x_{\mathrm{TLS}} \ne 0$,
$\underline{\kappa} \le \kappa_g(A, b) \le \bar{\kappa}$, and whenever $\alpha \le \frac{1}{2}$,
$\underline{\kappa} < \bar{\kappa} < 4 \underline{\kappa}$. -/
theorem sharp_tls_cond_bounds {m n : ℕ} [NeZero n] (hmn : n < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < sigma A b (Fin.last n))
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    (hx : tlsSolution A b ≠ 0)
    {D : Matrix.CompactSVD m (n + 1) (n + 1)} (hD : IsThinSVD D (augMat A b)) :
    let β : Fin n → ℝ := fun j ↦ D.V (Fin.last n) j.castSucc
    let s : Fin n → ℝ := fun i ↦ svdDiagScale A b i i
    let α : ℝ := tlsAlpha A b
    sharpTLSLower β s α ≤ riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := m) (n := n)) (tlsDataVec A b) ≤ sharpTLSUpper β s α ∧
      (α ≤ 1 / 2 → sharpTLSLower β s α < sharpTLSUpper β s α ∧
        sharpTLSUpper β s α < 4 * sharpTLSLower β s α) := by
  intro β s α
  have hα_pos : 0 < α := tlsAlpha_pos A b
  have hα_inv_pos : 0 < α⁻¹ := inv_pos.mpr hα_pos
  have hbounds := svdNorm_diag_bounds_of_isThinSVD hmn hcond hx hD
    (svdDiagScale_diag_pos hcond) (svdDiagScale_diag_mono hcond)
  change sharpSVDLhs β s α ≤ spectralNorm ((svdV11 D.V)⁻¹ᵀ * Matrix.diagonal s) ∧
      spectralNorm ((svdV11 D.V)⁻¹ᵀ * Matrix.diagonal s) ≤ sharpSVDRhs β s α at hbounds
  have hS_diag : svdDiagScale A b = Matrix.diagonal s := svdDiagScale_eq_diagonal A b
  have hsqrt : Real.sqrt (‖tlsSolution A b‖ ^ 2 + 1) = α⁻¹ := by
    rw [add_comm, tlsAlpha_inv]
  rw [riceAbsCond_tlsMap_eq_svd hmn hpos hcond hD, hsqrt, hS_diag]
  refine ⟨mul_le_mul_of_nonneg_left hbounds.1 hα_inv_pos.le,
    mul_le_mul_of_nonneg_left hbounds.2 hα_inv_pos.le, fun hα_half ↦ ?_⟩
  obtain ⟨hlt1, hlt2⟩ := sharpSVD_lt_four_mul hα_pos hα_half
    (sum_sq_last_row_V_castSucc_eq hmn hcond hD) (svdDiagScale_diag_pos hcond)
  refine ⟨mul_lt_mul_of_pos_left hlt1 hα_inv_pos, ?_⟩
  calc sharpTLSUpper β s α
      = α⁻¹ * sharpSVDRhs β s α := rfl
    _ < α⁻¹ * (4 * sharpSVDLhs β s α) := mul_lt_mul_of_pos_left hlt2 hα_inv_pos
    _ = 4 * sharpTLSLower β s α := by rw [sharpTLSLower_def]; ring

/-! #### Intended-Domain Non-Vacuity Witnesses (`3 × 2`) -/

private lemma gram_sub_sq_mulVec_tlsSolution {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hcond : sigma A b (Fin.last n) <
      hatSigma A ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1) *ᵥ (tlsSolution A b).ofLp = Aᵀ *ᵥ b.ofLp := by
  have hP_det : IsUnit (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).det :=
    (Aᵀ * A - (sigma A b (Fin.last n) ^ 2) • 1).isUnit_iff_isUnit_det.mp
      (isUnit_gram_sub_sq_sigma_last hcond)
  rw [ofLp_tlsSolution, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_det, Matrix.one_mulVec]

/-- Non-vacuity witness on the `3 × 2` system from `exists_tls_cond_witness_fin_three_by_two`:
satisfies `1 / 2 < tlsAlpha A b < 1` as well as both `simple_tls_cond_bounds` (with strict
`< 4` tightness) and `sharp_tls_cond_bounds`. -/
theorem exists_tls_svd_bounds_witness_fin_three_by_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 2 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 1]
    ∃ D : Matrix.CompactSVD 3 3 3,
      IsThinSVD D (augMat A b) ∧
      1 / 2 < tlsAlpha A b ∧ tlsAlpha A b < 1 ∧
      simpleTLSLower A b ≤ riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ≤ simpleTLSUpper A b ∧
      simpleTLSLower A b < simpleTLSUpper A b ∧
      simpleTLSUpper A b < 4 * simpleTLSLower A b ∧
      sharpTLSLower (fun j ↦ D.V (Fin.last 2) j.castSucc) (fun i ↦ svdDiagScale A b i i)
        (tlsAlpha A b) ≤ riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ≤
        sharpTLSUpper (fun j ↦ D.V (Fin.last 2) j.castSucc) (fun i ↦ svdDiagScale A b i i)
          (tlsAlpha A b) := by
  intro A b
  obtain ⟨_, _, hpos, hcond, hx, _⟩ := exists_tls_cond_witness_fin_three_by_two
  obtain ⟨D, hD⟩ := exists_isThinSVD (Nat.succ_le_of_lt (by decide : 2 < 3)) (augMat A b)
  have hgram : Aᵀ * A = Matrix.diagonal ![4, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hlt_sq : sigma A b (Fin.last 2) ^ 2 ≤ 1 / 2 := by
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hle := tlsMinCost_le_quotient A b x₁
    rw [tlsMinCost_eq_sq_sigma_last] at hle
    rw [show ‖A.toEuclideanLin x₁ - b‖ ^ 2 = 1 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [A, b, x₁, Matrix.toEuclideanLin, Matrix.vecHead],
      show ‖x₁‖ ^ 2 + 1 = 2 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁]] at hle
    exact hle
  have hPx := gram_sub_sq_mulVec_tlsSolution (A := A) (b := b) hcond
  have hrow0 : (4 - sigma A b (Fin.last 2) ^ 2) * (tlsSolution A b).ofLp 0 = 4 := by
    have h0 := congrFun hPx 0
    simp only [hgram, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h0
    have hrhs : (Aᵀ *ᵥ b.ofLp) 0 = 4 := by simp [A, b, Matrix.mulVec, dotProduct]; norm_num
    rw [hrhs] at h0
    linarith
  have hrow1 : (4 - sigma A b (Fin.last 2) ^ 2) * (tlsSolution A b).ofLp 1 = 0 := by
    have h1 := congrFun hPx 1
    simp only [hgram, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hrhs : (Aᵀ *ᵥ b.ofLp) 1 = 0 := by
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hrhs] at h1
    linarith
  have hden_pos : 0 < 4 - sigma A b (Fin.last 2) ^ 2 := by
    linarith [sq_nonneg (sigma A b (Fin.last 2))]
  have hx1_0 : (tlsSolution A b).ofLp 1 = 0 :=
    (mul_eq_zero.mp hrow1).resolve_left hden_pos.ne'
  have hx0_le : (tlsSolution A b).ofLp 0 ≤ 8 / 7 := by
    have hlow : 7 / 2 ≤ 4 - sigma A b (Fin.last 2) ^ 2 := by linarith
    have hx0_pos : 0 ≤ (tlsSolution A b).ofLp 0 := by nlinarith
    nlinarith
  have hnorm_lt : ‖tlsSolution A b‖ ^ 2 < 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1_0]
    simp only [Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    have hx0_nonneg : 0 ≤ (tlsSolution A b).ofLp 0 := by nlinarith
    nlinarith
  have hα_half : 1 / 2 < tlsAlpha A b := by
    rw [tlsAlpha_def, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsqrt_lt : Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) < 2 :=
      Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
    linarith
  have hα_lt : tlsAlpha A b < 1 := (tlsAlpha_lt_one_iff A b).mpr hx
  obtain ⟨hsimpL, hsimpU⟩ := simple_tls_cond_bounds (by decide : 2 < 3) hpos hcond
  obtain ⟨_, _, htight1, htight2⟩ := simple_tls_cond_tight_of_half_lt_alpha hcond hα_half hα_lt
  obtain ⟨hsharpL, hsharpU, _⟩ := sharp_tls_cond_bounds (by decide : 2 < 3) hpos hcond hx hD
  exact ⟨D, hD, hα_half, hα_lt, hsimpL, hsimpU, htight1, htight2, hsharpL, hsharpU⟩

/-- Non-vacuity witness on a `3 × 2` system in the small-$\alpha$ regime ($\alpha \le 1 / 2$),
verifying all hypotheses and both `< 4` conclusions of `sharp_tls_cond_bounds`. -/
theorem exists_tls_sharp_bounds_witness_small_alpha_fin_three_by_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 0, 1]
    ∃ D : Matrix.CompactSVD 3 3 3,
      IsThinSVD D (augMat A b) ∧
      tlsAlpha A b ≤ 1 / 2 ∧
      let β := fun j : Fin 2 ↦ D.V (Fin.last 2) j.castSucc
      let s := fun i : Fin 2 ↦ svdDiagScale A b i i
      let α := tlsAlpha A b
      sharpTLSLower β s α ≤ riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ∧
      riceAbsCond (tlsMap (m := 3) (n := 2)) (tlsDataVec A b) ≤ sharpTLSUpper β s α ∧
      sharpTLSLower β s α < sharpTLSUpper β s α ∧
      sharpTLSUpper β s α < 4 * sharpTLSLower β s α := by
  intro A b
  have hgram : Aᵀ * A = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hhat_sq : hatSigma A ⟨1, by decide⟩ ^ 2 = 1 := by
    have hdiag : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcongr1 := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hgram (isHermitian_gram A)
      hdiag) (Fin.cast (Fintype.card_fin 2).symm ⟨0, by decide⟩)
    have heig := Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (k := 2) (d := ![1, 1])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hdiag
      (Fin.cast (Fintype.card_fin 2).symm ⟨0, by decide⟩)
    simp_rw [Matrix.IsHermitian.eigenvaluesInc_def,
      show (Fin.cast (Fintype.card_fin 2).symm (⟨0, by decide⟩ : Fin 2)).rev =
        Fin.cast (Fintype.card_fin 2).symm ⟨1, by decide⟩ from by decide] at hcongr1 heig
    rw [sq_hatSigma_eq_eigenvalues₀, hcongr1, heig]; norm_num
  have hlt_sq : sigma A b (Fin.last 2) ^ 2 ≤ 1 / 101 := by
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 0]
    have hle := tlsMinCost_le_quotient A b x₁
    rw [tlsMinCost_eq_sq_sigma_last] at hle
    rw [show ‖A.toEuclideanLin x₁ - b‖ ^ 2 = 1 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [A, b, x₁, Matrix.toEuclideanLin, Matrix.vecHead],
      show ‖x₁‖ ^ 2 + 1 = 101 from by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₁]] at hle
    exact hle
  have hcond : sigma A b (Fin.last 2) < hatSigma A ⟨1, by decide⟩ :=
    lt_of_not_ge fun hge ↦ (show sigma A b (Fin.last 2) ^ 2 < hatSigma A ⟨1, by decide⟩ ^ 2
      from by linarith).not_ge (pow_le_pow_left₀ (hatSigma_nonneg A _) hge 2)
  have hhat_pos : 0 < hatSigma A ⟨1, by decide⟩ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (hatSigma_nonneg _ _)] at hhat_sq; norm_num at hhat_sq
  have hpos : 0 < sigma A b (Fin.last 2) := by
    refine lt_of_le_of_ne (sigma_nonneg A b (Fin.last 2)) fun h0 ↦ ?_
    obtain ⟨x₀, hx₀⟩ := (sigma_last_eq_zero_iff_mem_range (by decide) hhat_pos).mp h0.symm
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hx₀
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2
  have hPx := gram_sub_sq_mulVec_tlsSolution (A := A) (b := b) hcond
  have hrow0 : (1 - sigma A b (Fin.last 2) ^ 2) * (tlsSolution A b).ofLp 0 = 10 := by
    have h0 := congrFun hPx 0
    simp only [hgram, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero] at h0
    have hrhs : (Aᵀ *ᵥ b.ofLp) 0 = 10 := by simp [A, b, Matrix.mulVec, dotProduct]
    rw [hrhs] at h0
    linarith
  have hx0_ge : 10 ≤ (tlsSolution A b).ofLp 0 := by
    have hden_pos : 0 < 1 - sigma A b (Fin.last 2) ^ 2 := by
      linarith [sq_nonneg (sigma A b (Fin.last 2))]
    have hden_le : 1 - sigma A b (Fin.last 2) ^ 2 ≤ 1 := by
      linarith [sq_nonneg (sigma A b (Fin.last 2))]
    nlinarith
  have hx_ne : tlsSolution A b ≠ 0 := fun hx0 ↦ by
    rw [hx0, WithLp.ofLp_zero, Pi.zero_apply] at hx0_ge; linarith
  have hα_le : tlsAlpha A b ≤ 1 / 2 := by
    have hnorm_ge : 100 ≤ ‖tlsSolution A b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : 100 ≤ (tlsSolution A b).ofLp 0 ^ 2 := by nlinarith
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ((tlsSolution A b).ofLp 1)]
    rw [tlsAlpha_def, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsqrt_ge : 2 ≤ Real.sqrt (1 + ‖tlsSolution A b‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    linarith
  obtain ⟨D, hD⟩ := exists_isThinSVD (Nat.succ_le_of_lt (by decide : 2 < 3)) (augMat A b)
  obtain ⟨hsharpL, hsharpU, htight⟩ := sharp_tls_cond_bounds (by decide : 2 < 3) hpos hcond hx_ne hD
  obtain ⟨hlt1, hlt2⟩ := htight hα_le
  exact ⟨D, hD, hα_le, hsharpL, hsharpU, hlt1, hlt2⟩

end SharpTLSConditionBounds

end Papers.arxiv_1101_2342
