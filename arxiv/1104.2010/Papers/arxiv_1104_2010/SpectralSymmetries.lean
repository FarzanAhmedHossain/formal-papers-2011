module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, Hosho Katsura, "Notes on
   Inhomogeneous Quantum Walks", arXiv:1104.2010 (v2), https://arxiv.org/abs/1104.2010, DOI:
   https://doi.org/10.1063/1.3630169. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1104_2010.ConfinedWalk
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Matrix.Mul

/-!
# Spectral Symmetries of the Inhomogeneous Quantum Walk (Theorem 2: P1, P2, P3, P5, P6)

Formalizes the spectral symmetry properties `(P1)`, `(P2)`, `(P3)`, `(P5)`, and `(P6)` of
Theorem 2 from Yutaka Shikano and Hosho Katsura, *Notes on Inhomogeneous Quantum Walks*
(`arXiv:1104.2010v2`), both on the finite `4Q × 4Q` confined matrices (`cwMatrixPQ`,
`confinedWCMatrixPQ`) and on the full `WalkHilbert` evolution operators (`inhomWalkWC`,
`inhomWalkCW`).

## Main declarations

- **(P1) `α ↦ 1 - α`**: `sigmaZOp`, `sigmaZOp_inhomWalkWC`, `sigmaZMatrix`,
  `sigmaZMatrix_mul_cwMatrix`, `sigmaZMatrix_mul_cwMatrixPQ`, `theorem2_P1_cwMatrix`,
  `theorem2_P1_full`.
- **(P2) `λ ↦ star λ`**: `conjWalkOp`, `conjCWVec`, `theorem2_P2_cwMatrix`, `theorem2_P2_full`.
- **(P3) `λ ↦ -λ`**: `bipartiteOp`, `bipartiteOp_inhomWalkWC`, `bipartiteMatrix`,
  `bipartiteMatrix_mul_cwMatrix`, `theorem2_P3_cwMatrix`, `theorem2_P3_full`.
- **(P5) Eigenvalues `±1, ±i` for `α = P/(4Q)`**: `theorem2_P5_cwMatrix`,
  `theorem2_P5_confinedWC`, `theorem2_P5_full`.
- **(P6) `α ↦ α + 1/2`, `λ ↦ i λ`**: `inhomLocalUnitary_add_half`, `cwMatrixPQ_add_half_mulVec`,
  `gaugeEvenOdd`, `gaugeEvenOddOp`, `theorem2_P6_cwMatrix_forward`, `theorem2_P6_cwMatrix_iff`,
  `theorem2_P6_full`.

## Source correspondence

- Lines 113–125: Theorem 2 spectral symmetry properties `(P1)`, `(P2)`, `(P3)`, `(P5)`, `(P6)`.
- Lines 152–172: confined `4Q × 4Q`
  eigenvector equations at `α = P / (4Q)` and `α + 1/2`.
- Lines 173–182: even-odd sublattice unitary gauge transformation mapping an
  eigenvector at `α` with eigenvalue `λ` to an eigenvector at `α + 1/2` with eigenvalue `i λ`.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ENNReal ComplexConjugate Matrix
open Matrix

/-! ### Common Diagonal-Unitary & Conjugation Helpers -/

private lemma lp_norm_sq_walk (ψ : WalkHilbert) :
    ‖ψ‖ ^ 2 = ∑' p : ℤ × Chirality, ‖ψ p‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp_summable_sq_walk (ψ : WalkHilbert) :
    Summable (fun p : ℤ × Chirality ↦ ‖ψ p‖ ^ 2) := by
  have h := (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h

private noncomputable def diagWalkAux (f : ℤ × Chirality → ℂ) (hf : ∀ p, ‖f p‖ = 1)
    (ψ : WalkHilbert) : WalkHilbert :=
  ⟨fun p ↦ f p * ψ p, by
    change Memℓp (fun p ↦ f p * ψ p) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (lp_summable_sq_walk ψ).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun p ↦ by
      rw [norm_mul, hf p, one_mul]⟩

private noncomputable def diagWalkOp (f finv : ℤ × Chirality → ℂ)
    (hf : ∀ p, ‖f p‖ = 1) (hfinv : ∀ p, ‖finv p‖ = 1)
    (hl : ∀ p, finv p * f p = 1) (hr : ∀ p, f p * finv p = 1) :
    WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert where
  toFun := diagWalkAux f hf
  map_add' _ _ := by ext p; simp only [diagWalkAux, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    ext p; simp only [diagWalkAux, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun := diagWalkAux finv hfinv
  left_inv ψ := by
    ext p; change finv p * (f p * ψ p) = ψ p; rw [← mul_assoc, hl p, one_mul]
  right_inv ψ := by
    ext p; change f p * (finv p * ψ p) = ψ p; rw [← mul_assoc, hr p, one_mul]
  norm_map' ψ := by
    change ‖diagWalkAux f hf ψ‖ = ‖ψ‖
    have hsq : ‖diagWalkAux f hf ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [lp_norm_sq_walk, lp_norm_sq_walk]
      congr 1; ext p; change ‖f p * ψ p‖ ^ 2 = ‖ψ p‖ ^ 2; rw [norm_mul, hf p, one_mul]
    nlinarith [norm_nonneg (diagWalkAux f hf ψ), norm_nonneg ψ]

private lemma hasEigenvalue_toLin'_of_involutive_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A B : Matrix ι ι ℂ} (hSS : S * S = 1) (hconj : S * A * S = B) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' A) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' B) μ := by
  have hconj' : S * B * S = A := by
    calc S * B * S = S * (S * A * S) * S := by rw [hconj]
      _ = (S * S) * A * (S * S) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hSS, Matrix.one_mul, Matrix.mul_one]
  suffices hfwd :
      ∀ {M N : Matrix ι ι ℂ}, S * M * S = N →
        Module.End.HasEigenvalue (Matrix.toLin' M) μ →
        Module.End.HasEigenvalue (Matrix.toLin' N) μ from
    ⟨hfwd hconj, hfwd hconj'⟩
  intro M N hMN hM
  rw [Module.End.hasEigenvalue_iff] at hM ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hM ⊢
  obtain ⟨v, hv, hne⟩ := hM
  refine ⟨S *ᵥ v, ?_, fun h0 ↦ hne ?_⟩
  · calc N *ᵥ (S *ᵥ v) = (S * M * S) *ᵥ (S *ᵥ v) := by rw [hMN]
      _ = S *ᵥ (M *ᵥ ((S * S) *ᵥ v)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = S *ᵥ (M *ᵥ v) := by rw [hSS, Matrix.one_mulVec]
      _ = S *ᵥ (μ • v) := by rw [hv]
      _ = μ • (S *ᵥ v) := Matrix.mulVec_smul S μ v
  · calc v = (S * S) *ᵥ v := by rw [hSS, Matrix.one_mulVec]
      _ = S *ᵥ (S *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = S *ᵥ 0 := by rw [h0]
      _ = 0 := Matrix.mulVec_zero S

private lemma charpoly_of_involutive_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S A B : Matrix ι ι ℂ} (hSS : S * S = 1) (hconj : S * A * S = B) :
    B.charpoly = A.charpoly := by
  calc B.charpoly = ((S * A) * S).charpoly := by rw [hconj]
    _ = (S * (S * A)).charpoly := Matrix.charpoly_mul_comm (S * A) S
    _ = ((S * S) * A).charpoly := by rw [Matrix.mul_assoc]
    _ = A.charpoly := by rw [hSS, Matrix.one_mul]

private lemma hasEigenvalue_toEnd_of_involutive_conj
    {T U V : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert}
    (hTT : ∀ ψ, T (T ψ) = ψ) (hconj : ∀ ψ, T (U (T ψ)) = V ψ) (μ : ℂ) :
    (toEnd U).HasEigenvalue μ ↔ (toEnd V).HasEigenvalue μ := by
  have hconj' : ∀ ψ, T (V (T ψ)) = U ψ := fun ψ ↦ by
    rw [← hconj (T ψ), hTT, hTT]
  suffices hfwd :
      ∀ {A B : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert},
        (∀ ψ, T (A (T ψ)) = B ψ) →
        (toEnd A).HasEigenvalue μ → (toEnd B).HasEigenvalue μ from
    ⟨hfwd hconj, hfwd hconj'⟩
  intro A B hAB hA
  rw [Module.End.hasEigenvalue_iff] at hA ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff] at hA ⊢
  obtain ⟨ψ, hψ, hne⟩ := hA
  change A ψ = μ • ψ at hψ
  refine ⟨T ψ, ?_, fun h0 ↦ hne ?_⟩
  · change B (T ψ) = μ • T ψ
    rw [← hAB (T ψ), hTT, hψ, map_smul]
  · calc ψ = T (T ψ) := (hTT ψ).symm
      _ = T 0 := by rw [h0]
      _ = 0 := map_zero T

/-! ### Property (P1): `α ↦ 1 - α` Symmetry -/

private def chiralitySign : Chirality → ℂ
  | Chirality.L => 1
  | Chirality.R => -1

private lemma chiralitySign_mul_self (ξ : Chirality) :
    chiralitySign ξ * chiralitySign ξ = 1 := by
  cases ξ <;> norm_num [chiralitySign]

private lemma norm_chiralitySign (ξ : Chirality) : ‖chiralitySign ξ‖ = 1 := by
  cases ξ <;> simp [chiralitySign]

/-- Diagonal spin-flip unitary `σ_z` on `WalkHilbert`, acting by `+1` on `L` and `-1` on `R`. -/
noncomputable def sigmaZOp : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  diagWalkOp (fun p ↦ chiralitySign p.2) (fun p ↦ chiralitySign p.2)
    (fun p ↦ norm_chiralitySign p.2) (fun p ↦ norm_chiralitySign p.2)
    (fun p ↦ chiralitySign_mul_self p.2) (fun p ↦ chiralitySign_mul_self p.2)

@[simp]
lemma sigmaZOp_apply_L (ψ : WalkHilbert) (n : ℤ) :
    sigmaZOp ψ (n, Chirality.L) = ψ (n, Chirality.L) := by
  change chiralitySign Chirality.L * ψ (n, Chirality.L) = ψ (n, Chirality.L)
  simp [chiralitySign]

@[simp]
lemma sigmaZOp_apply_R (ψ : WalkHilbert) (n : ℤ) :
    sigmaZOp ψ (n, Chirality.R) = -ψ (n, Chirality.R) := by
  change chiralitySign Chirality.R * ψ (n, Chirality.R) = -ψ (n, Chirality.R)
  simp [chiralitySign]

@[simp]
lemma sigmaZOp_sigmaZOp (ψ : WalkHilbert) : sigmaZOp (sigmaZOp ψ) = ψ := by
  ext ⟨n, ξ⟩; cases ξ <;> simp

@[simp]
lemma sigmaZOp_symm_eq : sigmaZOp.symm = sigmaZOp :=
  LinearIsometryEquiv.ext fun ψ ↦ by
    apply sigmaZOp.injective
    rw [sigmaZOp.apply_symm_apply, sigmaZOp_sigmaZOp]

private lemma cos_inhomAngle_one_sub (α : ℝ) (n : ℤ) :
    Real.cos (inhomAngle (1 - α) 0 n) = Real.cos (inhomAngle α 0 n) := by
  have hang : inhomAngle (1 - α) 0 n = (n : ℤ) * (2 * Real.pi) - inhomAngle α 0 n := by
    rw [inhomAngle_def, inhomAngle_def]; ring
  rw [hang, Real.cos_int_mul_two_pi_sub]

private lemma sin_inhomAngle_one_sub (α : ℝ) (n : ℤ) :
    Real.sin (inhomAngle (1 - α) 0 n) = -Real.sin (inhomAngle α 0 n) := by
  have hang : inhomAngle (1 - α) 0 n = (n : ℤ) * (2 * Real.pi) - inhomAngle α 0 n := by
    rw [inhomAngle_def, inhomAngle_def]; ring
  rw [hang, Real.sin_int_mul_two_pi_sub]

/-- Conjugation by `σ_z` maps `inhomWalkWC α 0` to `inhomWalkWC (1 - α) 0`. -/
theorem sigmaZOp_inhomWalkWC (α : ℝ) (ψ : WalkHilbert) :
    sigmaZOp (inhomWalkWC α 0 (sigmaZOp ψ)) = inhomWalkWC (1 - α) 0 ψ := by
  ext ⟨n, ξ⟩
  rw [inhomWalkWC_apply, inhomWalkWC_apply, inhomCoin_def, inhomCoin_def]
  cases ξ
  · simp only [sigmaZOp_apply_L, shiftOperator_apply_L, coinOperator_apply,
      inhomLocalUnitary_LL, inhomLocalUnitary_LR, sigmaZOp_apply_R, cos_inhomAngle_one_sub,
      sin_inhomAngle_one_sub, Complex.ofReal_neg]
    ring
  · simp only [sigmaZOp_apply_R, shiftOperator_apply_R, coinOperator_apply,
      inhomLocalUnitary_RL, inhomLocalUnitary_RR, sigmaZOp_apply_L, cos_inhomAngle_one_sub,
      sin_inhomAngle_one_sub, Complex.ofReal_neg]
    ring

/-- Diagonal spin-flip matrix on `CWIndex Q` acting by `+1` on `L` and `-1` on `R`. -/
noncomputable def sigmaZMatrix (Q : ℕ) : Matrix (CWIndex Q) (CWIndex Q) ℂ :=
  Matrix.diagonal fun i ↦ Chirality.casesOn i.1.2 1 (-1)

@[simp]
lemma sigmaZMatrix_apply (Q : ℕ) (i j : CWIndex Q) :
    sigmaZMatrix Q i j = if i = j then (if i.1.2 = Chirality.L then 1 else -1) else 0 := by
  simp only [sigmaZMatrix, Matrix.diagonal_apply]
  split_ifs with hij hL
  · rw [hL]
  · cases h : i.1.2
    · exact absurd h hL
    · rfl
  · rfl

@[simp]
lemma sigmaZMatrix_mul_self (Q : ℕ) : sigmaZMatrix Q * sigmaZMatrix Q = 1 := by
  rw [sigmaZMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs
  · cases i.1.2 <;> norm_num
  · rfl

/-- Conjugation by `sigmaZMatrix Q` transforms `cwMatrix α Q` into `cwMatrix (1 - α) Q`. -/
theorem sigmaZMatrix_mul_cwMatrix (α : ℝ) (Q : ℕ) :
    sigmaZMatrix Q * cwMatrix α Q * sigmaZMatrix Q = cwMatrix (1 - α) Q := by
  ext i j
  rw [sigmaZMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, cwMatrix_apply, cwMatrix_apply]
  cases hξi : i.1.2 <;> cases hξj : j.1.2 <;> dsimp only <;> split_ifs <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, cos_inhomAngle_one_sub, sin_inhomAngle_one_sub,
      Complex.ofReal_neg, neg_neg, neg_zero, one_mul, mul_one, mul_neg, neg_mul]

private lemma cwIndex_zero_false (i : CWIndex 0) : False := by
  have h1 := i.2.1.1; have h2 := i.2.1.2
  have hn : i.1.1 = 0 := by omega
  have hL := i.2.2.1 hn; have hR := i.2.2.2 hn
  cases h : i.1.2 <;> simp_all

private lemma cwMatrix_empty_eq {α β : ℝ} {Q : ℕ} (hQ : Q = 0) :
    cwMatrix α Q = cwMatrix β Q := by
  subst hQ; ext i; exact False.elim (cwIndex_zero_false i)

private lemma rat_one_sub (P : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    ((4 * (Q : ℤ) - P : ℤ) : ℝ) / (4 * (Q : ℝ)) = 1 - (P : ℝ) / (4 * (Q : ℝ)) := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  push_cast; field_simp [hQ0]

/-- Conjugation by `sigmaZMatrix Q` transforms `cwMatrixPQ P Q` into `cwMatrixPQ (4Q - P) Q`. -/
theorem sigmaZMatrix_mul_cwMatrixPQ (P : ℤ) (Q : ℕ) :
    sigmaZMatrix Q * cwMatrixPQ P Q * sigmaZMatrix Q = cwMatrixPQ (4 * (Q : ℤ) - P) Q := by
  rw [cwMatrixPQ_def, cwMatrixPQ_def, sigmaZMatrix_mul_cwMatrix]
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact cwMatrix_empty_eq rfl
  · rw [rat_one_sub P hQ]

/-- Property `(P1)` on the `4Q × 4Q` confined matrices: `cwMatrixPQ P Q` and
`cwMatrixPQ (4Q - P) Q` share the same characteristic polynomial and eigenvalues. -/
theorem theorem2_P1_cwMatrix (P : ℤ) (Q : ℕ) :
    (cwMatrixPQ (4 * (Q : ℤ) - P) Q).charpoly = (cwMatrixPQ P Q).charpoly ∧
      ∀ μ : ℂ,
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
          Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ (4 * (Q : ℤ) - P) Q)) μ :=
  ⟨charpoly_of_involutive_conj (sigmaZMatrix_mul_self Q) (sigmaZMatrix_mul_cwMatrixPQ P Q),
    fun μ ↦ hasEigenvalue_toLin'_of_involutive_conj (sigmaZMatrix_mul_self Q)
      (sigmaZMatrix_mul_cwMatrixPQ P Q) μ⟩

/-- Property `(P1)` on the full `WalkHilbert`: `inhomWalkWC α 0` and `inhomWalkWC (1 - α) 0`
have identical eigenvalues for every `α : ℝ`. -/
theorem theorem2_P1_full (α : ℝ) (μ : ℂ) :
    (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
      (toEnd (inhomWalkWC (1 - α) 0)).HasEigenvalue μ :=
  hasEigenvalue_toEnd_of_involutive_conj sigmaZOp_sigmaZOp (sigmaZOp_inhomWalkWC α) μ

/-! ### Property (P2): `λ ↦ star λ` Symmetry -/

private noncomputable def conjWalkOpAux (ψ : WalkHilbert) : WalkHilbert :=
  ⟨fun p ↦ star (ψ p), by
    change Memℓp (fun p ↦ star (ψ p)) 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_star]
    exact lp_summable_sq_walk ψ⟩

/-- Entrywise complex conjugation on `WalkHilbert`, acting as an `ℝ`-linear isometric
involution. -/
noncomputable def conjWalkOp : WalkHilbert ≃ₗᵢ[ℝ] WalkHilbert where
  toFun := conjWalkOpAux
  map_add' x y := by
    ext p; change star (x p + y p) = star (x p) + star (y p); exact star_add (x p) (y p)
  map_smul' r ψ := by
    ext p; change star ((r : ℂ) * ψ p) = (r : ℂ) * star (ψ p); simp [Complex.conj_ofReal]
  invFun := conjWalkOpAux
  left_inv ψ := by ext p; exact star_star (ψ p)
  right_inv ψ := by ext p; exact star_star (ψ p)
  norm_map' ψ := by
    change ‖conjWalkOpAux ψ‖ = ‖ψ‖
    have hsq : ‖conjWalkOpAux ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [lp_norm_sq_walk, lp_norm_sq_walk]
      congr 1; ext p; change ‖star (ψ p)‖ ^ 2 = ‖ψ p‖ ^ 2; rw [norm_star]
    nlinarith [norm_nonneg (conjWalkOpAux ψ), norm_nonneg ψ]

@[simp]
lemma conjWalkOp_apply (ψ : WalkHilbert) (p : ℤ × Chirality) :
    conjWalkOp ψ p = star (ψ p) := by
  change star (ψ p) = star (ψ p)
  rfl

@[simp]
lemma conjWalkOp_conjWalkOp (ψ : WalkHilbert) : conjWalkOp (conjWalkOp ψ) = ψ := by
  ext p; simp

lemma conjWalkOp_smul (c : ℂ) (ψ : WalkHilbert) :
    conjWalkOp (c • ψ) = star c • conjWalkOp ψ := by
  ext p; simp

private lemma star_inhomLocalUnitary_entry (α : ℝ) (n : ℤ) (ξ ζ : Chirality) :
    star ((inhomLocalUnitary α 0 n).1 ξ ζ) = (inhomLocalUnitary α 0 n).1 ξ ζ := by
  cases ξ <;> cases ζ <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, star_neg, Complex.star_def, Complex.conj_ofReal]

/-- Entrywise conjugation commutes with `inhomWalkWC α 0`. -/
theorem conjWalkOp_inhomWalkWC (α : ℝ) (ψ : WalkHilbert) :
    conjWalkOp (inhomWalkWC α 0 ψ) = inhomWalkWC α 0 (conjWalkOp ψ) := by
  ext ⟨n, ξ⟩
  rw [inhomWalkWC_apply, inhomWalkWC_apply, inhomCoin_def, conjWalkOp_apply]
  cases ξ
  · simp only [shiftOperator_apply_L, coinOperator_apply, conjWalkOp_apply,
      star_add, star_mul, star_inhomLocalUnitary_entry]; ring
  · simp only [shiftOperator_apply_R, coinOperator_apply, conjWalkOp_apply,
      star_add, star_mul, star_inhomLocalUnitary_entry]; ring

/-- Entrywise complex conjugation on finite vectors `CWIndex Q → ℂ`. -/
def conjCWVec {Q : ℕ} (v : CWIndex Q → ℂ) : CWIndex Q → ℂ := fun i ↦ star (v i)

@[simp]
lemma conjCWVec_apply {Q : ℕ} (v : CWIndex Q → ℂ) (i : CWIndex Q) :
    conjCWVec v i = star (v i) := by
  change star (v i) = star (v i)
  rfl

private lemma star_cwMatrix_entry (α : ℝ) (Q : ℕ) (i j : CWIndex Q) :
    star (cwMatrix α Q i j) = cwMatrix α Q i j := by
  rw [cwMatrix_apply]
  cases j.1.2 <;> split_ifs <;> simp [star_inhomLocalUnitary_entry]

lemma cwMatrix_mulVec_conjCWVec (α : ℝ) (Q : ℕ) (v : CWIndex Q → ℂ) :
    cwMatrix α Q *ᵥ conjCWVec v = conjCWVec (cwMatrix α Q *ᵥ v) := by
  ext i
  rw [Matrix.mulVec, dotProduct, conjCWVec_apply, Matrix.mulVec, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjCWVec_apply, star_mul, star_cwMatrix_entry, mul_comm]

/-- Conjugation symmetry `(P2)` on `cwMatrix α Q`: `μ` is an eigenvalue iff `star μ` is. -/
theorem hasEigenvalue_cwMatrix_conj_iff (α : ℝ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) (star μ) := by
  suffices hfwd :
      ∀ μ₀ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) μ₀ →
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) (star μ₀) from
    ⟨hfwd μ, fun h ↦ by simpa using hfwd (star μ) h⟩
  intro μ₀ hμ₀
  rw [Module.End.hasEigenvalue_iff] at hμ₀ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hμ₀ ⊢
  obtain ⟨v, hv, hne⟩ := hμ₀
  refine ⟨conjCWVec v, ?_, fun h0 ↦ hne ?_⟩
  · rw [cwMatrix_mulVec_conjCWVec, hv]; ext i; simp
  · ext i; simpa using congrArg star (congrFun h0 i)

/-- Property `(P2)` on `cwMatrixPQ P Q`: `μ` is an eigenvalue iff `star μ` is. -/
theorem theorem2_P2_cwMatrix (P : ℤ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) (star μ) := by
  rw [cwMatrixPQ_def]; exact hasEigenvalue_cwMatrix_conj_iff _ Q μ

/-- Property `(P2)` on the full `WalkHilbert`: `μ` is an eigenvalue of `inhomWalkWC α 0` iff
`star μ` is. -/
theorem theorem2_P2_full (α : ℝ) (μ : ℂ) :
    (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
      (toEnd (inhomWalkWC α 0)).HasEigenvalue (star μ) := by
  suffices hfwd :
      ∀ μ₀ : ℂ, (toEnd (inhomWalkWC α 0)).HasEigenvalue μ₀ →
        (toEnd (inhomWalkWC α 0)).HasEigenvalue (star μ₀) from
    ⟨hfwd μ, fun h ↦ by simpa using hfwd (star μ) h⟩
  intro μ₀ hμ₀
  rw [Module.End.hasEigenvalue_iff] at hμ₀ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff] at hμ₀ ⊢
  obtain ⟨ψ, hψ, hne⟩ := hμ₀
  change inhomWalkWC α 0 ψ = μ₀ • ψ at hψ
  refine ⟨conjWalkOp ψ, ?_, fun h0 ↦ hne ?_⟩
  · change inhomWalkWC α 0 (conjWalkOp ψ) = star μ₀ • conjWalkOp ψ
    rw [← conjWalkOp_inhomWalkWC, hψ, conjWalkOp_smul]
  · calc ψ = conjWalkOp (conjWalkOp ψ) := (conjWalkOp_conjWalkOp ψ).symm
      _ = conjWalkOp 0 := by rw [h0]
      _ = 0 := map_zero conjWalkOp

/-! ### Property (P3): `λ ↦ -λ` Bipartite Sublattice Symmetry -/

private lemma neg_one_zpow_mul_self (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  exact Even.neg_one_zpow ⟨n, rfl⟩

private lemma norm_neg_one_zpow (n : ℤ) : ‖(-1 : ℂ) ^ n‖ = 1 := by
  rw [neg_one_zpow_eq_ite]; split_ifs <;> simp

private lemma neg_one_zpow_mul_add_one (n : ℤ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  exact Odd.neg_one_zpow ⟨n, by ring⟩

private lemma neg_one_zpow_mul_sub_one (n : ℤ) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - 1) = -1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  exact Odd.neg_one_zpow ⟨n - 1, by ring⟩

/-- Bipartite sublattice parity unitary `|n, ξ⟩ ↦ (-1)^n |n, ξ⟩` on `WalkHilbert`. -/
noncomputable def bipartiteOp : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  diagWalkOp (fun p ↦ (-1 : ℂ) ^ p.1) (fun p ↦ (-1 : ℂ) ^ p.1)
    (fun p ↦ norm_neg_one_zpow p.1) (fun p ↦ norm_neg_one_zpow p.1)
    (fun p ↦ neg_one_zpow_mul_self p.1) (fun p ↦ neg_one_zpow_mul_self p.1)

@[simp]
lemma bipartiteOp_apply (ψ : WalkHilbert) (n : ℤ) (ξ : Chirality) :
    bipartiteOp ψ (n, ξ) = (-1 : ℂ) ^ n * ψ (n, ξ) := by
  change (-1 : ℂ) ^ n * ψ (n, ξ) = (-1 : ℂ) ^ n * ψ (n, ξ)
  rfl

@[simp]
lemma bipartiteOp_bipartiteOp (ψ : WalkHilbert) : bipartiteOp (bipartiteOp ψ) = ψ := by
  ext ⟨n, ξ⟩
  rw [bipartiteOp_apply, bipartiteOp_apply, ← mul_assoc, neg_one_zpow_mul_self, one_mul]

@[simp]
lemma bipartiteOp_symm_eq : bipartiteOp.symm = bipartiteOp :=
  LinearIsometryEquiv.ext fun ψ ↦ by
    apply bipartiteOp.injective
    rw [bipartiteOp.apply_symm_apply, bipartiteOp_bipartiteOp]

/-- Conjugation by `bipartiteOp` negates `inhomWalkWC α 0`. -/
theorem bipartiteOp_inhomWalkWC (α : ℝ) (ψ : WalkHilbert) :
    bipartiteOp (inhomWalkWC α 0 (bipartiteOp ψ)) = -inhomWalkWC α 0 ψ := by
  ext ⟨n, ξ⟩
  rw [inhomWalkWC_apply, inhomWalkWC_apply, inhomCoin_def,
    lp.coeFn_neg, Pi.neg_apply, bipartiteOp_apply]
  cases ξ
  · simp only [shiftOperator_apply_L, coinOperator_apply, bipartiteOp_apply]
    linear_combination
      ((inhomLocalUnitary α 0 (n + 1)).1 .L .L * ψ (n + 1, .L) +
        (inhomLocalUnitary α 0 (n + 1)).1 .L .R * ψ (n + 1, .R)) *
        neg_one_zpow_mul_add_one n
  · simp only [shiftOperator_apply_R, coinOperator_apply, bipartiteOp_apply]
    linear_combination
      ((inhomLocalUnitary α 0 (n - 1)).1 .R .L * ψ (n - 1, .L) +
        (inhomLocalUnitary α 0 (n - 1)).1 .R .R * ψ (n - 1, .R)) *
        neg_one_zpow_mul_sub_one n

/-- Diagonal sublattice parity matrix on `CWIndex Q` with entries `(-1)^n`. -/
noncomputable def bipartiteMatrix (Q : ℕ) : Matrix (CWIndex Q) (CWIndex Q) ℂ :=
  Matrix.diagonal fun i ↦ (-1 : ℂ) ^ i.1.1

@[simp]
lemma bipartiteMatrix_apply (Q : ℕ) (i j : CWIndex Q) :
    bipartiteMatrix Q i j = if i = j then (-1 : ℂ) ^ i.1.1 else 0 := by
  simp [bipartiteMatrix, Matrix.diagonal_apply]

@[simp]
lemma bipartiteMatrix_mul_self (Q : ℕ) : bipartiteMatrix Q * bipartiteMatrix Q = 1 := by
  rw [bipartiteMatrix, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [neg_one_zpow_mul_self]

/-- Conjugation by `bipartiteMatrix Q` negates `cwMatrix α Q`. -/
theorem bipartiteMatrix_mul_cwMatrix (α : ℝ) (Q : ℕ) :
    bipartiteMatrix Q * cwMatrix α Q * bipartiteMatrix Q = -cwMatrix α Q := by
  ext i j
  rw [bipartiteMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, cwMatrix_apply]
  cases hξ : j.1.2 <;> dsimp only <;> split_ifs with hij
  · rw [hij]
    linear_combination (inhomLocalUnitary α 0 i.1.1).1 i.1.2 .L * neg_one_zpow_mul_add_one i.1.1
  · ring
  · rw [hij]
    linear_combination (inhomLocalUnitary α 0 i.1.1).1 i.1.2 .R * neg_one_zpow_mul_sub_one i.1.1
  · ring

/-- Bipartite symmetry `(P3)` on `cwMatrix α Q`: `μ` is an eigenvalue iff `-μ` is. -/
theorem hasEigenvalue_cwMatrix_neg_iff (α : ℝ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) (-μ) := by
  suffices hfwd :
      ∀ μ₀ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) μ₀ →
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrix α Q)) (-μ₀) from
    ⟨hfwd μ, fun h ↦ by simpa using hfwd (-μ) h⟩
  intro μ₀ hμ₀
  have hneg := (hasEigenvalue_toLin'_of_involutive_conj (bipartiteMatrix_mul_self Q)
    (bipartiteMatrix_mul_cwMatrix α Q) μ₀).mp hμ₀
  rw [Module.End.hasEigenvalue_iff] at hneg ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
    Matrix.neg_mulVec] at hneg ⊢
  obtain ⟨v, hv, hne⟩ := hneg
  refine ⟨v, ?_, hne⟩
  calc cwMatrix α Q *ᵥ v = -(-(cwMatrix α Q *ᵥ v)) := by ring
    _ = -(μ₀ • v) := by rw [hv]
    _ = (-μ₀) • v := by simp [neg_smul]

/-- Property `(P3)` on `cwMatrixPQ P Q`: `μ` is an eigenvalue iff `-μ` is. -/
theorem theorem2_P3_cwMatrix (P : ℤ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) (-μ) := by
  rw [cwMatrixPQ_def]; exact hasEigenvalue_cwMatrix_neg_iff _ Q μ

/-- Property `(P3)` on the full `WalkHilbert`: `μ` is an eigenvalue of `inhomWalkWC α 0` iff
`-μ` is. -/
theorem theorem2_P3_full (α : ℝ) (μ : ℂ) :
    (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
      (toEnd (inhomWalkWC α 0)).HasEigenvalue (-μ) := by
  suffices hfwd :
      ∀ μ₀ : ℂ, (toEnd (inhomWalkWC α 0)).HasEigenvalue μ₀ →
        (toEnd (inhomWalkWC α 0)).HasEigenvalue (-μ₀) from
    ⟨hfwd μ, fun h ↦ by simpa using hfwd (-μ) h⟩
  intro μ₀ hμ₀
  rw [Module.End.hasEigenvalue_iff] at hμ₀ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff] at hμ₀ ⊢
  obtain ⟨ψ, hψ, hne⟩ := hμ₀
  change inhomWalkWC α 0 ψ = μ₀ • ψ at hψ
  refine ⟨bipartiteOp ψ, ?_, fun h0 ↦ hne ?_⟩
  · change inhomWalkWC α 0 (bipartiteOp ψ) = (-μ₀) • bipartiteOp ψ
    calc inhomWalkWC α 0 (bipartiteOp ψ)
        = bipartiteOp (bipartiteOp (inhomWalkWC α 0 (bipartiteOp ψ))) :=
            (bipartiteOp_bipartiteOp _).symm
      _ = bipartiteOp (-inhomWalkWC α 0 ψ) := by rw [bipartiteOp_inhomWalkWC]
      _ = (-μ₀) • bipartiteOp ψ := by rw [hψ, map_neg, map_smul, neg_smul]
  · calc ψ = bipartiteOp (bipartiteOp ψ) := (bipartiteOp_bipartiteOp ψ).symm
      _ = bipartiteOp 0 := by rw [h0]
      _ = 0 := map_zero bipartiteOp

/-! ### Property (P5): Eigenvalues `±1, ±i` for `α = P / (4Q)` -/

private noncomputable def ratEps (P : ℤ) : ℝ := (-1 : ℝ) ^ ((P + 1) / 2)

private lemma ratEps_sq (P : ℤ) : ratEps P ^ 2 = 1 := by
  rw [ratEps, sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  exact Even.neg_one_zpow ⟨(P + 1) / 2, rfl⟩

private lemma ratEps_cast (P : ℤ) : ((ratEps P : ℝ) : ℂ) = (-1 : ℂ) ^ ((P + 1) / 2) := by
  rw [ratEps]; push_cast; rfl

private noncomputable def kappaSeq (P : ℤ) (Q : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let n : ℤ := -(Q : ℤ) + (k + 1 : ℕ)
    let θ := inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n
    ((1 + ratEps P * Real.sin θ) / Real.cos θ) * kappaSeq P Q k

private noncomputable def eigvecOne (P : ℤ) (Q : ℕ) (i : CWIndex Q) : ℂ :=
  match i.1.2 with
  | Chirality.L => ((kappaSeq P Q (i.1.1 - 1 + Q).toNat : ℝ) : ℂ)
  | Chirality.R => ((ratEps P * kappaSeq P Q (i.1.1 + Q).toNat : ℝ) : ℂ)

private lemma one_eig_L_step {c s ε κ : ℝ} (hc : c ≠ 0) :
    c * (((1 + ε * s) / c) * κ) - s * (ε * κ) = κ := by
  field_simp [hc]; ring

private lemma one_eig_R_step {c s ε κ : ℝ} (hc : c ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hε : ε ^ 2 = 1) :
    s * (((1 + ε * s) / c) * κ) + c * (ε * κ) = ε * (((1 + ε * s) / c) * κ) := by
  have hL : s * (((1 + ε * s) / c) * κ) + c * (ε * κ) =
      (s * (1 + ε * s) * κ + c ^ 2 * ε * κ) / c := by
    field_simp [hc]
  have hR : ε * (((1 + ε * s) / c) * κ) = (ε * (1 + ε * s) * κ) / c := by
    field_simp [hc]
  rw [hL, hR]
  congr 1
  linear_combination (ε * κ) * hcs - (s * κ) * hε

private lemma hasEigenvalue_one_of_coprime {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (hcop : Nat.Coprime P.natAbs Q) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) 1 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨eigvecOne P Q, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, one_smul, Matrix.toLin'_apply]
    ext i
    rw [cwMatrixPQ_mulVec_apply hP hQ]
    by_cases hneg : i.1.1 = -(Q : ℤ)
    · have hR : i = cwR (-(Q : ℤ)) le_rfl (by omega) :=
        Subtype.ext (Prod.ext hneg (i.2.2.1 hneg))
      rw [hR]
      simp [eigvecOne, kappaSeq, ratEps_cast]
    · by_cases hpos : i.1.1 = (Q : ℤ)
      · have hL : i = cwL (Q : ℤ) (by omega) le_rfl :=
          Subtype.ext (Prod.ext hpos (i.2.2.2 hpos))
        have hne : (Q : ℤ) ≠ -(Q : ℤ) := by omega
        rw [hL]
        simp only [val_cwL, hne, ↓reduceDIte, eigvecOne, val_cwR]
        rw [← ratEps_cast, ← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        rw [← mul_assoc, ← sq, ratEps_sq, one_mul]
      · have hlo : -(Q : ℤ) < i.1.1 := by have := i.2.1.1; omega
        have hhi : i.1.1 < (Q : ℤ) := by have := i.2.1.2; omega
        have hcos : Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1) ≠ 0 :=
          mt (isReflectionWall_iff _ _ _).mpr
            (not_isReflectionWall_rational_interior hQ hcop hlo hhi)
        have hcs := Real.cos_sq_add_sin_sq (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1)
        let k : ℕ := (i.1.1 - 1 + Q).toNat
        have hk : (k : ℤ) = i.1.1 - 1 + Q := Int.toNat_of_nonneg (by omega)
        have hk1 : (i.1.1 + Q).toNat = k + 1 := by omega
        have hn_eq : -(Q : ℤ) + (k + 1 : ℕ) = i.1.1 := by omega
        rcases i with ⟨⟨n, ξ⟩, hi⟩
        dsimp only at hneg hpos hlo hhi hcos hcs hk hk1 hn_eq
        simp only [hneg, hpos, ↓reduceDIte]
        have hkap :
            kappaSeq P Q (k + 1) =
              ((1 + ratEps P * Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n)) /
                Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n)) * kappaSeq P Q k := by
          simp only [kappaSeq, hn_eq]
        have hidxL : (n + 1 - 1 + Q).toNat = k + 1 := by omega
        have hidxR : (n - 1 + Q).toNat = k := by rfl
        cases ξ
        · simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, eigvecOne, val_cwL, val_cwR,
            hidxL, hidxR, hkap]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            ← Complex.ofReal_add]
          exact congrArg ((↑) : ℝ → ℂ) (by simpa [sub_eq_add_neg] using one_eig_L_step hcos)
        · simp only [inhomLocalUnitary_RL, inhomLocalUnitary_RR, eigvecOne, val_cwL, val_cwR,
            hidxL, hidxR, hk1, hkap]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          exact congrArg ((↑) : ℝ → ℂ) (one_eig_R_step hcos hcs (ratEps_sq P))
  · intro h0
    have heval := congrFun h0 (cwR (Q := Q) (-(Q : ℤ)) le_rfl (by omega))
    simp only [eigvecOne, val_cwR, neg_add_cancel, Int.toNat_zero, kappaSeq, mul_one,
      Pi.zero_apply] at heval
    have hre : ratEps P = 0 := by exact_mod_cast heval
    have hsq := ratEps_sq P
    rw [hre] at hsq; norm_num at hsq

private noncomputable def sigmaSign (P : ℤ) (Q : ℕ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ (n + (Q : ℤ)) * (-Complex.I * (ratEps P : ℂ))

private lemma sigmaSign_sq (P : ℤ) (Q : ℕ) (n : ℤ) : sigmaSign P Q n ^ 2 = -1 := by
  have heps : ((ratEps P : ℂ) ^ 2) = 1 := by exact_mod_cast ratEps_sq P
  rw [sigmaSign, mul_pow, sq ((-1 : ℂ) ^ _), neg_one_zpow_mul_self, one_mul,
    mul_pow, neg_sq, Complex.I_sq, heps, mul_one]

private lemma sigmaSign_sub_one (P : ℤ) (Q : ℕ) (n : ℤ) :
    sigmaSign P Q (n - 1) = -sigmaSign P Q n := by
  rw [sigmaSign, sigmaSign]
  have hexp : n - 1 + (Q : ℤ) = (n + (Q : ℤ)) + (-1 : ℤ) := by ring
  rw [hexp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  norm_num

private noncomputable def tauSeq (P : ℤ) (Q : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    let n : ℤ := -(Q : ℤ) + (k + 1 : ℕ)
    let θ := inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n
    ((Complex.I - (Real.sin θ : ℂ) * sigmaSign P Q n) / (Real.cos θ : ℂ)) * tauSeq P Q k

private noncomputable def eigvecI (P : ℤ) (Q : ℕ) (i : CWIndex Q) : ℂ :=
  match i.1.2 with
  | Chirality.L => tauSeq P Q (i.1.1 - 1 + Q).toNat
  | Chirality.R => sigmaSign P Q i.1.1 * tauSeq P Q (i.1.1 + Q).toNat

private lemma I_eig_R_step {c s σ τ : ℂ} (hc : c ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hσ : σ ^ 2 = -1) :
    s * (((Complex.I - s * σ) / c) * τ) + c * (-σ * τ) =
      Complex.I * (σ * (((Complex.I - s * σ) / c) * τ)) := by
  have hL : s * (((Complex.I - s * σ) / c) * τ) + c * (-σ * τ) =
      (s * (Complex.I - s * σ) * τ - c ^ 2 * σ * τ) / c := by
    field_simp [hc]; ring
  have hR : Complex.I * (σ * (((Complex.I - s * σ) / c) * τ)) =
      (Complex.I * σ * (Complex.I - s * σ) * τ) / c := by
    field_simp [hc]
  rw [hL, hR]
  congr 1
  linear_combination -(σ * τ) * hcs + (Complex.I * s * τ) * hσ - (σ * τ) * Complex.I_sq

private lemma hasEigenvalue_I_of_coprime {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (hcop : Nat.Coprime P.natAbs Q) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) Complex.I := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨eigvecI P Q, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    ext i
    rw [cwMatrixPQ_mulVec_apply hP hQ, Pi.smul_apply, smul_eq_mul]
    by_cases hneg : i.1.1 = -(Q : ℤ)
    · have hR : i = cwR (-(Q : ℤ)) le_rfl (by omega) :=
        Subtype.ext (Prod.ext hneg (i.2.2.1 hneg))
      rw [hR]
      simp only [eigvecI, val_cwR, val_cwL, add_sub_cancel_right, neg_add_cancel, Int.toNat_zero,
        tauSeq, mul_one, sigmaSign, zpow_zero, one_mul, ← ratEps_cast]
      calc (ratEps P : ℂ) = -(Complex.I * Complex.I) * (ratEps P : ℂ) := by
            rw [Complex.I_mul_I, neg_neg, one_mul]
        _ = Complex.I * (-Complex.I * (ratEps P : ℂ)) := by ring
    · by_cases hpos : i.1.1 = (Q : ℤ)
      · have hL : i = cwL (Q : ℤ) (by omega) le_rfl :=
          Subtype.ext (Prod.ext hpos (i.2.2.2 hpos))
        have hne : (Q : ℤ) ≠ -(Q : ℤ) := by omega
        rw [hL]
        simp only [val_cwL, hne, ↓reduceDIte, eigvecI, val_cwR]
        rw [← ratEps_cast]
        have heps : ((ratEps P : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast ratEps_sq P
        have hodd : (-1 : ℂ) ^ ((Q : ℤ) - 1 + (Q : ℤ)) = -1 :=
          Odd.neg_one_zpow ⟨(Q : ℤ) - 1, by ring⟩
        calc (ratEps P : ℂ) * (sigmaSign P Q ((Q : ℤ) - 1) * tauSeq P Q ((Q : ℤ) - 1 + Q).toNat)
            = (ratEps P : ℂ) * (((-1 : ℂ) ^ ((Q : ℤ) - 1 + (Q : ℤ)) *
                (-Complex.I * (ratEps P : ℂ))) * tauSeq P Q ((Q : ℤ) - 1 + Q).toNat) := by
                rw [sigmaSign]
          _ = Complex.I * ((ratEps P : ℂ) ^ 2) * tauSeq P Q ((Q : ℤ) - 1 + Q).toNat := by
                rw [hodd]; ring
          _ = Complex.I * tauSeq P Q ((Q : ℤ) - 1 + Q).toNat := by rw [heps, mul_one]
      · have hlo : -(Q : ℤ) < i.1.1 := by have := i.2.1.1; omega
        have hhi : i.1.1 < (Q : ℤ) := by have := i.2.1.2; omega
        have hcos : Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1) ≠ 0 :=
          mt (isReflectionWall_iff _ _ _).mpr
            (not_isReflectionWall_rational_interior hQ hcop hlo hhi)
        have hcosC : (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hcos
        have hcs :
            (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1) : ℂ) ^ 2 +
              (Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1)
        let k : ℕ := (i.1.1 - 1 + Q).toNat
        have hk : (k : ℤ) = i.1.1 - 1 + Q := Int.toNat_of_nonneg (by omega)
        have hk1 : (i.1.1 + Q).toNat = k + 1 := by omega
        have hn_eq : -(Q : ℤ) + (k + 1 : ℕ) = i.1.1 := by omega
        rcases i with ⟨⟨n, ξ⟩, hi⟩
        dsimp only at hneg hpos hlo hhi hcos hcosC hcs hk hk1 hn_eq
        simp only [hneg, hpos, ↓reduceDIte]
        have htau :
            tauSeq P Q (k + 1) =
              ((Complex.I -
                  (Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) * sigmaSign P Q n) /
                (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ)) * tauSeq P Q k := by
          simp only [tauSeq, hn_eq]
        have hidxL : (n + 1 - 1 + Q).toNat = k + 1 := by omega
        have hidxR : (n - 1 + Q).toNat = k := by rfl
        cases ξ
        · simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, eigvecI, val_cwL, val_cwR,
            hidxL, hidxR, sigmaSign_sub_one, htau]
          field_simp [hcosC]; ring
        · simp only [inhomLocalUnitary_RL, inhomLocalUnitary_RR, eigvecI, val_cwL, val_cwR,
            hidxL, hidxR, hk1, sigmaSign_sub_one, htau]
          exact I_eig_R_step hcosC hcs (sigmaSign_sq P Q n)
  · intro h0
    have heval := congrFun h0 (cwL (Q := Q) (-(Q : ℤ) + 1) (by omega) (by omega))
    simp only [eigvecI, val_cwL, add_sub_cancel_right, neg_add_cancel, Int.toNat_zero, tauSeq,
      Pi.zero_apply] at heval
    norm_num at heval

private lemma hasEigenvalue_cwMatrixPQ_lift {P P' : ℤ} {Q Q' : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hP' : Odd P') (hQ' : 0 < Q') (hQle : Q' ≤ Q)
    (halpha : (P : ℝ) / (4 * (Q : ℝ)) = (P' : ℝ) / (4 * (Q' : ℝ)))
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P' Q')) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ := by
  rw [hasEigenvalue_toLin'_iff_toEuclideanLin] at hμ ⊢
  rw [Module.End.hasEigenvalue_iff] at hμ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff] at hμ ⊢
  obtain ⟨x', hx', hne⟩ := hμ
  let extVec : CWIndex Q → ℂ := fun i ↦
    if hi : (-(Q' : ℤ) ≤ i.1.1 ∧ i.1.1 ≤ Q') ∧
        (i.1.1 = -(Q' : ℤ) → i.1.2 = Chirality.R) ∧
        (i.1.1 = (Q' : ℤ) → i.1.2 = Chirality.L) then
      x'.ofLp ⟨i.1, hi⟩
    else 0
  let x : EuclideanSpace ℂ (CWIndex Q) := WithLp.toLp 2 extVec
  have hembed : cwEmbed Q x = cwEmbed Q' x' := by
    ext p
    by_cases hp' :
        (-(Q' : ℤ) ≤ p.1 ∧ p.1 ≤ Q') ∧
          (p.1 = -(Q' : ℤ) → p.2 = Chirality.R) ∧ (p.1 = (Q' : ℤ) → p.2 = Chirality.L)
    · have hp :
          (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
            (p.1 = -(Q : ℤ) → p.2 = Chirality.R) ∧ (p.1 = (Q : ℤ) → p.2 = Chirality.L) := by
        rcases hp' with ⟨⟨hlo, hhi⟩, hL, hR⟩
        refine ⟨⟨by omega, by omega⟩, fun h ↦ ?_, fun h ↦ ?_⟩
        · have : Q' = Q := by omega
          subst this; exact hL h
        · have : Q' = Q := by omega
          subst this; exact hR h
      have h1 : cwEmbed Q x p = x.ofLp ⟨p, hp⟩ := cwEmbed_apply_coe Q x ⟨p, hp⟩
      have h2 : cwEmbed Q' x' p = x'.ofLp ⟨p, hp'⟩ := cwEmbed_apply_coe Q' x' ⟨p, hp'⟩
      rw [h1, h2]
      change extVec ⟨p, hp⟩ = x'.ofLp ⟨p, hp'⟩
      dsimp only [extVec]
      split_ifs
      rfl
    · have hR0 : cwEmbed Q' x' p = 0 := by
        rw [cwEmbed_apply]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hp'
      rw [hR0]
      by_cases hp :
          (-(Q : ℤ) ≤ p.1 ∧ p.1 ≤ Q) ∧
            (p.1 = -(Q : ℤ) → p.2 = Chirality.R) ∧ (p.1 = (Q : ℤ) → p.2 = Chirality.L)
      · have h1 : cwEmbed Q x p = x.ofLp ⟨p, hp⟩ := cwEmbed_apply_coe Q x ⟨p, hp⟩
        rw [h1]
        change extVec ⟨p, hp⟩ = 0
        dsimp only [extVec]
        split_ifs
        rfl
      · rw [cwEmbed_apply]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hp
  refine ⟨x, ?_, fun h0 ↦ hne ?_⟩
  · apply (cwEmbed Q).injective
    calc cwEmbed Q (Matrix.toEuclideanLin (cwMatrixPQ P Q) x)
        = inhomWalkCW ((P : ℝ) / (4 * (Q : ℝ))) 0 (cwEmbed Q x) :=
            (inhomWalkCW_cwEmbed hP hQ x).symm
      _ = inhomWalkCW ((P' : ℝ) / (4 * (Q' : ℝ))) 0 (cwEmbed Q' x') := by rw [halpha, hembed]
      _ = cwEmbed Q' (Matrix.toEuclideanLin (cwMatrixPQ P' Q') x') :=
            inhomWalkCW_cwEmbed hP' hQ' x'
      _ = cwEmbed Q (μ • x) := by rw [hx', map_smul, ← hembed, map_smul]
  · apply (cwEmbed Q').injective; rw [← hembed, h0, map_zero, map_zero]

/-- Property `(P5)` on `cwMatrixPQ P Q`: for every odd `P : ℤ` and `Q > 0` (without coprimality),
`1`, `-1`, `i`, and `-i` are eigenvalues of `cwMatrixPQ P Q`. -/
theorem theorem2_P5_cwMatrix {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    ∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ := by
  let d : ℕ := Nat.gcd P.natAbs Q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right P.natAbs hQ
  have hd_dvd_Q : d ∣ Q := Nat.gcd_dvd_right P.natAbs Q
  have hd_dvd_P : (d : ℤ) ∣ P := Int.natCast_dvd.mpr (Nat.gcd_dvd_left P.natAbs Q)
  let Q' : ℕ := Q / d
  let P' : ℤ := P / (d : ℤ)
  have hQ_eq : Q = d * Q' := (Nat.mul_div_cancel' hd_dvd_Q).symm
  have hP_eq : P = (d : ℤ) * P' := (Int.mul_ediv_cancel' hd_dvd_P).symm
  have hQ'_pos : 0 < Q' := Nat.div_pos (Nat.le_of_dvd hQ hd_dvd_Q) hd_pos
  have hP'_odd : Odd P' := (Int.odd_mul.mp (hP_eq ▸ hP)).2
  have hcop : Nat.Coprime P'.natAbs Q' := by
    have hPabs_eq : P.natAbs = d * P'.natAbs := by
      have := congrArg Int.natAbs hP_eq; simpa [Int.natAbs_mul] using this
    have hgcd_eq : d * 1 = d * Nat.gcd P'.natAbs Q' := by
      calc d * 1 = Nat.gcd P.natAbs Q := by ring
        _ = Nat.gcd (d * P'.natAbs) (d * Q') := by rw [← hPabs_eq, ← hQ_eq]
        _ = d * Nat.gcd P'.natAbs Q' := Nat.gcd_mul_left d P'.natAbs Q'
    exact (Nat.mul_left_cancel hd_pos hgcd_eq).symm
  have halpha : (P : ℝ) / (4 * (Q : ℝ)) = (P' : ℝ) / (4 * (Q' : ℝ)) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hQ'R : (Q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ'_pos.ne'
    have hPR : (P : ℝ) = (d : ℝ) * (P' : ℝ) := by exact_mod_cast hP_eq
    have hQR : (Q : ℝ) = (d : ℝ) * (Q' : ℝ) := by exact_mod_cast hQ_eq
    rw [hPR, hQR]; field_simp [hdR, hQ'R]
  have h1 := hasEigenvalue_cwMatrixPQ_lift hP hQ hP'_odd hQ'_pos (Nat.div_le_self Q d) halpha
    (hasEigenvalue_one_of_coprime hP'_odd hQ'_pos hcop)
  have hI := hasEigenvalue_cwMatrixPQ_lift hP hQ hP'_odd hQ'_pos (Nat.div_le_self Q d) halpha
    (hasEigenvalue_I_of_coprime hP'_odd hQ'_pos hcop)
  intro μ hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact h1
  · exact (theorem2_P3_cwMatrix P Q 1).mp h1
  · exact hI
  · exact (theorem2_P3_cwMatrix P Q Complex.I).mp hI

/-- Property `(P5)` on `confinedWCMatrixPQ P Q`: `1`, `-1`, `i`, and `-i` are eigenvalues. -/
theorem theorem2_P5_confinedWC {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    ∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ := by
  intro μ hμ
  rw [hasEigenvalue_toLin'_iff_toEuclideanLin, ← hasEigenvalue_cwMatrixPQ_iff_confinedWCMatrixPQ,
    ← hasEigenvalue_toLin'_iff_toEuclideanLin]
  exact theorem2_P5_cwMatrix hP hQ μ hμ

/-- Property `(P5)` on the full `WalkHilbert`: `1`, `-1`, `i`, and `-i` are eigenvalues of
`inhomWalkWC (P / (4Q)) 0` for every odd `P : ℤ` and `Q > 0`. -/
theorem theorem2_P5_full {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q) :
    ∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      (toEnd (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0)).HasEigenvalue μ := by
  intro μ hμ
  apply hasEigenvalue_cwMatrixPQ_imp_inhomWalkWC hP hQ
  rw [← hasEigenvalue_toLin'_iff_toEuclideanLin]
  exact theorem2_P5_cwMatrix hP hQ μ hμ

/-! ### Property (P6): `α ↦ α + 1/2`, `λ ↦ i λ` Symmetry -/

private lemma cos_inhomAngle_add_half (α : ℝ) (n : ℤ) :
    Real.cos (inhomAngle (α + 1 / 2) 0 n) = (-1 : ℝ) ^ n * Real.cos (inhomAngle α 0 n) := by
  have hang : inhomAngle (α + 1 / 2) 0 n = inhomAngle α 0 n + (n : ℝ) * Real.pi := by
    rw [inhomAngle_def, inhomAngle_def]; ring
  rw [hang, Real.cos_add_int_mul_pi]

private lemma sin_inhomAngle_add_half (α : ℝ) (n : ℤ) :
    Real.sin (inhomAngle (α + 1 / 2) 0 n) = (-1 : ℝ) ^ n * Real.sin (inhomAngle α 0 n) := by
  have hang : inhomAngle (α + 1 / 2) 0 n = inhomAngle α 0 n + (n : ℝ) * Real.pi := by
    rw [inhomAngle_def, inhomAngle_def]; ring
  rw [hang, Real.sin_add_int_mul_pi]

/-- Local coin relation `Ĉ_n(α + 1/2, 0) = (-1)^n • Ĉ_n(α, 0)`. -/
theorem inhomLocalUnitary_add_half (α : ℝ) (n : ℤ) :
    (inhomLocalUnitary (α + 1 / 2) 0 n).1 = (-1 : ℂ) ^ n • (inhomLocalUnitary α 0 n).1 := by
  ext ξ ζ
  rw [Matrix.smul_apply, smul_eq_mul]
  cases ξ <;> cases ζ <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, cos_inhomAngle_add_half, sin_inhomAngle_add_half,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_one,
      mul_neg]

private lemma rat_add_half (P : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    ((P + 2 * (Q : ℤ) : ℤ) : ℝ) / (4 * (Q : ℝ)) = (P : ℝ) / (4 * (Q : ℝ)) + 1 / 2 := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
  push_cast; field_simp [hQ0]; ring

/-- Entrywise scaling relation for `cwMatrix (α + 1/2) Q` on vectors. -/
theorem cwMatrix_add_half_mulVec (α : ℝ) (Q : ℕ) (v : CWIndex Q → ℂ) (i : CWIndex Q) :
    (cwMatrix (α + 1 / 2) Q *ᵥ v) i = (-1 : ℂ) ^ i.1.1 * (cwMatrix α Q *ᵥ v) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hentry : cwMatrix (α + 1 / 2) Q i j = (-1 : ℂ) ^ i.1.1 * cwMatrix α Q i j := by
    have hlocal := congrFun (congrFun (inhomLocalUnitary_add_half α i.1.1) i.1.2)
    rw [cwMatrix_apply, cwMatrix_apply]
    cases hξ : j.1.2 <;> dsimp only <;> split_ifs
    · simpa [Matrix.smul_apply, smul_eq_mul] using hlocal Chirality.L
    · ring
    · simpa [Matrix.smul_apply, smul_eq_mul] using hlocal Chirality.R
    · ring
  rw [hentry, mul_assoc]

/-- Left boundary equation of `\label{eq: CW_dynamics_3}` at site `-Q`. -/
theorem cwMatrixPQ_add_half_mulVec_negQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (v : CWIndex Q → ℂ) :
    (cwMatrixPQ (P + 2 * (Q : ℤ)) Q *ᵥ v) (cwR (-(Q : ℤ)) le_rfl (by omega)) =
      (-1 : ℂ) ^ (-(Q : ℤ)) * (-1 : ℂ) ^ ((P + 1) / 2) *
        v (cwL (-(Q : ℤ) + 1) (by omega) (by omega)) := by
  have hP' : Odd (P + 2 * (Q : ℤ)) := hP.add_even ⟨Q, by ring⟩
  rw [cwMatrixPQ_mulVec_negQ hP' hQ v]
  have hdiv : (P + 2 * (Q : ℤ) + 1) / 2 = -(Q : ℤ) + (P + 1) / 2 + 2 * (Q : ℤ) := by omega
  have heven : (-1 : ℂ) ^ (2 * (Q : ℤ)) = 1 := Even.neg_one_zpow ⟨Q, two_mul (Q : ℤ)⟩
  rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    heven, mul_one]

/-- Right boundary equation of `\label{eq: CW_dynamics_3}` at site `Q`. -/
theorem cwMatrixPQ_add_half_mulVec_posQ {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (v : CWIndex Q → ℂ) :
    (cwMatrixPQ (P + 2 * (Q : ℤ)) Q *ᵥ v) (cwL (Q : ℤ) (by omega) le_rfl) =
      (-1 : ℂ) ^ (Q : ℤ) * (-1 : ℂ) ^ ((P + 1) / 2) *
        v (cwR ((Q : ℤ) - 1) (by omega) (by omega)) := by
  have hP' : Odd (P + 2 * (Q : ℤ)) := hP.add_even ⟨Q, by ring⟩
  rw [cwMatrixPQ_mulVec_posQ hP' hQ v]
  have hdiv : (P + 2 * (Q : ℤ) + 1) / 2 = (Q : ℤ) + (P + 1) / 2 := by omega
  rw [hdiv, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

/-- Full coordinate action of `cwMatrixPQ (P + 2Q) Q` matching `\label{eq: CW_dynamics_3}`. -/
theorem cwMatrixPQ_add_half_mulVec {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    (v : CWIndex Q → ℂ) (i : CWIndex Q) :
    (cwMatrixPQ (P + 2 * (Q : ℤ)) Q *ᵥ v) i =
      if hneg : i.1.1 = -(Q : ℤ) then
        (-1 : ℂ) ^ (-(Q : ℤ)) * (-1 : ℂ) ^ ((P + 1) / 2) *
          v (cwL (-(Q : ℤ) + 1) (by omega) (by omega))
      else if hpos : i.1.1 = (Q : ℤ) then
        (-1 : ℂ) ^ (Q : ℤ) * (-1 : ℂ) ^ ((P + 1) / 2) *
          v (cwR ((Q : ℤ) - 1) (by omega) (by omega))
      else
        (-1 : ℂ) ^ i.1.1 *
          ((inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.L *
              v (cwL (i.1.1 + 1) (by have := i.2.1.1; omega) (by have := i.2.1.2; omega)) +
            (inhomLocalUnitary ((P : ℝ) / (4 * (Q : ℝ))) 0 i.1.1).1 i.1.2 Chirality.R *
              v (cwR (i.1.1 - 1) (by have := i.2.1.1; omega) (by have := i.2.1.2; omega))) := by
  by_cases hneg : i.1.1 = -(Q : ℤ)
  · have hi : i = cwR (-(Q : ℤ)) le_rfl (by omega) :=
      Subtype.ext (Prod.ext hneg (i.2.2.1 hneg))
    rw [hi]; simp [cwMatrixPQ_add_half_mulVec_negQ hP hQ v]
  · by_cases hpos : i.1.1 = (Q : ℤ)
    · have hi : i = cwL (Q : ℤ) (by omega) le_rfl :=
        Subtype.ext (Prod.ext hpos (i.2.2.2 hpos))
      have hne : (Q : ℤ) ≠ -(Q : ℤ) := by omega
      rw [hi]; simp [hne, cwMatrixPQ_add_half_mulVec_posQ hP hQ v]
    · simp only [hneg, hpos, ↓reduceDIte]
      rw [cwMatrixPQ_def, rat_add_half P hQ, cwMatrix_add_half_mulVec, ← cwMatrixPQ_def,
        cwMatrixPQ_mulVec_apply hP hQ]
      simp [hneg, hpos]

/-- Even-odd gauge transformation `\label{trans}` on `CWIndex Q → ℂ`, sending `v(n, ξ)` to
`v(n, ξ)` for even `n` and `i * v(n, ξ)` for odd `n`. -/
noncomputable def gaugeEvenOdd {Q : ℕ} (v : CWIndex Q → ℂ) : CWIndex Q → ℂ :=
  fun i ↦ if Even i.1.1 then v i else Complex.I * v i

@[simp]
lemma gaugeEvenOdd_apply {Q : ℕ} (v : CWIndex Q → ℂ) (i : CWIndex Q) :
    gaugeEvenOdd v i = if Even i.1.1 then v i else Complex.I * v i := by
  change (if Even i.1.1 then v i else Complex.I * v i) = _
  split_ifs <;> rfl

lemma gaugeEvenOdd_even {Q : ℕ} (v : CWIndex Q → ℂ) {i : CWIndex Q} (hi : Even i.1.1) :
    gaugeEvenOdd v i = v i := by simp [hi]

lemma gaugeEvenOdd_odd {Q : ℕ} (v : CWIndex Q → ℂ) {i : CWIndex Q} (hi : Odd i.1.1) :
    gaugeEvenOdd v i = Complex.I * v i := by
  simp [Int.not_even_iff_odd.mpr hi]

lemma gaugeEvenOdd_eq_zero_iff {Q : ℕ} (v : CWIndex Q → ℂ) :
    gaugeEvenOdd v = 0 ↔ v = 0 := by
  constructor
  · intro h; ext i; have hi := congrFun h i
    simp only [gaugeEvenOdd_apply, Pi.zero_apply] at hi
    split_ifs at hi
    · exact hi
    · exact (mul_eq_zero.mp hi).resolve_left Complex.I_ne_zero
  · rintro rfl; ext i; simp

private lemma cwMatrix_mulVec_gaugeEvenOdd (α : ℝ) (Q : ℕ) (v : CWIndex Q → ℂ) :
    cwMatrix (α + 1 / 2) Q *ᵥ gaugeEvenOdd v = Complex.I • gaugeEvenOdd (cwMatrix α Q *ᵥ v) := by
  ext i
  rw [cwMatrix_add_half_mulVec, Pi.smul_apply, smul_eq_mul, gaugeEvenOdd_apply,
    Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hterm :
      ∀ j : CWIndex Q,
        cwMatrix α Q i j * gaugeEvenOdd v j =
          (if Even i.1.1 then Complex.I else 1) * (cwMatrix α Q i j * v j) := by
    intro j
    rw [gaugeEvenOdd_apply, cwMatrix_apply]
    cases hξ : j.1.2 <;> dsimp only
    · by_cases h1 : j.1.1 = i.1.1 + 1
      · have hpar : ¬ Even j.1.1 ↔ Even i.1.1 := by rw [h1, Int.even_add_one, not_not]
        by_cases hev : Even i.1.1
        · have hj' : ¬ Even j.1.1 := hpar.mpr hev
          split_ifs; ring
        · have hj' : Even j.1.1 := not_not.mp ((not_congr hpar).mpr hev)
          split_ifs; ring
      · split_ifs <;> ring
    · by_cases h1 : j.1.1 = i.1.1 - 1
      · have hpar : ¬ Even j.1.1 ↔ Even i.1.1 := by
          have : i.1.1 = j.1.1 + 1 := by omega
          rw [this, Int.even_add_one]
        by_cases hev : Even i.1.1
        · have hj' : ¬ Even j.1.1 := hpar.mpr hev
          split_ifs; ring
        · have hj' : Even j.1.1 := not_not.mp ((not_congr hpar).mpr hev)
          split_ifs; ring
      · split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hev : Even i.1.1
  · rw [hev.neg_one_zpow]; simp [hev]
  · rw [(Int.not_even_iff_odd.mp hev).neg_one_zpow]
    simp only [hev, ↓reduceIte, one_mul, neg_one_mul]
    linear_combination -(∑ x : CWIndex Q, cwMatrix α Q i x * v x) * Complex.I_sq

/-- Gauge intertwining equation for `cwMatrixPQ` under `α ↦ α + 1/2`. -/
theorem cwMatrixPQ_add_half_mulVec_gaugeEvenOdd (P : ℤ) (Q : ℕ) (v : CWIndex Q → ℂ) :
    cwMatrixPQ (P + 2 * (Q : ℤ)) Q *ᵥ gaugeEvenOdd v =
      Complex.I • gaugeEvenOdd (cwMatrixPQ P Q *ᵥ v) := by
  rw [cwMatrixPQ_def, cwMatrixPQ_def]
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · ext i; exact False.elim (cwIndex_zero_false i)
  · rw [rat_add_half P hQ]
    exact cwMatrix_mulVec_gaugeEvenOdd _ Q v

/-- Forward direction of `(P6)` on `cwMatrixPQ P Q`: every eigenvalue `μ` of `cwMatrixPQ P Q`
yields an eigenvalue `i * μ` of `cwMatrixPQ (P + 2Q) Q`. -/
theorem theorem2_P6_cwMatrix_forward (P : ℤ) (Q : ℕ) (μ : ℂ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ (P + 2 * (Q : ℤ)) Q))
      (Complex.I * μ) := by
  rw [Module.End.hasEigenvalue_iff] at hμ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hμ ⊢
  obtain ⟨v, hv, hne⟩ := hμ
  refine ⟨gaugeEvenOdd v, ?_, fun h0 ↦ hne ((gaugeEvenOdd_eq_zero_iff v).mp h0)⟩
  rw [cwMatrixPQ_add_half_mulVec_gaugeEvenOdd, hv]
  ext i; simp only [Pi.smul_apply, smul_eq_mul, gaugeEvenOdd_apply]
  split_ifs <;> ring

/-- Full equivalence of `(P6)` on `cwMatrixPQ`: `μ` is an eigenvalue of `cwMatrixPQ P Q` iff
`i * μ` is an eigenvalue of `cwMatrixPQ (P + 2Q) Q`. -/
theorem theorem2_P6_cwMatrix_iff (P : ℤ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ (P + 2 * (Q : ℤ)) Q))
        (Complex.I * μ) := by
  refine ⟨theorem2_P6_cwMatrix_forward P Q μ, fun hμ ↦ ?_⟩
  rw [Module.End.hasEigenvalue_iff] at hμ ⊢
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hμ ⊢
  obtain ⟨w, hw, hne⟩ := hμ
  let v : CWIndex Q → ℂ := fun i ↦ if Even i.1.1 then w i else -Complex.I * w i
  have hgw : gaugeEvenOdd v = w := by
    ext i; dsimp [v]; rw [gaugeEvenOdd_apply]
    split_ifs
    · rfl
    · linear_combination -(w i) * Complex.I_sq
  refine ⟨v, ?_, fun h0 ↦ hne (by rw [← hgw, h0, (gaugeEvenOdd_eq_zero_iff 0).mpr rfl])⟩
  have heq : Complex.I • gaugeEvenOdd (cwMatrixPQ P Q *ᵥ v) =
      Complex.I • gaugeEvenOdd (μ • v) := by
    calc Complex.I • gaugeEvenOdd (cwMatrixPQ P Q *ᵥ v)
        = cwMatrixPQ (P + 2 * (Q : ℤ)) Q *ᵥ gaugeEvenOdd v :=
            (cwMatrixPQ_add_half_mulVec_gaugeEvenOdd P Q v).symm
      _ = (Complex.I * μ) • w := by rw [hgw, hw]
      _ = Complex.I • gaugeEvenOdd (μ • v) := by
          rw [← hgw]; ext i; simp only [Pi.smul_apply, smul_eq_mul, gaugeEvenOdd_apply]
          split_ifs <;> ring
  have heq2 := smul_right_injective (CWIndex Q → ℂ) Complex.I_ne_zero heq
  ext i; have hi := congrFun heq2 i; simp only [gaugeEvenOdd_apply] at hi
  split_ifs at hi
  · exact hi
  · exact mul_left_cancel₀ Complex.I_ne_zero hi

private noncomputable def gaugeEvenOddFactor (n : ℤ) : ℂ :=
  if Even n then 1 else Complex.I

private lemma norm_gaugeEvenOddFactor (n : ℤ) : ‖gaugeEvenOddFactor n‖ = 1 := by
  rw [gaugeEvenOddFactor]; split_ifs <;> simp

private lemma gaugeEvenOddFactor_inv_mul (n : ℤ) :
    (if Even n then (1 : ℂ) else -Complex.I) * gaugeEvenOddFactor n = 1 := by
  rw [gaugeEvenOddFactor]; split_ifs
  · norm_num
  · linear_combination -Complex.I_sq

/-- Unitary even-odd sublattice gauge operator `\label{trans}` on `WalkHilbert`. -/
noncomputable def gaugeEvenOddOp : WalkHilbert ≃ₗᵢ[ℂ] WalkHilbert :=
  diagWalkOp (fun p ↦ gaugeEvenOddFactor p.1)
    (fun p ↦ if Even p.1 then (1 : ℂ) else -Complex.I)
    (fun p ↦ norm_gaugeEvenOddFactor p.1)
    (fun p ↦ by split_ifs <;> simp)
    (fun p ↦ gaugeEvenOddFactor_inv_mul p.1)
    (fun p ↦ by rw [mul_comm]; exact gaugeEvenOddFactor_inv_mul p.1)

@[simp]
lemma gaugeEvenOddOp_apply (ψ : WalkHilbert) (n : ℤ) (ξ : Chirality) :
    gaugeEvenOddOp ψ (n, ξ) = (if Even n then (1 : ℂ) else Complex.I) * ψ (n, ξ) := by
  change gaugeEvenOddFactor n * ψ (n, ξ) = _
  rw [gaugeEvenOddFactor]

/-- Gauge intertwining on `WalkHilbert`:
`inhomWalkCW (α + 1/2) 0 (G ψ) = i • G (inhomWalkCW α 0 ψ)`. -/
theorem inhomWalkCW_add_half_gaugeEvenOddOp (α : ℝ) (ψ : WalkHilbert) :
    inhomWalkCW (α + 1 / 2) 0 (gaugeEvenOddOp ψ) =
      Complex.I • gaugeEvenOddOp (inhomWalkCW α 0 ψ) := by
  ext ⟨n, ξ⟩
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gaugeEvenOddOp_apply,
    inhomWalkCW_def, inhomWalkCW_def, evolutionCW_apply_coords, evolutionCW_apply_coords]
  have h1 := congrFun (congrFun (inhomLocalUnitary_add_half α n) ξ) Chirality.L
  have h2 := congrFun (congrFun (inhomLocalUnitary_add_half α n) ξ) Chirality.R
  simp only [Matrix.smul_apply, smul_eq_mul] at h1 h2
  rw [h1, h2, gaugeEvenOddOp_apply, gaugeEvenOddOp_apply]
  by_cases hev : Even n
  · have hodd1 : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr hev
    have hodd2 : ¬ Even (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      intro h; rw [this, Int.even_add_one] at hev; exact hev h
    rw [hev.neg_one_zpow]
    simp only [hev, hodd1, hodd2, ↓reduceIte, one_mul]; ring
  · have hev1 : Even (n + 1) := by rw [Int.even_add_one]; exact hev
    have hev2 : Even (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      rw [this, Int.even_add_one] at hev; exact not_not.mp hev
    rw [(Int.not_even_iff_odd.mp hev).neg_one_zpow]
    simp only [hev, hev1, hev2, ↓reduceIte, one_mul]
    linear_combination
      -((inhomLocalUnitary α 0 n).1 ξ .L * ψ (n + 1, .L) +
        (inhomLocalUnitary α 0 n).1 ξ .R * ψ (n - 1, .R)) * Complex.I_sq

/-- Property `(P6)` on the full `WalkHilbert`: for every `α : ℝ` and `μ : ℂ`, `μ` is an
eigenvalue of `inhomWalkWC α 0` iff `i * μ` is an eigenvalue of `inhomWalkWC (α + 1/2) 0`. -/
theorem theorem2_P6_full (α : ℝ) (μ : ℂ) :
    (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
      (toEnd (inhomWalkWC (α + 1 / 2) 0)).HasEigenvalue (Complex.I * μ) := by
  rw [inhomWalkWC_def, hasEigenvalue_evolutionWC_iff_evolutionCW, ← inhomWalkCW_def,
    inhomWalkWC_def, hasEigenvalue_evolutionWC_iff_evolutionCW, ← inhomWalkCW_def]
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff]
  simp only [Submodule.ne_bot_iff, Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨ψ, hψ, hne⟩
    change inhomWalkCW α 0 ψ = μ • ψ at hψ
    refine ⟨gaugeEvenOddOp ψ, ?_, fun h0 ↦ hne ?_⟩
    · change inhomWalkCW (α + 1 / 2) 0 (gaugeEvenOddOp ψ) = (Complex.I * μ) • gaugeEvenOddOp ψ
      rw [inhomWalkCW_add_half_gaugeEvenOddOp, hψ, map_smul, smul_smul]
    · calc ψ = gaugeEvenOddOp.symm (gaugeEvenOddOp ψ) := (gaugeEvenOddOp.symm_apply_apply ψ).symm
        _ = gaugeEvenOddOp.symm 0 := by rw [h0]
        _ = 0 := map_zero gaugeEvenOddOp.symm
  · rintro ⟨φ, hφ, hne⟩
    change inhomWalkCW (α + 1 / 2) 0 φ = (Complex.I * μ) • φ at hφ
    refine ⟨gaugeEvenOddOp.symm φ, ?_, fun h0 ↦ hne ?_⟩
    · change inhomWalkCW α 0 (gaugeEvenOddOp.symm φ) = μ • gaugeEvenOddOp.symm φ
      apply gaugeEvenOddOp.injective
      apply smul_right_injective WalkHilbert Complex.I_ne_zero
      calc Complex.I • gaugeEvenOddOp (inhomWalkCW α 0 (gaugeEvenOddOp.symm φ))
          = inhomWalkCW (α + 1 / 2) 0 (gaugeEvenOddOp (gaugeEvenOddOp.symm φ)) :=
              (inhomWalkCW_add_half_gaugeEvenOddOp α _).symm
        _ = (Complex.I * μ) • φ := by rw [gaugeEvenOddOp.apply_symm_apply, hφ]
        _ = Complex.I • gaugeEvenOddOp (μ • gaugeEvenOddOp.symm φ) := by
            rw [map_smul, gaugeEvenOddOp.apply_symm_apply, smul_smul]
    · calc φ = gaugeEvenOddOp (gaugeEvenOddOp.symm φ) := (gaugeEvenOddOp.apply_symm_apply φ).symm
        _ = gaugeEvenOddOp 0 := by rw [h0]
        _ = 0 := map_zero gaugeEvenOddOp

end Papers.arxiv_1104_2010
