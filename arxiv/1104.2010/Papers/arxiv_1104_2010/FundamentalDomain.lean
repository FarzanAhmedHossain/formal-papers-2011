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

public import Papers.arxiv_1104_2010.SpectralSymmetries
public import Papers.arxiv_1104_2010.Simplicity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Int.Basic

/-!
# Unified Theorem 2, Periodicity, and Fundamental Triangular Domain (Figure 2)

Assembles the complete Theorem 2 spectral symmetry package from Yutaka Shikano and Hosho Katsura,
*Notes on Inhomogeneous Quantum Walks* (`arXiv:1104.2010v2`), proves `1`-periodicity in `α` of the
inhomogeneous coin, full-space evolution, and `4Q × 4Q` confined matrices, and formalizes the
smallest fundamental triangular domain `fundamentalTriangle` of Figure 2.

## Main declarations

- **Periodicity & coprimality invariance**: `inhomLocalUnitary_add_one`, `inhomCoin_add_one`,
  `inhomWalkWC_add_one`, `inhomWalkWC_add_int`, `cwMatrix_add_one`, `cwMatrixPQ_add_four_mul`,
  `coprime_sub_from_four_mul`, `coprime_add_two_mul`, `coprime_add_four_mul`.
- **Unified Theorem 2**: `theorem2_confined_spectral_symmetries`,
  `theorem2_confinedWC_spectral_symmetries`, `theorem2_full_spectral_symmetries`.
- **Fundamental triangular domain (Figure 2)**: `fundamentalTriangle`,
  `fundamentalTriangleInterior`, `IsWalkSymmetry`, `isWalkSymmetry_preserves_full_spectrum`,
  `exists_walkSymmetry_mem_fundamentalTriangle`, `walkSymmetry_eq_on_fundamentalTriangleInterior`,
  `exists_cwMatrixPQ_eigenvalue_in_fundamentalTriangle`.

## Source correspondence

- Lines 113–125 (Theorem 2): spectral properties `(P1)`–`(P6)` for `WC` and `CW`.
- Lines 184–197 (Figure 2): Hofstadter-butterfly-like eigenvalue argument
  diagram and identification of the triangular region `0 ≤ α ≤ 1/2`, `0 ≤ φ ≤ π α` as its
  smallest fundamental domain.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ComplexConjugate Matrix
open Matrix

/-! ### Alpha-Periodicity and Coprimality Invariance -/

section Periodicity

private lemma inhomLocalUnitary_add_int (α θ : ℝ) (k n : ℤ) :
    inhomLocalUnitary (α + k) θ n = inhomLocalUnitary α θ n := by
  have hang :
      inhomAngle (α + k) θ n = inhomAngle α θ n + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [inhomAngle_def, inhomAngle_def]; push_cast; ring
  apply Subtype.ext; ext ξ ζ
  cases ξ <;> cases ζ <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Local `2 × 2` coin matrix `Ĉ_n(α, θ)` is `1`-periodic in `α`. -/
theorem inhomLocalUnitary_add_one (α θ : ℝ) (n : ℤ) :
    inhomLocalUnitary (α + 1) θ n = inhomLocalUnitary α θ n := by
  simpa using inhomLocalUnitary_add_int α θ 1 n

/-- Inhomogeneous coin operator `C(α, θ)` is `1`-periodic in `α`. -/
theorem inhomCoin_add_one (α θ : ℝ) : inhomCoin (α + 1) θ = inhomCoin α θ := by
  rw [inhomCoin_def, inhomCoin_def]; congr 1; funext n; exact inhomLocalUnitary_add_one α θ n

/-- Full-space evolution operator `inhomWalkWC α θ` is invariant under integer shifts in `α`. -/
theorem inhomWalkWC_add_int (α θ : ℝ) (k : ℤ) : inhomWalkWC (α + k) θ = inhomWalkWC α θ := by
  rw [inhomWalkWC_def, inhomWalkWC_def]; congr 1; funext n
  exact inhomLocalUnitary_add_int α θ k n

/-- Full-space evolution operator `inhomWalkWC α θ` is `1`-periodic in `α`. -/
theorem inhomWalkWC_add_one (α θ : ℝ) : inhomWalkWC (α + 1) θ = inhomWalkWC α θ := by
  simpa using inhomWalkWC_add_int α θ 1

private lemma cwMatrix_add_int (α : ℝ) (k : ℤ) (Q : ℕ) : cwMatrix (α + k) Q = cwMatrix α Q := by
  ext i j; rw [cwMatrix_apply, cwMatrix_apply]
  cases j.1.2 <;> dsimp only <;> split_ifs <;> simp [inhomLocalUnitary_add_int α 0 k i.1.1]

/-- Finite `4Q × 4Q` confined matrix `cwMatrix α Q` is `1`-periodic in `α`. -/
theorem cwMatrix_add_one (α : ℝ) (Q : ℕ) : cwMatrix (α + 1) Q = cwMatrix α Q := by
  simpa using cwMatrix_add_int α 1 Q

/-- Confined rational matrix `cwMatrixPQ P Q` is invariant under `P ↦ P + k * (4 * Q)`. -/
theorem cwMatrixPQ_add_four_mul (P : ℤ) (Q : ℕ) (k : ℤ) :
    cwMatrixPQ (P + k * (4 * (Q : ℤ))) Q = cwMatrixPQ P Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · ext ⟨⟨n, ξ⟩, ⟨⟨h1, h2⟩, hL, hR⟩⟩
    have hn : n = 0 := by omega
    cases ξ
    · exact absurd (hL hn) (by simp)
    · exact absurd (hR hn) (by simp)
  · have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hrat :
        ((P + k * (4 * (Q : ℤ)) : ℤ) : ℝ) / (4 * (Q : ℝ)) = (P : ℝ) / (4 * (Q : ℝ)) + k := by
      push_cast; field_simp [hQ0]
    rw [cwMatrixPQ_def, cwMatrixPQ_def, hrat]; exact cwMatrix_add_int _ k Q

private lemma coprime_natAbs_add_mul (P : ℤ) (Q : ℕ) (c : ℤ) :
    Nat.Coprime (P + c * (Q : ℤ)).natAbs Q ↔ Nat.Coprime P.natAbs Q := by
  have h : IsCoprime (P + c * (Q : ℤ)) (Q : ℤ) ↔ IsCoprime P (Q : ℤ) :=
    ⟨fun ⟨u, v, huv⟩ ↦ ⟨u, v + u * c, by linear_combination huv⟩,
      fun ⟨u, v, huv⟩ ↦ ⟨u, v - u * c, by linear_combination huv⟩⟩
  simp only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] at h; exact h

/-- Reflection `P ↦ 4 * Q - P` from `(P1)` preserves coprimality with `Q`. -/
theorem coprime_sub_from_four_mul (P : ℤ) (Q : ℕ) :
    Nat.Coprime (4 * (Q : ℤ) - P).natAbs Q ↔ Nat.Coprime P.natAbs Q := by
  rw [show 4 * (Q : ℤ) - P = -P + 4 * (Q : ℤ) by ring, coprime_natAbs_add_mul (-P) Q 4,
    Int.natAbs_neg]

/-- Shift `P ↦ P + 2 * Q` from `(P6)` preserves coprimality with `Q`. -/
theorem coprime_add_two_mul (P : ℤ) (Q : ℕ) :
    Nat.Coprime (P + 2 * (Q : ℤ)).natAbs Q ↔ Nat.Coprime P.natAbs Q :=
  coprime_natAbs_add_mul P Q 2

/-- Periodicity shift `P ↦ P + k * (4 * Q)` preserves coprimality with `Q`. -/
theorem coprime_add_four_mul (P : ℤ) (Q : ℕ) (k : ℤ) :
    Nat.Coprime (P + k * (4 * (Q : ℤ))).natAbs Q ↔ Nat.Coprime P.natAbs Q := by
  rw [show P + k * (4 * (Q : ℤ)) = P + (4 * k) * (Q : ℤ) by ring]
  exact coprime_natAbs_add_mul P Q (4 * k)

end Periodicity

/-! ### Unified Theorem 2 Statements -/

section Theorem2Unified

/-- **Theorem 2 (unified on `cwMatrixPQ P Q`)**: combines all six spectral properties
`(P1)`–`(P6)` for the `4Q × 4Q` confined `CW` matrix when `P` is odd, `0 < Q`, and
`Nat.Coprime P.natAbs Q`. -/
theorem theorem2_confined_spectral_symmetries {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) :
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ (4 * (Q : ℤ) - P) Q)) μ) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) (star μ)) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) (-μ)) ∧
    ((∀ μ : ℂ,
        Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ) ≤ 1) ∧
      Polynomial.Separable (cwMatrixPQ P Q).charpoly) ∧
    (∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ (P + 2 * (Q : ℤ)) Q))
          (Complex.I * μ)) :=
  ⟨(theorem2_P1_cwMatrix P Q).2, theorem2_P2_cwMatrix P Q, theorem2_P3_cwMatrix P Q,
   ⟨theorem2_P4_cwMatrix_finrank_le hP hQ hcop, theorem2_P4_cwMatrix_separable hP hQ hcop⟩,
   theorem2_P5_cwMatrix hP hQ, theorem2_P6_cwMatrix_iff P Q⟩

private lemma hasEigenvalue_toLin'_confinedWCMatrixPQ_iff (P : ℤ) (Q : ℕ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ := by
  rw [hasEigenvalue_toLin'_iff_toEuclideanLin,
    ← hasEigenvalue_cwMatrixPQ_iff_confinedWCMatrixPQ,
    ← hasEigenvalue_toLin'_iff_toEuclideanLin]

/-- **Theorem 2 (unified on `confinedWCMatrixPQ P Q`)**: combines all six spectral properties
`(P1)`–`(P6)` for the `4Q × 4Q` confined `WC` matrix when `P` is odd, `0 < Q`, and
`Nat.Coprime P.natAbs Q`. -/
theorem theorem2_confinedWC_spectral_symmetries {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) :
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ (4 * (Q : ℤ) - P) Q)) μ) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) (star μ)) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) (-μ)) ∧
    ((∀ μ : ℂ,
        Module.finrank ℂ
          (Module.End.eigenspace (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) ≤ 1) ∧
      Polynomial.Separable (confinedWCMatrixPQ P Q).charpoly) ∧
    (∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) ∧
    (∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ ↔
        Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ (P + 2 * (Q : ℤ)) Q))
          (Complex.I * μ)) := by
  refine ⟨fun μ ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_,
    ⟨theorem2_P4_confinedWC_finrank_le hP hQ hcop, theorem2_P4_confinedWC_separable hP hQ hcop⟩,
    theorem2_P5_confinedWC hP hQ, fun μ ↦ ?_⟩ <;>
  simp only [hasEigenvalue_toLin'_confinedWCMatrixPQ_iff]
  · exact (theorem2_P1_cwMatrix P Q).2 μ
  · exact theorem2_P2_cwMatrix P Q μ
  · exact theorem2_P3_cwMatrix P Q μ
  · exact theorem2_P6_cwMatrix_iff P Q μ

/-- **Theorem 2 (unified on full `WalkHilbert`)**: combines `(P1)`, `(P2)`, `(P3)`, wall-free
simplicity `(P4)`, `(P5)` at special rationals `P / (4Q)`, and `(P6)` for `inhomWalkWC α 0`. -/
theorem theorem2_full_spectral_symmetries :
    (∀ (α : ℝ) (μ : ℂ),
      (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
        (toEnd (inhomWalkWC (1 - α) 0)).HasEigenvalue μ) ∧
    (∀ (α : ℝ) (μ : ℂ),
      (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
        (toEnd (inhomWalkWC α 0)).HasEigenvalue (star μ)) ∧
    (∀ (α : ℝ) (μ : ℂ),
      (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
        (toEnd (inhomWalkWC α 0)).HasEigenvalue (-μ)) ∧
    (∀ α : ℝ, (∀ n : ℤ, ¬ IsReflectionWall α 0 n) → ∀ μ : ℂ,
      Module.rank ℂ ((toEnd (inhomWalkWC α 0)).eigenspace μ) ≤ 1 ∧
        Module.finrank ℂ ((toEnd (inhomWalkWC α 0)).eigenspace μ) ≤ 1) ∧
    (∀ {P : ℤ} {Q : ℕ}, Odd P → 0 < Q →
      ∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ),
        (toEnd (inhomWalkWC ((P : ℝ) / (4 * (Q : ℝ))) 0)).HasEigenvalue μ) ∧
    (∀ (α : ℝ) (μ : ℂ),
      (toEnd (inhomWalkWC α 0)).HasEigenvalue μ ↔
        (toEnd (inhomWalkWC (α + 1 / 2) 0)).HasEigenvalue (Complex.I * μ)) :=
  ⟨theorem2_P1_full, theorem2_P2_full, theorem2_P3_full,
   fun _ hnowall μ ↦
     ⟨hasEigenvalue_inhomWalkWC_rank_le_one hnowall μ,
      hasEigenvalue_inhomWalkWC_finrank_le_one hnowall μ⟩,
   fun hP hQ ↦ theorem2_P5_full hP hQ, theorem2_P6_full⟩

end Theorem2Unified

/-! ### Figure 2: Fundamental Triangular Domain -/

section FundamentalTriangle

/-- Closed triangular fundamental domain `0 ≤ α ≤ 1/2`, `0 ≤ φ ≤ π α` shown in Figure 2. -/
def fundamentalTriangle : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi * p.1 }

/-- Unfolding identity for `fundamentalTriangle`. -/
lemma fundamentalTriangle_def :
    fundamentalTriangle = { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi * p.1 } :=
  by rfl

/-- Membership characterization for `fundamentalTriangle`. -/
@[simp]
lemma mem_fundamentalTriangle (p : ℝ × ℝ) :
    p ∈ fundamentalTriangle ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi * p.1 := by rfl

/-- Open interior `0 < α < 1/2`, `0 < φ < π α` of `fundamentalTriangle`. -/
def fundamentalTriangleInterior : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < Real.pi * p.1 }

/-- Unfolding identity for `fundamentalTriangleInterior`. -/
lemma fundamentalTriangleInterior_def :
    fundamentalTriangleInterior =
      { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < Real.pi * p.1 } := by rfl

/-- Membership characterization for `fundamentalTriangleInterior`. -/
@[simp]
lemma mem_fundamentalTriangleInterior (p : ℝ × ℝ) :
    p ∈ fundamentalTriangleInterior ↔
      0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < Real.pi * p.1 := by rfl

/-- `fundamentalTriangleInterior` is contained in `fundamentalTriangle`. -/
lemma fundamentalTriangleInterior_subset : fundamentalTriangleInterior ⊆ fundamentalTriangle :=
  fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

/-- Symmetry group acting on `(α, φ) ∈ ℝ × ℝ` generated by `α`-periodicity, `2π`-phase
periodicity, and Theorem 2 symmetries `(P1)`, `(P2)`, `(P3)`, `(P6)`. -/
inductive IsWalkSymmetry : (ℝ × ℝ → ℝ × ℝ) → Prop
  | id : IsWalkSymmetry id
  | comp {f g : ℝ × ℝ → ℝ × ℝ} :
      IsWalkSymmetry f → IsWalkSymmetry g → IsWalkSymmetry (f ∘ g)
  | shiftAlpha : IsWalkSymmetry (fun p ↦ (p.1 + 1, p.2))
  | shiftAlphaNeg : IsWalkSymmetry (fun p ↦ (p.1 - 1, p.2))
  | shiftPhase : IsWalkSymmetry (fun p ↦ (p.1, p.2 + 2 * Real.pi))
  | shiftPhaseNeg : IsWalkSymmetry (fun p ↦ (p.1, p.2 - 2 * Real.pi))
  | symP1 : IsWalkSymmetry (fun p ↦ (1 - p.1, p.2))
  | symP2 : IsWalkSymmetry (fun p ↦ (p.1, -p.2))
  | symP3 : IsWalkSymmetry (fun p ↦ (p.1, p.2 + Real.pi))
  | symP6 : IsWalkSymmetry (fun p ↦ (p.1 + 1 / 2, p.2 + Real.pi / 2))

private lemma exp_I_add_two_pi (φ : ℝ) :
    Complex.exp (Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * φ) := by
  push_cast; rw [mul_add, Complex.exp_add,
    show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_I_sub_two_pi (φ : ℝ) :
    Complex.exp (Complex.I * ((φ - 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * φ) := by
  simpa [sub_add_cancel] using (exp_I_add_two_pi (φ - 2 * Real.pi)).symm

private lemma exp_I_neg (φ : ℝ) :
    Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) = star (Complex.exp (Complex.I * φ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

private lemma exp_I_add_pi (φ : ℝ) :
    Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * φ) := by
  push_cast; rw [mul_add, Complex.exp_add,
    show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I, mul_neg_one]

private lemma exp_I_add_pi_div_two (φ : ℝ) :
    Complex.exp (Complex.I * ((φ + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * Complex.exp (Complex.I * φ) := by
  push_cast; rw [mul_add, Complex.exp_add,
    show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi / 2) * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I, mul_comm]

/-- Every walk symmetry preserves the point spectrum of `inhomWalkWC α 0` along the unit circle
`λ = exp(i φ)`. -/
theorem isWalkSymmetry_preserves_full_spectrum {f : ℝ × ℝ → ℝ × ℝ} (hf : IsWalkSymmetry f) :
    ∀ p : ℝ × ℝ,
      (toEnd (inhomWalkWC p.1 0)).HasEigenvalue (Complex.exp (Complex.I * p.2)) ↔
        (toEnd (inhomWalkWC (f p).1 0)).HasEigenvalue (Complex.exp (Complex.I * (f p).2)) := by
  induction hf with
  | id => intro _; exact Iff.rfl
  | comp _ _ ihf ihg => intro p; exact (ihg p).trans (ihf _)
  | shiftAlpha => intro p; dsimp only; rw [inhomWalkWC_add_one p.1 0]
  | shiftAlphaNeg =>
    intro p; dsimp only
    rw [show p.1 - 1 = p.1 + ((-1 : ℤ) : ℝ) by push_cast; ring, inhomWalkWC_add_int p.1 0 (-1)]
  | shiftPhase => intro p; dsimp only; rw [exp_I_add_two_pi]
  | shiftPhaseNeg => intro p; dsimp only; rw [exp_I_sub_two_pi]
  | symP1 => intro p; exact theorem2_P1_full p.1 _
  | symP2 => intro p; dsimp only; rw [exp_I_neg]; exact theorem2_P2_full p.1 _
  | symP3 => intro p; dsimp only; rw [exp_I_add_pi]; exact theorem2_P3_full p.1 _
  | symP6 => intro p; dsimp only; rw [exp_I_add_pi_div_two]; exact theorem2_P6_full p.1 _

private lemma isWalkSymmetry_add_int_alpha (m : ℤ) :
    IsWalkSymmetry (fun p : ℝ × ℝ ↦ (p.1 + m, p.2)) := by
  induction m using Int.induction_on with
  | zero =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1 + ((0 : ℤ) : ℝ), p.2)) = id by
      funext p; exact Prod.ext (by simp) rfl]
    exact IsWalkSymmetry.id
  | succ k ih =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1 + ((k + 1 : ℤ) : ℝ), p.2)) =
        (fun p : ℝ × ℝ ↦ (p.1 + 1, p.2)) ∘ (fun p : ℝ × ℝ ↦ (p.1 + (k : ℝ), p.2)) by
      funext p; exact Prod.ext (by dsimp; push_cast; ring) rfl]
    exact IsWalkSymmetry.comp IsWalkSymmetry.shiftAlpha ih
  | pred k ih =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1 + ((-(k : ℤ) - 1 : ℤ) : ℝ), p.2)) =
        (fun p : ℝ × ℝ ↦ (p.1 - 1, p.2)) ∘
          (fun p : ℝ × ℝ ↦ (p.1 + ((-(k : ℤ) : ℤ) : ℝ), p.2)) by
      funext p; exact Prod.ext (by dsimp; push_cast; ring) rfl]
    exact IsWalkSymmetry.comp IsWalkSymmetry.shiftAlphaNeg ih

private lemma isWalkSymmetry_sub_pi :
    IsWalkSymmetry (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi)) := by
  rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi)) =
      (fun p : ℝ × ℝ ↦ (p.1, p.2 - 2 * Real.pi)) ∘ (fun p : ℝ × ℝ ↦ (p.1, p.2 + Real.pi)) by
    funext p; exact Prod.ext rfl (by dsimp; ring)]
  exact IsWalkSymmetry.comp IsWalkSymmetry.shiftPhaseNeg IsWalkSymmetry.symP3

private lemma isWalkSymmetry_add_int_mul_pi (k : ℤ) :
    IsWalkSymmetry (fun p : ℝ × ℝ ↦ (p.1, p.2 + k * Real.pi)) := by
  induction k using Int.induction_on with
  | zero =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2 + ((0 : ℤ) : ℝ) * Real.pi)) = id by
      funext p; exact Prod.ext rfl (by simp)]
    exact IsWalkSymmetry.id
  | succ n ih =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2 + ((n + 1 : ℤ) : ℝ) * Real.pi)) =
        (fun p : ℝ × ℝ ↦ (p.1, p.2 + Real.pi)) ∘
          (fun p : ℝ × ℝ ↦ (p.1, p.2 + (n : ℝ) * Real.pi)) by
      funext p; exact Prod.ext rfl (by dsimp; push_cast; ring)]
    exact IsWalkSymmetry.comp IsWalkSymmetry.symP3 ih
  | pred n ih =>
    rw [show (fun p : ℝ × ℝ ↦ (p.1, p.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi)) =
        (fun p : ℝ × ℝ ↦ (p.1, p.2 - Real.pi)) ∘
          (fun p : ℝ × ℝ ↦ (p.1, p.2 + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi)) by
      funext p; exact Prod.ext rfl (by dsimp; push_cast; ring)]
    exact IsWalkSymmetry.comp isWalkSymmetry_sub_pi ih

private lemma isWalkSymmetry_half_rot :
    IsWalkSymmetry (fun p : ℝ × ℝ ↦ (1 / 2 - p.1, Real.pi / 2 - p.2)) := by
  rw [show (fun p : ℝ × ℝ ↦ (1 / 2 - p.1, Real.pi / 2 - p.2)) =
      (fun p : ℝ × ℝ ↦ (p.1 - 1, p.2)) ∘
        ((fun p : ℝ × ℝ ↦ (p.1 + 1 / 2, p.2 + Real.pi / 2)) ∘
          ((fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘ (fun p : ℝ × ℝ ↦ (1 - p.1, p.2)))) by
    funext p; exact Prod.ext (by dsimp; ring) (by dsimp; ring)]
  exact IsWalkSymmetry.comp IsWalkSymmetry.shiftAlphaNeg
    (IsWalkSymmetry.comp IsWalkSymmetry.symP6
      (IsWalkSymmetry.comp IsWalkSymmetry.symP2 IsWalkSymmetry.symP1))

/-- Every point `(α, φ) ∈ ℝ × ℝ` maps into `fundamentalTriangle` under some `IsWalkSymmetry`. -/
theorem exists_walkSymmetry_mem_fundamentalTriangle (p : ℝ × ℝ) :
    ∃ f, IsWalkSymmetry f ∧ f p ∈ fundamentalTriangle := by
  let n : ℤ := ⌊p.1⌋
  let f1 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + (-n : ℤ), q.2)
  have hα1_lo : 0 ≤ (f1 p).1 := by
    have := Int.floor_le p.1; dsimp [f1]; push_cast; linarith
  have hα1_hi : (f1 p).1 < 1 := by
    have := Int.lt_floor_add_one p.1; dsimp [f1]; push_cast; linarith
  obtain ⟨f2, hf2, hα2_lo, hα2_hi⟩ :
      ∃ f2 : ℝ × ℝ → ℝ × ℝ, IsWalkSymmetry f2 ∧ 0 ≤ (f2 (f1 p)).1 ∧ (f2 (f1 p)).1 ≤ 1 / 2 := by
    by_cases h : (f1 p).1 ≤ 1 / 2
    · exact ⟨id, IsWalkSymmetry.id, hα1_lo, h⟩
    · exact ⟨fun q ↦ (1 - q.1, q.2), IsWalkSymmetry.symP1, by dsimp; linarith, by dsimp; linarith⟩
  let p2 := f2 (f1 p)
  have hp2_sym : IsWalkSymmetry (f2 ∘ f1) :=
    IsWalkSymmetry.comp hf2 (isWalkSymmetry_add_int_alpha (-n))
  let m : ℤ := ⌊p2.2 / Real.pi⌋
  let g1 : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 + (-m : ℤ) * Real.pi)
  have hφ1_lo : 0 ≤ (g1 p2).2 := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (p2.2 / Real.pi))
    dsimp [g1]; push_cast; linarith
  have hφ1_hi : (g1 p2).2 < Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (p2.2 / Real.pi))
    dsimp [g1]; push_cast; linarith
  obtain ⟨g2, hg2, hg2_fst, hφ2_lo, hφ2_hi⟩ :
      ∃ g2 : ℝ × ℝ → ℝ × ℝ, IsWalkSymmetry g2 ∧ (g2 (g1 p2)).1 = (g1 p2).1 ∧
        0 ≤ (g2 (g1 p2)).2 ∧ (g2 (g1 p2)).2 ≤ Real.pi / 2 := by
    by_cases h : (g1 p2).2 ≤ Real.pi / 2
    · exact ⟨id, IsWalkSymmetry.id, rfl, hφ1_lo, h⟩
    · exact ⟨(fun q ↦ (q.1, -q.2)) ∘ (fun q ↦ (q.1, q.2 - Real.pi)),
        IsWalkSymmetry.comp IsWalkSymmetry.symP2 isWalkSymmetry_sub_pi, rfl,
        by dsimp; linarith, by dsimp; linarith⟩
  let p3 := g2 (g1 p2)
  have hp3_sym : IsWalkSymmetry (g2 ∘ g1 ∘ f2 ∘ f1) :=
    IsWalkSymmetry.comp hg2 (IsWalkSymmetry.comp (isWalkSymmetry_add_int_mul_pi (-m)) hp2_sym)
  have hα3_lo : 0 ≤ p3.1 := hg2_fst ▸ hα2_lo
  have hα3_hi : p3.1 ≤ 1 / 2 := hg2_fst ▸ hα2_hi
  by_cases htri : p3.2 ≤ Real.pi * p3.1
  · exact ⟨g2 ∘ g1 ∘ f2 ∘ f1, hp3_sym,
      (mem_fundamentalTriangle _).mpr ⟨hα3_lo, hα3_hi, hφ2_lo, htri⟩⟩
  · push Not at htri
    let r : ℝ × ℝ → ℝ × ℝ := fun q ↦ (1 / 2 - q.1, Real.pi / 2 - q.2)
    refine ⟨r ∘ (g2 ∘ g1 ∘ f2 ∘ f1), IsWalkSymmetry.comp isWalkSymmetry_half_rot hp3_sym, ?_⟩
    change r p3 ∈ fundamentalTriangle
    rw [mem_fundamentalTriangle]
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith,
      by dsimp [r]; linarith, by dsimp [r]; linarith⟩

private def IsAffineWalkSymm (f : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ (s₁ s₂ m k : ℤ), (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ Even (m - k) ∧
    ∀ p : ℝ × ℝ, f p =
      ((s₁ : ℝ) * p.1 + (m : ℝ) / 2, (s₂ : ℝ) * p.2 + (k : ℝ) * (Real.pi / 2))

private lemma isWalkSymmetry_isAffineWalkSymm {f : ℝ × ℝ → ℝ × ℝ} (hf : IsWalkSymmetry f) :
    IsAffineWalkSymm f := by
  induction hf with
  | id => exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, ⟨0, by ring⟩, fun p ↦ by ext <;> simp⟩
  | comp _ _ ihf ihg =>
    rcases ihf with ⟨s₁, s₂, m, k, hs1, hs2, ⟨a, ha⟩, hf_eq⟩
    rcases ihg with ⟨t₁, t₂, m', k', ht1, ht2, ⟨b, hb⟩, hg_eq⟩
    refine ⟨s₁ * t₁, s₂ * t₂, s₁ * m' + m, s₂ * k' + k, ?_, ?_, ?_, fun p ↦ ?_⟩
    · rcases hs1 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> simp
    · rcases hs2 with rfl | rfl <;> rcases ht2 with rfl | rfl <;> simp
    · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
      · exact ⟨a + b, by linear_combination ha + hb⟩
      · exact ⟨a + b + k', by linear_combination ha + hb⟩
      · exact ⟨a + b - m', by linear_combination ha + hb⟩
      · exact ⟨a + b - m' + k', by linear_combination ha + hb⟩
    · simp only [Function.comp_apply, hg_eq, hf_eq]; ext <;> push_cast <;> ring
  | shiftAlpha =>
    exact ⟨1, 1, 2, 0, Or.inl rfl, Or.inl rfl, ⟨1, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | shiftAlphaNeg =>
    exact ⟨1, 1, -2, 0, Or.inl rfl, Or.inl rfl, ⟨-1, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | shiftPhase =>
    exact ⟨1, 1, 0, 4, Or.inl rfl, Or.inl rfl, ⟨-2, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | shiftPhaseNeg =>
    exact ⟨1, 1, 0, -4, Or.inl rfl, Or.inl rfl, ⟨2, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | symP1 =>
    exact ⟨-1, 1, 2, 0, Or.inr rfl, Or.inl rfl, ⟨1, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | symP2 =>
    exact ⟨1, -1, 0, 0, Or.inl rfl, Or.inr rfl, ⟨0, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | symP3 =>
    exact ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ⟨-1, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩
  | symP6 =>
    exact ⟨1, 1, 1, 1, Or.inl rfl, Or.inl rfl, ⟨0, by ring⟩,
      fun p ↦ by ext <;> dsimp <;> push_cast <;> ring⟩

private lemma int_lt_of_real {a b : ℤ} (h : (a : ℝ) < b) : a < b := by exact_mod_cast h

private lemma int_lt_of_mul_pi_lt {a b : ℤ} (h : (a : ℝ) * Real.pi < (b : ℝ) * Real.pi) :
    a < b := by
  exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp h

/-- Strict minimality on the interior: no nontrivial walk symmetry maps an interior point of
`fundamentalTriangle` into `fundamentalTriangle`. -/
theorem walkSymmetry_eq_on_fundamentalTriangleInterior {f : ℝ × ℝ → ℝ × ℝ}
    (hf : IsWalkSymmetry f) {p : ℝ × ℝ} (hp : p ∈ fundamentalTriangleInterior)
    (hfp : f p ∈ fundamentalTriangle) : f p = p := by
  rcases isWalkSymmetry_isAffineWalkSymm hf with ⟨s₁, s₂, m, k, hs1, hs2, hmk, hfeq⟩
  rcases hp with ⟨hp1_pos, hp1_half, hp2_pos, hp2_pi⟩
  rcases hfp with ⟨hfp1_lo, hfp1_hi, hfp2_lo, hfp2_hi⟩
  have hf1 : (f p).1 = (s₁ : ℝ) * p.1 + (m : ℝ) / 2 := congrArg Prod.fst (hfeq p)
  have hf2 : (f p).2 = (s₂ : ℝ) * p.2 + (k : ℝ) * (Real.pi / 2) := congrArg Prod.snd (hfeq p)
  have hp2_lt : p.2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hfp2_le : (f p).2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  rcases Int.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨r, hr⟩ := hmk
    obtain ⟨l, rfl⟩ : Even k := ⟨j - r, by omega⟩
    have hfst : s₁ = 1 ∧ j = 0 := by
      rcases hs1 with rfl | rfl <;> push_cast at hf1
      · have := int_lt_of_real (a := -1) (b := j) (by push_cast; linarith)
        have := int_lt_of_real (a := j) (b := 1) (by push_cast; linarith)
        exact ⟨rfl, by omega⟩
      · have := int_lt_of_real (a := 0) (b := j) (by push_cast; linarith)
        have := int_lt_of_real (a := j) (b := 1) (by push_cast; linarith)
        omega
    rcases hfst with ⟨rfl, rfl⟩
    have hsnd : s₂ = 1 ∧ l = 0 := by
      rcases hs2 with rfl | rfl <;> push_cast at hf2
      · have := int_lt_of_mul_pi_lt (a := -1) (b := l) (by push_cast; linarith)
        have := int_lt_of_mul_pi_lt (a := l) (b := 1) (by push_cast; linarith)
        exact ⟨rfl, by omega⟩
      · have := int_lt_of_mul_pi_lt (a := 0) (b := l) (by push_cast; linarith)
        have := int_lt_of_mul_pi_lt (a := l) (b := 1) (by push_cast; linarith)
        omega
    rcases hsnd with ⟨rfl, rfl⟩
    ext <;> [rw [hf1]; rw [hf2]] <;> simp
  · obtain ⟨r, hr⟩ := hmk
    obtain ⟨l, rfl⟩ : Odd k := ⟨j - r, by omega⟩
    have hfst : s₁ = -1 ∧ j = 0 := by
      rcases hs1 with rfl | rfl <;> push_cast at hf1
      · have := int_lt_of_real (a := -1) (b := j) (by push_cast; linarith)
        have := int_lt_of_real (a := j) (b := 0) (by push_cast; linarith)
        omega
      · have := int_lt_of_real (a := -1) (b := j) (by push_cast; linarith)
        have := int_lt_of_real (a := j) (b := 1) (by push_cast; linarith)
        exact ⟨rfl, by omega⟩
    rcases hfst with ⟨rfl, rfl⟩
    rcases hs2 with rfl | rfl <;> push_cast at hf2
    · have := int_lt_of_mul_pi_lt (a := -1) (b := l) (by push_cast; linarith)
      have := int_lt_of_mul_pi_lt (a := l) (b := 0) (by push_cast; linarith)
      omega
    · have hl1 := int_lt_of_mul_pi_lt (a := -1) (b := l) (by push_cast; linarith)
      have hl2 := int_lt_of_mul_pi_lt (a := l) (b := 1) (by push_cast; linarith)
      obtain rfl : l = 0 := by omega
      have hf1' : (f p).1 = 1 / 2 - p.1 := by push_cast at hf1; linarith
      have hf2' : (f p).2 = Real.pi / 2 - p.2 := by linarith
      rw [hf1', hf2'] at hfp2_hi; linarith

private lemma isWalkSymmetry_rational_action {f : ℝ × ℝ → ℝ × ℝ} (hf : IsWalkSymmetry f) :
    ∀ (P : ℤ) (Q : ℕ), 0 < Q → ∀ (φ : ℝ),
      ∃ P' : ℤ,
        (Odd P' ↔ Odd P) ∧
        (Nat.Coprime P'.natAbs Q ↔ Nat.Coprime P.natAbs Q) ∧
        f ((P : ℝ) / (4 * (Q : ℝ)), φ) =
          ((P' : ℝ) / (4 * (Q : ℝ)), (f ((P : ℝ) / (4 * (Q : ℝ)), φ)).2) ∧
        (Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q))
            (Complex.exp (Complex.I * φ)) ↔
          Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P' Q))
            (Complex.exp (Complex.I * (f ((P : ℝ) / (4 * (Q : ℝ)), φ)).2))) := by
  induction hf with
  | id => intro P Q _ φ; exact ⟨P, Iff.rfl, Iff.rfl, rfl, Iff.rfl⟩
  | @comp f g _ _ ihf ihg =>
    intro P Q hQ φ
    obtain ⟨P₁, hP1_odd, hP1_cop, hg_eq, hg_eig⟩ := ihg P Q hQ φ
    obtain ⟨P₂, hP2_odd, hP2_cop, hf_eq, hf_eig⟩ :=
      ihf P₁ Q hQ (g ((P : ℝ) / (4 * (Q : ℝ)), φ)).2
    refine ⟨P₂, hP2_odd.trans hP1_odd, hP2_cop.trans hP1_cop, ?_, ?_⟩
    · change f (g ((P : ℝ) / (4 * (Q : ℝ)), φ)) =
        ((P₂ : ℝ) / (4 * (Q : ℝ)), (f (g ((P : ℝ) / (4 * (Q : ℝ)), φ))).2)
      rw [hg_eq]; exact hf_eq
    · change Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q))
          (Complex.exp (Complex.I * φ)) ↔
        Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P₂ Q))
          (Complex.exp (Complex.I * (f (g ((P : ℝ) / (4 * (Q : ℝ)), φ))).2))
      refine hg_eig.trans ?_
      rw [congrArg (fun q ↦ (f q).2) hg_eq]; exact hf_eig
  | shiftAlpha =>
    intro P Q hQ φ
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    refine ⟨P + 1 * (4 * (Q : ℤ)), ?_, coprime_add_four_mul P Q 1,
      Prod.ext (by dsimp; push_cast; field_simp [hQ0]) rfl,
      by dsimp only; rw [cwMatrixPQ_add_four_mul P Q 1]⟩
    have hev : Even (4 * (Q : ℤ)) := ⟨2 * (Q : ℤ), by ring⟩; simp [Int.odd_add, hev]
  | shiftAlphaNeg =>
    intro P Q hQ φ
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    refine ⟨P + (-1) * (4 * (Q : ℤ)), ?_, coprime_add_four_mul P Q (-1),
      Prod.ext (by dsimp; push_cast; field_simp [hQ0]; ring) rfl,
      by dsimp only; rw [cwMatrixPQ_add_four_mul P Q (-1)]⟩
    have hev : Even (4 * (Q : ℤ)) := ⟨2 * (Q : ℤ), by ring⟩
    rw [show P + (-1) * (4 * (Q : ℤ)) = P - 4 * (Q : ℤ) by ring, Int.odd_sub]; simp [hev]
  | shiftPhase =>
    intro P Q _ φ
    exact ⟨P, Iff.rfl, Iff.rfl, rfl, by dsimp only; rw [exp_I_add_two_pi]⟩
  | shiftPhaseNeg =>
    intro P Q _ φ
    exact ⟨P, Iff.rfl, Iff.rfl, rfl, by dsimp only; rw [exp_I_sub_two_pi]⟩
  | symP1 =>
    intro P Q hQ φ
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    refine ⟨4 * (Q : ℤ) - P, ?_, coprime_sub_from_four_mul P Q,
      Prod.ext (by dsimp; push_cast; field_simp [hQ0]) rfl, (theorem2_P1_cwMatrix P Q).2 _⟩
    have hev : Even (4 * (Q : ℤ)) := ⟨2 * (Q : ℤ), by ring⟩
    rw [show 4 * (Q : ℤ) - P = -P + 4 * (Q : ℤ) by ring, Int.odd_add]; simp [hev]
  | symP2 =>
    intro P Q _ φ
    exact ⟨P, Iff.rfl, Iff.rfl, rfl,
      by dsimp only; rw [exp_I_neg]; exact theorem2_P2_cwMatrix P Q _⟩
  | symP3 =>
    intro P Q _ φ
    exact ⟨P, Iff.rfl, Iff.rfl, rfl,
      by dsimp only; rw [exp_I_add_pi]; exact theorem2_P3_cwMatrix P Q _⟩
  | symP6 =>
    intro P Q hQ φ
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    refine ⟨P + 2 * (Q : ℤ), ?_, coprime_add_two_mul P Q,
      Prod.ext (by dsimp; push_cast; field_simp [hQ0]; ring) rfl,
      by dsimp only; rw [exp_I_add_pi_div_two]; exact theorem2_P6_cwMatrix_iff P Q _⟩
    have hev : Even (2 * (Q : ℤ)) := ⟨(Q : ℤ), by ring⟩; simp [Int.odd_add, hev]

/-- Every eigenvalue `μ` of `cwMatrixPQ P Q` (`Odd P`, `0 < Q`) maps via a walk symmetry into
`fundamentalTriangle` at a rational parameter `P' / (4Q)` preserving oddness of `P'` and
coprimality with `Q`. -/
theorem exists_cwMatrixPQ_eigenvalue_in_fundamentalTriangle
    {P : ℤ} {Q : ℕ} (hP : Odd P) (hQ : 0 < Q)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ) :
    ∃ (P' : ℤ) (φ' : ℝ) (f : ℝ × ℝ → ℝ × ℝ),
      Odd P' ∧
      (Nat.Coprime P'.natAbs Q ↔ Nat.Coprime P.natAbs Q) ∧
      IsWalkSymmetry f ∧
      f ((P : ℝ) / (4 * (Q : ℝ)), Complex.arg μ) = ((P' : ℝ) / (4 * (Q : ℝ)), φ') ∧
      ((P' : ℝ) / (4 * (Q : ℝ)), φ') ∈ fundamentalTriangle ∧
      Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P' Q))
        (Complex.exp (Complex.I * φ')) := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hstar : star μ * μ = 1 :=
    unitary_eigenvalue_mul_star_eq_one (cwMatrixPQ_mem_unitaryGroup hP hQ) hv.2
      (Module.End.mem_eigenspace_iff.mp hv.1)
  have hnorm_sq : ‖μ‖ ^ 2 = 1 := by
    have hcast : ((‖μ‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; exact hstar
    exact_mod_cast hcast
  have hnorm : ‖μ‖ = 1 := by nlinarith [norm_nonneg μ]
  have hexp_eq : Complex.exp (Complex.I * Complex.arg μ) = μ := by
    have h := Complex.norm_mul_exp_arg_mul_I μ
    rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h; exact h
  obtain ⟨f, hf, hmem⟩ :=
    exists_walkSymmetry_mem_fundamentalTriangle ((P : ℝ) / (4 * (Q : ℝ)), Complex.arg μ)
  obtain ⟨P', hP'odd, hP'cop, hfeq, heig⟩ :=
    isWalkSymmetry_rational_action hf P Q hQ (Complex.arg μ)
  refine ⟨P', (f ((P : ℝ) / (4 * (Q : ℝ)), Complex.arg μ)).2, f,
    hP'odd.mpr hP, hP'cop, hf, hfeq, by simpa [← hfeq] using hmem,
    heig.mp (by simpa [hexp_eq] using hμ)⟩

/-- Joint non-vacuity witness for the standing and local hypotheses of Theorem 2 and Figure 2
(`proceeding_qw8.tex:113-197`): there exist odd `P`, `0 < Q` with `Nat.Coprime P.natAbs Q`,
site-unitary inhomogeneous coins at `α = P / (4Q)`, and an interior point of
`fundamentalTriangleInterior`. -/
theorem theorem2_standing_nonvacuous :
    ∃ (P : ℤ) (Q : ℕ) (p : ℝ × ℝ),
      Odd P ∧ 0 < Q ∧ Nat.Coprime P.natAbs Q ∧
      IsSiteUnitaryCoin
        (fun m ↦ (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 m) : ℂ))
        (fun m ↦ -(Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 m) : ℂ))
        (fun m ↦ (Real.sin (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 m) : ℂ))
        (fun m ↦ (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 m) : ℂ)) ∧
      p ∈ fundamentalTriangleInterior := by
  refine ⟨3, 4, (1 / 4, Real.pi / 8), ⟨1, by ring⟩, by omega, by decide,
    isSiteUnitaryCoin_inhom _ 0, ?_⟩
  rw [mem_fundamentalTriangleInterior]
  refine ⟨by norm_num, by norm_num, by positivity, ?_⟩
  linarith [Real.pi_pos]

end FundamentalTriangle

end Papers.arxiv_1104_2010
