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
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Spectral Simplicity (Theorem 2, Property P4) and Scope Counterexamples

Formalizes property `(P4)` of Theorem 2 in Yutaka Shikano and Hosho Katsura, *Notes on
Inhomogeneous Quantum Walks* (`arXiv:1104.2010v2`): all eigenvalues of the `4Q × 4Q` confined
evolution matrices `cwMatrixPQ P Q` and `confinedWCMatrixPQ P Q` are simple (geometric and
algebraic multiplicity at most `1`, hence separable characteristic polynomial) whenever `P` is
odd, `0 < Q`, and `Nat.Coprime P.natAbs Q`. Also formalizes the Wronskian simplicity criterion on
the full Hilbert space `WalkHilbert` away from reflection walls, the concrete `P = 1, Q = 1` check
(`charpoly = X^4 - 1`), and explicit counterexamples showing why `(P4)` requires both the confined
reduction and coprimality of `P` and `Q`.

## Main declarations

- `Papers.arxiv_1104_2010.unitary_ker_sub_smul_sq_eq`,
  `Papers.arxiv_1104_2010.unitary_genEigenspace_eq_eigenspace`,
  `Papers.arxiv_1104_2010.unitary_charpoly_rootMultiplicity_eq_finrank_eigenspace`:
  semisimplicity of every eigenvalue of any finite unitary matrix over `ℂ`.
- `Papers.arxiv_1104_2010.cwMatrixPQ_eigenvector_eq_zero_of_negQ_zero`,
  `Papers.arxiv_1104_2010.theorem2_P4_cwMatrix_finrank_le`,
  `Papers.arxiv_1104_2010.theorem2_P4_confinedWC_finrank_le`,
  `Papers.arxiv_1104_2010.theorem2_P4_cwMatrix_rootMultiplicity`,
  `Papers.arxiv_1104_2010.theorem2_P4_cwMatrix_separable`:
  Theorem 2 `(P4)` for coprime odd `P` and `0 < Q`.
- `Papers.arxiv_1104_2010.cwMatrixPQ_one_one_charpoly`,
  `Papers.arxiv_1104_2010.cwMatrixPQ_one_one_hasEigenvalue`:
  explicit `P = 1, Q = 1` verification (`charpoly = X^4 - 1`).
- `Papers.arxiv_1104_2010.wronskianCW`, `Papers.arxiv_1104_2010.wronskianCW_const`,
  `Papers.arxiv_1104_2010.hasEigenvalue_inhomWalkWC_finrank_le_one`:
  Wronskian simplicity on full `WalkHilbert` when no site is a reflection wall.
- `Papers.arxiv_1104_2010.non_simple_full_walkHilbert_one_fourth`,
  `Papers.arxiv_1104_2010.non_simple_cwMatrixPQ_three_three`:
  explicit multiplicity `≥ 2` counterexamples on unrestricted `WalkHilbert` at `α = 1/4` and on
  non-coprime `cwMatrixPQ 3 3`.

## Source correspondence

- Lines 113–125 (Theorem 2, property `(P4)`): simplicity of all eigenvalues on the coprime
  `4Q × 4Q` confined subspace.
- Lines 192–197 (Figure 2): coprime `P` (odd) and `Q > 0` scope of the
  eigenvalue plot.

## Formalization Notes

See `README.md#formalization-notes` for statement discrepancies in Theorem 1; Theorem 2 `(P4)`
holds as stated on the coprime `4Q × 4Q` confined operators (`cwMatrixPQ` and
`confinedWCMatrixPQ`), while failing on full `WalkHilbert` at `α = 1/4` and on non-coprime
`(P, Q) = (3, 3)`.
-/

public section

namespace Papers.arxiv_1104_2010

open scoped Real ENNReal ComplexConjugate Matrix
open Matrix Filter Topology

/-! ### Semisimplicity and Unit-Circle Eigenvalues of Unitary Matrices -/

section UnitarySpectral

private lemma dotProduct_star_self_eq_zero_complex {ι : Type*} [Fintype ι] {v : ι → ℂ} :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hsum : ∑ j : ι, ‖v j‖ ^ 2 = 0 := by
      have hcast : ((∑ j : ι, ‖v j‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [dotProduct, Complex.star_def, Complex.conj_mul',
          Complex.normSq_eq_norm_sq] using h
      exact_mod_cast hcast
    have hsq : ‖v i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

private lemma dotProduct_star_mulVec_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (x y : ι → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
  calc
    star (M *ᵥ x) ⬝ᵥ (M *ᵥ y)
        = (star x ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ y) := by rw [Matrix.star_mulVec]
    _ = star x ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ y)) := (Matrix.dotProduct_mulVec (star x) Mᴴ (M *ᵥ y)).symm
    _ = star x ⬝ᵥ ((star M * M) *ᵥ y) := by rw [Matrix.mulVec_mulVec]; rfl
    _ = star x ⬝ᵥ y := by rw [Matrix.mem_unitaryGroup_iff'.mp hM, Matrix.one_mulVec]

/-- Every eigenvalue `μ` of a complex unitary matrix satisfies `star μ * μ = 1`. -/
theorem unitary_eigenvalue_mul_star_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) {μ : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (heig : M.toLin' v = μ • v) :
    star μ * μ = 1 := by
  have hmul : M *ᵥ v = μ • v := by simpa [Matrix.toLin'_apply] using heig
  have hnorm : star v ⬝ᵥ v = (star μ * μ) * (star v ⬝ᵥ v) := by
    calc
      star v ⬝ᵥ v = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := (dotProduct_star_mulVec_mulVec hM v v).symm
      _ = star (μ • v) ⬝ᵥ (μ • v) := by rw [hmul]
      _ = (star μ • star v) ⬝ᵥ (μ • v) := by rw [star_smul]
      _ = (star μ * μ) * (star v ⬝ᵥ v) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
  have hvv : star v ⬝ᵥ v ≠ 0 := mt dotProduct_star_self_eq_zero_complex.mp hv
  exact mul_right_cancel₀ hvv (by linear_combination -hnorm)

/-- Every eigenvalue of a complex unitary matrix is nonzero. -/
theorem unitary_eigenvalue_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) {μ : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (heig : M.toLin' v = μ • v) :
    μ ≠ 0 := by
  have hunit := unitary_eigenvalue_mul_star_eq_one hM hv heig
  intro h0
  rw [h0, mul_zero] at hunit
  exact zero_ne_one hunit

/-- For any unitary matrix `M` over `ℂ`, `ker ((M - μ I)^2) = ker (M - μ I)`. -/
theorem unitary_ker_sub_smul_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (μ : ℂ) :
    LinearMap.ker ((M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ))) ^ 2) =
      LinearMap.ker (M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ))) := by
  let f : Module.End ℂ (ι → ℂ) := M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ))
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (f * f) v = 0 at hv
    rw [mul_apply_eq_comp] at hv
    let w : ι → ℂ := f v
    change f w = 0 at hv
    by_contra hw0
    have heig_w : M.toLin' w = μ • w := sub_eq_zero.mp hv
    have hstar : star μ * μ = 1 := unitary_eigenvalue_mul_star_eq_one hM hw0 heig_w
    have hμstar : star μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hstar
      exact zero_ne_one hstar
    have hMw : M *ᵥ w = μ • w := by simpa [Matrix.toLin'_apply] using heig_w
    have hMv : M *ᵥ v = w + μ • v := by
      have hfw : M.toLin' v - μ • v = w := rfl
      simpa [Matrix.toLin'_apply] using eq_add_of_sub_eq hfw
    have hinner :
        star w ⬝ᵥ v = star μ * (star w ⬝ᵥ w) + (star μ * μ) * (star w ⬝ᵥ v) := by
      calc
        star w ⬝ᵥ v = star (M *ᵥ w) ⬝ᵥ (M *ᵥ v) := (dotProduct_star_mulVec_mulVec hM w v).symm
        _ = star (μ • w) ⬝ᵥ (w + μ • v) := by rw [hMw, hMv]
        _ = (star μ • star w) ⬝ᵥ (w + μ • v) := by rw [star_smul]
        _ = (star μ • star w) ⬝ᵥ w + (star μ • star w) ⬝ᵥ (μ • v) := dotProduct_add _ _ _
        _ = star μ * (star w ⬝ᵥ w) + (star μ * μ) * (star w ⬝ᵥ v) := by
            rw [smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              smul_eq_mul]
            ring
    rw [hstar, one_mul] at hinner
    have hww : star μ * (star w ⬝ᵥ w) = 0 := by linear_combination -hinner
    have hdot0 : star w ⬝ᵥ w = 0 := (mul_eq_zero.mp hww).resolve_left hμstar
    exact hw0 (dotProduct_star_self_eq_zero_complex.mp hdot0)
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    change (f * f) v = 0
    rw [mul_apply_eq_comp, hv, map_zero]

private lemma unitary_ker_sub_smul_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (μ : ℂ) :
    ∀ k : ℕ, LinearMap.ker ((M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ))) ^ k) ≤
      LinearMap.ker (M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ)))
  | 0 => by
    intro v hv
    rw [LinearMap.mem_ker, pow_zero, one_apply_eq_self] at hv
    subst hv
    exact Submodule.zero_mem _
  | 1 => by
    rw [pow_one]
  | k + 2 => by
    intro v hv
    let f : Module.End ℂ (ι → ℂ) := M.toLin' - μ • (1 : Module.End ℂ (ι → ℂ))
    change (f ^ (k + 2)) v = 0 at hv
    rw [show k + 2 = 2 + k from Nat.add_comm k 2, pow_add, mul_apply_eq_comp] at hv
    have h2 : (f ^ k) v ∈ LinearMap.ker (f ^ 2) := hv
    rw [unitary_ker_sub_smul_sq_eq hM μ, LinearMap.mem_ker] at h2
    have hk1 : (f ^ (k + 1)) v = 0 := by
      rw [pow_succ', mul_apply_eq_comp]
      exact h2
    exact unitary_ker_sub_smul_pow_le hM μ (k + 1) hk1

/-- For any unitary matrix `M` over `ℂ` and `1 ≤ k`, `genEigenspace` equals `eigenspace`. -/
theorem unitary_genEigenspace_eq_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (μ : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Module.End.genEigenspace (Matrix.toLin' M) μ k =
      Module.End.eigenspace (Matrix.toLin' M) μ := by
  apply le_antisymm
  · rw [Module.End.genEigenspace_nat, Module.End.eigenspace_def]
    exact unitary_ker_sub_smul_pow_le hM μ k
  · have hle : (1 : ℕ∞) ≤ k := by exact_mod_cast hk
    rw [Module.End.eigenspace_def, ← Module.End.genEigenspace_one]
    exact (Module.End.genEigenspace (Matrix.toLin' M) μ).mono hle

/-- For any unitary matrix `M` over `ℂ`, `maxGenEigenspace` equals `eigenspace`. -/
theorem unitary_maxGenEigenspace_eq_eigenspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (μ : ℂ) :
    Module.End.maxGenEigenspace (Matrix.toLin' M) μ =
      Module.End.eigenspace (Matrix.toLin' M) μ := by
  apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
  intro v hv
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace (Matrix.toLin' M) μ v).mp hv
  rw [Module.End.eigenspace_def]
  exact unitary_ker_sub_smul_pow_le hM μ k hk

/-- For any unitary matrix `M` over `ℂ`, algebraic multiplicity equals geometric multiplicity. -/
theorem unitary_charpoly_rootMultiplicity_eq_finrank_eigenspace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ) (μ : ℂ) :
    M.charpoly.rootMultiplicity μ =
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' M) μ) := by
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    unitary_maxGenEigenspace_eq_eigenspace hM μ]

private lemma separable_charpoly_of_finrank_eigenspace_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M ∈ Matrix.unitaryGroup ι ℂ)
    (hle : ∀ μ : ℂ, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' M) μ) ≤ 1) :
    (∀ μ : ℂ, M.charpoly.rootMultiplicity μ ≤ 1) ∧ Polynomial.Separable M.charpoly := by
  have hmult : ∀ μ : ℂ, M.charpoly.rootMultiplicity μ ≤ 1 := fun μ ↦ by
    rw [unitary_charpoly_rootMultiplicity_eq_finrank_eigenspace hM μ]
    exact hle μ
  refine ⟨hmult, ?_⟩
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  rw [← Polynomial.nodup_roots_iff_of_splits hmonic.ne_zero hsplits,
    Multiset.nodup_iff_count_le_one]
  intro μ
  rw [Polynomial.count_roots]
  exact hmult μ

end UnitarySpectral

/-! ### Theorem 2 (P4): Simplicity on Coprime `4Q × 4Q` Confined Matrices -/

section ConfinedSimplicity

private lemma cwL_congr {Q : ℕ} {n m : ℤ} (hnm : n = m)
    {hlo1 : -(Q : ℤ) < n} {hhi1 : n ≤ Q} {hlo2 : -(Q : ℤ) < m} {hhi2 : m ≤ Q} :
    cwL n hlo1 hhi1 = cwL m hlo2 hhi2 :=
  Subtype.ext (Prod.ext hnm rfl)

private lemma cwR_congr {Q : ℕ} {n m : ℤ} (hnm : n = m)
    {hlo1 : -(Q : ℤ) ≤ n} {hhi1 : n < Q} {hlo2 : -(Q : ℤ) ≤ m} {hhi2 : m < Q} :
    cwR n hlo1 hhi1 = cwR m hlo2 hhi2 :=
  Subtype.ext (Prod.ext hnm rfl)

/-- Any `μ`-eigenvector of `cwMatrixPQ P Q` (`P` odd, `0 < Q`, `Nat.Coprime P.natAbs Q`) that
vanishes at the left boundary `cwR (-Q)` vanishes identically. -/
theorem cwMatrixPQ_eigenvector_eq_zero_of_negQ_zero {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q)
    {μ : ℂ} {v : CWIndex Q → ℂ} (hv : Matrix.toLin' (cwMatrixPQ P Q) v = μ • v)
    (h0 : v (cwR (-(Q : ℤ)) le_rfl (by omega)) = 0) :
    v = 0 := by
  by_cases hv0 : v = 0
  · exact hv0
  have hμ : μ ≠ 0 :=
    unitary_eigenvalue_ne_zero (cwMatrixPQ_mem_unitaryGroup hP hQ) hv0 hv
  have hmul : cwMatrixPQ P Q *ᵥ v = μ • v := by
    simpa [Matrix.toLin'_apply] using hv
  have hnegQ : v (cwL (-(Q : ℤ) + 1) (by omega) (by omega)) = 0 := by
    have hrow := congrFun hmul (cwR (-(Q : ℤ)) le_rfl (by omega))
    rw [cwMatrixPQ_mulVec_negQ hP hQ v, Pi.smul_apply, smul_eq_mul, h0, mul_zero] at hrow
    have hsign : (-1 : ℂ) ^ ((P + 1) / 2) ≠ 0 := zpow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hrow).resolve_left hsign
  have hstep : ∀ k : ℕ, k < 2 * Q →
      (∀ (hlo : -(Q : ℤ) ≤ -(Q : ℤ) + k) (hhi : -(Q : ℤ) + k < Q),
        v (cwR (-(Q : ℤ) + k) hlo hhi) = 0) ∧
      (∀ (hlo : -(Q : ℤ) < -(Q : ℤ) + k + 1) (hhi : -(Q : ℤ) + k + 1 ≤ Q),
        v (cwL (-(Q : ℤ) + k + 1) hlo hhi) = 0) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun hlo hhi ↦ ?_, fun hlo hhi ↦ ?_⟩
      · rw [cwR_congr (by omega : -(Q : ℤ) + (0 : ℕ) = -(Q : ℤ))]
        exact h0
      · rw [cwL_congr (by omega : -(Q : ℤ) + (0 : ℕ) + 1 = -(Q : ℤ) + 1)]
        exact hnegQ
    | succ k ih =>
      obtain ⟨ihR, ihL⟩ := ih (by omega)
      let n : ℤ := -(Q : ℤ) + k + 1
      have hn_lo : -(Q : ℤ) < n := by dsimp [n]; omega
      have hn_hi : n < (Q : ℤ) := by dsimp [n]; omega
      have hRn1 : v (cwR (n - 1) (by omega) (by omega)) = 0 := by
        rw [cwR_congr (by dsimp [n]; omega : n - 1 = -(Q : ℤ) + k)
          (hlo2 := by omega) (hhi2 := by omega)]
        exact ihR _ _
      have hLn : v (cwL n hn_lo hn_hi.le) = 0 := ihL hn_lo hn_hi.le
      have hnowall : Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) ≠ 0 := by
        have hw := not_isReflectionWall_rational_interior hQ hcop hn_lo hn_hi
        rwa [isReflectionWall_iff] at hw
      have hcos : (Real.cos (inhomAngle ((P : ℝ) / (4 * (Q : ℝ))) 0 n) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hnowall
      have hLn1 : v (cwL (n + 1) (by omega) (by omega)) = 0 := by
        have hrowL := congrFun hmul (cwL n hn_lo hn_hi.le)
        rw [cwMatrixPQ_mulVec_interior_L P hn_lo hn_hi v, Pi.smul_apply, smul_eq_mul,
          hLn, hRn1, mul_zero, mul_zero, sub_zero] at hrowL
        exact (mul_eq_zero.mp hrowL).resolve_left hcos
      have hRn : v (cwR n hn_lo.le hn_hi) = 0 := by
        have hrowR := congrFun hmul (cwR n hn_lo.le hn_hi)
        rw [cwMatrixPQ_mulVec_interior_R P hn_lo hn_hi v, Pi.smul_apply, smul_eq_mul,
          hLn1, hRn1, mul_zero, mul_zero, add_zero] at hrowR
        exact (mul_eq_zero.mp hrowR.symm).resolve_left hμ
      refine ⟨fun hlo hhi ↦ ?_, fun hlo hhi ↦ ?_⟩
      · rw [cwR_congr (by dsimp [n]; omega : -(Q : ℤ) + ((k + 1 : ℕ) : ℤ) = n)]
        exact hRn
      · rw [cwL_congr (by dsimp [n]; omega : -(Q : ℤ) + ((k + 1 : ℕ) : ℤ) + 1 = n + 1)]
        exact hLn1
  ext i
  rcases i with ⟨⟨n, ξ⟩, ⟨⟨hlo, hhi⟩, hL, hR⟩⟩
  cases ξ with
  | L =>
    dsimp only at hL
    have hn_gt : -(Q : ℤ) < n := lt_of_le_of_ne hlo fun h ↦ by cases hL h.symm
    let k : ℕ := (n - 1 + Q).toNat
    have hk : k < 2 * Q := by dsimp [k]; omega
    have hkeq : -(Q : ℤ) + k + 1 = n := by dsimp [k]; omega
    have hi_eq : (⟨(n, Chirality.L), ⟨⟨hlo, hhi⟩, hL, hR⟩⟩ : CWIndex Q) =
        cwL (-(Q : ℤ) + k + 1) (by omega) (by omega) :=
      Subtype.ext (Prod.ext hkeq.symm rfl)
    rw [hi_eq]
    exact (hstep k hk).2 _ _
  | R =>
    dsimp only at hR
    have hn_lt : n < (Q : ℤ) := lt_of_le_of_ne hhi fun h ↦ by cases hR h
    let k : ℕ := (n + Q).toNat
    have hk : k < 2 * Q := by dsimp [k]; omega
    have hkeq : -(Q : ℤ) + k = n := by dsimp [k]; omega
    have hi_eq : (⟨(n, Chirality.R), ⟨⟨hlo, hhi⟩, hL, hR⟩⟩ : CWIndex Q) =
        cwR (-(Q : ℤ) + k) (by omega) (by omega) :=
      Subtype.ext (Prod.ext hkeq.symm rfl)
    rw [hi_eq]
    exact (hstep k hk).1 _ _

/-- **Theorem 2 `(P4)` (`cwMatrixPQ`)**: every eigenspace of `cwMatrixPQ P Q` has dimension at
most `1` when `P` is odd, `0 < Q`, and `Nat.Coprime P.natAbs Q`. -/
theorem theorem2_P4_cwMatrix_finrank_le {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ) ≤ 1 := by
  let i0 : CWIndex Q := cwR (-(Q : ℤ)) le_rfl (by omega)
  let ev : Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 i0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    have heig : Matrix.toLin' (cwMatrixPQ P Q) v.1 = μ • v.1 :=
      Module.End.mem_eigenspace_iff.mp v.2
    exact cwMatrixPQ_eigenvector_eq_zero_of_negQ_zero hP hQ hcop heig hv
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Every actual eigenvalue of `cwMatrixPQ P Q` (`P` odd, `0 < Q`, `Nat.Coprime P.natAbs Q`) has
geometric multiplicity `1`. -/
theorem theorem2_P4_cwMatrix_finrank_eq_one {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ P Q)) μ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ) = 1 := by
  have hle := theorem2_P4_cwMatrix_finrank_le hP hQ hcop μ
  obtain ⟨v, hv, hvne⟩ := hμ.exists_hasEigenvector
  have hpos :
      0 < Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, by simpa using hvne⟩
  omega

private def cwToWCLinEquiv (Q : ℕ) : (CWIndex Q → ℂ) ≃ₗ[ℂ] (WCIndex Q → ℂ) where
  toFun v j := v ((cwToWCIndexEquiv Q).symm j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w i := w (cwToWCIndexEquiv Q i)
  left_inv v := by ext i; simp
  right_inv w := by ext j; simp

private lemma cwToWCLinEquiv_conj_cwMatrixPQ (P : ℤ) (Q : ℕ) :
    (cwToWCLinEquiv Q).conj (Matrix.toLin' (cwMatrixPQ P Q)) =
      Matrix.toLin' (confinedWCMatrixPQ P Q) := by
  apply LinearMap.ext
  intro w
  ext j
  have hlhs :
      ((cwToWCLinEquiv Q).conj (Matrix.toLin' (cwMatrixPQ P Q)) w) j =
        ∑ i, cwMatrixPQ P Q ((cwToWCIndexEquiv Q).symm j) i * w (cwToWCIndexEquiv Q i) :=
    rfl
  have hrhs :
      Matrix.toLin' (confinedWCMatrixPQ P Q) w j =
        ∑ x, cwMatrixPQ P Q ((cwToWCIndexEquiv Q).symm j) ((cwToWCIndexEquiv Q).symm x) *
          w x := by
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, confinedWCMatrixPQ_apply]
  rw [hlhs, hrhs, ← (cwToWCIndexEquiv Q).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Equiv.apply_symm_apply]

/-- **Theorem 2 `(P4)` (`confinedWCMatrixPQ`)**: every eigenspace of `confinedWCMatrixPQ P Q` has
dimension at most `1` when `P` is odd, `0 < Q`, and `Nat.Coprime P.natAbs Q`. -/
theorem theorem2_P4_confinedWC_finrank_le {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) ≤ 1 := by
  have heq :
      Module.End.eigenspace (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ =
        (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ P Q)) μ).map
          (cwToWCLinEquiv Q).toLinearMap := by
    ext w
    rw [← cwToWCLinEquiv_conj_cwMatrixPQ P Q, Module.End.mem_eigenspace_iff,
      LinearEquiv.conj_apply, Submodule.mem_map]
    constructor
    · intro hw
      refine ⟨(cwToWCLinEquiv Q).symm w, ?_, (cwToWCLinEquiv Q).apply_symm_apply w⟩
      rw [Module.End.mem_eigenspace_iff]
      apply (cwToWCLinEquiv Q).injective
      simpa using hw
    · rintro ⟨v, hv, rfl⟩
      rw [Module.End.mem_eigenspace_iff] at hv
      simp [hv]
  rw [heq, LinearEquiv.finrank_map_eq]
  exact theorem2_P4_cwMatrix_finrank_le hP hQ hcop μ

/-- Every actual eigenvalue of `confinedWCMatrixPQ P Q` (`P` odd, `0 < Q`,
`Nat.Coprime P.natAbs Q`) has geometric multiplicity `1`. -/
theorem theorem2_P4_confinedWC_finrank_eq_one {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) = 1 := by
  have hle := theorem2_P4_confinedWC_finrank_le hP hQ hcop μ
  obtain ⟨v, hv, hvne⟩ := hμ.exists_hasEigenvector
  have hpos :
      0 < Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (confinedWCMatrixPQ P Q)) μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, by simpa using hvne⟩
  omega

/-- **Theorem 2 `(P4)` (`cwMatrixPQ` algebraic multiplicity)**: every scalar has multiplicity at
most `1` in `(cwMatrixPQ P Q).charpoly`. -/
theorem theorem2_P4_cwMatrix_rootMultiplicity {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) (μ : ℂ) :
    (cwMatrixPQ P Q).charpoly.rootMultiplicity μ ≤ 1 :=
  (separable_charpoly_of_finrank_eigenspace_le_one (cwMatrixPQ_mem_unitaryGroup hP hQ)
    (theorem2_P4_cwMatrix_finrank_le hP hQ hcop)).1 μ

/-- The characteristic polynomial of `cwMatrixPQ P Q` is separable for coprime odd `P` and
`0 < Q`. -/
theorem theorem2_P4_cwMatrix_separable {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) :
    Polynomial.Separable (cwMatrixPQ P Q).charpoly :=
  (separable_charpoly_of_finrank_eigenspace_le_one (cwMatrixPQ_mem_unitaryGroup hP hQ)
    (theorem2_P4_cwMatrix_finrank_le hP hQ hcop)).2

/-- **Theorem 2 `(P4)` (`confinedWCMatrixPQ` algebraic multiplicity)**: every scalar has
multiplicity at most `1` in `(confinedWCMatrixPQ P Q).charpoly`. -/
theorem theorem2_P4_confinedWC_rootMultiplicity {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) (μ : ℂ) :
    (confinedWCMatrixPQ P Q).charpoly.rootMultiplicity μ ≤ 1 := by
  rw [confinedWCMatrixPQ_def, Matrix.charpoly_reindex]
  exact theorem2_P4_cwMatrix_rootMultiplicity hP hQ hcop μ

/-- The characteristic polynomial of `confinedWCMatrixPQ P Q` is separable for coprime odd `P` and
`0 < Q`. -/
theorem theorem2_P4_confinedWC_separable {P : ℤ} {Q : ℕ}
    (hP : Odd P) (hQ : 0 < Q) (hcop : Nat.Coprime P.natAbs Q) :
    Polynomial.Separable (confinedWCMatrixPQ P Q).charpoly := by
  rw [confinedWCMatrixPQ_def, Matrix.charpoly_reindex]
  exact theorem2_P4_cwMatrix_separable hP hQ hcop

end ConfinedSimplicity

/-! ### Concrete Sanity Check: `P = 1, Q = 1` (`α = 1/4`, `dim = 4`) -/

section ConcreteOneOne

private def cwIndexOneEquiv : Fin 4 ≃ CWIndex 1 where
  toFun
    | 0 => cwR (-1) le_rfl (by omega)
    | 1 => cwL 0 (by omega) (by omega)
    | 2 => cwR 0 (by omega) (by omega)
    | 3 => cwL 1 (by omega) le_rfl
  invFun p :=
    match p.1 with
    | (-1, _) => 0
    | (1, _) => 3
    | (_, Chirality.L) => 1
    | (_, Chirality.R) => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨n, ξ⟩, ⟨⟨hlo, hhi⟩, hL, hR⟩⟩
    have hn : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    cases ξ <;> rcases hn with rfl | rfl | rfl
    · exact absurd (hL rfl) (by decide)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd (hR rfl) (by decide)

private lemma cwMatrixPQ_one_one_reindex :
    Matrix.reindex cwIndexOneEquiv.symm cwIndexOneEquiv.symm (cwMatrixPQ 1 1) =
      !![(0 : ℂ), -1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 0, -1, 0] := by
  have hrat : ((1 : ℤ) : ℝ) / (4 * ((1 : ℕ) : ℝ)) = (4 : ℝ)⁻¹ := by norm_num
  have ha_neg1 : inhomAngle ((4 : ℝ)⁻¹) 0 (-1) = -(Real.pi / 2) := by
    rw [inhomAngle_def]; ring
  have ha_0 : inhomAngle ((4 : ℝ)⁻¹) 0 0 = 0 := by
    rw [inhomAngle_def]; ring
  have ha_1 : inhomAngle ((4 : ℝ)⁻¹) 0 1 = Real.pi / 2 := by
    rw [inhomAngle_def]; ring
  have h1 (k : Fin 4) : (cwIndexOneEquiv k).1 =
      (![(-1, Chirality.R), (0, Chirality.L), (0, Chirality.R), (1, Chirality.L)] :
        Fin 4 → ℤ × Chirality) k := by
    fin_cases k <;> rfl
  ext i j
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, cwMatrixPQ_apply, hrat,
    cwMatrix_apply, h1 i, h1 j]
  fin_cases i <;> fin_cases j <;>
    first
    | (simp; done)
    | (simp [ha_neg1]; done)
    | (simp [ha_0]; done)
    | simp [ha_1]

/-- Concrete characteristic polynomial check for `P = 1, Q = 1`:
`(cwMatrixPQ 1 1).charpoly = X ^ 4 - 1`. -/
theorem cwMatrixPQ_one_one_charpoly :
    (cwMatrixPQ 1 1).charpoly = Polynomial.X ^ 4 - 1 := by
  rw [← Matrix.charpoly_reindex cwIndexOneEquiv.symm (cwMatrixPQ 1 1),
    cwMatrixPQ_one_one_reindex]
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply]
  simp [Fin.succAbove]
  ring

/-- Every fourth root of unity `μ ∈ {1, -1, i, -i}` is a simple eigenvalue of `cwMatrixPQ 1 1`. -/
theorem cwMatrixPQ_one_one_hasEigenvalue {μ : ℂ} (hμ : μ ^ 4 = 1) :
    Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ 1 1)) μ ∧
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ 1 1)) μ) = 1 := by
  have hP1 : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hQ1 : (0 : ℕ) < 1 := by omega
  have hcop1 : Nat.Coprime (1 : ℤ).natAbs 1 := by decide
  let v0 : Fin 4 → ℂ := ![μ ^ 3, -1, μ ^ 2, -μ]
  let v : CWIndex 1 → ℂ := fun p ↦ v0 (cwIndexOneEquiv.symm p)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 (cwIndexOneEquiv 1)
    simp [v, v0] at h1
  have hre : ∀ i : Fin 4,
      (cwMatrixPQ 1 1 *ᵥ v) (cwIndexOneEquiv i) =
        (!![(0 : ℂ), -1, 0, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 0, -1, 0] *ᵥ v0) i := by
    intro i
    rw [← cwMatrixPQ_one_one_reindex, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine
      (cwIndexOneEquiv.sum_comp fun p ↦ cwMatrixPQ 1 1 (cwIndexOneEquiv i) p * v p).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [v]
  have hv_eig : Matrix.toLin' (cwMatrixPQ 1 1) v = μ • v := by
    ext p
    obtain ⟨i, rfl⟩ := cwIndexOneEquiv.surjective p
    rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, hre i]
    fin_cases i
    · simp [v, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linear_combination -hμ
    · simp [v, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [v, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    · simp [v, v0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (cwMatrixPQ 1 1)) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩
  exact ⟨heig, theorem2_P4_cwMatrix_finrank_eq_one hP1 hQ1 hcop1 heig⟩

end ConcreteOneOne

/-! ### Wronskian Simplicity on Full `WalkHilbert` Away from Reflection Walls -/

section WronskianSimplicity

/-- Discrete Wronskian `W_n(φ₁, φ₂) = φ₁(n, L) φ₂(n - 1, R) - φ₂(n, L) φ₁(n - 1, R)` for `CW`
eigenvectors on `WalkHilbert`. -/
def wronskianCW (φ₁ φ₂ : WalkHilbert) (n : ℤ) : ℂ :=
  φ₁ (n, Chirality.L) * φ₂ (n - 1, Chirality.R) - φ₂ (n, Chirality.L) * φ₁ (n - 1, Chirality.R)

lemma wronskianCW_def (φ₁ φ₂ : WalkHilbert) (n : ℤ) :
    wronskianCW φ₁ φ₂ n =
      φ₁ (n, Chirality.L) * φ₂ (n - 1, Chirality.R) -
        φ₂ (n, Chirality.L) * φ₁ (n - 1, Chirality.R) := by
  rfl

@[simp]
lemma wronskianCW_apply (φ₁ φ₂ : WalkHilbert) (n : ℤ) :
    wronskianCW φ₁ φ₂ n =
      φ₁ (n, Chirality.L) * φ₂ (n - 1, Chirality.R) -
        φ₂ (n, Chirality.L) * φ₁ (n - 1, Chirality.R) := by
  rfl

private lemma inhomWalkCW_eigenvector_coords {α : ℝ} {μ : ℂ} {φ : WalkHilbert}
    (hφ : inhomWalkCW α 0 φ = μ • φ) (n : ℤ) :
    μ * φ (n, Chirality.L) =
        (Real.cos (inhomAngle α 0 n) : ℂ) * φ (n + 1, Chirality.L) -
          (Real.sin (inhomAngle α 0 n) : ℂ) * φ (n - 1, Chirality.R) ∧
      μ * φ (n, Chirality.R) =
        (Real.sin (inhomAngle α 0 n) : ℂ) * φ (n + 1, Chirality.L) +
          (Real.cos (inhomAngle α 0 n) : ℂ) * φ (n - 1, Chirality.R) := by
  have hL := congrArg (fun ψ : WalkHilbert ↦ ψ (n, Chirality.L)) hφ
  have hR := congrArg (fun ψ : WalkHilbert ↦ ψ (n, Chirality.R)) hφ
  rw [inhomWalkCW_def, evolutionCW_apply_coords, inhomLocalUnitary_LL, inhomLocalUnitary_LR,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hL
  rw [inhomWalkCW_def, evolutionCW_apply_coords, inhomLocalUnitary_RL, inhomLocalUnitary_RR,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hR
  refine ⟨?_, ?_⟩
  · linear_combination -hL
  · linear_combination -hR

/-- Constancy of the discrete Wronskian `wronskianCW φ₁ φ₂ n` for any two `μ`-eigenvectors of
`inhomWalkCW α 0` on `WalkHilbert`. -/
theorem wronskianCW_const (α : ℝ) {μ : ℂ} {φ₁ φ₂ : WalkHilbert}
    (h₁ : inhomWalkCW α 0 φ₁ = μ • φ₁) (h₂ : inhomWalkCW α 0 φ₂ = μ • φ₂) :
    ∀ n : ℤ, wronskianCW φ₁ φ₂ n = wronskianCW φ₁ φ₂ 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    have hφ1 : φ₁ = 0 := (inhomWalkCW α 0).injective (by simpa using h₁)
    intro n
    simp [wronskianCW_apply, hφ1]
  · have hstep : ∀ n : ℤ, wronskianCW φ₁ φ₂ (n + 1) = wronskianCW φ₁ φ₂ n := by
      intro n
      obtain ⟨h1L, h1R⟩ := inhomWalkCW_eigenvector_coords h₁ n
      obtain ⟨h2L, h2R⟩ := inhomWalkCW_eigenvector_coords h₂ n
      have hc1 : (Real.cos (inhomAngle α 0 n) : ℂ) * φ₁ (n + 1, Chirality.L) =
          μ * φ₁ (n, Chirality.L) +
            (Real.sin (inhomAngle α 0 n) : ℂ) * φ₁ (n - 1, Chirality.R) := by
        linear_combination -h1L
      have hc2 : (Real.cos (inhomAngle α 0 n) : ℂ) * φ₂ (n + 1, Chirality.L) =
          μ * φ₂ (n, Chirality.L) +
            (Real.sin (inhomAngle α 0 n) : ℂ) * φ₂ (n - 1, Chirality.R) := by
        linear_combination -h2L
      have hmul : μ * wronskianCW φ₁ φ₂ (n + 1) = μ * wronskianCW φ₁ φ₂ n := by
        calc
          μ * wronskianCW φ₁ φ₂ (n + 1)
              = φ₁ (n + 1, Chirality.L) * (μ * φ₂ (n, Chirality.R)) -
                  φ₂ (n + 1, Chirality.L) * (μ * φ₁ (n, Chirality.R)) := by
                rw [wronskianCW_apply, add_sub_cancel_right]
                ring
          _ = ((Real.cos (inhomAngle α 0 n) : ℂ) * φ₁ (n + 1, Chirality.L)) *
                  φ₂ (n - 1, Chirality.R) -
                ((Real.cos (inhomAngle α 0 n) : ℂ) * φ₂ (n + 1, Chirality.L)) *
                  φ₁ (n - 1, Chirality.R) := by
                rw [h1R, h2R]
                ring
          _ = μ * wronskianCW φ₁ φ₂ n := by
                rw [hc1, hc2, wronskianCW_apply]
                ring
      exact mul_left_cancel₀ hμ hmul
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hstep (k : ℤ), ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      have heq : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [heq] at h
      rw [← h, ih]

private lemma walkHilbert_tendsto_zero (φ : WalkHilbert) (g : ℕ → ℤ × Chirality)
    (hg : Function.Injective g) :
    Tendsto (fun k : ℕ ↦ φ (g k)) atTop (𝓝 0) := by
  have hsum : Summable (fun p : ℤ × Chirality ↦ ‖φ p‖ ^ 2) := by
    have h := (lp.memℓp φ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hsq : Tendsto (fun k : ℕ ↦ ‖φ (g k)‖ ^ 2) atTop (𝓝 0) :=
    (hsum.comp_injective hg).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Complex.dist_eq, sub_zero]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private lemma wronskianCW_eq_zero_of_eigenvectors {α : ℝ} {μ : ℂ} {φ₁ φ₂ : WalkHilbert}
    (h₁ : inhomWalkCW α 0 φ₁ = μ • φ₁) (h₂ : inhomWalkCW α 0 φ₂ = μ • φ₂) :
    wronskianCW φ₁ φ₂ 0 = 0 := by
  have hL1 := walkHilbert_tendsto_zero φ₁ (fun k : ℕ ↦ ((k : ℤ), Chirality.L)) fun a b h ↦ by
    exact Nat.cast_injective (Prod.ext_iff.mp h).1
  have hL2 := walkHilbert_tendsto_zero φ₂ (fun k : ℕ ↦ ((k : ℤ), Chirality.L)) fun a b h ↦ by
    exact Nat.cast_injective (Prod.ext_iff.mp h).1
  have hR1 := walkHilbert_tendsto_zero φ₁ (fun k : ℕ ↦ ((k : ℤ) - 1, Chirality.R)) fun a b h ↦ by
    exact Nat.cast_injective (sub_left_inj.mp (Prod.ext_iff.mp h).1)
  have hR2 := walkHilbert_tendsto_zero φ₂ (fun k : ℕ ↦ ((k : ℤ) - 1, Chirality.R)) fun a b h ↦ by
    exact Nat.cast_injective (sub_left_inj.mp (Prod.ext_iff.mp h).1)
  have hlim : Tendsto (fun k : ℕ ↦ wronskianCW φ₁ φ₂ (k : ℤ)) atTop (𝓝 0) := by
    simpa [wronskianCW_apply] using (hL1.mul hR2).sub (hL2.mul hR1)
  have hconst : (fun k : ℕ ↦ wronskianCW φ₁ φ₂ (k : ℤ)) = fun _ ↦ wronskianCW φ₁ φ₂ 0 := by
    ext k
    exact wronskianCW_const α h₁ h₂ (k : ℤ)
  rw [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

private lemma inhomWalkCW_eigenvector_eq_zero_of_zero_init {α : ℝ}
    (hnowall : ∀ n : ℤ, ¬ IsReflectionWall α 0 n) {μ : ℂ} {φ : WalkHilbert}
    (hφ : inhomWalkCW α 0 φ = μ • φ)
    (hL0 : φ (0, Chirality.L) = 0) (hR0 : φ (-1, Chirality.R) = 0) :
    φ = 0 := by
  by_cases hμ : μ = 0
  · subst hμ
    exact (inhomWalkCW α 0).injective (by simpa using hφ)
  have hcos : ∀ n : ℤ, (Real.cos (inhomAngle α 0 n) : ℂ) ≠ 0 := fun n ↦
    Complex.ofReal_ne_zero.mpr (by simpa [isReflectionWall_iff] using hnowall n)
  have hfwd : ∀ k : ℕ,
      φ ((k : ℤ), Chirality.L) = 0 ∧ φ ((k : ℤ) - 1, Chirality.R) = 0 := by
    intro k
    induction k with
    | zero => simpa using And.intro hL0 hR0
    | succ k ih =>
      obtain ⟨ihL, ihR⟩ := ih
      obtain ⟨hL, hR⟩ := inhomWalkCW_eigenvector_coords hφ (k : ℤ)
      rw [ihL, ihR, mul_zero, mul_zero, sub_zero] at hL
      have hL1 : φ ((k : ℤ) + 1, Chirality.L) = 0 :=
        (mul_eq_zero.mp hL.symm).resolve_left (hcos (k : ℤ))
      rw [hL1, ihR, mul_zero, mul_zero, add_zero] at hR
      have hR1 : φ ((k : ℤ), Chirality.R) = 0 := (mul_eq_zero.mp hR).resolve_left hμ
      refine ⟨?_, ?_⟩
      · push_cast; exact hL1
      · push_cast; simpa [add_sub_cancel_right] using hR1
  have hbwd : ∀ k : ℕ,
      φ (-(k : ℤ), Chirality.L) = 0 ∧ φ (-(k : ℤ) - 1, Chirality.R) = 0 := by
    intro k
    induction k with
    | zero => simpa using And.intro hL0 hR0
    | succ k ih =>
      obtain ⟨ihL, ihR⟩ := ih
      let m : ℤ := -(k : ℤ) - 1
      have hm1 : m + 1 = -(k : ℤ) := by dsimp [m]; ring
      obtain ⟨hL, hR⟩ := inhomWalkCW_eigenvector_coords hφ m
      rw [hm1, ihL, ihR, mul_zero, mul_zero, zero_add] at hR
      have hRm1 : φ (m - 1, Chirality.R) = 0 :=
        (mul_eq_zero.mp hR.symm).resolve_left (hcos m)
      rw [hm1, ihL, hRm1, mul_zero, mul_zero, sub_zero] at hL
      have hLm : φ (m, Chirality.L) = 0 := (mul_eq_zero.mp hL).resolve_left hμ
      refine ⟨?_, ?_⟩
      · have hmeq : -(((k + 1 : ℕ) : ℤ)) = m := by dsimp [m]; omega
        rw [hmeq]; exact hLm
      · have hmeq : -(((k + 1 : ℕ) : ℤ)) - 1 = m - 1 := by dsimp [m]; omega
        rw [hmeq]; exact hRm1
  ext ⟨n, ξ⟩
  cases n with
  | ofNat k =>
    cases ξ with
    | L => exact (hfwd k).1
    | R =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = Int.ofNat k := by
        rw [Int.ofNat_eq_natCast]
        omega
      rw [← hk]
      exact (hfwd (k + 1)).2
  | negSucc k =>
    cases ξ with
    | L =>
      have hk : -(((k + 1 : ℕ) : ℤ)) = Int.negSucc k := by omega
      rw [← hk]
      exact (hbwd (k + 1)).1
    | R =>
      have hk : -(k : ℤ) - 1 = Int.negSucc k := by omega
      rw [← hk]
      exact (hbwd k).2

/-- On full `WalkHilbert`, if no site is a reflection wall, every eigenspace of `inhomWalkCW α 0`
has dimension at most `1` (`Module.rank`). -/
theorem hasEigenvalue_inhomWalkCW_rank_le_one {α : ℝ}
    (hnowall : ∀ n : ℤ, ¬ IsReflectionWall α 0 n) (μ : ℂ) :
    Module.rank ℂ ((toEnd (inhomWalkCW α 0)).eigenspace μ) ≤ 1 := by
  let E := (toEnd (inhomWalkCW α 0)).eigenspace μ
  change Module.rank ℂ E ≤ 1
  by_cases hbot : E = ⊥
  · rw [hbot]
    simp
  obtain ⟨φ0, hφ0_ne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hbot)
  have heig0 : inhomWalkCW α 0 φ0.1 = μ • φ0.1 := Module.End.mem_eigenspace_iff.mp φ0.2
  have hinj_of : ∃ f : E →ₗ[ℂ] ℂ, Function.Injective f := by
    by_cases hL : φ0.1 (0, Chirality.L) ≠ 0
    · refine ⟨{ toFun := fun φ ↦ φ.1 (0, Chirality.L)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }, ?_⟩
      rw [injective_iff_map_eq_zero]
      intro φ hφ0
      change φ.1 (0, Chirality.L) = 0 at hφ0
      apply Subtype.ext
      have heig : inhomWalkCW α 0 φ.1 = μ • φ.1 := Module.End.mem_eigenspace_iff.mp φ.2
      have hw := wronskianCW_eq_zero_of_eigenvectors heig0 heig
      rw [wronskianCW_apply, zero_sub, hφ0, zero_mul, sub_zero] at hw
      have hR : φ.1 (-1, Chirality.R) = 0 := (mul_eq_zero.mp hw).resolve_left hL
      exact inhomWalkCW_eigenvector_eq_zero_of_zero_init hnowall heig hφ0 hR
    · push Not at hL
      have hR0 : φ0.1 (-1, Chirality.R) ≠ 0 := fun hR ↦
        hφ0_ne (Subtype.ext (inhomWalkCW_eigenvector_eq_zero_of_zero_init hnowall heig0 hL hR))
      refine ⟨{ toFun := fun φ ↦ φ.1 (-1, Chirality.R)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }, ?_⟩
      rw [injective_iff_map_eq_zero]
      intro φ hφ0
      change φ.1 (-1, Chirality.R) = 0 at hφ0
      apply Subtype.ext
      have heig : inhomWalkCW α 0 φ.1 = μ • φ.1 := Module.End.mem_eigenspace_iff.mp φ.2
      have hw := wronskianCW_eq_zero_of_eigenvectors heig0 heig
      rw [wronskianCW_apply, zero_sub, hL, zero_mul, zero_sub, neg_eq_zero] at hw
      have hL' : φ.1 (0, Chirality.L) = 0 := (mul_eq_zero.mp hw).resolve_right hR0
      exact inhomWalkCW_eigenvector_eq_zero_of_zero_init hnowall heig hL' hφ0
  obtain ⟨f, hfinj⟩ := hinj_of
  simpa using LinearMap.rank_le_of_injective f hfinj

private noncomputable def eigenspaceWCEquivCW (α : ℝ) (μ : ℂ) :
    (toEnd (inhomWalkWC α 0)).eigenspace μ ≃ₗ[ℂ] (toEnd (inhomWalkCW α 0)).eigenspace μ where
  toFun ψ := ⟨shiftOperator.symm ψ.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hψ := Module.End.mem_eigenspace_iff.mp ψ.2
    change inhomWalkWC α 0 ψ.1 = μ • ψ.1 at hψ
    apply shiftOperator.injective
    change shiftOperator (inhomWalkCW α 0 (shiftOperator.symm ψ.1)) =
      shiftOperator (μ • shiftOperator.symm ψ.1)
    rw [inhomWalkCW_def, ← evolutionWC_eq_conj_evolutionCW, ← inhomWalkWC_def, hψ, map_smul,
      LinearIsometryEquiv.apply_symm_apply]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun φ := ⟨shiftOperator φ.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hφ := Module.End.mem_eigenspace_iff.mp φ.2
    change inhomWalkCW α 0 φ.1 = μ • φ.1 at hφ
    change inhomWalkWC α 0 (shiftOperator φ.1) = μ • shiftOperator φ.1
    rw [inhomWalkWC_def, evolutionWC_eq_conj_evolutionCW,
      LinearIsometryEquiv.symm_apply_apply, ← inhomWalkCW_def, hφ, map_smul]⟩
  left_inv ψ := by ext; simp
  right_inv φ := by ext; simp

/-- **Wronskian simplicity (`Module.rank` on full `WalkHilbert`)**: if no site is a reflection
wall, every eigenspace of `inhomWalkWC α 0` has rank at most `1`. -/
theorem hasEigenvalue_inhomWalkWC_rank_le_one {α : ℝ}
    (hnowall : ∀ n : ℤ, ¬ IsReflectionWall α 0 n) (μ : ℂ) :
    Module.rank ℂ ((toEnd (inhomWalkWC α 0)).eigenspace μ) ≤ 1 := by
  rw [(eigenspaceWCEquivCW α μ).rank_eq]
  exact hasEigenvalue_inhomWalkCW_rank_le_one hnowall μ

/-- **Wronskian simplicity (`Module.finrank` on full `WalkHilbert`)**: if no site is a reflection
wall, every eigenspace of `inhomWalkWC α 0` is finite-dimensional of dimension at most `1`. -/
theorem hasEigenvalue_inhomWalkWC_finrank_le_one {α : ℝ}
    (hnowall : ∀ n : ℤ, ¬ IsReflectionWall α 0 n) (μ : ℂ) :
    Module.finrank ℂ ((toEnd (inhomWalkWC α 0)).eigenspace μ) ≤ 1 :=
  Module.finrank_le_of_rank_le (by simpa using hasEigenvalue_inhomWalkWC_rank_le_one hnowall μ)

end WronskianSimplicity

/-! ### Scope Counterexamples for (P4) -/

section ScopeCounterexamples

private noncomputable def oneFourthEigCW (k : ℤ) : WalkHilbert :=
  walkKet (4 * k - 1) Chirality.R - walkKet (4 * k) Chirality.L +
    walkKet (4 * k) Chirality.R - walkKet (4 * k + 1) Chirality.L

private lemma inhomLocalUnitary_one_fourth_shift (n k : ℤ) :
    inhomLocalUnitary (1 / 4) 0 (n + 4 * k) = inhomLocalUnitary (1 / 4) 0 n := by
  have hang :
      inhomAngle (1 / 4) 0 (n + 4 * k) = inhomAngle (1 / 4) 0 n + (k : ℝ) * (2 * Real.pi) := by
    rw [inhomAngle_def, inhomAngle_def]
    push_cast
    ring
  apply Subtype.ext
  ext ξ ζ
  cases ξ <;> cases ζ <;>
    simp only [inhomLocalUnitary_LL, inhomLocalUnitary_LR, inhomLocalUnitary_RL,
      inhomLocalUnitary_RR, hang, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma oneFourthEigCW_eval (k m : ℤ) (ξ : Chirality) :
    oneFourthEigCW k (m + 4 * k, ξ) =
      (if m = -1 ∧ ξ = Chirality.R then (1 : ℂ) else 0) -
        (if m = 0 ∧ ξ = Chirality.L then 1 else 0) +
        (if m = 0 ∧ ξ = Chirality.R then 1 else 0) -
        (if m = 1 ∧ ξ = Chirality.L then 1 else 0) := by
  have e1 : (m + 4 * k = 4 * k - 1) ↔ m = -1 := by omega
  have e2 : (m + 4 * k = 4 * k) ↔ m = 0 := by omega
  have e3 : (m + 4 * k = 4 * k + 1) ↔ m = 1 := by omega
  simp [oneFourthEigCW, walkKet_apply, e1, e2, e3]

private lemma inhomWalkCW_one_fourth_eig (k : ℤ) :
    inhomWalkCW (1 / 4) 0 (oneFourthEigCW k) = oneFourthEigCW k := by
  have h_neg1 : inhomAngle (1 / 4) 0 (-1) = -(Real.pi / 2) := by
    rw [inhomAngle_def]; ring
  have h_0 : inhomAngle (1 / 4) 0 0 = 0 := by
    rw [inhomAngle_def]; ring
  have h_1 : inhomAngle (1 / 4) 0 1 = Real.pi / 2 := by
    rw [inhomAngle_def]; ring
  ext ⟨n, ξ⟩
  rw [inhomWalkCW_def, evolutionCW_apply_coords]
  let m : ℤ := n - 4 * k
  have hn : n = m + 4 * k := by dsimp [m]; ring
  have hnp : m + 4 * k + 1 = (m + 1) + 4 * k := by ring
  have hnm : m + 4 * k - 1 = (m - 1) + 4 * k := by ring
  rw [hn, inhomLocalUnitary_one_fourth_shift m k, hnp, hnm,
    oneFourthEigCW_eval, oneFourthEigCW_eval, oneFourthEigCW_eval]
  have hm : m = -1 ∨ m = 0 ∨ m = 1 ∨ (m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1) := by omega
  rcases hm with hm_eq | hm_eq | hm_eq | ⟨hm1, hm0, hmp1⟩
  · rw [hm_eq]
    cases ξ
    · rw [inhomLocalUnitary_LL, inhomLocalUnitary_LR, h_neg1]; simp
    · rw [inhomLocalUnitary_RL, inhomLocalUnitary_RR, h_neg1]; simp
  · rw [hm_eq]
    cases ξ
    · rw [inhomLocalUnitary_LL, inhomLocalUnitary_LR, h_0]; simp
    · rw [inhomLocalUnitary_RL, inhomLocalUnitary_RR, h_0]; simp
  · rw [hm_eq]
    cases ξ
    · rw [inhomLocalUnitary_LL, inhomLocalUnitary_LR, h_1]; simp
    · rw [inhomLocalUnitary_RL, inhomLocalUnitary_RR, h_1]; simp
  · have ha1 : m + 1 ≠ 0 := by omega
    have ha2 : m + 1 ≠ 1 := by omega
    have hb1 : m - 1 ≠ -1 := by omega
    have hb2 : m - 1 ≠ 0 := by omega
    cases ξ
    · rw [inhomLocalUnitary_LL, inhomLocalUnitary_LR]
      simp [hm0, hmp1, ha1, ha2, hb1, hb2]
    · rw [inhomLocalUnitary_RL, inhomLocalUnitary_RR]
      simp [hm1, hm0, ha1, ha2, hb1, hb2]

/-- Two explicit orthogonal, disjointly supported `1`-eigenvectors of `inhomWalkWC (1 / 4) 0` on
full `WalkHilbert`, supported on `[-1, 1]` and `[3, 5]` respectively. -/
theorem exists_orthogonal_eigenvectors_inhomWalkWC_one_fourth :
    ∃ ψ₁ ψ₂ : WalkHilbert,
      ψ₁ ∈ (toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ) ∧
      ψ₂ ∈ (toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ) ∧
      ψ₁ ≠ 0 ∧ ψ₂ ≠ 0 ∧ inner ℂ ψ₁ ψ₂ = 0 ∧
      (∀ p : ℤ × Chirality, ψ₁ p ≠ 0 → -1 ≤ p.1 ∧ p.1 ≤ 1) ∧
      (∀ p : ℤ × Chirality, ψ₂ p ≠ 0 → 3 ≤ p.1 ∧ p.1 ≤ 5) := by
  let ψ₁ : WalkHilbert := shiftOperator (oneFourthEigCW 0)
  let ψ₂ : WalkHilbert := shiftOperator (oneFourthEigCW 1)
  have h1 : ψ₁ ∈ (toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change inhomWalkWC (1 / 4) 0 (shiftOperator (oneFourthEigCW 0)) =
      shiftOperator (oneFourthEigCW 0)
    rw [inhomWalkWC_def, evolutionWC_eq_conj_evolutionCW,
      LinearIsometryEquiv.symm_apply_apply, ← inhomWalkCW_def, inhomWalkCW_one_fourth_eig]
  have h2 : ψ₂ ∈ (toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ) := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    change inhomWalkWC (1 / 4) 0 (shiftOperator (oneFourthEigCW 1)) =
      shiftOperator (oneFourthEigCW 1)
    rw [inhomWalkWC_def, evolutionWC_eq_conj_evolutionCW,
      LinearIsometryEquiv.symm_apply_apply, ← inhomWalkCW_def, inhomWalkCW_one_fourth_eig]
  have hψ1_val : ψ₁ = walkKet 0 Chirality.R - walkKet (-1) Chirality.L +
      walkKet 1 Chirality.R - walkKet 0 Chirality.L := by
    simp [ψ₁, oneFourthEigCW]
  have hψ2_val : ψ₂ = walkKet 4 Chirality.R - walkKet 3 Chirality.L +
      walkKet 5 Chirality.R - walkKet 4 Chirality.L := by
    simp [ψ₂, oneFourthEigCW]
  have hne1 : ψ₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : WalkHilbert ↦ f (0, Chirality.R)) h0
    simp [hψ1_val, walkKet_apply] at this
  have hne2 : ψ₂ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : WalkHilbert ↦ f (4, Chirality.R)) h0
    simp [hψ2_val, walkKet_apply] at this
  have hsupp1 : ∀ p : ℤ × Chirality, ψ₁ p ≠ 0 → -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    rintro ⟨n, ξ⟩ hn
    rw [hψ1_val] at hn
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, walkKet_apply] at hn
    by_contra hnot
    apply hn
    have hne : n ≠ -1 ∧ n ≠ 0 ∧ n ≠ 1 := by omega
    simp [hne.1, hne.2.1, hne.2.2]
  have hsupp2 : ∀ p : ℤ × Chirality, ψ₂ p ≠ 0 → 3 ≤ p.1 ∧ p.1 ≤ 5 := by
    rintro ⟨n, ξ⟩ hn
    rw [hψ2_val] at hn
    simp only [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, walkKet_apply] at hn
    by_contra hnot
    apply hn
    have hne : n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 := by omega
    simp [hne.1, hne.2.1, hne.2.2]
  have horth : inner ℂ ψ₁ ψ₂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hterm : ∀ p : ℤ × Chirality, inner ℂ (ψ₁ p) (ψ₂ p) = 0 := by
      intro p
      by_cases hp1 : ψ₁ p = 0
      · simp [hp1]
      · have hb1 := hsupp1 p hp1
        have hp2 : ψ₂ p = 0 := by
          by_contra hp2'
          have hb2 := hsupp2 p hp2'
          omega
        simp [hp2]
    simp_rw [hterm]
    exact tsum_zero
  exact ⟨ψ₁, ψ₂, h1, h2, hne1, hne2, horth, hsupp1, hsupp2⟩

/-- **Scope counterexample (unrestricted `WalkHilbert`)**: at `α = 1/4` (`P = 1, Q = 1`), the
`1`-eigenspace of `inhomWalkWC (1 / 4) 0` on full `WalkHilbert` has `Module.rank` at least `2`
(indeed infinite dimension, so `Module.finrank` is `0`, while `Module.rank ≥ 2` violates
simplicity). -/
theorem non_simple_full_walkHilbert_one_fourth :
    (2 : Cardinal) ≤ Module.rank ℂ ((toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ)) := by
  obtain ⟨ψ₁, ψ₂, h1, h2, hne1, hne2, horth, _, _⟩ :=
    exists_orthogonal_eigenvectors_inhomWalkWC_one_fourth
  let v : Fin 2 → (toEnd (inhomWalkWC (1 / 4) 0)).eigenspace (1 : ℂ) :=
    ![⟨ψ₁, h1⟩, ⟨ψ₂, h2⟩]
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hvec : c 0 • ψ₁ + c 1 • ψ₂ = 0 := by
      have := congrArg Subtype.val hc
      simpa [v, Fin.sum_univ_two] using this
    have hinner1 := congrArg (inner ℂ ψ₁) hvec
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth, mul_zero, add_zero,
      inner_zero_right] at hinner1
    have hns1 : inner ℂ ψ₁ ψ₁ ≠ 0 := inner_self_ne_zero.mpr hne1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hinner1).resolve_right hns1
    have hinner2 := congrArg (inner ℂ ψ₂) hvec
    have horth21 : inner ℂ ψ₂ ψ₁ = 0 := by rw [← inner_conj_symm, horth, map_zero]
    rw [inner_add_right, inner_smul_right, inner_smul_right, horth21, mul_zero, zero_add,
      inner_zero_right] at hinner2
    have hns2 : inner ℂ ψ₂ ψ₂ ≠ 0 := inner_self_ne_zero.mpr hne2
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hinner2).resolve_right hns2
    fin_cases i <;> assumption
  simpa using hlin.cardinal_le_rank

private def threeThreeEig0 (i : CWIndex 3) : ℂ :=
  match i.1 with
  | (-3, Chirality.R) => 1
  | (-2, Chirality.L) => 1
  | (-2, Chirality.R) => -1
  | (-1, Chirality.L) => -1
  | _ => 0

private def threeThreeEig1 (i : CWIndex 3) : ℂ :=
  match i.1 with
  | (-1, Chirality.R) => 1
  | (0, Chirality.L) => -1
  | (0, Chirality.R) => 1
  | (1, Chirality.L) => -1
  | _ => 0

private lemma threeThree_angles :
    inhomAngle (1 / 4) 0 (-2) = -Real.pi ∧
      inhomAngle (1 / 4) 0 (-1) = -(Real.pi / 2) ∧
      inhomAngle (1 / 4) 0 0 = 0 ∧
      inhomAngle (1 / 4) 0 1 = Real.pi / 2 ∧
      inhomAngle (1 / 4) 0 2 = Real.pi := by
  simp only [inhomAngle_def]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Scope counterexample (non-coprime `P, Q`)**: for `P = 3, Q = 3` (`¬ Nat.Coprime 3 3`), the
`1`-eigenspace of the confined `12 × 12` matrix `cwMatrixPQ 3 3` has dimension at least `2` via
disjointly supported eigenvectors on `[-3, -1]` and `[-1, 1]`. -/
theorem non_simple_cwMatrixPQ_three_three :
    2 ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ 3 3)) (1 : ℂ)) := by
  have hP3 : Odd (3 : ℤ) := ⟨1, by ring⟩
  have hQ3 : (0 : ℕ) < 3 := by omega
  have hrat : ((3 : ℤ) : ℝ) / (4 * ((3 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  obtain ⟨hm2, hm1, h0, h1, h2⟩ := threeThree_angles
  have hcheck : ∀ v : CWIndex 3 → ℂ,
      (v = threeThreeEig0 ∨ v = threeThreeEig1) →
      v ∈ Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ 3 3)) (1 : ℂ) := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff, one_smul]
    ext i
    rw [Matrix.toLin'_apply, cwMatrixPQ_mulVec_apply hP3 hQ3, hrat]
    rcases i with ⟨⟨n, ξ⟩, ⟨⟨hlo, hhi⟩, hL, hR⟩⟩
    have hn : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    cases ξ <;> rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd (hL rfl) (by decide)
      | exact absurd (hR rfl) (by decide)
      | (dsimp only
         split_ifs
         all_goals
           first
           | contradiction
           | omega
           | (try rw [inhomLocalUnitary_LL, inhomLocalUnitary_LR]
              try rw [inhomLocalUnitary_RL, inhomLocalUnitary_RR]
              try rw [hm2]
              try rw [hm1]
              try rw [h0]
              try rw [h1]
              try rw [h2]
              rcases hv with rfl | rfl
              · simp
                norm_num [threeThreeEig0]
              · simp
                norm_num [threeThreeEig1]))
  let b : Fin 2 → CWIndex 3 → ℂ := ![threeThreeEig0, threeThreeEig1]
  have hlin : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hc0 := congrFun hc (cwR (-3) le_rfl (by omega))
    have hc1 := congrFun hc (cwL 0 (by omega) (by omega))
    simp [b, threeThreeEig0, threeThreeEig1] at hc0 hc1
    fin_cases i <;> assumption
  have hle : Submodule.span ℂ (Set.range b) ≤
      Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ 3 3)) (1 : ℂ) := by
    rw [Submodule.span_le]
    rintro v ⟨i, rfl⟩
    fin_cases i
    · exact hcheck threeThreeEig0 (Or.inl rfl)
    · exact hcheck threeThreeEig1 (Or.inr rfl)
  have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range b)) = 2 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  calc
    2 = Module.finrank ℂ (Submodule.span ℂ (Set.range b)) := hcard.symm
    _ ≤ Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (cwMatrixPQ 3 3)) (1 : ℂ)) :=
      Submodule.finrank_mono hle

end ScopeCounterexamples

end Papers.arxiv_1104_2010
