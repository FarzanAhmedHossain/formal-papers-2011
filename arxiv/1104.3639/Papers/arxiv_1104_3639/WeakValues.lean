module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Parks, J. E. Gray, "Variance Control
   in Weak Value Measurement Pointers", arXiv:1104.3639 (v1), https://arxiv.org/abs/1104.3639,
   DOI: https://doi.org/10.1103/PhysRevA.84.012116. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weak Values, Post-Selected Pointer States, and Jozsa's First-Order Mean Value Theorem

Formalizes Sections 2 and 3 (through `Eq. (3)` and `Eq. (4)`) of Parks and Gray, *Variance
Control in Weak Value Measurement Pointers* (`arXiv:1104.3639v1`, Phys. Rev. A 84, 012116 (2011))
under standard Lean axioms:

## Main declarations

1. **Weak values and $m$-th weak values**:
   `weakValue`, `nthWeakValue`, `weakValue_eq_nthWeakValue_one`, `nthWeakValue_finset_eigenbasis`,
   `weakValue_finset_eigenbasis`, `nthWeakValue_hilbertBasis`, `weakValue_hilbertBasis`, and
   `exists_weakValue_outside_spectrum_pauliZ`.
2. **Normalized post-selected pointer expectation and variance**:
   `postSelectedExpectation`, `postSelectedVariance`,
   `postSelectedExpectation_eq_expectationValue_normalize`, and
   `postSelectedVariance_eq_expectation_sq_sub`.
3. **Post-selected pointer state expansions**:
   `hasDerivAt_postSelectedState`, `hasDerivAt_postSelectedState_of_generator`,
   `hasDerivAt_postSelectedState_weakValue`, `hasDerivAt_postSelectedState_eigenbasis`, and
   `taylorSum_postSelectedState_eigenbasis`.
4. **Jozsa's first-order mean value theorem and momentum specialization**:
   `neg_I_mul_inner_commutatorOp_eq_im`, `hasDerivAt_postSelectedExpectation`,
   `hasDerivAt_postSelectedExpectation_continuous`, `hasDerivAt_postSelectedExpectation_momentum`,
   and `hasDerivAt_postSelectedExpectation_momentum_continuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1104.3639v1`): Section 2
(`L200–295`, including `Eq. (1)` at `L269–273` and `Eq. (3)` at `L291–295`) and Section 3
(`Eq. (4)` at `L305–316`).
-/

public section

namespace Papers.arxiv_1104_3639

open scoped InnerProductSpace
open QuantumInformation

section WeakValues

private lemma pow_apply_eigenvec {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : E →ₗ[ℂ] E} {v : E} {μ : ℂ} (hv : A v = μ • v) :
    ∀ m : ℕ, (A ^ m) v = μ ^ m • v
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, mul_apply_eq_comp, hv, map_smul, pow_apply_eigenvec hv m, smul_smul,
        pow_succ']

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak value $A_w = \langle \psi_f | A | \psi_i \rangle / \langle \psi_f | \psi_i \rangle$
of a linear operator $A : H \to_{\mathbb{C}} H$ with respect to pre-selected state $\psi_i$ and
post-selected state $\psi_f$ (Eq. (1)). -/
noncomputable def weakValue (A : H →ₗ[ℂ] H) (ψᵢ ψ_f : H) : ℂ :=
  ⟪ψ_f, A ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ

/-- Function-level definitional expansion of `weakValue`. -/
lemma weakValue_def :
    (weakValue : (H →ₗ[ℂ] H) → H → H → ℂ) =
      fun A ψᵢ ψ_f ↦ ⟪ψ_f, A ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ := by
  rfl

/-- Evaluation lemma for `weakValue`. -/
@[simp, grind =]
lemma weakValue_apply (A : H →ₗ[ℂ] H) (ψᵢ ψ_f : H) :
    weakValue A ψᵢ ψ_f = ⟪ψ_f, A ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ := by
  rfl

/-- The $m$-th weak value
$(A^m)_w = \langle \psi_f | A^m | \psi_i \rangle / \langle \psi_f | \psi_i \rangle$
of a linear operator $A : H \to_{\mathbb{C}} H$ with respect to pre-selected state $\psi_i$ and
post-selected state $\psi_f$. -/
noncomputable def nthWeakValue (A : H →ₗ[ℂ] H) (m : ℕ) (ψᵢ ψ_f : H) : ℂ :=
  ⟪ψ_f, (A ^ m) ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ

/-- Function-level definitional expansion of `nthWeakValue`. -/
lemma nthWeakValue_def :
    (nthWeakValue : (H →ₗ[ℂ] H) → ℕ → H → H → ℂ) =
      fun A m ψᵢ ψ_f ↦ ⟪ψ_f, (A ^ m) ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ := by
  rfl

/-- Evaluation lemma for `nthWeakValue`. -/
@[simp, grind =]
lemma nthWeakValue_apply (A : H →ₗ[ℂ] H) (m : ℕ) (ψᵢ ψ_f : H) :
    nthWeakValue A m ψᵢ ψ_f = ⟪ψ_f, (A ^ m) ψᵢ⟫_ℂ / ⟪ψ_f, ψᵢ⟫_ℂ := by
  rfl

/-- The weak value $A_w$ coincides with the first-order weak value $(A^1)_w$. -/
lemma weakValue_eq_nthWeakValue_one (A : H →ₗ[ℂ] H) (ψᵢ ψ_f : H) :
    weakValue A ψᵢ ψ_f = nthWeakValue A 1 ψᵢ ψ_f := by
  simp [weakValue_apply, nthWeakValue_apply]

/-- For non-orthogonal pre- and post-selected states, the zeroth weak value equals $1$. -/
lemma nthWeakValue_zero (A : H →ₗ[ℂ] H) {ψᵢ ψ_f : H} (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) :
    nthWeakValue A 0 ψᵢ ψ_f = 1 := by
  rw [nthWeakValue_apply, pow_zero, one_apply_eq_self, div_self h_overlap]

/-- For non-orthogonal pre- and post-selected states, the weak value of the identity operator
equals $1$. -/
lemma weakValue_id {ψᵢ ψ_f : H} (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) :
    weakValue (LinearMap.id : H →ₗ[ℂ] H) ψᵢ ψ_f = 1 := by
  rw [weakValue_apply, LinearMap.id_apply, div_self h_overlap]

/-- Weak values are additive in the observable operator. -/
lemma weakValue_add (A B : H →ₗ[ℂ] H) (ψᵢ ψ_f : H) :
    weakValue (A + B) ψᵢ ψ_f = weakValue A ψᵢ ψ_f + weakValue B ψᵢ ψ_f := by
  simp only [weakValue_apply, LinearMap.add_apply, inner_add_right, add_div]

/-- Weak values are $\mathbb{C}$-homogeneous in the observable operator. -/
lemma weakValue_smul (c : ℂ) (A : H →ₗ[ℂ] H) (ψᵢ ψ_f : H) :
    weakValue (c • A) ψᵢ ψ_f = c * weakValue A ψᵢ ψ_f := by
  simp only [weakValue_apply, LinearMap.smul_apply, inner_smul_right, mul_div_assoc]

/-- When pre- and post-selection coincide on a normalized state, the weak value equals the
complex expectation value. -/
lemma weakValue_self (A : H →ₗ[ℂ] H) {ψ : H} (hψ : IsNormalizedState ψ) :
    weakValue A ψ ψ = complexExpectation A ψ := by
  rw [weakValue_apply, hψ.inner_self_eq_one, div_one, complexExpectation_apply]

private lemma pow_apply_finset_eigenbasis {J : Type*} {e : J → H} {A : H →ₗ[ℂ] H}
    {a : J → ℝ} {s : Finset J} (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j)
    (c : J → ℂ) (m : ℕ) :
    (A ^ m) (∑ j ∈ s, c j • e j) = ∑ j ∈ s, (c j * (a j : ℂ) ^ m) • e j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_smul, pow_apply_eigenvec (heig j hj) m, smul_smul]

/-- Finite orthonormal eigenbasis expansion for the $m$-th weak value $(A^m)_w$. -/
theorem nthWeakValue_finset_eigenbasis {J : Type*} {e : J → H} (he : Orthonormal ℂ e)
    {A : H →ₗ[ℂ] H} {a : J → ℝ} {s : Finset J}
    (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j) {c c' : J → ℂ} {ψᵢ ψ_f : H}
    (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j) (hψf : ψ_f = ∑ j ∈ s, c' j • e j)
    (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) (m : ℕ) :
    nthWeakValue A m ψᵢ ψ_f =
      (∑ j ∈ s, star (c' j) * c j * (a j : ℂ) ^ m) / (∑ j ∈ s, star (c' j) * c j) := by
  have hden : ⟪ψ_f, ψᵢ⟫_ℂ = ∑ j ∈ s, star (c' j) * c j := by
    rw [hψf, hψᵢ, he.inner_sum c' c s]
    simp_rw [starRingEnd_apply]
  have hnum : ⟪ψ_f, (A ^ m) ψᵢ⟫_ℂ = ∑ j ∈ s, star (c' j) * c j * (a j : ℂ) ^ m := by
    rw [hψf, hψᵢ, pow_apply_finset_eigenbasis heig c m,
      he.inner_sum c' (fun j ↦ c j * (a j : ℂ) ^ m) s]
    simp_rw [starRingEnd_apply, mul_assoc]
  have hsum_ne : ∑ j ∈ s, star (c' j) * c j ≠ 0 := hden ▸ h_overlap
  rw [nthWeakValue_apply, div_eq_div_iff h_overlap hsum_ne, hnum, hden]

/-- Finite orthonormal eigenbasis expansion for the weak value $A_w$ (Eq. (1)). -/
theorem weakValue_finset_eigenbasis {J : Type*} {e : J → H} (he : Orthonormal ℂ e)
    {A : H →ₗ[ℂ] H} {a : J → ℝ} {s : Finset J}
    (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j) {c c' : J → ℂ} {ψᵢ ψ_f : H}
    (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j) (hψf : ψ_f = ∑ j ∈ s, c' j • e j)
    (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) :
    weakValue A ψᵢ ψ_f =
      (∑ j ∈ s, star (c' j) * c j * (a j : ℂ)) / (∑ j ∈ s, star (c' j) * c j) := by
  simpa [weakValue_eq_nthWeakValue_one] using
    nthWeakValue_finset_eigenbasis he heig hψᵢ hψf h_overlap 1

private lemma clm_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : ∀ (m : ℕ) (x : E), ((A : E →ₗ[ℂ] E) ^ m) x = (A ^ m) x
  | 0, _ => rfl
  | m + 1, x => by
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      exact clm_pow_apply A m (A x)

private lemma clm_pow_eigenvec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {v : E} {μ : ℂ} (hv : A v = μ • v) (m : ℕ) :
    (A ^ m) v = μ ^ m • v := by
  rw [← clm_pow_apply A m v]
  exact pow_apply_eigenvec (A := (A : E →ₗ[ℂ] E)) (show (A : E →ₗ[ℂ] E) v = μ • v from hv) m

/-- Countable or arbitrary Hilbert-basis eigenexpansion for the $m$-th weak value $(A^m)_w$
of a bounded linear operator $A : H \to_L H$. -/
theorem nthWeakValue_hilbertBasis {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis J ℂ E) {A : E →L[ℂ] E} {a : J → ℝ}
    (heig : ∀ j : J, A (b j) = (a j : ℂ) • b j) {ψᵢ ψ_f : E}
    (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) (m : ℕ) :
    nthWeakValue (A : E →ₗ[ℂ] E) m ψᵢ ψ_f =
      (∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j * (a j : ℂ) ^ m) /
        (∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j) := by
  have hsum_num : HasSum (fun j ↦ star (b.repr ψ_f j) * b.repr ψᵢ j * (a j : ℂ) ^ m)
      ⟪ψ_f, (A ^ m) ψᵢ⟫_ℂ := by
    have h1 := ((b.hasSum_repr ψᵢ).mapL (A ^ m)).mapL (innerSL ℂ ψ_f)
    rw [innerSL_apply_apply] at h1
    convert h1 using 1
    ext j
    rw [innerSL_apply_apply, map_smul, clm_pow_eigenvec (heig j) m, smul_smul, inner_smul_right,
      b.repr_apply_apply ψ_f j, ← starRingEnd_apply, inner_conj_symm]
    ring
  have hnum : ⟪ψ_f, ((A : E →ₗ[ℂ] E) ^ m) ψᵢ⟫_ℂ =
      ∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j * (a j : ℂ) ^ m := by
    rw [clm_pow_apply A m ψᵢ, hsum_num.tsum_eq]
  have hden : ⟪ψ_f, ψᵢ⟫_ℂ = ∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j := by
    rw [← b.tsum_inner_mul_inner ψ_f ψᵢ]
    refine tsum_congr fun j ↦ ?_
    rw [b.repr_apply_apply ψ_f j, b.repr_apply_apply ψᵢ j, ← starRingEnd_apply,
      inner_conj_symm]
  have hsum_ne : ∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j ≠ 0 := hden ▸ h_overlap
  rw [nthWeakValue_apply, div_eq_div_iff h_overlap hsum_ne, hnum, hden]

/-- Hilbert-basis eigenexpansion for the weak value $A_w$ of a bounded linear operator. -/
theorem weakValue_hilbertBasis {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis J ℂ E) {A : E →L[ℂ] E} {a : J → ℝ}
    (heig : ∀ j : J, A (b j) = (a j : ℂ) • b j) {ψᵢ ψ_f : E}
    (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0) :
    weakValue (A : E →ₗ[ℂ] E) ψᵢ ψ_f =
      (∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j * (a j : ℂ)) /
        (∑' j, star (b.repr ψ_f j) * b.repr ψᵢ j) := by
  simpa [weakValue_eq_nthWeakValue_one] using
    nthWeakValue_hilbertBasis b heig h_overlap 1

private lemma pauliZOp_ket_eigenvalue (b : Bool) :
    pauliZOp (0 : Fin 1) (ket (fun _ : Fin 1 ↦ b)) =
      (bitSpin b : ℂ) • ket (fun _ : Fin 1 ↦ b) := by
  ext y
  simp only [pauliZOp_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    simp
  · simp

/-- Super-spectral complex weak value witness: for the Pauli-$Z$ observable on `QubitSpace 1`
(whose eigenvalues lie in $\{-1, +1\}$) and any $R \in \mathbb{R}$, there exist normalized pre-
and post-selected states with nonzero overlap such that $|\mathrm{Re} A_w| > R$ and
$\mathrm{Im} A_w \neq 0$. -/
theorem exists_weakValue_outside_spectrum_pauliZ (R : ℝ) :
    ∃ ψᵢ ψ_f : QubitSpace 1,
      IsNormalizedState ψᵢ ∧ IsNormalizedState ψ_f ∧ ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0 ∧
        R < |(weakValue (pauliZOp (0 : Fin 1)) ψᵢ ψ_f).re| ∧
          (weakValue (pauliZOp (0 : Fin 1)) ψᵢ ψ_f).im ≠ 0 := by
  let x₀ : Fin 1 → Bool := fun _ ↦ false
  let x₁ : Fin 1 → Bool := fun _ ↦ true
  let M : ℝ := |R| + 1
  let w : ℂ := (M : ℂ) + Complex.I
  let u : ℂ := 1 + w
  let v : ℂ := 1 - w
  let r : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
  have hr2_pos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hu : u.im = 1 := by simp [u, w]
    have hupos : 0 < ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hu]
      nlinarith [sq_nonneg u.re]
    linarith [sq_nonneg ‖v‖]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq : r ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt hr2_pos.le
  let c0 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let d0 : ℂ := star u / (r : ℂ)
  let d1 : ℂ := star v / (r : ℂ)
  let ψᵢ : QubitSpace 1 := c0 • ket x₀ + c0 • ket x₁
  let ψ_f : QubitSpace 1 := d0 • ket x₀ + d1 • ket x₁
  have hxne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrFun h 0
    simp [x₀, x₁] at h0
  have h00 : ⟪ket x₀, ket x₀⟫_ℂ = 1 := by simp only [inner_ket_left, ket_apply, ↓reduceIte]
  have h11 : ⟪ket x₁, ket x₁⟫_ℂ = 1 := by simp only [inner_ket_left, ket_apply, ↓reduceIte]
  have h01 : ⟪ket x₀, ket x₁⟫_ℂ = 0 := by
    rw [inner_ket_left, ket_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hxne
  have h10 : ⟪ket x₁, ket x₀⟫_ℂ = 0 := by
    rw [inner_ket_left, ket_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxne
  have hpair : ∀ (a₀ a₁ b₀ b₁ : ℂ),
      ⟪a₀ • ket x₀ + a₁ • ket x₁, b₀ • ket x₀ + b₁ • ket x₁⟫_ℂ =
        star a₀ * b₀ + star a₁ * b₁ := by
    intro a₀ a₁ b₀ b₁
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add, starRingEnd_apply]
    ring
  have hstard0 : star d0 = u / (r : ℂ) := by simp [d0]
  have hstard1 : star d1 = v / (r : ℂ) := by simp [d1]
  have hψᵢ : IsNormalizedState ψᵢ := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    change ⟪c0 • ket x₀ + c0 • ket x₁, c0 • ket x₀ + c0 • ket x₁⟫_ℂ = 1
    rw [hpair]
    have hc0_star : star c0 = c0 := by simp [c0]
    have hsq : c0 * c0 = (1 / 2 : ℂ) := by
      dsimp [c0]
      rw [← Complex.ofReal_mul]
      have hr : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [hr, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hc0_star, hsq]
    norm_num
  have hψf : IsNormalizedState ψ_f := by
    rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
    change ⟪d0 • ket x₀ + d1 • ket x₁, d0 • ket x₀ + d1 • ket x₁⟫_ℂ = 1
    rw [hpair, hstard0, hstard1]
    have hu_sq : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hv_sq : v * star v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc (u / (r : ℂ)) * (star u / (r : ℂ)) + (v / (r : ℂ)) * (star v / (r : ℂ))
      _ = (u * star u + v * star v) / ((r : ℂ) ^ 2) := by ring
      _ = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) / ((r ^ 2 : ℝ) : ℂ) := by
            rw [hu_sq, hv_sq, ← Complex.ofReal_add, ← Complex.ofReal_pow]
      _ = 1 := by
            rw [hr_sq, div_self]
            exact Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hover : ⟪ψ_f, ψᵢ⟫_ℂ = 2 * c0 / (r : ℂ) := by
    change ⟪d0 • ket x₀ + d1 • ket x₁, c0 • ket x₀ + c0 • ket x₁⟫_ℂ = 2 * c0 / (r : ℂ)
    rw [hpair, hstard0, hstard1]
    have huv : u + v = 2 := by simp [u, v]; ring
    calc (u / (r : ℂ)) * c0 + (v / (r : ℂ)) * c0
      _ = (u + v) * c0 / (r : ℂ) := by ring
      _ = 2 * c0 / (r : ℂ) := by rw [huv]
  have hc0_ne : c0 ≠ 0 := by
    simp only [c0, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
    positivity
  have hover_ne : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0 := by
    rw [hover]
    exact div_ne_zero (mul_ne_zero two_ne_zero hc0_ne) hr_ne
  have hZ : pauliZOp (0 : Fin 1) ψᵢ = c0 • ket x₀ + (-c0) • ket x₁ := by
    change pauliZOp (0 : Fin 1) (c0 • ket x₀ + c0 • ket x₁) = c0 • ket x₀ + (-c0) • ket x₁
    rw [map_add, map_smul, map_smul, pauliZOp_ket_eigenvalue false,
      pauliZOp_ket_eigenvalue true]
    simp [x₀, x₁]
  have hnum : ⟪ψ_f, pauliZOp (0 : Fin 1) ψᵢ⟫_ℂ = 2 * w * c0 / (r : ℂ) := by
    rw [hZ]
    change ⟪d0 • ket x₀ + d1 • ket x₁, c0 • ket x₀ + (-c0) • ket x₁⟫_ℂ = 2 * w * c0 / (r : ℂ)
    rw [hpair, hstard0, hstard1]
    have huv : u - v = 2 * w := by simp [u, v]; ring
    calc (u / (r : ℂ)) * c0 + (v / (r : ℂ)) * (-c0)
      _ = (u - v) * c0 / (r : ℂ) := by ring
      _ = 2 * w * c0 / (r : ℂ) := by rw [huv]
  have hwv : weakValue (pauliZOp (0 : Fin 1)) ψᵢ ψ_f = w := by
    rw [weakValue_apply, hnum, hover]
    field_simp [hc0_ne, hr_ne]
  refine ⟨ψᵢ, ψ_f, hψᵢ, hψf, hover_ne, ?_, ?_⟩
  · rw [hwv]
    have hre : w.re = M := by simp [w]
    rw [hre, abs_of_pos (by positivity [M])]
    linarith [le_abs_self R]
  · rw [hwv]
    simp [w]

end WeakValues

section PostSelectedStats

/-- The normalized post-selected expectation value
$\langle \Psi | M | \Psi \rangle / \langle \Psi | \Psi \rangle$ of an observable $M$ in a
possibly unnormalized post-selected pointer state $\Psi$. -/
noncomputable def postSelectedExpectation {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) (Ψ : H) : ℝ :=
  expectationValue M Ψ / ‖Ψ‖ ^ 2

/-- Function-level definitional expansion of `postSelectedExpectation`. -/
lemma postSelectedExpectation_def {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    (postSelectedExpectation : (H →ₗ[ℂ] H) → H → ℝ) =
      fun M Ψ ↦ expectationValue M Ψ / ‖Ψ‖ ^ 2 := by
  rfl

/-- Evaluation lemma for `postSelectedExpectation`. -/
@[simp, grind =]
lemma postSelectedExpectation_apply {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) (Ψ : H) :
    postSelectedExpectation M Ψ = expectationValue M Ψ / ‖Ψ‖ ^ 2 := by
  rfl

/-- The normalized post-selected variance
$\Delta_\Psi^2 M = \mathrm{Var}_{\|\Psi\|^{-1}\Psi}(M)$ of an observable $M$ in a
possibly unnormalized post-selected pointer state $\Psi$. -/
noncomputable def postSelectedVariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) (Ψ : H) : ℝ :=
  variance M (‖Ψ‖⁻¹ • Ψ)

/-- Function-level definitional expansion of `postSelectedVariance`. -/
lemma postSelectedVariance_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    (postSelectedVariance : (H →ₗ[ℂ] H) → H → ℝ) =
      fun M Ψ ↦ variance M (‖Ψ‖⁻¹ • Ψ) := by
  rfl

/-- Evaluation lemma for `postSelectedVariance`. -/
@[simp, grind =]
lemma postSelectedVariance_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) (Ψ : H) :
    postSelectedVariance M Ψ = variance M (‖Ψ‖⁻¹ • Ψ) := by
  rfl

/-- For a normalized state $\Psi$, `postSelectedExpectation` coincides with
`QuantumInformation.expectationValue`. -/
lemma postSelectedExpectation_of_isNormalizedState {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) {Ψ : H} (hΨ : IsNormalizedState Ψ) :
    postSelectedExpectation M Ψ = expectationValue M Ψ := by
  rw [postSelectedExpectation_apply, hΨ.norm_sq_eq_one, div_one]

/-- For a normalized state $\Psi$, `postSelectedVariance` coincides with
`QuantumInformation.variance`. -/
lemma postSelectedVariance_of_isNormalizedState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) {Ψ : H} (hΨ : IsNormalizedState Ψ) :
    postSelectedVariance M Ψ = variance M Ψ := by
  rw [postSelectedVariance_apply, hΨ.norm_eq_one, inv_one, one_smul]

/-- Post-selected variance is always non-negative. -/
lemma postSelectedVariance_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) (Ψ : H) :
    0 ≤ postSelectedVariance M Ψ := by
  rw [postSelectedVariance_apply]
  exact variance_nonneg M _

/-- For any nonzero vector $\Psi$, `postSelectedExpectation M Ψ` equals the expectation value
of $M$ in the normalized state $\|\Psi\|^{-1} \Psi$. -/
theorem postSelectedExpectation_eq_expectationValue_normalize {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) {Ψ : H} (hΨ : Ψ ≠ 0) :
    postSelectedExpectation M Ψ = expectationValue M (‖Ψ‖⁻¹ • Ψ) := by
  have hnorm : ‖Ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hΨ
  rw [postSelectedExpectation_apply, expectationValue_apply, expectationValue_apply,
    ← Complex.coe_smul, LinearMap.map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  field_simp [hnorm]

/-- Rescaling a state vector by a nonzero complex scalar $c \neq 0$ leaves
`postSelectedExpectation` invariant. -/
lemma postSelectedExpectation_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →ₗ[ℂ] H) {c : ℂ} (hc : c ≠ 0) (Ψ : H) :
    postSelectedExpectation M (c • Ψ) = postSelectedExpectation M Ψ := by
  have hcnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [postSelectedExpectation_apply, postSelectedExpectation_apply, expectationValue_apply,
    expectationValue_apply, LinearMap.map_smul, inner_smul_left, inner_smul_right, norm_smul,
    mul_pow, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  by_cases hΨ : ‖Ψ‖ = 0
  · simp [hΨ]
  · field_simp [hcnorm, hΨ]

/-- Uncentered second-moment identity for the normalized post-selected variance of a symmetric
observable $M$ in any nonzero state $\Psi$:
$\Delta_\Psi^2 M = \langle M^2 \rangle_\Psi^{\mathrm{norm}} -
(\langle M \rangle_\Psi^{\mathrm{norm}})^2$. -/
theorem postSelectedVariance_eq_expectation_sq_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : H →ₗ[ℂ] H} (hM : M.IsSymmetric) {Ψ : H} (hΨ : Ψ ≠ 0) :
    postSelectedVariance M Ψ =
      postSelectedExpectation (M ∘ₗ M) Ψ - postSelectedExpectation M Ψ ^ 2 := by
  have hnorm : IsNormalizedState (‖Ψ‖⁻¹ • Ψ) := isNormalizedState_smul_inv_norm hΨ
  rw [postSelectedVariance_apply, hnorm.variance_eq_expectationValue_comp_self_sub_sq hM,
    ← postSelectedExpectation_eq_expectationValue_normalize (M ∘ₗ M) hΨ,
    ← postSelectedExpectation_eq_expectationValue_normalize M hΨ]

end PostSelectedStats

section PostSelectedStateExpansion

/-- Chain-rule specialization for a one-parameter pointer evolution/translation family
$S : \mathbb{R} \to H_P \to H_P$ with generator $-\frac{i}{\hbar}\widehat{p}$:
differentiability of $t \mapsto S(t)\phi$ at $t = 0$ implies differentiability of
$\gamma \mapsto S(\gamma a_j)\phi$ at $\gamma = 0$. -/
lemma hasDerivAt_postSelectedState_of_generator {H_P : Type*} [NormedAddCommGroup H_P]
    [NormedSpace ℂ H_P] {φ : H_P} {p : H_P →ₗ[ℂ] H_P} {ħ : ℝ} {S : ℝ → H_P → H_P}
    (hS : HasDerivAt (fun t ↦ S t φ) ((-Complex.I / (ħ : ℂ)) • p φ) 0) (a : ℝ) :
    HasDerivAt (fun γ ↦ S (γ * a) φ) ((-Complex.I / (ħ : ℂ) * (a : ℂ)) • p φ) 0 := by
  have hlin : HasDerivAt (fun γ : ℝ ↦ γ * a) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have hcomp := hS.scomp_of_eq (0 : ℝ) hlin (zero_mul a).symm
  have hsmul : a • ((-Complex.I / (ħ : ℂ)) • p φ) = (-Complex.I / (ħ : ℂ) * (a : ℂ)) • p φ := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  rw [hsmul] at hcomp
  exact hcomp

/-- First-order expansion of the post-selected pointer state
$|\Psi(\gamma)\rangle = \sum_{j \in s} c_j^{\prime *} c_j S(\gamma a_j)|\phi\rangle$
at $\gamma = 0$ (Sec. 2). -/
theorem hasDerivAt_postSelectedState {H_P J : Type*} [NormedAddCommGroup H_P]
    [InnerProductSpace ℂ H_P] (s : Finset J) (c c' : J → ℂ) (a : J → ℝ)
    (φ : H_P) (p : H_P →ₗ[ℂ] H_P) (ħ : ℝ) (hħ : ħ ≠ 0) (S : ℝ → H_P → H_P)
    (hS0 : S 0 φ = φ)
    (hSderiv : ∀ j ∈ s,
      HasDerivAt (fun γ ↦ S (γ * a j) φ) ((-Complex.I / (ħ : ℂ) * (a j : ℂ)) • p φ) 0) :
    (∑ j ∈ s, (star (c' j) * c j) • S (0 * a j) φ) = (∑ j ∈ s, star (c' j) * c j) • φ ∧
      HasDerivAt (fun γ ↦ ∑ j ∈ s, (star (c' j) * c j) • S (γ * a j) φ)
        ((-Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ))) • p φ) 0 := by
  refine ⟨?_, ?_⟩
  · simp only [zero_mul, hS0, ← Finset.sum_smul]
  · have hs : HasDerivAt (∑ j ∈ s, (star (c' j) * c j) • fun γ ↦ S (γ * a j) φ)
        (∑ j ∈ s, (star (c' j) * c j) • ((-Complex.I / (ħ : ℂ) * (a j : ℂ)) • p φ)) 0 :=
      HasDerivAt.sum fun j hj ↦ (hSderiv j hj).const_smul (star (c' j) * c j)
    have hfn : (∑ j ∈ s, (star (c' j) * c j) • fun γ ↦ S (γ * a j) φ) =
        fun γ ↦ ∑ j ∈ s, (star (c' j) * c j) • S (γ * a j) φ := by
      ext γ
      simp
    rw [hfn] at hs
    convert hs using 1
    simp only [smul_smul, ← Finset.sum_smul]
    refine congrArg (· • p φ) ?_
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
    have hrhs : -Complex.I / (ħ : ℂ) * (∑ j ∈ s, star (c' j) * c j * (a j : ℂ)) =
        (-Complex.I * ∑ j ∈ s, star (c' j) * c j * (a j : ℂ)) / (ħ : ℂ) := by
      ring
    rw [hrhs, div_eq_iff hħc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hħc]

/-- Weak-value factorization of the first-order derivative of the post-selected pointer state
when $z = \sum_{j \in s} c_j^{\prime *} c_j \neq 0$ and
$A_w = z^{-1}\sum_{j \in s} c_j^{\prime *} c_j a_j$. -/
theorem hasDerivAt_postSelectedState_weakValue {H_P J : Type*} [NormedAddCommGroup H_P]
    [InnerProductSpace ℂ H_P] (s : Finset J) (c c' : J → ℂ) (a : J → ℝ)
    (φ : H_P) (p : H_P →ₗ[ℂ] H_P) (ħ : ℝ) (hħ : ħ ≠ 0) (S : ℝ → H_P → H_P)
    (hS0 : S 0 φ = φ)
    (hSderiv : ∀ j ∈ s,
      HasDerivAt (fun γ ↦ S (γ * a j) φ) ((-Complex.I / (ħ : ℂ) * (a j : ℂ)) • p φ) 0)
    (hz : ∑ j ∈ s, star (c' j) * c j ≠ 0) :
    let z := ∑ j ∈ s, star (c' j) * c j
    let A_w := (∑ j ∈ s, star (c' j) * c j * (a j : ℂ)) / z
    (∑ j ∈ s, (star (c' j) * c j) • S (0 * a j) φ) = z • φ ∧
      HasDerivAt (fun γ ↦ ∑ j ∈ s, (star (c' j) * c j) • S (γ * a j) φ)
        ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0 := by
  intro z A_w
  obtain ⟨h0, hderiv⟩ := hasDerivAt_postSelectedState s c c' a φ p ħ hħ S hS0 hSderiv
  refine ⟨h0, ?_⟩
  have hfac : z * A_w = ∑ j ∈ s, star (c' j) * c j * (a j : ℂ) := mul_div_cancel₀ _ hz
  simpa only [mul_assoc, hfac] using hderiv

/-- Combined system-pointer first-order expansion: given an orthonormal eigenbasis family for a
system observable $A$ with non-orthogonal pre/post-selected states $\psi_i, \psi_f$, the
post-selected pointer state satisfies $\Psi(0) = \langle \psi_f | \psi_i \rangle \phi$ and
$\Psi'(0) = -\frac{i}{\hbar}\langle \psi_f | \psi_i \rangle A_w\,\widehat{p}\phi$. -/
theorem hasDerivAt_postSelectedState_eigenbasis {H_S H_P J : Type*}
    [SeminormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    [NormedAddCommGroup H_P] [InnerProductSpace ℂ H_P]
    {e : J → H_S} (he : Orthonormal ℂ e) {A : H_S →ₗ[ℂ] H_S} {a : J → ℝ}
    (s : Finset J) (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j)
    {c c' : J → ℂ} {ψᵢ ψ_f : H_S} (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j)
    (hψf : ψ_f = ∑ j ∈ s, c' j • e j) (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0)
    (φ : H_P) (p : H_P →ₗ[ℂ] H_P) (ħ : ℝ) (hħ : ħ ≠ 0) (S : ℝ → H_P → H_P)
    (hS0 : S 0 φ = φ)
    (hS : HasDerivAt (fun t ↦ S t φ) ((-Complex.I / (ħ : ℂ)) • p φ) 0) :
    (∑ j ∈ s, (star (c' j) * c j) • S (0 * a j) φ) = ⟪ψ_f, ψᵢ⟫_ℂ • φ ∧
      HasDerivAt (fun γ ↦ ∑ j ∈ s, (star (c' j) * c j) • S (γ * a j) φ)
        ((-Complex.I / (ħ : ℂ) * ⟪ψ_f, ψᵢ⟫_ℂ * weakValue A ψᵢ ψ_f) • p φ) 0 := by
  have hden : ⟪ψ_f, ψᵢ⟫_ℂ = ∑ j ∈ s, star (c' j) * c j := by
    rw [hψf, hψᵢ, he.inner_sum c' c s]
    simp_rw [starRingEnd_apply]
  have hz : ∑ j ∈ s, star (c' j) * c j ≠ 0 := hden ▸ h_overlap
  have hw := weakValue_finset_eigenbasis he heig hψᵢ hψf h_overlap
  have hSderiv : ∀ j ∈ s,
      HasDerivAt (fun γ ↦ S (γ * a j) φ) ((-Complex.I / (ħ : ℂ) * (a j : ℂ)) • p φ) 0 :=
    fun j _ ↦ hasDerivAt_postSelectedState_of_generator hS (a j)
  obtain ⟨h0, hd⟩ := hasDerivAt_postSelectedState_weakValue s c c' a φ p ħ hħ S hS0 hSderiv hz
  rw [← hw] at hd
  rw [← hden] at h0 hd
  exact ⟨h0, hd⟩

/-- Finite-order Taylor expansion factorization of the post-selected pointer state (`Sec. 2`,
`L218–245`): for any $N \ge 2$ and linear operator $p : H_P \to_{\mathbb{C}} H_P$,
$$\sum_{j \in s} c_j'^* c_j \sum_{m=0}^N \frac{(-i\gamma a_j/\hbar)^m}{m!} p^m \phi =
  \langle \psi_f | \psi_i \rangle \left(\phi - \frac{i\gamma}{\hbar} A_w p\phi +
    \sum_{m=2}^N \frac{(-i\gamma/\hbar)^m}{m!} (A^m)_w p^m \phi\right).$$ -/
theorem taylorSum_postSelectedState_eigenbasis {H_S H_P J : Type*}
    [SeminormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    [AddCommGroup H_P] [Module ℂ H_P]
    {e : J → H_S} (he : Orthonormal ℂ e) {A : H_S →ₗ[ℂ] H_S} {a : J → ℝ}
    (s : Finset J) (heig : ∀ j ∈ s, A (e j) = (a j : ℂ) • e j)
    {c c' : J → ℂ} {ψᵢ ψ_f : H_S} (hψᵢ : ψᵢ = ∑ j ∈ s, c j • e j)
    (hψf : ψ_f = ∑ j ∈ s, c' j • e j) (h_overlap : ⟪ψ_f, ψᵢ⟫_ℂ ≠ 0)
    (φ : H_P) (p : H_P →ₗ[ℂ] H_P) (γ ħ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ j ∈ s, (star (c' j) * c j) •
        (∑ m ∈ Finset.range (N + 1),
          ((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) •
            (p ^ m) φ) =
      ⟪ψ_f, ψᵢ⟫_ℂ •
        (φ - (Complex.I * (γ : ℂ) / (ħ : ℂ) * weakValue A ψᵢ ψ_f) • p φ +
          ∑ m ∈ Finset.Ico 2 (N + 1),
            (((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) *
              nthWeakValue A m ψᵢ ψ_f) • (p ^ m) φ) := by
  have hden : ⟪ψ_f, ψᵢ⟫_ℂ = ∑ j ∈ s, star (c' j) * c j := by
    rw [hψf, hψᵢ, he.inner_sum c' c s]
    simp_rw [starRingEnd_apply]
  have hsum_ne : ∑ j ∈ s, star (c' j) * c j ≠ 0 := hden ▸ h_overlap
  have hterm : ∀ m : ℕ,
      (∑ j ∈ s, (star (c' j) * c j) •
        (((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) • (p ^ m) φ)) =
        ⟪ψ_f, ψᵢ⟫_ℂ •
          ((((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) *
            nthWeakValue A m ψᵢ ψ_f) • (p ^ m) φ) := by
    intro m
    have hcoeff : ∀ j ∈ s,
        (star (c' j) * c j) •
          (((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) • (p ^ m) φ) =
          (star (c' j) * c j * (a j : ℂ) ^ m *
            ((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ))) • (p ^ m) φ := by
      intro j _
      rw [smul_smul]
      congr 1
      have hpow : (-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m =
          (-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m * (a j : ℂ) ^ m := by
        rw [mul_div_right_comm, mul_pow]
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_smul, ← Finset.sum_mul]
    have hweak := nthWeakValue_finset_eigenbasis he heig hψᵢ hψf h_overlap m
    have hm_eq : ∑ j ∈ s, star (c' j) * c j * (a j : ℂ) ^ m =
        ⟪ψ_f, ψᵢ⟫_ℂ * nthWeakValue A m ψᵢ ψ_f := by
      rw [hweak, hden, mul_div_cancel₀ _ hsum_ne]
    rw [hm_eq, smul_smul]
    congr 1
    ring
  calc ∑ j ∈ s, (star (c' j) * c j) •
        (∑ m ∈ Finset.range (N + 1),
          ((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) •
            (p ^ m) φ)
    _ = ∑ j ∈ s, ∑ m ∈ Finset.range (N + 1), (star (c' j) * c j) •
          (((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) •
            (p ^ m) φ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum
    _ = ∑ m ∈ Finset.range (N + 1), ∑ j ∈ s, (star (c' j) * c j) •
          (((-Complex.I * (γ : ℂ) * (a j : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) •
            (p ^ m) φ) := Finset.sum_comm
    _ = ∑ m ∈ Finset.range (N + 1), ⟪ψ_f, ψᵢ⟫_ℂ •
          ((((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) *
            nthWeakValue A m ψᵢ ψ_f) • (p ^ m) φ) :=
          Finset.sum_congr rfl fun m _ ↦ hterm m
    _ = ⟪ψ_f, ψᵢ⟫_ℂ • ∑ m ∈ Finset.Ico 0 (N + 1),
          ((((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) *
            nthWeakValue A m ψᵢ ψ_f) • (p ^ m) φ) := by
          rw [← Finset.smul_sum, Finset.range_eq_Ico]
    _ = ⟪ψ_f, ψᵢ⟫_ℂ •
          (φ - (Complex.I * (γ : ℂ) / (ħ : ℂ) * weakValue A ψᵢ ψ_f) • p φ +
            ∑ m ∈ Finset.Ico 2 (N + 1),
              (((-Complex.I * (γ : ℂ) / (ħ : ℂ)) ^ m / (m.factorial : ℂ)) *
                nthWeakValue A m ψᵢ ψ_f) • (p ^ m) φ) := by
          congr 1
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N + 1),
            nthWeakValue_zero A h_overlap, ← weakValue_eq_nthWeakValue_one]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, one_smul,
            one_apply_eq_self, pow_one, Nat.factorial_one, neg_mul, neg_div, neg_smul,
            sub_eq_add_neg, add_assoc, Nat.reduceAdd]

end PostSelectedStateExpansion

section JozsaTheorem

/-- Algebraic equivalence between Jozsa's $-i \langle \phi, [M, p]\phi \rangle_{\mathbb{C}}$
term and the real scalar $\mathrm{Im}\langle \phi, [M, p]\phi \rangle_{\mathbb{C}}$ for
symmetric operators $M$ and $p$ (matching Eq. (4)). -/
lemma neg_I_mul_inner_commutatorOp_eq_im {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M p : H →ₗ[ℂ] H} (hM : M.IsSymmetric) (hp : p.IsSymmetric)
    (φ : H) :
    -Complex.I * ⟪φ, commutatorOp M p φ⟫_ℂ = ((⟪φ, commutatorOp M p φ⟫_ℂ).im : ℂ) := by
  have hre : (⟪φ, commutatorOp M p φ⟫_ℂ).re = 0 :=
    re_inner_commutatorOp_eq_zero hM hp φ
  apply Complex.ext
  · rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re]
    ring
  · rw [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_im, hre]
    ring

private lemma hasDerivAt_expectationValue {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : H} {T p : H →ₗ[ℂ] H}
    (hT : T.IsSymmetric) (hp : p.IsSymmetric) {ħ : ℝ} {z A_w : ℂ} {Ψ : ℝ → H}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hTderiv : HasDerivAt (fun γ ↦ T (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • T (p φ)) 0) :
    HasDerivAt (fun γ ↦ expectationValue T (Ψ γ))
      (‖z‖ ^ 2 * ((A_w.re / ħ) * (⟪φ, commutatorOp T p φ⟫_ℂ).im +
        (A_w.im / ħ) * expectationValue (anticommutatorOp T p) φ)) 0 := by
  let w : ℂ := -Complex.I / (ħ : ℂ) * z * A_w
  let α : ℂ := ⟪φ, T (p φ)⟫_ℂ
  have hinner : HasDerivAt (fun γ ↦ ⟪Ψ γ, T (Ψ γ)⟫_ℂ)
      (⟪Ψ 0, w • T (p φ)⟫_ℂ + ⟪w • p φ, T (Ψ 0)⟫_ℂ) 0 :=
    HasDerivAt.inner ℂ hΨderiv hTderiv
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinner
  have hfn : (Complex.reCLM ∘ fun γ ↦ ⟪Ψ γ, T (Ψ γ)⟫_ℂ) = fun γ ↦ expectationValue T (Ψ γ) := by
    ext γ
    simp [Complex.reCLM_apply, expectationValue_apply]
  rw [hfn] at hre
  convert hre using 1
  have hsymm : ⟪p φ, T φ⟫_ℂ = star α := by
    rw [← hT (p φ) φ, ← starRingEnd_apply, inner_conj_symm]
  have hderiv_eq : ⟪Ψ 0, w • T (p φ)⟫_ℂ + ⟪w • p φ, T (Ψ 0)⟫_ℂ =
      star z * w * α + star (star z * w * α) := by
    rw [hΨ0, LinearMap.map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, hsymm]
    simp only [starRingEnd_apply, star_mul', star_star]
    ring
  have hzw : star z * w = ((‖z‖ ^ 2 : ℝ) : ℂ) * (-Complex.I / (ħ : ℂ) * A_w) := by
    have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply, Complex.conj_mul', ← Complex.ofReal_pow]
    dsimp [w]
    calc star z * (-Complex.I / (ħ : ℂ) * z * A_w)
      _ = (star z * z) * (-Complex.I / (ħ : ℂ) * A_w) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (-Complex.I / (ħ : ℂ) * A_w) := by rw [hzz]
  have hpT : ⟪φ, p (T φ)⟫_ℂ = star α := by
    rw [← hp φ (T φ), hsymm]
  have hcomm_im : (⟪φ, commutatorOp T p φ⟫_ℂ).im = 2 * α.im := by
    simp only [commutatorOp_apply, inner_sub_right, hpT, Complex.sub_im, Complex.star_def,
      Complex.conj_im]
    ring
  have hanti_re : expectationValue (anticommutatorOp T p) φ = 2 * α.re := by
    simp only [expectationValue_apply, anticommutatorOp_apply, inner_add_right, hpT,
      Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hu_re : ((-Complex.I / (ħ : ℂ) * A_w) * α).re =
      (A_w.re / ħ) * α.im + (A_w.im / ħ) * α.re := by
    have hcoeff : -Complex.I / (ħ : ℂ) * A_w =
        ((A_w.im / ħ : ℝ) : ℂ) + ((-(A_w.re / ħ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [div_eq_mul_inv]
      · ring
      · ring
    rw [hcoeff]
    simp [Complex.add_re, Complex.mul_re]
    ring
  have hstar_re : (star (star z * w * α)).re = (star z * w * α).re := by
    simp only [Complex.star_def, Complex.conj_re]
  rw [Complex.reCLM_apply, hderiv_eq, Complex.add_re, hstar_re, hzw, mul_assoc,
    Complex.re_ofReal_mul, hu_re, hcomm_im, hanti_re]
  ring

/-- **Jozsa's First-Order Mean Value Theorem (`Eq. (4)`, Sec. 3)**:
for a normalized initial pointer state $\phi$, symmetric observables $M$ and $p$, nonzero $\hbar$
and overlap $z$, and a post-selected state family $\Psi(\gamma)$ with
$\Psi(0) = z\phi$, $\Psi'(0) = -\frac{i}{\hbar} z A_w \, p\phi$, and
$(M\Psi)'(0) = -\frac{i}{\hbar} z A_w \, M(p\phi)$, the normalized post-selected expectation
value $\gamma \mapsto \langle \Psi(\gamma) | M | \Psi(\gamma) \rangle / \|\Psi(\gamma)\|^2$
has derivative at $\gamma = 0$ equal to
$$\frac{\mathrm{Re} A_w}{\hbar} \mathrm{Im}\langle \phi, [M, p]\phi \rangle
  + \frac{\mathrm{Im} A_w}{\hbar}\bigl(\langle \{M, p\} \rangle_\phi
    - 2\langle M \rangle_\phi \langle p \rangle_\phi\bigr).$$ -/
theorem hasDerivAt_postSelectedExpectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : H} (hφ : IsNormalizedState φ)
    {M p : H →ₗ[ℂ] H} (hM : M.IsSymmetric) (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → H}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hMderiv : HasDerivAt (fun γ ↦ M (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • M (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedExpectation M (Ψ γ))
      ((A_w.re / ħ) * (⟪φ, commutatorOp M p φ⟫_ℂ).im +
        (A_w.im / ħ) * (expectationValue (anticommutatorOp M p) φ -
          2 * expectationValue M φ * expectationValue p φ)) 0 := by
  have hN := hasDerivAt_expectationValue hM hp hΨ0 hΨderiv hMderiv
  have hD0 : HasDerivAt (fun γ ↦ (LinearMap.id : H →ₗ[ℂ] H) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (LinearMap.id : H →ₗ[ℂ] H) (p φ)) 0 := by
    simpa only [LinearMap.id_apply] using hΨderiv
  have hD := hasDerivAt_expectationValue LinearMap.IsSymmetric.id hp hΨ0 hΨderiv hD0
  have hD_simp :
      ‖z‖ ^ 2 * ((A_w.re / ħ) * (⟪φ, commutatorOp (LinearMap.id : H →ₗ[ℂ] H) p φ⟫_ℂ).im +
        (A_w.im / ħ) * expectationValue (anticommutatorOp (LinearMap.id : H →ₗ[ℂ] H) p) φ) =
      ‖z‖ ^ 2 * ((A_w.im / ħ) * (2 * expectationValue p φ)) := by
    rw [commutatorOp_id_left, LinearMap.zero_apply, inner_zero_right, Complex.zero_im,
      anticommutatorOp_id_left, two_smul, expectationValue_add]
    ring
  rw [hD_simp] at hD
  have hN0 : expectationValue M (Ψ 0) = ‖z‖ ^ 2 * expectationValue M φ := by
    rw [hΨ0, expectationValue_apply, expectationValue_apply, LinearMap.map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hD0_val : expectationValue (LinearMap.id : H →ₗ[ℂ] H) (Ψ 0) = ‖z‖ ^ 2 := by
    rw [expectationValue_id, hΨ0, norm_smul, hφ.norm_eq_one, mul_one]
  have hznorm : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hdiv := hN.div hD (hD0_val ▸ hznorm)
  have hfn : ((fun γ ↦ expectationValue M (Ψ γ)) /
      (fun γ ↦ expectationValue (LinearMap.id : H →ₗ[ℂ] H) (Ψ γ))) =
      fun γ ↦ postSelectedExpectation M (Ψ γ) := by
    ext γ
    rw [Pi.div_apply, postSelectedExpectation_apply, expectationValue_id]
  rw [hfn] at hdiv
  convert hdiv using 1
  rw [hN0, hD0_val]
  field_simp [hznorm, hħ]
  ring

/-- Bounded-operator specialization of Jozsa's first-order mean value theorem (`Eq. (4)`),
discharging the differentiability of $\gamma \mapsto M(\Psi(\gamma))$ automatically from the
continuity of $M : H \to_L H$. -/
theorem hasDerivAt_postSelectedExpectation_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : H} (hφ : IsNormalizedState φ)
    {M : H →L[ℂ] H} (hM : (M : H →ₗ[ℂ] H).IsSymmetric)
    {p : H →ₗ[ℂ] H} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → H}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0) :
    HasDerivAt (fun γ ↦ postSelectedExpectation (M : H →ₗ[ℂ] H) (Ψ γ))
      ((A_w.re / ħ) * (⟪φ, commutatorOp (M : H →ₗ[ℂ] H) p φ⟫_ℂ).im +
        (A_w.im / ħ) * (expectationValue (anticommutatorOp (M : H →ₗ[ℂ] H) p) φ -
          2 * expectationValue (M : H →ₗ[ℂ] H) φ * expectationValue p φ)) 0 := by
  have hMderiv : HasDerivAt (fun γ ↦ (M : H →ₗ[ℂ] H) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (M : H →ₗ[ℂ] H) (p φ)) 0 := by
    have hcomp := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hΨderiv
    simpa [Function.comp_def, map_smul] using hcomp
  exact hasDerivAt_postSelectedExpectation hφ hM hp hħ hz hΨ0 hΨderiv hMderiv

/-- Momentum specialization of Jozsa's first-order mean value theorem (`Eq. (3)`): when
$M = p$, the first-order derivative of the normalized post-selected momentum expectation at
$\gamma = 0$ equals $\frac{2}{\hbar} \mathrm{Im} A_w \, \Delta_\phi^2 p$. -/
theorem hasDerivAt_postSelectedExpectation_momentum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {φ : H} (hφ : IsNormalizedState φ)
    {p : H →ₗ[ℂ] H} (hp : p.IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → H}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • p φ) 0)
    (hpderiv : HasDerivAt (fun γ ↦ p (Ψ γ)) ((-Complex.I / (ħ : ℂ) * z * A_w) • p (p φ)) 0) :
    HasDerivAt (fun γ ↦ postSelectedExpectation p (Ψ γ))
      ((2 / ħ) * A_w.im * variance p φ) 0 := by
  have hj := hasDerivAt_postSelectedExpectation hφ hp hp hħ hz hΨ0 hΨderiv hpderiv
  convert hj using 1
  rw [commutatorOp_self, LinearMap.zero_apply, inner_zero_right, Complex.zero_im, mul_zero,
    zero_add, anticommutatorOp_self, two_smul, expectationValue_add,
    hφ.variance_eq_expectationValue_comp_self_sub_sq hp]
  ring

/-- Bounded-operator momentum specialization of Jozsa's first-order mean value theorem
(`Eq. (3)`). -/
theorem hasDerivAt_postSelectedExpectation_momentum_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : H} (hφ : IsNormalizedState φ)
    {p : H →L[ℂ] H} (hp : (p : H →ₗ[ℂ] H).IsSymmetric)
    {ħ : ℝ} (hħ : ħ ≠ 0) {z A_w : ℂ} (hz : z ≠ 0) {Ψ : ℝ → H}
    (hΨ0 : Ψ 0 = z • φ)
    (hΨderiv : HasDerivAt Ψ ((-Complex.I / (ħ : ℂ) * z * A_w) • (p : H →ₗ[ℂ] H) φ) 0) :
    HasDerivAt (fun γ ↦ postSelectedExpectation (p : H →ₗ[ℂ] H) (Ψ γ))
      ((2 / ħ) * A_w.im * variance (p : H →ₗ[ℂ] H) φ) 0 := by
  have hpderiv : HasDerivAt (fun γ ↦ (p : H →ₗ[ℂ] H) (Ψ γ))
      ((-Complex.I / (ħ : ℂ) * z * A_w) • (p : H →ₗ[ℂ] H) ((p : H →ₗ[ℂ] H) φ)) 0 := by
    have hcomp := (p.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hΨderiv
    simpa [Function.comp_def, map_smul] using hcomp
  exact hasDerivAt_postSelectedExpectation_momentum hφ hp hħ hz hΨ0 hΨderiv hpderiv

end JozsaTheorem

end Papers.arxiv_1104_3639
