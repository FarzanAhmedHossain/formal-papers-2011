module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coarea Bilinear Form, Euclidean Parameter Space, and Cyclic Gram Realization

This module develops the algebraic, matrix-theoretic, and Euclidean foundations of the coarea
quadratic and bilinear forms on the support-vector parameter space `Fin n → ℝ` of `t`-convex
polygons in the Lorentzian plane, following François Fillastre,
*Polygons of the Lorentzian plane and spherical simplexes* (`arXiv:1111.3511v3`):

1. **Cyclic shifts & formal edge lengths**: `cyclicPrev`, `cyclicNext`,
   `formalEdgeLength`, `formalEdgeLengthLM`,
   `formalEdgeLength_const_pos`, `pos_of_forall_formalEdgeLength_pos`,
   and comparison with the printed formula `printedFormalEdgeLength`.
2. **Mixed-coarea, `coareaMatrix`, & positive definiteness**: `mixedCoarea`,
   `coarea`, `two_mul_mixedCoarea_single_left`,
   `mixedCoarea_comm`, `coareaMatrix` (diagonal, cyclic-neighbor,
   non-adjacent, and `n = 2` entries), `isStrictlyRowDiagDominant_coareaMatrix`, and
   `posDef_coareaMatrix`.
3. **Coarea Hilbert space & reversed Minkowski inequality**: `CoareaSpace` with inner
   product `mixedCoarea φ`, `CoareaSpace.toVec`,
   `CoareaSpace.toEuclideanSpace`, `mem_sphere_zero_one_coareaSpace_iff`,
   `mixedCoarea_sq_le_coarea_mul_coarea`, and
   `mixedCoarea_sq_eq_iff_exists_pos_smul`.
4. **Hyperbolic sine identity & cyclic Gram realization**:
   `sinh_add_mul_sinh_add_sub_sinh_mul_sinh` and
   `exists_angles_coareaMatrix_eq_diag_mul_gram`.

## Main declarations

- `cyclicPrev`, `cyclicNext`, `cyclicPrev_cyclicNext`,
  `cyclicNext_cyclicPrev`, `cyclicNext_ne_self`,
  `cyclicPrev_ne_self`, `cyclicPrev_ne_cyclicNext`,
  `cyclicPrev_fin_one`, `cyclicNext_fin_one`,
  `cyclicPrev_fin_two`, `cyclicNext_fin_two`.
- `formalEdgeLength`, `formalEdgeLengthLM`,
  `formalEdgeLength_fin_one`, `formalEdgeLength_const_pos`,
  `printedFormalEdgeLength`,
  `printedFormalEdgeLength_ne_formalEdgeLength`,
  `printedFormalEdgeLength_two_smul_ne`,
  `pos_of_forall_formalEdgeLength_pos`.
- `mixedCoarea`, `coarea`, `coarea_eq_half_sum`,
  `coarea_smul`, `coarea_fin_one`,
  `two_mul_mixedCoarea_single_left`, `mixedCoarea_comm`,
  `isSymm_mixedCoarea`, `coareaMatrix`,
  `mixedCoarea_eq_dotProduct_mulVec`, `isSymm_coareaMatrix`,
  `isHermitian_coareaMatrix`, `coareaMatrix_diag`,
  `coareaMatrix_diag_eq_sinh_add`, `coareaMatrix_cyclicPrev`,
  `coareaMatrix_cyclicNext`, `coareaMatrix_of_nonadj`,
  `coareaMatrix_fin_two_zero_one`, `coareaMatrix_fin_two_ne_printed`,
  `isStrictlyRowDiagDominant_coareaMatrix`, `posDef_coareaMatrix`,
  `coarea_nonneg`, `coarea_pos_of_ne_zero`,
  `coarea_eq_zero_iff`.
- `CoareaSpace`, `CoareaSpace.toVec`, `CoareaSpace.ofVec`,
  `CoareaSpace.toEuclideanSpace`, `finrank_coareaSpace`,
  `inner_coareaSpace_eq`, `norm_sq_coareaSpace_eq`,
  `norm_coareaSpace_eq`, `mem_sphere_zero_one_coareaSpace_iff`,
  `mixedCoarea_sq_le_coarea_mul_coarea`,
  `mixedCoarea_sq_eq_iff_exists_pos_smul`.
- `sinh_add_mul_sinh_add_sub_sinh_mul_sinh`,
  `exists_angles_coareaMatrix_eq_diag_mul_gram`.

## Source correspondence

- `polymink3b.tex` (`arXiv:1111.3511v3`), Sections 4–7:
  - Sections 4–5 (`\label{sec:coarea}`, Eq. `\label{li}`): `cyclicPrev`, `cyclicNext`,
    `formalEdgeLength`, `formalEdgeLengthLM`, `formalEdgeLength_fin_one`,
    `formalEdgeLength_const_pos`, `pos_of_forall_formalEdgeLength_pos`.
  - Section 5 (Eq. `\label{eq: mui}`, positive definiteness proposition, reversed Minkowski
    corollary, and acute orthoscheme angle realization): `mixedCoarea`, `coarea`,
    `coareaMatrix`, `isStrictlyRowDiagDominant_coareaMatrix`, `posDef_coareaMatrix`, `CoareaSpace`,
    `mixedCoarea_sq_le_coarea_mul_coarea`, `mixedCoarea_sq_eq_iff_exists_pos_smul`,
    `exists_angles_coareaMatrix_eq_diag_mul_gram`.
  - Section 7 (cone-angle computation, line 673): `sinh_add_mul_sinh_add_sub_sinh_mul_sinh`.

## Formalization notes

- Section 5, Equation (5) (`\label{li}`, lines 529–530, `arXiv:1111.3511v3`): the display prints an
  extra `h_i` before the second quotient, making `printedFormalEdgeLength` inhomogeneous and
  distinct from `formalEdgeLength` (`printedFormalEdgeLength_ne_formalEdgeLength`,
  `printedFormalEdgeLength_two_smul_ne`).
- Section 5, Equation (6) (`\label{eq: mui}`, lines 543–551, `arXiv:1111.3511v3`): for `n = 2`
  (within line 537's scope `n ≥ 2`), `k - 1` and `k + 1` coincide modulo `2`, so the off-diagonal
  entry is `-(1 / (2 sinh φ_0) + 1 / (2 sinh φ_1))` (`coareaMatrix_fin_two_zero_one`,
  `coareaMatrix_fin_two_ne_printed`), while the separate-branch display holds for `3 ≤ n`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1111_3511

/-! ### 1. Cyclic index shifts and formal edge lengths -/

section CyclicIndices

/-- Cyclic predecessor `i - 1 mod n` on `Fin n`, defined via `(finRotate n).symm`. -/
def cyclicPrev {n : ℕ} (i : Fin n) : Fin n := (finRotate n).symm i
/-- Definitional unfolding of `cyclicPrev`. -/
theorem cyclicPrev_def {n : ℕ} (i : Fin n) : cyclicPrev i = (finRotate n).symm i := by rfl

/-- Cyclic successor `i + 1 mod n` on `Fin n`, defined via `finRotate n`. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n := finRotate n i
/-- Definitional unfolding of `cyclicNext`. -/
theorem cyclicNext_def {n : ℕ} (i : Fin n) : cyclicNext i = finRotate n i := by rfl

/-- `cyclicPrev` is a left inverse of `cyclicNext`. -/
@[simp, grind =] theorem cyclicPrev_cyclicNext {n : ℕ} (i : Fin n) :
    cyclicPrev (cyclicNext i) = i := (finRotate n).symm_apply_apply i
/-- `cyclicNext` is a left inverse of `cyclicPrev`. -/
@[simp, grind =] theorem cyclicNext_cyclicPrev {n : ℕ} (i : Fin n) :
    cyclicNext (cyclicPrev i) = i := (finRotate n).apply_symm_apply i

/-- `cyclicNext` on `Fin n` is injective. -/
theorem cyclicNext_injective (n : ℕ) : Function.Injective (cyclicNext (n := n)) :=
  (finRotate n).injective
/-- `cyclicPrev` on `Fin n` is injective. -/
theorem cyclicPrev_injective (n : ℕ) : Function.Injective (cyclicPrev (n := n)) :=
  (finRotate n).symm.injective
/-- `cyclicPrev i = j` holds if and only if `i = cyclicNext j`. -/
theorem cyclicPrev_eq_iff_eq_cyclicNext {n : ℕ} {i j : Fin n} :
    cyclicPrev i = j ↔ i = cyclicNext j := (finRotate n).symm_apply_eq

/-- Reindexing a finite sum over `Fin n` along `cyclicNext` preserves its value. -/
theorem sum_cyclicNext {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (cyclicNext i)) = ∑ i : Fin n, f i := Equiv.sum_comp (finRotate n) f
/-- Reindexing a finite sum over `Fin n` along `cyclicPrev` preserves its value. -/
theorem sum_cyclicPrev {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (cyclicPrev i)) = ∑ i : Fin n, f i := Equiv.sum_comp (finRotate n).symm f

/-- When `2 ≤ n`, the cyclic successor of every `i : Fin n` is distinct from `i`. -/
theorem cyclicNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicNext i ≠ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  have hval : (finRotate (m + 2) i : ℕ) = (i : ℕ) := congr_arg Fin.val h
  rw [coe_finRotate] at hval
  split_ifs at hval with hlast
  · have hi : (i : ℕ) = m + 1 := congr_arg Fin.val hlast; omega
  · omega

/-- When `2 ≤ n`, the cyclic predecessor of every `i : Fin n` is distinct from `i`. -/
theorem cyclicPrev_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyclicPrev i ≠ i := by
  intro h
  have h' : i = cyclicNext i := by
    simpa only [cyclicNext_cyclicPrev] using congr_arg cyclicNext h
  exact (cyclicNext_ne_self hn i) h'.symm

/-- When `3 ≤ n`, the cyclic predecessor and cyclic successor of every `i : Fin n` are distinct. -/
theorem cyclicPrev_ne_cyclicNext {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    cyclicPrev i ≠ cyclicNext i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  have h2 : i = finRotate (m + 3) (finRotate (m + 3) i) := by
    rw [← cyclicNext_def, ← cyclicNext_def]
    simpa only [cyclicNext_cyclicPrev] using congr_arg cyclicNext h
  rw [finRotate_apply, finRotate_apply] at h2
  have hv : (i : ℕ) = ((i : ℕ) + 2) % (m + 3) := by
    have hv0 := congr_arg Fin.val h2
    simp only [Fin.val_add, Fin.val_one, Nat.mod_add_mod, Nat.add_assoc] at hv0
    exact hv0
  have hi_lt : (i : ℕ) < m + 3 := i.isLt
  by_cases hlt : (i : ℕ) + 2 < m + 3
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- On `Fin 1`, `cyclicPrev` sends every index to `0`. -/
@[simp, grind =] theorem cyclicPrev_fin_one (i : Fin 1) : cyclicPrev i = 0 := Subsingleton.elim _ _
/-- On `Fin 1`, `cyclicNext` sends every index to `0`. -/
@[simp, grind =] theorem cyclicNext_fin_one (i : Fin 1) : cyclicNext i = 0 := Subsingleton.elim _ _
/-- On `Fin 2`, `cyclicPrev i` equals `1 - i`. -/
theorem cyclicPrev_fin_two (i : Fin 2) : cyclicPrev i = 1 - i := by fin_cases i <;> decide
/-- On `Fin 2`, `cyclicNext i` equals `1 - i`. -/
theorem cyclicNext_fin_two (i : Fin 2) : cyclicNext i = 1 - i := by fin_cases i <;> decide
@[simp, grind =] theorem cyclicPrev_fin_two_zero : cyclicPrev (0 : Fin 2) = 1 := by decide
@[simp, grind =] theorem cyclicPrev_fin_two_one : cyclicPrev (1 : Fin 2) = 0 := by decide
@[simp, grind =] theorem cyclicNext_fin_two_zero : cyclicNext (0 : Fin 2) = 1 := by decide
@[simp, grind =] theorem cyclicNext_fin_two_one : cyclicNext (1 : Fin 2) = 0 := by decide
end CyclicIndices

noncomputable section

section FormalEdgeLength

/-- Formal `i`-th fundamental edge length `ℓ_i(h)` associated to Lorentzian normal angles
`φ : Fin n → ℝ` and a vector `h : Fin n → ℝ`:
`(h_i cosh φ_{i-1} - h_{i-1}) / sinh φ_{i-1} + (h_i cosh φ_i - h_{i+1}) / sinh φ_i`. -/
def formalEdgeLength {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) : ℝ :=
  (h i * Real.cosh (φ (cyclicPrev i)) - h (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
    (h i * Real.cosh (φ i) - h (cyclicNext i)) / Real.sinh (φ i)
/-- Definitional unfolding of `formalEdgeLength`. -/
theorem formalEdgeLength_def {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) :
    formalEdgeLength φ i h =
      (h i * Real.cosh (φ (cyclicPrev i)) - h (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
        (h i * Real.cosh (φ i) - h (cyclicNext i)) / Real.sinh (φ i) := by rfl
@[simp, grind =] theorem formalEdgeLength_zero {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    formalEdgeLength φ i 0 = 0 := by simp [formalEdgeLength_def]
/-- Additivity of `formalEdgeLength φ i` in its vector argument. -/
theorem formalEdgeLength_add {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h k : Fin n → ℝ) :
    formalEdgeLength φ i (h + k) = formalEdgeLength φ i h + formalEdgeLength φ i k := by
  simp only [formalEdgeLength_def, Pi.add_apply]; ring
/-- Scalar homogeneity of `formalEdgeLength φ i` in its vector argument. -/
theorem formalEdgeLength_smul {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (c : ℝ) (h : Fin n → ℝ) :
    formalEdgeLength φ i (c • h) = c * formalEdgeLength φ i h := by
  simp only [formalEdgeLength_def, Pi.smul_apply, smul_eq_mul]; ring
/-- Negation compatibility of `formalEdgeLength φ i`. -/
theorem formalEdgeLength_neg {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) :
    formalEdgeLength φ i (-h) = -formalEdgeLength φ i h := by
  simp only [formalEdgeLength_def, Pi.neg_apply]; ring
/-- Subtraction compatibility of `formalEdgeLength φ i`. -/
theorem formalEdgeLength_sub {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h k : Fin n → ℝ) :
    formalEdgeLength φ i (h - k) = formalEdgeLength φ i h - formalEdgeLength φ i k := by
  simp only [formalEdgeLength_def, Pi.sub_apply]; ring
/-- `formalEdgeLength φ i` bundled as a real linear functional `(Fin n → ℝ) →ₗ[ℝ] ℝ`. -/
def formalEdgeLengthLM {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := formalEdgeLength φ i
  map_add' := formalEdgeLength_add φ i
  map_smul' c h := by simp [formalEdgeLength_smul]
@[simp, grind =] theorem formalEdgeLengthLM_apply {n : ℕ} (φ : Fin n → ℝ) (i : Fin n)
    (h : Fin n → ℝ) : formalEdgeLengthLM φ i h = formalEdgeLength φ i h := by rfl
/-- For `n = 1`, `formalEdgeLength φ 0 h = 2 * h 0 * (cosh (φ 0) - 1) / sinh (φ 0)`. -/
theorem formalEdgeLength_fin_one (φ h : Fin 1 → ℝ) :
    formalEdgeLength φ 0 h = 2 * h 0 * (Real.cosh (φ 0) - 1) / Real.sinh (φ 0) := by
  rw [formalEdgeLength_def, cyclicPrev_fin_one, cyclicNext_fin_one]; ring
private lemma cosh_sub_one_div_sinh_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < (Real.cosh θ - 1) / Real.sinh θ :=
  div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr hθ.ne')) (Real.sinh_pos_iff.mpr hθ)
/-- Every positive constant support vector `fun _ ↦ c` (`0 < c`) has strictly positive formal edge
lengths whenever all angles `φ j` are strictly positive. -/
theorem formalEdgeLength_const_pos {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ j, 0 < φ j) {c : ℝ}
    (hc : 0 < c) (i : Fin n) : 0 < formalEdgeLength φ i (fun _ ↦ c) := by
  rw [formalEdgeLength_def]
  have hterm : ∀ j : Fin n, 0 < (c * Real.cosh (φ j) - c) / Real.sinh (φ j) := fun j ↦ by
    rw [show (c * Real.cosh (φ j) - c) / Real.sinh (φ j) =
      c * ((Real.cosh (φ j) - 1) / Real.sinh (φ j)) by ring]
    exact mul_pos hc (cosh_sub_one_div_sinh_pos (hφ j))
  exact add_pos (hterm (cyclicPrev i)) (hterm i)

/-- The verbatim printed edge-length formula from Equation (5) of `arXiv:1111.3511v3`, containing an
extraneous factor of `h i` before the second quotient. -/
def printedFormalEdgeLength {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) : ℝ :=
  (h i * Real.cosh (φ (cyclicPrev i)) - h (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
    h i * ((h i * Real.cosh (φ i) - h (cyclicNext i)) / Real.sinh (φ i))
/-- Definitional unfolding of `printedFormalEdgeLength`. -/
theorem printedFormalEdgeLength_def {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) :
    printedFormalEdgeLength φ i h =
      (h i * Real.cosh (φ (cyclicPrev i)) - h (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) +
        h i * ((h i * Real.cosh (φ i) - h (cyclicNext i)) / Real.sinh (φ i)) := by rfl
private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
/-- At `n = 1`, `φ = ![arsinh 1]` (positive angle), and `h = ![2]` (positive support vector with
positive formal edge length), `printedFormalEdgeLength` differs strictly from
`formalEdgeLength`. -/
theorem printedFormalEdgeLength_ne_formalEdgeLength :
    printedFormalEdgeLength ![Real.arsinh 1] 0 ![2] ≠
      formalEdgeLength ![Real.arsinh 1] 0 ![2] := by
  rw [printedFormalEdgeLength_def, formalEdgeLength_def, cyclicPrev_fin_one, cyclicNext_fin_one]
  simp only [Matrix.cons_val_zero, Real.sinh_arsinh, Real.cosh_arsinh]
  norm_num; linarith [sqrt_two_gt_one]
/-- Failure of first-degree homogeneity for `printedFormalEdgeLength` at `n = 1`,
`φ = ![arsinh 1]`, and `h = ![1]`. -/
theorem printedFormalEdgeLength_two_smul_ne :
    printedFormalEdgeLength ![Real.arsinh 1] 0 ((2 : ℝ) • ![1]) ≠
      2 * printedFormalEdgeLength ![Real.arsinh 1] 0 ![1] := by
  rw [printedFormalEdgeLength_def, printedFormalEdgeLength_def, cyclicPrev_fin_one,
    cyclicNext_fin_one]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Real.sinh_arsinh, Real.cosh_arsinh]
  norm_num; linarith [sqrt_two_gt_one]
/-- Intended-domain witness bundling `0 < φ j`, `0 < h j`, and `0 < formalEdgeLength φ j h` for the
counterexample `φ = ![arsinh 1]`, `h = ![2]` separating `printedFormalEdgeLength` from
`formalEdgeLength`. -/
theorem exists_pos_support_printedFormalEdgeLength_ne :
    (∀ j : Fin 1, 0 < (![Real.arsinh 1] : Fin 1 → ℝ) j) ∧
      (∀ j : Fin 1, 0 < (![2] : Fin 1 → ℝ) j) ∧
      (∀ j : Fin 1, 0 < formalEdgeLength ![Real.arsinh 1] j ![2]) ∧
      printedFormalEdgeLength ![Real.arsinh 1] 0 ![2] ≠
        formalEdgeLength ![Real.arsinh 1] 0 ![2] := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, printedFormalEdgeLength_ne_formalEdgeLength⟩
  · rw [Subsingleton.elim j 0]; simp
  · rw [Subsingleton.elim j 0]; norm_num
  · rw [Subsingleton.elim j 0]
    have hconst : (![2] : Fin 1 → ℝ) = fun _ ↦ (2 : ℝ) :=
      funext fun k ↦ by rw [Subsingleton.elim k 0]; rfl
    rw [hconst]
    exact formalEdgeLength_const_pos (fun k ↦ by rw [Subsingleton.elim k 0]; simp) (by norm_num) 0

/-- **Positivity propagation from formal edge lengths**: if all angles `φ i` are strictly positive
and all formal edge lengths `formalEdgeLength φ i h` are strictly positive, then every coordinate
`h i` is strictly positive. -/
theorem pos_of_forall_formalEdgeLength_pos {n : ℕ} {φ h : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (hl : ∀ i, 0 < formalEdgeLength φ i h) (i : Fin n) : 0 < h i := by
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ h ⟨i, Finset.mem_univ i⟩
  refine lt_of_lt_of_le ?_ (hmin i (Finset.mem_univ i))
  by_contra! hle
  have hnonpos : ∀ (θ : ℝ) (j : Fin n), 0 < θ →
      (h i₀ * Real.cosh θ - h j) / Real.sinh θ ≤ 0 := fun θ j hθ ↦ by
    apply div_nonpos_of_nonpos_of_nonneg _ (Real.sinh_pos_iff.mpr hθ).le
    have hcosh : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
    have hj : h i₀ ≤ h j := hmin j (Finset.mem_univ j)
    nlinarith
  have hsum_le : formalEdgeLength φ i₀ h ≤ 0 := by
    rw [formalEdgeLength_def]
    exact add_nonpos (hnonpos (φ (cyclicPrev i₀)) (cyclicPrev i₀) (hφ (cyclicPrev i₀)))
      (hnonpos (φ i₀) (cyclicNext i₀) (hφ i₀))
  exact hsum_le.not_gt (hl i₀)

end FormalEdgeLength

/-! ### 2. Mixed-coarea, coarea, `coareaMatrix`, and positive definiteness -/

section MixedCoareaAndMatrix

/-- The mixed-coarea bilinear form on `Fin n → ℝ` associated to angles `φ : Fin n → ℝ`, given by
`mixedCoarea φ h k = (1 / 2) * ∑ i, h i * formalEdgeLength φ i k`. -/
def mixedCoarea {n : ℕ} (φ : Fin n → ℝ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (fun h k ↦ (1 / 2 : ℝ) * ∑ i : Fin n, h i * formalEdgeLength φ i k)
    (fun h₁ h₂ k ↦ by simp [add_mul, Finset.sum_add_distrib, mul_add])
    (fun c h k ↦ by simp [mul_assoc, mul_left_comm, Finset.mul_sum])
    (fun h k₁ k₂ ↦ by
      simp_rw [← formalEdgeLengthLM_apply, map_add, mul_add, Finset.sum_add_distrib, mul_add])
    (fun c h k ↦ by
      simp_rw [← formalEdgeLengthLM_apply, map_smul, smul_eq_mul, mul_left_comm _ c,
        ← Finset.mul_sum, mul_left_comm])

/-- Definitional unfolding of `mixedCoarea`. -/
theorem mixedCoarea_def {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    mixedCoarea φ h k = (1 / 2 : ℝ) * ∑ i : Fin n, h i * formalEdgeLength φ i k := by rfl
@[simp, grind =] theorem mixedCoarea_apply {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    mixedCoarea φ h k = (1 / 2 : ℝ) * ∑ i : Fin n, h i * formalEdgeLength φ i k := by rfl

/-- The quadratic coarea functional `coarea φ h = mixedCoarea φ h h` on `Fin n → ℝ`. -/
def coarea {n : ℕ} (φ : Fin n → ℝ) (h : Fin n → ℝ) : ℝ := mixedCoarea φ h h
/-- Definitional unfolding of `coarea`. -/
theorem coarea_def {n : ℕ} (φ : Fin n → ℝ) (h : Fin n → ℝ) : coarea φ h = mixedCoarea φ h h := by
  rfl
/-- Expansion of `coarea` as `(1 / 2) * ∑ i, h i * formalEdgeLength φ i h`. -/
theorem coarea_eq_half_sum {n : ℕ} (φ : Fin n → ℝ) (h : Fin n → ℝ) :
    coarea φ h = (1 / 2 : ℝ) * ∑ i : Fin n, h i * formalEdgeLength φ i h := by rfl
@[simp, grind =] theorem coarea_zero {n : ℕ} (φ : Fin n → ℝ) : coarea φ 0 = 0 := by
  simp [coarea_def]
@[simp, grind =] theorem coarea_neg {n : ℕ} (φ : Fin n → ℝ) (h : Fin n → ℝ) :
    coarea φ (-h) = coarea φ h := by
  rw [coarea_def, LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg, coarea_def]
/-- Second-degree homogeneity `coarea φ (c • h) = c ^ 2 * coarea φ h` of the coarea functional. -/
theorem coarea_smul {n : ℕ} (φ : Fin n → ℝ) (c : ℝ) (h : Fin n → ℝ) :
    coarea φ (c • h) = c ^ 2 * coarea φ h := by
  rw [coarea_def, coarea_def, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; ring
/-- For `n = 1`, `coarea φ h = (h 0) ^ 2 * (cosh (φ 0) - 1) / sinh (φ 0)`. -/
theorem coarea_fin_one (φ h : Fin 1 → ℝ) :
    coarea φ h = (h 0) ^ 2 * (Real.cosh (φ 0) - 1) / Real.sinh (φ 0) := by
  rw [coarea_eq_half_sum, Fin.sum_univ_one, formalEdgeLength_fin_one]; ring

/-- Pairing `mixedCoarea φ` against the `i`-th standard basis vector `Pi.single i 1` recovers half
the `i`-th formal edge length: `2 * mixedCoarea φ (Pi.single i 1) h = formalEdgeLength φ i h`. -/
theorem two_mul_mixedCoarea_single_left {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) (h : Fin n → ℝ) :
    2 * mixedCoarea φ (Pi.single i 1) h = formalEdgeLength φ i h := by
  rw [mixedCoarea_apply]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  ring

/-- Symmetry of the mixed-coarea bilinear form: `mixedCoarea φ h k = mixedCoarea φ k h`. -/
theorem mixedCoarea_comm {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    mixedCoarea φ h k = mixedCoarea φ k h := by
  rw [mixedCoarea_apply, mixedCoarea_apply]
  congr 1
  have hsplit : ∀ u w : Fin n → ℝ,
      (∑ i : Fin n, u i * formalEdgeLength φ i w) =
        (∑ i : Fin n, u i * w i * Real.cosh (φ (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i))) -
          (∑ i : Fin n, u i * w (cyclicPrev i) / Real.sinh (φ (cyclicPrev i))) +
        ((∑ i : Fin n, u i * w i * Real.cosh (φ i) / Real.sinh (φ i)) -
          ∑ i : Fin n, u i * w (cyclicNext i) / Real.sinh (φ i)) := fun u w ↦ by
    simp_rw [formalEdgeLength_def, mul_add, mul_div_assoc', mul_sub, ← mul_assoc, sub_div,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsplit h k, hsplit k h]
  have hcross1 : (∑ i : Fin n, h i * k (cyclicPrev i) / Real.sinh (φ (cyclicPrev i))) =
      ∑ j : Fin n, k j * h (cyclicNext j) / Real.sinh (φ j) := by
    rw [← sum_cyclicNext (fun i ↦ h i * k (cyclicPrev i) / Real.sinh (φ (cyclicPrev i)))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [cyclicPrev_cyclicNext, mul_comm (h _)]
  have hcross2 : (∑ i : Fin n, h i * k (cyclicNext i) / Real.sinh (φ i)) =
      ∑ j : Fin n, k j * h (cyclicPrev j) / Real.sinh (φ (cyclicPrev j)) := by
    rw [← sum_cyclicPrev (fun i ↦ h i * k (cyclicNext i) / Real.sinh (φ i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [cyclicNext_cyclicPrev, mul_comm (h _)]
  have hdiag1 : (∑ i : Fin n, h i * k i * Real.cosh (φ (cyclicPrev i)) /
        Real.sinh (φ (cyclicPrev i))) =
      ∑ i : Fin n, k i * h i * Real.cosh (φ (cyclicPrev i)) / Real.sinh (φ (cyclicPrev i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (h i)]
  have hdiag2 : (∑ i : Fin n, h i * k i * Real.cosh (φ i) / Real.sinh (φ i)) =
      ∑ i : Fin n, k i * h i * Real.cosh (φ i) / Real.sinh (φ i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (h i)]
  rw [hcross1, hcross2, hdiag1, hdiag2]; ring

/-- `mixedCoarea φ` is a symmetric bilinear form. -/
theorem isSymm_mixedCoarea {n : ℕ} (φ : Fin n → ℝ) : (mixedCoarea φ).IsSymm :=
  ⟨mixedCoarea_comm φ⟩
/-- Polarization expansion of `coarea φ (h + k)`. -/
theorem coarea_add {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    coarea φ (h + k) = coarea φ h + 2 * mixedCoarea φ h k + coarea φ k := by
  rw [coarea_def, coarea_def, coarea_def, LinearMap.BilinForm.add_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right, mixedCoarea_comm φ k h]; ring
/-- Polarization expansion of `coarea φ (h - k)`. -/
theorem coarea_sub {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    coarea φ (h - k) = coarea φ h - 2 * mixedCoarea φ h k + coarea φ k := by
  rw [coarea_def, coarea_def, coarea_def, LinearMap.BilinForm.sub_left,
    LinearMap.BilinForm.sub_right, LinearMap.BilinForm.sub_right, mixedCoarea_comm φ k h]; ring

/-- The `n × n` matrix of `mixedCoarea φ` in the standard basis `Pi.single k 1` of `Fin n → ℝ`. -/
def coareaMatrix {n : ℕ} (φ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ mixedCoarea φ (Pi.single k 1) (Pi.single j 1)
/-- Definitional unfolding of `coareaMatrix`. -/
theorem coareaMatrix_def {n : ℕ} (φ : Fin n → ℝ) :
    coareaMatrix φ = Matrix.of fun k j ↦ mixedCoarea φ (Pi.single k 1) (Pi.single j 1) := by rfl
@[simp, grind =] theorem coareaMatrix_apply {n : ℕ} (φ : Fin n → ℝ) (k j : Fin n) :
    coareaMatrix φ k j = mixedCoarea φ (Pi.single k 1) (Pi.single j 1) := by rfl

/-- Matrix representation of `mixedCoarea φ`:
`mixedCoarea φ h k = h ⬝ᵥ (coareaMatrix φ).mulVec k`. -/
theorem mixedCoarea_eq_dotProduct_mulVec {n : ℕ} (φ : Fin n → ℝ) (h k : Fin n → ℝ) :
    mixedCoarea φ h k = h ⬝ᵥ (coareaMatrix φ).mulVec k := by
  conv_lhs => rw [pi_eq_sum_univ' h, pi_eq_sum_univ' k]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, dotProduct, Matrix.mulVec, coareaMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Quadratic-form representation `coarea φ h = h ⬝ᵥ (coareaMatrix φ).mulVec h`. -/
theorem coarea_eq_dotProduct_mulVec {n : ℕ} (φ : Fin n → ℝ) (h : Fin n → ℝ) :
    coarea φ h = h ⬝ᵥ (coareaMatrix φ).mulVec h := mixedCoarea_eq_dotProduct_mulVec φ h h
/-- `coareaMatrix φ` is symmetric (`(coareaMatrix φ)ᵀ = coareaMatrix φ`). -/
theorem isSymm_coareaMatrix {n : ℕ} (φ : Fin n → ℝ) : (coareaMatrix φ).IsSymm :=
  Matrix.IsSymm.ext fun k j ↦ mixedCoarea_comm φ (Pi.single j 1) (Pi.single k 1)
/-- `coareaMatrix φ` is Hermitian (`(coareaMatrix φ)ᴴ = coareaMatrix φ`). -/
theorem isHermitian_coareaMatrix {n : ℕ} (φ : Fin n → ℝ) : (coareaMatrix φ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_coareaMatrix φ

private lemma coareaMatrix_apply_eq_half_formalEdgeLength {n : ℕ} (φ : Fin n → ℝ) (k j : Fin n) :
    coareaMatrix φ k j = (1 / 2 : ℝ) * formalEdgeLength φ k (Pi.single j 1) := by
  linarith [two_mul_mixedCoarea_single_left φ k (Pi.single j 1), coareaMatrix_apply φ k j]
/-- For `n = 1`, the single entry of `coareaMatrix φ` is `(cosh (φ 0) - 1) / sinh (φ 0)`. -/
theorem coareaMatrix_fin_one (φ : Fin 1 → ℝ) :
    coareaMatrix φ 0 0 = (Real.cosh (φ 0) - 1) / Real.sinh (φ 0) := by
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_fin_one, Pi.single_eq_same]
  ring
/-- For `2 ≤ n`, the `k`-th diagonal entry of `coareaMatrix φ` equals
`(1 / 2) * (cosh (φ (cyclicPrev k)) / sinh (φ (cyclicPrev k)) + cosh (φ k) / sinh (φ k))`. -/
theorem coareaMatrix_diag {n : ℕ} (hn : 2 ≤ n) (φ : Fin n → ℝ) (k : Fin n) :
    coareaMatrix φ k k =
      (1 / 2 : ℝ) * (Real.cosh (φ (cyclicPrev k)) / Real.sinh (φ (cyclicPrev k)) +
        Real.cosh (φ k) / Real.sinh (φ k)) := by
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_def, Pi.single_eq_same,
    Pi.single_eq_of_ne (cyclicPrev_ne_self hn k), Pi.single_eq_of_ne (cyclicNext_ne_self hn k)]
  ring
/-- For `2 ≤ n` and positive adjacent angles `0 < φ (cyclicPrev k)` and `0 < φ k`, the `k`-th
diagonal entry of `coareaMatrix φ` equals
`sinh (φ (cyclicPrev k) + φ k) / (2 * sinh (φ (cyclicPrev k)) * sinh (φ k))`. -/
theorem coareaMatrix_diag_eq_sinh_add {n : ℕ} (hn : 2 ≤ n) {φ : Fin n → ℝ} {k : Fin n}
    (hprev : 0 < φ (cyclicPrev k)) (hcurr : 0 < φ k) :
    coareaMatrix φ k k =
      Real.sinh (φ (cyclicPrev k) + φ k) /
        (2 * Real.sinh (φ (cyclicPrev k)) * Real.sinh (φ k)) := by
  rw [coareaMatrix_diag hn φ k, Real.sinh_add]
  have hs1 : Real.sinh (φ (cyclicPrev k)) ≠ 0 := (Real.sinh_pos_iff.mpr hprev).ne'
  have hs2 : Real.sinh (φ k) ≠ 0 := (Real.sinh_pos_iff.mpr hcurr).ne'
  field_simp; ring
/-- For `3 ≤ n`, the `(k, cyclicPrev k)` entry of `coareaMatrix φ` equals
`-1 / (2 * sinh (φ (cyclicPrev k)))`. -/
theorem coareaMatrix_cyclicPrev {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (k : Fin n) :
    coareaMatrix φ k (cyclicPrev k) = -1 / (2 * Real.sinh (φ (cyclicPrev k))) := by
  have hn2 : 2 ≤ n := by omega
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_def, Pi.single_eq_same,
    Pi.single_eq_of_ne (cyclicPrev_ne_self hn2 k).symm,
    Pi.single_eq_of_ne (cyclicPrev_ne_cyclicNext hn k).symm]; ring
/-- For `3 ≤ n`, the `(k, cyclicNext k)` entry of `coareaMatrix φ` equals
`-1 / (2 * sinh (φ k))`. -/
theorem coareaMatrix_cyclicNext {n : ℕ} (hn : 3 ≤ n) (φ : Fin n → ℝ) (k : Fin n) :
    coareaMatrix φ k (cyclicNext k) = -1 / (2 * Real.sinh (φ k)) := by
  have hn2 : 2 ≤ n := by omega
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_def, Pi.single_eq_same,
    Pi.single_eq_of_ne (cyclicNext_ne_self hn2 k).symm,
    Pi.single_eq_of_ne (cyclicPrev_ne_cyclicNext hn k)]; ring
/-- Whenever `j` is distinct from `k`, `cyclicPrev k`, and `cyclicNext k`, the `(k, j)` entry of
`coareaMatrix φ` vanishes. -/
theorem coareaMatrix_of_nonadj {n : ℕ} (φ : Fin n → ℝ) {k j : Fin n} (hjk : j ≠ k)
    (hprev : j ≠ cyclicPrev k) (hnext : j ≠ cyclicNext k) : coareaMatrix φ k j = 0 := by
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_def,
    Pi.single_eq_of_ne hjk.symm, Pi.single_eq_of_ne hprev.symm, Pi.single_eq_of_ne hnext.symm]; ring
/-- For `n = 2`, the off-diagonal entry `coareaMatrix φ 0 1` is the sum of both cyclic terms:
`-(1 / (2 * sinh (φ 0)) + 1 / (2 * sinh (φ 1)))`. -/
theorem coareaMatrix_fin_two_zero_one (φ : Fin 2 → ℝ) :
    coareaMatrix φ 0 1 = -(1 / (2 * Real.sinh (φ 0)) + 1 / (2 * Real.sinh (φ 1))) := by
  rw [coareaMatrix_apply_eq_half_formalEdgeLength, formalEdgeLength_def,
    cyclicPrev_fin_two_zero, cyclicNext_fin_two_zero,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_same]; ring
/-- For `n = 2` and positive angles `φ = ![arsinh 1, arsinh 1]`, `coareaMatrix φ 0 1 = -1` differs
from the single-branch value `-1 / (2 * sinh (φ 0)) = -1 / 2`. -/
theorem coareaMatrix_fin_two_ne_printed :
    coareaMatrix ![Real.arsinh 1, Real.arsinh 1] 0 1 ≠
      -1 / (2 * Real.sinh (![Real.arsinh 1, Real.arsinh 1] 0)) := by
  rw [coareaMatrix_fin_two_zero_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sinh_arsinh]; norm_num
/-- For `n = 3` and positive angles `φ = ![arsinh 1, arsinh 1, arsinh 1]`, the pair `(0, 2)`
satisfies `2 ≤ |(2 : ℤ) - 0| ≤ 3 + 1`, yet `coareaMatrix φ 0 2 = -1 / 2 ≠ 0` because
`2 = cyclicPrev 0`. -/
theorem coareaMatrix_fin_three_zero_two_ne_zero :
    coareaMatrix ![Real.arsinh 1, Real.arsinh 1, Real.arsinh 1] 0 2 ≠ 0 := by
  have hprev : (2 : Fin 3) = cyclicPrev (0 : Fin 3) := by decide
  rw [hprev, coareaMatrix_cyclicPrev (by decide), ← hprev]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.sinh_arsinh]
  norm_num
/-- When all angles `φ i` are strictly positive, every diagonal entry of `coareaMatrix φ` is
strictly positive. -/
theorem coareaMatrix_diag_pos {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (k : Fin n) :
    0 < coareaMatrix φ k k := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · interval_cases n; exact Fin.elim0 k
  · rw [Subsingleton.elim k 0, coareaMatrix_fin_one]; exact cosh_sub_one_div_sinh_pos (hφ 0)
  · rw [coareaMatrix_diag hn1 φ k]
    have h1 := div_pos (Real.cosh_pos (φ (cyclicPrev k)))
      (Real.sinh_pos_iff.mpr (hφ (cyclicPrev k)))
    have h2 := div_pos (Real.cosh_pos (φ k)) (Real.sinh_pos_iff.mpr (hφ k))
    linarith
private lemma norm_neg_inv_two_sinh {θ : ℝ} (hθ : 0 < θ) :
    ‖-1 / (2 * Real.sinh θ)‖ = 1 / (2 * Real.sinh θ) := by
  have hs : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  rw [Real.norm_eq_abs, show -1 / (2 * Real.sinh θ) = -(1 / (2 * Real.sinh θ)) by ring,
    abs_neg, abs_of_pos (by positivity)]
private lemma inv_two_sinh_lt_half_cosh_div_sinh {θ : ℝ} (hθ : 0 < θ) :
    1 / (2 * Real.sinh θ) < (1 / 2 : ℝ) * (Real.cosh θ / Real.sinh θ) := by
  have hs : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hc : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
  rw [show (1 / 2 : ℝ) * (Real.cosh θ / Real.sinh θ) = Real.cosh θ / (2 * Real.sinh θ) by ring]
  exact div_lt_div_of_pos_right hc (by positivity)

/-- When all angles `φ i` are strictly positive, `coareaMatrix φ` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_coareaMatrix {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) :
    (coareaMatrix φ).IsStrictlyRowDiagDominant := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro k
  rw [Real.norm_of_nonneg (coareaMatrix_diag_pos hφ k).le, Matrix.offDiagRowSum_def]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · interval_cases n; exact Fin.elim0 k
  · rw [Subsingleton.elim k 0, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]
    exact coareaMatrix_diag_pos hφ 0
  · have hn2 : 2 ≤ n := hn1
    rcases eq_or_lt_of_le hn2 with h2eq | hn3
    · subst h2eq
      have hnorm01 : ‖coareaMatrix φ 0 1‖ =
          1 / (2 * Real.sinh (φ 0)) + 1 / (2 * Real.sinh (φ 1)) := by
        rw [coareaMatrix_fin_two_zero_one φ, Real.norm_eq_abs, abs_neg, abs_of_pos]
        exact add_pos (div_pos one_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (hφ 0))))
          (div_pos one_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr (hφ 1))))
      have hlt0 := inv_two_sinh_lt_half_cosh_div_sinh (hφ 0)
      have hlt1 := inv_two_sinh_lt_half_cosh_div_sinh (hφ 1)
      rcases k with ⟨_ | _ | kval, hk_lt⟩
      · change (∑ j ∈ Finset.univ.erase (0 : Fin 2), ‖coareaMatrix φ 0 j‖) < coareaMatrix φ 0 0
        rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, hnorm01,
          coareaMatrix_diag (by decide) φ 0, cyclicPrev_fin_two_zero]
        linarith
      · change (∑ j ∈ Finset.univ.erase (1 : Fin 2), ‖coareaMatrix φ 1 j‖) < coareaMatrix φ 1 1
        rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
          (isSymm_coareaMatrix φ).apply 0 1, hnorm01,
          coareaMatrix_diag (by decide) φ 1, cyclicPrev_fin_two_one]
        linarith
      · omega
    · have hn3' : 3 ≤ n := hn3
      let s : Finset (Fin n) := {cyclicPrev k, cyclicNext k}
      have hs_sub : s ⊆ Finset.univ.erase k := fun j hj ↦ by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hj
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
        rcases hj with rfl | rfl
        · exact cyclicPrev_ne_self hn2 k
        · exact cyclicNext_ne_self hn2 k
      have hsum_eq : (∑ j ∈ Finset.univ.erase k, ‖coareaMatrix φ k j‖) =
          ∑ j ∈ s, ‖coareaMatrix φ k j‖ := by
        refine (Finset.sum_subset hs_sub fun j hj hjs ↦ ?_).symm
        simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hjs
        rw [coareaMatrix_of_nonadj φ (Finset.ne_of_mem_erase hj) hjs.1 hjs.2, norm_zero]
      rw [hsum_eq, Finset.sum_pair (cyclicPrev_ne_cyclicNext hn3' k),
        coareaMatrix_cyclicPrev hn3' φ k, coareaMatrix_cyclicNext hn3' φ k,
        norm_neg_inv_two_sinh (hφ (cyclicPrev k)), norm_neg_inv_two_sinh (hφ k),
        coareaMatrix_diag hn2 φ k]
      linarith [inv_two_sinh_lt_half_cosh_div_sinh (hφ (cyclicPrev k)),
        inv_two_sinh_lt_half_cosh_div_sinh (hφ k)]

/-- **Positive definiteness of the coarea matrix**: when all angles `φ i` are strictly positive,
`coareaMatrix φ` is positive definite. -/
theorem posDef_coareaMatrix {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) :
    (coareaMatrix φ).PosDef :=
  (isHermitian_coareaMatrix φ).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ (coareaMatrix_diag_pos hφ i).le) (isStrictlyRowDiagDominant_coareaMatrix hφ)
/-- When all angles `φ i` are strictly positive, `0 ≤ coarea φ h` for every `h : Fin n → ℝ`. -/
theorem coarea_nonneg {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) (h : Fin n → ℝ) :
    0 ≤ coarea φ h := by
  rw [coarea_eq_dotProduct_mulVec]
  simpa using (posDef_coareaMatrix hφ).posSemidef.dotProduct_mulVec_nonneg h
/-- When all angles `φ i` are strictly positive, `0 < coarea φ h` for every nonzero
`h : Fin n → ℝ`. -/
theorem coarea_pos_of_ne_zero {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i) {h : Fin n → ℝ}
    (hh : h ≠ 0) : 0 < coarea φ h := by
  rw [coarea_eq_dotProduct_mulVec]
  simpa using (posDef_coareaMatrix hφ).dotProduct_mulVec_pos hh
/-- When all angles `φ i` are strictly positive, `coarea φ h = 0` if and only if `h = 0`. -/
@[simp, grind =] theorem coarea_eq_zero_iff {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    {h : Fin n → ℝ} : coarea φ h = 0 ↔ h = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (coarea_pos_of_ne_zero hφ hne).ne' h0, fun h0 ↦ by simp [h0]⟩
end MixedCoareaAndMatrix

/-! ### 3. Coarea Hilbert space and reversed Minkowski inequality -/

section CoareaSpace

/-- The `n`-dimensional parameter space `ℝⁿ` endowed with the positive-definite inner product
`mixedCoarea φ` for positive Lorentzian angles `φ : Fin n → ℝ`. -/
def CoareaSpace {n : ℕ} (φ : Fin n → ℝ) (_hφ : ∀ i, 0 < φ i) : Type := Fin n → ℝ
/-- Additive commutative group structure on `CoareaSpace φ hφ`. -/
instance instAddCommGroupCoareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    AddCommGroup (CoareaSpace φ hφ) := inferInstanceAs (AddCommGroup (Fin n → ℝ))
/-- Real vector space structure on `CoareaSpace φ hφ`. -/
instance instModuleCoareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Module ℝ (CoareaSpace φ hφ) := inferInstanceAs (Module ℝ (Fin n → ℝ))

/-- Canonical `ℝ`-linear equivalence identifying `CoareaSpace φ hφ` with coordinate vectors
`Fin n → ℝ`. -/
def CoareaSpace.toVec {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    CoareaSpace φ hφ ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.refl ℝ (Fin n → ℝ)
/-- Canonical `ℝ`-linear equivalence embedding coordinate vectors `Fin n → ℝ` into
`CoareaSpace φ hφ`. -/
def CoareaSpace.ofVec {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    (Fin n → ℝ) ≃ₗ[ℝ] CoareaSpace φ hφ := (CoareaSpace.toVec φ hφ).symm
/-- Definitional relation `CoareaSpace.ofVec φ hφ = (CoareaSpace.toVec φ hφ).symm`. -/
theorem CoareaSpace.ofVec_def {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    CoareaSpace.ofVec φ hφ = (CoareaSpace.toVec φ hφ).symm := by rfl
@[simp, grind =] theorem CoareaSpace.toVec_symm {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.toVec φ hφ).symm = CoareaSpace.ofVec φ hφ := by rfl
@[simp, grind =] theorem CoareaSpace.ofVec_symm {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    (CoareaSpace.ofVec φ hφ).symm = CoareaSpace.toVec φ hφ := by rfl
@[simp, grind =] theorem CoareaSpace.toVec_ofVec {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (v : Fin n → ℝ) : CoareaSpace.toVec φ hφ (CoareaSpace.ofVec φ hφ v) = v := by rfl
@[simp, grind =] theorem CoareaSpace.ofVec_toVec {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i)
    (x : CoareaSpace φ hφ) : CoareaSpace.ofVec φ hφ (CoareaSpace.toVec φ hφ x) = x := by rfl
/-- Coordinatewise extensionality on `CoareaSpace φ hφ` via `CoareaSpace.toVec`. -/
@[ext] theorem CoareaSpace.ext {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    {x y : CoareaSpace φ hφ}
    (h : ∀ i, CoareaSpace.toVec φ hφ x i = CoareaSpace.toVec φ hφ y i) : x = y :=
  (CoareaSpace.toVec φ hφ).injective (funext h)

/-- `InnerProductSpace.Core` structure on `CoareaSpace φ hφ` induced by `mixedCoarea φ`. -/
@[instance_reducible]
def coareaSpaceCore {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    InnerProductSpace.Core ℝ (CoareaSpace φ hφ) where
  inner x y := mixedCoarea φ (CoareaSpace.toVec φ hφ x) (CoareaSpace.toVec φ hφ y)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]; exact mixedCoarea_comm φ _ _
  re_inner_nonneg x := by simp only [RCLike.re_to_real]; exact coarea_nonneg hφ _
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := (CoareaSpace.toVec φ hφ).injective <| by
    rw [map_zero, ← coarea_eq_zero_iff hφ]; exact hx

/-- Normed additive commutative group structure on `CoareaSpace φ hφ` with `‖x‖ = √(coarea φ x)`. -/
instance instNormedAddCommGroupCoareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    NormedAddCommGroup (CoareaSpace φ hφ) := (coareaSpaceCore φ hφ).toNormedAddCommGroup
/-- Real inner product space structure on `CoareaSpace φ hφ` given by `mixedCoarea φ`. -/
instance instInnerProductSpaceCoareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    InnerProductSpace ℝ (CoareaSpace φ hφ) :=
  InnerProductSpace.ofCore (coareaSpaceCore φ hφ).toCore
/-- `CoareaSpace φ hφ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalCoareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    FiniteDimensional ℝ (CoareaSpace φ hφ) := (CoareaSpace.toVec φ hφ).symm.finiteDimensional
/-- The dimension (`Module.finrank`) of `CoareaSpace φ hφ` over `ℝ` is `n`. -/
@[simp] theorem finrank_coareaSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    Module.finrank ℝ (CoareaSpace φ hφ) = n := by
  rw [(CoareaSpace.toVec φ hφ).finrank_eq, Module.finrank_fin_fun]
/-- The inner product on `CoareaSpace φ hφ` evaluates `mixedCoarea φ` on underlying coordinate
vectors. -/
@[simp, grind =] theorem inner_coareaSpace_eq {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    (x y : CoareaSpace φ hφ) :
    @inner ℝ (CoareaSpace φ hφ) _ x y =
      mixedCoarea φ (CoareaSpace.toVec φ hφ x) (CoareaSpace.toVec φ hφ y) := by rfl
/-- The squared norm on `CoareaSpace φ hφ` equals `coarea φ` of the underlying coordinate vector. -/
theorem norm_sq_coareaSpace_eq {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    (x : CoareaSpace φ hφ) : ‖x‖ ^ 2 = coarea φ (CoareaSpace.toVec φ hφ x) := by
  rw [← real_inner_self_eq_norm_sq, inner_coareaSpace_eq, coarea_def]
/-- The norm on `CoareaSpace φ hφ` equals `√(coarea φ (CoareaSpace.toVec φ hφ x))`. -/
theorem norm_coareaSpace_eq {n : ℕ} {φ : Fin n → ℝ} {hφ : ∀ i, 0 < φ i}
    (x : CoareaSpace φ hφ) : ‖x‖ = Real.sqrt (coarea φ (CoareaSpace.toVec φ hφ x)) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_coareaSpace_eq]
/-- Membership in the unit sphere `Metric.sphere 0 1` of `CoareaSpace φ hφ` holds if and only if
`coarea φ` of the underlying vector equals `1`. -/
@[grind =] theorem mem_sphere_zero_one_coareaSpace_iff {n : ℕ} {φ : Fin n → ℝ}
    {hφ : ∀ i, 0 < φ i} {x : CoareaSpace φ hφ} :
    x ∈ Metric.sphere (0 : CoareaSpace φ hφ) 1 ↔ coarea φ (CoareaSpace.toVec φ hφ x) = 1 := by
  rw [mem_sphere_zero_iff_norm, ← norm_sq_coareaSpace_eq]
  exact ⟨fun hx ↦ by rw [hx, one_pow], fun hx ↦ by nlinarith [norm_nonneg x]⟩

/-- Linear isometric equivalence between `CoareaSpace φ hφ` and standard `n`-dimensional Euclidean
space `EuclideanSpace ℝ (Fin n)`. -/
def CoareaSpace.toEuclideanSpace {n : ℕ} (φ : Fin n → ℝ) (hφ : ∀ i, 0 < φ i) :
    CoareaSpace φ hφ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (stdOrthonormalBasis ℝ (CoareaSpace φ hφ)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (finrank_coareaSpace φ hφ)))

/-- **Reversed Minkowski inequality (Cauchy–Schwarz for mixed-coarea)**: when all angles `φ i` are
strictly positive, `(mixedCoarea φ h k) ^ 2 ≤ coarea φ h * coarea φ k` for all `h k : Fin n → ℝ`. -/
theorem mixedCoarea_sq_le_coarea_mul_coarea {n : ℕ} {φ : Fin n → ℝ} (hφ : ∀ i, 0 < φ i)
    (h k : Fin n → ℝ) : (mixedCoarea φ h k) ^ 2 ≤ coarea φ h * coarea φ k := by
  let x : CoareaSpace φ hφ := CoareaSpace.ofVec φ hφ h
  let y : CoareaSpace φ hφ := CoareaSpace.ofVec φ hφ k
  have hcs : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hsq : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    calc
      ⟪x, y⟫_ℝ ^ 2 = |⟪x, y⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
  simpa [x, y, norm_sq_coareaSpace_eq] using hsq

/-- **Equality case in the reversed Minkowski inequality**: for `n ≥ 1` (`[NeZero n]`), positive
angles `φ`, and coordinatewise positive support vectors `h, k : Fin n → ℝ`,
`(mixedCoarea φ h k) ^ 2 = coarea φ h * coarea φ k` holds if and only if `h = c • k` for some
scalar `c > 0`. -/
theorem mixedCoarea_sq_eq_iff_exists_pos_smul {n : ℕ} [NeZero n] {φ : Fin n → ℝ}
    (hφ : ∀ i, 0 < φ i) {h k : Fin n → ℝ} (hh : ∀ i, 0 < h i) (hk : ∀ i, 0 < k i) :
    (mixedCoarea φ h k) ^ 2 = coarea φ h * coarea φ k ↔ ∃ c : ℝ, 0 < c ∧ h = c • k := by
  constructor
  · intro heq
    have hk_ne : k ≠ 0 := fun hk0 ↦ (hk 0).ne' (congr_fun hk0 0)
    have hck_pos : 0 < coarea φ k := coarea_pos_of_ne_zero hφ hk_ne
    let c : ℝ := mixedCoarea φ h k / coarea φ k
    have hdiff_zero : coarea φ (h - c • k) = 0 := by
      rw [coarea_sub, LinearMap.BilinForm.smul_right, coarea_smul]
      have hck_ne : coarea φ k ≠ 0 := hck_pos.ne'
      dsimp only [c]; field_simp; linarith
    have h_eq_ck : h = c • k := sub_eq_zero.mp ((coarea_eq_zero_iff hφ).mp hdiff_zero)
    have h0 : h 0 = c * k 0 := by simpa using congr_fun h_eq_ck 0
    exact ⟨c, by nlinarith [hh 0, hk 0], h_eq_ck⟩
  · rintro ⟨c, -, rfl⟩
    rw [LinearMap.BilinForm.smul_left, coarea_smul, coarea_def]; ring

end CoareaSpace

/-! ### 4. Hyperbolic sine identity and cyclic M-matrix realization -/

section Realization

/-- Four-term hyperbolic sine identity:
`sinh (a + b) * sinh (b + c) - sinh a * sinh c = sinh b * sinh (a + b + c)`. -/
theorem sinh_add_mul_sinh_add_sub_sinh_mul_sinh (a b c : ℝ) :
    Real.sinh (a + b) * Real.sinh (b + c) - Real.sinh a * Real.sinh c =
      Real.sinh b * Real.sinh (a + b + c) := by
  rw [Real.sinh_add (a + b) c, Real.sinh_add a b, Real.sinh_add b c, Real.cosh_add a b]
  linear_combination Real.sinh a * Real.sinh c * Real.cosh_sq' b

private lemma exists_mulVec_eq_one_of_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : ∃ v : Fin n → ℝ, G.mulVec v = fun _ ↦ 1 := by
  have hinj : Function.Injective G.mulVec := fun u w huw ↦ by
    by_contra hne
    have hpos : 0 < (u - w) ⬝ᵥ G.mulVec (u - w) := by
      simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [Matrix.mulVec_sub, huw, sub_self, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj))
    (fun _ ↦ 1)

private lemma mulVec_one_gt_one_of_cyclic_mMatrix {n : ℕ} (hn : 3 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hdiag : ∀ k, G k k = 1)
    (hadj : ∀ k, G k (cyclicNext k) < 0)
    (hnonadj : ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → G k j = 0)
    {v : Fin n → ℝ} (hv : G.mulVec v = fun _ ↦ 1) :
    (∀ k, 1 < v k) ∧
      ∀ k, (-G (cyclicPrev k) (cyclicNext (cyclicPrev k))) * v (cyclicPrev k) +
        (-G k (cyclicNext k)) * v (cyclicNext k) = v k - 1 := by
  have hsymm : ∀ i j, G i j = G j i := fun i j ↦ by simpa using (hG.isHermitian.apply i j).symm
  have hoff_le : ∀ i j, j ≠ i → G i j ≤ 0 := fun i j hji ↦ by
    by_cases hp : j = cyclicPrev i
    · rw [hp, hsymm i (cyclicPrev i)]
      simpa only [cyclicNext_cyclicPrev] using (hadj (cyclicPrev i)).le
    · by_cases hn' : j = cyclicNext i
      · rw [hn']; exact (hadj i).le
      · rw [hnonadj i j hji hp hn']
  let vPos : Fin n → ℝ := fun k ↦ max (v k) 0
  let vNeg : Fin n → ℝ := fun k ↦ max (-v k) 0
  have hv_decomp : v = vPos - vNeg := funext fun k ↦ by
    dsimp only [Pi.sub_apply, vPos, vNeg]
    rcases le_total (v k) 0 with hk | hk
    · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk)]; ring
    · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]; ring
  have hcross_le : vNeg ⬝ᵥ G.mulVec vPos ≤ 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · have hmul0 : vNeg j * vPos j = 0 := by
        dsimp only [vPos, vNeg]
        rcases le_total (v j) 0 with hj | hj
        · rw [max_eq_right hj, mul_zero]
        · rw [max_eq_right (neg_nonpos.mpr hj), zero_mul]
      calc
        vNeg j * (G j j * vPos j) = G j j * (vNeg j * vPos j) := by ring
        _ = 0 := by rw [hmul0, mul_zero]
        _ ≤ 0 := le_rfl
    · have hprod : 0 ≤ vNeg i * vPos j := mul_nonneg (le_max_right _ _) (le_max_right _ _)
      calc
        vNeg i * (G i j * vPos j) = G i j * (vNeg i * vPos j) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hoff_le i j hji) hprod
  have hvNeg_zero : vNeg = 0 := by
    have hdot_nonneg : 0 ≤ vNeg ⬝ᵥ G.mulVec v := by
      rw [hv]; exact Finset.sum_nonneg fun i _ ↦ by dsimp only [vNeg]; positivity
    rw [hv_decomp, Matrix.mulVec_sub, dotProduct_sub] at hdot_nonneg
    have hquad_le : vNeg ⬝ᵥ G.mulVec vNeg ≤ 0 := by linarith
    by_contra hne
    exact hquad_le.not_gt (by simpa using hG.dotProduct_mulVec_pos hne)
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦ by
    have hk0 : max (-v k) 0 = 0 := congr_fun hvNeg_zero k
    linarith [le_max_left (-v k) 0]
  have hrow_eq : ∀ k, (-G (cyclicPrev k) (cyclicNext (cyclicPrev k))) * v (cyclicPrev k) +
      (-G k (cyclicNext k)) * v (cyclicNext k) = v k - 1 := fun k ↦ by
    have hn2 : 2 ≤ n := by omega
    have hvk1 : (G.mulVec v) k = 1 := congr_fun hv k
    let t : Finset (Fin n) := {k, cyclicPrev k, cyclicNext k}
    have hsum : (G.mulVec v) k = ∑ j ∈ t, G k j * v j := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.sum_subset (Finset.subset_univ t) fun j _ hjt ↦ ?_).symm
      simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or] at hjt
      rw [hnonadj k j hjt.1 hjt.2.1 hjt.2.2, zero_mul]
    have hnot_mem1 : k ∉ ({cyclicPrev k, cyclicNext k} : Finset (Fin n)) := by
      simp [(cyclicPrev_ne_self hn2 k).symm, (cyclicNext_ne_self hn2 k).symm]
    rw [hsum, Finset.sum_insert hnot_mem1, Finset.sum_pair (cyclicPrev_ne_cyclicNext hn k),
      hdiag k, hsymm k (cyclicPrev k)] at hvk1
    simpa only [cyclicNext_cyclicPrev] using by linarith
  have hv_ge_one : ∀ k, 1 ≤ v k := fun k ↦ by
    nlinarith [hrow_eq k, hv_nonneg (cyclicPrev k), hv_nonneg (cyclicNext k),
      neg_pos.mpr (hadj (cyclicPrev k)), neg_pos.mpr (hadj k)]
  refine ⟨fun k ↦ ?_, hrow_eq⟩
  nlinarith [hrow_eq k, hv_ge_one (cyclicPrev k), hv_ge_one (cyclicNext k),
    neg_pos.mpr (hadj (cyclicPrev k)), neg_pos.mpr (hadj k)]

private lemma sqrt_one_add_sq_le (u : ℝ) (hu : 0 ≤ u) : Real.sqrt (1 + u ^ 2) ≤ 1 + u := by
  rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩

private lemma exists_fixedPoint_cyclicMap {n : ℕ} {c v : Fin n → ℝ}
    (hc : ∀ k, 0 < c k) (hv : ∀ k, 1 < v k)
    (hrow : ∀ k, c (cyclicPrev k) * v (cyclicPrev k) + c k * v (cyclicNext k) = v k - 1) :
    ∃ x : Fin n → ℝ, (∀ k, 1 < x k) ∧
      ∀ k, (1 / 2 : ℝ) * Real.sqrt (1 + 4 * (c (cyclicPrev k)) ^ 2 * x (cyclicPrev k) * x k) +
        (1 / 2 : ℝ) * Real.sqrt (1 + 4 * (c k) ^ 2 * x k * x (cyclicNext k)) = x k := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun x k ↦
    (1 / 2 : ℝ) *
      Real.sqrt (1 + 4 * (c (cyclicPrev k)) ^ 2 * max 0 (x (cyclicPrev k)) * max 0 (x k)) +
    (1 / 2 : ℝ) * Real.sqrt (1 + 4 * (c k) ^ 2 * max 0 (x k) * max 0 (x (cyclicNext k)))
  have hcont : Continuous T := continuous_pi fun _ ↦ by fun_prop
  have hmono_term : ∀ (j₁ j₂ : Fin n) {x z : Fin n → ℝ}, x ≤ z →
      1 + 4 * (c j₁) ^ 2 * max 0 (x j₁) * max 0 (x j₂) ≤
        1 + 4 * (c j₁) ^ 2 * max 0 (z j₁) * max 0 (z j₂) := fun j₁ j₂ {x z} hxz ↦ by
    have hprod : max 0 (x j₁) * max 0 (x j₂) ≤ max 0 (z j₁) * max 0 (z j₂) :=
      mul_le_mul (max_le_max_left 0 (hxz j₁)) (max_le_max_left 0 (hxz j₂))
        (le_max_left 0 _) (le_max_left 0 _)
    have hscale : 0 ≤ 4 * (c j₁) ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hprod hscale]
  have hmono : Monotone T := fun x z hxz k ↦ by
    dsimp only [T]
    linarith [Real.sqrt_le_sqrt (hmono_term (cyclicPrev k) k hxz),
      Real.sqrt_le_sqrt (hmono_term k (cyclicNext k) hxz)]
  let oneVec : Fin n → ℝ := fun _ ↦ 1
  have hT_one_gt : ∀ k, 1 < T oneVec k := fun k ↦ by
    dsimp only [T, oneVec]
    rw [max_eq_right zero_le_one]
    have hc1 := hc (cyclicPrev k)
    have hc2 := hc k
    have hs1 : 1 < Real.sqrt (1 + 4 * (c (cyclicPrev k)) ^ 2 * 1 * 1) := by
      conv_lhs => rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    have hs2 : 1 < Real.sqrt (1 + 4 * (c k) ^ 2 * 1 * 1) := by
      conv_lhs => rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
    linarith
  let y : Fin n → ℝ := fun k ↦ (v k) ^ 2
  have hT_y_le : T y ≤ y := fun k ↦ by
    dsimp only [T, y]
    have hv_pos : ∀ j, 0 < v j := fun j ↦ zero_lt_one.trans (hv j)
    have hmax_y : ∀ j, max 0 ((v j) ^ 2) = (v j) ^ 2 := fun j ↦ max_eq_right (sq_nonneg _)
    rw [hmax_y (cyclicPrev k), hmax_y k, hmax_y (cyclicNext k)]
    have hb1 : Real.sqrt (1 + 4 * (c (cyclicPrev k)) ^ 2 * (v (cyclicPrev k)) ^ 2 * (v k) ^ 2) ≤
        1 + 2 * c (cyclicPrev k) * v (cyclicPrev k) * v k := by
      rw [show 1 + 4 * (c (cyclicPrev k)) ^ 2 * (v (cyclicPrev k)) ^ 2 * (v k) ^ 2 =
        1 + (2 * c (cyclicPrev k) * v (cyclicPrev k) * v k) ^ 2 by ring]
      exact sqrt_one_add_sq_le _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (hc (cyclicPrev k)).le) (hv_pos (cyclicPrev k)).le) (hv_pos k).le)
    have hb2 : Real.sqrt (1 + 4 * (c k) ^ 2 * (v k) ^ 2 * (v (cyclicNext k)) ^ 2) ≤
        1 + 2 * c k * v k * v (cyclicNext k) := by
      rw [show 1 + 4 * (c k) ^ 2 * (v k) ^ 2 * (v (cyclicNext k)) ^ 2 =
        1 + (2 * c k * v k * v (cyclicNext k)) ^ 2 by ring]
      exact sqrt_one_add_sq_le _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hc k).le)
        (hv_pos k).le) (hv_pos (cyclicNext k)).le)
    nlinarith [hrow k, hv k]
  let xm : ℕ → Fin n → ℝ := fun m ↦ T^[m] oneVec
  have hxm_step : ∀ m, xm m ≤ xm (m + 1) := by
    intro m; induction m with
    | zero => exact fun k ↦ (hT_one_gt k).le
    | succ m ih => simpa only [xm, Function.iterate_succ_apply'] using hmono ih
  have hxm_bdd : ∀ m, xm m ≤ y := by
    intro m; induction m with
    | zero => intro k; change (1 : ℝ) ≤ (v k) ^ 2; nlinarith [hv k]
    | succ m ih =>
      calc xm (m + 1) = T (xm m) := Function.iterate_succ_apply' T m oneVec
        _ ≤ T y := hmono ih
        _ ≤ y := hT_y_le
  have hbdd_range : ∀ k, BddAbove (Set.range fun m ↦ xm m k) := fun k ↦
    ⟨y k, by rintro _ ⟨m, rfl⟩; exact hxm_bdd m k⟩
  let xStar : Fin n → ℝ := fun k ↦ ⨆ m : ℕ, xm m k
  have hxStar_gt : ∀ k, 1 < xStar k := fun k ↦
    (hT_one_gt k).trans_le (le_ciSup (hbdd_range k) 1)
  have htendsto : Filter.Tendsto xm Filter.atTop (nhds xStar) :=
    tendsto_pi_nhds.mpr fun k ↦
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m ↦ hxm_step m k) (hbdd_range k)
  have hshift_lim : Filter.Tendsto (fun m ↦ T (xm m)) Filter.atTop (nhds xStar) := by
    simpa only [xm, Function.iterate_succ_apply'] using
      (Filter.tendsto_add_atTop_iff_nat 1).mpr htendsto
  have hfixed : T xStar = xStar :=
    tendsto_nhds_unique ((hcont.tendsto xStar).comp htendsto) hshift_lim
  refine ⟨xStar, hxStar_gt, fun k ↦ ?_⟩
  have hfk : T xStar k = xStar k := congr_fun hfixed k
  have hmax_pos : ∀ j, max 0 (xStar j) = xStar j := fun j ↦
    max_eq_right (zero_le_one.trans (hxStar_gt j).le)
  dsimp only [T] at hfk
  rwa [hmax_pos (cyclicPrev k), hmax_pos k, hmax_pos (cyclicNext k)] at hfk
private lemma cosh_arsinh_inv_div_sinh_arsinh_inv {w : ℝ} (hw : 0 < w) :
    Real.cosh (Real.arsinh (1 / w)) / Real.sinh (Real.arsinh (1 / w)) =
      Real.sqrt (1 + w ^ 2) := by
  rw [Real.cosh_arsinh, Real.sinh_arsinh, div_div_eq_mul_div, div_one]
  calc
    Real.sqrt (1 + (1 / w) ^ 2) * w =
        Real.sqrt (1 + (1 / w) ^ 2) * Real.sqrt (w ^ 2) := by rw [Real.sqrt_sq hw.le]
    _ = Real.sqrt ((1 + (1 / w) ^ 2) * w ^ 2) := (Real.sqrt_mul (by positivity) (w ^ 2)).symm
    _ = Real.sqrt (1 + w ^ 2) := by
      congr 1; have hw_ne : w ≠ 0 := hw.ne'; field_simp; ring

/-- **Cyclic Gram realization theorem**: for `3 ≤ n` and any positive-definite `n × n` matrix `G`
with unit diagonal (`G k k = 1`), strictly negative cyclic-adjacent entries
(`G k (cyclicNext k) < 0`), and vanishing non-adjacent entries, there exist strictly positive
Lorentzian angles `φ : Fin n → ℝ` and strictly positive diagonal scaling weights `d : Fin n → ℝ`
such that `coareaMatrix φ k j = d k * d j * G k j` for all `k, j : Fin n`. -/
theorem exists_angles_coareaMatrix_eq_diag_mul_gram {n : ℕ} (hn : 3 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hdiag : ∀ k, G k k = 1)
    (hadj : ∀ k, G k (cyclicNext k) < 0)
    (hnonadj : ∀ k j, j ≠ k → j ≠ cyclicPrev k → j ≠ cyclicNext k → G k j = 0) :
    ∃ (φ d : Fin n → ℝ), (∀ k, 0 < φ k) ∧ (∀ k, 0 < d k) ∧
      ∀ k j, coareaMatrix φ k j = d k * d j * G k j := by
  have hn2 : 2 ≤ n := by omega
  have hsymm : ∀ i j, G i j = G j i := fun i j ↦ by simpa using (hG.isHermitian.apply i j).symm
  obtain ⟨v, hv⟩ := exists_mulVec_eq_one_of_posDef hG
  obtain ⟨hv_gt, hrow⟩ := mulVec_one_gt_one_of_cyclic_mMatrix hn hG hdiag hadj hnonadj hv
  let c : Fin n → ℝ := fun k ↦ -G k (cyclicNext k)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ neg_pos.mpr (hadj k)
  obtain ⟨xStar, hxStar_gt, hxStar_fix⟩ := exists_fixedPoint_cyclicMap hc_pos hv_gt hrow
  have hxStar_pos : ∀ k, 0 < xStar k := fun k ↦ zero_lt_one.trans (hxStar_gt k)
  let d : Fin n → ℝ := fun k ↦ Real.sqrt (xStar k)
  have hd_pos : ∀ k, 0 < d k := fun k ↦ Real.sqrt_pos.mpr (hxStar_pos k)
  have hd_sq : ∀ k, (d k) ^ 2 = xStar k := fun k ↦ Real.sq_sqrt (hxStar_pos k).le
  let w : Fin n → ℝ := fun k ↦ 2 * c k * d k * d (cyclicNext k)
  have hw_pos : ∀ k, 0 < w k := fun k ↦
    mul_pos (mul_pos (mul_pos two_pos (hc_pos k)) (hd_pos k)) (hd_pos (cyclicNext k))
  let φ : Fin n → ℝ := fun k ↦ Real.arsinh (1 / w k)
  have hφ_pos : ∀ k, 0 < φ k := fun k ↦ Real.arsinh_pos_iff.mpr (div_pos one_pos (hw_pos k))
  have hw_sq : ∀ k, (w k) ^ 2 = 4 * (c k) ^ 2 * xStar k * xStar (cyclicNext k) := fun k ↦ by
    calc
      (w k) ^ 2 = 4 * (c k) ^ 2 * (d k) ^ 2 * (d (cyclicNext k)) ^ 2 := by dsimp only [w]; ring
      _ = 4 * (c k) ^ 2 * xStar k * xStar (cyclicNext k) := by rw [hd_sq, hd_sq]
  refine ⟨φ, d, hφ_pos, hd_pos, fun k j ↦ ?_⟩
  rcases eq_or_ne j k with rfl | hjk
  · rw [coareaMatrix_diag hn2 φ j, hdiag j]
    dsimp only [φ]
    rw [cosh_arsinh_inv_div_sinh_arsinh_inv (hw_pos (cyclicPrev j)),
      cosh_arsinh_inv_div_sinh_arsinh_inv (hw_pos j), hw_sq (cyclicPrev j), hw_sq j]
    simp only [cyclicNext_cyclicPrev]
    have hdj : d j * d j * 1 = xStar j := by
      calc d j * d j * 1 = (d j) ^ 2 := by ring
        _ = xStar j := hd_sq j
    linarith [hxStar_fix j]
  · rcases eq_or_ne j (cyclicPrev k) with rfl | hprev
    · rw [coareaMatrix_cyclicPrev hn φ k]
      dsimp only [φ]
      rw [Real.sinh_arsinh]
      have hw_ne : w (cyclicPrev k) ≠ 0 := (hw_pos (cyclicPrev k)).ne'
      have hG_prev : G k (cyclicPrev k) = -c (cyclicPrev k) := by
        rw [hsymm k (cyclicPrev k)]; dsimp only [c]; rw [cyclicNext_cyclicPrev, neg_neg]
      have hw_prev : w (cyclicPrev k) = 2 * c (cyclicPrev k) * d (cyclicPrev k) * d k := by
        dsimp only [w]; rw [cyclicNext_cyclicPrev]
      rw [hG_prev]; field_simp; rw [hw_prev]; ring
    · rcases eq_or_ne j (cyclicNext k) with rfl | hnext
      · rw [coareaMatrix_cyclicNext hn φ k]
        dsimp only [φ]
        rw [Real.sinh_arsinh]
        have hw_ne : w k ≠ 0 := (hw_pos k).ne'
        have hG_next : G k (cyclicNext k) = -c k := by dsimp only [c]; ring
        rw [hG_next]; field_simp; dsimp only [w]; ring
      · rw [coareaMatrix_of_nonadj φ hjk hprev hnext, hnonadj k j hjk hprev hnext, mul_zero]
end Realization
end
end Papers.arxiv_1111_3511
