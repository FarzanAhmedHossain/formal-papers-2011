module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Wenlei, Zhu Jun, "Jordan product
   determined points in matrix algebras", arXiv:1111.4108, https://arxiv.org/abs/1111.4108.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.BilinearMap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Jordan Product Determined Points in Matrix Algebras: Core Definitions and Reduction

This module introduces the core definitions, Lemma 2.1, and the shared matrix-unit reduction
(Step 3 of Theorem 2.2) from Yang Wenlei and Zhu Jun, *Jordan product determined points in matrix
algebras* (`arXiv:1111.4108`):

1. **Square span and Jordan product determined points**: the submodule `matrixSquare R n`
   representing $M_n(R)^2$ and the predicate `IsJordanProductDeterminedPoint` encoding
   equivalence of conditions (i) and (ii) for every symmetric `R`-bilinear map into an `R`-module.
2. **Lemma 2.1**: `isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero` characterizing Jordan
   product determined points via vanishing on finite sums $\sum_{t=1}^l x_t \circ y_t = 0$.
3. **Shared matrix-unit reduction**: `sum_apply_eq_zero_of_single_relations` proving condition
   (iii) for any symmetric `R`-bilinear map satisfying the three matrix-unit relations (21), (22),
   and (23) when `3 ≤ n` and `2` is invertible in `R`.

## Main declarations

* `Papers.arxiv_1111_4108.matrixSquare`, `Papers.arxiv_1111_4108.matrixSquare_eq_top`:
  the span of matrix products $M_n(R)^2$ and its equality with $M_n(R)$.
* `Papers.arxiv_1111_4108.IsJordanProductDeterminedPoint`,
  `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_iff`,
  `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_iff_linearMap`:
  Jordan product determined points in $M_n(R)$.
* `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero`,
  `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_iff_of_isUnit_six`:
  Lemma 2.1.
* `Papers.arxiv_1111_4108.sum_apply_eq_zero_of_single_relations`:
  shared Step-3 reduction from matrix-unit identities (21)-(23) to condition (iii).

## Source correspondence

* `main.tex` lines 18-20, 34, 38: definitions of $M_n(R)^2$,
  Jordan product $x \circ y = xy + yx$, and Jordan product determined point.
* `main.tex` lines 46-48: Lemma 2.1.
* `main.tex` lines 141-175, 178: Step 3 reduction from (21)-(23).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_1111_4108

section CoreDefinitions

/-- The `R`-submodule `M_n(R)^2`, defined as the `R`-linear span of all matrix products `x * y`
with `x, y : Matrix (Fin n) (Fin n) R` (`main.tex:34`). -/
def matrixSquare (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) :=
  Submodule.span R {z : Matrix (Fin n) (Fin n) R | ∃ x y : Matrix (Fin n) (Fin n) R, x * y = z}

/-- Definitional unfolding of `matrixSquare`. -/
theorem matrixSquare_def (R : Type*) [CommRing R] (n : ℕ) :
    matrixSquare R n =
      Submodule.span R {z : Matrix (Fin n) (Fin n) R | ∃ x y, x * y = z} := by
  rfl

/-- Since `Matrix (Fin n) (Fin n) R` is unital, `matrixSquare R n` equals the whole algebra `⊤`. -/
@[simp]
theorem matrixSquare_eq_top (R : Type*) [CommRing R] (n : ℕ) :
    matrixSquare R n = ⊤ := by
  rw [eq_top_iff]
  intro z _
  exact Submodule.subset_span ⟨1, z, one_mul z⟩

/-- Every matrix `z : Matrix (Fin n) (Fin n) R` belongs to `matrixSquare R n`. -/
theorem mem_matrixSquare {R : Type*} [CommRing R] {n : ℕ} (z : Matrix (Fin n) (Fin n) R) :
    z ∈ matrixSquare R n := by
  rw [matrixSquare_eq_top]
  exact Submodule.mem_top

/-- Every Jordan product `x * y + y * x` belongs to `matrixSquare R n`. -/
theorem jordanMul_mem_matrixSquare {R : Type*} [CommRing R] {n : ℕ}
    (x y : Matrix (Fin n) (Fin n) R) :
    x * y + y * x ∈ matrixSquare R n :=
  mem_matrixSquare (x * y + y * x)

/-- A matrix `A : Matrix (Fin n) (Fin n) R` is a **Jordan product determined point**
(`main.tex:18-20, 38`) if for every `R`-module `X : Type v` and every symmetric `R`-bilinear map
`φ`, constancy of `φ x y` on pairs satisfying `x * y + y * x = A` is equivalent to `φ` factoring
through `matrixSquare R n` via an `R`-linear map `T`. -/
def IsJordanProductDeterminedPoint.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (X : Type v) [AddCommGroup X] [Module R X]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
    (∀ x y, φ x y = φ y x) →
      ((∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) ↔
        ∃ T : matrixSquare R n →ₗ[R] X,
          ∀ x y, φ x y = T ⟨x * y + y * x, jordanMul_mem_matrixSquare x y⟩)

/-- Definitional unfolding of `IsJordanProductDeterminedPoint`. -/
theorem isJordanProductDeterminedPoint_def.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsJordanProductDeterminedPoint.{u, v} A =
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
        (∀ x y, φ x y = φ y x) →
          ((∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) ↔
            ∃ T : matrixSquare R n →ₗ[R] X,
              ∀ x y, φ x y = T ⟨x * y + y * x, jordanMul_mem_matrixSquare x y⟩) := by
  rfl

/-- Characterization of `IsJordanProductDeterminedPoint`. -/
@[simp, grind =]
theorem isJordanProductDeterminedPoint_iff.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsJordanProductDeterminedPoint.{u, v} A ↔
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
        (∀ x y, φ x y = φ y x) →
          ((∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) ↔
            ∃ T : matrixSquare R n →ₗ[R] X,
              ∀ x y, φ x y = T ⟨x * y + y * x, jordanMul_mem_matrixSquare x y⟩) := by
  rw [isJordanProductDeterminedPoint_def]

/-- Equivalence between factoring through `matrixSquare R n` and factoring through an `R`-linear
map on `Matrix (Fin n) (Fin n) R`. -/
theorem exists_linearMap_matrixSquare_iff {R : Type*} [CommRing R] {n : ℕ}
    {X : Type*} [AddCommGroup X] [Module R X]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X) :
    (∃ T : matrixSquare R n →ₗ[R] X,
        ∀ x y, φ x y = T ⟨x * y + y * x, jordanMul_mem_matrixSquare x y⟩) ↔
      ∃ T : Matrix (Fin n) (Fin n) R →ₗ[R] X, ∀ x y, φ x y = T (x * y + y * x) := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T.comp (LinearMap.id.codRestrict (matrixSquare R n) fun z ↦ mem_matrixSquare z),
      fun x y ↦ ?_⟩
    rw [hT x y]
    rfl
  · rintro ⟨T, hT⟩
    exact ⟨T.comp (matrixSquare R n).subtype, fun x y ↦ hT x y⟩

/-- Characterization of `IsJordanProductDeterminedPoint` using `R`-linear maps on `M_n(R)`. -/
theorem isJordanProductDeterminedPoint_iff_linearMap.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsJordanProductDeterminedPoint.{u, v} A ↔
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
        (∀ x y, φ x y = φ y x) →
          ((∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) ↔
            ∃ T : Matrix (Fin n) (Fin n) R →ₗ[R] X, ∀ x y, φ x y = T (x * y + y * x)) := by
  simp only [isJordanProductDeterminedPoint_iff, exists_linearMap_matrixSquare_iff]

end CoreDefinitions

section InvertibleHelpers

/-- In a commutative ring where `6` is a unit, `2` is a unit. -/
theorem isUnit_two_of_isUnit_six {R : Type*} [CommRing R] (h6 : IsUnit (6 : R)) :
    IsUnit (2 : R) := by
  have hmul : (2 : R) * 3 = 6 := by norm_num
  rw [← hmul] at h6
  exact isUnit_of_mul_isUnit_left h6

/-- In a commutative ring where `6` is a unit, `3` is a unit. -/
theorem isUnit_three_of_isUnit_six {R : Type*} [CommRing R] (h6 : IsUnit (6 : R)) :
    IsUnit (3 : R) := by
  have hmul : (2 : R) * 3 = 6 := by norm_num
  rw [← hmul] at h6
  exact isUnit_of_mul_isUnit_right h6

/-- In a commutative ring where `6` is a unit, `4` is a unit. -/
theorem isUnit_four_of_isUnit_six {R : Type*} [CommRing R] (h6 : IsUnit (6 : R)) :
    IsUnit (4 : R) := by
  have h2 := isUnit_two_of_isUnit_six h6
  have hmul : (2 : R) * 2 = 4 := by norm_num
  rw [← hmul]
  exact h2.mul h2

/-- Cancellation of `(2 : R) • _` in an `R`-module when `IsUnit (2 : R)`. -/
theorem smul_two_cancel {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h2 : IsUnit (2 : R)) {x y : X} (h : (2 : R) • x = (2 : R) • y) : x = y := by
  obtain ⟨u, hu⟩ := h2
  have hu' : (u : R) = 2 := hu
  have h1 := congrArg (fun z : X ↦ (u⁻¹ : Rˣ) • z) h
  simpa only [← smul_assoc, Units.smul_def, smul_eq_mul, ← hu', Units.inv_mul, one_smul] using h1

/-- Cancellation of `(3 : R) • _` in an `R`-module when `IsUnit (3 : R)`. -/
theorem smul_three_cancel {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h3 : IsUnit (3 : R)) {x y : X} (h : (3 : R) • x = (3 : R) • y) : x = y := by
  obtain ⟨u, hu⟩ := h3
  have hu' : (u : R) = 3 := hu
  have h1 := congrArg (fun z : X ↦ (u⁻¹ : Rˣ) • z) h
  simpa only [← smul_assoc, Units.smul_def, smul_eq_mul, ← hu', Units.inv_mul, one_smul] using h1

/-- Cancellation of `(4 : R) • _` in an `R`-module when `IsUnit (4 : R)`. -/
theorem smul_four_cancel {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h4 : IsUnit (4 : R)) {x y : X} (h : (4 : R) • x = (4 : R) • y) : x = y := by
  obtain ⟨u, hu⟩ := h4
  have hu' : (u : R) = 4 := hu
  have h1 := congrArg (fun z : X ↦ (u⁻¹ : Rˣ) • z) h
  simpa only [← smul_assoc, Units.smul_def, smul_eq_mul, ← hu', Units.inv_mul, one_smul] using h1

/-- Cancellation of `((2 : R) • _)` vanishing when `IsUnit (2 : R)`. -/
theorem eq_zero_of_two_smul_eq_zero {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h2 : IsUnit (2 : R)) {x : X} (h : (2 : R) • x = 0) : x = 0 :=
  smul_two_cancel h2 (h.trans (smul_zero (2 : R)).symm)

/-- Cancellation of `((3 : R) • _)` vanishing when `IsUnit (3 : R)`. -/
theorem eq_zero_of_three_smul_eq_zero {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h3 : IsUnit (3 : R)) {x : X} (h : (3 : R) • x = 0) : x = 0 :=
  smul_three_cancel h3 (h.trans (smul_zero (3 : R)).symm)

/-- Cancellation of `((4 : R) • _)` vanishing when `IsUnit (4 : R)`. -/
theorem eq_zero_of_four_smul_eq_zero {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]
    (h4 : IsUnit (4 : R)) {x : X} (h : (4 : R) • x = 0) : x = 0 :=
  smul_four_cancel h4 (h.trans (smul_zero (4 : R)).symm)

end InvertibleHelpers

section Lemma21

/-- Lemma 2.1 (`main.tex:46-48`): over a commutative ring `R` with `2` invertible, a matrix `A` is a
Jordan product determined point if and only if every symmetric `R`-bilinear map `φ` constant on
pairs satisfying `x * y + y * x = A` vanishes on finite sums `∑ t, φ (x t) (y t)` whenever
`∑ t, (x t * y t + y t * x t) = 0`. -/
theorem isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero.{u, v} {R : Type u} [CommRing R]
    (h2 : IsUnit (2 : R)) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsJordanProductDeterminedPoint.{u, v} A ↔
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
        (∀ x y, φ x y = φ y x) →
        (∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) →
          ∀ (l : ℕ) (x y : Fin l → Matrix (Fin n) (Fin n) R),
            (∑ t : Fin l, (x t * y t + y t * x t)) = 0 →
              (∑ t : Fin l, φ (x t) (y t)) = 0 := by
  rw [isJordanProductDeterminedPoint_iff]
  constructor
  · intro h X _ _ φ hsymm hconst l x y hsum
    obtain ⟨T, hT⟩ := (h X φ hsymm).mp hconst
    calc
      (∑ t : Fin l, φ (x t) (y t))
        = ∑ t : Fin l, T ⟨x t * y t + y t * x t, jordanMul_mem_matrixSquare (x t) (y t)⟩ := by
          refine Finset.sum_congr rfl fun t _ ↦ hT (x t) (y t)
      _ = T ⟨∑ t : Fin l, (x t * y t + y t * x t),
            mem_matrixSquare (∑ t : Fin l, (x t * y t + y t * x t))⟩ := by
          rw [← map_sum]
          congr 1
          exact Subtype.ext (Submodule.coe_sum (matrixSquare R n)
            (fun t ↦ ⟨x t * y t + y t * x t, jordanMul_mem_matrixSquare (x t) (y t)⟩) Finset.univ)
      _ = T 0 := by
          congr 1
          exact Subtype.ext hsum
      _ = 0 := map_zero T
  · intro h X _ _ φ hsymm
    constructor
    · intro hconst
      obtain ⟨u2, hu2⟩ := h2
      have h2inv : (u2⁻¹ : Rˣ).val * 2 = 1 := by
        rw [← hu2]
        exact Units.inv_mul u2
      let halfOne : Matrix (Fin n) (Fin n) R := (u2⁻¹ : Rˣ).val • (1 : Matrix (Fin n) (Fin n) R)
      let T : matrixSquare R n →ₗ[R] X :=
        (φ halfOne).comp (matrixSquare R n).subtype
      refine ⟨T, fun x y ↦ ?_⟩
      let x' : Fin 2 → Matrix (Fin n) (Fin n) R := ![x, -halfOne]
      let y' : Fin 2 → Matrix (Fin n) (Fin n) R := ![y, x * y + y * x]
      have hsum : (∑ t : Fin 2, (x' t * y' t + y' t * x' t)) = 0 := by
        rw [Fin.sum_univ_two]
        simp only [x', y', Matrix.cons_val_zero, Matrix.cons_val_one]
        have hhalf : halfOne * (x * y + y * x) + (x * y + y * x) * halfOne = x * y + y * x := by
          simp only [halfOne, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← two_smul R,
            ← smul_assoc, smul_eq_mul, mul_comm (2 : R) (u2⁻¹ : Rˣ).val, h2inv, one_smul]
        rw [neg_mul, mul_neg, ← neg_add, hhalf]
        abel
      have hvan := h X φ hsymm hconst 2 x' y' hsum
      rw [Fin.sum_univ_two] at hvan
      simp only [x', y', Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
        LinearMap.neg_apply] at hvan
      rw [← add_neg_eq_zero]
      exact hvan
    · rintro ⟨T, hT⟩
      refine ⟨T ⟨A, mem_matrixSquare A⟩, fun x y hxy ↦ ?_⟩
      rw [hT x y]
      congr 1
      exact Subtype.ext hxy

/-- Lemma 2.1 (`main.tex:46-48`): over a commutative ring `R` with `6` invertible, a matrix `A` is a
Jordan product determined point if and only if every symmetric `R`-bilinear map `φ` constant on
pairs satisfying `x * y + y * x = A` vanishes on finite sums `∑ t, φ (x t) (y t)` whenever
`∑ t, (x t * y t + y t * x t) = 0`. -/
theorem isJordanProductDeterminedPoint_iff_of_isUnit_six.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsJordanProductDeterminedPoint.{u, v} A ↔
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X),
        (∀ x y, φ x y = φ y x) →
        (∃ w : X, ∀ x y, x * y + y * x = A → φ x y = w) →
          ∀ (l : ℕ) (x y : Fin l → Matrix (Fin n) (Fin n) R),
            (∑ t : Fin l, (x t * y t + y t * x t)) = 0 →
              (∑ t : Fin l, φ (x t) (y t)) = 0 :=
  isJordanProductDeterminedPoint_iff_sum_jordanMul_eq_zero (isUnit_two_of_isUnit_six h6) A

end Lemma21

section MatrixUnitReduction

/-- Product of two standard matrix units `Matrix.single i j (1 : R) * Matrix.single k m (1 : R)`. -/
theorem single_one_mul_single_one {R : Type*} [CommRing R] {n : ℕ} (i j k m : Fin n) :
    Matrix.single i j (1 : R) * Matrix.single k m 1 =
      if j = k then Matrix.single i m 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    rw [Matrix.single_mul_single_same, mul_one]
  · exact Matrix.single_mul_single_of_ne 1 i j k hjk 1

/-- In `Fin n` with `3 ≤ n`, given any two indices `i, m : Fin n`, there is a third index
`k : Fin n` distinct from both `i` and `m`. -/
theorem exists_ne_ne {n : ℕ} (hn : 3 ≤ n) (i m : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ m := by
  have hlt : ({i, m} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hcard : ({i, m} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

/-- In `Fin n` with `4 ≤ n`, given any three indices `i, j, m : Fin n`, there is a fourth index
`k : Fin n` distinct from `i`, `j`, and `m`. -/
theorem exists_ne_ne_ne {n : ℕ} (hn : 4 ≤ n) (i j m : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ k ≠ m := by
  have hlt : ({i, j, m} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 : ({i, j, m} : Finset (Fin n)).card ≤ ({j, m} : Finset (Fin n)).card + 1 :=
      Finset.card_insert_le i {j, m}
    have h2 : ({j, m} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2.1, hk.2.2⟩

/-- For `3 ≤ n` and `2` invertible in `R`, any symmetric `R`-bilinear map `φ` satisfying the
matrix-unit vanishing, chain, and diagonal-swap relations vanishes on every finite sum
`∑ t, φ (x t) (y t)` whenever `∑ t, (x t * y t + y t * x t) = 0`. -/
theorem sum_apply_eq_zero_of_single_relations {R X : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    {n : ℕ} (hn : 3 ≤ n) [AddCommGroup X] [Module R X]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X)
    (hsymm : ∀ x y, φ x y = φ y x)
    (h21 : ∀ i j k m : Fin n, i ≠ m → j ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single k m 1) = 0)
    (h22 : ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      φ (Matrix.single i j (1 : R)) (Matrix.single j k 1) =
        φ (Matrix.single i k 1) (Matrix.single k k 1) ∧
      φ (Matrix.single i k 1) (Matrix.single k k 1) =
        φ (Matrix.single i i 1) (Matrix.single i k 1))
    (h23 : ∀ i j : Fin n, i ≠ j →
      (2 : R) • φ (Matrix.single i j (1 : R)) (Matrix.single j i 1) =
        φ (Matrix.single i i 1) (Matrix.single i i 1) +
          φ (Matrix.single j j 1) (Matrix.single j j 1))
    {l : ℕ} (x y : Fin l → Matrix (Fin n) (Fin n) R)
    (hsum : (∑ t : Fin l, (x t * y t + y t * x t)) = 0) :
    (∑ t : Fin l, φ (x t) (y t)) = 0 := by
  have h22_diag : ∀ i m : Fin n, i ≠ m →
      φ (Matrix.single i i (1 : R)) (Matrix.single i m 1) =
        φ (Matrix.single i m 1) (Matrix.single m m 1) := by
    intro i m him
    obtain ⟨j, hji, hjm⟩ := exists_ne_ne hn i m
    exact (h22 i j m hji.symm hjm him).2.symm
  have h22_all : ∀ i j m : Fin n, i ≠ m →
      φ (Matrix.single i j (1 : R)) (Matrix.single j m 1) =
        φ (Matrix.single i m 1) (Matrix.single m m 1) := by
    intro i j m him
    by_cases hji : j = i
    · subst j
      exact h22_diag i m him
    · by_cases hjm : j = m
      · subst j
        rfl
      · exact (h22 i j m (Ne.symm hji) hjm him).1
  have h22_all_symm : ∀ i j m : Fin n, i ≠ m →
      φ (Matrix.single j m (1 : R)) (Matrix.single i j 1) =
        φ (Matrix.single i m 1) (Matrix.single m m 1) := by
    intro i j m him
    rw [hsymm, h22_all i j m him]
  have hcoord : ∀ i m : Fin n,
      (∑ t : Fin l, ∑ j : Fin n, (x t i j * y t j m + y t i j * x t j m)) = 0 := by
    intro i m
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦ M i m) hsum
    simpa only [Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Finset.sum_add_distrib] using h0
  have hdecomp : ∀ (t : Fin l),
      φ (x t) (y t) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n,
        (x t i j * y t k m) • φ (Matrix.single i j 1) (Matrix.single k m 1) := by
    intro t
    have hx : x t = ∑ i : Fin n, ∑ j : Fin n, (x t i j) • Matrix.single i j (1 : R) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (x t)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hy : y t = ∑ k : Fin n, ∑ m : Fin n, (y t k m) • Matrix.single k m (1 : R) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (y t)]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hsplit_t : ∀ t : Fin l,
      φ (x t) (y t) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
            (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) +
        (∑ i : Fin n, ∑ j : Fin n,
            (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1)) := by
    intro t
    rw [hdecomp t]
    have hinner : ∀ i j : Fin n,
        (∑ k : Fin n, ∑ m : Fin n,
            (x t i j * y t k m) • φ (Matrix.single i j 1) (Matrix.single k m 1)) =
          (∑ m ∈ Finset.univ.erase i,
              (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) +
          (∑ k ∈ Finset.univ.erase j,
              (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) +
          (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1) := by
      intro i j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hm_split :
          (∑ m : Fin n, (x t i j * y t j m) • φ (Matrix.single i j 1) (Matrix.single j m 1)) =
            (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1) +
            ∑ m ∈ Finset.univ.erase i,
              (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
        rw [h22_all i j m hmi.symm]
      have hk_split :
          (∑ k ∈ Finset.univ.erase j, ∑ m : Fin n,
              (x t i j * y t k m) • φ (Matrix.single i j 1) (Matrix.single k m 1)) =
            ∑ k ∈ Finset.univ.erase j,
              (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest :
            (∑ m ∈ Finset.univ.erase i,
                (x t i j * y t k m) • φ (Matrix.single i j 1) (Matrix.single k m 1)) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          rw [h21 i j k m hmi.symm hkj.symm, smul_zero]
        rw [hrest, add_zero, h22_all_symm k i j hkj]
      rw [hm_split, hk_split]
      abel
    simp_rw [hinner, Finset.sum_add_distrib]
  have hsum1 :
      (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
          (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) =
        ∑ i : Fin n, ∑ m ∈ Finset.univ.erase i,
          (∑ t : Fin l, ∑ j : Fin n, x t i j * y t j m) •
            φ (Matrix.single i m 1) (Matrix.single m m 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (∑ t : Fin l, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
          (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1))
        = ∑ t : Fin l, ∑ m ∈ Finset.univ.erase i, ∑ j : Fin n,
            (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1) := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
      _ = ∑ m ∈ Finset.univ.erase i, ∑ t : Fin l, ∑ j : Fin n,
            (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1) := Finset.sum_comm
      _ = ∑ m ∈ Finset.univ.erase i,
            (∑ t : Fin l, ∑ j : Fin n, x t i j * y t j m) •
              φ (Matrix.single i m 1) (Matrix.single m m 1) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Finset.sum_smul]
  have hsum2 :
      (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) =
        ∑ i : Fin n, ∑ m ∈ Finset.univ.erase i,
          (∑ t : Fin l, ∑ j : Fin n, y t i j * x t j m) •
            φ (Matrix.single i m 1) (Matrix.single m m 1) := by
    have hreidx : ∀ t : Fin l,
        (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) =
          ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, ∑ j : Fin n,
            (y t k j * x t j m) • φ (Matrix.single k m 1) (Matrix.single m m 1) := by
      intro t
      calc
        (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1))
          = ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ∑ i : Fin n,
              (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, ∑ i : Fin n,
              (y t k i * x t i m) • φ (Matrix.single k m 1) (Matrix.single m m 1) := by
            have hswap : ∀ (f : Fin n → Fin n → X),
                (∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, f k j) =
                  ∑ k : Fin n, ∑ m ∈ Finset.univ.erase k, f k m := by
              intro f
              simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
              rw [Finset.sum_comm]
            refine (hswap fun k m ↦ ∑ i : Fin n,
              (x t i m * y t k i) • φ (Matrix.single k m 1) (Matrix.single m m 1)).trans ?_
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦
              Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_comm (x t i m) (y t k i)]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finset.sum_smul]
  have hsum12 :
      (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
          (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) +
        (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) = 0 := by
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← add_smul, ← Finset.sum_add_distrib]
    have hcoeff : (∑ t : Fin l, ((∑ j : Fin n, x t i j * y t j m) +
        ∑ j : Fin n, y t i j * x t j m)) = 0 := by
      simpa only [Finset.sum_add_distrib] using hcoord i m
    rw [hcoeff, zero_smul]
  have hsum3 :
      (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n,
          (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1)) = 0 := by
    apply eq_zero_of_two_smul_eq_zero h2
    rw [Finset.smul_sum]
    simp_rw [Finset.smul_sum, smul_comm (2 : R)]
    have h23_all : ∀ i j : Fin n,
        (2 : R) • φ (Matrix.single i j (1 : R)) (Matrix.single j i 1) =
          φ (Matrix.single i i 1) (Matrix.single i i 1) +
            φ (Matrix.single j j 1) (Matrix.single j j 1) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [two_smul]
      · exact h23 i j hij
    simp_rw [h23_all, smul_add, Finset.sum_add_distrib]
    have hdiagA :
        (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n,
            (x t i j * y t j i) • φ (Matrix.single i i 1) (Matrix.single i i 1)) =
          ∑ i : Fin n, (∑ t : Fin l, ∑ j : Fin n, x t i j * y t j i) •
            φ (Matrix.single i i 1) (Matrix.single i i 1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_smul]
    have hdiagB :
        (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n,
            (x t i j * y t j i) • φ (Matrix.single j j 1) (Matrix.single j j 1)) =
          ∑ i : Fin n, (∑ t : Fin l, ∑ j : Fin n, y t i j * x t j i) •
            φ (Matrix.single i i 1) (Matrix.single i i 1) := by
      have hswap_t : ∀ t : Fin l,
          (∑ i : Fin n, ∑ j : Fin n,
              (x t i j * y t j i) • φ (Matrix.single j j 1) (Matrix.single j j 1)) =
            ∑ i : Fin n, ∑ j : Fin n,
              (y t i j * x t j i) • φ (Matrix.single i i 1) (Matrix.single i i 1) := by
        intro t
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm (x t i j) (y t j i)]
      simp_rw [hswap_t]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_smul]
    rw [hdiagA, hdiagB, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← add_smul, ← Finset.sum_add_distrib]
    have hcoeff : (∑ t : Fin l, ((∑ j : Fin n, x t i j * y t j i) +
        ∑ j : Fin n, y t i j * x t j i)) = 0 := by
      simpa only [Finset.sum_add_distrib] using hcoord i i
    rw [hcoeff, zero_smul]
  calc
    (∑ t : Fin l, φ (x t) (y t))
      = (∑ t : Fin l,
          ((∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
              (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
              (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1)) +
          (∑ i : Fin n, ∑ j : Fin n,
              (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1)))) := by
        refine Finset.sum_congr rfl fun t _ ↦ hsplit_t t
    _ = ((∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ m ∈ Finset.univ.erase i,
            (x t i j * y t j m) • φ (Matrix.single i m 1) (Matrix.single m m 1)) +
          (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
            (x t i j * y t k i) • φ (Matrix.single k j 1) (Matrix.single j j 1))) +
          (∑ t : Fin l, ∑ i : Fin n, ∑ j : Fin n,
            (x t i j * y t j i) • φ (Matrix.single i j 1) (Matrix.single j i 1)) := by
        simp only [Finset.sum_add_distrib]
    _ = 0 := by rw [hsum12, hsum3, zero_add]

end MatrixUnitReduction

end Papers.arxiv_1111_4108
