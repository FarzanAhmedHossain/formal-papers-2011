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

public import Papers.arxiv_1111_4108.Defs
public import Mathlib.Algebra.Field.Rat

import Papers.arxiv_1111_4108.DiagonalUnits
import Papers.arxiv_1111_4108.OffDiagonalUnits
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Jordan Product Determined Points: Unified Matrix Units and Section 3 Applications

This module unifies Theorems 2.2 and 2.3 and formalizes Section 3 of Yang Wenlei and Zhu Jun,
*Jordan product determined points in matrix algebras* (`arXiv:1111.4108`), together with
intended-domain joint non-vacuity checks and a counterexample to the literal wording of
Definition 3.1 / Corollary 3.2, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1111_4108.isJordanProductDeterminedPoint_single`:
  unified Theorems 2.2 and 2.3 for all matrix units `Matrix.single i j (1 : R)` (`3 ≤ n`).
* `Papers.arxiv_1111_4108.IsJordanAllMultiplicativePoint`,
  `Papers.arxiv_1111_4108.isJordanAllMultiplicativePoint_def`,
  `Papers.arxiv_1111_4108.isJordanAllMultiplicativePoint_iff`,
  `Papers.arxiv_1111_4108.isJordanAllMultiplicativePoint_of_isJordanProductDeterminedPoint`,
  `Papers.arxiv_1111_4108.isJordanAllMultiplicativePoint_single`:
  Definition 3.1 (sharp repaired statement into unital `R`-algebras `B`) and Corollary 3.2.
* `Papers.arxiv_1111_4108.IsJordanAllDerivablePoint`,
  `Papers.arxiv_1111_4108.isJordanAllDerivablePoint_def`,
  `Papers.arxiv_1111_4108.isJordanAllDerivablePoint_iff`,
  `Papers.arxiv_1111_4108.isJordanAllDerivablePoint_of_isJordanProductDeterminedPoint`,
  `Papers.arxiv_1111_4108.isJordanAllDerivablePoint_single`:
  Definition 3.3 and Corollary 3.4 for unital `M_n(R)`-bimodules compatible with `R`.
* `Papers.arxiv_1111_4108.isUnit_six_rat`,
  `Papers.arxiv_1111_4108.rat_three_isJordanProductDeterminedPoint_single`,
  `Papers.arxiv_1111_4108.rat_three_transpose_isJordanMultiplicative`,
  `Papers.arxiv_1111_4108.rat_three_innerDerivation_isJordanDerivation`:
  joint non-vacuity verifications on `Matrix (Fin 3) (Fin 3) ℚ`.
* `Papers.arxiv_1111_4108.transpose_jordanMultiplicative_not_mul`:
  disproof of the literal `"multiplicative mapping in M_n(R)"` wording in Definition 3.1 /
  Corollary 3.2 via matrix transpose on `Matrix (Fin 3) (Fin 3) ℚ`.

## Source correspondence

* `main.tex` line 38 and lines 400-436: Section 3
  (Definition 3.1, Corollary 3.2, Definition 3.3, Corollary 3.4).

## Formalization Notes

* In `main.tex` lines 38, 403, and 418-419, Definition 3.1 and
  Corollary 3.2 ask for a map into an `$M_n(R)$-module $X$` with `φ I = I` to be a
  `"multiplicative mapping in M_n(R)"`, while the proof only establishes global Jordan
  multiplicativity `φ (S * T + T * S) = φ S * φ T + φ T * φ S` inside an algebra (and
  requires `2` invertible in `R` to pass from `2 • φ T = 2 • ϕ T` at `S = I` to `φ = ϕ`).
  Moreover, matrix transpose `S ↦ Sᵀ` on `M_3(ℚ)` satisfies `φ 1 = 1` and is globally Jordan
  multiplicative, yet fails to be multiplicative (`transpose_jordanMultiplicative_not_mul`).
  `IsJordanAllMultiplicativePoint` and `isJordanAllMultiplicativePoint_single` formulate the
  sharp repaired statement into unital `R`-algebras `B` concluding global Jordan multiplicativity.
* In `main.tex` lines 38 and 419-435, Definition 3.3 and Corollary 3.4 quantify over
  `"$M_n(R)$-module $X$"` and form `φ S ∘ T + S ∘ φ T` as an `R`-bilinear map.
  `IsJordanAllDerivablePoint` makes explicit the unital left and right `M_n(R)`-module actions
  compatible with `R` (`IsScalarTower`), and cancels `2` at `S = I` via `smul_two_cancel`.
-/

public section

namespace Papers.arxiv_1111_4108

section UnifiedMainTheorem

/-- Unified main result (`main.tex:20, 38, 48, 176`): over any commutative ring `R` with `6`
invertible and `3 ≤ n`, every matrix unit `Matrix.single i j (1 : R)` is a Jordan product
determined point in `Matrix (Fin n) (Fin n) R`. -/
theorem isJordanProductDeterminedPoint_single.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsJordanProductDeterminedPoint.{u, v} (Matrix.single i j (1 : R)) := by
  by_cases hij : i = j
  · subst j
    exact isJordanProductDeterminedPoint_single_diag h6 hn i
  · exact isJordanProductDeterminedPoint_single_ne h6 hn hij

end UnifiedMainTheorem

section Section3Applications

/-- Definition 3.1 (`main.tex:38, 403`, sharp repaired statement): a matrix
`G : Matrix (Fin n) (Fin n) R` is a **Jordan all-multiplicative point** if for every unital
`R`-algebra `B : Type v`, every `R`-linear map `φ : Matrix (Fin n) (Fin n) R →ₗ[R] B` with
`φ 1 = 1` that preserves Jordan products equal to `G`
(`φ (S * T + T * S) = φ S * φ T + φ T * φ S` whenever `S * T + T * S = G`) is globally Jordan
multiplicative on `Matrix (Fin n) (Fin n) R`. -/
def IsJordanAllMultiplicativePoint.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (B : Type v) [Ring B] [Algebra R B] (φ : Matrix (Fin n) (Fin n) R →ₗ[R] B),
    φ 1 = 1 →
    (∀ S T, S * T + T * S = G → φ (S * T + T * S) = φ S * φ T + φ T * φ S) →
      ∀ S T, φ (S * T + T * S) = φ S * φ T + φ T * φ S

/-- Definitional unfolding of `IsJordanAllMultiplicativePoint`. -/
theorem isJordanAllMultiplicativePoint_def.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) :
    IsJordanAllMultiplicativePoint.{u, v} G =
      ∀ (B : Type v) [Ring B] [Algebra R B] (φ : Matrix (Fin n) (Fin n) R →ₗ[R] B),
        φ 1 = 1 →
        (∀ S T, S * T + T * S = G → φ (S * T + T * S) = φ S * φ T + φ T * φ S) →
          ∀ S T, φ (S * T + T * S) = φ S * φ T + φ T * φ S := by
  rfl

/-- Characterization of `IsJordanAllMultiplicativePoint`. -/
@[simp, grind =]
theorem isJordanAllMultiplicativePoint_iff.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) R) :
    IsJordanAllMultiplicativePoint.{u, v} G ↔
      ∀ (B : Type v) [Ring B] [Algebra R B] (φ : Matrix (Fin n) (Fin n) R →ₗ[R] B),
        φ 1 = 1 →
        (∀ S T, S * T + T * S = G → φ (S * T + T * S) = φ S * φ T + φ T * φ S) →
          ∀ S T, φ (S * T + T * S) = φ S * φ T + φ T * φ S := by
  rw [isJordanAllMultiplicativePoint_def]

/-- Over a commutative ring `R` with `2` invertible, every Jordan product determined point in
`Matrix (Fin n) (Fin n) R` is a Jordan all-multiplicative point. -/
theorem isJordanAllMultiplicativePoint_of_isJordanProductDeterminedPoint.{u, v}
    {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    {G : Matrix (Fin n) (Fin n) R} (hG : IsJordanProductDeterminedPoint.{u, v} G) :
    IsJordanAllMultiplicativePoint.{u, v} G := by
  rw [isJordanAllMultiplicativePoint_iff]
  intro B _ _ φ h1 hJ
  let Ψ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] B :=
    LinearMap.mk₂ R (fun S T ↦ φ S * φ T + φ T * φ S)
      (fun S₁ S₂ T ↦ by simp only [map_add, add_mul, mul_add]; abel)
      (fun r S T ↦ by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])
      (fun S T₁ T₂ ↦ by simp only [map_add, add_mul, mul_add]; abel)
      (fun r S T ↦ by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_add])
  have hsymm : ∀ S T, Ψ S T = Ψ T S := fun S T ↦ by
    simp only [Ψ, LinearMap.mk₂_apply, add_comm]
  have hconst : ∃ w : B, ∀ S T, S * T + T * S = G → Ψ S T = w := by
    refine ⟨φ G, fun S T hST ↦ ?_⟩
    simp only [Ψ, LinearMap.mk₂_apply]
    rw [← hJ S T hST, hST]
  obtain ⟨L, hL⟩ :=
    ((isJordanProductDeterminedPoint_iff_linearMap G).mp hG B Ψ hsymm).mp hconst
  have hphi_eq : ∀ U : Matrix (Fin n) (Fin n) R, φ U = L U := by
    intro U
    apply smul_two_cancel h2
    have h1U := hL 1 U
    simp only [Ψ, LinearMap.mk₂_apply, h1, one_mul, mul_one, ← two_smul R, map_smul] at h1U
    exact h1U
  intro S T
  have hST := hL S T
  simp only [Ψ, LinearMap.mk₂_apply] at hST
  rw [hphi_eq (S * T + T * S), ← hST]

/-- Corollary 3.2 (`main.tex:403-419`, sharp repaired statement): over a commutative ring `R`
with `6` invertible and `3 ≤ n`, every matrix unit `Matrix.single i j (1 : R)` is a Jordan
all-multiplicative point in `Matrix (Fin n) (Fin n) R`. -/
theorem isJordanAllMultiplicativePoint_single.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsJordanAllMultiplicativePoint.{u, v} (Matrix.single i j (1 : R)) :=
  isJordanAllMultiplicativePoint_of_isJordanProductDeterminedPoint
    (isUnit_two_of_isUnit_six h6) (isJordanProductDeterminedPoint_single h6 hn i j)

/-- Definition 3.3 (`main.tex:38, 419`): a matrix `H : Matrix (Fin n) (Fin n) R` is a
**Jordan all-derivable point** if for every unital `Matrix (Fin n) (Fin n) R`-bimodule `X : Type v`
compatible with `R`, every `R`-linear map `φ : Matrix (Fin n) (Fin n) R →ₗ[R] X` with `φ 1 = 0`
that is Jordan derivable at `H` is a global Jordan derivation on `Matrix (Fin n) (Fin n) R`. -/
def IsJordanAllDerivablePoint.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (X : Type v) [AddCommGroup X] [Module R X]
    [Module (Matrix (Fin n) (Fin n) R) X] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
    [IsScalarTower R (Matrix (Fin n) (Fin n) R) X]
    [IsScalarTower R (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
    (φ : Matrix (Fin n) (Fin n) R →ₗ[R] X),
    φ 1 = 0 →
    (∀ S T, S * T + T * S = H →
      φ (S * T + T * S) =
        (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T)) →
    ∀ S T,
      φ (S * T + T * S) =
        (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T)

/-- Definitional unfolding of `IsJordanAllDerivablePoint`. -/
theorem isJordanAllDerivablePoint_def.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    IsJordanAllDerivablePoint.{u, v} H =
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        [Module (Matrix (Fin n) (Fin n) R) X] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
        [IsScalarTower R (Matrix (Fin n) (Fin n) R) X]
        [IsScalarTower R (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] X),
        φ 1 = 0 →
        (∀ S T, S * T + T * S = H →
          φ (S * T + T * S) =
            (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T)) →
        ∀ S T,
          φ (S * T + T * S) =
            (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T) := by
  rfl

/-- Characterization of `IsJordanAllDerivablePoint`. -/
@[simp, grind =]
theorem isJordanAllDerivablePoint_iff.{u, v} {R : Type u} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    IsJordanAllDerivablePoint.{u, v} H ↔
      ∀ (X : Type v) [AddCommGroup X] [Module R X]
        [Module (Matrix (Fin n) (Fin n) R) X] [Module (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
        [IsScalarTower R (Matrix (Fin n) (Fin n) R) X]
        [IsScalarTower R (Matrix (Fin n) (Fin n) R)ᵐᵒᵖ X]
        (φ : Matrix (Fin n) (Fin n) R →ₗ[R] X),
        φ 1 = 0 →
        (∀ S T, S * T + T * S = H →
          φ (S * T + T * S) =
            (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T)) →
        ∀ S T,
          φ (S * T + T * S) =
            (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T) := by
  rw [isJordanAllDerivablePoint_def]

private theorem smul_comm_of_isScalarTower {R A X : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X]
    (r : R) (a : A) (x : X) : a • (r • x) = r • (a • x) := by
  calc
    a • (r • x) = a • ((r • (1 : A)) • x) := by rw [smul_assoc, one_smul]
    _ = (a * algebraMap R A r) • x := by rw [← mul_smul, Algebra.smul_def, mul_one]
    _ = (algebraMap R A r * a) • x := by rw [Algebra.commutes]
    _ = (r • a) • x := by rw [← Algebra.smul_def]
    _ = r • (a • x) := smul_assoc r a x

/-- Over a commutative ring `R` with `2` invertible, every Jordan product determined point in
`Matrix (Fin n) (Fin n) R` is a Jordan all-derivable point. -/
theorem isJordanAllDerivablePoint_of_isJordanProductDeterminedPoint.{u, v}
    {R : Type u} [CommRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsJordanProductDeterminedPoint.{u, v} H) :
    IsJordanAllDerivablePoint.{u, v} H := by
  rw [isJordanAllDerivablePoint_iff]
  intro X _ _ _ _ _ _ φ h1 hJ
  let Ψ : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R →ₗ[R] X :=
    LinearMap.mk₂ R
      (fun S T ↦ (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T))
      (fun S₁ S₂ T ↦ by
        simp only [map_add, smul_add, add_smul, MulOpposite.op_add]
        abel)
      (fun r S T ↦ by
        simp only [map_smul, smul_add, MulOpposite.op_smul, smul_assoc, smul_comm_of_isScalarTower])
      (fun S T₁ T₂ ↦ by
        simp only [map_add, smul_add, add_smul, MulOpposite.op_add]
        abel)
      (fun r S T ↦ by
        simp only [map_smul, smul_add, MulOpposite.op_smul, smul_assoc, smul_comm_of_isScalarTower])
  have hsymm : ∀ S T, Ψ S T = Ψ T S := fun S T ↦ by
    simp only [Ψ, LinearMap.mk₂_apply]
    abel
  have hconst : ∃ w : X, ∀ S T, S * T + T * S = H → Ψ S T = w := by
    refine ⟨φ H, fun S T hST ↦ ?_⟩
    simp only [Ψ, LinearMap.mk₂_apply]
    rw [← hJ S T hST, hST]
  obtain ⟨L, hL⟩ :=
    ((isJordanProductDeterminedPoint_iff_linearMap H).mp hH X Ψ hsymm).mp hconst
  have hphi_eq : ∀ U : Matrix (Fin n) (Fin n) R, φ U = L U := by
    intro U
    apply smul_two_cancel h2
    have h1U := hL 1 U
    simp only [Ψ, LinearMap.mk₂_apply, h1, smul_zero, zero_add, one_smul,
      MulOpposite.op_one, one_mul, mul_one, ← two_smul R, map_smul] at h1U
    exact h1U
  intro S T
  have hST := hL S T
  simp only [Ψ, LinearMap.mk₂_apply] at hST
  rw [hphi_eq (S * T + T * S), ← hST]

/-- Corollary 3.4 (`main.tex:419-435`): over a commutative ring `R` with `6` invertible and
`3 ≤ n`, every matrix unit `Matrix.single i j (1 : R)` is a Jordan all-derivable point in
`Matrix (Fin n) (Fin n) R`. -/
theorem isJordanAllDerivablePoint_single.{u, v} {R : Type u} [CommRing R]
    (h6 : IsUnit (6 : R)) {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    IsJordanAllDerivablePoint.{u, v} (Matrix.single i j (1 : R)) :=
  isJordanAllDerivablePoint_of_isJordanProductDeterminedPoint
    (isUnit_two_of_isUnit_six h6) (isJordanProductDeterminedPoint_single h6 hn i j)

end Section3Applications

section NonVacuityAndErrata

/-- `6` is a unit in `ℚ`. -/
theorem isUnit_six_rat : IsUnit (6 : ℚ) := by
  norm_num

/-- Intended-domain non-vacuity check: every matrix unit in `Matrix (Fin 3) (Fin 3) ℚ` is a
Jordan product determined point. -/
theorem rat_three_isJordanProductDeterminedPoint_single.{v} (i j : Fin 3) :
    IsJordanProductDeterminedPoint.{0, v} (Matrix.single i j (1 : ℚ)) :=
  isJordanProductDeterminedPoint_single isUnit_six_rat (by decide) i j

/-- Joint non-vacuity check on `Matrix (Fin 3) (Fin 3) ℚ`: matrix transpose is a non-identity
`ℚ`-linear map satisfying `φ 1 = 1` and Jordan multiplicativity at `Matrix.single 0 0 1`, and
hence global Jordan multiplicativity. -/
theorem rat_three_transpose_isJordanMultiplicative :
    let φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℚ ℚ).toLinearMap
    φ 1 = 1 ∧
      φ (Matrix.single 0 1 1) ≠ Matrix.single 0 1 1 ∧
      ∀ S T, φ (S * T + T * S) = φ S * φ T + φ T * φ S := by
  intro φ
  have hφ : ∀ M, φ M = Matrix.transpose M := fun _ ↦ rfl
  have h1 : φ 1 = 1 := Matrix.transpose_one
  have hne : φ (Matrix.single 0 1 1) ≠ Matrix.single 0 1 1 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 1) h
    rw [hφ] at h01
    simp only [Matrix.transpose_single, Matrix.single_apply] at h01
    norm_num at h01
  have hAt00 : ∀ S T, S * T + T * S = Matrix.single 0 0 1 →
      φ (S * T + T * S) = φ S * φ T + φ T * φ S := by
    intro S T _
    simp only [hφ, Matrix.transpose_add, Matrix.transpose_mul, add_comm]
  exact ⟨h1, hne, isJordanAllMultiplicativePoint_single isUnit_six_rat (by decide) 0 0
    (Matrix (Fin 3) (Fin 3) ℚ) φ h1 hAt00⟩

/-- Joint non-vacuity check on `Matrix (Fin 3) (Fin 3) ℚ`: the inner derivation
`S ↦ A * S - S * A` with `A = Matrix.single 0 1 1` is non-zero, maps `1` to `0`, is Jordan
derivable at every matrix unit, and is a global Jordan derivation on
`Matrix (Fin 3) (Fin 3) ℚ`. -/
theorem rat_three_innerDerivation_isJordanDerivation :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.single 0 1 (1 : ℚ)
    let φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
      { toFun := fun S ↦ A * S - S * A
        map_add' := fun S T ↦ by simp only [mul_add, add_mul]; abel
        map_smul' := fun r S ↦ by
          simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
    φ 1 = 0 ∧
      φ (Matrix.single 1 0 1) ≠ 0 ∧
      (∀ i j : Fin 3, ∀ S T, S * T + T * S = Matrix.single i j 1 →
        φ (S * T + T * S) =
          (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T)) ∧
      ∀ S T,
        φ (S * T + T * S) =
          (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T) := by
  intro A φ
  have h1 : φ 1 = 0 := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_one, one_mul, sub_self]
  have hne : φ (Matrix.single 1 0 1) ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) h
    simp only [φ, A, LinearMap.coe_mk, AddHom.coe_mk, single_one_mul_single_one,
      ite_true, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply] at h00
    norm_num at h00
  have hderiv : ∀ S T,
      φ (S * T + T * S) =
        (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T) := by
    intro S T
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, op_smul_eq_mul,
      mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
    abel
  have hAt : ∀ i j : Fin 3, ∀ S T, S * T + T * S = Matrix.single i j 1 →
      φ (S * T + T * S) =
        (MulOpposite.op T • φ S + T • φ S) + (S • φ T + MulOpposite.op S • φ T) :=
    fun _ _ S T _ ↦ hderiv S T
  exact ⟨h1, hne, hAt, isJordanAllDerivablePoint_single isUnit_six_rat (by decide) 0 0
    (Matrix (Fin 3) (Fin 3) ℚ) φ h1 (hAt 0 0)⟩

/-- Over `R = ℚ` and `B = Matrix (Fin 3) (Fin 3) ℚ`, the `ℚ`-linear transpose map
`(Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℚ ℚ).toLinearMap` sends `1` to `1` and preserves
all Jordan products `S * T + T * S`, yet fails to preserve the associative product
`Matrix.single 0 1 1 * Matrix.single 1 0 1`. -/
theorem transpose_jordanMultiplicative_not_mul :
    let φ : Matrix (Fin 3) (Fin 3) ℚ →ₗ[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℚ ℚ).toLinearMap
    φ 1 = 1 ∧
      (∀ G S T, S * T + T * S = G → φ (S * T + T * S) = φ S * φ T + φ T * φ S) ∧
      φ (Matrix.single 0 1 1 * Matrix.single 1 0 1) ≠
        φ (Matrix.single 0 1 1) * φ (Matrix.single 1 0 1) := by
  intro φ
  have hφ : ∀ M, φ M = Matrix.transpose M := fun _ ↦ rfl
  refine ⟨Matrix.transpose_one, fun G S T _ ↦ ?_, ?_⟩
  · simp only [hφ, Matrix.transpose_add, Matrix.transpose_mul, add_comm]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 0) h
    simp only [hφ, single_one_mul_single_one, ite_true, Matrix.transpose_single,
      Matrix.single_apply] at h00
    norm_num at h00

end NonVacuityAndErrata

end Papers.arxiv_1111_4108
