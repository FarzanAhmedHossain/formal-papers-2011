module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Symmetric Circulant $2 \times 2$ Matrices and the Group Algebra $k\mathbf{S}_2$

This module formalizes the group-theoretic objects appearing in Section 4 of A. Tsurkov,
*Automorphic Equivalence of Linear Algebras* (`arXiv:1106.4853v2`,
https://arxiv.org/abs/1106.4853, public domain), namely:

1. The subgroup $G \le \mathrm{GL}_2(k)$ of invertible $2 \times 2$ circulant matrices
   $\begin{pmatrix} a & b \\ b & a \end{pmatrix}$ (`symmMat2Subgroup k`), its normal scalar
   subgroup $k^\times I_2$ (`scalarMat2Subgroup k`), and the natural entrywise action of
   $\mathrm{Aut}(k)$ (`autActionSymmMat2 k`).
2. The semidirect product $G \rtimes \mathrm{Aut}(k)$ and the canonical quotient isomorphism
   $(G \rtimes \mathrm{Aut}(k)) / k^\times I_2 \cong (G / k^\times I_2) \rtimes \mathrm{Aut}(k)$
   (`semidirectQuotScalarMulEquiv`).
3. The embedding of the group algebra $k\mathbf{S}_2$ (`MonoidAlgebra k (Equiv.Perm (Fin 2))`) into
   $M_2(k)$ (`groupAlgS2ToMat2`), yielding $G \cong U(k\mathbf{S}_2)$,
   $k^\times I_2 \cong U(k\{e\})$, and the $\mathrm{Aut}(k)$-equivariant isomorphism
   $(G / k^\times I_2) \rtimes \mathrm{Aut}(k) \cong (U(k\mathbf{S}_2) / U(k\{e\})) \rtimes
   \mathrm{Aut}(k)$ (`semidirectMat2QuotMulEquivGroupAlgQuot`).
4. Infinitude of $G / k^\times I_2$ and $U(k\mathbf{S}_2) / U(k\{e\})$ over any infinite field $k$
   (`infinite_symmMat2Quot`, `infinite_groupAlgUnitsQuot`).

## Main declarations

- `symmMat2`, `det_symmMat2`, `isUnit_symmMat2_iff`, `symmMat2Subgroup`, `mkSymmMat2`,
  `scalarMat2Subgroup`, `scalarMat2SubgroupEquivUnits`
- `autActionSymmMat2`, `scalarInSemidirect`, `autActionSymmMat2Quot`,
  `semidirectQuotScalarMulEquiv`
- `groupAlgS2ToMat2`, `trivialSubalgS2`, `scalarGroupAlgUnits`,
  `symmMat2SubgroupMulEquivGroupAlgUnits`, `autActionGroupAlgUnits`,
  `autActionGroupAlgUnitsQuot`, `semidirectMat2QuotMulEquivGroupAlgQuot`
- `infinite_symmMat2Quot`, `infinite_groupAlgUnitsQuot`

## Source correspondence

All references are to `main.tex`:
- Section 4 (`\label{str_stb_group}`, `\label{intersection}`, Corollary 2, and $k\mathbf{S}_2$
  identification, lines 1043–1197): `symmMat2Subgroup`, `scalarMat2Subgroup`,
  `autActionSymmMat2`, `semidirectQuotScalarMulEquiv`, `groupAlgS2ToMat2`,
  `symmMat2SubgroupMulEquivGroupAlgUnits`, `semidirectMat2QuotMulEquivGroupAlgQuot`.
- Abstract (lines 85–96, infinitude of $\mathfrak{A}/\mathfrak{Y}$ over an infinite field):
  `infinite_symmMat2Quot`, `infinite_groupAlgUnitsQuot`.
-/

@[expose] public section

namespace Papers.arxiv_1106_4853

/-! ### 1. The Matrix Subgroup `G ≤ GL₂(k)` and Scalar Subgroup `kˣ I₂` -/

section SymmMat2

variable {k : Type*}

/-- The $2 \times 2$ circulant matrix `[[a, b], [b, a]]` over `k`. -/
def symmMat2 (a b : k) : Matrix (Fin 2) (Fin 2) k :=
  Matrix.of fun i j ↦ if i = j then a else b

/-- Definitional unfolding of `symmMat2`. -/
theorem symmMat2_def (a b : k) :
    symmMat2 a b = Matrix.of fun i j ↦ if i = j then a else b := rfl

@[simp, grind =] theorem symmMat2_apply_zero_zero (a b : k) : symmMat2 a b 0 0 = a := rfl
@[simp, grind =] theorem symmMat2_apply_zero_one (a b : k) : symmMat2 a b 0 1 = b := rfl
@[simp, grind =] theorem symmMat2_apply_one_zero (a b : k) : symmMat2 a b 1 0 = b := rfl
@[simp, grind =] theorem symmMat2_apply_one_one (a b : k) : symmMat2 a b 1 1 = a := rfl

/-- Two circulant $2 \times 2$ matrices are equal iff their parameters agree. -/
@[simp] theorem symmMat2_inj {a₁ b₁ a₂ b₂ : k} :
    symmMat2 a₁ b₁ = symmMat2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩

/-- Characterization of the circulant condition `M 0 0 = M 1 1 ∧ M 0 1 = M 1 0`. -/
theorem eq_symmMat2_iff (M : Matrix (Fin 2) (Fin 2) k) :
    (M 0 0 = M 1 1 ∧ M 0 1 = M 1 0) ↔ ∃ a b : k, M = symmMat2 a b := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨M 0 0, M 0 1, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [symmMat2, h0, h1]
  · rintro ⟨a, b, rfl⟩; exact ⟨rfl, rfl⟩

section CommRing

variable [CommRing k]

/-- The identity matrix is `symmMat2 1 0`. -/
@[simp] theorem symmMat2_one : symmMat2 (1 : k) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmMat2]

/-- Multiplication formula for $2 \times 2$ circulant matrices. -/
@[simp] theorem symmMat2_mul (a₁ b₁ a₂ b₂ : k) :
    symmMat2 a₁ b₁ * symmMat2 a₂ b₂ = symmMat2 (a₁ * a₂ + b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, symmMat2, add_comm, mul_comm]

/-- Determinant of `symmMat2 a b` is `a * a - b * b`. -/
@[simp] theorem det_symmMat2 (a b : k) : (symmMat2 a b).det = a * a - b * b := by
  simp [Matrix.det_fin_two, symmMat2]

/-- Entrywise application of a ring homomorphism preserves `symmMat2`. -/
@[simp] theorem map_symmMat2 {k' : Type*} [CommRing k'] (φ : k →+* k') (a b : k) :
    (symmMat2 a b).map φ = symmMat2 (φ a) (φ b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmMat2]

end CommRing

section Field

variable [Field k]

/-- Over a field, `symmMat2 a b` is invertible iff `a ≠ b` and `a ≠ -b`. -/
theorem isUnit_symmMat2_iff (a b : k) : IsUnit (symmMat2 a b) ↔ a ≠ b ∧ a ≠ -b := by
  rw [Matrix.isUnit_iff_isUnit_det, det_symmMat2, isUnit_iff_ne_zero,
    show a * a - b * b = (a - b) * (a + b) by ring, mul_ne_zero_iff, sub_ne_zero]
  simp only [ne_eq, add_eq_zero_iff_eq_neg]

/-- Explicit inverse of an invertible circulant matrix `symmMat2 a b`. -/
theorem symmMat2_mul_inv (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    symmMat2 a b * symmMat2 (a * (a * a - b * b)⁻¹) (-b * (a * a - b * b)⁻¹) = 1 := by
  have hd : a * a - b * b ≠ 0 := by
    rw [show a * a - b * b = (a - b) * (a + b) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hab₁) (fun h ↦ hab₂ (add_eq_zero_iff_eq_neg.mp h))
  rw [symmMat2_mul, ← symmMat2_one, symmMat2_inj]
  constructor
  · calc a * (a * (a * a - b * b)⁻¹) + b * (-b * (a * a - b * b)⁻¹)
        = (a * a - b * b) * (a * a - b * b)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hd
  · ring

variable (k) in
/-- The subgroup `G ≤ GL₂(k)` of invertible $2 \times 2$ circulant matrices
`[[a, b], [b, a]]`. -/
def symmMat2Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k) where
  carrier := {g | g.1 0 0 = g.1 1 1 ∧ g.1 0 1 = g.1 1 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    obtain ⟨a₁, b₁, hg₁⟩ := (eq_symmMat2_iff g₁.1).mp h₁
    obtain ⟨a₂, b₂, hg₂⟩ := (eq_symmMat2_iff g₂.1).mp h₂
    exact (eq_symmMat2_iff (g₁ * g₂).1).mpr
      ⟨a₁ * a₂ + b₁ * b₂, a₁ * b₂ + b₁ * a₂, by simp [hg₁, hg₂]⟩
  inv_mem' {g} hg := by
    obtain ⟨a, b, hgm⟩ := (eq_symmMat2_iff g.1).mp hg
    have hu : IsUnit (symmMat2 a b) := hgm ▸ g.isUnit
    obtain ⟨hab₁, hab₂⟩ := (isUnit_symmMat2_iff a b).mp hu
    let invM := symmMat2 (a * (a * a - b * b)⁻¹) (-b * (a * a - b * b)⁻¹)
    have hmul : g.1 * invM = 1 := by rw [hgm]; exact symmMat2_mul_inv a b hab₁ hab₂
    have hinv : (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 = invM := by
      have h := congrArg (fun M ↦ (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).1 * M) hmul
      simpa [← Matrix.mul_assoc] using h.symm
    exact (eq_symmMat2_iff _).mpr ⟨_, _, hinv⟩

/-- Membership characterization for `symmMat2Subgroup k`. -/
@[simp, grind =] theorem mem_symmMat2Subgroup_iff (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    g ∈ symmMat2Subgroup k ↔ g.1 0 0 = g.1 1 1 ∧ g.1 0 1 = g.1 1 0 := Iff.rfl

/-- Diagonal coordinate `a` of an element `g ∈ symmMat2Subgroup k`. -/
def symmMat2A (g : symmMat2Subgroup k) : k := g.1.1 0 0

/-- Off-diagonal coordinate `b` of an element `g ∈ symmMat2Subgroup k`. -/
def symmMat2B (g : symmMat2Subgroup k) : k := g.1.1 0 1

/-- Definitional equality for `symmMat2A`. -/
theorem symmMat2A_def (g : symmMat2Subgroup k) : symmMat2A g = g.1.1 0 0 := rfl

/-- Definitional equality for `symmMat2B`. -/
theorem symmMat2B_def (g : symmMat2Subgroup k) : symmMat2B g = g.1.1 0 1 := rfl

/-- Underlying matrix of `g : symmMat2Subgroup k` equals `symmMat2 (symmMat2A g) (symmMat2B g)`. -/
theorem symmMat2Subgroup_val_eq (g : symmMat2Subgroup k) :
    g.1.1 = symmMat2 (symmMat2A g) (symmMat2B g) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmMat2, symmMat2A, symmMat2B, g.2.1, g.2.2]

/-- Two elements of `symmMat2Subgroup k` are equal iff their `(a, b)` coordinates agree. -/
@[ext] theorem symmMat2Subgroup_ext {g₁ g₂ : symmMat2Subgroup k}
    (ha : symmMat2A g₁ = symmMat2A g₂) (hb : symmMat2B g₁ = symmMat2B g₂) : g₁ = g₂ := by
  apply Subtype.ext; apply Units.ext
  rw [symmMat2Subgroup_val_eq, symmMat2Subgroup_val_eq, ha, hb]

/-- Coordinates of an element of `symmMat2Subgroup k` satisfy `a ≠ b` and `a ≠ -b`. -/
theorem symmMat2A_ne_pm_B (g : symmMat2Subgroup k) :
    symmMat2A g ≠ symmMat2B g ∧ symmMat2A g ≠ -symmMat2B g :=
  (isUnit_symmMat2_iff _ _).mp (symmMat2Subgroup_val_eq g ▸ g.1.isUnit)

/-- Construct an element of `symmMat2Subgroup k` from `a, b : k` with `a ≠ b` and `a ≠ -b`. -/
def mkSymmMat2 (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b) : symmMat2Subgroup k :=
  ⟨⟨symmMat2 a b, symmMat2 (a * (a * a - b * b)⁻¹) (-b * (a * a - b * b)⁻¹),
      symmMat2_mul_inv a b hab₁ hab₂, by
        rw [symmMat2_mul, ← symmMat2_one, symmMat2_inj]
        have hd : a * a - b * b ≠ 0 := by
          rw [show a * a - b * b = (a - b) * (a + b) by ring]
          exact mul_ne_zero (sub_ne_zero.mpr hab₁) (fun h ↦ hab₂ (add_eq_zero_iff_eq_neg.mp h))
        exact ⟨by
          calc a * (a * a - b * b)⁻¹ * a + -b * (a * a - b * b)⁻¹ * b
              = (a * a - b * b) * (a * a - b * b)⁻¹ := by ring
            _ = 1 := mul_inv_cancel₀ hd, by ring⟩⟩,
    ⟨rfl, rfl⟩⟩

/-- Definitional matrix of `mkSymmMat2`. -/
@[simp, grind =] theorem mkSymmMat2_val (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    (mkSymmMat2 a b hab₁ hab₂).1.1 = symmMat2 a b := rfl

@[simp, grind =] theorem symmMat2A_mkSymmMat2 (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    symmMat2A (mkSymmMat2 a b hab₁ hab₂) = a := rfl

@[simp, grind =] theorem symmMat2B_mkSymmMat2 (a b : k) (hab₁ : a ≠ b) (hab₂ : a ≠ -b) :
    symmMat2B (mkSymmMat2 a b hab₁ hab₂) = b := rfl

@[simp, grind =] theorem symmMat2A_one : symmMat2A (1 : symmMat2Subgroup k) = 1 := rfl
@[simp, grind =] theorem symmMat2B_one : symmMat2B (1 : symmMat2Subgroup k) = 0 := rfl

@[simp, grind =] theorem symmMat2A_mul (g₁ g₂ : symmMat2Subgroup k) :
    symmMat2A (g₁ * g₂) = symmMat2A g₁ * symmMat2A g₂ + symmMat2B g₁ * symmMat2B g₂ := by
  have h : (g₁ * g₂).1.1 = symmMat2 (symmMat2A g₁) (symmMat2B g₁) *
      symmMat2 (symmMat2A g₂) (symmMat2B g₂) := by
    rw [← symmMat2Subgroup_val_eq, ← symmMat2Subgroup_val_eq]; rfl
  rw [symmMat2_mul] at h
  exact congrFun (congrFun h 0) 0

@[simp, grind =] theorem symmMat2B_mul (g₁ g₂ : symmMat2Subgroup k) :
    symmMat2B (g₁ * g₂) = symmMat2A g₁ * symmMat2B g₂ + symmMat2B g₁ * symmMat2A g₂ := by
  have h : (g₁ * g₂).1.1 = symmMat2 (symmMat2A g₁) (symmMat2B g₁) *
      symmMat2 (symmMat2A g₂) (symmMat2B g₂) := by
    rw [← symmMat2Subgroup_val_eq, ← symmMat2Subgroup_val_eq]; rfl
  rw [symmMat2_mul] at h
  exact congrFun (congrFun h 0) 1

/-- `symmMat2Subgroup k` is commutative. -/
instance instCommGroupSymmMat2Subgroup : CommGroup (symmMat2Subgroup k) where
  mul_comm g₁ g₂ := by ext <;> simp [mul_comm, add_comm]

/-- `mkSymmMat2` recovers any `g : symmMat2Subgroup k` from its coordinates. -/
theorem mkSymmMat2_eta (g : symmMat2Subgroup k) :
    mkSymmMat2 (symmMat2A g) (symmMat2B g) (symmMat2A_ne_pm_B g).1 (symmMat2A_ne_pm_B g).2 = g := by
  ext <;> rfl

variable (k) in
/-- The normal subgroup `kˣ I₂` of invertible scalar $2 \times 2$ matrices inside
`symmMat2Subgroup k`. -/
def scalarMat2Subgroup : Subgroup (symmMat2Subgroup k) where
  carrier := {g | symmMat2B g = 0}
  one_mem' := rfl
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change symmMat2B (g₁ * g₂) = 0
    have hb₁ : symmMat2B g₁ = 0 := h₁
    have hb₂ : symmMat2B g₂ = 0 := h₂
    rw [symmMat2B_mul, hb₁, hb₂, mul_zero, zero_mul, add_zero]
  inv_mem' {g} hg := by
    change symmMat2B g⁻¹ = 0
    have hbg : symmMat2B g = 0 := hg
    have hmul : symmMat2B (g * g⁻¹) = 0 := by rw [mul_inv_cancel]; rfl
    rw [symmMat2B_mul, hbg, zero_mul, add_zero] at hmul
    have ha : symmMat2A g ≠ 0 := by
      have hne := (symmMat2A_ne_pm_B g).1; rwa [hbg] at hne
    exact (mul_eq_zero.mp hmul).resolve_left ha

/-- Membership characterization for `scalarMat2Subgroup k`. -/
@[simp, grind =] theorem mem_scalarMat2Subgroup_iff (g : symmMat2Subgroup k) :
    g ∈ scalarMat2Subgroup k ↔ symmMat2B g = 0 := Iff.rfl

/-- `scalarMat2Subgroup k` is a normal subgroup of `symmMat2Subgroup k`. -/
instance instNormalScalarMat2Subgroup : (scalarMat2Subgroup k).Normal where
  conj_mem x hx y := by rw [mul_comm y x, mul_inv_cancel_right]; exact hx

variable (k) in
/-- Canonical group isomorphism `scalarMat2Subgroup k ≃* kˣ` taking `a I₂` to `a`. -/
def scalarMat2SubgroupEquivUnits : scalarMat2Subgroup k ≃* kˣ where
  toFun g := Units.mk0 (symmMat2A g.1) (by
    have h := (symmMat2A_ne_pm_B g.1).1; rw [g.2] at h; exact h)
  invFun u := ⟨mkSymmMat2 u.1 0 u.ne_zero (by simp), rfl⟩
  left_inv g := Subtype.ext (symmMat2Subgroup_ext rfl g.2.symm)
  right_inv u := Units.ext rfl
  map_mul' g₁ g₂ := Units.ext (by
    have hb₁ : symmMat2B g₁.1 = 0 := g₁.2
    have hb₂ : symmMat2B g₂.1 = 0 := g₂.2
    change symmMat2A (g₁.1 * g₂.1) = symmMat2A g₁.1 * symmMat2A g₂.1
    rw [symmMat2A_mul, hb₁, hb₂, mul_zero, add_zero])

@[simp, grind =] theorem scalarMat2SubgroupEquivUnits_apply (g : scalarMat2Subgroup k) :
    (scalarMat2SubgroupEquivUnits k g : k) = symmMat2A g.1 := rfl

@[simp, grind =] theorem scalarMat2SubgroupEquivUnits_symm_a (u : kˣ) :
    symmMat2A ((scalarMat2SubgroupEquivUnits k).symm u).1 = u.1 := rfl

@[simp, grind =] theorem scalarMat2SubgroupEquivUnits_symm_b (u : kˣ) :
    symmMat2B ((scalarMat2SubgroupEquivUnits k).symm u).1 = 0 := rfl

end Field

end SymmMat2

/-! ### 2. Entrywise Action of `Aut(k)` and Semidirect Product Quotients -/

section Semidirect

variable (k : Type*) [Field k]

/-- Entrywise action of `φ : RingAut k` as an automorphism of `symmMat2Subgroup k`. -/
def autMapSymmMat2 (φ : RingAut k) : MulAut (symmMat2Subgroup k) where
  toFun g := mkSymmMat2 (φ (symmMat2A g)) (φ (symmMat2B g))
    (fun h ↦ (symmMat2A_ne_pm_B g).1 (φ.injective h))
    (fun h ↦ (symmMat2A_ne_pm_B g).2 (φ.injective (by simpa [map_neg] using h)))
  invFun g := mkSymmMat2 (φ.symm (symmMat2A g)) (φ.symm (symmMat2B g))
    (fun h ↦ (symmMat2A_ne_pm_B g).1 (φ.symm.injective h))
    (fun h ↦ (symmMat2A_ne_pm_B g).2 (φ.symm.injective (by simpa [map_neg] using h)))
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' g₁ g₂ := by ext <;> simp [map_add, map_mul]

/-- The group homomorphism `RingAut k →* MulAut (symmMat2Subgroup k)` acting entrywise. -/
def autActionSymmMat2 : RingAut k →* MulAut (symmMat2Subgroup k) where
  toFun := autMapSymmMat2 k
  map_one' := by ext g <;> rfl
  map_mul' φ₁ φ₂ := by ext g <;> rfl

@[simp, grind =] theorem autActionSymmMat2_a (φ : RingAut k) (g : symmMat2Subgroup k) :
    symmMat2A (autActionSymmMat2 k φ g) = φ (symmMat2A g) := rfl

@[simp, grind =] theorem autActionSymmMat2_b (φ : RingAut k) (g : symmMat2Subgroup k) :
    symmMat2B (autActionSymmMat2 k φ g) = φ (symmMat2B g) := rfl

/-- The action of `RingAut k` preserves `scalarMat2Subgroup k`. -/
theorem autActionSymmMat2_mem_scalar_iff (φ : RingAut k) (g : symmMat2Subgroup k) :
    autActionSymmMat2 k φ g ∈ scalarMat2Subgroup k ↔ g ∈ scalarMat2Subgroup k := by
  simp only [mem_scalarMat2Subgroup_iff, autActionSymmMat2_b, map_eq_zero_iff φ φ.injective]

/-- The subgroup `kˣ I₂` embedded inside `G ⋊ Aut(k)` via `SemidirectProduct.inl`. -/
def scalarInSemidirect :
    Subgroup (SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :=
  (scalarMat2Subgroup k).map SemidirectProduct.inl

/-- Membership characterization for `scalarInSemidirect k`. -/
@[simp, grind =] theorem mem_scalarInSemidirect_iff
    (x : SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :
    x ∈ scalarInSemidirect k ↔ x.left ∈ scalarMat2Subgroup k ∧ x.right = 1 := by
  constructor
  · rintro ⟨g, hg, rfl⟩; exact ⟨hg, rfl⟩
  · rintro ⟨hL, hR⟩
    refine ⟨x.left, hL, ?_⟩
    cases x; cases hR; rfl

/-- `scalarInSemidirect k` is a normal subgroup of `G ⋊ Aut(k)`. -/
instance instNormalScalarInSemidirect : (scalarInSemidirect k).Normal where
  conj_mem x hx y := by
    rw [mem_scalarInSemidirect_iff] at hx ⊢
    refine ⟨?_, by simp [hx.2]⟩
    have hL : (y * x * y⁻¹).left =
        y.left * autActionSymmMat2 k y.right x.left *
          autActionSymmMat2 k y.right (autActionSymmMat2 k y.right⁻¹ y.left⁻¹) := by
      simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, hx.2, mul_assoc]
    have hsimp : autActionSymmMat2 k y.right (autActionSymmMat2 k y.right⁻¹ y.left⁻¹) =
        y.left⁻¹ := by
      change (autActionSymmMat2 k y.right * autActionSymmMat2 k y.right⁻¹) y.left⁻¹ = y.left⁻¹
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hL, hsimp, mul_comm y.left, mul_assoc, mul_inv_cancel, mul_one]
    exact (autActionSymmMat2_mem_scalar_iff k y.right x.left).mpr hx.1

/-- Induced automorphism of `G / kˣ I₂` for a single `φ : RingAut k`. -/
def autMapSymmMat2Quot (φ : RingAut k) :
    MulAut (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) :=
  QuotientGroup.congr (scalarMat2Subgroup k) (scalarMat2Subgroup k) (autActionSymmMat2 k φ) (by
    ext g; simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact (autActionSymmMat2_mem_scalar_iff k φ h).mpr hh
    · intro hg
      refine ⟨(autActionSymmMat2 k φ).symm g, ?_, (autActionSymmMat2 k φ).apply_symm_apply g⟩
      rw [← autActionSymmMat2_mem_scalar_iff k φ, (autActionSymmMat2 k φ).apply_symm_apply]
      exact hg)

/-- Induced automorphism action of `RingAut k` on the quotient `G / kˣ I₂`. -/
def autActionSymmMat2Quot :
    RingAut k →* MulAut (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) where
  toFun := autMapSymmMat2Quot k
  map_one' := by
    ext q; refine QuotientGroup.induction_on q fun g ↦ ?_
    change QuotientGroup.mk (autActionSymmMat2 k 1 g) = QuotientGroup.mk g
    rw [map_one]; rfl
  map_mul' φ₁ φ₂ := by
    ext q; refine QuotientGroup.induction_on q fun g ↦ ?_
    change QuotientGroup.mk (autActionSymmMat2 k (φ₁ * φ₂) g) =
      QuotientGroup.mk (autActionSymmMat2 k φ₁ (autActionSymmMat2 k φ₂ g))
    rw [map_mul]; rfl

@[simp, grind =] theorem autActionSymmMat2Quot_mk (φ : RingAut k) (g : symmMat2Subgroup k) :
    autActionSymmMat2Quot k φ (QuotientGroup.mk g) =
      QuotientGroup.mk (autActionSymmMat2 k φ g) := rfl

/-- Canonical projection `G ⋊ Aut(k) →* (G / kˣ I₂) ⋊ Aut(k)`. -/
def semidirectQuotProj :
    SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k) →*
      SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) (RingAut k)
        (autActionSymmMat2Quot k) where
  toFun x := ⟨QuotientGroup.mk x.left, x.right⟩
  map_one' := rfl
  map_mul' x y := by
    ext
    · simp only [SemidirectProduct.mul_left, autActionSymmMat2Quot_mk]
      rfl
    · rfl

@[simp, grind =] theorem semidirectQuotProj_apply
    (x : SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :
    semidirectQuotProj k x = ⟨QuotientGroup.mk x.left, x.right⟩ := rfl

/-- The kernel of `semidirectQuotProj k` is `scalarInSemidirect k`. -/
theorem ker_semidirectQuotProj :
    (semidirectQuotProj k).ker = scalarInSemidirect k := by
  ext x
  simp only [MonoidHom.mem_ker, semidirectQuotProj_apply, SemidirectProduct.ext_iff,
    SemidirectProduct.one_left, SemidirectProduct.one_right, QuotientGroup.eq_one_iff,
    mem_scalarInSemidirect_iff]

/-- `semidirectQuotProj k` is surjective. -/
theorem surjective_semidirectQuotProj : Function.Surjective (semidirectQuotProj k) := by
  rintro ⟨q, φ⟩
  refine QuotientGroup.induction_on q fun g ↦ ⟨⟨g, φ⟩, rfl⟩

/-- Canonical group isomorphism `(G ⋊ Aut(k)) / kˣ I₂ ≃* (G / kˣ I₂) ⋊ Aut(k)`. -/
noncomputable def semidirectQuotScalarMulEquiv :
    (SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k) ⧸
        scalarInSemidirect k) ≃*
      SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) (RingAut k)
        (autActionSymmMat2Quot k) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_semidirectQuotProj k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (semidirectQuotProj k)
      (surjective_semidirectQuotProj k))

@[simp, grind =] theorem semidirectQuotScalarMulEquiv_mk
    (x : SemidirectProduct (symmMat2Subgroup k) (RingAut k) (autActionSymmMat2 k)) :
    semidirectQuotScalarMulEquiv k (QuotientGroup.mk x) = ⟨QuotientGroup.mk x.left, x.right⟩ := rfl

end Semidirect

/-! ### 3. Group Algebra `k[S₂]` Identification -/

section GroupAlgebraS2

variable (k : Type*) [Field k]

/-- The unique transposition `(0 1)` in `Equiv.Perm (Fin 2)`. -/
def swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Definitional unfolding of `swap01`. -/
theorem swap01_def : swap01 = Equiv.swap (0 : Fin 2) 1 := rfl

theorem swap01_ne_one : swap01 ≠ 1 := by decide
@[simp] theorem swap01_mul_swap01 : swap01 * swap01 = 1 := by decide

/-- Every permutation in `S₂ = Equiv.Perm (Fin 2)` is either `1` or `swap01`. -/
theorem perm_fin2_eq_one_or_swap01 (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = swap01 := by
  revert σ; decide

/-- Every element of `k[S₂]` splits uniquely as `a • 1 + b • (0 1)`. -/
theorem groupAlgS2_eq_single_add_single (x : MonoidAlgebra k (Equiv.Perm (Fin 2))) :
    x = MonoidAlgebra.single 1 (x.coeff 1) + MonoidAlgebra.single swap01 (x.coeff swap01) := by
  ext σ
  rcases perm_fin2_eq_one_or_swap01 σ with rfl | rfl <;>
    simp [MonoidAlgebra.coeff_single, swap01_ne_one, swap01_ne_one.symm]

/-- Multiplication in `k[S₂]` written in the `{1, swap01}` basis. -/
theorem groupAlgS2_single_add_mul (a₁ b₁ a₂ b₂ : k) :
    (MonoidAlgebra.single (1 : Equiv.Perm (Fin 2)) a₁ + MonoidAlgebra.single swap01 b₁) *
      (MonoidAlgebra.single 1 a₂ + MonoidAlgebra.single swap01 b₂) =
      MonoidAlgebra.single 1 (a₁ * a₂ + b₁ * b₂) +
        MonoidAlgebra.single swap01 (a₁ * b₂ + b₁ * a₂) := by
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    swap01_mul_swap01, MonoidAlgebra.single_add]
  abel

/-- Group homomorphism `S₂ →* M₂(k)` sending `1 ↦ 1` and `(0 1) ↦ [[0, 1], [1, 0]]`. -/
def permS2ToMat2 : Equiv.Perm (Fin 2) →* Matrix (Fin 2) (Fin 2) k where
  toFun σ := if σ = 1 then (1 : Matrix (Fin 2) (Fin 2) k) else symmMat2 0 1
  map_one' := by simp
  map_mul' σ τ := by
    rcases perm_fin2_eq_one_or_swap01 σ with rfl | rfl <;>
      rcases perm_fin2_eq_one_or_swap01 τ with rfl | rfl <;>
      simp [swap01_ne_one, symmMat2_mul, symmMat2_one]

/-- The canonical `k`-algebra embedding `k[S₂] →ₐ[k] M₂(k)` sending `a e + b (12)` to
`symmMat2 a b`. -/
noncomputable def groupAlgS2ToMat2 :
    MonoidAlgebra k (Equiv.Perm (Fin 2)) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  MonoidAlgebra.lift k (Matrix (Fin 2) (Fin 2) k) (Equiv.Perm (Fin 2)) (permS2ToMat2 k)

/-- Evaluating `groupAlgS2ToMat2 k` on `a e + b (12)` produces `symmMat2 a b`. -/
@[simp, grind =] theorem groupAlgS2ToMat2_single_add (a b : k) :
    groupAlgS2ToMat2 k (MonoidAlgebra.single (1 : Equiv.Perm (Fin 2)) a +
      MonoidAlgebra.single swap01 b) = symmMat2 a b := by
  rw [map_add, groupAlgS2ToMat2, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
  simp only [permS2ToMat2, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, swap01_ne_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmMat2]

/-- Evaluating `groupAlgS2ToMat2 k` on an arbitrary `x : k[S₂]`. -/
theorem groupAlgS2ToMat2_apply (x : MonoidAlgebra k (Equiv.Perm (Fin 2))) :
    groupAlgS2ToMat2 k x = symmMat2 (x.coeff 1) (x.coeff swap01) := by
  conv_lhs => rw [groupAlgS2_eq_single_add_single k x]
  exact groupAlgS2ToMat2_single_add k (x.coeff 1) (x.coeff swap01)

/-- `groupAlgS2ToMat2 k` is injective. -/
theorem groupAlgS2ToMat2_injective : Function.Injective (groupAlgS2ToMat2 k) := by
  intro x y h
  rw [groupAlgS2ToMat2_apply, groupAlgS2ToMat2_apply, symmMat2_inj] at h
  rw [groupAlgS2_eq_single_add_single k x, groupAlgS2_eq_single_add_single k y, h.1, h.2]

/-- The subalgebra `k{e} ≤ k[S₂]` generated by `1` (the scalar subalgebra `⊥`). -/
noncomputable def trivialSubalgS2 : Subalgebra k (MonoidAlgebra k (Equiv.Perm (Fin 2))) := ⊥

/-- Definitional unfolding of `trivialSubalgS2`. -/
theorem trivialSubalgS2_def :
    trivialSubalgS2 k = (⊥ : Subalgebra k (MonoidAlgebra k (Equiv.Perm (Fin 2)))) := rfl

/-- Membership in `k{e}` means being a scalar multiple of `1`, i.e., `coeff swap01 = 0`. -/
@[simp, grind =] theorem mem_trivialSubalgS2_iff (x : MonoidAlgebra k (Equiv.Perm (Fin 2))) :
    x ∈ trivialSubalgS2 k ↔ x.coeff swap01 = 0 := by
  rw [trivialSubalgS2_def, Algebra.mem_bot]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
    simp [MonoidAlgebra.coeff_single, swap01_ne_one.symm]
  · intro h
    refine ⟨x.coeff 1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
    conv_rhs => rw [groupAlgS2_eq_single_add_single k x]
    rw [h, MonoidAlgebra.single_zero, add_zero]

/-- The subgroup `U(k{e}) ≤ U(k[S₂])` of invertible elements of `k{e}`. -/
noncomputable def scalarGroupAlgUnits : Subgroup (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ :=
  (Units.map (trivialSubalgS2 k).val.toMonoidHom).range

/-- Membership characterization for `U(k{e}) ≤ U(k[S₂])`: `u ∈ U(k{e})` iff `u.1.coeff swap01 = 0`.
-/
@[simp, grind =] theorem mem_scalarGroupAlgUnits_iff
    (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) :
    u ∈ scalarGroupAlgUnits k ↔ u.1.coeff swap01 = 0 := by
  constructor
  · rintro ⟨v, rfl⟩; exact (mem_trivialSubalgS2_iff k v.1.1).mp v.1.2
  · intro h
    have hinv : u.inv.coeff swap01 = 0 := by
      have h1 : (u.1 * u.inv).coeff swap01 = 0 := by
        rw [u.val_inv, MonoidAlgebra.one_def]
        simp [MonoidAlgebra.coeff_single, swap01_ne_one.symm]
      have h2 : u.1 * u.inv = MonoidAlgebra.single 1
            (u.1.coeff 1 * u.inv.coeff 1 + u.1.coeff swap01 * u.inv.coeff swap01) +
          MonoidAlgebra.single swap01
            (u.1.coeff 1 * u.inv.coeff swap01 + u.1.coeff swap01 * u.inv.coeff 1) := by
        conv_lhs =>
          rw [groupAlgS2_eq_single_add_single k u.1, groupAlgS2_eq_single_add_single k u.inv]
        exact groupAlgS2_single_add_mul k _ _ _ _
      rw [h2] at h1
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne swap01_ne_one, zero_add, h,
        zero_mul, add_zero] at h1
      have ha : u.1.coeff 1 ≠ 0 := by
        intro ha0
        have hu0 : u.1 = 0 := by
          rw [groupAlgS2_eq_single_add_single k u.1, ha0, h, MonoidAlgebra.single_zero,
            MonoidAlgebra.single_zero, add_zero]
        exact u.ne_zero hu0
      exact (mul_eq_zero.mp h1).resolve_left ha
    refine ⟨⟨⟨u.1, (mem_trivialSubalgS2_iff k u.1).mpr h⟩,
        ⟨u.inv, (mem_trivialSubalgS2_iff k u.inv).mpr hinv⟩,
        Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩, Units.ext rfl⟩

/-- `U(k{e})` is a normal subgroup of `U(k[S₂])` (since `k[S₂]` is commutative). -/
instance instNormalScalarGroupAlgUnits : (scalarGroupAlgUnits k).Normal where
  conj_mem u hu v := by
    have hcomm : v.1 * u.1 * v.inv = u.1 := by
      have hvu : v.1 * u.1 = u.1 * v.1 := by
        apply groupAlgS2ToMat2_injective k
        rw [map_mul, map_mul, groupAlgS2ToMat2_apply, groupAlgS2ToMat2_apply,
          symmMat2_mul, symmMat2_mul]
        congr 1 <;> ring
      rw [hvu, mul_assoc, v.val_inv, mul_one]
    rw [mem_scalarGroupAlgUnits_iff] at hu ⊢
    change (v.1 * u.1 * v.inv).coeff swap01 = 0
    rwa [hcomm]

/-- Canonical group isomorphism `G ≃* U(k[S₂])`. -/
noncomputable def symmMat2SubgroupMulEquivGroupAlgUnits :
    symmMat2Subgroup k ≃* (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ where
  toFun g :=
    ⟨MonoidAlgebra.single 1 (symmMat2A g) + MonoidAlgebra.single swap01 (symmMat2B g),
      MonoidAlgebra.single 1 (symmMat2A g⁻¹) + MonoidAlgebra.single swap01 (symmMat2B g⁻¹),
      by
        apply groupAlgS2ToMat2_injective k
        rw [map_mul, groupAlgS2ToMat2_single_add, groupAlgS2ToMat2_single_add,
          ← symmMat2Subgroup_val_eq, ← symmMat2Subgroup_val_eq, map_one]
        exact g.1.val_inv,
      by
        apply groupAlgS2ToMat2_injective k
        rw [map_mul, groupAlgS2ToMat2_single_add, groupAlgS2ToMat2_single_add,
          ← symmMat2Subgroup_val_eq, ← symmMat2Subgroup_val_eq, map_one]
        exact g.1.inv_val⟩
  invFun u :=
    ⟨Units.map (groupAlgS2ToMat2 k).toMonoidHom u,
      by
        change (groupAlgS2ToMat2 k u.1) 0 0 = (groupAlgS2ToMat2 k u.1) 1 1 ∧
          (groupAlgS2ToMat2 k u.1) 0 1 = (groupAlgS2ToMat2 k u.1) 1 0
        rw [groupAlgS2ToMat2_apply]; exact ⟨rfl, rfl⟩⟩
  left_inv g := by
    ext
    · change (groupAlgS2ToMat2 k _ : Matrix (Fin 2) (Fin 2) k) 0 0 = symmMat2A g
      rw [groupAlgS2ToMat2_single_add, symmMat2_apply_zero_zero]
    · change (groupAlgS2ToMat2 k _ : Matrix (Fin 2) (Fin 2) k) 0 1 = symmMat2B g
      rw [groupAlgS2ToMat2_single_add, symmMat2_apply_zero_one]
  right_inv u := by
    apply Units.ext
    change MonoidAlgebra.single 1 ((groupAlgS2ToMat2 k u.1) 0 0) +
      MonoidAlgebra.single swap01 ((groupAlgS2ToMat2 k u.1) 0 1) = u.1
    rw [groupAlgS2ToMat2_apply, symmMat2_apply_zero_zero, symmMat2_apply_zero_one]
    exact (groupAlgS2_eq_single_add_single k u.1).symm
  map_mul' g₁ g₂ := by
    apply Units.ext
    change MonoidAlgebra.single 1 (symmMat2A (g₁ * g₂)) +
        MonoidAlgebra.single swap01 (symmMat2B (g₁ * g₂)) =
      (MonoidAlgebra.single 1 (symmMat2A g₁) + MonoidAlgebra.single swap01 (symmMat2B g₁)) *
        (MonoidAlgebra.single 1 (symmMat2A g₂) + MonoidAlgebra.single swap01 (symmMat2B g₂))
    rw [groupAlgS2_single_add_mul, symmMat2A_mul, symmMat2B_mul]

@[simp, grind =] theorem symmMat2SubgroupMulEquivGroupAlgUnits_apply_val
    (g : symmMat2Subgroup k) :
    (symmMat2SubgroupMulEquivGroupAlgUnits k g).1 =
      MonoidAlgebra.single 1 (symmMat2A g) + MonoidAlgebra.single swap01 (symmMat2B g) := rfl

@[simp, grind =] theorem symmMat2SubgroupMulEquivGroupAlgUnits_symm_a
    (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) :
    symmMat2A ((symmMat2SubgroupMulEquivGroupAlgUnits k).symm u) = u.1.coeff 1 := by
  change (groupAlgS2ToMat2 k u.1) 0 0 = u.1.coeff 1
  rw [groupAlgS2ToMat2_apply, symmMat2_apply_zero_zero]

@[simp, grind =] theorem symmMat2SubgroupMulEquivGroupAlgUnits_symm_b
    (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) :
    symmMat2B ((symmMat2SubgroupMulEquivGroupAlgUnits k).symm u) = u.1.coeff swap01 := by
  change (groupAlgS2ToMat2 k u.1) 0 1 = u.1.coeff swap01
  rw [groupAlgS2ToMat2_apply, symmMat2_apply_zero_one]

/-- The isomorphism `G ≃* U(k[S₂])` sends `kˣ I₂` onto `U(k{e})`. -/
theorem symmMat2SubgroupMulEquivGroupAlgUnits_mem_scalar_iff (g : symmMat2Subgroup k) :
    symmMat2SubgroupMulEquivGroupAlgUnits k g ∈ scalarGroupAlgUnits k ↔
      g ∈ scalarMat2Subgroup k := by
  rw [mem_scalarGroupAlgUnits_iff, symmMat2SubgroupMulEquivGroupAlgUnits_apply_val]
  simp [MonoidAlgebra.coeff_single, swap01_ne_one.symm]

/-- Ring endomorphism of `k[S₂]` applying `φ : k →+* k` coefficientwise. -/
noncomputable def mapCoeffGroupAlgS2 (φ : k →+* k) :
    MonoidAlgebra k (Equiv.Perm (Fin 2)) →+* MonoidAlgebra k (Equiv.Perm (Fin 2)) where
  toFun x := MonoidAlgebra.single 1 (φ (x.coeff 1)) +
    MonoidAlgebra.single swap01 (φ (x.coeff swap01))
  map_one' := by
    rw [MonoidAlgebra.one_def]
    simp [MonoidAlgebra.coeff_single, swap01_ne_one.symm]
  map_mul' x y := by
    conv_lhs =>
      rw [groupAlgS2_eq_single_add_single k x, groupAlgS2_eq_single_add_single k y,
        groupAlgS2_single_add_mul]
    rw [groupAlgS2_single_add_mul]
    simp [MonoidAlgebra.coeff_single, swap01_ne_one, swap01_ne_one.symm, map_add, map_mul]
  map_zero' := by simp
  map_add' x y := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, MonoidAlgebra.single_add]
    abel

/-- Coefficient formula for `mapCoeffGroupAlgS2`. -/
@[simp, grind =] theorem mapCoeffGroupAlgS2_coeff (φ : k →+* k)
    (x : MonoidAlgebra k (Equiv.Perm (Fin 2))) (σ : Equiv.Perm (Fin 2)) :
    (mapCoeffGroupAlgS2 k φ x).coeff σ = φ (x.coeff σ) := by
  rcases perm_fin2_eq_one_or_swap01 σ with rfl | rfl <;>
    simp [mapCoeffGroupAlgS2, MonoidAlgebra.coeff_single, swap01_ne_one, swap01_ne_one.symm]

/-- Natural coefficientwise action of `RingAut k` on `U(k[S₂])`,
sending `a e + b (12)` to `φ(a) e + φ(b) (12)`. -/
noncomputable def autActionGroupAlgUnits :
    RingAut k →* MulAut (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ where
  toFun φ :=
    { toFun := Units.map (mapCoeffGroupAlgS2 k φ.toRingHom).toMonoidHom
      invFun := Units.map (mapCoeffGroupAlgS2 k φ.symm.toRingHom).toMonoidHom
      left_inv u := by
        apply Units.ext; ext σ
        change (mapCoeffGroupAlgS2 k φ.symm.toRingHom
          (mapCoeffGroupAlgS2 k φ.toRingHom u.1)).coeff σ = u.1.coeff σ
        simp [mapCoeffGroupAlgS2_coeff]
      right_inv u := by
        apply Units.ext; ext σ
        change (mapCoeffGroupAlgS2 k φ.toRingHom
          (mapCoeffGroupAlgS2 k φ.symm.toRingHom u.1)).coeff σ = u.1.coeff σ
        simp [mapCoeffGroupAlgS2_coeff]
      map_mul' u v := map_mul (Units.map _) u v }
  map_one' := by
    ext u σ
    change (mapCoeffGroupAlgS2 k (1 : RingAut k).toRingHom u.1).coeff σ = u.1.coeff σ
    simp [mapCoeffGroupAlgS2_coeff]
  map_mul' φ₁ φ₂ := by
    ext u σ
    change (mapCoeffGroupAlgS2 k (φ₁ * φ₂).toRingHom u.1).coeff σ =
      (mapCoeffGroupAlgS2 k φ₁.toRingHom (mapCoeffGroupAlgS2 k φ₂.toRingHom u.1)).coeff σ
    simp [mapCoeffGroupAlgS2_coeff]

/-- Coefficient formula for `autActionGroupAlgUnits k φ`: it applies `φ` coefficientwise. -/
@[simp, grind =] theorem autActionGroupAlgUnits_coeff
    (φ : RingAut k) (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) (σ : Equiv.Perm (Fin 2)) :
    (autActionGroupAlgUnits k φ u).1.coeff σ = φ (u.1.coeff σ) :=
  mapCoeffGroupAlgS2_coeff k φ.toRingHom u.1 σ

/-- `symmMat2SubgroupMulEquivGroupAlgUnits k` is `RingAut k`-equivariant. -/
theorem symmMat2SubgroupMulEquivGroupAlgUnits_equivariant
    (φ : RingAut k) (g : symmMat2Subgroup k) :
    symmMat2SubgroupMulEquivGroupAlgUnits k (autActionSymmMat2 k φ g) =
      autActionGroupAlgUnits k φ (symmMat2SubgroupMulEquivGroupAlgUnits k g) := by
  apply Units.ext; ext σ
  rcases perm_fin2_eq_one_or_swap01 σ with rfl | rfl <;>
    simp [MonoidAlgebra.coeff_single, swap01_ne_one, swap01_ne_one.symm]

/-- `autActionGroupAlgUnits k` preserves `scalarGroupAlgUnits k`. -/
theorem autActionGroupAlgUnits_mem_scalar_iff
    (φ : RingAut k) (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) :
    autActionGroupAlgUnits k φ u ∈ scalarGroupAlgUnits k ↔ u ∈ scalarGroupAlgUnits k := by
  simp only [mem_scalarGroupAlgUnits_iff, autActionGroupAlgUnits_coeff,
    map_eq_zero_iff φ φ.injective]

/-- Induced automorphism of `U(k[S₂]) / U(k{e})` for a single `φ : RingAut k`. -/
noncomputable def autMapGroupAlgUnitsQuot (φ : RingAut k) :
    MulAut ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k) :=
  QuotientGroup.congr (scalarGroupAlgUnits k) (scalarGroupAlgUnits k)
    (autActionGroupAlgUnits k φ) (by
      ext u; simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (autActionGroupAlgUnits_mem_scalar_iff k φ v).mpr hv
      · intro hu
        refine ⟨(autActionGroupAlgUnits k φ).symm u, ?_,
          (autActionGroupAlgUnits k φ).apply_symm_apply u⟩
        rw [← autActionGroupAlgUnits_mem_scalar_iff k φ,
          (autActionGroupAlgUnits k φ).apply_symm_apply]
        exact hu)

/-- Induced action of `RingAut k` on `U(k[S₂]) / U(k{e})`. -/
noncomputable def autActionGroupAlgUnitsQuot :
    RingAut k →* MulAut ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k) where
  toFun := autMapGroupAlgUnitsQuot k
  map_one' := by
    ext q; refine QuotientGroup.induction_on q fun u ↦ ?_
    change QuotientGroup.mk (autActionGroupAlgUnits k 1 u) = QuotientGroup.mk u
    rw [map_one]; rfl
  map_mul' φ₁ φ₂ := by
    ext q; refine QuotientGroup.induction_on q fun u ↦ ?_
    change QuotientGroup.mk (autActionGroupAlgUnits k (φ₁ * φ₂) u) =
      QuotientGroup.mk (autActionGroupAlgUnits k φ₁ (autActionGroupAlgUnits k φ₂ u))
    rw [map_mul]; rfl

@[simp, grind =] theorem autActionGroupAlgUnitsQuot_mk
    (φ : RingAut k) (u : (MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ) :
    autActionGroupAlgUnitsQuot k φ (QuotientGroup.mk u) =
      QuotientGroup.mk (autActionGroupAlgUnits k φ u) := rfl

/-- Canonical quotient isomorphism `G / kˣ I₂ ≃* U(k[S₂]) / U(k{e})`. -/
noncomputable def symmMat2QuotMulEquivGroupAlgQuot :
    (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) ≃*
      ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k) :=
  QuotientGroup.congr (scalarMat2Subgroup k) (scalarGroupAlgUnits k)
    (symmMat2SubgroupMulEquivGroupAlgUnits k) (by
      ext u; simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact (symmMat2SubgroupMulEquivGroupAlgUnits_mem_scalar_iff k g).mpr hg
      · intro hu
        refine ⟨(symmMat2SubgroupMulEquivGroupAlgUnits k).symm u, ?_,
          (symmMat2SubgroupMulEquivGroupAlgUnits k).apply_symm_apply u⟩
        rw [← symmMat2SubgroupMulEquivGroupAlgUnits_mem_scalar_iff,
          (symmMat2SubgroupMulEquivGroupAlgUnits k).apply_symm_apply]
        exact hu)

@[simp, grind =] theorem symmMat2QuotMulEquivGroupAlgQuot_mk (g : symmMat2Subgroup k) :
    symmMat2QuotMulEquivGroupAlgQuot k (QuotientGroup.mk g) =
      QuotientGroup.mk (symmMat2SubgroupMulEquivGroupAlgUnits k g) := rfl

/-- Equivariant semidirect-product isomorphism
`(G / kˣ I₂) ⋊ Aut(k) ≃* (U(k[S₂]) / U(k{e})) ⋊ Aut(k)`. -/
noncomputable def semidirectMat2QuotMulEquivGroupAlgQuot :
    SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) (RingAut k)
        (autActionSymmMat2Quot k) ≃*
      SemidirectProduct ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k)
        (RingAut k) (autActionGroupAlgUnitsQuot k) where
  toFun x := ⟨symmMat2QuotMulEquivGroupAlgQuot k x.left, x.right⟩
  invFun y := ⟨(symmMat2QuotMulEquivGroupAlgQuot k).symm y.left, y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [SemidirectProduct.mul_left, map_mul]
      congr 1
      refine QuotientGroup.induction_on y.left fun g ↦ ?_
      simp [symmMat2SubgroupMulEquivGroupAlgUnits_equivariant]
    · rfl

@[simp, grind =] theorem semidirectMat2QuotMulEquivGroupAlgQuot_apply
    (x : SemidirectProduct (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) (RingAut k)
      (autActionSymmMat2Quot k)) :
    semidirectMat2QuotMulEquivGroupAlgQuot k x =
      ⟨symmMat2QuotMulEquivGroupAlgQuot k x.left, x.right⟩ := rfl

end GroupAlgebraS2

/-! ### 4. Infinitude of the Quotient Group over an Infinite Field -/

section Infinitude

variable (k : Type*) [Field k] [Infinite k]

/-- Over an infinite field `k`, the quotient `G / kˣ I₂` is infinite (parametrized by `t ≠ ±1`
via the coset of `symmMat2 1 t`). -/
theorem infinite_symmMat2Quot : Infinite (symmMat2Subgroup k ⧸ scalarMat2Subgroup k) := by
  let S : Set k := ({1, -1} : Set k)ᶜ
  have hS : Infinite S := Set.Infinite.to_subtype
    ((Set.finite_singleton (1 : k) |>.union (Set.finite_singleton (-1 : k))).infinite_compl)
  let mkElt (t : S) : symmMat2Subgroup k :=
    mkSymmMat2 1 t.1
      (fun h ↦ t.2 (Or.inl h.symm))
      (fun h ↦ t.2 (Or.inr (Set.mem_singleton_iff.mpr (neg_eq_iff_eq_neg.mp h.symm))))
  let f : S → symmMat2Subgroup k ⧸ scalarMat2Subgroup k := fun t ↦ QuotientGroup.mk (mkElt t)
  refine Infinite.of_injective f fun t₁ t₂ h ↦ ?_
  have hmem : (mkElt t₁)⁻¹ * mkElt t₂ ∈ scalarMat2Subgroup k := QuotientGroup.eq.mp h
  have hprod : mkElt t₁ * ((mkElt t₁)⁻¹ * mkElt t₂) = mkElt t₂ := mul_inv_cancel_left _ _
  have hb0 : symmMat2B ((mkElt t₁)⁻¹ * mkElt t₂) = 0 := (mem_scalarMat2Subgroup_iff _).mp hmem
  have ha_eq : symmMat2A (mkElt t₁ * ((mkElt t₁)⁻¹ * mkElt t₂)) = symmMat2A (mkElt t₂) :=
    congrArg symmMat2A hprod
  have hb_eq : symmMat2B (mkElt t₁ * ((mkElt t₁)⁻¹ * mkElt t₂)) = symmMat2B (mkElt t₂) :=
    congrArg symmMat2B hprod
  simp only [symmMat2A_mul, symmMat2B_mul, hb0, mul_zero, add_zero, one_mul,
    symmMat2A_mkSymmMat2, symmMat2B_mkSymmMat2, mkElt] at ha_eq hb_eq
  apply Subtype.ext
  rw [ha_eq] at hb_eq
  simpa using hb_eq

/-- Over an infinite field `k`, the quotient `U(k[S₂]) / U(k{e})` is infinite. -/
theorem infinite_groupAlgUnitsQuot :
    Infinite ((MonoidAlgebra k (Equiv.Perm (Fin 2)))ˣ ⧸ scalarGroupAlgUnits k) :=
  let _ := infinite_symmMat2Quot k
  Equiv.infinite_iff (symmMat2QuotMulEquivGroupAlgQuot k).toEquiv |>.mp inferInstance

end Infinitude

end Papers.arxiv_1106_4853
