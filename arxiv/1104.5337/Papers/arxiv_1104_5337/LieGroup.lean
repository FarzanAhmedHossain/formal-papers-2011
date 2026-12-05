module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Complex connections on
   conformal Kähler manifolds with Norden metric", arXiv:1104.5337 (v1),
   https://arxiv.org/abs/1104.5337v1. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1104_5337.Connections
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Four-Dimensional Lie Group Model `(G, J, g)` (`arXiv:1104.5337v1` §5)

Constructs the connected four-dimensional real Lie group `(G, J, g)` from Section 5 of Marta
Teofilova, *"Complex connections on conformal Kähler manifolds with Norden metric"*
(`arXiv:1104.5337v1`), indexed by real parameters `(lam, mu) : ℝ × ℝ`:

- The solvable semidirect-product Lie group `Semidirect4 lam mu` on `ℂ × ℂ`, equipped with its
  global chart, Hausdorff and connected topology, `C^∞` manifold structure, and `LieGroup`
  instance, together with the explicit Lie-algebra basis `{e₁, e₂, e₃, e₄}`.
- The left-invariant almost complex structure `lieJ0` (eq. `(5.1)`), the left-invariant Norden
  metric `lieMetric0CLM` (eq. `(5.2)`), and the smooth almost complex Norden structure
  `lieNorden lam mu` of complex dimension `2`.
- Explicit formulas for left-invariant vector fields `mulInvariantVectorField`, the Lie bracket
  (eq. `(5.3)`), the Levi-Civita connection (eq. `(5.5)`) via Koszul's formula (eq. `(5.4)`, with
  repaired component `∇_{e₂} e₃ = μ e₂ + λ e₄`), the fundamental tensor (eq. `(5.6)`), the Lee
  forms (eq. `(5.7)`), the Lee vector (eq. `(5.8)`), membership in `𝒲₁`, vanishing of `∇θ`,
  Proposition 5.1 (`𝒲₁⁰`), and the `16` basis components (eq. `(5.9)`) of `∇⁰` (with repaired
  `∇⁰_{e₃} e₄ = -λ e₃` and `∇⁰_{e₄} e₄ = μ e₃`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Norden
  Set TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Papers.arxiv_1104_5337

/-! ### 1. Connected 4D Semidirect-Product Lie Group `Semidirect4` -/

/-- The connected four-dimensional real semidirect-product Lie group `(ℂ × ℂ)` with product
`(w₁, z₁) * (w₂, z₂) = (w₁ + w₂, z₁ + exp ((λ + i μ) w₁) z₂)`. -/
@[ext] structure Semidirect4 (lam mu : ℝ) where
  /-- First complex coordinate `w ∈ ℂ`. -/
  w : ℂ
  /-- Second complex coordinate `z ∈ ℂ`. -/
  z : ℂ

namespace Semidirect4

/-- The parameter `α = λ + i μ : ℂ` governing the semidirect-product action. -/
def alpha (lam mu : ℝ) : ℂ := (lam : ℂ) + (mu : ℂ) * Complex.I

theorem alpha_def (lam mu : ℝ) : alpha lam mu = (lam : ℂ) + (mu : ℂ) * Complex.I := by rfl

/-- Coordinate bijection between `Semidirect4 lam mu` and `ℂ × ℂ`. -/
def toProd (lam mu : ℝ) : Semidirect4 lam mu ≃ ℂ × ℂ where
  toFun p := (p.w, p.z)
  invFun q := ⟨q.1, q.2⟩
  left_inv p := by rcases p with ⟨w, z⟩; rfl
  right_inv q := by rcases q with ⟨w, z⟩; rfl

@[simp] theorem toProd_apply (lam mu : ℝ) (p : Semidirect4 lam mu) :
    toProd lam mu p = (p.w, p.z) := by rfl

@[simp] theorem toProd_symm_apply (lam mu : ℝ) (q : ℂ × ℂ) :
    (toProd lam mu).symm q = ⟨q.1, q.2⟩ := by rfl

instance (lam mu : ℝ) : Mul (Semidirect4 lam mu) where
  mul p q := ⟨p.w + q.w, p.z + Complex.exp (alpha lam mu * p.w) * q.z⟩

instance (lam mu : ℝ) : One (Semidirect4 lam mu) where one := ⟨0, 0⟩

instance (lam mu : ℝ) : Inv (Semidirect4 lam mu) where
  inv p := ⟨-p.w, -(Complex.exp (-(alpha lam mu * p.w)) * p.z)⟩

@[simp] theorem mul_w {lam mu : ℝ} (p q : Semidirect4 lam mu) : (p * q).w = p.w + q.w := by rfl

@[simp] theorem mul_z {lam mu : ℝ} (p q : Semidirect4 lam mu) :
    (p * q).z = p.z + Complex.exp (alpha lam mu * p.w) * q.z := by rfl

@[simp] theorem one_w {lam mu : ℝ} : (1 : Semidirect4 lam mu).w = 0 := by rfl

@[simp] theorem one_z {lam mu : ℝ} : (1 : Semidirect4 lam mu).z = 0 := by rfl

@[simp] theorem inv_w {lam mu : ℝ} (p : Semidirect4 lam mu) : p⁻¹.w = -p.w := by rfl

@[simp] theorem inv_z {lam mu : ℝ} (p : Semidirect4 lam mu) :
    p⁻¹.z = -(Complex.exp (-(alpha lam mu * p.w)) * p.z) := by rfl

instance instGroup (lam mu : ℝ) : Group (Semidirect4 lam mu) where
  mul_assoc p q r := by
    ext <;> simp only [mul_w, mul_z, mul_add, Complex.exp_add] <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp
    · simp only [mul_z, inv_z, inv_w, one_z, mul_neg, neg_add_cancel]

instance instInhabited (lam mu : ℝ) : Inhabited (Semidirect4 lam mu) := ⟨1⟩

instance instTopologicalSpace (lam mu : ℝ) : TopologicalSpace (Semidirect4 lam mu) :=
  TopologicalSpace.induced (toProd lam mu) inferInstance

/-- Global coordinate homeomorphism `Semidirect4 lam mu ≃ₜ ℂ × ℂ`. -/
def toHomeomorph (lam mu : ℝ) : Semidirect4 lam mu ≃ₜ ℂ × ℂ :=
  (toProd lam mu).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp] theorem coe_toHomeomorph (lam mu : ℝ) :
    ⇑(toHomeomorph lam mu) = toProd lam mu := by rfl

@[simp] theorem coe_toHomeomorph_symm (lam mu : ℝ) :
    ⇑(toHomeomorph lam mu).symm = (toProd lam mu).symm := by rfl

instance instT2Space (lam mu : ℝ) : T2Space (Semidirect4 lam mu) :=
  (toHomeomorph lam mu).symm.t2Space

instance instConnectedSpace (lam mu : ℝ) : ConnectedSpace (Semidirect4 lam mu) where
  isPreconnected_univ := by
    have himg : ⇑(toHomeomorph lam mu) '' Set.univ = Set.univ :=
      Set.image_univ.trans (toHomeomorph lam mu).surjective.range_eq
    rw [← (toHomeomorph lam mu).isPreconnected_image, himg]
    exact isPreconnected_univ
  toNonempty := ⟨1⟩

instance instChartedSpace (lam mu : ℝ) : ChartedSpace (ℂ × ℂ) (Semidirect4 lam mu) :=
  (toHomeomorph lam mu).pullbackChartedSpace

instance instIsManifold (lam mu : ℝ) : IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ (Semidirect4 lam mu) :=
  (toHomeomorph lam mu).pullback_isManifold 𝓘(ℝ, ℂ × ℂ) ∞

/-- Global coordinate diffeomorphism `Semidirect4 lam mu ≃ₘ^∞ ℂ × ℂ`. -/
def toDiffeomorph (lam mu : ℝ) :
    Semidirect4 lam mu ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) :=
  (toHomeomorph lam mu).pullbackDiffeomorph 𝓘(ℝ, ℂ × ℂ) ∞

@[simp] theorem coe_toDiffeomorph (lam mu : ℝ) : ⇑(toDiffeomorph lam mu) = toProd lam mu :=
  Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ℂ × ℂ) ∞ (toHomeomorph lam mu)

@[simp] theorem coe_toDiffeomorph_symm (lam mu : ℝ) :
    ⇑(toDiffeomorph lam mu).symm = (toProd lam mu).symm :=
  Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, ℂ × ℂ) ∞ (toHomeomorph lam mu)

private def coordMul (lam mu : ℝ) (p : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℂ :=
  (p.1.1 + p.2.1, p.1.2 + Complex.exp (alpha lam mu * p.1.1) * p.2.2)

private def coordInv (lam mu : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-p.1, -(Complex.exp (-(alpha lam mu * p.1)) * p.2))

private theorem contDiff_coordMul (lam mu : ℝ) : ContDiff ℝ ∞ (coordMul lam mu) := by
  have hw₁ : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ p.1.1) := contDiff_fst.comp contDiff_fst
  have hexp : ContDiff ℝ ∞ (fun p : (ℂ × ℂ) × (ℂ × ℂ) ↦ Complex.exp (alpha lam mu * p.1.1)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul hw₁)
  exact (hw₁.add (contDiff_fst.comp contDiff_snd)).prodMk
    ((contDiff_snd.comp contDiff_fst).add (hexp.mul (contDiff_snd.comp contDiff_snd)))

private theorem contDiff_coordInv (lam mu : ℝ) : ContDiff ℝ ∞ (coordInv lam mu) := by
  have hexp : ContDiff ℝ ∞ (fun p : ℂ × ℂ ↦ Complex.exp (-(alpha lam mu * p.1))) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_fst).neg
  exact contDiff_fst.neg.prodMk (hexp.mul contDiff_snd).neg

instance instLieGroup (lam mu : ℝ) : LieGroup 𝓘(ℝ, ℂ × ℂ) ∞ (Semidirect4 lam mu) where
  contMDiff_mul := by
    let φ := toDiffeomorph lam mu
    have hmul : (fun p : Semidirect4 lam mu × Semidirect4 lam mu ↦ p.1 * p.2) =
        φ.symm ∘ (coordMul lam mu ∘ fun p ↦ (φ p.1, φ p.2)) := by
      funext p; ext <;> simp [φ, coordMul]
    have hφ : ContMDiff (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, (ℂ × ℂ) × ℂ × ℂ) ∞
        (fun p : Semidirect4 lam mu × Semidirect4 lam mu ↦ (φ p.1, φ p.2)) :=
      (φ.contMDiff.comp contMDiff_fst).prodMk_space (φ.contMDiff.comp contMDiff_snd)
    rw [hmul]
    exact φ.symm.contMDiff.comp ((contDiff_coordMul lam mu).comp_contMDiff hφ)
  contMDiff_inv := by
    let φ := toDiffeomorph lam mu
    have hinv : (fun p : Semidirect4 lam mu ↦ p⁻¹) = φ.symm ∘ coordInv lam mu ∘ φ := by
      funext p; ext <;> simp [φ, coordInv]
    rw [hinv]
    exact φ.symm.contMDiff.comp ((contDiff_coordInv lam mu).contMDiff.comp φ.contMDiff)

end Semidirect4

/-! ### 2. Lie-Algebra Basis `{e₁, e₂, e₃, e₄}`, `J`, and Norden Metric `g` -/

section LieAlgebraSetup

/-- First basis vector `e₁ = (1, 1/2)` of `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`. -/
def lieE₁ {lam mu : ℝ} : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) := (1, 1 / 2)

/-- Second basis vector `e₂ = (i, i/2)` of `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`. -/
def lieE₂ {lam mu : ℝ} : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
  (Complex.I, Complex.I / 2)

/-- Third basis vector `e₃ = (i, -i/2)` of `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`. -/
def lieE₃ {lam mu : ℝ} : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
  (Complex.I, -(Complex.I / 2))

/-- Fourth basis vector `e₄ = (-1, 1/2)` of `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`. -/
def lieE₄ {lam mu : ℝ} : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) := (-1, 1 / 2)

/-- Indexed Lie-algebra basis family `Fin 4 → GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`.
-/
def lieE {lam mu : ℝ} : Fin 4 → GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)
  | 0 => lieE₁
  | 1 => lieE₂
  | 2 => lieE₃
  | 3 => lieE₄

@[simp] theorem lieE_zero {lam mu : ℝ} : lieE (lam := lam) (mu := mu) 0 = lieE₁ := by rfl
@[simp] theorem lieE_one {lam mu : ℝ} : lieE (lam := lam) (mu := mu) 1 = lieE₂ := by rfl
@[simp] theorem lieE_two {lam mu : ℝ} : lieE (lam := lam) (mu := mu) 2 = lieE₃ := by rfl
@[simp] theorem lieE_three {lam mu : ℝ} : lieE (lam := lam) (mu := mu) 3 = lieE₄ := by rfl

private theorem fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i <;> assumption

private def glToProd (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) ≃ₗ[ℝ] (ℂ × ℂ) where
  toFun p := p
  invFun q := q
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem glToProd_apply (lam mu : ℝ)
    (p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) : glToProd lam mu p = p := rfl

private theorem glToProd_lieE₁ (lam mu : ℝ) :
    glToProd lam mu lieE₁ = (((1 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)) := by
  rw [glToProd_apply, lieE₁]; apply Prod.ext <;> apply Complex.ext <;> simp

private theorem glToProd_lieE₂ (lam mu : ℝ) :
    glToProd lam mu lieE₂ = (Complex.I, ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [glToProd_apply, lieE₂]
  apply Prod.ext <;> apply Complex.ext <;> simp [div_eq_mul_inv, mul_comm]

private theorem glToProd_lieE₃ (lam mu : ℝ) :
    glToProd lam mu lieE₃ = (Complex.I, -(((1 / 2 : ℝ) : ℂ) * Complex.I)) := by
  rw [glToProd_apply, lieE₃]
  apply Prod.ext <;> apply Complex.ext <;> simp [div_eq_mul_inv, mul_comm]

private theorem glToProd_lieE₄ (lam mu : ℝ) :
    glToProd lam mu lieE₄ = (((-1 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)) := by
  rw [glToProd_apply, lieE₄]; apply Prod.ext <;> apply Complex.ext <;> simp

private def lieCoordEquiv (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p :=
    let q := glToProd lam mu p
    ![q.1.re / 2 + q.2.re, q.1.im / 2 + q.2.im, q.1.im / 2 - q.2.im, -q.1.re / 2 + q.2.re]
  invFun c :=
    (glToProd lam mu).symm
      (c 0 • ((1 : ℂ), (1 / 2 : ℂ)) + c 1 • (Complex.I, Complex.I / 2) +
        c 2 • (Complex.I, -(Complex.I / 2)) + c 3 • ((-1 : ℂ), (1 / 2 : ℂ)))
  left_inv p := by
    apply (glToProd lam mu).injective
    simp only [LinearEquiv.apply_symm_apply]
    apply Prod.ext <;> apply Complex.ext <;>
      simp [Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  right_inv c := by
    ext i
    fin_cases i <;>
      simp [Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_add' p q := by
    ext i
    fin_cases i <;>
      simp [map_add, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  map_smul' r p := by
    ext i
    fin_cases i <;>
      simp [map_smul, Complex.real_smul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- The real basis `(e₁, e₂, e₃, e₄)` of `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`. -/
def lieBasis {lam mu : ℝ} :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :=
  Module.Basis.ofEquivFun (lieCoordEquiv lam mu)

@[simp] theorem lieBasis_apply {lam mu : ℝ} (i : Fin 4) :
    lieBasis (lam := lam) (mu := mu) i = lieE i := by
  apply (glToProd lam mu).injective
  rw [lieBasis, Module.Basis.coe_ofEquivFun]
  change glToProd lam mu ((lieCoordEquiv lam mu).symm (Pi.single i 1)) =
    glToProd lam mu (lieE i)
  simp only [lieCoordEquiv, LinearEquiv.coe_symm_mk, LinearEquiv.apply_symm_apply]
  fin_cases i <;>
    simp [glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄, div_eq_mul_inv,
      mul_comm]

/-- Pointwise almost complex structure `J₀(w, z) = (i w, -i z)` on `GroupLieAlgebra`. -/
def lieJ0 {lam mu : ℝ} :
    AlmostComplexStructure (GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) where
  toLinearMap :=
    { toFun := fun (p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) ↦
        (Complex.I * p.1, -(Complex.I * p.2))
      map_add' := fun p q ↦ by
        apply (glToProd lam mu).injective; apply Prod.ext
        · change Complex.I * (p.1 + q.1) = Complex.I * p.1 + Complex.I * q.1; ring
        · change -(Complex.I * (p.2 + q.2)) = -(Complex.I * p.2) + -(Complex.I * q.2); ring
      map_smul' := fun r p ↦ by
        apply (glToProd lam mu).injective; apply Prod.ext
        · change Complex.I * ((r : ℂ) * p.1) = (r : ℂ) * (Complex.I * p.1); ring
        · change -(Complex.I * ((r : ℂ) * p.2)) = (r : ℂ) * (-(Complex.I * p.2)); ring }
  square_neg := by
    apply LinearMap.ext; intro p; apply (glToProd lam mu).injective; apply Prod.ext
    · change Complex.I * (Complex.I * p.1) = -p.1
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · change -(Complex.I * -(Complex.I * p.2)) = -p.2
      rw [mul_neg, neg_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem lieJ0_apply {lam mu : ℝ}
    (p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieJ0 p = (Complex.I * p.1, -(Complex.I * p.2)) := by rfl

private theorem glToProd_lieJ0 (lam mu : ℝ)
    (p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    glToProd lam mu (lieJ0 p) =
      (Complex.I * (glToProd lam mu p).1, -(Complex.I * (glToProd lam mu p).2)) := rfl

private theorem glToProd_lieJ0_toLinearMap (lam mu : ℝ)
    (p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    glToProd lam mu (lieJ0.toLinearMap p) =
      (Complex.I * (glToProd lam mu p).1, -(Complex.I * (glToProd lam mu p).2)) := rfl

/-- First identity of `(5.1)`: `J e₁ = e₃`. -/
@[simp] theorem lieJ0_lieE1 {lam mu : ℝ} :
    lieJ0 (lieE₁ (lam := lam) (mu := mu)) = lieE₃ := by
  apply (glToProd lam mu).injective
  rw [glToProd_lieJ0, glToProd_lieE₁, glToProd_lieE₃]
  apply Prod.ext <;> apply Complex.ext <;> simp

/-- Second identity of `(5.1)`: `J e₂ = e₄`. -/
@[simp] theorem lieJ0_lieE2 {lam mu : ℝ} :
    lieJ0 (lieE₂ (lam := lam) (mu := mu)) = lieE₄ := by
  apply (glToProd lam mu).injective
  rw [glToProd_lieJ0, glToProd_lieE₂, glToProd_lieE₄]
  apply Prod.ext <;> apply Complex.ext <;> simp

/-- Third identity of `(5.1)`: `J e₃ = -e₁`. -/
@[simp] theorem lieJ0_lieE3 {lam mu : ℝ} :
    lieJ0 (lieE₃ (lam := lam) (mu := mu)) = -lieE₁ := by
  apply (glToProd lam mu).injective
  rw [glToProd_lieJ0, map_neg, glToProd_lieE₃, glToProd_lieE₁]
  apply Prod.ext <;> apply Complex.ext <;> simp

/-- Fourth identity of `(5.1)`: `J e₄ = -e₂`. -/
@[simp] theorem lieJ0_lieE4 {lam mu : ℝ} :
    lieJ0 (lieE₄ (lam := lam) (mu := mu)) = -lieE₂ := by
  apply (glToProd lam mu).injective
  rw [glToProd_lieJ0, map_neg, glToProd_lieE₄, glToProd_lieE₂]
  apply Prod.ext <;> apply Complex.ext <;> simp

private def lieMetric0Right (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ Complex.re (starRingEnd ℂ p.1 * q.2 + starRingEnd ℂ q.1 * p.2)
      map_add' := fun q₁ q₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, add_mul, Complex.add_re]
        ring
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
          RingHom.id_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring }

private theorem lieMetric0Right_apply (p q : ℂ × ℂ) :
    lieMetric0Right p q = Complex.re (starRingEnd ℂ p.1 * q.2 + starRingEnd ℂ q.1 * p.2) := rfl

private def lieMetric0CLM0 : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := lieMetric0Right
      map_add' := fun p₁ p₂ ↦ by
        apply ContinuousLinearMap.ext; intro q
        rw [add_apply, lieMetric0Right_apply, lieMetric0Right_apply, lieMetric0Right_apply]
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, mul_add, Complex.add_re]
        ring
      map_smul' := fun r p ↦ by
        apply ContinuousLinearMap.ext; intro q
        rw [smul_apply, lieMetric0Right_apply, lieMetric0Right_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal,
          RingHom.id_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring }

/-- Pointwise Norden bilinear form `g₀((w₁, z₁), (w₂, z₂)) = Re(w̄₁ z₂ + w̄₂ z₁)` on
`GroupLieAlgebra`. -/
def lieMetric0CLM {lam mu : ℝ} :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →L[ℝ] ℝ :=
  lieMetric0CLM0

theorem lieMetric0CLM_apply {lam mu : ℝ}
    (p q : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieMetric0CLM p q = Complex.re (starRingEnd ℂ p.1 * q.2 + starRingEnd ℂ q.1 * p.2) := by
  rfl

private theorem lieMetric0CLM_eq (lam mu : ℝ)
    (p q : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieMetric0CLM p q =
      (glToProd lam mu p).1.re * (glToProd lam mu q).2.re +
        (glToProd lam mu p).1.im * (glToProd lam mu q).2.im +
        (glToProd lam mu q).1.re * (glToProd lam mu p).2.re +
        (glToProd lam mu q).1.im * (glToProd lam mu p).2.im := by
  rw [lieMetric0CLM_apply]
  change Complex.re (starRingEnd ℂ (glToProd lam mu p).1 * (glToProd lam mu q).2 +
    starRingEnd ℂ (glToProd lam mu q).1 * (glToProd lam mu p).2) = _
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Signature signs `(1, 1, -1, -1)` for the basis `{e₁, e₂, e₃, e₄}`. -/
def lieEps : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem lieEps_sq (i : Fin 4) : lieEps i ^ 2 = 1 := by
  fin_cases i <;> norm_num [lieEps]

/-- Metric pairing `(5.2)` on the basis `{e₁, e₂, e₃, e₄}`: diagonal `(1, 1, -1, -1)`. -/
@[simp] theorem lieMetric0CLM_lieE {lam mu : ℝ} (i j : Fin 4) :
    lieMetric0CLM (lieE (lam := lam) (mu := mu) i) (lieE j) =
      if i = j then lieEps i else 0 := by
  rw [lieMetric0CLM_eq lam mu]
  fin_cases i <;> fin_cases j <;>
    simp [glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄, lieEps] <;>
    norm_num

/-- `lieMetric0CLM` defines a Norden metric for `lieJ0` on `GroupLieAlgebra`. -/
theorem lieMetric0_isNordenMetric (lam mu : ℝ) :
    IsNordenMetric (lieJ0 (lam := lam) (mu := mu)) lieMetric0CLM.toBilinForm := by
  have hsymm : ∀ p q : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu),
      lieMetric0CLM p q = lieMetric0CLM q p := fun p q ↦ by
    rw [lieMetric0CLM_apply, lieMetric0CLM_apply, add_comm]
  have hnd : ∀ p : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu),
      (∀ q, lieMetric0CLM p q = 0) → p = 0 := by
    intro p hp
    rw [← (lieBasis (lam := lam) (mu := mu)).sum_repr p]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcoeff : (lieBasis (lam := lam) (mu := mu)).repr p i * lieEps i = 0 := by
      have hex := congrArg (fun x ↦ lieMetric0CLM x (lieE i))
        ((lieBasis (lam := lam) (mu := mu)).sum_repr p)
      rw [show lieMetric0CLM p (lieE i) = 0 from hp (lieE i), map_sum,
        FunLike.coe_sum, Finset.sum_apply] at hex
      simp only [map_smul, smul_apply, smul_eq_mul, lieBasis_apply, lieMetric0CLM_lieE, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hex
      exact hex
    have heps : lieEps i ≠ 0 := fun hz ↦ by
      have h1 := lieEps_sq i; rw [hz, zero_pow (by norm_num)] at h1; norm_num at h1
    rw [(mul_eq_zero.mp hcoeff).resolve_right heps, zero_smul]
  rw [isNordenMetric_iff]
  refine ⟨⟨hsymm⟩, ⟨hnd, fun q hq ↦ hnd q fun p ↦ (hsymm q p).trans (hq p)⟩, fun p q ↦ ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    lieMetric0CLM_eq lam mu, lieMetric0CLM_eq lam mu, glToProd_lieJ0, glToProd_lieJ0]
  simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  ring

/-- The left-invariant smooth almost complex Norden structure `(G, J, g)` of Section 5. -/
def lieNorden (lam mu : ℝ) : AlmostComplexNordenStructure 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
  leftInvariantAlmostComplexNorden lieJ0 lieMetric0CLM (lieMetric0_isNordenMetric lam mu)

theorem lieNorden_def (lam mu : ℝ) :
    lieNorden lam mu =
      leftInvariantAlmostComplexNorden lieJ0 lieMetric0CLM (lieMetric0_isNordenMetric lam mu) := by
  rfl

/-- The complex dimension of `(Semidirect4 lam mu, lieNorden lam mu)` is `n = 2`. -/
@[simp] theorem lieNorden_halfDim (lam mu : ℝ) : (lieNorden lam mu).halfDim = 2 := by
  rw [AlmostComplexNordenStructure.halfDim_def]
  have hdim : Module.finrank ℝ (ℂ × ℂ) = 4 := by
    have hb := Module.finrank_eq_card_basis (lieBasis (lam := lam) (mu := mu))
    change Module.finrank ℝ (ℂ × ℂ) = Fintype.card (Fin 4) at hb
    simpa using hb
  rw [hdim]

end LieAlgebraSetup

/-! ### 3. Left-Invariant Vector Fields and Lie Brackets `(5.3)` -/

section LieBrackets

private theorem extChartAt_semidirect4 (lam mu : ℝ) (p : Semidirect4 lam mu) :
    extChartAt 𝓘(ℝ, ℂ × ℂ) p =
      (Semidirect4.toHomeomorph lam mu).toEquiv.transPartialEquiv (PartialEquiv.refl (ℂ × ℂ)) := by
  rw [Homeomorph.pullbackChartedSpace_extChartAt, extChartAt_model_space_eq_id]

private theorem hasMFDerivAt_toHomeomorph (lam mu : ℝ) (p : Semidirect4 lam mu) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu) p
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
  refine ⟨(Semidirect4.toHomeomorph lam mu).continuous.continuousAt, ?_⟩
  have hfun : writtenInExtChartAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) p (Semidirect4.toHomeomorph lam mu) =
      _root_.id := by
    funext q; rw [writtenInExtChartAt, extChartAt_semidirect4, extChartAt_model_space_eq_id]
    exact (Semidirect4.toHomeomorph lam mu).apply_symm_apply q
  rw [hfun]
  exact (hasFDerivAt_id (𝕜 := ℝ) (x := _)).hasFDerivWithinAt

private theorem hasMFDerivAt_toHomeomorph_symm (lam mu : ℝ) (q : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu).symm q
      (ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
  refine ⟨(Semidirect4.toHomeomorph lam mu).symm.continuous.continuousAt, ?_⟩
  have hfun : writtenInExtChartAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) q
      (Semidirect4.toHomeomorph lam mu).symm = _root_.id := by
    funext y; rw [writtenInExtChartAt, extChartAt_semidirect4, extChartAt_model_space_eq_id]
    exact (Semidirect4.toHomeomorph lam mu).apply_symm_apply y
  rw [hfun]
  exact (hasFDerivAt_id (𝕜 := ℝ) (x := _)).hasFDerivWithinAt

private theorem mfderiv_toHomeomorph_inverse (lam mu : ℝ) (p : Semidirect4 lam mu)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu p)) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu) p).inverse v = v := by
  let e := Semidirect4.toHomeomorph lam mu
  have hf := (hasMFDerivAt_toHomeomorph lam mu p).mfderiv
  have hg := (hasMFDerivAt_toHomeomorph_symm lam mu (e p)).mfderiv
  have hinv : (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e p).inverse =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e.symm (e p) := by
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext w
    · have h1 := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ L w) hg
      have h2 := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ L (w : ℂ × ℂ)) hf
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e p) h1).trans h2
    · have h1 := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ L w) hf
      have h2 := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ L (w : ℂ × ℂ)) hg
      exact (congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e.symm (e p)) h1).trans h2
  rw [hinv]
  exact congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) ↦ L v) hg

private theorem mfderiv_semidirect4_eq {lam mu : ℝ}
    {f : Semidirect4 lam mu → Semidirect4 lam mu} {p : Semidirect4 lam mu}
    {f' : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)}
    (hf : HasFDerivAt (fun q ↦ Semidirect4.toProd lam mu (f ((Semidirect4.toProd lam mu).symm q)))
      f' (Semidirect4.toProd lam mu p)) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) f p = f' := by
  let e := Semidirect4.toHomeomorph lam mu
  have hcomp : f = (⇑e.symm ∘ (fun q ↦ e (f (e.symm q)))) ∘ ⇑e := by funext x; simp [e]
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (fun q ↦ e (f (e.symm q))) (e p) f' :=
    hf.hasMFDerivAt
  have h2 := (hasMFDerivAt_toHomeomorph_symm lam mu (e (f (e.symm (e p))))).comp (e p) h1
  have h3 := h2.comp p (hasMFDerivAt_toHomeomorph lam mu p)
  rw [← hcomp] at h3
  rw [h3.mfderiv]
  apply ContinuousLinearMap.ext; intro v; let v' : ℂ × ℂ := v
  change ((ContinuousLinearMap.id ℝ (ℂ × ℂ) ∘SL f') ∘SL ContinuousLinearMap.id ℝ (ℂ × ℂ)) v' =
    f' v'
  simp

/-- Explicit coordinate formula for a left-invariant vector field on `Semidirect4 lam mu`:
`(mulInvariantVectorField a p) = (a.1, exp ((λ + i μ) p.w) a.2)`. -/
theorem mulInvariantVectorField_semidirect4 {lam mu : ℝ}
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (p : Semidirect4 lam mu) :
    mulInvariantVectorField a p =
      (a.1, Complex.exp (Semidirect4.alpha lam mu * p.w) * a.2) := by
  let L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (v.1, Complex.exp (Semidirect4.alpha lam mu * p.w) * v.2)
        map_add' := fun v₁ v₂ ↦ by apply Prod.ext <;> simp [mul_add]
        map_smul' := fun r v ↦ by
          apply Prod.ext
          · simp [Complex.real_smul]
          · simp [Complex.real_smul]; ring }
  have hf : HasFDerivAt
      (fun q ↦ Semidirect4.toProd lam mu (p * (Semidirect4.toProd lam mu).symm q))
      L (Semidirect4.toProd lam mu (1 : Semidirect4 lam mu)) := by
    have heq : (fun q ↦ Semidirect4.toProd lam mu (p * (Semidirect4.toProd lam mu).symm q)) =
        fun q ↦ (p.w, p.z) + L q := by funext q; apply Prod.ext <;> simp [L]
    have hpt : Semidirect4.toProd lam mu (1 : Semidirect4 lam mu) = (0, 0) := by
      apply Prod.ext <;> simp
    rw [heq, hpt]
    have hadd := (hasFDerivAt_const (p.w, p.z) (0, 0)).add L.hasFDerivAt
    rw [zero_add] at hadd
    exact hadd
  rw [mulInvariantVectorField, mfderiv_semidirect4_eq hf]
  rfl

private theorem mulInvariantVectorField_add_apply {lam mu : ℝ}
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    mulInvariantVectorField (a + b) x =
      mulInvariantVectorField a x + mulInvariantVectorField b x := by
  rw [mulInvariantVectorField_add, Pi.add_apply]

private theorem mulInvariantVectorField_sub_apply {lam mu : ℝ}
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    mulInvariantVectorField (a - b) x =
      mulInvariantVectorField a x - mulInvariantVectorField b x := by
  have h := mulInvariantVectorField_add_apply (a - b) b x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem mulInvariantVectorField_smul_apply {lam mu : ℝ} (r : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    mulInvariantVectorField (r • a) x = r • mulInvariantVectorField a x := by
  rw [mulInvariantVectorField_smul, Pi.smul_apply]

private def coordVF (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (q : ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) q :=
  ((glToProd lam mu a).1, Complex.exp (Semidirect4.alpha lam mu * q.1) * (glToProd lam mu a).2)

private theorem mpullback_coordVF (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    VectorField.mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu)
        (coordVF lam mu a) =
      mulInvariantVectorField a := by
  funext p
  rw [VectorField.mpullback_apply, mfderiv_toHomeomorph_inverse,
    mulInvariantVectorField_semidirect4]
  rfl

private theorem hasFDerivAt_coordVF_zero (lam mu : ℝ)
    (c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    HasFDerivAt (coordVF lam mu c)
      (LinearMap.toContinuousLinearMap
        { toFun := fun v : ℂ × ℂ ↦
            (0, Semidirect4.alpha lam mu * v.1 * (glToProd lam mu c).2)
          map_add' := fun v₁ v₂ ↦ by apply Prod.ext <;> simp; ring
          map_smul' := fun (r : ℝ) v ↦ by
            apply Prod.ext
            · simp
            · change Semidirect4.alpha lam mu * ((r : ℂ) * v.1) * (glToProd lam mu c).2 =
                (r : ℂ) * (Semidirect4.alpha lam mu * v.1 * (glToProd lam mu c).2)
              ring })
      (0, 0) := by
  let q₀ := glToProd lam mu c
  let dα : (ℂ × ℂ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v : ℂ × ℂ ↦ Semidirect4.alpha lam mu * v.1
        map_add' := fun v₁ v₂ ↦ by simp [mul_add]
        map_smul' := fun (r : ℝ) v ↦ by
          change Semidirect4.alpha lam mu * ((r : ℂ) * v.1) =
            (r : ℂ) * (Semidirect4.alpha lam mu * v.1)
          ring }
  have hexp : HasFDerivAt (fun q : ℂ × ℂ ↦ Complex.exp (Semidirect4.alpha lam mu * q.1))
      dα (0, 0) := by
    have he :=
      (Complex.hasDerivAt_exp (Semidirect4.alpha lam mu * (0 : ℂ × ℂ).1)).comp_hasFDerivAt
        (0, 0) dα.hasFDerivAt
    rw [Prod.fst_zero, mul_zero, Complex.exp_zero, one_smul] at he
    exact he
  change HasFDerivAt
    (fun q : ℂ × ℂ ↦ (q₀.1, Complex.exp (Semidirect4.alpha lam mu * q.1) * q₀.2)) _ (0, 0)
  convert (hasFDerivAt_const q₀.1 (0, 0)).prodMk (hexp.mul_const q₀.2) using 1
  apply ContinuousLinearMap.ext; intro v; apply Prod.ext <;> simp [dα, q₀, mul_assoc, mul_comm]

/-- Explicit Lie bracket on `GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)`:
`⁅a, b⁆ = (0, (λ + i μ) (a.1 b.2 - a.2 b.1))`. -/
theorem bracket_semidirect4 {lam mu : ℝ}
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    ⁅a, b⁆ = (0, Semidirect4.alpha lam mu * (a.1 * b.2 - a.2 * b.1)) := by
  have : IsManifold 𝓘(ℝ, ℂ × ℂ) (minSmoothness ℝ 2) (Semidirect4 lam mu) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hmd (c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent (T% (coordVF lam mu c)) (0, 0) :=
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt (𝕜 := ℝ)).2
      (hasFDerivAt_coordVF_zero lam mu c).differentiableAt
  have hc0 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
      (Semidirect4.toHomeomorph lam mu) 1 := by
    have hc' := (Semidirect4.toDiffeomorph lam mu).contMDiffAt (x := 1)
    rwa [Semidirect4.coe_toDiffeomorph, ← Semidirect4.coe_toHomeomorph] at hc'
  have hc : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (minSmoothness ℝ 2)
      (Semidirect4.toHomeomorph lam mu) 1 := hc0.of_le (by simp)
  have hpull := VectorField.mpullback_mlieBracket
    (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ × ℂ))
    (f := Semidirect4.toHomeomorph lam mu) (V := coordVF lam mu a) (W := coordVF lam mu b)
    (x₀ := (1 : Semidirect4 lam mu)) (hmd a) (hmd b) hc le_rfl
  rw [mpullback_coordVF, mpullback_coordVF] at hpull
  have hleft : VectorField.mpullback 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Semidirect4.toHomeomorph lam mu)
      (mlieBracket 𝓘(ℝ, ℂ × ℂ) (coordVF lam mu a) (coordVF lam mu b)) 1 =
      mlieBracket 𝓘(ℝ, ℂ × ℂ) (coordVF lam mu a) (coordVF lam mu b) (0, 0) := by
    rw [VectorField.mpullback_apply, mfderiv_toHomeomorph_inverse]; rfl
  have hbr : VectorField.lieBracket ℝ (coordVF lam mu a) (coordVF lam mu b) (0, 0) =
      (fderiv ℝ (fun q ↦ (coordVF lam mu b q : ℂ × ℂ)) (0, 0)) (coordVF lam mu a (0, 0)) -
        (fderiv ℝ (fun q ↦ (coordVF lam mu a q : ℂ × ℂ)) (0, 0)) (coordVF lam mu b (0, 0)) :=
    congrFun (VectorField.lieBracket_eq (V := fun q ↦ (coordVF lam mu a q : ℂ × ℂ))
      (W := fun q ↦ (coordVF lam mu b q : ℂ × ℂ))) (0, 0)
  rw [GroupLieAlgebra.bracket_def, ← hpull, hleft, VectorField.mlieBracket_eq_lieBracket, hbr,
    (hasFDerivAt_coordVF_zero lam mu b).fderiv, (hasFDerivAt_coordVF_zero lam mu a).fderiv]
  apply (glToProd lam mu).injective
  apply Prod.ext <;> simp [coordVF, glToProd_apply] <;> ring

private theorem glToProd_bracket (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    glToProd lam mu ⁅a, b⁆ =
      (0, Semidirect4.alpha lam mu *
        ((glToProd lam mu a).1 * (glToProd lam mu b).2 -
          (glToProd lam mu a).2 * (glToProd lam mu b).1)) := by
  rw [bracket_semidirect4]; rfl

/-- Bracket relation `[e₁, e₂] = 0` in `(5.3)`. -/
@[simp] theorem bracket_e1_e2 (lam mu : ℝ) :
    ⁅lieE₁ (lam := lam) (mu := mu), lieE₂ (lam := lam) (mu := mu)⁆ = 0 := by
  apply (glToProd lam mu).injective
  rw [glToProd_bracket, map_zero, glToProd_lieE₁, glToProd_lieE₂]
  apply Prod.ext <;> apply Complex.ext <;> simp

/-- Bracket relation `[e₃, e₄] = 0` in `(5.3)`. -/
@[simp] theorem bracket_e3_e4 (lam mu : ℝ) :
    ⁅lieE₃ (lam := lam) (mu := mu), lieE₄ (lam := lam) (mu := mu)⁆ = 0 := by
  apply (glToProd lam mu).injective
  rw [glToProd_bracket, map_zero, glToProd_lieE₃, glToProd_lieE₄]
  apply Prod.ext <;> apply Complex.ext <;> simp

private theorem bracket_lieE_comb (lam mu : ℝ) (i j : Fin 4) :
    (i = 0 ∧ j = 3 →
      ⁅lieE (lam := lam) (mu := mu) i, lieE (lam := lam) (mu := mu) j⁆ =
        lam • (lieE₁ + lieE₄) + mu • (lieE₂ - lieE₃)) ∧
    (i = 1 ∧ j = 2 →
      ⁅lieE (lam := lam) (mu := mu) i, lieE (lam := lam) (mu := mu) j⁆ =
        lam • (lieE₁ + lieE₄) + mu • (lieE₂ - lieE₃)) ∧
    (i = 0 ∧ j = 2 →
      ⁅lieE (lam := lam) (mu := mu) i, lieE (lam := lam) (mu := mu) j⁆ =
        mu • (lieE₁ + lieE₄) - lam • (lieE₂ - lieE₃)) ∧
    (i = 1 ∧ j = 3 →
      ⁅lieE (lam := lam) (mu := mu) i, lieE (lam := lam) (mu := mu) j⁆ =
        -(mu • (lieE₁ + lieE₄) - lam • (lieE₂ - lieE₃))) := by
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first
    | (exfalso; obtain ⟨h1, h2⟩ := h
       first | exact absurd h1 (by decide) | exact absurd h2 (by decide))
    | (apply (glToProd lam mu).injective
       rw [Prod.ext_iff, Complex.ext_iff, Complex.ext_iff]
       simp only [lieE_zero, lieE_one, lieE_two, lieE_three, glToProd_bracket, map_neg, map_add,
         map_sub, map_smul, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄,
         Semidirect4.alpha, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
         Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im,
         Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
         Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
         Complex.zero_re, Complex.zero_im, Complex.real_smul]
       refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring)

/-- Bracket relation `[e₁, e₄] = λ(e₁ + e₄) + μ(e₂ - e₃)` in `(5.3)`. -/
theorem bracket_e1_e4 (lam mu : ℝ) :
    ⁅lieE₁ (lam := lam) (mu := mu), lieE₄ (lam := lam) (mu := mu)⁆ =
      lam • (lieE₁ (lam := lam) (mu := mu) + lieE₄) +
        mu • (lieE₂ (lam := lam) (mu := mu) - lieE₃) :=
  (bracket_lieE_comb lam mu 0 3).1 ⟨rfl, rfl⟩

/-- Bracket relation `[e₂, e₃] = λ(e₁ + e₄) + μ(e₂ - e₃)` in `(5.3)`. -/
theorem bracket_e2_e3 (lam mu : ℝ) :
    ⁅lieE₂ (lam := lam) (mu := mu), lieE₃ (lam := lam) (mu := mu)⁆ =
      lam • (lieE₁ (lam := lam) (mu := mu) + lieE₄) +
        mu • (lieE₂ (lam := lam) (mu := mu) - lieE₃) :=
  (bracket_lieE_comb lam mu 1 2).2.1 ⟨rfl, rfl⟩

/-- Bracket relation `[e₁, e₃] = μ(e₁ + e₄) - λ(e₂ - e₃)` in `(5.3)`. -/
theorem bracket_e1_e3 (lam mu : ℝ) :
    ⁅lieE₁ (lam := lam) (mu := mu), lieE₃ (lam := lam) (mu := mu)⁆ =
      mu • (lieE₁ (lam := lam) (mu := mu) + lieE₄) -
        lam • (lieE₂ (lam := lam) (mu := mu) - lieE₃) :=
  (bracket_lieE_comb lam mu 0 2).2.2.1 ⟨rfl, rfl⟩

/-- Bracket relation `[e₂, e₄] = -(μ(e₁ + e₄) - λ(e₂ - e₃))` in `(5.3)`. -/
theorem bracket_e2_e4 (lam mu : ℝ) :
    ⁅lieE₂ (lam := lam) (mu := mu), lieE₄ (lam := lam) (mu := mu)⁆ =
      -(mu • (lieE₁ (lam := lam) (mu := mu) + lieE₄) -
        lam • (lieE₂ (lam := lam) (mu := mu) - lieE₃)) :=
  (bracket_lieE_comb lam mu 1 3).2.2.2 ⟨rfl, rfl⟩

end LieBrackets

/-! ### 4. Koszul Formula `(5.4)` and Levi-Civita Connection `(5.5)` -/

section LeviCivitaLieGroup

private def lieNablaAlgRight (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) where
  toFun b :=
    let a' := glToProd lam mu a
    let b' := glToProd lam mu b
    (glToProd lam mu).symm
      ((mu * a'.1.re + lam * a'.1.im) • (Complex.I * b'.1) -
          (lam * b'.1.re - mu * b'.1.im) • a'.1,
        (mu * a'.1.re + lam * a'.1.im) • (Complex.I * b'.2) -
          (lam * b'.1.re - mu * b'.1.im) • a'.2 +
          lieMetric0CLM a b • ((lam : ℂ) - (mu : ℂ) * Complex.I))
  map_add' b₁ b₂ := by
    apply (glToProd lam mu).injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.fst_add, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, mul_add]
      ring
    · simp only [Prod.snd_add, Prod.fst_add, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, mul_add]
      ring
  map_smul' r b := by
    apply (glToProd lam mu).injective
    simp only [map_smul, RingHom.id_apply, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring

/-- Algebraic Levi-Civita connection map `(a, b) ↦ ∇_a b` on `GroupLieAlgebra` determined by
the Koszul formula `(5.4)`. -/
def lieNablaAlg (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) →ₗ[ℝ]
        GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) where
  toFun := lieNablaAlgRight lam mu
  map_add' a₁ a₂ := by
    ext b
    apply (glToProd lam mu).injective
    simp only [lieNablaAlgRight, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      add_apply, map_add, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.fst_add, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    · simp only [Prod.snd_add, Prod.fst_add, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
  map_smul' r a := by
    ext b
    apply (glToProd lam mu).injective
    simp only [lieNablaAlgRight, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    · simp only [Prod.smul_snd, Prod.smul_fst, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_mul]
      ring

theorem lieNablaAlg_apply (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieNablaAlg lam mu a b =
      ((mu * a.1.re + lam * a.1.im) • (Complex.I * b.1) - (lam * b.1.re - mu * b.1.im) • a.1,
        (mu * a.1.re + lam * a.1.im) • (Complex.I * b.2) - (lam * b.1.re - mu * b.1.im) • a.2 +
          lieMetric0CLM a b • ((lam : ℂ) - (mu : ℂ) * Complex.I)) := by
  rfl

private theorem glToProd_lieNablaAlg (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    glToProd lam mu (lieNablaAlg lam mu a b) =
      ((mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im) •
          (Complex.I * (glToProd lam mu b).1) -
          (lam * (glToProd lam mu b).1.re - mu * (glToProd lam mu b).1.im) •
          (glToProd lam mu a).1,
        (mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im) •
          (Complex.I * (glToProd lam mu b).2) -
          (lam * (glToProd lam mu b).1.re - mu * (glToProd lam mu b).1.im) •
          (glToProd lam mu a).2 +
          lieMetric0CLM a b • ((lam : ℂ) - (mu : ℂ) * Complex.I)) := rfl

/-- Algebraic Koszul identity `(5.4)` for `lieNablaAlg`. -/
theorem lieMetric0CLM_lieNablaAlg_koszul (lam mu : ℝ)
    (a b c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    2 * lieMetric0CLM (lieNablaAlg lam mu a b) c =
      lieMetric0CLM ⁅a, b⁆ c - lieMetric0CLM ⁅a, c⁆ b - lieMetric0CLM ⁅b, c⁆ a := by
  rw [lieMetric0CLM_eq lam mu, lieMetric0CLM_eq lam mu, lieMetric0CLM_eq lam mu,
    lieMetric0CLM_eq lam mu, glToProd_lieNablaAlg, glToProd_bracket, glToProd_bracket,
    glToProd_bracket, lieMetric0CLM_eq lam mu]
  simp only [Semidirect4.alpha, Complex.real_smul, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  ring

/-- Left-invariant formula for the Levi-Civita connection of `(lieNorden lam mu)`:
`∇_{X_a} X_b = X_{lieNablaAlg lam mu a b}`. -/
theorem lieNorden_cov_mulInvariantVectorField (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
      mulInvariantVectorField (lieNablaAlg lam mu a b) x := by
  have : LieGroup 𝓘(ℝ, ℂ × ℂ) (minSmoothness ℝ 3) (Semidirect4 lam mu) :=
    LieGroup.of_le (n := ∞) (by simp)
  rw [← sub_eq_zero]
  refine ((lieNorden lam mu).metric.nondegenerate x).1 _ fun w ↦ ?_
  let c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x w
  have hw : mulInvariantVectorField c x = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  rw [← hw]
  change (lieNorden lam mu).metric x _ (mulInvariantVectorField c x) = 0
  rw [map_sub, sub_apply, sub_eq_zero]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  have hK := (lieNorden lam mu).isLeviCivitaConnection.two_apply_eq_koszul
    ((contMDiff_mulInvariantVectorField_infty a).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField_infty b).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField_infty c).mdifferentiableAt (by simp)) (x := x)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hK
  have hconst (u v : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      (fun y : Semidirect4 lam mu ↦
        (lieNorden lam mu).metric y (mulInvariantVectorField u y)
          (mulInvariantVectorField v y)) =
        fun _ ↦ lieMetric0CLM u v := by
    funext y
    exact leftInvariantAlmostComplexNorden_metric_mulInvariant lieJ0 lieMetric0CLM
      (lieMetric0_isNordenMetric lam mu) u v y
  rw [hconst b c, hconst c a, hconst a b, mvfderiv_const, mvfderiv_const, mvfderiv_const,
    zero_apply, zero_apply, zero_apply, add_zero, sub_zero, zero_add] at hK
  have hbr (u v : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
      mlieBracket 𝓘(ℝ, ℂ × ℂ) (mulInvariantVectorField u) (mulInvariantVectorField v) x =
        mulInvariantVectorField ⁅u, v⁆ x := by
    rw [GroupLieAlgebra.bracket_def, mulInvariantVector_mlieBracket]
  rw [hbr a b, hbr a c, hbr b c] at hK
  simp only [lieNorden_def, leftInvariantAlmostComplexNorden_metric_mulInvariant] at hK ⊢
  rw [hK]
  exact (lieMetric0CLM_lieNablaAlg_koszul lam mu a b c).symm

private def nablaBasisExpected (lam mu : ℝ) :
    Fin 4 → Fin 4 → GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)
  | 0, 0 => mu • lieE₃ + lam • lieE₄
  | 0, 1 => 0
  | 0, 2 => mu • (lieE₁ + lieE₄)
  | 0, 3 => lam • lieE₁ - mu • lieE₃
  | 1, 0 => 0
  | 1, 1 => mu • lieE₃ + lam • lieE₄
  | 1, 2 => mu • lieE₂ + lam • lieE₄
  | 1, 3 => lam • (lieE₂ - lieE₃)
  | 2, 0 => lam • (lieE₂ - lieE₃)
  | 2, 1 => -lam • lieE₁ + mu • lieE₃
  | 2, 2 => -lam • lieE₁ + mu • lieE₂
  | 2, 3 => 0
  | 3, 0 => -mu • lieE₂ - lam • lieE₄
  | 3, 1 => mu • (lieE₁ + lieE₄)
  | 3, 2 => 0
  | 3, 3 => -lam • lieE₁ + mu • lieE₂

private theorem lieNorden_cov_lieE (lam mu : ℝ) (x : Semidirect4 lam mu) (i j : Fin 4) :
    (lieNorden lam mu).cov (mulInvariantVectorField (lieE j)) x
        (mulInvariantVectorField (lieE i) x) =
      mulInvariantVectorField (nablaBasisExpected lam mu i j) x := by
  rw [lieNorden_cov_mulInvariantVectorField]
  congr 1
  apply (glToProd lam mu).injective
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [nablaBasisExpected, lieE_zero, lieE_one, lieE_two, lieE_three, Prod.ext_iff,
      Complex.ext_iff, glToProd_lieNablaAlg, lieMetric0CLM_eq lam mu, map_zero, map_add, map_sub,
      map_smul, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄, Prod.fst_zero,
      Prod.snd_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.real_smul] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    ring

private theorem lieNorden_cov_lieE_zero (lam mu : ℝ) (x : Semidirect4 lam mu) (i j : Fin 4)
    (h : nablaBasisExpected lam mu i j = 0) :
    (lieNorden lam mu).cov (mulInvariantVectorField (lieE j)) x
        (mulInvariantVectorField (lieE i) x) = 0 := by
  rw [lieNorden_cov_lieE, h, mulInvariantVectorField_zero, Pi.zero_apply]

/-- Component `(5.5)`: `∇_{e₁} e₁ = μ e₃ + λ e₄`. -/
theorem lieNorden_cov_e1_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₁) x (mulInvariantVectorField lieE₁ x) =
      mulInvariantVectorField (mu • lieE₃ + lam • lieE₄) x :=
  lieNorden_cov_lieE lam mu x 0 0

/-- Component `(5.5)`: `∇_{e₂} e₂ = μ e₃ + λ e₄`. -/
theorem lieNorden_cov_e2_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₂) x (mulInvariantVectorField lieE₂ x) =
      mulInvariantVectorField (mu • lieE₃ + lam • lieE₄) x :=
  lieNorden_cov_lieE lam mu x 1 1

/-- Component `(5.5)`: `∇_{e₃} e₃ = -λ e₁ + μ e₂`. -/
theorem lieNorden_cov_e3_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₃) x (mulInvariantVectorField lieE₃ x) =
      mulInvariantVectorField (-lam • lieE₁ + mu • lieE₂) x :=
  lieNorden_cov_lieE lam mu x 2 2

/-- Component `(5.5)`: `∇_{e₄} e₄ = -λ e₁ + μ e₂`. -/
theorem lieNorden_cov_e4_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₄) x (mulInvariantVectorField lieE₄ x) =
      mulInvariantVectorField (-lam • lieE₁ + mu • lieE₂) x :=
  lieNorden_cov_lieE lam mu x 3 3

/-- Component `(5.5)`: `∇_{e₁} e₃ = μ (e₁ + e₄)`. -/
theorem lieNorden_cov_e1_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₃) x (mulInvariantVectorField lieE₁ x) =
      mulInvariantVectorField (mu • (lieE₁ + lieE₄)) x :=
  lieNorden_cov_lieE lam mu x 0 2

/-- Component `(5.5)`: `∇_{e₁} e₄ = λ e₁ - μ e₃`. -/
theorem lieNorden_cov_e1_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₄) x (mulInvariantVectorField lieE₁ x) =
      mulInvariantVectorField (lam • lieE₁ - mu • lieE₃) x :=
  lieNorden_cov_lieE lam mu x 0 3

/-- Component `(5.5)` (repaired from `μ e₁ + λ e₄`): `∇_{e₂} e₃ = μ e₂ + λ e₄`. -/
theorem lieNorden_cov_e2_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₃) x (mulInvariantVectorField lieE₂ x) =
      mulInvariantVectorField (mu • lieE₂ + lam • lieE₄) x :=
  lieNorden_cov_lieE lam mu x 1 2

/-- Component `(5.5)`: `∇_{e₂} e₄ = λ (e₂ - e₃)`. -/
theorem lieNorden_cov_e2_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₄) x (mulInvariantVectorField lieE₂ x) =
      mulInvariantVectorField (lam • (lieE₂ - lieE₃)) x :=
  lieNorden_cov_lieE lam mu x 1 3

/-- Component `∇_{e₁} e₂ = 0`. -/
theorem lieNorden_cov_e1_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₂) x (mulInvariantVectorField lieE₁ x) =
      0 :=
  lieNorden_cov_lieE_zero lam mu x 0 1 rfl

/-- Component `∇_{e₂} e₁ = 0`. -/
theorem lieNorden_cov_e2_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₁) x (mulInvariantVectorField lieE₂ x) =
      0 :=
  lieNorden_cov_lieE_zero lam mu x 1 0 rfl

/-- Component `∇_{e₃} e₁ = λ (e₂ - e₃)`. -/
theorem lieNorden_cov_e3_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₁) x (mulInvariantVectorField lieE₃ x) =
      mulInvariantVectorField (lam • (lieE₂ - lieE₃)) x :=
  lieNorden_cov_lieE lam mu x 2 0

/-- Component `∇_{e₃} e₂ = -λ e₁ + μ e₃`. -/
theorem lieNorden_cov_e3_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₂) x (mulInvariantVectorField lieE₃ x) =
      mulInvariantVectorField (-lam • lieE₁ + mu • lieE₃) x :=
  lieNorden_cov_lieE lam mu x 2 1

/-- Component `∇_{e₃} e₄ = 0`. -/
theorem lieNorden_cov_e3_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₄) x (mulInvariantVectorField lieE₃ x) =
      0 :=
  lieNorden_cov_lieE_zero lam mu x 2 3 rfl

/-- Component `∇_{e₄} e₁ = -μ e₂ - λ e₄`. -/
theorem lieNorden_cov_e4_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₁) x (mulInvariantVectorField lieE₄ x) =
      mulInvariantVectorField (-mu • lieE₂ - lam • lieE₄) x :=
  lieNorden_cov_lieE lam mu x 3 0

/-- Component `∇_{e₄} e₂ = μ (e₁ + e₄)`. -/
theorem lieNorden_cov_e4_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₂) x (mulInvariantVectorField lieE₄ x) =
      mulInvariantVectorField (mu • (lieE₁ + lieE₄)) x :=
  lieNorden_cov_lieE lam mu x 3 1

/-- Component `∇_{e₄} e₃ = 0`. -/
theorem lieNorden_cov_e4_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).cov (mulInvariantVectorField lieE₃) x (mulInvariantVectorField lieE₄ x) =
      0 :=
  lieNorden_cov_lieE_zero lam mu x 3 2 rfl

end LeviCivitaLieGroup

/-! ### 5. Tensor `F`, Lee Forms `θ, θ*`, Lee Vector `Ω`, `𝒲₁⁰`, and Eq. `(5.9)` -/

section ConformalKahlerLieGroup

/-- Left-invariant formula for `tensorF` on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem lieNorden_tensorF_mulInvariant (lam mu : ℝ)
    (a b c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).tensorF x (mulInvariantVectorField a x) (mulInvariantVectorField b x)
        (mulInvariantVectorField c x) =
      lieMetric0CLM (lieNablaAlg lam mu a (lieJ0 b) - lieJ0 (lieNablaAlg lam mu a b)) c :=
  leftInvariantAlmostComplexNorden_tensorF_mulInvariant lieJ0 lieMetric0CLM
    (lieMetric0_isNordenMetric lam mu) (lieNablaAlg lam mu)
    (lieNorden_cov_mulInvariantVectorField lam mu) a b c x

private theorem lieNorden_tensorF_eq_w1_aux (lam mu : ℝ)
    (a b c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    4 * lieMetric0CLM (lieNablaAlg lam mu a (lieJ0 b) - lieJ0 (lieNablaAlg lam mu a b)) c =
      lieMetric0CLM a b *
          (4 * (mu * (glToProd lam mu c).1.re + lam * (glToProd lam mu c).1.im)) +
        lieMetric0CLM a (lieJ0 b) *
          (4 * (mu * (glToProd lam mu (lieJ0 c)).1.re + lam * (glToProd lam mu (lieJ0 c)).1.im)) +
        lieMetric0CLM a c *
          (4 * (mu * (glToProd lam mu b).1.re + lam * (glToProd lam mu b).1.im)) +
        lieMetric0CLM a (lieJ0 c) *
          (4 * (mu * (glToProd lam mu (lieJ0 b)).1.re +
            lam * (glToProd lam mu (lieJ0 b)).1.im)) := by
  simp only [map_sub, sub_apply, lieMetric0CLM_eq lam mu, glToProd_lieJ0_toLinearMap,
    glToProd_lieNablaAlg, Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Essential components `(5.6)` of `F` on `(Semidirect4 lam mu, lieNorden lam mu)`. -/
theorem lieNorden_F_components (lam mu : ℝ) (x : Semidirect4 lam mu) :
    let X : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x := fun i ↦ mulInvariantVectorField (lieE i) x
    let F := (lieNorden lam mu).tensorF x
    (F (X 0) (X 0) (X 0) = 2 * mu ∧ F (X 3) (X 1) (X 1) = 2 * mu) ∧
      (F (X 1) (X 1) (X 1) = 2 * lam ∧ F (X 2) (X 0) (X 0) = -(2 * lam)) ∧
      (F (X 0) (X 0) (X 1) = lam ∧ F (X 1) (X 0) (X 3) = -lam ∧
        F (X 2) (X 0) (X 3) = lam ∧ F (X 3) (X 0) (X 1) = -lam) ∧
      (F (X 1) (X 0) (X 1) = mu ∧ F (X 0) (X 0) (X 3) = -mu ∧
        F (X 2) (X 0) (X 1) = mu ∧ F (X 3) (X 0) (X 3) = -mu) := by
  simp only [lieNorden_tensorF_mulInvariant, lieE_zero, lieE_one, lieE_two, lieE_three,
    map_sub, sub_apply, lieMetric0CLM_eq lam mu, glToProd_lieJ0_toLinearMap,
    glToProd_lieNablaAlg, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄,
    Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

/-- Closed-form formula for the Lee `1`-form `θ` on left-invariant vector fields:
`θ(X_a) = 4 (μ Re(a.1) + λ Im(a.1))`. -/
theorem lieNorden_leeFormTheta_mulInvariant (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormTheta x (mulInvariantVectorField a x) =
      4 * (mu * a.1.re + lam * a.1.im) := by
  rw [lieNorden_def, leftInvariantAlmostComplexNorden_leeFormTheta lieJ0 lieMetric0CLM
    (lieMetric0_isNordenMetric lam mu) (lieNablaAlg lam mu)
    (lieNorden_cov_mulInvariantVectorField lam mu) a x]
  have hbasis (i : Fin 4) : lieBasis (lam := lam) (mu := mu) i =
      mulInvariantVectorField (lieE i) (1 : Semidirect4 lam mu) := by
    simp [mulInvariantVectorField_one]
  have hb : ∀ i j : Fin 4,
      (lieNorden lam mu).metric 1 (lieBasis (lam := lam) (mu := mu) i)
        (lieBasis (lam := lam) (mu := mu) j) = if i = j then lieEps i else 0 := fun i j ↦ by
    rw [hbasis i, hbasis j, lieNorden_def, leftInvariantAlmostComplexNorden_metric_mulInvariant,
      lieMetric0CLM_lieE]
  rw [← lieNorden_def, (lieNorden lam mu).leeFormTheta_eq_sum_pseudoOrthonormal 1
    (lieBasis (lam := lam) (mu := mu)) lieEps lieEps_sq hb a, Fin.sum_univ_four]
  have hF (i : Fin 4) :
      (lieNorden lam mu).tensorF 1 (lieBasis (lam := lam) (mu := mu) i)
          (lieBasis (lam := lam) (mu := mu) i) a =
        lieMetric0CLM (lieNablaAlg lam mu (lieE i) (lieJ0 (lieE i)) -
          lieJ0 (lieNablaAlg lam mu (lieE i) (lieE i))) a := by
    have ha : a = mulInvariantVectorField a (1 : Semidirect4 lam mu) := by
      simp [mulInvariantVectorField_one]
    conv_lhs => rw [hbasis i, ha]
    exact lieNorden_tensorF_mulInvariant lam mu (lieE i) (lieE i) a 1
  have hε : lieEps 0 = 1 ∧ lieEps 1 = 1 ∧ lieEps 2 = -1 ∧ lieEps 3 = -1 := by
    norm_num [lieEps]
  rw [hF 0, hF 1, hF 2, hF 3, hε.1, hε.2.1, hε.2.2.1, hε.2.2.2]
  simp only [lieE_zero, lieE_one, lieE_two, lieE_three, map_sub, sub_apply,
    lieMetric0CLM_eq lam mu, glToProd_lieJ0_toLinearMap, glToProd_lieNablaAlg, glToProd_lieE₁,
    glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄, Complex.real_smul, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  change _ = 4 * (mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im)
  ring

private theorem lieNorden_leeFormTheta_mulInvariant_gl (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormTheta x (mulInvariantVectorField a x) =
      4 * (mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im) :=
  lieNorden_leeFormTheta_mulInvariant lam mu a x

/-- Closed-form formula for the associated Lee `1`-form `θ*` on left-invariant vector fields:
`θ*(X_a) = 4 (λ Re(a.1) - μ Im(a.1))`. -/
theorem lieNorden_leeFormThetaStar_mulInvariant (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormThetaStar x (mulInvariantVectorField a x) =
      4 * (lam * a.1.re - mu * a.1.im) := by
  rw [AlmostComplexNordenStructure.leeFormThetaStar_apply, lieNorden_def,
    leftInvariantAlmostComplexNorden_J_mulInvariant, ← lieNorden_def,
    lieNorden_leeFormTheta_mulInvariant_gl, glToProd_lieJ0]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  change _ = 4 * (lam * (glToProd lam mu a).1.re - mu * (glToProd lam mu a).1.im)
  ring

private theorem lieNorden_leeFormThetaStar_mulInvariant_gl (lam mu : ℝ)
    (a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormThetaStar x (mulInvariantVectorField a x) =
      4 * (lam * (glToProd lam mu a).1.re - mu * (glToProd lam mu a).1.im) :=
  lieNorden_leeFormThetaStar_mulInvariant lam mu a x

/-- Basis components `(5.7)` of `θ` and `θ*`. -/
theorem lieNorden_theta_components (lam mu : ℝ) (x : Semidirect4 lam mu) :
    let X : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x := fun i ↦ mulInvariantVectorField (lieE i) x
    ((lieNorden lam mu).leeFormTheta x (X 0) = 4 * mu ∧
      (lieNorden lam mu).leeFormTheta x (X 1) = 4 * lam ∧
      (lieNorden lam mu).leeFormTheta x (X 2) = 4 * lam ∧
      (lieNorden lam mu).leeFormTheta x (X 3) = -(4 * mu)) ∧
    ((lieNorden lam mu).leeFormThetaStar x (X 0) = 4 * lam ∧
      (lieNorden lam mu).leeFormThetaStar x (X 1) = -(4 * mu) ∧
      (lieNorden lam mu).leeFormThetaStar x (X 2) = -(4 * mu) ∧
      (lieNorden lam mu).leeFormThetaStar x (X 3) = -(4 * lam)) := by
  simp only [lieE_zero, lieE_one, lieE_two, lieE_three,
    lieNorden_leeFormTheta_mulInvariant_gl, lieNorden_leeFormThetaStar_mulInvariant_gl,
    glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃, glToProd_lieE₄]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp

/-- Explicit formula `(5.8)` for the Lee vector field `Ω = 4μ(e₁ + e₄) + 4λ(e₂ - e₃)`. -/
theorem lieNorden_leeVector_eq (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeVector x =
      mulInvariantVectorField ((4 * mu) • (lieE₁ + lieE₄) + (4 * lam) • (lieE₂ - lieE₃)) x := by
  rw [← sub_eq_zero]
  refine ((lieNorden lam mu).metric.nondegenerate x).1 _ fun w ↦ ?_
  let c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x w
  have hw : mulInvariantVectorField c x = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  rw [← hw]
  change (lieNorden lam mu).metric x _ (mulInvariantVectorField c x) = 0
  rw [map_sub, sub_apply, sub_eq_zero, AlmostComplexNordenStructure.metric_leeVector_apply,
    lieNorden_leeFormTheta_mulInvariant_gl, lieNorden_def,
    leftInvariantAlmostComplexNorden_metric_mulInvariant, lieMetric0CLM_eq lam mu]
  simp only [map_add, map_sub, map_smul, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃,
    glToProd_lieE₄, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul]
  ring

/-- Explicit formula `(5.8)` for `J Ω = 4λ(e₁ + e₄) - 4μ(e₂ - e₃)`. -/
theorem lieNorden_J_leeVector_eq (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).J x ((lieNorden lam mu).leeVector x) =
      mulInvariantVectorField ((4 * lam) • (lieE₁ + lieE₄) - (4 * mu) • (lieE₂ - lieE₃)) x := by
  rw [lieNorden_leeVector_eq, lieNorden_def, leftInvariantAlmostComplexNorden_J_mulInvariant]
  congr 1
  apply (glToProd lam mu).injective
  rw [Prod.ext_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [glToProd_lieJ0, map_add, map_sub, map_smul, glToProd_lieE₁, glToProd_lieE₂,
    glToProd_lieE₃, glToProd_lieE₄, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

/-- Formula `(5.8)`: `θ(Ω) = 0`. -/
@[simp] theorem lieNorden_theta_leeVector (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormTheta x ((lieNorden lam mu).leeVector x) = 0 := by
  rw [lieNorden_leeVector_eq, lieNorden_leeFormTheta_mulInvariant_gl]
  simp [map_add, map_sub, map_smul, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃,
    glToProd_lieE₄]

/-- Formula `(5.8)`: `θ(J Ω) = 0`. -/
theorem lieNorden_theta_J_leeVector (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).leeFormTheta x ((lieNorden lam mu).J x ((lieNorden lam mu).leeVector x)) =
      0 := by
  rw [lieNorden_J_leeVector_eq, lieNorden_leeFormTheta_mulInvariant_gl]
  simp [map_add, map_sub, map_smul, glToProd_lieE₁, glToProd_lieE₂, glToProd_lieE₃,
    glToProd_lieE₄]

/-- The Lie group model `(Semidirect4 lam mu, lieNorden lam mu)` belongs to the class `𝒲₁`. -/
theorem lieNorden_isW1 (lam mu : ℝ) : (lieNorden lam mu).IsW1 := by
  rw [AlmostComplexNordenStructure.isW1_iff]
  intro x u v w
  let a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x u
  let b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x v
  let c : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x w
  have ha : mulInvariantVectorField a x = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hb : mulInvariantVectorField b x = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  have hc : mulInvariantVectorField c x = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  rw [← ha, ← hb, ← hc, lieNorden_halfDim, lieNorden_tensorF_mulInvariant]
  simp only [lieNorden_def, leftInvariantAlmostComplexNorden_J_mulInvariant,
    leftInvariantAlmostComplexNorden_metric_mulInvariant]
  simp only [← lieNorden_def, lieNorden_leeFormTheta_mulInvariant_gl]
  rw [show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num]
  exact lieNorden_tensorF_eq_w1_aux lam mu a b c

/-- The Lee `1`-form `θ` of `(Semidirect4 lam mu, lieNorden lam mu)` is parallel: `∇θ = 0`. -/
theorem lieNorden_covDerivTheta_eq_zero (lam mu : ℝ) (x : Semidirect4 lam mu) :
    (lieNorden lam mu).covDerivTheta x = 0 := by
  ext u v
  let a : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x u
  let b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (x⁻¹ * ·) x v
  have ha : mulInvariantVectorField a x = u := TauCeti.mulInvariantVectorField_mfderiv_inv_mul u
  have hb : mulInvariantVectorField b x = v := TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
  rw [zero_apply, zero_apply, ← ha, ← hb]
  rw [AlmostComplexNordenStructure.covDerivTheta_apply (lieNorden lam mu)
    ((contMDiff_mulInvariantVectorField_infty b).mdifferentiableAt (by simp))
    (mulInvariantVectorField a x)]
  have hconst : (fun y : Semidirect4 lam mu ↦
      (lieNorden lam mu).leeFormTheta y (mulInvariantVectorField b y)) =
      fun _ ↦ 4 * (mu * (glToProd lam mu b).1.re + lam * (glToProd lam mu b).1.im) :=
    funext fun y ↦ lieNorden_leeFormTheta_mulInvariant_gl lam mu b y
  rw [hconst, mvfderiv_const, zero_apply, zero_sub,
    lieNorden_cov_mulInvariantVectorField, lieNorden_leeFormTheta_mulInvariant_gl,
    glToProd_lieNablaAlg]
  simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Proposition 5.1: `(Semidirect4 lam mu, lieNorden lam mu)` is a conformal Kähler manifold with
Norden metric (class `𝒲₁⁰`). -/
theorem lieNorden_isConformalKahlerNorden (lam mu : ℝ) :
    (lieNorden lam mu).IsConformalKahlerNorden := by
  rw [AlmostComplexNordenStructure.isConformalKahlerNorden_iff_covDeriv]
  exact ⟨lieNorden_isW1 lam mu,
    fun x u v ↦ by simp [lieNorden_covDerivTheta_eq_zero],
    fun x u v ↦ by simp [lieNorden_covDerivTheta_eq_zero]⟩

/-- Algebraic connection map `(a, b) ↦ (μ Re(a.1) + λ Im(a.1)) (i b)` for `∇⁰`. -/
def lieCanon0Alg (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu) :=
  ((mu * a.1.re + lam * a.1.im) • (Complex.I * b.1),
    (mu * a.1.re + lam * a.1.im) • (Complex.I * b.2))

theorem lieCanon0Alg_apply (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    lieCanon0Alg lam mu a b =
      ((mu * a.1.re + lam * a.1.im) • (Complex.I * b.1),
        (mu * a.1.re + lam * a.1.im) • (Complex.I * b.2)) := by rfl

private theorem glToProd_lieCanon0Alg (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) :
    glToProd lam mu (lieCanon0Alg lam mu a b) =
      ((mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im) •
          (Complex.I * (glToProd lam mu b).1),
        (mu * (glToProd lam mu a).1.re + lam * (glToProd lam mu a).1.im) •
          (Complex.I * (glToProd lam mu b).2)) := rfl

/-- Left-invariant formula for the canonical connection `∇⁰` on `(Semidirect4 lam mu, lieNorden)`.
-/
theorem lieNorden_canonConnection0_mulInvariantVectorField (lam mu : ℝ)
    (a b : GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField b) x
        (mulInvariantVectorField a x) =
      mulInvariantVectorField (lieCanon0Alg lam mu a b) x := by
  rw [canonConnection0_apply, lieNorden_halfDim, lieNorden_cov_mulInvariantVectorField,
    lieNorden_def, leftInvariantAlmostComplexNorden_J_mulInvariant,
    leftInvariantAlmostComplexNorden_metric_mulInvariant, ← lieNorden_def,
    lieNorden_leeFormTheta_mulInvariant_gl, lieNorden_J_leeVector_eq]
  simp only [← mulInvariantVectorField_smul_apply, ← mulInvariantVectorField_sub_apply,
    ← mulInvariantVectorField_add_apply]
  congr 1
  apply (glToProd lam mu).injective
  rw [Prod.ext_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [glToProd_lieCanon0Alg, map_add, map_sub, map_smul, glToProd_lieNablaAlg,
    glToProd_lieJ0_toLinearMap, lieMetric0CLM_eq lam mu, glToProd_lieE₁, glToProd_lieE₂,
    glToProd_lieE₃, glToProd_lieE₄, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

private def canon0BasisExpected (lam mu : ℝ) :
    Fin 4 → Fin 4 → GroupLieAlgebra 𝓘(ℝ, ℂ × ℂ) (Semidirect4 lam mu)
  | 0, 0 => mu • lieE₂
  | 3, 0 => -(mu • lieE₂)
  | 1, 0 => lam • lieE₂
  | 2, 0 => lam • lieE₂
  | 0, 1 => -(mu • lieE₁)
  | 3, 1 => mu • lieE₁
  | 1, 1 => -(lam • lieE₁)
  | 2, 1 => -(lam • lieE₁)
  | 0, 2 => mu • lieE₄
  | 3, 2 => -(mu • lieE₄)
  | 1, 2 => lam • lieE₄
  | 2, 2 => lam • lieE₄
  | 0, 3 => -(mu • lieE₃)
  | 3, 3 => mu • lieE₃
  | 1, 3 => -(lam • lieE₃)
  | 2, 3 => -(lam • lieE₃)

private theorem lieNorden_canon0_lieE (lam mu : ℝ) (x : Semidirect4 lam mu) (i j : Fin 4) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField (lieE j)) x
        (mulInvariantVectorField (lieE i) x) =
      mulInvariantVectorField (canon0BasisExpected lam mu i j) x := by
  rw [lieNorden_canonConnection0_mulInvariantVectorField]
  congr 1
  apply (glToProd lam mu).injective
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [canon0BasisExpected, lieE_zero, lieE_one, lieE_two, lieE_three, Prod.ext_iff,
      Complex.ext_iff, glToProd_lieCanon0Alg, map_neg, map_smul, glToProd_lieE₁, glToProd_lieE₂,
      glToProd_lieE₃, glToProd_lieE₄, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.real_smul] <;>
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    ring

/-- Component `(5.9)`: `∇⁰_{e₁} e₁ = μ e₂`. -/
theorem lieNorden_canon0_e1_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₁) x
        (mulInvariantVectorField lieE₁ x) = mulInvariantVectorField (mu • lieE₂) x :=
  lieNorden_canon0_lieE lam mu x 0 0

/-- Component `(5.9)`: `∇⁰_{e₄} e₁ = -μ e₂`. -/
theorem lieNorden_canon0_e4_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₁) x
        (mulInvariantVectorField lieE₄ x) = mulInvariantVectorField (-(mu • lieE₂)) x :=
  lieNorden_canon0_lieE lam mu x 3 0

/-- Component `(5.9)`: `∇⁰_{e₂} e₁ = λ e₂`. -/
theorem lieNorden_canon0_e2_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₁) x
        (mulInvariantVectorField lieE₂ x) = mulInvariantVectorField (lam • lieE₂) x :=
  lieNorden_canon0_lieE lam mu x 1 0

/-- Component `(5.9)`: `∇⁰_{e₃} e₁ = λ e₂`. -/
theorem lieNorden_canon0_e3_e1 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₁) x
        (mulInvariantVectorField lieE₃ x) = mulInvariantVectorField (lam • lieE₂) x :=
  lieNorden_canon0_lieE lam mu x 2 0

/-- Component `(5.9)`: `∇⁰_{e₁} e₂ = -μ e₁`. -/
theorem lieNorden_canon0_e1_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₂) x
        (mulInvariantVectorField lieE₁ x) = mulInvariantVectorField (-(mu • lieE₁)) x :=
  lieNorden_canon0_lieE lam mu x 0 1

/-- Component `(5.9)`: `∇⁰_{e₄} e₂ = μ e₁`. -/
theorem lieNorden_canon0_e4_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₂) x
        (mulInvariantVectorField lieE₄ x) = mulInvariantVectorField (mu • lieE₁) x :=
  lieNorden_canon0_lieE lam mu x 3 1

/-- Component `(5.9)`: `∇⁰_{e₂} e₂ = -λ e₁`. -/
theorem lieNorden_canon0_e2_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₂) x
        (mulInvariantVectorField lieE₂ x) = mulInvariantVectorField (-(lam • lieE₁)) x :=
  lieNorden_canon0_lieE lam mu x 1 1

/-- Component `(5.9)`: `∇⁰_{e₃} e₂ = -λ e₁`. -/
theorem lieNorden_canon0_e3_e2 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₂) x
        (mulInvariantVectorField lieE₃ x) = mulInvariantVectorField (-(lam • lieE₁)) x :=
  lieNorden_canon0_lieE lam mu x 2 1

/-- Component `(5.9)`: `∇⁰_{e₁} e₃ = μ e₄`. -/
theorem lieNorden_canon0_e1_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₃) x
        (mulInvariantVectorField lieE₁ x) = mulInvariantVectorField (mu • lieE₄) x :=
  lieNorden_canon0_lieE lam mu x 0 2

/-- Component `(5.9)`: `∇⁰_{e₄} e₃ = -μ e₄`. -/
theorem lieNorden_canon0_e4_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₃) x
        (mulInvariantVectorField lieE₄ x) = mulInvariantVectorField (-(mu • lieE₄)) x :=
  lieNorden_canon0_lieE lam mu x 3 2

/-- Component `(5.9)`: `∇⁰_{e₂} e₃ = λ e₄`. -/
theorem lieNorden_canon0_e2_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₃) x
        (mulInvariantVectorField lieE₂ x) = mulInvariantVectorField (lam • lieE₄) x :=
  lieNorden_canon0_lieE lam mu x 1 2

/-- Component `(5.9)`: `∇⁰_{e₃} e₃ = λ e₄`. -/
theorem lieNorden_canon0_e3_e3 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₃) x
        (mulInvariantVectorField lieE₃ x) = mulInvariantVectorField (lam • lieE₄) x :=
  lieNorden_canon0_lieE lam mu x 2 2

/-- Component `(5.9)`: `∇⁰_{e₁} e₄ = -μ e₃`. -/
theorem lieNorden_canon0_e1_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₄) x
        (mulInvariantVectorField lieE₁ x) = mulInvariantVectorField (-(mu • lieE₃)) x :=
  lieNorden_canon0_lieE lam mu x 0 3

/-- Component `(5.9)` (repaired from `-λ e₃`): `∇⁰_{e₄} e₄ = μ e₃`. -/
theorem lieNorden_canon0_e4_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₄) x
        (mulInvariantVectorField lieE₄ x) = mulInvariantVectorField (mu • lieE₃) x :=
  lieNorden_canon0_lieE lam mu x 3 3

/-- Component `(5.9)`: `∇⁰_{e₂} e₄ = -λ e₃`. -/
theorem lieNorden_canon0_e2_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₄) x
        (mulInvariantVectorField lieE₂ x) = mulInvariantVectorField (-(lam • lieE₃)) x :=
  lieNorden_canon0_lieE lam mu x 1 3

/-- Component `(5.9)` (repaired missing index `e₃`): `∇⁰_{e₃} e₄ = -λ e₃`. -/
theorem lieNorden_canon0_e3_e4 (lam mu : ℝ) (x : Semidirect4 lam mu) :
    canonConnection0 (lieNorden lam mu) (mulInvariantVectorField lieE₄) x
        (mulInvariantVectorField lieE₃ x) = mulInvariantVectorField (-(lam • lieE₃)) x :=
  lieNorden_canon0_lieE lam mu x 2 3

end ConformalKahlerLieGroup

end Papers.arxiv_1104_5337
