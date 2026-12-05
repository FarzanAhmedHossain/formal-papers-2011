module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.SolvableSemidirect
public import Papers.arxiv_1104_5349.LeftInvariantW2
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Solvable

/-!
# Solvable 4-Dimensional Lie Group Model for `arXiv:1104.5349v1`

Explicit two-parameter family of connected, simply connected, real-analytic 4-dimensional
solvable Lie groups `TeofilovaGroup lam mu` (`lam, mu : ℝ`) realizing the Lie algebra of Marta
Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden metric*
(`arXiv:1104.5349v1`, `https://arxiv.org/abs/1104.5349`), via
`TauCeti.SemidirectProdR (solvableGenCLM lam mu)` over `EuclideanSpace ℝ (Fin 3)` with basis
`teofilovaBasis lam mu` (`Module.Basis.ofEquivFun`) and left-invariant `𝒲₂` Norden structure
`teofilovaNordenStructure lam mu`.

## Main declarations

* `solvableDiagCLM`, `solvableGenCLM`: generators on `EuclideanSpace ℝ (Fin 3)`.
* `TeofilovaModel`, `TeofilovaGroup`, `instLieGroupInfty`, `teofilovaGroup_connectedSpace`,
  `teofilovaGroup_simplyConnectedSpace`: model space and smooth connected Lie group.
* `teofilovaCoordEquiv`, `teofilovaBasis`, `teofilovaBasis_of_eq_zero`,
  `teofilovaBasis_of_ne_zero`: coordinate equivalence and explicit basis `(X₀, X₁, X₂, X₃)`.
* `teofilovaBasis_lie_01`–`23`, `mlieBracket_mulInvariantVectorField_01`–`23`: Lie algebra and
  left-invariant vector-field bracket identities.
* `derivedSeries_teofilovaGroup_two`, `instIsSolvableGroupLieAlgebra`,
  `isLieAbelian_teofilovaLieAlgebra_iff`, `derivedSeries_teofilovaGroup_one_eq_bot_iff`:
  two-step solvability and abelianness characterization.
* `teofilovaStructConstVal`, `structConst_teofilovaBasis`,
  `isSpecialComplexStructConst_teofilovaBasis`, `teofilovaFrame`, `teofilovaNordenStructure`,
  `isW2_teofilovaNordenStructure`, `teofilovaNordenStructure_halfDim`: structure-constant table
  and verification that `(TeofilovaGroup lam mu, J, g)` belongs to class `𝒲₂`.

## Source correspondence

* `main.tex` (`arXiv:1104.5349v1`, Section 3, lines 335–353,
  `(3.7)`): `TeofilovaGroup`, `teofilovaBasis`, `teofilovaBasis_lie_01`–`23`,
  `derivedSeries_teofilovaGroup_two`, `instIsSolvableGroupLieAlgebra`,
  `teofilovaNordenStructure`, `isW2_teofilovaNordenStructure`.
-/

public section

open Bundle Manifold
open ContinuousLinearMap (smulRight)
open EuclideanSpace (proj basisFun)
open TauCeti.SemidirectProdR (ofProd horizLie reebLie ofProd_symm_bracket)
open VectorField (mlieBracket)
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1104_5349

/-! ### 1. Continuous linear generator and Lie group carrier -/

/-- Diagonal continuous linear operator `(u₀, u₁, u₂) ↦ (-u₀, -u₁, u₂)` on
`EuclideanSpace ℝ (Fin 3)`. -/
def solvableDiagCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -(smulRight (proj (0 : Fin 3)) (basisFun (Fin 3) ℝ 0)) -
    smulRight (proj (1 : Fin 3)) (basisFun (Fin 3) ℝ 1) +
    smulRight (proj (2 : Fin 3)) (basisFun (Fin 3) ℝ 2)

/-- Definitional unfolding of `solvableDiagCLM`. -/
theorem solvableDiagCLM_def : solvableDiagCLM =
    -(smulRight (proj (0 : Fin 3)) (basisFun (Fin 3) ℝ 0)) -
      smulRight (proj (1 : Fin 3)) (basisFun (Fin 3) ℝ 1) +
      smulRight (proj (2 : Fin 3)) (basisFun (Fin 3) ℝ 2) := by rfl

@[simp, grind =]
theorem solvableDiagCLM_apply (u : EuclideanSpace ℝ (Fin 3)) : solvableDiagCLM u =
    -(u 0 • basisFun (Fin 3) ℝ 0) - u 1 • basisFun (Fin 3) ℝ 1 +
      u 2 • basisFun (Fin 3) ℝ 2 := by rfl

theorem solvableDiagCLM_apply_coord (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    solvableDiagCLM u i = match i with | 0 => -u 0 | 1 => -u 1 | 2 => u 2 := by
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]

/-- Infinitesimal generator on `EuclideanSpace ℝ (Fin 3)` for the 4-dimensional solvable Lie
group: `0` at `(0, 0)` and `solvableDiagCLM` elsewhere. -/
def solvableGenCLM (lam mu : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  by classical exact if lam = 0 ∧ mu = 0 then 0 else solvableDiagCLM

/-- Definitional unfolding of `solvableGenCLM`. -/
theorem solvableGenCLM_def (lam mu : ℝ) :
    solvableGenCLM lam mu =
      (by classical exact if lam = 0 ∧ mu = 0 then 0 else solvableDiagCLM) := by rfl

@[simp, grind =]
theorem solvableGenCLM_zero : solvableGenCLM 0 0 = 0 := by classical simp [solvableGenCLM_def]

theorem solvableGenCLM_of_eq_zero {lam mu : ℝ} (h : lam = 0 ∧ mu = 0) :
    solvableGenCLM lam mu = 0 := by classical simp [solvableGenCLM_def, h]

theorem solvableGenCLM_apply_of_eq_zero {lam mu : ℝ} (h : lam = 0 ∧ mu = 0)
    (u : EuclideanSpace ℝ (Fin 3)) : solvableGenCLM lam mu u = 0 := by
  rw [solvableGenCLM_of_eq_zero h]; rfl

theorem solvableGenCLM_of_ne_zero {lam mu : ℝ} (h : ¬(lam = 0 ∧ mu = 0)) :
    solvableGenCLM lam mu = solvableDiagCLM := by classical simp [solvableGenCLM_def, h]

theorem solvableGenCLM_apply_of_ne_zero {lam mu : ℝ} (h : ¬(lam = 0 ∧ mu = 0))
    (u : EuclideanSpace ℝ (Fin 3)) : solvableGenCLM lam mu u = solvableDiagCLM u := by
  rw [solvableGenCLM_of_ne_zero h]

/-- Model normed space `EuclideanSpace ℝ (Fin 3) × ℝ` of the 4-dimensional solvable Lie group. -/
abbrev TeofilovaModel : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- Connected, simply connected, real-analytic 4-dimensional solvable Lie group realized as the
semidirect product `EuclideanSpace ℝ (Fin 3) ⋊ ℝ` with generator `solvableGenCLM lam mu`. -/
abbrev TeofilovaGroup (lam mu : ℝ) : Type := TauCeti.SemidirectProdR (solvableGenCLM lam mu)

/-- Smooth (`C^∞`) Lie group structure on `TeofilovaGroup lam mu`, obtained by weakening the
real-analytic (`C^ω`) Lie group structure on `TauCeti.SemidirectProdR`. -/
instance instLieGroupInfty (lam mu : ℝ) :
    LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ (TeofilovaGroup lam mu) :=
  LieGroup.of_le (n := ω) (by simp)

/-- `TeofilovaGroup lam mu` is connected for all real parameters `lam` and `mu`. -/
theorem teofilovaGroup_connectedSpace (lam mu : ℝ) :
    ConnectedSpace (TeofilovaGroup lam mu) := inferInstance

/-- `TeofilovaGroup lam mu` is simply connected for all real parameters `lam` and `mu`. -/
theorem teofilovaGroup_simplyConnectedSpace (lam mu : ℝ) :
    SimplyConnectedSpace (TeofilovaGroup lam mu) := inferInstance

/-! ### 2. Explicit 4-dimensional Lie algebra basis -/

private theorem sum_sq_ne_zero_of_not_and_zero {lam mu : ℝ} (h : ¬(lam = 0 ∧ mu = 0)) :
    lam ^ 2 + mu ^ 2 ≠ 0 := fun hsq ↦
  h ⟨by nlinarith [sq_nonneg mu], by nlinarith [sq_nonneg lam]⟩

/-- Explicit linear equivalence identifying `GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
(TeofilovaGroup lam mu)` with `Fin 4 → ℝ` in the basis `(X₀, X₁, X₂, X₃)`. -/
def teofilovaCoordEquiv (lam mu : ℝ) :
    GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu) ≃ₗ[ℝ]
      (Fin 4 → ℝ) where
  toFun w := by
    classical
    let v := (ofProd (solvableGenCLM lam mu)).symm w
    let sT := if lam = 0 ∧ mu = 0 then v.1 2 else (mu * v.1 2 + lam * v.2) / (lam ^ 2 + mu ^ 2)
    let sS := if lam = 0 ∧ mu = 0 then v.2 else (lam * v.1 2 - mu * v.2) / (lam ^ 2 + mu ^ 2)
    exact fun i : Fin 4 ↦ match i with
      | 0 => (sT + v.1 0) / 2 | 1 => (sT - v.1 0) / 2
      | 2 => (sS + v.1 1) / 2 | 3 => (sS - v.1 1) / 2
  invFun c := by
    classical
    let sT := c 0 + c 1; let sS := c 2 + c 3
    let u2 := if lam = 0 ∧ mu = 0 then sT else mu * sT + lam * sS
    let t := if lam = 0 ∧ mu = 0 then sS else lam * sT - mu * sS
    exact ofProd (solvableGenCLM lam mu) ((c 0 - c 1) • basisFun (Fin 3) ℝ 0 +
      (c 2 - c 3) • basisFun (Fin 3) ℝ 1 + u2 • basisFun (Fin 3) ℝ 2, t)
  left_inv w := by
    classical apply (ofProd (solvableGenCLM lam mu)).symm.injective
    simp only [ContinuousLinearEquiv.symm_apply_apply]; ext1
    · ext i; by_cases h0 : lam = 0 ∧ mu = 0
      · fin_cases i <;> simp [h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single] <;> ring
      · have := sum_sq_ne_zero_of_not_and_zero h0
        fin_cases i <;> simp [h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single] <;>
          · field_simp; ring
    · by_cases h0 : lam = 0 ∧ mu = 0
      · simp [h0]; ring
      · have := sum_sq_ne_zero_of_not_and_zero h0; simp [h0]; field_simp; ring
  right_inv c := by
    classical ext i; by_cases h0 : lam = 0 ∧ mu = 0
    · fin_cases i <;> simp [h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · have := sum_sq_ne_zero_of_not_and_zero h0
      fin_cases i <;> simp [h0, EuclideanSpace.basisFun_apply, EuclideanSpace.single] <;>
        · field_simp; ring
  map_add' _ _ := by
    classical ext i; by_cases h0 : lam = 0 ∧ mu = 0 <;> fin_cases i <;> simp [h0] <;> ring
  map_smul' _ _ := by
    classical ext i; by_cases h0 : lam = 0 ∧ mu = 0 <;> fin_cases i <;> simp [h0] <;> ring

@[simp, grind =]
theorem teofilovaCoordEquiv_apply (lam mu : ℝ)
    (w : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu))
    (i : Fin 4) :
    teofilovaCoordEquiv lam mu w i =
      let v := (ofProd (solvableGenCLM lam mu)).symm w
      let sT : ℝ := by classical exact
        if lam = 0 ∧ mu = 0 then v.1 2 else (mu * v.1 2 + lam * v.2) / (lam ^ 2 + mu ^ 2)
      let sS : ℝ := by classical exact
        if lam = 0 ∧ mu = 0 then v.2 else (lam * v.1 2 - mu * v.2) / (lam ^ 2 + mu ^ 2)
      match i with | 0 => (sT + v.1 0) / 2 | 1 => (sT - v.1 0) / 2
                   | 2 => (sS + v.1 1) / 2 | 3 => (sS - v.1 1) / 2 := by classical rfl

@[simp, grind =]
theorem teofilovaCoordEquiv_symm_apply (lam mu : ℝ) (c : Fin 4 → ℝ) :
    (teofilovaCoordEquiv lam mu).symm c =
      let sT := c 0 + c 1; let sS := c 2 + c 3
      let u2 : ℝ := by classical exact if lam = 0 ∧ mu = 0 then sT else mu * sT + lam * sS
      let t : ℝ := by classical exact if lam = 0 ∧ mu = 0 then sS else lam * sT - mu * sS
      ofProd (solvableGenCLM lam mu) ((c 0 - c 1) • basisFun (Fin 3) ℝ 0 +
        (c 2 - c 3) • basisFun (Fin 3) ℝ 1 + u2 • basisFun (Fin 3) ℝ 2, t) := by classical rfl

/-- Explicit four-element basis `(X₀, X₁, X₂, X₃)` of the Lie algebra of
`TeofilovaGroup lam mu`. -/
def teofilovaBasis (lam mu : ℝ) :
    Module.Basis (Fin 4) ℝ
      (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) :=
  Module.Basis.ofEquivFun (teofilovaCoordEquiv lam mu)

/-- Definitional unfolding of `teofilovaBasis`. -/
theorem teofilovaBasis_def (lam mu : ℝ) :
    teofilovaBasis lam mu = Module.Basis.ofEquivFun (teofilovaCoordEquiv lam mu) := by rfl

@[simp, grind =]
theorem teofilovaBasis_repr_apply (lam mu : ℝ)
    (w : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu))
    (i : Fin 4) : (teofilovaBasis lam mu).repr w i = teofilovaCoordEquiv lam mu w i := by rfl

@[simp]
theorem teofilovaBasis_equivFun (lam mu : ℝ) :
    (teofilovaBasis lam mu).equivFun = teofilovaCoordEquiv lam mu :=
  Module.Basis.equivFun_ofEquivFun _

theorem teofilovaBasis_apply (lam mu : ℝ) (i : Fin 4) :
    teofilovaBasis lam mu i = (teofilovaCoordEquiv lam mu).symm (Pi.single i 1) := by
  rw [teofilovaBasis_def, Module.Basis.coe_ofEquivFun]

theorem ofProd_symm_teofilovaBasis {lam mu : ℝ} (h : ¬(lam = 0 ∧ mu = 0)) (i : Fin 4) :
    (ofProd (solvableGenCLM lam mu)).symm (teofilovaBasis lam mu i) =
      match i with
      | 0 => (basisFun (Fin 3) ℝ 0 + mu • basisFun (Fin 3) ℝ 2, lam)
      | 1 => (-(basisFun (Fin 3) ℝ 0) + mu • basisFun (Fin 3) ℝ 2, lam)
      | 2 => (basisFun (Fin 3) ℝ 1 + lam • basisFun (Fin 3) ℝ 2, -mu)
      | 3 => (-(basisFun (Fin 3) ℝ 1) + lam • basisFun (Fin 3) ℝ 2, -mu) := by
  classical fin_cases i <;> (rw [teofilovaBasis_apply, teofilovaCoordEquiv_symm_apply]; simp [h])

/-- Decomposition of `(X₀, X₁, X₂, X₃)` into horizontal and vertical generators at `(0, 0)`. -/
theorem teofilovaBasis_of_eq_zero {lam mu : ℝ} (h : lam = 0 ∧ mu = 0) (i : Fin 4) :
    teofilovaBasis lam mu i =
      let A := solvableGenCLM lam mu; let T := horizLie A (basisFun (Fin 3) ℝ 2)
      let S := reebLie A
      match i with
      | 0 => T + horizLie A (basisFun (Fin 3) ℝ 0) | 1 => T - horizLie A (basisFun (Fin 3) ℝ 0)
      | 2 => S + horizLie A (basisFun (Fin 3) ℝ 1)
      | 3 => S - horizLie A (basisFun (Fin 3) ℝ 1) := by
  classical apply (ofProd (solvableGenCLM lam mu)).symm.injective
  fin_cases i <;> rw [teofilovaBasis_apply, teofilovaCoordEquiv_symm_apply]
  all_goals simp [h, TauCeti.SemidirectProdR.horizLie_def, TauCeti.SemidirectProdR.reebLie_def]
  all_goals abel_nf

/-- Decomposition of `(X₀, X₁, X₂, X₃)` into horizontal and vertical generators away from
`(0, 0)`. -/
theorem teofilovaBasis_of_ne_zero {lam mu : ℝ} (h : ¬(lam = 0 ∧ mu = 0)) (i : Fin 4) :
    teofilovaBasis lam mu i =
      let A := solvableGenCLM lam mu
      let T := mu • horizLie A (basisFun (Fin 3) ℝ 2) + lam • reebLie A
      let S := lam • horizLie A (basisFun (Fin 3) ℝ 2) - mu • reebLie A
      match i with
      | 0 => T + horizLie A (basisFun (Fin 3) ℝ 0) | 1 => T - horizLie A (basisFun (Fin 3) ℝ 0)
      | 2 => S + horizLie A (basisFun (Fin 3) ℝ 1)
      | 3 => S - horizLie A (basisFun (Fin 3) ℝ 1) := by
  classical apply (ofProd (solvableGenCLM lam mu)).symm.injective
  fin_cases i <;> rw [teofilovaBasis_apply, teofilovaCoordEquiv_symm_apply]
  all_goals simp [h, TauCeti.SemidirectProdR.horizLie_def, TauCeti.SemidirectProdR.reebLie_def]
  all_goals abel_nf

/-! ### 3. Lie bracket structure equations and left-invariant vector-field identities -/

private lemma teofilova_lie_eq {lam mu : ℝ}
    (x y rhs : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu))
    (h0 : lam = 0 ∧ mu = 0 → rhs = 0)
    (hne : ¬(lam = 0 ∧ mu = 0) →
      (ofProd (solvableGenCLM lam mu)).symm ⁅x, y⁆ = (ofProd (solvableGenCLM lam mu)).symm rhs) :
    ⁅x, y⁆ = rhs := by
  by_cases h : lam = 0 ∧ mu = 0
  · rw [h0 h]; apply (ofProd (solvableGenCLM lam mu)).symm.injective
    rw [ofProd_symm_bracket, solvableGenCLM_apply_of_eq_zero h, solvableGenCLM_apply_of_eq_zero h]
    simp
  · exact (ofProd (solvableGenCLM lam mu)).symm.injective (hne h)

private lemma teofilova_lie_add_aux {lam mu : ℝ} (i j k l : Fin 4) (a b : ℝ)
    (h0 : lam = 0 ∧ mu = 0 → a = 0 ∧ b = 0)
    (hu : ¬(lam = 0 ∧ mu = 0) → ∀ m : Fin 3,
      let s := (ofProd (solvableGenCLM lam mu)).symm
      ((s (teofilovaBasis lam mu i)).2 • solvableDiagCLM (s (teofilovaBasis lam mu j)).1 -
        (s (teofilovaBasis lam mu j)).2 • solvableDiagCLM (s (teofilovaBasis lam mu i)).1) m =
        (a • (s (teofilovaBasis lam mu k)).1 + b • (s (teofilovaBasis lam mu l)).1) m)
    (ht : ¬(lam = 0 ∧ mu = 0) →
      0 = a * ((ofProd (solvableGenCLM lam mu)).symm (teofilovaBasis lam mu k)).2 +
        b * ((ofProd (solvableGenCLM lam mu)).symm (teofilovaBasis lam mu l)).2) :
    ⁅teofilovaBasis lam mu i, teofilovaBasis lam mu j⁆ =
      a • teofilovaBasis lam mu k + b • teofilovaBasis lam mu l := by
  refine teofilova_lie_eq _ _ _ (fun h ↦ by simp [h0 h]) (fun h ↦ ?_)
  rw [ofProd_symm_bracket, solvableGenCLM_apply_of_ne_zero h, solvableGenCLM_apply_of_ne_zero h,
    map_add, map_smul, map_smul]; exact Prod.ext (by ext m; exact hu h m) (ht h)

private lemma mulInvariantVectorField_sub {lam mu : ℝ}
    (v w : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) :
    mulInvariantVectorField (v - w) = mulInvariantVectorField v - mulInvariantVectorField w := by
  rw [sub_eq_add_neg, mulInvariantVectorField_add, ← neg_one_smul ℝ w, mulInvariantVectorField_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- The vector-field Lie bracket of two left-invariant vector fields on `TeofilovaGroup lam mu`
equals the left-invariant vector field of their Lie algebra bracket. -/
@[simp]
theorem mlieBracket_mulInvariantVectorField (lam mu : ℝ)
    (v w : GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      (mulInvariantVectorField v) (mulInvariantVectorField w) = mulInvariantVectorField ⁅v, w⁆ := by
  rw [GroupLieAlgebra.bracket_def, mulInvariantVector_mlieBracket]

private lemma mlieBracket_basis_add {lam mu : ℝ} {i j k l : Fin 4} {a b : ℝ}
    (h : ⁅teofilovaBasis lam mu i, teofilovaBasis lam mu j⁆ =
      a • teofilovaBasis lam mu k + b • teofilovaBasis lam mu l) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu i))
        (mulInvariantVectorField (teofilovaBasis lam mu j)) =
      a • mulInvariantVectorField (teofilovaBasis lam mu k) +
        b • mulInvariantVectorField (teofilovaBasis lam mu l) := by
  rw [mlieBracket_mulInvariantVectorField, h, mulInvariantVectorField_add,
    mulInvariantVectorField_smul, mulInvariantVectorField_smul]

/-- Lie bracket `[X₀, X₁] = λ X₀ - λ X₁` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_01 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 0, teofilovaBasis lam mu 1⁆ =
      lam • teofilovaBasis lam mu 0 - lam • teofilovaBasis lam mu 1 := by
  refine teofilova_lie_eq _ _ _ (by rintro ⟨rfl, rfl⟩; simp) (fun h ↦ ?_)
  rw [ofProd_symm_bracket, solvableGenCLM_apply_of_ne_zero h, solvableGenCLM_apply_of_ne_zero h,
    map_sub, map_smul, map_smul]
  simp only [ofProd_symm_teofilovaBasis h, solvableDiagCLM_apply, Prod.smul_mk, Prod.mk_sub_mk]
  exact Prod.ext
    (by ext k; fin_cases k <;> simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single])
    (by ring)

/-- Lie bracket `[X₁, X₂] = μ X₀ + λ X₃` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_12 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 1, teofilovaBasis lam mu 2⁆ =
      mu • teofilovaBasis lam mu 0 + lam • teofilovaBasis lam mu 3 :=
  teofilova_lie_add_aux 1 2 0 3 mu lam (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun h m ↦ by fin_cases m <;> simp [ofProd_symm_teofilovaBasis h,
      solvableDiagCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring)
    (fun h ↦ by simp [ofProd_symm_teofilovaBasis h]; ring)

/-- Lie bracket `[X₀, X₂] = μ X₁ + λ X₃` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_02 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 0, teofilovaBasis lam mu 2⁆ =
      mu • teofilovaBasis lam mu 1 + lam • teofilovaBasis lam mu 3 :=
  teofilova_lie_add_aux 0 2 1 3 mu lam (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun h m ↦ by fin_cases m <;> simp [ofProd_symm_teofilovaBasis h,
      solvableDiagCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring)
    (fun h ↦ by simp [ofProd_symm_teofilovaBasis h]; ring)

/-- Lie bracket `[X₁, X₃] = μ X₀ + λ X₂` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_13 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 1, teofilovaBasis lam mu 3⁆ =
      mu • teofilovaBasis lam mu 0 + lam • teofilovaBasis lam mu 2 :=
  teofilova_lie_add_aux 1 3 0 2 mu lam (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun h m ↦ by fin_cases m <;> simp [ofProd_symm_teofilovaBasis h,
      solvableDiagCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring)
    (fun h ↦ by simp [ofProd_symm_teofilovaBasis h]; ring)

/-- Lie bracket `[X₀, X₃] = μ X₁ + λ X₂` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_03 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 0, teofilovaBasis lam mu 3⁆ =
      mu • teofilovaBasis lam mu 1 + lam • teofilovaBasis lam mu 2 :=
  teofilova_lie_add_aux 0 3 1 2 mu lam (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
    (fun h m ↦ by fin_cases m <;> simp [ofProd_symm_teofilovaBasis h,
      solvableDiagCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring)
    (fun h ↦ by simp [ofProd_symm_teofilovaBasis h]; ring)

/-- Lie bracket `[X₂, X₃] = -μ X₂ + μ X₃` in the explicit basis of `TeofilovaGroup lam mu`. -/
theorem teofilovaBasis_lie_23 (lam mu : ℝ) :
    ⁅teofilovaBasis lam mu 2, teofilovaBasis lam mu 3⁆ =
      -mu • teofilovaBasis lam mu 2 + mu • teofilovaBasis lam mu 3 :=
  teofilova_lie_add_aux 2 3 2 3 (-mu) mu (fun ⟨_, h2⟩ ↦ ⟨by simp [h2], h2⟩)
    (fun h m ↦ by fin_cases m <;> simp [ofProd_symm_teofilovaBasis h,
      solvableDiagCLM_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; ring)
    (fun h ↦ by simp [ofProd_symm_teofilovaBasis h])

/-- Left-invariant vector field Lie bracket `[X₀, X₁] = λ X₀ - λ X₁` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_01 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 0))
        (mulInvariantVectorField (teofilovaBasis lam mu 1)) =
      lam • mulInvariantVectorField (teofilovaBasis lam mu 0) -
        lam • mulInvariantVectorField (teofilovaBasis lam mu 1) := by
  rw [mlieBracket_mulInvariantVectorField, teofilovaBasis_lie_01, mulInvariantVectorField_sub,
    mulInvariantVectorField_smul, mulInvariantVectorField_smul]

/-- Left-invariant vector field Lie bracket `[X₁, X₂] = μ X₀ + λ X₃` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_12 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 1))
        (mulInvariantVectorField (teofilovaBasis lam mu 2)) =
      mu • mulInvariantVectorField (teofilovaBasis lam mu 0) +
        lam • mulInvariantVectorField (teofilovaBasis lam mu 3) :=
  mlieBracket_basis_add (teofilovaBasis_lie_12 lam mu)

/-- Left-invariant vector field Lie bracket `[X₀, X₂] = μ X₁ + λ X₃` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_02 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 0))
        (mulInvariantVectorField (teofilovaBasis lam mu 2)) =
      mu • mulInvariantVectorField (teofilovaBasis lam mu 1) +
        lam • mulInvariantVectorField (teofilovaBasis lam mu 3) :=
  mlieBracket_basis_add (teofilovaBasis_lie_02 lam mu)

/-- Left-invariant vector field Lie bracket `[X₁, X₃] = μ X₀ + λ X₂` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_13 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 1))
        (mulInvariantVectorField (teofilovaBasis lam mu 3)) =
      mu • mulInvariantVectorField (teofilovaBasis lam mu 0) +
        lam • mulInvariantVectorField (teofilovaBasis lam mu 2) :=
  mlieBracket_basis_add (teofilovaBasis_lie_13 lam mu)

/-- Left-invariant vector field Lie bracket `[X₀, X₃] = μ X₁ + λ X₂` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_03 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 0))
        (mulInvariantVectorField (teofilovaBasis lam mu 3)) =
      mu • mulInvariantVectorField (teofilovaBasis lam mu 1) +
        lam • mulInvariantVectorField (teofilovaBasis lam mu 2) :=
  mlieBracket_basis_add (teofilovaBasis_lie_03 lam mu)

/-- Left-invariant vector field Lie bracket `[X₂, X₃] = -μ X₂ + μ X₃` on `TeofilovaGroup lam mu`. -/
theorem mlieBracket_mulInvariantVectorField_23 (lam mu : ℝ) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (mulInvariantVectorField (teofilovaBasis lam mu 2))
        (mulInvariantVectorField (teofilovaBasis lam mu 3)) =
      -mu • mulInvariantVectorField (teofilovaBasis lam mu 2) +
        mu • mulInvariantVectorField (teofilovaBasis lam mu 3) :=
  mlieBracket_basis_add (teofilovaBasis_lie_23 lam mu)

/-! ### 4. Two-step solvability and non-abelianness characterization -/

/-- The second derived ideal of the Lie algebra of `TeofilovaGroup lam mu` vanishes for all
parameters `lam, mu : ℝ`. -/
theorem derivedSeries_teofilovaGroup_two (lam mu : ℝ) :
    LieAlgebra.derivedSeries ℝ
        (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) 2 = ⊥ := by
  let L := GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)
  let J : LieIdeal ℝ L :=
    { carrier := {x : L | ((ofProd (solvableGenCLM lam mu)).symm x).2 = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        change ((ofProd _).symm _).2 = 0; change _ = 0 at hx hy; simp [hx, hy]
      smul_mem' := fun c x hx ↦ by change ((ofProd _).symm _).2 = 0; change _ = 0 at hx; simp [hx]
      lie_mem := fun {y x} _ ↦ by change ((ofProd _).symm ⁅y, x⁆).2 = 0; rw [ofProd_symm_bracket] }
  have h1 : LieAlgebra.derivedSeries ℝ L 1 ≤ J := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _; change ((ofProd _).symm ⁅x, y⁆).2 = 0; rw [ofProd_symm_bracket]
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lie_eq_bot_iff]
  intro x hx y hy
  have hx0 : ((ofProd (solvableGenCLM lam mu)).symm x).2 = 0 := h1 hx
  have hy0 : ((ofProd (solvableGenCLM lam mu)).symm y).2 = 0 := h1 hy
  apply (ofProd (solvableGenCLM lam mu)).symm.injective; simp [ofProd_symm_bracket, hx0, hy0]

/-- The Lie algebra of `TeofilovaGroup lam mu` is solvable for all parameters `lam, mu : ℝ`. -/
instance instIsSolvableGroupLieAlgebra (lam mu : ℝ) :
    LieAlgebra.IsSolvable
      (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) :=
  LieAlgebra.IsSolvable.mk (derivedSeries_teofilovaGroup_two lam mu)

/-- The Lie algebra of `TeofilovaGroup lam mu` is abelian if and only if `lam = 0 ∧ mu = 0`. -/
theorem isLieAbelian_teofilovaLieAlgebra_iff (lam mu : ℝ) :
    IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) ↔
      lam = 0 ∧ mu = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun v w ↦ ?_⟩⟩
  · have h01 := trivial_lie_zero _ _ (teofilovaBasis lam mu 0) (teofilovaBasis lam mu 1)
    have h23 := trivial_lie_zero _ _ (teofilovaBasis lam mu 2) (teofilovaBasis lam mu 3)
    rw [teofilovaBasis_lie_01] at h01; rw [teofilovaBasis_lie_23] at h23
    exact ⟨by simpa using congrArg (fun x ↦ (teofilovaBasis lam mu).repr x 0) h01,
      by simpa using congrArg (fun x ↦ (teofilovaBasis lam mu).repr x 3) h23⟩
  · apply (ofProd (solvableGenCLM lam mu)).symm.injective
    rw [ofProd_symm_bracket, solvableGenCLM_apply_of_eq_zero h, solvableGenCLM_apply_of_eq_zero h]
    simp

/-- The first derived ideal of the Lie algebra of `TeofilovaGroup lam mu` vanishes if and only if
`lam = 0 ∧ mu = 0`; hence for `(lam, mu) ≠ (0, 0)` the Lie algebra is non-abelian and two-step
solvable. -/
theorem derivedSeries_teofilovaGroup_one_eq_bot_iff (lam mu : ℝ) :
    LieAlgebra.derivedSeries ℝ
          (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)) 1 = ⊥ ↔
      lam = 0 ∧ mu = 0 := by
  rw [← isLieAbelian_teofilovaLieAlgebra_iff lam mu, LieAlgebra.derivedSeries_def,
    ← LieAlgebra.abelian_iff_derived_one_eq_bot, ← lie_abelian_iff_equiv_lie_abelian
      (LieIdeal.topEquiv (R := ℝ)
        (L := GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (TeofilovaGroup lam mu)))]

/-! ### 5. Structure constants and `𝒲₂` Norden structure on `TeofilovaGroup lam mu` -/

/-- Closed-form table of structure constants `C_{ij}^k` of `teofilovaBasis lam mu`. -/
def teofilovaStructConstVal (lam mu : ℝ) (i j k : Fin 4) : ℝ :=
  match i, j, k with
  | 0, 1, 0 => lam | 0, 1, 1 => -lam
  | 1, 0, 0 => -lam | 1, 0, 1 => lam
  | 1, 2, 0 => mu | 1, 2, 3 => lam
  | 2, 1, 0 => -mu | 2, 1, 3 => -lam
  | 0, 2, 1 => mu | 0, 2, 3 => lam
  | 2, 0, 1 => -mu | 2, 0, 3 => -lam
  | 1, 3, 0 => mu | 1, 3, 2 => lam
  | 3, 1, 0 => -mu | 3, 1, 2 => -lam
  | 0, 3, 1 => mu | 0, 3, 2 => lam
  | 3, 0, 1 => -mu | 3, 0, 2 => -lam
  | 2, 3, 2 => -mu | 2, 3, 3 => mu
  | 3, 2, 2 => mu | 3, 2, 3 => -mu
  | _, _, _ => 0

/-- Exact evaluation of `structConst (teofilovaBasis lam mu) i j k` for all `i, j, k : Fin 4`. -/
@[simp]
theorem structConst_teofilovaBasis (lam mu : ℝ) (i j k : Fin 4) :
    structConst (teofilovaBasis lam mu) i j k = teofilovaStructConstVal lam mu i j k := by
  have hskew (a b : Fin 4) :
      ⁅teofilovaBasis lam mu b, teofilovaBasis lam mu a⁆ =
        -⁅teofilovaBasis lam mu a, teofilovaBasis lam mu b⁆ := (lie_skew _ _).symm
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_01]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_02]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_03]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 0 1, teofilovaBasis_lie_01]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_12]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_13]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 0 2, teofilovaBasis_lie_02]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 1 2, teofilovaBasis_lie_12]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · simp [teofilovaStructConstVal]
  · rw [structConst_def, teofilovaBasis_lie_23]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 0 3, teofilovaBasis_lie_03]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 1 3, teofilovaBasis_lie_13]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · rw [structConst_def, hskew 2 3, teofilovaBasis_lie_23]
    fin_cases k <;> simp [teofilovaStructConstVal]
  · simp [teofilovaStructConstVal]

/-- The basis `teofilovaBasis lam mu` satisfies the eight `𝒲₂` structure-constant equations for all
real parameters `lam, mu : ℝ`. -/
theorem isSpecialComplexStructConst_teofilovaBasis (lam mu : ℝ) :
    IsSpecialComplexStructConst (teofilovaBasis lam mu) := by
  rw [isSpecialComplexStructConst_iff]
  simp only [structConst_teofilovaBasis, teofilovaStructConstVal]
  exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Left-invariant 4-frame `{X₀, X₁, X₂, X₃}` of smooth vector fields on `TeofilovaGroup lam mu`. -/
def teofilovaFrame (lam mu : ℝ) (i : Fin 4) :
    Π x : TeofilovaGroup lam mu, TangentSpace 𝓘(ℝ, TeofilovaModel) x :=
  frameField (teofilovaBasis lam mu) i

theorem teofilovaFrame_def (lam mu : ℝ) (i : Fin 4) :
    teofilovaFrame lam mu i = frameField (teofilovaBasis lam mu) i := by rfl

@[simp, grind =]
theorem teofilovaFrame_apply (lam mu : ℝ) (i : Fin 4) (x : TeofilovaGroup lam mu) :
    teofilovaFrame lam mu i x = frameField (teofilovaBasis lam mu) i x := by rfl

/-- The 4-dimensional left-invariant Norden structure `(G, J, g)` on `TeofilovaGroup lam mu`. -/
def teofilovaNordenStructure (lam mu : ℝ) :
    Manifold.NordenStructure 𝓘(ℝ, TeofilovaModel) (TeofilovaGroup lam mu) :=
  lieGroupNordenStructure (teofilovaBasis lam mu)

theorem teofilovaNordenStructure_def (lam mu : ℝ) :
    teofilovaNordenStructure lam mu = lieGroupNordenStructure (teofilovaBasis lam mu) := by rfl

/-- `(TeofilovaGroup lam mu, J, g)` is a 4-dimensional special complex manifold with Norden metric
(class `𝒲₂`) for all real parameters `lam, mu : ℝ`. -/
theorem isW2_teofilovaNordenStructure (lam mu : ℝ) :
    (teofilovaNordenStructure lam mu).IsW2 := by
  rw [teofilovaNordenStructure_def, isW2_lieGroupNordenStructure_iff]
  exact isSpecialComplexStructConst_teofilovaBasis lam mu

/-- `teofilovaNordenStructure lam mu` has half-dimension `2` (real dimension `4`). -/
@[simp]
theorem teofilovaNordenStructure_halfDim (lam mu : ℝ) :
    (teofilovaNordenStructure lam mu).halfDim = 2 := by
  rw [teofilovaNordenStructure_def]
  exact lieGroupNordenStructure_halfDim (teofilovaBasis lam mu)

end Papers.arxiv_1104_5349

end
