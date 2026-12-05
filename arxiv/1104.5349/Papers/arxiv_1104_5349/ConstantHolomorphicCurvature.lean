module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Teofilova, "Lie groups as
   four-dimensional special complex manifolds with Norden metric", arXiv:1104.5349 (v1),
   https://arxiv.org/abs/1104.5349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.Norden.HolomorphicCurvature
public import PaperLib.Geometry.Complex.Norden.NormIdentities

import PaperLib.Geometry.Complex.Norden.KahlerCurvature

/-!
# Almost Complex Manifolds with Norden Metric of Constant Holomorphic Sectional Curvature

Formalizes Section 2 of Marta Teofilova, *"Lie groups as four-dimensional special complex
manifolds with Norden metric"* (`arXiv:1104.5349v1`), establishing the relation between pointwise
constant holomorphic sectional curvature `H(p)` and the squared norm `‖∇J‖²` of the covariant
derivative of the almost complex structure on special complex (`𝒲₂`) and quasi-Kähler (`𝒲₃`)
manifolds with Norden metric under standard Lean axioms.

## Main declarations

- **Djelepov–Gribachev global characterization and scalar trace formula**:
  `forall_hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS`,
  `constHolomorphicSectionalCurv_eq_one_div_four_mul_halfDim_sq_mul`.
- **Squared norm `‖∇J‖²` under constant holomorphic sectional curvature**:
  `normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2`,
  `forall_normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2`,
  `normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3`,
  `forall_normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3`,
  `normSqCovDerivJ_of_constHolomorphicSectionalCurv`,
  `forall_normSqCovDerivJ_of_constHolomorphicSectionalCurv`.
- **Isotropic Kähler characterization by vanishing holomorphic sectional curvature**:
  `normSqCovDerivJ_eq_zero_iff_of_isW2`,
  `normSqCovDerivJ_eq_zero_iff_of_isW3`,
  `normSqCovDerivJ_eq_zero_iff_of_isW2_or_isW3`,
  `isIsotropicKahler_iff_eq_zero_of_isW2`,
  `isIsotropicKahler_iff_eq_zero_of_isW3`,
  `isIsotropicKahler_iff_eq_zero_of_isW2_or_isW3`.
- **Non-vacuity and positive-dimension guard sharpness**:
  `exists_four_dim_constHolomorphicCurvature_witness`,
  `exists_zero_dim_isotropicKahler_nonzero_curv_param`.

## Source correspondence

- `main.tex` (`arXiv:1104.5349v1`, Marta Teofilova), Section 2:
  - Theorem A, `(2.1)` (lines 186–200):
    `forall_hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS`.
  - Equation `(2.2)` (lines 204–210):
    `constHolomorphicSectionalCurv_eq_one_div_four_mul_halfDim_sq_mul`.
  - Equations `(2.3)`–`(2.4)` (lines 211–220):
    imported `Manifold.NordenStructure.IsW2.normSqCovDerivJ_eq_two_mul` and
    `Manifold.NordenStructure.IsW3.normSqCovDerivJ_eq_neg_two_mul`.
  - Theorem 2.1 (lines 222–232):
    `normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2`,
    `forall_normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2`,
    `normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3`,
    `forall_normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3`,
    `normSqCovDerivJ_of_constHolomorphicSectionalCurv`,
    `forall_normSqCovDerivJ_of_constHolomorphicSectionalCurv`.
  - Corollary 2.2 (lines 234–239):
    `normSqCovDerivJ_eq_zero_iff_of_isW2_or_isW3`,
    `isIsotropicKahler_iff_eq_zero_of_isW2`,
    `isIsotropicKahler_iff_eq_zero_of_isW3`,
    `isIsotropicKahler_iff_eq_zero_of_isW2_or_isW3`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1104_5349

/-! ### 1. Global Djelepov–Gribachev Characterization and Scalar Curvature Trace -/

section TracePreliminaries

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hₘ : Type*} [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ E Hₘ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hₘ M] [IsManifold I ∞ M] [T2Space M]

/-- Global scalar-function form of the Djelepov–Gribachev characterization: an almost complex
manifold with Norden metric `(M, J, g)` has pointwise constant holomorphic sectional curvature
`H : M → ℝ` everywhere on `M` if and only if the `12`-term Djelepov–Gribachev curvature identity
`ℒ_x(R_x) = 8 H(x) (π₁ + π₂)` holds on every tangent fiber `T_x M`. -/
theorem forall_hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS
    (S : Manifold.NordenStructure I M) (H : M → ℝ) :
    (∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        S.djelepovLHS x (S.curv x) u v w z =
          8 * H x * (S.pi1 x u v w z + S.pi2 x u v w z) :=
  forall_congr' fun x ↦ S.hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS x (H x)

/-- In positive complex half-dimension `n = S.halfDim > 0`, any pointwise constant holomorphic
sectional curvature function `H : M → ℝ` of `(M, J, g)` satisfies the total-trace formula
`H(x) = (1 / (4 n²)) (τ(x) + τ**(x))` at every point `x : M`. -/
theorem constHolomorphicSectionalCurv_eq_one_div_four_mul_halfDim_sq_mul
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) (x : M) :
    H x = (1 / (4 * (S.halfDim : ℝ) ^ 2)) *
      (S.scalarCurv x + S.secondAssociatedScalarCurv x) := by
  rw [S.eq_scalarCurv_add_secondAssociatedScalarCurv_div x hn (hH x), one_div_mul_eq_div]

end TracePreliminaries

/-! ### 2. Squared Norm `‖∇J‖²` Under Pointwise Constant Holomorphic Sectional Curvature -/

section ConstantHolomorphicNorm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hₘ : Type*} [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ E Hₘ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hₘ M] [IsManifold I ∞ M] [T2Space M]

/-- On a special complex (`𝒲₂`) manifold with Norden metric `(M, J, g)` of half-dimension
`n = S.halfDim`, if `(M, J, g)` has pointwise constant holomorphic sectional curvature `H₀` at
`x : M`, then `‖∇J‖²(x) = 8 n² H₀`. -/
theorem normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2
    (S : Manifold.NordenStructure I M) (hW2 : S.IsW2) (x : M) {H₀ : ℝ}
    (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    S.normSqCovDerivJ x = 8 * (S.halfDim : ℝ) ^ 2 * H₀ := by
  have htr := S.four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv x hH
  have hw2 := Manifold.NordenStructure.IsW2.normSqCovDerivJ_eq_two_mul S hW2 x
  linarith

/-- Global-field form on `𝒲₂`: if `(M, J, g) ∈ 𝒲₂` has pointwise constant holomorphic sectional
curvature `H(x)` for all `x : M`, then `‖∇J‖²(x) = 8 n² H(x)` at every point `x : M`. -/
theorem forall_normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2
    (S : Manifold.NordenStructure I M) (hW2 : S.IsW2) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) (x : M) :
    S.normSqCovDerivJ x = 8 * (S.halfDim : ℝ) ^ 2 * H x :=
  normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2 S hW2 x (hH x)

/-- On a quasi-Kähler (`𝒲₃`) manifold with Norden metric `(M, J, g)` of half-dimension
`n = S.halfDim`, if `(M, J, g)` has pointwise constant holomorphic sectional curvature `H₀` at
`x : M`, then `‖∇J‖²(x) = -8 n² H₀`. -/
theorem normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3
    (S : Manifold.NordenStructure I M) (hW3 : S.IsW3) (x : M) {H₀ : ℝ}
    (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    S.normSqCovDerivJ x = -(8 * (S.halfDim : ℝ) ^ 2 * H₀) := by
  have htr := S.four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv x hH
  have hw3 := Manifold.NordenStructure.IsW3.normSqCovDerivJ_eq_neg_two_mul S hW3 x
  linarith

/-- Global-field form on `𝒲₃`: if `(M, J, g) ∈ 𝒲₃` has pointwise constant holomorphic sectional
curvature `H(x)` for all `x : M`, then `‖∇J‖²(x) = -8 n² H(x)` at every point `x : M`. -/
theorem forall_normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3
    (S : Manifold.NordenStructure I M) (hW3 : S.IsW3) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) (x : M) :
    S.normSqCovDerivJ x = -(8 * (S.halfDim : ℝ) ^ 2 * H x) :=
  normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3 S hW3 x (hH x)

/-- Combined squared-norm formulas for an almost complex manifold with Norden metric `(M, J, g)`
of pointwise constant holomorphic sectional curvature `H₀` at `x : M`:
`(i)` `‖∇J‖²(x) = 8 n² H₀` when `(M, J, g) ∈ 𝒲₂`, and
`(ii)` `‖∇J‖²(x) = -8 n² H₀` when `(M, J, g) ∈ 𝒲₃`. -/
theorem normSqCovDerivJ_of_constHolomorphicSectionalCurv
    (S : Manifold.NordenStructure I M) (x : M) {H₀ : ℝ}
    (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    (S.IsW2 → S.normSqCovDerivJ x = 8 * (S.halfDim : ℝ) ^ 2 * H₀) ∧
      (S.IsW3 → S.normSqCovDerivJ x = -(8 * (S.halfDim : ℝ) ^ 2 * H₀)) :=
  ⟨fun hW2 ↦ normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2 S hW2 x hH,
   fun hW3 ↦ normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3 S hW3 x hH⟩

/-- Global-field combined squared-norm formulas for `(M, J, g)` of pointwise constant holomorphic
sectional curvature `H : M → ℝ`. -/
theorem forall_normSqCovDerivJ_of_constHolomorphicSectionalCurv
    (S : Manifold.NordenStructure I M) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) :
    (S.IsW2 → ∀ x : M, S.normSqCovDerivJ x = 8 * (S.halfDim : ℝ) ^ 2 * H x) ∧
      (S.IsW3 → ∀ x : M, S.normSqCovDerivJ x = -(8 * (S.halfDim : ℝ) ^ 2 * H x)) :=
  ⟨fun hW2 x ↦ forall_normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2 S hW2 hH x,
   fun hW3 x ↦ forall_normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3 S hW3 hH x⟩

end ConstantHolomorphicNorm

/-! ### 3. Isotropic Kähler Equivalence on `𝒲₂`- and `𝒲₃`-Manifolds -/

section IsotropicKahlerEquivalence

private lemma eight_mul_halfDim_sq_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Hₘ : Type*} [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ E Hₘ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace Hₘ M] [IsManifold I ∞ M]
    {S : Manifold.NordenStructure I M} (hn : 0 < S.halfDim) :
    (8 * (S.halfDim : ℝ) ^ 2) ≠ 0 := by
  have hcast : (0 : ℝ) < S.halfDim := Nat.cast_pos.mpr hn
  positivity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hₘ : Type*} [TopologicalSpace Hₘ] {I : ModelWithCorners ℝ E Hₘ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hₘ M] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise vanishing equivalence on `𝒲₂`: in positive complex half-dimension `0 < S.halfDim`,
if `(M, J, g) ∈ 𝒲₂` has pointwise constant holomorphic sectional curvature `H₀` at `x : M`, then
`‖∇J‖²(x) = 0` if and only if `H₀ = 0`. -/
theorem normSqCovDerivJ_eq_zero_iff_of_isW2
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW2 : S.IsW2) (x : M) {H₀ : ℝ}
    (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    S.normSqCovDerivJ x = 0 ↔ H₀ = 0 := by
  rw [normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2 S hW2 x hH, mul_eq_zero]
  exact or_iff_right (eight_mul_halfDim_sq_ne_zero hn)

/-- Pointwise vanishing equivalence on `𝒲₃`: in positive complex half-dimension `0 < S.halfDim`,
if `(M, J, g) ∈ 𝒲₃` has pointwise constant holomorphic sectional curvature `H₀` at `x : M`, then
`‖∇J‖²(x) = 0` if and only if `H₀ = 0`. -/
theorem normSqCovDerivJ_eq_zero_iff_of_isW3
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW3 : S.IsW3) (x : M) {H₀ : ℝ}
    (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    S.normSqCovDerivJ x = 0 ↔ H₀ = 0 := by
  rw [normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3 S hW3 x hH, neg_eq_zero, mul_eq_zero]
  exact or_iff_right (eight_mul_halfDim_sq_ne_zero hn)

/-- Pointwise vanishing equivalence on `𝒲₂ ∪ 𝒲₃`: in positive complex half-dimension
`0 < S.halfDim`, if `(M, J, g)` is a `𝒲₂`-manifold or a `𝒲₃`-manifold of pointwise constant
holomorphic sectional curvature `H₀` at `x : M`, then `‖∇J‖²(x) = 0` if and only if `H₀ = 0`. -/
theorem normSqCovDerivJ_eq_zero_iff_of_isW2_or_isW3
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW : S.IsW2 ∨ S.IsW3) (x : M)
    {H₀ : ℝ} (hH : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    S.normSqCovDerivJ x = 0 ↔ H₀ = 0 := by
  rcases hW with hW2 | hW3
  · exact normSqCovDerivJ_eq_zero_iff_of_isW2 S hn hW2 x hH
  · exact normSqCovDerivJ_eq_zero_iff_of_isW3 S hn hW3 x hH

/-- In positive complex half-dimension `0 < S.halfDim`, a `𝒲₂`-manifold `(M, J, g)` of pointwise
constant holomorphic sectional curvature `H : M → ℝ` is isotropic Kähler (`‖∇J‖² = 0` everywhere)
if and only if `H(x) = 0` for all `x : M`. -/
theorem isIsotropicKahler_iff_eq_zero_of_isW2
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW2 : S.IsW2) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) :
    S.IsIsotropicKahler ↔ ∀ x : M, H x = 0 := by
  rw [S.isIsotropicKahler_iff]
  exact forall_congr' fun x ↦ normSqCovDerivJ_eq_zero_iff_of_isW2 S hn hW2 x (hH x)

/-- In positive complex half-dimension `0 < S.halfDim`, a `𝒲₃`-manifold `(M, J, g)` of pointwise
constant holomorphic sectional curvature `H : M → ℝ` is isotropic Kähler (`‖∇J‖² = 0` everywhere)
if and only if `H(x) = 0` for all `x : M`. -/
theorem isIsotropicKahler_iff_eq_zero_of_isW3
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW3 : S.IsW3) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) :
    S.IsIsotropicKahler ↔ ∀ x : M, H x = 0 := by
  rw [S.isIsotropicKahler_iff]
  exact forall_congr' fun x ↦ normSqCovDerivJ_eq_zero_iff_of_isW3 S hn hW3 x (hH x)

/-- In positive complex half-dimension `0 < S.halfDim`, a `𝒲₂`-manifold or `𝒲₃`-manifold
`(M, J, g)` of pointwise constant holomorphic sectional curvature `H : M → ℝ` is isotropic Kähler
if and only if `H(x) = 0` for all `x : M`. -/
theorem isIsotropicKahler_iff_eq_zero_of_isW2_or_isW3
    (S : Manifold.NordenStructure I M) (hn : 0 < S.halfDim) (hW : S.IsW2 ∨ S.IsW3) {H : M → ℝ}
    (hH : ∀ x : M, S.HasPointwiseConstHolomorphicSectionalCurv x (H x)) :
    S.IsIsotropicKahler ↔ ∀ x : M, H x = 0 := by
  rcases hW with hW2 | hW3
  · exact isIsotropicKahler_iff_eq_zero_of_isW2 S hn hW2 hH
  · exact isIsotropicKahler_iff_eq_zero_of_isW3 S hn hW3 hH

end IsotropicKahlerEquivalence

/-! ### 4. Non-Vacuity on Neutral Four-Space and Dimension-Guard Sharpness -/

section NonVacuityAndSharpness

private lemma halfDim_stdNordenStructure4 : Manifold.stdNordenStructure4.halfDim = 2 := by
  rw [Manifold.NordenStructure.halfDim_def, finrank_euclideanSpace]
  norm_num

private lemma halfDim_pos_stdNordenStructure4 : 0 < Manifold.stdNordenStructure4.halfDim := by
  rw [halfDim_stdNordenStructure4]
  norm_num

/-- Direct instantiation of the squared-norm formulas and isotropic Kähler equivalences on the
4-dimensional neutral `(2, 2)` Norden manifold `Manifold.stdNordenStructure4`. -/
private theorem stdNordenStructure4_constHolomorphicCurvature_checks :
    0 < Manifold.stdNordenStructure4.halfDim ∧
      Manifold.stdNordenStructure4.IsW2 ∧
      Manifold.stdNordenStructure4.IsW3 ∧
      Manifold.stdNordenStructure4.IsIsotropicKahler ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        Manifold.stdNordenStructure4.HasPointwiseConstHolomorphicSectionalCurv x 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        Manifold.stdNordenStructure4.normSqCovDerivJ x =
          8 * (Manifold.stdNordenStructure4.halfDim : ℝ) ^ 2 * 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 4),
        Manifold.stdNordenStructure4.normSqCovDerivJ x =
          -(8 * (Manifold.stdNordenStructure4.halfDim : ℝ) ^ 2 * 0)) ∧
      ((Manifold.stdNordenStructure4.IsIsotropicKahler ↔
        ∀ _ : EuclideanSpace ℝ (Fin 4), (0 : ℝ) = 0)) := by
  have hn := halfDim_pos_stdNordenStructure4
  have hW2 := Manifold.isW2_stdNordenStructure4
  have hW3 := Manifold.isW3_stdNordenStructure4
  have hIK := Manifold.isIsotropicKahler_stdNordenStructure4
  have hH0 : ∀ x : EuclideanSpace ℝ (Fin 4),
      Manifold.stdNordenStructure4.HasPointwiseConstHolomorphicSectionalCurv x 0 :=
    Manifold.NordenStructure.stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero
  refine ⟨hn, hW2, hW3, hIK, hH0,
    fun x ↦ normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2
      Manifold.stdNordenStructure4 hW2 x (hH0 x),
    fun x ↦ normSqCovDerivJ_eq_neg_eight_mul_halfDim_sq_of_isW3
      Manifold.stdNordenStructure4 hW3 x (hH0 x),
    isIsotropicKahler_iff_eq_zero_of_isW2_or_isW3
      Manifold.stdNordenStructure4 hn (Or.inl hW2) (H := fun _ ↦ 0) hH0⟩

/-- Joint non-vacuity witness on a `4`-dimensional neutral `(2, 2)` Norden manifold
(`halfDim = 2 > 0`), simultaneously exhibiting a non-degenerate holomorphic `2`-plane together
with the squared-norm and isotropic Kähler equivalences. -/
theorem exists_four_dim_constHolomorphicCurvature_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (S : Manifold.NordenStructure 𝓘(ℝ, E) E) (x : E) (u : TangentSpace 𝓘(ℝ, E) x),
      S.halfDim = 2 ∧
      0 < S.halfDim ∧
      S.IsW2 ∧
      S.IsW3 ∧
      S.IsIsotropicKahler ∧
      S.metric.IsNonDegeneratePlane x u (S.J x u) ∧
      S.HasPointwiseConstHolomorphicSectionalCurv x 0 ∧
      S.normSqCovDerivJ x = 8 * (S.halfDim : ℝ) ^ 2 * 0 := by
  refine ⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance, inferInstance,
    Manifold.stdNordenStructure4, 0, EuclideanSpace.basisFun (Fin 4) ℝ 0,
    halfDim_stdNordenStructure4, halfDim_pos_stdNordenStructure4,
    Manifold.isW2_stdNordenStructure4, Manifold.isW3_stdNordenStructure4,
    Manifold.isIsotropicKahler_stdNordenStructure4,
    (Manifold.NordenStructure.stdNordenStructure4_plane_witnesses 0).2.1,
    Manifold.NordenStructure.stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero 0,
    normSqCovDerivJ_eq_eight_mul_halfDim_sq_of_isW2 Manifold.stdNordenStructure4
      Manifold.isW2_stdNordenStructure4 0
      (Manifold.NordenStructure.stdNordenStructure4_hasPointwiseConstHolomorphicSectionalCurv_zero
        0)⟩

private lemma tangentSpace_fin0_eq_zero (x : Fin 0 → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) x) : u = 0 :=
  (tangentSpaceCastModel 𝓘(ℝ, Fin 0 → ℝ) x).injective (Subsingleton.elim _ _)

private def zeroDimMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 0 → ℝ)) (M := Fin 0 → ℝ) where
  toContMDiffSection :=
    ⟨0, contMDiff_zeroSection ℝ
      (fun x : Fin 0 → ℝ ↦
        TangentSpace 𝓘(ℝ, Fin 0 → ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℝ) x →L[ℝ] ℝ)⟩
  symm _ := ⟨fun _ _ ↦ rfl⟩
  nondegenerate x :=
    ⟨fun u _ ↦ tangentSpace_fin0_eq_zero x u, fun v _ ↦ tangentSpace_fin0_eq_zero x v⟩

private def zeroDimNordenStructure :
    Manifold.NordenStructure 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) where
  toAlmostComplex :=
    TauCeti.SmoothAlmostComplexStructure.const (0 : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ))
      fun _ ↦ Subsingleton.elim _ _
  metric := zeroDimMetric
  metric_apply_J_J _ _ _ := neg_zero.symm

/-- Sharpness of the positive-dimension guard `0 < S.halfDim` in the isotropic Kähler equivalence:
on a `0`-dimensional Norden manifold (`halfDim = 0`), `S` belongs to both `𝒲₂` and `𝒲₃`, is
isotropic Kähler, and vacuously has pointwise constant holomorphic sectional curvature
`H₀ = 1 ≠ 0` because no non-degenerate `2`-planes exist in a `0`-dimensional tangent space. -/
theorem exists_zero_dim_isotropicKahler_nonzero_curv_param :
    ∃ (S : Manifold.NordenStructure 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)),
      S.halfDim = 0 ∧
      S.IsW2 ∧
      S.IsW3 ∧
      S.IsIsotropicKahler ∧
      (∀ x : Fin 0 → ℝ, S.HasPointwiseConstHolomorphicSectionalCurv x 1) ∧
      (1 : ℝ) ≠ 0 := by
  have hW0 : zeroDimNordenStructure.IsW0 :=
    zeroDimNordenStructure.isW0_iff_covDerivJ_eq_zero.2 fun x _ _ ↦ tangentSpace_fin0_eq_zero x _
  refine ⟨zeroDimNordenStructure, ?_, hW0.isW2, hW0.isW3, hW0.isIsotropicKahler, ?_, one_ne_zero⟩
  · rw [Manifold.NordenStructure.halfDim_def]
    simp
  · intro x
    rw [zeroDimNordenStructure.hasPointwiseConstHolomorphicSectionalCurv_iff]
    intro u hnd
    rw [tangentSpace_fin0_eq_zero x u] at hnd
    simp at hnd

end NonVacuityAndSharpness

end Papers.arxiv_1104_5349

end
