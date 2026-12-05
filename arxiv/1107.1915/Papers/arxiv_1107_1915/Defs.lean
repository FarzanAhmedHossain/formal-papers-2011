module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel A. Durán, Giovani L. Vasconcelos,
   "Interface growth in the channel geometry and tripolar Loewner evolutions", arXiv:1107.1915
   (v1), https://arxiv.org/abs/1107.1915, DOI: https://doi.org/10.1103/PhysRevE.84.051602.
   Original paper copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfChannelMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Primitive

/-!
# Definitions for Tripolar Loewner Evolutions in the Channel Geometry

Shared definitions, vector fields, normalization operators, and hydrodynamic conditions for
deterministic tripolar Loewner evolutions of slit-like fingers and polygonal interfaces in the
semi-infinite channel `Complex.halfChannel`, following M. A. Durán and G. L. Vasconcelos,
*Interface growth in the channel geometry and tripolar Loewner evolutions*, `arXiv:1107.1915v1`
(Phys. Rev. E **84**, 051602, 2011), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1107.1915».SatisfiesChannelHydrodynamicCondition`,
  `Papers.«arxiv-1107.1915».SatisfiesEmptyChannelInitialCondition`:
  channel hydrodynamic condition at infinity and empty-channel initial condition.
* `Papers.«arxiv-1107.1915».transformedChannelMap`,
  `Papers.«arxiv-1107.1915».transformedDrivingPoint`,
  `Papers.«arxiv-1107.1915».HasSlitGrowthFactor`:
  upper-half-plane conjugation `g̃_t = φ ∘ g_t ∘ φ⁻¹`, transformed driving point `ã = sin(πa/2)`,
  and infinitesimal vertical-slit growth factor limit.
* `Papers.«arxiv-1107.1915».tripolarUHPFingerField`,
  `Papers.«arxiv-1107.1915».tripolarUHPDrivingField`,
  `Papers.«arxiv-1107.1915».tripolarChannelFingerField`,
  `Papers.«arxiv-1107.1915».tripolarChannelDrivingField`:
  single-finger tripolar Loewner vector fields and driving ODE right-hand sides in the upper
  half-plane and channel geometries.
* `Papers.«arxiv-1107.1915».tripolarUHPMultiFingerField`,
  `Papers.«arxiv-1107.1915».tripolarUHPMultiDrivingField`,
  `Papers.«arxiv-1107.1915».tripolarUHPMultiDrivingFieldPrinted`,
  `Papers.«arxiv-1107.1915».tripolarLoewnerChainField`:
  multifinger tripolar Loewner vector fields (both the mathematically consistent interaction sum
  with `d_j` and the printed `d_i` formula for explicit comparison) and the continuous tripolar
  Loewner chain integral field.
* `Papers.«arxiv-1107.1915».twoFingerStationaryLeft`,
  `Papers.«arxiv-1107.1915».twoFingerStationaryRight`,
  `Papers.«arxiv-1107.1915».twoFingerZeroPoint`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha1`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha2`,
  `Papers.«arxiv-1107.1915».twoFingerAlpha3`,
  `Papers.«arxiv-1107.1915».twoFingerAsymptoticX1`,
  `Papers.«arxiv-1107.1915».twoFingerAsymptoticX2`:
  two-finger stationary driving points, critical point, partial-fraction exponents, and asymptotic
  vertical finger axes.
* `Papers.«arxiv-1107.1915».tripolarNormalizedMap`,
  `Papers.«arxiv-1107.1915».firstOrderSCPrimitive`,
  `Papers.«arxiv-1107.1915».interfaceCoeffA`,
  `Papers.«arxiv-1107.1915».interfaceCoeffB`,
  `Papers.«arxiv-1107.1915».interfaceLoewnerField`,
  `Papers.«arxiv-1107.1915».interfaceDrivingField`,
  `Papers.«arxiv-1107.1915».channelVertexHeightCoeff`,
  `Papers.«arxiv-1107.1915».transformedInteriorGrowthFactor`:
  Schwarz-Christoffel tripolar normalization, first-order logarithmic primitive, generalized
  interface Loewner and driving vector fields, and transformed polygonal growth factors.

## Source correspondence

In `preprint_pre.tex` (`arXiv:1107.1915v1`):

* Eq. (1) (`preprint_pre.tex:76-80`): `SatisfiesChannelHydrodynamicCondition`.
* Eq. (2) (`preprint_pre.tex:84-87`): `SatisfiesEmptyChannelInitialCondition`.
* Eqs. (3)–(5), (8) (`preprint_pre.tex:94-128`): `Complex.halfChannelToUpperHalfPlane`,
  `transformedChannelMap`, `transformedDrivingPoint`.
* Eqs. (7), (9)–(12) (`preprint_pre.tex:120-150`): `HasSlitGrowthFactor`,
  `tripolarUHPFingerField`, `tripolarUHPDrivingField`, `tripolarChannelFingerField`,
  `tripolarChannelDrivingField`.
* Eqs. (13)–(14) (`preprint_pre.tex:159-172`): `tripolarUHPMultiFingerField`,
  `tripolarUHPMultiDrivingField`, `tripolarUHPMultiDrivingFieldPrinted`.
* Eqs. (15)–(24) (`preprint_pre.tex:187-247`): `twoFingerDrivingField1`, `twoFingerDrivingField2`,
  `twoFingerStationaryLeft`, `twoFingerStationaryRight`, `twoFingerLoewnerField`,
  `twoFingerZeroPoint`, `twoFingerAlpha1`, `twoFingerAlpha2`, `twoFingerAlpha3`,
  `twoFingerImplicitLHS`, `twoFingerAsymptoticX1`, `twoFingerAsymptoticX2`.
* Eq. (25) (`preprint_pre.tex:266-269`): `tripolarLoewnerChainField`.
* Eqs. (26)–(42) (`preprint_pre.tex:311-425`): `SatisfiesLinearMomentSumRules`,
  `transformedVertexHeight`, `tripolarNormalizedMap`, `firstOrderSCPrimitive`, `interfaceCoeffA`,
  `interfaceCoeffB`, `interfaceLoewnerField`, `interfaceDrivingField`, `channelVertexHeightCoeff`,
  `transformedInteriorGrowthFactor`, `transformedGrowthFactorVec`.
* Eqs. (43)–(46) (`preprint_pre.tex:436-454`): `symmetricInterfaceCoeffA`,
  `symmetricSingleTipLoewnerField`, `symmetricSingleTipDrivingField`,
  `symmetricSingleTipDrivingFieldPrinted`, `symmetricSingleTipGrowthFactorActual`,
  `symmetricSingleTipGrowthFactorPrinted`.

## Formalization notes

Four typographical/algebraic discrepancies in `arXiv:1107.1915v1` are recorded with formal
counterexamples in `Papers/arxiv-1107.1915/README.md` (`## Formalization Notes`):
1. In Eq. (14) (`preprint_pre.tex:170`), the interaction numerator inside `∑_{j ≠ i}` is printed as
   `d_i(t)` instead of `d_j(t)` (contradicted by Eq. (13) and Eqs. (15)–(16)).
2. In `preprint_pre.tex:200`, the symmetric `d₁ = d₂ = 1 / 2` solution prints `\tilde{a}_1^0 = -1/2`
   and `\tilde{a}_2^0 = 1/2` instead of the channel coordinates `a_1^0 = -1/2, a_2^0 = 1/2`
   (while Eq. (17) yields `\tilde{a}_{1,2}^0 = ∓√(1/2)`).
3. In Eq. (45) (`preprint_pre.tex:448`), evaluating Eq. (38) at the symmetric single-tip weights
   `(d̃₁, d̃₂, d̃₃) = (d̃/2, -d̃, d̃/2)` yields `(d̃ / 2) (2 ln 2 - A_s) ã` (matching the `1 / 2`
   prefactor of Eq. (43)), whereas Eq. (45) omits the factor `1 / 2`.
4. In Eq. (46) (`preprint_pre.tex:452-454`), substituting symmetric single-tip data (`N = 3`,
   `a_1 = -a`, `a_2 = 0`, `a_3 = a`, `d_2 = -1`, `d_1 = d_3 = 1/2`) into Eqs. (39)–(40) yields
   `|d̃_2| = (π a / 2) / sin(π a / 2)` rather than `(π / 2) tan(π a / 2)`.
-/

public section

namespace Papers.arxiv_1107_1915

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Section 1: Channel Hydrodynamic Normalization and Conjugation -/

/-- Hydrodynamic condition in the semi-infinite channel: as `Im z → +∞` inside
`Complex.halfChannel`, `g z - (z - i C) = O(1 / ‖z‖)`. -/
def SatisfiesChannelHydrodynamicCondition (g : ℂ → ℂ) (C : ℝ) : Prop :=
  Asymptotics.IsBigO
    (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel)
    (fun z : ℂ ↦ g z - (z - I * (C : ℂ)))
    (fun z : ℂ ↦ 1 / ‖z‖)

@[simp]
theorem satisfiesChannelHydrodynamicCondition_iff (g : ℂ → ℂ) (C : ℝ) :
    SatisfiesChannelHydrodynamicCondition g C ↔
      Asymptotics.IsBigO
        (comap Complex.im atTop ⊓ 𝓟 Complex.halfChannel)
        (fun z : ℂ ↦ g z - (z - I * (C : ℂ)))
        (fun z : ℂ ↦ 1 / ‖z‖) := by
  rfl

/-- Empty-channel initial condition `g 0 z = z` on `Complex.halfChannel`. -/
def SatisfiesEmptyChannelInitialCondition (g : ℝ → ℂ → ℂ) : Prop :=
  ∀ z ∈ Complex.halfChannel, g 0 z = z

@[simp]
theorem satisfiesEmptyChannelInitialCondition_iff (g : ℝ → ℂ → ℂ) :
    SatisfiesEmptyChannelInitialCondition g ↔ ∀ z ∈ Complex.halfChannel, g 0 z = z := by
  rfl

/-- Conjugated Loewner map `g̃ = φ ∘ g ∘ φ⁻¹` on the upper half-plane, where
`φ(z) = sin((π / 2) z)` and `φ⁻¹(w) = (2 / π) arcsin w`. -/
noncomputable def transformedChannelMap (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.halfChannelToUpperHalfPlane (g (Complex.upperHalfPlaneToHalfChannel w))

theorem transformedChannelMap_def (g : ℂ → ℂ) :
    transformedChannelMap g =
      fun w ↦ Complex.halfChannelToUpperHalfPlane (g (Complex.upperHalfPlaneToHalfChannel w)) := by
  rfl

@[simp]
theorem transformedChannelMap_apply (g : ℂ → ℂ) (w : ℂ) :
    transformedChannelMap g w =
      Complex.halfChannelToUpperHalfPlane (g (Complex.upperHalfPlaneToHalfChannel w)) := by
  rfl

/-- Transformed real driving coordinate `ã = sin((π / 2) a)` mapping `(-1, 1)` onto `(-1, 1)`. -/
noncomputable def transformedDrivingPoint (a : ℝ) : ℝ :=
  Real.sin (π / 2 * a)

theorem transformedDrivingPoint_def :
    transformedDrivingPoint = fun a : ℝ ↦ Real.sin (π / 2 * a) := by
  rfl

@[simp]
theorem transformedDrivingPoint_apply (a : ℝ) :
    transformedDrivingPoint a = Real.sin (π / 2 * a) := by
  rfl

/-- Infinitesimal vertical-slit growth factor predicate `lim_{τ → 0⁺} h(τ)² / (2 τ) = d`. -/
def HasSlitGrowthFactor (h : ℝ → ℝ) (d : ℝ) : Prop :=
  Tendsto (fun τ : ℝ ↦ h τ ^ 2 / (2 * τ)) (𝓝[>] 0) (𝓝 d)

@[simp]
theorem hasSlitGrowthFactor_iff (h : ℝ → ℝ) (d : ℝ) :
    HasSlitGrowthFactor h d ↔
      Tendsto (fun τ : ℝ ↦ h τ ^ 2 / (2 * τ)) (𝓝[>] 0) (𝓝 d) := by
  rfl

/-! ### Section 2: Single-Finger, Multi-Finger, and Chain Vector Fields -/

/-- Upper-half-plane tripolar Loewner vector field `(π² / 4) d (1 - w²) / (w - ã)` for a single
growing finger. -/
noncomputable def tripolarUHPFingerField (d aTilde : ℝ) (w : ℂ) : ℂ :=
  ((π ^ 2 / 4 * d : ℝ) : ℂ) * ((1 - w ^ 2) / (w - (aTilde : ℂ)))

theorem tripolarUHPFingerField_def (d aTilde : ℝ) :
    tripolarUHPFingerField d aTilde =
      fun w : ℂ ↦ ((π ^ 2 / 4 * d : ℝ) : ℂ) * ((1 - w ^ 2) / (w - (aTilde : ℂ))) := by
  rfl

@[simp]
theorem tripolarUHPFingerField_apply (d aTilde : ℝ) (w : ℂ) :
    tripolarUHPFingerField d aTilde w =
      ((π ^ 2 / 4 * d : ℝ) : ℂ) * ((1 - w ^ 2) / (w - (aTilde : ℂ))) := by
  rfl

/-- Upper-half-plane single-finger driving velocity `-(π² / 8) d ã`. -/
noncomputable def tripolarUHPDrivingField (d aTilde : ℝ) : ℝ :=
  -(π ^ 2 / 8) * d * aTilde

theorem tripolarUHPDrivingField_def (d : ℝ) :
    tripolarUHPDrivingField d = fun aTilde : ℝ ↦ -(π ^ 2 / 8) * d * aTilde := by
  rfl

@[simp]
theorem tripolarUHPDrivingField_apply (d aTilde : ℝ) :
    tripolarUHPDrivingField d aTilde = -(π ^ 2 / 8) * d * aTilde := by
  rfl

/-- Channel-plane tripolar Loewner vector field
`(π / 2) d cos((π / 2) g) / (sin((π / 2) g) - sin((π / 2) a))`. -/
noncomputable def tripolarChannelFingerField (d a : ℝ) (g : ℂ) : ℂ :=
  ((π / 2 * d : ℝ) : ℂ) *
    (cos ((π / 2 : ℂ) * g) /
      (sin ((π / 2 : ℂ) * g) - (Real.sin (π / 2 * a) : ℂ)))

theorem tripolarChannelFingerField_def (d a : ℝ) :
    tripolarChannelFingerField d a = fun g : ℂ ↦
      ((π / 2 * d : ℝ) : ℂ) *
        (cos ((π / 2 : ℂ) * g) /
          (sin ((π / 2 : ℂ) * g) - (Real.sin (π / 2 * a) : ℂ))) := by
  rfl

@[simp]
theorem tripolarChannelFingerField_apply (d a : ℝ) (g : ℂ) :
    tripolarChannelFingerField d a g =
      ((π / 2 * d : ℝ) : ℂ) *
        (cos ((π / 2 : ℂ) * g) /
          (sin ((π / 2 : ℂ) * g) - (Real.sin (π / 2 * a) : ℂ))) := by
  rfl

/-- Channel-plane single-finger driving velocity `-(π / 4) d tan((π / 2) a)`. -/
noncomputable def tripolarChannelDrivingField (d a : ℝ) : ℝ :=
  -(π / 4) * d * Real.tan (π / 2 * a)

theorem tripolarChannelDrivingField_def (d : ℝ) :
    tripolarChannelDrivingField d = fun a : ℝ ↦ -(π / 4) * d * Real.tan (π / 2 * a) := by
  rfl

@[simp]
theorem tripolarChannelDrivingField_apply (d a : ℝ) :
    tripolarChannelDrivingField d a = -(π / 4) * d * Real.tan (π / 2 * a) := by
  rfl

/-- Upper-half-plane multifinger tripolar Loewner vector field
`(π² / 4) (1 - w²) ∑ i, d_i / (w - ã_i)`. -/
noncomputable def tripolarUHPMultiFingerField {n : ℕ} (d aTilde : Fin n → ℝ) (w : ℂ) : ℂ :=
  ((π ^ 2 / 4 : ℝ) : ℂ) * (1 - w ^ 2) *
    ∑ i : Fin n, (d i : ℂ) / (w - (aTilde i : ℂ))

theorem tripolarUHPMultiFingerField_def {n : ℕ} (d aTilde : Fin n → ℝ) :
    tripolarUHPMultiFingerField d aTilde = fun w : ℂ ↦
      ((π ^ 2 / 4 : ℝ) : ℂ) * (1 - w ^ 2) *
        ∑ i : Fin n, (d i : ℂ) / (w - (aTilde i : ℂ)) := by
  rfl

@[simp]
theorem tripolarUHPMultiFingerField_apply {n : ℕ} (d aTilde : Fin n → ℝ) (w : ℂ) :
    tripolarUHPMultiFingerField d aTilde w =
      ((π ^ 2 / 4 : ℝ) : ℂ) * (1 - w ^ 2) *
        ∑ i : Fin n, (d i : ℂ) / (w - (aTilde i : ℂ)) := by
  rfl

/-- Mathematically consistent multifinger driving velocity in the upper half-plane, where the
interaction drift induced by the `j`-th slit carries weight `d j`:
`-(π² / 8) d_i ã_i + (π² / 4) (1 - ã_i²) ∑_{j ≠ i} d_j / (ã_i - ã_j)`. -/
noncomputable def tripolarUHPMultiDrivingField {n : ℕ} (d aTilde : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(π ^ 2 / 8) * d i * aTilde i +
    (π ^ 2 / 4) * (1 - aTilde i ^ 2) *
      ∑ j ∈ Finset.univ.erase i, d j / (aTilde i - aTilde j)

theorem tripolarUHPMultiDrivingField_def {n : ℕ} (d aTilde : Fin n → ℝ) :
    tripolarUHPMultiDrivingField d aTilde = fun i : Fin n ↦
      -(π ^ 2 / 8) * d i * aTilde i +
        (π ^ 2 / 4) * (1 - aTilde i ^ 2) *
          ∑ j ∈ Finset.univ.erase i, d j / (aTilde i - aTilde j) := by
  rfl

@[simp]
theorem tripolarUHPMultiDrivingField_apply {n : ℕ} (d aTilde : Fin n → ℝ) (i : Fin n) :
    tripolarUHPMultiDrivingField d aTilde i =
      -(π ^ 2 / 8) * d i * aTilde i +
        (π ^ 2 / 4) * (1 - aTilde i ^ 2) *
          ∑ j ∈ Finset.univ.erase i, d j / (aTilde i - aTilde j) := by
  rfl

/-- Verbatim printed multifinger driving expression from Eq. (14) (`preprint_pre.tex:170`) with
numerator `d i` inside `∑_{j ≠ i}`, retained for the formal comparison against the two-finger
system Eqs. (15)–(16). -/
noncomputable def tripolarUHPMultiDrivingFieldPrinted {n : ℕ} (d aTilde : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  -(π ^ 2 / 8) * d i * aTilde i +
    (π ^ 2 / 4) * (1 - aTilde i ^ 2) *
      ∑ j ∈ Finset.univ.erase i, d i / (aTilde i - aTilde j)

@[simp]
theorem tripolarUHPMultiDrivingFieldPrinted_apply {n : ℕ} (d aTilde : Fin n → ℝ) (i : Fin n) :
    tripolarUHPMultiDrivingFieldPrinted d aTilde i =
      -(π ^ 2 / 8) * d i * aTilde i +
        (π ^ 2 / 4) * (1 - aTilde i ^ 2) *
          ∑ j ∈ Finset.univ.erase i, d i / (aTilde i - aTilde j) := by
  rfl

/-- Continuous tripolar Loewner chain vector field `(1 - w²) ∫ x in (-1)..1, ρ(x) / (w - x)` driven
by a singularity density `ρ : ℝ → ℝ` on `[-1, 1]`. -/
noncomputable def tripolarLoewnerChainField (ρ : ℝ → ℝ) (w : ℂ) : ℂ :=
  (1 - w ^ 2) * ∫ x in (-1 : ℝ)..1, (ρ x : ℂ) / (w - (x : ℂ))

theorem tripolarLoewnerChainField_def (ρ : ℝ → ℝ) :
    tripolarLoewnerChainField ρ = fun w : ℂ ↦
      (1 - w ^ 2) * ∫ x in (-1 : ℝ)..1, (ρ x : ℂ) / (w - (x : ℂ)) := by
  rfl

@[simp]
theorem tripolarLoewnerChainField_apply (ρ : ℝ → ℝ) (w : ℂ) :
    tripolarLoewnerChainField ρ w =
      (1 - w ^ 2) * ∫ x in (-1 : ℝ)..1, (ρ x : ℂ) / (w - (x : ℂ)) := by
  rfl

/-! ### Section 3: Exact Two-Finger Definitions -/

/-- First driving ODE right-hand side `-(π² / 8) (d₁ ã₁ - 2 d₂ (1 - ã₁²) / (ã₁ - ã₂))` for two
growing fingers. -/
noncomputable def twoFingerDrivingField1 (d1 d2 a1 a2 : ℝ) : ℝ :=
  -(π ^ 2 / 8) * (d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2))

@[simp]
theorem twoFingerDrivingField1_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingField1 d1 d2 a1 a2 =
      -(π ^ 2 / 8) * (d1 * a1 - 2 * d2 * (1 - a1 ^ 2) / (a1 - a2)) := by
  rfl

/-- Second driving ODE right-hand side `-(π² / 8) (d₂ ã₂ - 2 d₁ (1 - ã₂²) / (ã₂ - ã₁))` for two
growing fingers. -/
noncomputable def twoFingerDrivingField2 (d1 d2 a1 a2 : ℝ) : ℝ :=
  -(π ^ 2 / 8) * (d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1))

@[simp]
theorem twoFingerDrivingField2_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerDrivingField2 d1 d2 a1 a2 =
      -(π ^ 2 / 8) * (d2 * a2 - 2 * d1 * (1 - a2 ^ 2) / (a2 - a1)) := by
  rfl

/-- Stationary left driving point `ã₁⁰ = -√(2 d₂² (1 + d₁) / (1 + d₂))`. -/
noncomputable def twoFingerStationaryLeft (d1 d2 : ℝ) : ℝ :=
  -Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2))

@[simp]
theorem twoFingerStationaryLeft_apply (d1 d2 : ℝ) :
    twoFingerStationaryLeft d1 d2 = -Real.sqrt (2 * d2 ^ 2 * (1 + d1) / (1 + d2)) := by
  rfl

/-- Stationary right driving point `ã₂⁰ = √(2 d₁² (1 + d₂) / (1 + d₁))`. -/
noncomputable def twoFingerStationaryRight (d1 d2 : ℝ) : ℝ :=
  Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1))

@[simp]
theorem twoFingerStationaryRight_apply (d1 d2 : ℝ) :
    twoFingerStationaryRight d1 d2 = Real.sqrt (2 * d1 ^ 2 * (1 + d2) / (1 + d1)) := by
  rfl

/-- Critical zero `c = d₁ ã₂ + d₂ ã₁` of the two-finger Loewner numerator. -/
def twoFingerZeroPoint (d1 d2 a1 a2 : ℝ) : ℝ :=
  d1 * a2 + d2 * a1

@[simp]
theorem twoFingerZeroPoint_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerZeroPoint d1 d2 a1 a2 = d1 * a2 + d2 * a1 := by
  rfl

/-- Combined rational two-finger Loewner vector field
`(π² / 4) (1 - w²) (w - (d₁ ã₂ + d₂ ã₁)) / ((w - ã₁) (w - ã₂))`. -/
noncomputable def twoFingerLoewnerField (d1 d2 a1 a2 : ℝ) (w : ℂ) : ℂ :=
  ((π ^ 2 / 4 : ℝ) : ℂ) *
    ((1 - w ^ 2) * (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
      ((w - (a1 : ℂ)) * (w - (a2 : ℂ))))

@[simp]
theorem twoFingerLoewnerField_apply (d1 d2 a1 a2 : ℝ) (w : ℂ) :
    twoFingerLoewnerField d1 d2 a1 a2 w =
      ((π ^ 2 / 4 : ℝ) : ℂ) *
        ((1 - w ^ 2) * (w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          ((w - (a1 : ℂ)) * (w - (a2 : ℂ)))) := by
  rfl

/-- First partial-fraction exponent `α₁ = (1 + ã₁)(1 + ã₂) / (1 + (d₂ ã₁ + d₁ ã₂))`. -/
noncomputable def twoFingerAlpha1 (d1 d2 a1 a2 : ℝ) : ℝ :=
  (1 + a1) * (1 + a2) / (1 + twoFingerZeroPoint d1 d2 a1 a2)

@[simp]
theorem twoFingerAlpha1_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerAlpha1 d1 d2 a1 a2 =
      (1 + a1) * (1 + a2) / (1 + twoFingerZeroPoint d1 d2 a1 a2) := by
  rfl

/-- Second partial-fraction exponent `α₂ = (1 - ã₁)(1 - ã₂) / (1 - (d₂ ã₁ + d₁ ã₂))`. -/
noncomputable def twoFingerAlpha2 (d1 d2 a1 a2 : ℝ) : ℝ :=
  (1 - a1) * (1 - a2) / (1 - twoFingerZeroPoint d1 d2 a1 a2)

@[simp]
theorem twoFingerAlpha2_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerAlpha2 d1 d2 a1 a2 =
      (1 - a1) * (1 - a2) / (1 - twoFingerZeroPoint d1 d2 a1 a2) := by
  rfl

/-- Third partial-fraction exponent `α₃ = 2 - α₁ - α₂`. -/
noncomputable def twoFingerAlpha3 (d1 d2 a1 a2 : ℝ) : ℝ :=
  2 - twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2

@[simp]
theorem twoFingerAlpha3_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerAlpha3 d1 d2 a1 a2 =
      2 - twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2 := by
  rfl

/-- Implicit integral-of-motion product
`((w + 1)/(z + 1))^α₁ * ((w - 1)/(z - 1))^α₂ * ((w - c)/(z - c))^α₃` for the two-finger Loewner
flow. -/
noncomputable def twoFingerImplicitLHS (d1 d2 a1 a2 : ℝ) (z w : ℂ) : ℂ :=
  ((w + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
    ((w - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) *
    ((w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
      (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ)

theorem twoFingerImplicitLHS_def (d1 d2 a1 a2 : ℝ) :
    twoFingerImplicitLHS d1 d2 a1 a2 = fun z w : ℂ ↦
      ((w + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
        ((w - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) *
        ((w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) := by
  rfl

@[simp]
theorem twoFingerImplicitLHS_apply (d1 d2 a1 a2 : ℝ) (z w : ℂ) :
    twoFingerImplicitLHS d1 d2 a1 a2 z w =
      ((w + 1) / (z + 1)) ^ (twoFingerAlpha1 d1 d2 a1 a2 : ℂ) *
        ((w - 1) / (z - 1)) ^ (twoFingerAlpha2 d1 d2 a1 a2 : ℂ) *
        ((w - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ)) /
          (z - (twoFingerZeroPoint d1 d2 a1 a2 : ℂ))) ^ (twoFingerAlpha3 d1 d2 a1 a2 : ℂ) := by
  rfl

/-- Asymptotic horizontal coordinate `x₁ = (α₁ - α₂ - α₃) / 2` of the left finger. -/
noncomputable def twoFingerAsymptoticX1 (d1 d2 a1 a2 : ℝ) : ℝ :=
  (twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2 -
    twoFingerAlpha3 d1 d2 a1 a2) / 2

@[simp]
theorem twoFingerAsymptoticX1_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerAsymptoticX1 d1 d2 a1 a2 =
      (twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2 -
        twoFingerAlpha3 d1 d2 a1 a2) / 2 := by
  rfl

/-- Asymptotic horizontal coordinate `x₂ = (α₁ - α₂ + α₃) / 2` of the right finger. -/
noncomputable def twoFingerAsymptoticX2 (d1 d2 a1 a2 : ℝ) : ℝ :=
  (twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2 +
    twoFingerAlpha3 d1 d2 a1 a2) / 2

@[simp]
theorem twoFingerAsymptoticX2_apply (d1 d2 a1 a2 : ℝ) :
    twoFingerAsymptoticX2 d1 d2 a1 a2 =
      (twoFingerAlpha1 d1 d2 a1 a2 - twoFingerAlpha2 d1 d2 a1 a2 +
        twoFingerAlpha3 d1 d2 a1 a2) / 2 := by
  rfl

/-! ### Section 4: Generalized Interface Loewner Evolution Definitions -/

/-- Polygonal vertex angle sum rules `∑ i, α_i = 0` and `∑ i, a_i α_i = 0` (identical predicate
used for growth factors `d_i = lim (α_i / τ)`). -/
def SatisfiesLinearMomentSumRules {N : ℕ} (a w : Fin N → ℝ) : Prop :=
  (∑ i : Fin N, w i = 0) ∧ (∑ i : Fin N, a i * w i = 0)

@[simp]
theorem satisfiesLinearMomentSumRules_iff {N : ℕ} (a w : Fin N → ℝ) :
    SatisfiesLinearMomentSumRules a w ↔
      (∑ i : Fin N, w i = 0) ∧ (∑ i : Fin N, a i * w i = 0) := by
  rfl

/-- First-order transformed polygonal vertex height `h̃_i = (π / 2) cos((π / 2) a_i) h_i` in the
upper half-plane. -/
noncomputable def transformedVertexHeight (a h : ℝ) : ℝ :=
  π / 2 * Real.cos (π / 2 * a) * h

@[simp]
theorem transformedVertexHeight_apply (a h : ℝ) :
    transformedVertexHeight a h = π / 2 * Real.cos (π / 2 * a) * h := by
  rfl

/-- Tripolar affine normalization `(2 φ(ζ) - (φ(1) + φ(-1))) / (φ(1) - φ(-1))` fixing `-1` and `1`
for any primitive `φ : ℂ → ℂ`. -/
noncomputable def tripolarNormalizedMap (φ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (2 * φ ζ - (φ 1 + φ (-1))) / (φ 1 - φ (-1))

theorem tripolarNormalizedMap_def (φ : ℂ → ℂ) :
    tripolarNormalizedMap φ = fun ζ : ℂ ↦ (2 * φ ζ - (φ 1 + φ (-1))) / (φ 1 - φ (-1)) := by
  rfl

@[simp]
theorem tripolarNormalizedMap_apply (φ : ℂ → ℂ) (ζ : ℂ) :
    tripolarNormalizedMap φ ζ = (2 * φ ζ - (φ 1 + φ (-1))) / (φ 1 - φ (-1)) := by
  rfl

/-- First-order small-angle Schwarz-Christoffel primitive
`φ(ζ) = ζ - ∑ i, α̃_i (ζ - ã_i) log(ζ - ã_i)`. -/
noncomputable def firstOrderSCPrimitive {N : ℕ} (aTilde alphaTilde : Fin N → ℝ) (ζ : ℂ) : ℂ :=
  ζ - ∑ i : Fin N, (alphaTilde i : ℂ) * (ζ - (aTilde i : ℂ)) * log (ζ - (aTilde i : ℂ))

theorem firstOrderSCPrimitive_def {N : ℕ} (aTilde alphaTilde : Fin N → ℝ) :
    firstOrderSCPrimitive aTilde alphaTilde = fun ζ : ℂ ↦
      ζ - ∑ i : Fin N, (alphaTilde i : ℂ) * (ζ - (aTilde i : ℂ)) * log (ζ - (aTilde i : ℂ)) := by
  rfl

@[simp]
theorem firstOrderSCPrimitive_apply {N : ℕ} (aTilde alphaTilde : Fin N → ℝ) (ζ : ℂ) :
    firstOrderSCPrimitive aTilde alphaTilde ζ =
      ζ - ∑ i : Fin N, (alphaTilde i : ℂ) * (ζ - (aTilde i : ℂ)) * log (ζ - (aTilde i : ℂ)) := by
  rfl

/-- Coefficient `A_i = ((1 + ã_i) ln(1 + ã_i) + (1 - ã_i) ln(1 - ã_i)) / 2` in the generalized
tripolar interface Loewner equation. -/
noncomputable def interfaceCoeffA (aTilde : ℝ) : ℝ :=
  ((1 + aTilde) * Real.log (1 + aTilde) + (1 - aTilde) * Real.log (1 - aTilde)) / 2

@[simp]
theorem interfaceCoeffA_apply (aTilde : ℝ) :
    interfaceCoeffA aTilde =
      ((1 + aTilde) * Real.log (1 + aTilde) + (1 - aTilde) * Real.log (1 - aTilde)) / 2 := by
  rfl

/-- Coefficient `B_i = ((1 + ã_i) ln(1 + ã_i) - (1 - ã_i) ln(1 - ã_i)) / 2` in the generalized
tripolar interface Loewner equation. -/
noncomputable def interfaceCoeffB (aTilde : ℝ) : ℝ :=
  ((1 + aTilde) * Real.log (1 + aTilde) - (1 - aTilde) * Real.log (1 - aTilde)) / 2

@[simp]
theorem interfaceCoeffB_apply (aTilde : ℝ) :
    interfaceCoeffB aTilde =
      ((1 + aTilde) * Real.log (1 + aTilde) - (1 - aTilde) * Real.log (1 - aTilde)) / 2 := by
  rfl

/-- Generalized tripolar Loewner vector field for interfaces in the upper half-plane:
`∑ i, d̃_i ((w - ã_i) log(w - ã_i) - A(ã_i) w + B(ã_i))`. -/
noncomputable def interfaceLoewnerField {N : ℕ} (aTilde dTilde : Fin N → ℝ) (w : ℂ) : ℂ :=
  ∑ i : Fin N, (dTilde i : ℂ) *
    ((w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) -
      (interfaceCoeffA (aTilde i) : ℂ) * w + (interfaceCoeffB (aTilde i) : ℂ))

theorem interfaceLoewnerField_def {N : ℕ} (aTilde dTilde : Fin N → ℝ) :
    interfaceLoewnerField aTilde dTilde = fun w : ℂ ↦
      ∑ i : Fin N, (dTilde i : ℂ) *
        ((w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) -
          (interfaceCoeffA (aTilde i) : ℂ) * w + (interfaceCoeffB (aTilde i) : ℂ)) := by
  rfl

@[simp]
theorem interfaceLoewnerField_apply {N : ℕ} (aTilde dTilde : Fin N → ℝ) (w : ℂ) :
    interfaceLoewnerField aTilde dTilde w =
      ∑ i : Fin N, (dTilde i : ℂ) *
        ((w - (aTilde i : ℂ)) * log (w - (aTilde i : ℂ)) -
          (interfaceCoeffA (aTilde i) : ℂ) * w + (interfaceCoeffB (aTilde i) : ℂ)) := by
  rfl

/-- Generalized driving velocity for interface vertices `ã_i`:
`∑ j, d̃_j ((ã_i - ã_j) ln |ã_i - ã_j| - A(ã_j) ã_i + B(ã_j))` (where the self-term `j = i`
vanishes continuously because `(x - x) ln |x - x| = 0`). -/
noncomputable def interfaceDrivingField {N : ℕ} (aTilde dTilde : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, dTilde j *
    ((aTilde i - aTilde j) * Real.log |aTilde i - aTilde j| -
      interfaceCoeffA (aTilde j) * aTilde i + interfaceCoeffB (aTilde j))

theorem interfaceDrivingField_def {N : ℕ} (aTilde dTilde : Fin N → ℝ) :
    interfaceDrivingField aTilde dTilde = fun i : Fin N ↦
      ∑ j : Fin N, dTilde j *
        ((aTilde i - aTilde j) * Real.log |aTilde i - aTilde j| -
          interfaceCoeffA (aTilde j) * aTilde i + interfaceCoeffB (aTilde j)) := by
  rfl

@[simp]
theorem interfaceDrivingField_apply {N : ℕ} (aTilde dTilde : Fin N → ℝ) (i : Fin N) :
    interfaceDrivingField aTilde dTilde i =
      ∑ j : Fin N, dTilde j *
        ((aTilde i - aTilde j) * Real.log |aTilde i - aTilde j| -
          interfaceCoeffA (aTilde j) * aTilde i + interfaceCoeffB (aTilde j)) := by
  rfl

/-- Scaled transformed vertex height coefficient
`C_i = (π / 2) cos((π / 2) a_i) ∑_{k < i} d_k (a_i - a_k)` (matching equation `\label{eq:Ci}`,
where `j = 1, ..., i - 1` reindexes `k = i - j`). -/
noncomputable def channelVertexHeightCoeff {N : ℕ} (a d : Fin N → ℝ) (i : Fin N) : ℝ :=
  π / 2 * Real.cos (π / 2 * a i) *
    ∑ k ∈ Finset.univ.filter (· < i), d k * (a i - a k)

@[simp]
theorem channelVertexHeightCoeff_apply {N : ℕ} (a d : Fin N → ℝ) (i : Fin N) :
    channelVertexHeightCoeff a d i =
      π / 2 * Real.cos (π / 2 * a i) *
        ∑ k ∈ Finset.univ.filter (· < i), d k * (a i - a k) := by
  rfl

/-- Transformed growth factor `d̃_i` at an interior vertex `i` (`0 < i` and `i + 1 < N` in
0-indexed `Fin (M + 2)`):
`(C_{i+1} - C_i) / (ã_{i+1} - ã_i) + (C_{i-1} - C_i) / (ã_i - ã_{i-1})`. -/
noncomputable def transformedInteriorGrowthFactor {M : ℕ} (a d : Fin (M + 2) → ℝ)
    (k : Fin M) : ℝ :=
  let C := channelVertexHeightCoeff a d
  let aT := fun j : Fin (M + 2) ↦ transformedDrivingPoint (a j)
  let iPrev : Fin (M + 2) := k.castSucc.castSucc
  let iCur : Fin (M + 2) := k.castSucc.succ
  let iNext : Fin (M + 2) := k.succ.succ
  (C iNext - C iCur) / (aT iNext - aT iCur) +
    (C iPrev - C iCur) / (aT iCur - aT iPrev)

@[simp]
theorem transformedInteriorGrowthFactor_apply {M : ℕ} (a d : Fin (M + 2) → ℝ) (k : Fin M) :
    transformedInteriorGrowthFactor a d k =
      (channelVertexHeightCoeff a d k.succ.succ -
          channelVertexHeightCoeff a d k.castSucc.succ) /
        (transformedDrivingPoint (a k.succ.succ) -
          transformedDrivingPoint (a k.castSucc.succ)) +
      (channelVertexHeightCoeff a d k.castSucc.castSucc -
          channelVertexHeightCoeff a d k.castSucc.succ) /
        (transformedDrivingPoint (a k.castSucc.succ) -
          transformedDrivingPoint (a k.castSucc.castSucc)) := by
  rfl

/-- Complete vector of transformed polygonal growth factors `d̃ : Fin (M + 2) → ℝ`, extending the
interior formula `(C_{i+1} - C_i)/(ã_{i+1} - ã_i) + (C_{i-1} - C_i)/(ã_i - ã_{i-1})` by the
flat real-axis slopes outside `[ã_0, ã_{M+1}]`. -/
noncomputable def transformedGrowthFactorVec {M : ℕ} (a d : Fin (M + 2) → ℝ)
    (i : Fin (M + 2)) : ℝ :=
  let C := channelVertexHeightCoeff a d
  let aT := fun j : Fin (M + 2) ↦ transformedDrivingPoint (a j)
  (if hR : i.val + 1 < M + 2 then
      let iNext : Fin (M + 2) := ⟨i.val + 1, hR⟩
      (C iNext - C i) / (aT iNext - aT i)
    else 0) +
  (if hL : 0 < i.val then
      let iPrev : Fin (M + 2) := ⟨i.val - 1, by omega⟩
      (C iPrev - C i) / (aT i - aT iPrev)
    else 0)

@[simp]
theorem transformedGrowthFactorVec_apply {M : ℕ} (a d : Fin (M + 2) → ℝ)
    (i : Fin (M + 2)) :
    transformedGrowthFactorVec a d i =
      (if hR : i.val + 1 < M + 2 then
          (channelVertexHeightCoeff a d ⟨i.val + 1, hR⟩ - channelVertexHeightCoeff a d i) /
            (transformedDrivingPoint (a ⟨i.val + 1, hR⟩) - transformedDrivingPoint (a i))
        else 0) +
      (if hL : 0 < i.val then
          (channelVertexHeightCoeff a d ⟨i.val - 1, by omega⟩ - channelVertexHeightCoeff a d i) /
            (transformedDrivingPoint (a i) -
              transformedDrivingPoint (a ⟨i.val - 1, by omega⟩))
        else 0) := by
  rfl

/-- Symmetric single-tip coefficient
`A_s(ã) = (1 + ã) ln(1 + ã) + (1 - ã) ln(1 - ã) = 2 A(ã)`. -/
noncomputable def symmetricInterfaceCoeffA (aTilde : ℝ) : ℝ :=
  (1 + aTilde) * Real.log (1 + aTilde) + (1 - aTilde) * Real.log (1 - aTilde)

@[simp]
theorem symmetricInterfaceCoeffA_apply (aTilde : ℝ) :
    symmetricInterfaceCoeffA aTilde =
      (1 + aTilde) * Real.log (1 + aTilde) + (1 - aTilde) * Real.log (1 - aTilde) := by
  rfl

/-- Symmetric single-tip Loewner vector field
`(d̃ / 2) ((w + ã) log(w + ã) + (w - ã) log(w - ã) - 2 w log w - A_s(ã) w)`. -/
noncomputable def symmetricSingleTipLoewnerField (dTilde aTilde : ℝ) (w : ℂ) : ℂ :=
  ((dTilde / 2 : ℝ) : ℂ) *
    ((w + (aTilde : ℂ)) * log (w + (aTilde : ℂ)) +
      (w - (aTilde : ℂ)) * log (w - (aTilde : ℂ)) -
      2 * w * log w - (symmetricInterfaceCoeffA aTilde : ℂ) * w)

@[simp]
theorem symmetricSingleTipLoewnerField_apply (dTilde aTilde : ℝ) (w : ℂ) :
    symmetricSingleTipLoewnerField dTilde aTilde w =
      ((dTilde / 2 : ℝ) : ℂ) *
        ((w + (aTilde : ℂ)) * log (w + (aTilde : ℂ)) +
          (w - (aTilde : ℂ)) * log (w - (aTilde : ℂ)) -
          2 * w * log w - (symmetricInterfaceCoeffA aTilde : ℂ) * w) := by
  rfl

/-- Printed symmetric single-tip driving expression `d̃ (2 ln 2 - A_s(ã)) ã` from Eq. (45)
(contrasted in `InterfaceExamples.lean` and `README.md` `## Formalization Notes` with the exact
factor `1 / 2` from Eq. (38), namely `(d̃ / 2) (2 ln 2 - A_s(ã)) ã`). -/
noncomputable def symmetricSingleTipDrivingFieldPrinted (dTilde aTilde : ℝ) : ℝ :=
  dTilde * (2 * Real.log 2 - symmetricInterfaceCoeffA aTilde) * aTilde

@[simp]
theorem symmetricSingleTipDrivingFieldPrinted_apply (dTilde aTilde : ℝ) :
    symmetricSingleTipDrivingFieldPrinted dTilde aTilde =
      dTilde * (2 * Real.log 2 - symmetricInterfaceCoeffA aTilde) * aTilde := by
  rfl

/-- Exact symmetric single-tip driving velocity `(d̃ / 2) (2 ln 2 - A_s(ã)) ã` obtained by
specializing Eq. (38) at `(ã₁, ã₂, ã₃) = (-ã, 0, ã)` and
`(d̃₁, d̃₂, d̃₃) = (d̃ / 2, -d̃, d̃ / 2)`. -/
noncomputable def symmetricSingleTipDrivingField (dTilde aTilde : ℝ) : ℝ :=
  (dTilde / 2) * (2 * Real.log 2 - symmetricInterfaceCoeffA aTilde) * aTilde

@[simp]
theorem symmetricSingleTipDrivingField_apply (dTilde aTilde : ℝ) :
    symmetricSingleTipDrivingField dTilde aTilde =
      (dTilde / 2) * (2 * Real.log 2 - symmetricInterfaceCoeffA aTilde) * aTilde := by
  rfl

/-- Exact transformed tip growth factor `|d̃₂| = (π a / 2) / sin(π a / 2)` produced by Eqs. (39)
and (40) for a symmetric single-tip interface with `d₂ = -1`. -/
noncomputable def symmetricSingleTipGrowthFactorActual (a : ℝ) : ℝ :=
  (π / 2 * a) / Real.sin (π / 2 * a)

@[simp]
theorem symmetricSingleTipGrowthFactorActual_apply (a : ℝ) :
    symmetricSingleTipGrowthFactorActual a = (π / 2 * a) / Real.sin (π / 2 * a) := by
  rfl

/-- Printed formula `(π / 2) tan((π / 2) a)` in Eq. (46) (`preprint_pre.tex:452-454`), retained
to prove its algebraic trig identity `(π / 2) ã / √(1 - ã²)` and contrast it with Eq. (39). -/
noncomputable def symmetricSingleTipGrowthFactorPrinted (a : ℝ) : ℝ :=
  π / 2 * Real.tan (π / 2 * a)

@[simp]
theorem symmetricSingleTipGrowthFactorPrinted_apply (a : ℝ) :
    symmetricSingleTipGrowthFactorPrinted a = π / 2 * Real.tan (π / 2 * a) := by
  rfl

end Papers.arxiv_1107_1915
