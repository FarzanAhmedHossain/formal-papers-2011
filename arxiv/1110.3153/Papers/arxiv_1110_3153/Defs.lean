module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer M. Ikhdair, "Approximated l-states
   of the Manning-Rosen potential by Nikiforov-Uvarov method", arXiv:1110.3153 (v1),
   https://arxiv.org/abs/1110.3153v1, DOI: https://doi.org/10.5402/2012/201525. Original paper
   copyright (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PowerLawAnsatz
public import PaperLib.Analysis.ODE.NikiforovUvarov
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Definitions for the Manning–Rosen Potential and Nikiforov–Uvarov Bound States

Core definitions and definitional/`simp` APIs for Sameer M. Ikhdair,
"Approximated $l$-states of the Manning-Rosen potential by Nikiforov-Uvarov method"
(`arXiv:1110.3153v1`), inside `namespace Papers.arxiv_1110_3153`.

All upstream canonical mathematical objects are reused directly:
* `NikiforovUvarov.generalizedHypergeomOp`, `NikiforovUvarov.hypergeomOp`,
  `NikiforovUvarov.pearsonWeight`, `NikiforovUvarov.canonicalSol`, `NikiforovUvarov.expCoord`,
  and `NikiforovUvarov.radialCanonicalSol` from `PaperLib.Analysis.ODE.NikiforovUvarov`.
* `Polynomial.jacobiPoly` from `PaperLib.Analysis.OrthogonalPolynomials.Jacobi`.
* `Polynomial.genLaguerre` from `PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`.
* `Real.hulthenVar` and `Real.expAnsatzBasis` from
  `PaperLib.Analysis.Asymptotics.PowerLawAnsatz`.

## Main declarations

* Potential & critical quantities: `manningRosenPotential`, `manningRosenPotentialCD`,
  `manningRosenCriticalPoint`, `manningRosenMinValue`, `manningRosenSecondDeriv`,
  `manningRosenSecondDerivLit`.
* Radial Schrödinger ODE & Greene–Aldrich approximation: `greeneAldrichInvSq`,
  `radialSchrodingerOp`, `approxRadialSchrodingerOp`, `transformedRadialOp`.
* Nikiforov–Uvarov polynomials, spectrum & wavefunctions: `nuSigmaPoly`, `nuTauTildePoly`,
  `nuSigmaTildePoly`, `nuParamA`, `nuLambda`, `nuPiPoly`, `nuTauPoly`, `nuEnergyParam`,
  `nuEnergyParamLit`, `energyLevel`, `criticalCoupling`, `nuZSol`, `radialWavefunction`.
* Normalization: `normIntegralCore`, `normIntegralSum`, `normIntegralSumLit`, `normConst`.
* Hulthén & Coulomb reductions: `hulthenPotential`, `hulthenEnergy`, `hulthenEnergyPhys`,
  `hulthenEpsilonPhys`, `coulombPotential`, `bohrRadius`, `rydbergEnergy`,
  `coulombWavefunction`, `coulombWavefunctionLit`.

## Source correspondence

* `mr-rev.tex` (`arXiv:1110.3153v1`):
  Eqs. (1)–(3), (12)–(33), (45)–(54), and unnumbered Coulomb limit formula.

## Formalization notes

See `Papers/arxiv_1110_3153/README.md` (`## Formalization Notes`) for compiled-source discrepancies
and repairs; `*Lit` definitions capture literal un-repaired source formulas for counterexamples
proved under standard Lean axioms.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Nat

namespace Papers.arxiv_1110_3153

section PotentialDefs

/-- The Manning–Rosen potential `V(r)` with physical constants `hbar`, `μ`, screening range `b`,
dimensionless parameters `α`, `A`, and radial coordinate `r`. -/
def manningRosenPotential (hbar μ b α A r : ℝ) : ℝ :=
  (hbar ^ 2 / (2 * μ * b ^ 2)) *
    (α * (α - 1) * Real.exp (-2 * r / b) / (1 - Real.exp (-r / b)) ^ 2 -
      A * Real.exp (-r / b) / (1 - Real.exp (-r / b)))

/-- Definitional expansion of `manningRosenPotential`. -/
theorem manningRosenPotential_def (hbar μ b α A r : ℝ) :
    manningRosenPotential hbar μ b α A r =
      (hbar ^ 2 / (2 * μ * b ^ 2)) *
        (α * (α - 1) * Real.exp (-2 * r / b) / (1 - Real.exp (-r / b)) ^ 2 -
          A * Real.exp (-r / b) / (1 - Real.exp (-r / b))) :=
  by rfl

/-- Alternative exponential form `-(C e^{-r/b} + D e^{-2r/b}) / (1 - e^{-r/b})^2` omitting the
physical prefactor `hbar^2 / (2 μ b^2)`. -/
def manningRosenPotentialCD (b C D r : ℝ) : ℝ :=
  -(C * Real.exp (-r / b) + D * Real.exp (-2 * r / b)) / (1 - Real.exp (-r / b)) ^ 2

/-- Definitional expansion of `manningRosenPotentialCD`. -/
theorem manningRosenPotentialCD_def (b C D r : ℝ) :
    manningRosenPotentialCD b C D r =
      -(C * Real.exp (-r / b) + D * Real.exp (-2 * r / b)) / (1 - Real.exp (-r / b)) ^ 2 :=
  by rfl

/-- Critical radial point `r₀ = b * log (1 + 2 α (α - 1) / A)` of the Manning–Rosen potential. -/
def manningRosenCriticalPoint (b α A : ℝ) : ℝ :=
  b * Real.log (1 + 2 * α * (α - 1) / A)

/-- Definitional expansion of `manningRosenCriticalPoint`. -/
theorem manningRosenCriticalPoint_def (b α A : ℝ) :
    manningRosenCriticalPoint b α A = b * Real.log (1 + 2 * α * (α - 1) / A) :=
  by rfl

/-- Exact critical value `V(r₀) = -hbar^2 A^2 / (8 μ b^2 α (α - 1))`. -/
def manningRosenMinValue (hbar μ b α A : ℝ) : ℝ :=
  -(hbar ^ 2 * A ^ 2 / (8 * μ * b ^ 2 * α * (α - 1)))

/-- Definitional expansion of `manningRosenMinValue`. -/
theorem manningRosenMinValue_def (hbar μ b α A : ℝ) :
    manningRosenMinValue hbar μ b α A = -(hbar ^ 2 * A ^ 2 / (8 * μ * b ^ 2 * α * (α - 1))) :=
  by rfl

/-- Exact second derivative of `manningRosenPotential` at `r₀`:
`hbar^2 A^2 (A + 2 α (α - 1))^2 / (16 μ b^4 α^3 (α - 1)^3)`. -/
def manningRosenSecondDeriv (hbar μ b α A : ℝ) : ℝ :=
  hbar ^ 2 * A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 / (16 * μ * b ^ 4 * α ^ 3 * (α - 1) ^ 3)

/-- Definitional expansion of `manningRosenSecondDeriv`. -/
theorem manningRosenSecondDeriv_def (hbar μ b α A : ℝ) :
    manningRosenSecondDeriv hbar μ b α A =
      hbar ^ 2 * A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 /
        (16 * μ * b ^ 4 * α ^ 3 * (α - 1) ^ 3) :=
  by rfl

/-- Unscaled second-derivative expression `A^2 (A + 2 α (α - 1))^2 / (8 b^4 α^3 (α - 1)^3)`
omitting the physical factor `hbar^2 / (2 μ)`. -/
def manningRosenSecondDerivLit (b α A : ℝ) : ℝ :=
  A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 / (8 * b ^ 4 * α ^ 3 * (α - 1) ^ 3)

/-- Definitional expansion of `manningRosenSecondDerivLit`. -/
theorem manningRosenSecondDerivLit_def (b α A : ℝ) :
    manningRosenSecondDerivLit b α A =
      A ^ 2 * (A + 2 * α * (α - 1)) ^ 2 / (8 * b ^ 4 * α ^ 3 * (α - 1) ^ 3) :=
  by rfl

end PotentialDefs

section SchrodingerDefs

/-- The Greene–Aldrich exponential centrifugal approximation `e^{-r/b} / (b^2 (1 - e^{-r/b})^2)`
replacing `1 / r^2`. -/
def greeneAldrichInvSq (b r : ℝ) : ℝ :=
  (1 / b ^ 2) * (Real.exp (-r / b) / (1 - Real.exp (-r / b)) ^ 2)

/-- Definitional expansion of `greeneAldrichInvSq`. -/
theorem greeneAldrichInvSq_def (b r : ℝ) :
    greeneAldrichInvSq b r = (1 / b ^ 2) * (Real.exp (-r / b) / (1 - Real.exp (-r / b)) ^ 2) :=
  by rfl

/-- Exact radial Schrödinger differential operator for the Manning–Rosen potential at angular
momentum `l` and energy `E`. -/
def radialSchrodingerOp (hbar μ b α A : ℝ) (l : ℕ) (E : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r +
    (2 * μ * (E - manningRosenPotential hbar μ b α A r) / hbar ^ 2 -
      (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * R r

/-- Definitional expansion of `radialSchrodingerOp`. -/
theorem radialSchrodingerOp_def (hbar μ b α A : ℝ) (l : ℕ) (E : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp hbar μ b α A l E R r =
      deriv (deriv R) r +
        (2 * μ * (E - manningRosenPotential hbar μ b α A r) / hbar ^ 2 -
          (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * R r :=
  by rfl

/-- Greene–Aldrich approximate radial Schrödinger differential operator with `1 / r^2` replaced by
`greeneAldrichInvSq b r`. -/
def approxRadialSchrodingerOp (hbar μ b α A : ℝ) (l : ℕ) (E : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r +
    (2 * μ * (E - manningRosenPotential hbar μ b α A r) / hbar ^ 2 -
      (l : ℝ) * ((l : ℝ) + 1) * greeneAldrichInvSq b r) * R r

/-- Definitional expansion of `approxRadialSchrodingerOp`. -/
theorem approxRadialSchrodingerOp_def (hbar μ b α A : ℝ) (l : ℕ) (E : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    approxRadialSchrodingerOp hbar μ b α A l E R r =
      deriv (deriv R) r +
        (2 * μ * (E - manningRosenPotential hbar μ b α A r) / hbar ^ 2 -
          (l : ℝ) * ((l : ℝ) + 1) * greeneAldrichInvSq b r) * R r :=
  by rfl

/-- Transformed differential operator on `(0, 1)` under `z = exp (-r / b)` and
`ε^2 = -2 μ b^2 E / hbar^2`. -/
def transformedRadialOp (A ε α : ℝ) (l : ℕ) (Y : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (deriv Y) z + ((1 - z) / (z * (1 - z))) * deriv Y z +
    (-ε ^ 2 + (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)) * z -
      (A + ε ^ 2 + α * (α - 1)) * z ^ 2) / (z * (1 - z)) ^ 2 * Y z

/-- Definitional expansion of `transformedRadialOp`. -/
theorem transformedRadialOp_def (A ε α : ℝ) (l : ℕ) (Y : ℝ → ℝ) (z : ℝ) :
    transformedRadialOp A ε α l Y z =
      deriv (deriv Y) z + ((1 - z) / (z * (1 - z))) * deriv Y z +
        (-ε ^ 2 + (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)) * z -
          (A + ε ^ 2 + α * (α - 1)) * z ^ 2) / (z * (1 - z)) ^ 2 * Y z :=
  by rfl

end SchrodingerDefs

section NikiforovUvarovDefs

/-- The quadratic coefficient polynomial `σ(X) = X - X^2` in the Manning–Rosen NU reduction. -/
def nuSigmaPoly : ℝ[X] := X - X ^ 2

/-- Definitional expansion of `nuSigmaPoly`. -/
theorem nuSigmaPoly_def : nuSigmaPoly = X - X ^ 2 := by rfl

@[simp]
theorem nuSigmaPoly_eval (z : ℝ) : nuSigmaPoly.eval z = z - z ^ 2 := by
  simp [nuSigmaPoly_def]

/-- The linear polynomial `τ̃(X) = 1 - X` in the Manning–Rosen NU reduction. -/
def nuTauTildePoly : ℝ[X] := 1 - X

/-- Definitional expansion of `nuTauTildePoly`. -/
theorem nuTauTildePoly_def : nuTauTildePoly = 1 - X := by rfl

@[simp]
theorem nuTauTildePoly_eval (z : ℝ) : nuTauTildePoly.eval z = 1 - z := by
  simp [nuTauTildePoly_def]

/-- The quadratic polynomial `σ̃(X)` in the Manning–Rosen NU reduction. -/
def nuSigmaTildePoly (A ε α : ℝ) (l : ℕ) : ℝ[X] :=
  -C (A + ε ^ 2 + α * (α - 1)) * X ^ 2 + C (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)) * X -
    C (ε ^ 2)

/-- Definitional expansion of `nuSigmaTildePoly`. -/
theorem nuSigmaTildePoly_def (A ε α : ℝ) (l : ℕ) :
    nuSigmaTildePoly A ε α l =
      -C (A + ε ^ 2 + α * (α - 1)) * X ^ 2 +
        C (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)) * X - C (ε ^ 2) :=
  by rfl

@[simp]
theorem nuSigmaTildePoly_eval (A ε α : ℝ) (l : ℕ) (z : ℝ) :
    (nuSigmaTildePoly A ε α l).eval z =
      -(A + ε ^ 2 + α * (α - 1)) * z ^ 2 +
        (A + 2 * ε ^ 2 - (l : ℝ) * ((l : ℝ) + 1)) * z - ε ^ 2 := by
  simp [nuSigmaTildePoly_def]

/-- Auxiliary parameter `a = √((1 - 2 α)^2 + 4 l (l + 1))`. -/
def nuParamA (α : ℝ) (l : ℕ) : ℝ :=
  Real.sqrt ((1 - 2 * α) ^ 2 + 4 * (l : ℝ) * ((l : ℝ) + 1))

/-- Definitional expansion of `nuParamA`. -/
theorem nuParamA_def (α : ℝ) (l : ℕ) :
    nuParamA α l = Real.sqrt ((1 - 2 * α) ^ 2 + 4 * (l : ℝ) * ((l : ℝ) + 1)) :=
  by rfl

/-- Effective angular momentum parameter `Λ = (-1 + a) / 2`. -/
def nuLambda (α : ℝ) (l : ℕ) : ℝ := (-1 + nuParamA α l) / 2

/-- Definitional expansion of `nuLambda`. -/
theorem nuLambda_def (α : ℝ) (l : ℕ) : nuLambda α l = (-1 + nuParamA α l) / 2 := by rfl

/-- Selected NU gauge polynomial `π(X) = -X / 2 + ε - (ε + a / 2) X`. -/
def nuPiPoly (ε α : ℝ) (l : ℕ) : ℝ[X] :=
  -C (1 / 2 : ℝ) * X + C ε - C (ε + nuParamA α l / 2) * X

/-- Definitional expansion of `nuPiPoly`. -/
theorem nuPiPoly_def (ε α : ℝ) (l : ℕ) :
    nuPiPoly ε α l = -C (1 / 2 : ℝ) * X + C ε - C (ε + nuParamA α l / 2) * X :=
  by rfl

@[simp]
theorem nuPiPoly_eval (ε α : ℝ) (l : ℕ) (z : ℝ) :
    (nuPiPoly ε α l).eval z = -z / 2 + ε - (ε + nuParamA α l / 2) * z := by
  simp only [nuPiPoly_def, eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X]
  ring

/-- Transformed first-order coefficient `τ(X) = (1 + 2 ε) - (2 + 2 ε + a) X`. -/
def nuTauPoly (ε α : ℝ) (l : ℕ) : ℝ[X] :=
  C (1 + 2 * ε) - C (2 + 2 * ε + nuParamA α l) * X

/-- Definitional expansion of `nuTauPoly`. -/
theorem nuTauPoly_def (ε α : ℝ) (l : ℕ) :
    nuTauPoly ε α l = C (1 + 2 * ε) - C (2 + 2 * ε + nuParamA α l) * X :=
  by rfl

@[simp]
theorem nuTauPoly_eval (ε α : ℝ) (l : ℕ) (z : ℝ) :
    (nuTauPoly ε α l).eval z = 1 + 2 * ε - (2 + 2 * ε + nuParamA α l) * z := by
  simp [nuTauPoly_def]

/-- Repaired dimensionless energy parameter
`ε = (A - ((n + 1)^2 + l (l + 1) + (2 n + 1) Λ)) / (2 (n + 1 + Λ))`, which is positive when
`A > criticalCoupling α n l`. -/
def nuEnergyParam (α A : ℝ) (n l : ℕ) : ℝ :=
  (A - (((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l)) /
    (2 * ((n : ℝ) + 1 + nuLambda α l))

/-- Definitional expansion of `nuEnergyParam`. -/
theorem nuEnergyParam_def (α A : ℝ) (n l : ℕ) :
    nuEnergyParam α A n l =
      (A - (((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l)) /
        (2 * ((n : ℝ) + 1 + nuLambda α l)) :=
  by rfl

/-- Sign-inverted dimensionless energy parameter (opposite sign to `nuEnergyParam`). -/
def nuEnergyParamLit (α A : ℝ) (n l : ℕ) : ℝ :=
  ((((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l) - A) /
    (2 * ((n : ℝ) + 1 + nuLambda α l))

/-- Definitional expansion of `nuEnergyParamLit`. -/
theorem nuEnergyParamLit_def (α A : ℝ) (n l : ℕ) :
    nuEnergyParamLit α A n l =
      ((((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l) - A) /
        (2 * ((n : ℝ) + 1 + nuLambda α l)) :=
  by rfl

/-- Approximate bound-state energy eigenvalue `E_{nl}` of the Manning–Rosen potential. -/
def energyLevel (hbar μ b α A : ℝ) (n l : ℕ) : ℝ :=
  -(hbar ^ 2 / (2 * μ * b ^ 2)) *
    ((((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l - A) /
      (2 * ((n : ℝ) + 1 + nuLambda α l))) ^ 2

/-- Definitional expansion of `energyLevel`. -/
theorem energyLevel_def (hbar μ b α A : ℝ) (n l : ℕ) :
    energyLevel hbar μ b α A n l =
      -(hbar ^ 2 / (2 * μ * b ^ 2)) *
        ((((n : ℝ) + 1) ^ 2 + (l : ℝ) * ((l : ℝ) + 1) + (2 * (n : ℝ) + 1) * nuLambda α l - A) /
          (2 * ((n : ℝ) + 1 + nuLambda α l))) ^ 2 :=
  by rfl

/-- Critical coupling constant `A_c = (n + 1 + Λ)^2 - Λ (Λ + 1) + l (l + 1)` at zero energy. -/
def criticalCoupling (α : ℝ) (n l : ℕ) : ℝ :=
  ((n : ℝ) + 1 + nuLambda α l) ^ 2 - nuLambda α l * (nuLambda α l + 1) +
    (l : ℝ) * ((l : ℝ) + 1)

/-- Definitional expansion of `criticalCoupling`. -/
theorem criticalCoupling_def (α : ℝ) (n l : ℕ) :
    criticalCoupling α n l =
      ((n : ℝ) + 1 + nuLambda α l) ^ 2 - nuLambda α l * (nuLambda α l + 1) +
        (l : ℝ) * ((l : ℝ) + 1) :=
  by rfl

/-- Jacobi-coordinate radial wavefunction `R_{nl}(z)` on `[0, 1]` using
`NikiforovUvarov.canonicalSol`. -/
def nuZSol (N α A : ℝ) (n l : ℕ) (z : ℝ) : ℝ :=
  N * NikiforovUvarov.canonicalSol (nuEnergyParam α A n l) (nuLambda α l + 1) n z

/-- Definitional expansion of `nuZSol`. -/
theorem nuZSol_def (N α A : ℝ) (n l : ℕ) (z : ℝ) :
    nuZSol N α A n l z =
      N * NikiforovUvarov.canonicalSol (nuEnergyParam α A n l) (nuLambda α l + 1) n z :=
  by rfl

/-- Approximate radial eigenfunction `R_{nl}(r)` on `(0, ∞)` using
`NikiforovUvarov.radialCanonicalSol`. -/
def radialWavefunction (N b α A : ℝ) (n l : ℕ) (r : ℝ) : ℝ :=
  N * NikiforovUvarov.radialCanonicalSol 1 b⁻¹ (nuEnergyParam α A n l) (nuLambda α l + 1) n r

/-- Definitional expansion of `radialWavefunction`. -/
theorem radialWavefunction_def (N b α A : ℝ) (n l : ℕ) (r : ℝ) :
    radialWavefunction N b α A n l r =
      N * NikiforovUvarov.radialCanonicalSol 1 b⁻¹ (nuEnergyParam α A n l) (nuLambda α l + 1) n r :=
  by rfl

end NikiforovUvarovDefs

section NormalizationDefs

/-- Exact `L²((0, ∞))` normalization integral `b ∫_0^1 z^{2ε - 1} (1 - z)^{2Λ + 2} P_n^2 dz`
before normalization constant `N_{nl}`. -/
def normIntegralCore (b ε lam : ℝ) (n : ℕ) : ℝ :=
  b * ∫ z in Set.Ioo (0 : ℝ) 1,
    z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2) *
      ((Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * z)) ^ 2

/-- Definitional expansion of `normIntegralCore`. -/
theorem normIntegralCore_def (b ε lam : ℝ) (n : ℕ) :
    normIntegralCore b ε lam n =
      b * ∫ z in Set.Ioo (0 : ℝ) 1,
        z ^ (2 * ε - 1) * (1 - z) ^ (2 * lam + 2) *
          ((Polynomial.jacobiPoly ℝ (2 * ε) (2 * lam + 1) n).eval (1 - 2 * z)) ^ 2 :=
  by rfl

/-- Repaired double-sum formula `s(n)` restoring the omitted factor `(n + 2ε + r - p)` in the
denominator via `Real.Gamma (n + 2 * ε + r - p)`. -/
def normIntegralSum (b ε lam : ℝ) (n : ℕ) : ℝ :=
  b * (-1 : ℝ) ^ n *
    (Real.Gamma (n + 2 * lam + 2) * Real.Gamma (n + 2 * ε + 1) ^ 2 /
      Real.Gamma (n + 2 * ε + 2 * lam + 2)) *
    ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (p + r) * Real.Gamma ((n : ℝ) + 2 * ε + r - p) * ((p : ℝ) + 2 * lam + 2) /
        ((p ! : ℝ) * (r ! : ℝ) * ((n - p)! : ℝ) * ((n - r)! : ℝ) *
          Real.Gamma ((n : ℝ) + 2 * ε - p + 1) * Real.Gamma (2 * ε + r + 1) *
          ((n : ℝ) + 2 * ε + r + 2 * lam + 2))

/-- Definitional expansion of `normIntegralSum`. -/
theorem normIntegralSum_def (b ε lam : ℝ) (n : ℕ) :
    normIntegralSum b ε lam n =
      b * (-1 : ℝ) ^ n *
        (Real.Gamma (n + 2 * lam + 2) * Real.Gamma (n + 2 * ε + 1) ^ 2 /
          Real.Gamma (n + 2 * ε + 2 * lam + 2)) *
        ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (p + r) * Real.Gamma ((n : ℝ) + 2 * ε + r - p) * ((p : ℝ) + 2 * lam + 2) /
            ((p ! : ℝ) * (r ! : ℝ) * ((n - p)! : ℝ) * ((n - r)! : ℝ) *
              Real.Gamma ((n : ℝ) + 2 * ε - p + 1) * Real.Gamma (2 * ε + r + 1) *
              ((n : ℝ) + 2 * ε + r + 2 * lam + 2)) :=
  by rfl

/-- Unrepaired double-sum formula `s(n)` with `Real.Gamma (n + 2 * ε + r - p + 1)`
in the numerator (missing the denominator factor `n + 2ε + r - p`). -/
def normIntegralSumLit (b ε lam : ℝ) (n : ℕ) : ℝ :=
  b * (-1 : ℝ) ^ n *
    (Real.Gamma (n + 2 * lam + 2) * Real.Gamma (n + 2 * ε + 1) ^ 2 /
      Real.Gamma (n + 2 * ε + 2 * lam + 2)) *
    ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (p + r) * Real.Gamma ((n : ℝ) + 2 * ε + r - p + 1) * ((p : ℝ) + 2 * lam + 2) /
        ((p ! : ℝ) * (r ! : ℝ) * ((n - p)! : ℝ) * ((n - r)! : ℝ) *
          Real.Gamma ((n : ℝ) + 2 * ε - p + 1) * Real.Gamma (2 * ε + r + 1) *
          ((n : ℝ) + 2 * ε + r + 2 * lam + 2))

/-- Definitional expansion of `normIntegralSumLit`. -/
theorem normIntegralSumLit_def (b ε lam : ℝ) (n : ℕ) :
    normIntegralSumLit b ε lam n =
      b * (-1 : ℝ) ^ n *
        (Real.Gamma (n + 2 * lam + 2) * Real.Gamma (n + 2 * ε + 1) ^ 2 /
          Real.Gamma (n + 2 * ε + 2 * lam + 2)) *
        ∑ p ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (p + r) * Real.Gamma ((n : ℝ) + 2 * ε + r - p + 1) *
            ((p : ℝ) + 2 * lam + 2) /
            ((p ! : ℝ) * (r ! : ℝ) * ((n - p)! : ℝ) * ((n - r)! : ℝ) *
              Real.Gamma ((n : ℝ) + 2 * ε - p + 1) * Real.Gamma (2 * ε + r + 1) *
              ((n : ℝ) + 2 * ε + r + 2 * lam + 2)) :=
  by rfl

/-- Repaired radial normalization constant `N_{nl} = 1 / √(s(n))`. -/
def normConst (b ε lam : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (normIntegralSum b ε lam n))⁻¹

/-- Definitional expansion of `normConst`. -/
theorem normConst_def (b ε lam : ℝ) (n : ℕ) :
    normConst b ε lam n = (Real.sqrt (normIntegralSum b ε lam n))⁻¹ :=
  by rfl

end NormalizationDefs

section SpecialCaseDefs

/-- The Hulthén potential `V^{(H)}(r) = -V₀ e^{-δ r} / (1 - e^{-δ r})`. -/
def hulthenPotential (V₀ δ r : ℝ) : ℝ :=
  -V₀ * Real.exp (-δ * r) / (1 - Real.exp (-δ * r))

/-- Definitional expansion of `hulthenPotential`. -/
theorem hulthenPotential_def (V₀ δ r : ℝ) :
    hulthenPotential V₀ δ r = -V₀ * Real.exp (-δ * r) / (1 - Real.exp (-δ * r)) :=
  by rfl

/-- Hulthén bound-state energy formula in dimensionless coupling `A` and range `b`. -/
def hulthenEnergy (hbar μ b A : ℝ) (n l : ℕ) : ℝ :=
  -((A - ((n : ℝ) + l + 1) ^ 2) ^ 2 * hbar ^ 2 / (8 * μ * b ^ 2 * ((n : ℝ) + l + 1) ^ 2))

/-- Definitional expansion of `hulthenEnergy`. -/
theorem hulthenEnergy_def (hbar μ b A : ℝ) (n l : ℕ) :
    hulthenEnergy hbar μ b A n l =
      -((A - ((n : ℝ) + l + 1) ^ 2) ^ 2 * hbar ^ 2 / (8 * μ * b ^ 2 * ((n : ℝ) + l + 1) ^ 2)) :=
  by rfl

/-- Hulthén energy formula in physical parameters `(hbar, μ, Z, e, δ)`. -/
def hulthenEnergyPhys (hbar μ Z e δ : ℝ) (n l : ℕ) : ℝ :=
  -(μ * (Z * e ^ 2) ^ 2 / (2 * hbar ^ 2)) *
    (1 / ((n : ℝ) + l + 1) - hbar ^ 2 * δ / (2 * Z * e ^ 2 * μ) * ((n : ℝ) + l + 1)) ^ 2

/-- Definitional expansion of `hulthenEnergyPhys`. -/
theorem hulthenEnergyPhys_def (hbar μ Z e δ : ℝ) (n l : ℕ) :
    hulthenEnergyPhys hbar μ Z e δ n l =
      -(μ * (Z * e ^ 2) ^ 2 / (2 * hbar ^ 2)) *
        (1 / ((n : ℝ) + l + 1) - hbar ^ 2 * δ / (2 * Z * e ^ 2 * μ) * ((n : ℝ) + l + 1)) ^ 2 :=
  by rfl

/-- Hulthén dimensionless energy parameter `ε` in physical units. -/
def hulthenEpsilonPhys (hbar μ Z e δ : ℝ) (n l : ℕ) : ℝ :=
  (μ * Z * e ^ 2 / (hbar ^ 2 * δ)) *
    (1 / ((n : ℝ) + l + 1) - hbar ^ 2 * δ / (2 * Z * e ^ 2 * μ) * ((n : ℝ) + l + 1))

/-- Definitional expansion of `hulthenEpsilonPhys`. -/
theorem hulthenEpsilonPhys_def (hbar μ Z e δ : ℝ) (n l : ℕ) :
    hulthenEpsilonPhys hbar μ Z e δ n l =
      (μ * Z * e ^ 2 / (hbar ^ 2 * δ)) *
        (1 / ((n : ℝ) + l + 1) - hbar ^ 2 * δ / (2 * Z * e ^ 2 * μ) * ((n : ℝ) + l + 1)) :=
  by rfl

/-- The Coulomb potential `V_C(r) = -Z e^2 / r`. -/
def coulombPotential (Z e r : ℝ) : ℝ := -(Z * e ^ 2 / r)

/-- Definitional expansion of `coulombPotential`. -/
theorem coulombPotential_def (Z e r : ℝ) : coulombPotential Z e r = -(Z * e ^ 2 / r) := by rfl

/-- The Bohr radius `a₀ = hbar^2 / (μ e^2)`. -/
def bohrRadius (hbar μ e : ℝ) : ℝ := hbar ^ 2 / (μ * e ^ 2)

/-- Definitional expansion of `bohrRadius`. -/
theorem bohrRadius_def (hbar μ e : ℝ) : bohrRadius hbar μ e = hbar ^ 2 / (μ * e ^ 2) := by rfl

/-- Hydrogenic Rydberg energy scale `ε₀ = Z^2 hbar^2 / (2 μ a₀^2)`. -/
def rydbergEnergy (hbar μ Z e : ℝ) : ℝ :=
  Z ^ 2 * hbar ^ 2 / (2 * μ * (bohrRadius hbar μ e) ^ 2)

/-- Definitional expansion of `rydbergEnergy`. -/
theorem rydbergEnergy_def (hbar μ Z e : ℝ) :
    rydbergEnergy hbar μ Z e = Z ^ 2 * hbar ^ 2 / (2 * μ * (bohrRadius hbar μ e) ^ 2) :=
  by rfl

/-- Exact Coulomb radial eigenfunction obtained in the `δ → 0⁺` limit of the rescaled Hulthén
wavefunction using `Polynomial.genLaguerre`. -/
def coulombWavefunction (N hbar μ Z e : ℝ) (n l : ℕ) (r : ℝ) : ℝ :=
  N * Real.exp (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1)) * r ^ (l + 1) *
    (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval
      (2 * (μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))) * r)

/-- Definitional expansion of `coulombWavefunction`. -/
theorem coulombWavefunction_def (N hbar μ Z e : ℝ) (n l : ℕ) (r : ℝ) :
    coulombWavefunction N hbar μ Z e n l r =
      N * Real.exp (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1)) * r ^ (l + 1) *
        (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval
          (2 * (μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))) * r) :=
  by rfl

/-- Unrepaired Coulomb wavefunction expression retaining `δ` in the Jacobi parameter and
evaluating `P_n` at `1 + 2 δ r`. -/
def coulombWavefunctionLit (N hbar μ Z e δ : ℝ) (n l : ℕ) (r : ℝ) : ℝ :=
  N * Real.exp (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1)) * r ^ (l + 1) *
    (Polynomial.jacobiPoly ℝ (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ * ((n : ℝ) + l + 1)))
      (2 * (l : ℝ) + 1) n).eval (1 + 2 * δ * r)

/-- Definitional expansion of `coulombWavefunctionLit`. -/
theorem coulombWavefunctionLit_def (N hbar μ Z e δ : ℝ) (n l : ℕ) (r : ℝ) :
    coulombWavefunctionLit N hbar μ Z e δ n l r =
      N * Real.exp (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1)) * r ^ (l + 1) *
        (Polynomial.jacobiPoly ℝ (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ * ((n : ℝ) + l + 1)))
          (2 * (l : ℝ) + 1) n).eval (1 + 2 * δ * r) :=
  by rfl

end SpecialCaseDefs

end Papers.arxiv_1110_3153
