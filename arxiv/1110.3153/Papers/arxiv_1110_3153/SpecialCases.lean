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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Papers.arxiv_1110_3153.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_1110_3153.NikiforovUvarovSolve

/-!
# Special Cases: Hulthén Reductions, $s$-Wave Exactness, and Coulomb Limits

Formalizes Section 5 of Sameer M. Ikhdair, "Approximated $l$-states of the Manning-Rosen
potential by Nikiforov-Uvarov method" (`arXiv:1110.3153v1`), inside
`namespace Papers.arxiv_1110_3153`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Hulthén reductions & $s$-wave exactness: `manningRosenPotential_eq_hulthen`,
  `manningRosenPotential_eq_hulthenPhys`, `nuParamA_of_zero_or_one`, `nuLambda_of_zero_or_one`,
  `energyLevel_eq_hulthenEnergy`, `hulthenEnergy_sWave`, `radialSchrodingerOp_sWave_eq_approx`,
  `radialWavefunction_sWave_solves_exactSchrodinger`, `hulthenEnergy_eq_phys`,
  `hulthenEnergyPhys_atomic_units`, `nuEnergyParam_eq_hulthenEpsilonPhys`,
  `radialWavefunction_hulthen_eq`, `radialWavefunction_hulthenPhys_eq`.
* Potential & energy limits: `tendsto_hulthenPotential_delta_zero`,
  `tendsto_hulthenPotential_b_atTop`, `tendsto_hulthenPotential_div_coulomb_zero`,
  `tendsto_hulthenPotential_div_yukawa_zero`, `rydbergEnergy_eq`,
  `tendsto_hulthenEnergyPhys_delta_zero`.
* Jacobi-to-Laguerre limit, Coulomb ODE & discrepancy counterexample:
  `tendsto_jacobiPoly_to_genLaguerre`, `tendsto_rescaled_hulthenWavefunction_coulomb`,
  `coulombWavefunction_solves_coulombSchrodinger`, `coulombWavefunctionLit_diverges_counterexample`.

## Source correspondence

* `mr-rev.tex` (`arXiv:1110.3153v1`), Section 5:
  - Eqs. (47)–(49): Hulthén potential and spectrum (`α = 0` or `α = 1`) and `s`-wave (`l = 0`)
    reduction.
  - Eqs. (50)–(53): Physical units (`b = δ⁻¹`, `A = 2 μ Z e^2 / (hbar^2 δ)`), atomic units,
    and Hulthén radial wavefunction.
  - Eq. (54) & lines 524–585: Short-range and Coulomb limits of the Hulthén potential, Rydberg
    energy spectrum, and Coulomb wavefunction.
  - Formalization Note 6 (unnumbered Coulomb wavefunction display, lines 579–583; see
    `Papers/arxiv_1110_3153/README.md`, `## Formalization Notes`):
    `coulombWavefunctionLit_diverges_counterexample` (`coulombWavefunctionLit` diverges as
    `δ → 0⁺` instead of converging to `coulombWavefunction`).
-/

public section

noncomputable section

namespace Papers.arxiv_1110_3153

open Filter Finset Polynomial Set
open scoped Nat Topology

/-! ### 1. Hulthén Potential, Spectrum, and $s$-Wave Exactness -/

section HulthenAndSWave

/-- For `α = 0` or `α = 1`, the singular exponential-squared term vanishes and the Manning–Rosen
potential reduces identically to the Hulthén potential with strength `hbar^2 A / (2 μ b^2)` and
screening parameter `b⁻¹`. -/
theorem manningRosenPotential_eq_hulthen (hbar μ b : ℝ) {α : ℝ} (hα : α = 0 ∨ α = 1)
    (A r : ℝ) :
    manningRosenPotential hbar μ b α A r =
      hulthenPotential (hbar ^ 2 * A / (2 * μ * b ^ 2)) b⁻¹ r := by
  rw [manningRosenPotential_def, hulthenPotential_def, show -r / b = -b⁻¹ * r by ring]
  rcases hα with rfl | rfl <;> ring

/-- In physical units `b = δ⁻¹` and `A = 2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)`, the Manning–Rosen
potential with `α = 0` or `α = 1` reduces to `hulthenPotential (Z * e ^ 2 * δ) δ r`. -/
theorem manningRosenPotential_eq_hulthenPhys {hbar μ δ α : ℝ} (hhbar : hbar ≠ 0) (hμ : μ ≠ 0)
    (hδ : δ ≠ 0) (hα : α = 0 ∨ α = 1) (Z e r : ℝ) :
    manningRosenPotential hbar μ δ⁻¹ α (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)) r =
      hulthenPotential (Z * e ^ 2 * δ) δ r := by
  rw [manningRosenPotential_eq_hulthen hbar μ δ⁻¹ hα, inv_inv]
  congr 1
  field_simp [hhbar, hμ, hδ]

/-- For `α = 0` or `α = 1`, the auxiliary Nikiforov–Uvarov parameter `nuParamA α l` simplifies to
`2 * l + 1`. -/
theorem nuParamA_of_zero_or_one {α : ℝ} (hα : α = 0 ∨ α = 1) (l : ℕ) :
    nuParamA α l = 2 * (l : ℝ) + 1 := by
  rw [nuParamA_def]
  have hsq : (1 - 2 * α) ^ 2 + 4 * (l : ℝ) * ((l : ℝ) + 1) = (2 * (l : ℝ) + 1) ^ 2 := by
    rcases hα with rfl | rfl <;> ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- For `α = 0` or `α = 1`, the effective angular momentum parameter `nuLambda α l` simplifies to
`l`. -/
theorem nuLambda_of_zero_or_one {α : ℝ} (hα : α = 0 ∨ α = 1) (l : ℕ) :
    nuLambda α l = (l : ℝ) := by
  rw [nuLambda_def, nuParamA_of_zero_or_one hα]
  ring

/-- For `α = 0` or `α = 1`, the Manning–Rosen energy eigenvalue reduces to `hulthenEnergy`. -/
theorem energyLevel_eq_hulthenEnergy (hbar μ b : ℝ) {α : ℝ} (hα : α = 0 ∨ α = 1)
    (A : ℝ) (n l : ℕ) :
    energyLevel hbar μ b α A n l = hulthenEnergy hbar μ b A n l := by
  rw [energyLevel_def, hulthenEnergy_def, nuLambda_of_zero_or_one hα, div_pow, neg_mul,
    div_mul_div_comm]
  congr 2 <;> ring

/-- For `s`-wave (`l = 0`) states, `hulthenEnergy` simplifies to the radial `s`-wave formula. -/
theorem hulthenEnergy_sWave (hbar μ b A : ℝ) (n : ℕ) :
    hulthenEnergy hbar μ b A n 0 =
      -((A - ((n : ℝ) + 1) ^ 2) ^ 2 * hbar ^ 2 / (8 * μ * b ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
  rw [hulthenEnergy_def]
  simp only [Nat.cast_zero, add_zero]

/-- For `l = 0`, the exact radial Schrödinger differential operator agrees identically with the
Greene–Aldrich approximate radial differential operator. -/
theorem radialSchrodingerOp_sWave_eq_approx (hbar μ b α A E : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    radialSchrodingerOp hbar μ b α A 0 E R r =
      approxRadialSchrodingerOp hbar μ b α A 0 E R r := by
  rw [radialSchrodingerOp_def, approxRadialSchrodingerOp_def]
  simp

/-- For `s`-wave (`l = 0`) states, `radialWavefunction` solves the exact radial Schrödinger
equation without any centrifugal approximation. -/
theorem radialWavefunction_sWave_solves_exactSchrodinger {hbar μ b : ℝ} (hhbar : 0 < hbar)
    (hμ : 0 < μ) (hb : 0 < b) (N α A : ℝ) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    radialSchrodingerOp hbar μ b α A 0 (energyLevel hbar μ b α A n 0)
      (radialWavefunction N b α A n 0) r = 0 := by
  rw [radialSchrodingerOp_sWave_eq_approx]
  exact radialWavefunction_solves_approxSchrodinger hhbar hμ hb N α A n 0 hr

/-- In physical units `b = δ⁻¹` and `A = 2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)`, `hulthenEnergy`
equals `hulthenEnergyPhys`. -/
theorem hulthenEnergy_eq_phys {hbar μ Z e δ : ℝ} (hhbar : hbar ≠ 0) (hμ : μ ≠ 0)
    (hZ : Z ≠ 0) (he : e ≠ 0) (hδ : δ ≠ 0) (n l : ℕ) :
    hulthenEnergy hbar μ δ⁻¹ (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)) n l =
      hulthenEnergyPhys hbar μ Z e δ n l := by
  rw [hulthenEnergy_def, hulthenEnergyPhys_def]
  have hm : (n : ℝ) + l + 1 ≠ 0 := by positivity
  field_simp [hhbar, hμ, hZ, he, hδ, hm]
  ring

/-- In atomic units `hbar = μ = Z = e = 1`, `hulthenEnergyPhys` reduces to
`-(1 / 2) * (1 / (n + l + 1) - (n + l + 1) * δ / 2) ^ 2`. -/
theorem hulthenEnergyPhys_atomic_units (δ : ℝ) (n l : ℕ) :
    hulthenEnergyPhys 1 1 1 1 δ n l =
      -(1 / 2 : ℝ) * (1 / ((n : ℝ) + l + 1) - ((n : ℝ) + l + 1) / 2 * δ) ^ 2 := by
  rw [hulthenEnergyPhys_def]
  ring

/-- For `α = 0` or `α = 1`, `nuEnergyParam` at `A = 2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)` equals
`hulthenEpsilonPhys`. -/
theorem nuEnergyParam_eq_hulthenEpsilonPhys {hbar μ Z e δ α : ℝ} (hα : α = 0 ∨ α = 1)
    (hhbar : hbar ≠ 0) (hμ : μ ≠ 0) (hZ : Z ≠ 0) (he : e ≠ 0) (hδ : δ ≠ 0) (n l : ℕ) :
    nuEnergyParam α (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)) n l =
      hulthenEpsilonPhys hbar μ Z e δ n l := by
  rw [nuEnergyParam_def, hulthenEpsilonPhys_def, nuLambda_of_zero_or_one hα]
  have hm : (n : ℝ) + l + 1 ≠ 0 := by positivity
  field_simp [hhbar, hμ, hZ, he, hδ, hm]
  ring

/-- Explicit Jacobi-polynomial form of the Hulthén radial wavefunction (`α = 0` or `α = 1`,
`b = δ⁻¹`) in terms of `ε = nuEnergyParam α A n l`. -/
theorem radialWavefunction_hulthen_eq (N δ : ℝ) {α : ℝ} (hα : α = 0 ∨ α = 1) (A : ℝ)
    (n l : ℕ) (r : ℝ) :
    radialWavefunction N δ⁻¹ α A n l r =
      N * Real.exp (-δ * nuEnergyParam α A n l * r) * (1 - Real.exp (-δ * r)) ^ (l + 1) *
        (Polynomial.jacobiPoly ℝ (2 * nuEnergyParam α A n l) (2 * (l : ℝ) + 1) n).eval
          (1 - 2 * Real.exp (-δ * r)) := by
  rw [radialWavefunction_def, NikiforovUvarov.radialCanonicalSol_def,
    NikiforovUvarov.canonicalSol_def, NikiforovUvarov.expCoord_def, inv_inv, one_mul,
    nuLambda_of_zero_or_one hα]
  have hexp : Real.exp (-δ * r) ^ nuEnergyParam α A n l =
      Real.exp (-δ * nuEnergyParam α A n l * r) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hpow : (1 - Real.exp (-δ * r)) ^ ((l : ℝ) + 1) = (1 - Real.exp (-δ * r)) ^ (l + 1) := by
    rw [show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hexp, hpow, show 2 * ((l : ℝ) + 1) - 1 = 2 * (l : ℝ) + 1 by ring]
  ring

/-- Physical-units form of the Hulthén radial wavefunction (`α = 0` or `α = 1`, `b = δ⁻¹`,
`A = 2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)`) using `ε = hulthenEpsilonPhys`. -/
theorem radialWavefunction_hulthenPhys_eq {hbar μ Z e δ α : ℝ} (hα : α = 0 ∨ α = 1)
    (hhbar : hbar ≠ 0) (hμ : μ ≠ 0) (hZ : Z ≠ 0) (he : e ≠ 0) (hδ : δ ≠ 0)
    (N : ℝ) (n l : ℕ) (r : ℝ) :
    radialWavefunction N δ⁻¹ α (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)) n l r =
      N * Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r) *
        (1 - Real.exp (-δ * r)) ^ (l + 1) *
        (Polynomial.jacobiPoly ℝ (2 * hulthenEpsilonPhys hbar μ Z e δ n l)
          (2 * (l : ℝ) + 1) n).eval (1 - 2 * Real.exp (-δ * r)) := by
  rw [radialWavefunction_hulthen_eq N δ hα,
    nuEnergyParam_eq_hulthenEpsilonPhys hα hhbar hμ hZ he hδ]

end HulthenAndSWave

/-! ### 2. Coulomb and Short-Range Potential and Energy Limits -/

section CoulombPotentialAndEnergyLimits

private lemma tendsto_exp_u_sub_one_div_u :
    Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
  have h0 : Tendsto (fun u : ℝ ↦ u⁻¹ * (Real.exp (0 + u) - Real.exp 0))
      (𝓝[≠] 0) (𝓝 (Real.exp 0)) :=
    (Real.hasDerivAt_exp 0).tendsto_slope_zero
  rw [Real.exp_zero] at h0
  refine h0.congr fun u ↦ ?_
  rw [zero_add, div_eq_inv_mul]

private lemma tendsto_u_div_exp_u_sub_one :
    Tendsto (fun u : ℝ ↦ u / (Real.exp u - 1)) (𝓝[≠] 0) (𝓝 1) := by
  simpa using tendsto_exp_u_sub_one_div_u.inv₀ one_ne_zero

private lemma tendsto_id_nhdsGT_zero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private lemma tendsto_const_mul_nhdsGT_to_ne_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ mul_ne_zero hc (ne_of_gt ht)⟩
  simpa [mul_zero] using (tendsto_const_nhds (x := c)).mul tendsto_id_nhdsGT_zero

private lemma tendsto_neg_mul_div_exp_sub_one {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t * c)) / t) (𝓝[>] 0) (𝓝 c) := by
  have hlim : Tendsto (fun t : ℝ ↦ c * ((Real.exp (-c * t) - 1) / (-c * t)))
      (𝓝[>] 0) (𝓝 (c * 1)) :=
    (tendsto_exp_u_sub_one_div_u.comp
      (tendsto_const_mul_nhdsGT_to_ne_zero (neg_ne_zero.mpr hc))).const_mul c
  rw [mul_one] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  dsimp only
  rw [show -c * t = -(t * c) by ring,
    show Real.exp (-(t * c)) - 1 = -(1 - Real.exp (-(t * c))) by ring, neg_div_neg_eq,
    show -(t * c) = -t * c by ring]
  field_simp [hc, ne_of_gt ht]

/-- As `δ → 0⁺` for fixed `r ≠ 0`, the Hulthén potential with strength `Z * e^2 * δ` converges to
the Coulomb potential `coulombPotential Z e r`. -/
theorem tendsto_hulthenPotential_delta_zero (Z e : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun δ ↦ hulthenPotential (Z * e ^ 2 * δ) δ r) (𝓝[>] 0)
      (𝓝 (coulombPotential Z e r)) := by
  have hexp : Tendsto (fun δ : ℝ ↦ Real.exp (-δ * r)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun δ : ℝ ↦ -δ * r) (𝓝[>] 0) (𝓝 0) := by
      simpa [neg_zero, zero_mul] using tendsto_id_nhdsGT_zero.neg.mul tendsto_const_nhds
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
  have hfac : Tendsto (fun δ : ℝ ↦ (-r * δ) / (Real.exp (-r * δ) - 1)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_u_div_exp_u_sub_one.comp (tendsto_const_mul_nhdsGT_to_ne_zero (neg_ne_zero.mpr hr))
  have hprod : Tendsto (fun δ : ℝ ↦ -(Z * e ^ 2 / r) * Real.exp (-δ * r) *
      ((-r * δ) / (Real.exp (-r * δ) - 1))) (𝓝[>] 0) (𝓝 (-(Z * e ^ 2 / r) * 1 * 1)) :=
    (hexp.const_mul (-(Z * e ^ 2 / r))).mul hfac
  rw [mul_one, mul_one, ← coulombPotential_def] at hprod
  refine hprod.congr fun δ ↦ ?_
  rw [hulthenPotential_def, coulombPotential_def, show -r * δ = -(δ * r) by ring,
    show Real.exp (-(δ * r)) - 1 = -(1 - Real.exp (-(δ * r))) by ring, neg_div_neg_eq,
    show -(δ * r) = -δ * r by ring]
  field_simp [hr]

/-- Equivalently, as `b → ∞` with strength `Z * e^2 / b`, the Hulthén potential converges to the
Coulomb potential `coulombPotential Z e r`. -/
theorem tendsto_hulthenPotential_b_atTop (Z e : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun b ↦ hulthenPotential (Z * e ^ 2 / b) b⁻¹ r) atTop
      (𝓝 (coulombPotential Z e r)) := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    (tendsto_hulthenPotential_delta_zero Z e hr).comp tendsto_inv_atTop_nhdsGT_zero

/-- For fixed `δ > 0` and `Z * e^2 ≠ 0`, the ratio of the Hulthén potential to the Coulomb
potential converges to `1` as `r → 0⁺`. -/
theorem tendsto_hulthenPotential_div_coulomb_zero {δ Z e : ℝ}
    (hδ : 0 < δ) (hZe : Z * e ^ 2 ≠ 0) :
    Tendsto (fun r ↦ hulthenPotential (Z * e ^ 2 * δ) δ r / coulombPotential Z e r)
      (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-δ * r)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun r : ℝ ↦ -δ * r) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := -δ)).mul tendsto_id_nhdsGT_zero
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0
  have hfac : Tendsto (fun r : ℝ ↦ (-δ * r) / (Real.exp (-δ * r) - 1)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_u_div_exp_u_sub_one.comp
      (tendsto_const_mul_nhdsGT_to_ne_zero (neg_ne_zero.mpr hδ.ne'))
  have hprod : Tendsto (fun r : ℝ ↦ Real.exp (-δ * r) * ((-δ * r) / (Real.exp (-δ * r) - 1)))
      (𝓝[>] 0) (𝓝 (1 * 1)) := hexp.mul hfac
  rw [mul_one] at hprod
  refine hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  dsimp only
  have hZ : Z ≠ 0 := left_ne_zero_of_mul hZe
  have he : e ≠ 0 := fun h ↦ hZe (by simp [h])
  have h1e : 1 - Real.exp (-(δ * r)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [show 0 < r from hr])).ne'
  rw [hulthenPotential_def, coulombPotential_def, show -δ * r = -(δ * r) by ring,
    show Real.exp (-(δ * r)) - 1 = -(1 - Real.exp (-(δ * r))) by ring, neg_div_neg_eq,
    show -(δ * r) = -δ * r by ring]
  field_simp [hZ, he, h1e, ne_of_gt hr]

/-- For fixed `δ > 0` and `Z * e^2 ≠ 0`, the ratio of the Hulthén potential to the Yukawa
potential `-(Z * e^2) * exp (-δ * r) / r` converges to `1` as `r → 0⁺`. -/
theorem tendsto_hulthenPotential_div_yukawa_zero {δ Z e : ℝ}
    (hδ : 0 < δ) (hZe : Z * e ^ 2 ≠ 0) :
    Tendsto (fun r ↦ hulthenPotential (Z * e ^ 2 * δ) δ r /
      (-(Z * e ^ 2) * Real.exp (-δ * r) / r)) (𝓝[>] 0) (𝓝 1) := by
  have hfac : Tendsto (fun r : ℝ ↦ (-δ * r) / (Real.exp (-δ * r) - 1)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_u_div_exp_u_sub_one.comp
      (tendsto_const_mul_nhdsGT_to_ne_zero (neg_ne_zero.mpr hδ.ne'))
  refine hfac.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
  dsimp only
  have hZ : Z ≠ 0 := left_ne_zero_of_mul hZe
  have he : e ≠ 0 := fun h ↦ hZe (by simp [h])
  have h1e : 1 - Real.exp (-(δ * r)) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [show 0 < r from hr])).ne'
  rw [hulthenPotential_def, show -δ * r = -(δ * r) by ring,
    show Real.exp (-(δ * r)) - 1 = -(1 - Real.exp (-(δ * r))) by ring, neg_div_neg_eq,
    show -(δ * r) = -δ * r by ring]
  field_simp [hZ, he, h1e, (Real.exp_pos _).ne', ne_of_gt hr]

/-- Explicit expression `μ * (Z * e^2)^2 / (2 * hbar^2)` for the Rydberg energy scale when
`hbar ≠ 0`, `μ ≠ 0`, and `e ≠ 0`. -/
theorem rydbergEnergy_eq {hbar μ e : ℝ} (hhbar : hbar ≠ 0) (hμ : μ ≠ 0) (he : e ≠ 0) (Z : ℝ) :
    rydbergEnergy hbar μ Z e = μ * (Z * e ^ 2) ^ 2 / (2 * hbar ^ 2) := by
  rw [rydbergEnergy_def, bohrRadius_def]
  field_simp [hhbar, hμ, he]

/-- In the Coulomb limit `δ → 0⁺`, `hulthenEnergyPhys` converges to the exact hydrogenic Rydberg
energy spectrum `-(rydbergEnergy hbar μ Z e / (n + l + 1)^2)`. -/
theorem tendsto_hulthenEnergyPhys_delta_zero {hbar μ e : ℝ} (hhbar : hbar ≠ 0) (hμ : μ ≠ 0)
    (he : e ≠ 0) (Z : ℝ) (n l : ℕ) :
    Tendsto (fun δ ↦ hulthenEnergyPhys hbar μ Z e δ n l) (𝓝[>] 0)
      (𝓝 (-(rydbergEnergy hbar μ Z e / ((n : ℝ) + l + 1) ^ 2))) := by
  have hcont : Continuous (fun δ : ℝ ↦ hulthenEnergyPhys hbar μ Z e δ n l) := by
    simp only [funext (hulthenEnergyPhys_def hbar μ Z e · n l)]
    fun_prop
  have h0 : hulthenEnergyPhys hbar μ Z e 0 n l =
      -(rydbergEnergy hbar μ Z e / ((n : ℝ) + l + 1) ^ 2) := by
    rw [hulthenEnergyPhys_def, rydbergEnergy_eq hhbar hμ he]
    have hm : (n : ℝ) + l + 1 ≠ 0 := by positivity
    field_simp [hhbar, hm]
    ring
  simpa [h0] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

end CoulombPotentialAndEnergyLimits

/-! ### 3. Jacobi-to-Laguerre Limit, Coulomb Eigenfunctions, and Discrepancy Counterexample -/

section CoulombWavefunctionsAndErratum6

private lemma ring_choose_eq_prod_div_factorial (r : ℝ) :
    ∀ j : ℕ, Ring.choose r j = (∏ i ∈ Finset.range j, (r - (i : ℝ))) / (j ! : ℝ)
  | 0 => by simp
  | m + 1 => by
    have hsmul := Ring.choose_smul_choose r (Nat.le_succ m)
    rw [show m.succ - m = 1 by omega, show m.succ = m + 1 by rfl, Nat.choose_succ_self_right,
      Ring.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      ring_choose_eq_prod_div_factorial r m] at hsmul
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [eq_div_iff (mul_ne_zero hm1 hm)]
    calc Ring.choose r (m + 1) * (((m : ℝ) + 1) * (m ! : ℝ))
        = (((m : ℝ) + 1) * Ring.choose r (m + 1)) * (m ! : ℝ) := by ring
      _ = ((∏ i ∈ Finset.range m, (r - (i : ℝ))) / (m ! : ℝ) * (r - (m : ℝ))) * (m ! : ℝ) := by
            rw [hsmul]
      _ = (∏ i ∈ Finset.range m, (r - (i : ℝ))) * (r - (m : ℝ)) := by field_simp [hm]

/-- Algebraic Jacobi-to-Laguerre polynomial limit: if `β → +∞` and `β * z → y` along a filter
`F`, then `P_n^{(α, β)}(1 - 2 z) → L_n^{(α)}(y)` along `F`. -/
theorem tendsto_jacobiPoly_to_genLaguerre (α y : ℝ) (n : ℕ) {ι : Type*} (F : Filter ι)
    {β z : ι → ℝ} (hβ : Tendsto β F atTop) (hβz : Tendsto (fun δ ↦ β δ * z δ) F (𝓝 y)) :
    Tendsto (fun δ ↦ (Polynomial.jacobiPoly ℝ α (β δ) n).eval (1 - 2 * z δ)) F
      (𝓝 ((Polynomial.genLaguerre ℝ α n).eval y)) := by
  have hz0 : Tendsto z F (𝓝 0) := by
    have hmul : Tendsto (fun δ ↦ (β δ * z δ) * (β δ)⁻¹) F (𝓝 (y * 0)) :=
      hβz.mul (tendsto_inv_atTop_zero.comp hβ)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hβ.eventually_ge_atTop (1 : ℝ)] with δ hδ
    rw [mul_right_comm, mul_inv_cancel₀ (by linarith), one_mul]
  have hjac : ∀ δ, (Polynomial.jacobiPoly ℝ α (β δ) n).eval (1 - 2 * z δ) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) *
        ((∏ i ∈ Finset.range j, (β δ * z δ + ((n : ℝ) + α + j - i) * z δ)) / (j ! : ℝ)) := by
    intro δ
    rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    rw [show (2 : ℝ)⁻¹ * (1 - 2 * z δ - 1) = -z δ by ring, neg_eq_neg_one_mul, mul_pow,
      ring_choose_eq_prod_div_factorial ((n : ℝ) + α + β δ + j) j]
    have hmulprod : (∏ i ∈ Finset.range j, ((n : ℝ) + α + β δ + j - (i : ℝ))) * (z δ) ^ j =
        ∏ i ∈ Finset.range j, (β δ * z δ + ((n : ℝ) + α + j - i) * z δ) := by
      rw [show (z δ) ^ j = ∏ _i ∈ Finset.range j, z δ by rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    rw [← hmulprod]; ring
  have hlag : (Polynomial.genLaguerre ℝ α n).eval y =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * Ring.choose (α + n) (n - j) *
        ((∏ _i ∈ Finset.range j, y) / (j ! : ℝ)) := by
    rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Finset.prod_const, Finset.card_range]
    ring
  simp_rw [hjac]
  rw [hlag]
  refine tendsto_finsetSum _ fun j _ ↦ Tendsto.const_mul _ (Tendsto.div_const ?_ _)
  refine tendsto_finsetProd _ fun i _ ↦ ?_
  simpa [mul_zero, add_zero] using hβz.add (hz0.const_mul ((n : ℝ) + α + j - i))

/-- As `δ → 0⁺`, the rescaled Hulthén radial wavefunction
`(-1)^n * δ^(-(l + 1)) * radialWavefunction N δ⁻¹ α (A δ) n l r` converges to the exact
Coulomb radial eigenfunction `coulombWavefunction N hbar μ Z e n l r`. -/
theorem tendsto_rescaled_hulthenWavefunction_coulomb {hbar μ Z e α r : ℝ}
    (hhbar : 0 < hbar) (hμ : 0 < μ) (hZ : 0 < Z) (he : e ≠ 0) (hr : 0 < r)
    (hα : α = 0 ∨ α = 1) (N : ℝ) (n l : ℕ) :
    Tendsto (fun δ ↦ (-1 : ℝ) ^ n * δ ^ (-((l : ℝ) + 1)) *
      radialWavefunction N δ⁻¹ α (2 * μ * Z * e ^ 2 / (hbar ^ 2 * δ)) n l r)
      (𝓝[>] 0) (𝓝 (coulombWavefunction N hbar μ Z e n l r)) := by
  let c₀ : ℝ := μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))
  have hc₀ : 0 < c₀ := div_pos (mul_pos (mul_pos hμ hZ) (sq_pos_of_ne_zero he))
    (mul_pos (sq_pos_of_ne_zero hhbar.ne') (by positivity))
  let β : ℝ → ℝ := fun δ ↦ 2 * hulthenEpsilonPhys hbar μ Z e δ n l
  let z : ℝ → ℝ := fun δ ↦ 1 - Real.exp (-δ * r)
  have hm : (n : ℝ) + l + 1 ≠ 0 := by positivity
  have hde_lim : Tendsto (fun δ : ℝ ↦ δ * hulthenEpsilonPhys hbar μ Z e δ n l)
      (𝓝[>] 0) (𝓝 c₀) := by
    have hlin : Tendsto (fun δ : ℝ ↦ c₀ - ((n : ℝ) + l + 1) / 2 * δ) (𝓝[>] 0) (𝓝 c₀) := by
      simpa [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := c₀)).sub
          ((tendsto_const_nhds (x := ((n : ℝ) + l + 1) / 2)).mul tendsto_id_nhdsGT_zero)
    refine hlin.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
    dsimp only
    rw [hulthenEpsilonPhys_def]
    dsimp only [c₀]
    field_simp [hhbar.ne', hμ.ne', hZ.ne', he, hδ.ne', hm]
  have hexp_lim : Tendsto (fun δ : ℝ ↦ Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r))
      (𝓝[>] 0) (𝓝 (Real.exp (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1)))) := by
    have harg : Tendsto (fun δ : ℝ ↦ -δ * hulthenEpsilonPhys hbar μ Z e δ n l * r)
        (𝓝[>] 0) (𝓝 (-(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1))) := by
      have h1 : Tendsto (fun δ : ℝ ↦ -δ * hulthenEpsilonPhys hbar μ Z e δ n l * r)
          (𝓝[>] 0) (𝓝 (-c₀ * r)) := by
        simpa [neg_mul, mul_assoc] using (hde_lim.neg).mul_const r
      rwa [show -c₀ * r = -(μ * Z * e ^ 2 / hbar ^ 2) * r / ((n : ℝ) + l + 1) by
        dsimp only [c₀]; field_simp [hhbar.ne', hm]] at h1
    exact Real.continuous_exp.continuousAt.tendsto.comp harg
  have hratio_lim : Tendsto (fun δ : ℝ ↦ (1 - Real.exp (-δ * r)) / δ) (𝓝[>] 0) (𝓝 r) :=
    tendsto_neg_mul_div_exp_sub_one hr.ne'
  have hβ_top : Tendsto β (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun δ : ℝ ↦ (2 * c₀) * δ⁻¹ - ((n : ℝ) + l + 1)) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
    refine hinv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
    dsimp only [β, c₀]
    rw [hulthenEpsilonPhys_def]
    field_simp [hhbar.ne', hμ.ne', hZ.ne', he, hδ.ne', hm]
  have hβz_lim : Tendsto (fun δ : ℝ ↦ β δ * z δ) (𝓝[>] 0)
      (𝓝 (2 * (μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))) * r)) := by
    have hprod : Tendsto (fun δ : ℝ ↦ 2 * (δ * hulthenEpsilonPhys hbar μ Z e δ n l) *
        ((1 - Real.exp (-δ * r)) / δ)) (𝓝[>] 0) (𝓝 (2 * c₀ * r)) :=
      (hde_lim.const_mul 2).mul hratio_lim
    refine hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
    dsimp only [β, z]
    field_simp [hδ.ne']
  have hjac_lim := tendsto_jacobiPoly_to_genLaguerre (2 * (l : ℝ) + 1)
    (2 * (μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))) * r) n (𝓝[>] 0) hβ_top hβz_lim
  have hfull : Tendsto (fun δ : ℝ ↦
      N * Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r) *
        ((1 - Real.exp (-δ * r)) / δ) ^ (l + 1) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 1) (β δ) n).eval (1 - 2 * z δ))
      (𝓝[>] 0) (𝓝 (coulombWavefunction N hbar μ Z e n l r)) := by
    rw [coulombWavefunction_def]
    exact ((hexp_lim.const_mul N).mul (hratio_lim.pow (l + 1))).mul hjac_lim
  refine hfull.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ ?_)
  dsimp only
  rw [radialWavefunction_hulthenPhys_eq hα hhbar.ne' hμ.ne' hZ.ne' he hδ.ne']
  have hrpow : δ ^ (-((l : ℝ) + 1)) = (δ ^ (l + 1))⁻¹ := by
    rw [Real.rpow_neg hδ.le, show (l : ℝ) + 1 = ((l + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have href : (Polynomial.jacobiPoly ℝ (2 * hulthenEpsilonPhys hbar μ Z e δ n l)
      (2 * (l : ℝ) + 1) n).eval (1 - 2 * Real.exp (-δ * r)) =
      (-1 : ℝ) ^ n * (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 1) (β δ) n).eval (1 - 2 * z δ) := by
    dsimp only [β, z]
    rw [show 1 - 2 * Real.exp (-δ * r) = -(1 - 2 * (1 - Real.exp (-δ * r))) by ring,
      Polynomial.jacobiPoly_eval_neg]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hrpow, href]
  exact (calc (-1 : ℝ) ^ n * (δ ^ (l + 1))⁻¹ *
        (N * Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r) *
          (1 - Real.exp (-δ * r)) ^ (l + 1) *
          ((-1 : ℝ) ^ n *
            (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 1) (β δ) n).eval (1 - 2 * z δ)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (N * Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r) *
            ((1 - Real.exp (-δ * r)) ^ (l + 1) * (δ ^ (l + 1))⁻¹) *
            (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 1) (β δ) n).eval (1 - 2 * z δ)) := by ring
    _ = N * Real.exp (-δ * hulthenEpsilonPhys hbar μ Z e δ n l * r) *
          ((1 - Real.exp (-δ * r)) / δ) ^ (l + 1) *
          (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 1) (β δ) n).eval (1 - 2 * z δ) := by
        rw [hsign, one_mul, div_pow, div_eq_mul_inv]).symm

/-- The Coulomb radial eigenfunction `coulombWavefunction N hbar μ Z e n l` solves the exact
Coulomb radial Schrödinger ODE at every `r > 0` with hydrogenic energy
`E = -(rydbergEnergy hbar μ Z e / (n + l + 1)^2)`. -/
theorem coulombWavefunction_solves_coulombSchrodinger {hbar μ e : ℝ}
    (hhbar : hbar ≠ 0) (hμ : μ ≠ 0) (he : e ≠ 0) (N Z : ℝ) (n l : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (coulombWavefunction N hbar μ Z e n l)) r +
      (2 * μ * (-(rydbergEnergy hbar μ Z e / ((n : ℝ) + l + 1) ^ 2) -
        coulombPotential Z e r) / hbar ^ 2 -
        (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) *
      coulombWavefunction N hbar μ Z e n l r = 0 := by
  let a : ℝ := μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))
  let L : ℝ[X] := Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a * t) * t ^ (l + 1) * L.eval (2 * a * t)
  have hm0 : (n : ℝ) + l + 1 ≠ 0 := by positivity
  have hfun : coulombWavefunction N hbar μ Z e n l = fun t ↦ N * g t := by
    ext t; rw [coulombWavefunction_def]; dsimp only [g, L, a]
    have harg : -(μ * Z * e ^ 2 / hbar ^ 2) * t / ((n : ℝ) + l + 1) =
        -(μ * Z * e ^ 2 / (hbar ^ 2 * ((n : ℝ) + l + 1))) * t := by field_simp [hhbar, hm0]
    rw [harg]; ring
  let g1 : ℝ → ℝ := fun t ↦ Real.exp (-a * t) *
    ((-a * t ^ (l + 1) + ((l : ℝ) + 1) * t ^ l) * L.eval (2 * a * t) +
      t ^ (l + 1) * (2 * a * L.derivative.eval (2 * a * t)))
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t :=
    fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have hpow1_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ (l + 1)) (((l : ℝ) + 1) * t ^ l) t :=
    fun t ↦ by simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (l + 1) t
  have hL_d : ∀ (P : ℝ[X]) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ P.eval (2 * a * s)) (2 * a * P.derivative.eval (2 * a * t)) t :=
    fun P t ↦ ((P.hasDerivAt (2 * a * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 * a))).congr_deriv (by ring)
  have hg1 : ∀ t : ℝ, HasDerivAt g (g1 t) t := fun t ↦ by
    refine (((hexp_d t).fun_mul (hpow1_d t)).fun_mul (hL_d L t)).congr_deriv ?_
    dsimp only [g1]; ring
  have hderiv1 : deriv g = g1 := funext fun t ↦ (hg1 t).deriv
  have hpow0_r : HasDerivAt (fun s : ℝ ↦ s ^ l) ((l : ℝ) * r ^ (l - 1)) r := by
    simpa using hasDerivAt_pow l r
  have hinner : HasDerivAt (fun s : ℝ ↦
      (-a * s ^ (l + 1) + ((l : ℝ) + 1) * s ^ l) * L.eval (2 * a * s) +
        s ^ (l + 1) * (2 * a * L.derivative.eval (2 * a * s)))
      ((-a * (((l : ℝ) + 1) * r ^ l) + ((l : ℝ) + 1) * ((l : ℝ) * r ^ (l - 1))) *
          L.eval (2 * a * r) +
        (-a * r ^ (l + 1) + ((l : ℝ) + 1) * r ^ l) * (2 * a * L.derivative.eval (2 * a * r)) +
        ((((l : ℝ) + 1) * r ^ l) * (2 * a * L.derivative.eval (2 * a * r)) +
          r ^ (l + 1) *
            (2 * a * (2 * a * L.derivative.derivative.eval (2 * a * r))))) r :=
    ((((hpow1_d r).const_mul (-a)).fun_add (hpow0_r.const_mul ((l : ℝ) + 1))).fun_mul
      (hL_d L r)).fun_add ((hpow1_d r).fun_mul ((hL_d L.derivative r).const_mul (2 * a)))
  have hg2 : deriv g1 r = Real.exp (-a * r) * (
      (-a * (((l : ℝ) + 1) * r ^ l) + ((l : ℝ) + 1) * ((l : ℝ) * r ^ (l - 1)) +
        a ^ 2 * r ^ (l + 1) - a * ((l : ℝ) + 1) * r ^ l) * L.eval (2 * a * r) +
      2 * (-a * r ^ (l + 1) + ((l : ℝ) + 1) * r ^ l) *
        (2 * a * L.derivative.eval (2 * a * r)) +
      r ^ (l + 1) * (2 * a) ^ 2 * L.derivative.derivative.eval (2 * a * r)) := by
    rw [((hexp_d r).fun_mul hinner).deriv]; ring
  have hd2_N : deriv (deriv (coulombWavefunction N hbar μ Z e n l)) r = N * deriv g1 r := by
    rw [hfun, show deriv (fun t ↦ N * g t) = fun t ↦ N * deriv g t from
      funext fun _ ↦ deriv_const_mul_field N, hderiv1, deriv_const_mul_field]
  have hr0 : r ≠ 0 := hr.ne'
  have hl1 : r ^ l = r ^ (l + 1) / r := by rw [pow_succ, mul_div_cancel_right₀ _ hr0]
  have hl2 : (l : ℝ) * r ^ (l - 1) = (l : ℝ) * r ^ (l + 1) / r ^ 2 := by
    cases l with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by rfl, pow_add]; field_simp [hr0]
  have hode := congrArg (Polynomial.eval (2 * a * r))
    (Polynomial.genLaguerre_ode ℝ (2 * (l : ℝ) + 1) n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] at hode
  rw [hd2_N, hg2, hl1, hl2, hfun, rydbergEnergy_eq hhbar hμ he, coulombPotential_def]
  dsimp only [g, L]
  have hcoeff : 2 * μ * (-(μ * (Z * e ^ 2) ^ 2 / (2 * hbar ^ 2) / ((n : ℝ) + l + 1) ^ 2) -
      -(Z * e ^ 2 / r)) / hbar ^ 2 = -a ^ 2 + 2 * a * ((n : ℝ) + l + 1) / r := by
    dsimp only [a]; field_simp [hhbar, hr0, hm0]; ring
  rw [hcoeff]
  have halg : N * (Real.exp (-a * r) * (
      (-a * (((l : ℝ) + 1) * (r ^ (l + 1) / r)) +
        ((l : ℝ) + 1) * ((l : ℝ) * r ^ (l + 1) / r ^ 2) +
        a ^ 2 * r ^ (l + 1) - a * ((l : ℝ) + 1) * (r ^ (l + 1) / r)) *
        (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval (2 * a * r) +
      2 * (-a * r ^ (l + 1) + ((l : ℝ) + 1) * (r ^ (l + 1) / r)) *
        (2 * a * (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).derivative.eval (2 * a * r)) +
      r ^ (l + 1) * (2 * a) ^ 2 *
        (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).derivative.derivative.eval (2 * a * r))) +
      (-a ^ 2 + 2 * a * ((n : ℝ) + l + 1) / r - (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) *
      (N * (Real.exp (-a * r) * r ^ (l + 1) *
        (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval (2 * a * r))) =
      (N * Real.exp (-a * r) * r ^ (l + 1) * (2 * a / r)) *
        (2 * a * r *
          (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).derivative.derivative.eval (2 * a * r) +
        (2 * (l : ℝ) + 1 + 1 - 2 * a * r) *
          (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).derivative.eval (2 * a * r) +
        (n : ℝ) * (Polynomial.genLaguerre ℝ (2 * (l : ℝ) + 1) n).eval (2 * a * r)) := by
    field_simp [hr0]; ring
  rw [halg, hode, mul_zero]

/-- Counterexample showing that at `N = 1, hbar = 1, μ = 1, Z = 1, e = 1, n = 1, l = 0, r = 1`,
the literal Coulomb wavefunction formula `coulombWavefunctionLit` diverges to `+∞` as `δ → 0⁺`,
so it fails to converge to `coulombWavefunction 1 1 1 1 1 1 0 1 = exp (-1 / 2)`. -/
theorem coulombWavefunctionLit_diverges_counterexample :
    Tendsto (fun δ ↦ coulombWavefunctionLit 1 1 1 1 1 δ 1 0 1) (𝓝[>] 0) atTop ∧
      coulombWavefunction 1 1 1 1 1 1 0 1 = Real.exp (-(1 / 2 : ℝ)) ∧
      ¬ Tendsto (fun δ ↦ coulombWavefunctionLit 1 1 1 1 1 δ 1 0 1) (𝓝[>] 0)
        (𝓝 (coulombWavefunction 1 1 1 1 1 1 0 1)) := by
  have hlit_eq : ∀ δ : ℝ, δ ≠ 0 →
      coulombWavefunctionLit 1 1 1 1 1 δ 1 0 1 =
        Real.exp (-(1 / 2 : ℝ)) * (δ⁻¹ + (2 + 3 * δ)) := by
    intro δ hδ
    rw [coulombWavefunctionLit_def, Polynomial.jacobiPoly_one]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, mul_one, one_mul, one_pow,
      zero_add, pow_one, mul_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [show -(1 / (1 : ℝ)) / (1 + 1) = -(1 / 2 : ℝ) by norm_num]
    field_simp [hδ]; ring
  have hinv_add : Tendsto (fun δ : ℝ ↦ δ⁻¹ + (2 + 3 * δ)) (𝓝[>] 0) atTop := by
    have hcont : Tendsto (fun δ : ℝ ↦ 2 + 3 * δ) (𝓝[>] 0) (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        ((tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_id_nhdsGT_zero)
    exact tendsto_inv_nhdsGT_zero.atTop_add hcont
  have htend : Tendsto (fun δ ↦ coulombWavefunctionLit 1 1 1 1 1 δ 1 0 1) (𝓝[>] 0) atTop := by
    refine (hinv_add.const_mul_atTop (Real.exp_pos (-(1 / 2 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hlit_eq δ hδ.ne').symm
  have htrue : coulombWavefunction 1 1 1 1 1 1 0 1 = Real.exp (-(1 / 2 : ℝ)) := by
    rw [coulombWavefunction_def, Polynomial.genLaguerre_one]
    simp only [Nat.cast_one, Nat.cast_zero, add_zero, mul_one, one_mul, one_pow,
      zero_add, pow_one, mul_zero, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  exact ⟨htend, htrue, not_tendsto_nhds_of_tendsto_atTop htend _⟩

end CoulombWavefunctionsAndErratum6

end Papers.arxiv_1110_3153
