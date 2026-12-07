# Formalization of `arXiv:1110.3153v1`: Approximated $l$-States of the Manning–Rosen Potential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximated l-states of the Manning-Rosen potential by Nikiforov-Uvarov method*
- **Author(s)**: Sameer M. Ikhdair
- **Copyright**: Copyright © 2011 Sameer M. Ikhdair (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1110.3153 (`arXiv:1110.3153v1`); DOI: https://doi.org/10.5402/2012/201525; ISRN-Math. Phys., v..2012 (2012) 201525-20
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This directory formalizes the mathematical definitions, analytical derivations, bound-state spectrum, $L^2((0, \infty))$ eigenfunctions, normalization formulas, and Hulthén/Coulomb/$s$-wave reductions of Sameer M. Ikhdair, *"Approximated $l$-states of the Manning-Rosen potential by Nikiforov-Uvarov method"* (`arXiv:1110.3153v1`, compiled source `mr-rev.tex`) in Lean 4 inside `namespace Papers.arxiv_1110_3153`.

- **Canonical carriers reused**:
  - `PaperLib.Analysis.ODE.NikiforovUvarov` (`NikiforovUvarov.generalizedHypergeomOp`, `NikiforovUvarov.hypergeomOp`, `NikiforovUvarov.pearsonWeight`, `NikiforovUvarov.canonicalSol`, `NikiforovUvarov.expCoord`, `NikiforovUvarov.radialCanonicalSol`, plus `eigenvalue_eq_of_poly_hypergeom`, `rodrigues_eq_factorial_mul_jacobiPoly`, `radialCanonicalSol_ode`, `tendsto_radialCanonicalSol_*`, `memLp_radialCanonicalSol`).
  - `PaperLib.Analysis.OrthogonalPolynomials.Jacobi` (`Polynomial.jacobiPoly`, `jacobiPoly_eq_sum_sub_one`, `jacobiPoly_eval_neg`, `integral_jacobiPoly_sq`, `integral_jacobiWeight_mul_poly_eq_zero`).
  - `PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre` (`Polynomial.genLaguerre`, `genLaguerre_ode`).
  - `PaperLib.Analysis.SpecialFunctions.{GaussHypergeomSum, GammaBinomial}` and `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation` (`Real.betaIntegral_eq_gamma_div`, `Real.gammaChoose`, `Real.hasSum_ordinaryHypergeometricCoefficient`).
  - `PaperLib.Analysis.Asymptotics.PowerLawAnsatz` (`Real.expAnsatzBasis`, `Real.isBigO_expAnsatzPoly_two`, `Real.exists_uniform_bound_expAnsatzBasis`).
- **Formalization notes**: Six compiled-source statement discrepancies are documented with counterexamples and repairs under standard Lean axioms in [Formalization Notes](#formalization-notes) (none affect the main bound-state energy spectrum or normalized eigenfunctions).
- **Non-theorem source content**: Section 4 and Tables 1–3 (`mr-rev.tex:497–508, 860–1060`) contain numerical decimal comparisons for molecular parameters (`HCl`, `CH`, `LiH`, `CO`), and Figures 1–2 (`mr-rev.tex:113–115, 153–154, 850–859`) depict visual plots of the potential and centrifugal approximations. All underlying analytical formulas—including the exact $O(r^2)$ error and $-(12 b^2)^{-1}$ shift of the Greene–Aldrich approximation noted in Section 6 (`mr-rev.tex:612–615`)—are formally proved, while the decimal benchmark tables and visual figures are not tabulated as floating-point approximations. (Note also the minor prose typography at `mr-rev.tex:294` writing $\Delta = a_1 z^2 + a_2 z + a_3 = 0$ for the quadratic discriminant $\Delta = a_2^2 - 4a_1 a_3 = 0$, whose mathematical content is captured by `nu_discriminant_eq_zero_iff`.)

---

## Module Map

- [Papers/arxiv_1110_3153.lean](Papers/arxiv_1110_3153/) — Root umbrella module exporting all five submodules.
- [Defs.lean](Papers/arxiv_1110_3153/Defs.lean) — Definitions and definitional/`simp` APIs for the Manning–Rosen potential, radial Schrödinger and Greene–Aldrich operators, Nikiforov–Uvarov polynomials, repaired/literal energy and normalization formulas, Hulthén/Coulomb quantities, and radial wavefunctions.
- [Potential.lean](Papers/arxiv_1110_3153/Potential.lean) — Section 1 and Section 6 analytic properties of the Manning–Rosen potential ($\alpha \leftrightarrow 1 - \alpha$ invariance, derivatives, critical point $r_0$, global minimum vs. $\alpha = 3/4$ non-existence of positive critical points, Formalization Notes 1–2) and exact $O(r^2)$ / $L^\infty$ bounds and constant shift for the Greene–Aldrich centrifugal approximation.
- [NikiforovUvarovSolve.lean](Papers/arxiv_1110_3153/NikiforovUvarovSolve.lean) — Section 2 Nikiforov–Uvarov reduction, polynomial quantization, general Rodrigues ODE, and Section 3 radial-to-hypergeometric coordinate transform, discriminant, $\alpha \leftrightarrow 1 - \alpha$ spectrum invariance, critical coupling $A_c$, repaired Eq. (25) with Formalization Note 3 counterexample, radial ODE satisfaction, boundary vanishing, $L^2((0, \infty))$ integrability, and `2p`-state non-vacuity witness.
- [Normalization.lean](Papers/arxiv_1110_3153/Normalization.lean) — Section 3 normalization change of variables, binomial and hypergeometric Jacobi expansions, Euler Beta integral and Gauss summation evaluation (with Formalization Note 4 witness), repaired double-sum formula `normIntegralSum` (with Formalization Note 5 counterexamples), closed-form $L^2$ norm, positivity, and unit normalization `integral_radialWavefunction_sq_normalized`.
- [SpecialCases.lean](Papers/arxiv_1110_3153/SpecialCases.lean) — Section 5 reductions to the Hulthén potential ($\alpha = 0, 1$), exact $s$-wave ($l = 0$) radial Schrödinger equation solutions, physical and atomic units, Yukawa and Coulomb potential/energy limits, algebraic Jacobi-to-Laguerre polynomial limit, exact Coulomb radial Schrödinger ODE verification, and Formalization Note 6 divergence counterexample.
- [Formalization Notes](#formalization-notes) — Detailed log of the six compiled-source discrepancies, counterexamples, and repairs.

---

## Verification Commands

Run on the repository root (`HEAD`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1110_3153'
lake exe axioms --module 'Papers.arxiv_1110_3153'
```

## Formalization Notes

This section records compiled-source statement discrepancies encountered while formalizing Sameer M. Ikhdair, *"Approximated $l$-states of the Manning-Rosen potential by Nikiforov-Uvarov method"* (`arXiv:1110.3153v1`, DOI [`10.5402/2012/201525`](https://doi.org/10.5402/2012/201525); compiled source `mr-rev.tex`), together with Lean 4 counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired definitions and theorems in `namespace Papers.arxiv_1110_3153`.

None of the six items below affect the central Manning–Rosen bound-state energy spectrum or normalized eigenfunctions, and all repaired derivations go through in full.

---

### 1. Omitted Physical Prefactor in Alternative Potential Form (Section 1, Eq. (2))

- **Compiled source**: `mr-rev.tex:126–130` (`arXiv:1110.3153v1`).
- **Source statement**: Writes
  $$V(r) = -\frac{C e^{-r/b} + D e^{-2r/b}}{(1 - e^{-r/b})^2}, \qquad C = A, \qquad D = -A - \alpha(\alpha - 1).$$
- **Discrepancy**: Comparing with Eq. (1) (`mr-rev.tex:105–108`), the overall kinetic-length prefactor $\hbar^2/(2\mu b^2)$ is omitted.
- **Formalized counterexample & repair** (`Papers/arxiv_1110_3153/Potential.lean`):
  - Counterexample: `Papers.arxiv_1110_3153.manningRosenPotential_eq_CD_counterexample` proves `manningRosenPotential 1 1 1 1 2 1 ≠ manningRosenPotentialCD 1 2 (-2) 1` (since `manningRosenPotential` carries `1 / 2` while `manningRosenPotentialCD` does not).
  - Repair: `Papers.arxiv_1110_3153.manningRosenPotential_eq_prefactor_mul_CD` proves `manningRosenPotential hbar μ b α A r = (hbar ^ 2 / (2 * μ * b ^ 2)) * manningRosenPotentialCD b A (-A - α * (α - 1)) r` for `b ≠ 0` and `r ≠ 0`.

---

### 2. Critical Point, Unit-Mass Minimum Value, and Second Derivative (Section 1, Eq. (3))

- **Compiled source**: `mr-rev.tex:134–147` (`arXiv:1110.3153v1`).
- **Source statement**: States $V(r_0) = -\frac{A^2}{4\kappa b^2 \alpha(\alpha - 1)}$ at $r_0 = b \ln[1 + \frac{2\alpha(\alpha - 1)}{A}]$, gives the $\hbar = \mu = 1$ example $V(r_0) = -\frac{\alpha}{16 b^2 (\alpha - 1)}$ for $\alpha = 0.75$ with $A > 3/8$, and prints Eq. (3) as
  $$\left.\frac{d^2 V}{dr^2}\right|_{r=r_0} = \frac{A^2 [A + 2\alpha(\alpha - 1)]^2}{8 b^4 \alpha^3 (\alpha - 1)^3}.$$
- **Discrepancies**:
  1. Eq. (3) omits the prefactor $\hbar^2/(2\mu)$, so even at $\hbar = \mu = 1$ the denominator is $16 b^4 \alpha^3 (\alpha - 1)^3$ rather than $8 b^4 \alpha^3 (\alpha - 1)^3$.
  2. The $\hbar = \mu = 1$ formula $-\alpha / (16 b^2 (\alpha - 1))$ omits the quadratic dependence on $A$ present in $V(r_0) = -\hbar^2 A^2 / (8 \mu b^2 \alpha(\alpha - 1))$, disagreeing already at the paper's local parameter choice $\alpha = 3/4, A = 1 > 3/8$ where $V(r_0) = 2/3 \neq 3/16$ (note also that matching $4\kappa$ against $8\mu/\hbar^2$ requires $\kappa = 2\mu/\hbar^2$).
  3. For $\alpha = 3/4 \in (0, 1)$ and $A > 3/8$, $1 + 2\alpha(\alpha - 1)/A = 1 - 3/(8A) \in (0, 1)$, so $r_0 < 0$ lies outside $(0, \infty)$, $V''(r_0) < 0$ (a local maximum on $(-\infty, 0)$ rather than a minimum), and $V'(r) > 0$ everywhere on $(0, \infty)$ (consistent with the monotone curve in Figure 1(a)). A genuine global minimum at $r_0 > 0$ on $(0, \infty)$ occurs when $\alpha(\alpha - 1) > 0$ (for example, $\alpha = 1.5$) and $A > 0$.
- **Formalized counterexamples & repairs** (`Papers/arxiv_1110_3153/Potential.lean`):
  - Counterexamples: `manningRosenSecondDeriv_ne_lit_at_unit`, `manningRosenMinValue_unit_ne_lit`, `manningRosenCriticalPoint_neg_of_alpha_three_fourths`, `manningRosenSecondDeriv_neg_of_alpha_three_fourths`, `deriv_deriv_manningRosenPotential_neg_of_alpha_three_fourths`, and `deriv_manningRosenPotential_pos_of_alpha_three_fourths`.
  - Repairs: `hasDerivAt_manningRosenPotential`, `deriv_manningRosenPotential_at_criticalPoint`, `manningRosenPotential_at_criticalPoint`, `hasDerivAt_deriv_manningRosenPotential_at_criticalPoint`, `manningRosenCriticalPoint_pos`, `manningRosenSecondDeriv_pos`, `manningRosenPotential_ge_minValue`, `manningRosenPotential_eq_minValue_iff`, and `half_add_alpha_mul_sub_one_pos_iff`.

---

### 3. Sign Inversion in the Dimensionless Energy Parameter $\varepsilon$ (Section 3, Eq. (25))

- **Compiled source**: `mr-rev.tex:330–335` (`arXiv:1110.3153v1`).
- **Source statement**: Solves $\lambda = \lambda_n$ (Eqs. (23)–(24)) and prints
  $$\varepsilon = \frac{(n + 1)^2 + l(l + 1) + (2n + 1)\Lambda - A}{2(n + 1 + \Lambda)}.$$
- **Discrepancy**: The numerator has the opposite sign from the solution of Eqs. (23)–(24) and yields $\varepsilon < 0$ for bound states ($A > A_c$), contradicting Eq. (14) ($\varepsilon = \sqrt{-2\mu b^2 E_{nl}/\hbar^2} > 0$) and Eq. (53) in Section 5. Because Eq. (26) squares $\varepsilon$, the energy spectrum formula Eq. (26) is unaffected.
- **Formalized counterexample & repair** (`Papers/arxiv_1110_3153/NikiforovUvarovSolve.lean`):
  - Counterexample: `Papers.arxiv_1110_3153.nuEnergyParamLit_counterexample` verifies at $\alpha = 0, A = 10 > A_c = 4, n = 0, l = 1$ that `nuEnergyParamLit 0 10 0 1 = -3 / 2 < 0` and fails the $\lambda = \lambda_n$ quantization identity.
  - Repair: `Papers.arxiv_1110_3153.nuEnergyParam` satisfies `nu_quantization_iff`, `nuEnergyParam_pos_iff_gt_criticalCoupling`, `energyLevel_eq_neg_sq_nuEnergyParam`, and all radial ODE, boundary-decay, and $L^2((0, \infty))$ theorems.

---

### 4. Spurious Positivity Hypothesis in Gauss's Summation Theorem (Section 3, Eq. (42))

- **Compiled source**: `mr-rev.tex:455–466` (`arXiv:1110.3153v1`).
- **Source statement**: States Gauss's summation formula for ${}_2F_1(\alpha_0, \beta_0 : \gamma_0; 1)$ under the conditions $\operatorname{Re}(\gamma_0 - \alpha_0 - \beta_0) > 0$ and $\operatorname{Re}(\gamma_0) > \operatorname{Re}(\beta_0) > 0$, then immediately evaluates Eq. (43) at $\beta_0 = -p - 2\Lambda - 2$.
- **Discrepancy**: The condition $\operatorname{Re}(\gamma_0) > \operatorname{Re}(\beta_0) > 0$ is both unnecessary for Gauss's theorem at $z = 1$ (which requires $\operatorname{Re}(\gamma_0 - \alpha_0 - \beta_0) > 0$ and $\gamma_0 \notin \mathbb{Z}_{\le 0}$) and violated by $\beta_0 = -p - 2\Lambda - 2 < 0$ for all $p \in \mathbb{N}$ and $\Lambda > -1$.
- **Formalized witness & repair** (`Papers/arxiv_1110_3153/Normalization.lean`):
  - Witness: `Papers.arxiv_1110_3153.normBetaIntegral_beta_neg` proves `-(p : ℝ) - 2 * lam - 2 < 0` for all `p : ℕ` and `-1 < lam`.
  - Repair: `ordinaryHypergeometric_one_eq_gamma`, `ordinaryHypergeometric_one_mul_gamma_div_eq_integral`, `ordinaryHypergeometric_one_div_eq_beta_integral`, and `normBetaIntegral_eq` establish Eqs. (40)–(43) under the exact Gauss hypotheses.

---

### 5. Missing Denominator Factor $(n + 2\varepsilon + r - p)$ in the Normalization Sum (Section 3, Eqs. (44) & (46))

- **Compiled source**: `mr-rev.tex:472–495` (`arXiv:1110.3153v1`).
- **Source statement**: Substitutes Eq. (43) into Eq. (38) and writes the normalization double sum `s(n)` with $\Gamma(n + 2\varepsilon + r - p + 1)$ in the numerator of each summand while omitting $(n + 2\varepsilon + r - p)$ from the denominator.
- **Discrepancy**: Because $\Gamma(z + 1) / z = \Gamma(z)$, dropping $(n + 2\varepsilon + r - p)$ from the denominator leaves an extra factor of $(n + 2\varepsilon + r - p)$ in each summand, breaking the unit $L^2((0, \infty))$ normalization $N_{nl} = 1/\sqrt{s(n)}$ even at $n = 0$.
- **Formalized counterexamples & repairs** (`Papers/arxiv_1110_3153/Normalization.lean`):
  - Counterexamples: `Papers.arxiv_1110_3153.normIntegralSumLit_counterexample` proves at `b = 1, ε = 1, Λ = 0, n = 0` that `normIntegralSumLit 1 1 0 0 = 1 / 6` while `normIntegralCore 1 1 0 0 = 1 / 12`, so `(Real.sqrt (normIntegralSumLit 1 1 0 0))⁻¹ ^ 2 * normIntegralCore 1 1 0 0 = 1 / 2 ≠ 1`; `Papers.arxiv_1110_3153.radialWavefunction_normIntegralSumLit_ne_one` verifies this directly on the $L^2((0, \infty))$ integral of `radialWavefunction` for `b = 1, α = 0, A = 3, n = 0, l = 0`.
  - Repairs: `normIntegralSum` restores `(n + 2 * ε + r - p)` via `Real.Gamma (n + 2 * ε + r - p)`, with `normIntegralCore_eq_normIntegralSum`, `normIntegralCore_closed_form`, and `integral_radialWavefunction_sq_normalized` ($= 1$).

---

### 6. Divergence of the Literal Coulomb-Limit Wavefunction Formula (Section 5, Unnumbered Display)

- **Compiled source**: `mr-rev.tex:579–583` (`arXiv:1110.3153v1`).
- **Source statement**: Writes the Coulomb limit of Eq. (52) as
  $$R_{nl} = N_{nl} \exp\left[-\frac{\mu Z e^2}{\hbar^2}\frac{r}{n + l + 1}\right] r^{l+1} P_n^{\left(\frac{2\mu Z e^2}{\hbar^2 \delta (n + l + 1)}, 2l + 1\right)}(1 + 2\delta r).$$
- **Discrepancy**: In Eq. (52), $1 - 2e^{-\delta r} = -1 + 2\delta r + O(\delta^2)$ approaches $-1$ rather than $1 + 2\delta r$. After using the Jacobi reflection symmetry $P_n^{(2\varepsilon, 2l + 1)}(-x) = (-1)^n P_n^{(2l + 1, 2\varepsilon)}(x)$ and rescaling by $(-1)^n \delta^{-(l + 1)}$, the Hulthén radial wavefunction converges as $\delta \to 0^+$ to the exact hydrogenic Laguerre wavefunction `coulombWavefunction`. In contrast, retaining $\delta^{-1}$ in the first Jacobi index and evaluating at $1 + 2\delta r \to 1$ causes `coulombWavefunctionLit` to diverge to $+\infty$ as $\delta \to 0^+$ for $n \ge 1$.
- **Formalized counterexample & repairs** (`Papers/arxiv_1110_3153/SpecialCases.lean`):
  - Counterexample: `Papers.arxiv_1110_3153.coulombWavefunctionLit_diverges_counterexample` proves at `N = 1, hbar = 1, μ = 1, Z = 1, e = 1, n = 1, l = 0, r = 1` that `Tendsto (fun δ ↦ coulombWavefunctionLit 1 1 1 1 1 δ 1 0 1) (𝓝[>] 0) atTop`, whereas `coulombWavefunction 1 1 1 1 1 1 0 1 = Real.exp (-(1 / 2))`.
  - Repairs: `tendsto_jacobiPoly_to_genLaguerre`, `tendsto_rescaled_hulthenWavefunction_coulomb`, and `coulombWavefunction_solves_coulombSchrodinger` (proving `coulombWavefunction` solves the exact Coulomb radial Schrödinger ODE at every $r > 0$).
