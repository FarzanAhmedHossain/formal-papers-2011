# Formalization of `arXiv:1112.5480v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical results in Hao Wang, *"A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain"*, [`arXiv:1112.5480v1`](https://arxiv.org/abs/1112.5480).

## Source & Attribution

- **Title**: *A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain*
- **Author**: Hao Wang
- **Source**: [`arXiv:1112.5480v1`](https://arxiv.org/abs/1112.5480) (`APosteriori.tex`)
- **Copyright & License**: Original paper copyright © 2011 Hao Wang, distributed under the [Creative Commons Attribution 3.0 Unported License (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Adaptation & Disclaimers (CC BY 3.0 Sections 5–6)**: This repository directory contains an AI-generated Lean 4 adaptation translating and proving the paper's definitions, lemmas, propositions, and theorems on shared canonical `Mathlib` and `TauCeti` carriers, with formal counterexamples and sharpened statements documented in [Formalization Notes](#formalization-notes). The adapted work is provided without warranties of any kind (express or implied), and no endorsement by the original author is implied.

## Scope

- All mathematical definitions, lemmas, theorems, and appendices from Sections 2–5 and Appendices A–C of `arXiv:1112.5480v1` are formalized inside `namespace Papers.arxiv_1112_5480` under standard Lean axioms (`#print axioms`), with zero `sorry`s. Theorem and lemma numbering throughout this directory follows the compiled numbering of `APosteriori.tex`, which shares a single sequential counter across all `theorem` and `lemma` environments (`Theorem 1`, `Lemma 2`–`Lemma 4`, `Theorem 5`, `Lemma 6`–`Lemma 7`, `Theorem 8`, `Lemma 9`–`Lemma 15`, `Theorem 16`).
- From Section 6 (*Numerical Experiments*), the Morse potential (`morsePotential`, `IsInteractionPotential`), benchmark external force (`benchForce`, `N = 8193` and all odd `3 ≤ N`), relative error metrics (`relErrorDeformation`, `relErrorEnergy`), quasi-optimal mesh-size formula (`quasiOptimalMeshSize`), adaptive indicators and Dörfler bulk-marking guarantees (`deformationElemIndicator`, `deformationElemIndicator_error_le`, `energyElemIndicator`, `energyElemIndicator_error_le`, `exists_dorflerMarkCondition`), and joint non-vacuity of Theorem 8, Lemma 9, and Lemma 10 (`morse_main_estimates_nonvacuous`) are formalized; numerical solver runs, tables, and plotted curves are outside scope.
- In Section 6 (`APosteriori.tex`, line 1845, Eq. (6.1)), the displayed formula prints $y'_a - Fx$ where the surrounding prose (lines 1840–1841) specifies $y'_a - F$; `relErrorDeformation` formalizes the intended gradient difference `deriv y_a x - F` (see [Formalization Notes](#formalization-notes), Entry 11).
- Several inequalities and crossing-bond formulas printed in `arXiv:1112.5480v1` contain typographical, indexing, or mesh-alignment discrepancies refuted by formal Lean counterexamples or resolved by explicit hypotheses; see [Formalization Notes](#formalization-notes) for the complete catalog pairing each note with its repaired theorem.

## Module Overview

| Paper Section / Appendix | Module | Key Declarations |
| --- | --- | --- |
| Appendix B (Lemma 12) | [`IntervalApproximation.lean`](Papers/arxiv_1112_5480/IntervalApproximation.lean) | `endpointSlope`, `endpointAffineInterp`, `IsH1OnInterval`, `integral_sub_deriv_endpointAffineInterp_sq_le` |
| Section 2.2 (Eq. (2.12)) & Appendix B (Lemma 11) | [`PeriodicApproximation.lean`](Papers/arxiv_1112_5480/PeriodicApproximation.lean) | `IsH1Periodic`, `periodicP1ShiftInterp`, `integral_periodicP1ShiftDeriv_sq_eq_sum`, `integral_periodicP1ShiftDeriv_sq_le` |
| Section 2.2 & Appendix C (Lemmas 13–15, Theorem 16) | [`DiscreteSobolev.lean`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) | `prePoincare_pointwise`, `discretePoincare_{l1,linf,l2}`, `discreteFriedrichs_{l1,linf,l2}`, `boundOnIntErr_{l1,linf,trapezoidal_l1}` |
| Sections 2.1 & 3.1 | [`AtomisticModel.lean`](Papers/arxiv_1112_5480/AtomisticModel.lean) | `IsAtomisticDisp`, `IsAtomisticDeform`, `IsInteractionPotential`, `Bond`, `atomStoredEnergy`, `atomTotalEnergy`, `IsAtomisticSolution`, `atomVariationalEq` |
| Sections 2.3 & 3.2 | [`QCModel.lean`](Papers/arxiv_1112_5480/QCModel.lean) | `QCMesh`, `QCMesh.AtomInteriorAligned`, `qcInterp`, `IsQCDisp`, `IsQCDeform`, `qcStoredEnergy`, `sum_bond_integral_periodic_eq`, `qcStoredEnergyDeriv_linear_eq_zero` |
| Sections 2.3 & 3.1 | [`Variational.lean`](Papers/arxiv_1112_5480/Variational.lean) | `qcVariationalEq`, `projAtomToQC`, `projDeformQCToAtom`, `atomH1Norm`, `dualH1Norm`, `dualH1Norm_eq_sSup_unitSphere` |
| Section 3.3 (Eqs. (3.32)–(3.33)) | [`RefinedMesh.lean`](Papers/arxiv_1112_5480/RefinedMesh.lean) | `refinedNodes`, `refinedInterp`, `refinedPairing`, `qcExtPairing_sub_atomExtPairing_eq_split` |
| Section 3.3 (Lemma 3) | [`QCInterpError.lean`](Papers/arxiv_1112_5480/QCInterpError.lean) | `continuumElements`, `tildeH`, `abs_refinedPairing_qcInterp_sub_le` |
| Section 3.3 (Lemma 4) | [`QuadratureError.lean`](Papers/arxiv_1112_5480/QuadratureError.lean) | `hatHSq`, `discreteSecondDeriv_mul_of_affine`, `abs_qcExtPairing_sub_refinedPairing_le` |
| Section 3.3 (Lemma 2 & Remark 1) | [`RefinedPairingError.lean`](Papers/arxiv_1112_5480/RefinedPairingError.lean) | `nonAlignedQCNodes`, `abs_refinedPairing_sub_atomExtPairing_le`, `lemmaResGraExEn1_continuous_counterexample` |
| Section 3.3 (Theorem 5) | [`ExternalResidual.lean`](Papers/arxiv_1112_5480/ExternalResidual.lean) | `dualH1Norm_externalForceResidual_le_sum`, `externalElemIndicatorSq`, `externalResidualEstimator`, `dualH1Norm_externalForceResidual_le` |
| Section 3.3 (Theorem 5 counterexample) | [`ExternalCounterexample.lean`](Papers/arxiv_1112_5480/ExternalCounterexample.lean) | `externalResidual_paperFormula_counterexample` |
| Section 3.2 (Eq. (3.16)) | [`BondResidualSplit.lean`](Papers/arxiv_1112_5480/BondResidualSplit.lean) | `qcElemSlope`, `storedEnergyResidual_eq_sum_bondStoredResidual`, `bondStoredResidual_eq_zero_of_subset_{atomRegion,contElem}` |
| Section 3.2 & Appendix A | [`BondCrossing.lean`](Papers/arxiv_1112_5480/BondCrossing.lean) | `activeNodes`, `interiorContNodes`, `crossingBond`, `activeNode_shift_spacing`, `sum_bond_eq_sum_crossing_split` |
| Section 3.2 & Appendix A | [`CrossingBondSplit.lean`](Papers/arxiv_1112_5480/CrossingBondSplit.lean) | `modAtomBond_energy_split`, `modAtomBond_atom_cont_split`, `interiorContNode_crossing_split` |
| Section 3.2 & Appendix A | [`InterfaceBondSplit.lean`](Papers/arxiv_1112_5480/InterfaceBondSplit.lean) | `laNode_crossing_split`, `raNode_crossing_split`, `activeNodeJump`, `laNode_crossing_residual`, `raNode_crossing_residual` |
| Section 3.2 (Theorem 1) | [`StoredResidual.lean`](Papers/arxiv_1112_5480/StoredResidual.lean) | `storedEnergyResidual_eq_sum_crossing_jump`, `storedElemIndicatorSq`, `storedResidualEstimator`, `dualH1Norm_storedEnergyResidual_le`, `storedResidual_{paperSign,paperContSign,overlap}_counterexample` |
| Section 4 (Lemmas 6–7) | [`Stability.lean`](Papers/arxiv_1112_5480/Stability.lean) | `derivSupNorm`, `stabilityConst`, `hessianLipConst`, `atomHessian_ge_stabilityConst_mul_normSq`, `abs_atomHessian_sub_le` |
| Sections 5.1 & 5.2 (Theorem 8, Lemma 9) | [`ErrorEstimates.lean`](Papers/arxiv_1112_5480/ErrorEstimates.lean) | `abs_atomH1Norm_error_le`, `energyLipConst`, `abs_atomTotalEnergy_sub_le`, `lemma9_M3_counterexample` |
| Section 5.2 & Appendix A (Lemma 10) | [`EnergyEstimates.lean`](Papers/arxiv_1112_5480/EnergyEstimates.lean) | `energyStoredElemIndicator`, `energyExtElemIndicator`, `abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le`, `abs_atomTotalEnergy_sol_sub_qcTotalEnergy_le` |
| Section 5.2 & Appendix A (Lemma 10 counterexamples) | [`EnergyCounterexample.lean`](Papers/arxiv_1112_5480/EnergyCounterexample.lean) | `paperJumpEnergyLa1`, `paperJumpEnergyCont2`, `paperJumpEnergyRa2`, `lemma10_{paperJump,signedIndicator,contOnlyExt}_counterexample` |
| Section 6 | [`Numerics.lean`](Papers/arxiv_1112_5480/Numerics.lean) | `morsePotential`, `isInteractionPotential_morse`, `benchForce`, `relErrorDeformation`, `relErrorEnergy`, `deformationElemIndicator`, `energyElemIndicator`, `energyElemIndicator_error_le`, `exists_dorflerMarkCondition` |
| Section 6 (Non-vacuity) | [`MorseNonVacuity.lean`](Papers/arxiv_1112_5480/MorseNonVacuity.lean) | `morseMesh12`, `isAtomisticSolution_morseFive`, `isQCSolution_morseFive`, `morse_main_estimates_nonvacuous` |

## Formalization Notes

This section records mathematical discrepancies, typographical/indexing slips, and explicit mesh-regularity clarifications identified while formalizing `APosteriori.tex` of Hao Wang, *"A Posteriori Error Estimates for Energy-Based Quasicontinuum Approximations of a Periodic Chain"* (`arXiv:1112.5480v1`). Every discrepancy below is repairable without altering the paper's core conclusions or asymptotic convergence rates, and each formula discrepancy is paired with a formal Lean 4 counterexample on genuine admissible objects together with the corresponding sharp repaired theorem.

### 1. Discrete Friedrichs $\ell^\infty$ Bound (Lemma 15, Appendix C)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Lemma 15, Eq. (C.3), lines 2557–2559.
- **Discrepancy**: The mesh-size factor $\max_{2 \le i \le L-1} \max\{\varepsilon^0_i, \varepsilon^1_i\}$ in the discrete $\ell^\infty$ Friedrichs inequality omits the final edge $\varepsilon^1_L$ ($i = L$, zero-indexed $k = M - 1$ where $M = L - 1$). When $\varepsilon^1_L$ is much larger than all earlier steps, the stated upper bound can be strictly smaller than $\|f\|_{\ell^\infty}$.
- **Counterexample**: [`discreteFriedrichs_linf_counterexample`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) on a 4-node grid (`ε₀ = ![1, 1, 1, 1]`, `ε₁ = ![1, 1, 100]`, `f = ![0, 1, 2, 0]`).
- **Repaired statement**: [`discreteFriedrichs_linf`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) and [`discreteFriedrichs_linf_sharp`](Papers/arxiv_1112_5480/DiscreteSobolev.lean), taking the maximum over all $M$ edges $\varepsilon^1_k$ (matching the proof at lines 2574–2583), with `discreteFriedrichs_linf_sharp` achieving constant $\frac{1}{2} M \max_k \varepsilon^1_k$ (`(1 / 2) * (M : ℝ) * finMax ε₁`, and `discreteFriedrichs_l1_sharp` achieving $\frac{1}{2} M \max_{1 \le i \le M - 1} \varepsilon^0_i$).

### 2. Discrete Affine Interpolation Error (Theorem 16, Appendix C)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Theorem 16, Eqs. (C.4)–(C.5), lines 2602 and 2613–2615.
- **Discrepancy**: First, line 2602 defines the linear interpolation weights $F_i$ using dual steps $\varepsilon^0_k$ instead of primal steps $\varepsilon^1_k$, so discrete affine functions ($D^2 f = 0$) need not satisfy $f_i = F_i$ (the proof at lines 2621–2633 uses primal steps so $F'' = 0$). Second, lines 2613–2615 omit the square on $\max(\varepsilon^1, \varepsilon^2)$ in the $p = 1$ and $p = \infty$ bounds, leaving the upper bound dimensionally mismatched (`ε¹ * ε² / ∑ ε¹`) and smaller than $\|f - F\|_{\ell^p}$ on scaled meshes.
- **Counterexample**: [`boundOnIntErr_counterexample`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) (both parts proved on genuine positive grids).
- **Repaired statement**: [`boundOnIntErr_l1`](Papers/arxiv_1112_5480/DiscreteSobolev.lean), [`boundOnIntErr_linf`](Papers/arxiv_1112_5480/DiscreteSobolev.lean), and [`boundOnIntErr_trapezoidal_l1`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) using primal steps $\varepsilon^1_k$ in `discreteAffineInterp` and the quadratic factor `(max (finMax ε₁) (finMax ε₂)) ^ 2`, together with the sharp per-$p$ estimates [`boundOnIntErr_l1_sharp`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) (weight factor `interiorMax ε₀ * (finMax ε₁) ^ 2` with `(m + 1) ^ 3`) and [`boundOnIntErr_linf_sharp`](Papers/arxiv_1112_5480/DiscreteSobolev.lean) (weight factor `(finMax ε₁) ^ 2 * finMax ε₂` with `(m + 1) ^ 3`).

### 3. Stored-Energy Residual Sign Cancellation (Theorem 1 proof, Eq. (3.21), Section 3.2)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Theorem 1 proof, Eqs. (3.21)–(3.30), lines 952–959 and 989–1002.
- **Discrepancy**: In the crossing-bond residual expansion Eq. (3.21), the second and third brackets of $[[\phi']]_{\ell+1}$ at $k = La_i$ (Eq. (3.23), lines 952–959, `paperJumpDerivLa1`) negate $E'_a - E'_{qc}$, and all three brackets $[[\phi']]_{\ell + j}$ ($j = 0, 1, 2$) at $k \in K'_c$ (Eqs. (3.28)–(3.30), lines 989–1002, `paperJumpDerivCont`) negate $E'_a - E'_{qc}$.
- **Counterexample**: [`storedResidual_paperSign_counterexample`](Papers/arxiv_1112_5480/StoredResidual.lean) (lines 952–959) and [`storedResidual_paperContSign_counterexample`](Papers/arxiv_1112_5480/StoredResidual.lean) (lines 989–1002), both on genuine interior-aligned `QCMesh 12`, `φ(r) = arctan(5(r - 2))`, `y_h ∈ Y_qc`, and `v ∈ U`.
- **Repaired statement**: [`storedEnergyResidual_eq_sum_crossing_jump`](Papers/arxiv_1112_5480/StoredResidual.lean) with exact coefficients [`jumpDerivLa`](Papers/arxiv_1112_5480/InterfaceBondSplit.lean), [`jumpDerivRa`](Papers/arxiv_1112_5480/InterfaceBondSplit.lean), [`jumpDerivCont`](Papers/arxiv_1112_5480/InterfaceBondSplit.lean), and [`activeNodeJump`](Papers/arxiv_1112_5480/InterfaceBondSplit.lean).

### 4. Stored-Energy Residual Estimator Overlap (Theorem 1, Section 3.2)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Theorem 1, Eqs. (3.11)–(3.14), lines 779–799.
- **Discrepancy**: Because adjacent active nodes have overlapping three-bond stencils $v'_{\ell}, v'_{\ell+1}, v'_{\ell+2}$ (Eq. (3.21), lines 937–943), the raw element-wise estimator without the stencil-overlap factor $\sqrt{2}$ (`storedResidualEstimatorRaw`, including the $\varepsilon$ weight from Eqs. (3.13)–(3.14), lines 790–798) can strictly underbound the dual norm $\|R_{\text{store}}\|_{U^{-1,2}}$. (Note: Eq. (3.12) at line 784 omits $\varepsilon$ inside $(\eta_k^e)^2$, which for $0 < \varepsilon < 1$ enlarges the right-hand side and does not violate Eq. (3.11).)
- **Counterexample**: [`storedResidual_overlap_counterexample`](Papers/arxiv_1112_5480/StoredResidual.lean) on `QCMesh 12`, `φ(r) = arctan(5(r - 2))`, `y_h ∈ Y_qc`, and `v ∈ U`.
- **Repaired statement**: [`dualH1Norm_storedEnergyResidual_le`](Papers/arxiv_1112_5480/StoredResidual.lean) with `storedResidualEstimator = √2 * storedResidualEstimatorRaw` (and [`dualH1Norm_storedEnergyResidual_le_raw_of_disjointStencils`](Papers/arxiv_1112_5480/StoredResidual.lean) without the $\sqrt{2}$ factor when active-node stencils are disjoint).

### 5. Refined-Mesh External Pairing Estimate (Lemma 2, Section 3.3)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Lemma 2, Eq. (3.34), line 1056.
- **Discrepancy**: Lemma 2 states $f, v \in C^0(\mathbb{R})$ while using discrete nodal derivatives $f'_{\ell}, v'_{\ell}$ on the right-hand side (the proof at lines 1089–1091 assumes piecewise linearity on $T^\varepsilon$). For smooth $1$-periodic functions vanishing at every atomistic lattice node $\varepsilon \mathbb{Z}$ (so $f'_\ell = v'_\ell = 0$ and the right-hand side is $0$) that are nonzero at a non-aligned QC node, $|\langle f, v \rangle_r - \langle f, v \rangle_\varepsilon| > 0$.
- **Counterexample**: [`lemmaResGraExEn1_continuous_counterexample`](Papers/arxiv_1112_5480/RefinedPairingError.lean) on `QCMesh 8` with `f(x) = v(x) = sin(16 π x)`.
- **Repaired statement**: [`abs_refinedPairing_sub_atomExtPairing_le`](Papers/arxiv_1112_5480/RefinedPairingError.lean) under $f, v \in P_1(T^\varepsilon)$ (matching the standing Section 3.3 setting $f, v \in U$), together with Remark 1 in [`refinedPairing_eq_atomExtPairing_of_nonAlignedQCNodes_empty`](Papers/arxiv_1112_5480/RefinedPairingError.lean).

### 6. External-Force Residual Estimator (Theorem 5, Section 3.3)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Theorem 5, Eqs. (3.51)–(3.52), lines 1322–1333.
- **Discrepancy**: When combining Lemmas 2–4 into the element-wise $\ell^2$ estimator $(\eta_k^f)^2$: (i) the boundary non-alignment term is printed with degree $4$ in $f'$, `(1/128) [ε^3 (f'_{ℓ_{k-1}+1})^2 + ε^3 (f'_{ℓ_k+1})^2]^2`, rather than the quadratic term `(1/64) ε^5 (f'_{ℓ_k+1})^2`; (ii) the four-term Cauchy–Schwarz factor $4$ (`2` outside the square root) is omitted; and (iii) $\hat{h}_{k+1}$ is indexed instead of $\hat{h}_k$.
- **Counterexample**: [`externalResidual_paperFormula_counterexample`](Papers/arxiv_1112_5480/ExternalCounterexample.lean) on genuine aligned meshes `QCMesh 16` (`M = 1`) and `QCMesh 8`.
- **Repaired statement**: [`dualH1Norm_externalForceResidual_le`](Papers/arxiv_1112_5480/ExternalResidual.lean) with [`externalResidualEstimator`](Papers/arxiv_1112_5480/ExternalResidual.lean) (`2 * √(∑_{k ∈ K_c} externalElemIndicatorSq M f k)`), as well as the sharp uninflated four-term sum [`dualH1Norm_externalForceResidual_le_sum`](Papers/arxiv_1112_5480/ExternalResidual.lean).

### 7. Deformation-Gradient $L^2$ Norm (Theorem 8, Section 5.1)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Theorem 8, Eq. (5.2), lines 1510–1511.
- **Discrepancy**: Line 1510 omits the derivative prime in $\|y^a - J_{U_{qc}} y_{qc}\|_{L^2[0,1]}$ (whereas the $H^1$ seminorm equals the discrete $\ell^2_\varepsilon$ strain norm $\|(y^a - J_{U_{qc}} y_{qc})'\|_{\ell^2_\varepsilon}$, matching lines 1495 and 1576); line 1511 also prints `= \le` and $A_*(y^a)$ where line 1498 and the proof at line 1576 use $A_*(J_{U_{qc}} y_{qc})$.
- **Counterexample**: [`l2_disp_ne_l2_strain_counterexample`](Papers/arxiv_1112_5480/ErrorEstimates.lean) showing $\|u\|_{L^2[0,1]} \ne \|u'\|_{\ell^2_\varepsilon}$ for a genuine $u \in U$ (`N = 2`).
- **Repaired statement**: [`abs_atomH1Norm_error_le`](Papers/arxiv_1112_5480/ErrorEstimates.lean) stated on `atomH1Norm` (`= atomL2Norm` of the strain difference) with `stabilityConst N φ (atomVec N (projDeformQCToAtom N F y_qc))` and explicit smallness thresholds $\tau \le r_*/4$ and $C_{\mathrm{Lip}}(r_*/4)\,\tau \le A_*/2$.

### 8. Energy Lipschitz Bound Seminorm (Lemma 9, Section 5.2)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Lemma 9, Eq. (5.7), line 1611.
- **Discrepancy**: The Lipschitz constant $C^E_{\mathrm{Lip}}$ prints $M_3([2\mu, +\infty))$ in place of $M_2([2\mu, +\infty))$ when applying the second-order Taylor remainder (lines 1637–1638) to the next-nearest-neighbor bond terms. When $|\phi''|$ is large while $|\phi'''|$ is small on $[2\mu, +\infty)$, the bound using $M_3$ fails even at an atomistic minimizer.
- **Counterexample**: [`lemma9_M3_counterexample`](Papers/arxiv_1112_5480/ErrorEstimates.lean) on a genuine atomistic local minimizer `y` (`N = 4`, `F = 1250`, `f = 0`) and admissible deformation `z ∈ Y`.
- **Repaired statement**: [`abs_atomTotalEnergy_sub_le`](Papers/arxiv_1112_5480/ErrorEstimates.lean) using [`energyLipConst`](Papers/arxiv_1112_5480/ErrorEstimates.lean) (`(1 / 2) * derivSupNorm 2 φ (Ici μ) + 2 * derivSupNorm 2 φ (Ici (2 * μ))`).

### 9. Energy-Difference Element Indicators (Lemma 10, Section 5.2)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Lemma 10, Eqs. (5.8)–(5.11), lines 1654 and 1659–1673.
- **Discrepancy**: First, Eqs. (5.9)–(5.11) (lines 1659–1673) omit absolute values around the jump expressions $[[\phi]]$, allowing signed jump sums to cancel to strictly negative values while $|E_a(J_{U_{qc}} y_h) - E_{qc}(y_h)| > 0$. Second, Eq. (5.8) (line 1654) sums the external-force energy indicator $\eta_{E,k}^f$ only over continuum elements $K_c$ instead of all mesh elements $1, \dots, K$ (matching the proof at Eq. (5.25), line 1782); atomistic elements adjacent to non-aligned interfaces can carry nonzero quadrature error.
- **Counterexamples**: [`lemma10_signedIndicator_counterexample`](Papers/arxiv_1112_5480/EnergyCounterexample.lean) (`meshE7 : QCMesh 12`, `φ(r) = arctan(5(r - 100))`, `f = 0`, `meshE7Y ∈ IsQCDeform`) and [`lemma10_contOnlyExt_counterexample`](Papers/arxiv_1112_5480/EnergyCounterexample.lean) (`meshE7 : QCMesh 12`, `φ(r) = arctan(5(r - 20))`, `meshE7ExtF ∈ U`, `meshE7ExtY ∈ IsQCDeform`).
- **Repaired statement**: [`abs_atomTotalEnergy_proj_sub_qcTotalEnergy_le`](Papers/arxiv_1112_5480/EnergyEstimates.lean) using non-negative element indicators [`energyStoredElemIndicator`](Papers/arxiv_1112_5480/EnergyEstimates.lean) (summed over $K_c$) and [`energyExtElemIndicator`](Papers/arxiv_1112_5480/EnergyEstimates.lean) (summed over all $1 \le k \le K$, and proven to vanish on aligned atomistic elements in [`energyExtElemIndicator_eq_zero_of_aligned_atomElem`](Papers/arxiv_1112_5480/EnergyEstimates.lean)).

### 10. Crossing-Bond Energy-Difference Coefficients (Lemma 10 proof & Appendix A)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Section 5.2 (Eqs. (5.17)–(5.24), lines 1732–1771) and Appendix A (lines 2173–2175, 2237–2238, 2241–2266, 2328–2329, and 2361–2364; note also that Appendix A's third case at line 2271 is printed with a duplicate heading `Case 2:`).
- **Discrepancy**: The explicit crossing-bond energy jump formulas misstate several coefficients: writing $2\varepsilon$ for $\frac{1}{2}\varepsilon$ in both `b_1` and `b_2` (`1732, 1736, 1746, 1753, 2237, 2361`), $(1 + \theta)\theta$ for $1 + \theta$ in `b_1` (`1732, 2237`), omitting the factor $2$ before $\phi(\cdots)$ (`1732, 1736, 1746, 1753, 2237, 2361`), swapping $\theta$ and $2 - \theta$ in Case 1 `b_2` (`1768–1770, 2173–2175`), omitting the Case 2 `b_2` energy jump in Appendix A (`2241–2266`; present in Section 5.2 at `1736–1737`), and copying the `b_0` expression with factor $\varepsilon$ into Appendix A Case 3 `b_2` (`2328–2329`). (Related derivative-residual typos at lines `2096`, `2225–2231`, and `2354` omit `2` inside $\phi'(2 y'_h)$ and are noted in [`CrossingBondSplit.lean`](Papers/arxiv_1112_5480/CrossingBondSplit.lean).)
- **Counterexample**: [`lemma10_paperJump_counterexample`](Papers/arxiv_1112_5480/EnergyCounterexample.lean) refuting the literal Section 5.2 and Appendix A stored-energy jump formulas (`paperJumpEnergyLa1`, `paperJumpEnergyCont2`, `paperJumpEnergyRa2`) simultaneously on `meshE7 : QCMesh 12`.
- **Repaired statement**: [`jumpEnergyLa`](Papers/arxiv_1112_5480/EnergyEstimates.lean), [`jumpEnergyCont`](Papers/arxiv_1112_5480/EnergyEstimates.lean), [`jumpEnergyRa`](Papers/arxiv_1112_5480/EnergyEstimates.lean), and [`atomStoredEnergy_projDeformQCToAtom_sub_qcStoredEnergy`](Papers/arxiv_1112_5480/EnergyEstimates.lean).

### 11. Relative Deformation-Gradient Error Denominator (Eq. (6.1), Section 6)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Section 6, Eq. (6.1), line 1845.
- **Discrepancy**: The displayed definition of $e_{deformation}$ prints $\|y'_a - Fx\|_{L^2[0,1]}$ in the denominator, whereas the immediately preceding text (lines 1839–1841) defines the denominator as *"the $L_2$-norm of the difference between the deformation gradient of the atomistic solution and the homogeneous state"*, i.e., $\|y'_a - (Fx)'\|_{L^2[0,1]} = \|y'_a - F\|_{L^2[0,1]}$.
- **Repaired definition**: [`relErrorDeformation`](Papers/arxiv_1112_5480/Numerics.lean) uses the intended gradient difference `deriv y_a x - F`.

### 12. Atomistic-Region Mesh Regularity (`QCMesh.atom_subinterval_width` and `QCMesh.AtomInteriorAligned`, Section 2.3)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Section 2.3, lines 507–526.
- **Clarification**: Two implicit mesh-geometry assumptions used in the crossing-bond and pairing proofs are stated explicitly in Lean. First, `QCMesh.atom_subinterval_width` (`2 * ε ≤ nodes (Ra i) - nodes (La i)`) requires each open atomistic subregion $\Omega_a^i$ to span at least two atomic spacings, ensuring that next-nearest-neighbor bonds crossing a left interface $La_i$ do not simultaneously cross the right interface $Ra_i$ (used throughout Appendix A and Sections 3.2 and 5.2). Second, `QCMesh.AtomInteriorAligned` states that every QC mesh node strictly inside $(x^h_{La_i}, x^h_{Ra_i})$ lies on the atomistic lattice $\varepsilon\mathbb{Z}$ (the converse of Section 2.3's requirement that every atom in $\Omega_a$ is a mesh node, preventing spurious non-atomistic QC nodes inside $\Omega_a$; explicit in Theorem 1, Lemma 2, Theorem 5, Theorem 8, and Lemma 10).

### 13. Element-Index Alignment in Lemmas 3 and 4 (Section 3.3)

- **Source location**: `APosteriori.tex` (`arXiv:1112.5480v1`), Lemma 3 (Eq. (3.37), lines 1133–1138) and Lemma 4 (Eq. (3.41), lines 1202–1208).
- **Discrepancy**: Both lemma statements contain off-by-one element-indexing typos relative to their proofs: Lemma 3 prints $k = K_c$ in place of $k \in K_c$ and indexes $\tilde{h}_k$ and $D^2_k$ over $j_k \dots j_{k+1}$ instead of $j_{k-1} \dots j_k$ (matching the proof at lines 1147–1189); Lemma 4 prints $k = K_c$, $\hat{h}_{k+1}^4$ in place of $\hat{h}_k^4$, and $D^1_k = \{j_k + 1, \dots, j_{k+1}\}$ instead of $\{j_{k-1} + 1, \dots, j_k\}$ (matching the proof at lines 1255–1309).
- **Repaired statements**: [`abs_refinedPairing_qcInterp_sub_le`](Papers/arxiv_1112_5480/QCInterpError.lean) and [`abs_qcExtPairing_sub_refinedPairing_le`](Papers/arxiv_1112_5480/QuadratureError.lean) formalize the consistent element-$k$ indexing over $T_k = [x^h_{k-1}, x^h_k]$.
