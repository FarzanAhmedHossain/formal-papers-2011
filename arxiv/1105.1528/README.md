# Formalization of `arXiv:1105.1528v1`: *Adams type inequalities and related elliptic partial differential equations in dimension four*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Yunyan Yang's paper *Adams type inequalities and related elliptic partial differential equations in dimension four* (`arXiv:1105.1528v1`, compiled source `dim4-2.tex`).

Every definition, construction, lemma, and theorem in `dim4-2.tex` (`Theorem A`, `Theorem 1.1`, `Theorem 1.2`, `Lemma 2.1`, `Lemma 3.1`–`Lemma 3.10`, and `Theorem 1.3`–`Theorem 1.6`, together with the explicit model nonlinearity in eqs. (1.21)–(1.22)) is formalized with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). One repairable statement omission in `Lemma 3.5` (omitted Carathéodory continuity in `s`) is illustrated by a counterexample, repaired under the paper's standing continuity assumption, and used in full downstream proofs as documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Adams type inequalities and related elliptic partial differential equations in dimension four*
- **Author(s)**: Yunyan Yang
- **Copyright**: Copyright © 2011 Yunyan Yang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1105.1528 (`arXiv:1105.1528v1`); arXiv math.AP (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Supporting Reusable Foundations in `PaperLib/`

General paper-independent harmonic-analysis and Sobolev-inequality infrastructure used by the Adams proofs lives in focused `PaperLib/` leaf modules:

- [`PaperLib/MeasureTheory/Function/OneilConvolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Function/OneilConvolution.lean) — O'Neil's rearrangement convolution inequality for radial/Bessel potential kernels on `ℝ^n`.
- [`PaperLib/Analysis/Sobolev/AdamsBessel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/AdamsBessel.lean) — Bessel potential representation `(I - Δ)⁻¹`, sharp radial Adams exponential kernel decay, and `W^{2,2}(ℝ⁴)` exponential bounds.

The formalization also builds on upstream `PaperLib` modules for whole-space `H²(ℝ⁴)` (`PaperLib/Analysis/WholeSpaceSchrodinger/H2Graph.lean`), Rellich–Kondrachov compactness (`PaperLib/Analysis/Sobolev/Rellich.lean`), Gagliardo–Nirenberg interpolation (`PaperLib/Analysis/FunctionalSpaces/GagliardoNirenberg.lean`), Ekeland's variational principle (`PaperLib/Analysis/Variational/Ekeland.lean`), and the Ambrosetti–Rabinowitz Mountain Pass theorem (`PaperLib/Analysis/CalculusOfVariations/MountainPass.lean`).

### Paper Modules (`Papers.arxiv_1105_1528`)

All paper-specific declarations live inside `namespace Papers.arxiv_1105_1528` and are re-exported by [`Papers/arxiv_1105_1528.lean`](Papers/arxiv_1105_1528/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_1105_1528/Defs.lean) | `R4`, `H2R4`, `weakGrad`, `WeightAssumptions` (`(A_1)`, `(A_2)`), `modelWeightA`, `modelWeightB`, and the weighted Hilbert energy space `EnergySpace a b` (eqs. (1.15)–(1.16)) with completeness and nontriviality. |
| [`AdamsInequality.lean`](Papers/arxiv_1105_1528/AdamsInequality.lean) | `sobolevWeightedEnergy`, `Lemma 2.1` (`lemma_2_1_rpow`, `lemma_2_1_exp`), and the truncated-log radial test sequence `adamsUnnormTestFunc`. |
| [`SobolevEmbeddings.lean`](Papers/arxiv_1105_1528/SobolevEmbeddings.lean) | Continuous embeddings `H2R4 ↪ L^q(ℝ⁴)` (`2 ≤ q < ∞`) and `EnergySpace a b ↪ L^q(ℝ⁴)` (`1 ≤ q < ∞`), singular weight bound (eq. (1.18)), `singularEigenvalue` (`λ_β > 0`, eq. (1.17)), and compact embedding `lemma_3_6_compact_embedding` (`Lemma 3.6`). |
| [`AdamsTheorems.lean`](Papers/arxiv_1105_1528/AdamsTheorems.lean) | Sharp critical Adams inequalities `theorem_1_2_bound`, `theorem_1_2_integrable` (`Theorem 1.2`, eqs. (1.12)–(1.13)), and Ruf–Sani's `theorem_A_bound` (`Theorem A`, eq. (1.8)). |
| [`SingularAdams.lean`](Papers/arxiv_1105_1528/SingularAdams.lean) | Singular Adams inequality `theorem_1_1_integrable`, `theorem_1_1_bound` (`Theorem 1.1`, eqs. (1.10)–(1.11)), supercritical blowup sharpness (`theorem_1_1_sharp`, `theorem_1_2_sharp`, `theorem_A_sharp`), and uniform `L^q` exponential estimates on balls. |
| [`Functionals.lean`](Papers/arxiv_1105_1528/Functionals.lean) | Primitive potential `potentialF`, assumptions `HypH1`–`HypH5` (`(H_1)`–`(H_5)`), explicit model nonlinearity `modelNonlinearity` (eqs. (1.21)–(1.22)) verifying `hypH1_modelNonlinearity`–`hypH5_modelNonlinearity`, functionals `energyFunctional` (`J_ε`) and `unperturbedFunctional` (`J`), and weak-solution predicate `IsWeakSolution`. |
| [`NonlinearIntegrals.lean`](Papers/arxiv_1105_1528/NonlinearIntegrals.lean) | Global `L¹` integrability of `F(x, u)/|x|^β` and `(f(x, u)/|x|^β) v`, subcritical Hölder estimates, and bounded linear operator `nonlinPotentialDerivCLM`. |
| [`NonlinearPerturbation.lean`](Papers/arxiv_1105_1528/NonlinearPerturbation.lean) | Uniform local integral perturbation estimate `exists_nonlin_diff_integral_bound` needed for `C¹` continuity. |
| [`FunctionalRegularity.lean`](Papers/arxiv_1105_1528/FunctionalRegularity.lean) | Fréchet differentiability and `ContDiff ℝ 1` regularity (eq. (3.1)) of `energyFunctional` and `unperturbedFunctional`, critical-point / weak-solution equivalence, and radial derivative formulas. |
| [`VariationalGeometry.lean`](Papers/arxiv_1105_1528/VariationalGeometry.lean) | `lemma_3_1_of_ne_zero`, `lemma_3_1` (`Lemma 3.1`), `lemma_3_2_eps`, `lemma_3_2_zero` (`Lemma 3.2`), `lemma_3_3` (`Lemma 3.3`), normalized Adams sequence `adamsNormalizedTestFunc`, and min-max energy estimates `lemma_3_4`, `lemma_3_4_of_hypH5`, `energyFunctional_max_ray_lt_of_hypH5` (`Lemma 3.4`). |
| [`PalaisSmaleAndLevel.lean`](Papers/arxiv_1105_1528/PalaisSmaleAndLevel.lean) | Carathéodory counterexample `lemma_3_5_literal_false`, `L¹`-membership remark `lemma_3_5_no_phi_u0_counterexample`, sharp repair `lemma_3_5` (`Lemma 3.5`, eq. (3.23)), `lemma_3_7` (`Lemma 3.7`), `lemma_3_8` (`Lemma 3.8`), `lemma_3_9` (`Lemma 3.9`), and `lemma_3_10` (`Lemma 3.10`). |
| [`MainTheorems.lean`](Papers/arxiv_1105_1528/MainTheorems.lean) | Main PDE existence and multiplicity theorems `theorem_1_3`, `theorem_1_4`, `theorem_1_5`, `theorem_1_6`, and the joint non-vacuity witness `joint_nonvacuity_model`. |

## Key Formalized Results

- **Adams Inequalities (Section 1 & Section 2)**:
  - `Theorem A` (eqs. (1.8)–(1.9)): `Papers.arxiv_1105_1528.theorem_A_bound` and `Papers.arxiv_1105_1528.theorem_A_sharp`
  - `Theorem 1.2` (eqs. (1.12)–(1.13)): `Papers.arxiv_1105_1528.theorem_1_2_integrable`, `Papers.arxiv_1105_1528.theorem_1_2_bound`, `Papers.arxiv_1105_1528.theorem_1_2_sharp`
  - `Lemma 2.1`: `Papers.arxiv_1105_1528.lemma_2_1_rpow`, `Papers.arxiv_1105_1528.lemma_2_1_exp`
  - `Theorem 1.1` (eqs. (1.10)–(1.11)): `Papers.arxiv_1105_1528.theorem_1_1_integrable`, `Papers.arxiv_1105_1528.theorem_1_1_bound`, `Papers.arxiv_1105_1528.theorem_1_1_sharp`
- **Embeddings, Functionals & Variational Geometry (Section 3.1–3.4)**:
  - Singular eigenvalue `λ_β > 0` (eqs. (1.17)–(1.18)): `Papers.arxiv_1105_1528.singularEigenvalue_pos`, `Papers.arxiv_1105_1528.integral_sq_div_norm_rpow_le_inv_singularEigenvalue`
  - Model nonlinearity (eqs. (1.21)–(1.22)): `Papers.arxiv_1105_1528.modelNonlinearity`, `Papers.arxiv_1105_1528.potentialF_modelNonlinearity`, `Papers.arxiv_1105_1528.hypH1_modelNonlinearity`–`hypH5_modelNonlinearity`
  - `C¹` regularity (eq. (3.1)): `Papers.arxiv_1105_1528.contDiff_energyFunctional`, `Papers.arxiv_1105_1528.fderiv_eq_zero_iff_isWeakSolution`
  - `Lemma 3.1`–`Lemma 3.10`: `lemma_3_1`–`lemma_3_10` across `VariationalGeometry.lean`, `SobolevEmbeddings.lean`, and `PalaisSmaleAndLevel.lean`
- **Main PDE Existence & Multiplicity Theorems (Section 3.5–3.8)**:
  - `Theorem 1.3`: `Papers.arxiv_1105_1528.theorem_1_3` (nontrivial mountain-pass solution for `ε = 0` with level below `(16π²/α₀)(1 - β/4)`)
  - `Theorem 1.4`: `Papers.arxiv_1105_1528.theorem_1_4` (mountain-pass weak solution for `0 < ε < ε₁`)
  - `Theorem 1.5`: `Papers.arxiv_1105_1528.theorem_1_5` (negative-energy weak solution via Ekeland's variational principle for `0 < ε < ε₂`)
  - `Theorem 1.6`: `Papers.arxiv_1105_1528.theorem_1_6` (two distinct nontrivial weak solutions `u_M ≠ u₀` for `0 < ε < ε₃`)
  - Joint non-vacuity: `Papers.arxiv_1105_1528.joint_nonvacuity_model`

## Formalization Notes

This note records a minor statement omission identified while formalizing Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in dimension four* (`arXiv:1105.1528v1`, `dim4-2.tex`), together with a Lean 4 counterexample, sharp repair, and formalization remarks proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Carathéodory Continuity Hypothesis in `Lemma 3.5` (`dim4-2.tex`, lines 849–883; eq. (3.23))

**Compiled statement (`dim4-2.tex`, lines 849–859)**: Extending Lemma 2.1 of de Figueiredo–Miyagaki–Ruf ([14], *Calc. Var.* 3 (1995), 139–153) and Lemma 3.7 of do Ó–de Souza ([17], *Math. Nachr.*), Lemma 3.5 states:

- $f : \mathbb{R}^N \times \mathbb{R} \to \mathbb{R}$ ($N \ge 1$) is measurable and satisfies $|f(x,s)| \le c(\eta)|s|$ for $|s| \le \eta$;
- $\phi : \mathbb{R}^N \to \mathbb{R}$ is nonnegative measurable, $u_n \to u$ a.e., $\phi u_n \to \phi u$ strongly in $L^1(\mathbb{R}^N)$, $\phi f(x, u) \in L^1(\mathbb{R}^N)$, and $\int_{\mathbb{R}^N} \phi |f(x, u_n) u_n|\,dx \le C$ (eq. (3.23));
- Conclusion: up to a subsequence, $\phi f(x, u_n) \to \phi f(x, u)$ strongly in $L^1(\mathbb{R}^N)$.

**Omitted hypothesis (Carathéodory continuity in $s$)**: Line 849 assumes only joint measurability of $f$ without requiring $s \mapsto f(x, s)$ to be continuous for a.e. $x$. Even under all standing integrability hypotheses ($\phi u_n, \phi u \in L^1(\mathbb{R}^N)$), the measurable indicator jump $f(x, s) = \mathbf{1}_{\{1\}}(s)$ on $\mathbb{R}^1$ with $B = \overline{B_1(0)}$, $\phi = \mathbf{1}_B$, $u = \phi$, and $u_n = (1 + (n+1)^{-1})\mathbf{1}_B$ satisfies every literal assumption (with $\int \phi |f(x, u_n) u_n|\,dx = 0 \le 1$), while $\int |\phi f(x, u_n) - \phi f(x, u)|\,dx = \mathrm{vol}(B) = 2 > 0$ for all $n$.
- Formalized counterexample (under standard Lean axioms): [`Papers.arxiv_1105_1528.lemma_3_5_literal_false`](Papers/arxiv_1105_1528/PalaisSmaleAndLevel.lean).

**Repair & downstream completion**: Adding the Carathéodory continuity hypothesis `∀ᵐ x ∂volume, Continuous (f x)` (together with explicit `Integrable (fun x ↦ φ x * u₀ x) volume` and `∀ n, Integrable (fun x ↦ φ x * u n x) volume` expressing strong $L^1(\mathbb{R}^N)$ convergence $\phi u_n \to \phi u$) restores the exact conclusion of Lemma 3.5 (`Papers.arxiv_1105_1528.lemma_3_5` in [`PalaisSmaleAndLevel.lean`](Papers/arxiv_1105_1528/PalaisSmaleAndLevel.lean)). In every PDE application in Section 3, $f$ is already assumed jointly continuous (line 533) and $|x|^{-\beta} u_0 \in L^1(\mathbb{R}^4)$ (`exists_energySpace_div_norm_rpow_rpow_bound`), so `lemma_3_7`, `theorem_1_3`, `theorem_1_4`, and `theorem_1_6` all hold without additional assumptions.

**Formalization remarks**:
- *Standard $L^1$ membership convention (`lemma_3_5_no_phi_u0_counterexample`)*: Under standard analysis conventions, the paper's hypothesis $\phi u_n \to \phi u$ strongly in $L^1(\mathbb{R}^N)$ (line 855) already entails $\phi u_n, \phi u \in L^1(\mathbb{R}^N)$. As a purely formalization-level remark confirming why `lemma_3_5` keeps explicit `Integrable (fun x ↦ φ x * u₀ x) volume` rather than weakening it to difference-only convergence $\phi u_n - \phi u \in L^1(\mathbb{R}^N)$ with $\int |\phi u_n - \phi u|\,dx \to 0$, [`Papers.arxiv_1105_1528.lemma_3_5_no_phi_u0_counterexample`](Papers/arxiv_1105_1528/PalaisSmaleAndLevel.lean) shows that difference-only convergence fails even for jointly continuous $f$ (via escaping spikes on $S_n = [n+1, 2(n+1)] \subset \mathbb{R}^1$ with $\phi \equiv 1$, $u_0(x) = (1 + |x|)^{-1} \notin L^1(\mathbb{R}^1)$, $u_n(x) = u_0(x) + (n+1)^{-2}\mathbf{1}_{S_n}(x)$, and $f(x, s) = \min(|s|, (1+|x|)^3|s - u_0(x)|)$).
- *Boundary atoms in the proof*: At line 875, passing to the limit $\int_{|u_n|<M} \phi |f(x, u_n)|\,dx \to \int_{|u|<M} \phi |f(x, u)|\,dx$ also requires choosing $M$ outside the at most countable set of atoms where $\{|u| = M\}$ carries positive $\phi |f(x,u)|$-mass; the Lean proof avoids boundary atoms directly via truncation cutoffs.
