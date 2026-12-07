# Variance Control in Weak Value Measurement Pointers (`arXiv:1104.3639v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> A. D. Parks and J. E. Gray, *"Variance Control in Weak Value Measurement Pointers"*,
> Phys. Rev. A **84**, 012116 (2011), [`arXiv:1104.3639v1`](https://arxiv.org/abs/1104.3639),
> DOI: [`10.1103/PhysRevA.84.012116`](https://doi.org/10.1103/PhysRevA.84.012116).

## Source & Attribution

- **Title**: *Variance Control in Weak Value Measurement Pointers*
- **Author(s)**: A. D. Parks, J. E. Gray
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1104.3639 (`arXiv:1104.3639v1`); DOI: https://doi.org/10.1103/PhysRevA.84.012116; Phys. Rev. A 84, 012116 (2011)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: All definitions, derivations, equations (`Eqs. (1)–(15)`), sensitivity properties `(i)–(iii)`, and the mass-dependence analysis for `Claim (iv)` from `main.tex` (`arXiv:1104.3639v1`) are formalized in `namespace Papers.arxiv_1104_3639` and verified by Lean 4 (`v4.36.0`) under standard Lean axioms.
- **Formalization Notes**: Two points regarding the source text are documented in [Formalization Notes](#formalization-notes): a typographical subscript `A_3` in `Eq. (15)` normalized to `A_w`, and a mass-dependence analysis for `Claim (iv)` with both explicit counterexample witnesses and sharp characterizations.

## Shared Upstream Carriers

- Quantum expectation values, variances, deviations, commutators, anticommutators, and qubit operators: `PaperLib.LinearAlgebra.QuantumInformation.{Defs,Basic,RobertsonSchrodinger}`.
- Schwartz space and $L^2(\mathbb{R}; \mathbb{C})$ embedding: `Mathlib.Analysis.Distribution.SchwartzSpace.{Basic,Deriv}`, `MeasureTheory.Lp ℂ 2 volume`.
- Harmonic oscillator Hermite eigenfunctions: `TauCeti.Analysis.SpecialFunctions.Hermite.Function.{Schwartz,Orthonormal}`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1104_3639.lean](Papers/arxiv_1104_3639/) | Public root export module |
| [WeakValues.lean](Papers/arxiv_1104_3639/WeakValues.lean) | Weak values (`Eq. (1)`), $(A^m)_w$ eigenbasis and Taylor expansions, super-spectral Pauli-$Z$ witness, post-selected expectation/variance, Jozsa's first-order expectation theorem (`Eqs. (3), (4)`) |
| [SchwartzOperators.lean](Papers/arxiv_1104_3639/SchwartzOperators.lean) | `schwartzSubspace` inside $L^2(\mathbb{R}; \mathbb{C})$, symmetric position/momentum/oscillator operators, CCR $[q, p] = i\hbar I$, $L^2$-differentiable translations, complexified Hermite modes |
| [PointerVariance.lean](Papers/arxiv_1104_3639/PointerVariance.lean) | Pointer Hamiltonian and CCR power commutators, Ehrenfest identities (`Eqs. (2), (5), (6)`), general variance expansion (`Eqs. (7)–(9)`), third central moments (`Eq. (10)`) |
| [VarianceControlAndSensitivity.lean](Papers/arxiv_1104_3639/VarianceControlAndSensitivity.lean) | Variance control bounds (`Eqs. (11)–(12)`), measurement sensitivities (`Eqs. (13)–(15)`), properties `(i)–(iii)`, and `Claim (iv)` counterexamples + sharp characterizations |
| [SchwartzRealization.lean](Papers/arxiv_1104_3639/SchwartzRealization.lean) | Unconditional $L^2(\mathbb{R})$ translation realization and joint Hermite-superposition + Pauli-$Z$ witness (`weakValue_schwartz_joint_witness`) |
| [Formalization Notes](#formalization-notes) | Typographical subscript normalization and mass-dependence analysis (`Claim (iv)`) |

## Formalization Notes

All references below are to `main.tex` (`arXiv:1104.3639v1`, A. D. Parks and J. E. Gray, *Variance Control in Weak Value Measurement Pointers*, Phys. Rev. A 84, 012116 (2011)), using compiled equation numbers (`Eqs. (1)–(15)`). Both items below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Mass Dependence of $\mathrm{Re} A_w$ Accuracy (`Claim (iv)`, `main.tex:516–518`)

- **Source statement** (`main.tex:516–518`):
  *"and (iv) surprisingly, the measurement accuracy for $\mathrm{Re} A_w$ decreases with increasing pointer mass, whereas that for $\mathrm{Im} A_w$ increases."*
- **Mathematical observation**: From `Eq. (13)` (`main.tex:485–490`),
  $$\delta_q^2 \mathrm{Re} A_w = \frac{\Delta_\phi^2 q}{\gamma^2} + \frac{2m}{3\gamma\hbar}\mathrm{Im} A_w \left(\frac{dq_3}{dt}\right).$$
  Holding $\gamma, \hbar > 0$ and the rate $dq_3/dt$ fixed, $\delta_q^2 \mathrm{Re} A_w$ increases with $m$ (meaning accuracy decreases with $m$) **if and only if** $\mathrm{Im} A_w (dq_3/dt) > 0$. In the variance-reduction control regime of `Eq. (11)` (`main.tex:460–462`), $-\frac{3\hbar}{2\gamma m}\Delta_\phi^2 q < \mathrm{Im} A_w (dq_3/dt) < 0$, so $\mathrm{Im} A_w (dq_3/dt) < 0$ and increasing pointer mass $m$ strictly **decreases** $\delta_q^2 \mathrm{Re} A_w$ (strictly **increases** measurement accuracy for $\mathrm{Re} A_w$). Moreover, if instead the initial pointer state $\phi$ is held fixed as $m$ varies, then `Eqs. (5)–(6)` (`main.tex:325–335`) and `main.tex:419` imply that $m \frac{d\Delta_\phi^2 q}{dt}$ and $m \frac{dq_3}{dt}$ are independent of $m$, making both $\delta_q^2 \mathrm{Re} A_w$ and $\delta_q^2 \mathrm{Im} A_w$ mass-invariant.
- **Formalized witnesses and sharp characterizations** (in [VarianceControlAndSensitivity.lean](Papers/arxiv_1104_3639/VarianceControlAndSensitivity.lean) and [SchwartzRealization.lean](Papers/arxiv_1104_3639/SchwartzRealization.lean)):
  - `Papers.arxiv_1104_3639.claim_iv_counterexample_fixed_rates`: concrete witness ($\Delta_\phi^2 q = 1$, $\gamma = 1/10$, $\hbar = 1$, $\mathrm{Im} A_w = 1$, $dq_3/dt = -1$, $m_1 = 1 < m_2 = 2$) where both masses satisfy `Eq. (11)` ($0 < \Delta_\Psi^2 q \le \Delta_\phi^2 q$) yet $\delta_q^2 \mathrm{Re} A_w$ strictly decreases from $280/3$ to $260/3$.
  - `Papers.arxiv_1104_3639.sensSqQRe_strictAnti_in_mass_of_neg`: general counterexample family whenever $\gamma, \hbar > 0$, $\mathrm{Im} A_w (dq_3/dt) < 0$, and $m_1 < m_2$.
  - `Papers.arxiv_1104_3639.sensSqQRe_lt_iff_of_mass_lt`: sharp characterization showing $\delta_q^2 \mathrm{Re} A_w(m_1) < \delta_q^2 \mathrm{Re} A_w(m_2) \iff \mathrm{Im} A_w (dq_3/dt) > 0$.
  - `Papers.arxiv_1104_3639.sensSqQIm_strictAnti_in_mass`: sharp fixed-rate monotonicity showing $\delta_q^2 \mathrm{Im} A_w$ strictly decreases with $m$ when $\gamma, \hbar > 0$, $d\Delta_\phi^2 q/dt \neq 0$, $0 < m_1 < m_2$, $\Delta_\phi^2 q > 0$, and $\Delta_\Psi^2 q(m_2) > 0$.
  - `Papers.arxiv_1104_3639.sensSq_mass_invariant_of_fixed_state` (instantiated in `Papers.arxiv_1104_3639.weakValue_schwartz_joint_witness`): fixed-state mass invariance when $m \frac{d\Delta_\phi^2 q}{dt}$ and $m \frac{dq_3}{dt}$ are held fixed.

### 2. Typographical Subscript in `Eq. (15)` (`main.tex:528`)

- **Source statement** (`main.tex:524–530`):
  $$\delta_p^2 \mathrm{Im} A_w = \left(\frac{\hbar}{2\gamma}\right)^2\left(\frac{1}{\Delta_\phi^2 p}\right) + \left(\frac{\hbar}{2\gamma}\right)\mathrm{Im} A_3\left(\frac{p_3}{(\Delta_\phi^2 p)^2}\right).$$
- **Formalization note**: $\mathrm{Im} A_3$ is a typographical subscript for $\mathrm{Im} A_w$ (cf. `main.tex:520, 524, 525, 534`; $A_3$ is undefined in the text). Normalized to $\mathrm{Im} A_w$ in `Papers.arxiv_1104_3639.sensSqPIm` and proved in `Papers.arxiv_1104_3639.sensSqPIm_eq`.
