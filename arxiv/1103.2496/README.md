# Evolutionary Games for Multiple Access Control (`arXiv:1103.2496v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quanyan Zhu, Hamidou Tembine, and Tamer Başar, *Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`).

## Source & Attribution

- **Title**: *Evolutionary Games for Multiple Access Control*
- **Author(s)**: Quanyan Zhu, Hamidou Tembine, Tamer Basar
- **Copyright**: Copyright © 2011 Quanyan Zhu, Hamidou Tembine, Tamer Basar (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1103.2496 (`arXiv:1103.2496v1`); arXiv cs.GT (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:1103.2496v1` (`ISDG2010v3.tex`) are formalized inside `namespace Papers.arxiv_1103_2496`. In Section 3.4 (Numerical Examples), the two-user three-receiver communication system parameters, simplex constraints, coupled capacity feasibility of the initial conditions, and capacity infeasibility of the reported rates $\alpha = [10, 20]^T$ and $[15.87, 23.19]^T$ are formalized in `HybridDynamics.lean`, while the numerical ODE trajectory plots (Figures 5–11) remain empirical simulation illustrations. Statement clarifications and formalization adjustments with accompanying counterexamples are documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Section (`ISDG2010v3.tex`) | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_1103_2496/CapacityRegion.lean` | Section 2.1 (lines 183–245) | Coalition sum-rate capacity $C_\Omega$, minimum guaranteed rate $r_{i,\Omega}$, polymatroid marginal identity and submodularity, polyhedral capacity region $\mathcal{C}$, maximal face $\mathrm{Face}_{\max}(\mathcal{C})$ nonemptiness via successive interference cancellation, and the three-user matrix example $M_3 \gamma_3 \le \zeta_3$. |
| `Papers/arxiv_1103_2496/PureNashEquilibrium.lean` | Section 2.2 (lines 246–283) | Coupled action sets $\mathcal{A}_i(\alpha_{-i})$, indicator-gated payoffs $u_i(\alpha) = \mathbf{1}_{\mathcal{C}}(\alpha) g_i(\alpha_i)$, single-valued best-reply rate correspondence, equivalence between constrained pure Nash equilibria and $\mathrm{Face}_{\max}(\mathcal{C})$, and Pareto optimality. |
| `Papers/arxiv_1103_2496/StrongEquilibrium.lean` | Section 2.3 (lines 284–346) | Coalitional deviations, constrained $k$-strong and constrained strong equilibria, coincidence of constrained pure Nash and strong equilibria on $\mathrm{Face}_{\max}(\mathcal{C})$, constrained potential function $V(\alpha)$, and efficiency bounds ($\mathrm{CSPoA} = 1$ for $g_i(x) = x$, $\mathrm{CSPoA} < 1$ for non-identity utilities, and $\mathrm{PoS} = 1$). |
| `Papers/arxiv_1103_2496/EquilibriumSelection.lean` | Section 2.4 (lines 347–376) | User Lagrangians $L_i(\alpha, \zeta)$, Karush–Kuhn–Tucker stationarity, normalized multipliers $\zeta^*_i = c / \tau_i$, Goodman's strict negative-definiteness theorem for $G(\alpha, \zeta) + G(\alpha, \zeta)^T$, and existence and uniqueness of normalized equilibria for strictly concave utilities. |
| `Papers/arxiv_1103_2496/EvolutionaryStability.lean` | Sections 2 & 2.5–2.5.1 (lines 195–202, 377–426) | Symmetric AWGN MAC rate feasibility, uniqueness of the symmetric pure Nash equilibrium $r^* = C_{\mathcal{N}} / N$ and pure constrained evolutionarily stable strategy, the mixed capacity region $\mathcal{M}(\mathcal{C})$, and the symmetric mixed-strategy payoff formula $F(a, \mu)$. |
| `Papers/arxiv_1103_2496/EvolutionaryDynamics.lean` | Section 2.5.2 (lines 429–495) | Continuous-strategy constrained Brown–von Neumann–Nash (BNN), replicator, and $\theta$-Smith evolutionary game dynamics on Borel measure spaces, mass conservation, rest-point inclusion of symmetric Nash equilibria and constrained ESS, and the full-support BNN Nash-stationarity equivalence. |
| `Papers/arxiv_1103_2496/CorrelatedEquilibrium.lean` | Section 2.6 (lines 545–634) | Direct-signaling constrained correlated equilibria, $[0, C_{\{i\}}]$-valued rule and Dirac characterizations, MISO and AWGN MAC pure Nash characterizations, mixtures of pure Nash equilibria, the two-user non-Dirac extreme-point mixture, and probability measures supported on $\mathrm{Face}_{\max}(\mathcal{C})$. |
| `Papers/arxiv_1103_2496/HybridMultipleAccess.lean` | Sections 3.1–3.2 (lines 682–892) | Multi-user, multi-receiver hybrid rate control and channel selection game $\overline{\Xi}$, compactness of the coupled feasible set, pure-strategy Nash equilibrium existence via Başar–Olsder concave games and exact potential maximization, residual-capacity best responses, and optimal receiver support sets $K^*_i$. |
| `Papers/arxiv_1103_2496/HybridDynamics.lean` | Sections 3.3–3.4 (lines 895–1055) | Generalized Smith receiver-learning dynamics, Lyapunov sum, equivalence with simplex Nash equilibria and coupled-constraint counterexamples, $G$-function rate dynamics, combined hybrid evolutionary dynamics and interior rest-point capacity saturation, and two-user three-receiver system feasibility and rate-bound checks. |

## Formalization Notes

This section summarizes statement clarifications and formalization adjustments identified while formalizing Quanyan Zhu, Hamidou Tembine, and Tamer Başar, *Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`, `ISDG2010v3.tex`). Each item pairs the compiled statement with its formalized theorem and a machine-checked witness or counterexample on the paper's carriers in `namespace Papers.arxiv_1103_2496`. Note that `ISDG2010v3.tex` defines two independent theorem environments (`subthm` and `thm`) that both render as "Theorem"; below, colliding theorem numbers are disambiguated by environment and section (Theorems 1–3 [`subthm`, Secs. 2.3–2.4] vs. Theorems 1–3 [`thm`, Secs. 2.5–2.6] and Theorem 4 [`thm`, Sec. 3.2]).

### 1. Subdeterminant of the Three-User Incidence Matrix $M_3$

- **Compiled location**: Section 2.1, Example 1 (`ISDG2010v3.tex`, line 232; repeated in Section 3.1.1, line 798).
- **Statement note**: The text remarks that the $7 \times 3$ subset-incidence matrix $M_3 \in \mathbb{Z}^{7 \times 3}$ is totally unimodular (every square submatrix has determinant in $\{-1, 0, 1\}$). While every $1 \times 1$ and $2 \times 2$ submatrix and every $3 \times 3$ submatrix not formed by the three two-user rows $\{1, 1, 0\}, \{1, 0, 1\}, \{0, 1, 1\}$ has determinant in $\{-1, 0, 1\}$, the $3 \times 3$ submatrix formed by those three two-user rows has determinant $-2$ (and every square submatrix of $M_3$ has determinant in $\{-2, -1, 0, 1, 2\}$).
- **Lean declarations** (`CapacityRegion.lean`):
  - Counterexample: `det_submatrix_exampleM3_rows345`
  - Repaired subdeterminant classifications: `det_submatrix_exampleM3_mem_of_le_two`, `det_submatrix_exampleM3_mem_of_not_rows345`, `det_submatrix_exampleM3_mem`

### 2. Explicit Capacity-Region Membership in Maximal-Face Displays

- **Compiled location**: Section 2.2, Proposition 1 (`ISDG2010v3.tex`, line 271; also Section 2.3, Theorem 1 [`subthm`, Sec. 2.3], line 296, and Section 2.6, Corollary 4, line 629).
- **Statement note**: The displayed Nash equilibrium set $\{(\alpha_i, \alpha_{-i}) \mid \alpha_i \ge r_{i,\mathcal{N}}, \sum_{i \in \mathcal{N}} \alpha_i = C_{\mathcal{N}}\}$ leaves capacity-region membership $\alpha \in \mathcal{C}$ implicit from the proof text on line 275 ("Let $\beta$ be a feasible solution, i.e., $\beta \in \mathcal{C}$"). For $N = 2$ users, the two displayed conditions automatically imply $\alpha \in \mathcal{C}$; for $N = 3$ users with $P_i = 25, h_i = 1, \sigma_0^2 = 1/10$ and $g_i(x) = x + 1$, the profile $\alpha = (r_{0,\mathcal{N}}, r_{1,\mathcal{N}}, C_{\mathcal{N}} - 2 r_{0,\mathcal{N}})$ satisfies $\alpha_i \ge r_{i,\mathcal{N}}$ and $\sum_i \alpha_i = C_{\mathcal{N}}$ but violates the singleton bound $\alpha_2 \le C_{\{2\}}$, lies outside $\mathcal{C}$, and is not a constrained pure Nash equilibrium.
- **Lean declarations** (`PureNashEquilibrium.lean`, `CapacityRegion.lean`):
  - Counterexample for $N = 3$: `counterexample_prop1_fin3_outside_capacityRegion`
  - Sufficiency for $N = 2$: `maxFace_fin2_eq_setOf_minGuaranteedRate_le`
  - General AWGN MAC characterization: `maxFace_awgn_eq_setOf_minGuaranteedRate_le`, `prop_nashEquilibria_eq_maxFace`

### 3. Proper-Coalition Constraints and Goodman's Negative-Definiteness Theorem

- **Compiled location**: Section 2.4 (`ISDG2010v3.tex`, lines 353–357, 359–367 [Theorem 3 (`subthm`, Sec. 2.4)], and 369–371 [Corollary 3]).
- **Statement note**:
  1. **Normalized Lagrangians** (lines 353–357 and Corollary 3, lines 369–371): The individual Lagrangian $L_i(\alpha, \zeta) = u_i(\alpha) - \zeta_i(\sum_{k=1}^N \alpha_k - C_{\mathcal{N}})$ dualizes only the grand-coalition sum constraint $\sum_{k=1}^N \alpha_k = C_{\mathcal{N}}$. Uniqueness of normalized Lagrangian equilibria (`cor_unique_normalizedEquilibrium`) and unique existence of the weighted social welfare maximizer on $\mathrm{Face}_{\max}(\mathcal{C})$ (`cor_existsUnique_normalizedEquilibrium_maximizer`) hold for all positive weights $\tau_i > 0$. Existence of a single-sum normalized multiplier $\zeta^*_i = c / \tau_i$ realizing an equilibrium of $\Gamma(\zeta^*)$ over $[0, C_{\{i\}}]$ holds whenever proper-coalition constraints $\sum_{k \in \Omega} \alpha_k \le C_\Omega$ ($\Omega \subsetneq \mathcal{N}$) are slack at the maximizer (including every symmetric AWGN MAC), whereas under skewed weights $\tau = (1, 100, 100)$ in the three-user AWGN MAC of Section 2.1 with $g_i(x) = \sqrt{x + 1}$, active two-user coalition constraints prevent any single-sum normalized multiplier from supporting the maximizer on $[0, C_{\{i\}}]$.
  2. **Goodman's Theorem (Theorem 3 [`subthm`, Sec. 2.4], lines 359–367)**: Smooth strict concavity of each $u_i$ in $\alpha_i$, convexity in $\alpha_{-i}$, non-negative weights $\zeta_i \ge 0$, and concavity of $\sum_{i=1}^N \zeta_i u_i$ imply negative semidefiniteness of $G(\alpha, \zeta) + G(\alpha, \zeta)^T$ (`thm_goodman_symm_jacobian_nonpos`), whereas strict negative definiteness of $G(\alpha, \zeta) + G(\alpha, \zeta)^T$ at a point $\alpha$ additionally requires $\zeta_i > 0$ and $\partial_{\alpha_i}^2 u_i(\alpha) < 0$ (`thm_goodman_symm_jacobian_negDef`). For the smooth strictly concave utilities $u_i(\alpha) = -\alpha_i^4$ on $\mathrm{Fin}\,2$ with $\zeta_i = 1$, all hypotheses of Theorem 3 [`subthm`, Sec. 2.4] hold yet $G(0, \zeta) + G(0, \zeta)^T = 0$ fails strict negative definiteness at the origin. For differentiable strictly concave separable utilities $g_i$ with $\zeta_i > 0$, global strict antimonotonicity of the weighted gradient $h(\cdot, \zeta)$ holds directly without requiring non-vanishing Hessians (`strictAnti_weightedGrad_mac`, `cor_unique_normalizedEquilibrium_of_differentiable`).
- **Lean declarations** (`EquilibriumSelection.lean`):
  - Counterexample for skewed weights: `counterexample_skewed_weights_no_singleSum_lagrangianNash`
  - Counterexample for Goodman's theorem (`-\alpha_i^4`): `counterexample_goodman_quartic_not_negDef`
  - Repaired Goodman, uniqueness & normalized-multiplier theorems: `thm_goodman_symm_jacobian_nonpos`, `thm_goodman_symm_jacobian_negDef`, `thm_goodman_symm_jacobian_negDef_mac`, `strictAnti_weightedGrad_mac`, `cor_unique_normalizedEquilibrium`, `cor_unique_normalizedEquilibrium_of_differentiable`, `cor_existsUnique_normalizedEquilibrium_maximizer`, `exists_normalizedMultiplier_lagrangianGameNash_of_slack`, `exists_normalizedMultiplier_symmetric_awgn`

### 4. Feasible Post-Entry Profiles in Constrained Evolutionarily Stable Strategies

- **Compiled location**: Section 2.5, Theorem 1 [`thm`, Sec. 2.5] (`ISDG2010v3.tex`, lines 386–390 vs. proof lines 395–396).
- **Statement note**: In the displayed constrained ESS conditions, requiring both $(r_\varepsilon, \dots, r_\varepsilon) \in \mathcal{C}$ and $u(r, r_\varepsilon, \dots, r_\varepsilon) > u(mut, r_\varepsilon, \dots, r_\varepsilon)$ as an unconditional conjunction over all mutants $mut \neq r$ in $[0, C_{\{1\}}]$ admits no solution when $N \ge 2$, since any mutant $mut \in (r^*, C_{\{1\}}]$ yields $N r_\varepsilon > C_{\mathcal{N}}$ and hence $(r_\varepsilon, \dots, r_\varepsilon) \notin \mathcal{C}$ for all $\varepsilon > 0$. Restricting to mutants whose post-entry symmetric profile $r_\varepsilon$ is feasible for small $\varepsilon > 0$, as stated in the proof on lines 395–396, makes $r^* = C_{\mathcal{N}} / N$ the unique pure constrained ESS.
- **Lean declarations** (`EvolutionaryStability.lean`):
  - Counterexample to unrestricted conjunction: `counterexample_unrestricted_ess_conjunction_empty`
  - Repaired characterization & uniqueness: `IsConstrainedESS`, `thm_isConstrainedESS_iff`, `existsUnique_isConstrainedESS`

### 5. Mixed-Strategy Expected Payoff Truncation Indicator

- **Compiled location**: Section 2.5.1, Lemma 2 and Eq. (8) (`ISDG2010v3.tex`, lines 407–409 and 413–426).
- **Statement note**: Lemma 2 (line 415) writes $F(a, \mu) = \upharpoonleft_{[0, C_{\mathcal{N}} - (N - 1)\mathbb{E}(\mu)]}(a)\, g(a)\, \nu_{N-1}(\mathcal{D}_a)$ (with $m - 1$ printed for $N - 1$ on the right-hand side). Evaluating the integral in Eq. (8) (line 408) gives $F(a, \mu) = \mathbf{1}_{[0, C_{\{1\}}]}(a)\, g(a)\, \nu_{N-1}(\mathcal{D}_a)$ for every probability measure $\mu$, which agrees with the $[0, C_{\mathcal{N}} - (N - 1)\mathbb{E}(\mu)]$-truncated expression whenever $(\delta_a, \mu, \dots, \mu) \in \mathcal{M}(\mathcal{C})$ (line 406) or whenever $\mu = \delta_r$ is a pure population state, whereas for a two-point feasible distribution $\mu$ in a two-user AWGN MAC, $F(a, \mu)$ can remain strictly positive for $a \in (C_{\mathcal{N}} - \mathbb{E}(\mu), C_{\{1\}}]$.
- **Lean declarations** (`EvolutionaryStability.lean`):
  - Counterexample on non-Dirac feasible $\mu$: `counterexample_lem_mixedPayoff_indicator`
  - Repaired identities: `lem_symmetricActionPayoff_eq`, `lem_symmetricActionPayoff_eq_meanBound_indicator`, `lem_symmetricActionPayoff_dirac_eq_meanBound_indicator`

### 6. Reference-Measure Coupling and Full Support in Continuous-Strategy Evolutionary Dynamics

- **Compiled location**: Section 2.5.2, Eq. (9), Theorem 2 [`thm`, Sec. 2.5.2], and the unnumbered BNN Nash-stationarity claim (`ISDG2010v3.tex`, lines 451–454, 478–483, and 485–487).
- **Statement note**: Integrating $V(a, \lambda_t) = K[\int \beta^x_a(\lambda_t)\, \lambda_t(dx) - \int \beta^a_x(\lambda_t)\, \lambda_t(dx)]$ against an arbitrary fixed reference measure $\mu \neq \lambda_t$ (Eq. (9), line 451) does not satisfy mass conservation $\frac{d}{dt}\lambda_t(\mathcal{A}) = 0$. Weighting inflow by the reference measure $\mu_{\mathrm{ref}}$ and outflow by the current population measure $\lambda_t$ (specializing to $\mu_{\mathrm{ref}} = \lambda_t$ for replicator dynamics) conserves mass identically and makes every symmetric Nash equilibrium and constrained ESS a rest point (Theorem 2 [`thm`, Sec. 2.5.2]). For the BNN Nash-stationarity converse (lines 485–487), full support of $\lambda$ (and $\mu_{\mathrm{ref}}$) on $[0, C_{\{i\}}]$ and $(\lambda, \dots, \lambda) \in \mathcal{M}(\mathcal{C})$ alone do not force $\lambda$ to be a symmetric mixed Nash equilibrium when $\lambda$ places positive probability on actions violating `isMixedActionFeasible`: a full-support mixture $\lambda$ on $[0, C_{\{0\}}]$ in a two-user AWGN MAC with $g(x) = \max(x, 0)^{70}$ is a constrained BNN rest point for all $K$ and $\mu_{\mathrm{ref}}$ yet is neither an `IsSymmetricMixedNash` nor an `IsMixedExtensionSymmetricNash` equilibrium; adding the almost-everywhere mixed-action feasibility condition (`∀ᵐ x ∂lam, isMixedActionFeasible C i x lam`) yields the full BNN equivalence.
- **Lean declarations** (`EvolutionaryDynamics.lean`):
  - Counterexample to unweighted outer $\mu$: `counterexample_outer_mu_not_mass_conserving`
  - Counterexample to BNN converse without a.e. mixed-action feasibility: `counterexample_bnn_restPoint_without_aefeasible_not_nash`
  - Repaired dynamics, rest-point theorem, and BNN equivalence: `meanDynamicsRate`, `meanDynamicsRate_univ_eq_zero`, `thm_symmetricMixedNash_isRestPoint`, `cor_constrainedESS_dirac_isRestPoint`, `thm_bnn_restPoint_iff_isSymmetricMixedNash`

### 7. MISO Maximal-Face Simplex Display vs. Multi-User AWGN MAC Capacity Bounds

- **Compiled location**: Section 2.6, Theorem 3 [`thm`, Sec. 2.6] (`ISDG2010v3.tex`, lines 610–613).
- **Statement note**: Line 612 displays $\mathrm{max\text{-}face}(\mathcal{C}) = \{(\alpha_1, \dots, \alpha_N) \mid \alpha_i \ge 0, \sum_{k \in \mathcal{N}} \alpha_k = C_{\mathcal{N}}\}$. That simplex coincides with the pure Nash equilibrium set under a single grand-coalition sum constraint, whereas under the multi-user AWGN MAC capacity region `awgnCapacityRegion`, boundary points such as $(C_{\{1,2\}}, 0)$ exceed single-user capacity bounds $C_{\{1\}} < C_{\{1,2\}}$ and are not constrained pure Nash equilibria; the constrained pure Nash set is `maxFace (subsetCapacity P h σ₀sq)`.
- **Lean declarations** (`CorrelatedEquilibrium.lean`):
  - Counterexample on AWGN MAC: `counterexample_miso_simplex_outside_awgnCapacityRegion`
  - Sum-only and AWGN MAC characterizations: `thm_sumOnly_pureNash_eq_simplex`, `thm_miso_pureNash_eq_maxFace`

### 8. Hybrid Receiver-Constraint Notation, Proposition 5 Best-Response Indices, and Optimal Receiver Support Sets ($|K^*_i| \ge 2$)

- **Compiled location**: Section 3.1 (`ISDG2010v3.tex`, lines 741, 759, and 779–780) and Section 3.2, Proposition 5 (lines 855–870, Eqs. (18)–(19)) and Proposition 6 (lines 872–891).
- **Statement note**:
  1. **Model formulation displays**: In the receiver capacity constraint display of Section 3.1 (line 741), the capacity sum is printed over $i \in \mathcal{N}$ (with swapped Cartesian factors), whereas the coalition bound sums over $i \in \Omega$ as in lines 786–809; lines 779–780 repeat $P_1 h_1 + P_2 h_2$ for $\{1,3\}$ and $\{2,3\}$ (corrected on lines 797–798); line 759 writes $\mathcal{F} = \mathcal{F}_1 \times \mathcal{F}_2$ as shorthand for the coupled feasible set `hybridFeasibleSet`.
  2. **Proposition 5 best-response displays (lines 855–870, Eqs. (18)–(19))**: Eq. (18) (line 860) and Eq. (19) (line 865) print $\sum_{k \neq i} \alpha_k p_{kj}$ over $\Omega_j$, whereas matching the receiver coalition capacity constraints requires summing over $k \in \Omega \setminus \{i\}$ and taking the minimum over $\{\Omega \subseteq \mathcal{N} \mid i \in \Omega\}$. The formalized best-response theorems (`prop_hybrid_bestResponse_ineq`, `prop_hybrid_bestResponse_rate`, `prop_hybrid_pureReceiver_feasible`) use this repaired coalition index set and sum.
  3. **Multi-receiver best responses (Proposition 6, lines 872–891)**: When $|K^*_i| \ge 2$ (`hybridOptimalReceiverSet`), assigning an arbitrary simplex distribution $\mathbf{p}_i \in \Delta(K^*_i)$ need not admit any feasible rate $\alpha_i$ maximizing `hybridExpectedPayoff` over `hybridCoupledActionSet`, and for strict-subset or pure optimal-receiver supports (such as $\mathbf{p} = [1, 0]^T$), $\alpha_i = \sum_{j \in K^*_i} \beta^*_{ij}$ fails (`prop_optimalReceiver_multi` establishes that maximization over `hybridCoupledActionSet` holds iff $\mathrm{supp}(\mathbf{p}_i) \subseteq K^*_i$ and $\alpha_i p_{ij} = \beta^*_{ij}$ whenever $p_{ij} > 0$, giving $\alpha_i = \sum_{j \in \mathrm{supp}(\mathbf{p}_i)} \beta^*_{ij}$).
- **Lean declarations** (`HybridMultipleAccess.lean`):
  - Counterexample for $|K^*_i| \ge 2$: `counterexample_optimalReceiver_multi_arbitrary_simplex`
  - Repaired hybrid model and best-response characterizations: `receiverCapacityRegion`, `hybridFeasibleSet`, `hybridRateFeasibleSet`, `prop_predeterminedRates_coupledSlice_exists_nash`, `prop_hybrid_bestResponse_ineq`, `prop_hybrid_bestResponse_rate`, `prop_hybrid_pureReceiver_feasible`, `prop_optimalReceiver_multi`, `prop_optimalReceiver_singleton`

### 9. Generalized Smith Dynamics vs. Coupled Capacity Constraints and Endogenous Splitting Payoffs

- **Compiled location**: Section 3.3.1, Proposition 7 (`ISDG2010v3.tex`, lines 927–938) and Proposition 8 (lines 941–946); Section 3.3.3, Eq. (21) and Proposition 9 (`ISDG2010v3.tex`, lines 954, 958, 975, 980, and 982).
- **Statement note**:
  1. **Proposition 7 (lines 927–938)**: Simplex Nash optimality (`∀ j j', 0 < P i j' → u i j ≤ u i j'`) implies `receiverSmithVectorField θ u P i j = 0` (`prop_nash_is_smith_restPoint`), as does any predetermined-payoff equilibrium on the coupled slice `{P' | (α, P') ∈ hybridFeasibleSet C}` when capacity-feasible pairwise probability shifts exist (`prop_predeterminedSlice_nash_is_smith_restPoint_of_feasible_switch`). Under the coupled receiver capacity bounds of `hybridFeasibleSet C` with endogenous payoffs $u_{ij}(\alpha, \mathbf{P}) = g_i(\alpha_i p_{ij})$ and strictly increasing $g_i(x) = x$, however, a strict Nash equilibrium of $\overline{\Xi}$ on the predetermined-rate coupled slice can fail to be a rest point of both `receiverSmithVectorField` and the `constrainedReceiverSwitchWeight` dynamics because capacity bounds block probability transfer toward the higher-payoff receiver.
  2. **Proposition 8 (lines 941–946)**: Equivalence between generalized Smith rest points and Nash equilibria holds for the inner-timescale game with predetermined per-receiver payoffs $u_{ij}$ (`prop_smith_restPoint_is_nash`, `smith_restPoint_iff_isNashEquilibriumOn`). When $u_{ij}(\alpha, \mathbf{P}) = g_i(\alpha_i p_{ij})$ varies endogenously with $p_{ij}$ in $\overline{\Xi}$ at fixed $\alpha_i > 0$, convex expected payoffs such as $g_i(x) = x$ admit interior Smith rest points (e.g. uniform splitting $p_{ij} = 1/2$ across identical receivers) that are not `IsHybridConstrainedNash` equilibria.
  3. **Interior rest-point display (Proposition 9, line 982)**: Writes $\chi(\sum_{j=1}^N \beta^*_{ij}, \mathbf{P}^*) = 0$ summing over $N$ instead of the receiver set $\mathcal{J}$ (`rateFromBeta`).
  4. **Extra $p_{ij}$ factor in `gFunctionVectorField` (Eq. (21) and Proposition 9, lines 954, 958, 975, 980, 982)**: Because the rate-update ODE writes $\dot{\beta}_{ij} = \bar{\mu}(C_{j,\mathcal{N}} - \sum_{i'} p_{i'j} \beta_{i'j}) p_{ij} \beta_{ij}$ (`gFunctionVectorField`) with an extra factor of $p_{ij}$ in $p_{ij}\beta_{ij}$, at any interior rest point $(\beta^*, \mathbf{P}^*)$ with $\beta^*_{ij} = \alpha^*_i p^*_{ij}$, $\alpha^*_i > 0$, $p^*_{ij} > 0$, and $|\mathcal{J}| \ge 2$ receivers (`interior_hybrid_restPoint_effective_infeasible`), one has $C_{j,\mathcal{N}} = \sum_i \alpha^*_i (p^*_{ij})^2 < \sum_i \alpha^*_i p^*_{ij}$, violating the receiver capacity constraints when $C_{j,\mathcal{N}} = C_j(\mathcal{N})$. Conversely (`counterexample_hybrid_nash_not_hybridEvoDynamics_restPoint`), on a one-user two-receiver symmetric AWGN system, the interior Nash equilibrium $(\alpha^*, \mathbf{P}^*) = ([2\log 2], [1/2, 1/2])$ with $\beta^*_{ij} = \alpha^*_i p^*_{ij}$ is not a rest point of `hybridEvoDynamics` for any $\bar{\mu} \ne 0$.
- **Lean declarations** (`HybridDynamics.lean`):
  - Counterexamples for Proposition 7 under coupled capacity constraints: `counterexample_predetermined_nash_not_smith_restPoint`, `counterexample_predetermined_nash_not_smith_restPoint_awgn`
  - Counterexamples for Proposition 8 under endogenous $g_i(\alpha_i p_{ij})$: `counterexample_smith_restPoint_not_hybridConstrainedNash`, `counterexample_smith_restPoint_not_hybridConstrainedNash_awgn`
  - Counterexample & infeasibility for extra $p_{ij}$ factor in `gFunctionVectorField`: `interior_hybrid_restPoint_effective_infeasible`, `counterexample_hybrid_nash_not_hybridEvoDynamics_restPoint`
  - Predetermined per-receiver payoff & slack-switch results: `prop_nash_is_smith_restPoint`, `prop_smith_restPoint_is_nash`, `receiverSmithVectorField_eq_zero_iff`, `smith_restPoint_iff_isNashEquilibriumOn`, `prop_predeterminedSlice_nash_is_smith_restPoint_of_feasible_switch`, `prop_interior_hybrid_restPoint`

### 10. Capacity Infeasibility of Reported Rates in the Two-User Three-Receiver Numerical Example

- **Compiled location**: Section 3.4 (`ISDG2010v3.tex`, lines 989, 999, and 1012; Figure 11 / `alpha.eps`).
- **Statement note**: For the stated channel parameters ($P_{ij} = 1\,\mathrm{mW}$, $\sigma^2 = 10^{-2}\,\mathrm{mW}$, $h_{i1} = 0.1, h_{i2} = 0.2, h_{i3} = 0.3$), each user's total single-user capacity across the three receivers is $\sum_{j=1}^3 C_{j,\{i\}} = \log(11) + \log(21) + \log(31) = \log 7161 < 9$ nats (approximately $8.88$). Consequently, both the predetermined rate $\alpha = [10, 20]^T$ (line 999) and the reported equilibrium rate $\alpha = [15.87, 23.19]^T$ (line 1012, claiming satisfaction of the Section 2 / Section 2.1 capacity constraints; note also Figure 11 plots $\alpha_1 \approx 32.9$, $\alpha_2 \approx 23.19$) lie outside `hybridRateFeasibleSet`.
- **Lean declarations** (`HybridDynamics.lean`):
  - Infeasibility proofs: `twoUserThreeRxPredeterminedAlpha_notMem_hybridRateFeasibleSet`, `twoUserThreeRxReportedEqAlpha_notMem_hybridRateFeasibleSet`
  - Verified feasible initial condition & compactness: `twoUserThreeRxInit_mem_hybridFeasibleSet`, `nonempty_twoUserThreeRx_hybridFeasibleSet`, `isCompact_twoUserThreeRx_boundedHybridFeasibleSet`
