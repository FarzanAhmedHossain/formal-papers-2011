# On Mean-Square Boundedness of Stochastic Linear Systems with Quantized Observations (`arXiv:1103.4959v2`)

## Formalization Notes

- **Theorem 2 (interior-ball norm hypotheses `hq_ball` and `bdd_on_ball`)**: Theorem 2 states conditions (a)–(b) for $z \notin B_r$, and the remark immediately following Theorem 2 (`quan_arx.tex:190`) observes that the quantization rule inside $B_r$ does not affect mean-square boundedness. In the formalization, two explicit interior-ball regularity hypotheses are made visible:
  - `IsRadialQuantizer` includes `bdd_on_ball : ∃ R₀, 0 ≤ R₀ ∧ ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ R₀` (automatically satisfied by any finite-alphabet quantizer via `IsRadialQuantizer.ofFiniteRange`), which ensures that the block control norm $\|\bar{u}_{\kappa t}\|$ is uniformly bounded for the fourth-moment increment step (`quan_arx.tex:245–251`) and all-time interpolation (`mean_square_bounded_of_orthogonal_bddOnBall`).
  - `mean_square_bounded_of_orthogonal` and `mean_square_bounded_of_lyapunovStable_conj` additionally take `hq_ball : ∀ z, ‖z‖ ≤ r → ‖q z‖ ≤ r` so that the specific control bound $\|u_s\| \le U_{\max}$ holds for $U_{\max} \ge r / \sigma_{\min}(\mathcal{R}_\kappa(A, B))$ (without `hq_ball`, even a finite-alphabet radial quantizer assigning a point inside $\overline{B_r}$ to a vector of norm greater than $r$ can exceed $r / \sigma_{\min}(\mathcal{R}_\kappa(A, B))$). The concrete 2D sector quantizer `sectorQuantizer2D` (Figure 1, Section 1) maps $B_r$ to $0$ and $\partial B_r$ to bins of norm $r$, satisfying both guards.
  - Note also that `IsRadialQuantizer` states the exterior radial/norm/angle axioms on $\{z : r < \|z\|\}$ (matching the Section 2 drift step on $\{\|x_{\kappa t}\| > r\}$, `quan_arx.tex:219`), while `bdd_on_ball` and `hq_ball` cover the closed ball $\{z : \|z\| \le r\}$ including $\partial B_r$.
- **Theorem 2 (similarity-transformation scope in `mean_square_bounded_of_lyapunovStable_conj`)**: Section 1 (`quan_arx.tex:174`) cites Ramponi et al. (2010, §3.4) to reduce a general Lyapunov-stable matrix $A$ to orthogonal $A \in O(d)$ via a change of basis. Here `mean_square_bounded_of_orthogonal` and `mean_square_bounded_of_orthogonal_bddOnBall` directly formalize the orthogonal case $A \in O(d)$, while `mean_square_bounded_of_lyapunovStable_conj` formalizes matrices conjugate to an orthogonal matrix via an invertible basis-change matrix $P_{\mathrm{mat}}$ (`P_mat * A * P_mat⁻¹ ∈ O(d)`), with the radial quantizer, radius threshold, and singular-value bound applied in $P_{\mathrm{mat}}$-coordinates (covering diagonalizable/semisimple matrices with unimodular eigenvalues rather than the general block-Schur decomposition with strictly contractive $|\lambda| < 1$ blocks from Ramponi et al. 2010, §3.4).
- **Section 3 instantiation (`mean_square_bounded_example_sec3`)**: Section 3 presents a numerical Monte Carlo simulation averaging $1000$ runs with Gaussian noise $w_t \sim \mathcal{N}(0, I_2)$ rather than a theorem. In Lean, `mean_square_bounded_example_sec3` instantiates Theorem 2 on the exact Section 3 system matrices $(A, B)$, initial condition $x_0 = (10, 10)^\top$, reachability index $\kappa = 2$, and $8$-sector radial quantizer `sectorQuantizer2D 10 8` ($r = 10$, $\varphi = \pi/8$, $U_{\max} = 20$), using i.i.d. zero-mean Rademacher noise taking values $(\pm 1, 0)^\top$ ($C_4 = 1$) rather than Gaussian $\mathcal{N}(0, I_2)$ noise.

## Source & Attribution

- **Title**: *On mean-square boundedness of stochastic linear systems with quantized observations*
- **Author(s)**: Debasish Chatterjee, Peter Hokayem, Federico Ramponi, John Lygeros
- **Copyright**: Copyright © 2011 Debasish Chatterjee, Peter Hokayem, Federico Ramponi, John Lygeros (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1103.4959 (`arXiv:1103.4959v2`); arXiv math.OC (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, and main theorems of Debasish Chatterjee, Peter Hokayem, Federico Ramponi, and John Lygeros, *On mean-square boundedness of stochastic linear systems with quantized observations* (`arXiv:1103.4959v2`, `quan_arx.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper considers discrete-time stochastic linear control systems
$$x_{t+1} = A x_t + B u_t + w_t, \quad t \in \mathbb{N}_0,$$
with state $x_t \in \mathbb{R}^d$, control input $u_t \in \mathbb{R}^m$, mutually independent mean-zero noise $(w_t)_{t \in \mathbb{N}_0}$ having uniformly bounded fourth moments $C_4 \coloneqq \sup_{t \in \mathbb{N}_0} \mathsf{E}[\|w_t\|^4] < \infty$, and quantized state observations $\mathfrak{q}(x_t)$. Under $\kappa$-step reachability of $(A, B)$, Lyapunov stability (reduced by change of basis to orthogonal $A \in O(d)$), a radial quantizer on $\partial B_r$ with maximal angular error $\varphi \in [0, \pi/4)$ and radius
$$r > \frac{\sqrt{\kappa}\,\sigma_{\max}(\mathcal{R}_\kappa(A, I)) \sqrt[4]{C_4}}{\cos(\varphi) - \sin(\varphi)},$$
and control magnitude bound $U_{\max} \ge r / \sigma_{\min}(\mathcal{R}_\kappa(A, B)^\top)$, successive $\kappa$-step applications of the quantized policy
$$\begin{pmatrix} u_{\kappa t} \\ \vdots \\ u_{\kappa(t+1)-1} \end{pmatrix} = -\mathcal{R}_\kappa(A, B)^+ A^\kappa \mathfrak{q}(x_{\kappa t})$$
keep the control inputs uniformly bounded by $U_{\max}$ and guarantee uniform mean-square boundedness $\sup_{t \in \mathbb{N}_0} \mathsf{E}[\|x_t\|^2] < \infty$.

## Module Map

- [`Papers/arxiv-1103.4959.lean`](Papers/arxiv_1103_4959/): Root umbrella importing all formalization modules for `arXiv:1103.4959v2`.
- [`Papers/arxiv-1103.4959/QuantizerGeometry.lean`](Papers/arxiv_1103_4959/QuantizerGeometry.lean): Radial $r$-saturation $\mathrm{sat}_r$, rank-one orthogonal projections $\Pi_v$ and $\Pi_v^\perp$, radial quantizer predicates, Euclidean angular-error contraction bounds, and the explicit two-dimensional $N$-sector finite-alphabet radial quantizer (corresponding to Figure 1 in Section 1).
- [`Papers/arxiv-1103.4959/QuantizedControl.lean`](Papers/arxiv_1103_4959/QuantizedControl.lean): Multi-step reachability matrix control policy, closed-loop trajectory recursion, uniform input norm bounds via the Moore–Penrose pseudoinverse, filtration measurability and independence, and block-noise fourth-moment estimates.
- [`Papers/arxiv-1103.4959/MeanSquareBoundedness.lean`](Papers/arxiv_1103_4959/MeanSquareBoundedness.lean): Standing noise assumptions (`Assumption 1`), the Pemantle–Rosenthal uniform $L^2$ drift theorem (`Proposition 3`), interpolation from the $\kappa$-subsampled grid to all time steps, the main mean-square boundedness theorems (`Theorem 2`) for orthogonal and similarity-transformed Lyapunov-stable systems, and a concrete two-dimensional system instantiation on the parameters of Section 3.

## Scope & Supporting Library Modules

- Every mathematical assumption, proposition, and theorem in `quan_arx.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the scope and interior-ball hypotheses documented in `## Formalization Notes`. Section 3's numerical Monte Carlo simulation figure (`quantized_all.pdf`, averaging 1,000 simulated trajectories with Gaussian $\mathcal{N}(0, I_2)$ noise) is an empirical numerical experiment rather than a mathematical theorem; `mean_square_bounded_example_sec3` verifies Theorem 2 on the same system matrices, initial condition, and 8-sector radial quantizer with i.i.d. Rademacher noise.
- Reusable foundational results developed alongside this formalization reside in:
  - `PaperLib.Optimization.Control.Controllability.ReachabilityMatrix` (block reachability matrices, affine control trajectories, and block-vector norm bounds),
  - `PaperLib.Analysis.Matrix.PseudoinverseNorm` (spectral norms and vector bounds for the Moore–Penrose pseudoinverse and orthogonal matrix powers), and
  - `PaperLib.Probability.Martingale.PemantleRosenthal` (the Pemantle–Rosenthal uniform $L^2$ boundedness theorem for sequences with negative drift above a threshold and bounded fourth-moment increments).
