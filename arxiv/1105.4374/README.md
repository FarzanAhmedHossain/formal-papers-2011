# A Sharp Inequality for Holomorphic Functions on the Polydisc (`arXiv:1105.4374v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Marijan Marković, *"A Sharp inequality for holomorphic functions
on the polydisc"* (`arXiv:1105.4374v3`, `math.CV`, 2011), proved natively under standard Lean
axioms with zero megatheorems and zero `sorry`s.

## Mathematical Summary

For integers $n \ge 0$ and $m \ge 2$, exponents $p_1, \dots, p_m > 0$, and holomorphic Hardy
functions $f_j \in H^{p_j}(\mathbf{U}^n)$ on the unit polydisc $\mathbf{U}^n \subset \mathbf{C}^n$,
**Theorem 1.3** (`burbea_polydisc_le`, `burbea_polydisc_eq_iff`) establishes the sharp weighted
Bergman inequality
$$\int_{\mathbf{U}^n} \prod_{j=1}^m |f_j(z)|^{p_j}\,d\mu_{\mathbf{m-2}}(z)
  \le \prod_{j=1}^m \int_{\mathbf{T}^n} |f_j^*(\omega)|^{p_j}\,dm_n(\omega),$$
where $d\mu_{\mathbf{m-2}}(z) = \prod_{k=1}^n \frac{m-1}{\pi}(1 - |z_k|^2)^{m-2}\,dx_k\,dy_k$ and
$dm_n$ is normalized Haar measure on the distinguished torus $\mathbf{T}^n$, with equality if and
only if either some $f_j \equiv 0$ or all $f_j$ are nonzero scalar multiples of powers
$K_n(z, \zeta)^{2/p_j}$ of a common Szegő reproducing kernel ($\zeta \in \mathbf{U}^n$).

From Theorem 1.3 and conformal invariance, the formalization establishes:
- **Corollary 1.4** (`norm_betaContinuousMultilinearMap_eq_one`): for $p \ge 1$ and $m \ge 2$, the
  $m$-linear multiplication operator $\beta : \prod_{j=1}^m H^p(\mathbf{U}^n) \to
  A^p_{\mathbf{m-2}}(\mathbf{U}^n)$ has operator norm $\|\beta\| = 1$.
- **Corollary 1.5** (`burbea_polydisc_single_le`, `burbea_polydisc_single_eq_iff`,
  `norm_hardyToWeightedBergmanMultCLM_eq_one`, `strebel_disc_le`, `burbea_single_disc_le`): the
  single-function sharp inequality $\|I_{p,m}(f)\|_{A^{mp}_{\mathbf{m-2}}} \le \|f\|_{H^p}$, its
  equality characterization, $\|I_{p,m}\| = 1$ ($p \ge 1$), and the Strebel ($n = 1, m = 2$) and
  Burbea ($n = 1, m \ge 2$) specializations.
- **Section 2 Potential-Theoretic Infrastructure**: Riesz–Green representation and Littlewood's
  radial limit theorem for subharmonic functions on $\mathbf{U}$, Privalov spaces $h^p_{PL}$, Szegő
  outer majorants, **Lemma 2.1** (`burbea_privalov_disc_le`, `burbea_privalov_disc_eq_iff`),
  Ronkin's parametric subharmonicity theorems (**Propositions 2.2–2.3**), Vitali's convergence
  theorem (**Theorem 2.4**), and slice Privalov regularity (**Lemma 2.5**).
- **Remark 2.6 & Theorem 2.7** (`genPolydisc_burbea_vec_le`, `genPolydisc_burbea_euclideanVec_le`,
  `genPolydisc_burbea_scalar_eq_iff`, `genPolydisc_burbea_scalar_eq_conformal_iff`,
  `mateljevic_pavlovic_le`, `mateljevic_pavlovic_eq_iff`): planar and generalized-polydisc Hardy
  and Smirnov spaces, Bremermann's reproducing kernel $K_{\Omega^n}$, the Poincaré metric
  $\lambda_{\Omega^n}$, the sharp vector-valued inequality on generalized polydiscs $\Omega^n$,
  both scalar equality characterizations, and the Mateljević–Pavlović ($n = 1, m = 2$) theorem.

## Module Overview

| Module | Contents & `main.tex` Correspondence |
| :--- | :--- |
| [HardyGeometry.lean](Papers/arxiv_1105_4374/HardyGeometry.lean) | Polydisc geometry, torus Haar orthogonality, diagonal $H^p$ norms, Banach instances (`§1.1`) |
| [RadialBoundary.lean](Papers/arxiv_1105_4374/RadialBoundary.lean) | Non-tangential/radial limits, Fatou/Riesz theorems on $H^p(\mathbf{U}^n)$, Poisson majorants (`§1.1`) |
| [WeightedBergman.lean](Papers/arxiv_1105_4374/WeightedBergman.lean) | Normalized weighted Bergman measures $d\mu_{\mathbf{q}}$, spaces $A^p_{\mathbf{q}}(\mathbf{U}^n)$, $H^p \hookrightarrow A^p_{\mathbf{q}}$ (`§1.1`) |
| [Defs.lean](Papers/arxiv_1105_4374/Defs.lean) | Szegő kernel $K_n(z, \zeta)$, reproducing property, Szegő power vectors $K_n^{2/p}(\cdot, \zeta)$ (`§1.1`, `§1.3`, Eq. (1.1)–(1.2)) |
| [SubharmonicEReal.lean](Papers/arxiv_1105_4374/SubharmonicEReal.lean) | $[-\infty, +\infty)$-valued subharmonic functions `IsSubharmonicERealOn` (`§2`, Proposition 2.3) |
| [LogSubharmonic.lean](Papers/arxiv_1105_4374/LogSubharmonic.lean) | Logarithmically subharmonic functions `IsLogSubharmonicOn`, scalar and $\mathbf{C}^l$-valued norms (`§2`, Proposition 2.3, Remark 2.6) |
| [RonkinVitali.lean](Papers/arxiv_1105_4374/RonkinVitali.lean) | Propositions 2.2–2.3 (Ronkin parametric subharmonicity), Vitali Theorem 2.4, and source-remark counterexamples (`§2`) |
| [BurbeaSeries.lean](Papers/arxiv_1105_4374/BurbeaSeries.lean) | Combinatorial multinomial convolution kernel and Hilbert-space Gram inequality (`§1.3`, Proposition 1.2) |
| [BurbeaDisc.lean](Papers/arxiv_1105_4374/BurbeaDisc.lean) | Sharp complex-analytic Burbea inequality and equality characterization on $H^{p_j}(\mathbf{U})$ (`§1.3`, Proposition 1.1; used in `§2`) |
| [HardySlice.lean](Papers/arxiv_1105_4374/HardySlice.lean) | Polydisc slice Hardy functions, radial maximal bounds, and Lemma 2.5 (`§2`, Eq. (2.3)) |
| [SliceBergmanBranch.lean](Papers/arxiv_1105_4374/SliceBergmanBranch.lean) | Continuity of weighted Bergman slice integrals and zero-free holomorphic $p/2$-power branches (`§2`) |
| [LittlewoodGreen.lean](Papers/arxiv_1105_4374/LittlewoodGreen.lean) | Unit-disc Poisson integrals and Littlewood Green potential convergence (`§2`, Lemma 2.1) |
| [GreenRepresentation.lean](Papers/arxiv_1105_4374/GreenRepresentation.lean) | Planar Green kernel bounds and smooth unit-disc Green representation formula (`§2`, Lemma 2.1) |
| [RieszMeasure.lean](Papers/arxiv_1105_4374/RieszMeasure.lean) | Finite weighted Riesz measure construction for non-positive subharmonic functions on $\mathbf{U}$ (`§2`, Lemma 2.1) |
| [LittlewoodRadial.lean](Papers/arxiv_1105_4374/LittlewoodRadial.lean) | Littlewood's radial limit theorem and subharmonic Poisson majorization on $\mathbf{U}$ (`§2`, Lemma 2.1) |
| [PrivalovSpace.lean](Papers/arxiv_1105_4374/PrivalovSpace.lean) | Privalov spaces $h^p_{PL}$, Szegő outer majorants, and Lemma 2.1 (`§2`, Eq. (2.1)–(2.2)) |
| [MainTheorem.lean](Papers/arxiv_1105_4374/MainTheorem.lean) | Theorem 1.3 (Eq. (1.9)), Corollary 1.4, Corollary 1.5, Strebel (Eq. (1.5)) & Burbea (Eq. (1.6)) specializations (`§1.2–1.3`, `§2`) |
| [DomainHardy.lean](Papers/arxiv_1105_4374/DomainHardy.lean) | Conformal maps, Kellogg–Warschawski boundary measures on $C^{1,\alpha}$ domains and $\partial \Omega^n$ (`§2`, Remark 2.6) |
| [DomainPlanarHardy.lean](Papers/arxiv_1105_4374/DomainPlanarHardy.lean) | Harmonic-majorant Hardy spaces $H^p(\Omega)$ and conformal pullback equivalence (`§2`, Remark 2.6) |
| [DomainSmirnov.lean](Papers/arxiv_1105_4374/DomainSmirnov.lean) | Planar Smirnov spaces $E^p(\Omega)$, Duren Theorem 10.2 derivative bounds, and Remark 2.6 counterexample witnesses (`§2`, Remark 2.6) |
| [BremermannPoincare.lean](Papers/arxiv_1105_4374/BremermannPoincare.lean) | Bremermann reproducing kernel $K_{\Omega^n}$ (Eq. (2.4)) and Poincaré metric $\lambda_{\Omega^n}$ (`§2`, Remark 2.6) |
| [VectorGeneralizedPolydisc.lean](Papers/arxiv_1105_4374/VectorGeneralizedPolydisc.lean) | Vector-valued $H^p(\mathbf{U}^n)$ & $H^p(\Omega^n)$ spaces and Theorem 2.7 inequality (`§2`, Remark 2.6, Theorem 2.7) |
| [GeneralizedPolydisc.lean](Papers/arxiv_1105_4374/GeneralizedPolydisc.lean) | Scalar equality characterizations in Theorem 2.7 and Mateljević–Pavlović Eq. (1.4) (`§1.2`, `§2`, Remark 2.6, Theorem 2.7) |

## Formalization Notes

This section records four local mathematical discrepancies identified while formalizing Marijan
Marković, *"A Sharp inequality for holomorphic functions on the polydisc"* (`arXiv:1105.4374v3`,
`main.tex`), together with their machine-checked counterexamples, non-vacuity witnesses, and sharp
repaired theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
None of these four local discrepancies affect the paper's main theorems (**Theorem 1.3**,
**Corollaries 1.4–1.5**, and **Theorem 2.7**).

### 1. Proposition 2.2 (`main.tex` lines 637–644): Domain Typo and Missing Local Upper Domination

- **Source statement**: For domains $\Omega \subseteq \mathbf{R}^n$ and $\Delta \subseteq
  \mathbf{R}^k$, an upper semicontinuous function $f(x, y)$ on $\Omega \times \Delta$, a positive
  measure $\mu$ on $\Delta$, and $E \subseteq \Delta$ with $\mu(E) < \infty$, Proposition 2.2
  asserts that if $f(\cdot, y)$ is (logarithmically) subharmonic for all (almost all with respect
  to $\mu$) "$y \in \Omega$", then $\varphi(x) := \int_E f(x, y)\,d\mu(y)$ ($x \in \Omega$) is
  (logarithmically) subharmonic.
- **Discrepancy**: First, "$y \in \Omega$" (`main.tex` line 643) is a typographical error for
  $y \in E$ (or $y \in \Delta$). Second, $\mu(E) < \infty$ alone does not ensure local upper
  domination or finiteness $\varphi(x) < +\infty$ when $E \subseteq \Delta$ is not relatively
  compact: on $\Omega = \mathbf{U} \subset \mathbf{C} \cong \mathbf{R}^2$ and
  $\Delta = E = (0, 1) \subset \mathbf{R}$ with Lebesgue measure $\mu(E) = 1 < \infty$, the smooth
  positive kernel $f(z, y) = 1 + |z|^2 / y$ is logarithmically subharmonic (and subharmonic) in
  $z$ for each $y \in (0, 1)$, yet $\int_0^1 (1 + |z|^2 / y)\,dy = 1$ at $z = 0$ and $+\infty$ for
  every $z \ne 0$, violating upper semicontinuity and subharmonicity (`< ⊤`). (Ronkin's monograph
  requires $E \Subset \Delta$ to be relatively compact so upper semicontinuity yields a uniform
  upper bound on $K \times \overline{E}$, which is the exact case used by the paper on compact
  $E = \mathbf{T}$.)
- **Machine-checked counterexample & repaired theorems** ([RonkinVitali.lean](Papers/arxiv_1105_4374/RonkinVitali.lean)):
  - Counterexample and non-vacuity witness:
    `Papers.arxiv_1105_4374.ronkinCounterexampleFn`,
    `Papers.arxiv_1105_4374.ronkin_counterexample_nonvacuous`,
    `Papers.arxiv_1105_4374.ronkin_counterexample_not_subharmonic_ereal`.
  - Sharp repaired theorems (under local integrable upper domination or compactness of $S$):
    `Papers.arxiv_1105_4374.ronkin_parametric_subharmonic_ereal`,
    `Papers.arxiv_1105_4374.ronkin_parametric_subharmonic_ereal_of_isCompact`,
    `Papers.arxiv_1105_4374.ronkin_parametric_subharmonic`,
    `Papers.arxiv_1105_4374.ronkin_parametric_logSubharmonic`,
    `Papers.arxiv_1105_4374.ronkin_parametric_logSubharmonic_of_isCompact`.

### 2. Theorem 2.4 (Vitali, `main.tex` lines 655–664): Uniform $L^1$ Boundedness vs. Uniform Integrability

- **Source statement**: Immediately after stating Vitali's convergence theorem for a sequence
  $h_n : X \to \mathbf{C}$ on a finite measure space $(X, \mu)$, `main.tex` lines 662–663 add:
  *"In particular, if $\sup_n \int_X |h_n|\,d\mu < \infty$, then the previous condition holds."*
- **Discrepancy**: On a finite non-atomic measure space such as $([0, 1], dx)$ or $(\mathbf{T},
  dm_1)$, uniform $L^1$ boundedness does **not** imply uniform integrability: the complex-valued
  spike sequence $h_n(x) = (n + 1)\,\mathbf{1}_{(0, 1/(n+1)]}(x)$ satisfies
  $\int_0^1 |h_n(x)|\,dx = 1$ for all $n$ and $h_n(x) \to 0$ everywhere on $[0, 1]$, yet is not
  uniformly integrable and $\int_0^1 |h_n(x)|\,dx \not\to 0$. (Uniform $L^p$ boundedness for some
  $p > 1$, the de la Vallée Poussin criterion, does imply uniform integrability.) In the paper's
  subsequent proof of Lemma 2.5 (`main.tex` lines 672–711, specifically lines 700–710), uniform
  integrability holds genuinely via Hardy radial maximal domination rather than from $L^1$
  boundedness alone.
- **Machine-checked counterexample & Vitali theorems** ([RonkinVitali.lean](Papers/arxiv_1105_4374/RonkinVitali.lean)):
  - Counterexample and non-vacuity witness:
    `Papers.arxiv_1105_4374.vitaliSpikeComplex`,
    `Papers.arxiv_1105_4374.vitaliSpikeComplex_nonvacuous`,
    `Papers.arxiv_1105_4374.not_unifIntegrable_vitaliSpikeComplex`,
    `Papers.arxiv_1105_4374.not_tendsto_integral_norm_vitaliSpikeComplex`.
  - Exact Vitali convergence theorem under uniform integrability and $L^p$ ($p > 1$) sufficiency:
    `Papers.arxiv_1105_4374.vitali_tendsto_integral_norm`,
    `Papers.arxiv_1105_4374.vitali_tendsto_integral`,
    `Papers.arxiv_1105_4374.vitali_tendsto_integral_norm_sub`,
    `Papers.arxiv_1105_4374.unifIntegrable_of_lintegral_rpow_le`.

### 3. Remark 2.6 (`main.tex` lines 775–776): Duren Theorem 10.2 Paraphrased as Bi-Lipschitz Conformal Map

- **Source statement**: Comparing the harmonic-majorant Hardy space $H^p(\Omega)$ and the Smirnov
  space $E^p(\Omega)$ on a simply connected planar domain $\Omega$, `main.tex` lines 775–776 write:
  *"These generalizations coincide if and only if the conformal mapping of $\Omega$ onto the unit
  disc is a bi-Lipschitz mapping (by [Duren, Theorem 10.2])."*
- **Discrepancy**: Duren's Theorem 10.2 states that $E^p(\Omega) = H^p(\Omega)$ when $\Omega$ is a
  Smirnov domain whose Riemann map $\psi : \mathbf{U} \to \Omega$ satisfies $0 < c \le |\psi'(w)|
  \le C < \infty$ on $\mathbf{U}$ (equivalently, $\psi$ is locally bi-Lipschitz in the intrinsic
  path metric). Global Euclidean bi-Lipschitzness fails on slit-annulus domains where $\partial
  \Omega$ self-contacts from opposite sides: on $\Omega = \exp(\pi \mathbf{U}) = \{z \in
  \mathbf{C} \setminus (-\infty, 0] : |\log z| < \pi\}$, $\psi(w) = e^{\pi w}$ is conformal and
  bijective onto $\Omega$ with $\pi e^{-\pi} \le |\psi'(w)| \le \pi e^{\pi}$, so $H^p(\Omega) =
  E^p(\Omega)$ holds for every $p > 0$, yet **no** conformal bijection $\varphi : \Omega \to
  \mathbf{U}$ is Lipschitz on $\Omega$ because $z_k^\pm = \exp(\pm i \pi (1 - (k+2)^{-1})) \to -1$
  in $\mathbf{C}$ while $|\varphi(z_k^+) - \varphi(z_k^-)|$ stays bounded away from $0$.
- **Machine-checked counterexample & repaired Duren theorem** ([DomainSmirnov.lean](Papers/arxiv_1105_4374/DomainSmirnov.lean)):
  - Counterexample and non-vacuity witness:
    `Papers.arxiv_1105_4374.expPiDomain`,
    `Papers.arxiv_1105_4374.expPiDomain_nonvacuous`,
    `Papers.arxiv_1105_4374.not_lipschitz_conformal_expPiDomain`.
  - Sharp derivative-bound equivalence theorem:
    `Papers.arxiv_1105_4374.memDomainHarmonicHardy_iff_memDomainSmirnov_of_deriv_bounds`.

### 4. Remark 2.6 (`main.tex` line 780): Norm Equivalence vs. Literal Norm Equality $\|\cdot\|_{H^p} = \|\cdot\|_{E^p}$

- **Source statement**: `main.tex` line 780 states *"In particular, $H^p(\Omega^n) = E^p(\Omega^n)$
  and $\|\cdot\|_{H^p} = \|\cdot\|_{E^p}$, if the distinguished boundary $\partial \Omega^n$ is
  sufficiently smooth"*, before fixing the distinguished-boundary arc-length norm in lines 783–785:
  $\|f\|_{H^p(\Omega^n)} = ((2\pi)^{-n} \int_{\partial \Omega^n} |f(z)|^p\,|dz_1|\cdots|dz_n|)^{1/p}$.
- **Discrepancy**: Under Duren's standard definitions, the harmonic-majorant norm on $\Omega =
  D(0, 2)$ satisfies $\|1\|_{H^p(D(0, 2)), z_0} = 1$ for every basepoint $z_0 \in D(0, 2)$
  (harmonic measure has total mass $1$), whereas the conformal-invariant Smirnov / normalized
  arc-length norm (`main.tex` lines 783–785) satisfies $\|1\|_{E^p(D(0, 2))} = ((2\pi)^{-1}
  \int_{\partial D(0, 2)} |dz|)^{1/p} = 2^{1/p} \ne 1$. The two norms are **equivalent** (two-sided
  bounded ratios), not literally equal, and **Theorem 2.7** holds with sharp constant $1$ under the
  distinguished-boundary Smirnov norm explicitly displayed in `main.tex` lines 783–785.
- **Machine-checked counterexample & sharp repaired theorems**
  ([DomainSmirnov.lean](Papers/arxiv_1105_4374/DomainSmirnov.lean), [VectorGeneralizedPolydisc.lean](Papers/arxiv_1105_4374/VectorGeneralizedPolydisc.lean), [GeneralizedPolydisc.lean](Papers/arxiv_1105_4374/GeneralizedPolydisc.lean)):
  - Counterexample on `Metric.ball (0 : ℂ) 2`:
    `Papers.arxiv_1105_4374.domainHarmonicHardyNorm_ne_domainSmirnovNorm_ball_two`.
  - Two-sided norm equivalence and Theorem 2.7 under the `main.tex:783-785` norm:
    `Papers.arxiv_1105_4374.memDomainHarmonicHardy_iff_memDomainSmirnov_of_deriv_bounds`,
    `Papers.arxiv_1105_4374.genPolydiscHardyVecNorm_scalar_eq_boundary_integral`,
    `Papers.arxiv_1105_4374.genPolydisc_burbea_vec_le`,
    `Papers.arxiv_1105_4374.genPolydisc_burbea_scalar_eq_iff`,
    `Papers.arxiv_1105_4374.genPolydisc_burbea_scalar_eq_conformal_iff`.

## Source & Attribution

- **Title**: *A Sharp inequality for holomorphic functions on the polydisc*
- **Author(s)**: Marijan Marković
- **Copyright**: Copyright © 2011 Marijan Marković (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1105.4374v3 (`arXiv:1105.4374v3`); arXiv math.CV (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
