# Hypercontractivity and its applications (`arXiv:1101.2913v1`)

Lean 4 (`v4.36.0`) formalization of Punyashloka Biswal, *"Hypercontractivity and its
applications"* (`arXiv:1101.2913v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) across 11 modules under `namespace Papers.arxiv_1101_2913`.

All sound compiled definitions, lemmas, theorems, and unnumbered results in
`main.tex` (`arXiv:1101.2913v1`) are proved unconditionally under standard Lean axioms,
with compiling disproofs and sharp repairs for four statement discrepancies (§2.3, Theorems 8, 9,
and 10) and a compiling refutation of the literal endpoint-distance claim of Theorem 12
(Constructive big core, which has no downstream dependent theorems in the paper).

## Source & Attribution

- **Title**: *Hypercontractivity and its applications*
- **Author(s)**: Punyashloka Biswal
- **Copyright**: Copyright © 2011 Punyashloka Biswal (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1101.2913 (`arXiv:1101.2913v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 12 (Constructive big core) (`main.tex:584–589`, `arXiv:1101.2913v1`)**: Refuted under all
  standing ARV SDP $\ell_2^2$-metric and $(\sigma, \delta, \ell)$-core hypotheses by
  `Papers.arxiv_1101_2913.constructive_big_core_literal_false` and
  `Papers.arxiv_1101_2913.constructive_big_core_expected_count_zero` (paired with the
  standing-hypothesis non-vacuity witness `Papers.arxiv_1101_2913.isMatchingCore_nonvacuous`,
  the $\ell_2^2$ chain-length bound `Papers.arxiv_1101_2913.coreChain_dist_le_sqrt_mul`, and the
  positive correlated-Gaussian step consequence
  `Papers.arxiv_1101_2913.sherman_active_direction_step_bound` from Theorem 11).
  Under the SDP $\ell_2^2$-triangle inequality (`main.tex:544`), every $k$-edge chain in a
  $(\sigma, \delta, \ell)$-core has endpoint Euclidean distance at most
  $\sqrt{k}\,\ell \le \sqrt{P}\,\ell < P\ell$ for every $P \ge 2$ (as Biswal notes in the
  preceding prose at `main.tex:564–566`, where projection $|\langle a - b, u\rangle|$ grows
  linearly in the chain length $p$ while Euclidean distance $\|a - b\|$ grows only as $\sqrt{p}$).
  Consequently, for every $P \ge 2$ and every distribution over sequences of $\le P$ direction
  vectors, zero chains have endpoints at Euclidean distance $\ge P\ell$, so the expected count is
  $0 < \exp(-O(P^2)n)$.

Downstream results not formalized (depend on refuted Theorem 12): None.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1101_2913` | Root umbrella exporting all 11 submodules |
| `Papers.arxiv_1101_2913.CubeFoundations` | Cube Fourier basis, Dirichlet form, Bonami–Gross–Beckner kernel, Lemmas 1, 3, 4, and §2.3 two-point LSI |
| `Papers.arxiv_1101_2913.GrossHypercontractivity` | §2.1 Poincaré inequality, Theorem 5 (tensoring & exact constant), and Theorem 2 (Gross hypercontractivity equivalence) |
| `Papers.arxiv_1101_2913.BooleanFunctions` | Theorem 6 (KKL / Talagrand) and Theorem 8 (Friedgut's junta theorem, disproof + repair) |
| `Papers.arxiv_1101_2913.SchreierHeatSemigroup` | Finite Schreier graphs, symmetric heat semigroup, Poincaré & Gross hypercontractivity |
| `Papers.arxiv_1101_2913.SchreierKKL` | Theorem 7 (O'Donnell–Wimmer Schreier KKL) and non-Abelian $S_3$ non-vacuity witness |
| `Papers.arxiv_1101_2913.GaussianLogSobolev` | Theorem 9 (Gross Gaussian LSI via CLT, disproof of $\alpha = 1$ + sharp $\alpha = 1/4$ proof) |
| `Papers.arxiv_1101_2913.CorrelatedGaussianCLT` | $2d$-dimensional correlated Rademacher CLT via Lévy's continuity theorem |
| `Papers.arxiv_1101_2913.GaussianReverseHypercontractivity` | Theorem 10 (Borell reverse hypercontractivity, disproof of $\rho^{-4}$ + sharp proof) and Theorem 11 (Sherman Gaussian isoperimetry) |
| `Papers.arxiv_1101_2913.ShermanBigCore` | §4.3 SDP $\ell_2^2$-embeddings, $(\sigma, \delta, \ell)$-cores, non-vacuity witness, refutation of Theorem 12, and Theorem 11 step bound |
| `Papers.arxiv_1101_2913.DictatorshipTest` | Lemma 14 (modified hypercontractivity) and Theorem 13 (O'Donnell–Wu 3-query dictatorship test with perfect completeness) |
| `Papers.arxiv_1101_2913.UniqueGamesGap` | §5.2 Khot–Vishnoi Unique Label Cover SDP soundness analysis |

## Source Correspondence

| Source result (`main.tex`, `arXiv:1101.2913v1`) | Lean declaration(s) | Module | Status |
| :--- | :--- | :--- | :--- |
| Lemma 1 (`lem:noise-deriv`, L82–85) | `hasDerivAt_bgKernel_mul`, `hasDerivAt_bgKernel` | `CubeFoundations` | Faithful |
| §2.1 Poincaré inequality & $\alpha \le \lambda / 2$ (L108–134) | `cube_poincare_inequality`, `cube_poincare_const_le`, `logSobolev_implies_poincare` | `GrossHypercontractivity` | Faithful |
| Theorem 2 (`thm:gross`, L145–147) | `gross_hypercontractivity_of_logSobolev`, `gross_hypercontractivity_iff` | `GrossHypercontractivity` | Faithful |
| Lemma 3 (`lem:noise-energy`, L178–181) | `cubeInner_deriv_noiseOp` | `CubeFoundations` | Faithful |
| Lemma 4 (`lem:dirichlet-convexity`, L193–196) | `rpow_sub_mul_sub_ge`, `cubeDirichlet_rpow_ge` | `CubeFoundations` | Faithful |
| §2.3 Two-point log-Sobolev inequality (L205–220) | `twoPoint_logSobolev_two_false`, `twoPoint_logSobolev` | `CubeFoundations` | Repaired ($\alpha = 1$; $\alpha = 2$ disproved) |
| Theorem 5 (`thm:tensoring`, L225–230) | `cubeEnt_sumElim_le_dirichlet`, `cube_logSobolev_inequality`, `cubeLogSobolevConst_eq`, `cubeLogSobolevConst_double` | `GrossHypercontractivity` | Faithful |
| Theorem 6 (KKL / Talagrand, L310–325) | `talagrand_influence_inequality`, `talagrand_influence_inequality_unconditional`, `kkl_max_influence` | `BooleanFunctions` | Faithful (reuses `CslibFrontier`) |
| Theorem 7 (`thm:schreier`, O'Donnell–Wimmer, L395–404) | `schreier_kkl_avg_unconditional`, `schreier_kkl_sum`, `schreier_kkl_max_influence`, `schreier_kkl_nonvacuous_s3` | `SchreierKKL` | Faithful |
| Theorem 8 (Friedgut junta, L421–425) | `friedgut_junta_div_n_false`, `friedgut_junta_repaired` | `BooleanFunctions` | Repaired ($1/n$ disproved; reuses `CslibFrontier`) |
| Theorem 9 (Gross Gaussian LSI, L434–449) | `gaussian_logSobolev_alpha_one_false`, `gaussian_logSobolev_compactSupport`, `gaussian_logSobolev_repaired`, `gaussian_logSobolev_dirichlet` | `GaussianLogSobolev` | Repaired ($\alpha = 1$ disproved; sharp $\alpha = 1/4$) |
| Theorem 10 (Borell reverse hypercontractivity, L485–488) | `borell_reverse_hypercontractivity_literal_false`, `borell_reverse_hypercontractivity_repaired` | `GaussianReverseHypercontractivity` | Repaired ($\rho^{-4}$ disproved; sharp $\rho^2 \le \frac{1-p}{1-q}$) |
| Theorem 11 (Sherman Gaussian isoperimetry, L498–504) | `gaussianNoiseOp_indicator_eq_measureReal`, `sherman_gaussian_isoperimetry_mul`, `sherman_gaussian_isoperimetry` | `GaussianReverseHypercontractivity` | Faithful |
| Theorem 12 (Constructive big core, L584–589) | `isMatchingCore_nonvacuous`, `coreChain_dist_le_sqrt_mul`, `constructive_big_core_literal_false`, `constructive_big_core_expected_count_zero`, `sherman_active_direction_step_bound` | `ShermanBigCore` | Refuted (0 downstream dependents) |
| Theorem 13 (`thm:perfcomp`, O'Donnell–Wu, L619–623) | `owTestAccept_dictator`, `owTestAccept_quasirandom_le`, `odonnell_wu_dictatorship_test` | `DictatorshipTest` | Faithful |
| Lemma 14 (Modified hypercontractivity, L626–629) | `modified_hypercontractivity` | `DictatorshipTest` | Faithful |
| §5.2 Khot–Vishnoi Unique Label Cover soundness (L785–819) | `isKVEquivariant_kvInducedLabeling`, `khot_vishnoi_soundness`, `khot_vishnoi_soundness_quotient` | `UniqueGamesGap` | Faithful (reuses `CslibFrontier`) |

## Formalization Notes

Every statement discrepancy below targets the source preprint `main.tex` (`arXiv:1101.2913v1`)
and is accompanied by a compiling public disproof theorem under standard Lean axioms in
`namespace Papers.arxiv_1101_2913`.

1. **§2.3 Two-point log-Sobolev constant (`main.tex:207–220`, `arXiv:1101.2913v1`)**:
   The prose at line 208 states that the uniform two-point space $\{-1, 1\}$ satisfies
   $\mathbb{D}(f, f) \ge \alpha\,\mathrm{Ent}(f^2)$ with $\alpha = 2$, whereas the displayed
   derivative calculation at lines 215–219 evaluates $\phi(s) = \mathbb{D}(f, f) - \mathrm{Ent}(f^2)$
   with $\alpha = 1$ (which also matches $\alpha = 1/n$ at $n = 1$ in lines 122 and 229).
   Indeed, $\alpha = 2$ fails on $f(x) = 1 + x$ ($\mathbb{D}(f, f) = 2$ while
   $2\,\mathrm{Ent}(f^2) = 4 \log 2 > 2$).
   We disprove $\alpha = 2$ in `Papers.arxiv_1101_2913.twoPoint_logSobolev_two_false` and prove
   the sharp $\alpha = 1$ inequality in `Papers.arxiv_1101_2913.twoPoint_logSobolev` (which
   tensors in Theorem 5 to `cubeLogSobolevConst_eq`, giving $\alpha = 1/n$ for every $n \ge 1$).

2. **Theorem 8 — Friedgut's junta theorem (`main.tex:421–425`, `arXiv:1101.2913v1`)**:
   The exponent in line 423 reads $\exp\bigl(\frac{2 + o(1)}{\epsilon n}\,\mathrm{Inf}(f)\bigr)$
   with an extra factor of $1/n$ in the denominator (whereas Friedgut's theorem bounds the junta
   size independently of $n$ as $\exp(O(\mathrm{Inf}(f)/\epsilon))$). For any fixed $C > 0$,
   taking the $2$-variable parity $f(x) = x_0 x_1$ on $\{-1, 1\}^n$ with $\epsilon = 1/2$ and
   $n > 4C / \log 2$ gives $\mathrm{Inf}(f) = 2$ and $\exp(C\,\mathrm{Inf}(f) / (\epsilon n)) < 2$,
   yet every $1$-junta has $\mathbb{E}|f - g| \ge 1 > 1/2$.
   We disprove the literal $1/n$ exponent for all $C > 0$ in
   `Papers.arxiv_1101_2913.friedgut_junta_div_n_false` and prove the repaired junta theorem
   without $1/n$ in `Papers.arxiv_1101_2913.friedgut_junta_repaired` (via
   `CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta`).

3. **Theorem 9 — Gross's Gaussian log-Sobolev inequality (`main.tex:434–449`, `arXiv:1101.2913v1`)**:
   With the paper's normalization $\mathbb{D}(F, G) = \frac{1}{2}\langle F', G'\rangle$ (line 447),
   the stated inequality $\mathbb{D}(F, F) \ge \alpha\,\mathrm{Ent}(F^2)$ is asserted with
   $\alpha = 1$ (line 445). Under the standard Gaussian measure $\gamma = \mathcal{N}(0, 1)$,
   the sharp Gross Gaussian log-Sobolev inequality is
   $\mathrm{Ent}_\gamma(f^2) \le 2 \int (f')^2\,d\gamma = 4\,\mathbb{D}(f, f)$, i.e.
   $\alpha = 1/4$: in the CLT proof at lines 452–468, the cube log-Sobolev constant on
   $\{-1, 1\}^k$ is $1/k$, whereas line 453 omits the $1/k$ factor and line 467 omits the $2/k$
   prefactor of $\mathbb{D}_k$ (line 106), shifting the constant by a factor of $4$.
   We disprove every $\alpha > 1/4$ (in particular $\alpha = 1$) in
   `Papers.arxiv_1101_2913.gaussian_logSobolev_alpha_one_false` (via
   `TauCeti.Probability.not_logSobolevInequality_gaussianReal`), carry out the paper's CLT proof
   for compactly supported smooth functions in
   `Papers.arxiv_1101_2913.gaussian_logSobolev_compactSupport`, and establish the full sharp
   inequality in `Papers.arxiv_1101_2913.gaussian_logSobolev_repaired` and
   `Papers.arxiv_1101_2913.gaussian_logSobolev_dirichlet`.

4. **Theorem 10 — Borell's reverse hypercontractivity (`main.tex:485–488`, `arXiv:1101.2913v1`)**:
   Line 486 states the parameter condition as $\rho^{-4} \ge (p - 1)/(q - 1)$ for
   $q < p \le 1$ and $\rho \ge 0$. Because $q - 1 < p - 1 \le 0$, we have
   $(p - 1)/(q - 1) = (1 - p)/(1 - q) \in [0, 1)$, so $\rho = 1$ satisfies
   $\rho^{-4} = 1 \ge (p - 1)/(q - 1)$ for every $q < p < 1$, whereas $S_1 f = f$ fails
   $\|f\|_q \ge \|f\|_p$ whenever $f$ is non-constant (for instance, $d = 1$, $p = 1/2$,
   $q = -1$, $f(x) = e^{x_0}$ gives $\|S_1 f\|_{-1} = e^{-1/2} < e^{1/4} = \|f\|_{1/2}$).
   The sharp Borell condition is $\rho^2 \le (1 - p)/(1 - q)$ (equivalently
   $\rho^{-2} \ge (q - 1)/(p - 1)$ for $\rho > 0$; note also the companion forward-hypercontractivity
   remark at `main.tex:480` where $(p - 1)/(q - 1)$ is written inverted relative to
   $(q - 1)/(p - 1)$).
   We disprove the literal $\rho^{-4}$ condition in
   `Papers.arxiv_1101_2913.borell_reverse_hypercontractivity_literal_false` and prove the sharp
   Gaussian reverse hypercontractivity inequality for bounded positive `AEStronglyMeasurable`
   functions ($0 < c \le f \le C$ a.e.) under $\rho^2 \le (1 - p)/(1 - q)$ in
   `Papers.arxiv_1101_2913.borell_reverse_hypercontractivity_repaired` (lifting discrete reverse
   hypercontractivity via the $2d$-dimensional correlated Rademacher CLT in
   `CorrelatedGaussianCLT.lean`), which then directly implies Theorem 11
   (`sherman_gaussian_isoperimetry`).

5. **Theorem 12 — Constructive big core (`main.tex:584–589`, `arXiv:1101.2913v1`)**:
   As recorded under *Refuted Key Results* above, the literal statement in `main.tex:587–588` asks
   for chains of $\le P$ edges in a $(\sigma, \delta, \ell)$-core whose endpoints are at Euclidean
   distance $\ge P\ell$ apart with expected count $\ge \exp(-O(P^2)n)$. Under the ARV SDP
   $\ell_2^2$-metric constraint (`main.tex:544`), every $k$-edge chain satisfies
   $\|x(v_k) - x(v_0)\|^2 \le k\ell^2$, hence $\|x(v_k) - x(v_0)\| \le \sqrt{P}\,\ell < P\ell$ for
   every $P \ge 2$ (`coreChain_dist_le_sqrt_mul`, `constructive_big_core_literal_false`,
   `constructive_big_core_expected_count_zero`). In Sherman's constructive big core theorem, the
   linear-in-$P$ lower bound applies to the directional projection $|\langle x(v_k) - x(v_0), u\rangle|$
   rather than Euclidean distance, consistent with Biswal's own discussion at `main.tex:564–566`.
   Because `isMatchingCore_nonvacuous` exhibits intended-domain unit $\ell_2^2$-metric embeddings
   carrying $(\sigma, \delta, \ell)$-cores for every $m \ge 1$, $0 < \ell \le \sqrt{2}$, and
   $\sigma > 0$, this is a genuine statement discrepancy under all standing assumptions. We also
   formalize the positive Theorem 11 active-direction step bound (`sherman_active_direction_step_bound`)
   supporting the proof sketch at `main.tex:591–598`.

6. **Minor notational alignments**:
   - In Section 5.2 (`main.tex:815–818`), the per-label hypercontractive bound
     $\Pr[\tilde{R}(h) = \tilde{R}(h') = \chi_S] \le 2^{-2k/(1+\rho)} = 2^{-k/(1-\eta)}$ is summed
     over all $2^k$ labels $\chi_S$ in `khot_vishnoi_soundness` to obtain the stated total fraction
     $\le 2^k \cdot 2^{-k/(1-\eta)} = 2^{-\frac{\eta}{1-\eta} k} \le 2^{-\eta k}$.
   - In Theorem 6 (`main.tex:313`), the raw $1/\log(1/\mathrm{Inf}_i(f))$ expression is guarded
     by $\mathrm{Inf}_i(f) < 1$ in `talagrand_influence_inequality`, and we also provide the
     unconditional $1 / (1 + \log(1/\mathrm{Inf}_i(f)))$ version
     (`talagrand_influence_inequality_unconditional`) and the KKL maximum-influence corollary
     (`kkl_max_influence`).

## Upstream Library Dependencies

This formalization builds directly on `Mathlib`, `TauCeti`, and `CslibFrontier` (reusing their
canonical carriers rather than duplicating them):

- **Boolean analysis (`CslibFrontier` / `Cslib.BitString`)**: `signVal`, `parity`, `fourierCoeff`,
  `convolution`, `noiseOp`, `noiseStability`, `influence`, `totalInfluence`, `lpNorm`,
  `expect_sub_expect_sq_le_six_mul_sum_influence_div_log` (Talagrand),
  `exists_expect_sub_expect_sq_mul_log_card_div_le_influence` (KKL),
  `CslibFrontier.Foundations.BooleanAnalysis.FriedgutJunta`,
  `CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity`,
  `CslibFrontier.Foundations.BooleanAnalysis.ReverseHypercontractivity`, and
  `CslibFrontier.Foundations.BooleanAnalysis.SmallSetExpansion`.
- **Gaussian analysis & concentration (`CslibFrontier`, `TauCeti`, `Mathlib`)**:
  `gaussianReal`, `CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator`,
  `CslibFrontier.Foundations.Probability.Gaussian.Correlated`,
  `CslibFrontier.Foundations.Probability.Gaussian.CDF`,
  `TauCeti.Probability.Concentration.Poincare.LogSobolev`,
  `TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolevSharpness`,
  `TauCeti.Probability.Distributions.Gaussian.Cdf`, and
  `TauCeti.Analysis.Sobolev.SmoothCutoff`.
