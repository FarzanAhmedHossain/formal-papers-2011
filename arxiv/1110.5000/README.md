# On Noisy Network Coding for a Gaussian Relay Chain Network with Correlated Noises

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lei Zhou and Wei Yu**, *"On Noisy Network Coding for a Gaussian Relay Chain Network with Correlated Noises"*, `arXiv:1110.5000v2` (2011).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing **Lei Zhou and Wei Yu**, *"On Noisy Network Coding for a Gaussian Relay Chain Network with Correlated Noises"* (`arXiv:1110.5000v2`, `cwit2011.tex`), together with their compiling Lean 4 counterexamples and amended statements.

---

### 1. Omitted Conditioning on $\hat{Y}_2$ in the Cut-Set $\mathcal{S}_2$ Rate $R(\mathcal{S}_2)$ (Section III, Equation (10), lines 309–315; lines 380–382; Equation (17), lines 399–404; lines 436–440)

#### Source Statement (`arXiv:1110.5000v2`)

In Section III (`cwit2011.tex`, lines 309–315), applying Theorem 1 to the second cut-set $\mathcal{S}_2 = \{X, X_1\}$ with independent unit-variance Gaussian inputs $X, X_1, X_2 \sim \mathcal{N}(0, 1)$ and independent Gaussian quantization noises $\hat{Y}_i = Y_i + \hat{Z}_i$ ($\hat{Z}_i \sim \mathcal{N}(0, \mathsf{q}_i)$), Equation (10) states:
$$R(\mathcal{S}_2) = I(X X_1; \hat{Y}_2 Y_3 \mid X_2) - I(Y_1; \hat{Y}_1 \mid X X_1 X_2 \hat{Y}_2 Y_3) = \frac{1}{2}\log\left(1 + \frac{h_2^2}{1 + \mathsf{q}_2 - \rho_{23}^2}\right) - \frac{1}{2}\log\left(1 + \frac{1 - \rho_{13}^2}{\mathsf{q}_1}\right).$$
Specializing to the scenario $\rho_{13} = \rho_{23} = 0$ and $h_2^2 = h_3^2 = \frac{h_1^2}{1 - \rho_{12}^2}$ (`cwit2011.tex`, lines 380–382 and Equation (17), lines 399–404), the paper writes:
$$\Delta(\mathcal{S}_2) = \overline{C}(\mathcal{S}_2) - R(\mathcal{S}_2) = \frac{1}{2}\log\left(1 + \frac{h_1^2}{1 - \rho_{12}^2}\right) + \frac{1}{2}\log\left(1 + \frac{1}{\mathsf{q}_1}\right) - \frac{1}{2}\log\left(1 + \frac{h_1^2}{(1 - \rho_{12}^2)(1 + \mathsf{q}_2)}\right) \ge \frac{1}{2}\log\left(1 + \frac{1}{\mathsf{q}_1}\right),$$
and remarks on lines 436–438 that when $\mathsf{q}_1 \to 0$ and $\mathsf{q}_2 \to 0$ as $\rho_{12}^2 \to 1$, both $\Delta(\mathcal{S}_2)$ and $\Delta(\mathcal{S}_3)$ are unbounded.

#### Discrepancy Explanation

Under the paper's Gaussian relay chain model, the expression $\frac{1}{2}\log\left(1 + \frac{1 - \rho_{13}^2}{\mathsf{q}_1}\right)$ is the conditional mutual information $I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, Y_3)$ conditioned on $(X, X_1, X_2, Y_3)$ alone (omitting $\hat{Y}_2$). When conditioning on the full set $(X, X_1, X_2, \hat{Y}_2, Y_3)$ prescribed by Theorem 1, observing $\hat{Y}_2 = h_2 X_1 + Z_2 + \hat{Z}_2$ and $Y_3 = h_3 X_2 + Z_3$ determines $(Z_2 + \hat{Z}_2, Z_3)$, so the conditional variance of $Z_1$ given $(Z_2 + \hat{Z}_2, Z_3)$ is the Schur complement
$$\mathrm{Var}(Z_1 \mid Z_2 + \hat{Z}_2, Z_3) = \frac{|K_Z| + \mathsf{q}_2(1 - \rho_{13}^2)}{1 + \mathsf{q}_2 - \rho_{23}^2} = 1 - \rho_{13}^2 - \frac{(\rho_{12} - \rho_{13}\rho_{23})^2}{1 + \mathsf{q}_2 - \rho_{23}^2}.$$
Consequently, the exact conditional mutual information in Equation (10) is
$$I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3) = \frac{1}{2}\log\left(\frac{|K_\beta|}{(1 + \mathsf{q}_2 - \rho_{23}^2)\mathsf{q}_1}\right) = \frac{1}{2}\log\left(1 + \frac{|K_Z| + \mathsf{q}_2(1 - \rho_{13}^2)}{(1 + \mathsf{q}_2 - \rho_{23}^2)\mathsf{q}_1}\right).$$
This coincides with $\frac{1}{2}\log\left(1 + \frac{1 - \rho_{13}^2}{\mathsf{q}_1}\right)$ if and only if $\rho_{12} = \rho_{13}\rho_{23}$ (`FourNodeRelayChain.nncRateS2True_eq_nncRateS2Lit_iff`). Whenever $\rho_{12} \neq \rho_{13}\rho_{23}$, the true Theorem 1 rate $R_{\mathrm{true}}(\mathcal{S}_2)$ is strictly larger than the literal formula $R_{\mathrm{lit}}(\mathcal{S}_2)$ (`FourNodeRelayChain.nncRateS2Lit_lt_nncRateS2True_of_ne`).

In particular, in the special scenario $\rho_{13} = \rho_{23} = 0$ and $h_2^2 = h_3^2 = \frac{h_1^2}{1 - \rho_{12}^2}$, if one chooses $\mathsf{q}_1 = \mathsf{q}_2 = 1 - \rho_{12}^2 > 0$, the true cut-$\mathcal{S}_2$ gap $\Delta_{\mathrm{true}}(\mathcal{S}_2) = \overline{C}(\mathcal{S}_2) - R_{\mathrm{true}}(\mathcal{S}_2)$ is uniformly bounded above by $\frac{1}{2}\log_2 6$ for all $\rho_{12} \in (-1, 1)$ (while $\Delta(\mathcal{S}_1) \le \frac{1}{2}\log_2 3$) and violates Equation (17)'s lower bound $\frac{1}{2}\log_2(1 + 1/\mathsf{q}_1)$ for $\rho_{12}^2 > 4/5$ (e.g., at $h_1 = 1$, $\rho_{12} = 9/10$, $\mathsf{q}_1 = \mathsf{q}_2 = 19/100$).

However, because Equation (11) for $R(\mathcal{S}_3)$ and Equation (18) for $\Delta(\mathcal{S}_3) \ge \frac{1}{2}\log_2(1 + 1/\mathsf{q}_1)$ are exact, keeping $\Delta(\mathcal{S}_1)$ bounded as $\rho_{12}^2 \to 1$ still forces $\mathsf{q}_1 \to 0$ and hence $\Delta(\mathcal{S}_3) \to +\infty$, so the main unbounded-gap theorem of Section III holds unconditionally for both the literal formula and the exact Theorem 1 formula.

#### Lean 4 Counterexamples and Repaired Declarations (`Papers.arxiv_1110_5000.Suboptimality`)

- **Measure-theoretic derivations of both formulas**:
  - `FourNodeRelayChain.mutualInfoBits_nncS2_true_eq`: proves that $I(X, X_1; \hat{Y}_2, Y_3 \mid X_2) - I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, \hat{Y}_2, Y_3) = \mathtt{net.nncRateS2True}\ q_1\ q_2$.
  - `FourNodeRelayChain.mutualInfoBits_nncS2_lit_eq`: proves that $I(X, X_1; \hat{Y}_2, Y_3 \mid X_2) - I(Y_1; \hat{Y}_1 \mid X, X_1, X_2, Y_3) = \mathtt{net.nncRateS2Lit}\ q_1\ q_2$.
- **Exact equality characterization and strict inequality**:
  - `FourNodeRelayChain.nncRateS2True_eq_nncRateS2Lit_iff`: proves under $K_Z \succ 0$ and $q_1, q_2 > 0$ that $\mathtt{net.nncRateS2True}\ q_1\ q_2 = \mathtt{net.nncRateS2Lit}\ q_1\ q_2 \iff \rho_{12} = \rho_{13}\rho_{23}$.
  - `FourNodeRelayChain.nncRateS2Lit_lt_nncRateS2True_of_ne`: proves $\mathtt{net.nncRateS2Lit}\ q_1\ q_2 < \mathtt{net.nncRateS2True}\ q_1\ q_2$ whenever $\rho_{12} \neq \rho_{13}\rho_{23}$.
- **Counterexamples to Equation (17) on the true Theorem 1 gap $\Delta_{\mathrm{true}}(\mathcal{S}_2)$**:
  - `FourNodeRelayChain.gapS2True_le_half_logb_six_of_isSpecialScenario`: proves that along $q_1 = q_2 = 1 - \rho_{12}^2$, $\Delta_{\mathrm{true}}(\mathcal{S}_2) \le \frac{1}{2}\log_2 6$ remains uniformly bounded for all $\rho_{12} \in (-1, 1)$.
  - `FourNodeRelayChain.gapS2True_lt_half_logb_one_add_inv_of_isSpecialScenario` and `gapS2True_lt_half_logb_one_add_inv_example`: proves on `specialScenarioChain 1 (9 / 10)` (with $K_Z \succ 0$, $\rho_{13} = \rho_{23} = 0$, $h_1 = 1$, $\rho_{12} = 9/10$, $q_1 = q_2 = 19/100 > 0$) that $\Delta_{\mathrm{true}}(\mathcal{S}_2) < \frac{1}{2}\log_2(1 + 1/q_1)$.
- **Amended unbounded-gap theorems**:
  - `FourNodeRelayChain.le_gapS1_add_gapS3_of_isSpecialScenario` and `exists_delta_cutSetBound_sub_nncRate_gt`: proves that $\overline{C} - R \ge \max\{\Delta(\mathcal{S}_1), \Delta(\mathcal{S}_3)\} \to +\infty$ as $\rho_{12}^2 \to 1$ uniformly over all $q_1, q_2 > 0$ for both `nncRateTrue` and `nncRateLit`.

---

### 2. Non-Strict vs. Strict Half-Bit Inequality at $\mathsf{q}_1^* = 1 - \rho_{12}^2$ (Section IV, line 529)

#### Source Statement (`arXiv:1110.5000v2`)

In Section IV (`cwit2011.tex`, lines 520–530), after deriving the gap upper bound (Equation (25))
$$\overline{C} - R \le \max \left\{ \frac{1}{2}\log\left(1 + \frac{\mathsf{q}_1}{1 - \rho_{12}^2}\right), \; \frac{1}{2}\log\left(1 + \frac{1 - \rho_{12}^2}{\mathsf{q}_1}\right) \right\}$$
and the optimal correlation-aware quantization level $\mathsf{q}_1^* = 1 - \rho_{12}^2$ from Equation (26), line 529 writes:
> *"Substituting $\mathsf{q}_1^*$ into (25) gives us $\overline{C} - R < \frac{1}{2}$."*

Meanwhile, the Abstract (line 44), Section I (line 99), Section IV (line 454), Figure 2 (y-axis in bits), and Section V (line 556) describe this bound as achieving the cut-set bound *"to within half a bit"*.

#### Discrepancy Explanation

When rates are measured in bits ($\log = \log_2$), substituting $\mathsf{q}_1^* = 1 - \rho_{12}^2$ into the right-hand side of Equation (25) gives
$$\max \left\{ \frac{1}{2}\log_2\left(1 + \frac{\mathsf{q}_1^*}{1 - \rho_{12}^2}\right), \; \frac{1}{2}\log_2\left(1 + \frac{1 - \rho_{12}^2}{\mathsf{q}_1^*}\right) \right\} = \frac{1}{2}\log_2(1 + 1) = \frac{1}{2},$$
which yields the non-strict inequality $\overline{C} - R \le \frac{1}{2}$ bit. Moreover, in the paper's balanced scenario $\rho_{13} = \rho_{23} = 0$ and $h_2^2 = h_3^2 = \frac{h_1^2}{1 - \rho_{12}^2}$ (plotted in Figure 2), the maximum rate $R$ satisfying the concatenated scheme rate bound (Equation (23)) — as well as the unrelaxed first-stage rate bound from Equations (20) and (22) — satisfies $\overline{C} - R = \frac{1}{2}$ bit with exact equality, so $\overline{C} - R \ge \frac{1}{2}$ for every rate $R$ satisfying Equation (23). (If natural logarithms are used instead of base-$2$ logarithms, the right-hand side of Equation (25) at $\mathsf{q}_1^*$ is $\frac{1}{2}\ln 2 \approx 0.3466 < \frac{1}{2}$ nats.)

#### Lean 4 Counterexample and Repaired Declarations (`Papers.arxiv_1110_5000.ConcatenatedScheme`)

- **Amended half-bit upper bounds**:
  - `FourNodeRelayChain.concatGapBound_optimalQuantLevel`: proves that at $\mathsf{q}_1^* = 1 - \rho_{12}^2$, the right-hand side of Equation (25) in base-$2$ bits equals $2^{-1} = \frac{1}{2}$.
  - `FourNodeRelayChain.cutSetBound_sub_concatRate_optimalQuantLevel_le_half` and `cutSetBound_sub_concatExactRate_optimalQuantLevel_le_half`: proves $\overline{C} - R \le \frac{1}{2}$ at $\mathsf{q}_1^* = 1 - \rho_{12}^2$ whenever $\rho_{13} = \rho_{23} = 0$ and $\rho_{12}^2 < 1$.
  - `FourNodeRelayChain.log_two_mul_concatGapBound_optimalQuantLevel` and `half_mul_log_two_lt_half`: proves that in natural-logarithm units (nats), the gap bound at $\mathsf{q}_1^*$ equals $\frac{1}{2}\ln 2 < \frac{1}{2}$.
- **Balanced-regime equality and counterexample to strict `< 1/2` in bits**:
  - `FourNodeRelayChain.cutSetBound_sub_concatRate_optimalQuantLevel_eq_half`, `cutSetBound_sub_concatExactRate_optimalQuantLevel_eq_half`, and `not_cutSetBound_sub_lt_half_of_le_concatExactRate`: proves that in the balanced regime $\rho_{13} = \rho_{23} = 0$, $\rho_{12}^2 < 1$, and $h_2^2 = h_3^2 = \frac{h_1^2}{1 - \rho_{12}^2}$, $\overline{C} - R = \frac{1}{2}$ at the maximum concatenated rate and $\neg(\overline{C} - R < \frac{1}{2})$ for every rate $R \le \mathtt{net.concatExactRate}\ \mathtt{net.optimalQuantLevel}$.

## Source & Attribution

- **Title**: *On Noisy Network Coding for a Gaussian Relay Chain Network with Correlated Noises*
- **Author(s)**: Lei Zhou, Wei Yu
- **Copyright**: Copyright © 2011 Lei Zhou, Wei Yu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1110.5000 (`arXiv:1110.5000v2`); arXiv cs.IT (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, and theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

- **Measure-theoretic multivariate Gaussian and discrete memoryless carriers**: The four-node Gaussian relay chain network is modeled using genuine multivariate Gaussian measures (`ProbabilityTheory.multivariateGaussian`), regular conditional Gaussian kernels (`EuclideanSpace.gaussianCondKernel`), Schur complement conditional covariances (`Matrix.gaussianCondCov`), and measure-theoretic mutual information (`InformationTheory.mutualInfo` and its base-$2$ bit conversion `mutualInfoBits`). The discrete memoryless network (DMN) formulation of Theorem 1 is modeled on finite discrete alphabets (`Fintype` equipped with the canonical discrete $\sigma$-algebra `⊤`), probability mass functions (`PMF`), and discrete conditional mutual information (`InformationTheory.condMutualInfoRVReal`), quantifying over nonempty cuts `S.Nonempty` with `d ∈ Sᶜ ∩ dmn.dest`. An operational block-code achievability bridge (`isAchievableMaxRate_of_pointToPoint_nnc`) connects `IsNNCAchievableRate` to `InformationTheory.IsAchievableMaxRate` on the two-node point-to-point specialization (`pointToPointDMN W` with `Q = Unit`, `YHat = fun _ ↦ Unit`) via Shannon's channel coding theorem (`InformationTheory.isAchievableMaxRate_of_lt_infoCapacity`), with sufficiency and non-vacuity proved by `isNNCAchievableRate_pointToPointDMN_of_lt_channelMutualInfo` and `exists_pointToPoint_nnc_witness` (covering the two-node point-to-point specialization of the cited Lim–Kim–El Gamal–Chung Theorem 1).
- **Single-letter rate analysis**: Following the paper, the four-node and three-node Gaussian noisy network coding and decode-and-forward rate comparisons are conducted at the level of single-letter mutual information and cut-set capacity functionals evaluated on multivariate Gaussian distributions.
- **Statement discrepancies**: Two statement discrepancies in `arXiv:1110.5000v2` (an omitted conditioning variable $\hat{Y}_2$ in the second term of $R(\mathcal{S}_2)$ in Equation (10) / Equation (17), and a strict `< 1/2` vs. non-strict `≤ 1/2` half-bit inequality in base-$2$ bits at the optimal quantization variance $\mathsf{q}_1^* = 1 - \rho_{12}^2$ on line 529) are documented in `## Formalization Notes` with counterexamples and amended statements.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_1110_5000` and are re-exported by [`Papers/arxiv_1110_5000.lean`](Papers/arxiv_1110_5000/):

| Module | Paper Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_1110_5000/ChannelModel.lean`](Papers/arxiv_1110_5000/ChannelModel.lean) | Section II & Section III (Equations (1)–(12), Theorem 1) | Closed-form Gaussian block mutual information on `multivariateGaussian` and `gaussianCondKernel`; four-node Gaussian relay chain model (`FourNodeRelayChain`, `noiseCorrMatrix`, `noiseLaw`, `channelOutput`, `channelKernel`); four source-destination cuts $\mathcal{S}_1, \mathcal{S}_2, \mathcal{S}_3, \mathcal{S}_4$ and cut-set capacity upper bounds $\overline{C}(\mathcal{S}_1), \overline{C}(\mathcal{S}_2), \overline{C}(\mathcal{S}_3), \overline{C}(\mathcal{S}_4)$ with redundancy $\overline{C}(\mathcal{S}_4) \ge \overline{C}(\mathcal{S}_3)$; $N$-node DMN Noisy Network Coding model (`DiscreteMemorylessNetwork`, `nncJointPMF`, `nncCutDestRate`, `IsNNCAchievableRate`, `isAchievableMaxRate_of_pointToPoint_nnc`); matrix $K_\beta$ and 4-node NNC rate definitions. |
| [`Papers/arxiv_1110_5000/Suboptimality.lean`](Papers/arxiv_1110_5000/Suboptimality.lean) | Section III (Equations (7)–(19)) | Measure-theoretic Gaussian mutual information derivations of $R(\mathcal{S}_1)$, $R(\mathcal{S}_2)$ (both exact Theorem 1 `nncRateS2True` and literal Equation (10) `nncRateS2Lit`), and $R(\mathcal{S}_3)$; characterization of the Equation (10) discrepancy (`nncRateS2True_eq_nncRateS2Lit_iff`); special correlated-noise scenario (`IsSpecialScenario`, `specialScenarioChain`); cut-set gaps $\Delta(\mathcal{S}_1), \Delta(\mathcal{S}_2), \Delta(\mathcal{S}_3)$; universal lower bound on $\Delta(\mathcal{S}_1) + \Delta(\mathcal{S}_3)$ and unbounded gap theorem $\overline{C} - R \to +\infty$ as $\rho_{12}^2 \to 1$ (`exists_delta_cutSetBound_sub_nncRate_gt`). |
| [`Papers/arxiv_1110_5000/ConcatenatedScheme.lean`](Papers/arxiv_1110_5000/ConcatenatedScheme.lean) | Section IV & Section V (Equations (20)–(26), Figure 2 `\label{Fig_NNC}`) | Measure-theoretic Gaussian mutual information derivations of the first-stage 3-node NNC rate and second-stage decode-and-forward rate; concatenated achievable rate `concatRate` and `concatExactRate`; gap upper bound `concatGapBound`; strict monotonicity of penalty terms and unique optimality of $\mathsf{q}_1^* = 1 - \rho_{12}^2$ (`optimalQuantLevel`); half-bit gap bound $\overline{C} - R \le 1/2$ (`cutSetBound_sub_concatRate_optimalQuantLevel_le_half`) and balanced-regime exact half-bit identity (`cutSetBound_sub_concatRate_optimalQuantLevel_eq_half`); Figure 2 asymptotic separation theorem (`fig2_asymptotic_separation`). |
