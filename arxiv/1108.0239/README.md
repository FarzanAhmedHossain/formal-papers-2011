# Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Xiongping Dai, Yu Huang, and Mingqing Xiao, *"Stability
Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched Systems"*
(`arXiv:1108.0239v1`, `main.tex`).

## Scope & Summary

This formalization establishes every definition, lemma, proposition, theorem, corollary, remark,
and illustrative example in `arXiv:1108.0239v1` under standard Lean axioms:

- **Nonchaotic switching stability (Sections 1.2 & 2)**: combinatorial structure of nonchaotic and
  generic switching signals (`IsNonchaoticSignal`, `IsGenericSignal`), existence of arbitrarily
  long constant blocks (Lemma 2.1), power contraction below unit spectral radius (Lemma 2.2), and
  asymptotic stability of product-bounded and weak-Lyapunov systems under nonchaotic switching
  (Theorem 2.3, Theorem A).
- **Trajectory and matrix $\omega$-limit sets & splittings (Sections 1.3 & 3)**: compact sphere
  containment for trajectory $\omega$-limit sets (Definition 3.1, Lemma 3.2), continuous cocycle
  splittings and weak Birkhoff recurrence dichotomies on separable metrizable spaces (Theorems
  3.3–3.4), matrix $\omega$-limit sets and quadratic limit roots $Q_\sigma = (M^{\mathsf{T}} P
  M)^{1/2}$ (Definition 3.5, Lemma 3.6, Proposition 3.7), direct-sum state-space splitting
  $\mathbb{R}^d = E^s(\sigma) \oplus E^c(\sigma)$ along recurrent signals (Section 1.3 Splitting
  Theorem), and planar ($d = 2$) exterior/interior $\omega$-limit splittings (Definition 3.8,
  Lemma 3.9, Theorem 3.10).
- **Generic recurrent and almost sure stability (Sections 1.4 & 4)**: recurrent realization of
  absolute stability (Lemma 4.1), spectral attainment under invariance (Lemma 4.2), generic
  switching stability (Lemma 4.3), classification of exceptional periodic shift orbits in
  $d = 2, 3$ (Theorem 4.4), higher-dimensional rank-$1$ extensions and finite periodic stability
  tests (Section 4.1, Remarks 1–3), and almost sure stability under atomless ergodic shift
  probability measures (Theorem B).
- **Absolute stability and spectral finiteness for matrix pairs (Sections 1.5, 5 & 7)**: Vaidyanathan–Liu
  power strictification (Lemma 5.2), decidable word-length criteria for absolute stability of
  weak-Lyapunov matrix pairs in $d = 2$ ($\ell \in \{1, 2\}$, Theorem C / Theorem 5.1) and $d = 3$
  ($\ell \in \{1, 2, 3, 4, 5, 6, 8\}$, Theorem D / Theorem 5.4), ergodic stability in $d = 2$ away
  from the period-$2$ alternating orbit (Corollary 5.3), spectral finiteness corollaries in
  $d = 2, 3$ (Section 1.5 Corollary), and the Section 7 higher-dimensional conjecture ($d \ge 4$)
  formulated as a canonical `Prop` predicate (`Matrix.DaiHuangXiaoWeakLyapunovConjectureAt`,
  `Matrix.DaiHuangXiaoWeakLyapunovConjecture`) with unconditional proofs for $d \le 3$.
- **Illustrative examples & formalization notes (Section 6)**: complete verification of Examples
  6.1–6.6, plus compiling counterexamples and sharp repaired theorems for the four formalization
  notes documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear Switched Systems*
- **Author(s)**: Xiongping Dai, Yu Huang, Mingqing Xiao
- **Copyright**: Copyright © 2011 Xiongping Dai, Yu Huang, Mingqing Xiao (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1108.0239 (`arXiv:1108.0239v1`); arXiv math.OC (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers/arxiv_1108_0239/`)

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1108_0239.lean` | Top-level module re-exporting all seven paper modules |
| `NonchaoticSignals.lean` | `IsNonchaoticSignal`, `IsGenericSignal`, Lemma 2.1, Lemma 2.2, Theorem 2.3, and Theorem A |
| `OmegaLimit.lean` | `switchedStateOmegaLimit` (Definition 3.1), Lemma 3.2, Theorems 3.3–3.4, `switchedMatrixOmegaLimit` (Definition 3.5), Lemma 3.6, and `switchedLimitQuadRoot` (Proposition 3.7) |
| `RecurrentAndPlanarSplitting.lean` | Section 1.3 Splitting Theorem (`switchedCentralSubmodule`, shift equivariance, singular-mode counterexample), `omegaExteriorRadius`/`omegaInteriorRadius` (Definition 3.8), Lemma 3.9, and planar $\omega$-limit splitting (Theorem 3.10) |
| `AlmostSureStability.lean` | Lemmas 4.1–4.3, Theorem 4.4 (with cyclic-shift counterexamples and full-orbit repairs), Theorem B, and Section 1.4 benchmark |
| `HigherDimRemarks.lean` | Section 4.1, Remarks 1–3: higher-dimensional rank-$1$ stability, $d = 4$ sharpness witness, and finite periodic stability tests |
| `AbsoluteStability.lean` | Theorem C / Theorem 5.1, Corollary 5.3, Theorem D / Theorem 5.4, Section 1.5 spectral finiteness corollaries, and Section 7 conjecture equivalences |
| `Examples.lean` | Section 6, Examples 6.1–6.6, including Example 6.3 counterexample and sharp rank-$\le 1$ classification |

### Shared Library Modules (`PaperLib/LinearAlgebra/Matrix/SwitchedSpectralRadius/`)

| Module | Contents |
| :--- | :--- |
| `Basic.lean` | Full-shift cylinder recurrence, `finWordProd`, `switchedProd`, `IsSwitchedStableAt`, `IsAbsolutelyStable`, `IsProductBounded`, `switchedJointSpectralRadius`, `generalizedSpectralRadius`, and `HasSpectralFiniteness` |
| `CocycleSplitting.lean` | Ellis–Numakura compact subsemigroup idempotents, `Seminorm.matrixOpNorm`, `Dynamics.matrixCocycle`, `Dynamics.returnMatrixSemigroup`, recurrent splitting, and `Dynamics.IsWeaklyBirkhoffRecurrentPt` dichotomy |
| `BergerWang.lean` | Common invariant submodules, `IsIrreducibleFamily`, block-triangular reduction, Barabanov–Elsner extremal norms, recurrent realization of absolute stability (Lemma 4.1), and the Berger–Wang formula $\hat{\rho}(\mathbf{S}) = \rho(\mathbf{S})$ |
| `WeakLyapunov.lean` | `IsCommonStrictLyapunov`, `IsCommonWeakLyapunov`, `IsParacontractive`, `lyapunovVecNorm`, `lyapunovOpNorm`, `lyapunovCoNorm`, norm-attaining submodules, Vaidyanathan–Liu power strictification (Lemma 5.2), and `DaiHuangXiaoWeakLyapunovConjecture` |

## Source Correspondence

| Source Item (`main.tex`, `arXiv:1108.0239v1`) | Lean Declarations (`Papers.arxiv_1108_0239.*` / `Matrix.*`) |
| :--- | :--- |
| Section 1.1, Eqs. `(1.1)`–`(1.3b)` (`lines 213–250`) | `Matrix.finWordProd`, `Matrix.switchedProd`, `Matrix.IsSwitchedStableAt`, `Matrix.IsAbsolutelyStable`, `Matrix.IsCommonStrictLyapunov`, `Matrix.IsCommonWeakLyapunov`, `Matrix.lyapunovVecNorm`, `Matrix.lyapunovOpNorm`, `Matrix.IsParacontractive` |
| Section 1.2, Theorem A (`lines 253–272`) | `IsNonchaoticSignal`, `IsGenericSignal`, `isSwitchedStableAt_of_isCommonWeakLyapunov_of_isNonchaoticSignal`, `not_isNonchaoticSignal_periodicSignal_fin_two`, `exists_fin_two_commonWeakLyapunov_not_isAbsolutelyStable` |
| Section 1.3, Splitting Theorem (`lines 274–297`) | `switchedCentralSet`, `switchedCentralSubmodule`, `isCompl_switchedStableSubmodule_switchedCentralSubmodule`, `map_switchedCentralSubmodule_eq_shift_one`, `comap_switchedStableSubmodule_shift_one`, `map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det`, `splitting_stableSubmodule_image_ne_counterexample` |
| Section 1.4, Theorem B & benchmark (`lines 299–312`) | `Matrix.PosDef.lyapunovUnitSubmodule`, `ae_isSwitchedStableAt_of_noAtoms_ergodic`, `ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic`, `secI_4_not_isAbsolutelyStable_benchmark` |
| Section 1.5, Theorems C–D & Corollary (`lines 314–352`) | `isAbsolutelyStable_planar_pair_iff_words_one_two`, `isAbsolutelyStable_spatial_pair_iff_words`, `Matrix.generalizedSpectralRadius`, `Matrix.HasSpectralFiniteness`, `max_perronRoot_planar_pair_eq_one`, `hasSpectralFiniteness_planar_pair`, `exists_word_spatial_pair_perronRoot_eq_one`, `hasSpectralFiniteness_spatial_pair` |
| Section 2, Lemma 2.1 (`lines 367–373`) | `IsNonchaoticSignal.exists_mode_arbitrarily_long_blocks`, `IsNonchaoticSignal.exists_tendsto_shift_const` |
| Section 2, Lemma 2.2 (`lines 379–381`) | `exists_matrixOpNorm_pow_lt_one_of_perronRoot_lt_one`, `exists_lyapunovOpNorm_pow_lt_one_of_perronRoot_lt_one`, `exists_l2_opNorm_pow_lt_one_of_perronRoot_lt_one` |
| Section 2, Theorem 2.3 (`lines 391–403`) | `isSwitchedStableAt_of_arbitrarily_long_blocks`, `isSwitchedStableAt_of_isProductBounded_of_isNonchaoticSignal` |
| Section 3.1, Definition 3.1 (`lines 424–434`) & Lemma 3.2 (`lines 437–456`) | `switchedStateOmegaLimit`, `isSwitchedStableAt_iff_forall_switchedStateOmegaLimit_eq_zero`, `isCompact_and_sphere_switchedStateOmegaLimit`, `tendsto_switchedProd_mulVec_zero_iff_subseq` |
| Section 3.2, Theorem 3.3 (`lines 515–536`) & Theorem 3.4 (`lines 543–569`) | `exists_isCompl_cocycle_splitting_of_metrizable_isRecurrentPt`, `exists_cocycle_exp_decay_or_norm_eq_one_of_isWeaklyBirkhoffRecurrentPt` |
| Section 3.3, Definition 3.5 (`lines 596–604`), Lemma 3.6 (`lines 607–682`), & Proposition 3.7 (`lines 684–723`) | `switchedMatrixOmegaLimit`, `isCompact_switchedMatrixOmegaLimit`, `exists_isIdempotentElem_switchedMatrixOmegaLimit_of_isRecurrentPt`, `switchedStateOmegaLimit_eq_image_switchedMatrixOmegaLimit`, `transpose_mul_mul_eq_of_mem_switchedMatrixOmegaLimit`, `switchedLimitQuadRoot`, `switchedStableSubmodule`, `tendsto_lyapunovVecNorm_switchedProd_switchedLimitQuadRoot`, `isCompl_switchedStableSubmodule_range_quadRoot_of_isIdempotentElem` |
| Section 3.3, Definition 3.8 (`lines 732–738`), Lemma 3.9 (`lines 753–777`), & Theorem 3.10 (`lines 781–802`) | `omegaExteriorRadius`, `omegaInteriorRadius`, `lyapunovNormAttainingSubmodule_eq_ker_posSemidefRpow`, `lyapunovCoNormAttainingSubmodule_eq_ker_posSemidefRpow`, `planar_omegaLimit_splitting`, `planarInteriorSubmodule_eq_switchedStableSubmodule`, `planarExteriorSubmodule_eq_switchedCentralSubmodule` |
| Section 4.1, Lemma 4.1 (`lines 826–836`), Lemma 4.2 (`lines 845–853`), & Lemma 4.3 (`lines 858–907`) | `Matrix.isAbsolutelyStable_of_forall_isRecurrentPt`, `perronRoot_eq_one_of_mapsTo_lyapunovUnitSubmodule`, `isSwitchedStableAt_of_isGenericSignal_of_mapsTo`, `isSwitchedStableAt_of_isGenericSignal_of_map_eq` |
| Section 4.1, Theorem 4.4 (`lines 913–1049`) | `isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`, `isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`, `thmIV_4_planar_shift_counterexample`, `thmIV_4_spatial_shift_counterexample` |
| Section 4.1, Remarks 1–3 (`lines 1053–1075`) | `isSwitchedStableAt_of_finrank_eq_one_outside_finite_periodic`, `dim_four_finrank_eq_one_period_four_sharpness`, `forall_isRecurrentPt_isSwitchedStableAt_planar_iff`, `forall_isRecurrentPt_isSwitchedStableAt_spatial_iff`, `isAbsolutelyStable_planar_iff_exceptionalRecurrent`, `isAbsolutelyStable_spatial_iff_exceptionalRecurrent` |
| Section 4.2, Proof of Theorem B (`lines 1083–1102`) | `ae_isSwitchedStableAt_of_noAtoms_ergodic`, `ae_tendsto_lyapunovOpNorm_zero_of_noAtoms_ergodic` |
| Section 5, Theorem 5.1 (`lines 1111–1130`), Lemma 5.2 (`lines 1136–1142`), Corollary 5.3 (`lines 1146–1174`), & Theorem 5.4 (`lines 1180–1308`) | `isAbsolutelyStable_planar_pair_iff_perronRoot_lt_one`, `Matrix.posDef_sub_pow_card_conj_of_posSemidef_of_perronRoot_lt_one`, `ae_isSwitchedStableAt_of_ergodic_fin_two`, `ae_isSwitchedStableAt_of_ergodic_fin_two_of_ne_one`, `isAbsolutelyStable_spatial_pair_iff_words`, `isAbsolutelyStable_spatial_pair_iff_conditions` |
| Section 6, Examples 6.1–6.6 (`lines 1318–1469`) | `example6_1Pair`, `example6_2Pair`, `example6_3Triple`, `example6_3_quadRoot_of_isGenericSignal`, `example6_3_generic_finite_transitions_counterexample`, `example6_4Pair`, `example6_5Singleton`, `example6_5Symm`, `example6_6Pair` |
| Section 7, Concluding Conjecture (`lines 1482–1484`) | `Matrix.DaiHuangXiaoWeakLyapunovConjectureAt`, `Matrix.DaiHuangXiaoWeakLyapunovConjecture`, `daiHuangXiaoWeakLyapunovConjectureAt_two`, `daiHuangXiaoWeakLyapunovConjectureAt_three`, `daiHuangXiaoWeakLyapunovConjecture_paper_equiv`, `daiHuangXiaoWeakLyapunovConjecture_iff_spectralFiniteness` |

## Formalization Notes

This section records four formalization notes (three local statement adjustments and one verified
example discrepancy) identified during the Lean 4 formalization of Xiongping Dai, Yu Huang, and
Mingqing Xiao, *Stability Criteria via Common Non-strict Lyapunov Matrix for Discrete-time Linear
Switched Systems* (`arXiv:1108.0239v1`, `main.tex`). For each item
we cite the exact compiled location, explain the mathematical point under the paper's standing
hypotheses, and list the corresponding Lean theorems (and compiling counterexamples where
applicable).

---

### 1. Singular Mode Image Identity in the Section 1.3 Splitting Theorem

1. **Source Location (`main.tex`, `arXiv:1108.0239v1`):**
   Section 1.3, Splitting Theorem (`lines 290–295`, specifically the unnumbered display on `line 293`):
   $$S_{\sigma_1}\bigl(E^{s/c}(\sigma)\bigr) = E^{s/c}\bigl(\sigma(\cdot + 1)\bigr).$$

2. **Mathematical Note:**
   Under condition `(1.3a)` ($P - S_k^{\mathsf{T}} P S_k \ge 0$ with $P > 0$), the matrices $S_k$ are
   not required to be invertible. For the central subspace $E^c(\sigma)$, the forward image equality
   $S_{\sigma_0}(E^c(\sigma)) = E^c(\theta(\sigma))$ holds unconditionally because $S_{\sigma_0}$
   is an isometry for $\|\cdot\|_P$ on $E^c(\sigma)$ and maps into the equal-dimensional subspace
   $E^c(\theta(\sigma))$. For the stable subspace $E^s(\sigma)$, however, only the preimage
   identity $S_{\sigma_0}^{-1}(E^s(\theta(\sigma))) = E^s(\sigma)$ (hence forward inclusion
   $S_{\sigma_0}(E^s(\sigma)) \subseteq E^s(\theta(\sigma))$) holds in general; forward equality
   $S_{\sigma_0}(E^s(\sigma)) = E^s(\theta(\sigma))$ holds if and only if $\det(S_{\sigma_0}) \ne 0$.
   Specifically, for $d = 2, K = 2$, $S_0 = \mathrm{diag}(1, 0)$, $S_1 = \mathrm{diag}(0, 1)$,
   $P = I_2$, and the periodic recurrent signal $\sigma = \overline{(0, 1)}$, we have
   $S_1 S_0 = S_0 S_1 = 0$, so $E^s(\sigma) = E^s(\theta(\sigma)) = \mathbb{R}^2$, whereas
   $S_0(E^s(\sigma)) = \mathrm{span}\{e_0\} \ne \mathbb{R}^2 = E^s(\theta(\sigma))$.

3. **Lean Counterexample Theorem (`Papers/arxiv_1108_0239/RecurrentAndPlanarSplitting.lean`):**
   * `Papers.arxiv_1108_0239.splitting_stableSubmodule_image_ne_counterexample`

4. **Lean Repaired Theorems (`Papers/arxiv_1108_0239/RecurrentAndPlanarSplitting.lean`):**
   * `Papers.arxiv_1108_0239.map_switchedCentralSubmodule_eq_shift_one`: unconditional equality
     $S_{\sigma_0}(E^c(\sigma)) = E^c(\theta(\sigma))$ along recurrent signals.
   * `Papers.arxiv_1108_0239.comap_switchedStableSubmodule_shift_one`: unconditional preimage
     identity $S_{\sigma_0}^{-1}(E^s(\theta(\sigma))) = E^s(\sigma)$.
   * `Papers.arxiv_1108_0239.map_switchedStableSubmodule_le_shift_one`: unconditional forward
     inclusion $S_{\sigma_0}(E^s(\sigma)) \le E^s(\theta(\sigma))$.
   * `Papers.arxiv_1108_0239.map_switchedStableSubmodule_eq_shift_one_iff_isUnit_det`: exact
     equivalence $S_{\sigma_0}(E^s(\sigma)) = E^s(\theta(\sigma)) \iff \det(S_{\sigma_0}) \ne 0$.

---

### 2. Degenerate $r_I(\sigma) = r_E(\sigma)$ Splitting Convention in Theorem 3.10

1. **Source Location (`main.tex`, `arXiv:1108.0239v1`):**
   Section 3.3, Theorem 3.10 (`lines 781–798`, specifically the closing remark of the proof on
   `line 797`) and the unnumbered displayed equation on `line 802` immediately following Theorem 3.10.

2. **Mathematical Note:**
   When $r_I(\sigma) < r_E(\sigma)$, choosing any $M \in \omega(\sigma)$ gives the complementary
   one-dimensional subspaces $\mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(M)$ and
   $\mathbb{K}_{\|\cdot\|_P}(M)$ of $\mathbb{R}^2$. On `line 797`, the proof remarks that if
   $r_I(\sigma) = r_E(\sigma)$, then
   $\mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(\sigma) = \mathbb{K}_{\|\cdot\|_P}(\sigma) = \mathbb{R}^2$.
   Setting both subspaces equal to $\mathbb{R}^2$ does not form a direct sum
   ($\mathbb{R}^2 \cap \mathbb{R}^2 \ne \{0\}$) and conflicts with the recurrent identification on
   `line 802`, $E^s(\sigma) = \mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(\sigma)$ and
   $E^c(\sigma) = \mathbb{K}_{\|\cdot\|_P}(\sigma)$: for recurrent $\sigma$, Lemma 3.6(a) gives
   $r_E(\sigma) \in \{0, 1\}$, so $r_I(\sigma) = r_E(\sigma) = 0$ corresponds to
   $(E^s(\sigma), E^c(\sigma)) = (\mathbb{R}^2, \{0\})$, while $r_I(\sigma) = r_E(\sigma) = 1$
   corresponds to $(E^s(\sigma), E^c(\sigma)) = (\{0\}, \mathbb{R}^2)$.

   In Lean, `planarInteriorSubmodule` and `planarExteriorSubmodule` adopt the piecewise convention
   $(\top, \bot)$ when $r_I(\sigma) = r_E(\sigma) = 0$ and $(\bot, \top)$ when
   $0 < r_I(\sigma) = r_E(\sigma)$, while coinciding with
   $(\mathbb{K}_{\|\cdot\|_{P,\mathrm{co}}}(M), \mathbb{K}_{\|\cdot\|_P}(M))$ whenever
   $r_I(\sigma) < r_E(\sigma)$. Under this convention, every clause of Theorem 3.10 (direct-sum
   complementarity and asymptotic norm limits) holds unconditionally for all $\sigma$, and the
   recurrent identification on `line 802` holds verbatim.

3. **Lean Definitions & Theorems (`Papers/arxiv_1108_0239/RecurrentAndPlanarSplitting.lean`):**
   * `Papers.arxiv_1108_0239.planarInteriorSubmodule`,
     `Papers.arxiv_1108_0239.planarExteriorSubmodule`
   * `Papers.arxiv_1108_0239.isCompl_planarInteriorSubmodule_planarExteriorSubmodule`,
     `Papers.arxiv_1108_0239.planar_omegaLimit_splitting`
   * `Papers.arxiv_1108_0239.planarInteriorSubmodule_eq_switchedStableSubmodule`,
     `Papers.arxiv_1108_0239.planarExteriorSubmodule_eq_switchedCentralSubmodule`

---

### 3. Omitted Cyclic Shifts of Exceptional Periodic Words in Theorem 4.4

1. **Source Location (`main.tex`, `arXiv:1108.0239v1`):**
   Section 4.1, Theorem 4.4 (`lines 913–929`, specifically `line 918` in part `(1)` and
   `lines 924–925` in part `(2)`), compared with Eq. `(4.2)` (`line 938`), Eq. `(4.3)` (`line 993`),
   and the unnumbered displayed equation for the symmetric case (`lines 1042–1045`) in the proof.

2. **Mathematical Note:**
   In the proof of Theorem 4.4, Eq. `(4.2)` (`line 938`) and Eq. `(4.3)` (`line 993`), together with
   the symmetric case in the unnumbered display on `lines 1042–1045`, exclude all forward shifts
   $\sigma(\cdot + n)$ of the exceptional periodic signals, whereas the theorem statement lists only
   unshifted representatives and omits their cyclic shifts:
   * **(3a) Dimension $d = 2$ (`line 918`):** Statement `(1)` excludes only $(1, 2, 1, 2, \dots)$
     and omits its cyclic shift $(2, 1, 2, 1, \dots)$. For the golden-ratio pair
     $S_0 = \alpha \bigl[\begin{smallmatrix} 1 & 0 \\ 1 & 1 \end{smallmatrix}\bigr]$,
     $S_1 = \alpha \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr]$ with
     $\alpha = (\sqrt{5} - 1) / 2$ and $P = I_2$, all hypotheses of Theorem 4.4(1) hold, yet the
     shifted periodic signal $\sigma = (2, 1, 2, 1, \dots)$ (0-indexed $\overline{(1, 0)}$) is
     generic, recurrent, distinct from $\overline{(0, 1)}$, and unstable because
     $\rho(S_1 S_0) = 1$.
   * **(3b) Dimension $d = 3$ (`lines 924–925`):** Statement `(2)` excludes only the periodic
     signals generated by $w \in \{(1, 2), (2, 1), (1, 2, 2), (2, 1, 1)\}$ and omits the four
     non-initial cyclic shifts $(2, 2, 1), (2, 1, 2), (1, 1, 2), (1, 2, 1)$ of the period-$3$
     words. For the nilpotent $3 \times 3$ pair $S_0 e_0 = e_1$ ($S_0 e_1 = S_0 e_2 = 0$),
     $S_1 e_1 = e_2$, $S_1 e_2 = e_0$ ($S_1 e_0 = 0$) with $P = I_3$, all hypotheses of
     Theorem 4.4(2) hold, yet $\sigma = (2, 2, 1, 2, 2, 1, \dots)$ (0-indexed
     $\overline{(1, 1, 0)}$) is generic, recurrent, outside the four listed periodic signals, and
     unstable because $(S_1 S_1 S_0) e_0 = e_0$ implies $\rho(S_1^2 S_0) = 1$.

   Excluding the full cyclic shift orbits (both period-$2$ signals in $d = 2$, and all eight
   periodic signals in the shift orbits of $(1, 2)$, $(1, 2, 2)$, and $(2, 1, 1)$ in $d = 3$)
   aligns the statement with Eqs. `(4.2)`–`(4.3)` (and the symmetric case on `lines 1042–1045`) and
   leaves Theorem B unaffected because every finite set of periodic signals has measure zero under
   any atomless probability measure.

3. **Lean Counterexample Theorems (`Papers/arxiv_1108_0239/AlmostSureStability.lean`):**
   * `Papers.arxiv_1108_0239.thmIV_4_planar_shift_counterexample`
   * `Papers.arxiv_1108_0239.thmIV_4_spatial_shift_counterexample`

4. **Lean Repaired Theorems (`Papers/arxiv_1108_0239/AlmostSureStability.lean`):**
   * `Papers.arxiv_1108_0239.isSwitchedStableAt_planar_of_isGenericSignal_of_isRecurrentPt`
   * `Papers.arxiv_1108_0239.isSwitchedStableAt_spatial_of_isGenericSignal_of_isRecurrentPt`

---

### 4. Asymptotic Limit Root $Q_\sigma$ in Section 6, Example 6.3

1. **Source Location (`main.tex`, `arXiv:1108.0239v1`):**
   Section 6, Example 6.3 (`lines 1377–1423`, specifically `lines 1403–1422`, unnumbered displayed
   equations on `lines 1407–1411` and `lines 1415–1421`).

2. **Mathematical Note:**
   For the $3 \times 3$ system $\mathbf{S} = \{S_1, S_2, S_3\}$ ($|\alpha| < 1$, indexed `0, 1, 2`
   in Lean) with
   $$S_1 = \begin{pmatrix} \alpha & 0 & 0 \\ 0 & 0 & -1 \\ 0 & 1 & 0 \end{pmatrix}, \qquad
     S_2 = \begin{pmatrix} \alpha & 0 & 0 \\ 0 & \alpha & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad
     S_3 = \begin{pmatrix} \alpha & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & \alpha \end{pmatrix},$$
   `lines 1403–1422` assert that for every generic switching signal $\sigma$ in which the words
   $(2, 3)$ and $(3, 2)$ appear at most finitely many times,
   $Q_\sigma = \mathrm{diag}(0, \alpha^{k_0}, \alpha^{j_0})$ with
   $\ker(Q_\sigma) = \{(x_1, 0, 0)^{\mathsf{T}} \mid x_1 \in \mathbb{R}\}$ and
   $\mathrm{Im}(Q_\sigma) = \{(0, x_2, x_3)^{\mathsf{T}} \mid x_2, x_3 \in \mathbb{R}\}$.

   Because $S_1$ swaps the second and third coordinates up to sign while $S_2$ and $S_3$ contract
   one of those coordinates by $\alpha$, each occurrence of $S_2$ or $S_3$ increments one of two
   nondecreasing integer counters $a_n, b_n$ satisfying
   $$(S_{\sigma_n} \cdots S_{\sigma_1})^{\mathsf{T}} (S_{\sigma_n} \cdots S_{\sigma_1}) =
     \mathrm{diag}(\alpha^{2n}, \alpha^{2 a_n}, \alpha^{2 b_n}), \qquad
     a_n + b_n = \#\{1 \le t \le n \mid \sigma_t \in \{2, 3\}\}.$$
   Since $\sigma$ is generic, $a_n + b_n \to +\infty$, so at least one of $a_n, b_n$ diverges to
   $+\infty$ (and both can diverge even with zero $(2, 3)$ or $(3, 2)$ transitions whenever $S_1$
   intervenes). Explicitly, at $\alpha = 1 / 2$ and the periodic generic signal
   $\sigma = \overline{(1, 2, 1, 2, 1, 3)}$ (0-indexed $\overline{(0, 1, 0, 1, 0, 2)}$), there are
   zero $(2, 3)$ or $(3, 2)$ transitions, yet $(a_6, b_6) = (2, 1)$ and $\sigma$ is
   asymptotically stable with $Q_\sigma = 0$, $\ker(Q_\sigma) = \mathbb{R}^3$, and
   $\mathrm{Im}(Q_\sigma) = \{0\}$. Moreover, when $-1 < \alpha < 0$, positive semidefiniteness of
   $Q_\sigma = (M^{\mathsf{T}} M)^{1/2}$ requires $|\alpha|$ rather than $\alpha$. For every
   generic signal $\sigma$, $Q_\sigma$ has rank at most $1$ and lies in
   $\{0\} \cup \{\mathrm{diag}(0, |\alpha|^{k_0}, 0) \mid k_0 \in \mathbb{N}\} \cup
   \{\mathrm{diag}(0, 0, |\alpha|^{j_0}) \mid j_0 \in \mathbb{N}\}$.

3. **Lean Counterexample Theorem (`Papers/arxiv_1108_0239/Examples.lean`):**
   * `Papers.arxiv_1108_0239.example6_3_generic_finite_transitions_counterexample`

4. **Lean Repaired Theorem (`Papers/arxiv_1108_0239/Examples.lean`):**
   * `Papers.arxiv_1108_0239.example6_3_quadRoot_of_isGenericSignal`: proves that for every
     $|\alpha| < 1$ and every generic signal $\sigma$, $Q_\sigma \in \{0,
     \mathrm{diag}(0, |\alpha|^{k_0}, 0), \mathrm{diag}(0, 0, |\alpha|^{j_0})\}$,
     $\mathrm{rank}(Q_\sigma) \le 1$, $\{(x_1, 0, 0)^{\mathsf{T}}\} \subseteq \ker(Q_\sigma)$,
     $\mathrm{Im}(Q_\sigma) \subseteq \{(0, x_2, x_3)^{\mathsf{T}}\}$, and
     $\|S_{\sigma_n} \cdots S_{\sigma_1} x\|_2 \to \|Q_\sigma x\|_2$ for all $x \in \mathbb{R}^3$.
