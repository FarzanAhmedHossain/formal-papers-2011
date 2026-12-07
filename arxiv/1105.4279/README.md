# Frame Coherence and Sparse Signal Processing (`arXiv:1105.4279v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Frame Coherence and Sparse Signal Processing*
- **Author(s)**: Dustin G. Mixon, Waheed U. Bajwa, Robert Calderbank
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1105.4279 (`arXiv:1105.4279v1`); DOI: https://doi.org/10.1109/ISIT.2011.6034214; Proc. IEEE Int. Symp. Information Theory, Saint-Petersburg, Russia, Jul. 31–Aug. 5, 2011, pp. 663–667
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every compiled definition, algorithm, lemma, theorem, and example in `isit_coherence_paper_20110521.tex` (`arXiv:1105.4279v1`). All declarations live in `namespace Papers.arxiv_1105_4279` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Figure 1 (`comparison3.pdf`, lines 655–662) is an empirical numerical comparison plot of the Theorem 5–8 coherence curves for `M = 3, N = 3, …, 55` against numerically optimized packings and is not a mathematical theorem; all analytical curves plotted in Figure 1 (Theorems 5, 6, 7, and 8) are formalized.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1105_4279/Defs.lean` | Sections I, III, IV, V | `IsFrame`, `IsTightFrame`, `IsUnitNormFrame`, `spectralNorm`, `worstCaseCoherence`, `averageCoherence`, `HasStrongCoherenceProperty` (Def. 1), `welch_bound` (Thm. 5), `IsWigglingEquivalent`, `IsFlippingEquivalent` (Def. 9), `linearTimeFlipping` (Alg. 1), `HasWeakRIP` (Def. 13), `ostProxy`, `ostSupport`, `ostReconstruct` (Alg. 2), `aboveFloorApprox` |
| `Papers/arxiv_1105_4279/GaussianFrames.lean` | Section II-A | `normalizeColumns`, `geometry_of_normalized_gaussian_frames`, `geometry_of_normalized_gaussian_frames_of_hasLaw` (Thm. 2) |
| `Papers/arxiv_1105_4279/HarmonicFrames.lean` | Section II-B | `dftMatrix`, `harmonicFrame`, `bernoulliRowSubset`, `geometry_of_random_harmonic_frames` (Thm. 3) |
| `Papers/arxiv_1105_4279/CodeFrames.lean` | Section II-C | `fieldTrace`, `codeBasedFrame` (Eq. (3)), `geometry_of_code_based_frames`, `geometry_of_code_based_frames_galoisField` (Thm. 4) |
| `Papers/arxiv_1105_4279/CoherenceBounds.lean` | Section III | `complex_worstCaseCoherence_bound` & `tendsto_complex_worstCaseCoherence_bound` (Thm. 6), `real_worstCaseCoherence_bound`, `real_worstCaseCoherence_bound_of_card_eq_two`, `exists_real_two_dim_unitNormFrame_worstCaseCoherence_eq`, `cos_pi_div_ge_one_sub_two_div`, `tendsto_real_worstCaseCoherence_bound` (Thm. 7), `real_three_dim_worstCaseCoherence_bound` (Thm. 8) |
| `Papers/arxiv_1105_4279/AverageCoherence.lean` | Section IV | `wigglingEquivalent_invariants` (Lem. 10), `exists_flippingEquivalent_averageCoherence_le` (Thm. 11), `linearTimeFlipping_averageCoherence_le` (Thm. 12), `exampleFrame5x10` & `averageCoherence_linearTimeFlipping_exampleFrame5x10` (5×10 example) |
| `Papers/arxiv_1105_4279/WeakRIP.lean` | Section V-A | `finInjections_two_sided_tail_le`, `perm_selfInterference_norm_tail_le`, `hasWeakRIP_of_hasStrongCoherenceProperty`, `hasWeakRIP_strict_of_hasStrongCoherenceProperty` (Thm. 14) |
| `Papers/arxiv_1105_4279/RandomSubdictionaryTools.lean` | Section V-B (support) | `complex_matrix_bernstein_rankOne_bernoulli`, `poissonization_powersetCard_le`, `decoupling_bernoulliProd_le` |
| `Papers/arxiv_1105_4279/RandomSubdictionary.lean` | Section V-B (support) | `powersetCard_subframe_gram_sub_one_gt_le`, `perm_subframe_gram_sub_one_gt_le` |
| `Papers/arxiv_1105_4279/SparseReconstruction.lean` | Section V-B | `uniformPermMeasure`, `complexGaussianNoiseMeasure`, `ostProductMeasure`, `integral_norm_sq_complexGaussianNoiseMeasure`, `aboveFloorApprox_is_best_T_term_approx`, `ost_deterministic_guarantee`, `ost_sparse_reconstruction`, `ost_sparse_reconstruction_of_indep` (Thm. 15) |
| `Papers/arxiv-1105.4279.lean` | Umbrella | Re-exports all 10 submodules above |

## Result-by-Result Correspondence

| Paper Item (`isit_coherence_paper_20110521.tex`) | Lean Declaration |
| --- | --- |
| Eq. (1)–(2): `μ_F`, `ν_F` (lines 498–515) | `Papers.arxiv_1105_4279.worstCaseCoherence`, `Papers.arxiv_1105_4279.averageCoherence` |
| Definition 1: Strong Coherence Property (lines 532–538) | `Papers.arxiv_1105_4279.HasStrongCoherenceProperty` |
| Theorem 2: Geometry of normalized Gaussian frames (lines 560–570) | `Papers.arxiv_1105_4279.geometry_of_normalized_gaussian_frames`, `Papers.arxiv_1105_4279.geometry_of_normalized_gaussian_frames_of_hasLaw` |
| Theorem 3: Geometry of random harmonic frames (lines 578–590) | `Papers.arxiv_1105_4279.geometry_of_random_harmonic_frames` |
| Eq. (3) & Theorem 4: Geometry of code-based frames (lines 592–607) | `Papers.arxiv_1105_4279.codeBasedFrame`, `Papers.arxiv_1105_4279.geometry_of_code_based_frames`, `Papers.arxiv_1105_4279.geometry_of_code_based_frames_galoisField` |
| Theorem 5: Welch bound (lines 616–619) | `Papers.arxiv_1105_4279.welch_bound` |
| Theorem 6: Complex coherence bound (lines 624–628) | `Papers.arxiv_1105_4279.complex_worstCaseCoherence_bound`, `Papers.arxiv_1105_4279.tendsto_complex_worstCaseCoherence_bound` |
| Theorem 7: Real coherence bound & `M = 2` tightness (lines 633–647) | `Papers.arxiv_1105_4279.real_worstCaseCoherence_bound`, `Papers.arxiv_1105_4279.real_worstCaseCoherence_bound_of_card_eq_two`, `Papers.arxiv_1105_4279.exists_real_two_dim_unitNormFrame_worstCaseCoherence_eq`, `Papers.arxiv_1105_4279.cos_pi_div_ge_one_sub_two_div`, `Papers.arxiv_1105_4279.tendsto_real_worstCaseCoherence_bound` |
| Theorem 8: Real 3D coherence bound (lines 650–653) | `Papers.arxiv_1105_4279.real_three_dim_worstCaseCoherence_bound` |
| Definition 9: Wiggling and flipping equivalent frames (lines 671–675) | `Papers.arxiv_1105_4279.IsWigglingEquivalent`, `Papers.arxiv_1105_4279.IsFlippingEquivalent` |
| Lemma 10: Geometry of wiggling equivalent frames (lines 681–683) | `Papers.arxiv_1105_4279.wigglingEquivalent_invariants` |
| Theorem 11: Frames with low average coherence (lines 690–693) | `Papers.arxiv_1105_4279.exists_flippingEquivalent_averageCoherence_le` |
| Algorithm 1: Linear-time flipping (lines 700–715) | `Papers.arxiv_1105_4279.linearTimeFlipping`, `Papers.arxiv_1105_4279.linearTimeFlippingSigns` |
| Theorem 12: Linear-time flipping guarantee & `5 × 10` example (lines 717–731) | `Papers.arxiv_1105_4279.linearTimeFlipping_averageCoherence_le`, `Papers.arxiv_1105_4279.exampleFrame5x10`, `Papers.arxiv_1105_4279.averageCoherence_linearTimeFlipping_exampleFrame5x10` |
| Definition 13: `(K, δ, p)`-Weak RIP (lines 750–756) | `Papers.arxiv_1105_4279.HasWeakRIP` |
| Theorem 14: Strong Coherence Property implies Weak RIP (lines 765–769) | `Papers.arxiv_1105_4279.hasWeakRIP_of_hasStrongCoherenceProperty`, `Papers.arxiv_1105_4279.hasWeakRIP_strict_of_hasStrongCoherenceProperty` |
| Algorithm 2: One-Step Thresholding (OST) (lines 810–821) | `Papers.arxiv_1105_4279.ostProxy`, `Papers.arxiv_1105_4279.ostSupport`, `Papers.arxiv_1105_4279.ostReconstruct` |
| Theorem 15: Reconstruction of sparse signals via OST (lines 824–848) | `Papers.arxiv_1105_4279.ost_sparse_reconstruction`, `Papers.arxiv_1105_4279.ost_sparse_reconstruction_of_indep`, `Papers.arxiv_1105_4279.aboveFloorApprox_is_best_T_term_approx` |
