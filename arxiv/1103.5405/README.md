# Networked Controller Design using Packet Delivery Prediction in Mesh Networks (`arXiv:1103.5405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, recursive Bayesian network estimators,
separation principle, stochastic dynamic programming optimality theorem, comparative suboptimal
controller bounds, computational complexity bounds, and concrete 5-node mesh / $2 \times 2$ LTI
plant example from Phoebus Chen, Chithrupa Ramesh, and Karl H. Johansson, *Networked Controller
Design using Packet Delivery Prediction in Mesh Networks* (technical report title: *Network
Estimation and Packet Delivery Prediction for Control over Wireless Mesh Networks*,
`arXiv:1103.5405v1`).

## Source & Attribution

- **Title**: *Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh Networks*
- **Author(s)**: Phoebus Chen, Chithrupa Ramesh, Karl H. Johansson
- **Copyright**: Copyright © 2011 Phoebus Chen, Chithrupa Ramesh, Karl H. Johansson (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1103.5405 (`arXiv:1103.5405v1`); arXiv eess.SY (2011)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations and proofs are formalized **under standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- Every mathematical definition, model, theorem, remark, complexity property, and analytical
  example in the compiled source (`techrep10-predPktCtrl.tex` and included sections) is formalized:
  - **Section 2.1**: TDMA wireless mesh network (`MeshNetwork`),
    $2^E$ topology realizations (`card_realization_eq_two_pow`), scheduled and realized single-slot
    transition matrices (`schedMatrix`, `schedMatrix_eq_realizedSlotMatrix_top`,
    `isStochasticMatrix_schedMatrix`, `realizedSlotMatrix`, `isStochasticMatrix_realizedSlotMatrix`),
    multi-slot transition matrices and hop-by-hop routing (`realizedWindowMatrix`, `routeSteps`,
    `realizedStepsMatrix_eq_ite_routeSteps`, `realizedWindowMatrix_source_sink_eq_one_iff_exists_reach`),
    and packet delivery consistency indicator $\delta_\kappa$ (`pktDeliveryMatch`).
  - **Sections 2.2 & 3**:
    SIHS recursive Bayesian estimator and multi-step packet delivery predictor (`sihsInitEst`,
    `sihsStateEst`, `sihsPktPred`, `sihsStateEst_eq_bayes_posterior`, `isProbDist_sihsPktPred`),
    GEIHS Markov topology transition kernel (`geTopoTransition`,
    `isStochasticMatrix_geTopoTransition`, `geTopoTransition_stationary`), GEIHS filter/predictor
    recursion (`geFilterEst`, `gePredEst`, `geForwardAlpha`, `gePktPred`,
    `geFilterEst_eq_hmm_posterior`, `gePredEst_eq_hmm_posterior`, `gePktPred_eq_hmm_path_sum`,
    `isProbDist_gePktPred`), and **Property 1** (`\label{prop:net_est_comp_complex}`:
    `isBigO_sihsInitOps`, `isBigO_sihsUpdateOps_fixed_D`, `isBigO_geihsInitOps`,
    `geihsAlphaLoopOps_le`, `isBigO_geihsUpdateLoopOps_fixed_D`,
    `isBigO_geihsUpdateOps_fixed_D`).
  - **Sections 2.3 & 4**:
    Discrete-time stochastic packet-drop LQG plant (`PacketDropLQGSystem`), causal information
    set $\mathcal{I}_k^{\mathcal{C}}$ (`CausalControlPolicy` with $L^2(P)$ closed-loop controls),
    FPD backward Riccati recursion (`fpdCostMatrix`, `fpdCostScalar`, `fpdGain`, `fpdOptimalCost`,
    `fpd_bellman_step_completion_of_squares`), **Theorem 4.1** (`\label{Thm:fpd}`:
    `lqgExpectedCost_fpdPolicy_eq`, `fpdOptimalCost_le_lqgExpectedCost`,
    `lqgExpectedCost_fpdPolicy_le`), **Separation Principle & Section 4.3 Algorithm**
    (`condFutureDist`, `fpdCostMatrix_eq_condFutureDist`, `fpdGain_eq_condFutureDist`,
    `sihsPktPred_eq_condFutureDist`, `fpdGain_sihsJointDist_eq_sihsPktPred`,
    `gePktPred_eq_condFutureDist`, `fpdGain_geJointDist_eq_gePktPred`), comparative IID and ON
    controllers (`iidCostMatrix`, `iidGain`, `onCostMatrix`, `onGain`, `iidPolicy`, `onPolicy`,
    `fpdGain_alwaysOnDist_eq_onGain`, `fpdGain_iidBernoulliDist_eq_iidGain`), **Remark 4.1**
    (`\label{rem:Cost_sopt}`: `posSemidef_suboptCostMatrix_sub_fpdCostMatrix`,
    `fpdOptimalCost_le_suboptLQGObjective`, `lqgExpectedCost_linearGainPolicy_eq_suboptLQGObjective`,
    `lqgExpectedCost_fpdPolicy_le_iidPolicy`, `lqgExpectedCost_fpdPolicy_le_onPolicy`), and
    **Property 2** (`\label{prop:fpd_ctrlr_comp_complex}`: `fpdGainOps`, `isBigO_fpdGainOps`,
    `isBigO_fpdGainOps_uniform`).
  - **Section 5**: Exact instantiation of the 5-node, 7-link TDMA mesh
    network (`exampleMesh`, Figure 6, $2^7 = 128$ realizations, all-links-up delivery, link
    $(3, b)$ failure delivery pattern `realizedWindowMatrix_exampleMesh_link3b_fail` and Figure 7
    sample trajectory `pktDeliveryMatch_exampleMesh_link3b_fail_samples`, steady-state
    $p_l = 0.9$) and the rotating $2 \times 2$ LTI plant with both a general parametric witness
    (`exists_nontrivial_example_packetDropLQGSystem`) and a GEIHS-coupled end-to-end joint
    non-vacuity witness (`exists_geihs_example_packetDropLQGSystem`). Empirical Monte-Carlo
    simulation plots (Figures 7–8) and Table 1 simulation averages are outside the formal theorem
    scope.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1103_5405.lean` | Umbrella | Public re-export of all paper modules |
| `Papers/arxiv_1103_5405/NetworkModel.lean` | Section 2.1 | TDMA mesh network, realizations, routing matrices, $\delta_\kappa$ |
| `Papers/arxiv_1103_5405/NetworkEstimator.lean` | Sections 2.2, 3 | SIHS & GEIHS estimators/predictors, HMM posteriors, Property 1 |
| `Papers/arxiv_1103_5405/FPDRecursion.lean` | Sections 2.3, 4 | FPD Riccati recursion, completion of squares, IID/ON, Property 2 |
| `Papers/arxiv_1103_5405/SeparationPrinciple.lean` | Sections 2.2–4 | Conditional future distribution, separation principle, SIHS/GEIHS/IID/ON coupling |
| `Papers/arxiv_1103_5405/FPDOptimality.lean` | Sections 2.1, 2.3, 4.1 | Stochastic packet-drop LQG plant, causal policies, $L^2(P)$ regularity |
| `Papers/arxiv_1103_5405/FPDControlCost.lean` | Section 4.1 | Theorem 4.1 DP optimality and exact minimum LQG cost identity |
| `Papers/arxiv_1103_5405/SuboptimalCost.lean` | Section 4.2 | IID/ON policies and Remark 4.1 closed-loop suboptimal cost evaluation |
| `Papers/arxiv_1103_5405/MeshExample.lean` | Section 5 | 5-node mesh network & $2 \times 2$ LTI plant GEIHS-coupled witness |
