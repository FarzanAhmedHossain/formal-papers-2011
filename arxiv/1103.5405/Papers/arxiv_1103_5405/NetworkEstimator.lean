module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phoebus Chen, Chithrupa Ramesh, Karl H.
   Johansson, "Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh
   Networks", arXiv:1103.5405 (v1), https://arxiv.org/abs/1103.5405v1. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1103_5405.NetworkModel

/-!
# SIHS and GEIHS Recursive Bayesian Network Estimators and Packet Delivery Predictors

Formalization of the Static Independent links, Hop-by-hop routing, Scheduled (SIHS) and
Gilbert–Elliott Independent links, Hop-by-hop routing, Scheduled (GEIHS) recursive Bayesian
network estimators, multi-step packet delivery predictors, hidden Markov path-sum equivalences,
and computational complexity bounds from Sections 2.2 and 3 of Phoebus Chen, Chithrupa Ramesh,
and Karl H. Johansson,
*Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh Networks*
(`arXiv:1103.5405v1`).

## Main declarations

- **SIHS Network Estimator & Predictor (`\eqref{eqs:sihs_net_est}`)**:
  `Papers.arxiv_1103_5405.sihsInitEst`, `Papers.arxiv_1103_5405.sihsNormConst`,
  `Papers.arxiv_1103_5405.sihsStateEst`, `Papers.arxiv_1103_5405.sihsCondSeqLikelihood`,
  `Papers.arxiv_1103_5405.sihsPktPred`, `Papers.arxiv_1103_5405.isProbDist_sihsInitEst`,
  `Papers.arxiv_1103_5405.isProbDist_sihsStateEst`,
  `Papers.arxiv_1103_5405.sihsStateEst_eq_bayes_posterior`,
  `Papers.arxiv_1103_5405.isProbDist_sihsPktPred`.
- **GEIHS Network Estimator & Predictor (`\eqref{eqs:geihs_net_est}`)**:
  `Papers.arxiv_1103_5405.geSteadyProb`, `Papers.arxiv_1103_5405.geInitPredEst`,
  `Papers.arxiv_1103_5405.geTopoTransition`, `Papers.arxiv_1103_5405.geInnovNorm`,
  `Papers.arxiv_1103_5405.geFilterEst`, `Papers.arxiv_1103_5405.gePredEst`,
  `Papers.arxiv_1103_5405.geForwardAlpha`, `Papers.arxiv_1103_5405.gePktPred`,
  `Papers.arxiv_1103_5405.isStochasticMatrix_geTopoTransition`,
  `Papers.arxiv_1103_5405.geTopoTransition_stationary`,
  `Papers.arxiv_1103_5405.isProbDist_geFilterEst`,
  `Papers.arxiv_1103_5405.isProbDist_gePredEst_succ`,
  `Papers.arxiv_1103_5405.isProbDist_gePktPred`,
  `Papers.arxiv_1103_5405.gePktPred_eq_hmm_path_sum`,
  `Papers.arxiv_1103_5405.gePredEst_zero`,
  `Papers.arxiv_1103_5405.sum_geHmmPathWeight_eq_prod_geInnovNorm`,
  `Papers.arxiv_1103_5405.geFilterEst_eq_hmm_posterior`,
  `Papers.arxiv_1103_5405.gePredEst_eq_hmm_posterior`.
- **Computational Complexity**:
  `Papers.arxiv_1103_5405.sihsInitOps`, `Papers.arxiv_1103_5405.sihsUpdateOps`,
  `Papers.arxiv_1103_5405.geihsInitOps`, `Papers.arxiv_1103_5405.geihsUpdateOps`,
  `Papers.arxiv_1103_5405.geihsAlphaLoopOps`, `Papers.arxiv_1103_5405.geihsUpdateLoopOps`,
  `Papers.arxiv_1103_5405.geihsAlphaLoopOps_le`,
  `Papers.arxiv_1103_5405.geihsUpdateLoopOps_le`,
  `Papers.arxiv_1103_5405.isBigO_sihsInitOps`,
  `Papers.arxiv_1103_5405.isBigO_sihsUpdateOps_fixed_D`,
  `Papers.arxiv_1103_5405.isBigO_geihsInitOps`,
  `Papers.arxiv_1103_5405.isBigO_geihsUpdateOps_fixed_D`,
  `Papers.arxiv_1103_5405.isBigO_geihsUpdateLoopOps_fixed_D`.

## Source correspondence

- `sections/problem_formulation.tex` (`\label{sec:net_estimator}`, lines 240–283):
  joint future packet delivery prediction $f_{\vect{\nu}_{^k}^{_{k+H-1}}}$.
- `sections/network_estimator.tex` (`\label{sec:sl_net_est_pkt_pred}`, lines 25–136):
  SIHS estimator equations `\eqref{eq:sl_pkt_pred_update}`–`\eqref{eq:sl_init_net_est}`.
- `sections/network_estimator.tex` (`\label{sec:ge_net_est_pkt_pred}`, lines 147–285):
  GEIHS transition kernel `\eqref{eq:ge_topo_evolve}` and recursive filter/predictor
  `\eqref{eq:ge_pkt_pred_update}`–`\eqref{eq:ge_init_net_est}`.
- `sections/network_estimator.tex` (`\label{prop:net_est_comp_complex}`, lines 303–361):
  initialization and update complexity bounds for SIHS and GEIHS.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1103_5405

/-! ### Private Combinatorial Product Helpers -/

section PrivateHelpers

private lemma sum_bool_fun_prod {E : Type*} [Fintype E] [DecidableEq E] (w : E → Bool → ℝ) :
    (∑ f : E → Bool, ∏ e : E, w e (f e)) = ∏ e : E, (w e true + w e false) := by
  have h1 : (∏ e : E, ∑ b : Bool, w e b) = ∑ f : E → Bool, ∏ e : E, w e (f e) :=
    Fintype.prod_sum w
  rw [← h1]
  refine Finset.prod_congr rfl fun e _ ↦ Fintype.sum_bool (w e)

private lemma bool_branch_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ if b then p else 1 - p := by
  cases b <;> simp <;> linarith

end PrivateHelpers

/-! ### SIHS Network Estimator and Packet Delivery Predictor -/

section SIHSInit

variable {V : Type*} [Fintype V]

/-- Initial network state probability distribution $\beta_0(\tilde{G})$ under the static
independent-link model (`\eqref{eq:sl_init_net_est}`):
$\beta_0(\tilde{G}) = \prod_{l \in \tilde{\mathcal{E}}} p_l \prod_{l \in \mathcal{E} \setminus
\tilde{\mathcal{E}}} (1 - p_l)$. -/
noncomputable def sihsInitEst (net : MeshNetwork V) (p : net.graph.arcSet → ℝ)
    (H : Realization net) : ℝ := by
  classical
  exact ∏ e : net.graph.arcSet, if realizationEquivArcFun net H e then p e else 1 - p e

/-- Nonnegativity of the SIHS prior `sihsInitEst` when $0 \le p_e \le 1$ for every link. -/
theorem sihsInitEst_nonneg (net : MeshNetwork V) {p : net.graph.arcSet → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (H : Realization net) :
    0 ≤ sihsInitEst net p H := by
  classical
  dsimp only [sihsInitEst]
  exact Finset.prod_nonneg fun e _ ↦ bool_branch_nonneg (hp0 e) (hp1 e) _

/-- Total probability mass of `sihsInitEst` over all $2^E$ topology realizations equals $1$. -/
theorem sihsInitEst_sum_eq_one (net : MeshNetwork V) [Fintype (Realization net)]
    (p : net.graph.arcSet → ℝ) :
    (∑ H : Realization net, sihsInitEst net p H) = 1 := by
  classical
  dsimp only [sihsInitEst]
  refine ((realizationEquivArcFun net).sum_comp
    (fun f : net.graph.arcSet → Bool ↦
      ∏ e : net.graph.arcSet, if f e then p e else 1 - p e)).trans ?_
  refine (sum_bool_fun_prod (fun e b ↦ if b then p e else 1 - p e)).trans ?_
  simp

/-- `sihsInitEst` is a valid probability distribution (`ProbabilityTheory.IsProbDist`). -/
theorem isProbDist_sihsInitEst (net : MeshNetwork V) [Fintype (Realization net)]
    {p : net.graph.arcSet → ℝ} (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) :
    ProbabilityTheory.IsProbDist (sihsInitEst net p) :=
  ⟨sihsInitEst_nonneg net hp0 hp1, sihsInitEst_sum_eq_one net p⟩

end SIHSInit

section SIHSEstimator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recursive SIHS network state estimate $\beta_k(\tilde{G})$ (`\eqref{eq:sl_net_est_update}`,
`\eqref{eq:sl_init_net_est}`) given past binary packet deliveries `obs : ℕ → Bool`. -/
noncomputable def sihsStateEst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) :
    ℕ → Realization net → ℝ
  | 0 => sihsInitEst net p
  | k + 1 => fun H ↦
      (pktDeliveryMatch net genTime deadline k (obs k) H *
          sihsStateEst net genTime deadline p obs k H) /
        ∑ H' : Realization net,
          pktDeliveryMatch net genTime deadline k (obs k) H' *
            sihsStateEst net genTime deadline p obs k H'

/-- SIHS Bayesian normalization constant
$Z_{k+1} = \sum_{\tilde{G}} \delta_k(\mathcal{V}_k;\tilde{G}) \beta_k(\tilde{G})$
(`\eqref{eq:sl_net_est_derivation}`). -/
noncomputable def sihsNormConst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ H : Realization net,
    pktDeliveryMatch net genTime deadline k (obs k) H *
      sihsStateEst net genTime deadline p obs k H

/-- At $k = 0$, `sihsStateEst` equals the prior `sihsInitEst`. -/
@[simp]
lemma sihsStateEst_zero (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) :
    sihsStateEst net genTime deadline p obs 0 = sihsInitEst net p := rfl

/-- One-step innovation update for `sihsStateEst` (`\eqref{eq:sl_net_est_update}`). -/
lemma sihsStateEst_succ (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (H : Realization net) :
    sihsStateEst net genTime deadline p obs (k + 1) H =
      (pktDeliveryMatch net genTime deadline k (obs k) H *
          sihsStateEst net genTime deadline p obs k H) /
        sihsNormConst net genTime deadline p obs k := rfl

/-- Nonnegativity of `sihsStateEst` at every step $k$. -/
theorem sihsStateEst_nonneg (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {p : net.graph.arcSet → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (obs : ℕ → Bool) (k : ℕ)
    (H : Realization net) :
    0 ≤ sihsStateEst net genTime deadline p obs k H := by
  induction k generalizing H with
  | zero => exact sihsInitEst_nonneg net hp0 hp1 H
  | succ k ih =>
    rw [sihsStateEst_succ]
    refine div_nonneg
      (mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H) (ih H))
      (Finset.sum_nonneg fun H' _ ↦
        mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H') (ih H'))

/-- Normalization $\sum_{\tilde{G}} \beta_{k+1}(\tilde{G}) = 1$ whenever $Z_{k+1} \ne 0$. -/
theorem sihsStateEst_succ_sum_eq_one (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : sihsNormConst net genTime deadline p obs k ≠ 0) :
    (∑ H : Realization net, sihsStateEst net genTime deadline p obs (k + 1) H) = 1 := by
  simp_rw [sihsStateEst_succ, ← Finset.sum_div]
  exact div_self hZ

/-- Whenever all intermediate normalization constants $Z_1, \dots, Z_k$ are nonzero and
$0 \le p_e \le 1$, the SIHS network state estimate $\beta_k$ is a valid probability distribution on
`Realization net`. -/
theorem isProbDist_sihsStateEst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {p : net.graph.arcSet → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k, sihsNormConst net genTime deadline p obs j ≠ 0) :
    ProbabilityTheory.IsProbDist (sihsStateEst net genTime deadline p obs k) := by
  cases k with
  | zero => exact isProbDist_sihsInitEst net hp0 hp1
  | succ k =>
    exact ⟨sihsStateEst_nonneg net genTime deadline hp0 hp1 obs (k + 1),
      sihsStateEst_succ_sum_eq_one net genTime deadline p obs k (hZ k (Nat.lt_succ_self k))⟩

/-- Closed-form Bayes posterior identity: $\beta_k(\tilde{G})$ equals the normalized product of
all past delivery indicators $\prod_{j < k} \delta_j(\mathcal{V}_j;\tilde{G})$ times the prior
$\beta_0(\tilde{G})$ whenever all intermediate normalization constants are positive. -/
theorem sihsStateEst_eq_bayes_posterior (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j) (H : Realization net) :
    sihsStateEst net genTime deadline p obs k H =
      ((∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H) *
          sihsInitEst net p H) /
        ∑ H' : Realization net,
          (∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H') *
            sihsInitEst net p H' := by
  induction k generalizing H with
  | zero =>
    simp [sihsInitEst_sum_eq_one]
  | succ k ih =>
    have hZk : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j :=
      fun j hj ↦ hZ j (Nat.lt_succ_of_lt hj)
    have hZstep : sihsNormConst net genTime deadline p obs k ≠ 0 :=
      ne_of_gt (hZ k (Nat.lt_succ_self k))
    set D : ℝ := ∑ H' : Realization net,
      (∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H') *
        sihsInitEst net p H'
    have hD_ne : D ≠ 0 := by
      intro hD0
      apply hZstep
      simp only [sihsNormConst, ih hZk, hD0, div_zero, mul_zero, Finset.sum_const_zero]
    rw [sihsStateEst_succ, sihsNormConst]
    simp_rw [ih hZk]
    have hterm : ∀ H' : Realization net,
        pktDeliveryMatch net genTime deadline k (obs k) H' *
            (((∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H') *
                sihsInitEst net p H') / D) =
          (((∏ j ∈ Finset.range (k + 1),
              pktDeliveryMatch net genTime deadline j (obs j) H') *
              sihsInitEst net p H')) / D := by
      intro H'
      rw [Finset.prod_range_succ, mul_div_assoc']
      congr 1
      ring
    rw [hterm H]
    have hden :
        (∑ H' : Realization net,
            pktDeliveryMatch net genTime deadline k (obs k) H' *
              (((∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H') *
                  sihsInitEst net p H') / D)) =
          (∑ H' : Realization net,
              (∏ j ∈ Finset.range (k + 1),
                pktDeliveryMatch net genTime deadline j (obs j) H') *
                sihsInitEst net p H') / D := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun H' _ ↦ hterm H'
    rw [hden, div_div_div_cancel_right₀ hD_ne]

/-- Conditional $H$-step future packet delivery indicator
$\alpha_k(\tilde{\nu}_0^{H-1}; \tilde{G}) = \prod_{h=0}^{H-1}
\delta_{k+h}(\tilde{\nu}_h; \tilde{G})$ (`\eqref{eq:sl_pkt_k_pred}`). -/
noncomputable def sihsCondSeqLikelihood (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (k Hlen : ℕ) (seq : Fin Hlen → Bool) (H : Realization net) : ℝ :=
  ∏ h : Fin Hlen, pktDeliveryMatch net genTime deadline (k + h) (seq h) H

/-- SIHS joint probability distribution of the next $H$ packet deliveries
$f_{\vect{\nu}_{^k}^{_{k+H-1}}}(\vect{\tilde{\nu}}_{^0}^{_{H-1}}) =
\sum_{\tilde{G}} \alpha_k(\vect{\tilde{\nu}}_{^0}^{_{H-1}};\tilde{G}) \beta_k(\tilde{G})$
(`\eqref{eq:sl_pkt_pred_update}`). -/
noncomputable def sihsPktPred (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    (k Hlen : ℕ) (seq : Fin Hlen → Bool) : ℝ :=
  ∑ H : Realization net,
    sihsCondSeqLikelihood net genTime deadline k Hlen seq H *
      sihsStateEst net genTime deadline p obs k H

/-- For every fixed realization $H$, `sihsCondSeqLikelihood` sums to $1$ over `Fin Hlen → Bool`. -/
theorem sihsCondSeqLikelihood_sum_eq_one (net : MeshNetwork V) (genTime deadline : ℕ → ℕ)
    (k Hlen : ℕ) (H : Realization net) :
    (∑ seq : Fin Hlen → Bool, sihsCondSeqLikelihood net genTime deadline k Hlen seq H) = 1 := by
  dsimp only [sihsCondSeqLikelihood]
  have hprod :
      (∏ h : Fin Hlen, ∑ b : Bool, pktDeliveryMatch net genTime deadline (k + h) b H) =
        ∑ seq : Fin Hlen → Bool,
          ∏ h : Fin Hlen, pktDeliveryMatch net genTime deadline (k + h) (seq h) H :=
    Fintype.prod_sum (fun (h : Fin Hlen) (b : Bool) ↦
      pktDeliveryMatch net genTime deadline (k + h) b H)
  rw [← hprod]
  refine Finset.prod_eq_one fun h _ ↦ ?_
  exact pktDeliveryMatch_sum_fintype_bool net genTime deadline (k + h) H

/-- Whenever the network state estimate $\beta_k$ is a probability distribution, the SIHS packet
delivery prediction `sihsPktPred` is a valid probability distribution on `Fin Hlen → Bool`. -/
theorem isProbDist_sihsPktPred (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k Hlen : ℕ)
    (hβ : ProbabilityTheory.IsProbDist (sihsStateEst net genTime deadline p obs k)) :
    ProbabilityTheory.IsProbDist (sihsPktPred net genTime deadline p obs k Hlen) := by
  refine ⟨fun seq ↦ Finset.sum_nonneg fun H _ ↦ mul_nonneg ?_ (hβ.nonneg H), ?_⟩
  · exact Finset.prod_nonneg fun h _ ↦
      pktDeliveryMatch_nonneg net genTime deadline (k + h) (seq h) H
  · simp only [sihsPktPred]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sihsCondSeqLikelihood_sum_eq_one, one_mul]
    exact hβ.sum_eq_one

end SIHSEstimator

/-! ### GEIHS Network Estimator and Packet Delivery Predictor -/

section GEIHSInit

variable {V : Type*} [Fintype V]

/-- Steady-state link-up probability
$p_l = p_l^{\mathrm{u}} / (p_l^{\mathrm{u}} + p_l^{\mathrm{d}})$
for a two-state Gilbert–Elliott link model (`Section 2.1`, line 135). -/
noncomputable def geSteadyProb (net : MeshNetwork V)
    (pu pd : net.graph.arcSet → ℝ) (e : net.graph.arcSet) : ℝ :=
  pu e / (pu e + pd e)

/-- Definitional formula for `geSteadyProb`. -/
lemma geSteadyProb_def (net : MeshNetwork V)
    (pu pd : net.graph.arcSet → ℝ) (e : net.graph.arcSet) :
    geSteadyProb net pu pd e = pu e / (pu e + pd e) := rfl

/-- Steady-state link-up probability lies in $[0, 1]$ when
$p_e^{\mathrm{u}}, p_e^{\mathrm{d}} \ge 0$ and $p_e^{\mathrm{u}} + p_e^{\mathrm{d}} > 0$. -/
theorem geSteadyProb_mem_Icc (net : MeshNetwork V)
    {pu pd : net.graph.arcSet → ℝ} (hpu0 : ∀ e, 0 ≤ pu e) (hpd0 : ∀ e, 0 ≤ pd e)
    (hpos : ∀ e, 0 < pu e + pd e) (e : net.graph.arcSet) :
    geSteadyProb net pu pd e ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg (hpu0 e) (le_of_lt (hpos e)), ?_⟩
  rw [geSteadyProb_def, div_le_one (hpos e)]
  linarith [hpd0 e]

/-- Initial GEIHS network state distribution $\beta_{0|-1}(\tilde{G})$
(`\eqref{eq:ge_init_net_est}`), given by the product of steady-state link probabilities. -/
noncomputable def geInitPredEst (net : MeshNetwork V) (pu pd : net.graph.arcSet → ℝ)
    (H : Realization net) : ℝ :=
  sihsInitEst net (geSteadyProb net pu pd) H

/-- `geInitPredEst` is a valid probability distribution on `Realization net`. -/
theorem isProbDist_geInitPredEst (net : MeshNetwork V) [Fintype (Realization net)]
    {pu pd : net.graph.arcSet → ℝ} (hpu0 : ∀ e, 0 ≤ pu e) (hpd0 : ∀ e, 0 ≤ pd e)
    (hpos : ∀ e, 0 < pu e + pd e) :
    ProbabilityTheory.IsProbDist (geInitPredEst net pu pd) :=
  isProbDist_sihsInitEst net
    (fun e ↦ (geSteadyProb_mem_Icc net hpu0 hpd0 hpos e).1)
    (fun e ↦ (geSteadyProb_mem_Icc net hpu0 hpd0 hpos e).2)

/-- Single-link Gilbert–Elliott transition probability from state $b' \in \mathrm{Bool}$ to state
$b \in \mathrm{Bool}$. -/
def geLinkStepProb (pu pd : ℝ) (b' b : Bool) : ℝ :=
  match b', b with
  | true, true => 1 - pd
  | true, false => pd
  | false, true => pu
  | false, false => 1 - pu

/-- Nonnegativity of `geLinkStepProb` for $p^{\mathrm{u}}, p^{\mathrm{d}} \in [0, 1]$. -/
theorem geLinkStepProb_nonneg {pu pd : ℝ} (hpu0 : 0 ≤ pu) (hpu1 : pu ≤ 1)
    (hpd0 : 0 ≤ pd) (hpd1 : pd ≤ 1) (b' b : Bool) :
    0 ≤ geLinkStepProb pu pd b' b := by
  cases b' <;> cases b <;> simp [geLinkStepProb] <;> linarith

/-- Each row of the 2-state Gilbert–Elliott link transition kernel sums to $1$. -/
@[simp]
theorem geLinkStepProb_sum_bool (pu pd : ℝ) (b' : Bool) :
    geLinkStepProb pu pd b' true + geLinkStepProb pu pd b' false = 1 := by
  cases b' <;> simp [geLinkStepProb]

/-- Detailed balance / stationarity of $(p^{\mathrm{u}} / (p^{\mathrm{u}} + p^{\mathrm{d}}),
1 - p^{\mathrm{u}} / (p^{\mathrm{u}} + p^{\mathrm{d}}))$ under the Gilbert–Elliott link chain. -/
theorem geLinkStepProb_stationary {pu pd : ℝ} (hpos : 0 < pu + pd) (b : Bool) :
    geLinkStepProb pu pd true b * (pu / (pu + pd)) +
      geLinkStepProb pu pd false b * (1 - pu / (pu + pd)) =
      if b then pu / (pu + pd) else 1 - pu / (pu + pd) := by
  have hne : pu + pd ≠ 0 := ne_of_gt hpos
  cases b <;> simp only [geLinkStepProb, Bool.false_eq_true, ↓reduceIte]
  · field_simp [hne]; ring
  · field_simp [hne]; ring

/-- GEIHS network topology Markov transition kernel $\Gamma(\tilde{G}; \tilde{G}') =
\Pr(G^{(k)} = \tilde{G} \mid G^{(k-1)} = \tilde{G}')$ (`\eqref{eq:ge_topo_evolve}`). -/
noncomputable def geTopoTransition (net : MeshNetwork V) (pu pd : net.graph.arcSet → ℝ)
    (H' H : Realization net) : ℝ := by
  classical
  exact ∏ e : net.graph.arcSet,
    geLinkStepProb (pu e) (pd e) (realizationEquivArcFun net H' e) (realizationEquivArcFun net H e)

/-- Nonnegativity of `geTopoTransition`. -/
theorem geTopoTransition_nonneg (net : MeshNetwork V) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) (H' H : Realization net) :
    0 ≤ geTopoTransition net pu pd H' H := by
  classical
  dsimp only [geTopoTransition]
  exact Finset.prod_nonneg fun e _ ↦ geLinkStepProb_nonneg (hpu0 e) (hpu1 e) (hpd0 e) (hpd1 e) _ _

/-- For every source topology $H'$, $\sum_{H} \Gamma(H; H') = 1$. -/
theorem geTopoTransition_sum_eq_one (net : MeshNetwork V) [Fintype (Realization net)]
    (pu pd : net.graph.arcSet → ℝ) (H' : Realization net) :
    (∑ H : Realization net, geTopoTransition net pu pd H' H) = 1 := by
  classical
  dsimp only [geTopoTransition]
  refine ((realizationEquivArcFun net).sum_comp
    (fun f : net.graph.arcSet → Bool ↦
      ∏ e : net.graph.arcSet,
        geLinkStepProb (pu e) (pd e) (realizationEquivArcFun net H' e) (f e))).trans ?_
  rw [sum_bool_fun_prod]
  simp

/-- `geTopoTransition` is a row-stochastic Markov transition matrix (`IsStochasticMatrix`). -/
theorem isStochasticMatrix_geTopoTransition (net : MeshNetwork V) [Fintype (Realization net)]
    {pu pd : net.graph.arcSet → ℝ} (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) :
    ProbabilityTheory.IsStochasticMatrix (geTopoTransition net pu pd) :=
  ⟨geTopoTransition_nonneg net hpu0 hpu1 hpd0 hpd1, geTopoTransition_sum_eq_one net pu pd⟩

/-- Stationarity of the initial GEIHS prior $\beta_{0|-1}$ under the Markov kernel $\Gamma$:
$\sum_{H'} \Gamma(H; H') \beta_{0|-1}(H') = \beta_{0|-1}(H)$. -/
theorem geTopoTransition_stationary (net : MeshNetwork V) [Fintype (Realization net)]
    {pu pd : net.graph.arcSet → ℝ} (hpos : ∀ e, 0 < pu e + pd e) (H : Realization net) :
    (∑ H' : Realization net, geTopoTransition net pu pd H' H * geInitPredEst net pu pd H') =
      geInitPredEst net pu pd H := by
  classical
  dsimp only [geTopoTransition, geInitPredEst, sihsInitEst]
  simp_rw [← Finset.prod_mul_distrib]
  refine ((realizationEquivArcFun net).sum_comp
    (fun f : net.graph.arcSet → Bool ↦
      ∏ e : net.graph.arcSet,
        geLinkStepProb (pu e) (pd e) (f e) (realizationEquivArcFun net H e) *
          (if f e then geSteadyProb net pu pd e else 1 - geSteadyProb net pu pd e))).trans ?_
  refine (sum_bool_fun_prod (fun e b ↦
    geLinkStepProb (pu e) (pd e) b (realizationEquivArcFun net H e) *
      (if b then geSteadyProb net pu pd e else 1 - geSteadyProb net pu pd e))).trans ?_
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simpa [geSteadyProb_def] using
    geLinkStepProb_stationary (hpos e) (realizationEquivArcFun net H e)

end GEIHSInit

section GEIHSEstimator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- GEIHS predicted network state distribution $\beta_{k|k-1}(\tilde{G})$
(`\eqref{eq:ge_net_est_pred}`, `\eqref{eq:ge_init_net_est}`). -/
noncomputable def gePredEst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) :
    ℕ → Realization net → ℝ
  | 0 => geInitPredEst net pu pd
  | k + 1 => fun H ↦
      ∑ H' : Realization net,
        geTopoTransition net pu pd H' H *
          ((pktDeliveryMatch net genTime deadline k (obs k) H' *
              gePredEst net genTime deadline pu pd obs k H') /
            ∑ H'' : Realization net,
              pktDeliveryMatch net genTime deadline k (obs k) H'' *
                gePredEst net genTime deadline pu pd obs k H'')

/-- GEIHS innovation normalization constant
$Z_k = \sum_{\tilde{G}} \delta_k(\mathcal{V}_k;\tilde{G}) \beta_{k|k-1}(\tilde{G})$
(`\eqref{eq:ge_net_est_innov}`). -/
noncomputable def geInnovNorm (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ) : ℝ :=
  ∑ H : Realization net,
    pktDeliveryMatch net genTime deadline k (obs k) H *
      gePredEst net genTime deadline pu pd obs k H

/-- GEIHS filtered (innovation-updated) network state distribution $\beta_{k|k}(\tilde{G})$
(`\eqref{eq:ge_net_est_innov}`). -/
noncomputable def geFilterEst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    (k : ℕ) (H : Realization net) : ℝ :=
  (pktDeliveryMatch net genTime deadline k (obs k) H *
      gePredEst net genTime deadline pu pd obs k H) /
    geInnovNorm net genTime deadline pu pd obs k

/-- At $k = 0$, `gePredEst` equals the initial steady-state prior `geInitPredEst`. -/
@[simp]
lemma gePredEst_zero (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) :
    gePredEst net genTime deadline pu pd obs 0 = geInitPredEst net pu pd := rfl

/-- One-step prediction relation $\beta_{k+1|k}(H) = \sum_{H'} \Gamma(H; H') \beta_{k|k}(H')$
(`\eqref{eq:ge_net_est_pred}`). -/
theorem gePredEst_succ_eq_sum_filter (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    (k : ℕ) (H : Realization net) :
    gePredEst net genTime deadline pu pd obs (k + 1) H =
      ∑ H' : Realization net,
        geTopoTransition net pu pd H' H * geFilterEst net genTime deadline pu pd obs k H' := rfl

/-- Nonnegativity of `gePredEst` at every step $k$. -/
theorem gePredEst_nonneg (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) (hpos : ∀ e, 0 < pu e + pd e)
    (obs : ℕ → Bool) (k : ℕ) (H : Realization net) :
    0 ≤ gePredEst net genTime deadline pu pd obs k H := by
  induction k generalizing H with
  | zero => exact (isProbDist_geInitPredEst net hpu0 hpd0 hpos).nonneg H
  | succ k ih =>
    rw [gePredEst_succ_eq_sum_filter]
    refine Finset.sum_nonneg fun H' _ ↦ mul_nonneg
      (geTopoTransition_nonneg net hpu0 hpu1 hpd0 hpd1 H' H) ?_
    refine div_nonneg
      (mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H') (ih H'))
      (Finset.sum_nonneg fun H'' _ ↦
        mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H'') (ih H''))

/-- Whenever $Z_k \ne 0$, `geFilterEst` is a valid probability distribution on `Realization net`. -/
theorem isProbDist_geFilterEst (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) (hpos : ∀ e, 0 < pu e + pd e)
    (obs : ℕ → Bool) (k : ℕ) (hZ : geInnovNorm net genTime deadline pu pd obs k ≠ 0) :
    ProbabilityTheory.IsProbDist (geFilterEst net genTime deadline pu pd obs k) := by
  refine ⟨fun H ↦ div_nonneg
    (mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H)
      (gePredEst_nonneg net genTime deadline hpu0 hpu1 hpd0 hpd1 hpos obs k H))
    (Finset.sum_nonneg fun H'' _ ↦
      mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (obs k) H'')
        (gePredEst_nonneg net genTime deadline hpu0 hpu1 hpd0 hpd1 hpos obs k H'')), ?_⟩
  simp_rw [geFilterEst, ← Finset.sum_div]
  exact div_self hZ

/-- Whenever $Z_k \ne 0$, the one-step-ahead predicted state distribution $\beta_{k+1|k}$ is a
valid probability distribution on `Realization net`. -/
theorem isProbDist_gePredEst_succ (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) (hpos : ∀ e, 0 < pu e + pd e)
    (obs : ℕ → Bool) (k : ℕ) (hZ : geInnovNorm net genTime deadline pu pd obs k ≠ 0) :
    ProbabilityTheory.IsProbDist (gePredEst net genTime deadline pu pd obs (k + 1)) := by
  have hf := isProbDist_geFilterEst net genTime deadline hpu0 hpu1 hpd0 hpd1 hpos obs k hZ
  refine ⟨gePredEst_nonneg net genTime deadline hpu0 hpu1 hpd0 hpd1 hpos obs (k + 1), ?_⟩
  simp_rw [gePredEst_succ_eq_sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, geTopoTransition_sum_eq_one, one_mul]
  exact hf.sum_eq_one

/-- Forward dynamic-programming message $\alpha_{h+1|k-1}(\vect{\tilde{\nu}}_{^0}^{_h},
\tilde{G}_{h+1})$ in the GEIHS multi-step packet delivery predictor
(`\eqref{eq:ge_init_pkt_k_pred}`, `\eqref{eq:ge_pkt_k_pred}`). -/
noncomputable def geForwardAlpha (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ) :
    (h : ℕ) → (Fin (h + 1) → Bool) → Realization net → ℝ
  | 0 => fun seq H₁ ↦
      ∑ H₀ : Realization net,
        geTopoTransition net pu pd H₀ H₁ *
          pktDeliveryMatch net genTime deadline k (seq 0) H₀ *
          gePredEst net genTime deadline pu pd obs k H₀
  | h + 1 => fun seq Hnext ↦
      ∑ Hcurr : Realization net,
        geTopoTransition net pu pd Hcurr Hnext *
          pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1))) Hcurr *
          geForwardAlpha net genTime deadline pu pd obs k h (Fin.init seq) Hcurr

/-- GEIHS joint probability distribution of the next $H$ packet deliveries
$f_{\vect{\nu}_{^k}^{_{k+H-1}}}(\vect{\tilde{\nu}}_{^0}^{_{H-1}})$
(`\eqref{eq:ge_pkt_pred_update}`). -/
noncomputable def gePktPred (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ) :
    (Hlen : ℕ) → (Fin Hlen → Bool) → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun seq ↦
      ∑ H₀ : Realization net,
        pktDeliveryMatch net genTime deadline k (seq 0) H₀ *
          gePredEst net genTime deadline pu pd obs k H₀
  | h + 2 => fun seq ↦
      ∑ Hlast : Realization net,
        pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1))) Hlast *
          geForwardAlpha net genTime deadline pu pd obs k h (Fin.init seq) Hlast

/-- Direct hidden-Markov-model trajectory sum over topology sequences
$\tilde{G}_0, \dots, \tilde{G}_{H-1}$ starting from prior $\beta_{k|k-1}(\tilde{G}_0)$. -/
noncomputable def geHmmPathWeight (net : MeshNetwork V)
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (prior : Realization net → ℝ)
    (k : ℕ) : (Hlen : ℕ) → (Fin Hlen → Bool) → (Fin Hlen → Realization net) → ℝ
  | 0, _, _ => 1
  | 1, seq, traj =>
      pktDeliveryMatch net genTime deadline k (seq 0) (traj 0) * prior (traj 0)
  | h + 2, seq, traj =>
      pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1)))
          (traj (Fin.last (h + 1))) *
        geTopoTransition net pu pd (traj (Fin.castSucc (Fin.last h))) (traj (Fin.last (h + 1))) *
        geHmmPathWeight net genTime deadline pu pd prior k (h + 1) (Fin.init seq) (Fin.init traj)

/-- Equivalence between `geForwardAlpha` and the marginalized HMM trajectory sum over
$(\tilde{G}_0, \dots, \tilde{G}_h)$ transitioning into $\tilde{G}_{h+1}$. -/
theorem geForwardAlpha_eq_sum_hmmPath (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k h : ℕ)
    (seq : Fin (h + 1) → Bool) (Hnext : Realization net) :
    geForwardAlpha net genTime deadline pu pd obs k h seq Hnext =
      ∑ traj : Fin (h + 1) → Realization net,
        geTopoTransition net pu pd (traj (Fin.last h)) Hnext *
          geHmmPathWeight net genTime deadline pu pd (gePredEst net genTime deadline pu pd obs k)
            k (h + 1) seq traj := by
  induction h generalizing Hnext with
  | zero =>
    simp only [geForwardAlpha, geHmmPathWeight]
    symm
    refine ((Equiv.funUnique (Fin 1) (Realization net)).sum_comp
      (fun H₀ : Realization net ↦
        geTopoTransition net pu pd H₀ Hnext *
          (pktDeliveryMatch net genTime deadline k (seq 0) H₀ *
            gePredEst net genTime deadline pu pd obs k H₀))).trans ?_
    refine Finset.sum_congr rfl fun H₀ _ ↦ by ring
  | succ h ih =>
    simp only [geForwardAlpha]
    simp_rw [ih]
    symm
    have hcomp := (Fin.snocEquiv (fun _ : Fin (h + 2) ↦ Realization net)).symm.sum_comp
      (fun p : Realization net × (Fin (h + 1) → Realization net) ↦
        geTopoTransition net pu pd p.1 Hnext *
          (pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1))) p.1 *
            geTopoTransition net pu pd (p.2 (Fin.last h)) p.1 *
            geHmmPathWeight net genTime deadline pu pd
              (gePredEst net genTime deadline pu pd obs k) k (h + 1) (Fin.init seq) p.2))
    refine hcomp.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Hcurr _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun traj₀ _ ↦ by ring

/-- **Exact Bayesian prediction theorem for GEIHS**: the forward dynamic-programming recursion
`gePktPred` equals the exact HMM path-sum over all $2^{E H}$ topology trajectories
$\tilde{G}_0, \dots, \tilde{G}_{H-1}$. -/
theorem gePktPred_eq_hmm_path_sum (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    (k Hlen : ℕ) (seq : Fin Hlen → Bool) :
    gePktPred net genTime deadline pu pd obs k Hlen seq =
      ∑ traj : Fin Hlen → Realization net,
        geHmmPathWeight net genTime deadline pu pd (gePredEst net genTime deadline pu pd obs k)
          k Hlen seq traj := by
  rcases Hlen with _ | _ | h
  · simp [gePktPred, geHmmPathWeight]
  · simp only [gePktPred, geHmmPathWeight]
    symm
    exact (Equiv.funUnique (Fin 1) (Realization net)).sum_comp
      (fun H₀ : Realization net ↦
        pktDeliveryMatch net genTime deadline k (seq 0) H₀ *
          gePredEst net genTime deadline pu pd obs k H₀)
  · simp only [gePktPred]
    simp_rw [geForwardAlpha_eq_sum_hmmPath]
    symm
    have hcomp := (Fin.snocEquiv (fun _ : Fin (h + 2) ↦ Realization net)).symm.sum_comp
      (fun p : Realization net × (Fin (h + 1) → Realization net) ↦
        pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1))) p.1 *
          geTopoTransition net pu pd (p.2 (Fin.last h)) p.1 *
          geHmmPathWeight net genTime deadline pu pd
            (gePredEst net genTime deadline pu pd obs k) k (h + 1) (Fin.init seq) p.2)
    refine hcomp.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Hlast _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun traj₀ _ ↦ by ring

/-- Normalization of `geForwardAlpha`: summing over all binary sequences of length $h+1$ and
all terminal topology realizations $H_{h+1}$ yields $1$ whenever $\beta_{k|k-1}$ sums to $1$. -/
theorem geForwardAlpha_sum_eq_one (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k h : ℕ)
    (hβ : (∑ H : Realization net, gePredEst net genTime deadline pu pd obs k H) = 1) :
    (∑ seq : Fin (h + 1) → Bool, ∑ Hnext : Realization net,
      geForwardAlpha net genTime deadline pu pd obs k h seq Hnext) = 1 := by
  induction h with
  | zero =>
    simp only [geForwardAlpha]
    rw [Finset.sum_comm]
    have hswap :
        (∑ H₁ : Realization net, ∑ seq : Fin 1 → Bool, ∑ H₀ : Realization net,
            geTopoTransition net pu pd H₀ H₁ * pktDeliveryMatch net genTime deadline k (seq 0) H₀ *
              gePredEst net genTime deadline pu pd obs k H₀) =
          ∑ H₀ : Realization net,
            (∑ H₁ : Realization net, geTopoTransition net pu pd H₀ H₁) *
              (∑ seq : Fin 1 → Bool, pktDeliveryMatch net genTime deadline k (seq 0) H₀) *
              gePredEst net genTime deadline pu pd obs k H₀ := by
      calc
        _ = ∑ H₁ : Realization net, ∑ H₀ : Realization net,
              geTopoTransition net pu pd H₀ H₁ *
                (∑ seq : Fin 1 → Bool, pktDeliveryMatch net genTime deadline k (seq 0) H₀) *
                gePredEst net genTime deadline pu pd obs k H₀ := by
            refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun H₀ _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun H₀ _ ↦ ?_
            simp_rw [← Finset.sum_mul]
    rw [hswap]
    have hseq1 : ∀ H₀ : Realization net,
        (∑ seq : Fin 1 → Bool, pktDeliveryMatch net genTime deadline k (seq 0) H₀) = 1 := by
      intro H₀
      exact ((Equiv.funUnique (Fin 1) Bool).sum_comp
        (fun b : Bool ↦ pktDeliveryMatch net genTime deadline k b H₀)).trans
        (pktDeliveryMatch_sum_fintype_bool net genTime deadline k H₀)
    simp_rw [geTopoTransition_sum_eq_one, hseq1, one_mul]
    exact hβ
  | succ h ih =>
    simp only [geForwardAlpha]
    have hcomp := (Fin.snocEquiv (fun _ : Fin (h + 2) ↦ Bool)).symm.sum_comp
      (fun p : Bool × (Fin (h + 1) → Bool) ↦
        ∑ Hnext : Realization net, ∑ Hcurr : Realization net,
          geTopoTransition net pu pd Hcurr Hnext *
            pktDeliveryMatch net genTime deadline (k + h + 1) p.1 Hcurr *
            geForwardAlpha net genTime deadline pu pd obs k h p.2 Hcurr)
    refine hcomp.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstep :
        (∑ seq₀ : Fin (h + 1) → Bool, ∑ b : Bool, ∑ Hnext : Realization net,
            ∑ Hcurr : Realization net,
              geTopoTransition net pu pd Hcurr Hnext *
                pktDeliveryMatch net genTime deadline (k + h + 1) b Hcurr *
                geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hcurr) =
          ∑ seq₀ : Fin (h + 1) → Bool, ∑ Hcurr : Realization net,
            geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hcurr := by
      refine Finset.sum_congr rfl fun seq₀ _ ↦ ?_
      rw [Finset.sum_comm]
      calc
        _ = ∑ Hnext : Realization net, ∑ Hcurr : Realization net,
              geTopoTransition net pu pd Hcurr Hnext *
                (∑ b : Bool, pktDeliveryMatch net genTime deadline (k + h + 1) b Hcurr) *
                geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hcurr := by
            refine Finset.sum_congr rfl fun Hnext _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Hcurr _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ Hcurr : Realization net,
              (∑ Hnext : Realization net, geTopoTransition net pu pd Hcurr Hnext) *
                geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hcurr := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun Hcurr _ ↦ ?_
            simp_rw [pktDeliveryMatch_sum_fintype_bool, mul_one, ← Finset.sum_mul]
        _ = _ := by
            refine Finset.sum_congr rfl fun Hcurr _ ↦ ?_
            rw [geTopoTransition_sum_eq_one, one_mul]
    rw [hstep]
    exact ih

/-- Whenever $\beta_{k|k-1}$ is a valid probability distribution, the GEIHS multi-step packet
delivery prediction `gePktPred` is a valid probability distribution on `Fin Hlen → Bool`. -/
theorem isProbDist_gePktPred (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1)
    (obs : ℕ → Bool) (k Hlen : ℕ)
    (hβ : ProbabilityTheory.IsProbDist (gePredEst net genTime deadline pu pd obs k)) :
    ProbabilityTheory.IsProbDist (gePktPred net genTime deadline pu pd obs k Hlen) := by
  have hnonneg : ∀ seq : Fin Hlen → Bool,
      0 ≤ gePktPred net genTime deadline pu pd obs k Hlen seq := by
    intro seq
    rw [gePktPred_eq_hmm_path_sum]
    refine Finset.sum_nonneg fun traj _ ↦ ?_
    induction Hlen with
    | zero => simp [geHmmPathWeight]
    | succ m ihm =>
      rcases m with _ | m
      · exact mul_nonneg (pktDeliveryMatch_nonneg net genTime deadline k (seq 0) (traj 0))
          (hβ.nonneg (traj 0))
      · simp only [geHmmPathWeight]
        exact mul_nonneg (mul_nonneg
            (pktDeliveryMatch_nonneg net genTime deadline (k + m + 1) _ _)
            (geTopoTransition_nonneg net hpu0 hpu1 hpd0 hpd1 _ _))
          (ihm (Fin.init seq) (Fin.init traj) (Finset.mem_univ _))
  refine ⟨hnonneg, ?_⟩
  rcases Hlen with _ | _ | h
  · simp [gePktPred]
  · simp only [gePktPred]
    rw [Finset.sum_comm]
    have hseq1 : ∀ H₀ : Realization net,
        (∑ seq : Fin 1 → Bool, pktDeliveryMatch net genTime deadline k (seq 0) H₀) = 1 := by
      intro H₀
      exact ((Equiv.funUnique (Fin 1) Bool).sum_comp
        (fun b : Bool ↦ pktDeliveryMatch net genTime deadline k b H₀)).trans
        (pktDeliveryMatch_sum_fintype_bool net genTime deadline k H₀)
    simp_rw [← Finset.sum_mul, hseq1, one_mul]
    exact hβ.sum_eq_one
  · simp only [gePktPred]
    have hcomp := (Fin.snocEquiv (fun _ : Fin (h + 2) ↦ Bool)).symm.sum_comp
      (fun p : Bool × (Fin (h + 1) → Bool) ↦
        ∑ Hlast : Realization net,
          pktDeliveryMatch net genTime deadline (k + h + 1) p.1 Hlast *
            geForwardAlpha net genTime deadline pu pd obs k h p.2 Hlast)
    refine hcomp.trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hred :
        (∑ seq₀ : Fin (h + 1) → Bool, ∑ b : Bool, ∑ Hlast : Realization net,
            pktDeliveryMatch net genTime deadline (k + h + 1) b Hlast *
              geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hlast) =
          ∑ seq₀ : Fin (h + 1) → Bool, ∑ Hlast : Realization net,
            geForwardAlpha net genTime deadline pu pd obs k h seq₀ Hlast := by
      refine Finset.sum_congr rfl fun seq₀ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Hlast _ ↦ ?_
      simp_rw [← Finset.sum_mul, pktDeliveryMatch_sum_fintype_bool, one_mul]
    rw [hred]
    exact geForwardAlpha_sum_eq_one net genTime deadline pu pd obs k h hβ.sum_eq_one

private lemma geFilterEst_mul_prod_geInnovNorm (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k + 1, geInnovNorm net genTime deadline pu pd obs j ≠ 0)
    (H : Realization net) :
    geFilterEst net genTime deadline pu pd obs k H *
        (∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) =
      ∑ traj : Fin k → Realization net,
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
          0 (k + 1) (fun i ↦ obs i.1) (Fin.snoc traj H) := by
  induction k generalizing H with
  | zero =>
    have hZ0 : geInnovNorm net genTime deadline pu pd obs 0 ≠ 0 := hZ 0 (Nat.zero_lt_one)
    rw [Finset.prod_range_one, geFilterEst, div_mul_cancel₀ _ hZ0, gePredEst_zero]
    symm
    rw [Fintype.sum_unique]
    simp only [geHmmPathWeight, ← Fin.last_zero, Fin.snoc_last]
    rfl
  | succ k ih =>
    have hZk : ∀ j < k + 1, geInnovNorm net genTime deadline pu pd obs j ≠ 0 :=
      fun j hj ↦ hZ j (Nat.lt_succ_of_lt hj)
    have hZstep : geInnovNorm net genTime deadline pu pd obs (k + 1) ≠ 0 :=
      hZ (k + 1) (Nat.lt_succ_self (k + 1))
    rw [Finset.prod_range_succ, ← mul_assoc, geFilterEst,
      mul_comm (_ / _) (∏ j ∈ Finset.range (k + 1), _), mul_assoc,
      div_mul_cancel₀ _ hZstep, mul_comm (∏ j ∈ Finset.range (k + 1), _)]
    rw [gePredEst_succ_eq_sum_filter, Finset.mul_sum, Finset.sum_mul]
    have hstep :
        (∑ H' : Realization net,
            pktDeliveryMatch net genTime deadline (k + 1) (obs (k + 1)) H *
              (geTopoTransition net pu pd H' H *
                geFilterEst net genTime deadline pu pd obs k H') *
              ∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) =
          ∑ H' : Realization net, ∑ traj₀ : Fin k → Realization net,
            pktDeliveryMatch net genTime deadline (k + 1) (obs (k + 1)) H *
              geTopoTransition net pu pd H' H *
              geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
                0 (k + 1) (fun i ↦ obs i.1) (Fin.snoc traj₀ H') := by
      refine Finset.sum_congr rfl fun H' _ ↦ ?_
      have hmul :
          pktDeliveryMatch net genTime deadline (k + 1) (obs (k + 1)) H *
              (geTopoTransition net pu pd H' H *
                geFilterEst net genTime deadline pu pd obs k H') *
              (∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) =
            (pktDeliveryMatch net genTime deadline (k + 1) (obs (k + 1)) H *
              geTopoTransition net pu pd H' H) *
              (geFilterEst net genTime deadline pu pd obs k H' *
                ∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) := by
        ring
      rw [hmul, ih hZk H', Finset.mul_sum]
    rw [hstep, ← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Realization net)).sum_comp
      (fun traj : Fin (k + 1) → Realization net ↦
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
          0 (k + 2) (fun i ↦ obs i.1) (Fin.snoc traj H))]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun H' _ ↦ Finset.sum_congr rfl fun traj₀ _ ↦ ?_
    simp only [geHmmPathWeight, Nat.zero_add, Fin.val_last, Fin.snoc_last, Fin.snoc_castSucc,
      Fin.init_snoc]
    rfl

private lemma gePredEst_succ_mul_prod_geInnovNorm (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k + 1, geInnovNorm net genTime deadline pu pd obs j ≠ 0)
    (H : Realization net) :
    gePredEst net genTime deadline pu pd obs (k + 1) H *
        (∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) =
      ∑ traj : Fin (k + 1) → Realization net,
        geTopoTransition net pu pd (traj (Fin.last k)) H *
          geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
            0 (k + 1) (fun i ↦ obs i.1) traj := by
  rw [gePredEst_succ_eq_sum_filter, Finset.sum_mul]
  have hstep :
      (∑ H' : Realization net,
          geTopoTransition net pu pd H' H *
            geFilterEst net genTime deadline pu pd obs k H' *
            ∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j) =
        ∑ H' : Realization net, ∑ traj₀ : Fin k → Realization net,
          geTopoTransition net pu pd H' H *
            geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
              0 (k + 1) (fun i ↦ obs i.1) (Fin.snoc traj₀ H') := by
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    rw [mul_assoc, geFilterEst_mul_prod_geInnovNorm net genTime deadline pu pd obs k hZ H',
      Finset.mul_sum]
  rw [hstep, ← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Realization net)).sum_comp
    (fun traj : Fin (k + 1) → Realization net ↦
      geTopoTransition net pu pd (traj (Fin.last k)) H *
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
          0 (k + 1) (fun i ↦ obs i.1) traj)]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last]
  rw [Fintype.sum_prod_type]

/-- The marginal likelihood of the observed past packet delivery sequence $\mathcal{V}_0^{k-1}$
summed over all $2^{E k}$ topology trajectories equals the product of the recursive GEIHS
innovation normalization constants $\prod_{j < k} Z_j$. -/
theorem sum_geHmmPathWeight_eq_prod_geInnovNorm (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k, geInnovNorm net genTime deadline pu pd obs j ≠ 0) :
    (∑ traj : Fin k → Realization net,
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
          0 k (fun i ↦ obs i.1) traj) =
      ∏ j ∈ Finset.range k, geInnovNorm net genTime deadline pu pd obs j := by
  cases k with
  | zero =>
    rw [Finset.prod_range_zero, Fintype.sum_unique]
    rfl
  | succ k =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Realization net)).sum_comp
      (fun traj : Fin (k + 1) → Realization net ↦
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
          0 (k + 1) (fun i ↦ obs i.1) traj)]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type]
    have hsum :
        (∑ H : Realization net, ∑ traj₀ : Fin k → Realization net,
            geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
              0 (k + 1) (fun i ↦ obs i.1) (Fin.snoc traj₀ H)) =
          (∑ H : Realization net, geFilterEst net genTime deadline pu pd obs k H) *
            ∏ j ∈ Finset.range (k + 1), geInnovNorm net genTime deadline pu pd obs j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun H _ ↦
        (geFilterEst_mul_prod_geInnovNorm net genTime deadline pu pd obs k hZ H).symm
    rw [hsum]
    have hfilt : (∑ H : Realization net, geFilterEst net genTime deadline pu pd obs k H) = 1 := by
      simp_rw [geFilterEst, ← Finset.sum_div]
      exact div_self (hZ k (Nat.lt_succ_self k))
    rw [hfilt, one_mul]

/-- **GEIHS Bayesian Filtering Posterior Identity**: whenever all innovation constants
$Z_0, \dots, Z_k$ are positive, the filtered state estimate $\beta_{k|k}(H)$
(`\eqref{eq:ge_net_est_innov}`) equals the exact HMM posterior probability
$\Pr(G^{(k)} = H \mid \mathcal{V}_0^k)$ obtained by normalizing the trajectory sum over paths
ending at $H$. -/
theorem geFilterEst_eq_hmm_posterior (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k + 1, 0 < geInnovNorm net genTime deadline pu pd obs j)
    (H : Realization net) :
    geFilterEst net genTime deadline pu pd obs k H =
      (∑ traj : Fin k → Realization net,
          geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
            0 (k + 1) (fun i ↦ obs i.1) (Fin.snoc traj H)) /
        ∑ traj : Fin (k + 1) → Realization net,
          geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
            0 (k + 1) (fun i ↦ obs i.1) traj := by
  have hZne : ∀ j < k + 1, geInnovNorm net genTime deadline pu pd obs j ≠ 0 :=
    fun j hj ↦ ne_of_gt (hZ j hj)
  rw [sum_geHmmPathWeight_eq_prod_geInnovNorm net genTime deadline pu pd obs (k + 1) hZne]
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hZne j (Finset.mem_range.mp hj))]
  exact geFilterEst_mul_prod_geInnovNorm net genTime deadline pu pd obs k hZne H

/-- **GEIHS Bayesian Prediction Posterior Identity**: whenever all innovation constants
$Z_0, \dots, Z_k$ are positive, the one-step-ahead predicted state estimate $\beta_{k+1|k}(H)$
(`\eqref{eq:ge_net_est_pred}`) equals the exact HMM posterior probability
$\Pr(G^{(k+1)} = H \mid \mathcal{V}_0^k)$ obtained by marginalizing over all $2^{E(k+1)}$ past
topology trajectories weighted by $\Gamma(H; G^{(k)})$. -/
theorem gePredEst_eq_hmm_posterior (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k + 1, 0 < geInnovNorm net genTime deadline pu pd obs j)
    (H : Realization net) :
    gePredEst net genTime deadline pu pd obs (k + 1) H =
      (∑ traj : Fin (k + 1) → Realization net,
          geTopoTransition net pu pd (traj (Fin.last k)) H *
            geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
              0 (k + 1) (fun i ↦ obs i.1) traj) /
        ∑ traj : Fin (k + 1) → Realization net,
          geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd)
            0 (k + 1) (fun i ↦ obs i.1) traj := by
  have hZne : ∀ j < k + 1, geInnovNorm net genTime deadline pu pd obs j ≠ 0 :=
    fun j hj ↦ ne_of_gt (hZ j hj)
  rw [sum_geHmmPathWeight_eq_prod_geInnovNorm net genTime deadline pu pd obs (k + 1) hZne]
  rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hZne j (Finset.mem_range.mp hj))]
  exact gePredEst_succ_mul_prod_geInnovNorm net genTime deadline pu pd obs k hZne H

end GEIHSEstimator

/-! ### Computational Complexity of SIHS and GEIHS -/

section EstimatorComplexity

/-- Operation count for SIHS network estimator initialization (`\eqref{eq:sl_init_net_est}`):
evaluating $\beta_0(\tilde{G})$ across all $2^E$ realizations takes $E \cdot 2^E$ operations. -/
def sihsInitOps (E : ℕ) : ℕ :=
  E * 2 ^ E

/-- Operation count for one SIHS network estimator and $H$-step packet predictor update step
(`\eqref{eq:sl_pkt_pred_update}`–`\eqref{eq:sl_net_est_update}`) with deadline bound $D$. -/
def sihsUpdateOps (D H E : ℕ) : ℕ :=
  D * 2 ^ H * 2 ^ E + D * 2 ^ E + D * 2 ^ H * 2 ^ E

/-- Operation count for GEIHS network estimator initialization (`\eqref{eq:ge_topo_evolve}`,
`\eqref{eq:ge_init_net_est}`): computing $\Gamma$ ($E \cdot 2^{2E}$) and $\beta_{0|-1}$
($E \cdot 2^E$). -/
def geihsInitOps (E : ℕ) : ℕ :=
  E * 2 ^ (2 * E) + E * 2 ^ E

/-- Operation count for one GEIHS network estimator and $H$-step packet predictor update step
(`\eqref{eq:ge_pkt_pred_update}`–`\eqref{eq:ge_net_est_innov}`) with deadline bound $D$. -/
def geihsUpdateOps (D H E : ℕ) : ℕ :=
  (D * H * 2 ^ E + 2 ^ H * (2 ^ E + 2 ^ (2 * E))) + 2 ^ (2 * E) + D * 2 ^ E +
    (D * 2 ^ E + 2 ^ H * 2 ^ E)

/-- Exact bound `sihsUpdateOps D H E ≤ 3 * D * 2^H * 2^E`. -/
theorem sihsUpdateOps_le (D H E : ℕ) :
    sihsUpdateOps D H E ≤ 3 * (D * 2 ^ H * 2 ^ E) := by
  have h1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have h2 : D * 2 ^ E ≤ D * 2 ^ H * 2 ^ E := by
    calc D * 2 ^ E = D * 1 * 2 ^ E := by ring
      _ ≤ D * 2 ^ H * 2 ^ E := by gcongr
  dsimp only [sihsUpdateOps]
  linarith

/-- Exact bound `geihsInitOps E ≤ 2 * (E * 2^(2 * E))`. -/
theorem geihsInitOps_le (E : ℕ) :
    geihsInitOps E ≤ 2 * (E * 2 ^ (2 * E)) := by
  have hpow : 2 ^ E ≤ 2 ^ (2 * E) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : E * 2 ^ E ≤ E * 2 ^ (2 * E) := Nat.mul_le_mul_left E hpow
  dsimp only [geihsInitOps]
  linarith

/-- Exact bound `geihsUpdateOps D H E ≤ (3 * D + 2) * 2^H * 2^E + 3 * (2^H * 2^(2 * E))`. -/
theorem geihsUpdateOps_le (D H E : ℕ) :
    geihsUpdateOps D H E ≤ (3 * D + 2) * (2 ^ H * 2 ^ E) + 3 * (2 ^ H * 2 ^ (2 * E)) := by
  have hH : H ≤ 2 ^ H := le_of_lt Nat.lt_two_pow_self
  have h1H : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hDH : D * H * 2 ^ E ≤ D * (2 ^ H * 2 ^ E) := by
    calc D * H * 2 ^ E = D * (H * 2 ^ E) := by ring
      _ ≤ D * (2 ^ H * 2 ^ E) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hH)
  have hDE : D * 2 ^ E ≤ D * (2 ^ H * 2 ^ E) := by
    calc D * 2 ^ E = D * (1 * 2 ^ E) := by ring
      _ ≤ D * (2 ^ H * 2 ^ E) := Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ h1H)
  have h2E : 2 ^ (2 * E) ≤ 2 ^ H * 2 ^ (2 * E) := by
    calc 2 ^ (2 * E) = 1 * 2 ^ (2 * E) := by ring
      _ ≤ 2 ^ H * 2 ^ (2 * E) := Nat.mul_le_mul_right _ h1H
  dsimp only [geihsUpdateOps]
  have hid1 :
      (D * H * 2 ^ E + 2 ^ H * (2 ^ E + 2 ^ (2 * E))) + 2 ^ (2 * E) + D * 2 ^ E +
        (D * 2 ^ E + 2 ^ H * 2 ^ E) =
      D * H * 2 ^ E + 2 * (D * 2 ^ E) + 2 * (2 ^ H * 2 ^ E) + 2 ^ (2 * E) +
        2 ^ H * 2 ^ (2 * E) := by ring
  have hid2 :
      (3 * D + 2) * (2 ^ H * 2 ^ E) + 3 * (2 ^ H * 2 ^ (2 * E)) =
      3 * (D * (2 ^ H * 2 ^ E)) + 2 * (2 ^ H * 2 ^ E) + 3 * (2 ^ H * 2 ^ (2 * E)) := by ring
  omega

/-- **Property 1 (SIHS initialization complexity)**: `sihsInitOps E = O(E * 2^E)`. -/
theorem isBigO_sihsInitOps :
    (fun E : ℕ ↦ (sihsInitOps E : ℝ)) =O[Filter.atTop] (fun E : ℕ ↦ (E : ℝ) * (2 : ℝ) ^ E) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun E ↦ ?_)
  simp [sihsInitOps]

/-- **Property 1 (SIHS update complexity for fixed deadline $D$)**:
`sihsUpdateOps D H E = O(2^(H + E))` along `(H, E) → atTop ×ˢ atTop`. -/
theorem isBigO_sihsUpdateOps_fixed_D (D : ℕ) :
    (fun p : ℕ × ℕ ↦ (sihsUpdateOps D p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ p.1 * (2 : ℝ) ^ p.2) := by
  refine Asymptotics.IsBigO.of_bound (3 * (D : ℝ)) (Filter.Eventually.of_forall fun ⟨H, E⟩ ↦ ?_)
  have hle : (sihsUpdateOps D H E : ℝ) ≤ 3 * (D : ℝ) * ((2 : ℝ) ^ H * (2 : ℝ) ^ E) := by
    have hnat : (sihsUpdateOps D H E : ℝ) ≤ (3 * (D * 2 ^ H * 2 ^ E) : ℕ) :=
      Nat.cast_le.mpr (sihsUpdateOps_le D H E)
    push_cast at hnat
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))]
  exact hle

/-- **Property 1 (GEIHS initialization complexity)**: `geihsInitOps E = O(E * 2^(2 * E))`. -/
theorem isBigO_geihsInitOps :
    (fun E : ℕ ↦ (geihsInitOps E : ℝ)) =O[Filter.atTop]
      (fun E : ℕ ↦ (E : ℝ) * (2 : ℝ) ^ (2 * E)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun E ↦ ?_)
  have hle : (geihsInitOps E : ℝ) ≤ 2 * ((E : ℝ) * (2 : ℝ) ^ (2 * E)) := by
    have hnat : (geihsInitOps E : ℝ) ≤ (2 * (E * 2 ^ (2 * E)) : ℕ) :=
      Nat.cast_le.mpr (geihsInitOps_le E)
    push_cast at hnat
    linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))]
  exact hle

/-- **Property 1 (GEIHS update complexity for fixed deadline $D$)**:
`geihsUpdateOps D H E = O(2^H * 2^(2 * E))` along `(H, E) → atTop ×ˢ atTop`. -/
theorem isBigO_geihsUpdateOps_fixed_D (D : ℕ) :
    (fun p : ℕ × ℕ ↦ (geihsUpdateOps D p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ p.1 * (2 : ℝ) ^ (2 * p.2)) := by
  refine Asymptotics.IsBigO.of_bound ((3 * (D : ℝ) + 2) + 3)
    (Filter.Eventually.of_forall fun ⟨H, E⟩ ↦ ?_)
  have hle1 : (geihsUpdateOps D H E : ℝ) ≤
      (3 * (D : ℝ) + 2) * ((2 : ℝ) ^ H * (2 : ℝ) ^ E) + 3 * ((2 : ℝ) ^ H * (2 : ℝ) ^ (2 * E)) := by
    have hnat : (geihsUpdateOps D H E : ℝ) ≤
        ((3 * D + 2) * (2 ^ H * 2 ^ E) + 3 * (2 ^ H * 2 ^ (2 * E)) : ℕ) :=
      Nat.cast_le.mpr (geihsUpdateOps_le D H E)
    push_cast at hnat
    linarith
  have hpow : (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * E) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul : (2 : ℝ) ^ H * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ H * (2 : ℝ) ^ (2 * E) :=
    mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num) _)
  have hcoeff : 0 ≤ 3 * (D : ℝ) + 2 := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))]
  nlinarith

/-- Per-step operation count summed over the GEIHS $\alpha_{h|k-1}$ forward recursion for
$h = 1, \dots, H - 1$ (`\eqref{eq:ge_init_pkt_k_pred}`, `\eqref{eq:ge_pkt_k_pred}`). -/
def geihsAlphaLoopOps (D H E : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc 1 (H - 1), (D * 2 ^ E + 2 ^ E * 2 ^ h + 2 ^ (2 * E) * 2 ^ h)

/-- Full GEIHS update-step operation count retaining the explicit $\alpha_{h|k-1}$ loop sum
for $h = 1, \dots, H - 1$ together with the $\beta_{k|k-1}$, $\beta_{k-1|k-1}$, and
$f_{\vect{\nu}_k^{k+H-1}}$ costs. -/
def geihsUpdateLoopOps (D H E : ℕ) : ℕ :=
  geihsAlphaLoopOps D H E + 2 ^ (2 * E) + D * 2 ^ E + (D * 2 ^ E + 2 ^ H * 2 ^ E)

private lemma sum_Icc_two_pow_le (H : ℕ) :
    (∑ h ∈ Finset.Icc 1 (H - 1), 2 ^ h) ≤ 2 ^ H := by
  induction H with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega

/-- Exact geometric-sum bound for the GEIHS $\alpha_{h|k-1}$ loop
(`Property 1`): summing $D 2^E + 2^E 2^h + 2^{2E} 2^h$ over $h = 1, \dots, H - 1$ is bounded by
$D H 2^E + 2^H (2^E + 2^{2E})$. -/
theorem geihsAlphaLoopOps_le (D H E : ℕ) :
    geihsAlphaLoopOps D H E ≤ D * H * 2 ^ E + 2 ^ H * (2 ^ E + 2 ^ (2 * E)) := by
  dsimp only [geihsAlphaLoopOps]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  have hcard : (Finset.Icc 1 (H - 1)).card ≤ H := by
    rw [Nat.card_Icc]
    omega
  have h1 : (Finset.Icc 1 (H - 1)).card * (D * 2 ^ E) ≤ D * H * 2 ^ E := by
    calc (Finset.Icc 1 (H - 1)).card * (D * 2 ^ E)
        ≤ H * (D * 2 ^ E) := Nat.mul_le_mul_right _ hcard
      _ = D * H * 2 ^ E := by ring
  have hgeom : (∑ h ∈ Finset.Icc 1 (H - 1), 2 ^ h) ≤ 2 ^ H := sum_Icc_two_pow_le H
  have h2 : 2 ^ E * (∑ h ∈ Finset.Icc 1 (H - 1), 2 ^ h) ≤ 2 ^ E * 2 ^ H :=
    Nat.mul_le_mul_left _ hgeom
  have h3 : 2 ^ (2 * E) * (∑ h ∈ Finset.Icc 1 (H - 1), 2 ^ h) ≤ 2 ^ (2 * E) * 2 ^ H :=
    Nat.mul_le_mul_left _ hgeom
  have hid : 2 ^ H * (2 ^ E + 2 ^ (2 * E)) = 2 ^ E * 2 ^ H + 2 ^ (2 * E) * 2 ^ H := by ring
  omega

/-- Exact bound relating the explicit loop operation count `geihsUpdateLoopOps` to the closed-form
upper bound `geihsUpdateOps`. -/
theorem geihsUpdateLoopOps_le (D H E : ℕ) :
    geihsUpdateLoopOps D H E ≤ geihsUpdateOps D H E := by
  have h := geihsAlphaLoopOps_le D H E
  dsimp only [geihsUpdateLoopOps, geihsUpdateOps]
  omega

/-- **Property 1 (GEIHS update complexity with explicit $\alpha$-loop sum for fixed deadline $D$)**:
`geihsUpdateLoopOps D H E = O(2^H * 2^(2 * E))` along `(H, E) → atTop ×ˢ atTop`. -/
theorem isBigO_geihsUpdateLoopOps_fixed_D (D : ℕ) :
    (fun p : ℕ × ℕ ↦ (geihsUpdateLoopOps D p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (2 : ℝ) ^ p.1 * (2 : ℝ) ^ (2 * p.2)) := by
  refine Asymptotics.IsBigO.trans ?_ (isBigO_geihsUpdateOps_fixed_D D)
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ⟨H, E⟩ ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (geihsUpdateLoopOps_le D H E)

end EstimatorComplexity

end Papers.arxiv_1103_5405
