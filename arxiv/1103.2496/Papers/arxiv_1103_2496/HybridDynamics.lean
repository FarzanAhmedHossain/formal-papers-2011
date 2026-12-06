module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanyan Zhu, Hamidou Tembine, Tamer Basar,
   "Evolutionary Games for Multiple Access Control", arXiv:1103.2496 (v1),
   https://arxiv.org/abs/1103.2496. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1103_2496.HybridMultipleAccess

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Generalized Smith, G-Function, and Hybrid Multiple Access Evolutionary Dynamics

This module formalizes Sections 3.3 and 3.4 of Quanyan Zhu, Hamidou Tembine, and Tamer Başar,
*Evolutionary Games for Multiple Access Control* (`arXiv:1103.2496v1`): generalized Smith dynamics
for receiver weight learning, Lyapunov stationarity and equivalence between Smith rest points and
channel-selection Nash equilibria, $G$-function rate dynamics, combined two-timescale hybrid
evolutionary dynamics and interior rest-point characterization, and the two-user three-receiver
communication system.

## Main declarations

* `receiverSwitchWeight`, `constrainedReceiverSwitchWeight`, `receiverSmithVectorField`,
  `receiverSmithLyapunovSum`: Generalized Smith switching weights, vector field, and Lyapunov sum.
* `prop_nash_is_smith_restPoint`, `prop_smith_restPoint_is_nash`,
  `receiverSmithVectorField_eq_zero_iff`, `smith_restPoint_iff_isNashEquilibriumOn`,
  `counterexample_predetermined_nash_not_smith_restPoint`,
  `counterexample_predetermined_nash_not_smith_restPoint_awgn`,
  `counterexample_smith_restPoint_not_hybridConstrainedNash`,
  `counterexample_smith_restPoint_not_hybridConstrainedNash_awgn`: Equivalence between rest points
  of generalized Smith dynamics and simplex Nash equilibria (`GameTheory.IsNashEquilibriumOn`) for
  predetermined per-receiver payoffs, contrasted with coupled capacity constraints and endogenous
  effective-rate splitting in $\overline{\Xi}$.
* `fitnessGenFunction`, `gFunctionVectorField`, `rateFromBeta`, `hybridEvoDynamics`,
  `prop_interior_hybrid_restPoint`, `hybridEvoDynamics_eq_zero_iff_of_pos`: $G$-function dynamics,
  combined hybrid dynamics, and interior rest-point sum-capacity saturation.
* `twoUserThreeRxGain`, `twoUserThreeRxPower`, `twoUserThreeRxNoise`, `twoUserThreeRxInitP`,
  `twoUserThreeRxInitAlpha`, `twoUserThreeRxInit_mem_hybridFeasibleSet`,
  `twoUserThreeRxPredeterminedAlpha_notMem_hybridRateFeasibleSet`,
  `twoUserThreeRxReportedEqAlpha_notMem_hybridRateFeasibleSet`: Two-user three-receiver
  system parameters, verified initial feasibility, and capacity infeasibility of the reported rates.

## Source correspondence

* Section 3.3 (lines 895–985 of `ISDG2010v3.tex`, `arXiv:1103.2496v1`):
  `receiverSwitchWeight`, `constrainedReceiverSwitchWeight`, `receiverSmithVectorField`,
  `receiverSmithLyapunovSum`, `prop_nash_is_smith_restPoint`, `prop_smith_restPoint_is_nash`,
  `receiverSmithVectorField_eq_zero_iff`, `smith_restPoint_iff_isNashEquilibriumOn`,
  `counterexample_predetermined_nash_not_smith_restPoint`,
  `counterexample_predetermined_nash_not_smith_restPoint_awgn`,
  `counterexample_smith_restPoint_not_hybridConstrainedNash`,
  `counterexample_smith_restPoint_not_hybridConstrainedNash_awgn`, `fitnessGenFunction`,
  `gFunctionVectorField`, `rateFromBeta`, `hybridEvoDynamics`, `prop_interior_hybrid_restPoint`,
  `hybridEvoDynamics_eq_zero_iff_of_pos`.
* Section 3.4 (lines 988–1055): `twoUserThreeRxGain`, `twoUserThreeRxPower`,
  `twoUserThreeRxNoise`, `twoUserThreeRxPredeterminedAlpha`, `twoUserThreeRxInitP`,
  `twoUserThreeRxInitAlpha`, `twoUserThreeRxMuBar`, `twoUserThreeRxEqP1`, `twoUserThreeRxEqP2`,
  `twoUserThreeRxReportedEqAlpha`, `twoUserThreeRxInitP_mem_channelSimplexProfileSet`,
  `twoUserThreeRxEqP_mem_channelSimplexProfileSet`,
  `twoUserThreeRxInit_mem_hybridFeasibleSet`,
  `nonempty_twoUserThreeRx_hybridFeasibleSet`,
  `isCompact_twoUserThreeRx_boundedHybridFeasibleSet`,
  `twoUserThreeRxPredeterminedAlpha_notMem_hybridRateFeasibleSet`,
  `twoUserThreeRxReportedEqAlpha_notMem_hybridRateFeasibleSet`.

## Formalization Notes

* In Proposition 7 (lines 927–938), any simplex Nash equilibrium for predetermined per-receiver
  payoffs $u_{ij}$ is a rest point of `receiverSmithVectorField` (`prop_nash_is_smith_restPoint`).
  However, under the coupled receiver capacity constraints `hybridFeasibleSet C` of $\overline{\Xi}$
  with endogenous payoffs $u_{ij}(\alpha, \mathbf{P}) = g_i(\alpha_i p_{ij})$ and strictly
  increasing $g_i$, a predetermined-rate Nash equilibrium on the coupled slice
  $\{\mathbf{P}' \mid (\alpha, \mathbf{P}') \in \mathcal{F}\}$ need not be a rest point of
  either `receiverSmithVectorField` or the `constrainedReceiverSwitchWeight` dynamics because
  capacity constraints block switching to a higher-rate receiver
  (`counterexample_predetermined_nash_not_smith_restPoint`,
  `counterexample_predetermined_nash_not_smith_restPoint_awgn`).
* In Proposition 8 (lines 941–946), Nash stationarity of generalized Smith dynamics holds for the
  channel-selection game with predetermined per-receiver payoffs $u_{ij}$
  (`prop_smith_restPoint_is_nash`, `smith_restPoint_iff_isNashEquilibriumOn`). When realized
  receiver payoffs vary endogenously with splitting weights via
  $u_{ij}(\alpha, \mathbf{P}) = g_i(\alpha_i p_{ij})$ in $\overline{\Xi}$, equal splitting across
  identical receivers can be a rest point of `receiverSmithVectorField` (and of the
  `constrainedReceiverSwitchWeight` dynamics) without being an `IsHybridConstrainedNash`
  equilibrium (`counterexample_smith_restPoint_not_hybridConstrainedNash`,
  `counterexample_smith_restPoint_not_hybridConstrainedNash_awgn`).
* In Section 3.3.3 (line 982), the second conclusion writes $\chi(\sum_{j=1}^N \beta^*_{ij},
  \mathbf{P}^*) = 0$ summing $j$ up to $N$; the sum is over receivers $j \in \mathcal{J}$ as in
  Eq. (22) ($\alpha_i(t) = \sum_{j \in \mathcal{J}} \beta_{ij}(t)$, line 977),
  formalized via `rateFromBeta`.
* In Section 3.4 (lines 999 and 1012), the predetermined rate vector $\alpha = [10, 20]^T$ and
  reported equilibrium $\alpha = [15.87, 23.19]^T$ (while Figure 11 plots $\alpha_1 \approx 32.9$)
  both exceed $\sum_{j=1}^3 C_{j,\{i\}} = \log(11 \cdot 21 \cdot 31) \approx 8.88$ and therefore
  lie outside `hybridRateFeasibleSet`
  (`twoUserThreeRxPredeterminedAlpha_notMem_hybridRateFeasibleSet`,
  `twoUserThreeRxReportedEqAlpha_notMem_hybridRateFeasibleSet`).
-/

public section

namespace Papers.arxiv_1103_2496

/-! ### Section 3.3: Multiple Access Evolutionary Games -/

section EvolutionaryGames

variable {ι κ : Type*}

/-- Receiver switching weight $\eta^i_{jj'} = \max(0, u_{ij'} - u_{ij})^\theta$ from receiver $j$ to
receiver $j'$ for user $i$ with exponent $\theta$. -/
noncomputable def receiverSwitchWeight (θ : ℝ) (u : ι → κ → ℝ) (i : ι) (j j' : κ) : ℝ :=
  (max 0 (u i j' - u i j)) ^ θ
theorem receiverSwitchWeight_def (θ : ℝ) (u : ι → κ → ℝ) (i : ι) (j j' : κ) :
    receiverSwitchWeight θ u i j j' = (max 0 (u i j' - u i j)) ^ θ := by rfl
@[grind =] theorem receiverSwitchWeight_apply (θ : ℝ) (u : ι → κ → ℝ) (i : ι) (j j' : κ) :
    receiverSwitchWeight θ u i j j' = (max 0 (u i j' - u i j)) ^ θ := by rfl

/-- Non-negativity of `receiverSwitchWeight`. -/
theorem receiverSwitchWeight_nonneg (θ : ℝ) (u : ι → κ → ℝ) (i : ι) (j j' : κ) :
    0 ≤ receiverSwitchWeight θ u i j j' := Real.rpow_nonneg (le_max_left 0 _) θ

/-- For $\theta > 0$, the switching weight $\eta^i_{jj'}$ vanishes if and only if
$u_{ij'} \le u_{ij}$. -/
theorem receiverSwitchWeight_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {u : ι → κ → ℝ}
    {i : ι} {j j' : κ} : receiverSwitchWeight θ u i j j' = 0 ↔ u i j' ≤ u i j := by
  rw [receiverSwitchWeight_def, Real.rpow_eq_zero (le_max_left 0 _) hθ.ne',
    max_eq_left_iff, sub_nonpos]

/-- For $\theta > 0$, the switching weight $\eta^i_{jj'}$ is strictly positive if and only if
$u_{ij} < u_{ij'}$. -/
theorem receiverSwitchWeight_pos_iff {θ : ℝ} (hθ : 0 < θ) {u : ι → κ → ℝ}
    {i : ι} {j j' : κ} : 0 < receiverSwitchWeight θ u i j j' ↔ u i j < u i j' := by
  rw [← not_iff_not, not_lt, not_lt]
  exact ⟨fun hle ↦ (receiverSwitchWeight_eq_zero_iff hθ).mp
    (le_antisymm hle (receiverSwitchWeight_nonneg θ u i j j')),
    fun hle ↦ ((receiverSwitchWeight_eq_zero_iff hθ).mpr hle).le⟩

/-- Capacity-constrained receiver switching weight $\eta^i_{jj'}(\alpha, \mathbf{P})$ equal to
$\max(0, g_i(\alpha_i p_{ij'}) - g_i(\alpha_i p_{ij}))^\theta$ on $\mathcal{F}$ and $0$ else. -/
noncomputable def constrainedReceiverSwitchWeight [Fintype κ] (C : κ → Finset ι → ℝ)
    (θ : ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j j' : κ) : ℝ := by
  classical
  exact if (α, P) ∈ hybridFeasibleSet C then (max 0 (g i (α i * P i j') - g i (α i * P i j))) ^ θ
  else 0
theorem constrainedReceiverSwitchWeight_def [Fintype κ] (C : κ → Finset ι → ℝ)
    (θ : ℝ) (g : ι → ℝ → ℝ) (α : ι → ℝ) (P : ι → κ → ℝ) (i : ι) (j j' : κ) :
    constrainedReceiverSwitchWeight C θ g α P i j j' = by
      classical
      exact if (α, P) ∈ hybridFeasibleSet C then
        (max 0 (g i (α i * P i j') - g i (α i * P i j))) ^ θ else 0 := by rfl

/-- Evaluation of `constrainedReceiverSwitchWeight` on a feasible profile
$(\alpha, \mathbf{P}) \in \mathcal{F}$. -/
theorem constrainedReceiverSwitchWeight_of_mem [Fintype κ] {C : κ → Finset ι → ℝ} {θ : ℝ}
    {g : ι → ℝ → ℝ} {α : ι → ℝ} {P : ι → κ → ℝ} (hq : (α, P) ∈ hybridFeasibleSet C) (i : ι)
    (j j' : κ) : constrainedReceiverSwitchWeight C θ g α P i j j' =
      (max 0 (g i (α i * P i j') - g i (α i * P i j))) ^ θ := by
  simp [constrainedReceiverSwitchWeight_def, hq]

/-- Evaluation of `constrainedReceiverSwitchWeight` outside the feasible region $\mathcal{F}$. -/
theorem constrainedReceiverSwitchWeight_of_notMem [Fintype κ] {C : κ → Finset ι → ℝ} {θ : ℝ}
    {g : ι → ℝ → ℝ} {α : ι → ℝ} {P : ι → κ → ℝ} (hq : (α, P) ∉ hybridFeasibleSet C) (i : ι)
    (j j' : κ) : constrainedReceiverSwitchWeight C θ g α P i j j' = 0 := by
  simp [constrainedReceiverSwitchWeight_def, hq]

/-- Generalized Smith dynamics vector field
$\chi_{ij} = \sum_{j' \in \kappa} p_{ij'} \eta^i_{j'j} - p_{ij} \sum_{j' \in \kappa} \eta^i_{jj'}$
for user $i$ on receiver $j$. -/
noncomputable def receiverSmithVectorField [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  (∑ j' : κ, P i j' * receiverSwitchWeight θ u i j' j) -
    P i j * ∑ j' : κ, receiverSwitchWeight θ u i j j'
theorem receiverSmithVectorField_def [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) (j : κ) : receiverSmithVectorField θ u P i j =
      (∑ j' : κ, P i j' * receiverSwitchWeight θ u i j' j) -
        P i j * ∑ j' : κ, receiverSwitchWeight θ u i j j' := by rfl
@[grind =] theorem receiverSmithVectorField_apply [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) (j : κ) : receiverSmithVectorField θ u P i j =
      (∑ j' : κ, P i j' * receiverSwitchWeight θ u i j' j) -
        P i j * ∑ j' : κ, receiverSwitchWeight θ u i j j' := by rfl

/-- Simplex tangent invariance of generalized Smith dynamics: for every user $i$,
$\sum_{j \in \kappa} \chi_{ij} = 0$. -/
theorem sum_receiverSmithVectorField_eq_zero [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) : ∑ j : κ, receiverSmithVectorField θ u P i j = 0 := by
  simp only [receiverSmithVectorField_def, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, sub_self]

/-- Lyapunov inner product $d_i = \sum_{j \in \kappa} \chi_{ij} u_{ij}$ along the generalized Smith
dynamics for user $i$. -/
noncomputable def receiverSmithLyapunovSum [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) : ℝ := ∑ j : κ, receiverSmithVectorField θ u P i j * u i j
theorem receiverSmithLyapunovSum_def [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) :
    receiverSmithLyapunovSum θ u P i = ∑ j : κ, receiverSmithVectorField θ u P i j * u i j := by rfl
@[grind =] theorem receiverSmithLyapunovSum_apply [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) :
    receiverSmithLyapunovSum θ u P i = ∑ j : κ, receiverSmithVectorField θ u P i j * u i j := by rfl

/-- Algebraic rearrangement of the Lyapunov inner product:
$d_i = \sum_{j, j' \in \kappa} p_{ij'} (u_{ij} - u_{ij'}) \eta^i_{j'j}$. -/
theorem receiverSmithLyapunovSum_eq [Fintype κ] (θ : ℝ) (u : ι → κ → ℝ)
    (P : ι → κ → ℝ) (i : ι) : receiverSmithLyapunovSum θ u P i =
      ∑ j : κ, ∑ j' : κ, P i j' * (u i j - u i j') * receiverSwitchWeight θ u i j' j := by
  simp only [receiverSmithLyapunovSum_def, receiverSmithVectorField_def, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ x : κ, ∑ x_1 : κ, P i x * receiverSwitchWeight θ u i x x_1 * u i x) =
      ∑ j : κ, ∑ j' : κ, P i j' * receiverSwitchWeight θ u i j' j * u i j' := Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma mul_max_zero_rpow {x θ : ℝ} (hθ : 0 < θ) :
    x * (max 0 x) ^ θ = max 0 x * (max 0 x) ^ θ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_left hx, Real.zero_rpow hθ.ne', mul_zero, mul_zero]
  · rw [max_eq_right hx.le]

/-- Positive-part factorization of the Lyapunov inner product for $\theta > 0$:
$d_i = \sum_{j, j' \in \kappa} p_{ij'} \max(0, u_{ij} - u_{ij'}) \eta^i_{j'j}$. -/
theorem receiverSmithLyapunovSum_eq_sum_max_mul [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    (u : ι → κ → ℝ) (P : ι → κ → ℝ) (i : ι) : receiverSmithLyapunovSum θ u P i =
      ∑ j : κ, ∑ j' : κ, P i j' * max 0 (u i j - u i j') * receiverSwitchWeight θ u i j' j := by
  rw [receiverSmithLyapunovSum_eq]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  simp only [receiverSwitchWeight_def, mul_assoc, mul_max_zero_rpow hθ]

/-- Power-sum identity for the Lyapunov inner product for $\theta > 0$:
$d_i = \sum_{j, j' \in \kappa} p_{ij'} \max(0, u_{ij} - u_{ij'})^{\theta + 1}$. -/
theorem receiverSmithLyapunovSum_eq_sum_rpow [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    (u : ι → κ → ℝ) (P : ι → κ → ℝ) (i : ι) : receiverSmithLyapunovSum θ u P i =
      ∑ j : κ, ∑ j' : κ, P i j' * (max 0 (u i j - u i j')) ^ (θ + 1) := by
  rw [receiverSmithLyapunovSum_eq_sum_max_mul hθ]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hθ1 : θ + 1 ≠ 0 := by linarith
  rw [receiverSwitchWeight_def, mul_assoc, Real.rpow_add_one' (le_max_left 0 _) hθ1,
    mul_comm (max 0 _)]

/-- Non-negativity of the Lyapunov inner product $d_i$ when $\theta > 0$ and $p_{ij'} \ge 0$. -/
theorem receiverSmithLyapunovSum_nonneg [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    (u : ι → κ → ℝ) {P : ι → κ → ℝ} {i : ι} (hP : ∀ j, 0 ≤ P i j) :
    0 ≤ receiverSmithLyapunovSum θ u P i := by
  rw [receiverSmithLyapunovSum_eq_sum_rpow hθ]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦
    mul_nonneg (hP j') (Real.rpow_nonneg (le_max_left 0 _) _)

/-- For $\theta > 0$ and non-negative weights $p_{ij'} \ge 0$, the Lyapunov inner product $d_i$
vanishes if and only if no receiver $j$ strictly outperforms any currently active receiver $j'$
with $p_{ij'} > 0$. -/
theorem receiverSmithLyapunovSum_eq_zero_iff [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    {u : ι → κ → ℝ} {P : ι → κ → ℝ} {i : ι} (hP : ∀ j, 0 ≤ P i j) :
    receiverSmithLyapunovSum θ u P i = 0 ↔ ∀ j j' : κ, 0 < P i j' → u i j ≤ u i j' := by
  rw [receiverSmithLyapunovSum_eq_sum_rpow hθ]
  have hθ1 : 0 < θ + 1 := by linarith
  have hterm_nonneg : ∀ j j' : κ, 0 ≤ P i j' * (max 0 (u i j - u i j')) ^ (θ + 1) :=
    fun j j' ↦ mul_nonneg (hP j') (Real.rpow_nonneg (le_max_left 0 _) _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nonneg j j')]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hterm_nonneg _ j'), mul_eq_zero,
    Real.rpow_eq_zero (le_max_left 0 _) hθ1.ne', max_eq_left_iff, sub_nonpos]
  exact ⟨fun h j j' hpos ↦ (h j j').resolve_left hpos.ne',
    fun h j j' ↦ Classical.or_iff_not_imp_left.mpr fun hne ↦
      h j j' (lt_of_le_of_ne (hP j') (Ne.symm hne))⟩

/-- **Equilibria with predetermined rates are generalized Smith rest points**: if user $i$'s
channel-selection distribution $P_i$ places positive weight only on optimal receivers
($p_{ij'} > 0 \implies u_{ij} \le u_{ij'}$), then $\chi_{ij} = 0$ for every receiver
$j \in \kappa$. -/
theorem prop_nash_is_smith_restPoint [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    {u : ι → κ → ℝ} {P : ι → κ → ℝ} {i : ι} (hP : ∀ j, 0 ≤ P i j)
    (heq : ∀ j j' : κ, 0 < P i j' → u i j ≤ u i j') (j : κ) :
    receiverSmithVectorField θ u P i j = 0 := by
  rw [receiverSmithVectorField_def]
  have h1 : ∑ j' : κ, P i j' * receiverSwitchWeight θ u i j' j = 0 := by
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rcases eq_or_lt_of_le (hP j') with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [(receiverSwitchWeight_eq_zero_iff hθ).mpr (heq j j' hpos), mul_zero]
  have h2 : P i j * ∑ j' : κ, receiverSwitchWeight θ u i j j' = 0 := by
    rcases eq_or_lt_of_le (hP j) with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [Finset.sum_eq_zero fun j' _ ↦
        (receiverSwitchWeight_eq_zero_iff hθ).mpr (heq j' j hpos), mul_zero]
  rw [h1, h2, sub_self]

/-- **Generalized Smith rest points are Nash equilibria**: if $\chi_{ij} = 0$ for all $j \in \kappa$
with $\theta > 0$ and $P \in \mathcal{F}_2$, then $p_{ij'} > 0 \implies u_{ij} \le u_{ij'}$ for all
$j, j' \in \kappa$, and user $i$'s strategy $P_i$ maximizes expected payoff
$\sum_{j \in \kappa} p'_j u_{ij}$ over all probability distributions $p'$ on $\kappa$. -/
theorem prop_smith_restPoint_is_nash [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    {u : ι → κ → ℝ} {P : ι → κ → ℝ} {i : ι}
    (hP_nonneg : ∀ j, 0 ≤ P i j) (hP_sum : ∑ j : κ, P i j = 1)
    (hrest : ∀ j : κ, receiverSmithVectorField θ u P i j = 0) :
    (∀ j j' : κ, 0 < P i j' → u i j ≤ u i j') ∧
      ∀ p' : κ → ℝ, (∀ j, 0 ≤ p' j) → ∑ j : κ, p' j = 1 →
        ∑ j : κ, p' j * u i j ≤ ∑ j : κ, P i j * u i j := by
  have hd : receiverSmithLyapunovSum θ u P i = 0 := by
    rw [receiverSmithLyapunovSum_def]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hrest j, zero_mul]
  have hsupp := (receiverSmithLyapunovSum_eq_zero_iff hθ hP_nonneg).mp hd
  refine ⟨hsupp, fun p' hp'_nonneg hp'_sum ↦ ?_⟩
  have hex : ∃ j₀ : κ, 0 < P i j₀ := by
    by_contra! hle
    have hzero : ∑ j : κ, P i j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ le_antisymm (hle j) (hP_nonneg j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hP_val : ∑ j : κ, P i j * u i j = u i j₀ := by
    have hterm : ∀ j : κ, P i j * u i j = P i j * u i j₀ := fun j ↦ by
      rcases eq_or_lt_of_le (hP_nonneg j) with h0 | hpos
      · rw [← h0, zero_mul, zero_mul]
      · rw [le_antisymm (hsupp j j₀ hj₀) (hsupp j₀ j hpos)]
    simp_rw [hterm, ← Finset.sum_mul, hP_sum, one_mul]
  rw [hP_val]
  calc
    ∑ j : κ, p' j * u i j ≤ ∑ j : κ, p' j * u i j₀ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hsupp j j₀ hj₀) (hp'_nonneg j)
    _ = u i j₀ := by rw [← Finset.sum_mul, hp'_sum, one_mul]

/-- Complete equivalence between generalized Smith rest points, active-receiver optimality, and
expected-payoff maximization on the probability simplex for $\theta > 0$. -/
theorem receiverSmithVectorField_eq_zero_iff [Fintype κ] {θ : ℝ} (hθ : 0 < θ)
    {u : ι → κ → ℝ} {P : ι → κ → ℝ} {i : ι}
    (hP_nonneg : ∀ j, 0 ≤ P i j) (hP_sum : ∑ j : κ, P i j = 1) :
    (∀ j : κ, receiverSmithVectorField θ u P i j = 0) ↔
      (∀ j j' : κ, 0 < P i j' → u i j ≤ u i j') :=
  ⟨fun hrest ↦ (prop_smith_restPoint_is_nash hθ hP_nonneg hP_sum hrest).1,
    fun hsupp j ↦ prop_nash_is_smith_restPoint hθ hP_nonneg hsupp j⟩

/-- For $\theta > 0$ and any channel-selection simplex profile $P \in \mathcal{F}_2$, $P$ is a rest
point of the generalized Smith dynamics ($\chi_{ij} = 0$ for all $i, j$) if and only if $P$ is a
pure-strategy Nash equilibrium (`GameTheory.IsNashEquilibriumOn`) on the probability simplices
$\{p : \kappa \to \mathbb{R} \mid (\forall j, 0 \le p_j) \land \sum_j p_j = 1\}$ for the
predetermined-effective-rate channel-selection game
$(i, P') \mapsto \sum_{j \in \kappa} P'_{ij} u_{ij}$. -/
theorem smith_restPoint_iff_isNashEquilibriumOn [DecidableEq ι] [Fintype κ]
    {θ : ℝ} (hθ : 0 < θ) {u : ι → κ → ℝ} {P : ι → κ → ℝ}
    (hP : P ∈ channelSimplexProfileSet) :
    (∀ i : ι, ∀ j : κ, receiverSmithVectorField θ u P i j = 0) ↔
      GameTheory.IsNashEquilibriumOn
        (fun _ : ι ↦ {p : κ → ℝ | (∀ j, 0 ≤ p j) ∧ ∑ j : κ, p j = 1})
        (fun i P' ↦ ∑ j : κ, P' i j * u i j) P := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun hrest ↦ ⟨hP, fun i p' hp' ↦ ?_⟩, fun ⟨_, hnash⟩ i j ↦ ?_⟩
  · simpa only [Function.update_self] using
      (prop_smith_restPoint_is_nash hθ (hP i).1 (hP i).2 (hrest i)).2 p' hp'.1 hp'.2
  · classical
    refine prop_nash_is_smith_restPoint hθ (hP i).1 (fun j₁ j₂ hj₂ ↦ ?_) j
    set M : ℝ := ∑ k : κ, P i k * u i k
    have hle_M : ∀ k : κ, u i k ≤ M := fun k ↦ by
      have hp_mem : (fun k' : κ ↦ if k' = k then (1 : ℝ) else 0) ∈
          {p : κ → ℝ | (∀ k', 0 ≤ p k') ∧ ∑ k' : κ, p k' = 1} :=
        ⟨fun k' ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩
      have hdev := hnash i (fun k' : κ ↦ if k' = k then 1 else 0) hp_mem
      simpa [Function.update_self, M] using hdev
    have hsum_zero : ∑ k : κ, P i k * (M - u i k) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP i).2, one_mul]
      dsimp [M]; ring
    have hterm_nn : ∀ k : κ, 0 ≤ P i k * (M - u i k) :=
      fun k ↦ mul_nonneg ((hP i).1 k) (sub_nonneg.mpr (hle_M k))
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp
      hsum_zero j₂ (Finset.mem_univ j₂)
    have hu_eq : u i j₂ = M := by
      linarith [(mul_eq_zero.mp hterm_zero).resolve_left hj₂.ne']
    linarith [hle_M j₁]

/-- **Constrained-slice switch optimality condition**: whenever user $i$'s action $P_i$ is a Nash
equilibrium on the predetermined-rate coupled slice `{P' | (α, P') ∈ hybridFeasibleSet C}` for
predetermined per-receiver payoffs $u_{ij}$ where small simplex switches from active receiver $j'$
($p_{ij'} > 0$) to a strictly higher-payoff receiver $j$ ($u_{ij'} < u_{ij}$) remain feasible in
`hybridFeasibleSet C`, then `receiverSmithVectorField θ u P i j = 0`. -/
theorem prop_predeterminedSlice_nash_is_smith_restPoint_of_feasible_switch
    [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {C : κ → Finset ι → ℝ} {θ : ℝ} (hθ : 0 < θ) {u : ι → κ → ℝ}
    {α : ι → ℝ} {P : ι → κ → ℝ} {i : ι}
    (hP_nonneg : ∀ j, 0 ≤ P i j)
    (hnash : ∀ p' : κ → ℝ, (α, Function.update P i p') ∈ hybridFeasibleSet C →
      ∑ j : κ, p' j * u i j ≤ ∑ j : κ, P i j * u i j)
    (hswitch : ∀ j j' : κ, 0 < P i j' → u i j' < u i j →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ P i j' ∧
        (α, Function.update P i (fun k ↦ P i k + (if k = j then δ else 0) -
          (if k = j' then δ else 0))) ∈ hybridFeasibleSet C)
    (j : κ) :
    receiverSmithVectorField θ u P i j = 0 := by
  refine prop_nash_is_smith_restPoint hθ hP_nonneg (fun j₁ j₂ hj₂ ↦ ?_) j
  by_contra! hlt
  obtain ⟨δ, hδ_pos, hδ_le, hupd⟩ := hswitch j₁ j₂ hj₂ hlt
  have hne : j₁ ≠ j₂ := by rintro rfl; exact lt_irrefl _ hlt
  let p' : κ → ℝ := fun k ↦ P i k + (if k = j₁ then δ else 0) - (if k = j₂ then δ else 0)
  have hpay := hnash p' hupd
  have hdiff : ∑ k : κ, p' k * u i k - ∑ k : κ, P i k * u i k = δ * (u i j₁ - u i j₂) := by
    simp only [p', ← Finset.sum_sub_distrib, sub_mul, add_mul]
    have hterm : ∀ k : κ,
        (P i k * u i k + (if k = j₁ then δ else 0) * u i k -
          (if k = j₂ then δ else 0) * u i k - P i k * u i k) =
          (if k = j₁ then δ * u i j₁ else 0) - (if k = j₂ then δ * u i j₂ else 0) := fun k ↦ by
      by_cases h1 : k = j₁
      · subst h1; simp [hne]
      · by_cases h2 : k = j₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    ring
  have hpos : 0 < δ * (u i j₁ - u i j₂) := mul_pos hδ_pos (sub_pos.mpr hlt)
  linarith

/-- **Counterexample to Proposition 7 under coupled capacity constraints**: for
$\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,2$, $C_0 = 3/5$, $C_1 = 1/2$, $g_0(x) = x$,
predetermined rate $\alpha = ![1]$, and $\mathbf{P} = \mathrm{fun}\_\mapsto ![3/5, 2/5]$,
$(\alpha, \mathbf{P})$ lies in `hybridFeasibleSet C` and is a strict Nash equilibrium of the
predetermined-rate game $\overline{\Xi}$ on the coupled feasible slice
`{P' | (α, P') ∈ hybridFeasibleSet C}`, yet its `receiverSmithVectorField` and
`constrainedReceiverSwitchWeight` vector field at $u_{ij} = g_i(\alpha_i p_{ij})$ are both strictly
nonzero because moving weight to receiver $0$ violates the capacity bound $3/5$. -/
theorem counterexample_predetermined_nash_not_smith_restPoint :
    let C : Fin 2 → Finset (Fin 1) → ℝ := fun j _ ↦ ![3 / 5, 1 / 2] j
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let α : Fin 1 → ℝ := ![1]
    let P : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![3 / 5, 2 / 5]
    StrictMonoOn (g 0) (Set.Ici 0) ∧
      (α, P) ∈ hybridFeasibleSet C ∧
      (∀ p' : Fin 2 → ℝ, p' ≠ P 0 → (α, Function.update P 0 p') ∈ hybridFeasibleSet C →
        hybridExpectedPayoff g 0 α (Function.update P 0 p') <
          hybridExpectedPayoff g 0 α P) ∧
      receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P 0 0 ≠ 0 ∧
      ((∑ j' : Fin 2, P 0 j' * constrainedReceiverSwitchWeight C 1 g α P 0 j' 0) -
        P 0 0 * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P 0 0 j') ≠ 0 := by
  dsimp only
  set C : Fin 2 → Finset (Fin 1) → ℝ := fun j _ ↦ ![3 / 5, 1 / 2] j
  set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  set α : Fin 1 → ℝ := ![1]
  set P : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![3 / 5, 2 / 5]
  have hP : P ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro i
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [P], by norm_num [Fin.sum_univ_two, P]⟩
  have hfeas : (α, P) ∈ hybridFeasibleSet C := by
    refine ⟨hP, fun j ↦ ⟨fun i ↦ by fin_cases i; norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j, fun Ω hΩ ↦ ?_⟩⟩
    fin_cases Ω
    · simp at hΩ
    · fin_cases j <;> norm_num [α, P, C]
  have hstrict_nash : ∀ p' : Fin 2 → ℝ, p' ≠ P 0 →
      (α, Function.update P 0 p') ∈ hybridFeasibleSet C →
      hybridExpectedPayoff g 0 α (Function.update P 0 p') < hybridExpectedPayoff g 0 α P := by
    intro p' hne hmem
    have h0_le : p' 0 ≤ 3 / 5 := by
      have hΩ := (hmem.2 0).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [α, C] using hΩ
    have h1_le : p' 1 ≤ 1 / 2 := by
      have hΩ := (hmem.2 1).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [α, C] using hΩ
    have hp'_sum : p' 0 + p' 1 = 1 := by
      have h := (hmem.1 0).2; simpa [Fin.sum_univ_two] using h
    have h0_ge : 1 / 2 ≤ p' 0 := by linarith
    have h_ne0 : p' 0 ≠ 3 / 5 := fun h0 ↦ hne (by
      ext j; fin_cases j
      · simpa [P] using h0
      · change p' 1 = 2 / 5; linarith)
    have h0_lt : p' 0 < 3 / 5 := lt_of_le_of_ne h0_le h_ne0
    have hp1_eq : p' 1 = 1 - p' 0 := by linarith
    have h_diff : hybridExpectedPayoff g 0 α P -
        hybridExpectedPayoff g 0 α (Function.update P 0 p') =
        2 * (3 / 5 - p' 0) * (p' 0 - 2 / 5) := by
      simp only [hybridExpectedPayoff_def, Fin.sum_univ_two, Function.update_self, g, α, P, hp1_eq]
      norm_num; ring
    have h_pos : 0 < 2 * (3 / 5 - p' 0) * (p' 0 - 2 / 5) := by nlinarith
    linarith
  have hchi_eq : receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P 0 0 = 2 / 25 := by
    norm_num [receiverSmithVectorField_def, receiverSwitchWeight_def, Fin.sum_univ_two, g, α, P]
  have hcchi_eq :
      (∑ j' : Fin 2, P 0 j' * constrainedReceiverSwitchWeight C 1 g α P 0 j' 0) -
        P 0 0 * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P 0 0 j' = 2 / 25 := by
    simp_rw [constrainedReceiverSwitchWeight_of_mem hfeas]
    norm_num [Fin.sum_univ_two, g, α, P]
  exact ⟨strictMonoOn_id, hfeas, hstrict_nash, by rw [hchi_eq]; norm_num,
    by rw [hcchi_eq]; norm_num⟩

/-- AWGN capacity instance of `counterexample_predetermined_nash_not_smith_restPoint`: with
`P_pow = fun _ ↦ ![1, 3 / 4]`, `h_gain = 1`, `σ₀sq = 1` ($C_{0,\{0\}} = \log 2 \in (1/2, 1)$ and
$C_{1,\{0\}} = \log(7/4) < \log 2$), $g_0(x) = x$, predetermined rate $\alpha = ![1]$, and
$\mathbf{P} = \mathrm{fun}\_\mapsto ![\log 2, 1 - \log 2]$, $(\alpha, \mathbf{P})$ is a strict
Nash equilibrium of the predetermined-rate game on the coupled feasible slice
`{P' | (α, P') ∈ hybridFeasibleSet C}`, yet both `receiverSmithVectorField` and the
`constrainedReceiverSwitchWeight` vector field at $(0, 0)$ equal $(1 - \log 2)(2 \log 2 - 1) > 0$.
-/
theorem counterexample_predetermined_nash_not_smith_restPoint_awgn :
    let P_pow : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 3 / 4]
    let h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let C := hybridSubsetCapacity P_pow h_gain 1
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let α : Fin 1 → ℝ := ![1]
    let P : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![Real.log 2, 1 - Real.log 2]
    StrictMonoOn (g 0) (Set.Ici 0) ∧
      (α, P) ∈ hybridFeasibleSet C ∧
      (∀ p' : Fin 2 → ℝ, p' ≠ P 0 → (α, Function.update P 0 p') ∈ hybridFeasibleSet C →
        hybridExpectedPayoff g 0 α (Function.update P 0 p') <
          hybridExpectedPayoff g 0 α P) ∧
      receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P 0 0 ≠ 0 ∧
      ((∑ j' : Fin 2, P 0 j' * constrainedReceiverSwitchWeight C 1 g α P 0 j' 0) -
        P 0 0 * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P 0 0 j') ≠ 0 := by
  dsimp only
  set P_pow : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 3 / 4]
  set h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  set C := hybridSubsetCapacity P_pow h_gain 1
  set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  set α : Fin 1 → ℝ := ![1]
  set P : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![Real.log 2, 1 - Real.log 2]
  have hexp1_le : Real.exp 1 ≤ 27 / 8 := by
    have h1 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hpos3 : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have hmul3 : (2 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 1 := by
      simpa [inv_mul_cancel₀ hpos3.ne'] using mul_le_mul_of_nonneg_right h1 hpos3.le
    have h3le : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by linarith
    have hsq : Real.exp (1 / 3 : ℝ) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hpos3.le h3le 3
    rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have hexp2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hpow : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ), hexp1_le]
    have hlog := Real.log_lt_log (Real.exp_pos _) hpow
    rwa [Real.log_exp] at hlog
  have hlog2_lt : Real.log 2 < 1 := by
    have h14 : (5 : ℝ) / 4 ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hpow4 : (5 / 4 : ℝ) ^ 4 ≤ Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h14 4
    rw [← Real.exp_nat_mul] at hpow4; norm_num at hpow4
    have h2lt : (2 : ℝ) < Real.exp 1 := by linarith
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2lt
    rwa [Real.log_exp] at h
  have hC0_eq : C 0 {0} = Real.log 2 := by
    dsimp [C]; rw [hybridSubsetCapacity_def]; norm_num [P_pow, h_gain]
  have hC1_eq : C 1 {0} = Real.log (7 / 4) := by
    dsimp [C]; rw [hybridSubsetCapacity_def]; norm_num [P_pow, h_gain]
  have hlog74_lt : Real.log (7 / 4) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hP : P ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro i
    refine ⟨fun j ↦ by fin_cases j <;> [change 0 ≤ Real.log 2; change 0 ≤ 1 - Real.log 2] <;>
      linarith, ?_⟩
    norm_num [Fin.sum_univ_two, P]
  have hfeas : (α, P) ∈ hybridFeasibleSet C := by
    refine ⟨hP, fun j ↦ ⟨fun i ↦ by fin_cases i; norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j, fun Ω hΩ ↦ ?_⟩⟩
    have hΩ0 : Ω = {0} := by
      ext x; fin_cases x
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ by
        obtain ⟨y, hy⟩ := hΩ; have : y = 0 := Fin.eq_zero y; subst this; exact hy⟩
    subst hΩ0
    rw [Finset.sum_singleton]
    fin_cases j
    · change 1 * Real.log 2 ≤ C 0 {0}; rw [hC0_eq]; norm_num
    · change 1 * (1 - Real.log 2) ≤ C 1 {0}; rw [hC1_eq]
      have hprod : Real.log 2 + Real.log (7 / 4) = Real.log (7 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h1lt : (1 : ℝ) < Real.log (7 / 2) := by
        have h := Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < 7 / 2)
        rwa [Real.log_exp] at h
      linarith
  have hstrict_nash : ∀ p' : Fin 2 → ℝ, p' ≠ P 0 →
      (α, Function.update P 0 p') ∈ hybridFeasibleSet C →
      hybridExpectedPayoff g 0 α (Function.update P 0 p') < hybridExpectedPayoff g 0 α P := by
    intro p' hne hmem
    have h0_le : p' 0 ≤ Real.log 2 := by
      have hΩ := (hmem.2 0).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [α, hC0_eq] using hΩ
    have h1_le : p' 1 ≤ Real.log (7 / 4) := by
      have hΩ := (hmem.2 1).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [α, hC1_eq] using hΩ
    have hp'_sum : p' 0 + p' 1 = 1 := by
      have h := (hmem.1 0).2; simpa [Fin.sum_univ_two] using h
    have h0_ge : 1 - Real.log (7 / 4) ≤ p' 0 := by linarith
    have h_ne0 : p' 0 ≠ Real.log 2 := fun h0 ↦ hne (by
      ext j; fin_cases j
      · simpa [P] using h0
      · change p' 1 = 1 - Real.log 2; linarith)
    have h0_lt : p' 0 < Real.log 2 := lt_of_le_of_ne h0_le h_ne0
    have h0_gt : 1 - Real.log 2 < p' 0 := by linarith
    have hp1_eq : p' 1 = 1 - p' 0 := by linarith
    have h_diff : hybridExpectedPayoff g 0 α P -
        hybridExpectedPayoff g 0 α (Function.update P 0 p') =
        2 * (Real.log 2 - p' 0) * (p' 0 - (1 - Real.log 2)) := by
      simp only [hybridExpectedPayoff_def, Fin.sum_univ_two, Function.update_self, g, α, P, hp1_eq]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have h_pos : 0 < 2 * (Real.log 2 - p' 0) * (p' 0 - (1 - Real.log 2)) := by nlinarith
    linarith
  have hval : (1 - Real.log 2) * (Real.log 2 - (1 - Real.log 2)) ≠ 0 := by nlinarith
  have hchi_eq : receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P 0 0 =
      (1 - Real.log 2) * (Real.log 2 - (1 - Real.log 2)) := by
    simp only [receiverSmithVectorField_def, receiverSwitchWeight_def, Fin.sum_univ_two, g, α, P]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [max_eq_right (by linarith), max_eq_left (by linarith : (1 - Real.log 2) - Real.log 2 ≤ 0)]
    ring
  have hcchi_eq :
      (∑ j' : Fin 2, P 0 j' * constrainedReceiverSwitchWeight C 1 g α P 0 j' 0) -
        P 0 0 * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P 0 0 j' =
        (1 - Real.log 2) * (Real.log 2 - (1 - Real.log 2)) := by
    have h1 :
        (∑ j' : Fin 2, P 0 j' * constrainedReceiverSwitchWeight C 1 g α P 0 j' 0) -
          P 0 0 * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P 0 0 j' =
          receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P 0 0 := by
      simp [constrainedReceiverSwitchWeight_of_mem hfeas, receiverSmithVectorField_def,
        receiverSwitchWeight_def]
    exact h1.trans hchi_eq
  exact ⟨strictMonoOn_id, hfeas, hstrict_nash, hchi_eq ▸ hval, hcchi_eq ▸ hval⟩

/-- Counterexample when per-receiver payoffs depend endogenously on splitting weights via
$u_{ij}(\alpha, \mathbf{P}) = g_i(\alpha_i p_{ij})$: for $\iota = \mathrm{Fin}\,1$,
$\kappa = \mathrm{Fin}\,2$, $C = 10$, $g_i(x) = x$, $\alpha = 1$, $P_{ij} = 1/2$, and $\theta = 1$,
$(\alpha, P)$ belongs to `hybridFeasibleSet C` with $P \in \mathrm{channelSimplexProfileSet}$ and
vanishing `receiverSmithVectorField` (and `constrainedReceiverSwitchWeight` vector field), yet
$(\alpha, P)$ is not an `IsHybridConstrainedNash` equilibrium of $\overline{\Xi}$. -/
theorem counterexample_smith_restPoint_not_hybridConstrainedNash :
    let C : Fin 2 → Finset (Fin 1) → ℝ := fun _ _ ↦ 10
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    (α, P) ∈ hybridFeasibleSet C ∧
      P ∈ channelSimplexProfileSet ∧
      (∀ i j, receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P i j = 0) ∧
      (∀ i j,
        (∑ j' : Fin 2, P i j' * constrainedReceiverSwitchWeight C 1 g α P i j' j) -
          P i j * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P i j j' = 0) ∧
      ¬ IsHybridConstrainedNash (hybridFeasibleSet C) g (α, P) := by
  dsimp only
  set C : Fin 2 → Finset (Fin 1) → ℝ := fun _ _ ↦ 10
  set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  set α : Fin 1 → ℝ := fun _ ↦ 1
  set P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hP : P ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro _
    exact ⟨fun _ ↦ by norm_num [P], by norm_num [Fin.sum_univ_two, P]⟩
  have hfeas : (α, P) ∈ hybridFeasibleSet C := by
    refine ⟨hP, fun j ↦ ⟨fun _ ↦ by norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j, fun Ω hΩ ↦ ?_⟩⟩
    fin_cases Ω
    · simp at hΩ
    · norm_num [α, P, C]
  have hrest :
      ∀ i j, receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P i j = 0 := by
    intro i j; simp [receiverSmithVectorField_def, receiverSwitchWeight_def, g, α, P]
  have hcrest : ∀ i j,
      (∑ j' : Fin 2, P i j' * constrainedReceiverSwitchWeight C 1 g α P i j' j) -
        P i j * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P i j j' = 0 := by
    intro i j; simp_rw [constrainedReceiverSwitchWeight_of_mem hfeas]; simp [g, α, P]
  refine ⟨hfeas, hP, hrest, hcrest, fun hnash ↦ ?_⟩
  let p' : Fin 2 → ℝ := ![1, 0]
  have hP'_mem : Function.update P 0 p' ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro i; fin_cases i
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [p'], ?_⟩
    norm_num [Fin.sum_univ_two, p']
  have hdev_feas : (Function.update α 0 1, Function.update P 0 p') ∈ hybridFeasibleSet C := by
    have hα_upd : Function.update α 0 1 = α := by ext i; fin_cases i; rfl
    rw [hα_upd]
    refine ⟨hP'_mem, fun j ↦ ⟨fun _ ↦ by norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP'_mem i j, fun Ω hΩ ↦ ?_⟩⟩
    fin_cases Ω
    · simp at hΩ
    · fin_cases j <;> norm_num [α, p', C]
  have hpay_le := hnash.2 0 1 p' hdev_feas
  have hpay_dev :
      hybridExpectedPayoff g 0 (Function.update α 0 1) (Function.update P 0 p') = 1 := by
    norm_num [hybridExpectedPayoff_def, Fin.sum_univ_two, g, p']
  have hpay_orig : hybridExpectedPayoff g 0 α P = 1 / 2 := by
    norm_num [hybridExpectedPayoff_def, Fin.sum_univ_two, g, α, P]
  linarith

/-- AWGN capacity instance of `counterexample_smith_restPoint_not_hybridConstrainedNash` on
`hybridSubsetCapacity (fun _ _ ↦ 3) (fun _ _ ↦ 1) 1` ($C_{j,\{0\}} = \log 4 \ge 1$). -/
theorem counterexample_smith_restPoint_not_hybridConstrainedNash_awgn :
    let P_pow : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 3
    let h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let C := hybridSubsetCapacity P_pow h_gain 1
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    (α, P) ∈ hybridFeasibleSet C ∧
      P ∈ channelSimplexProfileSet ∧
      (∀ i j, receiverSmithVectorField 1 (fun i' j' ↦ g i' (α i' * P i' j')) P i j = 0) ∧
      (∀ i j,
        (∑ j' : Fin 2, P i j' * constrainedReceiverSwitchWeight C 1 g α P i j' j) -
          P i j * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P i j j' = 0) ∧
      ¬ IsHybridConstrainedNash (hybridFeasibleSet C) g (α, P) := by
  dsimp only
  set C := hybridSubsetCapacity (fun _ : Fin 1 ↦ fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ _ ↦ 1) 1
  set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  set α : Fin 1 → ℝ := fun _ ↦ 1
  set P : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hC0 : ∀ j : Fin 2, 1 ≤ C j {0} := fun j ↦ by
    dsimp [C]; rw [hybridSubsetCapacity_def]; norm_num
    have hexp1 : Real.exp 1 ≤ 4 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hp.le
      rw [inv_mul_cancel₀ hp.ne'] at hmul
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hp.le (by linarith) 2
      have heq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp1
  have hP : P ∈ channelSimplexProfileSet :=
    counterexample_smith_restPoint_not_hybridConstrainedNash.2.1
  have hfeas : (α, P) ∈ hybridFeasibleSet C := by
    refine ⟨hP, fun j ↦ ⟨fun _ ↦ by norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP i j, fun Ω hΩ ↦ ?_⟩⟩
    fin_cases Ω
    · simp at hΩ
    · change ∑ i ∈ ({0} : Finset (Fin 1)), (α, P).1 i * (α, P).2 i j ≤ C j {0}
      have hval : ∑ i ∈ ({0} : Finset (Fin 1)), (α, P).1 i * (α, P).2 i j = 1 / 2 := by
        norm_num [α, P]
      rw [hval]; linarith [hC0 j]
  have hrest := counterexample_smith_restPoint_not_hybridConstrainedNash.2.2.1
  have hcrest : ∀ i j,
      (∑ j' : Fin 2, P i j' * constrainedReceiverSwitchWeight C 1 g α P i j' j) -
        P i j * ∑ j' : Fin 2, constrainedReceiverSwitchWeight C 1 g α P i j j' = 0 := by
    intro i j; simp_rw [constrainedReceiverSwitchWeight_of_mem hfeas]; simp [g, α, P]
  refine ⟨hfeas, hP, hrest, hcrest, fun hnash ↦ ?_⟩
  let p' : Fin 2 → ℝ := ![1, 0]
  have hP'_mem : Function.update P 0 p' ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro i; fin_cases i
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [p'], ?_⟩
    norm_num [Fin.sum_univ_two, p']
  have hdev_feas : (Function.update α 0 1, Function.update P 0 p') ∈ hybridFeasibleSet C := by
    have hα_upd : Function.update α 0 1 = α := by ext i; fin_cases i; rfl
    rw [hα_upd]
    refine ⟨hP'_mem, fun j ↦ ⟨fun _ ↦ by norm_num [α],
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hP'_mem i j, fun Ω hΩ ↦ ?_⟩⟩
    fin_cases Ω
    · simp at hΩ
    · change ∑ i ∈ ({0} : Finset (Fin 1)), (α, Function.update P 0 p').1 i *
          (α, Function.update P 0 p').2 i j ≤ C j {0}
      have hval :
          ∑ i ∈ ({0} : Finset (Fin 1)), (α, Function.update P 0 p').1 i *
            (α, Function.update P 0 p').2 i j ≤ 1 := by
        fin_cases j <;> norm_num [α, p']
      linarith [hC0 j]
  have hpay_le := hnash.2 0 1 p' hdev_feas
  have hpay_dev :
      hybridExpectedPayoff g 0 (Function.update α 0 1) (Function.update P 0 p') = 1 := by
    norm_num [hybridExpectedPayoff_def, Fin.sum_univ_two, g, p']
  have hpay_orig : hybridExpectedPayoff g 0 α P = 1 / 2 := by
    norm_num [hybridExpectedPayoff_def, Fin.sum_univ_two, g, α, P]
  linarith

/-- Fitness generating function ($G$-function)
$G_{ij} = C_{j,\mathcal{N}} - p_{ij} \beta_{ij} -
\sum_{i' \in \mathcal{N} \setminus \{i\}} p_{i'j} \beta_{i'j}$ of user $i$ at receiver $j$. -/
def fitnessGenFunction [Fintype ι] [DecidableEq ι] (C_N : κ → ℝ) (P β : ι → κ → ℝ)
    (i : ι) (j : κ) : ℝ :=
  C_N j - P i j * β i j - ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j
theorem fitnessGenFunction_def [Fintype ι] [DecidableEq ι] (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) : fitnessGenFunction C_N P β i j =
      C_N j - P i j * β i j - ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j := by rfl
@[grind =] theorem fitnessGenFunction_apply [Fintype ι] [DecidableEq ι] (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) : fitnessGenFunction C_N P β i j =
      C_N j - P i j * β i j - ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j := by rfl

/-- The fitness generating function $G_{ij}$ equals the residual full-set capacity
$C_{j,\mathcal{N}} - \sum_{i' \in \iota} p_{i'j} \beta_{i'j}$ at receiver $j$. -/
theorem fitnessGenFunction_eq [Fintype ι] [DecidableEq ι] (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) :
    fitnessGenFunction C_N P β i j = C_N j - ∑ i' : ι, P i' j * β i' j := by
  rw [fitnessGenFunction_def,
    ← Finset.add_sum_erase Finset.univ (fun i' ↦ P i' j * β i' j) (Finset.mem_univ i)]; ring

/-- $G$-function based effective-rate dynamics vector field
$\dot{\beta}_{ij} = -\bar{\mu} (p_{ij} \beta_{ij} - C_{j,\mathcal{N}} +
\sum_{i' \ne i} p_{i'j} \beta_{i'j}) p_{ij} \beta_{ij}$. -/
def gFunctionVectorField [Fintype ι] [DecidableEq ι] (μBar : ℝ) (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  -μBar * (P i j * β i j - C_N j + ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j) * (P i j * β i j)
theorem gFunctionVectorField_def [Fintype ι] [DecidableEq ι] (μBar : ℝ) (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) : gFunctionVectorField μBar C_N P β i j =
      -μBar * (P i j * β i j - C_N j + ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j) *
        (P i j * β i j) := by rfl
@[grind =] theorem gFunctionVectorField_apply [Fintype ι] [DecidableEq ι] (μBar : ℝ) (C_N : κ → ℝ)
    (P β : ι → κ → ℝ) (i : ι) (j : κ) : gFunctionVectorField μBar C_N P β i j =
      -μBar * (P i j * β i j - C_N j + ∑ i' ∈ Finset.univ.erase i, P i' j * β i' j) *
        (P i j * β i j) := by rfl

/-- Expression of `gFunctionVectorField` directly in terms of `fitnessGenFunction`. -/
theorem gFunctionVectorField_eq_fitnessGenFunction [Fintype ι] [DecidableEq ι]
    (μBar : ℝ) (C_N : κ → ℝ) (P β : ι → κ → ℝ) (i : ι) (j : κ) :
    gFunctionVectorField μBar C_N P β i j =
      μBar * fitnessGenFunction C_N P β i j * (P i j * β i j) := by
  rw [gFunctionVectorField_def, fitnessGenFunction_def]; ring

/-- Expression of `gFunctionVectorField` using the full sum
$\sum_{i' \in \iota} p_{i'j} \beta_{i'j}$. -/
theorem gFunctionVectorField_eq_sum [Fintype ι] [DecidableEq ι]
    (μBar : ℝ) (C_N : κ → ℝ) (P β : ι → κ → ℝ) (i : ι) (j : κ) :
    gFunctionVectorField μBar C_N P β i j =
      -μBar * ((∑ i' : ι, P i' j * β i' j) - C_N j) * (P i j * β i j) := by
  rw [gFunctionVectorField_eq_fitnessGenFunction, fitnessGenFunction_eq]; ring

/-- Aggregate user rate $\alpha_i = \sum_{j \in \kappa} \beta_{ij}$ recovered from the effective
rates $\beta_{ij}$ across all receivers $j \in \kappa$. -/
def rateFromBeta [Fintype κ] (β : ι → κ → ℝ) (i : ι) : ℝ := ∑ j : κ, β i j
theorem rateFromBeta_def [Fintype κ] (β : ι → κ → ℝ) (i : ι) :
    rateFromBeta β i = ∑ j : κ, β i j := by rfl
@[grind =] theorem rateFromBeta_apply [Fintype κ] (β : ι → κ → ℝ) (i : ι) :
    rateFromBeta β i = ∑ j : κ, β i j := by rfl

/-- Coupled hybrid evolutionary dynamics $(\dot{\mathbf{P}}, \dot{\beta})$ combining generalized
Smith channel-selection dynamics on a fast time scale with $G$-function effective-rate dynamics on
a slow time scale via $\alpha_i = \sum_{j \in \kappa} \beta_{ij}$. -/
noncomputable def hybridEvoDynamics [Fintype ι] [Fintype κ] [DecidableEq ι]
    (θ μBar : ℝ) (C_N : κ → ℝ) (u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ)
    (β P : ι → κ → ℝ) : (ι → κ → ℝ) × (ι → κ → ℝ) :=
  (fun i j ↦ receiverSmithVectorField θ (u (rateFromBeta β) P) P i j,
   fun i j ↦ gFunctionVectorField μBar C_N P β i j)
theorem hybridEvoDynamics_def [Fintype ι] [Fintype κ] [DecidableEq ι]
    (θ μBar : ℝ) (C_N : κ → ℝ) (u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ) (β P : ι → κ → ℝ) :
    hybridEvoDynamics θ μBar C_N u β P =
      (fun i j ↦ receiverSmithVectorField θ (u (rateFromBeta β) P) P i j,
       fun i j ↦ gFunctionVectorField μBar C_N P β i j) := by rfl
@[simp, grind =] theorem hybridEvoDynamics_fst [Fintype ι] [Fintype κ] [DecidableEq ι]
    (θ μBar : ℝ) (C_N : κ → ℝ) (u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ)
    (β P : ι → κ → ℝ) (i : ι) (j : κ) : (hybridEvoDynamics θ μBar C_N u β P).1 i j =
      receiverSmithVectorField θ (u (rateFromBeta β) P) P i j := by rfl
@[simp, grind =] theorem hybridEvoDynamics_snd [Fintype ι] [Fintype κ] [DecidableEq ι]
    (θ μBar : ℝ) (C_N : κ → ℝ) (u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ)
    (β P : ι → κ → ℝ) (i : ι) (j : κ) :
    (hybridEvoDynamics θ μBar C_N u β P).2 i j = gFunctionVectorField μBar C_N P β i j := by rfl

/-- **Interior rest-point characterization of hybrid evolutionary dynamics**: if
$(\beta^*, \mathbf{P}^*)$ is an interior rest point ($\beta^*_{ij} > 0$ and $p^*_{ij} > 0$ for all
$i, j$) of `hybridEvoDynamics` with $\bar{\mu} \ne 0$ and a nonempty user set $\iota$, then every
receiver saturates its full capacity
($\sum_{i \in \iota} p^*_{ij} \beta^*_{ij} = C_{j,\mathcal{N}}$) and
$\chi(\mathrm{rateFromBeta}\,\beta^*, \mathbf{P}^*) = 0$. -/
theorem prop_interior_hybrid_restPoint [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq ι]
    {θ μBar : ℝ} {C_N : κ → ℝ} {u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ}
    {βStar PStar : ι → κ → ℝ} (hμ : μBar ≠ 0)
    (hβ : ∀ i j, 0 < βStar i j) (hP : ∀ i j, 0 < PStar i j)
    (hrest : hybridEvoDynamics θ μBar C_N u βStar PStar = (0, 0)) :
    (∀ j : κ, ∑ i : ι, PStar i j * βStar i j = C_N j) ∧
      (∀ i : ι, ∀ j : κ,
        receiverSmithVectorField θ (u (rateFromBeta βStar) PStar) PStar i j = 0) := by
  have h1 : ∀ i j, receiverSmithVectorField θ (u (rateFromBeta βStar) PStar) PStar i j = 0 :=
    fun i j ↦ congrArg (fun q : (ι → κ → ℝ) × (ι → κ → ℝ) ↦ q.1 i j) hrest
  refine ⟨fun j ↦ ?_, h1⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsnd := congrArg (fun q : (ι → κ → ℝ) × (ι → κ → ℝ) ↦ q.2 i₀ j) hrest
  dsimp only [hybridEvoDynamics] at hsnd; rw [gFunctionVectorField_eq_sum] at hsnd
  have hprod_ne : PStar i₀ j * βStar i₀ j ≠ 0 := mul_ne_zero (hP i₀ j).ne' (hβ i₀ j).ne'
  have hfac := (mul_eq_zero.mp hsnd).resolve_right hprod_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hμ))

/-- Necessary and sufficient condition for an interior state $(\beta^*, \mathbf{P}^*)$ to be a rest
point of `hybridEvoDynamics`. -/
theorem hybridEvoDynamics_eq_zero_iff_of_pos [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq ι]
    {θ μBar : ℝ} {C_N : κ → ℝ} {u : (ι → ℝ) → (ι → κ → ℝ) → ι → κ → ℝ}
    {βStar PStar : ι → κ → ℝ} (hμ : μBar ≠ 0)
    (hβ : ∀ i j, 0 < βStar i j) (hP : ∀ i j, 0 < PStar i j) :
    hybridEvoDynamics θ μBar C_N u βStar PStar = (0, 0) ↔
      (∀ j : κ, ∑ i : ι, PStar i j * βStar i j = C_N j) ∧
        (∀ i : ι, ∀ j : κ,
          receiverSmithVectorField θ (u (rateFromBeta βStar) PStar) PStar i j = 0) := by
  refine ⟨prop_interior_hybrid_restPoint hμ hβ hP, fun ⟨hcap, hsmith⟩ ↦ ?_⟩
  ext i j
  · exact hsmith i j
  · dsimp only [hybridEvoDynamics, Pi.zero_apply]
    rw [gFunctionVectorField_eq_sum, hcap j, sub_self, mul_zero, zero_mul]

/-- Unconditional non-degenerate witness for `prop_interior_hybrid_restPoint` on two users and two
receivers ($\beta^* > 0$, $P^* > 0$, $\bar{\mu} = 9/10$) satisfying
$\mathrm{hybridEvoDynamics} = (0, 0)$ and $\sum_i p^*_{ij} \beta^*_{ij} = C_{j,\mathcal{N}}$. -/
theorem witness_prop_interior_hybrid_restPoint :
    let C_N : Fin 2 → ℝ := ![1, 2]
    let u : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 1
    let PStar : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let βStar : Fin 2 → Fin 2 → ℝ := fun _ j ↦ C_N j
    (∀ i j, 0 < βStar i j) ∧
      (∀ i j, 0 < PStar i j) ∧
      PStar ∈ channelSimplexProfileSet ∧
      hybridEvoDynamics 1 (9 / 10) C_N u βStar PStar = (0, 0) ∧
      ∀ j : Fin 2, ∑ i : Fin 2, PStar i j * βStar i j = C_N j := by
  dsimp only
  set C_N : Fin 2 → ℝ := ![1, 2]
  set u : (Fin 2 → ℝ) → (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ 1
  set PStar : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  set βStar : Fin 2 → Fin 2 → ℝ := fun _ j ↦ C_N j
  have hβ : ∀ i j : Fin 2, 0 < βStar i j := fun i j ↦ by
    fin_cases j <;> norm_num [βStar, C_N]
  have hP : ∀ i j : Fin 2, 0 < PStar i j := fun _ _ ↦ by norm_num [PStar]
  have hP_mem : PStar ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro i
    exact ⟨fun j ↦ (hP i j).le, by norm_num [Fin.sum_univ_two, PStar]⟩
  have hcap : ∀ j : Fin 2, ∑ i : Fin 2, PStar i j * βStar i j = C_N j := fun j ↦ by
    fin_cases j <;> norm_num [Fin.sum_univ_two, PStar, βStar, C_N]
  have hrest : hybridEvoDynamics 1 (9 / 10) C_N u βStar PStar = (0, 0) :=
    (hybridEvoDynamics_eq_zero_iff_of_pos (by norm_num) hβ hP).mpr ⟨hcap, fun i j ↦ by
      simp [receiverSmithVectorField_def, receiverSwitchWeight_def, u]⟩
  exact ⟨hβ, hP, hP_mem, hrest, hcap⟩

/-- Because `gFunctionVectorField` (Eq. (21), line 958) includes an extra factor $p_{ij}$
in $p_{ij} \beta_{ij}$, any interior rest point $(\beta^*, \mathbf{P}^*)$ of `hybridEvoDynamics`
with $\beta^*_{ij} = \alpha^*_i p^*_{ij}$, $\alpha^*_i > 0$, $p^*_{ij} > 0$, and $J \ge 2$
receivers satisfies $C_{j,\mathcal{N}} < \sum_{i \in \mathcal{N}} \alpha^*_i p^*_{ij}$ at every
receiver $j$ and therefore violates the receiver capacity constraints when $C_{j,\mathcal{N}} =
C j\,\mathrm{univ}$. -/
theorem interior_hybrid_restPoint_effective_infeasible
    [Fintype ι] [Nonempty ι] [Fintype κ]
    (hκ : 2 ≤ Fintype.card κ) {C : κ → Finset ι → ℝ} {C_N : κ → ℝ}
    (hCN : ∀ j, C j Finset.univ = C_N j)
    {αStar : ι → ℝ} {PStar : ι → κ → ℝ}
    (hα : ∀ i, 0 < αStar i) (hP_pos : ∀ i j, 0 < PStar i j)
    (hP_mem : PStar ∈ channelSimplexProfileSet)
    (hcap : ∀ j : κ, ∑ i : ι, PStar i j * (αStar i * PStar i j) = C_N j) :
    (∀ j : κ, C_N j < ∑ i : ι, αStar i * PStar i j) ∧
      (αStar, PStar) ∉ hybridFeasibleSet C := by
  classical
  have hlt : ∀ j : κ, C_N j < ∑ i : ι, αStar i * PStar i j := by
    intro j
    rw [← hcap j]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hP_lt_one : PStar i j < 1 := by
      obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card hκ j
      have hle : PStar i j + PStar i j' ≤ ∑ k : κ, PStar i k := by
        rw [← Finset.sum_pair hj'.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun k _ _ ↦ (hP_mem i).1 k
      rw [(hP_mem i).2] at hle
      linarith [hP_pos i j']
    simpa using mul_lt_mul_of_pos_right hP_lt_one (mul_pos (hα i) (hP_pos i j))
  refine ⟨hlt, fun hfeas ↦ ?_⟩
  have hj_nonempty : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := hj_nonempty
  have hle := (hfeas.2 j).2.2 Finset.univ Finset.univ_nonempty
  rw [hCN j] at hle
  linarith [hlt j]

/-- Counterexample to the claim on line 980 (`ISDG2010v3.tex`) that every Nash equilibrium of the
hybrid game $\overline{\Xi}$ is a rest point of `hybridEvoDynamics`: for $\iota = \mathrm{Fin}\,1$,
$\kappa = \mathrm{Fin}\,2$, $P_{\mathrm{pow}} = h_{\mathrm{gain}} = \sigma_0^2 = 1$, and
$g_0(x) = x$, the symmetric interior profile $(\alpha^*, \mathbf{P}^*) = ([2 \log 2], [1/2, 1/2])$
is an `IsHybridConstrainedNash` equilibrium of $\overline{\Xi}$ with $\chi(\alpha^*, \mathbf{P}^*) =
0$, yet for any $\bar{\mu} \ne 0$ and $\beta^*_{ij} = \alpha^*_i p^*_{ij}$,
`gFunctionVectorField μBar C_N PStar βStar 0 0 ≠ 0` and
`hybridEvoDynamics θ μBar C_N u βStar PStar ≠ (0, 0)`. -/
theorem counterexample_hybrid_nash_not_hybridEvoDynamics_restPoint :
    let P_pow : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let C := hybridSubsetCapacity P_pow h_gain 1
    let C_N : Fin 2 → ℝ := fun j ↦ C j Finset.univ
    let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
    let αStar : Fin 1 → ℝ := fun _ ↦ 2 * Real.log 2
    let PStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let βStar : Fin 1 → Fin 2 → ℝ := fun i j ↦ αStar i * PStar i j
    IsHybridConstrainedNash (hybridFeasibleSet C) g (αStar, PStar) ∧
      (∀ θ μBar : ℝ, μBar ≠ 0 →
        ∀ u : (Fin 1 → ℝ) → (Fin 1 → Fin 2 → ℝ) → Fin 1 → Fin 2 → ℝ,
          hybridEvoDynamics θ μBar C_N u βStar PStar ≠ (0, 0)) := by
  dsimp only
  set P_pow : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  set h_gain : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  set C := hybridSubsetCapacity P_pow h_gain 1
  set C_N : Fin 2 → ℝ := fun j ↦ C j Finset.univ
  set g : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  set αStar : Fin 1 → ℝ := fun _ ↦ 2 * Real.log 2
  set PStar : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  set βStar : Fin 1 → Fin 2 → ℝ := fun i j ↦ αStar i * PStar i j
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_eq : ∀ j : Fin 2, C j {0} = Real.log 2 ∧ C_N j = Real.log 2 := fun j ↦ by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    have h1 : C j {0} = Real.log 2 := by
      dsimp [C]; rw [hybridSubsetCapacity_def]; norm_num [P_pow, h_gain]
    exact ⟨h1, by dsimp [C_N]; rw [huniv, h1]⟩
  have hPStar : PStar ∈ channelSimplexProfileSet := by
    rw [mem_channelSimplexProfileSet_iff]; intro _
    exact ⟨fun _ ↦ by norm_num [PStar], by norm_num [Fin.sum_univ_two, PStar]⟩
  have hfeas : (αStar, PStar) ∈ hybridFeasibleSet C := by
    refine ⟨hPStar, fun j ↦ ⟨fun _ ↦ by dsimp [αStar]; linarith,
      fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet hPStar i j, fun Ω hΩ ↦ ?_⟩⟩
    have hΩ0 : Ω = {0} := by
      ext x; fin_cases x
      exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ by
        obtain ⟨y, hy⟩ := hΩ; have : y = 0 := Fin.eq_zero y; subst this; exact hy⟩
    subst hΩ0
    rw [Finset.sum_singleton, (hC_eq j).1]
    dsimp [αStar, PStar]; linarith
  have hnash : IsHybridConstrainedNash (hybridFeasibleSet C) g (αStar, PStar) := by
    refine ⟨hfeas, fun i α' p' hmem ↦ ?_⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hp'_nn : ∀ j : Fin 2, 0 ≤ p' j := fun j ↦ by
      simpa [Function.update_self] using (hmem.1 0).1 j
    have hp'_sum : p' 0 + p' 1 = 1 := by
      simpa [Fin.sum_univ_two, Function.update_self] using (hmem.1 0).2
    have h0_le : α' * p' 0 ≤ Real.log 2 := by
      have hΩ := (hmem.2 0).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [Function.update_self, (hC_eq 0).1] using hΩ
    have h1_le : α' * p' 1 ≤ Real.log 2 := by
      have hΩ := (hmem.2 1).2.2 {0} (Finset.singleton_nonempty 0)
      simpa [Function.update_self, (hC_eq 1).1] using hΩ
    have hpay_orig : hybridExpectedPayoff g 0 αStar PStar = Real.log 2 := by
      simp only [hybridExpectedPayoff_def, Fin.sum_univ_two, g, αStar, PStar]; ring
    have hpay_dev :
        hybridExpectedPayoff g 0 (Function.update αStar 0 α') (Function.update PStar 0 p') ≤
          Real.log 2 := by
      simp only [hybridExpectedPayoff_def, Fin.sum_univ_two, Function.update_self, g]
      calc
        p' 0 * (α' * p' 0) + p' 1 * (α' * p' 1)
          ≤ p' 0 * Real.log 2 + p' 1 * Real.log 2 :=
            add_le_add (mul_le_mul_of_nonneg_left h0_le (hp'_nn 0))
              (mul_le_mul_of_nonneg_left h1_le (hp'_nn 1))
        _ = Real.log 2 := by rw [← add_mul, hp'_sum, one_mul]
    linarith
  refine ⟨hnash, fun θ μBar hμ u hrest ↦ ?_⟩
  have hsnd := congrArg (fun q : (Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ) ↦ q.2 0 0) hrest
  dsimp only [hybridEvoDynamics, Pi.zero_apply] at hsnd
  rw [gFunctionVectorField_eq_sum] at hsnd
  have hsum_eq :
      (∑ i' : Fin 1, PStar i' 0 * βStar i' 0) - C_N 0 = -(Real.log 2 / 2) := by
    rw [Fin.sum_univ_one, (hC_eq 0).2]
    dsimp [PStar, βStar, αStar]; ring
  have hprod_eq : PStar 0 0 * βStar 0 0 = Real.log 2 / 2 := by
    dsimp [PStar, βStar, αStar]; ring
  rw [hsum_eq, hprod_eq] at hsnd
  have hsq : μBar * (Real.log 2) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hsq with h0 | h0
  · exact hμ h0
  · exact hlog2_pos.ne' (sq_eq_zero_iff.mp h0)

end EvolutionaryGames

/-! ### Section 3.4: Numerical Examples (Two Users and Three Receivers) -/

section NumericalExamples

/-- Channel gains $h_{i1} = 0.1, h_{i2} = 0.2, h_{i3} = 0.3$ for both users $i \in \{1, 2\}$. -/
noncomputable def twoUserThreeRxGain : Fin 2 → Fin 3 → ℝ := fun _ ↦ ![1 / 10, 2 / 10, 3 / 10]
theorem twoUserThreeRxGain_def :
    twoUserThreeRxGain = fun _ ↦ ![1 / 10, 2 / 10, 3 / 10] := by rfl
/-- Transmission power $P_{ij} = 1\text{ mW}$ for all users and receivers. -/
def twoUserThreeRxPower : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 1
theorem twoUserThreeRxPower_def : twoUserThreeRxPower = fun _ _ ↦ 1 := by rfl
/-- Background noise variance $\sigma^2 = -20\text{ dBm} = 10^{-2}\text{ mW}$. -/
noncomputable def twoUserThreeRxNoise : ℝ := 1 / 100
theorem twoUserThreeRxNoise_def : twoUserThreeRxNoise = 1 / 100 := by rfl
/-- Predetermined rate vector $\alpha = [10, 20]^T$ in the first numerical experiment. -/
def twoUserThreeRxPredeterminedAlpha : Fin 2 → ℝ := ![10, 20]
theorem twoUserThreeRxPredeterminedAlpha_def :
    twoUserThreeRxPredeterminedAlpha = ![10, 20] := by rfl
/-- Initial channel-selection probability matrix $\mathbf{P}(0)$ in the hybrid experiment. -/
noncomputable def twoUserThreeRxInitP : Fin 2 → Fin 3 → ℝ :=
  ![![2 / 10, 3 / 10, 5 / 10], ![25 / 100, 50 / 100, 25 / 100]]
theorem twoUserThreeRxInitP_def :
    twoUserThreeRxInitP = ![![2 / 10, 3 / 10, 5 / 10], ![25 / 100, 50 / 100, 25 / 100]] := by rfl
/-- Initial rate vector $\alpha(0) = [0.2, 0.1]^T$ in the hybrid dynamics experiment. -/
noncomputable def twoUserThreeRxInitAlpha : Fin 2 → ℝ := ![2 / 10, 1 / 10]
theorem twoUserThreeRxInitAlpha_def : twoUserThreeRxInitAlpha = ![2 / 10, 1 / 10] := by rfl
/-- Convergence rate parameter $\bar{\mu} = 0.9$ in the hybrid dynamics experiment. -/
noncomputable def twoUserThreeRxMuBar : ℝ := 9 / 10
theorem twoUserThreeRxMuBar_def : twoUserThreeRxMuBar = 9 / 10 := by rfl
/-- Equilibrium channel-selection distribution $\mathbf{p}_1 = [1/3, 1/3, 1/3]^T$ of user $1$. -/
noncomputable def twoUserThreeRxEqP1 : Fin 3 → ℝ := fun _ ↦ 1 / 3
theorem twoUserThreeRxEqP1_def : twoUserThreeRxEqP1 = fun _ ↦ 1 / 3 := by rfl
/-- Equilibrium channel-selection distribution $\mathbf{p}_2 = [0.3484, 0.4847, 0.1669]^T$. -/
noncomputable def twoUserThreeRxEqP2 : Fin 3 → ℝ := ![3484 / 10000, 4847 / 10000, 1669 / 10000]
theorem twoUserThreeRxEqP2_def :
    twoUserThreeRxEqP2 = ![3484 / 10000, 4847 / 10000, 1669 / 10000] := by rfl

/-- The initial probability matrix $\mathbf{P}(0)$ belongs to $\mathcal{F}_2$. -/
theorem twoUserThreeRxInitP_mem_channelSimplexProfileSet :
    twoUserThreeRxInitP ∈ channelSimplexProfileSet := by
  rw [mem_channelSimplexProfileSet_iff]; intro i
  fin_cases i <;>
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [twoUserThreeRxInitP], ?_⟩ <;>
    norm_num [Fin.sum_univ_three, twoUserThreeRxInitP]

/-- The equilibrium channel-selection profile $[\mathbf{p}_1, \mathbf{p}_2]^T$ belongs to
$\mathcal{F}_2$. -/
theorem twoUserThreeRxEqP_mem_channelSimplexProfileSet :
    ![twoUserThreeRxEqP1, twoUserThreeRxEqP2] ∈ channelSimplexProfileSet := by
  rw [mem_channelSimplexProfileSet_iff]; intro i
  fin_cases i <;>
    refine ⟨fun j ↦ by fin_cases j <;> norm_num [twoUserThreeRxEqP1, twoUserThreeRxEqP2], ?_⟩ <;>
    norm_num [Fin.sum_univ_three, twoUserThreeRxEqP1, twoUserThreeRxEqP2]

private lemma half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : (1 : ℝ) / 2 ≤ Real.log x := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul; linarith
  calc
    (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log x := Real.log_le_log hexp_pos (hexp_le.trans hx)

/-- The initial state $(\alpha(0), \mathbf{P}(0))$ of the two-user, three-receiver hybrid dynamics
experiment lies in the joint feasible set $\mathcal{F}$. -/
theorem twoUserThreeRxInit_mem_hybridFeasibleSet :
    (twoUserThreeRxInitAlpha, twoUserThreeRxInitP) ∈
      hybridFeasibleSet
        (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise) := by
  refine ⟨twoUserThreeRxInitP_mem_channelSimplexProfileSet, fun j ↦ ?_⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [twoUserThreeRxInitAlpha],
    fun i ↦ mem_Icc_of_mem_channelSimplexProfileSet
      twoUserThreeRxInitP_mem_channelSimplexProfileSet i j, fun Ω hΩ ↦ ?_⟩
  have hterm_nonneg : ∀ i : Fin 2, 0 ≤ twoUserThreeRxInitAlpha i * twoUserThreeRxInitP i j :=
    fun i ↦ mul_nonneg (by fin_cases i <;> norm_num [twoUserThreeRxInitAlpha])
      (by fin_cases i <;> fin_cases j <;> norm_num [twoUserThreeRxInitP])
  have hsum_le_univ := Finset.sum_le_univ_sum_of_nonneg hterm_nonneg (s := Ω)
  have huniv_le_half :
      ∑ i : Fin 2, twoUserThreeRxInitAlpha i * twoUserThreeRxInitP i j ≤ 1 / 2 := by
    fin_cases j <;> norm_num [Fin.sum_univ_two, twoUserThreeRxInitAlpha, twoUserThreeRxInitP]
  obtain ⟨i₀, hi₀⟩ := hΩ
  have hsnr_nonneg : ∀ i ∈ Ω,
      0 ≤ twoUserThreeRxPower i j * twoUserThreeRxGain i j / twoUserThreeRxNoise := fun i _ ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [twoUserThreeRxPower, twoUserThreeRxGain, twoUserThreeRxNoise]
  have hsnr_ge_one :
      1 ≤ twoUserThreeRxPower i₀ j * twoUserThreeRxGain i₀ j / twoUserThreeRxNoise := by
    fin_cases i₀ <;> fin_cases j <;>
      norm_num [twoUserThreeRxPower, twoUserThreeRxGain, twoUserThreeRxNoise]
  have hsingle_le := Finset.single_le_sum hsnr_nonneg hi₀
  have hcap_ge_half : (1 : ℝ) / 2 ≤
      hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise j Ω := by
    rw [hybridSubsetCapacity_def]; exact half_le_log_of_two_le (by linarith)
  linarith

/-- Nonemptiness of the two-user, three-receiver joint feasible set $\mathcal{F}$. -/
theorem nonempty_twoUserThreeRx_hybridFeasibleSet :
    (hybridFeasibleSet
      (hybridSubsetCapacity
        twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise)).Nonempty :=
  ⟨(twoUserThreeRxInitAlpha, twoUserThreeRxInitP), twoUserThreeRxInit_mem_hybridFeasibleSet⟩

/-- Compactness of the rate-bounded two-user, three-receiver joint feasible set
$\mathcal{F} \cap
([0, R]^{\mathrm{Fin}\,2} \times \mathbb{R}^{\mathrm{Fin}\,2 \times \mathrm{Fin}\,3})$
for any rate bound $R \in \mathbb{R}$. -/
theorem isCompact_twoUserThreeRx_boundedHybridFeasibleSet (R : ℝ) :
    IsCompact
      (hybridFeasibleSet
        (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise) ∩
        {q : (Fin 2 → ℝ) × (Fin 2 → Fin 3 → ℝ) | ∀ i, q.1 i ∈ Set.Icc 0 R}) := by
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) R) ×ˢ
        (channelSimplexProfileSet : Set (Fin 2 → Fin 3 → ℝ))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_channelSimplexProfileSet
  have hclosed : IsClosed
      (hybridFeasibleSet
        (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise) ∩
        {q : (Fin 2 → ℝ) × (Fin 2 → Fin 3 → ℝ) | ∀ i, q.1 i ∈ Set.Icc 0 R}) := by
    refine (isClosed_hybridFeasibleSet _).inter ?_
    simp only [Set.mem_Icc, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const (by fun_prop)) (isClosed_le (by fun_prop) continuous_const)
  refine IsCompact.of_isClosed_subset hbox hclosed ?_
  rintro ⟨α, P⟩ ⟨⟨hP, _⟩, hα⟩; exact ⟨fun i _ ↦ hα i, hP⟩

/-- Reported equilibrium rate vector $\alpha = [15.87, 23.19]^T$ from Section 3.4. -/
noncomputable def twoUserThreeRxReportedEqAlpha : Fin 2 → ℝ := ![1587 / 100, 2319 / 100]

theorem twoUserThreeRxReportedEqAlpha_def :
    twoUserThreeRxReportedEqAlpha = ![1587 / 100, 2319 / 100] := by rfl

private lemma twoUserThreeRx_rate_le_nine {α : Fin 2 → ℝ} (hmem : α ∈ hybridRateFeasibleSet
    (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise))
    (i : Fin 2) : α i < 9 := by
  obtain ⟨P, hP, _, hcap⟩ := hmem
  have hexp9 : (7161 : ℝ) < Real.exp 9 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num) 7
    have h3 : (7765 / 400 : ℝ) ≤ Real.exp 3 := by
      have heval : ∑ i ∈ Finset.range 7, (3 : ℝ) ^ i / i.factorial = 7765 / 400 := by
        simp [Finset.sum_range_succ, Nat.factorial]; norm_num
      linarith
    have hcub : (7765 / 400 : ℝ) ^ 3 ≤ Real.exp 3 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h3 3
    rw [← Real.exp_nat_mul] at hcub; norm_num at hcub; linarith
  have hsum_single :
      ∑ j : Fin 3,
        hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise j {i} =
        Real.log 7161 := by
    have hvals :
        ∀ j : Fin 3,
          hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise j {i} =
            ![Real.log 11, Real.log 21, Real.log 31] j := fun j ↦ by
      fin_cases i <;> fin_cases j <;>
        norm_num [hybridSubsetCapacity_def, twoUserThreeRxPower, twoUserThreeRxGain,
          twoUserThreeRxNoise]
    simp_rw [Fin.sum_univ_three, hvals]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_lt : Real.log 7161 < 9 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 7161) hexp9
    rwa [Real.log_exp] at h
  have hα_le : α i ≤ ∑ j : Fin 3,
      hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise j {i} := by
    calc
      α i = α i * ∑ j : Fin 3, P i j := by rw [(hP i).2, mul_one]
      _ = ∑ j : Fin 3, α i * P i j := Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin 3,
          hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise j {i} :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa using (hcap j).2.2 {i} (Finset.singleton_nonempty i)
  linarith

/-- The predetermined rate vector $\alpha = [10, 20]^T$ in Section 3.4 lies outside
`hybridRateFeasibleSet` of the stated two-user three-receiver AWGN system, since any feasible rate
satisfies $\alpha_i \le \sum_{j=1}^3 C_{j,\{i\}} = \log 7161 < 9$. -/
theorem twoUserThreeRxPredeterminedAlpha_notMem_hybridRateFeasibleSet :
    twoUserThreeRxPredeterminedAlpha ∉ hybridRateFeasibleSet
      (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise) := by
  intro hmem
  have h0 := twoUserThreeRx_rate_le_nine hmem 0
  norm_num [twoUserThreeRxPredeterminedAlpha] at h0

/-- The reported equilibrium rate vector $\alpha = [15.87, 23.19]^T$ in Section 3.4 lies outside
`hybridRateFeasibleSet` of the stated two-user three-receiver AWGN system, since any feasible rate
satisfies $\alpha_i \le \sum_{j=1}^3 C_{j,\{i\}} = \log 7161 < 9$. -/
theorem twoUserThreeRxReportedEqAlpha_notMem_hybridRateFeasibleSet :
    twoUserThreeRxReportedEqAlpha ∉ hybridRateFeasibleSet
      (hybridSubsetCapacity twoUserThreeRxPower twoUserThreeRxGain twoUserThreeRxNoise) := by
  intro hmem
  have h0 := twoUserThreeRx_rate_le_nine hmem 0
  norm_num [twoUserThreeRxReportedEqAlpha] at h0

end NumericalExamples

end Papers.arxiv_1103_2496

