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

public import Papers.arxiv_1103_5405.FPDRecursion

/-!
# Separation Principle, Estimator–Controller Coupling, and Comparative Specializations

Formalization of the conditional future packet-delivery distribution `\eqref{eq:pkt_pred}`, the
separation principle between the network estimator and the FPD controller (`Sections 2.3, 4.1,
4.3`), the exact end-to-end coupling of the SIHS and GEIHS network estimators with the FPD
controller (`Sections 2.2, 3, 4.1`), and the comparative IID and ON controller specializations
(`Section 4.2`) from Phoebus Chen, Chithrupa Ramesh, and Karl H. Johansson, *Network Estimation
and Packet Delivery Prediction for Control over Wireless Mesh Networks* (`arXiv:1103.5405v1`),
proved under standard Lean axioms.

## Main declarations

- **Conditional Future Packet Delivery Distribution & Separation Principle**:
  `Papers.arxiv_1103_5405.appendSeq`, `Papers.arxiv_1103_5405.condFutureDist`,
  `Papers.arxiv_1103_5405.condFutureDist_nonneg`,
  `Papers.arxiv_1103_5405.isProbDist_condFutureDist`,
  `Papers.arxiv_1103_5405.prefixProb_condFutureDist`,
  `Papers.arxiv_1103_5405.condDeliverProb_condFutureDist`,
  `Papers.arxiv_1103_5405.fpdCostMatrix_eq_condFutureDist`,
  `Papers.arxiv_1103_5405.fpdCostScalar_eq_condFutureDist`,
  `Papers.arxiv_1103_5405.fpdGain_eq_condFutureDist`.
- **SIHS and GEIHS Estimator–Controller Coupling**:
  `Papers.arxiv_1103_5405.sihsJointDist`,
  `Papers.arxiv_1103_5405.isProbDist_sihsJointDist`,
  `Papers.arxiv_1103_5405.sihsPktPred_eq_condFutureDist`,
  `Papers.arxiv_1103_5405.fpdGain_sihsJointDist_eq_sihsPktPred`,
  `Papers.arxiv_1103_5405.geJointDist`,
  `Papers.arxiv_1103_5405.isProbDist_geJointDist`,
  `Papers.arxiv_1103_5405.gePktPred_eq_condFutureDist`,
  `Papers.arxiv_1103_5405.fpdGain_geJointDist_eq_gePktPred`.
- **Comparative Controller Specializations (`Section 4.2`)**:
  `Papers.arxiv_1103_5405.posSemidef_onCostMatrix`,
  `Papers.arxiv_1103_5405.posSemidef_iidCostMatrix`,
  `Papers.arxiv_1103_5405.alwaysOnDist`,
  `Papers.arxiv_1103_5405.isProbDist_alwaysOnDist`,
  `Papers.arxiv_1103_5405.iidBernoulliDist`,
  `Papers.arxiv_1103_5405.isProbDist_iidBernoulliDist`,
  `Papers.arxiv_1103_5405.fpdCostMatrix_alwaysOnDist_eq_onCostMatrix`,
  `Papers.arxiv_1103_5405.fpdGain_alwaysOnDist_eq_onGain`,
  `Papers.arxiv_1103_5405.fpdCostMatrix_iidBernoulliDist_eq_iidCostMatrix`,
  `Papers.arxiv_1103_5405.fpdGain_iidBernoulliDist_eq_iidGain`.

## Source correspondence

- `sections/problem_formulation.tex` (`\eqref{eq:pkt_pred}`, lines 240–321).
- `sections/network_estimator.tex` (`\label{sec:sl_net_est_pkt_pred}`, lines 25–285).
- `sections/controller_synthesis.tex` (`\label{Thm:fpd}`,
  Section 4.2 comparative controllers, lines 18–279).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_1103_5405

/-! ### Private Sequence-Splitting and Definitional Equation Helpers -/

section PrivateHelpers

private lemma prefixOf_apply_eq {N n : ℕ} (hn : n ≤ N) (ω : Fin N → Bool) (i : Fin n) :
    prefixOf hn ω i = ω (Fin.castLE hn i) := rfl

private lemma fpdGain_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k < N) (hist : Fin k → Bool) :
    fpdGain A B Rw Q0 Q1 Q2 pSeq hk hist =
      Matrix.lqrGain A B Q2
        (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + 1) (Nat.succ_le_of_lt hk)
          (Fin.snoc hist true)) := rfl

private lemma onGain_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N k : ℕ) :
    onGain A B Q0 Q1 Q2 N k = Matrix.lqrGain A B Q2 (onCostMatrix A B Q0 Q1 Q2 N (k + 1)) := rfl

private lemma iidGain_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    (piid : ℝ) (N k : ℕ) :
    iidGain A B Q0 Q1 Q2 piid N k =
      Matrix.lqrGain A B Q2 (iidCostMatrix A B Q0 Q1 Q2 piid N (k + 1)) := rfl

private lemma onCostMatrix_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N k : ℕ) :
    onCostMatrix A B Q0 Q1 Q2 N k = Matrix.riccatiIter A B Q1 Q2 Q0 (N - k) := rfl

private lemma sihsCondSeqLikelihood_eq {V : Type*} [Fintype V] [DecidableEq V]
    (net : MeshNetwork V) (genTime deadline : ℕ → ℕ) (k Hlen : ℕ)
    (seq : Fin Hlen → Bool) (H : Realization net) :
    sihsCondSeqLikelihood net genTime deadline k Hlen seq H =
      ∏ h : Fin Hlen, pktDeliveryMatch net genTime deadline (k + h) (seq h) H := rfl

private lemma sihsPktPred_eq {V : Type*} [Fintype V] [DecidableEq V]
    (net : MeshNetwork V) [Fintype (Realization net)] (genTime deadline : ℕ → ℕ)
    (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k Hlen : ℕ) (seq : Fin Hlen → Bool) :
    sihsPktPred net genTime deadline p obs k Hlen seq =
      ∑ H : Realization net,
        sihsCondSeqLikelihood net genTime deadline k Hlen seq H *
          sihsStateEst net genTime deadline p obs k H := rfl

private lemma sihsNormConst_eq {V : Type*} [Fintype V] [DecidableEq V]
    (net : MeshNetwork V) [Fintype (Realization net)] (genTime deadline : ℕ → ℕ)
    (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k : ℕ) :
    sihsNormConst net genTime deadline p obs k =
      ∑ H : Realization net,
        pktDeliveryMatch net genTime deadline k (obs k) H *
          sihsStateEst net genTime deadline p obs k H := rfl

private lemma geHmmPathWeight_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    (net : MeshNetwork V) (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) (k : ℕ) (seq : Fin 1 → Bool) (traj : Fin 1 → Realization net) :
    geHmmPathWeight net genTime deadline pu pd prior k 1 seq traj =
      pktDeliveryMatch net genTime deadline k (seq 0) (traj 0) * prior (traj 0) := rfl

private lemma geHmmPathWeight_succ_succ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (net : MeshNetwork V) (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) (k h : ℕ)
    (seq : Fin (h + 2) → Bool) (traj : Fin (h + 2) → Realization net) :
    geHmmPathWeight net genTime deadline pu pd prior k (h + 2) seq traj =
      pktDeliveryMatch net genTime deadline (k + h + 1) (seq (Fin.last (h + 1)))
          (traj (Fin.last (h + 1))) *
        geTopoTransition net pu pd (traj (Fin.castSucc (Fin.last h))) (traj (Fin.last (h + 1))) *
        geHmmPathWeight net genTime deadline pu pd prior k (h + 1)
          (Fin.init seq) (Fin.init traj) := rfl

private def appendFun {α : Type*} {k H : ℕ} (f : Fin k → α) (g : Fin H → α) : Fin (k + H) → α :=
  fun i ↦ if h : i.1 < k then f ⟨i.1, h⟩ else g ⟨i.1 - k, by omega⟩

private lemma appendFun_lt {α : Type*} {k H : ℕ} (f : Fin k → α) (g : Fin H → α)
    {i : Fin (k + H)} (hi : i.1 < k) : appendFun f g i = f ⟨i.1, hi⟩ := by
  simp [appendFun, hi]

private lemma appendFun_ge {α : Type*} {k H : ℕ} (f : Fin k → α) (g : Fin H → α)
    {i : Fin (k + H)} (hi : k ≤ i.1) : appendFun f g i = g ⟨i.1 - k, by omega⟩ := by
  have hnot : ¬ i.1 < k := by omega
  simp [appendFun, hnot]

private lemma fin_init_appendFun_one {α : Type*} {k : ℕ} (f : Fin k → α) (g : Fin 1 → α) :
    Fin.init (appendFun f g) = f := funext fun i ↦ appendFun_lt f g i.2

private lemma fin_init_appendFun_succ {α : Type*} {k r : ℕ}
    (f : Fin k → α) (g : Fin (r + 2) → α) :
    Fin.init (appendFun (H := r + 2) f g) = appendFun f (Fin.init g) := by
  funext i; by_cases h : i.1 < k <;> simp [Fin.init, appendFun, h]

private def splitSeqEquiv {α : Type*} {N k : ℕ} (hk : k ≤ N) :
    (Fin N → α) ≃ (Fin k → α) × (Fin (N - k) → α) where
  toFun ω := (fun i ↦ ω ⟨i.1, by omega⟩, fun j ↦ ω ⟨k + j.1, by omega⟩)
  invFun p := fun i ↦ if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - k, by omega⟩
  left_inv ω := funext fun i ↦ by
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg ω (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun j ↦ by
    have hnot : ¬ k + j.1 < k := by omega
    simp only [hnot, ↓reduceDIte]; exact congrArg p.2 (Fin.ext (by dsimp; omega)))

private lemma prefixProb_eq_sum_suffix {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) :
    prefixProb pSeq hk hist =
      ∑ fut : Fin (N - k) → Bool,
        pSeq (fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩) := by
  classical
  rw [prefixProb_def, ← (splitSeqEquiv hk).symm.sum_comp, Fintype.sum_prod_type]
  have hsimp : ∀ (p : (Fin k → Bool) × (Fin (N - k) → Bool)),
      prefixOf hk ((splitSeqEquiv hk).symm p) = p.1 := fun p ↦ funext fun i ↦ by
    rw [prefixOf_apply_eq]; simp [splitSeqEquiv, i.2]
  simp_rw [hsimp]
  rw [Finset.sum_eq_single hist]
  · simp [splitSeqEquiv]
  · intro hist' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ hist) h

private def finSumEquiv {N k : ℕ} (hk : k ≤ N) : Fin k ⊕ Fin (N - k) ≃ Fin N where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨k + j.1, by omega⟩
  invFun i := if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.2]
    | inr j =>
      have h : ¬ k + j.1 < k := by omega
      simp only [h, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)
  right_inv i := by
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

private lemma prod_fin_split {N k : ℕ} (hk : k ≤ N) (f : Fin N → ℝ) :
    (∏ i : Fin N, f i) =
      (∏ i : Fin k, f ⟨i.1, by omega⟩) * (∏ j : Fin (N - k), f ⟨k + j.1, by omega⟩) := by
  rw [← (finSumEquiv hk).prod_comp, Fintype.prod_sum_type]; rfl

private lemma posSemidef_transpose_mul_mul_aux {ι κ : Type*} [Finite κ] [Fintype ι]
    (M : Matrix ι κ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

end PrivateHelpers

/-! ### Conditional Future Packet Delivery Distribution and Separation Principle -/

section SeparationPrinciple

/-- Concatenation of a length-$k$ packet-delivery history `hist` with a length-$H$ future sequence
`fut` into a length-$(k + H)$ binary sequence. -/
def appendSeq {k H : ℕ} (hist : Fin k → Bool) (fut : Fin H → Bool) : Fin (k + H) → Bool :=
  fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩

/-- Definitional formula for `appendSeq`. -/
lemma appendSeq_def {k H : ℕ} (hist : Fin k → Bool) (fut : Fin H → Bool) :
    appendSeq hist fut =
      fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩ := by rfl

/-- Evaluation of `appendSeq` on an index in the prefix part `i.1 < k`. -/
@[simp]
theorem appendSeq_apply_lt {k H : ℕ} (hist : Fin k → Bool) (fut : Fin H → Bool)
    {i : Fin (k + H)} (hi : i.1 < k) : appendSeq hist fut i = hist ⟨i.1, hi⟩ := by
  simp [appendSeq, hi]

/-- Evaluation of `appendSeq` on an index in the suffix part `k ≤ i.1`. -/
@[simp]
theorem appendSeq_apply_ge {k H : ℕ} (hist : Fin k → Bool) (fut : Fin H → Bool)
    {i : Fin (k + H)} (hi : k ≤ i.1) : appendSeq hist fut i = fut ⟨i.1 - k, by omega⟩ := by
  have hnot : ¬ i.1 < k := by omega
  simp [appendSeq, hnot]

/-- Appending the empty sequence `Fin.elim0` to `hist` leaves `hist` unchanged. -/
@[simp]
theorem appendSeq_elim0 {k : ℕ} (hist : Fin k → Bool) :
    appendSeq hist (Fin.elim0 : Fin 0 → Bool) = hist :=
  funext fun i ↦ appendSeq_apply_lt hist Fin.elim0 i.2

/-- Appending `Fin.snoc fut b` agrees with `Fin.snoc (appendSeq hist fut) b`. -/
theorem appendSeq_snoc {k H : ℕ} (hist : Fin k → Bool) (fut : Fin H → Bool) (b : Bool) :
    appendSeq hist (Fin.snoc fut b) = Fin.snoc (appendSeq hist fut) b := by
  funext i
  by_cases hlast : i.1 = k + H
  · have hi : i = Fin.last (k + H) := Fin.ext (by simp [hlast])
    subst hi
    rw [appendSeq_apply_ge _ _ (by simp)]
    have hH : (⟨(Fin.last (k + H)).1 - k, by omega⟩ : Fin (H + 1)) = Fin.last H :=
      Fin.ext (by simp)
    rw [hH, Fin.snoc_last]
    exact (Fin.snoc_last (α := fun _ ↦ Bool) b (appendSeq hist fut)).symm
  · have hlt : i.1 < k + H := by omega
    have hi : i = (⟨i.1, hlt⟩ : Fin (k + H)).castSucc := Fin.ext rfl
    rw [hi, Fin.snoc_castSucc]
    by_cases hk : i.1 < k
    · rw [appendSeq_apply_lt _ _ (by simpa using hk), appendSeq_apply_lt _ _ (by simpa using hk)]
      exact congrArg hist (Fin.ext rfl)
    · have hge : k ≤ i.1 := by omega
      rw [appendSeq_apply_ge _ _ (by simpa using hge), appendSeq_apply_ge _ _ (by simpa using hge)]
      have hcast :
          (⟨(⟨i.1, hlt⟩ : Fin (k + H)).castSucc.1 - k, by omega⟩ : Fin (H + 1)) =
            (⟨i.1 - k, by omega⟩ : Fin H).castSucc := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]

/-- Conditional $(N - k)$-step future packet-delivery distribution
$f_{\vect{\nu}_{^k}^{_{N-1}}}(\vect{\tilde{\nu}}_{^0}^{_{N-k-1}}) =
\Pr(\vect{\nu}_{^k}^{_{N-1}} = \vect{\tilde{\nu}}_{^0}^{_{N-k-1}} \mid
\vect{\nu}_{^0}^{_{k-1}} = \mathrm{hist})$ (`\eqref{eq:pkt_pred}`). -/
noncomputable def condFutureDist {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) (fut : Fin (N - k) → Bool) : ℝ :=
  if 0 < prefixProb pSeq hk hist then
    pSeq (fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩) /
      prefixProb pSeq hk hist
  else 0

/-- Definitional formula for `condFutureDist`. -/
lemma condFutureDist_def {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) (fut : Fin (N - k) → Bool) :
    condFutureDist pSeq hk hist fut =
      if 0 < prefixProb pSeq hk hist then
        pSeq (fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩) /
          prefixProb pSeq hk hist
      else 0 := by rfl

/-- Nonnegativity of `condFutureDist` whenever `pSeq` is nonnegative. -/
theorem condFutureDist_nonneg {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ s, 0 ≤ pSeq s)
    {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool) (fut : Fin (N - k) → Bool) :
    0 ≤ condFutureDist pSeq hk hist fut := by
  rw [condFutureDist_def]
  split_ifs with hpos
  · exact div_nonneg (hp _) (le_of_lt hpos)
  · exact le_rfl

/-- Whenever `pSeq` is nonnegative and `hist` has positive prefix probability, `condFutureDist`
is a valid probability distribution on `Fin (N - k) → Bool`. -/
theorem isProbDist_condFutureDist {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ s, 0 ≤ pSeq s)
    {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool) (hpos : 0 < prefixProb pSeq hk hist) :
    ProbabilityTheory.IsProbDist (condFutureDist pSeq hk hist) := by
  refine ⟨condFutureDist_nonneg hp hk hist, ?_⟩
  simp only [condFutureDist_def, hpos, ↓reduceIte, ← Finset.sum_div]
  rw [← prefixProb_eq_sum_suffix pSeq hk hist]
  exact div_self (ne_of_gt hpos)

/-- Prefix marginal consistency of `condFutureDist`: for $j \le N - k$ and positive-probability
history `hist`, the prefix probability of `futHist` under `condFutureDist` equals the conditional
prefix ratio under `pSeq`. -/
theorem prefixProb_condFutureDist {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) (hpos : 0 < prefixProb pSeq hk hist)
    {j : ℕ} (hj : j ≤ N - k) (futHist : Fin j → Bool) :
    prefixProb (condFutureDist pSeq hk hist) hj futHist =
      prefixProb pSeq (by omega : k + j ≤ N) (appendSeq hist futHist) /
        prefixProb pSeq hk hist := by
  classical
  rw [prefixProb_eq_sum_suffix (condFutureDist pSeq hk hist) hj futHist,
    prefixProb_eq_sum_suffix pSeq (by omega : k + j ≤ N) (appendSeq hist futHist)]
  simp only [condFutureDist_def, hpos, ↓reduceIte, ← Finset.sum_div]
  congr 1
  have heqLen : N - k - j = N - (k + j) := by omega
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr heqLen) (Equiv.refl Bool)) _ _ fun tail ↦ ?_
  congr 1
  funext i
  by_cases h1 : i.1 < k
  · have h1' : i.1 < k + j := by omega
    simp [h1, h1', appendSeq]
  · by_cases h2 : i.1 < k + j
    · have h2' : i.1 - k < j := by omega
      simp [h1, h2, h2', appendSeq]
    · have h2' : ¬ i.1 - k < j := by omega
      simp only [h1, h2, h2', ↓reduceDIte, Equiv.arrowCongr_apply, finCongr_symm]
      exact congrArg tail (Fin.ext (by simp; omega))

/-- One-step conditional delivery probability under `condFutureDist` agrees with `condDeliverProb`
under the full joint distribution `pSeq` along the concatenated history `appendSeq hist futHist`. -/
theorem condDeliverProb_condFutureDist {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) (hpos : 0 < prefixProb pSeq hk hist)
    {j : ℕ} (hj : j < N - k) (futHist : Fin j → Bool) (b : Bool) :
    condDeliverProb (condFutureDist pSeq hk hist) hj futHist b =
      condDeliverProb pSeq (by omega : k + j < N) (appendSeq hist futHist) b := by
  rw [condDeliverProb_def, condDeliverProb_def,
    prefixProb_condFutureDist pSeq hk hist hpos (le_of_lt hj) futHist,
    prefixProb_condFutureDist pSeq hk hist hpos (Nat.succ_le_of_lt hj) (Fin.snoc futHist b),
    appendSeq_snoc]
  have hiff :
      0 < prefixProb pSeq (by omega : k + j ≤ N) (appendSeq hist futHist) /
          prefixProb pSeq hk hist ↔
        0 < prefixProb pSeq (by omega : k + j ≤ N) (appendSeq hist futHist) :=
    div_pos_iff_of_pos_right hpos
  by_cases h : 0 < prefixProb pSeq (by omega : k + j ≤ N) (appendSeq hist futHist)
  · have h' := hiff.mpr h
    simp only [h, h', ↓reduceIte]
    exact div_div_div_cancel_right₀ (ne_of_gt hpos) _ _
  · have h' : ¬ 0 < prefixProb pSeq (by omega : k + j ≤ N) (appendSeq hist futHist) /
        prefixProb pSeq hk hist := fun hc ↦ h (hiff.mp hc)
    simp only [h, h', ↓reduceIte]

section FPDSeparation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Section 4.3 Separation Principle (Cost-to-Go Matrix)**: for any sample time $k \le N$ with
positive-probability past history `hist` and any future offset $j \le N - k$, the $(N - k)$-horizon
FPD cost-to-go matrix computed purely from the conditional future prediction
`condFutureDist pSeq hk hist` coincides identically with the full $N$-horizon cost-to-go matrix at
step $k + j$ and history `appendSeq hist futHist`. -/
theorem fpdCostMatrix_eq_condFutureDist (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool) (hpos : 0 < prefixProb pSeq hk hist)
    (j : ℕ) (hj : j ≤ N - k) (futHist : Fin j → Bool) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) j hj futHist =
      fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + j) (by omega) (appendSeq hist futHist) := by
  suffices h : ∀ (d j : ℕ) (hd : d + j = N - k) (futHist : Fin j → Bool),
      fpdCostMatrix A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) j (by omega) futHist =
        fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + j) (by omega) (appendSeq hist futHist) from
    h (N - k - j) j (Nat.sub_add_cancel hj) futHist
  intro d
  induction d with
  | zero =>
    intro j hd futHist
    have hjN : j = N - k := by omega
    have hkjN : k + j = N := by omega
    subst hjN
    have h1 : fpdCostMatrix A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) (N - k) le_rfl futHist =
        Q0 := fpdCostMatrix_terminal A B Rw Q0 Q1 Q2 _ futHist
    have h2 : ∀ (m : ℕ) (hm : m = N) (g : Fin m → Bool),
        fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq m (le_of_eq hm) g = Q0 := by
      intro m hm; subst hm; intro g; exact fpdCostMatrix_terminal A B Rw Q0 Q1 Q2 pSeq g
    rw [h1, h2 (k + (N - k)) hkjN (appendSeq hist futHist)]
  | succ d ih =>
    intro j hd futHist
    have hlt : j < N - k := by omega
    have hkjlt : k + j < N := by omega
    rw [fpdCostMatrix_step A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) hlt futHist,
      fpdCostMatrix_step A B Rw Q0 Q1 Q2 pSeq hkjlt (appendSeq hist futHist),
      fpdCondExpMatrix_def, fpdCondExpMatrix_def,
      condDeliverProb_condFutureDist pSeq hk hist hpos hlt futHist true,
      condDeliverProb_condFutureDist pSeq hk hist hpos hlt futHist false]
    have h1 := ih (j + 1) (by omega) (Fin.snoc futHist true)
    have h0 := ih (j + 1) (by omega) (Fin.snoc futHist false)
    rw [appendSeq_snoc] at h1 h0
    rw [h1, h0]
    rfl

/-- **Section 4.3 Separation Principle (Cost-to-Go Scalar)**: for any sample time $k \le N$ with
positive-probability past history `hist` and any future offset $j \le N - k$, the $(N - k)$-horizon
FPD affine cost scalar computed purely from `condFutureDist pSeq hk hist` coincides identically with
the full $N$-horizon affine cost scalar at step $k + j$ and history `appendSeq hist futHist`. -/
theorem fpdCostScalar_eq_condFutureDist (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {k : ℕ} (hk : k ≤ N) (hist : Fin k → Bool) (hpos : 0 < prefixProb pSeq hk hist)
    (j : ℕ) (hj : j ≤ N - k) (futHist : Fin j → Bool) :
    fpdCostScalar A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) j hj futHist =
      fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (k + j) (by omega) (appendSeq hist futHist) := by
  suffices h : ∀ (d j : ℕ) (hd : d + j = N - k) (futHist : Fin j → Bool),
      fpdCostScalar A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) j (by omega) futHist =
        fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (k + j) (by omega) (appendSeq hist futHist) from
    h (N - k - j) j (Nat.sub_add_cancel hj) futHist
  intro d
  induction d with
  | zero =>
    intro j hd futHist
    have hjN : j = N - k := by omega
    have hkjN : k + j = N := by omega
    subst hjN
    have h1 : fpdCostScalar A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) (N - k) le_rfl futHist =
        0 := fpdCostScalar_terminal A B Rw Q0 Q1 Q2 _ futHist
    have h2 : ∀ (m : ℕ) (hm : m = N) (g : Fin m → Bool),
        fpdCostScalar A B Rw Q0 Q1 Q2 pSeq m (le_of_eq hm) g = 0 := by
      intro m hm; subst hm; intro g; exact fpdCostScalar_terminal A B Rw Q0 Q1 Q2 pSeq g
    rw [h1, h2 (k + (N - k)) hkjN (appendSeq hist futHist)]
  | succ d ih =>
    intro j hd futHist
    have hlt : j < N - k := by omega
    have hkjlt : k + j < N := by omega
    rw [fpdCostScalar_step A B Rw Q0 Q1 Q2 (condFutureDist pSeq hk hist) hlt futHist,
      fpdCostScalar_step A B Rw Q0 Q1 Q2 pSeq hkjlt (appendSeq hist futHist),
      fpdCondExpMatrix_def, fpdCondExpMatrix_def, fpdCondExpScalar_def, fpdCondExpScalar_def,
      condDeliverProb_condFutureDist pSeq hk hist hpos hlt futHist true,
      condDeliverProb_condFutureDist pSeq hk hist hpos hlt futHist false]
    have hM1 := fpdCostMatrix_eq_condFutureDist A B Rw Q0 Q1 Q2 pSeq hk hist hpos
      (j + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc futHist true)
    have hM0 := fpdCostMatrix_eq_condFutureDist A B Rw Q0 Q1 Q2 pSeq hk hist hpos
      (j + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc futHist false)
    have hs1 := ih (j + 1) (by omega) (Fin.snoc futHist true)
    have hs0 := ih (j + 1) (by omega) (Fin.snoc futHist false)
    rw [appendSeq_snoc] at hM1 hM0 hs1 hs0
    rw [hM1, hM0, hs1, hs0]
    rfl

/-- **Section 4.3 Separation Principle (Optimal Feedback Gain)**: at sample time $k < N$ with
positive-probability past history `hist`, the optimal FPD gain $L_k$ depends on the network model
and past delivery observations exclusively through the $(N - k)$-step conditional future
packet-delivery distribution `condFutureDist pSeq (le_of_lt hk) hist`. -/
theorem fpdGain_eq_condFutureDist (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {k : ℕ} (hk : k < N) (hist : Fin k → Bool)
    (hpos : 0 < prefixProb pSeq (le_of_lt hk) hist) :
    fpdGain A B Rw Q0 Q1 Q2 pSeq hk hist =
      fpdGain A B Rw Q0 Q1 Q2 (condFutureDist pSeq (le_of_lt hk) hist)
        (Nat.sub_pos_of_lt hk) Fin.elim0 := by
  rw [fpdGain_eq, fpdGain_eq]
  congr 1
  have hmat := fpdCostMatrix_eq_condFutureDist A B Rw Q0 Q1 Q2 pSeq (le_of_lt hk) hist hpos
    1 (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hk)) (Fin.snoc Fin.elim0 true)
  rw [appendSeq_snoc, appendSeq_elim0] at hmat
  exact hmat.symm

end FPDSeparation

end SeparationPrinciple

/-! ### Exact End-to-End Network Estimator to FPD Controller Coupling -/

section EstimatorCoupling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full-horizon $N$-step joint packet-delivery distribution induced by the SIHS network model
prior to any observations (`k = 0`). -/
noncomputable def sihsJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (N : ℕ) : (Fin N → Bool) → ℝ :=
  sihsPktPred net genTime deadline p (fun _ ↦ false) 0 N

/-- Definitional formula for `sihsJointDist`. -/
lemma sihsJointDist_def (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (N : ℕ) :
    sihsJointDist net genTime deadline p N =
      sihsPktPred net genTime deadline p (fun _ ↦ false) 0 N := by rfl

/-- `sihsJointDist` is a valid probability distribution on `Fin N → Bool` when $p_e \in [0, 1]$. -/
theorem isProbDist_sihsJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {p : net.graph.arcSet → ℝ}
    (hp0 : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (N : ℕ) :
    ProbabilityTheory.IsProbDist (sihsJointDist net genTime deadline p N) :=
  isProbDist_sihsPktPred net genTime deadline p (fun _ ↦ false) 0 N
    (isProbDist_sihsInitEst net hp0 hp1)

private lemma sihsCondSeqLikelihood_join (net : MeshNetwork V)
    (genTime deadline : ℕ → ℕ) {N k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) (fut : Fin (N - k) → Bool) (H : Realization net) :
    sihsCondSeqLikelihood net genTime deadline 0 N
        (fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩) H =
      (∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (hist i) H) *
        sihsCondSeqLikelihood net genTime deadline k (N - k) fut H := by
  rw [sihsCondSeqLikelihood_eq, sihsCondSeqLikelihood_eq, prod_fin_split hk]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnot : ¬ k + j.1 < k := by omega
    simp only [Nat.zero_add, hnot, ↓reduceDIte]
    exact congrArg (fun x ↦ pktDeliveryMatch net genTime deadline (k + j.1) (fut x) H)
      (Fin.ext (by dsimp; omega))

private lemma prefixProb_sihsJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) {N k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) :
    prefixProb (sihsJointDist net genTime deadline p N) hk hist =
      ∑ H : Realization net,
        (∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (hist i) H) *
          sihsInitEst net p H := by
  rw [prefixProb_eq_sum_suffix]
  simp_rw [sihsJointDist_def, sihsPktPred_eq, sihsStateEst_zero,
    sihsCondSeqLikelihood_join net genTime deadline hk hist]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  calc
    (∑ fut : Fin (N - k) → Bool,
        (∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (hist i) H) *
          sihsCondSeqLikelihood net genTime deadline k (N - k) fut H * sihsInitEst net p H)
      = (∑ fut : Fin (N - k) → Bool,
          sihsCondSeqLikelihood net genTime deadline k (N - k) fut H) *
        ((∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (hist i) H) *
          sihsInitEst net p H) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (hist i) H) *
        sihsInitEst net p H := by
      rw [sihsCondSeqLikelihood_sum_eq_one, one_mul]

private lemma sum_sihsPosteriorDenom_eq_prod_sihsNormConst (net : MeshNetwork V)
    [Fintype (Realization net)] (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ)
    (obs : ℕ → Bool) (k : ℕ)
    (hZ : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j) :
    (∑ H : Realization net,
        (∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H) *
          sihsInitEst net p H) =
      ∏ j ∈ Finset.range k, sihsNormConst net genTime deadline p obs j := by
  induction k with
  | zero => simp [sihsInitEst_sum_eq_one]
  | succ k ih =>
    have hZk : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j :=
      fun j hj ↦ hZ j (Nat.lt_succ_of_lt hj)
    set D : ℝ := ∑ H : Realization net,
      (∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H) *
        sihsInitEst net p H
    have hDpos : 0 < D := by
      rw [show D = _ from rfl, ih hZk]
      exact Finset.prod_pos fun j hj ↦ hZk j (Finset.mem_range.mp hj)
    have hnorm :
        sihsNormConst net genTime deadline p obs k =
          (∑ H : Realization net,
              (∏ j ∈ Finset.range (k + 1), pktDeliveryMatch net genTime deadline j (obs j) H) *
                sihsInitEst net p H) / D := by
      rw [sihsNormConst_eq]
      simp_rw [sihsStateEst_eq_bayes_posterior net genTime deadline p obs k hZk]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [Finset.prod_range_succ, mul_div_assoc']; congr 1; ring
    rw [Finset.prod_range_succ, ← ih hZk, hnorm, mul_div_cancel₀ _ (ne_of_gt hDpos)]

/-- **Exact SIHS Estimator–Predictor Coupling (`Sections 2.2, 3.1`)**: whenever all past
normalization constants $Z_0, \dots, Z_{k-1}$ are positive, the SIHS $(N - k)$-step packet-delivery
prediction `sihsPktPred` at time $k \le N$ equals the exact conditional future distribution
`condFutureDist` of `sihsJointDist` given past observations $\vect{\mathcal{V}}_{^0}^{_{k-1}}$. -/
theorem sihsPktPred_eq_condFutureDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    {N k : ℕ} (hk : k ≤ N)
    (hZ : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j) :
    sihsPktPred net genTime deadline p obs k (N - k) =
      condFutureDist (sihsJointDist net genTime deadline p N) hk (fun i : Fin k ↦ obs i.1) := by
  have hpre :
      prefixProb (sihsJointDist net genTime deadline p N) hk (fun i : Fin k ↦ obs i.1) =
        ∑ H : Realization net,
          (∏ j ∈ Finset.range k, pktDeliveryMatch net genTime deadline j (obs j) H) *
            sihsInitEst net p H := by
    rw [prefixProb_sihsJointDist]
    exact Finset.sum_congr rfl fun H _ ↦ by
      rw [Fin.prod_univ_eq_prod_range (fun j ↦ pktDeliveryMatch net genTime deadline j (obs j) H)]
  have hpos :
      0 < prefixProb (sihsJointDist net genTime deadline p N) hk (fun i : Fin k ↦ obs i.1) := by
    rw [hpre, sum_sihsPosteriorDenom_eq_prod_sihsNormConst net genTime deadline p obs k hZ]
    exact Finset.prod_pos fun j hj ↦ hZ j (Finset.mem_range.mp hj)
  funext fut
  rw [condFutureDist_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hpre,
    sihsJointDist_def, sihsPktPred_eq, sihsPktPred_eq, sihsStateEst_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [sihsCondSeqLikelihood_join net genTime deadline hk (fun i : Fin k ↦ obs i.1) fut H,
    sihsStateEst_eq_bayes_posterior net genTime deadline p obs k hZ H,
    Fin.prod_univ_eq_prod_range (fun j ↦ pktDeliveryMatch net genTime deadline j (obs j) H)]
  ring

/-- **End-to-End SIHS–FPD Separation Corollary**: at sample time $k < N$, the optimal FPD feedback
gain under the full SIHS joint packet-delivery distribution equals the FPD gain computed purely from
the SIHS network estimator's $(N - k)$-step prediction `sihsPktPred`. -/
theorem fpdGain_sihsJointDist_eq_sihsPktPred {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (p : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    {N k : ℕ} (hk : k < N)
    (hZ : ∀ j < k, 0 < sihsNormConst net genTime deadline p obs j) :
    fpdGain A B Rw Q0 Q1 Q2 (sihsJointDist net genTime deadline p N) hk (fun i : Fin k ↦ obs i.1) =
      fpdGain A B Rw Q0 Q1 Q2 (sihsPktPred net genTime deadline p obs k (N - k))
        (Nat.sub_pos_of_lt hk) Fin.elim0 := by
  have hpos :
      0 < prefixProb (sihsJointDist net genTime deadline p N) (le_of_lt hk)
        (fun i : Fin k ↦ obs i.1) := by
    rw [prefixProb_sihsJointDist]
    have hprod :
        (∑ H : Realization net,
            (∏ i : Fin k, pktDeliveryMatch net genTime deadline i.1 (obs i.1) H) *
              sihsInitEst net p H) =
          ∏ j ∈ Finset.range k, sihsNormConst net genTime deadline p obs j := by
      rw [← sum_sihsPosteriorDenom_eq_prod_sihsNormConst net genTime deadline p obs k hZ]
      exact Finset.sum_congr rfl fun H _ ↦ by
        rw [Fin.prod_univ_eq_prod_range (fun j ↦ pktDeliveryMatch net genTime deadline j (obs j) H)]
    rw [hprod]
    exact Finset.prod_pos fun j hj ↦ hZ j (Finset.mem_range.mp hj)
  rw [fpdGain_eq_condFutureDist A B Rw Q0 Q1 Q2 _ hk _ hpos,
    ← sihsPktPred_eq_condFutureDist net genTime deadline p obs (le_of_lt hk) hZ]

/-- Full-horizon $N$-step joint packet-delivery distribution induced by the GEIHS network model
prior to any observations (`k = 0`). -/
noncomputable def geJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (N : ℕ) : (Fin N → Bool) → ℝ :=
  gePktPred net genTime deadline pu pd (fun _ ↦ false) 0 N

/-- Definitional formula for `geJointDist`. -/
lemma geJointDist_def (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (N : ℕ) :
    geJointDist net genTime deadline pu pd N =
      gePktPred net genTime deadline pu pd (fun _ ↦ false) 0 N := by rfl

/-- `geJointDist` is a valid probability distribution on `Fin N → Bool` under valid Gilbert–Elliott
link parameters. -/
theorem isProbDist_geJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) {pu pd : net.graph.arcSet → ℝ}
    (hpu0 : ∀ e, 0 ≤ pu e) (hpu1 : ∀ e, pu e ≤ 1)
    (hpd0 : ∀ e, 0 ≤ pd e) (hpd1 : ∀ e, pd e ≤ 1) (hpos : ∀ e, 0 < pu e + pd e) (N : ℕ) :
    ProbabilityTheory.IsProbDist (geJointDist net genTime deadline pu pd N) :=
  isProbDist_gePktPred net genTime deadline hpu0 hpu1 hpd0 hpd1 (fun _ ↦ false) 0 N
    (isProbDist_geInitPredEst net hpu0 hpd0 hpos)

private lemma geHmmPathWeight_factor_prior (net : MeshNetwork V)
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) (k : ℕ) :
    ∀ (r : ℕ) (seq : Fin (r + 1) → Bool) (traj : Fin (r + 1) → Realization net),
      geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq traj =
        geHmmPathWeight net genTime deadline pu pd (fun _ ↦ 1) k (r + 1) seq traj *
          prior (traj 0) := by
  intro r
  induction r with
  | zero => intro seq traj; rw [geHmmPathWeight_one_eq, geHmmPathWeight_one_eq, mul_one]
  | succ r ih =>
    intro seq traj
    rw [geHmmPathWeight_succ_succ_eq, geHmmPathWeight_succ_succ_eq,
      ih (Fin.init seq) (Fin.init traj)]
    have h0 : Fin.init traj 0 = traj 0 := rfl
    rw [h0]; ring

private lemma sum_geHmmPathWeight_eq_sum_prior (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) (k : ℕ) :
    ∀ (r : ℕ),
      (∑ seq : Fin (r + 1) → Bool, ∑ traj : Fin (r + 1) → Realization net,
          geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq traj) =
        ∑ H : Realization net, prior H := by
  intro r
  induction r with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
    have h2 : ∀ b : Bool,
        (∑ traj : Fin 1 → Realization net,
            geHmmPathWeight net genTime deadline pu pd prior k 1
              ((Equiv.funUnique (Fin 1) Bool).symm b) traj) =
          ∑ H : Realization net, pktDeliveryMatch net genTime deadline k b H * prior H := fun b ↦
      (Equiv.funUnique (Fin 1) (Realization net)).sum_comp
        (fun H : Realization net ↦ pktDeliveryMatch net genTime deadline k b H * prior H)
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ ↦ by
      rw [← Finset.sum_mul, pktDeliveryMatch_sum_fintype_bool, one_mul]
  | succ r ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (r + 2) ↦ Bool)).sum_comp]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcollapse : ∀ (seq₀ : Fin (r + 1) → Bool),
        (∑ b : Bool, ∑ traj : Fin (r + 2) → Realization net,
            geHmmPathWeight net genTime deadline pu pd prior k (r + 2) (Fin.snoc seq₀ b) traj) =
          ∑ traj₀ : Fin (r + 1) → Realization net,
            geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq₀ traj₀ := by
      intro seq₀
      have hsplit : ∀ b : Bool,
          (∑ traj : Fin (r + 2) → Realization net,
              geHmmPathWeight net genTime deadline pu pd prior k (r + 2) (Fin.snoc seq₀ b) traj) =
            ∑ Hlast : Realization net, ∑ traj₀ : Fin (r + 1) → Realization net,
              pktDeliveryMatch net genTime deadline (k + r + 1) b Hlast *
                geTopoTransition net pu pd (traj₀ (Fin.last r)) Hlast *
                geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq₀ traj₀ := by
        intro b
        rw [← (Fin.snocEquiv (fun _ : Fin (r + 2) ↦ Realization net)).sum_comp]
        simp only [Fin.snocEquiv_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Hlast _ ↦ Finset.sum_congr rfl fun traj₀ _ ↦ ?_
        rw [geHmmPathWeight_succ_succ_eq]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      have h1 :
          (∑ Hlast : Realization net, ∑ b : Bool, ∑ traj₀ : Fin (r + 1) → Realization net,
              pktDeliveryMatch net genTime deadline (k + r + 1) b Hlast *
                geTopoTransition net pu pd (traj₀ (Fin.last r)) Hlast *
                geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq₀ traj₀) =
            ∑ Hlast : Realization net, ∑ traj₀ : Fin (r + 1) → Realization net,
              geTopoTransition net pu pd (traj₀ (Fin.last r)) Hlast *
                geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq₀ traj₀ := by
        refine Finset.sum_congr rfl fun Hlast _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun traj₀ _ ↦ by
          calc
            _ = (∑ b : Bool, pktDeliveryMatch net genTime deadline (k + r + 1) b Hlast) *
                (geTopoTransition net pu pd (traj₀ (Fin.last r)) Hlast *
                  geHmmPathWeight net genTime deadline pu pd prior k (r + 1) seq₀ traj₀) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = _ := by rw [pktDeliveryMatch_sum_fintype_bool, one_mul]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun traj₀ _ ↦ by
        rw [← Finset.sum_mul, geTopoTransition_sum_eq_one, one_mul]
    simp_rw [hcollapse]
    exact ih

private lemma geHmmPathWeight_split (net : MeshNetwork V)
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) (m : ℕ) :
    ∀ (r : ℕ) (seq1 : Fin (m + 1) → Bool) (seq2 : Fin (r + 1) → Bool)
      (traj1 : Fin (m + 1) → Realization net) (traj2 : Fin (r + 1) → Realization net),
      geHmmPathWeight net genTime deadline pu pd prior 0 (m + 1 + (r + 1))
          (appendFun seq1 seq2) (appendFun traj1 traj2) =
        geHmmPathWeight net genTime deadline pu pd (fun _ ↦ 1) (m + 1) (r + 1) seq2 traj2 *
          geTopoTransition net pu pd (traj1 (Fin.last m)) (traj2 0) *
          geHmmPathWeight net genTime deadline pu pd prior 0 (m + 1) seq1 traj1 := by
  intro r
  induction r with
  | zero =>
    intro seq1 seq2 traj1 traj2
    rw [geHmmPathWeight_succ_succ_eq (h := m), geHmmPathWeight_one_eq,
      fin_init_appendFun_one, fin_init_appendFun_one]
    have h1 : appendFun seq1 seq2 (Fin.last (m + 1)) = seq2 0 := by
      rw [appendFun_ge _ _ (by simp)]; exact congrArg seq2 (Fin.ext (by simp))
    have h2 : appendFun traj1 traj2 (Fin.last (m + 1)) = traj2 0 := by
      rw [appendFun_ge _ _ (by simp)]; exact congrArg traj2 (Fin.ext (by simp))
    have h3 : appendFun traj1 traj2 (Fin.castSucc (Fin.last m)) = traj1 (Fin.last m) := by
      rw [appendFun_lt _ _ (by simp)]; exact congrArg traj1 (Fin.ext (by simp))
    rw [h1, h2, h3, Nat.zero_add, mul_one]
  | succ r ih =>
    intro seq1 seq2 traj1 traj2
    have hL :
        geHmmPathWeight net genTime deadline pu pd prior 0 (m + 1 + (r + 2))
            (appendFun seq1 seq2) (appendFun traj1 traj2) =
          pktDeliveryMatch net genTime deadline (0 + (m + 1 + r) + 1)
              (appendFun seq1 seq2 (Fin.last (m + 1 + r + 1)))
              (appendFun traj1 traj2 (Fin.last (m + 1 + r + 1))) *
            geTopoTransition net pu pd
              (appendFun traj1 traj2 (Fin.castSucc (Fin.last (m + 1 + r))))
              (appendFun traj1 traj2 (Fin.last (m + 1 + r + 1))) *
            geHmmPathWeight net genTime deadline pu pd prior 0 (m + 1 + (r + 1))
              (Fin.init (appendFun (H := r + 2) seq1 seq2))
              (Fin.init (appendFun (H := r + 2) traj1 traj2)) :=
      geHmmPathWeight_succ_succ_eq net genTime deadline pu pd prior 0 (m + 1 + r)
        (appendFun (k := m + 1) (H := r + 2) seq1 seq2)
        (appendFun (k := m + 1) (H := r + 2) traj1 traj2)
    rw [hL, geHmmPathWeight_succ_succ_eq (h := r), fin_init_appendFun_succ, fin_init_appendFun_succ,
      ih seq1 (Fin.init seq2) traj1 (Fin.init traj2)]
    have h1 : appendFun seq1 seq2 (Fin.last (m + 1 + r + 1)) = seq2 (Fin.last (r + 1)) := by
      rw [appendFun_ge _ _ (by simp; omega)]; exact congrArg seq2 (Fin.ext (by simp; omega))
    have h2 : appendFun traj1 traj2 (Fin.last (m + 1 + r + 1)) = traj2 (Fin.last (r + 1)) := by
      rw [appendFun_ge _ _ (by simp; omega)]; exact congrArg traj2 (Fin.ext (by simp; omega))
    have h3 : appendFun traj1 traj2 (Fin.castSucc (Fin.last (m + 1 + r))) =
        traj2 (Fin.castSucc (Fin.last r)) := by
      rw [appendFun_ge _ _ (by simp)]; exact congrArg traj2 (Fin.ext (by simp))
    have h0 : Fin.init traj2 0 = traj2 0 := rfl
    rw [h1, h2, h3, h0, Nat.zero_add]
    ring

private lemma geHmmPathWeight_congr (net : MeshNetwork V)
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ)
    (prior : Realization net → ℝ) {n1 n2 : ℕ} (heq : n1 = n2)
    (s1 : Fin n1 → Bool) (s2 : Fin n2 → Bool)
    (t1 : Fin n1 → Realization net) (t2 : Fin n2 → Realization net)
    (hs : ∀ i : Fin n1, s1 i = s2 (finCongr heq i))
    (ht : ∀ i : Fin n1, t1 i = t2 (finCongr heq i)) :
    geHmmPathWeight net genTime deadline pu pd prior 0 n1 s1 t1 =
      geHmmPathWeight net genTime deadline pu pd prior 0 n2 s2 t2 := by
  subst heq
  simp only [finCongr_refl, Equiv.refl_apply] at hs ht
  rw [funext hs, funext ht]

private lemma geJointDist_append_split (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (m r : ℕ)
    (seq1 : Fin (m + 1) → Bool) (seq2 : Fin (r + 1) → Bool) :
    geJointDist net genTime deadline pu pd (m + 1 + (r + 1)) (appendFun seq1 seq2) =
      ∑ traj1 : Fin (m + 1) → Realization net, ∑ traj2 : Fin (r + 1) → Realization net,
        geHmmPathWeight net genTime deadline pu pd (fun _ ↦ 1) (m + 1) (r + 1) seq2 traj2 *
          geTopoTransition net pu pd (traj1 (Fin.last m)) (traj2 0) *
          geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd) 0 (m + 1)
            seq1 traj1 := by
  rw [geJointDist_def, gePktPred_eq_hmm_path_sum, gePredEst_zero]
  have hk : m + 1 ≤ m + 1 + (r + 1) := by omega
  rw [← (splitSeqEquiv hk).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun traj1 _ ↦ ?_
  have hsub : m + 1 + (r + 1) - (m + 1) = r + 1 := Nat.add_sub_cancel_left (m + 1) (r + 1)
  refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hsub) (Equiv.refl (Realization net)))
    _ _ fun traj2 ↦ ?_
  have htraj : (splitSeqEquiv hk).symm (traj1, traj2) =
      appendFun traj1 (Equiv.arrowCongr (finCongr hsub) (Equiv.refl (Realization net)) traj2) := by
    funext i
    by_cases h : i.1 < m + 1
    · simp only [splitSeqEquiv, Equiv.coe_fn_symm_mk, appendFun, h, ↓reduceDIte]
    · simp only [splitSeqEquiv, Equiv.coe_fn_symm_mk, appendFun, h, ↓reduceDIte,
        Equiv.arrowCongr_apply, finCongr_symm]
      exact congrArg traj2 (Fin.ext (by simp))
  rw [htraj]
  exact geHmmPathWeight_split net genTime deadline pu pd (geInitPredEst net pu pd) m r
    seq1 seq2 traj1 _

private lemma prefixProb_geJointDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) {N k : ℕ} (hk : k ≤ N)
    (hist : Fin k → Bool) :
    prefixProb (geJointDist net genTime deadline pu pd N) hk hist =
      ∑ traj1 : Fin k → Realization net,
        geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd) 0 k hist traj1 := by
  obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [prefixProb_eq_sum_suffix]
  have hsub : k + H - k = H := Nat.add_sub_cancel_left k H
  have hsum :
      (∑ fut : Fin (k + H - k) → Bool,
          geJointDist net genTime deadline pu pd (k + H)
            (fun i ↦ if h : i.1 < k then hist ⟨i.1, h⟩ else fut ⟨i.1 - k, by omega⟩)) =
        ∑ seq2 : Fin H → Bool,
          geJointDist net genTime deadline pu pd (k + H) (appendFun hist seq2) :=
    Fintype.sum_equiv (Equiv.arrowCongr (finCongr hsub) (Equiv.refl Bool)) _ _ fun _ ↦ by congr 1
  rw [hsum]
  cases k with
  | zero =>
    conv_rhs => rw [Fintype.sum_unique]
    change (∑ seq2 : Fin H → Bool, geJointDist net genTime deadline pu pd (0 + H)
      (appendFun hist seq2)) = 1
    have h0H : 0 + H = H := Nat.zero_add H
    cases H with
    | zero => rw [Fintype.sum_unique]; rfl
    | succ r =>
      have happ : ∀ seq2 : Fin (r + 1) → Bool,
          geJointDist net genTime deadline pu pd (0 + (r + 1)) (appendFun hist seq2) =
            geJointDist net genTime deadline pu pd (r + 1) seq2 := by
        intro seq2
        simp only [geJointDist_def, gePktPred_eq_hmm_path_sum, gePredEst_zero]
        refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr h0H) (Equiv.refl (Realization net)))
          _ _ fun traj ↦ geHmmPathWeight_congr net genTime deadline pu pd _ h0H _ _ _ _
            (fun i ↦ by
              simp only [appendFun, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, finCongr_apply]
              exact congrArg seq2 (Fin.ext (by simp)))
            (fun i ↦ by simp [Equiv.arrowCongr_apply])
      simp_rw [happ, geJointDist_def, gePktPred_eq_hmm_path_sum, gePredEst_zero]
      rw [sum_geHmmPathWeight_eq_sum_prior]
      exact sihsInitEst_sum_eq_one net (geSteadyProb net pu pd)
  | succ m =>
    cases H with
    | zero =>
      rw [Fintype.sum_unique]
      have hseq : ∀ g : Fin 0 → Bool, appendFun (k := m + 1) (H := 0) hist g = hist :=
        fun g ↦ funext fun i ↦ appendFun_lt (H := 0) hist g i.2
      refine Eq.trans (congrArg (geJointDist net genTime deadline pu pd (m + 1)) (hseq _)) ?_
      rw [geJointDist_def, gePktPred_eq_hmm_path_sum, gePredEst_zero]
    | succ r =>
      simp_rw [geJointDist_append_split net genTime deadline pu pd m r hist]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun traj1 _ ↦ ?_
      calc
        _ = (∑ seq2 : Fin (r + 1) → Bool, ∑ traj2 : Fin (r + 1) → Realization net,
              geHmmPathWeight net genTime deadline pu pd
                (fun H₀ ↦ geTopoTransition net pu pd (traj1 (Fin.last m)) H₀)
                (m + 1) (r + 1) seq2 traj2) *
            geHmmPathWeight net genTime deadline pu pd (geInitPredEst net pu pd) 0 (m + 1)
              hist traj1 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun seq2 _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun traj2 _ ↦ by
            rw [geHmmPathWeight_factor_prior net genTime deadline pu pd
              (fun H₀ ↦ geTopoTransition net pu pd (traj1 (Fin.last m)) H₀)]
        _ = _ := by rw [sum_geHmmPathWeight_eq_sum_prior, geTopoTransition_sum_eq_one, one_mul]

private lemma gePktPred_eq_condFutureDist_add (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool) (k H : ℕ)
    (hZ : ∀ j < k, 0 < geInnovNorm net genTime deadline pu pd obs j) :
    ∀ fut : Fin H → Bool,
      gePktPred net genTime deadline pu pd obs k H fut =
        condFutureDist (geJointDist net genTime deadline pu pd (k + H)) (Nat.le_add_right k H)
          (fun i : Fin k ↦ obs i.1) (fun j ↦ fut ⟨j.1, by omega⟩) := by
  have hZne : ∀ j < k, geInnovNorm net genTime deadline pu pd obs j ≠ 0 :=
    fun j hj ↦ ne_of_gt (hZ j hj)
  have hpre := prefixProb_geJointDist net genTime deadline pu pd (Nat.le_add_right k H)
    (fun i : Fin k ↦ obs i.1)
  have hpos :
      0 < prefixProb (geJointDist net genTime deadline pu pd (k + H)) (Nat.le_add_right k H)
        (fun i : Fin k ↦ obs i.1) := by
    rw [hpre, sum_geHmmPathWeight_eq_prod_geInnovNorm net genTime deadline pu pd obs k hZne]
    exact Finset.prod_pos fun j hj ↦ hZ j (Finset.mem_range.mp hj)
  intro fut
  rw [condFutureDist_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
  cases k with
  | zero =>
    rw [hpre, Fintype.sum_unique]
    change gePktPred net genTime deadline pu pd obs 0 H fut =
      geJointDist net genTime deadline pu pd (0 + H) _ / 1
    rw [div_one, geJointDist_def, gePktPred_eq_hmm_path_sum, gePktPred_eq_hmm_path_sum,
      gePredEst_zero, gePredEst_zero]
    have h0H : 0 + H = H := Nat.zero_add H
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr h0H) (Equiv.refl (Realization net)))
      _ _ fun traj ↦ geHmmPathWeight_congr net genTime deadline pu pd _ h0H _ _ _ _
        (fun i ↦ by
          simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, finCongr_apply]
          exact congrArg fut (Fin.ext (by simp)))
        (fun i ↦ by simp [Equiv.arrowCongr_apply])
  | succ m =>
    cases H with
    | zero =>
      have hseq : (fun i : Fin (m + 1 + 0) ↦
          if h : i.1 < m + 1 then obs i.1 else fut ⟨i.1 - (m + 1), by omega⟩) =
          fun i : Fin (m + 1) ↦ obs i.1 := funext fun i ↦ by simp [i.2]
      rw [hseq, hpre]
      conv_rhs => rw [geJointDist_def, gePktPred_eq_hmm_path_sum, gePredEst_zero]
      rw [div_self (ne_of_gt (hpre ▸ hpos))]; rfl
    | succ r =>
      have hseq : (fun i : Fin (m + 1 + (r + 1)) ↦
          if h : i.1 < m + 1 then obs i.1 else fut ⟨i.1 - (m + 1), by omega⟩) =
          appendFun (fun i : Fin (m + 1) ↦ obs i.1) fut :=
        funext fun i ↦ by by_cases h : i.1 < m + 1 <;> simp [appendFun, h]
      rw [hseq, geJointDist_append_split, hpre, Finset.sum_comm, Finset.sum_div,
        gePktPred_eq_hmm_path_sum]
      refine Finset.sum_congr rfl fun traj2 _ ↦ ?_
      rw [geHmmPathWeight_factor_prior,
        gePredEst_eq_hmm_posterior net genTime deadline pu pd obs m hZ (traj2 0),
        mul_div_assoc', Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact GEIHS Estimator–Predictor Coupling (`Sections 2.2, 3.2`)**: whenever all past innovation
normalization constants $Z_0, \dots, Z_{k-1}$ are positive, the GEIHS $(N - k)$-step packet-delivery
prediction `gePktPred` at time $k \le N$ equals the exact conditional future distribution
`condFutureDist` of `geJointDist` given past observations $\vect{\mathcal{V}}_{^0}^{_{k-1}}$. -/
theorem gePktPred_eq_condFutureDist (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    {N k : ℕ} (hk : k ≤ N)
    (hZ : ∀ j < k, 0 < geInnovNorm net genTime deadline pu pd obs j) :
    gePktPred net genTime deadline pu pd obs k (N - k) =
      condFutureDist (geJointDist net genTime deadline pu pd N) hk (fun i : Fin k ↦ obs i.1) := by
  obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : k + H - k = H := Nat.add_sub_cancel_left k H
  have hcast : ∀ (d : ℕ) (hd : d = H) (g : Fin d → Bool),
      gePktPred net genTime deadline pu pd obs k d g =
        gePktPred net genTime deadline pu pd obs k H (fun j ↦ g ⟨j.1, by omega⟩) := by
    intro d hd; subst hd; intro g; rfl
  funext fut
  rw [hcast (k + H - k) hsub fut,
    gePktPred_eq_condFutureDist_add net genTime deadline pu pd obs k H hZ]

/-- **End-to-End GEIHS–FPD Separation Corollary**: at sample time $k < N$, the optimal FPD feedback
gain under the full GEIHS joint packet-delivery distribution equals the FPD gain computed purely
from the GEIHS network estimator's $(N - k)$-step prediction `gePktPred`. -/
theorem fpdGain_geJointDist_eq_gePktPred {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    (net : MeshNetwork V) [Fintype (Realization net)]
    (genTime deadline : ℕ → ℕ) (pu pd : net.graph.arcSet → ℝ) (obs : ℕ → Bool)
    {N k : ℕ} (hk : k < N)
    (hZ : ∀ j < k, 0 < geInnovNorm net genTime deadline pu pd obs j) :
    fpdGain A B Rw Q0 Q1 Q2 (geJointDist net genTime deadline pu pd N) hk
        (fun i : Fin k ↦ obs i.1) =
      fpdGain A B Rw Q0 Q1 Q2 (gePktPred net genTime deadline pu pd obs k (N - k))
        (Nat.sub_pos_of_lt hk) Fin.elim0 := by
  have hZne : ∀ j < k, geInnovNorm net genTime deadline pu pd obs j ≠ 0 :=
    fun j hj ↦ ne_of_gt (hZ j hj)
  have hpos :
      0 < prefixProb (geJointDist net genTime deadline pu pd N) (le_of_lt hk)
        (fun i : Fin k ↦ obs i.1) := by
    rw [prefixProb_geJointDist,
      sum_geHmmPathWeight_eq_prod_geInnovNorm net genTime deadline pu pd obs k hZne]
    exact Finset.prod_pos fun j hj ↦ hZ j (Finset.mem_range.mp hj)
  rw [fpdGain_eq_condFutureDist A B Rw Q0 Q1 Q2 _ hk _ hpos,
    ← gePktPred_eq_condFutureDist net genTime deadline pu pd obs (le_of_lt hk) hZ]

end EstimatorCoupling

/-! ### Comparative ON and IID Controller Specializations (`Section 4.2`) -/

section ComparativeSpecializations

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Positive semidefiniteness of the ON controller cost-to-go matrix $S_k^{\mathrm{ON}}$
(`Section 4.2`) when $Q_0, Q_1 \succeq 0$ and $Q_2 \succ 0$. -/
theorem posSemidef_onCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef) (N k : ℕ) :
    (onCostMatrix A B Q0 Q1 Q2 N k).PosSemidef :=
  Matrix.posSemidef_riccatiIter A B hQ1 hQ2 hQ0 (N - k)

private noncomputable def iidIter (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (piid : ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => Q0
  | d + 1 =>
      let Pk := iidIter A B Q0 Q1 Q2 piid d
      Q1 + Aᵀ * Pk * A -
        piid • (Aᵀ * Pk * B * (Matrix.lqrControlHessian B Q2 Pk)⁻¹ * (Bᵀ * Pk * A))

private lemma iidCostMatrix_eq_iidIter (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (piid : ℝ) (N k : ℕ) :
    iidCostMatrix A B Q0 Q1 Q2 piid N k = iidIter A B Q0 Q1 Q2 piid (N - k) := by
  change Nat.rec (motive := fun _ ↦ Matrix ι ι ℝ) Q0
    (fun _ Pk ↦ Q1 + Aᵀ * Pk * A -
      piid • (Aᵀ * Pk * B * (Matrix.lqrControlHessian B Q2 Pk)⁻¹ * (Bᵀ * Pk * A))) (N - k) = _
  induction (N - k) with
  | zero => rfl
  | succ d ih => change Q1 + Aᵀ * _ * A - _ = _; rw [ih]; rfl

/-- Positive semidefiniteness of the IID controller cost-to-go matrix $S_k^{\mathrm{IID}}$
(`Section 4.2`) when $Q_0, Q_1 \succeq 0$, $Q_2 \succ 0$, and $p_{\mathrm{iid}} \in [0, 1]$. -/
theorem posSemidef_iidCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {piid : ℝ} (hp0 : 0 ≤ piid) (hp1 : piid ≤ 1) (N k : ℕ) :
    (iidCostMatrix A B Q0 Q1 Q2 piid N k).PosSemidef := by
  rw [iidCostMatrix_eq_iidIter]
  induction (N - k) with
  | zero => exact hQ0
  | succ d ih =>
    dsimp only [iidIter]
    set Pk := iidIter A B Q0 Q1 Q2 piid d
    have hsplit :
        Q1 + Aᵀ * Pk * A -
            piid • (Aᵀ * Pk * B * (Matrix.lqrControlHessian B Q2 Pk)⁻¹ * (Bᵀ * Pk * A)) =
          piid • Matrix.riccatiStep A B Q1 Q2 Pk + (1 - piid) • (Q1 + Aᵀ * Pk * A) := by
      rw [Matrix.riccatiStep_def]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    exact ((Matrix.posSemidef_riccatiStep A B hQ1 hQ2 ih).smul hp0).add
      ((hQ1.add (posSemidef_transpose_mul_mul_aux A ih)).smul (sub_nonneg.mpr hp1))

/-- Always-ON (no packet drops) packet-delivery distribution assigning probability $1$ to the
all-`true` sequence and $0$ to all other sequences (`Section 4.2`). -/
def alwaysOnDist (N : ℕ) (s : Fin N → Bool) : ℝ :=
  if s = (fun _ ↦ true) then 1 else 0

/-- Definitional formula for `alwaysOnDist`. -/
lemma alwaysOnDist_def (N : ℕ) (s : Fin N → Bool) :
    alwaysOnDist N s = if s = (fun _ ↦ true) then 1 else 0 := by rfl

/-- `alwaysOnDist N` is a valid probability distribution on `Fin N → Bool`. -/
theorem isProbDist_alwaysOnDist (N : ℕ) :
    ProbabilityTheory.IsProbDist (alwaysOnDist N) := by
  refine ⟨fun s ↦ by rw [alwaysOnDist_def]; split_ifs <;> norm_num, ?_⟩
  simp [alwaysOnDist_def]

/-- i.i.d. Bernoulli($p$) packet-delivery distribution on `Fin N → Bool` (`Section 4.2`). -/
def iidBernoulliDist (N : ℕ) (p : ℝ) (s : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if s i then p else 1 - p

/-- Definitional formula for `iidBernoulliDist`. -/
lemma iidBernoulliDist_def (N : ℕ) (p : ℝ) (s : Fin N → Bool) :
    iidBernoulliDist N p s = ∏ i : Fin N, if s i then p else 1 - p := by rfl

/-- Total mass of `iidBernoulliDist N p` over `Fin N → Bool` equals $1$. -/
theorem iidBernoulliDist_sum_eq_one (N : ℕ) (p : ℝ) :
    (∑ s : Fin N → Bool, iidBernoulliDist N p s) = 1 := by
  simp only [iidBernoulliDist_def]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then p else 1 - p)]
  exact Finset.prod_eq_one fun _ _ ↦ by rw [Fintype.sum_bool]; simp

/-- `iidBernoulliDist N p` is a valid probability distribution on `Fin N → Bool` for $p \in [0, 1]$.
-/
theorem isProbDist_iidBernoulliDist (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (iidBernoulliDist N p) := by
  refine ⟨fun s ↦ Finset.prod_nonneg fun i _ ↦ ?_, iidBernoulliDist_sum_eq_one N p⟩
  cases s i <;> simp <;> linarith

private lemma prefixProb_alwaysOnDist_allTrue (N : ℕ) {n : ℕ} (hn : n ≤ N) :
    prefixProb (alwaysOnDist N) hn (fun _ ↦ true) = 1 := by
  classical
  rw [prefixProb_def, Finset.sum_eq_single (fun _ : Fin N ↦ true)]
  · have hpre : prefixOf hn (fun _ : Fin N ↦ true) = (fun _ : Fin n ↦ true) := rfl
    simp [hpre, alwaysOnDist_def]
  · intro ω _ hne; simp [alwaysOnDist_def, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prefixProb_alwaysOnDist_of_ne_allTrue (N : ℕ) {n : ℕ} (hn : n ≤ N)
    {hist : Fin n → Bool} (hne : hist ≠ fun _ ↦ true) :
    prefixProb (alwaysOnDist N) hn hist = 0 := by
  classical
  rw [prefixProb_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω = fun _ ↦ true
  · subst hω
    have hpre : prefixOf hn (fun _ : Fin N ↦ true) ≠ hist := fun heq ↦ hne heq.symm
    simp [hpre]
  · simp [alwaysOnDist_def, hω]

private lemma condDeliverProb_alwaysOnDist_allTrue (N : ℕ) {n : ℕ} (hn : n < N) :
    condDeliverProb (alwaysOnDist N) hn (fun _ ↦ true) true = 1 ∧
      condDeliverProb (alwaysOnDist N) hn (fun _ ↦ true) false = 0 := by
  have h1 := prefixProb_alwaysOnDist_allTrue N (le_of_lt hn)
  have hsnocT : Fin.snoc (fun _ : Fin n ↦ true) true = (fun _ : Fin (n + 1) ↦ true) :=
    funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  have hsnocF : Fin.snoc (fun _ : Fin n ↦ true) false ≠ (fun _ : Fin (n + 1) ↦ true) := by
    intro h; have hlast := congrFun h (Fin.last n); simp at hlast
  exact ⟨by simp only [condDeliverProb_def, h1, zero_lt_one, ↓reduceIte, hsnocT,
      prefixProb_alwaysOnDist_allTrue N (Nat.succ_le_of_lt hn), div_one],
    by simp only [condDeliverProb_def, h1, zero_lt_one, ↓reduceIte,
      prefixProb_alwaysOnDist_of_ne_allTrue N (Nat.succ_le_of_lt hn) hsnocF, zero_div]⟩

/-- **Section 4.2 ON Controller Specialization (Cost-to-Go Matrix)**: under the always-ON
packet-delivery distribution `alwaysOnDist N`, the FPD cost-to-go matrix along the all-delivered
history equals the classical LQR Riccati matrix `onCostMatrix`. -/
theorem fpdCostMatrix_alwaysOnDist_eq_onCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N n : ℕ) (hn : n ≤ N) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 (alwaysOnDist N) n hn (fun _ ↦ true) =
      onCostMatrix A B Q0 Q1 Q2 N n := by
  suffices h : ∀ (d n : ℕ) (hd : d + n = N),
      fpdCostMatrix A B Rw Q0 Q1 Q2 (alwaysOnDist N) n (by omega) (fun _ ↦ true) =
        Matrix.riccatiIter A B Q1 Q2 Q0 d by
    rw [onCostMatrix_eq]
    exact h (N - n) n (Nat.sub_add_cancel hn)
  intro d
  induction d with
  | zero =>
    intro n hd
    have hnN : n = N := by omega
    subst hnN
    exact fpdCostMatrix_terminal A B Rw Q0 Q1 Q2 _ _
  | succ d ih =>
    intro n hd
    have hlt : n < N := by omega
    have ⟨hp1, hp0⟩ := condDeliverProb_alwaysOnDist_allTrue N hlt
    have hsnocT : Fin.snoc (fun _ : Fin n ↦ true) true = (fun _ : Fin (n + 1) ↦ true) :=
      funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rw [fpdCostMatrix_step A B Rw Q0 Q1 Q2 (alwaysOnDist N) hlt (fun _ ↦ true),
      fpdCondExpMatrix_def, hp1, hp0, hsnocT, ih (n + 1) (by omega)]
    simp only [one_smul, zero_smul, add_zero]
    rw [Matrix.riccatiIter_succ, Matrix.riccatiStep_def]

/-- **Section 4.2 ON Controller Specialization (Feedback Gain)**: under the always-ON
packet-delivery distribution `alwaysOnDist N`, the FPD feedback gain along the all-delivered
history coincides with the ON controller gain `onGain`. -/
theorem fpdGain_alwaysOnDist_eq_onGain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N k : ℕ) (hk : k < N) :
    fpdGain A B Rw Q0 Q1 Q2 (alwaysOnDist N) hk (fun _ ↦ true) =
      onGain A B Q0 Q1 Q2 N k := by
  have hsnocT : Fin.snoc (fun _ : Fin k ↦ true) true = (fun _ : Fin (k + 1) ↦ true) :=
    funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  rw [fpdGain_eq, onGain_eq, hsnocT,
    fpdCostMatrix_alwaysOnDist_eq_onCostMatrix A B Rw Q0 Q1 Q2 N (k + 1) (Nat.succ_le_of_lt hk)]

private lemma prefixProb_iidBernoulliDist (N : ℕ) (p : ℝ) {n : ℕ} (hn : n ≤ N)
    (hist : Fin n → Bool) :
    prefixProb (iidBernoulliDist N p) hn hist = iidBernoulliDist n p hist := by
  rw [prefixProb_eq_sum_suffix]
  have hfac : ∀ fut : Fin (N - n) → Bool,
      iidBernoulliDist N p
          (fun i ↦ if h : i.1 < n then hist ⟨i.1, h⟩ else fut ⟨i.1 - n, by omega⟩) =
        iidBernoulliDist n p hist * iidBernoulliDist (N - n) p fut := by
    intro fut
    simp only [iidBernoulliDist_def]
    rw [prod_fin_split hn]
    congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hnot : ¬ n + j.1 < n := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨n + j.1 - n, by omega⟩ : Fin (N - n)) = j := Fin.ext (by dsimp; omega)
      rw [hidx]
  simp_rw [hfac, ← Finset.mul_sum, iidBernoulliDist_sum_eq_one, mul_one]

private lemma iidBernoulliDist_pos (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hist : Fin n → Bool) : 0 < iidBernoulliDist n p hist := by
  rw [iidBernoulliDist_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  cases hist i <;> simp <;> linarith

private lemma iidBernoulliDist_snoc (n : ℕ) (p : ℝ) (hist : Fin n → Bool) (b : Bool) :
    iidBernoulliDist (n + 1) p (Fin.snoc hist b) =
      iidBernoulliDist n p hist * (if b then p else 1 - p) := by
  simp only [iidBernoulliDist_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma condDeliverProb_iidBernoulliDist (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    condDeliverProb (iidBernoulliDist N p) hn hist true = p ∧
      condDeliverProb (iidBernoulliDist N p) hn hist false = 1 - p := by
  have hpos := iidBernoulliDist_pos n hp0 hp1 hist
  exact ⟨by simp only [condDeliverProb_def, prefixProb_iidBernoulliDist, hpos, ↓reduceIte,
      iidBernoulliDist_snoc, mul_div_cancel_left₀ _ (ne_of_gt hpos)],
    by simp only [condDeliverProb_def, prefixProb_iidBernoulliDist, hpos, ↓reduceIte,
      iidBernoulliDist_snoc, Bool.false_eq_true, mul_div_cancel_left₀ _ (ne_of_gt hpos)]⟩

/-- **Section 4.2 IID Controller Specialization (Cost-to-Go Matrix)**: under an i.i.d.
Bernoulli($p$) packet-delivery distribution with $p \in (0, 1)$, the FPD cost-to-go matrix is
independent of the past packet-delivery history `hist` and equals `iidCostMatrix`. -/
theorem fpdCostMatrix_iidBernoulliDist_eq_iidCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 (iidBernoulliDist N p) n hn hist =
      iidCostMatrix A B Q0 Q1 Q2 p N n := by
  suffices h : ∀ (d n : ℕ) (hd : d + n = N) (hist : Fin n → Bool),
      fpdCostMatrix A B Rw Q0 Q1 Q2 (iidBernoulliDist N p) n (by omega) hist =
        iidIter A B Q0 Q1 Q2 p d by
    rw [iidCostMatrix_eq_iidIter]
    exact h (N - n) n (Nat.sub_add_cancel hn) hist
  intro d
  induction d with
  | zero =>
    intro n hd hist
    have hnN : n = N := by omega
    subst hnN
    exact fpdCostMatrix_terminal A B Rw Q0 Q1 Q2 _ _
  | succ d ih =>
    intro n hd hist
    have hlt : n < N := by omega
    have ⟨hc1, hc0⟩ := condDeliverProb_iidBernoulliDist N hp0 hp1 hlt hist
    rw [fpdCostMatrix_step A B Rw Q0 Q1 Q2 (iidBernoulliDist N p) hlt hist,
      fpdCondExpMatrix_def, hc1, hc0,
      ih (n + 1) (by omega) (Fin.snoc hist true),
      ih (n + 1) (by omega) (Fin.snoc hist false)]
    have hcomb :
        p • iidIter A B Q0 Q1 Q2 p d + (1 - p) • iidIter A B Q0 Q1 Q2 p d =
          iidIter A B Q0 Q1 Q2 p d := by
      rw [← add_smul]; simp
    rw [hcomb]; rfl

/-- **Section 4.2 IID Controller Specialization (Feedback Gain)**: under an i.i.d. Bernoulli($p$)
packet-delivery distribution with $p \in (0, 1)$, the FPD feedback gain is independent of the past
packet-delivery history `hist` and coincides with the IID controller gain `iidGain`. -/
theorem fpdGain_iidBernoulliDist_eq_iidGain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (k : ℕ) (hk : k < N) (hist : Fin k → Bool) :
    fpdGain A B Rw Q0 Q1 Q2 (iidBernoulliDist N p) hk hist =
      iidGain A B Q0 Q1 Q2 p N k := by
  rw [fpdGain_eq, iidGain_eq,
    fpdCostMatrix_iidBernoulliDist_eq_iidCostMatrix A B Rw Q0 Q1 Q2 N hp0 hp1 (k + 1)
      (Nat.succ_le_of_lt hk) (Fin.snoc hist true)]

end ComparativeSpecializations

end Papers.arxiv_1103_5405
