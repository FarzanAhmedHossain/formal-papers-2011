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

public import Papers.arxiv_1103_5405.FPDControlCost

/-!
# Comparative Policies and Suboptimal Closed-Loop LQG Cost Evaluation

Formalization of the comparative IID and ON causal control policies (`Section 4.2`), the closed-loop
suboptimal LQG cost evaluation formula (`Remark 4.1`,
`\eqref{Eq:Cost_sopt}`), and the resulting suboptimality inequalities relative to the FPD optimal
controller from Section 4.2 of Phoebus Chen, Chithrupa Ramesh, and
Karl H. Johansson, *Network Estimation and Packet Delivery Prediction for Control over Wireless Mesh
Networks* (`arXiv:1103.5405v1`).

## Main declarations

- **Comparative Causal Control Policies (`Section 4.2`)**:
  `Papers.arxiv_1103_5405.iidPolicy`,
  `Papers.arxiv_1103_5405.onPolicy`.
- **Closed-Loop Suboptimal Cost Evaluation (`Remark 4.1` / `\label{rem:Cost_sopt}`,
  `\eqref{Eq:Cost_sopt}`)**:
  `Papers.arxiv_1103_5405.suboptCostScalar`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_linearGainPolicy_eq_suboptLQGObjective`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_fpdPolicy_le_iidPolicy`,
  `Papers.arxiv_1103_5405.lqgExpectedCost_fpdPolicy_le_onPolicy`.

## Source correspondence

- `sections/controller_synthesis.tex` (`Section 4.2`, lines 154–194; `Remark 4.1`
  `\label{rem:Cost_sopt}`, `\eqref{Eq:Cost_sopt}`, lines 209–242).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1103_5405

/-! ### Comparative IID and ON Causal Control Policies (`Section 4.2`) -/

section ComparativePolicies

/-- Comparative IID causal control policy (`Section 4.2`, line 167): $u_k = -L_k^{\mathrm{IID}} x_k$
for an assumed a priori Bernoulli packet-delivery probability $p_{\mathrm{iid}}$. -/
noncomputable def iidPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (piid : ℝ) :
    CausalControlPolicy Ω ι κ P sys :=
  linearGainPolicy sys (fun k _ _ ↦ iidGain sys.A sys.B sys.Q0 sys.Q1 sys.Q2 piid N k)

/-- Comparative ON causal control policy (`Section 4.2`, line 182): $u_k = -L_k^{\mathrm{ON}} x_k$,
assuming packet delivery at every time step. -/
noncomputable def onPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    CausalControlPolicy Ω ι κ P sys :=
  linearGainPolicy sys (fun k _ _ ↦ onGain sys.A sys.B sys.Q0 sys.Q1 sys.Q2 N k)

end ComparativePolicies

/-! ### Closed-Loop Suboptimal Cost Evaluation (`Remark 4.1` / `\label{rem:Cost_sopt}`) -/

section SuboptimalCostEvaluation

private lemma memLp_mulVec_subopt {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} (M : Matrix ι κ ℝ) {X : Ω → κ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 P) (i : ι) :
    MemLp (fun ω ↦ (M *ᵥ X ω) i) 2 P := by
  have hpt : (fun ω ↦ (M *ᵥ X ω) i) = fun ω ↦ ∑ j : κ, M i j * X ω j := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hpt]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (M i j)

private lemma integrable_dotProduct_mulVec_subopt {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (S : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) P := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (S *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, S i j * (X ω i * X ω j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul (S i j)

private lemma condDeliverProb_eq_zero_of_snoc_not_pos_subopt {N : ℕ} {pSeq : (Fin N → Bool) → ℝ}
    (hp : ∀ s, 0 ≤ pSeq s) {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool)
    (hsnoc : ¬ 0 < prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b)) :
    condDeliverProb pSeq hn hist b = 0 := by
  rw [condDeliverProb_def]
  split_ifs with hpos
  · have h0 : prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b) = 0 :=
      le_antisymm (not_lt.mp hsnoc) (prefixProb_nonneg hp _ _)
    rw [h0, zero_div]
  · rfl

/-- Suboptimal affine cost-to-go scalar $s_n^{\mathrm{sopt}}(\vect{\nu}_{^0}^{_{n-1}})$
(`Section 4.2`, line 238). -/
noncomputable def suboptCostScalar {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) : ℝ :=
  (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp (N - n) n (Nat.sub_add_cancel hn) hist).2

private lemma suboptCostMatrix_terminal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (hist : Fin N → Bool) :
    suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp N le_rfl hist = Q0 := by
  rw [suboptCostMatrix_def]; simp

private lemma suboptCostScalar_terminal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (hist : Fin N → Bool) :
    suboptCostScalar A B Rw Q0 Q1 Q2 pSeq Lcomp N le_rfl hist = 0 := by
  dsimp only [suboptCostScalar]; simp

private lemma suboptCostMatrix_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp n (le_of_lt hn) hist =
      Q1 + Aᵀ *
        (condDeliverProb pSeq hn hist true •
            suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true) +
          condDeliverProb pSeq hn hist false •
            suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist false)) * A +
        condDeliverProb pSeq hn hist true •
          ((Lcomp n hn hist)ᵀ *
            Matrix.lqrControlHessian B Q2
              (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist true)) *
            Lcomp n hn hist -
          Aᵀ *
            suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true) * B * Lcomp n hn hist -
          (Lcomp n hn hist)ᵀ * Bᵀ *
            suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true) * A) := by
  have hd : N - n = (N - (n + 1)) + 1 := by omega
  simp only [suboptCostMatrix_def]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hd]
  intro _ _
  rfl

private lemma suboptCostScalar_step {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    suboptCostScalar A B Rw Q0 Q1 Q2 pSeq Lcomp n (le_of_lt hn) hist =
      ((condDeliverProb pSeq hn hist true •
          suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
            (Fin.snoc hist true) +
        condDeliverProb pSeq hn hist false •
          suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
            (Fin.snoc hist false)) * Rw).trace +
      (condDeliverProb pSeq hn hist true *
          suboptCostScalar A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
            (Fin.snoc hist true) +
        condDeliverProb pSeq hn hist false *
          suboptCostScalar A B Rw Q0 Q1 Q2 pSeq Lcomp (n + 1) (Nat.succ_le_of_lt hn)
            (Fin.snoc hist false)) := by
  have hd : N - n = (N - (n + 1)) + 1 := by omega
  simp only [suboptCostScalar, suboptCostMatrix_def]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hd]
  intro _ _
  rfl

private lemma isSymm_suboptCostMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Rw : Matrix ι ι ℝ)
    {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.IsSymm) (hQ1 : Q1.IsSymm) (hQ2 : Q2.IsSymm)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp n hn hist).IsSymm := by
  suffices h : ∀ (d k : ℕ) (hk : k ≤ N) (hdk : d + k = N) (hhist : Fin k → Bool),
      (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp k hk hhist).IsSymm from
    h (N - n) n hn (Nat.sub_add_cancel hn) hist
  intro d; induction d with
  | zero =>
    intro k hk hdk hhist
    have hkN : k = N := by omega
    subst hkN; rw [suboptCostMatrix_terminal]; exact hQ0
  | succ d ih =>
    intro k hk hdk hhist
    have hlt : k < N := by omega
    have hS1 := ih (k + 1) (Nat.succ_le_of_lt hlt) (by omega) (Fin.snoc hhist true)
    have hS0 := ih (k + 1) (Nat.succ_le_of_lt hlt) (by omega) (Fin.snoc hhist false)
    rw [suboptCostMatrix_step A B Rw Q0 Q1 Q2 pSeq Lcomp hlt]
    set S1 := suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp
      (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist true)
    set S0 := suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp
      (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist false)
    set Ln := Lcomp k hlt hhist
    have hexp : (condDeliverProb pSeq hlt hhist true • S1 +
        condDeliverProb pSeq hlt hhist false • S0).IsSymm := (hS1.smul _).add (hS0.smul _)
    have hquadA : (Aᵀ * (condDeliverProb pSeq hlt hhist true • S1 +
        condDeliverProb pSeq hlt hhist false • S0) * A).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hexp.eq, Matrix.mul_assoc]
    have hquadL : (Lnᵀ * Matrix.lqrControlHessian B Q2 S1 * Ln).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (Matrix.isSymm_lqrControlHessian B hQ2 hS1).eq, Matrix.mul_assoc]
    have hcross : (Aᵀ * S1 * B * Ln + Lnᵀ * Bᵀ * S1 * A).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hS1.eq, Matrix.mul_assoc, add_comm]
    have hsub_eq :
        Lnᵀ * Matrix.lqrControlHessian B Q2 S1 * Ln - Aᵀ * S1 * B * Ln - Lnᵀ * Bᵀ * S1 * A =
          Lnᵀ * Matrix.lqrControlHessian B Q2 S1 * Ln - (Aᵀ * S1 * B * Ln + Lnᵀ * Bᵀ * S1 * A) :=
      by abel
    rw [hsub_eq]
    exact (hQ1.add hquadA).add ((hquadL.sub hcross).smul _)

private lemma subopt_quad_step_algebra {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q1 S1 S0 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ)
    (L : Matrix κ ι ℝ) (p1 p0 : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (Q1 *ᵥ x) +
        p1 * ((-(L *ᵥ x)) ⬝ᵥ (Q2 *ᵥ (-(L *ᵥ x))) +
          (A *ᵥ x + B *ᵥ (-(L *ᵥ x))) ⬝ᵥ (S1 *ᵥ (A *ᵥ x + B *ᵥ (-(L *ᵥ x))))) +
        p0 * ((A *ᵥ x) ⬝ᵥ (S0 *ᵥ (A *ᵥ x))) =
      x ⬝ᵥ ((Q1 + Aᵀ * (p1 • S1 + p0 • S0) * A +
        p1 • (Lᵀ * Matrix.lqrControlHessian B Q2 S1 * L -
          Aᵀ * S1 * B * L - Lᵀ * Bᵀ * S1 * A)) *ᵥ x) := by
  have hLQL : (-(L *ᵥ x)) ⬝ᵥ (Q2 *ᵥ (-(L *ᵥ x))) = x ⬝ᵥ ((Lᵀ * Q2 * L) *ᵥ x) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Lᵀ (Q2 *ᵥ (L *ᵥ x)), Matrix.vecMul_transpose]
  have hABL : A *ᵥ x + B *ᵥ (-(L *ᵥ x)) = (A - B * L) *ᵥ x := by
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
  have hS1_quad :
      ((A - B * L) *ᵥ x) ⬝ᵥ (S1 *ᵥ ((A - B * L) *ᵥ x)) =
        x ⬝ᵥ (((A - B * L)ᵀ * S1 * (A - B * L)) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x (A - B * L)ᵀ (S1 *ᵥ ((A - B * L) *ᵥ x)),
      Matrix.vecMul_transpose]
  have hS0_quad : (A *ᵥ x) ⬝ᵥ (S0 *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * S0 * A) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Aᵀ (S0 *ᵥ (A *ᵥ x)), Matrix.vecMul_transpose]
  have hmat :
      Q1 + p1 • (Lᵀ * Q2 * L + (A - B * L)ᵀ * S1 * (A - B * L)) + p0 • (Aᵀ * S0 * A) =
        Q1 + Aᵀ * (p1 • S1 + p0 • S0) * A +
          p1 • (Lᵀ * Matrix.lqrControlHessian B Q2 S1 * L -
            Aᵀ * S1 * B * L - Lᵀ * Bᵀ * S1 * A) := by
    rw [Matrix.lqrControlHessian_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub,
      Matrix.mul_assoc]
    abel
  rw [hLQL, hABL, hS1_quad, hS0_quad, ← hmat]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma tailCostFrom_linearGainPolicy_eq {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) (hpos : 0 < prefixProb sys.pSeq hn hist) :
    tailCostFrom sys (linearGainPolicy sys Lcomp) n hn hist =
      (suboptCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp n hn hist *
          vecSecondMoment P (stateGivenHist sys (linearGainPolicy sys Lcomp) n hn hist)).trace +
        suboptCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp n hn hist := by
  have hQ0s : sys.Q0.IsSymm := sys.hQ0.isHermitian.isSymm
  have hQ1s : sys.Q1.IsSymm := sys.hQ1.isHermitian.isSymm
  have hQ2s : sys.Q2.IsSymm := sys.hQ2.posSemidef.isHermitian.isSymm
  let π := linearGainPolicy sys Lcomp
  let M := suboptCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp
  let sc := suboptCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp
  suffices h : ∀ (d k : ℕ) (hk : k ≤ N) (hdk : d + k = N) (hhist : Fin k → Bool),
      0 < prefixProb sys.pSeq hk hhist →
      tailCostFrom sys π k hk hhist =
        (M k hk hhist * vecSecondMoment P (stateGivenHist sys π k hk hhist)).trace +
          sc k hk hhist from
    h (N - n) n hn (Nat.sub_add_cancel hn) hist hpos
  intro d; induction d with
  | zero =>
    intro k hk hdk hhist hposk
    have hkN : k = N := by omega
    revert hk hhist hposk; cases hkN; intro _ hhist hposk
    dsimp only [M, sc]
    rw [tailCostFrom_terminal sys π hhist hposk, suboptCostMatrix_terminal,
      suboptCostScalar_terminal, add_zero,
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment sys.Q0
        (memLp_stateGivenHist_of_pos sys π N le_rfl hhist hposk)]
  | succ d ih =>
    intro k hk hdk hhist hposk
    have hlt : k < N := by omega
    set p1 := condDeliverProb sys.pSeq hlt hhist true
    set p0 := condDeliverProb sys.pSeq hlt hhist false
    set S1 := M (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist true)
    set S0 := M (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist false)
    set s1 := sc (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist true)
    set s0 := sc (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist false)
    set Sn := M k (le_of_lt hlt) hhist
    set sn := sc k (le_of_lt hlt) hhist
    have hS1_symm : S1.IsSymm :=
      isSymm_suboptCostMatrix sys.A sys.B sys.Rw hQ0s hQ1s hQ2s sys.pSeq Lcomp _ _ _
    have hS0_symm : S0.IsSymm :=
      isSymm_suboptCostMatrix sys.A sys.B sys.Rw hQ0s hQ1s hQ2s sys.pSeq Lcomp _ _ _
    let x := stateGivenHist sys π k (le_of_lt hlt) hhist
    let u := controlGivenHist sys π k hlt hhist
    have hx_lp := memLp_stateGivenHist_of_pos sys π k (le_of_lt hlt) hhist hposk
    have hu_lp := memLp_controlGivenHist_of_pos sys π k hlt hhist hposk
    have hx1_lp := memLp_stateGivenHist_snoc_of_pos sys π hlt hhist hposk true
    have hx0_lp := memLp_stateGivenHist_snoc_of_pos sys π hlt hhist hposk false
    have hchild : ∀ b : Bool,
        condDeliverProb sys.pSeq hlt hhist b *
          tailCostFrom sys π (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist b) =
        condDeliverProb sys.pSeq hlt hhist b *
          ((M (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist b) *
            vecSecondMoment P (stateGivenHist sys π (k + 1) (Nat.succ_le_of_lt hlt)
              (Fin.snoc hhist b))).trace +
            sc (k + 1) (Nat.succ_le_of_lt hlt) (Fin.snoc hhist b)) := by
      intro b
      by_cases hposb : 0 < prefixProb sys.pSeq (Nat.succ_le_of_lt hlt) (Fin.snoc hhist b)
      · rw [ih (k + 1) (Nat.succ_le_of_lt hlt) (by omega) (Fin.snoc hhist b) hposb]
      · simp [condDeliverProb_eq_zero_of_snoc_not_pos_subopt sys.pSeq_nonneg hlt hhist b hposb]
    rw [tailCostFrom_step sys π hlt hhist hposk, hchild true, hchild false,
      ← ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment S1 hx1_lp,
      ← ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment S0 hx0_lp,
      integral_stateGivenHist_succ_quad sys π hlt hhist true hposk hS1_symm,
      integral_stateGivenHist_succ_quad sys π hlt hhist false hposk hS0_symm]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    have hq1 := integrable_dotProduct_mulVec_subopt sys.Q1 hx_lp
    have hq2 := integrable_dotProduct_mulVec_subopt sys.Q2 hu_lp
    have hi1 : Integrable (fun ω ↦
        (sys.A *ᵥ x ω + sys.B *ᵥ u ω) ⬝ᵥ (S1 *ᵥ (sys.A *ᵥ x ω + sys.B *ᵥ u ω))) P :=
      integrable_dotProduct_mulVec_subopt S1 fun i ↦
        (memLp_mulVec_subopt sys.A hx_lp i).add (memLp_mulVec_subopt sys.B hu_lp i)
    have hi0 := integrable_dotProduct_mulVec_subopt S0 (memLp_mulVec_subopt sys.A hx_lp)
    have hfun :
        (fun ω ↦ x ω ⬝ᵥ (sys.Q1 *ᵥ x ω) +
          p1 * (u ω ⬝ᵥ (sys.Q2 *ᵥ u ω) +
            (sys.A *ᵥ x ω + sys.B *ᵥ u ω) ⬝ᵥ (S1 *ᵥ (sys.A *ᵥ x ω + sys.B *ᵥ u ω))) +
          p0 * ((sys.A *ᵥ x ω) ⬝ᵥ (S0 *ᵥ (sys.A *ᵥ x ω)))) =
        fun ω ↦ x ω ⬝ᵥ (Sn *ᵥ x ω) := by
      ext ω
      have hu_eq : u ω = -(Lcomp k hlt hhist *ᵥ x ω) := rfl
      rw [hu_eq, subopt_quad_step_algebra]
      dsimp only [Sn, M]; rw [suboptCostMatrix_step]
    have hint_eq := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) hfun
    have ha1 := integral_add hq1 (hq2.const_mul p1)
    have ha2 := integral_add (hq1.add ((hq2.add hi1).const_mul p1)) (hi0.const_mul p0)
    have ha3 := integral_add hq1 ((hq2.add hi1).const_mul p1)
    have ha4 := integral_add hq2 hi1
    dsimp only [Pi.add_apply] at ha1 ha2 ha3 ha4
    rw [ha2, ha3, integral_const_mul, integral_const_mul, ha4,
      ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_vecSecondMoment Sn hx_lp] at hint_eq
    have hsn_eq : sn = ((p1 • S1 + p0 • S0) * sys.Rw).trace + (p1 * s1 + p0 * s0) := by
      dsimp only [sn, sc]; rw [suboptCostScalar_step]
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hsn_eq
    rw [ha1, integral_const_mul]
    linarith

/-- **Remark 4.1 (`\label{rem:Cost_sopt}`, `\eqref{Eq:Cost_sopt}`)**: for any deterministic
causal state-feedback gain sequence $L_n^{\mathrm{comp}}$, the expected finite-horizon LQG cost
of `linearGainPolicy sys Lcomp` equals `suboptLQGObjective`. -/
theorem lqgExpectedCost_linearGainPolicy_eq_suboptLQGObjective {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) :
    lqgExpectedCost sys (linearGainPolicy sys Lcomp) =
      suboptLQGObjective sys.A sys.B sys.Rw sys.R0 sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp := by
  have hpos0 : 0 < prefixProb sys.pSeq (Nat.zero_le N) Fin.elim0 := by
    rw [sys.prefixProb_zero]; exact zero_lt_one
  rw [lqgExpectedCost_eq_tailCostFrom_zero sys (linearGainPolicy sys Lcomp),
    tailCostFrom_linearGainPolicy_eq sys Lcomp 0 (Nat.zero_le N) Fin.elim0 hpos0]
  have hx0 :
      stateGivenHist sys (linearGainPolicy sys Lcomp) 0 (Nat.zero_le N) Fin.elim0 = sys.x0 := rfl
  rw [hx0, sys.hx0_cov, suboptLQGObjective_def]
  congr 1
  exact scalar_zero_eq_sum_trace (N := N) sys.pSeq_nonneg sys.prefixProb_zero
    (suboptCostMatrix sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp)
    (suboptCostScalar sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp)
    sys.Rw
    (suboptCostScalar_terminal sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp)
    (fun hn hist ↦
      suboptCostScalar_step sys.A sys.B sys.Rw sys.Q0 sys.Q1 sys.Q2 sys.pSeq Lcomp hn hist)

/-- Suboptimality of the comparative IID controller (`Section 4.2`, `Remark 4.1`): the FPD
optimal policy achieves expected LQG cost at most that of `iidPolicy sys piid`. -/
theorem lqgExpectedCost_fpdPolicy_le_iidPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) (piid : ℝ) :
    lqgExpectedCost sys (fpdPolicy sys) ≤ lqgExpectedCost sys (iidPolicy sys piid) :=
  lqgExpectedCost_fpdPolicy_le sys (iidPolicy sys piid)

/-- Suboptimality of the comparative ON controller (`Section 4.2`, `Remark 4.1`): the FPD
optimal policy achieves expected LQG cost at most that of `onPolicy sys`. -/
theorem lqgExpectedCost_fpdPolicy_le_onPolicy {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    (sys : PacketDropLQGSystem Ω ι κ P N) :
    lqgExpectedCost sys (fpdPolicy sys) ≤ lqgExpectedCost sys (onPolicy sys) :=
  lqgExpectedCost_fpdPolicy_le sys (onPolicy sys)

end SuboptimalCostEvaluation

end Papers.arxiv_1103_5405
