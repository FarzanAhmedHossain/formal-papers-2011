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

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Papers.arxiv_1103_5405.NetworkEstimator

import TauCeti.Analysis.Matrix.Sqrt

/-!
# FPD Backward Riccati Recursion, Comparative Controllers, and Complexity

Formalization of the Future-Packet-Delivery-optimized (FPD) backward Riccati recursion,
single-step Bellman completion-of-squares identity, separation principle with respect to the
network estimator's joint packet-delivery prediction, comparative IID and ON controllers,
suboptimal LQG cost recursion (`Remark 4.1`), gain computation algorithm, and complexity bound
(`Property 2`) from Sections 2.3 and 4
of Phoebus Chen, Chithrupa Ramesh, and Karl H. Johansson, *Network Estimation and Packet
Delivery Prediction for Control over Wireless Mesh Networks* (`arXiv:1103.5405v1`).

## Main declarations

- **Conditional Packet Delivery Algebra**:
  `Papers.arxiv_1103_5405.prefixOf`, `Papers.arxiv_1103_5405.prefixProb`,
  `Papers.arxiv_1103_5405.prefixProb_nonneg`, `Papers.arxiv_1103_5405.prefixProb_snoc_sum`,
  `Papers.arxiv_1103_5405.condDeliverProb`, `Papers.arxiv_1103_5405.condDeliverProb_nonneg`,
  `Papers.arxiv_1103_5405.condDeliverProb_sum_bool`,
  `Papers.arxiv_1103_5405.condDeliverProb_le_one`.
- **FPD Backward Riccati Recursion (`\eqref{Eq:OptL}`, `\eqref{Eq:S_n}`, `\eqref{Eq:ExpS}`)**:
  `Papers.arxiv_1103_5405.fpdBackwardPair`, `Papers.arxiv_1103_5405.fpdCostMatrix`,
  `Papers.arxiv_1103_5405.fpdCostScalar`, `Papers.arxiv_1103_5405.fpdCondExpMatrix`,
  `Papers.arxiv_1103_5405.fpdCondExpScalar`, `Papers.arxiv_1103_5405.fpdGain`,
  `Papers.arxiv_1103_5405.fpdOptimalCost`,
  `Papers.arxiv_1103_5405.fpdCostMatrix_eq_convex_riccatiStep`,
  `Papers.arxiv_1103_5405.isSymm_fpdCostMatrix`,
  `Papers.arxiv_1103_5405.posSemidef_fpdCostMatrix`,
  `Papers.arxiv_1103_5405.nonneg_fpdCostScalar`,
  `Papers.arxiv_1103_5405.posDef_fpdControlHessian`,
  `Papers.arxiv_1103_5405.fpd_bellman_step_completion_of_squares`.
- **Comparative Controllers & Remark 4.1**:
  `Papers.arxiv_1103_5405.iidCostMatrix`, `Papers.arxiv_1103_5405.iidGain`,
  `Papers.arxiv_1103_5405.onCostMatrix`, `Papers.arxiv_1103_5405.onGain`,
  `Papers.arxiv_1103_5405.suboptBackwardPair`, `Papers.arxiv_1103_5405.suboptCostMatrix`,
  `Papers.arxiv_1103_5405.suboptLQGObjective`,
  `Papers.arxiv_1103_5405.posSemidef_suboptCostMatrix_sub_fpdCostMatrix`,
  `Papers.arxiv_1103_5405.fpdOptimalCost_le_suboptLQGObjective`.
- **Complexity**:
  `Papers.arxiv_1103_5405.fpdGainOps`, `Papers.arxiv_1103_5405.fpdGainOps_le`,
  `Papers.arxiv_1103_5405.isBigO_fpdGainOps`,
  `Papers.arxiv_1103_5405.isBigO_fpdGainOps_uniform`.

## Source correspondence

- `sections/problem_formulation.tex` (`\label{sec:ctrlr_pkt_pred}`, lines 290–321).
- `sections/controller_synthesis.tex` (`\label{Thm:fpd}`, `\eqref{Eq:OptL}`, `\eqref{Eq:S_n}`,
  `\eqref{Eq:ExpS}`, `\eqref{Eq:LQGCriterion2}`, lines 18–150).
- `sections/controller_synthesis.tex` (`\label{rem:Cost_sopt}`, `\eqref{Eq:Cost_sopt}`,
  `\eqref{Eq:S_n_corr}`, lines 154–242).
- `sections/controller_synthesis.tex` (`\label{prop:fpd_ctrlr_comp_complex}`, lines 282–319).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_1103_5405

/-! ### Private Matrix Positivity Helpers -/

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ)
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {ι κ : Type*} [Finite κ] [Fintype ι]
    (M : Matrix ι κ ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_smul_add_smul {ι : Type*} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {P Q : Matrix ι ι ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (a • P + b • Q).PosSemidef :=
  (hP.smul ha).add (hQ.smul hb)

private lemma posSemidef_of_isSymm_of_quad_nonneg {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (h : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {P R : Matrix ι ι ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (P * R).trace := by
  open scoped MatrixOrder in
  classical
  have hsq := hR.sqrt_mul_transpose_sqrt
  set S := CFC.sqrt R
  have hpsd : (Sᵀ * P * S).PosSemidef := posSemidef_transpose_mul_mul S hP
  have htr : (P * R).trace = (Sᵀ * P * S).trace := by
    calc (P * R).trace = (P * (S * Sᵀ)).trace := by rw [hsq]
      _ = ((P * S) * Sᵀ).trace := by rw [Matrix.mul_assoc]
      _ = (Sᵀ * (P * S)).trace := Matrix.trace_mul_comm _ _
      _ = (Sᵀ * P * S).trace := by rw [Matrix.mul_assoc]
  rw [htr]
  exact hpsd.trace_nonneg

end PrivateHelpers

/-! ### Conditional Packet Delivery Prefix Probabilities and Separation Principle -/

section ConditionalDelivery

/-- Prefix restriction $\vect{\nu}_{^0}^{_{n-1}}$ of a length-$N$ binary packet-delivery
sequence `ω : Fin N → Bool` to its first $n \le N$ entries. -/
def prefixOf {N n : ℕ} (hn : n ≤ N) (ω : Fin N → Bool) : Fin n → Bool :=
  fun i ↦ ω (Fin.castLE hn i)

/-- Prefix marginal probability $\Pr(\vect{\nu}_{^0}^{_{n-1}} = \mathrm{hist})$ under a joint
packet-delivery distribution `pSeq : (Fin N → Bool) → ℝ`. -/
noncomputable def prefixProb {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n ≤ N)
    (hist : Fin n → Bool) : ℝ := by
  classical
  exact ∑ ω : Fin N → Bool, if prefixOf hn ω = hist then pSeq ω else 0

/-- Definitional sum formula for `prefixProb`. -/
lemma prefixProb_def {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n ≤ N)
    (hist : Fin n → Bool) [DecidableEq (Fin n → Bool)] :
    prefixProb pSeq hn hist = ∑ ω : Fin N → Bool, if prefixOf hn ω = hist then pSeq ω else 0 := by
  classical
  dsimp only [prefixProb]
  exact Finset.sum_congr rfl fun ω _ ↦ by congr 1

/-- Nonnegativity of `prefixProb` whenever `pSeq` is nonnegative. -/
theorem prefixProb_nonneg {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    {n : ℕ} (hn : n ≤ N) (hist : Fin n → Bool) :
    0 ≤ prefixProb pSeq hn hist := by
  classical
  dsimp only [prefixProb]
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact hp ω; exact le_rfl]

/-- Marginal consistency: summing $\Pr(\vect{\nu}_{^0}^{_n} = (\mathrm{hist}, b))$ over
$b \in \{\mathrm{true}, \mathrm{false}\}$ recovers
$\Pr(\vect{\nu}_{^0}^{_{n-1}} = \mathrm{hist})$. -/
theorem prefixProb_snoc_sum {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n < N)
    (hist : Fin n → Bool) :
    prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
      prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist false) =
      prefixProb pSeq (le_of_lt hn) hist := by
  classical
  dsimp only [prefixProb]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hcast_last : Fin.castLE (Nat.succ_le_of_lt hn) (Fin.last n) = ⟨n, hn⟩ := by
    ext; rfl
  have hiff : ∀ b : Bool,
      prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist b ↔
        prefixOf (le_of_lt hn) ω = hist ∧ ω ⟨n, hn⟩ = b := by
    intro b
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, ?_⟩
      · have hi := congrFun h i.castSucc
        simpa [prefixOf, Fin.snoc_castSucc] using hi
      · have hlast := congrFun h (Fin.last n)
        simpa [prefixOf, Fin.snoc_last, hcast_last] using hlast
    · rintro ⟨hpre, hb⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simpa [prefixOf, Fin.snoc_last, hcast_last] using hb
      · intro j
        simpa [prefixOf, Fin.snoc_castSucc] using congrFun hpre j
  by_cases hp : prefixOf (le_of_lt hn) ω = hist
  · cases hω : ω ⟨n, hn⟩
    · have h1 : ¬ prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist true := by
        rw [hiff]; simp [hω]
      have h0 : prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist false := by
        rw [hiff]; exact ⟨hp, hω⟩
      rw [ite_eq_right h1, ite_eq_left h0, ite_eq_left hp, zero_add]
    · have h1 : prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist true := by
        rw [hiff]; exact ⟨hp, hω⟩
      have h0 : ¬ prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist false := by
        rw [hiff]; simp [hω]
      rw [ite_eq_left h1, ite_eq_right h0, ite_eq_left hp, add_zero]
  · have h1 : ¬ prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist true := by
      rw [hiff]; exact fun h ↦ hp h.1
    have h0 : ¬ prefixOf (Nat.succ_le_of_lt hn) ω = Fin.snoc hist false := by
      rw [hiff]; exact fun h ↦ hp h.1
    rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right hp, add_zero]

/-- Conditional probability $\Pr(\nu_n = b \mid \vect{\nu}_{^0}^{_{n-1}} = \mathrm{hist})$
for $n < N$. -/
noncomputable def condDeliverProb {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n < N)
    (hist : Fin n → Bool) (b : Bool) : ℝ :=
  if 0 < prefixProb pSeq (le_of_lt hn) hist then
    prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b) /
      prefixProb pSeq (le_of_lt hn) hist
  else 0

/-- Definitional formula for `condDeliverProb`. -/
lemma condDeliverProb_def {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n < N)
    (hist : Fin n → Bool) (b : Bool) :
    condDeliverProb pSeq hn hist b =
      if 0 < prefixProb pSeq (le_of_lt hn) hist then
        prefixProb pSeq (Nat.succ_le_of_lt hn) (Fin.snoc hist b) /
          prefixProb pSeq (le_of_lt hn) hist
      else 0 := rfl

/-- Nonnegativity of `condDeliverProb`. -/
theorem condDeliverProb_nonneg {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool) :
    0 ≤ condDeliverProb pSeq hn hist b := by
  dsimp only [condDeliverProb]
  split_ifs with hpos
  · exact div_nonneg (prefixProb_nonneg hp _ _) (le_of_lt hpos)
  · exact le_rfl

/-- Conditional delivery probabilities for $b = \mathrm{true}$ and $b = \mathrm{false}$ sum to
$1$ whenever the prefix history has positive probability. -/
theorem condDeliverProb_sum_bool {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) {n : ℕ} (hn : n < N)
    (hist : Fin n → Bool) (hpos : 0 < prefixProb pSeq (le_of_lt hn) hist) :
    condDeliverProb pSeq hn hist true + condDeliverProb pSeq hn hist false = 1 := by
  simp only [condDeliverProb, hpos, ↓reduceIte, ← add_div]
  rw [prefixProb_snoc_sum pSeq hn hist]
  exact div_self (ne_of_gt hpos)

/-- Upper bound `condDeliverProb ≤ 1`. -/
theorem condDeliverProb_le_one {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) (b : Bool) :
    condDeliverProb pSeq hn hist b ≤ 1 := by
  by_cases hpos : 0 < prefixProb pSeq (le_of_lt hn) hist
  · have hsum := condDeliverProb_sum_bool pSeq hn hist hpos
    have h0 := condDeliverProb_nonneg hp hn hist false
    have h1 := condDeliverProb_nonneg hp hn hist true
    cases b <;> linarith
  · simp [condDeliverProb, hpos]

end ConditionalDelivery

/-! ### FPD Backward Riccati Recursion and Completion of Squares -/

section FPDRecursion

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Auxiliary backward induction step computing `(S_n(hist), s_n(hist))` at remaining horizon
$d = N - n$. -/
noncomputable def fpdBackwardPair (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) :
    (d n : ℕ) → (hn : d + n = N) → (Fin n → Bool) → Matrix ι ι ℝ × ℝ
  | 0, _, _, _ => (Q0, 0)
  | d + 1, n, hn, hist =>
      let hlt : n < N := by omega
      let pair1 := fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (n + 1) (by omega) (Fin.snoc hist true)
      let pair0 := fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (n + 1) (by omega) (Fin.snoc hist false)
      let p1 := condDeliverProb pSeq hlt hist true
      let p0 := condDeliverProb pSeq hlt hist false
      let expS := p1 • pair1.1 + p0 • pair0.1
      let exps := p1 * pair1.2 + p0 * pair0.2
      let Sn := Q1 + Aᵀ * expS * A -
        p1 • (Aᵀ * pair1.1 * B * (Matrix.lqrControlHessian B Q2 pair1.1)⁻¹ * (Bᵀ * pair1.1 * A))
      let sn := (expS * Rw).trace + exps
      (Sn, sn)

/-- FPD quadratic cost-to-go matrix
$S_n(\vect{\nu}_{^0}^{_{n-1}}) \in \mathbb{R}^{\iota \times \iota}$ (`\eqref{Eq:S_n}`) for
$n \le N$. -/
noncomputable def fpdCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) : Matrix ι ι ℝ :=
  (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq (N - n) n (Nat.sub_add_cancel hn) hist).1

/-- FPD affine cost-to-go scalar $s_n(\vect{\nu}_{^0}^{_{n-1}}) \in \mathbb{R}$
(`\eqref{Eq:S_n}`) for $n \le N$. -/
noncomputable def fpdCostScalar (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) : ℝ :=
  (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq (N - n) n (Nat.sub_add_cancel hn) hist).2

/-- Terminal boundary condition $S_N(\vect{\nu}_{^0}^{_{N-1}}) = Q_0$. -/
@[simp]
theorem fpdCostMatrix_terminal (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (hist : Fin N → Bool) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq N le_rfl hist = Q0 := by
  simp [fpdCostMatrix, fpdBackwardPair]

/-- Terminal boundary condition $s_N(\vect{\nu}_{^0}^{_{N-1}}) = 0$. -/
@[simp]
theorem fpdCostScalar_terminal (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (hist : Fin N → Bool) :
    fpdCostScalar A B Rw Q0 Q1 Q2 pSeq N le_rfl hist = 0 := by
  simp [fpdCostScalar, fpdBackwardPair]

/-- Conditional expectation $\E[S_{n+1}(\vect{\nu}_{^0}^{_n}) \mid \vect{\nu}_{^0}^{_{n-1}}]$
(`\eqref{Eq:ExpS}`). -/
noncomputable def fpdCondExpMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) : Matrix ι ι ℝ :=
  condDeliverProb pSeq hn hist true •
      fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
    condDeliverProb pSeq hn hist false •
      fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)

/-- Conditional expectation $\E[s_{n+1}(\vect{\nu}_{^0}^{_n}) \mid \vect{\nu}_{^0}^{_{n-1}}]$. -/
noncomputable def fpdCondExpScalar (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) : ℝ :=
  condDeliverProb pSeq hn hist true *
      fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
    condDeliverProb pSeq hn hist false *
      fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)

/-- Definitional formula for `fpdCondExpMatrix`. -/
lemma fpdCondExpMatrix_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    fpdCondExpMatrix A B Rw Q0 Q1 Q2 pSeq hn hist =
      condDeliverProb pSeq hn hist true •
          fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
        condDeliverProb pSeq hn hist false •
          fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false) :=
  rfl

/-- Definitional formula for `fpdCondExpScalar`. -/
lemma fpdCondExpScalar_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    fpdCondExpScalar A B Rw Q0 Q1 Q2 pSeq hn hist =
      condDeliverProb pSeq hn hist true *
          fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true) +
        condDeliverProb pSeq hn hist false *
          fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false) :=
  rfl

/-- Optimal FPD feedback gain matrix
$L_k = (Q_2 + B^T S_{k+1}(\nu_k = 1, \vect{\nu}_{^0}^{_{k-1}}) B)^{-1}
B^T S_{k+1}(\nu_k = 1, \vect{\nu}_{^0}^{_{k-1}}) A$ (`\eqref{Eq:OptL}`). -/
noncomputable def fpdGain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {k : ℕ} (hk : k < N) (hist : Fin k → Bool) : Matrix κ ι ℝ :=
  Matrix.lqrGain A B Q2
    (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + 1) (Nat.succ_le_of_lt hk) (Fin.snoc hist true))

/-- Backward Riccati step equation `\eqref{Eq:S_n}` for `fpdCostMatrix`. -/
theorem fpdCostMatrix_step (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist =
      Q1 + Aᵀ * fpdCondExpMatrix A B Rw Q0 Q1 Q2 pSeq hn hist * A -
        condDeliverProb pSeq hn hist true •
          (Aᵀ *
            fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true) * B *
            (Matrix.lqrControlHessian B Q2
              (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist true)))⁻¹ *
            (Bᵀ *
              fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist true) * A)) := by
  have hd : N - n = (N - (n + 1)) + 1 := by omega
  simp only [fpdCostMatrix, fpdCondExpMatrix]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hd]
  intro _ _
  rfl

/-- Backward affine cost step equation `\eqref{Eq:S_n}` for `fpdCostScalar`. -/
theorem fpdCostScalar_step (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool) :
    fpdCostScalar A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist =
      (fpdCondExpMatrix A B Rw Q0 Q1 Q2 pSeq hn hist * Rw).trace +
        fpdCondExpScalar A B Rw Q0 Q1 Q2 pSeq hn hist := by
  have hd : N - n = (N - (n + 1)) + 1 := by omega
  simp only [fpdCostScalar, fpdCondExpMatrix, fpdCondExpScalar, fpdCostMatrix]
  generalize_proofs h1 h2
  revert h1 h2
  rw [hd]
  intro _ _
  rfl

/-- Convex-combination Riccati decomposition: whenever $\Pr(\vect{\nu}_{^0}^{_{n-1}} =
\mathrm{hist}) > 0$ so $p_1 + p_0 = 1$, $S_n(\mathrm{hist})$ decomposes as
$p_1 \mathcal{T}_{A,B,Q_1,Q_2}(S_{n+1}(1, \mathrm{hist})) +
p_0 (Q_1 + A^T S_{n+1}(0, \mathrm{hist}) A)$. -/
theorem fpdCostMatrix_eq_convex_riccatiStep (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb pSeq (le_of_lt hn) hist) :
    fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist =
      condDeliverProb pSeq hn hist true •
          Matrix.riccatiStep A B Q1 Q2
            (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true)) +
        condDeliverProb pSeq hn hist false •
          (Q1 + Aᵀ *
            fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist false) * A) := by
  rw [fpdCostMatrix_step A B Rw Q0 Q1 Q2 pSeq hn hist]
  set p1 := condDeliverProb pSeq hn hist true
  set p0 := condDeliverProb pSeq hn hist false
  set S1 := fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true)
  set S0 := fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)
  have hsum : p1 + p0 = 1 := condDeliverProb_sum_bool pSeq hn hist hpos
  dsimp only [fpdCondExpMatrix]
  rw [Matrix.riccatiStep_def]
  change Q1 + Aᵀ * (p1 • S1 + p0 • S0) * A -
      p1 • (Aᵀ * S1 * B * (Matrix.lqrControlHessian B Q2 S1)⁻¹ * (Bᵀ * S1 * A)) =
    p1 • (Q1 + Aᵀ * S1 * A - Aᵀ * S1 * B * (Matrix.lqrControlHessian B Q2 S1)⁻¹ * (Bᵀ * S1 * A)) +
      p0 • (Q1 + Aᵀ * S0 * A)
  rw [Matrix.mul_add Aᵀ, Matrix.add_mul _ _ A, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (Q1 i j) * hsum.symm

/-- Symmetry of every FPD cost-to-go matrix $S_n(\mathrm{hist})$ when $Q_0, Q_1, Q_2$ are
symmetric. -/
theorem isSymm_fpdCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw : Matrix ι ι ℝ) {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.IsSymm) (hQ1 : Q1.IsSymm) (hQ2 : Q2.IsSymm)
    {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n hn hist).IsSymm := by
  suffices h : ∀ (d k : ℕ) (hk : d + k = N) (hhist : Fin k → Bool),
      (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d k hk hhist).1.IsSymm from
    h (N - n) n (Nat.sub_add_cancel hn) hist
  intro d
  induction d with
  | zero => intro k hk hhist; exact hQ0
  | succ d ih =>
    intro k hk hhist
    dsimp only [fpdBackwardPair]
    have hS1 := ih (k + 1) (by omega) (Fin.snoc hhist true)
    have hS0 := ih (k + 1) (by omega) (Fin.snoc hhist false)
    have hexp : (condDeliverProb pSeq (by omega) hhist true •
          (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist true)).1 +
        condDeliverProb pSeq (by omega) hhist false •
          (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
            (Fin.snoc hhist false)).1).IsSymm :=
      (hS1.smul _).add (hS0.smul _)
    refine (hQ1.add (isSymm_transpose_mul_mul A hexp)).sub (Matrix.IsSymm.smul ?_ _)
    have htr :
        (Bᵀ * (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist true)).1 *
          A)ᵀ =
        Aᵀ * (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist true)).1 *
          B := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS1.eq,
        ← Matrix.mul_assoc]
    rw [← htr]
    exact isSymm_transpose_mul_mul _ (Matrix.isSymm_lqrControlHessian B hQ2 hS1).inv

/-- Positive semidefiniteness of every FPD cost-to-go matrix $S_n(\mathrm{hist})$ when
$Q_0 \succeq 0$, $Q_1 \succeq 0$, $Q_2 \succ 0$, and `pSeq` is nonnegative. -/
theorem posSemidef_fpdCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw : Matrix ι ι ℝ) {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n hn hist).PosSemidef := by
  suffices h : ∀ (d k : ℕ) (hk : d + k = N) (hhist : Fin k → Bool),
      (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d k hk hhist).1.PosSemidef from
    h (N - n) n (Nat.sub_add_cancel hn) hist
  intro d
  induction d with
  | zero => intro k hk hhist; exact hQ0
  | succ d ih =>
    intro k hk hhist
    have hlt : k < N := by omega
    have hS1 := ih (k + 1) (by omega) (Fin.snoc hhist true)
    have hS0 := ih (k + 1) (by omega) (Fin.snoc hhist false)
    by_cases hpos : 0 < prefixProb pSeq (le_of_lt hlt) hhist
    · have hconv := fpdCostMatrix_eq_convex_riccatiStep A B Rw Q0 Q1 Q2 pSeq hlt hhist hpos
      have heq : (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq (d + 1) k hk hhist).1 =
          fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq k (le_of_lt hlt) hhist := by
        have hd : N - k = d + 1 := by omega
        simp only [fpdCostMatrix]
        generalize_proofs h1
        revert h1
        rw [hd]
        intro _
        rfl
      have hhd : N - (k + 1) = d := by omega
      have hS1' : (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + 1) (Nat.succ_le_of_lt hlt)
          (Fin.snoc hhist true)).PosSemidef := by
        simpa [fpdCostMatrix, hhd] using hS1
      have hS0' : (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + 1) (Nat.succ_le_of_lt hlt)
          (Fin.snoc hhist false)).PosSemidef := by
        simpa [fpdCostMatrix, hhd] using hS0
      rw [heq, hconv]
      refine posSemidef_smul_add_smul
        (condDeliverProb_nonneg hp hlt hhist true)
        (condDeliverProb_nonneg hp hlt hhist false)
        (Matrix.posSemidef_riccatiStep A B hQ1 hQ2 hS1')
        (hQ1.add (posSemidef_transpose_mul_mul A hS0'))
    · have hp1 : condDeliverProb pSeq hlt hhist true = 0 := by
        simp [condDeliverProb, hpos]
      have hp0 : condDeliverProb pSeq hlt hhist false = 0 := by
        simp [condDeliverProb, hpos]
      dsimp only [fpdBackwardPair]
      rw [hp1, hp0]
      simp only [zero_smul, add_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
      exact hQ1

/-- Positive definiteness and invertibility of the FPD control Hessian
$Q_2 + B^T S_{k+1}(1, \vect{\nu}_{^0}^{_{k-1}}) B$ at every step $k < N$. -/
theorem posDef_fpdControlHessian (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw : Matrix ι ι ℝ) {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    {k : ℕ} (hk : k < N) (hist : Fin k → Bool) :
    (Matrix.lqrControlHessian B Q2
      (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (k + 1) (Nat.succ_le_of_lt hk)
        (Fin.snoc hist true))).PosDef :=
  Matrix.posDef_lqrControlHessian B hQ2
    (posSemidef_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp (k + 1) (Nat.succ_le_of_lt hk)
      (Fin.snoc hist true))

/-- Nonnegativity of every FPD affine cost-to-go scalar $s_n(\mathrm{hist})$ when
$Q_0, Q_1, R_w \succeq 0$ and $Q_2 \succ 0$. -/
theorem nonneg_fpdCostScalar (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Rw Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hRw : Rw.PosSemidef) (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    0 ≤ fpdCostScalar A B Rw Q0 Q1 Q2 pSeq n hn hist := by
  suffices h : ∀ (d k : ℕ) (hk : d + k = N) (hhist : Fin k → Bool),
      0 ≤ (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d k hk hhist).2 from
    h (N - n) n (Nat.sub_add_cancel hn) hist
  intro d
  induction d with
  | zero => intro k hk hhist; exact le_rfl
  | succ d ih =>
    intro k hk hhist
    have hlt : k < N := by omega
    have hS1 := posSemidef_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp (k + 1) (by omega)
      (Fin.snoc hhist true)
    have hS0 := posSemidef_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp (k + 1) (by omega)
      (Fin.snoc hhist false)
    have hs1 := ih (k + 1) (by omega) (Fin.snoc hhist true)
    have hs0 := ih (k + 1) (by omega) (Fin.snoc hhist false)
    have hp1 := condDeliverProb_nonneg hp hlt hhist true
    have hp0 := condDeliverProb_nonneg hp hlt hhist false
    have hhd : N - (k + 1) = d := by omega
    have hS1' :
        (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
          (Fin.snoc hhist true)).1.PosSemidef := by
      simpa [fpdCostMatrix, hhd] using hS1
    have hS0' :
        (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
          (Fin.snoc hhist false)).1.PosSemidef := by
      simpa [fpdCostMatrix, hhd] using hS0
    have hexpS :
        (condDeliverProb pSeq hlt hhist true •
            (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist true)).1 +
          condDeliverProb pSeq hlt hhist false •
            (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
              (Fin.snoc hhist false)).1).PosSemidef :=
      posSemidef_smul_add_smul hp1 hp0 hS1' hS0'
    dsimp only [fpdBackwardPair]
    exact add_nonneg (trace_mul_nonneg_of_posSemidef hexpS hRw)
      (add_nonneg (mul_nonneg hp1 hs1) (mul_nonneg hp0 hs0))

/-- **Single-step Bellman completion-of-squares identity (`\eqref{Eq:V_n}`)**:
for every state $x \in \mathbb{R}^\iota$ and control input $u \in \mathbb{R}^\kappa$, the
expected one-step Bellman objective at step $n$ given history `hist` decomposes identically into
$x^T S_n(\mathrm{hist}) x + s_n(\mathrm{hist}) +
p_1 (u + L_n(\mathrm{hist}) x)^T (Q_2 + B^T S_{n+1}(1, \mathrm{hist}) B)
(u + L_n(\mathrm{hist}) x)$. -/
theorem fpd_bellman_step_completion_of_squares (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw : Matrix ι ι ℝ) {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    {n : ℕ} (hn : n < N) (hist : Fin n → Bool)
    (hpos : 0 < prefixProb pSeq (le_of_lt hn) hist) (x : ι → ℝ) (u : κ → ℝ) :
    x ⬝ᵥ (Q1 *ᵥ x) +
        condDeliverProb pSeq hn hist true *
          (u ⬝ᵥ (Q2 *ᵥ u) +
            (A *ᵥ x + B *ᵥ u) ⬝ᵥ
              (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist true) *ᵥ (A *ᵥ x + B *ᵥ u)) +
            fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist true)) +
        condDeliverProb pSeq hn hist false *
          ((A *ᵥ x) ⬝ᵥ
              (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist false) *ᵥ (A *ᵥ x)) +
            fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
              (Fin.snoc hist false)) +
        (fpdCondExpMatrix A B Rw Q0 Q1 Q2 pSeq hn hist * Rw).trace =
      x ⬝ᵥ (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist *ᵥ x) +
        fpdCostScalar A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist +
        condDeliverProb pSeq hn hist true *
          ((u + fpdGain A B Rw Q0 Q1 Q2 pSeq hn hist *ᵥ x) ⬝ᵥ
            (Matrix.lqrControlHessian B Q2
              (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn)
                (Fin.snoc hist true)) *ᵥ
              (u + fpdGain A B Rw Q0 Q1 Q2 pSeq hn hist *ᵥ x))) := by
  set p1 := condDeliverProb pSeq hn hist true
  set p0 := condDeliverProb pSeq hn hist false
  set S1 := fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true)
  set S0 := fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)
  set s1 := fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist true)
  set s0 := fpdCostScalar A B Rw Q0 Q1 Q2 pSeq (n + 1) (Nat.succ_le_of_lt hn) (Fin.snoc hist false)
  have hS1 := posSemidef_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp (n + 1) (Nat.succ_le_of_lt hn)
    (Fin.snoc hist true)
  have hcomp := Matrix.lqr_step_completion_of_squares A B Q1 hQ2 hS1 x u
  have hsum : p1 + p0 = 1 := condDeliverProb_sum_bool pSeq hn hist hpos
  have hSn := fpdCostMatrix_eq_convex_riccatiStep A B Rw Q0 Q1 Q2 pSeq hn hist hpos
  have hsn := fpdCostScalar_step A B Rw Q0 Q1 Q2 pSeq hn hist
  have hquadSn :
      x ⬝ᵥ (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n (le_of_lt hn) hist *ᵥ x) =
        p1 * (x ⬝ᵥ (Matrix.riccatiStep A B Q1 Q2 S1 *ᵥ x)) +
          p0 * (x ⬝ᵥ ((Q1 + Aᵀ * S0 * A) *ᵥ x)) := by
    rw [hSn, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul]
    rfl
  have hquad0 :
      x ⬝ᵥ ((Q1 + Aᵀ * S0 * A) *ᵥ x) = x ⬝ᵥ (Q1 *ᵥ x) + (A *ᵥ x) ⬝ᵥ (S0 *ᵥ (A *ᵥ x)) := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ (S0 *ᵥ (A *ᵥ x)),
      Matrix.vecMul_transpose]
  have hsplitQ1 : x ⬝ᵥ (Q1 *ᵥ x) = p1 * (x ⬝ᵥ (Q1 *ᵥ x)) + p0 * (x ⬝ᵥ (Q1 *ᵥ x)) := by
    calc x ⬝ᵥ (Q1 *ᵥ x) = (p1 + p0) * (x ⬝ᵥ (Q1 *ᵥ x)) := by rw [hsum, one_mul]
      _ = p1 * (x ⬝ᵥ (Q1 *ᵥ x)) + p0 * (x ⬝ᵥ (Q1 *ᵥ x)) := by ring
  rw [hquadSn, hquad0, hsn, fpdGain]
  dsimp only [fpdCondExpScalar]
  linear_combination hsplitQ1 + p1 * hcomp

/-- Exact minimum finite-horizon LQG cost formula (`\eqref{Eq:LQGCriterion2}`):
$J^* = \mathrm{tr}(S_0 R_0) + \sum_{n=0}^{N-1} \mathrm{tr}(\E[S_{n+1}(\vect{\nu}_{^0}^{_n})] R_w)$.
-/
noncomputable def fpdOptimalCost (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw R0 Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) : ℝ :=
  (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq 0 (Nat.zero_le N) Fin.elim0 * R0).trace +
    ∑ n : Fin N,
      ((∑ hist : Fin (n.1 + 1) → Bool,
          prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
            fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) *
        Rw).trace

/-- Definitional formula for `fpdOptimalCost`. -/
lemma fpdOptimalCost_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw R0 Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ) :
    fpdOptimalCost A B Rw R0 Q0 Q1 Q2 pSeq =
      (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq 0 (Nat.zero_le N) Fin.elim0 * R0).trace +
        ∑ n : Fin N,
          ((∑ hist : Fin (n.1 + 1) → Bool,
              prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
                fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) *
            Rw).trace := rfl

end FPDRecursion

/-! ### Comparative IID and ON Controllers, Suboptimal Cost,
and Complexity -/

section ComparativeAndComplexity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- ON controller Riccati cost-to-go matrix $S_k^{\mathrm{ON}}$ (`Section 4.2`, line 192),
initialized at $S_N^{\mathrm{ON}} = Q_0$. -/
noncomputable def onCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N k : ℕ) : Matrix ι ι ℝ :=
  Matrix.riccatiIter A B Q1 Q2 Q0 (N - k)

/-- ON controller feedback gain $L_k^{\mathrm{ON}} = (Q_2 + B^T S_{k+1}^{\mathrm{ON}} B)^{-1}
B^T S_{k+1}^{\mathrm{ON}} A$ (`Section 4.2`, line 185). -/
noncomputable def onGain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (N k : ℕ) : Matrix κ ι ℝ :=
  Matrix.lqrGain A B Q2 (onCostMatrix A B Q0 Q1 Q2 N (k + 1))

/-- IID controller Riccati cost-to-go matrix $S_k^{\mathrm{IID}}$ (`Section 4.2`, line 177) with
a priori Bernoulli packet-delivery probability $p_{\mathrm{iid}} \in [0, 1]$. -/
noncomputable def iidCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (piid : ℝ) (N k : ℕ) : Matrix ι ι ℝ :=
  Nat.rec Q0
    (fun _ Pk ↦
      Q1 + Aᵀ * Pk * A -
        piid • (Aᵀ * Pk * B * (Matrix.lqrControlHessian B Q2 Pk)⁻¹ * (Bᵀ * Pk * A)))
    (N - k)

/-- IID controller feedback gain $L_k^{\mathrm{IID}} = (Q_2 + B^T S_{k+1}^{\mathrm{IID}} B)^{-1}
B^T S_{k+1}^{\mathrm{IID}} A$ (`Section 4.2`, line 170). -/
noncomputable def iidGain (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) (piid : ℝ) (N k : ℕ) : Matrix κ ι ℝ :=
  Matrix.lqrGain A B Q2 (iidCostMatrix A B Q0 Q1 Q2 piid N (k + 1))

/-- Suboptimal cost-to-go pair
$(S_n^{\mathrm{sopt}}(\mathrm{hist}), s_n^{\mathrm{sopt}}(\mathrm{hist}))$ (`\eqref{Eq:S_n_corr}`)
under an arbitrary causal linear gain policy $L_n^{\mathrm{comp}}(\vect{\nu}_{^0}^{_{n-1}})$. -/
noncomputable def suboptBackwardPair (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) :
    (d n : ℕ) → (hn : d + n = N) → (Fin n → Bool) → Matrix ι ι ℝ × ℝ
  | 0, _, _, _ => (Q0, 0)
  | d + 1, n, hn, hist =>
      let hlt : n < N := by omega
      let pair1 := suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (n + 1) (by omega)
        (Fin.snoc hist true)
      let pair0 := suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (n + 1) (by omega)
        (Fin.snoc hist false)
      let p1 := condDeliverProb pSeq hlt hist true
      let p0 := condDeliverProb pSeq hlt hist false
      let Ln := Lcomp n hlt hist
      let expS := p1 • pair1.1 + p0 • pair0.1
      let exps := p1 * pair1.2 + p0 * pair0.2
      let Sn := Q1 + Aᵀ * expS * A +
        p1 • (Lnᵀ * Matrix.lqrControlHessian B Q2 pair1.1 * Ln -
          Aᵀ * pair1.1 * B * Ln - Lnᵀ * Bᵀ * pair1.1 * A)
      let sn := (expS * Rw).trace + exps
      (Sn, sn)

omit [DecidableEq κ] in
/-- Terminal equation for `suboptBackwardPair`. -/
@[simp]
lemma suboptBackwardPair_zero (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : 0 + n = N) (hist : Fin n → Bool) :
    suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp 0 n hn hist = (Q0, 0) := rfl

omit [DecidableEq κ] in
/-- Step equation for `suboptBackwardPair`. -/
lemma suboptBackwardPair_succ (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (d n : ℕ) (hn : d + 1 + n = N) (hist : Fin n → Bool) :
    suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp (d + 1) n hn hist =
      let hlt : n < N := by omega
      let pair1 := suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (n + 1) (by omega)
        (Fin.snoc hist true)
      let pair0 := suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (n + 1) (by omega)
        (Fin.snoc hist false)
      let p1 := condDeliverProb pSeq hlt hist true
      let p0 := condDeliverProb pSeq hlt hist false
      let Ln := Lcomp n hlt hist
      let expS := p1 • pair1.1 + p0 • pair0.1
      let exps := p1 * pair1.2 + p0 * pair0.2
      let Sn := Q1 + Aᵀ * expS * A +
        p1 • (Lnᵀ * Matrix.lqrControlHessian B Q2 pair1.1 * Ln -
          Aᵀ * pair1.1 * B * Ln - Lnᵀ * Bᵀ * pair1.1 * A)
      let sn := (expS * Rw).trace + exps
      (Sn, sn) := rfl

/-- Suboptimal cost-to-go matrix $S_n^{\mathrm{sopt}}(\vect{\nu}_{^0}^{_{n-1}})$
(`\eqref{Eq:S_n_corr}`). -/
noncomputable def suboptCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) : Matrix ι ι ℝ :=
  (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp (N - n) n (Nat.sub_add_cancel hn) hist).1

omit [DecidableEq κ] in
/-- Definitional formula for `suboptCostMatrix`. -/
lemma suboptCostMatrix_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp n hn hist =
      (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp (N - n) n (Nat.sub_add_cancel hn) hist).1 :=
  rfl

/-- Suboptimal average LQG cost (`\eqref{Eq:Cost_sopt}`) for an arbitrary comparative gain
sequence $L_n^{\mathrm{comp}}$ (such as $L_n^{\mathrm{IID}}$ or $L_n^{\mathrm{ON}}$). -/
noncomputable def suboptLQGObjective (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw R0 Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) : ℝ :=
  (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp 0 (Nat.zero_le N) Fin.elim0 * R0).trace +
    ∑ n : Fin N,
      ((∑ hist : Fin (n.1 + 1) → Bool,
          prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
            suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) *
        Rw).trace

omit [DecidableEq κ] in
/-- Definitional formula for `suboptLQGObjective`. -/
lemma suboptLQGObjective_def (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw R0 Q0 Q1 : Matrix ι ι ℝ) (Q2 : Matrix κ κ ℝ) {N : ℕ} (pSeq : (Fin N → Bool) → ℝ)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) :
    suboptLQGObjective A B Rw R0 Q0 Q1 Q2 pSeq Lcomp =
      (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp 0 (Nat.zero_le N) Fin.elim0 * R0).trace +
        ∑ n : Fin N,
          ((∑ hist : Fin (n.1 + 1) → Bool,
              prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
                suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp
                  (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) * Rw).trace := rfl

/-- **Remark 4.1 Loewner dominance**: at every step $n \le N$ and every
packet-delivery history `hist`,
$S_n^{\mathrm{sopt}}(\mathrm{hist}) - S_n(\mathrm{hist}) \succeq 0$. -/
theorem posSemidef_suboptCostMatrix_sub_fpdCostMatrix (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Rw : Matrix ι ι ℝ) {Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ)
    (n : ℕ) (hn : n ≤ N) (hist : Fin n → Bool) :
    (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp n hn hist -
      fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq n hn hist).PosSemidef := by
  suffices h : ∀ (d k : ℕ) (hk : d + k = N) (hhist : Fin k → Bool),
      ((suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d k hk hhist).1 -
        (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d k hk hhist).1).PosSemidef from
    h (N - n) n (Nat.sub_add_cancel hn) hist
  intro d
  induction d with
  | zero => intro k hk hhist; simp [suboptBackwardPair, fpdBackwardPair, Matrix.PosSemidef.zero]
  | succ d ih =>
    intro k hk hhist
    have hlt : k < N := by omega
    have hdiff1 := ih (k + 1) (by omega) (Fin.snoc hhist true)
    have hdiff0 := ih (k + 1) (by omega) (Fin.snoc hhist false)
    have hS1 : (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
        (Fin.snoc hhist true)).1.PosSemidef := by
      have hhd : N - (k + 1) = d := by omega
      simpa [fpdCostMatrix, hhd] using
        posSemidef_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp (k + 1) (by omega) (Fin.snoc hhist true)
    have hS1sopt : (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (k + 1) (by omega)
        (Fin.snoc hhist true)).1.PosSemidef := by
      have heq : (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (k + 1) (by omega)
            (Fin.snoc hhist true)).1 =
          ((suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (k + 1) (by omega)
              (Fin.snoc hhist true)).1 -
            (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
              (Fin.snoc hhist true)).1) +
            (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega)
              (Fin.snoc hhist true)).1 := by abel
      rw [heq]
      exact hdiff1.add hS1
    set S1 := (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist true)).1
    set S1s := (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (k + 1) (by omega)
      (Fin.snoc hhist true)).1
    set S0 := (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq d (k + 1) (by omega) (Fin.snoc hhist false)).1
    set S0s := (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp d (k + 1) (by omega)
      (Fin.snoc hhist false)).1
    set p1 := condDeliverProb pSeq hlt hhist true
    set p0 := condDeliverProb pSeq hlt hhist false
    set Ln := Lcomp k hlt hhist
    set Lstar := Matrix.lqrGain A B Q2 S1
    have hp1 : 0 ≤ p1 := condDeliverProb_nonneg hp hlt hhist true
    have hp0 : 0 ≤ p0 := condDeliverProb_nonneg hp hlt hhist false
    have hjos := Matrix.lqr_matrix_joseph_completion_of_squares A B hQ1 hQ2 hS1 Ln
    have hmono1 :
        ((A - B * Ln)ᵀ * (S1s - S1) * (A - B * Ln)).PosSemidef :=
      posSemidef_transpose_mul_mul (A - B * Ln) hdiff1
    have hmono0 : (Aᵀ * (S0s - S0) * A).PosSemidef :=
      posSemidef_transpose_mul_mul A hdiff0
    have hpen : ((Ln - Lstar)ᵀ * Matrix.lqrControlHessian B Q2 S1 * (Ln - Lstar)).PosSemidef :=
      posSemidef_transpose_mul_mul (Ln - Lstar)
        (Matrix.posDef_lqrControlHessian B hQ2 hS1).posSemidef
    have hid :
        (suboptBackwardPair A B Rw Q0 Q1 Q2 pSeq Lcomp (d + 1) k hk hhist).1 -
          (fpdBackwardPair A B Rw Q0 Q1 Q2 pSeq (d + 1) k hk hhist).1 =
        p1 • ((A - B * Ln)ᵀ * (S1s - S1) * (A - B * Ln) +
          (Ln - Lstar)ᵀ * Matrix.lqrControlHessian B Q2 S1 * (Ln - Lstar)) +
          p0 • (Aᵀ * (S0s - S0) * A) := by
      dsimp only [suboptBackwardPair, fpdBackwardPair]
      have hricc :
          Q1 + Lnᵀ * Q2 * Ln + (A - B * Ln)ᵀ * S1 * (A - B * Ln) =
            (Q1 + Aᵀ * S1 * A -
              Aᵀ * S1 * B * (Matrix.lqrControlHessian B Q2 S1)⁻¹ * (Bᵀ * S1 * A)) +
              (Ln - Lstar)ᵀ * Matrix.lqrControlHessian B Q2 S1 * (Ln - Lstar) := by
        simpa [Matrix.riccatiStep_def, Lstar] using hjos
      have hexpand :
          Lnᵀ * Matrix.lqrControlHessian B Q2 S1s * Ln - Aᵀ * S1s * B * Ln - Lnᵀ * Bᵀ * S1s * A +
            Aᵀ * S1s * A =
          Lnᵀ * Q2 * Ln + (A - B * Ln)ᵀ * S1s * (A - B * Ln) := by
        rw [Matrix.lqrControlHessian_def]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
      have hdiffStep :
          (Lnᵀ * Matrix.lqrControlHessian B Q2 S1s * Ln - Aᵀ * S1s * B * Ln - Lnᵀ * Bᵀ * S1s * A +
            Aᵀ * S1s * A) -
          (Aᵀ * S1 * A - Aᵀ * S1 * B * (Matrix.lqrControlHessian B Q2 S1)⁻¹ * (Bᵀ * S1 * A)) =
          (A - B * Ln)ᵀ * (S1s - S1) * (A - B * Ln) +
            (Ln - Lstar)ᵀ * Matrix.lqrControlHessian B Q2 S1 * (Ln - Lstar) := by
        rw [hexpand]
        have hsubMat : (A - B * Ln)ᵀ * (S1s - S1) * (A - B * Ln) =
            (A - B * Ln)ᵀ * S1s * (A - B * Ln) - (A - B * Ln)ᵀ * S1 * (A - B * Ln) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
          abel
        rw [hsubMat]
        ext i j
        have h1 := congrFun (congrFun hricc i) j
        simp only [Matrix.add_apply, Matrix.sub_apply] at h1 ⊢
        linarith
      ext i j
      have h2 := congrFun (congrFun hdiffStep i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_eq_mul] at h2 ⊢
      nlinarith
    rw [hid]
    exact posSemidef_smul_add_smul hp1 hp0 (hmono1.add hpen) hmono0

/-- **Suboptimality of comparative controllers**: for any comparative
gain sequence $L_n^{\mathrm{comp}}$, the FPD optimal LQG cost is at most the suboptimal LQG cost
`\eqref{Eq:Cost_sopt}`. -/
theorem fpdOptimalCost_le_suboptLQGObjective (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    {Rw R0 Q0 Q1 : Matrix ι ι ℝ} {Q2 : Matrix κ κ ℝ}
    (hRw : Rw.PosSemidef) (hR0 : R0.PosSemidef)
    (hQ0 : Q0.PosSemidef) (hQ1 : Q1.PosSemidef) (hQ2 : Q2.PosDef)
    {N : ℕ} {pSeq : (Fin N → Bool) → ℝ} (hp : ∀ ω, 0 ≤ pSeq ω)
    (Lcomp : (n : ℕ) → (hn : n < N) → (Fin n → Bool) → Matrix κ ι ℝ) :
    fpdOptimalCost A B Rw R0 Q0 Q1 Q2 pSeq ≤
      suboptLQGObjective A B Rw R0 Q0 Q1 Q2 pSeq Lcomp := by
  dsimp only [fpdOptimalCost, suboptLQGObjective]
  have h0 :
      (fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq 0 (Nat.zero_le N) Fin.elim0 * R0).trace ≤
        (suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp 0 (Nat.zero_le N) Fin.elim0 * R0).trace := by
    have hd := posSemidef_suboptCostMatrix_sub_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp Lcomp 0
      (Nat.zero_le N) Fin.elim0
    have htr := trace_mul_nonneg_of_posSemidef hd hR0
    rw [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr
    exact htr
  have hsum :
      (∑ n : Fin N,
          ((∑ hist : Fin (n.1 + 1) → Bool,
              prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
                fpdCostMatrix A B Rw Q0 Q1 Q2 pSeq (n.1 + 1) (Nat.succ_le_of_lt n.2) hist) *
            Rw).trace) ≤
        ∑ n : Fin N,
          ((∑ hist : Fin (n.1 + 1) → Bool,
              prefixProb pSeq (Nat.succ_le_of_lt n.2) hist •
                suboptCostMatrix A B Rw Q0 Q1 Q2 pSeq Lcomp (n.1 + 1) (Nat.succ_le_of_lt n.2)
                  hist) * Rw).trace := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    simp only [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_le_sum fun hist _ ↦ ?_
    have hd := (posSemidef_suboptCostMatrix_sub_fpdCostMatrix A B Rw hQ0 hQ1 hQ2 hp Lcomp
      (n.1 + 1) (Nat.succ_le_of_lt n.2) hist).smul
      (prefixProb_nonneg hp (Nat.succ_le_of_lt n.2) hist)
    have htr := trace_mul_nonneg_of_posSemidef hd hRw
    rw [smul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr
    exact htr
  exact add_le_add h0 hsum

/-- Operation count for the FPD optimal gain algorithm at sample
time $k < N$ with state dimension $\ell$ and input dimension $m$. -/
def fpdGainOps (l m N k : ℕ) : ℕ :=
  (2 * l ^ 3 + 6 * l ^ 2 * m + 2 * l ^ 2 + 2 * l * m ^ 2 + m ^ 3 + m ^ 2) *
      2 ^ (N - k) * (N - k - 1) +
    (4 * l ^ 2 * m + l * m ^ 2 + m ^ 3 + m ^ 2)

/-- Exact upper bound `fpdGainOps l m N k ≤ 21 * max l m ^ 3 * (N - k) * 2 ^ (N - k)` for all
dimensions `l m : ℕ` and `k < N`. -/
theorem fpdGainOps_le (l m N k : ℕ) (hk : k < N) :
    fpdGainOps l m N k ≤ 21 * max l m ^ 3 * (N - k) * 2 ^ (N - k) := by
  set d := N - k
  have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hk
  set q := max l m
  have hl : l ≤ q := le_max_left l m
  have hm : m ≤ q := le_max_right l m
  have hq : 1 ≤ q ∨ q = 0 := by omega
  rcases hq with hq1 | hq0
  · have hcoeff1 :
        2 * l ^ 3 + 6 * l ^ 2 * m + 2 * l ^ 2 + 2 * l * m ^ 2 + m ^ 3 + m ^ 2 ≤ 14 * q ^ 3 := by
      have h1 : l ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hl 3
      have h2 : l ^ 2 * m ≤ q ^ 3 := by
        calc l ^ 2 * m ≤ q ^ 2 * q := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hm
          _ = q ^ 3 := by ring
      have h3 : l ^ 2 ≤ q ^ 3 := by
        calc l ^ 2 ≤ q ^ 2 * 1 := by simpa using Nat.pow_le_pow_left hl 2
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq1
          _ = q ^ 3 := by ring
      have h4 : l * m ^ 2 ≤ q ^ 3 := by
        calc l * m ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul hl (Nat.pow_le_pow_left hm 2)
          _ = q ^ 3 := by ring
      have h5 : m ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hm 3
      have h6 : m ^ 2 ≤ q ^ 3 := by
        calc m ^ 2 ≤ q ^ 2 * 1 := by simpa using Nat.pow_le_pow_left hm 2
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq1
          _ = q ^ 3 := by ring
      linarith
    have hcoeff2 : 4 * l ^ 2 * m + l * m ^ 2 + m ^ 3 + m ^ 2 ≤ 7 * q ^ 3 := by
      have h2 : l ^ 2 * m ≤ q ^ 3 := by
        calc l ^ 2 * m ≤ q ^ 2 * q := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) hm
          _ = q ^ 3 := by ring
      have h4 : l * m ^ 2 ≤ q ^ 3 := by
        calc l * m ^ 2 ≤ q * q ^ 2 := Nat.mul_le_mul hl (Nat.pow_le_pow_left hm 2)
          _ = q ^ 3 := by ring
      have h5 : m ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hm 3
      have h6 : m ^ 2 ≤ q ^ 3 := by
        calc m ^ 2 ≤ q ^ 2 * 1 := by simpa using Nat.pow_le_pow_left hm 2
          _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ hq1
          _ = q ^ 3 := by ring
      linarith
    have hterm1 :
        (2 * l ^ 3 + 6 * l ^ 2 * m + 2 * l ^ 2 + 2 * l * m ^ 2 + m ^ 3 + m ^ 2) *
          2 ^ d * (d - 1) ≤ 14 * q ^ 3 * d * 2 ^ d := by
      calc
        _ ≤ 14 * q ^ 3 * 2 ^ d * d :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoeff1) (Nat.sub_le d 1)
        _ = 14 * q ^ 3 * d * 2 ^ d := by ring
    have hterm2 : 4 * l ^ 2 * m + l * m ^ 2 + m ^ 3 + m ^ 2 ≤ 7 * q ^ 3 * (d * 2 ^ d) := by
      have h1d : 1 ≤ d * 2 ^ d := Nat.mul_pos hd1 (Nat.two_pow_pos d)
      calc
        4 * l ^ 2 * m + l * m ^ 2 + m ^ 3 + m ^ 2 ≤ 7 * q ^ 3 := hcoeff2
        _ = 7 * q ^ 3 * 1 := by ring
        _ ≤ 7 * q ^ 3 * (d * 2 ^ d) := Nat.mul_le_mul_left _ h1d
    dsimp only [fpdGainOps]
    change _ ≤ 21 * q ^ 3 * d * 2 ^ d
    linarith
  · have hl0 : l = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hl0 hm0
    simp [fpdGainOps]

/-- **Property 2**: for sample time $k$ and state/input
dimensions $\ell, m$ with $q = \max(\ell, m)$, the FPD gain computation `fpdGainOps l m N k`
takes $O(q^3 (N - k) 2^{N - k})$ operations as horizon $N \to \infty$. -/
theorem isBigO_fpdGainOps (l m k : ℕ) :
    (fun N : ℕ ↦ (fpdGainOps l m N k : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ ((max l m : ℝ) ^ 3) * ((N - k : ℕ) : ℝ) * (2 : ℝ) ^ (N - k)) := by
  refine Asymptotics.IsBigO.of_bound 21
    (Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
  have hmax_nonneg : 0 ≤ max (l : ℝ) (m : ℝ) := le_trans (Nat.cast_nonneg l) (le_max_left _ _)
  have htotR :
      (fpdGainOps l m N k : ℝ) ≤
        (21 : ℝ) * (max (l : ℝ) (m : ℝ) ^ 3 * ((N - k : ℕ) : ℝ) * (2 : ℝ) ^ (N - k)) := by
    have hnat : (fpdGainOps l m N k : ℝ) ≤
        ((21 * max l m ^ 3 * (N - k) * 2 ^ (N - k) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (fpdGainOps_le l m N k hN)
    push_cast at hnat
    exact hnat.trans_eq (by ring)
  have hnormR :
      ‖max (l : ℝ) (m : ℝ) ^ 3 * ((N - k : ℕ) : ℝ) * (2 : ℝ) ^ (N - k)‖ =
        max (l : ℝ) (m : ℝ) ^ 3 * ((N - k : ℕ) : ℝ) * (2 : ℝ) ^ (N - k) :=
    Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hmax_nonneg 3) (Nat.cast_nonneg _))
        (pow_nonneg (by norm_num) _))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), hnormR]
  exact htotR

/-- **Property 2 (uniform in $\ell, m$, and remaining horizon $d = N - k$)**:
`fpdGainOps l m (k + d) k = O(max(l, m)^3 d 2^d)` along `(l, m, d) → Filter.atTop`. -/
theorem isBigO_fpdGainOps_uniform (k : ℕ) :
    (fun p : ℕ × ℕ × ℕ ↦ (fpdGainOps p.1 p.2.1 (k + p.2.2) k : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ × ℕ ↦
        ((max p.1 p.2.1 : ℝ) ^ 3) * (p.2.2 : ℝ) * (2 : ℝ) ^ p.2.2) := by
  refine Asymptotics.IsBigO.of_bound 21
    (Filter.eventually_atTop.mpr ⟨(0, 0, 1), fun ⟨l, m, d⟩ hd ↦ ?_⟩)
  have hd1 : k < k + d := by
    have h : 1 ≤ d := hd.2.2
    omega
  have hmax_nonneg : 0 ≤ max (l : ℝ) (m : ℝ) := le_trans (Nat.cast_nonneg l) (le_max_left _ _)
  have htotR :
      (fpdGainOps l m (k + d) k : ℝ) ≤
        (21 : ℝ) * (max (l : ℝ) (m : ℝ) ^ 3 * (d : ℝ) * (2 : ℝ) ^ d) := by
    have hnat : (fpdGainOps l m (k + d) k : ℝ) ≤
        ((21 * max l m ^ 3 * (k + d - k) * 2 ^ (k + d - k) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (fpdGainOps_le l m (k + d) k hd1)
    simp only [Nat.add_sub_cancel_left] at hnat
    push_cast at hnat
    exact hnat.trans_eq (by ring)
  have hnormR :
      ‖max (l : ℝ) (m : ℝ) ^ 3 * (d : ℝ) * (2 : ℝ) ^ d‖ =
        max (l : ℝ) (m : ℝ) ^ 3 * (d : ℝ) * (2 : ℝ) ^ d :=
    Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hmax_nonneg 3) (Nat.cast_nonneg d))
        (pow_nonneg (by norm_num) d))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), hnormR]
  exact htotR

end ComparativeAndComplexity

end Papers.arxiv_1103_5405
