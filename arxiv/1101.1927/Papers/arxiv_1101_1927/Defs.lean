module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hwee Kuan Lee, "A Finite State Model for
   Time Travel", arXiv:1101.1927 (v1), https://arxiv.org/abs/1101.1927. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Definitions for the Finite-State Time Travel Model

Formalizes the graphical models, discrete-time Markov chain path weights, backward-loop path
weights, conditional probability constraints, and the prefix/loop transition operators `U` and `V`
from Hwee Kuan Lee, *A Finite State Model for Time Travel* (`arXiv:1101.1927v1`, Section II and
Appendix A / Section IV).

## Main declarations

- `Papers.arxiv_1101_1927.mcDigraph`: acyclic directed chain representing a standard finite
  Markov chain (Fig. 1).
- `Papers.arxiv_1101_1927.loopDigraph`: directed cyclic graph adding a backward arrow from time
  `k` to time `i` (Fig. 2).
- `Papers.arxiv_1101_1927.mcPathProb`: standard Markov chain sequence probability `P_{mc}(π_n)`
  (Eq. (4)).
- `Papers.arxiv_1101_1927.loopPathProb`: backward-loop sequence probability `P(π_n)` (Eq. (5)).
- `Papers.arxiv_1101_1927.IsLoopCondProb`: range and local normalization constraints on `T_hat`
  (Eqs. (6) and (8)).
- `Papers.arxiv_1101_1927.intervalTransition`, `prefixDist`, `loopForwardMatrix`: multi-step
  forward transition products yielding `U(σ_{i-1})` (Eq. (24)) and `V(σ_k | σ_i)` (Eq. (25)).
- `Papers.arxiv_1101_1927.SatisfiesTV`: global consistency condition `∑_{σ_i, σ_k} T_hat V = 1`
  (Eq. (9)).

## Source correspondence

- `9.tex`, Section II (Figs. 1–2, Eqs. (4)–(9)) and Appendix A
  (Section IV, Eqs. (21)–(27)).
-/

public section

namespace Papers.arxiv_1101_1927

open Matrix ProbabilityTheory

section GraphicalModels

/-- Directed chain `0 → 1 → ... → n - 1` modeling a finite-horizon Markov chain (Fig. 1). -/
def mcDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.1 + 1 = v.1

theorem mcDigraph_def (n : ℕ) : mcDigraph n = ⟨fun u v ↦ u.1 + 1 = v.1⟩ := by rfl

@[simp]
theorem mcDigraph_adj (n : ℕ) (u v : Fin n) : (mcDigraph n).Adj u v ↔ u.1 + 1 = v.1 := by rfl

private theorem transGen_mcDigraph_lt {n : ℕ} {u v : Fin n}
    (h : Relation.TransGen (mcDigraph n).Adj u v) : u.1 < v.1 := by
  induction h with
  | single huv =>
      rw [mcDigraph_adj] at huv
      omega
  | tail _ hbc ih =>
      rw [mcDigraph_adj] at hbc
      omega

/-- The Markov chain directed graph `mcDigraph n` is acyclic: no vertex has a non-trivial
directed walk back to itself. -/
theorem mcDigraph_acyclic (n : ℕ) (v : Fin n) :
    ¬ Relation.TransGen (mcDigraph n).Adj v v := by
  intro h
  exact Nat.lt_irrefl v.1 (transGen_mcDigraph_lt h)

/-- `mcDigraph n` satisfies `Digraph.IsAcyclic`. -/
theorem mcDigraph_isAcyclic (n : ℕ) : (mcDigraph n).IsAcyclic :=
  (Digraph.isAcyclic_iff).mpr (mcDigraph_acyclic n)

/-- Directed cyclic graph obtained from `mcDigraph n` by adding a backward time-travel edge
`k → i` (Fig. 2). -/
def loopDigraph (n : ℕ) (i k : Fin n) : Digraph (Fin n) where
  Adj u v := u.1 + 1 = v.1 ∨ (u = k ∧ v = i)

theorem loopDigraph_def (n : ℕ) (i k : Fin n) :
    loopDigraph n i k = ⟨fun u v ↦ u.1 + 1 = v.1 ∨ (u = k ∧ v = i)⟩ := by rfl

@[simp]
theorem loopDigraph_adj (n : ℕ) (i k u v : Fin n) :
    (loopDigraph n i k).Adj u v ↔ u.1 + 1 = v.1 ∨ (u = k ∧ v = i) := by rfl

private theorem transGen_loopDigraph_forward {n : ℕ} (i k : Fin n) :
    ∀ d : ℕ, ∀ u v : Fin n, u.1 + d = v.1 → 0 < d →
      Relation.TransGen (loopDigraph n i k).Adj u v
  | 0, _, _, _, hd => absurd hd (Nat.lt_irrefl 0)
  | 1, u, v, huv, _ =>
      Relation.TransGen.single (Or.inl huv)
  | d + 2, u, v, huv, _ => by
      have hw : u.1 + (d + 1) < n := by omega
      let w : Fin n := ⟨u.1 + (d + 1), hw⟩
      have h1 : Relation.TransGen (loopDigraph n i k).Adj u w :=
        transGen_loopDigraph_forward i k (d + 1) u w rfl (Nat.succ_pos d)
      have h2 : (loopDigraph n i k).Adj w v := Or.inl (by simp [w]; omega)
      exact h1.tail h2

/-- Whenever time travel goes strictly backward (`i < k`), `loopDigraph n i k` contains a directed
cycle from `i` through `k` and back to `i`. -/
theorem loopDigraph_cycle {n : ℕ} {i k : Fin n} (hik : i < k) :
    Relation.TransGen (loopDigraph n i k).Adj i i := by
  have hk_sub : 0 < k.1 - i.1 := Nat.sub_pos_of_lt hik
  have hk_add : i.1 + (k.1 - i.1) = k.1 := Nat.add_sub_cancel' (Nat.le_of_lt hik)
  have hfwd : Relation.TransGen (loopDigraph n i k).Adj i k :=
    transGen_loopDigraph_forward i k (k.1 - i.1) i k hk_add hk_sub
  exact hfwd.tail (Or.inr ⟨rfl, rfl⟩)

/-- Whenever time travel goes strictly backward (`i < k`), `loopDigraph n i k` is not acyclic. -/
theorem loopDigraph_not_isAcyclic {n : ℕ} {i k : Fin n} (hik : i < k) :
    ¬ (loopDigraph n i k).IsAcyclic :=
  fun h ↦ (Digraph.isAcyclic_iff.mp h i) (loopDigraph_cycle hik)

end GraphicalModels

section PathWeights

variable {Ω : Type*} {m : ℕ}

/-- Standard Markov chain sequence probability `P_{mc}(π) = p(π 0) ∏ j, T j (π (j+1)) (π j)`
(Eq. (4)). Transition matrices are indexed `T j new old` so columns sum to `1`. -/
def mcPathProb (p : Ω → ℝ) (T : Fin m → Matrix Ω Ω ℝ) (π : Fin (m + 1) → Ω) : ℝ :=
  p (π 0) * ∏ j : Fin m, T j (π j.succ) (π j.castSucc)

theorem mcPathProb_def (p : Ω → ℝ) (T : Fin m → Matrix Ω Ω ℝ) :
    mcPathProb p T = fun π ↦ p (π 0) * ∏ j : Fin m, T j (π j.succ) (π j.castSucc) := by rfl

@[simp]
theorem mcPathProb_apply (p : Ω → ℝ) (T : Fin m → Matrix Ω Ω ℝ) (π : Fin (m + 1) → Ω) :
    mcPathProb p T π = p (π 0) * ∏ j : Fin m, T j (π j.succ) (π j.castSucc) := by rfl

/-- Time-travel loop sequence probability `P(π)` (Eq. (5)), where the single transition step
`i₀ : Fin m` (from time `i₀.castSucc` to `i₀.succ`) is replaced by `T_hat` conditioned on the
previous state `π i₀.castSucc` and the future state `π k`. -/
def loopPathProb (i₀ : Fin m) (k : Fin (m + 1)) (p : Ω → ℝ) (T : Fin m → Matrix Ω Ω ℝ)
    (T_hat : Ω → Ω → Ω → ℝ) (π : Fin (m + 1) → Ω) : ℝ :=
  p (π 0) * ∏ j : Fin m,
    (if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k) else T j (π j.succ) (π j.castSucc))

theorem loopPathProb_def (i₀ : Fin m) (k : Fin (m + 1)) (p : Ω → ℝ)
    (T : Fin m → Matrix Ω Ω ℝ) (T_hat : Ω → Ω → Ω → ℝ) :
    loopPathProb i₀ k p T T_hat = fun π ↦ p (π 0) * ∏ j : Fin m,
      (if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
        else T j (π j.succ) (π j.castSucc)) := by
  rfl

@[simp]
theorem loopPathProb_apply (i₀ : Fin m) (k : Fin (m + 1)) (p : Ω → ℝ)
    (T : Fin m → Matrix Ω Ω ℝ) (T_hat : Ω → Ω → Ω → ℝ) (π : Fin (m + 1) → Ω) :
    loopPathProb i₀ k p T T_hat π = p (π 0) * ∏ j : Fin m,
      (if j = i₀ then T_hat (π j.succ) (π j.castSucc) (π k)
        else T j (π j.succ) (π j.castSucc)) := by
  rfl

/-- When the loop transition `T_hat` agrees with `T i₀` regardless of the future state `σ_k`,
`loopPathProb` reduces identically to the standard Markov chain weight `mcPathProb`. -/
theorem loopPathProb_eq_mcPathProb_of_indep (i₀ : Fin m) (k : Fin (m + 1)) (p : Ω → ℝ)
    (T : Fin m → Matrix Ω Ω ℝ) {T_hat : Ω → Ω → Ω → ℝ}
    (h : ∀ a b c : Ω, T_hat a b c = T i₀ a b) :
    loopPathProb i₀ k p T T_hat = mcPathProb p T := by
  funext π
  simp only [loopPathProb_apply, mcPathProb_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · subst hj
    exact h (π j.succ) (π j.castSucc) (π k)
  · rfl

/-- Local probability constraints (Eqs. (6) and (8)) on the loop transition
function `T_hat σ_i σ_{i-1} σ_k`: every entry is non-negative and sums over `σ_i` to `1`. -/
def IsLoopCondProb [Fintype Ω] (T_hat : Ω → Ω → Ω → ℝ) : Prop :=
  (∀ a b c : Ω, 0 ≤ T_hat a b c) ∧ (∀ b c : Ω, ∑ a : Ω, T_hat a b c = 1)

theorem isLoopCondProb_def [Fintype Ω] (T_hat : Ω → Ω → Ω → ℝ) :
    IsLoopCondProb T_hat =
      ((∀ a b c : Ω, 0 ≤ T_hat a b c) ∧ (∀ b c : Ω, ∑ a : Ω, T_hat a b c = 1)) := by rfl

@[simp]
theorem isLoopCondProb_iff [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ} :
    IsLoopCondProb T_hat ↔
      (∀ a b c : Ω, 0 ≤ T_hat a b c) ∧ (∀ b c : Ω, ∑ a : Ω, T_hat a b c = 1) := by rfl

theorem isLoopCondProb_iff_colStochastic [Fintype Ω] [DecidableEq Ω]
    {T_hat : Ω → Ω → Ω → ℝ} :
    IsLoopCondProb T_hat ↔ ∀ c : Ω, Matrix.of (fun a b ↦ T_hat a b c) ∈ colStochastic ℝ Ω := by
  simp only [isLoopCondProb_iff, mem_colStochastic_iff_sum, Matrix.of_apply]
  constructor
  · rintro ⟨h1, h2⟩ c
    exact ⟨fun a b ↦ h1 a b c, fun b ↦ h2 b c⟩
  · intro h
    exact ⟨fun a b c ↦ (h c).1 a b, fun b c ↦ (h c).2 b⟩

theorem IsLoopCondProb.nonneg [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ}
    (h : IsLoopCondProb T_hat) (a b c : Ω) : 0 ≤ T_hat a b c :=
  h.1 a b c

theorem IsLoopCondProb.sum_eq_one [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ}
    (h : IsLoopCondProb T_hat) (b c : Ω) : ∑ a : Ω, T_hat a b c = 1 :=
  h.2 b c

theorem IsLoopCondProb.isProbDist [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ}
    (h : IsLoopCondProb T_hat) (b c : Ω) : IsProbDist (fun a ↦ T_hat a b c) :=
  (isProbDist_iff).mpr ⟨fun a ↦ h.nonneg a b c, h.sum_eq_one b c⟩

theorem IsLoopCondProb.le_one [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ}
    (h : IsLoopCondProb T_hat) (a b c : Ω) : T_hat a b c ≤ 1 :=
  (h.isProbDist b c).le_one a

end PathWeights

section IntervalTransitions

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}

/-- Product of `len` consecutive forward transition matrices starting at index `a`. -/
def stepRangeProd (T : Fin m → Matrix Ω Ω ℝ) (a : ℕ) : ℕ → Matrix Ω Ω ℝ
  | 0 => 1
  | len + 1 =>
      if h : a + len < m then T ⟨a + len, h⟩ * stepRangeProd T a len
      else stepRangeProd T a len

@[simp]
theorem stepRangeProd_zero (T : Fin m → Matrix Ω Ω ℝ) (a : ℕ) :
    stepRangeProd T a 0 = 1 := by rfl

theorem stepRangeProd_succ (T : Fin m → Matrix Ω Ω ℝ) (a len : ℕ) :
    stepRangeProd T a (len + 1) =
      if h : a + len < m then T ⟨a + len, h⟩ * stepRangeProd T a len
      else stepRangeProd T a len := by
  rfl

@[simp]
theorem stepRangeProd_succ_of_lt (T : Fin m → Matrix Ω Ω ℝ) {a len : ℕ} (h : a + len < m) :
    stepRangeProd T a (len + 1) = T ⟨a + len, h⟩ * stepRangeProd T a len := by
  rw [stepRangeProd_succ]
  split_ifs
  rfl

theorem stepRangeProd_add (T : Fin m → Matrix Ω Ω ℝ) (a len₁ len₂ : ℕ) :
    stepRangeProd T a (len₁ + len₂) =
      stepRangeProd T (a + len₁) len₂ * stepRangeProd T a len₁ := by
  induction len₂ with
  | zero => simp
  | succ len₂ ih =>
      rw [← Nat.add_assoc, stepRangeProd_succ, stepRangeProd_succ]
      split_ifs with h1 h2 h2
      · have hfin : (⟨a + (len₁ + len₂), h1⟩ : Fin m) = ⟨a + len₁ + len₂, h2⟩ :=
          Fin.ext (Nat.add_assoc a len₁ len₂).symm
        rw [hfin, ih, Matrix.mul_assoc]
      · omega
      · omega
      · rw [ih]

theorem stepRangeProd_mem_colStochastic {T : Fin m → Matrix Ω Ω ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) (a : ℕ) :
    ∀ len : ℕ, stepRangeProd T a len ∈ colStochastic ℝ Ω
  | 0 => by
      rw [stepRangeProd_zero]
      exact Submonoid.one_mem (colStochastic ℝ Ω)
  | len + 1 => by
      rw [stepRangeProd_succ]
      split_ifs with h
      · exact Submonoid.mul_mem (colStochastic ℝ Ω) (hT ⟨a + len, h⟩)
          (stepRangeProd_mem_colStochastic hT a len)
      · exact stepRangeProd_mem_colStochastic hT a len

/-- Multi-step forward transition matrix from time `a` to time `b` (`a ≤ b ≤ m`). -/
def intervalTransition (T : Fin m → Matrix Ω Ω ℝ) (a b : ℕ) : Matrix Ω Ω ℝ :=
  stepRangeProd T a (b - a)

theorem intervalTransition_def (T : Fin m → Matrix Ω Ω ℝ) (a b : ℕ) :
    intervalTransition T a b = stepRangeProd T a (b - a) := by rfl

@[simp]
theorem intervalTransition_self (T : Fin m → Matrix Ω Ω ℝ) (a : ℕ) :
    intervalTransition T a a = 1 := by
  simp [intervalTransition_def]

theorem intervalTransition_succ_right (T : Fin m → Matrix Ω Ω ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b < m) :
    intervalTransition T a (b + 1) = T ⟨b, hb⟩ * intervalTransition T a b := by
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  have hadd : a + (b - a) = b := Nat.add_sub_of_le hab
  have hlt : a + (b - a) < m := by omega
  rw [intervalTransition_def, hsub, stepRangeProd_succ_of_lt T hlt]
  have hfin : (⟨a + (b - a), hlt⟩ : Fin m) = ⟨b, hb⟩ := Fin.ext hadd
  rw [hfin, intervalTransition_def]

theorem intervalTransition_mul_intervalTransition (T : Fin m → Matrix Ω Ω ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalTransition T b c * intervalTransition T a b = intervalTransition T a c := by
  rw [intervalTransition_def, intervalTransition_def, intervalTransition_def]
  have hc : c - a = (b - a) + (c - b) := by omega
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  rw [hc, stepRangeProd_add, hba]

theorem intervalTransition_mem_colStochastic {T : Fin m → Matrix Ω Ω ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) (a b : ℕ) :
    intervalTransition T a b ∈ colStochastic ℝ Ω := by
  rw [intervalTransition_def]
  exact stepRangeProd_mem_colStochastic hT a (b - a)

/-- Propagating a probability distribution vector through a column-stochastic transition matrix
preserves `IsProbDist`. -/
theorem isProbDist_mulVec_of_mem_colStochastic {P : Matrix Ω Ω ℝ} {p : Ω → ℝ}
    (hP : P ∈ colStochastic ℝ Ω) (hp : IsProbDist p) :
    IsProbDist (P *ᵥ p) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ nonneg_mulVec_of_mem_colStochastic hP hp.nonneg i, ?_⟩
  rw [sum_mulVec_of_mem_colStochastic hP, hp.sum_eq_one]

/-- Marginal state distribution `U(σ_{i-1})` right before the loop transition step `i₀`
(Appendix A / Section IV, Eq. (24)). -/
def prefixDist (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (p : Ω → ℝ) : Ω → ℝ :=
  intervalTransition T 0 i₀.1 *ᵥ p

theorem prefixDist_def (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (p : Ω → ℝ) :
    prefixDist T i₀ p = intervalTransition T 0 i₀.1 *ᵥ p := by rfl

@[simp]
theorem prefixDist_apply (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (p : Ω → ℝ) (s : Ω) :
    prefixDist T i₀ p s = (intervalTransition T 0 i₀.1 *ᵥ p) s := by rfl

@[simp]
theorem prefixDist_zero [NeZero m] (T : Fin m → Matrix Ω Ω ℝ) (p : Ω → ℝ) :
    prefixDist T 0 p = p := by
  simp [prefixDist_def]

theorem isProbDist_prefixDist {T : Fin m → Matrix Ω Ω ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) {p : Ω → ℝ} (hp : IsProbDist p) (i₀ : Fin m) :
    IsProbDist (prefixDist T i₀ p) :=
  isProbDist_mulVec_of_mem_colStochastic (intervalTransition_mem_colStochastic hT 0 i₀.1) hp

/-- Forward transition matrix `V(σ_k | σ_i)` between the post-loop time `i₀.succ` and future
time `k` (Appendix A / Section IV, Eq. (25)). -/
def loopForwardMatrix (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (k : Fin (m + 1)) :
    Matrix Ω Ω ℝ :=
  intervalTransition T (i₀.1 + 1) k.1

theorem loopForwardMatrix_def (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (k : Fin (m + 1)) :
    loopForwardMatrix T i₀ k = intervalTransition T (i₀.1 + 1) k.1 := by rfl

@[simp]
theorem loopForwardMatrix_apply (T : Fin m → Matrix Ω Ω ℝ) (i₀ : Fin m) (k : Fin (m + 1))
    (sFut sCurr : Ω) :
    loopForwardMatrix T i₀ k sFut sCurr =
      intervalTransition T (i₀.1 + 1) k.1 sFut sCurr := by rfl

theorem loopForwardMatrix_mem_colStochastic {T : Fin m → Matrix Ω Ω ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ Ω) (i₀ : Fin m) (k : Fin (m + 1)) :
    loopForwardMatrix T i₀ k ∈ colStochastic ℝ Ω :=
  intervalTransition_mem_colStochastic hT (i₀.1 + 1) k.1

end IntervalTransitions

section ConsistencyCondition

/-- Global probability consistency condition (Eq. (9)): for every previous state `sPrev`,
`∑_{sCurr, sFut} T_hat(sCurr | sPrev, sFut) * V(sFut | sCurr) = 1`. -/
def SatisfiesTV {Ω : Type*} [Fintype Ω] (T_hat : Ω → Ω → Ω → ℝ) (V : Matrix Ω Ω ℝ) : Prop :=
  ∀ sPrev : Ω, ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr = 1

theorem satisfiesTV_def {Ω : Type*} [Fintype Ω] (T_hat : Ω → Ω → Ω → ℝ) (V : Matrix Ω Ω ℝ) :
    SatisfiesTV T_hat V =
      (∀ sPrev : Ω, ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr = 1) := by
  rfl

@[simp]
theorem satisfiesTV_iff {Ω : Type*} [Fintype Ω] {T_hat : Ω → Ω → Ω → ℝ} {V : Matrix Ω Ω ℝ} :
    SatisfiesTV T_hat V ↔
      ∀ sPrev : Ω, ∑ sCurr : Ω, ∑ sFut : Ω, T_hat sCurr sPrev sFut * V sFut sCurr = 1 := by
  rfl

end ConsistencyCondition

end Papers.arxiv_1101_1927
