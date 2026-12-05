module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Jain and Shengyu Zhang, "The Influence
   Lower Bound Via Query Elimination", toc-v007a010, DOI:
   https://doi.org/10.4086/toc.2011.v007a010. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v007a010.QueryElimination
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# The OSSS Inequality and the Transitive Monotone Lower Bound

Formalization of Theorem 1.2 (O'Donnell–Saks–Schramm–Servedio 2005) and its Section 1 application
together with the O'Donnell–Servedio monotone bound to transitive monotone Boolean functions
in Rahul Jain and Shengyu Zhang,
*The Influence Lower Bound Via Query Elimination*
(`toc-v007a010`, doi:10.4086/toc.2011.v007a010).

We prove the full OSSS covariance inequality on arbitrary independent product distributions
`pi p` over finite coordinate alphabets, obtaining the exact `Var[f] / 2` constant of Theorem 1.2
under standard Lean axioms. We also prove the O'Donnell–Servedio monotone lower bound under
`μ_p^{\otimes n}`, the existence of the critical threshold `p ∈ (0, 1)` for nonconstant monotone
Boolean functions, and the resulting `n ^ (2 / 3)` lower bound for transitive monotone Boolean
functions discussed in Section 1.

## Main definitions

* `Papers.«toc-v007a010».distCov`: covariance `E[G * F] - E[G] * E[F]` under a distribution `ν`.
* `Papers.«toc-v007a010».biasPMF`: the distribution `μ_p` on `Bool` assigning probability `p` to
  `false` (`-1`) and `1 - p` to `true` (`+1`).

## Main results

* `Papers.«toc-v007a010».abs_distCov_signVal_le_two_mul_sum_influence`: general OSSS covariance
  bound `|Cov(t(X), f(X))| ≤ 2 ∑ i, δᵢ(t) inf_i(f, p)`.
* `Papers.«toc-v007a010».theorem_1_2_weighted`,
  `Papers.«toc-v007a010».theorem_1_2_query_complexity`,
  `Papers.«toc-v007a010».theorem_1_2_query_complexity_iid`: Theorem 1.2 (OSSS 2005) with the exact
  `Var[f] / 2` constant.
* `Papers.«toc-v007a010».odonnell_servedio_monotone_bound`: Section 1 monotone lower bound
  `D_0^{μ_p^{\otimes n}}(f) ≥ (∑ i, inf_i(f, μ_p)) ^ 2 * log₂(1 / (p (1 - p)))`.
* `Papers.«toc-v007a010».exists_critical_threshold_of_monotone`: existence of the critical
  threshold `p ∈ (0, 1)` where `Pr_{μ_p^{\otimes n}}[f(X) = true] = 1 / 2`.
* `Papers.«toc-v007a010».transitive_monotone_query_complexity_ge`: Section 1 `Ω(n^{2/3})` lower
  bound (`D_0^{μ_p^{\otimes n}}(f) ≥ n ^ (2 / 3)`) for nonconstant transitive monotone Boolean
  functions.
-/

public section

namespace Papers.toc_v007a010

open Convexity Finset Function
open Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Covariance and the OSSS Inequality (Theorem 1.2) -/

section OSSS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Covariance `E[G * F] - E[G] * E[F]` under a finite distribution `ν`. -/
noncomputable def distCov (ν : PMF (∀ i, α i)) (G F : (∀ i, α i) → ℝ) : ℝ :=
  distExpect ν (fun x => G x * F x) - distExpect ν G * distExpect ν F

theorem distCov_self (ν : PMF (∀ i, α i)) (F : (∀ i, α i) → ℝ) :
    distCov ν F F = distVariance ν F := by
  simp [distCov, distVariance_eq, sq]

theorem distCov_const_left (ν : PMF (∀ i, α i)) (c : ℝ) (F : (∀ i, α i) → ℝ) :
    distCov ν (fun _ => c) F = 0 := by
  rw [distCov, distExpect_eq_sum, distExpect_eq_sum, distExpect_eq_sum]
  have h1 : (∑ x, (ν x).toReal * (c * F x)) = c * ∑ x, (ν x).toReal * F x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : (∑ x, (ν x).toReal * c) = c := by
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  rw [h1, h2, sub_self]

/-- Double-sum representation `Cov(G, F) = E_{X, Y}[G(X) (F(X) - F(Y))]`. -/
theorem distCov_eq_sum_sub (ν : PMF (∀ i, α i)) (G F : (∀ i, α i) → ℝ) :
    distCov ν G F =
      ∑ x, (ν x).toReal * ∑ y, (ν y).toReal * (G x * (F x - F y)) := by
  have hinner (x : ∀ i, α i) :
      ∑ y, (ν y).toReal * (G x * (F x - F y)) = G x * F x - G x * distExpect ν F := by
    have hpt (y : ∀ i, α i) :
        (ν y).toReal * (G x * (F x - F y)) =
          (ν y).toReal * (G x * F x) - G x * ((ν y).toReal * F y) := by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_toReal, one_mul,
      distExpect_eq_sum]
  simp_rw [hinner]
  have houter (x : ∀ i, α i) :
      (ν x).toReal * (G x * F x - G x * distExpect ν F) =
        (ν x).toReal * (G x * F x) - ((ν x).toReal * G x) * distExpect ν F := by ring
  simp_rw [houter, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [distCov, distExpect_eq_sum]

/-- Averaging the coordinate-`j` influence of `x ↦ f (update x i b)` over `b ~ p i` recovers
`influence p f j` whenever `j ≠ i`. -/
theorem sum_influence_update_of_ne (p : ∀ k, PMF (α k)) (f : (∀ k, α k) → Bool)
    {i j : ι} (hji : j ≠ i) :
    ∑ b, (p i b).toReal * influence p (fun x => f (Function.update x i b)) j =
      influence p f j := by
  simp only [influence_eq_sum]
  calc
    (∑ b, (p i b).toReal * ∑ x, (pi p x).toReal *
        ∑ c, (p j c).toReal *
          if f (Function.update x i b) = f (Function.update (Function.update x j c) i b)
          then (0 : ℝ) else 1)
      = ∑ b, ∑ x, (p i b).toReal * ((pi p x).toReal *
          ∑ c, (p j c).toReal *
            if f (Function.update x i b) = f (Function.update (Function.update x j c) i b)
            then (0 : ℝ) else 1) :=
        Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    _ = ∑ x, ∑ b, (p i b).toReal * ((pi p x).toReal *
          ∑ c, (p j c).toReal *
            if f (Function.update x i b) = f (Function.update (Function.update x j c) i b)
            then (0 : ℝ) else 1) := Finset.sum_comm
    _ = ∑ x, (pi p x).toReal * ∑ b, (p i b).toReal *
          ∑ c, (p j c).toReal *
            if f (Function.update x i b) = f (Function.update (Function.update x i b) j c)
            then (0 : ℝ) else 1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_left_comm]
        congr 2
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Function.update_comm hji.symm]
    _ = _ := (sum_pi_mul_update p i (fun x =>
          ∑ c, (p j c).toReal * if f x = f (Function.update x j c) then (0 : ℝ) else 1)).symm

private theorem abs_signVal_mul_sub (u v w : Bool) :
    |Cslib.BitString.signVal u * (Cslib.BitString.signVal v - Cslib.BitString.signVal w)| =
      2 * if v = w then (0 : ℝ) else 1 := by
  cases u <;> cases v <;> cases w <;> norm_num [Cslib.BitString.signVal]

/-- Induction engine for the OSSS covariance inequality on deterministic query trees. -/
private theorem abs_distCov_signVal_le_aux (p : ∀ k, PMF (α k)) :
    ∀ (k : ℕ) (t : QueryTree ι α Bool) (f : (∀ k, α k) → Bool), t.depth ≤ k →
      |distCov (pi p) (fun x => Cslib.BitString.signVal (t.eval x))
          (fun x => Cslib.BitString.signVal (f x))| ≤
        2 * ∑ j, t.queryProb (pi p) j * influence p f j := by
  intro k
  induction k with
  | zero =>
    intro t f ht
    cases t with
    | leaf z => simp [distCov_const_left]
    | node i branch => simp only [QueryTree.depth_node] at ht; omega
  | succ k ih =>
    intro t f ht
    cases t with
    | leaf z => simp [distCov_const_left]
    | node i branch =>
      let G : (∀ k, α k) → ℝ := fun x => Cslib.BitString.signVal ((QueryTree.node i branch).eval x)
      let F : (∀ k, α k) → ℝ := fun x => Cslib.BitString.signVal (f x)
      let A : ℝ := ∑ x, (pi p x).toReal *
        ∑ b, (p i b).toReal * (G x * (F x - F (Function.update x i b)))
      let B : ℝ := ∑ a, (p i a).toReal * ∑ b, (p i b).toReal *
        distCov (pi p) (fun x => Cslib.BitString.signVal (((branch a).restrictCoord i a).eval x))
          (fun x => Cslib.BitString.signVal (f (Function.update x i b)))
      -- Step 1: Split `Cov(G, F) = A + B`.
      have hsplit : distCov (pi p) G F = A + B := by
        rw [distCov_eq_sum_sub]
        have hsum_split :
            (∑ x, (pi p x).toReal * ∑ y, (pi p y).toReal * (G x * (F x - F y))) =
              (∑ x, (pi p x).toReal *
                  ∑ y, (pi p y).toReal * (G x * (F x - F (Function.update x i (y i))))) +
                (∑ x, (pi p x).toReal *
                  ∑ y, (pi p y).toReal * (G x * (F (Function.update x i (y i)) - F y))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [hsum_split]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => congrArg ((pi p x).toReal * ·) ?_
          exact sum_pi_mul_eval p i (fun b => G x * (F x - F (Function.update x i b)))
        · -- Step 1b: Resample `x i` as `a` and `y i` as `b` to express the tail as `B`.
          rw [sum_pi_mul_update p i (fun x =>
            ∑ y, (pi p y).toReal * (G x * (F (Function.update x i (y i)) - F y)))]
          have hinner (x : ∀ k, α k) (a : α i) :
              (∑ y, (pi p y).toReal *
                  (G (Function.update x i a) *
                    (F (Function.update (Function.update x i a) i (y i)) - F y))) =
                ∑ b, (p i b).toReal * ∑ y, (pi p y).toReal *
                  (Cslib.BitString.signVal (((branch a).restrictCoord i a).eval x) *
                    (F (Function.update x i b) - F (Function.update y i b))) := by
            rw [sum_pi_mul_update p i (fun y =>
              G (Function.update x i a) *
                (F (Function.update (Function.update x i a) i (y i)) - F y))]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun y _ => ?_
            have hGa : G (Function.update x i a) =
                Cslib.BitString.signVal (((branch a).restrictCoord i a).eval x) := by
              simp only [G, QueryTree.eval_restrictCoord, QueryTree.eval_node,
                Function.update_self]
            rw [hGa, Function.update_idem, Function.update_self]
            ring
          simp_rw [hinner, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [distCov_eq_sum_sub, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      -- Step 2: Bound `|A| ≤ 2 * inf_i(f, p)`.
      have hA : |A| ≤ 2 * influence p f i := by
        calc
          |A| ≤ ∑ x, |(pi p x).toReal *
                ∑ b, (p i b).toReal * (G x * (F x - F (Function.update x i b)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x, (pi p x).toReal *
                ∑ b, (p i b).toReal * |G x * (F x - F (Function.update x i b))| := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ = 2 * influence p f i := by
              simp only [G, F, abs_signVal_mul_sub, influence_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
      -- Step 3: Bound `|B| ≤ 2 * ∑ j ≠ i, δ_j(t) * inf_j(f, p)` by IH.
      have hB : |B| ≤ 2 * ∑ j ∈ Finset.univ.erase i,
          (QueryTree.node i branch).queryProb (pi p) j * influence p f j := by
        have hstep (a : α i) (b : α i) :
            |distCov (pi p)
                (fun x => Cslib.BitString.signVal (((branch a).restrictCoord i a).eval x))
                (fun x => Cslib.BitString.signVal (f (Function.update x i b)))| ≤
              2 * ∑ j, ((branch a).restrictCoord i a).queryProb (pi p) j *
                influence p (fun x => f (Function.update x i b)) j := by
          have hd : ((branch a).restrictCoord i a).depth ≤ k := by
            have h1 := (branch a).depth_restrictCoord_le i a
            have h2 := QueryTree.depth_branch_lt i branch a
            omega
          exact ih ((branch a).restrictCoord i a) (fun x => f (Function.update x i b)) hd
        have hrearr :
            (∑ a, (p i a).toReal * ∑ b, (p i b).toReal *
                (2 * ∑ j, ((branch a).restrictCoord i a).queryProb (pi p) j *
                  influence p (fun x => f (Function.update x i b)) j)) =
              2 * ∑ j,
                (∑ a, (p i a).toReal * ((branch a).restrictCoord i a).queryProb (pi p) j) *
                (∑ b, (p i b).toReal * influence p (fun x => f (Function.update x i b)) j) := by
          have hlhs :
              (∑ a, (p i a).toReal * ∑ b, (p i b).toReal *
                  (2 * ∑ j, ((branch a).restrictCoord i a).queryProb (pi p) j *
                    influence p (fun x => f (Function.update x i b)) j)) =
                ∑ j, ∑ a, ∑ b, (p i a).toReal * ((p i b).toReal *
                  (2 * (((branch a).restrictCoord i a).queryProb (pi p) j *
                    influence p (fun x => f (Function.update x i b)) j))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            trans ∑ a, ∑ j, ∑ b, (p i a).toReal * ((p i b).toReal *
                (2 * (((branch a).restrictCoord i a).queryProb (pi p) j *
                  influence p (fun x => f (Function.update x i b)) j)))
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
            · exact Finset.sum_comm
          rw [hlhs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        calc
          |B| ≤ ∑ a, (p i a).toReal * ∑ b, (p i b).toReal *
                |distCov (pi p)
                  (fun x => Cslib.BitString.signVal (((branch a).restrictCoord i a).eval x))
                  (fun x => Cslib.BitString.signVal (f (Function.update x i b)))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ a, (p i a).toReal * ∑ b, (p i b).toReal *
                (2 * ∑ j, ((branch a).restrictCoord i a).queryProb (pi p) j *
                  influence p (fun x => f (Function.update x i b)) j) := by
              refine Finset.sum_le_sum fun a _ =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (hstep a b) ENNReal.toReal_nonneg
          _ = 2 * ∑ j,
                (∑ a, (p i a).toReal * ((branch a).restrictCoord i a).queryProb (pi p) j) *
                (∑ b, (p i b).toReal * influence p (fun x => f (Function.update x i b)) j) :=
              hrearr
          _ = 2 * ∑ j ∈ Finset.univ.erase i,
                (QueryTree.node i branch).queryProb (pi p) j * influence p f j := by
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hself :
                  (∑ a, (p i a).toReal * ((branch a).restrictCoord i a).queryProb (pi p) i) = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  rw [QueryTree.queryProb_restrictCoord_self, mul_zero]
              rw [hself, zero_mul, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hji := (Finset.mem_erase.mp hj).1
              rw [sum_queryProb_restrictCoord_of_ne p hji branch,
                sum_influence_update_of_ne p f hji]
      -- Step 4: Combine `|A| + |B|`.
      have hcomb :
          2 * influence p f i +
            2 * ∑ j ∈ Finset.univ.erase i,
              (QueryTree.node i branch).queryProb (pi p) j * influence p f j =
            2 * ∑ j, (QueryTree.node i branch).queryProb (pi p) j * influence p f j := by
        rw [← mul_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          QueryTree.queryProb_node_self, one_mul]
      calc
        |distCov (pi p) G F| = |A + B| := by rw [hsplit]
        _ ≤ |A| + |B| := abs_add_le A B
        _ ≤ 2 * ∑ j, (QueryTree.node i branch).queryProb (pi p) j * influence p f j := by
          linarith

/-- **OSSS covariance inequality** for arbitrary deterministic query trees under any independent
product distribution `pi p`:
`|Cov(t(X), f(X))| ≤ 2 * ∑ i, δᵢ(t) * inf_i(f, p)`. -/
theorem abs_distCov_signVal_le_two_mul_sum_influence (p : ∀ k, PMF (α k))
    (t : QueryTree ι α Bool) (f : (∀ k, α k) → Bool) :
    |distCov (pi p) (fun x => Cslib.BitString.signVal (t.eval x))
        (fun x => Cslib.BitString.signVal (f x))| ≤
      2 * ∑ j, t.queryProb (pi p) j * influence p f j :=
  abs_distCov_signVal_le_aux p t.depth t f le_rfl

/-- **Theorem 1.2 (O'Donnell–Saks–Schramm–Servedio 2005, weighted form)**:
for any independent product distribution `pi p`, any Boolean function `f`, and any zero-error
randomized query algorithm `P`,
`∑ i, δᵢ(P) * inf_i(f, p) ≥ Var[f] / 2`. -/
theorem theorem_1_2_weighted (p : ∀ k, PMF (α k)) (f : (∀ k, α k) → Bool)
    (P : RandomizedQueryTree ι α Bool) (hP : P.distributionalError (pi p) f = 0) :
    distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2 ≤
      ∑ i, P.queryProb (pi p) i * influence p f i := by
  have hdet (t : QueryTree ι α Bool) (ht : t ∈ P.weights.support) :
      distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2 ≤
        ∑ i, t.queryProb (pi p) i * influence p f i := by
    have ht0 : t.distributionalError (pi p) f = 0 :=
      (P.distributionalError_eq_zero_iff (pi p) f).mp hP t ht
    have heq : ∀ x ∈ (pi p).support, t.eval x = f x :=
      (t.distributionalError_eq_zero_iff (pi p) f).mp ht0
    have hcov_eq :
        distCov (pi p) (fun x => Cslib.BitString.signVal (t.eval x))
            (fun x => Cslib.BitString.signVal (f x)) =
          distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) := by
      rw [← distCov_self]
      have hexp1 :
          distExpect (pi p) (fun x => Cslib.BitString.signVal (t.eval x) *
              Cslib.BitString.signVal (f x)) =
            distExpect (pi p) (fun x => Cslib.BitString.signVal (f x) *
              Cslib.BitString.signVal (f x)) := by
        rw [distExpect_eq_sum, distExpect_eq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ (pi p).support
        · rw [heq x hx]
        · simp [(PMF.apply_eq_zero_iff (pi p) x).mpr hx]
      have hexp2 :
          distExpect (pi p) (fun x => Cslib.BitString.signVal (t.eval x)) =
            distExpect (pi p) (fun x => Cslib.BitString.signVal (f x)) := by
        rw [distExpect_eq_sum, distExpect_eq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ (pi p).support
        · rw [heq x hx]
        · simp [(PMF.apply_eq_zero_iff (pi p) x).mpr hx]
      simp only [distCov, hexp1, hexp2]
    have hbound := abs_distCov_signVal_le_two_mul_sum_influence p t f
    rw [hcov_eq] at hbound
    have hle := le_abs_self (distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)))
    linarith
  calc
    distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2
      = P.weights.sum fun _ w =>
          w * (distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2) := by
        rw [← Finsupp.sum_mul, P.total, one_mul]
    _ ≤ P.weights.sum fun t w => w * ∑ i, t.queryProb (pi p) i * influence p f i :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hdet t ht) (P.weights_nonneg t)
    _ = ∑ i, P.queryProb (pi p) i * influence p f i := by
        simp_rw [RandomizedQueryTree.queryProb_eq_sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

/-- Multiplicative (division-free) form of **Theorem 1.2**:
`Var[f] / 2 ≤ D_0^{pi p}(f) * inf_max(f, p)`. -/
theorem theorem_1_2_query_complexity_mul (p : ∀ k, PMF (α k)) (f : (∀ k, α k) → Bool) :
    distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2 ≤
      distExpectedQueryComplexity (pi p) 0 f * maxInfluence p f := by
  have hmax0 : 0 ≤ maxInfluence p f := maxInfluence_nonneg p f
  have hbound (P : RandomizedQueryTree ι α Bool) (hP : P.distributionalError (pi p) f ≤ 0) :
      distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2 ≤
        P.expectedQueries (pi p) * maxInfluence p f := by
    have hP0 : P.distributionalError (pi p) f = 0 :=
      le_antisymm hP (P.distributionalError_nonneg (pi p) f)
    calc
      distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 2
        ≤ ∑ i, P.queryProb (pi p) i * influence p f i := theorem_1_2_weighted p f P hP0
      _ ≤ ∑ i, P.queryProb (pi p) i * maxInfluence p f :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (influence_le_maxInfluence p f i) (P.queryProb_nonneg _ i)
      _ = (∑ i, P.queryProb (pi p) i) * maxInfluence p f := (Finset.sum_mul ..).symm
      _ ≤ P.expectedQueries (pi p) * maxInfluence p f :=
          mul_le_mul_of_nonneg_right (P.sum_queryProb_le_expectedQueries (pi p)) hmax0
  rcases hmax0.eq_or_lt with hzero | hpos
  · obtain ⟨x₀, -⟩ := (pi p).support_nonempty
    have : ∀ i, Nonempty (α i) := fun i => ⟨x₀ i⟩
    obtain ⟨t, ht, -⟩ := QueryTree.exists_eval_eq (α := α) f
    have hP : RandomizedQueryTree.distributionalError (StdSimplex.single t) (pi p) f ≤ 0 := by
      rw [RandomizedQueryTree.distributionalError_single,
        QueryTree.distributionalError_eq_zero_of_eval_eq ht]
    have hle := hbound (StdSimplex.single t) hP
    rw [← hzero, mul_zero] at hle ⊢
    exact hle
  · rw [← div_le_iff₀ hpos]
    exact le_distExpectedQueryComplexity le_rfl fun P hP => (div_le_iff₀ hpos).mpr (hbound P hP)

/-- If `Var[f] > 0`, then `maxInfluence p f > 0`. -/
theorem maxInfluence_pos_of_variance_pos (p : ∀ k, PMF (α k)) {f : (∀ k, α k) → Bool}
    (hvar : 0 < distVariance (pi p) (fun x => Cslib.BitString.signVal (f x))) :
    0 < maxInfluence p f := by
  have hmul := theorem_1_2_query_complexity_mul p f
  by_contra hle
  push Not at hle
  have hzero : maxInfluence p f = 0 := le_antisymm hle (maxInfluence_nonneg p f)
  rw [hzero, mul_zero] at hmul
  linarith

/-- **Theorem 1.2 (O'Donnell–Saks–Schramm–Servedio 2005, query complexity form)**:
`D_0^{pi p}(f) ≥ Var[f] / (2 * inf_max(f, p))` whenever `inf_max(f, p) > 0`. -/
theorem theorem_1_2_query_complexity (p : ∀ k, PMF (α k)) (f : (∀ k, α k) → Bool)
    (hinf : 0 < maxInfluence p f) :
    distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / (2 * maxInfluence p f) ≤
      distExpectedQueryComplexity (pi p) 0 f := by
  rw [div_le_iff₀ (by positivity)]
  have hmul := theorem_1_2_query_complexity_mul p f
  linarith

/-- **Theorem 1.2** specialized to i.i.d. product distribution `μ^{\otimes n}` on `Fin n → Bool`. -/
theorem theorem_1_2_query_complexity_iid {n : ℕ} (μ : PMF Bool) (f : (Fin n → Bool) → Bool)
    (hinf : 0 < maxInfluence (fun _ => μ) f) :
    distVariance (pi fun _ : Fin n => μ) (fun x => Cslib.BitString.signVal (f x)) /
        (2 * maxInfluence (fun _ => μ) f) ≤
      distExpectedQueryComplexity (pi fun _ => μ) 0 f :=
  theorem_1_2_query_complexity (fun _ => μ) f hinf

end OSSS

/-! ### Section 1: O'Donnell–Servedio Monotone Bound and Transitive `Ω(n^{2/3})` Lower Bound -/

section MonotoneTransitive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The distribution `μ_p` on `Bool` picking `false` (`-1`) with probability `p` and `true` (`+1`)
with probability `1 - p` (Section 1). -/
noncomputable def biasPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1 - p else p)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
    norm_num)

@[simp] theorem biasPMF_toReal_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biasPMF p hp0 hp1 true).toReal = 1 - p := by
  simp [biasPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

@[simp] theorem biasPMF_toReal_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biasPMF p hp0 hp1 false).toReal = p := by
  simp [biasPMF, ENNReal.toReal_ofReal hp0]

/-- Monotone sign encoding: `false ↦ -1`, `true ↦ +1`. -/
private def monoSign (b : Bool) : ℝ := if b then 1 else -1

/-- Centered coordinate variable `c_p(b) = monoSign b - (1 - 2p)`. -/
private def centeredCoord (p : ℝ) (b : Bool) : ℝ := monoSign b - (1 - 2 * p)

private theorem sum_biasPMF_centeredCoord (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (biasPMF p hp0 hp1 b).toReal * centeredCoord p b = 0 := by
  rw [Fintype.sum_bool]
  simp only [biasPMF_toReal_true, biasPMF_toReal_false, centeredCoord, monoSign, ite_true,
    Bool.false_eq_true, ite_false]
  ring

private theorem sum_biasPMF_centeredCoord_sq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, (biasPMF p hp0 hp1 b).toReal * centeredCoord p b ^ 2 = 4 * p * (1 - p) := by
  rw [Fintype.sum_bool]
  simp only [biasPMF_toReal_true, biasPMF_toReal_false, centeredCoord, monoSign, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- For monotone `f`, `E[monoSign(f(X)) * c_p(X_i)] = 2 * inf_i(f, μ_p)`. -/
private theorem expect_monoSign_mul_centeredCoord {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : (ι → Bool) → Bool} (hf : Monotone f) (i : ι) :
    distExpect (pi fun _ => biasPMF p hp0 hp1) (fun x => monoSign (f x) * centeredCoord p (x i)) =
      2 * influence (fun _ => biasPMF p hp0 hp1) f i := by
  let μ := biasPMF p hp0 hp1
  rw [distExpect_eq_sum, sum_pi_mul_update (fun _ => μ) i
    (fun x => monoSign (f x) * centeredCoord p (x i))]
  rw [influence_eq_sum, sum_pi_mul_update (fun _ => μ) i
    (fun x => ∑ y, (μ y).toReal * if f x = f (Function.update x i y) then (0 : ℝ) else 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  congr 1
  simp only [Fintype.sum_bool, Function.update_self, Function.update_idem, μ,
    biasPMF_toReal_true, biasPMF_toReal_false, centeredCoord, monoSign, ite_true,
    Bool.false_eq_true, ite_false]
  have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
    hf fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
  cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
  · simp; ring
  · simp; ring
  · rw [h0, h1] at hle
    exact absurd hle (by decide)
  · simp; ring

/-- Sum of centered coordinates queried by a tree `t` on input `x`. -/
private def queryCenteredSum (p : ℝ) (t : QueryTree ι (fun _ => Bool) Bool) (x : ι → Bool) : ℝ :=
  ∑ j ∈ t.queries x, centeredCoord p (x j)

omit [Fintype ι] in
private theorem queryCenteredSum_node (p : ℝ) (i : ι)
    (branch : Bool → QueryTree ι (fun _ => Bool) Bool) (x : ι → Bool) :
    queryCenteredSum p (QueryTree.node i branch) x =
      centeredCoord p (x i) +
        queryCenteredSum p ((branch (x i)).restrictCoord i (x i)) x := by
  unfold queryCenteredSum
  have hset : (QueryTree.node i branch).queries x =
      insert i (((branch (x i)).restrictCoord i (x i)).queries x) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [QueryTree.queries_node, Finset.mem_insert, hji, false_or,
        QueryTree.mem_queries_restrictCoord_of_ne _ hji, Function.update_eq_self]
  rw [hset, Finset.sum_insert (QueryTree.notMem_queries_restrictCoord _ i (x i) x)]

omit [Fintype ι] in
private theorem queryCenteredSum_restrictCoord_update (p : ℝ)
    (t : QueryTree ι (fun _ => Bool) Bool) (i : ι) (a b : Bool) (x : ι → Bool) :
    queryCenteredSum p (t.restrictCoord i a) (Function.update x i b) =
      queryCenteredSum p (t.restrictCoord i a) x := by
  have hq : (t.restrictCoord i a).queries (Function.update x i b) =
      (t.restrictCoord i a).queries x := by
    refine QueryTree.queries_eq_of_forall_mem_queries _ fun j hj => ?_
    have hji : j ≠ i := by
      intro h; subst h; exact QueryTree.notMem_queries_restrictCoord t j a x hj
    exact Function.update_of_ne hji b x
  unfold queryCenteredSum
  rw [hq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := by
    intro h; subst h; exact QueryTree.notMem_queries_restrictCoord t j a x hj
  rw [Function.update_of_ne hji]

/-- Martingale first and second moments of `queryCenteredSum`:
`E[S(t, X)] = 0` and `E[S(t, X)²] = 4 p (1 - p) * E[|queries(t, X)|]`. -/
private theorem queryCenteredSum_moments {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (t : QueryTree ι (fun _ => Bool) Bool), t.depth ≤ k →
      distExpect (pi fun _ => biasPMF p hp0 hp1) (queryCenteredSum p t) = 0 ∧
      distExpect (pi fun _ => biasPMF p hp0 hp1) (fun x => queryCenteredSum p t x ^ 2) =
        4 * p * (1 - p) *
          distExpect (pi fun _ => biasPMF p hp0 hp1) (fun x => ((t.queries x).card : ℝ)) := by
  let μ := biasPMF p hp0 hp1
  intro k
  induction k with
  | zero =>
    intro t ht
    cases t with
    | leaf z => simp [distExpect_eq_sum, queryCenteredSum]
    | node i branch => simp only [QueryTree.depth_node] at ht; omega
  | succ k ih =>
    intro t ht
    cases t with
    | leaf z => simp [distExpect_eq_sum, queryCenteredSum]
    | node i branch =>
      have hsub (a : Bool) : ((branch a).restrictCoord i a).depth ≤ k := by
        have h1 := (branch a).depth_restrictCoord_le i a
        have h2 := QueryTree.depth_branch_lt (α := fun _ => Bool) i branch a
        omega
      have hih (a : Bool) := ih ((branch a).restrictCoord i a) (hsub a)
      constructor
      · rw [distExpect_eq_sum,
          sum_pi_mul_update (fun _ => μ) i (queryCenteredSum p (QueryTree.node i branch))]
        have hpt (x : ι → Bool) (a : Bool) :
            queryCenteredSum p (QueryTree.node i branch) (Function.update x i a) =
              centeredCoord p a + queryCenteredSum p ((branch a).restrictCoord i a) x := by
          rw [queryCenteredSum_node, Function.update_self, queryCenteredSum_restrictCoord_update]
        simp_rw [hpt, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x : ι → Bool, ((pi fun _ : ι => μ) x).toReal *
            ∑ a, (μ a).toReal * centeredCoord p a = 0 := by
          simp only [μ, sum_biasPMF_centeredCoord p hp0 hp1, mul_zero, Finset.sum_const_zero]
        have h2 : ∑ x : ι → Bool, ((pi fun _ : ι => μ) x).toReal *
            ∑ a, (μ a).toReal * queryCenteredSum p ((branch a).restrictCoord i a) x = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hrew : (∑ x, ((pi fun _ => μ) x).toReal *
                ((μ a).toReal * queryCenteredSum p ((branch a).restrictCoord i a) x)) =
              (μ a).toReal * distExpect (pi fun _ => μ)
                (queryCenteredSum p ((branch a).restrictCoord i a)) := by
            rw [distExpect_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, (hih a).1, mul_zero]
        linarith
      · rw [distExpect_eq_sum, sum_pi_mul_update (fun _ => μ) i
          (fun x => queryCenteredSum p (QueryTree.node i branch) x ^ 2)]
        have hpt (x : ι → Bool) (a : Bool) :
            queryCenteredSum p (QueryTree.node i branch) (Function.update x i a) ^ 2 =
              centeredCoord p a ^ 2 +
                2 * centeredCoord p a * queryCenteredSum p ((branch a).restrictCoord i a) x +
                queryCenteredSum p ((branch a).restrictCoord i a) x ^ 2 := by
          rw [queryCenteredSum_node, Function.update_self, queryCenteredSum_restrictCoord_update]
          ring
        simp_rw [hpt, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x : ι → Bool, ((pi fun _ : ι => μ) x).toReal *
            ∑ a, (μ a).toReal * centeredCoord p a ^ 2 = 4 * p * (1 - p) := by
          simp_rw [μ, sum_biasPMF_centeredCoord_sq p hp0 hp1, ← Finset.sum_mul, sum_toReal, one_mul]
        have h2 : ∑ x : ι → Bool, ((pi fun _ : ι => μ) x).toReal *
            ∑ a, (μ a).toReal * (2 * centeredCoord p a *
              queryCenteredSum p ((branch a).restrictCoord i a) x) = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hrew : (∑ x, ((pi fun _ => μ) x).toReal *
                ((μ a).toReal * (2 * centeredCoord p a *
                  queryCenteredSum p ((branch a).restrictCoord i a) x))) =
              ((μ a).toReal * (2 * centeredCoord p a)) *
                distExpect (pi fun _ => μ) (queryCenteredSum p ((branch a).restrictCoord i a)) := by
            rw [distExpect_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, (hih a).1, mul_zero]
        have h3 : ∑ x, ((pi fun _ => μ) x).toReal *
            ∑ a, (μ a).toReal * queryCenteredSum p ((branch a).restrictCoord i a) x ^ 2 =
            4 * p * (1 - p) * ∑ a, (μ a).toReal *
              distExpect (pi fun _ => μ)
                (fun x => (((branch a).restrictCoord i a).queries x).card) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hrew : (∑ x, ((pi fun _ => μ) x).toReal *
                ((μ a).toReal * queryCenteredSum p ((branch a).restrictCoord i a) x ^ 2)) =
              (μ a).toReal * distExpect (pi fun _ => μ)
                (fun x => queryCenteredSum p ((branch a).restrictCoord i a) x ^ 2) := by
            rw [distExpect_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hrew, (hih a).2]
          ring
        have hcard :
            distExpect (pi fun _ => μ) (fun x => (((QueryTree.node i branch).queries x).card : ℝ)) =
              1 + ∑ a, (μ a).toReal *
                distExpect (pi fun _ => μ)
                  (fun x => ((((branch a).restrictCoord i a).queries x).card : ℝ)) := by
          rw [distExpect_eq_sum, sum_pi_mul_update (fun _ => μ) i
            (fun x => (((QueryTree.node i branch).queries x).card : ℝ))]
          have hcard_pt (x : ι → Bool) (a : Bool) :
              ((((QueryTree.node i branch).queries (Function.update x i a)).card : ℝ)) =
                1 + ((((branch a).restrictCoord i a).queries x).card : ℝ) := by
            have hset : (QueryTree.node i branch).queries (Function.update x i a) =
                insert i (((branch a).restrictCoord i a).queries x) := by
              ext j
              by_cases hji : j = i
              · subst hji; simp
              · simp only [hji, false_or, Finset.mem_insert, QueryTree.queries_node,
                  Function.update_self, QueryTree.mem_queries_restrictCoord_of_ne _ hji]
            rw [hset, Finset.card_insert_of_notMem (QueryTree.notMem_queries_restrictCoord _ i a x),
              Nat.cast_add, Nat.cast_one]
            ring
          simp_rw [hcard_pt, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
          congr 1
          · simp only [mul_one, sum_toReal]
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [distExpect_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h2, h3, hcard]
        ring

/-- Unqueried coordinates have zero correlation with the output of a deterministic tree. -/
private theorem expect_unqueried_mul_centeredCoord_eq_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (k : ℕ) (t : QueryTree ι (fun _ => Bool) Bool) (j : ι), t.depth ≤ k →
      distExpect (pi fun _ => biasPMF p hp0 hp1)
        (fun x => monoSign (t.eval x) *
          if j ∈ t.queries x then 0 else centeredCoord p (x j)) = 0 := by
  let μ := biasPMF p hp0 hp1
  have hleaf (z : Bool) (j : ι) :
      distExpect (pi fun _ => μ) (fun x =>
        monoSign ((QueryTree.leaf z : QueryTree ι (fun _ => Bool) Bool).eval x) *
          if j ∈ (QueryTree.leaf z : QueryTree ι (fun _ => Bool) Bool).queries x
          then 0 else centeredCoord p (x j)) = 0 := by
    simp only [distExpect_eq_sum, QueryTree.eval_leaf, QueryTree.queries_leaf, Finset.notMem_empty,
      ↓reduceIte]
    rw [sum_pi_mul_eval (fun _ => μ) j (fun b => monoSign z * centeredCoord p b)]
    have hpt (b : Bool) : (μ b).toReal * (monoSign z * centeredCoord p b) =
        monoSign z * ((μ b).toReal * centeredCoord p b) := by ring
    simp_rw [hpt, ← Finset.mul_sum, μ, sum_biasPMF_centeredCoord p hp0 hp1, mul_zero]
  intro k
  induction k with
  | zero =>
    intro t j ht
    cases t with
    | leaf z => exact hleaf z j
    | node i branch => simp only [QueryTree.depth_node] at ht; omega
  | succ k ih =>
    intro t j ht
    cases t with
    | leaf z => exact hleaf z j
    | node i branch =>
      by_cases hji : j = i
      · subst hji
        simp [distExpect_eq_sum]
      · rw [distExpect_eq_sum, sum_pi_mul_update (fun _ => μ) i (fun x =>
          monoSign ((QueryTree.node i branch).eval x) *
            if j ∈ (QueryTree.node i branch).queries x then 0 else centeredCoord p (x j))]
        have hpt (x : ι → Bool) (a : Bool) :
            monoSign ((QueryTree.node i branch).eval (Function.update x i a)) *
              (if j ∈ (QueryTree.node i branch).queries (Function.update x i a)
                then 0 else centeredCoord p (Function.update x i a j)) =
              monoSign (((branch a).restrictCoord i a).eval x) *
                if j ∈ ((branch a).restrictCoord i a).queries x
                then 0 else centeredCoord p (x j) := by
          have hev : (QueryTree.node i branch).eval (Function.update x i a) =
              ((branch a).restrictCoord i a).eval x := by
            simp [QueryTree.eval_restrictCoord]
          have hmem : j ∈ (QueryTree.node i branch).queries (Function.update x i a) ↔
              j ∈ ((branch a).restrictCoord i a).queries x := by
            rw [QueryTree.mem_queries_restrictCoord_of_ne (branch a) hji a x]
            simp [QueryTree.queries_node, Function.update_self, hji]
          rw [hev, Function.update_of_ne hji, if_congr hmem rfl rfl]
        simp_rw [hpt, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hrew : (∑ x, ((pi fun _ => μ) x).toReal * ((μ a).toReal *
              (monoSign (((branch a).restrictCoord i a).eval x) *
                if j ∈ ((branch a).restrictCoord i a).queries x
                then 0 else centeredCoord p (x j)))) =
            (μ a).toReal * distExpect (pi fun _ => μ) (fun x =>
              monoSign (((branch a).restrictCoord i a).eval x) *
                if j ∈ ((branch a).restrictCoord i a).queries x
                then 0 else centeredCoord p (x j)) := by
          rw [distExpect_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hsub : ((branch a).restrictCoord i a).depth ≤ k := by
          have h1 := (branch a).depth_restrictCoord_le i a
          have h2 := QueryTree.depth_branch_lt (α := fun _ => Bool) i branch a
          omega
        rw [hrew, ih ((branch a).restrictCoord i a) j hsub, mul_zero]

/-- Elementary inequality `log₂ t ≤ t` for all `t > 0`. -/
private theorem logb_two_le_self {t : ℝ} (ht : 0 < t) : Real.logb 2 t ≤ t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Real.exp (-1) < Real.log 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ two_pos h2e
    linarith [Real.log_two_gt_d9]
  have hloglog : -1 < Real.log (Real.log 2) := by
    calc
      (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
      _ < Real.log (Real.log 2) := Real.log_lt_log (Real.exp_pos (-1)) hexp
  have hstep := Real.log_le_sub_one_of_pos (mul_pos ht hlog2)
  rw [Real.log_mul ht.ne' hlog2.ne'] at hstep
  rw [Real.logb, div_le_iff₀ hlog2]
  linarith

/-- **O'Donnell–Servedio monotone lower bound (strong `1 / (p (1 - p))` form)**:
for monotone `f : (ι → Bool) → Bool` and `0 < p < 1`,
`(∑ i, inf_i(f, μ_p)) ^ 2 / (p * (1 - p)) ≤ D_0^{μ_p^{\otimes n}}(f)`. -/
theorem odonnell_servedio_monotone_bound_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    (∑ i, influence (fun _ => biasPMF p hp0.le hp1.le) f i) ^ 2 / (p * (1 - p)) ≤
      distExpectedQueryComplexity (pi fun _ => biasPMF p hp0.le hp1.le) 0 f := by
  let μ := biasPMF p hp0.le hp1.le
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hdet (t : QueryTree ι (fun _ => Bool) Bool)
      (ht : t.distributionalError (pi fun _ => μ) f = 0) :
      (∑ i, influence (fun _ => μ) f i) ^ 2 / (p * (1 - p)) ≤
        t.expectedQueries (pi fun _ => μ) := by
    have heq : ∀ x ∈ (pi fun _ => μ).support, t.eval x = f x :=
      (t.distributionalError_eq_zero_iff (pi fun _ => μ) f).mp ht
    -- Step 1: `E[monoSign(t(X)) * S(t, X)] = 2 * ∑ i, inf_i(f, μ)`.
    have hinner_eq :
        distExpect (pi fun _ => μ) (fun x => monoSign (t.eval x) * queryCenteredSum p t x) =
          2 * ∑ i, influence (fun _ => μ) f i := by
      have hterm (j : ι) :
          distExpect (pi fun _ => μ)
              (fun x => monoSign (t.eval x) *
                if j ∈ t.queries x then centeredCoord p (x j) else 0) =
            2 * influence (fun _ => μ) f j := by
        have hzero := expect_unqueried_mul_centeredCoord_eq_zero hp0.le hp1.le t.depth t j le_rfl
        have hadd :
            distExpect (pi fun _ => μ)
                (fun x => monoSign (t.eval x) *
                  if j ∈ t.queries x then centeredCoord p (x j) else 0) +
              distExpect (pi fun _ => μ)
                (fun x => monoSign (t.eval x) *
                  if j ∈ t.queries x then 0 else centeredCoord p (x j)) =
              distExpect (pi fun _ => μ)
                (fun x => monoSign (f x) * centeredCoord p (x j)) := by
          simp only [distExpect_eq_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ (pi fun _ => μ).support
          · rw [heq x hx]
            by_cases hj : j ∈ t.queries x <;> simp [hj]
          · simp [(PMF.apply_eq_zero_iff (pi fun _ => μ) x).mpr hx]
        rw [hzero, add_zero, expect_monoSign_mul_centeredCoord hp0.le hp1.le hf j] at hadd
        exact hadd
      rw [Finset.mul_sum]
      simp_rw [← hterm]
      simp only [distExpect_eq_sum, queryCenteredSum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    -- Step 2: Cauchy–Schwarz `E[monoSign(t) * S(t)]² ≤ E[monoSign(t)²] * E[S(t)²]`.
    have hcs :
        distExpect (pi fun _ => μ) (fun x => monoSign (t.eval x) * queryCenteredSum p t x) ^ 2 ≤
          distExpect (pi fun _ => μ) (fun x => queryCenteredSum p t x ^ 2) := by
      have hnonneg (c : ℝ) :
          0 ≤ distExpect (pi fun _ => μ)
            (fun x => (queryCenteredSum p t x - c * monoSign (t.eval x)) ^ 2) := by
        rw [distExpect_eq_sum]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      have hsq : distExpect (pi fun _ => μ) (fun x => monoSign (t.eval x) ^ 2) = 1 := by
        have hpt (x : ι → Bool) : monoSign (t.eval x) ^ 2 = 1 := by
          cases t.eval x <;> norm_num [monoSign]
        simp only [distExpect_eq_sum, hpt, mul_one, sum_toReal]
      have hexp := hnonneg
        (distExpect (pi fun _ => μ) (fun x => monoSign (t.eval x) * queryCenteredSum p t x))
      set m := distExpect (pi fun _ => μ) (fun x => monoSign (t.eval x) * queryCenteredSum p t x)
      have hident :
          distExpect (pi fun _ => μ)
              (fun x => (queryCenteredSum p t x - m * monoSign (t.eval x)) ^ 2) =
            distExpect (pi fun _ => μ) (fun x => queryCenteredSum p t x ^ 2) - m ^ 2 := by
        have hpt (x : ι → Bool) :
            ((pi fun _ => μ) x).toReal *
                (queryCenteredSum p t x - m * monoSign (t.eval x)) ^ 2 =
              ((pi fun _ => μ) x).toReal * queryCenteredSum p t x ^ 2 -
                2 * m * (((pi fun _ => μ) x).toReal *
                  (monoSign (t.eval x) * queryCenteredSum p t x)) +
                m ^ 2 * (((pi fun _ => μ) x).toReal * monoSign (t.eval x) ^ 2) := by ring
        rw [distExpect_eq_sum]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← distExpect_eq_sum, ← distExpect_eq_sum, ← distExpect_eq_sum, hsq]
        ring
      linarith
    -- Step 3: Substitute second moment and `card_queries_le_cost`.
    have hmom := (queryCenteredSum_moments hp0.le hp1.le t.depth t le_rfl).2
    have hcost :
        distExpect (pi fun _ => μ) (fun x => ((t.queries x).card : ℝ)) ≤
          t.expectedQueries (pi fun _ => μ) := by
      rw [distExpect_eq_sum, ← t.sum_queryProb_eq]
      exact t.sum_queryProb_le_expectedQueries (pi fun _ => μ)
    rw [hinner_eq, hmom] at hcs
    rw [div_le_iff₀ hp1p]
    nlinarith
  refine le_distExpectedQueryComplexity le_rfl fun P hP => ?_
  have hP0 : P.distributionalError (pi fun _ => μ) f = 0 :=
    le_antisymm hP (P.distributionalError_nonneg _ _)
  calc
    (∑ i, influence (fun _ => μ) f i) ^ 2 / (p * (1 - p))
      = P.weights.sum fun _ w =>
          w * ((∑ i, influence (fun _ => μ) f i) ^ 2 / (p * (1 - p))) := by
        rw [← Finsupp.sum_mul, P.total, one_mul]
    _ ≤ P.expectedQueries (pi fun _ => μ) := by
        rw [RandomizedQueryTree.expectedQueries_eq_sum]
        exact Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left
            (hdet t ((P.distributionalError_eq_zero_iff _ _).mp hP0 t ht)) (P.weights_nonneg t)

/-- **Section 1 O'Donnell–Servedio monotone lower bound**:
for monotone `f : (ι → Bool) → Bool` and `0 < p < 1`,
`D_0^{μ_p^{\otimes n}}(f) ≥ (∑ i, inf_i(f, μ_p)) ^ 2 * log₂(1 / (p (1 - p)))`. -/
theorem odonnell_servedio_monotone_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {f : (ι → Bool) → Bool} (hf : Monotone f) :
    (∑ i, influence (fun _ => biasPMF p hp0.le hp1.le) f i) ^ 2 *
        Real.logb 2 (1 / (p * (1 - p))) ≤
      distExpectedQueryComplexity (pi fun _ => biasPMF p hp0.le hp1.le) 0 f := by
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlog : Real.logb 2 (1 / (p * (1 - p))) ≤ 1 / (p * (1 - p)) :=
    logb_two_le_self (one_div_pos.mpr hp1p)
  calc
    (∑ i, influence (fun _ => biasPMF p hp0.le hp1.le) f i) ^ 2 *
        Real.logb 2 (1 / (p * (1 - p)))
      ≤ (∑ i, influence (fun _ => biasPMF p hp0.le hp1.le) f i) ^ 2 * (1 / (p * (1 - p))) :=
        mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ = (∑ i, influence (fun _ => biasPMF p hp0.le hp1.le) f i) ^ 2 / (p * (1 - p)) := by ring
    _ ≤ distExpectedQueryComplexity (pi fun _ => biasPMF p hp0.le hp1.le) 0 f :=
        odonnell_servedio_monotone_bound_inv hp0 hp1 hf

/-- **Existence of the critical threshold (Section 1)**: for every nonconstant monotone Boolean
function `f : (ι → Bool) → Bool`, there exists `p ∈ (0, 1)` such that `Pr_{μ_p^{\otimes n}}[f(X) =
true] = 1 / 2`. -/
theorem exists_critical_threshold_of_monotone {f : (ι → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      outputProb (pi fun _ => biasPMF p hp0.le hp1.le) f true = 1 / 2 := by
  -- Step 1: A nonconstant monotone function maps `fun _ => false` to `false` and `fun _ => true`
  -- to `true`.
  have hf0 : f (fun _ => false) = false := by
    by_contra h
    have htrue : f (fun _ => false) = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : f x = true := le_antisymm (Bool.le_true _) (htrue ▸ hf fun _ => Bool.false_le _)
    have hy : f y = true := le_antisymm (Bool.le_true _) (htrue ▸ hf fun _ => Bool.false_le _)
    exact hxy (hx.trans hy.symm)
  have hf1 : f (fun _ => true) = true := by
    by_contra h
    have hfalse : f (fun _ => true) = false := Bool.eq_false_of_not_eq_true h
    obtain ⟨x, y, hxy⟩ := hnc
    have hx : f x = false := le_antisymm (hfalse ▸ hf fun _ => Bool.le_true _) (Bool.false_le _)
    have hy : f y = false := le_antisymm (hfalse ▸ hf fun _ => Bool.le_true _) (Bool.false_le _)
    exact hxy (hx.trans hy.symm)
  -- Step 2: Express `Pr_{μ_q}[f = true]` as a continuous polynomial `φ q`.
  let φ : ℝ → ℝ := fun q =>
    ∑ x : ι → Bool, (∏ i : ι, if x i then 1 - q else q) * if f x = true then 1 else 0
  have hcont : Continuous φ := by
    refine continuous_finsetSum _ fun x _ => Continuous.mul ?_ continuous_const
    refine continuous_finsetProd _ fun i _ => ?_
    cases x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact continuous_id'
    · simp only [↓reduceIte]
      exact continuous_const.sub continuous_id'
  have hφ0 : φ 0 = 1 := by
    have hterm (x : ι → Bool) :
        (∏ i : ι, if x i then (1 - 0 : ℝ) else 0) * (if f x = true then 1 else 0) =
          if x = fun _ => true then 1 else 0 := by
      by_cases hx : x = fun _ => true
      · subst hx; simp [hf1]
      · obtain ⟨i, hi⟩ : ∃ i, x i = false := by
          by_contra hall
          push Not at hall
          exact hx (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
        have hprod : (∏ j : ι, if x j then (1 - 0 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hprod, zero_mul]
        simp [hx]
    change (∑ x : ι → Bool,
      (∏ i : ι, if x i then (1 - 0 : ℝ) else 0) * (if f x = true then 1 else 0)) = 1
    simp_rw [hterm]
    simp
  have hφ1 : φ 1 = 0 := by
    have hterm (x : ι → Bool) :
        (∏ i : ι, if x i then (1 - 1 : ℝ) else 1) * (if f x = true then 1 else 0) = 0 := by
      by_cases hx : x = fun _ => false
      · subst hx; simp [hf0]
      · obtain ⟨i, hi⟩ : ∃ i, x i = true := by
          by_contra hall
          push Not at hall
          exact hx (funext fun i => Bool.eq_false_of_not_eq_true (hall i))
        have hprod : (∏ j : ι, if x j then (1 - 1 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hprod, zero_mul]
    change (∑ x : ι → Bool,
      (∏ i : ι, if x i then (1 - 1 : ℝ) else 1) * (if f x = true then 1 else 0)) = 0
    simp_rw [hterm]
    simp
  -- Step 3: Apply the Intermediate Value Theorem on `[0, 1]`.
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := by rw [hφ1, hφ0]; norm_num
  obtain ⟨p, ⟨hp0, hp1⟩, hp⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem
  have hp0_lt : 0 < p := by
    rcases hp0.eq_or_lt with rfl | hlt
    · rw [hφ0] at hp; norm_num at hp
    · exact hlt
  have hp1_lt : p < 1 := by
    rcases hp1.eq_or_lt with rfl | hlt
    · rw [hφ1] at hp; norm_num at hp
    · exact hlt
  refine ⟨p, hp0_lt, hp1_lt, ?_⟩
  rw [← hp]
  simp only [outputProb_eq_sum, φ]
  refine Finset.sum_congr rfl fun x _ => congrArg (· * if f x = true then 1 else 0) ?_
  rw [pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- Under an i.i.d. product distribution, a permutation symmetry `f (x ∘ σ) = f x` equates the
influences of `i` and `σ i`. -/
theorem influence_eq_of_perm_invariant {X Z : Type*} [Fintype X] (μ : PMF X)
    {f : (ι → X) → Z} {σ : Equiv.Perm ι} (hσ : ∀ x, f (x ∘ σ) = f x) (i : ι) :
    influence (fun _ => μ) f (σ i) = influence (fun _ => μ) f i := by
  classical
  let E : (ι → X) ≃ (ι → X) :=
    ⟨fun x => x ∘ σ, fun x => x ∘ σ.symm, fun x => by ext j; simp, fun x => by ext j; simp⟩
  have hpi (x : ι → X) : pi (fun _ => μ) (E x) = pi (fun _ => μ) x := by
    simp only [pi_apply, E]
    exact Equiv.prod_comp σ fun j => μ (x j)
  have hupd (x : ι → X) (y : X) :
      Function.update (E x) i y = E (Function.update x (σ i) y) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [E]
    · have hne : σ j ≠ σ i := fun h => hji (σ.injective h)
      simp [E, hji, hne]
  simp only [influence_eq_sum]
  refine Fintype.sum_equiv E _ _ fun x => ?_
  rw [hpi x]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hupd x y]
  change (μ y).toReal * (if f x = f (Function.update x (σ i) y) then 0 else 1) =
    (μ y).toReal * (if f (x ∘ σ) = f ((Function.update x (σ i) y) ∘ σ) then 0 else 1)
  rw [hσ x, hσ (Function.update x (σ i) y)]

/-- **Section 1 application (transitive monotone `Ω(n^{2/3})` lower bound)**:
for any nonconstant monotone Boolean function `f : (ι → Bool) → Bool` invariant under a
transitive group of permutations on its variables, at the critical threshold `p ∈ (0, 1)`,
`D_0^{μ_p^{\otimes n}}(f) ≥ n ^ (2 / 3)`. -/
theorem transitive_monotone_query_complexity_ge {f : (ι → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y)
    (htrans : ∀ i j : ι, ∃ σ : Equiv.Perm ι, σ i = j ∧ ∀ x, f (x ∘ σ) = f x) :
    ∃ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      outputProb (pi fun _ => biasPMF p hp0.le hp1.le) f true = 1 / 2 ∧
      (Fintype.card ι : ℝ) ^ ((2 : ℝ) / 3) ≤
        distExpectedQueryComplexity (pi fun _ => biasPMF p hp0.le hp1.le) 0 f := by
  obtain ⟨p, hp0, hp1, hhalf⟩ := exists_critical_threshold_of_monotone hf hnc
  refine ⟨p, hp0, hp1, hhalf, ?_⟩
  set μ := biasPMF p hp0.le hp1.le
  set D := distExpectedQueryComplexity (pi fun _ => μ) 0 f
  have hD0 : 0 ≤ D := distExpectedQueryComplexity_nonneg _ le_rfl f
  -- Step 1: Variance at the critical threshold is `1`.
  have hsum_prob := outputProb_false_add_outputProb_true (pi fun _ => μ) f
  have hfalse : outputProb (pi fun _ => μ) f false = 1 / 2 := by linarith
  have hvar : distVariance (pi fun _ => μ) (fun x => Cslib.BitString.signVal (f x)) = 1 := by
    rw [distVariance_signVal_eq_four_mul, hfalse, hhalf]
    norm_num
  -- Step 2: By transitivity, every coordinate has the same influence `I = maxInfluence > 0`.
  have hIpos : 0 < maxInfluence (fun _ => μ) f :=
    maxInfluence_pos_of_variance_pos (fun _ => μ) (by linarith)
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (congrArg f (funext fun i => isEmptyElim i))
  obtain ⟨i₀, hi₀⟩ := exists_influence_eq_maxInfluence (fun _ => μ) f
  set I := maxInfluence (fun _ => μ) f
  have hinfeq (j : ι) : influence (fun _ => μ) f j = I := by
    obtain ⟨σ, hσj, hσf⟩ := htrans i₀ j
    rw [← hσj, influence_eq_of_perm_invariant μ hσf i₀, hi₀]
  -- Step 3: Combine Theorem 1.2 (`2 I D ≥ 1`) with O'Donnell–Servedio (`D ≥ 4 n² I²`).
  have h1 : 1 ≤ 2 * I * D := by
    have h := theorem_1_2_query_complexity_mul (fun _ => μ) f
    rw [hvar] at h
    linarith
  have h2 : 4 * (Fintype.card ι : ℝ) ^ 2 * I ^ 2 ≤ D := by
    have hos := odonnell_servedio_monotone_bound_inv hp0 hp1 hf
    have hsumI : ∑ j : ι, influence (fun _ => μ) f j = (Fintype.card ι : ℝ) * I := by
      simp [hinfeq]
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    have hp1p_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    rw [hsumI] at hos
    have hmul : ((Fintype.card ι : ℝ) * I) ^ 2 ≤ D * (p * (1 - p)) :=
      (div_le_iff₀ hp1p_pos).mp hos
    nlinarith
  -- Step 4: Cube-root combination `D^3 ≥ n^2`, hence `D ≥ n ^ (2 / 3)`.
  have hD3 : (Fintype.card ι : ℝ) ^ 2 ≤ D ^ 3 := by
    have hsq1 : 1 ≤ 4 * I ^ 2 * D ^ 2 := by nlinarith
    have h4I2_pos : 0 < 4 * I ^ 2 := by positivity
    have hprod : 4 * I ^ 2 * (Fintype.card ι : ℝ) ^ 2 ≤ 4 * I ^ 2 * D ^ 3 := by
      nlinarith
    nlinarith
  have hcast_lhs :
      (Fintype.card ι : ℝ) ^ ((2 : ℝ) / 3) =
        ((Fintype.card ι : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hcast_rhs : D = (D ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  rw [hcast_lhs, hcast_rhs]
  exact Real.rpow_le_rpow (sq_nonneg _) hD3 (by norm_num)

end MonotoneTransitive

end Papers.toc_v007a010
