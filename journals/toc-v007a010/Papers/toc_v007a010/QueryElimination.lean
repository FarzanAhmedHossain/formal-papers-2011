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

public import Papers.toc_v007a010.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Elimination and the Generalized Influence Lower Bound

Section 2 and main theorems of Rahul Jain and Shengyu Zhang,
*The Influence Lower Bound Via Query Elimination*
(`toc-v007a010`, doi:10.4086/toc.2011.v007a010).

We formalize the query-elimination proof for an arbitrary symmetric nonnegative distance `d`
satisfying the triangle inequality on an arbitrary independent product distribution `pi p`
(Remark 1.5(1)–(2)), and derive:

* Equation (3): eliminating the first query `i` of a deterministic tree increases expected error by
  at most `inf_i(f, p)`.
* Theorem 1.3 (Equations (1) and (2)): `∑ i, δᵢ(P) inf_i(f, p) ≥ 1 - f_max - ε(P)` and
  `D_ε^{pi p}(f) ≥ (1 - f_max - ε) / inf_max(f, p)`.
* Remark 1.5(2): the metric-space extension for any `[PseudoMetricSpace Z]`.
* The Boolean variance relation `1 - f_max ≥ Var[f] / 4` (Section 1), showing Theorem 1.3 implies
  Theorem 1.2 up to a factor of `2`.

## Main definitions

* `Papers.«toc-v007a010».constMetricError`, `Papers.«toc-v007a010».minConstMetricError`,
  `Papers.«toc-v007a010».pairExpectedDist`: zero-query and pairwise metric quantities for
  Remark 1.5(2).
* `Papers.«toc-v007a010».distExpect`, `Papers.«toc-v007a010».distVariance`: expectation and
  variance under a finite distribution `ν`.

## Main results

* `Papers.«toc-v007a010».distributionalError_eliminateFirstQuery_le`: Equation (3).
* `Papers.«toc-v007a010».theorem_1_3_weighted`,
  `Papers.«toc-v007a010».theorem_1_3_weighted_iid`: Theorem 1.3, Equation (1) (including
  Remark 1.5(1)).
* `Papers.«toc-v007a010».theorem_1_3_query_complexity_mul`,
  `Papers.«toc-v007a010».theorem_1_3_query_complexity`,
  `Papers.«toc-v007a010».theorem_1_3_query_complexity_iid`: Theorem 1.3, Equation (2).
* `Papers.«toc-v007a010».remark_1_5_metric_weighted`,
  `Papers.«toc-v007a010».remark_1_5_metric_pair_dist`: Remark 1.5(2) for `[PseudoMetricSpace Z]`.
* `Papers.«toc-v007a010».variance_div_four_le_one_sub_fMax`: `1 - f_max ≥ Var[f] / 4`.
-/

public section

namespace Papers.toc_v007a010

open Convexity Finset Function
open Cslib.Probability.PMF
open scoped BigOperators ENNReal

section GeneralDistance

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- **Query-elimination error bound (Equation (3), general distance form)**:
for any symmetric distance `d` satisfying the triangle inequality, eliminating the first query `i`
of a deterministic tree increases expected `d`-loss under `pi p` by at most `distInfluence d p f i`.
-/
theorem distError_eliminateFirstQuery_le (d : Z → Z → ℝ)
    (hd_symm : ∀ u v, d u v = d v u)
    (hd_tri : ∀ u v w, d u w ≤ d u v + d v w)
    (p : ∀ j, PMF (α j)) (i : ι) (branch : α i → QueryTree ι α Z) (f : (∀ j, α j) → Z) :
    (eliminateFirstQuery p (.node i branch)).distError d (pi p) f ≤
      (QueryTree.node i branch).distError d (pi p) f + distInfluence d p f i := by
  rw [distError_eliminateFirstQuery_node]
  have hpt (x : ∀ j, α j) (y : α i) :
      d ((QueryTree.node i branch).eval (Function.update x i y)) (f x) ≤
        d ((QueryTree.node i branch).eval (Function.update x i y)) (f (Function.update x i y)) +
          d (f x) (f (Function.update x i y)) := by
    rw [hd_symm (f x) (f (Function.update x i y))]
    exact hd_tri _ _ _
  calc
    ∑ x, (pi p x).toReal *
        ∑ y, (p i y).toReal *
          d ((QueryTree.node i branch).eval (Function.update x i y)) (f x)
      ≤ ∑ x, (pi p x).toReal *
          ∑ y, (p i y).toReal *
            (d ((QueryTree.node i branch).eval (Function.update x i y))
              (f (Function.update x i y)) +
              d (f x) (f (Function.update x i y))) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt x y) ENNReal.toReal_nonneg
    _ = (∑ x, (pi p x).toReal *
          ∑ y, (p i y).toReal *
            d ((QueryTree.node i branch).eval (Function.update x i y))
              (f (Function.update x i y))) +
        distInfluence d p f i := by
        rw [distInfluence_eq_sum]
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    _ = (QueryTree.node i branch).distError d (pi p) f + distInfluence d p f i := by
        rw [← sum_pi_mul_update p i
          (fun x => d ((QueryTree.node i branch).eval x) (f x)), QueryTree.distError_eq_sum]

/-- Averaging a deterministic bound `c - t.distError ≤ ∑ i, δᵢ(t) * Iᵢ` over a randomized tree. -/
private theorem lift_distError_bound_to_randomized (d : Z → Z → ℝ) (p : ∀ j, PMF (α j))
    (f : (∀ j, α j) → Z) (c : ℝ) (P : RandomizedQueryTree ι α Z)
    (hstep : ∀ t ∈ P.weights.support,
      c - t.distError d (pi p) f ≤ ∑ i, t.queryProb (pi p) i * distInfluence d p f i) :
    c - P.distError d (pi p) f ≤ ∑ i, P.queryProb (pi p) i * distInfluence d p f i := by
  calc
    c - P.distError d (pi p) f
      = P.weights.sum fun t w => w * (c - t.distError d (pi p) f) := by
        rw [RandomizedQueryTree.distError_eq_sum, Finsupp.sum, Finsupp.sum]
        simp_rw [mul_sub]
        have htot : ∑ t ∈ P.weights.support, P.weights t = 1 := P.total
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htot, one_mul]
    _ ≤ P.weights.sum fun t w => w * ∑ i, t.queryProb (pi p) i * distInfluence d p f i :=
        Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hstep t ht) (P.weights_nonneg t)
    _ = ∑ i, P.queryProb (pi p) i * distInfluence d p f i := by
        simp_rw [RandomizedQueryTree.queryProb_eq_sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring

/-- Master query-elimination inequality for deterministic trees by induction on depth `k`. -/
private theorem sum_queryProb_mul_distInfluence_ge_of_det_aux (d : Z → Z → ℝ)
    (hd_symm : ∀ u v, d u v = d v u)
    (hd_tri : ∀ u v w, d u w ≤ d u v + d v w)
    (p : ∀ j, PMF (α j)) (f : (∀ j, α j) → Z) {c : ℝ}
    (hc : ∀ z : Z, c ≤ (QueryTree.leaf z : QueryTree ι α Z).distError d (pi p) f) :
    ∀ (k : ℕ) (t : QueryTree ι α Z), t.depth ≤ k →
      c - t.distError d (pi p) f ≤ ∑ i, t.queryProb (pi p) i * distInfluence d p f i := by
  intro k
  induction k with
  | zero =>
    intro t ht
    cases t with
    | leaf z =>
      have hz := hc z
      simp only [QueryTree.queryProb_leaf, zero_mul, Finset.sum_const_zero]
      linarith
    | node i branch =>
      simp only [QueryTree.depth_node] at ht
      omega
  | succ k ih =>
    intro t ht
    cases t with
    | leaf z =>
      have hz := hc z
      simp only [QueryTree.queryProb_leaf, zero_mul, Finset.sum_const_zero]
      linarith
    | node i branch =>
      let P' := eliminateFirstQuery p (.node i branch)
      have hIH_P' :
          c - P'.distError d (pi p) f ≤
            ∑ j, P'.queryProb (pi p) j * distInfluence d p f j :=
        lift_distError_bound_to_randomized d p f c P' fun s hs => by
          have hs_lt := depth_lt_of_mem_support_eliminateFirstQuery p i branch hs
          exact ih s (by omega)
      have hsum_eq :
          ∑ j, (QueryTree.node i branch).queryProb (pi p) j * distInfluence d p f j =
            distInfluence d p f i +
              ∑ j, P'.queryProb (pi p) j * distInfluence d p f j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun j => P'.queryProb (pi p) j * distInfluence d p f j)
            (Finset.mem_univ i)]
        rw [QueryTree.queryProb_node_self, one_mul, queryProb_eliminateFirstQuery_self, zero_mul,
          zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [queryProb_eliminateFirstQuery_of_ne p (Finset.mem_erase.mp hj).1 branch]
      have herr := distError_eliminateFirstQuery_le d hd_symm hd_tri p i branch f
      linarith

/-- **Master query-elimination inequality for arbitrary randomized query algorithms** under any
symmetric distance `d` satisfying the triangle inequality and any independent product distribution
`pi p`. -/
theorem sum_queryProb_mul_distInfluence_ge (d : Z → Z → ℝ)
    (hd_symm : ∀ u v, d u v = d v u)
    (hd_tri : ∀ u v w, d u w ≤ d u v + d v w)
    (p : ∀ j, PMF (α j)) (f : (∀ j, α j) → Z) {c : ℝ}
    (hc : ∀ z : Z, c ≤ (QueryTree.leaf z : QueryTree ι α Z).distError d (pi p) f)
    (P : RandomizedQueryTree ι α Z) :
    c - P.distError d (pi p) f ≤ ∑ i, P.queryProb (pi p) i * distInfluence d p f i :=
  lift_distError_bound_to_randomized d p f c P fun t _ =>
    sum_queryProb_mul_distInfluence_ge_of_det_aux d hd_symm hd_tri p f hc t.depth t le_rfl

end GeneralDistance

/-! ### Theorem 1.3 (Equations (1), (2), and (3)) and Remark 1.5(1) -/

section Theorem13

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

private theorem discreteDist_symm [DecidableEq Z] (u v : Z) :
    (if u = v then (0 : ℝ) else 1) = if v = u then 0 else 1 := by
  by_cases h : u = v <;> simp [h, eq_comm]

private theorem discreteDist_tri [DecidableEq Z] (u v w : Z) :
    (if u = w then (0 : ℝ) else 1) ≤ (if u = v then 0 else 1) + (if v = w then 0 else 1) := by
  by_cases h1 : u = v <;> by_cases h2 : v = w
  · subst h1 h2; simp
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp only [h1, h2, ↓reduceIte]
    split_ifs <;> norm_num

/-- **Equation (3) (Section 2)**: eliminating the first query `i` of a deterministic query tree
increases its distributional error probability by at most `inf_i(f, p)`. -/
theorem distributionalError_eliminateFirstQuery_le (p : ∀ j, PMF (α j))
    (i : ι) (branch : α i → QueryTree ι α Z) (f : (∀ j, α j) → Z) :
    (eliminateFirstQuery p (.node i branch)).distributionalError (pi p) f ≤
      (QueryTree.node i branch).distributionalError (pi p) f + influence p f i := by
  classical
  rw [RandomizedQueryTree.distributionalError_eq_distError,
    QueryTree.distributionalError_eq_distError, influence_eq_distInfluence]
  exact distError_eliminateFirstQuery_le (fun u v => if u = v then 0 else 1)
    discreteDist_symm discreteDist_tri p i branch f

/-- **Theorem 1.3, Equation (1) (and Remark 1.5(1))**: for any independent product distribution
`pi p`, any function `f : (∀ i, α i) → Z`, and any randomized query algorithm `P`,
`∑ i, δᵢ(P) * inf_i(f, p) ≥ 1 - f_max - ε(P)`. -/
theorem theorem_1_3_weighted (p : ∀ j, PMF (α j)) (f : (∀ j, α j) → Z)
    (P : RandomizedQueryTree ι α Z) :
    1 - fMax (pi p) f - P.distributionalError (pi p) f ≤
      ∑ i, P.queryProb (pi p) i * influence p f i := by
  classical
  rw [RandomizedQueryTree.distributionalError_eq_distError]
  simp_rw [influence_eq_distInfluence]
  have hc (z : Z) :
      1 - fMax (pi p) f ≤
        (QueryTree.leaf z : QueryTree ι α Z).distError (fun u v => if u = v then 0 else 1) (pi p)
          f := by
    rw [← QueryTree.distributionalError_eq_distError, QueryTree.distributionalError_leaf]
    exact sub_le_sub_left (outputProb_le_fMax (pi p) f z) 1
  exact sum_queryProb_mul_distInfluence_ge (fun u v => if u = v then 0 else 1)
    discreteDist_symm discreteDist_tri p f hc P

/-- **Theorem 1.3, Equation (1)** specialized to i.i.d. product distribution `μ^{\otimes n}` on
`Fin n → X`. -/
theorem theorem_1_3_weighted_iid {n : ℕ} {X : Type*} [Fintype X]
    (μ : PMF X) (f : (Fin n → X) → Z)
    (P : RandomizedQueryTree (Fin n) (fun _ => X) Z) :
    1 - fMax (pi fun _ : Fin n => μ) f - P.distributionalError (pi fun _ => μ) f ≤
      ∑ i, P.queryProb (pi fun _ => μ) i * influence (fun _ => μ) f i :=
  theorem_1_3_weighted (fun _ => μ) f P

/-- Multiplicative (division-free) form of **Theorem 1.3, Equation (2)**:
`1 - f_max - ε ≤ D_ε^{pi p}(f) * inf_max(f, p)` for every `ε ≥ 0`. -/
theorem theorem_1_3_query_complexity_mul (p : ∀ j, PMF (α j)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (∀ j, α j) → Z) :
    1 - fMax (pi p) f - ε ≤
      distExpectedQueryComplexity (pi p) ε f * maxInfluence p f := by
  have hmax0 : 0 ≤ maxInfluence p f := maxInfluence_nonneg p f
  have hbound (P : RandomizedQueryTree ι α Z) (hP : P.distributionalError (pi p) f ≤ ε) :
      1 - fMax (pi p) f - ε ≤ P.expectedQueries (pi p) * maxInfluence p f := by
    calc
      1 - fMax (pi p) f - ε
        ≤ 1 - fMax (pi p) f - P.distributionalError (pi p) f := by linarith
      _ ≤ ∑ i, P.queryProb (pi p) i * influence p f i := theorem_1_3_weighted p f P
      _ ≤ ∑ i, P.queryProb (pi p) i * maxInfluence p f := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (influence_le_maxInfluence p f i) (P.queryProb_nonneg _ i)
      _ = (∑ i, P.queryProb (pi p) i) * maxInfluence p f := (Finset.sum_mul ..).symm
      _ ≤ P.expectedQueries (pi p) * maxInfluence p f :=
          mul_le_mul_of_nonneg_right (P.sum_queryProb_le_expectedQueries (pi p)) hmax0
  rcases hmax0.eq_or_lt with hzero | hpos
  · have hP0 : ∃ P : RandomizedQueryTree ι α Z, P.distributionalError (pi p) f ≤ ε := by
      obtain ⟨x₀, -⟩ := (pi p).support_nonempty
      have : ∀ i, Nonempty (α i) := fun i => ⟨x₀ i⟩
      obtain ⟨t, ht, -⟩ := QueryTree.exists_eval_eq (α := α) f
      exact ⟨StdSimplex.single t, by
        rw [RandomizedQueryTree.distributionalError_single,
          QueryTree.distributionalError_eq_zero_of_eval_eq ht]; exact hε⟩
    obtain ⟨P, hP⟩ := hP0
    have hle := hbound P hP
    rw [← hzero, mul_zero] at hle ⊢
    exact hle
  · rw [← div_le_iff₀ hpos]
    exact le_distExpectedQueryComplexity hε fun P hP => (div_le_iff₀ hpos).mpr (hbound P hP)

/-- If `f` is not almost surely constant under `pi p` (i.e. `f_max < 1`), then
`maxInfluence p f > 0`. -/
theorem maxInfluence_pos_of_fMax_lt_one (p : ∀ j, PMF (α j)) {f : (∀ j, α j) → Z}
    (hf : fMax (pi p) f < 1) : 0 < maxInfluence p f := by
  have hmul := theorem_1_3_query_complexity_mul p le_rfl f
  rw [sub_zero] at hmul
  by_contra hle
  push Not at hle
  have hzero : maxInfluence p f = 0 := le_antisymm hle (maxInfluence_nonneg p f)
  rw [hzero, mul_zero] at hmul
  linarith

/-- **Theorem 1.3, Equation (2) (and Remark 1.5(1))**: for any `ε ≥ 0` and any `f` with
`inf_max(f, p) > 0`, `D_ε^{pi p}(f) ≥ (1 - f_max - ε) / inf_max(f, p)`. -/
theorem theorem_1_3_query_complexity (p : ∀ j, PMF (α j)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (∀ j, α j) → Z) (hinf : 0 < maxInfluence p f) :
    (1 - fMax (pi p) f - ε) / maxInfluence p f ≤ distExpectedQueryComplexity (pi p) ε f :=
  (div_le_iff₀ hinf).mpr (theorem_1_3_query_complexity_mul p hε f)

/-- **Theorem 1.3, Equation (2)** specialized to the i.i.d. product distribution `μ^{\otimes n}`
on `Fin n → X`. -/
theorem theorem_1_3_query_complexity_iid {n : ℕ} {X : Type*} [Fintype X]
    (μ : PMF X) {ε : ℝ} (hε : 0 ≤ ε) (f : (Fin n → X) → Z)
    (hinf : 0 < maxInfluence (fun _ => μ) f) :
    (1 - fMax (pi fun _ : Fin n => μ) f - ε) / maxInfluence (fun _ => μ) f ≤
      distExpectedQueryComplexity (pi fun _ => μ) ε f :=
  theorem_1_3_query_complexity (fun _ => μ) hε f hinf

end Theorem13

/-! ### Remark 1.5(2): General Metric Spaces -/

section Remark15Metric

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [PseudoMetricSpace Z]

/-- Expected distance `E_{X ~ ν}[d(z, f(X))]` from a constant output `z ∈ Z`. -/
noncomputable def constMetricError (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) : ℝ :=
  ∑ x, (ν x).toReal * dist z (f x)

/-- Optimal zero-query expected metric error `inf_{z ∈ Z} E_{X ~ ν}[d(z, f(X))]`. -/
noncomputable def minConstMetricError (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  sInf (Set.range (constMetricError ν f))

/-- Expected pairwise distance `E_{X, Y ~ ν}[d(f(X), f(Y))]` for independent `X, Y ~ ν`. -/
noncomputable def pairExpectedDist (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  ∑ x, (ν x).toReal * ∑ y, (ν y).toReal * dist (f x) (f y)

theorem minConstMetricError_le (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) :
    minConstMetricError ν f ≤ constMetricError ν f z :=
  csInf_le ⟨0, fun _ ⟨_, hw⟩ => hw ▸ Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg dist_nonneg⟩ ⟨z, rfl⟩

/-- Half the expected pairwise distance is at most the optimal zero-query metric error:
`E_{X, Y}[d(f(X), f(Y))] / 2 ≤ inf_{z ∈ Z} E[d(z, f(X))]`. -/
theorem half_pairExpectedDist_le_minConstMetricError (ν : PMF (∀ i, α i))
    (f : (∀ i, α i) → Z) :
    pairExpectedDist ν f / 2 ≤ minConstMetricError ν f := by
  obtain ⟨x₀, -⟩ := ν.support_nonempty
  refine le_csInf ⟨constMetricError ν f (f x₀), f x₀, rfl⟩ ?_
  rintro _ ⟨z, rfl⟩
  have hle : pairExpectedDist ν f ≤ 2 * constMetricError ν f z := by
    calc
      pairExpectedDist ν f
        ≤ ∑ x, (ν x).toReal * ∑ y, (ν y).toReal * (dist (f x) z + dist z (f y)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (dist_triangle (f x) z (f y)) ENNReal.toReal_nonneg
      _ = ∑ x, (ν x).toReal * (dist (f x) z + constMetricError ν f z) := by
          refine Finset.sum_congr rfl fun x _ => congrArg ((ν x).toReal * ·) ?_
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
          rfl
      _ = (∑ x, (ν x).toReal * dist z (f x)) + constMetricError ν f z := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
            dist_comm]
      _ = 2 * constMetricError ν f z := by
          unfold constMetricError
          ring
  linarith

/-- **Remark 1.5(2) (Metric-space query elimination bound)**: for any pseudometric space `Z`,
independent product distribution `pi p`, function `f`, and randomized query algorithm `P`,
`∑ i, δᵢ(P) * inf_i^d(f, p) ≥ inf_{z ∈ Z} E[d(z, f(X))] - E[d(P(X), f(X))]`. -/
theorem remark_1_5_metric_weighted (p : ∀ j, PMF (α j)) (f : (∀ j, α j) → Z)
    (P : RandomizedQueryTree ι α Z) :
    minConstMetricError (pi p) f - P.metricError (pi p) f ≤
      ∑ i, P.queryProb (pi p) i * metricInfluence p f i := by
  rw [RandomizedQueryTree.metricError_eq_distError]
  simp_rw [metricInfluence_eq_distInfluence]
  refine sum_queryProb_mul_distInfluence_ge dist dist_comm dist_triangle p f (fun z => ?_) P
  rw [QueryTree.distError_eq_sum]
  exact minConstMetricError_le (pi p) f z

/-- **Remark 1.5(2) (OSSS-style pairwise metric form)**:
`∑ i, δᵢ(P) * inf_i^d(f, p) ≥ E_{X, Y}[d(f(X), f(Y))] / 2 - E[d(P(X), f(X))]`. -/
theorem remark_1_5_metric_pair_dist (p : ∀ j, PMF (α j)) (f : (∀ j, α j) → Z)
    (P : RandomizedQueryTree ι α Z) :
    pairExpectedDist (pi p) f / 2 - P.metricError (pi p) f ≤
      ∑ i, P.queryProb (pi p) i * metricInfluence p f i :=
  (sub_le_sub_right (half_pairExpectedDist_le_minConstMetricError (pi p) f) _).trans
    (remark_1_5_metric_weighted p f P)

end Remark15Metric

/-! ### Boolean variance relation (`1 - f_max ≥ Var[f] / 4`, Section 1) -/

section BooleanVarianceRelation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Expectation of a real-valued function under a finite distribution `ν`. -/
noncomputable def distExpect (ν : PMF (∀ i, α i)) (g : (∀ i, α i) → ℝ) : ℝ :=
  ∑ x, (ν x).toReal * g x

/-- Variance `E[g²] - E[g]²` of a real-valued function under `ν`. -/
noncomputable def distVariance (ν : PMF (∀ i, α i)) (g : (∀ i, α i) → ℝ) : ℝ :=
  distExpect ν (fun x => g x ^ 2) - distExpect ν g ^ 2

theorem distExpect_eq_sum (ν : PMF (∀ i, α i)) (g : (∀ i, α i) → ℝ) :
    distExpect ν g = ∑ x, (ν x).toReal * g x := by
  unfold distExpect; rfl

theorem distVariance_eq (ν : PMF (∀ i, α i)) (g : (∀ i, α i) → ℝ) :
    distVariance ν g = distExpect ν (fun x => g x ^ 2) - distExpect ν g ^ 2 := by
  unfold distVariance; rfl

/-- For a Boolean function `f` read as `{-1, +1}` via `Cslib.BitString.signVal`,
`Var[f] = 4 * Pr[f(X) = false] * Pr[f(X) = true]`. -/
theorem distVariance_signVal_eq_four_mul (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Bool) :
    distVariance ν (fun x => Cslib.BitString.signVal (f x)) =
      4 * outputProb ν f false * outputProb ν f true := by
  have hsum := outputProb_false_add_outputProb_true ν f
  have hexp : distExpect ν (fun x => Cslib.BitString.signVal (f x)) =
      outputProb ν f false - outputProb ν f true := by
    simp only [distExpect_eq_sum, outputProb_eq_sum, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun x _ => congrArg ((ν x).toReal * ·) ?_
    cases f x <;> simp [Cslib.BitString.signVal]
  have hsq : distExpect ν (fun x => Cslib.BitString.signVal (f x) ^ 2) = 1 := by
    have hpt (x : ∀ i, α i) : Cslib.BitString.signVal (f x) ^ 2 = 1 := by
      cases f x <;> norm_num [Cslib.BitString.signVal]
    simp only [distExpect_eq_sum, hpt, mul_one, sum_toReal]
  rw [distVariance_eq, hsq, hexp]
  nlinarith

/-- **Section 1 remark**: for any Boolean function `f` read as `{-1, +1}`,
`Var[f] / 4 ≤ 1 - f_max`. -/
theorem variance_div_four_le_one_sub_fMax (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Bool) :
    distVariance ν (fun x => Cslib.BitString.signVal (f x)) / 4 ≤ 1 - fMax ν f := by
  rw [distVariance_signVal_eq_four_mul]
  have hsum := outputProb_false_add_outputProb_true ν f
  have h0 : 0 ≤ outputProb ν f false := outputProb_nonneg ν f false
  have h1 : 0 ≤ outputProb ν f true := outputProb_nonneg ν f true
  have hfmax : fMax ν f = max (outputProb ν f false) (outputProb ν f true) := by
    apply le_antisymm
    · refine fMax_le fun b => ?_
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (outputProb_le_fMax ν f false) (outputProb_le_fMax ν f true)
  rw [hfmax]
  rcases le_total (outputProb ν f false) (outputProb ν f true) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- **Section 1 remark**: Theorem 1.3 implies Theorem 1.2 up to a factor of `2`: for any zero-error
randomized algorithm `P`, `∑ i, δᵢ(P) * inf_i(f, p) ≥ Var[f] / 4`. -/
theorem theorem_1_2_up_to_factor_two_of_theorem_1_3 (p : ∀ j, PMF (α j))
    (f : (∀ j, α j) → Bool) (P : RandomizedQueryTree ι α Bool)
    (hP : P.distributionalError (pi p) f = 0) :
    distVariance (pi p) (fun x => Cslib.BitString.signVal (f x)) / 4 ≤
      ∑ i, P.queryProb (pi p) i * influence p f i := by
  have h1 := theorem_1_3_weighted p f P
  rw [hP, sub_zero] at h1
  exact (variance_div_four_le_one_sub_fMax (pi p) f).trans h1

end BooleanVarianceRelation

end Papers.toc_v007a010
