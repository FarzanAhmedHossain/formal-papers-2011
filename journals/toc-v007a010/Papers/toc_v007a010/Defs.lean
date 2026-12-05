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

public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Probability.Minimax
public import CslibFrontier.Probability.Product
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Trees, Influences, and Distributional Expected Query Complexity

Core definitions for Rahul Jain and Shengyu Zhang,
*The Influence Lower Bound Via Query Elimination*
(`toc-v007a010`, doi:10.4086/toc.2011.v007a010).

This module defines multi-alphabet deterministic and randomized query algorithms
(`QueryTree`, `RandomizedQueryTree`), their query probabilities `δᵢ(P)`, distributional error
`ε(P)`, expected query counts, distributional expected query complexity `D_ε^λ(f)`, coordinate
and maximum influence (`influence`, `maxInfluence`, Definition 1.1), metric-space influence and
error (Remark 1.5(2)), and the query-elimination operator `eliminateFirstQuery` (Section 2).
Bridges to `Cslib.DecisionTree` and `Cslib.BitString.influence` are also proved.

## Main definitions

* `Papers.«toc-v007a010».QueryTree`: deterministic decision trees over general coordinate alphabets.
* `Papers.«toc-v007a010».RandomizedQueryTree`: finitely supported distributions over query trees.
* `Papers.«toc-v007a010».QueryTree.restrictCoord`: fix one coordinate to a value without querying.
* `Papers.«toc-v007a010».QueryTree.prune`: eliminate repeated queries along every path.
* `Papers.«toc-v007a010».eliminateFirstQuery`: the Section 2 query-elimination transformation `P'`.
* `Papers.«toc-v007a010».distExpectedQueryComplexity`: `D_ε^λ(f)` (Section 1).
* `Papers.«toc-v007a010».influence`, `Papers.«toc-v007a010».maxInfluence`: Definition 1.1.
* `Papers.«toc-v007a010».fMax`: maximum point-mass `max_z Pr[f(X) = z]`.
* `Papers.«toc-v007a010».metricInfluence`: `inf_i^d(f, μ)` (Remark 1.5(2)).

## Main results

* `Papers.«toc-v007a010».QueryTree.eval_restrictCoord`,
  `Papers.«toc-v007a010».QueryTree.mem_queries_restrictCoord_of_ne`: exact behavior of
  single-coordinate restriction.
* `Papers.«toc-v007a010».QueryTree.isReadOnce_prune_empty`: pruned trees are read-once.
* `Papers.«toc-v007a010».RandomizedQueryTree.sum_queryProb_le_expectedQueries`: expected queries
  dominate `∑ i, δᵢ(P)`, with equality for read-once algorithms.
* `Papers.«toc-v007a010».influence_eq_toOuterMeasure`: `PMF` probability-measure characterization
  of Definition 1.1.
* `Papers.«toc-v007a010».influence_uniformBool_eq_half_cslib`: on uniform Boolean inputs,
  Definition 1.1 is half of `Cslib.BitString.influence` (Section 1).
-/

public section

namespace Papers.toc_v007a010

open Convexity Finset Function
open Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Deterministic multi-alphabet query trees -/

/-- A deterministic query algorithm (decision tree) querying coordinates `i : ι` with coordinate
alphabets `α i` and outputting values in `Z`. -/
inductive QueryTree (ι : Type*) (α : ι → Type*) (Z : Type*) where
  /-- Output `z` without further queries. -/
  | leaf (z : Z)
  /-- Query coordinate `i` and continue along `branch (x i)`. -/
  | node (i : ι) (branch : α i → QueryTree ι α Z)

namespace QueryTree

variable {ι Z : Type*} {α : ι → Type*}

/-- The output of a query tree on an input `x`. -/
@[expose] def eval : QueryTree ι α Z → (∀ i, α i) → Z
  | leaf z, _ => z
  | node i branch, x => (branch (x i)).eval x

@[simp] theorem eval_leaf (z : Z) (x : ∀ i, α i) : (leaf z : QueryTree ι α Z).eval x = z := rfl

@[simp] theorem eval_node (i : ι) (branch : α i → QueryTree ι α Z) (x : ∀ i, α i) :
    (node i branch).eval x = (branch (x i)).eval x := rfl

/-- The number of queries executed on an input `x`, counting repeated queries with multiplicity. -/
@[expose] def cost : QueryTree ι α Z → (∀ i, α i) → ℕ
  | leaf _, _ => 0
  | node i branch, x => (branch (x i)).cost x + 1

@[simp] theorem cost_leaf (z : Z) (x : ∀ i, α i) : (leaf z : QueryTree ι α Z).cost x = 0 := rfl

@[simp] theorem cost_node (i : ι) (branch : α i → QueryTree ι α Z) (x : ∀ i, α i) :
    (node i branch).cost x = (branch (x i)).cost x + 1 := rfl

/-- The maximum structural root-to-leaf path length of a query tree over finite alphabets. -/
@[expose] def depth [∀ i, Fintype (α i)] : QueryTree ι α Z → ℕ
  | leaf _ => 0
  | node _ branch => Finset.univ.sup (fun a => (branch a).depth) + 1

@[simp] theorem depth_leaf [∀ i, Fintype (α i)] (z : Z) :
    (leaf z : QueryTree ι α Z).depth = 0 := rfl

@[simp] theorem depth_node [∀ i, Fintype (α i)] (i : ι) (branch : α i → QueryTree ι α Z) :
    (node i branch).depth = Finset.univ.sup (fun a => (branch a).depth) + 1 := rfl

/-- Every child of an internal node has strictly smaller depth than the node. -/
theorem depth_branch_lt [∀ i, Fintype (α i)] (i : ι) (branch : α i → QueryTree ι α Z)
    (a : α i) : (branch a).depth < (node i branch).depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun b => (branch b).depth) (Finset.mem_univ a))

/-- The actual query count on any input is at most the tree depth. -/
theorem cost_le_depth [∀ i, Fintype (α i)] (t : QueryTree ι α Z) (x : ∀ i, α i) :
    t.cost x ≤ t.depth := by
  induction t with
  | leaf _ => exact le_rfl
  | node i branch ih =>
    simp only [cost_node, depth_node]
    exact Nat.add_le_add_right
      ((ih (x i)).trans (Finset.le_sup (f := fun b => (branch b).depth) (Finset.mem_univ (x i)))) 1

section Queries

variable [DecidableEq ι]

/-- The finset of distinct coordinates queried along the execution path on input `x`. -/
@[expose] def queries : QueryTree ι α Z → (∀ i, α i) → Finset ι
  | leaf _, _ => ∅
  | node i branch, x => insert i ((branch (x i)).queries x)

@[simp] theorem queries_leaf (z : Z) (x : ∀ i, α i) :
    (leaf z : QueryTree ι α Z).queries x = ∅ := rfl

@[simp] theorem queries_node (i : ι) (branch : α i → QueryTree ι α Z) (x : ∀ i, α i) :
    (node i branch).queries x = insert i ((branch (x i)).queries x) := rfl

/-- The number of distinct queried coordinates is at most the total number of executed queries. -/
theorem card_queries_le_cost (t : QueryTree ι α Z) (x : ∀ i, α i) :
    (t.queries x).card ≤ t.cost x := by
  induction t with
  | leaf _ => simp
  | node i branch ih =>
    simp only [queries_node, cost_node]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (x i)) 1)

/-- Inputs agreeing on all coordinates queried for `x` produce the same output. -/
theorem eval_eq_of_forall_mem_queries (t : QueryTree ι α Z) {x y : ∀ i, α i}
    (h : ∀ i ∈ t.queries x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i branch ih =>
    simp only [queries_node, Finset.mem_insert, forall_eq_or_imp] at h
    simp only [eval_node, h.1]
    exact ih (x i) h.2

/-- Inputs agreeing on all coordinates queried for `x` query the exact same coordinates. -/
theorem queries_eq_of_forall_mem_queries (t : QueryTree ι α Z) {x y : ∀ i, α i}
    (h : ∀ i ∈ t.queries x, y i = x i) : t.queries y = t.queries x := by
  induction t with
  | leaf _ => rfl
  | node i branch ih =>
    simp only [queries_node, Finset.mem_insert, forall_eq_or_imp] at h
    simp only [queries_node, h.1]
    rw [ih (x i) h.2]

/-- Fix coordinate `i` to answer `a` throughout the tree, removing every query to `i`. -/
@[expose] def restrictCoord (i : ι) (a : α i) : QueryTree ι α Z → QueryTree ι α Z
  | leaf z => leaf z
  | node j branch =>
    if h : j = i then
      (branch (h ▸ a)).restrictCoord i a
    else
      node j fun b => (branch b).restrictCoord i a

@[simp] theorem restrictCoord_leaf (i : ι) (a : α i) (z : Z) :
    (leaf z : QueryTree ι α Z).restrictCoord i a = leaf z := rfl

/-- Evaluating `t.restrictCoord i a` on `x` equals evaluating `t` on `update x i a`. -/
theorem eval_restrictCoord (t : QueryTree ι α Z) (i : ι) (a : α i) (x : ∀ j, α j) :
    (t.restrictCoord i a).eval x = t.eval (Function.update x i a) := by
  induction t with
  | leaf _ => rfl
  | node j branch ih =>
    simp only [restrictCoord]
    split_ifs with h
    · subst h
      simp only [eval_node, Function.update_self]
      exact ih a
    · simp only [eval_node, Function.update_of_ne h]
      exact ih (x j)

/-- `t.restrictCoord i a` never queries coordinate `i`. -/
theorem notMem_queries_restrictCoord (t : QueryTree ι α Z) (i : ι) (a : α i) (x : ∀ j, α j) :
    i ∉ (t.restrictCoord i a).queries x := by
  induction t with
  | leaf _ => simp
  | node j branch ih =>
    simp only [restrictCoord]
    split_ifs with h
    · subst h
      exact ih a
    · simp only [queries_node, Finset.mem_insert, not_or]
      exact ⟨Ne.symm h, ih (x j)⟩

/-- On every coordinate `j ≠ i`, `t.restrictCoord i a` queries `j` on `x` iff `t` queries `j` on
`update x i a`. -/
theorem mem_queries_restrictCoord_of_ne (t : QueryTree ι α Z) {i j : ι} (hji : j ≠ i)
    (a : α i) (x : ∀ k, α k) :
    j ∈ (t.restrictCoord i a).queries x ↔ j ∈ t.queries (Function.update x i a) := by
  induction t with
  | leaf _ => simp
  | node k branch ih =>
    simp only [restrictCoord]
    split_ifs with h
    · subst h
      simp only [queries_node, Function.update_self, Finset.mem_insert, hji, false_or]
      exact ih a
    · simp only [queries_node, Function.update_of_ne h, Finset.mem_insert]
      exact or_congr_right (ih (x k))

/-- Restricting a coordinate does not increase tree depth. -/
theorem depth_restrictCoord_le [∀ k, Fintype (α k)] (t : QueryTree ι α Z) (i : ι) (a : α i) :
    (t.restrictCoord i a).depth ≤ t.depth := by
  induction t with
  | leaf _ => exact le_rfl
  | node k branch ih =>
    simp only [restrictCoord]
    split_ifs with h
    · subst h
      exact (ih a).trans (depth_branch_lt k branch a).le
    · simp only [depth_node]
      refine Nat.add_le_add_right (Finset.sup_le fun b _ => ?_) 1
      exact (ih b).trans (Finset.le_sup (f := fun c => (branch c).depth) (Finset.mem_univ b))

/-- A query tree is read-once (never queries the same coordinate twice along any path) if along
every input its query count equals the number of distinct queried coordinates. -/
def IsReadOnce (t : QueryTree ι α Z) : Prop :=
  ∀ x, t.cost x = (t.queries x).card

/-- Prune repeated queries by tracking observed answers in a partial assignment `ρ`. -/
@[expose] def prune : QueryTree ι α Z → (∀ i, Option (α i)) → QueryTree ι α Z
  | leaf z, _ => leaf z
  | node i branch, ρ =>
    match ρ i with
    | some a => (branch a).prune ρ
    | none => node i fun a => (branch a).prune (Function.update ρ i (some a))

/-- A partial assignment `ρ` agrees with input `x` if every fixed coordinate matches `x`. -/
private def Agrees (ρ : ∀ i, Option (α i)) (x : ∀ i, α i) : Prop :=
  ∀ i a, ρ i = some a → x i = a

private theorem prune_spec (t : QueryTree ι α Z) (ρ : ∀ i, Option (α i)) (x : ∀ i, α i)
    (hx : Agrees ρ x) :
    (t.prune ρ).eval x = t.eval x ∧
      (t.prune ρ).cost x ≤ t.cost x ∧
      (t.prune ρ).cost x = ((t.prune ρ).queries x).card ∧
      (∀ i ∈ (t.prune ρ).queries x, ρ i = none) := by
  induction t generalizing ρ with
  | leaf z => simp [prune]
  | node i branch ih =>
    simp only [prune]
    cases hρ : ρ i with
    | some a =>
      have hxi : x i = a := hx i a hρ
      obtain ⟨he, hc, hcard, hfree⟩ := ih a ρ hx
      simp only [eval_node, cost_node, hxi]
      exact ⟨he, by omega, hcard, hfree⟩
    | none =>
      have hx' : Agrees (Function.update ρ i (some (x i))) x := by
        intro j b hjb
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self, Option.some.injEq] at hjb
          exact hjb
        · rw [Function.update_of_ne hji] at hjb
          exact hx j b hjb
      obtain ⟨he, hc, hcard, hfree⟩ := ih (x i) (Function.update ρ i (some (x i))) hx'
      have hi_notMem : i ∉ ((branch (x i)).prune (Function.update ρ i (some (x i)))).queries x := by
        intro hmem
        have := hfree i hmem
        simp at this
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [eval_node] using he
      · simp only [cost_node]
        omega
      · simp only [cost_node, queries_node, Finset.card_insert_of_notMem hi_notMem, hcard]
      · intro j hj
        simp only [queries_node, Finset.mem_insert] at hj
        rcases hj with rfl | hj
        · exact hρ
        · have hj' := hfree j hj
          by_cases hji : j = i
          · subst hji; simp at hj'
          · rwa [Function.update_of_ne hji] at hj'

/-- Pruning from the empty assignment preserves evaluation on every input. -/
@[simp] theorem eval_prune_empty (t : QueryTree ι α Z) (x : ∀ i, α i) :
    (t.prune fun _ => none).eval x = t.eval x :=
  (prune_spec t (fun _ => none) x fun _ _ h => by simp at h).1

/-- Pruning from the empty assignment does not increase query cost. -/
theorem cost_prune_empty_le (t : QueryTree ι α Z) (x : ∀ i, α i) :
    (t.prune fun _ => none).cost x ≤ t.cost x :=
  (prune_spec t (fun _ => none) x fun _ _ h => by simp at h).2.1

/-- Pruning from the empty assignment produces a read-once tree. -/
theorem isReadOnce_prune_empty (t : QueryTree ι α Z) :
    (t.prune fun _ => none).IsReadOnce :=
  fun x => (prune_spec t (fun _ => none) x fun _ _ h => by simp at h).2.2.1

/-- Query all coordinates in `l` in turn, starting from fallback assignment `a`, then output `f`. -/
@[expose] def queryList (f : (∀ i, α i) → Z) : List ι → (∀ i, α i) → QueryTree ι α Z
  | [], a => leaf (f a)
  | i :: l, a => node i fun v => queryList f l (Function.update a i v)

/-- Evaluating `queryList f l a` on `x` evaluates `f` with coordinates in `l` taken from `x` and
remaining coordinates taken from `a`. -/
theorem eval_queryList (f : (∀ i, α i) → Z) (l : List ι) (a x : ∀ i, α i) :
    (queryList f l a).eval x = f fun j => if j ∈ l then x j else a j := by
  induction l generalizing a with
  | nil => simp [queryList]
  | cons i l ih =>
    simp only [queryList, eval_node, ih]
    congr 1 with j
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hjl, hji]

/-- The cost of `queryList f l a` on every input equals `l.length`. -/
theorem cost_queryList (f : (∀ i, α i) → Z) (l : List ι) (a x : ∀ i, α i) :
    (queryList f l a).cost x = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => simp [queryList, ih]

end Queries

/-- Over finitely many coordinates, every function is computed by a query tree of cost at most
`Fintype.card ι`. -/
theorem exists_eval_eq [Fintype ι] [∀ i, Nonempty (α i)] (f : (∀ i, α i) → Z) :
    ∃ t : QueryTree ι α Z, (∀ x, t.eval x = f x) ∧ ∀ x, t.cost x ≤ Fintype.card ι := by
  classical
  let a₀ : ∀ i, α i := fun i => Classical.arbitrary (α i)
  refine ⟨queryList f Finset.univ.toList a₀, fun x => ?_, fun x => ?_⟩
  · rw [eval_queryList]
    congr 1 with j
    simp
  · rw [cost_queryList, Finset.length_toList, Finset.card_univ]

/-! ### Bridge to `Cslib.DecisionTree` for Boolean inputs -/

/-- Convert a Boolean `Cslib.DecisionTree` into a `QueryTree` over `fun _ => Bool`. -/
@[expose] def ofDecisionTree : Cslib.DecisionTree ι Z → QueryTree ι (fun _ => Bool) Z
  | .leaf z => leaf z
  | .node i t₀ t₁ => node i fun b => cond b (ofDecisionTree t₁) (ofDecisionTree t₀)

/-- Convert a `QueryTree` over `fun _ => Bool` into a Boolean `Cslib.DecisionTree`. -/
@[expose] def toDecisionTree : QueryTree ι (fun _ => Bool) Z → Cslib.DecisionTree ι Z
  | leaf z => .leaf z
  | node i branch => .node i (toDecisionTree (branch false)) (toDecisionTree (branch true))

@[simp] theorem eval_ofDecisionTree (t : Cslib.DecisionTree ι Z) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => cases h : x i <;> simp [ofDecisionTree, h, ih₀, ih₁]

@[simp] theorem cost_ofDecisionTree (t : Cslib.DecisionTree ι Z) (x : ι → Bool) :
    (ofDecisionTree t).cost x = t.cost x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => cases h : x i <;> simp [ofDecisionTree, h, ih₀, ih₁]

@[simp] theorem queries_ofDecisionTree [DecidableEq ι] (t : Cslib.DecisionTree ι Z)
    (x : ι → Bool) : (ofDecisionTree t).queries x = t.queries x := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => cases h : x i <;> simp [ofDecisionTree, h, ih₀, ih₁]

@[simp] theorem eval_toDecisionTree (t : QueryTree ι (fun _ => Bool) Z) (x : ι → Bool) :
    t.toDecisionTree.eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | node i branch ih => cases h : x i <;> simp [toDecisionTree, h, ih]

@[simp] theorem cost_toDecisionTree (t : QueryTree ι (fun _ => Bool) Z) (x : ι → Bool) :
    t.toDecisionTree.cost x = t.cost x := by
  induction t with
  | leaf _ => rfl
  | node i branch ih => cases h : x i <;> simp [toDecisionTree, h, ih]

@[simp] theorem queries_toDecisionTree [DecidableEq ι] (t : QueryTree ι (fun _ => Bool) Z)
    (x : ι → Bool) : t.toDecisionTree.queries x = t.queries x := by
  induction t with
  | leaf _ => rfl
  | node i branch ih => cases h : x i <;> simp [toDecisionTree, h, ih]

@[simp] theorem toDecisionTree_ofDecisionTree (t : Cslib.DecisionTree ι Z) :
    (ofDecisionTree t).toDecisionTree = t := by
  induction t with
  | leaf _ => rfl
  | node i t₀ t₁ ih₀ ih₁ => simp [ofDecisionTree, toDecisionTree, ih₀, ih₁]

@[simp] theorem ofDecisionTree_toDecisionTree (t : QueryTree ι (fun _ => Bool) Z) :
    ofDecisionTree t.toDecisionTree = t := by
  induction t with
  | leaf _ => rfl
  | node i branch ih =>
    simp only [toDecisionTree, ofDecisionTree]
    congr 1 with b
    cases b <;> simp [ih]

end QueryTree

/-! ### Randomized query algorithms, query probabilities, errors, and complexity -/

/-- A randomized query algorithm over coordinates `ι` with alphabets `α i` and outputs `Z`:
a finitely supported distribution over deterministic query trees. -/
abbrev RandomizedQueryTree (ι : Type*) (α : ι → Type*) (Z : Type*) : Type _ :=
  StdSimplex ℝ (QueryTree ι α Z)

/-- Convert a `Cslib.RandomizedDecisionTree` into a `RandomizedQueryTree` on `fun _ => Bool`. -/
noncomputable def RandomizedQueryTree.ofRandomizedDecisionTree {ι Z : Type*}
    (P : Cslib.RandomizedDecisionTree ι Z) : RandomizedQueryTree ι (fun _ => Bool) Z :=
  P.map QueryTree.ofDecisionTree

/-- Pruning every tree in a randomized algorithm yields a read-once algorithm. -/
noncomputable def RandomizedQueryTree.prune {ι Z : Type*} [DecidableEq ι] {α : ι → Type*}
    (P : RandomizedQueryTree ι α Z) : RandomizedQueryTree ι α Z :=
  P.map fun t => t.prune fun _ => none

theorem RandomizedQueryTree.isReadOnce_of_mem_support_prune {ι Z : Type*} [DecidableEq ι]
    {α : ι → Type*} (P : RandomizedQueryTree ι α Z) {t : QueryTree ι α Z}
    (ht : t ∈ P.prune.weights.support) : t.IsReadOnce := by
  obtain ⟨s, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
  exact s.isReadOnce_prune_empty

/-- Helper to evaluate `StdSimplex.map` sums of linear weight-times-score functions. -/
private theorem sum_map_mul_score {γ δ : Type*} (p : StdSimplex ℝ γ) (φ : γ → δ)
    (score : δ → ℝ) :
    ((p.map φ).weights.sum fun d w => w * score d) = p.weights.sum fun c w => w * score (φ c) := by
  rw [StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]

section DistributionalQuantities

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Probability under input distribution `ν` that deterministic tree `t` queries coordinate `i`. -/
noncomputable def QueryTree.queryProb (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) (i : ι) : ℝ :=
  ∑ x, (ν x).toReal * if i ∈ t.queries x then 1 else 0

/-- Probability `δᵢ(P)` over coins and inputs `ν` that randomized algorithm `P` queries `i`. -/
noncomputable def RandomizedQueryTree.queryProb (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (i : ι) : ℝ :=
  P.weights.sum fun t w => w * t.queryProb ν i

/-- Expected number of queries made by deterministic tree `t` on input distribution `ν`. -/
noncomputable def QueryTree.expectedQueries (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) : ℝ :=
  ∑ x, (ν x).toReal * (t.cost x : ℝ)

/-- Expected number of queries made by randomized algorithm `P` on input distribution `ν`. -/
noncomputable def RandomizedQueryTree.expectedQueries (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) : ℝ :=
  P.weights.sum fun t w => w * t.expectedQueries ν

/-- Expected `d`-loss of deterministic tree `t` against `f` under input distribution `ν`. -/
noncomputable def QueryTree.distError (d : Z → Z → ℝ) (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  ∑ x, (ν x).toReal * d (t.eval x) (f x)

/-- Expected `d`-loss of randomized algorithm `P` against `f` under input distribution `ν`. -/
noncomputable def RandomizedQueryTree.distError (d : Z → Z → ℝ) (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  P.weights.sum fun t w => w * t.distError d ν f

/-- Distributional error probability `Pr_{X ~ ν}[t(X) ≠ f(X)]` of a deterministic tree `t`. -/
noncomputable def QueryTree.distributionalError (t : QueryTree ι α Z) (ν : PMF (∀ i, α i))
    (f : (∀ i, α i) → Z) : ℝ := by
  classical
  exact t.distError (fun u v => if u = v then 0 else 1) ν f

/-- Distributional error probability `ε(P)` of a randomized query algorithm `P`. -/
noncomputable def RandomizedQueryTree.distributionalError (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  P.weights.sum fun t w => w * t.distributionalError ν f

/-- Metric expected error `E_{X ~ ν}[d(t(X), f(X))]` of a deterministic tree `t`. -/
noncomputable def QueryTree.metricError [PseudoMetricSpace Z] (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  t.distError dist ν f

/-- Metric expected error `E[d(P(X), f(X))]` of a randomized algorithm `P`. -/
noncomputable def RandomizedQueryTree.metricError [PseudoMetricSpace Z]
    (P : RandomizedQueryTree ι α Z) (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ :=
  P.distError dist ν f

/-- The `ε`-error `ν`-distributional expected query complexity `D_ε^ν(f)` (Section 1). -/
noncomputable def distExpectedQueryComplexity (ν : PMF (∀ i, α i)) (ε : ℝ)
    (f : (∀ i, α i) → Z) : ℝ :=
  sInf {k : ℝ | ∃ P : RandomizedQueryTree ι α Z,
    P.distributionalError ν f ≤ ε ∧ P.expectedQueries ν ≤ k}

/-! ### Sum-expansion and specialization equations -/

theorem QueryTree.queryProb_eq_sum (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) (i : ι) :
    t.queryProb ν i = ∑ x, (ν x).toReal * if i ∈ t.queries x then 1 else 0 := by
  unfold QueryTree.queryProb; rfl

theorem RandomizedQueryTree.queryProb_eq_sum (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (i : ι) :
    P.queryProb ν i = P.weights.sum fun t w => w * t.queryProb ν i := by
  unfold RandomizedQueryTree.queryProb; rfl

theorem QueryTree.expectedQueries_eq_sum (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) :
    t.expectedQueries ν = ∑ x, (ν x).toReal * (t.cost x : ℝ) := by
  unfold QueryTree.expectedQueries; rfl

theorem RandomizedQueryTree.expectedQueries_eq_sum (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) :
    P.expectedQueries ν = P.weights.sum fun t w => w * t.expectedQueries ν := by
  unfold RandomizedQueryTree.expectedQueries; rfl

theorem QueryTree.distError_eq_sum (d : Z → Z → ℝ) (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    t.distError d ν f = ∑ x, (ν x).toReal * d (t.eval x) (f x) := by
  unfold QueryTree.distError; rfl

theorem RandomizedQueryTree.distError_eq_sum (d : Z → Z → ℝ) (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.distError d ν f = P.weights.sum fun t w => w * t.distError d ν f := by
  unfold RandomizedQueryTree.distError; rfl

theorem QueryTree.distributionalError_eq_distError [DecidableEq Z] (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    t.distributionalError ν f = t.distError (fun u v => if u = v then 0 else 1) ν f := by
  classical
  simp only [QueryTree.distributionalError, QueryTree.distError]
  refine Finset.sum_congr rfl fun x _ => congrArg ((ν x).toReal * ·) ?_
  by_cases h : t.eval x = f x <;> simp [h]

theorem QueryTree.distributionalError_eq_sum [DecidableEq Z] (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    t.distributionalError ν f = ∑ x, (ν x).toReal * if t.eval x = f x then 0 else 1 :=
  (t.distributionalError_eq_distError ν f).trans (t.distError_eq_sum _ ν f)

theorem RandomizedQueryTree.distributionalError_eq_sum (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.distributionalError ν f = P.weights.sum fun t w => w * t.distributionalError ν f := by
  unfold RandomizedQueryTree.distributionalError; rfl

theorem RandomizedQueryTree.distributionalError_eq_distError [DecidableEq Z]
    (P : RandomizedQueryTree ι α Z) (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.distributionalError ν f = P.distError (fun u v => if u = v then 0 else 1) ν f := by
  simp only [RandomizedQueryTree.distributionalError, RandomizedQueryTree.distError]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [t.distributionalError_eq_distError]

theorem QueryTree.metricError_eq_distError [PseudoMetricSpace Z] (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    t.metricError ν f = t.distError dist ν f := by
  unfold QueryTree.metricError; rfl

theorem RandomizedQueryTree.metricError_eq_distError [PseudoMetricSpace Z]
    (P : RandomizedQueryTree ι α Z) (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.metricError ν f = P.distError dist ν f := by
  unfold RandomizedQueryTree.metricError; rfl

/-! ### Basic properties of query probabilities, errors, and expected queries -/

theorem QueryTree.queryProb_nonneg (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) (i : ι) :
    0 ≤ t.queryProb ν i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem QueryTree.queryProb_le_one (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) (i : ι) :
    t.queryProb ν i ≤ 1 :=
  sum_mul_le ν _ 1 fun _ => by split_ifs <;> norm_num

@[simp] theorem QueryTree.queryProb_leaf (z : Z) (ν : PMF (∀ i, α i)) (i : ι) :
    (QueryTree.leaf z : QueryTree ι α Z).queryProb ν i = 0 := by
  simp [QueryTree.queryProb]

@[simp] theorem QueryTree.queryProb_node_self (i : ι) (branch : α i → QueryTree ι α Z)
    (ν : PMF (∀ j, α j)) : (QueryTree.node i branch).queryProb ν i = 1 := by
  simp [QueryTree.queryProb, sum_toReal]

theorem QueryTree.queryProb_restrictCoord_self (t : QueryTree ι α Z) (ν : PMF (∀ j, α j))
    (i : ι) (a : α i) : (t.restrictCoord i a).queryProb ν i = 0 := by
  simp only [QueryTree.queryProb, t.notMem_queries_restrictCoord i a, ↓reduceIte, mul_zero,
    Finset.sum_const_zero]

theorem QueryTree.expectedQueries_nonneg (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) :
    0 ≤ t.expectedQueries ν :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

@[simp] theorem QueryTree.expectedQueries_leaf (z : Z) (ν : PMF (∀ i, α i)) :
    (QueryTree.leaf z : QueryTree ι α Z).expectedQueries ν = 0 := by
  simp [QueryTree.expectedQueries]

theorem QueryTree.sum_queryProb_eq (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) :
    ∑ i, t.queryProb ν i = ∑ x, (ν x).toReal * ((t.queries x).card : ℝ) := by
  simp only [QueryTree.queryProb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp

/-- For every deterministic tree, `∑ i, δᵢ(t) ≤ E[cost(t, X)]`. -/
theorem QueryTree.sum_queryProb_le_expectedQueries (t : QueryTree ι α Z) (ν : PMF (∀ i, α i)) :
    ∑ i, t.queryProb ν i ≤ t.expectedQueries ν := by
  rw [t.sum_queryProb_eq, QueryTree.expectedQueries]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (t.card_queries_le_cost x)) ENNReal.toReal_nonneg

/-- For a read-once deterministic tree, `∑ i, δᵢ(t) = E[cost(t, X)]`. -/
theorem QueryTree.IsReadOnce.sum_queryProb_eq_expectedQueries {t : QueryTree ι α Z}
    (ht : t.IsReadOnce) (ν : PMF (∀ i, α i)) :
    ∑ i, t.queryProb ν i = t.expectedQueries ν := by
  rw [t.sum_queryProb_eq, QueryTree.expectedQueries]
  exact Finset.sum_congr rfl fun x _ => by rw [ht x]

theorem QueryTree.distributionalError_nonneg (t : QueryTree ι α Z) (ν : PMF (∀ i, α i))
    (f : (∀ i, α i) → Z) : 0 ≤ t.distributionalError ν f := by
  classical
  unfold QueryTree.distributionalError QueryTree.distError
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num)

theorem QueryTree.distributionalError_eq_zero_iff (t : QueryTree ι α Z) (ν : PMF (∀ i, α i))
    (f : (∀ i, α i) → Z) :
    t.distributionalError ν f = 0 ↔ ∀ x ∈ ν.support, t.eval x = f x := by
  classical
  rw [QueryTree.distributionalError, QueryTree.distError,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)]
  constructor
  · intro h x hx
    have hx0 := h x (Finset.mem_univ x)
    have hpos : (ν x).toReal ≠ 0 := by
      rw [ENNReal.toReal_ne_zero]
      exact ⟨(PMF.mem_support_iff ν x).mp hx, PMF.apply_ne_top ν x⟩
    rcases mul_eq_zero.mp hx0 with hν | hite
    · exact absurd hν hpos
    · by_contra hne
      simp [hne] at hite
  · intro h x _
    by_cases hx : x ∈ ν.support
    · simp [h x hx]
    · simp [(PMF.apply_eq_zero_iff ν x).mpr hx]

theorem QueryTree.distributionalError_eq_zero_of_eval_eq {t : QueryTree ι α Z}
    {f : (∀ i, α i) → Z} (h : ∀ x, t.eval x = f x) (ν : PMF (∀ i, α i)) :
    t.distributionalError ν f = 0 :=
  (t.distributionalError_eq_zero_iff ν f).mpr fun x _ => h x

theorem RandomizedQueryTree.queryProb_nonneg (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (i : ι) : 0 ≤ P.queryProb ν i :=
  Finset.sum_nonneg fun t _ => mul_nonneg (P.weights_nonneg t) (t.queryProb_nonneg ν i)

@[simp] theorem RandomizedQueryTree.queryProb_single (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (i : ι) :
    RandomizedQueryTree.queryProb (StdSimplex.single t) ν i = t.queryProb ν i := by
  simp [RandomizedQueryTree.queryProb]

theorem RandomizedQueryTree.expectedQueries_nonneg (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) : 0 ≤ P.expectedQueries ν :=
  Finset.sum_nonneg fun t _ => mul_nonneg (P.weights_nonneg t) (t.expectedQueries_nonneg ν)

@[simp] theorem RandomizedQueryTree.expectedQueries_single (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) :
    RandomizedQueryTree.expectedQueries (StdSimplex.single t) ν = t.expectedQueries ν := by
  simp [RandomizedQueryTree.expectedQueries]

@[simp] theorem RandomizedQueryTree.distError_single (d : Z → Z → ℝ) (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    RandomizedQueryTree.distError d (StdSimplex.single t) ν f = t.distError d ν f := by
  simp [RandomizedQueryTree.distError]

@[simp] theorem RandomizedQueryTree.distributionalError_single (t : QueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    RandomizedQueryTree.distributionalError (StdSimplex.single t) ν f =
      t.distributionalError ν f := by
  simp [RandomizedQueryTree.distributionalError]

theorem RandomizedQueryTree.distributionalError_nonneg (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : 0 ≤ P.distributionalError ν f :=
  Finset.sum_nonneg fun t _ => mul_nonneg (P.weights_nonneg t) (t.distributionalError_nonneg ν f)

theorem RandomizedQueryTree.distributionalError_eq_zero_iff (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.distributionalError ν f = 0 ↔ ∀ t ∈ P.weights.support, t.distributionalError ν f = 0 := by
  rw [RandomizedQueryTree.distributionalError, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (P.weights_nonneg t) (t.distributionalError_nonneg ν f)]
  refine forall₂_congr fun t ht => ?_
  rw [mul_eq_zero, or_iff_right (Finsupp.mem_support_iff.mp ht)]

/-- For every randomized query algorithm `P`, `∑ i, δᵢ(P) ≤ E[queries(P)]`. -/
theorem RandomizedQueryTree.sum_queryProb_le_expectedQueries (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) : ∑ i, P.queryProb ν i ≤ P.expectedQueries ν := by
  simp only [RandomizedQueryTree.queryProb, RandomizedQueryTree.expectedQueries, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (t.sum_queryProb_le_expectedQueries ν) (P.weights_nonneg t)

/-- If every tree in the support of `P` is read-once, then `∑ i, δᵢ(P) = E[queries(P)]`. -/
theorem RandomizedQueryTree.sum_queryProb_eq_expectedQueries (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (h : ∀ t ∈ P.weights.support, t.IsReadOnce) :
    ∑ i, P.queryProb ν i = P.expectedQueries ν := by
  simp only [RandomizedQueryTree.queryProb, RandomizedQueryTree.expectedQueries, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.mul_sum, (h t ht).sum_queryProb_eq_expectedQueries ν]

theorem RandomizedQueryTree.distributionalError_prune (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    P.prune.distributionalError ν f = P.distributionalError ν f := by
  classical
  rw [RandomizedQueryTree.prune, RandomizedQueryTree.distributionalError, sum_map_mul_score]
  refine Finset.sum_congr rfl fun t _ => congrArg (P.weights t * ·) ?_
  simp [QueryTree.distributionalError, QueryTree.distError]

theorem RandomizedQueryTree.expectedQueries_prune_le (P : RandomizedQueryTree ι α Z)
    (ν : PMF (∀ i, α i)) : P.prune.expectedQueries ν ≤ P.expectedQueries ν := by
  rw [RandomizedQueryTree.prune, RandomizedQueryTree.expectedQueries, sum_map_mul_score,
    RandomizedQueryTree.expectedQueries]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (P.weights_nonneg t)
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (t.cost_prune_empty_le x)) ENNReal.toReal_nonneg

/-- Bridge: `ofRandomizedDecisionTree` preserves distributional expected query cost. -/
theorem RandomizedQueryTree.expectedQueries_ofRandomizedDecisionTree
    (P : Cslib.RandomizedDecisionTree ι Z) (ν : PMF (ι → Bool)) :
    (ofRandomizedDecisionTree P).expectedQueries ν =
      P.weights.sum fun t w => w * ∑ x, (ν x).toReal * (t.cost x : ℝ) := by
  rw [ofRandomizedDecisionTree, RandomizedQueryTree.expectedQueries, sum_map_mul_score]
  simp only [QueryTree.expectedQueries, QueryTree.cost_ofDecisionTree]

/-- Bridge: `ofRandomizedDecisionTree` preserves distributional error probability. -/
theorem RandomizedQueryTree.distributionalError_ofRandomizedDecisionTree
    (P : Cslib.RandomizedDecisionTree ι Z) (ν : PMF (ι → Bool)) (f : (ι → Bool) → Z) :
    (ofRandomizedDecisionTree P).distributionalError ν f =
      P.weights.sum fun t w => w * t.distributionalError (toStdSimplex ν) f := by
  classical
  rw [ofRandomizedDecisionTree, RandomizedQueryTree.distributionalError, sum_map_mul_score]
  refine Finset.sum_congr rfl fun t _ => congrArg (P.weights t * ·) ?_
  rw [QueryTree.distributionalError, QueryTree.distError,
    Cslib.DecisionTree.distributionalError_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp only [QueryTree.eval_ofDecisionTree, weights_toStdSimplex]

/-! ### Basic API for `distExpectedQueryComplexity` -/

private theorem distExpectedQueryComplexity_bddBelow (ν : PMF (∀ i, α i)) (ε : ℝ)
    (f : (∀ i, α i) → Z) :
    BddBelow {k : ℝ | ∃ P : RandomizedQueryTree ι α Z,
      P.distributionalError ν f ≤ ε ∧ P.expectedQueries ν ≤ k} :=
  ⟨0, fun _ ⟨P, _, hP⟩ => (P.expectedQueries_nonneg ν).trans hP⟩

private theorem distExpectedQueryComplexity_nonempty (ν : PMF (∀ i, α i)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (∀ i, α i) → Z) :
    {k : ℝ | ∃ P : RandomizedQueryTree ι α Z,
      P.distributionalError ν f ≤ ε ∧ P.expectedQueries ν ≤ k}.Nonempty := by
  obtain ⟨x₀, -⟩ := ν.support_nonempty
  have : ∀ i, Nonempty (α i) := fun i => ⟨x₀ i⟩
  obtain ⟨t, hteval, htcost⟩ := QueryTree.exists_eval_eq (α := α) f
  refine ⟨(Fintype.card ι : ℝ), StdSimplex.single t, ?_, ?_⟩
  · rw [RandomizedQueryTree.distributionalError_single,
      QueryTree.distributionalError_eq_zero_of_eval_eq hteval ν]
    exact hε
  · rw [RandomizedQueryTree.expectedQueries_single]
    exact sum_mul_le ν _ _ fun x => Nat.cast_le.mpr (htcost x)

/-- Any algorithm with distributional error at most `ε` upper-bounds `D_ε^ν(f)` by its expected
queries. -/
theorem distExpectedQueryComplexity_le {ν : PMF (∀ i, α i)} {ε : ℝ} {f : (∀ i, α i) → Z}
    {P : RandomizedQueryTree ι α Z} (hP : P.distributionalError ν f ≤ ε) :
    distExpectedQueryComplexity ν ε f ≤ P.expectedQueries ν :=
  csInf_le (distExpectedQueryComplexity_bddBelow ν ε f) ⟨P, hP, le_rfl⟩

/-- A lower bound valid for every randomized algorithm with distributional error at most `ε`
lower-bounds `D_ε^ν(f)`. -/
theorem le_distExpectedQueryComplexity {ν : PMF (∀ i, α i)} {ε c : ℝ} (hε : 0 ≤ ε)
    {f : (∀ i, α i) → Z}
    (hc : ∀ P : RandomizedQueryTree ι α Z, P.distributionalError ν f ≤ ε →
      c ≤ P.expectedQueries ν) :
    c ≤ distExpectedQueryComplexity ν ε f :=
  le_csInf (distExpectedQueryComplexity_nonempty ν hε f) fun _ ⟨P, hP, hk⟩ =>
    (hc P hP).trans hk

/-- `D_ε^ν(f)` is nonnegative for `ε ≥ 0`. -/
theorem distExpectedQueryComplexity_nonneg (ν : PMF (∀ i, α i)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (∀ i, α i) → Z) : 0 ≤ distExpectedQueryComplexity ν ε f :=
  le_distExpectedQueryComplexity hε fun P _ => P.expectedQueries_nonneg ν

/-- `D_ε^ν(f)` is antitone in the error threshold `ε`. -/
theorem distExpectedQueryComplexity_antitone (ν : PMF (∀ i, α i)) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h12 : ε₁ ≤ ε₂) (f : (∀ i, α i) → Z) :
    distExpectedQueryComplexity ν ε₂ f ≤ distExpectedQueryComplexity ν ε₁ f :=
  le_distExpectedQueryComplexity hε₁ fun _ hP =>
    distExpectedQueryComplexity_le (hP.trans h12)

/-- `D_ε^ν(f)` is at most the number of coordinates for `ε ≥ 0`. -/
theorem distExpectedQueryComplexity_le_card (ν : PMF (∀ i, α i)) {ε : ℝ} (hε : 0 ≤ ε)
    (f : (∀ i, α i) → Z) : distExpectedQueryComplexity ν ε f ≤ Fintype.card ι := by
  obtain ⟨x₀, -⟩ := ν.support_nonempty
  have : ∀ i, Nonempty (α i) := fun i => ⟨x₀ i⟩
  obtain ⟨t, hteval, htcost⟩ := QueryTree.exists_eval_eq (α := α) f
  have hP : RandomizedQueryTree.distributionalError (StdSimplex.single t) ν f ≤ ε := by
    rw [RandomizedQueryTree.distributionalError_single,
      QueryTree.distributionalError_eq_zero_of_eval_eq hteval ν]
    exact hε
  refine (distExpectedQueryComplexity_le hP).trans ?_
  rw [RandomizedQueryTree.expectedQueries_single]
  exact sum_mul_le ν _ _ fun x => Nat.cast_le.mpr (htcost x)

/-! ### Definition 1.1 (Influence), maximum influence, `f_max`, and metric influence -/

/-- The general `d`-influence of coordinate `i` on `f` under product distribution `pi p`:
`E[d(f(X), f(X^i))]`, where `X ~ pi p` and `X^i` resamples coordinate `i` from `p i`. -/
noncomputable def distInfluence (d : Z → Z → ℝ) (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z)
    (i : ι) : ℝ :=
  ∑ x, (pi p x).toReal * ∑ y, (p i y).toReal * d (f x) (f (Function.update x i y))

/-- **Definition 1.1 (Influence)**: `inf_i(f, p) = Pr[f(X) ≠ f(X^i)]`, where `X ~ pi p` and
`X^i` replaces `X_i` by an independent draw `Y_i ~ p i`. -/
noncomputable def influence (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) : ℝ := by
  classical
  exact distInfluence (fun u v => if u = v then 0 else 1) p f i

/-- **Definition 1.1 (Maximum influence)**: `inf_max(f, p) = max_i inf_i(f, p)` (and `0` on an
empty coordinate set). -/
noncomputable def maxInfluence (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h (influence p f)
  else
    0

/-- **Remark 1.5(2) (Metric influence)**: `inf_i^d(f, p) = E[d(f(X), f(X^i))]` for a
pseudometric space `Z`. -/
noncomputable def metricInfluence [PseudoMetricSpace Z] (p : ∀ i, PMF (α i))
    (f : (∀ i, α i) → Z) (i : ι) : ℝ :=
  distInfluence dist p f i

/-- Point-mass probability `Pr_{X ~ ν}[f(X) = z]`. -/
noncomputable def outputProb (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) : ℝ := by
  classical
  exact ∑ x, (ν x).toReal * if f x = z then 1 else 0

/-- Maximum output probability `f_max = max_{z ∈ Z} Pr_{X ~ ν}[f(X) = z]`. Since the input domain
is finite and nonempty (inhabited by `ν.support`), this maximum is always attained over the finite
image `Finset.univ.image f`, without requiring `[Fintype Z]`. -/
noncomputable def fMax (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : ℝ := by
  classical
  exact (Finset.univ.image f).sup'
    (by
      obtain ⟨x₀, -⟩ := ν.support_nonempty
      exact ⟨f x₀, Finset.mem_image_of_mem f (Finset.mem_univ x₀)⟩)
    (outputProb ν f)

theorem distInfluence_eq_sum (d : Z → Z → ℝ) (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    distInfluence d p f i =
      ∑ x, (pi p x).toReal * ∑ y, (p i y).toReal * d (f x) (f (Function.update x i y)) := by
  unfold distInfluence; rfl

theorem influence_eq_distInfluence [DecidableEq Z] (p : ∀ i, PMF (α i))
    (f : (∀ i, α i) → Z) (i : ι) :
    influence p f i = distInfluence (fun u v => if u = v then 0 else 1) p f i := by
  classical
  simp only [influence, distInfluence]
  refine Finset.sum_congr rfl fun x _ => congrArg ((pi p x).toReal * ·) ?_
  refine Finset.sum_congr rfl fun y _ => congrArg ((p i y).toReal * ·) ?_
  by_cases h : f x = f (Function.update x i y) <;> simp [h]

theorem influence_eq_sum [DecidableEq Z] (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    influence p f i =
      ∑ x, (pi p x).toReal *
        ∑ y, (p i y).toReal * if f x = f (Function.update x i y) then 0 else 1 :=
  (influence_eq_distInfluence p f i).trans (distInfluence_eq_sum _ p f i)

theorem metricInfluence_eq_distInfluence [PseudoMetricSpace Z] (p : ∀ i, PMF (α i))
    (f : (∀ i, α i) → Z) (i : ι) :
    metricInfluence p f i = distInfluence dist p f i := by
  unfold metricInfluence; rfl

theorem outputProb_eq_sum [DecidableEq Z] (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) :
    outputProb ν f z = ∑ x, (ν x).toReal * if f x = z then 1 else 0 := by
  classical
  simp only [outputProb]
  refine Finset.sum_congr rfl fun x _ => congrArg ((ν x).toReal * ·) ?_
  by_cases h : f x = z <;> simp [h]

/-- For a Boolean function, the probabilities of `false` and `true` sum to `1`. -/
theorem outputProb_false_add_outputProb_true (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Bool) :
    outputProb ν f false + outputProb ν f true = 1 := by
  simp only [outputProb_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  have hpt (x : ∀ i, α i) :
      ((if f x = false then (1 : ℝ) else 0) + if f x = true then 1 else 0) = 1 := by
    cases f x <;> norm_num
  simp_rw [hpt, mul_one, sum_toReal]

theorem influence_nonneg (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    0 ≤ influence p f i := by
  classical
  unfold influence distInfluence
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num)

theorem influence_le_one (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    influence p f i ≤ 1 := by
  classical
  unfold influence distInfluence
  refine sum_mul_le (pi p) _ 1 fun x => ?_
  exact sum_mul_le (p i) _ 1 fun y => by dsimp only; split_ifs <;> norm_num

theorem maxInfluence_nonneg (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) :
    0 ≤ maxInfluence p f := by
  unfold maxInfluence
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (influence_nonneg p f i).trans (Finset.le_sup' (influence p f) hi)
  · exact le_rfl

theorem influence_le_maxInfluence (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    influence p f i ≤ maxInfluence p f := by
  unfold maxInfluence
  have h : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dite_eq_left h]
  exact Finset.le_sup' (influence p f) (Finset.mem_univ i)

theorem maxInfluence_le {p : ∀ i, PMF (α i)} {f : (∀ i, α i) → Z} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, influence p f i ≤ c) : maxInfluence p f ≤ c := by
  unfold maxInfluence
  split_ifs with hne
  · exact Finset.sup'_le hne _ fun i _ => h i
  · exact hc

theorem exists_influence_eq_maxInfluence [Nonempty ι] (p : ∀ i, PMF (α i))
    (f : (∀ i, α i) → Z) : ∃ i, influence p f i = maxInfluence p f := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne (influence p f)
  refine ⟨i, ?_⟩
  unfold maxInfluence
  rw [dite_eq_left hne, hi]

theorem outputProb_nonneg (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) :
    0 ≤ outputProb ν f z := by
  classical
  unfold outputProb
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem outputProb_le_fMax (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) (z : Z) :
    outputProb ν f z ≤ fMax ν f := by
  classical
  by_cases hz : z ∈ Finset.univ.image f
  · exact Finset.le_sup' (outputProb ν f) hz
  · have hzero : outputProb ν f z = 0 := by
      unfold outputProb
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : f x ≠ z := fun h => hz (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ x))
      simp [hne]
    rw [hzero]
    obtain ⟨x₀, -⟩ := ν.support_nonempty
    exact (outputProb_nonneg ν f (f x₀)).trans
      (Finset.le_sup' (outputProb ν f) (Finset.mem_image_of_mem f (Finset.mem_univ x₀)))

theorem exists_outputProb_eq_fMax (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    ∃ z : Z, outputProb ν f z = fMax ν f := by
  classical
  have hne : (Finset.univ.image f).Nonempty := by
    obtain ⟨x₀, -⟩ := ν.support_nonempty
    exact ⟨f x₀, Finset.mem_image_of_mem f (Finset.mem_univ x₀)⟩
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup' hne (outputProb ν f)
  exact ⟨z, hz.symm⟩

theorem fMax_le {ν : PMF (∀ i, α i)} {f : (∀ i, α i) → Z} {c : ℝ}
    (h : ∀ z, outputProb ν f z ≤ c) : fMax ν f ≤ c := by
  obtain ⟨z, hz⟩ := exists_outputProb_eq_fMax ν f
  exact hz ▸ h z

theorem fMax_le_one (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) : fMax ν f ≤ 1 :=
  fMax_le fun z => by
    classical
    unfold outputProb
    exact sum_mul_le ν _ 1 fun _ => by split_ifs <;> norm_num

/-- For any constant output `z`, the error of `leaf z` is `1 - Pr[f(X) = z]`. -/
theorem QueryTree.distributionalError_leaf (z : Z) (ν : PMF (∀ i, α i)) (f : (∀ i, α i) → Z) :
    (QueryTree.leaf z : QueryTree ι α Z).distributionalError ν f = 1 - outputProb ν f z := by
  classical
  simp only [QueryTree.distributionalError, QueryTree.distError, outputProb]
  have hpt (x : ∀ i, α i) :
      (ν x).toReal * (if (QueryTree.leaf z : QueryTree ι α Z).eval x = f x then (0 : ℝ) else 1) =
        (ν x).toReal - (ν x).toReal * (if f x = z then 1 else 0) := by
    change (ν x).toReal * (if z = f x then (0 : ℝ) else 1) = _
    by_cases h : f x = z
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hpt, Finset.sum_sub_distrib, sum_toReal]

/-- Probability-measure characterization of Definition 1.1: `influence p f i` equals
`Pr_{X ~ pi p, Y_i ~ p i}[f(X) ≠ f(X^i)]` under the coupled `PMF` `(X, X^i)`. -/
theorem influence_eq_toOuterMeasure (p : ∀ i, PMF (α i)) (f : (∀ i, α i) → Z) (i : ι) :
    influence p f i =
      (((pi p).bind fun x => (p i).map fun y => (x, Function.update x i y)).toOuterMeasure
        {xy | f xy.1 ≠ f xy.2}).toReal := by
  classical
  rw [influence, distInfluence, toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
  refine Finset.sum_congr rfl fun x _ => congrArg ((pi p x).toReal * ·) ?_
  rw [sum_map_mul]
  refine Finset.sum_congr rfl fun y _ => congrArg ((p i y).toReal * ·) ?_
  by_cases h : f x = f (Function.update x i y) <;> simp [h]

/-- On the uniform distribution over Boolean inputs, Definition 1.1 is exactly half of the
standard Boolean influence `Cslib.BitString.influence` (Section 1). -/
theorem influence_uniformBool_eq_half_cslib (f : (ι → Bool) → Bool) (i : ι) :
    influence (fun _ => uniformOfFintype Bool) f i =
      (1 / 2 : ℝ) * Cslib.BitString.influence i (fun x => Cslib.BitString.signVal (f x)) := by
  classical
  rw [Cslib.BitString.influence_signVal, influence, distInfluence, pi_uniformOfFintype,
    Fintype.expect_eq_sum_div_card]
  have hinner (x : ι → Bool) :
      (∑ y : Bool, ((uniformOfFintype Bool) y).toReal *
          if f x = f (Function.update x i y) then (0 : ℝ) else 1) =
        (1 / 2 : ℝ) * if f (Function.update x i (!x i)) = f x then 0 else 1 := by
    rw [Fintype.sum_bool]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    cases hx : x i
    · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
      simp [hupd, eq_comm, one_div]
    · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
      simp [hupd, eq_comm, one_div]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hx' : (∑ y : Bool, ((uniformOfFintype Bool) y).toReal *
      (fun u v => @ite _ (u = v) (Classical.propDecidable _) (0 : ℝ) 1)
        (f x) (f (Function.update x i y))) =
      (1 / 2 : ℝ) * if f (Function.update x i (!x i)) = f x then 0 else 1 := by
    convert hinner x
  rw [hx']
  ring

/-! ### Query elimination operator (Section 2) -/

/-- **Query elimination (Section 2)**: given a deterministic query tree `t`, if `t` is `node i
branch`, do not query `i`; instead sample `Y_i ~ p i` and run `(branch Y_i).restrictCoord i Y_i`.
If `t` is a leaf, keep it unchanged. -/
noncomputable def eliminateFirstQuery (p : ∀ i, PMF (α i)) (t : QueryTree ι α Z) :
    RandomizedQueryTree ι α Z :=
  match t with
  | .leaf z => StdSimplex.single (.leaf z)
  | .node i branch =>
    (toStdSimplex (p i)).map fun y => (branch y).restrictCoord i y

omit [Fintype ι] in
/-- For `t = node i branch`, every tree in the support of `eliminateFirstQuery p t` has depth
strictly less than `t.depth`. -/
theorem depth_lt_of_mem_support_eliminateFirstQuery (p : ∀ j, PMF (α j))
    (i : ι) (branch : α i → QueryTree ι α Z) {s : QueryTree ι α Z}
    (hs : s ∈ (eliminateFirstQuery p (.node i branch)).weights.support) :
    s.depth < (QueryTree.node i branch).depth := by
  obtain ⟨y, -, rfl⟩ := StdSimplex.exists_of_mem_support_map hs
  exact ((branch y).depth_restrictCoord_le i y).trans_lt (QueryTree.depth_branch_lt i branch y)

/-- Expected `d`-loss of `eliminateFirstQuery p (node i branch)` as an average over `Y_i ~ p i`. -/
theorem distError_eliminateFirstQuery_node (d : Z → Z → ℝ) (p : ∀ j, PMF (α j))
    (i : ι) (branch : α i → QueryTree ι α Z) (f : (∀ j, α j) → Z) :
    (eliminateFirstQuery p (.node i branch)).distError d (pi p) f =
      ∑ x, (pi p x).toReal *
        ∑ y, (p i y).toReal * d ((QueryTree.node i branch).eval (Function.update x i y)) (f x) := by
  rw [eliminateFirstQuery, RandomizedQueryTree.distError, sum_map_mul_score,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp only [weights_toStdSimplex, QueryTree.distError, QueryTree.eval_restrictCoord,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [QueryTree.eval_node, Function.update_self]
  ring

/-- `eliminateFirstQuery p (node i branch)` never queries coordinate `i`. -/
theorem queryProb_eliminateFirstQuery_self (p : ∀ j, PMF (α j))
    (i : ι) (branch : α i → QueryTree ι α Z) :
    (eliminateFirstQuery p (.node i branch)).queryProb (pi p) i = 0 := by
  rw [eliminateFirstQuery, RandomizedQueryTree.queryProb, sum_map_mul_score,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp only [QueryTree.queryProb_restrictCoord_self, mul_zero, Finset.sum_const_zero]

/-- For every coordinate `j ≠ i`, `eliminateFirstQuery p (node i branch)` queries `j` with the
exact same probability under `pi p` as `node i branch` (since `X^i` has the same law as `X`). -/
theorem queryProb_eliminateFirstQuery_of_ne (p : ∀ k, PMF (α k))
    {i j : ι} (hji : j ≠ i) (branch : α i → QueryTree ι α Z) :
    (eliminateFirstQuery p (.node i branch)).queryProb (pi p) j =
      (QueryTree.node i branch).queryProb (pi p) j := by
  rw [eliminateFirstQuery, RandomizedQueryTree.queryProb, sum_map_mul_score,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simp only [weights_toStdSimplex, QueryTree.queryProb, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  rw [sum_pi_mul_update p i
    (fun x => if j ∈ (QueryTree.node i branch).queries x then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hmem : j ∈ ((branch y).restrictCoord i y).queries x ↔
      j ∈ (QueryTree.node i branch).queries (Function.update x i y) := by
    rw [QueryTree.mem_queries_restrictCoord_of_ne (branch y) hji y x]
    simp [QueryTree.queries_node, Function.update_self, hji]
  rw [if_congr hmem rfl rfl]
  ring

/-- Averaging the coordinate-`j` query probability of `(branch a).restrictCoord i a` over `a ~ p i`
recovers `(node i branch).queryProb (pi p) j` whenever `j ≠ i`. -/
theorem sum_queryProb_restrictCoord_of_ne (p : ∀ k, PMF (α k))
    {i j : ι} (hji : j ≠ i) (branch : α i → QueryTree ι α Z) :
    ∑ a, (p i a).toReal * ((branch a).restrictCoord i a).queryProb (pi p) j =
      (QueryTree.node i branch).queryProb (pi p) j := by
  have h := queryProb_eliminateFirstQuery_of_ne p hji branch
  rw [eliminateFirstQuery, RandomizedQueryTree.queryProb, sum_map_mul_score,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _] at h
  simpa only [weights_toStdSimplex] using h

end DistributionalQuantities

end Papers.toc_v007a010
