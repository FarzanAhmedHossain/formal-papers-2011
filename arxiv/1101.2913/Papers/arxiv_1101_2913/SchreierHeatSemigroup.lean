module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punyashloka Biswal, "Hypercontractivity and
   its applications", arXiv:1101.2913, https://arxiv.org/abs/1101.2913. Original paper copyright
   (c) 2011 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.LpNorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.ContinuousMap.Defs
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1101_2913.CubeFoundations

/-!
# Heat Semigroup and Gross Hypercontractivity on Finite Schreier Graphs

This module builds the continuous-time symmetric heat semigroup `H_t = exp(-t L)` on finite
Schreier graphs `Sch(G, U, X)` for Section 3.2 (Theorem 7, O'Donnell–Wimmer, `main.tex:395–419`)
of Punyashloka Biswal, *"Hypercontractivity and its applications"* (`arXiv:1101.2913`).

## Main definitions

* `schreierInner`, `schreierVar`, `schreierEnt`, `schreierDeriv`, `schreierInfluence`,
  `schreierDirichlet`, `SatisfiesSchreierLSI`, `IsUnionOfConjugacyClasses`: uniform inner product,
  variance, entropy, edge derivatives, influences, Dirichlet form, log-Sobolev inequality, and
  conjugacy-invariance predicate on `Sch(G, U, X)`.
* `schreierHeatOp`: the continuous-time heat semigroup `H_t = exp(-t L)` acting on `X → ℝ`.

## Main results

* `schreierDeriv_schreierHeatOp`: when `U` is a union of conjugacy classes, edge derivatives `D_u`
  commute with `H_t` (`main.tex:396`).
* `schreier_lsi_implies_poincare`, `schreier_lsi_const_le_one`, `schreierHeatOp_L2_decay`:
  Poincaré bound, `α ≤ 1` cap on nontrivial graphs, and exponential `L²` decay on mean-zero
  functions.
* `schreierHeatOp_hypercontractive`: Gross's hypercontractivity inequality
  `‖H_t f‖_{1 + (p - 1) exp(4 α t)} ≤ ‖f‖_p` for `t ≥ 0`, `p > 1`.
-/

public section

namespace Papers.arxiv_1101_2913

open Finset Cslib
open scoped BigOperators

section SchreierDefs

variable {G X : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X]

/-- Uniform inner product on a finite set `X`: `⟨f, g⟩ = 𝔼_x f(x) g(x)`. -/
@[expose] noncomputable def schreierInner (f g : X → ℝ) : ℝ :=
  𝔼 x : X, f x * g x

/-- Variance of a real function on a finite set `X`. -/
@[expose] noncomputable def schreierVar (f : X → ℝ) : ℝ :=
  𝔼 x : X, (f x - 𝔼 y : X, f y) ^ 2

/-- Entropy of a real function on a finite set `X`:
`Ent(f) = 𝔼[f log f] - (𝔼 f) log(𝔼 f)`. -/
@[expose] noncomputable def schreierEnt (f : X → ℝ) : ℝ :=
  (𝔼 x : X, f x * Real.log (f x)) - (𝔼 x : X, f x) * Real.log (𝔼 x : X, f x)

/-- Edge derivative along generator `u : G`: `D_u f(x) = (f(x) - f(u • x)) / 2`. -/
@[expose] noncomputable def schreierDeriv (u : G) (f : X → ℝ) (x : X) : ℝ :=
  (f x - f (u • x)) / 2

/-- Influence of generator `u : G` on `f : X → ℝ`: `Inf_u(f) = 𝔼_x (D_u f(x)) ^ 2`.
For `±1`-valued functions, this equals `Pr_x[f(x) ≠ f(u • x)]`. -/
@[expose] noncomputable def schreierInfluence (u : G) (f : X → ℝ) : ℝ :=
  𝔼 x : X, schreierDeriv u f x ^ 2

/-- Dirichlet form of the Schreier graph `Sch(G, U, X)`:
`𝔻(f, g) = (1 / 2) 𝔼_{u ∈ U} 𝔼_{x ∈ X} (f(x) - f(u • x)) (g(x) - g(u • x))`. -/
@[expose] noncomputable def schreierDirichlet (U : Finset G) (f g : X → ℝ) : ℝ :=
  𝔼 u ∈ U, 𝔼 x : X, (f x - f (u • x)) * (g x - g (u • x)) / 2

/-- Log-Sobolev inequality with constant `α` for the Schreier graph `Sch(G, U, X)`:
`α * Ent(f ^ 2) ≤ 𝔻(f, f)` for every `f : X → ℝ`. -/
@[expose] def SatisfiesSchreierLSI (U : Finset G) (α : ℝ) : Prop :=
  ∀ f : X → ℝ, α * schreierEnt (fun x ↦ f x ^ 2) ≤ schreierDirichlet U f f

/-- Conjugacy-invariance predicate on a generator set `U : Finset G`: `U` is a union of conjugacy
classes of `G`. -/
@[expose] def IsUnionOfConjugacyClasses (U : Finset G) : Prop :=
  ∀ (g : G), ∀ u ∈ U, g * u * g⁻¹ ∈ U

omit [Nonempty X] in
/-- Characterization of `schreierVar` as expected squared deviation from the mean. -/
public theorem schreierVar_eq_expect_sub_sq (f : X → ℝ) :
    schreierVar f = 𝔼 x : X, (f x - 𝔼 y : X, f y) ^ 2 :=
  rfl

omit [Nonempty X] in
/-- Characterization of `schreierEnt` in terms of uniform expectations. -/
public theorem schreierEnt_eq_expect_mul_log (f : X → ℝ) :
    schreierEnt f =
      (𝔼 x : X, f x * Real.log (f x)) - (𝔼 x : X, f x) * Real.log (𝔼 x : X, f x) :=
  rfl

omit [Fintype X] [Nonempty X] in
/-- Pointwise evaluation of the Schreier edge derivative `D_u f(x)`. -/
public theorem schreierDeriv_eq_sub_div_two (u : G) (f : X → ℝ) (x : X) :
    schreierDeriv u f x = (f x - f (u • x)) / 2 :=
  rfl

omit [Nonempty X] in
/-- Characterization of `schreierInfluence` as the expected squared edge derivative. -/
public theorem schreierInfluence_eq_expect_deriv_sq (u : G) (f : X → ℝ) :
    schreierInfluence u f = 𝔼 x : X, schreierDeriv u f x ^ 2 :=
  rfl

omit [Nonempty X] in
/-- Characterization of `schreierDirichlet` as the average squared edge difference over `U`. -/
public theorem schreierDirichlet_eq_expect_sub (U : Finset G) (f g : X → ℝ) :
    schreierDirichlet U f g = 𝔼 u ∈ U, 𝔼 x : X, (f x - f (u • x)) * (g x - g (u • x)) / 2 :=
  rfl

end SchreierDefs

section SchreierHeatSemigroup

variable {G X : Type*} [Group G] [Fintype X] [Nonempty X] [MulAction G X]

/-- Action of a group element `g : G` on functions `X → ℝ` as a continuous linear map. -/
private noncomputable def shiftCLM (g : G) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.mk
    { toFun := fun f x ↦ f (g • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (continuous_pi fun x ↦ continuous_apply (g • x))

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Symmetrized Markov transition operator `P` of `Sch(G, U, X)`:
`(P f)(x) = 𝔼_{u ∈ U} (f(u • x) + f(u⁻¹ • x)) / 2`. -/
private noncomputable def markovCLM (U : Finset G) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.mk
    { toFun := fun f x ↦ 𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2
      map_add' := fun f g ↦ by
        ext x
        have hpt (u : G) :
            ((f + g) (u • x) + (f + g) (u⁻¹ • x)) / 2 =
              (f (u • x) + f (u⁻¹ • x)) / 2 + (g (u • x) + g (u⁻¹ • x)) / 2 := by
          simp only [Pi.add_apply]; ring
        change (𝔼 u ∈ U, ((f + g) (u • x) + (f + g) (u⁻¹ • x)) / 2) =
          (𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2) + 𝔼 u ∈ U, (g (u • x) + g (u⁻¹ • x)) / 2
        simp_rw [hpt, Finset.expect_add_distrib]
      map_smul' := fun c f ↦ by
        ext x
        have hpt (u : G) :
            ((c • f) (u • x) + (c • f) (u⁻¹ • x)) / 2 =
              c * ((f (u • x) + f (u⁻¹ • x)) / 2) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        change (𝔼 u ∈ U, ((c • f) (u • x) + (c • f) (u⁻¹ • x)) / 2) =
          c * 𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2
        simp_rw [hpt, ← mul_expect] }
    (continuous_pi fun x ↦ by
      simp_rw [Finset.expect_eq_sum_div_card]
      exact (continuous_finset_sum' U fun u _ ↦
        ((continuous_apply (u • x)).add (continuous_apply (u⁻¹ • x))).div_const 2).div_const _)

/-- Symmetrized Laplacian `L = I - P` of `Sch(G, U, X)`. -/
private noncomputable def laplacianCLM (U : Finset G) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.id ℝ (X → ℝ) - markovCLM U

/-- Heat semigroup `H_t = exp(-t L)` as a continuous linear operator on `X → ℝ`. -/
private noncomputable def heatCLM (U : Finset G) (t : ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  NormedSpace.exp ((-t) • laplacianCLM (X := X) U)

omit [Nonempty X] in
/-- Continuous-time symmetric heat semigroup `H_t = exp(-t L)` on `Sch(G, U, X)`. -/
public noncomputable def schreierHeatOp (U : Finset G) (t : ℝ) (f : X → ℝ) : X → ℝ :=
  heatCLM U t f

private theorem exp_add_of_commute_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {x y : A} (h : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

omit [Nonempty X] in
/-- Translation invariance of the uniform expectation on `X` under the `G`-action. -/
private theorem expect_smul_eq (g : G) (f : X → ℝ) :
    (𝔼 x : X, f (g • x)) = 𝔼 x : X, f x :=
  Fintype.expect_equiv (MulAction.toPerm g) (fun x ↦ f (g • x)) f (fun _ ↦ rfl)

omit [Nonempty X] in
/-- Every Schreier edge derivative `D_u f` has zero uniform expectation. -/
public theorem expect_schreierDeriv (u : G) (f : X → ℝ) :
    (𝔼 x : X, schreierDeriv u f x) = 0 := by
  simp only [schreierDeriv]
  rw [← Finset.expect_div, Finset.expect_sub_distrib, expect_smul_eq, sub_self, zero_div]

omit [Nonempty X] in
private theorem schreierInner_laplacian (U : Finset G) (hU : U.Nonempty) (f g : X → ℝ) :
    schreierInner g (laplacianCLM U f) = schreierDirichlet U g f := by
  have h1 : schreierInner g (laplacianCLM U f) =
      𝔼 u ∈ U, 𝔼 x : X, g x * (f x - (f (u • x) + f (u⁻¹ • x)) / 2) := by
    change (𝔼 x : X, g x * (f x - 𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2)) = _
    have hpt (x : X) :
        g x * (f x - 𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2) =
          𝔼 u ∈ U, g x * (f x - (f (u • x) + f (u⁻¹ • x)) / 2) := by
      rw [← mul_expect, Finset.expect_sub_distrib, Finset.expect_const hU]
    simp_rw [hpt]
    exact Finset.expect_comm Finset.univ U _
  rw [h1, schreierDirichlet]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  have hshift1 : (𝔼 x : X, g x * f (u⁻¹ • x)) = 𝔼 x : X, g (u • x) * f x := by
    have h := expect_smul_eq u (fun x : X ↦ g x * f (u⁻¹ • x))
    simpa only [inv_smul_smul] using h.symm
  have hshift2 : (𝔼 x : X, g (u • x) * f (u • x)) = 𝔼 x : X, g x * f x :=
    expect_smul_eq u (fun x : X ↦ g x * f x)
  have hL :
      (𝔼 x : X, g x * (f x - (f (u • x) + f (u⁻¹ • x)) / 2)) =
        (𝔼 x : X, g x * f x) - (𝔼 x : X, g x * f (u • x)) / 2 -
          (𝔼 x : X, g x * f (u⁻¹ • x)) / 2 := by
    have hpt (x : X) :
        g x * (f x - (f (u • x) + f (u⁻¹ • x)) / 2) =
          g x * f x - g x * f (u • x) / 2 - g x * f (u⁻¹ • x) / 2 := by ring
    simp_rw [hpt, Finset.expect_sub_distrib, Finset.expect_div]
  have hR :
      (𝔼 x : X, (g x - g (u • x)) * (f x - f (u • x)) / 2) =
        (𝔼 x : X, g x * f x) / 2 - (𝔼 x : X, g x * f (u • x)) / 2 -
          (𝔼 x : X, g (u • x) * f x) / 2 + (𝔼 x : X, g (u • x) * f (u • x)) / 2 := by
    have hpt (x : X) :
        (g x - g (u • x)) * (f x - f (u • x)) / 2 =
          g x * f x / 2 - g x * f (u • x) / 2 - g (u • x) * f x / 2 +
            g (u • x) * f (u • x) / 2 := by ring
    simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_div]
  rw [hL, hR, hshift1, hshift2]
  ring

omit [Nonempty X] in
private theorem schreierDirichlet_comm (U : Finset G) (f g : X → ℝ) :
    schreierDirichlet U f g = schreierDirichlet U g f := by
  simp only [schreierDirichlet, mul_comm]

omit [Nonempty X] in
/-- On `Sch(G, U, X)`, `𝔻(f, f) = 2 * 𝔼_{u ∈ U} Inf_u(f)`. -/
public theorem schreierDirichlet_self_eq_influence (U : Finset G) (f : X → ℝ) :
    schreierDirichlet U f f = 2 * 𝔼 u ∈ U, schreierInfluence u f := by
  rw [schreierDirichlet, mul_expect]
  refine Finset.expect_congr rfl fun u _ ↦ ?_
  rw [schreierInfluence, mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [schreierDeriv]
  ring

omit [Fintype X] [Nonempty X] in
private theorem markovCLM_nonneg {U : Finset G} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ markovCLM U f x := by
  change 0 ≤ 𝔼 u ∈ U, (f (u • x) + f (u⁻¹ • x)) / 2
  exact Finset.expect_nonneg fun u _ ↦ by linarith [hf (u • x), hf (u⁻¹ • x)]

omit [Fintype X] [Nonempty X] in
private theorem markovCLM_pow_nonneg {U : Finset G} (k : ℕ) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : X) : 0 ≤ ((markovCLM (X := X) U) ^ k) f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact markovCLM_nonneg (fun y ↦ ih y) x

omit [Nonempty X] in
private theorem heatCLM_eq_exp_mul (U : Finset G) (t : ℝ) :
    heatCLM (X := X) U t =
      Real.exp (-t) • NormedSpace.exp (t • markovCLM (X := X) U) := by
  rw [heatCLM, laplacianCLM, smul_sub]
  have hrew :
      (-t) • ContinuousLinearMap.id ℝ (X → ℝ) - (-t) • markovCLM (X := X) U =
        (-t) • (1 : (X → ℝ) →L[ℝ] (X → ℝ)) + t • markovCLM (X := X) U := by
    rw [sub_eq_add_neg, ← neg_smul, neg_neg]
    rfl
  rw [hrew, exp_add_of_commute_real]
  · have hscalar : NormedSpace.exp ((-t) • (1 : (X → ℝ) →L[ℝ] (X → ℝ))) =
        Real.exp (-t) • (1 : (X → ℝ) →L[ℝ] (X → ℝ)) := by
      have halg : (-t) • (1 : (X → ℝ) →L[ℝ] (X → ℝ)) =
          algebraMap ℝ ((X → ℝ) →L[ℝ] (X → ℝ)) (-t) :=
        (Algebra.algebraMap_eq_smul_one (-t)).symm
      rw [halg, ← NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (-t),
        ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]
    rw [hscalar, smul_mul_assoc, one_mul]
  · exact (Commute.one_left _).smul_left (-t) |>.smul_right t

omit [Nonempty X] in
private theorem heatCLM_pos {U : Finset G} {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : ∀ x, 0 < f x) (x : X) : 0 < heatCLM U t f x := by
  rw [heatCLM_eq_exp_mul, smul_apply, Pi.smul_apply, smul_eq_mul]
  refine mul_pos (Real.exp_pos (-t)) ?_
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • markovCLM (X := X) U) ^ k))
      (NormedSpace.exp (t • markovCLM (X := X) U)) :=
    NormedSpace.exp_series_hasSum_exp' (t • markovCLM (X := X) U)
  let ev : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (X → ℝ) f)
  have hsum_x :
      HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * t ^ k * ((markovCLM (X := X) U) ^ k) f x)
        (NormedSpace.exp (t • markovCLM (X := X) U) f x) := by
    have h1 := hsum.map ev ev.continuous
    refine h1.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
      smul_apply, Pi.smul_apply, smul_eq_mul, smul_pow]
    ring
  have h0 : 0 < ((0 : ℕ).factorial : ℝ)⁻¹ * t ^ 0 * ((markovCLM (X := X) U) ^ 0) f x := by
    simpa using hf x
  have hge : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ)⁻¹ * t ^ k * ((markovCLM (X := X) U) ^ k) f x :=
    fun k ↦ mul_nonneg (by positivity) (markovCLM_pow_nonneg k (fun y ↦ (hf y).le) x)
  have hle := hsum_x.summable.le_tsum 0 (fun k _ ↦ hge k)
  rw [hsum_x.tsum_eq] at hle
  linarith

omit [Nonempty X] in
private theorem heatCLM_nonneg {U : Finset G} {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ heatCLM U t f x := by
  rw [heatCLM_eq_exp_mul, smul_apply, Pi.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos (-t)).le ?_
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • markovCLM (X := X) U) ^ k))
      (NormedSpace.exp (t • markovCLM (X := X) U)) :=
    NormedSpace.exp_series_hasSum_exp' (t • markovCLM (X := X) U)
  let ev : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (X → ℝ) f)
  have hsum_x :
      HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * t ^ k * ((markovCLM (X := X) U) ^ k) f x)
        (NormedSpace.exp (t • markovCLM (X := X) U) f x) := by
    have h1 := hsum.map ev ev.continuous
    refine h1.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply,
      smul_apply, Pi.smul_apply, smul_eq_mul, smul_pow]
    ring
  rw [← hsum_x.tsum_eq]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (markovCLM_pow_nonneg k hf x)

omit [Nonempty X] in
private theorem abs_heatCLM_le {U : Finset G} {t : ℝ} (ht : 0 ≤ t) (f : X → ℝ) (x : X) :
    |heatCLM U t f x| ≤ heatCLM U t (fun y ↦ |f y|) x := by
  have h1 : heatCLM U t f x ≤ heatCLM U t (fun y ↦ |f y|) x := by
    have h0 := heatCLM_nonneg (U := U) ht (f := fun y ↦ |f y| - f y)
      (fun y ↦ sub_nonneg.mpr (le_abs_self _)) x
    have hlin : heatCLM U t (fun y ↦ |f y| - f y) x =
        heatCLM U t (fun y ↦ |f y|) x - heatCLM U t f x := by
      have : (fun y ↦ |f y| - f y) = (fun y ↦ |f y|) - f := rfl
      rw [this, map_sub, Pi.sub_apply]
    linarith
  have h2 : -heatCLM U t f x ≤ heatCLM U t (fun y ↦ |f y|) x := by
    have h0 := heatCLM_nonneg (U := U) ht (f := fun y ↦ |f y| + f y)
      (fun y ↦ by linarith [neg_le_abs (f y)]) x
    have hlin : heatCLM U t (fun y ↦ |f y| + f y) x =
        heatCLM U t (fun y ↦ |f y|) x + heatCLM U t f x := by
      have : (fun y ↦ |f y| + f y) = (fun y ↦ |f y|) + f := rfl
      rw [this, map_add, Pi.add_apply]
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

omit [Nonempty X] in
/-- `H_0 f = f`. -/
public theorem schreierHeatOp_zero (U : Finset G) (f : X → ℝ) :
    schreierHeatOp U 0 f = f := by
  simp [schreierHeatOp, heatCLM, NormedSpace.exp_zero]

omit [Nonempty X] in
/-- Semigroup property `H_{s + t} f = H_s (H_t f)`. -/
public theorem schreierHeatOp_add (U : Finset G) (s t : ℝ) (f : X → ℝ) :
    schreierHeatOp U (s + t) f = schreierHeatOp U s (schreierHeatOp U t f) := by
  have hcomm : Commute ((-s) • laplacianCLM (X := X) U) ((-t) • laplacianCLM (X := X) U) :=
    (Commute.refl _).smul_left (-s) |>.smul_right (-t)
  rw [schreierHeatOp, schreierHeatOp, schreierHeatOp, heatCLM, heatCLM, heatCLM,
    show -(s + t) = (-s) + (-t) by ring, add_smul,
    exp_add_of_commute_real hcomm, ContinuousLinearMap.mul_def]
  rfl

omit [Nonempty X] in
private theorem heatCLM_const (U : Finset G) (hU : U.Nonempty) (t c : ℝ) :
    heatCLM U t (fun _ : X ↦ c) = fun _ ↦ c := by
  have hL0 : laplacianCLM (X := X) U (fun _ ↦ c) = 0 := by
    ext x
    change c - (𝔼 _u ∈ U, (c + c) / 2) = 0
    have hconst : (𝔼 _u ∈ U, (c + c) / 2) = c := by
      rw [show (fun _ : G ↦ (c + c) / 2) = fun _ ↦ c by ext _; ring, Finset.expect_const hU]
    rw [hconst, sub_self]
  have hpow : ∀ k : ℕ, 0 < k → (((-t) • laplacianCLM (X := X) U) ^ k) (fun _ ↦ c) = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ m =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, hL0, smul_zero, map_zero]
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • laplacianCLM (X := X) U)
  let ev : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] (X → ℝ) := ContinuousLinearMap.apply ℝ (X → ℝ) (fun _ ↦ c)
  have hsum_c := hsum.map ev ev.continuous
  change ev (NormedSpace.exp ((-t) • laplacianCLM (X := X) U)) = fun _ ↦ c
  rw [← hsum_c.tsum_eq]
  rw [tsum_eq_single 0]
  · simp [ev]
  · intro k hk
    simp only [Function.comp_apply, ev, ContinuousLinearMap.apply_apply,
      smul_apply, hpow k (Nat.pos_of_ne_zero hk), smul_zero]

omit [Nonempty X] in
private theorem hasDerivAt_heatCLM (U : Finset G) (f : X → ℝ) (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ ↦ heatCLM U s f x) (-(laplacianCLM U (heatCLM U t f) x)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-laplacianCLM (X := X) U)))
      ((-laplacianCLM (X := X) U) * NormedSpace.exp (t • (-laplacianCLM (X := X) U))) t :=
    hasDerivAt_exp_smul_const' (-laplacianCLM (X := X) U) t
  let ev : ((X → ℝ) →L[ℝ] (X → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) x).comp (ContinuousLinearMap.apply ℝ (X → ℝ) f)
  have h2 := ev.hasFDerivAt.comp_hasDerivAt t h1
  convert h2 using 1
  · ext s
    simp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply, heatCLM, smul_neg, neg_smul]
  · simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_def,
      neg_apply, Pi.neg_apply, heatCLM, smul_neg, neg_smul]

omit [Nonempty X] in
/-- Pointwise continuity of `t ↦ H_t f x`. -/
public theorem continuous_schreierHeatOp_apply (U : Finset G) (f : X → ℝ) (x : X) :
    Continuous (fun t : ℝ ↦ schreierHeatOp U t f x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_heatCLM U f t x).continuousAt

omit [Nonempty X] in
/-- Time derivative of the `L²` energy along the Schreier heat flow:
`d/dt 𝔼_x (H_t f x) ^ 2 = -2 * 𝔻(H_t f, H_t f)`. -/
public theorem hasDerivAt_expect_schreierHeatOp_sq {U : Finset G} (hU : U.Nonempty)
    (f : X → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 𝔼 x : X, schreierHeatOp U s f x ^ 2)
      (-2 * schreierDirichlet U (schreierHeatOp U t f) (schreierHeatOp U t f)) t := by
  change HasDerivAt (fun s : ℝ ↦ 𝔼 x : X, heatCLM U s f x ^ 2)
    (-2 * schreierDirichlet U (heatCLM U t f) (heatCLM U t f)) t
  have hsum : HasDerivAt (fun s : ℝ ↦ 𝔼 x : X, heatCLM U s f x ^ 2)
      (𝔼 x : X, 2 * heatCLM U t f x * -(laplacianCLM U (heatCLM U t f) x)) t := by
    simp only [Finset.expect_eq_sum_div_card]
    refine (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const _
    convert (hasDerivAt_heatCLM U f t x).pow 2 using 1
    ring
  convert hsum using 1
  rw [← schreierInner_laplacian U hU, schreierInner, mul_expect]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  ring

omit [Nonempty X] in
/-- Key conjugacy-class commutation (`main.tex:396`): when `U` is a union of conjugacy classes,
`shiftCLM g` commutes with `laplacianCLM U` and hence with `heatCLM U t`. -/
private theorem commute_shiftCLM_heatCLM {U : Finset G} (hU_conj : IsUnionOfConjugacyClasses U)
    (g : G) (t : ℝ) :
    Commute (shiftCLM (X := X) g) (heatCLM (X := X) U t) := by
  have hcomm_P : Commute (shiftCLM (X := X) g) (markovCLM (X := X) U) := by
    ext f x
    change (𝔼 u ∈ U, (f (u • (g • x)) + f (u⁻¹ • (g • x))) / 2) =
      𝔼 u ∈ U, (f (g • (u • x)) + f (g • (u⁻¹ • x))) / 2
    refine Finset.expect_nbij (fun u ↦ g⁻¹ * u * g) ?_ ?_ ?_ ?_
    · intro u hu
      have := hU_conj g⁻¹ u hu
      simpa [inv_inv] using this
    · intro u _
      have h1 : g • (g⁻¹ * u * g) • x = u • g • x := by
        rw [smul_smul, smul_smul, show g * (g⁻¹ * u * g) = u * g by group]
      have h2 : g • (g⁻¹ * u * g)⁻¹ • x = u⁻¹ • g • x := by
        rw [smul_smul, smul_smul, show g * (g⁻¹ * u * g)⁻¹ = u⁻¹ * g by group]
      rw [h1, h2]
    · intro u₁ _ u₂ _ h
      have h1 := congr_arg (fun z ↦ g * z * g⁻¹) h
      simpa [mul_assoc] using h1
    · intro v hv
      refine ⟨g * v * g⁻¹, hU_conj g v hv, ?_⟩
      simp [mul_assoc]
  have hcomm_L : Commute (shiftCLM (X := X) g) (laplacianCLM (X := X) U) := by
    rw [laplacianCLM]
    exact (Commute.one_right _).sub_right hcomm_P
  exact (hcomm_L.smul_right (-t)).exp_right

omit [Nonempty X] in
/-- When `U` is a union of conjugacy classes, every edge derivative `D_u` commutes with `H_t`
(`main.tex:396`). -/
public theorem schreierDeriv_schreierHeatOp {U : Finset G} (hU_conj : IsUnionOfConjugacyClasses U)
    (u : G) (t : ℝ) (f : X → ℝ) :
    schreierDeriv u (schreierHeatOp U t f) = schreierHeatOp U t (schreierDeriv u f) := by
  have hcomm := commute_shiftCLM_heatCLM (X := X) hU_conj u t
  have hshift : shiftCLM (X := X) u (heatCLM U t f) = heatCLM U t (shiftCLM u f) := by
    have := ContinuousLinearMap.ext_iff.mp hcomm f
    simpa [ContinuousLinearMap.mul_def] using this
  ext x
  have hdef : schreierDeriv u f = (1 / 2 : ℝ) • (f - shiftCLM u f) := by
    ext y
    change (f y - f (u • y)) / 2 = (1 / 2 : ℝ) * (f y - f (u • y))
    ring
  have hdefH : schreierDeriv u (heatCLM U t f) =
      (1 / 2 : ℝ) • (heatCLM U t f - shiftCLM u (heatCLM U t f)) := by
    ext y
    change (heatCLM U t f y - heatCLM U t f (u • y)) / 2 =
      (1 / 2 : ℝ) * (heatCLM U t f y - heatCLM U t f (u • y))
    ring
  change schreierDeriv u (heatCLM U t f) x = heatCLM U t (schreierDeriv u f) x
  rw [hdef, hdefH, map_smul, map_sub, hshift]

omit [Nonempty X] in
/-- The heat semigroup preserves expectation: `𝔼_x (H_t f x) = 𝔼_x f x`. -/
public theorem expect_schreierHeatOp {U : Finset G} (hU : U.Nonempty) (t : ℝ) (f : X → ℝ) :
    (𝔼 x : X, schreierHeatOp U t f x) = 𝔼 x : X, f x := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ 𝔼 x : X, heatCLM U r f x) 0 s := by
    intro s
    have hsum : HasDerivAt (fun r ↦ 𝔼 x : X, heatCLM U r f x)
        (𝔼 x : X, -(laplacianCLM U (heatCLM U s f) x)) s := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ hasDerivAt_heatCLM U f s x).div_const _
    convert hsum using 1
    have hzero : (𝔼 x : X, laplacianCLM U (heatCLM U s f) x) = 0 := by
      have h := schreierInner_laplacian U hU (heatCLM U s f) (fun _ ↦ 1)
      simp only [schreierInner, one_mul, schreierDirichlet, sub_self, zero_mul, zero_div,
        Finset.expect_const_zero] at h
      exact h
    simp only [Finset.expect_neg_distrib, hzero, neg_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv)
  simpa [schreierHeatOp, heatCLM, NormedSpace.exp_zero] using hconst t 0

/-- General `α ≤ λ / 2` Poincaré bound on finite Schreier graphs from LSI (`main.tex:125–132`). -/
public theorem schreier_lsi_implies_poincare {U : Finset G} {α : ℝ}
    (hα : SatisfiesSchreierLSI (X := X) U α) (g : X → ℝ) :
    2 * α * schreierVar g ≤ schreierDirichlet U g g := by
  let M : ℝ := ∑ x : X, |g x| + 1
  have hM : 0 < M := by positivity
  have hg_bound (x : X) : |g x| < M := by
    have hle : |g x| ≤ ∑ y : X, |g y| :=
      Finset.single_le_sum (fun y _ ↦ abs_nonneg (g y)) (Finset.mem_univ x)
    linarith
  have hpos_eps : ∀ ε : ℝ, |ε| < M⁻¹ → ∀ x : X, 0 < 1 + ε * g x := by
    intro ε hε x
    have hmul : |ε * g x| < 1 := by
      rw [abs_mul]
      calc |ε| * |g x| < M⁻¹ * M := by
            rcases eq_or_lt_of_le (abs_nonneg (g x)) with hg0 | hgpos
            · rw [← hg0, mul_zero]; positivity
            · exact mul_lt_mul'' hε (hg_bound x) (abs_nonneg _) (abs_nonneg _)
        _ = 1 := inv_mul_cancel₀ hM.ne'
    linarith [(abs_lt.mp hmul).1]
  let E : ℝ → ℝ := fun ε ↦ schreierEnt (fun x ↦ (1 + ε * g x) ^ 2)
  have hD (ε : ℝ) : schreierDirichlet U (fun x ↦ 1 + ε * g x) (fun x ↦ 1 + ε * g x) =
      ε ^ 2 * schreierDirichlet U g g := by
    simp only [schreierDirichlet, mul_expect]
    refine Finset.expect_congr rfl fun u _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
    ring
  have hineq (ε : ℝ) : α * E ε ≤ ε ^ 2 * schreierDirichlet U g g := by
    simpa only [hD] using hα (fun x ↦ 1 + ε * g x)
  let E' : ℝ → ℝ := fun ε ↦
    (𝔼 x : X, 2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) -
      (𝔼 x : X, 2 * g x * (1 + ε * g x)) * (Real.log (𝔼 x : X, (1 + ε * g x) ^ 2) + 1)
  have hE_deriv : ∀ ε, |ε| < M⁻¹ → HasDerivAt E (E' ε) ε := by
    intro ε hε
    have h1 (x : X) : HasDerivAt (fun t ↦ (1 + t * g x) ^ 2) (2 * g x * (1 + ε * g x)) ε := by
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (g x)).const_add 1
      convert hl.pow 2 using 1
      ring
    have h2 (x : X) :
        HasDerivAt (fun t ↦ (1 + t * g x) ^ 2 * Real.log ((1 + t * g x) ^ 2))
          (2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) ε := by
      have hp : (1 + ε * g x) ^ 2 ≠ 0 := pow_ne_zero 2 (hpos_eps ε hε x).ne'
      have hlog := (h1 x).log hp
      convert (h1 x).mul hlog using 1
      field_simp [hp]
    have hsum1 : HasDerivAt (fun t ↦ 𝔼 x : X, (1 + t * g x) ^ 2 * Real.log ((1 + t * g x) ^ 2))
        (𝔼 x : X, 2 * g x * (1 + ε * g x) * (Real.log ((1 + ε * g x) ^ 2) + 1)) ε := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ h2 x).div_const _
    have hmean_d : HasDerivAt (fun t ↦ 𝔼 x : X, (1 + t * g x) ^ 2)
        (𝔼 x : X, 2 * g x * (1 + ε * g x)) ε := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ h1 x).div_const _
    have hmean_pos : 0 < 𝔼 x : X, (1 + ε * g x) ^ 2 :=
      Finset.expect_pos (fun x _ ↦ sq_pos_of_pos (hpos_eps ε hε x)) Finset.univ_nonempty
    have hlog_m := hmean_d.log hmean_pos.ne'
    have hprod :
        HasDerivAt (fun t ↦ (𝔼 x : X, (1 + t * g x) ^ 2) * Real.log (𝔼 x : X, (1 + t * g x) ^ 2))
          ((𝔼 x : X, 2 * g x * (1 + ε * g x)) * (Real.log (𝔼 x : X, (1 + ε * g x) ^ 2) + 1))
          ε := by
      have hm_ne : (𝔼 x : X, (1 + ε * g x) ^ 2) ≠ 0 := hmean_pos.ne'
      convert hmean_d.mul hlog_m using 1
      rw [mul_div_cancel₀ _ hm_ne]
      ring
    exact hsum1.sub hprod
  have hE'_deriv0 : HasDerivAt E' (4 * schreierVar g) 0 := by
    have hpt (x : X) :
        HasDerivAt (fun t ↦ 2 * g x * (1 + t * g x) * (Real.log ((1 + t * g x) ^ 2) + 1))
          (6 * g x ^ 2) 0 := by
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      have ha : HasDerivAt (fun t ↦ 2 * g x * (1 + t * g x)) (2 * g x ^ 2) 0 := by
        convert hl.const_mul (2 * g x) using 1; ring
      have hsq : HasDerivAt (fun t ↦ (1 + t * g x) ^ 2) (2 * g x) 0 := by
        convert hl.pow 2 using 1; ring
      have hb : HasDerivAt (fun t ↦ Real.log ((1 + t * g x) ^ 2) + 1) (2 * g x) 0 := by
        have hlog := hsq.log (by norm_num : ((1 + 0 * g x) ^ 2 : ℝ) ≠ 0)
        convert hlog.add_const 1 using 1; norm_num
      convert ha.mul hb using 1; norm_num; ring
    have h1 : HasDerivAt
        (fun t ↦ 𝔼 x : X, 2 * g x * (1 + t * g x) * (Real.log ((1 + t * g x) ^ 2) + 1))
        (𝔼 x : X, 6 * g x ^ 2) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      exact (HasDerivAt.fun_sum fun x _ ↦ hpt x).div_const _
    have ha2 : HasDerivAt (fun t ↦ 𝔼 x : X, 2 * g x * (1 + t * g x))
        (𝔼 x : X, 2 * g x ^ 2) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      refine (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const _
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      convert hl.const_mul (2 * g x) using 1; ring
    have hmean0 : HasDerivAt (fun t ↦ 𝔼 x : X, (1 + t * g x) ^ 2) (𝔼 x : X, 2 * g x) 0 := by
      simp only [Finset.expect_eq_sum_div_card]
      refine (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const _
      have hl : HasDerivAt (fun t ↦ 1 + t * g x) (g x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (g x)).const_add 1
      convert hl.pow 2 using 1; ring
    have hmean_val : (𝔼 x : X, (1 + (0 : ℝ) * g x) ^ 2) = 1 := by simp
    have hb2 : HasDerivAt (fun t ↦ Real.log (𝔼 x : X, (1 + t * g x) ^ 2) + 1)
        (𝔼 x : X, 2 * g x) 0 := by
      have hlog := hmean0.log (by rw [hmean_val]; norm_num)
      convert hlog.add_const 1 using 1
      rw [hmean_val]; simp
    have h2 := ha2.mul hb2
    convert h1.sub h2 using 1
    simp only [zero_mul, add_zero, one_pow, mul_one, ← mul_expect,
      Finset.expect_const Finset.univ_nonempty, Real.log_one, zero_add]
    have hvar : schreierVar g = (𝔼 x : X, g x ^ 2) - (𝔼 x : X, g x) ^ 2 := by
      rw [schreierVar]
      have hpt' (x : X) :
          (g x - 𝔼 y : X, g y) ^ 2 =
            g x ^ 2 - 2 * (𝔼 y : X, g y) * g x + (𝔼 y : X, g y) ^ 2 := by
        ring
      simp_rw [hpt', Finset.expect_add_distrib, Finset.expect_sub_distrib, ← mul_expect]
      rw [Finset.expect_const Finset.univ_nonempty]
      ring
    rw [hvar]
    ring
  have hE0 : E 0 = 0 := by simp [E, schreierEnt]
  have hE'0 : E' 0 = 0 := by simp [E']
  have hlim_E' : Filter.Tendsto (fun ε : ℝ ↦ E' ε / (2 * ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * schreierVar g)) := by
    have hslope := hE'_deriv0.tendsto_slope_zero_right
    have hrew : (fun ε : ℝ ↦ E' ε / (2 * ε)) =
        fun ε ↦ (1 / 2) * (ε⁻¹ • (E' (0 + ε) - E' 0)) := by
      ext ε; simp only [zero_add, hE'0, sub_zero, smul_eq_mul]; ring
    rw [hrew]
    have hmul := hslope.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (4 * schreierVar g) = 2 * schreierVar g by ring] at hmul
  have hlim_E : Filter.Tendsto (fun ε : ℝ ↦ E ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * schreierVar g)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo (a := 0) (b := M⁻¹) (by positivity)
      (fun ε hε ↦ hE_deriv ε (by rw [abs_of_pos hε.1]; exact hε.2))
      (fun ε _ ↦ by convert hasDerivAt_pow 2 ε using 1; norm_num)
      (fun ε hε ↦ by linarith [hε.1])
      (by
        have h0 : |(0 : ℝ)| < M⁻¹ := by simp only [abs_zero, inv_pos]; exact hM
        have hc :=
          ((hE_deriv 0 h0).continuousAt.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
        rwa [hE0] at hc)
      (by
        have hc := ((continuous_pow 2).continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
        simpa using hc)
      hlim_E'
  have hle : Filter.Tendsto (fun ε : ℝ ↦ α * (E ε / ε ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (α * (2 * schreierVar g))) := hlim_E.const_mul α
  have hbound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      α * (E ε / ε ^ 2) ≤ schreierDirichlet U g g := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [← mul_div_assoc, div_le_iff₀ hε2]
    linarith [hineq ε]
  have hfin := le_of_tendsto hle hbound
  linarith

/-- On any finite Schreier graph with `|X| ≥ 2`, every log-Sobolev constant satisfies `α ≤ 1`. -/
public theorem schreier_lsi_const_le_one [Nontrivial X] {U : Finset G} {α : ℝ}
    (hα : SatisfiesSchreierLSI (X := X) U α) : α ≤ 1 := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let g : X → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hvar_pos : 0 < schreierVar g := by
    rw [schreierVar]
    refine Finset.expect_pos' (fun x _ ↦ sq_nonneg _) ?_
    by_cases h : g x₀ = 𝔼 y : X, g y
    · refine ⟨x₁, Finset.mem_univ x₁, sq_pos_of_ne_zero ?_⟩
      intro heq
      have : g x₀ = g x₁ := by linarith
      simp [g, hne.symm] at this
    · exact ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩
  have hdir_le : schreierDirichlet U g g ≤ 2 * schreierVar g := by
    rw [schreierDirichlet, schreierVar]
    have hpt (u : G) :
        (𝔼 x : X, (g x - g (u • x)) * (g x - g (u • x)) / 2) ≤
          2 * 𝔼 x : X, (g x - 𝔼 y : X, g y) ^ 2 := by
      set μ := 𝔼 y : X, g y
      have hsq (x : X) :
          (g x - g (u • x)) * (g x - g (u • x)) / 2 ≤
            (g x - μ) ^ 2 + (g (u • x) - μ) ^ 2 := by
        nlinarith [sq_nonneg ((g x - μ) + (g (u • x) - μ))]
      calc (𝔼 x : X, (g x - g (u • x)) * (g x - g (u • x)) / 2)
          ≤ 𝔼 x : X, ((g x - μ) ^ 2 + (g (u • x) - μ) ^ 2) :=
            Finset.expect_le_expect fun x _ ↦ hsq x
        _ = (𝔼 x : X, (g x - μ) ^ 2) + 𝔼 x : X, (g (u • x) - μ) ^ 2 :=
            Finset.expect_add_distrib Finset.univ _ _
        _ = 2 * 𝔼 x : X, (g x - μ) ^ 2 := by
            rw [expect_smul_eq u (fun x ↦ (g x - μ) ^ 2)]; ring
    by_cases hU : U.Nonempty
    · calc (𝔼 u ∈ U, 𝔼 x : X, (g x - g (u • x)) * (g x - g (u • x)) / 2)
          ≤ 𝔼 _u ∈ U, (2 * 𝔼 x : X, (g x - 𝔼 y : X, g y) ^ 2) :=
            Finset.expect_le_expect fun u _ ↦ hpt u
        _ = 2 * 𝔼 x : X, (g x - 𝔼 y : X, g y) ^ 2 := Finset.expect_const hU _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.expect_empty]
      exact mul_nonneg two_pos.le (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hpoin := schreier_lsi_implies_poincare hα g
  nlinarith

/-- Exponential `L²` decay of the heat semigroup on mean-zero functions:
`𝔼_x (H_t g x) ^ 2 ≤ exp(-4 α t) * 𝔼_x (g x) ^ 2`. -/
public theorem schreierHeatOp_L2_decay {U : Finset G} (hU : U.Nonempty) {α : ℝ}
    (hα : SatisfiesSchreierLSI (X := X) U α) {g : X → ℝ} (hg0 : 𝔼 x : X, g x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (𝔼 x : X, schreierHeatOp U t g x ^ 2) ≤ Real.exp (-(4 * α * t)) * 𝔼 x : X, g x ^ 2 := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (4 * α * s) * 𝔼 x : X, schreierHeatOp U s g x ^ 2
  have hψ_deriv : ∀ s : ℝ, ∃ d : ℝ, HasDerivAt ψ d s ∧ d ≤ 0 := by
    intro s
    have hE_d := hasDerivAt_expect_schreierHeatOp_sq hU g s
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (4 * α * r)) (4 * α * Real.exp (4 * α * s)) s := by
      have hlin : HasDerivAt (fun r ↦ 4 * α * r) (4 * α) s := by
        simpa using (hasDerivAt_id' s).const_mul (4 * α)
      convert hlin.exp using 1
      ring
    refine ⟨_, hexp_d.mul hE_d, ?_⟩
    have hmean0 : (𝔼 x : X, schreierHeatOp U s g x) = 0 := by rw [expect_schreierHeatOp hU, hg0]
    have hvar : schreierVar (schreierHeatOp U s g) = 𝔼 x : X, schreierHeatOp U s g x ^ 2 := by
      simp [schreierVar, hmean0]
    have hpoin := schreier_lsi_implies_poincare hα (schreierHeatOp U s g)
    rw [hvar] at hpoin
    have hexp_pos : 0 < Real.exp (4 * α * s) := Real.exp_pos _
    nlinarith
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · intro s _; obtain ⟨_, hd, _⟩ := hψ_deriv s; exact hd.continuousAt.continuousWithinAt
    · intro s _; obtain ⟨_, hd, _⟩ := hψ_deriv s; exact hd.differentiableAt.differentiableWithinAt
    · intro s _; obtain ⟨_, hd, hle⟩ := hψ_deriv s; rw [hd.deriv]; exact hle
  have hle := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [ψ, mul_zero, Real.exp_zero, one_mul, schreierHeatOp_zero] at hle
  calc (𝔼 x : X, schreierHeatOp U t g x ^ 2)
      = Real.exp (-(4 * α * t)) *
          (Real.exp (4 * α * t) * 𝔼 x : X, schreierHeatOp U t g x ^ 2) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(4 * α * t)) * 𝔼 x : X, g x ^ 2 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Gross hypercontractivity for the Schreier heat semigroup `H_t = exp(-t L)`:
for `t ≥ 0` and `1 < p ≤ q` with `q - 1 = (p - 1) * exp(4 α t)`, `‖H_t f‖_q ≤ ‖f‖_p`. -/
public theorem schreierHeatOp_hypercontractive {U : Finset G} (hU : U.Nonempty) {α : ℝ}
    (hα : SatisfiesSchreierLSI (X := X) U α) {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t)
    (f : X → ℝ) :
    lpNorm (1 + (p - 1) * Real.exp (4 * α * t)) (schreierHeatOp U t f) ≤ lpNorm p f := by
  change lpNorm (1 + (p - 1) * Real.exp (4 * α * t)) (heatCLM U t f) ≤ lpNorm p f
  set q₀ := 1 + (p - 1) * Real.exp (4 * α * t)
  have hq₀_gt_one : 1 < q₀ := by
    have : 0 < (p - 1) * Real.exp (4 * α * t) := mul_pos (sub_pos.mpr hp) (Real.exp_pos _)
    linarith
  have hq₀_pos : 0 < q₀ := by linarith
  have hp_pos : 0 < p := by linarith
  have hpos_case : ∀ g : X → ℝ, (∀ x, 0 < g x) → lpNorm q₀ (heatCLM U t g) ≤ lpNorm p g := by
    intro g hg
    let Q : ℝ → ℝ := fun s ↦ 1 + (p - 1) * Real.exp (4 * α * s)
    let Gf : ℝ → ℝ := fun s ↦ 𝔼 x : X, heatCLM U s g x ^ Q s
    let Φ : ℝ → ℝ := fun s ↦ Gf s ^ (Q s)⁻¹
    have hQ_gt1 (s : ℝ) : 1 < Q s := by
      have : 0 < (p - 1) * Real.exp (4 * α * s) := mul_pos (sub_pos.mpr hp) (Real.exp_pos _)
      linarith
    have hQ_deriv (s : ℝ) : HasDerivAt Q (4 * α * (Q s - 1)) s := by
      have hlin : HasDerivAt (fun r ↦ 4 * α * r) (4 * α) s := by
        simpa using (hasDerivAt_id' s).const_mul (4 * α)
      convert (hlin.exp.const_mul (p - 1)).const_add 1 using 1
      simp only [Q]
      ring
    have hΦ_deriv : ∀ s ∈ Set.Icc 0 t, ∃ d : ℝ, HasDerivAt Φ d s ∧ d ≤ 0 := by
      intro s ⟨hs0, _⟩
      have hQs1 : 1 < Q s := hQ_gt1 s
      have hQs0 : 0 < Q s := by linarith
      set u : X → ℝ := heatCLM U s g
      have hu_pos (x : X) : 0 < u x := heatCLM_pos hs0 hg x
      have hu_nonneg (x : X) : 0 ≤ u x := (hu_pos x).le
      have hG_pos : 0 < Gf s :=
        Finset.expect_pos (fun x _ ↦ Real.rpow_pos_of_pos (hu_pos x) _) Finset.univ_nonempty
      set Q' : ℝ := 4 * α * (Q s - 1)
      have hQd : HasDerivAt Q Q' s := hQ_deriv s
      have hterm_d (x : X) :
          HasDerivAt (fun r ↦ heatCLM U r g x ^ Q r)
            (Q s * u x ^ (Q s - 1) * (-(laplacianCLM U u x)) +
              Q' * (u x ^ Q s * Real.log (u x))) s := by
        have hcomp := (hasDerivAt_heatCLM U g s x).rpow hQd (hu_pos x)
        convert hcomp using 1
        ring
      set G' : ℝ :=
        Q s * (𝔼 x : X, u x ^ (Q s - 1) * (-(laplacianCLM U u x))) +
          Q' * (𝔼 x : X, u x ^ Q s * Real.log (u x))
      have hGd : HasDerivAt Gf G' s := by
        have hsum : HasDerivAt (fun r ↦ 𝔼 x : X, heatCLM U r g x ^ Q r)
            (𝔼 x : X, (Q s * u x ^ (Q s - 1) * (-(laplacianCLM U u x)) +
              Q' * (u x ^ Q s * Real.log (u x)))) s := by
          simp only [Finset.expect_eq_sum_div_card]
          exact (HasDerivAt.fun_sum fun x _ ↦ hterm_d x).div_const _
        convert hsum using 1
        simp only [G', Finset.expect_add_distrib, ← mul_expect, mul_assoc]
      have hinvQ : HasDerivAt (fun r ↦ (Q r)⁻¹) (-Q' / Q s ^ 2) s := hQd.inv hQs0.ne'
      have hΦd := hGd.rpow hinvQ hG_pos
      refine ⟨_, hΦd, ?_⟩
      have hpref_pos : 0 < Gf s ^ ((Q s)⁻¹ - 1) / Q s ^ 2 :=
        div_pos (Real.rpow_pos_of_pos hG_pos _) (sq_pos_of_pos hQs0)
      have hfact :
          G' * (Q s)⁻¹ * Gf s ^ ((Q s)⁻¹ - 1) +
              -Q' / Q s ^ 2 * Gf s ^ (Q s)⁻¹ * Real.log (Gf s) =
            (Gf s ^ ((Q s)⁻¹ - 1) / Q s ^ 2) * (Q s * G' - Q' * Gf s * Real.log (Gf s)) := by
        have hG_eq : Gf s ^ (Q s)⁻¹ = Gf s ^ ((Q s)⁻¹ - 1) * Gf s := by
          rw [← Real.rpow_add_one hG_pos.ne']
          ring_nf
        rw [hG_eq]
        field_simp [hQs0.ne']
        ring
      rw [hfact]
      refine mul_nonpos_of_nonneg_of_nonpos hpref_pos.le ?_
      have hdir_eq :
          (𝔼 x : X, u x ^ (Q s - 1) * (-(laplacianCLM U u x))) =
            -schreierDirichlet U u (fun x ↦ u x ^ (Q s - 1)) := by
        have h := schreierInner_laplacian U hU u (fun x ↦ u x ^ (Q s - 1))
        rw [schreierDirichlet_comm] at h
        have hneg : (𝔼 x : X, u x ^ (Q s - 1) * (-(laplacianCLM U u x))) =
            -schreierInner (fun x ↦ u x ^ (Q s - 1)) (laplacianCLM U u) := by
          simp only [schreierInner, mul_neg, Finset.expect_neg_distrib]
        linarith
      have hent_eq :
          Q s * (𝔼 x : X, u x ^ Q s * Real.log (u x)) - Gf s * Real.log (Gf s) =
            schreierEnt (fun x ↦ u x ^ Q s) := by
        have hlog (x : X) :
            u x ^ Q s * Real.log (u x ^ Q s) = Q s * (u x ^ Q s * Real.log (u x)) := by
          rw [Real.log_rpow (hu_pos x)]; ring
        simp only [schreierEnt, Gf]
        change Q s * (𝔼 x : X, u x ^ Q s * Real.log (u x)) -
            (𝔼 x : X, u x ^ Q s) * Real.log (𝔼 x : X, u x ^ Q s) =
          (𝔼 x : X, u x ^ Q s * Real.log (u x ^ Q s)) -
            (𝔼 x : X, u x ^ Q s) * Real.log (𝔼 x : X, u x ^ Q s)
        simp_rw [hlog, ← mul_expect]
      have halg :
          Q s * G' - Q' * Gf s * Real.log (Gf s) =
            Q' * schreierEnt (fun x ↦ u x ^ Q s) -
              Q s ^ 2 * schreierDirichlet U u (fun x ↦ u x ^ (Q s - 1)) := by
        rw [← hent_eq]
        dsimp only [G', Gf, u] at hdir_eq ⊢
        rw [hdir_eq]
        ring
      rw [halg]
      have hconv :
          4 * (Q s - 1) / Q s ^ 2 *
              schreierDirichlet U (fun x ↦ u x ^ (Q s / 2)) (fun x ↦ u x ^ (Q s / 2)) ≤
            schreierDirichlet U u (fun x ↦ u x ^ (Q s - 1)) := by
        simp only [schreierDirichlet, mul_expect]
        refine Finset.expect_le_expect fun w _ ↦ Finset.expect_le_expect fun x _ ↦ ?_
        have hpt := rpow_sub_mul_sub_ge hQs1 (hu_nonneg x) (hu_nonneg (w • x))
        have h1 :
            (u x ^ (Q s / 2) - u (w • x) ^ (Q s / 2)) *
                (u x ^ (Q s / 2) - u (w • x) ^ (Q s / 2)) =
              (u x ^ (Q s / 2) - u (w • x) ^ (Q s / 2)) ^ 2 := by ring
        rw [h1]
        linarith
      have hlsi := hα (fun x ↦ u x ^ (Q s / 2))
      have hsq_eq : (fun x : X ↦ (u x ^ (Q s / 2)) ^ 2) = fun x ↦ u x ^ Q s := by
        ext x
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_nonneg x)]
        congr 1; push_cast; ring
      rw [hsq_eq] at hlsi
      have hmul_conv :
          4 * (Q s - 1) *
              schreierDirichlet U (fun x ↦ u x ^ (Q s / 2)) (fun x ↦ u x ^ (Q s / 2)) ≤
            Q s ^ 2 * schreierDirichlet U u (fun x ↦ u x ^ (Q s - 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hconv (sq_nonneg (Q s))
        have hcoeff : Q s ^ 2 * (4 * (Q s - 1) / Q s ^ 2) = 4 * (Q s - 1) := by
          field_simp [hQs0.ne']
        rwa [← mul_assoc, hcoeff] at h1
      have hmul_lsi :
          Q' * schreierEnt (fun x ↦ u x ^ Q s) ≤
            4 * (Q s - 1) *
              schreierDirichlet U (fun x ↦ u x ^ (Q s / 2)) (fun x ↦ u x ^ (Q s / 2)) := by
        have hQ'_eq : Q' = 4 * (Q s - 1) * α := by simp only [Q']; ring
        rw [hQ'_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left hlsi (by linarith)
      linarith
    have hΦ_anti : AntitoneOn Φ (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · intro s hs; obtain ⟨_, hd, _⟩ := hΦ_deriv s hs; exact hd.continuousAt.continuousWithinAt
      · intro s hs
        obtain ⟨_, hd, _⟩ := hΦ_deriv s (interior_subset hs)
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        obtain ⟨_, hd, hle⟩ := hΦ_deriv s (interior_subset hs)
        rw [hd.deriv]; exact hle
    have hle := hΦ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hΦt : Φ t = lpNorm q₀ (heatCLM U t g) := by
      rw [lpNorm_of_nonneg q₀ (fun x ↦ (heatCLM_pos ht hg x).le)]
    have hΦ0 : Φ 0 = lpNorm p g := by
      rw [lpNorm_of_nonneg p (fun x ↦ (hg x).le)]
      simp only [Φ, Gf, Q, mul_zero, Real.exp_zero, mul_one, add_sub_cancel, heatCLM,
        neg_zero, zero_smul, NormedSpace.exp_zero]
      rfl
    rwa [hΦt, hΦ0] at hle
  have h1 : lpNorm q₀ (heatCLM U t f) ≤ lpNorm q₀ (heatCLM U t (fun y ↦ |f y|)) := by
    rw [lpNorm, lpNorm_of_nonneg q₀ (heatCLM_nonneg ht fun y ↦ abs_nonneg _)]
    refine Real.rpow_le_rpow
      (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
      (inv_nonneg.mpr hq₀_pos.le)
    refine Finset.expect_le_expect fun x _ ↦ ?_
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_heatCLM_le ht f x) hq₀_pos.le
  have h2 : lpNorm q₀ (heatCLM U t (fun y ↦ |f y|)) ≤ lpNorm p f := by
    have heps : ∀ ε : ℝ, 0 < ε →
        lpNorm q₀ (heatCLM U t (fun y ↦ |f y| + ε)) ≤ lpNorm p (fun y ↦ |f y| + ε) :=
      fun ε hε ↦ hpos_case (fun y ↦ |f y| + ε) (fun y ↦ by linarith [abs_nonneg (f y)])
    have hrew (ε : ℝ) :
        heatCLM U t (fun y ↦ |f y| + ε) = fun x ↦ heatCLM U t (fun y ↦ |f y|) x + ε := by
      have hadd : (fun y : X ↦ |f y| + ε) = (fun y ↦ |f y|) + fun _ ↦ ε := rfl
      rw [hadd, map_add, heatCLM_const U hU t ε]
      rfl
    have hlimL : Filter.Tendsto (fun ε : ℝ ↦ lpNorm q₀ (heatCLM U t (fun y ↦ |f y| + ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpNorm q₀ (heatCLM U t (fun y ↦ |f y|)))) := by
      simp_rw [hrew, lpNorm]
      have hc : Continuous (fun ε : ℝ ↦
          (𝔼 x : X, |heatCLM U t (fun y ↦ |f y|) x + ε| ^ q₀) ^ q₀⁻¹) := by
        simp_rw [Finset.expect_eq_sum_div_card]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (inv_nonneg.mpr hq₀_pos.le))
        exact (continuous_finset_sum' Finset.univ fun x _ ↦
          ((continuous_const.add continuous_id').abs).rpow_const
            fun _ ↦ Or.inr hq₀_pos.le).div_const _
      have hc0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      simpa using hc0
    have hlimR : Filter.Tendsto (fun ε : ℝ ↦ lpNorm p (fun y ↦ |f y| + ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lpNorm p f)) := by
      have hp_abs : lpNorm p (fun y ↦ |f y|) = lpNorm p f := by simp [lpNorm]
      rw [← hp_abs]
      simp_rw [lpNorm]
      have hc : Continuous (fun ε : ℝ ↦ (𝔼 x : X, |(|f x| + ε)| ^ p) ^ p⁻¹) := by
        simp_rw [Finset.expect_eq_sum_div_card]
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr (inv_nonneg.mpr hp_pos.le))
        exact (continuous_finset_sum' Finset.univ fun x _ ↦
          ((continuous_const.add continuous_id').abs).rpow_const
            fun _ ↦ Or.inr hp_pos.le).div_const _
      have hc0 := (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
      simpa using hc0
    exact le_of_tendsto_of_tendsto hlimL hlimR <| by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact heps ε hε
  linarith

end SchreierHeatSemigroup

end Papers.arxiv_1101_2913
