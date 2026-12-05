module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Eliáš, Jiří Matoušek, "Higher-order
   Erdős–Szekeres theorems", arXiv:1111.3824 (v2), https://arxiv.org/abs/1111.3824. Original
   paper copyright (c) 2011–2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1111_3824.DividedDiff
public import Papers.arxiv_1111_3824.LowerBoundGeom
public import Papers.arxiv_1111_3824.TransitiveStepDown

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly Exponential Lower Bound for $\mathrm{ES}_3$

This module formalizes the second half of Section 4 and Theorem 1.5
of Marek Eliáš and Jiří Matoušek, *Higher-order Erdős–Szekeres theorems* (`arXiv:1111.3824v2`),
under standard Lean axioms:

1. **4-tuple cluster types**: `TupleType4`, `tupleType4`, `clusterIdxEmb`, and `innerIdxEmb`.
2. **Type-sign classification** (Lemma 4.3): `lemma_type_signs`, determining the
   sign of every 4-tuple in `nextPointSet p A` from its cluster type.
3. **Inductive lower bound**: `exists_pointSet_no_thirdOrderMonotone_step` and
   `exists_pointSet_no_thirdOrderMonotone`.
4. **Main lower bound theorem** (Theorem 1.5): `erdosSzekeresNumber_three_lower`,
   `theorem_lb`, and `erdosSzekeresNumber_three_asymptotic`.
-/

public section

namespace Papers.arxiv_1111_3824

open Finset Polynomial

/-! ### 1. Cluster Type Classification for 4-Tuples -/

/-- The 8 ordered partitions of `4`, classifying how a strictly increasing 4-tuple in
`Fin (N * N)` is distributed among the clusters indexed by `clusterIdx`. -/
inductive TupleType4 where
  | t1111
  | t4
  | t31
  | t13
  | t112
  | t211
  | t121
  | t22
  deriving DecidableEq, Repr

private def tupleType4OfBools (b₁ b₂ b₃ : Bool) : TupleType4 :=
  match b₁, b₂, b₃ with
  | true,  true,  true  => .t4
  | true,  true,  false => .t31
  | false, true,  true  => .t13
  | true,  false, true  => .t22
  | true,  false, false => .t211
  | false, true,  false => .t121
  | false, false, true  => .t112
  | false, false, false => .t1111

private lemma tupleType4OfBools_inj {a₁ a₂ a₃ b₁ b₂ b₃ : Bool} :
    tupleType4OfBools a₁ a₂ a₃ = tupleType4OfBools b₁ b₂ b₃ ↔
      a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- The cluster type of a strictly increasing 4-tuple `f : Fin 4 ↪o Fin (N * N)`, determined by
which adjacent pairs share the same `clusterIdx`. -/
def tupleType4 {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) : TupleType4 :=
  tupleType4OfBools
    (decide (clusterIdx (f 0) = clusterIdx (f 1)))
    (decide (clusterIdx (f 1) = clusterIdx (f 2)))
    (decide (clusterIdx (f 2) = clusterIdx (f 3)))

/-- Definitional characterization of `tupleType4`. -/
lemma tupleType4_def {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f =
      match decide (clusterIdx (f 0) = clusterIdx (f 1)),
            decide (clusterIdx (f 1) = clusterIdx (f 2)),
            decide (clusterIdx (f 2) = clusterIdx (f 3)) with
      | true,  true,  true  => .t4
      | true,  true,  false => .t31
      | false, true,  true  => .t13
      | true,  false, true  => .t22
      | true,  false, false => .t211
      | false, true,  false => .t121
      | false, false, true  => .t112
      | false, false, false => .t1111 := by rfl

private lemma decide_adj_eq_false_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) {i j : Fin 4}
    (hij : i < j) :
    decide (clusterIdx (f i) = clusterIdx (f j)) = false ↔
      clusterIdx (f i) < clusterIdx (f j) := by
  rw [decide_eq_false_iff_not]
  exact ⟨clusterIdx_lt_of_lt (f.strictMono hij), ne_of_lt⟩

/-- Characterization of `tupleType4 f = .t1111`: all 4 points lie in distinct clusters. -/
lemma tupleType4_eq_t1111_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t1111 ↔
      clusterIdx (f 0) < clusterIdx (f 1) ∧ clusterIdx (f 1) < clusterIdx (f 2) ∧
      clusterIdx (f 2) < clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools false false false ↔ _
  rw [tupleType4OfBools_inj, decide_adj_eq_false_iff f (by decide),
    decide_adj_eq_false_iff f (by decide), decide_adj_eq_false_iff f (by decide)]

/-- Characterization of `tupleType4 f = .t4`: all 4 points lie in the same cluster. -/
lemma tupleType4_eq_t4_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t4 ↔
      clusterIdx (f 0) = clusterIdx (f 1) ∧ clusterIdx (f 1) = clusterIdx (f 2) ∧
      clusterIdx (f 2) = clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools true true true ↔ _
  rw [tupleType4OfBools_inj, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]

/-- Characterization of `tupleType4 f = .t31`. -/
lemma tupleType4_eq_t31_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t31 ↔
      clusterIdx (f 0) = clusterIdx (f 1) ∧ clusterIdx (f 1) = clusterIdx (f 2) ∧
      clusterIdx (f 2) < clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools true true false ↔ _
  rw [tupleType4OfBools_inj, decide_eq_true_iff, decide_eq_true_iff,
    decide_adj_eq_false_iff f (by decide)]

/-- Characterization of `tupleType4 f = .t13`. -/
lemma tupleType4_eq_t13_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t13 ↔
      clusterIdx (f 0) < clusterIdx (f 1) ∧ clusterIdx (f 1) = clusterIdx (f 2) ∧
      clusterIdx (f 2) = clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools false true true ↔ _
  rw [tupleType4OfBools_inj, decide_adj_eq_false_iff f (by decide),
    decide_eq_true_iff, decide_eq_true_iff]

/-- Characterization of `tupleType4 f = .t112`. -/
lemma tupleType4_eq_t112_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t112 ↔
      clusterIdx (f 0) < clusterIdx (f 1) ∧ clusterIdx (f 1) < clusterIdx (f 2) ∧
      clusterIdx (f 2) = clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools false false true ↔ _
  rw [tupleType4OfBools_inj, decide_adj_eq_false_iff f (by decide),
    decide_adj_eq_false_iff f (by decide), decide_eq_true_iff]

/-- Characterization of `tupleType4 f = .t211`. -/
lemma tupleType4_eq_t211_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t211 ↔
      clusterIdx (f 0) = clusterIdx (f 1) ∧ clusterIdx (f 1) < clusterIdx (f 2) ∧
      clusterIdx (f 2) < clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools true false false ↔ _
  rw [tupleType4OfBools_inj, decide_eq_true_iff,
    decide_adj_eq_false_iff f (by decide), decide_adj_eq_false_iff f (by decide)]

/-- Characterization of `tupleType4 f = .t121`. -/
lemma tupleType4_eq_t121_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t121 ↔
      clusterIdx (f 0) < clusterIdx (f 1) ∧ clusterIdx (f 1) = clusterIdx (f 2) ∧
      clusterIdx (f 2) < clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools false true false ↔ _
  rw [tupleType4OfBools_inj, decide_adj_eq_false_iff f (by decide),
    decide_eq_true_iff, decide_adj_eq_false_iff f (by decide)]

/-- Characterization of `tupleType4 f = .t22`. -/
lemma tupleType4_eq_t22_iff {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) :
    tupleType4 f = .t22 ↔
      clusterIdx (f 0) = clusterIdx (f 1) ∧ clusterIdx (f 1) < clusterIdx (f 2) ∧
      clusterIdx (f 2) = clusterIdx (f 3) := by
  change tupleType4OfBools _ _ _ = tupleType4OfBools true false true ↔ _
  rw [tupleType4OfBools_inj, decide_eq_true_iff,
    decide_adj_eq_false_iff f (by decide), decide_eq_true_iff]

/-- The strictly increasing 4-tuple of outer cluster indices of a type `1+1+1+1` tuple. -/
def clusterIdxEmb {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t1111) :
    Fin 4 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ clusterIdx (f i)) <| by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t1111_iff f).mp h
    exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact h01
      · exact h12
      · exact h23

/-- Evaluation of `clusterIdxEmb`. -/
@[simp]
lemma clusterIdxEmb_apply {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t1111)
    (i : Fin 4) : clusterIdxEmb f h i = clusterIdx (f i) := by rfl

/-- The strictly increasing 4-tuple of inner indices associated to a type `4` tuple. -/
def innerIdxEmb {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t4) :
    Fin 4 ↪o Fin N :=
  OrderEmbedding.ofStrictMono (fun i ↦ innerIdx (f i)) <| by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t4_iff f).mp h
    exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
      fin_cases i
      · exact innerIdx_lt_of_eq (f.strictMono (by decide)) h01
      · exact innerIdx_lt_of_eq (f.strictMono (by decide)) h12
      · exact innerIdx_lt_of_eq (f.strictMono (by decide)) h23

/-- Evaluation of `innerIdxEmb`. -/
@[simp]
lemma innerIdxEmb_apply {N : ℕ} (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t4)
    (i : Fin 4) : innerIdxEmb f h i = innerIdx (f i) := by rfl

/-! ### 2. Sign Classification of 4-Tuples (Lemma 4.3) -/

private lemma realSign_pointDividedDiff_of_interp_lt {q : Fin 4 → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) (i : Fin 4) {P : Polynomial ℝ}
    (hdeg : P.degree < ((3 : ℕ) : WithBot ℕ))
    (hval : ∀ j : Fin 3, P.eval (q (i.succAbove j)).1 = (q (i.succAbove j)).2)
    (hlt : (q i).2 < P.eval (q i).1) :
    realSign (pointDividedDiff q) = (-1 : ℤ) ^ (4 - i.val) := by
  have hrem := eval_sub_interp_eq_pointDividedDiff_mul_prod (k := 3) hx.injective i hdeg hval
  have hsgn : realSign ((q i).2 - P.eval (q i).1) =
      realSign (pointDividedDiff q) * (-1 : ℤ) ^ (3 - i.val) := by
    rw [hrem, realSign_mul, realSign_prod_sub_succAbove hx i]
  rw [realSign_of_neg (sub_neg.mpr hlt)] at hsgn
  have hmul := congrArg (· * (-1 : ℤ) ^ (3 - i.val)) hsgn
  rw [mul_assoc, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, mul_one] at hmul
  rw [← hmul, show 4 - i.val = 3 - i.val + 1 by have := i.isLt; omega, pow_succ]; ring

private lemma realSign_pointDividedDiff_of_interp_gt {q : Fin 4 → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) (i : Fin 4) {P : Polynomial ℝ}
    (hdeg : P.degree < ((3 : ℕ) : WithBot ℕ))
    (hval : ∀ j : Fin 3, P.eval (q (i.succAbove j)).1 = (q (i.succAbove j)).2)
    (hgt : P.eval (q i).1 < (q i).2) :
    realSign (pointDividedDiff q) = (-1 : ℤ) ^ (3 - i.val) := by
  have hrem := eval_sub_interp_eq_pointDividedDiff_mul_prod (k := 3) hx.injective i hdeg hval
  have hsgn : realSign ((q i).2 - P.eval (q i).1) =
      realSign (pointDividedDiff q) * (-1 : ℤ) ^ (3 - i.val) := by
    rw [hrem, realSign_mul, realSign_prod_sub_succAbove hx i]
  rw [realSign_of_pos (sub_pos.mpr hgt)] at hsgn
  have hmul := congrArg (· * (-1 : ℤ) ^ (3 - i.val)) hsgn
  rw [mul_assoc, ← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow, mul_one, one_mul] at hmul
  exact hmul.symm

private lemma poly_eval_sub_lt_of_deriv_lt {P : Polynomial ℝ} {a b M : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Ioo a b, (Polynomial.derivative P).eval t < M) :
    P.eval b - P.eval a < M * (b - a) := by
  obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope (fun t ↦ P.eval t) hab
    P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
  rw [(P.hasDerivAt ξ).deriv] at hs
  have hlt := hderiv ξ hξ
  rw [hs, div_lt_iff₀ (sub_pos.mpr hab)] at hlt
  exact hlt

private lemma poly_eval_sub_ge_of_deriv_ge {P : Polynomial ℝ} {a b M : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Ioo a b, M ≤ (Polynomial.derivative P).eval t) :
    M * (b - a) ≤ P.eval b - P.eval a := by
  obtain ⟨ξ, hξ, hs⟩ := exists_deriv_eq_slope (fun t ↦ P.eval t) hab
    P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
  rw [(P.hasDerivAt ξ).deriv] at hs
  have hge := hderiv ξ hξ
  rw [hs, le_div_iff₀ (sub_pos.mpr hab)] at hge
  exact hge

private lemma poly_deriv_affine_of_degree_lt_three {P : Polynomial ℝ}
    (hdeg : P.degree < ((3 : ℕ) : WithBot ℕ)) (t : ℝ) :
    (Polynomial.derivative P).eval t =
      (Polynomial.derivative P).coeff 1 * t + (Polynomial.derivative P).coeff 0 := by
  have hnat : (Polynomial.derivative P).natDegree ≤ 1 := by
    have hP : P.natDegree ≤ 2 := by
      rcases eq_or_ne P 0 with rfl | hne
      · simp
      · rw [Polynomial.degree_eq_natDegree hne] at hdeg
        exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg)
    exact (Polynomial.natDegree_derivative_le P).trans (by omega)
  have heq : Polynomial.derivative P =
      C ((Polynomial.derivative P).coeff 1) * X + C ((Polynomial.derivative P).coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (by omega : (Polynomial.derivative P).natDegree < n + 2)]
      simp
  rw [heq]; simp

private lemma interp3_degree_lt {x y : Fin 3 → ℝ} (hx : Function.Injective x) :
    (Lagrange.interpolate Finset.univ x y).degree < ((3 : ℕ) : WithBot ℕ) := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin 3))) y hx.injOn

private lemma realSign_t1111 {N : ℕ} {p : Fin N → ℝ × ℝ} {A δ : ℝ}
    (hclose : ∀ idx, |(nextPointSet p A idx).1 - (p (clusterIdx idx)).1| < δ ∧
      |(nextPointSet p A idx).2 - (p (clusterIdx idx)).2| < δ)
    (hdelta : ∀ q : Fin N → ℝ × ℝ,
      (∀ i, |(q i).1 - (p i).1| < δ ∧ |(q i).2 - (p i).2| < δ) →
      StrictMono (fun i ↦ (q i).1) ∧ IsKGeneralPosition 3 q ∧
      ∀ g : Fin 4 ↪o Fin N,
        realSign (pointDividedDiff (q ∘ g)) = realSign (pointDividedDiff (p ∘ g)))
    (f : Fin 4 ↪o Fin (N * N)) (hf : tupleType4 f = .t1111) :
    realSign (pointDividedDiff (nextPointSet p A ∘ f)) =
      realSign (pointDividedDiff (p ∘ clusterIdxEmb f hf)) := by
  classical
  let g := clusterIdxEmb f hf
  let q : Fin N → ℝ × ℝ := fun i ↦
    if h : ∃ j : Fin 4, g j = i then nextPointSet p A (f h.choose) else p i
  have hδpos : 0 < δ := (abs_nonneg _).trans_lt (hclose (f 0)).1
  have hq_close : ∀ i : Fin N, |(q i).1 - (p i).1| < δ ∧ |(q i).2 - (p i).2| < δ := fun i ↦ by
    dsimp only [q]
    split_ifs with h
    · have hc : clusterIdx (f h.choose) = i := h.choose_spec
      simpa only [hc] using hclose (f h.choose)
    · simp [hδpos]
  have hq_eq : q ∘ g = nextPointSet p A ∘ f := by
    funext j
    dsimp only [Function.comp_apply, q]
    have hex : ∃ k : Fin 4, g k = g j := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    rw [g.injective hex.choose_spec]
  rw [← hq_eq]
  exact (hdelta q hq_close).2.2 g

private lemma realSign_t4 {N : ℕ} {p : Fin N → ℝ × ℝ} {A : ℝ} (hA : 0 < A)
    (hx : StrictMono (fun i ↦ (p i).1))
    (f : Fin 4 ↪o Fin (N * N)) (hf : tupleType4 f = .t4) :
    realSign (pointDividedDiff (nextPointSet p A ∘ f)) =
      realSign (pointDividedDiff (p ∘ innerIdxEmb f hf)) := by
  obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t4_iff f).mp hf
  set c := clusterIdx (f 0)
  have hc : ∀ j : Fin 4, clusterIdx (f j) = c := fun j ↦ by
    fin_cases j
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact (h01.trans (h12.trans h23)).symm
  set ε := clusterEps A
  have hε : 0 < ε := clusterEps_pos hA
  let g := innerIdxEmb f hf
  let r : Fin 4 → ℝ × ℝ := p ∘ g
  let rAff : Fin 4 → ℝ × ℝ :=
    fun j ↦ (ε * (r j).1 + ((p c).1 - ε), ε ^ 2 * (r j).2 + (p c).2)
  have hrAff_x : Function.Injective (fun j ↦ (rAff j).1) := fun i j hij ↦ by
    dsimp only [rAff] at hij
    have : (r i).1 = (r j).1 := by
      have hmul : ε * ((r i).1 - (r j).1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hε.ne')
    exact (hx.comp g.strictMono).injective this
  let Q : Polynomial ℝ := C A * X ^ 2 - C (A * (p c).1 ^ 2)
  have hQ_deg : Q.degree < ((3 : ℕ) : WithBot ℕ) := by
    have h1 : (C A * X ^ 2).degree ≤ (2 : WithBot ℕ) :=
      (Polynomial.degree_mul_le _ _).trans <|
        (add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow 2).le).trans_eq rfl
    have h2 : (C (A * (p c).1 ^ 2)).degree ≤ (2 : WithBot ℕ) :=
      Polynomial.degree_C_le.trans (by decide)
    exact ((Polynomial.degree_sub_le _ _).trans (max_le h1 h2)).trans_lt (by decide)
  have hfn : nextPointSet p A ∘ f = fun j ↦ ((rAff j).1, (rAff j).2 + Q.eval (rAff j).1) := by
    funext j
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_apply, nextPointSet_apply, hc j, clusterPoint_fst, rAff, r, g,
        innerIdxEmb_apply]; ring
    · simp only [Function.comp_apply, nextPointSet_apply, hc j, clusterPoint_snd, clusterQuad_def,
        rAff, r, g, innerIdxEmb_apply, Q, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; ring
  rw [hfn, pointDividedDiff_add_poly hrAff_x hQ_deg,
    pointDividedDiff_affine (k := 3) (by decide) r hε.ne' ((p c).1 - ε) (ε ^ 2) (p c).2,
    realSign_mul_of_pos_left (by positivity : 0 < ε ^ 2 / ε ^ 3)]

private noncomputable def interp3SuccAbove (q : Fin 4 → ℝ × ℝ) (i : Fin 4) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ
    (fun j : Fin 3 ↦ (q (i.succAbove j)).1) (fun j : Fin 3 ↦ (q (i.succAbove j)).2)

private lemma interp3SuccAbove_spec {q : Fin 4 → ℝ × ℝ} (hx : StrictMono (fun j ↦ (q j).1))
    (i : Fin 4) :
    (interp3SuccAbove q i).degree < ((3 : ℕ) : WithBot ℕ) ∧
      ∀ j : Fin 3, (interp3SuccAbove q i).eval (q (i.succAbove j)).1 = (q (i.succAbove j)).2 :=
  let hxi : Function.Injective (fun j : Fin 3 ↦ (q (i.succAbove j)).1) :=
    hx.injective.comp Fin.succAbove_right_injective
  ⟨interp3_degree_lt hxi, fun j ↦ Lagrange.eval_interpolate_at_node _ hxi.injOn (mem_univ j)⟩

private lemma realSign_of_slope_ge_lt {q : Fin 4 → ℝ × ℝ} {A : ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) (i : Fin 4) (m : Fin 3)
    (hpar : ∀ t ∈ Set.Ioo (min (q i).1 (q (i.succAbove m)).1)
        (max (q i).1 (q (i.succAbove m)).1),
      A ≤ (Polynomial.derivative (interp3SuccAbove q i)).eval t)
    (hline : ((q (i.succAbove m)).2 - (q i).2) / ((q (i.succAbove m)).1 - (q i).1) < A) :
    realSign (pointDividedDiff q) =
      if i.succAbove m < i then (-1 : ℤ) ^ (4 - i.val) else (-1 : ℤ) ^ (3 - i.val) := by
  obtain ⟨hdeg, hval⟩ := interp3SuccAbove_spec hx i
  have hm := hval m
  split_ifs with hmi
  · have hlt_x : (q (i.succAbove m)).1 < (q i).1 := hx hmi
    have hge := poly_eval_sub_ge_of_deriv_ge hlt_x fun t ht ↦
      hpar t (by rw [min_eq_right hlt_x.le, max_eq_left hlt_x.le]; exact ht)
    have hline' : ((q i).2 - (q (i.succAbove m)).2) / ((q i).1 - (q (i.succAbove m)).1) < A := by
      rwa [show ((q i).2 - (q (i.succAbove m)).2) / ((q i).1 - (q (i.succAbove m)).1) =
        ((q (i.succAbove m)).2 - (q i).2) / ((q (i.succAbove m)).1 - (q i).1) by
          rw [← neg_div_neg_eq]; ring]
    have hlt := (div_lt_iff₀ (sub_pos.mpr hlt_x)).mp hline'
    exact realSign_pointDividedDiff_of_interp_lt hx i hdeg hval (by linarith)
  · have him : i < i.succAbove m := lt_of_le_of_ne (not_lt.mp hmi) (Fin.succAbove_ne i m).symm
    have hlt_x : (q i).1 < (q (i.succAbove m)).1 := hx him
    have hge := poly_eval_sub_ge_of_deriv_ge hlt_x fun t ht ↦
      hpar t (by rw [min_eq_left hlt_x.le, max_eq_right hlt_x.le]; exact ht)
    have hlt := (div_lt_iff₀ (sub_pos.mpr hlt_x)).mp hline
    exact realSign_pointDividedDiff_of_interp_gt hx i hdeg hval (by linarith)

private lemma realSign_of_slope_lt_ge {q : Fin 4 → ℝ × ℝ} {A : ℝ}
    (hx : StrictMono (fun i ↦ (q i).1)) (i : Fin 4) (m : Fin 3)
    (hpar : ∀ t ∈ Set.Ioo (min (q i).1 (q (i.succAbove m)).1)
        (max (q i).1 (q (i.succAbove m)).1),
      (Polynomial.derivative (interp3SuccAbove q i)).eval t < A)
    (hline : A ≤ ((q (i.succAbove m)).2 - (q i).2) / ((q (i.succAbove m)).1 - (q i).1)) :
    realSign (pointDividedDiff q) =
      if i.succAbove m < i then (-1 : ℤ) ^ (3 - i.val) else (-1 : ℤ) ^ (4 - i.val) := by
  obtain ⟨hdeg, hval⟩ := interp3SuccAbove_spec hx i
  have hm := hval m
  split_ifs with hmi
  · have hlt_x : (q (i.succAbove m)).1 < (q i).1 := hx hmi
    have hlt := poly_eval_sub_lt_of_deriv_lt hlt_x fun t ht ↦
      hpar t (by rw [min_eq_right hlt_x.le, max_eq_left hlt_x.le]; exact ht)
    have hline' : A ≤ ((q i).2 - (q (i.succAbove m)).2) / ((q i).1 - (q (i.succAbove m)).1) := by
      rwa [show ((q i).2 - (q (i.succAbove m)).2) / ((q i).1 - (q (i.succAbove m)).1) =
        ((q (i.succAbove m)).2 - (q i).2) / ((q (i.succAbove m)).1 - (q i).1) by
          rw [← neg_div_neg_eq]; ring]
    have hge := (le_div_iff₀ (sub_pos.mpr hlt_x)).mp hline'
    exact realSign_pointDividedDiff_of_interp_gt hx i hdeg hval (by linarith)
  · have him : i < i.succAbove m := lt_of_le_of_ne (not_lt.mp hmi) (Fin.succAbove_ne i m).symm
    have hlt_x : (q i).1 < (q (i.succAbove m)).1 := hx him
    have hlt := poly_eval_sub_lt_of_deriv_lt hlt_x fun t ht ↦
      hpar t (by rw [min_eq_left hlt_x.le, max_eq_right hlt_x.le]; exact ht)
    have hge := (le_div_iff₀ (sub_pos.mpr hlt_x)).mp hline
    exact realSign_pointDividedDiff_of_interp_lt hx i hdeg hval (by linarith)

private lemma realSign_t22 {N : ℕ} {p : Fin N → ℝ × ℝ} {A : ℝ}
    (hstrict : StrictMono (fun idx ↦ (nextPointSet p A idx).1))
    (hinter_line : ∀ u v : Fin (N * N), clusterIdx u ≠ clusterIdx v →
      ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
        ((nextPointSet p A v).1 - (nextPointSet p A u).1) < A)
    (hintra_line : ∀ u v : Fin (N * N), u ≠ v → clusterIdx u = clusterIdx v →
      A ≤ ((nextPointSet p A v).2 - (nextPointSet p A u).2) /
        ((nextPointSet p A v).1 - (nextPointSet p A u).1))
    (f : Fin 4 ↪o Fin (N * N)) (hf : tupleType4 f = .t22) :
    realSign (pointDividedDiff (nextPointSet p A ∘ f)) = 1 := by
  obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t22_iff f).mp hf
  let q := nextPointSet p A ∘ f
  have hxq : StrictMono (fun i ↦ (q i).1) := hstrict.comp f.strictMono
  set P := interp3SuccAbove q 3
  obtain ⟨hP_deg, hP_val⟩ := interp3SuccAbove_spec hxq 3
  have hP0 : P.eval (q 0).1 = (q 0).2 := by
    simpa only [show (3 : Fin 4).succAbove 0 = 0 by decide] using hP_val 0
  have hP1 : P.eval (q 1).1 = (q 1).2 := by
    simpa only [show (3 : Fin 4).succAbove 1 = 1 by decide] using hP_val 1
  have hP2 : P.eval (q 2).1 = (q 2).2 := by
    simpa only [show (3 : Fin 4).succAbove 2 = 2 by decide] using hP_val 2
  have hx01 : (q 0).1 < (q 1).1 := hxq (by decide)
  have hx12 : (q 1).1 < (q 2).1 := hxq (by decide)
  have hx23 : (q 2).1 < (q 3).1 := hxq (by decide)
  obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_deriv_eq_slope (fun t ↦ P.eval t) hx01
    P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
  obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_deriv_eq_slope (fun t ↦ P.eval t) hx12
    P.differentiable.continuous.continuousOn P.differentiable.differentiableOn
  rw [hP0, hP1, (P.hasDerivAt ξ₁).deriv] at hs₁
  rw [hP1, hP2, (P.hasDerivAt ξ₂).deriv] at hs₂
  have hgeA : A ≤ (Polynomial.derivative P).eval ξ₁ := by
    rw [hs₁]; exact hintra_line (f 0) (f 1) (f.injective.ne (by decide)) h01
  have hltA : (Polynomial.derivative P).eval ξ₂ < A := by
    rw [hs₂]; exact hinter_line (f 1) (f 2) h12.ne
  have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hcoeff_neg : (Polynomial.derivative P).coeff 1 < 0 := by
    have h1 := poly_deriv_affine_of_degree_lt_three hP_deg ξ₁
    have h2 := poly_deriv_affine_of_degree_lt_three hP_deg ξ₂
    nlinarith
  have hderiv_lt : ∀ t ∈ Set.Ioo (q 2).1 (q 3).1, (Polynomial.derivative P).eval t < A :=
    fun t ht ↦ by
      have hξ2t : ξ₂ < t := hξ₂.2.trans ht.1
      have h2 := poly_deriv_affine_of_degree_lt_three hP_deg ξ₂
      have ht' := poly_deriv_affine_of_degree_lt_three hP_deg t
      nlinarith
  have hP23 : P.eval (q 3).1 - (q 2).2 < A * ((q 3).1 - (q 2).1) := by
    rw [← hP2]; exact poly_eval_sub_lt_of_deriv_lt hx23 hderiv_lt
  have hline23 : A * ((q 3).1 - (q 2).1) ≤ (q 3).2 - (q 2).2 :=
    (le_div_iff₀ (sub_pos.mpr hx23)).mp (hintra_line (f 2) (f 3) (f.injective.ne (by decide)) h23)
  simpa using realSign_pointDividedDiff_of_interp_gt hxq 3 hP_deg hP_val (by linarith)

/-- **Lemma 4.3**: for sufficiently large `A ≥ 4`, the cluster construction
`nextPointSet p A` preserves strictly increasing $x$-coordinates and $3$-general position, and the
sign of every 4-tuple is completely determined by its cluster type (matching `p` for types
`1+1+1+1` and `4`, equal to `-1` for types `3+1`, `1+3`, `1+2+1`, and equal to `+1` for types
`1+1+2`, `2+1+1`, `2+2`). -/
theorem lemma_type_signs {N : ℕ} (hN : 3 ≤ N) {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition 3 p)
    (hp : ∀ i, (p i).1 ∈ Set.Icc (1 : ℝ) (19 / 10) ∧ (p i).2 ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A₁ : ℝ, 4 ≤ A₁ ∧ ∀ A : ℝ, A₁ ≤ A →
      StrictMono (fun idx ↦ (nextPointSet p A idx).1) ∧
      IsKGeneralPosition 3 (nextPointSet p A) ∧
      (∀ (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t1111),
        tupleSign 3 (nextPointSet p A ∘ f) = tupleSign 3 (p ∘ clusterIdxEmb f h)) ∧
      (∀ (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t4),
        tupleSign 3 (nextPointSet p A ∘ f) = tupleSign 3 (p ∘ innerIdxEmb f h)) ∧
      (∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t31 ∨ tupleType4 f = .t13 →
        tupleSign 3 (nextPointSet p A ∘ f) = -1) ∧
      (∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t112 ∨ tupleType4 f = .t211 →
        tupleSign 3 (nextPointSet p A ∘ f) = 1) ∧
      (∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t121 →
        tupleSign 3 (nextPointSet p A ∘ f) = -1) ∧
      (∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t22 →
        tupleSign 3 (nextPointSet p A ∘ f) = 1) := by
  obtain ⟨δ, hδ, hdelta⟩ := exists_perturbation_delta hx hgp
  obtain ⟨A₀, hA₀, hslope⟩ := slope_lemma hN hx hp
  refine ⟨max A₀ (6 / δ + 1), hA₀.trans (le_max_left _ _), fun A hA ↦ ?_⟩
  have hAA₀ : A₀ ≤ A := (le_max_left _ _).trans hA
  have hAδ : 6 / δ + 1 ≤ A := (le_max_right _ _).trans hA
  have hApos : 0 < A := by linarith
  have h6A_lt : 6 / A < δ := by
    rw [div_lt_iff₀ hApos]
    have h1 : 6 / δ < A := by linarith
    rw [div_lt_iff₀ hδ, mul_comm] at h1; linarith
  obtain ⟨hstrict, hxIcc, hclose_le, hinter_par, hinter_line, hintra_par, hintra_line⟩ :=
    hslope A hAA₀
  have hclose : ∀ idx, |(nextPointSet p A idx).1 - (p (clusterIdx idx)).1| < δ ∧
      |(nextPointSet p A idx).2 - (p (clusterIdx idx)).2| < δ := fun idx ↦
    ⟨(hclose_le idx).1.trans_lt h6A_lt, (hclose_le idx).2.trans_lt h6A_lt⟩
  have hIoo : ∀ {a b : Fin (N * N)} {t : ℝ},
      t ∈ Set.Ioo (min (nextPointSet p A a).1 (nextPointSet p A b).1)
        (max (nextPointSet p A a).1 (nextPointSet p A b).1) → t ∈ Set.Icc (1 : ℝ) 2 :=
    fun {a b _} ht ↦
      ⟨(le_min (hxIcc a).1 (hxIcc b).1).trans ht.1.le,
        ht.2.le.trans (max_le (hxIcc a).2 (hxIcc b).2)⟩
  have hsgn_t1111 : ∀ (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t1111),
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) =
        realSign (pointDividedDiff (p ∘ clusterIdxEmb f h)) :=
    fun f h ↦ realSign_t1111 hclose hdelta f h
  have hsgn_t4 : ∀ (f : Fin 4 ↪o Fin (N * N)) (h : tupleType4 f = .t4),
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) =
        realSign (pointDividedDiff (p ∘ innerIdxEmb f h)) :=
    fun f h ↦ realSign_t4 hApos hx f h
  have hsgn_t31 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t31 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = -1 := fun f hf ↦ by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t31_iff f).mp hf
    simpa using realSign_of_slope_ge_lt (q := nextPointSet p A ∘ f) (hstrict.comp f.strictMono) 3 2
      (fun t ht ↦ hintra_par (fun j ↦ f ((3 : Fin 4).succAbove j))
        (f.injective.comp Fin.succAbove_right_injective) h01 h12 t (hIoo ht))
      (hinter_line (f 3) (f 2) h23.ne')
  have hsgn_t13 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t13 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = -1 := fun f hf ↦ by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t13_iff f).mp hf
    simpa using realSign_of_slope_ge_lt (q := nextPointSet p A ∘ f) (hstrict.comp f.strictMono) 0 0
      (fun t ht ↦ hintra_par (fun j ↦ f ((0 : Fin 4).succAbove j))
        (f.injective.comp Fin.succAbove_right_injective) h12 h23 t (hIoo ht))
      (hinter_line (f 0) (f 1) h01.ne)
  have hsgn_t112 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t112 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = 1 := fun f hf ↦ by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t112_iff f).mp hf
    have hsm : StrictMono (fun j : Fin 3 ↦ clusterIdx (f ((3 : Fin 4).succAbove j))) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        · exact h01
        · exact h12
    simpa using realSign_of_slope_lt_ge (q := nextPointSet p A ∘ f) (hstrict.comp f.strictMono) 3 2
      (fun t ht ↦ hinter_par _ hsm.injective t (hIoo ht))
      (hintra_line (f 3) (f 2) (f.injective.ne (by decide)) h23.symm)
  have hsgn_t211 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t211 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = 1 := fun f hf ↦ by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t211_iff f).mp hf
    have hsm : StrictMono (fun j : Fin 3 ↦ clusterIdx (f ((0 : Fin 4).succAbove j))) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        · exact h12
        · exact h23
    simpa using realSign_of_slope_lt_ge (q := nextPointSet p A ∘ f) (hstrict.comp f.strictMono) 0 0
      (fun t ht ↦ hinter_par _ hsm.injective t (hIoo ht))
      (hintra_line (f 0) (f 1) (f.injective.ne (by decide)) h01)
  have hsgn_t121 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t121 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = -1 := fun f hf ↦ by
    obtain ⟨h01, h12, h23⟩ := (tupleType4_eq_t121_iff f).mp hf
    have hsm : StrictMono (fun j : Fin 3 ↦ clusterIdx (f ((2 : Fin 4).succAbove j))) :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        · exact h01
        · exact h12 ▸ h23
    simpa using realSign_of_slope_lt_ge (q := nextPointSet p A ∘ f) (hstrict.comp f.strictMono) 2 1
      (fun t ht ↦ hinter_par _ hsm.injective t (hIoo ht))
      (hintra_line (f 2) (f 1) (f.injective.ne (by decide)) h12.symm)
  have hsgn_t22 : ∀ f : Fin 4 ↪o Fin (N * N), tupleType4 f = .t22 →
      realSign (pointDividedDiff (nextPointSet p A ∘ f)) = 1 :=
    fun f hf ↦ realSign_t22 hstrict hinter_line hintra_line f hf
  have hgp' : IsKGeneralPosition 3 (nextPointSet p A) :=
    (isKGeneralPosition_iff_pointDividedDiff_ne_zero hstrict.injective).mpr fun f hzero ↦ by
      have hr0 : realSign (pointDividedDiff (nextPointSet p A ∘ f)) = 0 := by
        rw [hzero, realSign_zero]
      cases hty : tupleType4 f with
      | t1111 =>
        rw [hsgn_t1111 f hty] at hr0
        exact (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mp hgp
          (clusterIdxEmb f hty) (realSign_eq_zero_iff.mp hr0)
      | t4 =>
        rw [hsgn_t4 f hty] at hr0
        exact (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mp hgp
          (innerIdxEmb f hty) (realSign_eq_zero_iff.mp hr0)
      | t31 => rw [hsgn_t31 f hty] at hr0; norm_num at hr0
      | t13 => rw [hsgn_t13 f hty] at hr0; norm_num at hr0
      | t112 => rw [hsgn_t112 f hty] at hr0; norm_num at hr0
      | t211 => rw [hsgn_t211 f hty] at hr0; norm_num at hr0
      | t121 => rw [hsgn_t121 f hty] at hr0; norm_num at hr0
      | t22 => rw [hsgn_t22 f hty] at hr0; norm_num at hr0
  have hts : ∀ f : Fin 4 ↪o Fin (N * N),
      tupleSign 3 (nextPointSet p A ∘ f) = realSign (pointDividedDiff (nextPointSet p A ∘ f)) :=
    fun f ↦ tupleSign_eq_realSign_pointDividedDiff (p := nextPointSet p A ∘ f)
      (hstrict.comp f.strictMono) (hgp'.comp_orderEmb f)
  refine ⟨hstrict, hgp', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rw [hts f, hsgn_t1111 f hf,
      ← tupleSign_eq_realSign_pointDividedDiff (p := p ∘ clusterIdxEmb f hf)
        (hx.comp (clusterIdxEmb f hf).strictMono) (hgp.comp_orderEmb (clusterIdxEmb f hf))]
  · intro f hf
    rw [hts f, hsgn_t4 f hf,
      ← tupleSign_eq_realSign_pointDividedDiff (p := p ∘ innerIdxEmb f hf)
        (hx.comp (innerIdxEmb f hf).strictMono) (hgp.comp_orderEmb (innerIdxEmb f hf))]
  · rintro f (hf | hf)
    · rw [hts f, hsgn_t31 f hf]
    · rw [hts f, hsgn_t13 f hf]
  · rintro f (hf | hf)
    · rw [hts f, hsgn_t112 f hf]
    · rw [hts f, hsgn_t211 f hf]
  · intro f hf; rw [hts f, hsgn_t121 f hf]
  · intro f hf; rw [hts f, hsgn_t22 f hf]

/-! ### 3. Combinatorial Case Analysis and Inductive Lower Bound -/

private lemma not_isKthOrderMonotone_of_opposite_signs {M N : ℕ} {p : Fin N → ℝ × ℝ}
    (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition 3 p)
    {g : Fin M ↪o Fin N} (hm : IsKthOrderMonotone 3 (p ∘ g))
    {f₁ f₂ : Fin 4 ↪o Fin N}
    (hf₁ : ∀ j, f₁ j ∈ Set.range g) (hf₂ : ∀ j, f₂ j ∈ Set.range g)
    (hs₁ : tupleSign 3 (p ∘ f₁) = 1) (hs₂ : tupleSign 3 (p ∘ f₂) = -1) : False := by
  have pull : ∀ f : Fin 4 ↪o Fin N, (∀ j, f j ∈ Set.range g) →
      ∃ e : Fin 4 ↪o Fin M, g ∘ e = f := fun f hf ↦ by
    choose e he using hf
    have he_sm : StrictMono e := fun a b hab ↦
      g.lt_iff_lt.mp (by rw [he a, he b]; exact f.strictMono hab)
    exact ⟨OrderEmbedding.ofStrictMono e he_sm, funext he⟩
  obtain ⟨e₁, he₁⟩ := pull f₁ hf₁
  obtain ⟨e₂, he₂⟩ := pull f₂ hf₂
  have h1 : 0 < pointDividedDiff (p ∘ f₁) := by
    rw [tupleSign_eq_realSign_pointDividedDiff (p := p ∘ f₁) (hx.comp f₁.strictMono)
      (hgp.comp_orderEmb f₁), realSign_eq_one_iff] at hs₁
    exact hs₁
  have h2 : pointDividedDiff (p ∘ f₂) < 0 := by
    rw [tupleSign_eq_realSign_pointDividedDiff (p := p ∘ f₂) (hx.comp f₂.strictMono)
      (hgp.comp_orderEmb f₂), realSign_eq_neg_one_iff] at hs₂
    exact hs₂
  rcases (isKthOrderMonotone_iff_pointDividedDiff (p := p ∘ g) (hx.comp g.strictMono)).mp hm
    with hpos | hneg
  · have := hpos e₂
    rw [show (p ∘ g) ∘ e₂ = p ∘ f₂ by rw [Function.comp_assoc, he₂]] at this; linarith
  · have := hneg e₁
    rw [show (p ∘ g) ∘ e₁ = p ∘ f₁ by rw [Function.comp_assoc, he₁]] at this; linarith

private lemma monotone_of_same_realSign {M N₁ N₂ : ℕ} {p₁ : Fin N₁ → ℝ × ℝ} {p₂ : Fin N₂ → ℝ × ℝ}
    (hx₁ : StrictMono (fun i ↦ (p₁ i).1)) (hgp₁ : IsKGeneralPosition 3 p₁)
    (hx₂ : StrictMono (fun i ↦ (p₂ i).1))
    {g₁ : Fin M ↪o Fin N₁} {g₂ : Fin M ↪o Fin N₂}
    (hm₁ : IsKthOrderMonotone 3 (p₁ ∘ g₁))
    (hsgn : ∀ f : Fin 4 ↪o Fin M,
      realSign (pointDividedDiff (p₁ ∘ (f.trans g₁))) =
        realSign (pointDividedDiff (p₂ ∘ (f.trans g₂)))) :
    IsKthOrderMonotone 3 (p₂ ∘ g₂) := by
  rw [isKthOrderMonotone_iff_pointDividedDiff (p := p₂ ∘ g₂) (hx₂.comp g₂.strictMono)]
  rcases (isKthOrderMonotone_iff_pointDividedDiff (p := p₁ ∘ g₁) (hx₁.comp g₁.strictMono)).mp hm₁
    with hpos | hneg
  · refine Or.inl fun f ↦ ?_
    have hne := (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx₁.injective).mp hgp₁
      (f.trans g₁)
    have hpos' : 0 < pointDividedDiff (p₁ ∘ (f.trans g₁)) := lt_of_le_of_ne (hpos f) hne.symm
    have hs := hsgn f; rw [realSign_of_pos hpos'] at hs
    exact (realSign_eq_one_iff.mp hs.symm).le
  · refine Or.inr fun f ↦ ?_
    have hne := (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx₁.injective).mp hgp₁
      (f.trans g₁)
    have hneg' : pointDividedDiff (p₁ ∘ (f.trans g₁)) < 0 := lt_of_le_of_ne (hneg f) hne
    have hs := hsgn f; rw [realSign_of_neg hneg'] at hs
    exact (realSign_eq_neg_one_iff.mp hs.symm).le

private lemma exists_two_lt_of_two_le_card {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : 2 ≤ s.card) : ∃ x ∈ s, ∃ y ∈ s, x < y := by
  let emb := s.orderEmbOfFin (rfl : s.card = s.card)
  refine ⟨emb ⟨0, by omega⟩, orderEmbOfFin_mem s rfl _,
    emb ⟨1, by omega⟩, orderEmbOfFin_mem s rfl _, emb.strictMono (by simp)⟩

private lemma exists_three_lt_of_three_le_card {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : 3 ≤ s.card) : ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z := by
  let emb := s.orderEmbOfFin (rfl : s.card = s.card)
  refine ⟨emb ⟨0, by omega⟩, orderEmbOfFin_mem s rfl _,
    emb ⟨1, by omega⟩, orderEmbOfFin_mem s rfl _,
    emb ⟨2, by omega⟩, orderEmbOfFin_mem s rfl _,
    emb.strictMono (by simp), emb.strictMono (by simp)⟩

private def mkFin4Emb {α : Type*} [LinearOrder α] (u₀ u₁ u₂ u₃ : α)
    (h01 : u₀ < u₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃) : Fin 4 ↪o α :=
  OrderEmbedding.ofStrictMono ![u₀, u₁, u₂, u₃] <|
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> assumption

private lemma mkFin4Emb_range {M N : ℕ} {g : Fin M ↪o Fin N} {u₀ u₁ u₂ u₃ : Fin N}
    {h01 : u₀ < u₁} {h12 : u₁ < u₂} {h23 : u₂ < u₃}
    (h₀ : u₀ ∈ Set.range g) (h₁ : u₁ ∈ Set.range g)
    (h₂ : u₂ ∈ Set.range g) (h₃ : u₃ ∈ Set.range g) :
    ∀ j, mkFin4Emb u₀ u₁ u₂ u₃ h01 h12 h23 j ∈ Set.range g := fun j ↦ by
  fin_cases j <;> assumption

private lemma lt_of_clusterIdx_lt {N : ℕ} {u v : Fin (N * N)} (h : clusterIdx u < clusterIdx v) :
    u < v := lt_iff_clusterIdx_innerIdx.mpr (Or.inl h)

/-- **Inductive step for Section 4**: squaring the point set size increases the largest third-order
monotone subset bound by at most `2` (from `≤ m` to `≤ m + 2`). -/
theorem exists_pointSet_no_thirdOrderMonotone_step {m N : ℕ} (hm : 1 ≤ m) (hN : 3 ≤ N)
    {p : Fin N → ℝ × ℝ} (hx : StrictMono (fun i ↦ (p i).1)) (hgp : IsKGeneralPosition 3 p)
    (hno : ¬ ∃ g : Fin (m + 1) ↪o Fin N, IsKthOrderMonotone 3 (p ∘ g)) :
    ∃ p' : Fin (N * N) → ℝ × ℝ, StrictMono (fun i ↦ (p' i).1) ∧ IsKGeneralPosition 3 p' ∧
      ¬ ∃ g : Fin (m + 3) ↪o Fin (N * N), IsKthOrderMonotone 3 (p' ∘ g) := by
  classical
  obtain ⟨pn, hxn, hgpn, hpn_box, hpn_sgn⟩ := exists_normalized_pointSet (by omega) hx hgp
  have hno_n : ∀ {k : ℕ}, m + 1 ≤ k →
      ¬ ∃ g : Fin k ↪o Fin N, IsKthOrderMonotone 3 (pn ∘ g) := fun {k} hk ⟨g, hgm⟩ ↦ by
    let ι : Fin (m + 1) ↪o Fin k := Fin.castLEOrderEmb hk
    let ig : Fin (m + 1) ↪o Fin N := ι.trans g
    have hgm_ig : IsKthOrderMonotone 3 (pn ∘ ig) := hgm.comp_orderEmb ι
    exact hno ⟨ig, monotone_of_same_realSign hxn hgpn hx (g₁ := ig) (g₂ := ig)
      hgm_ig (fun f ↦ hpn_sgn (f.trans ig))⟩
  obtain ⟨A₁, _, hA₁⟩ := lemma_type_signs hN hxn hgpn hpn_box
  obtain ⟨hstrict, hgp', ht1111, ht4, ht31_13, ht112_211, ht121, ht22⟩ := hA₁ A₁ le_rfl
  set p' := nextPointSet pn A₁
  refine ⟨p', hstrict, hgp', ?_⟩
  rintro ⟨g, hgm⟩
  let S : Finset (Fin (N * N)) := univ.image g
  have hScard : S.card = m + 3 := by
    rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin]
  have hS_range : ∀ u ∈ S, u ∈ Set.range g := fun u hu ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu; exact ⟨i, rfl⟩
  let C : Finset (Fin N) := S.image clusterIdx
  let fiber : Fin N → Finset (Fin (N * N)) := fun c ↦ S.filter (fun u ↦ clusterIdx u = c)
  have hfiber_sub : ∀ c, fiber c ⊆ S := fun _ ↦ filter_subset _ S
  have hfiber_cls : ∀ c u, u ∈ fiber c → clusterIdx u = c := fun _ _ hu ↦ (mem_filter.mp hu).2
  have hfiber_ne : ∀ c ∈ C, (fiber c).Nonempty := fun c hc ↦ by
    obtain ⟨u, huS, rfl⟩ := mem_image.mp hc
    exact ⟨u, mem_filter.mpr ⟨huS, rfl⟩⟩
  have hsum : ∑ c ∈ C, (fiber c).card = m + 3 := by
    rw [← card_biUnion, show C.biUnion fiber = S by
      ext u; simp only [mem_biUnion, C, fiber, mem_image, mem_filter]
      exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨clusterIdx u, ⟨u, hu, rfl⟩, hu, rfl⟩⟩, hScard]
    intro c₁ _ c₂ _ hne
    exact disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmono_of_range : ∀ {K : ℕ} (uEmb : Fin K ↪o Fin (N * N)),
      (∀ i, uEmb i ∈ Set.range g) → IsKthOrderMonotone 3 (p' ∘ uEmb) := fun uEmb huR ↦ by
    choose pre hpre using huR
    have hpre_sm : StrictMono pre := fun i j hij ↦
      g.lt_iff_lt.mp (by rw [hpre i, hpre j]; exact uEmb.strictMono hij)
    rw [show p' ∘ uEmb = (p' ∘ g) ∘ OrderEmbedding.ofStrictMono pre hpre_sm from
      funext fun i ↦ by simp [hpre i]]
    exact hgm.comp_orderEmb _
  have hC_le : C.card ≤ m := by
    by_contra! hCgt
    let cEmb : Fin C.card ↪o Fin N := C.orderEmbOfFin rfl
    have hpick : ∀ i : Fin C.card, ∃ u ∈ S, clusterIdx u = cEmb i := fun i ↦ by
      obtain ⟨u, hu⟩ := hfiber_ne (cEmb i) (orderEmbOfFin_mem C rfl i)
      exact ⟨u, hfiber_sub _ hu, hfiber_cls _ _ hu⟩
    choose pick hpickS hpickC using hpick
    let uEmb : Fin C.card ↪o Fin (N * N) := OrderEmbedding.ofStrictMono pick fun i j hij ↦
      lt_of_clusterIdx_lt (by rw [hpickC i, hpickC j]; exact cEmb.strictMono hij)
    have huC : ∀ i : Fin C.card, clusterIdx (uEmb i) = cEmb i := fun i ↦ hpickC i
    refine hno_n hCgt ⟨cEmb, monotone_of_same_realSign hstrict hgp' hxn
      (hmono_of_range uEmb fun i ↦ hS_range _ (hpickS i)) fun f ↦ ?_⟩
    let fu : Fin 4 ↪o Fin (N * N) := f.trans uEmb
    let fc : Fin 4 ↪o Fin N := f.trans cEmb
    have hfu_cls : ∀ j : Fin 4, clusterIdx (fu j) = fc j := fun j ↦ huC (f j)
    have hty : tupleType4 fu = .t1111 := (tupleType4_eq_t1111_iff fu).mpr
      ⟨by rw [hfu_cls, hfu_cls]; exact fc.strictMono (by decide),
       by rw [hfu_cls, hfu_cls]; exact fc.strictMono (by decide),
       by rw [hfu_cls, hfu_cls]; exact fc.strictMono (by decide)⟩
    have h1 := ht1111 fu hty
    have hemb : clusterIdxEmb fu hty = fc := RelEmbedding.ext fun j ↦ hfu_cls j
    rw [hemb, tupleSign_eq_realSign_pointDividedDiff (p := p' ∘ fu) (hstrict.comp fu.strictMono)
        (hgp'.comp_orderEmb fu),
      tupleSign_eq_realSign_pointDividedDiff (p := pn ∘ fc) (hxn.comp fc.strictMono)
        (hgpn.comp_orderEmb fc)] at h1
    exact h1
  have hfiber_le : ∀ c ∈ C, (fiber c).card ≤ m := fun c _ ↦ by
    by_contra! hfgt
    let uEmb : Fin (fiber c).card ↪o Fin (N * N) := (fiber c).orderEmbOfFin rfl
    have hu_cls : ∀ i, clusterIdx (uEmb i) = c := fun i ↦
      hfiber_cls c _ (orderEmbOfFin_mem (fiber c) rfl i)
    let iEmb : Fin (fiber c).card ↪o Fin N :=
      OrderEmbedding.ofStrictMono (fun i ↦ innerIdx (uEmb i)) fun i j hij ↦
        innerIdx_lt_of_eq (uEmb.strictMono hij) ((hu_cls i).trans (hu_cls j).symm)
    refine hno_n hfgt ⟨iEmb, monotone_of_same_realSign hstrict hgp' hxn
      (hmono_of_range uEmb fun i ↦ hS_range _ (hfiber_sub c (orderEmbOfFin_mem (fiber c) rfl i)))
      fun f ↦ ?_⟩
    let fu : Fin 4 ↪o Fin (N * N) := f.trans uEmb
    let fi : Fin 4 ↪o Fin N := f.trans iEmb
    have hty : tupleType4 fu = .t4 := (tupleType4_eq_t4_iff fu).mpr
      ⟨by simp [fu, hu_cls], by simp [fu, hu_cls], by simp [fu, hu_cls]⟩
    have h1 := ht4 fu hty
    have hemb : innerIdxEmb fu hty = fi := RelEmbedding.ext fun _ ↦ rfl
    rw [hemb, tupleSign_eq_realSign_pointDividedDiff (p := p' ∘ fu) (hstrict.comp fu.strictMono)
        (hgp'.comp_orderEmb fu),
      tupleSign_eq_realSign_pointDividedDiff (p := pn ∘ fi) (hxn.comp fi.strictMono)
        (hgpn.comp_orderEmb fi)] at h1
    exact h1
  have hCne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum; omega
  obtain ⟨a, haC, ha_max⟩ := exists_max_image C (fun c ↦ (fiber c).card) hCne
  have hC_ge2 : 2 ≤ C.card := by
    by_contra hlt
    have hC1 : C.card = 1 := by have := hCne.card_pos; omega
    obtain ⟨c, hCc⟩ := card_eq_one.mp hC1
    rw [hCc, sum_singleton] at hsum
    have := hfiber_le c (hCc ▸ mem_singleton_self c); omega
  have hCa_ne : (C.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem haC]; omega)
  obtain ⟨b, hbCa, hb_max⟩ := exists_max_image (C.erase a) (fun c ↦ (fiber c).card) hCa_ne
  have hba : b ≠ a := (mem_erase.mp hbCa).1
  have ha_ge2 : 2 ≤ (fiber a).card := by
    by_contra hlt
    have hsum_le : ∑ c ∈ C, (fiber c).card ≤ C.card := by
      calc ∑ c ∈ C, (fiber c).card ≤ ∑ _ ∈ C, 1 := sum_le_sum fun c hc ↦ by
            have := ha_max c hc; omega
        _ = C.card := by simp
    omega
  have hmemR : ∀ {c u}, u ∈ fiber c → u ∈ Set.range g := fun hu ↦ hS_range _ (hfiber_sub _ hu)
  have hcls : ∀ {c u}, u ∈ fiber c → clusterIdx u = c := fun hu ↦ hfiber_cls _ _ hu
  by_cases ha3 : 3 ≤ (fiber a).card
  · obtain ⟨a₀, ha₀, a₁, ha₁, a₂, ha₂, ha01, ha12⟩ := exists_three_lt_of_three_le_card ha3
    by_cases hb2 : 2 ≤ (fiber b).card
    · -- Case 1: n_a ≥ 3 and n_b ≥ 2 → types 3+1 (or 1+3) vs 2+2
      obtain ⟨b₀, hb₀, b₁, hb₁, hb01⟩ := exists_two_lt_of_two_le_card hb2
      rcases lt_or_gt_of_ne hba.symm with hab | hba'
      · let f1 := mkFin4Emb a₀ a₁ b₀ b₁ ha01
          (lt_of_clusterIdx_lt (by rw [hcls ha₁, hcls hb₀]; exact hab)) hb01
        let f2 := mkFin4Emb a₀ a₁ a₂ b₀ ha01 ha12
          (lt_of_clusterIdx_lt (by rw [hcls ha₂, hcls hb₀]; exact hab))
        exact not_isKthOrderMonotone_of_opposite_signs hstrict hgp' hgm
          (mkFin4Emb_range (hmemR ha₀) (hmemR ha₁) (hmemR hb₀) (hmemR hb₁))
          (mkFin4Emb_range (hmemR ha₀) (hmemR ha₁) (hmemR ha₂) (hmemR hb₀))
          (ht22 f1 ((tupleType4_eq_t22_iff f1).mpr
            ⟨by simp [f1, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f1, mkFin4Emb, hcls ha₁, hcls hb₀, hab],
             by simp [f1, mkFin4Emb, hcls hb₀, hcls hb₁]⟩))
          (ht31_13 f2 (Or.inl ((tupleType4_eq_t31_iff f2).mpr
            ⟨by simp [f2, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f2, mkFin4Emb, hcls ha₁, hcls ha₂],
             by simp [f2, mkFin4Emb, hcls ha₂, hcls hb₀, hab]⟩)))
      · let f1 := mkFin4Emb b₀ b₁ a₀ a₁ hb01
          (lt_of_clusterIdx_lt (by rw [hcls hb₁, hcls ha₀]; exact hba')) ha01
        let f2 := mkFin4Emb b₀ a₀ a₁ a₂
          (lt_of_clusterIdx_lt (by rw [hcls hb₀, hcls ha₀]; exact hba')) ha01 ha12
        exact not_isKthOrderMonotone_of_opposite_signs hstrict hgp' hgm
          (mkFin4Emb_range (hmemR hb₀) (hmemR hb₁) (hmemR ha₀) (hmemR ha₁))
          (mkFin4Emb_range (hmemR hb₀) (hmemR ha₀) (hmemR ha₁) (hmemR ha₂))
          (ht22 f1 ((tupleType4_eq_t22_iff f1).mpr
            ⟨by simp [f1, mkFin4Emb, hcls hb₀, hcls hb₁],
             by simp [f1, mkFin4Emb, hcls hb₁, hcls ha₀, hba'],
             by simp [f1, mkFin4Emb, hcls ha₀, hcls ha₁]⟩))
          (ht31_13 f2 (Or.inr ((tupleType4_eq_t13_iff f2).mpr
            ⟨by simp [f2, mkFin4Emb, hcls hb₀, hcls ha₀, hba'],
             by simp [f2, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f2, mkFin4Emb, hcls ha₁, hcls ha₂]⟩)))
    · -- Case 2: n_a ≥ 3 and n_b = 1 → ≥ 3 other clusters, ≥ 2 on one side of a
      have hother_card : 3 ≤ (C.erase a).card := by
        have hsum_er : ∑ c ∈ C.erase a, (fiber c).card ≤ (C.erase a).card := by
          calc ∑ c ∈ C.erase a, (fiber c).card
              ≤ ∑ _ ∈ C.erase a, 1 := sum_le_sum fun c hc ↦ by
                have := hb_max c hc; omega
            _ = (C.erase a).card := by simp
        have hadd := add_sum_erase C (fun c ↦ (fiber c).card) haC
        have hfa_le := hfiber_le a haC
        omega
      let Cgt := (C.erase a).filter (fun c ↦ a < c)
      let Clt := (C.erase a).filter (fun c ↦ c < a)
      have hpart : (C.erase a).card = Cgt.card + Clt.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 ↦ (h1.trans h2).false)]
        congr 1; ext c; simp only [mem_union, mem_filter]
        exact ⟨fun hc ↦ (lt_or_gt_of_ne (mem_erase.mp hc).1).elim
          (fun h ↦ Or.inr ⟨hc, h⟩) (fun h ↦ Or.inl ⟨hc, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      by_cases hgt2 : 2 ≤ Cgt.card
      · obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := exists_two_lt_of_two_le_card hgt2
        have hac₁ : a < c₁ := (mem_filter.mp hc₁).2
        obtain ⟨u₁, hu₁⟩ := hfiber_ne c₁ (erase_subset _ _ (mem_filter.mp hc₁).1)
        obtain ⟨u₂, hu₂⟩ := hfiber_ne c₂ (erase_subset _ _ (mem_filter.mp hc₂).1)
        let f1 := mkFin4Emb a₀ a₁ u₁ u₂ ha01
          (lt_of_clusterIdx_lt (by rw [hcls ha₁, hcls hu₁]; exact hac₁))
          (lt_of_clusterIdx_lt (by rw [hcls hu₁, hcls hu₂]; exact hc12))
        let f2 := mkFin4Emb a₀ a₁ a₂ u₁ ha01 ha12
          (lt_of_clusterIdx_lt (by rw [hcls ha₂, hcls hu₁]; exact hac₁))
        exact not_isKthOrderMonotone_of_opposite_signs hstrict hgp' hgm
          (mkFin4Emb_range (hmemR ha₀) (hmemR ha₁) (hmemR hu₁) (hmemR hu₂))
          (mkFin4Emb_range (hmemR ha₀) (hmemR ha₁) (hmemR ha₂) (hmemR hu₁))
          (ht112_211 f1 (Or.inr ((tupleType4_eq_t211_iff f1).mpr
            ⟨by simp [f1, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f1, mkFin4Emb, hcls ha₁, hcls hu₁, hac₁],
             by simp [f1, mkFin4Emb, hcls hu₁, hcls hu₂, hc12]⟩)))
          (ht31_13 f2 (Or.inl ((tupleType4_eq_t31_iff f2).mpr
            ⟨by simp [f2, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f2, mkFin4Emb, hcls ha₁, hcls ha₂],
             by simp [f2, mkFin4Emb, hcls ha₂, hcls hu₁, hac₁]⟩)))
      · have hlt2 : 2 ≤ Clt.card := by omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := exists_two_lt_of_two_le_card hlt2
        have hc₂a : c₂ < a := (mem_filter.mp hc₂).2
        obtain ⟨u₁, hu₁⟩ := hfiber_ne c₁ (erase_subset _ _ (mem_filter.mp hc₁).1)
        obtain ⟨u₂, hu₂⟩ := hfiber_ne c₂ (erase_subset _ _ (mem_filter.mp hc₂).1)
        let f1 := mkFin4Emb u₁ u₂ a₀ a₁
          (lt_of_clusterIdx_lt (by rw [hcls hu₁, hcls hu₂]; exact hc12))
          (lt_of_clusterIdx_lt (by rw [hcls hu₂, hcls ha₀]; exact hc₂a)) ha01
        let f2 := mkFin4Emb u₂ a₀ a₁ a₂
          (lt_of_clusterIdx_lt (by rw [hcls hu₂, hcls ha₀]; exact hc₂a)) ha01 ha12
        exact not_isKthOrderMonotone_of_opposite_signs hstrict hgp' hgm
          (mkFin4Emb_range (hmemR hu₁) (hmemR hu₂) (hmemR ha₀) (hmemR ha₁))
          (mkFin4Emb_range (hmemR hu₂) (hmemR ha₀) (hmemR ha₁) (hmemR ha₂))
          (ht112_211 f1 (Or.inl ((tupleType4_eq_t112_iff f1).mpr
            ⟨by simp [f1, mkFin4Emb, hcls hu₁, hcls hu₂, hc12],
             by simp [f1, mkFin4Emb, hcls hu₂, hcls ha₀, hc₂a],
             by simp [f1, mkFin4Emb, hcls ha₀, hcls ha₁]⟩)))
          (ht31_13 f2 (Or.inr ((tupleType4_eq_t13_iff f2).mpr
            ⟨by simp [f2, mkFin4Emb, hcls hu₂, hcls ha₀, hc₂a],
             by simp [f2, mkFin4Emb, hcls ha₀, hcls ha₁],
             by simp [f2, mkFin4Emb, hcls ha₁, hcls ha₂]⟩)))
  · -- Case 3: n_a = 2 → at least 3 clusters of size 2 → types 2+2 vs 1+2+1
    let C₂ := C.filter (fun c ↦ (fiber c).card = 2)
    have hC₂_ge3 : 3 ≤ C₂.card := by
      have hle : ∑ c ∈ C, (fiber c).card ≤ C.card + C₂.card := by
        have h1 : ∑ c ∈ C, (fiber c).card ≤ ∑ c ∈ C, (1 + if (fiber c).card = 2 then 1 else 0) :=
          sum_le_sum fun c hc ↦ by
            have hle2 : (fiber c).card ≤ 2 := by have := ha_max c hc; omega
            split_ifs with h2 <;> omega
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const, sum_const,
          smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero] at h1
        exact h1
      omega
    obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hc12, hc23⟩ := exists_three_lt_of_three_le_card hC₂_ge3
    obtain ⟨u₀, hu₀, u₁, hu₁, hu01⟩ := exists_two_lt_of_two_le_card (mem_filter.mp hc₁).2.ge
    obtain ⟨v₀, hv₀, v₁, hv₁, hv01⟩ := exists_two_lt_of_two_le_card (mem_filter.mp hc₂).2.ge
    obtain ⟨w₀, hw₀, _, _, _⟩ := exists_two_lt_of_two_le_card (mem_filter.mp hc₃).2.ge
    let f1 := mkFin4Emb u₀ u₁ v₀ v₁ hu01
      (lt_of_clusterIdx_lt (by rw [hcls hu₁, hcls hv₀]; exact hc12)) hv01
    let f2 := mkFin4Emb u₀ v₀ v₁ w₀
      (lt_of_clusterIdx_lt (by rw [hcls hu₀, hcls hv₀]; exact hc12)) hv01
      (lt_of_clusterIdx_lt (by rw [hcls hv₁, hcls hw₀]; exact hc23))
    exact not_isKthOrderMonotone_of_opposite_signs hstrict hgp' hgm
      (mkFin4Emb_range (hmemR hu₀) (hmemR hu₁) (hmemR hv₀) (hmemR hv₁))
      (mkFin4Emb_range (hmemR hu₀) (hmemR hv₀) (hmemR hv₁) (hmemR hw₀))
      (ht22 f1 ((tupleType4_eq_t22_iff f1).mpr
        ⟨by simp [f1, mkFin4Emb, hcls hu₀, hcls hu₁],
         by simp [f1, mkFin4Emb, hcls hu₁, hcls hv₀, hc12],
         by simp [f1, mkFin4Emb, hcls hv₀, hcls hv₁]⟩))
      (ht121 f2 ((tupleType4_eq_t121_iff f2).mpr
        ⟨by simp [f2, mkFin4Emb, hcls hu₀, hcls hv₀, hc12],
         by simp [f2, mkFin4Emb, hcls hv₀, hcls hv₁],
         by simp [f2, mkFin4Emb, hcls hv₁, hcls hw₀, hc23]⟩))

private lemma base_cubic_pointSet :
    ∃ p : Fin 4 → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) ∧ IsKGeneralPosition 3 p ∧
      ¬ ∃ g : Fin 5 ↪o Fin 4, IsKthOrderMonotone 3 (p ∘ g) := by
  let p : Fin 4 → ℝ × ℝ := fun i ↦ ((i.val : ℝ), (i.val : ℝ) ^ 3)
  have hx : StrictMono (fun i ↦ (p i).1) := fun i j hij ↦ by
    simpa [p] using Nat.cast_lt (α := ℝ).mpr hij
  have hgp : IsKGeneralPosition 3 p :=
    (isKGeneralPosition_iff_pointDividedDiff_ne_zero hx.injective).mpr fun f ↦ by
      have h01 : (f 0).val < (f 1).val := f.strictMono (by decide)
      have h12 : (f 1).val < (f 2).val := f.strictMono (by decide)
      have h23 : (f 2).val < (f 3).val := f.strictMono (by decide)
      have h3 : (f 3).val < 4 := (f 3).isLt
      have hf : p ∘ f = p := funext fun i ↦ by
        fin_cases i
        · exact congrArg p (Fin.ext (by dsimp; omega))
        · exact congrArg p (Fin.ext (by dsimp; omega))
        · exact congrArg p (Fin.ext (by dsimp; omega))
        · exact congrArg p (Fin.ext (by dsimp; omega))
      rw [hf, pointDividedDiff_eq_coeff_interpolate hx.injective]
      have hL : Lagrange.interpolate Finset.univ (fun i : Fin 4 ↦ (p i).1)
          (fun i : Fin 4 ↦ (p i).2) = X ^ 3 :=
        (Lagrange.eq_interpolate_of_eval_eq (fun i : Fin 4 ↦ (p i).2) hx.injective.injOn
          (by rw [card_univ, Fintype.card_fin, Polynomial.degree_X_pow]; decide)
          fun i _ ↦ by simp [p]).symm
      rw [hL, Polynomial.coeff_X_pow]; simp
  refine ⟨p, hx, hgp, fun ⟨g, _⟩ ↦ ?_⟩
  have := Fintype.card_le_of_injective g g.injective
  simp at this

private lemma exists_pointSet_cast {M₁ M₂ N₁ N₂ : ℕ} (hM : M₁ = M₂) (hN : N₁ = N₂)
    (h : ∃ p : Fin N₁ → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) ∧ IsKGeneralPosition 3 p ∧
      ¬ ∃ g : Fin M₁ ↪o Fin N₁, IsKthOrderMonotone 3 (p ∘ g)) :
    ∃ p : Fin N₂ → ℝ × ℝ, StrictMono (fun i ↦ (p i).1) ∧ IsKGeneralPosition 3 p ∧
      ¬ ∃ g : Fin M₂ ↪o Fin N₂, IsKthOrderMonotone 3 (p ∘ g) := by
  subst hM; subst hN; exact h

/-- For every `n ≥ 2`, there exists a planar point set of size `2 ^ (2 ^ (n - 1))` in `3`-general
position with strictly increasing $x$-coordinates containing no `(2 * n + 1)`-point third-order
monotone subset. -/
theorem exists_pointSet_no_thirdOrderMonotone {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : Fin (2 ^ (2 ^ (n - 1))) → ℝ × ℝ,
      StrictMono (fun i ↦ (p i).1) ∧ IsKGeneralPosition 3 p ∧
      ¬ ∃ g : Fin (2 * n + 1) ↪o Fin (2 ^ (2 ^ (n - 1))), IsKthOrderMonotone 3 (p ∘ g) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero => simpa using base_cubic_pointSet
  | succ d ih =>
    obtain ⟨p, hx, hgp, hno⟩ := ih (by omega)
    have hN3 : 3 ≤ 2 ^ (2 ^ (d + 2 - 1)) := by
      have h2 : 2 ≤ 2 ^ (d + 2 - 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ d + 2 - 1)
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 ^ (d + 2 - 1)) := Nat.pow_le_pow_right (by norm_num) h2
    have hpow : 2 ^ (2 ^ (d + 2 - 1)) * 2 ^ (2 ^ (d + 2 - 1)) = 2 ^ (2 ^ (d + 1 + 2 - 1)) := by
      rw [← pow_add, show 2 ^ (d + 2 - 1) + 2 ^ (d + 2 - 1) = 2 ^ (d + 1 + 2 - 1) by
        rw [show d + 1 + 2 - 1 = (d + 2 - 1) + 1 by omega, pow_succ]; ring]
    exact exists_pointSet_cast (by omega) hpow
      (exists_pointSet_no_thirdOrderMonotone_step (m := 2 * (d + 2)) (by omega) hN3 hx hgp hno)

/-! ### 4. Main Lower Bound and Asymptotic Theorem (Theorem 1.5) -/

private lemma hasKthOrderMonotone_transitiveRamsey₂ (k m : ℕ) :
    HasKthOrderMonotone k m (Finset.transitiveRamsey₂ (k + 1) m m) := by
  rw [hasKthOrderMonotone_iff]
  intro p hx hgp
  have hTR := Finset.isTransitiveRamsey₂_transitiveRamsey₂ (k + 1) m m
  rcases Finset.isTransitiveRamsey₂_iff.mp hTR (erdosSzekeresColoring k p)
      (erdosSzekeresColoring_isTransitive hx hgp) with ⟨S, hScard, hSmono⟩ | ⟨T, hTcard, hTmono⟩
  · let g := S.orderEmbOfFin hScard
    refine ⟨g, isKthOrderMonotone_iff.mpr (Or.inl fun f ↦ ?_)⟩
    let fg : Fin (k + 1) ↪o Fin (Finset.transitiveRamsey₂ (k + 1) m m) := f.trans g
    change IsPositiveTuple k (p ∘ fg)
    rw [← erdosSzekeresColoring_map_orderEmb_eq_zero_iff p fg]
    refine Finset.isUniformMono_iff.mp hSmono _ (by simp) fun x hxmem ↦ ?_
    obtain ⟨j, -, rfl⟩ := mem_map.mp hxmem
    exact orderEmbOfFin_mem S hScard (f j)
  · let g := T.orderEmbOfFin hTcard
    refine ⟨g, isKthOrderMonotone_iff.mpr (Or.inr fun f ↦ ?_)⟩
    let fg : Fin (k + 1) ↪o Fin (Finset.transitiveRamsey₂ (k + 1) m m) := f.trans g
    change IsNegativeTuple k (p ∘ fg)
    have hcol1 : erdosSzekeresColoring k p ⟨univ.map fg.toEmbedding, by simp⟩ = 1 :=
      Finset.isUniformMono_iff.mp hTmono _ (by simp) fun x hxmem ↦ by
        obtain ⟨j, -, rfl⟩ := mem_map.mp hxmem
        exact orderEmbOfFin_mem T hTcard (f j)
    have hnot : ¬ IsPositiveTuple k (p ∘ fg) := fun hpos ↦ by
      have h0 := (erdosSzekeresColoring_map_orderEmb_eq_zero_iff p fg).mpr hpos
      rw [hcol1] at h0; exact absurd h0 (by decide)
    exact (isPositiveTuple_or_isNegativeTuple (hx.comp fg.strictMono)).resolve_left hnot

private lemma erdosSzekeresNumber_le_transitiveRamsey₂ (k m : ℕ) :
    erdosSzekeresNumber k m ≤ Finset.transitiveRamsey₂ (k + 1) m m := by
  rw [erdosSzekeresNumber_def]
  exact Nat.sInf_le (Set.mem_ofPred.mpr (hasKthOrderMonotone_transitiveRamsey₂ k m))

/-- **Lower bound half of Theorem 1.5**: for all `n ≥ 2`,
`2 ^ (2 ^ (n - 1)) + 1 ≤ erdosSzekeresNumber 3 (2 * n + 1)`. -/
theorem erdosSzekeresNumber_three_lower {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ (n - 1)) + 1 ≤ erdosSzekeresNumber 3 (2 * n + 1) := by
  have hhas : HasKthOrderMonotone 3 (2 * n + 1) (erdosSzekeresNumber 3 (2 * n + 1)) := by
    rw [erdosSzekeresNumber_def]
    exact Nat.sInf_mem ⟨_, Set.mem_ofPred.mpr (hasKthOrderMonotone_transitiveRamsey₂ 3 (2 * n + 1))⟩
  by_contra! hlt
  have hle : erdosSzekeresNumber 3 (2 * n + 1) ≤ 2 ^ (2 ^ (n - 1)) := by omega
  obtain ⟨p, hx, hgp, hno⟩ := exists_pointSet_no_thirdOrderMonotone hn
  exact hno (hasKthOrderMonotone_iff.mp (hhas.of_le hle) p hx hgp)

/-- **Theorem 1.5**: for all `n ≥ 2`,
`2 ^ (2 ^ (n - 1)) + 1 ≤ erdosSzekeresNumber 3 (2 * n + 1)` and
`erdosSzekeresNumber 3 (2 * n + 1) ≤ transitiveRamsey₂ 4 (2 * n + 1) (2 * n + 1)`. -/
theorem theorem_lb {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (2 ^ (n - 1)) + 1 ≤ erdosSzekeresNumber 3 (2 * n + 1) ∧
      erdosSzekeresNumber 3 (2 * n + 1) ≤ Finset.transitiveRamsey₂ 4 (2 * n + 1) (2 * n + 1) :=
  ⟨erdosSzekeresNumber_three_lower hn, erdosSzekeresNumber_le_transitiveRamsey₂ 3 (2 * n + 1)⟩

/-- **Asymptotic consequence of Theorem 1.5**: $\mathrm{ES}_3(n) = 2^{2^{\Theta(n)}}$,
expressed explicitly as a doubly exponential lower bound for all `n ≥ 5` and a doubly exponential
upper bound `2 ^ (2 ^ (C * n))` for a uniform constant `C ≥ 1`. -/
theorem erdosSzekeresNumber_three_asymptotic :
    (∀ n : ℕ, 5 ≤ n → 2 ^ (2 ^ ((n - 3) / 2)) + 1 ≤ erdosSzekeresNumber 3 n) ∧
      (∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, erdosSzekeresNumber 3 n ≤ 2 ^ (2 ^ (C * n))) := by
  constructor
  · intro n hn
    set m := (n - 1) / 2
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m + 1 ≤ n := by omega
    have hm1 : (n - 3) / 2 = m - 1 := by omega
    have hhas_n : HasKthOrderMonotone 3 n (erdosSzekeresNumber 3 n) := by
      rw [erdosSzekeresNumber_def]
      exact Nat.sInf_mem ⟨_, Set.mem_ofPred.mpr (hasKthOrderMonotone_transitiveRamsey₂ 3 n)⟩
    have hmono : erdosSzekeresNumber 3 (2 * m + 1) ≤ erdosSzekeresNumber 3 n := by
      rw [erdosSzekeresNumber_def 3 (2 * m + 1)]
      exact Nat.sInf_le (Set.mem_ofPred.mpr (hhas_n.mono_target h2m))
    rw [hm1]
    exact (erdosSzekeresNumber_three_lower hm2).trans hmono
  · obtain ⟨C, hC1, hC⟩ := transitiveRamsey₂_succ_le_tower (k := 3) (by omega)
    refine ⟨C, hC1, fun n ↦ ?_⟩
    calc erdosSzekeresNumber 3 n
        ≤ Finset.transitiveRamsey₂ 4 n n := erdosSzekeresNumber_le_transitiveRamsey₂ 3 n
      _ ≤ Finset.tower 3 (C * n) := hC n
      _ = 2 ^ (2 ^ (C * n)) := by
          rw [Finset.tower_succ_succ 1, Finset.tower_succ_succ 0, Finset.tower_one]

end Papers.arxiv_1111_3824
