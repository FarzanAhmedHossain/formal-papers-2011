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
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_1101_1927.Defs
public import Papers.arxiv_1101_1927.ModelNormalization

/-!
# Three-State Time-Travel Model: Feasible Region and Chicken-and-Egg Paradox

Formalizes the three-state feasible difference hexagon (Fig. 3), the infinite family of
consistency solutions allowing backward influence (`N ≠ S`) even when `V` has distinct top-row
entries, and the chicken-and-egg paradox from Hwee Kuan Lee, *A Finite State Model for Time
Travel* (`arXiv:1101.1927v1`, Sections II.D and II.F), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1101_1927.threeStateDiffRegion`,
  `Papers.arxiv_1101_1927.threeStateDiff_mem_region`,
  `Papers.arxiv_1101_1927.mem_threeStateDiffRegion_iff_exists_isProbDist`,
  `Papers.arxiv_1101_1927.mem_threeStateDiffRegion_iff_exists_colStochastic`: exact
  characterization of the feasible hexagon (Fig. 3) for probability differences
  `(N 1 sPrev - S 1 sPrev, N 2 sPrev - S 2 sPrev)`.
- `Papers.arxiv_1101_1927.threeState_line_nonzero_infinite_solutions`,
  `Papers.arxiv_1101_1927.threeState_line_infinite_solutions`,
  `Papers.arxiv_1101_1927.threeState_line_slope_iff`: infinitely many nonzero feasible
  solutions on `x * a + y * b = 0` of slope `-a / b` (Eq. (12), Fig. 3).
- `Papers.arxiv_1101_1927.threeState_exists_backward_influence`,
  `Papers.arxiv_1101_1927.threeState_backward_influence_witness`: existence of `N ≠ S`
  satisfying `SatisfiesTV` for any column-stochastic `V`, and a concrete full-chain witness.
- `Papers.arxiv_1101_1927.chickenEggS`, `Papers.arxiv_1101_1927.chickenEggN`,
  `Papers.arxiv_1101_1927.chickenEggV`,
  `Papers.arxiv_1101_1927.chickenEgg_eq_3state_calc`,
  `Papers.arxiv_1101_1927.chickenEgg_tv_iff`,
  `Papers.arxiv_1101_1927.chickenEgg_paradox_joint_prob`,
  `Papers.arxiv_1101_1927.chickenEgg_paradox_prob_zero`,
  `Papers.arxiv_1101_1927.chickenEgg_consistency_witness`: Section II.F (Eqs. (16)–(20))
  chicken-and-egg paradox preclusion (`β₀ = 0` and zero event probability) and consistency witness.

## Source correspondence

- `9.tex`, Section II.D (Fig. 3, Eq. (12)) and Section II.F
  (Eqs. (16)–(20)).
-/

public section

namespace Papers.arxiv_1101_1927

open Matrix ProbabilityTheory

private theorem isLoopCondProb_ite_zero {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ colStochastic ℝ (Fin 3)) (hB : B ∈ colStochastic ℝ (Fin 3)) :
    IsLoopCondProb (fun r c sFut ↦ if sFut = 0 then A r c else B r c) := by
  rw [isLoopCondProb_iff]
  refine ⟨fun a b c ↦ ?_, fun b c ↦ ?_⟩ <;> split_ifs
  · exact nonneg_of_mem_colStochastic hA
  · exact nonneg_of_mem_colStochastic hB
  · exact sum_col_of_mem_colStochastic hA b
  · exact sum_col_of_mem_colStochastic hB b

private theorem loopForwardMatrix_zero_two (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) :
    loopForwardMatrix T 0 2 = T 1 := by
  rw [loopForwardMatrix_def, intervalTransition_def]
  have hsub : (2 : Fin 3).1 - ((0 : Fin 2).1 + 1) = 1 := rfl
  have hlt : ((0 : Fin 2).1 + 1) + 0 < 2 := by decide
  rw [hsub, stepRangeProd_succ_of_lt T hlt, stepRangeProd_zero, mul_one]
  rfl

section ThreeStateGeometry

/-- Feasible hexagonal region (Fig. 3, Section II.D) of differences
`(p₁ 1 - p₂ 1, p₁ 2 - p₂ 2)` between two probability distributions `p₁, p₂` on `Fin 3`. -/
def threeStateDiffRegion : Set (ℝ × ℝ) :=
  {q | -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1 ∧ -1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 1}

theorem threeStateDiffRegion_def :
    threeStateDiffRegion =
      {q : ℝ × ℝ |
        -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1 ∧ -1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 1} := by
  rfl

@[simp]
theorem mem_threeStateDiffRegion_iff {q : ℝ × ℝ} :
    q ∈ threeStateDiffRegion ↔
      -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 1 ∧ -1 ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ 1 := by
  rfl

/-- Any difference `(p₁ 1 - p₂ 1, p₁ 2 - p₂ 2)` between two finite probability distributions on
`Fin 3` lies in `threeStateDiffRegion`. -/
theorem threeStateDiff_mem_region {p₁ p₂ : Fin 3 → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    (p₁ 1 - p₂ 1, p₁ 2 - p₂ 2) ∈ threeStateDiffRegion := by
  have h10 := hp₁.nonneg 0
  have h11 := hp₁.nonneg 1
  have h12 := hp₁.nonneg 2
  have h20 := hp₂.nonneg 0
  have h21 := hp₂.nonneg 1
  have h22 := hp₂.nonneg 2
  have hs1 := hp₁.sum_eq_one
  have hs2 := hp₂.sum_eq_one
  rw [Fin.sum_univ_three] at hs1 hs2
  rw [mem_threeStateDiffRegion_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A point `(x, y)` lies in `threeStateDiffRegion` if and only if it equals
`(p₁ 1 - p₂ 1, p₁ 2 - p₂ 2)` for two probability distributions `p₁, p₂ : Fin 3 → ℝ`. -/
theorem mem_threeStateDiffRegion_iff_exists_isProbDist {x y : ℝ} :
    (x, y) ∈ threeStateDiffRegion ↔
      ∃ p₁ p₂ : Fin 3 → ℝ,
        IsProbDist p₁ ∧ IsProbDist p₂ ∧ p₁ 1 - p₂ 1 = x ∧ p₁ 2 - p₂ 2 = y := by
  constructor
  · intro hxy
    rw [mem_threeStateDiffRegion_iff] at hxy
    rcases hxy with ⟨hx_lo, hx_hi, hy_lo, hy_hi, hsum_lo, hsum_hi⟩
    let u₁ : ℝ := max x 0
    let v₁ : ℝ := max (-x) 0
    let u₂ : ℝ := max y 0
    let v₂ : ℝ := max (-y) 0
    have hu1 : 0 ≤ u₁ := le_max_right x 0
    have hv1 : 0 ≤ v₁ := le_max_right (-x) 0
    have hu2 : 0 ≤ u₂ := le_max_right y 0
    have hv2 : 0 ≤ v₂ := le_max_right (-y) 0
    have hu12 : u₁ + u₂ ≤ 1 := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp [u₁, u₂, hx, hy] <;> linarith
    have hv12 : v₁ + v₂ ≤ 1 := by
      rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp [v₁, v₂, hx, hy] <;> linarith
    have hdiff1 : u₁ - v₁ = x := by
      rcases le_total 0 x with hx | hx <;> simp [u₁, v₁, hx]
    have hdiff2 : u₂ - v₂ = y := by
      rcases le_total 0 y with hy | hy <;> simp [u₂, v₂, hy]
    let p₁ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 - u₁ - u₂ else if i = 1 then u₁ else u₂
    let p₂ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 - v₁ - v₂ else if i = 1 then v₁ else v₂
    refine ⟨p₁, p₂, ?_, ?_, ?_, ?_⟩
    · rw [isProbDist_iff, Fin.sum_univ_three]
      refine ⟨fun i ↦ ?_, by simp [p₁]; ring⟩
      fin_cases i <;> simp [p₁] <;> linarith
    · rw [isProbDist_iff, Fin.sum_univ_three]
      refine ⟨fun i ↦ ?_, by simp [p₂]; ring⟩
      fin_cases i <;> simp [p₂] <;> linarith
    · simp [p₁, p₂, hdiff1]
    · simp [p₁, p₂, hdiff2]
  · rintro ⟨p₁, p₂, hp₁, hp₂, hx, hy⟩
    rw [← hx, ← hy]
    exact threeStateDiff_mem_region hp₁ hp₂

/-- For any previous state `sPrev : Fin 3`, `(x, y) ∈ threeStateDiffRegion` holds if and only
if there exist column-stochastic matrices `N, S ∈ colStochastic ℝ (Fin 3)` with
`N 1 sPrev - S 1 sPrev = x` and `N 2 sPrev - S 2 sPrev = y` (Fig. 3). -/
theorem mem_threeStateDiffRegion_iff_exists_colStochastic {x y : ℝ} (sPrev : Fin 3) :
    (x, y) ∈ threeStateDiffRegion ↔
      ∃ N S : Matrix (Fin 3) (Fin 3) ℝ,
        N ∈ colStochastic ℝ (Fin 3) ∧ S ∈ colStochastic ℝ (Fin 3) ∧
          N 1 sPrev - S 1 sPrev = x ∧ N 2 sPrev - S 2 sPrev = y := by
  constructor
  · intro hxy
    rcases mem_threeStateDiffRegion_iff_exists_isProbDist.mp hxy with
      ⟨p₁, p₂, hp₁, hp₂, hx, hy⟩
    refine ⟨Matrix.of (fun r _ ↦ p₁ r), Matrix.of (fun r _ ↦ p₂ r), ?_, ?_, ?_, ?_⟩
    · exact mem_colStochastic_iff_sum.mpr ⟨fun r _ ↦ hp₁.nonneg r, fun _ ↦ hp₁.sum_eq_one⟩
    · exact mem_colStochastic_iff_sum.mpr ⟨fun r _ ↦ hp₂.nonneg r, fun _ ↦ hp₂.sum_eq_one⟩
    · simpa using hx
    · simpa using hy
  · rintro ⟨N, S, hN, hS, hx, hy⟩
    have hp₁ : IsProbDist (fun r ↦ N r sPrev) :=
      isProbDist_iff.mpr
        ⟨fun r ↦ nonneg_of_mem_colStochastic hN, sum_col_of_mem_colStochastic hN sPrev⟩
    have hp₂ : IsProbDist (fun r ↦ S r sPrev) :=
      isProbDist_iff.mpr
        ⟨fun r ↦ nonneg_of_mem_colStochastic hS, sum_col_of_mem_colStochastic hS sPrev⟩
    rw [← hx, ← hy]
    exact threeStateDiff_mem_region hp₁ hp₂

/-- For all `a, b : ℝ`, the consistency line `x * a + y * b = 0` intersects
`threeStateDiffRegion` in infinitely many nonzero points `(x, y) ≠ (0, 0)`. -/
theorem threeState_line_nonzero_infinite_solutions (a b : ℝ) :
    {q : ℝ × ℝ | q ∈ threeStateDiffRegion ∧ q.1 * a + q.2 * b = 0 ∧ q ≠ (0, 0)}.Infinite := by
  let u : ℝ := if a = 0 ∧ b = 0 then 1 else -b / (|a| + |b|)
  let v : ℝ := if a = 0 ∧ b = 0 then 0 else a / (|a| + |b|)
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_cases h0 : a = 0 ∧ b = 0
    · left
      simp [u, h0]
    · have hM_pos : 0 < |a| + |b| := by
        rcases not_and_or.mp h0 with ha | hb
        · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
        · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
      rcases not_and_or.mp h0 with ha | hb
      · right
        simp [v, h0, div_ne_zero ha hM_pos.ne']
      · left
        simp [u, h0, div_ne_zero (neg_ne_zero.mpr hb) hM_pos.ne']
  have huv_line : u * a + v * b = 0 := by
    by_cases h0 : a = 0 ∧ b = 0
    · simp [u, v, h0]
    · simp only [u, v, h0, ↓reduceIte]
      ring
  have huv_abs : |u| + |v| ≤ 1 := by
    by_cases h0 : a = 0 ∧ b = 0
    · simp [u, v, h0]
    · have hM_pos : 0 < |a| + |b| := by
        rcases not_and_or.mp h0 with ha | hb
        · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
        · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
      simp only [u, v, h0, ↓reduceIte, abs_div, abs_neg, abs_of_pos hM_pos]
      rw [← add_div, add_comm |b| |a|, div_self hM_pos.ne']
  let f : ℕ → ℝ × ℝ := fun n ↦ ((1 / ((n : ℝ) + 1)) * u, (1 / ((n : ℝ) + 1)) * v)
  have hf_inj : Function.Injective f := by
    intro n₁ n₂ hfn
    have h1 : (1 / ((n₁ : ℝ) + 1)) * u = (1 / ((n₂ : ℝ) + 1)) * u := congrArg Prod.fst hfn
    have h2 : (1 / ((n₁ : ℝ) + 1)) * v = (1 / ((n₂ : ℝ) + 1)) * v := congrArg Prod.snd hfn
    have ht : 1 / ((n₁ : ℝ) + 1) = 1 / ((n₂ : ℝ) + 1) := by
      rcases huv_ne with hu | hv
      · exact mul_right_cancel₀ hu h1
      · exact mul_right_cancel₀ hv h2
    have hnat : (n₁ : ℝ) + 1 = (n₂ : ℝ) + 1 := by
      have := congrArg (fun z : ℝ ↦ z⁻¹) ht
      simpa [one_div] using this
    exact Nat.cast_injective (add_right_cancel hnat)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro q ⟨n, rfl⟩
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have habs_u : |t * u| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht_pos]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have habs_v : |t * v| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht_pos]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have habs_sum : |t * u + t * v| ≤ 1 := by
    calc
      |t * u + t * v| ≤ |t * u| + |t * v| := abs_add_le (t * u) (t * v)
      _ = t * (|u| + |v|) := by rw [abs_mul, abs_mul, abs_of_pos ht_pos, mul_add]
      _ ≤ 1 := by nlinarith [abs_nonneg u, abs_nonneg v]
  rw [abs_le] at habs_u habs_v habs_sum
  refine ⟨mem_threeStateDiffRegion_iff.mpr
    ⟨habs_u.1, habs_u.2, habs_v.1, habs_v.2, habs_sum.1, habs_sum.2⟩, ?_, ?_⟩
  · calc
      t * u * a + t * v * b = t * (u * a + v * b) := by ring
      _ = 0 := by rw [huv_line, mul_zero]
  · intro hzero
    have hfst : t * u = 0 := congrArg Prod.fst hzero
    have hsnd : t * v = 0 := congrArg Prod.snd hzero
    rcases huv_ne with hu | hv
    · exact absurd (mul_eq_zero.mp hfst) (by simp [ht_pos.ne', hu])
    · exact absurd (mul_eq_zero.mp hsnd) (by simp [ht_pos.ne', hv])

/-- For all `a, b : ℝ`, the consistency line `x * a + y * b = 0` intersects
`threeStateDiffRegion` in infinitely many points (Fig. 3). -/
theorem threeState_line_infinite_solutions (a b : ℝ) :
    {q : ℝ × ℝ | q ∈ threeStateDiffRegion ∧ q.1 * a + q.2 * b = 0}.Infinite := by
  refine (threeState_line_nonzero_infinite_solutions a b).mono ?_
  rintro q ⟨hreg, hline, -⟩
  exact ⟨hreg, hline⟩

/-- Slope characterization of the three-state consistency line (Fig. 3, Section II.D): when
`b ≠ 0`, a point `(x, y)` satisfies `x * a + y * b = 0` if and only if `y = (-a / b) * x`. -/
theorem threeState_line_slope_iff {a b x y : ℝ} (hb : b ≠ 0) :
    x * a + y * b = 0 ↔ y = (-a / b) * x := by
  constructor
  · intro h
    have h1 : y * b = -(x * a) := by linarith
    calc
      y = (y * b) / b := (mul_div_cancel_right₀ y hb).symm
      _ = (-(x * a)) / b := by rw [h1]
      _ = (-a / b) * x := by ring
  · intro h
    rw [h]
    calc
      x * a + (-a / b) * x * b = x * a + (-a) * x * (b / b) := by ring
      _ = 0 := by
        rw [div_self hb]
        ring

/-- Every point on the consistency line with `b ≠ 0` lies on the line of slope `-a / b`. -/
theorem threeState_line_eq_slope {a b : ℝ} {q : ℝ × ℝ} (hb : b ≠ 0)
    (hq : q ∈ {q : ℝ × ℝ | q ∈ threeStateDiffRegion ∧ q.1 * a + q.2 * b = 0}) :
    q.2 = (-a / b) * q.1 :=
  (threeState_line_slope_iff hb).mp hq.2

/-- For every column-stochastic future transition matrix `V` on `Fin 3`, there exist distinct
column-stochastic matrices `N ≠ S` and a loop transition kernel `T_hat` with `T_hat · · 0 = N`
and `T_hat · · 1 = T_hat · · 2 = S` satisfying `SatisfiesTV T_hat V` (Section II.D). -/
theorem threeState_exists_backward_influence {V : Matrix (Fin 3) (Fin 3) ℝ}
    (hV : V ∈ colStochastic ℝ (Fin 3)) :
    ∃ (N S : Matrix (Fin 3) (Fin 3) ℝ) (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ),
      N ∈ colStochastic ℝ (Fin 3) ∧ S ∈ colStochastic ℝ (Fin 3) ∧ N ≠ S ∧
        IsLoopCondProb T_hat ∧
        (∀ a b : Fin 3, T_hat a b 0 = N a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = S a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = S a b) ∧
        SatisfiesTV T_hat V := by
  let a : ℝ := V 0 1 - V 0 0
  let b : ℝ := V 0 2 - V 0 0
  rcases (threeState_line_nonzero_infinite_solutions a b).nonempty with
    ⟨⟨x, y⟩, hxy_reg, hxy_line, hxy_ne⟩
  rcases mem_threeStateDiffRegion_iff_exists_isProbDist.mp hxy_reg with
    ⟨p₁, p₂, hp₁, hp₂, hx, hy⟩
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r _ ↦ p₁ r
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r _ ↦ p₂ r
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ := fun r c sFut ↦ if sFut = 0 then N r c else S r c
  have hN : N ∈ colStochastic ℝ (Fin 3) :=
    mem_colStochastic_iff_sum.mpr ⟨fun r _ ↦ hp₁.nonneg r, fun _ ↦ hp₁.sum_eq_one⟩
  have hS : S ∈ colStochastic ℝ (Fin 3) :=
    mem_colStochastic_iff_sum.mpr ⟨fun r _ ↦ hp₂.nonneg r, fun _ ↦ hp₂.sum_eq_one⟩
  have hNS : N ≠ S := by
    intro hEq
    have h1 : x = 0 := by
      have hp : p₁ 1 = p₂ 1 := by
        simpa [N, S] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) hEq
      linarith
    have h2 : y = 0 := by
      have hp : p₁ 2 = p₂ 2 := by
        simpa [N, S] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 0) hEq
      linarith
    exact hxy_ne (Prod.ext h1 h2)
  have h0 : ∀ r c : Fin 3, T_hat r c 0 = N r c := fun r c ↦ by simp [T_hat]
  have h1 : ∀ r c : Fin 3, T_hat r c 1 = S r c := fun r c ↦ by simp [T_hat]
  have h2 : ∀ r c : Fin 3, T_hat r c 2 = S r c := fun r c ↦ by simp [T_hat]
  have hT_hat : IsLoopCondProb T_hat := isLoopCondProb_ite_zero hN hS
  have hTV : SatisfiesTV T_hat V := by
    rw [threeState_tv_iff_of_colStochastic h0 h1 h2 hN hS hV]
    intro sPrev
    change (p₁ 1 - p₂ 1) * a + (p₁ 2 - p₂ 2) * b = 0
    rw [hx, hy]
    exact hxy_line
  exact ⟨N, S, T_hat, hN, hS, hNS, hT_hat, h0, h1, h2, hTV⟩

/-- Concrete full-chain witness (`m = 2`, `i₀ = 0`, `k = 2`) for backward influence in the
three-state model (Section II.D): `loopForwardMatrix T 0 2` has pairwise distinct entries in
row `0`, yet there exist `N ≠ S` satisfying `SatisfiesTV` and yielding a valid distribution
`IsProbDist (loopPathProb 0 2 p T T_hat)`. -/
theorem threeState_backward_influence_witness :
    ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (N S : Matrix (Fin 3) (Fin 3) ℝ) (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ),
      IsProbDist p ∧
        (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
        N ∈ colStochastic ℝ (Fin 3) ∧
        S ∈ colStochastic ℝ (Fin 3) ∧
        N ≠ S ∧
        IsLoopCondProb T_hat ∧
        (∀ a b : Fin 3, T_hat a b 0 = N a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = S a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = S a b) ∧
        loopForwardMatrix T 0 2 0 0 ≠ loopForwardMatrix T 0 2 0 1 ∧
        loopForwardMatrix T 0 2 0 1 ≠ loopForwardMatrix T 0 2 0 2 ∧
        loopForwardMatrix T 0 2 0 0 ≠ loopForwardMatrix T 0 2 0 2 ∧
        SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
        IsProbDist (loopPathProb 0 2 p T T_hat) := by
  let p : Fin 3 → ℝ := Pi.single 0 1
  let Vmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c ↦
    if c = 0 then (if r = 0 then 1 else 0)
    else if c = 1 then (if r = 2 then 0 else 1 / 2)
    else (if r = 2 then 1 else 0)
  let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then 1 else Vmat
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r _ ↦ if r = 0 then 1 / 2 else if r = 1 then 0 else 1 / 2
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r _ ↦ if r = 1 then 1 else 0
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ := fun r c sFut ↦ if sFut = 0 then N r c else S r c
  have hp : IsProbDist p := isProbDist_pi_single 0
  have hVmat : Vmat ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases c <;> fin_cases r <;> simp [Vmat]
    · rw [Fin.sum_univ_three]
      fin_cases c <;> simp [Vmat]; norm_num
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3) := by
    intro j
    fin_cases j
    · simp [T]
    · simp [T, hVmat]
  have hN : N ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> simp [N]
    · rw [Fin.sum_univ_three]
      simp [N]
      norm_num
  have hS : S ∈ colStochastic ℝ (Fin 3) := by
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
    · fin_cases r <;> simp [S]
    · rw [Fin.sum_univ_three]
      simp [S]
  have hNS : N ≠ S := by
    intro hEq
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 0) hEq
    simp [N, S] at h1
  have h0 : ∀ a b : Fin 3, T_hat a b 0 = N a b := fun a b ↦ by simp [T_hat]
  have h1 : ∀ a b : Fin 3, T_hat a b 1 = S a b := fun a b ↦ by simp [T_hat]
  have h2 : ∀ a b : Fin 3, T_hat a b 2 = S a b := fun a b ↦ by simp [T_hat]
  have hT_hat : IsLoopCondProb T_hat := isLoopCondProb_ite_zero hN hS
  have hV_eq : loopForwardMatrix T 0 2 = Vmat := by
    rw [loopForwardMatrix_zero_two]
    simp [T]
  have hV01 : loopForwardMatrix T 0 2 0 0 ≠ loopForwardMatrix T 0 2 0 1 := by
    rw [hV_eq]
    simp [Vmat]
  have hV12 : loopForwardMatrix T 0 2 0 1 ≠ loopForwardMatrix T 0 2 0 2 := by
    rw [hV_eq]
    simp [Vmat]
  have hV02 : loopForwardMatrix T 0 2 0 0 ≠ loopForwardMatrix T 0 2 0 2 := by
    rw [hV_eq]
    simp [Vmat]
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [threeState_tv_iff_of_colStochastic h0 h1 h2 hN hS
      (loopForwardMatrix_mem_colStochastic hT 0 2), hV_eq]
    intro sPrev
    simp [N, S, Vmat]
    norm_num
  have hik : (0 : Fin 2).succ ≤ (2 : Fin 3) := by decide
  have hprob : IsProbDist (loopPathProb 0 2 p T T_hat) :=
    isProbDist_loopPathProb hik hp hT hT_hat hTV
  exact ⟨p, T, N, S, T_hat, hp, hT, hN, hS, hNS, hT_hat, h0, h1, h2, hV01, hV12, hV02, hTV, hprob⟩

end ThreeStateGeometry

section ChickenAndEggParadox

/-- Loop transition matrix `S` (`T_hat(σ_i | σ̃_{i-1}, 0)`) when the chick travels back in time
from `t = k` to `t = i` (Section II.F, Eq. (16)): column `0` is `e₀`, and columns `1` and `2`
are `e₁`. -/
def chickenEggS : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ (c = 1 ∨ c = 2)) then 1 else 0

theorem chickenEggS_def :
    chickenEggS =
      Matrix.of fun r c : Fin 3 ↦
        if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ (c = 1 ∨ c = 2)) then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem chickenEggS_apply (r c : Fin 3) :
    chickenEggS r c =
      if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ (c = 1 ∨ c = 2)) then (1 : ℝ) else 0 := by
  rfl

/-- `chickenEggS` is column-stochastic. -/
theorem chickenEggS_mem_colStochastic : chickenEggS ∈ colStochastic ℝ (Fin 3) := by
  rw [mem_colStochastic_iff_sum]
  refine ⟨fun r c ↦ ?_, fun c ↦ ?_⟩
  · simp only [chickenEggS_apply]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_three]
    fin_cases c <;> simp

/-- Loop transition matrix `N` (`T_hat(σ_i | σ̃_{i-1}, 1) = T_hat(σ_i | σ̃_{i-1}, 2)`) when no
chick travels back in time (Section II.F, Eq. (16)): the `3 × 3` identity matrix. -/
def chickenEggN : Matrix (Fin 3) (Fin 3) ℝ :=
  1

theorem chickenEggN_def : chickenEggN = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

@[simp]
theorem chickenEggN_apply (r c : Fin 3) :
    chickenEggN r c = if r = c then (1 : ℝ) else 0 := by
  exact Matrix.one_apply

/-- `chickenEggN` is column-stochastic. -/
theorem chickenEggN_mem_colStochastic : chickenEggN ∈ colStochastic ℝ (Fin 3) := by
  rw [chickenEggN_def]
  exact Submonoid.one_mem (colStochastic ℝ (Fin 3))

/-- Forward transition matrix `V` in the chicken-and-egg paradox (Section II.F, Eq. (17)):
column `0` is `(α₀, α₁, 1 - α₀ - α₁)`, column `1` is `(β₀, β₁, 1 - β₀ - β₁)`, and column `2`
is `(0, 0, 1)`. -/
def chickenEggV (α₀ α₁ β₀ β₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    if c = 0 then
      if r = 0 then α₀ else if r = 1 then α₁ else 1 - α₀ - α₁
    else if c = 1 then
      if r = 0 then β₀ else if r = 1 then β₁ else 1 - β₀ - β₁
    else
      if r = 2 then 1 else 0

theorem chickenEggV_def (α₀ α₁ β₀ β₁ : ℝ) :
    chickenEggV α₀ α₁ β₀ β₁ =
      Matrix.of fun r c : Fin 3 ↦
        if c = 0 then
          if r = 0 then α₀ else if r = 1 then α₁ else 1 - α₀ - α₁
        else if c = 1 then
          if r = 0 then β₀ else if r = 1 then β₁ else 1 - β₀ - β₁
        else
          if r = 2 then 1 else 0 := by
  rfl

@[simp]
theorem chickenEggV_apply (α₀ α₁ β₀ β₁ : ℝ) (r c : Fin 3) :
    chickenEggV α₀ α₁ β₀ β₁ r c =
      if c = 0 then
        if r = 0 then α₀ else if r = 1 then α₁ else 1 - α₀ - α₁
      else if c = 1 then
        if r = 0 then β₀ else if r = 1 then β₁ else 1 - β₀ - β₁
      else
        if r = 2 then 1 else 0 := by
  rfl

/-- Every column of `chickenEggV α₀ α₁ β₀ β₁` sums to `1`. -/
theorem chickenEggV_sum_col (α₀ α₁ β₀ β₁ : ℝ) (c : Fin 3) :
    ∑ r : Fin 3, chickenEggV α₀ α₁ β₀ β₁ r c = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases c <;> simp

/-- `chickenEggV α₀ α₁ β₀ β₁` is column-stochastic if and only if all entries are nonnegative
(`0 ≤ α₀, α₁`, `α₀ + α₁ ≤ 1`, `0 ≤ β₀, β₁`, `β₀ + β₁ ≤ 1`). -/
theorem chickenEggV_mem_colStochastic_iff (α₀ α₁ β₀ β₁ : ℝ) :
    chickenEggV α₀ α₁ β₀ β₁ ∈ colStochastic ℝ (Fin 3) ↔
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ α₀ + α₁ ≤ 1 ∧ 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ β₀ + β₁ ≤ 1 := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · intro ⟨hnonneg, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hnonneg 0 0
    · simpa using hnonneg 1 0
    · have h := hnonneg 2 0
      simp at h
      linarith
    · simpa using hnonneg 0 1
    · simpa using hnonneg 1 1
    · have h := hnonneg 2 1
      simp at h
      linarith
  · rintro ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩
    refine ⟨fun r c ↦ ?_, chickenEggV_sum_col α₀ α₁ β₀ β₁⟩
    fin_cases c <;> fin_cases r <;> simp <;> linarith

/-- Eq. (20) of Section II.F: substituting `chickenEggS`, `chickenEggN`, and
`chickenEggV α₀ α₁ β₀ β₁` into the `sPrev = 2` three-state consistency equation (Eq. (12))
yields `β₀`. -/
theorem chickenEgg_eq_3state_calc (α₀ α₁ β₀ β₁ : ℝ) :
    (chickenEggS 1 2 - chickenEggN 1 2) *
        (chickenEggV α₀ α₁ β₀ β₁ 0 1 - chickenEggV α₀ α₁ β₀ β₁ 0 0) -
      (chickenEggS 2 2 - chickenEggN 2 2) * chickenEggV α₀ α₁ β₀ β₁ 0 0 = β₀ := by
  simp

/-- Global consistency in the chicken-and-egg paradox (Section II.F, Eq. (20)): when
`T_hat · · 0 = chickenEggS`, `T_hat · · 1 = T_hat · · 2 = chickenEggN`, and
`V = chickenEggV α₀ α₁ β₀ β₁`, `SatisfiesTV T_hat V` holds if and only if `β₀ = 0`. -/
theorem chickenEgg_tv_iff {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b)
    (hN1 : ∀ a b : Fin 3, T_hat a b 1 = chickenEggN a b)
    (hN2 : ∀ a b : Fin 3, T_hat a b 2 = chickenEggN a b)
    (α₀ α₁ β₀ β₁ : ℝ) :
    SatisfiesTV T_hat (chickenEggV α₀ α₁ β₀ β₁) ↔ β₀ = 0 := by
  rw [threeState_tv_iff_zero_distinct hS0 hN1 hN2
    (sum_col_of_mem_colStochastic chickenEggN_mem_colStochastic)
    (sum_col_of_mem_colStochastic chickenEggS_mem_colStochastic)
    (chickenEggV_sum_col α₀ α₁ β₀ β₁)]
  constructor
  · intro h
    have h2 := h 2
    have hV02 : chickenEggV α₀ α₁ β₀ β₁ 0 2 = 0 := by simp
    rw [hV02, zero_sub, mul_neg, ← sub_eq_add_neg,
      chickenEgg_eq_3state_calc α₀ α₁ β₀ β₁] at h2
    exact h2
  · intro hb sPrev
    fin_cases sPrev <;> simp [hb]

/-- Joint probability of the chicken-and-egg path triple (Section II.F, Eq. (18)):
`(π i₀.castSucc = 2, π i₀.succ = 1, π k = 0)` has probability `prefixDist T i₀ p 2 * β₀`. -/
theorem chickenEgg_paradox_joint_prob {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (hik : i₀.succ ≤ k) (p : Fin 3 → ℝ) {T : Fin m → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b)
    {α₀ α₁ β₀ β₁ : ℝ} (hV : loopForwardMatrix T i₀ k = chickenEggV α₀ α₁ β₀ β₁) :
    ∑ π : Fin (m + 1) → Fin 3 with π i₀.castSucc = 2 ∧ π i₀.succ = 1 ∧ π k = 0,
      loopPathProb i₀ k p T T_hat π = prefixDist T i₀ p 2 * β₀ := by
  rw [loopPathProb_marginal_triple hik p hT T_hat 2 1 0, hS0, hV]
  simp

/-- Eq. (19) of Section II.F: when the system starts with no hen and no chick before `i₀`
(`prefixDist T i₀ p = Pi.single 2 1`), the chicken-and-egg joint probability equals `β₀`. -/
theorem chickenEgg_paradox_joint_prob_single {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (hik : i₀.succ ≤ k) (p : Fin 3 → ℝ) {T : Fin m → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b)
    {α₀ α₁ β₀ β₁ : ℝ} (hV : loopForwardMatrix T i₀ k = chickenEggV α₀ α₁ β₀ β₁)
    (hU : prefixDist T i₀ p = Pi.single 2 1) :
    ∑ π : Fin (m + 1) → Fin 3 with π i₀.castSucc = 2 ∧ π i₀.succ = 1 ∧ π k = 0,
      loopPathProb i₀ k p T T_hat π = β₀ := by
  rw [chickenEgg_paradox_joint_prob hik p hT hS0 hV, hU]
  simp

/-- Preclusion of the chicken-and-egg paradox (Section II.F, Eqs. (19)–(20)): under
`SatisfiesTV T_hat (loopForwardMatrix T i₀ k)`, `β₀ = 0`, so both the `(2, 1, 0)` chicken-and-egg
triple and the entire event `(π i₀.castSucc = 2 ∧ π k = 0)` occur with probability zero. -/
theorem chickenEgg_paradox_prob_zero {m : ℕ} {i₀ : Fin m} {k : Fin (m + 1)}
    (hik : i₀.succ ≤ k) (p : Fin 3 → ℝ) {T : Fin m → Matrix (Fin 3) (Fin 3) ℝ}
    (hT : ∀ j : Fin m, T j ∈ colStochastic ℝ (Fin 3))
    {T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hS0 : ∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b)
    (hN1 : ∀ a b : Fin 3, T_hat a b 1 = chickenEggN a b)
    (hN2 : ∀ a b : Fin 3, T_hat a b 2 = chickenEggN a b)
    {α₀ α₁ β₀ β₁ : ℝ} (hV : loopForwardMatrix T i₀ k = chickenEggV α₀ α₁ β₀ β₁)
    (hTV : SatisfiesTV T_hat (loopForwardMatrix T i₀ k)) :
    (∑ π : Fin (m + 1) → Fin 3 with π i₀.castSucc = 2 ∧ π i₀.succ = 1 ∧ π k = 0,
      loopPathProb i₀ k p T T_hat π = 0) ∧
      (∑ π : Fin (m + 1) → Fin 3 with π i₀.castSucc = 2 ∧ π k = 0,
        loopPathProb i₀ k p T T_hat π = 0) := by
  have hb0 : β₀ = 0 := by
    rw [hV] at hTV
    exact (chickenEgg_tv_iff hS0 hN1 hN2 α₀ α₁ β₀ β₁).mp hTV
  refine ⟨?_, ?_⟩
  · rw [chickenEgg_paradox_joint_prob hik p hT hS0 hV, hb0, mul_zero]
  · rw [← Finset.sum_fiberwise
      (Finset.univ.filter fun π : Fin (m + 1) → Fin 3 ↦ π i₀.castSucc = 2 ∧ π k = 0)
      (fun π : Fin (m + 1) → Fin 3 ↦ π i₀.succ)]
    have hfiber : ∀ sCurr : Fin 3,
        (∑ π ∈ (Finset.univ.filter fun π : Fin (m + 1) → Fin 3 ↦
            π i₀.castSucc = 2 ∧ π k = 0).filter (fun π ↦ π i₀.succ = sCurr),
          loopPathProb i₀ k p T T_hat π) =
          prefixDist T i₀ p 2 * T_hat sCurr 2 0 * loopForwardMatrix T i₀ k 0 sCurr := by
      intro sCurr
      have hfilt :
          ((Finset.univ.filter fun π : Fin (m + 1) → Fin 3 ↦
              π i₀.castSucc = 2 ∧ π k = 0).filter fun π ↦ π i₀.succ = sCurr) =
            Finset.univ.filter fun π : Fin (m + 1) → Fin 3 ↦
              π i₀.castSucc = 2 ∧ π i₀.succ = sCurr ∧ π k = 0 := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [hfilt, loopPathProb_marginal_triple hik p hT T_hat 2 sCurr 0]
    simp_rw [hfiber, hS0, hV, Fin.sum_univ_three]
    simp [hb0]

/-- Concrete consistent chain (`m = 2`, `i₀ = 0`, `k = 2`) for the chicken-and-egg model
(Section II.F) with `β₀ = 0`, `p = Pi.single 2 1`, `IsProbDist (loopPathProb 0 2 p T T_hat)`,
and vanishing chicken-and-egg event probability. -/
theorem chickenEgg_consistency_witness :
    ∃ (p : Fin 3 → ℝ) (T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ),
      p = Pi.single 2 1 ∧
        IsProbDist p ∧
        (∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3)) ∧
        IsLoopCondProb T_hat ∧
        (∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b) ∧
        (∀ a b : Fin 3, T_hat a b 1 = chickenEggN a b) ∧
        (∀ a b : Fin 3, T_hat a b 2 = chickenEggN a b) ∧
        loopForwardMatrix T 0 2 = chickenEggV (1 / 3) (1 / 3) 0 (1 / 2) ∧
        SatisfiesTV T_hat (loopForwardMatrix T 0 2) ∧
        IsProbDist (loopPathProb 0 2 p T T_hat) ∧
        (∑ π : Fin 3 → Fin 3 with π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0,
          loopPathProb 0 2 p T T_hat π = 0) := by
  let p : Fin 3 → ℝ := Pi.single 2 1
  let Vmat : Matrix (Fin 3) (Fin 3) ℝ := chickenEggV (1 / 3) (1 / 3) 0 (1 / 2)
  let T : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦ if j = 0 then 1 else Vmat
  let T_hat : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b c ↦ if c = 0 then chickenEggS a b else chickenEggN a b
  have hp : IsProbDist p := isProbDist_pi_single 2
  have hVmat : Vmat ∈ colStochastic ℝ (Fin 3) :=
    (chickenEggV_mem_colStochastic_iff (1 / 3) (1 / 3) 0 (1 / 2)).mpr (by norm_num)
  have hT : ∀ j : Fin 2, T j ∈ colStochastic ℝ (Fin 3) := by
    intro j
    fin_cases j
    · simp [T]
    · simp [T, hVmat]
  have hS0 : ∀ a b : Fin 3, T_hat a b 0 = chickenEggS a b := fun a b ↦ by simp [T_hat]
  have hN1 : ∀ a b : Fin 3, T_hat a b 1 = chickenEggN a b := fun a b ↦ by simp [T_hat]
  have hN2 : ∀ a b : Fin 3, T_hat a b 2 = chickenEggN a b := fun a b ↦ by simp [T_hat]
  have hT_hat : IsLoopCondProb T_hat :=
    isLoopCondProb_ite_zero chickenEggS_mem_colStochastic chickenEggN_mem_colStochastic
  have hV_eq : loopForwardMatrix T 0 2 = Vmat := by
    rw [loopForwardMatrix_zero_two]
    simp [T]
  have hTV : SatisfiesTV T_hat (loopForwardMatrix T 0 2) := by
    rw [hV_eq]
    exact (chickenEgg_tv_iff hS0 hN1 hN2 (1 / 3) (1 / 3) 0 (1 / 2)).mpr rfl
  have hik : (0 : Fin 2).succ ≤ (2 : Fin 3) := by decide
  have hprob : IsProbDist (loopPathProb 0 2 p T T_hat) :=
    isProbDist_loopPathProb hik hp hT hT_hat hTV
  have hzero :
      ∑ π : Fin 3 → Fin 3 with π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0,
        loopPathProb 0 2 p T T_hat π = 0 := by
    simpa using (chickenEgg_paradox_prob_zero hik p hT hS0 hN1 hN2 hV_eq hTV).1
  exact ⟨p, T, T_hat, rfl, hp, hT, hT_hat, hS0, hN1, hN2, hV_eq, hTV, hprob, hzero⟩

end ChickenAndEggParadox

end Papers.arxiv_1101_1927
