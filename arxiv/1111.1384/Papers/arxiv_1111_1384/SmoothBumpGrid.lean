module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Grahl, Shahar Nevo, "On Riemann's
   Theorem About Conditionally Convergent Series", arXiv:1111.1384,
   https://arxiv.org/abs/1111.1384v1. Original paper copyright (c) 2011 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_1111_1384.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth Bump Grid Series and Iterated Integral Bridges

Normalized smooth bump functions, smooth lattice grid series, permuted `n`-fold iterated improper
integral bridges on `[0, ∞)^n`, and the origin cusp counterexample for the unsmoothed radial bump
formula under standard Lean axioms for Grahl and Nevo, *On Riemann's Theorem About Conditionally
Convergent Series* (`arXiv:1111.1384v1`).

## Main declarations

* `unitBump1D`, `unitIntegralBump`, `latticeCenter`, `gridBumpSeries`: normalized `C^∞` bump
  functions and smooth lattice-centered bump series on `EuclideanSpace ℝ (Fin n)`.
* `contDiff_gridBumpSeries`, `contDiffOn_gridBumpSeries`,
  `gridBumpSeries_eq_zero_of_exists_lt_half`, `hasIteratedImproperIntegral_gridBumpSeries`: global
  and orthant `C^∞` smoothness, `[1/2, ∞)^n` support bound, and exact bridge from permuted
  `n`-fold iterated series sums to permuted iterated improper integrals on `positiveOrthant n`.
* `paperRawBump`, `not_differentiableAt_paperRawBump`, `not_contDiff_paperRawBump`: counterexample
  showing the unsmoothed Euclidean-norm formula in the Fubini counterexample construction is not
  differentiable (hence not `C^∞`) at the origin for `n ≥ 1` and `A > 0`.

## Source correspondence

* Section 1 (`main.tex`, lines 297–353): smooth bump grid construction and permuted iterated
  improper integral computation on `Q = [0, ∞)^n`.

## Formalization Notes

* Section 1 (`main.tex`, lines 315–319): the literal radial formula `A * exp(-1 / (0.49 - ‖x‖)^2)`
  for `‖x‖ < 0.49` has a cusp in `‖x‖` at `x = 0` (`not_differentiableAt_paperRawBump`); replacing
  it by `unitIntegralBump` restores `C^∞` smoothness while preserving compact support in
  `[-0.49, 0.49]^n`, unit Lebesgue integral, and coordinatewise Fubini factorization.
-/

public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Normalized 1D and `n`-dimensional smooth bumps and smooth grid bump series -/

private def baseBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 49 / 100
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized one-dimensional `C^∞` bump function supported in `(-49/100, 49/100)` with unit
Lebesgue integral on `ℝ`. -/
def unitBump1D : ℝ → ℝ :=
  baseBump1D.normed MeasureTheory.volume

/-- `unitBump1D` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_unitBump1D : ContDiff ℝ (⊤ : ℕ∞) unitBump1D := by
  exact baseBump1D.contDiff_normed

/-- `unitBump1D` is continuous on `ℝ`. -/
theorem continuous_unitBump1D : Continuous unitBump1D := by
  exact baseBump1D.continuous_normed

/-- `unitBump1D` is everywhere nonnegative. -/
theorem unitBump1D_nonneg (t : ℝ) : 0 ≤ unitBump1D t := by
  exact baseBump1D.nonneg_normed t

/-- `unitBump1D` vanishes whenever `49 / 100 ≤ |t|`. -/
theorem unitBump1D_eq_zero_of_le_abs {t : ℝ} (ht : 49 / 100 ≤ |t|) : unitBump1D t = 0 := by
  have hnot : t ∉ Function.support unitBump1D := by
    change t ∉ Function.support (baseBump1D.normed MeasureTheory.volume)
    rw [baseBump1D.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬ |t| < 49 / 100
    linarith
  exact Function.notMem_support.mp hnot

/-- `unitBump1D` is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_unitBump1D : MeasureTheory.Integrable unitBump1D MeasureTheory.volume := by
  exact baseBump1D.integrable_normed

/-- The Lebesgue integral of `unitBump1D` over `ℝ` equals `1`. -/
theorem integral_unitBump1D : (∫ t : ℝ, unitBump1D t) = 1 := by
  exact baseBump1D.integral_normed

/-- The interval integral of `unitBump1D` over `[-1/2, 1/2]` equals `1`. -/
theorem intervalIntegral_unitBump1D : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), unitBump1D t) = 1 := by
  have hsupp : Function.support unitBump1D ⊆ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
    intro t ht
    by_contra hmem
    have habs : 49 / 100 ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or] at hmem
      rcases hmem with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact ht (unitBump1D_eq_zero_of_le_abs habs)
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsupp, integral_unitBump1D]

/-- Separable `n`-dimensional `C^∞` bump function `∏ i, unitBump1D (x i)` supported in
`[-49/100, 49/100]^n` with unit Lebesgue integral. -/
def unitIntegralBump (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, unitBump1D (x i)

/-- Unfolding lemma for `unitIntegralBump`. -/
theorem unitIntegralBump_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    unitIntegralBump n x = ∏ i : Fin n, unitBump1D (x i) := by rfl

/-- Evaluation lemma for `unitIntegralBump`. -/
@[simp, grind =]
theorem unitIntegralBump_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    unitIntegralBump n x = ∏ i : Fin n, unitBump1D (x i) := by rfl

/-- `unitIntegralBump n` is `C^∞` smooth on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_unitIntegralBump (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (unitIntegralBump n) := by
  refine contDiff_prod fun i _ ↦ ?_
  exact contDiff_unitBump1D.comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i).contDiff

/-- `unitIntegralBump n` is everywhere nonnegative. -/
theorem unitIntegralBump_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ unitIntegralBump n x :=
  Finset.prod_nonneg fun i _ ↦ unitBump1D_nonneg (x i)

/-- `unitIntegralBump n x` vanishes whenever some coordinate satisfies `49 / 100 ≤ |x i|`. -/
theorem unitIntegralBump_eq_zero_of_exists_le_abs {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin n} (hi : 49 / 100 ≤ |x i|) : unitIntegralBump n x = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (unitBump1D_eq_zero_of_le_abs hi)

/-- Shifted integer lattice center `(j_0 + 1, …, j_{n-1} + 1)` in `EuclideanSpace ℝ (Fin n)`
corresponding to `1`-based positive integer coordinates. -/
def latticeCenter {n : ℕ} (j : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (j i : ℝ) + 1)

/-- Unfolding lemma for `latticeCenter`. -/
theorem latticeCenter_def {n : ℕ} (j : Fin n → ℕ) :
    latticeCenter j = WithLp.toLp 2 (fun i ↦ (j i : ℝ) + 1) := by rfl

/-- Coordinate evaluation of `latticeCenter`. -/
@[simp, grind =]
theorem latticeCenter_apply {n : ℕ} (j : Fin n → ℕ) (i : Fin n) :
    latticeCenter j i = (j i : ℝ) + 1 := by rfl

/-- Smooth bump series `∑' j, b j * unitIntegralBump n (x - latticeCenter j)` placing bumps weighted
by `b j` at the positive integer lattice points `latticeCenter j`. -/
def gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' j : Fin n → ℕ, b j * unitIntegralBump n (x - latticeCenter j)

/-- Unfolding lemma for `gridBumpSeries`. -/
theorem gridBumpSeries_def {n : ℕ} (b : (Fin n → ℕ) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gridBumpSeries b x = ∑' j : Fin n → ℕ, b j * unitIntegralBump n (x - latticeCenter j) := by rfl

private theorem lattice_index_unique_1D {t₁ t₂ : ℝ} {q₁ q₂ : ℕ}
    (h12 : |t₁ - t₂| < 1 / 100)
    (hq₁ : |t₁ - ((q₁ : ℝ) + 1)| < 49 / 100)
    (hq₂ : |t₂ - ((q₂ : ℝ) + 1)| < 49 / 100) : q₁ = q₂ := by
  rw [abs_lt] at h12 hq₁ hq₂
  have hcast1 : (q₁ : ℤ) < (q₂ : ℤ) + 1 := by exact_mod_cast (by linarith : (q₁ : ℝ) < q₂ + 1)
  have hcast2 : (q₂ : ℤ) < (q₁ : ℤ) + 1 := by exact_mod_cast (by linarith : (q₂ : ℝ) < q₁ + 1)
  omega

private theorem local_single_term_gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ x', (∀ i, |x' i - x i| < 1 / 200) → gridBumpSeries b x' = 0) ∨
      ∃ j₀ : Fin n → ℕ, ∀ x', (∀ i, |x' i - x i| < 1 / 200) →
        gridBumpSeries b x' = b j₀ * unitIntegralBump n (x' - latticeCenter j₀) := by
  by_cases hex : ∃ j₀ : Fin n → ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
      (∀ i, |y i - x i| < 1 / 200) ∧ ∀ i, |y i - ((j₀ i : ℝ) + 1)| < 49 / 100
  · right
    rcases hex with ⟨j₀, y, hyx, hyj₀⟩
    refine ⟨j₀, fun x' hx' ↦ ?_⟩
    rw [gridBumpSeries_def]
    refine tsum_eq_single j₀ fun j hj ↦ ?_
    by_cases hsupp : ∀ i, |x' i - ((j i : ℝ) + 1)| < 49 / 100
    · exfalso
      apply hj
      ext i
      have hxy : |x' i - y i| < 1 / 100 := by
        have h1 := hx' i
        have h2 := hyx i
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      exact lattice_index_unique_1D hxy (hsupp i) (hyj₀ i)
    · push Not at hsupp
      rcases hsupp with ⟨i, hi⟩
      have hsub : (x' - latticeCenter j) i = x' i - ((j i : ℝ) + 1) := by simp
      rw [unitIntegralBump_eq_zero_of_exists_le_abs (by rwa [hsub]), mul_zero]
  · left
    intro x' hx'
    rw [gridBumpSeries_def]
    have hzero : ∀ j : Fin n → ℕ, b j * unitIntegralBump n (x' - latticeCenter j) = 0 := fun j ↦ by
      by_cases hsupp : ∀ i, |x' i - ((j i : ℝ) + 1)| < 49 / 100
      · exfalso
        exact hex ⟨j, x', hx', hsupp⟩
      · push Not at hsupp
        rcases hsupp with ⟨i, hi⟩
        have hsub : (x' - latticeCenter j) i = x' i - ((j i : ℝ) + 1) := by simp
        rw [unitIntegralBump_eq_zero_of_exists_le_abs (by rwa [hsub]), mul_zero]
    simp_rw [hzero, tsum_zero]

/-- `gridBumpSeries b` is `C^∞` smooth on the entire space `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (gridBumpSeries b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let pr := fun i : Fin n ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i
  have hnhds : {x' : EuclideanSpace ℝ (Fin n) | ∀ i, |x' i - x i| < 1 / 200} ∈ nhds x := by
    have heq : {x' : EuclideanSpace ℝ (Fin n) | ∀ i, |x' i - x i| < 1 / 200} =
        ⋂ i : Fin n, pr i ⁻¹' Metric.ball (x i) (1 / 200) := by
      ext x'
      simp [pr, Metric.mem_ball, Real.dist_eq]
    rw [heq, Filter.iInter_mem]
    intro i
    exact (pr i).continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (x i) (by norm_num))
  rcases local_single_term_gridBumpSeries b x with hzero | ⟨j₀, hj₀⟩
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with x' hx' using hzero x' hx'
  · have hterm : ContDiff ℝ (⊤ : ℕ∞)
        (fun x' ↦ b j₀ * unitIntegralBump n (x' - latticeCenter j₀)) :=
      contDiff_const.mul ((contDiff_unitIntegralBump n).comp (contDiff_id.sub contDiff_const))
    refine hterm.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with x' hx' using hj₀ x' hx'

/-- `gridBumpSeries b` is `C^∞` smooth on `positiveOrthant n`. -/
theorem contDiffOn_gridBumpSeries {n : ℕ} (b : (Fin n → ℕ) → ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gridBumpSeries b) (positiveOrthant n) :=
  (contDiff_gridBumpSeries b).contDiffOn

/-- `gridBumpSeries b` vanishes outside `{x | ∀ i, 1 / 2 ≤ x i}` because every lattice bump has
support strictly inside `[1 - 49/100, ∞)^n ⊆ [1/2, ∞)^n`. -/
theorem gridBumpSeries_eq_zero_of_exists_lt_half {n : ℕ} (b : (Fin n → ℕ) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hi : x i < 1 / 2) :
    gridBumpSeries b x = 0 := by
  rw [gridBumpSeries_def]
  have hzero : ∀ j : Fin n → ℕ, b j * unitIntegralBump n (x - latticeCenter j) = 0 := fun j ↦ by
    have habs : 49 / 100 ≤ |(x - latticeCenter j) i| := by
      have hsub : (x - latticeCenter j) i = x i - ((j i : ℝ) + 1) := by simp
      have hj_nonneg : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg (j i)
      rw [hsub, abs_of_neg (by linarith)]
      linarith
    rw [unitIntegralBump_eq_zero_of_exists_le_abs habs, mul_zero]
  simp_rw [hzero, tsum_zero]

/-! ### 2. Iterated improper integral bridge on `[0, ∞)^n` -/

private def bumpTrain1D (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' q : ℕ, c q * unitBump1D (t - ((q : ℝ) + 1))

private theorem bumpTrain1D_eq_gridBumpSeries (c : ℕ → ℝ) (t : ℝ) :
    bumpTrain1D c t = gridBumpSeries (fun j : Fin 1 → ℕ ↦ c (j 0)) (WithLp.toLp 2 fun _ ↦ t) := by
  rw [bumpTrain1D, gridBumpSeries_def]
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  rw [← e.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hprod : unitIntegralBump 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) - latticeCenter j) =
      unitBump1D (t - ((j 0 : ℝ) + 1)) := by
    simp
  rw [hprod]
  simp [e]

private theorem continuous_bumpTrain1D (c : ℕ → ℝ) : Continuous (bumpTrain1D c) := by
  have heq : bumpTrain1D c = fun t ↦
      gridBumpSeries (fun j : Fin 1 → ℕ ↦ c (j 0)) (WithLp.toLp 2 fun _ ↦ t) :=
    funext (bumpTrain1D_eq_gridBumpSeries c)
  rw [heq]
  have hlin : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) :
      EuclideanSpace ℝ (Fin 1))) := by
    let e := (EuclideanSpace.equiv (Fin 1) ℝ).symm
    exact e.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  exact (contDiff_gridBumpSeries _).continuous.comp hlin

private theorem bumpTrain1D_eq_zero_of_le_half (c : ℕ → ℝ) {t : ℝ} (ht : t ≤ 1 / 2) :
    bumpTrain1D c t = 0 := by
  rw [bumpTrain1D]
  have hzero : ∀ q : ℕ, c q * unitBump1D (t - ((q : ℝ) + 1)) = 0 := fun q ↦ by
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have habs : 49 / 100 ≤ |t - ((q : ℝ) + 1)| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [unitBump1D_eq_zero_of_le_abs habs, mul_zero]
  simp_rw [hzero, tsum_zero]

private theorem bumpTrain1D_eq_single_on_unit_interval (c : ℕ → ℝ) (q : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((q : ℝ) + 1 / 2) ((q : ℝ) + 3 / 2)) :
    bumpTrain1D c t = c q * unitBump1D (t - ((q : ℝ) + 1)) := by
  rw [bumpTrain1D]
  refine tsum_eq_single q fun r hr ↦ ?_
  have habs : 49 / 100 ≤ |t - ((r : ℝ) + 1)| := by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have hle : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_pos (by linarith [ht.1])]
      linarith [ht.1]
    · have hle : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_neg (by linarith [ht.2])]
      linarith [ht.2]
  rw [unitBump1D_eq_zero_of_le_abs habs, mul_zero]

private theorem intervalIntegral_bumpTrain1D_unit (c : ℕ → ℝ) (q : ℕ) :
    (∫ t in ((q : ℝ) + 1 / 2)..((q : ℝ) + 3 / 2), bumpTrain1D c t) = c q := by
  have hle : (q : ℝ) + 1 / 2 ≤ (q : ℝ) + 3 / 2 := by linarith
  have hcongr : (∫ t in ((q : ℝ) + 1 / 2)..((q : ℝ) + 3 / 2), bumpTrain1D c t) =
      ∫ t in ((q : ℝ) + 1 / 2)..((q : ℝ) + 3 / 2), c q * unitBump1D (t - ((q : ℝ) + 1)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hle] at ht
    exact bumpTrain1D_eq_single_on_unit_interval c q ht
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  have ha : (q : ℝ) + 1 / 2 - ((q : ℝ) + 1) = -1 / 2 := by ring
  have hb : (q : ℝ) + 3 / 2 - ((q : ℝ) + 1) = 1 / 2 := by ring
  rw [ha, hb, intervalIntegral_unitBump1D, mul_one]

private theorem intervalIntegral_bumpTrain1D_between (c : ℕ → ℝ) {T : ℝ} (hT : 1 / 2 ≤ T) :
    let N : ℕ := ⌊T - 1 / 2⌋₊
    min (seqPartialSum c N) (seqPartialSum c (N + 1)) ≤ ∫ t in (0 : ℝ)..T, bumpTrain1D c t ∧
      (∫ t in (0 : ℝ)..T, bumpTrain1D c t) ≤ max (seqPartialSum c N) (seqPartialSum c (N + 1)) := by
  intro N
  have hsub_nonneg : 0 ≤ T - 1 / 2 := by linarith
  have hN_le : (N : ℝ) + 1 / 2 ≤ T := by
    have hfl : (N : ℝ) ≤ T - 1 / 2 := Nat.floor_le hsub_nonneg
    linarith
  have hT_lt : T < (N : ℝ) + 3 / 2 := by
    have hfl : T - 1 / 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one (T - 1 / 2)
    linarith
  have hcont := continuous_bumpTrain1D c
  have hint : ∀ a b : ℝ, IntervalIntegrable (bumpTrain1D c) MeasureTheory.volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  have hsplit1 : (∫ t in (0 : ℝ)..T, bumpTrain1D c t) =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), bumpTrain1D c t) +
        ∫ t in (1 / 2 : ℝ)..T, bumpTrain1D c t :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) T)).symm
  have hzero_init : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), bumpTrain1D c t) = 0 := by
    have hc0 : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), bumpTrain1D c t) =
        ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact bumpTrain1D_eq_zero_of_le_half c ht.2
    rw [hc0, intervalIntegral.integral_zero]
  have hsplit2 : (∫ t in (1 / 2 : ℝ)..T, bumpTrain1D c t) =
      (∫ t in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), bumpTrain1D c t) +
        ∫ t in ((N : ℝ) + 1 / 2)..T, bumpTrain1D c t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint (1 / 2) ((N : ℝ) + 1 / 2)) (hint ((N : ℝ) + 1 / 2) T)).symm
  have hsum_N : (∫ t in (1 / 2 : ℝ)..((N : ℝ) + 1 / 2), bumpTrain1D c t) = seqPartialSum c N := by
    let pts : ℕ → ℝ := fun q ↦ (q : ℝ) + 1 / 2
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := bumpTrain1D c)
      (μ := MeasureTheory.volume) (a := pts) (n := N)
      (fun q _ ↦ hint (pts q) (pts (q + 1)))
    have hpts0 : pts 0 = 1 / 2 := by simp [pts]
    have hptsN : pts N = (N : ℝ) + 1 / 2 := rfl
    rw [hpts0, hptsN] at hadj
    rw [← hadj, seqPartialSum_def]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hpt_succ : pts (q + 1) = (q : ℝ) + 3 / 2 := by simp [pts]; ring
    rw [hpt_succ]
    exact intervalIntegral_bumpTrain1D_unit c q
  have hrem_eq : (∫ t in ((N : ℝ) + 1 / 2)..T, bumpTrain1D c t) =
      c N * ∫ u in (-1 / 2 : ℝ)..(T - ((N : ℝ) + 1)), unitBump1D u := by
    have hcongr : (∫ t in ((N : ℝ) + 1 / 2)..T, bumpTrain1D c t) =
        ∫ t in ((N : ℝ) + 1 / 2)..T, c N * unitBump1D (t - ((N : ℝ) + 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hN_le] at ht
      exact bumpTrain1D_eq_single_on_unit_interval c N ⟨ht.1, ht.2.trans hT_lt.le⟩
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
    have ha : (N : ℝ) + 1 / 2 - ((N : ℝ) + 1) = -1 / 2 := by ring
    rw [ha]
  set θ : ℝ := ∫ u in (-1 / 2 : ℝ)..(T - ((N : ℝ) + 1)), unitBump1D u
  have hθ_nonneg : 0 ≤ θ :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ unitBump1D_nonneg u
  have hθ_le_one : θ ≤ 1 := by
    have hadd : θ + ∫ u in (T - ((N : ℝ) + 1))..(1 / 2 : ℝ), unitBump1D u = 1 := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (continuous_unitBump1D.intervalIntegrable (μ := MeasureTheory.volume)
          (-1 / 2) (T - ((N : ℝ) + 1)))
        (continuous_unitBump1D.intervalIntegrable (μ := MeasureTheory.volume)
          (T - ((N : ℝ) + 1)) (1 / 2))
      rw [intervalIntegral_unitBump1D] at h1
      exact h1
    have hrest_nonneg : 0 ≤ ∫ u in (T - ((N : ℝ) + 1))..(1 / 2 : ℝ), unitBump1D u :=
      intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ unitBump1D_nonneg u
    linarith
  have htotal : (∫ t in (0 : ℝ)..T, bumpTrain1D c t) =
      (1 - θ) * seqPartialSum c N + θ * seqPartialSum c (N + 1) := by
    rw [hsplit1, hzero_init, zero_add, hsplit2, hsum_N, hrem_eq, seqPartialSum_succ]
    ring
  rw [htotal]
  have h1θ : 0 ≤ 1 - θ := by linarith
  constructor
  · calc min (seqPartialSum c N) (seqPartialSum c (N + 1))
        = (1 - θ) * min (seqPartialSum c N) (seqPartialSum c (N + 1)) +
            θ * min (seqPartialSum c N) (seqPartialSum c (N + 1)) := by ring
      _ ≤ (1 - θ) * seqPartialSum c N + θ * seqPartialSum c (N + 1) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) h1θ)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ_nonneg)
  · calc (1 - θ) * seqPartialSum c N + θ * seqPartialSum c (N + 1)
        ≤ (1 - θ) * max (seqPartialSum c N) (seqPartialSum c (N + 1)) +
            θ * max (seqPartialSum c N) (seqPartialSum c (N + 1)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) h1θ)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ_nonneg)
      _ = max (seqPartialSum c N) (seqPartialSum c (N + 1)) := by ring

private theorem hasImproperIntegralIci_bumpTrain1D {c : ℕ → ℝ} {s : EReal}
    (hc : HasExtendedSeqSum c s) : HasImproperIntegralIci (bumpTrain1D c) s := by
  rw [hasImproperIntegralIci_def]
  refine ⟨fun T _ ↦ (continuous_bumpTrain1D c).intervalIntegrable 0 T, ?_⟩
  rw [hasExtendedSeqSum_iff] at hc
  have hfloor_top : Filter.Tendsto (fun T : ℝ ↦ ⌊T - 1 / 2⌋₊) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [Filter.Ici_mem_atTop ((m : ℝ) + 1 / 2)] with T hT
    exact Nat.le_floor (by linarith [Set.mem_Ici.mp hT])
  have hN : Filter.Tendsto
      (fun T : ℝ ↦ (↑(seqPartialSum c ⌊T - 1 / 2⌋₊) : EReal)) Filter.atTop (nhds s) :=
    hc.comp hfloor_top
  have hN1 : Filter.Tendsto
      (fun T : ℝ ↦ (↑(seqPartialSum c (⌊T - 1 / 2⌋₊ + 1)) : EReal)) Filter.atTop (nhds s) :=
    (hc.comp (Filter.tendsto_add_atTop_nat 1)).comp hfloor_top
  have hmin : Filter.Tendsto
      (fun T : ℝ ↦ min (↑(seqPartialSum c ⌊T - 1 / 2⌋₊) : EReal)
        (↑(seqPartialSum c (⌊T - 1 / 2⌋₊ + 1)) : EReal)) Filter.atTop (nhds s) := by
    simpa only [min_self] using hN.min hN1
  have hmax : Filter.Tendsto
      (fun T : ℝ ↦ max (↑(seqPartialSum c ⌊T - 1 / 2⌋₊) : EReal)
        (↑(seqPartialSum c (⌊T - 1 / 2⌋₊ + 1)) : EReal)) Filter.atTop (nhds s) := by
    simpa only [max_self] using hN.max hN1
  have hmono : Monotone (fun x : ℝ ↦ (x : EReal)) := fun _ _ h ↦ EReal.coe_le_coe_iff.mpr h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [Filter.Ici_mem_atTop (1 / 2 : ℝ)] with T hT
    have hle := (intervalIntegral_bumpTrain1D_between c hT).1
    exact (hmono.map_min).symm.trans_le (EReal.coe_le_coe_iff.mpr hle)
  · filter_upwards [Filter.Ici_mem_atTop (1 / 2 : ℝ)] with T hT
    have hle := (intervalIntegral_bumpTrain1D_between c hT).2
    exact (EReal.coe_le_coe_iff.mpr hle).trans_eq hmono.map_max

private def separableBumpTrain {m : ℕ} (B : (Fin m → ℕ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑' j : Fin m → ℕ, B j * ∏ r : Fin m, unitBump1D (y r - ((j r : ℝ) + 1))

private theorem separableBumpTrain_zero (B : (Fin 0 → ℕ) → ℝ) (y : Fin 0 → ℝ) :
    separableBumpTrain B y = B Fin.elim0 := by
  rw [separableBumpTrain, tsum_fintype]
  have hu : (Finset.univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
    ext j
    simp only [Finset.mem_univ, true_iff]
    exact Finset.mem_singleton.mpr (Subsingleton.elim j Fin.elim0)
  rw [hu, Finset.sum_singleton]
  simp

private theorem separableBumpTrain_succ {m : ℕ} (B : (Fin (m + 1) → ℕ) → ℝ)
    (y : Fin m → ℝ) (t : ℝ) :
    separableBumpTrain B (Fin.snoc y t) =
      bumpTrain1D
        (fun q : ℕ ↦ separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y) t := by
  rw [separableBumpTrain, bumpTrain1D]
  let yt : Fin (m + 1) → ℝ := Fin.snoc y t
  let term : (Fin (m + 1) → ℕ) → ℝ := fun j ↦
    B j * ∏ r : Fin (m + 1), unitBump1D (yt r - ((j r : ℝ) + 1))
  change (∑' j : Fin (m + 1) → ℕ, term j) =
    ∑' q : ℕ, separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y *
      unitBump1D (t - ((q : ℝ) + 1))
  have hfactor : ∀ (j' : Fin m → ℕ) (q : ℕ), term (Fin.snoc j' q) =
      (B (Fin.snoc j' q) * ∏ r : Fin m, unitBump1D (y r - ((j' r : ℝ) + 1))) *
        unitBump1D (t - ((q : ℝ) + 1)) := fun j' q ↦ by
    simp only [term, yt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
  by_cases hex : ∃ j₀ : Fin (m + 1) → ℕ,
      ∀ r : Fin (m + 1), |yt r - ((j₀ r : ℝ) + 1)| < 49 / 100
  · rcases hex with ⟨j₀, hj₀⟩
    let q₀ : ℕ := j₀ (Fin.last m)
    let j'₀ : Fin m → ℕ := Fin.init j₀
    have hj₀_eq : Fin.snoc j'₀ q₀ = j₀ := Fin.snoc_init_self j₀
    have hsingle_lhs : (∑' j : Fin (m + 1) → ℕ, term j) = term j₀ := by
      refine tsum_eq_single j₀ fun j hj ↦ ?_
      by_cases hall : ∀ r : Fin (m + 1), |yt r - ((j r : ℝ) + 1)| < 49 / 100
      · exfalso
        apply hj
        ext r
        exact lattice_index_unique_1D (by simp) (hall r) (hj₀ r)
      · push Not at hall
        rcases hall with ⟨r, hr⟩
        simp only [term]
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (unitBump1D_eq_zero_of_le_abs hr), mul_zero]
    have hsingle_outer :
        (∑' q : ℕ, separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y *
          unitBump1D (t - ((q : ℝ) + 1))) =
        separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q₀)) y *
          unitBump1D (t - ((q₀ : ℝ) + 1)) := by
      refine tsum_eq_single q₀ fun q hq ↦ ?_
      by_cases hqt : |t - ((q : ℝ) + 1)| < 49 / 100
      · exfalso
        apply hq
        have hq₀t : |t - ((q₀ : ℝ) + 1)| < 49 / 100 := by
          simpa [yt, q₀] using hj₀ (Fin.last m)
        exact lattice_index_unique_1D (by simp) hqt hq₀t
      · rw [unitBump1D_eq_zero_of_le_abs (not_lt.mp hqt), mul_zero]
    have hsingle_inner :
        separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q₀)) y =
          B (Fin.snoc j'₀ q₀) * ∏ r : Fin m, unitBump1D (y r - ((j'₀ r : ℝ) + 1)) := by
      rw [separableBumpTrain]
      refine tsum_eq_single j'₀ fun j' hj' ↦ ?_
      by_cases hall : ∀ r : Fin m, |y r - ((j' r : ℝ) + 1)| < 49 / 100
      · exfalso
        apply hj'
        ext r
        have hj'₀r : |y r - ((j'₀ r : ℝ) + 1)| < 49 / 100 := by
          simpa [yt, j'₀, Fin.init] using hj₀ r.castSucc
        exact lattice_index_unique_1D (by simp) (hall r) hj'₀r
      · push Not at hall
        rcases hall with ⟨r, hr⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (unitBump1D_eq_zero_of_le_abs hr), mul_zero]
    rw [hsingle_lhs, hsingle_outer, hsingle_inner, ← hfactor j'₀ q₀, hj₀_eq]
  · have hlhs_zero : ∀ j : Fin (m + 1) → ℕ, term j = 0 := fun j ↦ by
      by_cases hall : ∀ r : Fin (m + 1), |yt r - ((j r : ℝ) + 1)| < 49 / 100
      · exfalso; exact hex ⟨j, hall⟩
      · push Not at hall
        rcases hall with ⟨r, hr⟩
        simp only [term]
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (unitBump1D_eq_zero_of_le_abs hr), mul_zero]
    have hrhs_zero : ∀ q : ℕ,
        separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y *
          unitBump1D (t - ((q : ℝ) + 1)) = 0 := fun q ↦ by
      by_cases hqt : |t - ((q : ℝ) + 1)| < 49 / 100
      · have hinner_zero : ∀ j' : Fin m → ℕ,
            B (Fin.snoc j' q) * ∏ r : Fin m, unitBump1D (y r - ((j' r : ℝ) + 1)) = 0 := fun j' ↦ by
          by_cases hall : ∀ r : Fin m, |y r - ((j' r : ℝ) + 1)| < 49 / 100
          · exfalso
            refine hex ⟨Fin.snoc j' q, ?_⟩
            intro r
            refine Fin.lastCases ?_ (fun i ↦ ?_) r
            · simpa [yt] using hqt
            · simpa [yt] using hall i
          · push Not at hall
            rcases hall with ⟨r, hr⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ r) (unitBump1D_eq_zero_of_le_abs hr), mul_zero]
        rw [separableBumpTrain]
        simp_rw [hinner_zero, tsum_zero, zero_mul]
      · rw [unitBump1D_eq_zero_of_le_abs (not_lt.mp hqt), mul_zero]
    simp_rw [hlhs_zero, hrhs_zero, tsum_zero]

private theorem hasIteratedSeriesSum_mul_const_real :
    ∀ {m : ℕ} {f : (Fin m → ℕ) → ℝ} {r : ℝ} (w : ℝ),
      HasIteratedSeriesSum f (r : EReal) →
      HasIteratedSeriesSum (fun k ↦ f k * w) ((r * w : ℝ) : EReal)
  | 0, f, r, w, hf => by
    rw [hasIteratedSeriesSum_zero_iff, EReal.coe_eq_coe_iff] at hf ⊢
    rw [hf]
  | m + 1, f, r, w, hf => by
    rw [hasIteratedSeriesSum_succ_iff] at hf ⊢
    rcases hf with ⟨c, hc, hcr⟩
    rw [hasExtendedSeqSum_coe_iff] at hcr
    refine ⟨fun j₀ ↦ c j₀ * w, fun j₀ ↦ hasIteratedSeriesSum_mul_const_real w (hc j₀), ?_⟩
    rw [hasExtendedSeqSum_coe_iff]
    simpa only [smul_eq_mul, mul_comm w] using hcr.const_smul w

private theorem cons_comp_rev_eq_snoc {m : ℕ} (q : ℕ) (k' : Fin m → ℕ) :
    (Fin.cons q k' ∘ Fin.rev : Fin (m + 1) → ℕ) = Fin.snoc (k' ∘ Fin.rev) q := by
  ext r
  refine Fin.lastCases ?_ (fun i ↦ ?_) r
  · simp
  · simp [Fin.rev_castSucc]

private theorem hasIteratedImproperIntegralIci_separableBumpTrain :
    ∀ {m : ℕ} (B : (Fin m → ℕ) → ℝ) (s : EReal),
      HasIteratedSeriesSum (fun k : Fin m → ℕ ↦ B (k ∘ Fin.rev)) s →
      HasIteratedImproperIntegralIci (separableBumpTrain B) s
  | 0, B, s, hB => by
    rw [hasIteratedSeriesSum_zero_iff] at hB
    rw [hasIteratedImproperIntegralIci_zero_iff, separableBumpTrain_zero, hB]
    have heq : (Fin.elim0 ∘ Fin.rev : Fin 0 → ℕ) = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [heq]
  | m + 1, B, s, hB => by
    rw [hasIteratedSeriesSum_succ_iff] at hB
    rcases hB with ⟨c, hc, hcs⟩
    rw [hasIteratedImproperIntegralIci_succ_iff]
    refine ⟨bumpTrain1D c, fun t _ ↦ ?_, hasImproperIntegralIci_bumpTrain1D hcs⟩
    by_cases hex : ∃ q₀ : ℕ, |t - ((q₀ : ℝ) + 1)| < 49 / 100
    · rcases hex with ⟨q₀, hq₀⟩
      have hfun : (fun y : Fin m → ℝ ↦ separableBumpTrain B (Fin.snoc y t)) =
          separableBumpTrain
            (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q₀) * unitBump1D (t - ((q₀ : ℝ) + 1))) := by
        ext y
        rw [separableBumpTrain_succ, bumpTrain1D]
        have hsingle : (∑' q : ℕ,
            separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y *
              unitBump1D (t - ((q : ℝ) + 1))) =
            separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q₀)) y *
              unitBump1D (t - ((q₀ : ℝ) + 1)) := by
          refine tsum_eq_single q₀ fun q hq ↦ ?_
          by_cases hqt : |t - ((q : ℝ) + 1)| < 49 / 100
          · exfalso; exact hq (lattice_index_unique_1D (by simp) hqt hq₀)
          · rw [unitBump1D_eq_zero_of_le_abs (not_lt.mp hqt), mul_zero]
        rw [hsingle, separableBumpTrain, separableBumpTrain, ← tsum_mul_right]
        refine tsum_congr fun j' ↦ ?_
        ring
      have hct : bumpTrain1D c t = c q₀ * unitBump1D (t - ((q₀ : ℝ) + 1)) := by
        rw [bumpTrain1D]
        refine tsum_eq_single q₀ fun q hq ↦ ?_
        by_cases hqt : |t - ((q : ℝ) + 1)| < 49 / 100
        · exfalso; exact hq (lattice_index_unique_1D (by simp) hqt hq₀)
        · rw [unitBump1D_eq_zero_of_le_abs (not_lt.mp hqt), mul_zero]
      rw [hfun, hct]
      apply hasIteratedImproperIntegralIci_separableBumpTrain
      have hcq₀ : HasIteratedSeriesSum
          (fun k' : Fin m → ℕ ↦ B (Fin.snoc (k' ∘ Fin.rev) q₀)) (c q₀ : EReal) := by
        simpa only [cons_comp_rev_eq_snoc] using hc q₀
      exact hasIteratedSeriesSum_mul_const_real (unitBump1D (t - ((q₀ : ℝ) + 1))) hcq₀
    · have hfun : (fun y : Fin m → ℝ ↦ separableBumpTrain B (Fin.snoc y t)) =
          separableBumpTrain (fun _ : Fin m → ℕ ↦ (0 : ℝ)) := by
        ext y
        rw [separableBumpTrain_succ, bumpTrain1D]
        have hz1 : ∀ q : ℕ,
            separableBumpTrain (fun j' : Fin m → ℕ ↦ B (Fin.snoc j' q)) y *
              unitBump1D (t - ((q : ℝ) + 1)) = 0 := fun q ↦ by
          have hge : 49 / 100 ≤ |t - ((q : ℝ) + 1)| :=
            not_lt.mp fun hlt ↦ hex ⟨q, hlt⟩
          rw [unitBump1D_eq_zero_of_le_abs hge, mul_zero]
        rw [separableBumpTrain]
        simp_rw [hz1, zero_mul, tsum_zero]
      have hct : bumpTrain1D c t = 0 := by
        rw [bumpTrain1D]
        have hz2 : ∀ q : ℕ, c q * unitBump1D (t - ((q : ℝ) + 1)) = 0 := fun q ↦ by
          have hge : 49 / 100 ≤ |t - ((q : ℝ) + 1)| :=
            not_lt.mp fun hlt ↦ hex ⟨q, hlt⟩
          rw [unitBump1D_eq_zero_of_le_abs hge, mul_zero]
        simp_rw [hz2, tsum_zero]
      rw [hfun, hct]
      exact hasIteratedImproperIntegralIci_separableBumpTrain _ _ hasIteratedSeriesSum_zero_const

/-- If the permuted multiple series `k ↦ b (fun i ↦ k (Fin.rev (σ.symm i)))` has `n`-fold iterated
sum `s : EReal`, then `gridBumpSeries b` has permuted iterated improper integral `s` on
`positiveOrthant n` in coordinate order `σ`. -/
theorem hasIteratedImproperIntegral_gridBumpSeries {n : ℕ}
    (b : (Fin n → ℕ) → ℝ) (σ : Equiv.Perm (Fin n)) (s : EReal)
    (hb : HasIteratedSeriesSum (fun k : Fin n → ℕ ↦ b (fun i ↦ k (Fin.rev (σ.symm i)))) s) :
    HasIteratedImproperIntegral (gridBumpSeries b) σ s := by
  rw [hasIteratedImproperIntegral_def]
  let B : (Fin n → ℕ) → ℝ := fun j ↦ b (j ∘ σ.symm)
  have heq : (fun y : Fin n → ℝ ↦ gridBumpSeries b (WithLp.toLp 2 (y ∘ σ.symm))) =
      separableBumpTrain B := by
    ext y
    rw [gridBumpSeries_def, separableBumpTrain]
    let e : (Fin n → ℕ) ≃ (Fin n → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) σ
    rw [← e.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hej : e j = j ∘ σ.symm := rfl
    have hprod : unitIntegralBump n (WithLp.toLp 2 (y ∘ σ.symm) - latticeCenter (e j)) =
        ∏ r : Fin n, unitBump1D (y r - ((j r : ℝ) + 1)) := by
      rw [unitIntegralBump_def, hej]
      exact Equiv.prod_comp σ.symm fun r : Fin n ↦ unitBump1D (y r - ((j r : ℝ) + 1))
    rw [hprod, hej]
  rw [heq]
  exact hasIteratedImproperIntegralIci_separableBumpTrain B s hb

/-! ### 3. Non-differentiability counterexample for the unsmoothed radial formula -/

/-- Unsmoothed radial Euclidean-norm bump formula `A * exp(-1 / (49/100 - ‖x‖)^2)` for
`‖x‖ < 49/100` and `0` otherwise. -/
def paperRawBump (n : ℕ) (A : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ < 49 / 100 then A * Real.exp (-1 / (49 / 100 - ‖x‖) ^ 2) else 0

/-- Unfolding lemma for `paperRawBump`. -/
theorem paperRawBump_def (n : ℕ) (A : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    paperRawBump n A x =
      if ‖x‖ < 49 / 100 then A * Real.exp (-1 / (49 / 100 - ‖x‖) ^ 2) else 0 := by rfl

/-- For `n ≥ 1` and `A > 0`, `paperRawBump n A` is not differentiable at `0 : EuclideanSpace ℝ
(Fin n)` because `t ↦ ‖t • e₀‖ = |t|` introduces a cusp with nonzero one-sided derivative at `0`. -/
theorem not_differentiableAt_paperRawBump {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ¬ DifferentiableAt ℝ (paperRawBump n A) 0 := by
  intro hdiff
  let i₀ : Fin n := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • e₀
  have hγ : DifferentiableAt ℝ γ 0 := differentiableAt_id.smul_const e₀
  let h : ℝ → ℝ := fun t ↦ paperRawBump n A (γ t)
  have hcomp : DifferentiableAt ℝ h 0 := by
    have h0 : γ 0 = 0 := zero_smul ℝ e₀
    exact (h0 ▸ hdiff).comp 0 hγ
  have hd : HasDerivAt h (deriv h 0) 0 := hcomp.hasDerivAt
  set d : ℝ := deriv h 0
  have heven : ∀ t : ℝ, h (-t) = h t := fun t ↦ by
    have hnrm : ‖γ (-t)‖ = ‖γ t‖ := by simp [γ, norm_smul]
    simp only [h, paperRawBump_def, hnrm]
  have hd_neg : HasDerivAt h (-d) 0 := by
    have h0 : HasDerivAt h d (-0) := by simpa only [neg_zero] using hd
    have h1 := h0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa only [Function.comp_def, mul_neg_one, heven] using h1
  have hd_zero : d = 0 := by
    have heq := hd.unique hd_neg
    linarith
  let r : ℝ := 49 / 100
  have hr_pos : 0 < r := by norm_num [r]
  let u : ℝ → ℝ := fun t ↦ A * Real.exp (-1 / (r - t) ^ 2)
  have hu_deriv : HasDerivAt u (A * (Real.exp (-1 / r ^ 2) * (-2 / r ^ 3))) 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ r - t) (0 - 1) 0 :=
      (hasDerivAt_const (0 : ℝ) r).sub (hasDerivAt_id (0 : ℝ))
    have hpow : HasDerivAt (fun t : ℝ ↦ (r - t) ^ 2) ((2 : ℕ) * (r - 0) ^ (2 - 1) * (0 - 1)) 0 :=
      hsub.pow 2
    have hdiv : HasDerivAt (fun t : ℝ ↦ -1 / (r - t) ^ 2) (-2 / r ^ 3) 0 := by
      have hinv := (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div hpow (by simp [hr_pos.ne'])
      convert hinv using 1
      field_simp [hr_pos.ne']
      ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-1 / (r - t) ^ 2))
        (Real.exp (-1 / (r - 0) ^ 2) * (-2 / r ^ 3)) 0 := hdiv.exp
    have hmul := hexp.const_mul A
    simpa only [sub_zero] using hmul
  have hwithin_u : HasDerivWithinAt h
      (A * (Real.exp (-1 / r ^ 2) * (-2 / r ^ 3))) (Set.Ici 0) 0 := by
    refine hu_deriv.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (by simp [h, u, γ, r, paperRawBump_def, show (0 : ℝ) < 49 / 100 by norm_num])
    have hmem : Set.Ico (0 : ℝ) r ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds hr_pos)
    filter_upwards [hmem] with t ht
    have hnorm : ‖γ t‖ = t := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    simp only [h, paperRawBump_def, hnorm, u, r, ite_eq_left ht.2]
  have heq_right : d = A * (Real.exp (-1 / r ^ 2) * (-2 / r ^ 3)) :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hwithin_u
  have hneg_r : -2 / r ^ 3 < 0 := div_neg_of_neg_of_pos (by norm_num) (pow_pos hr_pos 3)
  have hneg_val : A * (Real.exp (-1 / r ^ 2) * (-2 / r ^ 3)) < 0 :=
    mul_neg_of_pos_of_neg hA (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg_r)
  linarith

/-- For `n ≥ 1` and `A > 0`, `paperRawBump n A` is opaque to `C^∞` smoothness: it is not `ContDiff ℝ
(⊤ : ℕ∞)`. -/
theorem not_contDiff_paperRawBump {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A) :
    ¬ ContDiff ℝ (⊤ : ℕ∞) (paperRawBump n A) := fun hsmooth ↦
  not_differentiableAt_paperRawBump hn hA
    (hsmooth.differentiable (by simp)).differentiableAt

end Papers.arxiv_1111_1384

end
