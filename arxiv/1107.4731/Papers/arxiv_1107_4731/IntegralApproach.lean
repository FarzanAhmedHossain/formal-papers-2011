module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Nevo,
   "A New Formula for the Natural Logarithm of a Natural Number",
   arXiv:1107.4731 (v1), https://arxiv.org/abs/1107.4731.
   Original paper copyright (c) 2011 Shahar Nevo, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1107_4731.BlockSeries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral Deduction of Block-Harmonic Logarithm Series and the Pi Formula

This module formalizes Section 3 ("The integral approach") of Shahar Nevo,
*"A New Formula for the Natural Logarithm of a Natural Number"*, `arXiv:1107.4731v1`.

For an integer `T ≥ 2` and `x ∈ [0, 1)`, we express `log (1 + x + ⋯ + x^{T-1})` as
`log ((1 - x^T) / (1 - x))`, rewrite `log (1 - x^T) - log (1 - x)` as a definite integral over
`0..x`, decompose the rational integrand into the weighted sum
`∑_{j=1}^{T-1} j * (u^j - u^{j-1}) / (u^T - 1)`, and pass to the left-hand limit `x → 1⁻` to obtain
`log T`. Expanding each integral `∫ u in 0..x, (u^j - u^{j-1}) / (u^T - 1)` into a non-negative
power series that extends continuously to `[0, 1]` by the Weierstrass M-test evaluates the `0..1`
integrals as the adjacent-difference block-harmonic series `S_T(0, …, 1, -1, …, 0)` and recovers
the zero-sum-numerator series formula for `log T` by telescoping summation. Specializing `T = 3`
and `j = 1` and evaluating `∫_0^1 (u - 1) / (u^3 - 1) du` via its `arctan` antiderivative yields
the block-harmonic series formula for `π`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1107_4731`.

* `log_geom_sum_eq_log_div`: `log (∑_{j=0}^{T-1} x^j) = log ((1 - x^T) / (1 - x))` on `[0, 1)`
  for `1 ≤ T`.
* `log_one_sub_pow_sub_log_eq_integral`: integral representation of
  `log (1 - x^T) - log (1 - x)` on `[0, 1)` for `1 ≤ T`.
* `log_geom_sum_eq_weighted_integral` and `tendsto_weighted_integral_log_nat`: weighted-integral
  decomposition of `log (∑_{j=0}^{T-1} x^j)` on `[0, 1)` and its left-hand limit `log T` as
  `x → 1⁻` for `2 ≤ T`.
* `intervalIntegrable_pow_sub_div_pow_sub_one`: integrability of
  `u ↦ (u^j - u^{j-1}) / (u^T - 1)` on `0..1` for `2 ≤ T` and `1 ≤ j ≤ T - 1`.
* `hasSum_integral_pow_sub_div_pow_sub_one_of_lt_one` and `continuousOn_tsum_pow_div_sub`:
  power-series `HasSum` identity on `[0, 1)` and continuity of the resulting series on `[0, 1]`.
* `hasSum_integral_pow_sub_div_pow_sub_one`, `integral_pow_sub_div_pow_sub_one_eq_tsum`, and
  `integral_pow_sub_div_pow_sub_one_eq_harmonicBlockSeries`: evaluation of
  `∫_0^1 (u^j - u^{j-1}) / (u^T - 1) du` as an adjacent-difference harmonic series and as
  `harmonicBlockSeries T (adjacentDiffVec ℝ T ⟨j - 1, _⟩)`.
* `log_nat_eq_sum_weighted_integral`, `log_nat_eq_sum_weighted_adjacentDiff_tsum`,
  `sum_weighted_adjacentDiff_tsum_eq_tsum`, and `log_nat_eq_tsum_via_integral`: integral and
  weighted adjacent-difference series representations of `log T` and telescoping recovery of the
  block-harmonic series for `log T`.
* `integral_sub_one_div_cube_sub_one_eq_tsum`,
  `integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries`,
  `hasDerivAt_two_div_sqrt_three_mul_arctan`, `hasDerivAt_sub_one_div_cube_sub_one`, and
  `arctan_diff_eq_harmonicBlockSeries_three`: specialization at `T = 3, j = 1` and explicit
  `arctan` antiderivative evaluation.
* `pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries`, `hasSum_pi_mod_three`, and
  `pi_eq_three_mul_sqrt_three_mul_tsum`: series representations of `π` via `S_3(1, -1, 0)`.

## Source correspondence

* Section 3, equation `(6)` (`arXiv:1107.4731v1`, lines 223–237): `log_geom_sum_eq_log_div`,
  `log_one_sub_pow_sub_log_eq_integral`, `log_geom_sum_eq_weighted_integral`, and
  `tendsto_weighted_integral_log_nat`.
* Section 3, equation `(7)`, continuity on `[0, 1]`, and deduction of equation `(3)`
  (`arXiv:1107.4731v1`, lines 239–265): `intervalIntegrable_pow_sub_div_pow_sub_one`,
  `hasSum_integral_pow_sub_div_pow_sub_one_of_lt_one`, `continuousOn_tsum_pow_div_sub`,
  `hasSum_integral_pow_sub_div_pow_sub_one`, `integral_pow_sub_div_pow_sub_one_eq_tsum`,
  `integral_pow_sub_div_pow_sub_one_eq_harmonicBlockSeries`, `log_nat_eq_sum_weighted_integral`,
  `log_nat_eq_sum_weighted_adjacentDiff_tsum`, `sum_weighted_adjacentDiff_tsum_eq_tsum`, and
  `log_nat_eq_tsum_via_integral`.
* Section 3, equation `(8)`, antiderivative, and `π` series (`arXiv:1107.4731v1`, lines 267–280):
  `integral_sub_one_div_cube_sub_one_eq_tsum`,
  `integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries`,
  `hasDerivAt_two_div_sqrt_three_mul_arctan`, `hasDerivAt_sub_one_div_cube_sub_one`,
  `arctan_diff_eq_harmonicBlockSeries_three`, `pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries`,
  `hasSum_pi_mod_three`, and `pi_eq_three_mul_sqrt_three_mul_tsum`.
-/

public section

namespace Papers.arxiv_1107_4731

/-! ### Weighted integral chain for `log T` -/

private lemma geom_sum_eq_one_sub_div {T : ℕ} (hT : 1 ≤ T) {u : ℝ} (hu : u ≠ 1) :
    (∑ j ∈ Finset.range T, u ^ j) = (1 - u ^ T) / (1 - u) := by
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  induction T, hT using Nat.le_induction with
  | base =>
    simp [div_self h1u]
  | succ m _ ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- For `1 ≤ T` and `x ∈ [0, 1)`, `log (∑_{j=0}^{T-1} x^j)` equals `log ((1 - x^T) / (1 - x))`. -/
theorem log_geom_sum_eq_log_div {T : ℕ} (hT : 1 ≤ T) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Real.log (∑ j ∈ Finset.range T, x ^ j) = Real.log ((1 - x ^ T) / (1 - x)) := by
  rw [geom_sum_eq_one_sub_div hT (ne_of_lt hx.2)]

/-- For `1 ≤ T` and `x ∈ [0, 1)`, `log (1 - x^T) - log (1 - x)` equals the definite integral
`∫ u in 0..x, (T * u^{T-1} / (u^T - 1) + 1 / (1 - u))`. -/
theorem log_one_sub_pow_sub_log_eq_integral {T : ℕ} (hT : 1 ≤ T) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Real.log (1 - x ^ T) - Real.log (1 - x) =
      ∫ u in (0 : ℝ)..x, ((T : ℝ) * u ^ (T - 1) / (u ^ T - 1) + 1 / (1 - u)) := by
  let F : ℝ → ℝ := fun u ↦ Real.log (1 - u ^ T) - Real.log (1 - u)
  let f : ℝ → ℝ := fun u ↦ (T : ℝ) * u ^ (T - 1) / (u ^ T - 1) + 1 / (1 - u)
  have hT_ne : T ≠ 0 := Nat.one_le_iff_ne_zero.mp hT
  have hF0 : F 0 = 0 := by
    simp [F, zero_pow hT_ne]
  have huIcc : Set.uIcc (0 : ℝ) x = Set.Icc 0 x := Set.uIcc_of_le hx.1
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F (f u) u := by
    intro u hu
    rw [huIcc] at hu
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 hx.2
    have huT_lt1 : u ^ T < 1 := pow_lt_one₀ hu.1 hu_lt1 hT_ne
    have h1u : 1 - u ≠ 0 := by linarith
    have h1uT : 1 - u ^ T ≠ 0 := by linarith
    have huT1 : u ^ T - 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ T) (-((T : ℝ) * u ^ (T - 1))) u := by
      simpa using (hasDerivAt_pow T u).const_sub (1 : ℝ)
    have hd_log1 := (Real.hasDerivAt_log h1uT).comp u hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd_log2 := (Real.hasDerivAt_log h1u).comp u hd2
    have hdF : HasDerivAt F
        ((1 - u ^ T)⁻¹ * -((T : ℝ) * u ^ (T - 1)) - (1 - u)⁻¹ * (-1)) u :=
      hd_log1.sub hd_log2
    refine hdF.congr_deriv ?_
    dsimp only [f]
    field_simp
    ring
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) x) := by
    rw [huIcc]
    refine ContinuousOn.add ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_pow (T - 1))).div
        ((continuousOn_pow T).sub continuousOn_const) fun u hu ↦ ?_
      have huT_lt1 : u ^ T < 1 := pow_lt_one₀ hu.1 (lt_of_le_of_lt hu.2 hx.2) hT_ne
      linarith
    · refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun u hu ↦ ?_
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 hx.2
      linarith
  have hint : IntervalIntegrable f MeasureTheory.volume 0 x := hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hF0, sub_zero]

private lemma sum_weighted_pow_sub_eq (m : ℕ) (u : ℝ) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ) * (u ^ j - u ^ (j - 1))) =
      ((m + 1 : ℕ) : ℝ) * u ^ m - ∑ i ∈ Finset.range (m + 1), u ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- For `2 ≤ T` and `x ∈ [0, 1)`, `log (∑_{j=0}^{T-1} x^j)` decomposes into the weighted sum of
integrals `∑_{j=1}^{T-1} j * ∫ u in 0..x, (u^j - u^{j-1}) / (u^T - 1)`. -/
theorem log_geom_sum_eq_weighted_integral {T : ℕ} (hT : 2 ≤ T) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Real.log (∑ j ∈ Finset.range T, x ^ j) =
      ∑ j ∈ Finset.Icc 1 (T - 1),
        (j : ℝ) * ∫ u in (0 : ℝ)..x, (u ^ j - u ^ (j - 1)) / (u ^ T - 1) := by
  have hT1 : 1 ≤ T := Nat.one_le_of_lt hT
  have hT_ne : T ≠ 0 := Nat.one_le_iff_ne_zero.mp hT1
  have hx1 : x < 1 := hx.2
  have hxT_lt1 : x ^ T < 1 := pow_lt_one₀ hx.1 hx1 hT_ne
  rw [log_geom_sum_eq_log_div hT1 hx, Real.log_div (by linarith) (by linarith),
    log_one_sub_pow_sub_log_eq_integral hT1 hx]
  have huIcc : Set.uIcc (0 : ℝ) x = Set.Icc 0 x := Set.uIcc_of_le hx.1
  have hcongr : ∫ u in (0 : ℝ)..x, ((T : ℝ) * u ^ (T - 1) / (u ^ T - 1) + 1 / (1 - u)) =
      ∫ u in (0 : ℝ)..x,
        ∑ j ∈ Finset.Icc 1 (T - 1), (j : ℝ) * ((u ^ j - u ^ (j - 1)) / (u ^ T - 1)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [huIcc] at hu
    have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 hx.2
    have huT_lt1 : u ^ T < 1 := pow_lt_one₀ hu.1 hu_lt1 hT_ne
    have h1u : 1 - u ≠ 0 := by linarith
    have huT1 : u ^ T - 1 ≠ 0 := by linarith
    have hsum_num := sum_weighted_pow_sub_eq (T - 1) u
    have hm1 : T - 1 + 1 = T := Nat.sub_add_cancel hT1
    rw [hm1] at hsum_num
    have hgeom := geom_sum_eq_one_sub_div hT1 (ne_of_lt hu_lt1)
    have hdiv_sum :
        (∑ j ∈ Finset.Icc 1 (T - 1), (j : ℝ) * ((u ^ j - u ^ (j - 1)) / (u ^ T - 1))) =
          (∑ j ∈ Finset.Icc 1 (T - 1), (j : ℝ) * (u ^ j - u ^ (j - 1))) / (u ^ T - 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiv_sum, hsum_num, hgeom]
    field_simp
    ring
  rw [hcongr]
  have hint : ∀ j ∈ Finset.Icc 1 (T - 1),
      IntervalIntegrable (fun u : ℝ ↦ (j : ℝ) * ((u ^ j - u ^ (j - 1)) / (u ^ T - 1)))
        MeasureTheory.volume 0 x := by
    intro j _
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    refine continuousOn_const.mul (((continuousOn_pow j).sub (continuousOn_pow (j - 1))).div
      ((continuousOn_pow T).sub continuousOn_const) fun u hu ↦ ?_)
    have huT_lt1 : u ^ T < 1 := pow_lt_one₀ hu.1 (lt_of_le_of_lt hu.2 hx.2) hT_ne
    linarith
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact intervalIntegral.integral_const_mul (j : ℝ) _

/-- As `x → 1⁻`, the weighted integral sum
`∑_{j=1}^{T-1} j * ∫ u in 0..x, (u^j - u^{j-1}) / (u^T - 1)` converges to `Real.log T` (`2 ≤ T`). -/
theorem tendsto_weighted_integral_log_nat {T : ℕ} (hT : 2 ≤ T) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ∑ j ∈ Finset.Icc 1 (T - 1),
          (j : ℝ) * ∫ u in (0 : ℝ)..x, (u ^ j - u ^ (j - 1)) / (u ^ T - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log T)) := by
  have hval1 : (∑ j ∈ Finset.range T, (1 : ℝ) ^ j) = (T : ℝ) := by simp
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcont_poly : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range T, x ^ j) :=
    continuous_finsetSum _ fun j _ ↦ continuous_pow j
  have hcont_at : ContinuousAt (fun x : ℝ ↦ Real.log (∑ j ∈ Finset.range T, x ^ j)) 1 := by
    refine (Real.continuousAt_log ?_).comp hcont_poly.continuousAt
    rw [hval1]
    exact hT_ne
  have htendsto_log :
      Filter.Tendsto (fun x : ℝ ↦ Real.log (∑ j ∈ Finset.range T, x ^ j))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Real.log T)) := by
    have ht := hcont_at.tendsto
    rw [hval1] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have hmem : Set.Ico (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  refine htendsto_log.congr' ?_
  filter_upwards [hmem] with x hx
  exact log_geom_sum_eq_weighted_integral hT hx

/-! ### Power-series expansion, continuity on `[0, 1]`, and evaluation of the `0..1` integrals -/

private lemma pow_sub_div_pow_sub_one_eq_div_geom_sum {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    {u : ℝ} (hu : u ≠ 1) :
    (u ^ j - u ^ (j - 1)) / (u ^ T - 1) = u ^ (j - 1) / ∑ i ∈ Finset.range T, u ^ i := by
  have hT1 : 1 ≤ T := Nat.one_le_of_lt hT
  have hgeom := geom_sum_eq_one_sub_div hT1 hu
  have hj_eq : u ^ j = u ^ (j - 1) * u := by
    conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
  have : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  by_cases h0 : u ^ T - 1 = 0
  · have hzero_sum : (∑ i ∈ Finset.range T, u ^ i) = 0 := by
      rw [hgeom]
      have h1 : 1 - u ^ T = 0 := by linarith
      rw [h1, zero_div]
    rw [h0, hzero_sum, div_zero, div_zero]
  · have h1uT : 1 - u ^ T ≠ 0 := fun hc ↦ h0 (by linarith)
    rw [hj_eq, hgeom]
    field_simp
    ring

private lemma pow_sub_div_pow_sub_one_bounds {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    (hjT : j ≤ T - 1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (u ^ j - u ^ (j - 1)) / (u ^ T - 1) ∧ (u ^ j - u ^ (j - 1)) / (u ^ T - 1) ≤ 1 := by
  by_cases hu1 : u = 1
  · subst hu1
    simp
  · rw [pow_sub_div_pow_sub_one_eq_div_geom_sum hT hj1 hu1]
    have hsum_pos : 0 < ∑ i ∈ Finset.range T, u ^ i := by
      have h0_mem : (0 : ℕ) ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have hnonneg : ∀ i ∈ Finset.range T, 0 ≤ u ^ i := fun i _ ↦ pow_nonneg hu.1 i
      have hle := Finset.single_le_sum hnonneg h0_mem
      linarith [pow_zero u]
    have hnum_nonneg : 0 ≤ u ^ (j - 1) := pow_nonneg hu.1 (j - 1)
    have hnum_le : u ^ (j - 1) ≤ ∑ i ∈ Finset.range T, u ^ i := by
      have hj_mem : j - 1 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      exact Finset.single_le_sum (fun i _ ↦ pow_nonneg hu.1 i) hj_mem
    exact ⟨div_nonneg hnum_nonneg hsum_pos.le, (div_le_one hsum_pos).mpr hnum_le⟩

/-- For `2 ≤ T` and `1 ≤ j ≤ T - 1`, the rational function `u ↦ (u^j - u^{j-1}) / (u^T - 1)` is
interval-integrable over `0..1`. -/
theorem intervalIntegrable_pow_sub_div_pow_sub_one {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    (hjT : j ≤ T - 1) :
    IntervalIntegrable (fun u : ℝ ↦ (u ^ j - u ^ (j - 1)) / (u ^ T - 1))
      MeasureTheory.volume 0 1 := by
  have hmeas : Measurable (fun u : ℝ ↦ (u ^ j - u ^ (j - 1)) / (u ^ T - 1)) :=
    ((measurable_id.pow_const j).sub (measurable_id.pow_const (j - 1))).div
      ((measurable_id.pow_const T).sub measurable_const)
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le zero_le_one]
  refine Filter.eventually_of_mem (MeasureTheory.ae_restrict_mem measurableSet_Ioc) fun u hu ↦ ?_
  have hb := pow_sub_div_pow_sub_one_bounds hT hj1 hjT ⟨hu.1.le, hu.2⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-- For `2 ≤ T`, `1 ≤ j ≤ T - 1`, and `x ∈ [0, 1)`, the series with `k`-th term
`x^{k T + j} / (k T + j) - x^{k T + j + 1} / (k T + j + 1)` has sum
`∫ u in 0..x, (u^j - u^{j-1}) / (u^T - 1)`. -/
theorem hasSum_integral_pow_sub_div_pow_sub_one_of_lt_one {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    (hjT : j ≤ T - 1) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    HasSum
      (fun k : ℕ ↦
        x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
          x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ))
      (∫ u in (0 : ℝ)..x, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)) := by
  have hnonneg : ∀ k : ℕ,
      0 ≤ x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
        x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ) := by
    intro k
    rw [sub_nonneg]
    set m := k * T + j
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : x ^ (m + 1) ≤ x ^ m :=
      pow_le_pow_of_le_one hx.1 hx.2.le (Nat.le_succ m)
    calc
      x ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ x ^ m / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hpow_le hm1_pos.le
      _ ≤ x ^ m / (m : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg hx.1 m) hm_pos (by exact_mod_cast Nat.le_succ m)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hterm_int : ∀ k : ℕ,
      x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
          x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ) =
        ∫ u in (0 : ℝ)..x, (u ^ (k * T + (j - 1)) - u ^ (k * T + j)) := by
    intro k
    have hj_add : k * T + (j - 1) + 1 = k * T + j := by omega
    have h1 : ∫ u in (0 : ℝ)..x, u ^ (k * T + (j - 1)) =
        x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) := by
      rw [integral_pow, hj_add, zero_pow (by omega), sub_zero]
      push_cast [← hj_add]
      rfl
    have h2 : ∫ u in (0 : ℝ)..x, u ^ (k * T + j) =
        x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ) := by
      rw [integral_pow, zero_pow (by omega), sub_zero]
      push_cast
      rfl
    rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 x)
      ((continuous_pow _).intervalIntegrable 0 x), h1, h2]
  let g : ℝ → ℝ := fun u ↦ (u ^ j - u ^ (j - 1)) / (u ^ T - 1)
  have huIcc : Set.uIcc (0 : ℝ) x = Set.Icc 0 x := Set.uIcc_of_le hx.1
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 x :=
    (intervalIntegrable_pow_sub_div_pow_sub_one hT hj1 hjT).mono_set
      (by rw [huIcc, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hx.2.le)
  have hpart_eq : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
          (x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
            x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ))) =
        (∫ u in (0 : ℝ)..x, g u) - ∫ u in (0 : ℝ)..x, g u * (u ^ T) ^ N := by
    intro N
    simp_rw [hterm_int]
    have hint_pow : ∀ k ∈ Finset.range N,
        IntervalIntegrable (fun u : ℝ ↦ u ^ (k * T + (j - 1)) - u ^ (k * T + j))
          MeasureTheory.volume 0 x :=
      fun k _ ↦ ((continuous_pow _).intervalIntegrable 0 x).sub
        ((continuous_pow _).intervalIntegrable 0 x)
    rw [← intervalIntegral.integral_finsetSum hint_pow]
    have hpt : ∀ u ∈ Set.uIcc (0 : ℝ) x,
        (∑ k ∈ Finset.range N, (u ^ (k * T + (j - 1)) - u ^ (k * T + j))) =
          g u - g u * (u ^ T) ^ N := by
      intro u hu
      rw [huIcc] at hu
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu.2 hx.2
      have huT_lt1 : u ^ T < 1 := pow_lt_one₀ hu.1 hu_lt1 (by omega)
      have huT1 : u ^ T - 1 ≠ 0 := by linarith
      clear hint_pow
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        have hexp1 : u ^ (N * T + (j - 1)) = u ^ (j - 1) * (u ^ T) ^ N := by
          rw [pow_add, Nat.mul_comm N T, pow_mul, mul_comm]
        have hexp2 : u ^ (N * T + j) = u ^ j * (u ^ T) ^ N := by
          rw [pow_add, Nat.mul_comm N T, pow_mul, mul_comm]
        rw [hexp1, hexp2, pow_succ (u ^ T) N]
        field_simp
        ring
    rw [intervalIntegral.integral_congr hpt]
    have hgpow_int : IntervalIntegrable (fun u ↦ g u * (u ^ T) ^ N) MeasureTheory.volume 0 x :=
      hg_int.mul_continuousOn ((continuous_pow T).pow N).continuousOn
    exact intervalIntegral.integral_sub hg_int hgpow_int
  simp_rw [hpart_eq]
  have hrem_nonneg : ∀ N : ℕ, 0 ≤ ∫ u in (0 : ℝ)..x, g u * (u ^ T) ^ N := by
    intro N
    refine intervalIntegral.integral_nonneg hx.1 fun u hu ↦ ?_
    have hb := pow_sub_div_pow_sub_one_bounds hT hj1 hjT ⟨hu.1, le_trans hu.2 hx.2.le⟩
    exact mul_nonneg hb.1 (pow_nonneg (pow_nonneg hu.1 T) N)
  have hrem_le : ∀ N : ℕ, (∫ u in (0 : ℝ)..x, g u * (u ^ T) ^ N) ≤ (x ^ T) ^ N := by
    intro N
    have hgpow_int : IntervalIntegrable (fun u ↦ g u * (u ^ T) ^ N) MeasureTheory.volume 0 x :=
      hg_int.mul_continuousOn ((continuous_pow T).pow N).continuousOn
    have hle_const : ∀ u ∈ Set.Icc (0 : ℝ) x, g u * (u ^ T) ^ N ≤ (x ^ T) ^ N := by
      intro u hu
      have hb := pow_sub_div_pow_sub_one_bounds hT hj1 hjT ⟨hu.1, le_trans hu.2 hx.2.le⟩
      have hpow_le : (u ^ T) ^ N ≤ (x ^ T) ^ N :=
        pow_le_pow_left₀ (pow_nonneg hu.1 T) (pow_le_pow_left₀ hu.1 hu.2 T) N
      calc
        g u * (u ^ T) ^ N ≤ 1 * (x ^ T) ^ N :=
          mul_le_mul hb.2 hpow_le (pow_nonneg (pow_nonneg hu.1 T) N) zero_le_one
        _ = (x ^ T) ^ N := one_mul _
    calc
      (∫ u in (0 : ℝ)..x, g u * (u ^ T) ^ N) ≤ ∫ _u in (0 : ℝ)..x, (x ^ T) ^ N :=
        intervalIntegral.integral_mono_on hx.1 hgpow_int intervalIntegrable_const hle_const
      _ = x * (x ^ T) ^ N := by simp
      _ ≤ 1 * (x ^ T) ^ N :=
        mul_le_mul_of_nonneg_right hx.2.le (pow_nonneg (pow_nonneg hx.1 T) N)
      _ = (x ^ T) ^ N := one_mul _
  have hxT_zero : Filter.Tendsto (fun N : ℕ ↦ (x ^ T) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hx.1 T)
      (pow_lt_one₀ hx.1 hx.2 (by omega))
  have hrem_zero :
      Filter.Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..x, g u * (u ^ T) ^ N) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxT_zero hrem_nonneg hrem_le
  simpa using (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..x, g u)).sub hrem_zero

private lemma summable_adjacent_inv_diff {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j) :
    Summable (fun k : ℕ ↦ 1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ)) := by
  have hmaj : Summable (fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := by
    have hnonneg : ∀ k : ℕ, 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
      fun _ ↦ by positivity
    refine ⟨1, (hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr ?_⟩
    have htele : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) =
          1 - 1 / ((N + 1 : ℕ) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((N + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
    simp_rw [htele]
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv' : Filter.Tendsto (fun N : ℕ ↦ 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hinv
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv'
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hmaj
  · rw [sub_nonneg]
    refine one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) ?_
    exact_mod_cast Nat.le_succ (k * T + j)
  · have hd1 : ((k + 1 : ℕ) : ℝ) ≤ ((k * T + j : ℕ) : ℝ) := by
      have hmul : k * 1 ≤ k * T := Nat.mul_le_mul_left k (Nat.one_le_of_lt hT)
      exact_mod_cast (by omega : k + 1 ≤ k * T + j)
    have hd2 : ((k + 2 : ℕ) : ℝ) ≤ ((k * T + j + 1 : ℕ) : ℝ) := by
      have hmul : k * 2 ≤ k * T := Nat.mul_le_mul_left k hT
      exact_mod_cast (by omega : k + 2 ≤ k * T + j + 1)
    have hp1 : (0 : ℝ) < ((k * T + j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < ((k * T + j + 1 : ℕ) : ℝ) := by positivity
    have hq1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hq2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hsub_eq :
        1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ) =
          1 / (((k * T + j : ℕ) : ℝ) * ((k * T + j + 1 : ℕ) : ℝ)) := by
      field_simp
      push_cast
      ring
    rw [hsub_eq]
    exact one_div_le_one_div_of_le (mul_pos hq1 hq2) (mul_le_mul hd1 hd2 hq2.le hp1.le)

/-- For `2 ≤ T` and `1 ≤ j`, the power series
`x ↦ ∑' k, (x^{k T + j} / (k T + j) - x^{k T + j + 1} / (k T + j + 1))` is continuous on
`[0, 1]`. -/
theorem continuousOn_tsum_pow_div_sub {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j) :
    ContinuousOn
      (fun x : ℝ ↦
        ∑' k : ℕ,
          (x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
            x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ)))
      (Set.Icc 0 1) := by
  refine continuousOn_tsum (fun k ↦ ?_) (summable_adjacent_inv_diff hT hj1) (fun k x hx ↦ ?_)
  · exact (((continuous_pow _).div_const _).sub ((continuous_pow _).div_const _)).continuousOn
  · set m := k * T + j
    have hm1 : 1 ≤ m := by omega
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    let g : ℝ → ℝ := fun t ↦ t ^ m / (m : ℝ) - t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    have hg0 : g 0 = 0 := by
      simp [g, zero_pow (by omega : m ≠ 0)]
    have hg1 : g 1 = 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      simp [g]
    have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ (fun t ht ↦ ?_)
      · exact (((continuous_pow m).div_const _).sub
          ((continuous_pow (m + 1)).div_const _)).continuousOn
      · exact (((differentiable_pow m).div_const _).sub
          ((differentiable_pow (m + 1)).div_const _)).differentiableOn
      · rw [interior_Icc] at ht
        have hd : HasDerivAt g (t ^ (m - 1) - t ^ m) t := by
          have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ m / (m : ℝ))
              (((m : ℝ) * t ^ (m - 1)) / (m : ℝ)) t := (hasDerivAt_pow m t).div_const (m : ℝ)
          have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
              ((((m + 1 : ℕ) : ℝ) * t ^ m) / ((m + 1 : ℕ) : ℝ)) t := by
            simpa using (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
          refine (hd1.sub hd2).congr_deriv ?_
          rw [mul_div_cancel_left₀ _ hm_ne, mul_div_cancel_left₀ _ hm1_ne]
        rw [hd.deriv, sub_nonneg]
        have ht_pow : t ^ m = t ^ (m - 1) * t := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
        rw [ht_pow]
        exact mul_le_of_le_one_right (pow_nonneg ht.1.le (m - 1)) ht.2.le
    have hgx_nonneg : 0 ≤ g x := hg0 ▸ hg_mono ⟨le_rfl, zero_le_one⟩ hx hx.1
    have hgx_le : g x ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) :=
      hg1 ▸ hg_mono hx ⟨zero_le_one, le_rfl⟩ hx.2
    change ‖g x‖ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg hgx_nonneg]
    exact hgx_le

/-- For `2 ≤ T` and `1 ≤ j ≤ T - 1`, `∫ u in 0..1, (u^j - u^{j-1}) / (u^T - 1)` equals the
infinite series `∑' k, (1 / (k T + j) - 1 / (k T + j + 1))`. -/
theorem integral_pow_sub_div_pow_sub_one_eq_tsum {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    (hjT : j ≤ T - 1) :
    (∫ u in (0 : ℝ)..1, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)) =
      ∑' k : ℕ, (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ)) := by
  let I_fn : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)
  let S_fn : ℝ → ℝ := fun x ↦
    ∑' k : ℕ,
      (x ^ (k * T + j) / ((k * T + j : ℕ) : ℝ) -
        x ^ (k * T + j + 1) / ((k * T + j + 1 : ℕ) : ℝ))
  have hI_cont : ContinuousOn I_fn (Set.Icc 0 1) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_pow_sub_div_pow_sub_one hT hj1 hjT) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le zero_le_one] at hprim
  have hS_cont : ContinuousOn S_fn (Set.Icc 0 1) := continuousOn_tsum_pow_div_sub hT hj1
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : Set.Ico (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self
  have hI_lim : Filter.Tendsto I_fn (nhdsWithin 1 (Set.Ico 0 1)) (nhds (I_fn 1)) :=
    (hI_cont 1 h1_mem).mono hsub
  have hS_lim : Filter.Tendsto S_fn (nhdsWithin 1 (Set.Ico 0 1)) (nhds (S_fn 1)) :=
    (hS_cont 1 h1_mem).mono hsub
  have heq : I_fn =ᶠ[nhdsWithin 1 (Set.Ico 0 1)] S_fn := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hasSum_integral_pow_sub_div_pow_sub_one_of_lt_one hT hj1 hjT hx).tsum_eq.symm
  have hne_bot : (nhdsWithin (1 : ℝ) (Set.Ico 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico zero_ne_one]; exact h1_mem)
  have h1_eq : I_fn 1 = S_fn 1 := tendsto_nhds_unique hI_lim (hS_lim.congr' heq.symm)
  simpa [I_fn, S_fn] using h1_eq

/-- For `2 ≤ T` and `1 ≤ j ≤ T - 1`, the adjacent-difference harmonic terms
`1 / (k T + j) - 1 / (k T + j + 1)` have sum `∫ u in 0..1, (u^j - u^{j-1}) / (u^T - 1)`. -/
theorem hasSum_integral_pow_sub_div_pow_sub_one {T j : ℕ} (hT : 2 ≤ T) (hj1 : 1 ≤ j)
    (hjT : j ≤ T - 1) :
    HasSum (fun k : ℕ ↦ 1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ))
      (∫ u in (0 : ℝ)..1, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)) := by
  rw [integral_pow_sub_div_pow_sub_one_eq_tsum hT hj1 hjT]
  exact (summable_adjacent_inv_diff hT hj1).hasSum

/-- For `2 ≤ T` and `1 ≤ j ≤ T - 1`, `∫ u in 0..1, (u^j - u^{j-1}) / (u^T - 1)` equals the
adjacent-difference block-harmonic series
`harmonicBlockSeries T (adjacentDiffVec ℝ T ⟨j - 1, _⟩)`. -/
theorem integral_pow_sub_div_pow_sub_one_eq_harmonicBlockSeries {T j : ℕ} (hT : 2 ≤ T)
    (hj1 : 1 ≤ j) (hjT : j ≤ T - 1) :
    (∫ u in (0 : ℝ)..1, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)) =
      harmonicBlockSeries T (adjacentDiffVec ℝ T ⟨j - 1, by omega⟩) := by
  rw [integral_pow_sub_div_pow_sub_one_eq_tsum hT hj1 hjT, harmonicBlockSeries_def]
  congr 1
  ext k
  rw [harmonicBlockTerm_adjacentDiffVec hT ⟨j - 1, by omega⟩ k]
  have hj_sub1 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  have hj_sub2 : k * T + (j - 1 + 2) = k * T + j + 1 := by omega
  dsimp only
  rw [hj_sub1, hj_sub2]

/-! ### Integral deduction of the block-harmonic series for `log T` -/

/-- For `2 ≤ T`, `Real.log T` equals the weighted sum of `0..1` integrals
`∑_{j=1}^{T-1} j * ∫ u in 0..1, (u^j - u^{j-1}) / (u^T - 1)`. -/
theorem log_nat_eq_sum_weighted_integral {T : ℕ} (hT : 2 ≤ T) :
    Real.log T =
      ∑ j ∈ Finset.Icc 1 (T - 1),
        (j : ℝ) * ∫ u in (0 : ℝ)..1, (u ^ j - u ^ (j - 1)) / (u ^ T - 1) := by
  let W : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Icc 1 (T - 1),
      (j : ℝ) * ∫ u in (0 : ℝ)..x, (u ^ j - u ^ (j - 1)) / (u ^ T - 1)
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := by
    refine continuousOn_finsetSum _ fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_pow_sub_div_pow_sub_one hT hj.1 hj.2) Set.left_mem_uIcc
    rw [Set.uIcc_of_le zero_le_one] at hprim
    exact continuousOn_const.mul hprim
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hW_lim1 : Filter.Tendsto W (nhdsWithin 1 (Set.Ico 0 1)) (nhds (W 1)) :=
    (hW_cont 1 h1_mem).mono Set.Ico_subset_Icc_self
  have hle_nhds : nhdsWithin (1 : ℝ) (Set.Ico 0 1) ≤ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    nhdsWithin_mono 1 Set.Ico_subset_Iio_self
  have hW_lim2 : Filter.Tendsto W (nhdsWithin 1 (Set.Ico 0 1)) (nhds (Real.log T)) :=
    (tendsto_weighted_integral_log_nat hT).mono_left hle_nhds
  have hne_bot : (nhdsWithin (1 : ℝ) (Set.Ico 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico zero_ne_one]; exact h1_mem)
  exact tendsto_nhds_unique hW_lim2 hW_lim1

/-- For `2 ≤ T`, `Real.log T` equals the weighted sum of adjacent-difference harmonic series
`∑_{j=1}^{T-1} j * ∑' k, (1 / (k T + j) - 1 / (k T + j + 1))`. -/
theorem log_nat_eq_sum_weighted_adjacentDiff_tsum {T : ℕ} (hT : 2 ≤ T) :
    Real.log T =
      ∑ j ∈ Finset.Icc 1 (T - 1),
        (j : ℝ) * ∑' k : ℕ, (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ)) := by
  rw [log_nat_eq_sum_weighted_integral hT]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [integral_pow_sub_div_pow_sub_one_eq_tsum hT hj.1 hj.2]

private lemma sum_weighted_adjacent_inv_diff_eq (T k m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m,
        (j : ℝ) * (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ))) =
      (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (k * T + j : ℕ)) -
        (m : ℝ) / (k * T + m + 1 : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    have h1 : (k * T + (m + 1) : ℕ) = k * T + m + 1 := by omega
    rw [h1]
    push_cast
    ring

/-- Telescoping evaluation of the weighted sum of adjacent-difference harmonic series (`2 ≤ T`)
into the single zero-sum-numerator block series
`∑' k, ((∑_{j=1}^{T-1} 1 / (k T + j)) - (T - 1) / (k T + T))`. -/
theorem sum_weighted_adjacentDiff_tsum_eq_tsum {T : ℕ} (hT : 2 ≤ T) :
    (∑ j ∈ Finset.Icc 1 (T - 1),
        (j : ℝ) * ∑' k : ℕ, (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ))) =
      ∑' k : ℕ,
        ((∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) -
          ((T - 1 : ℕ) : ℝ) / (k * T + T : ℕ)) := by
  have hmul : ∀ j ∈ Finset.Icc 1 (T - 1),
      (j : ℝ) * (∑' k : ℕ, (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ))) =
        ∑' k : ℕ, (j : ℝ) * (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ)) :=
    fun j _ ↦ tsum_mul_left.symm
  rw [Finset.sum_congr rfl hmul]
  have hsummable : ∀ j ∈ Finset.Icc 1 (T - 1),
      Summable (fun k : ℕ ↦
        (j : ℝ) * (1 / ((k * T + j : ℕ) : ℝ) - 1 / ((k * T + j + 1 : ℕ) : ℝ))) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    exact (summable_adjacent_inv_diff hT hj.1).mul_left (j : ℝ)
  rw [← Summable.tsum_finsetSum hsummable]
  congr 1
  ext k
  rw [sum_weighted_adjacent_inv_diff_eq T k (T - 1)]
  have hlast : k * T + (T - 1) + 1 = k * T + T := by omega
  rw [hlast]

/-- Integral-approach deduction of the block-harmonic series formula
`Real.log T = ∑' k, ((∑_{j=1}^{T-1} 1 / (k T + j)) - (T - 1) / (k T + T))` for `2 ≤ T`. -/
theorem log_nat_eq_tsum_via_integral {T : ℕ} (hT : 2 ≤ T) :
    Real.log T =
      ∑' k : ℕ,
        ((∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / (k * T + j : ℕ)) -
          ((T - 1 : ℕ) : ℝ) / (k * T + T : ℕ)) := by
  rw [log_nat_eq_sum_weighted_adjacentDiff_tsum hT, sum_weighted_adjacentDiff_tsum_eq_tsum hT]

/-! ### Specialization at `T = 3, j = 1` and the block-harmonic series for `π` -/

/-- Specializing `T = 3` and `j = 1` evaluates `∫ u in 0..1, (u - 1) / (u^3 - 1)` as
`∑' k, (1 / (3k + 1) - 1 / (3k + 2))`. -/
theorem integral_sub_one_div_cube_sub_one_eq_tsum :
    (∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1)) =
      ∑' k : ℕ, (1 / (3 * (k : ℝ) + 1) - 1 / (3 * (k : ℝ) + 2)) := by
  have h := integral_pow_sub_div_pow_sub_one_eq_tsum (T := 3) (j := 1)
    (by decide) (by decide) (by decide)
  have hlhs : (∫ u in (0 : ℝ)..1, (u ^ 1 - u ^ (1 - 1)) / (u ^ 3 - 1)) =
      ∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1) := by
    simp
  rw [← hlhs, h]
  congr 1
  ext k
  push_cast
  ring

private lemma adjacentDiffVec_three_zero_eq (h : 0 < 3 - 1) :
    adjacentDiffVec ℝ 3 ⟨0, h⟩ = (![1, -1, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;> simp [adjacentDiffVec_apply]

/-- Specializing `T = 3` and `j = 1` identifies `∫ u in 0..1, (u - 1) / (u^3 - 1)` with
`harmonicBlockSeries 3 ![1, -1, 0]`. -/
theorem integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries :
    (∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1)) =
      harmonicBlockSeries 3 (![1, -1, 0] : Fin 3 → ℝ) := by
  have h := integral_pow_sub_div_pow_sub_one_eq_harmonicBlockSeries (T := 3) (j := 1)
    (by decide) (by decide) (by decide)
  have hlhs : (∫ u in (0 : ℝ)..1, (u ^ 1 - u ^ (1 - 1)) / (u ^ 3 - 1)) =
      ∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1) := by simp
  rw [hlhs, adjacentDiffVec_three_zero_eq] at h
  exact h

/-- For every `u : ℝ`, the function `t ↦ (2 / √3) * arctan ((2t + 1) / √3)` has derivative
`1 / (u^2 + u + 1)` at `u`. -/
theorem hasDerivAt_two_div_sqrt_three_mul_arctan (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (2 / Real.sqrt 3) * Real.arctan ((2 * t + 1) / Real.sqrt 3))
      (1 / (u ^ 2 + u + 1)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * t + 1) / Real.sqrt 3) (2 / Real.sqrt 3) u := by
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact hmul.div_const (Real.sqrt 3)
  have harc := ((Real.hasDerivAt_arctan ((2 * u + 1) / Real.sqrt 3)).comp u hlin).const_mul
    (2 / Real.sqrt 3)
  refine harc.congr_deriv ?_
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul_div :
      2 / Real.sqrt 3 * (1 / (1 + ((2 * u + 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3)) =
        (4 / Real.sqrt 3 ^ 2) * (1 / (1 + (2 * u + 1) ^ 2 / Real.sqrt 3 ^ 2)) := by
    rw [div_pow]
    ring
  rw [hmul_div, hsq]
  have hquad_ne : u ^ 2 + u + 1 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (u + 1 / 2)])
  have hden_ne : 3 * (1 + (2 * u + 1) ^ 2 / 3) ≠ 0 := ne_of_gt (by positivity)
  have hlhs : (4 : ℝ) / 3 * (1 / (1 + (2 * u + 1) ^ 2 / 3)) =
      4 / (3 * (1 + (2 * u + 1) ^ 2 / 3)) := by
    rw [div_mul_div_comm, mul_one]
  rw [hlhs, div_eq_div_iff hden_ne hquad_ne]
  ring

/-- For `u ≠ 1`, the function `t ↦ (2 / √3) * arctan ((2t + 1) / √3)` has derivative
`(u - 1) / (u^3 - 1)` at `u`. -/
theorem hasDerivAt_sub_one_div_cube_sub_one {u : ℝ} (hu : u ≠ 1) :
    HasDerivAt
      (fun t : ℝ ↦ (2 / Real.sqrt 3) * Real.arctan ((2 * t + 1) / Real.sqrt 3))
      ((u - 1) / (u ^ 3 - 1)) u := by
  refine (hasDerivAt_two_div_sqrt_three_mul_arctan u).congr_deriv ?_
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  have hquad_pos : 0 < u ^ 2 + u + 1 := by nlinarith [sq_nonneg (u + 1 / 2)]
  have : u ^ 2 + u + 1 ≠ 0 := ne_of_gt hquad_pos
  have hcube : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
  rw [hcube]
  field_simp

/-- Evaluating `∫ u in 0..1, (u - 1) / (u^3 - 1)` via its `arctan` antiderivative expresses
`harmonicBlockSeries 3 ![1, -1, 0]` as `(2 / √3) * (arctan √3 - arctan (1 / √3))`. -/
theorem arctan_diff_eq_harmonicBlockSeries_three :
    (2 / Real.sqrt 3) * (Real.arctan (Real.sqrt 3) - Real.arctan (1 / Real.sqrt 3)) =
      harmonicBlockSeries 3 (![1, -1, 0] : Fin 3 → ℝ) := by
  rw [← integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries]
  have hae : (∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1)) =
      ∫ u in (0 : ℝ)..1, 1 / (u ^ 2 + u + 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnot1 : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hnot1] with u hu _
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    have hquad_pos : 0 < u ^ 2 + u + 1 := by nlinarith [sq_nonneg (u + 1 / 2)]
    have : u ^ 2 + u + 1 ≠ 0 := ne_of_gt hquad_pos
    have hcube : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
    rw [hcube]
    field_simp
  have hint_quad : IntervalIntegrable (fun u : ℝ ↦ 1 / (u ^ 2 + u + 1))
      MeasureTheory.volume 0 1 := by
    refine (continuousOn_const.div ?_ ?_).intervalIntegrable
    · exact (((continuous_pow 2).add continuous_id).add continuous_const).continuousOn
    · intro u _
      have hpos : 0 < u ^ 2 + u + 1 := by nlinarith [sq_nonneg (u + 1 / 2)]
      exact ne_of_gt hpos
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_two_div_sqrt_three_mul_arctan u) hint_quad
  rw [hae, hftc]
  have h3_div : (2 * (1 : ℝ) + 1) / Real.sqrt 3 = Real.sqrt 3 := by
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp
    linarith
  have h0_div : (2 * (0 : ℝ) + 1) / Real.sqrt 3 = 1 / Real.sqrt 3 := by ring
  rw [h3_div, h0_div]
  ring

/-- Block-harmonic series identity `π = 3 √3 * S_3(1, -1, 0)`. -/
theorem pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries :
    Real.pi = 3 * Real.sqrt 3 * harmonicBlockSeries 3 (![1, -1, 0] : Fin 3 → ℝ) := by
  rw [← arctan_diff_eq_harmonicBlockSeries_three, Real.arctan_sqrt_three, one_div,
    Real.arctan_inv_sqrt_three]
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  ring

/-- Infinite-series (`HasSum`) formula `π = ∑_{k=0}^∞ 3 √3 * (1 / (3k + 1) - 1 / (3k + 2))`. -/
theorem hasSum_pi_mod_three :
    HasSum
      (fun k : ℕ ↦ 3 * Real.sqrt 3 * (1 / (3 * (k : ℝ) + 1) - 1 / (3 * (k : ℝ) + 2)))
      Real.pi := by
  have hbase := hasSum_integral_pow_sub_div_pow_sub_one (T := 3) (j := 1)
    (by decide) (by decide) (by decide)
  have hmul := hbase.mul_left (3 * Real.sqrt 3)
  have hval : 3 * Real.sqrt 3 * (∫ u in (0 : ℝ)..1, (u ^ 1 - u ^ (1 - 1)) / (u ^ 3 - 1)) =
      Real.pi := by
    have hlhs : (∫ u in (0 : ℝ)..1, (u ^ 1 - u ^ (1 - 1)) / (u ^ 3 - 1)) =
        ∫ u in (0 : ℝ)..1, (u - 1) / (u ^ 3 - 1) := by simp
    rw [hlhs, integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries,
      ← pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries]
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  push_cast
  ring

/-- Infinite-series (`tsum`) formula `π = 3 √3 * ∑' k, (1 / (3k + 1) - 1 / (3k + 2))`. -/
theorem pi_eq_three_mul_sqrt_three_mul_tsum :
    Real.pi = 3 * Real.sqrt 3 * ∑' k : ℕ, (1 / (3 * (k : ℝ) + 1) - 1 / (3 * (k : ℝ) + 2)) := by
  rw [pi_eq_three_mul_sqrt_three_mul_harmonicBlockSeries,
    ← integral_sub_one_div_cube_sub_one_eq_harmonicBlockSeries,
    integral_sub_one_div_cube_sub_one_eq_tsum]

end Papers.arxiv_1107_4731
