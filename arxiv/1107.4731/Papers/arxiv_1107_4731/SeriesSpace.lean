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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1107_4731.BlockSeries

import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_1107_4731.EulerMascheroni

/-!
# Logarithm Membership, Composite Dimension Drop, and Rational Logarithm Subspaces

This module connects the logarithm series from `EulerMascheroni.lean` to the parameterized
block-harmonic series `S_T(a_1, …, a_T)` and linear subspaces `Σ(T)` from `BlockSeries.lean`,
formalizing the structural results in the second half of Section 2 of Shahar Nevo,
*"A New Formula for the Natural Logarithm of a Natural Number"*, `arXiv:1107.4731v1`.

We prove that `Real.log T` equals `S_T(1, …, 1, 1 - T)` for `1 ≤ T` (and thus lies in `Σ(T)` over
any subfield `K`), formalize a complete disproof and divergence analysis for the unedited tuple
`(1, …, 1, T - 1)` for `2 ≤ T`, establish the strict dimension drop `dim_K Σ(T) < T - 1` whenever
`T ≥ 2` is composite (over `ℚ` as well as over the fields of real and complex algebraic numbers),
show that `dim_ℚ Σ(T) > 0` for `2 ≤ T`, prove that `log Q ∈ Σ(P_1 ⋯ P_k)` for every positive
rational `Q = M / L` where `P_1, …, P_k` are the distinct prime factors of `M` and `L`, and
derive the explicit `T = 4` non-trivial block-harmonic series summing to `0`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_1107_4731`.

- `log_nat_eq_harmonicBlockSeries`, `ofReal_log_nat_eq_harmonicBlockSeries`,
  `complex_ofReal_log_nat_eq_harmonicBlockSeries`: `log T = S_T(1, …, 1, 1 - T)` for `1 ≤ T` in
  `ℝ`, `𝕜`, and `ℂ`.
- `ofReal_log_nat_mem_harmonicSeriesSubspace`, `log_nat_mem_harmonicSeriesSubspace`,
  `complex_ofReal_log_nat_mem_harmonicSeriesSubspace`: membership of `log T` in
  `harmonicSeriesSubspace` over any subfield `K`.
- `not_summable_uneditedLogBlockVec`, `not_exists_tendsto_sum_uneditedLogBlockVec`,
  `tendsto_sum_uneditedLogBlockVec_atTop`, `not_tendsto_sum_uneditedLogBlockVec_log`: divergence
  to `+∞` and non-convergence to `log T` for the unedited tuple `(1, …, 1, T - 1)` whenever
  `2 ≤ T`.
- `finrank_harmonicSeriesSubspace_lt_of_not_prime`,
  `finrank_rationalSeriesSpace_lt_of_not_prime`,
  `finrank_realAlgebraicSeriesSpace_lt_of_not_prime`,
  `finrank_complexAlgebraicSeriesSpace_lt_of_not_prime`: strict dimension inequality
  `dim Σ(T) < T - 1` for composite `T ≥ 2` over any `K`, over `ℚ`, and over real or complex
  algebraic numbers.
- `finrank_rationalSeriesSpace_pos`: non-triviality `0 < dim_ℚ Σ(T)` for `2 ≤ T`.
- `log_div_nat_mem_harmonicSeriesSubspace_of_primeFactors_dvd`,
  `log_div_nat_mem_harmonicSeriesSubspace`, `log_pos_rat_mem_harmonicSeriesSubspace`: membership
  `log (M / L) ∈ Σ(P_1 ⋯ P_k)` and `log Q ∈ Σ(P_1 ⋯ P_k)` for positive rationals.
- `log_four_eq_harmonicBlockSeries_two`, `harmonicBlockSeries_two_eq_four_repeat`,
  `log_four_eq_harmonicBlockSeries_four`, `harmonicBlockSeries_four_zero`,
  `hasSum_zero_series_four`: explicit `T = 4` identities yielding
  `S_4(1, -3, 1, 1) = ∑_{k=0}^∞ (1/(4k+1) - 3/(4k+2) + 1/(4k+3) + 1/(4k+4)) = 0`.

## Source correspondence

- Section 2 (`arXiv:1107.4731v1`, following equations `(3)` and `(5)`): logarithm series in `S_T`
  notation (`log_nat_eq_harmonicBlockSeries`, `log_nat_mem_harmonicSeriesSubspace`) and analysis
  of the unedited tuple (`not_summable_uneditedLogBlockVec`,
  `tendsto_sum_uneditedLogBlockVec_atTop`).
- Section 2 (`arXiv:1107.4731v1`, composite dimension drop `dim Σ(T) < T - 1` over `ℚ` and over
  algebraic numbers): `finrank_harmonicSeriesSubspace_lt_of_not_prime`,
  `finrank_rationalSeriesSpace_lt_of_not_prime`,
  `finrank_realAlgebraicSeriesSpace_lt_of_not_prime`, and
  `finrank_complexAlgebraicSeriesSpace_lt_of_not_prime`.
- Section 2 (`arXiv:1107.4731v1`, `log Q ∈ Σ(P_1 ⋯ P_k)` for positive rational `Q = M / L`):
  `log_div_nat_mem_harmonicSeriesSubspace_of_primeFactors_dvd`,
  `log_div_nat_mem_harmonicSeriesSubspace`, and `log_pos_rat_mem_harmonicSeriesSubspace`.
- Section 2 (`arXiv:1107.4731v1`, explicit `T = 4` series for `0`):
  `log_four_eq_harmonicBlockSeries_two`, `harmonicBlockSeries_two_eq_four_repeat`,
  `log_four_eq_harmonicBlockSeries_four`, `harmonicBlockSeries_four_zero`, and
  `hasSum_zero_series_four`.

## Formalization Notes

In `arXiv:1107.4731v1`, Section 2, line 194 (immediately after equation `(5)`), the text writes
`Ln T = S_T(1, 1, ..., 1, T - 1)`, omitting the minus sign on the final entry from equation `(3)`
(whereas line 213 later uses the intended sign `Ln(4) = S_4(1, 1, 1, -3)`). Under the section's
standing assumption `T ≥ 2`, the literal tuple `(1, ..., 1, T - 1)` has entry sum
`2 (T - 1) ≠ 0`, so its block-harmonic partial sums diverge to `+∞` and do not converge to
`Real.log T` (`not_summable_uneditedLogBlockVec`, `not_exists_tendsto_sum_uneditedLogBlockVec`,
`tendsto_sum_uneditedLogBlockVec_atTop`, `not_tendsto_sum_uneditedLogBlockVec_log`). Replacing the
last entry `T - 1` with `1 - T` (`logBlockVec`) gives the amended identity
`Real.log T = S_T(1, ..., 1, 1 - T)` (`log_nat_eq_harmonicBlockSeries`).
-/

public section

namespace Papers.arxiv_1107_4731

/-! ### Logarithm as a block-harmonic series and unedited-tuple divergence -/

/-- For `1 ≤ T`, `Real.log T` equals the block-harmonic series of the zero-sum tuple
`logBlockVec ℝ T = (1, …, 1, 1 - T)`. -/
theorem log_nat_eq_harmonicBlockSeries {T : ℕ} (hT : 1 ≤ T) :
    Real.log T = harmonicBlockSeries T (logBlockVec ℝ T) := by
  rw [log_nat_eq_tsum_blocks hT, harmonicBlockSeries_def]
  congr 1
  ext k
  rw [harmonicBlockTerm_logBlockVec hT k]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (1 : ℝ) / ((k * T + (r + 1) : ℕ) : ℝ))]
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_add : j - 1 + 1 = j := by omega
    rw [hj_add]

private lemma algebraMap_logBlockVec {K : Type*} [CommRing K] {L : Type*} [Ring L] [Algebra K L]
    (T : ℕ) :
    (fun i : Fin T ↦ algebraMap K L (logBlockVec K T i)) = logBlockVec L T := by
  ext i
  rw [logBlockVec_apply, logBlockVec_apply]
  split_ifs <;> simp

/-- For `1 ≤ T`, the image of `Real.log T` in any `RCLike` field `𝕜` equals
`harmonicBlockSeries T (logBlockVec 𝕜 T)`. -/
theorem ofReal_log_nat_eq_harmonicBlockSeries {𝕜 : Type*} [RCLike 𝕜] {T : ℕ} (hT : 1 ≤ T) :
    RCLike.ofReal (Real.log T) = harmonicBlockSeries T (logBlockVec 𝕜 T) := by
  rw [log_nat_eq_harmonicBlockSeries hT, ← harmonicBlockSeries_ofReal]
  congr 1
  ext i
  rw [logBlockVec_apply, logBlockVec_apply]
  split_ifs <;> simp

/-- For every natural number `T`, the image of `Real.log T` in `𝕜` belongs to
`harmonicSeriesSubspace K 𝕜 T` over any subfield/algebra `K`. -/
theorem ofReal_log_nat_mem_harmonicSeriesSubspace (K : Type*) [Field K] (𝕜 : Type*) [RCLike 𝕜]
    [Algebra K 𝕜] (T : ℕ) :
    RCLike.ofReal (Real.log T) ∈ harmonicSeriesSubspace K 𝕜 T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [Nat.cast_zero, Real.log_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [mem_harmonicSeriesSubspace_iff]
    refine ⟨logBlockVec K T, sum_logBlockVec hT, ?_⟩
    rw [algebraMap_logBlockVec, ← ofReal_log_nat_eq_harmonicBlockSeries hT]

/-- For `1 ≤ T`, `(Real.log T : ℂ)` equals the complex block-harmonic series of
`logBlockVec ℂ T`. -/
theorem complex_ofReal_log_nat_eq_harmonicBlockSeries {T : ℕ} (hT : 1 ≤ T) :
    (Real.log T : ℂ) = harmonicBlockSeries T (logBlockVec ℂ T) :=
  ofReal_log_nat_eq_harmonicBlockSeries hT

/-- For every natural number `T`, `(Real.log T : ℂ)` belongs to
`harmonicSeriesSubspace K ℂ T` over any field `K` with `[Algebra K ℂ]`. -/
theorem complex_ofReal_log_nat_mem_harmonicSeriesSubspace (K : Type*) [Field K] [Algebra K ℂ]
    (T : ℕ) :
    (Real.log T : ℂ) ∈ harmonicSeriesSubspace K ℂ T :=
  ofReal_log_nat_mem_harmonicSeriesSubspace K ℂ T

/-- For every natural number `T`, `Real.log T` belongs to `harmonicSeriesSubspace K ℝ T`
over any field `K` with `[Algebra K ℝ]`. -/
theorem log_nat_mem_harmonicSeriesSubspace (K : Type*) [Field K] [Algebra K ℝ] (T : ℕ) :
    Real.log T ∈ harmonicSeriesSubspace K ℝ T :=
  ofReal_log_nat_mem_harmonicSeriesSubspace K ℝ T

/-- For `2 ≤ T`, the block-harmonic terms of the unedited tuple
`uneditedLogBlockVec ℝ T = (1, …, 1, T - 1)` are not unconditionally summable. -/
theorem not_summable_uneditedLogBlockVec {T : ℕ} (hT : 2 ≤ T) :
    ¬ Summable (harmonicBlockTerm T (uneditedLogBlockVec ℝ T)) := by
  have hT1 : 1 ≤ T := by omega
  rw [summable_harmonicBlockTerm_iff hT1, sum_uneditedLogBlockVec hT1]
  have hT_cast : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
  linarith

/-- For `2 ≤ T`, the partial sums of the block-harmonic series for the unedited tuple
`uneditedLogBlockVec ℝ T = (1, …, 1, T - 1)` do not converge to any finite real limit. -/
theorem not_exists_tendsto_sum_uneditedLogBlockVec {T : ℕ} (hT : 2 ≤ T) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T (uneditedLogBlockVec ℝ T) k)
      Filter.atTop (nhds L) := by
  have hT1 : 1 ≤ T := by omega
  rw [exists_tendsto_sum_harmonicBlockTerm_iff hT1, sum_uneditedLogBlockVec hT1]
  have hT_cast : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
  linarith

/-- For `2 ≤ T`, the partial sums of the block-harmonic series for
`uneditedLogBlockVec ℝ T = (1, …, 1, T - 1)` diverge monotonically to `+∞`. -/
theorem tendsto_sum_uneditedLogBlockVec_atTop {T : ℕ} (hT : 2 ≤ T) :
    Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T (uneditedLogBlockVec ℝ T) k)
      Filter.atTop Filter.atTop := by
  have hterm_ge : ∀ k : ℕ,
      1 / ((k : ℝ) + 1) ≤ harmonicBlockTerm T (uneditedLogBlockVec ℝ T) k := by
    intro k
    rw [harmonicBlockTerm_def]
    have hT_cast : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hconst : (1 : ℝ) / ((k : ℝ) + 1) =
        ∑ _i : Fin T, (1 : ℝ) / (((k + 1) * T : ℕ) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hT_pos.ne', hk1_pos.ne']
    rw [hconst]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnum : (1 : ℝ) ≤ uneditedLogBlockVec ℝ T i := by
      rw [uneditedLogBlockVec_apply]
      split_ifs
      · exact le_rfl
      · linarith
    have hden_pos : (0 : ℝ) < ((k * T + (i.1 + 1) : ℕ) : ℝ) := by positivity
    have hden_le : ((k * T + (i.1 + 1) : ℕ) : ℝ) ≤ (((k + 1) * T : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by have := i.2; nlinarith)
    calc
      (1 : ℝ) / (((k + 1) * T : ℕ) : ℝ)
        ≤ 1 / ((k * T + (i.1 + 1) : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hden_pos hden_le
      _ ≤ uneditedLogBlockVec ℝ T i / ((k * T + (i.1 + 1) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  refine Filter.tendsto_atTop_mono (fun N ↦ Finset.sum_le_sum fun k _ ↦ hterm_ge k) ?_
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- For `2 ≤ T`, the partial sums of the block-harmonic series for the unedited tuple
`uneditedLogBlockVec ℝ T = (1, …, 1, T - 1)` do not converge to `Real.log T`. -/
theorem not_tendsto_sum_uneditedLogBlockVec_log {T : ℕ} (hT : 2 ≤ T) :
    ¬ Filter.Tendsto
      (fun N ↦ ∑ k ∈ Finset.range N, harmonicBlockTerm T (uneditedLogBlockVec ℝ T) k)
      Filter.atTop (nhds (Real.log T)) :=
  fun h ↦ not_exists_tendsto_sum_uneditedLogBlockVec hT ⟨Real.log T, h⟩

/-! ### Strict dimension drop for composite `T` -/

private lemma sum_fin_cast {M : Type*} [AddCommMonoid M] {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (f : Fin N₂ → M) :
    (∑ i : Fin N₁, f (i.cast h)) = ∑ j : Fin N₂, f j := by
  subst h
  rfl

private lemma harmonicBlockSeries_cast {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (f : Fin N₂ → 𝕜) :
    harmonicBlockSeries N₁ (fun i ↦ f (i.cast h)) = harmonicBlockSeries N₂ f := by
  subst h
  rfl

private lemma algebraMap_repeatBlockVec {K : Type*} {L : Type*} [CommSemiring K] [Semiring L]
    [Algebra K L] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (b : Fin d → K) :
    (fun i : Fin (d * m) ↦ algebraMap K L (repeatBlockVec hd m b i)) =
      repeatBlockVec hd m (fun j : Fin d ↦ algebraMap K L (b j)) := by
  ext i
  simp [repeatBlockVec_apply]

/-- If `T ≥ 2` is not prime, then the `K`-linear space `harmonicSeriesSubspace K 𝕜 T` has
dimension strictly less than `T - 1`, because the multiplicative identity `T = d * m` (`d, m ≥ 2`)
produces a non-zero zero-sum coefficient tuple whose block-harmonic series vanishes via
`log d + log m - log (d * m) = 0`. -/
theorem finrank_harmonicSeriesSubspace_lt_of_not_prime (K : Type*) [Field K]
    (𝕜 : Type*) [RCLike 𝕜] [Algebra K 𝕜] {T : ℕ} (hT : 2 ≤ T) (hprime : ¬ Nat.Prime T) :
    Module.finrank K (harmonicSeriesSubspace K 𝕜 T) < T - 1 := by
  have hd_prime : Nat.Prime T.minFac := Nat.minFac_prime (by omega)
  have hd_dvd : T.minFac ∣ T := Nat.minFac_dvd T
  rcases hd_dvd with ⟨m, hT_eq⟩
  set d : ℕ := T.minFac
  have hd2 : 2 ≤ d := hd_prime.two_le
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [mul_zero] at hT_eq
      omega
    · simp only [zero_add, mul_one] at hT_eq
      exact absurd (hT_eq.symm ▸ hd_prime) hprime
    · omega
  have hm1 : 1 ≤ m := by omega
  have : 2 ≤ d * m := by nlinarith
  have hdm1 : 1 ≤ d * m := by omega
  have hcomm : d * m = m * d := Nat.mul_comm d m
  rw [hT_eq]
  let u : Fin (d * m) → K := repeatBlockVec hd1 m (logBlockVec K d)
  let v : Fin (d * m) → K :=
    fun i ↦ repeatBlockVec hm1 d (logBlockVec K m) (i.cast hcomm)
  let w : Fin (d * m) → K := logBlockVec K (d * m)
  have hu_sum : ∑ i : Fin (d * m), u i = 0 := by
    dsimp [u]
    rw [sum_repeatBlockVec hd1 m, sum_logBlockVec hd1, smul_zero]
  have hv_sum : ∑ i : Fin (d * m), v i = 0 := by
    dsimp [v]
    rw [sum_fin_cast hcomm, sum_repeatBlockVec hm1 d, sum_logBlockVec hm1, smul_zero]
  have hw_sum : ∑ i : Fin (d * m), w i = 0 := sum_logBlockVec hdm1
  let uSub : zeroSumTupleSubmodule K (d * m) := ⟨u, mem_zeroSumTupleSubmodule_iff.mpr hu_sum⟩
  let vSub : zeroSumTupleSubmodule K (d * m) := ⟨v, mem_zeroSumTupleSubmodule_iff.mpr hv_sum⟩
  let wSub : zeroSumTupleSubmodule K (d * m) := ⟨w, mem_zeroSumTupleSubmodule_iff.mpr hw_sum⟩
  let zSub : zeroSumTupleSubmodule K (d * m) := uSub + vSub - wSub
  let L := harmonicBlockLinearMap K 𝕜 (d * m)
  have hL_u : L uSub = RCLike.ofReal (Real.log d) := by
    rw [harmonicBlockLinearMap_apply]
    dsimp [uSub, u]
    rw [algebraMap_repeatBlockVec, algebraMap_logBlockVec,
      harmonicBlockSeries_repeatBlockVec hd1 hm1 (sum_logBlockVec hd1),
      ← ofReal_log_nat_eq_harmonicBlockSeries hd1]
  have hL_v : L vSub = RCLike.ofReal (Real.log m) := by
    rw [harmonicBlockLinearMap_apply]
    have hv_map : (fun i : Fin (d * m) ↦ algebraMap K 𝕜 (v i)) =
        fun i ↦ repeatBlockVec hm1 d (logBlockVec 𝕜 m) (i.cast hcomm) := by
      ext i
      simp only [v, repeatBlockVec_apply, logBlockVec_apply]
      split_ifs <;> simp
    dsimp [vSub]
    rw [hv_map, harmonicBlockSeries_cast hcomm,
      harmonicBlockSeries_repeatBlockVec hm1 hd1 (sum_logBlockVec hm1),
      ← ofReal_log_nat_eq_harmonicBlockSeries hm1]
  have hL_w : L wSub = RCLike.ofReal (Real.log ((d * m : ℕ) : ℝ)) := by
    rw [harmonicBlockLinearMap_apply]
    dsimp [wSub, w]
    rw [algebraMap_logBlockVec, ← ofReal_log_nat_eq_harmonicBlockSeries hdm1]
  have hz_ker : zSub ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    dsimp [zSub]
    rw [map_sub, map_add, hL_u, hL_v, hL_w]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul hd_ne hm_ne]
    push_cast
    ring
  have hz_ne : zSub ≠ 0 := by
    intro hz0
    have hval := congr_fun (congr_arg Subtype.val hz0) ⟨0, hdm1⟩
    change u ⟨0, hdm1⟩ + v ⟨0, hdm1⟩ - w ⟨0, hdm1⟩ = 0 at hval
    have hd_gt1 : 1 < d := by omega
    have hm_gt1 : 1 < m := by omega
    have hdm_gt1 : 1 < d * m := by omega
    have hu0 : u ⟨0, hdm1⟩ = 1 := by
      simp [u, repeatBlockVec_apply, logBlockVec_apply, hd_gt1]
    have hv0 : v ⟨0, hdm1⟩ = 1 := by
      simp [v, repeatBlockVec_apply, logBlockVec_apply, hm_gt1]
    have hw0 : w ⟨0, hdm1⟩ = 1 := by
      simp [w, logBlockVec_apply, hdm_gt1]
    rw [hu0, hv0, hw0, add_sub_cancel_right] at hval
    exact one_ne_zero hval
  have hker_pos : 0 < Module.finrank K (LinearMap.ker L) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨zSub, hz_ker⟩, Subtype.coe_ne_coe.mp hz_ne⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [← harmonicSeriesSubspace_def, finrank_zeroSumTupleSubmodule K hdm1] at hrn
  omega

/-- If `T ≥ 2` is not prime, the `ℚ`-vector space `Σ(T)` of rational-coefficient block-harmonic
series has dimension strictly less than `T - 1`. -/
theorem finrank_rationalSeriesSpace_lt_of_not_prime {T : ℕ} (hT : 2 ≤ T)
    (hprime : ¬ Nat.Prime T) :
    Module.finrank ℚ (harmonicSeriesSubspace ℚ ℝ T) < T - 1 :=
  finrank_harmonicSeriesSubspace_lt_of_not_prime ℚ ℝ hT hprime

/-- If `T ≥ 2` is not prime, the real-algebraic-coefficient series space has dimension over
`realAlgebraicIntermediateField` strictly less than `T - 1`. -/
theorem finrank_realAlgebraicSeriesSpace_lt_of_not_prime {T : ℕ} (hT : 2 ≤ T)
    (hprime : ¬ Nat.Prime T) :
    Module.finrank realAlgebraicIntermediateField
      (harmonicSeriesSubspace realAlgebraicIntermediateField ℝ T) < T - 1 :=
  finrank_harmonicSeriesSubspace_lt_of_not_prime realAlgebraicIntermediateField ℝ hT hprime

/-- For every `2 ≤ T`, the `ℚ`-vector space `harmonicSeriesSubspace ℚ ℝ T` has positive
dimension since it contains `Real.log T > 0`. -/
theorem finrank_rationalSeriesSpace_pos {T : ℕ} (hT : 2 ≤ T) :
    0 < Module.finrank ℚ (harmonicSeriesSubspace ℚ ℝ T) := by
  refine Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨Real.log T, log_nat_mem_harmonicSeriesSubspace ℚ T⟩, ?_⟩
  apply Subtype.coe_ne_coe.mp
  have hT_gt : (1 : ℝ) < (T : ℝ) := by
    have h2 : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  exact (Real.log_pos hT_gt).ne'

/-- If `T ≥ 2` is not prime, the complex-algebraic-coefficient series space has dimension over
`complexAlgebraicIntermediateField` strictly less than `T - 1`. -/
theorem finrank_complexAlgebraicSeriesSpace_lt_of_not_prime {T : ℕ} (hT : 2 ≤ T)
    (hprime : ¬ Nat.Prime T) :
    Module.finrank complexAlgebraicIntermediateField
      (harmonicSeriesSubspace complexAlgebraicIntermediateField ℂ T) < T - 1 :=
  finrank_harmonicSeriesSubspace_lt_of_not_prime
    complexAlgebraicIntermediateField ℂ hT hprime

/-! ### Logarithms of positive rational numbers in `Σ(P_1 ⋯ P_k)` -/

private lemma log_nat_mem_of_primeFactors_dvd {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hdvd : ∀ p ∈ M.primeFactors, p ∣ N) :
    Real.log M ∈ harmonicSeriesSubspace ℚ ℝ N := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1
      simp only [Nat.cast_one, Real.log_one]
      exact Submodule.zero_mem _
    · have hM2 : 2 ≤ M := by omega
      have hp_prime : Nat.Prime M.minFac := Nat.minFac_prime (by omega)
      have hp_dvd_M : M.minFac ∣ M := Nat.minFac_dvd M
      set p : ℕ := M.minFac
      have hp_mem : p ∈ M.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_M, by omega⟩
      have hp_dvd_N : p ∣ N := hdvd p hp_mem
      rcases hp_dvd_M with ⟨M', hM_eq⟩
      have hp2 : 2 ≤ p := hp_prime.two_le
      have hM'_pos : 1 ≤ M' := by
        rcases M' with _ | M'
        · rw [mul_zero] at hM_eq
          omega
        · omega
      have hM'_lt : M' < M := by nlinarith
      have hdvd' : ∀ q ∈ M'.primeFactors, q ∣ N := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        refine hdvd q (Nat.mem_primeFactors.mpr ⟨hq.1, ?_, by omega⟩)
        rw [hM_eq]
        exact dvd_mul_of_dvd_right hq.2.1 p
      have hlog_p : Real.log p ∈ harmonicSeriesSubspace ℚ ℝ N :=
        harmonicSeriesSubspace_le_of_dvd ℚ ℝ hp_prime.pos hN hp_dvd_N
          (log_nat_mem_harmonicSeriesSubspace ℚ p)
      have hlog_M' : Real.log M' ∈ harmonicSeriesSubspace ℚ ℝ N :=
        ih M' hM'_lt hM'_pos hdvd'
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have hM'_ne : (M' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hM_eq, Nat.cast_mul, Real.log_mul hp_ne hM'_ne]
      exact Submodule.add_mem _ hlog_p hlog_M'

/-- If `1 ≤ M`, `1 ≤ L`, `1 ≤ N`, and every prime factor of `M` or `L` divides `N`, then
`Real.log (M / L)` belongs to `harmonicSeriesSubspace ℚ ℝ N`. -/
theorem log_div_nat_mem_harmonicSeriesSubspace_of_primeFactors_dvd {M L N : ℕ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hdvd : ∀ p ∈ M.primeFactors ∪ L.primeFactors, p ∣ N) :
    Real.log ((M : ℝ) / L) ∈ harmonicSeriesSubspace ℚ ℝ N := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_div hM_ne hL_ne]
  refine Submodule.sub_mem _ ?_ ?_
  · exact log_nat_mem_of_primeFactors_dvd hM hN
      (fun p hp ↦ hdvd p (Finset.mem_union_left _ hp))
  · exact log_nat_mem_of_primeFactors_dvd hL hN
      (fun p hp ↦ hdvd p (Finset.mem_union_right _ hp))

/-- For any positive integers `1 ≤ M` and `1 ≤ L`, `Real.log (M / L)` belongs to `Σ(P_1 ⋯ P_k)`
where `P_1, …, P_k` are the distinct prime factors of `M` and `L` together. -/
theorem log_div_nat_mem_harmonicSeriesSubspace {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    Real.log ((M : ℝ) / L) ∈
      harmonicSeriesSubspace ℚ ℝ (∏ p ∈ M.primeFactors ∪ L.primeFactors, p) := by
  have hprod_pos : 1 ≤ ∏ p ∈ M.primeFactors ∪ L.primeFactors, p := by
    refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ ?_)
    rcases Finset.mem_union.mp hp with hpM | hpL
    · exact (Nat.prime_of_mem_primeFactors hpM).pos
    · exact (Nat.prime_of_mem_primeFactors hpL).pos
  exact log_div_nat_mem_harmonicSeriesSubspace_of_primeFactors_dvd hM hL hprod_pos
    fun p hp ↦ Finset.dvd_prod_of_mem id hp

/-- For every positive rational number `0 < Q`, `Real.log Q` belongs to `Σ(P_1 ⋯ P_k)` where
`P_1, …, P_k` are the distinct prime factors of `|Q.num|` and `Q.den` together. -/
theorem log_pos_rat_mem_harmonicSeriesSubspace {Q : ℚ} (hQ : 0 < Q) :
    Real.log Q ∈
      harmonicSeriesSubspace ℚ ℝ
        (∏ p ∈ Q.num.natAbs.primeFactors ∪ Q.den.primeFactors, p) := by
  have hnum_pos : 0 < Q.num := Rat.num_pos.mpr hQ
  have hM : 1 ≤ Q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hL : 1 ≤ Q.den := Q.den_pos
  have hcast : (Q : ℝ) = ((Q.num.natAbs : ℕ) : ℝ) / (Q.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have hnat : ((Q.num.natAbs : ℕ) : ℤ) = Q.num := Int.natAbs_of_nonneg hnum_pos.le
    calc
      (Q.num : ℝ) = (((Q.num.natAbs : ℕ) : ℤ) : ℝ) := by rw [hnat]
      _ = ((Q.num.natAbs : ℕ) : ℝ) := Int.cast_natCast Q.num.natAbs
  rw [hcast]
  exact log_div_nat_mem_harmonicSeriesSubspace hM hL

/-! ### Explicit `T = 4` non-trivial block-harmonic series for `0` -/

/-- `Real.log 4` equals `2 * Real.log 2`, expressed as the length-`2` block-harmonic series
`S_2(2, -2)`. -/
theorem log_four_eq_harmonicBlockSeries_two :
    Real.log 4 = harmonicBlockSeries 2 (![2, -2] : Fin 2 → ℝ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) * 2 := by norm_num
  have hlog : Real.log 4 = (2 : ℝ) • Real.log ((2 : ℕ) : ℝ) := by
    rw [h4, Real.log_mul two_ne_zero two_ne_zero]
    push_cast
    ring
  rw [hlog, log_nat_eq_harmonicBlockSeries (by decide : 1 ≤ 2),
    ← harmonicBlockSeries_smul (2 : ℝ)]
  congr 1
  ext i
  fin_cases i <;> norm_num [logBlockVec_apply]

/-- Repeating the length-`2` block `(2, -2)` twice gives `S_2(2, -2) = S_4(2, -2, 2, -2)`. -/
theorem harmonicBlockSeries_two_eq_four_repeat :
    harmonicBlockSeries 2 (![2, -2] : Fin 2 → ℝ) =
      harmonicBlockSeries 4 (![2, -2, 2, -2] : Fin 4 → ℝ) := by
  have hb : ∑ i : Fin 2, (![2, -2] : Fin 2 → ℝ) i = 0 := by
    norm_num [Fin.sum_univ_two]
  rw [← harmonicBlockSeries_repeatBlockVec (d := 2) (m := 2) (by decide) (by decide) hb]
  congr 1
  ext i
  fin_cases i <;> simp [repeatBlockVec_apply]

/-- `Real.log 4` equals the length-`4` block-harmonic series `S_4(1, 1, 1, -3)`. -/
theorem log_four_eq_harmonicBlockSeries_four :
    Real.log 4 = harmonicBlockSeries 4 (![1, 1, 1, -3] : Fin 4 → ℝ) := by
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, log_nat_eq_harmonicBlockSeries (by decide : 1 ≤ 4)]
  congr 1
  ext i
  fin_cases i <;> norm_num [logBlockVec_apply]

/-- Subtracting `S_4(1, 1, 1, -3) = log 4` from `S_4(2, -2, 2, -2) = log 4` yields the non-trivial
vanishing series `S_4(1, -3, 1, 1) = 0`. -/
theorem harmonicBlockSeries_four_zero :
    harmonicBlockSeries 4 (![1, -3, 1, 1] : Fin 4 → ℝ) = 0 := by
  let a : Fin 4 → ℝ := ![2, -2, 2, -2]
  let b : Fin 4 → ℝ := ![1, 1, 1, -3]
  have ha : ∑ i : Fin 4, a i = 0 := by norm_num [a, Fin.sum_univ_four]
  have hb : ∑ i : Fin 4, b i = 0 := by norm_num [b, Fin.sum_univ_four]
  have hdiff : (![1, -3, 1, 1] : Fin 4 → ℝ) = a - b := by
    ext i
    fin_cases i <;> norm_num [a, b]
  rw [hdiff, harmonicBlockSeries_sub ha hb]
  dsimp [a, b]
  rw [← harmonicBlockSeries_two_eq_four_repeat, ← log_four_eq_harmonicBlockSeries_two,
    ← log_four_eq_harmonicBlockSeries_four, sub_self]

/-- Explicit `HasSum` form of `S_4(1, -3, 1, 1) = 0`:
`∑_{k=0}^∞ (1 / (4k + 1) - 3 / (4k + 2) + 1 / (4k + 3) + 1 / (4k + 4)) = 0`. -/
theorem hasSum_zero_series_four :
    HasSum
      (fun k : ℕ ↦
        1 / (4 * (k : ℝ) + 1) - 3 / (4 * (k : ℝ) + 2) +
          1 / (4 * (k : ℝ) + 3) + 1 / (4 * (k : ℝ) + 4))
      0 := by
  let c : Fin 4 → ℝ := ![1, -3, 1, 1]
  have hc : ∑ i : Fin 4, c i = 0 := by norm_num [c, Fin.sum_univ_four]
  have hsum := hasSum_harmonicBlockTerm hc
  rw [harmonicBlockSeries_four_zero] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [harmonicBlockTerm_def, Fin.sum_univ_four]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  push_cast
  ring

end Papers.arxiv_1107_4731
