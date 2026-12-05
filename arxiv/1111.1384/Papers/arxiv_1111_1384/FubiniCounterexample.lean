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
public import Papers.arxiv_1111_1384.Defs
public import Papers.arxiv_1111_1384.ExtendedImproperIntegral
public import Papers.arxiv_1111_1384.SmoothBumpGrid

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_1111_1384.MultipleRearrangement

/-!
# Smooth Fubini Counterexamples on $[0, \infty)^n$ and $(0, 1]^n$

Formalization under standard Lean axioms of the smooth Fubini counterexamples on the nonnegative
orthant $Q = [0, \infty)^n$ and on the half-open unit cube $(0, 1]^n$ from Grahl and Nevo,
*On Riemann's Theorem About Conditionally Convergent Series* (`arXiv:1111.1384v1`).

Combining the multiple series rearrangement theorem with the smooth lattice bump grid construction
`gridBumpSeries`, we construct smooth functions $f \in C^\infty([0, \infty)^n)$ (in fact globally
$C^\infty$ on $\mathbb{R}^n$) whose permuted iterated improper integrals exist for all $n!$ orders
of integration and simultaneously realize arbitrary prescribed extended real values
$s^{(\sigma)} \in \mathbb{R} \cup \{-\infty, +\infty\}$, while possessing no improper integral in
the extended sense along compact exhaustions. Pulling back via `dyadicPullbackToUnitCube` transfers
these counterexamples smoothly to $(0, 1]^n$. We also prove the series-level counterpart of the
origin cusp counterexample: for every rearrangement $b$ of a conditionally convergent series and
every $A > 0$, the multiple series built from the unsmoothed Euclidean-norm bump `paperRawBump`
fails to be $C^\infty$ on $[0, \infty)^n$.

## Main declarations

* `hasIteratedImproperIntegral_unitIntegralBump_shift`: every lattice-shifted unit-integral smooth
  bump has iterated improper integral `1` on `positiveOrthant n` in every coordinate order `σ`.
* `exists_gridBumpSeries_hasIteratedImproperIntegral`: for `n ≥ 1` and any conditionally convergent
  series `a`, there exists a rearrangement `b` such that `gridBumpSeries b` is globally `C^∞`,
  realizes prescribed `EReal` iterated improper integrals `s σ` across all permutations `σ`, and
  fails `ExistsExtendedImproperIntegralOnOrthant`.
* `exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral`,
  `exists_contDiff_hasIteratedImproperIntegral`,
  `exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral_injective`: smooth Fubini
  counterexamples on `positiveOrthant n` (`n ≥ 2`) with arbitrary or pairwise distinct values.
* `exists_contDiffOn_positiveOrthant_two_top_bot`: two-dimensional smooth counterexample with
  iterated improper integrals `+∞` and `-∞` in the two integration orders.
* `exists_contDiffOn_positiveOrthant_const_iterated_not_existsExtendedImproperIntegral`,
  `exists_contDiffOn_positiveOrthant_zero_iterated_not_existsFiniteExtendedImproperIntegral`:
  insufficiency of permutation-invariant iterated improper integrals for convergence of the
  extended improper integral along compact exhaustions.
* `exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral`,
  `exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral_injective`: smooth Fubini
  counterexamples on `unitHalfOpenCube n = (0, 1]^n` (`n ≥ 2`).
* `paperRawBumpSeries`, `not_contDiffOn_positiveOrthant_paperRawBumpSeries_of_rearrangement`:
  non-smoothness on `positiveOrthant n` of the unsmoothed radial bump series for every
  rearrangement of a conditionally convergent series.
* `fubini_counterexample_three_dim_benchmark`: concrete `n = 3` benchmark on `positiveOrthant 3`
  and `unitHalfOpenCube 3`.

## Source correspondence

* Section 1 (`main.tex`, lines 290–306):
  `exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral`,
  `exists_contDiff_hasIteratedImproperIntegral`, and
  `exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral_injective`.
* Section 1 (`main.tex`, lines 308–353):
  `hasIteratedImproperIntegral_unitIntegralBump_shift` and
  `exists_gridBumpSeries_hasIteratedImproperIntegral`.
* Section 1 (`main.tex`, lines 354–359): `exists_contDiffOn_positiveOrthant_two_top_bot`.
* Section 1 (`main.tex`, lines 359–370):
  `exists_contDiffOn_positiveOrthant_const_iterated_not_existsExtendedImproperIntegral` and
  `exists_contDiffOn_positiveOrthant_zero_iterated_not_existsFiniteExtendedImproperIntegral`.
* Section 1 (`main.tex`, lines 372–378):
  `exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral` and
  `exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral_injective`.

## Formalization Notes

* Section 1 (`main.tex`, lines 315–341): the literal Euclidean-norm bump formula `paperRawBump`
  makes the lattice series `paperRawBumpSeries A b` non-differentiable at every lattice center with
  a nonzero coefficient `b j₀ ≠ 0`, so `paperRawBumpSeries A b` is never `C^∞` on
  `positiveOrthant n` when `b` rearranges a conditionally convergent series
  (`not_contDiffOn_positiveOrthant_paperRawBumpSeries_of_rearrangement`). Using `unitIntegralBump`
  inside `gridBumpSeries` yields the intended `C^∞` counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_1111_1384

/-! ### 1. Shifted smooth bump iterated integrals and grid-series realization -/

private theorem hasIteratedSeriesSum_single_index :
    ∀ {m : ℕ} (j₀ : Fin m → ℕ),
      HasIteratedSeriesSum (fun k : Fin m → ℕ ↦ if k = j₀ then (1 : ℝ) else 0) 1
  | 0, j₀ => by
    rw [hasIteratedSeriesSum_zero_iff]
    simp [Subsingleton.elim (Fin.elim0 : Fin 0 → ℕ) j₀]
  | m + 1, j₀ => by
    rw [hasIteratedSeriesSum_succ_iff]
    refine ⟨fun q ↦ if q = j₀ 0 then 1 else 0, fun q ↦ ?_, ?_⟩
    · by_cases hq : q = j₀ 0
      · subst hq
        have hfn : (fun tail : Fin m → ℕ ↦
            if (Fin.cons (j₀ 0) tail : Fin (m + 1) → ℕ) = j₀ then (1 : ℝ) else 0) =
            fun tail : Fin m → ℕ ↦ if tail = Fin.tail j₀ then (1 : ℝ) else 0 := by
          ext tail
          have hiff : (Fin.cons (j₀ 0) tail : Fin (m + 1) → ℕ) = j₀ ↔ tail = Fin.tail j₀ := by
            refine ⟨fun h ↦ funext fun i ↦ by simpa [Fin.tail] using congrFun h i.succ, fun h ↦ ?_⟩
            rw [h, Fin.cons_self_tail]
          simp [hiff]
        simpa only [ite_true, EReal.coe_one, hfn] using
          hasIteratedSeriesSum_single_index (Fin.tail j₀)
      · have hfn : (fun tail : Fin m → ℕ ↦
            if (Fin.cons q tail : Fin (m + 1) → ℕ) = j₀ then (1 : ℝ) else 0) =
            fun _ : Fin m → ℕ ↦ (0 : ℝ) := by
          ext tail
          have hne : (Fin.cons q tail : Fin (m + 1) → ℕ) ≠ j₀ :=
            fun h ↦ hq (by simpa using congrFun h 0)
          simp [hne]
        simpa [hq, hfn] using (hasIteratedSeriesSum_zero_const (n := m))
    · exact hasExtendedSeqSum_coe_iff.mpr (HasSeqSum.of_hasSum (hasSum_ite_eq (j₀ 0) (1 : ℝ)))

/-- Every lattice-shifted smooth bump `x ↦ unitIntegralBump n (x - latticeCenter j)` has permuted
iterated improper integral `1` on `positiveOrthant n` for every coordinate integration order `σ`. -/
theorem hasIteratedImproperIntegral_unitIntegralBump_shift
    (n : ℕ) (j : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    HasIteratedImproperIntegral (fun x ↦ unitIntegralBump n (x - latticeCenter j)) σ 1 := by
  let b : (Fin n → ℕ) → ℝ := fun k ↦ if k = j then 1 else 0
  have hgrid : gridBumpSeries b = fun x ↦ unitIntegralBump n (x - latticeCenter j) := by
    ext x
    rw [gridBumpSeries_def, tsum_eq_single j]
    · simp [b]
    · intro k hk
      simp [b, hk]
  rw [← hgrid]
  apply hasIteratedImproperIntegral_gridBumpSeries
  let j' : Fin n → ℕ := fun r ↦ j (σ (Fin.rev r))
  have hperm : (fun k : Fin n → ℕ ↦ b (fun i ↦ k (Fin.rev (σ.symm i)))) =
      fun k : Fin n → ℕ ↦ if k = j' then (1 : ℝ) else 0 := by
    ext k
    have hiff : (fun i : Fin n ↦ k (Fin.rev (σ.symm i))) = j ↔ k = j' := by
      refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
      · have hr := congrFun h (σ (Fin.rev r))
        simpa [j'] using hr
      · rw [h]
        simp [j']
    simp [b, hiff]
  rw [hperm]
  exact hasIteratedSeriesSum_single_index j'

/-- For any `n ≥ 1`, any conditionally convergent real series `a`, and any family of target values
`s : Equiv.Perm (Fin n) → EReal`, there exists an `n`-dimensional rearrangement `b` of `a` such
that `gridBumpSeries b` is globally `C^∞` on `EuclideanSpace ℝ (Fin n)`, has permuted iterated
improper integral `s σ` for every permutation `σ`, and does not possess an improper integral in the
extended sense on `positiveOrthant n`. -/
theorem exists_gridBumpSeries_hasIteratedImproperIntegral
    {n : ℕ} (hn : 1 ≤ n) {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (s : Equiv.Perm (Fin n) → EReal) :
    ∃ b : (Fin n → ℕ) → ℝ,
      IsRearrangement a b ∧
      ContDiff ℝ (⊤ : ℕ∞) (gridBumpSeries b) ∧
      (∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral (gridBumpSeries b) σ (s σ)) ∧
      ¬ ExistsExtendedImproperIntegralOnOrthant (gridBumpSeries b) := by
  obtain ⟨b, hb_rear, hb_sum⟩ :=
    ha.exists_rearrangement_hasIteratedSeriesSum hn (fun π ↦ s (Fin.revPerm.trans π.symm))
  refine ⟨b, hb_rear, contDiff_gridBumpSeries b, fun σ ↦ ?_,
    not_existsExtendedImproperIntegralOnOrthant_gridBumpSeries_of_rearrangement
      ha.isConditionallyConvergable hb_rear⟩
  apply hasIteratedImproperIntegral_gridBumpSeries
  let π : Equiv.Perm (Fin n) := σ.symm.trans Fin.revPerm
  have hπ_inv : Fin.revPerm.trans π.symm = σ := by
    ext i
    simp [π]
  have hfn : (fun k : Fin n → ℕ ↦ b (fun i ↦ k (Fin.rev (σ.symm i)))) =
      fun k : Fin n → ℕ ↦ b (k ∘ π) := by
    ext k
    congr 1
  rw [hfn, ← hπ_inv]
  exact hb_sum π

/-! ### 2. Smooth Fubini counterexamples on `[0, ∞)^n` and `(0, 1]^n` -/

/-- Global smooth Fubini counterexample on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`): for any prescribed
family `s : Equiv.Perm (Fin n) → EReal`, there exists a globally `C^∞` function `f` whose permuted
iterated improper integral on `positiveOrthant n` equals `s σ` for every
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_contDiff_hasIteratedImproperIntegral
    {n : ℕ} (hn : 2 ≤ n) (s : Equiv.Perm (Fin n) → EReal) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral f σ (s σ) := by
  obtain ⟨b, _, hcd, hiter, _⟩ :=
    exists_gridBumpSeries_hasIteratedImproperIntegral (Nat.one_le_of_lt hn)
      isConditionallyConvergent_pairedAltHarmonic s
  exact ⟨gridBumpSeries b, hcd, hiter⟩

/-- Smooth Fubini counterexample on the nonnegative orthant `positiveOrthant n = [0, ∞)^n`
(`n ≥ 2`): for any prescribed family `s : Equiv.Perm (Fin n) → EReal`, there exists a function `f`
that is `C^∞` smooth on `positiveOrthant n` whose permuted iterated improper integral equals `s σ`
for every coordinate integration order `σ : Equiv.Perm (Fin n)`. -/
theorem exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral
    {n : ℕ} (hn : 2 ≤ n) (s : Equiv.Perm (Fin n) → EReal) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant n) ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral f σ (s σ) := by
  obtain ⟨f, hcd, hiter⟩ := exists_contDiff_hasIteratedImproperIntegral hn s
  exact ⟨f, hcd.contDiffOn, hiter⟩

/-- For every dimension `n ≥ 2`, there exists a smooth function `f` on `positiveOrthant n =
[0, ∞)^n` whose `n!` permuted iterated improper integrals all exist as finite real numbers and are
pairwise distinct across all coordinate orders `σ : Equiv.Perm (Fin n)`. -/
theorem exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral_injective
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Equiv.Perm (Fin n) → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant n) ∧
      Function.Injective s ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral f σ (s σ : EReal) := by
  let s : Equiv.Perm (Fin n) → ℝ :=
    fun σ ↦ ((Fintype.equivFin (Equiv.Perm (Fin n)) σ).val : ℝ)
  have hs_inj : Function.Injective s :=
    Nat.cast_injective.comp
      (Fin.val_injective.comp (Fintype.equivFin (Equiv.Perm (Fin n))).injective)
  obtain ⟨f, hcd, hiter⟩ :=
    exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral hn (fun σ ↦ (s σ : EReal))
  exact ⟨f, s, hcd, hs_inj, hiter⟩

/-- Two-dimensional specialization: there exists a `C^∞` function on `[0, ∞)^2` whose two iterated
improper integrals equal `+∞` and `-∞` in the two coordinate orders. -/
theorem exists_contDiffOn_positiveOrthant_two_top_bot :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant 2) ∧
      HasIteratedImproperIntegral f 1 ⊤ ∧
      HasIteratedImproperIntegral f (Equiv.swap 0 1) ⊥ := by
  obtain ⟨f, hcd, hiter⟩ :=
    exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral (le_rfl : 2 ≤ 2)
      (fun σ ↦ if σ = 1 then ⊤ else ⊥)
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  refine ⟨f, hcd, ?_, ?_⟩
  · simpa using hiter 1
  · simpa [hswap_ne] using hiter (Equiv.swap 0 1)

/-- Equality of all `n!` permuted iterated improper integrals is not sufficient for existence of the
extended improper integral on `positiveOrthant n`: for any `n ≥ 1` and `c : EReal`, there exists a
smooth function on `positiveOrthant n` whose iterated improper integral equals `c` in every order
`σ`, yet whose extended improper integral on `positiveOrthant n` does not exist. -/
theorem exists_contDiffOn_positiveOrthant_const_iterated_not_existsExtendedImproperIntegral
    {n : ℕ} (hn : 1 ≤ n) (c : EReal) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant n) ∧
      (∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral f σ c) ∧
      ¬ ExistsExtendedImproperIntegralOnOrthant f := by
  obtain ⟨b, _, hcd, hiter, hnot_ext⟩ :=
    exists_gridBumpSeries_hasIteratedImproperIntegral hn
      isConditionallyConvergent_pairedAltHarmonic (fun _ ↦ c)
  exact ⟨gridBumpSeries b, hcd.contDiffOn, hiter, hnot_ext⟩

/-- Finite-limit specialization (`n ≥ 2`): there exists a `C^∞` function on `positiveOrthant n`
whose permuted iterated improper integrals all equal `0`, yet which possesses neither an extended
improper integral in `EReal` nor a finite real limit along arbitrary compact exhaustions. -/
theorem exists_contDiffOn_positiveOrthant_zero_iterated_not_existsFiniteExtendedImproperIntegral
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant n) ∧
      (∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegral f σ (0 : ℝ)) ∧
      ¬ ExistsExtendedImproperIntegralOnOrthant f ∧
      ¬ ∃ L : ℝ, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), IsCompactExhaustion K →
          (∀ m, MeasureTheory.IntegrableOn f (K m) MeasureTheory.volume) ∧
          Filter.Tendsto (fun m : ℕ ↦ ∫ x in K m, f x) Filter.atTop (nhds L) := by
  obtain ⟨f, hcd, hiter, hnot_ext⟩ :=
    exists_contDiffOn_positiveOrthant_const_iterated_not_existsExtendedImproperIntegral
      (Nat.one_le_of_lt hn) ((0 : ℝ) : EReal)
  refine ⟨f, hcd, hiter, hnot_ext, ?_⟩
  rintro ⟨L, hL⟩
  refine hnot_ext ?_
  rw [existsExtendedImproperIntegralOnOrthant_def]
  exact ⟨(L : EReal), fun K hK ↦ ⟨(hL K hK).1, EReal.tendsto_coe.mpr (hL K hK).2⟩⟩

/-- Smooth Fubini counterexample on the half-open unit cube `unitHalfOpenCube n = (0, 1]^n`
(`n ≥ 2`): for any prescribed family `s : Equiv.Perm (Fin n) → EReal`, there exists a `C^∞`
function on `(0, 1]^n` whose permuted iterated improper integral equals `s σ` for every `σ`. -/
theorem exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral
    {n : ℕ} (hn : 2 ≤ n) (s : Equiv.Perm (Fin n) → EReal) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (unitHalfOpenCube n) ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegralUnitCube f σ (s σ) := by
  obtain ⟨g, hg_cd, hg_iter⟩ := exists_contDiffOn_positiveOrthant_hasIteratedImproperIntegral hn s
  exact ⟨dyadicPullbackToUnitCube g, contDiffOn_dyadicPullbackToUnitCube_of_contDiffOn hg_cd,
    fun σ ↦ hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube (hg_iter σ)⟩

/-- For every dimension `n ≥ 2`, there exists a `C^∞` function on `unitHalfOpenCube n = (0, 1]^n`
whose `n!` permuted iterated improper integrals all exist as finite real numbers and are pairwise
distinct across all coordinate orders `σ : Equiv.Perm (Fin n)`. -/
theorem exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral_injective
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Equiv.Perm (Fin n) → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f (unitHalfOpenCube n) ∧
      Function.Injective s ∧
      ∀ σ : Equiv.Perm (Fin n), HasIteratedImproperIntegralUnitCube f σ (s σ : EReal) := by
  let s : Equiv.Perm (Fin n) → ℝ :=
    fun σ ↦ ((Fintype.equivFin (Equiv.Perm (Fin n)) σ).val : ℝ)
  have hs_inj : Function.Injective s :=
    Nat.cast_injective.comp
      (Fin.val_injective.comp (Fintype.equivFin (Equiv.Perm (Fin n))).injective)
  obtain ⟨f, hcd, hiter⟩ :=
    exists_contDiffOn_unitHalfOpenCube_hasIteratedImproperIntegral hn (fun σ ↦ (s σ : EReal))
  exact ⟨f, s, hcd, hs_inj, hiter⟩

/-! ### 3. Series-level disproof for the unsmoothed radial bump formula on `[0, ∞)^n` -/

/-- Multiple lattice series `∑' j, b j * paperRawBump n A (x - latticeCenter j)` formed using the
unsmoothed Euclidean-norm radial bump `paperRawBump`. -/
def paperRawBumpSeries {n : ℕ} (A : ℝ) (b : (Fin n → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' j : Fin n → ℕ, b j * paperRawBump n A (x - latticeCenter j)

/-- Unfolding lemma for `paperRawBumpSeries`. -/
theorem paperRawBumpSeries_def {n : ℕ} (A : ℝ) (b : (Fin n → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    paperRawBumpSeries A b x =
      ∑' j : Fin n → ℕ, b j * paperRawBump n A (x - latticeCenter j) := by rfl

/-- For `n ≥ 1`, `A > 0`, and any `n`-dimensional rearrangement `b` of a conditionally convergent
real series `a`, the unsmoothed radial lattice series `paperRawBumpSeries A b` is not `C^∞` smooth
on `positiveOrthant n = [0, ∞)^n` because `paperRawBump` has a non-differentiable Euclidean-norm
cusp at every lattice center `latticeCenter j₀` carrying a nonzero coefficient `b j₀ ≠ 0`. -/
theorem not_contDiffOn_positiveOrthant_paperRawBumpSeries_of_rearrangement
    {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    {b : (Fin n → ℕ) → ℝ} (hb : IsRearrangement a b) :
    ¬ ContDiffOn ℝ (⊤ : ℕ∞) (paperRawBumpSeries A b) (positiveOrthant n) := by
  intro hsmooth
  obtain ⟨_, hnabs⟩ := isConditionallyConvergent_iff.mp ha
  have hex_nonzero : ∃ m₀ : ℕ, a m₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    refine hnabs (isSeqAbsSummable_iff_summable_norm.mpr ?_)
    have heq : (fun m : ℕ ↦ ‖a m‖) = fun _ ↦ 0 := funext fun m ↦ by simp [hzero m]
    rw [heq]
    exact summable_zero
  obtain ⟨m₀, hm₀⟩ := hex_nonzero
  obtain ⟨τ, hτ⟩ := isRearrangement_iff.mp hb
  let j₀ : Fin n → ℕ := τ.symm m₀
  have hbj₀ : b j₀ ≠ 0 := by
    rw [hτ j₀, Equiv.apply_symm_apply]
    exact hm₀
  let x₀ : EuclideanSpace ℝ (Fin n) := latticeCenter j₀
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i : Fin n, |x i - ((j₀ i : ℝ) + 1)| < 1 / 200}
  let pr := fun i : Fin n ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) i
  have hU_nhds : U ∈ nhds x₀ := by
    have heq : U = ⋂ i : Fin n, pr i ⁻¹' Metric.ball (x₀ i) (1 / 200) := by
      ext x
      simp [U, x₀, pr, Metric.mem_ball, Real.dist_eq]
    rw [heq, Filter.iInter_mem]
    intro i
    exact (pr i).continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (x₀ i) (by norm_num))
  have hU_sub : U ⊆ positiveOrthant n := fun x hx ↦
    mem_positiveOrthant_iff.mpr fun i ↦ by
      have hxi := (abs_lt.mp (hx i)).1
      have hj₀_nn : (0 : ℝ) ≤ (j₀ i : ℝ) := Nat.cast_nonneg (j₀ i)
      linarith
  have hpos_nhds : positiveOrthant n ∈ nhds x₀ := Filter.mem_of_superset hU_nhds hU_sub
  have hlocal : ∀ x ∈ U, paperRawBumpSeries A b x = b j₀ * paperRawBump n A (x - x₀) := by
    intro x hx
    rw [paperRawBumpSeries_def]
    refine tsum_eq_single j₀ fun j hj ↦ ?_
    obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp hj
    have habs : 49 / 100 ≤ |(x - latticeCenter j) i| := by
      have hsub : (x - latticeCenter j) i = x i - ((j i : ℝ) + 1) := by simp
      have hxi := abs_lt.mp (hx i)
      rw [hsub]
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hle : (j i : ℝ) + 1 ≤ (j₀ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_pos (by linarith)]
        linarith
      · have hle : (j₀ i : ℝ) + 1 ≤ (j i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_neg (by linarith)]
        linarith
    have hnorm : 49 / 100 ≤ ‖x - latticeCenter j‖ := by
      have hcoord := PiLp.norm_apply_le (x - latticeCenter j) i
      rw [Real.norm_eq_abs] at hcoord
      exact habs.trans hcoord
    rw [paperRawBump_def, ite_eq_right (not_lt.mpr hnorm), mul_zero]
  have hdiff_series : DifferentiableAt ℝ (paperRawBumpSeries A b) x₀ :=
    (hsmooth.contDiffAt hpos_nhds).differentiableAt (by simp)
  have hdiff_single : DifferentiableAt ℝ (fun x ↦ b j₀ * paperRawBump n A (x - x₀)) x₀ :=
    hdiff_series.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_nhds, fun x hx ↦ (hlocal x hx).symm⟩)
  have hdiff_mul0 : DifferentiableAt ℝ (fun y ↦ b j₀ * paperRawBump n A y) 0 := by
    have htr : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y + x₀) 0 :=
      differentiableAt_id.add (differentiableAt_const x₀)
    have hdiff_pt : DifferentiableAt ℝ (fun x ↦ b j₀ * paperRawBump n A (x - x₀)) (0 + x₀) := by
      rwa [zero_add]
    have hcomp := hdiff_pt.comp (0 : EuclideanSpace ℝ (Fin n)) htr
    simpa only [Function.comp_def, add_sub_cancel_right] using hcomp
  have hdiff_raw : DifferentiableAt ℝ (paperRawBump n A) 0 := by
    have hinv := hdiff_mul0.const_mul (b j₀)⁻¹
    simpa only [inv_mul_cancel_left₀ hbj₀] using hinv
  exact not_differentiableAt_paperRawBump hn hA hdiff_raw

/-! ### 4. Joint three-dimensional benchmark on `[0, ∞)^3` and `(0, 1]^3` -/

/-- Three-dimensional benchmark exhibiting a globally `C^∞` function `f` on `EuclideanSpace ℝ
(Fin 3)` whose restriction to `positiveOrthant 3` and dyadic pullback on `unitHalfOpenCube 3` are
`C^∞` smooth, fail `ExistsExtendedImproperIntegralOnOrthant`, and simultaneously realize `⊤`, `⊥`,
and the four distinct finite values `0, 1, 2, 3` across the six coordinate integration orders of
`Equiv.Perm (Fin 3)`. -/
theorem fubini_counterexample_three_dim_benchmark :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      ContDiffOn ℝ (⊤ : ℕ∞) f (positiveOrthant 3) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (dyadicPullbackToUnitCube f) (unitHalfOpenCube 3) ∧
      ¬ ExistsExtendedImproperIntegralOnOrthant f ∧
      HasIteratedImproperIntegral f 1 ⊤ ∧
      HasIteratedImproperIntegral f (Equiv.swap 0 1) ⊥ ∧
      HasIteratedImproperIntegral f (Equiv.swap 0 2) (0 : ℝ) ∧
      HasIteratedImproperIntegral f (Equiv.swap 1 2) (1 : ℝ) ∧
      HasIteratedImproperIntegral f ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) (2 : ℝ) ∧
      HasIteratedImproperIntegral f ((Equiv.swap 0 2).trans (Equiv.swap 1 2)) (3 : ℝ) ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f) 1 ⊤ ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f) (Equiv.swap 0 1) ⊥ ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f) (Equiv.swap 0 2) (0 : ℝ) ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f) (Equiv.swap 1 2) (1 : ℝ) ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f)
        ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) (2 : ℝ) ∧
      HasIteratedImproperIntegralUnitCube (dyadicPullbackToUnitCube f)
        ((Equiv.swap 0 2).trans (Equiv.swap 1 2)) (3 : ℝ) := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ₄ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let σ₅ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 1 2)
  let s : Equiv.Perm (Fin 3) → EReal := fun σ ↦
    if σ = 1 then ⊤
    else if σ = σ₁ then ⊥
    else if σ = σ₂ then (0 : ℝ)
    else if σ = σ₃ then (1 : ℝ)
    else if σ = σ₄ then (2 : ℝ)
    else (3 : ℝ)
  obtain ⟨b, _, hcd, hiter, hnot_ext⟩ :=
    exists_gridBumpSeries_hasIteratedImproperIntegral (by decide : 1 ≤ 3)
      isConditionallyConvergent_pairedAltHarmonic s
  have h0 : HasIteratedImproperIntegral (gridBumpSeries b) 1 ⊤ := by
    simpa [s] using hiter 1
  have h1 : HasIteratedImproperIntegral (gridBumpSeries b) σ₁ ⊥ := by
    have hne1 : σ₁ ≠ 1 := by decide
    simpa [s, hne1] using hiter σ₁
  have h2 : HasIteratedImproperIntegral (gridBumpSeries b) σ₂ (0 : ℝ) := by
    have hne1 : σ₂ ≠ 1 := by decide
    have hne2 : σ₂ ≠ σ₁ := by decide
    simpa [s, hne1, hne2] using hiter σ₂
  have h3 : HasIteratedImproperIntegral (gridBumpSeries b) σ₃ (1 : ℝ) := by
    have hne1 : σ₃ ≠ 1 := by decide
    have hne2 : σ₃ ≠ σ₁ := by decide
    have hne3 : σ₃ ≠ σ₂ := by decide
    simpa [s, hne1, hne2, hne3] using hiter σ₃
  have h4 : HasIteratedImproperIntegral (gridBumpSeries b) σ₄ (2 : ℝ) := by
    have hne1 : σ₄ ≠ 1 := by decide
    have hne2 : σ₄ ≠ σ₁ := by decide
    have hne3 : σ₄ ≠ σ₂ := by decide
    have hne4 : σ₄ ≠ σ₃ := by decide
    simpa [s, hne1, hne2, hne3, hne4] using hiter σ₄
  have h5 : HasIteratedImproperIntegral (gridBumpSeries b) σ₅ (3 : ℝ) := by
    have hne1 : σ₅ ≠ 1 := by decide
    have hne2 : σ₅ ≠ σ₁ := by decide
    have hne3 : σ₅ ≠ σ₂ := by decide
    have hne4 : σ₅ ≠ σ₃ := by decide
    have hne5 : σ₅ ≠ σ₄ := by decide
    simpa [s, hne1, hne2, hne3, hne4, hne5] using hiter σ₅
  exact ⟨gridBumpSeries b, hcd, hcd.contDiffOn, contDiffOn_dyadicPullbackToUnitCube hcd,
    hnot_ext, h0, h1, h2, h3, h4, h5,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h0,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h1,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h2,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h3,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h4,
    hasIteratedImproperIntegralUnitCube_dyadicPullbackToUnitCube h5⟩

end Papers.arxiv_1111_1384

end
